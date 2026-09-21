# Gépi ellenőrzés — Hilbert–Pólya „spektrális redukció"

Ez a jegyzőkönyv rögzíti, hogy a `Riemann_v2_en.lean` fájl tartalmát Lean 4 + Mathlib
környezetben ténylegesen lefordítottuk, és megnéztük a `#print axioms` kimenetét.

## Környezet

| összetevő | verzió |
|---|---|
| elan | 4.2.4 |
| Lean | 4.34.0 (`leanprover/lean4:v4.34.0`) |
| Mathlib | `v4.34.0` (commit `5ed29652…`) |
| telepítés | munkaterületen belül: `.elan/`, `.mathlib-cache/` |

## Futtatás

```bash
cd lean-verify
./verify.sh
```

kézzel:

```bash
export ELAN_HOME=/home/adam/Documents/Matek/.elan
export PATH="$ELAN_HOME/bin:$PATH"
export MATHLIB_CACHE_DIR=/home/adam/Documents/Matek/.mathlib-cache
lake build RiemannVerification   # az eredeti, bemásolt fájl
lake build RiemannFixed          # minimálisan javított változat
lake build BridgeEquivFixed      # RH ↔ híd ekvivalencia
```

## 1. Az eredeti fájl: NEM fordul le

A bemásolt kód (`RiemannVerification.lean`) **érvénytelen Lean 4**, ezért
`#print axioms` helyett csak hibák jönnek, a Lean pedig a hibákat `sorryAx`-szal
helyettesíti:

```
error: RiemannVerification.lean:34:41: Function expected at conj
       … The identifier `conj` is unknown
error: RiemannVerification.lean:36:2: `simp` made no progress
error: RiemannVerification.lean:44:37: unexpected token 'λ'; expected '_' or identifier
error: RiemannVerification.lean:62:7: unexpected token 'λ'; expected '_' or identifier
error: RiemannVerification.lean:75:44: unexpected token 'λ'; expected '⟩'
info: … 'im_eq_zero_of_conj_eq' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
info: … 'riemann_hypothesis_from_spectral_bridge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
error: build failed
```

Két valódi hiba:

1. **`conj` nem létezik** a jelenlegi Mathlibban. A komplex konjugálás neve
   `star`, illetve `starRingEnd ℂ`; a `Complex.conj_im`/`Complex.conj_re` lemmák
   megvannak, de maga a `Complex.conj` függvény már nincs.
2. **A `λ` foglalt token** a Lean 4-ben (lambda-binder), ezért `{λ : ℂ}` és
   `λ_eigen` azonosítóként nem használható. Emiatt három szintaktikai hiba van.

Tehát a fájl fejlécében szereplő „machine-checked … completely sorry-free” állítás
ebben a formában **nem igaz**: a kód nem fordul le, és a Lean `sorryAx`-ot rendel
a „bizonyított” tételekhez.

## 2. Minimálisan javított változat: lefordul, tiszta axiómakészlettel

A `RiemannFixed.lean` ugyanazt a bizonyítást tartalmazza, csak
`conj` → `star` és `λ` → `lam` cserével (plusz a `conj_im` átírás helyett
`simpa`-val). Eredmény:

```
info: 'RiemannProofBlueprint.im_eq_zero_of_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: 'RiemannProofBlueprint.conj_eq_of_hermitian_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
info: 'RiemannProofBlueprint.riemann_hypothesis_from_spectral_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully
```

Az axiómák a Lean/Mathlib szokásos alapaxiómái (`propext`, `Classical.choice`,
`Quot.sound`); **`sorryAx` nincs**. Az implikáció tehát valóban helyes:

```
riemann_hypothesis_from_spectral_bridge : HilbertPolyaSpectralBridge → RiemannHypothesis
```

## 3. A híd pontosan a Riemann-sejtéssel ekvivalens

A `BridgeEquivFixed.lean` bizonyítja a hiányzó másik irányt is: RH esetén a híd
megkonstruálható `lam := Im(s)` (valós) és `norm_sq := 1` választással. Ebből:

```
nonempty_bridge_of_riemann_hypothesis :
    RiemannHypothesis → Nonempty HilbertPolyaSpectralBridge

bridge_iff_riemann_hypothesis :
    Nonempty HilbertPolyaSpectralBridge ↔ RiemannHypothesis
```

mindkettő axiómakészlete `[propext, Classical.choice, Quot.sound]`, `sorryAx` nélkül.

Ez gépi bizonyíték arra, hogy a `HilbertPolyaSpectralBridge` **nem** egy önálló,
bizonyítandó spektrális tény, hanem logikailag ekvivalens a konklúzióval. A híd
„hermitikus” feltétele csak annyit tesz, hogy a `λ` valós, a hídhoz tartozó
`∃ λ norm_sq` pedig triviálisan kitölthető.

## Következtetés

- Az eredeti kód **nem bizonyítja** a Riemann-sejtést, sőt **le sem fordul**.
- A javított kód helyesen bizonyítja a **feltételes implikációt**.
- A feltétel (`HilbertPolyaSpectralBridge`) **ekvivalens** a Riemann-sejtéssel,
  tehát a bizonyítás a konklúziót feltételezi — nem zárja le a nyitott problémát.

---

# II. Valódi spektrális redukció (új fejlesztés)

A fenti kritika után elkészült egy **tényleges spektrális** megfogalmazás, ahol a
sajátérték valóssága nem feltevés, hanem **tétel**.

## 4. Két változat

| fájl | operátor | spektrális tény |
|---|---|---|
| `SpectralReduction.lean` | `H : 𝓗 →ₗ[ℂ] 𝓗`, `H.IsSymmetric` | `eigenvalue_conj_eq_self` |
| `SpectralReductionUnbounded.lean` | `H : 𝓗 →ₗ.[ℂ] 𝓗`, `IsSelfAdjoint H` | `eigenvalue_conj_eq_self_unbounded` |

A struktúrák lényege, hogy a sajátérték `μ : ℂ` **a priori komplex**, és a
`s = 1/2 + I * μ` relációból még **semmilyen valósság nem következik**:

```lean
structure HilbertPolyaUnboundedRealization where
  (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  (H : 𝓗 →ₗ.[ℂ] 𝓗)
  (is_self_adjoint : IsSelfAdjoint H)
  (spectrum_matches : ∀ s, IsNonTrivialZero s →
    ∃ (ψ : 𝓗) (hψ : ψ ∈ H.domain), ψ ≠ 0 ∧
      ∃ (μ : ℂ), (H ⟨ψ, hψ⟩ : 𝓗) = μ • ψ ∧ s = 1/2 + I * μ)
```

A kulcslemma a Mathlib spektráltételére támaszkodik
(`LinearMap.IsSymmetric.conj_eigenvalue_eq_self`), illetve a nem korlátos
esetben a `LinearPMap` adjungált-tulajdonságára. Mindkét redukciós tétel
lefordul, tiszta axiómakészlettel:

```
info: 'eigenvalue_conj_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
info: 'riemann_hypothesis_from_selfadjoint_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
info: 'not_symmetric_mul_I' depends on axioms: [propext, Classical.choice, Quot.sound]
info: 'eigenvalue_conj_eq_self_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
info: 'riemann_hypothesis_from_unbounded_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. A szimmetria szerepe

A `not_symmetric_mul_I` tétel egy példát ad: a `z ↦ I * z` operátor a `ℂ`-n a
**nem valós** `I` sajátértékkel rendelkezik, ezért **nem** szimmetrikus. Ez azt
illusztrálja, hogy a valósság konklúziója a szimmetria-feltevésből származik
(a bizonyítás a valóssági lemma kontrapozíciója) — ellentétben a régi skalár
híddal, ahol a valósság már be volt építve a feltételbe.

Azt, hogy az `is_symmetric` mező **logikailag elhagyhatatlan** a redukcióhoz
(azaz hogy a mező nélküli struktúra RH nélkül is lakott), ez a tétel **nem**
bizonyítja, és a csomag nem is formalizálja. (Könnyen megtehető: a
`ZeroIndex →₀ ℂ` téren a `μ_z := -I * (z - 1/2)` átlós operátor RH nélkül
kielégíti a maradék mezőket.)

## 6. Mennyire „nem ekvivalens" a konklúzióval?

Ez a pont árnyalt, és őszintén meg kell különböztetni két dolgot:

1. **Amit elértünk.** A feltevés **nem tartalmazza** szemantikusan a `μ` valósságát;
   az az operátor önadjungáltságából **következik**. Az implikáció nem triviális
   skaláris kiegyszerűsítés, hanem valódi spektrális érvelés. A régi híd ehhez
   képest logikailag ekvivalens volt RH-val (bizonyított ekvivalencia,
   `bridge_iff_riemann_hypothesis`; nem definíciós egyenlőség).

2. **Amit nem sikerült (és nem is lehet) elérni.** Az *egzisztenciális* változat
   (`∃ H, …`) **továbbra is ekvivalens RH-val**. A szimmetrikus `LinearMap`
   struktúrára (`HilbertPolyaRealization`) ezt a III. rész **gépi bizonyítással**
   igazolja, a szándékosan nem teljes `ZeroIndex →₀ ℂ` téren. A nem korlátos
   önadjungált struktúrára (`HilbertPolyaUnboundedRealization`, teljes tér) a
   fordított irány **nincs formalizálva**; egy `ℓ²`-beli, a zérushelyek képzetes
   részei szerinti diagonális `LinearPMap`-pel várhatóan bizonyítható, de ez a
   csomagban nem szerepel.
   Az igazi nyitott tartalom tehát **nem az operátor létezése, hanem egy konkrét,
   aritmetikai jelentésű operátor megadása** — ez a Hilbert–Pólya-sejtés.

Egy további fontos matematikai megjegyzés, amiért a **nem korlátos** változat a
hű:

> A zérushelyek képzetes részei **korlátlanok**, egy korlátos operátor spektruma
> viszont korlátos. Ezért **nem létezhet korlátos önadjungált Hilbert–Pólya
> operátor**; a valódi operátor szükségképpen nem korlátos. (Általánosan: az
> egész téren értelmezett szimmetrikus operátor a Hellinger–Toeplitz-tétel
> szerint automatikusan korlátos.) Ezért `SpectralReductionUnbounded.lean` a
> matematikailag hiteles megfogalmazás.

Ezek klasszikus, de itt **nem formalizált** állítások: a zérushelyek képzetes
részeinek korlátlansága a Mathlib v4.34.0-ban sem áll rendelkezésre (a
`ZetaZeros.lean` csak a zérushalmaz diszkrétségét adja), a Hellinger–Toeplitz-tétel
Mathlib-beli alakja (`LinearMap.IsSymmetric.continuous`) pedig itt nincs
felhasználva. A csomag gépileg ellenőrzött állításai közül egyik sem függ tőlük.

**Összegzés:** a „nem ekvivalens" célt abban az értelemben értük el, hogy a
spektrális tartalom most valódi, bizonyított tétel, és a feltevés szerkezetileg
a Hilbert–Pólya-sejtést fogalmazza meg, nem pedig RH-t ismétli. Azt viszont
őszintén ki kell mondani, hogy az *egzisztenciális* híd ekvivalenciája RH-val
megmarad (a szimmetrikus struktúrára bizonyítottan, a nem korlátosra csak
várhatóan), mert a szűk keresztmetszet a konkrét operátor azonosítása.

---

# III. A fordított irány és az egzisztenciális ekvivalencia

## 7. Explicit diagonális modell (`ExistentialReverse.lean`)

A II. rész nyitva hagyta a kérdést: megkonstruálható-e RH-ból a realizáció?
Most **gépi bizonyítást** adunk rá.

- Indexhalmaz: `ZeroIndex := {s : ℂ // IsNonTrivialZero s}`.
- Tér: `ZeroIndex →₀ ℂ` (véges tartójú sorozatok). Erre saját belső szorzatot
  építünk `InnerProductSpace.ofCore`-ral (`preCore`, `fullCore`).
- A tér **szándékosan nem teljes**: teljes téren egy totális szimmetrikus
  operátor a Hellinger–Toeplitz-tétel szerint korlátos lenne, a `Im(s)`
  sajátértékek viszont korlátlanok.
- Operátor: `diagonalOp`, melynek `z`-edik átlós eleme `(z : ℂ).im` (valós).

Fő eredmények:

```
nonempty_realization_of_riemann_hypothesis :
    RiemannHypothesis → Nonempty HilbertPolyaRealization

realization_iff_riemann_hypothesis :
    Nonempty HilbertPolyaRealization.{0} ↔ RiemannHypothesis
```

Axiómakészletük:

```
'preCore'                                     depends on axioms: [propext, Classical.choice, Quot.sound]
'diagonalOp_symmetric'                        depends on axioms: [propext, Classical.choice, Quot.sound]
'nonempty_realization_of_riemann_hypothesis'  depends on axioms: [propext, Classical.choice, Quot.sound]
'realization_iff_riemann_hypothesis'          depends on axioms: [propext, Classical.choice, Quot.sound]
```

`sorryAx` egyikben sem szerepel.

## 8. A végső tanulság

A `realization_iff_riemann_hypothesis` **bebizonyítja**, hogy a **szimmetrikus
operátoros** spektrális híd (`HilbertPolyaRealization`: totális szimmetrikus
`LinearMap`, teljesség nélkül) *egzisztenciális* formája **pontosan ekvivalens**
a Riemann-sejtéssel. A nem korlátos önadjungált struktúrára
(`HilbertPolyaUnboundedRealization`) ezt **nem** bizonyítottuk.

Ebből **nem** következik, hogy semmilyen tisztán egzisztenciális spektrális
feltétel nem lehet szigorúan erősebb RH-nál. Ellenpélda: a `[CompleteSpace 𝓗]`
mezővel bővített struktúra egzisztenciális formája a Hellinger–Toeplitz-tétel és
a zérushelyek korlátlansága miatt kielégíthetetlen, tehát szigorúan erősebb
RH-nál. A tétel egy konkrét struktúráról szól, és azt mutatja, hogy *ez* az
absztrakt létezési feltevés nem hordoz RH-n túli információt.

Az egyetlen módon lehet a redukciót valóban „nem ekvivalenssé" tenni, ha egy
**konkrét, aritmetikai jelentésű operátort** rögzítünk (és nem csupán a
létezését tesszük fel). Egy ilyen operátor azonosítása pontosan a nyitott
Hilbert–Pólya-probléma.

Ez a rész tehát a korábbi sejtést a szimmetrikus struktúrára **gépi
bizonyítékká** alakítja: a spektrális redukció helyes és nem triviális (a
sajátérték valóssága a szimmetriából következik, nem feltevés), de a nyitott
tartalom kizárólag az operátor megtalálásában rejlik.

---

# Fájlok és reprodukálás

```
lean-verify/
├── RiemannVerification.lean       # az eredeti, bemásolt fájl (NEM fordul le)
├── RiemannFixed.lean              # javított változat (#print axioms)
├── BridgeEquivFixed.lean          # Nonempty HilbertPolyaSpectralBridge ↔ RH
├── SpectralReduction.lean         # szimmetrikus LinearMap + ellenpélda
├── SpectralReductionUnbounded.lean# nem korlátos önadjungált LinearPMap
├── ExistentialReverse.lean        # diagonális modell + egzisztenciális ekvivalencia
├── verify.sh                      # mind a 6 ellenőrzés futtatása
├── lakefile.toml / lean-toolchain / lake-manifest.json
├── VERIFICATION.md                # ez a jegyzőkönyv
└── logs/                          # nyers build- és axiómakimenetek
```

Reprodukálás:

```bash
cd lean-verify && ./verify.sh
```


