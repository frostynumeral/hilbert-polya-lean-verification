# Review packet — Hilbert–Pólya spectral reduction (Lean 4 / Mathlib)

Ez a dokumentum arra való, hogy **egy külső bírálónak** (LLM-nek vagy embernek)
átadd a munkát egyetlen, önmagát leíró csomagban.

## 1. Mit adj át?

A legegyszerűbb: a `hilbert-polya-lean-verification.zip` archívumot, és mellé ezt
a `REVIEW_PACKET.md`-t (benne van a zipben is). Ha fájlonként adod át, a
sorrend:

1. `REVIEW_PACKET.md` (ez)
2. `VERIFICATION.md` — a teljes jegyzőkönyv, minden axiómakimenettel
3. `ExistentialReverse.lean` — a fő új eredmény
4. `SpectralReduction.lean`, `SpectralReductionUnbounded.lean`
5. `RiemannFixed.lean`, `BridgeEquivFixed.lean`
6. `RiemannVerification.lean` — a szándékosan hibás eredeti
7. `logs/` — nyers `#print axioms` kimenetek

## 2. Fontos figyelmeztetés a bírálónak

- Egy LLM **nem futtatja a Lean kernelt** (hacsak nincs eszköze rá). A
  bizonyítások *szövegét és logikáját* tudja bírálni, a `sorry`-mentességet és az
  axiómalistát **nem tudja önállóan igazolni** — azt csak `lake build` +
  `#print axioms` (illetve egy független Lean-fejlesztés) igazolja.
- Az etalon a **kernel**, nem az LLM véleménye. A `verify.sh` futtatása egy tiszta
  környezetben erősebb bizonyíték, mint bármely szöveges review.

## 3. A vizsgálandó állítások (szó szerint)

```lean
-- 1) a régi skalár híd pontosan RH-val ekvivalens
theorem bridge_iff_riemann_hypothesis :
    Nonempty HilbertPolyaSpectralBridge ↔ RiemannHypothesis

-- 2) valódi spektrális redukció; a sajátérték valóssága bizonyított tétel
theorem riemann_hypothesis_from_selfadjoint_realization
    (R : HilbertPolyaRealization) : RiemannHypothesis

-- 3) nem korlátos (LinearPMap) változat
theorem riemann_hypothesis_from_unbounded_realization
    (R : HilbertPolyaUnboundedRealization) : RiemannHypothesis

-- 4) explicit diagonális modell + egzisztenciális ekvivalencia
theorem nonempty_realization_of_riemann_hypothesis (h : RiemannHypothesis) :
    Nonempty HilbertPolyaRealization.{0}

theorem realization_iff_riemann_hypothesis :
    Nonempty HilbertPolyaRealization.{0} ↔ RiemannHypothesis
```

## 4. Axiómakimenetek (a `logs/` fájlokból)

```
'riemann_hypothesis_from_spectral_bridge'              [propext, Classical.choice, Quot.sound]
'bridge_iff_riemann_hypothesis'                        [propext, Classical.choice, Quot.sound]
'eigenvalue_conj_eq_self'                              [propext, Classical.choice, Quot.sound]
'riemann_hypothesis_from_selfadjoint_realization'      [propext, Classical.choice, Quot.sound]
'not_symmetric_mul_I'                                  [propext, Classical.choice, Quot.sound]
'eigenvalue_conj_eq_self_unbounded'                    [propext, Classical.choice, Quot.sound]
'riemann_hypothesis_from_unbounded_realization'        [propext, Classical.choice, Quot.sound]
'preCore'                                              [propext, Classical.choice, Quot.sound]
'diagonalOp_symmetric'                                 [propext, Classical.choice, Quot.sound]
'nonempty_realization_of_riemann_hypothesis'           [propext, Classical.choice, Quot.sound]
'realization_iff_riemann_hypothesis'                   [propext, Classical.choice, Quot.sound]
```

Az egyetlen `sorryAx` az **eredeti** `RiemannVerification.lean` kimenetében van,
amely szándékosan nem fordul le (ez a kiinduló kritika tárgya).

## 5. Konkrét kérdések a bírálóhoz (checklista)

1. **Körkörösség:** tartalmaz-e bármelyik hipotézis olyan információt, amely már
   maga a konklúzió (mint a régi hídnál a `norm_sq`-kiegyszerűsítés)?
2. **Az ekvivalencia irányai:** a `realization_iff_riemann_hypothesis` mindkét
   iránya helyes-e? A `.{0}` univerzum-annotáció megfelelő-e, és a
   `Nonempty`-állítás valóban a kívánt tartalmat fejezi-e ki?
3. **Vakui-e valamelyik hipotézis:** kielégíthető-e `HilbertPolyaRealization`
   (igen: a diagonális modell), illetve üres-e `ZeroIndex` esetleg, és ez
   befolyásolja-e az eredményt?
4. **Rejtett feltevések:** a `SpectralReduction.lean` struktúrája
   `[NormedAddCommGroup 𝓗]`-t kér; a Mathlibban az `InnerProductSpace` csak
   `SeminormedAddCommGroup` fölött van. Ez indokolt-e, és a nem korlátos változat
   (`LinearPMap`, `CompleteSpace`) a helyes megfogalmazás?
5. **Prózában maradt állítások:** a Hellinger–Toeplitz-érv és a „korlátos operátor
   nem létezhet" állítás **nincs formalizálva**, csak indoklás. Jelöld, hol van a
   határ a bizonyított és a szöveges állítások között.
6. **Definíciók:** `IsNonTrivialZero` és `RiemannHypothesis` definíciója
   (`0 < Re s < 1` nyílt sáv) megfelel-e a szokásos RH-állításnak?
7. **Sor-szintű hibák:** bármely `rw`/`simp`/`change` olyan helyen, ahol
   definíciós egyenlőségre támaszkodik (különösen a `InnerProductSpace.ofCore`
   és a `Finsupp` belső szorzat körül).
8. **Amit NEM állítunk:** a formalizálás **nem** bizonyítja RH-t; a III. rész
   épp azt bizonyítja, hogy az egzisztenciális redukció ekvivalens vele. Ha a
   bíráló „RH bizonyítását" látja benne, az félreértés.

## 6. Kész prompt (angolul, másolható)

> You are asked to adversarially review a Lean 4 / Mathlib formalization. Do not
> assume its claims are correct. The artifact is the attached Lean project
> (`hilbert-polya-lean-verification.zip`), toolchain Lean 4.34.0 + Mathlib
> v4.34.0. The author claims:
> (1) the original `RiemannVerification.lean` does not compile and its
> "spectral bridge" hides the conclusion;
> (2) the corrected bridge is logically equivalent to RH
> (`bridge_iff_riemann_hypothesis`);
> (3) a genuine self-adjoint operator formulation conditionally proves RH, with
> eigenvalue realness proved from symmetry (not assumed);
> (4) an explicit diagonal model proves `RH → Nonempty HilbertPolyaRealization`,
> hence the existential realization is equivalent to RH;
> (5) all new results are `sorry`-free and depend only on
> `[propext, Classical.choice, Quot.sound]`.
>
> Please:
> (a) identify any logical gap, circularity, or hidden assumption;
> (b) check both directions of the equivalence theorem and the universe
> annotation `.{0}`, and say whether `Nonempty` captures the intended content;
> (c) determine whether any hypothesis is vacuous, unsatisfiable, or trivially
> satisfied (including the case where there are no non-trivial zeros);
> (d) flag every prose claim that is not backed by a machine-checked theorem
> (e.g. Hellinger–Toeplitz, boundedness of bounded operators);
> (e) give concrete, line-level concerns and a verdict on which claims are
> genuinely established versus merely asserted.
>
> Note: you cannot re-run the Lean kernel; state explicitly which conclusions
> would require running `./verify.sh` or an independent formalization.

## 7. Erősebb külső ellenőrzés (ha elérhető)

1. **Futtatás tiszta környezetben:** `cd lean-verify && ./verify.sh`
   (előtte `lake exe cache get`). Ez a kernel szintjén ellenőrzi a
   `sorry`-mentességet és az axiómákat.
2. **Független formalizálás:** ha valaki más is formalizálja ugyanezeket az
   állításokat, az jó keresztellenőrzés — különösen a III. rész diagonális
   modelljére.
3. **Emberi szakértő:** egy Lean/Mathlib-tapasztalt bíráló a
   `SpectralReduction*.lean` és `ExistentialReverse.lean` fájlokat érdemben
   átnézheti.
