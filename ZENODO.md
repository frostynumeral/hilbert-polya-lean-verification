# Feltöltés Zenodóra — útmutató

## Mit tölts fel?

**Egyetlen fájlt:** `hilbert-polya-lean-verification-v2.zip`

Ez a `lean-verify/` projekt teljes, önmagát leíró csomagja: a Lean-források, a
jegyzőkönyv, a reprodukáló szkript, a `lakefile.toml` / `lean-toolchain` /
`lake-manifest.json` és a nyers build-logok. A nehéz könyvtárakat
(`.elan`, `.lake`, `.mathlib-cache`, több GB) **nem** tartalmazza — azokat a
`lake exe cache get` újra letölti.

Ha inkább egyenként töltenél fel, akkor ezek a fontos fájlok (fontossági
sorrendben):

1. `VERIFICATION.md` — a teljes jegyzőkönyv (ez a „cikk" szerepét tölti be)
2. `ExistentialReverse.lean` — a fő új eredmény (egzisztenciális ekvivalencia a
   szimmetrikus `LinearMap` struktúrára)
3. `SpectralReduction.lean` és `SpectralReductionUnbounded.lean`
4. `RiemannFixed.lean`, `BridgeEquivFixed.lean`, `RiemannHypothesisBridge.lean`
   (az utóbbi köti össze a csomag `RiemannHypothesis`-ét a Mathlib
   `_root_.RiemannHypothesis`-ével)
5. `verify.sh`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`
6. `logs/` (nyers axiómakimenetek)
7. `RiemannVerification.lean` — csak a teljesség kedvéért (ez a hibás eredeti)

A zip feltöltése az ajánlott, mert a Zenodo fájljai külön-külön nem őrzik meg a
könyvtárszerkezetet.

## Zenodo-metaadatok (másolható)

- **Title:** *A Machine-Checked Hilbert–Pólya Spectral Reduction for the Riemann
  Hypothesis and the Equivalence of Its Existential Form with RH (Lean 4 / Mathlib)*
- **Resource type:** Software (a `VERIFICATION.md` miatt akár Software + „Other report")
- **Authors:** a te neved (és esetleg közreműködők)
- **Description (EN), v3-hoz:**

  > This record contains a Lean 4 / Mathlib project (`hilbert-polya-lean-verification-v2.zip`)
  > that formalizes and machine-checks the conditional spectral reduction of the Riemann
  > Hypothesis (RH) in the spirit of the Hilbert–Pólya conjecture, and then determines
  > exactly how much information such a reduction carries.
  >
  > Contents and results:
  >
  > 1. The blueprint file from the previous versions of this record
  >    (`RiemannVerification.lean`, formerly `Riemann_v2_en.lean`) does not compile against
  >    Mathlib v4.34.0. It uses the removed name `conj` and the reserved token `λ` as an
  >    identifier, and Lean replaces the failed proofs by `sorryAx`. It is kept in the
  >    package for the record only; the earlier claim that it was verified and sorry-free
  >    is withdrawn.
  >
  > 2. A minimally corrected version compiles, and the "spectral bridge" hypothesis of the
  >    blueprint is proved to be logically equivalent to RH (`bridge_iff_riemann_hypothesis`).
  >    The bridge assumes its own conclusion.
  >
  > 3. A genuine operator formulation replaces the scalar cancellation: a symmetric linear
  >    operator on a complex inner product space (`SpectralReduction.lean`), and an unbounded
  >    self-adjoint operator on a Hilbert space (`SpectralReductionUnbounded.lean`). In both,
  >    the eigenvalue is a priori complex and its realness is a proved theorem derived from
  >    symmetry, not an assumption. Both imply RH.
  >
  > 4. An explicit diagonal model on finitely supported sequences indexed by the non-trivial
  >    zeros proves the converse for the symmetric-operator structure, giving
  >    `Nonempty HilbertPolyaRealization ↔ RiemannHypothesis`. This is a theorem about that
  >    one structure. No converse is proved for the unbounded self-adjoint version, and the
  >    result does not imply that every existential spectral hypothesis is equivalent to RH.
  >    What it shows is that this abstract existence hypothesis carries no information beyond
  >    RH itself; the open content of the Hilbert–Pólya program is the identification of a
  >    concrete arithmetic operator.
  >
  > 5. The package's statement of RH, quantifying over zeros in the open critical strip, is
  >    proved equivalent to Mathlib's `RiemannHypothesis` (`RiemannHypothesisBridge.lean`).
  >    The non-trivial direction is that ζ has no zeros with non-positive real part other
  >    than the trivial ones, obtained from the functional equation of the completed zeta
  >    function.
  >
  > All new results are free of `sorry` and depend only on the standard axioms `propext`,
  > `Classical.choice`, and `Quot.sound`, as shown by `#print axioms` output in the included
  > logs. Classical facts used only in the prose, such as the Hellinger–Toeplitz theorem and
  > the unboundedness of the zero ordinates, are marked as not formalized.
  >
  > Reproduction: `cd lean-verify && lake exe cache get && ./verify.sh`. Toolchain: Lean 4.34.0,
  > Mathlib v4.34.0 (commit 5ed2965256430c3649e86755f9576b54eca72435). The results were
  > independently reproduced in a clean environment on 2026-09-21.
  >
  > SHA-256 of the archive: <fill in from SHA256SUMS.txt after zipping — the hash cannot be
  > stored inside the archive itself>
  >
  > This is version 3 of the record and supersedes versions 1 and 2, which contained only the
  > non-compiling blueprint file.

- **Description (HU):** a `VERIFICATION.md` tartalma kivonatban.
- **Keywords:** Riemann hypothesis, Hilbert–Pólya conjecture, Lean 4, Mathlib,
  formal verification, spectral theory, self-adjoint operator
- **License:** válassz (javaslat: MIT a kódra, CC-BY-4.0 a szövegre)
- **Version:** `3` (a rekord korábbi v1/v2 verziói csak a nem forduló blueprintet tartalmazták)
- **Related identifiers:** a Mathlib commit (`5ed2965256430c3649e86755f9576b54eca72435`)
  és a Lean 4.34.0 release.

## Lépések

1. Jelentkezz be a <https://zenodo.org>-ra.
2. **New upload** → húzd be a `hilbert-polya-lean-verification-v2.zip` fájlt.
3. Töltsd ki a fenti metaadatokat; a **Title** és **Authors** kötelező.
4. (Opcionális) állítsd be a licencet és a verziót, majd **Publish**.
5. A publikálás után kapsz egy **DOI**-t; azt illeszd be ide, illetve a
   `README.md`-be.

## Fájlok ellenőrző összege

A zip SHA-256 lenyomata a csomagon **kívül** található
(`SHA256SUMS.txt`), mert egy archívum nem tartalmazhatja a saját lenyomatát:

```bash
sha256sum hilbert-polya-lean-verification-v2.zip
```
