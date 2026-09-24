# Hilbert–Pólya Spectral Reduction — Lean 4 / Mathlib formalization

Machine-checked Lean 4 formalization of the **conditional** Hilbert–Pólya spectral
reduction for the Riemann Hypothesis, plus an explicit diagonal model proving that
the existential form of the **symmetric-operator** realization hypothesis
(`HilbertPolyaRealization`, a total symmetric `LinearMap` on a not-necessarily-complete
inner product space) is *equivalent* to RH. No converse is proved for the unbounded
self-adjoint version.

## What is in here

| file | content |
|---|---|
| `RiemannVerification.lean` | the original pasted blueprint (does **not** compile; kept for the record) |
| `RiemannFixed.lean` | minimally corrected version; compiles, `#print axioms` clean |
| `BridgeEquivFixed.lean` | `Nonempty HilbertPolyaSpectralBridge ↔ RiemannHypothesis` |
| `SpectralReduction.lean` | spectral reduction from a symmetric `LinearMap`; the eigenvalue realness is a *theorem*; example `not_symmetric_mul_I` of a non-symmetric operator with a non-real eigenvalue |
| `SpectralReductionUnbounded.lean` | unbounded self-adjoint version (`LinearPMap`, `IsSelfAdjoint`, `CompleteSpace`); forward direction `→ RH` only, no converse proved |
| `ExistentialReverse.lean` | explicit diagonal model on finitely supported sequences: `RH → Nonempty HilbertPolyaRealization` and the equivalence `Nonempty HilbertPolyaRealization.{0} ↔ RH` (symmetric `LinearMap` structure only) |
| `RiemannHypothesisBridge.lean` | proves the package's open-strip `RiemannHypothesis` is equivalent to Mathlib's `_root_.RiemannHypothesis`, and restates the equivalences for Mathlib's version |
| `VERIFICATION.md` | full report (Hungarian) with all axiom outputs |
| `verify.sh` | runs all seven checks |
| `logs/` | raw build and `#print axioms` outputs |

## Main results (all `sorry`-free)

```lean
-- trivial scalar "bridge": logically (propositionally) equivalent to RH
bridge_iff_riemann_hypothesis : Nonempty HilbertPolyaSpectralBridge ↔ RiemannHypothesis

-- spectral reduction from a symmetric operator (realness of eigenvalue is proved, not assumed)
riemann_hypothesis_from_selfadjoint_realization :
    HilbertPolyaRealization → RiemannHypothesis

-- the converse: explicit diagonal model, and the existential equivalence
-- (for the symmetric LinearMap structure HilbertPolyaRealization; not for the unbounded one)
realization_iff_riemann_hypothesis :
    Nonempty HilbertPolyaRealization.{0} ↔ RiemannHypothesis

-- the package's RiemannHypothesis (zeros in the open strip) is Mathlib's RiemannHypothesis
riemannHypothesis_iff_mathlib : RiemannHypothesis ↔ _root_.RiemannHypothesis
realization_iff_mathlib_riemannHypothesis :
    Nonempty HilbertPolyaRealization.{0} ↔ _root_.RiemannHypothesis
```

Note: `RiemannHypothesis` inside `namespace RiemannProofBlueprint` is the package's own
definition (zeros with `0 < Re s < 1`), which shadows Mathlib's `_root_.RiemannHypothesis`.
`RiemannHypothesisBridge.lean` proves the two equivalent; the non-trivial direction is that
`ζ` has no zeros with `Re s ≤ 0` other than `-2(n+1)`, via the functional equation of
`completedRiemannZeta` and `riemannZeta_ne_zero_of_one_le_re`.

Every theorem depends only on the standard Lean/Mathlib axioms
`[propext, Classical.choice, Quot.sound]` — no `sorryAx`.

## Reproduce

```bash
cd lean-verify
./verify.sh
```

Environment used: **Lean 4.34.0** (`leanprover/lean4:v4.34.0`),
**Mathlib v4.34.0**, elan 4.2.4.

## Point of the formalization

* The original blueprint's `HilbertPolyaSpectralBridge` is logically **equivalent**
  to RH: it hides the conclusion in its hypothesis (and, as pasted, it does not
  even parse against current Mathlib).
* The genuine versions replace the scalar cancellation by an actual operator: a
  symmetric `LinearMap` (`SpectralReduction.lean`) or an unbounded self-adjoint
  `LinearPMap` on a Hilbert space (`SpectralReductionUnbounded.lean`). In both,
  eigenvalue realness is proved from symmetry / self-adjointness (Mathlib spectral
  theory), not assumed. The machine-checked example `not_symmetric_mul_I` shows that
  `z ↦ I·z` on `ℂ` has the non-real eigenvalue `I` and is therefore not symmetric,
  illustrating that the realness conclusion comes from the symmetry hypothesis. It does
  **not** prove that the `is_symmetric` field is logically indispensable to the
  reduction (that would require inhabiting the structure without that field and
  without RH; this is easy but not formalized).
* On a Hilbert space the operator must be unbounded: imaginary parts of zeros are
  unbounded, while a bounded operator has bounded spectrum; moreover an
  everywhere-defined symmetric operator on a complete space is automatically bounded
  (Hellinger–Toeplitz). These are classical facts and are **not** formalized here
  (Mathlib v4.34.0 does not even contain the unboundedness of the zero ordinates).
* The *existential* form of the symmetric-operator realization is **provably
  equivalent** to RH (`realization_iff_riemann_hypothesis`, via the explicit diagonal
  model on the deliberately incomplete space `ZeroIndex →₀ ℂ`). This is a theorem
  about the one structure `HilbertPolyaRealization`. It is **not** proved for
  `HilbertPolyaUnboundedRealization`, and it does not show that every existential
  spectral hypothesis is equivalent to RH: e.g. adding `[CompleteSpace 𝓗]` to the
  structure yields an existential hypothesis that is unsatisfiable (Hellinger–Toeplitz
  plus unbounded ordinates), hence strictly stronger than RH. What the equivalence does
  show is that *this* abstract existence hypothesis carries no information beyond RH;
  the open content is identifying a **concrete arithmetic** Hilbert–Pólya operator.

## Status: Completed / Educational Formalization Experiment.

## License

Code: MIT (see `LICENSE`). This project depends on Mathlib (Apache-2.0).
