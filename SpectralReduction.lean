import RiemannFixed
import Mathlib.Analysis.InnerProductSpace.Spectrum

open Complex
open scoped ComplexConjugate

set_option linter.style.haveILetI false

namespace RiemannProofBlueprint

/-!
# A genuine Hilbert–Pólya spectral reduction

Unlike `HilbertPolyaSpectralBridge`, the hypothesis below is a *structural*
statement about an actual **symmetric** linear operator on a complex inner product
space.  The space is not required to be complete and the operator is everywhere
defined, so this is symmetry (`LinearMap.IsSymmetric`), not self-adjointness in the
Hilbert-space sense; the unbounded self-adjoint formulation on a Hilbert space is in
`SpectralReductionUnbounded.lean`.  The realness of the eigenvalue is **not**
assumed: it is a theorem, proved from symmetry using Mathlib's spectral theory.
-/

/-- A Hilbert–Pólya realization by a symmetric operator: a total symmetric linear
operator `H` on a complex inner product space (not necessarily complete) whose
eigenvalues `μ` — a priori *complex* — realize the non-trivial zeros via
`s = 1/2 + I * μ`.  The condition is one-sided: every zero yields an eigenvector,
nothing is required of the remaining spectrum.  (The theorem below is named
`riemann_hypothesis_from_selfadjoint_realization` for historical reasons; the
hypothesis is symmetry.) -/
structure HilbertPolyaRealization where
  (𝓗 : Type*)
  [instNormed : NormedAddCommGroup 𝓗]
  [instInner : InnerProductSpace ℂ 𝓗]
  (H : 𝓗 →ₗ[ℂ] 𝓗)
  (is_symmetric : H.IsSymmetric)
  (spectrum_matches : ∀ (s : ℂ), IsNonTrivialZero s →
    ∃ (ψ : 𝓗), ψ ≠ 0 ∧ ∃ (μ : ℂ), H ψ = μ • ψ ∧ s = (1 / 2 : ℂ) + I * μ)

/--
**Spectral fact, proved** (not assumed): every eigenvalue of a symmetric operator
is real.  This is exactly the step that the previous scalar bridge smuggled into
its hypothesis via cancellation of `norm_sq`.
-/
lemma eigenvalue_conj_eq_self {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {H : 𝓗 →ₗ[ℂ] 𝓗} (hH : H.IsSymmetric) {ψ : 𝓗} (hψ : ψ ≠ 0) {μ : ℂ}
    (h : H ψ = μ • ψ) : conj μ = μ := by
  have hvec : Module.End.HasEigenvector H μ ψ := by
    rw [Module.End.hasEigenvector_iff]
    exact ⟨by rwa [Module.End.mem_eigenspace_iff], hψ⟩
  exact hH.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector hvec)

/--
**Main theorem**: the Riemann Hypothesis follows from a symmetric-operator
Hilbert–Pólya realization.  Note that `μ` is produced as a *complex* eigenvalue by
`spectrum_matches`; its realness is derived, not assumed.
-/
theorem riemann_hypothesis_from_selfadjoint_realization
    (R : HilbertPolyaRealization) : RiemannHypothesis := by
  letI := R.instNormed
  letI := R.instInner
  intro s hs
  rcases R.spectrum_matches s hs with ⟨ψ, hψ, μ, heig, rfl⟩
  have hμ : conj μ = μ := eigenvalue_conj_eq_self R.is_symmetric hψ heig
  have him : μ.im = 0 := im_eq_zero_of_conj_eq hμ
  simp [him]

/--
**An operator that is not symmetric.**  The operator `z ↦ I * z` on `ℂ` has the
non-real eigenvalue `I`, hence (by `eigenvalue_conj_eq_self`) it is not symmetric.
This illustrates that the realness conclusion comes from the symmetry hypothesis —
in contrast to the earlier scalar bridge, where realness was built in.

It does **not** prove that the `is_symmetric` field is logically indispensable to
the reduction; that would require inhabiting `HilbertPolyaRealization` without the
field and without RH (easy, e.g. the diagonal operator with entries
`-I * (z - 1/2)` on `ZeroIndex →₀ ℂ`, but not formalized here).
-/
theorem not_symmetric_mul_I : ¬ (I • (1 : ℂ →ₗ[ℂ] ℂ)).IsSymmetric := by
  intro hsym
  have hμ : conj (I : ℂ) = I :=
    eigenvalue_conj_eq_self hsym (by norm_num : (1 : ℂ) ≠ 0) (by simp)
  have him : (I : ℂ).im = 0 := im_eq_zero_of_conj_eq hμ
  norm_num at him

#print axioms RiemannProofBlueprint.eigenvalue_conj_eq_self
#print axioms RiemannProofBlueprint.riemann_hypothesis_from_selfadjoint_realization
#print axioms RiemannProofBlueprint.not_symmetric_mul_I

end RiemannProofBlueprint
