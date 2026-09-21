import RiemannFixed
import Mathlib.Analysis.InnerProductSpace.LinearPMap

open Complex
open scoped ComplexConjugate

set_option linter.style.haveILetI false

namespace RiemannProofBlueprint

/-!
# The genuinely unbounded Hilbert–Pólya spectral reduction

The imaginary parts of the non-trivial zeros are unbounded, so no *bounded*
self-adjoint operator can realize them (a bounded operator has bounded
spectrum).  The faithful Hilbert–Pólya setup therefore uses a partial, possibly
unbounded, self-adjoint operator `H : 𝓗 →ₗ.[ℂ] 𝓗` (`LinearPMap`), whose domain
is automatically dense by self-adjointness.
-/

/-- A faithful Hilbert–Pólya realization by a possibly **unbounded** self-adjoint
operator.  Eigenvalues `μ` are complex a priori. -/
structure HilbertPolyaUnboundedRealization where
  (𝓗 : Type*)
  [instNormed : NormedAddCommGroup 𝓗]
  [instInner : InnerProductSpace ℂ 𝓗]
  [instComplete : CompleteSpace 𝓗]
  (H : 𝓗 →ₗ.[ℂ] 𝓗)
  (is_self_adjoint : IsSelfAdjoint H)
  (spectrum_matches : ∀ (s : ℂ), IsNonTrivialZero s →
    ∃ (ψ : 𝓗) (hψ : ψ ∈ H.domain), ψ ≠ 0 ∧
      ∃ (μ : ℂ), (H ⟨ψ, hψ⟩ : 𝓗) = μ • ψ ∧ s = (1 / 2 : ℂ) + I * μ)

/--
**Spectral fact, proved**: every eigenvalue of a self-adjoint (possibly
unbounded) operator is real.  Realness is derived from the inner-product
symmetry relation `⟪A x, y⟫ = ⟪x, A y⟫`, not assumed.
-/
lemma eigenvalue_conj_eq_self_unbounded {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {A : 𝓗 →ₗ.[ℂ] 𝓗} (hA : IsSelfAdjoint A)
    {ψ : 𝓗} (hψ : ψ ∈ A.domain) (hψ0 : ψ ≠ 0) {μ : ℂ}
    (h : (A ⟨ψ, hψ⟩ : 𝓗) = μ • ψ) : conj μ = μ := by
  have hdense : Dense (A.domain : Set 𝓗) := hA.dense_domain
  have hfa : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint (T := A) hdense
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h
  have hinner := hfa ⟨ψ, hψ⟩ ⟨ψ, hψ⟩
  have h3 : inner ℂ (A ⟨ψ, hψ⟩ : 𝓗) ψ = inner ℂ ψ (A ⟨ψ, hψ⟩ : 𝓗) := by
    simpa only [Submodule.coe_inner] using hinner
  have h1 : inner ℂ (A ⟨ψ, hψ⟩ : 𝓗) ψ = conj μ * inner ℂ ψ ψ := by
    rw [h, inner_smul_left]
  have h2 : inner ℂ ψ (A ⟨ψ, hψ⟩ : 𝓗) = μ * inner ℂ ψ ψ := by
    rw [h, inner_smul_right]
  have hn : inner ℂ ψ ψ ≠ 0 := by
    rwa [inner_self_ne_zero]
  have heq : conj μ * inner ℂ ψ ψ = μ * inner ℂ ψ ψ := by rw [← h1, h3, h2]
  exact mul_right_cancel₀ hn heq

/-- **Main theorem**: the Riemann Hypothesis follows from a faithful
Hilbert–Pólya realization by an unbounded self-adjoint operator. -/
theorem riemann_hypothesis_from_unbounded_realization
    (R : HilbertPolyaUnboundedRealization) : RiemannHypothesis := by
  letI := R.instNormed
  letI := R.instInner
  letI := R.instComplete
  intro s hs
  rcases R.spectrum_matches s hs with ⟨ψ, hψ, hψ0, μ, heig, rfl⟩
  have hμ : conj μ = μ :=
    eigenvalue_conj_eq_self_unbounded R.is_self_adjoint hψ hψ0 heig
  have him : μ.im = 0 := im_eq_zero_of_conj_eq hμ
  simp [him]

#print axioms RiemannProofBlueprint.eigenvalue_conj_eq_self_unbounded
#print axioms RiemannProofBlueprint.riemann_hypothesis_from_unbounded_realization

end RiemannProofBlueprint
