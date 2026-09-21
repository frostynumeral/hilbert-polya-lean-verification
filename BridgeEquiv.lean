import RiemannVerification

open Complex

namespace RiemannProofBlueprint

/--
If the Riemann Hypothesis holds, then the Hilbert–Pólya spectral bridge is
inhabited: for every non-trivial zero `s` take the *real* eigenvalue
`λ = Im(s)` and squared norm `1`. This is the missing converse direction.
-/
theorem nonempty_bridge_of_riemann_hypothesis (h : RiemannHypothesis) :
    Nonempty HilbertPolyaSpectralBridge := by
  refine ⟨⟨fun s hs => ?_⟩⟩
  refine ⟨(s.im : ℂ), 1, by norm_num, ?_, ?_⟩
  · -- Hermitian symmetry: `conj λ = λ` because `λ` is a real number.
    simp
  · -- Decomposition: `s = 1/2 + I * λ` follows from `s.re = 1/2`.
    have hsre : s.re = 1 / 2 := h s hs
    calc s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
      _ = (1 / 2 : ℂ) + I * (s.im : ℂ) := by rw [hsre]; ring

/--
The Hilbert–Pólya spectral bridge hypothesis is *logically equivalent* to the
Riemann Hypothesis. Consequently, assuming `HilbertPolyaSpectralBridge` assumes
the very conclusion of the Riemann Hypothesis.
-/
theorem bridge_iff_riemann_hypothesis :
    Nonempty HilbertPolyaSpectralBridge ↔ RiemannHypothesis :=
  ⟨fun ⟨b⟩ => riemann_hypothesis_from_spectral_bridge b,
   nonempty_bridge_of_riemann_hypothesis⟩

#print axioms RiemannProofBlueprint.bridge_iff_riemann_hypothesis

end RiemannProofBlueprint
