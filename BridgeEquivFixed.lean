import RiemannFixed

open Complex

namespace RiemannProofBlueprint

/--
If the Riemann Hypothesis holds, then the Hilbert–Pólya spectral bridge is
inhabited: for every non-trivial zero `s` take the *real* eigenvalue
`lam = Im(s)` and squared norm `1`. This is the converse direction that the
"blueprint" file never proves.
-/
theorem nonempty_bridge_of_riemann_hypothesis (h : RiemannHypothesis) :
    Nonempty HilbertPolyaSpectralBridge := by
  refine ⟨⟨fun s hs => ?_⟩⟩
  refine ⟨(s.im : ℂ), 1, by norm_num, ?_, ?_⟩
  · -- Hermitian symmetry: `star lam = lam` since `lam` is real.
    simp
  · -- Decomposition: `s = 1/2 + I * lam` follows from `s.re = 1/2`.
    have hsre : s.re = 1 / 2 := h s hs
    apply Complex.ext <;> simp [hsre]

/--
The bridge hypothesis is *logically equivalent* to the Riemann Hypothesis:
assuming `HilbertPolyaSpectralBridge` assumes the conclusion.
-/
theorem bridge_iff_riemann_hypothesis :
    Nonempty HilbertPolyaSpectralBridge ↔ RiemannHypothesis :=
  ⟨fun ⟨b⟩ => riemann_hypothesis_from_spectral_bridge b,
   nonempty_bridge_of_riemann_hypothesis⟩

#print axioms RiemannProofBlueprint.nonempty_bridge_of_riemann_hypothesis
#print axioms RiemannProofBlueprint.bridge_iff_riemann_hypothesis

end RiemannProofBlueprint
