import RiemannFixed
import BridgeEquivFixed
import ExistentialReverse
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Complex

namespace RiemannProofBlueprint

/-!
# Bridge to Mathlib's `RiemannHypothesis`

`RiemannFixed.lean` defines `RiemannProofBlueprint.RiemannHypothesis` by quantifying over
zeros in the open critical strip `0 < Re s < 1`.  Mathlib already provides
`_root_.RiemannHypothesis`, quantifying over *all* zeros except the trivial ones
`-2 (n + 1)` and the junk point `s = 1`.  Inside this namespace the bare name
`RiemannHypothesis` refers to the local definition, so every theorem of the package is
stated for the open-strip version.

This file proves the two are equivalent.  The non-trivial direction is that `ζ` has no
zeros with `Re s ≤ 0` other than the trivial ones, which follows from the functional
equation of the completed zeta function and the non-vanishing of `ζ` on `Re s ≥ 1`.
-/

/-- `ζ` has no zeros in the closed left half-plane `Re s ≤ 0` except the trivial zeros
`s = -2 (n + 1)`. -/
lemma riemannZeta_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0)
    (hs' : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : riemannZeta s ≠ 0 := by
  intro hζ
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [riemannZeta_zero] at hζ
    norm_num at hζ
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hζ
  rcases hζ with hΛ | hΓ
  · -- the completed zeta function vanishes at `s`, hence at `1 - s` where `ζ ≠ 0`
    have h1s : (1 - s) ≠ 0 := by
      intro h
      have := congr_arg Complex.re h
      simp at this
      linarith
    have hre : 1 ≤ (1 - s).re := by
      simp
      linarith
    have hζ' : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s, completedRiemannZeta_one_sub, hΛ, zero_div]
    exact riemannZeta_ne_zero_of_one_le_re hre hζ'
  · -- the Gamma factor vanishes only at `s = -2n`; `n = 0` is excluded by `s ≠ 0`
    rw [Gammaℝ_eq_zero_iff] at hΓ
    obtain ⟨n, hn⟩ := hΓ
    rcases n with _ | m
    · simp at hn
      exact hs0 hn
    · exact hs' ⟨m, by rw [hn]; push_cast; ring⟩

/-- The package's open-strip `RiemannHypothesis` is equivalent to Mathlib's
`_root_.RiemannHypothesis`. -/
theorem riemannHypothesis_iff_mathlib : RiemannHypothesis ↔ _root_.RiemannHypothesis := by
  constructor
  · intro h s hζ htriv hs1
    rcases lt_or_ge 0 s.re with hpos | hnonpos
    · rcases lt_or_ge s.re 1 with hlt | hge
      · exact h s ⟨hζ, hpos, hlt⟩
      · exact absurd hζ (riemannZeta_ne_zero_of_one_le_re hge)
    · exact absurd hζ (riemannZeta_ne_zero_of_re_nonpos hnonpos htriv)
  · intro h s hs
    obtain ⟨hζ, hpos, hlt⟩ := hs
    refine h s hζ ?_ ?_
    · rintro ⟨n, rfl⟩
      simp at hpos
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    · rintro rfl
      simp at hlt

/-- Consequently the main equivalences of the package hold verbatim for Mathlib's
statement of the Riemann Hypothesis. -/
theorem realization_iff_mathlib_riemannHypothesis :
    Nonempty HilbertPolyaRealization.{0} ↔ _root_.RiemannHypothesis :=
  realization_iff_riemann_hypothesis.trans riemannHypothesis_iff_mathlib

theorem bridge_iff_mathlib_riemannHypothesis :
    Nonempty HilbertPolyaSpectralBridge ↔ _root_.RiemannHypothesis :=
  bridge_iff_riemann_hypothesis.trans riemannHypothesis_iff_mathlib

#print axioms RiemannProofBlueprint.riemannZeta_ne_zero_of_re_nonpos
#print axioms RiemannProofBlueprint.riemannHypothesis_iff_mathlib
#print axioms RiemannProofBlueprint.realization_iff_mathlib_riemannHypothesis
#print axioms RiemannProofBlueprint.bridge_iff_mathlib_riemannHypothesis

end RiemannProofBlueprint
