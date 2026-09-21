import RiemannFixed
import SpectralReduction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Star.BigOperators

open Complex
open scoped ComplexConjugate BigOperators

set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

namespace RiemannProofBlueprint

/-!
# The converse direction: an explicit diagonal model

We build `ZeroIndex →₀ ℂ` (finitely supported functions on the set of non-trivial
zeros) as a (deliberately **incomplete**) inner product space and put the
diagonal operator with real entries `Im(s)` on it.  This yields the missing
direction `RiemannHypothesis → Nonempty HilbertPolyaRealization`.

The space is deliberately incomplete.  On a complete space a total symmetric
operator would be bounded (Hellinger–Toeplitz), while `Im(s)` is unbounded; this
is a classical remark and is **not** formalized here.  Consequently the converse
below is for `HilbertPolyaRealization` (total symmetric `LinearMap`, no
`CompleteSpace`) only, not for `HilbertPolyaUnboundedRealization`.
-/

/-- The index type: non-trivial zeros of the Riemann zeta function. -/
abbrev ZeroIndex : Type := {s : ℂ // IsNonTrivialZero s}

/-- The inner product, written as a single `Finsupp.sum`. -/
lemma inner_eq_sum (f g : ZeroIndex →₀ ℂ) :
    f.sum (fun z a => conj a * g z) = ∑ z ∈ f.support ∪ g.support, conj (f z) * g z := by
  rw [Finsupp.sum]
  refine Finset.sum_subset (by intro x hx; exact Finset.mem_union_left _ hx) ?_
  intro z _ hz
  have hz0 : f z = 0 := by simpa [Finsupp.mem_support_iff] using hz
  rw [hz0, map_zero, zero_mul]

lemma not_mem_support_eq_zero {f : ZeroIndex →₀ ℂ} {z : ZeroIndex} (hz : z ∉ f.support) :
    f z = 0 := by
  simpa [Finsupp.mem_support_iff] using hz

/-- `re` commutes with finite sums. -/
lemma re_sum (s : Finset ZeroIndex) (h : ZeroIndex → ℂ) :
    Complex.re (∑ z ∈ s, h z) = ∑ z ∈ s, Complex.re (h z) :=
  map_sum Complex.reAddGroupHom h s

noncomputable def preCore : PreInnerProductSpace.Core ℂ (ZeroIndex →₀ ℂ) where
  inner f g := f.sum (fun z a => conj a * g z)
  conj_inner_symm f g := by
    change conj (g.sum (fun z a => conj a * f z)) =
      f.sum (fun z a => conj a * g z)
    rw [inner_eq_sum g f, inner_eq_sum f g, Finset.union_comm g.support f.support,
      map_sum (starRingEnd ℂ)]
    apply Finset.sum_congr rfl
    intro z _
    rw [map_mul, starRingEnd_self_apply, mul_comm]
  re_inner_nonneg f := by
    change 0 ≤ Complex.re (f.sum (fun z a => conj a * f z))
    rw [inner_eq_sum f f, Finset.union_self]
    rw [re_sum]
    apply Finset.sum_nonneg
    intro z _
    rw [show Complex.re (conj (f z) * f z) = Complex.normSq (f z) from by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]]
    exact Complex.normSq_nonneg _
  add_left f g k := by
    change (f + g).sum (fun z a => conj a * k z) =
      f.sum (fun z a => conj a * k z) + g.sum (fun z a => conj a * k z)
    exact Finsupp.sum_add_index' (fun z => by simp) (fun z b₁ b₂ => by simp [add_mul])
  smul_left f g r := by
    change (r • f).sum (fun z a => conj a * g z) =
      conj r * f.sum (fun z a => conj a * g z)
    rw [Finsupp.sum_smul_index (h := fun z a => conj a * g z) (fun i => by simp),
      Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro z _
    rw [map_mul]
    ring

noncomputable def fullCore : InnerProductSpace.Core ℂ (ZeroIndex →₀ ℂ) where
  inner := preCore.inner
  conj_inner_symm := preCore.conj_inner_symm
  re_inner_nonneg := preCore.re_inner_nonneg
  add_left := preCore.add_left
  smul_left := preCore.smul_left
  definite := by
    intro f hf
    have hf' : Complex.re (∑ z ∈ f.support, conj (f z) * f z) = 0 := by
      have h : f.sum (fun z a => conj a * f z) = 0 := hf
      rw [inner_eq_sum f f, Finset.union_self] at h
      exact congr_arg Complex.re h
    have hsq : ∑ z ∈ f.support, Complex.normSq (f z) = 0 := by
      rw [re_sum] at hf'
      simpa only [show ∀ z, Complex.re (conj (f z) * f z) = Complex.normSq (f z) from fun z => by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]] using hf'
    ext z
    by_cases hz : z ∈ f.support
    · have hz0 : Complex.normSq (f z) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hsq z hz
      have : f z = 0 := Complex.normSq_eq_zero.mp hz0
      simpa using this
    · simp [not_mem_support_eq_zero hz]

noncomputable instance instNormed : NormedAddCommGroup (ZeroIndex →₀ ℂ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := ZeroIndex →₀ ℂ) (cd := fullCore)

noncomputable instance instInner : InnerProductSpace ℂ (ZeroIndex →₀ ℂ) :=
  InnerProductSpace.ofCore (𝕜 := ℂ) (F := ZeroIndex →₀ ℂ) (preCore)

/-! ## The diagonal operator -/

/-- The action of the diagonal operator on a basis vector. -/
noncomputable def diagFun (z : ZeroIndex) (a : ℂ) : ZeroIndex →₀ ℂ :=
  Finsupp.single z ((z : ℂ).im * a)

/-- The diagonal operator with real entries `Im(s)`. -/
noncomputable def diagonalOp : (ZeroIndex →₀ ℂ) →ₗ[ℂ] (ZeroIndex →₀ ℂ) where
  toFun f := f.sum diagFun
  map_add' f g := by
    change (f + g).sum diagFun = f.sum diagFun + g.sum diagFun
    exact Finsupp.sum_add_index'
      (fun z => by simp [diagFun])
      (fun z b₁ b₂ => by simp [diagFun, mul_add, Finsupp.single_add])
  map_smul' r f := by
    change (r • f).sum diagFun = r • f.sum diagFun
    rw [show (r • f).sum diagFun = f.sum (fun z a => diagFun z (r * a)) from
      Finsupp.sum_smul_index (fun z => by simp [diagFun])]
    rw [show r • f.sum diagFun = f.sum (fun z a => r • diagFun z a) from Finsupp.smul_sum]
    apply Finsupp.sum_congr
    intro z _
    simp only [diagFun, Finsupp.smul_single, smul_eq_mul]
    congr 1
    ring

lemma diagonalOp_single (z : ZeroIndex) (a : ℂ) :
    diagonalOp (Finsupp.single z a) = diagFun z a := by
  change (Finsupp.single z a).sum diagFun = diagFun z a
  exact Finsupp.sum_single_index (h := diagFun) (by simp [diagFun])

lemma diagonalOp_apply (f : ZeroIndex →₀ ℂ) (z : ZeroIndex) :
    diagonalOp f z = (z : ℂ).im * f z := by
  change (f.sum diagFun) z = _
  rw [Finsupp.sum_apply, Finsupp.sum]
  by_cases hz : z ∈ f.support
  · rw [Finset.sum_eq_single z]
    · simp [diagFun]
    · intro b _ hbz
      simp [diagFun, Finsupp.single_eq_of_ne hbz.symm]
    · intro hznot
      exact absurd hz hznot
  · rw [not_mem_support_eq_zero hz, mul_zero]
    apply Finset.sum_eq_zero
    intro a ha
    simp only [diagFun]
    exact Finsupp.single_eq_of_ne (fun hza : z = a => hz (hza.symm ▸ ha))

lemma inner_apply_eq (f g : ZeroIndex →₀ ℂ) :
    inner ℂ f g = ∑ z ∈ f.support ∪ g.support, conj (f z) * g z :=
  inner_eq_sum f g

lemma inner_apply_eq_of_subset {f g : ZeroIndex →₀ ℂ} {s : Finset ZeroIndex}
    (hf : f.support ⊆ s) (hg : g.support ⊆ s) :
    inner ℂ f g = ∑ z ∈ s, conj (f z) * g z := by
  rw [inner_apply_eq]
  exact Finset.sum_subset (Finset.union_subset hf hg) (by
    intro z _ hz
    rw [Finset.mem_union, not_or] at hz
    rw [not_mem_support_eq_zero hz.1, map_zero, zero_mul])

lemma support_diagonalOp_subset (f : ZeroIndex →₀ ℂ) :
    (diagonalOp f).support ⊆ f.support := by
  intro z hz
  by_contra hzf
  rw [Finsupp.mem_support_iff] at hz
  rw [diagonalOp_apply, not_mem_support_eq_zero hzf, mul_zero] at hz
  exact hz rfl

/-- **The diagonal operator is symmetric**, because its eigenvalues `Im(s)` are real. -/
lemma diagonalOp_symmetric : diagonalOp.IsSymmetric := by
  intro f g
  have hterm : ∀ z, conj ((diagonalOp f) z) * g z = conj (f z) * ((diagonalOp g) z) := by
    intro z
    rw [diagonalOp_apply, diagonalOp_apply, map_mul, Complex.conj_ofReal]
    ring
  have hU1 : (diagonalOp f).support ⊆ f.support ∪ g.support :=
    Finset.Subset.trans (support_diagonalOp_subset f) Finset.subset_union_left
  have hU2 : g.support ⊆ f.support ∪ g.support := Finset.subset_union_right
  have hU3 : f.support ⊆ f.support ∪ g.support := Finset.subset_union_left
  have hU4 : (diagonalOp g).support ⊆ f.support ∪ g.support :=
    Finset.Subset.trans (support_diagonalOp_subset g) Finset.subset_union_right
  rw [inner_apply_eq_of_subset hU1 hU2, inner_apply_eq_of_subset hU3 hU4]
  apply Finset.sum_congr rfl
  intro z _
  exact hterm z

/-! ## The realisation -/

noncomputable def diagonalRealization (h : RiemannHypothesis) : HilbertPolyaRealization where
  𝓗 := ZeroIndex →₀ ℂ
  H := diagonalOp
  is_symmetric := diagonalOp_symmetric
  spectrum_matches := by
    intro s hs
    refine ⟨Finsupp.single ⟨s, hs⟩ 1, Finsupp.single_ne_zero.mpr one_ne_zero,
      (s.im : ℂ), ?_, ?_⟩
    · simp [diagonalOp_single, Finsupp.smul_single, diagFun]
    · have hsre : s.re = 1 / 2 := h s hs
      apply Complex.ext <;> simp [hsre]

/-- **Converse direction**: if the Riemann Hypothesis holds, the Hilbert–Pólya
realization exists — the diagonal operator on finitely supported sequences has
the imaginary parts of the zeros as real eigenvalues. -/
theorem nonempty_realization_of_riemann_hypothesis (h : RiemannHypothesis) :
    Nonempty HilbertPolyaRealization.{0} :=
  ⟨diagonalRealization h⟩

/-- **The realization hypothesis is equivalent to the Riemann Hypothesis.**
Forward: symmetry forces the eigenvalues to be real.  Backward: the explicit
diagonal model above.

This is a statement about the one structure `HilbertPolyaRealization` (a total
symmetric `LinearMap` on a not-necessarily-complete inner product space).  It is
not proved for `HilbertPolyaUnboundedRealization`, and it does not show that every
existential spectral hypothesis is equivalent to RH (adding `[CompleteSpace 𝓗]` to
the structure would give a strictly stronger, in fact unsatisfiable, hypothesis).
What it shows is that *this* abstract existence hypothesis carries no information
beyond RH; the open content is the identification of a concrete arithmetic
operator. -/
theorem realization_iff_riemann_hypothesis :
    Nonempty HilbertPolyaRealization.{0} ↔ RiemannHypothesis :=
  ⟨fun ⟨R⟩ => riemann_hypothesis_from_selfadjoint_realization R,
   nonempty_realization_of_riemann_hypothesis⟩

#print axioms RiemannProofBlueprint.preCore
#print axioms RiemannProofBlueprint.diagonalOp_symmetric
#print axioms RiemannProofBlueprint.nonempty_realization_of_riemann_hypothesis
#print axioms RiemannProofBlueprint.realization_iff_riemann_hypothesis

end RiemannProofBlueprint
