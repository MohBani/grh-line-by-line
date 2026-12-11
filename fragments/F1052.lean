-- Excerpt of grh-compact New/RealPlace/GramSection.lean:42 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.GramSection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Matrix Complex Fin IsHermInvolution MatMul
variable {𝔰 : Shape} {Z : 𝔰.FrameMat} (h : Z ∈ 𝔰.openCell)
attribute [local simp] sum_univ_castSucc diagonal_apply Matrix.mul_apply actOnCols diagLast
  splitGram middleGram inclMatrix cornerDefect_pos Real.sqrt_eq_zero' frameGram prod_univ_castSucc
  conjTranspose_nonsing_inv Fin.ne_of_gt isUnit_iff_isUnit_det forall_fin_succ'
attribute [local simp ←] ext_iff
attribute [-simp] fromCols_mul_fromBlocks conjTranspose_fromCols_eq_fromRows_conjTranspose

@[fun_prop] lemma excerpt_measurable_gramSection : Measurable (@gramSection 𝔰) :=
  .subtype_mk (measurable_comap_iff.2 (by
  exact ContinuousOn.measurable_piecewise (@differentiableAt_sectionMatrix _ · ·
    |>.continuousAt.continuousWithinAt) (by fun_prop) isOpen_openCell.measurableSet))
