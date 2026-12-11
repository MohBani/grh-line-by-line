-- Excerpt of grh-compact New/RealPlace/GramSection.lean:57 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.GramSection

open Matrix Complex Fin IsHermInvolution MatMul
variable {𝔰 : Shape} {Z : 𝔰.FrameMat} (h : Z ∈ 𝔰.openCell)
attribute [local simp] sum_univ_castSucc diagonal_apply Matrix.mul_apply actOnCols diagLast
  splitGram middleGram inclMatrix cornerDefect_pos Real.sqrt_eq_zero' frameGram prod_univ_castSucc
  conjTranspose_nonsing_inv Fin.ne_of_gt isUnit_iff_isUnit_det forall_fin_succ'
attribute [local simp ←] ext_iff
include h

lemma excerpt_gramSection_eventuallyEq : (gramSection ·|>.1.1) =ᶠ[nhds Z] sectionMatrix :=
  .mono (isOpen_openCell.mem_nhds h) (@coe_gramSection _)
