-- Excerpt of grh-compact New/RealPlace/GramSectionBounds.lean:63 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.GramSectionBounds

noncomputable section
open Matrix Function Fin Metric Real Complex Norms.L2Operator Shape
variable {𝔰 : Shape} (x) (Z : 𝔰.FrameMat)
variable (W := Zᴴ) (s := (1 - invCorner Z * invCorner W).sqrt)
variable {Z} (h : Z ∈ 𝔰.openCell)
attribute [local simp] gramDiscReal frameDisc cornerDefect mul_conj' forall_fin_succ' diagLast
  l2_opNorm_conjTranspose openCell invCorner
  dist_eq_norm isUnit_iff_isUnit_det slitPlane_ne_zero mem_slitPlane_of_norm_lt_one Complex.sqrt
attribute [local simp ←] conjTranspose_nonsing_inv ofReal_pow

@[fun_prop] lemma excerpt_continuous_gramDiscReal :
  Continuous (@gramDiscReal 𝔰) := by fun_prop [gramDiscReal, frameDisc, leadingMinor]

end
