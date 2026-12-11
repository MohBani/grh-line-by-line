-- Excerpt of grh-compact New/RealPlace/FrameNorm.lean:25 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FrameNorm

open CStarRing Finset InnerProductSpace MatMul Matrix Subgroup WithLp Norms.L2Operator
variable {𝔰 : Shape} (a) {y s : 𝔰.G₁} (x y' : 𝔰.G₁) {M} (a' b)

lemma excerpt_norm_frameVector_le : ‖frameVector y a‖ ≤ ‖y.1.1‖ := by
  simpa [↓U.norm_inv, frameVector] using! y⁻¹.1.1.l2_opNorm_mulVec (.single _ 1)
