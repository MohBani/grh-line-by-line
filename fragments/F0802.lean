-- Excerpt of grh-compact New/RealPlace/FrameNorm.lean:92 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FrameNorm

open CStarRing Finset InnerProductSpace MatMul Matrix Subgroup WithLp Norms.L2Operator
variable {𝔰 : Shape} (a) {y s : 𝔰.G₁} (x y' : 𝔰.G₁) {M} (a' b)

lemma excerpt_norm_realFrameGram_le_mul : ‖realFrameGram x a' b‖ ≤ ‖frameVector y' a'‖ * ‖frameVector
  (x⁻¹ * y') b‖ := by grw [realFrameGram_eq_inner, norm_inner_J₁_le]
