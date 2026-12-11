-- Excerpt of grh-compact New/RealPlace/FrameNorm.lean:61 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FrameNorm

open CStarRing Finset InnerProductSpace MatMul Matrix Subgroup WithLp Norms.L2Operator
variable {𝔰 : Shape} (a) {y s : 𝔰.G₁} (x y' : 𝔰.G₁) {M} (a' b)

@[local simp] lemma excerpt_norm_J1 : ‖𝔰.J₁‖ = 1 := norm_of_mem_unitary IsHermInvolution.mem_unitary
