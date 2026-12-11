-- Excerpt of grh-compact New/RealPlace/FrameNorm.lean:44 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FrameNorm

open CStarRing Finset InnerProductSpace MatMul Matrix Subgroup WithLp Norms.L2Operator
variable {𝔰 : Shape} (a) {y s : 𝔰.G₁} (x y' : 𝔰.G₁) {M} (a' b)

lemma excerpt_besselSize_besselS_mul (hs : s ∈ besselS) :
    besselSize (s * y) = besselSize y := (Equiv.mulRight ⟨s, hs⟩).iInf_congr (by simp [mul_assoc])
