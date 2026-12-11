-- Excerpt of grh-compact New/RealPlace/FrameNorm.lean:84 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FrameNorm

open CStarRing Finset InnerProductSpace MatMul Matrix Subgroup WithLp Norms.L2Operator
variable {𝔰 : Shape} (a) {y s : 𝔰.G₁} (x y' : 𝔰.G₁) {M} (a' b)

lemma excerpt_realFrameGram_mul_invariant {s} (t : s ∈ besselU0 ⊔ besselH) : realFrameGram (s * x) =
  realFrameGram x ∧ realFrameGram (x * s) = realFrameGram x := by simp [← Matrix.ext_iff,
  realFrameGram_eq_inner (_ * x) (s * s), realFrameGram_eq_inner _ s, frameVector_mul, mul_assoc, *]
