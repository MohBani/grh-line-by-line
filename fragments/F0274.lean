-- Excerpt of grh-compact New/Heights/OneDeterminant.lean:60 at commit 72fead1, modified as described in REFERENCE.md.
import New.Heights.OneDeterminant

open Module InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar Submodule
  OrthonormalBasis LinearMap
variable {G H k n m} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Field k]
  [Fintype n] [Fintype m] (b : OrthonormalBasis m ℂ H) {u v : G → H}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
@[simp] theorem excerpt_inner_dyadSum {l} [Fintype l] (v : n → H) (w : l → H) : ⟪dyadSum b v, dyadSum b w⟫_ℂ =
  ∑ x, ∑ y, ‖⟪w y, v x⟫_ℂ‖ ^ 2 := by simp [dyadSum, ← mul_conj', inner, b.sum_inner_mul_inner,
  @sum_comm n]

