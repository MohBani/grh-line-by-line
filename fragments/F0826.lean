-- Excerpt of grh-compact New/Data/Weights.lean:36 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Weights

open Real Set
namespace Data
variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂
include hj

lemma excerpt_w_le_nominalWeight_add : D.w j σ ≤ D.nominalWeight σ + D.x ^ 42 := by
  simp; split <;> grw [hj, D.roundUp_mem_Icc.2] <;> simpa [add_assoc] using D.le_of_hasLogBound

end Data
