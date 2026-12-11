-- Excerpt of grh-compact New/Data/Weights.lean:25 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Weights

open Real Set
namespace Data
variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂

lemma excerpt_nominalWeight_add_le : D.nominalWeight σ + D.x ^ 42 ≤ 2 * D.b := by
  grw [(nominalWeight_mem_Icc ..).2, a, D.roundUp_mem_Icc.2, two_mul, add_div,
    add_assoc]; simpa using D.le_of_hasLogBound

end Data
