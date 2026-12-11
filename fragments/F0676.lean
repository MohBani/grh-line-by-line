-- Excerpt of grh-compact New/Data/Weights.lean:21 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Weights

open Real Set
namespace Data
variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂

@[simp, bound] lemma excerpt_nominalWeight_nonneg : 0 ≤ D.nominalWeight σ := (HasLogBound.pos D).le

end Data
