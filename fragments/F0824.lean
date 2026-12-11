-- Excerpt of grh-compact New/Data/Weights.lean:14 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Weights

open Real Set
namespace Data
variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂

lemma excerpt_nominalWeight_mem_Icc :
  D.nominalWeight σ ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  simp [mem_Icc]; split <;> simp_all <;> use D.le_of_hasLogBound

end Data
