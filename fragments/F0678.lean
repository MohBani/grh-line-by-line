-- Excerpt of grh-compact New/Data/Weights.lean:29 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Weights

open Real Set
namespace Data
variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂

lemma excerpt_nominalWeight_le_w_sub j σ : D.nominalWeight σ ≤
  D.w j σ - D.h₂ := by simp; split <;> grw [← D.roundUp_mem_Icc.1] <;> bound

end Data
