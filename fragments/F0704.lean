-- Excerpt of grh-compact New/Data/Magnitudes.lean:169 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Magnitudes

noncomputable section
open Real Set Finset Nat NeZero
namespace Data
variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}
attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

lemma excerpt_roundUp_mem_Icc [D.HasLogLower F l] : ↑(D.roundUp F) ∈ Icc F (F + D.N₁) := by
  simp [roundUp]; grw [ceil_lt_add_one (HasLogBound.pos D).le, ← le_ceil]
  simp [mul_add, mul_div_cancel₀, ne]

end Data
end
