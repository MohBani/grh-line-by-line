-- Excerpt of grh-compact New/Data/Magnitudes.lean:30 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Magnitudes

noncomputable section
open Real Set Finset Nat NeZero
namespace Data
variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}
attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

lemma excerpt_m_even : Even D.m := by grind [D.m_pow]

end Data
end
