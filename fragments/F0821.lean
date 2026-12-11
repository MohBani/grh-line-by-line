-- Excerpt of grh-compact New/Data/Magnitudes.lean:210 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Magnitudes

noncomputable section
open Real Set Finset Nat NeZero
namespace Data
variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}
attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

theorem excerpt_k_add_t_add_one_le_h₂ : D.k + D.t + 1 ≤ D.h₂ := by
  have h1 : D.k + D.t + 1 ≤ D.h₂ := D.nat_le_of_hasLogBound
  exact h1

end Data
end
