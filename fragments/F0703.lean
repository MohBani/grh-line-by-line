-- Excerpt of grh-compact New/Data/Magnitudes.lean:137 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Magnitudes

noncomputable section
open Real Set Finset Nat NeZero
namespace Data
variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}
attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

theorem excerpt_le_m : 10000 ≤ D.m := by
  have h1 : ite (true = true) ((10000 : ℕ) : ℝ) 0 = 10000 := by norm_num
  have h2 : D.logX / 2 + ite (false = true) (2 : ℝ) 0 = D.logX / 2 := by norm_num
  have h3 : 1e12 * (P.c : ℝ) ≤ Real.log D.logB := D.scale.1
  have h4 : 100 * Real.log D.logB ≤ D.logX := D.scale.2.1
  have h5 : 64 ≤ P.c := (Data.c_ge (P := P)).1
  have h6 : (64 : ℝ) ≤ P.c := by exact_mod_cast h5
  have h7 : (10000 : ℝ) < D.logX / 2 := by linarith
  have h8 : ite (true = true) ((10000 : ℕ) : ℝ) 0 < D.logX / 2 + ite (false = true) (2 : ℝ) 0 := by rw [h1, h2]; exact h7
  have h9 : 10000 ≤ D.m := D.nat_le_of_hasLogBound h8
  exact h9

end Data
end
