-- Excerpt of grh-compact New/Data/Magnitudes.lean:197 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Magnitudes

noncomputable section
open Real Set Finset Nat NeZero
namespace Data
variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}
attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

theorem excerpt_k_pos : 0 < D.k := by
  have h1 : ite (true = true) ((Nat.succ 0 : ℕ) : ℝ) 0 = 1 := by norm_num
  have h2 : 5 * D.logX + ite (false = true) (3 : ℝ) (-2) = 5 * D.logX - 2 := by norm_num <;> ring
  have h3 : 1e12 * (P.c : ℝ) ≤ Real.log D.logB := D.scale.1
  have h4 : 100 * Real.log D.logB ≤ D.logX := D.scale.2.1
  have h5 : 64 ≤ P.c := (Data.c_ge (P := P)).1
  have h6 : (64 : ℝ) ≤ P.c := by exact_mod_cast h5
  have h7 : (1 : ℝ) < 5 * D.logX - 2 := by linarith
  have h8 : ite (true = true) ((Nat.succ 0 : ℕ) : ℝ) 0 < 5 * D.logX + ite (false = true) (3 : ℝ) (-2) := by rw [h1, h2]; exact h7
  have h9 : 0 < D.k := D.nat_le_of_hasLogBound h8
  exact h9

end Data
end
