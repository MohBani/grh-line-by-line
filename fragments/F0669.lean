-- Excerpt of grh-compact New/Data/Magnitudes.lean:34 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Magnitudes

noncomputable section
open Real Set Finset Nat NeZero
namespace Data
variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}
attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

theorem excerpt_placeClass_of_thick : ∀ σ ∈ D.thick, P.placeClass ⟨_, rfl⟩ σ = -1 := by
  have h1 : ∀ σ ∈ D.thick, P.placeClass ⟨_, rfl⟩ σ = -1 := D.thick_eq_neg_one_mod _ ⟨_, rfl⟩
  exact h1

end Data
end
