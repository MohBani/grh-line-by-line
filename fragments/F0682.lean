-- Excerpt of grh-compact New/Data/Magnitudes.lean:111 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Magnitudes

noncomputable section
open Real Set Finset Nat NeZero
namespace Data
variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}
attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul
section
variable {D} [HasLogBound D u F l] [HasLogBound D u G l']
variable [D.HasLogUpper F l]
variable (D) [D.HasLogUpper A l] [D.HasLogLower G l'] [D.HasLogLower B l']
  (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale])

lemma excerpt_hasLogUpper_of_le : B ≤ A → D.HasLogUpper B l := by grind [cast_le]

end
end Data
end
