-- Excerpt of grh-compact New/Data/ChosenPlaceLevels.lean:86 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.ChosenPlaceLevels

noncomputable section
variable {P} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n] {K :
  Subgroup (Gf D.E n)}
namespace Data

lemma excerpt_omega_zpow_ne_one (n : ℤ) (h : n ≠ 0 ∧ n.natAbs ≤ 8 * D.m := by omega) w : (D.ω ^ n) w ≠ 1 ↔
  D.IsChosen w := by
  by_cases D.IsChosen w <;> simp [*, ← orderOf_dvd_iff_zpow_eq_one, orderOf_ω, Int.natCast_dvd]
  use Nat.not_dvd_of_pos_of_lt (by lia) (h.2.trans_lt D.nat_lt_of_hasLogBound) ∘
    Parameters.N₁_mul_d_dvd_M_omega.trans

end Data
end
