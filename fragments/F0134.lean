-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:30 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.HodgeExpansion

noncomputable section
namespace Lift.KummerChart.JumpLattice
open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)

lemma excerpt_cost_le_of_isUnramified (hk : IsUnramified) : (↑p ∣ n → n = 0) →
  k.cost a n ≤ 3 * a := by simp [cost, hk.2]; lia

end Lift.KummerChart.JumpLattice
end
