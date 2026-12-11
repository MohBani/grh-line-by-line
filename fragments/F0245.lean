-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:48 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.HodgeExpansion

noncomputable section
namespace Lift.KummerChart.JumpLattice
open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_galMonoid_smul_localFieldOf (c : localFieldOf k.Γ') : ∀ g : k.galMonoid, g • (c : BdR) = c :=
  fun ⟨_, g, rfl⟩ ↦ by erw [BdR.smul_algebraMap_qpBar, mem_localFieldOf.1 c.2]; rfl

end Lift.KummerChart.JumpLattice
end
