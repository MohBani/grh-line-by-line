-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:104 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.ExponentLattices

noncomputable section
open Finset Algebra MulAction MulSemiringAction NeZero Pointwise Polynomial Set Submodule
  Lift.FrobGroup
variable {p} [P : ThePrime p] [Γ : GroupOverGp p] [k : Lift.KummerChart Γ]
variable {O} {L : Lift.KummerChart.JumpLattice O} (l i a) {n : ℤ} (c : ℕ → ℤ → ℤ)
namespace Lift.KummerChart.JumpLattice
variable {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {l : ℕ} {n u : ℤ} {L' c' μ} {x : L.Ambient} {g :
  galMonoid} (F : L.Hom L')

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_frobEUnit_zpow_smul_mem_kisinLoc : k.frobEUnit a ^ n • x ∈ L.kisinLoc ↔ x ∈ L.kisinLoc :=
  mem_stabilizer_set.1 (zpow_mem (mem_stabilizer_set.2 fun _ ↦
  .symm ⟨smul_mem _ _, .imp frobE_smul_mem_kisinLocAinf_iff.1 (by
  simpa [phiInvToBdR, smul_def'] using
    flip div_mem (phiInvToBdR_mem_valueField (k.frobE a)) <| · · ·)⟩) n) x

end Lift.KummerChart.JumpLattice
end
