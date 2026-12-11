-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:197 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_span_kisinLoc : span _ ↑L.kisinLoc = L.kisinLocAinf := span_eq_of_le _ (sep_subset ..) fun _ ↦
    (saturateBy_induction · (frame_theorem.1.2.2.1.trans_le (span_mono fun _ ↦
  .imp_left le_saturateBy)) fun a _ ↦
  (by simpa [← frobEUnit_smul] using
  mapsTo_span (f := k.frobEUnit a ^ (-1) • .id) (fun _ ↦ frobEUnit_zpow_smul_mem_kisinLoc.2) ·))

end Lift.KummerChart.JumpLattice
end
