-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:155 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If x has exponents c at the letter i (`Lift.KummerChart.JumpLattice.withExponents`), then (φ^b
E)^m·x, m an integer, has any exponents c' with c'(a,u) ≤ c(a,u) + m for a = b and c'(a,u) ≤ c(a,u)
otherwise, u in the jump sets. -/
theorem excerpt_frobEUnit_zpow_mem_withExponents b m (hx : x ∈ withExponents i c) (H : ∀ a,
  ∀ u ∈ L.U (i.stepBack a), c' a u ≤ c a u + if b = a then m else 0 := by clear * -; grind) :
  k.frobEUnit b ^ m • x ∈ withExponents i c' := hx.imp (.imp (mem_stabilizer_set.1 (zpow_mem
  (mem_stabilizer_set.2 fun _ ↦ frobE_smul_mem_kisinLocAinf_iff) m) x).2 (by simp_all
  [mem_letterPart_iff_letterProj])) fun _ a u v _ _ ↦ hodgeFil_anti (H a u v) (by split <;> simp_all
  [valueAt_frobEUnit_zpow_smul, add_comm, mul_mem_hodgeFil, frobE_zpow_mem_hodgeFil,
  mul_mem_hodgeFil_iff_of_not_frobE_dvd, not_frobE_dvd_frobE_of_ne, eq_comm])

end Lift.KummerChart.JumpLattice
end
