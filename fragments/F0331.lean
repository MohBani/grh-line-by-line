-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:147 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- Saturation: let r in A_inf be prime to φ^a E for all a, and let x lie in
`Lift.KummerChart.JumpLattice.kisinLocAinf`. If rx has exponents c at the letter i, then so does
x. -/
theorem excerpt_mem_withExponents_of_smul {r} (hr : ∀ a, ¬(k.frobE a).1 ∣ r) (hx : x ∈ kisinLocAinf) (H :
  r • x ∈ withExponents i c) :
  x ∈ withExponents i c := by simp_all [withExponents, mem_letterPart_iff_letterProj,
  (by aesop : r ≠ 0), zpow_one (phiInvToBdR _ r) ▸ mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr _) 1]

end Lift.KummerChart.JumpLattice
end
