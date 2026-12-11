-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:256 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If x lies in 𝒩, g in Γ', and gx − x has exponents c at the letter i, then (gx − x)/(zτ) also
has exponents c at i. -/
theorem excerpt_smul_sub_mem_zTauUnit_smul_of_deep (hx : x ∈ L.kisinLoc) (H : g • x - x ∈ withExponents i c) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ withExponents i c := mem_withExponents_of_smul not_frobE_dvd_zTau
  (smul_sub_mem_zTau_kisinLocAinf g hx) (by simpa [← zTauUnit_smul])

end Lift.KummerChart.JumpLattice
end
