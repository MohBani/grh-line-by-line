-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:139 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- Let F: L → L' be an equivariant map of lattice data, the jump set of L' lying in that of L
at every letter. Then F sends elements with exponents c at the letter i to elements with
exponents c at i. -/
theorem Hom.excerpt_map_mem_withExponents (e : L'.U ≤ L.U) : x ∈ L.withExponents i c →
  F.wittMap x ∈ L'.withExponents i c := .imp (by
  simp_all [wittMap_mem_kisinLocAinf, mem_letterPart_iff_letterProj, ← wittMap_letterProj])
  (by simp_all [← valueAt_comp_wittMap, e _ _, formsOfType, comp_wittMap_mem_forms])

end Lift.KummerChart.JumpLattice
end
