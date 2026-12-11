-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:130 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_valueAt_mem_hodgeFil_of_mem_ainfLattice (e : μ ∈ formsOfType (i.stepBack a) u) (hx :
  x ∈ ainfLattice) (hi : x ∈ letterPart i) :
  valueAt a μ x ∈ hodgeFil (-u) := congr(μ $(mem_letterPart_iff_letterProj.1
  (phi_pow_smul_mem_letterPart_iff.1 (by simpa)))).subst (mem_span.1 (smul_mem_ainfLattice _ hx)
  (((hodgeFil ..).restrictScalars _).comap (μ ∘ₗ L.letterProj _)) (fun _ ⟨k, h⟩ ↦ h ▸ e.2 k))

end Lift.KummerChart.JumpLattice
end
