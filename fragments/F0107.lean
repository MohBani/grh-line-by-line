-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:110 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.ExponentLattices

noncomputable section
open Finset Algebra MulAction MulSemiringAction NeZero Pointwise Polynomial Set Submodule
  Lift.FrobGroup
variable {p} [P : ThePrime p] [Γ : GroupOverGp p] [k : Lift.KummerChart Γ]
variable {O} {L : Lift.KummerChart.JumpLattice O} (l i a) {n : ℤ} (c : ℕ → ℤ → ℤ)
namespace Lift.KummerChart.JumpLattice
variable {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {l : ℕ} {n u : ℤ} {L' c' μ} {x : L.Ambient} {g :
  galMonoid} (F : L.Hom L')

lemma Hom.excerpt_wmk : x ∈ L.kisinLocAinf → F.wittMap x ∈ L'.kisinLocAinf :=
  .imp fun _ ↦ .imp_right (by simpa using F.map_mem_kisinAinf ·)

end Lift.KummerChart.JumpLattice
end
