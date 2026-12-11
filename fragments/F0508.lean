-- Excerpt of grh-compact New/Rows/StackedDeterminants.lean:216 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.StackedDeterminants

noncomputable section
open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Sum MatMul
variable (E r n : Type) [Field E] [CMType E] [Fintype r] [Fintype n] (S : LevelPlaces E) (u : r ↪ n)
  [WeilData E]
open Ideal Modulus Set Gf LevelPlaces Quotient MvPolynomial Finset
section
variable {E r n N m a : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [Fintype n]
  [Fintype N] [Fintype m] {S : LevelPlaces E}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_liftMod_mem_supportedOn (B : GL n S.chosenModulusSq.ResRing) : ↑(liftMod B) ∈ supportedOn n
  (Set.range S.chosenPlace) := by grind [places_levelModulus_false, liftMod]

end
end
