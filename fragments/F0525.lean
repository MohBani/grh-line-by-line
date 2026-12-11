-- Excerpt of grh-compact New/Rows/StackedDeterminants.lean:208 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_places_levelModulus_false {c} [NeZero c] : (S.levelModulus c false).places =
  Set.range S.chosenPlace := Set.ext (by simp [Modulus.places, levelModulus,
  IsPrime.pow_le_iff NeZero.out, _root_.prod_places_le_iff])

end
end
