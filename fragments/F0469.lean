-- Excerpt of grh-compact New/Rows/StackedDeterminants.lean:224 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.StackedDeterminants

noncomputable section
open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Sum MatMul
variable (E r n : Type) [Field E] [CMType E] [Fintype r] [Fintype n] (S : LevelPlaces E) (u : r ↪ n)
  [WeilData E]
open Ideal Modulus Set Gf LevelPlaces Quotient MvPolynomial Finset
variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N]
  [Fintype m] {S : LevelPlaces E} (O : AuxPair E r n)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_atPlace_twistPlace_eq_one {k} (h : k ∈ supportedOn n (Set.range S.chosenPlace)) i :
  k.atPlace (S.twistPlace i) = 1 := S.7.rec (by simp_all [eq_comm])

end
