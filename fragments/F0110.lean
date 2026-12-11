-- Excerpt of grh-compact New/Rows/StackedDeterminants.lean:244 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.StackedDeterminants

noncomputable section
open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Sum MatMul
variable (E r n : Type) [Field E] [CMType E] [Fintype r] [Fintype n] (S : LevelPlaces E) (u : r ↪ n)
  [WeilData E]
open Ideal Modulus Set Gf LevelPlaces Quotient MvPolynomial Finset
variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N]
  [Fintype m] {S : LevelPlaces E} (O : AuxPair E r n)
variable {N} {m} {a} {O} {z : r ↪ m} (V : DividedSplitting N m a O z)

lemma excerpt_gia {w} : w ∉ Set.range O.chosenPlace →
  O.genIdele.1 w = 1 := by simp_all [generator_spec, AuxPair.genIdele, places_levelModulus_false]

end
