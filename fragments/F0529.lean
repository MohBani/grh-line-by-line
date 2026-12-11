-- Excerpt of grh-compact New/Rows/StackedDeterminants.lean:247 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.StackedDeterminants

noncomputable section
open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Sum MatMul
variable (E r n : Type) [Field E] [CMType E] [Fintype r] [Fintype n] (S : LevelPlaces E) (u : r ↪ n)
  [WeilData E]
open Ideal Modulus Set Gf LevelPlaces Quotient MvPolynomial Finset
variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N]
  [Fintype m] {S : LevelPlaces E} (O : AuxPair E r n)
variable {N} {m} {a} {O} {z : r ↪ m} (V : DividedSplitting N m a O z)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_reduction_levelModulus_eq_zero_iff {c x} : (O.levelModulus c false).reduction x = 0 ↔
  O.genIdele⁻¹.1 ^ c * x ∈ Ô E := by have := (O.levelModulus 1).2; simp_all [↓generator_spec, mem_Ô,
  v_inv, AuxPair.genIdele, valued_generator, levelModulus,
  FiniteMultiplicity.multiplicity_pow, FiniteMultiplicity.of_prime_left, (_ : FinPlace E).prime]

end
