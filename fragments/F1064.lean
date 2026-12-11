-- Excerpt of grh-compact New/Rows/StackedDeterminants.lean:138 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.StackedDeterminants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Sum MatMul
variable (E r n : Type) [Field E] [CMType E] [Fintype r] [Fintype n] (S : LevelPlaces E) (u : r ↪ n)
  [WeilData E]
namespace AuxPair
variable {E r n} (O : AuxPair E r n)

/-- The adelic character μ·υ^{⌊n/2⌋}, for μ the character of the auxiliary pair and n the rank
of V. -/
abbrev excerpt_b := rankTwist O.μ n

end AuxPair
end
