-- Excerpt of grh-compact New/Rows/StackedDeterminants.lean:134 at commit 72fead1, modified as described in REFERENCE.md.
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

/-- The adelic character υ raised to the number r₋ of basis vectors of W with sign −1. -/
abbrev excerpt_a : AutChar E := upsilonU1 ^ negCount O.signs

end AuxPair
end
