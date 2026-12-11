-- Excerpt of grh-compact New/Rows/StackedDeterminants.lean:84 at commit 72fead1, modified as described in REFERENCE.md.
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

/-- The weight datum (τ, i) ↦ k⁺(τ, i) + k⁻(τ, n − i) of forms on V = I_n, with n the rank of V. -/
abbrev excerpt_κ := mixedWeight n O.colsPlus O.colsMinus

end AuxPair
end
