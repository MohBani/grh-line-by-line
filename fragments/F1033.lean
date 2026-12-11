-- Excerpt of grh-compact New/Filling/Setup.lean:70 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.Setup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Finset Set NumberField MeasureTheory Matrix Real Fintype Fin Complex Classical Valued
variable (E : Type) [Field E] [CMType E] (𝔰 : Shape)
variable {E 𝔰} (S : Filling E 𝔰) (R : Type) [CommRing R]
namespace Filling

/-- The natural number g = q₀q₁, the product of the two primes of the data. -/
abbrev excerpt_g := S.levelPrime 0 * S.levelPrime 1

end Filling
end
