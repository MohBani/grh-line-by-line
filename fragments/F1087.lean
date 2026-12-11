-- Excerpt of grh-compact New/Data/AdmissibleData.lean:69 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.AdmissibleData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)

/-- The natural number N₁ = 3^c 2^s N₀ (`Parameters.N₁`) for the exponent s of the data. -/
abbrev excerpt_N₁ := P.N₁ D.s

end Data
end
