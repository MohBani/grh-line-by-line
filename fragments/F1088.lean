-- Excerpt of grh-compact New/Data/AdmissibleData.lean:113 at commit 72fead1, modified as described in REFERENCE.md.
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

/-- The infinite place of E named by the class of the integer ν modulo N₁ if ν is prime to N₁,
and the identity place otherwise. -/
abbrev excerpt_placeOfInt : D.Φ := P.placeOfInt _ j

end Data
end
