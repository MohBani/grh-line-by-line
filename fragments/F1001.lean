-- Excerpt of grh-compact New/Curve/IntegralVacuum.lean:63 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.IntegralVacuum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Ideal Fintype Int Modulus NumberField
variable {P s n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε)

/-- The scaling factor κ₀ of the vacuum, attached to the parameters P and s, is nonzero. -/
@[simp] lemma Parameters.excerpt_kappa₀_ne_zero P s : vacuumScale P s ≠ 0 := by grind [vacuumScale]
