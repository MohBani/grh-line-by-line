-- Excerpt of grh-compact New/Curve/IntegralVacuum.lean:69 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.IntegralVacuum

open Ideal Fintype Int Modulus NumberField
variable {P s n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε)
variable {n : Type} [Fintype n] {ε : n → ℤˣ} {V : Space (Parameters.E P s) n ε} [V.IsStd]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a standard space V, the value of the scaled vacuum θ° at a finite adelic point is the
product, over its coordinates, of κ₀ times the value of the rank-one vacuum. -/
theorem Parameters.excerpt_intVacuum_finVec_eq_prod {x} : intVacuum V (finVec x) = ∏ i,
  P.vacuumScale s * (stdSpace _ Unit).vacElem (finVec fun _ ↦ x i) := by
  simp [intVacuum, Space.vacElem_apply_eq_prod_lineTheta, Space.IsStd.signs_eq_one V,
    Space.IsStd.point_eq_one, finVec, signedSpace, Space.vecAtPoint]

