-- Excerpt of grh-compact New/Selmer/LevelPlacesChosen.lean:44 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.LevelPlacesChosen

open Matrix.GeneralLinearGroup Polynomial Units AlgHeckeChar WeilData AutChar.HasWeight
variable {P} (D : Data P) (ℓ) [ThePrime ℓ]
variable {D ℓ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If x ≠ y are N-th roots of unity in ℚ̄_ℓ, then ‖N‖ ≤ ‖x − y‖. -/
theorem excerpt_norm_natCast_le_norm_sub_of_pow_eq_one {x y : PadicAlgCl ℓ} {N : ℕ} : x ^ N = 1 → y ^ N = 1 →
  x ≠ y → ‖(N : PadicAlgCl ℓ)‖ ≤ ‖x - y‖ := by grind [=_ valuation_intQpBar_le_iff,
  eq_of_pow_eq_one_of_val_sub_lt]

