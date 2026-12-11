-- Excerpt of grh-compact New/Columns/JetExponentBound.lean:121 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.JetExponentBound

open Nat Finset Parameters Real
variable {P} {D : Data P} {p : ℕ} (D' : Data P) {e : ℕ}
variable {p : ℕ} [hq : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}
attribute [local grind] Data.IsMarked Data.IsServed Data.p_mem_inducedPlace
  Data.inducedPlace_mul Nat.Prime.dvd_mul
  Nat.prime_dvd_prime_iff_eq not_dvd_N₁_mul_d_of_inert smul_eq_star_iff_inert star_star

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If (τ, e) is a collision at p outside ev, then p ≠ d, e is odd and o₀ divides e. -/
theorem Data.IsCollision.excerpt_ne_and_odd_and_dvd {p ev τ} (h : D.IsCollision p ev τ e) : p ≠ P.d ∧ Odd e ∧
  D.o₀ p ∣ e := by grind [IsCollision, tops, ne_d_of_placeClass_eq, placeOfInt_mul_mem_tops_iff]

