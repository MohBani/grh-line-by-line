-- Excerpt of grh-compact New/Columns/JetExponentBound.lean:128 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.JetExponentBound

open Nat Finset Parameters Real
variable {P} {D : Data P} {p : ℕ} (D' : Data P) {e : ℕ}
variable {p : ℕ} [hq : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}
attribute [local grind] Data.IsMarked Data.IsServed Data.p_mem_inducedPlace
  Data.inducedPlace_mul Nat.Prime.dvd_mul
  Nat.prime_dvd_prime_iff_eq not_dvd_N₁_mul_d_of_inert smul_eq_star_iff_inert star_star
variable {p : ℕ} [q : Fact p.Prime] {j : ℕ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For p prime, if every collision (τ, e) outside ev has e ≥ o, then `Data.collisionSum` p ev is at
most 2fa/p^o. -/
theorem Data.excerpt_collisionSum_le {S o} (h : ∀ {τ e}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤ 2 * D.f * D.a / p ^ o := by
  grw [collisionSum, ((add_right_injective o).tsum_eq fun e a ↦ le.dest (by
    grind [Function.mem_support])).ge, le_norm_self (tsum _), tsum_of_norm_bounded
    (hasSum_geometric_two' (D.a / p ^ o * 2))]; simp [field]
  intro; split <;> simp [pow_add, ← div_div] <;> bound [cast_le (α := ℝ).2 q.1.two_le]

