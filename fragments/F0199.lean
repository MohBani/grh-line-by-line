-- Excerpt of grh-compact New/Columns/JetExponentBound.lean:57 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- For a served prime p < x₁ there is a marked set Λ (`Data.IsMarked`) such that every top
induces a prime in Λ or the conjugate of one. -/
theorem Data.excerpt_exists_isMarked (D : Data P) (hp : p < D.x₁) (h : D.IsServed p) : ∃ Λ,
  D.IsFullMark Λ := by
  cases exists_wellFoundedLT (FinPlace D.E)
  use {l ∈ D.tops.image inducedPlace | l < star l}, by grind, fun τ a ↦ by grind [h.m_dvd_orderOf, →
    Even.trans_dvd, D.inducedPlace_mul τ 1, orderOf_dvd_of_pow_eq_one,
    inducedPlace_neg_pow_mul_of_odd, (D.placeOfInt_mul_mem_tops_iff h.2.2.1 τ a).2 dvd_rfl]

