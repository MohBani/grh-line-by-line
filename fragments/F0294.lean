-- Excerpt of grh-compact New/Columns/JetExponentBound.lean:101 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem Data.IsMarked.excerpt_maxCompactAt_le_columnLevel (h : D.IsMarked Λ) (a : l ∈ Λ) :
    maxCompactAt _ l ≤ D.columnLevel 0 := (inf_supportedOn_le_principalLevel
  (by grind [not_dvd_gProd_mul_N, =_ l.natCast_mem_iff_dvd, piGBar_mul_star, π_mul_star,
  l.2.mul_mem_iff_mem_or_mem, mem_star_place, star_mul])).trans (principalLevel_le_columnLevel ..)

