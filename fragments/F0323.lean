-- Excerpt of grh-compact New/Columns/JetExponentBound.lean:155 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- For j < m and every infinite place σ, with w = `Data.nominalWeight` σ: kw ≤ `Data.lowBoxes` j σ
≤ kw + x^60, and `Data.lowColumns` j σ ≤ w + x^60. -/
theorem Data.excerpt_lowColumns_lowBoxes_bounds (hj : j < D.m) σ : D.k * D.nominalWeight σ ≤ D.lowBoxes j σ ∧
  D.lowColumns j σ ≤ D.nominalWeight σ + D.x ^ 60 ∧
  D.lowBoxes j σ ≤ D.k * D.nominalWeight σ + D.x ^ 60 := by
  obtain ⟨k : D.k ∈ range (D.n (j + 1)), _⟩ := by simp [n], D.hasLogUpper_of_le (D.n_mono hj)
  use by grw [lowBoxes, ← single_le_sum (by simp) k,
    nominalWeight_le_w_sub _ 1]; rify; gcongr; norm_cast; grind [κ]
  grw [lowColumns, lowBoxes, κ_le, κ_le]; simp [k, mul_add, ← sum_mul, sum_range_id]
  grw [D.w_le_nominalWeight_add D.nat_le_of_hasLogBound, Nat.div_le_self, sub_le]; simpa [add_assoc,
    mul_add] using ⟨D.le_of_hasLogBound, D.le_of_hasLogBound⟩

