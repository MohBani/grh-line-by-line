-- Excerpt of grh-compact New/Columns/JetExponentBound.lean:208 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- For marked Λ and j < m: #Λ·δ_p + 𝔯·∑_σ `Data.lowColumns` j σ ≤ loss(p)/m + #(even tops)·a/x₁,
the sum over the even places σ (those inducing a prime in Λ), with δ_p = `Data.deltaP` p. -/
theorem Data.IsMarked.excerpt_sum_lowColumns_le (hj : j < D.m) [PadicPlace p] (H :
  IsMarked Λ) : #Λ * D.deltaP p + D.ceilLogM p * ∑ σ
  ∈ evenPlaces Λ, D.lowColumns j σ ≤ D.loss p / D.m + #(D.tops ∩ evenPlaces Λ) * (D.a / D.x₁) := by
  rcases D.hasLogUpper_of_le_of_nonneg H.4.1.le, q.1.pos
  grw [cast_sum, mul_sum, sum_le_sum (g := fun σ ↦ D.a / p / D.m + ite (σ ∈ D.tops)
    (D.a / D.x₁) 0) fun σ a ↦ ?_, ← le_loss, H.card_le, deltaP]
  simp [inter_comm, ← add_assoc, field]; use D.le_of_hasLogBound
  simp at a; grw [(lowColumns_lowBoxes_bounds hj σ).2.1, nominalWeight,
    ite_eq_right (H.notMem_thick σ (.inl a))]
  obtain ⟨⟨_, _, _, e⟩, c | c⟩ := H.2 ⟨_, a⟩, le_total p D.m
  grw [c]; split <;> simpa using D.le_of_hasLogBound
  rw [ceilLogM, clog_eq_one D.nat_le_of_hasLogBound c] at *; grw [ite_eq_left (by
    grind [inducedPlace_eq_or_star_iff, H.3, tops, one_pow, o₀, orderOf_eq_one_iff]),
    add_comm]; simpa using D.le_of_hasLogBound

