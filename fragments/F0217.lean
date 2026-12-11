-- Excerpt of grh-compact New/Curve/TightFrameExists.lean:71 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.TightFrameExists

open ComplexConjugate Finset Ideal NeZero Polynomial ZMod
variable {P : Parameters} {s} {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]
variable (P s)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let ζ be a primitive N-th root of unity in a domain R of characteristic 0, l a prime factor
of N = lr. Some M ≤ N, divisible by every prime factor of N but l, and some V dividing M in
R have Φ_N′(ζ)(ζ^r − 1)M = NV. -/
theorem Parameters.excerpt_exists_cyclotomic_different_factor {R N} [CommRing R] [IsDomain R] [CharZero R] {ζ}
  (hζ : IsPrimitiveRoot ζ N) (l : N.primeFactors) : ∃ r, ∃ M ≤ N, N = l * r ∧ (∀ p ∈ N.primeFactors,
  p ∣ M ↔ p ≠ l) ∧ ∃ V, V ∣ ↑M ∧ (cyclotomic N R).derivative.eval ζ * (ζ ^ r - 1) * M = N * V := by
  have ⟨hl, ⟨r, e⟩, hN⟩ := N.mem_primeFactors.1 l.2
  obtain ⟨⟨q, hq⟩, a, M, hM, rfl⟩ := @X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd R _ r N
    (by simp_all [hl.one_lt, zero_lt_iff]), r.exists_eq_pow_mul_and_not_dvd (by lia) _ hl.ne_one
  have := by simpa [← expand_mul, expand_pow_cyclotomic hl, ← e, M.mul_comm, mul_assoc, hζ.1,
    derivative_expand, (hζ.isRoot_cyclotomic hN.bot_lt).eq_zero, pow_sub_one_mul hN,
    derivative_X_pow, -Nat.cast_mul] using congr(((expand R (l ^ a)
    $(cyclotomic_expand_eq_cyclotomic_mul hl hM R)).derivative.eval ζ, (derivative $hq).eval ζ * ζ))
  refine Dvd.elim ?_ (⟨_, M, by grw [e, ← hl.one_le]; lia, e, by grind [Nat.Prime.dvd_mul,
    Nat.prime_eq_prime_of_dvd_pow, Nat.prime_dvd_prime_iff_eq], ·, ⟨q.eval ζ * ζ,
    nsmul_right_injective hN (by grind)⟩, ·⟩)
  convert mul_dvd_mul_right ((dvd_of_mul_right_dvd (Dvd.intro_left _ this.1)).trans
    (mul_dvd_mul_left _ (eval_dvd (cyclotomic.dvd_X_pow_sub_one ..)))) _ <;> simp [e] <;> ring

