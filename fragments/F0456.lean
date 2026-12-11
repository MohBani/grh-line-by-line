-- Excerpt of grh-compact New/Patching/OnePrime.lean:81 at commit 72fead1, modified as described in REFERENCE.md.
import New.Patching.OnePrime

open Nat Valued Finset IsLocalRing Units Matrix Pi GeneralLinearGroup SpecialLinearGroup
open Subgroup IsComplement MulAction leftTransversals ZMod
attribute [-simp] zsmul_eq_mul zsmul_one
variable {Γ R} [Group Γ] [Fintype Γ] [Ring R] {m} [NeZero m] (ρ : Γ →* R) {H : Subgroup Γ}
  (c : Γ →* Multiplicative (ZMod m)) {S} [Ring S] (σ : R →+* S) (hm : (m : S) = 0)
include hm

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
omit [NeZero m] in
/-- Let σ kill m, N = ∑ρ(g), |Γ| regular, ρ(H) fix B1, LB1 = 0, Lρ(g) = L, ∑_H ρ(p⁻¹)Ψρ(p) = n,
k·transfer(a)(γ) = k, B shift by a under H, 𝒜 contain ρ(Γ), im B and commute with ac. Then some
F ∈ 𝒜 has σ(nF(ρ(g) − 1)) = σ(NZ_g), LZ_g = 0, and 2kσ(F·ac t) = 2kσ(Nr) under two weighted-sum
identities linking t, t', r. -/
theorem excerpt_one_prime_first_order (a : H →* Multiplicative (ZMod m)) (B : _ →+ R) (hB : ∀ f (p : H),
  B f * ρ p = B (f <| · - (a p).toAdd)) (𝒜 : Subring R) (hρ : ∀ g, ρ g ∈ 𝒜) (h𝒜 : ∀ f, B f ∈ 𝒜) {A}
  {ac : A → R} (hc : ∀ {x}, x ∈ 𝒜 → ∀ t, Commute (ac t) x) {Ψ L γ} {n k : ℕ} (hΨ : ∑ p : H,
  ρ ↑p⁻¹ * Ψ * ρ p = n) (hX : ∀ p ∈ H, ρ p * B 1 = B 1) (h : L * B 1 = 0) (hL : ∀ g, L * ρ g =
  L) (tf : IsSMulRegular R (Fintype.card Γ)) (hn : k * (a.transfer γ).toAdd = k) : ∃ F ∈ 𝒜, (∀ g,
  ∃ Z, σ (n • (F * (ρ g - 1))) = σ ((∑ g, ρ g) * Z) ∧ L * Z = 0) ∧ ∀ {t t' r}, (∀ f : ZMod m → ℤ,
  B ((f <| · - k) - f) * ac t = weightedSum (ρ.comp H.subtype) a ((f <| · - k) - f) * ac t') →
  (∀ f, weightedSum ρ a.transfer f * ac t' = (ρ γ - 1) * weightedSum ρ a.transfer f * r) →
  (2 * k) • (σ F * σ (ac t)) = (2 * k) • (σ (∑ g, ρ g) * σ r) := by
  let T := ∑ η : Γ ⧸ H, ρ η.out
  let U := ∑ η : Γ ⧸ H, ρ η.out⁻¹
  let v := @valMinAbs m
  -- the component in H with respect to the representatives
  let w (g x : Γ) : H := ⟨_, QuotientGroup.eq.1 (g • x : Γ ⧸ H).out_eq⟩
  have key (f : H → ℤ) x : T * (∑ p, f p • ρ p) * ρ x⁻¹ = ∑ g, f (w g x) • ρ g := by
    rw [sum_mul_sum, ← sum_product', sum_mul, sum_nbij' (fun (η, p) ↦ η.out * p * x⁻¹)
      fun g ↦ (↑(g * x), w g x)] <;> simp [w]
  have e : (∑ g, ρ g) * (Ψ * B 1) = n • T * B 1 := by simpa [← by simpa using key 1 1, hX, ←
    (Equiv.sum_comp (.inv H) (ρ ·)), sum_mul, mul_assoc, ← nsmul_eq_mul] using congr(T * $hΨ * B 1)
  use T * B (-v) * U, by grind [mul_mem, sum_mem], fun g ↦ ⟨Ψ * B 1 * ∑ η : Γ ⧸ H,
    v (a (w g η.out)).toAdd • ρ η.out⁻¹, ?_, by simp [← mul_assoc, @tf _ 0
    (by simpa [T, mul_sum, ← mul_assoc, hL, h, -nsmul_eq_mul] using congr(L * $e))]⟩,
    fun h₁ h₂ ↦ .trans ?_ (congr(-σ $(h₂ ((2 * k) • v))).trans ?_)
  · rw [← mul_assoc, e, mul_sub, mul_assoc, sum_mul _ _ (ρ g), ← Fintype.sum_equiv (toPerm
      g) (fun η ↦ ρ (w g η.out * η.out⁻¹)) _ (by simp [w, mul_assoc])]
    simp [mul_sum, mul_assoc, ← mul_assoc (B _), hB, sub_mul, mul_sub, U, v, fun y ↦
      map_eq_of_weights_modEq σ hm B (v <| · - y) (v - v y • 1)]
  · have e₂ : σ (T * weightedSum (ρ.comp H.subtype) a v * U) = σ (weightedSum ρ a.transfer v) := by
      -- conjugating by the representatives sums the weights over the cosets
      erw [mul_sum, funext fun _ ↦ key .., ← map_sum (Fintype.linearCombination ..).toAddMonoidHom]
      apply map_eq_of_weights_modEq σ hm; simp [v, diff, fun g ↦ a.transfer_def (g⁻¹ • default) g,
        mul_assoc, smul_apply_eq_smul_apply_inv_smul, leftQuotientEquiv_apply _]; congr!; simp
    -- small orders: the weight a (a + k) and its translate (a - k) a differ by 2 k a
    simpa (disch := simp_intro x [v]; ring) [← e₂, mul_assoc, (@hc U (sum_mem (by tauto)) _).eq,
      -map_sub, -nsmul_eq_mul, map_eq_of_weights_modEq σ hm _ _ ((2 * k) • v)]
      using congr(σ (T * $(h₁ fun x ↦ -v x * (v x + k)) * U))
  rw [sub_one_mul, mul_weightedSum, ← map_sub, map_mul, map_eq_of_weights_modEq σ hm _ _ (-2 *
    k)] <;> simp [weightedSum, v, ← mul_sum, mul_sub, mul_assoc, @zsmul_eq_mul S, hn]

