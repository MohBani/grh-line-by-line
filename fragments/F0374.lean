-- Excerpt of grh-compact New/DiscreteSeries/RestrictionLemma.lean:134 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.RestrictionLemma

open MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate
open Complex Real HCParam

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Laplace's method. Assume `IsTwoFactor`, large gaps h and the stated bounds on B, L, β, h; let
j = (j₁, j₂) have j₁ proper, j₂ continuous, ‖j₂(s)‖ ≤ β+1 if ‖j₁(s)−1‖ ≤ 1, and ν be right
invariant, finite on compacts. Then ν{‖j₁(s)−1‖ ≤ 1} ≤ β^{20(n+m)²}|∫ θ dν|,
θ = `HCParam.laplaceIntegrand`.

Discrete series coefficients near 1 and explicitly large Bessel functions. -/
lemma IsTwoFactor.excerpt_laplace_method {n m X S} [Fintype n] [Fintype m] [Fintype X] [Group S]
  [TopologicalSpace S] [MeasurableSpace S] [MeasurableMul S] [BorelSpace S] (ν : Measure S)
  [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] {ε l η k τ} {B β : ℝ} {L M h : ℕ} [Nonempty
  n] [Nonempty m] {e : X ⊕ Fin M ≃ n} {j : S →* USign ε × _} {φ} (H : IsTwoFactor l k j τ B e φ)
  (hg : l.HasLargeGap h) (hg' : @HasLargeGap m _ η k h) (hB : 1 ≤ B) (hL : ∀ a, |l a| ≤ L) (hK :
  ∀ a, |k a| ≤ L) (hβ : 10 ^ 12 ≤ β) (hn : card n + card m + L ≤ β) (hh : 10 ^ 30 * ((card n + card
  m) ^ 2 * β.log) ^ 3 ≤ h) (hj : IsProperMap (j · |>.1)) (hj' : Continuous (j · |>.2)) (lip :
  ∀ s, ‖(subOnePair j s).1‖ ≤ 1 → ‖(j s).2.1.1‖ ≤ β + 1) : ν.real {s | ‖(subOnePair j s).1‖ ≤ 1} ≤
  β ^ (20 * (card n + card m) ^ 2) * ‖∫ s, l.laplaceIntegrand k j φ s ∂ν‖ := by
  obtain ⟨b : 16 ≤ β, a : 1 ≤ β.log⟩ := by bound,
    by grind [le_log_iff_exp_le, exp_one_lt_d9], hj.1, one_le_cast_card n, one_le_cast_card m
  have hb := measure_ball_le_covering ν ((U.sum (signMatrix_sum ..)).comp j) 1 (by bound :
    _ ≤ 200 * β ^ 5) (by bound : _ ≤ β + 1) (by field; nlinarith : _ ≤ β ^ 8)
  simp [U.sum, ← fromBlocks_one', sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    -_root_.mul_inv_rev] at hb
  set N : ℕ := _ ^ 2; let g s := 2 / ‖(j s * 1).1.1.1‖
  have p c (_ : c ≤ 18 * N) s : ‖l.laplaceIntegrand k j φ s‖ ≤ g s ^ c := by
    simp [g, HCParam.laplaceIntegrand, H.re_phase]; grw [norm_dsCoeff_le_one hg', mul_one,
      norm_dsCoeff_le_pow hg]
    grw [gapThreshold, ← hh, ← a]; norm_cast; grind [Nat.le_self_pow]
  -- The cone: near `U(X)` both factors are Gaussians with one phase; far from it `laplaceIntegrand`
  -- is tiny.
  have A s : 4 * ‖l.laplaceIntegrand k j φ s‖ ≤ 8 *
    ((l.laplaceIntegrand k j φ s).re + 16 * β⁻¹ ^ (50 * N) * g s ^ (8 * N)) := by
    obtain e | e := le_total _ (β⁻¹ ^ _) <;> grw [mul_assoc, ← e, ← pow_add]
    grind [abs_re_le_norm]
    set T := _ * β.log with hT
    rw [← (_ ^ _ : ℝ).exp_log (by bound), (by simp [N]; ring : Real.log _ = -100 * T)]
    obtain ⟨t : 1 ≤ T, e, e1⟩ := by bound, mul_left_surjective₀ (by positivity : T ≠ 0) 1e-13
    have f : e ≤ 100⁻¹ := by nlinarith
    obtain ⟨r, z, w, v⟩ | o := (le_total ..).imp_left (H.exists_near_one e hB (by nlinarith) f s)
    · obtain ⟨⟨a, ⟨u, i⟩, b⟩, c, o, d⟩ := dsCoeff_gaussian_shape hg hL w t,
        dsCoeff_gaussian_shape hg'.neg (by simpa) v t
      set x : ℂ := _ - a; set y : ℂ := _ - c; set E := rexp _
      grw [z.trans (by simp [y, HCParam.laplaceIntegrand, ↓← H.phase_logOneAdd r (by bound)
        (by bound), phase, ← diagonal_neg,
        Complex.exp_sub, Complex.exp_neg]; field : _ = a * c - (-x * c + -x * y + -a * y)), sub_re,
        re_le_norm, norm_sub_le, norm_add₃_le]; clear * - u i o b d t; simp_all [abs_of_nonneg]
      grw [d]; nlinarith [(by bound : 0 < E), (by simp [E]; grind : E ≤ 1)]
    grw [← (?_ : ‖l.laplaceIntegrand k j φ s‖ ≤ rexp _)]; clear * -; grind [abs_re_le_norm]
    simp [HCParam.laplaceIntegrand, H.re_phase]
    grw [← pow_le_pow_iff_left₀, mul_pow, norm_dsCoeff_pow_four_le, norm_dsCoeff_pow_four_le,
      ← mul_pow, ← mul_inv, ← (?_ : 1 + e ^ 2 ≤ _ * _), ← log_le_log_iff] <;> try positivity
    simp; grw [← le_log_one_add_of_nonneg, ← hh]
    field; repeat nlinarith only [e1, f, t, o]
  have ⟨I, hw⟩ := integral_decay_le ν (j := .comp (.fst ..) j) hj (by rify [N]; bound : _ < 8 * N) 1
  have T := I.mono' (by cases funext H.phase_eq; fun_prop [HCParam.laplaceIntegrand, phase] :
    Continuous _).aestronglyMeasurable (.of_forall (p _ (by omega)))
  grw [((T.re.add (I.const_mul _)).const_mul 8).measure_le_integral (.of_forall (A · |>.trans' ?_))
    fun s o ↦ (A s).trans' (by simp [HCParam.laplaceIntegrand, H.re_phase]; grw
    [← half_le_norm_dsCoeff hL _ o.1, ← half_le_norm_dsCoeff hK _ o.2] <;> linarith),
    integral_const_mul, integral_add' T.re (by fun_prop),
    integral_const_mul, integral_re T, hw, ← ENNReal.ofReal_mul, RCLike.re_le_norm, (?_ : _ ^ _ ≤
    β ^ (20 * N) / 16), ← mul_assoc (16 * _), (?_ : _ * 16 ^ _ ≤ (β ^ (20 * N))⁻¹)] at hb
  have := ENNReal.toReal_le_of_le_ofReal (by bound)
    (hb.trans' (ν.mono (⟨by grw [norm_le_insert' _ 1]; simp; bound, lip · ·⟩)))
  field_simp at this; linarith!
  all_goals (repeat grw [b]); simp [field, ← pow_add, ← pow_mul, ← pow_succ, ← pow_succ']
    <;> bound [N.pos_of_neZero]
