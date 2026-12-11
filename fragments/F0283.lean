-- Excerpt of grh-compact New/Columns/LocalStatement.lean:50 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.LocalStatement

open Polynomial Finset Gf Kernel Module Parameters Real Submodule
variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ} {ϑ : D.Twist} {Ψ}
  (H : Data.IsGoodDatum ϑ Ψ) (hQ : p.Coprime ϑ.levelNorm) {v} (hv : v ∈ Data.integralColumns) (hΛ :
  D.IsMarked Λ)
include H hQ

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Hecke transfer. For good Ψ, p prime to Q, l in a marked set, j < m, some c_i ∈ O_ι serve all
terms of Ψ: datum j is target-spherical at l, and ∑_{i≤𝔯} c_iT_{l,i}Cφ = p^δ·CT_{l,𝔯}φ for
l-spherical φ, C the chain of j+1 lifts, δ = `Data.deltaP` p. -/
theorem Data.IsGoodDatum.excerpt_exists_hecke_transfer (hΛ : D.IsMarked Λ) l (hl : l ∈ Λ) (hw : _ ≠ l) j :
  ∃ c : ℕ → ℂ, (j < D.m → ∀ i, c i ∈ embValRing) ∧ ∀ x ∈
  Ψ.support, let C := chain (D.liftKernel ϑ) (translateDatum x) (j + 1); (∀ b ∈ maxCompactAt _ l,
    (D.liftKernel ϑ j).ω (1, b) (translateDatum x j) = D.translateDatum x j) ∧ ∀ φ ∈ levelSpace
    (smoothFormRep ..) (maxCompactAt _ l), ∑ i ≤ D.ceilLogM p, c i • heckeSplit (smoothFormRep ..)
    hw i (C φ) = (p : ℂ) ^ D.deltaP p • C (heckeSplit (smoothFormRep ..) hw (D.ceilLogM p) φ) := by
  obtain ⟨_, N, m, h, o⟩ := hp.1.pos, hΛ.not_dvd_gProd_mul_N, hΛ.p_mem hl,
    D.m_even.two_dvd.trans (hΛ.2 ⟨l, hl⟩).m_dvd_orderOf
  have q : l.q = (p ^ h) ^ 2 := by simp_all [q_eq_inert m (hΛ.2 ⟨l, hl⟩).1, pow_mul']
  have Q := l.2.notMem_of_isCoprime_of_mem hQ.cast m
  simp [← l.natCast_mem_iff_dvd m, ← piGBar_mul_star, l.2.mul_mem_iff_mem_or_mem] at N
  have hu {j k} : CharUnramifiedAt (rankTwist (D.chainChar ϑ j) (D.X k)).baseChange.finPart l := by
    apply D.hasWeight_liftChar.hasWeight_rankTwist.charUnramifiedAt <;> simp_all [liftTamePart, ω,
      IsChosen, TameChar.pow, ϑ.1.5, mt (D.levelNorm_mem_and_notMem_of_mem_Q ϑ ∘ .inl)]
  let y e i : ℂ := ((p ^ h) ^ D.n (j + 1) / (p ^ h) ^ D.n e) ^ i * l.q ^ i.choose 2
  have I e : ‖ιₚ ((D.chainChar ϑ e).baseChange.atUnif l)‖ ≤ 1 := by
    erw [D.hasWeight_liftChar.norm_padic_eq_prod _ _ (unitary _).one_mem.2, ← rpow_zero p,
      hΛ.sum_inducedPlace_sub_star_eq_zero e fun c w ↦
      ite (w = l) (-c) 0, rpow_sum_of_pos (by simpa)]; gcongr with τ
    have f σ : ‖adeleExtension σ (locIdele l (uniformizer l)).1‖ = ‖adeleExtension (F := ℂ_[p]) σ
      (ite (placeOfEmb σ = l) p 1)‖ := by split <;> subst_vars <;> simp [*,
      ↓norm_adeleExtension_eq_iff, ← hΛ.valuation_p hl, ← v_algebraMap_eq_valuation]
    erw [map_mul, adeleExtension_star, inducedPlace, ← placeOfEmb_comp_star]
    simp [f]; split_ifs <;> simp_all [norm_p_eq_inv, NeZero.ne]
  refine ⟨_, fun hj i ↦ ?_,
    fun x i ↦ have z {j} := D.projOn_translateDatum (j := j) (S := {l}) (D.mem_integralAfter
    (H.support_subset x i) (by simp_all [star_eq_iff_star_eq, IsChosen,
      l.2.mul_mem_iff_mem_or_mem])); ⟨by simp_all [Subtype.ext_iff, liftKernel_ω, -Prod.mk_one_one,
      pairWeil_eq_smul_of_projOn_eq {l}, hu.det_maxCompactAt_eq_one], fun φ u ↦ by
    have S e : let F := chain (D.liftKernel ϑ) (D.translateDatum x) e; F φ ∈ levelSpace
        (smoothFormRep ..) (maxCompactAt _ l) ∧ ∀ U X, X = -U * y e 1 →
        heckePolyOp (smoothFormRep ..) hw X (F φ) = (∏ a ∈ range e, ∏ k ∈ range (D.t + 1),
      (1 + .X * l.q ^ k • (p ^ h) ^ D.n j • C ⟨_, I a.succ⟩) : embValRing[X]).aeval U •
      F (heckePolyOp (smoothFormRep ..) hw (-U * y 0 1) φ) := by
      induction' e with e ih; simp [chain, compUpTo, u]
      refine (hecke_transfer_of_pairing (k := D.t + 1) (by clear * -; grind [card_X, n]) hu hu hw z
        _ _ (⟨_, rfl, lift_equivariant _ · · _ · |>.symm⟩) ih.1).imp_right fun E U _ o ↦ (E _).trans
        (.trans (congrArg _ (congrArg _ (ih.2 U _ ?_))) ?_) <;> simp [*, AutChar.frobValue, y, n,
        ↓spaceChar_rankTwist, ↓card_X, mul_smul, HeckeChar.atUnif, prod_range_succ_comm _ e]
      swap; congr! 3; all_goals field [NeZero.ne]
    simp [heckePolyOp, heckePolyEval, mul_smul, mul_pow, -map_prod] at S
    have S := congr((p ^ D.deltaP p / y 0 (D.ceilLogM p)) • $(sum_coeff_invOfUnit_smul_eq (r :=
      D.ceilLogM p) (by simp [coeff_zero_prod]) ?_ (S j.succ).2))
    simp [smul_sum, smul_smul, y, q, NeZero.ne, PowerSeries.coeff_mul_X_pow', apply_ite,
      ← sum_filter] at S ⊢
    convert S; all_goals clear * -; grind [n, (D.nat_le_of_hasLogBound : D.ceilLogM p ≤ D.k)]⟩⟩
  show ‖ιₚ _‖ ≤ 1; simp [norm_p_eq_inv]; grw [fun x : embValRing ↦
      @id (‖ιₚ x‖ ≤ 1) x.2,
    ← log_nonpos_iff (by bound)]
  simp (disch := positivity) [log_mul, log_div, (D.ceilLogM p).cast_choose_two ℝ, deltaP]
  grw [← D.n_mono hj, f, numInfPlaces, ← orderOf_le_card_univ, o,
    ← sub_nonneg]; simp; ring_nf; bound

