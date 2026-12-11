-- Excerpt of grh-compact New/Columns/LocalStatement.lean:148 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- For L listing distinct primes of Λ, some linear t commutes on the j-th data with G_f × K_0; for
j < m, lifting by t·datum equals lifting after ∏_L Y_l, and Hecke translates off L raise as in
`Data.IsGoodDatum.mem_raises`, with ∑_L(δ_p − A_l) added to the exponent of p. -/
theorem Data.IsGoodDatum.excerpt_exists_move_markOperator j {L : List Λ} (hn : L.Nodup) : ∃ t : End ℂ _,
  ∀ x ∈ Ψ.support, let Φ := t (translateDatum x
    j); let k := D.liftKernel ϑ j; let C := chain (D.liftKernel ϑ) (translateDatum x)
      (∀ a, ∀ b ∈ Kf .., k.ω (a, b) Φ = t (k.ω (a, b) (translateDatum x j))) ∧
        (∀ y, k.lift Φ (C j y.1) = C _ ((L.map hΛ.markOperator).prod y)) ∧ ∀ g, j < D.m →
        (∀ l, ite (l ∈ L) (g l = 1) (∃ i ≤ D.ceilLogM p, g l ∈ basicDoubleCoset _ l.1 i)) →
        k.ω (1, atSplits hΛ.1 g) Φ ∈ k.raises 1 1 (p ^ ((L.map fun l ↦ (D.deltaP p -
        markExponent l.1 : ℝ)).sum + ∑ l ∈ Λ, markExponent l + liftLoss Λ j)) := by
  induction' hn with l L hl _ ih
  use 1, fun x h ↦ ⟨by simp, by tauto, fun _ _ ↦ by simpa using H.mem_raises hQ hΛ h j⟩
  choose t e f ih using ih; have z := hΛ.star_ne l.2
  choose a ha u k using H.exists_hecke_transfer hQ hΛ _ l.2 z j
  let ρ := (D.liftKernel ϑ j).ω.comp (.inr ..); let s : ℂ := p ^ markExponent l.1 / p ^ D.deltaP p
  use (∑ i ≤ D.ceilLogM p, (a i * s) • heckeSplit ρ z i) * t; intro x r
  have h :
    t (D.translateDatum x j) ∈ levelSpace ρ (maxCompactAt _ l.1) := by simp +contextual [ρ, *]
  use fun a b c ↦ ?_, fun y ↦ ?_, fun g hj hc ↦ ?_
  simp [← e x r, c, ρ, by simpa [Kernel.ω_ω] using
    (map_heckeSplit z · ((D.liftKernel ϑ j).ω (a, 1)) (π' := ρ) (by simp [Kernel.ω_ω]) |>.symm.trans
    (congrArg _ (heckeSplit_comm_of_atPlace_mem z _ h (mem_Kf_iff.1 c l))))]
  refine .trans ?_ ((k x r _ (levelSpace_anti (hΛ.maxCompactAt_le_columnLevel l.2)
    (s • (L.map hΛ.markOperator).prod y).2)).trans ?_) <;>
    simp [← f x r, smul_smul, s, NeZero.ne, mul_div_cancel₀, IsMarked.markOperator]
  congr!; exact map_heckeSplit _ _ ((D.liftKernel ϑ j).lift.flip _) (by simp [ρ,
    ← lift_equivariant _ 1])
  simp [heckeSplit, heckeGL, heckeFun_sum, smul_sum]; refine sum_mem fun i c ↦ sum_mem fun k h ↦ ?_
  simp at h; simp [h, Kernel.ω_ω, ρ, ← map_mul,
    ← @id (atSplits hΛ.1 _ = _) (MonoidHom.noncommPiCoprod_mulSingle ..)]
  refine smul_mem_raises _ (ih x r _ hj ?_) ?_
  simp [Pi.mulSingle, Function.update]; clear * - hc h hl c; grind
  simp [s, rpow_add, rpow_sub, NeZero.pos, norm_p_eq_inv]
  grw [@id (‖ιₚ (a i)‖ ≤ 1) (ha hj i)]; simp [field]

