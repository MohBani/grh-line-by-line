-- Excerpt of grh-compact New/Lift/LongGap.lean:463 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.LongGap

open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice
namespace Lift.KummerChart
variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L : JumpLattice O} {x :
  L.Ambient} {l A : ℕ} {i : Letter} {o : ℤ → ℤ} {S : PairingSide O} (hl : 0 < l) (l : ℕ)
open algebraMap

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Long gap, unramified chart, l > 0: if p^κ kills l letters before i, E^s kills at i, the
jumps between are ≤ g, N = s + gΣ_{t<l} p^t < A ≤ p^l δ, 3 ≤ p^l, then a point over
p^{κ+4δ}c has exponents min(A, −u−N), depth A at E, both standard elsewhere. -/
theorem PairingSide.excerpt_pointsOver_nonempty_of_long_gap {l : ℕ} (hl : 0 < l) (hk :
  IsUnramified) {κ s g δ N : ℕ} (hK : S.KillsCokernel (i.stepBack l) κ 0) (hz : S.KillsCokernel i
  0 s) (hN : s + g * ∑ t ∈ Finset.range l, p ^ t = N) (hg : ∀ t < l, ∀ u ∈ S.U (i.stepBack t), u ≤
  g) (hA : N < A) (hq : 3 * k.e ≤ p ^ l) (hδ : k.e * A ≤ p ^ l * δ) c : (S.pointsOver c i
  (κ + 4 * δ) (shiftedStd l fun u ↦ min A (-u - N)) (shiftedStd l fun _ ↦ A)).Nonempty := by
  have ⟨y, hy, F, H, _⟩ := pointsOver_nonempty_of_killsCokernel hz c
  have ⟨f, hf, H⟩ : ∃ f : ℤ[X], f.IsMonicOfDegree N ∧ aeval k.E f • y ∈ withExponents i fun a ↦
    (ite (a < l) g 0 - ·) := hN ▸ l.rec ⟨_, isMonicOfDegree_X_pow .., by
    simpa [frobEUnit_pow_smul] using! frobEUnit_zpow_mem_withExponents 0 s H⟩ fun l ⟨f, hf, H⟩ ↦ ⟨_,
    Eq.subst (by grind [sum_range_succ]) (((((isMonicOfDegree_X_sub_one ↑p).pow (p ^ l)).add_right
    (q := p) (by simp [NeZero.pos])).pow g).mul hf), by simpa [frobEUnit_pow_smul, frobE_eq,
    phi_pow_smul_z, hk.1, mul_smul] using! frobEUnit_zpow_mem_withExponents l g H⟩
  have ⟨_, r, v, E⟩ := mem_span_set'.1 (frame_theorem.1.2.1 l A δ hq hδ _
    ⟨(mem_withExponents_stdExponent_iff.1 (mem_withExponents_of_le H)).1, (smul_mem _ _ hy).2⟩)
  apply_fun letterProj i at E; simp [mem_letterPart_iff_letterProj.1 H.1.2] at E
  choose w t et using
    (by simpa [Algebra.smul_def] using k.exists_dvd_sub_sum_z_pow 0 (by simp [hk.2] : _ = 1) ·)
  obtain ⟨⟨⟨b, d⟩, d₁⟩, a, d₂⟩ := coeff_mem_constantsModE hl et
    (letterProj_mem_constantsModE hl i <| v · |>.2) (ZeroMemClass.zero_mem _) N r 0
    (min_le_left _ <| g - ·) (by simpa [E] using nsmul_mem (mem_withExponents_of_le H) _),
    coeff_mem_constantsModE hl et (letterProj_mem_constantsModE hl i <| v · |>.2.imp (.imp
    S.projTriv.wittMap_mem_frobKisinAinf fun H _ ↦ H _ ∘ S.projTriv.comp_wittMap_mem_forms) fun H
    _ ↦ H _ ∘ S.projTriv.comp_wittMap_mem_forms) ⟨constantAt_mem_locLetterPart c,
    (by simp [k.galMonoid.smul_def, constantAt, gal_smul_letterProj ·])⟩ N r (p ^ (4 * δ) •
    f) (fun _ ↦ le_rfl) (by simp [by simpa using congr(S.projTriv.wittMap $E), F, -nsmul_eq_mul])
  obtain ⟨v, ⟨hv, n⟩, q⟩ := (exists_lift_of_mem_liftIdeal (f :=
    p ^ κ) (by simpa using (phi_pow_mem_liftIdeal_iff l).2 hK)).choose_spec _
    ⟨frobEUnit_zpow_smul_mem_kisinLoc.2 a.1.1,
    frobEUnit_zpow_mem_withExponents 0 (-A) d₂ (by clear * - hA; grind)⟩
  exact ⟨_, sub_mem (nsmul_mem b.1 (p ^ κ)) (frobEUnit_zpow_smul_mem_kisinLoc.2 hv), by
    simp [q, smul_comm (_ ^ A), ← hf.1, hf.2, -nsmul_eq_mul]; module, sub_mem (nsmul_mem
    (mem_withExponents_of_le d₁ (by clear * - hA; grind)) _)
    (frobEUnit_zpow_mem_withExponents 0 _ n),
    sub_mem (nsmul_mem d _) (smul_sub_mem_withExponents (frobEUnit_zpow_mem_withExponents 0 A n))⟩

end Lift.KummerChart
