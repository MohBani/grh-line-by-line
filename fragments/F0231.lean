-- Excerpt of grh-compact New/Lift/LongGap.lean:366 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.LongGap

open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice
namespace Lift.KummerChart.JumpLattice

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
seal Finset.univ Finset.sum Finset.prod in
/-- Unramified chart: if u has multiplicity ≤ n at the letter b steps before l and o_b(u) <
o_b(v) for jumps v < u, any fn+1 elements of 𝒩 with exponents o have a ℤ_p-combination, one
coefficient 1, in the sum of the `locKisinPart`s of `withExponents` l (o + 1 at E) and of
`withExponents` l (`raiseExponent` o b u). -/
lemma excerpt_exists_comb_of_jumpMultiplicity_le {p} [ThePrime p] [Γ : GroupOverGp p] {k :
  KummerChart Γ} {O} {L : JumpLattice O} o (hk : IsUnramified) {i u n} (hn :
  L.jumpMultiplicity i u ≤ n) b l (f : .stepBack l b = i) (ho : ∀ v ∈ L.U i, v < u → o b u < o b v)
  (x : Fin (k.f * n + 1) → kisinLoc) (X : ∀ j, ↑(x j) ∈ L.withExponents l o) : ∃ᵉ (c :
  _ → ℤ_[p]) (j), c j = 1 ∧ ∑ j, c j • x j ∈ locKisinPart (L.withExponents l fun a v ↦
  o a v + ite (0 = a) 1 0) ⊔ locKisinPart (withExponents l (raiseExponent o b u)) := by
  obtain ⟨⟨r, q, ν, R⟩, rfl⟩ := exists_span_formsOfType_mod_pred i u, f
  choose t ht using fun l m ↦ mem_hodgeFil (n :=
    o b u).1 (valueAt_mem_of_hodgeFil_le _ (X l) (ν m).2)
  -- Auerbach: all the leading terms are integral combinations of at most `r` of them
  let U := (Matrix.of (thetaBdR <| t · ·)).toLin'.range
  choose s z H B using exists_auerbach (finBasis _ U) (.proj · ∘ₗ U.subtype)
    (by bound) (.id _) fun _ ↦ continuous_bot
  choose A hA using fun l m ↦ theta_surjective ⟨(z m).1 l, by simpa using B l m⟩
  choose w y hw using fun l m ↦ by simpa [Chart.frobE, Fin.exists_fin_succ_pi] using
    (k.exists_dvd_sub_sum_z_pow 0 (by simp [hk.2] : _ = 1) (k.coord₀ (FrobGroup.φ ^ b • A l m)))
  have S r := sum_smul_mem _ r (t := univ) fun m _ ↦ X (s m)
  -- a relation among the `W`-parts of the coefficients, divided by its entry of least valuation
  obtain ⟨a, e, n⟩ := Fintype.not_linearIndependent_iff.1 (mt (·.fintype_card_le_finrank (b := w)
    (R := ℤ_[p])) (by simp [finrank_wittFq]
                      grw [finrank_range_le, finrank_fin_fun, q, hn, mul_comm]))
  choose l c g using by simpa [addVal_le_iff_dvd] using Finite.exists_min (addVal _ ∘ a)
  rw [_root_.funext g] at e n; simp [mul_smul, ← smul_sum, funext_iff] at e n
  refine ⟨c, l, by simpa [n] using g l,
    Eq.subst (by ext; simp [-sum_add_distrib, coordRetract_of_mem_kisinLoc, smul_sum, ← hw,
    coordRetract_sum (y := ⟨_, (S _).1.1⟩) _ rfl, sub_smul, smul_sub, @sum_comm (Fin (finrank _ U)),
    ← smul_assoc, ← sum_smul, e.resolve_left n.1, S_smul]) (sum_smul_mem _ c (t :=
    univ) fun l _ ↦ have T := sub_mem (X l) (S (FrobGroup.φ ^ b • A l ·)); add_mem_sup
    (s := k.E • ∑ m, y l m • x (s m)) (t := coordRetract (⟨_, (X l).1.1⟩ - ⟨_, (S _).1.1⟩))
    (by simpa using! frobEUnit_zpow_mem_withExponents 0 1 (S _)) (coordRetract_mem_withExponents _
      (mem_withExponents_of_mem_hodgeFil T fun d v _ e μ m ↦ ?_)))⟩
  obtain ⟨rfl, rfl⟩ := by simpa [raiseExponent] using e.ne
  refine (sub_mem_iff_left _ (sum_mem fun m _ ↦ smul_of_tower_mem _ _ ?_)).1 (by simpa [valueAt]
    using! (valueAt_mem_of_hodgeFil_le _ T (R μ m).choose_spec))
  simpa [ht, raiseExponent, algebraMap.smul, sub_mul, sum_mul, add_comm, smul_distrib_smul,
    smul_sub, smul_sum, -Units.val_zpow_eq_zpow_val] using! mul_mem_hodgeFil (n :=
    o d v) (algebraMap_mem_hodgeFil_one_iff (y := t l m - ∑ i,
    A l i • t (s i) m).2 (by simpa [smul_def', ← z.coord_apply,
    mul_comm, *] using! congr($(z.sum_repr ⟨_, Pi.single m 1, rfl⟩).1 l).symm)) (subset_span rfl)

end Lift.KummerChart.JumpLattice
