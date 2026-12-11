-- Excerpt of grh-compact New/Lift/FewLowJumps.lean:148 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.FewLowJumps

open Int Finset Submodule Lift.KummerChart JumpLattice
namespace Lift.KummerChart.PairingSide
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} (S : PairingSide O) (i :
  Letter)
attribute [local grind =] stepBack_zero
variable {S : PairingSide O} {i : Letter} {c : ℕ → ℤ → ℤ} (c' : ℕ → ℤ → ℤ) (hk : IsUnramified)
  (hp : 5 ≤ p) {a η W : ℕ} {b n r : _ → ℕ} {ε : _ → _} (ha : ∀ i, b i + W + η ≤ (p - 3) * a) (hb :
  ∀ i, 6 * (a + η + W) < b i) (hs : ∀ i, NoMultipleNear p (6 * (a + η + W)) (b i)) (hU : ∀ i,
  IsInJumpWindow η (ε i) (b i) W (S.U i)) (hn : ∀ i, ∑ u ∈ Icc (-↑η) ↑η,
  k.f * S.jumpMultiplicity i u ≤ n i) (hr : ∀ i, ∑ u ∈ S.U i, k.f * S.jumpMultiplicity i u ≤ r i)
include hk hp ha hb hs hU hn hr

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Few low jumps (unramified chart, p ≥ 5, window and gap hypotheses; n_i, r_i bound f times
the low, all jumps at i): on a ℤ_p-submodule of C of colength ≤ 11Σ_i(n_i(a+1) + r_i(W+1)),
α(d) ∪-pairs to a coboundary with every α'(c) of paired sides with opposite windows. -/
theorem excerpt_exists_scaledCupBounds_few_low_jumps (hη : 1 ≤ η) : ∃ V : Submodule ℤ_[p] _, relLength ⊤ V ≤
  ↑(11 * ∑ i, (n i * (a + 1) + r i * (W + 1))) ∧ ∀ T (P : SidePairing T S) c, (∀ i,
  IsInJumpWindow η (-ε i) (b i) W (T.U i)) → ∀ d ∈ V, P.ScaledCupBounds 0 c d := by
  refine ⟨_, (relLength_iInf_le ..).trans ((sum_le_sum fun i _ ↦ (relLength_comap ..).trans_le
    (map_top (S.constantAt i) ▸ exists_relLength_deepConstants_le hk hp ha hb hs hU hn hr
    i :)).trans (mod_cast by simp [← mul_sum, ← sum_mul, Equiv.sum_comp]; lia)), fun _ P c V d
    h ↦ P.scaledCupBounds_of_points_at_cuts (e' := 0) ⊤ (ε · = 1) 1 (by simp; tauto) (fun i _ ↦
    ((mem_iInf _).1 h i).rec fun x ⟨⟨s, _, t⟩, e⟩ ↦ ⟨⟨_, 0, pointsOver_nonempty_of_noMultipleNear
    (pointsOver_nonempty_of_killsCokernel (killsCokernel_of_isUnramified 0 a ?_ hk hp) c) (hs i)
    (raisedAtE (2 * a + η)) ?_, ⟨⟩, ?x⟩, ⟨_, 1, ⟨_, x.2, by simpa, mem_withExponents_of_deep
    s t, t⟩, ⟨⟩, ?y⟩, pointsOver_nonempty_of_noMultipleNear (pointsOver_nonempty_of_killsCokernel
    (killsCokernel_of_isUnramified 0 a ?_ hk hp) 1) (hs i) (raisedAtE a) ?_, ?_⟩) (by simp [hk.2])⟩
  case x | y => rintro (_ | _ | _) u _ v _ <;> obtain ⟨w, x, _, _, e | e⟩ := V _ _ ‹_›, hU _ _
                  ‹_›, hb (k.letterFrob.symm i), hb i, units_eq_one_or (ε i) <;> simp [e, raisedAtE,
    stdExponent, abs_le, ite_apply] at w x ⊢ <;> omega
  all_goals clear * - ha hb hU V hη; grind (splits := 15) [mem_image₂, Antitone]

end Lift.KummerChart.PairingSide
