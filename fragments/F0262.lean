-- Excerpt of grh-compact New/Lift/FewLowJumps.lean:101 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- Unramified chart, p ≥ 5, jumps in the windows, p away from 0 and ±b_i: the constants at i
lifting to points of `kisinLoc` of the stated sign-dependent depth have colength ≤ (2a+1)n_i +
3(W+1)r_{i−1} + 6a·n_{i−1}; n, r bound f times the low and total jump counts. -/
theorem excerpt_exists_relLength_deepConstants_le i : relLength (S.constantAt i).range
  (S.deepConstants i 0 (if ε i = 1 then raisedAtE (2 * a + η) else fun l u ↦
  if l = 1 then W + 1 - u + if |u| ≤ η then 2 * a else 0 else if l = 0 then b i + W + 2 * a else
  -u)) ≤ ↑((2 * a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by
  have U (n : ℕ) : ∑ m ∈ Ico (0 : ℤ) (n + 1), cost 0 m = padicValNat p n.factorial := by
    induction n <;> simp_all [↓← insert_Ico_right_eq_Ico_add_one, add_nonneg, cost, IsUnramified,
      Nat.factorial, padicValNat.mul]; rfl
  have h₁ : ∀ t, -↑η ≤ t → t ≤ 0 → relLength (S.constantAt i).range (S.deepConstants i t
    (raisedAtE (2 * a + η))) ≤ ↑(a * ∑ u ∈ Ico (-↑η) t, k.f * S.jumpMultiplicity i u) := by
    have X s d m H : p ^ s • S.constantAt i d ∈ S.deepConstants i m (raisedAtE (2 * a + η)) :=
      (pointsOver_nonempty_of_noMultipleNear
      (pointsOver_nonempty_of_killsCokernel (killsCokernel_of_isUnramified
      s (a - s) (by grw [← le_add_tsub]; grind) hk hp) d) (hs i) _ (by grind)).rec fun x ⟨a, b, c,
      d⟩ ↦ ⟨⟨x, a⟩, ⟨mem_withExponents_of_le c H, by simp [b, nsmul_mem], d⟩, by simp [b, hk.2]⟩
    refine Int.leInduction (fun _ ↦ by simpa [IsConcreteLE.le_iff]
      using (X 0 · _ (by grind))) fun t ht ih h₀ ↦ ?_
    rw [← sum_Ico_add_eq_sum_Ico_add_one ht, mul_add]
    refine relLength_trans (ih (by lia))
      ((relLength_comap ..).ge.trans (relLength_le_of_relations _ (fun x ⟨_, ⟨d, e⟩, _⟩ ↦
      by simpa [e] using X a d _ (by clear * - h₀; simp; grind)) fun x l ↦ ?_))
    peel 3 exists_comb_of_jumpMultiplicity_le _ hk (sum_le_sum fun _ _ ↦
      jump_extension_le _ (by omega)) 0 i rfl (by simp [raisedAtE]) x (l · |>.1.1) with b m
    rw [sup_of_le_right fun _ e ↦ mem_withExponents_of_le e (by clear * -; grind)] at m
    exact ⟨_, (sum_smul_mem _ b fun j _ ↦ (l j).1.2).rec fun x s ↦
      ⟨mem_withExponents_of_le (mem_withExponents_of_deep m s) (by clear * - h₀; grind), x, s⟩, rfl⟩
  specialize h₁ 0 (by lia) le_rfl
  grw [Ico_subset_Icc_self, η.cast_nonneg, hn] at h₁
  split
  exact h₁.trans (mod_cast by lia)
  obtain ⟨q, h₀, -⟩ := existsUnique_add_zsmul_mem_Ico (natCast_pos.2 p.pos_of_neZero) 0
    (b i + W + 2 * a)
  simp [IsInJumpWindow] at hU h₀
  refine relLength_trans ((relLength_trans h₁ (relLength_deepConstants_le (fun l u ↦
    raisedAtE (q * p + u) l u) hk hn hr 0 0 (a + 1)
    rfl ?_ ?_ ?_ fun u hu ↦ ?_)).trans (mod_cast ?_)) (relLength_deepConstants_le _ hk hn hr _ _ _
    rfl (fun _ n x ↦ (not_dvd_iff_lt_mul_succ _ ?_).2 ⟨q, ?_⟩) ?_ ?_ fun u hu ↦ (sum_le_card_nsmul _
    _ _ fun y e ↦ cost_le_of_isUnramified hk (hs (i.stepBack 1) y ?_)).trans ?_) <;> clear h₁
  any_goals grind [card_Ico, AntitoneOn]
  split
  exact (sum_le_sum_of_subset (by grind)).trans ((U (q * p).toNat).trans_le
    (le_of_mul_le_mul_left (by rw [sub_one_mul_padicValNat_factorial]; grind [tsub_mul]) (by lia)))
  exact sum_nonpos fun y e ↦ cost_le_of_isUnramified hk fun d ↦ hs i y (by
    grind [le_of_dvd (by grind) ((dvd_mul_left _ q).sub d)]) d

end Lift.KummerChart.PairingSide
