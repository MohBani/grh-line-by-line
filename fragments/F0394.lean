-- Excerpt of grh-compact New/Lift/FewLowJumps.lean:35 at commit 72fead1, modified as described in REFERENCE.md.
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

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
include hk hn hr in
/-- Unramified chart: raising the depth from c ≥ −u to c' at φ^a E only (c'_a antitone, no
multiple of p in any (c_0(v), c_0(v)+p^a), cost ≤ A per line, plus B if |u| ≤ η) shrinks
`Lift.KummerChart.PairingSide.deepConstants` by length ≤ A·r + B·n. -/
lemma excerpt_relLength_deepConstants_le {i'} a A B (f : i.stepBack a = i') (ha : ∀ v, ∀ n ∈ Ioo (c 0 v) (c
  0 v + p ^ a), ¬↑p ∣ n) (hc : ∀ b, ∀ u ∈ S.U (i.stepBack b), -u ≤ c b u ∧ (b ≠ a → c' b u ≤ c b u))
  (ho : AntitoneOn (c' a) (S.U i')) (hA : ∀ u ∈ S.U i', ∑ n ∈ Ico (c a u) (c' a u), cost a n ≤ A +
  ite (u ∈ Icc (-↑η) ↑η) B 0) : relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c') ≤
  ↑(A * r i' + B * n i') := by
  replace hA := sum_le_sum fun u m ↦ mul_le_mul_left (hA u m) (k.f * S.jumpMultiplicity i' u)
  simp [add_mul, -mem_Icc, sum_mul, sum_sigma'] at hA
  grw [← mul_sum, hr, ← mul_sum, inter_subset_right, hn] at hA
  grw [← hA]
  clear hA
  induction' E : (S.U i').sigma fun u ↦ Ico (c a u) (c' a u) using eraseInduction with I ih
    generalizing c
  subst E
  obtain w | ⟨u, hu⟩ := by
    simpa using not_or_of_imp (exists_min_image {v ∈ S.U i' | c a v < c' a v} id)
  exact (relLength_eq_zero.2 (map_mono fun _ ↦
    And.imp id (.imp id (mem_withExponents_of_le <| · ·)))).trans_le bot_le
  have M : locKisinPart (S.kerWithExponents i c) ≤ locKisinPart
    (S.extLattice.withExponents i (raisedAtE 0)) := fun _ ↦ (mem_withExponents_of_le ·.1)
  grw [← add_sum_erase (a := ⟨u, c a u⟩), relLength_trans _ (ih (c := raiseExponent c a u) ..)]
  grw [deepConstants, deepConstants, ← relLength_comap, comap_map_eq, relLength_mono le_rfl
    (sup_le_sup_left (fun _ ↦ (·.2) : locKisinPart (S.kerWithExponents i c) ≤ _) _),
    relLength_le_of_relations] <;> intro x hx
  refine (S.exists_reaches_deep {⟨a, c a u⟩}).rec fun A ⟨R, d⟩ ↦
    mem_sup.2 ⟨_, ⟨R.mem_of_stable M hx.1 hx.2, d hx.2 _ ?_⟩, _, neg_mem (R hx.2), by simp⟩
  swap
  choose x' n m b e using (mem_sup.1 <| hx · |>.2)
  choose y d q B using (exists_inclKer_eq_of_projTriv_eq_zero <| b ·)
  peel 3 exists_comb_of_jumpMultiplicity_le c hk .refl a i f
    (by clear * - hu ho; grind [AntitoneOn]) (⟨_, B · (m _).2⟩) d with b t
  obtain ⟨w, m, z, o, s⟩ := mem_sup.1 t
  have t := sum_smul_mem (t := univ) _ b fun l _ ↦ (hx l).1
  have m : ⟨_, S.inclKer.wittMap_mem_kisinLoc w.2⟩ ∈ locKisinPart (S.kerWithExponents i _) :=
    ⟨S.inclKer.map_mem_withExponents le_rfl m, by simp⟩
  have e : _ ∈ S.deepElements i (raiseExponent c a u) :=
    ⟨sub_mem (smul_mem _ ↑p t.2.1) (kerWithExponents_le_deepElements m).1, by
    simpa -implicitDefEqProofs [eq_sub_of_add_eq' s, smul_sum, smul_comm _ (b _), ← e, q, add_sub]
      using (invariantsMod _).add_mem (sum_smul_mem _ b fun l _ ↦
      (n l).2.2) (smul_sub_mem_withExponents (S.inclKer.map_mem_withExponents le_rfl o))⟩
  -- an operator of cost `0` moves `E M` into `E ^ p ^ a M ⊆ p M + M'`: apply it to `x`
  obtain ⟨A, R, d⟩ :=
    S.exists_reaches_deep (.image (.mk 0) ((S.U i).biUnion fun v ↦ Ioo (c 0 v) (c 0 v + p ^ a)))
  rw [sum_eq_zero] at R
  obtain ⟨y, z⟩ := R.mem_of_stable le_rfl m (kerWithExponents_le_deepElements m)
  have m₂ := frobEUnit_zpow_mem_withExponents (c' := c) 0 (-p ^ a)
    (mem_withExponents_of_deep y (d (kerWithExponents_le_deepElements m) (fun b v ↦ c b v +
    raisedAtE (p ^ a) b 0) ?_).2) fun _ v _ ↦ by clear * - ha; grind [ha v 0, dvd_zero]
  obtain ⟨r, f⟩ : ↑p ∣ k.frobE 0 ^ p ^ a - k.frobE a := by simpa [k.dvd_iff_coe_dvd, frobE_eq, hk.1,
    phi_pow_smul_z, ← sub_sub, dvd_sub_left] using sub_dvd_pow_sub_pow (k.z + p) k.z _
  have n := (locKisinPart (S.kerWithExponents i c)).sub_mem (x :=
    r • ⟨_, frobEUnit_zpow_smul_mem_kisinLoc.2 (A _).2⟩) ⟨smul_mem _ r.1 m₂, by
    simp [by simpa using z]⟩ (R t.2)
  refine mem_sup.2 ⟨_, ⟨sub_mem t.1 (M n), (sub_mem t.2 (kerWithExponents_le_deepElements
    n)).imp_right fun m g ↦ mem_withExponents_of_smul not_frobE_dvd_p (m g).1.1 ?_⟩, _, n, by simp⟩
  convert (invariantsMod _).add_mem (R.mem_of_stable kerWithExponents_le_deepElements e e).2
    (smul_sub_mem_withExponents (frobEUnit_zpow_mem_withExponents a 1 m₂)) g
  simp [S_smul, ← sub_eq_iff_comm.1 f, ← frobEUnit_pow_smul, ← zpow_natCast (k.frobEUnit 0),
    sub_smul, mul_smul, smul_sub, smul_comm g, Nat.cast_smul_eq_nsmul, -map_smul]
  abel
  all_goals clear * - hu ha hc hk; cases a <;> grind [cost_le_of_isUnramified]

end Lift.KummerChart.PairingSide
