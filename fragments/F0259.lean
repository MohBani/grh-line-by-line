-- Excerpt of grh-compact New/Lift/LongGap.lean:165 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.LongGap

open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice
namespace Lift.KummerChart.PairingSide
variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {S S' :
  PairingSide O} {c : S.C} {i : Letter} (S : PairingSide O) (i : Letter) (S' : PairingSide O) (c' :
  S.C) (i' : Letter) (e : ℕ) (o₁ o' : ℕ → ℤ → ℤ)
variable {S S' : PairingSide O} {c : S.C} {i : Letter} {c' :
  S'.C} {l κ s e e' : ℕ} {o} {o' o₁ : ℕ → ℤ → ℤ} {o₂ o₃ x w y} {P : S.SidePairing S'} {n} (hK :
  n ∈ P.thirdSide.pointsOver 1 (i.stepBack l) κ o₂ o₃ ∧ ∀ a, Antitone (o₂ a)) (hx :
  x ∈ S.pointsOver c i e o₁ o) (hw : w ∈ S.kerWithExponents i o) (hy :
  y ∈ S'.kerWithExponents i o') (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ u' ∈ S'.U (i.stepBack a), 0 <
  frobExponent l 0 o₂ a (-u - u' - 1) + o a u + o' a u') (g : galMonoid) (I : Finset ((_ : ℕ) × ℤ))

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a finite set I of steps (a, n) there is an additive map A on 𝒩, of cost the sum of
v_p(n) + d + 3a (`cost`, d = `differentExp`) over I, raising depth c to depth c' whenever I
contains all (a, n) with
c_a(u) ≤ n < c'_a(u), u an allowed jump. -/
lemma excerpt_exists_reaches_deep : ∃ A, S.Reaches (∑ q ∈ I, cost q.1 q.2) A ∧ ∀ ⦃i c x⦄, x ∈ S.deepElements
  i c → ∀ c', (∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ n, c a u ≤ n → n < c' a u → ⟨a, n⟩ ∈ I) → A x ∈
  S.deepElements i c' := I.induction_on_max_value (·.2) ⟨.id _, by simp [Reaches], fun _ _ _ m _ J ↦
  m.imp_right fun m g ↦ mem_withExponents_of_le (m g) (by simp_all)⟩ fun ⟨a, n⟩ I q N ⟨A, R, Y⟩ ↦ by
  obtain ⟨_, t, υ, Z⟩ := S.extLattice.exists_reaches_depth_succ a n
  let B := p ^ cost a n • .id _ + ∑ l, AddMonoidHom.mk' (S.extLattice.coordRetract <|
    υ • ⟨_, smul_sub_mem_zTau_kisinLocAinf (t l) ·.2⟩) (by simp [← map_add, add_sub_add_comm])
  have T : S.Reaches (cost a n) B := fun i c x ⟨⟨_, f⟩, m⟩ ↦ by
    simp [B] at f ⊢
    exact sum_mem fun l _ ↦ ⟨coordRetract_mem_withExponents _ (smul_mem _ υ
      (smul_sub_mem_zTauUnit_smul_of_deep x.2 (m _))), by simp [S.projTriv.map_coordRetract _ 0,
      ← f, constantAt, gal_smul_letterProj, k.galMonoid.smul_def]⟩
  refine ⟨B.comp A, fun i c x m ↦
    (sub_mem_iff_left _ (T (R.mem_of_stable kerWithExponents_le_deepElements m m))).1 (by
    simp [← smul_sub, R m, q, pow_add, mul_smul, nsmul_mem]), fun i c x m d J ↦ ?_⟩
  have Y := Y m (fun b u ↦ ite (b = a ∧ d b u = n + 1) n (d b u))
    (have := (J · · · (n + 1)); by clear * - this J N q; grind)
  refine (T.mem_of_stable kerWithExponents_le_deepElements Y Y).imp_right fun H g ↦
    mem_withExponents_of_mem_hodgeFil (H g) fun b u v l μ m ↦ ?_
  obtain ⟨y : (A x).1 ∈ invariantsMod _, rfl, e⟩ := Y.2, (ite_ne_right_iff.1 l.ne).1
  obtain ⟨c, f⟩ := Z _ (A x).2 μ m.1 (BdR.exists_sub_mem_of_smul_sub_mem _ _ (by
    simpa [e, ↓valueAt_smul_sub (A x).2.1 m.1] using! y ⟨_, ·, rfl⟩ |>.2 _ u v μ m))
  have F := valueAt_coordRetract_sub_mem_hodgeFil m.1 (p ^ _ • ⟨_, (A x).2.1⟩ + ∑ l,
    υ • ⟨_, smul_sub_mem_zTau_kisinLocAinf (t l) (A x).2⟩) ((valueField _).1.2 c) (by simpa using f)
  erw [e, valueAt_smul_sub (B _).2.1 m.1]
  simpa [B, coordRetract_of_mem_kisinLoc, nsmul_mem, smul_sub, galMonoid_smul_localFieldOf] using
    sub_mem (galMonoid_smul_mem_hodgeFil g F) F

end Lift.KummerChart.PairingSide
