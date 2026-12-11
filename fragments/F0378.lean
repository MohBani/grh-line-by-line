-- Excerpt of grh-compact New/Lift/LongGap.lean:197 at commit 72fead1, modified as described in REFERENCE.md.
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
include hx in
/-- A point over p^e c with exponents o₁ and depth o gives a point over p^{e'} c of depth o'
with exponents `Lift.KummerChart.JumpLattice.improvedExponent`, if I contains all steps from o to o'
and e' ≥ e + the total cost of I. -/
lemma excerpt_pointsOver_nonempty_of_costs (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ n, o a u ≤ n → n < o' a u →
  ⟨a, n⟩ ∈ I) (he : e + ∑ n ∈ I, cost n.1 n.2 ≤ e') :
  (S.pointsOver c i e' (improvedExponent o₁ o') o').Nonempty := by
  obtain ⟨⟨s, rfl⟩, A, R, D⟩ := he.dest, S.exists_reaches_deep I
  have y {o} H : p ^ s • ⟨x, hx.1⟩ ∈ S.deepElements i o :=
    smul_of_tower_mem _ _ ⟨⟨p ^ e • c, by simp [hx.2]⟩, H⟩
  obtain ⟨z, -, D⟩ := y (smul_sub_mem_withExponents hx.2.2.1), D (y hx.2.2.2) o' H
  exact ⟨A _, (A _).2, (sub_mem_ker_iff.1 (R z).2).trans (by simp [hx.2]; module),
    mem_withExponents_of_deep (R.mem_of_stable (P := locKisinPart (withExponents ..)) (fun _ ↦
    (·.1)) (nsmul_mem hx.2.2.1 _) z) D, D⟩

end Lift.KummerChart.PairingSide
