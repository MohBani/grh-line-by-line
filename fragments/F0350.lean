-- Excerpt of grh-compact New/Lift/LongGap.lean:317 at commit 72fead1, modified as described in REFERENCE.md.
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
variable (h : S.SidePairing S') {a κ η H W : ℕ} {b : Letter → ℕ} {ε : Letter → ℤˣ} {i : Letter} {c :
  S.C}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If p divides no nonzero integer within n of 0, ±b, and all steps from depth o to hi occur at
E in this range, a point over p^κ c with exponents lo gives one over p^{κ+(8n+4)d} c of
depth hi, exponents `Lift.KummerChart.JumpLattice.improvedExponent`. -/
theorem excerpt_pointsOver_nonempty_of_noMultipleNear {lo o n b} (hx : (S.pointsOver c i κ lo o).Nonempty)
  (hs : NoMultipleNear p n b) hi (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ y, o a u ≤ y → y < hi a u →
  a = 0 ∧ y ∈ twoWindows n b ∪ twoWindows n (-b)) : (S.pointsOver c i (κ + (8 * n + 4) *
  differentExp) (improvedExponent lo hi) hi).Nonempty := pointsOver_nonempty_of_costs hx.some_mem
  (.image (.mk 0) (twoWindows n b ∪ twoWindows n (-b))) (by grind) (by
    grw [sum_le_card_nsmul _ _ k.differentExp, card_image_le]; repeat grw [card_union_le]
    all_goals grind [cost, NoMultipleNear, padicValInt.eq_zero_iff, Int.card_Icc])

end Lift.KummerChart.PairingSide
