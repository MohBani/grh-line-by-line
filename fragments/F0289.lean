-- Excerpt of grh-compact New/Lift/LongGap.lean:91 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_isSafe_sum {u v : _ → _} (h : ∀ i, u i ∈ S.extLattice.letterPart i ∧
  v i ∈ S'.extLattice.letterPart i)
  (f : ∀ i, P.IsSafe κ (u i) (v i)) : P.IsSafe κ (∑ i, u i) (∑ i, v i) := by
  have Z i := Fintype.sum_eq_single i fun l n ↦ show P.wittPairing (wittFst _ (u l))
    (wittFst _ (v i)) = 0 from (isUnit_teichmuller_sub (Units.ext.mt n)).smul_eq_zero.1
    (by simpa [by simpa [mem_letterPart_iff_mulZeta] using h, sub_smul] using!
    (diagTensor_induction fun _ _ ↦ diagTensor_induction (by simp [mulZeta, modPairing]) : ∀ u v,
    P.wittPairing (wittFst _ (S.extLattice.mulZeta.wittMap u)) (wittFst _ v) =
    P.wittPairing (wittFst _ u) (wittFst _ (S'.extLattice.mulZeta.wittMap v))) (u l) (v i))
  simp_all [IsSafe, smul_sum, sum_mem]

end Lift.KummerChart.PairingSide
