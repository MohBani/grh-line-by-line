-- Excerpt of grh-compact New/Lift/LongGap.lean:265 at commit 72fead1, modified as described in REFERENCE.md.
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
include hK hx hy H in
/-- Under the hypotheses of `Lift.KummerChart.PairingSide.SidePairing.isSafe_of_exponents` on the
point of the third side, on y and on o, o': if x is a point of S at i with all gx − x of exponents
o, then (gx − x, gy) is safe for κ, for every g in Γ'. -/
lemma SidePairing.excerpt_isSafe_smul_sub : P.IsSafe κ (g • x - x) (g • y) := by simpa using
  (P.isSafe_of_exponents hK (smul_sub_mem_kerWithExponents hx g) (add_mem
  ⟨smul_sub_mem_withExponents hy.1 g, by simp_all [kerWithExponents, k.galMonoid.smul_def]⟩ hy) H).1

end Lift.KummerChart.PairingSide
