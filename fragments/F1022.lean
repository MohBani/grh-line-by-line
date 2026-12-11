-- Excerpt of grh-compact New/Filling/DegreeBounds.lean:42 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.DegreeBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

attribute [-simp] Fintype.card_pi
open Space Fintype Matrix Grading ProbabilityTheory
open Nat Finset Real
namespace Data
variable {P} (D : Data P)

lemma excerpt_card_besselCoord_mul_factorial_le : Fintype.card D.filling.BesselCoord * (D.k - 1)! ^ D.f ≤
  ((√√D.b ^ 5) ^ D.k) ^ D.f := by
  grw [Fintype.card_pi, prod_le_pow_card _ _ ((D.k + D.a) ^ D.k) fun v _ ↦ ?_, sub_le,
    factorial_le_pow]; simp [← mul_pow]; gcongr; use D.le_of_hasLogBound
  obtain ⟨_, A, h, ⟨⟩⟩ := (D.filling_fits.1 v).2
  grw [A.square_of_invertible _ ‹_› h,
    ← card_eq_of_equiv_fintype (schur_one_row_eq_symPowMatrix (a := D.κ v 1) (.refl _)
    ..).choose.symm, card_finsuppAntidiag_nat_eq_choose, sub_le, ← choose_symm_add, choose_le_pow]
  gcongr; all_goals grind [card_X₀, D.le_m, κ]

end Data
