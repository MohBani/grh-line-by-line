-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:32 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.CokernelKillers

open Finset Int Ideal Submodule Lift.KummerChart.JumpLattice
namespace Lift

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma excerpt_sum_twoWindows_le {n p d} {c : ℤ} (m H : ℕ) (e : n ≤ p * m) (hH : |c| + n ≤ H) :
    (twoWindows n c).sum (padicValInt p · + d) ≤ (4 * m + 2) * p.log H + (4 * n + 2) * d := by
  grw [← sum_add_card_nsmul, ← sum_filter_ne_zero, sum_le_card_nsmul _ (padicValInt p)
    (p.log H) fun k _ ↦ (padicValNat_le_nat_log _).trans (by gcongr; grind), (twoWindows m (c / p)
    ).card_le_card_of_surjOn (p • ·) fun _ ↦ ?_, card_union_le, card_union_le]; grind [card_Icc]
  simp; rintro m _ _ ⟨k, rfl⟩
  use k, m.imp ?_ ?_ <;> intro <;> use ?_ <;> nlinarith [(@ediv_eq_iff_of_pos p c _ (by lia)).1 rfl]

end Lift
