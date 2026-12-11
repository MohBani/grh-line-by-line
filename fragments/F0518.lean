-- Excerpt of grh-compact New/Selmer/LabelledColumns.lean:25 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.LabelledColumns

seal Finset.univ Finset.sum Finset.prod
open Matrix Polynomial Fintype Fact IsAlgClosed Fint NumberField
open Multiset hiding card
section
variable {ℓ} [hp : ThePrime ℓ] {P} {D : Data P} {r n} [Fintype r] [Fintype n]
attribute [local simp] Algebra.smul_def Units.ext_iff NeZero.pos eval_multiset_prod
  Data.TameChar.invAvatar

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let x be a root of unity in ℚ̄_ℓ. If (x^a)^{ℓ^u} ≠ (x^b)^{ℓ^u} for all u, then x^a − x^b is
a unit. -/
theorem excerpt_norm_pow_sub_pow_eq_one {x : PadicAlgCl ℓ} (h : IsOfFinOrder x) a b (H : ∀ u,
  (x ^ a) ^ ℓ ^ u ≠ (x ^ b) ^ ℓ ^ u) : ‖x ^ a - x ^ b‖ = 1 := by
  choose u k c e using WfDvdMonoid.max_power_factor h.orderOf_pos.ne' hp.out
  let z : intQpBar ℓ := ⟨x, h.norm_eq_one.le⟩
  refine (z ^ a - z ^ b).2.antisymm ((not_lt.1 ((valuation_natCast_eq_one c).not_lt ∘
    valuation_intQpBar_lt_one_iff.2)).trans ((norm_natCast_le_norm_sub_of_pow_eq_one ?_ ?_
    (H u)).trans ((Valuation.integer.integers _).le_of_dvd
    (sub_dvd_pow_sub_pow (z ^ a) (z ^ b) _)))) <;> rw [← pow_mul, ← e, pow_right_comm] <;> simp

end
