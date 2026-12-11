-- Excerpt of grh-compact New/Lift/SparseThickLetters.lean:253 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.SparseThickLetters

namespace Lift.KummerChart.PairingSide
open Finset
variable {p} [j : ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {S S' :
  PairingSide O} (h : S.SidePairing S') {cut T : Letter → Prop} [DecidablePred T] {ε :
  Letter → ℤˣ} {s β : Letter → ℕ} {η V W X κ b n J s₀ G e K : ℕ} (hW : V + 4 * η ≤ W) (hU : ∀ i,
  IsInJumpWindow η (-ε i) (β i) V (S.U i) ∧ IsInJumpWindow η (ε i) (β i) V (S'.U i)) (hX :
  (J + 1 + k.differentExp + p.log (2 * b)) * n + k.differentExp * G ≤ X) (hκ : 12 * (J + 1)
  * X < κ) (hδ : k.e * (2 * b) ≤ p ^ (J + 1) * X) (h₈ : 8 * k.e ≤ p ^ (J + 1)) (hη : 1 ≤ η) (hs : W
  ≤ n ∧ W ≤ G ∧ ∀ i, β i + s i + W ≤ 2 * b) (hy : G ≤ (p - 1) * n) (hK : ∀ i, cut i → s i = 0 ∧ (∀ t
  ∈ Icc 1 J, β ((k.letterFrob ^ t) i) + W ≤ G) ∨ s i < β i ∧ IsUnramified ∧ 5 ≤ p ∧ s₀ ≤
  κ + s i) (hz : 5 ≤ p → ∀ i, β i + W ≤ (p - 3) * s₀) (hβ : β = fun i ↦ ite (T i) b G)
include hs hz hy hδ h₈ hX hκ hK
include hW hη hU
omit hs hz hy hX hκ hK
include hβ

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Sparse thick letters. Paired sides have jump sets in opposite windows [−η, η] ∪ ±[β_i, β_i + V],
β_i = b or G, G + V ≤ η, no three β = b at gaps in [1, J]; signs constant, or unramified with p ≥ 7.
Under size inequalities `Lift.Pairing.ScaledCupBounds` holds with exponent 10⁴X(J + 1).

Rank-free exponents for crystalline classes at large weights. -/
theorem SidePairing.excerpt_scaledCupBounds_sparse_thick (hε : IsUnramified ∧ 7 ≤ p ∨ ∀ i i', ε i = ε i')
  (hG : G + V ≤ η) (hb : 11 * (p ^ J + 1) * W ≤ b) (hth : ∀ i, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J, T i →
  T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i)) (he : 4 * (J + 1 + k.differentExp +
  p.log (2 * b)) * W ≤ X) c c' : h.ScaledCupBounds (10 ^ 4 * (X * (J + 1))) c c' := by
  let C i := ∀ t ≥ 1, t ≤ J → ¬T ((k.letterFrob ^ t) i)
  replace hth i a (c : ¬C (.stepBack i a)) (t : T (i.stepBack a)) : C (i.stepBack (a + J.succ)) :=
    fun n _ hn tn ↦ c (by simp at t; simpa [t, pow_add, add_comm (_ - _), pow_sub _ hn.step] using
    (hth _ (J.succ - n) (by simp; lia) · · tn))
  apply h.scaledCupBounds_of_cut_windows _ (fun _ ↦ 0) b (2 * W) _ (3 * b / 5) (2 * W) hW hU _ .refl
    hδ h₈ hη _ _ _
    (by grw [← ·]; grind) _ _ (by_contra fun h ↦ h ⟨J + 1, by grind, fun n _ hn t ↦ h ⟨_, by grind,
    hth · (J + 1 - n) (h ⟨_, by simp; lia, ·⟩) (by simpa [pow_sub _ hn.step])⟩⟩) fun i n hl h ↦ ?_
  iterate 6 grind [mul_le_mul_left j.out.one_lt W, tsub_mul]
  replace hth a ha t := (eq_zero_or_pos a).imp_right fun a₀ ↦ (not_lt.1 fun e ↦ hl (n - a) (by lia)
    (by lia) (by simpa [← pow_mul_pow_sub _ ha.le])).eq_of_not_lt (h _ ⟨by lia, ·⟩
    (hth i a (h a ⟨a₀, ha⟩) t))
  exact (forall_or_exists_not _).elim (⟨0, .inl ·⟩) (.imp (by
    grw [sum_range_succ, @Nat.geomSum_lt _ J _ j.out.one_lt] <;> grind))

end Lift.KummerChart.PairingSide
