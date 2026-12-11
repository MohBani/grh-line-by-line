-- Excerpt of grh-compact New/Lift/SparseThickLetters.lean:273 at commit 72fead1, modified as described in REFERENCE.md.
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
omit hδ h₈ in
lemma SidePairing.excerpt_scaledCupBounds_two_sizes (hk : IsUnramified) (hp : 7 ≤ p) (h₀ : 5 * W ≤ G) (hG :
  G ≤ b) (hb : b < K * p ^ 2 ∧
  2 * G < K * p ∧ W ≤ K) c c' : h.ScaledCupBounds (10 ^ 4 * (K * (p.log (2 * b) + 1))) c c' := by
  obtain _ := pow_le_pow_left' hp 2, mul_le_mul_right hp (K - 1), mul_le_mul_right hp (b / p),
    b.div_mul_le_self p, @b.lt_div_mul_add p, @b.div_lt_of_lt_mul p (K * p)
  have z i : k.letterFrob (i.stepBack 2) = i.stepBack 1 ∧ k.letterFrob (i.stepBack 1) =
    i := by simp [sq]
  let s i := ite (T (k.letterFrob i)) (b / p - 7 * K) 0
  apply h.scaledCupBounds_of_cut_windows (fun i ↦
    s i < β i) s b K 1 (b / p + 12 * K) (G + W) hW hU .refl .refl <;> clear hU
  iterate 10 grind [tsub_mul, pow_one, hk.2]
  rintro i (_ | _ | _ | l) _ u <;> use 0 <;> try grind
  refine (em _).imp_right fun _ ↦ ⟨hk, ?_⟩; and_intros <;> try grind
  simp; nlinarith [(by grind : G + 7 * K ≤ b / p ∧ β i = b)]

end Lift.KummerChart.PairingSide
