-- Excerpt of grh-compact New/Lift/ExponentTheorems.lean:69 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.ExponentTheorems

namespace Lift
open Polynomial Module Finset KummerChart JumpLattice Function IsLocalRing Topology Filter
variable {p} [l : ThePrime p] [Γ :
  GroupOverGp p] {O : Type} [CommRing O] {r N : ℕ} [PadicIntegerRing O p] [TopologicalSpace Γ] {L :
  GalLattice O Γ} {U U' : _ → Finset ℤ} (k : KummerChart Γ) (ζ : LetterRoot O) (ho :
  IsOpenEmbedding Γ.overGp.toGp) {F} (hF : map k.Γ'.subtype ⊤ ≤ F)
include ho

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Unramified chart, p ≥ 5, L crystalline, U and U' in opposite windows, size and gap conditions.
Z_f(L) is orthogonal to crystalline lattices with jumps in U if neither U nor U' meets
[−a, 0), or U' lies in [−η, 0]; with ≤ m jumps in [−η, η], the defect has length ≤
11f(m(a+1) + (W+1) rk
L)·len(O/p). Orthogonal: in `Lift.cupOrthogonal`; defect: Z_f(L) modulo that part; U' holds the
jumps of L; p^f − 1 is the number of letters.

Length bound for crystalline classes with few low weights. -/
lemma KummerChart.excerpt_few_low_jumps (hk : IsUnramified) (hp : 5 ≤ p) {a η W} {b : _ → ℕ} {ε : _ →
  _} (ha : ∀ n, b n + W + η ≤ (p - 3) * a) (hη : 1 ≤ η) (hb : ∀ n, 6 * (a + η + W) < b n) (hs : ∀ n,
  NoMultipleNear p (6 * (a + η + W)) (b n)) (hL : InClass ⊤ ⊥ U' L) (hV : ∀ i, IsInJumpWindow η
  (-ε i) (b i) W (k.letterJumps ζ U i) ∧ IsInJumpWindow η (ε i) (b i) W (k.letterJumps ζ U' i)) :
  ((∀ g u, u ∈ U g ∨ u ∈ U' g → u ∉ Ico (-↑a) 0) ∨ (∀ g, U' g ⊆ Icc (-η) 0) → crysCocycles L.ρ ≤
  cupOrthogonal (InClass ⊤ ⊥ U) L) ∧ ∀ m, (∀ g, ∑ u ∈ Icc (-↑η) ↑η, jump L.ρ g u ≤ m) →
  relLength (crysCocycles L.ρ) (cupOrthogonal (InClass ⊤ ⊥ U) L) ≤
  ↑(11 * (k.f * (m * (a + 1) + finrank O L * (W + 1)))) * length O (O ⧸ Ideal.span {(p : O)}) := by
  obtain M := k.mem_cupOrthogonal_of_scaledCupBounds ζ ho le_top le_rfl hL 0
  refine ⟨fun h₀ x m ↦ ?_, fun m hm ↦ (ENat.mul_le_mul_right_iff length_pos.ne' length_ne_top).1
    ((length_restrictScalars ℤ_[p] ..).ge.trans ?_)⟩
  · simpa using M ⟨x, m⟩ fun _ _ Q
      _ ↦ by apply Q.scaledCupBounds_of_killsCokernel (κ := 0) _ hs hV <;> (try intro <;>
      and_intros <;> apply PairingSide.killsCokernel_of_isUnramified) <;> simp [*,
      hk.2] <;> clear * - h₀ ha hb hV <;> grind [letterJumps]
  rw [mul_assoc, ← length_restrictScalars, ← map_natCast (algebraMap ℤ_[p] O),
    ← Set.image_singleton, ← Ideal.map_span, ← PadicInt.maximalIdeal_eq_span_p,
    length_eq_of_surjective residue_surjective (R := _ ⧸ _) (M := O ⧸ _),
    @length_eq_finrank _ _ (Ideal.Quotient.divisionRing _), finrank_quotient_map]
  refine ((k.universalSide ζ le_top hL).exists_scaledCupBounds_few_low_jumps hk hp ha hb hs
    (hV · |>.2) (by intro; grw [← mul_sum, sum_comm, hm]) (by intro; grw [← mul_sum, sum_comm,
    sum_le_sum fun g _ ↦ (hL.isPotCrys.exists_hasJumps g).rec fun J ⟨a, e⟩ ↦ funext e ▸ a ▸
    (sum_le_sum_of_ne_zero (by simp)).trans_eq J.toFinset_sum_count_eq]) hη).rec fun V H ↦
    ((relLength_mono le_rfl (T := ((cupOrthogonal ..).submoduleOf _).restrictScalars _) fun x y ↦ by
    simpa using! M x fun _ _ a _ ↦ H.2 _ a _ (hV · |>.1) _ y).trans (H.1.trans (mod_cast
    ?_))).trans_eq'
    (by rw [relLength_eq_length_map_mkQ, Submodule.map_top, Submodule.range_mkQ, length_top]; rfl)
  simp [← mul_sum, ← sum_mul]
  grw [← card_biUnion fun _ _ _ _ h ↦ disjoint_filter.2 fun _ _ a ↦ by simpa [a]
    using! (((isUnit_teichmuller_sub (Units.ext.mt h)).map (algebraMap ..)).map theta).ne_zero,
    card_le_univ, card_algHom_eq_finrank]; lia

end Lift
