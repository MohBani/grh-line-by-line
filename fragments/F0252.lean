-- Excerpt of grh-compact New/Trace/GoodFormTransfer.lean:27 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodFormTransfer

namespace Data
open Kf Matrix Module Submodule LinearMap Gf Finset SetLike GradeZero Fint
variable {P} (D : Data P) {s s'} {V : Space D.E _ s} {V' : Space D.E _ s'}
  [∀ v, (toHCParam s (D.paramW v)).HasGap D.h] [∀ v, (toHCParam s' (D.paramW v)).HasGap D.h] (o :
  D.HasRigidLabels V) (o' : D.HasRigidLabels V')

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
attribute [local instance high] Finite.linearMap Finite.map
  FiniteDimensional.finiteDimensional_submodule in
/-- Assume `HasGap` for the signatures s, s' of V, V'. If a, a' times the series with terms
`Data.rallisTerm` converge to B(z, y) on V and B'(z, y) on V' for all z, y, one p in
`Data.heckeAlgebra` has B = a⟨z, py⟩ and B' = a'⟨z, py⟩. -/
lemma excerpt_exists_common_hecke_rallis ϑ j {a a'} {B B' : _ → _ → ℂ} (h : ∀ z y,
  HasSum (a * D.rallisTerm ϑ j V z y ·) (B z y))
  (h' : ∀ z y, HasSum (a' * D.rallisTerm ϑ j _ z y ·) (B' z y)) : ∃ p : D.heckeAlgebra,
  (∀ z y, B z y = a * inner ℂ z (p.1 V y)) ∧ ∀ z y, B' z y = a' * inner ℂ z (p.1 V' y) := by
  let Φ {s} V : End ℂ (@D.principalForms _ s V) →ₗ[ℂ] _ := .pi fun z ↦ .pi (innerₛₗ ℂ z ∘ₗ applyₗ ·)
  simp_rw [← Pi.hasSum] at *
  refine ((h.prodMk h').tsum_eq ▸ tsum_mem (((proj V ∘ₗ proj s).prod (proj V' ∘ₗ proj s') ∘ₗ
    D.heckeAlgebra.val.toLinearMap).range.map ((a • Φ V).prodMap
    (a' • Φ V'))).closed_of_finiteDimensional fun i ↦ ?_).elim (by rintro _ ⟨⟨p, ⟨⟩⟩, ⟨⟩⟩; tauto)
  have f {s V} (y : @D.principalForms _ s V) := by simpa using (y.2 ·)
  let r := cosetRep i
  let H := (D.chosenLevel.comap (MulAut.conj r.1⁻¹).toMonoidHom).subgroupOf D.chosenLevel
  have := H.fintypeOfIndexNeZero (IsLevel.isCompact.relIndex_ne_zero
    ((IsTopologicalGroup.continuous_conj _).1 _ isOpen_levelOf))
  exact ⟨_, ⟨(_ / _ / this.card : ℂ) • ⟨fun V ↦ .restrict _ fun y hy ↦ by
    simpa [f ⟨y, hy⟩] using sum_out_mul H (fun k ↦ V.formRep _ (k * r) y) (fun k _ h ↦ by
    simpa using congr(V.formRep _ (k * r) $(f ⟨y, hy⟩ _ h))), ∑ q : _ ⧸ H, .single ⟨q.out * r *
    q.out⁻¹, mem_trivialOn.2 fun _ ⟨x, e⟩ ↦ by simp [mem_supportedOn.1 r.2,
    places_levelModulus (S := D.levelPlaces ϑ).ge ⟨.inl x, e⟩]⟩ 1, fun _ _ _ ↦ rfl⟩,
    rfl⟩, by ext <;> simp [Φ, f, rallisTerm, cosetTerm, inner_sum, fun s
    V ↦ (@f s V · · · ▸ V.inner_formRep _ _), mul_comm_div, mul_div_assoc] <;> apply mul_left_comm⟩

end Data
