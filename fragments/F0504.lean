-- Excerpt of grh-compact New/Selmer/HeckeStableSubspaces.lean:119 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.HeckeStableSubspaces

open Finset Fint Fintype Matrix NumberField Polynomial Submodule LevelPlaces.LevelForm
variable {P} (D' : Data P) (ϑ' : D'.Twist) {D : Data P} (ϑ : D.Twist) {p : D.Pair} {j} (H :
  p.IsRankOne j) {r n} [Fintype r] [Fintype n] {O : AuxPair D.E r n} {Z : Submodule ℂ O.FormV}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- A space Z of forms stable under all Hecke polynomials off the level lies in N if its nonzero
isotypic vectors do. -/
theorem excerpt_le_of_isotypic_mem {N : Submodule ℂ O.FormV} (hT : ∀ w hw hS X,
  Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule) (h : ∀ᵉ (x : Isotypic ..) (v ∈ Z),
  v.toSmoothForm ∈ x.1 ∧ v.toSmoothForm ≠ 0 → v ∈ N) : Z ≤ N := (gciMapComap (f := toSmoothForm)
  Subtype.val_injective).l_le_l_iff.1 (.trans (le_span_isSphericalOff _ (S := .image O.placeAt ⊤)
  (by simp [LE.le]; intros; use algFormRep_eq_self_of_mem _ (inf_trivialOn_le_levelOf (by aesop)))
  fun w h _ _ i _ ⟨y, m, e⟩ ↦ e ▸ heckeSplit_mem_of_heckePolyOp ((Submodule.map ..).comap
  (.applyₗ _)) (⟨_, hT w h (by aesop) · m, rfl⟩) i) (span_le.2 fun _ ⟨⟨v, _⟩, _, k⟩ ↦
  ⟨v, (exists_isotypic_of_isSphericalOff k).rec (by aesop)⟩))

