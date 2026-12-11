-- Excerpt of grh-compact New/Filling/CrudeBoundDefs.lean:19 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.CrudeBoundDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
lemma Filling.excerpt_exists_reduceAboveG_eq (t : ∀ _, _) : ∃ y, ∀ x, S.reduceAboveG x y = t x := ⟨∑ x,
  cond x.2 star id (surjInv (algebraMap_ResField_surjective _) (t x) • ⟨_, idem_mem_Ô {↑x.1.2}⟩), by
  simp [sum_prod_type_right, Algebra.smul_def, S.chosenPlaces_injective.eq_iff, surjInv_eq,
    reduceAboveG]
  grind [Finset.sum_eq_zero, star_idem, coe_star_Ô, reduceAt_idem, star_notMem_chosenPlaces]⟩
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
def Filling.excerpt_vectorFixer {i} (w : S.chosenPlaces i) (d : _ × {v : _ → ResField w.1 // v ≠ 0}) :=
  (MulAction.stabilizer _ (inclMatrix _ 𝔰.besselFrame *ᵥ d.2.1)).comap (.mk' (fun s : S.GRes ↦
  S.idOrInvAdjoint d.1 (s i w)) (by simp))
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
def Filling.excerpt_FixesNormAtLeast s x := ∃ A : Finset ((Σ i, S.chosenPlaces i) × _), x ≤ ∏ p ∈ A,
  S.levelPrime p.1.1 ∧ ∀ p ∈ A, ∃ v, s ∈ S.vectorFixer p.1.2 (p.2, v)
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
def Filling.excerpt_fixingSet Sg (d : ∀ _, _) := {s | (∀ w ∈ Sg, s ∈ S.vectorFixer (i := 0) w (d w)) ∧
    (Sg = Finset.univ ∨ ∃ w, ∀ l, leadingMinor ((S.latMiddle _).frameGram (s 0 w).1) l ≠ 0)}
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
abbrev Filling.excerpt_zFormPair := T.toRows₂.fromBlocks 0 0 T.toRows₂
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
def excerpt_commonLink :=
  (link γ ⊓ link γ' ⊓ (Filling.zFormPair T).mulVecLin.ker).map (.funLeft R R (.inl ∘ .inl))
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
def excerpt_HasCommonFlagVector a := ∃ x y, frameImage 1 *ᵥ x = frameImage γ.1.1 *ᵥ y ∧ x a = c ∧ y a = c' ∧
  ∀ b > a, x b = 0 ∧ y b = 0
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
def excerpt_IsNormalForm (j : ℕ) (γ : T.G) := ∃ c, c * star c = 1 ∧ ∀ a, j ≤ a.1 →
  HasCommonFlagVector γ c 1 a
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
abbrev Filling.excerpt_ratGram := (S.ratMiddle E).splitGram
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
abbrev Filling.excerpt_linkForm := (S.ratMiddle E).fromBlocks 0 0 (-S.ratMiddle E)
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
def Filling.excerpt_classCoord := (S.classBasis c)⁻¹.1
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
def Filling.excerpt_classCoordX₀ (c : S.Classes) := middleBaseChange 𝔰 S.piBar * c.out⁻¹.1.1
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
abbrev Filling.excerpt_countWeight i := Nat.card (S.reducedImage besselS) * card S.Classes / S.N ^
  (𝔰.k * numInfPlaces E) * (2 * S.tailScale ^ 2) ^ i
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
variable (j) (γ : S.G E)
def Filling.excerpt_HasLevel := IsNormalForm j.1 γ ∧ leadingMinor (S.frameProducts γ) j ≠ 0 ∧
  (𝔰.ϱ < j ↔ S.termDisc γ ≠ 0)
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
variable (j) (γ : S.G E)
def Filling.excerpt_CongruentTerms (c' : S.Classes) (γ γ' : S.G E) := ∃ s, γ ∈ S.termsOver c s c' ∧
  γ' ∈ S.termsOver c s c'
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
variable (j) (γ : S.G E)
def Filling.excerpt_termDiscNorm := ∏ v, ‖Φ v (S.termDisc γ)‖
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
variable (j) (γ : S.G E)
def Filling.excerpt_boxedPoints :=
  {y : NumberField.InfinitePlace E → 𝔰.G₁ | ∀ v, y v ∈ frameBox S.boxSize ∧ InCut (y v) S.b}
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
variable (j) (γ : S.G E)
def Filling.excerpt_IsNear := ∃ y ∈ S.boxedPoints, (S.ratToInf γ)⁻¹ * y ∈ S.boxedPoints
end
end

section
noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}
variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')
variable (S : Filling E 𝔰) (c : _)
variable (j) (γ : S.G E)
def Filling.excerpt_CharsAgree := ∀ u ∈ besselU, ∀ u' ∈ besselU, u * γ = γ * u' →
  S.unipotentChar (S.ratToFin u) = S.unipotentChar (S.ratToFin u')
end
end

