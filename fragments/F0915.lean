-- Excerpt of grh-compact New/Filling/ColumnCoords.lean:19 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.ColumnCoords

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
seal Finset.univ Finset.sum Finset.prod
open Equiv Grading Matrix
namespace Filling.Fits
attribute [local simp] adelicEquiv adelicToFin inclHFin basisScale inclX Shape.besselIndexEquiv
  U.map U.reindex U.sum Units.ext_iff toBesselH
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η} [Frame 𝔰 ε]
  (h : S.Fits V l kw Y η)
lemma excerpt_mem_unipotent_iff {g} : (g ∈ Y.unipotent ↔ h.adelicEquiv g ∈ besselU) ∧ (g ∈ Y.besselGroup ↔
  h.adelicEquiv g ∈ besselS) := by constructor <;> apply forall₂_congr <;> simp! [h.index_eq,
  gradeOf, FI.level, Functor.map, Space.ratCoordMatrix] <;> grind-ring -linarith
end Filling.Fits
end

section
seal Finset.univ Finset.sum Finset.prod
open Equiv Grading Matrix
namespace Filling.Fits
attribute [local simp] adelicEquiv adelicToFin inclHFin basisScale inclX Shape.besselIndexEquiv
  U.map U.reindex U.sum Units.ext_iff toBesselH
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η} [Frame 𝔰 ε]
  (h : S.Fits V l kw Y η)
lemma excerpt_adelicToFin_adelicEquiv_inclX a : S.adelicToFin (h.adelicEquiv (Y.inclX a)) =
  S.inclHFin a.2 := by
  simp [← ext_iff, h.index_eq, apply_ite Prod.snd]; and_intros <;> intros <;> first | rfl | grind
end Filling.Fits
end

section
seal Finset.univ Finset.sum Finset.prod
open Equiv Grading Matrix
namespace Filling.Fits
attribute [local simp] adelicEquiv adelicToFin inclHFin basisScale inclX Shape.besselIndexEquiv
  U.map U.reindex U.sum Units.ext_iff toBesselH
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η} [Frame 𝔰 ε]
  (h : S.Fits V l kw Y η)
lemma excerpt_adelicToInf_inclX a : S.adelicToInf (h.adelicEquiv (Y.inclX a)) = (toBesselH 𝔰 1 ⟨a.1 ·,
  @signMatrix_one .. ▸ (a.1 _).2⟩) := by
  ext _ (_ | (_ | _) | _) (_ | (_ | _) | _) <;>
    simp [h.index_eq, adelicToInf_apply, one_apply, apply_ite Prod.fst, ite_apply] <;>
    first | rfl | lia | (split_ifs <;> simp_all; lia)
end Filling.Fits
end

section
seal Finset.univ Finset.sum Finset.prod
open Equiv Grading Matrix
namespace Filling.Fits
attribute [local simp] adelicEquiv adelicToFin inclHFin basisScale inclX Shape.besselIndexEquiv
  U.map U.reindex U.sum Units.ext_iff toBesselH
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η} [Frame 𝔰 ε]
  (h : S.Fits V l kw Y η)
noncomputable def excerpt_weylBesselEquiv : {A : _ ≃ₗ[ℂ] _ // ∀ (g : _ → _) y v, A v ⬝ᵥ S.besselFn
  ((toBesselH 𝔰 1 <| g ·) * y) = A (schur kw (g · |>.1.1ᵀ) *ᵥ v) ⬝ᵥ S.besselFn y} := by
  choose A A' _ _ t using (h.1 · |>.2)
  let e := (funUnique Unit (WeylIndex 𝔰.κ kw)).symm.trans (piComm _)
  use toLinearEquivRight'OfInv (?_ : (kroneckerPi A').submatrix id e * (kroneckerPi A).submatrix e
    id = 1) ?_ <;> simp [← coe_refl, ← kroneckerPi_mul, *]
  intros; rw [← vecMul_transpose]; repeat erw [← dotProduct_mulVec]
  congr 1; ext; simpa [mulVec_eq_sum, Fintype.prod_sum, reindex_equiv e,
    schur_apply_eq_prod (κ := kw)] using! congr(∏ v, $(t v ..) _)
end Filling.Fits
end

section
seal Finset.univ Finset.sum Finset.prod
open Equiv Grading Matrix
namespace Filling.Fits
attribute [local simp] adelicEquiv adelicToFin inclHFin basisScale inclX Shape.besselIndexEquiv
  U.map U.reindex U.sum Units.ext_iff toBesselH
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η} [Frame 𝔰 ε]
  (h : S.Fits V l kw Y η)
noncomputable def excerpt_columnCoords : levelSpace (algFormRep kw 0) S.columnLevel ≃ₗ[ℂ] EuclideanSpace ℂ
  (S.Classes × S.BesselCoord) := freeLevelEquiv _ _ 1 S.aut_columnLevel ≪≫ₗ .piCongrRight (fun _ ↦
  h.weylBesselEquiv.1) ≪≫ₗ .symm (WithLp.linearEquiv .. ≪≫ₗ .curry ..)
end Filling.Fits
end

