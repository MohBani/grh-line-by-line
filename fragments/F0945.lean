-- Excerpt of grh-compact New/Filling/LevelBridge.lean:39 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.LevelBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
section
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {R R' : Type}
  [CommRing R] [CommRing R'] (f : R →+* R')
attribute [local simp] BlockTriangular coe_ratToFin GT unipotentChar toLatBasis h termPosition
  val_toBesselH_apply_coe mul_assoc fourierChar_apply inclHFin funext_iff
attribute [-simp] Sum.forall
attribute [local aesop simp] selfDualChar gIdele splitGram middleGram latMiddleGram
  besselLatticeBasis FI.level
variable {c s c' t c'' x} {γ δ : S.G E} (u)
lemma excerpt_toLatBasis_mem_besselU : S.toLatBasis x ∈ besselU ↔ x ∈ besselU := ⟨(by
  simpa using! conj_mem_unitriangular (d := S.latBasis⁻¹) (by aesop) ·.out),
  (conj_mem_unitriangular (by aesop) ·.out)⟩
end
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
section
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {R R' : Type}
  [CommRing R] [CommRing R'] (f : R →+* R')
attribute [local simp] BlockTriangular coe_ratToFin GT unipotentChar toLatBasis h termPosition
  val_toBesselH_apply_coe mul_assoc fourierChar_apply inclHFin funext_iff
attribute [-simp] Sum.forall
attribute [local aesop simp] selfDualChar gIdele splitGram middleGram latMiddleGram
  besselLatticeBasis FI.level
variable {c s c' t c'' x} {γ δ : S.G E} (u)
lemma excerpt_ratToFin_mem_besselU : S.ratToFin γ ∈ besselU ↔ γ ∈ besselU :=
  toLatBasis_mem_besselU.trans (by simp [mem_besselU, ← algebraMap.coe_inj E (𝔸f E)]; rfl)
end
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
section
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {R R' : Type}
  [CommRing R] [CommRing R'] (f : R →+* R')
attribute [local simp] BlockTriangular coe_ratToFin GT unipotentChar toLatBasis h termPosition
  val_toBesselH_apply_coe mul_assoc fourierChar_apply inclHFin funext_iff
attribute [-simp] Sum.forall
attribute [local aesop simp] selfDualChar gIdele splitGram middleGram latMiddleGram
  besselLatticeBasis FI.level
variable {c s c' t c'' x} {γ δ : S.G E} (u)
lemma excerpt_range_inclHFin : S.inclHFin.range = besselH := le_antisymm (fun _ ⟨k, e⟩ ↦
  e ▸ inclHFin_mem_besselH k) fun _ h ↦ .imp (fun _ ↦ S.toLatBasis.eq_symm_apply.1 ∘ .symm)
  (exists_toBesselH_eq (by apply mul_mem (mul_mem _ h.out) <;> aesop) (by simp [← piBar_mul_star]))
end
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
section
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {R R' : Type}
  [CommRing R] [CommRing R'] (f : R →+* R')
attribute [local simp] BlockTriangular coe_ratToFin GT unipotentChar toLatBasis h termPosition
  val_toBesselH_apply_coe mul_assoc fourierChar_apply inclHFin funext_iff
attribute [-simp] Sum.forall
attribute [local aesop simp] selfDualChar gIdele splitGram middleGram latMiddleGram
  besselLatticeBasis FI.level
variable {c s c' t c'' x} {γ δ : S.G E} (u)
lemma excerpt_ratToFin_toBesselH γ : S.ratToFin (toBesselH _ _ γ) =
  S.inclHFin (stdEmbFin γ) := by ext; simp [stdSpace_embFin γ]
end
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
section
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {R R' : Type}
  [CommRing R] [CommRing R'] (f : R →+* R')
attribute [local simp] BlockTriangular coe_ratToFin GT unipotentChar toLatBasis h termPosition
  val_toBesselH_apply_coe mul_assoc fourierChar_apply inclHFin funext_iff
attribute [-simp] Sum.forall
attribute [local aesop simp] selfDualChar gIdele splitGram middleGram latMiddleGram
  besselLatticeBasis FI.level
variable {c s c' t c'' x} {γ δ : S.G E} (u)
def excerpt_classBasis (c : S.Classes) := (toBesselH _ ↑S.N c.out).1 * S.latBasis
end
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
section
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {R R' : Type}
  [CommRing R] [CommRing R'] (f : R →+* R')
attribute [local simp] BlockTriangular coe_ratToFin GT unipotentChar toLatBasis h termPosition
  val_toBesselH_apply_coe mul_assoc fourierChar_apply inclHFin funext_iff
attribute [-simp] Sum.forall
attribute [local aesop simp] selfDualChar gIdele splitGram middleGram latMiddleGram
  besselLatticeBasis FI.level
variable {c s c' t c'' x} {γ δ : S.G E} (u)
lemma excerpt_simpleRootSum_adelicToFin : simpleRootSum (S.adelicToFin u) =
  (simpleRootSum u).2 := by
  simp [-sum_add_distrib, simpleRootSum, snd_sum, adelicToFin, besselLatticeBasis, mul_apply,
    U.map]; congr with a
  refine a.succ.lastCases ?_ ?_ <;> simp
end
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
section
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {R R' : Type}
  [CommRing R] [CommRing R'] (f : R →+* R')
attribute [local simp] BlockTriangular coe_ratToFin GT unipotentChar toLatBasis h termPosition
  val_toBesselH_apply_coe mul_assoc fourierChar_apply inclHFin funext_iff
attribute [-simp] Sum.forall
attribute [local aesop simp] selfDualChar gIdele splitGram middleGram latMiddleGram
  besselLatticeBasis FI.level
variable {c s c' t c'' x} {γ δ : S.G E} (u)
attribute [local simp] simpleRootSum_adelicToFin
lemma excerpt_besselFn_adelicToInf_mul [Side] (h : x ∈ besselU) y : S.besselFn (S.adelicToInf x * y) =
    (stdAddChar E (↑(-(S.g * S.ϖ : E)⁻¹) * simpleRootSum x) / S.unipotentChar (S.adelicToFin x)) •
  S.besselFn y := by
  set z : 𝔸 E := _ * _; rw [show unipotentChar .. = ψf E z.2 by aesop]
  simp [besselFn, fun v ↦ (by simp [z, simpleRootSum, fst_sum, ← sum_mul, ↓adelicToInf_apply,
    ↓basisScale_besselFrame, pow_sub₀, pow_succ', div_eq_inv_mul, coe_kappa, field] : simpleRootSum
    (S.adelicToInf x v) = -π * 2 * .I * z.1 v), stdAddChar, wave, ↓sub_conj, ← Complex.exp_sum,
    mul_sum, sum_mul, ((besselSys ..).tail.isBesselFunction _).2 (S.adelicToInf x _)
    (conj_mem_unitriangular (blockTriangular_diagonal _) (h.map_mem_unitriangularOn _))]
end
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) {F} [CommRing F]
attribute [local instance 0] starRingOfComm
def excerpt_idOrInvAdjoint b :=
  cond b (MulAut.conj (isUnit (J := (S.latMiddle F).splitGram)).unit⁻¹ * invTransposeGL) 1
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) {F} [CommRing F]
attribute [local instance 0] starRingOfComm
def excerpt_reduceAboveG (x : (Σ i, S.chosenPlaces i) × _) :=
  (reduceAt x.1.2.1).comp (cond x.2 starRingAut 1).toRingHom
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) {F} [CommRing F]
attribute [local instance 0] starRingOfComm
lemma excerpt_intGL_map_reduceAboveG (k : S.latStabilizer) i w b : intGL.map (S.reduceAboveG (⟨i, w⟩, b))
  ⟨k, k.2⟩ = S.idOrInvAdjoint b (S.reduction k i w) := b.rec rfl (k.rec fun k ⟨g, e⟩ ↦ by
  obtain ⟨g, -, ⟨⟩⟩ :=
    U.mem_range_map (by simp) (Ô E).subtype_injective isUnit (S.map_splitGram_latMiddle _) congr($e)
  simpa [idOrInvAdjoint, mul_assoc, eq_inv_mul_iff_mul_eq, Units.ext_iff, map_splitGram_latMiddle,
    transpose_splitGram, -coe_units_inv]
    using! congr($(U.form_mul_inv_eq g)ᵀ.map (reduceAt w)).symm)
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) {F} [CommRing F]
attribute [local instance 0] starRingOfComm
lemma excerpt_forall_selfDualChar_mul_eq_one_iff a : (∀ r : Ô E, S.selfDualChar (r * a) = 1) ↔ a ∈ Ô E := by
  simpa [selfDualChar, map_eq_one_iff coeHom @Circle.ext, ← Algebra.smul_def, ← mul_neg,
    forall_ψf_mul_eq_one, ← Algebra.mul_smul_comm, S.span_ϖ, Ideal.mem_span_singleton',
    -algebraMap_smul] using ⟨(one_mul a ▸ · 1), fun h _ ↦ mul_mem (coe_mem_Ô _) h⟩
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) {F} [CommRing F]
attribute [local instance 0] starRingOfComm
lemma excerpt_inv_gIdele_smul_mem_iff r : S.gIdele⁻¹ • r.1 ∈ Ô E ↔ ∀ x, S.reduceAboveG x
  r = 0 := by simpa [dvd_def, Subtype.ext_iff,
  ← gIdele_val, -Nat.cast_mul, reduceAboveG, ← S.gIdele.inv_mul_eq_iff_eq_mul] using! S.g_dvd_iff r
end Filling
end
end

section
noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) {F} [CommRing F]
attribute [local instance 0] starRingOfComm
lemma excerpt_principalLevel_eq_unitaryLevel : S.principalLevel = unitaryLevel (Ô E) S.gIdele _ :=
  le_antisymm (fun _ ⟨k, h, e⟩ ↦ e ▸ ⟨k.2, ((S.inv_gIdele_smul_mem_iff ⟨_, _⟩).2 fun _ ↦
  map_eq_one.1 ((intGL_map_reduceAboveG ..).trans (by aesop)) · ·)⟩) fun k ⟨m, h⟩ ↦ ⟨⟨k, m⟩,
  funext₂ (map_eq_one.2 fun _ _ ↦ (inv_gIdele_smul_mem_iff ..).1 (by apply h) ⟨⟨·, ·⟩, false⟩), rfl⟩
end Filling
end
end

