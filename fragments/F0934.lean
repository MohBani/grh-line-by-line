-- Excerpt of grh-compact New/RealPlace/FlatCharts.lean:21 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FlatCharts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
lemma Size.excerpt_mem_vecsOfSize_of_heisenbergElem {S : Size T} {u :
  Aˣ} {t} : let v := inclMatrix A (↑) *ᵥ t.1; (∃ ν ∈ T.unipotentBelow a, u⁻¹.1 • (((ν *
    heisenbergElem a t).1.1 - 1) · (eStar a)) ∈ S.vecsOfSize i) → u⁻¹.1 • v ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2 - τ * star v ⬝ᵥ T.splitGram *ᵥ v) ∈ S.ofSize i := fun ⟨ν, hν, h⟩ ↦ by
  have E n k l := congr(_ * ($(unipotentBelow_mulVec_apply hν n k l) - _) ∈ _).mp (h k)
  simp [heisenbergElem, eichlerMap, vecMulVec, inclMatrix_val_mulVec, -inclMatrix] at *; grind
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
lemma Level.excerpt_upperMeasure_isNear_le {V} (hV : ∀ a : Fin 𝔰.n, F.FloorMassLe a V 1) l c :
    F.upperMeasure l {g | F.IsNear (𝔰.ϱ + 2) (g * c)} ≤ V ^ (𝔰.n - l) := by
  induction' e : _ - l with i ih generalizing l c
  cases (by lia : l = 𝔰.n ∨ 𝔰.ϱ + 2 - l = 0) <;>
    simp [*, descConv, IsNear, measureH_spec, indicator_apply_le', -Subtype.exists]
  erw [upperMeasure_eq_succ_mconv,
    mconv_apply_eq_lintegral (measurable_mul_const c measurableSet_isNear)]
  simp [-upperMeasure, FloorMassLe] at *
  grw [← setLIntegral_eq_of_support_subset, ih, setLIntegral_const, hV ⟨l, by lia⟩ _ c.2, pow_succ]
  exacts [by lia, support_subset_iff'.2 fun _ _ ↦
    mono_null (by grind [IsNear.of_floorGroup_mul]) (ae_descConv_mem ae_floorMeasure_mem)]
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
lemma Level.excerpt_floorValues_mul (h : ξ ∈ unitriGroup (a + 1)) : F.floorValues a (ξ * x) y =
  F.floorValues a x y := by
  ext
  use .imp' (mulVec ξ⁻¹) ?_, .imp' (mulVec ξ) ?_ <;> simp <;>
    grind [unitriGroup_mulVec_dual, inv_mem h, coe_units_inv, Subgroup.coe_inv]
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
lemma excerpt_mem_vecsOfSize_of_floorBasis_mulVec {x} (h : F.floorBasis b *ᵥ x ∈ Γ.vecsOfSize j) :
  x ∈ Γ.vecsOfSize (j + 4) := by
  have := ((by simp [HasMatSize, floorBasis, mul_apply, -ite_mul, sum_boole_mul, -star_sum,
    Γ.data_mem_ofSize.2.1 _] : Γ.HasMatSize 1 (F.floorBasis b)ᴴ).mul Γ.gram_mem_ofSize.1).mulVec h
  simp_all +arith [gram_floorBasis, dotProduct]
end Gauge
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
def excerpt_HasFibreBound (Γ : Gauge F) b q j M := ∃ (Z : Type) (_ : MeasurableSpace Z)
  (ζ : Measure Z), ∃ ρ k μ, SFinite ζ ∧ MeasurePreserving k ((volume.prod volume).prod ζ) ρ ∧ ρ.map
  (F.floorBasis b *ᵥ ·) = q ∧ (∀ r, r.1 = ((k r (inl 1), k r ∘ inr ∘ inl), k r ∘ inr ∘ inr ∘ inl))
  ∧ Measurable μ ∧ (∀ p w, ζ {z | k ((p, w), z) ∈ Γ.vecsOfSize (j + 4)} ≤ μ p) ∧ ∫⁻ p, μ p ≤ M
end Gauge
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
lemma excerpt_setLIntegral_le_of_hasFibreBound {Φ G : _ → _} : Γ.HasFibreBound b q j M →
  (∀ p, Measurable (G p) ∧ ∫⁻ w, G p w ≤ K) → (∀ x ∈ Γ.vecsOfSize (j + 4), Φ (F.floorBasis b *ᵥ x) ≤
  G (x (inl 1), x ∘ inr ∘ inl) (x ∘ inr ∘ inr ∘ inl)) → ∫⁻ x in Γ.vecsOfSize j, Φ x ∂q ≤ M * K := by
  rintro ⟨Z, _, ζ, _, k, μ, _, ⟨_, rfl⟩, rfl, _, _, hμ, hM⟩ hG _
  grw [← lintegral_indicator, lintegral_map_le _ (by fun_prop),
    lintegral_map_le _ (by fun_prop), ← hM, lintegral_prod_le,
    lintegral_prod_le, ← lintegral_mul_const]
  gcongr
  grw [mul_comm, ← (hG ‹_›).2, ← lintegral_mul_const, ← hμ _ ‹_›, ← lintegral_indicator_const_le]
  gcongr; repeat grind [indicator, mem_vecsOfSize_of_floorBasis_mulVec, zero_le,
    measurableSet_vecsOfSize]
end Gauge
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
lemma excerpt_hasFibreBound_floorQuadric_of_le (e : quadricMeasure (hyperbolicGram (FloorPairs b m) (0 :
  Matrix Empty ..)) 0 (Γ.vecsOfSize (j + 5)) ≤ M) : Γ.HasFibreBound b (F.floorQuadric b) j M :=
  have N := MeasurePreserving.comp ⟨by fun_prop, rfl⟩ (measurePreserving_shuffle_coords.comp (.prod
    ⟨measurable_prodMk_right, by rw [volume_pi_eq_dirac, prod_dirac]⟩ (.id _)))
  ⟨_, _, _, _, _, _, inferInstance, .comp ⟨by fun_prop, rfl⟩ measurePreserving_shuffle_coords,
    rfl, by tauto, measurable_measure_prodMk_left (N.1 measurableSet_vecsOfSize), fun p w ↦
    measure_le_of_sub_mem fun y k ↦ ⟨y, fun z h ↦ by simp [flatChart, star_sumElim] at *; grind
    [mem_ofSize_mono, Size.sub_mem_ofSize, sub_mem_ofSize h.1.1 k.1.1]⟩, ((N.measure_preimage_le
    _).trans e).trans_eq' (Measure.prod_apply (N.1 measurableSet_vecsOfSize))⟩
end Gauge
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
lemma excerpt_hasFibreBound_floorVolume : Γ.HasFibreBound b (floorVolume b) j (Γ.Λ ^ (99 * 𝔰.n *
  (j + 6))) := have K := ((Γ.isCompact_ofSize _).measurableSet.prod measurableSet_vecsOfSize).prod
                 (measurableSet_vecsOfSize.prod (Γ.isCompact_ofSize _).measurableSet)
  ⟨_, _, _, _, _, _, inferInstance, measurePreserving_pair_sumElim.comp
    (measurePreserving_swap.comp measurePreserving_shuffle_coords), map_floorBasis_volume ..,
    by tauto, measurable_measure_prodMk_left K, fun p w ↦ measure_mono fun _ ↦ by simp; tauto, by
    simp [↓← Measure.prod_apply K, volume, ← mem_univ_pi, -Set.mem_pi]
    grw [volume_le, card_finset_fin_le, Γ.two_le_and_pairs_le.2] <;> ring_nf <;> bound⟩
end Gauge
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
lemma excerpt_lintegral_heisenbergMeasure_le {Φ Ψ : _ → _} (u : Aˣ) (k : ∫⁻ x in Γ.vecsOfSize j,
  Ψ x ∂floorVolume a.succ ≤ M) (h : ∀ t, let n := heisenbergElem a t; Φ n ≠ 0 →
    (∃ ν ∈ T.unipotentBelow a, u⁻¹.1 • (((ν * n⁻¹).1.1 - 1) · (eStar a)) ∈ Γ.vecsOfSize j) ∧
  Φ n ≤ C * Ψ (u⁻¹.1 • inclMatrix A (·.1) *ᵥ t.1)) (e : F.floorModulus a u * (Γ.Λ ^ (j + 2) * M) ≤
  K := by simp [floorModulus]; ring_nf; gcongr <;> simp) (m : Measurable Ψ := by fun_prop) : ∫⁻ n,
  Φ n ∂heisenbergMeasure a ≤ C * K := by
  grw [← e, mul_rotate', mul_rotate, floorModulus, mul_mul_mul_comm, mul_assoc, heisenbergMeasure,
    dite_eq_left, ← k, ← lintegral_mul_const, setLIntegral_map, ← lintegral_indicator_le,
    lintegral_map_le, ← lintegral_mul_const', lintegral_prod_le,
    lintegral_eq_mul_lintegral_map (map_mulVec_volume _ (u.1 • 1) _), lintegral_map_le]
  gcongr; simp [↓card_succ_le_floorOf]
  choose V E using fun {t} n ↦
    mem_vecsOfSize_of_heisenbergElem (heisenbergElem_inv (T := T) ▸ (h t n).1)
  grw [← setLIntegral_eq_of_support_subset .rfl, setLIntegral_mono _ fun t n ↦ ?_,
    setLIntegral_const, skewMeasure_le_of_sub_mem u⁻¹ fun z h y k ↦ Eq.subst (by simp; ring)
    (sub_mem_ofSize (Γ.mul_mem_ofSize Γ.data_mem_ofSize.2.2 (sub_mem_ofSize (E k.1) (E h.1)))
    (mem_ofSize_mono (sub_mem_ofSize (E h.2) (E k.2))))]
  any_goals grw [(h _ n).2, mul_comm, indicator_of_mem (by simpa [mulVec_neg] using V n)]
  repeat' first | fun_prop | simp [one_le_c_and_ne_top, ↓measurableSet_vecsOfSize, smul_smul,
    mul_pow, ← pow_mul, ← rpow_mul_natCast]
  grw [volume_le]; bound
end Gauge
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
lemma excerpt_setLIntegral_orthonormalPart_le {φ} (h : Γ.HasFibreBound b q j M) (k : ∫⁻ w in Γ.vecsOfSize
  (j + 4), φ w ≤ K) (m : Measurable φ := by fun_prop) : ∫⁻ x in Γ.vecsOfSize j,
  φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ x) ∂q ≤ M * K := setLIntegral_le_of_hasFibreBound h
  (fun _ ↦ ⟨m.indicator measurableSet_vecsOfSize, by grw [lintegral_indicator_le, k]⟩) fun x e ↦ by
  simpa [← mulVec_mulVec, comp_def, e _, show F.orthonormalPart =
    (F.floorBasis b).toCols₂.toCols₂.toCols₁ by simp [entrywise, floorBasis]] using! congr(φ
    (($(gram_floorBasis ..) *ᵥ x) ∘ inr ∘ inr ∘ inl)).le
end Gauge
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
lemma excerpt_conj_mul_inv_close_to_one (hg : g ∈ F.boxSet) (h : x ∈ Γ.positionsOfSize) (k :
  y ∈ Γ.positionsOfSize) (e : σ = g * x * (g * y)⁻¹) : Γ.HasMatSize 14 (F.g⁻¹.1 • (σ.1.1 - 1)) := by
  simpa [e] using ((Γ.hasMatSize_box hg).mul (h.2.sub k.2)).mul (((Γ.hasMatSize_box hg).mul fun a
    b ↦ by simpa using sub_mem_ofSize (Γ.mul_mem_ofSize Γ.data_mem_ofSize.1
    (k.2 a b)) (Γ.neg_star_mem_ofSize.1.2 (HasMatSize.one a b))).inv (x := g * y))
end Gauge
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
lemma excerpt_orbitPoint_mem_vecsOfSize (hσ : σ ∈ GT b) (hg : Γ.HasMatSize i g.1.1) :
    F.IsNear (b + 1) (σ * g) → orbitPoint b σ ∈ Γ.vecsOfSize (i + 6) := fun ⟨ξ, a, c⟩ k ↦ by
  simpa [orbitPoint, by simpa using floorGroup_apply_besselFrame (inv_mem hσ) (inv_mem a) k] using
    fun _ ↦ hg.mul (Γ.hasMatSize_box c).inv ..
end Gauge
end

section
open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge
lemma excerpt_hasMatSize_sub_one_of_floorValues {q} (S : Gauge F) (hj : j ≤ 𝔰.ϱ) (hp : S.IsHead j p) (hq :
  S.IsHead j q) (hS : j ≠ 0 → ∀ c ∈ S.ofSize (10 * 𝔰.n), F.g⁻¹ * c ∈ Γ.ofSize 1) : (∃ u ∈ T.besselU,
  ∃ v ∈ T.besselU, u * x ∈ F.boxSet ∧ v * (x * y) ∈ F.boxSet ∧ Γ.HasMatSize 2 (F.g⁻¹.1 • ((v *
  (x * y)).1.1 - (u * x).1.1))) → F.IsNear j ((weylElem j p)⁻¹ * x) → F.IsNear j ((weylElem j q)⁻¹ *
  (x * y)) → (∀ a, j ≤ a.1 → ∃ c : Aˣ, ↑c ∈ F.floorValues a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) → Γ.HasMatSize
  (99 * 𝔰.n) (F.g⁻¹.1 • (y.1.1 - 1)) := fun ⟨u, hu, v, hv, k, n, d⟩ l o hc ↦ .mono
  (by simpa using (Γ.hasMatSize_box k).inv.mul (d.mono.sub (.mul (hasMatSize_one_sub_inv (c := 6)
  ((unipotentBelow_eq_besselU .refl).ge (mul_mem hv (inv_mem hu))) ⟨F.star_g, Γ.data_mem_ofSize.1⟩
  fun a _ ↦ if e : a < j then have z := (hS e.ne_bot _ <| (head_entries_mem_ofSize S.hasMatSize_box
    hj l ⟨mem_unitriGroup_of_mem_besselU hu, k⟩ hp e).2.2 ·)
  ⟨u.1.1 *ᵥ Pi.single (eStar a) 1, by grind [unitriGroup_mulVec_dual (mem_unitriGroup_of_mem_besselU
    hu)], (mem_ofSize_mono <| by simpa using Γ.mul_mem_ofSize Γ.data_mem_ofSize.1 <| z ·),
    fun i ↦ by simpa [↓mulVec_mulVec] using mem_ofSize_mono (sub_mem_ofSize (z i) (hS e.ne_bot _
    ((head_entries_mem_ofSize S.hasMatSize_box hj o ⟨mem_unitriGroup_of_mem_besselU hv, n⟩ hq e).2.2
    i)))⟩ else (hc a (by lia)).elim fun c ⟨⟨w, ⟨⟨m, r⟩, z⟩, e⟩, h⟩ ↦ ⟨c⁻¹.1 • u *ᵥ w, by simp; grind
  [c.inv_mul, unitriGroup_mulVec_dual (mem_unitriGroup_of_mem_besselU hu)], (mem_ofSize_mono <| by
  simpa using Γ.mul_mem_ofSize h <| (Γ.hasMatSize_box k).mulVec (Γ.hasVecSize_ball m) ·),
  fun i ↦ by simpa using (Γ.mul_mem_ofSize h (sub_mem_ofSize (mem_ofSize_mono ((Γ.hasMatSize_box
  n).mulVec (Γ.hasVecSize_ball r) i)) (d.mulVec (Γ.hasVecSize_ball m) i)))⟩) (Γ.hasMatSize_box n))))
end Gauge
end

