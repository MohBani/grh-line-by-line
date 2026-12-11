-- Excerpt of grh-compact New/RealPlace/FlatCharts.lean:63 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FlatCharts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)

@[simp] lemma Level.excerpt_volume_floorValues_ne_zero_ne_top : volume (F.floorValues a x y) ≠ 0 ∧
  volume (F.floorValues a x y) ≠ ∞ := ⟨(isOpen_floorValues.preimage (.prodMk_right (x,
  y))).measure_ne_zero _ ⟨0, 0, by simp [ball_spec]⟩, (((F.ball_spec.2.2.preimage_smul x⁻¹).image
  (by fun_prop)).measure_ne_top <| measure_mono_top (image_mono fun _ ↦ (subset_closure ·.1.1)) ·)⟩
