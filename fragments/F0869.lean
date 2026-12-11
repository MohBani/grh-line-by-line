-- Excerpt of grh-compact New/RealPlace/FlatCharts.lean:203 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FlatCharts

open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)
namespace Gauge

lemma excerpt_exists_hasMatSize_of_isNear (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) : F.IsNear j g →
  F.IsNear j ((weylElem j p)⁻¹ * g) → ∃ σ ∈ GT j, Γ.HasMatSize (60 * 𝔰.n ^ 2) (σ * g).1.1 ∧
  Γ.HasMatSize (99 * 𝔰.n ^ 2) (σ * ((weylElem j p)⁻¹ * g)).1.1 :=
  fun ⟨_, a, c⟩ h ↦ (exists_floorGroup_mul_unipotentBelow a).imp fun σ ⟨b, ν, n, _⟩ ↦
  ⟨b, ((weylElem_mul_left_comm b).2 ▸ (hasMatSize_of_isHead Γ.hasMatSize_box
  hj · ⟨unipotentBelow_le_unitriGroup (conj_mem_unipotentBelow b n), by aesop⟩ hp
  (conj_mem_unipotentBelow b n))) ((isNear_mul_iff (mem_unitriGroup_of_mem_floorGroup b)).2 h)⟩

end Gauge
