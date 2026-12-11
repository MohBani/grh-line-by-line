-- Excerpt of grh-compact New/RealPlace/FlatCharts.lean:68 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FlatCharts

open Finset Sum HyperbolicBasis ENNReal Function Level Matrix MeasureTheory Place Set Size TraceOne
  MeasureTheory.Measure
attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul
variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)

lemma Level.excerpt_floorWeight_succ : F.floorWeight (a + 1) x y =
  F.floorWeight a x y * volume (F.floorValues a x y) ^ F.volumeExponent := by
  simp [floorWeight, filter_gt_eq_Iio, prod_Iio_mul_eq_prod_Iic, filter_ge_eq_Iic]
