-- Excerpt of grh-compact New/RealPlace/LevelGauge.lean:193 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.LevelGauge

noncomputable section
open Matrix MeasureTheory Measure FI ENNReal Fintype Place TraceOne Function Filter
variable {A} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A] (ι)
  [Fintype ι] {𝔰 : Shape} (T : 𝔰.Form A) (m) [IsHermUnit T.splitGram] {l i j}
variable {ι T m} {ν ρ} [SFinite ν] [SFinite ρ] {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞}
  (F : Level ι T m) (b : Fin 𝔰.n)
namespace Level
variable {F}

lemma excerpt_main : F.stackMeasure 0 j =
  ascConv heisenbergMeasure j ∗ₘ descConv F.floorMeasure 0 j := j.rec (by simp! [descConv])
  (by grind [descConv_succ, ascConv_heisenbergMeasure_succ, _=_ mconv_assoc,
  mconv_comm_of_ae (F.ae_floorMeasure_mem.mono ascConv_heisenbergMeasure_dirac_comm)])

end Level
end
