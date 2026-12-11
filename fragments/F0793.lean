-- Excerpt of grh-compact New/RealPlace/LevelGauge.lean:133 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.LevelGauge

noncomputable section
open Matrix MeasureTheory Measure FI ENNReal Fintype Place TraceOne Function Filter
variable {A} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A] (ι)
  [Fintype ι] {𝔰 : Shape} (T : 𝔰.Form A) (m) [IsHermUnit T.splitGram] {l i j}
variable {ι T m} {ν ρ} [SFinite ν] [SFinite ρ] {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞}
  (F : Level ι T m) (b : Fin 𝔰.n)
namespace Level
variable {F}

lemma excerpt_upperMeasure_eq_succ_mconv : F.upperMeasure l = F.upperMeasure (l + 1) ∗ₘ F.floorMeasure
  l := by grind [descConv.eq_def, floorMeasure, mconv_dirac_one]

end Level
end
