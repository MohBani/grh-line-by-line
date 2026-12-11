-- Excerpt of grh-compact New/RealPlace/LevelGauge.lean:127 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.LevelGauge

noncomputable section
open Matrix MeasureTheory Measure FI ENNReal Fintype Place TraceOne Function Filter
variable {A} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A] (ι)
  [Fintype ι] {𝔰 : Shape} (T : 𝔰.Form A) (m) [IsHermUnit T.splitGram] {l i j}
variable {ι T m} {ν ρ} [SFinite ν] [SFinite ρ] {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞}
  (F : Level ι T m) (b : Fin 𝔰.n)
namespace Level
variable {F}

@[congr] lemma excerpt_lintegral_floorMeasure_congr {μ} (e : F.floorMeasure l = μ) (h : ∀ σ ∈ GT l, f σ =
  Φ σ) : lintegral (F.floorMeasure l) f = lintegral μ Φ :=
  e ▸ lintegral_congr_of_ae_imp ae_floorMeasure_mem h

end Level
end
