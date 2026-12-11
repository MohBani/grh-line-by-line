-- Excerpt of grh-compact New/RealPlace/LevelGauge.lean:173 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.LevelGauge

noncomputable section
open Matrix MeasureTheory Measure FI ENNReal Fintype Place TraceOne Function Filter
variable {A} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A] (ι)
  [Fintype ι] {𝔰 : Shape} (T : 𝔰.Form A) (m) [IsHermUnit T.splitGram] {l i j}
variable {ι T m} {ν ρ} [SFinite ν] [SFinite ρ] {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞}
  (F : Level ι T m) (b : Fin 𝔰.n)
namespace Level
variable {F}

lemma excerpt_ae_stackMeasure_mem : ∀ᵐ x ∂F.stackMeasure l i, x ∈ GT l :=
  ae_descConv_mem (ae_mem_mconv (eventually_and.1 ae_mem_floorUnipotent).1 ae_floorMeasure_mem)

end Level
end
