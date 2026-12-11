-- Excerpt of grh-compact New/RealPlace/LevelGauge.lean:116 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.LevelGauge

noncomputable section
open Matrix MeasureTheory Measure FI ENNReal Fintype Place TraceOne Function Filter
variable {A} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A] (ι)
  [Fintype ι] {𝔰 : Shape} (T : 𝔰.Form A) (m) [IsHermUnit T.splitGram] {l i j}
variable {ι T m} {ν ρ} [SFinite ν] [SFinite ρ] {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞}
  (F : Level ι T m) (b : Fin 𝔰.n)
namespace Level
variable {F}

lemma excerpt_measurePreserving_mulVec_orbitPoint (hs : s ∈ GT b) : MeasurePreserving (s *ᵥ orbitPoint b ·)
  (F.floorMeasure b) (F.floorQuadric b) := .comp ⟨by fun_prop,
  ((F.isDisintegration_floorVolume b rfl).map s.2 s.1.4).unique (F.isDisintegration_floorVolume b
  ((measurePreserving_floor_block_mulVec hs).of_semiconj (hfm := ⟨by fun_prop, rfl⟩)
  (inclMatrix_mulVec_floor_block b.is_le hs) (by fun_prop)).2)⟩ (measurePreserving_orbitPoint b)

end Level
end
