-- Excerpt of grh-compact New/Filling/LatticeChart.lean:24 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.LatticeChart

namespace Filling
section
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} [σ : Side] {γ}

lemma excerpt_enorm_amplitude_le c c' : ‖S.amplitude c c' γ‖ₑ ≤ S.amplitudeAbs c c' γ := by grw [amplitude,
  MeasureTheory.enorm_integral_le_lintegral_enorm, enorm_toReal_smul_le, amplitudeAbs]

end
end Filling
