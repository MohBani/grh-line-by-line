-- Excerpt of grh-compact New/Rows/HeckeValueHeight.lean:64 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.HeckeValueHeight

open AutChar DoubleCoset Finset Fintype IsUltrametricDist LValueData Matrix LevelPlaces
  QuotientGroup Real Submodule Data.Pair
variable {P} {D : Data P} {l : ℕ} [Fact l.Prime] {E κ n : Type} [Fintype n] {X :
  LValueData D.E n} {m}
  {q : D.Pair} {ϑ} {F : Gf D.E (Fin m) → X.auxPair.FormV} (H : q.IsFlat (Fin m)) {p q₂ q₃ : D.Pair}
namespace Data

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem Pair.excerpt_xiSum_mem [PadicPlace l] (hl : l.Coprime ϑ.levelNorm) {N : Submodule embValRing _} (h :
  ∀ h, F h ∈ N) : xiSum H ϑ F ∈ N := smul_classSum_mem N (D.card_classAut_dvd_chosenGroupOrder
  (H.2.1 ▸ D.nat_le_of_hasLogBound) levelOf_le_Kf) (N.smul_mem ⟨_, mul_mem
  (by simp [← NNReal.coe_le_coe, norm_natCast_le_one, hl.norm_natCast_eq_one, -Nat.cast_prod])
  (by simpa [trivialLift_apply, smul_sum] using sum_mem fun _ _ ↦ gramForm_mem_embValRing _ (by
  simp [weylGauge, weylRep, schur_eq_one, H]) (weylGauge_pointKernel_le_one (hl := hl) ..))⟩ <| h ·)

end Data
