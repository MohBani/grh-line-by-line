-- Excerpt of grh-compact New/Filling/FillingAdmissible.lean:30 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.FillingAdmissible

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

namespace Data
open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField
variable {P} (D : Data P)

lemma excerpt_card_classes_filling : card D.filling.Classes =
  Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k := by
  erw [card_eq_nat_card, card_classes_eq_classSum D.classAut_columnLevel_eq_bot,
    classSum_one_of_le IsLevel.le, columnLevel_zero_eq_comap, ← relIndex_mul_relIndex _ _ _
    (comap_mono (map_subtype_le _)) fun _ ↦ ((inclHFin_mem_latStabilizer _).1 · |>.1),
    relIndex_comap, map_comap_eq, ← subgroupOf_map_subtype, relIndex_map_map_of_injective _ _ (by
    simp), relIndex_ker, range_inclHFin, classSum_stdRatPoints_eq_mass,
    card_X₀]; simp [D.relIndex_latStabilizer, reducedImage]

end Data
