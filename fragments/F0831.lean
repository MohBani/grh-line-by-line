-- Excerpt of grh-compact New/Filling/CrudeBoundDefs.lean:16 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.CrudeBoundDefs

noncomputable section
open Fintype Function Matrix
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}

lemma Filling.excerpt_reduction_apply_congr {k} l i w {a b} (h : k.1.1 a b = l.1.1 a b) :
    S.reduction k i w a b = S.reduction l i w a b := congr(⟦⟨$h _, _⟩⟧)

end
