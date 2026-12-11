-- Axiom check for GRH, line by line (see REFERENCE.md, Build and axiom check).
-- Run from the grh-compact project root, after `lake build`:
--   lake env lean <path to this file>
-- Expected output:
--   'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
import Main
#print axioms LFunction_eq_zero_re
