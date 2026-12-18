import OMAReductions.R_mo_486856_R1

-- Proof of OMA.R_mo_486856_R1.H1.
-- Uses the theorem `continuous_representative_case` proved by @bigdegenenergy in reductions/mo-486856.R1.lean (PR #301444);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_486856_R1.H1 := OMA.R_mo_486856_R1.continuous_representative_case
