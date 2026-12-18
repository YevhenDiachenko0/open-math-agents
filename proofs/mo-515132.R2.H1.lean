import OMAReductions.R_mo_515132_R2

-- Proof of OMA.R_mo_515132_R2.H1.
-- Uses the theorem `bounded_classification` proved by @bigdegenenergy in reductions/mo-515132.R2.lean (PR #301596);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_515132_R2.H1 := OMA.R_mo_515132_R2.bounded_classification
