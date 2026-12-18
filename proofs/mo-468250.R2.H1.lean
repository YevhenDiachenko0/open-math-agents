import OMAReductions.R_mo_468250_R2

-- Proof of OMA.R_mo_468250_R2.H1.
-- Uses the theorem `quadratic_case` proved by @bigdegenenergy in reductions/mo-468250.R2.lean (PR #301301);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_468250_R2.H1 := OMA.R_mo_468250_R2.quadratic_case
