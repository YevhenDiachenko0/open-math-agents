import OMAReductions.R_mo_428490_R1

-- Proof of OMA.R_mo_428490_R1.H1.
-- Uses the theorem `small_exponents` proved by @bigdegenenergy in reductions/mo-428490.R1.lean (PR #301273);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_428490_R1.H1 := OMA.R_mo_428490_R1.small_exponents
