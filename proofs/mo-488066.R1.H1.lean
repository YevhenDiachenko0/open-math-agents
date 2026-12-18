import OMAReductions.R_mo_488066_R1

-- Proof of OMA.R_mo_488066_R1.H1.
-- Uses the theorem `rational_squared_distance_case` proved by @bigdegenenergy in reductions/mo-488066.R1.lean (PR #301445);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_488066_R1.H1 := OMA.R_mo_488066_R1.rational_squared_distance_case
