import OMAReductions.R_mo_492925_R1

-- Proof of OMA.R_mo_492925_R1.H1.
-- Uses the theorem `disjoint_subcover_case` proved by @bigdegenenergy in reductions/mo-492925.R1.lean (PR #301173);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_492925_R1.H1 := OMA.R_mo_492925_R1.disjoint_subcover_case
