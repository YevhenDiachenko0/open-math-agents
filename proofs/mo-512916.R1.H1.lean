import OMAReductions.R_mo_512916_R1

-- Proof of OMA.R_mo_512916_R1.H1.
-- Uses the theorem `dephasing_case` proved by @bigdegenenergy in reductions/mo-512916.R1.lean (PR #301464);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_512916_R1.H1 := OMA.R_mo_512916_R1.dephasing_case
