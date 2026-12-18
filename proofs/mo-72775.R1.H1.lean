import OMAReductions.R_mo_72775_R1

-- Proof of OMA.R_mo_72775_R1.H1.
-- Uses the theorem `cubic_bipartite_oracle` proved by @bigdegenenergy in reductions/mo-72775.R1.lean (PR #301485);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_72775_R1.H1 := OMA.R_mo_72775_R1.cubic_bipartite_oracle
