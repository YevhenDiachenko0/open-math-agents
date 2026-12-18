import OMAReductions.R_mo_510858_R1

-- Proof of OMA.R_mo_510858_R1.H1.
-- Uses the theorem `positivePowerCase` proved by @bigdegenenergy in reductions/mo-510858.R1.lean (PR #301192);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_510858_R1.H1 := OMA.R_mo_510858_R1.positivePowerCase
