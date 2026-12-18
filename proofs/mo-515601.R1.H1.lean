import OMAReductions.R_mo_515601_R1

-- Proof of OMA.R_mo_515601_R1.H1.
-- Uses the theorem `boundedSuffix` proved by @bigdegenenergy in reductions/mo-515601.R1.lean (PR #301598);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_515601_R1.H1 := OMA.R_mo_515601_R1.boundedSuffix
