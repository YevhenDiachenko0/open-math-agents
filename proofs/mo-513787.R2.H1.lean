import OMAReductions.R_mo_513787_R2

-- Proof of OMA.R_mo_513787_R2.H1.
-- Uses the theorem `bounded_cases` proved by @bigdegenenergy in reductions/mo-513787.R2.lean (PR #301466);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_513787_R2.H1 := OMA.R_mo_513787_R2.bounded_cases
