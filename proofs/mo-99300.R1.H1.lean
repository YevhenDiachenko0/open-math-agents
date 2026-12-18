import OMAReductions.R_mo_99300_R1

-- Proof of OMA.R_mo_99300_R1.H1.
-- Uses the theorem `large_constants` proved by @bigdegenenergy in reductions/mo-99300.R1.lean (PR #301492);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_99300_R1.H1 := OMA.R_mo_99300_R1.large_constants
