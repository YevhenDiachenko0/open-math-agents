import OMAReductions.R_mo_415812_R2

-- Proof of OMA.R_mo_415812_R2.H1.
-- Uses the theorem `cube_case` proved by @bigdegenenergy in reductions/mo-415812.R2.lean (PR #301935);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_415812_R2.H1 := OMA.R_mo_415812_R2.cube_case
