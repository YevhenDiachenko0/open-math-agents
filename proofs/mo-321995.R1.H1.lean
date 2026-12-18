import OMAReductions.R_mo_321995_R1

-- Proof of OMA.R_mo_321995_R1.H1.
-- Uses the theorem `selfInjectiveCase` proved by @bigdegenenergy in reductions/mo-321995.R1.lean (PR #301183);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_321995_R1.H1 := OMA.R_mo_321995_R1.selfInjectiveCase
