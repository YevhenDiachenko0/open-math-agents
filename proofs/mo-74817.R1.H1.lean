import OMAReductions.R_mo_74817_R1

-- Proof of OMA.R_mo_74817_R1.H1.
-- Uses the theorem `finite_convex_cover_case` proved by @bigdegenenergy in reductions/mo-74817.R1.lean (PR #301487);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_74817_R1.H1 := OMA.R_mo_74817_R1.finite_convex_cover_case
