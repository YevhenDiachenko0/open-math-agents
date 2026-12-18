import OMAReductions.R_mo_512244_R2

-- Proof of OMA.R_mo_512244_R2.H1.
-- Uses the theorem `unshiftedCycle` proved by @bigdegenenergy in reductions/mo-512244.R2.lean (PR #301459);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_512244_R2.H1 := OMA.R_mo_512244_R2.unshiftedCycle
