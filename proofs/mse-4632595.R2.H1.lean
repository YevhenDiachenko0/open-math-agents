import OMAReductions.R_mse_4632595_R2

-- Proof of OMA.R_mse_4632595_R2.H1.
-- Uses the theorem `finite_case` proved by @bigdegenenergy in reductions/mse-4632595.R2.lean (PR #301677);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_4632595_R2.H1 := OMA.R_mse_4632595_R2.finite_case
