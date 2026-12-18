import OMAReductions.R_mse_3040258_R2

-- Proof of OMA.R_mse_3040258_R2.H1.
-- Uses the theorem `bounded_rank_obstruction` proved by @bigdegenenergy in reductions/mse-3040258.R2.lean (PR #301952);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_3040258_R2.H1 := OMA.R_mse_3040258_R2.bounded_rank_obstruction
