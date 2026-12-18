import OMAReductions.R_mse_3286093_R3

-- Proof of OMA.R_mse_3286093_R3.H1.
-- Uses the theorem `bounded_uniqueness` proved by @bigdegenenergy in reductions/mse-3286093.R3.lean (PR #301541);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_3286093_R3.H1 := OMA.R_mse_3286093_R3.bounded_uniqueness
