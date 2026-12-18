import OMAReductions.R_mse_3200433_R1

-- Proof of OMA.R_mse_3200433_R1.H1.
-- Uses the theorem `bounded_case` proved by @bigdegenenergy in reductions/mse-3200433.R1.lean (PR #301669);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_3200433_R1.H1 := OMA.R_mse_3200433_R1.bounded_case
