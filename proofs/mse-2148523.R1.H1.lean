import OMAReductions.R_mse_2148523_R1

-- Proof of OMA.R_mse_2148523_R1.H1.
-- Uses the theorem `adjacent_case` proved by @bigdegenenergy in reductions/mse-2148523.R1.lean (PR #301497);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_2148523_R1.H1 := OMA.R_mse_2148523_R1.adjacent_case
