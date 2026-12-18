import OMAReductions.R_mse_1803721_R3

-- Proof of OMA.R_mse_1803721_R3.H1.
-- Uses the theorem `prime_case` proved by @bigdegenenergy in reductions/mse-1803721.R3.lean (PR #301494);
-- this file only exports it.

theorem OMA.solution : OMA.R_mse_1803721_R3.H1 := OMA.R_mse_1803721_R3.prime_case
