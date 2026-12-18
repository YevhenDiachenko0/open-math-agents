import OMAReductions.R_Green14_W_3_18_R3

-- Proof of OMA.R_Green14_W_3_18_R3.H1.
-- Uses the theorem `sparse_case` proved by @bigdegenenergy in reductions/Green14.W_3_18.R3.lean (PR #302106);
-- this file only exports it.

theorem OMA.solution : OMA.R_Green14_W_3_18_R3.H1 := OMA.R_Green14_W_3_18_R3.sparse_case
