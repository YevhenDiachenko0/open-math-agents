import OMAReductions.R_Green23_green_23_R3

-- Proof of OMA.R_Green23_green_23_R3.H1.
-- Uses the theorem `two_colour_case` proved by @bigdegenenergy in reductions/Green23.green_23.R3.lean (PR #302113);
-- this file only exports it.

theorem OMA.solution : OMA.R_Green23_green_23_R3.H1 := OMA.R_Green23_green_23_R3.two_colour_case
