import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3

-- Proof of OMA.R_RamseyNumbers_ramsey_number_four_five_R3.H1.
-- Uses the theorem `lower_witness` proved by @bigdegenenergy in reductions/RamseyNumbers.ramsey_number_four_five.R3.lean (PR #301912);
-- this file only exports it.

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R3.H1 := OMA.R_RamseyNumbers_ramsey_number_four_five_R3.lower_witness
