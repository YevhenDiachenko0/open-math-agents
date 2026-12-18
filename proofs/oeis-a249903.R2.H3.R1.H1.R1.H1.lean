import OMAReductions.R_oeis_a249903_R2_H3_R1_H1_R1

-- Proof of OMA.R_oeis_a249903_R2_H3_R1_H1_R1.H1.
-- Uses the theorem `periodic` proved by @HelpfulEngineer in reductions/oeis-a249903.R2.H3.R1.H1.R1.lean (PR #301135);
-- this file only exports it.

theorem OMA.solution : OMA.R_oeis_a249903_R2_H3_R1_H1_R1.H1 := OMA.R_oeis_a249903_R2_H3_R1_H1_R1.periodic
