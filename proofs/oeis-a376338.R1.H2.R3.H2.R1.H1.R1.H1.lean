import OMAReductions.R_oeis_a376338_R1_H2_R3_H2_R1_H1_R1

-- Proof of OMA.R_oeis_a376338_R1_H2_R3_H2_R1_H1_R1.H1.
-- Uses the theorem `few` proved by @HelpfulEngineer in reductions/oeis-a376338.R1.H2.R3.H2.R1.H1.R1.lean (PR #301123);
-- this file only exports it.

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R3_H2_R1_H1_R1.H1 := OMA.R_oeis_a376338_R1_H2_R3_H2_R1_H1_R1.few
