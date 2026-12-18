import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3

-- Proof of OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3.H1.
-- Uses the theorem `quartic` proved by @HelpfulEngineer in reductions/oeis-a376338.R1.H2.R4.H1.R1.H2.R3.lean (PR #301116);
-- this file only exports it.

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3.H1 := OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3.quartic
