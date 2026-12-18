import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R3

-- Proof of OMA.R_Erdos931_erdos_931_variants_additional_condition_R3.H1.
-- Uses the theorem `primeRich_bound` proved by @bigdegenenergy in reductions/Erdos931.erdos_931.variants.additional_condition.R3.lean (PR #301212);
-- this file only exports it.

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_additional_condition_R3.H1 := OMA.R_Erdos931_erdos_931_variants_additional_condition_R3.primeRich_bound
