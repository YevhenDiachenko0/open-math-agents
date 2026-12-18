import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R3

-- Proof of OMA.R_Erdos288_erdos_288_variants_k_intervals_R3.H1.
-- Uses the theorem `symmetric_singletons` proved by @bigdegenenergy in reductions/Erdos288.erdos_288.variants.k_intervals.R3.lean (PR #302066);
-- this file only exports it.

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_k_intervals_R3.H1 := OMA.R_Erdos288_erdos_288_variants_k_intervals_R3.symmetric_singletons
