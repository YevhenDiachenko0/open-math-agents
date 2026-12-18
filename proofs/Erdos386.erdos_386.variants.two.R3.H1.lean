import OMAReductions.R_Erdos386_erdos_386_variants_two_R3

-- Proof of OMA.R_Erdos386_erdos_386_variants_two_R3.H1.
-- Uses the theorem `residue_obstruction` proved by @bigdegenenergy in reductions/Erdos386.erdos_386.variants.two.R3.lean (PR #301159);
-- this file only exports it.

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R3.H1 := OMA.R_Erdos386_erdos_386_variants_two_R3.residue_obstruction
