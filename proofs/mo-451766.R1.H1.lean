import OMAReductions.R_mo_451766_R1

-- Proof of OMA.R_mo_451766_R1.H1.
-- Uses the theorem `prime_annihilated_images_split` proved by @bigdegenenergy in reductions/mo-451766.R1.lean (PR #301251);
-- this file only exports it.

theorem OMA.solution : OMA.R_mo_451766_R1.H1 := OMA.R_mo_451766_R1.prime_annihilated_images_split
