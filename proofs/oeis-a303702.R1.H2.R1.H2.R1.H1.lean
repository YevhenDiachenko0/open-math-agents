import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1

/-!
Proof of `oeis-a303702.R1.H2.R1.H2.R1.H1`: the finite range `1151 < n ≤ 1171`.
The parent reduction already proves this hypothesis as `H1_holds`
(explicit witnesses `2n = p + 2^k + 3^m` for each `n`); this file uses it.
-/

theorem OMA.solution : OMA.R_oeis_a303702_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a303702_R1_H2_R1_H2_R1.H1_holds
