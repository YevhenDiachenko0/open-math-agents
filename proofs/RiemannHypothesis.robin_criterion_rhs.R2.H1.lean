import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R2

-- Proof of OMA.R_RiemannHypothesis_robin_criterion_rhs_R2.H1.
-- Uses the theorem `prime_case` proved by @bigdegenenergy in reductions/RiemannHypothesis.robin_criterion_rhs.R2.lean (PR #301920);
-- this file only exports it.

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R2.H1 := OMA.R_RiemannHypothesis_robin_criterion_rhs_R2.prime_case
