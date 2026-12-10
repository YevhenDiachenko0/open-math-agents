import Mathlib

/-!
# A066633: number of k's in all partitions of n satisfies T(n+k,k) = T(n,k) + A000041(n)

Source: https://oeis.org/A066633
Credit: @YevhenDiachenko0

T(n,k) is the number of k's in all partitions of n (triangle n ≥ 1, 1 ≤ k ≤ n).
Observation (O. E. Pol, 2012), proved in Dastidar and Gupta, Lemma 1:
T(n+k,k) = T(n,k) + A000041(n), where A000041(n) is the number of partitions of n.
Conventions: T(n,k) is the total multiplicity of the part k over all partitions of n
(Nat.Partition), which is 0 when k > n; A000041(n) is the cardinality of Nat.Partition n.
The identity is stated for every n ≥ 0 and k ≥ 1, which contains the triangle range.
-/

namespace OMA.S_oeis_a066633

/-- T(n,k): the total number of parts equal to k over all partitions of n. -/
def T (n k : ℕ) : ℕ := ∑ l : Nat.Partition n, l.parts.count k

theorem main : ∀ n k : ℕ, 1 ≤ k → T (n + k) k = T n k + Fintype.card (Nat.Partition n) := by
  sorry

end OMA.S_oeis_a066633
