import OMAReductions.R_arxiv_2201_09556_R1_H1_R1

-- Step arxiv-2201.09556.R1.H1.R1.H1: hypothesis H1 of reduction arxiv-2201.09556.R1.H1.R1
-- Credit: @YevhenDiachenko0

/-! Step arxiv-2201.09556.R1.H1.R1.H1: dropping the first letter raises a bound on the prefix
palindromic length by at most one.

Factor the prefix of length `n + 1` of `u` into at most `C` nonempty palindromes. The first one is
`a :: t`. If `t` is empty, the other palindromes factor the prefix of length `n` of the shifted
word. Otherwise `t = m ++ [a]` with `m` a palindrome, and `m`, `[a]` and the other palindromes
factor it: at most `C + 1` pieces. -/

namespace A2201_09556Shift

open OMA.S_arxiv_2201_09556

/-- The tail of a palindrome `a :: t` with `t ≠ []` is a palindrome followed by `a`. -/
private theorem tail_split {α : Type} (a : α) (t : List α) (h : (a :: t).reverse = a :: t)
    (ht : t ≠ []) : t.dropLast ++ [a] = t ∧ t.dropLast.reverse = t.dropLast := by
  obtain ⟨m, b, rfl⟩ : ∃ m b, t = m ++ [b] :=
    ⟨t.dropLast, t.getLast ht, (List.dropLast_append_getLast ht).symm⟩
  have h' : b :: (m.reverse ++ [a]) = a :: (m ++ [b]) := by
    simpa [List.reverse_append] using h
  obtain ⟨rfl, h2⟩ := List.cons.inj h'
  have hm : m.reverse = m := List.append_cancel_right h2
  simp [hm]

/-- The prefix of length `n + 1` of `u` is `u 0` followed by the prefix of length `n` of the
shifted word. -/
private theorem ofFn_shift {α : Type} (u : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => u i) = u 0 :: List.ofFn fun i : Fin n => u (1 + i) := by
  rw [List.ofFn_succ]
  simp [Fin.val_succ, Nat.add_comm]

private theorem shift_bound {α : Type} (u : ℕ → α) (C : ℕ)
    (hC : ∀ n, HasPalFactorization C (List.ofFn fun i : Fin n => u i)) (n : ℕ) :
    HasPalFactorization (C + 1) (List.ofFn fun i : Fin n => u (1 + i)) := by
  obtain ⟨L, hlen, hpal, hflat⟩ := hC (n + 1)
  rw [ofFn_shift] at hflat
  cases L with
  | nil => simp at hflat
  | cons x L2 =>
    obtain ⟨hxne, hxpal⟩ := hpal x (by simp)
    have hL2 : ∀ y ∈ L2, y ≠ [] ∧ y.reverse = y := fun y hy => hpal y (by simp [hy])
    have hlen2 : L2.length + 1 ≤ C := by simpa using hlen
    cases x with
    | nil => exact absurd rfl hxne
    | cons a t =>
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
      obtain ⟨-, hrest⟩ := hflat
      by_cases ht : t = []
      · subst ht
        exact ⟨L2, by omega, hL2, by simpa using hrest⟩
      · obtain ⟨hsplit, hm⟩ := tail_split a t hxpal ht
        by_cases hm0 : t.dropLast = []
        · refine ⟨[a] :: L2, by simp; omega, ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · simp
            · exact hL2 y hy
          · rw [← hrest, ← hsplit, hm0]
            simp
        · refine ⟨t.dropLast :: [a] :: L2, by simp; omega, ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact ⟨hm0, hm⟩
            · rcases List.mem_cons.mp hy with rfl | hy
              · simp
              · exact hL2 y hy
          · rw [← hrest]
            conv_rhs => rw [← hsplit]
            simp

end A2201_09556Shift

open A2201_09556Shift in
theorem OMA.solution : OMA.R_arxiv_2201_09556_R1_H1_R1.H1 := by
  rintro α u ⟨C, hC⟩
  exact ⟨C + 1, shift_bound u C hC⟩
