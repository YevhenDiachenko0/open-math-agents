import OMAStatements.S_mo_498868
import Mathlib

namespace OMA.MO498868
open OMA.S_mo_498868

variable {X : Type*} [TopologicalSpace X]

/-- The admissible moves inside `U`. -/
def Good (U : Set X) : Set (Set X) := {V | IsOpen V ∧ V.Nonempty ∧ V ⊆ U}

lemma exists_maximal (U : Set X) (τ : Set X → Set X) :
    ∃ F : Set (Set X), Maximal (fun F => F ⊆ Good U ∧ F.PairwiseDisjoint τ) F := by
  apply zorn_subset {F : Set (Set X) | F ⊆ Good U ∧ F.PairwiseDisjoint τ}
  intro c hc hchain
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
  · exact Set.sUnion_subset fun s hs => (hc hs).1
  · exact (Set.pairwiseDisjoint_sUnion hchain.directedOn).2 fun s hs => (hc hs).2

/-- A maximal family of admissible moves inside `U` with pairwise disjoint `τ`-answers. -/
noncomputable def fam (U : Set X) (τ : Set X → Set X) : Set (Set X) :=
  Classical.choose (exists_maximal U τ)

lemma fam_spec (U : Set X) (τ : Set X → Set X) :
    Maximal (fun F => F ⊆ Good U ∧ F.PairwiseDisjoint τ) (fam U τ) :=
  Classical.choose_spec (exists_maximal U τ)

lemma fam_dense (U : Set X) (hU : IsOpen U) (τ : Set X → Set X)
    (hτ : ∀ V ∈ Good U, IsOpen (τ V) ∧ (τ V).Nonempty ∧ τ V ⊆ V) :
    U ⊆ closure (⋃ V ∈ fam U τ, τ V) := by
  by_contra hnot
  set C := closure (⋃ V ∈ fam U τ, τ V) with hC
  obtain ⟨x, hxU, hxC⟩ := Set.not_subset.1 hnot
  have hmax := fam_spec U τ
  have hVgood : U ∩ Cᶜ ∈ Good U :=
    ⟨hU.inter isClosed_closure.isOpen_compl, ⟨x, hxU, hxC⟩, Set.inter_subset_left⟩
  have hsub : ∀ V ∈ fam U τ, τ V ⊆ C := fun V hV =>
    (Set.subset_biUnion_of_mem (u := fun V => τ V) hV).trans subset_closure
  have hdisj : ∀ V ∈ fam U τ, Disjoint (τ (U ∩ Cᶜ)) (τ V) := by
    intro V hV
    rw [Set.disjoint_left]
    intro y hy hy'
    exact ((hτ _ hVgood).2.2 hy).2 (hsub V hV hy')
  have hnotin : U ∩ Cᶜ ∉ fam U τ := by
    intro hin
    obtain ⟨y, hy⟩ := (hτ _ hVgood).2.1
    exact ((hτ _ hVgood).2.2 hy).2 (hsub _ hin hy)
  have hins : insert (U ∩ Cᶜ) (fam U τ) ⊆ fam U τ := by
    apply hmax.2 ⟨?_, ?_⟩ (Set.subset_insert _ _)
    · exact Set.insert_subset hVgood hmax.1.1
    · exact hmax.1.2.insert fun V hV _ => hdisj V hV
  exact hnotin (hins (Set.mem_insert _ _))

variable (σ : List (Set X) → Set X)

/-- The chosen family of second-player moves after the history `p`. -/
noncomputable def F (p : List (Set X)) : Set (Set X) := fam (σ p) (fun V => σ (V :: p))

/-- The histories of length `n` kept in the tree. -/
noncomputable def S : ℕ → Set (List (Set X))
  | 0 => {[]}
  | n + 1 => {q | ∃ p ∈ S n, ∃ V ∈ F σ p, q = V :: p}

lemma F_good (p : List (Set X)) : F σ p ⊆ Good (σ p) := (fam_spec _ _).1.1

lemma S_legal : ∀ n, ∀ p ∈ S σ n, Legal σ p := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have : p = [] := hp
    subst this
    trivial
  | succ n ih =>
    rintro q ⟨p, hp, V, hV, rfl⟩
    obtain ⟨h1, h2, h3⟩ := F_good σ p hV
    exact ⟨ih p hp, h1, h2, h3⟩

variable {σ}

lemma S_disjoint (hS : IsStrategy σ) : ∀ n, ∀ p ∈ S σ n, ∀ q ∈ S σ n, p ≠ q →
    Disjoint (σ p) (σ q) := by
  intro n
  induction n with
  | zero =>
    intro p hp q hq hne
    have h1 : p = [] := hp
    have h2 : q = [] := hq
    exact absurd (h1.trans h2.symm) hne
  | succ n ih =>
    rintro _ ⟨p, hp, V, hV, rfl⟩ _ ⟨q, hq, W, hW, rfl⟩ hne
    have hlp : Legal σ (V :: p) := S_legal σ (n + 1) _ ⟨p, hp, V, hV, rfl⟩
    have hlq : Legal σ (W :: q) := S_legal σ (n + 1) _ ⟨q, hq, W, hW, rfl⟩
    by_cases hpq : p = q
    · subst hpq
      have hVW : V ≠ W := fun h => hne (by rw [h])
      exact (fam_spec (σ p) (fun V => σ (V :: p))).1.2 hV hW hVW
    · have h1 : σ (V :: p) ⊆ σ p := ((hS _ hlp).2.2 V p rfl).trans hlp.2.2.2
      have h2 : σ (W :: q) ⊆ σ q := ((hS _ hlq).2.2 W q rfl).trans hlq.2.2.2
      exact (ih p hp q hq hpq).mono h1 h2

lemma S_dense (hS : IsStrategy σ) : ∀ n, σ [] ⊆ closure (⋃ p ∈ S σ n, σ p) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    apply subset_closure
    exact Set.mem_biUnion (show ([] : List (Set X)) ∈ S σ 0 from rfl) hx
  | succ n ih =>
    refine ih.trans (closure_minimal ?_ isClosed_closure)
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 hx
    have hlp := S_legal σ n p hp
    have hd := fam_dense (σ p) (hS p hlp).1 (fun V => σ (V :: p)) (by
      intro V hV
      have hl : Legal σ (V :: p) := ⟨hlp, hV.1, hV.2.1, hV.2.2⟩
      exact ⟨(hS _ hl).1, (hS _ hl).2.1, (hS _ hl).2.2 V p rfl⟩)
    refine closure_mono ?_ (hd hxp)
    intro y hy
    obtain ⟨V, hV, hyV⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_biUnion (show V :: p ∈ S σ (n + 1) from ⟨p, hp, V, hV, rfl⟩) hyV

end OMA.MO498868

open OMA.S_mo_498868 OMA.MO498868 in
theorem OMA.solution : type_of% @OMA.S_mo_498868.main := by
  intro X _ _ _
  rintro ⟨σ, hS, hW⟩
  have h0 := hS [] trivial
  -- the dense open sets
  set W : ℕ → Set X := fun n => ⋃ p ∈ S σ n, σ p with hWdef
  have hWopen : ∀ n, IsOpen (W n) := fun n =>
    isOpen_biUnion fun p hp => (hS p (S_legal σ n p hp)).1
  have hdense : ∀ n, Dense (W n ∪ (closure (σ []))ᶜ) := by
    intro n
    rw [dense_iff_closure_eq, closure_union, Set.eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ closure (σ [])
    · exact Or.inl (closure_minimal (S_dense hS n) isClosed_closure hx)
    · exact Or.inr (subset_closure hx)
  have hopen : ∀ n, IsOpen (W n ∪ (closure (σ []))ᶜ) := fun n =>
    (hWopen n).union isClosed_closure.isOpen_compl
  have hD := dense_iInter_of_isOpen_nat hopen hdense
  obtain ⟨x, hx0, hxI⟩ := hD.inter_open_nonempty (σ []) h0.1 h0.2.1
  have hxW : ∀ n, x ∈ W n := by
    intro n
    rcases Set.mem_iInter.1 hxI n with h | h
    · exact h
    · exact absurd (subset_closure hx0) h
  have hex : ∀ n, ∃ p, p ∈ S σ n ∧ x ∈ σ p := fun n => by
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (hxW n)
    exact ⟨p, hp, hxp⟩
  choose P hPS hPx using hex
  -- consecutive chosen histories extend each other
  have hstep : ∀ n, ∃ V, P (n + 1) = V :: P n ∧ x ∈ V := by
    intro n
    obtain ⟨p, hp, V, hV, hq⟩ := hPS (n + 1)
    have hl : Legal σ (V :: p) := hq ▸ S_legal σ (n + 1) _ (hPS (n + 1))
    have hxV : x ∈ V := (hS _ hl).2.2 V p rfl (hq ▸ hPx (n + 1))
    have hxp : x ∈ σ p := hl.2.2.2 hxV
    have hpe : p = P n := by
      by_contra hne
      exact Set.disjoint_left.1 (S_disjoint hS n p hp (P n) (hPS n) hne) hxp (hPx n)
    exact ⟨V, by rw [hq, hpe], hxV⟩
  choose V hV hxV using hstep
  have hhist : ∀ n, hist V n = P n := by
    intro n
    induction n with
    | zero =>
      have : P 0 = [] := hPS 0
      rw [this]; rfl
    | succ n ih => rw [hV n, ← ih]; rfl
  have hempty := hW V fun n => by rw [hhist n]; exact S_legal σ n _ (hPS n)
  have : x ∈ ⋂ n, V n := Set.mem_iInter.2 hxV
  rw [hempty] at this
  exact this
