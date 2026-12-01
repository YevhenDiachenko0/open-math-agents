import OMAStatements.S_mo_112058
import Mathlib

namespace OMA.MO112058
open OMA.S_mo_112058

lemma odd_of_edgeless {W : Type*} [Finite W] (H : SimpleGraph W) (h : ∀ u v, ¬ H.Adj u v) :
    H.oddComponents.ncard = Nat.card W := by
  have hreach : ∀ u v, H.Reachable u v → u = v := by
    intro u v ⟨w⟩
    cases w with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (h _ _)
  have hsupp : ∀ v, (H.connectedComponentMk v).supp = {v} := by
    intro v; ext w
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff,
      SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hr; exact hreach _ _ hr
    · rintro rfl; rfl
  have hall : H.oddComponents = Set.univ := by
    ext c
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      show Odd (H.connectedComponentMk v).supp.ncard
      rw [hsupp v, Set.ncard_singleton]; exact odd_one
  rw [hall, Set.ncard_univ]
  refine (Nat.card_congr (Equiv.ofBijective H.connectedComponentMk ⟨?_, ?_⟩)).symm
  · intro u v huv
    exact hreach _ _ (SimpleGraph.ConnectedComponent.eq.mp huv)
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨v, rfl⟩

lemma gam_sub {V : Type*} (G : SimpleGraph V) (A B : Set V) (hb : G.IsBipartiteWith A B)
    (X : Set V) (hX : X ⊆ A) : Gam G X ⊆ B := by
  rintro v ⟨x, hx, hadj⟩
  rcases hb.mem_of_adj hadj with h | h
  · exact h.2
  · exact absurd (hX hx) (fun hxA => (Set.disjoint_left.mp hb.disjoint hxA h.1))

lemma part1 {V : Type*} [Finite V] (G : SimpleGraph V) (A B : Set V)
    (hb : G.IsBipartiteWith A B) (hc : A ∪ B = Set.univ) (X : Set V) (hX : X ⊆ A) :
    (B.ncard : ℤ) - (A.ncard : ℤ) + 2 * ((X.ncard : ℤ) - ((Gam G X).ncard : ℤ)) ∈ defVals' G := by
  refine ⟨Gam G X ∪ (A \ X), ?_⟩
  have hgB := gam_sub G A B hb X hX
  have hodd : ((G.induce (Gam G X ∪ (A \ X))ᶜ).oddComponents).ncard
      = (Gam G X ∪ (A \ X))ᶜ.ncard := by
    rw [odd_of_edgeless, Nat.card_coe_set_eq]
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    have hadj' : G.Adj u v := hadj
    have key : ∀ a b, G.Adj a b → a ∈ A → a ∉ Gam G X ∪ (A \ X) → b ∉ Gam G X ∪ (A \ X) → False := by
      intro a b hab haA ha hb'
      have haX : a ∈ X := by
        by_contra hn
        exact ha (Or.inr ⟨haA, hn⟩)
      exact hb' (Or.inl ⟨a, haX, hab⟩)
    rcases hb.mem_of_adj hadj' with h | h
    · exact key u v hadj' h.1 hu hv
    · exact key v u hadj'.symm h.2 hv hu
  rw [hodd]
  have h1 : (Gam G X ∪ (A \ X)).ncard = (Gam G X).ncard + (A \ X).ncard := by
    refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
    exact Set.disjoint_left.mpr (fun v hv hv' => Set.disjoint_left.mp hb.disjoint hv'.1 (hgB hv))
  have h2 : (A \ X).ncard + X.ncard = A.ncard := Set.ncard_sdiff_add_ncard_of_subset hX
  have h3 : (Gam G X ∪ (A \ X)).ncard + (Gam G X ∪ (A \ X))ᶜ.ncard = Nat.card V :=
    Set.ncard_add_ncard_compl _
  have h4 : A.ncard + B.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq hb.disjoint (Set.toFinite _) (Set.toFinite _), hc, Set.ncard_univ]
  omega

lemma hall {V : Type*} [Finite V] (G : SimpleGraph V) (A B : Set V)
    (hb : G.IsBipartiteWith A B) (d : ℤ) (hd : ∀ z ∈ defVals G A, z ≤ d) :
    ∃ p : V → V, Function.Involutive p ∧ (∀ v, p v ≠ v → G.Adj v (p v)) ∧
      (A.ncard : ℤ) - d ≤ (({a | a ∈ A ∧ p a ≠ a} : Set V).ncard : ℤ) := by
  classical
  have hd0 : 0 ≤ d := hd 0 ⟨∅, Set.empty_subset _, by simp [Gam]⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  cases nonempty_fintype V
  let t : ↥A → Finset (V ⊕ Fin k) :=
    fun a => Finset.univ.filter (fun z => ∀ v, z = Sum.inl v → G.Adj a v)
  have hall : ∀ s : Finset ↥A, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨a0, ha0⟩ := hne
    have hX : (Subtype.val '' (s : Set ↥A)) ⊆ A := by
      rintro _ ⟨a, _, rfl⟩; exact a.2
    have h1 := hd _ ⟨_, hX, rfl⟩
    have h2 : (Subtype.val '' (s : Set ↥A)).ncard = s.card := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    have h3 : ((Gam G (Subtype.val '' (s : Set ↥A))).toFinset.disjSum
        (Finset.univ : Finset (Fin k))) ⊆ s.biUnion t := by
      intro z hz
      rw [Finset.mem_disjSum] at hz
      rw [Finset.mem_biUnion]
      rcases hz with ⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩
      · rw [Set.mem_toFinset] at hv
        obtain ⟨x, ⟨a, ha, rfl⟩, hadj⟩ := hv
        refine ⟨a, ha, ?_⟩
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
        intro w hw
        cases hw
        exact hadj
      · refine ⟨a0, ha0, ?_⟩
        simp [t]
    have h4 := Finset.card_le_card h3
    rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin,
      ← Set.ncard_eq_toFinset_card'] at h4
    rw [h2] at h1
    omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hft' : ∀ (a : ↥A) (v : V), f a = Sum.inl v → G.Adj a v := by
    intro a v h
    have := hft a
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this v h
  have hnA : ∀ (a : ↥A) (v : V), f a = Sum.inl v → v ∉ A := by
    intro a v h hv
    rcases hb.mem_of_adj (hft' a v h) with h' | h'
    · exact Set.disjoint_left.mp hb.disjoint hv h'.2
    · exact Set.disjoint_left.mp hb.disjoint a.2 h'.1
  let p : V → V := fun v =>
    if h : v ∈ A then Sum.elim id (fun _ => v) (f ⟨v, h⟩)
    else if h' : ∃ a : ↥A, f a = Sum.inl v then (h'.choose : V) else v
  have F1 : ∀ (a : ↥A) (b : V), f a = Sum.inl b → p a = b := by
    intro a b h
    simp only [p, dif_pos a.2, Subtype.coe_eta, h, Sum.elim_inl, id]
  have F2 : ∀ (a : ↥A) (i : Fin k), f a = Sum.inr i → p a = a := by
    intro a i h
    simp only [p, dif_pos a.2, Subtype.coe_eta, h, Sum.elim_inr]
  have F3 : ∀ (a : ↥A) (v : V), f a = Sum.inl v → p v = a := by
    intro a v h
    have hv := hnA a v h
    have hex : ∃ a : ↥A, f a = Sum.inl v := ⟨a, h⟩
    simp only [p, dif_neg hv, dif_pos hex]
    exact congrArg Subtype.val (hf (hex.choose_spec.trans h.symm))
  have F4 : ∀ v : V, v ∉ A → (¬ ∃ a : ↥A, f a = Sum.inl v) → p v = v := by
    intro v hv hex
    simp only [p, dif_neg hv, dif_neg hex]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro v
    by_cases h : v ∈ A
    · rcases hfa : f ⟨v, h⟩ with b | i
      · have e1 : p v = b := F1 ⟨v, h⟩ b hfa
        rw [e1]; exact F3 ⟨v, h⟩ b hfa
      · have e1 : p v = v := F2 ⟨v, h⟩ i hfa
        rw [e1, e1]
    · by_cases h' : ∃ a : ↥A, f a = Sum.inl v
      · obtain ⟨a, ha⟩ := h'
        rw [F3 a v ha]; exact F1 a v ha
      · rw [F4 v h h', F4 v h h']
  · intro v hv
    by_cases h : v ∈ A
    · rcases hfa : f ⟨v, h⟩ with b | i
      · have e1 : p v = b := F1 ⟨v, h⟩ b hfa
        rw [e1]; exact hft' ⟨v, h⟩ b hfa
      · exact absurd (F2 ⟨v, h⟩ i hfa) hv
    · by_cases h' : ∃ a : ↥A, f a = Sum.inl v
      · obtain ⟨a, ha⟩ := h'
        rw [F3 a v ha]; exact (hft' a v ha).symm
      · exact absurd (F4 v h h') hv
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ↥A)) (fun a : ↥A => (f a).isLeft = true)
    have hr : (Finset.univ.filter (fun a : ↥A => ¬ (f a).isLeft = true)).card ≤ k := by
      have hsub : (Finset.univ.filter (fun a : ↥A => ¬ (f a).isLeft = true)).image f
          ⊆ (Finset.univ : Finset (Fin k)).image Sum.inr := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_filter] at ha
        rcases hfa : f a with b | i
        · rw [hfa] at ha; simp at ha
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hf] at this
      exact this.trans (Finset.card_image_le.trans (by simp))
    have hl : (Finset.univ.filter (fun a : ↥A => (f a).isLeft = true)).card
        ≤ ({a | a ∈ A ∧ p a ≠ a} : Set V).ncard := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro v hv
      simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
        Set.mem_ofPred_eq] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      refine ⟨a.2, ?_⟩
      rcases hfa : f a with b | i
      · rw [F1 a b hfa]
        intro hba
        exact hnA a b hfa (hba ▸ a.2)
      · rw [hfa] at ha; simp at ha
    have hA : Fintype.card ↥A = A.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [Finset.card_univ, hA] at hsplit
    omega

lemma even_of_invol {V : Type*} [DecidableEq V] (C : Finset V) (p : V → V)
    (hp : Function.Involutive p) (h : ∀ v ∈ C, p v ∈ C ∧ p v ≠ v) : Even C.card := by
  have hs : ∑ _x ∈ C, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => p a) (fun _ _ => by decide) (fun a ha _ => (h a ha).2)
      (fun a ha => (h a ha).1) (fun a _ => hp a)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  exact (ZMod.natCast_eq_zero_iff_even).mp hs

lemma count {V : Type*} [Finite V] (G : SimpleGraph V) (p : V → V) (hp : Function.Involutive p)
    (hadj : ∀ v, p v ≠ v → G.Adj v (p v)) (S : Set V) :
    ((G.induce Sᶜ).oddComponents).ncard ≤ (S ∪ {v | p v = v}).ncard := by
  classical
  cases nonempty_fintype V
  have wit : ∀ c : (G.induce Sᶜ).ConnectedComponent, Odd c.supp.ncard →
      ∃ v : ↥Sᶜ, v ∈ c.supp ∧ (p v = v ∨ p v ∈ S) := by
    intro c hc
    by_contra hcon
    push Not at hcon
    apply (Nat.not_even_iff_odd.mpr hc)
    have himg : (Subtype.val '' c.supp).ncard = c.supp.ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    rw [← himg, Set.ncard_eq_toFinset_card']
    apply even_of_invol _ p hp
    intro v hv
    rw [Set.mem_toFinset] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨h1, h2⟩ := hcon w hw
    refine ⟨?_, h1⟩
    rw [Set.mem_toFinset]
    refine ⟨⟨p w, h2⟩, ?_, rfl⟩
    have hadj' : (G.induce Sᶜ).Adj w ⟨p w, h2⟩ := hadj w h1
    exact (c.mem_supp_congr_adj hadj').mp hw
  choose w hw using wit
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let Φ : ↥(G.induce Sᶜ).oddComponents → ↥(S ∪ {v | p v = v}) := fun c =>
    if h : p (w c.1 c.2) = (w c.1 c.2 : V) then ⟨(w c.1 c.2 : V), Or.inr h⟩
    else ⟨p (w c.1 c.2), Or.inl ((hw c.1 c.2).2.resolve_left h)⟩
  refine Nat.card_le_card_of_injective Φ ?_
  rintro ⟨c, hc⟩ ⟨c', hc'⟩ heq
  have heq' : ((Φ ⟨c, hc⟩ : V)) = Φ ⟨c', hc'⟩ := congrArg Subtype.val heq
  apply Subtype.ext
  show c = c'
  have hsame : w c hc = w c' hc' → c = c' := fun hww =>
    SimpleGraph.ConnectedComponent.eq_of_common_vertex (hw c hc).1 (hww ▸ (hw c' hc').1)
  by_cases h1 : p (w c hc) = (w c hc : V) <;> by_cases h2 : p (w c' hc') = (w c' hc' : V)
  · simp only [Φ, dif_pos h1, dif_pos h2] at heq'
    exact hsame (Subtype.ext heq')
  · simp only [Φ, dif_pos h1, dif_neg h2] at heq'
    have hS : p (w c' hc') ∈ S := (hw c' hc').2.resolve_left h2
    rw [← heq'] at hS
    exact absurd hS (w c hc).2
  · simp only [Φ, dif_neg h1, dif_pos h2] at heq'
    have hS : p (w c hc) ∈ S := (hw c hc).2.resolve_left h1
    rw [heq'] at hS
    exact absurd hS (w c' hc').2
  · simp only [Φ, dif_neg h1, dif_neg h2] at heq'
    exact hsame (Subtype.ext (hp.injective heq'))

lemma fixcount {V : Type*} [Finite V] (G : SimpleGraph V) (A B : Set V)
    (hb : G.IsBipartiteWith A B) (p : V → V) (hp : Function.Involutive p)
    (hadj : ∀ v, p v ≠ v → G.Adj v (p v)) :
    ({v | p v = v} : Set V).ncard + 2 * ({a | a ∈ A ∧ p a ≠ a} : Set V).ncard ≤ Nat.card V := by
  have h1 : (p '' {a | a ∈ A ∧ p a ≠ a}).ncard = ({a | a ∈ A ∧ p a ≠ a} : Set V).ncard :=
    Set.ncard_image_of_injective _ hp.injective
  have hsubB : p '' {a | a ∈ A ∧ p a ≠ a} ⊆ B := by
    rintro _ ⟨a, ⟨haA, hne⟩, rfl⟩
    rcases hb.mem_of_adj (hadj a hne) with h | h
    · exact h.2
    · exact absurd haA (fun h' => Set.disjoint_left.mp hb.disjoint h' h.1)
  have hd1 : Disjoint ({a | a ∈ A ∧ p a ≠ a} : Set V) (p '' {a | a ∈ A ∧ p a ≠ a}) :=
    Set.disjoint_left.mpr (fun v hv hv' => Set.disjoint_left.mp hb.disjoint hv.1 (hsubB hv'))
  have hd2 : Disjoint ({v | p v = v} : Set V)
      ({a | a ∈ A ∧ p a ≠ a} ∪ p '' {a | a ∈ A ∧ p a ≠ a}) := by
    refine Set.disjoint_left.mpr (fun v hv hv' => ?_)
    rcases hv' with hv' | ⟨a, ⟨_, hne⟩, rfl⟩
    · exact hv'.2 hv
    · have hv2 : p (p a) = p a := hv
      rw [hp a] at hv2
      exact hne hv2.symm
  have h2 := Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)
  have h3 := Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)
  have h4 := Set.ncard_le_ncard (Set.subset_univ
    (({v | p v = v} : Set V) ∪ ({a | a ∈ A ∧ p a ≠ a} ∪ p '' {a | a ∈ A ∧ p a ≠ a})))
    (Set.toFinite _)
  rw [Set.ncard_univ] at h4
  omega

end OMA.MO112058

theorem OMA.solution : type_of% @OMA.S_mo_112058.main := by
  intro V _ G A B hb hc d d' hd hd'
  obtain ⟨X, hXA, hXd⟩ := hd.1
  have hlow : (B.ncard : ℤ) - (A.ncard : ℤ) + 2 * d ≤ d' := by
    rw [hXd]
    exact hd'.2 (OMA.MO112058.part1 G A B hb hc X hXA)
  obtain ⟨p, hp, hadj, hpc⟩ := OMA.MO112058.hall G A B hb d hd.2
  obtain ⟨S, hS⟩ := hd'.1
  have h1 := OMA.MO112058.count G p hp hadj S
  have h2 := Set.ncard_union_le S {v | p v = v}
  have h3 := OMA.MO112058.fixcount G A B hb p hp hadj
  have h4 : A.ncard + B.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq hb.disjoint (Set.toFinite _) (Set.toFinite _), hc, Set.ncard_univ]
  omega
