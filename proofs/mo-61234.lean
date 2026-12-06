import OMAStatements.S_mo_61234
import Mathlib

-- Problem: Bell polytopes with nontrivial symmetries
-- Upstream: formal-conjectures statements/mo-61234.lean:0 (declaration OMA.S_mo_61234.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)

/-!
Witness: two parties, one input each, two outputs each. Outcome tuples are the four maps
`Fin 2 → Fin 2`; let `σ` be the 3-cycle `00 → 01 → 10 → 00` fixing `11`, i.e.
`σ (x, y) = (y, [x = y])`. The symmetry is `(T p) s r = p s (σ⁻¹ r)`, a linear equivalence.

* `T` sends the vertex of a strategy `v` to the vertex of the strategy whose output tuple is
  `σ` of that of `v`, and this is onto the strategies, so `T` maps the vertex set onto itself
  and hence `T '' bell = bell` (`LinearMap.image_convexHull`).
* A linear equivalence preserves convexity and extremality; applied to `T` and `T.symm`
  this gives the face condition in both directions.
* A relabeling acts coordinatewise: output `i` of the relabeled strategy is a bijective image
  of output `party i` of the original. If `T` agreed with a relabeling on every vertex, then
  `σ w = (i ↦ g i (w (p i)))` for all `w`, which fails on `w = 00, 10, 01` (case on `p 1`).
-/

namespace MO61234Proof
open OMA.S_mo_61234

def sf (w : Fin 2 → Fin 2) : Fin 2 → Fin 2 := ![w 1, if w 0 = w 1 then 1 else 0]
def sg (w : Fin 2 → Fin 2) : Fin 2 → Fin 2 := ![if w 1 = 1 then w 0 else 1 - w 0, w 0]

theorem sg_sfC (w : Fin 2 → Fin 2) : sg (sf w) = w := by
  have key : ∀ x y : Fin 2, (if (if x = y then (1:Fin 2) else 0) = 1 then y else 1 - y) = x := by
    decide
  funext i; fin_cases i
  · exact key (w 0) (w 1)
  · rfl

theorem sf_sgC (w : Fin 2 → Fin 2) : sf (sg w) = w := by
  have key : ∀ x y : Fin 2, (if (if y = 1 then x else 1 - x) = x then (1 : Fin 2) else 0) = y := by
    decide
  funext i; fin_cases i
  · rfl
  · exact key (w 0) (w 1)

def σ : Equiv.Perm (Fin 2 → Fin 2) := ⟨sf, sg, sg_sfC, sf_sgC⟩

abbrev mm : Fin 2 → ℕ := fun _ => 1
abbrev oo : Fin 2 → ℕ := fun _ => 2

noncomputable def TL : Behavior mm oo ≃ₗ[ℝ] Behavior mm oo where
  toFun p s r := p s (σ.symm r)
  invFun p s r := p s (σ r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by funext s r; simp
  right_inv p := by funext s r; simp

def τ (v : Strategy mm oo) : Strategy mm oo := fun i _ => σ (fun j => v j 0) i

theorem TL_vertex (v : Strategy mm oo) : TL (vertex v) = vertex (τ v) := by
  funext s r
  have hs : (fun i => v i (s i)) = fun j => v j 0 := by
    funext i; rw [Subsingleton.elim (s i) 0]
  have hτ : (fun i => τ v i (s i)) = σ (fun j => v j 0) := rfl
  have key : (σ.symm r = fun i => v i (s i)) ↔ (r = fun i => τ v i (s i)) := by
    rw [hs, hτ, Equiv.symm_apply_eq]
  show vertex v s (σ.symm r) = vertex (τ v) s r
  simp only [vertex]
  by_cases h : σ.symm r = fun i => v i (s i)
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun e => h (key.mpr e))]

theorem τ_surj (w : Strategy mm oo) : ∃ v, τ v = w := by
  refine ⟨fun j _ => σ.symm (fun i => w i 0) j, ?_⟩
  funext i x
  rw [Subsingleton.elim x 0]
  show σ (fun j => σ.symm (fun i => w i 0) j) i = w i 0
  have h : (fun j => σ.symm (fun i => w i 0) j) = σ.symm (fun i => w i 0) := rfl
  rw [h, Equiv.apply_symm_apply]

theorem TL_image_range : TL '' Set.range (vertex (m := mm) (o := oo)) = Set.range vertex := by
  ext b; constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨τ v, (TL_vertex v).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := τ_surj w
    exact ⟨vertex v, ⟨v, rfl⟩, TL_vertex v⟩

theorem TL_bell : TL '' bell mm oo = bell mm oo := by
  have h := LinearMap.image_convexHull (TL : Behavior mm oo →ₗ[ℝ] Behavior mm oo)
    (Set.range vertex)
  rw [LinearEquiv.coe_coe, TL_image_range] at h
  exact h

theorem isExtreme_image {E : Type*} [AddCommGroup E] [Module ℝ E] (e : E ≃ₗ[ℝ] E)
    {A F : Set E} (h : IsExtreme ℝ A F) : IsExtreme ℝ (e '' A) (e '' F) := by
  refine ⟨Set.image_mono h.subset, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
  refine ⟨x, ?_, rfl⟩
  obtain ⟨a, b, ha, hb, hab, hz'⟩ := hseg
  have hs : z ∈ openSegment ℝ x y :=
    ⟨a, b, ha, hb, hab, e.injective (by rw [e.map_add, e.map_smul, e.map_smul]; exact hz')⟩
  exact h.left_mem_of_mem_openSegment hx hy hz hs

theorem vertex_inj {v w : Strategy mm oo} (h : vertex v = vertex w) : v = w := by
  have h1 : vertex v (fun _ => 0) (fun i => v i 0) = vertex w (fun _ => 0) (fun i => v i 0) := by
    rw [h]
  have hv : vertex v (fun _ => 0) (fun i => v i 0) = 1 := by
    unfold vertex; exact if_pos rfl
  have hc : (fun i => v i 0) = (fun i => w i 0) := by
    by_contra hne
    have hw : vertex w (fun _ => 0) (fun i => v i 0) = 0 := by
      unfold vertex; exact if_neg hne
    rw [hv, hw] at h1
    exact one_ne_zero h1
  funext i x
  rw [Subsingleton.elim x 0]
  exact congrFun hc i


theorem ntB (p : Fin 2 → Fin 2) (g : Fin 2 → Fin 2 → Fin 2)
    (h : ∀ w : Fin 2 → Fin 2, sf w = fun i => g i (w (p i))) : False := by
  have e1 := congrFun (h ![0,0]) 1
  have e2 := congrFun (h ![1,0]) 1
  have e5 := congrFun (h ![0,1]) 1
  have hp : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hp (p 1) with h1 | h1
  · rw [h1] at e1 e5
    exact absurd (e1.trans e5.symm) (by decide)
  · rw [h1] at e1 e2
    exact absurd (e1.trans e2.symm) (by decide)

theorem main_K1 : ∃ (n : ℕ) (m o : Fin n → ℕ),
    0 < n ∧ (∀ i, 0 < m i ∧ 0 < o i) ∧
    ∃ T : Behavior m o ≃ Behavior m o,
      T '' bell m o = bell m o ∧
      (∀ F : Set (Behavior m o),
        (Convex ℝ F ∧ IsExtreme ℝ (bell m o) F) ↔
          (Convex ℝ (T '' F) ∧ IsExtreme ℝ (bell m o) (T '' F))) ∧
      ∀ L : Relabeling m o, ∃ v : Strategy m o, T (vertex v) ≠ vertex (L.act v) := by
  refine ⟨2, mm, oo, by norm_num, fun _ => ⟨Nat.one_pos, Nat.two_pos⟩, TL.toEquiv, ?_, ?_, ?_⟩
  · rw [LinearEquiv.coe_toEquiv]; exact TL_bell
  · intro F
    rw [LinearEquiv.coe_toEquiv]
    constructor
    · rintro ⟨hc, he⟩
      refine ⟨hc.linear_image (TL : Behavior mm oo →ₗ[ℝ] Behavior mm oo), ?_⟩
      have h2 := isExtreme_image TL he
      rwa [TL_bell] at h2
    · rintro ⟨hc, he⟩
      have hF : TL.symm '' (TL '' F) = F := TL.toEquiv.symm_image_image F
      have hb : TL.symm '' bell mm oo = bell mm oo := by
        calc TL.symm '' bell mm oo = TL.symm '' (TL '' bell mm oo) := by rw [TL_bell]
          _ = bell mm oo := TL.toEquiv.symm_image_image _
      have h1 := hc.linear_image (TL.symm : Behavior mm oo →ₗ[ℝ] Behavior mm oo)
      have h2 := isExtreme_image TL.symm he
      rw [hb, hF] at h2
      rw [LinearEquiv.coe_coe, hF] at h1
      exact ⟨h1, h2⟩
  · intro L
    by_contra hcon
    push Not at hcon
    have hτ : ∀ v, τ v = L.act v := fun v => vertex_inj ((TL_vertex v).symm.trans (hcon v))
    apply ntB (fun i => L.party i) (fun i => ⇑(L.output i 0).symm)
    intro w
    funext i
    exact congrFun (congrFun (hτ (fun j _ => w j)) i) 0

end MO61234Proof

theorem OMA.solution : type_of% @OMA.S_mo_61234.main := MO61234Proof.main_K1
