import OMAStatements.S_mo_343856
import Mathlib

open scoped Manifold ContDiff
open TopologicalSpace

namespace OMA.MO343856

open Metric Set

/-- Topological core: a local homeomorphism of metric spaces which is injective on a full
preimage `f ⁻¹' Z` is injective on an open neighbourhood of it. -/
theorem core {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y)
    (hf : IsLocalHomeomorph f) (Z : Set Y) (hinj : InjOn f (f ⁻¹' Z)) :
    ∃ U : Set X, IsOpen U ∧ f ⁻¹' Z ⊆ U ∧ InjOn f U := by
  have h1 : ∀ a : X, ∃ ρ : ℝ, 0 < ρ ∧ InjOn f (ball a ρ) := by
    intro a
    obtain ⟨e, hae, rfl⟩ := hf a
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp e.open_source a hae
    exact ⟨ρ, hρ, e.injOn.mono hsub⟩
  have h2 : ∀ a : X, a ∈ f ⁻¹' Z → ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ / 2 ∧
      ∀ a' : X, a' ∈ f ⁻¹' Z → dist (f a') (f a) < 2 * δ → dist a' a < ρ / 2 := by
    intro a _ ρ hρ
    have hopen : IsOpen (f '' ball a (ρ / 2)) := hf.isOpenMap _ isOpen_ball
    have hmem : f a ∈ f '' ball a (ρ / 2) := mem_image_of_mem f (mem_ball_self (by linarith))
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.mp hopen (f a) hmem
    refine ⟨min (η / 2) (ρ / 2), by positivity, min_le_right _ _, ?_⟩
    intro a' ha' hd
    have hd' : dist (f a') (f a) < η := by
      have := min_le_left (η / 2) (ρ / 2)
      linarith
    obtain ⟨v, hv, hfv⟩ := hsub (mem_ball.mpr hd')
    have hvA : v ∈ f ⁻¹' Z := by
      change f v ∈ Z
      rw [hfv]
      exact ha'
    have : v = a' := hinj hvA ha' hfv
    rw [← this]
    exact mem_ball.mp hv
  have h3 : ∀ a : X, ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
      ∀ x : X, dist x a < ε → dist (f x) (f a) < δ := by
    intro a δ hδ
    obtain ⟨ε, hε, h⟩ := Metric.continuous_iff.mp hf.continuous a δ hδ
    exact ⟨min ε δ, by positivity, min_le_right _ _,
      fun x hx => h x (lt_of_lt_of_le hx (min_le_left _ _))⟩
  have h4 : ∀ a : X, a ∈ f ⁻¹' Z → ∃ ρ δ ε : ℝ, 0 < ρ ∧ InjOn f (ball a ρ) ∧ 0 < δ ∧ δ ≤ ρ / 2 ∧
      (∀ a' : X, a' ∈ f ⁻¹' Z → dist (f a') (f a) < 2 * δ → dist a' a < ρ / 2) ∧
      0 < ε ∧ ε ≤ δ ∧ ∀ x : X, dist x a < ε → dist (f x) (f a) < δ := by
    intro a ha
    obtain ⟨ρ, hρ, hρi⟩ := h1 a
    obtain ⟨δ, hδ, hδρ, hδc⟩ := h2 a ha ρ hρ
    obtain ⟨ε, hε, hεδ, hεc⟩ := h3 a δ hδ
    exact ⟨ρ, δ, ε, hρ, hρi, hδ, hδρ, hδc, hε, hεδ, hεc⟩
  choose! ρ δ ε hρ hρi hδ hδρ hδc hε hεδ hεc using h4
  have key : ∀ a ∈ f ⁻¹' Z, ∀ a' ∈ f ⁻¹' Z, δ a' ≤ δ a → ∀ x x' : X,
      dist x a < ε a → dist x' a' < ε a' → f x = f x' → x = x' := by
    intro a ha a' ha' hle x x' hx hx' hfx
    have e1 : dist (f x) (f a) < δ a := hεc a ha x hx
    have e2 : dist (f x') (f a') < δ a' := hεc a' ha' x' hx'
    have e3 : dist (f a') (f a) < 2 * δ a := by
      have := dist_triangle_left (f a') (f a) (f x)
      rw [hfx] at this e1
      linarith
    have e4 : dist a' a < ρ a / 2 := hδc a ha a' ha' e3
    have e5 : dist x' a < ρ a := by
      have := dist_triangle x' a' a
      have := hεδ a' ha'
      have := hδρ a ha
      linarith
    have e6 : dist x a < ρ a := by
      have := hεδ a ha
      have := hδρ a ha
      have := hδ a ha
      linarith
    exact hρi a ha (mem_ball.mpr e6) (mem_ball.mpr e5) hfx
  refine ⟨⋃ a ∈ f ⁻¹' Z, ball a (ε a), isOpen_biUnion fun a _ => isOpen_ball, ?_, ?_⟩
  · intro a ha
    exact mem_biUnion ha (mem_ball_self (hε a ha))
  · intro x hx x' hx' hfx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    obtain ⟨a', ha', hxa'⟩ := mem_iUnion₂.mp hx'
    rcases le_total (δ a') (δ a) with hle | hle
    · exact key a ha a' ha' hle x x' (mem_ball.mp hxa) (mem_ball.mp hxa') hfx
    · exact (key a' ha' a ha hle x' x (mem_ball.mp hxa') (mem_ball.mp hxa) hfx.symm).symm

/-- An injective-on-`U` local diffeomorphism restricts to a diffeomorphism `U → f '' U`. -/
theorem diffeo_of_injOn {m n : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (f : M → N) (hf : IsLocalDiffeomorph (𝓡 m) (𝓡 n) ∞ f) (U : Opens M)
    (hinj : InjOn f (U : Set M)) :
    ∃ V : Opens N, ∃ Φ : Diffeomorph (𝓡 m) (𝓡 n) U V ∞, ∀ x : U, ((Φ x : V) : N) = f x := by
  classical
  let V : Opens N := ⟨f '' (U : Set M), hf.isOpenMap _ U.2⟩
  let g : U → V := fun x => ⟨f x.1, mem_image_of_mem f x.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x x' h
      have h' : f x.1 = f x'.1 := congrArg Subtype.val h
      exact Subtype.ext (hinj x.2 x'.2 h')
    · rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let e : U ≃ V := Equiv.ofBijective g hg
  have hsmooth : ContMDiff (𝓡 m) (𝓡 n) ∞ g := by
    intro x
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    have : (Subtype.val ∘ g) = fun x : U => f x := rfl
    rw [this]
    exact contMDiffAt_subtype_iff.mpr (hf.contMDiff x.1)
  have hinv : ContMDiff (𝓡 n) (𝓡 m) ∞ e.symm := by
    intro y
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    let h : N → M := fun y' => if hy : y' ∈ V then (e.symm ⟨y', hy⟩).1 else (e.symm y).1
    have hh : (Subtype.val ∘ e.symm) = fun y' : V => h y' := by
      funext y'
      simp [h]
    rw [hh]
    refine contMDiffAt_subtype_iff.mpr ?_
    obtain ⟨Φ, hxs, hEq⟩ := hf (e.symm y).1
    have hfy : f (e.symm y).1 = y.1 := by
      have : g (e.symm y) = y := e.apply_symm_apply y
      exact congrArg Subtype.val this
    have hΦy : Φ (e.symm y).1 = y.1 := by rw [← hEq hxs, hfy]
    let W : Set N := Φ.target ∩ Φ.toOpenPartialHomeomorph.symm ⁻¹' (U : Set M)
    have hWopen : IsOpen W := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm U.2
    have hyT : y.1 ∈ Φ.target := by
      rw [← hΦy]
      exact Φ.map_source hxs
    have hyW : y.1 ∈ W := by
      refine ⟨hyT, ?_⟩
      change Φ.toOpenPartialHomeomorph.symm y.1 ∈ (U : Set M)
      rw [← hΦy]
      have : Φ.toOpenPartialHomeomorph.symm (Φ (e.symm y).1) = (e.symm y).1 :=
        Φ.toOpenPartialHomeomorph.left_inv hxs
      rw [this]
      exact (e.symm y).2
    have hcong : h =ᶠ[nhds y.1] Φ.symm := by
      filter_upwards [hWopen.mem_nhds hyW] with y' hy'
      obtain ⟨hy'T, hy'U⟩ := hy'
      have hsrc : Φ.toOpenPartialHomeomorph.symm y' ∈ Φ.source :=
        Φ.toOpenPartialHomeomorph.map_target hy'T
      have hfx' : f (Φ.toOpenPartialHomeomorph.symm y') = y' := by
        rw [hEq hsrc]
        exact Φ.toOpenPartialHomeomorph.right_inv hy'T
      have hy'V : y' ∈ V := ⟨_, hy'U, hfx'⟩
      have hgx : g ⟨Φ.toOpenPartialHomeomorph.symm y', hy'U⟩ = ⟨y', hy'V⟩ := Subtype.ext hfx'
      have hes : e.symm ⟨y', hy'V⟩ = ⟨Φ.toOpenPartialHomeomorph.symm y', hy'U⟩ := by
        rw [Equiv.symm_apply_eq]
        exact hgx.symm
      simp only [h, dif_pos hy'V, hes]
      rfl
    have hΦs : ContMDiffAt (𝓡 n) (𝓡 m) ∞ Φ.symm y.1 :=
      (Φ.contMDiffOn_invFun y.1 hyT).contMDiffAt (Φ.open_target.mem_nhds hyT)
    exact hΦs.congr_of_eventuallyEq hcong
  exact ⟨V, ⟨e, hsmooth, hinv⟩, fun x => rfl⟩

end OMA.MO343856

open OMA.MO343856 in
theorem OMA.solution : type_of% @OMA.S_mo_343856.main := by
  intro m n M _ _ _ _ _ N _ _ _ _ _ f Z hf _ hbij
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) M
  haveI : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  haveI : MetrizableSpace M := Manifold.metrizableSpace (𝓡 m) M
  haveI : MetrizableSpace N := Manifold.metrizableSpace (𝓡 n) N
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  letI : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
  obtain ⟨U, hU, hZU, hUinj⟩ := core f hf.isLocalHomeomorph Z hbij.injOn
  obtain ⟨V, Φ, hΦ⟩ := diffeo_of_injOn f hf ⟨U, hU⟩ hUinj
  exact ⟨⟨U, hU⟩, hZU, V, Φ, hΦ⟩
