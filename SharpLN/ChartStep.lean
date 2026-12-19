module

public import SharpLN.ChartIteration
public import SharpLN.RealLogExtension

/-!
# Combining the charts over a single prefix

Separate choices of centers give full complex covers or
real covers at the same cost.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Charts

noncomputable section

open Annular Annular.Refinement Walls

variable {n k t : ℕ} {δ : ℝ} {C : Cell n} {r : Bool} {V : ℕ → ℕ}
  (U : Member C δ k r) (hp : 0 < δ) (hl : δ < 1) (hg : 1 / (1 - δ) ≤ (k : ℝ))

include hp hl hg in
theorem ordinary_step (F : DiscExtension.Fiber)
    (ht : ((C.snoc F.target).extend δ).budget t) (ht' : t ≤ k) : Next V U F.target := by
  classical
  obtain ⟨K, hi⟩ := F.budget U.chart U.positive U.enlarged U.inverse hp hl hg ht ht'
  obtain ⟨W, hW⟩ := F.chart U.chart K
  have hd : Fintype.card (F.Vars (Fin C.dim)) = (C.snoc F.target).dim := by
    simp only [DiscExtension.Fiber.Vars, Fintype.card_sum, Fintype.card_fin]
    cases F <;> simp [Cell.dim, Fiber.dim, DiscExtension.Fiber.dim, DiscExtension.Fiber.target, add_comm]
  have hs : FrameChart.format (DiscExtension.Fiber.elementary k) k ≤ growth V k := by
    unfold growth; omega
  have hb : DiscExtension.Fiber.elementary k ≤ growth V k := by
    have := (FrameChart.format_bounds (DiscExtension.Fiber.elementary k) k).1
    omega
  have hw (z) (hz : z ∈ (product (F.axes U.axes)).P (Real.exp (DiscExtension.Fiber.margin U.h k))) :
      Function.Injective (fderiv ℂ W.map z) := by
    rw [hW]
    have h := F.inside K.upper hz
    exact F.regular U.chart h (U.regular _ h)
  have hr (H : r) (z) (hz : z ∈ (product (F.axes U.axes)).P (Real.exp (DiscExtension.Fiber.margin U.h k)))
      (h : realInput (F.axes U.axes) z) : (C.snoc F.target).realPart (W.map z) := by
    rw [hW]
    simp only [DiscExtension.Fiber.map, Cell.realPart, Fin.init_snoc, Fin.snoc_last]
    refine ⟨U.real H _ (F.inside K.upper hz) (fun i => h (.inr i)), ?_⟩
    cases F with
    | point => exact ⟨rfl, trivial⟩
    | disc a ha =>
      refine ⟨?_, trivial⟩
      change ((‖a‖ : ℂ) * z (.inl (0 : Fin 1))).im = 0
      simp [(h (.inl (0 : Fin 1))).1]
  obtain ⟨M, hM⟩ := member W hd hs K.margin (K.upper.le.trans U.small) K.buffer
    (hi.trans (Nat.cast_le.mpr hb)) hw hr
  refine ⟨{M}, by simp [branches], ?_⟩
  rintro _ ⟨x, hx, hxr, rfl⟩ y hy hyr
  obtain ⟨z, hz, he, hreal⟩ := F.lift U.chart hx hy
  rw [← he, ← hW]
  exact ⟨M, Finset.mem_singleton_self _, hM z hz (fun H => hreal (hxr H) (hyr H).1)⟩

include U in
theorem Member.nonempty : (C.extend δ).domain.Nonempty := by
  have hz : (1 : Fin C.dim → ℂ) ∈ (product U.axes).K 1 :=
    ⟨fun _ => norm_one.le, fun i hi => ⟨one_ne_zero, by simpa using (product U.axes).le_one i hi⟩⟩
  exact ⟨U.chart.map 1, U.chart.into ((product U.axes).K_subset_P U.chart.chain.enlarged hz)⟩

include hp hl hg in
theorem logarithmic_step (hV : Counts V) (R : Radii n)
    (ho : (C.snoc R.fiber).orderedOnExtension δ)
    (ht : ((C.snoc R.fiber).extend δ).budget t) (ht' : t ≤ k) : Next V U R.fiber := by
  classical
  let L := U.inputs hV hp hl hg
  let Z (i : Fin C.dim) := {z ∈ count (U.axes i) | r → realAt (U.axes i) z}
  obtain ⟨S, X, hS, hcent, ha, hW, hlift, hpos, he⟩ := extension U.chart L R ho ht ht' Z (fun _ _ h => h.1)
  have hc (H : r) (T : S) := hcent (fun _ _ h => h.2 H) T
  have hs : nextSize (pullSize k) k (V k) k ≤ growth V k := by unfold growth; omega
  let I := Σ T : S, Labels (rank T.val)
  have hm (a : I) :
      ∃ W : Member (C.snoc R.fiber) δ (growth V k) r,
        ∀ x ∈ (product (newAxes a.1.val (X a.1 a.2))).K 1, (r → realInput (newAxes a.1.val (X a.1 a.2)) x) →
          Step.map (refined U.chart L a.1.val) (X a.1 a.2) x ∈ W.image := by
    obtain ⟨T, i⟩ := a
    obtain ⟨W, hw⟩ := hW T i
    have hf : R.fiber.dim = 1 := by by_cases h : R.annulus <;> simp [Radii.fiber, Fiber.dim, h]
    have hd : Fintype.card (New T.val) = (C.snoc R.fiber).dim := by
      have hd := dimension (axes T.val)
      simp only [Fintype.card_fin] at hd
      simp only [New, Step.Next, Mixed.Vars, Index, rank, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_option, Cell.dim, hf]
      omega
    obtain ⟨h₁, h₂, h₃, h₄⟩ := newBounds U.chart L T.val
    obtain ⟨A, hA⟩ := member (r := r) W hd hs h₁ h₂ h₃ (h₄.trans (Nat.cast_le.mpr hs))
      (by rw [hw]; exact fun _ h => piece_injective U.chart L T.val R U.regular (ha T i) h)
      (by rw [hw]; exact fun H _ h => piece_real U.chart L T.val R (hc H T) (U.real H) (ha T i) h)
    rw [hw] at hA
    exact ⟨A, hA⟩
  choose M hM using hm
  refine ⟨Finset.univ.image M, Finset.card_image_le.trans (hS.trans (by unfold branches; omega)), ?_⟩
  rintro _ ⟨x, hx, hxr, rfl⟩ y hy hyr
  have hx' : x ∈ Set.univ.pi Z := fun i _ => ⟨(count_iff _ _).mp hx i, fun H => hxr H i⟩
  by_cases H : r
  · obtain ⟨T, v, hv, heq⟩ := hlift x hx'
    have hv' : realInput (axes T.val) v := fun i => (T.val i).real_lift (hc H T i)
      (refineBudget U.chart L).1.positive (show realAt (U.axes i) (apply T.val _ v i) by rw [heq]; exact hxr H i)
    obtain ⟨i, w, hh, hw, hw'⟩ := piece_lift U.chart L T.val R (X T) (hpos T) hv hv' (heq.symm ▸ hy) (hyr H)
    rw [heq] at hw'
    let a : I := ⟨T, i⟩
    rw [← hw']
    exact ⟨M a, Finset.mem_image_of_mem M (Finset.mem_univ a), hM a w hh (fun _ => hw)⟩
  · obtain ⟨T, i, w, hh, hw⟩ := he x hx' y hy
    let a : I := ⟨T, i⟩
    rw [← hw]
    exact ⟨M a, Finset.mem_image_of_mem M (Finset.mem_univ a), hM a w hh (fun h => (H h).elim)⟩

include hp hl hg in
theorem next (hV : Counts V) (F : Fiber n)
    (ho : (C.snoc F).orderedOnExtension δ)
    (ht : ((C.snoc F).extend δ).budget t) (ht' : t ≤ k) : Next V U F := by
  cases F with
  | point => exact ordinary_step U hp hl hg .point ht ht'
  | disc a =>
    obtain ⟨z, hz⟩ := U.nonempty
    exact ordinary_step U hp hl hg (.disc a (ho.2 z hz)) ht ht'
  | punctured a =>
    exact logarithmic_step U hp hl hg hV ⟨false, a, a⟩ ho ht ht'
  | annulus a b =>
    exact logarithmic_step U hp hl hg hV ⟨true, b, a⟩ ho ht ht'

end

end SharpLN.LN.Charts
