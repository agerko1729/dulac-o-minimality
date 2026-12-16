module

public import DulacOmin.EndpointsSemi
public import DulacOmin.EndpointsNoLoop

@[expose] public section

/-! # First hits of definable sections at elementary analytic singularities -/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin.Transport

variable {T : Set Atom} {X : Plane → Plane} {U A B : Set Plane}

/-- The first positive-time hit of `B` along a physical solution in `U`.
The initial point may itself lie in `B`. -/
def firstHit (X : Plane → Plane) (U B : Set Plane) : Set (Plane × Plane) :=
  {w | w.2 ∈ B ∧ ∃ (t : ℝ) (γ : ℝ → Plane), 0 < t ∧ γ 0 = w.1 ∧ γ t = w.2 ∧
    (∀ s ∈ Icc 0 t, HasDerivAt γ (X (γ s)) s ∧ γ s ∈ U) ∧
    ∀ s ∈ Ioo 0 t, γ s ∉ B}

private theorem segment {t : ℝ} {γ : ℝ → Plane}
    (h : ∀ s ∈ Icc 0 t, HasDerivAt γ (X (γ s)) s ∧ γ s ∈ U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) : Runs X U (γ a) (γ b) := by
  refine ⟨b-a, fun s => γ (s+a), sub_pos.mpr hab, by simp, by simp, fun s hs => ?_⟩
  obtain ⟨hd, hm⟩ := h (s+a) ⟨add_nonneg hs.1 ha, by linarith [hs.2]⟩
  exact ⟨hd.comp_add_const s a, hm⟩

theorem firstHit_iff (ha : AnalyticOnNhd ℝ X U) (hN : ∀ q ∈ B, ¬Runs X U q q) (w : Plane × Plane) :
    w ∈ firstHit X U B ↔ w.2 ∈ B ∧ Runs X U w.1 w.2 ∧
      ¬∃ r ∈ B, Runs X U w.1 r ∧ Runs X U r w.2 := by
  constructor
  · rintro ⟨hq,t,γ,ht,h₀,h₁,h,hb⟩
    refine ⟨hq, ⟨t,γ,ht,h₀,h₁,h⟩, ?_⟩
    rintro ⟨r, hr, ⟨u,δ,hu,hu₀,hu₁,hδ⟩, hlast⟩
    let V := fun p : ℝ × Plane => X p.2
    have hs (p) (hp : p ∈ U) : AnalyticAt ℝ V (0,p) := (ha p hp).comp analyticAt_snd
    have hv {s} (hs₀ : 0 ≤ s) (hs₁ : s ≤ t) (hs₂ : s ≤ u) : γ s = δ s := by
      have hf (x) (hx : x ∈ Icc 0 s) : GermFlow.Solution V 0 γ x := by
        obtain ⟨hd, hm⟩ := h x ⟨hx.1, hx.2.trans hs₁⟩
        exact ⟨hd, hs _ hm⟩
      have hg (x) (hx : x ∈ Icc 0 s) : GermFlow.Solution V 0 δ x := by
        obtain ⟨hd, hm⟩ := hδ x ⟨hx.1, hx.2.trans hs₂⟩
        exact ⟨hd, hs _ hm⟩
      exact GermFlow.Solution.unique hf hg (h₀.trans hu₀.symm) (right_mem_Icc.mpr hs₀)
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · apply hb u ⟨hu,hlt⟩
      rwa [hv hu.le hlt.le le_rfl, hu₁]
    · have he := h₁.symm.trans ((hv ht.le le_rfl le_rfl).trans hu₁)
      exact hN _ hq (by rwa [← he] at hlast)
    have he := segment hδ ht.le hgt le_rfl
    rw [← hv ht.le le_rfl hgt.le, h₁, hu₁] at he
    exact hN _ hq (he.trans hlast)
  rintro ⟨hq, ⟨t,γ,ht,h₀,h₁,h⟩, hn⟩
  refine ⟨hq, t,γ,ht,h₀,h₁,h,fun s hs hh => ?_⟩
  apply hn
  exact ⟨γ s, hh, h₀ ▸ segment h le_rfl hs.1 hs.2.le, h₁ ▸ segment h hs.1.le hs.2 le_rfl⟩

theorem firstHit_definable (ha : AnalyticOnNhd ℝ X U) (hN : ∀ q ∈ B, ¬Runs X U q q)
    (hr : Definable T (runSet X U)) (hb : Definable T B) : Definable T (firstHit X U B) := by
  let p := ContinuousLinearMap.fst ℝ Plane Plane
  let q := ContinuousLinearMap.snd ℝ Plane Plane
  let s := ContinuousLinearMap.fst ℝ (Plane × Plane) Plane
  let r := ContinuousLinearMap.snd ℝ (Plane × Plane) Plane
  let D := {w : (Plane × Plane) × Plane | w.2 ∈ B ∧ Runs X U w.1.1 w.2 ∧ Runs X U w.2 w.1.2}
  have hD : Definable T D :=
    (hb.pull r).inter ((hr.pull ((p.comp s).prod r)).inter (hr.pull (r.prod (q.comp s))))
  have he : firstHit X U B = q ⁻¹' B ∩ (runSet X U ∩ (s '' D)ᶜ) := by
    ext w
    rw [firstHit_iff ha hN]
    have hh : w ∈ s '' D ↔ ∃ r ∈ B, Runs X U w.1 r ∧ Runs X U r w.2 := by
      constructor
      · rintro ⟨⟨u,v⟩, hv, rfl⟩; exact ⟨v, hv⟩
      rintro ⟨v,hv⟩; exact ⟨(w,v),hv,rfl⟩
    rw [← hh]
    rfl
  rw [he]
  exact (hb.pull q).inter (hr.inter (hD.image s).compl)

/-- Graph in possibly distinct section coordinates. -/
def sectionGraph (X : Plane → Plane) (U : Set Plane)
    (I J : Set ℝ) (i j : ℝ → Plane) : Set (ℝ × ℝ) :=
  {w | (w.1 ∈ I ∧ w.2 ∈ J) ∧ (i w.1, j w.2) ∈ firstHit X U (j '' J)}

theorem section_definable {I J : Set ℝ} {i j : ℝ → Plane}
    (hi : DefMap T I i) (hj : DefMap T J j)
    (hh : Definable T (firstHit X U (j '' J))) :
    Definable T (sectionGraph X U I J i j) := (hi.prod hj).preimage hh

/-- The saddle has opposite-sign eigenvalues. The saddle-node is isolated,
with one nonzero eigenvalue of either sign. Coordinates are centered at zero. -/
def Elementary (X : Plane → Plane) : Prop :=
  ∃ L : Plane ≃L[ℝ] Plane, let F := L ∘ X ∘ L.symm
    (∃ a b, Saddle.Diagonal F a b) ∨ ∃ l, SaddleNode.Semi F l

theorem elementary_local (h : Supply T) (hx : Elementary X) :
    AnalyticAt ℝ X 0 ∧ Local T X ∧ NoLoop X := by
  obtain ⟨L, hL⟩ := hx
  let Y := L ∘ X ∘ L.symm
  have hy : AnalyticAt ℝ Y 0 ∧ Local T Y ∧ NoLoop Y := by
    rcases hL with ⟨a,b,hab⟩ | ⟨l,hl⟩
    · exact ⟨hab.analytic, diagonal_saddle_local h hab, saddle_noLoop hab⟩
    exact ⟨hl.analytic, diagonal_node_local h hl, node_noLoop hl⟩
  let F := L.toContinuousLinearMap
  let G := L.symm.toContinuousLinearMap
  have he (x) : F (X x) = Y (F x) := by simp [Y,F]
  have he' (x) : G (Y x) = X (G x) := by simp [Y,G]
  have hgf (x) : G (F x) = x := L.symm_apply_apply x
  have hfg (x) : F (G x) = x := L.apply_symm_apply x
  have ha : AnalyticAt ℝ X 0 := by
    have eqn : X = G ∘ Y ∘ F := by funext x; simp [he', hgf]
    rw [eqn]
    exact (G.analyticAt _).comp (hy.1.comp_of_eq (F.analyticAt _) (map_zero _))
  have hF (x) : fderiv ℝ F x (X x) = Y (F x) := by rw [F.fderiv, he]
  have hG (x) : fderiv ℝ G x (Y x) = X (G x) := by rw [G.fderiv, he']
  refine ⟨ha, ?_, ?_⟩
  · intro W hW
    obtain ⟨U, ho, hz, hs, hU, hr⟩ :=
      hy.2.1 (G ⁻¹' W) (G.continuous.continuousAt (show W ∈ 𝓝 (G 0) by simpa))
    refine ⟨F ⁻¹' U, ho.preimage F.continuous, by simpa, ?_, hU.pull F, ?_⟩
    · intro x hx
      simpa [hgf] using hs hx
    exact map_runSet (f := F) ((DefMap.linear G).restrict hU (subset_univ _)) hr
      (fun _ _ => G.differentiableAt) (fun _ _ => F.differentiableAt)
      (fun _ hx => by simpa [hfg]) (fun _ hx => hx)
      (fun p _ => hgf p) (fun p _ => hG p) (fun p _ => hF p)
  obtain ⟨U, hu, hr⟩ := hy.2.2
  refine ⟨F ⁻¹' U, F.continuous.continuousAt (by simpa), fun p hp => ?_⟩
  have hz : F p = 0 := hr _ (run_map (fun _ _ => F.differentiableAt)
    (fun _ hx => hx) (fun _ _ => hF _) hp)
  rw [← hgf p, hz, map_zero]

/-- One expansion works for every elementary analytic field. Each chosen
neighborhood works simultaneously for every definable outlet off the origin. -/
theorem elementary_firstHit (h : Supply T) (hx : Elementary X) {W : Set Plane}
    (hw : W ∈ 𝓝 (0:Plane)) :
    ∃ U, IsOpen U ∧ 0 ∈ U ∧ U ⊆ W ∧ Definable T U ∧ Definable T (runSet X U) ∧
      ∀ B : Set Plane, 0 ∉ B → Definable T B → Definable T (firstHit X U B) := by
  obtain ⟨ha, hL, W', hw', hn⟩ := elementary_local h hx
  obtain ⟨U, ho, hz, hs, hd, hr⟩ :=
    hL _ (Filter.inter_mem hw (Filter.inter_mem hw' ha.eventually_analyticAt))
  refine ⟨U, ho, hz, fun _ hx => (hs hx).1, hd, hr, fun B hb hd' => ?_⟩
  refine firstHit_definable (fun _ hx => (hs hx).2.2) ?_ hr hd'
  intro q hq hh
  exact hb ((hn q (runs_mono hh (fun _ hx => (hs hx).2.1))) ▸ hq)

/-- Compact analytic section arcs may be restricted to any definable
subsets of their domains, including one-sided parameter intervals. -/
theorem elementary_analytic_sections (h : Supply T) (hx : Elementary X) {W : Set Plane}
    (hw : W ∈ 𝓝 (0:Plane)) :
    ∃ U, IsOpen U ∧ 0 ∈ U ∧ U ⊆ W ∧ Definable T U ∧ Definable T (runSet X U) ∧
      ∀ (I J : Set ℝ) (i j : ℝ → Plane), Definable T I → Definable T J →
        IsCompact (closure I) → IsCompact (closure J) →
        AnalyticOnNhd ℝ i (closure I) → AnalyticOnNhd ℝ j (closure J) →
        0 ∉ j '' J → Definable T (sectionGraph X U I J i j) := by
  obtain ⟨U, ho, hz, hs, hd, hr, hB⟩ := elementary_firstHit h hx hw
  refine ⟨U, ho, hz, hs, hd, hr, fun I J i j hI hJ hc hd' hi hj hN => ?_⟩
  obtain ⟨V, _, hV, _, hgi⟩ := compact_analytic_graph (T := T) hc hi
  obtain ⟨V', _, hV', _, hgj⟩ := compact_analytic_graph (T := T) hd' hj
  have h₁ := DefMap.restrict hgi hI (subset_closure.trans hV)
  have h₂ := DefMap.restrict hgj hJ (subset_closure.trans hV')
  exact section_definable h₁ h₂ (hB _ hN h₂.image)

end DulacOmin.Transport
