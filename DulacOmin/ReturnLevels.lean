module

public import DulacOmin.ReturnJets

@[expose] public section

/-! # Connected pieces of a regular vertical level are transverse graphs -/

noncomputable section
open Set Function Dulac Hilbert16 Hilbert16.GlobalGraph Hilbert16.Connector
open Hilbert16.Interior.Bridge

namespace DulacOmin.Returns

private theorem linear_value (L : Plane →L[ℝ] ℝ) (x y : ℝ) :
    L (x,y) = L (x,0) + y * L (0,1) := by
  have h : (x,y) = (x,0) + y • ((0,1) : Plane) := by simp
  rw [h, map_add, map_smul, smul_eq_mul]

/-- The set need only be preconnected. In particular a component of a
punctured piece inherits a transverse parametrization. -/
theorem transverse_level {X : Plane → Plane} {F : Plane → ℝ} (ha : ∀ p, AnalyticAt ℝ F p)
    {S : Set Plane} (hc : IsPreconnected S) (hn : S.Nonempty)
    (hs : ∀ p ∈ S, F p = 0 ∧ fderiv ℝ F p (0,1) ≠ 0 ∧ (X p).1 = 0 ∧ (X p).2 ≠ 0) :
    Geometry.TransversePiece X S := by
  let U := {p | fderiv ℝ F p (0,1) ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun
    ((continuous_iff_continuousAt.mpr (fun p => (ha p).fderiv.continuousAt)).clm_apply continuous_const)
    continuous_const
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hr (p : Plane) (h : p ∈ source U F) : Surjective ((fderiv ℝ F p).prod l) := by
    rintro ⟨a,b⟩
    let L := fderiv ℝ F p
    refine ⟨(b, (a - L (b,0))/L (0,1)), Prod.ext ?_ rfl⟩
    change L (b, _) = a
    rw [linear_value, div_mul_cancel₀ _ h.1]
    ring
  have hf (p) (h : p ∈ source U F) : Surjective (fderiv ℝ F p) := by
    intro a
    obtain ⟨w, hw⟩ := hr p h (a,0)
    exact ⟨w, congrArg Prod.fst hw⟩
  have hsu : S ⊆ source U F := fun p hp => ⟨(hs p hp).2.1, (hs p hp).1⟩
  obtain ⟨a, ha'⟩ := hn
  let b : source U F := ⟨a, hsu ha'⟩
  have hsb : S ⊆ component b := by
    have h := hc.subset_connectedComponentIn ha' hsu
    rw [connectedComponentIn_eq_image (hsu ha')] at h
    exact h
  have hbu : component b ⊆ source U F := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hp : Projects F (component b) l id := by
    refine ⟨component_locus ho (fun x _ => ha x) hf b, fun _ _ => l.analyticAt _,
      fun _ _ => analyticAt_id, fun x hx => ?_, ?_⟩
    · rw [l.fderiv]
      exact hr x (hbu hx)
    intro x hx w h₁ h₂
    rw [l.fderiv] at h₂
    have hj : w.1 = 0 := h₂
    have he : w = w.2 • ((0,1):Plane) := by ext <;> simp [hj]
    rw [he, map_smul, smul_eq_mul, mul_eq_zero] at h₁
    have h₃ : w.2 = 0 := h₁.resolve_right (hbu hx).1
    rw [he, h₃, zero_smul, map_zero]
  obtain ⟨G, hi, he⟩ := hp.graph
  let I := l '' S
  have hI : I ⊆ G.I := by rw [hi]; exact image_mono hsb
  refine ⟨I, G.f, deriv G.f, ?_, (hc.image l l.continuous.continuousOn).ordConnected,
    fun t ht => (G.analytic t (hI ht)).differentiableAt.hasDerivAt,
    fun t ht => (G.analytic t (hI ht)).deriv.continuousAt.continuousWithinAt, ?_⟩
  · ext p
    constructor
    · exact fun h => ⟨l p, mem_image_of_mem _ h, (he _ (hsb h)).symm⟩
    rintro ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    rwa [← he _ (hsb hx)]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v, _, h₁, h₂⟩ := hp.tangent he (hsb hx)
  rw [l.fderiv] at h₁
  rw [fderiv_id, ContinuousLinearMap.id_apply] at h₂
  rw [← he _ (hsb hx), id_eq, ← h₂]
  simp [det, (hs x hx).2.2.1, (hs x hx).2.2.2, show v.1 = 1 from h₁]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {V : A × Plane → Plane} {W : Set (A × Plane)} {d : ℕ}

def level (V : A × Plane → Plane) (W : Set (A × Plane)) (i : Fin d) :
    Set ((A × Coeff d) × Plane) :=
  {w | (w.1.1,w.2) ∉ W ∧ (V (w.1.1,w.2)).1 = 0 ∧ (V (w.1.1,w.2)).2 ≠ 0 ∧
    jet i.val w.1.2 w.2 = 0 ∧ jet (i.val+1) w.1.2 w.2 ≠ 0}

theorem level_definable (hv : DefMap T univ V) (hw : Definable T W) (i : Fin d) :
    Definable T (level V W i) := by
  let m := DefMap.var (T := T) (X := (A × Coeff d) × Plane)
  let v := m.fst.fst.pair m.snd
  let p := m.fst.snd.pair m.snd
  let X := v.map hv
  have h (n) := (p.map (jet_definable n)).test Definable.origin
  exact (v.test hw).compl.inter ((X.fst.test Definable.origin).inter
    ((X.snd.test Definable.origin).compl.inter ((h i.val).inter (h (i.val+1)).compl)))

end DulacOmin.Returns
