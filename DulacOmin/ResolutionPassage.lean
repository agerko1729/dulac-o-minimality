module

public import DulacOmin.ResolutionChains
public import DulacOmin.ResolutionSides
public import DulacOmin.ResolutionSquare

@[expose] public section

/-!
# Gluing local passage relations across analytic sides

This is the finite-cover argument in §8.2.
It needs no definability of the orbital homeomorphism, the integral,
or the neighborhood in which the prescribed passages occur. The
exceptional pairs form a finite definable set and may be retained.
The existence of the cover is a hypothesis.
-/

noncomputable section
open Set Function Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin.Resolution

variable {T : Set Atom} {U W : Set Plane} {V : Plane → Plane} {F : Plane → ℝ}
  {ι κ : Type} {C : ι → Set Plane} {S : κ → Side U}

structure Atlas (T : Set Atom) (V : Plane → Plane) (U W : Set Plane)
    (C : ι → Set Plane) (S : κ → Side U) : Prop where
  isOpen : ∀ i, IsOpen (C i)
  into : ∀ i, C i ⊆ U
  cover : ∀ x ∈ W, V x ≠ 0 → ∃ i, x ∈ C i
  boundary : ∀ x ∈ W, V x ≠ 0 → ∀ i, x ∈ frontier (C i) → ∃ j, x ∈ (S j).trace
  definable : ∀ i, Definable T {p : Plane × Plane | Tangency.SameLeaf V (C i) p.1 p.2}

def steps (V : Plane → Plane) (C : ι → Set Plane) : Set (Plane × Plane) :=
  {w | w.1 = w.2} ∪ ⋃ i, {w | Tangency.SameLeaf V (C i) w.1 w.2}

theorem Atlas.steps_definable [Finite ι] (h : Atlas T V U W C S) : Definable T (steps V C) := by
  let j := DefMap.var (T := T) (X := Plane × Plane)
  have he : Definable T {w : Plane × Plane | w.1 - w.2 = 0} := (j.fst.sub j.snd).test .origin
  simp only [sub_eq_zero] at he
  exact he.union (.finite_iUnion h.definable)

theorem Atlas.preserves (h : Atlas T V U W C S) (hF : FirstIntegral V U F) :
    ∀ w ∈ steps V C, F w.1 = F w.2 := by
  rintro ⟨x,y⟩ (he | he)
  · exact congrArg F he
  obtain ⟨i,hp⟩ := mem_iUnion.mp he
  exact hF.same (hp.imp id (fun hk => hk.imp (fun hh => Cone.runs_mono hh (h.into i))
    (fun hh => Cone.runs_mono hh (h.into i))))

theorem Atlas.regular_subset (h : Atlas T V U W C S) : Cone.regular V W ⊆ U := by
  rintro x ⟨hx,hn⟩
  obtain ⟨i,hi⟩ := h.cover x hx hn
  exact h.into i hi

/-- One chain bound works for every regular segment in the cover
outside finitely many levels of the first integral. -/
theorem Atlas.chain_bound [Finite κ] (h : Atlas T V U W C S) (hc : ComponentTheorem T)
    (hF : FirstIntegral V U F) :
    ∃ (E : Finset ℝ) (n : ℕ), ∀ x y, F x ∉ E → Runs V (Cone.regular V W) x y →
      (x,y) ∈ chain (steps V C) n := by
  have hh := BoundedLevels.finite_iUnion (fun j => (S j).bounded hF hc)
  obtain ⟨E,n,he⟩ := hh
  refine ⟨E,n,?_⟩
  rintro _ _ hx ⟨b,f,hb,rfl,rfl,hd⟩
  obtain ⟨P,hP,hmem⟩ := he (F (f 0)) hx
  have hper (t) (ht : t ∈ Icc 0 b) : F (f t) = F (f 0) := by
    rcases ht.1.eq_or_lt with rfl | ht'
    · rfl
    have hr := Cone.subarc ht' (fun z hz => hd z (Icc_subset_Icc_right ht.2 hz))
    exact (hF.per (Cone.runs_mono hr h.regular_subset)).symm
  refine frontier_chain h.isOpen (fun _ => .inl rfl)
    (fun i _ _ hr => .inr (mem_iUnion_of_mem i (.inr (.inl hr)))) hb.le
    (fun t ht => (hd t ht).1) (fun t ht => h.cover _ (hd t ht).2.1 (hd t ht).2.2) P ?_ hP
  intro t ht i hi
  obtain ⟨j,hj⟩ := h.boundary _ (hd t ht).2.1 (hd t ht).2.2 i hi
  exact hmem _ (mem_iUnion_of_mem j ⟨hj,(hd t ht).2.2⟩) (hper t ht)

private theorem finite_definable {A : Set Plane} (h : A.Finite) : Definable T A := by
  let _ := h.to_subtype
  have he : A = ⋃ x : A, {w : Plane | w - x.val = 0} := by
    ext w
    constructor
    · exact fun hw => mem_iUnion_of_mem ⟨w,hw⟩ (sub_self w)
    intro hw
    obtain ⟨x,hx⟩ := mem_iUnion.mp hw
    exact (sub_eq_zero.mp hx).symm ▸ x.property
  rw [he]
  exact .finite_iUnion fun x => (DefMap.var.sub (DefMap.const x.val)).test .origin

/-- The input map is prescribed on its whole domain by actual regular
passages. First-integral injectivity on the outlet excludes false
connections even when chart steps may be taken in either direction. -/
theorem Atlas.graph [Finite ι] [Finite κ] (h : Atlas T V U W C S) (hc : ComponentTheorem T)
    (hF : FirstIntegral V U F) {I J : Set ℝ} {σ τ : ℝ → Plane} {D : ℝ → ℝ}
    (hi : DefMap T I σ) (hj : DefMap T J τ) (hs : InjOn (F ∘ σ) I) (ht : InjOn (F ∘ τ) J)
    (hd : ∀ s ∈ I, D s ∈ J ∧ Runs V (Cone.regular V W) (σ s) (τ (D s))) : DefMap T I D := by
  obtain ⟨E,n,hn⟩ := h.chain_bound hc hF
  let K := {s ∈ I | F (σ s) ∈ E}
  have hK : K.Finite := by
    apply Set.Finite.of_finite_image (f := F ∘ σ) _ (hs.mono (fun _ hx => hx.1))
    exact E.finite_toSet.subset (image_subset_iff.mpr (fun _ hx => hx.2))
  let B := {w : Plane | w ∈ I ×ˢ J ∧ (σ w.1,τ w.2) ∈ chain (steps V C) n}
  have hB : Definable T B :=
    (hi.prod hj).preimage (chain_definable h.steps_definable n)
  have he : graphOn I D = B ∪ (fun s => (s,D s)) '' K := by
    ext ⟨s,t⟩
    constructor
    · change s ∈ I ∧ D s = t → _
      rintro ⟨hsi,rfl⟩
      by_cases he : F (σ s) ∈ E
      · exact .inr ⟨s,⟨hsi,he⟩,rfl⟩
      exact .inl ⟨⟨hsi,(hd s hsi).1⟩,hn _ _ he (hd s hsi).2⟩
    rintro (⟨⟨hsi,htj⟩,hr⟩ | ⟨u,hu,he⟩)
    · obtain ⟨htd,hsd⟩ := hd _ hsi
      have heq := hF.per (Cone.runs_mono hsd h.regular_subset)
      have heq' := chain_preserves (h.preserves hF) n _ hr
      exact ⟨hsi,ht htd htj (heq.symm.trans heq')⟩
    exact he ▸ (show (u,D u) ∈ graphOn I D from ⟨hu.1,rfl⟩)
  rw [DefMap,he]
  exact hB.union (finite_definable (hK.image _))

/-- A bounded interval with a transverse parametrization analytic
through its endpoints. -/
structure Section (V : Plane → Plane) (U : Set Plane) where
  left : ℝ
  right : ℝ
  curve : ℝ → Plane
  analytic : AnalyticOnNhd ℝ curve (Icc left right)
  into : MapsTo curve (Ioo left right) U
  transverse : ∀ t ∈ Ioo left right, det (V (curve t)) (deriv curve t) ≠ 0

def Section.interval (s : Section V U) := Ioo s.left s.right

theorem Section.definable (s : Section V U) : DefMap T s.interval s.curve := by
  obtain ⟨W,_,hs,_,hd⟩ := compact_analytic_graph (T := T) isCompact_Icc s.analytic
  have hi : Definable T s.interval :=
    ((DefMap.const s.left).less DefMap.var).inter (DefMap.var.less (DefMap.const s.right))
  exact DefMap.restrict hd hi (Ioo_subset_Icc_self.trans hs)

theorem Section.injective (s : Section V U) (h : FirstIntegral V U F) :
    InjOn (F ∘ s.curve) s.interval :=
  h.injective ordConnected_Ioo (s.analytic.mono Ioo_subset_Icc_self) s.into s.transverse

theorem Atlas.passage [Finite ι] [Finite κ] (h : Atlas T V U W C S) (hc : ComponentTheorem T)
    {Z : Set Plane} {e : U ≃ₜ Z} (he : OrbitalChart V U Z e) (hu : IsOpen U) (hz : IsOpen Z)
    (ha : AnalyticOnNhd ℝ V U) (s t : Section V U) {D : ℝ → ℝ}
    (hd : ∀ x ∈ s.interval, D x ∈ t.interval ∧
      Runs V (Cone.regular V W) (s.curve x) (t.curve (D x))) :
    DefMap T s.interval D := by
  have hF := he.integral hu hz ha
  exact h.graph hc hF s.definable t.definable (s.injective hF) (t.injective hF) hd

end DulacOmin.Resolution
