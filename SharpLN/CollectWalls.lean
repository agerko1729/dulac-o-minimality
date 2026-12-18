module

public import SharpLN.CoverIndices

@[expose] public section

/-!
# Collecting the limit graphs over an open base (§8.2)

Include the constant sections at zero and one. This
makes boundary control inside the open cube sufficient
even for sections extending to the faces of the cube.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {H : ℕ → ℕ} {f g b n : ℕ} {R : Blocks}
variable {B : Set (RealSpace n)} {X : Finset (Compact (n+1))}

structure WallArray (R : Blocks) (X : Finset (Compact (n+1))) (B : Set (RealSpace n)) (b f : ℕ) where
  m : ℕ
  count : m ≤ b^f
  height : Fin m → RealSpace n → ℝ
  support : Fin m → Compact (n+1)
  continuous : ∀ i, ContinuousOn (height i) B
  graph : ∀ i, Supports B (support i) (height i)
  bounds : ∀ i x, x ∈ B → height i x ∈ Icc 0 1
  fits : ∀ i, Fits R b f (support i)
  bottom : ∃ i, height i = fun _ => 0
  top : ∃ i, height i = fun _ => 1
  edges : ∀ K ∈ X, (Fin.init ⁻¹' B) ∩ rim (Icc 0 1) K ⊆ ⋃ j, sectionGraph B (height j)

theorem collect_walls (H : ℕ → ℕ) (hb : 2 ≤ b) (hn : n+1+2 ≤ f) (hx : X.card ≤ b^f)
    (hs : B ⊆ openBox n) (C : ∀ K : X, WallList R K.val B f (b^f)) :
    Nonempty (WallArray R X B b (grow H f)) := by
  classical
  let J := Σ K : X, Fin (C K).k
  let I := Bool ⊕ J
  let e := (Fintype.equivFin I).symm
  let t (v : Bool) : ℝ := if v then 1 else 0
  let p : I → RealSpace n → ℝ := Sum.elim (fun v _ => t v) (fun j => (C j.1).val j.2)
  let q : I → Compact (n+1) := Sum.elim (fun v => flat n (t v)) (fun j => (C j.1).graph j.2)
  have hm : Fintype.card I ≤ b^grow H f := by
    have ht : Fintype.card J ≤ X.card*b^f := by simpa only [Fintype.card_coe] using card_sigma fun K : X => (C K).size
    have he : Fintype.card I = 2+Fintype.card J := by simp [I]
    have hh := mul_bound H hb hx (show b^f ≤ b^f from le_rfl)
    omega
  have hc (i : I) : ContinuousOn (p i) B := by
    rcases i with v | ⟨K,i⟩
    · exact continuousOn_const
    · exact (C K).continuous i
  have hg (i : I) : Supports B (q i) (p i) := by
    rcases i with v | ⟨K,i⟩
    · exact flat_eq _ (hs.trans (openBox_sub _))
    · exact (C K).image i
  have hbound (i : I) (x : RealSpace n) (hx : x ∈ B) : p i x ∈ Icc 0 1 := by
    rcases i with v | ⟨K,i⟩
    · cases v <;> simp [p,t]
    · exact (C K).inside i x hx
  have hfit (i : I) : Fits R b (grow H f) (q i) := by
    have hf := grow_le H f
    rcases i with v | ⟨K,i⟩
    · have hg := expand_linear H hb f
      exact ⟨hn.trans hf,family_mono (by omega) (by omega) (flat_family n (t v))⟩
    · exact (⟨hn,(C K).budget i⟩ : Fits R b f _).mono hb hf
  have he (K : X) (z : RealSpace (n+1)) (hz : Fin.init z ∈ B) (hr : z ∈ rim (Icc 0 1) K.val) :
      ∃ i, z ∈ sectionGraph B (p i) := by
    have hu : z ∈ Icc 0 1 := closure_minimal sdiff_subset isClosed_Icc hr.2
    have hl : 0 ≤ z (Fin.last n) := hu.1 _
    have hr' : z (Fin.last n) ≤ 1 := hu.2 _
    rcases hl.eq_or_lt with h | h
    · exact ⟨.inl false,hz,h.symm⟩
    rcases hr'.eq_or_lt with h' | h'
    · exact ⟨.inl true,hz,h'⟩
    have hv : z ∈ openBox (n+1) := by rw [openBox_strip]; exact ⟨hs hz,h,h'⟩
    have hs' : Icc 0 1 \ (K.val : Set (RealSpace (n+1))) ⊆ univ \ (K.val : Set (RealSpace (n+1))) :=
      fun _ hy => ⟨mem_univ _,hy.2⟩
    have hw : z ∈ rim univ K.val := ⟨hr.1,closure_mono hs' hr.2⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((C K).covers ⟨hz,hv,hw⟩)
    exact ⟨.inr ⟨K,i⟩,hi⟩
  refine ⟨⟨_,hm,p ∘ e,q ∘ e,fun i => hc _,fun i => hg _,fun i => hbound _,fun i => hfit _,?_,?_,?_⟩⟩
  · exact ⟨e.symm (.inl false),by simp [p,t]⟩
  · exact ⟨e.symm (.inl true),by simp [p,t]⟩
  · intro K hK z hz
    obtain ⟨i,hi⟩ := he ⟨K,hK⟩ z hz.1 hz.2
    exact mem_iUnion_of_mem (e.symm i) (by simpa using hi)

end

end SharpLN.Presentation.CompactInduction
