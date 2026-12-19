module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Simultaneous saturation by short words

A Leibniz operator preserves a span as soon as it sends its
generators into that span. If every operator preserves the
kernel of reduction, one equality of consecutive reduced
spans forces stabilization. The initial reduced span of
a nonzero generated module cannot be zero.
-/

noncomputable section

set_option autoImplicit false

open Set Module

namespace SharpPeriods.Lattice

variable {R E ι : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- A family of additive covariant derivatives. -/
structure Operators (R E ι : Type*) [CommRing R] [AddCommGroup E] [Module R E] where
  op : ι → E →+ E
  δ : ι → R → R
  leibniz : ∀ i a x, op i (a • x) = δ i a • x + a • op i x

namespace Operators

variable (D : Operators R E ι) (S : Set E)

def word : List ι → E → E
  | [],v => v
  | i :: w,v => D.op i (word w v)

def Stable (M : Submodule R E) : Prop := ∀ i, MapsTo (D.op i) M M

def layer (t : ℕ) := Submodule.span R {v | ∃ x ∈ S, ∃ w : List ι, w.length ≤ t ∧ D.word w x = v}

def generated := Submodule.span R {v | ∃ x ∈ S, ∃ w : List ι, D.word w x = v}

theorem layer_mono : Monotone (D.layer S) := by
  intro m n h
  apply Submodule.span_mono
  rintro v ⟨x,hx,w,hw,he⟩
  exact ⟨x,hx,w,hw.trans h,he⟩

theorem start (t : ℕ) : S ⊆ D.layer S t :=
  fun x hx => Submodule.subset_span ⟨x,hx,[],Nat.zero_le _,rfl⟩

theorem layer_le (t : ℕ) : D.layer S t ≤ D.generated S := by
  apply Submodule.span_mono
  rintro _ ⟨x,hx,w,_,rfl⟩
  exact ⟨x,hx,w,rfl⟩

theorem deriv_span {T : Set E} {M : Submodule R E} (hm : Submodule.span R T ≤ M)
    {i : ι} (hd : MapsTo (D.op i) T M) : MapsTo (D.op i) (Submodule.span R T) M := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hd hx
  | zero => rw [map_zero]; exact M.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
  | smul a x hx h => rw [D.leibniz]; exact M.add_mem (M.smul_mem _ (hm hx)) (M.smul_mem _ h)

theorem step (t : ℕ) (i : ι) : MapsTo (D.op i) (D.layer S t) (D.layer S (t+1)) := by
  refine D.deriv_span (D.layer_mono S (Nat.le_succ t)) ?_
  rintro _ ⟨x,hx,w,hw,rfl⟩
  exact Submodule.subset_span ⟨x,hx,i::w,Nat.succ_le_succ hw,rfl⟩

theorem stable_generated : D.Stable (D.generated S) := by
  intro i
  refine D.deriv_span le_rfl ?_
  rintro _ ⟨x,hx,w,rfl⟩
  exact Submodule.subset_span ⟨x,hx,i::w,rfl⟩

theorem minimal {M : Submodule R E} (hm : S ⊆ M) (hs : D.Stable M) : D.generated S ≤ M := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,w,rfl⟩
  induction w with
  | nil => exact hm hx
  | cons i w ih => exact hs i ih

end Operators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The index is one less than the dimension. This formulation
also covers a zero-dimensional residue space. -/
theorem dimension_bound (M : ℕ → Submodule K V) (hm : Monotone M)
    (h₀ : M 0 = ⊥ → M 0 = ⊤) (hs : ∀ t, M t = M (t+1) → M t = ⊤) :
    M (finrank K V - 1) = ⊤ := by
  by_contra hn
  have hprop (i : ℕ) (hi : i ≤ finrank K V-1) : M i ≠ ⊤ :=
    fun he => hn (top_unique (he ▸ hm hi))
  have h : ∀ i ≤ finrank K V-1, i+1 ≤ finrank K (M i) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hbot : M 0 ≠ ⊥ := mt h₀ (hprop 0 hi)
      have h := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
      rw [finrank_bot] at h
      omega
    | succ i ih =>
      intro hi
      have hie : i ≤ finrank K V-1 := by omega
      have h := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (hm (Nat.le_succ i)) (mt (hs i) (hprop i hie)))
      change finrank K (M i) < finrank K (M (i+1)) at h
      have := ih hie
      omega
  have hx := Submodule.finrank_lt hn
  have hy := h _ le_rfl
  omega

namespace Operators

variable (D : Operators R E ι) (S : Set E)
  {σ : R →+* K} [RingHomSurjective σ] (f : E →ₛₗ[σ] V)

omit [FiniteDimensional K V] in
theorem reduction_stable (hk : D.Stable (LinearMap.ker f)) {M : Submodule R E}
    (hs : ∀ i, MapsTo (D.op i) M ((M.map f).comap f)) : D.Stable ((M.map f).comap f) := by
  intro i x hx
  obtain ⟨y,hy,he⟩ := hx
  have h₀ : x-y ∈ LinearMap.ker f := by
    change f (x-y) = 0
    rw [map_sub,he,sub_self]
  have h := hk i h₀
  change f (D.op i (x-y)) = 0 at h
  rw [map_sub,map_sub,sub_eq_zero] at h
  change f (D.op i x) ∈ M.map f
  rw [h]
  exact hs i hy

theorem short_reduction (hk : D.Stable (LinearMap.ker f)) (hg : (D.generated S).map f = ⊤) :
    (D.layer S (finrank K V-1)).map f = ⊤ := by
  let M := fun t => (D.layer S t).map f
  have hm : Monotone M := fun _ _ h => Submodule.map_mono (D.layer_mono S h)
  have hfull (t) (hd : D.Stable ((M t).comap f)) : M t = ⊤ := by
    apply top_unique
    rw [← hg,Submodule.map_le_iff_le_comap]
    exact D.minimal S (fun x hx => ⟨x,D.start S t hx,rfl⟩) hd
  refine dimension_bound M hm ?_ ?_
  · intro he
    apply hfull
    rw [he]
    exact hk
  · intro t he
    apply hfull
    apply D.reduction_stable f hk
    intro i x hx
    change f (D.op i x) ∈ M t
    rw [he]
    exact ⟨_,D.step S t i hx,rfl⟩

end Operators

end SharpPeriods.Lattice