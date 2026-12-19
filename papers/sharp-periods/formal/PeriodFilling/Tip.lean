module

public import PeriodFilling.Price
public import PeriodCycles.Cone

@[expose] public section

/-!
# Barycentric equations for a singular cone
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {p n l : ℕ} {N : Budget} {α : Type} [Fintype α] {X : Type} [TopologicalSpace X] [Segments X]
  {f : X → Vector α} {σ : Simp X n}

def tip (a : Vector α) (x : RealSpace (n+2)) (y : Vector α) (u : RealSpace (n+1)) (v : Vector α) :=
  0 ≤ x 0 ∧ x 0 ≤ 1 ∧ (∀ i, x i.succ = (1-x 0)*u i) ∧ y = x 0 • a + (1-x 0) • v

omit [Fintype α] in
theorem tip_iff (hf : ∀ t x y, f (line t x y) = (1-t.val) • f x + t.val • f y)
    (a : X) (x : RealSpace (n+2)) (y : Vector α) :
    (∃ u v, relation (f ∘ σ) u v ∧ tip (f a) x y u v) ↔ relation (f ∘ cone a σ) x y := by
  constructor
  · rintro ⟨_,_,⟨z,rfl,rfl⟩,h₁,h₂,h₃,h₄⟩
    let t : unitInterval := ⟨1-x 0,by linarith,by linarith⟩
    refine ⟨Chains.join t z,?_,?_⟩
    · funext i
      change x i = (Chains.join t z).weights i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [t]
      · rw [join_succ]
        exact h₃ j
    · simpa only [Function.comp_apply,cone_join,hf,t,sub_sub_cancel] using h₄
  · rintro ⟨z,hx,hy⟩
    obtain ⟨t,w,rfl⟩ := join_surj z
    have he : x 0 = 1-t.val := (congrFun hx 0).trans (join_zero t w)
    refine ⟨_,_,⟨w,rfl,rfl⟩,?_⟩
    rw [tip,he,sub_sub_cancel]
    refine ⟨by linarith [t.2.2],by linarith [t.2.1],?_,?_⟩
    · exact fun i => (congrFun hx i.succ).trans (join_succ t w i)
    · simpa only [Function.comp_apply,cone_join,hf] using hy

theorem tip_low (a : Vector α) {x : RealSpace l → RealSpace (n+2)}
    {u : RealSpace l → RealSpace (n+1)} {y v : RealSpace l → Vector α}
    (hx : LinearSlot x) (hy : LinearSlot y) (hu : LinearSlot u) (hv : LinearSlot v) :
    Low N (p+4) (fun z => tip a (x z) (y z) (u z) (v z)) := by
  have ht := (Rep.const 1 1).sub (hx 0)
  have hd : Fits N p 2 := (Fits.two N).widen (Nat.zero_le p)
  have h₁ := Low.le (Rep.const 0 1) (hx 0) (one_le_height N p)
  have h₂ := Low.le (hx 0) (Rep.const 1 1) (one_le_height N p)
  have h₃ := Low.eqs (fun i : Fin (n+1) => (hx i.succ).mono (by decide : 1 ≤ 2))
    (fun i => ht.mul (hu i)) hd
  have h₄ := Low.eqs (fun i => (hy i).mono (by decide : 1 ≤ 2))
    (fun i => ((hx 0).mul (Rep.const (a i) 1)).add (ht.mul (hv i))) hd
  have h₅ : Low N (p+1) (fun z => y z = x z 0 • a + (1-x z 0) • v z) :=
    h₄.iff (fun _ => funext_iff.symm)
  exact (h₁.widen (by omega : p ≤ p+3)).both ((h₂.widen (by omega : p ≤ p+2)).both (h₃.both h₅))

end SharpPeriods.Filling
