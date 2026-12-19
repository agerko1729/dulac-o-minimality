module

public import PeriodStokes.Tame

@[expose] public section

/-!
# Semialgebraicity of the cone on a simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Description Chains Transport.Flags

variable {α : Type} [Fintype α] {m n : ℕ}

theorem defined_affine (a : Fin (n+1) → Vector α) : Defined (affine a) := by
  apply (defined_coords n).along (P := fun x y => y = ∑ i, x i • a i)
  · intro k u v hu hv
    apply hv.eqv
    intro j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      Poly.sum (fun i => (hu i).mul (Poly.const (a i j)))
  · exact fun _ _ => Iff.rfl

variable {X : Type} [TopologicalSpace X] [Segments X] {f : X → Vector α}

theorem defined_cone (hf : ∀ t x y, f (line t x y) = (1-t.val) • f x + t.val • f y)
    {σ : Simp X n} (h : Defined (f ∘ σ)) (a : X) : Defined (f ∘ cone a σ) := by
  constructor
  intro k u v hu hv
  have hq : Described (fun z => ∃ w : RealSpace (n+1), ∃ b : Vector α,
      (∃ x, w = coordinates n x ∧ b = f (σ x)) ∧
      (∀ i, u z i.succ = (1-u z 0)*w i) ∧ v z = u z 0 • f a + (1-u z 0) • b) := by
    refine Described.ex (fun hp hw => Described.ex (fun hp' hb => ?_))
    have hu' := (hu.pre hp).pre hp'
    have hv' := (hv.pre hp).pre hp'
    have h₀ := hu' 0
    have ht := (Poly.const 1).sub h₀
    refine (h.graph (hw.pre hp') hb).both ((Described.all (fun i : Fin (n+1) => (hu' i.succ).eqv (ht.mul (hw.pre hp' i)))).both
      (hv'.eqv ?_))
    exact fun i => (h₀.mul (Poly.const (f a i))).add (ht.mul (hb i))
  have hr := ((Poly.const 0).le (hu 0)).both ((hu 0).le (Poly.const 1))
  refine (hr.both hq).of_iff (fun z => ?_)
  constructor
  · rintro ⟨⟨h₁,h₂⟩,_,_,⟨x,rfl,rfl⟩,h₃,h₄⟩
    let t : unitInterval := ⟨1-u z 0,by linarith,by linarith⟩
    refine ⟨join t x,?_,?_⟩
    · funext i
      change u z i = (join t x).weights i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [t]
      · rw [join_succ]
        exact h₃ j
    · simp only [Function.comp_apply,cone_join,hf,t,sub_sub_cancel]
      exact h₄
  · rintro ⟨x,hx,hy⟩
    obtain ⟨t,y,rfl⟩ := join_surj x
    have he : u z 0 = 1-t.val := (congrFun hx 0).trans (join_zero t y)
    rw [he,sub_sub_cancel]
    refine ⟨⟨by linarith [t.2.2],by linarith [t.2.1]⟩,_,_,⟨y,rfl,rfl⟩,?_,?_⟩
    · exact fun i => (congrFun hx i.succ).trans (join_succ t y i)
    · simpa only [Function.comp_apply,cone_join,hf] using hy

end SharpPeriods.Stokes
