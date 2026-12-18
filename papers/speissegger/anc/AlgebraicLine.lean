module

public import AlgebraicNet

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Orders (Defined pure Map)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {X : A × Plane → Plane} {p : A → Plane} {D : Set (A × Plane)}

/-- Use lines of slopes zero and one, keeping only open intervals
where they are transverse. This covers every regular marked point. -/
theorem line_net (hX : Map pure X) (hc : ∀ a, Continuous (fun z => X (a,z)))
    (hp : Map pure p) (r : ℝ) :
    Nonempty (Net X {w | w.2 = p w.1 ∧ (X w).1*r-(X w).2 ≠ 0}) := by
  let f := fun w : A × ℝ => (p w.1).2 + (w.2 - (p w.1).1)*r
  let s := Map.var (L := pure) (X := A × ℝ)
  let q := s.fst.map hp
  have hf : Map pure f := q.snd.add ((s.snd.sub q.fst).mul (Map.const r))
  let g := fun w : A × ℝ => X (w.1,w.2,f w)
  have hg : Map pure g := (s.fst.pair (s.snd.pair hf)).map hX
  let S := {w : A × ℝ | (g w).1*r-(g w).2 ≠ 0}
  have hs : Defined pure S := (((hg.fst.mul (Map.const r)).sub hg.snd).test .origin).compl
  have hg' (a) : Continuous (fun t => g (a,t)) := by
    apply (hc a).comp
    change Continuous (fun t : ℝ => (t,(p a).2 + (t-(p a).1)*r))
    fun_prop
  have ho (a) : IsOpen (fibre S a) :=
    isOpen_ne_fun (((hg' a).fst.mul continuous_const).sub (hg' a).snd) continuous_const
  have ht (a) (I : Set ℝ) (hi : I ⊆ fibre S a) (hI : IsOpen I) (hj : I.OrdConnected) :
      Cycles.Section (fun z => X (a,z)) ((fun t => (t,f (a,t))) '' I) := by
    refine ⟨I,_,hI,hj,fun _ _ => ?_,fun _ _ _ _ h => h,rfl,fun t h => ?_⟩
    · change AnalyticAt ℝ (fun t : ℝ => (t,(p a).2 + (t-(p a).1)*r)) _
      fun_prop
    have hd : HasDerivAt (fun t => (t,f (a,t))) (1,r) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).prodMk
        ((((hasDerivAt_id' t).sub_const (p a).1).mul_const r).const_add (p a).2)
    rw [hd.deriv]
    refine ⟨zero_lt_one,?_⟩
    simpa only [Dulac.det,mul_one] using (show (g (a,t)).1*r-(g (a,t)).2 ≠ 0 from hi h)
  obtain ⟨K⟩ := sheets hf hs ho ht
  refine ⟨⟨K.Index,K.W,K.named,K.transverse,?_⟩⟩
  rintro ⟨a,z⟩ ⟨hz,hr⟩
  change z = p a at hz
  subst z
  have he : f (a,(p a).1) = (p a).2 := by simp [f]
  apply K.covers
  refine ⟨?_,he⟩
  simpa only [S,mem_ofPred_eq,g,he,Prod.eta] using hr

theorem point_net (hX : Map pure X) (hc : ∀ a, Continuous (fun z => X (a,z)))
    (hp : Map pure p) : Nonempty (Net X {w | w.2 = p w.1 ∧ X w ≠ 0}) := by
  let r (i : Bool) : ℝ := if i then 1 else 0
  apply collect (fun i => line_net hX hc hp (r i))
  rintro w ⟨he,hn⟩
  by_cases h : (X w).2 = 0
  · refine ⟨true,he,?_⟩
    have h' : (X w).1 ≠ 0 := fun hg => hn (Prod.ext hg h)
    simpa [r,h] using h'
  exact ⟨false,he,by simpa [r] using h⟩

theorem exceptional (hX : Map pure X) (hc : ∀ a, Continuous (fun z => X (a,z)))
    {f : A × ℝ → ℝ} (hf : Map pure f) {S : Set (A × ℝ)} (hs : Defined pure S)
    (hfin : ∀ a, (fibre S a).Finite) (hreg : ∀ p ∈ sheet f S, X p ≠ 0) :
    Nonempty (Net X (sheet f S)) := by
  obtain ⟨n,r,hr,hh⟩ := enumerate hs hfin
  have hp (i : Fin n) := (hr i).pair ((Map.var.pair (hr i)).map hf)
  apply collect (fun i => point_net hX hc (hp i))
  rintro ⟨a,x,y⟩ h
  obtain ⟨i,hi⟩ := hh a x h.1
  exact ⟨i,by change (x,y) = (r i a,f (a,r i a)); rw [hi,h.2],hreg _ h⟩

end Speissegger.AlgebraicSections

