module
public import WindowsRestriction
public import FixedLocal
public import Speissegger.FamilyAnswer.Language

/-!
# The joint endpoint equation

The restricted endpoint relation is the graph of a partial map from
the parameter, the initial point and the final abscissa to the final
ordinate. At fixed parameter, analytic dependence on the initial point
and signed time gives local analytic representatives. Uniqueness
identifies them with that same partial map.
-/

@[expose] public section
noncomputable section
open Set Filter Topology DulacOmin
namespace Speissegger.Windows
open Question FamilyQuestion InitialValue

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {D E : Set (A × Plane)} {f : A × Plane → ℝ}

/-- A vertical residual extends the equation to an open cylinder in each
fibre. Uniqueness in the larger domain excludes spurious returns there. -/
theorem residual (hr : Regular D f) (he : E ⊆ D)
    (ho : ∀ a, IsOpen (fibre E a)) (ha : ∀ a, AnalyticOnNhd ℝ (fun z => f (a,z)) (fibre E a))
    (hd : Definable sourceAtoms (endpoints E f)) (U : Set (ℝ → ℝ)) :
    Equation (expanded U) D E f := by
  classical
  let S := {q : A × Plane × ℝ | ∃ y : ℝ, (q.1,q.2.1,q.2.2,y) ∈ endpoints E f}
  have hex : ∀ q : A × Plane × ℝ, ∃ y : ℝ, q ∈ S → (q.1,q.2.1,q.2.2,y) ∈ endpoints E f := by
    intro q
    by_cases h : q ∈ S
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose v hv using hex
  have hsub (a : A) : fibre E a ⊆ fibre D a := fun _ h => he h
  have hval (a : A) (x : Plane) (s y : ℝ) (h : (a,x,s) ∈ S)
      (hy : (a,x,s,y) ∈ endpoints D f) : v (a,x,s) = y := by
    have hh := reaches_mono (hsub a) (hv (a,x,s) h)
    exact congrArg Prod.snd (hh.unique hy (hr a).1 (hr a).2 rfl)
  have hi (a : A) (x : Plane) (s y : ℝ) :
      (a,x,s,y) ∈ endpoints E f ↔ (a,x,s) ∈ S ∧ v (a,x,s) = y := by
    constructor
    · intro h
      have hh : (a,x,s) ∈ S := ⟨y,h⟩
      exact ⟨hh,hval a x s y hh (reaches_mono (hsub a) h)⟩
    · rintro ⟨hq,rfl⟩
      exact hv (a,x,s) hq
  have hl (a : A) (q : Plane × ℝ) (hq : (a,q) ∈ S) :
      fibre S a ∈ 𝓝 q ∧ AnalyticAt ℝ (fun p => v (a,p)) q := by
    obtain ⟨k,hk,hk'⟩ := Fixed.local_graph (hv (a,q) hq) (ho a) (ha a)
    have h : ∀ᶠ p in 𝓝 q, (a,p) ∈ S ∧ v (a,p) = k p :=
      hk'.mono fun p hp => (hi a p.1 p.2 _).mp hp
    exact ⟨h.mono fun _ e => e.1, hk.congr (h.mono fun _ e => e.2.symm)⟩
  have hn : DefMap sourceAtoms S v := by
    let p := DefMap.var (T := sourceAtoms) (X := (A × Plane × ℝ) × ℝ)
    have hh : graphOn S v = {z | (z.1.1,z.1.2.1,z.1.2.2,z.2) ∈ endpoints E f} :=
      Set.ext fun z => (hi z.1.1 z.1.2.1 z.1.2.2 z.2).symm
    rw [DefMap,hh]
    exact (p.fst.fst.pair (p.fst.snd.fst.pair (p.fst.snd.snd.pair p.snd))).test hd
  let m := fun z : Plane × Plane => (z.1,z.2.1)
  let M := fun z : A × Plane × Plane => (z.1,m z.2)
  let W := M ⁻¹' S
  let g := fun z : A × Plane × Plane => z.2.2.2 - v (M z)
  let p := DefMap.var (T := sourceAtoms) (X := A × Plane × Plane)
  have hm : DefMap sourceAtoms univ M := p.fst.pair (p.snd.fst.pair p.snd.snd.fst)
  have hw : Definable sourceAtoms W := hm.test hn.domain
  have hg : DefMap sourceAtoms W g := (p.snd.snd.snd.restrict hw (subset_univ _)).sub
    (hn.comp (hm.restrict hw (subset_univ _)) (fun _ h => h))
  refine ⟨W,g,names hw,names hg.graph,?_,?_,?_,?_⟩
  · intro a
    have hs : IsOpen (fibre S a) := isOpen_iff_mem_nhds.mpr fun q hq => (hl a q hq).1
    refine ⟨hs.preimage (show Continuous m by fun_prop),?_⟩
    intro z hz
    have h : AnalyticAt ℝ m z := analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
    exact (analyticAt_snd.comp analyticAt_snd).sub ((hl a (m z) hz).2.comp h)
  · exact fun a x y _ => (hasDerivAt_id' y.2).sub_const (v (a,x,y.1))
  · refine Set.ext fun ⟨a,x,s,y⟩ => ?_
    change (a,x,s,y) ∈ endpoints E f ↔ (a,x,s) ∈ S ∧ y - v (a,x,s) = 0
    rw [sub_eq_zero,eq_comm]
    exact hi a x s y
  · refine Set.ext fun ⟨a,x,s,y⟩ => ?_
    constructor
    · rintro ⟨hq,hy⟩
      exact (hi a x s y).mpr ⟨hq,hval a x s y hq hy⟩
    · exact fun hy => ⟨⟨y,hy⟩,reaches_mono (hsub a) hy⟩

end Speissegger.Windows
