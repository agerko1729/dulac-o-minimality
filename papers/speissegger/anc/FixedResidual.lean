module
public import FixedLocal
public import Speissegger.FamilyAnswer.Language

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Fixed
open Question FamilyQuestion
set_option autoImplicit false

open InitialValue DulacOmin

/-- The scalar endpoint map is analytic wherever it exists. Its vertical
residual is a global equation on the cylinder over this open domain. -/
theorem residual {D : Set Plane} {f : Plane → ℝ} (ho : IsOpen D)
    (ha : AnalyticOnNhd ℝ f D) (hd : Definable sourceAtoms D)
    (hr : Definable sourceAtoms {z : Plane × Plane | Reaches D f z.1 z.2})
    (U : Set (ℝ → ℝ)) : Equation (expanded U) D f := by
  classical
  let S := {q : Plane × ℝ | ∃ y : ℝ, Reaches D f q.1 (q.2,y)}
  have he : ∀ q : Plane × ℝ, ∃ y : ℝ, q ∈ S → Reaches D f q.1 (q.2,y) := by
    intro q
    by_cases h : q ∈ S
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose v hv using he
  have hi (q : Plane × ℝ) (y : ℝ) : Reaches D f q.1 (q.2,y) ↔ q ∈ S ∧ v q = y := by
    constructor
    · intro h
      have hh : q ∈ S := ⟨y,h⟩
      exact ⟨hh,congrArg Prod.snd ((hv q hh).unique h ho (ha.contDiffOn ho.uniqueDiffOn) rfl)⟩
    · rintro ⟨hq,rfl⟩
      exact hv q hq
  have hl (q) (hq : q ∈ S) : S ∈ 𝓝 q ∧ AnalyticAt ℝ v q := by
    obtain ⟨g,hg,he⟩ := local_graph (hv q hq) ho ha
    have h : ∀ᶠ p in 𝓝 q, p ∈ S ∧ v p = g p := he.mono fun p hp => (hi p _).mp hp
    exact ⟨h.mono fun _ e => e.1, hg.congr (h.mono fun _ e => e.2.symm)⟩
  have hs : IsOpen S := isOpen_iff_mem_nhds.mpr fun q hq => (hl q hq).1
  have hn : DefMap sourceAtoms S v := by
    let p := DefMap.var (T := sourceAtoms) (X := (Plane × ℝ) × ℝ)
    have he : graphOn S v = {z | Reaches D f z.1.1 (z.1.2,z.2)} :=
      Set.ext fun z => (hi z.1 z.2).symm
    rw [DefMap,he]
    exact (p.fst.fst.pair (p.fst.snd.pair p.snd)).test hr
  let m := fun z : Plane × Plane => (z.1,z.2.1)
  let W := m ⁻¹' S
  let g := fun z : Plane × Plane => z.2.2 - v (m z)
  let p := DefMap.var (T := sourceAtoms) (X := Plane × Plane)
  have hm : DefMap sourceAtoms univ m := p.fst.pair p.snd.fst
  have hw : Definable sourceAtoms W := hm.test hn.domain
  have hg : DefMap sourceAtoms W g := (p.snd.snd.restrict hw (subset_univ _)).sub
    (hn.comp (hm.restrict hw (subset_univ _)) (fun _ h => h))
  refine ⟨ho,names hd,W,g,hs.preimage (show Continuous m by fun_prop),names hw,names hg.graph,?_,?_,?_⟩
  · intro z hz
    have h : AnalyticAt ℝ m z := analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
    exact (analyticAt_snd.comp analyticAt_snd).sub ((hl (m z) hz).2.comp h)
  · exact fun z _ => (hasDerivAt_id' z.2.2).sub_const (v (m z))
  · intro x y
    change Reaches D f x y ↔ (x,y.1) ∈ S ∧ y.2-v (x,y.1) = 0
    rw [sub_eq_zero,eq_comm]
    exact hi (x,y.1) y.2

end Speissegger.Fixed
