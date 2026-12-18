module

public import GlobalGraphs
public import Speissegger.LocalCycles

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open CycleQuestion (Orbit LimitCycle IsolatedFixed sectionImage transition Detects)
open FamilyQuestion (expanded names)
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {n : Space} {W : Set (A × Plane)} {U : Set (ℝ → ℝ)}
  {R : Set ((B × A) × Space)}

theorem projected_regular (h : COne.Spherical.ProjectedData V) (a : A) (n : Space) (hn : n ∈ sphere) :
    COne.Regular (Sphere.chartField n (fun z => V (a,z))) := by
  rw [← SphereCycles.System.eq (V := V) (mem_univ a) hn]
  exact h.regular (a,n)

/-- Uniqueness is in physical time up to the first hit, even when the
trajectory goes through the pole of the section coordinates. -/
theorem unique_return (h : COne.Spherical.ProjectedData V) (hn : n ∈ sphere)
    (b : B) (a : A) (u v w : ℝ) (hp : InjOn Prod.fst (fibre W a))
    (hv : ((b,a),u,v) ∈ LocalCycles.graph V sphere sphere (fromChart n) W R)
    (hw : ((b,a),u,w) ∈ LocalCycles.graph V sphere sphere (fromChart n) W R) : v = w := by
  obtain ⟨x,y,hx,hy,hu,he,T,η,⟨hT,hd,hr,hi,hg⟩,h₀,h₁,_⟩ := hv
  obtain ⟨q,z,hq,hz,hq',he',t,γ,⟨ht,hk,hj,hl,hm⟩,k₀,k₁,_⟩ := hw
  have hjx : q = x := hp hq hx (hq'.trans hu.symm)
  subst q
  let H := sphere \ (fromChart n '' fibre W a)
  have hη : Sphere.Segment (fun z => V (a,z)) H η 0 T := ⟨hT,hd,hr,hi,hg⟩
  have hγ : Sphere.Segment (fun z => V (a,z)) H γ 0 t := ⟨ht,hk,hj,hl,hm⟩
  have hh := COne.Spherical.agree_until (h.tangent a) (projected_regular h a) hη hγ (h₀.trans k₀.symm)
    (right_mem_Icc.mpr (le_min hT.le ht.le))
  rcases lt_trichotomy T t with hh' | rfl | hh'
  · rw [min_eq_left hh'.le,h₁] at hh
    exact ((hl T ⟨hT,hh'⟩).2 ⟨y,hy,hh⟩).elim
  · rw [min_self,h₁,k₁] at hh
    exact he.symm.trans ((congrArg Prod.fst (SphereCycles.paint_injective hn hh)).trans he')
  rw [min_eq_right hh'.le,k₁] at hh
  exact ((hi t ⟨ht,hh'⟩).2 ⟨z,hz,hh.symm⟩).elim

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem global_fixed_orbit (b : B) (a : A) (u : ℝ) (hp : InjOn Prod.fst (fibre W a))
    (hv : ((b,a),u,u) ∈ LocalCycles.graph V sphere sphere (fromChart n) W R) :
    ∃ x, (a,x) ∈ W ∧ x.1 = u ∧ ∃ C, Orbit sphere (fun z => V (a,z)) C ∧
      C ⊆ fibre R (b,a) ∧ fromChart n x ∈ C := by
  obtain ⟨x,y,hx,hy,hu,he,T,η,⟨hT,hd,hr,hi,hg⟩,h₀,h₁,hH⟩ := hv
  have hjx : y = x := hp hy hx (he.trans hu.symm)
  subst y
  have hs : SphereCycles.Circuit (fun z => V (a,z)) (fromChart n x) η T :=
    ⟨⟨hT,hd,hr,fun t h he => (hi t h).2 ⟨x,hx,he.symm⟩,hg⟩,h₀,h₁⟩
  exact ⟨x,hx,hu,_,hs.orbit,hH.image_subset,0,left_mem_Icc.mpr hT.le,h₀⟩

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem chart_into_whole : LocalCycles.graph V sphere (sphere \ {pole n}) (fromChart n) W R ⊆
    LocalCycles.graph V sphere sphere (fromChart n) W R := by
  rintro ⟨⟨b,a⟩,u,v⟩ ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,hd,hr,hi,hg⟩,h₀,h₁,hH⟩
  exact ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,hd,hr,fun t h => ⟨(hi t h).1.1,(hi t h).2⟩,hg⟩,h₀,h₁,hH⟩

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem full_iff (a : A) (u v : ℝ) : (a,u,v) ∈ transition V sphere sphere (fromChart n) W ↔
    (((0:ℝ),a),u,v) ∈ LocalCycles.graph V sphere sphere (fromChart n) W univ := by
  constructor
  · rintro ⟨x,y,hx,hy,hu,hv,T,η,hs,h₀,h₁⟩
    exact ⟨x,y,hx,hy,hu,hv,T,η,hs,h₀,h₁,fun _ _ => mem_univ _⟩
  rintro ⟨x,y,hx,hy,hu,hv,T,η,hs,h₀,h₁,_⟩
  exact ⟨x,y,hx,hy,hu,hv,T,η,hs,h₀,h₁⟩

theorem detect (hL : Interprets sourceAtoms (expanded U)) (hw : Definable sourceAtoms W)
    (ht : ∀ a, Cycles.Section (chartVelocity n (fun z => V (a,z))) (fibre W a))
    (ho : ∀ a C, Orbit sphere (fun z => V (a,z)) C → (C ∩ sectionImage (fromChart n) W a).Subsingleton)
    (hs : LocalCycles.Tests (expanded U) V sphere sphere (fromChart n) W) :
    Detects (expanded U) V sphere sphere (fromChart n) (fun a => chartVelocity n (fun z => V (a,z))) W := by
  have hf : Names (expanded U) (univ : Set ((ℝ × A) × Space)) := names .full
  obtain ⟨hg,hu,hp,hi⟩ := hs ℝ univ hf.given
  let q := DefMap.var (T := sourceAtoms) (X := A × ℝ × ℝ)
  have hd : Definable sourceAtoms (transition V sphere sphere (fromChart n) W) := by
    convert (((DefMap.const (0:ℝ)).pair q.fst).pair q.snd).test (hg.given.definable hL) using 1
    exact Set.ext fun ⟨a,u,v⟩ => full_iff a u v
  refine ⟨names hw,names hd,ht,fun a u v w hv hw => hu 0 a u v w ((full_iff a u v).mp hv)
    ((full_iff a u w).mp hw),fun a C hc _ => ho a C hc,?_,?_⟩
  · intro a u
    rw [full_iff,hp]
    simp only [show fibre univ ((0:ℝ),a) = (univ:Set Space) from rfl,subset_univ,true_and]
  intro a u
  have he := hi (0:ℝ) a ⟨univ,isOpen_univ,rfl⟩ u
  simpa only [IsolatedFixed,full_iff,show fibre univ ((0:ℝ),a) = (univ:Set Space) from rfl,
    subset_univ,true_and] using he

end Speissegger.GlobalSections
