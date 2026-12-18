module

public import GlobalQuestion
public import Speissegger.LocalCycles

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Hilbert16 Hilbert16.Interior.Bridge
open CycleQuestion (Orbit)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {n : Space} {W : Set (A × Plane)}

/-- Delete the single possible periodic orbit through the omitted pole.
This is a closed set on each phase fibre. -/
def safe (V : A × Space → Space) (n : Space) : Set (A × Plane) :=
  {w | (w.1,pole n,fromChart n w.2) ∉ SphereCycles.pairs V univ}

theorem safe_named (h : SphereCycles.System V univ) (n : Space) : Definable sourceAtoms (safe V n) := by
  let x := DefMap.var (T := sourceAtoms) (X := A × Plane)
  have hf : DefMap sourceAtoms univ (fromChart n) := Sphere.paint_definable (DefMap.const n) DefMap.var
  exact ((x.fst.pair ((DefMap.const (pole n)).pair (x.snd.map hf))).test h.periodic).compl

theorem safe_open (h : SphereCycles.System V univ) (a : A) (n : Space) :
    IsOpen (fibre (safe V n) a) := by
  by_cases hex : ∃ C, SphereCycles.Orbit (fun z => V (a,z)) C ∧ pole n ∈ C
  · obtain ⟨C,hC,hp⟩ := hex
    have he : fibre (safe V n) a = fromChart n ⁻¹' Cᶜ := by
      ext y
      constructor
      · exact fun hy hm => hy ⟨mem_univ a,C,hC,hp,hm⟩
      rintro hy ⟨_,D,hD,hd,hm⟩
      exact hy (hD.unique hC ⟨_,hd,hp⟩ (h.regular (mem_univ a)) ▸ hm)
    rw [he]
    exact hC.1.isCompact.isClosed.isOpen_compl.preimage (SphereCycles.paint_continuous n)
  have he : fibre (safe V n) a = univ := by
    apply Set.eq_univ_of_forall
    rintro x ⟨_,C,hC,hp,_⟩
    exact hex ⟨C,hC,hp⟩
  rw [he]
  exact isOpen_univ

theorem safe_cover (h : SphereCycles.System V univ) {a : A} {C : Set Space}
    (hc : SphereCycles.Orbit (fun z => V (a,z)) C) (hp : pole n ∉ C) {x : Plane}
    (hx : fromChart n x ∈ C) : (a,x) ∈ safe V n := by
  rintro ⟨_,D,hD,ht,hm⟩
  exact hp (hD.unique hc ⟨_,hm,hx⟩ (h.regular (mem_univ a)) ▸ ht)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem avoids {a : A} {C : Set Space}
    (hc : Orbit sphere (fun z => V (a,z)) C) (hs : W ⊆ safe V n) {x : Plane}
    (hx : (a,x) ∈ W) (hm : fromChart n x ∈ C) : C ⊆ sphere \ {pole n} :=
  fun _ hy => ⟨hc.2 hy,fun he => hs hx ⟨mem_univ a,C,CycleQuestion.sphere_orbit.mp hc,he ▸ hy,hm⟩⟩

/-- Use the moving open set before enumerating the connected components
of the transverse jet layers. Adapted from Cycles.global_sections. -/
theorem layers {X : A × Plane → Plane} (hX : Cycles.Global X)
    {O : Set (A × Plane)} (ho : Definable sourceAtoms O) (hop : ∀ a, IsOpen (fibre O a)) :
    ∃ (m : ℕ) (W : Fin m → Set (A × Plane)),
      (∀ i, Definable sourceAtoms (W i) ∧ W i ⊆ O ∧
        ∀ a, Cycles.Section (fun z => X (a,z)) (fibre (W i) a)) ∧
      ∀ a C, Dulac.IsPeriodicOrbit (fun z => X (a,z)) C → C ⊆ fibre O a →
        ∃ i, (C ∩ fibre (W i) a).Nonempty := by
  classical
  obtain ⟨d,hd⟩ := Cycles.hits_layer (O := univ) hX.analytic hX.named
  let L (i : Fin d) := O ∩ Cycles.layer X univ i.val
  have hL (i : Fin d) : Definable sourceAtoms (L i) :=
    ho.inter (Cycles.layer_definable .full hX.analytic hX.named i.val)
  have he (i : Fin d) (a : A) : sliceAt (L i) a =
      Cycles.surface (fun z => X (a,z)) (fun z => Recovery.jet X i.val (a,z)) (fibre O a) := by
    ext z
    exact ⟨fun h => ⟨⟨h.1,h.2.1.2⟩,h.2.2⟩,fun h => ⟨h.1.1,⟨mem_univ _,h.1.2⟩,h.2⟩⟩
  let K (i : Fin d) : Pieces sourceAtoms (L i) := Classical.choice (pieces source_tests (hL i))
  let _ (i : Fin d) := (K i).finite
  let J := Σ i : Fin d, (K i).Index
  let _ : Fintype J := Fintype.ofFinite _
  let e := Fintype.equivFin J
  let W (j : J) := Cycles.saturated (K j.1) j.2
  have ht (j : J) : Definable sourceAtoms (W j) ∧ W j ⊆ O ∧
      ∀ a, Cycles.Section (fun z => X (a,z)) (fibre (W j) a) := by
    refine ⟨Cycles.saturation_definable _ (hL _) _,?_,fun a => ?_⟩
    · rintro ⟨a,x⟩ hx
      exact ((Cycles.saturation_cover (K j.1) a x).mpr ⟨j.2,hx⟩).1
    change Cycles.Section _ (sliceAt (Cycles.saturated (K j.1) j.2) a)
    rcases Cycles.saturated_fiber (K j.1) j.2 a with he' | ⟨x,hx,he'⟩
    · rw [he']; exact Cycles.Section.empty
    rw [he',he]
    rw [he] at hx
    exact Cycles.component_section (hop a) (hX.regular a).continuous
      (Recovery.analytic_jet hX.analytic j.1.val a) hx
  refine ⟨_,fun i => W (e.symm i),fun i => ht _,fun a C hc hs => ?_⟩
  obtain ⟨i,x,hx,hl⟩ := hd a C hc (subset_univ _)
  obtain ⟨j,hj⟩ := (Cycles.saturation_cover (K i) a x).mp ⟨hs hx,hl⟩
  refine ⟨e ⟨i,j⟩,x,hx,?_⟩
  change x ∈ fibre (W (e.symm (e ⟨i,j⟩))) a
  rw [e.symm_apply_apply]
  exact hj

end Speissegger.GlobalSections
