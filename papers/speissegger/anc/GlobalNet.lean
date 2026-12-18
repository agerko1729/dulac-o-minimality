module

public import GlobalPieces
public import GlobalRim

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology Hilbert16 Hilbert16.Interior.Bridge
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {O S : Set (A × Plane)}

theorem open_arcs (hv : DefMap sourceAtoms univ V)
    (hV : ∀ a, COne.Regular (fun z => V (a,z))) (ho : Definable sourceAtoms O)
    (hop : ∀ a, IsOpen (fibre O a)) (hs : Definable sourceAtoms S)
    (hn : ∀ z ∈ S, z ∈ O ∧ (V z).1 = 0 ∧ (V z).2 ≠ 0)
    (hf : ∀ p, (sliceAt (COne.heights S) p).Finite) : Nonempty (Covering V O S) := by
  classical
  obtain ⟨B⟩ := COne.bands source_tests hv hs hf
  let I (i : B.Index) (a : A) := sliceAt (B.U i) a
  let P (i : B.Index) (a : A) := COne.path (fun t => B.F i (a,t))
  let W (i : B.Index) := {w : A × Plane | w.2.1 ∈ interior (I i w.1) ∧ B.F i (w.1,w.2.1) = w.2.2}
  have hW (i) : Definable sourceAtoms (W i) := by
    let p := DefMap.var (T := sourceAtoms) (X := A × Plane)
    let q := p.fst.pair p.snd.fst
    exact (q.test (COne.interior_definable (B.defDomain i))).inter (COne.equality (q.map (B.defValue i)) p.snd.snd)
  have hsub (i) : W i ⊆ S := by
    rintro ⟨a,x,y⟩ ⟨hx,hy⟩
    exact (B.cover a x y).mpr ⟨i,(show x ∈ I i a from interior_subset hx),hy⟩
  have hsec (i a) : Transversal (fun z => V (a,z)) (fibre (W i) a) := by
    have he : fibre (W i) a = P i a '' interior (I i a) := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hx,hy⟩; exact ⟨x,hx,Prod.ext rfl hy⟩
      rintro ⟨q,hq,hqp⟩
      have hj : q = x := congrArg Prod.fst hqp
      subst q
      exact ⟨hq,congrArg Prod.snd hqp⟩
    rcases B.shape i a with h | ⟨h,_⟩
    · rw [he,show interior (I i a) = ∅ from by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hs : I i a ⊆ {t} := fun _ hx => h hx (interior_subset ht)
        have hh := interior_mono hs ht
        rw [interior_singleton] at hh
        exact hh,image_empty]
      exact Transversal.empty
    refine ⟨interior (I i a),_,isOpen_interior,h.interval.interior,fun t ht => h.diff t (interior_subset ht),
      h.cont.mono interior_subset,he,fun t ht => ?_⟩
    have hh := (hn _ (hsub i (show (a,t,B.F i (a,t)) ∈ W i from ⟨ht,rfl⟩))).2
    simpa [hh.1] using hh.2
  let D := S \ ⋃ i, W i
  have hd : Definable sourceAtoms D := hs.inter (Definable.finite_iUnion hW).compl
  have hfin (a) : (fibre D a).Finite := by
    have hh (i) : (P i a '' (I i a \ interior (I i a))).Finite :=
      (COne.finite_rim source_tests (B.defDomain i) a).image _
    apply (finite_iUnion hh).subset
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨i,hm,hf⟩ := (B.cover a x y).mp hx
    exact mem_iUnion_of_mem i ⟨x,⟨hm,fun ht => hy (mem_iUnion_of_mem i ⟨ht,hf⟩)⟩,Prod.ext rfl hf⟩
  obtain ⟨K⟩ := finite_heights hv hV ho hop hd (fun z h => ⟨(hn z h.1).1,(hn z h.1).2.2⟩)
    (fun a => (hfin a).image _)
  refine ⟨⟨B.Index ⊕ K.Index,Sum.elim W K.W,?_,?_,?_,fun z hz => ?_⟩⟩
  · rintro (i|i)
    · exact hW i
    exact K.named i
  · rintro (i|i)
    · exact fun _ h => (hn _ (hsub i h)).1
    exact K.inside i
  · rintro (i|i)
    · exact hsec i
    exact K.transverse i
  by_cases hh : z ∈ ⋃ i, W i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact ⟨.inl i,hi⟩
  obtain ⟨i,hi⟩ := K.covers z ⟨hz,hh⟩
  exact ⟨.inr i,hi⟩

/-- Regular periodic orbits meet the finite-height rim of the vertical
velocities. No analyticity of the velocities or bound on jet order is used. -/
theorem smooth_layers (hv : DefMap sourceAtoms univ V)
    (hV : ∀ a, COne.Regular (fun z => V (a,z))) (ho : Definable sourceAtoms O)
    (hop : ∀ a, IsOpen (fibre O a)) :
    ∃ (m : ℕ) (W : Fin m → Set (A × Plane)),
      (∀ i, Definable sourceAtoms (W i) ∧ W i ⊆ O ∧
        ∀ a, Transversal (fun z => V (a,z)) (fibre (W i) a)) ∧
      ∀ a C, Moving (fun z => V (a,z)) C → C ⊆ fibre O a →
        ∃ i, (C ∩ fibre (W i) a).Nonempty := by
  classical
  let H := COne.heights {z : A × Plane | (V z).1 = 0}
  have hh : Definable sourceAtoms H := COne.heights_definable (hv.fst.test .origin)
  let S := {z ∈ O | (V z).1 = 0 ∧ (V z).2 ≠ 0 ∧ z.2.2 ∉ interior (sliceAt H (z.1,z.2.1))}
  have hs : Definable sourceAtoms S := by
    let p := DefMap.var (T := sourceAtoms) (X := A × Plane)
    exact ho.inter ((hv.fst.test .origin).inter ((hv.snd.test .origin).compl.inter
      (((p.fst.pair p.snd.fst).pair p.snd.snd).test (COne.interior_definable hh)).compl))
  have hf (p) : (sliceAt (COne.heights S) p).Finite :=
    (COne.finite_rim source_tests hh p).subset (fun _ h => ⟨h.2.1,h.2.2.2⟩)
  obtain ⟨K⟩ := open_arcs hv hV ho hop hs (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) hf
  let _ := Fintype.ofFinite K.Index
  let e := Fintype.equivFin K.Index
  refine ⟨_,K.W ∘ e.symm,fun i => ⟨K.named _,K.inside _,K.transverse _⟩,fun a C hc hsub => ?_⟩
  obtain ⟨x,hx,hp,hq,hm⟩ := hits_rim (hV a) hc
  obtain ⟨i,hi⟩ := K.covers (a,x) ⟨hsub hx,hp,hq,hm⟩
  refine ⟨e i,x,hx,?_⟩
  rw [Function.comp_apply,e.symm_apply_apply]
  exact hi

end Speissegger.GlobalSections
