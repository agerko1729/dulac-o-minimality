module

public import PeriodCycles.Retraction

@[expose] public section

/-!
# Relative closedness on a union of open faces

The smaller face is reached as a limit on the segment
between two comparable vertices. Only faces that have
been retained in the ambient union are tested.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set unitInterval

namespace Transport

namespace Flags

open scoped Classical

variable {V : Type} [Fintype V] [PartialOrder V] {D E : Set V}

theorem compact_core (D : Set V) : IsCompact (core D) := by
  have h : core D = std V ∩
      ((⋂ i, ⋂ j, ⋂ (_ : ¬ (i ≤ j ∨ j ≤ i)), {x | x i = 0} ∪ {x | x j = 0}) ∩
        ⋂ i ∉ D, {x | x i = 0}) := by
    ext x
    simp only [core,Ordered,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_union]
    grind
  have hz (i : V) : IsClosed {x : Vector V | x i = 0} :=
    isClosed_eq (continuous_apply _) continuous_const
  rw [h]
  refine (compact_std _).inter_right (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => (hz i).union (hz j)
  · exact isClosed_iInter fun i => isClosed_iInter fun _ => hz i

def vertex (i : V) : Vector V := fun j => if j=i then 1 else 0

omit [PartialOrder V] in
theorem vertex_std (i : V) : vertex i ∈ std V := by
  classical
  exact ⟨fun j => by unfold vertex; split <;> norm_num,by simp [vertex]⟩

theorem vertex_inside (i : V) (D : Set V) : vertex i ∈ inside D ↔ i ∈ D := by
  classical
  have h (j : V) : vertex i j ≠ 0 ↔ j = i := by simp [vertex]
  constructor
  · rintro ⟨_,_,j,hj,hm⟩
    rwa [(h _).mp hm.1] at hj
  · intro hi
    exact ⟨vertex_std i,fun j k hj hk => .inl (((h _).mp hj).trans ((h _).mp hk).symm).le,
      i,hi,(h _).mpr rfl,fun _ hj => ((h _).mp hj).le⟩

theorem segment_mem {i j : V} (hij : i ≤ j) (hj : j ∈ E) (t : I) (ht : 0 < (t : ℝ)) :
    mix t (vertex i) (vertex j) ∈ inside E := by
  classical
  have hp (k : V) (hk : mix t (vertex i) (vertex j) k ≠ 0) : k = i ∨ k = j := by
    by_contra! h
    exact hk (by simp [mix,vertex,h.1,h.2])
  refine ⟨mix_mem _ (vertex_std i) (vertex_std j),?_,j,hj,?_,?_⟩
  · intro k l hk hl
    rcases hp k hk with rfl | rfl <;> rcases hp l hl with rfl | rfl <;> grind
  · by_cases h : j=i <;> simp [mix,vertex,h,ht.ne']
  · intro k hk
    exact (hp k hk).elim (fun h => h.le.trans hij) (fun h => h.le)

theorem vertex_closure {i j : V} (hij : i ≤ j) (hj : j ∈ E) : vertex i ∈ closure (inside E) := by
  let f (t : ℝ) := (1-t) • vertex i + t • vertex j
  have hf : Continuous f := (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)
  have h : MapsTo f (Ioc 0 1) (inside E) :=
    fun t ht => segment_mem hij hj ⟨t,ht.1.le,ht.2⟩ ht.1
  have hz : (0 : ℝ) ∈ closure (Ioc 0 1) := by rw [closure_Ioc zero_ne_one]; simp
  simpa only [f,sub_zero,one_smul,zero_smul,add_zero] using h.closure hf hz

theorem lower_of_closed (h : closure (inside E) ∩ inside D ⊆ inside E) : Lower D E :=
  fun i hi _ hj hij => (vertex_inside i E).mp (h ⟨vertex_closure hij hj,(vertex_inside _ D).mpr hi⟩)

/-- The finite core computes the actual relative singular
homology of the union of faces. -/
theorem closed_core_iso (h : closure (inside E) ∩ inside D ⊆ inside E) (n : ℕ) :
    IsIso ((singular n).map (inclusion D E)) :=
  (retractIso (lower_of_closed h) n).isIso_hom

end Flags

end Transport

end SharpPeriods.Cycles
