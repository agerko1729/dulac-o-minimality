module
public import StrataBase

/-! # Refining each vertical fibre at changes of incidence -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

open FamilyQuestion (fibre)
variable {x : ℝ} {E I : Set ℝ} {S : Set (Set Plane)} {H D : Set Plane} {V : Plane → Plane}
  {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]

def verticals (x : ℝ) (E : Set ℝ) : Set (Set Plane) :=
  (fun y => {(x,y)}) '' E ∪ (fun I => {x} ×ˢ I) '' intervals E

theorem vertical_finite (h : E.Finite) : (verticals x E).Finite :=
  (h.image _).union ((intervals_finite h).image _)

theorem vertical_cover (x y : ℝ) (E : Set ℝ) : ∃ H ∈ verticals x E, (x,y) ∈ H := by
  by_cases h : y ∈ E
  · exact ⟨_,.inl ⟨y,h,rfl⟩,rfl⟩
  obtain ⟨I,hi,hy⟩ := intervals_cover h
  exact ⟨_,.inr ⟨I,hi,rfl⟩,rfl,hy⟩

theorem vertical_nonempty (h : H ∈ verticals x E) : H.Nonempty := by
  rcases h with ⟨y,_,rfl⟩ | ⟨I,hi,rfl⟩
  · exact ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := hi.1
  exact ⟨(x,y),rfl,hy⟩

theorem vertical_fst (h : H ∈ verticals x E) {z : Plane} (hz : z ∈ H) : z.1 = x := by
  rcases h with ⟨y,_,rfl⟩ | ⟨I,_,rfl⟩
  · exact congrArg Prod.fst hz
  exact hz.1

theorem vertical_projection (h : H ∈ verticals x E) : Prod.fst '' H = {x} := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact vertical_fst h hz
  obtain ⟨z,hz⟩ := vertical_nonempty h
  exact singleton_subset_iff.mpr ⟨z,hz,vertical_fst h hz⟩

theorem vertical_unique (h : H ∈ verticals x E) (k : D ∈ verticals x E)
    {z : Plane} (hz : z ∈ H) (hk : z ∈ D) : H = D := by
  rcases h with ⟨p,hp,rfl⟩ | ⟨I,hI,rfl⟩ <;> rcases k with ⟨q,hq,rfl⟩ | ⟨J,hJ,rfl⟩
  · exact congrArg (fun z => ({z} : Set Plane)) (hz.symm.trans hk)
  · subst z; exact (intervals_sub hJ hk.2 hp).elim
  · subst z; exact (intervals_sub hI hz.2 hq).elim
  rw [intervals_unique hI hJ hz.2 hk.2]

theorem vertical_incident (he : E.Finite) : Incident (verticals x E) := by
  rintro H h D k ⟨p,hp,hp'⟩
  rcases k with ⟨y,_,rfl⟩ | ⟨I,hi,rfl⟩
  · subst p
    exact singleton_subset_iff.mpr hp'
  rcases h with ⟨y,hy,rfl⟩ | ⟨J,hj,rfl⟩
  · rw [closure_singleton] at hp'
    subst p
    exact (intervals_sub hi hp.2 hy).elim
  have ht : p.2 ∈ closure J := (show MapsTo Prod.snd ({x} ×ˢ J) J from fun _ h => h.2).closure
    continuous_snd hp'
  rw [intervals_touch he hi hj hp.2 ht]
  exact subset_closure

def SmoothVertical (L : FirstOrder.Language.{0,0}) [L.Structure ℝ]
    (V : Plane → Plane) (S : Set (Set Plane)) (x : ℝ) (E : Set ℝ) :=
  E.Finite ∧ ∀ H ∈ verticals x E,
    Defined L H ∧ (∃ b, Shape V H b) ∧ ∀ D ∈ S, agreesOn H D

theorem vertical_build (ht : Tame L) (hv : Orders.Map L V) (hs : S.Finite)
    (hn : ∀ H ∈ S, Defined L H) (x : ℝ) : ∃ E, SmoothVertical L V S x E := by
  let U := {y | (V (x,y)).1 ≠ 0}
  let A := insert U ((fun H => fibre H x) '' S)
  have hA : ∀ I ∈ A, Defined L I := by
    rintro _ (rfl | ⟨H,hH,rfl⟩)
    · exact ((((Orders.Map.const x).pair Orders.Map.var).map hv).fst.test .origin).compl
    exact (hn _ hH).fibre x
  obtain ⟨E,he,h⟩ := select_cuts ht ((hs.image _).insert U) hA finite_empty (by simp)
  refine ⟨E,he,?_⟩
  rintro H (⟨y,_,rfl⟩ | ⟨I,hi,rfl⟩)
  · exact ⟨.singleton _,⟨true,.point _⟩,fun _ _ _ hp _ hq k => (hp.trans hq.symm) ▸ k⟩
  have hg := (h I hi).1
  obtain ⟨b,hb⟩ := flag (hg U (mem_insert _ _))
  let p := Orders.Map.var (L := L) (X := Plane)
  refine ⟨(p.fst.test (.singleton x)).inter (p.snd.test (intervals_named he hi)),
    ⟨b,.vertical _ (intervals_open he hi) hb⟩,?_⟩
  rintro D hD ⟨_,y⟩ ⟨rfl,hy⟩ ⟨_,z⟩ ⟨rfl,hz⟩ hy'
  exact hg _ (mem_insert_of_mem _ ⟨D,hD,rfl⟩) _ hy _ hz hy'

end Speissegger.Strata
