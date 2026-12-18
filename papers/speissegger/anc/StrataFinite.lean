module
public import StrataLine
public import OrdersTopology

/-! # Finiteness input and finite lists of ordered-field tests -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

open FamilyQuestion (fibre)

structure Tame (L : FirstOrder.Language.{0,0}) [L.Structure ℝ] : Prop where
  cuts : ∀ {S : Set ℝ}, Defined L S → (breaks S).Finite
  heights : ∀ {S : Set Plane}, Defined L S → (∀ x, (fibre S x).Finite) →
    ∃ n : ℕ, ∀ x, (fibre S x).ncard ≤ n
  smooth : ∀ {f : ℝ → ℝ}, Map L f → {x | ¬ DifferentiableAt ℝ f x}.Finite

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]

theorem deriv_named {f : ℝ → ℝ} (hf : Map L f) : Map L (deriv f) := by
  let p := Map.var (L := L) (X := Plane)
  exact ((Map.const (0:ℝ)).pair Map.var).map (p.snd.map hf).dF

theorem enumerate (ht : Tame L) {S : Set Plane} (hs : Defined L S) (hf : ∀ x, (fibre S x).Finite) :
    ∃ F : Set (ℝ → ℝ), F.Finite ∧ (∀ f ∈ F, Map L f) ∧
      ∀ x y, (x,y) ∈ S → ∃ f ∈ F, f x = y := by
  obtain ⟨n,h⟩ := ht.heights hs hf
  choose f hn he using fun i : Fin n => AlgebraicSections.as_function
    (AlgebraicSections.row_named hs hf i) (AlgebraicSections.row_unique hf i)
  refine ⟨range f,finite_range _,by rintro _ ⟨i,rfl⟩; exact hn i,?_⟩
  intro x y hy
  let i : Fin n := ⟨_, (AlgebraicSections.rank_lt (hf x) hy).trans_le (h x)⟩
  exact ⟨f i,mem_range_self i,he i x y ⟨hy,rfl⟩⟩

theorem cut_heights (ht : Tame L) {S : Set (Set Plane)} (hs : S.Finite) (hd : ∀ H ∈ S, Defined L H) :
    ∃ F : Set (ℝ → ℝ), F.Finite ∧ (∀ f ∈ F, Map L f) ∧
      ∀ H ∈ S, ∀ x y, y ∈ breaks (fibre H x) → ∃ f ∈ F, f x = y := by
  let _ := hs.to_subtype
  let D := ⋃ H : S, {z : Plane | z.2 ∈ breaks (fibre H.val z.1)}
  have hi : Defined L D := by
    refine .finite_iUnion fun H => ?_
    have k := hd _ H.property
    exact (k.diff k.slice_interior).union (k.compl.diff k.compl.slice_interior)
  have hm (x) : (fibre D x).Finite := by
    have he : fibre D x = ⋃ H : S, breaks (fibre H.val x) := by ext y; simp [fibre,D]
    rw [he]
    exact finite_iUnion (fun H => ht.cuts ((hd _ H.property).fibre x))
  obtain ⟨F,hf,hm',k⟩ := enumerate ht hi hm
  exact ⟨F,hf,hm',fun H hH x y hy => k x y (mem_iUnion_of_mem (⟨H,hH⟩ : S) hy)⟩

def agreesOn {E : Type} (I S : Set E) := ∀ x ∈ I, ∀ y ∈ I, x ∈ S → y ∈ S

theorem select_cuts (ht : Tame L) {S : Set (Set ℝ)} (hs : S.Finite) (hd : ∀ H ∈ S, Defined L H)
    {F : Set (ℝ → ℝ)} (hf : F.Finite) (hm : ∀ f ∈ F, Map L f) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ I ∈ intervals E, (∀ H ∈ S, agreesOn I H) ∧
      ∀ f ∈ F, COne f I := by
  let _ := hs.to_subtype
  let _ := hf.to_subtype
  let U := ⋃ H : S, breaks H.val
  let R := fun f : F => {x | ¬ DifferentiableAt ℝ f.val x} ∪ {x | ¬ DifferentiableAt ℝ (deriv f.val) x}
  let E := U ∪ ⋃ f, R f
  have he : E.Finite := by
    have h (f : F) := hm f.val f.property
    exact (finite_iUnion (fun H : S => ht.cuts (hd _ H.property))).union
      (finite_iUnion fun f => (ht.smooth (h f)).union (ht.smooth (deriv_named (h f))))
  refine ⟨E,he,fun I hi => ⟨?_,?_⟩⟩
  · intro H hH x hx y hy h
    exact agrees (intervals_open he hi).2.1
      (fun z hz hz' => intervals_sub hi hz (.inl (mem_iUnion_of_mem (⟨H,hH⟩ : S) hz'))) hx hy h
  intro f h
  have hs' (x) (hx : x ∈ I) : x ∉ R ⟨f,h⟩ :=
    fun k => intervals_sub hi hx (.inr (mem_iUnion_of_mem (⟨f,h⟩ : F) k))
  exact ⟨fun x hx => not_not.mp (fun k => hs' x hx (.inl k)),
    fun x hx => (show DifferentiableAt ℝ (deriv f) x from
      not_not.mp (fun k => hs' x hx (.inr k))).continuousAt.continuousWithinAt⟩

end Speissegger.Strata
