module

public import StrataFinite

/-! # Uniform ranks of the vertical sign boundaries -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question Orders
open AlgebraicSections (rank row)
open FamilyQuestion (fibre)

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {ι : Type} [Finite ι]

/-- The additional uniform finiteness used when the parameter space varies. -/
def BoundedFibres (L : FirstOrder.Language.{0,0}) [L.Structure ℝ] : Prop :=
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {S : Set (A × ℝ)}, Defined L S → (∀ a, (fibre S a).Finite) →
      ∃ n : ℕ, ∀ a, (fibre S a).ncard ≤ n

def rims (U : ι → Set (A × ℝ)) : Set (A × ℝ) :=
  {p | ∃ i, p.2 ∈ breaks (fibre (U i) p.1)}

theorem rims_named {U : ι → Set (A × ℝ)} (h : ∀ i, Defined L (U i)) :
    Defined L (rims U) := by
  rw [rims,ofPred_exists]
  exact .finite_iUnion fun i =>
    ((h i).diff (h i).slice_interior).union ((h i).compl.diff (h i).compl.slice_interior)

theorem rims_finite {U : ι → Set (A × ℝ)} (h : ∀ i, Defined L (U i))
    (ht : Tame L) (a : A) : (fibre (rims U) a).Finite := by
  change {x | ∃ i, x ∈ breaks (fibre (U i) a)}.Finite
  rw [ofPred_exists]
  exact finite_iUnion fun i => ht.cuts ((h i).fibre a)

def labels {X : Type} (V : X → Plane) : Bool × Bool → Set X
  | (false,false) => {z | (V z).1 < 0}
  | (false,true) => {z | 0 < (V z).1}
  | (true,false) => {z | (V z).2 < 0}
  | (true,true) => {z | 0 < (V z).2}

omit [FiniteDimensional ℝ A] in
theorem labels_named {V : A → Plane} (hv : Orders.Map L V) :
    ∀ i, Defined L (labels V i)
  | (false,false) => hv.fst.lt (.const 0)
  | (false,true) => (Orders.Map.const 0).lt hv.fst
  | (true,false) => hv.snd.lt (.const 0)
  | (true,true) => (Orders.Map.const 0).lt hv.snd

def atParam {X Y : Type} (V : A × X → Y) (a : A) (x : X) := V (a,x)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem labels_at {X : Type} (V : A × X → Plane) (a : A) (i : Bool × Bool) :
    fibre (labels V i) a = labels (atParam V a) i := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rfl

def assoc (p : (A × ℝ) × ℝ) : A × Plane := (p.1.1,p.1.2,p.2)

theorem assoc_named : Orders.Map L (assoc (A := A)) := by
  let p := Orders.Map.var (L := L) (X := (A × ℝ) × ℝ)
  exact p.fst.fst.pair (p.fst.snd.pair p.snd)

theorem unassoc_named : Orders.Map L (fun p : A × Plane => ((p.1,p.2.1),p.2.2)) := by
  let p := Orders.Map.var (L := L) (X := A × Plane)
  exact (p.fst.pair p.snd.fst).pair p.snd.snd

/-- Taking the infimum of a singleton or the empty set gives a canonical
zero extension. It commutes with specialization of the parameters. -/
def entry (S : Set (A × ℝ)) (i : ℕ) (a : A) := sInf (fibre (row S i) a)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem entry_eq {S : Set (A × ℝ)} (h : ∀ a, (fibre S a).Finite)
    {i : ℕ} {a : A} {y : ℝ} (hy : (a,y) ∈ row S i) : entry S i a = y := by
  rw [entry,(AlgebraicSections.row_unique h i a).eq_singleton_of_mem hy,csInf_singleton]

theorem entry_named {S : Set (A × ℝ)} (hs : Defined L S) (h : ∀ a, (fibre S a).Finite)
    (i : ℕ) : Orders.Map L (entry S i) := by
  have hr := AlgebraicSections.row_named hs h i
  have he : {p : A × ℝ | entry S i p.1 = p.2} =
      row S i ∪ {p | ¬ (fibre (row S i) p.1).Nonempty ∧ p.2 = 0} := by
    ext ⟨a,y⟩
    change entry S i a = y ↔ y ∈ fibre (row S i) a ∨ ¬ (fibre (row S i) a).Nonempty ∧ y = 0
    rcases (fibre (row S i) a).eq_empty_or_nonempty with he | ⟨z,hz⟩
    · simp [entry,he,eq_comm]
    rw [entry_eq h hz,(AlgebraicSections.row_unique h i a).eq_singleton_of_mem hz]
    simp [eq_comm]
  apply Orders.Map.of_relation
  rw [he]
  let p := Orders.Map.var (L := L) (X := A × ℝ)
  have hk : Defined L {w : A × ℝ | w ∈ row S i} := hr
  exact hr.union ((p.fst.test hk.ex).compl.inter (p.snd.test .origin))

def heights {n : ℕ} (F : Fin n → A × ℝ → ℝ) (a : A) :=
  range (fun i => atParam (F i) a)

theorem ranked {V : A × Plane → Plane} (hv : Orders.Map L V)
    (ht : Tame L) (hb : BoundedFibres L)
    (hh : ∀ a, Orders.Map (over (atParam V a)) (atParam V a)) :
    ∃ (n : ℕ) (F : Fin n → A × ℝ → ℝ), (∀ i, Orders.Map L (F i)) ∧
      ∀ a, (∀ f ∈ heights F a, Orders.Map (over (atParam V a)) f) ∧
        ∀ H ∈ range (labels (atParam V a)), ∀ x y, y ∈ breaks (fibre H x) →
          ∃ f ∈ heights F a, f x = y := by
  let S := rims (labels (V ∘ assoc))
  have hn := labels_named (assoc_named.map hv)
  have hs : Defined L S := rims_named hn
  have hf : ∀ w, (fibre S w).Finite := rims_finite hn ht
  obtain ⟨n,h⟩ := hb hs hf
  refine ⟨n,fun i => entry S i,fun i => entry_named hs hf i,fun a => ?_⟩
  let D := rims (labels (atParam V a))
  have he (x) : fibre S (a,x) = fibre D x := by
    have e (i) : fibre (labels (V ∘ assoc) i) (a,x) = fibre (labels (atParam V a) i) x := by
      rcases i with ⟨_ | _, _ | _⟩ <;> rfl
    change {y | ∃ i, y ∈ breaks (fibre (labels (V ∘ assoc) i) (a,x))} = _
    simp only [e]
    rfl
  have hd : ∀ x, (fibre D x).Finite := fun x => (he x) ▸ hf (a,x)
  constructor
  · rintro _ ⟨i,rfl⟩
    have eq : atParam (entry S i) a = entry D i := by
      funext x
      change sInf {y ∈ fibre S (a,x) | rank (fibre S (a,x)) y = i.val} = _
      rw [he]
      rfl
    change Orders.Map _ (atParam (entry S i) a)
    rw [eq]
    exact entry_named (rims_named (labels_named (hh a))) hd i
  rintro _ ⟨j,rfl⟩ x y hy
  have hm : y ∈ fibre S (a,x) := (he x).symm ▸ (show y ∈ fibre D x from ⟨j,hy⟩)
  let i : Fin n := ⟨_,(AlgebraicSections.rank_lt (hf _) hm).trans_le (h _)⟩
  exact ⟨_,mem_range_self i,entry_eq hf ⟨hm,rfl⟩⟩

end Speissegger.Strata.Family
