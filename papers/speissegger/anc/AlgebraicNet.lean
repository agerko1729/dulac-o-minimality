module

public import AlgebraicIntervals
public import OrdersSource
public import GlobalLayers

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Orders (Defined pure Map pure_interpretation)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {S : Set (A × ℝ)}

/-- Use the larger structure only for bounds, then index the entries by
order in the real field alone. -/
theorem bound (hs : Defined pure S) (hf : ∀ a, (fibre S a).Finite) :
    ∃ n : ℕ, ∀ a, (fibre S a).ncard ≤ n := by
  obtain ⟨n,hn⟩ := COne.finite_bound source_tests (hs.source pure_interpretation) hf
  refine ⟨n,fun a => ?_⟩
  have h : (fibre S a).encard ≤ n := hn a
  rw [(hf a).encard_eq_coe] at h
  exact_mod_cast h

theorem enumerate (hs : Defined pure S) (hf : ∀ a, (fibre S a).Finite) :
    ∃ (n : ℕ) (f : Fin n → A → ℝ), (∀ i, Map pure (f i)) ∧ ∀ a x, (a,x) ∈ S → ∃ i, f i a = x := by
  obtain ⟨n,hn⟩ := bound hs hf
  have h (i : Fin n) := as_function (row_named hs hf i.val) (row_unique hf i.val)
  choose f hdn he using h
  refine ⟨n,f,hdn,fun a x hx => ?_⟩
  let i : Fin n := ⟨rank (fibre S a) x,(rank_lt (hf a) hx).trans_le (hn a)⟩
  exact ⟨i,he i a x ⟨hx,rfl⟩⟩

theorem intervals (hs : Defined pure S) (ho : ∀ a, IsOpen (fibre S a)) :
    ∃ (n : ℕ) (I : Fin n → Set (A × ℝ)),
      (∀ i, Defined pure (I i) ∧ I i ⊆ S ∧ ∀ a, IsOpen (fibre (I i) a) ∧ (fibre (I i) a).OrdConnected) ∧
      ∀ p ∈ S, ∃ i, p ∈ I i := by
  have hf (a : A) : (cuts (fibre S a)).Finite :=
    COne.finite_rim source_tests (hs.compl.source pure_interpretation) a
  obtain ⟨n,hn⟩ := bound (cut_named hs) hf
  refine ⟨n+1,fun i => {w | w.2 ∈ band (fibre S w.1) i.val},fun i => ?_,?_⟩
  · exact ⟨band_named hs hf i.val,fun _ h => h.1,fun a => ⟨band_open (ho a) _,band_interval (ho a) (hf a) _⟩⟩
  rintro ⟨a,x⟩ hx
  exact ⟨⟨_,Nat.lt_succ_of_le ((rank_le (hf a) x).trans (hn a))⟩,hx,rfl⟩

structure Net (X : A × Plane → Plane) (D : Set (A × Plane)) where
  Index : Type
  [finite : Finite Index]
  W : Index → Set (A × Plane)
  named : ∀ i, Defined pure (W i)
  transverse : ∀ i a, Cycles.Section (fun z => X (a,z)) (fibre (W i) a)
  covers : ∀ w ∈ D, ∃ i, w ∈ W i

attribute [instance] Net.finite

variable {X : A × Plane → Plane} {D : Set (A × Plane)}

omit [FiniteDimensional ℝ A] in
theorem collect {ι : Type} [Finite ι] {U : ι → Set (A × Plane)} (h : ∀ i, Nonempty (Net X (U i)))
    (hh : ∀ p ∈ D, ∃ i, p ∈ U i) : Nonempty (Net X D) := by
  let K i := Classical.choice (h i)
  let _ (i) := (K i).finite
  refine ⟨⟨Σ i, (K i).Index,fun j => (K j.1).W j.2,fun j => (K j.1).named j.2,
    fun j => (K j.1).transverse j.2,fun w hw => ?_⟩⟩
  obtain ⟨i,hi⟩ := hh w hw
  obtain ⟨j,hj⟩ := (K i).covers w hi
  exact ⟨⟨i,j⟩,hj⟩

def sheet (f : A × ℝ → ℝ) (I : Set (A × ℝ)) : Set (A × Plane) :=
  {p | (p.1,p.2.1) ∈ I ∧ f (p.1,p.2.1) = p.2.2}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem sheet_eq (f : A × ℝ → ℝ) (I : Set (A × ℝ)) (a : A) :
    fibre (sheet f I) a = (fun t => (t,f (a,t))) '' fibre I a := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨x,hx,Prod.ext rfl he⟩
  rintro ⟨t,ht,he⟩
  have hx : t = x := congrArg Prod.fst he
  subst t
  exact ⟨ht,congrArg Prod.snd he⟩

theorem sheets {f : A × ℝ → ℝ} (hf : Map pure f) (hs : Defined pure S) (ho : ∀ a, IsOpen (fibre S a))
    (ht : ∀ a (I : Set ℝ), I ⊆ fibre S a → IsOpen I → I.OrdConnected →
      Cycles.Section (fun z => X (a,z)) ((fun t => (t,f (a,t))) '' I)) :
    Nonempty (Net X (sheet f S)) := by
  obtain ⟨n,I,hi,hcov⟩ := intervals hs ho
  refine ⟨⟨Fin n,fun i => sheet f (I i),fun i => ?_,fun i a => ?_,?_⟩⟩
  · let p := Map.var (L := pure) (X := A × Plane)
    let q := p.fst.pair p.snd.fst
    exact (q.test (hi i).1).inter ((q.map hf).eq p.snd.snd)
  · rw [sheet_eq]
    exact ht a _ (fun _ h => (hi i).2.1 h) ((hi i).2.2 a).1 ((hi i).2.2 a).2
  rintro ⟨a,x,y⟩ ⟨hx,hy⟩
  obtain ⟨i,hi⟩ := hcov (a,x) hx
  exact ⟨i,hi,hy⟩

end Speissegger.AlgebraicSections
