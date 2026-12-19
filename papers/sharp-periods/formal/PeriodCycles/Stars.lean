module

public import PeriodCycles.Straight
public import PeriodCycles.ClosedCore
public import PeriodCycles.Blend

@[expose] public section

/-!
# Vertex approximation in a finite complex

Use a maximal coordinate of each point. An open
relation around the diagonal ensures that every chosen
vertex lies in every carrier face of a small simplex.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Transport.Flags

namespace Chains

open scoped Classical

variable {V : Type} [Fintype V] {n : ℕ} {x : Vector V}

def Downward (A : Set (Vector V)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ std V, support y ⊆ support x → y ∈ A

theorem core_downward [PartialOrder V] (D : Set V) : Downward (core D) := by
  intro x hx y hy hs
  have h (i) (hi : y i ≠ 0) : x i ≠ 0 := (mem_support _).mp (hs ((mem_support _).mpr hi))
  exact ⟨hy,fun i j hi hj => hx.2.1 i j (h i hi) (h j hj),fun i hi => hx.2.2 _ (h _ hi)⟩

/-- No nonempty vertex type is assumed. -/
def rounded (x : Vector V) : Vector V :=
  if h : ∃ i, ∀ j, x j ≤ x i then vertex h.choose else 0

theorem has_max (h : x ∈ std V) : ∃ i, ∀ j, x j ≤ x i := by
  have hn : (Finset.univ : Finset V).Nonempty := by
    by_contra! he
    simpa [he] using h.2
  obtain ⟨i,_,hm⟩ := Finset.univ.exists_max_image x hn
  exact ⟨i,fun j => hm j (Finset.mem_univ _)⟩

theorem round_eq (hx : x ∈ std V) : ∃ i, rounded x = vertex i ∧ ∀ j, x j ≤ x i := by
  have h := has_max hx
  exact ⟨h.choose,by rw [rounded,dite_eq_left h],h.choose_spec⟩

theorem round_std (hx : x ∈ std V) : rounded x ∈ std V := by
  obtain ⟨i,he,_⟩ := round_eq hx
  rw [he]
  exact vertex_std _

def near (V : Type) : Set (Vector V × Vector V) :=
  {z | ∀ i, 0 < z.2 i ∨ ∃ j, z.1 i < z.1 j}

theorem near_open (V : Type) [Fintype V] : IsOpen (near V) := by
  unfold near
  simp only [ofPred_forall,ofPred_or,ofPred_exists]
  refine isOpen_iInter_of_finite fun i => IsOpen.union ?_ (isOpen_iUnion fun j => ?_)
  · exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
  · exact isOpen_lt ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_fst)

theorem near_self (hx : x ∈ std V) : (x,x) ∈ near V := by
  intro i
  by_contra! h
  have he : ∑ j, x j ≤ 0 := Finset.sum_nonpos (fun j _ => (h.2 j).trans h.1)
  rw [hx.2] at he
  exact one_pos.not_ge he

theorem near_round (hx : x ∈ std V) {y : Vector V} (h : (x,y) ∈ near V) :
    support (rounded x) ⊆ support y := by
  obtain ⟨i,he,hm⟩ := round_eq hx
  rcases h i with h | ⟨j,h⟩
  · rw [he]
    intro k hk
    have hk' : k = i := by simpa [vertex] using hk
    exact (mem_support _).mpr (hk' ▸ h.ne')
  · exact False.elim ((hm _).not_gt h)

def admissible (V : Type) [Fintype V] (n : ℕ) : Set (Simp (Vector V) n) :=
  {σ | (∀ x, σ x ∈ std V) ∧ (∀ x y, (σ x,σ y) ∈ near V)}

def carrier (σ : Simp (Vector V) n) : Set (Vector V) :=
  {y | y ∈ std V ∧ ∃ x, support y ⊆ support (σ x)}

theorem carrier_sub {σ : Simp (Vector V) n} {A : Set (Vector V)} (ha : Downward A)
    (h : σ ∈ within A n) : carrier σ ⊆ A := by
  rintro y ⟨hy,x,hx⟩
  exact ha _ (h x) _ hy hx

theorem admissible_face {σ : Simp (Vector V) (n+1)} (h : σ ∈ admissible V (n+1)) (i : Fin (n+2)) :
    face σ i ∈ admissible V n :=
  ⟨fun _ => h.1 _,fun _ _ => h.2 _ _⟩

theorem carrier_face (σ : Simp (Vector V) (n+1)) (i : Fin (n+2)) : carrier (face σ i) ⊆ carrier σ := by
  rintro _ ⟨hy,x,hx⟩
  exact ⟨hy,front i x,hx⟩

theorem carrier_cone {σ : Simp (Vector V) n} (h : σ ∈ admissible V n) (x : Delta n)
    (t : unitInterval) (y : Vector V) (hy : y ∈ carrier σ) : line t (rounded (σ x)) y ∈ carrier σ := by
  obtain ⟨hy,z,hz⟩ := hy
  refine ⟨mix_mem t (round_std (h.1 x)) hy,z,fun i hi => ?_⟩
  by_contra hn
  have ha : i ∉ support (rounded (σ x)) := fun h' => hn (near_round (h.1 x) (h.2 x z) h')
  have hb : i ∉ support y := fun h' => hn (hz h')
  simp only [mem_support,not_not] at ha hb
  simp [space_line,ha,hb] at hi

end Chains

end SharpPeriods.Cycles
