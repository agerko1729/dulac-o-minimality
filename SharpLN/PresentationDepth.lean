module

public import SharpLN.Filtration

@[expose] public section

/-!
# Collapsing Boolean operations at bounded depth (§9.2)

Degree-zero leaves have constant membership. The remaining operands
of each Boolean block number at most the total degree. The potential
`2 * F - n` strictly increases along projections and cylinders and
never decreases along a branch. Each such increase pays for one
coordinate operation and one Boolean block.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

variable {n m i j F D : ℕ}

/-- The truth table can be arbitrary. Its length is irrelevant. -/
def Depends (X : Set (RealSpace n)) (l : List (Set (RealSpace n))) : Prop :=
  ∀ x y, (∀ Y ∈ l, x ∈ Y ↔ y ∈ Y) → (x ∈ X ↔ y ∈ X)

/-- One cylinder or one projection, in the permitted positions. -/
inductive Coord : {n m : ℕ} → Set (RealSpace n) → Set (RealSpace m) → Prop
  | first {n : ℕ} (X : Set (RealSpace n)) : Coord X (Fin.tail ⁻¹' X)
  | last {n : ℕ} (X : Set (RealSpace n)) : Coord X (Fin.init ⁻¹' X)
  | project {n : ℕ} (X : Set (RealSpace (n+1))) : Coord X (Fin.init '' X)

/-- Derivation using bounded-arity coordinate operations and whole
Boolean blocks. Each individual leaf costs at most `(F,D)`. -/
inductive Layer (A : Assignment) (F D : ℕ) : ℕ → (n : ℕ) → Set (RealSpace n) → Prop
  | atom {n k d : ℕ} {X : Set (RealSpace n)} :
      A n X k d → k ≤ F → d ≤ D → Layer A F D 0 n X
  | poly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
      n ≤ F → p.totalDegree ≤ D → Layer A F D 0 n (zeros p)
  | later {i j n : ℕ} {X : Set (RealSpace n)} :
      Layer A F D i n X → i ≤ j → Layer A F D j n X
  | boolean {i n : ℕ} {X : Set (RealSpace n)} (l : List (Set (RealSpace n))) :
      n ≤ F → l.length ≤ D → Depends X l → (∀ Y ∈ l, Layer A F D i n Y) →
      Layer A F D (i+1) n X
  | coord {i n m : ℕ} {X : Set (RealSpace n)} {Y : Set (RealSpace m)} :
      n ≤ F → m ≤ F → Coord X Y → Layer A F D i n X → Layer A F D (i+1) m Y

variable {A : Assignment}

/-- The current Boolean block is kept open to permit more Boolean
operations without further cost in the layer index. -/
def Block (A : Assignment) (F D i d : ℕ) (X : Set (RealSpace n)) : Prop :=
  ∃ l : List (Set (RealSpace n)), l.length ≤ d ∧ Depends X l ∧ ∀ Y ∈ l, Layer A F D i n Y

namespace Block

variable {d f : ℕ} {X Y : Set (RealSpace n)}

theorem constant (h : ∀ x y, x ∈ X ↔ y ∈ X) : Block A F D i d X :=
  ⟨[], Nat.zero_le _, fun x y _ => h x y, by simp⟩

theorem single (h : Layer A F D i n X) (hd : 0 < d) : Block A F D i d X :=
  ⟨[X], hd, fun _ _ hc => hc X (by simp), by simpa using h⟩

theorem mono (h : Block A F D i d X) (hi : i ≤ j) (hd : d ≤ f) : Block A F D j f X := by
  obtain ⟨l, hl, he, hY⟩ := h
  exact ⟨l, hl.trans hd, he, fun Y hy => (hY Y hy).later hi⟩

theorem close (h : Block A F D i d X) (hn : n ≤ F) (hd : d ≤ D) :
    Layer A F D (i+1) n X := by
  obtain ⟨l, hl, he, hY⟩ := h
  exact .boolean l hn (hl.trans hd) he hY

theorem compl (h : Block A F D i d X) : Block A F D i d Xᶜ := by
  obtain ⟨l, hl, he, hY⟩ := h
  exact ⟨l, hl, fun x y hc => not_congr (he x y hc), hY⟩

theorem binary (h : Block A F D i d X) (h' : Block A F D i f Y) (Z : Set (RealSpace n))
    (hz : ∀ x y, (x ∈ X ↔ y ∈ X) → (x ∈ Y ↔ y ∈ Y) → (x ∈ Z ↔ y ∈ Z)) :
    Block A F D i (d+f) Z := by
  obtain ⟨l, hl, he, hL⟩ := h
  obtain ⟨r, hr, hf, hR⟩ := h'
  refine ⟨l ++ r, by simpa only [List.length_append] using Nat.add_le_add hl hr, ?_, ?_⟩
  · intro x y hc
    exact hz x y (he x y (fun t ht => hc t (List.mem_append_left _ ht)))
      (hf x y (fun t ht => hc t (List.mem_append_right _ ht)))
  · intro t ht
    exact (List.mem_append.mp ht).elim (hL t) (hR t)

theorem coord (h : Block A F D i d X) {Z : Set (RealSpace m)} (hc : Coord X Z)
    (hn : n ≤ F) (hm : m ≤ F) (hd : d ≤ D) : Block A F D (i+2) d Z := by
  by_cases hp : 0 < d
  · exact single (.coord hn hm hc (h.close hn hd)) hp
  obtain ⟨l, hl, he, _⟩ := h
  have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst l
  have hk (x y) : x ∈ X ↔ y ∈ X := he x y (by simp)
  apply constant
  cases hc with
  | first => exact fun x y => hk (Fin.tail x) (Fin.tail y)
  | last => exact fun x y => hk (Fin.init x) (Fin.init y)
  | project =>
    intro x y
    constructor
    · rintro ⟨u, hu, _⟩
      exact ⟨Fin.snoc y 0, (hk u _).mp hu, Fin.init_snoc _ _⟩
    · rintro ⟨u, hu, _⟩
      exact ⟨Fin.snoc x 0, (hk u _).mp hu, Fin.init_snoc _ _⟩

end Block

/-- With the last Boolean block still open, two layers per unit of
potential suffice. Arity and positivity are needed only at predicate leaves. -/
theorem cost_block (ha : ∀ n X F D, A n X F D → n ≤ F)
    (hp : ∀ n X F D, A n X F D → 0 < D)
    {X : Set (RealSpace n)} (h : Cost A n X F D) {K d : ℕ}
    (hF : F ≤ K) (hD : D ≤ d) :
    Block A K d (2*(2*F-n)) D X := by
  induction h with
  | atom h =>
    exact Block.single ((Layer.atom h hF hD).later (Nat.zero_le _)) (hp _ _ _ _ h)
  | poly p =>
    by_cases hd : 0 < p.totalDegree
    · exact Block.single ((Layer.poly p hF hD).later (Nat.zero_le _)) hd
    · have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hd)
      apply Block.constant
      intro x y
      rw [hc]
      simp [zeros]
  | enlarge h h₁ h₂ ih =>
    exact (ih (h₁.trans hF) (h₂.trans hD)).mono (by omega) h₂
  | compl _ ih => exact (ih hF hD).compl
  | project h ih =>
    have hn := arity_le ha h
    exact ((ih hF hD).coord (.project _) (by omega) (by omega) hD).mono (by omega) le_rfl
  | first h ih =>
    have hn := arity_le ha h
    exact ((ih (by omega) hD).coord (.first _) (by omega) (by omega) hD).mono (by omega) le_rfl
  | last h ih =>
    have hn := arity_le ha h
    exact ((ih (by omega) hD).coord (.last _) (by omega) (by omega) hD).mono (by omega) le_rfl
  | union h₁ h₂ ih₁ ih₂ =>
    exact Block.binary ((ih₁ (by omega) (by omega)).mono (by omega) le_rfl)
      ((ih₂ (by omega) (by omega)).mono (by omega) le_rfl) _ (fun _ _ => or_congr)
  | inter h₁ h₂ ih₁ ih₂ =>
    exact Block.binary ((ih₁ (by omega) (by omega)).mono (by omega) le_rfl)
      ((ih₂ (by omega) (by omega)).mono (by omega) le_rfl) _ (fun _ _ => and_congr)

/-- The bound on depth is independent of the degree, the arity,
and the number of Boolean operations in the original expression. -/
theorem cost_layer (ha : ∀ n X F D, A n X F D → n ≤ F)
    (hp : ∀ n X F D, A n X F D → 0 < D)
    {X : Set (RealSpace n)} (h : Cost A n X F D) :
    Layer A F D (4*F+1) n X :=
  ((cost_block ha hp h le_rfl le_rfl).close (arity_le ha h) le_rfl).later (by omega)

end SharpLN.Presentation
