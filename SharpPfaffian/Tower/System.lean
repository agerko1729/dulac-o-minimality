module

public import SharpPfaffian.Tower.Bounds
public import SharpPfaffian.Geometry.Scalar

@[expose] public section

/-!
# Construction and inclusions of the scalar tower

Every step retains all costs of the preceding stage. Exact
retention will also allow us to move a family of formulas into
one stage depending only on its common format.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Triangular

variable {L A : Assignment} {H J : ℕ → ℕ}

theorem Sharp.raise (h : Sharp L A H) (hj : Monotone J) (hh : ∀ F, H F ≤ J F) :
    Sharp L A J := by
  refine ⟨hj, h.arity, h.zero, h.generators, h.conservative, ?_⟩
  intro n N F D X hn hx
  obtain ⟨m, hm, P, hp⟩ := h.cells n N F D X hn hx
  exact ⟨m, hm.trans (Nat.pow_le_pow_right (by omega) (hh F)), P,
    fun i => (hp i).enlarge (hh F) (Nat.pow_le_pow_right (by omega) (hh F))⟩

theorem Sharp.self (h : Sharp L A H) : Sharp A A H :=
  ⟨h.mono, h.arity, h.zero, fun _ _ _ _ hy => Cost.atom hy,
    fun _ _ _ _ hy => ⟨_, _, Cost.atom hy⟩, h.cells⟩

namespace Tower

def Raised (A : Assignment) := adjoin A (ScalarGraphs A)

def Universal (C : StageRate) :=
  ∀ L A H, Sharp L A H →
    ∃ B, Sharp (Raised A) B (fun F => C.exponent F (H (C.query F)))

/-- A sequence with jointly primitive-recursive cell rates. The
filtration at stage j is `Cost (atom j)`. -/
structure System (A : Assignment) where
  atom : ℕ → Assignment
  rate : ℕ → ℕ → ℕ
  pr : Primrec₂ rate
  mono : ∀ {i j F K}, i ≤ j → F ≤ K → rate i F ≤ rate j K
  start : atom 0 = A
  sharp : ∀ j, Sharp (atom j) (atom j) (rate j)
  extend : ∀ j, Sharp (Raised (atom j)) (atom (j+1)) (rate (j+1))

theorem exists_system {C : StageRate} (hu : Universal C)
    (h : Sharp L A H) (hp : Primrec H) : Nonempty (System A) := by
  let E := C.bound H
  let Space (i : ℕ) := {B : Assignment // Sharp B B (E i)}
  have hi (i : ℕ) (B : Space i) :
      ∃ B' : Space (i+1), Sharp (Raised B.val) B'.val (E (i+1)) := by
    obtain ⟨A', hs⟩ := hu _ _ _ B.property
    have he := hs.raise (J := E (i+1)) (fun _ _ hf => C.mono H h.mono le_rfl hf)
      (C.step H i)
    exact ⟨⟨A', he.self⟩, he⟩
  let B : (i : ℕ) → Space i := Nat.rec ⟨A, h.self⟩ (fun i b => (hi i b).choose)
  exact ⟨⟨fun i => (B i).val, E, C.primrec H hp, C.mono H h.mono, rfl,
    fun i => (B i).property, fun i => (hi i (B i)).choose_spec⟩⟩

namespace System

variable (T : System A) {n F D i j : ℕ} {X : Set (RealSpace n)}

theorem retain (h : i ≤ j) (hx : Cost (T.atom i) n X F D) : Cost (T.atom j) n X F D := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact (T.extend j).generators _ _ _ _ (.inl ih)

theorem base (j : ℕ) (hx : Cost A n X F D) : Cost (T.atom j) n X F D :=
  T.retain (Nat.zero_le j) (T.start.symm ▸ hx)

theorem scalar (hx : ScalarGraphs (T.atom i) n X F D) : Cost (T.atom (i+1)) n X F D :=
  (T.extend i).generators _ _ _ _ (.inr hx)

end System

end Tower

end SharpLN.Extension
