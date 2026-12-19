module

public import PeriodCycles.Affine
public import PeriodCycles.Augment

@[expose] public section

/-!
# A chain homotopy for changing vertices

The vertex assignment need not be continuous. Apply
it only to vertices of each singular simplex, then
extend by affine interpolation. Coning the difference
on each simplex gives compatible homotopies.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport

namespace Chains

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E → E)

def vertices (σ : Simp E n) := fun i => r (σ (.single i))

def straight (σ : Simp E n) := affine (vertices r σ)

theorem straight_face (σ : Simp E (n+1)) (i : Fin (n+2)) :
    face (straight r σ) i = straight r (face σ i) := by
  unfold straight
  rw [affine_face]
  apply congrArg affine
  ext j
  simp [vertices,face]

def straightening (n : ℕ) := push (straight (n := n) r)

@[simp] theorem straight_atom (σ : Simp E n) : straightening r n (atom σ) = atom (straight r σ) := push_atom _ _

theorem boundary_straight (c : Chain E (n+1)) :
    boundary E n (straightening r (n+1) c) = straightening r n (boundary E n c) := by
  have h : (boundary E n).comp (straightening r (n+1)) = (straightening r n).comp (boundary E n) := by
    refine ext_atoms (fun _ => ?_)
    simp [straight_face]
  exact LinearMap.congr_fun h c

namespace Recursion

variable {X : Type} [TopologicalSpace X] [Segments X]
  (v : ∀ n, Simp X n → X) (f : ∀ n, Chain X n →ₗ[ℂ] Chain X n)

/-- Cone the difference, subtracting the homotopy already
constructed over the boundary. -/
def main : ∀ n, Chain X n →ₗ[ℂ] Chain X (n+1)
  | 0 => extend (fun σ => coning (v 0 σ) 0 (atom σ - f 0 (atom σ)))
  | n+1 => extend (fun σ => coning (v (n+1) σ) (n+1)
      (atom σ - f (n+1) (atom σ) - main n (boundary X n (atom σ))))

def side : ∀ n, Chain X n →ₗ[ℂ] Chain X n
  | 0 => 0
  | n+1 => (main v f n).comp (boundary X n)

theorem main_atom (σ : Simp X n) :
    main v f n (atom σ) = coning (v n σ) n (atom σ - f n (atom σ) - side v f n (atom σ)) := by
  cases n <;> simp only [main,extend_atom,side,LinearMap.zero_apply,sub_zero,LinearMap.comp_apply]

theorem side_boundary (c : Chain X (n+1)) : side v f n (boundary X n c) = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [side]

theorem boundary_main (h₀ : ∀ σ, mass X (f 0 (atom σ)) = 1)
    (hd : ∀ n c, boundary X n (f (n+1) c) = f n (boundary X n c)) (n : ℕ) (c : Chain X n) :
    boundary X n (main v f n c) = c - f n c - side v f n c := by
  have h : (boundary X n).comp (main v f n) = LinearMap.id - f n - side v f n := by
    clear c
    induction n with
    | zero =>
      refine ext_atoms fun σ => ?_
      simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,main_atom,
        side,LinearMap.zero_apply,sub_zero]
      apply cone_fill
      simp [Closed,h₀]
    | succ n ih =>
      refine ext_atoms fun σ => ?_
      simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,main_atom]
      apply cone_fill
      change boundary X n _ = 0
      have he := LinearMap.congr_fun ih (boundary X n (atom σ))
      simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,side_boundary,sub_zero] at he
      rw [map_sub,map_sub,hd,side,LinearMap.comp_apply,he,sub_self]
  exact LinearMap.congr_fun h c

end Recursion

def connectingMap := Recursion.main (fun _ σ => vertices r σ 0) (straightening r)

def sideMap := Recursion.side (fun _ σ => vertices r σ 0) (straightening r)

theorem side_succ (c : Chain E (n+1)) : sideMap r (n+1) c = connectingMap r n (boundary E n c) := rfl

theorem connecting_atom (σ : Simp E n) :
    connectingMap r n (atom σ) = coning (vertices r σ 0) n
      (atom σ - atom (straight r σ) - sideMap r n (atom σ)) := by
  unfold connectingMap sideMap
  rw [Recursion.main_atom,straight_atom]

theorem boundary_connecting (n : ℕ) (c : Chain E n) :
    boundary E n (connectingMap r n c) = c - straightening r n c - sideMap r n c :=
  Recursion.boundary_main _ _ (fun _ => by simp) (fun _ => boundary_straight r) n c

end Chains

end SharpPeriods.Cycles
