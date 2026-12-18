module
public import Speissegger.InitialValue.Question
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

/-- Powers on the selected positive side of the horizontal centre. -/
def H (r : ℚ) (x : ℝ) := x ^ (r:ℝ)

def Conv (b : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ r : ℚ, 0 < r ∧ ∃ B : ℝ → ℝ, AnalyticAt ℝ B 0 ∧ B 0 = v ∧
    ∀ᶠ x in 𝓝[>] (0:ℝ), b x = B (H r x)

/-- A representative of a convergent Laurent–Puiseux germ. -/
def Germ (b : ℝ → ℝ) : Prop :=
  ∃ (ν : ℚ) (v : ℝ) (B : ℝ → ℝ), Conv B v ∧
    ∀ᶠ x in 𝓝[>] (0:ℝ), b x = H ν x * B x

def euler (b : ℝ → ℝ) (x : ℝ) := x * deriv b x

variable {X : Type}

def affine (x y : X → ℝ) (b : ℝ → ℝ) (r : ℚ) (z : X) :=
  (y z - b (x z)) / H r (x z)

/-- The derivative with respect to log h after a change of state. -/
def drift (x y q : X → ℝ) (b : ℝ → ℝ) (r : ℚ) (z : X) :=
  (q z - euler b (x z)) / H r (x z) - (r:ℝ) * affine x y b r z

def Kernel (l : Filter X) (x w : X → ℝ) (v : ℝ) (g : X → ℝ)
    (f : ℝ → ℝ) : Prop :=
  ∃ r : ℚ, 0 < r ∧ ∃ F : ℝ × ℝ → ℝ, AnalyticAt ℝ F (0,v) ∧
    (∀ t, F (0,t) = f t) ∧ ∀ᶠ z in l, g z = F (H r (x z),w z)

def Form (l : Filter X) (x w : X → ℝ) (v : ℝ) (g : X → ℝ) : Prop :=
  ∃ (ν : ℚ) (f : ℝ → ℝ), Kernel l x w v (fun z => g z / H ν (x z)) f

def Comparable (l : Filter X) (x y : X → ℝ) : Prop :=
  ∀ b, Germ b → ∃ (r : ℚ) (v : ℝ), v ≠ 0 ∧ Tendsto (affine x y b r) l (𝓝 v)

def Separated (l : Filter X) (x u : X → ℝ) : Prop :=
  (∀ᶠ z in l, 0 < u z) ∧ Tendsto u l (𝓝 0) ∧ ∀ r : ℚ,
    Tendsto (fun z => u z / H r (x z)) l (𝓝 0) ∨
      Tendsto (fun z => H r (x z) / u z) l (𝓝 0)

def Regular (l : Filter X) (x y q : X → ℝ) : Prop :=
  ∃ (b : ℝ → ℝ) (r : ℚ) (v : ℝ), Germ b ∧ Tendsto (affine x y b r) l (𝓝 v) ∧
    ((∀ᶠ z in l, drift x y q b r z = 0) ∨
      ∃ (ν : ℚ) (f : ℝ → ℝ),
        Kernel l x (affine x y b r) v (fun z => drift x y q b r z / H ν (x z)) f ∧
        (f v ≠ 0 ∨ deriv f v ≠ 0))

def tilted (x y q : X → ℝ) (b : ℝ → ℝ) (γ : ℚ) (z : X) :=
  (q z - euler b (x z)) / (y z - b (x z)) - (γ:ℝ)

def mono (x u : X → ℝ) (r s : ℚ) (z : X) := H r (x z) * H s (u z)

def Annular (l : Filter X) (x y q : X → ℝ) : Prop :=
  ∃ (b : ℝ → ℝ) (σ : ℝ) (γ : ℚ), Germ b ∧ (σ = 1 ∨ σ = -1) ∧
    let u := fun z => σ * (y z - b (x z))
    let V := tilted x y q b γ
    Separated l x u ∧ ((∀ᶠ z in l, V z = 0) ∨
      ∃ (ν j : ℚ) (n : ℕ) (r s : Fin n → ℚ) (F : (Fin n → ℝ) → ℝ),
        AnalyticAt ℝ F 0 ∧ F 0 ≠ 0 ∧
        Tendsto (fun z i => mono x u (r i) (s i) z) l (𝓝 0) ∧
        (∀ᶠ z in l, V z = mono x u ν j z * F (fun i => mono x u (r i) (s i) z)) ∧
        (ν = 0 → j = 0 → ∀ i, r i + γ * s i ≠ 0 →
          ((r i + γ * s i : ℚ):ℝ) + (s i : ℝ) * F 0 ≠ 0))

/-- The numerator already includes the factor dx/d(log h). -/
def Reduction : Prop :=
  ∀ (X : Type) (l : Ultrafilter X) (x y P Q : X → ℝ) (v : ℝ),
    Tendsto x l (𝓝[>] 0) → Tendsto y l (𝓝 v) →
    (∀ b, Germ b → ∀ᶠ z in (l : Filter X), y z ≠ b (x z)) →
    Form l x y v P → Form l x y v Q → (∀ᶠ z in (l : Filter X), P z ≠ 0) →
      (Comparable l x y ∧ Regular l x y (fun z => Q z / P z)) ∨
      (¬Comparable l x y ∧ Annular l x y (fun z => Q z / P z))

end Speissegger.Puiseux
