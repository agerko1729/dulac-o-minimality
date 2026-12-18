module

public import SharpLN.AnnularProduct

@[expose] public section

/-!
# Replacing punctures by positive inner radii

A cutoff can be chosen *after* the finite sample. The equations, test
functions and their ambient germs are unchanged. This is the
finite-sample argument following Theorem 4.1. It does not fill axes.
-/

set_option autoImplicit false

namespace SharpLN.Annular

noncomputable section

variable {ι : Type*} {l ε : ℝ} {m B d : ℕ}

private theorem common_lower_bound {X : Type*} (S : Finset X) (f : X → ℝ)
    (h : ∀ x ∈ S, 0 < f x) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ S, δ ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨δ, hp, hd, hf⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨min δ (f x), lt_min hp (h _ (Finset.mem_insert_self _ _)),
      (min_le_left _ _).trans hd, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hf _ hy')

/-- Increase any inner radius smaller than the cutoff. -/
def Product.trim (A : Product ι) (hε : ε ≤ 1) : Product ι where
  euler := A.euler
  inner j := max (A.inner j) ε
  nonneg j hj := (A.nonneg j hj).trans (le_max_left _ _)
  le_one j hj := max_le (A.le_one j hj) hε

variable {A : Product ι}

theorem Product.trim_positive (hε : ε ≤ 1) (hp : 0 < ε) (j : ι) :
    0 < (A.trim hε).inner j :=
  hp.trans_le (le_max_right _ _)

theorem Product.trim_P (hε : ε ≤ 1) : (A.trim hε).P l ⊆ A.P l :=
  fun _ hz => ⟨hz.1, fun j hj => (le_max_left _ _).trans_lt (hz.2 j hj)⟩

theorem Product.sample_cutoff (S : Finset (ι → ℂ)) (hz : ∀ z ∈ S, z ∈ A.K 1) :
    ∃ (ε : ℝ) (hε : ε ≤ 1), 0 < ε ∧ ∀ z ∈ S, z ∈ (A.trim hε).K 1 := by
  let f : (ι → ℂ) × ι → ℝ := fun t => ‖t.1 t.2‖
  have hf (t : (ι → ℂ) × ι) (ht : t ∈ S ×ˢ A.euler) : 0 < f t := by
    obtain ⟨hs, hj⟩ := Finset.mem_product.mp ht
    exact norm_pos_iff.mpr ((hz _ hs).2 _ hj).1
  obtain ⟨δ, hp, hd, hlow⟩ := common_lower_bound (S ×ˢ A.euler) f hf
  refine ⟨δ, hd, hp, fun z h => ⟨(hz z h).1, fun j hj => ?_⟩⟩
  obtain ⟨hne, hle⟩ := (hz z h).2 j hj
  refine ⟨hne, max_le hle ?_⟩
  rw [one_mul]
  exact hlow (z, j) (Finset.mem_product.mpr ⟨h, hj⟩)

variable [Fintype ι] [DecidableEq ι]

/-- No change of format, extension or rule. -/
def Chain.trim (G : Chain A l m B) (hε : ε ≤ 1) : Chain (A.trim hε) l m B where
  format_ge := G.format_ge
  dim_le := G.dim_le
  length_le := G.length_le
  enlarged := G.enlarged
  gap_le := G.gap_le
  val := G.val
  rule := G.rule
  holomorphic z hz := G.holomorphic z (Product.trim_P hε hz)
  bounded z hz := G.bounded z (Product.trim_P hε hz)
  degree_le := G.degree_le
  norm_le := G.norm_le
  ode z hz := G.ode z (Product.trim_P hε hz)

/-- Positive-radius estimates on arbitrary finite samples suffice.
The transported system is literally the same function. -/
theorem Chain.positive_radius_sample (G : Chain A l m B) (T : Tests ι m d)
    (S : Finset (ι → ℂ)) (hz : ∀ z ∈ S, z ∈ A.K 1) :
    ∃ (A' : Product ι) (G' : Chain A' l m B), A'.euler = A.euler ∧
      (∀ j ∈ A'.euler, 0 < A'.inner j) ∧ G'.system T = G.system T ∧
      ∀ z ∈ S, z ∈ A'.K 1 ∧
        (G'.IsIsolatedZero T z ↔ G.IsIsolatedZero T z) ∧
        (G'.IsRegularZero T z ↔ G.IsRegularZero T z) := by
  obtain ⟨δ, hd, hp, hS⟩ := Product.sample_cutoff S hz
  refine ⟨A.trim hd, G.trim hd, rfl, fun j _ => Product.trim_positive hd hp j, rfl,
    fun z h => ⟨hS z h, ?_, ?_⟩⟩
  · exact ⟨fun H => ⟨hz z h, H.2⟩, fun H => ⟨hS z h, H.2⟩⟩
  · exact ⟨fun H => ⟨hz z h, H.2⟩, fun H => ⟨hS z h, H.2⟩⟩

end

end SharpLN.Annular
