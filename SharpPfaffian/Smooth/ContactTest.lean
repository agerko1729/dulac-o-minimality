module

public import SharpPfaffian.Smooth.Tests
public import SharpPfaffian.Smooth.Contact

@[expose] public section

/-!
# A bounded first-order formula for quadratic contact

The formula uses the graph of the function twice. It works on its
open domain and is independent of its values outside that domain.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set SmoothSA Filter

open scoped Topology

namespace Contact

variable {A : Assignment} {F D w n : ℕ} {σ : Type}
variable {U : Set (RealSpace n)} {f : RealSpace n → ℝ}

/-- Cost under arbitrary substitutions of coordinate variables. -/
def GraphTest (A : Assignment) (F D w : ℕ) (U : Set (RealSpace n))
    (f : RealSpace n → ℝ) : Prop :=
  ∀ {σ : Type} (x : Fin n → σ) (v : σ),
    Test A F D w (fun z => z ∘ x ∈ U ∧ z v = f (z ∘ x))

theorem GraphTest.cost (hg : GraphTest A F D w U f) :
    Cost A (n+1) (sectionGraph U f) (F+(n+1)+w) ((D+1)*w) :=
  (hg Fin.castSucc (Fin.last n)).cost

theorem graphTest (hf : Cost A (n+1) (sectionGraph U f) F D) (hn : n+1 ≤ F) :
    GraphTest A F D 2 U f := by
  intro σ x t
  refine (Test.atom hf hn (Fin.snoc x t)).congr fun z => ?_
  have he : z ∘ Fin.snoc x t = Fin.snoc (z ∘ x) (z t) := by
    refine funext (Fin.lastCases ?_ (fun i => ?_)) <;> simp
  simp [he, sectionGraph]

theorem radius_expr (x y : Fin n → σ) :
    BExpr 2 (fun z => radius (z ∘ x) (z ∘ y)) :=
  BExpr.sum fun i => ((BExpr.var (y i)).sub (BExpr.var (x i))).sq

theorem gradient_expr (x a : Fin n → σ) (c : σ) (i : Fin n) :
    BExpr 2 (fun z => gradient (z ∘ x) (z ∘ a) (z c) i) :=
  ((BExpr.var c).scale 2).mul ((BExpr.var (x i)).sub (BExpr.var (a i)))

theorem radius_test (x y : Fin n → σ) (r : σ) :
    Test A F D 4 (fun z => radius (z ∘ x) (z ∘ y) < z r) :=
  Test.lt (radius_expr x y) ((BExpr.var r).mono (by decide))

private theorem bound_test (s : ℝ) (a x y : Fin n → σ) (c u v : σ) :
    Test A F D 5 (fun z => s * (z v - z u) ≤
      z c * (radius (z ∘ a) (z ∘ y) - radius (z ∘ a) (z ∘ x))) :=
  Test.le (((BExpr.var v).sub (BExpr.var u)).scale s |>.mono (show 1 ≤ 3 by decide))
    ((BExpr.var c).mul ((radius_expr a y).sub (radius_expr a x)))

private theorem touch_iff (ho : IsOpen U) (s : ℝ) (x a : RealSpace n) (c : ℝ) :
    (x ∈ U ∧ Touch (fun y => s * f y) x a c) ↔
    ∃ u, (x ∈ U ∧ u = f x) ∧ ∃ r, 0 < r ∧ ∀ y v,
      (y ∈ U ∧ v = f y) → radius x y < r →
        s * (v - u) ≤ c * (radius a y - radius a x) := by
  constructor
  · rintro ⟨hx, ht⟩
    obtain ⟨r, hr, hh⟩ := eventually_radius.mp ht
    exact ⟨f x, ⟨hx, rfl⟩, r, hr, fun y v hv hy => by rw [hv.2, mul_sub]; exact hh y hy⟩
  · rintro ⟨u, ⟨hx, rfl⟩, r, hr, hh⟩
    refine ⟨hx, ?_⟩
    have hy : ∀ᶠ y in 𝓝 x, radius x y < r := eventually_radius.mpr ⟨r, hr, fun _ h => h⟩
    filter_upwards [ho.mem_nhds hx, hy] with y hU h
    simpa only [mul_sub] using hh y (f y) ⟨hU, rfl⟩ h

def touchWeight (n w : ℕ) := w + (3 + (w + (4+5) + 1 + n) + 1) + 1

theorem touch_test (hg : GraphTest A F D w U f) (ho : IsOpen U) (s : ℝ)
    (x a : Fin n → σ) (c : σ) :
    Test A F D (touchWeight n w) (fun z =>
      z ∘ x ∈ U ∧ Touch (fun y => s * f y) (z ∘ x) (z ∘ a) (z c)) := by
  simp only [touch_iff ho]
  unfold touchWeight
  apply Test.existsReal
  apply Test.both (hg (Sum.inl ∘ x) (.inr 0))
  apply Test.existsReal
  apply Test.both (Test.lt (BExpr.const 0) (BExpr.var (.inr 0 : (σ ⊕ Fin 1) ⊕ Fin 1)))
  apply Test.forallVec
  apply Test.forallReal
  let e : σ → (((σ ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin n) ⊕ Fin 1 :=
    fun j => .inl (.inl (.inl (.inl j)))
  let y : Fin n → (((σ ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin n) ⊕ Fin 1 := fun i => .inl (.inr i)
  exact (hg y (.inr 0)).implies ((radius_test (e ∘ x) y (.inl (.inl (.inr 0)))).implies
    (bound_test s (e ∘ a) (e ∘ x) y (e c) (.inl (.inl (.inl (.inr 0)))) (.inr 0)))

def contactWeight (n w : ℕ) := touchWeight n w + 1 + n

theorem contact_test (hg : GraphTest A F D w U f) (ho : IsOpen U) (s : ℝ)
    (x : Fin n → σ) :
    Test A F D (contactWeight n w) (fun z => z ∘ x ∈ contact U (fun y => s * f y)) := by
  have h : Test A F D (contactWeight n w) (fun z =>
      ∃ a c, z ∘ x ∈ U ∧ Touch (fun y => s * f y) (z ∘ x) a c) := by
    unfold contactWeight
    apply Test.existsVec
    apply Test.existsReal
    exact touch_test (σ := (σ ⊕ Fin n) ⊕ Fin 1) hg ho s (fun i => .inl (.inl (x i))) (fun i => .inl (.inr i)) (.inr 0)
  exact h.congr fun z => by simp [contact]

end Contact

end SharpLN.Extension
