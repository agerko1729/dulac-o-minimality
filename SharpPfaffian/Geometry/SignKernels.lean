module

public import SharpPfaffian.Geometry.Product
public import SharpPfaffian.Geometry.Regular
public import SharpLN.ContactLabels

@[expose] public section

/-!
# Polynomial sign tests for contact forms

An ambient sign test need agree with the kernel only on the
specified domain. In particular a polynomial numerator suffices
for a rational rule with nonvanishing denominator there.
-/

namespace SharpLN.Triangular

open LN Presentation Set SmoothSA FiberDescent Ordinary

set_option autoImplicit false

noncomputable section

variable {m n d D : ℕ} {W : Set (RealSpace m)} {V : Set (RealSpace n)}

def SignKernels (P : Model W) (d : ℕ) : Prop :=
  ∀ i : Fin m, ∃ X : Set (RealSpace (m+m)), Signs X d ∧
    ∀ x ∈ W, ∀ v, join (x,v) ∈ X ↔ P.row i x v = 0

namespace SignKernels

variable {P : Model W} {Q : Model V}

theorem mono (h : SignKernels P d) (hd : d ≤ D) : SignKernels P D := by
  intro i
  obtain ⟨X,hx,he⟩ := h i
  exact ⟨X,hx.mono hd,he⟩

theorem free : SignKernels (Model.free m) 0 := fun _ =>
  ⟨univ,⟨∅,by simp,by simp,fun _ _ _ => Iff.rfl⟩,fun _ _ _ => iff_of_true (mem_univ _) rfl⟩

theorem product (h : SignKernels P d) (h' : SignKernels Q d) : SignKernels (P.product Q) d := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · let e := left m n
    obtain ⟨X,hX,he⟩ := h i
    refine ⟨_,hX.preimage (joinIndex e e),fun x hx v => ?_⟩
    simp only [mem_preimage,project_join,Model.product,Model.productRow,Fin.append_left]
    exact he _ hx.1 _
  · let e := right m n
    obtain ⟨X,hX,he⟩ := h' i
    refine ⟨_,hX.preimage (joinIndex e e),fun x hx v => ?_⟩
    simp only [mem_preimage,project_join,Model.product,Model.productRow,Fin.append_right]
    exact he _ hx.2 _

theorem of_polynomial {r : Fin m → MvPolynomial (Fin (m+m)) ℝ}
    (hd : ∀ i, (r i).totalDegree ≤ d)
    (he : ∀ i x, x ∈ W → ∀ v, MvPolynomial.eval (join (x,v)) (r i) = 0 ↔ P.row i x v = 0) :
    SignKernels P (d+1) := by
  intro i
  refine ⟨{z | MvPolynomial.eval z (r i) = 0},?_,he i⟩
  exact ⟨{r i},by simp,by simpa using (hd i).trans (Nat.le_succ _),
    fun _ _ h => (h _ (Finset.mem_singleton_self _)).2⟩

/-- Polynomial derivative rules, of any triangular length,
give polynomial tests of degree at most one higher. -/
theorem regular {p n : ℕ} {W : Set (RealSpace (p+n))} {g : RealSpace p → RealSpace n}
    {q : Fin n → RealSpace (p+n) → RealSpace p →L[ℝ] ℝ}
    (h : Regular W g q) (r : Fin n → Fin p → MvPolynomial (Fin (p+n)) ℝ)
    (hd : ∀ i k, (r i k).totalDegree ≤ d)
    (he : ∀ i x, x ∈ W → ∀ v, q i x v = ∑ k, MvPolynomial.eval x (r i k) * v k) :
    SignKernels h.model (d+2) := by
  let m := p+n
  let X := project (left m m)
  let Y := project (right m m)
  let f (i : Fin n) (z : RealSpace (m+m)) :=
    Y z (right p n i) - ∑ k, MvPolynomial.eval (X z) (r i k) * Y z (left p n k)
  have hX : BExprs 1 X := fun i => BExpr.var (left m m i)
  have hY : BExprs 1 Y := fun i => BExpr.var (right m m i)
  have hf (i : Fin n) : BExpr (d+1) (f i) :=
    ((hY _).mono (by omega)).sub (BExpr.sum fun k => (BExpr.subst _ (hd i k) hX).mul (hY _))
  let F : Fin m → RealSpace (m+m) → ℝ := Fin.append (fun _ _ => 0) f
  have hF (i : Fin m) : BExpr (d+1) (F i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [F,Fin.append_left]; exact BExpr.const 0
    · simpa only [F,Fin.append_right] using hf j
  choose s hs hs' using hF
  refine of_polynomial hs ?_
  intro i x hx v
  rw [hs']
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [F,Regular.model,Regular.rows]
  · simp only [F,Fin.append_right,Regular.model,Regular.rows,f,X,Y,left_join,right_join]
    change _ ↔ v (right p n j) - q j x (project (left p n) v) = 0
    rw [he j x hx]
    rfl

end SignKernels

/-- All triangular blocks with polynomial sign tests for
the kernels. The regular solution need not be definable. -/
inductive SignBlocks : Blocks where
  | block {m d : ℕ} {W : Set (RealSpace m)} (P : Model W) :
      SignKernels P d → SignBlocks m W (P.locus m) m d

theorem product_model {H : Set (RealSpace m)} {b f : ℕ}
    (h : BlockProduct SignBlocks m W H b f d) :
    ∃ P : Model W, SignKernels P d ∧ P.locus m = H := by
  induction h with
  | free m => exact ⟨Model.free _,SignKernels.free,by rw [Model.locus_all]; ext; simp [Model.free]⟩
  | block h => cases h with
      | block P h => exact ⟨P,h.mono (le_max_right _ _),rfl⟩
  | prod _ _ ih ih' =>
    obtain ⟨P,hp,rfl⟩ := ih
    obtain ⟨Q,hq,rfl⟩ := ih'
    exact ⟨P.product Q,(hp.mono (Nat.le_add_right _ _)).product (hq.mono (Nat.le_add_left _ _)),
      P.product_locus Q⟩

end
end SharpLN.Triangular
