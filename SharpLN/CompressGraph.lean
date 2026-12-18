module

public import SharpLN.Compress
public import SharpLN.CompactExhaustion
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sign costs of the coordinate compactification

One linear test and two quadratic tests suffice per coordinate.
A compactified image can therefore be taken by imposing this graph
as a base condition on a product with a closed cube.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace MvPolynomial

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {R : Blocks} {E : ℕ → ℕ}

theorem compress_eq (x y : ℝ) :
    y = compress x ↔
      (0 < x ∧ (2*y-1)*(1+x)-x = 0) ∨ (¬ 0 < x ∧ (2*y-1)*(1-x)-x = 0) := by
  have he : y = compress x ↔ (2*y-1)*(1+|x|)-x = 0 := by
    have hh : 2*(1+|x|) ≠ 0 := by positivity
    rw [compress, ← sub_eq_iff_eq_add', eq_div_iff hh]
    constructor <;> intro h <;> linarith
  rw [he]
  by_cases hx : 0 < x
  · simp [hx, abs_of_pos hx]
  · simp only [hx, false_and, not_false_eq_true, true_and, false_or, abs_of_nonpos (not_lt.mp hx), sub_eq_add_neg]

theorem signs_coord (i j : Fin n) : Signs {x | x j = compress (x i)} 3 := by
  classical
  let p := (X i : MvPolynomial (Fin n) ℝ)
  let q := C 2 * X j - (C 1 : MvPolynomial (Fin n) ℝ)
  let a := q * (C 1+p) - p
  let b := q * (C 1-p) - p
  have hp : p.totalDegree ≤ 1 := by simp [p]
  have hq : q.totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans ((totalDegree_mul _ _).trans (by simp))
  have ha : (C 1 + p).totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le (by simp) hp)
  have hb : (C 1 - p).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le (by simp) hp)
  have hd (t : MvPolynomial (Fin n) ℝ) (ht : t.totalDegree ≤ 1) :
      (q*t-p).totalDegree ≤ 3 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by omega)) (by omega))
  refine ⟨{p,a,b}, ?_, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro t (rfl | rfl | rfl)
    · omega
    · exact hd _ ha
    · exact hd _ hb
  · intro x y h
    have hl := (h p (by simp)).1
    have h₁ := (h a (by simp)).2
    have h₂ := (h b (by simp)).2
    simp only [a, b, p, q, id_eq, eval_mul, eval_sub, eval_add, eval_C, eval_X] at hl h₁ h₂
    simp only [mem_ofPred_eq, compress_eq, hl, h₁, h₂]

theorem signs_family {α : Type*} (s : Finset α) (S : α → Set (RealSpace n))
    (h : ∀ i ∈ s, Signs (S i) D) : Signs (⋂ i ∈ s, S i) (s.card*D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInter_false, Finset.card_empty, zero_mul]
    exact ⟨∅, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.set_biInter_insert, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact (h _ (Finset.mem_insert_self _ _)).inter
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

def compressGraph (n : ℕ) : Set (RealSpace (n+n)) :=
  {z | project (right n n) z = mapped compress (project (left n n) z)}

theorem closed_compressGraph (n : ℕ) : IsClosed (compressGraph n) :=
  isClosed_eq (continuous_project _) ((mapped_embedding n).continuous.comp (continuous_project _))

theorem signs_compressGraph (n : ℕ) : Signs (compressGraph n) (n*3) := by
  have he : compressGraph n = ⋂ i : Fin n, ⋂ (_ : i ∈ Finset.univ),
      {x | x (right n n i) = compress (x (left n n i))} := by
    ext x
    simp [compressGraph, funext_iff, project, mapped]
  rw [he]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    signs_family Finset.univ _ (fun i _ => signs_coord (left n n i) (right n n i))

theorem signs_source (K : Compact n) (hn : n ≤ F) (hd : 0 < D)
    (h : Signs (K : Set (RealSpace n)) D) : sources R n (K : Set (RealSpace n)) F D :=
  ⟨hn, univ, univ, 0, n, 0, D, K, BlockProduct.free n, by omega, hn, by omega, hd,
    subset_univ _, h, (inter_univ _).symm⟩

def cube (n : ℕ) : Compact n := ⟨Icc 0 1, isCompact_Icc⟩

theorem cube_source (hn : n ≤ F) : sources R n (cube n : Set (RealSpace n)) F (2*F+2) :=
  signs_source _ hn (by omega) ((signs_box 0 1).mono (by omega))

def compactImage (K : Compact n) := Compacts.map (mapped compress) (mapped_embedding n).continuous K

def mappedSource (K : Compact n) : Compact (n+n) :=
  ⟨(product K (cube n) : Set (RealSpace (n+n))) ∩ compressGraph n,
    (product K (cube n)).isCompact.inter_right (closed_compressGraph n)⟩

theorem project_mappedSource (K : Compact n) :
    projectSet (right n n) (mappedSource K) = compactImage K := by
  apply SetLike.ext
  intro y
  constructor
  · rintro ⟨z, ⟨hz, he⟩, rfl⟩
    exact ⟨_, ((mem_product _ _ z).mp hz).1, he.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hc : mapped compress x ∈ cube n := mapped_box _
    refine ⟨join (x, mapped compress x), ⟨⟨(x, mapped compress x), ⟨hx, hc⟩, rfl⟩, ?_⟩, right_join _ _⟩
    simp only [compressGraph, mem_ofPred_eq, left_join, right_join]

/-- A linear bound on the sum of degrees in a compactified source. -/
def mappedDegree (F D : ℕ) := 2*(D + (2*F+2)) + F*3

theorem mappedSource_cost {K : Compact n} (hs : sources R n (K : Set (RealSpace n)) F D) :
    sources R (n+n) (mappedSource K : Set (RealSpace (n+n))) (F+F) (mappedDegree F D) := by
  let d := D + (2*F+2)
  have hh := sources_product (D := d) n n hs.1 hs.1 K (cube n) F F D (2*F+2)
    le_rfl le_rfl (by unfold d; omega) (by unfold d; omega) hs (cube_source hs.1)
  have hc := sources_cut hh (closed_compressGraph n) (signs_compressGraph n)
  exact sources_mono hc le_rfl (by unfold d mappedDegree; have := hs.1; omega)

theorem SourceEstimate.compactImage (h : SourceEstimate R E) {K : Compact n}
    (hs : sources R n (K : Set (RealSpace n)) F D) :
    Presentation.compactImage K ∈ Presentation.primitive (sources R) n (F+F)
      (fullDegree E (F+F) (mappedDegree F D)) := by
  rw [← project_mappedSource]
  exact primitive_projection (h.primitive (mappedSource_cost hs)) _

/-- An increasing exhaustion of an unbounded set in the original
space yields a compact presentation of its compactified closure. -/
theorem SourceEstimate.compressed (h : SourceEstimate R E) {p : ℕ → Compact n}
    (hm : Monotone p) (hp : ∀ i, sources R n (p i : Set (RealSpace n)) F D)
    {X : Set (RealSpace n)} (he : ⋃ i, (p i : Set (RealSpace n)) = X) :
    Presentation.compressed X ∈ family (sources R) n (F+F)
      (fullDegree E (F+F) (mappedDegree F D)) := by
  let q i := Presentation.compactImage (p i)
  have hmq : Monotone q := fun i j hi => image_mono (hm hi)
  have heq : closure (⋃ i, (q i : Set (RealSpace n))) = Presentation.compressed X := by
    change closure (⋃ i, mapped compress '' (p i : Set (RealSpace n))) = closure (mapped compress '' X)
    rw [← image_iUnion, he]
  exact family_closed.mem_of_tendsto (increasing_limit hmq heq)
    (Filter.Eventually.of_forall fun i => subset_closure (h.compactImage (hp i)))

end

end SharpLN.Presentation
