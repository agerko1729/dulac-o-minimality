module

public import SharpLN.OrdinaryPolynomial
public import SharpLN.ChainSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

@[expose] public section

/-!
# The real graph associated to an ordinary Noetherian chain

Use one real and one imaginary coordinate for each independent
variable and each entry. The doubled tuple of tests has the same
degree. Both types of real partial derivative are polynomial in
the graph coordinates.
-/

namespace SharpLN.Ordinary

open Function Annular

noncomputable section

set_option autoImplicit false

abbrev Vars (ι : Type*) := ι × Bool
abbrev Space (ι : Type*) := Vars ι → ℝ
abbrev Coord (ι : Type*) (m : ℕ) := Vars ι ⊕ Vars (Fin m)
abbrev Poly (ι : Type*) (m : ℕ) := MvPolynomial (Coord ι m) ℝ

def component (s : Bool) : ℂ →L[ℝ] ℝ :=
  if s then Complex.imCLM else Complex.reCLM

def unit (s : Bool) : ℂ := if s then Complex.I else 1

def row (s t : Bool) := (component t).comp (unit s • ContinuousLinearMap.id ℝ ℂ)

theorem component_bound (s : Bool) (z : ℂ) : |component s z| ≤ ‖z‖ := by
  cases s
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem row_bound (s t : Bool) (z : ℂ) : |row s t z| ≤ ‖z‖ := by
  have h := component_bound t (unit s * z)
  have hu : ‖unit s‖ = 1 := by cases s <;> simp [unit]
  simpa [row, norm_mul, hu] using h

variable {ι : Type*}

def pack : Space ι →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (j, false)) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (j, true))

def unpack : (ι → ℂ) →L[ℝ] Space ι :=
  ContinuousLinearMap.pi fun j => (component j.2).comp (ContinuousLinearMap.proj j.1)

theorem pack_apply (x : Space ι) (j : ι) : pack x j = ⟨x (j, false), x (j, true)⟩ := by
  simp [pack, Complex.mk_eq_add_mul_I, mul_comm]

@[simp] theorem unpack_apply (z : ι → ℂ) (j : Vars ι) : unpack z j = component j.2 (z j.1) := rfl

@[simp] theorem pack_unpack (z : ι → ℂ) : pack (unpack z) = z := by
  funext j
  rw [pack_apply]
  rfl

@[simp] theorem unpack_pack (x : Space ι) : unpack (pack x) = x := by
  funext ⟨j, t⟩
  rw [unpack_apply, pack_apply]
  cases t <;> rfl

theorem pack_inj : Injective (pack (ι := ι)) := LeftInverse.injective unpack_pack
theorem unpack_inj : Injective (unpack (ι := ι)) := LeftInverse.injective pack_unpack

theorem pack_single [DecidableEq ι] (j : Vars ι) :
    pack (Pi.single j 1) = Pi.single j.1 (unit j.2) := by
  obtain ⟨i, t⟩ := j
  funext k
  rw [pack_apply]
  by_cases he : k = i
  · subst k
    cases t <;> simp [unit, Complex.mk_eq_add_mul_I]
  · cases t <;> simp [he, Complex.mk_eq_add_mul_I]

variable {m : ℕ}

def key (j : ι ⊕ Fin m) (t : Bool) : Coord ι m :=
  j.elim (fun k => .inl (k,t)) (fun k => .inr (k,t))

def realify (F : (ι → ℂ) → Fin m → ℂ) := unpack ∘ F ∘ pack

def graph (F : Space ι → Space (Fin m)) (x : Space ι) : Coord ι m → ℝ := Sum.elim x (F x)

theorem split_onGraph (F : (ι → ℂ) → Fin m → ℂ) (p : Annular.Poly ι m) (L : ℂ →L[ℝ] ℝ)
    (x : Space ι) :
    MvPolynomial.eval (graph (realify F) x) (split key L p) = L (onGraph p F (pack x)) := by
  rw [split_eval]
  have he : (fun k => (⟨graph (realify F) x (key k false), graph (realify F) x (key k true)⟩ : ℂ)) =
      Sum.elim (pack x) (F (pack x)) := by
    funext j
    cases j with
    | inl k => exact (pack_apply x k).symm
    | inr k => rfl
  rw [he]
  rfl

variable [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d)

theorem real_smooth {x : Space ι} (hx : pack x ∈ A.P l) (n : ℕ) :
    ContDiffAt ℝ n (realify G.val) x :=
  (unpack (ι := Fin m)).contDiff.contDiffAt.comp x
    (((G.contDiffAt n hx).restrict_scalars ℝ).comp x (pack (ι := ι)).contDiff.contDiffAt)

def test (j : Vars ι) : Poly ι m := split key (component j.2) (T.test j.1)

def rule (j : Vars ι) (k : Vars (Fin m)) : Poly ι m :=
  split key (row j.2 k.2) (G.rule j.1 k.1)

omit [Fintype ι] [DecidableEq ι] in
theorem test_degree (j : Vars ι) : (test T j).totalDegree ≤ d :=
  (split_degree _ _ _).trans (T.degree_le _)

theorem rule_degree (j : Vars ι) (k : Vars (Fin m)) : (rule G j k).totalDegree ≤ B :=
  (split_degree _ _ _).trans (G.degree_le _ _)

theorem rule_norm (j : Vars ι) (k : Vars (Fin m)) : realNorm (rule G j k) ≤ B * 2^B :=
  (split_norm key _ (row_bound _ _) _).trans
    (mul_le_mul (G.norm_le _ _) (pow_le_pow_right₀ (by norm_num) (G.degree_le _ _))
      (by positivity) (Nat.cast_nonneg _))

def system (x : Space ι) (j : Vars ι) :=
  MvPolynomial.eval (graph (realify G.val) x) (test T j)

theorem system_eq : system G T = unpack ∘ G.system T ∘ pack := by
  funext x j
  exact split_onGraph G.val _ _ x

theorem regular {z : ι → ℂ} (hz : G.IsRegularZero T z) :
    system G T (unpack z) = 0 ∧ Injective (fderiv ℝ (system G T) (unpack z)) := by
  rw [system_eq]
  refine ⟨by simp [hz.2.1], ?_⟩
  have h := (G.system_diff T (A.K_subset_P G.enlarged hz.1)).hasFDerivAt.restrictScalars ℝ
  have h' : HasFDerivAt (G.system T) ((fderiv ℂ (G.system T) z).restrictScalars ℝ) (pack (unpack z)) := by
    rwa [pack_unpack]
  rw [((unpack.hasFDerivAt.comp (unpack z) (h'.comp (unpack z) pack.hasFDerivAt))).fderiv]
  exact unpack_inj.comp (hz.2.2.1.comp pack_inj)

theorem real_partial (hA : A.euler = ∅) {x : Space ι} (hx : pack x ∈ A.P l)
    (j : Vars ι) (k : Vars (Fin m)) :
    fderiv ℝ (fun y => realify G.val y k) x (Pi.single j 1) =
      MvPolynomial.eval (graph (realify G.val) x) (rule G j k) := by
  have h := (G.hasFDerivAt_entry k.1 hx).restrictScalars ℝ
  have hd := (component k.2).hasFDerivAt.comp x (h.comp x pack.hasFDerivAt)
  change HasFDerivAt (fun y => realify G.val y k) _ x at hd
  rw [hd.fderiv, rule, split_onGraph]
  change component k.2 (G.entryDeriv k.1 (pack x) (pack (Pi.single j 1))) = _
  rw [pack_single]
  simp [Chain.entryDeriv, hA, Pi.single_apply, row, mul_comm]

end
end SharpLN.Ordinary
