module

public import SharpLN.ConstantProduct
import Mathlib.Tactic.Linarith

/-!
# Several log-Noetherian graphs on one product

Gather independently budgeted graph generators on a common
extension. On a constant-radius cell, a degree `d` polynomial
system on their joint graph gives degree at most `d*k` on
one normalized chain. The format `(m+1)*k` is independent
of the modulus of every annulus and of all test coefficients.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN

noncomputable section

open SharpLN.Polynomial MvPolynomial

namespace Annular.Join

variable {m : ℕ} (N : Fin m → ℕ)

abbrev States := Σ i : Fin m, Fin (N i)
def size := Fintype.card (States N)
def numbering : States N ≃ Fin (size N) := Fintype.equivFin (States N)

def index (i : Fin m) (a : Fin (N i)) : Fin (size N) := numbering N ⟨i, a⟩

def format (m k : ℕ) : ℕ := (m + 1) * k

theorem format_primrec : Primrec₂ format :=
  (Primrec.nat_mul.comp (Primrec.succ.comp .fst) .snd).to₂

theorem le_format (m k : ℕ) : k ≤ format m k := by
  unfold format
  rw [add_mul, one_mul]
  omega

variable {ι : Type*}

/-- Include the old variables in the enlarged ring. -/
def column (i : Fin m) : ι ⊕ Fin (N i) → Poly ι (size N)
  | .inl j => X (.inl j)
  | .inr a => X (.inr (index N i a))

def embed (i : Fin m) (p : Poly ι (N i)) : Poly ι (size N) :=
  p.eval₂ C (column N i)

theorem degree (i : Fin m) (p : Poly ι (N i)) :
    (embed N i p).totalDegree ≤ p.totalDegree := by
  have h (u : ι ⊕ Fin (N i)) : (column N i u).totalDegree ≤ 1 := by
    cases u <;> simp [column]
  simpa only [embed, mul_one] using degree_subst p _ h

theorem norm (i : Fin m) (p : Poly ι (N i)) : norm₁ (embed N i p) ≤ norm₁ p := by
  have h (u : ι ⊕ Fin (N i)) : norm₁ (column N i u) ≤ 1 := by
    cases u <;> simp [column]
  simpa only [embed, one_pow, mul_one] using norm₁_subst_le p _ le_rfl h

variable [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {k : ℕ}
  (G : ∀ i, Chain A l (N i) k)

include G in
theorem size_le : size N ≤ format m k := by
  unfold size States
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin m, k := Finset.sum_le_sum fun i _ => by simpa using (G i).length_le
    _ = m * k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

def val (z : ι → ℂ) (a : Fin (size N)) : ℂ :=
  let v := (numbering N).symm a
  (G v.1).val z v.2

@[simp] theorem val_index (z : ι → ℂ) (i : Fin m) (a : Fin (N i)) :
    val N G z (index N i a) = (G i).val z a := by
  unfold val index
  rw [Equiv.symm_apply_apply]

theorem onGraph_embed (i : Fin m) (p : Poly ι (N i)) (z : ι → ℂ) :
    onGraph (embed N i p) (val N G) z = onGraph p (G i).val z := by
  let y := Sum.elim z (val N G z)
  have h (u : ι ⊕ Fin (N i)) : eval y (column N i u) = Sum.elim z ((G i).val z) u := by
    cases u <;> simp [y, column]
  have he : (eval y).comp C = RingHom.id ℂ := by ext c; simp
  change eval y (eval₂ C (column N i) p) = _
  rw [eval_eval₂, he, funext h, eval₂_id]
  rfl

/-- The number of entries grows additively. Each equation is
still just one of the old equations, with variables relabelled. -/
def chain (i₀ : Fin m) : Chain A l (size N) (format m k) where
  format_ge := (G i₀).format_ge.trans (le_format m k)
  dim_le := (G i₀).dim_le.trans (le_format m k)
  length_le := size_le N G
  enlarged := (G i₀).enlarged
  gap_le := (G i₀).gap_le.trans (Nat.cast_le.mpr (le_format m k))
  val := val N G
  rule j a :=
    let v := (numbering N).symm a
    embed N v.1 ((G v.1).rule j v.2)
  holomorphic z hz := differentiableAt_pi.mpr fun a =>
    differentiableAt_pi.mp ((G ((numbering N).symm a).1).holomorphic z hz) _
  bounded z hz a :=
    ((G ((numbering N).symm a).1).bounded z hz _).trans (Nat.cast_le.mpr (le_format m k))
  degree_le j a := (degree N _ _).trans
    (((G ((numbering N).symm a).1).degree_le j _).trans (le_format m k))
  norm_le j a := (norm N _ _).trans
    (((G ((numbering N).symm a).1).norm_le j _).trans (Nat.cast_le.mpr (le_format m k)))
  ode z hz j a := by
    let v := (numbering N).symm a
    exact ((G v.1).ode z hz j v.2).trans (onGraph_embed N G v.1 _ z).symm

end Annular.Join

namespace LN

open Annular

variable {n m k d : ℕ} {C : Cell n} {δ : ℝ}

/-- One normalized chain represents all of the outputs on the
whole enlargement. No common chain was required in the inputs. -/
theorem normalized_graphs (hm : 0 < m) {f : Fin m → Space n → ℂ}
    (hg : ∀ i, GraphBudget C δ (f i) k) (hc : C.fixedRadii δ) :
    ∃ (D : ProductChart C δ) (M : ℕ) (H : Annular.Chain D.product (1 / δ) M (Join.format m k))
      (p : Fin m → Annular.Poly (Fin n) M), (∀ i, (p i).totalDegree ≤ k ∧ norm₁ (p i) ≤ k) ∧
      ∀ z ∈ D.product.P (1 / δ), ∀ i, f i (D.scale z) = Annular.onGraph (p i) H.val z := by
  let i₀ : Fin m := ⟨0, hm⟩
  have h₀ := hg i₀
  obtain ⟨D⟩ := Cell.productChart h₀.1 h₀.2.1.le h₀.2.2.1 hc
  choose N G P h hd hn he using fun i => (hg i).presentation
  let H := fun i => (G i).normalize D (h i)
  let p := fun i => Join.embed N i (statePoly (n := n) (P i))
  refine ⟨D, Join.size N, Join.chain N H i₀, p, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (Join.degree _ _ _).trans ((statePoly_degree _).trans (hd i))
  · exact (Join.norm _ _ _).trans ((statePoly_norm _).trans (hn i))
  · intro z hz i
    change _ = Annular.onGraph (Join.embed N i _) (Join.val N H) z
    rw [Join.onGraph_embed]
    exact (he i _ ((D.scale_domain h₀.1 (.inr rfl) z).mpr hz)).trans (statePoly_eval _ _ _).symm

/-- Evaluate tests in the original coordinates and graph functions. -/
def graphSystem (f : Fin m → Space n → ℂ) (T : Annular.Tests (Fin n) m d)
    (x : Space n) (j : Fin n) : ℂ :=
  eval (Sum.elim x (fun i => f i x)) (T.test j)

theorem normalized_graph_system (hm : 0 < m) {f : Fin m → Space n → ℂ}
    (hg : ∀ i, GraphBudget C δ (f i) k) (hc : C.fixedRadii δ) (T : Annular.Tests (Fin n) m d) :
    ∃ (D : ProductChart C δ) (M : ℕ) (H : Annular.Chain D.product (1 / δ) M (Join.format m k))
      (U : Annular.Tests (Fin n) M (d * k)),
      ∀ z ∈ D.product.P (1 / δ), H.system U z = graphSystem f T (D.scale z) := by
  obtain ⟨D, M, H, p, hd, he⟩ := normalized_graphs hm hg hc
  have hk : 1 ≤ k := (Nat.succ_le_succ (Nat.zero_le n)).trans (arity_le_graph_budget (hg ⟨0, hm⟩))
  let a : Fin n ⊕ Fin m → Annular.Poly (Fin n) M :=
    Sum.elim (fun j => MvPolynomial.C (D.axis j).outer * X (.inl j)) p
  have ha (u : Fin n ⊕ Fin m) : (a u).totalDegree ≤ k := by
    cases u with
    | inr i => exact (hd i).1
    | inl j => exact (totalDegree_mul _ _).trans (by simpa using hk)
  let U : Annular.Tests (Fin n) M (d * k) := {
    test := fun j => eval₂ MvPolynomial.C a (T.test j)
    degree_le := fun j => (degree_subst _ _ ha).trans (Nat.mul_le_mul_right k (T.degree_le _))
  }
  refine ⟨D, M, H, U, ?_⟩
  intro z hz
  funext j
  let y := Sum.elim z (H.val z)
  have hy (u : Fin n ⊕ Fin m) : eval y (a u) = Sum.elim (D.scale z) (fun i => f i (D.scale z)) u := by
    cases u with
    | inl i => simp [a, y]
    | inr i => exact (he z hz i).symm
  have he' : (eval y).comp MvPolynomial.C = RingHom.id ℂ := by ext c; simp
  change eval y (eval₂ MvPolynomial.C a (T.test j)) = _
  rw [eval_eval₂, he', funext hy, eval₂_id]
  rfl


namespace ProductChart

variable (D : ProductChart C δ) {l : ℝ} {B M : ℕ} (H : Annular.Chain D.product l M B)
  (U : Annular.Tests (Fin n) M d) {F : Space n → Space n}

theorem output_diff (he : ∀ z ∈ D.product.P l, H.system U z = F (D.scale z))
    {x : Space n} (hx : x ∈ C.domain) : DifferentiableAt ℂ F x := by
  have hp (y : Space n) (hy : y ∈ C.domain) : D.project y ∈ D.product.P l :=
    D.product.K_subset_P H.enlarged (D.product.P_subset_K _ ((D.project_original y).mpr hy))
  have h : F =ᶠ[nhds x] H.system U ∘ D.project := by
    filter_upwards [D.isOpen_domain.mem_nhds hx] with y hy
    rw [Function.comp_apply, he _ (hp y hy), D.scale_project]
  exact ((H.system_diff U (hp x hx)).comp x (D.project_diff x)).congr_of_eventuallyEq h

/-- Values off the enlargement are unconstrained. -/
theorem regular (he : ∀ z ∈ D.product.P l, H.system U z = F (D.scale z))
    {x : Space n} (hx : x ∈ C.domain) (hz : F x = 0)
    (hr : Function.Bijective (fderiv ℂ F x)) : H.IsRegularZero U (D.project x) := by
  have hK := D.product.P_subset_K 1 ((D.project_original x).mpr hx)
  have hP := D.product.K_subset_P H.enlarged hK
  have h : H.system U =ᶠ[nhds (D.project x)] F ∘ D.scale := by
    filter_upwards [(D.product.isOpen_P l).mem_nhds hP] with z h₁
    exact he z h₁
  have hd : DifferentiableAt ℂ F (D.scale (D.project x)) := by
    rw [D.scale_project]
    exact D.output_diff H U he hx
  refine ⟨hK, by rw [he _ hP, D.scale_project, hz], ?_⟩
  rw [h.fderiv_eq, fderiv_comp _ hd D.scale.differentiableAt, D.scale_project, D.scale.fderiv]
  exact hr.comp D.scale_bijective

end ProductChart

abbrev RealPoly (n m : ℕ) := MvPolynomial (Fin n ⊕ Fin m) ℝ

/-- A real polynomial test in the original coordinates and the real
values of the graph generators. -/
def realGraphSystem (f : Fin m → Space n → ℂ) (p : Fin n → RealPoly n m)
    (x : RealSpace n) (j : Fin n) : ℝ :=
  eval (Sum.elim x (fun i => (f i (liftReal x)).re)) (p j)

def complexTests (p : Fin n → RealPoly n m) (hd : ∀ j, (p j).totalDegree ≤ d) :
    Annular.Tests (Fin n) m d where
  test j := MvPolynomial.map Complex.ofRealHom (p j)
  degree_le j := (Finset.sup_mono (support_map_subset Complex.ofRealHom (p j))).trans (hd j)

theorem graphSystem_real {f : Fin m → Space n → ℂ} (hg : ∀ i, GraphBudget C δ (f i) k)
    (p : Fin n → RealPoly n m) (hd : ∀ j, (p j).totalDegree ≤ d)
    {x : RealSpace n} (hx : x ∈ C.realDomain) :
    graphSystem f (complexTests p hd) (liftReal x) = liftReal (realGraphSystem f p x) := by
  let w := Sum.elim x (fun i => (f i (liftReal x)).re)
  have he : Sum.elim (liftReal x) (fun i => f i (liftReal x)) = Complex.ofRealHom ∘ w := by
    funext u
    cases u with
    | inl j => rfl
    | inr i =>
      have h := hg i
      have hreal := h.2.2.2.2.1 x (C.realDomain_subset_extend h.1 h.2.1.le hx)
      exact Complex.ext rfl hreal
  funext j
  change eval _ (MvPolynomial.map Complex.ofRealHom (p j)) = Complex.ofRealHom (eval w (p j))
  rw [he, MvPolynomial.map_eval]


def realGraphZeros (C : Cell n) (f : Fin m → Space n → ℂ) (p : Fin n → RealPoly n m) :
    Set (RealSpace n) :=
  {x | x ∈ C.realDomain ∧ realGraphSystem f p x = 0 ∧
    DifferentiableAt ℝ (realGraphSystem f p) x ∧ Function.Injective (fderiv ℝ (realGraphSystem f p) x)}

/-- An arbitrary finite sample of regular real zeros maps
injectively to regular complex zeros on a normalized product. -/
theorem real_graph_counts (hm : 0 < m) {f : Fin m → Space n → ℂ}
    (hg : ∀ i, GraphBudget C δ (f i) k) (hc : C.fixedRadii δ)
    (p : Fin n → RealPoly n m) (hd : ∀ j, (p j).totalDegree ≤ d) (S : Finset (RealSpace n))
    (hs : (↑S : Set (RealSpace n)) ⊆ realGraphZeros C f p) :
    ∃ a ≤ n, RegularCounts n a (Join.format m k) (d * k) S.card := by
  classical
  let T := complexTests p hd
  obtain ⟨D, M, H, U, he⟩ := normalized_graph_system hm hg hc T
  let ψ := D.project ∘ liftReal
  have hi : Function.Injective ψ := D.project_injective.comp complexify_injective
  have ht (z : Space n) (hz : z ∈ S.image ψ) : H.IsRegularZero U z := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx', hzero, hdiff, hreg⟩ := hs hx
    have hreal : graphSystem f T ∘ liftReal =ᶠ[nhds x] liftReal ∘ realGraphSystem f p := by
      filter_upwards [D.isOpen_realDomain.mem_nhds hx'] with v hv
      exact graphSystem_real hg p hd hv
    have hc' := real_mem_domain C hx'
    have hder := complexification_deriv (D.output_diff H U he hc') hdiff hreal
    apply D.regular H U he hc' _ (bijective_complexification _ _ hder hreg)
    exact hreal.eq_of_nhds.trans (by simp [hzero, liftReal, funext_iff])
  refine ⟨D.product.euler.card, by simpa using Finset.card_le_univ D.product.euler, ?_⟩
  simpa only [Fintype.card_fin, Finset.card_image_of_injective S hi] using
    RegularCounts.mk H U (S.image ψ) ht

def graphExponent (E : ℕ → ℕ) (m k : ℕ) := (k + 1) * E (Join.format m k)

theorem graphExponent_primrec {E : ℕ → ℕ} (h : Primrec E) : Primrec₂ (graphExponent E) :=
  Primrec.nat_mul.comp₂ (Primrec.succ.comp₂ .right) (h.comp₂ Join.format_primrec)

private theorem absorb (d k : ℕ) : d * k + 2 ≤ (d + 2) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      d * (k + 1) + 2 ≤ (d * k + 2) * (d + 2) := by
        rw [mul_add, mul_one, add_mul, mul_add]
        omega
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

/-- A normalized regular count implies a bound polynomial in the
original test degree. The normalized count itself is an input. -/
theorem real_graph_bound {E : ℕ → ℕ}
    (hb : ∀ n a B d N, RegularCounts n a B d N → N ≤ ((d : ℝ) + 2) ^ E B)
    (hm : 0 < m) {f : Fin m → Space n → ℂ}
    (hg : ∀ i, GraphBudget C δ (f i) k) (hc : C.fixedRadii δ)
    (p : Fin n → RealPoly n m) (hd : ∀ j, (p j).totalDegree ≤ d) :
    (realGraphZeros C f p).Finite ∧
      (realGraphZeros C f p).ncard ≤ (d + 2) ^ graphExponent E m k := by
  apply finite_of_bounded_samples
  intro S hS
  obtain ⟨a, _, ha⟩ := real_graph_counts hm hg hc p hd S hS
  have ht := hb _ _ _ _ _ ha
  have h : S.card ≤ (d * k + 2) ^ E (Join.format m k) := by exact_mod_cast ht
  rw [graphExponent, pow_mul]
  exact h.trans (Nat.pow_le_pow_left (absorb d k) _)

end LN

end

end SharpLN
