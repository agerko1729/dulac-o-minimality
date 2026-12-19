module

public import SharpLN.GraphProducts
import Mathlib.Tactic.Linarith

/-!
# Independent products of normalized differential chains

The common extension charges only the largest inverse gap.
Independent blocks have zero mixed derivatives, so their
lengths and dimensions add.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Family

noncomputable section

open MvPolynomial SharpLN.Polynomial

variable {a B : ℕ} {X : Type*} {n m : Fin a → ℕ}

def pack (x : ∀ i, Fin (n i) → X) (j : Fin (Join.size n)) :=
  let v := (Join.numbering n).symm j
  x v.1 v.2

def part (x : Fin (Join.size n) → X) (i : Fin a) (j : Fin (n i)) := x (Join.index n i j)

@[simp] theorem at_index (x : ∀ i, Fin (n i) → X) (i : Fin a) (j : Fin (n i)) :
    pack x (Join.index n i j) = x i j := by
  unfold pack Join.index
  rw [Equiv.symm_apply_apply]

@[simp] theorem part_pack (x : ∀ i, Fin (n i) → X) (i : Fin a) : part (pack x) i = x i :=
  funext (at_index x i)

theorem each (j : Fin (Join.size n)) : ∃ (i : Fin a) (q : Fin (n i)), Join.index n i q = j := by
  obtain ⟨⟨i, q⟩, he⟩ := (Join.numbering n).surjective j
  exact ⟨i, q, he⟩

@[simp] theorem index_inj (i : Fin a) (j t : Fin (n i)) :
    Join.index n i j = Join.index n i t ↔ j = t := by simp [Join.index]

theorem index_ne {i j : Fin a} (h : i ≠ j) (q : Fin (n i)) (t : Fin (n j)) :
    Join.index n i q ≠ Join.index n j t := fun he =>
  h (congrArg Sigma.fst ((Join.numbering n).injective he))

theorem part_update (x : Fin (Join.size n) → X) (i : Fin a) (q : Fin (n i)) (w : X) :
    part (Function.update x (Join.index n i q) w) i = Function.update (part x i) q w := by
  funext j
  by_cases he : j = q <;> simp [part, he]

theorem part_update_ne (x : Fin (Join.size n) → X) {i j : Fin a} (h : i ≠ j)
    (q : Fin (n i)) (w : X) : part (Function.update x (Join.index n i q) w) j = part x j := by
  funext t
  exact Function.update_of_ne (index_ne h.symm t q) _ _

theorem size_le (hn : ∀ i, n i ≤ B) : Join.size n ≤ Join.format a B := by
  unfold Join.size Join.States
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin a, B := Finset.sum_le_sum fun i _ => by simpa using hn i
    _ = a * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

variable (A : ∀ i, Product (Fin (n i)))

def product : Product (Fin (Join.size n)) where
  euler := by classical exact Finset.univ.filter (pack fun i j => j ∈ (A i).euler)
  inner := pack fun i => (A i).inner
  nonneg j hj := by
    obtain ⟨i, q, rfl⟩ := each j
    rw [at_index]
    exact (A i).nonneg _ (by simpa using hj)
  le_one j hj := by
    obtain ⟨i, q, rfl⟩ := each j
    rw [at_index]
    exact (A i).le_one _ (by simpa using hj)

@[simp] theorem euler (i : Fin a) (j : Fin (n i)) :
    Join.index n i j ∈ (product A).euler ↔ j ∈ (A i).euler := by simp [product]

@[simp] theorem inner (i : Fin a) (j : Fin (n i)) :
    (product A).inner (Join.index n i j) = (A i).inner j := by simp [product]

theorem inside {z : Fin (Join.size n) → ℂ} {l : ℝ} (hz : z ∈ (product A).P l)
    (i : Fin a) {h : ℝ} (hl : l ≤ h) : part z i ∈ (A i).P h := by
  refine ⟨fun j => (hz.1 _).trans_le hl, fun j hj => ?_⟩
  have ht := hz.2 _ ((euler A i j).mpr hj)
  rw [inner] at ht
  exact ht.trans_le (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

theorem counting {z : Fin (Join.size n) → ℂ} (hz : ∀ i, part z i ∈ (A i).K 1) :
    z ∈ (product A).K 1 := by
  constructor
  · intro j
    obtain ⟨i, q, rfl⟩ := each j
    exact (hz i).1 q
  · intro j hj
    obtain ⟨i, q, rfl⟩ := each j
    rw [inner]
    exact (hz i).2 q ((euler A i q).mp hj)

theorem deriv_same (z : Fin (Join.size n) → ℂ) (i : Fin a) (q : Fin (n i))
    (f : (Fin (n i) → ℂ) → ℂ) :
    (product A).D (Join.index n i q) (fun z => f (part z i)) z =
      (A i).D q f (part z i) := by
  simp only [Product.D, euler, part_update]
  rfl

theorem deriv_other (z : Fin (Join.size n) → ℂ) {i j : Fin a} (h : i ≠ j)
    (q : Fin (n i)) (f : (Fin (n j) → ℂ) → ℂ) :
    (product A).D (Join.index n i q) (fun z => f (part z j)) z = 0 := by
  simp [Product.D, part_update_ne _ h]

def relabel (n m : Fin a → ℕ) (i : Fin a) : Fin (n i) ⊕ Fin (m i) → Fin (Join.size n) ⊕ Fin (Join.size m) :=
  Sum.map (Join.index n i) (Join.index m i)

def embed (i : Fin a) (p : Poly (Fin (n i)) (m i)) : Poly (Fin (Join.size n)) (Join.size m) :=
  eval₂ C (fun j => MvPolynomial.X (relabel n m i j)) p

theorem degree (i : Fin a) (p : Poly (Fin (n i)) (m i)) :
    (embed i p).totalDegree ≤ p.totalDegree := by
  have ht (j) : ((MvPolynomial.X (relabel n m i j)) : Poly (Fin (Join.size n)) (Join.size m)).totalDegree ≤ 1 := by simp
  simpa only [embed, mul_one] using degree_subst p _ ht

theorem norm (i : Fin a) (p : Poly (Fin (n i)) (m i)) :
    norm₁ (embed i p) ≤ norm₁ p := by
  have ht (j) : norm₁ ((MvPolynomial.X (relabel n m i j)) : Poly (Fin (Join.size n)) (Join.size m)) ≤ 1 := by simp
  simpa only [embed, one_pow, mul_one] using norm₁_subst_le p _ le_rfl ht

variable {A} {l : Fin a → ℝ} {k : Fin a → ℕ} (G : ∀ i, Chain (A i) (l i) (m i) (k i))

def val (z : Fin (Join.size n) → ℂ) := pack fun i => (G i).val (part z i)

theorem onGraph_embed (i : Fin a) (P : Poly (Fin (n i)) (m i)) (z : Fin (Join.size n) → ℂ) :
    onGraph (embed i P) (val G) z = onGraph P (G i).val (part z i) := by
  let y := Sum.elim z (val G z)
  have he : (eval y).comp C = RingHom.id ℂ := by ext c; simp
  have ht (u : Fin (n i) ⊕ Fin (m i)) :
      eval y ((fun j => MvPolynomial.X (relabel n m i j)) u) = Sum.elim (part z i) ((G i).val (part z i)) u := by
    cases u <;> simp [relabel, y, part, val]
  change eval y (eval₂ C (fun j => MvPolynomial.X (relabel n m i j)) P) = _
  rw [eval_eval₂, he, funext ht, eval₂_id]
  rfl

def rule : Fin (Join.size n) → Fin (Join.size m) → Poly (Fin (Join.size n)) (Join.size m) :=
  pack fun i q => pack fun j t => if h : i = j then embed j ((G j).rule (h ▸ q) t) else 0

@[simp] theorem rule_same (i : Fin a) (q : Fin (n i)) (t : Fin (m i)) :
    rule G (Join.index n i q) (Join.index m i t) = embed i ((G i).rule q t) := by simp [rule]

theorem rule_ne {i j : Fin a} (h : i ≠ j) (q : Fin (n i)) (t : Fin (m j)) :
    rule G (Join.index n i q) (Join.index m j t) = 0 := by simp [rule, h]

def buffer (B : ℕ) : ℝ := 1 + 1 / B

variable (hB : 2 ≤ B) (hk : ∀ i, k i ≤ B)

include G hB hk in
theorem le_buffer (i : Fin a) : buffer B ≤ l i := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := sub_pos.mpr (G i).enlarged
  have hh := ((G i).gap_le).trans (Nat.cast_le.mpr (hk i))
  have ht : 1 / (B : ℝ) ≤ l i - 1 := (div_le_iff₀ hb).mpr (by simpa [mul_comm] using (div_le_iff₀ hl).mp hh)
  unfold buffer
  linarith

include hk in
theorem level (i : Fin a) : k i ≤ Join.format a B := (hk i).trans (Join.le_format a B)

def combine {M : ℕ} (hM : B ≤ M) (hd : Join.size n ≤ M) (hl : Join.size m ≤ M) :
    Chain (product A) (buffer B) (Join.size m) M where
  format_ge := hB.trans hM
  dim_le := by simpa using hd
  length_le := hl
  enlarged := by
    have : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
    exact lt_add_of_pos_right 1 (one_div_pos.mpr this)
  gap_le := by
    rw [buffer, add_sub_cancel_left, one_div_one_div]
    exact Nat.cast_le.mpr hM
  val := val G
  rule := rule G
  holomorphic z hz := by
    apply differentiableAt_pi.mpr
    intro j
    obtain ⟨i, q, rfl⟩ := each j
    simp only [val, at_index]
    have ht := (G i).holomorphic _ (inside A hz i (le_buffer G hB hk i))
    have hs : DifferentiableAt ℂ (fun y => part y i) z :=
      differentiableAt_pi.mpr fun j => differentiableAt_apply _ _
    exact (differentiableAt_pi.mp ht q).comp z hs
  bounded z hz j := by
    obtain ⟨i, q, rfl⟩ := each j
    rw [val, at_index]
    exact ((G i).bounded _ (inside A hz i (le_buffer G hB hk i)) q).trans (Nat.cast_le.mpr ((hk i).trans hM))
  degree_le u v := by
    obtain ⟨i, q, rfl⟩ := each u
    obtain ⟨j, t, rfl⟩ := each v
    by_cases he : i = j
    · subst j
      rw [rule_same]
      exact (degree _ _).trans (((G i).degree_le q t).trans ((hk i).trans hM))
    · simp [rule_ne G he]
  norm_le u v := by
    obtain ⟨i, q, rfl⟩ := each u
    obtain ⟨j, t, rfl⟩ := each v
    by_cases he : i = j
    · subst j
      rw [rule_same]
      exact (norm _ _).trans (((G i).norm_le q t).trans (Nat.cast_le.mpr ((hk i).trans hM)))
    · simp [rule_ne G he]
  ode z hz u v := by
    obtain ⟨i, q, rfl⟩ := each u
    obtain ⟨j, t, rfl⟩ := each v
    have ht (z) : val G z (Join.index m j t) = (G j).val (part z j) t := by simp [val]
    simp only [ht]
    by_cases he : i = j
    · subst j
      rw [rule_same, onGraph_embed, deriv_same A z i q (fun v => (G i).val v t)]
      exact (G i).ode _ (inside A hz i (le_buffer G hB hk i)) q t
    · rw [rule_ne G he, deriv_other A z he q (fun v => (G j).val v t)]
      simp [onGraph]

def chain : Chain (product A) (buffer B) (Join.size m) (Join.format a B) :=
  combine G hB hk (Join.le_format _ _)
    (size_le fun i => (show n i ≤ k i by simpa using (G i).dim_le).trans (hk i))
    (size_le fun i => (G i).length_le.trans (hk i))

end

end SharpLN.Annular.Family
