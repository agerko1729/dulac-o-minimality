module

public import SharpLN.IntrinsicChains
public import SharpLN.Regrading

/-!
# Integer bounds supplied separately for each LN presentation

The recursive total budget can be larger than a bound on
the measurements separately. Bound that increase using
only the maximum of the arity and the individual bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Individual

open SharpLN.Polynomial (norm₁)

noncomputable section

variable {n N k F : ℕ}

structure Control {C : Cell n} (G : Chain C N) (p : MvPolynomial (Fin N) ℂ) (k : ℕ) : Prop where
  length : N ≤ k
  supremum : G.supBound ≤ k
  rule_degree : ∀ i j, (G.rule i j).totalDegree ≤ k
  rule_norm : ∀ i j, norm₁ (G.rule i j) ≤ k
  degree : p.totalDegree ≤ k
  norm : norm₁ p ≤ k

def output (C : Cell n) (f : Space n → ℂ) (k : ℕ) : Prop :=
  if n = 0 then ∀ z ∈ C.domain, ‖f z‖ ≤ k
  else ∃ (N : ℕ) (G : Chain C N) (p : MvPolynomial (Fin N) ℂ),
    Control G p k ∧ ∀ z ∈ C.domain, f z = MvPolynomial.eval (G.value z) p

def radii (C : Cell n) (f : Fiber n) (k : ℕ) : Prop := match f with
  | .point => True
  | .disc r => output C (fun _ => r) k
  | .punctured r => output C r k
  | .annulus l r => output C l k ∧ output C r k

def cell : {n : ℕ} → Cell n → ℕ → Prop
  | _, .nil, _ => True
  | _, .snoc C f, k => (∀ z ∈ C.domain, f.orderedAt z) ∧ cell C k ∧ radii C f k

structure Data (C : Cell n) (δ : ℝ) (f : Space n → ℂ) (k : ℕ) : Prop where
  pos : 0 < δ
  lt : δ < 1
  ordered : C.orderedOnExtension δ
  real : C.real
  image : ∀ x ∈ C.realDomain, (f (liftReal x)).im = 0
  gap : 1/(1-δ) ≤ k
  domain : cell (C.extend δ) k
  value : output (C.extend δ) f k

def price (F : ℕ) := 5*F + 2*F^3
def total (n F : ℕ) := (2*price F + 4)^(n+1)
def bound (F : ℕ) := total F F + price F + F

theorem price_mono : Monotone price := by intro a b h; unfold price; gcongr

theorem total_mono {m : ℕ} (hm : n ≤ m) (hk : k ≤ F) : total n k ≤ total m F := by
  unfold total
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ (price_mono hk)) _) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem bound_mono : Monotone bound :=
  fun _ _ h => Nat.add_le_add (Nat.add_le_add (total_mono h h) (price_mono h)) h

theorem bound_primrec : Primrec bound := by
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec price :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id)
      (Primrec.nat_mul.comp (.const _) (hp.comp .id (.const 3)))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp
    (hp.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) h) (.const _)) Primrec.succ) h) .id

variable {C : Cell n} {f : Space n → ℂ} {δ : ℝ}

theorem output_budget {c : ℕ} (h : output C f k) (hn : n ≤ F) (hk : k ≤ F) :
    FunctionBudget C c f (c + price F) := by
  by_cases hz : n = 0
  · rw [FunctionBudget,ite_eq_left hz]
    rw [output,ite_eq_left hz] at h
    exact fun x hx => (h x hx).trans (Nat.cast_le.mpr (by unfold price; omega))
  rw [FunctionBudget,ite_eq_right hz]
  rw [output,ite_eq_right hz] at h
  obtain ⟨N,G,p,h,he⟩ := h
  refine ⟨N,G,p,he,?_⟩
  have h₁ : (n : ℝ) ≤ F := Nat.cast_le.mpr hn
  have h₂ : (N : ℝ) ≤ F := Nat.cast_le.mpr (h.length.trans hk)
  have h₃ : (k : ℝ) ≤ F := Nat.cast_le.mpr hk
  have h₄ : (p.totalDegree : ℝ) ≤ F := Nat.cast_le.mpr (h.degree.trans hk)
  have hr (i : Fin N) (j : Fin n) : ((G.rule i j).totalDegree : ℝ) + norm₁ (G.rule i j) ≤ 2*F :=
    (add_le_add (Nat.cast_le.mpr ((h.rule_degree i j).trans hk)) ((h.rule_norm i j).trans h₃)).trans_eq (two_mul _).symm
  have hsum : (∑ i, ∑ j, ((G.rule i j).totalDegree + norm₁ (G.rule i j))) ≤ 2*(F : ℝ)^3 := by
    calc
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin n, 2*(F : ℝ) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hr i j))
      _ = (N : ℝ) * (n * (2*F)) := by simp
      _ ≤ (F : ℝ) * (F * (2*F)) := by gcongr
      _ = _ := by ring
  unfold price Chain.weight
  push_cast
  linarith only [h₁,h₂,h₃,h₄,hsum,h.norm,h.supremum]

theorem cell_budget (h : cell C k) (hn : n ≤ F) (hk : k ≤ F) : C.budget (total n F) := by
  induction C with
  | nil => simp [total,Cell.budget]
  | @snoc n C f ih =>
    let m := total n F
    have hm : 0 < m := pow_pos (by omega) _
    let r := m + price F
    have hh : ∃ j ≤ 2*r, f.budget C m j := by
      cases f with
      | point => exact ⟨0,by omega,trivial⟩
      | disc | punctured => exact ⟨r,by omega,output_budget h.2.2 (by omega) hk⟩
      | annulus => exact ⟨2*r,le_rfl,r,r,output_budget h.2.2.1 (by omega) hk,
          output_budget h.2.2.2 (by omega) hk,by omega⟩
    obtain ⟨j,hj,hb⟩ := hh
    refine ⟨h.1,m,j,ih h.2.1 (by omega),hb,?_⟩
    rw [show total (n+1) F = m * (2*price F+4) from pow_succ _ _]
    unfold r at hj
    nlinarith

theorem Data.graph_budget (h : Data C δ f k) (hn : n ≤ F) (hk : k ≤ F) :
    GraphBudget C δ f (bound F) := by
  refine GraphBudget.of_real h.pos h.lt h.ordered h.real h.image (cell_budget h.domain hn hk)
    (output_budget h.value hn hk) ?_
  have h₁ := h.gap.trans (Nat.cast_le.mpr hk)
  have h₂ : (total n F : ℝ) ≤ total F F := Nat.cast_le.mpr (total_mono hn le_rfl)
  unfold bound
  push_cast
  linarith

end

end SharpLN.LN.Individual
