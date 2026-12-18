module

public import SharpLN.IndividualRegrading
public import SharpLN.ConstantProduct

/-!
# LN presentations with a single final rounding

Use real-valued bounds throughout the recursive format calculation.
Chain functions need only be analytic within their complex cell.
The order of the original radii is required throughout the extended
base. The reality conditions are imposed on the nominal real cell.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.OriginalCost

open SharpLN.Polynomial (norm₁ norm₁_nonneg)

noncomputable section

variable {n N k : ℕ} {C : Cell n} {f : Space n → ℂ} {c t δ : ℝ}

structure Family (C : Cell n) (N : ℕ) where
  value : Space n → Space N
  rule : Fin N → Fin n → MvPolynomial (Fin N) ℂ
  supBound : ℝ
  sup_nonneg : 0 ≤ supBound
  bounded : ∀ z ∈ C.domain, ∀ i, ‖value z i‖ ≤ supBound
  analytic : ∀ i, AnalyticOn ℂ (fun z => value z i) C.domain
  eqn : ∀ z ∈ C.domain, ∀ i j,
    C.frame z j * deriv (fun t => value (Function.update z j t) i) (z j) =
      MvPolynomial.eval (value z) (rule i j)

def Family.weight (G : Family C N) : ℝ :=
  (n : ℝ) + N + (∑ i, ∑ j, ((G.rule i j).totalDegree + norm₁ (G.rule i j))) + G.supBound

def output (C : Cell n) (c : ℝ) (f : Space n → ℂ) (t : ℝ) : Prop :=
  if n = 0 then ∀ z ∈ C.domain, ‖f z‖ ≤ t
  else ∃ (N : ℕ) (G : Family C N) (p : MvPolynomial (Fin N) ℂ),
    (∀ z ∈ C.domain, f z = MvPolynomial.eval (G.value z) p) ∧
    c + G.weight + p.totalDegree + norm₁ p ≤ t

def radii (C : Cell n) (c : ℝ) (F : Fiber n) (u : ℝ) : Prop := match F with
  | .point => 0 ≤ u
  | .disc r => output C c (fun _ => r) u
  | .punctured r => output C c r u
  | .annulus l r => ∃ i j : ℝ, output C c l i ∧ output C c r j ∧ i+j ≤ u

def cell : {n : ℕ} → Cell n → ℝ → Prop
  | _, .nil, c => 1 ≤ c
  | _, .snoc C F, t => (∀ z ∈ C.domain, F.orderedAt z) ∧
    ∃ c u : ℝ, cell C c ∧ radii C c F u ∧ 1+c+u ≤ t

structure Graph (C : Cell n) (δ : ℝ) (f : Space n → ℂ) (t : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < 1
  ordered : C.orderedOnExtension δ
  real : C.real
  image : ∀ x ∈ C.realDomain, (f (liftReal x)).im = 0
  price : ∃ c, cell (C.extend δ) c ∧ output (C.extend δ) c f t

def charge (t δ : ℝ) : ℕ := ⌈t + 1/(1-δ)⌉₊

theorem Family.weight_nonneg (G : Family C N) : 0 ≤ G.weight := by
  have hp : 0 ≤ ∑ i, ∑ j, ((G.rule i j).totalDegree + norm₁ (G.rule i j)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (Nat.cast_nonneg _) (norm₁_nonneg _)
  exact add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp) G.sup_nonneg

theorem output_lower (h : output C c f t) (hn : n ≠ 0) : c ≤ t := by
  rw [output,ite_eq_right hn] at h
  obtain ⟨_,G,p,_,h⟩ := h
  linarith [G.weight_nonneg,Nat.cast_nonneg (α := ℝ) p.totalDegree,norm₁_nonneg p]

theorem output_nonneg (h : output C c f t) (hc : 0 ≤ c) : 0 ≤ t := by
  by_cases hn : n = 0
  · subst n
    cases C
    exact (norm_nonneg _).trans (h 0 (Set.mem_univ _))
  exact hc.trans (output_lower h hn)

theorem radii_nonneg {F : Fiber n} (h : radii C c F t) (hc : 0 ≤ c) : 0 ≤ t := by
  cases F with
  | point => exact h
  | disc | punctured => exact output_nonneg h hc
  | annulus =>
    obtain ⟨_,_,hi,hj,hij⟩ := h
    exact (add_nonneg (output_nonneg hi hc) (output_nonneg hj hc)).trans hij

theorem cell_nonneg (h : cell C c) : 0 ≤ c := by
  induction C generalizing c with
  | nil => exact zero_le_one.trans h
  | snoc C F ih =>
    obtain ⟨_,a,b,ha,hb,ht⟩ := h
    exact (add_nonneg (add_nonneg zero_le_one (ih ha)) (radii_nonneg hb (ih ha))).trans ht

theorem output_individual (h : output C c f t) (hc : 0 ≤ c) (ht : t ≤ (k : ℝ))
    (hs : Individual.cell C k) : Individual.output C f k := by
  by_cases hn : n = 0
  · rw [output,ite_eq_left hn] at h
    rw [Individual.output,ite_eq_left hn]
    exact fun z hz => (h z hz).trans ht
  rw [output,ite_eq_right hn] at h
  rw [Individual.output,ite_eq_right hn]
  obtain ⟨N,G,p,he,h⟩ := h
  have hb := Individual.cell_budget hs (le_max_left n k) (le_max_right n k)
  let B := Chain.ofWithin G.value G.rule G.supBound G.sup_nonneg hb G.bounded G.analytic G.eqn
  change c + B.weight + p.totalDegree + norm₁ p ≤ t at h
  have hw := B.sup_nonneg.trans B.sup_le_weight
  have hd := Nat.cast_nonneg (α := ℝ) p.totalDegree
  have hp := norm₁_nonneg p
  have hB : B.weight ≤ (k : ℝ) := by linarith
  refine ⟨N,B,p,⟨?_,B.sup_le_weight.trans hB,?_,?_,?_,by linarith⟩,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    linarith [B.length_le_weight,Nat.cast_nonneg (α := ℝ) n]
  · intro i j
    exact Nat.cast_le.mp ((le_add_of_nonneg_right (norm₁_nonneg _)).trans ((B.rule_le_weight i j).trans hB))
  · intro i j
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans ((B.rule_le_weight i j).trans hB)
  · exact Nat.cast_le.mp (show (p.totalDegree : ℝ) ≤ k by linarith)
  · intro z hz
    rw [show B.value z = G.value z from congrArg G.value (Cell.freeze_eq hz),he z hz]

theorem radii_individual {F : Fiber n} (h : radii C c F t)
    (hc : 0 ≤ c) (ht : t ≤ (k : ℝ)) (hs : Individual.cell C k) : Individual.radii C F k := by
  cases F with
  | point => exact trivial
  | disc | punctured => exact output_individual h hc ht hs
  | annulus =>
    obtain ⟨i,j,hi,hj,hij⟩ := h
    exact ⟨output_individual hi hc (by linarith [output_nonneg hj hc]) hs,
      output_individual hj hc (by linarith [output_nonneg hi hc]) hs⟩

theorem cell_individual (h : cell C c) (hc : c ≤ (k : ℝ)) : Individual.cell C k := by
  induction C generalizing c with
  | nil => exact trivial
  | snoc C F ih =>
    obtain ⟨ho,a,b,ha,hb,ht⟩ := h
    have h₁ := cell_nonneg ha
    have h₂ := radii_nonneg hb h₁
    have hs := ih ha (by linarith)
    exact ⟨ho,hs,radii_individual hb h₁ (by linarith) hs⟩

theorem Graph.individual (h : Graph C δ f t) : Individual.Data C δ f (charge t δ) := by
  obtain ⟨c,hc,hf⟩ := h.price
  have hs := cell_nonneg hc
  have ht := output_nonneg hf hs
  have he : t + 1/(1-δ) ≤ (charge t δ : ℝ) := Nat.le_ceil _
  have hd : 0 ≤ 1/(1-δ) := one_div_nonneg.mpr (sub_nonneg.mpr h.lt.le)
  have hu : Individual.cell (C.extend δ) (charge t δ) := by
    by_cases hn : n = 0
    · subst n
      cases C
      exact trivial
    exact cell_individual hc (by linarith [output_lower hf hn])
  exact ⟨h.pos,h.lt,h.ordered,h.real,h.image,by linarith,hu,output_individual hf hs (by linarith) hu⟩

def Family.ofChain (B : Chain C N) : Family C N where
  value := B.value
  rule := B.rule
  supBound := B.supBound
  sup_nonneg := B.sup_nonneg
  bounded := B.bounded
  analytic := fun i z hz => (B.analytic z hz i).analyticWithinAt
  eqn := B.eqn

theorem output_of_budget {u : ℕ} (h : FunctionBudget C u f k) : output C u f k := by
  by_cases hn : n = 0
  · rw [output,ite_eq_left hn]
    rwa [FunctionBudget,ite_eq_left hn] at h
  rw [output,ite_eq_right hn]
  rw [FunctionBudget,ite_eq_right hn] at h
  obtain ⟨N,B,p,hv,hb⟩ := h
  exact ⟨N,Family.ofChain B,p,hv,hb⟩

theorem radii_of_budget {u : ℕ} {F : Fiber n} (h : F.budget C u k) : radii C u F k := by
  cases F with
  | point => exact Nat.cast_nonneg _
  | disc | punctured => exact output_of_budget h
  | annulus =>
    obtain ⟨i,j,hi,hj,hij⟩ := h
    exact ⟨i,j,output_of_budget hi,output_of_budget hj,by exact_mod_cast hij⟩

theorem cell_of_budget (h : C.budget k) : cell C k := by
  induction C generalizing k with
  | nil =>
    change 1 ≤ (k : ℝ)
    exact_mod_cast (show 1 ≤ k from h)
  | snoc C F ih =>
    obtain ⟨ho,a,b,ha,hb,ht⟩ := h
    exact ⟨ho,a,b,ih ha,radii_of_budget hb,by exact_mod_cast ht⟩

theorem graph_of_budget (h : GraphBudget C δ f k) : ∃ t, Graph C δ f t ∧ charge t δ ≤ k := by
  obtain ⟨hp,hq,ho,hc,hf,u,v,hu,hv,hk⟩ := GraphBudget.original_iff.mp h
  exact ⟨v,⟨hp,hq,ho,hc,hf,u,cell_of_budget hu,output_of_budget hv⟩,Nat.ceil_le.mpr hk⟩

theorem graph_iff : (∃ t : ℝ, Graph C δ f t) ↔ ∃ k, GraphBudget C δ f k := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,h.individual.graph_budget (le_max_left n (charge t δ)) (le_max_right n (charge t δ))⟩
  · rintro ⟨k,h⟩
    obtain ⟨t,ht,_⟩ := graph_of_budget h
    exact ⟨t,ht⟩

/-- An upper bound on the infimum over presentations is enough.
This also permits giving one actual presentation. -/
def AtMost (C : Cell n) (δ : ℝ) (f : Space n → ℂ) (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t, Graph C δ f t ∧ t + 1/(1-δ) ≤ (k : ℝ) + ε

theorem Graph.atMost (h : Graph C δ f t) : AtMost C δ f (charge t δ) :=
  fun _ he => ⟨t,h,(Nat.le_ceil _).trans (le_add_of_nonneg_right he.le)⟩

theorem AtMost.exists_graph (h : AtMost C δ f k) : ∃ t, Graph C δ f t ∧ charge t δ ≤ k+1 := by
  obtain ⟨t,ht,hk⟩ := h 1 zero_lt_one
  exact ⟨t,ht,Nat.ceil_le.mpr (by simpa only [Nat.cast_add,Nat.cast_one] using hk)⟩

end

end SharpLN.LN.OriginalCost
