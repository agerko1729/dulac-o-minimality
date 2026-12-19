module

public import SharpPfaffian.Geometry.Prepare
public import SharpPfaffian.Geometry.ScalarCharges
public import SharpPfaffian.Tower.System
public import SharpPfaffian.Chain.Substitution

@[expose] public section

/-!
# Joint bounds for the stages of analytic branch substitution

These estimates use the already constructed scalar tower.
Its rates are primitive recursive jointly in depth and
format. Only a single row of a solution is prepared at
each stage.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Tower Set

set_option autoImplicit false

noncomputable section

variable {A : Assignment} (T : System A)

theorem rowFormat_primrec : Primrec rowFormat := Primrec.nat_mul.comp (.const 32) .succ

theorem rowFormat_mono : Monotone rowFormat :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

theorem prepareFormat_mono {u : ℕ → ℕ} (hu : Monotone u) : Monotone (prepareFormat u) :=
  rowFormat_mono.comp ((branchFormat_mono hu).comp rowFormat_mono)

theorem prepareExponent_mono {u : ℕ → ℕ} (pu : Primrec u) (hu : Monotone u) :
    Monotone (prepareExponent u u) := by
  have he := (Controlled.query.branch pu hu).mono hu
  exact fun _ _ h => Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.add_le_add_right (rowFormat_mono h) 2) (he (rowFormat_mono h))) 2)
    (prepareFormat_mono hu h)

def branchStep (i F : ℕ) :=
  prepareFormat (T.rate i) F+(F+2)*prepareExponent (T.rate i) (T.rate i) F

theorem branchStep_large (i F : ℕ) : F ≤ branchStep T i F :=
  (prepareFormat_large _ _).trans (Nat.le_add_right _ _)

theorem branchStep_mono (i : ℕ) : Monotone (branchStep T i) := by
  have pu : Primrec (T.rate i) := T.pr.comp (.const i) .id
  have mu : Monotone (T.rate i) := fun _ _ h => T.mono le_rfl h
  exact fun _ _ h => Nat.add_le_add (prepareFormat_mono mu h)
    (Nat.mul_le_mul (Nat.add_le_add_right h _) (prepareExponent_mono pu mu h))

theorem branchStep_primrec : Primrec₂ (branchStep T) := by
  have pp : Primrec₂ (fun i => padded (T.rate i)) :=
    Primrec.nat_add.comp₂
      (Primrec.nat_add.comp₂ T.pr (Primrec.nat_mul.comp₂ (.const 16) .right)) (.const 16)
  have pa : Primrec₂ (fun i => secondFormat (T.rate i)) :=
    Primrec.nat_mul.comp₂ (.const 16) (Primrec.succ.comp₂ pp)
  have pb : Primrec₂ (fun i => branchFormat (T.rate i)) := pp.comp₂ .left pa
  have ps : Primrec₂ (fun i F => 2*T.rate i F+secondFormat (T.rate i) F+2) :=
    Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (.const 2) T.pr) pa) (.const 2)
  have pe : Primrec₂ (fun i => branchExponent (T.rate i) (T.rate i)) :=
    Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (.const 3) (Primrec.nat_add.comp₂ ps
      (Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (.const 2) ps) (.const 3))
        (T.pr.comp₂ .left pa)))) (.const 2)
  have pf : Primrec₂ (fun i => prepareFormat (T.rate i)) :=
    rowFormat_primrec.comp₂ (pb.comp₂ .left (rowFormat_primrec.comp₂ .right))
  have pq : Primrec₂ (fun i => prepareExponent (T.rate i) (T.rate i)) :=
    Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂
      (Primrec.nat_add.comp₂ (rowFormat_primrec.comp₂ .right) (.const 2))
      (pe.comp₂ .left (rowFormat_primrec.comp₂ .right))) (.const 2)) pf
  exact Primrec.nat_add.comp₂ pf (Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ .right (.const 2)) pq)

def rowBudget (F j : ℕ) : ℕ := Nat.rec (F+1) (branchStep T) j

theorem rowBudget_depth (F : ℕ) : Monotone (rowBudget T F) :=
  monotone_nat_of_le_succ fun i => branchStep_large T i _

theorem rowBudget_format (j : ℕ) : Monotone (fun F => rowBudget T F j) := by
  intro a b h
  induction j with
  | zero => exact Nat.succ_le_succ h
  | succ j ih => exact branchStep_mono T j ih

def analyticRate (F : ℕ) := rowBudget T F F

theorem analyticRate_primrec : Primrec (analyticRate T) := by
  have h : Primrec₂ (rowBudget T) := Primrec.nat_rec .succ ((branchStep_primrec T).comp₂
    (Primrec.fst.comp₂ .right) (Primrec.snd.comp₂ .right))
  exact h.comp .id .id

theorem analyticRate_mono : Monotone (analyticRate T) :=
  fun _ _ h => (rowBudget_format T _ h).trans (rowBudget_depth T _ h)

theorem analyticRate_large (F : ℕ) : F+1 ≤ analyticRate T F := rowBudget_depth T _ (Nat.zero_le F)

end
end SharpLN.Triangular


/-!
# Analytic systems with locally triangular branches

The solution need only be continuously differentiable.
The full rule of a row is analytic and depends locally
on the prefix around each attained point.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Tower Set

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {p n F D : ℕ}

structure AnalyticSystem (A : Assignment) (G : Set (RealSpace p)) (g : RealSpace p → RealSpace n)
    (F D : ℕ) : Prop where
  arity : p+n ≤ F
  positive : 0 < D
  open_set : IsOpen G
  solution : ∀ x ∈ G, ContDiffAt ℝ 1 g x
  domain : Cost A p G F D
  row : ∀ i, ∃ W q, AnalyticRow A G g i W q F D

namespace AnalyticSystem

variable {G : Set (RealSpace p)} {g : RealSpace p → RealSpace n} (h : AnalyticSystem A G g F D)

/-- Forget the rules for the purpose of reading joint graph
and output formulas. These auxiliary coefficients are uncharged. -/
def data : Chain.Data p n where
  domain := G
  open_set := h.open_set
  f := g
  solution := h.solution
  rule := fun i k => {
    arity := p
    slot := Sum.inl
    causal := fun _ _ he => by cases he
    domain := G
    value := fun x => ((h.row i).choose_spec.choose) (join (x,g x)) k
  }
  defined := fun _ _ _ hx => hx
  equation := fun i _ hx v => ((h.row i).choose_spec.choose_spec).equation _ hx v

variable (T : System A)

include h

theorem stages (j : ℕ) :
    h.data.budget (T.atom j) j (rowBudget T F j) ((D+2)^rowBudget T F j) := by
  have ha (k) : F+1 ≤ rowBudget T F k := rowBudget_depth T F (Nat.zero_le k)
  have hb (k) : D ≤ (D+2)^rowBudget T F k := by
    have := ha k
    exact (show D ≤ (D+2)^1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hf (k) := (Nat.le_succ F).trans (ha k)
  have hd (k) := (T.base k h.domain).enlarge (hf k) (hb k)
  induction j with
  | zero => exact ⟨hd 0,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ j ih =>
    refine ⟨hd _,fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
    · have hk := rowBudget_depth T F (Nat.le_succ j)
      exact (T.retain (Nat.le_succ j) (ih.2 i hi)).enlarge hk (Nat.pow_le_pow_right (by omega) hk)
    obtain ⟨W,q,hr⟩ := h.row i
    let K := rowBudget T F j
    let L := (D+2)^K
    have hy : AnalyticRow (T.atom j) G g i W q K L :=
      ⟨hr.open_set,(T.base j hr.domain).enlarge (hf j) (hb j),
        fun k => (T.base j (hr.coefficient k)).enlarge (hf j) (hb j),hr.analytic,hr.attained,hr.equation⟩
    have hx : Previous (T.atom j) G g i K L := fun k hk => ih.2 k (lt_of_lt_of_eq hk hi)
    have hp := (Nat.succ_le_succ h.arity).trans (ha j)
    have hs := T.scalar (hy.prepare (T.sharp j).cells h.open_set h.solution hp (hd j) hx)
    exact hs.enlarge (Nat.le_add_right _ _)
      ((power_twice D K _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))

theorem scalar_costs (i : Fin n) :
    Cost (T.atom n) (p+1) (sectionGraph G (fun x => g x i)) (analyticRate T F) ((D+2)^analyticRate T F) := by
  have he : rowBudget T F n ≤ analyticRate T F := rowBudget_depth T F (Nat.le_add_left n p |>.trans h.arity)
  exact ((h.stages T n).2 i i.isLt).enlarge he (Nat.pow_le_pow_right (by omega) he)

end AnalyticSystem
end
end SharpLN.Triangular
