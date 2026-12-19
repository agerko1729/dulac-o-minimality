module

public import SharpLN.BoxFamily
public import SharpLN.ChartData

/-!
# Adjoining one independently rescaled real variable
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Rectangle

noncomputable section

variable {B d : ℕ} (T : Rectangle B)

def enlarge : Rectangle (B+2) where
  dim := T.dim
  length := T.length
  A := T.A
  l := T.l
  chain := LN.Charts.widened T.chain (by omega)
  lo := T.lo
  hi := T.hi
  within := T.within

def unit (B : ℕ) := free 1 (B := B+2) (by omega) (by omega)

theorem line_dim : T.enlarge.dim + (unit B).dim ≤ B + 2 := by
  change T.dim + 1 ≤ B+2
  have : T.dim ≤ B := by simpa using T.chain.dim_le
  omega

theorem line_length : T.enlarge.length + (unit B).length ≤ B + 2 := by
  change T.length + 0 ≤ B+2
  have := T.chain.length_le
  omega

def line := T.enlarge.pair (unit B) T.line_dim T.line_length

theorem line_size : T.line.dim = T.dim + 1 := T.enlarge.pair_dim _ _ _

def projection : T.line.states →ₗ[ℝ] T.states × ℝ where
  toFun x := (T.enlarge.fst (unit B) T.line_dim T.line_length x,
    T.enlarge.snd (unit B) T.line_dim T.line_length x (0 : Fin 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projection_inj : Function.Injective T.projection := by
  intro x y he
  funext j
  obtain ⟨i, t, rfl⟩ := Family.each (n := dims ![T.enlarge, unit B]) j
  fin_cases i
  · exact congrFun (congrArg Prod.fst he) t
  · change Fin 1 at t
    rw [Fin.eq_zero t]
    exact congrArg Prod.snd he

theorem projection_surj : Function.Surjective T.projection := by
  rintro ⟨x, y⟩
  let v : ∀ i : Fin 2, (![T.enlarge, unit B] i).states :=
    Fin.cases x (Fin.cases (fun _ => y) (fun i => i.elim0))
  let z := Family.pack (n := dims ![T.enlarge, unit B]) v
  exact ⟨z, Prod.ext (Family.part_pack v 0) (congrFun (Family.part_pack v 1) (0 : Fin 1))⟩

def splitting : T.line.states ≃L[ℝ] T.states × ℝ :=
  (LinearEquiv.ofBijective T.projection ⟨T.projection_inj, T.projection_surj⟩).toContinuousLinearEquiv

def base : T.line.states →L[ℝ] T.states :=
  (ContinuousLinearMap.fst ℝ _ _).comp T.splitting.toContinuousLinearMap

def last : T.line.states →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp T.splitting.toContinuousLinearMap

def lift (x : T.states) (y : ℝ) := T.splitting.symm (x, y)

@[simp] theorem base_lift (x : T.states) (y : ℝ) : T.base (T.lift x y) = x :=
  congrArg Prod.fst (T.splitting.apply_symm_apply _)

@[simp] theorem last_lift (x : T.states) (y : ℝ) : T.last (T.lift x y) = y :=
  congrArg Prod.snd (T.splitting.apply_symm_apply _)

@[simp] theorem lift_eq (x : T.line.states) : T.lift (T.base x) (T.last x) = x :=
  T.splitting.symm_apply_apply x

theorem base_box {x : T.line.states} (h : x ∈ T.line.box) : T.base x ∈ T.box :=
  (T.enlarge.pair_box (unit B) T.line_dim T.line_length h).1

theorem lift_box {x : T.states} {y : ℝ} (hx : x ∈ T.box) (hy : |y| < 1) : T.lift x y ∈ T.line.box := by
  obtain ⟨z, hz, hx', hy'⟩ := T.enlarge.pair_lift (unit B) T.line_dim T.line_length x (fun _ => y)
    hx (fun _ => abs_lt.mp hy)
  change T.line.states at z
  have hh : T.base z = x := hx'
  have ht : T.last z = y := congrFun hy' (0 : Fin 1)
  rwa [← hh, ← ht, lift_eq]

theorem base_test {f : T.states → ℝ} (h : T.test d f) : T.line.test d (f ∘ T.base) :=
  T.enlarge.fst_test _ _ _ h

theorem last_test (c : ℝ) : T.line.test 1 (fun x => c * T.last x) :=
  T.enlarge.snd_test (unit B) _ _ ((unit B).scaled c (0 : Fin 1))

end

end SharpLN.Annular.Rectangle
