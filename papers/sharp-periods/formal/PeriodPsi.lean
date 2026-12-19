module

public import PeriodBoxes
public import SharpLN.FormulaCopy
public import SharpPeriods.LegendreCost

@[expose] public section

/-!
# The expression filtration and the Legendre graph

Work with the least family closed under the sharp operations. The tuple
charge is the maximum of level and graph arity, as in §2.1.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN.LN SharpLN.Filtration SharpLN.Polynomial

namespace SharpPeriods.Boxes

inductive Leaves : Assignment
  | exp : Leaves 2 expGraph 2 1
  | tuple {n m s k : ℕ} (G : Tuple n m s k) : Leaves (n + m) G.graph (max k (n + m)) 1

abbrev Psi : Assignment := Cost Leaves

local notation "Poly" => MvPolynomial (Fin 6) ℂ

private def product (l : List (Fin 6)) : Poly := (l.map X).prod

private theorem product_bounds (l : List (Fin 6)) :
    (product l).totalDegree ≤ l.length ∧ norm₁ (product l) ≤ 1 := by
  induction l with
  | nil => simp [product]
  | cons i l ih =>
    change (X i * product l).totalDegree ≤ l.length + 1 ∧ norm₁ (X i * product l) ≤ 1
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
    · exact (norm₁_mul_le _ _).trans (by simpa using ih.2)

private def poly (P : List Legendre.Monomial) : Poly :=
  (P.map (fun t => C (t.1 : ℂ) * product t.2)).sum

private theorem poly_eval (P : List Legendre.Monomial) (w : Fin 6 → ℂ) :
    eval w (poly P) = Legendre.evalRule P w := by
  simp [poly, product, Legendre.evalRule, map_list_sum, map_list_prod, List.map_map, Function.comp_def]

private theorem poly_bounds (P : List Legendre.Monomial) (hd : ∀ t ∈ P, t.2.length ≤ 8) :
    (poly P).totalDegree ≤ 8 ∧ norm₁ (poly P) ≤ (P.map (fun t => |t.1|)).sum := by
  induction P with
  | nil => simp [poly]
  | cons t P ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun m hm => hd m (List.mem_cons_of_mem _ hm))
    let p : Poly := C (t.1 : ℂ) * product t.2
    change (p + poly P).totalDegree ≤ 8 ∧ norm₁ (p + poly P) ≤ |t.1| + _
    constructor
    · refine (totalDegree_add ..).trans (max_le ?_ h₁)
      refine (totalDegree_mul ..).trans ?_
      simpa using (product_bounds t.2).1.trans (hd _ (List.mem_cons_self ..))
    · refine (norm₁_add_le ..).trans (add_le_add ?_ h₂)
      refine (norm₁_mul_le ..).trans ?_
      rw [norm₁_C, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (product_bounds _).2

private theorem as_tuple {g : Fin 5 → ℂ → ℂ} (hg : Legendre.LevelEight g) :
    ∃ G : Tuple 1 5 1 8,
      G.graph = {x | x 0 ∈ Ioo 0 1 ∧ ∀ i : Fin 5, x i.succ = (g i (x 0)).re} := by
  obtain ⟨ha, hb, hr, P, hd, hn, he⟩ := hg
  let G : Tuple 1 5 1 8 := {
    arity := by decide
    length := by decide
    euler := by decide
    level := by decide
    radius := 5 / 4
    large := by norm_num
    gap := by norm_num
    value := fun z i => g i (z 0)
    holomorphic := by
      intro z hz i
      have ha' := (ha i).analyticOnNhd Metric.isOpen_ball _ (mem_ball_zero_iff.mpr (hz 0))
      exact ha'.comp (f := fun z : Space 1 => z 0)
        ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z)
    bounded := fun z hz i => hb i _ (mem_ball_zero_iff.mpr (hz 0))
    real := fun x hx i => hr i _ (hx 0)
    rule := fun i _ => poly (P i)
    degree := fun i _ => (poly_bounds _ (hd i)).1
    norm := fun _ => (Finset.sum_le_sum (fun i _ => (poly_bounds _ (hd i)).2)).trans hn
    eqn := by
      intro z hz i j
      have hw : Fin.append z (fun a => g a (z 0)) = Fin.cons (z 0) (fun a => g a (z 0)) := by
        funext a
        fin_cases a <;> rfl
      rw [poly_eval, hw]
      fin_cases j
      simpa using he i (z 0) (mem_ball_zero_iff.mpr (hz 0))
  }
  refine ⟨G, ?_⟩
  have hi (i : Fin 5) : Fin.natAdd 1 i = i.succ := Fin.ext (by simp; omega)
  ext x
  simp [Tuple.graph, realBox, liftReal, G, hi, Fin.forall_fin_one]

open SharpLN.Formula

private theorem last_many {v n F D : ℕ} (h : v ≤ n) (X : Set (RealSpace v)) (hc : Psi v X F D) :
    Psi n (front h ⁻¹' X) (F + (n - v)) D := by
  induction n, h using Nat.le_induction with
  | base =>
    have hi : front (le_rfl : v ≤ v) = id := rfl
    simpa only [hi, preimage_id, Nat.sub_self, add_zero] using hc
  | succ n h ih =>
    have hi : front (show v ≤ n + 1 by omega) = front h ∘ Fin.init := rfl
    rw [hi, preimage_comp]
    exact ih.last.enlarge (by omega) le_rfl

/-- Interpret every certificate of the Legendre expression fragment in Ψ
with no change of cost. -/
theorem legendre_cost {n F D : ℕ} {X : Set (RealSpace n)} (h : Legendre.Cost F D X) :
    Psi n X F D := by
  induction h with
  | poly p => exact Cost.poly p
  | exp =>
    have he : {x : RealSpace 2 | Real.exp (x 0) = x 1} = expGraph := by ext; exact eq_comm
    rw [he]
    exact Cost.atom Leaves.exp
  | tuple hg =>
    obtain ⟨G,hG⟩ := as_tuple hg
    rw [← hG]
    exact Cost.atom (Leaves.tuple G)
  | @cylinder n F D X h l r ih =>
    have h₁ := first_many (show n ≤ l + n by omega) X ih
    have h₂ := last_many (show l + n ≤ l + n + r by omega) _ h₁
    have he (x : RealSpace (l + n + r)) : back (show n ≤ l + n by omega)
        (front (show l + n ≤ l + n + r by omega) x) =
        fun i => x ((Fin.natAdd l i).castAdd r) := by
      funext i
      apply congrArg x
      apply Fin.ext
      simp [rightIndex]
    simpa [preimage, he] using h₂
  | @project n k F D X h ih =>
    have he : front (show n ≤ n + k by omega) '' X =
        {x : RealSpace n | ∃ y ∈ X, ∀ i, y (i.castAdd k) = x i} := by
      ext x
      simp only [mem_image, funext_iff, front, mem_ofPred_eq]
      rfl
    rw [← he]
    exact project_many _ X ih
  | inter _ _ h h' => simpa using h.inter h'
  | union _ _ h h' => simpa using h.union h'
  | mono _ hF hD ih => exact ih.enlarge hF hD

end SharpPeriods.Boxes
