module

public import SharpLN.VerticalLabelCosts
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Neighborhood quantifiers with real parameters (§9.3)

Real parameters stay fixed as the center varies. The open
box test uses a positive radius and two linear inequalities
per base coordinate. This gives a uniform cost for local
conditions without counting the heights in the fiber.
-/

namespace SharpLN.Presentation.HeightTest

open LN Filtration Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n v F D : ℕ} {A : Assignment}

theorem all_cost (T : Fin n → Set (RealSpace v)) (hv : v ≤ F)
    (ht : ∀ i, Cost A v (T i) F D) : Cost A v (⋂ i, T i) F (n*D) := by
  classical
  have aux (s : Finset (Fin n)) : Cost A v (⋂ i ∈ s, T i) F (s.card * D) := by
    induction s using Finset.induction with
    | empty =>
      have he : (⋂ i ∈ (∅ : Finset (Fin n)), T i) = zeros (0 : MvPolynomial (Fin v) ℝ) := by
        ext; simp [zeros]
      rw [he]
      exact (Cost.poly _).enlarge hv (by simp)
    | @insert i s hi ih =>
      have he : (⋂ j ∈ insert i s, T j) = T i ∩ ⋂ j ∈ s, T j := by ext; simp
      rw [he,Finset.card_insert_of_notMem hi,add_mul,one_mul]
      exact ((ht i).inter ih).enlarge (by omega) (by omega)
  simpa using aux Finset.univ

private theorem radius_cost (i : Fin v) : Cost A v {z | 0 < z i} (v+1) 3 := by
  simpa using (Formula.positive_cost (A := A) (MvPolynomial.X i : MvPolynomial (Fin v) ℝ))

private theorem gap_cost (i j k : Fin v) : Cost A v {z | z i < z j + z k} (v+1) 3 := by
  let p : MvPolynomial (Fin v) ℝ := (.X j + .X k) - .X i
  have hd : p.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (by simp)) (by simp))
  have he : {z : RealSpace v | z i < z j + z k} = {z | 0 < MvPolynomial.eval z p} := by
    ext; simp [p]
  rw [he]
  exact (Formula.positive_cost p).enlarge le_rfl (by omega)

private theorem scalar_cost (i j k : Fin v) :
    Cost A v {z | dist (z i) (z j) < z k} (v+1) 6 := by
  have he : {z : RealSpace v | dist (z i) (z j) < z k} =
      {z | z i < z j + z k} ∩ {z | z j < z i + z k} := by
    ext z
    simp only [mem_ofPred_eq,mem_inter_iff,Real.dist_eq,abs_lt]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [he]
  exact ((gap_cost _ _ _).inter (gap_cost _ _ _)).enlarge (by omega) (by omega)

def blockEx (T : Set (RealSpace (v+n))) : Set (RealSpace v) :=
  {x | ∃ y : RealSpace n, Fin.append x y ∈ T}

theorem blockEx_cost {T : Set (RealSpace (v+n))} (h : Cost A (v+n) T F D) :
    Cost A v (blockEx T) F D := by
  let a := Formula.front (Nat.le_add_right v n)
  have he : blockEx T = a '' T := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨_,hy,funext fun i => Fin.append_left _ _ i⟩
    · rintro ⟨z,hz,rfl⟩
      let y := z ∘ Fin.natAdd v
      have hh : Fin.append (a z) y = z := by
        refine funext (Fin.addCases (fun i => ?_) (fun j => ?_))
        · rw [Fin.append_left]; rfl
        · rw [Fin.append_right]; rfl
      exact ⟨y,hh.symm ▸ hz⟩
  rw [he]
  exact Formula.project_many _ _ h

def localTest (e : Fin n → Fin v) (T : Set (RealSpace (v+1+n))) : Set (RealSpace v) :=
  {x | ∀ᶠ y in 𝓝 (x ∘ e), Fin.append (Fin.snoc x 0) y ∈ T}

/-- The unused radius slot can be set to any value in the
predicate being tested. Neighborhoods use the sup metric. -/
theorem localTest_cost (e : Fin n → Fin v) {T : Set (RealSpace (v+1+n))}
    (h : Cost A (v+1+n) T F D)
    (hind : ∀ (x : RealSpace v) (r : ℝ) (y : RealSpace n),
      Fin.append (Fin.snoc x r) y ∈ T ↔ Fin.append (Fin.snoc x 0) y ∈ T) :
    Cost A v (localTest e T) (F+v+n+2) (D+6*n+3) := by
  let c := (Fin.last v).castAdd n
  let S (i : Fin n) : Set (RealSpace (v+1+n)) :=
    {z | dist (z (i.natAdd (v+1))) (z ((e i).castSucc.castAdd n)) < z c}
  have hb : Cost A (v+1+n) (⋂ i, S i) (v+1+n+1) (n*6) :=
    all_cost S (by omega) (fun i => scalar_cost _ _ _)
  let R : Set (RealSpace (v+1)) := {z | 0 < z (Fin.last v)}
  have he : localTest e T = Formula.existsLast (R ∩ (blockEx ((⋂ i, S i) ∩ Tᶜ))ᶜ) := by
    ext x
    simp only [localTest, Formula.existsLast, R, blockEx, mem_inter_iff,mem_ofPred_eq,
      mem_compl_iff,mem_iInter,S,c,Fin.append_left,Fin.append_right,Fin.snoc_castSucc,
      Fin.snoc_last,hind,not_exists,not_and,not_not]
    change {y : RealSpace n | Fin.append (Fin.snoc x 0) y ∈ T} ∈ 𝓝 (x ∘ e) ↔ _
    rw [Metric.mem_nhds_iff]
    refine exists_congr fun r => and_congr_right fun hr => ?_
    change (∀ y : RealSpace n, dist y (x ∘ e) < r → _) ↔ _
    simp only [dist_pi_lt_iff hr, Function.comp_apply, mem_ofPred_eq]
  rw [he]
  exact (Formula.existsLast_cost ((radius_cost _).inter (blockEx_cost (hb.inter h.compl)).compl)).enlarge
    (by omega) (by omega)

end

end SharpLN.Presentation.HeightTest
