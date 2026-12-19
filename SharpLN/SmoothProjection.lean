module

public import SharpLN.SmoothProjected

@[expose] public section

/-!
# Polynomial cost of the projected cover

The number of projections depends only on the bounded
dimensions. All degree increases are absorbed in a
primitive-recursive exponent.
-/

namespace SharpLN.SmoothSA

open FiberDescent Set Function Ordinary AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {m q B D d N n : ℕ}

theorem Covered.combine {P : Bundle m q} {S : Fin n → Set (E m)}
    (h : ∀ i, Covered P B (S i) N D) : Covered P B (⋃ i, S i) (n*N) D := by
  classical
  choose u hu c hc using h
  let T := Σ i, Fin (u i)
  let f := Fintype.equivFin T
  have ht : Fintype.card T ≤ n*N := by
    simp only [T, Fintype.card_sigma, Fintype.card_fin]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  let g (j : T) := c j.1 j.2
  refine ⟨Fintype.card T,ht,fun i => g (f.symm i),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [hc i] at hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    refine mem_iUnion.mpr ⟨f ⟨i,j⟩,?_⟩
    simpa [g] using hj
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion_of_mem (f.symm i).1 ?_
    rw [hc]
    exact mem_iUnion_of_mem (f.symm i).2 hi

def projectionExponent (a : ℕ → ℕ) (B : ℕ) :=
  runningMax a (4*B) + 1 + (projectionCount B + 16*B+1)

theorem projectionExponent_primrec {a : ℕ → ℕ} (h : Primrec a) : Primrec (projectionExponent a) := by
  have hp : Primrec₂ (fun i j : ℕ => i^j) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hb (k : ℕ) : Primrec (fun i : ℕ => k*i) := Primrec.nat_mul.comp (.const _) .id
  have hc : Primrec projectionCount := hp.comp (Primrec.succ.comp (hb 2)) (hb 2)
  exact Primrec.nat_add.comp (Primrec.succ.comp ((runningMax_primrec h).comp (hb 4)))
    (Primrec.succ.comp (Primrec.nat_add.comp hc (hb 16)))

theorem projection_price (a : ℕ → ℕ) (hm : m ≤ 4*B) (d : ℕ) :
    (d+2)^a m * projectionCount B ≤ (d+2)^projectionExponent a B ∧
      projectCost B ((d+2)^a m) d ≤ (d+2)^projectionExponent a B := by
  let T := (d+2)^(runningMax a (4*B)+1)
  let A := projectionCount B + 16*B+1
  have ht : (d+2)^a m ≤ T := Nat.pow_le_pow_right (by omega) ((le_runningMax a hm).trans (Nat.le_succ _))
  have hd : d ≤ T := le_trans (show d ≤ (d+2)^1 by simp) (Nat.pow_le_pow_right (by omega) (by omega))
  have hu : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hp : projectionCount B ≤ T * projectionCount B := Nat.le_mul_of_pos_left _ hu
  have h : T*A ≤ (d+2)^projectionExponent a B := by
    rw [projectionExponent,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
  constructor
  · exact (Nat.mul_le_mul ht (by unfold A; omega)).trans h
  · refine le_trans ?_ h
    unfold projectCost
    calc
      _ ≤ T + (T * projectionCount B + 2*(4*B*(T+T))) := by gcongr
      _ = T * A := by unfold A; ring

theorem projections_of_smooth {a : ℕ → ℕ} (ha : SmoothCover a) :
    ProjectionBound (projectionExponent a) := by
  intro m q B d P S hm hq hd hs hr
  let e := EuclideanSpace.equiv (Fin m) ℝ
  let X := e.symm ⁻¹' S
  have hX : SignBudget id X d := by
    obtain ⟨p,hp,hpd,hps⟩ := hs
    exact ⟨p,hp,hpd,fun x y h => hps (e.symm x) (e.symm y) h⟩
  obtain ⟨n,hn,c,hc⟩ := ha m d X hX
  have he : S = ⋃ i, (c i).sourceE := by
    change S = ⋃ i, e ⁻¹' (c i).source
    rw [← preimage_iUnion,← hc]
    ext x
    simp [X]
  have hc' (i) := (c i).covered P hr (he.symm ▸ subset_iUnion (fun j => (c j).sourceE) i) hm hq hd
  have ht := projection_price a hm d
  have h := (Covered.combine hc').mono ((Nat.mul_le_mul_right _ hn).trans ht.1) ht.2
  rwa [← he] at h

end
end SharpLN.SmoothSA
