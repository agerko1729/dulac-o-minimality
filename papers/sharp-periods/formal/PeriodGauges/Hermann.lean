module

public import PeriodGauges.Reassemble
public import PeriodAlteration.Cost

@[expose] public section

/-!
# An effective kernel theorem

The bound is uniform in the coefficients. It controls both
the number of generators and the degree of each entry.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Boxes SharpPeriods.Alteration MvPolynomial

namespace SharpPeriods.Hermann

def step (k : ℕ) := (k+1)*(k+2*(k*k)+1)

def rate (n k : ℕ) := 2^n * (step^[n+1]) k

variable {α : Type} [Primcodable α] {e f : α → ℕ}

theorem prAdd (h : Primrec e) (k : Primrec f) : Primrec (fun x => e x+f x) :=
  Primrec.nat_add.comp h k

theorem prMul (h : Primrec e) (k : Primrec f) : Primrec (fun x => e x*f x) :=
  Primrec.nat_mul.comp h k

theorem prPow (h : Primrec e) (k : Primrec f) : Primrec (fun x => e x^f x) :=
  Alteration.Bounds.pow_pr.comp h k

theorem step_pr : Primrec step :=
  prMul (prAdd .id (.const 1))
    (prAdd (prAdd .id (prMul (.const 2) (prMul .id .id))) (.const 1))

theorem rate_pr : Primrec₂ rate :=
  prMul (prPow (.const 2) .fst) (Primrec.nat_iterate (prAdd .fst (.const 1)) .snd (step_pr.comp₂ .right))

theorem split_le {m k : ℕ} (hm : m ≤ k) :
    k + 2*(m*k) + 1 ≤ k + 2*(k*k) + 1 := by
  gcongr

theorem growth (k : ℕ) : k + 2*(k*k) + 1 ≤ step k :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem step_large (k : ℕ) : k ≤ step k := (by have := growth k; omega)

theorem rate_zero (k : ℕ) : rate 0 k = step k := by simp [rate]

theorem rate_succ (n k : ℕ) : rate (n+1) k = 2*rate n (step k) := by
  unfold rate
  rw [pow_succ,Function.iterate_succ_apply]
  ring

theorem rate_large (n k : ℕ) : k ≤ rate n k := by
  induction n generalizing k with
  | zero => rw [rate_zero]; exact step_large _
  | succ n ih =>
    rw [rate_succ]
    exact (step_large k).trans ((ih _).trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem const_unit (p : CPoly 0) (hp : p ≠ 0) : IsUnit p := by
  have he : ∀ q : CPoly 0, ∃ c : ℂ, q = C c := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨c,rfl⟩
    | add _ _ h k =>
      obtain ⟨c,rfl⟩ := h
      obtain ⟨e,rfl⟩ := k
      exact ⟨c+e,(map_add ..).symm⟩
    | mul_X q i _ => exact Fin.elim0 i
  obtain ⟨c,rfl⟩ := he p
  exact (isUnit_iff_ne_zero.mpr (by simpa using hp : c ≠ 0)).map C

theorem kernel (n k : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] (M : ι → κ → CPoly n)
    (hi : Fintype.card ι ≤ k) (hj : Fintype.card κ ≤ k) (hm : ∀ i j, (M i j).totalDegree ≤ k) :
    Nonempty (KernelGen M (rate n k)) := by
  induction n generalizing k ι κ with
  | zero =>
    obtain ⟨P⟩ := minorProject M hm
    have hd := (split_le hj).trans (growth k)
    rw [rate_zero]
    exact P.of_unit (hj.trans (step_large k)) (by omega) (const_unit _ P.ne)
  | succ n ih =>
    let d := Fintype.card κ*k
    obtain ⟨P⟩ : Nonempty (Projector M Finset.univ d) := minorProject M hm
    obtain ⟨z,hz,c,hc⟩ := Vertical.select P.ne
    let V := fun i j => Vertical.up z (M i j)
    let L := unroll V (2*d) k
    have hd : k+2*d+1 ≤ k+2*(k*k)+1 := split_le hj
    have hi' : Fintype.card (ι × Fin (k+2*d+1)) ≤ step k := by
      rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_le_mul (hi.trans (Nat.le_succ k)) hd
    have hj' : Fintype.card (κ × Fin (2*d+1)) ≤ step k := by
      rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_le_mul (hj.trans (Nat.le_succ k)) (by omega)
    have hm' i j : (L i j).totalDegree ≤ step k := by
      apply le_trans _ (step_large k)
      exact degree_unroll V (fun a b t => ((Vertical.lead z _).low t).trans (hm a b)) i j
    obtain ⟨G⟩ := ih (step k) L hi' hj' hm'
    have hh := (hd.trans (growth k)).trans (rate_large n (step k))
    rw [rate_succ]
    exact P.reassemble hm z hz c hc G (by omega) (by omega)

end SharpPeriods.Hermann