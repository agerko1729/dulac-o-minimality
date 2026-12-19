module

public import SharpLN.SignTower

/-!
# Eliminating one quantified real coordinate

For a Boolean sign description in `n+1` variables with cost
`D`, the projected set has a sign description of cost at most
`(D+2)^(10^(n+1))`. No restriction on the real coefficients
or on the length of the Boolean expression is imposed.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set SmoothSA FiberDescent

noncomputable section

variable {n D : ℕ}

inductive Cylindrical : {n : ℕ} → Finset (Pol n) → Prop
  | point (s : Finset (Pol 0)) : Cylindrical s
  | step {n D : ℕ} {s : Finset (Pol (n+1))} {t : Finset (Pol n)}
      (hs : ListBound s D) (ht : project (lifting s D) (D+1) ⊆ t)
      (h : Cylindrical t) : Cylindrical (tower s D t)

theorem Cylindrical.connected {s : Finset (Pol n)} (h : Cylindrical s) :
    ∀ x, IsPreconnected (region s x) := by
  induction h with
  | point => exact fun _ => Set.Subsingleton.isPreconnected (fun _ _ _ _ => Subsingleton.elim _ _)
  | step hs ht _ ih => exact tower_preconnected hs ht ih

def power (n : ℕ) : ℕ := 10^n

theorem power_primrec : Primrec power :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const _) .id

def price (n D : ℕ) : ℕ := (D+2)^power n

theorem price_primrec : Primrec₂ price :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂ (Primrec.nat_add.comp₂ .right (.const _))
    (power_primrec.comp₂ .left)

theorem price_step (n D : ℕ) : D+(D+2)^2 + price n ((D+2)^8) ≤ price (n+1) D := by
  let c := (D+2)^9
  let e := power n
  have he : 1 ≤ e := Nat.one_le_pow _ _ (by decide)
  have hc : 0 < c := pow_pos (by omega) _
  have h₁ : D+(D+2)^2 ≤ c := by unfold c; ring_nf; omega
  have h₂ : (D+2)^8 + 2 ≤ c := by unfold c; ring_nf; omega
  have h₃ : c ≤ c^e := by simpa using Nat.pow_le_pow_right hc he
  calc
    _ ≤ c^e + c^e := Nat.add_le_add (h₁.trans h₃) (Nat.pow_le_pow_left h₂ _)
    _ ≤ c^e * (D+2) := by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega)
    _ = (D+2)^(9*e+1) := by rw [pow_succ, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by change 9*e+1 ≤ e*10; omega)

theorem cylindrical (s : Finset (Pol n)) (hs : ListBound s D) :
    ∃ t, s ⊆ t ∧ ListBound t (price n D) ∧ Cylindrical t := by
  induction n generalizing D with
  | zero => exact ⟨s, Finset.Subset.refl _, hs.mono (by simp [price, power]), .point s⟩
  | succ n ih =>
    let P := project (lifting s D) (D+1)
    have h := project_budget hs.card hs.degree
    obtain ⟨t,ht,hb,hc⟩ := ih P ⟨h.1,h.2⟩
    exact ⟨tower s D t, tower_subset _ _ _, (tower_bound hs hb).mono (price_step _ _), .step hs ht hc⟩

def projectionPrice (n D : ℕ) := price (n+1) D

theorem projectionPrice_primrec : Primrec₂ projectionPrice :=
  price_primrec.comp₂ (Primrec.succ.comp₂ .left) .right

theorem eliminate : Eliminate projectionPrice := by
  rintro n D S ⟨s,hs,hd,hS⟩
  let P := project (lifting s D) (D+1)
  have h := project_budget hs hd
  obtain ⟨t,ht,hb,hc⟩ := cylindrical P ⟨h.1,h.2⟩
  have hb' := hb.mono ((Nat.le_add_left _ _).trans (price_step n D))
  refine ⟨t,hb'.card,hb'.degree,?_⟩
  have step (x y : Space n) (hy : y ∈ region t x) (hm : x ∈ SmoothSA.project S) :
      y ∈ SmoothSA.project S := by
    obtain ⟨u,hu⟩ := hm
    obtain ⟨v,hv⟩ := tower_lift ⟨hs,hd⟩ ht (hc.connected x) hy u
    exact ⟨v, (hS _ _ (reg_mono (tower_subset s D t) _ hv)).mp hu⟩
  exact fun x y hy => ⟨step x y hy, step y x (reg_symm hy)⟩

end
end SharpLN.Delineation
