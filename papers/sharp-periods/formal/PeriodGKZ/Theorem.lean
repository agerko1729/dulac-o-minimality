module

public import PeriodGKZ.Reduction
public import PeriodHeight.Theorem

@[expose] public section

/-!
# A bounded flat GKZ system for every weighted volume
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes

variable {m d l : ℕ}

def charge (m d l : ℕ) := (1 + rank m d l * Height.outSize m d l) * height m d l

theorem charge_le : charge m d l ≤ Height.charge m d l := Nat.mul_le_mul_left _ height_le

structure Certificate (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l) : Prop where
  integral : Height.IntegralData D s L
  laws : Laws D s
  numerators : D.size (degree m d l)
  constants : Height.Arithmetic D (charge m d l)
  row : ∀ i, Height.Good (L i) (l+1+degree m d l) (charge m d l)

def Claims : Prop :=
  ∀ m d l, 0 < d → ∃ (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l), Certificate D s L

theorem weighted_volume : Claims := by
  intro m d l hd
  obtain ⟨F,hf,hg,hh⟩ := reduction (m := m) (l := l) hd
  obtain ⟨L,hl,hL⟩ := Height.output (m := m) (d := d) (l := l)
  have ha : Height.Arithmetic F.system (charge m d l) :=
    hh.current.mono (Nat.le_mul_of_pos_left _ (by omega))
  have hr (i) : Height.Good (push L F.back i) (l+1+degree m d l) (charge m d l) := by
    refine ⟨push_degree (fun i => (hl i).1) hg.2 i,?_⟩
    refine (Height.Bound.sum univ (fun k _ => (hl k).2.mul (hh.back k i))).mono ?_
    simp only [card_univ,J,Fintype.card_fin,charge,add_mul,one_mul,mul_assoc]
    exact Nat.le_add_left ..
  have hb := F.small_mono hg degree_le
  have ht := F.small_mono hb (Height.degree_le m d l)
  have hc : Certified F.system F.active (push L F.back) := by
    refine ⟨ht.1,hf.flat,F.system.dense_regular,F.opens,F.solution,
      push_degree (fun i => (hl i).1) ht.2,fun x hx => ?_⟩
    have he := F.recovery x hx
    unfold Flat.times Flat.scaled at he
    rw [push_value,he,pairing_scale,hL x (F.valid x hx.1) hx.2]
  exact ⟨F.system,F.active,push L F.back,
    ⟨hc,hb.1,ha.mono charge_le,fun i => (hr i).mono (Nat.add_le_add_left degree_le _) charge_le⟩,
    hf,hg.1,ha,hr⟩

def BoundedClaims : Prop :=
  ∀ N m d l, 0 < d → m ≤ N → d ≤ N → l ≤ N →
    Height.price N ≤ periodFormat N ∧ arity m d l ≤ Height.price N ∧ rank m d l ≤ Height.price N ∧
    ∃ (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l),
      Certificate D s L ∧ Height.Bounded N _ D.den ∧ (∀ j i k, Height.Bounded N _ (D.num j i k)) ∧
        ∀ i, Height.Bounded N _ (L i)

theorem bounded_volume : BoundedClaims := by
  intro N m d l hd hm hd' hl
  obtain ⟨D,s,L,h⟩ := weighted_volume m d l hd
  obtain ⟨ha,hr,hg,hc⟩ := Height.majorant hm hd' hl
  have he : degree m d l ≤ Height.price N := degree_le.trans ((Nat.le_add_left _ _).trans hg)
  have ha' := h.constants.mono (charge_le.trans hc)
  exact ⟨Height.price_le _,ha,hr,D,s,L,h,⟨h.numerators.1.trans he,ha'.1.coefficient⟩,
    fun j i k => ⟨(h.numerators.2 j i k).trans he,(ha'.2 j i k).coefficient⟩,
    fun i => ⟨(h.integral.row i).1.trans hg,((h.integral.row i).2.mono hc).coefficient⟩⟩

end SharpPeriods.GKZ
