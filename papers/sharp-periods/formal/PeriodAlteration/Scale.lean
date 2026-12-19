module

public import PeriodAlteration.Reduction
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common scale for the lower Taylor coefficients

A power substitution of degree d−i clears the denominator
of the least weighted exponent. After extracting the common
monomial, the i-th coefficient is a unit.
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Simultaneous reduction of the lower coefficients
-/

section Simultaneous

variable {n d : ℕ} {I : Type} {U : Ultrafilter I} {v : I → Space n} {x : Space n}

def Weak (f : Space n → ℂ) := Null f 0 ∨ Normal f

theorem Weak.congr {f g : Space n → ℂ} (h : Weak f) (he : f =ᶠ[𝓝 0] g) : Weak g :=
  h.imp (fun hf => (he.and hf).mono fun _ hy => hy.1.symm.trans hy.2) (fun hf => hf.congr he)

theorem Resolution.simultaneous (h : Resolution n) (hv : Tendsto v U (𝓝 x))
    {J : Type} [Fintype J] (f : J → Space n → ℂ) (hf : ∀ j, Regular (f j) x) :
    ∃ A : Passage U v x (0 : Space n), ∀ j, Weak (fun y => f j (A.π y)) := by
  classical
  let S := Finset.univ.filter fun j => ¬ Null (f j) x
  have hs j : j ∈ S ↔ ¬ Null (f j) x := by simp [S]
  let G := fun z => ∏ j ∈ S, f j z
  obtain ⟨A,hA⟩ := h I U v x hv G (Regular.prod S fun j _ => hf j)
    (nonzero_prod S (fun j _ => hf j) (fun j hj => (hs j).mp hj))
  refine ⟨A,fun j => ?_⟩
  by_cases hz : Null (f j) x
  · exact .inl (A.continuous.eventually hz)
  exact .inr (Normal.each (s := S) hA (fun k _ => A.pull (hf k)) j ((hs j).mpr hz))

def comparison (d : ℕ) (a : ℕ → Space n → ℂ) (i j : ℕ) (x : Space n) :=
  a i x ^ (d-j) - a j x ^ (d-i)

def Prepared (d : ℕ) (a : ℕ → Space n → ℂ) : Prop :=
  (∀ i < d, Weak (a i)) ∧ (∀ i < d, ∀ j < d, Weak (comparison d a i j))

def probes (g : Space n → ℂ) (d : ℕ) (a : ℕ → Space n → ℂ) :
    Option (Fin d ⊕ Fin d × Fin d) → Space n → ℂ
  | none => g
  | some (.inl i) => a i
  | some (.inr (i,j)) => comparison d a i j

theorem Resolution.prepare (h : Resolution n) (hv : Tendsto v U (𝓝 x))
    {g : Space n → ℂ} (hg : Regular g x) (hn : ¬ Null g x)
    {a : ℕ → Space n → ℂ} (ha : ∀ k < d, Regular (a k) x) :
    ∃ A : Passage U v x (0 : Space n), Normal (fun z => g (A.π z)) ∧
      Prepared d (fun k z => a k (A.π z)) := by
  have hh : ∀ j, Regular (probes g d a j) x := by
    rintro (_ | (i | ⟨i,j⟩))
    · exact hg
    · exact ha i i.isLt
    · exact ((ha i i.isLt).pow _).sub ((ha j j.isLt).pow _)
  obtain ⟨A,hA⟩ := h.simultaneous hv (probes g d a) hh
  exact ⟨A,(hA none).resolve_left (A.nonzero hg hn),fun i hi => hA (some (.inl ⟨i,hi⟩)),
    fun i hi j hj => hA (some (.inr (⟨i,hi⟩,⟨j,hj⟩)))⟩

end Simultaneous

/-!
## Selecting the least weighted exponent
-/

section Least

variable {n d : ℕ} {a : ℕ → Space n → ℂ}

structure Term (f : Space n → ℂ) where
  e : Exp n
  u : Space n → ℂ
  regular : Regular u 0
  nonzero : u 0 ≠ 0
  eqn : ∀ᶠ t in 𝓝 0, f t = mon e t * u t

theorem Normal.term {f : Space n → ℂ} (h : Normal f) : Nonempty (Term f) := by
  obtain ⟨e,u,h₁,h₂,h₃⟩ := h
  exact ⟨⟨e,u,h₁,h₂,h₃⟩⟩

theorem Term.positive {f : Space n → ℂ} (A : Term f) (hf : f 0 = 0) : A.e ≠ 0 := by
  intro h
  apply A.nonzero
  simpa [hf,h] using A.eqn.self_of_nhds.symm

theorem Prepared.compare (h : Prepared d a) {i j : ℕ} (hi : i < d) (hj : j < d)
    (A : Term (a i)) (B : Term (a j)) :
    (∀ r, A.e r*(d-j) ≤ B.e r*(d-i)) ∨ (∀ r, B.e r*(d-i) ≤ A.e r*(d-j)) := by
  let p r := A.e r*(d-j)
  let q r := B.e r*(d-i)
  let u x := A.u x^(d-j)
  let v x := B.u x^(d-i)
  have he : comparison d a i j =ᶠ[𝓝 0] binomial p q u v := by
    filter_upwards [A.eqn,B.eqn] with t ht ht'
    simp only [comparison,binomial,p,q,u,v,ht,ht',mul_pow,mon_pow]
  exact compare_exp (A.regular.pow _) (B.regular.pow _)
    (pow_ne_zero _ A.nonzero) (pow_ne_zero _ B.nonzero) ((h.2 i hi j hj).congr he)

theorem weighted_trans {a b c p q r : ℕ} (hq : 0 < q)
    (h : a*q ≤ b*p) (h' : b*r ≤ c*q) : a*r ≤ c*p := by
  apply Nat.le_of_mul_le_mul_right (c := q) _ hq
  calc
    a*r*q = (a*q)*r := by ring
    _ ≤ (b*p)*r := Nat.mul_le_mul_right _ h
    _ = (b*r)*p := by ring
    _ ≤ (c*q)*p := Nat.mul_le_mul_right _ h'
    _ = c*p*q := by ring

theorem least_of_total {I : Type} [Fintype I] [Nonempty I] (r : I → I → Prop)
    (ht : ∀ i j, r i j ∨ r j i) (hc : ∀ i j k, r i j → r j k → r i k) :
    ∃ i, ∀ j, r i j := by
  classical
  have he (s : Finset I) : ∃ i, ∀ j ∈ s, r i j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.choice inferInstance,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨i,hi⟩ := ih
      rcases ht i j with h|h
      · exact ⟨i,by simpa using And.intro h hi⟩
      refine ⟨j,?_⟩
      simp only [Finset.forall_mem_insert]
      exact ⟨(ht j j).elim id id,fun k hk => hc j i k h (hi k hk)⟩
  simpa using he Finset.univ

def Index (d : ℕ) (a : ℕ → Space n → ℂ) := {i : Fin d // ¬ Null (a i.val) 0}

def Prepared.entry (h : Prepared d a) (i : Index d a) : Term (a i.1.val) :=
  Classical.choice ((h.1 _ i.1.isLt).resolve_left i.2).term

theorem Prepared.least (h : Prepared d a) (hn : Nonempty (Index d a)) :
    ∃ i : Index d a, ∀ j : Index d a, ∀ r,
      (h.entry i).e r*(d-j.1.val) ≤ (h.entry j).e r*(d-i.1.val) := by
  classical
  let _ : Fintype (Index d a) := by unfold Index; infer_instance
  let _ := hn
  apply least_of_total
  · exact fun i j => h.compare i.1.isLt j.1.isLt (h.entry i) (h.entry j)
  · exact fun i j k h₁ h₂ r => weighted_trans (Nat.sub_pos_of_lt j.1.isLt) (h₁ r) (h₂ r)

end Least

/-!
## A common scale for the lower Taylor coefficients
-/

section Common

variable {n d : ℕ} {a : ℕ → Space n → ℂ}

structure Scale (d : ℕ) (a : ℕ → Space n → ℂ) where
  q : ℕ
  pos : 0 < q
  upper : q ≤ d
  e : Exp n
  nonzero : e ≠ 0
  b : ℕ → Space n → ℂ
  regular : ∀ k < d, Regular (b k) 0
  low : ∃ k < d, b k 0 ≠ 0
  vanishes : ∀ k, Null (a k) 0 → b k 0 = 0
  eqn : ∀ k < d, ∀ᶠ z in 𝓝 0, a k (powers q z) = mon e z ^ (d-k)*b k z

theorem Prepared.scale (h : Prepared d a) (ha : ∀ k < d, a k 0 = 0)
    (hn : Nonempty (Index d a)) : Nonempty (Scale d a) := by
  classical
  obtain ⟨i,hi⟩ := h.least hn
  let q := d-i.1.val
  have hq : 0 < q := Nat.sub_pos_of_lt i.1.isLt
  let e := (h.entry i).e
  have he : e ≠ 0 := (h.entry i).positive (ha _ i.1.isLt)
  have hp : Regular (powers q) (0 : Space n) := powers_regular _ _
  have ht : Tendsto (powers q : Space n → Space n) (𝓝 0) (𝓝 0) := by
    simpa [hq.ne'] using hp.analytic.continuousAt.tendsto
  have each (k : ℕ) : ∃ b : Space n → ℂ, Regular b 0 ∧ (k = i.1.val → b 0 ≠ 0) ∧
      (Null (a k) 0 → b 0 = 0) ∧ (k < d → ∀ᶠ z in 𝓝 0, a k (powers q z) = mon e z^(d-k)*b z) := by
    by_cases hk : k < d ∧ ¬ Null (a k) 0
    swap
    · refine ⟨fun _ => 0,.const _ _,fun hj => ?_,fun _ => rfl,fun hk' => ?_⟩
      · subst k; exact (hk ⟨i.1.isLt,i.2⟩).elim
      · have hz : Null (a k) 0 := by tauto
        filter_upwards [ht.eventually hz] with z hz
        simpa using hz
    let j : Index d a := ⟨⟨k,hk.1⟩,hk.2⟩
    let B := h.entry j
    let p t := B.e t*q - e t*(d-k)
    have hr t : e t*(d-k) ≤ B.e t*q := hi j t
    have hd : (fun t => B.e t*q) = (fun t => e t*(d-k)) + p := by
      ext t
      exact (Nat.add_sub_of_le (hr t)).symm
    have hu : Regular B.u (powers q 0) := by simpa [hq.ne'] using B.regular
    refine ⟨fun z => mon p z*B.u (powers q z),(mon_regular _ _).mul (hu.comp hp),
      ?_,fun hh => (hk.2 hh).elim,?_⟩
    · intro hki
      have hji : j = i := Subtype.ext (Fin.ext hki)
      have hb : B.e = e := by
        change (h.entry j).e = (h.entry i).e
        rw [hji]
      have hz : p = 0 := by ext t; simp [p,hb,hki,q]
      simpa [hz,hq.ne'] using B.nonzero
    · intro _
      filter_upwards [ht.eventually B.eqn] with z hz
      change a k (powers q z) = mon B.e (powers q z) * B.u (powers q z) at hz
      rw [hz,mon_powers,hd,mon_add,mon_pow,mul_assoc]
  choose b hb hi' hc hd using each
  exact ⟨⟨q,hq,Nat.sub_le _ _,e,he,b,fun k _ => hb k,
    ⟨i.1.val,i.1.isLt,hi' _ rfl⟩,hc,hd⟩⟩

end Common

end
end SharpPeriods.Alteration
