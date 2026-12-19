module

public import PeriodAlteration.Control

@[expose] public section

/-!
# Simultaneous implicit roots after bounded ramification
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A bounded scale at a simultaneous root collision
-/

section Normalize

variable {n d k : ℕ} {a : ℕ → Space n → ℂ}

theorem Scale.degree_le (s : Scale d a) (h : ∀ i < d, Null (a i) 0 ∨ Bounded k (a i)) :
    degree s.e ≤ k*s.q := by
  obtain ⟨i,hi,he⟩ := s.low
  have ha := (h i hi).resolve_left (fun hh => he (s.vanishes i hh))
  have hh : ∀ᶠ x in 𝓝 0, a i (powers s.q x) = mon (fun j => s.e j*(d-i)) x * s.b i x := by
    simpa only [mon_pow] using s.eqn i hi
  have h' := (ha.ramified s.pos.ne').degree (s.regular i hi) he hh
  apply le_trans _ h'
  exact Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hi)

namespace Clusters

open Polynomial

variable {r m D : ℕ} {c : Space m → Space r} {P : Probe.Source n d D}
  {S : Probe.Projection P} {β : Space m → Space n}

theorem scale_root {q : Polynomial ℂ} {z : ℂ} (h : q.IsRoot z) (b : ℂ) :
    (q.scaleRoots b).IsRoot (b*z) := by
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr h
  rw [hp,mul_scaleRoots_of_noZeroDivisors,scale_linear]
  exact dvd_iff_isRoot.mp (dvd_mul_right ..)

def shrink (s : Scale r (entry c)) (x : Space m) : Space r := fun i => s.b i.val x

theorem shrink_reg (s : Scale r (entry c)) : Regular (shrink s) 0 :=
  Regular.vector fun i => s.regular i.val i.isLt

theorem shrink_move (s : Scale r (entry c)) (hr : 0 < r) : move (shrink s 0) ≠ 0 := by
  have hn : Null (entry c (r-1)) 0 := .of_forall fun x => move_next hr (c x)
  have hh : (form (shrink s 0)).coeff (r-1) = 0 := by
    rw [form_coeff,dite_eq_left (by omega)]
    exact s.vanishes _ hn
  rw [move_fixed hh]
  obtain ⟨k,hk,ha⟩ := s.low
  exact fun h => ha (congrFun h ⟨k,hk⟩)

theorem shrink_eq (s : Scale r (entry c)) : ∀ᶠ x in 𝓝 0,
    form (move (c (powers s.q x))) = (form (shrink s x)).scaleRoots (mon s.e x) := by
  have he : ∀ᶠ x in 𝓝 0, ∀ i : Fin r,
      entry c i.val (powers s.q x) = mon s.e x^(r-i.val)*s.b i.val x :=
    eventually_all.mpr fun i => s.eqn i.val i.isLt
  filter_upwards [he] with x hx
  ext k
  rw [coeff_scaleRoots,form_nat]
  by_cases hk : k < r
  · rw [form_coeff (shrink s x),dite_eq_left hk,mul_comm]
    exact hx ⟨k,hk⟩
  simp [form_coeff,hk,Nat.sub_eq_zero_of_le (le_of_not_gt hk)]

theorem Control.shrink (h : Control S β c k) (s : Scale r (Clusters.entry c)) :
    Control S (fun t => β (powers s.q t)) (Clusters.shrink s) (k*s.q) := by
  have hh := h.ramified s.pos.ne'
  apply hh.change le_rfl (shrink_reg s) (hh.reg.post mid_poly) (mon_regular s.e 0) (mon_nonzero s.e)
  filter_upwards [shrink_eq s] with x hx z hz
  have ht := scale_root hz (mon s.e x)
  rw [← hx,move_form] at ht
  simpa [Polynomial.IsRoot,eval_comp,add_comm] using ht

end Clusters

end Normalize

/-!
## Joining root lists with a common ramification
-/

section JoinRoots

namespace Clusters

open Polynomial

variable {r s m N L : ℕ} {c : Space m → Space r}

def Roots (c : Space m → Space r) (N : ℕ) : Prop :=
  ∃ a : Space m → Space r, Regular a 0 ∧ ∀ᶠ x in 𝓝 0, form (c (powers N x)) = Probe.factors (a x)

theorem Roots.enlarge (h : Roots c N) (hd : N ∣ L) (hL : 0 < L) : Roots c L := by
  obtain ⟨q,rfl⟩ := hd
  have hq : q ≠ 0 := by rintro rfl; simp at hL
  obtain ⟨a,ha,he⟩ := h
  refine ⟨_,ha.power_pull hq,?_⟩
  filter_upwards [(powers_tendsto hq).eventually he] with x hx
  simpa only [powers_mul] using hx

theorem Roots.append {d : Space m → Space s} {f : Space m → Space (r+s)}
    (h : Roots c N) (h' : Roots d N) (hN : 0 < N)
    (he : ∀ᶠ x in 𝓝 0, form (f x) = form (c x) * form (d x)) : Roots f N := by
  obtain ⟨a,ha,he'⟩ := h
  obtain ⟨b,hb,he''⟩ := h'
  refine ⟨fun x => Fin.append (a x) (b x),?_,?_⟩
  · apply Regular.vector
    intro i
    cases i using Fin.addCases with
    | left i => simpa [axis] using ha.post (axis_poly i)
    | right i => simpa [axis] using hb.post (axis_poly i)
  filter_upwards [(powers_tendsto hN.ne').eventually he,he',he''] with x hx hx' hx''
  rw [hx,hx',hx'',factors_append]

theorem Roots.restore (h : Regular c 0) (s : Scale r (entry c))
    (hl : Roots (shrink s) N) (hN : 0 < N) : Roots c (s.q*N) := by
  obtain ⟨a,ha,he⟩ := hl
  have hmid := (h.power_pull (Nat.mul_pos s.pos hN).ne').post mid_poly
  have hb := (mon_regular s.e 0).power_pull hN.ne'
  refine ⟨fun x j => mid (c (powers (s.q*N) x)) + mon s.e (powers N x) * a x j,
    Regular.vector (fun j => hmid.add (hb.mul (ha.post (axis_poly j)))),?_⟩
  filter_upwards [(powers_tendsto hN.ne').eventually (shrink_eq s),he] with x hx he
  rw [powers_mul,he,factors_scale] at hx
  exact move_back hx

theorem Roots.coincident (h : Regular c 0) (hz : ∀ i < r, Null (entry c i) 0) : Roots c 1 := by
  have he : ∀ᶠ x in 𝓝 0, ∀ i : Fin r, entry c i.val x = 0 := eventually_all.mpr fun i => hz _ i.isLt
  refine ⟨fun x _ => mid (c x),Regular.vector (fun _ => h.post mid_poly),?_⟩
  filter_upwards [he] with x hx
  have hv : move (c x) = 0 := by
    ext i
    simpa [entry,form_coeff] using hx i
  have hg : form (move (c x)) = Probe.factors (0 : Space r) := by simp [hv,form,factors_zero]
  simpa using move_back hg

/-- A common multiple of the denominators used along every possible
path of decreasing cluster sizes. -/
def common : ℕ → ℕ
  | 0 => 1
  | r+1 => (r+1).factorial * common r

theorem common_pos (k : ℕ) : 0 < common k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem common_dvd {r s : ℕ} (h : r ≤ s) : common r ∣ common s := by
  induction s,h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => exact ih.trans (dvd_mul_left ..)

theorem common_step {q r : ℕ} (hq : 0 < q) (h : q ≤ r) : q * common (r-1) ∣ common r := by
  cases r with
  | zero => omega
  | succ r => exact Nat.mul_dvd_mul_right (Nat.dvd_factorial hq h) _

end Clusters

end JoinRoots

/-!
## Simultaneous implicit roots after bounded ramification
-/

section RootInduction

namespace Clusters

variable {n d D r m k : ℕ} {P : Probe.Source n d D} {S : Probe.Projection P}
  {β : Space m → Space n} {c : Space m → Space r}

def Enumeration (S : Probe.Projection P) (m r : ℕ) : Prop :=
  ∀ k (β : Space m → Space n) (c : Space m → Space r),
    Control S β c k → Roots c (common r)

private theorem enumerate_split (ih : ∀ s < r, Enumeration S m s)
    (h : Control S β c k) (hr : 0 < r) (h₀ : move (c 0) ≠ 0) :
    Roots c (common (r-1)) := by
  obtain ⟨a,b,he,ha,hb,p,q,hq,hp⟩ := split_exists hr h₀
  subst r
  obtain ⟨u,v,hu,hv,_,_,he⟩ := split_family h.reg hq hp
  have h₁ := h.divisor ha.le hu (he.mono fun x hx => ⟨form (v x),hx⟩)
  have h₂ := h.divisor hb.le hv (he.mono fun x hx => ⟨form (u x),hx.trans (mul_comm ..)⟩)
  have hN := common_pos (a+b-1)
  have h₁' := (ih a ha k β u h₁).enlarge (common_dvd (Nat.le_sub_one_of_lt ha)) hN
  have h₂' := (ih b hb k β v h₂).enlarge (common_dvd (Nat.le_sub_one_of_lt hb)) hN
  exact h₁'.append h₂' hN he

theorem enumerate (S : Probe.Projection P) (m r : ℕ) : Enumeration S m r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro k β c h
    by_cases hi : Nonempty (Index r (entry c))
    swap
    · have hz : ∀ i < r, Null (entry c i) 0 := by
        intro i hi'
        by_contra he
        exact hi ⟨⟨⟨i,hi'⟩,he⟩⟩
      exact (Roots.coincident h.reg hz).enlarge (one_dvd _) (common_pos _)
    have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (Classical.choice hi).1.isLt
    by_cases h₀ : move (c 0) = 0
    swap
    · exact (enumerate_split ih h hr h₀).enlarge (common_dvd (Nat.sub_le ..)) (common_pos _)
    have hl : ∀ i < r, entry c i 0 = 0 := by intro i hi; simp [entry,h₀,form_coeff,hi]
    obtain ⟨s⟩ := h.prepared.scale hl hi
    have he := enumerate_split ih (h.shrink s) hr (shrink_move s hr)
    exact (Roots.restore h.reg s he (common_pos _)).enlarge (common_step s.pos s.upper) (common_pos _)

theorem Control.roots (h : Control S β c k) : Roots c (common r) := enumerate S m r k β c h

end Clusters

end RootInduction

end
end SharpPeriods.Alteration
