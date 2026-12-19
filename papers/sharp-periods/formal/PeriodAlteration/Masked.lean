module

public import PeriodAlteration.Point

@[expose] public section

/-!
# Propagation of the marked coordinates through cluster splitting
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Ramifying only the vanishing coordinates
-/

section Mask

namespace Circuit

variable {n q k j : ℕ} {b : Space n} {C : Palette}

def exponent (b : Space n) (q : ℕ) (i : Fin n) := if b i = 0 then q else 1

theorem exp_pos (hq : 0 < q) (i : Fin n) : 0 < exponent b q i := by unfold exponent; split <;> omega

def ram (b : Space n) (q : ℕ) (x : Space n) : Space n := fun i => x i ^ exponent b q i

theorem ram_map (q : ℕ) (b : Space n) : Map C (q+1) (ram b q) := by
  refine Map.pi fun i => ((Map.var (E := Space n) i).pow _).mono ?_
  unfold exponent; split <;> omega

theorem ram_poly (q : ℕ) (b : Space n) : PolyMap (ram b q) :=
  PolyMap.pi fun i => (axis_poly i).pow _

@[simp] theorem ram_zero (h : 0 < q) : ram b q 0 = 0 :=
  funext fun i => zero_pow (exp_pos h i).ne'

@[simp] theorem ram_one (b x : Space n) : ram b 1 x = x := by ext; simp [ram,exponent]

@[simp] theorem ram_mul (b : Space n) (q k : ℕ) (x : Space n) :
    ram b q (ram b k x) = ram b (q*k) x := by
  ext i
  by_cases h : b i = 0 <;> simp [ram,exponent,h,← pow_mul,Nat.mul_comm]

theorem ram_translate (b : Space n) (q : ℕ) (x : Space n) : ram b q (b+x) = b + ram b q x := by
  ext i
  by_cases h : b i = 0 <;> simp [ram,exponent,h]

theorem ram_tends (h : 0 < q) : Tendsto (ram b q) (𝓝 0) (𝓝 0) := by
  simpa [ram_zero h] using ((ram_poly q b).analytic 0).continuousAt.tendsto

theorem ram_reg {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : Space n → F}
    (h : Regular f 0) (hq : 0 < q) : Regular (fun x => f (ram b q x)) 0 := by
  have he : Regular f (ram b q 0) := by rw [ram_zero hq]; exact h
  exact he.pre (ram_poly q b)

theorem ram_der (q : ℕ) (b x v : Space n) (i : Fin n) :
    fderiv ℂ (ram b q) x v i = (exponent b q i : ℂ) * x i^(exponent b q i-1)*v i := by
  let a := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i
  have h := fderiv_apply ((ram_poly q b).analytic x).differentiableAt i
  have he : fderiv ℂ (fun t : Space n => a t ^ exponent b q i) x v = fderiv ℂ (ram b q) x v i :=
    congrArg (fun l : Space n →L[ℂ] ℂ => l v) h
  rw [← he,fderiv_fun_pow _ a.differentiableAt,a.fderiv]
  simp [a,nsmul_eq_mul]

theorem ram_dom (hq : 0 < q) : Dominant (ram b q) 0 := by
  apply Dominant.off (mon_regular 1 0).analytic (mon_nonzero 1)
  refine .of_forall fun t ht => Full.of_derivative ((ram_poly _ _).analytic t) ?_
  intro u v he
  ext i
  have hi : t i ≠ 0 := fun h => ht (mon_vanish (a := 1) (by simp) h)
  have hh := congrFun he i
  rw [ram_der,ram_der] at hh
  exact mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (exp_pos hq i).ne') (pow_ne_zero _ hi)) hh

theorem ram_nonzero {f : Space n → ℂ} (hf : Regular f 0) (hn : ¬ Null f 0) (hq : 0 < q) :
    ¬ Null (fun t => f (ram b q t)) 0 :=
  (ram_dom hq).full.nonzero ((ram_poly q b).analytic 0).continuousAt
    (by rw [ram_zero hq]; exact hf.analytic) (by rwa [ram_zero hq])

def ramPass {I : Type} {U : Ultrafilter I} {v : I → Space n} (hv : Tendsto v U (𝓝 0))
    (b : Space n) (hq : 0 < q) : Passage U v 0 (0 : Space n) where
  π := ram b q
  seq t i := root (exp_pos (b := b) hq i) (v t i)
  tends := tendsto_pi_nhds.mpr (fun i => (root_zero_limit _).comp (tendsto_pi_nhds.mp hv i))
  agrees := .of_forall fun _ => funext fun _ => root_pow _ _
  center := ram_zero hq
  regular := (ram_poly _ _).regular _
  dom := ram_dom hq

theorem Fits.ram {e : Exp n} (h : Fits b e) (q : ℕ) (x : Space n) :
    mon e (Circuit.ram b q x) = mon (fun j => e j*q) x := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : b i = 0
  · simp [Circuit.ram,exponent,hi,← pow_mul,Nat.mul_comm]
  simp [h i hi]

theorem Marked.ram {f : Space n → ℂ} (h : Marked b k f) (hq : 0 < q) :
    Marked b (k*q) (fun x => f (Circuit.ram b q x)) := by
  obtain ⟨A,hA,hb⟩ := h.data
  have hs : degree (fun i => A.e i*q) ≤ k*q := by
    simpa [degree,Finset.sum_mul] using Nat.mul_le_mul_right q hA
  apply marked (hb.pow q) hs (ram_reg (b := b) A.regular hq) (by rw [ram_zero hq]; exact A.nonzero)
  filter_upwards [(ram_tends (b := b) hq).eventually A.eqn] with x hx
  simpa only [hb.ram] using hx

theorem Point.ram {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F] {f : Space n → F}
    (h : Point C k b f) (hq : 0 < q) : Point C (q+1+k) b (fun x => f (Circuit.ram b q x)) := by
  have hp : Point C (q+1) b (fun x => b + Circuit.ram b q x) :=
    (Point.of_map (ram_map q b) b).congr (.of_forall (ram_translate _ _))
  exact h.pre hp (ram_zero hq)

end Circuit

end Mask

/-!
## Scaling without moving the unused coordinates
-/

section MarkedScale

namespace Circuit

variable {n d k : ℕ} {o : Space n} {a : ℕ → Space n → ℂ}

structure Scale (o : Space n) (d : ℕ) (a : ℕ → Space n → ℂ) where
  q : ℕ
  pos : 0 < q
  upper : q ≤ d
  e : Exp n
  fits : Fits o e
  b : ℕ → Space n → ℂ
  regular : ∀ k < d, Regular (b k) 0
  low : ∃ k < d, b k 0 ≠ 0
  vanishes : ∀ k, Null (a k) 0 → b k 0 = 0
  eqn : ∀ k < d, ∀ᶠ z in 𝓝 0, a k (ram o q z) = mon e z ^ (d-k)*b k z

theorem scale (h : Prepared d a) (ha : ∀ i < d, Null (a i) 0 ∨ Marked o k (a i))
    (hn : Nonempty (Index d a)) : ∃ s : Scale o d a, degree s.e ≤ k := by
  classical
  obtain ⟨i,hi⟩ := h.least hn
  let q := d-i.1.val
  have hq : 0 < q := Nat.sub_pos_of_lt i.1.isLt
  let e := (h.entry i).e
  have hh (j : Index d a) := (ha _ j.1.isLt).resolve_left j.2
  have hf (j : Index d a) : Fits o (h.entry j).e := (hh j).2.fits (h.entry j).eqn
  have he := (hh i).1.degree (h.entry i).regular (h.entry i).nonzero (h.entry i).eqn
  have hp : Regular (ram o q) (0 : Space n) := (ram_poly q o).regular _
  have ht : Tendsto (ram o q : Space n → Space n) (𝓝 0) (𝓝 0) := by
    simpa [ram_zero hq] using hp.analytic.continuousAt.tendsto
  have each (k : ℕ) : ∃ b : Space n → ℂ, Regular b 0 ∧ (k = i.1.val → b 0 ≠ 0) ∧
      (Null (a k) 0 → b 0 = 0) ∧ (k < d → ∀ᶠ z in 𝓝 0, a k (ram o q z) = mon e z^(d-k)*b z) := by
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
    have hu : Regular B.u (ram o q 0) := by simpa [ram_zero hq] using B.regular
    refine ⟨fun z => mon p z*B.u (ram o q z),(mon_regular _ _).mul (hu.comp hp),
      ?_,fun hh => (hk.2 hh).elim,?_⟩
    · intro hki
      have hji : j = i := Subtype.ext (Fin.ext hki)
      have hb : B.e = e := by
        change (h.entry j).e = (h.entry i).e
        rw [hji]
      have hz : p = 0 := by ext t; simp [p,hb,hki,q]
      simpa [hz,ram_zero hq] using B.nonzero
    · intro _
      filter_upwards [ht.eventually B.eqn] with z hz
      change a k (ram o q z) = mon B.e (ram o q z) * B.u (ram o q z) at hz
      rw [hz,(show Fits o B.e from hf j).ram,hd,mon_add,mon_pow,mul_assoc]
  choose b hb hi' hc hd using each
  exact ⟨⟨q,hq,Nat.sub_le _ _,e,hf i,b,fun k _ => hb k,
    ⟨i.1.val,i.1.isLt,hi' _ rfl⟩,hc,hd⟩,he⟩

end Circuit

end MarkedScale

/-!
## Propagation of the marked coordinates through cluster splitting
-/

section MarkedControl

namespace Circuit

open Clusters Polynomial

variable {n d D r m k j : ℕ} {P : Probe.Source n d D} {S : Probe.Projection P}
    {β : Space m → Space n} {c : Space m → Space r} {o : Space m}

theorem test {p : Space r → ℂ} (hp : Probe.Provides P p S.A) {w f : Space m → ℂ}
    (hβ : Regular β 0) (hb : Marked o k (fun x => pol S.A (β x)))
    (hw : Regular w 0) (hn : ¬ Null w 0) (hf : Regular f 0)
    (he : ∀ᶠ x in 𝓝 0, ∃ z, P.tuple (β x) z ∧ w x * f x = p z) :
    Null f 0 ∨ Marked o k f := by
  by_cases h : Null f 0
  · exact .inl h
  obtain ⟨u,hu,hg⟩ := hp _ 0 β _ hβ (hw.mul hf) he (nonzero_mul hw hf hn h)
  have hh : Marked o k (fun x => f x * (w x * u x)) := by
    refine hb.congr ?_
    filter_upwards [hg] with x hx
    rw [hx,mul_comm (w x),mul_assoc]
  exact .inr (hh.factor hf (hw.mul hu))

theorem lower (h : Control S β c k) (hb : Keeps o (fun x => pol S.A (β x))) (i : ℕ) (hi : i < r) :
    Null (Clusters.entry c i) 0 ∨ Marked o k (Clusters.entry c i) := by
  obtain ⟨v⟩ := h.trace
  apply test (S.coeff r h.le i hi) h.base ⟨h.bound,hb⟩ (v.scale.pow (r-i))
    (nonzero_pow v.scale v.nonzero (r-i)) (h.entry i)
  filter_upwards [v.witness (by omega)] with x hx
  obtain ⟨z,hz,he⟩ := hx
  exact ⟨z,hz,(he _).symm⟩


theorem ramified (h : Control S β c k) (hb : Keeps o (fun x => pol S.A (β x))) (hj : 0 < j) :
    Control S (fun t => β (ram o j t)) (fun t => c (ram o j t)) (k*j) := by
  obtain ⟨w⟩ := h.trace
  have hh : Marked o k (fun x => pol S.A (β x)) := ⟨h.bound,hb⟩
  refine ⟨h.le,ram_reg h.reg hj,ram_reg h.base hj,(hh.ram hj).1,?_⟩
  exact ⟨⟨_,_,ram_reg w.shift hj,ram_reg w.scale hj,ram_nonzero w.scale w.nonzero hj,
    (ram_tends hj).eventually w.roots⟩⟩

def shrink (s : Circuit.Scale o r (entry c)) (x : Space m) : Space r := fun i => s.b i.val x

theorem shrink_reg (s : Circuit.Scale o r (entry c)) : Regular (shrink s) 0 :=
  Regular.vector fun i => s.regular i.val i.isLt

theorem shrink_move (s : Circuit.Scale o r (entry c)) (hr : 0 < r) : move (shrink s 0) ≠ 0 := by
  have hn : Null (entry c (r-1)) 0 := .of_forall fun x => move_next hr (c x)
  have hh : (form (shrink s 0)).coeff (r-1) = 0 := by
    rw [form_coeff,dite_eq_left (by omega)]
    exact s.vanishes _ hn
  rw [move_fixed hh]
  obtain ⟨k,hk,ha⟩ := s.low
  exact fun h => ha (congrFun h ⟨k,hk⟩)

theorem shrink_eq (s : Circuit.Scale o r (entry c)) : ∀ᶠ x in 𝓝 0,
    form (move (c (ram o s.q x))) = (form (shrink s x)).scaleRoots (mon s.e x) := by
  have he : ∀ᶠ x in 𝓝 0, ∀ i : Fin r,
      entry c i.val (ram o s.q x) = mon s.e x^(r-i.val)*s.b i.val x :=
    eventually_all.mpr fun i => s.eqn i.val i.isLt
  filter_upwards [he] with x hx
  ext k
  rw [coeff_scaleRoots,form_nat]
  by_cases hk : k < r
  · rw [form_coeff (shrink s x),dite_eq_left hk,mul_comm]
    exact hx ⟨k,hk⟩
  simp [form_coeff,hk,Nat.sub_eq_zero_of_le (le_of_not_gt hk)]

theorem shrunk (h : Control S β c k) (hb : Keeps o (fun x => pol S.A (β x))) (s : Circuit.Scale o r (Clusters.entry c)) :
    Control S (fun t => β (ram o s.q t)) (Circuit.shrink s) (k*s.q) := by
  have hh := ramified h hb s.pos
  apply hh.change le_rfl (shrink_reg s) (hh.reg.post mid_poly) (mon_regular s.e 0) (mon_nonzero s.e)
  filter_upwards [shrink_eq s] with x hx z hz
  have ht := scale_root hz (mon s.e x)
  rw [← hx,move_form] at ht
  simpa [Polynomial.IsRoot,eval_comp,add_comm] using ht

end Circuit

end MarkedControl

end
end SharpPeriods.Alteration
