module

public import PeriodAlteration.MonicArithmetic

@[expose] public section

/-!
# Uniform local equations for bounded root lists
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Costs of rescaling and restoring a list of roots
-/

section RootBudgets

namespace Circuit

open Clusters

variable {m r t N K L : ℕ} {C : Palette} {o : Space m} {c : Space m → Space r}

def lowCost (N h : ℕ) := 3^(N*N) * (N+1+h+midCost N)

def scaleCost (N h : ℕ) := N*(lowCost N h+2)

theorem scale_point (hC : Rich C N) (hr : r ≤ N) (hc : Point C K o c)
    (s : Circuit.Scale o r (entry c)) (he : degree s.e ≤ N) :
    Point C (scaleCost N K) o (Circuit.shrink s) := by
  have hq : s.q ≤ N := s.upper.trans hr
  have ht := (hc.ram s.pos).post (Map.move hC hr)
  have ha (j : Fin r) : Point C (lowCost N K) o (s.b j.val) := by
    let e i := s.e i*(r-j.val)
    have hd : degree e ≤ N*N := by
      simpa only [e,degree,Finset.sum_mul] using Nat.mul_le_mul he ((Nat.sub_le _ _).trans hr)
    have h₁ := ht.post (Map.coeff j.val)
    have h₂ : ∀ᶠ x in 𝓝 0, entry c j.val (ram o s.q x) = mon e x * s.b j.val x := by
      simpa only [e,mon_pow] using s.eqn j.val j.isLt
    have hh := h₁.divide_mon (s.regular j.val j.isLt) (s.fits.pow _) h₂
    exact hh.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) (by omega))
  have hh := Point.vector (v := Circuit.shrink s) ha
  exact hh.mono (Nat.mul_le_mul_right _ hr)

def Labeled (C : Palette) (o : Space m) (c : Space m → Space r) (q k : ℕ) :=
  ∃ z : Space m → Space r, Point C k o z ∧ ∀ᶠ x in 𝓝 0, form (c (ram o q x)) = Probe.factors (z x)

variable {q p : ℕ}

theorem Labeled.mono (h : Labeled C o c q K) (hh : K ≤ L) : Labeled C o c q L := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz.mono hh,he⟩

theorem Labeled.enlarge (h : Labeled C o c q K) (hd : q ∣ p) (hp : 0 < p) (hle : p ≤ N) :
    Labeled C o c p (N+1+K) := by
  obtain ⟨j,rfl⟩ := hd
  have hj : 0 < j := Nat.pos_of_mul_pos_left hp
  have he : j ≤ N := (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hp)).trans hle
  obtain ⟨a,ha,hh⟩ := h
  refine ⟨_,(ha.ram hj).mono (by omega),?_⟩
  filter_upwards [(ram_tends (b := o) hj).eventually hh] with x hx
  simpa only [ram_mul] using hx

theorem Labeled.append {d : Space m → Space t} {f : Space m → Space (r+t)}
    (h : Labeled C o c q K) (h' : Labeled C o d q K) (hN : 0 < q)
    (he : ∀ᶠ x in 𝓝 0, form (f x) = form (c x) * form (d x)) : Labeled C o f q (K+K) := by
  obtain ⟨a,ha,he'⟩ := h
  obtain ⟨b,hb,he''⟩ := h'
  refine ⟨fun x => Fin.append (a x) (b x),?_,?_⟩
  · apply ((ha.pair hb).post Map.join).congr
    refine .of_forall fun x => ?_
    apply (splitSpace r t).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> ext i <;> simp
  filter_upwards [(ram_tends (b := o) hN).eventually he,he',he''] with x hx hx' hx''
  rw [hx,hx',hx'',factors_append]

def restoreCost (N h : ℕ) := N*(N+1+h+1 + (N+1+(N+N)+h+1)+1+2)

theorem Labeled.restore (h : Point C K o c) (s : Circuit.Scale o r (entry c))
    (hl : Labeled C o (Circuit.shrink s) q K) (hq : 0 < q) (hC : Rich C N)
    (hdeg : degree s.e ≤ N) (hp : s.q*q ≤ N) (hr : r ≤ N) (hm : m ≤ N) :
    Labeled C o c (s.q*q) (restoreCost N K) := by
  obtain ⟨a,ha,he⟩ := hl
  have hmid := (h.ram (Nat.mul_pos s.pos hq)).post (Map.mid hC hr)
  have hb := (Point.mon (C := C) s.fits).ram hq
  have hq' := (Nat.le_mul_of_pos_left q s.pos).trans hp
  refine ⟨fun x j => mid (c (ram o (s.q*q) x)) + mon s.e (ram o q x) * a x j,?_,?_⟩
  · have hz := Point.vector (fun (j : Fin r) => hmid.add (hb.mul (ha.coord j)))
    exact hz.mono (Nat.mul_le_mul hr (by omega))
  filter_upwards [(ram_tends (b := o) hq).eventually (Circuit.shrink_eq s),he] with x hx he
  rw [ram_mul,he,factors_scale] at hx
  exact move_back hx

theorem Labeled.coincident (h : Point C K o c) (hC : Rich C N) (hr : r ≤ N)
    (hz : ∀ i < r, Null (entry c i) 0) : Labeled C o c 1 (N*(K+3)) := by
  have he : ∀ᶠ x in 𝓝 0, ∀ i : Fin r, entry c i.val x = 0 := eventually_all.mpr fun i => hz _ i.isLt
  have hh := Point.vector (fun _ : Fin r => h.post (Map.mid hC hr))
  refine ⟨fun x _ => mid (c x),hh.mono (Nat.mul_le_mul_right _ hr),?_⟩
  filter_upwards [he] with x hx
  have hv : move (c x) = 0 := by
    ext i
    simpa [entry,form_coeff] using hx i
  have hg : form (move (c x)) = Probe.factors (0 : Space r) := by simp [hv,form,factors_zero]
  simpa using move_back hg

end Circuit

end RootBudgets

/-!
## Uniform arithmetic costs for the factor tree
-/

section EnumerateCost

namespace Circuit

open Clusters

def paired (N h : ℕ) := (N+1+h)+(N+1+h)

def advance (N h : ℕ) :=
  h + (scaleCost N h + splitCost N) + (N+1+N*(h+3)) + (N+1+restoreCost N (paired N h))

def rootCost (N h j : ℕ) := (advance N)^[2*j+1] h

theorem advance_ge (N h : ℕ) : h ≤ advance N h := by unfold advance; omega

theorem root_step (N h j : ℕ) :
    rootCost N h (j+1) = advance N (rootCost N (advance N h) j) := by
  unfold rootCost
  rw [show 2*(j+1)+1 = (2*j+1+1)+1 by omega,Function.iterate_succ_apply',Function.iterate_succ_apply]

theorem root_ge (N h j : ℕ) : advance N h ≤ rootCost N h j := by
  induction j generalizing h with
  | zero => exact le_rfl
  | succ j ih =>
    rw [root_step]
    exact (advance_ge N _).trans ((ih _).trans (advance_ge N _))

variable {n d D r m N H k j : ℕ} {P : Probe.Source n d D} {S : Probe.Projection P}
  {C : Palette} {o : Space m} {β : Space m → Space n} {c : Space m → Space r}

def RootEstimate (S : Probe.Projection P) (C : Palette) (o : Space m) (N j : ℕ) :=
  ∀ r ≤ j, r ≤ N → common r ≤ N → ∀ k, k*common r ≤ N →
    ∀ H (β : Space m → Space n) (c : Space m → Space r),
      Control S β c k → Keeps o (fun x => pol S.A (β x)) → Point C H o c →
        Labeled C o c (common r) (rootCost N H j)

private theorem fork (ih : RootEstimate S C o N j) (hr : r ≤ j+1) (hr' : r ≤ N)
    (hc : common (r-1) ≤ N) (hk : k*common (r-1) ≤ N) (h : Control S β c k)
    (he : Keeps o (fun x => pol S.A (β x))) (hp : Point C (scaleCost N H) o c)
    (hrpos : 0 < r) (hz : move (c 0) ≠ 0) :
    Labeled C o c (common (r-1)) (paired N (rootCost N (advance N H) j)) := by
  obtain ⟨a,b,he',ha,hb,p,q,hq,hpq⟩ := split_exists hrpos hz
  subst r
  obtain ⟨u,v,hu,hv,hm⟩ := split_point hr' hp hq hpq
  have hh : scaleCost N H + splitCost N ≤ advance N H := by unfold advance; omega
  have hv' {t : ℕ} (ht : t < a+b) {u : Space m → Space t} (h₁ : Point C (advance N H) o u)
      (h₂ : ∀ᶠ x in 𝓝 0, form (u x) ∣ form (c x)) :
      Labeled C o u (common (a+b-1)) (N+1+rootCost N (advance N H) j) := by
    have hx := Nat.le_sub_one_of_lt ht
    have hy := Bounds.common_mono hx
    have h₃ := ih t (by omega) (ht.le.trans hr') (hy.trans hc) k ((Nat.mul_le_mul_left _ hy).trans hk)
      _ _ _ (h.divisor ht.le h₁.regular h₂) he h₁
    exact h₃.enlarge (common_dvd hx) (common_pos _) hc
  have h₁ := hv' ha (hu.mono hh) (hm.mono fun x hx => ⟨form (v x),hx⟩)
  have h₂ := hv' hb (hv.mono hh) (hm.mono fun x hx => ⟨form (u x),hx.trans (mul_comm ..)⟩)
  exact h₁.append h₂ (common_pos _) hm

/-- A uniform budget handles all local branch choices and includes the
implicit presentations of the ordered roots. -/
theorem root_estimate (S : Probe.Projection P) (o : Space m) (hC : Rich C N) (hm : m ≤ N)
    (j : ℕ) : RootEstimate S C o N j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro r hr hr' hq k hk H β c h hb hp
    by_cases hi : Nonempty (Index r (entry c))
    swap
    · have hz : ∀ i < r, Null (entry c i) 0 := by
        intro i hi'
        by_contra he
        exact hi ⟨⟨⟨i,hi'⟩,he⟩⟩
      have ha := (Labeled.coincident hp hC hr' hz).enlarge (one_dvd _) (common_pos r) hq
      exact ha.mono ((show N+1+N*(H+3) ≤ advance N H by unfold advance; omega).trans (root_ge ..))
    have hrpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (Classical.choice hi).1.isLt
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨s,hs⟩ := scale h.prepared (lower h hb) hi
      have hdiv := common_step s.pos s.upper
      have hq' := Nat.le_of_dvd (common_pos _) hdiv
      have hk' : (k*s.q)*common (r-1) ≤ N := by
        rw [mul_assoc]; exact (Nat.mul_le_mul_left k hq').trans hk
      have hs' := hs.trans ((Nat.le_mul_of_pos_right k (common_pos r)).trans hk)
      have hb' := (show Marked o k (fun x => pol S.A (β x)) from ⟨h.bound,hb⟩).ram s.pos
      have hv := fork (ih j (by omega)) hr hr' ((Bounds.common_mono (Nat.sub_le ..)).trans hq)
        hk' (shrunk h hb s) hb'.2 (scale_point hC hr' hp s hs') hrpos (Circuit.shrink_move s hrpos)
      let L := rootCost N (advance N H) j
      have hle : H ≤ L := (advance_ge N H).trans ((advance_ge N _).trans (root_ge ..))
      have hm' := Labeled.restore (hp.mono (hle.trans (by unfold paired; omega : L ≤ paired N L))) s hv
        (common_pos _) hC hs' (hq'.trans hq) hr' hm
      rw [root_step]
      exact (hm'.enlarge hdiv (common_pos r) hq).mono (show N+1+restoreCost N (paired N L) ≤ advance N L from Nat.le_add_left ..)

end Circuit

end EnumerateCost

/-!
## Uniform local equations for bounded root lists
-/

section TaggedRoots

namespace Circuit

open Probe Clusters

variable {n d D m N k H : ℕ} {P : Probe.Source n d D} (S : Probe.Projection P)
  {β : Space m → Space n} {o : Space m} {C : Palette}

private theorem pair_coeff (x y : ℂ) : Probe.coeff 0 ![x,y] = -(1/4) * (x-y) * (x-y) := by
  simp [Probe.coeff,Probe.centered,Probe.factors,Polynomial.coeff_zero_eq_eval_zero,mean,Fin.sum_univ_two,Fin.prod_univ_two]
  ring

theorem marked_gap (hd : 2 ≤ d) (h : Regular β 0)
    (hb : Marked o k (fun x => pol S.A (β x))) {f g : Space m → ℂ}
    (hf : Regular f 0) (hg : Regular g 0)
    (he : ∀ᶠ x in 𝓝 0, P.roots (β x) (f x) ∧ P.roots (β x) (g x)) :
    Null (fun x => f x-g x) 0 ∨ Marked o k (fun x => f x-g x) := by
  by_cases hz : Null (fun x => f x-g x) 0
  · exact .inl hz
  have hq := Regular.const (-(1/4) : ℂ) (0 : Space m)
  have hn : ¬ Null (fun _ : Space m => -(1/4) : Space m → ℂ) 0 := nonzero_of_value (by norm_num)
  apply Circuit.test (S.coeff 2 hd 0 (by decide)) h hb (hq.mul (hf.sub hg))
    (nonzero_mul hq (hf.sub hg) hn hz) (hf.sub hg)
  filter_upwards [he] with x hx
  refine ⟨![f x,g x],?_,(pair_coeff _ _).symm⟩
  intro i
  fin_cases i
  · exact hx.1
  exact hx.2


theorem tagged_roots (h : Regular β 0) (hb : Marked o k (fun x => pol S.A (β x)))
    (hf : Point C H o (fun x => P.family (β x))) (hC : Rich C N) (hm : m ≤ N)
    (hd : d ≤ N) (hq : common d ≤ N) (hk : k*common d ≤ N) :
    ∃ z : Space m → Space d, Point C (rootCost N H N) o z ∧
      (∀ᶠ x in 𝓝 0, form (P.family (β (ram o (common d) x))) = Probe.factors (z x)) ∧
        ∀ i j, Null (fun x => z x i - z x j) 0 ∨ Marked o (k*common d) (fun x => z x i - z x j) := by
  obtain ⟨z,hz,he⟩ := root_estimate S o hC hm N d hd hd hq k hk H β _ (S.control h hb.1) hb.2 hf
  refine ⟨z,hz,he,fun i j => ?_⟩
  by_cases h₂ : 2 ≤ d
  swap
  · have hij : i = j := Fin.ext (by omega)
    exact .inl (.of_forall fun _ => by simp [hij])
  have hc := common_pos d
  apply marked_gap S h₂ (ram_reg h hc) (hb.ram hc) (hz.coord i).regular (hz.coord j).regular
  filter_upwards [he] with x hx
  have hu (i : Fin d) : P.roots (β (ram o (common d) x)) (z x i) :=
    (P.family_root _ _).mp (hx.symm ▸ factors_root (z x) i)
  exact ⟨hu i,hu j⟩

end Circuit

end TaggedRoots

end
end SharpPeriods.Alteration
