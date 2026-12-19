module

public import PeriodAlteration.Descent

@[expose] public section

/-!
# Finite lists of polynomials for bounded arithmetic expressions
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Normalizing a finite coefficient palette
-/

section ConstantsNorm

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

def Small (Q : Palette) : Prop := ∀ a ∈ Q.values, ‖a‖ ≤ 1

structure Compressed (C : Palette) where
  A : Palette
  size : A.values.card ≤ C.values.card+4
  small : Small A
  a : ℂ
  ne : a ≠ 0
  mem : a ∈ A.values
  scaled : ∀ c ∈ C.values, c*a ∈ A.values

theorem compress (C : Palette) : Nonempty (Compressed C) := by
  classical
  let r := 1+∑ c ∈ C.values, ‖c‖
  have hr : 1 ≤ r := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have ht : 0 < r := zero_lt_one.trans_le hr
  let a := (r:ℂ)⁻¹
  have ha : ‖a‖ = r⁻¹ := by simp [a,abs_of_pos ht]
  let q := C.values.image fun c => c*a
  let A : Palette := ⟨insert 0 (insert 1 (insert (-1) (insert a q))),by simp,by simp,by simp⟩
  refine ⟨⟨A,?_,?_,a,inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),by simp [A],?_⟩⟩
  · have h := Finset.card_insert_le (0:ℂ) (insert 1 (insert (-1) (insert a q)))
    have h₁ := Finset.card_insert_le (1:ℂ) (insert (-1) (insert a q))
    have h₂ := Finset.card_insert_le (-1:ℂ) (insert a q)
    have h₃ := Finset.card_insert_le a q
    have h₄ : q.card ≤ C.values.card := Finset.card_image_le
    change (insert 0 (insert 1 (insert (-1) (insert a q)))).card ≤ _
    omega
  · intro c hc
    simp only [A,Finset.mem_insert] at hc
    rcases hc with rfl | rfl | rfl | rfl | h
    · simp
    · simp
    · simp
    · rw [ha]; exact inv_le_one_of_one_le₀ hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    rw [norm_mul,ha,← div_eq_mul_inv,div_le_one ht]
    exact (Finset.single_le_sum (fun c _ => norm_nonneg c) hb).trans (le_add_of_nonneg_left zero_le_one)
  · intro c hc
    simp only [A,Finset.mem_insert]
    exact .inr (.inr (.inr (.inr (Finset.mem_image_of_mem _ hc))))

theorem Wire.compress {f : E → ℂ} (h : Wire C k f) (A : Compressed C) :
    ∃ g : E × ℂ → ℂ, Map A.A (k+1) g ∧ ∀ x, g (x,A.a⁻¹) = f x := by
  induction h with
  | const hc =>
    exact ⟨_,(Map.const (A.scaled _ hc)).mul .snd,fun _ => by simp [A.ne]⟩
  | var i => exact ⟨_,((Map.var i).pre Map.fst).mono (Nat.zero_le _),fun _ => rfl⟩
  | mono _ hk ih =>
    obtain ⟨g,hg,h⟩ := ih
    exact ⟨g,hg.mono (Nat.succ_le_succ hk),h⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨a,ha,h⟩ := h₁
    obtain ⟨b,hb,h'⟩ := h₂
    exact ⟨_,ha.add hb,fun x => congrArg₂ (· + ·) (h x) (h' x)⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨a,ha,h⟩ := h₁
    obtain ⟨b,hb,h'⟩ := h₂
    exact ⟨_,ha.mul hb,fun x => congrArg₂ (· * ·) (h x) (h' x)⟩

theorem Map.compress {f : E → F} (h : Map C k f) (A : Compressed C) :
    ∃ g : E × ℂ → F, Map A.A (k+1) g ∧ ∀ x, g (x,A.a⁻¹) = f x := by
  choose g hg he using fun i => (h i).compress A
  let u (x : E × ℂ) : Space (dim F) := fun i => g i x
  have hu : Map A.A (k+1) u := Map.pi hg
  refine ⟨_,hu.post Map.unpack,fun x => ?_⟩
  have hv : u (x,A.a⁻¹) = Circuit.vec F (f x) := funext fun i => he i x
  change (Circuit.vec F).symm (u _) = _
  rw [hv,ContinuousLinearEquiv.symm_apply_apply]

end Circuit

end ConstantsNorm

/-!
## Adjoining one variable to recover all original coefficients
-/

section TagNorm

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

theorem Tag.compress {f : E → F} {x : E} (h : Tag C k f x) (A : Compressed C) :
    Tag A.A (k+3) f x := by
  cases h with
  | @of_data W _ _ _ T hd hp ho =>
    obtain ⟨p,hp',ep⟩ := hp.compress A
    obtain ⟨g,hg,eg⟩ := ho.compress A
    let u := A.a⁻¹
    let z (v : E × (ℂ × W)) := ((v.1,v.2.2),v.2.1)
    let a (v : E × (ℂ × W)) := A.a*v.2.1 - 1
    have hz : Map A.A 0 z := (Map.fst.pair (Map.snd.comp .snd)).pair (Map.fst.comp .snd)
    have ha : Map A.A 3 a :=
      ((Map.const A.mem).mul (Map.fst.comp .snd)).sub ((Map.const A.A.one).mono (by decide))
    let c (v : E × (ℂ × W)) := (a v,p (z v))
    let d (v : E × (ℂ × W)) := g (z v)
    let w t := (u,T.y t)
    have hc : Map A.A (k+3) c := (ha.mono (by omega)).pair ((hp'.pre hz).mono (by omega))
    have hd' : Map A.A (k+3) d := (hg.pre hz).mono (by omega)
    have h₁ : ∀ᶠ t in 𝓝 x, c (t,w t) = 0 := by
      filter_upwards [T.zero] with t ht
      simp [c,z,a,w,u,ep,ht,A.ne]
    have h₂ : ∀ᶠ t in 𝓝 x, d (t,w t) = f t := by
      filter_upwards [T.value] with t ht
      exact (eg _).trans ht
    have hn : Nonsingular c (x,w x) := by
      rintro ⟨s,t⟩ hv
      let h (y : ℂ × W) := p ((x,y.2),y.1)
      let f (y : ℂ × W) := A.a*y.1-1
      have hh : AnalyticAt ℂ h (w x) :=
        (hp'.poly.analytic _).comp ((analyticAt_const.prod analyticAt_snd).prod analyticAt_fst)
      have hf : AnalyticAt ℂ f (w x) := (analyticAt_const.mul analyticAt_fst).sub analyticAt_const
      rw [D_slice (hc.poly.analytic _)] at hv
      change D (fun y => (f y,h y)) (w x) (s,t) = 0 at hv
      rw [D_pair hf hh] at hv
      have he := congrArg Prod.fst hv
      have hh' := congrArg Prod.snd hv
      have hd'' := (((ContinuousLinearMap.fst ℂ ℂ W).hasFDerivAt (x := w x)).const_mul A.a).sub_const 1
      have he' : A.a*s = 0 := (congrArg (fun L : (ℂ × W) →L[ℂ] ℂ => L (s,t)) hd''.fderiv).symm.trans he
      have hs : s = 0 := (mul_eq_zero.mp he').resolve_left A.ne
      subst s
      change D h (u,T.y x) (0,t) = 0 at hh'
      have ht : t = 0 := by
        apply T.regular
        rw [D_slice (T.eqns.analytic _)]
        rw [D_slice hh] at hh'
        simpa only [h,u,ep] using hh'
      simp [ht]
    let S : Presentation x f (ℂ × W) :=
      ⟨c,d,w,hc.poly,hd'.poly,analyticAt_const.prod T.analytic,h₁,h₂,hn⟩
    exact .of_data S (by change 1+dim W ≤ _; omega) hc hd'

theorem Point.compress {b : E} {f : E → F} (h : Point C k b f) (A : Compressed C) :
    Point A.A (k+3) b f := Tag.compress h A

end Circuit

end TagNorm

/-!
## Finite lists of polynomials for bounded arithmetic expressions
-/

section Grammar

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

open AlgebraicChart

def products {m : ℕ} (s : Finset (Boxes.CPoly m)) :=
  s ∪ Finset.image₂ (·+·) s s ∪ Finset.image₂ (·*·) s s

def menu (m : ℕ) (C : Palette) : ℕ → Finset (Boxes.CPoly m)
  | 0 => C.values.image MvPolynomial.C ∪ Finset.univ.image MvPolynomial.X
  | i+1 => products (menu m C i)

theorem menu_up {m : ℕ} : Monotone (menu m C) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left.trans Finset.subset_union_left

theorem Wire.select {f : E → ℂ} (h : Wire C k f) :
    ∃ P ∈ menu (dim E) C k, ∀ x, pol P (vec E x) = f x := by
  induction h with
  | const h => exact ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ h),fun _ => MvPolynomial.eval_C _⟩
  | var i => exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      fun _ => MvPolynomial.eval_X _⟩
  | mono _ hk ha =>
    obtain ⟨p,hp,he⟩ := ha
    exact ⟨p,menu_up hk hp,he⟩
  | add _ _ ha hb =>
    obtain ⟨p,hp,he⟩ := ha
    obtain ⟨q,hq,hf⟩ := hb
    exact ⟨p+q,Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hp hq)),
      fun x => (map_add _ _ _).trans (congrArg₂ (·+·) (he x) (hf x))⟩
  | mul _ _ ha hb =>
    obtain ⟨p,hp,he⟩ := ha
    obtain ⟨q,hq,hf⟩ := hb
    exact ⟨p*q,Finset.mem_union_right _ (Finset.mem_image₂_of_mem hp hq),
      fun x => (map_mul _ _ _).trans (congrArg₂ (·*·) (he x) (hf x))⟩

theorem Map.select {f : E → F} (h : Map C k f) :
    ∃ P : Fin (dim F) → Boxes.CPoly (dim E), (∀ i, P i ∈ menu (dim E) C k) ∧
      ∀ x, evaluate P (Circuit.vec E x) = Circuit.vec F (f x) := by
  choose p hp he using fun i => (h i).select
  exact ⟨p,hp,fun x => funext fun i => he i x⟩

def update (t : ℕ) := t+t+t*t+t*t+1

def menuCost (s k : ℕ) := update^[k] s

theorem menu_step (s k : ℕ) : menuCost s (k+1) = update (menuCost s k) :=
  Function.iterate_succ_apply' _ _ _

def Cheap {m : ℕ} (S : Finset (Boxes.CPoly m)) (t : ℕ) : Prop :=
  S.card ≤ t ∧ ∀ p ∈ S, Size p t

theorem Cheap.step {m t : ℕ} {S : Finset (Boxes.CPoly m)} (h : Cheap S t) :
    Cheap (products S) (update t) := by
  have hc (f : Boxes.CPoly m → Boxes.CPoly m → Boxes.CPoly m) :
      (Finset.image₂ f S S).card ≤ t*t :=
    (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul h.1 h.1)
  refine ⟨?_,fun p hp => ?_⟩
  · unfold products
    refine (Finset.card_union_le ..).trans ((Nat.add_le_add ((Finset.card_union_le ..).trans
      (Nat.add_le_add h.1 (hc _))) (hc _)).trans ?_)
    unfold update; omega
  simp only [products,Finset.mem_union,Finset.mem_image₂] at hp
  rcases hp with (h₁ | ⟨a,ha,b,hb,rfl⟩) | ⟨a,ha,b,hb,rfl⟩
  · exact (h.2 p h₁).mono (by unfold update; omega)
  · exact ((h.2 a ha).add (h.2 b hb)).mono (by unfold update; omega)
  exact ((h.2 a ha).mul (h.2 b hb)).mono (by unfold Size.product update; omega)

theorem menu_budget {m T : ℕ} (hC : Small C) (h : C.values.card + m + 1 ≤ T) (k : ℕ) :
    Cheap (menu m C k) (menuCost T k) := by
  induction k with
  | zero =>
    change Cheap _ T
    have ht : 1 ≤ T := by omega
    refine ⟨?_,fun p hp => ?_⟩
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
        (Finset.card_image_le.trans_eq (Finset.card_fin m))).trans (by omega))
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
      exact (Size.const (K := 1) (by simpa using hC c hc)).mono ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact (Size.var j).mono ht
  | succ k ih => rw [menu_step]; exact ih.step

end Circuit

end Grammar

end
end SharpPeriods.Alteration
