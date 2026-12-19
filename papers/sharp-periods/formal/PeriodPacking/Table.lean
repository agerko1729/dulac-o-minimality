module

public import Mathlib.Computability.Primrec.Basic
public import PeriodPacking.Profile

@[expose] public section

/-!
# Primitive recursive and monotone bounds for window profiles and packing
-/

namespace SharpPeriods.Packing

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Packing local models with a fixed coefficient map
-/

section PackedPart

open SharpLN.LN Boxes AlgebraicChart Horizontal Metric

variable {j r T b : ℕ} {W : RawChart j} {B : Ordinary j r}

namespace RawChart.Window

variable (v : W.Window B)

def pack (hp : degreeBound W.map b) : Part B b :=
  ⟨W.n,W.a,v.l,v.A,v.P,by rwa [v.map],v.circles,shell v.D (1/2),
    compact_shell _ (by norm_num) (by norm_num),fun _ h => (shell_part _ (by norm_num) (by norm_num) h).1⟩

theorem pack_scale (hp : degreeBound W.map b) (h : Estimates v.P v.D T) :
    (v.pack hp).Scale (profileRate T) := by
  have ht : T ≤ profileRate T := (index_le T).trans (entry_profile T)
  refine ⟨h.pos.trans_le ht,h.dim.trans ht,h.aux.trans ht,h.rows.trans ht,?_,?_⟩
  · intro x hx i
    have hz := (shell_part v.D (by norm_num) (by norm_num) hx).2
    exact (h.box hz i).trans (Nat.cast_le.mpr ((width_le T).trans (entry_profile T)))
  exact fun _ _ => ⟨v.D,h.profile,fun _ hx => shell_inner _ hx.2⟩

theorem covers (hp : degreeBound W.map b) {y : Space (W.n+W.a)}
    (h : y ∈ W.good) (hy : y ∈ RawChart.half v.D) : point W.map y ∈ (v.pack hp).image := by
  have ha : y ∈ v.A.good := by
    refine ⟨⟨v.D.sub hy.1,?_⟩,?_⟩
    · rw [v.eqs]; exact h.1
    change ∀ i : Fin W.n, evaluate v.A.eqs y (i.castAdd W.a) ≠ 0
    rw [v.eqs]; exact h.2
  exact ⟨y,⟨half_shell _ ⟨hy,ha.1⟩,ha⟩,by change point v.P.map y = _; rw [v.map]⟩

end RawChart.Window

theorem RawChart.pack (W : RawChart j) (B : Ordinary j r) (hp : degreeBound W.map b) (hT : 0<T) :
    ∃ s : Finset (Part B b), s.card ≤ Part.countCap T ∧ (∀ Q ∈ s, Q.Scale (profileRate T)) ∧
      ∀ y, W.GoodLift B T y → ∃ Q ∈ s, point W.map y ∈ Q.image := by
  classical
  let X := {y | W.GoodLift B T y}
  by_cases hX : X.Nonempty
  swap
  · exact ⟨∅,by simp,by simp,fun y hy => (hX ⟨y,hy⟩).elim⟩
  have hdim : W.n+W.a ≤ T+T := by
    obtain ⟨_,_,_,v,hv,_⟩ := hX
    exact hv.ambient
  obtain ⟨s,hs,he,hc⟩ := Mesh.choose_cover (fun v : W.Window B => Estimates v.P v.D T)
    (fun v => RawChart.half v.D) X (fun _ h => h.2.1) hT (by
      intro y hy
      obtain ⟨v,hv,hh⟩ := hy.2.2
      exact ⟨v,hv,fun _ hx => hh ⟨hx.1,hx.2.1⟩⟩)
  let f (v : W.Window B) := v.pack hp
  refine ⟨s.image f,Finset.card_image_le.trans (hs.trans ?_),?_,?_⟩
  · unfold Part.countCap Mesh.count
    exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add hdim hdim)
  · intro P hP
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hP
    exact v.pack_scale hp (he v hv)
  intro y hy
  obtain ⟨v,hv,hm⟩ := mem_iUnion₂.mp (hc hy)
  exact ⟨f v,Finset.mem_image_of_mem _ hv,v.covers hp hy.1 hm⟩

end PackedPart

/-!
## A uniform family covering all coefficient lifts
-/

section TablesPacking

open SharpLN.LN Boxes AlgebraicChart Horizontal

variable {j r k t T U b d : ℕ} {B : Ordinary j r}
  {W : Fin t → RawChart j} {I : Input k j d b}

def rate (T : ℕ) := T + profileRate T + T*Part.countCap T

theorem le_rate (T : ℕ) : T ≤ rate T := by unfold rate; omega

theorem weak_rate (T : ℕ) : profileRate T ≤ rate T := by unfold rate; omega

theorem parts_rate (T : ℕ) : T*Part.countCap T ≤ rate T := Nat.le_add_left ..

/-- A fixed list of coefficient maps and a uniform local estimate
give a finite family of compact chart parts. The selected logarithmic
row models may vary from point to point. -/
theorem packed (hc : Covers W B T) (ht : 0<T) (hp : ∀ i, degreeBound (W i).map b)
    (hI : MapsTo (baseMap I.map) I.source B.base)
    (h₁ : k ≤ T) (h₂ : j ≤ T) (h₃ : r ≤ T) (h₄ : d ≤ T) (h₅ : b ≤ T) (h₆ : t ≤ T) :
    ∃ t', ∃ A : Family B I t', A.Scale (rate T) := by
  classical
  choose s hs hP hcov using fun i => (W i).pack B (hp i) ht
  let J := Σ i, {P // P ∈ s i}
  let e := Fintype.equivFin J
  let Q (i : Fin (Fintype.card J)) := (e.symm i).2.val
  have hcard : Fintype.card J ≤ rate T := by
    have hh : ∑ i, (s i).card ≤ t*Part.countCap T := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
    simp only [J,Fintype.card_sigma,Fintype.card_coe]
    exact hh.trans ((Nat.mul_le_mul_right _ h₆).trans (parts_rate T))
  have hfull (x) (hx : x ∈ I.source) : baseMap I.map x ∈ ⋃ i, (Q i).image := by
    obtain ⟨i,y,hy,he⟩ := hc _ (hI hx)
    obtain ⟨P,hp,hz⟩ := hcov i y hy
    let u : J := ⟨i,⟨P,hp⟩⟩
    have hh : Q (e u) = P := congrArg (fun x : J => x.2.val) (e.symm_apply_apply u)
    exact mem_iUnion.mpr ⟨e u,by rw [hh,← he]; exact hz⟩
  let A : Family B I (Fintype.card J) := ⟨Q,fun x hx => subset_closure ⟨hx,hfull x hx⟩⟩
  have h := le_rate T
  refine ⟨_,A,h₁.trans h,h₂.trans h,h₃.trans h,h₄.trans h,h₅.trans h,hcard,?_⟩
  intro i
  exact (hP _ _ (e.symm i).2.property).mono (weak_rate T)

theorem family (hc : Covers W B T) (ht : 0<T) (hp : ∀ i, degreeBound (W i).map b)
    (hI : MapsTo (baseMap I.map) I.source B.base) (hu : T+k+j+r+b+d+t ≤ U) :
    ∃ t', ∃ A : Family B I t', A.Scale (rate U) := by
  exact packed (hc.mono (by omega)) (by omega) hp hI (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

end TablesPacking

/-!
## Primitive recursive and monotone bounds for window profiles and packing
-/

section PackingRates

open AlgebraicChart

variable {f g : ℕ → ℕ}

private theorem add (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem mul (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem power (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x ^ g x) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hf hg

theorem profileRate_pr : Primrec profileRate := by
  have hw : Primrec width := add (add (.const 1) .id) .id
  have hm : Primrec mass := mul (power .succ (add .id .id)) .id
  have he : Primrec entry := add (add hw hm) (mul hm (power hw .id))
  have hc : Primrec pairCost := add (add he he) (mul he he)
  exact add (add he hc) (mul hc hc)

theorem rate_pr : Primrec rate := by
  have h := add .id .id
  have hm : Primrec Part.countCap := power (add (mul (mul (.const 4) .id) .id) (.const 1)) (add h h)
  exact add (add .id profileRate_pr) (mul .id hm)

theorem profileRate_mono : Monotone profileRate := by
  intro i j hij
  have hw : width i ≤ width j := by unfold width; omega
  have hm : mass i ≤ mass j := by
    unfold mass
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.succ_le_succ hij) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.add_le_add hij hij))) hij
  have he : entry i ≤ entry j := Nat.add_le_add (Nat.add_le_add hw hm) (Nat.mul_le_mul hm
    ((Nat.pow_le_pow_left hw _).trans (Nat.pow_le_pow_right (by unfold width; omega) hij)))
  have hc : pairCost i ≤ pairCost j := Nat.add_le_add (Nat.add_le_add he he) (Nat.mul_le_mul he he)
  exact Nat.add_le_add (Nat.add_le_add he hc) (Nat.mul_le_mul hc hc)

theorem rate_mono : Monotone rate := by
  intro i j hij
  have hm : Part.countCap i ≤ Part.countCap j := by
    have he : 4*i*i+1 ≤ 4*j*j+1 := Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hij) hij)
    unfold Part.countCap Mesh.count
    exact (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.add_le_add (Nat.add_le_add hij (profileRate_mono hij)) (Nat.mul_le_mul hij hm)

end PackingRates

end
end SharpPeriods.Packing
