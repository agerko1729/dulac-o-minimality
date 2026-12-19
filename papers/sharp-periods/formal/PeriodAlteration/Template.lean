module

public import PeriodAlteration.Circuit

@[expose] public section

/-!
# Degree control for divided differences of the defining equations
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Size of an implicit presentation over a fixed set of constants
-/

section Template

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

inductive Tag (C : Palette) (k : ℕ) (f : E → F) (x : E) : Prop where
  | of_data {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Layout W]
      (A : Presentation x f W) (size : dim W ≤ k) (eqns : Map C k A.p) (out : Map C k A.o)

variable {f g : E → F} {x : E}

theorem Tag.regular (h : Tag C k f x) : Regular f x := by
  cases h with
  | @of_data W _ _ _ A _ _ _ =>
    have := finite W
    exact .of_presentation A

theorem Tag.mono (h : Tag C k f x) (hk : k ≤ l) : Tag C l f x := by
  cases h with
  | of_data A hw hp ho => exact .of_data A (hw.trans hk) (hp.mono hk) (ho.mono hk)

theorem Tag.more {D : Palette} (h : Tag C k f x) (hC : C.values ⊆ D.values) : Tag D k f x := by
  cases h with
  | of_data A hw hp ho => exact .of_data A hw (hp.more hC) (ho.more hC)

theorem Tag.congr (h : Tag C k f x) (he : f =ᶠ[𝓝 x] g) : Tag C k g x := by
  cases h with
  | of_data A hw hp ho =>
    exact .of_data {A with value := A.value.and he |>.mono fun _ h => h.1.trans h.2} hw hp ho

theorem Map.tag (h : Map C k f) (x : E) : Tag C k f x := by
  let A : Presentation x f (Space 0) :=
    { p := Prod.snd, o := fun t => f t.1, y := fun _ => 0
      eqns := .snd, out := h.poly.comp .fst, analytic := analyticAt_const
      zero := .of_forall fun _ => rfl, value := .of_forall fun _ => rfl
      regular := fun v _ => Subsingleton.elim v 0 }
  exact .of_data A (Nat.zero_le _) (Map.snd.mono (Nat.zero_le _)) (h.pre .fst)

theorem Tag.pre {v : F → G} (h : Tag C k v (f x)) (hf : Map C l f) :
    Tag C (l+k) (fun t => v (f t)) x := by
  cases h with
  | @of_data W _ _ _ A hw hp ho =>
    have hc : Map C l (fun z : E × W => (f z.1,z.2)) := (hf.pre .fst).pair (Map.snd.mono (Nat.zero_le _))
    exact .of_data (A.pre hf.poly) (hw.trans (Nat.le_add_left ..)) (hp.comp hc) (ho.comp hc)

theorem Tag.post {v : F → G} (h : Tag C k f x) (hv : Map C l v) :
    Tag C (k+l) (fun t => v (f t)) x := by
  cases h with
  | of_data A hw hp ho =>
    have hk := Nat.le_add_right k l
    exact .of_data
      { A with o := fun t => v (A.o t), out := hv.poly.comp A.out
               value := A.value.mono fun _ h => congrArg v h }
      (hw.trans hk) (hp.mono hk) (hv.comp ho)

theorem Tag.graph (h : Tag C k f x) : Tag C k (fun t => (t,f t)) x := by
  cases h with
  | of_data A hw hp ho =>
    exact .of_data
      { A with o := fun t => (t.1,A.o t), out := PolyMap.fst.pair A.out
               value := A.value.mono fun _ h => Prod.ext rfl h } hw hp ((Map.fst.mono (Nat.zero_le _)).pair ho)

theorem Map.left : Map C 0 (Alteration.left E F G) := Map.fst.pair (Map.fst.comp .snd)

theorem Map.bracket : Map C 0 (rebracket E F G) := Map.left.pair (Map.snd.comp .snd)

theorem Tag.comp {v : F → G} (h : Tag C l v (f x)) (hf : Tag C k f x) :
    Tag C (k+l) (fun t => v (f t)) x := by
  cases hf with
  | @of_data W _ _ _ A ha h₁ h₂ =>
    have he := A.value.self_of_nhds
    rw [← he] at h
    cases h with
    | @of_data Z _ _ _ B hb h₃ h₄ =>
      let T := A.stack (B.pre A.out)
      have hL : Map C k (fun t : E × (W × Z) => (A.o (left E W Z t),t.2.2)) :=
        (h₂.pre Map.left).pair ((Map.snd.comp Map.snd).mono (Nat.zero_le _))
      have hq : Map C (k+l) T.p :=
        ((h₁.pre Map.left).mono (Nat.le_add_right ..)).pair (h₃.comp hL)
      have ho : Map C (k+l) T.o := h₄.comp hL
      exact (Tag.of_data T (Nat.add_le_add ha hb) hq ho).congr (A.value.mono fun _ he => congrArg v he)

theorem Tag.pair {v : E → G} (hf : Tag C k f x) (hv : Tag C l v x) :
    Tag C (k+l) (fun t => (f t,v t)) x := by
  have ha : Tag C l (fun t : E × F => v t.1) (x,f x) := by
    simpa using hv.pre (f := Prod.fst) (x := (x,f x)) Map.fst
  have hb := ha.graph.comp (f := fun t => (t,f t)) (x := x) hf.graph
  exact hb.post ((Map.snd.comp .fst).pair .snd)

theorem Map.implicit {p : E × F → F} (hp : Map C k p) (hy : AnalyticAt ℂ f x)
    (hz : ∀ᶠ t in 𝓝 x, p (t,f t) = 0) (hn : Nonsingular p (x,f x)) :
    Tag C (k+dim F) f x := by
  let A : Presentation x f F :=
    ⟨p,Prod.snd,f,hp.poly,PolyMap.snd,hy,hz,.of_forall fun _ => rfl,hn⟩
  exact .of_data A (Nat.le_add_left ..) (hp.mono (Nat.le_add_right ..)) (Map.snd.mono (Nat.zero_le _))

end Circuit

end Template

/-!
## Degree control for divided differences of the defining equations
-/

section Delta

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

abbrev Triple (E : Type) := (E × E) × E

/-- Directional divided difference as an arithmetic expression on three arguments. -/
structure Delta (C : Palette) (k : ℕ) (f : E → F) where
  q : Triple E → F
  map : Map C k q
  sub : ∀ x y, q ((x,y),x-y) = f x - f y
  hom : ∀ x (a : ℂ) v, q (x,a • v) = a • q (x,v)
  der : ∀ x v, q ((x,x),v) = D f x v

theorem Wire.delta {f : E → ℂ} (h : Wire C k f) : Nonempty (Delta C (3*k) f) := by
  induction h with
  | const hc =>
    exact ⟨⟨_,Map.zero,fun _ _ => (sub_self _).symm,fun _ _ _ => (smul_zero _).symm,
      fun _ _ => by simp [D]⟩⟩
  | var i =>
    let L := (ContinuousLinearMap.proj i).comp (vec E).toContinuousLinearMap
    exact ⟨⟨_,(Map.var i).pre Map.snd,fun x y => map_sub L x y,
      fun _ a v => map_smul L a v,fun x v => (D_linear L x v).symm⟩⟩
  | mono _ h hg =>
    obtain ⟨T⟩ := hg
    exact ⟨{ T with map := T.map.mono (Nat.mul_le_mul_left 3 h) }⟩
  | @add k f g hf hg h₁ h₂ =>
    obtain ⟨A⟩ := h₁
    obtain ⟨B⟩ := h₂
    refine ⟨⟨_,(A.map.add B.map).mono (by omega),?_,?_,?_⟩⟩
    · intro x y; simp only [A.sub,B.sub]; ring
    · intro x a v; simp only [A.hom,B.hom,smul_add]
    · intro x v
      rw [A.der,B.der]
      unfold D
      rw [fderiv_fun_add (hf.poly.analytic x).differentiableAt (hg.poly.analytic x).differentiableAt]
      rfl
  | @mul k f g hf hg h₁ h₂ =>
    obtain ⟨A⟩ := h₁
    obtain ⟨B⟩ := h₂
    have h₃ : Map C (3*k) (fun z : Triple E => f z.1.1) :=
      (hf.asMap.pre (Map.fst.comp .fst)).mono (by omega)
    have h₄ : Map C (3*k) (fun z : Triple E => g z.1.2) :=
      (hg.asMap.pre (Map.snd.comp .fst)).mono (by omega)
    let q (z : Triple E) := f z.1.1 * B.q z + g z.1.2 * A.q z
    refine ⟨⟨q,((h₃.mul B.map).add (h₄.mul A.map)).mono (by omega),?_,?_,?_⟩⟩
    · intro x y; simp only [q,A.sub,B.sub]; ring
    · intro x a v; simp only [q,A.hom,B.hom,smul_eq_mul]; ring
    · intro x v
      unfold q
      rw [A.der,B.der]
      unfold D
      rw [fderiv_fun_mul (hf.poly.analytic x).differentiableAt (hg.poly.analytic x).differentiableAt]
      rfl

theorem Map.delta {f : E → F} (h : Map C k f) : Nonempty (Delta C (3*k) f) := by
  let A i := Classical.choice ((h i).delta)
  let q (z : Triple E) := (Circuit.vec F).symm (fun i => (A i).q z)
  have he (z) (i) : atCoord i (q z) = (A i).q z := by simp [atCoord,q]
  refine ⟨⟨q,fun i => ?_,?_,?_,?_⟩⟩
  · simp only [he]
    exact (A i).map.wire
  · intro x y
    apply (Circuit.vec F).injective
    rw [map_sub]; ext i
    exact (he _ i).trans ((A i).sub x y)
  · intro x a v
    apply (Circuit.vec F).injective
    rw [map_smul]; ext i
    change atCoord i (q _) = a • atCoord i (q _)
    rw [he,he,(A i).hom]
  · intro x v
    apply (Circuit.vec F).injective
    ext i
    change atCoord i (q _) = _
    rw [he,(A i).der]
    let L := (ContinuousLinearMap.proj i).comp (Circuit.vec F).toContinuousLinearMap
    change D (fun x => L (f x)) x v = L (D f x v)
    rw [D_comp (L.analyticAt _) (h.poly.analytic _),D_linear]

end Circuit

end Delta

end
end SharpPeriods.Alteration
