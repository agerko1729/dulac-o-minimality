module

public import PeriodDiagram.Motion
public import PeriodDiagram.Descend
public import PeriodStokes.Germs

@[expose] public section

/-!
# Semialgebraic total chains

Taking the union of the permitted simplices over
all budgets gives the support used for comparison
with ordinary total homology.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains

namespace SharpPeriods.Diagram

namespace System.Description

variable {G : Shape} {D : System G} (R : D.Description)

def union (n : ℕ) (i : G.Node) := {σ | ∃ d, σ ∈ R.item n i d}

theorem priced {n : ℕ} {i : G.Node} {x : Chain (D.X i) n} :
    x ∈ supports (R.union n i) ↔ ∃ d, R.Charged d n i x := by
  classical
  constructor
  · intro h
    choose d hd using (show ∀ σ : x.support, ∃ d, σ.val ∈ R.item n i d from fun σ => h σ.2)
    let b := x.support.card + Finset.univ.sup d
    refine ⟨b,fun σ hσ => ?_,Nat.le_add_right ..⟩
    have he := Finset.le_sup (f := d) (Finset.mem_univ (⟨σ,hσ⟩ : x.support))
    exact R.mono _ _ (he.trans (Nat.le_add_left ..)) (hd ⟨σ,hσ⟩)
  · rintro ⟨d,hd⟩ σ hσ
    exact ⟨d,hd.belongs hσ⟩

def ordinary (h : ∀ n d, ∃ b, R.ArrowCharge n d b) : D.Supported where
  node n i := supports (R.union n i)
  arrows n i j e _ hx := supports_push (S := R.union n j) (fun σ ⟨d,hd⟩ => by
    obtain ⟨b,hb⟩ := h n d
    exact ⟨b,hb i j e σ hd⟩) hx

theorem shift (h : ∀ n d, ∃ b, R.ArrowCharge n d b)
    (hc : ∀ k, ∃ a, R.NodeCycles k a) (hf : ∀ n a, ∃ b, R.Fillers n a b) :
    Nonempty (R.ordinary h).Shift := by
  apply Supported.shift_of_liftable
  intro n i x hx
  obtain ⟨d,hd⟩ := hc n
  cases n with
  | zero =>
    obtain ⟨y,hy⟩ := hd _ le_rfl i x trivial
    exact ⟨y,R.priced.mpr ⟨_,hy⟩⟩
  | succ n =>
    obtain ⟨a,ha⟩ := R.priced.mp hx
    obtain ⟨b,hb⟩ := hf n a
    obtain ⟨z,hz,he⟩ := hb _ _ ha
    have ht : ClosedNode (D := D) (n+1) i (x-z) := by
      change boundary _ n _ = 0
      rw [map_sub,hz,sub_self]
    obtain ⟨y,hy⟩ := hd _ le_rfl i _ ht
    have hu := hy.add he
    rw [sub_right_comm,sub_add_cancel] at hu
    exact ⟨y,R.priced.mpr ⟨_,hu⟩⟩

end System.Description

namespace Coordinates

variable {G : Shape} {a N : ℕ} {B : Bundle G (RealSpace a)} {V : Set (RealSpace a)}
    (F : Coordinates B) (t : RealSpace a)

theorem tame_eq (n : ℕ) (i : G.Node) : (F.node t).union n i = tame (F.place t i) n :=
  Set.ext fun _ => exists_congr fun _ => sample_iff _

def Tame (x : (B.fiber t).Total) : Prop := ∀ n i, x n i ∈ supports (tame (F.place t i) n)

variable {F t}

theorem Maps.bounded (h : F.Maps V N) (ht : t ∈ V) (n d : ℕ) :
    ∃ b, (F.node t).ArrowCharge n d b := by
  classical
  let m := Finset.univ.sup F.dim
  let b := 4+N+d+10^(n+m+m)
  have hb : 4+N+d ≤ b := Nat.le_add_right ..
  have hl (i) : F.dim i ≤ m := Finset.le_sup (Finset.mem_univ i)
  let _ : Fact (4 ≤ b) := ⟨by omega⟩
  have hr := (h.restrict Subset.rfl (show N ≤ b by omega)).charge ht (l := 0)
    (n := n) (fun i j => (Nat.pow_le_pow_right (by decide : 0 < 10)
      (show n+F.dim i+F.dim j ≤ n+m+m by have := hl i; have := hl j; omega)).trans (Nat.le_add_left ..))
  rw [price.zero] at hr
  exact ⟨_,fun i j e σ hσ => hr i j e σ ((F.node t).mono _ _ (show d ≤ b by omega) hσ)⟩

def Maps.support (h : F.Maps V N) (ht : t ∈ V) := (F.node t).ordinary (h.bounded ht)

theorem Maps.node_eq (h : F.Maps V N) (ht : t ∈ V) (n i) :
    (h.support ht).node n i = supports (tame (F.place t i) n) := by
  change supports _ = _
  rw [tame_eq]

theorem Maps.all_iff (h : F.Maps V N) (ht : t ∈ V) (x : (B.fiber t).Total) :
    x ∈ (h.support ht).all ↔ F.Tame t x := by
  change (∀ n i, x n i ∈ (h.support ht).node n i) ↔ _
  simp only [h.node_eq,Tame]

theorem Maps.tame (h : F.Maps V N) (ht : t ∈ V) {n : ℕ} {i j : G.Node}
    (e : G.Edge i j) {σ : Simp ((B.fiber t).X j) n} (hσ : σ ∈ tame (F.place t j) n) :
    (B.map i j e t).comp σ ∈ tame (F.place t i) n := by
  rw [← tame_eq] at hσ ⊢
  obtain ⟨d,hd⟩ := hσ
  obtain ⟨b,hb⟩ := h.bounded ht n d
  exact ⟨b,hb _ _ e σ hd⟩

end Coordinates

end SharpPeriods.Diagram

end

/-!
## Fiberwise de Rham cocycles

A form is only used when its simplex degree plus
the column number is the total degree. Differential
identities are tested by pullback to analytic germs
in the fiber. All the germs in such a test have
the same source, including the arrow composites.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains

namespace SharpPeriods.Diagram

variable {G : Shape} {a : ℕ} {B : Bundle G (RealSpace a)} (F : Coordinates B)

def Forms := ∀ n i, RealSpace (a+F.dim i) → Form n (F.dim i) ℂ

namespace Forms

variable {F} (ω : Forms F) (t : RealSpace a) (n k : ℕ) (j : G.Node)

def field (y : RealSpace (F.dim j)) := ω n j (Fin.append t y)

def cochain : (B.fiber t).Cochain := fun m i => extend fun σ => integrate ((F.place t i).comp σ) (ω.field t m i)

def Regular (V : Set (RealSpace a)) (N : ℕ) : Prop :=
  ∀ m i, m+G.level i = k → Triangulating.Regular (F.frame i) V (B.locus i) (ω m i) N

def derivative := Stokes.primitive n (ω.field t n.pred j)

def pull (g : RealSpace n → (B.fiber t).X j) (x : RealSpace n) :=
  G.sign j * density ((F.place t j) ∘ g) (ω.derivative t n j) x +
    ∑ i, ∑ e, G.weight i j e *
      density ((F.place t i) ∘ (B.map i j e t) ∘ g) (ω.field t n i) x

def Smooth : Prop := ∀ m i, m+G.level i = k → ∀ y, ContDiffAt ℝ 1 (ω.field t m i) (F.place t i y)

structure Cocycle : Prop where
  smooth : ω.Smooth t k
  closed : ∀ m i, m+G.level i = k+1 → ∀ (g : RealSpace m → (B.fiber t).X i) x,
    ContDiffAt ℝ ⊤ ((F.place t i) ∘ g) x →
    (∀ j e, ContDiffAt ℝ ⊤ ((F.place t j) ∘ (B.map j i e t) ∘ g) x) →
    ω.pull t m i g x = 0

def Evaluates (v : (B.fiber t).H k → ℂ) : Prop :=
  ∀ x : (B.fiber t).cycles k, F.Tame t x.val → v ((B.fiber t).project k x) = (ω.cochain t).total k x.val

theorem incoming_atom (σ : Simp ((B.fiber t).X j) n) :
    (ω.cochain t).incoming n j (atom σ) =
    ∑ i, ∑ e, G.weight i j e * integrate ((F.place t i).comp ((B.map i j e t).comp σ)) (ω.field t n i) := by
  rw [System.Cochain.incoming_apply]
  simp only [System.edge_apply,map_sum,map_smul,mapping_atom,cochain,extend_atom,smul_eq_mul]
  rfl

theorem check_atom (σ : Simp ((B.fiber t).X j) n) (hn : n+G.level j = k+1)
    (hσ : σ ∈ tame (F.place t j) n) (hw : ω.Smooth t k) :
    (ω.cochain t).check n j (atom σ) =
    G.sign j * integrate ((F.place t j).comp σ) (ω.derivative t n j) +
      (ω.cochain t).incoming n j (atom σ) := by
  cases n with
  | zero => rw [System.Cochain.check,derivative,Stokes.primitive,Stokes.integral_zero,mul_zero,zero_add]
  | succ n =>
    rw [System.Cochain.check,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
    have he := Stokes.atom_stokes hσ (fun x => hw n j (by omega) (σ x))
    exact congrArg (fun z => G.sign j * z + (ω.cochain t).incoming (n+1) j (atom σ)) he

end Forms

end SharpPeriods.Diagram