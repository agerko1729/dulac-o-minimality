module

public import PeriodDiagram.Normalize

@[expose] public section

/-!
# Nodewise supports on total chains

The support condition may describe a subspace such as
one fiber, or a class of simplex maps. Stability under
arrows lets a nodewise chain correction move a total
chain into the prescribed support.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G)

structure Supported where
  node : ∀ n i, Submodule ℂ (Chain (D.X i) n)
  arrows : ∀ n i j e, MapsTo (mapping (D.map i j e) n) (node n j) (node n i)

namespace Supported

variable {D} (S : D.Supported)

def rules : D.Rules := fun n i x => x ∈ S.node n i

def all : Submodule ℂ D.Total where
  carrier := {x | ∀ n i, S.rules n i (x n i)}
  zero_mem' n i := (S.node n i).zero_mem
  add_mem' hx hy n i := (S.node n i).add_mem (hx n i) (hy n i)
  smul_mem' a _ hx n i := (S.node n i).smul_mem a (hx n i)

def Ready : (n : ℕ) → (i : G.Node) → Chain (D.X i) n → Prop
  | 0, _, _ => True
  | n+1, i, x => boundary _ n x ∈ S.node n i

theorem arrows_mem {n : ℕ} {x : D.Layer n} (h : ∀ i, x i ∈ S.node n i) (i) :
    D.horiz n x i ∈ S.node n i := by
  rw [horiz_apply]
  apply Submodule.sum_mem
  intro j _
  rw [edge_apply]
  exact (S.node n i).sum_mem fun e _ => (S.node n i).smul_mem _ (S.arrows n i j e (h j))

theorem ready {z : D.Total} {n : ℕ} (h : D.diff z ∈ S.all) (hz : D.Partial S.rules n z) (i) :
    S.Ready n i (z n i) := by
  cases n with
  | zero => trivial
  | succ n =>
    have ht := S.arrows_mem (hz n (Nat.lt_succ_self n)) i
    have hd := (S.node n i).sub_mem (h n i) ht
    rw [diff_apply,Pi.add_apply,add_sub_cancel_right,vert_apply] at hd
    have he := (S.node n i).smul_mem (G.sign i) hd
    rwa [smul_smul,G.sign_sq,one_smul] at he

structure Shift where
  op : ∀ n i, Chain (D.X i) n → Chain (D.X i) (n+1)
  zero : ∀ n i, op n i 0 = 0
  shifts : ∀ n i x, S.Ready n i x → x - boundary _ n (op n i x) ∈ S.node n i

def Liftable : Prop := ∀ n i x, S.Ready n i x →
  ∃ y : Chain (D.X i) (n+1), x - boundary _ n y ∈ S.node n i

theorem shift_of_liftable (h : S.Liftable) : Nonempty S.Shift := by
  have he (n i) (x : Chain (D.X i) n) : ∃ y : Chain (D.X i) (n+1),
      (x = 0 → y = 0) ∧ (S.Ready n i x → x - boundary _ n y ∈ S.node n i) := by
    by_cases hx : x = 0
    · exact ⟨0,fun _ => rfl,fun _ => by simp [hx]⟩
    by_cases hr : S.Ready n i x
    · obtain ⟨y,hy⟩ := h n i x hr
      exact ⟨y,fun he => (hx he).elim,fun _ => hy⟩
    · exact ⟨0,fun _ => rfl,fun h => (hr h).elim⟩
  choose f hf he using he
  exact ⟨⟨f,fun n i => hf n i 0 rfl,he⟩⟩

namespace Shift

variable {S} (P : S.Shift)

def fill (n : ℕ) (z : D.Total) : D.Layer (n+1) := fun i => P.op n i (z n i)

def move (z : D.Total) : ℕ → D.Total
  | 0 => z
  | n+1 => D.repair n (P.fill n (move z n)) (move z n)

theorem admissible {k : ℕ} {z : D.Total} (hz : z ∈ D.grade k) (n : ℕ) :
    D.Admissible k n (P.fill n z) := by
  intro i hi
  rw [fill,hz n i hi,P.zero]

theorem grade {k : ℕ} {z : D.Total} (hz : z ∈ D.grade k) (n : ℕ) : P.move z n ∈ D.grade k := by
  induction n with
  | zero => exact hz
  | succ n ih => exact D.repair_grade _ _ _ (P.admissible ih _) ih

theorem same {k : ℕ} {z : D.Total} (hz : z ∈ D.grade k) (n : ℕ) : D.same k z (P.move z n) := by
  induction n with
  | zero => exact D.same_refl _ _
  | succ n ih => exact ih.trans (D.repair_same _ _ _ (P.admissible (P.grade hz n) _))

theorem differential (h : D.Cancel) (z : D.Total) (n : ℕ) : D.diff (P.move z n) = D.diff z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [move,repair_diff D h,ih]

theorem advance (h : D.Cancel) {z : D.Total} (hd : D.diff z ∈ S.all) (n : ℕ) :
    D.Partial S.rules n (P.move z n) := by
  induction n with
  | zero => exact fun _ he => (Nat.not_lt_zero _ he).elim
  | succ n ih =>
    have he : D.diff (P.move z n) ∈ S.all := by rwa [P.differential h]
    exact D.partial_repair ih _ (fun i => P.shifts _ _ _ (S.ready he ih i))

theorem result (h : D.Cancel) {k : ℕ} {z : D.Total} (hz : z ∈ D.grade k) (hd : D.diff z ∈ S.all) :
    P.move z (k+1) ∈ S.all := by
  intro n i
  by_cases hn : n ≤ k
  · exact P.advance h hd (k+1) n (by omega) i
  · rw [P.grade hz (k+1) n i (by omega)]
    exact (S.node _ _).zero_mem

end Shift

end Supported

end SharpPeriods.Diagram.System

end

/-!
## Comparing diagrams by their node complexes

An injective map admitting the nodewise corrections
induces a bijection on homogeneous classes. The
injectivity argument corrects a filler in total
degree one greater than the cycle.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System

variable {G : Shape} {D E : System G} {k : ℕ}

namespace Morphism

variable (f : D.Morphism E)

def image : E.Supported where
  node n i := (mapping (f.map i) n).range
  arrows n i j e := by
    rintro _ ⟨x,rfl⟩
    exact ⟨mapping (D.map i j e) n x,by rw [← mapping_comp,← mapping_comp,f.comm]⟩

theorem all_image : f.image.all = f.lift.range := by
  ext x
  constructor
  · intro hx
    choose z hz using (show ∀ n i, ∃ u, mapping (f.map i) n u = x n i from hx)
    exact ⟨z,funext fun n => funext (hz n)⟩
  · rintro ⟨y,rfl⟩ n i
    exact ⟨y n i,rfl⟩

def Onto (k : ℕ) : Prop := ∀ z ∈ E.cycles k, ∃ x ∈ D.cycles k, E.same k z (f.lift x)

def Faithful (k : ℕ) : Prop := ∀ x y, E.same k (f.lift x) (f.lift y) → D.same k x y

theorem onto (h : E.Cancel) (hi : f.Injective) (P : f.image.Shift) (k : ℕ) : f.Onto k := by
  intro z hz
  have he := P.result h hz.1 (show E.diff z ∈ f.image.all by rw [show E.diff z = 0 from hz.2]; exact f.image.all.zero_mem)
  rw [f.all_image] at he
  obtain ⟨x,hx⟩ := he
  have ht := P.same hz.1 (k+1)
  rw [← hx] at ht
  exact ⟨x,f.cycle_of hi (ht.symm.cycle h hz),ht⟩

theorem faithful (h : E.Cancel) (hi : f.Injective) (P : f.image.Shift) (k : ℕ) : f.Faithful k := by
  intro x y he
  obtain ⟨w,hw,hz⟩ := he
  rw [← map_sub] at hz
  have hd : E.diff w ∈ f.image.all := by rw [f.all_image,hz]; exact ⟨_,rfl⟩
  have ht := P.result h hw hd
  rw [f.all_image] at ht
  obtain ⟨v,hv⟩ := ht
  refine ⟨v,f.grade_of hi (hv.symm ▸ P.grade hw _),?_⟩
  apply f.injective hi
  rw [f.differential,hv,P.differential h,hz]

end Morphism

namespace Supported

variable (S : D.Supported)

theorem representative (h : D.Cancel) (P : S.Shift) {z : D.Total} (hz : z ∈ D.cycles k) :
    ∃ x ∈ D.cycles k, x ∈ S.all ∧ D.same k z x := by
  have hd : D.diff z ∈ S.all := by rw [show D.diff z = 0 from hz.2]; exact S.all.zero_mem
  have ht := P.same hz.1 (k+1)
  exact ⟨_,ht.symm.cycle h hz,P.result h hz.1 hd,ht⟩

theorem filling (h : D.Cancel) (P : S.Shift) {z : D.Total} (hz : z ∈ D.boundaries k) (hs : z ∈ S.all) :
    ∃ w ∈ D.grade (k+1), w ∈ S.all ∧ D.diff w = z := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨_,P.grade hx (k+1+1),P.result h hx hs,P.differential h _ _⟩

end Supported

end SharpPeriods.Diagram.System