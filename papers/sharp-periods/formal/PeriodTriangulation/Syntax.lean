module

public import PeriodCycles.Maps
public import PeriodCycles.Size

@[expose] public section

/-!
# Counting finite tests and block eliminations

Keep the rate of each geometric operation separate
from the degree of the cut in the period variables.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits

variable {n m N j p q d : ℕ} {ι : Type*}

theorem one_le_height (N j : ℕ) : 1 ≤ height N j := (Fits.one N).widen (Nat.zero_le j)

theorem fits_height (N j : ℕ) : Fits N j (height N j) := le_rfl

theorem fits_add {a b : ℕ} (ha : Fits N j a) (hb : Fits N j b) : Fits N (j+1) (a+b) := by
  simpa only [max_self] using ha.add hb

theorem fits_mul {a b : ℕ} (ha : Fits N j a) (hb : Fits N j b) : Fits N (j+1) (a*b) := by
  simpa only [max_self] using ha.mul hb

def Low (N j : ℕ) (P : RealSpace n → Prop) := Signs {x | P x} (height N j)

namespace Low

variable {P Q : RealSpace n → Prop} {f g : RealSpace n → ℝ}

theorem of_signs {S : Set (RealSpace n)} (h : Signs S d) (hd : Fits N j d) :
    Low N j (· ∈ S) := h.mono hd

theorem widen (h : Low N p P) (hp : p ≤ q) : Low N q P :=
  Signs.mono h ((fits_height _ _).widen hp)

theorem iff (h : Low N j P) (he : ∀ x, P x ↔ Q x) : Low N j Q := by
  have he' : P = Q := funext fun x => propext (he x)
  rwa [← he']

theorem always (B : Prop) : Low (n := n) N j (fun _ => B) :=
  ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩

theorem neg (h : Low N j P) : Low N j (fun x => ¬ P x) := Tests.compl h

theorem both (h : Low N j P) (h' : Low N j Q) : Low N (j+1) (fun x => P x ∧ Q x) :=
  (Signs.inter h h').mono (fits_add (fits_height _ _) (fits_height _ _))

theorem implies (h : Low N j P) (h' : Low N j Q) : Low N (j+1) (fun x => P x → Q x) :=
  (Tests.implies h h').mono (fits_add (fits_height _ _) (fits_height _ _))

theorem either (h : Low N j P) (h' : Low N j Q) : Low N (j+1) (fun x => P x ∨ Q x) :=
  (Tests.union h h').mono (fits_add (fits_height _ _) (fits_height _ _))

theorem all [Fintype ι] {P : ι → RealSpace n → Prop}
    (hc : Fits N j (Fintype.card ι)) (h : ∀ i, Low N j (P i)) : Low N (j+1) (fun x => ∀ i, P i x) :=
  (Tests.all h).mono (fits_mul hc (fits_height _ _))

theorem any [Fintype ι] {P : ι → RealSpace n → Prop}
    (hc : Fits N j (Fintype.card ι)) (h : ∀ i, Low N j (P i)) : Low N (j+1) (fun x => ∃ i, P i x) :=
  (all hc (fun i => (h i).neg)).neg.iff (fun _ => by simp)

theorem le (hf : Rep f d) (hg : Rep g d) (hd : Fits N j d) : Low N j (fun z => f z ≤ g z) :=
  Tests.le (hf.mono hd) (hg.mono hd) (one_le_height _ _)

theorem lt (hf : Rep f d) (hg : Rep g d) (hd : Fits N j d) : Low N j (fun z => f z < g z) :=
  Tests.lt (hf.mono hd) (hg.mono hd) (one_le_height _ _)

theorem eq (hf : Rep f d) (hg : Rep g d) (hd : Fits N j d) : Low N (j+1) (fun z => f z = g z) :=
  ((le hf hg hd).both (le hg hf hd)).iff (fun _ => le_antisymm_iff.symm)

theorem eqs [Fintype ι] {f g : ι → RealSpace n → ℝ}
    (hf : ∀ i, Rep (f i) d) (hg : ∀ i, Rep (g i) d) (hd : Fits N j d) :
    Low N (j+1) (fun z => ∀ i, f i z = g i z) :=
  (Tests.equations (fun i => (hf i).mono hd) (fun i => (hg i).mono hd) (one_le_height _ _)).mono
    (fits_mul ((Fits.two N).widen (Nat.zero_le _)) (fits_height _ _))

theorem copy (h : Low N j P) {f : RealSpace m → RealSpace n} (hf : Copy f) :
    Low N j (fun z => P (f z)) := Tests.pull h hf

theorem linear (h : Low N j P) {f : RealSpace m → RealSpace n} (hf : PolyMap f 1) :
    Low N j (fun z => P (f z)) := by
  have hh := Signs.pull h hf le_rfl
  rw [mul_one] at hh
  exact hh

theorem ex {P : RealSpace (n+m) → Prop} (h : Low N j P) (hm : Fits N j (n+m)) :
    Low N (j+3) (fun z => ∃ y, P (Fin.append z y)) :=
  (Tests.exBlock h).mono (by simpa only [max_self,Size.Fits] using hm.project (fits_height N j))

theorem every {P : RealSpace (n+m) → Prop} (h : Low N j P) (hm : Fits N j (n+m)) :
    Low N (j+3) (fun z => ∀ y, P (Fin.append z y)) :=
  (Tests.allBlock h).mono (by simpa only [max_self,Size.Fits] using hm.project (fits_height N j))

theorem last {P : RealSpace (n+1) → Prop} (h : Low N j P) (hm : Fits N j (n+1)) :
    Low N (j+3) (fun z => ∀ y, P (Fin.snoc z y)) :=
  (Tests.allLast h).mono (by simpa only [max_self,Size.Fits] using hm.project (fits_height N j))

end Low

theorem lin_comp {f : RealSpace n → ℝ} {g : RealSpace m → RealSpace n}
    (h : Rep f d) (hg : PolyMap g 1) : Rep (fun x => f (g x)) d := by
  simpa only [Function.comp_def,mul_one] using Cycles.Polynomial.substitute hg h

theorem snoc_linear {f : RealSpace n → RealSpace m} {g : RealSpace n → ℝ}
    (hf : PolyMap f 1) (hg : Rep g 1) : PolyMap (fun x => Fin.snoc (f x) (g x)) 1 := by
  apply Tests.of_rep
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hg
  | cast i =>
    obtain ⟨p,hp,he⟩ := hf
    exact ⟨p i,hp i,fun x => by simpa only [Fin.snoc_castSucc] using he x i⟩


end SharpPeriods.Triangulating
