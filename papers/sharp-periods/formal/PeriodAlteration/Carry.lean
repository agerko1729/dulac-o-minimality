module

public import PeriodAlteration.RootCost

@[expose] public section

/-!
# Joining a vertical parameter at an arbitrary center
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Recording a bounded presentation throughout the lifts
-/

section Carrier

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

variable {I : Type} {n a h t : ℕ} {U : Ultrafilter I} {v : I → E} {x : E} {y : F}
  {g g' : E → F} {f u : E → ℂ}

def Carry (C : Palette) (n : ℕ) (U : Ultrafilter I) (v : I → E) (x : E)
    (g : E → F) (f : E → ℂ) (k h : ℕ) :=
  ∃ (A : Passage U v x (0 : Space n)) (o : Space n),
    Marked o k (fun t => f (A.π t)) ∧ Point C h o (fun t => g (A.π t))

theorem Carry.mono (b : Carry C n U v x g f k h) (hk : k ≤ l) (ht : h ≤ t) : Carry C n U v x g f l t := by
  obtain ⟨A,o,hf,hg⟩ := b
  exact ⟨A,o,hf.mono hk,hg.mono ht⟩

theorem Carry.more {D : Palette} (b : Carry C n U v x g f k h) (hh : C.values ⊆ D.values) :
    Carry D n U v x g f k h := by
  obtain ⟨A,o,hf,hg⟩ := b
  exact ⟨A,o,hf,hg.more hh⟩

theorem Carry.congr (b : Carry C n U v x g f k h) (he : f =ᶠ[𝓝 x] u) : Carry C n U v x g u k h := by
  obtain ⟨A,o,hf,hg⟩ := b
  exact ⟨A,o,hf.congr (A.continuous.eventually he),hg⟩

theorem Carry.map_congr (b : Carry C n U v x g f k h) (he : g =ᶠ[𝓝 x] g') : Carry C n U v x g' f k h := by
  obtain ⟨A,o,hf,hg⟩ := b
  exact ⟨A,o,hf,hg.congr (A.continuous.eventually he)⟩

theorem Carry.unit (b : Carry C n U v x g f k h) (hu : Regular u x) (hn : u x ≠ 0) :
    Carry C n U v x g (fun t => f t*u t) k h := by
  obtain ⟨A,o,hf,hg⟩ := b
  exact ⟨A,o,hf.mul (Marked.unit (A.pull hu) (by simpa [A.center] using hn)),hg⟩

theorem Carry.post (b : Carry C n U v x g f k h) {z : F → G} (hb : Tag C t z (g x)) :
    Carry C n U v x (fun y => z (g y)) f k (h+t) := by
  obtain ⟨A,o,hf,hg⟩ := b
  exact ⟨A,o,hf,hg.tag_post (by rwa [A.center])⟩

omit [Layout F] in
theorem transport (A : Passage U v x y) {z : E → G}
    (h' : Carry C n U A.seq y (fun t => z (A.π t)) (fun t => f (A.π t)) k h) :
    Carry C n U v x z f k h := by
  obtain ⟨B,o,hf,hg⟩ := h'
  exact ⟨A.comp B,o,hf,hg⟩

theorem carry_change (A : Passage U v x y) {g : E → G} {p : F → F} {q : F → G}
    (h' : Carry C n U A.seq y p (fun t => f (A.π t)) k h)
    (ht : Tag C t q (p y)) (he : ∀ w, q (p w) = g (A.π w)) :
    Carry C n U v x g f k (h+t) :=
  transport A ((h'.post ht).map_congr (.of_forall he))

end Circuit

end Carrier

/-!
## Arithmetic in the elementary blowup maps
-/

section CarryMaps

namespace Circuit

variable {C : Palette} {n k : ℕ} {o : Space n}

def offset (o : Space n) (p : Cyl n) : Cyl n := (o+p.1,p.2)

theorem Map.splitL : Map C 0 (Alteration.splitL n) :=
  (Map.pi fun i => Map.var (E := Space (n+1)) i.castSucc).pair (Map.var (E := Space (n+1)) (Fin.last n))

theorem Map.joinL : Map C 0 (Alteration.joinL n) := by
  refine Map.pi fun i => ?_
  cases i using Fin.lastCases with
  | cast i =>
    simp only [join_cast]
    exact (Map.var (E := Space n) i).pre .fst
  | last =>
    simp only [join_last]
    exact .snd

theorem Map.scaling (i : Fin n) : Map C 1 (Alteration.scaling (axis i)) :=
  (Map.fst.mono (by decide)).pair (((Map.var (E := Space n) i).pre .fst).mul .snd)

theorem Map.mix (i : Fin n) : Map C 1 (Alteration.mix i) := by
  have ht (j : Fin n) : Map C 0 (fun p : Cyl n => p.1 j) := (Map.var (E := Space n) j).pre .fst
  refine (Map.pi fun j => ?_).pair (Map.snd.mono (by decide))
  by_cases hj : j = i
  · subst j; simpa [Alteration.mix] using (ht i).mul Map.snd
  simpa [Alteration.mix,hj] using (ht j).mono (Nat.zero_le 1)

theorem scaling_eq (i : Fin n) (hi : o i = 0) (p : Cyl n) :
    scaling (axis i) (offset o p) = offset o (scaling (axis i) p) := by simp [offset,scaling,axis,hi]

theorem mix_eq (i : Fin n) (hi : o i = 0) (p : Cyl n) :
    mix i (offset o p) = offset o (mix i p) := by
  apply Prod.ext
  · ext j
    by_cases hj : j = i <;> simp [mix,offset,hj,hi]
  rfl

theorem shift_eq (f : Space n → ℂ) (p : Cyl n) :
    shift (fun t => f (t-o)) (offset o p) = offset o (shift f p) := by simp [shift,offset]

theorem Point.shift {f : Space n → ℂ} (h : Point C k o f) (b : ℂ) :
    Tag C (k+1) (Alteration.shift (fun t => f (t-o))) (o,b) := by
  have ht : Tag C k (fun z : Cyl n => f (z.1-o)) (o,b) := by
    simpa using Tag.pre (f := Prod.fst) (x := (o,b)) h Map.fst
  exact ht.graph.post (((Map.fst.comp .fst).mono (by decide)).pair ((Map.snd.comp .fst).add .snd))

theorem Point.product {m : ℕ} {f : Space n → Space m} (h : Point C k o f) (b : ℂ) :
    Tag C k (fun p : Cyl n => (f (p.1-o),p.2)) (o,b) := by
  have ht : Tag C k (fun z : Cyl n => f (z.1-o)) (o,b) := by
    simpa using Tag.pre (f := Prod.fst) (x := (o,b)) h Map.fst
  exact ht.graph.post (Map.snd.pair (Map.snd.comp .fst))

theorem Fits.snoc {e : Exp n} (h : Fits o e) (b : ℂ) (a : ℕ) (ha : b ≠ 0 → a = 0) :
    Fits (joinL n (o,b)) (Fin.snoc e a) := by
  intro i
  cases i using Fin.lastCases with
  | cast i => simpa using h i
  | last => simpa using ha

theorem Marked.axis {i : Fin n} (h : o i = 0) : Marked o 1 (Alteration.axis i) := by
  refine ⟨Bounded.axis i,fun j hj => ?_⟩
  have he : i ≠ j := by rintro rfl; contradiction
  simp only [Alteration.axis,wipe,Function.update_of_ne he]
  exact axis_nonzero i

theorem Marked.pow {g : Space n → ℂ} (h : Marked o k g) (d : ℕ) : Marked o (k*d) (fun t => g t^d) := by
  induction d with
  | zero => simpa using Marked.unit (b := o) (Regular.const (1 : ℂ) (0 : Space n)) one_ne_zero
  | succ d ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

end Circuit

end CarryMaps

/-!
## Joining a vertical parameter at an arbitrary center
-/

section CarryStack

namespace Circuit

variable {C : Palette} {n k : ℕ} {I : Type} {U : Ultrafilter I} {v : I → Cyl n} {b : ℂ} {o : Space n}

theorem stack (h : Tendsto v U (𝓝 (0,b))) {g : Space n → ℂ} (hg : Marked o k g) (d : ℕ) :
    Carry C (n+1) U v (0,b) (offset o) (fun z => g z.1 * z.2^d) (k+d) 0 := by
  let A := Passage.stack h
  let c := joinL n (o,b)
  have hc : Point C 0 c (fun t => offset o (A.π t)) := by
    refine (Point.of_map Map.splitL c).congr (.of_forall fun t => ?_)
    change splitL n (c+t) = offset o (stackAt n b t)
    simp [c,offset,stackAt,Prod.ext_iff,add_comm]
  have h₁ : Marked c k (fun z => g (A.π z).1) := by
    obtain ⟨e,u,hu,he,hh⟩ := hg.1.1
    have hreg : Regular (fun z => u (A.π z).1) 0 :=
      A.pull (hu.pre (f := Prod.fst) .fst)
    have he' : degree (Fin.snoc e 0) ≤ k := by simpa [degree_snoc] using hg.1.degree hu he hh
    have hf : Fits c (Fin.snoc e 0) := (hg.2.fits hh).snoc b 0 (fun _ => rfl)
    refine marked hf he' hreg (by simpa [A.center] using he) ?_
    filter_upwards [(continuous_fst.continuousAt.tendsto.comp A.continuous).eventually hh] with t ht
    change g (A.π t).1 = mon e (A.π t).1 * u (A.π t).1 at ht
    rw [ht,mon_snoc,pow_zero,mul_one]
    change mon e ((splitL n t).1+0) * _ = _
    rw [add_zero]
  have h₂ : Marked c d (fun z => (A.π z).2^d) := by
    by_cases hb : b = 0
    · have he' : degree (Fin.snoc (0 : Exp n) d) ≤ d := by rw [degree_snoc]; simp [degree]
      have hf : Fits c (Fin.snoc 0 d) := (Fits.zero o).snoc b d (fun hn => (hn hb).elim)
      apply ((Marked.mon hf).mono he').congr
      refine .of_forall fun t => ?_
      change mon _ t = ((splitL n t).2+b)^d
      rw [mon_snoc,mon_zero,one_mul,hb,add_zero]
    · exact (Marked.unit ((A.regular.post PolyMap.snd).pow d)
        (by simpa [A.center] using pow_ne_zero d hb)).mono (Nat.zero_le _)
  exact ⟨A,c,h₁.mul h₂,hc⟩

end Circuit

end CarryStack

end
end SharpPeriods.Alteration
