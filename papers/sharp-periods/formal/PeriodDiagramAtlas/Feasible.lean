module

public import PeriodDiagram.Partition

@[expose] public section

/-!
# Testing continuity and functionality of a graph

The graph test also handles empty loci. The
continuity condition itself excludes multiple
values at one source point.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Charted

variable {m n : ℕ} (P : Set (RealSpace m)) (Q : Set (RealSpace n)) (R : Set (RealSpace (m+n)))

def near {a : ℕ} (x y : RealSpace a) (r : ℝ) := ∀ i, x i-y i < r ∧ y i-x i < r

theorem near_iff {x y : RealSpace m} {r : ℝ} (hr : 0 < r) : near x y r ↔ dist x y < r := by
  rw [dist_pi_lt_iff hr]
  refine forall_congr' fun i => ?_
  rw [Real.dist_eq,abs_lt]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

def Touches : Prop := ∀ z ∈ R, ∀ ε : RealSpace 1, 0 < ε 0 → ∃ δ : RealSpace 1, 0 < δ 0 ∧
  ∀ w ∈ R, near (initial w) (initial z) (δ 0) → near (suffix w) (suffix z) (ε 0)

structure Feasible : Prop where
  total : ∀ x ∈ P, ∃ y, Fin.append x y ∈ R
  domain : ∀ z ∈ R, initial z ∈ P ∧ suffix z ∈ Q
  touch : Touches R

def Displays (f : C(↥P,↥Q)) := ∀ z, z ∈ R ↔ ∃ x : P, Fin.append x.val (f x).val = z

namespace Feasible

variable {P Q R} (h : Feasible P Q R)

include h in
theorem single {x : RealSpace m} {y z : RealSpace n} (hy : Fin.append x y ∈ R) (hz : Fin.append x z ∈ R) :
    y = z := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := h.touch _ hz (fun _ => ε) hε
  have hu := hd _ hy
  rw [initial_append,initial_append,suffix_append,suffix_append,near_iff hδ,dist_self,near_iff hε] at hu
  exact (hu hδ).le

def run (x : P) : Q :=
  let y := (h.total x.val x.2).choose
  ⟨y,by simpa only [suffix_append] using (h.domain _ (h.total x.val x.2).choose_spec).2⟩

theorem links (x : P) : Fin.append x.val (h.run x).val ∈ R := (h.total x.val x.2).choose_spec

theorem continuous : Continuous h.run := by
  refine Metric.continuous_iff.mpr fun y ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := h.touch _ (h.links y) (fun _ => ε) hε
  refine ⟨δ 0,hδ,fun x hx => ?_⟩
  have hu := hd _ (h.links x)
  rw [initial_append,initial_append,suffix_append,suffix_append,near_iff hδ,near_iff hε] at hu
  exact hu hx

def map : C(↥P,↥Q) := ⟨h.run,h.continuous⟩

theorem displays : Displays P Q R h.map := by
  intro z
  constructor
  · intro hz
    let x : P := ⟨initial z,(h.domain z hz).1⟩
    have he : Fin.append (initial z) (suffix z) ∈ R := by rwa [append_split]
    exact ⟨x,join_iff.mpr ⟨rfl,h.single (h.links x) he⟩⟩
  · rintro ⟨x,rfl⟩
    exact h.links x

end Feasible

variable {P Q R} {f : C(↥P,↥Q)}

theorem Displays.feasible (h : Displays P Q R f) : Feasible P Q R := by
  refine ⟨fun x hx => ⟨_,(h _).mpr ⟨⟨x,hx⟩,rfl⟩⟩,fun z hz => ?_,fun z hz ε he => ?_⟩
  · obtain ⟨x,rfl⟩ := (h z).mp hz
    rw [initial_append,suffix_append]
    exact ⟨x.2,(f x).2⟩
  · obtain ⟨x,rfl⟩ := (h z).mp hz
    obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp f.continuous x _ he
    refine ⟨fun _ => δ,hδ,fun w hw => ?_⟩
    obtain ⟨y,rfl⟩ := (h w).mp hw
    rw [initial_append,initial_append,suffix_append,suffix_append,near_iff hδ,near_iff he]
    exact hd y

theorem Displays.unique (h : Displays P Q R f) {g : C(↥P,↥Q)} (hg : Displays P Q R g) : f = g :=
  ContinuousMap.ext fun x => Subtype.ext (h.feasible.single ((h _).mpr ⟨x,rfl⟩) ((hg _).mpr ⟨x,rfl⟩))

end SharpPeriods.Diagram.Charted

end

/-!
## Sign budget for continuity of an arrow

Use the supremum norm on real coordinate tuples.
Quantify both radii and the two graph points.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Charted

variable {a n m r N j : ℕ}

theorem near_low {f g : RealSpace r → RealSpace m} {t : RealSpace r → RealSpace 1}
    (hf : Copy f) (hg : Copy g) (ht : Copy t) (hm : Fits N j m) :
    Low N (j+2) (fun x => near (f x) (g x) (t x 0)) := by
  have hi : Fits N (j+1) (Fintype.card (Fin m)) := by
    rw [Fintype.card_fin]
    exact hm.widen (by omega)
  apply Low.all hi
  intro i
  have hp := Rep.coordinate hf i
  have hq := Rep.coordinate hg i
  have hv := Rep.coordinate ht 0
  have hh := (Fits.one N).widen (Nat.zero_le j)
  exact (Low.lt (hp.sub hq) hv hh).both (Low.lt (hq.sub hp) hv hh)

def arguments (a m n : ℕ) := a+(m+n)+1+1+(m+n)

theorem argument_size (ha : Fits N j a) (hm : Fits N j m) (hn : Fits N j n) :
    Fits N (j+5) (arguments a m n) :=
  (((((ha.add (hm.add hn)).add (Fits.one N)).add (Fits.one N)).add (hm.add hn))).widen (by omega)

theorem touches_low {R : Set (RealSpace (a+(m+n)))} (hR : Low N j (· ∈ R))
    (hn : Fits N j (arguments a m n)) : Low N (j+19) (fun x => Touches (locus R x)) := by
  have hd {k : ℕ} (hk : k ≤ arguments a m n) {l : ℕ} (hl : j ≤ l) : Fits N l k := hk.trans (hn.widen hl)
  have hw := Copy.right (a+(m+n)+1+1) (m+n)
  have h₁ := Copy.left (a+(m+n)+1+1) (m+n)
  have h₂ := (Copy.left (a+(m+n)+1) 1).comp h₁
  have h₃ := (Copy.left (a+(m+n)) 1).comp h₂
  have hδ := (Copy.right (a+(m+n)+1) 1).comp h₁
  have hε := (Copy.right (a+(m+n)) 1).comp h₂
  have hz := (Copy.right a (m+n)).comp h₃
  have ht := (Copy.left a (m+n)).comp h₃
  have hx := near_low ((Copy.left m n).comp hw) ((Copy.left m n).comp hz) hδ
    (hd (by unfold arguments; omega : m ≤ arguments a m n) le_rfl)
  have hy := near_low ((Copy.right m n).comp hw) ((Copy.right m n).comp hz) hε
    (hd (by unfold arguments; omega : n ≤ arguments a m n) le_rfl)
  have hP := ((hR.copy (ht.append hw)).widen (by omega : j ≤ j+3)).implies (hx.implies hy)
  have hW := hP.every (hn.widen (by omega))
  have pos (r l : ℕ) : Low N l (fun z : RealSpace (r+1) => 0 < suffix z 0) :=
    Low.lt (Rep.const 0 1) (Rep.coordinate (Copy.right r 1) 0) ((Fits.one N).widen (Nat.zero_le _))
  have hl := ((pos _ (j+7)).both hW).ex (hd (by unfold arguments; omega) (by omega))
  have hu := ((pos _ (j+11)).implies hl).every (hd (by unfold arguments; omega) (by omega))
  have he := ((hR.widen (by omega : j ≤ j+15)).implies hu).every (hd (by unfold arguments; omega) (by omega))
  refine he.iff fun x => ?_
  simp only [front_app,back_app]
  rfl

end SharpPeriods.Diagram.Charted

end

/-!
## Effective tests for a continuous map between the stated loci

Source coverage and containment in the desired
product are checked separately.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Charted

variable {a m n N j : ℕ}
    {P : Set (RealSpace (a+m))} {Q : Set (RealSpace (a+n))} {R : Set (RealSpace (a+(m+n)))}

theorem total_low (hP : Low N j (· ∈ P)) (hR : Low N j (· ∈ R))
    (hd : Fits N j (a+(m+n))) :
    Low N (j+7) (fun t => ∀ x ∈ locus P t, ∃ y, Fin.append x y ∈ locus R t) := by
  have h₁ := Copy.left (a+m) n
  have ht := (Copy.left a m).comp h₁
  have hx := (Copy.right a m).comp h₁
  have hy := Copy.right (a+m) n
  have hh := (hR.copy (ht.append (hx.append hy))).ex (show Fits N j (a+m+n) by rwa [add_assoc])
  have hm : Fits N (j+4) (a+m) := (show a+m ≤ a+(m+n) by omega).trans (hd.widen (by omega))
  refine (((hP.widen (by omega)).implies hh).every hm).iff fun x => ?_
  simp only [front_app,back_app]
  rfl

theorem domain_low (hP : Low N j (· ∈ P)) (hQ : Low N j (· ∈ Q)) (hR : Low N j (· ∈ R))
    (hd : Fits N j (a+(m+n))) :
    Low N (j+5) (fun t => ∀ z ∈ locus R t, initial z ∈ locus P t ∧ suffix z ∈ locus Q t) := by
  have ht := Copy.left a (m+n)
  have hz := Copy.right a (m+n)
  have hu := hP.copy (ht.append ((Copy.left m n).comp hz))
  have hv := hQ.copy (ht.append ((Copy.right m n).comp hz))
  have he := ((hR.widen (Nat.le_succ j)).implies (hu.both hv)).every (hd.widen (by omega))
  refine he.iff fun x => ?_
  simp only [front_app,back_app]
  rfl

theorem feasible_low (hP : Low N j (· ∈ P)) (hQ : Low N j (· ∈ Q)) (hR : Low N j (· ∈ R))
    (hd : Fits N j (arguments a m n)) :
    Low N (j+20) (fun t => Feasible (locus P t) (locus Q t) (locus R t)) := by
  have he : Fits N j (a+(m+n)) := (show a+(m+n) ≤ arguments a m n by unfold arguments; omega).trans hd
  have ht := total_low hP hR he
  have hh := domain_low hP hQ hR he
  have hc := touches_low hR hd
  refine (((ht.both (hh.widen (by omega))).widen (by omega)).both hc).iff fun _ => ?_
  exact ⟨fun ⟨⟨p,q⟩,r⟩ => ⟨p,q,r⟩,fun h => ⟨⟨h.total,h.domain⟩,h.touch⟩⟩

end SharpPeriods.Diagram.Charted