module

public import PeriodAlteration.TreeCost

@[expose] public section

/-!
# A uniform finite set of arithmetic templates for local lifts
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Cost of resolving a monic family over an altered base
-/

section CarryCylinder

namespace Circuit

open Clusters Probe Blow

variable {n d D N H k L : ℕ} {P : Source n d D} (S : Projection P)
  {I : Type} {U : Ultrafilter I} {v : I → Cyl n} {x : Space n} {b : ℂ} {C : Palette}

def monicCost (N : ℕ) := N+N+1+(N+1)^N+1

def fiberCost (N H : ℕ) := blowCost N (rootCost N (H+monicCost N) N) + (N+1+H)

theorem cylinder_cost (h : Carry C n U (fun i => (v i).1) x id (pol S.A) k H)
    (hv : Tendsto v U (𝓝 (x,b))) (hm : Map C (monicCost N) P.family)
    (hC : Rich C N) (hn : n ≤ N) (hd : d ≤ N) (hq : common d ≤ N) (hk : k*common d ≤ N) :
    Carry C (n+1) U v (x,b) id (familyValue P) (limit (k*common d) d 0) (fiberCost N H) := by
  obtain ⟨A,o,hA,hp⟩ := h
  change Point C H o A.π at hp
  obtain ⟨z,hz,he,hsep⟩ := tagged_roots S A.regular hA (hp.post hm) hC hn hd hq hk
  let B := ramPass A.tends o (common_pos d)
  let F := Passage.product hv (A.comp B)
  let f (i : Fin d) (x : Space n) := z x i
  let t := rootCost N (H+monicCost N) N
  have hs : Table C o (k*common d) t Finset.univ f :=
    ⟨fun i _ => hz.coord i,fun i _ j _ => hsep i j⟩
  have hh := blow_estimate C o U (Fin d) _ 0 t F.seq b F.tends Finset.univ f (fun _ => 1) hs
    (Marked.unit (.const _ _) one_ne_zero)
  simp only [one_mul,Finset.card_fin] at hh
  have hu : blowCost (k*common d) t ≤ blowCost N t := by
    unfold blowCost
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hk))
  have hr : Point C (N+1+H) o (A.comp B).π := (hp.ram (common_pos d)).mono (by omega)
  have htag : Tag C (N+1+H) (fun p : Cyl n => ((A.comp B).π (p.1-o),p.2)) (offset o (0,b)) := by
    simpa [offset] using hr.product b
  apply carry_change F (h := blowCost N t) _ htag (fun w => by simp [offset]; rfl)
  apply (hh.mono le_rfl hu).congr
  filter_upwards [continuousAt_fst.eventually he] with p hp
  change lin Finset.univ f p = (form (P.family (A.π (ram o (common d) p.1)))).eval p.2
  rw [hp]
  simp [lin,Probe.factors,f,Polynomial.eval_prod]

end Circuit

end CarryCylinder

/-!
## Counting the new constants at each dimension
-/

section NewConstants

namespace Circuit

open Probe

variable {n d D N : ℕ} {C : Palette}

def startPalette (N : ℕ) : Palette := (⟨{0,1,-1},by simp,by simp,by simp⟩ : Palette).enlarge
  ((Finset.range (N+1)).image fun i : ℕ => -(i:ℂ)⁻¹)

theorem start_rich (N : ℕ) : Rich (startPalette N) N :=
  fun _ hi => Palette.added _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem start_size (N : ℕ) : (startPalette N).values.card ≤ 3+(N+1) := by
  refine (Palette.size _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans_eq (Finset.card_range _)))
  have h₁ := Finset.card_insert_le (0:ℂ) {1,-1}
  have h₂ := Finset.card_insert_le (1:ℂ) {-1}
  rw [Finset.card_singleton] at h₂
  change ({0,1,-1} : Finset ℂ).card ≤ 3
  omega

def values (P : Source n d D) (z : Space (n+1)) :=
  (Finset.univ.image z) ∪ Finset.univ.biUnion (fun i => constants (P.c i))

def newCost (N : ℕ) := (N+1)+N*(N+1)^N

theorem values_size (P : Source n d D) (z : Space (n+1)) (hn : n ≤ N) (hd : d ≤ N) (hD : D ≤ N) :
    (values P z).card ≤ newCost N := by
  have hx : (Finset.univ.image z).card ≤ N+1 := by
    exact Finset.card_image_le.trans (by simpa using Nat.succ_le_succ hn)
  have hq : (N+1)^n ≤ (N+1)^N := Nat.pow_le_pow_right (Nat.succ_pos N) hn
  have he : (Finset.univ.biUnion (fun i => constants (P.c i))).card ≤ N*(N+1)^N := by
    calc
      _ ≤ ∑ i, (constants (P.c i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin d, (N+1)^N := Finset.sum_le_sum fun i _ => (constants_bound ((P.deg i).trans hD)).trans hq
      _ ≤ _ := by simpa using Nat.mul_le_mul_right ((N+1)^N) hd
  exact (Finset.card_union_le ..).trans (Nat.add_le_add hx he)

theorem Map.family (P : Source n d D) {z : Space (n+1)} (h : values P z ⊆ C.values)
    (hn : n ≤ N) (hd : D ≤ N) : Map C (monicCost N) P.family := by
  apply Map.pi
  intro i
  have hb : constants (P.c i) ⊆ C.values := fun _ hz =>
    h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩))
  exact ((Map.mv ((P.deg i).trans hd) hb).neg).mono (by
    have hq : (N+1)^n ≤ (N+1)^N := Nat.pow_le_pow_right (Nat.succ_pos N) hn
    unfold monicCost; omega)

theorem Map.direction {P : Source n d D} {z : Space (n+1)} (h : values P z ⊆ C.values) :
    Map C 2 (Sweep.direction z) := by
  have hz : Map C 0 (fun _ : Cyl n => z) := Map.pi fun i => Map.const
    (h (Finset.mem_union_left _ (Finset.mem_image_of_mem z (Finset.mem_univ i))))
  have h₀ : Map C 0 (fun p : Cyl n => Alteration.joinL n (p.1,0)) :=
    (Map.fst.pair Map.zero).post Map.joinL
  exact (h₀.mono (Nat.zero_le _)).add (Map.snd.smul hz)

end Circuit

end NewConstants

/-!
## A uniform finite set of arithmetic templates for local lifts
-/

section CarryDescent

namespace Circuit

open Bounds Clusters

variable {n N D : ℕ}

def capacity (n D : ℕ) :=
  n+depth n D+common (depth n D)+bound n D*common (depth n D)

def paletteCost (N n : ℕ) := 3+(N+1)+n*newCost N

def liftCost (N n : ℕ) := (fun k => fiberCost N k+2)^[n] 0

theorem lift_step (N n : ℕ) : liftCost N (n+1) = fiberCost N (liftCost N n)+2 :=
  Function.iterate_succ_apply' _ _ _

theorem capacity_step (n D : ℕ) : capacity n (grow D) ≤ capacity (n+1) D := by
  have he : depth n (grow D) = depth (n+1) D := rfl
  unfold capacity bound
  rw [he]
  gcongr <;> first | exact width_pos _ | omega

def LiftEstimate (n D N : ℕ) :=
  ∀ P : Boxes.CPoly n, P ≠ 0 → P.totalDegree ≤ D → ∃ C : Palette, Rich C N ∧ C.values.card ≤ paletteCost N n ∧
    ∀ (I : Type) (U : Ultrafilter I) (v : I → Space n) (x : Space n), Tendsto v U (𝓝 x) →
      Carry C n U v x id (pol P) (bound n D) (liftCost N n)

/-- The finite palette is chosen before the ultrafilter, the target point
or any local implicit branch. -/
theorem lift_estimate (n D N : ℕ) (hN : capacity n D ≤ N) : LiftEstimate n D N := by
  induction n generalizing D with
  | zero =>
    intro P hp _
    refine ⟨startPalette N,start_rich N,by simpa [paletteCost] using start_size N,?_⟩
    intro I U v x hv
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    have he : pol P 0 ≠ 0 := fun h => nonzero_poly hp 0 (.of_forall fun t => by
      change pol P t = 0
      rw [Subsingleton.elim t 0,h])
    refine ⟨Passage.identity hv,0,(Marked.unit ((PolyMap.mv P).regular 0) he).mono (Nat.zero_le _),?_⟩
    exact (Point.unshifted (C := startPalette N) 0).congr (.of_forall fun _ => zero_add _)
  | succ n ih =>
    intro P hp hD
    obtain ⟨z,hz,hz'⟩ := Sweep.pick hp
    let F := Sweep.monic P z
    obtain ⟨S⟩ := descend_all F
    have hb := (capacity_step n D).trans hN
    obtain ⟨C,hC,hsize,hc⟩ := ih (grow D) hb S.A S.nonzero (S.degree.trans (descend_le hD))
    let A := C.enlarge (values F z)
    have hm := C.more (values F z)
    have ha : Rich A N := hC.more hm
    have hh := C.added (values F z)
    have hL := hD.trans (input_le (n+1) D)
    have hd : P.totalDegree ≤ N := by unfold capacity at hN; omega
    have hn : n ≤ N := by unfold capacity at hN; omega
    have he : depth n (grow D) = depth (n+1) D := rfl
    have hq : common P.totalDegree ≤ N := (common_mono hL).trans (by unfold capacity at hN; omega)
    have hk : bound n (grow D) * common P.totalDegree ≤ N :=
      (Nat.mul_le_mul_left _ (common_mono hL)).trans (by unfold capacity at hb; rw [he] at hb; omega)
    have hs : A.values.card ≤ paletteCost N (n+1) := by
      refine (C.size _).trans ((Nat.add_le_add hsize (values_size F z hn hd hd)).trans_eq ?_)
      simp [paletteCost,Nat.succ_mul,add_assoc]
    refine ⟨A,ha,hs,?_⟩
    intro I U v x hv
    let B := Sweep.passage z hz' hv
    have hbase := hc I U (fun t => (B.seq t).1) (Sweep.back z x).1 (continuousAt_fst.tendsto.comp B.tends)
    have h' := cylinder_cost S (hbase.more hm) B.tends (Map.family F hh hn hd) ha hn hd hq hk
    have hle : Blow.limit (bound n (grow D)*common P.totalDegree) P.totalDegree 0 ≤ bound (n+1) D :=
      step hL (pow_pos (width_pos _) _)
    rw [lift_step]
    apply carry_change B (p := id) _ ((Map.direction hh).tag _) (fun _ => rfl)
    apply ((h'.mono hle le_rfl).unit (Regular.const _ _) hz).congr
    exact .of_forall fun p => (Sweep.monic_eq P z hz p).symm

end Circuit

end CarryDescent

end
end SharpPeriods.Alteration
