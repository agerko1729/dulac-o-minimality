module

public import PeriodConverse.Logic
public import PeriodConverse.Signs

@[expose] public section

/-!
# Absolute convergence and arbitrary semialgebraic integrals
-/

namespace SharpPeriods.Converse

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## From a simplex to a bounded region by dilation and translation
-/

section Affine

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial Volumes
open scoped Pointwise

variable {k n d : ℕ}

def factor (n : ℕ) := 2*(n : ℝ)+1

theorem factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

def blow (x : RealSpace n) := factor n • x - 1

theorem simplex_from_box {x : RealSpace n} (hx : x-1 ∈ Icc (-1) 1) : (factor n)⁻¹ • x ∈ simplex n := by
  have hl (i) : 0 ≤ x i := by have h : -1 ≤ x i - 1 := hx.1 i; linarith
  have hu (i) : x i ≤ 2 := by have h : x i - 1 ≤ 1 := hx.2 i; linarith
  refine ⟨fun i => mul_nonneg (inv_nonneg.mpr (factor_pos _).le) (hl i),?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [inv_mul_le_iff₀ (factor_pos _),mul_one]
  calc
    ∑ i, x i ≤ ∑ _ : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ => hu i
    _ ≤ factor n := by simp [factor]; linarith

theorem shifted (S : Set (RealSpace n)) (h : S ⊆ Icc (-1) 1) :
    factor n • (simplex n ∩ blow ⁻¹' S) = (fun x => x+(-1)) ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y,⟨_,hy⟩,rfl⟩
    simpa only [mem_preimage,blow,sub_eq_add_neg] using hy
  · intro hx
    have hp : x-1 ∈ S := by simpa only [mem_preimage,sub_eq_add_neg] using hx
    have he := smul_inv_smul₀ (factor_pos n).ne' x
    exact ⟨_,⟨simplex_from_box (h hp),by simpa only [mem_preimage,blow,he] using hp⟩,he⟩

theorem volume_box (S : Set (RealSpace n)) (h : S ⊆ Icc (-1) 1) :
    (volume S).toReal = factor n ^ n * (volume (simplex n ∩ blow ⁻¹' S)).toReal := by
  rw [← measure_preimage_add_right volume (-1) S,← shifted S h,
    Measure.addHaar_smul_of_nonneg _ (factor_pos n).le,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (factor_pos n).le _)]
  simp only [RealSpace,Module.finrank_pi,Fintype.card_fin]

def pull (z : RealSpace (k+n)) := Fin.append (initial z) (blow (suffix z))

theorem pull_poly (k n : ℕ) : PolyMap (pull (k := k) (n := n)) 1 := by
  have hx : PolyMap (fun z : RealSpace (k+n) => blow (suffix z)) 1 := by
    refine ⟨fun i => C (factor n)*X (Fin.natAdd k i)-1,fun _ => ?_,fun z i => ?_⟩
    · exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by simp)) (by simp))
    · simp only [eval_sub,eval_mul,eval_C,eval_X,map_one,blow,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,suffix_apply]
  exact ((Copy.left k n).poly le_rfl).append hx

def pullRegion (Q : Set (RealSpace (k+n))) := pull ⁻¹' (strictTest (ballPoly k n) ∩ Q)

theorem pull_signs {Q : Set (RealSpace (k+n))} (h : Signs Q d) : Signs (pullRegion Q) (2+d) := by
  have he := ((Signs.strict (ball_degree k n) (by decide)).inter h).pull (pull_poly k n) le_rfl
  simpa only [pullRegion,mul_one] using he

theorem pull_volume (Q : Set (RealSpace (k+n))) (t : RealSpace k) :
    realVolume (boundedFamily Q) t = factor n ^ n * realVolume (clipped (pullRegion Q)) t := by
  have he : clipped (pullRegion Q) t = simplex n ∩ blow ⁻¹' boundedFamily Q t := by
    ext x
    simp only [clipped,pullRegion,pull,initial_append,suffix_append,strictTest,boundedFamily,unit,
      mem_preimage,mem_inter_iff,mem_ofPred_eq,ball_eval,sub_pos]
  unfold realVolume
  rw [he]
  exact volume_box _ (inter_subset_left.trans (unit_box _))

end Affine

/-!
## Absolute convergence and arbitrary semialgebraic integrals
-/

section Integrals

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial Volumes

variable {k n d : ℕ} {L : Assignment}

theorem Primitive.simplex (h : Primitive L) {Q : Set (RealSpace (k+n))} (hn : 0 < n) (hQ : Signs Q d) :
    Def L (Volumes.graph univ (realVolume (clipped Q))) := by
  obtain ⟨q,p,H,he⟩ := limit_volume hQ
  exact (h k n q hn p H).limit he

theorem Primitive.unit_ball (h : Primitive L) {Q : Set (RealSpace (k+n))} (hn : 0 < n) (hQ : Signs Q d) :
    Def L (Volumes.graph univ (realVolume (boundedFamily Q))) := by
  rw [funext (pull_volume Q)]
  exact (h.simplex hn (pull_signs hQ)).times _

theorem Def.restrict_radius {f : RealSpace (k+1) → ℝ} (h : Def L (Volumes.graph univ f)) :
    Def L (Volumes.graph (radii k) f) := by
  have he : Volumes.graph (radii k) f = Volumes.graph univ f ∩ {x | 0 < x (Fin.last k).castSucc} := by
    ext x; simp [Volumes.graph,radii,Fin.init,and_comm]
  rw [he]
  exact h.inter (Def.pos_var L _)

theorem Primitive.truncated (h : Primitive L) (S : RealSpace k → Set (RealSpace n))
    (hn : 0 < n) (hs : Signs (scaling S) d) : Def L (Volumes.graph (radii k) (boundedVolume S)) := by
  rw [bounded_eq]
  exact (h.unit_ball hn hs).restrict_radius

theorem Primitive.volume (h : Primitive L) (S : RealSpace k → Set (RealSpace n))
    (hn : 0 < n) (hs : Signs (scaling S) d) :
    Def L (Volumes.graph (finiteLocus S) (realVolume S)) ∧ Def L (finiteLocus S) := by
  have hb := Def.least S (Def.upper S (h.truncated S hn hs))
  exact ⟨hb,hb.graph_domain⟩

def Integrals (L : Assignment) :=
  ∀ (k n d : ℕ) (A : RealSpace k → Set (RealSpace n)) (w : RealSpace k → RealSpace n → ℝ),
    Signs (familyGraph A w) d → Def L (Volumes.graph (convergence A w) (value A w)) ∧ Def L (convergence A w)

theorem Primitive.integrals (h : Primitive L) : Integrals L := by
  intro k n d A w hw
  have ht (c : ℝ) := (h.volume (part A w c) (by omega) (part_signs A w c hw)).1
  have hp := ht 1
  have hm := ht (-1)
  rw [part_one] at hp
  rw [part_neg_one] at hm
  have he := hp.combine hm 1 (-1)
  rw [← parts_eq A w (family_measurable A w hw.measurable)] at he
  exact ⟨he,he.graph_domain⟩

theorem Integrals.quantified (h : Integrals L) (A : RealSpace k → Set (RealSpace n))
    (w : RealSpace k → RealSpace n → ℝ) {N : ℕ} (q : SignFormula N (k+(n+1)))
    (hn : k+(n+1) ≤ N) (he : q.realize = familyGraph A w) :
    Def L (Volumes.graph (convergence A w) (value A w)) ∧ Def L (convergence A w) :=
  h k n _ A w (he ▸ Signs.of_formula q hn (listBound_of_budget q.tests))

end Integrals

end
end SharpPeriods.Converse
