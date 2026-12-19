module

public import PeriodGeometry.Scale

@[expose] public section

/-!
# Uniform charges from the common scale

All charges depend on one integer. In particular, no norm
of a solution, coordinate of a center, or coefficient of
a period pairing occurs in the bound.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal

namespace SharpPeriods.AlgebraicChart

variable {n a l k j r d b t J v h : ℕ}

namespace Affine.Model

theorem selectorCap_le {m M : ℕ} (hm : m ≤ M) : Selector.cap m J ≤ Selector.cap M J := by
  have h₁ : Selector.jacCap m J ≤ Selector.jacCap M J := by
    unfold Selector.jacCap Size.minorCap Size.power
    gcongr
  have h₂ : Selector.firstCap m J ≤ Selector.firstCap M J := by
    unfold Selector.firstCap Size.product
    gcongr
  have h₃ : Selector.lastCap m J ≤ Selector.lastCap M J := by
    unfold Selector.lastCap Size.product Size.diff
    gcongr
  exact Nat.add_le_add h₂ h₃

theorem length_le (hn : n ≤ J) (ha : a ≤ J) (hl : l ≤ J) : length n a l ≤ length J J J := by
  unfold length; gcongr

theorem ruleCap_le (hn : n ≤ J) (ha : a ≤ J) : ruleCap n a J ≤ ruleCap J J J := by
  have h := selectorCap_le (J := J) (Nat.add_le_add hn ha)
  have h₁ : Chain.alongCap (n+a+1) (Selector.cap (n+a) J) J ≤
      Chain.alongCap (J+J+1) (Selector.cap (J+J) J) J := by
    unfold Chain.alongCap Size.product
    gcongr
  unfold ruleCap Chain.extendCap Chain.extCap Chain.invCap Size.product
  dsimp only
  gcongr

theorem degreeCap_le (hn : n ≤ J) (ha : a ≤ J) : degreeCap n a J ≤ degreeCap J J J := by
  have h := ruleCap_le hn ha
  unfold degreeCap Chain.degreeCap Size.product
  gcongr

theorem normCap_le (hn : n ≤ J) (ha : a ≤ J) (hl : l ≤ J) : normCap n a l J ≤ normCap J J J J := by
  exact Nat.add_le_add_left (Nat.mul_le_mul (length_le hn ha hl) (degreeCap_le hn ha)) J

theorem relationCap_le (hk : k ≤ J) (hn : n ≤ J) (ha : a ≤ J) (hj : j ≤ J) (hd : d ≤ J) (hb : b ≤ J) :
    relationCap k n a j d b J ≤ relationCap J J J J J J J := by
  unfold relationCap Delineation.price Delineation.power incidenceCap Incidence.ambient
  gcongr
  omega

end Affine.Model

namespace Family

open Affine.Model

variable {B : Horizontal.Ordinary j r} {I : Input k j d b} {A : Family B I t}

def patchFormat (J : ℕ) :=
  Presentation.format J (length J J J) J J J (degreeCap J J J) (normCap J J J J) J ((J+J)+J)

def patchDegree (J : ℕ) :=
  Presentation.degree J J J J (normCap J J J J) (J+1) J (relationCap J J J J J J J)

def formatCap (J : ℕ) := max (max ((J+J)+J) (patchFormat J) + ((J+J)+J)+2) ((J+1)+(J+J))

def degreeCap (J : ℕ) := countCap J * patchDegree J + 7 + (J+2)^cadExponent J

set_option maxHeartbeats 4000000 in
private theorem format_le {m s c L : ℕ}
    (hn : n ≤ J) (hm : m ≤ length J J J) (hs : s ≤ J) (hl : l ≤ J) (hr : r ≤ J)
    (hc : c ≤ Affine.Model.degreeCap J J J) (hL : L ≤ normCap J J J J) (hk : k ≤ J) (hv : v ≤ J) :
    Presentation.format n m s l r c L k ((v+v)+k) ≤ patchFormat J := by
  unfold patchFormat Presentation.format SectorTests.horizontalFormat SectorTests.format
    polarLevel polarLength Rectified.weight LogSolution.shift
  dsimp only
  gcongr

private theorem degree_le {s L D : ℕ}
    (hn : n ≤ J) (hs : s ≤ J) (hl : l ≤ J) (hr : r ≤ J)
    (hL : L ≤ normCap J J J J) (hD : D ≤ relationCap J J J J J J J) (hk : k ≤ J) (hh : h ≤ J) :
    Presentation.degree n s l r L (h+1) k D ≤ patchDegree J := by
  unfold patchDegree Presentation.degree SectorTests.branchDegree SectorTests.horizontalDegree
    LogSolution.order LogSolution.shift cadExponent
  gcongr
  omega

theorem patch_le (S : A.Select J) (hA : A.Scale J) (hv : v ≤ J) (hh : h ≤ J) (i : S.Label) :
    (S.localPatch i).format v ≤ patchFormat J ∧ (S.localPatch i).degree h ≤ patchDegree J := by
  have hi := hA.scales i.1
  have hs := i.2.val.axes.trans hi.dim
  have hl := normCap_le hi.dim hi.aux hi.rows
  exact ⟨format_le hi.dim (length_le hi.dim hi.aux hi.rows) hs hi.rows hA.rank
    (degreeCap_le hi.dim hi.aux) hl hA.ambient hv,
    degree_le hi.dim hs hi.rows hA.rank hl
      (relationCap_le hA.ambient hi.dim hi.aux hA.base hA.signs hA.degrees) hA.ambient hh⟩

theorem uniform_cost (hA : A.Scale J) (hv : v ≤ J) (hh : h ≤ J)
    (Q : Pairing k r v h) (hQ : Q.regular I.source) {X : RealSpace k → Horizontal.Vector r}
    (Y : B.RealSolution I.source (baseMap I.map) X) :
    Psi ((v+v)+k) (valueGraph I.source (Q.value X)) (formatCap J) (degreeCap J) := by
  obtain ⟨S,hS⟩ := A.select_bound hA
  have he (i : Fin S.count) : (S.atlas.patch i).format v ≤ patchFormat J ∧
      (S.atlas.patch i).degree h ≤ patchDegree J := patch_le S hA hv hh _
  have hf : Finset.univ.sup (fun i => (S.atlas.patch i).format v) ≤ patchFormat J :=
    Finset.sup_le fun i _ => (he i).1
  have hd : S.atlas.regularDegree h ≤ S.count * patchDegree J := by
    unfold Atlas.regularDegree
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (he i).2)
  have hk := hA.ambient
  have hd' := hA.signs
  refine (S.atlas.sign_cost Q Y hQ I.signs).enlarge ?_ ?_
  · unfold Atlas.format Atlas.regularFormat formatCap
    gcongr
  · have he := hd.trans (Nat.mul_le_mul_right _ hS)
    unfold Atlas.degree degreeCap cadExponent
    gcongr
    omega

end Family

end SharpPeriods.AlgebraicChart