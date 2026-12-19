module

public import PeriodCycles.JetTest

@[expose] public section

/-!
# A uniform budget for the fiber derivative

Only the fiber coordinates are differentiated. Where no
derivative exists the relation selects the zero matrix.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes Volumes

namespace Jet

variable {k n m u D : ℕ} {g : RealSpace (k+n) → RealSpace m}
  {t : RealSpace u → RealSpace k} {x : RealSpace u → RealSpace n} {a : RealSpace u → Code n m}

def validCost (u n m D : ℕ) := Tests.projectCost (u+1)
  (1+Tests.projectCost (u+2) (1+remainderCost (u+2) n m D))

theorem valid_signs (hg : Signs (mapGraph univ g) D) (ht : Copy t) (hx : Copy x) (ha : Copy a) :
    Signs {z | valid (slice g (t z)) (x z) (a z)} (validCost u n m D) := by
  let L : RealSpace (u+2) → RealSpace u := fun z => Fin.init (Fin.init z)
  have hL : Copy L := (Copy.init u).comp (Copy.init (u+1))
  let e := (Fin.last u).castSucc
  let d := Fin.last (u+1)
  let R := {z | ∀ y r, test (x (L z)) y (slice g (t (L z)) (x (L z))) (slice g (t (L z)) y)
    (a (L z)) (z e) (z d) r}
  have hr : Signs R (remainderCost (u+2) n m D) :=
    remainder_signs hg (ht.comp hL) (hx.comp hL) (ha.comp hL) e d
  let T := SharpLN.Formula.existsLast ({z | 0 < z d} ∩ R)
  have hT : Signs T (Tests.projectCost (u+2) (1+remainderCost (u+2) n m D)) :=
    ((Tests.positive (Rep.var d) le_rfl).inter hr).project
  let U := {z | 0 < z (Fin.last u) → z ∈ T}
  have hU : Signs U (1+Tests.projectCost (u+2) (1+remainderCost (u+2) n m D)) :=
    Tests.implies (Tests.positive (Rep.var _) le_rfl) hT
  have he : {z | valid (slice g (t z)) (x z) (a z)} = {z | ∀ ε, Fin.snoc z ε ∈ U} := by
    ext z
    simp only [U,T,R,L,e,d,SharpLN.Formula.existsLast,mem_ofPred_eq,mem_inter_iff,
      Fin.snoc_castSucc,Fin.snoc_last,Fin.init_snoc,valid]
  rw [he]
  exact Tests.allLast hU

def derivativeCost (u n m D : ℕ) :=
  validCost u n m D + (2+Tests.projectCost (u+n*m) (validCost (u+n*m) n m D))

theorem derivative_signs (hg : Signs (mapGraph univ g) D) (ht : Copy t) (hx : Copy x) (ha : Copy a) :
    Signs {z | a z = encode (fderiv ℝ (slice g (t z)) (x z))} (derivativeCost u n m D) := by
  let p := n*m
  let L : RealSpace (u+p) → RealSpace u := initial
  let R : RealSpace (u+p) → Code n m := suffix
  have hL : Copy L := Copy.left _ _
  have hR : Copy R := Copy.right _ _
  have he : Signs {z | ∃ b, valid (slice g (t z)) (x z) b}
      (Tests.projectCost (u+p) (validCost (u+p) n m D)) := by
    simpa only [L,R,mem_ofPred_eq,initial_append,suffix_append] using
      Tests.exBlock (valid_signs hg (ht.comp hL) (hx.comp hL) hR)
  have hz : Signs {z | a z = 0} 2 := by
    have h := Tests.equations (Rep.coordinate ha) (fun _ => Rep.const 0 1) le_rfl
    simpa only [funext_iff,Pi.zero_apply] using h
  have h := Tests.union (valid_signs hg ht hx ha) (hz.inter (Tests.compl he))
  have heq : {z | a z = encode (fderiv ℝ (slice g (t z)) (x z))} =
      {z | valid (slice g (t z)) (x z) (a z)} ∪ {z | a z = 0} ∩ {z | ∃ b, valid (slice g (t z)) (x z) b}ᶜ := by
    ext z
    exact derivative_iff _ _ _
  rw [heq]
  exact h

def derivative (g : RealSpace (k+n) → RealSpace m) (z : RealSpace (k+n)) :=
  encode (fderiv ℝ (slice g (initial z)) (suffix z))

theorem derivative_graph (h : Signs (mapGraph univ g) D) :
    Signs (mapGraph univ (derivative g)) (derivativeCost (k+n+n*m) n m D) := by
  unfold mapGraph derivative
  simp only [mem_univ,true_and]
  exact derivative_signs h ((Copy.left k n).comp (Copy.left (k+n) (n*m)))
    ((Copy.right k n).comp (Copy.left (k+n) (n*m))) (Copy.right (k+n) (n*m))

end Jet


end SharpPeriods.Cycles
