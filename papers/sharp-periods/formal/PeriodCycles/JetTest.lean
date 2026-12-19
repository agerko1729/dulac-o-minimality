module

public import PeriodCycles.Jet
public import PeriodCycles.Quantify

@[expose] public section

/-!
# Semialgebraic complexity of the derivative remainder
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes Volumes

namespace Tests

theorem abs_le {n D : ℕ} {f g : RealSpace n → ℝ} (hf : Rep f D) (hg : Rep g D) (hd : 1 ≤ D) :
    Signs {z | |f z| ≤ g z} (2*D) := by
  have he : {z | |f z| ≤ g z} = {z | 0-g z ≤ f z} ∩ {z | f z ≤ g z} := by
    ext; simp only [mem_ofPred_eq,mem_inter_iff,zero_sub,_root_.abs_le]
  rw [he,two_mul]
  exact (le ((Rep.const 0 D).sub hg) hf hd).inter (le hf hg hd)

theorem both {n D E : ℕ} {P Q : RealSpace n → Prop} (hp : Signs {z | P z} D) (hq : Signs {z | Q z} E) :
    Signs {z | P z ∧ Q z} (D+E) := hp.inter hq

theorem value {n m k D : ℕ} {g : RealSpace n → RealSpace m} (h : Signs (mapGraph univ g) D)
    {a : RealSpace k → RealSpace n} {b : RealSpace k → RealSpace m} (ha : Copy a) (hb : Copy b) :
    Signs {z | b z = g (a z)} D := by
  simpa only [mem_univ,true_and] using graph_pull h ha hb

end Tests

namespace Jet

variable {n m k D : ℕ}

def testCost (n m : ℕ) := 2+2*n+4*m

theorem test_signs {x y : RealSpace k → RealSpace n} {v w : RealSpace k → RealSpace m}
    {a : RealSpace k → Code n m} {ε δ r : RealSpace k → ℝ}
    (hx : Copy x) (hy : Copy y) (hv : Copy v) (hw : Copy w) (ha : Copy a)
    (he : Rep ε 1) (hd : Rep δ 1) (hr : Rep r 1) :
    Signs {z | test (x z) (y z) (v z) (w z) (a z) (ε z) (δ z) (r z)} (testCost n m) := by
  have hdiff (i) := (Rep.coordinate hy i).sub (Rep.coordinate hx i)
  have hi (i : Fin n) := Tests.abs_le (hdiff i) hr le_rfl
  have ht (j : Fin m) : Rep (fun z => act (a z) (y z-x z) j) 2 :=
    Rep.sum (fun i => (hdiff i).mul (Rep.coordinate ha (finProdFinEquiv (i,j))))
  have hj (j : Fin m) := Tests.abs_le
    ((((Rep.coordinate hw j).sub (Rep.coordinate hv j)).mono (by decide : 1 ≤ 2)).sub (ht j))
    (he.mul hr) (by decide)
  have hguard := Tests.both (Tests.le (Rep.const 0 1) hr le_rfl)
    (Tests.both (Tests.lt hr hd le_rfl) (Tests.all hi))
  exact (Tests.implies hguard (Tests.all hj)).mono (by simp only [testCost,Fintype.card_fin]; omega)

def inputs (n m : ℕ) := n+(m+m)+1

def remainderCost (u n m D : ℕ) :=
  Tests.projectCost (u+inputs n m) (D+D+testCost n m)

def slice (g : RealSpace (k+n) → RealSpace m) (t : RealSpace k) (x : RealSpace n) := g (Fin.append t x)

theorem remainder_signs {u : ℕ} {g : RealSpace (k+n) → RealSpace m}
    (hg : Signs (mapGraph univ g) D) {t : RealSpace u → RealSpace k}
    {x : RealSpace u → RealSpace n} {a : RealSpace u → Code n m}
    (ht : Copy t) (hx : Copy x) (ha : Copy a) (e d : Fin u) :
    Signs {z | ∀ y r, test (x z) y (slice g (t z) (x z)) (slice g (t z) y) (a z) (z e) (z d) r}
      (remainderCost u n m D) := by
  let p := n+(m+m)
  let L : RealSpace (u+(p+1)) → RealSpace u := initial
  let R : RealSpace (u+(p+1)) → RealSpace (p+1) := suffix
  let b z := Fin.init (R z)
  let y z := initial (b z)
  let v z := initial (suffix (b z))
  let w z := suffix (suffix (b z))
  have hL : Copy L := Copy.left _ _
  have hR : Copy R := Copy.right _ _
  have hb : Copy b := (Copy.init p).comp hR
  have hy : Copy y := (Copy.left n (m+m)).comp hb
  have hv : Copy v := (Copy.left m m).comp ((Copy.right n (m+m)).comp hb)
  have hw : Copy w := (Copy.right m m).comp ((Copy.right n (m+m)).comp hb)
  let T := {z | (v z = slice g (t (L z)) (x (L z)) ∧ w z = slice g (t (L z)) (y z)) →
    test (x (L z)) (y z) (v z) (w z) (a (L z)) (L z e) (L z d) (R z (Fin.last p))}
  have hT : Signs T (D+D+testCost n m) := Tests.implies
    (Tests.both (Tests.value hg ((ht.comp hL).append (hx.comp hL)) hv)
      (Tests.value hg ((ht.comp hL).append hy) hw))
    (test_signs (hx.comp hL) hy hv hw (ha.comp hL)
      (Rep.coordinate hL e) (Rep.coordinate hL d) (Rep.coordinate hR _))
  have he : {z | ∀ y r, test (x z) y (slice g (t z) (x z)) (slice g (t z) y) (a z) (z e) (z d) r} =
      {z | ∀ w : RealSpace (p+1), Fin.append z w ∈ T} := by
    ext z
    simp only [T,mem_ofPred_eq,L,R,b,v,w,y,initial_append,suffix_append]
    constructor
    · rintro h u ⟨hv,hw⟩
      rw [hv,hw]
      exact h _ _
    · intro h y r
      have hh := h (Fin.snoc (Fin.append y (Fin.append (slice g (t z) (x z)) (slice g (t z) y))) r)
      simpa only [Fin.init_snoc,Fin.snoc_last,initial_append,suffix_append,true_and,true_implies] using hh
  rw [he]
  exact Tests.allBlock hT

end Jet


end SharpPeriods.Cycles
