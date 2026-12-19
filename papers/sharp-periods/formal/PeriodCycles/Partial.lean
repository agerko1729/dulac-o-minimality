module

public import PeriodCycles.Quantify

@[expose] public section

/-!
# Partial maps and specialization

A graph description is enough to recover its domain and
to extend its values by zero. Specialization at any parameter
only substitutes constants in the tests.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes Boxes

variable {k n m D : ℕ}

def box (U : Set (RealSpace k)) (V : Set (RealSpace n)) : Set (RealSpace (k+n)) :=
  {z | initial z ∈ U ∧ suffix z ∈ V}

@[simp] theorem mem_box {U : Set (RealSpace k)} {V : Set (RealSpace n)} {t : RealSpace k} {x : RealSpace n} :
    Fin.append t x ∈ box U V ↔ t ∈ U ∧ x ∈ V := by
  simp only [box,mem_ofPred_eq,initial_append,suffix_append]

namespace Tests

variable {S : Set (RealSpace n)} {g : RealSpace n → RealSpace m}

theorem domain (h : Signs (mapGraph S g) D) : Signs S (projectCost (n+m) D) := by
  have he : {z | ∃ y : RealSpace m, Fin.append z y ∈ mapGraph S g} = S := by ext; simp
  rw [← he]
  exact exBlock h

theorem zero {a : RealSpace n → RealSpace m} (h : Copy a) : Signs {z | a z = 0} 2 := by
  have h' := equations (Rep.coordinate h) (fun _ => Rep.const 0 1) le_rfl
  simpa only [funext_iff,Pi.zero_apply] using h'

def totalCost (n m D : ℕ) := D+(projectCost (n+m) D+2)

theorem total (h : Signs (mapGraph S g) D) :
    Signs (mapGraph univ (S.indicator g)) (totalCost n m D) := by
  have he : mapGraph univ (S.indicator g) =
      mapGraph S g ∪ initial ⁻¹' Sᶜ ∩ {z | suffix z = 0} := by
    ext z
    by_cases hz : initial z ∈ S <;> simp [mapGraph,hz]
  rw [he]
  exact union h ((pull (compl (domain h)) (Copy.left n m)).inter (zero (Copy.right n m)))

theorem specialize {U : Set (RealSpace k)} {V : Set (RealSpace n)}
    {g : RealSpace (k+n) → RealSpace m} (h : Signs (mapGraph (box U V) g) D)
    {t : RealSpace k} (ht : t ∈ U) :
    Signs (mapGraph V (fun x => g (Fin.append t x))) D := by
  let p (z : RealSpace (n+m)) := Fin.append (Fin.append t (initial z)) (suffix z)
  have hc : PolyMap (fun _ : RealSpace (n+m) => t) 1 := of_rep (fun i => Rep.const (t i) 1)
  have hp : PolyMap p 1 := (hc.append ((Copy.left n m).poly le_rfl)).append ((Copy.right n m).poly le_rfl)
  have he : p ⁻¹' mapGraph (box U V) g = mapGraph V (fun x => g (Fin.append t x)) := by
    ext z
    rw [mem_preimage]
    simp only [p,mem_mapGraph,mem_box,ht,true_and]
    rfl
  simpa only [he,mul_one] using h.pull hp le_rfl

theorem box {U : Set (RealSpace k)} {V : Set (RealSpace n)} {F : ℕ}
    (hU : Signs U D) (hV : Signs V F) : Signs (Cycles.box U V) (D+F) :=
  (pull hU (Copy.left k n)).inter (pull hV (Copy.right k n))

end Tests


end SharpPeriods.Cycles
