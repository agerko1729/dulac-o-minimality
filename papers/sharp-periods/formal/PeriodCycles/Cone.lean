module

public import PeriodCycles.Segments

@[expose] public section

/-!
# Coning a continuous simplex

The new vertex is first. With this orientation the
boundary of the cone in positive degrees is the chain
minus the cone on its boundary.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Convexity

local notation "I" => unitInterval

namespace Chains

variable {n : ℕ}

@[simp] theorem front_self (i : Fin (n+2)) (x : Delta n) : (front i x).weights i = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

@[simp] theorem front_other (i : Fin (n+2)) (x : Delta n) (j : Fin (n+1)) :
    (front i x).weights (i.succAbove j) = x.weights j :=
  Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _

theorem front_first (x : Delta n) : front 0 x = join 1 x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · have h := front_other 0 x j
    simpa using h

theorem front_join (i : Fin (n+2)) (t : I) (x : Delta n) :
    front i.succ (join t x) = join t (front i x) := by
  ext j
  refine Fin.succAboveCases i.succ ?_ (fun j => ?_) j
  · simp
  · rw [front_other]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.succ_succAbove_zero,join_zero,join_zero]
    · rw [Fin.succ_succAbove_succ,join_succ,join_succ,front_other]

variable {E : Type} [TopologicalSpace E] [Segments E]

def wedge (n : ℕ) : C(I × Delta n,Delta (n+1)) := ⟨fun z => join z.1 z.2,continuous_join n⟩

def rays (a : E) (σ : Simp E n) : C(I × Delta n,E) :=
  ⟨fun z => line z.1 a (σ z.2),
    Segments.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk (σ.continuous.comp continuous_snd)))⟩

theorem factors (a : E) (σ : Simp E n) : Function.FactorsThrough (rays a σ) (wedge n) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  obtain ⟨rfl,h | rfl⟩ := join_inj h
  · change s = 0 at h
    change line s a (σ x) = line s a (σ y)
    rw [h,line_zero,line_zero]
  · rfl

def cone (a : E) (σ : Simp E n) : Simp E (n+1) :=
  Topology.IsQuotientMap.lift (f := wedge n) (join_quotient n) (rays a σ) (factors a σ)

@[simp] theorem cone_join (a : E) (σ : Simp E n) (t : I) (x : Delta n) :
    cone a σ (join t x) = line t a (σ x) :=
  DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp (f := wedge n) (join_quotient n)
    (rays a σ) (factors a σ)) (t,x)

@[simp] theorem face_zero (a : E) (σ : Simp E n) : face (cone a σ) 0 = σ := by
  ext x
  simp only [face,ContinuousMap.comp_apply,front_first,cone_join,line_one]

@[simp] theorem face_succ (a : E) (σ : Simp E (n+1)) (i : Fin (n+2)) :
    face (cone a σ) i.succ = cone a (face σ i) := by
  ext x
  obtain ⟨t,y,rfl⟩ := join_surj x
  simp only [face,ContinuousMap.comp_apply,front_join,cone_join]

@[simp] theorem sign_zero (k : ℕ) : sign (0 : Fin (k+1)) = 1 := by simp [sign]

@[simp] theorem sign_succ {k : ℕ} (i : Fin k) : sign i.succ = - sign i := by simp [sign,pow_succ]

def coning (a : E) (n : ℕ) : Chain E n →ₗ[ℂ] Chain E (n+1) := push (cone a)

@[simp] theorem coning_atom (a : E) (σ : Simp E n) : coning a n (atom σ) = atom (cone a σ) :=
  push_atom _ _

theorem boundary_cone (a : E) (c : Chain E (n+1)) :
    boundary E (n+1) (coning a (n+1) c) = c - coning a n (boundary E n c) := by
  have h : (boundary E (n+1)).comp (coning a (n+1)) =
      LinearMap.id - (coning a n).comp (boundary E n) := by
    refine ext_atoms fun σ => ?_
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,coning_atom,
      boundary_atom,map_sum,map_smul]
    rw [Fin.sum_univ_succ]
    simp only [sign_zero,sign_succ,face_zero,face_succ,one_smul,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem cone_within {A : Set E} {a : E} (h : ∀ t x, x ∈ A → line t a x ∈ A) {c : Chain E n}
    (hc : c ∈ supports (within A n)) : coning a n c ∈ supports (within A (n+1)) := by
  apply supports_push _ hc
  intro σ hσ y
  obtain ⟨t,x,rfl⟩ := join_surj y
  rw [cone_join]
  exact h _ _ (hσ _)

end Chains

end SharpPeriods.Cycles
