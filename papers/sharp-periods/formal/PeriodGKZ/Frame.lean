module

public import PeriodGKZ.Identities
public import PeriodHeight.Volume

@[expose] public section

/-!
# A finite presentation and a recovery of all initial moments
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes Set

variable {m d l : ℕ}

structure Frame (m d l : ℕ) where
  system : Sys m d l
  active : Finset (J m d l)
  back : Array m d l
  valid : ∀ x ∈ system.regular, eval x (Height.denom m d l) ≠ 0
  coeff : ∀ j, supported active (system.num j)
  solution : system.Solution (Flat.Volume.interior system) (cut active moments)
  recovery : ∀ x ∈ Flat.Volume.interior system, times back (cut active moments) x =
    scaled system.den moments x

namespace Frame

variable (F : Frame m d l)

abbrev domain := Flat.Volume.interior F.system

theorem opens : IsOpen F.domain :=
  F.system.open_regular.inter ((admissible_open ..).preimage (reading m d l).continuous)

theorem local_pivot {x : Space m d l} (hx : x ∈ F.domain) :
    ∃ T : Pivot m d (l+2), x ∈ localSet T := by
  have hh := Height.minor_at (F.valid _ hx.1)
  exact ⟨Height.based _ _ hh,Height.based_regular _ _ hh,Transport.admissible_boundary hx.2⟩

def small (a : ℕ) : Prop := F.system.size a ∧ Small F.back a

theorem small_mono {a b : ℕ} (h : F.small a) (he : a ≤ b) : F.small b :=
  ⟨⟨h.1.1.trans he,fun j => (h.1.2 j).mono he⟩,h.2.mono he⟩

def relation (M : Array m d l) : Prop :=
  (∃ i j, M = F.system.curl i j) ∨ (∃ h, M = euler F.system F.active h) ∨
    ∃ a b i j k t, i.val+j.val = k.val+t.val ∧ M = box F.system a b i j k t

theorem next (hn : ¬ Laws F.system F.active) : ∃ M, F.relation M ∧ ∃ i j, M i j ≠ 0 := by
  by_contra! hh
  apply hn
  have h {M} (hm : F.relation M) : M = 0 := Matrix.ext fun i j => hh M hm i j
  exact ⟨fun i j => h (.inl ⟨i,j,rfl⟩),fun u => h (.inr (.inl ⟨u,rfl⟩)),
    fun a b i j k t he => h (.inr (.inr ⟨a,b,i,j,k,t,he,rfl⟩))⟩

theorem support {M} (hm : F.relation M) : supported F.active M := by
  rcases hm with ⟨i,j,rfl⟩ | ⟨h,rfl⟩ | ⟨a,b,i,j,k,t,_,rfl⟩
  · exact supported.curl F.coeff i j
  · intro u v hv
    simp only [euler,Matrix.of_apply,F.coeff _ _ _ hv,mul_zero,sum_const_zero,zero_add]
    by_cases he : u = v
    · subst u
      simp [activeWeight,hv]
    · simp [he]
  · intro u v hv
    simp only [box,Matrix.sub_apply,supported.cov F.coeff (F.coeff _) _ _ _ hv,sub_self]

theorem kills {M} (hm : F.relation M) {x : Space m d l} (hx : x ∈ F.domain) :
    times M (cut F.active moments) x = 0 := by
  obtain ⟨T,ht⟩ := F.local_pivot hx
  rcases hm with ⟨i,j,rfl⟩ | ⟨h,rfl⟩ | ⟨a,b,i,j,k,t,h,rfl⟩
  · exact F.solution.curvature F.opens hx i j
  · exact scaling_kills h ht hx F.solution
  · exact box_kills ht F.opens hx F.solution a b i j k t h

end Frame

end SharpPeriods.GKZ
