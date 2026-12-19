module

public import PeriodForms.Graph
public import PeriodTriangulation.Syntax

@[expose] public section

/-!
# Eliminating the coverage condition
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Volumes Triangulating

variable {a n m N j d : ℕ} {X : Type} [TopologicalSpace X] {F : Frame X m}
  {S T : RealSpace a → Set X} {A : Charts (a+m) n m}

theorem incident_inter (F : Frame X m) (S T : RealSpace a → Set X) :
    F.incidence (fun t => S t ∩ T t) = F.incidence S ∩ F.incidence T := by
  ext z
  simp only [Frame.incidence,mem_ofPred_eq,mem_inter_iff,image_inter F.embedding.injective]

namespace Charts

theorem exists_iff {k : ℕ} (B : Charts k n m) (x : RealSpace k) :
    (∃ i, x ∈ B.patch i) ↔ 0 < B.sq x := by
  refine ⟨fun ⟨_,hi⟩ => B.sq_pos hi,fun hs => ?_⟩
  by_contra! h
  have hh (i) : B.den i x = 0 := not_ne_iff.mp (h i)
  simp [sq,hh] at hs

def valid (A : Charts (a+m) n m) (F : Frame X m) (S : RealSpace a → Set X) : Set (RealSpace a) :=
  {t | (A.fiber t).Covers (F.map '' S t)}

theorem valid_iff (t : RealSpace a) :
    t ∈ A.valid F S ↔ ∀ y, Fin.append t y ∈ F.incidence S → 0 < A.sq (Fin.append t y) := by
  simp only [valid,mem_ofPred_eq,Covers,Frame.incidence,initial_append,suffix_append,exists_iff]
  rfl

theorem guard (h : A.Bounded d) (hd : Size.Fits N j d) (hm : Size.Fits N j (a+m))
    (hs : Low N j (· ∈ F.incidence S)) : Low N (j+5) (· ∈ A.valid F S) := by
  have h₂ := fits_mul ((Size.Fits.two N).widen (Nat.zero_le j)) hd
  have hq := Low.lt (Rep.const 0 _) h.square h₂
  have hi := (hs.widen (Nat.le_succ _)).implies hq
  exact (hi.every (hm.widen (by omega))).iff (fun t => (valid_iff t).symm)

end Charts

end SharpPeriods.Forms
