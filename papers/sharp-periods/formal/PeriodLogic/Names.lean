module

public import PeriodLogic.Written

@[expose] public section

/-!
# Coordinate names and complex quantifiers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset Function

variable {n m b d : ℕ}

structure Name (f : RealSpace n → ℂ) : Prop where
  re : Written 1 (fun x => (f x).re)
  im : Written 1 (fun x => (f x).im)

theorem Name.real {f : RealSpace n → ℝ} (h : Written 1 f) : Name (fun x => (f x : ℂ)) :=
  ⟨h,Written.zero⟩

theorem Name.reindex {f : RealSpace n → ℂ} (h : Name f) (r : Fin n → Fin m) :
    Name (fun x => f (x ∘ r)) :=
  ⟨h.re.reindex r,h.im.reindex r⟩

theorem Name.eq {f g : RealSpace n → ℂ} (h : Name f) (h' : Name g) (hb : 2 ≤ b) :
    Says b d (fun x => f x = g x) :=
  ((h.re.eq h'.re hb).conj (h.im.eq h'.im hb)).iff fun _ => Complex.ext_iff.symm

variable {ι : Type*} [Fintype ι]

def unpack (v : RealSpace (Fintype.card ι + Fintype.card ι)) (i : ι) : ℂ :=
  ⟨v ((Fintype.equivFin ι i).castAdd _),v ((Fintype.equivFin ι i).natAdd _)⟩

theorem unpack_surj : Surjective (unpack (ι := ι)) := by
  intro w
  refine ⟨Fin.append (fun j => (w ((Fintype.equivFin ι).symm j)).re)
    (fun j => (w ((Fintype.equivFin ι).symm j)).im),?_⟩
  funext i
  simp only [unpack,Fin.append_left,Fin.append_right,Equiv.symm_apply_apply]

theorem Says.complexes (hb : Fintype.card ι ≤ b) {P : RealSpace n → (ι → ℂ) → Prop}
    (h : ∀ {m} (r : Fin n → Fin m) (f : RealSpace m → ι → ℂ),
      (∀ i, Name (fun x => f x i)) → Says b d (fun x => P (x ∘ r) (f x))) :
    Says b (d+1) (fun x => ∃ y, P x y) := by
  let k := Fintype.card ι + Fintype.card ι
  let f (x : RealSpace (n+k)) : ι → ℂ := unpack (x ∘ Fin.natAdd n)
  have hf (i : ι) : Name (fun x => f x i) := ⟨Written.coord _,Written.coord _⟩
  have hi := h (Fin.castAdd k) f hf
  refine (Says.vector (by unfold k; omega) hi).iff fun x => ?_
  have he (y : RealSpace k) : Fin.append x y ∘ Fin.castAdd k = x :=
    funext fun i => Fin.append_left ..
  have hu (y : RealSpace k) : f (Fin.append x y) = unpack y :=
    congrArg unpack (funext fun i => Fin.append_right ..)
  simp only [he,hu]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,hy⟩
  · rintro ⟨w,hw⟩
    obtain ⟨y,rfl⟩ := unpack_surj w
    exact ⟨y,hw⟩

theorem Says.allComplexes (hb : Fintype.card ι ≤ b) {P : RealSpace n → (ι → ℂ) → Prop}
    (h : ∀ {m} (r : Fin n → Fin m) (f : RealSpace m → ι → ℂ),
      (∀ i, Name (fun x => f x i)) → Says b d (fun x => P (x ∘ r) (f x))) :
    Says b (d+1) (fun x => ∀ y, P x y) :=
  (Says.complexes (P := fun x y => ¬ P x y) hb fun r f hf => (h r f hf).neg).neg.iff fun _ => by simp

end SharpPeriods.Logic
