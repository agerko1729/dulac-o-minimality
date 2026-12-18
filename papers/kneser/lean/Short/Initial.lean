import Short.RankBound

/-! Compare the initial exact rank with the flat ideal. -/
noncomputable section
namespace Short
open Flat

variable {B : Type} {R : Type*} [CommRing R] [IsNoetherianRing R]
  {d : ℕ} (W : B → Stream d)

abbrev InitialVars (B : Type) (d : ℕ) := B ⊕ (Σ _ : B, Fin (d+1)) ⊕ B

def initial : InitialVars B d → Hyperreal
  | .inl i => (W i).s 0
  | .inr (.inl ⟨i,r⟩) => (W i).jet 0 r
  | .inr (.inr i) => (W i).time

def fromInitial : InitialVars B d → Vars d (fun _ : B => 0)
  | .inl i => .inr (.inr ⟨i,rfl⟩)
  | .inr (.inl w) => .inl w
  | .inr (.inr i) => .inr (.inl i)

theorem initial_low [Fintype B] [Nonempty B] (g : R →+* Hyperreal) :
    (RingHom.ker (MvPolynomial.eval₂Hom g (initial W))).height ≤ rank W (fun _ => 0) g := by
  let k := fun _ : B => 0
  let x := scale W k
  let f := MvPolynomial.eval₂Hom g (initial W)
  have hker : RingHom.ker f ≤ hspan x f := by
    intro a ha
    change f a = 0 at ha
    apply Ideal.subset_span
    change Negl x (f a)
    rw [ha]
    exact Negl.zero x
  apply (Ideal.height_mono hker).trans
  have hi : Function.Injective (fromInitial (B := B) (d := d)) := by
    rintro (u | (u | u)) (v | (v | v)) he <;> simp_all [fromInitial]
  apply height_embed x g fromInitial hi (initial W) (values W k)
  rintro (i | (⟨i,r⟩ | i)) <;> rfl

end Short
