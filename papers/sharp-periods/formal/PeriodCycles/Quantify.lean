module

public import PeriodCycles.Tests
public import PeriodVolumes.Region
public import PeriodDomains.Elimination

@[expose] public section

/-!
# Eliminating blocks of auxiliary real coordinates

Each entire block costs one application of the cylindrical
decomposition bound, regardless of the number of its variables.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes Volumes SharpLN.Delineation

namespace Tests

variable {n m D E : ℕ} {S : Set (RealSpace n)} {T : Set (RealSpace (n+m))} {ι : Type*}

theorem formula (hs : Signs S D) : ∃ q : SignFormula n n, q.realize = S ∧ ListBound q.tests D := by
  obtain ⟨s,hc,hd,hs⟩ := budget hs
  obtain ⟨f,hf,hsub,_⟩ := (show Invariant s S from hs).formula
  exact ⟨f,hf,(Finset.card_le_card hsub).trans hc,fun p hp => hd p (hsub hp)⟩

def projectCost (n D : ℕ) := 2*SharpLN.Delineation.price n D

theorem projectCost_primrec : Primrec₂ projectCost :=
  Primrec.nat_mul.comp₂ (.const _) SharpLN.Delineation.price_primrec

theorem projectCost_mono {n' D' : ℕ} (hn : n ≤ n') (hd : D ≤ D') :
    projectCost n D ≤ projectCost n' D' := by
  unfold projectCost SharpLN.Delineation.price SharpLN.Delineation.power
  gcongr
  omega

theorem allBlock (h : Signs T D) :
    Signs {z | ∀ y : RealSpace m, Fin.append z y ∈ T} (projectCost (n+m) D) := by
  obtain ⟨q,hq,hb⟩ := formula h
  obtain ⟨r,hr,he⟩ := formula_all q le_rfl
  rw [hq] at he
  rw [← he]
  exact Signs.of_formula r (Nat.le_add_right _ _) (hr.symm ▸ hb)

theorem exBlock (h : Signs T D) :
    Signs {z | ∃ y : RealSpace m, Fin.append z y ∈ T} (projectCost (n+m) D) := by
  have he : {z | ∃ y : RealSpace m, Fin.append z y ∈ T} =
      {z | ∀ y : RealSpace m, Fin.append z y ∈ Tᶜ}ᶜ := by ext; simp
  rw [he]
  exact compl (allBlock (compl h))

theorem allLast {T : Set (RealSpace (n+1))} (h : Signs T D) :
    Signs {z | ∀ y, Fin.snoc z y ∈ T} (projectCost (n+1) D) := by
  have he : {z | ∀ y, Fin.snoc z y ∈ T} = (SharpLN.Formula.existsLast Tᶜ)ᶜ := by
    ext; simp [SharpLN.Formula.existsLast]
  rw [he]
  exact compl (compl h).project

theorem implies {P Q : RealSpace n → Prop} (hp : Signs {x | P x} D) (hq : Signs {x | Q x} E) :
    Signs {x | P x → Q x} (D+E) := by
  have he : {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} := by ext; simp [imp_iff_not_or]
  rw [he]
  exact union (compl hp) hq

theorem all [Fintype ι] {P : ι → RealSpace n → Prop} (h : ∀ i, Signs {z | P i z} D) :
    Signs {z | ∀ i, P i z} (Fintype.card ι*D) := by
  classical
  have aux (s : Finset ι) : Signs {z | ∀ i ∈ s, P i z} (s.card*D) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅,by simp [Decides],by simp,by simp⟩
    | @insert i s hi ih =>
      have he : {z | ∀ j ∈ insert i s, P j z} = {z | P i z} ∩ {z | ∀ j ∈ s, P j z} := by ext; simp
      rw [he,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
      exact (h i).inter ih
  simpa using aux Finset.univ

theorem lt {f g : RealSpace n → ℝ} (hf : Rep f D) (hg : Rep g D) (hd : 1 ≤ D) :
    Signs {x | f x < g x} D := by simpa only [sub_pos] using positive (hg.sub hf) hd

theorem le {f g : RealSpace n → ℝ} (hf : Rep f D) (hg : Rep g D) (hd : 1 ≤ D) :
    Signs {x | f x ≤ g x} D := by
  have he : {x | f x ≤ g x} = {x | g x < f x}ᶜ := by ext; simp
  rw [he]
  exact compl (lt hg hf hd)

theorem of_rep {f : RealSpace m → RealSpace n} (h : ∀ i, Rep (fun x => f x i) D) :
    PolyMap f D := by
  choose p hp he using h
  exact ⟨p,hp,fun x i => he i x⟩

theorem graph_pull {k : ℕ} {g : RealSpace n → RealSpace m} (h : Signs (mapGraph S g) D)
    {a : RealSpace k → RealSpace n} {b : RealSpace k → RealSpace m} (ha : Copy a) (hb : Copy b) :
    Signs {z | a z ∈ S ∧ b z = g (a z)} D := by
  have he : {z | a z ∈ S ∧ b z = g (a z)} = (fun z => Fin.append (a z) (b z)) ⁻¹' mapGraph S g := by
    ext; simp
  rw [he]
  exact pull h (ha.append hb)

end Tests


end SharpPeriods.Cycles
