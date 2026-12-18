module

public import SharpLN.HeightRegularity
public import SharpLN.VerticalLabelCosts

@[expose] public section

/-!
# Height tests with free endpoints (§9.3)

There are at most two copies of the height relation. The
costs apply both to the exceptional predicates and to
the qualitative tests in the Baire category argument.
-/

namespace SharpLN.Presentation.HeightTest

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n v F D : ℕ} {A : Assignment} {s : RealSpace n → Finset ℝ}

def heights (s : RealSpace n → Finset ℝ) : Set (RealSpace (n+1)) :=
  {z | z (Fin.last n) ∈ s (Fin.init z)}

theorem heights_eq {W : Set (RealSpace (n+1))} (h : ∀ x, fiber W x = (s x : Set ℝ)) :
    heights s = W := by
  ext z
  change z (Fin.last n) ∈ (s (Fin.init z) : Set ℝ) ↔ _
  simp [← h, fiber]

def readHeight (s : RealSpace n → Finset ℝ) (e : Fin n → Fin v) (i : Fin v) :
    Set (RealSpace v) := {z | z i ∈ s (z ∘ e)}

theorem readHeight_cost (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D)
    (e : Fin n → Fin v) (i : Fin v) : Cost A v (readHeight s e i) (F+v) (D+2) := by
  let σ : Fin (n+1) → Formula.Arg v := Fin.snoc (fun j => .inl (e j)) (.inl i)
  have he (z : RealSpace v) : Formula.args σ z = Fin.snoc (z ∘ e) (z i) := by
    refine funext (Fin.lastCases ?_ (fun j => ?_)) <;> simp [σ,Formula.args]
  have hh : readHeight s e i = Formula.args σ ⁻¹' heights s := by
    ext z; simp [readHeight,heights,he]
  rw [hh]
  exact Formula.pullback h hn σ

def inside (i j a : Fin v) := less i a ∩ less a j

theorem inside_cost (i j a : Fin v) : Cost A v (inside i j a) (v+1) 6 :=
  ((less_cost _ _).inter (less_cost _ _)).enlarge (by omega) (by omega)

def rise (e : Fin n → Fin v) : Fin n → Fin (v+1) := fun i => (e i).castSucc

@[simp] theorem snoc_rise (e : Fin n → Fin v) (z : RealSpace v) (t : ℝ) :
    Fin.snoc z t ∘ rise e = z ∘ e := by funext i; simp [rise]

def hit (s : RealSpace n → Finset ℝ) (e : Fin n → Fin v) (i j : Fin v) : Set (RealSpace v) :=
  {z | z ∘ e ∈ windowHit s (Ioo (z i) (z j))}

def double (s : RealSpace n → Finset ℝ) (e : Fin n → Fin v) (i j : Fin v) : Set (RealSpace v) :=
  {z | z ∘ e ∈ windowDouble s (Ioo (z i) (z j))}

def within (s : RealSpace n → Finset ℝ) (e : Fin n → Fin v) (i j : Fin v) : Set (RealSpace v) :=
  {z | z ∘ e ∈ containedWindow s (z i) (z j)}

theorem hit_cost (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D)
    (e : Fin n → Fin v) (i j : Fin v) : Cost A v (hit s e i j) (F+v+2) (D+8) := by
  let a := Fin.last v
  have he : hit s e i j = Formula.existsLast
      (readHeight s (rise e) a ∩ inside i.castSucc j.castSucc a) := by
    ext z; simp [hit,windowHit,Set.Nonempty,Formula.existsLast,readHeight,inside,less,a]
  rw [he]
  exact (Formula.existsLast_cost ((readHeight_cost hn h _ _).inter
    (inside_cost _ _ _))).enlarge (by omega) (by omega)

theorem within_cost (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D)
    (e : Fin n → Fin v) (i j : Fin v) : Cost A v (within s e i j) (F+v+2) (D+8) := by
  let a := Fin.last v
  have he : within s e i j = (Formula.existsLast
      (readHeight s (rise e) a ∩ (less a i.castSucc ∪ less j.castSucc a)))ᶜ := by
    ext z
    simp [within, containedWindow, Formula.existsLast, readHeight, less, a, subset_def]
  rw [he]
  exact (Formula.existsLast_cost ((readHeight_cost hn h _ _).inter
    ((less_cost _ _).union (less_cost _ _)))).compl.enlarge (by omega) (by omega)

private theorem two {T : Set ℝ} :
    ¬ T.Subsingleton ↔ ∃ a ∈ T, ∃ b ∈ T, a < b := by
  constructor
  · intro h
    unfold Set.Subsingleton at h
    push Not at h
    obtain ⟨a,ha,b,hb,hab⟩ := h
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,ha,b,hb,h⟩
    · exact ⟨b,hb,a,ha,h⟩
  · rintro ⟨a,ha,b,hb,hab⟩ hs
    exact hab.ne (hs ha hb)

theorem double_cost (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D)
    (e : Fin n → Fin v) (i j : Fin v) : Cost A v (double s e i j) (F+v+3) (2*D+19) := by
  let a := (Fin.last v).castSucc
  let b := Fin.last (v+1)
  let test (k : Fin (v+1+1)) :=
    readHeight s (rise (rise e)) k ∩ inside i.castSucc.castSucc j.castSucc.castSucc k
  have he : double s e i j = Formula.existsLast (Formula.existsLast
      (test a ∩ (test b ∩ less a b))) := by
    ext z
    simp only [double,windowDouble,mem_ofPred_eq,two,mem_inter_iff,mem_Ioo,Finset.mem_coe,
      Formula.existsLast,test,readHeight,inside,less,a,b,Fin.snoc_castSucc,Fin.snoc_last,snoc_rise]
    constructor
    · rintro ⟨u,hu,t,ht,hut⟩; exact ⟨u,t,hu,ht,hut⟩
    · rintro ⟨u,t,hu,ht,hut⟩; exact ⟨u,hu,t,ht,hut⟩
  have ht (k) : Cost A (v+1+1) (test k) (F+v+3) (D+8) :=
    ((readHeight_cost hn h _ _).inter (inside_cost _ _ _)).enlarge (by omega) (by omega)
  rw [he]
  exact (Formula.existsLast_cost (Formula.existsLast_cost
    ((ht a).inter ((ht b).inter (less_cost _ _))))).enlarge (by omega) (by omega)

end

end SharpLN.Presentation.HeightTest
