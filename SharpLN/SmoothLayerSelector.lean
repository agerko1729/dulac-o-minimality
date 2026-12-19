module

public import SharpLN.FlagLayers
public import SharpLN.CutWords

@[expose] public section

/-!
# A single direction for each active set and label

The last direction uses only the unordered active
set and the assigned weak signs of the newest cuts.
It is independent of the path to the current face.
-/

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Degree Ordinary

noncomputable section

set_option autoImplicit false

variable {m k q D n : ℕ} {b η : ℝ} {p : Piece m k} {ι : Type} [DecidableEq ι]
    (c : Presentation q b η D p) (P : Patch m D) (C : ℕ → Finset (E k))
    (f : ι → Pol m) (age : ι → ℕ)

def Selector (d : Finset ι → Finset ι → E k) : Prop :=
  ∀ n < k, ∀ u : Word age (n+1), ∀ x ∈ P.source, x ∈ u.closed (values f) →
    u.ray d (Fin.last n) ∈ C n ∧ separated c P C f n (u.active (n+1)) x (u.ray d (Fin.last n))

variable {c P C f age}

theorem Layers.selector (h : Layers c P C f age (P.source ∩ (Word.root age).closed (values f)) k) :
    ∃ d, Selector c P C f age d := by
  let K := P.source ∩ (Word.root age).closed (values f)
  have ht (A N : Finset ι) : ∃ v, ∀ n < k, A.card = n+1 → (∀ i ∈ A, age i ≤ n) →
      v ∈ C n ∧ ∀ x ∈ K, (∀ i ∈ A, MvPolynomial.eval x (f i) = 0) →
        (∀ i, age i = n+1 → if i ∈ N then MvPolynomial.eval x (f i) ≤ 0
          else 0 ≤ MvPolynomial.eval x (f i)) → separated c P C f n A x v := by
    by_cases he : ∃ n < k, A.card = n+1 ∧ ∀ i ∈ A, age i ≤ n
    · obtain ⟨n,hn,hc,ha⟩ := he
      obtain ⟨v,hv,hv'⟩ := h n hn A hc ha N
      refine ⟨v,fun j _ hj _ => ?_⟩
      have : j = n := by omega
      subst j
      exact ⟨hv,hv'⟩
    · exact ⟨0,fun n hn hc ha => (he ⟨n,hn,hc,ha⟩).elim⟩
  choose d hd using ht
  refine ⟨d,fun n hn u x hx he => ?_⟩
  let A := u.active (n+1)
  let N := u.labels (n+1)
  have ha (i) (hi : i ∈ A) : age i ≤ n := by
    obtain ⟨j,hj,rfl⟩ := (u.mem_active _ _).mp hi
    exact (u.born j).trans (by omega)
  obtain ⟨hv,hv'⟩ := hd A N n hn (u.active_card _ le_rfl) ha
  refine ⟨hv,hv' x ⟨hx,u.to_root _ he⟩ ((u.cuts_zero _ x).mp he.1) ?_⟩
  intro i hi
  have hi' : i ∉ u.active (n+1) := fun hh => by have := ha i hh; omega
  have hN : i ∈ N ↔ i ∈ u.neg := by simp [N,Word.labels,hi,hi']
  have h' := he.2 i hi.le
  by_cases hj : i ∈ u.neg <;> simpa [Word.signed,hN,hj,values] using h'

end
end SharpLN.SmoothSA.Flags
