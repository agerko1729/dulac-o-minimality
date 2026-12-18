module

public import SharpLN.LegalExtension
public import SharpLN.OriginalCost

/-!
# The recursive integer formats in (18) and (19)

At length zero a function costs the ceiling of its modulus.
At positive length each radius and function carries its own
integer format. The chain contribution can be rounded separately
before adding the output polynomial. Either reading of the
rounding convention in §2.2 gives the sharp graph cost of §6.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.RecursiveFormat

open SharpLN.Polynomial (norm₁)
open OriginalCost (Family)

noncomputable section

/-- The conventions agree on which functions are log-Noetherian.
Separate rounding and requiring a nonempty chain can raise a
particular presentation's charge. -/
structure Convention where
  roundChain : Bool
  nonempty : Bool

def joint : Convention := ⟨false,false⟩
def separate : Convention := ⟨true,true⟩

variable {n N c k : ℕ} {B : Cell n} {F : Fiber n} {δ : ℝ} {f : Space n → ℂ} {s : Convention}

def chainCost (s : Convention) (u : ℝ) : ℝ := if s.roundChain then ⌈u⌉₊ else u

theorem le_chainCost (s : Convention) (u : ℝ) : u ≤ chainCost s u := by
  unfold chainCost
  split
  · exact Nat.le_ceil _
  · exact le_rfl

def output (s : Convention) (B : Cell n) (c : ℕ) (f : Space n → ℂ) (k : ℕ) : Prop :=
  if n = 0 then ∀ z ∈ B.domain, ⌈‖f z‖⌉₊ ≤ k
  else ∃ (N : ℕ) (G : Family B N) (p : MvPolynomial (Fin N) ℂ),
    (s.nonempty = true → 0 < N) ∧
    (∀ z ∈ B.domain, f z = MvPolynomial.eval (G.value z) p) ∧
    ⌈chainCost s (c + G.weight) + p.totalDegree + norm₁ p⌉₊ ≤ k

def radii (s : Convention) (F : Fiber n) (B : Cell n) (c k : ℕ) : Prop := match F with
  | .point => True
  | .disc r => output s B c (fun _ => r) k
  | .punctured r => output s B c r k
  | .annulus l r => ∃ i j, output s B c l i ∧ output s B c r j ∧ i+j ≤ k

def cell (s : Convention) : {n : ℕ} → Cell n → ℕ → Prop
  | _, .nil, k => 1 ≤ k
  | _, .snoc B F, k =>
    (∀ z ∈ B.domain, F.orderedAt z) ∧
    ∃ c u, cell s B c ∧ radii s F B c u ∧ 1+c+u ≤ k

def function (s : Convention) (B : Cell n) (f : Space n → ℂ) (t : ℕ) : Prop :=
  ∃ c, cell s B c ∧ output s B c f t

def minimum (s : Convention) (B : Cell n) (f : Space n → ℂ) : ℕ := sInf {t | function s B f t}

def charge (s : Convention) (B : Cell n) (δ : ℝ) (f : Space n → ℂ) : ℕ :=
  ⌈(minimum s (B.extend δ) f : ℝ) + 1/(1-δ)⌉₊

theorem output_budget (h : output s B c f k) (hb : B.budget c) : FunctionBudget B c f k := by
  by_cases hn : n = 0
  · rw [output,ite_eq_left hn] at h
    rw [FunctionBudget,ite_eq_left hn]
    exact fun z hz => Nat.ceil_le.mp (h z hz)
  rw [output,ite_eq_right hn] at h
  obtain ⟨N,G,p,_,he,hk⟩ := h
  apply FunctionBudget.of_within G.value G.rule G.supBound G.sup_nonneg hb G.bounded G.analytic G.eqn hn p he
  change c + G.weight + p.totalDegree + norm₁ p ≤ (k : ℝ)
  exact (add_le_add_left (add_le_add_left (le_chainCost s _) _) _).trans (Nat.ceil_le.mp hk)

theorem radii_budget (h : radii s F B c k) (hb : B.budget c) : F.budget B c k := by
  cases F with
  | point => exact trivial
  | disc | punctured => exact output_budget h hb
  | annulus =>
    obtain ⟨i,j,hi,hj,hk⟩ := h
    exact ⟨i,j,output_budget hi hb,output_budget hj hb,hk⟩

theorem cell_budget (h : cell s B c) : B.budget c := by
  induction B generalizing c with
  | nil => exact h
  | snoc B F ih =>
    obtain ⟨ho,u,v,hu,hv,hk⟩ := h
    exact ⟨ho,u,v,ih hu,radii_budget hv (ih hu),hk⟩

theorem output_joint (h : FunctionBudget B c f k) : output joint B c f k := by
  by_cases hn : n = 0
  · rw [output,ite_eq_left hn]
    rw [FunctionBudget,ite_eq_left hn] at h
    exact fun z hz => Nat.ceil_le.mpr (h z hz)
  rw [output,ite_eq_right hn]
  rw [FunctionBudget,ite_eq_right hn] at h
  obtain ⟨N,G,p,he,hk⟩ := h
  exact ⟨N,Family.ofChain G,p,by simp [joint],he,Nat.ceil_le.mpr hk⟩

theorem radii_joint (h : F.budget B c k) : radii joint F B c k := by
  cases F with
  | point => exact trivial
  | disc | punctured => exact output_joint h
  | annulus =>
    obtain ⟨i,j,hi,hj,hk⟩ := h
    exact ⟨i,j,output_joint hi,output_joint hj,hk⟩

theorem cell_joint (h : B.budget c) : cell joint B c := by
  induction B generalizing c with
  | nil => exact h
  | snoc B F ih =>
    obtain ⟨ho,u,v,hu,hv,hk⟩ := h
    exact ⟨ho,u,v,ih hu,radii_joint hv,hk⟩

theorem output_exists (h : Representable B f) (s : Convention) (u : ℕ) : ∃ t, output s B u f t := by
  by_cases hn : n = 0
  · subst n
    exact ⟨⌈‖f 0‖⌉₊,fun z _ => by rw [show z = 0 from Subsingleton.elim _ _]⟩
  obtain ⟨N,hN,G,p,he⟩ := h
  refine ⟨⌈chainCost s (u+G.weight)+p.totalDegree+norm₁ p⌉₊,?_⟩
  rw [output,ite_eq_right hn]
  exact ⟨N,Family.ofChain G,p,fun _ => hN,he,le_rfl⟩

theorem radii_exists (h : F.radiiLN B) (s : Convention) (u : ℕ) : ∃ t, radii s F B u t := by
  cases F with
  | point => exact ⟨0,trivial⟩
  | disc | punctured => exact output_exists h s u
  | annulus =>
    obtain ⟨i,hi⟩ := output_exists h.1 s u
    obtain ⟨j,hj⟩ := output_exists h.2 s u
    exact ⟨i+j,i,j,hi,hj,le_rfl⟩

theorem cell_exists (h : B.budget c) (s : Convention) : ∃ t, cell s B t := by
  induction B generalizing c with
  | nil => exact ⟨1,le_rfl⟩
  | snoc B F ih =>
    obtain ⟨ho,u,v,hu,hv,_⟩ := h
    obtain ⟨i,hi⟩ := ih hu
    obtain ⟨j,hj⟩ := radii_exists ((Fiber.radiiLN_iff u).mpr ⟨v,hv⟩) s i
    exact ⟨1+i+j,ho,i,j,hi,hj,le_rfl⟩

theorem minimum_le (h : function s B f k) : minimum s B f ≤ k := Nat.sInf_le h

theorem minimum_mem (hb : B.budget c) (hf : Representable B f) (s : Convention) :
    function s B f (minimum s B f) := by
  obtain ⟨u,hu⟩ := cell_exists hb s
  obtain ⟨v,hv⟩ := output_exists hf s u
  exact Nat.sInf_mem (s := {t | function s B f t}) ⟨v,u,hu,hv⟩

theorem at_charge (h : LegalGraph B δ f) (s : Convention) : GraphBudget B δ f (charge s B δ f) := by
  obtain ⟨ho,u,hu⟩ := (Cell.admissibleExtension_iff h.pos h.lt.le).mp h.admissible
  obtain ⟨v,hv,ht⟩ := minimum_mem hu h.value s
  exact ⟨h.pos,h.lt,ho,h.real,h.image,v,_,cell_budget hv,output_budget ht (cell_budget hv),Nat.le_ceil _⟩

theorem budget_iff :
    GraphBudget B δ f k ↔ LegalGraph B δ f ∧ charge joint B δ f ≤ k := by
  constructor
  · intro hg
    refine ⟨legalGraph_iff.mpr ⟨k,hg⟩,?_⟩
    obtain ⟨_,_,_,_,_,u,v,hu,hv,hk⟩ := hg
    have hm := minimum_le (show function joint (B.extend δ) f v from ⟨u,cell_joint hu,output_joint hv⟩)
    exact Nat.ceil_le.mpr ((add_le_add_left (Nat.cast_le.mpr hm) _).trans hk)
  · rintro ⟨hg,hk⟩
    obtain ⟨hp,hq,ho,hr,hf,u,v,hu,hv,ht⟩ := at_charge hg joint
    exact ⟨hp,hq,ho,hr,hf,u,v,hu,hv,ht.trans (Nat.cast_le.mpr hk)⟩

end

end SharpLN.LN.RecursiveFormat
