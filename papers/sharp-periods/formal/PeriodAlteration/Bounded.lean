module

public import PeriodAlteration.ProjectedRoots

@[expose] public section

/-!
# A vertical power over a monomial base
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Tracking monomial orders at each blowup
-/

section Bounded

variable {n k l : ℕ} {f g : Space n → ℂ}

theorem Bounded.mono (h : Bounded k f) (hle : k ≤ l) : Bounded l f :=
  ⟨h.1,h.2.trans (Nat.cast_le.mpr hle)⟩

theorem Bounded.unit (hf : Regular f 0) (hn : f 0 ≠ 0) : Bounded 0 f :=
  bounded (e := 0) (by simp [Alteration.degree]) hf hn (.of_forall fun _ => by simp)

theorem Bounded.mon (e : Exp n) : Bounded (Alteration.degree e) (Alteration.mon e) :=
  bounded le_rfl (.const 1 0) one_ne_zero (.of_forall fun _ => by simp)

theorem Bounded.axis (i : Fin n) : Bounded 1 (Alteration.axis i) := by
  have h := Bounded.mon (Pi.single i 1)
  have he : Alteration.mon (Pi.single i 1) = Alteration.axis i := funext (mon_single i)
  simpa [he,Alteration.degree,Pi.single_apply] using h

theorem Bounded.mul (h : Bounded k f) (h' : Bounded l g) :
    Bounded (k+l) (fun x => f x * g x) := by
  refine ⟨h.1.mul h'.1,?_⟩
  let L := diagonal_poly n
  have he := analyticOrderAt_mul (h.1.regular.pre (f := diagonal n) (x := 0) L).analytic
    (h'.1.regular.pre (f := diagonal n) (x := 0) L).analytic
  change ord (fun x => f x * g x) = ord f + ord g at he
  rw [he,Nat.cast_add]
  exact add_le_add h.2 h'.2

theorem Bounded.pow (h : Bounded k f) (d : ℕ) : Bounded (k*d) (fun x => f x^d) := by
  induction d with
  | zero => simpa using Bounded.unit (Regular.const (1 : ℂ) (0 : Space n)) one_ne_zero
  | succ d ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem Bounded.cancel_axis {i : Fin n} (h : Bounded k (fun x => x i * g x)) (hg : Regular g 0) :
    0 < k ∧ Bounded (k-1) g := by
  obtain ⟨e,u,hu,hn,he⟩ := (h.1.factors ((axis_poly i).regular 0) hg).2
  have hb : ∀ᶠ x in 𝓝 0, x i * g x = Alteration.mon (Pi.single i 1 + e) x * u x := by
    filter_upwards [he] with t ht
    rw [ht,mon_add,mon_single,mul_assoc]
  have hle := h.degree hu hn hb
  rw [degree_step] at hle
  exact ⟨by omega,bounded (by omega) hu hn he⟩

theorem degree_snoc (e : Exp n) (k : ℕ) : degree (Fin.snoc e k) = degree e + k := by
  simp [degree,Fin.sum_univ_castSucc]

namespace Blow
variable {I : Type} {U : Ultrafilter I} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

def Solved (n : ℕ) (U : Ultrafilter I) (v : I → E) (x : E) (f : E → ℂ) (k : ℕ) :=
  ∃ A : Passage U v x (0 : Space n), Bounded k (fun t => f (A.π t))

variable {v : I → E} {x : E} {p : F} {f g : E → ℂ}

theorem Solved.mono (h : Solved n U v x f k) (hle : k ≤ l) : Solved n U v x f l := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,hA.mono hle⟩

theorem Solved.congr (h : Solved n U v x f k) (he : f =ᶠ[𝓝 x] g) : Solved n U v x g k := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,hA.congr (A.continuous.eventually he)⟩

theorem Solved.unit (h : Solved n U v x f k) (hg : Regular g x) (hn : g x ≠ 0) :
    Solved n U v x (fun t => f t*g t) k := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,hA.mul (Bounded.unit (A.pull hg) (by simpa [A.center] using hn))⟩

theorem solve (A : Passage U v x p) (h : Solved n U A.seq p (fun t => f (A.π t)) k) :
    Solved n U v x f k := by
  obtain ⟨B,hB⟩ := h
  exact ⟨A.comp B,hB⟩

end Blow

end Bounded

/-!
## A vertical power over a monomial base
-/

section Stack

namespace Blow

variable {n k : ℕ} {I : Type} {U : Ultrafilter I} {v : I → Cyl n} {b : ℂ}

theorem stack (h : Tendsto v U (𝓝 (0,b))) {g : Space n → ℂ} (hg : Bounded k g) (d : ℕ) :
    Solved (n+1) U v (0,b) (fun z => g z.1 * z.2^d) (k+d) := by
  let A := Passage.stack h
  have h₁ : Bounded k (fun z => g (A.π z).1) := by
    obtain ⟨e,u,hu,he,hh⟩ := hg.1
    have hreg : Regular (fun z => u (A.π z).1) 0 :=
      A.pull (hu.pre (f := Prod.fst) .fst)
    have he' : degree (Fin.snoc e 0) ≤ k := by simpa [degree_snoc] using hg.degree hu he hh
    refine bounded he' hreg (by simpa [A.center] using he) ?_
    filter_upwards [(continuous_fst.continuousAt.tendsto.comp A.continuous).eventually hh] with t ht
    change g (A.π t).1 = mon e (A.π t).1 * u (A.π t).1 at ht
    rw [ht,mon_snoc,pow_zero,mul_one]
    change mon e ((splitL n t).1+0) * _ = _
    rw [add_zero]
  have h₂ : Bounded d (fun z => (A.π z).2^d) := by
    by_cases hb : b = 0
    · have he' : degree (Fin.snoc (0 : Exp n) d) ≤ d := by rw [degree_snoc]; simp [degree]
      apply ((Bounded.mon _).mono he').congr
      refine .of_forall fun t => ?_
      change mon _ t = ((splitL n t).2+b)^d
      rw [mon_snoc,mon_zero,one_mul,hb,add_zero]
    · exact (Bounded.unit ((A.regular.post PolyMap.snd).pow d)
        (by simpa [A.center] using pow_ne_zero d hb)).mono (Nat.zero_le _)
  exact ⟨A,h₁.mul h₂⟩

end Blow

end Stack

end
end SharpPeriods.Alteration
