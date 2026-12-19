module

public import SharpPfaffian.Geometry.LiftedStrata
public import SharpPfaffian.Geometry.Budget

@[expose] public section

/-!
# Walls whose format is independent of the source estimate

Compactly exhausting a stratum uses the source estimate at
just one format, the format of the stratum. Keep this argument
explicit so that effective bounds may be iterated.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set Presentation.CompactInduction

set_option autoImplicit false

noncomputable section

variable {E U V : ℕ → ℕ} {R : Blocks}

/-- The extra costs of selecting components and removing the
frontier are absorbed by two products of exponents. -/
def envelopePower (p e : ℕ) :=
  let t := (p+2)*(e+1)+1
  p+((t+2)*(e+2)+1)+3

theorem envelopePower_primrec : Primrec₂ envelopePower := by
  have pt : Primrec (fun a : ℕ × ℕ => (a.1+2)*(a.2+1)+1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 2)) (Primrec.succ.comp .snd))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp .fst (Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp pt (.const 2)) (Primrec.nat_add.comp .snd (.const 2))))) (.const 3)

theorem envelopePower_mono {p p' e e' : ℕ} (hp : p ≤ p') (he : e ≤ e') :
    envelopePower p e ≤ envelopePower p' e' := by
  dsimp [envelopePower]
  gcongr

def envelopeFormat (U : ℕ → ℕ) (F : ℕ) := F+U F

def envelopeExponent (E U V : ℕ → ℕ) (F : ℕ) :=
  envelopePower (padded id F * V F) (E (U F))

theorem envelopeFormat_primrec (pu : Primrec U) : Primrec (envelopeFormat U) :=
  Primrec.nat_add.comp .id pu

theorem envelopeFormat_mono (hu : Monotone U) : Monotone (envelopeFormat U) :=
  fun _ _ h => Nat.add_le_add h (hu h)

theorem envelopeExponent_primrec (pe : Primrec E) (pu : Primrec U) (pv : Primrec V) :
    Primrec (envelopeExponent E U V) :=
  envelopePower_primrec.comp (Primrec.nat_mul.comp (padded_primrec .id) pv) (pe.comp pu)

theorem envelopeExponent_mono (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    Monotone (envelopeExponent E U V) :=
  fun _ _ h => envelopePower_mono (Nat.mul_le_mul (padded_mono monotone_id h) (hv h)) (he (hu h))

private theorem two_terms {b a c k : ℕ} (hb : 2 ≤ b) (ha : a ≤ b^k) (hc : c ≤ b^k) :
    a+c ≤ b^(k+1) := by
  rw [pow_succ]
  have := Nat.mul_le_mul_left (b^k) hb
  omega

private theorem two_add {b a c k : ℕ} (hb : 2 ≤ b) (ha : a ≤ b^k) (hc : c ≤ b^k) :
    a+c+2 ≤ b^(k+2) :=
  two_terms hb (two_terms hb ha hc) (hb.trans ((pow_one b).symm.le.trans (Arity.power_le hb (by omega))))

theorem primitive_degree (E U V : ℕ → ℕ) (F D : ℕ) :
    D*termWallsDegree E U V F D+1 ≤ (D+2)^envelopeExponent E U V F := by
  let b := D+2
  let p := padded id F * V F
  let e := E (U F)
  let t := (p+2)*(e+1)+1
  let q := (t+2)*(e+2)+1
  let d := stratumDegree V F D
  let a := fullDegree E (U F) (d+d)
  have hb : 2 ≤ b := by unfold b; omega
  have hon (i : ℕ) : 1 ≤ b^i := Nat.one_le_pow _ _ (by omega)
  have hd : d ≤ b^p := by
    have hp := padding id F D
    unfold p; rw [pow_mul]
    exact Nat.pow_le_pow_left (by unfold b; omega) _
  have ha : a ≤ b^t := by
    have hh := two_add hb hd hd
    have hu : (d+d+2)^e*(d+d+1) ≤ b^((p+2)*(e+1)) := by
      rw [pow_mul,pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hh _) (by omega)
    exact two_terms hb hu (hon _)
  have ht : p ≤ t := by
    have := Nat.le_mul_of_pos_right (p+2) (show 0 < e+1 by omega)
    unfold t; omega
  have hq : patchDegree E (U F) d ≤ b^q := by
    have hu := two_add hb ha (hd.trans (Arity.power_le hb ht))
    have hv : (a+d+2)^(e+2) ≤ b^((t+2)*(e+2)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hu _
    have hw : t ≤ (t+2)*(e+2) := (Nat.le_add_right t 2).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact two_terms hb (ha.trans (Arity.power_le hb hw)) hv
  have hr : termWallsDegree E U V F D ≤ b^(p+q+1) :=
    two_terms hb ((Nat.mul_le_mul hd hq).trans_eq (pow_add _ _ _).symm) (hon _)
  have hf := Nat.mul_le_mul (show D ≤ b by unfold b; omega) hr
  rw [← pow_succ'] at hf
  exact two_terms hb hf (hon _)

theorem LiftedStrata.walls (h : LiftedStrata R U V) (src : SourceEstimate R E) :
    PrimitiveWalls R (envelopeFormat U) (envelopeExponent E U V) := by
  intro n F D K hK
  obtain ⟨W⟩ := h.primitive src hK
  let X := W.mono subset_rfl le_rfl (primitive_degree E U V F D)
  exact ⟨X.W,X.Z,⟨X.covers,X.boundW,X.boundZ,X.costW,X.costZ,X.nullW,X.nullZ⟩,X.persist⟩

end
end SharpLN.Triangular
