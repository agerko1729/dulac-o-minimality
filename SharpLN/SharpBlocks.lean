module

public import SharpLN.TestFamilies
public import SharpLN.BoundaryFamilies
public import SharpLN.ArityCosts

@[expose] public section

/-!
# Uniform costs over an open base (§9.3)

All degree bounds for individual pieces use a base
independent of the number of inputs. The latter enters
only the bound on the size of the stack.
-/

namespace SharpLN.Presentation.Arity

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {R : Blocks} {A : Assignment} {H U V : ℕ → ℕ}

/-- A common majorant for the four conversions used in
the arity induction. No decomposition is postulated. -/
structure Control (A : Assignment) (R : Blocks) (H U V : ℕ → ℕ) : Prop where
  mono : Monotone H
  arity : ∀ n X F D, Cost A n X F D → n ≤ F
  definable : ∀ n X F D, Cost A n X F D → Definable X
  unary : ∀ X (F D : ℕ), Cost A 1 X F D → b₀ X ≤ (↑((D+2)^H F) : ℕ∞)
  present : ∀ n X F D, Cost A n X F D → definableTable R n X (H F) ((D+2)^H F)
  retain : ∀ n X F D, 0 < D → definableTable R n X F D → Cost A n X F D
  selectF : ∀ F, selectionFormat U F ≤ H F
  selectE : ∀ F, selectionExponent V F ≤ H F
  covers : CoverBounds (sources R) compress U V

variable {n N f b y : ℕ} {X : Fin N → Set (RealSpace (n+1))} {B : Set (RealSpace n)}
variable {s : Fin N → RealSpace n → Finset ℝ}

theorem convert_power (hb : 2 ≤ b) (h : Monotone H) {e : ℕ} (he : e ≤ H f) :
    (b^f+2)^e ≤ b^grow H f :=
  (Nat.pow_le_pow_left (show b^f+2 ≤ b^f+4 by omega) e).trans
    (expand_power hb (he.trans (h (Nat.le_succ f))))

theorem Control.to_table (h : Control A R H U V) (hb : 2 ≤ b) {T : Set (RealSpace n)}
    (hx : Cost A n T f (b^f)) : definableTable R n T (grow H f) (b^grow H f) := by
  obtain ⟨hd,ht⟩ := h.present _ _ _ _ hx
  exact ⟨hd,table_mono ht ((h.mono (Nat.le_succ _)).trans (grow_query H f))
    (convert_power hb h.mono le_rfl)⟩

theorem Control.from_wall (h : Control A R H U V) (hb : 2 ≤ b) {T : Set (RealSpace n)}
    (hx : definableTable R n T (selectionFormat U f) ((b^f+2)^selectionExponent V f)) :
    Cost A n T (grow H f) (b^grow H f) :=
  (h.retain _ _ _ _ (by positivity) hx).enlarge
    ((h.selectF f).trans ((h.mono (Nat.le_succ f)).trans (grow_query H f)))
    (convert_power hb h.mono (h.selectE f))

theorem Control.open_block (h : Control A R H U V)
    (hb : 2 ≤ b) (hy : 2 ≤ y) (hN : 0 < N) (hcnt : N ≤ y^f)
    (hc : IsConnected B) (hr : WallRegularity B s (labels X))
    (hs : ∀ j x, (s j x).card ≤ y^f ∧ fiber (withZero (X j)) x = (s j x : Set ℝ))
    (hB : Cost A n B f (b^f)) (hW : ∀ j, Cost A (n+1) (withZero (X j)) f (b^f)) :
    ∃ m ≤ y^iter H f 4, ∃ P : VerticalBlock X B m,
      ∀ j, Cost A (n+1) (P.part j) (iter H f 4) (b^iter H f 4) := by
  let a := grow H f
  let c := grow H a
  let d := grow H c
  let e := grow H d
  have ha := grow_large H f
  have hp := expand_linear H hb f
  have hn := h.arity _ _ _ _ (hW ⟨0,hN⟩)
  have hwt (j) : definableTable R (n+1) (onBase B (withZero (X j))) c (b^c) := by
    have hw : Cost A (n+1) (onBase B (withZero (X j))) a (b^a) :=
      (hB.last.inter (hW j)).enlarge (by unfold a; omega) (by unfold a; omega)
    exact h.to_table hb hw
  obtain ⟨k,hk,g,ho,he,hw,hl⟩ := ordered_walls h.covers hc
    (fun j => withZero (X j)) (range (labels X)) (fun j => ⟨(j,false,false),rfl⟩)
    hwt (restrictFamily B s) (fun j x => (hs j x.val).2) (fun j x => (hs j x.val).1)
    hr.bounded hr.pairs hr.labels
  have hd : f ≤ d := (grow_le H f).trans ((grow_le H a).trans (grow_le H c))
  have hge : n+1 ≤ d := hn.trans hd
  obtain ⟨P,hP⟩ := labeled_block hN hc.1 ho (fun i => (hw i).1) he hl hge
    (hB.enlarge hd (power_le hb hd)) (fun i => h.from_wall hb (hw i).2)
  have ht : k ≤ y^d*y^d := hk.trans (Nat.mul_le_mul (hcnt.trans (power_le hy hd)) (power_le hy hd))
  have hm : 2*k+1 ≤ y^e := by
    have hh := expand_product H hy d
    unfold e
    omega
  have hfmt := grow_large H d
  have hdeg := expand_linear H hb d
  have hp' (i) : Cost A (n+1) (P.part i) e (b^e) :=
    (hP i).enlarge (by unfold e; omega) (by unfold e; omega)
  exact ⟨_,hm,P,hp'⟩

end

end SharpLN.Presentation.Arity
