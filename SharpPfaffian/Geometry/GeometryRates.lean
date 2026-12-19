module

public import SharpPfaffian.Geometry.Rate
public import SharpPfaffian.Geometry.Data
public import SharpPfaffian.Geometry.ScalarCharges

@[expose] public section

/-!
# Dependence of the geometric estimates on the base rate

The formats for the successive crossings, distances, graph
tables and smooth restrictions are fixed ahead of all base
component queries. Every exponent thus admits a uniform
primitive recursive bound with one base query.
-/

namespace SharpLN.Triangular.Controlled

open Presentation

set_option autoImplicit false

variable {r : Rate} {u q v : ℕ → ℕ}

theorem index : Controlled (fun _ F => F) := .fixed .id monotone_id

theorem source (hr : Controlled r) (pu : Primrec u) (pq : Primrec q)
    (hu : Monotone u) (hq : Monotone q) :
    Controlled (fun h => atSource (relativePower u q (r h))) := by
  let t := fun F => ((Triangular.padded u)^[F]) F
  have pt : Primrec t := Primrec.nat_iterate .id .id ((padded_primrec pu).comp₂ .right)
  have mt : Monotone t := by
    intro F G h
    have hs : Monotone (fun j => ((Triangular.padded u)^[j]) G) := monotone_nat_of_le_succ fun j => by
      rw [Function.iterate_succ_apply']; exact le_padded _ _
    exact ((padded_mono hu).iterate F h).trans (hs h)
  let g := relativePower u q (fun _ => 0)
  have hc : Controlled (fun _ => g) :=
    .fixed (relativePower_primrec pu pq (.const 0)) (relativePower_mono hu hq monotone_const)
  have he : (fun h F => g F * (r h (t F)+1)) = (fun h => relativePower u q (r h)) := by
    funext h F
    simp only [g,relativePower,ExpCrossing.exponent,Nat.zero_add,mul_one,t]
  have hp := hc.mul ((hr.shift pt mt).add (const 1))
  rw [he] at hp
  exact (fixed startDegree_primrec startDegree_mono).mul (hp.shift startFormat_primrec startFormat_mono)

theorem envelope (hr : Controlled r) (pu : Primrec u) (pq : Primrec q)
    (hu : Monotone u) (hq : Monotone q) :
    Controlled (fun h => envelopeExponent (r h) u q) :=
  binary envelopePower_primrec (fun _ _ _ _ hx hy => envelopePower_mono hx hy)
    (index.padded.mul (fixed pq hq)) (hr.shift pu hu)

theorem table (hr : Controlled r) : Controlled (fun h => tableExponent (r h)) := by
  have hc : Controlled (fun h => atomExponent (r h)) :=
    (((const 11).mul index).add (const 13)).mul
      ((hr.shift (Primrec.nat_add.comp .id .id) (fun _ _ hi => Nat.add_le_add hi hi)).add (const 2))
  exact (index.padded.mul (hc.shift (padded_primrec .id) (padded_mono monotone_id))).add (const 1)

theorem input (hr : Controlled r) (pu : Primrec u) (pq : Primrec q)
    (hu : Monotone u) (hq : Monotone q) :
    Controlled (fun h => inputExponent (r h) u q) :=
  (fixed pq hq).padded.mul ((hr.table.shift (padded_primrec pu) (padded_mono hu)).add (const 1))

theorem scalar (hr : Controlled r) (pu : Primrec u) (pq : Primrec q) (pv : Primrec v)
    (hu : Monotone u) (hq : Monotone q) (hv : Monotone v) :
    Controlled (fun h => scalarExponent u q v (r h)) := by
  have pe := smoothFormat_primrec pu
  have me := smoothFormat_mono hu
  have a := (fixed (smoothExponent_primrec pq) (smoothExponent_mono hq)).add (const 2)
  have b := (((const 3).mul hr).padded).shift pe me
  have c := (hr.shift (padded_primrec pv) (padded_mono hv)).shift pe me
  exact ((a.mul b).add (const 2)).mul c

theorem data {d w s : ℕ → ℕ}
    (pu : Primrec u) (pq : Primrec q) (pv : Primrec v) (pd : Primrec d) (pw : Primrec w) (ps : Primrec s)
    (mu : Monotone u) (mq : Monotone q) (mv : Monotone v) (md : Monotone d)
    (mw : Monotone w) (ms : Monotone s) :
    Controlled (dataExponent u q v d w s) := by
  have h := ((const 2).mul query).source pu pq mu mq
  exact (h.add (h.envelope (wallFormat_primrec pu) (wallExponent_primrec pq)
    (wallFormat_mono mu) (wallExponent_mono mq))).add ((h.input pv pd mv md).add (h.input pw ps mw ms))

end SharpLN.Triangular.Controlled
