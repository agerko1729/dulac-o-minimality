module

public import PeriodGKZ.Step

@[expose] public section

/-!
# Degree increases by at most a factor of three
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes

variable {m d l a : ℕ}

theorem scaling_degree {D : Sys m d l} (h : D.size a) (s : Finset (J m d l)) (k : Axis m l) :
    Small (euler D s k) (1+a) := by
  intro i j
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  · refine totalDegree_finsetSum_le fun u _ => (totalDegree_mul ..).trans ?_
    exact Nat.add_le_add ((totalDegree_mul ..).trans (by rw [totalDegree_C,totalDegree_X])) (h.2 u _ _)
  · split
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (by rw [totalDegree_C]; omega) h.1)
    · simp

namespace Frame

variable {F : Frame m d l} {M : Array m d l} (hM : F.relation M)
  (h : F.small a) (ha : 1 ≤ a)

include hM h ha

theorem size : Small M (2*a) := by
  rcases hM with ⟨i,j,rfl⟩ | ⟨k,rfl⟩ | ⟨b,c,i,j,k,t,_,rfl⟩
  · exact Data.curl_degree h.1 i j
  · exact (scaling_degree h.1 _ _).mono (by omega)
  · rw [two_mul]
    exact (Data.cov_degree h.1 (h.1.2 _) _).sub (Data.cov_degree h.1 (h.1.2 _) _)

theorem step_small {i j : J m d l} (hn : M i j ≠ 0) : (F.step hM hn).small (3*a) := by
  have hs := size hM h ha
  have hh := Small.restore M i j hs
  refine ⟨⟨?_,?_⟩,(h.2.mul hh).mono (by omega)⟩
  · exact (totalDegree_mul ..).trans ((Nat.add_le_add (hs i j) h.1.1).trans (by omega))
  · exact fun k => (((h.1.2 k).mul hh).mono (show a+2*a ≤ 3*a by omega)).trim _

end Frame

end SharpPeriods.GKZ
