import LonelyRunner.LowerClassification
import LonelyRunner.Value
import LonelyRunner.PrimeWindow
import LonelyRunner.UpperCheck

namespace LonelyRunner

/-- The finite speed set in the paper. -/
def speeds (n r s x y : ℤ) : Finset ℤ :=
  insert x (insert y (((Finset.Ioo 0 n).erase r).erase s))

private theorem speeds_nonempty (n r s x y : ℤ) : (speeds n r s x y).Nonempty :=
  ⟨x,Finset.mem_insert_self ..⟩

/-- The loneliness of the modified set, with the closest runner measured at each
real time and the supremum taken over one lap. -/
noncomputable def loneliness (n r s x y : ℤ) : ℝ :=
  value (speeds n r s x y) (speeds_nonempty ..)

theorem mem_speeds {n r s x y v : ℤ} : v ∈ speeds n r s x y ↔ Modified n r s x y v := by
  simp only [speeds,Finset.mem_insert,Finset.mem_erase,Finset.mem_Ioo,Modified]
  tauto

theorem loneliness_le_iff {n r s x y : ℤ} (hn : 0<n) :
    loneliness n r s x y ≤ 1/(n : ℝ) ↔ Covered n (Modified n r s x y) := by
  simpa only [loneliness,value_le_iff_covered _ hn,Covered,mem_speeds]

theorem loneliness_of_tight {n r s x y : ℤ} (hn : 0<n) (h : Tight n (Modified n r s x y)) :
    loneliness n r s x y = 1/(n : ℝ) := by
  apply tight_value _ hn
  simpa only [Tight,Covered,mem_speeds] using h

/-- Part I in the notation of the paper. Every other lower-half replacement
has loneliness strictly greater than the threshold. -/
theorem lower_half_value {n r s x y : ℕ} (hn : 5≤n) (hr : 0<r) (rs : r<s)
    (sn : s<n) (half : 2*r<n) (hx : n≤x) (xy : x<y) :
    (loneliness n r s x y ≤ 1/(n : ℝ) ↔ Exceptional n r s x y) ∧
    (loneliness n r s x y = 1/(n : ℝ) ↔ Exceptional n r s x y) := by
  have np : 0<(n : ℤ) := by omega
  have h := (loneliness_le_iff (r:=(r : ℤ)) (s:=(s : ℤ)) (x:=(x : ℤ)) (y:=(y : ℤ)) np).trans
    (lower_half_classification hn hr rs sn half hx xy)
  push_cast at h
  exact ⟨h,fun H => h.mp H.le,fun E => by simpa using loneliness_of_tight np (exceptional_tight E)⟩

end LonelyRunner
