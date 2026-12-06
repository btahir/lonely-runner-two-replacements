import LonelyRunner.Endpoints
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.Interval

namespace LonelyRunner

/-- The interval of candidate band indices and both endpoint inequalities use
exact arithmetic. The upper endpoint is the smaller of the two paper bounds. -/
def endpointAccepts (n r m y b : ℤ) : Bool :=
  let H : ℚ := min (((n-r : ℤ) : ℚ)/b) (((n-1 : ℤ) : ℚ)/m)
  let inds := Finset.Icc (max 1 (-((m*r-y)/(m*n)))) ((y+m*r)/(m*n))
  decide (∃ j ∈ inds, (j*b-y)%r=0 ∧ |n*j*m-y|≤m*r ∧ |(n : ℚ)*j-y*H|≤r)

/-- Every coprime test residue for a covered pair passes the finite endpoint
check. A false result at one residue proves noncoverage at a real time. -/
theorem endpointAccepts_of_covered {n r q m y b : ℤ} (hn : 4<n) (hr : 0<r)
    (rn : r<n) (half : n≤2*r) (hm : 2≤m) (hy : 0<y) (minimal : r ∣ y → m*r<y)
    (bl : n-r≤b) (bn : b<n) (bm : b<m*(n-r)) (unit : IsCoprime b r)
    (cov : Covered n (Modified n r q (m*r) y)) :
    endpointAccepts n r m y b=true := by
  obtain ⟨p,u,eq⟩ := unit
  have inv : p*b=1+r*(-u) := by linear_combination eq
  have br : (0 : ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have mr : (0 : ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have nr : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let H : ℚ := min (((n-r : ℤ) : ℚ)/b) (((n-1 : ℤ) : ℚ)/m)
  have eqH : (H : ℝ)=min (((n : ℝ)-r)/b) (((n : ℝ)-1)/m) := by
    dsimp [H]; push_cast; rfl
  have span : 1/(m : ℝ)<H := by
    rw [eqH,lt_min_iff]; constructor
    · apply (div_lt_div_iff₀ mr br).2; simpa [mul_comm] using
        (show (b : ℝ)<m*(n-r) by exact_mod_cast bm)
    · apply (div_lt_div_iff_of_pos_right mr).2; exact_mod_cast (show (1 : ℤ)<n-1 by omega)
  have stop : (m : ℝ)*H≤n-1 := by
    have h := min_le_right (((n : ℝ)-r)/b) (((n : ℝ)-1)/m)
    rw [← eqH,le_div_iff₀ mr] at h; linarith only [h]
  have base : (b : ℝ)*H≤(n-r : ℤ) := by
    have h := min_le_left (((n : ℝ)-r)/b) (((n : ℝ)-1)/m)
    rw [← eqH,le_div_iff₀ br] at h; push_cast; linarith only [h]
  have one : (H : ℝ)≤1 := by
    rw [eqH]; apply (min_le_left _ _).trans
    apply (div_le_iff₀ br).2
    simpa using (show (n : ℝ)-r≤b by exact_mod_cast bl)
  obtain ⟨j,dvd,left,right⟩ := upper_endpoint_test (L:=1/(m : ℝ)) (H:=(H : ℝ))
    (by omega) hr rn half (by omega) hy bl inv span (by simp [mr.ne']) stop one base cov
  have low := mul_le_mul_of_nonneg_right (abs_le.mp left).1 mr.le
  have high := mul_le_mul_of_nonneg_right (abs_le.mp left).2 mr.le
  have cancel : (y : ℝ)*(1/m)*m=y := by field_simp
  have bd : |n*j*m-y|≤m*r := by
    have bds : -((m : ℝ)*r)≤n*j*m-y ∧ (n : ℝ)*j*m-y≤m*r := by
      constructor <;> linarith only [low,high,cancel]
    exact abs_le.mpr (by exact_mod_cast bds)
  have bounds := abs_le.mp bd
  have jp : 0<j := by
    by_cases z : j=0
    · rw [z,zero_mul,zero_sub] at dvd
      have h := minimal (dvd_neg.mp dvd)
      rw [z,mul_zero,zero_mul,zero_sub,abs_neg,abs_of_pos hy] at bd
      omega
    by_contra! h
    have neg : j≤-1 := by omega
    have h' := mul_le_mul_of_nonneg_left neg (show 0≤n by omega)
    have h'' := mul_le_mul_of_nonneg_right h' (show 0≤m by omega)
    nlinarith only [h'',bounds.1,hy,mul_lt_mul_of_pos_right rn (show 0<m by omega)]
  have mn := mul_pos (show 0<m by omega) (show 0<n by omega)
  unfold endpointAccepts
  apply decide_eq_true
  refine ⟨j,Finset.mem_Icc.mpr ⟨max_le (by omega) ?_,?_⟩,Int.emod_eq_zero_of_dvd dvd,bd,?_⟩
  · have h : -j≤(m*r-y)/(m*n) := (Int.le_ediv_iff_mul_le mn).2 (by nlinarith only [bounds.1])
    omega
  · exact (Int.le_ediv_iff_mul_le mn).2 (by nlinarith only [bounds.2])
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast; rwa [eqH] at right

end LonelyRunner
