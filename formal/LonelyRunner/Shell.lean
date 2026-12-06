import LonelyRunner.Model
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace LonelyRunner

/-- The common arithmetic core of the lower- and upper-half exposed intervals.
The integer u records the Bezout identity p*b = 1 + r*u. -/
theorem shell_index {n r b p u v k : ℤ} {z : ℝ}
    (hr : 0 < r) (hrn : r < n) (hv : 0 < v) (hvn : v < n)
    (hb : n-r ≤ b) (hinv : p*b = 1+r*u)
    (hz : 0 < z) (hz1 : z ≤ 1) (hzb : (b : ℝ)*z < (n-r : ℤ))
    (hband : Band n v (((p : ℝ)-z/n)/r) k) :
    r ∣ v ∧ (v : ℝ)*z ≤ r := by
  let j : ℤ := v*p-r*k
  have ident : j*b-v = r*(v*u-k*b) := by
    dsimp [j]
    linear_combination v * hinv
  have nr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have rr : (0 : ℝ) < r := by exact_mod_cast hr
  have vr : (0 : ℝ) < v := by exact_mod_cast hv
  have vrn : (v : ℝ) < n := by exact_mod_cast hvn
  have rrn : (r : ℝ) < n := by exact_mod_cast hrn
  have e : (r : ℝ) * (n * (v * (((p : ℝ)-z/n)/r) - k)) = n*(j : ℝ)-v*z := by
    dsimp [j]; push_cast; field_simp <;> ring
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp hband).1 rr.le
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp hband).2 rr.le
  rw [e] at lo hi
  have vzpos := mul_pos vr hz
  have vzle := mul_le_mul_of_nonneg_left hz1 vr.le
  have jl : 0 ≤ j := by
    by_contra hj
    have c : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left c nr.le]
  have jh : j ≤ 1 := by
    by_contra hj
    have c : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_left c nr.le]
  rcases (show j=0 ∨ j=1 by omega) with hj | hj
  · rw [hj] at ident lo
    exact ⟨⟨-(v*u-k*b), by linear_combination -ident⟩, by simpa using (show (v : ℝ)*z ≤ r by push_cast at lo; linarith)⟩
  · rw [hj] at ident hi
    have hle : v ≤ b := by
      by_contra h
      have hneg : v*u-k*b < 0 := by
        by_contra h'
        have := mul_nonneg hr.le (show 0 ≤ v*u-k*b by omega)
        omega
      have he := mul_le_mul_of_nonneg_left (show v*u-k*b ≤ -1 by omega) hr.le
      nlinarith
    have c : (v : ℝ)*z ≤ b*z := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hz.le
    push_cast at hi hzb
    linarith

/-- Paper I.1: every retained speed misses the open lower-half test interval. -/
theorem lower_shell {n r b p u v : ℤ} {z : ℝ}
    (hr : 0 < r) (hrn : r < n) (hv : 0 < v) (hvn : v < n) (hne : v ≠ r)
    (hb : n-r ≤ b) (hinv : p*b = 1+r*u)
    (hz : 1/2 < z) (hz1 : z ≤ 1) (hzb : (b : ℝ)*z < (n-r : ℤ)) :
    ∀ k : ℤ, ¬ Band n v (((p : ℝ)-z/n)/r) k := by
  intro k hk
  obtain ⟨⟨a, ha⟩, bound⟩ := shell_index hr hrn hv hvn hb hinv (by linarith) hz1 hzb hk
  have ha2 : 2 ≤ a := by
    by_contra h
    rcases (show a ≤ 0 ∨ a = 1 by omega) with c | c
    · have := mul_nonpos_of_nonneg_of_nonpos hr.le c
      omega
    · subst a; simp_all
  have h2 : 2*r ≤ v := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr ha2)]
  have h2' : 2*(r : ℝ) ≤ v := by exact_mod_cast h2
  have vr : (0 : ℝ) < v := by exact_mod_cast hv
  nlinarith [mul_pos vr (sub_pos.mpr hz)]

/-- Paper II.1: for an upper-half removal the same exclusion starts at z > 0. -/
theorem upper_shell {n r b p u v : ℤ} {z : ℝ}
    (hr : 0 < r) (hrn : r < n) (half : n ≤ 2*r)
    (hv : 0 < v) (hvn : v < n) (hne : v ≠ r)
    (hb : n-r ≤ b) (hinv : p*b = 1+r*u)
    (hz : 0 < z) (hz1 : z ≤ 1) (hzb : (b : ℝ)*z < (n-r : ℤ)) :
    ∀ k : ℤ, ¬ Band n v (((p : ℝ)-z/n)/r) k := by
  intro k hk
  obtain ⟨⟨a, ha⟩, _⟩ := shell_index hr hrn hv hvn hb hinv hz hz1 hzb hk
  rcases le_or_gt a 0 with c | c
  · have := mul_nonpos_of_nonneg_of_nonpos hr.le c
    omega
  · have ha2 : 2 ≤ a := by
      by_contra h
      have : a = 1 := by omega
      simp_all
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr ha2)]

end LonelyRunner
