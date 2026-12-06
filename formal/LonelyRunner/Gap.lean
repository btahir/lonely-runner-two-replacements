import LonelyRunner.Shell

namespace LonelyRunner

/-- On the phase line, bands have radius one and their centres are n apart. -/
private theorem phase_gap {n a b : ℝ} (hn : 2 < n) (hab : a+2 < b) :
    ∃ s, a < s ∧ s < b ∧ ∀ k : ℤ, 1 < |s-n*k| := by
  let j := ⌊(a+1)/n⌋
  have hp : 0 < n := by linarith
  have jl := (le_div_iff₀ hp).mp (Int.floor_le ((a+1)/n))
  have jh := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((a+1)/n))
  change (j : ℝ)*n ≤ a+1 at jl
  change a+1 < ((j : ℝ)+1)*n at jh
  have gap : max a (n*j+1) < min b (n*(j+1)-1) := by
    apply max_lt <;> apply lt_min <;> linarith
  obtain ⟨s, hs, hs'⟩ := exists_between gap
  refine ⟨s, (le_max_left ..).trans_lt hs, hs'.trans_le (min_le_left ..), ?_⟩
  intro k
  have left := (le_max_right ..).trans_lt hs
  have right := hs'.trans_le (min_le_right ..)
  rcases le_or_gt k j with c | c
  · have c' : (k : ℝ) ≤ j := by exact_mod_cast c
    exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_left c' hp.le] : 1 < s-n*k) (le_abs_self _)
  · have c' : (j : ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
    exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_left c' hp.le] : 1 < -(s-n*k)) (neg_le_abs _)

/-- Any time interval longer than a single band contains a time this speed misses. -/
theorem one_speed_gap {n w : ℤ} {a b : ℝ} (hn : 2 < n) (hw : 0 < w)
    (width : 2 < (n : ℝ)*w*(b-a)) :
    ∃ t, a < t ∧ t < b ∧ ∀ k, ¬ Band n w t k := by
  have nr : (2 : ℝ) < n := by exact_mod_cast hn
  have wr : (0 : ℝ) < w := by exact_mod_cast hw
  have prod : (0 : ℝ) < n*w := mul_pos (by linarith) wr
  obtain ⟨s,hl,hh,hk⟩ := phase_gap (a:=(n : ℝ)*w*a) (b:=(n : ℝ)*w*b) nr (by linarith only [width])
  refine ⟨s/(n*w), (lt_div_iff₀ prod).2 (by linarith), (div_lt_iff₀ prod).2 (by linarith), ?_⟩
  intro k
  have eq : (n : ℝ)*(w*(s/(n*w))-k) = s-n*k := by field_simp <;> ring
  simpa [Band,eq] using (not_le.mpr (hk k))

end LonelyRunner
