import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace LonelyRunner

/-- The closed band of a speed, with integer centre k and radius 1/n in phase. -/
def Band (n v : ℤ) (t : ℝ) (k : ℤ) : Prop :=
  |(n : ℝ) * (v * t - k)| ≤ 1

/-- At every time, some moving runner is within 1/n of the stationary observer. -/
def Covered (n : ℤ) (speeds : ℤ → Prop) : Prop :=
  ∀ t : ℝ, ∃ v, speeds v ∧ ∃ k, Band n v t k

/-- The upper bound is attained at a common time. Used with positive n and finite speeds. -/
def Tight (n : ℤ) (speeds : ℤ → Prop) : Prop :=
  Covered n speeds ∧ ∃ t : ℝ, ∀ v, speeds v → ∀ k : ℤ, 1 ≤ |(n : ℝ) * (v * t - k)|

/-- Delete r and s from the consecutive speeds and adjoin x and y. -/
def Modified (n r s x y v : ℤ) : Prop :=
  (0 < v ∧ v < n ∧ v ≠ r ∧ v ≠ s) ∨ v = x ∨ v = y

theorem band_shift (n v k a : ℤ) (t : ℝ) :
    Band n v (t + a) (k + v*a) ↔ Band n v t k := by
  unfold Band
  push_cast
  ring_nf

theorem covered_iff_one_lap (n : ℤ) (S : ℤ → Prop) :
    Covered n S ↔ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ v, S v ∧ ∃ k, Band n v t k := by
  constructor
  · intro h t _ _
    exact h t
  · intro h t
    let a := ⌊t⌋
    have ha : (a : ℝ) ≤ t := Int.floor_le _
    have hb : t < (a : ℝ) + 1 := Int.lt_floor_add_one _
    obtain ⟨v, hv, k, hk⟩ := h (t - a) (by linarith) (by linarith)
    refine ⟨v, hv, k + v*a, ?_⟩
    simpa using (band_shift n v k a (t - a)).2 hk

/-- A reciprocal time attains clearance at least 1/n if no speed is divisible by n. -/
theorem tight_of_covered_of_nonmultiples {n : ℤ} (hn : 0 < n) {S : ℤ → Prop}
    (covered : Covered n S) (h : ∀ v, S v → ¬ n ∣ v) : Tight n S := by
  refine ⟨covered, 1 / (n : ℝ), ?_⟩
  intro v hv k
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have he : (n : ℝ) * (v * (1 / (n : ℝ)) - k) = ((v - n*k : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [he, ← Int.cast_abs]
  have hne : v - n*k ≠ 0 := fun hz => h v hv ⟨k, by omega⟩
  have hi : (1 : ℤ) ≤ |v - n*k| := by
    have hp := abs_pos.mpr hne
    omega
  exact_mod_cast hi

/-- Testing the time 1/r forces a multiple of r, for an arbitrary speed family. -/
theorem reciprocal_multiple {n r : ℤ} (hr : 0 < r) (hrn : r < n)
    {S : ℤ → Prop} (h : Covered n S) : ∃ v, S v ∧ r ∣ v := by
  obtain ⟨v, hv, k, hk⟩ := h (1 / (r : ℝ))
  refine ⟨v, hv, k, ?_⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn' : (r : ℝ) < n := by exact_mod_cast hrn
  have e : (r : ℝ) * (n * (v * (1 / (r : ℝ)) - k)) = n * ((v - r*k : ℤ) : ℝ) := by
    push_cast
    field_simp
  have hband := abs_le.mp hk
  have hlo := mul_le_mul_of_nonneg_left hband.1 hr'.le
  have hhi := mul_le_mul_of_nonneg_left hband.2 hr'.le
  rw [e] at hlo hhi
  by_contra ne
  have cases' : v-r*k ≤ -1 ∨ 1 ≤ v-r*k := by omega
  rcases cases' with c | c
  · have c' : (((v-r*k : ℤ) : ℝ)) ≤ -1 := by exact_mod_cast c
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by linarith) (show 0 ≤ -1-((v-r*k : ℤ) : ℝ) by linarith)]
  · have c' : (1 : ℝ) ≤ ((v-r*k : ℤ) : ℝ) := by exact_mod_cast c
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by linarith) (sub_nonneg.mpr c')]

theorem upper_removal_divides_insertion {n r s x y : ℤ}
    (hr : 0 < r) (hrn : r < n) (half : n ≤ 2*r)
    (covered : Covered n (Modified n r s x y)) : r ∣ x ∨ r ∣ y := by
  obtain ⟨v, hv, k, eq⟩ := reciprocal_multiple hr hrn covered
  rcases hv with ⟨hp, hl, ne, _⟩ | rfl | rfl
  · rcases le_or_gt k 0 with hk | hk
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hk]
    · have hk2 : 2 ≤ k := by
        by_contra h
        have : k = 1 := by omega
        simp_all
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hk2)]
  · exact Or.inl ⟨k, eq⟩
  · exact Or.inr ⟨k, eq⟩

end LonelyRunner
