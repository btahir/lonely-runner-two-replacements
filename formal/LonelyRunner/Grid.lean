import LonelyRunner.Intervals

namespace LonelyRunner

/-- In units of 1/D the band is [n*h*k-h,n*h*k+h], where D=n*v*h.
Both endpoints are integers. -/
private theorem band_grid_iff {n v h D k : ℤ} {t : ℝ}
    (hh : 0 < h) (decomp : D = n*v*h) :
    Band n v t k ↔ (n*h*k-h : ℤ) ≤ (D : ℝ)*t ∧ (D : ℝ)*t ≤ (n*h*k+h : ℤ) := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  unfold Band
  rw [abs_le]
  push_cast
  subst D
  push_cast
  constructor
  · rintro ⟨lo,hi⟩
    constructor <;> linarith only [mul_le_mul_of_nonneg_right lo hp.le,
      mul_le_mul_of_nonneg_right hi hp.le]
  · rintro ⟨lo,hi⟩
    constructor
    · apply (mul_le_mul_right hp).mp; linarith only [lo]
    · apply (mul_le_mul_right hp).mp; linarith only [hi]

/-- A cell of a common integer grid fits inside one closed band. -/
def Cell (n D : ℤ) (S : ℤ → Prop) (j : ℤ) : Prop :=
  ∃ v, S v ∧ ∃ h k : ℤ, 0 < h ∧ D=n*v*h ∧ n*h*k-h ≤ j ∧ j+1 ≤ n*h*k+h

/-- An exact finite reduction for any individual speed set, with no upper speed limit.
One covered midpoint forces one band to contain its entire cell because band endpoints
are grid points. Conversely the closed cells cover the lap. -/
theorem covered_iff_cells {n D : ℤ} {S : ℤ → Prop} (hD : 0 < D)
    (grid : ∀ v, S v → ∃ h : ℤ, 0 < h ∧ D = n*v*h) :
    Covered n S ↔ ∀ j : ℤ, 0 ≤ j → j < D → Cell n D S j := by
  have dp : (0 : ℝ) < D := by exact_mod_cast hD
  constructor
  · intro cov j _ _
    let t : ℝ := (2*j+1)/(2*(D : ℝ))
    have mid : (D : ℝ)*t = (2*j+1)/2 := by dsimp [t]; field_simp <;> ring
    obtain ⟨v,hv,k,band⟩ := cov t
    obtain ⟨h,hp,he⟩ := grid v hv
    obtain ⟨lo,hi⟩ := (band_grid_iff hp he).mp band
    rw [mid] at lo hi
    refine ⟨v,hv,h,k,hp,he,?_,?_⟩
    · have c : 2*(n*h*k-h) ≤ 2*j+1 := by
        exact_mod_cast (show 2*((n*h*k-h : ℤ) : ℝ) ≤ 2*(j : ℝ)+1 by linarith)
      omega
    · have c : 2*j+1 ≤ 2*(n*h*k+h) := by
        exact_mod_cast (show 2*(j : ℝ)+1 ≤ 2*((n*h*k+h : ℤ) : ℝ) by linarith)
      omega
  · intro cells
    apply (covered_iff_one_lap ..).2
    intro t ht ht1
    let j : ℤ := min ⌊(D : ℝ)*t⌋ (D-1)
    have f0 : 0 ≤ ⌊(D : ℝ)*t⌋ := Int.floor_nonneg.mpr (mul_nonneg dp.le ht)
    have jf : j ≤ ⌊(D : ℝ)*t⌋ := min_le_left ..
    have jd : j ≤ D-1 := min_le_right ..
    obtain ⟨v,hv,h,k,hp,he,lo,hi⟩ := cells j (le_min f0 (by omega)) (by omega)
    refine ⟨v,hv,k,(band_grid_iff hp he).2 ⟨?_,?_⟩⟩
    · exact (show ((n*h*k-h : ℤ) : ℝ) ≤ ⌊(D : ℝ)*t⌋ by exact_mod_cast (lo.trans jf)).trans (Int.floor_le _)
    · have upper : (D : ℝ)*t ≤ (j : ℝ)+1 := by
        by_cases e : ⌊(D : ℝ)*t⌋ ≤ D-1
        · simpa [j,min_eq_left e] using (Int.lt_floor_add_one ((D : ℝ)*t)).le
        · have je : j = D-1 := min_eq_right (by omega)
          rw [je]; push_cast
          linarith [mul_le_mul_of_nonneg_left ht1 dp.le]
      exact upper.trans (by exact_mod_cast hi)

end LonelyRunner
