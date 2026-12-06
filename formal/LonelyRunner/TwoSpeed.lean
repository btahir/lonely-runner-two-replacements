import LonelyRunner.Gap

namespace LonelyRunner

/-- If two points in distinct x-bands bracket a whole gap, even a second
speed y ≥ x cannot cover that gap when n > 4. -/
theorem between_distinct_bands {n x y k j : ℤ} {s t : ℝ}
    (hn : 4 < n) (hx : 0 < x) (hxy : x ≤ y) (hkj : k < j)
    (hs : Band n x s k) (ht : Band n x t j) :
    ∃ u, s < u ∧ u < t ∧ (∀ i, ¬ Band n x u i) ∧ (∀ i, ¬ Band n y u i) := by
  have nr : (4 : ℝ) < n := by exact_mod_cast hn
  have xr : (0 : ℝ) < x := by exact_mod_cast hx
  have xy : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have np : (0 : ℝ) < n := by linarith
  have prod : (0 : ℝ) < n*x := mul_pos np xr
  let a : ℝ := (n*k+1)/(n*x)
  let b : ℝ := (n*(k+1)-1)/(n*x)
  have ae : (n : ℝ)*x*a = n*k+1 := by dsimp [a]; field_simp <;> ring
  have be' : (n : ℝ)*x*b = n*(k+1)-1 := by dsimp [b]; field_simp <;> ring
  have width : (n : ℝ)*x*(b-a) = n-2 := by linarith only [ae,be']
  have ab : a < b := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos prod.le (show b-a ≤ 0 by linarith)
    linarith
  have yw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xy np.le) (sub_nonneg.mpr ab.le)
  obtain ⟨u,hu,hu',hy⟩ := one_speed_gap (by omega : 2<n) (by omega : 0<y)
    (a:=a) (b:=b) (by linarith only [width,yw,nr])
  have ul := mul_lt_mul_of_pos_left hu prod
  have uh := mul_lt_mul_of_pos_left hu' prod
  rw [ae] at ul; rw [be'] at uh
  have kj : (k : ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
  refine ⟨u, ?_, ?_, ?_, hy⟩
  · apply (mul_lt_mul_left prod).mp
    linarith only [ul,(abs_le.mp hs).2]
  · apply (mul_lt_mul_left prod).mp
    linarith only [uh,(abs_le.mp ht).1,mul_le_mul_of_nonneg_left kj np.le]
  · intro i hi
    rcases le_or_gt i k with c | c
    · have c' : (i : ℝ) ≤ k := by exact_mod_cast c
      linarith only [ul,(abs_le.mp hi).2,mul_le_mul_of_nonneg_left c' np.le]
    · have c' : (k : ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
      linarith only [uh,(abs_le.mp hi).1,mul_le_mul_of_nonneg_left c' np.le]

/-- If two speeds cover an open interval, its length times n*x is at most six.
This uses only ordered-field arithmetic and the spacing of adjacent integer bands. -/
theorem two_speed_escape {n x y : ℤ} {a b : ℝ} (hn : 4<n) (hx : 0<x) (hxy : x≤y)
    (len : 6 < (n : ℝ)*x*(b-a)) :
    ∃ t, a<t ∧ t<b ∧ (∀ k, ¬ Band n x t k) ∧ (∀ k, ¬ Band n y t k) := by
  let d := (b-a)/3
  have nr : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have xr : (0 : ℝ) < x := by exact_mod_cast hx
  have xy : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have prod := mul_pos nr xr
  have dp : 0<d := by
    by_contra h
    have neg := mul_nonpos_of_nonneg_of_nonpos prod.le (show b-a ≤ 0 by dsimp [d] at h; linarith)
    linarith
  have xd : 2 < (n : ℝ)*x*d := by dsimp [d]; linarith only [len]
  have yd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xy nr.le) dp.le
  obtain ⟨s,sa,sd,ys⟩ := one_speed_gap (a:=a) (b:=a+d) (by omega : 2<n)
    (by omega : 0<y) (by linarith only [xd,yd])
  obtain ⟨t,td,tb,yt⟩ := one_speed_gap (a:=b-d) (b:=b) (by omega : 2<n)
    (by omega : 0<y) (by linarith only [xd,yd])
  have st : d < t-s := by dsimp [d] at *; linarith only [sd,td]
  by_cases c : ∃ k, Band n x s k
  · obtain ⟨k,hk⟩ := c
    by_cases c' : ∃ j, Band n x t j
    · obtain ⟨j,hj⟩ := c'
      have kj : k<j := by
        by_contra bad
        have bad' : (j : ℝ) ≤ k := by exact_mod_cast (show j≤k by omega)
        linarith only [mul_lt_mul_of_pos_left st prod,xd,(abs_le.mp hk).1,
          (abs_le.mp hj).2,mul_le_mul_of_nonneg_left bad' nr.le]
      obtain ⟨u,su,ut,xx,yy⟩ := between_distinct_bands hn hx hxy kj hk hj
      exact ⟨u,sa.trans su,ut.trans tb,xx,yy⟩
    · exact ⟨t,by linarith,tb,fun j hj => c' ⟨j,hj⟩,yt⟩
  · exact ⟨s,sa,by linarith,fun k hk => c ⟨k,hk⟩,ys⟩

/-- An unconditional unbounded part of the lower-half cutoff. The second removal
is arbitrary, as are both inserted speeds subject to n ≤ x ≤ y. -/
theorem small_removal_excluded {n r s x y : ℤ} (hr : 0 < r) (small : 36*r < n)
    (hx : n ≤ x) (hxy : x ≤ y) : ¬ Covered n (Modified n r s x y) := by
  intro cov
  let u := (n-2)/r
  let b := 1+r*u
  have rem := Int.emod_lt_of_pos (n-2) hr
  have nonneg := Int.emod_nonneg (n-2) (ne_of_gt hr)
  have divmod := Int.emod_add_ediv (n-2) r
  have blo : n-r ≤ b := by dsimp [b,u]; omega
  have bhi : b < n := by dsimp [b,u]; omega
  have nr : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have rr : (0 : ℝ) < r := by exact_mod_cast hr
  have xr : (0 : ℝ) < x := by exact_mod_cast (show 0<x by omega)
  let a : ℝ := (1-(2/3)/n)/r
  let c : ℝ := (1-(1/2)/n)/r
  have len : c-a = 1/(6*(n : ℝ)*r) := by dsimp [a,c]; field_simp <;> ring
  have width : 6 < (n : ℝ)*x*(c-a) := by
    rw [len, mul_one_div]
    apply (lt_div_iff₀ (by positivity)).2
    have c' : 36*(r : ℝ) < x := by exact_mod_cast (show 36*r < x by omega)
    linarith only [mul_lt_mul_of_pos_left c' nr]
  obtain ⟨t,ta,tc,mx,my⟩ := two_speed_escape (by omega) (by omega) hxy width
  let z : ℝ := n*(1-r*t)
  have fn : ((1 : ℝ)-z/n)/r = t := by dsimp [z]; field_simp <;> ring
  have zz : 1/2 < z ∧ z < 2/3 := by
    have h₁ := (div_lt_iff₀ rr).mp ta
    have h₂ := (lt_div_iff₀ rr).mp tc
    have h₃ := mul_lt_mul_of_pos_left h₁ nr
    have h₄ := mul_lt_mul_of_pos_left h₂ nr
    dsimp [z]
    have cancel (q : ℝ) : (n : ℝ)*(1-q/n) = n-q := by field_simp
    rw [cancel] at h₃ h₄
    constructor <;> linarith only [h₃,h₄]
  have bp : (0 : ℝ) < b := by exact_mod_cast (show 0<b by omega)
  have bb : (2 : ℝ)*b ≤ 3*((n : ℝ)-r) := by exact_mod_cast (show 2*b ≤ 3*(n-r) by omega)
  have zbound : (b : ℝ)*z < (n-r : ℤ) := by
    push_cast
    linarith [mul_lt_mul_of_pos_left zz.2 bp]
  obtain ⟨v,hv,k,hk⟩ := cov t
  rcases hv with ⟨vp,vn,ne,_⟩ | rfl | rfl
  · have miss := lower_shell (p:=1) (u:=u) hr (by omega) vp vn ne blo
      (by simp [b]) zz.1 (by linarith [zz.2]) zbound k
    exact miss (by simpa [fn] using hk)
  · exact mx k hk
  · exact my k hk

end LonelyRunner
