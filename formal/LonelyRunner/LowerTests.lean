import LonelyRunner.TwoSpeed

namespace LonelyRunner

/-- The integer index of a band in the z-coordinate, including its residue. -/
theorem band_index {n r p u b v k : ℤ} {z : ℝ} (hr : 0<r) (hn : 0<n)
    (inv : p*b=1+r*u) (band : Band n v (((p : ℝ)-z/n)/r) k) :
    ∃ j : ℤ, r ∣ j*b-v ∧ |(n : ℝ)*j-v*z| ≤ r := by
  let j := v*p-r*k
  refine ⟨j,⟨v*u-k*b,?_⟩,?_⟩
  · dsimp [j]; linear_combination v*inv
  · have hp : (0 : ℝ)<r := by exact_mod_cast hr
    have np : (0 : ℝ)<n := by exact_mod_cast hn
    have e : (r : ℝ)*(n*(v*(((p : ℝ)-z/n)/r)-k)) = n*j-v*z := by
      dsimp [j]; push_cast; field_simp; ring
    rw [← e,abs_mul,abs_of_pos hp]
    simpa using mul_le_mul_of_nonneg_left band hp.le

theorem lower_hit {n r s x y b p u : ℤ} {z : ℝ}
    (hr : 0<r) (half : 2*r<n) (hb : n-r≤b) (inv : p*b=1+r*u)
    (hz : 1/2<z) (hz1 : z≤1) (zb : (b : ℝ)*z < (n-r : ℤ))
    (cov : Covered n (Modified n r s x y)) :
    (∃ k, Band n x (((p : ℝ)-z/n)/r) k) ∨ (∃ k, Band n y (((p : ℝ)-z/n)/r) k) := by
  obtain ⟨v,hv,k,hk⟩ := cov (((p : ℝ)-z/n)/r)
  rcases hv with ⟨vp,vn,ne,_⟩ | rfl | rfl
  · exact False.elim (lower_shell hr (by omega) vp vn ne hb inv hz hz1 zb k hk)
  · exact Or.inl ⟨k,hk⟩
  · exact Or.inr ⟨k,hk⟩

/-- A test including the common shorter interval 1/2 < z < 3/5. -/
structure FullTest (n r b : ℤ) : Prop where
  lo : n-r≤b
  hi : b<n
  length : 3*b≤5*(n-r)
  inverse : ∃ p u : ℤ, p*b=1+r*u

/-- The time interval corresponding to a full test has length exactly 1/(10nr). -/
theorem shell_window {n r s x y b p u : ℤ} {H : ℝ}
    (hr : 0<r) (half : 2*r<n) (bl : n-r≤b) (Hone : H≤1)
    (Hend : (b : ℝ)*H≤(n-r : ℤ)) (inv : p*b=1+r*u)
    (cov : Covered n (Modified n r s x y)) :
    ∃ A B : ℝ, B-A=(H-1/2)/((n : ℝ)*r) ∧ ∀ t, A<t → t<B →
      ∃ z : ℝ, 1/2<z ∧ z<H ∧ ((p : ℝ)-z/n)/r=t ∧
        ((∃ k, Band n x t k) ∨ (∃ k, Band n y t k)) := by
  have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rp : (0 : ℝ)<r := by exact_mod_cast hr
  refine ⟨((p : ℝ)-H/n)/r,((p : ℝ)-(1/2)/n)/r,?_,?_⟩
  · field_simp; ring
  intro t ta tb
  let z : ℝ := n*(p-r*t)
  have e : ((p : ℝ)-z/n)/r=t := by dsimp [z]; field_simp
  have c (q : ℝ) : (n : ℝ)*(p-q/n)=n*p-q := by field_simp; ring
  have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ rp).mp ta) np
  have h2 := mul_lt_mul_of_pos_left ((lt_div_iff₀ rp).mp tb) np
  rw [c] at h1 h2
  have lo : 1/2<z := by dsimp [z]; linarith only [h2]
  have hi : z<H := by dsimp [z]; linarith only [h1]
  have bpos : (0 : ℝ)<b := by exact_mod_cast (show 0<b by linarith [bl])
  have bound : (b : ℝ)*z < (n-r : ℤ) := by
    exact (mul_lt_mul_of_pos_left hi bpos).trans_le Hend
  exact ⟨z,lo,hi,e,e ▸ lower_hit hr half bl inv lo (hi.le.trans Hone) bound cov⟩

private theorem full_window {n r s x y b p u : ℤ}
    (hr : 0<r) (half : 2*r<n) (test : FullTest n r b) (inv : p*b=1+r*u)
    (cov : Covered n (Modified n r s x y)) :
    ∃ A B : ℝ, B-A=1/(10*(n : ℝ)*r) ∧ ∀ t, A<t → t<B →
      ∃ z : ℝ, 1/2<z ∧ z<3/5 ∧ ((p : ℝ)-z/n)/r=t ∧
        ((∃ k, Band n x t k) ∨ (∃ k, Band n y t k)) := by
  have lim : (b : ℝ)*(3/5) ≤ (n-r : ℤ) := by
    have c : 3*(b : ℝ)≤5*(n-r) := by exact_mod_cast test.length
    push_cast; linarith
  obtain ⟨A,B,eq,h⟩ := shell_window hr half test.lo (by norm_num) lim inv cov
  refine ⟨A,B,?_,h⟩
  rw [eq]; ring

theorem full_slow_bound {n r s x y b : ℤ} (hn : 4<n) (hr : 0<r) (half : 2*r<n)
    (hx : n≤x) (hxy : x≤y) (test : FullTest n r b)
    (cov : Covered n (Modified n r s x y)) : x≤60*r := by
  obtain ⟨p,u,inv⟩ := test.inverse
  obtain ⟨A,B,len,testHit⟩ := full_window hr half test inv cov
  by_contra bad
  have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rp : (0 : ℝ)<r := by exact_mod_cast hr
  have width : 6 < (n : ℝ)*x*(B-A) := by
    rw [len,mul_one_div]; apply (lt_div_iff₀ (by positivity)).2
    have xx : 60*(r : ℝ)<x := by exact_mod_cast (show 60*r<x by omega)
    linarith only [mul_lt_mul_of_pos_left xx np]
  obtain ⟨t,ta,tb,mx,my⟩ := two_speed_escape hn (by omega) hxy width
  obtain ⟨_,_,_,_,c⟩ := testHit t ta tb
  rcases c with ⟨k,h⟩ | ⟨k,h⟩
  · exact mx k h
  · exact my k h

theorem full_slow_residue {n r s x y b : ℤ} (hn : 4<n) (hr : 0<r) (half : 2*r<n)
    (hx : n≤x) (fast : 20*r<y) (test : FullTest n r b)
    (cov : Covered n (Modified n r s x y)) :
    ∃ j : ℤ, 0<j ∧ n*j≤x+r ∧ r ∣ j*b-x := by
  obtain ⟨p,u,inv⟩ := test.inverse
  obtain ⟨A,B,len,testHit⟩ := full_window hr half test inv cov
  have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rp : (0 : ℝ)<r := by exact_mod_cast hr
  have width : 2 < (n : ℝ)*y*(B-A) := by
    rw [len,mul_one_div]; apply (lt_div_iff₀ (by positivity)).2
    have yy : 20*(r : ℝ)<y := by exact_mod_cast fast
    linarith only [mul_lt_mul_of_pos_left yy np]
  obtain ⟨t,ta,tb,my⟩ := one_speed_gap (by omega) (by omega) width
  obtain ⟨z,lo,hi,e,h⟩ := testHit t ta tb
  rcases h with ⟨k,hk⟩ | ⟨k,hk⟩
  · obtain ⟨j,dvd,band⟩ := band_index (n:=n) (z:=z) (v:=x) (k:=k) hr (by omega) inv (by rw [e]; exact hk)
    have bd := abs_le.mp band
    have xp : (0 : ℝ)<x := by exact_mod_cast (show 0<x by omega)
    have xr : 2*(r : ℝ)<x := by exact_mod_cast (show 2*r<x by omega)
    refine ⟨j,?_,?_,dvd⟩
    · by_contra h
      have jr : (j : ℝ)≤0 := by exact_mod_cast (show j≤0 by omega)
      linarith only [bd.1,mul_nonpos_of_nonneg_of_nonpos np.le jr,mul_lt_mul_of_pos_left lo xp,xr]
    · exact_mod_cast (show (n : ℝ)*j ≤ x+r by linarith only [bd.2,mul_lt_mul_of_pos_left hi xp,xp])
  · exact False.elim (my k hk)

end LonelyRunner
