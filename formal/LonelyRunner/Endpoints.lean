import LonelyRunner.LowerTests

namespace LonelyRunner

/-- An interval covered by disjoint phase bands lies in a single band, including its endpoints. -/
theorem one_band_endpoints {N A B : ℝ} (hn : 2<N) (ab : A<B)
    (cover : ∀ t, A<t → t<B → ∃ k : ℤ, |t-N*k|≤1) :
    ∃ k : ℤ, N*k-1≤A ∧ B≤N*k+1 := by
  obtain ⟨m,am,mb⟩ := exists_between ab
  obtain ⟨k,hk⟩ := cover m am mb
  have md := abs_le.mp hk
  have np : 0<N := by linarith
  have gap_free (i : ℤ) {t : ℝ} (l : N*i+1<t) (u : t<N*(i+1)-1) :
      ∀ j : ℤ, ¬ |t-N*j|≤1 := by
    intro j hj
    rcases le_or_gt j i with c | c
    · have e : (j : ℝ)≤i := by exact_mod_cast c
      linarith only [l,(abs_le.mp hj).2,mul_le_mul_of_nonneg_left e np.le]
    · have e : (i : ℝ)+1≤j := by exact_mod_cast (show i+1≤j by omega)
      linarith only [u,(abs_le.mp hj).1,mul_le_mul_of_nonneg_left e np.le]
  refine ⟨k,?_,?_⟩
  · by_contra! bad
    have gap : max A (N*((k : ℝ)-1)+1)<N*k-1 := max_lt bad (by linarith)
    obtain ⟨t,lt,ut⟩ := exists_between gap
    obtain ⟨j,h⟩ := cover t ((le_max_left ..).trans_lt lt) (by linarith only [ut,md.1,mb])
    exact gap_free (k-1) (by push_cast; exact (le_max_right ..).trans_lt lt)
      (by push_cast; linarith only [ut]) j h
  · by_contra! bad
    have gap : N*k+1 < min B (N*((k : ℝ)+1)-1) := lt_min bad (by linarith)
    obtain ⟨t,lt,ut⟩ := exists_between gap
    obtain ⟨j,h⟩ := cover t (by linarith only [lt,md.2,am]) (ut.trans_le (min_le_left ..))
    exact gap_free k lt (ut.trans_le (min_le_right ..)) j h

/-- Both ends of an interval covered by one speed have the same integer centre. -/
theorem time_band_endpoints {n v : ℤ} {a b : ℝ} (hn : 2<n) (hv : 0<v) (ab : a<b)
    (cover : ∀ t, a<t → t<b → ∃ k, Band n v t k) :
    ∃ k, Band n v a k ∧ Band n v b k := by
  have np : (2 : ℝ)<n := by exact_mod_cast hn
  have vp : (0 : ℝ)<v := by exact_mod_cast hv
  have prod : (0 : ℝ)<n*v := mul_pos (by linarith) vp
  have inc := mul_lt_mul_of_pos_left ab prod
  obtain ⟨k,lo,hi⟩ := one_band_endpoints np inc (by
    intro u ua ub
    obtain ⟨k,hk⟩ := cover (u/(n*v)) ((lt_div_iff₀ prod).2 (by linarith))
      ((div_lt_iff₀ prod).2 (by linarith))
    have e : (n : ℝ)*(v*(u/(n*v))-k)=u-n*k := by field_simp <;> ring
    exact ⟨k,by simpa [Band,e] using hk⟩)
  refine ⟨k,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [lo,hi,inc]

/-- The pair of endpoint inequalities used in the upper-half verifier (paper II.1).
An inverse p of b exists for every unit modulo r. The endpoint hypotheses express
L=1/m and H=min((n-r)/b,(n-1)/m) or any nonempty subinterval of that window. -/
theorem upper_endpoint_test {n r s m y b p u : ℤ} {L H : ℝ}
    (hn : 2<n) (hr : 0<r) (hrn : r<n) (half : n≤2*r)
    (hm : 0<m) (hy : 0<y) (hb : n-r≤b) (inv : p*b=1+r*u)
    (lh : L<H) (start : 1≤(m : ℝ)*L) (stop : (m : ℝ)*H≤n-1)
    (unitEnd : H≤1) (bEnd : (b : ℝ)*H≤(n-r : ℤ))
    (cov : Covered n (Modified n r s (m*r) y)) :
    ∃ j : ℤ, r ∣ j*b-y ∧ |(n : ℝ)*j-y*L|≤r ∧ |(n : ℝ)*j-y*H|≤r := by
  have nr : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rr : (0 : ℝ)<r := by exact_mod_cast hr
  have mr : (0 : ℝ)<m := by exact_mod_cast hm
  have br : (0 : ℝ)<b := by exact_mod_cast (show 0<b by omega)
  let T := fun z : ℝ => ((p : ℝ)-z/n)/r
  have anti {a b : ℝ} (e : a<b) : T b<T a := by
    apply div_lt_div_of_pos_right _ rr; linarith [div_lt_div_of_pos_right e nr]
  obtain ⟨k,atH,atL⟩ := time_band_endpoints hn hy (anti lh) (by
    intro t ta tb
    let z : ℝ := n*(p-r*t)
    have e : T z=t := by dsimp [T,z]; field_simp
    have cancel (q : ℝ) : (n : ℝ)*(p-q/n)=n*p-q := by field_simp; ring
    have h₁ := mul_lt_mul_of_pos_left ((div_lt_iff₀ rr).mp ta) nr
    have h₂ := mul_lt_mul_of_pos_left ((lt_div_iff₀ rr).mp tb) nr
    rw [cancel] at h₁ h₂
    have zl : L<z := by dsimp [z]; linarith only [h₂]
    have zh : z<H := by dsimp [z]; linarith only [h₁]
    have ml := mul_lt_mul_of_pos_left zl mr
    have mh := mul_lt_mul_of_pos_left zh mr
    have zp : 0<z := by
      by_contra! bad
      linarith [mul_nonpos_of_nonneg_of_nonpos mr.le bad]
    obtain ⟨v,hv,i,band⟩ := cov (T z)
    rcases hv with ⟨vp,vn,ne,_⟩ | rfl | rfl
    · exact False.elim (upper_shell hr hrn half vp vn ne hb inv zp (zh.le.trans unitEnd)
        ((mul_lt_mul_of_pos_left zh br).trans_le bEnd) i band)
    · have eq : (n : ℝ)*((m*r : ℤ)*T z-i)=n*((m*p-i : ℤ) : ℝ)-m*z := by
        dsimp [T]; push_cast; field_simp; ring
      unfold Band at band; rw [eq] at band
      rcases le_or_gt (m*p-i) 0 with c | c
      · have h : ((m*p-i : ℤ) : ℝ)≤0 := by exact_mod_cast c
        linarith only [(abs_le.mp band).1,ml,start,mul_nonpos_of_nonneg_of_nonpos nr.le h]
      · have h : (1 : ℝ) ≤ ((m*p-i : ℤ) : ℝ) := by exact_mod_cast (show 1≤m*p-i by omega)
        linarith only [(abs_le.mp band).2,mh,stop,mul_le_mul_of_nonneg_left h nr.le]
    · exact ⟨i,e ▸ band⟩)
  let j := y*p-r*k
  have bound (z : ℝ) (h : Band n y (T z) k) : |(n : ℝ)*j-y*z|≤r := by
    have e : (r : ℝ)*(n*(y*T z-k)) = n*j-y*z := by
      dsimp [T,j]; push_cast; field_simp; ring
    rw [← e,abs_mul,abs_of_pos rr]; simpa using mul_le_mul_of_nonneg_left h rr.le
  exact ⟨j,⟨y*u-k*b,by dsimp [j]; linear_combination y*inv⟩, bound L atL, bound H atH⟩

end LonelyRunner
