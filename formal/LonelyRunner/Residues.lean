import LonelyRunner.Matching
import LonelyRunner.Accelerations

namespace LonelyRunner

/-- Under the size bound, a failed unit test gives an equality of integers and
all three restrictions of Part II, equation (4). The removals can be in either order. -/
theorem failed_unit_eq {n r q m l T b : ℤ} (rn : r<n) (qn : q<n) (rq : r≠q)
    (half : n≤2*r) (hm : 2≤m) (hl : 2≤l) (md : m*(n-r)≤T) (le : l*(n-q)≤T)
    (size : 2*T^2+T<r) (blo : n-r≤b) (bhi : b<m*(n-r)) (unit : IsCoprime b r)
    (cov : Covered n (Modified n r q (m*r) (l*q))) (qp : 0<q) :
    ∃ j : ℤ, 0<j ∧ j*b=l*(q-r) ∧ l*(n-q)≤b ∧ m*j<l+m := by
  have dr : 1≤n-r := by omega
  have dq : 1≤n-q := by omega
  have mT : m≤T := by nlinarith only [md,mul_le_mul_of_nonneg_left dr (show 0≤m by omega)]
  have lT : l≤T := by nlinarith only [le,mul_le_mul_of_nonneg_left dq (show 0≤l by omega)]
  have dT : n-r≤T := by nlinarith only [md,mul_le_mul_of_nonneg_right hm (show 0≤n-r by omega),dr]
  have eT : n-q≤T := by nlinarith only [le,mul_le_mul_of_nonneg_right hl (show 0≤n-q by omega),dq]
  have tr : T<r := by nlinarith only [size,sq_nonneg T]
  have rp : 0<r := by omega
  obtain ⟨p,u,e⟩ := unit
  have inv : p*b=1+r*(-u) := by linear_combination e
  have mr : (0 : ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have br : (0 : ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have nr : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rr : (r : ℝ)<n := by exact_mod_cast rn
  have qr : (q : ℝ)<n := by exact_mod_cast qn
  have lr : (0 : ℝ)<l := by exact_mod_cast (show 0<l by omega)
  have bp : (b : ℝ)<m*(n-r) := by exact_mod_cast bhi
  have lo : (n : ℝ)-r≤b := by exact_mod_cast blo
  let H := ((n : ℝ)-r)/b
  have high : H≤1 := (div_le_iff₀ br).2 (by linarith only [lo])
  have span : 1/(m : ℝ)<H := (div_lt_div_iff₀ mr br).2 (by linarith only [bp])
  obtain ⟨j,dvd,left,right⟩ := upper_endpoint_test (L:=1/(m : ℝ)) (H:=H)
    (by omega) rp rn half (by omega) (mul_pos (by omega) qp) blo inv span
    (by simp [mr.ne']) (by
      have mx : (m : ℝ)≤n-1 := by exact_mod_cast (show m≤n-1 by omega)
      linarith only [mx,mul_le_mul_of_nonneg_left high mr.le])
    high (by dsimp [H]; push_cast; rw [mul_comm,div_mul_cancel₀ _ br.ne']) cov
  push_cast at left right
  have mleft := mul_le_mul_of_nonneg_right (abs_le.mp left).2 mr.le
  have cancel : (l : ℝ)*q*(1/m)*m=l*q := by field_simp
  have jlim : m*j<l+m := by
    have e : (n : ℝ)*(m*j)<n*(l+m) := by
      linarith only [mleft,cancel,mul_lt_mul_of_pos_left qr lr,mul_lt_mul_of_pos_right rr mr]
    exact_mod_cast (lt_of_mul_lt_mul_left e nr.le)
  have j0 : 0≤j := by
    apply le_of_not_gt
    intro bad
    have jneg : (j : ℝ)≤-1 := by exact_mod_cast (show j≤-1 by omega)
    linarith only [(abs_le.mp left).1,mul_le_mul_of_nonneg_left jneg nr.le,rr,
      mul_pos (mul_pos lr (show (0 : ℝ)<q by exact_mod_cast qp)) (one_div_pos.mpr mr)]
  have jT : j≤T := by
    apply le_of_not_gt
    intro bad
    have diff : 0≤(m-1)*(j-1) := mul_nonneg (by omega) (by omega)
    nlinarith only [jlim,diff,lT,bad]
  have jb := mul_le_mul jT (show b≤T by omega) (show 0≤b by omega) (show 0≤T by omega)
  have diff1 := mul_le_mul_of_nonneg_left (show q-r≤T by omega) (show 0≤l by omega)
  have diff2 := mul_le_mul_of_nonneg_left (show r-q≤T by omega) (show 0≤l by omega)
  have t2 := mul_le_mul_of_nonneg_right lT (show 0≤T by omega)
  obtain ⟨k,ek⟩ := dvd
  have eq : j*b-l*(q-r)=r*(k+l) := by linear_combination ek
  have k0 : k+l=0 := by
    rcases lt_trichotomy (k+l) 0 with neg|z|pos
    · have h := mul_le_mul_of_nonneg_left (show k+l≤-1 by omega) rp.le
      nlinarith only [h,eq,jb,diff1,t2,size,mul_nonneg j0 (show 0≤b by omega),mT,hm]
    · exact z
    · have h := mul_le_mul_of_nonneg_left (show 1≤k+l by omega) rp.le
      nlinarith only [h,eq,jb,diff2,t2,size,mT,hm]
  rw [k0,mul_zero] at eq
  have je : j*b=l*(q-r) := sub_eq_zero.mp eq
  have jp : 0<j := by
    apply lt_of_not_ge
    intro bad
    have z : j=0 := by omega
    rw [z,zero_mul] at je
    rcases mul_eq_zero.mp je.symm with bad|bad <;> omega
  refine ⟨j,jp,je,?_,jlim⟩
  have lower := mul_le_mul_of_nonneg_right (abs_le.mp right).1 br.le
  have ec : H*(b : ℝ)=n-r := div_mul_cancel₀ _ br.ne'
  have je' : (j : ℝ)*b=l*(q-r) := by exact_mod_cast je
  have w : (r : ℝ)*(l*(n-q))≤r*b := by
    linarith only [lower,show (l : ℝ)*q*H*b=l*q*(n-r) by rw [mul_assoc,ec],
      show (n : ℝ)*j*b=n*(l*(q-r)) by rw [mul_assoc,je']]
  exact_mod_cast (le_of_mul_le_mul_left w (show (0 : ℝ)<r by exact_mod_cast rp))

/-- In the large-size regime the larger deletion always passes its gcd test. -/
theorem larger_passes {n r q m l T : ℤ} (rn : r<n) (qn : q<n) (rq : r<q)
    (half : n≤2*r) (hm : 2≤m) (hl : 2≤l) (md : m*(n-r)≤T) (le : l*(n-q)≤T)
    (size : 2*T^2+T<r) (cov : Covered n (Modified n r q (m*r) (l*q))) :
    GCDPass n q l := by
  intro b blo bhi unit
  have swap : Modified n r q (m*r) (l*q) = Modified n q r (l*q) (m*r) := by
    funext v; apply propext; simp only [Modified]; tauto
  obtain ⟨j,jp,e,_,_⟩ := failed_unit_eq qn rn rq.ne' (by omega) hl hm le md
    (lt_trans size rq) blo bhi (Int.isCoprime_iff_gcd_eq_one.mpr unit) (swap ▸ cov) (by omega)
  have pos := mul_pos jp (show 0<b by omega)
  have neg := mul_neg_of_pos_of_neg (show 0<m by omega) (show r-q<0 by omega)
  omega

end LonelyRunner
