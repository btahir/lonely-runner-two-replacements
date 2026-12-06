import LonelyRunner.Cutoff
import LonelyRunner.Census

namespace LonelyRunner

/-- A validated shell with a rational upper endpoint. -/
structure Slice where
  b : ℕ
  top : ℚ
  deriving Inhabited

abbrev Slice.Valid (t : Slice) (n r : ℕ) :=
  n-r ≤ t.b ∧ t.b < n ∧ Nat.Coprime t.b r ∧
  (1/2 : ℚ)<t.top ∧ t.top ≤ 1 ∧ (t.b : ℚ)*t.top ≤ (n : ℚ)-r

private theorem Slice.interpret {t : Slice} {n r s x y : ℕ} (hr : 0<r) (half : 2*r<n)
    (v : t.Valid n r) (cov : Covered n (Modified n r s x y)) :
    ∃ p u : ℤ, p*t.b=1+r*u ∧ ∃ A B : ℝ, B-A=((t.top : ℝ)-1/2)/((n : ℝ)*r) ∧
      ∀ time, A<time → time<B → ∃ z : ℝ, 1/2<z ∧ z<t.top ∧
        ((p : ℝ)-z/n)/r=time ∧
        ((∃ k, Band n x time k) ∨ (∃ k, Band n y time k)) := by
  obtain ⟨blo,_,prime,_,top,stop⟩ := v
  have inv := Nat.gcd_eq_gcd_ab t.b r
  rw [prime.gcd_eq_one] at inv
  let p := Nat.gcdA t.b r
  let u := -Nat.gcdB t.b r
  have eq : p*t.b=1+(r : ℤ)*u := by dsimp [p,u]; push_cast at inv; linarith only [inv]
  refine ⟨p,u,eq,?_⟩
  have H : (t.top : ℝ)≤1 := by exact_mod_cast top
  have end' : (t.b : ℝ)*t.top ≤ ((n : ℤ)-r : ℤ) := by
    have h := (Rat.cast_le (K:=ℝ)).2 stop
    push_cast at h ⊢; exact h
  simpa using shell_window (n:=(n : ℤ)) (r:=(r : ℤ)) (b:=(t.b : ℤ))
    (by exact_mod_cast hr) (by exact_mod_cast half) (by omega) H
    (by simpa using end') eq cov

theorem Slice.slow_cap {t : Slice} {n r s x y X : ℕ} (hn : 4<n) (hr : 0<r)
    (half : 2*r<n) (hx : n≤x) (xy : x≤y) (v : t.Valid n r)
    (cap : 6*(r : ℚ) < (X+1)*(t.top-1/2)) (cov : Covered n (Modified n r s x y)) :
    x≤X := by
  obtain ⟨_,_,_,A,B,len,hit⟩ := t.interpret hr half v cov
  have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rp : (0 : ℝ)<r := by exact_mod_cast hr
  have pos : (0 : ℝ)<(t.top : ℝ)-1/2 := by
    have h := (Rat.cast_lt (K:=ℝ)).2 v.2.2.2.1
    norm_num at h; linarith
  by_contra! bad
  have c := (Rat.cast_lt (K:=ℝ)).2 cap
  push_cast at c
  have x' : (X : ℝ)+1≤x := by exact_mod_cast bad
  have w : 6 < (n : ℝ)*x*(B-A) := by
    rw [len,← mul_div_assoc]; apply (lt_div_iff₀ (mul_pos np rp)).2
    have h := mul_le_mul_of_nonneg_right x' pos.le
    linarith only [mul_lt_mul_of_pos_left (c.trans_le h) np]
  obtain ⟨time,ta,tb,mx,my⟩ := two_speed_escape (n:=(n : ℤ)) (x:=(x : ℤ)) (y:=(y : ℤ))
    (by omega) (by omega) (by omega) (by simpa using w)
  obtain ⟨_,_,_,_,hh⟩ := hit time ta tb
  rcases hh with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact mx k hk
  · exact my k hk

private theorem Slice.forced_index {t : Slice} {n r s x y Y X J : ℕ} (hr : 0<r)
    (half : 2*r<n) (hx : n≤x) (xcap : x≤X) (fast : Y<y) (v : t.Valid n r)
    (ycap : 2*(r : ℚ) < (Y+1)*(t.top-1/2)) (jcap : (X : ℚ)*t.top+r < n*(J+1))
    (cov : Covered n (Modified n r s x y)) :
    ∃ j : ℤ, 0<j ∧ j≤J ∧ (r : ℤ) ∣ j*t.b-x := by
  obtain ⟨p,u,eq,A,B,len,hits⟩ := t.interpret hr half v cov
  have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rp : (0 : ℝ)<r := by exact_mod_cast hr
  have xp : (0 : ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have tp := (Rat.cast_lt (K:=ℝ)).2 v.2.2.2.1
  norm_num at tp
  have c := (Rat.cast_lt (K:=ℝ)).2 ycap
  push_cast at c
  have yy : (Y : ℝ)+1≤y := by exact_mod_cast fast
  have w : 2 < (n : ℝ)*y*(B-A) := by
    rw [len,← mul_div_assoc]; apply (lt_div_iff₀ (mul_pos np rp)).2
    have h := mul_le_mul_of_nonneg_right yy (show 0≤(t.top : ℝ)-1/2 by linarith)
    linarith only [mul_lt_mul_of_pos_left (c.trans_le h) np]
  obtain ⟨time,ta,tb,my⟩ := one_speed_gap (n:=(n : ℤ)) (w:=(y : ℤ))
    (by omega) (by omega) (by simpa using w)
  obtain ⟨z,zl,zh,etime,choice⟩ := hits time ta tb
  rcases choice with ⟨k,hk⟩ | ⟨k,hk⟩
  · have band : Band n x (((p : ℝ)-z/(n : ℤ))/(r : ℤ)) k := by simpa using etime ▸ hk
    obtain ⟨j,dvd,bound⟩ := band_index (n:=(n : ℤ)) (r:=(r : ℤ)) (by omega) (by omega) eq band
    have bounds := abs_le.mp bound
    push_cast at bounds
    refine ⟨j,?_,?_,dvd⟩
    · by_contra! bad
      have bad' : (j : ℝ)≤0 := by exact_mod_cast bad
      have xr : 2*(r : ℝ)<x := by exact_mod_cast (show 2*r<x by omega)
      linarith only [mul_nonpos_of_nonneg_of_nonpos np.le bad',bounds.1,zl,
        mul_lt_mul_of_pos_left zl xp,xr]
    · by_contra! bad
      have bad' : (J : ℝ)+1≤j := by exact_mod_cast (show (J : ℤ)+1≤j by omega)
      have c' := (Rat.cast_lt (K:=ℝ)).2 jcap
      push_cast at c'
      have xx : (x : ℝ)≤X := by exact_mod_cast xcap
      linarith only [mul_le_mul_of_nonneg_left bad' np.le,c',bounds.2,mul_lt_mul_of_pos_left zh xp,
        mul_le_mul_of_nonneg_right xx (show 0≤(t.top : ℝ) by linarith)]
  · exact False.elim (my k hk)

private theorem small_index {n r w W J : ℕ} {z : ℚ} (hn : 0<n) (hw : w≤W)
    (zp : 0≤z) (cap : (W : ℚ)*z+r<n*(J+1)) : (bandIndex n r w z).toNat≤J := by
  have np : (0 : ℝ)<n := by exact_mod_cast hn
  have zr : (0 : ℝ)≤z := by exact_mod_cast zp
  have c := (Rat.cast_lt (K:=ℝ)).2 cap
  push_cast at c
  have h := mul_le_mul_of_nonneg_right (show (w : ℝ)≤W by exact_mod_cast hw) zr
  have less : bandIndex n r w z < (J : ℤ)+1 := by
    apply Int.floor_lt.mpr
    push_cast
    apply (div_lt_iff₀ np).2
    linarith only [c,h]
  omega

structure OppositeData where
  b : ℕ
  c : ℕ
  top : ℚ
  Y : ℕ
  J : ℕ
  smallJ : ℕ
  otherJ : ℕ
  deriving Inhabited

abbrev OppositeData.Valid (e : OppositeData) (n r X : ℕ) :=
  (Slice.mk e.b e.top).Valid n r ∧ (Slice.mk e.c e.top).Valid n r ∧ r ∣ e.b+e.c ∧
  2*(r : ℚ)<(e.Y+1)*(e.top-1/2) ∧ (X : ℚ)*e.top+r<n*(e.J+1) ∧ 2*e.J<r ∧
  (e.Y<n ∨ (let z : ℚ := n/(2*((n : ℚ)-1));
              (min X e.Y : ℕ)*z+r<n*(e.smallJ+1) ∧ (e.Y : ℚ)*z+r<n*(e.otherJ+1) ∧
              e.smallJ+e.otherJ<r.totient))

theorem OppositeData.exclude {e : OppositeData} {n r s x y X : ℕ} (hn : 4<n)
    (hr : 0<r) (half : 2*r<n) (hx : n≤x) (xy : x≤y) (xcap : x≤X)
    (valid : e.Valid n r X) : ¬ Covered n (Modified n r s x y) := by
  intro cov
  obtain ⟨vb,vc,⟨K,sum⟩,cy,cj,js,small⟩ := valid
  by_cases fast : e.Y<y
  · obtain ⟨i,ip,ib,a,ea⟩ := Slice.forced_index hr half hx xcap fast vb cy cj cov
    obtain ⟨j,jp,jb,B,eB⟩ := Slice.forced_index hr half hx xcap fast vc cy cj cov
    obtain ⟨p,u,inv,_,_⟩ := Slice.interpret hr half vb cov
    have hsum : (e.b : ℤ)+e.c=r*K := by exact_mod_cast sum
    have dvd : (r : ℤ) ∣ i+j := by
      refine ⟨p*(a-B+j*K)-u*(i+j),?_⟩
      linear_combination p*ea - p*eB + (p*j)*hsum - (i+j)*inv
    have bound := Int.le_of_dvd (show 0 < i+j by omega) dvd
    omega
  · rcases small with small | ⟨cl,cr,tot⟩
    · omega
    let z : ℚ := n/(2*((n : ℚ)-1))
    have np : (4 : ℝ)<n := by exact_mod_cast hn
    have den : (0 : ℝ)<2*((n : ℝ)-1) := by linarith
    have ze : (z : ℝ)*(2*((n : ℝ)-1))=n := by
      dsimp [z]; push_cast; exact div_mul_cancel₀ _ den.ne'
    have zl : 1/2<(z : ℝ) := by dsimp [z]; push_cast; apply (lt_div_iff₀ den).2; linarith
    have zh : (z : ℝ)≤1 := by dsimp [z]; push_cast; apply (div_le_iff₀ den).2; linarith
    have zp : 0≤z := by exact_mod_cast (show (0 : ℝ)≤z by linarith only [zl])
    have count := unit_count hr half hx xy zl zh (by
      intro b bh
      have bl : (b : ℝ)≤n-1 := by exact_mod_cast (show (b : ℤ)≤n-1 by omega)
      have hh : 2*(r : ℝ)<n := by exact_mod_cast half
      push_cast
      linarith only [hh,ze,mul_le_mul_of_nonneg_right bl (show 0≤(z : ℝ) by linarith)]) cov
    have c1 := small_index (by omega : 0<n) (show x≤min X e.Y by omega) zp cl
    have c2 := small_index (by omega : 0<n) (show y≤e.Y by omega) zp cr
    omega

end LonelyRunner
