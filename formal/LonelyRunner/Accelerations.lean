import LonelyRunner.Model
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.LinearCombination

namespace LonelyRunner

/-- The integer Goddyn–Wong gcd test for the acceleration r ↦ m*r. -/
def GCDPass (n r m : ℤ) : Prop :=
  ∀ b : ℤ, n-r≤b → b<m*(n-r) → Int.gcd b r ≠ 1

private theorem power_in_double (d : ℕ) (hd : 0<d) : ∃ k : ℕ, d≤2^k ∧ 2^k<2*d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d=0
    · subst d; exact ⟨0,by decide,by decide⟩
    obtain ⟨k,lo,hi⟩ := ih (by omega)
    by_cases c : d+1≤2^k
    · exact ⟨k,c,by omega⟩
    · refine ⟨k+1,?_,?_⟩ <;> rw [pow_succ] <;> omega

private theorem pass_even {n r m : ℕ} (hr : r<n) (hm : 2≤m) (pass : GCDPass n r m) :
    Even r := by
  obtain ⟨k,l,h⟩ := power_in_double (n-r) (by omega)
  by_contra bad
  have odd : Odd r := Nat.not_even_iff_odd.mp bad
  have primeTo : r.Coprime (2^k) := odd.coprime_two_right.pow_right _
  have bound : 2*(n-r) ≤ m*(n-r) := Nat.mul_le_mul_right _ hm
  have e : ((n-r : ℕ) : ℤ) = (n : ℤ)-r := Nat.cast_sub (by omega)
  apply pass (2^k)
  · rw [← e]; exact_mod_cast l
  · rw [← e]; exact_mod_cast (lt_of_lt_of_le h bound)
  · exact_mod_cast primeTo.symm.gcd_eq_one

/-- Pick the unique representative of the inverse class in [n-r,n). -/
private theorem representative {a n r : ℤ} (hr : 0<r) (unit : IsCoprime a r) :
    ∃ b k : ℤ, n-r≤b ∧ b<n ∧ a*b=1+r*k ∧ IsCoprime b r := by
  obtain ⟨p,u,eq⟩ := unit
  let d := n-r
  let b := d+(p-d)%r
  let v := (p-d)/r
  have rem := Int.emod_add_ediv (p-d) r
  have repr : b=p-r*v := by dsimp [b,v]; omega
  have lo := Int.emod_nonneg (p-d) hr.ne'
  have hi := Int.emod_lt_of_pos (p-d) hr
  have inv : a*b=1+r*(-u-a*v) := by rw [repr]; linear_combination eq
  refine ⟨b,-u-a*v,?_,?_,inv,⟨a,u+a*v,?_⟩⟩
  · dsimp [b,d] at *; omega
  · dsimp [b,d] at *; omega
  · linear_combination inv

private theorem accel_nonmultiple {n r m : ℤ} (hr : 0<r) (rn : r<n) (hm : 0<m)
    (pass : GCDPass n r m) : ¬ n ∣ m*r := by
  obtain ⟨b,_,blo,bhi,_,unit⟩ := representative (a:=1) (n:=n) hr isCoprime_one_left
  have cap : m*(n-r)≤b := by
    by_contra! h
    exact pass b blo h (Int.isCoprime_iff_gcd_eq_one.mp unit)
  rintro ⟨k,eq⟩
  have pos := mul_pos hm (show 0<n-r by omega)
  have e : m*(n-r)=n*(m-k) := by linear_combination -eq
  rcases le_or_gt (m-k) 0 with c | c
  · have := mul_nonpos_of_nonneg_of_nonpos (show 0≤n by omega) c
    omega
  · have := mul_le_mul_of_nonneg_left (show 1≤m-k by omega) (show 0≤n by omega)
    nlinarith only [this,e,cap,bhi]

private theorem rescue_positive {n r m a : ℤ} {t : ℝ} {S : ℤ → Prop}
    (hr : 0<r) (rn : r<n) (hm : 0<m) (pass : GCDPass n r m)
    (unit : IsCoprime a r) (inserted : S (m*r))
    (kept : ∀ b : ℤ, n-r≤b → b<n → IsCoprime b r → S b)
    (sign : 0 ≤ (n : ℝ)*(a-r*t)) (near : (n : ℝ)*(a-r*t)≤1) :
    ∃ v, S v ∧ ∃ k, Band n v t k := by
  let z : ℝ := n*(a-r*t)
  have rr : (0 : ℝ)<r := by exact_mod_cast hr
  have nr : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have mr : (0 : ℝ)<m := by exact_mod_cast hm
  by_cases short : (m : ℝ)*z≤1
  · refine ⟨m*r,inserted,m*a,?_⟩
    have e : (n : ℝ)*((m*r : ℤ)*t-(m*a : ℤ)) = -((m : ℝ)*z) := by dsimp [z]; push_cast; ring
    unfold Band; rw [e,abs_neg,abs_of_nonneg (mul_nonneg mr.le sign)]
    exact short
  obtain ⟨b,k,bl,bh,inv,coprime⟩ := representative (n:=n) hr unit
  refine ⟨b,kept b bl bh coprime,k,?_⟩
  have slow : m*(n-r) ≤ b := by
    by_contra! h; exact pass b bl h (Int.isCoprime_iff_gcd_eq_one.mp coprime)
  have low : ((m : ℝ)*(n-r))*z ≤ b*z :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast slow) sign
  have positive : (0 : ℝ)<n-r := by exact_mod_cast (show 0<n-r by omega)
  have su := mul_le_mul_of_nonneg_right (show 1≤(m : ℝ)*z by linarith) positive.le
  have bh' : (b : ℝ)<n := by exact_mod_cast bh
  have bp : (0 : ℝ)≤b := by exact_mod_cast (show 0≤b by omega)
  have up : (b : ℝ)*z ≤ b*1 := mul_le_mul_of_nonneg_left near bp
  have ie : (a : ℝ)*b=1+r*k := by exact_mod_cast inv
  have e : (r : ℝ)*(n*(b*t-k))=n-b*z := by dsimp [z]; linear_combination (n : ℝ)*ie
  apply (mul_le_mul_left rr).mp
  change (r : ℝ)*|n*(b*t-k)| ≤ r*1
  rw [← abs_of_pos rr, ← abs_mul] -- combine the two factors on the left
  rw [abs_of_pos rr,e,abs_le]
  constructor <;> linarith only [low,su,up,bh',rr]

private theorem rescue {n r m a : ℤ} {t : ℝ} {S : ℤ → Prop}
    (hr : 0<r) (rn : r<n) (hm : 0<m) (pass : GCDPass n r m)
    (unit : IsCoprime a r) (inserted : S (m*r))
    (kept : ∀ b : ℤ, n-r≤b → b<n → IsCoprime b r → S b)
    (near : Band n r t a) : ∃ v, S v ∧ ∃ k, Band n v t k := by
  have bd := abs_le.mp near
  by_cases c : 0 ≤ (n : ℝ)*(a-r*t)
  · exact rescue_positive hr rn hm pass unit inserted kept c (by linarith only [bd.1])
  · obtain ⟨v,hv,k,hk⟩ := rescue_positive (t:= -t) (a:= -a) hr rn hm pass
        unit.neg_left inserted kept (by push_cast; linarith) (by push_cast; linarith only [bd.2])
    refine ⟨v,hv,-k,?_⟩
    have e : (n : ℝ)*(v*t-(-k : ℤ)) = -((n : ℝ)*(v*(-t)-k)) := by push_cast; ring
    unfold Band; rw [e,abs_neg]; exact hk

private theorem not_unit_even {a b : ℕ} (ha : Even a) (hb : Even b) :
    ¬ IsCoprime (a : ℤ) (b : ℤ) := by
  intro h
  have nat := Int.isCoprime_iff_nat_coprime.mp h
  have he : 2 ∣ a := even_iff_two_dvd.mp ha
  have hf : 2 ∣ b := even_iff_two_dvd.mp hb
  have z := Nat.dvd_gcd he hf
  have g : Nat.gcd a b=1 := nat
  rw [g] at z; omega

/-- Sufficiency of both Goddyn–Wong tests, for arbitrary runner count and
multipliers. A reduced Dirichlet approximant selects a covered old speed; if
it was removed, the inverse residue selects a retained speed or its new multiple. -/
theorem passing_accelerations_tight {n r s m l : ℕ} (hr : 0<r) (hs : 0<s)
    (rn : r<n) (sn : s<n) (hm : 2≤m) (hl : 2≤l)
    (pr : GCDPass n r m) (ps : GCDPass n s l) :
    Tight n (Modified n r s ((m : ℤ)*r) ((l : ℤ)*s)) := by
  have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have er := pass_even rn hm pr
  have es := pass_even sn hl ps
  have ri : (0 : ℤ)<r := by exact_mod_cast hr
  have si : (0 : ℤ)<s := by exact_mod_cast hs
  have rn' : (r : ℤ)<n := by exact_mod_cast rn
  have sn' : (s : ℤ)<n := by exact_mod_cast sn
  apply tight_of_covered_of_nonmultiples (by exact_mod_cast (show 0<n by omega))
  · intro t
    obtain ⟨q,close,den⟩ := Real.exists_rat_abs_sub_le_and_den_le t (n:=n-1) (by omega)
    have unit : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr q.reduced
    have dpos : (0 : ℝ)<q.den := by exact_mod_cast q.den_pos
    have ncast : ((n-1 : ℕ) : ℝ)+1=n := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [ncast, Rat.cast_def] at close
    have band : Band n q.den t q.num := by
      have lim := (le_div_iff₀ (mul_pos np dpos)).mp close
      have e : (n : ℝ)*(q.den*t-q.num)=(t-q.num/(q.den : ℝ))*(n*q.den) := by field_simp; ring
      unfold Band; push_cast; rw [e,abs_mul,abs_of_pos (mul_pos np dpos)]; exact lim
    by_cases dr : q.den=r
    · rw [dr] at band unit
      apply rescue ri rn' (by exact_mod_cast (show 0<m by omega)) pr unit (Or.inr (Or.inl rfl)) _ band
      intro b blo bh bu
      refine Or.inl ⟨by omega,bh,?_,?_⟩
      · rintro rfl; exact not_unit_even er er bu
      · rintro rfl; exact not_unit_even es er bu
    by_cases ds : q.den=s
    · rw [ds] at band unit
      apply rescue si sn' (by exact_mod_cast (show 0<l by omega)) ps unit (Or.inr (Or.inr rfl)) _ band
      intro b blo bh bu
      refine Or.inl ⟨by omega,bh,?_,?_⟩
      · rintro rfl; exact not_unit_even er es bu
      · rintro rfl; exact not_unit_even es es bu
    exact ⟨q.den,Or.inl ⟨by exact_mod_cast q.den_pos,by omega,by omega,by omega⟩,q.num,band⟩
  · intro v hv
    rcases hv with ⟨vp,vn,_,_⟩ | rfl | rfl
    · exact fun h => (not_lt_of_ge (Int.le_of_dvd vp h)) vn
    · exact accel_nonmultiple ri rn' (by exact_mod_cast (show 0<m by omega)) pr
    · exact accel_nonmultiple si sn' (by exact_mod_cast (show 0<l by omega)) ps

end LonelyRunner
