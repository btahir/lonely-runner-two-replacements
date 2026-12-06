import LonelyRunner.Multipliers
import Mathlib.Tactic.NormNum.Prime

namespace LonelyRunner

/-- Two odd primes in [e,3e) whose ratio is between 3/2 and 2. -/
def PrimeWindow (e : ℕ) : Prop :=
  ∃ A B : ℕ, A.Prime ∧ B.Prime ∧ 2<A ∧ A<B ∧ e≤A ∧ B<3*e ∧ 3*A≤2*B ∧ B≤2*A

private theorem scaled_hit {A B : ℕ} (ap : 0<A) (ab : A<B) (lo : 3*A≤2*B) (hi : B≤2*A)
    (d : ℕ) (ad : A≤d) : ∃ k : ℕ,
    (d≤A*3^k ∧ A*3^k<2*d) ∨ (d≤B*3^k ∧ B*3^k<2*d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases start : A=d+1
    · exact ⟨0,Or.inl (by simp; omega)⟩
    obtain ⟨k,h|h⟩ := ih (by omega)
    · by_cases next : d+1≤A*3^k
      · exact ⟨k,Or.inl ⟨next,by omega⟩⟩
      have eq : A*3^k=d := by omega
      have h1 := Nat.mul_lt_mul_of_pos_right ab (by positivity : 0<3^k)
      have h2 := Nat.mul_le_mul_right (3^k) hi
      exact ⟨k,Or.inr ⟨by omega,by nlinarith only [h2,eq]⟩⟩
    · by_cases next : d+1≤B*3^k
      · exact ⟨k,Or.inr ⟨next,by omega⟩⟩
      have eq : B*3^k=d := by omega
      have h1 := Nat.mul_lt_mul_of_pos_right (show B<3*A by omega) (by positivity : 0<3^k)
      have h2 := Nat.mul_le_mul_right (3^k) lo
      refine ⟨k+1,Or.inl ?_⟩; rw [pow_succ]
      constructor <;> nlinarith only [h1,h2,eq]

/-- A prime-window witness closes the remaining large-size gcd test. -/
theorem smaller_passes_of_prime_window {n r q m l : ℕ} {T : ℤ} (hr : 0<r) (rq : r<q) (qn : q<n)
    (half : n≤2*r) (hm : 2≤m) (hl : 2≤l) (md : (m : ℤ)*(n-r)≤T) (le : (l : ℤ)*(n-q)≤T)
    (size : 2*T^2+T<r) (cov : Covered n (Modified n r q ((m : ℤ)*r) ((l : ℤ)*q)))
    (window : PrimeWindow (n-q)) : GCDPass n r m := by
  intro b blo bhi failed
  have de : ((n-r : ℕ) : ℤ)=(n : ℤ)-r := Nat.cast_sub (by omega)
  have ee : ((n-q : ℕ) : ℤ)=(n : ℤ)-q := Nat.cast_sub (by omega)
  lift b to ℕ using (by omega)
  rw [← de] at blo bhi
  have ub : b.Coprime r := by exact_mod_cast failed
  obtain ⟨mm,ll,g,H,eg,gq⟩ := forced_multipliers hr rq qn half hm hl md le size cov
    (by exact_mod_cast blo) (by exact_mod_cast bhi) ub
  subst m; subst l
  have pass := larger_passes (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) md le size cov
  have three : 3 ∣ q := passing_prime_divides qn Nat.prime_three (by decide) pass
  obtain ⟨A,B,pa,pb,a2,ab,ae,be,lo,hi⟩ := window
  have inQ (p : ℕ) (prime : p.Prime) (pl : n-q≤p) (pu : p<3*(n-q)) : p ∣ q := by
    apply Classical.byContradiction
    intro bad
    exact pass p (by rw [← ee]; exact_mod_cast pl) (by rw [← ee]; exact_mod_cast pu)
      (by exact_mod_cast (prime.coprime_iff_not_dvd.mpr bad).gcd_eq_one)
  have unit (p : ℕ) (prime : p.Prime) (p2 : 2<p) (pq : p ∣ q) : p.Coprime r ∧ p.Coprime g := by
    have pg : ¬ p ∣ g := fun pg => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,pg,pq⟩) gq
    refine ⟨prime.coprime_iff_not_dvd.mpr (fun pr => ?_),prime.coprime_iff_not_dvd.mpr pg⟩
    have ph := Nat.dvd_sub pq pr
    rw [H] at ph
    exact (prime.dvd_mul.mp ph).elim (fun z => (not_le_of_gt p2) (Nat.le_of_dvd (by decide) z)) pg
  have ar := unit A pa a2 (inQ A pa ae (by omega))
  have br := unit B pb (by omega) (inQ B pb (by omega) be)
  have tr := unit 3 Nat.prime_three (by decide) three
  obtain ⟨k,h⟩ := scaled_hit (by omega) ab lo hi (n-r) (by omega)
  have exclude (v : ℕ) (vlo : n-r≤v) (vhi : v<2*(n-r)) (vr : v.Coprime r) (vg : v.Coprime g) : False := by
    obtain ⟨j,_,je,_,_⟩ := failed_unit_eq (b:=(v : ℤ)) (by omega) (by omega) (by exact_mod_cast rq.ne)
      (by exact_mod_cast half) (by decide) (by decide) md le size
      (by rw [← de]; exact_mod_cast vlo) (by rw [← de]; exact_mod_cast vhi)
      (Int.isCoprime_iff_nat_coprime.mpr vr) cov (by omega)
    have h : (q : ℤ)-r=2*g := by omega
    have dvd : (v : ℤ) ∣ 6*g := ⟨j,by rw [h] at je; norm_num at je; linarith only [je]⟩
    have nat : v ∣ 6*g := by exact_mod_cast dvd
    have v6 := Nat.le_of_dvd (by decide : 0<6) (vg.dvd_of_dvd_mul_right nat)
    omega
  rcases h with h|h
  · exact exclude _ h.1 h.2 (Nat.coprime_mul_iff_left.mpr ⟨ar.1,tr.1.pow_left k⟩)
      (Nat.coprime_mul_iff_left.mpr ⟨ar.2,tr.2.pow_left k⟩)
  · exact exclude _ h.1 h.2 (Nat.coprime_mul_iff_left.mpr ⟨br.1,tr.1.pow_left k⟩)
      (Nat.coprime_mul_iff_left.mpr ⟨br.2,tr.2.pow_left k⟩)

private theorem window_from_pair {e A B : ℕ} (lo : B/3<e) (hi : e≤A)
    (pair : A.Prime ∧ B.Prime ∧ 2<A ∧ A<B ∧ 3*A≤2*B ∧ B≤2*A) : PrimeWindow e :=
  ⟨A,B,pair.1,pair.2.1,pair.2.2.1,pair.2.2.2.1,hi,by omega,pair.2.2.2.2⟩

set_option maxHeartbeats 2000000 in
/-- Overlapping integer intervals certified by explicit prime pairs cover all
deficits through the 30720 bound used in Part II. -/
theorem primeWindow_finite {e : ℕ} (lo : 2≤e) (hi : e≤30720) : PrimeWindow e := by
  by_cases bound3 : e≤3
  · exact window_from_pair (B:=5) (by omega) bound3 (by norm_num)
  by_cases bound7 : e≤7
  · exact window_from_pair (B:=11) (by omega) bound7 (by norm_num)
  by_cases bound13 : e≤13
  · exact window_from_pair (B:=23) (by omega) bound13 (by norm_num)
  by_cases bound23 : e≤23
  · exact window_from_pair (B:=41) (by omega) bound23 (by norm_num)
  by_cases bound47 : e≤47
  · exact window_from_pair (B:=71) (by omega) bound47 (by norm_num)
  by_cases bound89 : e≤89
  · exact window_from_pair (B:=139) (by omega) bound89 (by norm_num)
  by_cases bound179 : e≤179
  · exact window_from_pair (B:=269) (by omega) bound179 (by norm_num)
  by_cases bound347 : e≤347
  · exact window_from_pair (B:=523) (by omega) bound347 (by norm_num)
  by_cases bound691 : e≤691
  · exact window_from_pair (B:=1039) (by omega) bound691 (by norm_num)
  by_cases bound1373 : e≤1373
  · exact window_from_pair (B:=2069) (by omega) bound1373 (by norm_num)
  by_cases bound2731 : e≤2731
  · exact window_from_pair (B:=4111) (by omega) bound2731 (by norm_num)
  by_cases bound5449 : e≤5449
  · exact window_from_pair (B:=8191) (by omega) bound5449 (by norm_num)
  by_cases bound10891 : e≤10891
  · exact window_from_pair (B:=16349) (by omega) bound10891 (by norm_num)
  by_cases bound21767 : e≤21767
  · exact window_from_pair (B:=32653) (by omega) bound21767 (by norm_num)
  exact window_from_pair (A:=43517) (B:=65293) (by omega) (by omega) (by norm_num)

/-- Precise use of Nagura's prime-interval estimate. It is an explicit premise
here, so every unconditional theorem above and below has a visible boundary. -/
theorem primeWindow_of_nagura {e : ℕ} (he : 2≤e)
    (nagura : ∀ k : ℕ, 25≤k → ∃ p : ℕ, p.Prime ∧ k<p ∧ 5*p<6*k) : PrimeWindow e := by
  by_cases finite : e≤30720
  · exact primeWindow_finite he finite
  obtain ⟨A,ap,al,ah⟩ := nagura e (by omega)
  obtain ⟨B,bp,bl,bh⟩ := nagura ((3*A+1)/2) (by omega)
  exact ⟨A,B,ap,bp,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- Complete equivalence assuming the prime interval at the actual deficit. -/
theorem upper_gcd_iff_of_window {n r q m l : ℕ} {T : ℤ} (hr : 0<r) (rq : r<q) (qn : q<n)
    (half : n≤2*r) (hm : 2≤m) (hl : 2≤l) (md : (m : ℤ)*(n-r)≤T) (le : (l : ℤ)*(n-q)≤T)
    (size : 2*T^2+T<r) (supply : 2≤n-q → PrimeWindow (n-q)) :
    Covered n (Modified n r q ((m : ℤ)*r) ((l : ℤ)*q)) ↔ GCDPass n r m ∧ GCDPass n q l := by
  constructor
  · intro cov
    have pass := larger_passes (by omega) (by omega) (by omega) (by omega)
      (by exact_mod_cast hm) (by exact_mod_cast hl) md le size cov
    have e2 : 2≤n-q := by
      apply le_of_not_gt
      intro bad
      have e : (n : ℤ)-q=1 := by omega
      exact pass 1 (by omega) (by rw [e,mul_one]; omega) (by simp)
    exact ⟨smaller_passes_of_prime_window hr rq qn half hm hl md le size cov
      (supply e2),pass⟩
  · rintro ⟨a,b⟩
    exact (passing_accelerations_tight hr (by omega) (by omega) qn hm hl a b).1

/-- Complete equivalence for aligned accelerations satisfying the size condition,
when the larger deletion is within 30720 of n. -/
theorem upper_gcd_iff_of_size {n r q m l : ℕ} {T : ℤ} (hr : 0<r) (rq : r<q) (qn : q<n)
    (half : n≤2*r) (hm : 2≤m) (hl : 2≤l) (md : (m : ℤ)*(n-r)≤T) (le : (l : ℤ)*(n-q)≤T)
    (size : 2*T^2+T<r) (deficit : n-q≤30720) :
    Covered n (Modified n r q ((m : ℤ)*r) ((l : ℤ)*q)) ↔ GCDPass n r m ∧ GCDPass n q l :=
  upper_gcd_iff_of_window hr rq qn half hm hl md le size (fun e2 => primeWindow_finite e2 deficit)

/-- Equation (3) in the PDF is sufficient for the residue comparison above. -/
theorem paper_size_implies_residue_bound {n r m T : ℤ} (rn : r<n) (hm : 2≤m)
    (md : m*(n-r)≤T) (paper : 2*T^2+T<n-T/2) : 2*T^2+T<r := by
  have d := mul_le_mul_of_nonneg_right hm (show 0≤n-r by omega)
  omega

end LonelyRunner
