import LonelyRunner.Residues
import LonelyRunner.Counting

namespace LonelyRunner

/-- The first power to reach d lies below p*d. -/
private theorem power_window (p d : ℕ) (hp : 2≤p) (hd : 0<d) :
    ∃ k : ℕ, d≤p^k ∧ p^k<p*d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases z : d=0
    · subst d; exact ⟨0,by simp,by simpa using hp⟩
    obtain ⟨k,lo,hi⟩ := ih (by omega)
    by_cases next : d+1≤p^k
    · exact ⟨k,next,lt_trans hi (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))⟩
    · have eq : p^k=d := by omega
      refine ⟨k+1,?_,?_⟩ <;> rw [pow_succ,eq] <;> nlinarith

theorem passing_prime_divides {n q l p : ℕ} (qn : q<n) (pp : p.Prime) (pl : p≤l)
    (pass : GCDPass n q l) : p ∣ q := by
  obtain ⟨k,lo,hi⟩ := power_window p (n-q) pp.two_le (by omega)
  by_contra bad
  have e : ((n-q : ℕ) : ℤ)=(n : ℤ)-q := Nat.cast_sub (by omega)
  apply pass ((p^k : ℕ) : ℤ)
  · rw [← e]; exact_mod_cast lo
  · rw [← e]; exact_mod_cast hi.trans_le (Nat.mul_le_mul_right _ pl)
  · exact_mod_cast (pp.coprime_pow_of_not_dvd (m:=k) bad).symm.gcd_eq_one

/-- Both removals in a covered pair are even when the residue comparison is
valid, including the case where the smaller removal's gcd test fails. -/
theorem even_under_size {n r q m l : ℕ} {T : ℤ} (hr : 0<r) (rq : r<q) (qn : q<n)
    (half : n≤2*r) (hm : 2≤m) (hl : 2≤l) (md : (m : ℤ)*(n-r)≤T) (le : (l : ℤ)*(n-q)≤T)
    (size : 2*T^2+T<r) (cov : Covered n (Modified n r q ((m : ℤ)*r) ((l : ℤ)*q))) :
    Even r ∧ Even q := by
  have pass := larger_passes (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hm) (by exact_mod_cast hl) md le size cov
  have eq := passing_prime_divides qn Nat.prime_two hl pass
  refine ⟨?_,even_iff_two_dvd.mpr eq⟩
  by_contra bad
  have odd := Nat.not_even_iff_odd.mp bad
  have de : ((n-r : ℕ) : ℤ)=(n : ℤ)-r := Nat.cast_sub (by omega)
  have qe : ((q-r : ℕ) : ℤ)=(q : ℤ)-r := Nat.cast_sub (by omega)
  obtain ⟨k,lo,hi⟩ := power_window 2 (n-r) (by decide) (by omega)
  let P := 2^k
  have primeTo : r.Coprime P := odd.coprime_two_right.pow_right _
  have unit : IsCoprime (P : ℤ) (r : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    exact primeTo.symm
  obtain ⟨j,_,je,eb,_⟩ := failed_unit_eq (by omega) (by omega) (by exact_mod_cast rq.ne)
    (by exact_mod_cast half) (by exact_mod_cast hm) (by exact_mod_cast hl) md le size
    (by rw [← de]; exact_mod_cast lo) (by rw [← de]; exact_mod_cast hi.trans_le (Nat.mul_le_mul_right _ hm))
    unit cov (by omega)
  have di : (P : ℤ) ∣ (l : ℤ)*(q-r) := ⟨j,by rw [← je,mul_comm]⟩
  rw [← qe] at di
  have dn : P ∣ l*(q-r) := by exact_mod_cast di
  have Hodd : Odd (q-r) := by
    obtain ⟨a,ha⟩ := eq
    obtain ⟨b,hb⟩ := odd
    exact ⟨a-b-1,by omega⟩
  have cp : P.Coprime (q-r) := (Hodd.coprime_two_right.pow_right k).symm
  have pl := Nat.le_of_dvd (show 0<l by omega) (cp.dvd_of_dvd_mul_right dn)
  have e2 : 2≤n-q := by
    by_contra! bad
    have e : (n : ℤ)-q=1 := by omega
    exact pass 1 (by omega) (by rw [e,mul_one]; omega) (by simp)
  have e' : (2 : ℤ)≤n-q := by omega
  have bound := mul_le_mul_of_nonneg_left e' (show (0 : ℤ)≤l by omega)
  omega

/-- The five-unit threshold used in the finite reduction, for all r≥13. -/
theorem five_units {r : ℕ} (large : 13≤r) : 5≤r.totient := by
  by_cases small : r<51
  · have finite : ∀ i : Fin 51, 13 ≤ i.val → 5 ≤ i.val.totient := by decide +kernel
    exact finite ⟨r,small⟩ large
  · have h := totient_square_bound r
    by_contra! bad
    interval_cases h' : r.totient <;> omega

end LonelyRunner
