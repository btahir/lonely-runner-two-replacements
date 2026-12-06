import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace LonelyRunner

/-- The loss of a factor two occurs only at the prime 2. -/
theorem totient_square_bound (r : ℕ) : r ≤ 2*r.totient^2 := by
  suffices h : (Odd r → r ≤ r.totient^2) ∧ r ≤ 2*r.totient^2 from h.2
  induction r using Nat.recOnPosPrimePosCoprime with
  | h0 => simp
  | h1 => simp
  | hp p k prime hk =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ prime, pow_succ]
    have powpos : 1 ≤ p^k := Nat.pow_pos prime.pos
    by_cases two : p=2
    · subst p
      simp only [Nat.reduceSub, mul_one]
      constructor
      · intro odd
        obtain ⟨u,hu⟩ := odd
        omega
      · nlinarith [Nat.mul_le_mul_left (2^k) powpos]
    · have p3 : 3≤p := by have := prime.two_le; omega
      have sq : p ≤ (p-1)^2 := by
        have h : p-1+1=p := by omega
        nlinarith [Nat.mul_le_mul_left (p-1) (show 2 ≤ p-1 by omega)]
      have hp : p^k*p ≤ (p^k*(p-1))^2 := by
        calc p^k*p ≤ (p^k)^2*(p-1)^2 :=
               Nat.mul_le_mul (by nlinarith [Nat.mul_le_mul_left (p^k) powpos]) sq
             _ = _ := by ring
      exact ⟨fun _ => hp,by omega⟩
  | h a b _ _ cop ha hb =>
    rw [Nat.totient_mul cop, mul_pow]
    have eo : Odd a ∨ Odd b := by
      by_cases oa : a%2=1
      · exact Or.inl ⟨a/2,by omega⟩
      by_cases ob : b%2=1
      · exact Or.inr ⟨b/2,by omega⟩
      have ea : 2 ∣ a := ⟨a/2,by omega⟩
      have eb : 2 ∣ b := ⟨b/2,by omega⟩
      have bad := Nat.dvd_gcd ea eb
      rw [cop.gcd_eq_one] at bad
      omega
    constructor
    · intro odd
      have ho := Nat.odd_mul.mp odd
      exact Nat.mul_le_mul (ha.1 ho.1) (hb.1 ho.2)
    · rcases eo with o | o
      · nlinarith only [Nat.mul_le_mul (ha.1 o) hb.2]
      · nlinarith only [Nat.mul_le_mul ha.2 (hb.1 o)]

/-- In a complete residue interval a fixed j>0 can hit at most j residues b.
Writing j*b-w=r*k, map each solution to k modulo j. -/
theorem residue_fiber_bound {r d : ℕ} {j w : ℤ} (hr : 0<r) (hj : 0<j) :
    ((Finset.Ico d (d+r)).filter (fun b : ℕ => (r : ℤ) ∣ j*b-w)).card ≤ j.toNat := by
  let f := fun b : ℕ => (((j*b-w)/(r : ℤ)) % j).toNat
  have h : ((Finset.Ico d (d+r)).filter (fun b : ℕ => (r : ℤ) ∣ j*b-w)).card ≤
      (Finset.range j.toNat).card := by
    apply Finset.card_le_card_of_injOn f
    · intro b _
      apply Finset.mem_range.mpr
      dsimp [f]
      have := Int.emod_lt_of_pos ((j*(b : ℤ)-w)/r) hj
      omega
    · intro b hb c hc eq
      obtain ⟨hb,db⟩ := Finset.mem_filter.mp hb
      obtain ⟨hc,dc⟩ := Finset.mem_filter.mp hc
      obtain ⟨bl,bh⟩ := Finset.mem_Ico.mp hb
      obtain ⟨cl,ch⟩ := Finset.mem_Ico.mp hc
      obtain ⟨u,hu⟩ := db
      obtain ⟨v,hv⟩ := dc
      have rr : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
      simp only [f,hu,hv,Int.mul_ediv_cancel_left _ rr] at eq
      have eu := Int.emod_add_ediv u j
      have ev := Int.emod_add_ediv v j
      have ru := Int.emod_nonneg u hj.ne'
      have rv := Int.emod_nonneg v hj.ne'
      have un : u-v = j*(u/j-v/j) := by rw [mul_sub]; omega
      have cross : j*((b : ℤ)-c) = j*((r : ℤ)*(u/j-v/j)) := by
        linear_combination hu - hv + (r : ℤ)*un
      have e := mul_left_cancel₀ hj.ne' cross
      rcases lt_trichotomy (u/j-v/j) 0 with neg | zero | pos
      · have t := mul_le_mul_of_nonneg_left (show u/j-v/j ≤ -1 by omega)
            (show (0 : ℤ) ≤ r by positivity)
        omega
      · rw [zero,mul_zero] at e; omega
      · have t := mul_le_mul_of_nonneg_left (show 1 ≤ u/j-v/j by omega)
            (show (0 : ℤ) ≤ r by positivity)
        omega
  simpa using h

end LonelyRunner
