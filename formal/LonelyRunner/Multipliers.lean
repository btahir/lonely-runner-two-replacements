import LonelyRunner.PrimeTests

namespace LonelyRunner

set_option maxHeartbeats 800000 in
/-- The only possible multipliers for a failed smaller gcd test in the
large-size regime are 2 and 3. The deficit difference has the form 2*g. -/
theorem forced_multipliers {n r q m l b : ℕ} {T : ℤ} (hr : 0<r) (rq : r<q) (qn : q<n)
    (half : n≤2*r) (hm : 2≤m) (hl : 2≤l) (md : (m : ℤ)*(n-r)≤T) (le : (l : ℤ)*(n-q)≤T)
    (size : 2*T^2+T<r) (cov : Covered n (Modified n r q ((m : ℤ)*r) ((l : ℤ)*q)))
    (lo : n-r≤b) (hi : b<m*(n-r)) (unit : b.Coprime r) :
    m=2 ∧ l=3 ∧ ∃ g, q-r=2*g ∧ 3*(n-q)≤g ∧ g.Coprime q := by
  let H := q-r
  let e := n-q
  have Hp : 0<H := by dsimp [H]; omega
  have ep : 0<e := by dsimp [e]; omega
  have form : q=r+H := by dsimp [H]; omega
  have d : n-r=H+e := by dsimp [H,e]; omega
  have pass := larger_passes (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hm) (by exact_mod_cast hl) md le size cov
  obtain ⟨er,eq⟩ := even_under_size hr rq qn half hm hl md le size cov
  have de : ((n-r : ℕ) : ℤ)=(n : ℤ)-r := Nat.cast_sub (by omega)
  have qe : (H : ℤ)=(q : ℤ)-r := Nat.cast_sub (by omega)
  have ee : (e : ℤ)=(n : ℤ)-q := Nat.cast_sub (by omega)
  have test (v : ℕ) (lo : n-r≤v) (hi : v<m*(n-r)) (uv : v.Coprime r) :
      ∃ j : ℕ, j*v=l*H ∧ l*e≤v ∧ m*j<l+m := by
    obtain ⟨j,jp,je,eb,mj⟩ := failed_unit_eq (b:=(v : ℤ)) (by omega) (by omega) (by exact_mod_cast rq.ne)
      (by exact_mod_cast half) (by exact_mod_cast hm) (by exact_mod_cast hl) md le size
      (by rw [← de]; exact_mod_cast lo) (by rw [← de]; exact_mod_cast hi)
      (Int.isCoprime_iff_nat_coprime.mpr uv) cov (by omega)
    lift j to ℕ using jp.le
    rw [← qe] at je
    rw [← ee] at eb
    exact ⟨j,by exact_mod_cast je,by exact_mod_cast eb,by exact_mod_cast mj⟩
  obtain ⟨j,je,eb,_⟩ := test b lo hi unit
  let g := b.gcd H
  let a := H/g
  let B := b/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ Hp
  have gh : g ∣ H := Nat.gcd_dvd_right ..
  have gb : g ∣ b := Nat.gcd_dvd_left ..
  have ga : g*a=H := Nat.mul_div_cancel' gh
  have gB : g*B=b := Nat.mul_div_cancel' gb
  have cop : B.Coprime a := Nat.coprime_div_gcd_div_gcd gp
  have ap : 0<a := by
    apply Nat.pos_of_ne_zero
    intro z
    have : a=0 := by omega
    rw [this,mul_zero] at ga; omega
  have Bp : 0<B := by
    apply Nat.pos_of_ne_zero
    intro z
    have : B=0 := by omega
    rw [this,mul_zero] at gB; omega
  have Bl : B ∣ l := by
    apply cop.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left gp
    refine ⟨j,?_⟩
    calc g*(l*a) = l*(g*a) := by ring
         _ = j*b := by rw [ga,je]
         _ = g*B*j := by rw [gB]; ring
  have Blim := Nat.le_of_dvd (by omega : 0<l) Bl
  have eg : e≤g := by
    apply le_of_not_gt
    intro bad
    have h := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<l)
    nlinarith only [h,eb,gB,Nat.mul_le_mul_left g Blim]
  have gr : g.Coprime r := unit.coprime_dvd_left gb
  have gq : g.Coprime q := by rw [form,Nat.coprime_add_iff_left gh]; exact gr
  have eg' : l*e≤g := by
    apply le_of_not_gt
    intro bad
    exact pass g (by rw [← ee]; exact_mod_cast eg) (by rw [← ee]; exact_mod_cast bad) (by
      exact_mod_cast gq.gcd_eq_one)
  have alt : a<B := by
    apply lt_of_not_ge
    intro bad
    have h := Nat.mul_le_mul_left g bad
    omega
  have apr : (a+1).Coprime r := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨p,pp,pa,pr⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have pl := (Nat.le_of_dvd (by omega : 0<a+1) pa).trans (show a+1≤l by omega)
    have pq := passing_prime_divides qn pp pl pass
    have ph : p ∣ H := Nat.dvd_sub pq pr
    rw [← ga] at ph
    rcases pp.dvd_mul.mp ph with pg|pA
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pg,pr⟩) gr
    · have one : p ∣ 1 := by simpa using Nat.dvd_sub pa pA
      exact pp.not_dvd_one one
  let v := g*(a+1)
  have vv : v=H+g := by dsimp [v]; rw [Nat.mul_add,Nat.mul_one,ga]
  have vb : v≤b := by rw [← gB]; exact Nat.mul_le_mul_left _ alt
  obtain ⟨i,ie,_,mi⟩ := test v (by omega) (vb.trans_lt hi) (Nat.coprime_mul_iff_left.mpr ⟨gr,apr⟩)
  have ia : i*(a+1)=l*a := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc g*(i*(a+1)) = i*v := by dsimp [v]; ring
         _ = l*(g*a) := by rw [ga,ie]
         _ = g*(l*a) := by ring
  have al : a+1 ∣ l := by
    apply (show (a+1).Coprime a by simp).dvd_of_dvd_mul_right
    exact ⟨i,by rw [← ia]; ring⟩
  obtain ⟨k,lk⟩ := al
  have kp : 0<k := by
    apply Nat.pos_of_ne_zero
    intro z
    have : k=0 := by omega
    rw [this,mul_zero] at lk; omega
  have ik : i=k*a := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0<a+1)
    rw [ia,lk]; ring
  have evenH : Even H := by
    obtain ⟨R,hR⟩ := er
    obtain ⟨Q,hQ⟩ := eq
    exact ⟨Q-R,by dsimp [H]; omega⟩
  have evenA : 2 ∣ a := by
    have h := even_iff_two_dvd.mp evenH
    rw [← ga] at h
    refine (Nat.prime_two.dvd_mul.mp h).resolve_left ?_
    intro h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,h,even_iff_two_dvd.mp er⟩) gr
  have a2 : 2≤a := by omega
  -- Write l=k(a+1) and i=ka. The strict endpoint bound leaves m=a=2 and k=1.
  rw [ik,lk] at mi
  have bound : ((m : ℤ)-1)*(a-1)<2 := by
    have mii : (m : ℤ)*(k*a)<(a+1)*k+m := by exact_mod_cast mi
    have t := mul_nonneg (show (0 : ℤ)≤k-1 by omega)
      (show (0 : ℤ)≤(m-1)*(a : ℤ)-1 by nlinarith only [show (2 : ℤ)≤a by omega,mul_nonneg (show (0 : ℤ)≤m-2 by omega) (show (0 : ℤ)≤a by omega)])
    nlinarith only [t,mii]
  have mm : m=2 := by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℤ)≤a-1 by omega) (show (0 : ℤ)≤m-1 by omega)
    nlinarith only [h,bound,show (2 : ℤ)≤m by omega]
  have aa : a=2 := by rw [mm] at bound; omega
  rw [aa,mm] at mi
  have kk : k=1 := by omega
  have ll : l=3 := by rw [lk,aa,kk]
  exact ⟨mm,ll,g,by dsimp [H] at ga; rw [aa] at ga; omega,by simpa [ll] using eg',gq⟩

end LonelyRunner
