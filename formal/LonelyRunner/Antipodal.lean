import LonelyRunner.LowerTests

namespace LonelyRunner

/-- Two test indices sum to zero modulo r. The shorter 1/2 to 3/5 window
allows explicit indices near 3r/2 or 2r in the difficult middle range. -/
theorem opposite_full_tests {n r : ℤ} (hr : 0<r) (big : 34≤r ∨ 3*r≤n) (half : 2*r<n) :
    ∃ b c, FullTest n r b ∧ FullTest n r c ∧ r ∣ b+c := by
  by_cases high : 3*r≤n
  · let d := n-r
    let b := d+((1-d)%r)
    let c := d+((-1-d)%r)
    have hr : 0<r := by omega
    have bounds (w : ℤ) : d≤d+(w-d)%r ∧ d+(w-d)%r<n := by
      have := Int.emod_nonneg (w-d) hr.ne'
      have := Int.emod_lt_of_pos (w-d) hr
      dsimp [d] at *; omega
    have eb := Int.emod_add_ediv (1-d) r
    have ec := Int.emod_add_ediv (-1-d) r
    obtain ⟨bl,bh⟩ := bounds 1
    obtain ⟨cl,ch⟩ := bounds (-1)
    refine ⟨b,c,⟨bl,bh,by dsimp [b]; omega,1,-((1-d)/r),?_⟩,
      ⟨cl,ch,by dsimp [c]; omega,-1,(-1-d)/r,?_⟩,⟨-((1-d)/r)-((-1-d)/r),?_⟩⟩
    · dsimp [b]; linear_combination eb
    · dsimp [c]; linear_combination -ec
    · dsimp [b,c]; linear_combination eb + ec
  · have big : 34≤r := big.resolve_right high
    suffices h : ∃ b K p u : ℤ, p*b=1+r*u ∧
        n-r≤b ∧ b<n ∧ 3*b≤5*(n-r) ∧
        n-r≤K*r-b ∧ K*r-b<n ∧ 3*(K*r-b)≤5*(n-r) by
      obtain ⟨b,K,p,u,inv,h1,h2,h3,h4,h5,h6⟩ := h
      exact ⟨b,K*r-b,⟨h1,h2,h3,p,u,inv⟩,
        ⟨h4,h5,h6,-p,u-p*K,by linear_combination inv⟩,K,by ring⟩
    by_cases mid : 4*(n-2*r)≥r
    · exact ⟨2*r-1,4,-1,-2,by ring,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · by_cases odd : r%2=1
      · let b := (3*r-1)/2
        refine ⟨b,3,-2,-3,?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp [b] <;> omega
      · by_cases four : r%4=0
        · let a := r/4
          have e : r=4*a := by dsimp [a]; omega
          refine ⟨6*a-1,3,6*a-1,9*a-3,?_,?_,?_,?_,?_,?_,?_⟩
          · rw [e]; ring
          all_goals omega
        · let a := r/8
          rcases (show r=8*a+2 ∨ r=8*a+6 by dsimp [a]; omega) with e | e
          · refine ⟨12*a+1,3,1+6*a,9*a,?_,?_,?_,?_,?_,?_,?_⟩
            · rw [e]; ring
            all_goals omega
          · refine ⟨12*a+7,3,-(1+2*(3*a+2)),-3*(3*a+2),?_,?_,?_,?_,?_,?_,?_⟩
            · rw [e]; ring
            all_goals omega

/-- Above the cutoff, a covered lower-half modification cannot have y>20r.
Opposite tests force r to divide a positive sum of two small band indices. -/
theorem fast_case_excluded {n r s x y : ℤ} (large : 122<n) (hr : 0<r) (half : 2*r<n)
    (hx : n≤x) (hxy : x≤y) (fast : 20*r<y) : ¬ Covered n (Modified n r s x y) := by
  intro cov
  obtain ⟨b,c,tb,tc,K,hK⟩ := opposite_full_tests hr (by omega) half
  obtain ⟨p,u,inv⟩ := tb.inverse
  obtain ⟨i,ip,isize,a,ea⟩ := full_slow_residue (by omega) hr half hx fast tb cov
  obtain ⟨j,jp,jsize,B,eB⟩ := full_slow_residue (by omega) hr half hx fast tc cov
  have dvd : r ∣ i+j := by
    refine ⟨p*(a-B+j*K)-u*(i+j),?_⟩
    linear_combination p*ea - p*eB + (p*j)*hK - (i+j)*inv
  have bound := Int.le_of_dvd (show 0<i+j by omega) dvd
  have slow := full_slow_bound (by omega) hr half hx hxy tb cov
  have npos : 0<n := by omega
  nlinarith only [isize,jsize,slow,mul_le_mul_of_nonneg_left bound npos.le,
    mul_pos (show 0<n-122 by omega) hr]

end LonelyRunner
