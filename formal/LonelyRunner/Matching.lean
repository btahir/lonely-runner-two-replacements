import LonelyRunner.Endpoints

namespace LonelyRunner

private theorem short_unit {n r : ℤ} (rr : 12<r) (rn : r<n) (half : n≤2*r) :
    ∃ b p u : ℤ, n-r≤b ∧ b<n ∧ 2*b≤2*(n-r)+r+4 ∧ p*b=1+r*u := by
  have mid : ∃ b p u : ℤ, r≤2*b ∧ 2*b≤r+4 ∧ p*b=1+r*u := by
    by_cases odd : r%2=1
    · exact ⟨(r+1)/2,2,1,by omega,by omega,by omega⟩
    by_cases four : r%4=0
    · let a := r/4
      have e : r=4*a := by dsimp [a]; omega
      exact ⟨2*a+1,2*a+1,a+1,by omega,by omega,by rw [e]; ring⟩
    let a := r/8
    rcases (show r=8*a+2 ∨ r=8*a+6 by dsimp [a]; omega) with e | e
    · exact ⟨4*a+3,2*a+1,a+1,by omega,by omega,by rw [e]; ring⟩
    · exact ⟨4*a+5,-(2*a+1),-(a+1),by omega,by omega,by rw [e]; ring⟩
  obtain ⟨b,p,u,l,h,inv⟩ := mid
  by_cases bl : n-r≤b
  · exact ⟨b,p,u,bl,by omega,by omega,inv⟩
  by_cases edge : n=2*r
  · exact ⟨r+1,1,1,by omega,by omega,by omega,by ring⟩
  · exact ⟨r-1,-1,-1,by omega,by omega,by omega,by ring⟩

/-- A minimum inserted multiple of the smaller upper-half removal cannot also
be a multiple of the larger removal. The small sizes are handled by the census. -/
theorem distinct_minimum {n r q m y : ℤ} (large : 25<n) (half : n≤2*r)
    (rq : r<q) (qn : q<n) (hm : 0<m) (hy : 0<y)
    (minimal : r ∣ y → m*r<y) (cov : Covered n (Modified n r q (m*r) y)) :
    ¬ q ∣ m*r := by
  rintro ⟨k,eq⟩
  have rp : 0<r := by omega
  have qp : 0<q := by omega
  have ksmall : k<m := by
    by_contra! bad
    have h := mul_le_mul_of_nonneg_left bad qp.le
    linarith only [h,eq,mul_lt_mul_of_pos_left rq hm]
  have kp : 0<k := by
    by_contra! bad
    linarith only [mul_nonpos_of_nonneg_of_nonpos qp.le bad,eq,mul_pos hm rp]
  have m3 : 3≤m := by
    by_contra! bad
    have e : m=2 := by omega
    have f : k=1 := by omega
    rw [e,f] at eq; omega
  have big : n+2≤m*(n-r) := by
    have h := mul_le_mul_of_nonneg_left (show 1≤m-k by omega) qp.le
    have h' := mul_le_mul_of_nonneg_right m3 (show 0≤n-q by omega)
    linarith only [h,h',eq,show q+1≤n by omega]
  have nr : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rr : (0 : ℝ)<r := by exact_mod_cast rp
  have mr : (0 : ℝ)<m := by exact_mod_cast hm
  have yr : (0 : ℝ)<y := by exact_mod_cast hy
  have h3 : (3 : ℝ)≤m := by exact_mod_cast m3
  have hn : (25 : ℝ)<n := by exact_mod_cast large
  have hrn : (r : ℝ)<n := by exact_mod_cast (show r<n by omega)
  have bg : (n : ℝ)+2≤m*(n-r) := by exact_mod_cast big
  -- Use H=(1+δ)/m. The two endpoint tests have the same index.
  have test (b p u : ℤ) (bl : n-r≤b) (inv : p*b=1+r*u)
      (δ : ℝ) (dp : 0<δ) (dc : δ≤1) (bc : (b : ℝ)*(1+δ)≤m*(n-r)) :
      ∃ j : ℤ, r ∣ j*b-y ∧ |(n : ℝ)*j-y/m|≤r ∧ |(n : ℝ)*j-y*((1+δ)/m)|≤r := by
    obtain ⟨j,dvd,l,h⟩ := upper_endpoint_test (b:=b) (p:=p) (u:=u)
      (L:=1/(m : ℝ)) (H:=(1+δ)/(m : ℝ)) (by omega) rp (by omega) half hm hy bl inv
      ((div_lt_div_iff_of_pos_right mr).2 (by linarith))
      (by simp [mr.ne']) (by field_simp; linarith)
      ((div_le_iff₀ mr).2 (by linarith)) (by
        push_cast; rw [← mul_div_assoc]; exact (div_le_iff₀ mr).2 (by linarith only [bc])) cov
    exact ⟨j,dvd,by simpa only [div_eq_mul_inv,one_mul] using l,h⟩
  obtain ⟨b,p,u,bl,bh,short,inv⟩ := short_unit (by omega) (by omega) half
  let δ := (r : ℝ)/(2*n)
  have dp : 0<δ := div_pos rr (by positivity)
  have dc : δ≤1 := (div_le_iff₀ (by positivity : (0 : ℝ)<2*n)).2 (by linarith)
  have bd : (b : ℝ)<n := by exact_mod_cast bh
  have bs : 2*(b : ℝ)≤2*(n-r)+r+4 := by exact_mod_cast short
  have dval : δ*(2*n)=r := div_mul_cancel₀ _ (by positivity)
  have bc : (b : ℝ)*(1+δ)≤m*(n-r) := by
    linarith only [mul_lt_mul_of_pos_right bd dp,bs,bg,dval]
  obtain ⟨j,_,l,h⟩ := test b p u bl inv δ dp dc bc
  have cap : (y : ℝ)/m≤4*n := by
    have width : (y : ℝ)*δ/m≤2*r := by
      have e : (y : ℝ)*(1+δ)/m=y/m+y*δ/m := by ring
      have hh := (abs_le.mp h).1
      rw [← mul_div_assoc,e] at hh
      linarith only [hh,(abs_le.mp l).2]
    have w := (div_le_iff₀ mr).1 width
    have hmul := mul_le_mul_of_nonneg_right w (show 0≤2*(n : ℝ) by positivity)
    have reduced : (y : ℝ)*r≤4*n*m*r := by
      calc (y : ℝ)*r = (y*δ)*(2*n) := by rw [mul_assoc,dval]
           _ ≤ _ := by linarith only [hmul]
    exact (div_le_iff₀ mr).2 ((mul_le_mul_right rr).1 reduced)
  -- Representatives of +1 and -1 force a small positive sum divisible by r.
  have index (a : ℤ) (aa : a=1 ∨ a= -1) :
      ∃ j : ℤ, 0<j ∧ j≤4 ∧ r ∣ j*a-y := by
    let b := n-r+(a-(n-r))%r
    let K := (a-(n-r))/r
    have rem := Int.emod_add_ediv (a-(n-r)) r
    have br : b=a-r*K := by dsimp [b,K]; omega
    have bl : n-r≤b := by dsimp [b]; have := Int.emod_nonneg (a-(n-r)) rp.ne'; omega
    have bh : b<n := by dsimp [b]; have := Int.emod_lt_of_pos (a-(n-r)) rp; omega
    have inv : a*b=1+r*(-a*K) := by
      rw [br]; rcases aa with e|e <;> rw [e] <;> ring
    let ε := 1/(n : ℝ)
    have ep : 0<ε := by dsimp [ε]; positivity
    have ec : ε≤1 := (div_le_iff₀ nr).2 (by linarith)
    have bn : (b : ℝ)<n := by exact_mod_cast bh
    have bc : (b : ℝ)*(1+ε)≤m*(n-r) := by
      have v : (n : ℝ)*ε=1 := by dsimp [ε]; field_simp
      linarith only [bg,bn,mul_lt_mul_of_pos_right bn ep,v]
    obtain ⟨j,⟨z,ez⟩,l,_⟩ := test b a _ bl inv ε ep ec bc
    have dvd : r ∣ j*a-y := ⟨z+j*K,by rw [br] at ez; linear_combination ez⟩
    have jhi : j≤4 := by
      by_contra! bad
      have j5 : (5 : ℝ)≤j := by exact_mod_cast bad
      linarith only [mul_le_mul_of_nonneg_left j5 nr.le,(abs_le.mp l).2,cap,hrn]
    refine ⟨j,?_,jhi,dvd⟩
    by_contra! bad
    by_cases neg : j<0
    · have neg' : (j : ℝ)≤-1 := by exact_mod_cast (show j≤-1 by omega)
      linarith only [mul_le_mul_of_nonneg_left neg' nr.le,(abs_le.mp l).1,div_pos yr mr,hrn]
    have j0 : j=0 := by omega
    rw [j0,zero_mul,zero_sub] at dvd
    have min' : (m : ℝ)*r<y := by exact_mod_cast minimal (dvd_neg.mp dvd)
    rw [j0] at l
    norm_num at l
    linarith only [(div_le_iff₀ mr).1 ((le_abs_self _).trans l),min']
  obtain ⟨i,ip,ih,ai,ei⟩ := index 1 (Or.inl rfl)
  obtain ⟨j,jp,jh,aj,ej⟩ := index (-1) (Or.inr rfl)
  have dvd : r ∣ i+j := ⟨ai-aj,by linear_combination ei-ej⟩
  have h := Int.le_of_dvd (show 0 < i+j by omega) dvd
  omega

/-- Two upper-half deletions have different inserted multiples, in one of the
two possible orders, whenever the modified set is covered. -/
theorem upper_matching {n r q x y : ℤ} (large : 25<n) (half : n≤2*r)
    (rq : r<q) (qn : q<n) (hx : n≤x) (xy : x<y)
    (cov : Covered n (Modified n r q x y)) :
    (r ∣ x ∧ q ∣ y) ∨ (r ∣ y ∧ q ∣ x) := by
  have swapR : Modified n r q x y = Modified n q r x y := by
    funext v; apply propext; simp only [Modified]; tauto
  have dc := upper_removal_divides_insertion (r:=r) (by omega) (by omega) half cov
  have dc' := upper_removal_divides_insertion (r:=q) (by omega) qn (by omega) (swapR ▸ cov)
  by_cases rx : r ∣ x
  · refine Or.inl ⟨rx,dc'.resolve_left ?_⟩
    obtain ⟨m,eq⟩ := rx
    rw [mul_comm] at eq
    have mp : 0<m := by
      by_contra! h; have := mul_nonpos_of_nonpos_of_nonneg h (show 0≤r by omega); omega
    rw [eq] at cov ⊢
    exact distinct_minimum large half rq qn mp (by omega) (fun _ => by omega) cov
  · obtain ⟨m,eq⟩ := dc.resolve_left rx
    rw [mul_comm] at eq
    have mp : 0<m := by
      by_contra! h; have := mul_nonpos_of_nonpos_of_nonneg h (show 0≤r by omega); omega
    have swapI : Modified n r q x y = Modified n r q y x := by
      funext v; apply propext; simp only [Modified]; tauto
    have co := swapI ▸ cov
    rw [eq] at co
    have nq := distinct_minimum large half rq qn mp (by omega) (fun h => (rx h).elim) co
    exact Or.inr ⟨dc.resolve_left rx,dc'.resolve_right (eq ▸ nq)⟩

end LonelyRunner
