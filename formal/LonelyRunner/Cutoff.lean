import LonelyRunner.Antipodal
import LonelyRunner.Counting

namespace LonelyRunner

noncomputable def bandIndex (n r w : ℤ) (z : ℝ) : ℤ := ⌊((w : ℝ)*z+r)/n⌋

private theorem canonical_hit {n r w b p u k : ℤ} {z : ℝ} (hr : 0<r) (half : 2*r<n)
    (nw : n≤w) (hz : 1/2<z) (inv : p*b=1+r*u) (cov : Band n w (((p : ℝ)-z/n)/r) k) :
    0 < bandIndex n r w z ∧ r ∣ bandIndex n r w z*b-w := by
  obtain ⟨j,hj,bd⟩ := band_index hr (show 0<n by omega) inv cov
  have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hrn : 2*(r : ℝ)<n := by exact_mod_cast half
  have wr : (n : ℝ)≤w := by exact_mod_cast nw
  have wp : (0 : ℝ)<w := by linarith
  have bounds := abs_le.mp bd
  have eq : bandIndex n r w z=j := by
    apply Int.floor_eq_iff.2
    constructor
    · apply (le_div_iff₀ np).2; linarith only [bounds.2]
    · apply (div_lt_iff₀ np).2; linarith only [bounds.1,hrn]
  rw [eq]; refine ⟨?_,hj⟩
  by_contra h
  have c : (j : ℝ)≤0 := by exact_mod_cast (show j≤0 by omega)
  linarith only [mul_nonpos_of_nonneg_of_nonpos np.le c, bounds.1, hrn, wr,
    mul_lt_mul_of_pos_left hz wp]

private def hits (d r : ℕ) (j w : ℤ) := (Finset.Ico d (d+r)).filter
  (fun b : ℕ => 0<j ∧ (r : ℤ) ∣ j*b-w)

private theorem hits_bound (d : ℕ) {r : ℕ} (hr : 0<r) (j w : ℤ) :
    (hits d r j w).card ≤ j.toNat := by
  by_cases hp : 0<j
  · simpa [hits,hp] using residue_fiber_bound (d:=d) (w:=w) hr hp
  · simp [hits,hp]

/-- Count the units hit by two speeds at one common shell coordinate. -/
theorem unit_count {n r s x y : ℕ} {z : ℝ} (hr : 0<r) (half : 2*r<n)
    (hx : n≤x) (hxy : x≤y) (zl : 1/2<z) (zh : z≤1)
    (ztest : ∀ b : ℕ, (b : ℤ)<n → (b : ℝ)*z < ((n : ℤ)-r : ℤ))
    (cov : Covered n (Modified n r s x y)) :
    r.totient ≤ (bandIndex n r x z).toNat+(bandIndex n r y z).toNat := by
  let d := n-r
  let j := bandIndex n r x z
  let l := bandIndex n r y z
  let units := (Finset.Ico d (d+r)).filter (fun b => Nat.Coprime r b)
  have subset : units ⊆ hits d r j x ∪ hits d r l y := by
    intro b hb
    obtain ⟨mem,unit⟩ := Finset.mem_filter.mp hb
    obtain ⟨bl,bh⟩ := Finset.mem_Ico.mp mem
    have inv := Nat.gcd_eq_gcd_ab b r
    rw [unit.symm.gcd_eq_one] at inv
    let p := Nat.gcdA b r
    let u := -Nat.gcdB b r
    have inverse : p*b=1+(r : ℤ)*u := by dsimp [p,u]; push_cast at inv; linarith only [inv]
    have bi : (b : ℤ) < n := by dsimp [d] at bh; omega
    have zb : (b : ℝ)*z < ((n : ℤ)-r : ℤ) := by
      exact ztest b bi
    have ri : (0 : ℤ)<r := by exact_mod_cast hr
    have hi : 2*(r : ℤ)<n := by exact_mod_cast half
    have hit := lower_hit (b:=(b : ℤ)) ri hi (by dsimp [d] at bl; omega) inverse zl zh zb cov
    rcases hit with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨mem,canonical_hit ri hi (by exact_mod_cast hx) zl inverse hk⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨mem,canonical_hit ri hi (by exact_mod_cast hx.trans hxy) zl inverse hk⟩)
  have count : r.totient ≤ j.toNat+l.toNat := calc
    _ = units.card := (Nat.filter_coprime_Ico_eq_totient r d).symm
    _ ≤ _ := Finset.card_le_card subset
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ _ := Nat.add_le_add (hits_bound d hr _ _) (hits_bound d hr _ _)
  exact count

private theorem small_totient_ratio (r : Fin 289) : 26*r.val ≤ 122*r.val.totient := by
  have finite : ∀ k : Fin 289, 26*k.val ≤ 122*k.val.totient := by decide +kernel
  exact finite r

/-- All units in one complete residue system give a test at the same z just above
1/2. If y ≤ 20r the two possible band indices account for too few units. -/
private theorem slow_case_excluded {n r s x y : ℕ} (large : 122<n) (hr : 0<r)
    (half : 2*r<n) (hx : n≤x) (hxy : x≤y) (slow : y≤20*r) :
    ¬ Covered n (Modified n r s x y) := by
  intro cov
  let d := n-r
  let z : ℝ := n/(2*((n : ℝ)-1))
  have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have denom : (0 : ℝ)<2*((n : ℝ)-1) := by
    have : (122 : ℝ)<n := by exact_mod_cast large
    linarith
  have ze : z*(2*((n : ℝ)-1))=n := (div_mul_cancel₀ _ denom.ne')
  have zl : 1/2<z := by apply (lt_div_iff₀ denom).2; linarith
  have zh : z≤3/5 := by
    apply (div_le_iff₀ denom).2
    have : (122 : ℝ)<n := by exact_mod_cast large
    linarith
  let j := bandIndex n r x z
  let l := bandIndex n r y z
  have count : r.totient ≤ j.toNat+l.toNat := unit_count hr half hx hxy zl (by linarith) (by
    intro b bi
    have lim : (b : ℝ) ≤ n-1 := by exact_mod_cast (show (b : ℤ)≤n-1 by omega)
    have hh : 2*(r : ℝ)<n := by exact_mod_cast half
    push_cast
    linarith only [mul_le_mul_of_nonneg_right lim (show 0≤z by linarith only [zl]), ze, hh]) cov
  have bound (w : ℕ) (hw : w≤20*r) :
      (n : ℝ)*(bandIndex n r w z).toNat ≤ 13*(r : ℝ) := by
    have wz : (0 : ℝ) ≤ (w : ℝ)*z := mul_nonneg (by positivity) (by linarith only [zl])
    have arg : 0 ≤ ((w : ℝ)*z+r)/n := div_nonneg (by positivity) np.le
    have fl : 0 ≤ bandIndex n r w z := Int.floor_nonneg.mpr (by simpa using arg)
    have lim := (le_div_iff₀ np).mp (Int.floor_le (((w : ℝ)*z+r)/n))
    change _ ≤ _ at lim
    have castIndex : ((bandIndex n r w z).toNat : ℝ) = bandIndex n r w z := by exact_mod_cast Int.toNat_of_nonneg fl
    rw [castIndex]
    have eq : bandIndex n r w z = ⌊((w : ℝ)*z+r)/n⌋ := by simp [bandIndex]
    rw [eq]
    have ww : (w : ℝ)≤20*r := by exact_mod_cast hw
    linarith only [lim,mul_le_mul_of_nonneg_left zh (show (0 : ℝ)≤w by positivity),ww]
  have lim : (n : ℝ)*r.totient ≤ 26*r := by
    have cc : (r.totient : ℝ)≤j.toNat+l.toNat := by exact_mod_cast count
    linarith only [mul_le_mul_of_nonneg_left cc np.le,bound x (hxy.trans slow),bound y slow]
  have hh : 2*(r : ℝ)<n := by exact_mod_cast half
  have phiPos : (0 : ℝ)<r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have sq : (r : ℝ) ≤ 2*(r.totient : ℝ)^2 := by exact_mod_cast totient_square_bound r
  have phiSmall : (r.totient : ℝ)<13 := by
    by_contra! ge
    linarith only [lim,hh,mul_le_mul_of_nonneg_left ge np.le]
  have p13 : r.totient < 13 := by exact_mod_cast phiSmall
  have phiBound : r.totient ≤ 12 := by omega
  have prodBound := Nat.mul_le_mul phiBound phiBound
  have rBound : r ≤ 288 := by nlinarith only [totient_square_bound r, prodBound]
  have estimate := small_totient_ratio ⟨r,by omega⟩
  change 26*r ≤ 122*r.totient at estimate
  have ratio : 26*(r : ℝ) ≤ 122*r.totient := by exact_mod_cast estimate
  have big : (122 : ℝ)<n := by exact_mod_cast large
  linarith only [lim,ratio,mul_lt_mul_of_pos_right big phiPos]

/-- Lower-half cutoff for arbitrary replacement speeds. In particular every
tight modification for n>122 removes two upper-half speeds. -/
theorem lower_cutoff {n r s x y : ℕ} (large : 122<n) (hr : 0<r) (half : 2*r<n)
    (hx : n≤x) (hxy : x≤y) : ¬ Covered n (Modified n r s x y) := by
  by_cases slow : y≤20*r
  · exact slow_case_excluded large hr half hx hxy slow
  · exact fast_case_excluded (by exact_mod_cast large) (by exact_mod_cast hr)
      (by exact_mod_cast half) (by exact_mod_cast hx) (by exact_mod_cast hxy)
      (by exact_mod_cast (show 20*r<y by omega))

end LonelyRunner
