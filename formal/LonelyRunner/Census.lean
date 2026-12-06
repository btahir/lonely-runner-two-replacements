import LonelyRunner.TwoSpeed

namespace LonelyRunner.Census

/-- The open interval (a/d,b/d). All data supplied to the checker are natural numbers. -/
structure OpenGap where
  a : ℕ
  b : ℕ
  d : ℕ
  deriving Inhabited

def OpenGap.clear (g : OpenGap) (n v : ℕ) : Bool :=
  let k := v*g.a/g.d
  decide (0 < v ∧ (n*k+1)*g.d ≤ n*v*g.a ∧ n*v*g.b+g.d ≤ n*(k+1)*g.d)

def OpenGap.valid (g : OpenGap) (n : ℕ) (V : List ℕ) : Bool :=
  decide (0<g.d ∧ g.a<g.b) && V.all (g.clear n)

noncomputable def OpenGap.left (g : OpenGap) : ℝ := g.a/g.d
noncomputable def OpenGap.right (g : OpenGap) : ℝ := g.b/g.d

theorem OpenGap.ordered {g : OpenGap} {n : ℕ} {V : List ℕ}
    (valid : g.valid n V = true) : g.left < g.right := by
  have h : 0 < g.d ∧ g.a < g.b := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
  exact div_lt_div_of_pos_right (by exact_mod_cast h.2) (by exact_mod_cast h.1)

theorem OpenGap.miss {g : OpenGap} {n v : ℕ} {V : List ℕ} (hn : 0<n)
    (valid : g.valid n V = true) (hv : v ∈ V) {t : ℝ} (ta : g.left < t) (tb : t < g.right) :
    ∀ k, ¬ Band n v t k := by
  let j := v*g.a/g.d
  have gd : 0<g.d ∧ g.a<g.b := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
  have hc : g.clear n v = true := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 v hv
  have bounds : 0<v ∧ (n*j+1)*g.d ≤ n*v*g.a ∧ n*v*g.b+g.d ≤ n*(j+1)*g.d :=
    of_decide_eq_true hc
  have dp : (0 : ℝ)<g.d := by exact_mod_cast gd.1
  have np : (0 : ℝ)<n := by exact_mod_cast hn
  have vp : (0 : ℝ)<v := by exact_mod_cast bounds.1
  have ℓ : ((n : ℝ)*j+1)*g.d ≤ n*v*g.a := by exact_mod_cast bounds.2.1
  have u : (n : ℝ)*v*g.b+g.d ≤ n*(j+1)*g.d := by exact_mod_cast bounds.2.2
  have lt1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ dp).mp ta) (mul_pos np vp)
  have lt2 := mul_lt_mul_of_pos_left ((lt_div_iff₀ dp).mp tb) (mul_pos np vp)
  have lo : (n : ℝ)*j+1 < n*v*t := by apply (mul_lt_mul_right dp).mp; linarith only [ℓ,lt1]
  have hi : (n : ℝ)*v*t < n*(j+1)-1 := by apply (mul_lt_mul_right dp).mp; linarith only [u,lt2]
  intro k hk
  have eq := abs_le.mp hk
  push_cast at eq
  rcases le_or_gt k (j : ℤ) with c | c
  · have c' : (k : ℝ) ≤ j := by exact_mod_cast c
    linarith only [lo,eq.2,mul_le_mul_of_nonneg_left c' np.le]
  · have c' : (j : ℝ)+1 ≤ k := by exact_mod_cast (show (j : ℤ)+1 ≤ k by omega)
    linarith only [hi,eq.1,mul_le_mul_of_nonneg_left c' np.le]

def OpenGap.cap (g : OpenGap) (n c : ℕ) : ℕ := c*g.d / (n*(g.b-g.a))

theorem OpenGap.width {g : OpenGap} {n c v : ℕ} {V : List ℕ} (hn : 0<n)
    (valid : g.valid n V = true) (hv : g.cap n c < v) :
    (c : ℝ) < (n : ℝ)*v*(g.right-g.left) := by
  have h : 0<g.d ∧ g.a<g.b := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
  have strict := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hn (Nat.sub_pos_of_lt h.2))).mp hv
  have dp : (0 : ℝ)<g.d := by exact_mod_cast h.1
  have w : (c : ℝ)*g.d < v*(n*((g.b-g.a : ℕ) : ℝ)) := by exact_mod_cast strict
  rw [Nat.cast_sub h.2.le] at w
  unfold right left
  rw [← sub_div, ← mul_div_assoc]
  apply (lt_div_iff₀ dp).2
  linarith only [w]

/-- The two exceptional configurations in increasing removal/insertion order. -/
def exception (n r s x y : ℕ) : Bool :=
  decide ((n=5 ∧ r=1 ∧ s=3 ∧ x=6 ∧ y=8) ∨ (n=8 ∧ r=2 ∧ s=3 ∧ x=11 ∧ y=13))

def retained (n r s : ℕ) : List ℕ :=
  (List.range n).filter (fun v => decide (0<v ∧ v≠r ∧ v≠s))

private theorem contradicted {n r s x y : ℕ} (cov : Covered n (Modified n r s x y)) {t : ℝ}
    (base : ∀ v ∈ retained n r s, ∀ k, ¬ Band n v t k)
    (mx : ∀ k, ¬ Band n x t k) (my : ∀ k, ¬ Band n y t k) : False := by
  obtain ⟨v,hv,k,hk⟩ := cov t
  rcases hv with ⟨hpos,hlt,hr,hs⟩ | rfl | rfl
  · have e : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (by omega)
    have mem : v.toNat ∈ retained n r s := by
      simp only [retained,List.mem_filter,List.mem_range,decide_eq_true_eq]
      omega
    exact base _ mem k (by simpa [e] using hk)
  · exact mx k hk
  · exact my k hk

/-- A finite check with an explicit *inclusive* upper endpoint. -/
def allFrom (first last : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range (last+1-first)).all fun i => p (first+i)

private theorem holds {a b i : ℕ} {p : ℕ → Bool} (h : allFrom a b p = true)
    (lo : a ≤ i) (hi : i ≤ b) : p i = true := by
  have q := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using q

structure SlowRow where
  gap : OpenGap
  witnesses : Array OpenGap
  deriving Inhabited

structure Row where
  gap : OpenGap
  slower : Array SlowRow
  deriving Inhabited

def SlowRow.check (row : SlowRow) (n r s x : ℕ) (base : List ℕ) : Bool :=
  row.gap.valid n (x::base) &&
    allFrom (x+1) (row.gap.cap n 2) fun y =>
      exception n r s x y || (row.witnesses[y-(x+1)]?.getD default).valid n (y::x::base)

def Row.check (row : Row) (n r s : ℕ) : Bool :=
  let base := retained n r s
  row.gap.valid n base && allFrom n (row.gap.cap n 6) fun x =>
    (row.slower[x-n]?.getD default).check n r s x base

/-- There is no a priori bound on the inserted speeds x,y in the conclusion.
The checked open intervals imply each finite bound used by the executable checker. -/
theorem row_sound {row : Row} {n r s x y : ℕ} (hn : 4<n) (hx : n≤x) (hxy : x<y)
    (checked : row.check n r s = true) (cov : Covered n (Modified n r s x y)) :
    exception n r s x y = true := by
  let base := retained n r s
  have ni : (4 : ℤ)<n := by exact_mod_cast hn
  have xi : (0 : ℤ)<x := by exact_mod_cast (show 0<x by omega)
  have yi : (0 : ℤ)<y := by exact_mod_cast (show 0<y by omega)
  have baseOK : row.gap.valid n base = true := (Bool.and_eq_true_iff.mp checked).1
  have xcap : x ≤ row.gap.cap n 6 := by
    apply le_of_not_gt
    intro h
    have w := row.gap.width (by omega : 0<n) baseOK h
    obtain ⟨t,ta,tb,mx,my⟩ := two_speed_escape (y:=(y : ℤ)) ni xi (by exact_mod_cast hxy.le)
      (by simpa using w : 6 < ((n : ℤ) : ℝ)*(x : ℤ)*(row.gap.right-row.gap.left))
    exact contradicted cov (fun _ mem => row.gap.miss (by omega) baseOK mem ta tb) mx my
  let slow := row.slower[x-n]?.getD default
  have slowOK : slow.check n r s x base = true := holds (Bool.and_eq_true_iff.mp checked).2 hx xcap
  have gapOK : slow.gap.valid n (x::base) = true := (Bool.and_eq_true_iff.mp slowOK).1
  have ycap : y ≤ slow.gap.cap n 2 := by
    apply le_of_not_gt
    intro h
    have w := slow.gap.width (by omega : 0<n) gapOK h
    obtain ⟨t,ta,tb,my⟩ := one_speed_gap (by omega : (2 : ℤ)<n) yi
      (by simpa using w : 2 < ((n : ℤ) : ℝ)*(y : ℤ)*(slow.gap.right-slow.gap.left))
    have miss := fun v (mem : v ∈ x::base) => slow.gap.miss (by omega) gapOK mem ta tb
    exact contradicted cov (fun v hv => miss v (by simp [hv,base])) (miss x (by simp)) my
  have result := holds (Bool.and_eq_true_iff.mp slowOK).2 (show x+1 ≤ y by omega) ycap
  rcases Bool.or_eq_true_iff.mp result with ex | ok
  · exact ex
  · let g := slow.witnesses[y-(x+1)]?.getD default
    have good : g.valid n (y::x::base) = true := ok
    obtain ⟨t,ta,tb⟩ := exists_between (g.ordered good)
    have miss := fun v (mem : v ∈ y::x::base) => g.miss (by omega) good mem ta tb
    exact False.elim (contradicted cov (fun v hv => miss v (by simp [hv,base]))
      (miss x (by simp)) (miss y (by simp)))

/-- Each row has its own kernel proof so replay can discard intermediate reductions. -/
structure Entry (n : ℕ) where
  r : ℕ
  s : ℕ
  row : Row
  valid : row.check n r s = true

def checkKeys (n : ℕ) (entries : List (Entry n)) : Bool :=
  allFrom 1 (n-1) fun r => allFrom (r+1) (n-1) fun s =>
    entries.any (fun e => decide (e.r=r ∧ e.s=s))

theorem size_sound {n r s x y : ℕ} {entries : List (Entry n)} (hn : 4<n)
    (hr : 0<r) (hrs : r<s) (hs : s<n) (hx : n≤x) (hxy : x<y)
    (checked : checkKeys n entries = true) (cov : Covered n (Modified n r s x y)) :
    exception n r s x y = true := by
  let good := fun r s => entries.any (fun e => decide (e.r=r ∧ e.s=s))
  have outer : allFrom 1 (n-1) (fun r => allFrom (r+1) (n-1) (good r)) = true := checked
  have inner := holds (p:=fun r => allFrom (r+1) (n-1) (good r)) outer hr (show r ≤ n-1 by omega)
  have hit := holds (p:=good r) inner hrs (show s ≤ n-1 by omega)
  obtain ⟨e,_,he⟩ := List.any_eq_true.mp hit
  obtain ⟨er,es⟩ : e.r=r ∧ e.s=s := of_decide_eq_true he
  exact row_sound hn hx hxy (er ▸ es ▸ e.valid) cov

end LonelyRunner.Census
