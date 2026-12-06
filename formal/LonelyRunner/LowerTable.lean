import LonelyRunner.Sieve

namespace LonelyRunner

/-- Three independent ways to rule out a deletion. Each carries checkable data. -/
inductive LowerAdvice
  | slow (t : Slice) (X : ℕ)
  | opposite (t : Slice) (X : ℕ) (e : OppositeData)
  | gap (row : Census.Row)
  deriving Inhabited

def LowerAdvice.check (n r : ℕ) : LowerAdvice → Bool
  | .slow t X => decide (t.Valid n r ∧ 6*(r : ℚ)<(X+1)*(t.top-1/2) ∧ X<n)
  | .opposite t X e => decide (t.Valid n r ∧ 6*(r : ℚ)<(X+1)*(t.top-1/2) ∧ e.Valid n r X)
  | .gap row => row.check n r r

theorem LowerAdvice.sound {n r s x y : ℕ} {a : LowerAdvice} (hn : 25<n) (hr : 0<r)
    (half : 2*r<n) (hx : n≤x) (xy : x<y) (ok : a.check n r=true) :
    ¬ Covered n (Modified n r s x y) := by
  intro cov
  cases a with
  | slow t X =>
    obtain ⟨h,v,lo⟩ := of_decide_eq_true ok
    have cap := t.slow_cap (by omega) hr half hx xy.le h v cov
    omega
  | opposite t X e =>
    obtain ⟨h,v,ev⟩ := of_decide_eq_true ok
    exact e.exclude (by omega) hr half hx xy.le (t.slow_cap (by omega) hr half hx xy.le h v cov) ev cov
  | gap row =>
    have extended : Covered n (Modified n r r x y) := by
      intro t
      obtain ⟨w,hw,k,hk⟩ := cov t
      refine ⟨w,?_,k,hk⟩
      rcases hw with ⟨a,b,c,_⟩ | h | h
      · exact Or.inl ⟨a,b,c,c⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have ex := of_decide_eq_true (Census.row_sound (by omega) hx xy ok extended)
    rcases ex with h | h <;> omega

def checkLower (n : ℕ) (data : Array LowerAdvice) : Bool :=
  Census.allFrom 1 ((n-1)/2) fun r => (data[r-1]?.getD default).check n r

theorem checkLower_sound {n r s x y : ℕ} {data : Array LowerAdvice} (hn : 25<n) (hr : 0<r)
    (half : 2*r<n) (hx : n≤x) (xy : x<y) (ok : checkLower n data=true) :
    ¬ Covered n (Modified n r s x y) := by
  have q := List.all_eq_true.mp ok (r-1) (List.mem_range.mpr (by omega))
  have e : 1+(r-1)=r := by omega
  simp only [e] at q
  exact LowerAdvice.sound hn hr half hx xy q

end LonelyRunner
