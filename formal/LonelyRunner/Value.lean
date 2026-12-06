import LonelyRunner.Model
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Finset.Lattice.Fold

namespace LonelyRunner

/-- The closest moving runner's distance to the origin at t. -/
noncomputable def clearance (S : Finset ℤ) (hs : S.Nonempty) (t : ℝ) : ℝ :=
  S.inf' hs (fun v => |v*t - (round (v*t) : ℝ)|)

/-- The usual real-time loneliness, taking the supremum over one lap. -/
noncomputable def value (S : Finset ℤ) (hs : S.Nonempty) : ℝ :=
  sSup (clearance S hs '' Set.Icc (0 : ℝ) 1)

private theorem range_nonempty (S : Finset ℤ) (hs : S.Nonempty) :
    (clearance S hs '' Set.Icc (0 : ℝ) 1).Nonempty :=
  ⟨_,0,by norm_num,rfl⟩

private theorem range_bounded (S : Finset ℤ) (hs : S.Nonempty) :
    BddAbove (clearance S hs '' Set.Icc (0 : ℝ) 1) := by
  obtain ⟨v,hv⟩ := hs
  refine ⟨1/2,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact (Finset.inf'_le _ hv).trans (abs_sub_round ((v : ℝ)*t))

theorem value_le_iff_covered {S : Finset ℤ} (hs : S.Nonempty) {n : ℤ} (hn : 0<n) :
    value S hs ≤ 1/(n : ℝ) ↔ Covered n (· ∈ S) := by
  have np : (0 : ℝ)<n := by exact_mod_cast hn
  rw [covered_iff_one_lap]
  constructor
  · intro upper t ht ht'
    have hit : clearance S hs t ∈ clearance S hs '' Set.Icc (0 : ℝ) 1 := ⟨t,⟨ht,ht'⟩,rfl⟩
    have cl := (le_csSup (range_bounded S hs) hit).trans upper
    obtain ⟨v,hv,h⟩ := (Finset.inf'_le_iff hs).mp cl
    refine ⟨v,hv,round ((v : ℝ)*t),?_⟩
    unfold Band
    rw [abs_mul, abs_of_pos np, mul_comm]
    exact (le_div_iff₀ np).mp h
  · intro covered
    apply csSup_le (range_nonempty S hs)
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨v,hv,k,hb⟩ := covered t ht.1 ht.2
    apply Finset.inf'_le_of_le _ hv
    apply (round_le ((v : ℝ)*t) k).trans
    apply (le_div_iff₀ np).2
    simpa [Band,abs_mul,abs_of_pos np,mul_comm] using hb

theorem tight_value {S : Finset ℤ} (hs : S.Nonempty) {n : ℤ} (hn : 0<n)
    (tight : Tight n (· ∈ S)) : value S hs = 1/(n : ℝ) := by
  refine le_antisymm ((value_le_iff_covered hs hn).2 tight.1) ?_
  obtain ⟨t,attain⟩ := tight.2
  let a := ⌊t⌋
  let u := t-(a : ℝ)
  have au : u+(a : ℝ)=t := by dsimp [u]; ring
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    have l := Int.floor_le t
    have h := Int.lt_floor_add_one t
    change 0 ≤ t-⌊t⌋ ∧ t-⌊t⌋ ≤ 1
    constructor <;> linarith
  have np : (0 : ℝ)<n := by exact_mod_cast hn
  apply le_trans _ (le_csSup (range_bounded S hs) ⟨u,hu,rfl⟩)
  apply Finset.le_inf'
  intro v hv
  let k := round ((v : ℝ)*u)
  have h := attain v hv (k+v*a)
  have e : (v : ℝ)*t-((k+v*a : ℤ) : ℝ) = v*u-k := by push_cast; rw [← au]; ring
  rw [e,abs_mul,abs_of_pos np,mul_comm] at h
  exact (div_le_iff₀ np).2 h

end LonelyRunner
