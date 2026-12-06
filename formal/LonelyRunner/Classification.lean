import LonelyRunner.Exceptions
import LonelyRunner.Cutoff
import LonelyRunner.Endpoints
import LonelyRunner.Grid
import LonelyRunner.Certificates.N5
import LonelyRunner.Certificates.N6
import LonelyRunner.Certificates.N7
import LonelyRunner.Certificates.N8
import LonelyRunner.Certificates.N9
import LonelyRunner.Certificates.N10
import LonelyRunner.Certificates.N11
import LonelyRunner.Certificates.N12
import LonelyRunner.Certificates.N13
import LonelyRunner.Certificates.N14
import LonelyRunner.Certificates.N15
import LonelyRunner.Certificates.N16
import LonelyRunner.Certificates.N17
import LonelyRunner.Certificates.N18
import LonelyRunner.Certificates.N19
import LonelyRunner.Certificates.N20
import LonelyRunner.Certificates.N21
import LonelyRunner.Certificates.N22
import LonelyRunner.Certificates.N23
import LonelyRunner.Certificates.N24
import LonelyRunner.Certificates.N25

namespace LonelyRunner

/-- The two exceptional rows from the paper, with indices and insertions sorted. -/
def Exceptional (n r s x y : ℕ) : Prop :=
  (n=5 ∧ r=1 ∧ s=3 ∧ x=6 ∧ y=8) ∨ (n=8 ∧ r=2 ∧ s=3 ∧ x=11 ∧ y=13)

theorem exceptional_tight {n r s x y : ℕ} (h : Exceptional n r s x y) :
    Tight n (Modified n r s x y) := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact five_exception
  · exact eight_exception

/-- Complete necessity for the paper's small-size regime. The replacement speeds
have no upper bound. Covered means the distance to the closest runner is at most
1/n at every real time. -/
theorem small_classification {n r s x y : ℕ} (hn : 5≤n) (small : n≤25)
    (hr : 0<r) (hrs : r<s) (hs : s<n) (hx : n≤x) (hxy : x<y) :
    Covered n (Modified n r s x y) ↔ Exceptional n r s x y := by
  constructor
  · intro cov
    unfold Exceptional
    apply of_decide_eq_true
    change Census.exception n r s x y = true
    have cases : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=24 ∨ n=25 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Census.necessity5 hr hrs hs hx hxy cov
    · exact Census.necessity6 hr hrs hs hx hxy cov
    · exact Census.necessity7 hr hrs hs hx hxy cov
    · exact Census.necessity8 hr hrs hs hx hxy cov
    · exact Census.necessity9 hr hrs hs hx hxy cov
    · exact Census.necessity10 hr hrs hs hx hxy cov
    · exact Census.necessity11 hr hrs hs hx hxy cov
    · exact Census.necessity12 hr hrs hs hx hxy cov
    · exact Census.necessity13 hr hrs hs hx hxy cov
    · exact Census.necessity14 hr hrs hs hx hxy cov
    · exact Census.necessity15 hr hrs hs hx hxy cov
    · exact Census.necessity16 hr hrs hs hx hxy cov
    · exact Census.necessity17 hr hrs hs hx hxy cov
    · exact Census.necessity18 hr hrs hs hx hxy cov
    · exact Census.necessity19 hr hrs hs hx hxy cov
    · exact Census.necessity20 hr hrs hs hx hxy cov
    · exact Census.necessity21 hr hrs hs hx hxy cov
    · exact Census.necessity22 hr hrs hs hx hxy cov
    · exact Census.necessity23 hr hrs hs hx hxy cov
    · exact Census.necessity24 hr hrs hs hx hxy cov
    · exact Census.necessity25 hr hrs hs hx hxy cov
  · exact fun h => (exceptional_tight h).1

theorem small_tight_iff {n r s x y : ℕ} (hn : 5≤n) (small : n≤25)
    (hr : 0<r) (hrs : r<s) (hs : s<n) (hx : n≤x) (hxy : x<y) :
    Tight n (Modified n r s x y) ↔ Exceptional n r s x y :=
  ⟨fun h => (small_classification hn small hr hrs hs hx hxy).1 h.1, exceptional_tight⟩

/-- A strict witness on the unit lap whenever a lower-half speed is removed.
The proof works already for n>122 and therefore includes the paper's n>1200 result. -/
theorem lower_cutoff_witness {n r s x y : ℕ} (hn : 122<n) (hr : 0<r) (half : 2*r<n)
    (hx : n≤x) (hxy : x≤y) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ ∀ v, Modified n r s x y v → ∀ k : ℤ,
      1 < |(n : ℝ)*(v*t-k)| := by
  classical
  have h := mt (covered_iff_one_lap (n : ℤ) (Modified n r s x y)).2
    (lower_cutoff hn hr half hx hxy)
  simp only [Band,Int.cast_natCast] at h
  push_neg at h
  exact h

end LonelyRunner
