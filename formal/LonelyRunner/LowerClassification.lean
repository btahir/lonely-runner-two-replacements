import LonelyRunner.Classification
import LonelyRunner.Certificates.Lower26
import LonelyRunner.Certificates.Lower36
import LonelyRunner.Certificates.Lower46
import LonelyRunner.Certificates.Lower56
import LonelyRunner.Certificates.Lower66
import LonelyRunner.Certificates.Lower76
import LonelyRunner.Certificates.Lower86
import LonelyRunner.Certificates.Lower96
import LonelyRunner.Certificates.Lower106
import LonelyRunner.Certificates.Lower116

namespace LonelyRunner

/-- The full lower-half classification for arbitrary runner counts and insertions. -/
theorem lower_half_classification {n r s x y : ℕ} (hn : 5≤n) (hr : 0<r)
    (hrs : r<s) (hs : s<n) (half : 2*r<n) (hx : n≤x) (xy : x<y) :
    Covered n (Modified n r s x y) ↔ Exceptional n r s x y := by
  by_cases small : n≤25
  · exact small_classification hn small hr hrs hs hx xy
  refine ⟨fun h => False.elim ?_, fun h => (exceptional_tight h).1⟩
  by_cases big : 122<n
  · exact lower_cutoff big hr half hx xy.le h
  by_cases bound26 : n≤35
  · exact lowerRange26 (by omega) bound26 hr half hx xy h
  by_cases bound36 : n≤45
  · exact lowerRange36 (by omega) bound36 hr half hx xy h
  by_cases bound46 : n≤55
  · exact lowerRange46 (by omega) bound46 hr half hx xy h
  by_cases bound56 : n≤65
  · exact lowerRange56 (by omega) bound56 hr half hx xy h
  by_cases bound66 : n≤75
  · exact lowerRange66 (by omega) bound66 hr half hx xy h
  by_cases bound76 : n≤85
  · exact lowerRange76 (by omega) bound76 hr half hx xy h
  by_cases bound86 : n≤95
  · exact lowerRange86 (by omega) bound86 hr half hx xy h
  by_cases bound96 : n≤105
  · exact lowerRange96 (by omega) bound96 hr half hx xy h
  by_cases bound106 : n≤115
  · exact lowerRange106 (by omega) bound106 hr half hx xy h
  exact lowerRange116 (by omega) (by omega) hr half hx xy h

theorem lower_half_tight_iff {n r s x y : ℕ} (hn : 5≤n) (hr : 0<r)
    (hrs : r<s) (hs : s<n) (half : 2*r<n) (hx : n≤x) (xy : x<y) :
    Tight n (Modified n r s x y) ↔ Exceptional n r s x y :=
  ⟨fun h => (lower_half_classification hn hr hrs hs half hx xy).1 h.1, exceptional_tight⟩

end LonelyRunner
