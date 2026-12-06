import LonelyRunner.Intervals

namespace LonelyRunner

private def fiveChain : List Segment :=
  [⟨1/10, 2, 0⟩,
   ⟨3/20, 8, 1⟩,
   ⟨1/5, 6, 1⟩,
   ⟨3/10, 4, 1⟩,
   ⟨11/30, 6, 2⟩,
   ⟨2/5, 8, 3⟩,
   ⟨1/2, 2, 1⟩]

/-- Exact equality at 1/5, for all real times, for the five-runner exception. -/
theorem five_exception : Tight 5 (Modified 5 1 3 6 8) := by
  apply tight_of_covered_of_nonmultiples (by decide)
  · apply covered_of_chain (by decide) fiveChain
    · norm_num [fiveChain, ValidChain, Modified, abs_le]
    · exact ⟨2, by norm_num [Modified], 1, by norm_num [Band]⟩
  · intro v hv
    unfold Modified at hv
    omega

private def eightChain : List Segment :=
  [⟨1/8, 1, 0⟩,
   ⟨9/56, 7, 1⟩,
   ⟨3/16, 6, 1⟩,
   ⟨9/40, 5, 1⟩,
   ⟨9/32, 4, 1⟩,
   ⟨17/56, 7, 2⟩,
   ⟨33/104, 13, 4⟩,
   ⟨17/48, 6, 2⟩,
   ⟨3/8, 11, 4⟩,
   ⟨17/40, 5, 2⟩,
   ⟨25/56, 7, 3⟩,
   ⟨41/88, 11, 5⟩,
   ⟨49/104, 13, 6⟩,
   ⟨1/2, 4, 2⟩]

/-- Exact equality at 1/8, for all real times, for the eight-runner exception. -/
theorem eight_exception : Tight 8 (Modified 8 2 3 11 13) := by
  apply tight_of_covered_of_nonmultiples (by decide)
  · apply covered_of_chain (by decide) eightChain
    · norm_num [eightChain, ValidChain, Modified, abs_le]
    · exact ⟨4, by norm_num [Modified], 2, by norm_num [Band]⟩
  · intro v hv
    unfold Modified at hv
    omega

end LonelyRunner
