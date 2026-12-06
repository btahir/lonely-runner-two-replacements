import LonelyRunner
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let theorems := [``LonelyRunner.lower_half_value, ``LonelyRunner.small_classification,
    ``LonelyRunner.lower_cutoff_witness, ``LonelyRunner.passing_accelerations_tight,
    ``LonelyRunner.upper_matching, ``LonelyRunner.upper_endpoint_test,
    ``LonelyRunner.endpointAccepts_of_covered, ``LonelyRunner.even_under_size,
    ``LonelyRunner.upper_gcd_iff_of_size, ``LonelyRunner.upper_gcd_iff_of_window,
    ``LonelyRunner.primeWindow_of_nagura, ``LonelyRunner.failed_unit_eq, ``LonelyRunner.larger_passes, ``LonelyRunner.covered_iff_cells]
  for name in theorems do
    let used ← collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError "{name} uses an unexpected axiom: {ax}"
    logInfo m!"{name} verified with axioms {used}"
