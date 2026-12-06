# Machine-checked results

The main theorem `LonelyRunner.lower_half_value` classifies **every modification that removes a speed below half the runner count**. For every integer $n ≥ 5$, remove two speeds $0 < r < s < n$, with $2r < n$, and insert any two integers $n ≤ x < y$. Lean proves that the loneliness is at most $1/n$ if and only if the ordered tuple $(n,r,s,x,y)$ is one of

```text
(5, 1, 3,  6,  8)
(8, 2, 3, 11, 13)
```

In both cases the loneliness equals $1/n$. In every other lower-half case it exceeds $1/n$. The definition takes the supremum over one real lap of the distance to the nearest runner. The tightness proofs exhibit a common time attaining the threshold. [Theorem and definition](LonelyRunner/Results.lean) · [Proof of the classification](LonelyRunner/LowerClassification.lean)

## Coverage of the paper

| Result | Lean statement |
| --- | --- |
| Complete classification for $5 ≤ n ≤ 25$, with arbitrary deletions and unrestricted insertions | [`small_classification`](LonelyRunner/Classification.lean) |
| Explicit tightness at five and eight runners, including coverage at every real time | [`five_exception` and `eight_exception`](LonelyRunner/Exceptions.lean) |
| Lower-half exclusion above 122 runners | [`lower_cutoff`](LonelyRunner/Cutoff.lean) |
| Sufficiency of both Goddyn–Wong gcd tests for all runner counts and multipliers meeting the hypotheses | [`passing_accelerations_tight`](LonelyRunner/Accelerations.lean) |
| Two upper-half deletions must match distinct inserted multiples for $n > 25$ | [`upper_matching`](LonelyRunner/Matching.lean) |
| Upper-half endpoint inequalities and congruence, valid for real time | [`upper_endpoint_test`](LonelyRunner/Endpoints.lean) |
| Part II, equation (4), and the necessity of the larger deletion’s gcd test under the size hypothesis $2T^2+T<r$, where $T$ bounds both multiplier–deficit products | [`failed_unit_eq` and `larger_passes`](LonelyRunner/Residues.lean) |
| Both gcd tests are necessary and sufficient for aligned speeds $mr,lq$ with $r<q$, $2T^2+T<r$ and $n-q≤30720$. For larger deficits Lean proves the implication from a stated prime-interval estimate. | [`upper_gcd_iff_of_size` and `primeWindow_of_nagura`](LonelyRunner/PrimeWindow.lean) |
| Executable rational endpoint test. A single failing residue certifies noncoverage for that pair. | [`endpointAccepts_of_covered`](LonelyRunner/UpperCheck.lean) |
| Both deletions are even under the same size hypothesis. In a passing test every prime at most the multiplier divides the deleted speed. | [`even_under_size` and `passing_prime_divides`](LonelyRunner/PrimeTests.lean) |
| Exact reduction of coverage on the real lap to finitely many cells for an individual speed set | [`covered_iff_cells`](LonelyRunner/Grid.lean) |

**Remaining open in this formalization.** For two upper-half removals and $n>25$, the unrestricted necessity of both gcd tests still relies on the paper. The remaining work includes formalizing the prime-interval estimate used at arbitrary deficits, proving the arithmetic cutoffs that place each pair in the appropriate regime, and verifying the exhaustive upper-half enumeration in Lean. The published C++ verifier can be replayed separately. [Part II](../upper-pair.md) · [C++ verifier](../upper-pair.cpp)

## Reproduce the proof

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager. From the repository root, run the following in a Unix shell.

```sh
cd formal
lake exe cache get
./verify.sh
```

The project pins Lean 4.19.0 and the mathlib revision in the manifest. The cache command downloads prebuilt mathlib dependencies. The verification script builds certificate modules one at a time, builds the public theorem library, and audits its principal theorems. A fresh verification can take considerable time and several gigabytes of memory. Subsequent builds reuse the compiled modules. To check just the two exceptional configurations, run `lake build LonelyRunner.Exceptions` in this directory. [Toolchain](lean-toolchain) · [Dependency manifest](lake-manifest.json) · [Axiom audit](Audit.lean)

## How the lower-half proof works

1. For $5 ≤ n ≤ 25$, each deletion pair has a rational open interval on which every retained speed misses the observer’s band. The interval length bounds the slower insertion. A second interval then bounds the faster insertion. Lean checks a remaining gap for each nonexceptional pair under those bounds. This establishes the result for arbitrarily large insertions. [Certificate checker and soundness proof](LonelyRunner/Census.lean)
2. For $26 ≤ n ≤ 122$, rational intervals associated with invertible residues bound the slower speed. Tests at opposite residues and a count of invertible residues exclude most configurations. Seven deletion parameters use explicit gap certificates. Lean checks every row and its coverage of the claimed integer range. [Interval and residue tests](LonelyRunner/Sieve.lean) · [Lower-half checker](LonelyRunner/LowerTable.lean)
3. For $n>122$, opposite residues exclude a fast second insertion. In the other case, counting invertible residues bounds $n$ in terms of the deleted speed and its totient. The inequality $r ≤ 2φ(r)^2$ and a finite arithmetic check yield a contradiction. This is a different proof of the cutoff from the one in the PDF. [Counting argument](LonelyRunner/Cutoff.lean) · [Totient bound](LonelyRunner/Counting.lean)

The Python generators use exact fractions to find certificates. Lean checks their contents using kernel reduction. Replaying the theorem library requires neither Python nor the C++ verifiers. To regenerate the committed tables with Python 3.9 or later, run these commands from this directory.

```sh
python3 tools/generate_census.py $(seq 5 25)
python3 tools/generate_lower.py
```
