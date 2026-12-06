![Seven moving runners on concentric lanes at time 1/8. The two positions closest to the start are one eighth of a lap away.](assets/cover.png)

# Which two speed changes keep a Lonely Runner instance tight?

[Read the paper (PDF)](paper/two-replacements.pdf) · [Browse the proof](two-replacements.md) · [LaTeX source](paper/two-replacements.tex) · [Lean proofs](formal/) · [Replay the calculation](#replay-the-calculation)

Start a stationary observer and seven runners together on a circular track. Give the runners speeds 1 through 7, then replace speeds 2 and 3 with 11 and 13. At time $t=1/8$, the closest runners are exactly one eighth of a lap from the observer. At every other time, at least one runner is within that distance. Which other pairs of speed changes preserve this kind of equality?

Yuhan Zhang asked this question for $n-1$ moving runners and one stationary observer. Zhang’s census covered $8\le n\le140$ with new speeds at most $8n$. This repository gives a **proposed classification for all $n\ge5$, with no upper bound on either new speed**. The examples themselves were already known. The AI-assisted argument that the list is exhaustive is open for independent review. [Zhang, Question 8.1](https://arxiv.org/html/2608.13599v3) · [Goddyn and Wong](https://www.sfu.ca/~goddyn/Papers/063tight_lonely_runner.pdf)

## The proposed classification

For a speed set $V$, write $\lVert x\rVert$ for the distance from $x$ to the nearest integer. The greatest distance the closest moving runner ever gets from the observer is

$$
L(V)=\max_{0\le t\le 1}\;\min_{v\in V}\lVert vt\rVert .
$$

Remove two distinct speeds from $1,\ldots,n-1$ and insert two distinct integers at least $n$. The claim is that exactly the following choices have $L(V)\le 1/n$, and each achieves equality.

| Case | Removed speeds | Inserted speeds |
| --- | --- | --- |
| Goddyn–Wong accelerations | Two upper-half speeds $r,q\ge n/2$ | $mr,\ell q$, each passing the gcd test below |
| Five runners | 1 and 3 | 6 and 8 |
| Eight runners | 2 and 3 | 11 and 13 |

For $r\mapsto mr$, the test requires $\gcd(r,b)>1$ for every integer $b$ in $n-r\le b<m(n-r)$. Apply the same test to $q\mapsto\ell q$. The five-runner exception is a dilation of consecutive speeds. The eight-runner exception is primitive.

![Nearest distance for speeds 1, 4, 5, 6, 7, 11, 13 across the first half-lap. Its highest point is 1/8.](assets/eight-runner-envelope.png)

The graph follows the closest runner over a half-lap. Reflection supplies the other half. In the cover diagram, the rings separate runners for readability. Only their angles represent positions on the track.

## What Lean verifies

Lean proves the full lower-half classification. For every $n\ge5$, if either deletion is below $n/2$, the two exceptional rows in the table are the only configurations with loneliness at most $1/n$. This covers arbitrary inserted speeds and every real time on the track. Lean also proves the full classification through $n=25$, sufficiency of the Goddyn–Wong family for every $n$, and the distinct-multiple matching for upper-half deletions above 25.

The unrestricted necessity of the two upper-half gcd tests remains partially formalized. The proof guide identifies the checked endpoint and arithmetic results, the remaining steps in Part II, and the commands for independent verification. [Lean proof guide](formal/README.md) · [Main lower-half theorem](formal/LonelyRunner/Results.lean)

## Replay the calculation

From the repository root on a Unix-like system, compile and run both exact-arithmetic verifiers with GCC or Clang and C++17 support.

```sh
./verify-two-replacements.sh
```

The upper-half verifier checks **18,928,438 pairs**. The lower-half verifier checks **1,281,629 candidate speeds** and performs **175 final interval checks**, leaving the two exceptions in the table. The written argument explains why these finite checks cover unbounded inputs. [Lower-half reduction](two-replacements.md) · [Upper-half reduction](upper-pair.md)

For a quick check of the example in the figures, use Python 3.9 or later.

```sh
python3 check.py 1 4 5 6 7 11 13
# Maximum 1/8 at time 1/8
```

## Read or review the paper

Part I constructs intervals exposed by removing a lower-half speed. Part II explains why two upper-half removals must match distinct multiples and why the gcd tests are necessary. A review of those reductions, a counterexample with explicit speeds, or a reference to an earlier classification would be welcome. [Open a review issue](https://github.com/btahir/lonely-runner-two-replacements/issues)

To build the paper with a standard TeX Live installation, run this command from the repository root.

```sh
latexmk -pdf -outdir=paper paper/two-replacements.tex
```
