# A classification of all tight two-entry modifications

Let $[n-1]=\{1,\ldots,n-1\}$ and $L(V)=\max_{t\in[0,1]}\min_{v\in V}\|vt\|$, where $\|x\|$ is the distance to the nearest integer. All runners start at zero. Remove two distinct speeds from $[n-1]$ and insert two distinct integers at least $n$.

**Classification.** For every $n\ge5$, the following list consists of exactly the configurations with $L(V)\le1/n$. Every member has $L(V)=1/n$.

1. Both removals $r,q$ are in $[n/2,n-1]$. Match the insertions to them as $mr,lq$ with integer multipliers. Each removed speed must pass the Goddyn–Wong test: $\gcd(r,b)>1$ for every integer $n-r\le b<m(n-r)$, and likewise for $q,l$.
2. At $n=5$, remove $1,3$ and insert $6,8$, giving $\{2,4,6,8\}$.
3. At $n=8$, remove $2,3$ and insert $11,13$, giving $\{1,4,5,6,7,11,13\}$.

This answers Zhang's Question 8.1 with no upper limit on either inserted speed. If primitive speed sets are required, the second row drops out. The third row was listed as $T_3$ by Goddyn and Wong. Their theorem already proves that the first row is sufficient. Zhang obtained a complete one-entry classification and a two-entry census for $8\le n\le140$ with both insertions at most $8n$. Yongxian Zhang subsequently reported a quadratic upper speed bound for two replacements. The new assertion here is that the displayed list is exhaustive. This is a computer-assisted proof. [Question 8.1 and previous census](https://arxiv.org/html/2608.13599v3) · [Goddyn and Wong](https://www.sfu.ca/~goddyn/Papers/063tight_lonely_runner.pdf) · [Quadratic speed bound](https://doi.org/10.5281/zenodo.24567477)

The upper-half case is a separate proof. It first forces a distinct multiple for each removed speed. If one multiple fails its gcd test, the second must cover an interval whose two endpoints impose incompatible arithmetic requirements, with a bounded remainder checked in integers. The rest of this note handles any lower-half removal. [Upper-half proof](upper-pair.md)

For completeness, at $n=4$ the two additional possibilities are $\{2,4,6\}$ and $\{3,6,9\}$. At $n=3$ both original speeds are removed, leaving the pairs $\{a,2a\}$ with $a\ge3$. Both statements follow from the uniqueness of the primitive tight consecutive set for two or three moving runners. [Perarnau and Serra, Section 4](https://upcommons.upc.edu/server/api/core/bitstreams/bf89a465-0012-4feb-a008-0b64430e1c1b/content)

## 1. A lower removal leaves uncovered intervals

Suppose the removed speed $r$ has $2r<n$, and set $d=n-r$. For any integer $b\in[d,n-1]$ coprime to $r$, choose $p$ with $pb\equiv1\bmod r$ (use $p=0$ for $r=1$). Put

$$
 t=(p-z/n)/r,\qquad 1/2<z<d/b.
$$

Every retained original speed $v$ has distance strictly greater than $1/n$ at such times. Indeed, to cover requires $|j-vz/n|\le r/n$ with $j\equiv vp\bmod r$. Since $0<z<1$ and $v<n$, the only possible integers are 0 and 1. Zero requires $r\mid v$ and $vz\le r$, so $v=r$ is the only possibility. One requires $v\equiv b\bmod r$, hence $v\le b$ because $b+r\ge n$, and yet $vz\ge d$. Both alternatives are excluded.

Call $b$ a full-length test if also $2b\le3d$. Its interval includes all $1/2<z<2/3$, a time interval of length $D=1/(6nr)$. Write $x<y$ for the new speeds. If the test interval is covered, its length is at most $4D/n+4/(nx)$ since each speed $w$ covers at most $2D/n+2/(nw)$ of any interval of length $D$. Thus $x\le24nr/(n-4)$, so $x\le32r$ when $n\ge16$.

## 2. At most eleven full-length tests

Assume $n\ge16$ and at least one full-length test exists. If $y>12r$, a band of $y$ has width $2/(ny)<D$. Thus $x$ must meet every full-length test in its $1/2<z<2/3$ part. For this to happen there must be an integer $j$ with

$$
 (x/2-r)/n \ \le j\le\ (2x/3+r)/n,\qquad jb\equiv x\pmod r .
$$

Here $j\ge1$ since $x\ge n>2r$. The interval has length less than four using $x\le32r$ and $r<n/2$. Its upper endpoint is less than $67/6$, so $j\le11$. All possible $j$ for units $b$ have the same gcd $g=\gcd(x,r)$ with $r$. If $g\ge4$, at most one multiple of $g$ occurs, accounting for at most $g\le11$ residues $b$. For $g=1,2,3$, the interval accounts for at most six residues. The test range lies in a single residue system.

If $y\le12r$, both speeds are at most $12r$. The interval of possible $j$ for either speed has length less than two and upper endpoint less than $9/2$. Two consecutive admissible $j$ require $g=1$, otherwise one $j$ covers at most four residues. Together the speeds can meet at most eight tests. Thus in all cases there are at most eleven full-length tests.

For $n>1200$ a lower removal is impossible. If $r\le n/3$, all $\varphi(r)$ units in $[d,n-1]$ give full-length tests. The bound $\varphi(r)\ge\sqrt{r/2}$ gives $r\le242$ if $\varphi(r)\le11$. Direct evaluation gives $r\le30$, so $n\le32r\le960$. For $n/3<r<n/2$, we have $r>400$, and the full-length test range contains at least $\lfloor r/2\rfloor$ consecutive integers. For $401\le r<2310$ one has $24\cdot2^{\omega(r)}\le384$. The inequality $r\ge24\cdot2^{\omega(r)}$ also holds at the fifth primorial $2310$ and thereafter, since consecutive primorials grow by factors greater than two. Kanold's Jacobsthal bound gives at least twelve units in the range. This contradicts Section 2. [Jacobsthal bound](https://arxiv.org/html/2608.13599v3)

## 3. Exact finite classification below the cutoff

For $5\le n\le1200$ the verifier first checks that each lower removal has a full-length test, then applies the bounds on $x$ and the number of tests. For each remaining $x$ it subtracts its closed bands from each interval in Section 1. For a given $b$ these bands have $z$ endpoints $(nj-r)/x,(nj+r)/x$ with $jb\equiv x\bmod r$. Every residual interval $(A,B)$ forces $y\le2r/(B-A)$ and requires a single band of $y$ to contain it. Exact rational endpoint comparisons test that condition.

For each surviving pair and second removal, a sweep computes the gaps left by all retained speeds together with $x$. It suffices to sweep $[0,1/2]$ by reflection. If $x$ has already covered all the Section 1 intervals, this same sweep supplies a nonempty time gap of length $G$ and bounds $y\le2/(nG)$. This last bound is needed in exactly two slow-speed cases. Every resulting gap closure $[a,b]$ must satisfy $\lceil yb-1/n\rceil\le\lfloor ya+1/n\rfloor$. All operations use integers.

The calculation checks 1,281,629 choices of the slower speed and makes 175 final half-lap checks, leaving exactly the two exceptional configurations. At $t=1/n$ both have nearest distance exactly $1/n$. This establishes equality as well as the upper bound. [Finite verifier](lower-pair.cpp)

## Replay

From the repository root, run the following command with GCC or Clang installed. The script builds the two C++17 verifiers in a temporary directory and checks both parts. They use exact integer arithmetic, including 128-bit products.

~~~sh
./verify-two-replacements.sh
~~~

The upper verifier checks 18,928,438 eligible pairs as well as the small number-theoretic inequalities used in the proof. The infinite ranges follow from the arguments above. To verify the $n=8$ example separately, the repository's peak-time enumerator returns maximum $1/8$ at $t=1/8$.

~~~sh
python3 check.py 1 4 5 6 7 11 13
~~~
