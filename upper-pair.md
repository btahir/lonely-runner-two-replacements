# Two upper-half replacements in the classical Lonely Runner problem

**Theorem.** Start with the positive speeds $1,\ldots,n-1$ at zero. Remove two distinct indices $r,q>(n-1)/2$ and insert any distinct integers $w,y\ge n$. The resulting set has loneliness at most $1/n$ if and only if the insertions can be matched to the removals as $mr,lq$, and both of the following tests pass:

$$
 \gcd(r,b)>1 \quad (n-r\le b<m(n-r)),\qquad
 \gcd(q,b)>1 \quad (n-q\le b<l(n-q)).
$$

The quantified $b$ are integers. The passing configurations have loneliness exactly $1/n$. Thus the answer to the final question in Zhang's Question 8.1 is yes, with unrestricted inserted speeds. Goddyn and Wong's Theorem 3.1 proves sufficiency. We prove necessity below. For $n=4$ any modification under discussion retains speed 1, and Cusick's classification gives the consecutive set as the unique primitive tight triple, with the three-speed Lonely Runner bound already known. Smaller $n$ allow no pair of upper-half removals. We henceforth take $n\ge5$. [Zhang, Question 8.1](https://arxiv.org/html/2608.13599v3) · [Goddyn and Wong, Sections 1 and 3](https://www.sfu.ca/~goddyn/Papers/063tight_lonely_runner.pdf)

## 1. An interval the second insertion must cover

Write $L(V)=\max_t\min_{v\in V}\|vt\|$ and assume $L(V)\le1/n$. At $t=1/r$ a multiple of $r$ is needed, so there is an inserted multiple. Write $mr$ for the smallest one and $y$ for the other insertion. Put $d=n-r$. For any $b$ coprime to $r$ with $d\le b<\min(md,n)$, choose $p$ with $pb\equiv1\bmod r$. Consider times $t=(p-z/n)/r$ with

$$
 1/m< z < Z=\min(d/b,(n-1)/m).
$$

The speed $mr$ has distance greater than $1/n$. An original retained speed $v$ can cover only if $|j-vz/n|\le r/n$ for some integer $j\equiv vp\bmod r$. Since $z\le1$, only 0 and 1 are possible. Zero would require $r\mid v$. One would require $v\equiv b\bmod r$, hence $v\le b$ because $b+r\ge n$, but $vz<d$. Thus $y$ covers this entire open interval. Its closed covering bands are disjoint, so the same band covers both endpoints by continuity. For a single integer $j$ we obtain

$$
 jb\equiv y\pmod r,\qquad |j-y/(mn)|\le r/n,\qquad |j-yZ/n|\le r/n. \tag{1}
$$

Here $j\ge1$. A negative integer fails the first inequality, and zero requires $r\mid y$ and $y\le mr$, contrary to the choice of the smallest inserted multiple. Comparing the interval's length with the band width $2/(ny)$ gives

$$
 \frac{y}{mn}\le
 \max\left(\frac{2r}{n(n-2)},\frac{2rb}{n(md-b)}\right). \tag{2}
$$

In particular there are **at most four** units modulo $r$ in the integer interval $[d,\min(2md/3,n-1)]$. If there is one, (2) gives $y/(mn)\le4r/n$. Every $j$ for those units belongs to the same interval of length $2r/n<2$ and satisfies $1\le j\le4$. Also $\gcd(j,r)=\gcd(y,r)$. If two consecutive $j$ occur, this gcd is 1, and each gives only one residue $b$. If just one occurs, it gives at most $\gcd(j,r)\le4$ residues. The interval has at most $r$ integers.

## 2. The minimum multiples are distinct

Order the removed indices as $r<q$ and suppose the minimum $mr$ for $r$ is also a multiple of $q$. Then $m\ge3$, and $m(q-r)$ is a positive multiple of $q$. Consequently $md\ge q+m(n-q)\ge n+2$. Equation (1) applies to a full residue system of units in $[d,n-1]$.

There is a unit $b$ in this interval with $b\le d+r/2+2$. Indeed there is a unit between $r/2$ and $r/2+2$: take $(r+1)/2$ for odd $r$, $r/2+1$ for $4\mid r$, and $r/2+2$ for $r\equiv2\bmod4$. If this is below $d$, take $r-1$ for $d<r$ and $r+1$ for $d=r$. Equation (2) now gives $y/(mn)<4$, since $md-b\ge r/2$. Apply (1) at $b\equiv1,-1\bmod r$. The two positive integers $j_+,j_-\le4$ have sum divisible by $r$. Hence $r\le8$.

For $3\le r\le8$ substitute $m_0=q/\gcd(q,r)$ in the right side of (2), which only increases that bound, and take the smallest unit $b\ge d$. For each such $r$, the maximum over $r+2\le n\le2r$ and $r<q<n$ of the floor of the sum of this bound and $r/n$ is at most 1. The verifier checks all 83 triples. The required positive sum is then 2, still smaller than $r$. This proves the claim. In particular the two minima use the two different insertions.

## 3. When the residues can be compared as integers

Write the minima as $mr,lq$, let $e=n-q<d$, and put $T=\max(md,le)$. It suffices in this section that

$$
                    n-\lfloor T/2\rfloor>2T^2+T .            \tag{3}
$$

Both removed indices are at least the left side. For any failed test at $r$ we have $b<md<n$, and $j<l/m+1$ in (1). Thus $jb<ld+md\le T^2+T$ and $|l(d-e)|\le T^2$. The congruence in (1) gives the integer equality $jb=l(d-e)$. The argument at $q$ would instead give $jb=m(e-d)<0$, impossible. Thus **the larger removed index $q$ passes its test**. In particular $e\ge2$, and every prime $p\le l$ divides $q$, since the first power of $p$ at least $e$ lies in $[e,le)$.

Condition (3) also gives $m<n-1$, so $Z=d/b$. Substituting $jb=l(d-e)$ and $y=lq$ in the second inequality in (1) gives $ler\le rb$. Every failed $b$ at $r$ therefore satisfies

$$
 b\ge le,\qquad b\mid l(d-e),\qquad \frac{l(d-e)}b<\frac lm+1. \tag{4}
$$

Suppose a failure exists. The integer $r$ is even. Otherwise the first power of two $P\ge d$ is itself a failed $b$. As $q$ is even and $d-e=q-r$ is odd, (4) forces $P\mid l$, contradicting $P\ge le>l$.

Fix a failed $b$, and write $H=d-e$, $g=\gcd(b,H)$ and $a=H/g$. Every prime dividing $g$ divides $H$ and is coprime to $r$, hence is also coprime to $q=r+H$. Since $b/g\mid l$, we have $g\ge b/l\ge e$. The passing test at $q$ forces $g\ge le$. Also $g$ is odd and $a$ is even since $r,q$ are even. From $b\ge ga+e$ we have $a+1\le b/g\le l$. Every prime dividing $a+1$ divides $q$, and divides neither $a$ nor $g$, hence is coprime to $r=q-ga$. Thus $b'=g(a+1)$ is coprime to $r$, and $d\le b'\le b$. Applying (4) to $b'$ gives

$$
 (a+1)\mid l,\qquad \frac{la}{a+1}<\frac lm+1 .
$$

Using $l\ge a+1$ gives $(m-1)(a-1)<2$. Since $a$ is positive and even, $m=a=2$. The last inequality then gives $l<6$ and $3\mid l$, whence $l=3$ and $H=2g$.

Every odd prime dividing $q$ is now coprime to $r=q-2g$. This includes 3 and all odd primes in $[e,3e)$. List these latter primes, and repeat the list scaled by $3,3^2,\ldots$. Consecutive values are in a ratio less than two. Within a list this follows from Bertrand's postulate. Across two lists it suffices that the last prime exceeds $3/2$ times the first. For $e>25$, Nagura's theorem gives a prime between $e$ and $6e/5$ and another between $2e$ and $12e/5$. For $2\le e\le25$ the verifier checks the inequality directly. The last prime of each list is below the first of the next since all listed primes are in $[e,3e)$. [Nagura's theorem](https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_pdf)

Now $d=2g+e\ge7e$ lies above the first list. Some member $B$ lies in $[d,2d)$. All its prime factors divide $q$ and are odd, so $B$ is coprime to both $r$ and $g$. It is another failed test at $r$. But (4) requires $B\mid lH=6g$, forcing $B\le6$, whereas $B\ge7e$. This contradiction proves the theorem under (3).

## 4. Bounds for the remaining finite check

For $n\ge26$, each upper-half index $r\ge13$ has at least five units in a full residue system. For example $\varphi(r)\ge\sqrt{r/2}$ follows prime power by prime power, and the remaining cases through 50 are immediate. Put $J=2^{\omega_{\max}}$, where $\omega_{\max}$ is the largest possible number of distinct prime factors of an integer at most $n$. Kanold's bound for the Jacobsthal function gives a unit in every $J$ consecutive integers. The fifth unit $b_5$ from $d$ occurs in $[d,n-1]$ and satisfies $b_5<d+5J$. Section 1 gives $2md/3<b_5$. Hence $d<15J$ and $md<30J$. [Kanold's bound as quoted in Zhang, Section 2.3](https://arxiv.org/html/2608.13599v3)

For $n\ge10^{11}$, one has $n>4000J^2$. At $10^{11}$ the largest possible count of distinct prime factors is ten. At the next primorial $200560490130$ the inequality still holds with eleven primes, and consecutive primorials thereafter grow by factors greater than four while $J^2$ grows by four. As $T<30J$, condition (3) follows.

For $26\le n\le10^{11}$ one has $md\le30720$. Put $h=md$. Because $2h/3<b_5\le n-1$, at most four primes in $[\lceil h/2\rceil,\lfloor2h/3\rfloor]$ can fail to divide $r$. The product after omitting the four largest primes in that interval is therefore at most $n$. Exact enumeration of $2\le h\le30720$ bounds $h$ by 289 if $n\le10^{11}$ and by 235 if $n\le400000$. The first bound gives (3) above $400000$ and the second gives (3) above $112000$.

For $26\le n\le112000$, enumerate $1\le d\le\min(144,\lfloor n/2\rfloor)$ and all $m\ge2$ with $md\le289$ and $2md<3b_5$. The largest eligible $md$ at that particular $n$ is already an upper bound for $T$. If it does not certify (3), enumerate pairs of eligible minima. Retain only two distinct indices and speeds whose proposed minima are correct. Passing gcd tests prove tightness. Every other candidate fails (1) for at least one of its two indices.

For $5\le n\le25$ there is also a direct finite bound. Around $1/r$, for the smaller removal $r$, the original retained speeds are all strictly safe on an interval of length $D=2(n-r)/(nr(n-1))$, by their initial distances of at least $1/r$. On an interval of length $D$, speed $w$ covers measure at most $2D/n+2/(nw)$, by splitting into full periods and a remainder. If $u$ is the slower insertion, covering this interval requires $u\le4/((n-4)D)$. Let $s$ be the removed index matched to the faster insertion. At $1/s$ the slower insertion is also at least $1/s$ from an integer since it is not a multiple of $s$. All speeds other than the fast one are at most $u$, hence an interval of length $2(n-s)/(nsu)$ must be covered by the fast speed alone. Its speed is at most $su/(n-s)$. Enumerating the two possible matches with these bounds again leaves no failure of the gcd test compatible with (1).

The verifier checks 18,928,438 eligible pairs in the two finite ranges, including 220,745 in the smaller range. The count includes the pairs immediately certified by the gcd tests. No pair failing a gcd test satisfies all the interval inequalities. This completes necessity. [Finite verifier](upper-pair.cpp)

~~~sh
c++ -O3 -std=c++17 upper-pair.cpp -o /tmp/lr-upper-pair
/tmp/lr-upper-pair
~~~
