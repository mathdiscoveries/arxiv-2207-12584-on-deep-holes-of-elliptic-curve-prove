# Proof of the failure of Zhang–Wan Conjecture 1.4

The source is Zhang and Wan, [*On Deep Holes of Elliptic Curve Codes*,
arXiv:2207.12584v1, pp. 3–5](https://arxiv.org/pdf/2207.12584v1#page=4).
The field is of odd characteristic. Conjecture 1.4 takes all rational
points except one, assumes \(N\ge q+4\), and includes both endpoints
\(2\) and \(N-4\). It concerns equality of sets of words, with no
quotient by permutations. We use the notation of the statement.

## 1. A distance bound and the dimension-two construction

On an elliptic curve, Riemann–Roch gives \(\dim L(jO)=j\) for positive
\(j\). A nonzero function in this space has at most \(j\) distinct zeros
away from \(O\), since its principal divisor has degree zero. Thus
evaluation is injective for \(j<n\). For every admissible \(k\),
\(C_{k+1}\setminus C_k\) has \((q-1)q^k\) words. Each has distance at
least \(n-k-1\) from \(C_k\), by applying the zero bound to the difference
from any function in \(L(kO)\).

Since the characteristic is odd, we can complete the square in a
Weierstrass equation with origin \(O\), giving \(y^2=F(x)\) as in the
statement. The pole orders of \(x,y\) at infinity are two and three,
and neither has another pole. Hence \(1,x\) and \(1,x,y\) are bases for
\(L(2O)\) and \(L(3O)\), respectively. At most three fibers have just
one point, so \(2s\ge n-3\ge q\) and \(s\ge2\).

For any received word \(w\), fix one coordinate \(P\) in a two-point
fiber. For all \(n-2\ge q+1\) coordinates \(Q\) outside that fiber form
\[
(w_Q-w_P)/(x(Q)-x(P)).
\]
Two slopes coincide. The affine function of \(x\) with this slope
through \((x(P),w_P)\) agrees on at least three coordinates, even if the
two other abscissas coincide. The radius is therefore at most \(n-3\),
and the initial bound shows equality.

Interchanging the two coordinates in any two-point fiber fixes every
word of \(C_2\). These interchanges preserve Hamming distance and carry
the proposed deep holes to the signed words in the statement. In a
two-point fiber with ordinate \(y\ne0\), the sum of the two entries
divided by two gives \(a+bx\), and their ordered difference divided by
\(2y\) gives \(c\epsilon_x\). Two such abscissas determine \(a,b\).
Thus the only duplication is simultaneous negation of \(c\) and all
\(s\) signs. The words in the proposed set are exactly those with
constant sign on the two-point fibers. This proves the count and the
strict failure.

In the ternary example the cubic has derivative \(-1\) and takes value
one at every field element. Thus \(D\) consists of the six ordered pairs
\((x,1),(x,2)\) for \(x=0,1,2\), and \(N=7=q+4\). Swapping only the first
pair in the evaluation of \(y\) gives the displayed word. Its distance is
three and its signs are nonconstant. This alone refutes the conjecture.

## 2. Syndromes at the other end of the range

Fix \(r=3\) or \(4\) and \(k=n-r\), admissible since \(n\ge6\).
For a parity-check matrix \(H\), the distance of \(w\) is the least
number of columns needed in a linear combination giving \(Hw^t\).
Indeed, an error vector has this syndrome exactly when subtracting it
from \(w\) gives a codeword. Any \(r-1\) columns are independent, since
a dependence would give a nonzero codeword of weight below \(r\),
contrary to the zero bound for \(L(kO)\). In particular the projective
columns are defined and distinct.

In the plane, through any point other than the columns there are
\(q+1\) lines. More than \(q+1\) distinct columns force two onto one
of these lines. This proves the distance upper bound two for \(r=3\).
For \(r=4\), quotient the four-dimensional vector space by the span of
one chosen column. The remaining \(n-1\ge q+2\) projected columns are
nonzero and projectively distinct by independence of triples. The
same plane argument writes any projected syndrome using at most two
columns, including the cases of zero or a column direction. Lifting
uses at most one further column. Thus the upper bound is three.

The lower bound from Section 1 proves equality in both cases and shows
that the proposed words are deep. Excluding syndromes obtainable with
at most \(r-2\) columns gives exactly the two avoidance criteria stated
in the theorem. Each projective direction represents \(q-1\) syndromes
and every syndrome has \(q^k\) preimages. The proposed words occupy
one direction because \(C_{k+1}/C_k\) has dimension one. Counting plane
points gives \(M_3=q^2+q+1-n>1\), since \(n\le2q\) by the two-point
fiber bound.

## 3. Counting the secants for four parity checks

For four distinct coordinates forming a set \(B\), the four columns
are coplanar precisely when a nonzero codeword is supported on \(B\).
The \(n-4=k\) prescribed zeros then force the entire divisor of its
function to be
\[
\sum_{P\in D\setminus B}(P)-k(O).
\]
By the elliptic curve identification \(E\simeq\operatorname{Pic}^0(E)\),
\(P\mapsto[(P)-(O)]\), this divisor is principal exactly when
\(\sum_{P\in B}P=T\) in the group. This criterion works over the base
field. For instance, a function with that divisor over the algebraic
closure can be normalized to leading coefficient one at \(O\) in a
rational local parameter, making it Frobenius invariant.

No three columns are collinear, so each pair gives a distinct line,
with exactly \(q-1\) points other than its endpoints. Start by counting
the columns once and these additional points with multiplicity. This
gives \(n+(q-1)\binom n2\). Two distinct lines sharing an endpoint
meet only there. Two lines with disjoint endpoints intersect precisely
when coplanar, equivalently when their two pair sums add to \(T\).
Their intersection is rational and is not a column.

At any noncolumn point on three or more lines, every two of the pair
sums must add to \(T\). Hence all sums are the same \(A\) and \(2A=T\).
There are two kinds of corrections to the initial count.

* When \(A\ne T-A\), each disjoint choice of a pair of each sum gives
  one point counted twice and no third time. Pairs of a fixed sum form
  a matching, because the partner of \(P\) is forced to be \(A-P\).
  Therefore exactly \(j_{A,T-A}\) choices among \(h_Ah_{T-A}\) share
  an endpoint. Summing the difference over these \(A\) counts each
  intersection twice, giving the factor one half.
* For \(2A=T\), the \(h_A\) lines have pairwise disjoint endpoints and
  meet pairwise. If at least two exist, they all go through one point.
  Indeed, a third line missing the meeting point of the first two
  would lie in their plane and put six columns there. A plane contains
  at most four columns, since any five columns in a plane would
  give two coplanar quadruples sharing three entries, whose fourth
  entries must coincide by the sum criterion. Thus the excess here is
  \(\max(h_A-1,0)\). A line of another sum cannot also meet them at
  that point by the same sum criterion.

Subtracting the corrected union size from \(q^3+q^2+q+1\) proves the
formula for \(M_4\).

## 4. Strictness and leading term

Write \(B_q(n)=q^3+q^2+q+1-n-(q-1)\binom n2\). Both corrections are
nonnegative. By [Hasse's bound](https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf#page=1),
\(n\le q+2\sqrt q\). For \(q\ge25\) this gives \(n\le7q/5\), so
\[
 B_q(n)\ge q^3+q^2+q+1-7q/5-49q^3/50>1.
\]
For smaller odd prime powers, \(B_q(n)\) decreases with \(n\). At
\(n_*=q+\lfloor2\sqrt q\rfloor\) the values are

| \(q\) | 3 | 5 | 7 | 9 | 11 | 13 | 17 | 19 | 23 |
|---|---|---|---|---|---|---|---|---|---|
| \(B_q(n_*)\) | 4 | 3 | -8 | -35 | 87 | 80 | 395 | 895 | 1776 |

For \(q=7,9\), lowering \(n_*\) by one already gives 59 and 78.
At the two remaining endpoints, use the involution \(P\mapsto A-P\)
on \(G\). It has at most four fixed points, since the kernel of
doubling consists of the origin and at most three points with \(y=0\).
Deleting the origin loses at most one pair, so
\(h_A\ge\lceil(N-6)/2\rceil\). There are at least \(N-4\) indices
with \(2A\ne T\), and \(j_{A,T-A}\le n\). For \((q,n)=(7,12)\)
the first correction is at least \(9(4^2-12)/2=18\), and for
\((9,15)\) it is at least \(12(5^2-15)/2=60\). Both suffice.

Finally \(n=q+O(\sqrt q)\), \(h_A=N/2+O(1)\) uniformly by the same
involution, and at most four sums solve \(2A=T\). The first correction
is \(N^3/8+O(N^2)\), the second is \(O(N)\), and
\(B_q(n)=q^3/2+O(q^{5/2})\). This proves the asserted uniform leading
term.

The parameter range is unbounded. For example \(y^2=x^3-x\) has four
points over \(\mathbb F_3\), hence trace zero. Its Frobenius satisfies
\(\pi^2=[-3]\) by the Frobenius characteristic equation. Over
\(q=3^{4d+2}\) for integers \(d\ge0\), the Frobenius is therefore
\([-\sqrt q]\). Its fixed points form the kernel of multiplication by
\(1+\sqrt q\), of size \((1+\sqrt q)^2\) since this integer is prime to
three. These curves satisfy the required point bound.

## 5. Archived Lean finite checks

Within this package, `EllipticCurveDeepHoles/TernaryWitness.lean` proves
algebraically the exact ternary census (`216` deep holes, `18` proposed,
`198` missed, `72` fiber-signed) for `y² = x³ - x + 1` over `𝔽₃`, and
`EllipticCurveDeepHoles/Sanity.lean` instantiates the conditional
theorems on that curve (combining `C2`'s `216` deep holes with `C4` to
derive `M₄ = 12` and applying `C5` to identify
`quarticFormula ternaryCurve = 12`). The universal statements follow
from Sections 1–4.
