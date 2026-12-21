# Zhang–Wan Conjecture 1.4 fails at dimension two and at redundancies three and four

## Setting and published question

Let \(q\) be any odd prime power. Let \(E/\mathbb F_q\) be a smooth
projective elliptic curve with \(N=\#E(\mathbb F_q)\ge q+4\). Choose any
\(O\in E(\mathbb F_q)\) as origin. Put \(D=E(\mathbb F_q)\setminus\{O\}\)
in any fixed order and \(n=N-1\). For a rational divisor \(G\), let
\(L(G)=\{0\}\cup\{f\in\mathbb F_q(E)^*:\operatorname{div}(f)+G\ge0\}\).
Write \(C_j=C_L(D,jO)=\{(f(P))_{P\in D}:f\in L(jO)\}\).
The distance of a word in \(\mathbb F_q^n\) to a code is the minimum number
of unequal coordinates between it and a codeword. The covering radius is
the maximum such distance, and the words at that distance form the set
\(\mathrm{DH}\) of deep holes.

Zhang and Wan, [*On Deep Holes of Elliptic Curve Codes*, arXiv:2207.12584v1,
Conjecture 1.4, p. 4](https://arxiv.org/pdf/2207.12584v1#page=4), with the
odd-characteristic convention on p. 3, conjecture that for every such
choice and every integer \(2\le k\le N-4=n-3\),
\[
\mathrm{DH}(C_k)=C_{k+1}\setminus C_k. \tag{ZW}
\]

## Theorem

1. **(ZW) is false for every admissible curve and origin at \(k=2\).**
   Use any Weierstrass model \(y^2=F(x)\) with \(F\) a squarefree monic
   cubic and \(O\) at infinity. Let \(s\) be the number of abscissas
   with two points in \(D\). The radius is \(n-3\). Independently choose
   a sign \(\epsilon_x\in\{1,-1\}\) at each such abscissa, using sign
   one elsewhere. The words
   \[
   (a+b x(P)+c\epsilon_{x(P)} y(P))_{P\in D},
   \qquad a,b\in\mathbb F_q,\quad c\in\mathbb F_q^*,
   \]
   constitute exactly \(2^{s-1}(q-1)q^2\) distinct deep holes. Of these,
   precisely the constant sign choices on the two-point fibers give the
   proposed set. Thus at least \((2^{s-1}-1)(q-1)q^2\) deep holes are
   missed. In particular, over \(\mathbb F_3\) take \(F=x^3-x+1\), order
   the points lexicographically using representatives \(0,1,2\), and take
   the missed word \((2,1,1,2,1,2)\).

2. **(ZW) is false for every admissible curve and origin at both
   \(k=n-3\) and \(k=n-4\).** In either case set \(r=n-k\), take any
   full-rank parity-check matrix \(H\) over \(\mathbb F_q\) with kernel
   \(C_k\), and write \(X_P\) for its projective column at \(P\in D\)
   in \(\mathbb P^{r-1}(\mathbb F_q)\). The radius is \(r-1\).
   A word \(w\) is deep precisely when \(Hw^t\ne0\) and its projective
   point avoids the following set.
   * For \(r=3\), avoid all \(X_P\).
   * For \(r=4\), avoid all projective lines through two distinct
     \(X_P,X_Q\).

   Let \(M_r\) count the projective points outside the indicated set.
   The number of deep holes is \(M_r(q-1)q^k\), of which exactly
   \((M_r-1)(q-1)q^k\) are missing from the proposed set. Explicitly,
   \[
   M_3=q^2+q+1-n.
   \]
   For the other formula use the group \(G=E(\mathbb F_q)\) with identity
   \(O\), put \(T=\sum_{P\in D}P\), and let \(h_A\) be the number of
   unordered pairs of distinct points in \(D\) with sum \(A\in G\).
   For \(A\ne B\), let \(j_{A,B}\) count points of \(D\) occurring
   in both a pair of sum \(A\) and a pair of sum \(B\), with the same
   pair conventions. Then
   \[
   \begin{aligned}
   M_4={}&q^3+q^2+q+1-n-(q-1)\binom n2\\
       &+\frac12\sum_{A\in G,\ 2A\ne T} (h_Ah_{T-A}-j_{A,T-A})
       +\sum_{A\in G,\ 2A=T}\max(h_A-1,0).
   \end{aligned}
   \]
   Both counts exceed one. Uniformly as \(q\) grows,
   \(M_4=\tfrac58 q^3+O(q^{5/2})\), with absolute implied constant.

No classification in the remaining dimensions is asserted.
