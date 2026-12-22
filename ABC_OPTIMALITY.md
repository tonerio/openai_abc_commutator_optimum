# The optimal common budget for the sign-matrix commutator

**Result.** The largest uniform constant for strict positivity in the displayed commutator estimate of the [abc manuscript](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L2211-L2275) is **1/25**, including the endpoint. The manuscript uses \(10^{-4}\) as a sufficient constant. This is a factor of 400 in each of two simultaneous budgets. It does **not** determine the optimal constant for freeness, polarization or abc.

Lean statements: [positive endpoint](CommutatorAndRank.lean#L743), [uniform budget](Formulas.lean#L42), [exact optimum](SharpBudget.lean#L555), [failure at every larger constant](SharpBudget.lean#L506).

## 1. The question

Let \(A\) be an \(n\times f\) matrix with entries \(1,-1\), \(n,f>0\). Its rows \(a_i\) obey the two assumptions of *polar:moments* (lines 1902–1909): for every \(v\in\mathbb R^f\), with \(M=\|v\|^2\) and \(y_i=(a_iv)^2\),
\[
 \sum_i y_i=nM,\qquad \sum_i y_i^2\le 3nM^2 .
\]
Fix any integer \(q\ge 2\). Retain a set of rows \(I\) and choose integer degrees \(0\le d_i<q\) on \(I\). The budgets are **separate**:
\[
 \#I^c\le cn,\qquad \sum_{i\in I}d_i\le cnq .
\]
We ask when
\[
 H(v)=\sum_{i\in I}(q-1-2d_i)y_i>0\quad(v\ne0)
\]
is guaranteed for every such choice. This is the quadratic form of the matrix of commutators in the Koszul argument, before any use of exterior algebra.

## 2. A square that prices both losses

Put \(p=q-1\), and define the loss weight \(w_i=1\) on deleted rows, \(w_i=2d_i/p\) elsewhere. Using \(d_i^2\le p d_i\) and \(q/p\le2\) gives
\[
 \sum_i w_i \le (1+2q/p)cn\le5cn,\qquad
 \sum_i w_i^2\le (1+4q/p)cn\le9cn .
\]
Sum \((2y_i-M-5w_iM)^2\ge0\) and substitute the first moment. Since \(H=p(nM-\sum_i w_i y_i)\), the result is
\[
 20M H \ \ge\ p(11-275c)nM^2+
        4p\left(3nM^2-\sum_i y_i^2\right).
\]
This proves strict positivity below \(1/25\). Lean proves a slightly finer estimate before relaxing the budgets, using the actual sum of degrees and the actual number of deleted rows (theorem *joint_square*).

## 3. Why equality cannot occur for signs

The endpoint is delicate. The two scalar moment inequalities **for one direction** do not preclude equality. For \(q=2\), take 25 squared scores: 22 equal to \(1/2\) at degree zero, one deleted score 3, two at degree one equal to \(11/2\). These have mean 1, second moment 3, and \(H=0\). This is *scalar_endpoint*, a counterexample only to an overstatement of the scalar argument.

For an actual matrix assume \(H(v)\le0\) at \(c=1/25\) and \(v\ne0\). All estimates above must be equalities. In particular \(q=2\) (otherwise \(q/p<2\)), a row is deleted, and some retained rows have degree zero. On **every** retained row of degree zero, \(y_i=M/2\); on every deleted row, \(y_i=3M\).

Take a deleted score \(b=a_jv\) and write \(a=\sqrt{M/2}\). Since \((b/a)^2=6\), \(b\notin\mathbb Q a\). Choose a rational-linear endomorphism \(F\) of \(\mathbb R\) killing \(a\) but not \(b\), for instance the identity minus a projection onto \(\mathbb Q a\). No continuity is needed. Apply \(F\) to every component of \(v\), giving \(v'\). Rationality of the rows implies \(a_i v'=F(a_i v)\); in particular \(v'\ne0\). All degree-zero rows now vanish. The remaining retained rows have coefficient \(-1\), so \(H(v')\le0\). Reapply equality analysis, which is legitimate because the two moments hold for **all** directions. A degree-zero row must now have squared score \(\|v'\|^2/2>0\), a contradiction.

This step works for arbitrary rational matrices under the same moment assumptions. Lean: *rigid*, *separator*, *rational_endpoint*.

## 4. A finite sign-matrix obstruction above the cutoff

Start with \(f=97\). Use rows of signs with sums \(7,17,23\), respectively, with multiplicities \(529,22,49\). For each row include every permutation of its coordinates (with multiplicity). There are \(600\cdot97!\) rows; no enumeration is required. The multiplicity-weighted second and fourth moments of the row sums, divided by 600, are \(97\) and \(3\cdot97^2-2\cdot97\).

These two checks in the all-ones direction imply the required moments in every direction. Indeed, the exchangeable row distribution gives a common mean product for each pair of distinct entries, and the second moment forces that mean to vanish. In the fourth moment, terms with repeated indices are now determined by the pair moments and the sign condition. The remaining four-distinct mean product is constant and is forced to vanish too. Consequently
\[
 \mathbb E (a_i v)^4=3\|v\|^4-2\sum_j v_j^4.
\]
The proof in *moments* gives this identity without assuming independence.

Delete the middle orbit, take \(q=2\), and give the high orbit degree one, the low orbit degree zero. Both budgets hold at \(c=49/1200\). The all-ones vector has zero energy since \(529\cdot7^2=49\cdot23^2\).

## 5. Closing the gap all the way to 1/25

Use odd row sums \(a,b,z\) with
\[
 a^2+z^2=2b^2,\qquad b\equiv1\pmod6,\qquad f=(b^2+2)/3.
\]
Put \(N=3(b^2-a^2)^2\). Before taking permutations, use the integer multiplicities
\[
 L=z^2(b^2-1),\qquad D=N-2b^2(b^2-1),\qquad U=a^2(b^2-1).
\]
Their sum is \(N\), and \(La^2=Uz^2\). Expansion gives the required moments:
\[
 La^2+Db^2+Uz^2=Nf,\qquad La^4+Db^4+Uz^4=Nf(3f-2).
\]
Thus the same construction has zero energy whenever the counts and row sums are feasible.

For the required progression of squares let
\[
 u=6k+1,\quad v=6\lfloor xu/6\rfloor,\quad
 a=u^2-v^2-2uv,\quad b=u^2+v^2,\quad z=u^2-v^2+2uv .
\]
The continuous function \(((1-x^2-2x)/(1+x^2))^2\) takes the value \(1/6\) on \([0,1/3]\); fix such an \(x\). Then \(a^2/b^2\to1/6\) and \(1/b^2\to0\). All three sums have the required parity and lie between 0 and \(f\) for large \(k\). Dividing the counts by \(b^4\) shows \(D/N\to1/25\), \(U/N\to2/25\); all multiplicities are eventually positive. For every \(c>1/25\), eventually both \(D/N<c\) and \(U/N<2c\). This proves optimality with finite, unweighted sign matrices. The Lean proof uses inequalities on integer counts and a permutation product, not a limiting measure masquerading as a finite witness.
