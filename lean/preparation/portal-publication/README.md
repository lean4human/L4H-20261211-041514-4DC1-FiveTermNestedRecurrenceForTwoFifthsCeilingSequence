# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can a five-term nested recurrence generate the ceiling sequence of slope two fifths?

## Original statement

    Do there exist integer shifts $s_1,\ldots,s_5$, positive integer lags $a_{ij}$ for $1\le i\le 5$ and $j\in\{1,2\}$, an integer constant $\nu$, and a finite list of positive integer initial values $R(1),\ldots,R(c)$ with $c\ge 1$ such that the recurrence
    $$
    R(n)=\sum_{i=1}^{5}R\!\bigl(n-s_i-R(n-a_{i1})-R(n-a_{i2})\bigr)+\nu .
    $$
    generates $B(n)=\left\lceil \frac{2n}{5}\right\rceil$ as its unique solution on the positive integers?

## Source or original work

    Abraham Isgur, Vitaly Kuznetsov, and Stephen M. Tanny, Nested Recursions with Ceiling Function Solutions, arXiv preprint, 2012. The example on page six describes the parameter search. Table 3.1 and its discussion on page eight report the outcomes, with a partial search for the five-term case recorded in footnote four.

## Definitions and assumptions

    The initial values agree with $B(n)$ for $1\le n\le c$. At every step $n>c$, all inner indices $n-a_{ij}$ and all outer indices $n-s_i-R(n-a_{i1})-R(n-a_{i2})$ must lie in $\{1,\ldots,n-1\}$. The displayed recurrence must hold at every such step. Uniqueness is among integer-valued sequences on the positive integers with the same initial values and legal recursive steps.
