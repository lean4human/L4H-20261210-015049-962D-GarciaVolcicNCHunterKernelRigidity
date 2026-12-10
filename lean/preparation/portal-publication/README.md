# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Garcia–Volčič Conjecture 4.5 on the kernel at the sharp noncommutative Hunter bound

## Original statement

    Let $n,d\ge 2$ be integers and let $X_1,\ldots,X_n$ be bounded self-adjoint operators on a complex Hilbert space. For a word $w=(w_1,\ldots,w_k)$ on $\{1,\ldots,n\}$, let $m_i(w)$ be the number of occurrences of $i$ in $w$. The noncommutative complete homogeneous symmetric polynomial evaluated at the tuple is
    
    $$
    H_k(X_1,\ldots,X_n)=\sum_{w\in\{1,\ldots,n\}^k}
      \frac{\prod_{i=1}^n m_i(w)!}{k!}\,X_{w_1}\cdots X_{w_k}.
    $$
    
    For these \(n,d\), the sharp constant in the paper’s lower bound is given by the following formula.
    
    $$
    A=\binom{n-1+d}{d},\qquad B=\binom{n-1+2d}{2d},\qquad
    \mu_{n,d}=\begin{cases}
    \displaystyle\frac{B}{A(A+1)} & d\text{ odd},\\[4pt]
    \displaystyle\frac{B}{A(A+n-1)} & d\text{ even}.
    \end{cases}
    $$
    
    Garcia and Volčič conjecture that every such tuple satisfies the kernel identity
    
    $$
    \ker\!\left(H_{2d}(X_1,\ldots,X_n)-\mu_{n,d}\sum_{i=1}^n X_i^{2d}\right)
    =\bigcap_{i=1}^n\ker X_i.
    $$

## Source or original work

    Stephan Ramon Garcia and Jurij Volčič, A noncommutative generalization of Hunter’s positivity theorem, arXiv:2503.12376v2 (2025), doi:10.1090/proc/17480. §4, Conjecture 4.5, p. 11, immediately after Example 4.4.

## Definitions and assumptions

    The integers $n$ and $d$ are at least $2$. Each $X_i$ is a bounded complex-linear self-adjoint operator on the same complex Hilbert space. The space can have any dimension.
