# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A lower bound for every interior coefficient of the direct product

## Original statement

    For natural numbers $0\le k\le n$, let $Q_n(q)=\prod_{h=1}^n(1-q^h)$, with $Q_0=1$, and let $g(n,k;q)=Q_n(q)/(Q_k(q)Q_{n-k}(q))$ be the Gaussian polynomial in $\mathbb Z[q]$. A fitting pair of width $\mu$ consists of natural-number tuples $a=(a_1,\ldots,a_\mu)$ and $b=(b_1,\ldots,b_\mu)$ with $0\le a_1<\cdots<a_\mu\le b_1<\cdots<b_\mu$. For a positive integer base shift $\rho$, define $F_\rho(n,k;q)=g(n,k;q^\rho)\prod_{h=1}^{n-k}\sum_{\ell=0}^{\rho-1}q^{h\ell}$, with the empty product equal to one. For a fitting pair at unit weight, set $A_\rho(q)=\prod_{i=1}^{\mu}F_\rho(b_i,a_i;q)$. Write $D_\rho(n,k)=\rho k(n-k)+(\rho-1)(n-k)(n-k+1)/2$ and $d_\rho=\sum_{i=1}^{\mu}D_\rho(b_i,a_i)$.
    
    For every fitting pair of width $\mu\ge3$ and every positive integer $\rho$, the direct product $A_\rho$ has degree $d_\rho$. Writing $A_\rho(q)=\sum_{j=0}^{d_\rho}A_jq^j$, we have $A_0=A_{d_\rho}=1$ and $A_j\ge2$ for every integer $1\le j<d_\rho$.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    Fitting, width at least three, positive integral constant base shift, and unit weights.
