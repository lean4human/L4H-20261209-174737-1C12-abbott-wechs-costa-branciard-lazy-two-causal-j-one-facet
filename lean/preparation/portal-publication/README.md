# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Abbott–Wechs–Costa–Branciard’s facet conjecture for the lazy two-causal inequality J₁

## Original statement

    For a natural number $N\ge 2$, put $U=\{0,\ldots,N-1\}$ and represent input and output bit strings by the sets of positions with bit $1$, namely $T,A\subseteq U$. A deterministic lazy two-causal strategy chooses a nonempty proper first group $K\subsetneq U$ and a response $f:2^U\to 2^U$. For every input $T$, the output satisfies $f(T)\subseteq T$. The first group's output depends only on its own input, so for all $T,S\subseteq U$,
    $$
    T\cap K=S\cap K\quad\Longrightarrow\quad f(T)\cap K=f(S)\cap K.
    $$
    The complementary group's output may depend on all inputs. Write $P_f(T,A)=\mathbf{1}_{\{f(T)=A\}}$ for the resulting conditional table and let $C_N$ be the real convex hull of all such tables, allowing every nonempty proper first group.
    
    At input support $K$, every output outside $K$ is forced to be $0$, so the probability that all outputs in $K$ are $1$ is $p(K,K)$. In these coordinates Eq. (10) is $J_1(p)\ge 0$, where
    $$
    J_1(p)=\sum_{\varnothing\ne K\subsetneq U}p(K,K)-p(U,U).
    $$
    Prove that for every $N\ge 2$, all $p\in C_N$ satisfy $J_1(p)\ge 0$ and its equality face is a facet:
    $$
    F_N=\{p\in C_N:J_1(p)=0\},\qquad
    \dim_{\mathrm{aff}}F_N+1=\dim_{\mathrm{aff}}C_N.
    $$
    Here $\dim_{\mathrm{aff}}S=\dim_{\mathbb{R}}\operatorname{span}_{\mathbb{R}}\{p-q:p,q\in S\}$. The strategy that always outputs $0$ gives a point of $F_N$.

## Source or original work

    Abbott, Wechs, Costa and Branciard, Genuinely Multipartite Noncausality, arXiv:1708.07663v2, §3.3, pp. 6–7.

## Definitions and assumptions

    Each party receives a binary input and gives a binary output. The lazy rule forces output $0$ when the party receives input $0$. The number of parties $N$ is a natural number $N\ge 2$.
