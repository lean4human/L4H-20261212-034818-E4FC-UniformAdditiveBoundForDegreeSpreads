# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Caro and Zarb’s uniform additive conjecture for degree spreads

## Original statement

    Let $\operatorname{MT}(n,d,k)$ be the minimum $k$-spread among $d$-trees on exactly $n$ vertices, and let $\operatorname{MD}(n,d,k)$ be the minimum $k$-spread among edge-maximal $d$-degenerate graphs on exactly $n$ vertices.
    
    Caro and Zarb conjecture that there is an absolute real constant $C>0$ such that for every integer $d\ge 1$ and every integer $k\ge 0$, there is an integer threshold $N(d,k)\ge d+1$ such that for every integer $n\ge N(d,k)$,
    
    $$\operatorname{MT}(n,d,k)\le \operatorname{MD}(n,d,k)+Cd$$

## Source or original work

    Yair Caro and Christina Zarb, Spreads of degrees in maximal degenerate graphs, 2026. Section Six, the conjecture immediately after Problem Thirty-Five.

## Definitions and assumptions

    Every graph is finite, simple and undirected. Its edges are unordered pairs of distinct vertices, with at most one edge per pair. Both graph classes below have exactly $n$ vertices, with $d,k,n\in\mathbb{N}$, $d\ge 1$, $k\ge 0$ and $n\ge d+1$.
    
    The $k$-spread of a graph $G$ is the largest number of vertices whose degrees in $G$ lie in a single interval $[a,a+k]$, where $a$ ranges over the nonnegative integers and both endpoints count.
    
    A graph is $d$-degenerate if every nonempty subgraph has a vertex of degree at most $d$ within that subgraph. It is edge-maximal $d$-degenerate if it is $d$-degenerate and adding any missing edge between its existing vertices destroys $d$-degeneracy.
    
    A $d$-tree starts with the complete graph $K_d$. Each new vertex is joined to precisely the vertices of an existing clique of size $d$.
