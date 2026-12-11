# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A stronger packing coloring for two-saturated subcubic graphs

## Original statement

    Every finite simple undirected $2$-saturated subcubic graph $G$ with $g_3(G)=3$ admits a $(2,2,2,2,3)$-packing coloring.
    
    That is, there exists a coloring $c:V(G)\to\{1,2,3,4,5\}$ such that any distinct vertices $u,v$ with $c(u)=c(v)\in\{1,2,3,4\}$ satisfy $d_G(u,v)>2$, and any distinct vertices with $c(u)=c(v)=5$ satisfy $d_G(u,v)>3$. The color labels are distinct, and a color class may be empty.

## Source or original work

    Ayman El Zein and Maidoun Mortada, Impact of local girth on the S-packing coloring of k-saturated subcubic graphs, arXiv preprint 2603.25113, version one, 2026. Section Five, page twenty-seven, Conjecture Five.

## Definitions and assumptions

    The finite graph $G$ is simple and undirected. It is subcubic if every vertex has degree at most $3$. It is $2$-saturated if each vertex of degree $3$ has at most two neighbors of degree $3$.
    
    The local girth $g(v)$ is the length of the shortest cycle through $v$, and is $\infty$ if no cycle contains $v$. The parameter $g_3(G)=\max\{g(v):\deg_G(v)=3\}$ equals $3$ exactly when $G$ has at least one vertex of degree $3$ and every vertex of degree $3$ belongs to a triangle. The graph may be disconnected. The distance $d_G(u,v)$ is $\infty$ when there is no path from $u$ to $v$.
