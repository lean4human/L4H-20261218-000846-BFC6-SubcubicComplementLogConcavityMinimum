# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Least order of a zero-forcing log-concavity failure with subcubic complement

## Original statement

    The coefficients of the ordinary zero-forcing polynomial, in descending order of degree, count successful sets of initially white vertices by size. For the graph, write these counts as follows.
    
    $$
    c_0,c_1,\ldots,c_n,\qquad n=|V(G)|.
    $$
    
    Log-concavity fails if an interior index satisfies the strict inequality below.
    
    $$
    1\le j<n,\qquad c_j^2<c_{j-1}c_{j+1}.
    $$
    
    Prove that some graph in this class on 35 vertices has such a failure and that every graph in the class on fewer than 35 vertices satisfies all the log-concavity inequalities.

## Source or original work

    Anirudh Kishore, Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins, arXiv:2612.21558v1 (2026), Section 3, printed page 4, paragraph after the proof of Proposition 5.

## Definitions and assumptions

    Let G be a finite simple undirected graph whose complement has maximum degree at most three. The graph and its complement may be disconnected. Color a chosen set of vertices white and all other vertices blue. A blue vertex with exactly one white neighbor may turn that neighbor blue. The chosen white set is successful if a sequence of these moves turns every vertex blue.
