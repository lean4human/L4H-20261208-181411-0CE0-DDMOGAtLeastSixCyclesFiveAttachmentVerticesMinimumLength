# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum common cycle length for at least six directed cycles with five attachment vertices

## Original statement

    For each integer $p\ge 6$, find the least common length $L\ge 3$ for which $p$ vertex-disjoint directed $L$-cycles form an ornament with exactly five attachment vertices on some finite difference distance magic oriented base graph with its given labeling. Prove that the minimum is $4$ when $p\equiv 2\pmod 4$ and $3$ in every other residue class. For every such $p$, show that the stated length is attained and that it is a lower bound for the lengths feasible on any eligible base.

## Source or original work

    Aceska, Lort, Ripperger and Wilcher, arXiv:2611.10196v1, §1.2, Question 1.10, p. 4. The restriction uses s = 5 and p ≥ 6 and the unshifted weighted sum of Definitions 1.4 and 1.5.

## Definitions and assumptions

    Let $n$ be the order of a finite oriented base graph $G$ with a specified difference distance magic labeling $g$ bijective onto $\{1,\ldots,n\}$. In such a labeling the incoming label sum minus the outgoing label sum is zero at every vertex. Edgeless and disconnected bases are allowed. Each ornament cycle is consistently directed around the cycle. The ornament labels $h$ are bijective onto $\{n+1,\ldots,n+pL\}$. Each cycle vertex has internal weight equal to the label of its predecessor minus the label of its successor. The magnitude $a$ of each nonzero internal weight must be a base label. At shift zero, weight $+a$ gives an arc from the cycle vertex to the base vertex labeled $a$, and weight $-a$ gives an arc in the reverse direction. Zero weight adds no arc. The join retains both graphs' internal arcs and both labelings. It must be oriented, the combined labeling must be difference distance magic, and exactly five distinct base vertices must be incident to the added arcs.
