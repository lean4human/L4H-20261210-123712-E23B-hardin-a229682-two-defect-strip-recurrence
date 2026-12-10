# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s A229682 recurrence for two-defect three-colour strips

## Original statement

    For each positive integer $n$, let $a(n)$ count the $n\times 5$ arrays with entries in $\{0,1,2\}$ in which exactly two diagonal or antidiagonal bonds are monochromatic. Read the cells left to right, row by row from top to bottom, and require the list of colours at their first occurrences to be an initial segment of $0,1,2$.
    
    OEIS entry A229682 records the following recurrence empirically. Does it hold for every integer $n\ge 14$?
    
    $$
    \begin{aligned}
    a(n)={}&45a(n-1)-675a(n-2)+2565a(n-3)+25272a(n-4)\\
    &-211410a(n-5)+3805380a(n-7)-8188128a(n-8)\\
    &-14959080a(n-9)+70858800a(n-10)-85030560a(n-11)\\
    &+34012224a(n-12).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, entry A229682 (entry dated 27 September 2013), sequence name, OFFSET, and FORMULA, first entry.

## Definitions and assumptions

    Use zero-based row and column indices. For $0\le i<n-1$ and $0\le j<4$, the bonds are $\{(i,j),(i+1,j+1)\}$ and $\{(i,j+1),(i+1,j)\}$. Count each bond once. Only these bonds contribute. Every occurrence of a colour must be preceded by an occurrence of each smaller colour in the row-major order. The recurrence is an equality over the integers.
