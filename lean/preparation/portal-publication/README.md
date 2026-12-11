# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dorogovtsev and Krapivsky’s conjecture on the Laplacian characteristic polynomial of constrained deterministic trees

## Original statement

    Let $T_n$ be the generation-$n$ tree of the constrained deterministic simplicial complex model $\mathrm{DSC}(1)$ defined below. Let $L_n$ be its ordinary graph Laplacian, and use the characteristic polynomial convention $\Pi_n(\lambda)=\det(L_n-\lambda I_{2^n})$.
    
    Define polynomials $\pi_i,\theta_i,\sigma_i,\widetilde{\sigma}_i$ in $\mathbb{Z}[\lambda]$ by the following initial values and recurrences:
    $$\begin{aligned}
    \pi_1&=2-\lambda, & \pi_2&=\pi_1^2-2,\\
    \theta_3&=1-\lambda, & \pi_3&=\pi_2^2-2\theta_3^2,\\
    \theta_4&=\theta_3^2-\lambda, & \pi_4&=\pi_3^2-2\theta_3^2\theta_4^2,\\
    \sigma_4&=2, & \widetilde{\sigma}_4&=1.
    \end{aligned}$$
    For every integer $k\ge 5$, compute the auxiliary polynomials and then the factor in the given order:
    $$\begin{aligned}
    \sigma_k&=\sigma_{k-1}\widetilde{\sigma}_{k-1}-\lambda\prod_{i=5}^{k-2}\sigma_i\widetilde{\sigma}_i,\\
    \widetilde{\sigma}_k&=\widetilde{\sigma}_{k-1}^2-\lambda\prod_{i=5}^{k-2}\sigma_i\widetilde{\sigma}_i,\\
    \theta_k&=\theta_{k-1}^2-\lambda\prod_{i=5}^{k}\sigma_i\widetilde{\sigma}_i,\\
    \pi_k&=\pi_{k-1}^2-2\prod_{i=3}^{k}\theta_i^2.
    \end{aligned}$$
    Products over empty index intervals equal one. These rules determine all the indicated polynomial values uniquely.
    
    Prove that $\deg\pi_i=2^{i-1}$ for every integer $i\ge 1$ and that the characteristic polynomial has the following factorization in every finite generation $n\ge 0$:
    $$\boxed{\Pi_n(\lambda)=-\lambda\prod_{i=1}^{n}\pi_i(\lambda).}$$
    The original conjecture is the continuation of the pattern in this factorization and its recurrence to arbitrarily large generations. The authors report direct computations through generation nine in the paper.

## Source or original work

    S. N. Dorogovtsev and P. L. Krapivsky, Deterministic simplicial complexes, arXiv 2507.07402v1, July 10, 2025. Journal of Statistical Mechanics, 2025, 123404. Section Three, subsection D, equations one hundred twenty through one hundred twenty-two, page thirteen. The constrained growth rule is in Section Three, subsection A, pages eight and nine.

## Definitions and assumptions

    Start at generation zero with a single vertex and no edges. At each step retain all existing vertices and edges, and attach to every existing vertex exactly one distinct new leaf joined to it by a single edge, with no other new edges. This is the dimension-one constrained model.
    
    For an explicit labeling, take the vertex set $V_n=\{0,1,\ldots,2^n-1\}$. At the step from generation $t$ to generation $t+1$, add the edges $\{u,u+2^t\}$ for the integers $0\le u<2^t$, retaining the older edges. Thus $A_n$ is the adjacency matrix of the simple graph whose edges are the union of these edge sets for $0\le t<n$. Its diagonal degree matrix is $D_n$, with $(D_n)_{uu}=\sum_{v\in V_n}(A_n)_{uv}$, and $L_n=D_n-A_n$. Every matrix entry is an integer. The determinant is taken over the polynomial ring $\mathbb{Z}[\lambda]$.
