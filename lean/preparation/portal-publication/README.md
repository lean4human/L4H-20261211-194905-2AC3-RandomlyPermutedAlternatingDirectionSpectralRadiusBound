# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The spectral-radius bound for randomly permuted ADMM on linear systems

## Original statement

    Let $M$ be the expected one-round primal–dual update matrix defined below. The conjecture asserts that every admissible block matrix $A$ satisfies
    $$
    \rho(M)\le 1-\frac{1}{2}\lambda_{\min}(A^\top A).
    $$
    Here $\rho(M)$ is the maximum modulus of the complex eigenvalues of $M$, and $\lambda_{\min}(A^\top A)$ is the smallest eigenvalue of the real symmetric Gram matrix.

## Source or original work

    Ruoyu Sun, Zhi-Quan Luo, and Yinyu Ye. On the Efficiency of Random Permutation for ADMM and Coordinate Descent. Mathematics of Operations Research, 2020. Section Four, subsection Five, final remark on PDF page twenty-six of the third arXiv version.

## Definitions and assumptions

    Let $n$ be any positive integer, let $d_1,\ldots,d_n$ be positive integers, and put $N=\sum_{i=1}^n d_i$. Let $A_i\in\mathbb R^{N\times d_i}$ and assume that $A=[A_1,\ldots,A_n]$ is invertible and $A_i^\top A_i=I_{d_i}$ for every $i$. Use the randomly permuted alternating direction method of multipliers for $Ax=b$, with penalty parameter $1$ as in the paper. The right-hand side $b\in\mathbb R^N$ is arbitrary. The linear update matrix is independent of $b$.
    
    For each permutation $\sigma$ of the $n$ blocks, define the blocks of $L_\sigma$ by
    $$
    L_\sigma[i,j]=
    \begin{cases}
    A_i^\top A_j & \text{if }\sigma^{-1}(j)\le \sigma^{-1}(i),\\
    0 & \text{otherwise}.
    \end{cases}
    $$
    The expected update matrix uses the uniform distribution on the permutation group $S_n$ and has the form
    $$
    M=\frac{1}{n!}\sum_{\sigma\in S_n}
    \begin{pmatrix} L_\sigma & 0\\ A & I_N\end{pmatrix}^{-1}
    \begin{pmatrix} L_\sigma-A^\top A & A^\top\\ 0 & I_N\end{pmatrix}.
    $$
    The inverse exists for each permutation because, in permutation order, $L_\sigma$ is block triangular with identity diagonal blocks.
