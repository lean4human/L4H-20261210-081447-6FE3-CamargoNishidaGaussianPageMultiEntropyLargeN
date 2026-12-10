# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Camargo–Nishida Page and multi-entropy asymptotics for fully symmetric Gaussian states

## Original statement

    Let $G(a;N_A,N_B,N_C)$ be the order-three genuine Rényi multi-entropy $\mathrm{GM}^{(3)}_3(A:B:C)$ of the fully symmetric pure bosonic Gaussian state with subsystem mode counts $N_A,N_B,N_C$. Use the normalized replica integrals and the subtraction of half the sum of the three bipartite Rényi entropies as in Eqs. (2.1) and (2.10). The symmetric precision matrix has diagonal $a$ and off-diagonal entry $e^-$ from Eq. (3.1). The local purity is $1/a$.
    
    Camargo and Nishida ask for analytic large-$N$ formulas at Page time and multi-entropy time. With equal outgoing subsystem sizes, the Page configuration is $(2k,k,k)$ with $N=4k$, and the multi-entropy configuration is $(k,k,k)$ with $N=3k$. Establish the following formulas with explicit leading and constant terms and an error of order $1/N$.
    
    For each fixed real $a>1$, put $d=a^2-1$. Show there exists a real $K>0$ such that every positive integer $k$ satisfies both bounds.
    
    $$
    \left|G(a;2k,k,k)+\frac{1}{12}\log(4kd)-\frac{1}{12}\log\!\left(\frac{400}{27}\right)\right|
    \le \frac{K}{4k},
    $$
    
    $$
    \left|G(a;k,k,k)+\frac{1}{12}\log(3kd)-\frac{1}{12}\log\!\left(\frac{27}{2}\right)\right|
    \le \frac{K}{3k}.
    $$

## Source or original work

    Hugo A. Camargo and Mitsuhiro Nishida, Genuine Multi-Entropy of Fully Symmetric Gaussian States, arXiv:2609.30754v2 (12 October 2026), DOI 10.48550/arXiv.2609.30754. §6, printed p. 18 (PDF p. 19), after Eqs. (6.2) and (6.3), in the paragraph beginning “These results can be seen as representing the ‘early-time’ behavior”. The request begins “It would be very interesting to obtain similar analytic formulas”. §2.1, printed p. 4, Eqs. (2.1)–(2.10), defines the normalized replica entropy, the permutations and the genuine subtraction. §2.3, printed pp. 6–7, Eqs. (2.21)–(2.28), gives the Gaussian density kernel and the continuous contraction. §3.1, printed pp. 7–8, Eqs. (3.1) and (3.3), fixes the fully symmetric matrix and the local purity. §5, printed p. 14 (PDF p. 15), Eqs. (5.2) and (5.3) with the equal-outgoing-subsystem convention in Eq. (5.1). Fig. 3, printed p. 15, marks the two configurations.

## Definitions and assumptions

    The replica order is $n=3$ and all three subsystems have positive integer mode counts. The squeezing parameter $a>1$ is fixed as $N$ grows. The same $K$ may depend on $a$ and bounds both sequences for all $k\ge 1$. The logarithm is natural.
