# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Quantum data-processing inequality for the cumulant-based quantum relative Rényi functional above order one

## Original statement

    For order $\alpha>1$, Meunson and Deesuwan define the cumulant-based quantum relative Rényi functional by
    
    $$
    S_\alpha^Q(\rho\Vert\sigma)=\frac{1}{\alpha-1}
      \ln\operatorname{Tr}\!\left[\rho\,\exp\!\big((\alpha-1)(\ln\rho-\ln\sigma)\big)\right].
    $$
    
    Does there exist a real order $\alpha>1$ at which, in every finite dimension and for every admissible pair of density operators and every completely positive trace-preserving map $\mathcal N$, the following inequality holds?
    
    $$
    S_\alpha^Q(\mathcal N(\rho)\Vert\mathcal N(\sigma))
      \le S_\alpha^Q(\rho\Vert\sigma).
    $$

## Source or original work

    Atirat Meunson and Tanapat Deesuwan, Cumulant-based quantum relative Rényi functional, arXiv:2606.31205v1 (2026), DOI 10.48550/arXiv.2606.31205. Abstract (PDF p. 1) and §I (p. 2), the question for arbitrary CPTP maps. §III, Eq. (28), and §IV, Definition 3, Eq. (29) (p. 5), give the inequality and the functional. §VIII.C and §IX (p. 21) report the prior numerical evidence and restate the open question.

## Definitions and assumptions

    Work on a finite-dimensional complex Hilbert space $H$. The operators $\rho,\sigma$ are positive semidefinite and have trace one, with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$. The map $\mathcal N\colon B(H)\to B(H)$ is complex-linear, completely positive and trace-preserving. The output pair satisfies the same support inclusion, as follows from positivity in finite dimension. For a singular first state, take the logarithm difference on its support by compressing the spectral logarithms to that support, and take the exponential there. This applies to each pair separately. The functional has value $+\infty$ outside the support domain in Definition 3.
