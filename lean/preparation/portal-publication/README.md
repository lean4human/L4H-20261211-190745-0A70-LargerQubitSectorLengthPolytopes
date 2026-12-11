# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are pure-state sector-length ranges polytopes for larger qubit systems?

## Original statement

    For a unit vector $\psi\in(\mathbb C^2)^{\otimes N}$, put $\rho_\psi=\lvert\psi\rangle\langle\psi\rvert$. For $m=1,\ldots,N$, define its sector length by
    $$
    S_m(\psi)=\sum_{\substack{\mu\in\{0,1,2,3\}^{N}\\\operatorname{wt}(\mu)=m}}
    \bigl(\operatorname{Tr}(\rho_\psi\sigma_\mu)\bigr)^2,\qquad
    \sigma_\mu=\bigotimes_{i=1}^{N}\sigma_{\mu_i}.
    $$
    Here $\sigma_0=I$ and $\sigma_1,\sigma_2,\sigma_3$ are the Pauli matrices $X,Y,Z$, respectively. The weight $\operatorname{wt}(\mu)$ is the number of nonzero entries of $\mu$.
    
    Let $\mathcal S_N\subseteq\mathbb R^N$ be the set of all vectors $(S_1(\psi),\ldots,S_N(\psi))$ as $\psi$ ranges over all unit vectors in $(\mathbb C^2)^{\otimes N}$. For every integer $N\ge 6$, is there a finite set $V_N\subseteq\mathbb R^N$ such that $\mathcal S_N=\operatorname{conv}(V_N)$?

## Source or original work

    Eduardo Serrano-Ensástiga, Olivier Giraud and John Martin, Multiqubit monogamy relations beyond shadow inequalities, page fourteen, first paragraph of Section Seven.

## Definitions and assumptions

    States are normalized and pure. Sector lengths are computed on the full system. The finite set of generators may depend on the number of qubits.
