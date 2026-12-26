# Open Quantum Problem 18 (Two-Qubit Bi-Negativity) in Lean 4

Formalization in Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of **Open Quantum Problem 18** (`OpenQuantumProblem18.qubit_binegativity`), proved by Satoshi Ishizaka (2004), matching the statement in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/18.lean).

## Theorem

```lean
theorem OpenQuantumProblem18.qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef
```

## Proof Overview

Following Ishizaka (2004), we prove that for every two-qubit density matrix $\sigma$, $\lvert \sigma^{T_2} \rvert^{T_2} \ge 0$:

1. **At most one negative eigenvalue**: Any two-dimensional subspace of $\mathbb{C}^2 \otimes \mathbb{C}^2$ contains a nonzero product vector $u \otimes v$, on which $\langle u \otimes v \mid \sigma^{T_2} \mid u \otimes v \rangle = \langle u \otimes \bar{v} \mid \sigma \mid u \otimes \bar{v} \rangle \ge 0$. Hence $\sigma^{T_2}$ has at most one negative eigenvalue. If all eigenvalues are nonnegative, $\lvert \sigma^{T_2} \rvert^{T_2} = \sigma \ge 0$.
2. **Rank-3 perturbation**: When $\sigma^{T_2} = P - \mu \lvert \psi \rangle \langle \psi \rvert$ has a single negative eigenvalue $-\mu < 0$ (with entangled eigenvector $\psi$ and $P \ge 0$ supported on $\psi^\perp$), we perturb $P_\varepsilon = P + \varepsilon (I - \lvert \psi \rangle \langle \psi \rvert)$ for $\varepsilon > 0$. Since $I - (\lvert \psi \rangle \langle \psi \rvert)^{T_2} \ge 0$ for every unit vector $\psi$, $\sigma_\varepsilon := P_\varepsilon^{T_2} - \mu (\lvert \psi \rangle \langle \psi \rvert)^{T_2} \ge 0$, while $\ker(P_\varepsilon) = \mathbb{C}\psi$ is one-dimensional.
3. **$\mathrm{SL}(2, \mathbb{C}) \times \mathrm{SL}(2, \mathbb{C})$ Bell-diagonal normal form**: Minimizing $\operatorname{Tr}((A \otimes B) P_\varepsilon (A \otimes B)^\dagger)$ over $A, B \in \mathrm{SL}(2, \mathbb{C})$ forces the local Pauli expectation values to vanish. An $\mathrm{SO}(3)$ singular value decomposition lifted to $\mathrm{SU}(2) \times \mathrm{SU}(2)$ and Bell-basis permutations bring $P_\varepsilon$ into ordered Bell-diagonal normal form $N \sum_{i=0}^2 p_i (A \otimes B) \lvert \Phi_i \rangle \langle \Phi_i \rvert (A \otimes B)^\dagger$ ($p_0 \ge p_1 \ge p_2 > 0$, $\sum p_i = 1$) with $\lvert \psi \rangle \langle \psi \rvert \propto (\tilde{A} \otimes \tilde{B}) \lvert \Phi_3 \rangle \langle \Phi_3 \rvert (\tilde{A} \otimes \tilde{B})^\dagger$, where $\tilde{M} = (M^{-1})^\dagger$.
4. **Positivity in normal form and limit $\varepsilon \to 0^+$**: Applying $\sigma_\varepsilon \ge 0$ to $(\tilde{A} \otimes \tilde{B}^*)\lvert \Phi_3 \rangle$ bounds $\mu$ in terms of $N(p_0 + p_1 - p_2)$ and $\operatorname{Tr}(C C^\dagger) \ge 2$ (for $C = \tilde{A}^\dagger \tilde{A} \otimes \tilde{B}^\dagger \tilde{B}$ with $\det = 1$), and $(H \otimes K) + \mathrm{SWAP} \ge 0$ for positive-definite $2 \times 2$ determinant-one matrices $H, K$ yields $P_\varepsilon^{T_2} + \mu (\lvert \psi \rangle \langle \psi \rvert)^{T_2} \ge 0$. Letting $\varepsilon \to 0^+$ pointwise on quadratic forms gives $\lvert \sigma^{T_2} \rvert^{T_2} \ge 0$.

## References

- Satoshi Ishizaka, *Binegativity and geometry of entangled states in two qubits*, Phys. Rev. A **69**, 020301(R) (2004), [arXiv:quant-ph/0308056](https://arxiv.org/abs/quant-ph/0308056).
- Koenraad Audenaert, Bart De Moor, Karl Gerd H. Vollbrecht, and Reinhard F. Werner, *Asymptotic relative entropy of entanglement for orthogonally invariant states*, Phys. Rev. A **66**, 032310 (2002), [arXiv:quant-ph/0204143](https://arxiv.org/abs/quant-ph/0204143).
- Open Quantum Problems #18: [Qubit bi-negativity](https://oqp.iqoqi.oeaw.ac.at/qubit-bi-negativity).
- `google-deepmind/formal-conjectures`, `FormalConjectures/OpenQuantumProblems/18.lean`.

## Verification

```bash
lake build
```

- `Solution.lean`: 0 errors, 0 warnings, 0 `sorry`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `pp.all` signature and shared-definition comparison between `Challenge` and `Solution`: 0 diff.

## Contributions

洪浩淼 (Hong Haomiao)

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
