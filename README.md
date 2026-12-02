# Erdős Problem 78: Non-Constructive Exponential Lower Bound for Diagonal Ramsey Numbers

A Palomar-compliant Lean `v4.35.0` / Mathlib formalization of **Erdős's 1947 probabilistic lower bound** for diagonal Ramsey numbers $R(k) = R(K_k, K_k)$, supplying a complete proof of the pinned upstream statement `Erdos78.erdos_78.variants.nonconstructive` from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/78.lean`, commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`).

## Main Theorems

| Theorem | Statement | Status |
|---|---|---|
| `Erdos78.erdos_78.variants.nonconstructive` | `∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ)` | Proved (verbatim upstream signature at commit `9097e2f9`) |
| `Erdos78.erdos_78.variants.erdos_1947` | `∀ k ≥ 3, (Real.sqrt 2) ^ k < (SimpleGraph.diagonalRamsey k : ℝ)` | Proved (**local extension**, not in upstream `78.lean`) |

## Proof Outline

1. **Clique Characterization (`Erdos78.lean`, Section 1):** Characterizes `(completeGraph (Fin k)).IsContained C` in terms of a $k$-element `Finset (Fin n)` whose distinct pairs are adjacent in `C`.
2. **Finite Ramsey Existence (`Erdos78.lean`, Section 2):** Proves by induction on $k + l$ that there exists $N$ such that every simple graph on `Fin N` contains $K_k$ in `C` or $K_l$ in `Cᶜ`. This guarantees nonemptiness of the set in `sInf` defining `SimpleGraph.diagonalRamsey k`, and combined with monotonicity yields `n < diagonalRamsey k` whenever a counterexample graph on `Fin n` exists.
3. **Erdős (1947) Counting Bound (`Erdos78.lean`, Section 3):** Models simple graphs on `Fin n` as subsets of the $\binom{n}{2}$ upper-triangular pairs `{(u, v) | u < v}`. For each $k$-subset $S \subseteq \mathrm{Fin}\, n$, exactly $2^{\binom{n}{2} - \binom{k}{2}}$ graphs make $S$ a clique and $2^{\binom{n}{2} - \binom{k}{2}}$ make $S$ an independent set. Whenever $2 \binom{n}{k} < 2^{\binom{k}{2}}$, the union of bad graphs has strictly fewer than $2^{\binom{n}{2}}$ elements, yielding a graph with no homogeneous $k$-set.
4. **Arithmetic (`Erdos78.lean`, Section 4):** Shows $2 \binom{n}{k} < 2^{\binom{k}{2}}$ for $n = 3$ when $k = 3$ and for $n = \lfloor (\sqrt{2})^k \rfloor$ when $k \ge 4$ (using $2^{k+2} < (k!)^2$), concluding $(\sqrt{2})^k < R(k)$ for all $k \ge 3$ and hence `erdos_78.variants.nonconstructive` with $C = \sqrt{2} > 1$.

## Verification

```bash
lake exe cache get
lake --wfail build Erdos78 Solution
lake build Challenge
```

- **Toolchain:** `leanprover/lean4:v4.35.0`
- **Build:** `0` errors, `0` warnings for `Erdos78` and `Solution` (`Challenge.lean` contains only the deliberate Palomar `sorry` placeholders)
- **Completeness:** `0` `sorry` in `Erdos78` and `Solution`, `0` `admit`, `0` `native_decide`
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only

## Repository Layout

- `Challenge.lean` — Palomar challenge module (verbatim upstream definitions and `nonconstructive` signature at commit `9097e2f9`, plus local extension `erdos_1947`)
- `Erdos78/Defs.lean` — Shared definitions (`SimpleGraph.graphRamsey`, `classicalRamsey`, `diagonalRamsey`)
- `Erdos78.lean` — Complete proof
- `Solution.lean` — Palomar solution module exporting the proved theorems
- `comparator.json` — Palomar comparator configuration
- `formalization.yaml` — Formalization metadata (`v0.4`)

## License

The definitions `SimpleGraph.graphRamsey`, `SimpleGraph.classicalRamsey`, `SimpleGraph.diagonalRamsey`, and the statement `Erdos78.erdos_78.variants.nonconstructive` are reproduced from `google-deepmind/formal-conjectures` under the Apache-2.0 License. All other material in this repository is licensed under the MIT License; see `LICENSE`.
