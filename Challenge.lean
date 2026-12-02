/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Drew Garman / BeaconLight Research.

The definitions `SimpleGraph.graphRamsey`, `SimpleGraph.classicalRamsey`,
`SimpleGraph.diagonalRamsey`, and the statement `Erdos78.erdos_78.variants.nonconstructive`
are reproduced from `google-deepmind/formal-conjectures` (Apache-2.0). All other material
in this repository is licensed under the MIT License; see LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Erdős Problem 78: Non-Constructive Exponential Lower Bound for Diagonal Ramsey Numbers

This file states:
1. `Erdos78.erdos_78.variants.nonconstructive`: verbatim from
   `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/78.lean`, commit
   `9097e2f90e66d2f6244209cb1c07f7120d17ec53`): there exists a constant $C > 1$ such that
   $C^k < R(k)$ for all sufficiently large $k \in \mathbb{N}$.
2. `Erdos78.erdos_78.variants.erdos_1947`: Erdős's explicit 1947 lower bound
   $(\sqrt{2})^k < R(k)$ for every $k \ge 3$.

*References:*
- P. Erdős, *Some remarks on the theory of graphs*, Bull. Amer. Math. Soc. **53** (1947),
  292–294.
- Erdős Problems, Problem 78, https://www.erdosproblems.com/78.
-/

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

/-- The diagonal classical Ramsey number `R(k) = R(K_k, K_k)`. -/
noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  classicalRamsey k k

end SimpleGraph

open Filter

namespace Erdos78

/--
Erdős [Er47] gave a simple probabilistic, non-constructive proof that $R(k) > C^k$ for some
constant $C > 1$. In fact $R(k) > 2^{k/2}$ for all $k \geq 3$.
-/
theorem erdos_78.variants.nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  sorry

/--
Explicit form of Erdős's 1947 probabilistic lower bound: $(\sqrt{2})^k < R(k)$ for all $k \ge 3$.
-/
theorem erdos_78.variants.erdos_1947 (k : ℕ) (hk : 3 ≤ k) :
    (Real.sqrt 2) ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  sorry

end Erdos78
