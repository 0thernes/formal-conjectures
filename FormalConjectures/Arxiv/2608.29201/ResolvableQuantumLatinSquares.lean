/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Maximal-Cardinality $t$-Resolvable Quantum Latin Squares

Formalization of open existence questions for maximal-cardinality $t$-resolvable quantum Latin
squares ($t$-$\mathrm{RQLS}(v)$) of order $v$.

A **quantum Latin square** of order $v$ is a $v \times v$ array of unit state vectors
$|\psi_{i,j}\rangle \in \mathbb{C}^v$ such that every row and every column forms an orthonormal
basis of $\mathbb{C}^v$. A **transversal resolution** partitions the $v^2$ cells into $v$
disjoint transversals (cells hitting every row and every column once), each forming an orthonormal
basis of $\mathbb{C}^v$. A quantum Latin square is **$t$-resolvable** ($t$-$\mathrm{RQLS}(v)$)
if it admits $t$ mutually orthogonal transversal resolutions. Its **cardinality** is the number of
distinct projective rays among $\{|\psi_{i,j}\rangle\}$, bounded above by $v^2$; it has
**maximal cardinality** ($c = v^2$) when no two distinct cells are collinear, i.e.,
$|\langle \psi_{i,j}, \psi_{i',j'} \rangle| < 1$ for all $(i,j) \neq (i',j')$.

*References:*
- S. Zhang and H. Cao, *Resolvable quantum Latin squares*,
  [arXiv:2608.29201](https://arxiv.org/abs/2608.29201) (2026), Section 5.
- B. Musto and J. Vicary, *Quantum Latin squares and unitary error bases*,
  Quantum Inf. Comput. 16(15–16), 1318–1332 (2016),
  [arXiv:1504.02715](https://arxiv.org/abs/1504.02715).
- A. S. Donahue, *Discrete Symplectic Phase-Space Rigidity*,
  [Zenodo 10.5281/zenodo.24618587](https://doi.org/10.5281/zenodo.24618587) (2026).
-/

@[expose] public section

namespace Arxiv.«2608.29201»

/-- A state vector in the $v$-dimensional complex Hilbert space $\mathbb{C}^v$. -/
abbrev StateVec (v : ℕ) := EuclideanSpace ℂ (Fin v)

/-- A $v \times v$ array of unit vectors in $\mathbb{C}^v$ is a **quantum Latin square**
(`IsQLS`) if every row and every column is an orthonormal basis of $\mathbb{C}^v$. -/
def IsQLS {v : ℕ} (ψ : Fin v → Fin v → StateVec v) : Prop :=
  (∀ i j, ‖ψ i j‖ = 1) ∧
  (∀ i j j', j ≠ j' → inner ℂ (ψ i j) (ψ i j') = 0) ∧
  (∀ i i' j, i ≠ i' → inner ℂ (ψ i j) (ψ i' j) = 0)

/-- A family of $t$ maps `res : Fin t → Fin v → Fin v → Fin v` forms $t$ mutually orthogonal
transversal resolutions of a quantum Latin square `ψ`: each `res r` is a Latin square, distinct
resolutions `res r` and `res s` are mutually orthogonal, and each transversal `res r i j = k`
forms an orthonormal basis of $\mathbb{C}^v$. -/
def IsTransversalResolutions {v t : ℕ} (ψ : Fin v → Fin v → StateVec v)
    (res : Fin t → Fin v → Fin v → Fin v) : Prop :=
  (∀ r i j j', res r i j = res r i j' → j = j') ∧
  (∀ r i i' j, res r i j = res r i' j → i = i') ∧
  (∀ r s i j i' j', r ≠ s → res r i j = res r i' j' → res s i j = res s i' j' →
    i = i' ∧ j = j') ∧
  (∀ r i j i' j', (i ≠ i' ∨ j ≠ j') → res r i j = res r i' j' →
    inner ℂ (ψ i j) (ψ i' j') = 0)

/-- A quantum Latin square has **maximal ray cardinality** ($c = v^2$) if no two distinct cells
represent the same projective ray, i.e., every off-diagonal pair has overlap magnitude strictly
less than $1$. -/
def IsMaximalCardinality {v : ℕ} (ψ : Fin v → Fin v → StateVec v) : Prop :=
  ∀ i j i' j', (i ≠ i' ∨ j ≠ j') → ‖inner ℂ (ψ i j) (ψ i' j')‖ < 1

/-- There exists a maximal-cardinality $t$-resolvable quantum Latin square of order $v$
($t$-$\mathrm{RQLS}(v)$ with $c = v^2$ distinct rays). -/
def ExistsMaximalRQLS (v t : ℕ) : Prop :=
  ∃ (ψ : Fin v → Fin v → StateVec v) (res : Fin t → Fin v → Fin v → Fin v),
    IsQLS ψ ∧ IsTransversalResolutions ψ res ∧ IsMaximalCardinality ψ

/-- Every classical Latin square embedded in the computational basis of $\mathbb{C}^v$ fails
maximal ray cardinality for $v \ge 2$, because the $v^2$ entries span only $v$ distinct rays. -/
@[category test, AMS 5 15 81]
theorem classical_qls_not_maximal {v : ℕ} (hv : 2 ≤ v) (L : Fin v → Fin v → Fin v)
    (hcol : ∀ i i' j, L i j = L i' j → i = i') :
    ¬ IsMaximalCardinality (fun i j => EuclideanSpace.single (L i j) (1 : ℂ)) := by
  intro hmax
  let i0 : Fin v := ⟨0, by omega⟩
  let j0 : Fin v := ⟨0, by omega⟩
  let j1 : Fin v := ⟨1, by omega⟩
  have hjne : j0 ≠ j1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hsurj : Function.Surjective (fun i => L i j1) :=
    Finite.injective_iff_surjective.mp (fun i i' h => hcol i i' j1 h)
  rcases hsurj (L i0 j0) with ⟨i1, hi1⟩
  have hlt := hmax i0 j0 i1 j1 (Or.inr hjne)
  dsimp only at hi1 hlt
  rw [hi1] at hlt
  simp at hlt

/-- Every order $v \ge 1$ vacuously admits a $0$-resolvable maximal-cardinality QLS when $v = 1$. -/
@[category test, AMS 5 15 81]
theorem existsMaximalRQLS_one_zero : ExistsMaximalRQLS 1 0 := by
  refine ⟨fun _ _ => EuclideanSpace.single 0 (1 : ℂ), fun r => Fin.elim0 r, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => by simp, ?_, ?_⟩
    · intro _ j j' hne; exact absurd (Subsingleton.elim j j') hne
    · intro i i' _ hne; exact absurd (Subsingleton.elim i i') hne
  · exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  · intro i j i' j' hne
    rcases hne with hi | hj
    · exact absurd (Subsingleton.elim i i') hi
    · exact absurd (Subsingleton.elim j j') hj

/--
**Open Question (Zhang–Cao `arXiv:2608.29201` §5, smallest sporadic order $v = 10$):**
Does there exist a maximal-cardinality $1$-resolvable quantum Latin square of order $10$
($1$-$\mathrm{RQLS}(10)$ with $c = 100$ distinct projective rays)?

Order $v = 10$ is the smallest of the $17$ sporadic orders left open by Zhang and Cao.
-/
@[category research open, question, AMS 5 15 81]
theorem existsMaximalRQLS_10_1 : ExistsMaximalRQLS 10 1 := by
  sorry

/--
**Open Question (Zhang–Cao `arXiv:2608.29201` §5):**
Does there exist a maximal-cardinality $1$-resolvable quantum Latin square of order $v$ for every
integer $v \ge 7$?
-/
@[category research open, question, AMS 5 15 81]
theorem existsMaximalRQLS_one_all_ge_seven :
    ∀ v : ℕ, 7 ≤ v → ExistsMaximalRQLS v 1 := by
  sorry

/--
**Open Question (Asymptotic existence for arbitrary resolution multiplicity $t$):**
For every $t \ge 1$, does there exist a threshold $V_0$ such that a maximal-cardinality
$t$-resolvable quantum Latin square of order $v$ exists for all integers $v \ge V_0$?
-/
@[category research open, question, AMS 5 15 81]
theorem existsMaximalRQLS_eventually (t : ℕ) (ht : 1 ≤ t) :
    ∃ V₀ : ℕ, ∀ v : ℕ, V₀ ≤ v → ExistsMaximalRQLS v t := by
  sorry

end Arxiv.«2608.29201»
