# Unitary perfect numbers with $v_2(n) \le 6$ (Erdős #1052, a variant) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof that
the unitary perfect numbers $n$ with $v_2(n) \le 6$ are exactly $6, 60, 90$ and
$87360 = 2^6 \cdot 3 \cdot 5 \cdot 7 \cdot 13$. A divisor $d$ of $n$ is unitary if
$\gcd(d, n/d) = 1$, and $n > 0$ is unitary perfect if it is the sum of its unitary divisors other
than $n$ itself; $v_2(n)$ is the exponent of 2 in $n$.

The theorem is Subbarao and Warren's (1966). Its case $v_2(n) \le 2$ (answer $6, 60, 90$) is
formal-conjectures' `erdos_1052.variants.subbarao_warren` and has a Lean proof by Dmitrii Schultsev
([PALOMAR-2026-12-04-000058](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000058&version=1)).
This entry raises the cutoff to 6, the smallest that reaches 87360. As far as we know, this is the first Lean proof for cutoff 6
(search of 2026-12-17). [Erdős problem #1052](https://www.erdosproblems.com/1052) itself, whether
there are only finitely many unitary perfect numbers, remains open, and this entry does not
address it.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

`Challenge.lean` imports Mathlib only:

```lean
namespace Erdos1052

def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

end Erdos1052

open Erdos1052

theorem Erdos1052UnitaryPerfect.erdos_1052_v2_le_six :
    ∀ n : ℕ, (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 6) ↔ n ∈ ({6, 60, 90, 87360} : Set ℕ)
```

- `Erdos1052.properUnitaryDivisors` and `Erdos1052.IsUnitaryPerfect` are formal-conjectures'
  definitions (google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/1052.lean`
  at commit `54914c8e4fcb429392af49d784274db329ae9feb`, the same text on `main`), copied
  verbatim. They are not in Mathlib. They have no proof fields, so the copies in
  `Challenge.lean` and in `Erdos1052UnitaryPerfect/Statement.lean` elaborate to the same terms.
- The theorem has the shape of formal-conjectures' `erdos_1052.variants.subbarao_warren`, added
  by commit
  [`c2c28eb`](https://github.com/google-deepmind/formal-conjectures/commit/c2c28eba3793231fe74fcd6c23f34ac262fe99eb)
  (#9247, 2026-12-10):

  ```lean
  theorem erdos_1052.variants.subbarao_warren (n : ℕ) :
      (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 2) ↔ n ∈ ({6, 60, 90} : Set ℕ)
  ```

  with the cutoff raised to 6 and 87360 added to the answer. This statement is not in
  formal-conjectures.
- `n.factorization 2` is Mathlib's exponent of 2 in `n`, and is `0` for odd `n` and for
  `n = 0`. `n = 0` is not unitary perfect (`0 < n` is part of the definition), so the
  equivalence holds there. Odd `n` are included, so the statement contains "there is no odd
  unitary perfect number".

## Layout

- `Challenge.lean`: the two definitions and the statement above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos1052UnitaryPerfect.proof`.
- `Erdos1052UnitaryPerfect/Statement.lean`: the two definitions, formal-conjectures' lemmas
  `isUnitaryPerfect_6`, `_60`, `_90` and `_87360` from the same file (verbatim, without their
  `@[category test, AMS 11]` attributes, which need formal-conjectures' tooling), and
  `Erdos1052UnitaryPerfect.statement`.
- `Erdos1052UnitaryPerfect/SigmaStar.lean`: the product formula (130 lines).
- `Erdos1052UnitaryPerfect/Checker.lean`: the certificate checker and its soundness (455 lines).
- `Erdos1052UnitaryPerfect/Proof.lean`: the seven certificates and the theorem (79 lines).
- `scripts/erdos1052_search.py`: the certificate search.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

**Product formula** (`SigmaStar.lean`): the unitary divisors of $n = \prod p^{e_p}$ are the
products of its prime power components over subsets, so $n$ is unitary perfect if and only if
$\prod_{p \mid n} (p^{e_p} + 1) = 2n$.

**Certificate checker** (`Checker.lean`): a search state records primes with a fixed exponent,
primes with a lower bound on the exponent, and primes not dividing $`n`$. A certificate is a binary
tree of case splits on the next fact about a prime, whose leaves are closed by one of four
arguments read off from the product formula: the fixed components already give
$`\sigma^*(n)/n > 2`$; they give exactly 2, so $`n`$ is their product; a prime power divides the
known part of the left side but not $`2n`$; or all remaining primes are at least $`B`$, there are at
most $`k`$ of them by counting factors of 2, and even then $`\sigma^*(n)/n < 2`$. `check_sound`
proves that an accepted certificate forces $`n \in \lbrace 6, 60, 90, 87360\rbrace`$.

**Certificates** (`Proof.lean`): one for each $v_2(n) = 0, \dots, 6$, with 1, 13, 9, 7, 21, 23
and 51 nodes, each accepted by `decide +kernel`. They were produced by
`python3 scripts/erdos1052_search.py --lean`, whose output is identical to `cert0` to `cert6`;
the script is not trusted, since Lean checks the certificates. The converse direction uses the
four lemmas copied from formal-conjectures.

This repository is a port of
[erdos1052-unitary-perfect-v2-lean](https://github.com/tunaovul/erdos1052-unitary-perfect-v2-lean)
(Lean v4.33.1, depending on formal-conjectures) to Lean v4.35.0, Mathlib `v4.35.0` and the
module system. The changes are:

- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`.
- `import FormalConjectures.ErdosProblems.«1052»` is replaced by an import of
  `Erdos1052UnitaryPerfect/Statement.lean`, which imports Mathlib and contains the copies
  described above.
- Three lemma names in `Checker.lean` follow a Mathlib rename: `Finset.prod_le_prod` (twice)
  becomes `Finset.prod_le_prod₀` and `Finset.prod_lt_prod_of_nonempty` becomes
  `Finset.prod_lt_prod_of_nonempty₀`, with the same arguments.

The text of the proof is otherwise unchanged.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and the theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and AI use

The Lean proof, including the checker and the search script, was written by Claude (Anthropic)
from the statement alone; the human maintainer chose the target and approved the statement
before any proving. No new mathematics is claimed. See `formalization.yaml` for details.

## References

- M. V. Subbarao and L. J. Warren, *Unitary perfect numbers*, Canad. Math. Bull. 9 (1966),
  147–153. The source of the theorem. We read it through the next two papers, which state it in full.
- M. V. Subbarao, *Are there an infinity of unitary perfect numbers?*, Amer. Math. Monthly 77
  (1970), 389–390 ([PDF](https://www.math.ualberta.ca/~subbarao/documents/1970Infinity.pdf)), Theorem A.
- M. V. Subbarao, T. J. Cook, R. S. Newberry and J. M. Weber, *On unitary perfect numbers*,
  Delta 3 (1972), no. 1, 22–26 ([PDF](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf)), Theorem 1. Its Theorem 2
  excludes $v_2(n) = 8, 9, 10$.
- T. Maciejewski, preprint on unitary perfect numbers, Zenodo,
  [10.5281/zenodo.24543262](https://doi.org/10.5281/zenodo.24543262) (2026), not peer
  reviewed: an exhaustive search built on the same balance equation.
- [Erdős problem #1052](https://www.erdosproblems.com/1052)

## Licence

Apache-2.0 (`LICENSE`). The definitions and the lemmas `isUnitaryPerfect_*` are copied from
google-deepmind/formal-conjectures (Apache-2.0, copyright The Formal Conjectures Authors).
