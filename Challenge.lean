/-
`Erdos1052.properUnitaryDivisors` and `Erdos1052.IsUnitaryPerfect` below are copied verbatim
from google-deepmind/formal-conjectures, commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjectures/ErdosProblems/1052.lean` (the same text on `main` at
b82068059201485513dab40429d151705e3ba299) (Copyright 2025 The Formal Conjectures Authors,
Apache License 2.0).
-/
module

public import Mathlib

/-!
# Unitary perfect numbers with `v₂(n) ≤ 6` (Erdős Problem #1052, a variant): statement

A divisor `d` of `n` is unitary if `gcd(d, n / d) = 1`, and `n > 0` is unitary perfect if it is
the sum of its unitary divisors other than `n` itself. Erdős Problem #1052 asks whether there are
only finitely many unitary perfect numbers. Five are known: `6, 60, 90, 87360` and one number
with 24 digits. Subbarao and Warren (1966) showed that `6, 60, 90` are the only ones with
`v₂(n) ≤ 2`. This entry proves the same for `v₂(n) ≤ 6`, where `87360 = 2⁶·3·5·7·13` joins:

* `Erdos1052UnitaryPerfect.erdos_1052_v2_le_six`: for every `n`, `n` is unitary perfect with
  `v₂(n) ≤ 6` if and only if `n ∈ {6, 60, 90, 87360}`.

## Conventions

* `Erdos1052.properUnitaryDivisors` and `Erdos1052.IsUnitaryPerfect` are formal-conjectures'
  definitions, copied verbatim. They are not in Mathlib. Comparator checks that they are the same
  terms as the copies used by the proof.
* `n.factorization 2` is the exponent of 2 in `n` (Mathlib's `Nat.factorization`), and is `0` for
  odd `n` and for `n = 0`.
* The statement has the shape of formal-conjectures' `erdos_1052.variants.subbarao_warren`
  (cutoff `v₂ ≤ 2`, answer `{6, 60, 90}`) with the cutoff raised to 6. It is not itself in
  formal-conjectures.
* `n = 0` is not unitary perfect (`0 < n` is part of the definition), so the equivalence holds
  there. Odd `n` have `v₂ = 0 ≤ 6`, so the statement includes "there is no odd unitary perfect
  number".
* Written with `∀` exactly as here, the type is the body of the proposition
  `Erdos1052UnitaryPerfect.statement` in `Erdos1052UnitaryPerfect/Statement.lean`, which the
  proof development proves.
-/

@[expose] public section

namespace Erdos1052

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

end Erdos1052

namespace Erdos1052UnitaryPerfect

open _root_.Erdos1052

/-- **Unitary perfect numbers with `v₂(n) ≤ 6`.** The unitary perfect numbers with at most six
factors of 2 are exactly `6, 60, 90, 87360`. -/
theorem erdos_1052_v2_le_six :
    ∀ n : ℕ, (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 6) ↔ n ∈ ({6, 60, 90, 87360} : Set ℕ) := by
  sorry

end Erdos1052UnitaryPerfect
