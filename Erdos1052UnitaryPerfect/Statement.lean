/-
`Erdos1052.properUnitaryDivisors`, `Erdos1052.IsUnitaryPerfect` and the four lemmas
`Erdos1052.isUnitaryPerfect_6`, `_60`, `_90`, `_87360` below are copied from
google-deepmind/formal-conjectures, commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjectures/ErdosProblems/1052.lean` (the same text on `main` at
b82068059201485513dab40429d151705e3ba299) (Copyright 2025 The Formal Conjectures Authors,
Apache License 2.0). The definitions are verbatim. The lemmas are verbatim except that their
`@[category test, AMS 11]` attributes, which need formal-conjectures' own tooling, are dropped.
-/
module

public import Mathlib

/-!
# Unitary perfect numbers with `v₂(n) ≤ 6` (Erdős #1052, a variant): statement

A unitary perfect number with at most six factors of 2 is one of `6, 60, 90, 87360`, and these
four are unitary perfect. Here `87360 = 2⁶·3·5·7·13`, so 6 is the smallest cutoff that reaches
the fourth known unitary perfect number.

`statement` has the shape of formal-conjectures' `erdos_1052.variants.subbarao_warren` (added by
commit `c2c28eba3793231fe74fcd6c23f34ac262fe99eb`, cutoff `v₂ ≤ 2`, answer `{6, 60, 90}`), with
the cutoff raised to 6. It is not in formal-conjectures. The definitions are not in Mathlib, so
they are copied here, and this development imports Mathlib only.

Edge cases: `n = 0` is not unitary perfect (`0 < n` is part of the definition), so the
equivalence holds there. Odd `n` have `v₂ = 0 ≤ 6`, so the statement includes "there is no odd
unitary perfect number". The versions with cutoffs 2 to 5 (answer `{6, 60, 90}`) follow at once.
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

theorem isUnitaryPerfect_6 : IsUnitaryPerfect 6 := by
  norm_num [IsUnitaryPerfect, properUnitaryDivisors]
  decide +kernel

theorem isUnitaryPerfect_60 : IsUnitaryPerfect 60 := by
  norm_num [IsUnitaryPerfect, properUnitaryDivisors]
  decide +kernel

theorem isUnitaryPerfect_90 : IsUnitaryPerfect 90 := by
  norm_num [IsUnitaryPerfect, properUnitaryDivisors]
  decide +kernel

open scoped Pointwise in
/-- Writing the divisors of $87360 = 2^6 \cdot 3 \cdot 5 \cdot 7 \cdot 13$ as a pointwise
product keeps the kernel computation small. -/
theorem isUnitaryPerfect_87360 : IsUnitaryPerfect 87360 := by
  have h : properUnitaryDivisors 87360 =
      {d ∈ Nat.divisors 64 * Nat.divisors 3 * Nat.divisors 5 * Nat.divisors 7 * Nat.divisors 13 |
        d < 87360 ∧ d.Coprime (87360 / d)} := by
    simp only [← Nat.divisors_mul]
    ext d; simp only [properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
    exact ⟨fun ⟨⟨_, h⟩, hd, hc⟩ ↦ ⟨⟨hd, by norm_num⟩, h, hc⟩,
      fun ⟨⟨hd, _⟩, h, hc⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd (by norm_num), h⟩, hd, hc⟩⟩
  rw [IsUnitaryPerfect, h]
  decide +kernel

end Erdos1052

namespace Erdos1052UnitaryPerfect

open _root_.Erdos1052

/-- The unitary perfect numbers `n` with `v₂(n) ≤ 6` are exactly `6, 60, 90, 87360`. -/
def statement : Prop :=
  ∀ n : ℕ, (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 6) ↔ n ∈ ({6, 60, 90, 87360} : Set ℕ)

end Erdos1052UnitaryPerfect
