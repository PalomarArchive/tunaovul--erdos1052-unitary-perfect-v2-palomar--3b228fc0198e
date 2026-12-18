module

public import Erdos1052UnitaryPerfect

/-!
# Unitary perfect numbers with `v₂(n) ≤ 6` (Erdős #1052, a variant): proof

The proof development is in `Erdos1052UnitaryPerfect/`, and `Erdos1052UnitaryPerfect/Proof.lean`
proves `Erdos1052UnitaryPerfect.proof : Erdos1052UnitaryPerfect.statement`. The type of
`Erdos1052UnitaryPerfect.erdos_1052_v2_le_six` below is the body of
`Erdos1052UnitaryPerfect.statement` (`Erdos1052UnitaryPerfect/Statement.lean`), so the proof is
that theorem. `Erdos1052.properUnitaryDivisors` and `Erdos1052.IsUnitaryPerfect`, copied from
formal-conjectures, are in `Erdos1052UnitaryPerfect/Statement.lean`.

Comparator checks that `Erdos1052UnitaryPerfect.erdos_1052_v2_le_six` has the same type here as
in `Challenge.lean`, that the definitions it uses agree, and that the proof uses only `propext`,
`Classical.choice` and `Quot.sound`.
-/

public section

namespace Erdos1052UnitaryPerfect

open _root_.Erdos1052

/-- Unitary perfect numbers with `v₂(n) ≤ 6`. See `Challenge.lean`. -/
theorem erdos_1052_v2_le_six :
    ∀ n : ℕ, (IsUnitaryPerfect n ∧ n.factorization 2 ≤ 6) ↔ n ∈ ({6, 60, 90, 87360} : Set ℕ) :=
  proof

end Erdos1052UnitaryPerfect
