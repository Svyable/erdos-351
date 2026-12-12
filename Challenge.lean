/-
  Erdős Problem 351 — Challenge (Palomar-style package).
  Definitions/statements copied from formal-conjectures
  `FormalConjectures/ErdosProblems/351.lean` (main 9c07ad10, fetched
  2026-12-11), where they are still `sorry`. `erdos_351` carries a
  formal_proof link there; `variants.X`/`variants.X_sq` have no link.
  Full Palomar scan 2026-12-11 (2,580 entries): no entry for 351.
  Classical formalization/port — not new mathematics.
-/
import Mathlib

open Polynomial

namespace Erdos351

/-- The set of rational numbers of the form `P(n) + 1 / n` where `n` is a natural number
and `P` is a polynomial with rational coefficients.

Note: We include `P 0` in there (since `1 / 0 = 0`), but this doesn't change the validity of the
conjecture -/
def imageSet {α : Type*} [Semifield α] (P : α[X]) : Set α :=
  Set.range (fun (n : ℕ) ↦ P.eval ↑n + 1 / n)

/-- The predicate that a set `A` is strongly complete, i.e. that for every finite set `B`, every sufficiently
large integer is a sum of elements of the set `A \ B`. -/
def IsStronglyComplete {α : Type*} [Semiring α] (A : Set α) : Prop :=
  ∀ B : Finset α,
    ∀ᶠ (m : ℕ) in Filter.atTop,
      ↑m ∈ { ∑ n ∈ X, n | (X : Finset α) (_ : ↑X ⊆ A \ B) }

/-- The predicate that the rational polynomial `P` has a complete image. -/
def HasCompleteImage (P : ℚ[X]) : Prop := IsStronglyComplete (imageSet P)

theorem erdos_351 :
    ∀ P : ℚ[X], 0 < P.natDegree → 0 < P.leadingCoeff → HasCompleteImage P := by
  sorry

protected theorem erdos_351.variants.X : HasCompleteImage X := by
  sorry

theorem erdos_351.variants.X_sq : HasCompleteImage (X ^ 2) := by
  sorry

end Erdos351
