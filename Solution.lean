/-
  Erdős Problem 351 — Solution. For non-constant rational p with
  positive leading coefficient, {p(n)+1/n} is strongly complete;
  in particular for p = X and p = X^2. Lean formalization by
  Opus 4.7 / GPT-5.5 Pro / Pawan Sasanka Ammanamanchi (after
  GPT-5.5 Pro / Liam Price / Kevin Barreto), ported in
  Solution/Port.lean (plby/lean-proofs src/latest Util/
  PolynomialEgyptianSums.lean, v4.33.0; upstream
  Shashi456/erdos-formalizations, Apache-2.0). The fc definitions
  at ℚ are definitionally the ported ones, so the main theorem is
  `corollary_7_pos_leading` and X / X_sq are instances.
  Classical formalization/port — not new mathematics.
-/
import Solution.Port

open Polynomial

namespace Erdos351
def imageSet {α : Type*} [Semifield α] (P : α[X]) : Set α :=
  Set.range (fun (n : ℕ) ↦ P.eval ↑n + 1 / n)
def IsStronglyComplete {α : Type*} [Semiring α] (A : Set α) : Prop :=
  ∀ B : Finset α, ∀ᶠ (m : ℕ) in Filter.atTop,
    ↑m ∈ { ∑ n ∈ X, n | (X : Finset α) (_ : ↑X ⊆ A \ B) }
def HasCompleteImage (P : ℚ[X]) : Prop := IsStronglyComplete (imageSet P)

theorem erdos_351 :
    ∀ P : ℚ[X], 0 < P.natDegree → 0 < P.leadingCoeff → HasCompleteImage P := by
  intro P _ hlc
  exact PolynomialEgyptianSums.corollary_7_pos_leading P hlc

protected theorem erdos_351.variants.X : HasCompleteImage X :=
  erdos_351 X (by simp) (by simp)

theorem erdos_351.variants.X_sq : HasCompleteImage (X ^ 2) :=
  erdos_351 (X ^ 2) (by simp) (by simp)
end Erdos351

#print axioms Erdos351.erdos_351
#print axioms Erdos351.erdos_351.variants.X
#print axioms Erdos351.erdos_351.variants.X_sq
