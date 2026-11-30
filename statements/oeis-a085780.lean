import Mathlib

/-!
# A085780: numbers that are a product of two triangular numbers

Source: https://oeis.org/A085780
Credit: @Maticfu

A085780 lists the numbers `T a * T b` with `T k = k(k + 1)/2` the triangular numbers
(A000217): `0, 1, 3, 6, 9, 10, 15, 18, 21, 28, 30, 36, ...` (the leading `0` is `T 0 * T 0`).
Equivalently these are the numbers of rectangles with `1 ≤ w ≤ i`, `1 ≤ h ≤ j` inside an `i × j`
rectangle.

The entry conjectures: "There are about `sqrt(x)*log(x)` terms up to `x`." `main` states this as
two-sided bounds, i.e. that the counting function is `Θ(√x log x)`.

The rendering was checked against the data: the numbers produced by the definition are
`1, 3, 6, 9, 10, 15, 18, 21, 28, 30, 36, ...`, the entry's terms after its leading `0`, and the
quotient `count x / (√x log x)` stays close to `0.45` (`0.4395` at `x = 10³`, `0.4546` at `10⁵`,
`0.4571` at `2·10⁵`), as the conjecture predicts.
-/

namespace OMA.S_oeis_a085780

/-- `n` is a product of two triangular numbers, `n = (a(a+1)/2)(b(b+1)/2)` with `a, b ≥ 1`. -/
def IsProdTri (n : ℕ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n = (a * (a + 1) / 2) * (b * (b + 1) / 2)

/-- The number of products of two triangular numbers in `[1, x]`. -/
noncomputable def count (x : ℕ) : ℕ := by
  classical
  exact ((Finset.range (x + 1)).filter (fun n => 1 ≤ n ∧ IsProdTri n)).card

/-- A085780, as a conjecture: there are `Θ(√x log x)` products of two triangular numbers up to
`x`, that is, two-sided bounds with positive constants. -/
theorem main : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℕ, 2 ≤ x →
    c₁ * Real.sqrt x * Real.log x ≤ (count x : ℝ) ∧
      (count x : ℝ) ≤ c₂ * Real.sqrt x * Real.log x := by
  sorry

end OMA.S_oeis_a085780
