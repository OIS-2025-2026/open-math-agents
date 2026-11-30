import Mathlib

/-!
# A265262: the Erdős–Turán conjecture — the profile of an additive basis is unbounded

Source: https://oeis.org/A265262
Credit: @Maticfu

For `A ⊆ ℕ` the *profile* is `p_A(n)`, the number of pairs `(x, y)` of elements of `A` with
`x ≤ y` and `x + y = n`, i.e. the number of unordered representations of `n` as a sum of two
elements of `A`. An order 2 additive *basis* of `ℕ` is a set whose profile has no zeroes. The
entry records:

  "An [order 2 additive] basis of N is a subset A whose profile has no 0's. Erdős and Turán
   conjectured that the profile of a basis is always unbounded (see the Erdős and Turán link).
   The conjecture is, up till now, still undecided."

`main` is that conjecture. In the entry's terms, the tree listed there is the tree of profiles
`[1, 1, p_A(2), p_A(3), ...]` of the sets `A` containing `0` and `1` (the hemitropic sequences),
and the conjecture says that every branch of that tree has arbitrarily large entries.
-/

namespace OMA.S_oeis_a265262

/-- `profile A n`: the number of unordered pairs `(x, y)` with `x, y ∈ A`, `x ≤ y`, `x + y = n`. -/
noncomputable def profile (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun x => x ∈ A ∧ (n - x) ∈ A ∧ x ≤ n - x).card

/-- `A` is an order 2 additive basis of `ℕ`: every natural number is a sum of two of its elements. -/
def IsBasis (A : Set ℕ) : Prop := ∀ n : ℕ, ∃ x ∈ A, ∃ y ∈ A, x + y = n

/-- The Erdős–Turán conjecture: the profile of an additive basis is unbounded. -/
theorem main : ∀ A : Set ℕ, IsBasis A → ∀ k : ℕ, ∃ n : ℕ, k ≤ profile A n := by
  sorry

end OMA.S_oeis_a265262
