import Mathlib

/-!
# A270776: every prime is the least non-Wieferich prime for some base

Source: https://oeis.org/A270776
Credit: @Maticfu

A prime `p` is a *Wieferich prime to base* `b` if `b^(p-1) ≡ 1 (mod p²)`. `A270776 n` is the least
prime `p` that is **not** a Wieferich prime to base `n` (data `2, 2, 2, 3, 2, 2, 2, 3, 2, …` for
`n ≥ 2`, e.g. `A270776(17) = 5` because the base-17 Wieferich primes begin `2, 3, 46021`, over
A128668). The entry asks whether every prime appears in this sequence; the answer is "yes" if and
only if A256236 (the least base for which the first `n` primes are all base-`b` Wieferich primes) is
infinite, and the abc-type conjecture quoted there (Broughan 2006, Thm 5.6) implies at least that
`A270776 n` exists for every `n`.

`main` states the entry's question affirmatively: for every prime `q` there is a base `b ≥ 2` that is
Wieferich at every prime below `q` and not Wieferich at `q`, i.e. `q` is the least non-Wieferich
prime to base `b`.

The rendering was checked against the data: solving this condition for the least such base `b`
gives `2, 5, 17, 449, 557, 19601` for `q = 2, 3, 5, 7, 11, 13`, and these are exactly the initial
terms of A256236 (which begins `5, 17, 449, 557, 19601, …`), as the entry's own remark requires.
The values of `A270776 n` for `2 ≤ n < 200` are reproduced as well (they are `2, 3` or `5`).
-/

namespace OMA.S_oeis_a270776

/-- A270776: every prime `q` is the least non-Wieferich prime to some base `b ≥ 2` — `b` is
Wieferich at each prime below `q` and `b^(q-1) ≢ 1 (mod q²)`. -/
theorem main : ∀ q : ℕ, Nat.Prime q → ∃ b : ℕ, 2 ≤ b ∧
    b ^ (q - 1) % (q ^ 2) ≠ 1 ∧
    ∀ m : ℕ, Nat.Prime m → m < q → b ^ (m - 1) % (m ^ 2) = 1 := by
  sorry

end OMA.S_oeis_a270776
