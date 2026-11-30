import Mathlib

/-!
# A161623: a sharpened Andrica inequality for prime gaps

Source: https://oeis.org/A161623
Credit: @Maticfu

For a positive integer `n` the entry considers the "Andrica-like" inequalities
`p_{k+1} - p_k < (1/n)·√p_k` (where `p_k` is the `k`-th prime), and records the greatest `k` for
which they appear to fail. Every member of the family implies Legendre's conjecture. The first
member, `n = 1`, is the inequality `p_{k+1} - p_k < √p_k`, and the entry's data record that the
first `k` for which it holds is `k = 31`: it fails for `k = 30` (`113 → 127`, gap `14 > √113 =
10.63`) and is conjectured to hold for every `k > 30`, i.e. a new prime is expected between `p_k`
and `p_k + √p_k` for all `k > 30`.

`main` states this member of the family in integer form, `(p_{k+1} - p_k)^2 < p_k` for every
`k > 30`, which is the same inequality without square roots.

The rendering was checked against the data: for `k ≤ 30` the inequality indeed fails at
`k = 2, 4, 6, 9, 11, 30` (largest failure at `p_30 = 113`), and for `30 < k` it was verified for
all primes below `3.2·10^7`, where the largest value of `(p_{k+1} - p_k)^2/p_k` is `0.8712`, at
`p = 1327` (`k = 217`).
-/

namespace OMA.S_oeis_a161623

/-- A161623: the `n = 1` Andrica-like conjecture — `p_{k+1} - p_k < √p_k` for every `k > 30`,
stated without square roots as `(p_{k+1} - p_k)^2 < p_k`, where `p_k` is the `k`-th prime. -/
theorem main : ∀ k : ℕ, 30 < k →
    (Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1)) ^ 2 < Nat.nth Nat.Prime (k - 1) := by
  sorry

end OMA.S_oeis_a161623
