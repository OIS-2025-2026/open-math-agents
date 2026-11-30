import OMAReductions.R_oeis_a250404_R1
import Mathlib.Tactic

open OMA.S_oeis_a250404

private lemma prime_of_odd_bound (p b : ℕ) (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (hb : p < (2 * b + 3) * (2 * b + 3))
    (h : ∀ i : Fin b, p % (2 * i.1 + 3) ≠ 0) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmp hdvd => ?_⟩
  have hcheck : ∀ d, 2 ≤ d → d < 2 * b + 3 → d ∣ p → False := by
    intro d hd2 hdb hdp
    have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hdp
    have hd_odd : d % 2 = 1 := by
      by_contra heven
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      have h2p : 2 ∣ p := dvd_trans h2d hdp
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd h2p
      omega
    have hi : (d - 3) / 2 < b := by omega
    have hdi : 2 * ((d - 3) / 2) + 3 = d := by omega
    have hne : p % (2 * ((d - 3) / 2) + 3) ≠ 0 := h ⟨(d - 3) / 2, hi⟩
    rw [hdi] at hne
    exact hne hmod
  by_cases hmb : m < 2 * b + 3
  · exact hcheck m hm2 hmb hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have h1 : m * k ≤ m * 1 := Nat.mul_le_mul_left m (by omega)
      omega
    have hkb : k < 2 * b + 3 := by
      by_contra hge
      have h1 : (2 * b + 3) * (2 * b + 3) ≤ m * k :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    exact hcheck k hk2 hkb ⟨m, by rw [hk, mul_comm]⟩

private lemma step_fermat (n p k : ℕ)
    (hn : 0 < n) (hp : p.Prime) (hnp : n < p) (hpk : p - 1 = 2 ^ k)
    (ih : n.divisors.image Nat.totient = (2 ^ k).properDivisors) :
    (n * p).divisors.image Nat.totient = (2 ^ (k + k)).properDivisors := by
  have hn0 : n ≠ 0 := by omega
  have hnp0 : n * p ≠ 0 := mul_ne_zero hn0 hp.ne_zero
  have hcop : n.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hnp)).symm
  have h2k_pos : 0 < 2 ^ k := by positivity
  ext x
  simp only [Finset.mem_image, Nat.mem_divisors, Nat.mem_properDivisors]
  constructor
  · rintro ⟨d, ⟨hd_dvd, _⟩, rfl⟩
    by_cases hpd : p ∣ d
    · obtain ⟨m, rfl⟩ := hpd
      have hm_dvd : m ∣ n := by
        obtain ⟨q, hq⟩ := hd_dvd
        refine ⟨q, mul_right_cancel₀ hp.ne_zero ?_⟩
        rw [hq]
        ring
      have hmp_cop : p.Coprime m := (hcop.coprime_dvd_left hm_dvd).symm
      have htot : (p * m).totient = 2 ^ k * m.totient := by
        rw [Nat.totient_mul hmp_cop, Nat.totient_prime hp, hpk]
      have hm_mem : m.totient ∈ (2 ^ k).properDivisors := by
        rw [← ih, Finset.mem_image]
        exact ⟨m, Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩, rfl⟩
      rw [Nat.mem_properDivisors] at hm_mem
      rw [htot, pow_add]
      exact ⟨mul_dvd_mul_left (2 ^ k) hm_mem.1, mul_lt_mul_of_pos_left hm_mem.2 h2k_pos⟩
    · have hdp_cop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hd_n : d ∣ n := hdp_cop.dvd_of_dvd_mul_right hd_dvd
      have hd_mem : d.totient ∈ (2 ^ k).properDivisors := by
        rw [← ih, Finset.mem_image]
        exact ⟨d, Nat.mem_divisors.mpr ⟨hd_n, hn0⟩, rfl⟩
      rw [Nat.mem_properDivisors] at hd_mem
      rw [pow_add]
      refine ⟨dvd_mul_of_dvd_left hd_mem.1 (2 ^ k), ?_⟩
      have hle : 2 ^ k ≤ 2 ^ k * 2 ^ k := by
        simpa using Nat.mul_le_mul_left (2 ^ k) h2k_pos
      exact lt_of_lt_of_le hd_mem.2 hle
  · rintro ⟨hx_dvd, hx_lt⟩
    obtain ⟨j, hj_le, hxj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx_dvd
    subst hxj
    have hj_lt : j < k + k := by
      rcases hj_le.eq_or_lt with rfl | hlt
      · exact absurd hx_lt (lt_irrefl _)
      · exact hlt
    by_cases hjk : j < k
    · have hx_mem : 2 ^ j ∈ n.divisors.image Nat.totient := by
        rw [ih, Nat.mem_properDivisors]
        exact ⟨Nat.pow_dvd_pow 2 (by omega), Nat.pow_lt_pow_right (by omega) hjk⟩
      rw [Finset.mem_image] at hx_mem
      obtain ⟨d, hd_mem, hdt⟩ := hx_mem
      rw [Nat.mem_divisors] at hd_mem
      exact ⟨d, ⟨dvd_mul_of_dvd_left hd_mem.1 p, hnp0⟩, hdt⟩
    · have hr_lt : j - k < k := by omega
      have hxr_mem : 2 ^ (j - k) ∈ n.divisors.image Nat.totient := by
        rw [ih, Nat.mem_properDivisors]
        exact ⟨Nat.pow_dvd_pow 2 (by omega), Nat.pow_lt_pow_right (by omega) hr_lt⟩
      rw [Finset.mem_image] at hxr_mem
      obtain ⟨m, hm_mem, hmt⟩ := hxr_mem
      rw [Nat.mem_divisors] at hm_mem
      refine ⟨m * p, ⟨mul_dvd_mul_right hm_mem.1 p, hnp0⟩, ?_⟩
      have hmp_cop : m.Coprime p := hcop.coprime_dvd_left hm_mem.1
      rw [Nat.totient_mul hmp_cop, Nat.totient_prime hp, hpk, hmt, ← pow_add]
      congr 1
      omega

theorem OMA.solution : OMA.R_oeis_a250404_R1.H1 := by
  show IsTerm 4294967295
  refine ⟨by norm_num, ?_⟩
  have hp3 : Nat.Prime 3 :=
    prime_of_odd_bound 3 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hp5 : Nat.Prime 5 :=
    prime_of_odd_bound 5 0 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hp17 : Nat.Prime 17 :=
    prime_of_odd_bound 17 1 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hp257 : Nat.Prime 257 :=
    prime_of_odd_bound 257 7 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hp65537 : Nat.Prime 65537 :=
    prime_of_odd_bound 65537 127 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h0 : (1 : ℕ).divisors.image Nat.totient = (2 ^ 1).properDivisors := by decide
  have h1 : (3 : ℕ).divisors.image Nat.totient = (2 ^ 2).properDivisors := by
    have h := step_fermat 1 3 1 (by omega) hp3 (by omega) (by norm_num) h0
    rwa [show (1 : ℕ) * 3 = 3 by norm_num, show (1 : ℕ) + 1 = 2 by norm_num] at h
  have h2 : (15 : ℕ).divisors.image Nat.totient = (2 ^ 4).properDivisors := by
    have h := step_fermat 3 5 2 (by omega) hp5 (by omega) (by norm_num) h1
    rwa [show (3 : ℕ) * 5 = 15 by norm_num, show (2 : ℕ) + 2 = 4 by norm_num] at h
  have h3 : (255 : ℕ).divisors.image Nat.totient = (2 ^ 8).properDivisors := by
    have h := step_fermat 15 17 4 (by omega) hp17 (by omega) (by norm_num) h2
    rwa [show (15 : ℕ) * 17 = 255 by norm_num, show (4 : ℕ) + 4 = 8 by norm_num] at h
  have h4 : (65535 : ℕ).divisors.image Nat.totient = (2 ^ 16).properDivisors := by
    have h := step_fermat 255 257 8 (by omega) hp257 (by omega) (by norm_num) h3
    rwa [show (255 : ℕ) * 257 = 65535 by norm_num, show (8 : ℕ) + 8 = 16 by norm_num] at h
  have h5 : (4294967295 : ℕ).divisors.image Nat.totient = (2 ^ 32).properDivisors := by
    have h := step_fermat 65535 65537 16 (by omega) hp65537 (by omega) (by norm_num) h4
    rwa [show (65535 : ℕ) * 65537 = 4294967295 by norm_num,
      show (16 : ℕ) + 16 = 32 by norm_num] at h
  rw [show (4294967295 : ℕ) + 1 = 2 ^ 32 by norm_num]
  exact h5
