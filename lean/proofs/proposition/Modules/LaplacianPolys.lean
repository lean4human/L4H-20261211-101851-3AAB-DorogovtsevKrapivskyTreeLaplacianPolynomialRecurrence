import Mathlib

open Polynomial Finset

noncomputable def lapState : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (-X, 1)
  | n + 1 =>
    let (a, b) := lapState n
    (a * (a + 2 * b), b * (a + b))

noncomputable abbrev lapP (n : ℕ) := (lapState n).1
noncomputable abbrev lapQ (n : ℕ) := (lapState n).2

@[simp] theorem lapP_zero : lapP 0 = -X := rfl
@[simp] theorem lapQ_zero : lapQ 0 = 1 := rfl

theorem lapP_succ (n : ℕ) : lapP (n + 1) = lapP n * (lapP n + 2 * lapQ n) := by
  change (lapState (n + 1)).1 = _
  simp [lapState]

theorem lapQ_succ (n : ℕ) : lapQ (n + 1) = lapQ n * (lapP n + lapQ n) := by
  change (lapState (n + 1)).2 = _
  simp [lapState]

theorem lap_coeff0 (n : ℕ) : (lapP n).coeff 0 = 0 ∧ (lapQ n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    change constantCoeff (lapP (n + 1)) = 0 ∧ constantCoeff (lapQ (n + 1)) = 1
    simp [lapP_succ, lapQ_succ, ih.1, ih.2]

theorem pivot_ne_zero (n : ℕ) : lapP n + lapQ n ≠ 0 := by
  intro he
  have hh := congrArg (fun f : Polynomial ℤ => f.coeff 0) he
  simp [coeff_add, (lap_coeff0 n).1, (lap_coeff0 n).2] at hh

noncomputable def lapPi (k : ℕ) := lapP (k - 1) + 2 * lapQ (k - 1)
noncomputable def lapTheta (k : ℕ) := lapP (k - 3) + lapQ (k - 3)
noncomputable def lapSigma (k : ℕ) :=
  if 5 ≤ k then lapP (k - 5) + 2 * lapQ (k - 5) else 2
noncomputable def lapSigmaTilde (k : ℕ) :=
  if 5 ≤ k then lapP (k - 5) + lapQ (k - 5) else 1

theorem lapP_prod (n : ℕ) : lapP n = -X * (Icc 1 n).prod lapPi := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lapP_succ, prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hpi : lapPi (n + 1) = lapP n + 2 * lapQ n := by simp [lapPi]
    rw [hpi, ← mul_assoc, ← ih]

theorem lapQ_prod_sq (n : ℕ) : lapQ n ^ 2 = (Icc 3 (n + 2)).prod (fun k => lapTheta k ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lapQ_succ, mul_pow, ih, show n + 1 + 2 = n + 2 + 1 by omega,
      prod_Icc_succ_top (by omega : 3 ≤ n + 2 + 1)]
    simp [lapTheta, show n + 2 + 1 - 3 = n by omega]

theorem lapP_lapQ_prod (n : ℕ) :
    lapP n * lapQ n = -X * (Icc 5 (n + 4)).prod (fun k => lapSigma k * lapSigmaTilde k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lapP_succ, lapQ_succ, show n + 1 + 4 = n + 4 + 1 by omega,
      prod_Icc_succ_top (by omega : 5 ≤ n + 4 + 1)]
    have hi : n + 4 + 1 - 5 = n := by omega
    have hc : 5 ≤ n + 4 + 1 := by omega
    have hs : lapSigma (n + 4 + 1) = lapP n + 2 * lapQ n := by
      simp [lapSigma, hc, hi]
    have ht : lapSigmaTilde (n + 4 + 1) = lapP n + lapQ n := by
      simp [lapSigmaTilde, hc, hi]
    rw [hs, ht]
    calc
      _ = (lapP n * lapQ n) * ((lapP n + 2 * lapQ n) * (lapP n + lapQ n)) := by ring
      _ = _ := by rw [ih, mul_assoc]

theorem lapP_degree_gap (n : ℕ) : (lapP n).natDegree = 2 ^ n ∧ (lapQ n).natDegree < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : lapP n ≠ 0 := by
      intro h
      have hp : 0 < 2 ^ n := by positivity
      simp [h] at ih
      omega
    have hb : lapQ n ≠ 0 := by
      intro h
      have hv := (lap_coeff0 n).2
      simp [h] at hv
    have hc : (2 * lapQ n).natDegree < (lapP n).natDegree := by
      rw [ih.1]
      exact lt_of_le_of_lt (by simpa using (natDegree_mul_le (p := (2 : Polynomial ℤ)) (q := lapQ n))) ih.2
    have h2 := natDegree_add_eq_left_of_natDegree_lt hc
    have h1 := natDegree_add_eq_left_of_natDegree_lt (ih.1 ▸ ih.2)
    have hd : lapP n + 2 * lapQ n ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero, ih.1] at h2
      exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) h2.symm
    rw [lapP_succ, lapQ_succ, natDegree_mul ha hd, natDegree_mul hb (pivot_ne_zero n), h2, h1, ih.1, pow_succ]
    omega

theorem pi_degree (i : ℕ) : (lapPi i).natDegree = 2 ^ (i - 1) := by
  unfold lapPi
  obtain ⟨hp, hq⟩ := lapP_degree_gap (i - 1)
  have hc : (2 * lapQ (i - 1)).natDegree < (lapP (i - 1)).natDegree := by
    rw [hp]
    exact lt_of_le_of_lt (by simpa using (natDegree_mul_le (p := (2 : Polynomial ℤ)) (q := lapQ (i - 1)))) hq
  rw [natDegree_add_eq_left_of_natDegree_lt hc, hp]

theorem lapP_add_lapQ_succ (n : ℕ) :
    lapP (n + 1) + lapQ (n + 1) =
      (lapP n + lapQ n) ^ 2 + lapP n * lapQ n := by
  rw [lapP_succ, lapQ_succ]
  ring

theorem lapP_add_two_lapQ_succ (n : ℕ) :
    lapP (n + 1) + 2 * lapQ (n + 1) =
      (lapP n + 2 * lapQ n) ^ 2 - 2 * lapQ n ^ 2 := by
  rw [lapP_succ, lapQ_succ]
  ring

theorem lap_pi_rec (n : ℕ) :
    lapPi (n + 2) = lapPi (n + 1) ^ 2 -
      2 * (Icc 3 (n + 2)).prod (fun i => lapTheta i ^ 2) := by
  simpa [lapPi, lapQ_prod_sq] using lapP_add_two_lapQ_succ n

theorem lap_theta_rec (n : ℕ) :
    lapTheta (n + 4) = lapTheta (n + 3) ^ 2 -
      X * (Icc 5 (n + 4)).prod (fun i => lapSigma i * lapSigmaTilde i) := by
  unfold lapTheta
  rw [show n + 4 - 3 = n + 1 by omega, show n + 3 - 3 = n by omega,
    lapP_add_lapQ_succ, lapP_lapQ_prod]
  ring

theorem lap_sigma_rec (k : ℕ) (hk : 5 ≤ k) :
    let prior : Polynomial ℤ := (Icc 5 (k - 2)).prod (fun i => lapSigma i * lapSigmaTilde i)
    lapSigma k = lapSigma (k - 1) * lapSigmaTilde (k - 1) - X * prior ∧
    lapSigmaTilde k = lapSigmaTilde (k - 1) ^ 2 - X * prior := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  cases n with
  | zero =>
    norm_num [lapSigma, lapSigmaTilde]
    constructor <;> ring
  | succ n =>
    have h1 : 5 ≤ 5 + (n + 1) := by omega
    have h3 : 5 + (n + 1) - 5 = n + 1 := by omega
    have h5 : 5 + (n + 1) - 2 = n + 4 := by omega
    dsimp only
    rw [h5]
    have hs : lapSigma (5 + (n + 1)) = lapP (n + 1) + 2 * lapQ (n + 1) := by
      simp [lapSigma, h1, h3]
    have hs' : lapSigma (5 + (n + 1) - 1) = lapP n + 2 * lapQ n := by
      simp [lapSigma]
    have ht : lapSigmaTilde (5 + (n + 1)) = lapP (n + 1) + lapQ (n + 1) := by
      simp [lapSigmaTilde, h1, h3]
    have ht' : lapSigmaTilde (5 + (n + 1) - 1) = lapP n + lapQ n := by
      simp [lapSigmaTilde]
    have hp : -X * (Icc 5 (n + 4)).prod (fun i => lapSigma i * lapSigmaTilde i) =
        lapP n * lapQ n := (lapP_lapQ_prod n).symm
    have hp' : X * (Icc 5 (n + 4)).prod (fun i => lapSigma i * lapSigmaTilde i) =
        -(lapP n * lapQ n) := by simpa using congrArg Neg.neg hp
    rw [hs, hs', ht, ht', hp', lapP_succ, lapQ_succ]
    constructor <;> ring
