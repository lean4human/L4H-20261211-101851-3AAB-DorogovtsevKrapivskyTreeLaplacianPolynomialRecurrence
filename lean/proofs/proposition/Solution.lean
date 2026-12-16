import Target
import LaplacianDeterminant

open Polynomial Finset

private theorem pi_four :
    lapPi 4 = lapPi 3 ^ 2 - 2 * lapTheta 3 ^ 2 * lapTheta 4 ^ 2 := by
  have h := lap_pi_rec 2
  have h34 : Icc (3 : ℕ) 4 = {3, 4} := by decide
  change lapPi 4 = lapPi 3 ^ 2 - 2 * (Icc 3 4).prod (fun i => lapTheta i ^ 2) at h
  rw [h34, prod_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), prod_singleton] at h
  rwa [mul_assoc]

private theorem lap_recurrence (k : ℕ) (hk : 5 ≤ k) :
    let priorProduct : Polynomial ℤ :=
      (Icc 5 (k - 2)).prod (fun i => lapSigma i * lapSigmaTilde i)
    lapSigma k = lapSigma (k - 1) * lapSigmaTilde (k - 1) - X * priorProduct ∧
    lapSigmaTilde k = lapSigmaTilde (k - 1) ^ 2 - X * priorProduct ∧
    lapTheta k = lapTheta (k - 1) ^ 2 -
      X * (Icc 5 k).prod (fun i => lapSigma i * lapSigmaTilde i) ∧
    lapPi k = lapPi (k - 1) ^ 2 -
      2 * (Icc 3 k).prod (fun i => lapTheta i ^ 2) := by
  obtain ⟨hs, ht⟩ := lap_sigma_rec k hk
  refine ⟨hs, ht, ?_, ?_⟩
  · have h := lap_theta_rec (k - 4)
    rw [show k - 4 + 4 = k by omega, show k - 4 + 3 = k - 1 by omega] at h
    exact h
  · have h := lap_pi_rec (k - 2)
    rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h
    exact h

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨lapPi, lapTheta, lapSigma, lapSigmaTilde, ?_, ?_, ?_, ?_, ?_, pi_four,
    rfl, rfl, lap_recurrence, fun i _ => pi_degree i, frozen_lap_det⟩
  · simp [lapPi, sub_eq_add_neg, add_comm]
  · simpa using lap_pi_rec 0
  · simp [lapTheta, sub_eq_add_neg, add_comm]
  · simpa using lap_pi_rec 1
  · simpa using lap_theta_rec 0
