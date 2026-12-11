import Mathlib

def wishpool_target_prop : Prop :=
  let x : Polynomial ℤ := Polynomial.X
  ∃ pi theta sigma sigmaTilde : ℕ → Polynomial ℤ,
    pi 1 = 2 - x ∧
    pi 2 = pi 1 ^ 2 - 2 ∧
    theta 3 = 1 - x ∧
    pi 3 = pi 2 ^ 2 - 2 * theta 3 ^ 2 ∧
    theta 4 = theta 3 ^ 2 - x ∧
    pi 4 = pi 3 ^ 2 - 2 * theta 3 ^ 2 * theta 4 ^ 2 ∧
    sigma 4 = 2 ∧ sigmaTilde 4 = 1 ∧
    (∀ k : ℕ, 5 ≤ k →
      let priorProduct : Polynomial ℤ :=
        (Finset.Icc 5 (k - 2)).prod (fun i => sigma i * sigmaTilde i)
      sigma k = sigma (k - 1) * sigmaTilde (k - 1) - x * priorProduct ∧
      sigmaTilde k = sigmaTilde (k - 1) ^ 2 - x * priorProduct ∧
      theta k = theta (k - 1) ^ 2 -
        x * (Finset.Icc 5 k).prod (fun i => sigma i * sigmaTilde i) ∧
      pi k = pi (k - 1) ^ 2 -
        2 * (Finset.Icc 3 k).prod (fun i => theta i ^ 2)) ∧
    (∀ i : ℕ, 1 ≤ i → (pi i).natDegree = 2 ^ (i - 1)) ∧
    ∀ n : ℕ,
      let adjacency : Fin (2 ^ n) → Fin (2 ^ n) → ℤ :=
        fun u v =>
          (Finset.range n).sum (fun t =>
            if (u.val < 2 ^ t ∧ v.val = u.val + 2 ^ t) ∨
                (v.val < 2 ^ t ∧ u.val = v.val + 2 ^ t)
            then 1 else 0)
      let shiftedLaplacian : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (Polynomial ℤ) :=
        fun u v =>
          if u = v then
            Polynomial.C ((Finset.univ : Finset (Fin (2 ^ n))).sum
              (fun w => adjacency u w)) - x
          else -Polynomial.C (adjacency u v)
      Matrix.det shiftedLaplacian = -x * (Finset.Icc 1 n).prod pi
