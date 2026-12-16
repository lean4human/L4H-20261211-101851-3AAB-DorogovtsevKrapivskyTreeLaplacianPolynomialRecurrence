import LaplacianBlocks
import LaplacianPolys

open Matrix Polynomial

noncomputable def lapPencil (n : ℕ) (p q : Polynomial ℤ) :=
  p • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (Polynomial ℤ)) +
    q • (treeLaplacian n).map (Polynomial.C : ℤ →+* Polynomial ℤ)

theorem lapPencil_blocks (n : ℕ) (p q : Polynomial ℤ) :
    (lapPencil (n + 1) p q).submatrix (treeLayers n) (treeLayers n) =
      fromBlocks ((p + q) • 1 + q • (treeLaplacian n).map (Polynomial.C : ℤ →+* Polynomial ℤ))
        (-(q • 1)) (-(q • 1)) ((p + q) • 1) := by
  have hmap :
      ((treeLaplacian (n + 1)).map (Polynomial.C : ℤ →+* Polynomial ℤ)).submatrix
        (treeLayers n) (treeLayers n) =
        fromBlocks (((treeLaplacian n).map (Polynomial.C : ℤ →+* Polynomial ℤ)) + 1) (-1) (-1) 1 := by
    change (((treeLaplacian (n + 1)).submatrix (treeLayers n) (treeLayers n)).map
        (Polynomial.C : ℤ →+* Polynomial ℤ)) = _
    rw [laplacian_blocks, fromBlocks_map]
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.map_apply, Matrix.one_apply]
  have hone : ((1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (Polynomial ℤ))).submatrix
      (treeLayers n) (treeLayers n) = fromBlocks 1 0 0 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, (treeLayers n).injective.eq_iff]
  change p • ((1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (Polynomial ℤ))).submatrix
      (treeLayers n) (treeLayers n) +
    q • ((treeLaplacian (n + 1)).map (Polynomial.C : ℤ →+* Polynomial ℤ)).submatrix
      (treeLayers n) (treeLayers n) = _
  rw [hone, hmap]
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases hij : i = j <;>
    simp [Matrix.smul_apply, hij, mul_add]
  ring

theorem lapPencil_det_succ (n : ℕ) (p q : Polynomial ℤ) (hpq : p + q ≠ 0) :
    (lapPencil (n + 1) p q).det =
      (lapPencil n (p * (p + 2 * q)) (q * (p + q))).det := by
  rw [← Matrix.det_submatrix_equiv_self (treeLayers n), lapPencil_blocks]
  exact lap_block_det ((treeLaplacian n).map (Polynomial.C : ℤ →+* Polynomial ℤ)) p q hpq

theorem lapPencil_iterates (n j : ℕ) :
    (lapPencil n (lapP j) (lapQ j)).det = lapP (n + j) := by
  induction n generalizing j with
  | zero =>
    have hzero : treeLaplacian 0 = 0 := by
      have h : treeMatrix 0 = 0 := by ext a b; rfl
      have hd : treeDegree 0 = 0 := by
        funext u
        simp [treeDegree, h]
      simp [treeLaplacian, h, hd]
    simp [lapPencil, hzero]
  | succ n ih =>
    rw [lapPencil_det_succ n _ _ (pivot_ne_zero j)]
    change (lapPencil n (lapP (j + 1)) (lapQ (j + 1))).det = _
    rw [ih, show n + (j + 1) = n + 1 + j by omega]

theorem treeAdjacency_eq_sum (n u v : ℕ) :
    treeAdjacency n u v = (Finset.range n).sum (fun t =>
      if (u < 2 ^ t ∧ v = u + 2 ^ t) ∨ (v < 2 ^ t ∧ u = v + 2 ^ t)
      then 1 else 0) := by
  induction n with
  | zero => simp [treeAdjacency]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    change (if u < 2 ^ n ∧ v < 2 ^ n then treeAdjacency n u v
      else if (u < 2 ^ n ∧ v = 2 ^ n + u) ∨ (v < 2 ^ n ∧ u = 2 ^ n + v)
        then 1 else 0) =
      treeAdjacency n u v + (if (u < 2 ^ n ∧ v = u + 2 ^ n) ∨
        (v < 2 ^ n ∧ u = v + 2 ^ n) then 1 else 0)
    by_cases h : u < 2 ^ n ∧ v < 2 ^ n
    · have huv : v ≠ u + 2 ^ n := by omega
      have hvu : u ≠ v + 2 ^ n := by omega
      simp [h, huv, hvu]
    · have hsum : (Finset.range n).sum (fun t =>
          if (u < 2 ^ t ∧ v = u + 2 ^ t) ∨ (v < 2 ^ t ∧ u = v + 2 ^ t)
          then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        have ht' : t < n := Finset.mem_range.mp ht
        have hpow : 2 ^ (t + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hpow
        have hn : ¬ ((u < 2 ^ t ∧ v = u + 2 ^ t) ∨ (v < 2 ^ t ∧ u = v + 2 ^ t)) := by
          intro he
          apply h
          rcases he with he | he <;> omega
        simp [hn]
      simp only [h, ite_false, ih, hsum, zero_add, Nat.add_comm (2 ^ n)]

theorem frozen_lap_det (n : ℕ) :
    let adjacency : Fin (2 ^ n) → Fin (2 ^ n) → ℤ := fun u v =>
      (Finset.range n).sum (fun t =>
        if (u.val < 2 ^ t ∧ v.val = u.val + 2 ^ t) ∨
            (v.val < 2 ^ t ∧ u.val = v.val + 2 ^ t) then 1 else 0)
    let shifted : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (Polynomial ℤ) := fun u v =>
      if u = v then Polynomial.C (∑ w, adjacency u w) - X
      else -Polynomial.C (adjacency u v)
    shifted.det = -X * (Finset.Icc 1 n).prod lapPi := by
  have h := lapPencil_iterates n 0
  simp only [Nat.add_zero, lapP_zero, lapQ_zero] at h
  rw [lapP_prod n] at h
  convert h using 1
  congr 1
  apply Matrix.ext
  intro i j
  dsimp only
  simp_rw [← treeAdjacency_eq_sum]
  by_cases hij : i = j
  · subst j
    simp [lapPencil, treeLaplacian, treeDegree, treeMatrix, treeAdjacency_diag, sub_eq_add_neg, add_comm]
  · simp [lapPencil, treeLaplacian, treeMatrix, hij]
