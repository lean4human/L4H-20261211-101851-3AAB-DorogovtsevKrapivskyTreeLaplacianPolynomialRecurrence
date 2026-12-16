import Mathlib

open Matrix

def treeAdjacency : ℕ → ℕ → ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℤ)
    (fun _ _ => 0)
    (fun k previous u v =>
      if u < 2 ^ k ∧ v < 2 ^ k then previous u v
      else if (u < 2 ^ k ∧ v = 2 ^ k + u) ∨
          (v < 2 ^ k ∧ u = 2 ^ k + v) then 1
      else 0)

def treeMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ :=
  fun i j => treeAdjacency n i.val j.val

def treeLayers (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ]; omega))

theorem treeMatrix_blocks (n : ℕ) :
    (treeMatrix (n + 1)).submatrix (treeLayers n) (treeLayers n) =
      fromBlocks (treeMatrix n) 1 1 0 := by
  ext (u | u) (v | v)
  · change (if u.val < 2 ^ n ∧ v.val < 2 ^ n then treeAdjacency n u.val v.val else _) = _
    rw [if_pos ⟨u.isLt, v.isLt⟩]
    rfl
  · change (if u.val < 2 ^ n ∧ 2 ^ n + v.val < 2 ^ n then _ else
      if (u.val < 2 ^ n ∧ 2 ^ n + v.val = 2 ^ n + u.val) ∨
        (2 ^ n + v.val < 2 ^ n ∧ u.val = 2 ^ n + (2 ^ n + v.val)) then 1 else 0) =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) u v
    simp [u.isLt, show ¬ 2 ^ n + v.val < 2 ^ n by omega, Matrix.one_apply, Fin.ext_iff, eq_comm]
  · change (if 2 ^ n + u.val < 2 ^ n ∧ v.val < 2 ^ n then _ else
      if (2 ^ n + u.val < 2 ^ n ∧ v.val = 2 ^ n + (2 ^ n + u.val)) ∨
        (v.val < 2 ^ n ∧ 2 ^ n + u.val = 2 ^ n + v.val) then 1 else 0) =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) u v
    simp [v.isLt, show ¬ 2 ^ n + u.val < 2 ^ n by omega, Matrix.one_apply, Fin.ext_iff]
  · change (if 2 ^ n + u.val < 2 ^ n ∧ 2 ^ n + v.val < 2 ^ n then _ else
      if (2 ^ n + u.val < 2 ^ n ∧ _) ∨ (2 ^ n + v.val < 2 ^ n ∧ _)
        then 1 else 0) = 0
    simp [show ¬ 2 ^ n + u.val < 2 ^ n by omega, show ¬ 2 ^ n + v.val < 2 ^ n by omega]
