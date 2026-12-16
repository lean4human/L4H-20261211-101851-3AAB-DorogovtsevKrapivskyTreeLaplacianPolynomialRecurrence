import TreeBlocks

open Matrix Polynomial

theorem treeAdjacency_diag (n u : ℕ) : treeAdjacency n u u = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if u < 2 ^ n ∧ u < 2 ^ n then treeAdjacency n u u
      else if (u < 2 ^ n ∧ u = 2 ^ n + u) ∨ (u < 2 ^ n ∧ u = 2 ^ n + u)
        then 1 else 0) = 0
    simp [ih]

def treeDegree (n : ℕ) (u : Fin (2 ^ n)) : ℤ :=
  ∑ v, treeMatrix n u v

def treeLaplacian (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ :=
  Matrix.diagonal (treeDegree n) - treeMatrix n

private theorem sum_layers (n : ℕ) (f : Fin (2 ^ (n+1)) → ℤ) :
    ∑ v, f v = (∑ v, f (treeLayers n (Sum.inl v))) + (∑ v, f (treeLayers n (Sum.inr v))) := by
  rw [← (treeLayers n).sum_comp f, Fintype.sum_sum_type]

theorem treeDegree_left (n : ℕ) (u : Fin (2 ^ n)) :
    treeDegree (n + 1) (treeLayers n (Sum.inl u)) = treeDegree n u + 1 := by
  unfold treeDegree
  rw [sum_layers]
  have h := treeMatrix_blocks n
  have he (v : Fin (2 ^ n) ⊕ Fin (2 ^ n)) :=
    congrArg (fun M : Matrix (Fin (2 ^ n) ⊕ Fin (2 ^ n)) (Fin (2 ^ n) ⊕ Fin (2 ^ n)) ℤ =>
      M (Sum.inl u) v) h
  simp_rw [show ∀ v, treeMatrix (n + 1) (treeLayers n (Sum.inl u)) (treeLayers n v) =
      fromBlocks (treeMatrix n) 1 1 0 (Sum.inl u) v from he]
  simp [Matrix.one_apply]

theorem treeDegree_right (n : ℕ) (u : Fin (2 ^ n)) :
    treeDegree (n + 1) (treeLayers n (Sum.inr u)) = 1 := by
  unfold treeDegree
  rw [sum_layers]
  have h := treeMatrix_blocks n
  have he (v : Fin (2 ^ n) ⊕ Fin (2 ^ n)) :=
    congrArg (fun M : Matrix (Fin (2 ^ n) ⊕ Fin (2 ^ n)) (Fin (2 ^ n) ⊕ Fin (2 ^ n)) ℤ =>
      M (Sum.inr u) v) h
  simp_rw [show ∀ v, treeMatrix (n + 1) (treeLayers n (Sum.inr u)) (treeLayers n v) =
      fromBlocks (treeMatrix n) 1 1 0 (Sum.inr u) v from he]
  simp [Matrix.one_apply]

theorem laplacian_blocks (n : ℕ) :
    (treeLaplacian (n + 1)).submatrix (treeLayers n) (treeLayers n) =
      fromBlocks (treeLaplacian n + 1) (-1) (-1) 1 := by
  have hdiag : (Matrix.diagonal (treeDegree (n + 1))).submatrix (treeLayers n) (treeLayers n) =
      fromBlocks (Matrix.diagonal (treeDegree n) + 1) 0 0 1 := by
    ext (a | a) (b | b) <;>
      by_cases hab : a = b <;>
      simp [(treeLayers n).injective.eq_iff, hab,
        treeDegree_left, treeDegree_right]
  change (Matrix.diagonal (treeDegree (n + 1))).submatrix (treeLayers n) (treeLayers n) -
    (treeMatrix (n + 1)).submatrix (treeLayers n) (treeLayers n) = _
  rw [hdiag, treeMatrix_blocks]
  ext (a | a) (b | b) <;> simp [treeLaplacian]
  ring

theorem lap_block_det {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (p q : R) (hpq : p + q ≠ 0) :
    (fromBlocks ((p + q) • (1 : Matrix ι ι R) + q • A) (-(q • (1 : Matrix ι ι R)))
      (-(q • (1 : Matrix ι ι R))) ((p + q) • (1 : Matrix ι ι R))).det =
      ((p * (p + 2*q)) • (1 : Matrix ι ι R) + (q*(p+q)) • A).det := by
  let I : Matrix ι ι R := 1
  let s := p + q
  let U := fromBlocks (s • I) (q • I) 0 I
  let B := fromBlocks (s • I + q • A) (-(q • I)) (-(q • I)) (s • I)
  let K := (p * (p + 2*q)) • I + (q*s) • A
  change B.det = K.det
  have hmul : U * B = fromBlocks K 0 (-(q • I)) (s • I) := by
    simp only [U, B, fromBlocks_multiply, I, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_neg, smul_zero, zero_add,
      add_zero, smul_smul, K]
    have hs : s * s = p * (p + 2 * q) + q * q := by dsimp [s]; ring
    have hc : s * q = q * s := mul_comm _ _
    rw [hc, neg_add_cancel, hs, add_smul]
    abel_nf
  have hd := congrArg Matrix.det hmul
  change (U * B).det = (fromBlocks K 0 (-(q • I)) (s • I)).det at hd
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂] at hd
  have hu : U.det = s ^ Fintype.card ι := by simp [U, I]
  rw [hu, show (s • I).det = s ^ Fintype.card ι by simp [I], mul_comm K.det] at hd
  exact mul_left_cancel₀ (pow_ne_zero _ hpq) hd
