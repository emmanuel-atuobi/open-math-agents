import OMAReductions.R_oeis_a059928_R1

/-!
# Step `oeis-a059928.R1.H1`

Prove that every periodic-point count `a(n) = |det(A^n - 1)|` of Lehmer's
degree-10 companion matrix is a perfect square.
-/

namespace OMA.Proof_oeis_a059928_R1_H1

open OMA.S_oeis_a059928 Matrix Polynomial

private def B10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def U10 : Matrix (Fin 10) (Fin 10) ℤ := A + B10

private def P2 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, -1, 3, -3, 10, 0, 1, -1, 4, -4;
     0, 1, 1, 3, 5, 1, 0, 2, 1, 6;
     0, 1, 1, 4, 5, 0, 1, 1, 3, 5;
     0, 1, 0, 5, 1, 0, 0, 2, 0, 9;
     0, 1, 0, 4, 1, 0, 0, 1, 1, 5;
     0, 1, 0, 3, 0, 0, 0, 1, 0, 5;
     0, 1, -1, 3, -4, 0, 0, 1, -1, 4;
     0, 0, -1, 0, -4, 0, 0, 0, -1, 0;
     0, -1, 0, -3, -1, 0, 0, -1, 0, -4;
     0, -1, 1, -4, 4, 0, 0, -1, 1, -5]

private def Q2 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, -1, 0, 1, 0, -1, 3, -2, 0;
     0, 0, 0, -1, 0, 2, 0, 1, -1, 1;
     0, 0, 0, 0, -1, 0, 3, -5, 3, -1;
     0, 0, 0, 0, 0, -1, 0, -1, 0, -1;
     0, 0, 0, 0, 0, 0, -1, 1, -1, 0;
     0, 1, 0, -1, 0, 1, -3, 2, 0, -2;
     0, 0, 1, 0, -2, 0, -1, 1, -1, -1;
     0, 0, 0, 1, 0, -3, 5, -3, 1, 2;
     0, 0, 0, 0, 1, 0, 1, 0, 1, 1;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0]

private def B5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, -3;
     1, 0, 0, 0, -4;
     0, 1, 0, 0, 5;
     0, 0, 1, 0, 5;
     0, 0, 0, 1, -1]

private def fin5Equiv : Fin 5 ⊕ Fin 5 ≃ Fin 10 where
  toFun := fun x => match x with
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨i.val + 5, by omega⟩
  invFun := fun k =>
    if h : k.val < 5 then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - 5, by omega⟩
  left_inv := by
    rintro (i | i)
    · simp [i.isLt]
    · have h : ¬ i.val + 5 < 5 := by omega
      simp [h]
  right_inv := by
    intro k
    by_cases h : k.val < 5
    · simp [h]
    · simp [h]; ext; simp; omega

private def diag10 (M : Matrix (Fin 5) (Fin 5) ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.reindex fin5Equiv fin5Equiv (Matrix.fromBlocks M 0 0 M)

private lemma diag10_one : diag10 1 = 1 := by
  ext i j
  simp [diag10, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma diag10_add (X Y : Matrix (Fin 5) (Fin 5) ℤ) :
    diag10 (X + Y) = diag10 X + diag10 Y := by
  ext i j
  rcases h1 : fin5Equiv.symm i with i1 | i1 <;>
    rcases h2 : fin5Equiv.symm j with j1 | j1 <;>
    simp [diag10, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]

private lemma diag10_sub (X Y : Matrix (Fin 5) (Fin 5) ℤ) :
    diag10 (X - Y) = diag10 X - diag10 Y := by
  ext i j
  rcases h1 : fin5Equiv.symm i with i1 | i1 <;>
    rcases h2 : fin5Equiv.symm j with j1 | j1 <;>
    simp [diag10, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]

private lemma diag10_smul (r : ℤ) (X : Matrix (Fin 5) (Fin 5) ℤ) :
    diag10 (r • X) = r • diag10 X := by
  ext i j
  rcases h1 : fin5Equiv.symm i with i1 | i1 <;>
    rcases h2 : fin5Equiv.symm j with j1 | j1 <;>
    simp only [diag10, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, smul_zero, h1, h2]

private lemma diag10_mul (X Y : Matrix (Fin 5) (Fin 5) ℤ) :
    diag10 (X * Y) = diag10 X * diag10 Y := by
  have hfb : Matrix.fromBlocks (X * Y) (0 : Matrix (Fin 5) (Fin 5) ℤ) 0 (X * Y) =
      Matrix.fromBlocks X 0 0 X * Matrix.fromBlocks Y 0 0 Y := by
    rw [Matrix.fromBlocks_multiply]
    simp
  unfold diag10
  rw [hfb]
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul (Matrix.fromBlocks X 0 0 X) (Matrix.fromBlocks Y 0 0 Y)
    fin5Equiv.symm fin5Equiv.symm fin5Equiv.symm fin5Equiv.symm.bijective).symm

private lemma diag10_det (M : Matrix (Fin 5) (Fin 5) ℤ) :
    (diag10 M).det = M.det * M.det := by
  unfold diag10
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

private lemma A_mul_B10 : A * B10 = 1 := by decide
private lemma B10_mul_A : B10 * A = 1 := by decide
private lemma P2_mul_Q2 : P2 * Q2 = 1 := by decide
private lemma Q2_mul_P2 : Q2 * P2 = 1 := by decide

private lemma det_eq_one_of_unit_lu {n : ℕ} (M U0 R L U : Matrix (Fin n) (Fin n) ℤ)
    (hU0 : U0.IsUpperTriangular) (hdU0 : ∀ i, U0 i i = 1)
    (hR : R.IsUpperTriangular) (hdR : ∀ i, R i i = 1)
    (hL : L.IsLowerTriangular) (hdL : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) (hdU : ∀ i, U i i = 1)
    (heq : U0 * M * R = L * U) : M.det = 1 := by
  have hd := congrArg Matrix.det heq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_of_isUpperTriangular hU0, Matrix.det_of_isUpperTriangular hR,
    Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU] at hd
  simp [hdU0, hdR, hdL, hdU] at hd
  exact hd

private def U0_A : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if i = j ∨ j.val = i.val + 1 then 1 else 0

private def R_A : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if j.val = 9 then (![1, 0, -1, -1, -1, -1, -1, 0, 1, 0] : Fin 10 → ℤ) i
    else 0

private def L_A : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if i = j ∨ i.val = j.val + 1 then 1 else 0

private def U_A : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if j.val = 9 then (if i.val % 2 = 0 then -1 else 1)
    else 0

private lemma det_A : A.det = 1 :=
  det_eq_one_of_unit_lu A U0_A R_A L_A U_A
    (by intro i j hij; change j.val < i.val at hij; simp [U0_A, Fin.ext_iff]; omega)
    (by intro i; simp [U0_A])
    (by intro i j hij; change j.val < i.val at hij; have := i.isLt; simp [R_A, Fin.ext_iff]; omega)
    (by intro i; simp [R_A])
    (by intro i j hij; change i.val < j.val at hij; simp [L_A, Fin.ext_iff]; omega)
    (by intro i; simp [L_A])
    (by intro i j hij; change j.val < i.val at hij; have := i.isLt; simp [U_A, Fin.ext_iff]; omega)
    (by intro i; simp [U_A])
    (by decide)

private lemma det_P2_Q2 : P2.det * Q2.det = 1 := by
  rw [← Matrix.det_mul, P2_mul_Q2, Matrix.det_one]

private lemma Q2_U10_P2 : Q2 * U10 * P2 = diag10 B5 := by decide

private def U0_B5m2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 3, 6, 12, 24; 0, 1, 3, 6, 12; 0, 0, 1, 3, 6; 0, 0, 0, 1, 3; 0, 0, 0, 0, 1]
private def R_B5m2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, -2; 0, 1, 0, 0, -3; 0, 0, 1, 0, 1; 0, 0, 0, 1, 3; 0, 0, 0, 0, 1]
private def L_B5m2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 1]
private def U_B5m2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 1; 0, 1, 0, 0, -1; 0, 0, 1, 0, 1; 0, 0, 0, 1, -1; 0, 0, 0, 0, 1]

private lemma det_B5_sub_two : (B5 - (1 + 1)).det = 1 :=
  det_eq_one_of_unit_lu (B5 - (1 + 1)) U0_B5m2 R_B5m2 L_B5m2 U_B5m2
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private def U0_B5p2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, -1, 2, -4, 8; 0, 1, -1, 2, -4; 0, 0, 1, -1, 2; 0, 0, 0, 1, -1; 0, 0, 0, 0, 1]
private def R_B5p2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 2; 0, 1, 0, 0, 1; 0, 0, 1, 0, -3; 0, 0, 0, 1, -1; 0, 0, 0, 0, 1]
private def L_B5p2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 1]
private def U_B5p2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 1; 0, 1, 0, 0, -1; 0, 0, 1, 0, 1; 0, 0, 0, 1, -1; 0, 0, 0, 0, 1]

private lemma det_B5_add_two : (B5 + (1 + 1)).det = 1 :=
  det_eq_one_of_unit_lu (B5 + (1 + 1)) U0_B5p2 R_B5p2 L_B5p2 U_B5p2
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private noncomputable def pC : ℕ → Polynomial ℤ
  | 0 => 1 + 1
  | 1 => X
  | n + 2 => X * pC (n + 1) - pC n

private noncomputable def pS : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => X * pS (k + 1) - pS k

private noncomputable def pW : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X + 1
  | k + 2 => X * pW (k + 1) - pW k

private lemma pow_add_pow_eq_aeval_pC : ∀ n : ℕ, A ^ n + B10 ^ n = aeval U10 (pC n)
  | 0 => by simp [pC]
  | 1 => by simp [pC, U10]
  | n + 2 => by
      have ih1 := pow_add_pow_eq_aeval_pC (n + 1)
      have ih0 := pow_add_pow_eq_aeval_pC n
      have hrec : aeval U10 (pC (n + 2)) = U10 * aeval U10 (pC (n + 1)) - aeval U10 (pC n) := by
        show aeval U10 (X * pC (n + 1) - pC n) = _
        simp
      rw [hrec, ← ih1, ← ih0]
      dsimp [U10]
      have hABn : A * B10 ^ (n + 1) = B10 ^ n := by
        rw [pow_succ', ← mul_assoc, A_mul_B10, one_mul]
      have hBAn : B10 * A ^ (n + 1) = A ^ n := by
        rw [pow_succ', ← mul_assoc, B10_mul_A, one_mul]
      calc A ^ (n + 2) + B10 ^ (n + 2)
          = A * A ^ (n + 1) + B10 * B10 ^ (n + 1) + (B10 ^ n + A ^ n) - (A ^ n + B10 ^ n) := by
              simp [pow_succ']; abel
        _ = (A + B10) * (A ^ (n + 1) + B10 ^ (n + 1)) - (A ^ n + B10 ^ n) := by
              rw [add_mul, mul_add, mul_add, hABn, hBAn]; abel

private def conjdiagHom : Matrix (Fin 5) (Fin 5) ℤ →ₐ[ℤ] Matrix (Fin 10) (Fin 10) ℤ where
  toFun M := P2 * diag10 M * Q2
  map_one' := by rw [diag10_one, mul_one, P2_mul_Q2]
  map_mul' X Y := by
    rw [diag10_mul]
    calc P2 * (diag10 X * diag10 Y) * Q2
        = P2 * diag10 X * (Q2 * P2) * diag10 Y * Q2 := by rw [Q2_mul_P2]; noncomm_ring
      _ = (P2 * diag10 X * Q2) * (P2 * diag10 Y * Q2) := by noncomm_ring
  map_zero' := by
    have hz : diag10 0 = 0 := by simpa using diag10_sub 0 0
    rw [hz, mul_zero, zero_mul]
  map_add' X Y := by rw [diag10_add, mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, diag10_smul, diag10_one,
      mul_smul_comm, smul_mul_assoc, mul_one, P2_mul_Q2, ← Algebra.algebraMap_eq_smul_one]

private lemma conjdiagHom_B5 : conjdiagHom B5 = U10 := by
  dsimp [conjdiagHom]
  rw [← Q2_U10_P2]
  calc P2 * (Q2 * U10 * P2) * Q2
      = (P2 * Q2) * U10 * (P2 * Q2) := by noncomm_ring
    _ = U10 := by rw [P2_mul_Q2, one_mul, mul_one]

private lemma aeval_U10_eq_conj (P : Polynomial ℤ) :
    aeval U10 P = conjdiagHom (aeval B5 P) := by
  rw [← conjdiagHom_B5, Polynomial.aeval_algHom_apply]

private lemma det_aeval_U10 (P : Polynomial ℤ) :
    (aeval U10 P).det = (aeval B5 P).det ^ 2 := by
  rw [aeval_U10_eq_conj]
  dsimp [conjdiagHom]
  rw [Matrix.det_mul, Matrix.det_mul, diag10_det]
  have h1 : P2.det * ((aeval B5 P).det * (aeval B5 P).det) * Q2.det =
      (aeval B5 P).det ^ 2 * (P2.det * Q2.det) := by ring
  rw [h1, det_P2_Q2, mul_one]

private lemma det_An_sub_one_sq (n : ℕ) :
    (A ^ n - 1).det ^ 2 = (aeval B5 ((1 + 1) - pC n)).det ^ 2 := by
  have hAnBn : A ^ n * B10 ^ n = 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
        calc A ^ (k + 1) * B10 ^ (k + 1)
            = A ^ k * (A * B10) * B10 ^ k := by rw [pow_succ, pow_succ']; noncomm_ring
          _ = A ^ k * B10 ^ k := by rw [A_mul_B10, mul_one]
          _ = 1 := ih
  have hprod : (A ^ n - 1) * (B10 ^ n - 1) = aeval U10 ((1 + 1) - pC n) := by
    rw [map_sub, map_add, map_one, ← pow_add_pow_eq_aeval_pC]
    calc (A ^ n - 1) * (B10 ^ n - 1)
        = A ^ n * B10 ^ n - A ^ n - B10 ^ n + 1 := by noncomm_ring
      _ = (1 + 1) - (A ^ n + B10 ^ n) := by rw [hAnBn]; abel
  have hrel : A ^ n * (B10 ^ n - 1) = -(A ^ n - 1) := by
    calc A ^ n * (B10 ^ n - 1)
        = A ^ n * B10 ^ n - A ^ n := by noncomm_ring
      _ = 1 - A ^ n := by rw [hAnBn]
      _ = -(A ^ n - 1) := by abel
  have hdet_eq : (B10 ^ n - 1).det = (A ^ n - 1).det := by
    have hd := congrArg Matrix.det hrel
    rw [Matrix.det_mul, Matrix.det_pow, det_A, one_pow, one_mul,
      Matrix.det_neg, Fintype.card_fin] at hd
    simpa using hd
  calc (A ^ n - 1).det ^ 2
      = (A ^ n - 1).det * (B10 ^ n - 1).det := by rw [hdet_eq, sq]
    _ = ((A ^ n - 1) * (B10 ^ n - 1)).det := (Matrix.det_mul _ _).symm
    _ = (aeval U10 ((1 + 1) - pC n)).det := by rw [hprod]
    _ = (aeval B5 ((1 + 1) - pC n)).det ^ 2 := det_aeval_U10 ((1 + 1) - pC n)

private lemma pC_step (n : ℕ) : pC (n + 2) = X * pC (n + 1) - pC n := rfl
private lemma pS_step (n : ℕ) : pS (n + 2) = X * pS (n + 1) - pS n := rfl
private lemma pW_step (n : ℕ) : pW (n + 2) = X * pW (n + 1) - pW n := rfl

private lemma pC_eq_pS : ∀ n : ℕ, pC (n + 1) = X * pS (n + 1) - 2 * pS n
  | 0 => by simp [pC, pS]
  | 1 => by simp [pC, pS]; ring
  | n + 2 => by
      have ih1 := pC_eq_pS (n + 1)
      have ih0 := pC_eq_pS n
      have hc := pC_step (n + 1)
      have hs := pS_step (n + 1)
      have hs' := pS_step n
      linear_combination hc + X * ih1 - ih0 - X * hs + 2 * hs'

private lemma pS_shift : ∀ m : ℕ, ∀ n : ℕ,
    pS (m + n + 1) = pS (m + 1) * pS (n + 1) - pS m * pS n
  | 0, n => by simp [pS]
  | 1, n => by
      have h1 : 1 + n + 1 = n + 2 := by omega
      rw [h1, pS_step n]
      simp [pS]
  | m + 2, n => by
      have ih1 := pS_shift (m + 1) n
      have ih0 := pS_shift m n
      have hidx1 : m + 2 + n + 1 = (m + n + 1) + 2 := by omega
      have hidx2 : m + 1 + n + 1 = (m + n + 1) + 1 := by omega
      have em2 : pS (m + 1 + 1) = pS (m + 2) := rfl
      rw [hidx1, pS_step (m + n + 1), ← hidx2, ih1, ih0, em2]
      have hm := pS_step (m + 1)
      have hm0 := pS_step m
      linear_combination -pS (n + 1) * hm + pS n * hm0

private lemma pS_turan : ∀ k : ℕ, pS (k + 1) ^ 2 - pS (k + 2) * pS k = 1
  | 0 => by simp [pS]
  | k + 1 => by
      have ih := pS_turan k
      have h3 : pS ((k + 1) + 2) = X * pS ((k + 1) + 1) - pS (k + 1) := rfl
      have h2 : pS (k + 2) = X * pS (k + 1) - pS k := rfl
      have e2 : pS ((k + 1) + 1) = pS (k + 2) := rfl
      rw [h3, e2]
      linear_combination ih + pS (k + 2) * h2

private lemma pW_eq_pS : ∀ k : ℕ, pW k = pS (k + 1) + pS k
  | 0 => by simp [pW, pS]
  | 1 => by simp [pW, pS]
  | k + 2 => by
      have ih1 := pW_eq_pS (k + 1)
      have ih0 := pW_eq_pS k
      rw [pW_step k, ih1, ih0, pS_step (k + 1), pS_step k]
      ring

private lemma two_sub_pC_even (k : ℕ) :
    (1 + 1) - pC (2 * (k + 1)) = ((1 + 1) ^ 2 - X ^ 2) * pS (k + 1) ^ 2 := by
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, pC_eq_pS (2 * k + 1)]
  have hs1 : pS (2 * k + 2) = pS (k + 2) * pS (k + 1) - pS (k + 1) * pS k := by
    have := pS_shift (k + 1) k
    have hk : (k + 1) + k + 1 = 2 * k + 2 := by omega
    rwa [hk] at this
  have hs0 : pS (2 * k + 1) = pS (k + 1) ^ 2 - pS k ^ 2 := by
    have := pS_shift k k
    have hk : k + k + 1 = 2 * k + 1 := by omega
    rw [hk] at this
    linear_combination this
  have hrec := pS_step k
  have htur := pS_turan k
  have e22 : pS (2 * k + 1 + 1) = pS (2 * k + 2) := rfl
  rw [e22, hs1, hs0]
  linear_combination -2 * htur - X * pS (k + 1) * hrec - 2 * pS k * hrec

private lemma two_sub_pC_odd : ∀ k : ℕ,
    (1 + 1) - pC (2 * k + 1) = ((1 + 1) - X) * pW k ^ 2
  | 0 => by simp [pC, pW]
  | k + 1 => by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [h1, pC_eq_pS (2 * k + 2), pW_eq_pS (k + 1)]
      have hs2 : pS (2 * k + 3) = pS (k + 2) ^ 2 - pS (k + 1) ^ 2 := by
        have := pS_shift (k + 1) (k + 1)
        have hk : (k + 1) + (k + 1) + 1 = 2 * k + 3 := by omega
        rw [hk] at this
        linear_combination this
      have hs1 : pS (2 * k + 2) = pS (k + 2) * pS (k + 1) - pS (k + 1) * pS k := by
        have := pS_shift (k + 1) k
        have hk : (k + 1) + k + 1 = 2 * k + 2 := by omega
        rwa [hk] at this
      have hrec := pS_step k
      have htur := pS_turan k
      have e23 : pS (2 * k + 2 + 1) = pS (2 * k + 3) := rfl
      have ek3 : pS (k + 1 + 1) = pS (k + 2) := rfl
      rw [e23, ek3, hs2, hs1]
      linear_combination -2 * htur - 2 * pS (k + 2) * hrec - 2 * pS (k + 1) * hrec

private lemma det_aeval_B5_two_sub_pC (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : ℤ, |(aeval B5 ((1 + 1) - pC n)).det| = r ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [two_sub_pC_even m, map_mul, map_pow, Matrix.det_mul, Matrix.det_pow]
    have h4 : aeval B5 ((1 + 1) ^ 2 - X ^ 2 : Polynomial ℤ) =
        -(B5 - (1 + 1)) * (B5 + (1 + 1)) := by
      simp only [map_sub, map_pow, map_add, map_one, aeval_X]
      noncomm_ring
    have hd4 : (aeval B5 ((1 + 1) ^ 2 - X ^ 2 : Polynomial ℤ)).det = -1 := by
      rw [h4, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin,
        det_B5_sub_two, det_B5_add_two]
      norm_num
    rw [hd4]
    refine ⟨(aeval B5 (pS (m + 1))).det, ?_⟩
    rw [neg_one_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  · rw [two_sub_pC_odd k, map_mul, map_pow, Matrix.det_mul, Matrix.det_pow]
    have h2 : aeval B5 ((1 + 1) - X : Polynomial ℤ) = -(B5 - (1 + 1)) := by
      simp only [map_sub, map_add, map_one, aeval_X]
      abel
    have hd2 : (aeval B5 ((1 + 1) - X : Polynomial ℤ)).det = -1 := by
      rw [h2, Matrix.det_neg, Fintype.card_fin, det_B5_sub_two]
      norm_num
    rw [hd2]
    refine ⟨(aeval B5 (pW k)).det, ?_⟩
    rw [neg_one_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]

end OMA.Proof_oeis_a059928_R1_H1

open OMA.Proof_oeis_a059928_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a059928_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a059928.a
  have hsq := det_An_sub_one_sq n
  have habs : |(OMA.S_oeis_a059928.A ^ n - 1).det| =
      |(Polynomial.aeval B5 ((1 + 1) - pC n)).det| := by
    have hmul : ((OMA.S_oeis_a059928.A ^ n - 1).det - (Polynomial.aeval B5 ((1 + 1) - pC n)).det) *
        ((OMA.S_oeis_a059928.A ^ n - 1).det + (Polynomial.aeval B5 ((1 + 1) - pC n)).det) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hmul with h | h
    · rw [sub_eq_zero.mp h]
    · rw [eq_neg_of_add_eq_zero_left h, abs_neg]
  obtain ⟨r, hr⟩ := det_aeval_B5_two_sub_pC n hn
  refine ⟨r.natAbs, ?_⟩
  have h1 : ((OMA.S_oeis_a059928.A ^ n - 1).det.natAbs : ℤ) =
      ((r.natAbs * r.natAbs : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, habs, hr, Nat.cast_mul, Int.natCast_natAbs]
    simpa only [sq] using (sq_abs r).symm
  exact Int.ofNat.inj h1
