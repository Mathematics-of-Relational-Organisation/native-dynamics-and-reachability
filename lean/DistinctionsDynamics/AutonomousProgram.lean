import DistinctionsCore.Act
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! # Exact components of finite autonomous programme compilation

The results below prove finite Fourier identities, matrix-isometry facts and
their state/own-reading consequences. The full unequal-room construction and
its logarithmic spectral identification are not hidden in these definitions.
They remain separate obligations until supplied as explicit proved objects.
-/

namespace DistinctionsDynamics.AutonomousProgram

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder

section Fourier

variable {N : ℕ} [NeZero N]

/-- Exact finite Fourier character orthogonality, including N=1. -/
theorem character_orthogonality (j k : ZMod N) :
    ∑ l : ZMod N, star (ZMod.stdAddChar (l*j)) * ZMod.stdAddChar (l*k) =
      if j = k then (N : ℂ) else 0 := by
  simp_rw [Complex.star_def, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, show ∀ l : ZMod N, -(l*j) + l*k = l*(k-j) by
      intro l; ring]
  rw [AddChar.sum_mulShift (k-j) (ZMod.isPrimitive_stdAddChar N)]
  simp only [ZMod.card, sub_eq_zero]
  split_ifs with h h' <;> simp_all

/-- The unnormalised positive-phase Fourier matrix. -/
noncomputable def rawFourier (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun l j => ZMod.stdAddChar (l*j)

theorem rawFourier_gram :
    (rawFourier N)ᴴ * rawFourier N = (N : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  ext j k
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, rawFourier,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using
    (character_orthogonality (N := N) j k)

noncomputable def fourierNormalizer (N : ℕ) : ℂ :=
  (Real.sqrt (N : ℝ) : ℂ)⁻¹

theorem fourierNormalizer_identity :
    star (fourierNormalizer N) * fourierNormalizer N * (N : ℂ) = 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hN)
  have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hN)
  have hc : star (fourierNormalizer N) = fourierNormalizer N := by
    simp [fourierNormalizer]
  rw [hc, fourierNormalizer, ← hsq]
  field_simp

theorem fourierNormalizer_normSquare :
    fourierNormalizer N * star (fourierNormalizer N) = (N : ℂ)⁻¹ := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← one_div]
  apply (eq_div_iff hn).mpr
  simpa [mul_comm] using (fourierNormalizer_identity (N := N))

noncomputable def fourierMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fourierNormalizer N • rawFourier N

theorem fourierMatrix_gram :
    (fourierMatrix N)ᴴ * fourierMatrix N = 1 := by
  simp only [fourierMatrix, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, rawFourier_gram, smul_smul]
  have hn := fourierNormalizer_identity (N := N)
  convert congrArg (fun z : ℂ => z • (1 : Matrix (ZMod N) (ZMod N) ℂ)) hn using 1 <;>
    simp [mul_comm, mul_left_comm]

/-- A negative Fourier phase advances the reconstructed position by one.
This is the coefficient identity behind the compiler's sampled cyclic shift. -/
theorem character_shift_sum (position target : ZMod N) :
    ∑ j : ZMod N,
      ZMod.stdAddChar (-j) * ZMod.stdAddChar (target*j) *
        star (ZMod.stdAddChar (position*j)) =
      if target = position + 1 then (N : ℂ) else 0 := by
  simp_rw [Complex.star_def, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  have hterm (j : ZMod N) : -j + target*j + -(position*j) =
      j*(target-position-1) := by ring
  simp_rw [hterm]
  rw [AddChar.sum_mulShift (target-position-1) (ZMod.isPrimitive_stdAddChar N)]
  have hz : target-position-1 = 0 ↔ target = position+1 := by constructor <;> intro h <;> linear_combination h
  simp only [ZMod.card, hz]
  split_ifs <;> simp

/-- The actual normalized Fourier matrix conjugates negative character
phases to the cyclic clock shift; no spectral equality is assumed. -/
theorem fourier_diagonal_shift :
    fourierMatrix N * Matrix.diagonal (fun j : ZMod N => ZMod.stdAddChar (-j)) *
      (fourierMatrix N)ᴴ =
      (fun target position : ZMod N => if target = position + 1 then 1 else 0) := by
  ext target position
  change (∑ j : ZMod N,
      (fourierMatrix N * Matrix.diagonal (fun j : ZMod N => ZMod.stdAddChar (-j))) target j *
        star (fourierMatrix N position j)) = _
  simp only [Matrix.mul_diagonal]
  calc
    (∑ j : ZMod N, fourierMatrix N target j * ZMod.stdAddChar (-j) *
        star (fourierMatrix N position j)) =
      (star (fourierNormalizer N) * fourierNormalizer N) *
        ∑ j : ZMod N, ZMod.stdAddChar (-j) * ZMod.stdAddChar (target*j) *
          star (ZMod.stdAddChar (position*j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [fourierMatrix, Matrix.smul_apply, rawFourier, smul_eq_mul, star_mul]
      ring
    _ = if target = position+1 then 1 else 0 := by
      rw [character_shift_sum]
      by_cases h : target = position+1
      · simp only [h, ite_true]
        exact fourierNormalizer_identity
      · simp [h]

end Fourier

section Isometries

variable {I E D : Type*} [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]

/-- Linear mixing of a family of rectangular matrix embeddings. -/
def mix (C : Matrix I I ℂ) (U : I → Matrix E D ℂ) (j : I) : Matrix E D ℂ :=
  ∑ l, C l j • U l

omit [DecidableEq E] [Fintype D] in
/-- Mixing transfers the coefficient Gram matrix to the data identity. -/
theorem mixed_gram (C : Matrix I I ℂ) (U : I → Matrix E D ℂ)
    (hU : ∀ j k, (U j)ᴴ * U k = if j = k then 1 else 0) (j k : I) :
    (mix C U j)ᴴ * mix C U k = ((Cᴴ * C) j k) • (1 : Matrix D D ℂ) := by
  simp only [mix, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hU]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

omit [DecidableEq E] [Fintype D] in
theorem unitary_mixing_orthogonal (C : Matrix I I ℂ)
    (hC : Cᴴ * C = 1) (U : I → Matrix E D ℂ)
    (hU : ∀ j k, (U j)ᴴ * U k = if j = k then 1 else 0) (j k : I) :
    (mix C U j)ᴴ * mix C U k = if j = k then 1 else 0 := by
  rw [mixed_gram C U hU, hC]
  by_cases h : j = k <;> simp [Matrix.one_apply, h]

omit [DecidableEq E] [Fintype D] in
/-- A mixed room's overlap with an original embedding is the conjugate
Fourier/mixing coefficient, derived from the orthogonality relations. -/
theorem mixed_overlap (C : Matrix I I ℂ) (U : I → Matrix E D ℂ)
    (hU : ∀ j k, (U j)ᴴ * U k = if j = k then 1 else 0) (j k : I) :
    (mix C U j)ᴴ * U k = star (C k j) • (1 : Matrix D D ℂ) := by
  simp only [mix, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.smul_mul, hU]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype I] [DecidableEq E] in
/-- Prefix unitary programming preserves orthogonal clock embeddings. -/
theorem prefix_embeddings_orthogonal (U : I → Matrix E D ℂ)
    (hU : ∀ j k, (U j)ᴴ * U k = if j = k then 1 else 0)
    (P : I → Matrix D D ℂ) (hP : ∀ j, (P j)ᴴ * P j = 1) (j k : I) :
    (U j * P j)ᴴ * (U k * P k) = if j = k then 1 else 0 := by
  rw [Matrix.conjTranspose_mul]
  calc
    (P j)ᴴ * (U j)ᴴ * (U k * P k) =
        (P j)ᴴ * ((U j)ᴴ * U k) * P k := by simp only [Matrix.mul_assoc]
    _ = if j = k then 1 else 0 := by
      rw [hU]
      by_cases h : j = k
      · subst k
        simpa using hP j
      · simp [h]

/-- The cyclic programme step on the represented history subspace. -/
def programStep (next : Equiv.Perm I) (A : I → Matrix E D ℂ) : Matrix E E ℂ :=
  ∑ j, A (next j) * (A j)ᴴ

omit [DecidableEq E] in
theorem programStep_embedding (next : Equiv.Perm I) (A : I → Matrix E D ℂ)
    (hA : ∀ j k, (A j)ᴴ * A k = if j = k then 1 else 0) (j : I) :
    programStep next A * A j = A (next j) := by
  simp only [programStep, Matrix.sum_mul, Matrix.mul_assoc, hA]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, Matrix.mul_one]
  · intro b _ hb
    simp only [ite_eq_right hb, Matrix.mul_zero]
  · simp

/-- Iterating the represented step executes the permutation of programmed
prefix embeddings. This is an exact rectangular matrix identity. -/
theorem programStep_pow_embedding (next : Equiv.Perm I) (A : I → Matrix E D ℂ)
    (hA : ∀ j k, (A j)ᴴ * A k = if j = k then 1 else 0)
    (n : ℕ) (j : I) :
    (programStep next A)^n * A j = A ((next^[n]) j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, programStep_embedding next A hA]
      rw [Function.iterate_succ_apply']

end Isometries

section FourierEmbeddings

variable {N : ℕ} [NeZero N]
  {E D : Type*} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]

omit [DecidableEq E] [Fintype D] in
/-- The compiler's normalized Fourier history embeddings are proved
orthogonal whenever the programmed clock embeddings are orthogonal. -/
theorem fourier_embeddings_orthogonal (A : ZMod N → Matrix E D ℂ)
    (hA : ∀ j k, (A j)ᴴ * A k = if j = k then 1 else 0) (j k : ZMod N) :
    (mix (fourierMatrix N) A j)ᴴ * mix (fourierMatrix N) A k =
      if j = k then 1 else 0 :=
  unitary_mixing_orthogonal (fourierMatrix N) fourierMatrix_gram A hA j k

omit [DecidableEq E] [Fintype D] in
/-- Every Fourier history room has exactly the same overlap with clock zero,
independently of the encoded prefix unitary programme. -/
theorem fourier_initial_overlap (A : ZMod N → Matrix E D ℂ)
    (hA : ∀ j k, (A j)ᴴ * A k = if j = k then 1 else 0) (j : ZMod N) :
    (mix (fourierMatrix N) A j)ᴴ * A 0 =
      fourierNormalizer N • (1 : Matrix D D ℂ) := by
  rw [mixed_overlap (fourierMatrix N) A hA]
  simp [fourierMatrix, rawFourier, fourierNormalizer]

omit [NeZero N] [DecidableEq E] [Fintype D] in
/-- Refining one occupied Fourier group with orthogonal unoccupied padding
spreads its overlap equally across the actual refined rooms. The hypothesis
specifies the old occupied overlap and zero padding overlap, not the result. -/
theorem refined_fourier_overlap {M : ℕ} [NeZero M]
    (B : ZMod M → Matrix E D ℂ) (U : Matrix E D ℂ)
    (hB : ∀ a, (B a)ᴴ * U =
      if a = 0 then fourierNormalizer N • (1 : Matrix D D ℂ) else 0)
    (j : ZMod M) :
    (mix (fourierMatrix M) B j)ᴴ * U =
      (fourierNormalizer N * fourierNormalizer M) • (1 : Matrix D D ℂ) := by
  simp only [mix, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.smul_mul, hB, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [fourierMatrix, rawFourier, fourierNormalizer, smul_smul, mul_comm]

end FourierEmbeddings

section RoomProbabilities

variable {E D : Type*} [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D]

omit [DecidableEq E] in
/-- Constant scalar overlap determines the room reading for every data
matrix, including mixed inputs. This uses the complete ambient trace. -/
theorem room_probability_from_overlap (U V : Matrix E D ℂ)
    (rho : Matrix D D ℂ) (c : ℂ) (h : Vᴴ * U = c • 1) :
    ((U * rho * Uᴴ) * (V * Vᴴ)).trace =
      (c * star c) * rho.trace := by
  have hh : Uᴴ * V = star c • (1 : Matrix D D ℂ) := by
    have he := congrArg Matrix.conjTranspose h
    simpa using he
  calc
    ((U * rho * Uᴴ) * (V * Vᴴ)).trace =
        (Vᴴ * ((U * rho * Uᴴ) * V)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = ((Vᴴ * U) * rho * (Uᴴ * V)).trace := by
      simp only [Matrix.mul_assoc]
    _ = (c * star c) * rho.trace := by
      rw [h, hh]
      simp [Matrix.trace_smul, smul_eq_mul,
        mul_comm, mul_left_comm, mul_assoc]

omit [DecidableEq E] in
theorem normalized_room_probability (U V : Matrix E D ℂ)
    (rho : Matrix D D ℂ) (htrace : rho.trace = 1)
    (c : ℂ) (h : Vᴴ * U = c • 1) :
    ((U * rho * Uᴴ) * (V * Vᴴ)).trace = c * star c := by
  rw [room_probability_from_overlap U V rho c h, htrace, mul_one]

/-- The projection belonging to an isometric room embedding is genuinely
self-adjoint and idempotent on the complete matrix stage. -/
theorem embedding_projection (U : Matrix E D ℂ) (hU : Uᴴ * U = 1) :
    DistinctionsCore.IsProj (U * Uᴴ) := by
  constructor
  · change (U * Uᴴ)ᴴ = U * Uᴴ
    simp
  · calc
      U * Uᴴ * (U * Uᴴ) = U * (Uᴴ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hU, Matrix.mul_one]

/-- A normalized positive data state is carried into a larger complete
stage by a proved isometry, without assuming positivity or trace afterwards. -/
noncomputable def embeddedState (U : Matrix E D ℂ) (hU : Uᴴ * U = 1)
    (rho : DistinctionsCore.State D) : DistinctionsCore.State E where
  M := U * rho.M * Uᴴ
  posSemidef := rho.posSemidef.mul_mul_conjTranspose_same U
  trace_one := by
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, rho.trace_one]

theorem embedded_room_reading (U V : Matrix E D ℂ) (hU : Uᴴ * U = 1)
    (rho : DistinctionsCore.State D) (c : ℂ) (h : Vᴴ * U = c • 1) :
    DistinctionsCore.reading (embeddedState U hU rho) (V * Vᴴ) = c * star c :=
  normalized_room_probability U V rho.M rho.trace_one c h

/-- The compiler's 1/(N M) refined-room probability, for every positive
trace-one data input, follows from both Fourier refinements and the matrix
trace calculation. Ambient room rank does not enter this probability. -/
theorem refined_room_probability {N M : ℕ} [NeZero N] [NeZero M]
    (U : Matrix E D ℂ) (hU : Uᴴ * U = 1)
    (B : ZMod M → Matrix E D ℂ)
    (hB : ∀ a, (B a)ᴴ * U =
      if a = 0 then fourierNormalizer N • (1 : Matrix D D ℂ) else 0)
    (rho : DistinctionsCore.State D) (j : ZMod M) :
    DistinctionsCore.reading (embeddedState U hU rho)
      (mix (fourierMatrix M) B j * (mix (fourierMatrix M) B j)ᴴ) =
        ((N : ℂ) * (M : ℂ))⁻¹ := by
  rw [embedded_room_reading U _ hU rho _ (refined_fourier_overlap B U hB j)]
  calc
    (fourierNormalizer N * fourierNormalizer M) *
        star (fourierNormalizer N * fourierNormalizer M) =
      (fourierNormalizer N * star (fourierNormalizer N)) *
        (fourierNormalizer M * star (fourierNormalizer M)) := by
      simp only [star_mul]
      ring
    _ = ((N : ℂ) * (M : ℂ))⁻¹ := by
      rw [fourierNormalizer_normSquare, fourierNormalizer_normSquare]
      simp [_root_.mul_inv_rev, mul_comm]

/-- Once a represented room belongs to the selected native family, its
input-independent weight persists under the *actual recomputed* same-family
flow. The initial weight is proved by the overlap calculation, not assumed. -/
theorem native_room_weight_preserved (U V : Matrix E D ℂ) (hU : Uᴴ * U = 1)
    (rho : DistinctionsCore.State D) (c : ℂ) (h : Vᴴ * U = c • 1)
    (family : StarSubalgebra ℂ (DistinctionsCore.Mat E))
    (hmem : V * Vᴴ ∈ family) (t : ℝ) :
    DistinctionsCore.reading
      (DistinctionsCore.actState family (embeddedState U hU rho) t) (V * Vᴴ) =
        c * star c := by
  rw [DistinctionsCore.reading_actState t hmem]
  exact embedded_room_reading U V hU rho c h

/-- Recomputing the selected family's slope on the actual evolving state
returns precisely the original slope; this invokes DiR's own-density theorem. -/
theorem native_same_family_slope (family : StarSubalgebra ℂ (DistinctionsCore.Mat E))
    (rho : DistinctionsCore.State E) (t : ℝ) :
    DistinctionsCore.slope family (DistinctionsCore.actState family rho t) =
      DistinctionsCore.slope family rho := by
  simp only [DistinctionsCore.slope, DistinctionsCore.ownDensity_actState]

end RoomProbabilities

end DistinctionsDynamics.AutonomousProgram
