import DistinctionsCore.Exchange
import DistinctionsCore.Compose
import DistinctionsDynamics.AutonomousProgram

/-! # Exact write-and-transfer matrices

The two reflections below are specified by their complete matrix entries.
Rectangular embeddings distinguish a fresh ready register, the recorded code,
and the transferred state with the work cell ready again. The proofs preserve
arbitrary coefficients and spectator correlations, rather than just basis-state
probabilities. Native endpoint claims use the inherited binary-family theorem.
-/

namespace DistinctionsDynamics.NativeRecordTransfer

open Matrix DistinctionsCore AutonomousProgram
open scoped BigOperators Kronecker

noncomputable section

abbrev Pair := Bool × Bool

def normalizer : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem normalizer_star : star normalizer = normalizer := by simp [normalizer]

private theorem normalizer_conj : starRingEnd ℂ normalizer = normalizer := normalizer_star

private theorem normalizer_sq : normalizer ^ 2 = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [pow_two, normalizer, ← mul_inv, hs]
  norm_num

private theorem normalizer_ne_zero : normalizer ≠ 0 := by
  intro h
  have := normalizer_sq
  norm_num [h] at this

def workX : Mat Pair := fun i j => if i.2 = j.2 ∧ i.1 = !j.1 then 1 else 0
def recordX : Mat Pair := fun i j => if i.1 = j.1 ∧ i.2 = !j.2 then 1 else 0
def parityZ : Mat Pair := fun i j => if i = j then (if i.1 = i.2 then 1 else -1) else 0
def recordZ : Mat Pair := fun i j => if i = j then (if i.2 then -1 else 1) else 0

/-- W = (X_R + Z_D Z_R)/sqrt(2). -/
def writer : Mat Pair := normalizer • (recordX + parityZ)

/-- T = (X_D + Z_D Z_R)/sqrt(2). -/
def transfer : Mat Pair := normalizer • (workX + parityZ)

/-- E maps ψ_D to ψ_D tensor |+>_R. -/
def ready : Matrix Pair Bool ℂ := fun i a => if i.1 = a then normalizer else 0

/-- V maps ψ to the correlated code sum_i ψ_i |ii>. -/
def recorded : Matrix Pair Bool ℂ := fun i a => if i.1 = a ∧ i.2 = a then 1 else 0

/-- F maps ψ to |+>_D tensor ψ_R, without discarding any coefficient. -/
def transferred : Matrix Pair Bool ℂ := fun i a => if i.2 = a then normalizer else 0

theorem writer_hermitian : writer.IsHermitian := by
  ext ⟨d, r⟩ ⟨e, s⟩
  cases d <;> cases r <;> cases e <;> cases s <;>
    simp [writer, recordX, parityZ, Matrix.conjTranspose_apply, normalizer_star]

theorem transfer_hermitian : transfer.IsHermitian := by
  ext ⟨d, r⟩ ⟨e, s⟩
  cases d <;> cases r <;> cases e <;> cases s <;>
    simp [transfer, workX, parityZ, Matrix.conjTranspose_apply, normalizer_star]

theorem writer_involution : writer * writer = 1 := by
  ext ⟨d, r⟩ ⟨e, s⟩
  cases d <;> cases r <;> cases e <;> cases s <;>
    norm_num [writer, recordX, parityZ, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.one_apply] <;>
    ring_nf <;> norm_num [normalizer_sq]

theorem transfer_involution : transfer * transfer = 1 := by
  ext ⟨d, r⟩ ⟨e, s⟩
  cases d <;> cases r <;> cases e <;> cases s <;>
    norm_num [transfer, workX, parityZ, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.one_apply] <;>
    ring_nf <;> norm_num [normalizer_sq]

theorem writer_distinction : IsDistinction writer := by
  refine ⟨writer_hermitian, writer_involution, ?_, ?_⟩ <;> intro h
  · have he := congrFun (congrFun h (false, false)) (false, true)
    exact normalizer_ne_zero (by simpa [writer, recordX, parityZ, Matrix.one_apply] using he)
  · have he := congrFun (congrFun h (false, false)) (false, true)
    exact normalizer_ne_zero (by simpa [writer, recordX, parityZ, Matrix.one_apply] using he)

theorem transfer_distinction : IsDistinction transfer := by
  refine ⟨transfer_hermitian, transfer_involution, ?_, ?_⟩ <;> intro h
  · have he := congrFun (congrFun h (false, false)) (true, false)
    exact normalizer_ne_zero (by simpa [transfer, workX, parityZ, Matrix.one_apply] using he)
  · have he := congrFun (congrFun h (false, false)) (true, false)
    exact normalizer_ne_zero (by simpa [transfer, workX, parityZ, Matrix.one_apply] using he)

theorem ready_isometry : readyᴴ * ready = 1 := by
  ext a b
  cases a <;> cases b <;>
    norm_num [ready, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.conjTranspose_apply, Matrix.one_apply, normalizer_conj] <;>
    ring_nf <;> norm_num [normalizer_sq]

theorem recorded_isometry : recordedᴴ * recorded = 1 := by
  ext a b
  cases a <;> cases b <;>
    norm_num [recorded, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.conjTranspose_apply, Matrix.one_apply]

theorem transferred_isometry : transferredᴴ * transferred = 1 := by
  ext a b
  cases a <;> cases b <;>
    norm_num [transferred, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.conjTranspose_apply, Matrix.one_apply, normalizer_conj] <;>
    ring_nf <;> norm_num [normalizer_sq]

/-- Exact writing identity on the entire two-dimensional input space. -/
theorem writer_ready : writer * ready = recorded := by
  ext ⟨d, r⟩ a
  cases d <;> cases r <;> cases a <;>
    norm_num [writer, recordX, parityZ, ready, recorded, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_bool] <;>
    ring_nf <;> norm_num [normalizer_sq]

/-- Exact transfer and work-cell reset, retaining the complete input state in R. -/
theorem transfer_recorded : transfer * recorded = transferred := by
  ext ⟨d, r⟩ a
  cases d <;> cases r <;> cases a <;>
    simp [transfer, workX, parityZ, recorded, transferred, Matrix.mul_apply,
      Fintype.sum_prod_type]

theorem transfer_preserves_record : Commute transfer recordZ := by
  change transfer * recordZ = recordZ * transfer
  ext ⟨d, r⟩ ⟨e, s⟩
  cases d <;> cases r <;> cases e <;> cases s <;>
    simp [transfer, workX, parityZ, recordZ, Matrix.mul_apply]

/-- The recorded code has Z_D Z_R = +1, including coherent superpositions. -/
theorem recorded_code : parityZ * recorded = recorded := by
  ext ⟨d, r⟩ a
  cases d <;> cases r <;> cases a <;>
    simp [parityZ, recorded, Matrix.mul_apply, Fintype.sum_prod_type]

/-- W has the same ready-state expectation for every input data state. -/
theorem writer_ready_pullback : readyᴴ * writer * ready = normalizer • (1 : Mat Bool) := by
  rw [Matrix.mul_assoc, writer_ready]
  ext a b
  cases a <;> cases b <;>
    simp [ready, recorded, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply, normalizer_conj]

/-- T has the same expectation on every written code state. -/
theorem transfer_recorded_pullback :
    recordedᴴ * transfer * recorded = normalizer • (1 : Mat Bool) := by
  rw [Matrix.mul_assoc, transfer_recorded]
  ext a b
  cases a <;> cases b <;>
    simp [transferred, recorded, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply]

section NativeBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def reflectionExtent (r : ℝ) : ℝ :=
  Real.pi / Real.log ((1 + r) / (1 - r))

theorem reflectionExtent_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < reflectionExtent r := by
  apply div_pos Real.pi_pos
  apply Real.log_pos
  apply (one_lt_div (by linarith : 0 < 1 - r)).mpr
  linarith

theorem native_reflection_of_likeness {g : Mat ι} (hg : IsDistinction g)
    (ρ : State ι) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hlike : likeness ρ g = r) :
    (actState (StarAlgebra.adjoin ℂ ({g} : Set (Mat ι))) ρ (reflectionExtent r)).M =
      g * ρ.M * g := by
  have hlog : Real.log ((1 + r) / (1 - r)) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    apply (one_lt_div (by linarith : 0 < 1 - r)).mpr
    linarith
  apply actState_adjoin_singleton_pi hg
  · rw [hlike]; linarith
  · rw [hlike]; exact ne_of_gt hr0
  · rw [hlike]; exact ne_of_lt hr1
  · rw [hlike, reflectionExtent, div_mul_cancel₀ _ hlog]

private theorem inv_sqrt_two_bounds : 0 < (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ < 1 := by
  have hspos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsone : 1 < Real.sqrt (2 : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact ⟨inv_pos.mpr hspos, (inv_lt_one₀ hspos).mpr hsone⟩


theorem likeness_of_compression {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : State ι) (σ : State κ) (E : Matrix ι κ ℂ) (g : Mat ι) (r : ℝ)
    (hρ : ρ.M = E * σ.M * Eᴴ) (hcompress : Eᴴ * g * E = (r : ℂ) • 1) :
    likeness ρ g = r := by
  have hread : reading ρ g = (r : ℂ) := by
    unfold reading
    rw [hρ]
    calc
      (E * σ.M * Eᴴ * g).trace = (σ.M * (Eᴴ * g * E)).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm E]
        simp only [Matrix.mul_assoc]
      _ = (r : ℂ) := by rw [hcompress]; simp [σ.trace_one]
  simp [likeness, hread]


theorem native_reflection_transports_embedding {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : State ι) (σ : State κ) (E F : Matrix ι κ ℂ)
    {g : Mat ι} (hg : IsDistinction g) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hρ : ρ.M = E * σ.M * Eᴴ) (hcompress : Eᴴ * g * E = (r : ℂ) • 1)
    (htransport : g * E = F) :
    (actState (StarAlgebra.adjoin ℂ ({g} : Set (Mat ι))) ρ (reflectionExtent r)).M =
      F * σ.M * Fᴴ := by
  rw [native_reflection_of_likeness hg ρ hr0 hr1
    (likeness_of_compression ρ σ E g r hρ hcompress), hρ, ← htransport,
    Matrix.conjTranspose_mul, hg.isHermitian.eq]
  simp only [Matrix.mul_assoc]


/-- Any observable commuting with the binary distinction is preserved along
the entire actual native trajectory, including exceptional own-weight cases. -/
theorem native_binary_protects_commuting_reading {g B : Mat ι} (hg : IsDistinction g)
    (hBg : Commute B g) (ρ : State ι) (t : ℝ) :
    reading (actState (StarAlgebra.adjoin ℂ ({g} : Set (Mat ι))) ρ t) B = reading ρ B := by
  apply reading_actState_of_commute
  rw [ownDensity_adjoin_singleton hg]
  change B * _ = _ * B
  simp only [plusProj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, hBg.eq]

end NativeBridge

section Spectators

variable {E D κ : Type*} [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype κ] [DecidableEq κ]

omit [DecidableEq E] [Fintype D] in
/-- Isometric input preparation remains isometric with an arbitrary spectator. -/
theorem spectator_isometry (U : Matrix E D ℂ) (hU : Uᴴ * U = 1) :
    (U ⊗ₖ (1 : Mat κ))ᴴ * (U ⊗ₖ (1 : Mat κ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]

omit [Fintype D] [DecidableEq D] in
/-- A coefficient-level transport identity automatically carries all spectator
correlations; no separability hypothesis is introduced. -/
theorem spectator_transport (G : Mat E) (U V : Matrix E D ℂ) (h : G * U = V) :
    (G ⊗ₖ (1 : Mat κ)) * (U ⊗ₖ (1 : Mat κ)) = V ⊗ₖ (1 : Mat κ) := by
  rw [← Matrix.mul_kronecker_mul, h, Matrix.one_mul]

/-- The scalar calibration is unchanged by arbitrary spectator entanglement. -/
theorem spectator_compression (G : Mat E) (U : Matrix E D ℂ) (r : ℂ)
    (h : Uᴴ * G * U = r • 1) :
    (U ⊗ₖ (1 : Mat κ))ᴴ * (G ⊗ₖ (1 : Mat κ)) * (U ⊗ₖ (1 : Mat κ)) =
      r • (1 : Mat (D × κ)) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, h,
    Matrix.smul_kronecker, Matrix.one_kronecker_one]

end Spectators

section Circuit

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- An arbitrary possibly mixed, source-entangled work state with a fresh |+> register. -/
def readyState (σ : State (Bool × κ)) : State (Pair × κ) :=
  embeddedState (ready ⊗ₖ (1 : Mat κ)) (spectator_isometry ready ready_isometry) σ

def recordedState (σ : State (Bool × κ)) : State (Pair × κ) :=
  embeddedState (recorded ⊗ₖ (1 : Mat κ)) (spectator_isometry recorded recorded_isometry) σ

def transferredState (σ : State (Bool × κ)) : State (Pair × κ) :=
  embeddedState (transferred ⊗ₖ (1 : Mat κ))
    (spectator_isometry transferred transferred_isometry) σ

omit [Nonempty κ] in
/-- The complete output density is |+><+| on D times the original density on
R and its spectator, explicitly including every off-diagonal coefficient. -/
theorem transferred_state_entries (σ : State (Bool × κ)) (d e r s : Bool) (u v : κ) :
    (transferredState σ).M ((d, r), u) ((e, s), v) =
      (1 / 2 : ℂ) * σ.M (r, u) (s, v) := by
  simp [transferredState, embeddedState, Matrix.mul_apply, Matrix.conjTranspose_apply,
    transferred, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    normalizer_conj, ite_mul, apply_ite]
  ring_nf
  simp [normalizer_sq, mul_comm]

omit [Nonempty κ] in
/-- The common calibration of both actual native acts is independent of σ. -/
theorem native_means (σ : State (Bool × κ)) :
    likeness (readyState σ) (writer ⊗ₖ (1 : Mat κ)) = (Real.sqrt 2)⁻¹ ∧
      likeness (recordedState σ) (transfer ⊗ₖ (1 : Mat κ)) = (Real.sqrt 2)⁻¹ := by
  constructor
  · apply likeness_of_compression (readyState σ) σ (ready ⊗ₖ (1 : Mat κ)) _ _ rfl
    simpa only [normalizer, Complex.ofReal_inv] using
      (spectator_compression writer ready normalizer writer_ready_pullback (κ := κ))
  · apply likeness_of_compression (recordedState σ) σ (recorded ⊗ₖ (1 : Mat κ)) _ _ rfl
    simpa only [normalizer, Complex.ofReal_inv] using
      (spectator_compression transfer recorded normalizer transfer_recorded_pullback (κ := κ))

/-- The first actual binary native act writes the coherent record for every
mixed work/source state, with its own density computed from the ready state. -/
theorem native_writer (σ : State (Bool × κ)) :
    actState (StarAlgebra.adjoin ℂ ({writer ⊗ₖ (1 : Mat κ)} : Set (Mat (Pair × κ))))
        (readyState σ) (reflectionExtent (Real.sqrt 2)⁻¹) = recordedState σ := by
  apply State.ext
  apply native_reflection_transports_embedding (readyState σ) σ
    (ready ⊗ₖ (1 : Mat κ)) (recorded ⊗ₖ (1 : Mat κ))
    (isDistinction_kronecker_one writer_distinction)
    inv_sqrt_two_bounds.1 inv_sqrt_two_bounds.2 rfl
  · simpa only [normalizer, Complex.ofReal_inv] using
      (spectator_compression writer ready normalizer writer_ready_pullback (κ := κ))
  · exact spectator_transport writer ready recorded writer_ready

/-- The second actual binary native act recomputes its own density on the
written state, resets D to |+>, and transfers all information into R and κ. -/
theorem native_transfer (σ : State (Bool × κ)) :
    actState (StarAlgebra.adjoin ℂ ({transfer ⊗ₖ (1 : Mat κ)} : Set (Mat (Pair × κ))))
        (recordedState σ) (reflectionExtent (Real.sqrt 2)⁻¹) = transferredState σ := by
  apply State.ext
  apply native_reflection_transports_embedding (recordedState σ) σ
    (recorded ⊗ₖ (1 : Mat κ)) (transferred ⊗ₖ (1 : Mat κ))
    (isDistinction_kronecker_one transfer_distinction)
    inv_sqrt_two_bounds.1 inv_sqrt_two_bounds.2 rfl
  · simpa only [normalizer, Complex.ofReal_inv] using
      (spectator_compression transfer recorded normalizer transfer_recorded_pullback (κ := κ))
  · exact spectator_transport transfer recorded transferred transfer_recorded

/-- The complete two-step circuit consists of native acts, rather than supplied
unitaries. No conditional branch state replaces the unread joint state. -/
theorem native_write_transfer (σ : State (Bool × κ)) :
    actState (StarAlgebra.adjoin ℂ ({transfer ⊗ₖ (1 : Mat κ)} : Set (Mat (Pair × κ))))
      (actState (StarAlgebra.adjoin ℂ ({writer ⊗ₖ (1 : Mat κ)} : Set (Mat (Pair × κ))))
        (readyState σ) (reflectionExtent (Real.sqrt 2)⁻¹))
      (reflectionExtent (Real.sqrt 2)⁻¹) = transferredState σ := by
  rw [native_writer, native_transfer]

/-- The new record is protected throughout the transfer act, for every unread
state and every extent, not merely at the calibrated reflection endpoint. -/
theorem native_transfer_protects_record (ρ : State (Pair × κ)) (t : ℝ) :
    reading (actState
      (StarAlgebra.adjoin ℂ ({transfer ⊗ₖ (1 : Mat κ)} : Set (Mat (Pair × κ)))) ρ t)
        (recordZ ⊗ₖ (1 : Mat κ)) = reading ρ (recordZ ⊗ₖ (1 : Mat κ)) := by
  apply native_binary_protects_commuting_reading
    (isDistinction_kronecker_one transfer_distinction)
  change (recordZ ⊗ₖ (1 : Mat κ)) * (transfer ⊗ₖ (1 : Mat κ)) =
    (transfer ⊗ₖ (1 : Mat κ)) * (recordZ ⊗ₖ (1 : Mat κ))
  rw [kronecker_mul, kronecker_mul, transfer_preserves_record.eq]

end Circuit

end

end DistinctionsDynamics.NativeRecordTransfer
