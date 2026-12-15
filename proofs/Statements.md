# Selected Lean statements

Volume III · Native Dynamics and Reachability

The types expose implicit arguments. Each axiom list includes transitive dependencies. Paths start in the directory containing the sibling packages.

## D.23 D.42 O.66 · DistinctionsDynamics.JointStability

[Source](../lean/DistinctionsDynamics/JointStability.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/JointStability.lean`

Scalar inequalities and stability with supplied differential bounds. The rectangular change of coordinates, existence and product approximation are written.

~~~lean
@DistinctionsDynamics.JointStability.phase_estimate : ∀ {a b w : ℝ},
  0 ≤ w → a ^ 2 + b ^ 2 = w ^ 2 → ∀ (u : ℝ), a + |u| * |b| ≤ w * Real.cosh u
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.JointStability.sum_log_pair : ∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι]
  [inst_1 : Fintype κ] (s : ι → ℝ) (r : κ → ℝ) (w a b : ι → κ → ℝ),
  (∀ (i : ι), 0 < s i) →
    (∀ (j : κ), 0 < r j) →
      (∀ (i : ι) (j : κ), 0 ≤ w i j) →
        (∀ (i : ι) (j : κ), a i j ^ 2 + b i j ^ 2 = w i j ^ 2) →
          (∀ (i : ι), ∑ j, w i j ≤ 1) →
            (∀ (j : κ), ∑ i, w i j ≤ 1) →
              ∑ i, ∑ j, 2 * s i * r j * |Real.log (s i) - Real.log (r j)| * |b i j| ≤
                ∑ i, s i ^ 2 + ∑ j, r j ^ 2 - ∑ i, ∑ j, 2 * s i * r j * a i j
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.JointStability.stability : ∀ {u v : ℝ → ℝ} (A : ℝ),
  (∀ (t : ℝ), HasDerivAt u (v t) t) → (∀ (t : ℝ), |v t| ≤ A * u t) → ∀ (t : ℝ), u t ≤ Real.exp (A * |t|) * u 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.JointStability.unique_zero : ∀ {u v : ℝ → ℝ} (A : ℝ),
  (∀ (t : ℝ), HasDerivAt u (v t) t) → (∀ (t : ℝ), |v t| ≤ A * u t) → (∀ (t : ℝ), 0 ≤ u t) → u 0 = 0 → ∀ (t : ℝ), u t = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## D.23 D.42 · DistinctionsDynamics.RootLift

[Source](../lean/DistinctionsDynamics/RootLift.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/RootLift.lean`

Matrix identities for moments, polynomial lifting and squaring along a given commutator curve. Construction of a global solution and the derivative at a change of rank remain analytic.

~~~lean
@DistinctionsDynamics.RootLift.moment_deriv : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {X : ℝ → DistinctionsCore.Mat ι} {t : ℝ} {K : DistinctionsCore.Mat ι},
  HasDerivAt X (Distinctions.FoundationFlow.commutatorField K (X t)) t →
    ∀ (Z : DistinctionsCore.Mat ι), Z * K = K * Z → ∀ (m : ℕ), HasDerivAt (fun v => (Z * X v ^ m).trace) 0 t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.RootLift.block_moments : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {n : ℕ}
  {M : StarSubalgebra ℂ (DistinctionsCore.Mat ι)} {γ : ℝ → Distinctions.LocalState.Density M}
  {N : Fin n → StarSubalgebra ℂ (DistinctionsCore.Mat ι)} {w : Fin n → ℝ},
  Distinctions.FiniteStageDynamics.IsStageJointActOn M N w γ Set.univ →
    (∀ (j : Fin n), N j ≤ M) →
      ∀ (Z : DistinctionsCore.Mat ι),
        (∀ A ∈ M, Z * A = A * Z) → ∀ (m : ℕ) (u v : ℝ), (Z * (γ u).M ^ m).trace = (Z * (γ v).M ^ m).trace
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.RootLift.polynomial : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {X : ℝ → DistinctionsCore.Mat ι} {t : ℝ} {K : DistinctionsCore.Mat ι},
  HasDerivAt X (Distinctions.FoundationFlow.commutatorField K (X t)) t →
    ∀ (c : ℕ → ℂ) (S : Finset ℕ),
      HasDerivAt (fun s => ∑ m ∈ S, c m • X s ^ m)
        (Distinctions.FoundationFlow.commutatorField K (∑ m ∈ S, c m • X t ^ m)) t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.RootLift.lift : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {X : ℝ → DistinctionsCore.Mat ι} {t : ℝ} {n : ℕ} {M : StarSubalgebra ℂ (DistinctionsCore.Mat ι)}
  {γ : ℝ → Distinctions.LocalState.Density M} {N : Fin n → StarSubalgebra ℂ (DistinctionsCore.Mat ι)} {w : Fin n → ℝ}
  {s : Set ℝ},
  Distinctions.FiniteStageDynamics.IsStageJointActOn M N w γ s →
    t ∈ s →
      ∀ (c : ℕ → ℂ) (S : Finset ℕ),
        (∀ (v : ℝ), X v = ∑ m ∈ S, c m • (γ v).M ^ m) →
          HasDerivAt X
            (Distinctions.FoundationFlow.commutatorField (Distinctions.FiniteStageDynamics.jointGenerator M N w (γ t))
              (X t))
            t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.RootLift.descend : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {X : ℝ → DistinctionsCore.Mat ι} {n : ℕ} {M : StarSubalgebra ℂ (DistinctionsCore.Mat ι)}
  {γ : ℝ → Distinctions.LocalState.Density M} {N : Fin n → StarSubalgebra ℂ (DistinctionsCore.Mat ι)} {w : Fin n → ℝ}
  {s : Set ℝ},
  (∀ (t : ℝ), (γ t).M = X t * X t) →
    (∀ t ∈ s,
        HasDerivAt X
          (Distinctions.FoundationFlow.commutatorField (Distinctions.FiniteStageDynamics.jointGenerator M N w (γ t))
            (X t))
          t) →
      Distinctions.FiniteStageDynamics.IsStageJointActOn M N w γ s
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## D.23 · DistinctionsDynamics.Preservation

[Source](../lean/DistinctionsDynamics/Preservation.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/Preservation.lean`

Algebraic cancellation for the specified rates. The regularity of the cost is a separate premise.

~~~lean
@DoD.PreservationResponse.cyclic : ∀ {R : Type u_1} [inst : Ring R] (a b c : R),
  a * a = 1 →
    b * b = 1 →
      a * b * a = c →
        b * a * b = c →
          DoD.PreservationResponse.bracket b c = DoD.PreservationResponse.bracket a b ∧
            DoD.PreservationResponse.bracket c a = DoD.PreservationResponse.bracket a b
~~~

Logical axioms · none

~~~lean
DoD.PreservationResponse.tangent_invariants : ∀ (x y z p q r t : ℝ),
  have u := t * (q - r);
  have v := t * (r - p);
  have w := t * (p - q);
  have d := 2 * (p * (y - z) + q * (z - x) + r * (x - y));
  u + v + w = 0 ∧ p * u + q * v + r * w = 0 ∧ 2 * t * d + 4 * (x * u + y * v + z * w) = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DoD.PreservationResponse.group_balance : ∀ {ι : Type u_1} [inst : DecidableEq ι] (U G : Finset ι),
  G ⊆ U → ∀ (j : ι → ι → ℝ), (∀ (i k : ι), j i k = -j k i) → ∑ i ∈ G, ∑ k ∈ U, j i k = ∑ i ∈ G, ∑ k ∈ U \ G, j i k
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## D.23 · DistinctionsDynamics.RelationalClosure

[Source](../lean/DistinctionsDynamics/RelationalClosure.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/RelationalClosure.lean`

Group cancellation and aggregate error bounds with the individual estimates supplied.

~~~lean
@DistinctionsDynamics.RelationalClosure.inside_cancels : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {n : ℕ} (N : Fin n → StarSubalgebra ℂ (DistinctionsCore.Mat ι)) (a : Fin n → ℝ) (ρ : DistinctionsCore.State ι)
  (G : Finset (Fin n)), ∑ i ∈ G, ∑ j ∈ G, DistinctionsDynamics.RelationalClosure.transfer N a ρ i j = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.RelationalClosure.group_derivative : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {n : ℕ} {M : StarSubalgebra ℂ (DistinctionsCore.Mat ι)} (N : Fin n → StarSubalgebra ℂ (DistinctionsCore.Mat ι))
  (a : Fin n → ℝ),
  (∀ (j : Fin n), N j ≤ M) →
    ∀ {γ : ℝ → Distinctions.LocalState.Density M} {s : Set ℝ},
      Distinctions.FiniteStageDynamics.IsStageJointActOn M N a γ s →
        ∀ {t : ℝ},
          t ∈ s →
            ∀ (G : Finset (Fin n)),
              (∀ i ∈ G, Matrix.PosDef (Distinctions.FiniteStageFlow.familyDensity M (N i) (γ t))) →
                HasDerivAt
                  (fun u => ∑ i ∈ G, a i * DistinctionsCore.ownCost (N i) (Distinctions.LocalState.extend M (γ u)))
                  (∑ i ∈ G,
                    ∑ j ∈ Finset.univ \ G,
                      DistinctionsDynamics.RelationalClosure.transfer N a (Distinctions.LocalState.extend M (γ t)) i j)
                  t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## D.41 · DistinctionsDynamics.ReciprocalClosure

[Source](../lean/DistinctionsDynamics/ReciprocalClosure.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/ReciprocalClosure.lean`

Least mutual ranges for a fixed pairing. Reconstructing the concrete test algebras uses the text.

~~~lean
@DistinctionsDynamics.ReciprocalClosure.canonical_pair_is_least : ∀ {A : Type u_1} {B : Type u_2}
  [inst : NormedAddCommGroup A] [inst_1 : NormedAddCommGroup B] [inst_2 : InnerProductSpace ℝ A]
  [inst_3 : InnerProductSpace ℝ B] [inst_4 : FiniteDimensional ℝ A] [inst_5 : FiniteDimensional ℝ B] (T : B →ₗ[ℝ] A),
  DistinctionsDynamics.ReciprocalClosure.MutuallySufficient T T.range (LinearMap.adjoint T).range ∧
    ∀ (M : Submodule ℝ A) (N : Submodule ℝ B),
      DistinctionsDynamics.ReciprocalClosure.MutuallySufficient T M N → T.range ≤ M ∧ (LinearMap.adjoint T).range ≤ N
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ReciprocalClosure.joint_preservation_iff_separate : ∀ {A : Type u_1} {B : Type u_2} {O : Type u_3}
  (C : A → B → O) (P : A → A) (Q : B → B),
  (∀ (a : A), P (P a) = P a) →
    (∀ (b : B), Q (Q b) = Q b) →
      ((∀ (a : A) (b : B), C (P a) (Q b) = C a b) ↔
        (∀ (a : A) (b : B), C (P a) b = C a b) ∧ ∀ (a : A) (b : B), C a (Q b) = C a b)
~~~

Logical axioms · none

~~~lean
@DistinctionsDynamics.ReciprocalClosure.mutual_compression_fixed : ∀ {A : Type u_1} {B : Type u_2}
  [inst : NormedAddCommGroup A] [inst_1 : NormedAddCommGroup B] [inst_2 : InnerProductSpace ℝ A]
  [inst_3 : InnerProductSpace ℝ B] [inst_4 : FiniteDimensional ℝ A] [inst_5 : FiniteDimensional ℝ B] (T : B →ₗ[ℝ] A)
  (M : Submodule ℝ A) (N : Submodule ℝ B),
  DistinctionsDynamics.ReciprocalClosure.MutuallySufficient T M N →
    DistinctionsDynamics.ReciprocalClosure.compress T M N = T ∧
      (DistinctionsDynamics.ReciprocalClosure.compress T M N).range = T.range ∧
        (LinearMap.adjoint (DistinctionsDynamics.ReciprocalClosure.compress T M N)).range =
            (LinearMap.adjoint T).range ∧
          (DistinctionsDynamics.ReciprocalClosure.compress T M N).ker = T.ker ∧
            DistinctionsDynamics.ReciprocalClosure.compress (DistinctionsDynamics.ReciprocalClosure.compress T M N) M
                N =
              DistinctionsDynamics.ReciprocalClosure.compress T M N
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## D.43 N.5 · DistinctionsDynamics.Identification

[Source](../lean/DistinctionsDynamics/Identification.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/Identification.lean`

Inversion from the indicated rate comparisons. The classification of all eligible acting families is written.

~~~lean
@DistinctionsDynamics.Identification.exchange_identifies : ∀ {l a x y u v : ℝ},
  0 < l →
    l ≤ a + x ∧ a + x < 1 ∧ l ≤ a - x ∧ a - x < 1 →
      l ≤ a + y ∧ a + y < 1 ∧ l ≤ a - y ∧ a - y < 1 →
        Real.artanh (a + x) * u = Real.artanh (a + y) * v → Real.artanh (a - x) * u = Real.artanh (a - y) * v → u = v
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Identification.exchange_inverse : ∀ {l a x y u v : ℝ},
  0 < l →
    l ≤ a + x ∧ a + x < 1 ∧ l ≤ a - x ∧ a - x < 1 →
      l ≤ a + y ∧ a + y < 1 ∧ l ≤ a - y ∧ a - y < 1 →
        Real.artanh l * |u - v| ≤
          max |Real.artanh (a + x) * u - Real.artanh (a + y) * v| |Real.artanh (a - x) * u - Real.artanh (a - y) * v|
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.Identification.inverse_bound : ∀ {m p q r s u v : ℝ},
  m ≤ p → m ≤ q → m ≤ r → m ≤ s → q ≤ p ∧ r ≤ s ∨ p ≤ q ∧ s ≤ r → m * |u - v| ≤ max |p * u - q * v| |r * u - s * v|
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## D.43 N.5 · DistinctionsDynamics.PairRecovery

[Source](../lean/DistinctionsDynamics/PairRecovery.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/PairRecovery.lean`

Matrix recovery given the commutator entries on the indicated cut.

~~~lean
@DistinctionsDynamics.PairRecovery.recover : ∀ {ι : Type u_1} {κ : Type u_2} [inst : DecidableEq ι]
  [inst_1 : DecidableEq κ] [inst_2 : Fintype ι] [inst_3 : Fintype κ] (M : DistinctionsDynamics.PairRecovery.Pair ι κ),
  DistinctionsDynamics.PairRecovery.Centered M →
    ∀ (i j : ι) (a b : κ),
      ∑ p, DistinctionsDynamics.PairRecovery.signal M p i (p, a) (j, b) = ↑(Fintype.card ι) * M (i, a) (j, b)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## D.44 · DistinctionsDynamics.PersistentWeb

[Source](../lean/DistinctionsDynamics/PersistentWeb.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/PersistentWeb.lean`

Estimates for the three-exchange system with the stated data. Match its coordinates and domain to the density in the example of D.44.

~~~lean
@DistinctionsDynamics.PersistentWeb.persistent : ∀ {x y z u : ℝ → ℝ},
  DistinctionsDynamics.PersistentWeb.History x y z u →
    x 0 = 1 / 2 →
      y 0 = 0 →
        z 0 = 0 →
          |u 0| ≤ 1 / 64 →
            ∀ (t : ℝ),
              y t ^ 2 + z t ^ 2 ≤ 1 / 500 ∧ 124 / 500 ≤ x t ^ 2 ∧ 121 * y t ^ 2 < x t ^ 2 ∧ 121 * z t ^ 2 < x t ^ 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.PersistentWeb.activation : ∀ {x y z u : ℝ → ℝ},
  DistinctionsDynamics.PersistentWeb.History x y z u →
    x 0 = 1 / 2 → y 0 = 0 → z 0 = 0 → 0 < u 0 → deriv y 0 < 0 ∧ 0 < deriv z 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.PersistentWeb.cost_constant : ∀ {x y z u : ℝ → ℝ},
  DistinctionsDynamics.PersistentWeb.History x y z u →
    ∀ (t : ℝ),
      DistinctionsDynamics.PersistentWeb.cost (x t) + DistinctionsDynamics.PersistentWeb.cost (y t) +
          DistinctionsDynamics.PersistentWeb.cost (z t) =
        DistinctionsDynamics.PersistentWeb.cost (x 0) + DistinctionsDynamics.PersistentWeb.cost (y 0) +
          DistinctionsDynamics.PersistentWeb.cost (z 0)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.PersistentWeb.coefficient_gap : ∀ {x y z u : ℝ → ℝ},
  DistinctionsDynamics.PersistentWeb.History x y z u →
    x 0 = 1 / 2 →
      y 0 = 0 →
        z 0 = 0 →
          |u 0| ≤ 1 / 64 →
            ∀ (t : ℝ), 11 * |Real.artanh (y t)| < |Real.artanh (x t)| ∧ 11 * |Real.artanh (z t)| < |Real.artanh (x t)|
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## D.44 · DistinctionsDynamics.Separation

[Source](../lean/DistinctionsDynamics/Separation.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/Separation.lean`

Scalar separation under explicit invariant and continuity assumptions.

~~~lean
DoD.RelationalPrediction.radius : ∀ (a b c t p q r : ℝ),
  have da := t * (q - r);
  have db := t * (r - p);
  have dc := t * (p - q);
  have dt := 2 * (p * (b - c) + q * (c - a) + r * (a - b));
  2 * (a * da + b * db + c * dc) + t * dt = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DoD.RelationalPrediction.cross_inequality : ∀ {x y z R : ℝ},
  0 ≤ y → 0 ≤ z → R ≤ x + y + z → (y + z) * (R - (y + z)) ≤ x * y + x * z + y * z
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DoD.RelationalPrediction.uniform_separation : ∀ (x y z : ℝ → ℝ),
  (Continuous fun t => y t + z t) →
    (∀ (t : ℝ), 0 ≤ y t) →
      (∀ (t : ℝ), 0 ≤ z t) →
        y 0 + z 0 < 1 / 8 →
          (∀ (t : ℝ), 1 / 4 ≤ x t + y t + z t) →
            (∀ (t : ℝ), x t * y t + x t * z t + y t * z t ≤ 3 / 6143) →
              ∀ (t : ℝ), y t + z t ≤ 1 / 500 ∧ 124 / 500 ≤ x t ∧ 121 * y t < x t ∧ 121 * z t < x t
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## D.44 · DistinctionsDynamics.FiniteReport

[Source](../lean/DistinctionsDynamics/FiniteReport.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/FiniteReport.lean`

Integration and decision bounds given the slope estimates. The derivation of the rate estimates is written.

~~~lean
@DistinctionsDynamics.FiniteReport.report_rate : ∀ {q r v w t : ℝ},
  0 ≤ t → 67 / 10000 * t ≤ q → |r| ≤ t / 100 → 81 / 1000 ≤ v → |w| ≤ 44 / 1000 → t / 20000 ≤ (q * v + r * w) / 2
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.FiniteReport.integrate : ∀ {f g : ℝ → ℝ},
  (∀ t ∈ Set.Icc 0 1, HasDerivAt f (g t) t) →
    (∀ t ∈ Set.Icc 0 1, t / 20000 ≤ g t) → ∀ {t : ℝ}, t ∈ Set.Icc 0 1 → t ^ 2 / 40000 ≤ f t - f 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.FiniteReport.minimax : ∀ {a b z : ℝ},
  1 / 40000 ≤ a - 1 / 2 → 1 / 40000 ≤ 1 / 2 - b → 1 / 20000 ≤ a - b ∧ 1 / 40000 ≤ max |a - z| |b - z|
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## R.36 · DistinctionsDynamics.NativeResponse

[Source](../lean/DistinctionsDynamics/NativeResponse.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/NativeResponse.lean`

Native invariants and visible histories. The construction proving full orbit reachability remains written.

~~~lean
@DistinctionsDynamics.NativeResponse.native_ownCost_preserved : ∀ {ι : Type u_1} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] {R N : StarSubalgebra ℂ (DistinctionsCore.Mat ι)},
  N ≤ DistinctionsCore.commutant ↑R ∨ N ≤ R →
    ∀ (ρ : DistinctionsCore.State ι) (t : ℝ),
      DistinctionsCore.ownCost R (DistinctionsCore.actState N ρ t) = DistinctionsCore.ownCost R ρ
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## R.36 · DistinctionsDynamics.ProcessSelection

[Source](../lean/DistinctionsDynamics/ProcessSelection.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/ProcessSelection.lean`

Finite histories, invariants and competing choices. The admitted action set is supplied.

~~~lean
@DistinctionsDynamics.ProcessSelection.invariant_iff_reachable_constant : ∀ {X : Type u_1} {Y : Type u_2}
  (r : X → X → Prop) (q : X → Y),
  (∀ (x y : X), r x y → q y = q x) ↔ ∀ (x y : X), Relation.ReflTransGen r x y → q y = q x
~~~

Logical axioms · none

~~~lean
@DistinctionsDynamics.ProcessSelection.common_past_divergence : ∀ {X : Type u_1} {Y : Type u_2} {r : X → X → Prop}
  {n : ℕ} {x y u v : X},
  DistinctionsDynamics.ProcessSelection.History r n x y →
    r y u →
      r y v →
        ∀ (q : X → Y),
          q u ≠ q v →
            DistinctionsDynamics.ProcessSelection.History r (n + 1) x u ∧
              DistinctionsDynamics.ProcessSelection.History r (n + 1) x v ∧ q u ≠ q v
~~~

Logical axioms · none

~~~lean
@DistinctionsDynamics.ProcessSelection.fixed_depth_independence_iff : ∀ {X : Type u_1} {Y : Type u_2} (r : X → X → Prop)
  (q : X → Y),
  (∀ (x : X), r x x) →
    ∀ (n : ℕ),
      0 < n →
        ((∀ (x y z : X),
            DistinctionsDynamics.ProcessSelection.History r n x y →
              DistinctionsDynamics.ProcessSelection.History r n x z → q y = q z) ↔
          ∀ (x y : X), r x y → q y = q x)
~~~

Logical axioms · none

## R.49 · DistinctionsDynamics.ReciprocalRegistration

[Source](../lean/DistinctionsDynamics/ReciprocalRegistration.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/ReciprocalRegistration.lean`

Registration and obstruction for actual native acts. The particular reciprocal pair of the text has additional hypotheses.

~~~lean
@DistinctionsDynamics.ReciprocalRegistration.native_registration_requires_crossing : ∀ {ι : Type u_1} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] {R N : StarSubalgebra ℂ (DistinctionsCore.Mat ι)} {ρ : DistinctionsCore.State ι} (t : ℝ),
  DistinctionsDynamics.ReciprocalRegistration.Registers R ρ (DistinctionsCore.actState N ρ t) →
    ¬N ≤ DistinctionsCore.commutant ↑R ∧ ¬R ≤ N
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ReciprocalRegistration.native_registration_binary_witness : ∀ {ι : Type u_1} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] {R N : StarSubalgebra ℂ (DistinctionsCore.Mat ι)} {ρ : DistinctionsCore.State ι} (t : ℝ),
  DistinctionsDynamics.ReciprocalRegistration.Registers R ρ (DistinctionsCore.actState N ρ t) →
    ∃ P ∈ R,
      DistinctionsCore.IsProj P ∧
        P ≠ 0 ∧
          P ≠ 1 ∧
            DistinctionsCore.reading (DistinctionsCore.actState N ρ t) P ≠ DistinctionsCore.reading ρ P ∧
              P ∉ N ∧ ¬Commute P (DistinctionsCore.ownDensity N ρ)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.ReciprocalRegistration.contained_receiver_no_registration : ∀ {ι : Type u_1} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] {R N : StarSubalgebra ℂ (DistinctionsCore.Mat ι)},
  R ≤ N →
    ∀ (ρ : DistinctionsCore.State ι) (t : ℝ),
      ¬DistinctionsDynamics.ReciprocalRegistration.Registers R ρ (DistinctionsCore.actState N ρ t)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## R.50 R.51 R.54 · DistinctionsDynamics.NativeActivation

[Source](../lean/DistinctionsDynamics/NativeActivation.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/NativeActivation.lean`

Binary activation and competing endpoints on the supplied stage. The general classification is written.

~~~lean
@DistinctionsDynamics.NativeActivation.binary_active_iff : ∀ {D : Type u_1} [inst : Fintype D] [inst_1 : DecidableEq D]
  (ρ : DistinctionsCore.State D) {g : DistinctionsCore.Mat D},
  DistinctionsCore.IsDistinction g →
    (DistinctionsCore.IsReader (StarAlgebra.adjoin ℂ {g}) ρ ↔ DistinctionsCore.likeness ρ g ≠ 0 ∧ ρ.M * g ≠ g * ρ.M)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeActivation.actual_native_endpoints : ∀ (positive : Bool),
  (DistinctionsCore.actState (StarAlgebra.adjoin ℂ {DistinctionsDynamics.NativeActivation.candidate positive})
        DistinctionsDynamics.NativeActivation.source
        (DistinctionsDynamics.NativeRecordTransfer.reflectionExtent
          (DistinctionsDynamics.NativeActivation.scale / 2))).M =
    DistinctionsDynamics.NativeActivation.recovered positive
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeActivation.candidates_active : ∀ (positive : Bool),
  DistinctionsCore.IsReader (StarAlgebra.adjoin ℂ {DistinctionsDynamics.NativeActivation.candidate positive})
    DistinctionsDynamics.NativeActivation.source
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.NativeActivation.candidate_ownCosts_equal : DistinctionsCore.ownCost
    (StarAlgebra.adjoin ℂ {DistinctionsDynamics.NativeActivation.candidate true})
    DistinctionsDynamics.NativeActivation.source =
  DistinctionsCore.ownCost (StarAlgebra.adjoin ℂ {DistinctionsDynamics.NativeActivation.candidate false})
    DistinctionsDynamics.NativeActivation.source
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## R.54 S.20 · DistinctionsDynamics.RootSelection

[Source](../lean/DistinctionsDynamics/RootSelection.lean) · `native-dynamics-and-reachability/lean/DistinctionsDynamics/RootSelection.lean`

Stabiliser restrictions and compression to a specified ready subspace.

~~~lean
@DistinctionsDynamics.RootSelection.covariant_generator_commutes : ∀ {ι : Type u_1} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] {P : DistinctionsCore.Mat ι} (hP : DistinctionsCore.IsProj P) (ρ : DistinctionsCore.State ι),
  P * ρ.M = ρ.M →
    ∀ (choose : DistinctionsCore.State ι → DistinctionsCore.Mat ι),
      choose (ρ.conj (DistinctionsDynamics.RootSelection.supportUnit hP)) =
          (DistinctionsCore.Ad (DistinctionsDynamics.RootSelection.supportUnit hP)) (choose ρ) →
        Commute P (choose ρ)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@DistinctionsDynamics.RootSelection.covariant_family_no_start : ∀ {ι : Type u_1} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] {P : DistinctionsCore.Mat ι} (hP : DistinctionsCore.IsProj P) (ρ : DistinctionsCore.State ι),
  P * ρ.M = ρ.M →
    ∀ (choose : DistinctionsCore.State ι → StarSubalgebra ℂ (DistinctionsCore.Mat ι)),
      choose (ρ.conj (DistinctionsDynamics.RootSelection.supportUnit hP)) =
          StarSubalgebra.map (DistinctionsCore.Ad (DistinctionsDynamics.RootSelection.supportUnit hP)).toStarAlgHom
            (choose ρ) →
        ∀ (t : ℝ), P * (DistinctionsCore.actState (choose ρ) ρ t).M = (DistinctionsCore.actState (choose ρ) ρ t).M
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
DistinctionsDynamics.RootSelection.ready_apparatus_compression : ∀ (A : DistinctionsCore.Mat Bool),
  DistinctionsDynamics.NativeRecordTransfer.ready.conjTranspose * Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1 A *
      DistinctionsDynamics.NativeRecordTransfer.ready =
    DistinctionsDynamics.RootSelection.readyScalar A • 1
~~~

Logical axioms · Classical.choice, Quot.sound, propext

## R.47 · Plane

[Source](../lean/relay/Plane.lean) · `native-dynamics-and-reachability/lean/relay/Plane.lean`

Auxiliary facts about the logarithmic gap and planar motion. The classification, output circle, attained interval and recurrence criterion of Theorem 5.8 use the written proof in §5.7.

~~~lean
@Plane.positive : ∀ {z : ℝ}, 0 < z → z < 1 → 0 < Plane.gap z
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Plane.odd : ∀ (z : ℝ), Plane.gap (-z) = -Plane.gap z
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Plane.sign : ∀ {z : ℝ}, -1 < z → z < 1 → z ≠ 0 → 0 < z * Plane.gap z
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Plane.length_rate : ∀ (s t y g h : ℝ), 2 * s * Plane.ds y h + 2 * t * Plane.dt y g + 2 * y * Plane.dy s t g h = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Plane.cost_rate : ∀ (y g h : ℝ), g * Plane.ds y h + h * Plane.dt y g = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Plane.angle : ∀ (s t y g h : ℝ), s * Plane.dt y g - t * Plane.ds y h = 2 * y * (s * g + t * h)
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Plane.no_rotation_without_contrast : ∀ (y g h : ℝ), y = 0 → Plane.ds y h = 0 ∧ Plane.dt y g = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Plane.distinguish : ∀ (s t y g h z : ℝ),
  s * g + t * h ≠ 0 → Plane.ds y h = Plane.ds z h → Plane.dt y g = Plane.dt z g → y = z
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
@Plane.choose_axis : ∀ {r u v : ℝ},
  u ^ 2 + v ^ 2 = 1 → u * -v - v * u = 0 → r * u ≠ 0 → v = 0 ∧ (u = 1 ∨ u = -1) ∧ Plane.gap (r * u) * u = Plane.gap r
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Plane.radial : ∀ (s t y c : ℝ),
  Plane.dy s t (c * s) (c * t) = 0 ∧ 2 * s * Plane.ds y (c * t) + 2 * t * Plane.dt y (c * s) = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext

~~~lean
Plane.read_stops : ∀ (r : ℝ), Plane.ds 0 0 = 0 ∧ Plane.dt 0 (Plane.gap r) = 0 ∧ Plane.dy r 0 (Plane.gap r) 0 = 0
~~~

Logical axioms · Classical.choice, Quot.sound, propext
