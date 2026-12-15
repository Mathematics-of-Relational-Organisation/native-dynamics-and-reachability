# Proof guide for Native Dynamics and Reachability

The [result addresses](addresses.tsv) and [equation addresses](equations.tsv) pair the earlier series identifiers with the numbers printed in this edition. N.1 through N.5 identify five arguments from the earlier text. N.10 identifies the rank change in Example 2.2a. N.11 through N.14 identify the four arguments following Proposition 4.12, and N.15 identifies the fixed-extent comparison in Example 4.14. Lettered insertions preserve the earlier printed numbers.

The scalar estimates and lifting identities support Theorem 2.2 (D.42). The rectangular reduction, global existence, differentiation at changes of rank and product approximation use the manuscript. The rate inversions and matrix recovery support the finite test in Proposition 4.11 (N.5). The classification in Theorem 4.10 (D.43) and the orbit and extent arguments in Chapter 5 require their written proofs and stated control classes.

The eleven selected declarations in `Plane` establish auxiliary facts about the logarithmic gap and planar motion. The proof of Theorem 5.8 (R.47) in §5.7 classifies the qubit families, derives the output circle (5.6) and the attained interval (5.7), and proves the recurrence criterion.

## Reading the evidence

Begin with the [manuscript](../native-dynamics-and-reachability.md) and the [page index](../results.csv). The [statement index](Statements.md) gives the type, assumptions and source of each selected Lean theorem. The [selection](selection.tsv) records its scope. A module beside an entry can establish a supporting step. Chapter references apply to an argument across the chapter.

The [module list](modules.tsv) assigns every source to a package. The [audit](verification.json) covers the loaded packages and includes generated declarations. Its totals overlap those of earlier volumes. The [paths](paths.json) record specific edges checked in declaration types or proof terms. The kernel replay uses the same Lean implementation on a clean base. It cannot assess the translation from the mathematical argument to the formal statement.

## Results

| Result | Series ID | Page | Selected support |
|---|---|---:|---|
| 1.1 · Recovery and renewal | N.1 | 5 | See text or cited result |
| 1.2 · Finite configuration and local reference | D.1 | 5 | See text or cited result |
| 1.3 · Cost, bounds and covariance | D.2 | 6 | See text or cited result |
| 1.4 · Positive support calculus | D.32 | 6 | See text or cited result |
| 1.5 · Three-state logarithmic pairing | D.33 | 6 | See text or cited result |
| 1.6 · Cost differential and Hessian | D.3 | 6 | See text or cited result |
| 1.7 · Distinguishability bounds cost change | D.8 | 7 | See text or cited result |
| 1.8 · Trace discrimination and entropy bound | D.34 | 7 | See text or cited result |
| 1.9 · Rooms and retention | D.5 | 7 | See text or cited result |
| 1.10 · Lift and interface decomposition | D.6 | 7 | See text or cited result |
| 1.11 · Nested balance and room criteria | D.7 | 7 | See text or cited result |
| 1.12 · One trace along a tower | C.2 | 8 | See text or cited result |
| 1.13 · Density boundary | D.9 | 8 | See text or cited result |
| 1.14 · Registration and self-invariance | D.10 | 8 | See text or cited result |
| 1.15 · Slices and attention | D.11 | 8 | See text or cited result |
| 1.16 · Attention and retained correlation | D.12 | 8 | See text or cited result |
| 1.17 · Least mutually sufficient interfaces | D.41 | 9 | DistinctionsDynamics.ReciprocalClosure |
| 1.18 · Supported comparison | D.13 | 9 | See text or cited result |
| 1.19 · Comparison maps and their round trip | D.14 | 9 | See text or cited result |
| 1.20 · Correlation order and pulled reference | D.15 | 10 | See text or cited result |
| 1.21 · General commuting-family account | N.4 | 10 | See text or cited result |
| 1.22 · Tensor cut | D.16 | 10 | See text or cited result |
| 1.23 · Universal preservation on a cut | D.17 | 10 | See text or cited result |
| 1.24 · Native action and exchange rate | D.19 | 10 | See text or cited result |
| 1.25 · Differential and single-family flow | D.40 | 11 | See text or cited result |
| 1.26 · Binary action | D.35 | 11 | See text or cited result |
| 1.27 · Activity and recurrence | D.20 | 11 | See text or cited result |
| 1.28 · Generator characterisation | D.21 | 11 | See text or cited result |
| 1.29 · Scale and conjugation | S.22 | 11 | See text or cited result |
| 2.1 · Cost exchange and the local equation | D.23 | 12 | DistinctionsDynamics.JointStability, DistinctionsDynamics.Preservation, DistinctionsDynamics.RelationalClosure, DistinctionsDynamics.RootLift |
| 2.2 · Global continuation through changes of marginal rank | D.42 | 13 | DistinctionsDynamics.JointStability, DistinctionsDynamics.RootLift |
| 2.2a · A participating family gains an occupied level | N.10 | 15 | See text or cited result |
| 2.3 · Stability without a common support | O.66 | 15 | DistinctionsDynamics.JointStability |
| 2.4 · Native spectral comb | M.12 | 17 | See text or cited result |
| 2.5 · Finite invariant subalgebras | S.23 | 17 | See text or cited result |
| 3.1 · Least-cost completion and Legendre potential | D.4 | 18 | See text or cited result |
| 3.2 · Covariance of the cost slope | S.3 | 19 | See text or cited result |
| 3.3 · Conditioning on one fibre | N.2 | 19 | See text or cited result |
| 3.4 · Conditioning on all fibres | N.3 | 20 | See text or cited result |
| 3.5 · Work and displacement | D.22 | 20 | See text or cited result |
| 3.6 · Density balance and cost-null motion | D.24 | 20 | See text or cited result |
| 3.7 · A scalar budget does not determine motion | S.2 | 21 | See text or cited result |
| 3.8 · Correlation across resolutions | O.20 | 22 | See text or cited result |
| 3.9 · Complete correlation budget | O.37 | 22 | See text or cited result |
| 3.10 · Padding and boundary ledgers | D.18 | 22 | See text or cited result |
| 3.11 · Overlapping correlation account | D.25 | 23 | See text or cited result |
| 4.1 · Covariant generators from the state alone | S.20 | 24 | DistinctionsDynamics.RootSelection |
| 4.2 · Spectrally weighted Haar means | S.30 | 24 | See text or cited result |
| 4.3 · No fully covariant tensor cut | S.21 | 24 | See text or cited result |
| 4.4 · Relational selection criterion | R.25 | 24 | See text or cited result |
| 4.5 · The algebra retained by a conditional history | R.26 | 25 | See text or cited result |
| 4.6 · A boundary selected by discrimination | R.27 | 26 | See text or cited result |
| 4.7 · Finest primitive-compatible cut | R.28 | 27 | See text or cited result |
| 4.8 · Normalised exchange | D.26 | 28 | See text or cited result |
| 4.9 · Partial-swap account | D.31 | 29 | See text or cited result |
| 4.10 · Identification of pair exchange on a specified cut | D.43 | 29 | DistinctionsDynamics.Identification, DistinctionsDynamics.PairRecovery |
| 4.11 · Finite test with unknown matching | N.5 | 31 | DistinctionsDynamics.Identification, DistinctionsDynamics.PairRecovery |
| 4.12 · A finite-extent test of pair orientation | D.44 | 33 | DistinctionsDynamics.FiniteReport, DistinctionsDynamics.PersistentWeb, DistinctionsDynamics.Separation |
| 4.12a · Independent blank extensions | N.11 | 34 | See text or cited result |
| 4.12b · A correlated extension with a persistent leading pair | N.12 | 35 | See text or cited result |
| 4.12c · Change of the dominant pair | N.13 | 36 | See text or cited result |
| 4.12d · Isolation of product instants | N.14 | 36 | See text or cited result |
| 4.13 · Reciprocal native encounters with equal scalar accounts | R.49 | 37 | DistinctionsDynamics.ReciprocalRegistration |
| 4.14 · Equal cost histories at the same extent | N.15 | 39 | See text or cited result |
| 5.1 · Native midpoint interpolation | R.29 | 40 | See text or cited result |
| 5.2 · Full native-orbit reachability | R.36 | 41 | DistinctionsDynamics.NativeResponse, DistinctionsDynamics.ProcessSelection |
| 5.3 · Complete invariants and fixed readings | R.37 | 43 | See text or cited result |
| 5.4 · Sharp native reading range | R.38 | 43 | See text or cited result |
| 5.5 · Flat-tail maximal-abelian realisation | R.43 | 45 | See text or cited result |
| 5.6 · Maximum native activity and its complete directions | R.39 | 46 | See text or cited result |
| 5.7 · Native extent infimum and finite-word nonattainment | R.40 | 49 | See text or cited result |
| 5.8 · Complete fixed-cost one-act range on a two-level stage | R.47 | 51 | Plane |
| 6.1 · Non-entailment of a designated next reading | R.41 | 55 | See text or cited result |
| 6.2 · Binary activation and its exceptional case | R.50 | 59 | DistinctionsDynamics.NativeActivation |
| 6.3 · Constructive activation and paired successors | R.51 | 60 | DistinctionsDynamics.NativeActivation |
| 6.4 · Departure from an occupied ready subspace | R.52 | 61 | See text or cited result |
| 6.5 · Correct labels and input overlap | R.53 | 61 | See text or cited result |
| 6.6 · State-and-cut selection obstruction | R.54 | 62 | DistinctionsDynamics.NativeActivation, DistinctionsDynamics.RootSelection |
| 6.7 · Confluence of commuting or nested native families | R.42 | 63 | See text or cited result |
| 6.8 · Exact simultaneous local solution | R.55 | 66 | See text or cited result |
| 6.9 · Equal scalar accounts and different joint laws | R.56 | 66 | See text or cited result |
| 6.10 · Maximal common Heisenberg algebra | R.57 | 68 | See text or cited result |
| 6.11 · Dependency and normalisation | R.24 | 71 | See text or cited result |
