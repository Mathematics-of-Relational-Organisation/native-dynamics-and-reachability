# Lean sources for Volume III

This package contains 34 local modules. The [package manifest](../DEPENDENCIES.json) identifies each prerequisite by version and checksum. Build the full route with `make lean` at the manuscript root. The [proof guide](../proofs/README.md) explains the scope of the formal evidence.

The [module inventory](../proofs/modules.tsv) lists source locations across the route. A shared module lives in the earliest package required by all its users. Package location alone does not specify which book states a theorem. Use the [selected statements](../proofs/Statements.md) to match a declaration to its mathematical use.

The folders `Part1` through `Part6` form an inherited chain of imports. Their names and section numbers in source comments refer to the earlier organisation of the proofs. For this volume use the [result addresses](../proofs/addresses.tsv). A zero in the table means that this volume selects no declaration from that module for its statement index.

| Local source | Selected declarations here |
|---|---:|
| [DistinctionsDynamics.AutonomousProgram](DistinctionsDynamics/AutonomousProgram.lean) | 0 |
| [DistinctionsDynamics.ClockRecovery](DistinctionsDynamics/ClockRecovery.lean) | 0 |
| [DistinctionsDynamics.FiniteReport](DistinctionsDynamics/FiniteReport.lean) | 3 |
| [DistinctionsDynamics.FoundationCost](DistinctionsDynamics/FoundationCost.lean) | 0 |
| [DistinctionsDynamics.FoundationFlow](DistinctionsDynamics/FoundationFlow.lean) | 0 |
| [DistinctionsDynamics.FoundationGradient](DistinctionsDynamics/FoundationGradient.lean) | 0 |
| [DistinctionsDynamics.FoundationState](DistinctionsDynamics/FoundationState.lean) | 0 |
| [DistinctionsDynamics.GeneratorBinaryRegularity](DistinctionsDynamics/GeneratorBinaryRegularity.lean) | 0 |
| [DistinctionsDynamics.Identification](DistinctionsDynamics/Identification.lean) | 3 |
| [DistinctionsDynamics.JointStability](DistinctionsDynamics/JointStability.lean) | 4 |
| [DistinctionsDynamics.LinearClosure](DistinctionsDynamics/LinearClosure.lean) | 0 |
| [DistinctionsDynamics.NativeActivation](DistinctionsDynamics/NativeActivation.lean) | 4 |
| [DistinctionsDynamics.NativeConfluence](DistinctionsDynamics/NativeConfluence.lean) | 0 |
| [DistinctionsDynamics.NativeRecordTransfer](DistinctionsDynamics/NativeRecordTransfer.lean) | 0 |
| [DistinctionsDynamics.NativeResponse](DistinctionsDynamics/NativeResponse.lean) | 1 |
| [DistinctionsDynamics.PairRecovery](DistinctionsDynamics/PairRecovery.lean) | 1 |
| [DistinctionsDynamics.Part1.Foundations](DistinctionsDynamics/Part1/Foundations.lean) | 0 |
| [DistinctionsDynamics.Part2.Observer](DistinctionsDynamics/Part2/Observer.lean) | 0 |
| [DistinctionsDynamics.Part3.RenderedStructure](DistinctionsDynamics/Part3/RenderedStructure.lean) | 0 |
| [DistinctionsDynamics.Part4.MechanicsAndMatter](DistinctionsDynamics/Part4/MechanicsAndMatter.lean) | 0 |
| [DistinctionsDynamics.Part5.Cosmology](DistinctionsDynamics/Part5/Cosmology.lean) | 0 |
| [DistinctionsDynamics.Part6.StructuralBoundary](DistinctionsDynamics/Part6/StructuralBoundary.lean) | 0 |
| [DistinctionsDynamics.PersistentWeb](DistinctionsDynamics/PersistentWeb.lean) | 4 |
| [DistinctionsDynamics.Preservation](DistinctionsDynamics/Preservation.lean) | 3 |
| [DistinctionsDynamics.ProcessSelection](DistinctionsDynamics/ProcessSelection.lean) | 3 |
| [DistinctionsDynamics.ReciprocalClosure](DistinctionsDynamics/ReciprocalClosure.lean) | 3 |
| [DistinctionsDynamics.ReciprocalRegistration](DistinctionsDynamics/ReciprocalRegistration.lean) | 3 |
| [DistinctionsDynamics.RelationalClosure](DistinctionsDynamics/RelationalClosure.lean) | 2 |
| [DistinctionsDynamics.Resolution](DistinctionsDynamics/Resolution.lean) | 0 |
| [DistinctionsDynamics.ResponseClasses](DistinctionsDynamics/ResponseClasses.lean) | 0 |
| [DistinctionsDynamics.RootLift](DistinctionsDynamics/RootLift.lean) | 5 |
| [DistinctionsDynamics.RootSelection](DistinctionsDynamics/RootSelection.lean) | 3 |
| [DistinctionsDynamics.Separation](DistinctionsDynamics/Separation.lean) | 3 |
| [Plane](relay/Plane.lean) | 11 |
