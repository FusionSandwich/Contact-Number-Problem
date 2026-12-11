# Lean source audit: prohibited mechanisms, module discovery, and statement drift

Static inspection found no active occurrence of the requested prohibited mechanisms and no change to a geometric constant, endpoint hypothesis, or mathematical conclusion in the compared source. This is a source-level conclusion, not a substitute for kernel compilation or for validating the six external mathematical hypotheses. The separate build and axiom audit must determine those results.

## Coverage and method

The comparison covers 557 old and 558 new `.lean` files, including `lakefile.lean` and the new `EndpointAudit.lean`. The four library roots contain 556 modules. `.lake` and `deps` directories are pruned before traversal. Every file has a SHA-256 entry in `inventory.json`. There are 197 files with differing decoded text including line endings, and 197 files with actual line-content patch hunks. The only added file is `EndpointAudit.lean`; no file is removed.

The script removes nested comments while retaining offsets, compares normalized theorem headers including binder hypotheses, and compares complete definition, abbreviation, instance, inductive and structure bodies. Command contexts, including imports, namespace/section declarations, variables, attributes and options, are compared too. It does not infer equivalence from unchanged theorem names. Inline attributes and the five indented theorem declarations in `ActualSparseLocalPricesNumerics.lean` are included. The duplicate old/new indented-candidate list is retained as coverage evidence.

All 13 embedded mutation tests pass. They include an altered conclusion with the same theorem name, an added hypothesis, a changed definition RHS, a changed structure field, changed section variables, an attributed/indented theorem, and Unicode subtype delimiters. Proof-body-only changes are intentionally ignored for theorems; definition proof components are retained for inspection.

## Prohibited mechanisms and all options

All five requested-term hits are comments. No active `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, or `debug.skipKernelTC` occurrence was found. Every hit, including comments, appears below and in `forbidden_hits.txt` / `.json`. `#print axioms` commands in the endpoint are inspection commands, not axiom declarations.

| File and line | Term | Classification |
|---|---|---|
| `Chain3D/PaperBHalesAdmission.lean:9` | `axiom` | comment |
| `Chain3D/PaperBHalesAdmission.lean:160` | `axiom` | comment |
| `PaperBCompletion/ActualDartRegionInjectiveMeshStep.lean:6` | `axiom` | comment |
| `PaperBCompletion/ActualGlobalHoleAdmission.lean:14` | `axiom` | comment |
| `PaperBCompletion/ActualWholeWalkPerimeterInput.lean:6` | `axiom` | comment |

All 324 option occurrences are listed with file, line and complete source line in `set_options.txt` / `.json`: 210 `maxHeartbeats`, 114 `maxRecDepth`. These change elaboration resource limits, not kernel trust. No checking-weakening option was found.

## Lake module discovery and imports

The lakefile is byte-identical in both Git trees. Its default library target has `.submodules` globs for `Chain3D`, `PaperBCompletion`, `PaperBSplitWheel`, and `PaperBUniform`. All 556 library module paths fall under these globs. No local import is unresolved. Mathlib and Lake imports are external declared dependencies; this source audit does not inspect their implementation trees.

The endpoint import closure contains 554 library modules plus `EndpointAudit` itself. Every local dependency in that closure is covered by the default target. `EndpointAudit.lean` is outside the four roots and must be checked by the separate explicit `lake env lean EndpointAudit.lean` invocation. Two library modules are outside the endpoint closure but remain in the default target: `PaperBCompletion.ActualMarkedGlobalLens`, `PaperBUniform.IntermediateArcs`.

## Statement and definition findings

**Corrected description.** The literal description “proof-only edits; no statements changed” is too broad. Five existing theorem headers have source changes, four private helper theorems were added, and definitions have modifiers/API qualifications or proof-component edits. The changes inspected below preserve the intended mathematics; they should be described as compatibility edits preserving mathematical statements, with the explicit exceptions enumerated. The accompanying compatibility notes now reflect this distinction.

| Existing theorem header: new location | Source change and interpretation |
|---|---|
| `PaperBCompletion/ActualDartRightTransportIndices.lean:51` `rightTransport_successor_neighbor` | Graph adjacency symmetry witness: `.symm` → `.adj_symm`; a proof in a subtype argument changes name, with the same underlying neighbor. |
| `PaperBCompletion/ActualLensRegionAssignmentWitness.lean:20` `assignment_terminal_midpoint_witness` | The same adjacency-proof API rename in the two subtype arguments of `hgap`. |
| `PaperBUniform/OpenWheelManyTransfer.lean:55` `real_panel_length_sum` | Parentheses added around the sum summand; the mathematical summand remains `realHi i - realLo i`. |
| `PaperBUniform/SixEightDistorted.lean:205` `eight_paid_of_short_slot` | Two interval occurrences qualified `Icc` → `Set.Icc`; same real closed intervals. |
| `PaperBUniform/SixHexagonCapCorrection.lean:20` `cap_union_remainder_hexagon` | `univ` qualified as `Finset.univ`; the argument is already a finite set. |

| Added theorem: new location | Role |
|---|---|
| `PaperBUniform/OpenWheelManyCost.lean:134` `list_max_dominates_real` | Private elementary list/fold/cast proof helper; no new assumption. |
| `PaperBUniform/OpenWheelManyCost.lean:147` `mem_lift_nat` | Private elementary list/fold/cast proof helper; no new assumption. |
| `PaperBUniform/OpenWheelManyTransfer.lean:65` `foldl_max_cast_gen` | Private elementary list/fold/cast proof helper; no new assumption. |
| `PaperBUniform/OpenWheelManyTransfer.lean:74` `foldl_max_cast_zero` | Private elementary list/fold/cast proof helper; no new assumption. |

| Definition/abbreviation: new location | Entire-body comparison classification |
|---|---|
| `Chain3D/PaperBBallDecomposition.lean:22` `ballUnion` | Added `noncomputable`; type, data body and constants unchanged. |
| `Chain3D/PaperBBallDecomposition.lean:24` `clippedVoronoiCell` | Added `noncomputable`; type, data body and constants unchanged. |
| `Chain3D/PaperBCellUnion.lean:25` `bisectorPlane` | AffineSubspace proof-field API renamed `smul_vsub_vadd_mem` → `smul_vsub_vadd_mem'`; carrier formula unchanged. |
| `Chain3D/PaperBCellUnion.lean:87` `retainedBallUnion` | Added `noncomputable`; type, data body and constants unchanged. |
| `Chain3D/PaperBCellUnion.lean:221` `unitRetainedBallUnion` | Added `noncomputable`; type, data body and constants unchanged. |
| `Chain3D/PaperBSolidAngle.lean:33` `UnitDirections` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBCompletion/ActualCapSectorMeasureCone.lean:21` `capSectorUnit` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBCompletion/ActualCapSectorMeasureCone.lean:25` `capSectorBody` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBCompletion/ActualComplementaryTrace.lean:18` `complementarySphereArcPoint` | Subtype membership proof rewritten; point component unchanged. |
| `PaperBCompletion/ActualDartSidesCyclic.lean:92` `actualDartTerminalRightSectorRegion` | Adjacency-proof API rename `.symm` → `.adj_symm`; data arguments unchanged. |
| `PaperBCompletion/ActualFourDartOrbitEnumeration.lean:36` `fourDartOrbitEnumeration` | Bijection/cardinality proof rewritten; enumeration map unchanged. |
| `PaperBCompletion/ActualLensHalfMeasureGeometry.lean:31` `actualRLensHalfPos` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBCompletion/ActualLensHalfMeasureGeometry.lean:34` `actualRLensHalfNeg` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBCompletion/ActualRegionCapSectorsMeasure.lean:8` `regionAzimuthUnit` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBCompletion/ActualRegionCapSectorsMeasure.lean:11` `regionAzimuthBody` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBCompletion/ActualShortTriangleRegionsCoordinates.lean:78` `shortTriangleBasis` | Type namespace qualification `Basis` → `Module.Basis`; RHS unchanged. |
| `PaperBCompletion/QuadrilateralActualRegistration.lean:54` `quadNormalReflection` | RHS namespace qualification `reflection` → `Submodule.reflection`; same specified reflecting subspace. |
| `PaperBCompletion/SphericalQuadrilateralMeasureCanonical.lean:10` `canonicalNegativeSphericalTriangle` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBCompletion/SphericalQuadrilateralMeasureCanonical.lean:13` `canonicalMinorQuadrilateral` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBCompletion/SphericalTriangleMeasureGeometry.lean:13` `TriangleMeasureDirections` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBUniform/MarkedWheelGeometry.lean:111` `MarkedWheel.enumeration` | Added `Fin.snoc, Fin.last` to two proof simplifications; enumeration map unchanged. |
| `PaperBUniform/ParametricLensIntegral.lean:15` `paramLensBody` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBUniform/ParametricLensIntegral.lean:18` `paramLensCoordinates` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBUniform/ParametricLensIntegral.lean:21` `paramCartesianLens` | Added `noncomputable`; type, data body and constants unchanged. |
| `PaperBUniform/PhysicalSpokeTriangleInterior.lean:117` `activeSpokeBasis` | Type namespace qualification `Basis` → `Module.Basis`; RHS unchanged. |

The six external hypothesis proposition definitions, the endpoint theorem binders/conclusions, all 12 structure declarations, all four inductive declarations, and all 16 instance declarations have no detected statement/body change. The `bisectorPlane` definition uses a structure value with an API field-name update, as recorded above.

Context changes consist of additional imports, `open Classical` (including local `in`), two recursion limits, and closing two previously unclosed noncomputable sections. No section-variable or namespace meaning change was found. `actual_context_patch.txt` gives focused exact changed lines; the display diff in `source.patch` omits trailing whitespace and masks ten internal references in deleted comments. The hashes and declaration comparisons use the original bytes. Classical decidability affects proof witnesses, and its acceptance is determined by the independent kernel/axiom check.

## Reproduction and limits

Run the two standard-library Python scripts with the command in `execution_log.txt`. Outputs are `summary.json`, `inventory.json`, `forbidden_hits.*`, `set_options.*`, `declaration_deltas.json`, `context_deltas.json`, `candidate_statement_diffs.txt`, `imports.json`, `indented_candidates.json`, `source.patch`, and this report.

This auditor is a conservative source scanner, not a complete Lean parser or elaborator. API-rename equivalence was reviewed at source level. A changed imported dependency can affect elaboration even with identical source headers; the pinned dependency checkout and kernel build belong to the separate build audit. The old tree is a line-ending-preserving Git export. No claim about analytic validity, external-input truth/nonvacuity, manuscript consistency, numerical certificates, or publication readiness follows from this source audit.
