# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the analytic part of the
proof, and the assembly. The folder is the source directory of two Lake libraries; the module
`T31.R5.Finish` is the file `T31/R5/Finish.lean`.

| Path | Contents |
| --- | --- |
| [T31](T31) | The proof of the theorem for 31 points: 1,565 modules with 129,309 lines, written to be read. 1,264 of them lie directly in this folder and the others in the subfolders `Ball`, `CAP`, `Core`, `Pilot`, `R5` and `R6`. The table below sorts them by topic. |
| `T31/Certificates` | The data modules of the certificates. They belong to the same library, but they are not stored in this folder: `Certificates/unpack.py` writes them there from the archives of the release. See [Certificates/README.md](../Certificates/README.md). |
| [T31Reader.lean](T31Reader.lean) | The reader of the number files of the certificates. It only produces definitions and theorems for the kernel, which checks each of them. Lake compiles this module to native code (`precompileModules`), because it reads large files; it is not a part of the argument. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the theorem
`Thomson31Points.thomson_31_points` from `T31.Solve.final31` in [T31/Final31.lean](T31/Final31.lean).

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel
proves by evaluating the checker; the soundness theorem of the checker turns this into a statement
on real numbers. No file uses `native_decide`, `sorry` or an additional axiom.

## The modules of T31

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf); its Table 7
gives the theorem and the file for each statement of the text. The names of the modules are not
systematic. The table therefore names for each topic the modules to begin with, and the list at the end
of this page contains all modules of each topic. Theorem names are given without the prefix `T31` of
their namespace, except for names in the namespaces `G16` and `Cert`, which have no such prefix.

| Topic | Modules | Lines | Contents, and where to begin |
| --- | ---: | ---: | --- |
| 1. Model, statement, minimizers | 6 | 566 | Sections 1 to 3 and 13. Configurations and the energy ([Model](T31/Model.lean)), the statement of the theorem ([Showcase31](T31/Showcase31.lean)), existence of a minimizer (`exists_minimizer`, [Minimizer](T31/Minimizer.lean)), the equations of equilibrium (`stationary_of_minimizes`, [Stationary](T31/Stationary.lean)), and the end of the proof ([Conclusion](T31/Conclusion.lean), `Solve.final31` in [Final31](T31/Final31.lean)). |
| 2. General arithmetic | 9 | 2,034 | Section 2.4. Packed natural numbers, interval arithmetic and positive semidefinite matrices ([CAP.Core.Packed](T31/CAP/Core/Packed.lean), [CAP.Interval.Kernel](T31/CAP/Interval/Kernel.lean), [Ball.MatrixSound](T31/Ball/MatrixSound.lean)). |
| 4. The configuration | 15 | 1,500 | Section 4. The ten numbers and the solution of the ten equations near them (`Orbit.exists_unique_reference`, [OrbitRoot](T31/OrbitRoot.lean)), its energy and inner products (`Orbit.energy_bounds`, `Orbit.gram_close`, [OrbitValues](T31/OrbitValues.lean)). The rational data are in [OrbitData](T31/OrbitData.lean). |
| 5a. Comparison near the configuration | 16 | 1,949 | Sections 5.1 to 5.3. The alignment (`Ball.gram_aligned`, [Ball.Align](T31/Ball/Align.lean)), the identity for the energies (`Ball.force_identity`, [Ball.Force](T31/Ball/Force.lean)), and the combination of the inequalities (`Ball.duel`, [Ball.Duel](T31/Ball/Duel.lean)). |
| 5b. Certificate of the comparison | 65 | 4,497 | Sections 5.4 and 5.5. The matrices and polynomials of the three families (modules `R5.A…`, `R5.B7…`, `R5.W6…`), the comparison (`Ball.Cert.ball_sound`, [R5.Finish](T31/R5/Finish.lean); `Ball.Cert.families`, [R5.End](T31/R5/End.lean)), and the form for a box (`Ball.Cert.Packed.exterior`, [R5.Packed](T31/R5/Packed.lean)). |
| 6a. Harmonic bounds | 5 | 513 | Section 6.1. Legendre polynomials, the addition theorem for spherical harmonics, and lower bounds for sums over all pairs of points (`series_pairs`, [Harmonic](T31/Harmonic.lean)). |
| 6b. Distances | 136 | 13,482 | Sections 6.2 to 6.4. Bounds with marked points: the least distance (`Two.separation31`, [Separation31](T31/Separation31.lean)), the ball in the convex hull (`Two.support31`, [Support31](T31/Support31.lean)), long edges (`Two.longest31`, [Longest31](T31/Longest31.lean); `Two.side16_31`, [Side31](T31/Side31.lean)), and short pairs (`Two.exposure31`, [Exposure31](T31/Exposure31.lean)). The data are in the modules of this topic. |
| 7. The triangulation of the convex hull | 85 | 7,589 | Section 7. The convex hull as a triangulation of the sphere (`CaseGeometry.boundary_facets`, [HullFacetSets](T31/HullFacetSets.lean)), no vertex of degree three (`noThree31`, [NoThree31](T31/NoThree31.lean)), three-cycles are faces (`CaseGeometry.Faceted.facial`, [Facial](T31/Facial.lean)), two adjacent faces (`turn_sign`, [FanEdge](T31/FanEdge.lean); `eligible_unique`, [Crossing](T31/Crossing.lean)), common neighbours (`common_of_min`, [R6.Pair31](T31/R6/Pair31.lean)), and the summary [Geometry31](T31/Geometry31.lean). |
| 8a. Energy bound for a fixed triangulation | 11 | 1,286 | Sections 8.1 and 8.2. The inequality (`Face.Price.hull_bound`, [HullEnergy](T31/HullEnergy.lean)) and the bound for the function of one face on a cell (`Face.Branch.cell_lower`, [CellLower](T31/CellLower.lean)). |
| 8b. Adjacent vertices of degree four | 28 | 2,118 | Section 8.3. The checker for the two adjacent stars and the bound (`Quad.sufficient`, [QuadConclude](T31/QuadConclude.lean); `test2_31`, [Test2](T31/Test2.lean)). |
| 9a. Large degrees | 138 | 5,345 | Section 9.2. Degrees at most eight (`degree31`, [R6.P11](T31/R6/P11.lean)) and at most one vertex of degree eight (`eights31`, [R6.P12](T31/R6/P12.lean)). The certificates are described in [R6.Degrees](T31/R6/Degrees.lean); the modules with a final `N`, `T` or `E`, with or without a digit, contain the parts of the three certificates. |
| 9b. The classes | 7 | 767 | Section 9.3. The numbers of vertices of each degree and the list of the classes that remain (`Census.classify`, [Exclusions15](T31/Exclusions15.lean)). |
| 9c. Words around a vertex | 46 | 3,599 | Sections 9.1 and 9.3. The checker for the sum of the corner numbers at a vertex, for all words and all lengths of the edges at the vertex ([Finish13](T31/Finish13.lean), [Path13](T31/Path13.lean), [SlipList](T31/SlipList.lean)). |
| 9d. Certificates of the classes | 135 | 13,899 | Section 9.3. The faces and stars of the 388 certificates and their results: excluded classes and prices (`G16.Bridge.negative31`, `G16.Bridge.positive31`, [Rates31](T31/Rates31.lean)). The tables for all pairs of adjacent faces at a vertex are in [G1Clear](T31/G1Clear.lean) and [G1Complete](T31/G1Complete.lean), and the list of the certificates in [Signed31](T31/Signed31.lean). |
| 10a. The checker for the function of a face | 134 | 11,021 | Sections 8.2, 9.1 and 10.2. Lower bounds for the function of a face for all lengths of its sides, with interval arithmetic for many cells at once ([Alg16](T31/Alg16.lean), [Interval16](T31/Interval16.lean), [Combine16](T31/Combine16.lean), [Trial16](T31/Trial16.lean)). The tables of the search, of the labels and of the classes use it. |
| 10b. The three tables of the faces | 34 | 1,145 | Sections 10.2 and 11.2. The values of the faces for the search (`G16.ProdA.delivered`, [FinalA](T31/FinalA.lean)) and the two tables for the labels (`G16.ProdB.delivered`, [FinalB](T31/FinalB.lean); `G16.ProdC.delivered`, [FinalC](T31/FinalC.lean)). |
| 10c. Partial triangulations and the steps of the search | 33 | 2,735 | Section 10. The state of the search as natural numbers, the reasons to stop, and the first soundness theorem ([Core.Model](T31/Core/Model.lean), [Discharge](T31/Discharge.lean)). |
| 10d. Many branches at once | 101 | 8,741 | Section 10.4. The program that treats many partial triangulations with one operation, with the tables of faces and stars, and the proof that it agrees with the steps of the search ([Candidates](T31/Candidates.lean), [CapacityAll](T31/CapacityAll.lean), [StarNet](T31/StarNet.lean), [Route](T31/Route.lean)). |
| 10e. Holes, first star and mirror image | 25 | 2,809 | Sections 10.1 and 10.3. The third vertex at a hole (`Search.Surface.same_hole`, [GeoTopo](T31/GeoTopo.lean)), the choice of the first vertex (`Search.Surface.pickSeed`, [GeoSelect](T31/GeoSelect.lean)), and the starting words (`Search.Surface.rootCoverage`, [GeoRoot](T31/GeoRoot.lean)). |
| 10f. Search with prices of the stars | 35 | 4,249 | Section 10.2. The program that also counts the prices of the words, and its connection with the certificates of the classes ([OptEnd](T31/OptEnd.lean), [WildContract](T31/WildContract.lean), [BillBlock](T31/BillBlock.lean)). |
| 10g. The results of the search | 47 | 4,088 | Section 10.4. The pieces of the search are joined for one class (`Solve.classify`, [Pilot.Surface](T31/Pilot/Surface.lean)) and for all classes (`Solve.Prepaid.finalSearch`, [Pilot.AllPaid](T31/Pilot/AllPaid.lean)). `Solve.Sealed71.component` in [Pilot.G2Done71](T31/Pilot/G2Done71.lean) derives the theorem from the statement on the last 835 triangulations. |
| 11. Single triangulations | 53 | 3,127 | Section 11. The bounds with one label and with mixtures of labels for each vertex (`Labels.Plain.deletes`, [PlainDeletes](T31/PlainDeletes.lean); `Labels.Mix.deletes`, [MixedProof](T31/MixedProof.lean)), all stored triangulations (`Exit6.inRoute`, [PublicShelf](T31/PublicShelf.lean)) and the list of the 835 that remain (`Exit6.end_order`, [End835](T31/End835.lean)). |
| 12a. Boxes: the inequality and the arithmetic | 272 | 18,836 | Section 12. The data of a box (`Cert.Data`, [Check](T31/Check.lean)) and their connection with the chords ([BillFields](T31/BillFields.lean)), the bounds at the edges and at the pairs that are not edges, for many of them at once ([ColumnEnd](T31/ColumnEnd.lean), [FixInvoice](T31/FixInvoice.lean), [DensePaid](T31/DensePaid.lean)). |
| 12b. Boxes: the function of a face on a grid | 108 | 12,262 | Section 12.2. Lower bounds of the angles and of the function of a face at the nodes of a grid, the step from the nodes to all lengths in a box ([NodeLower9](T31/NodeLower9.lean)), and the lower bound for the energy in the box (`Node.lowerSum9`, [FaceSum9](T31/FaceSum9.lean)). |
| 12c. Assembly of the boxes and of the proof | 21 | 1,152 | Sections 12.2 and 13. The bound for one box is turned into the statement on congruence (`Assembly.Production.pay9`, [Payment9](T31/Payment9.lean)), all boxes (`Settlement8.paid`, [AllBills8](T31/AllBills8.lean)), the list of the triangulations with their boxes ([AllRoutes8](T31/AllRoutes8.lean)), and the parts of the theorem as named statements ([R6.Assembly](T31/R6/Assembly.lean), [R6.Ledger](T31/R6/Ledger.lean)). |

## Parts of the certificates

The archives of the release have six parts. The modules that contain their checkers are in the
following topics.

| Part | Contents | Topics |
| --- | --- | --- |
| Stars | the certificates for the classes, that is the tables of the faces and the words around a vertex, and the prices | 9b, 9c, 9d |
| Faces | the three tables for the values of a face | 10a, 10b |
| Search | the searches through the partial triangulations | 10c to 10g |
| Triangulations | the bounds for the triangulations that the search leaves, and the lists of the boxes for the last 835 | 11, 12c |
| Boxes | the 2,903 boxes, and the tables of lower bounds for the function of a face that all boxes use | 12a, 12b |
| Other | the reference configuration, the comparison near it, the vertices of large degree, and the remaining small certificates | 4, 5b, 8b, 9a |

## Names in the comments

| Name | Meaning |
| --- | --- |
| `P1` to `P30`, `A02`, `A04`, `A10`, `C01`, `C06` | Numbers of the statements and certificates in an earlier plan of the proof. They are not used in the text. |
| hull, `Faceted` | A triangulation of the sphere whose vertices are the points of a minimizer; the text calls it a hull triangulation (Section 7.1). |
| dart, tile, star, rim, spoke | A dart is an edge with a direction, a tile is a face, the star of a vertex consists of the faces at this vertex, the rim is the cycle of its neighbours, and the spokes are the edges from the vertex to them. |
| colour, hue, word | The colour of a vertex is a number that depends on its degree, and a word is the cyclic sequence of the colours of the neighbours (Section 9.1). A name that ends with `4` or `5` often belongs to the certificates with four or five colours, without or with a vertex of degree eight. |
| fee, price, bill, charge, debit, credit, toll | Amounts of energy that a face, a vertex or an edge contributes to a sum. Transfers have opposite signs at the two places that they connect. |
| contract, card | The statement of one certificate for a class: which words cost how much, and the budget of the class (Section 9.3). |
| lane | A part of a natural number with a fixed number of binary digits. One operation on the whole number acts on all lanes at once. |
| book, page, bank, tape, roster | Lists of stored data, usually packed in a few natural numbers. |
| guard | A bound that shows that the point under consideration is outside the region of the comparison in Section 5. |
| the 71 classes, the 835 triangulations | The classes of Table 5 in the text, and the triangulations that remain after Section 11. |
| `T28`, `Lean4CAP` | Two other projects from which some lemmas were adapted. |

## All modules by topic

<details>
<summary>1. Model, statement, minimizers (6 modules)</summary>

`Conclusion`, `Final31`, `Minimizer`, `Model`, `Showcase31`, `Stationary`

</details>

<details>
<summary>2. General arithmetic (9 modules)</summary>

`Ball.Dominant`, `Ball.Kernel`, `Ball.MatrixSound`, `Ball.Triangular`, `CAP.Core.Packed`, `CAP.Core.PackedLemmas`, `CAP.Interval.Ball`, `CAP.Interval.Kernel`, `R5.Force`

</details>

<details>
<summary>4. The configuration (15 modules)</summary>

`Anchor31`, `OrbitBounds`, `OrbitBox`, `OrbitCheck`, `OrbitData`, `OrbitDeriv`, `OrbitEnclose`, `OrbitKernel`, `OrbitLip`, `OrbitReal`, `OrbitRoot`, `OrbitSymmetry`, `OrbitValues`, `RootData`, `RootKernel`

</details>

<details>
<summary>5a. Comparison near the configuration (16 modules)</summary>

`Ball.Align`, `Ball.Align0`, `Ball.Bern`, `Ball.Bits`, `Ball.Charge`, `Ball.Curve`, `Ball.Data`, `Ball.Duel`, `Ball.Endpoint`, `Ball.Force`, `Ball.Frame`, `Ball.Guard`, `Ball.Halves`, `Ball.RCheck`, `Ball.Slot`, `Ball.Sound`

</details>

<details>
<summary>5b. Certificate of the comparison (65 modules)</summary>

`R5.A1`, `R5.ACharts`, `R5.ADone`, `R5.ALink`, `R5.APSD`, `R5.APairs11`, `R5.APairs14`, `R5.APairs17`, `R5.APairs20`, `R5.APairs23`, `R5.APairs26`, `R5.APairs29`, `R5.APairs5`, `R5.APairs8`, `R5.B`, `R5.B7Charts`, `R5.B7Done`, `R5.B7Link`, `R5.B7PSD`, `R5.B7Pairs0`, `R5.B7Pairs12`, `R5.B7Pairs15`, `R5.B7Pairs18`, `R5.B7Pairs21`, `R5.B7Pairs24`, `R5.B7Pairs27`, `R5.B7Pairs3`, `R5.B7Pairs6`, `R5.B7Pairs9`, `R5.Bind`, `R5.C`, `R5.D`, `R5.End`, `R5.Finish`, `R5.G`, `R5.K`, `R5.Meta`, `R5.P1`, `R5.P2`, `R5.P3`, `R5.P4`, `R5.Packed`, `R5.Poly`, `R5.R`, `R5.Range`, `R5.Receipt`, `R5.S`, `R5.Semantic`, `R5.Slot`, `R5.SlotK`, `R5.SlotS`, `R5.W6Charts`, `R5.W6Done`, `R5.W6Link`, `R5.W6PSD`, `R5.W6Pairs0`, `R5.W6Pairs12`, `R5.W6Pairs15`, `R5.W6Pairs18`, `R5.W6Pairs21`, `R5.W6Pairs24`, `R5.W6Pairs27`, `R5.W6Pairs3`, `R5.W6Pairs6`, `R5.W6Pairs9`

</details>

<details>
<summary>6a. Harmonic bounds (5 modules)</summary>

`Harmonic`, `ZonalAddition`, `ZonalFeatures`, `ZonalLegendre`, `ZonalRotation`

</details>

<details>
<summary>6b. Distances (136 modules)</summary>

`Bounds`, `CapBase`, `Exposure31`, `ExposureBasic`, `ExposureCase0`, `ExposureCase1`, `ExposureCase10`, `ExposureCase11`, `ExposureCase12`, `ExposureCase13`, `ExposureCase14`, `ExposureCase15`, `ExposureCase2`, `ExposureCase3`, `ExposureCase4`, `ExposureCase5`, `ExposureCase6`, `ExposureCase7`, `ExposureCase8`, `ExposureCase9`, `ExposureData`, `LeastSpread`, `LongNormal`, `LongPair`, `LongSide`, `LongSound`, `LongStep`, `Longest31`, `PlaneA0`, `PlaneA1`, `PlaneA10`, `PlaneA11`, `PlaneA12`, `PlaneA13`, `PlaneA2`, `PlaneA3`, `PlaneA4`, `PlaneA5`, `PlaneA6`, `PlaneA7`, `PlaneA8`, `PlaneA9`, `PlaneC0`, `PlaneC1`, `PlaneC2`, `PlaneC3`, `PlaneC4`, `PlaneC5`, `PlaneC6`, `PlaneL0`, `PlaneL1`, `PlaneL2`, `PlaneL3`, `PlaneL4`, `PlaneL5`, `PlaneL6`, `R6.Dis`, `R6.Dis523`, `R6.Dis526`, `R6.Dis527`, `R6.Dis528`, `R6.Disjoint`, `R6.Gain`, `Sep478`, `Sep505`, `Sep515`, `Sep518`, `Sep519`, `SepBase`, `SepStep`, `Separation31`, `SeriesA`, `SeriesC`, `SeriesL`, `Side31`, `SpreadPlane`, `StepsA`, `StepsC`, `StepsL`, `Support31`, `TriCert`, `TriData31`, `TwoBound`, `TwoBoxes`, `TwoCap`, `TwoCells`, `TwoChecks`, `TwoExpose`, `TwoExposure`, `TwoFeature`, `TwoFour`, `TwoFourBase`, `TwoFourCell`, `TwoFourEnergy`, `TwoFourFree`, `TwoFourPair`, `TwoGram`, `TwoGramTable`, `TwoHeight`, `TwoLane`, `TwoLegendre`, `TwoLegendreTable`, `TwoLift`, `TwoMarkShift`, `TwoMarks`, `TwoNode`, `TwoNormal`, `TwoPack`, `TwoPackSound`, `TwoPair`, `TwoPairMain`, `TwoPairReal`, `TwoPairRel`, `TwoPairScal`, `TwoPlane`, `TwoPoly`, `TwoPolySound`, `TwoRad4`, `TwoRadial`, `TwoRadialTable`, `TwoShift`, `TwoShiftPoly`, `TwoSide`, `TwoSideSound`, `TwoStep`, `TwoStrip`, `TwoStripSound`, `TwoSupport`, `TwoTab`, `TwoTabSound`, `TwoTable`, `TwoTableMain`, `TwoTableSound`, `TwoThree`, `TwoTri`, `TwoTriSound`

</details>

<details>
<summary>7. The triangulation of the convex hull (85 modules)</summary>

`Corners`, `Crossing`, `DiskCone`, `DiskCount`, `DiskFlow`, `DiskMetric`, `DiskPlane`, `Eligible`, `Facial`, `FanEdge`, `FanPlane`, `FanUnique`, `FourLink`, `FourPatch`, `FourRim`, `FourRing`, `Geometry31`, `GeometryHullInterior`, `GlobalAtlas`, `GlobalContract`, `GlobalDarts`, `GlobalHull`, `HullBoundarySimplex`, `HullBoundaryTiles`, `HullCircleCoordinates`, `HullCircularGaps`, `HullCircularOrder`, `HullCliqueBasis`, `HullCliqueTile`, `HullCounts`, `HullDartEncoding`, `HullDartMap`, `HullEdgeIncidence`, `HullEdgeNeighborhood`, `HullEdgesDisjoint`, `HullEulerColors`, `HullEulerInequality`, `HullEulerPhysical`, `HullEulerSectors`, `HullFaceSupport`, `HullFacetIntersections`, `HullFacetPivot`, `HullFacetSets`, `HullFanCoordinates`, `HullFanCover`, `HullFanOverlap`, `HullLinkCycle`, `HullLinkSuccessor`, `HullLowerDegree`, `HullMask`, `HullMeshConnected`, `HullNeighborAzimuth`, `HullNeighborhoodCycle`, `HullOrientedSides`, `HullPhysicalAngles`, `HullPlanarFan`, `HullPolygonTiles`, `HullRadialProjection`, `HullSecondTriangle`, `HullShortestSector`, `HullSignedAtlas`, `HullSupportingCells`, `HullTangentFrame`, `HullTangentSectors`, `HullTileCones`, `HullTileIntersections`, `HullTriangularShell`, `Mask`, `Match31`, `NoThree31`, `PhysicalFace`, `PhysicalOrientation`, `PhysicalPairedFace`, `R6.Angles`, `R6.Cap`, `R6.Expose`, `R6.Frame`, `R6.Pair31`, `Star`, `TileCount`, `TileSum`, `TriAngles`, `TriEnergy`, `TriJoin`, `TriStar`

</details>

<details>
<summary>8a. Energy bound for a fixed triangulation (11 modules)</summary>

`CellLower`, `Charge`, `ChargeSum`, `ChordCurvature`, `ChordJet`, `FaceAngle`, `FaceCell`, `FaceCos`, `HullEnergy`, `P16Real`, `PriceForm`

</details>

<details>
<summary>8b. Adjacent vertices of degree four (28 modules)</summary>

`QuadAngle`, `QuadAxes`, `QuadBands`, `QuadBatch`, `QuadBox`, `QuadBoxSound`, `QuadCalc`, `QuadCheck`, `QuadConclude`, `QuadData`, `QuadDone0`, `QuadDone1`, `QuadDone2`, `QuadDone3`, `QuadGeom`, `QuadGrad`, `QuadLocal`, `QuadMv`, `QuadNonedge`, `QuadOutside`, `QuadParts`, `QuadPatchCost`, `QuadPlane`, `QuadRadial`, `QuadTest`, `QuadTotal`, `QuadTree`, `Test2`

</details>

<details>
<summary>9a. Large degrees (138 modules)</summary>

`R6.AnglesPack`, `R6.Blocks`, `R6.Checks`, `R6.Cost`, `R6.CoverE`, `R6.CoverE0`, `R6.CoverE1`, `R6.CoverE2`, `R6.CoverE3`, `R6.CoverN`, `R6.CoverN0`, `R6.CoverN1`, `R6.CoverT`, `R6.CoverT0`, `R6.CoverT1`, `R6.CoverT2`, `R6.CoverT3`, `R6.Degrees`, `R6.Express`, `R6.FacesE`, `R6.FacesN`, `R6.FacesT`, `R6.Fan`, `R6.FastPoint`, `R6.Fence`, `R6.Fetch`, `R6.Fit`, `R6.Fold`, `R6.Forest`, `R6.Fraction`, `R6.GateE4`, `R6.GateE5`, `R6.GateE6`, `R6.GateE7`, `R6.GateE8`, `R6.GateN4`, `R6.GateN5`, `R6.GateN6`, `R6.GateT4`, `R6.GateT5`, `R6.GateT6`, `R6.GateT7`, `R6.GateT8`, `R6.Grid`, `R6.HarmE`, `R6.HarmN`, `R6.HarmT`, `R6.KGate`, `R6.KeysE`, `R6.KeysE0`, `R6.KeysE1`, `R6.KeysN`, `R6.KeysN0`, `R6.KeysT`, `R6.KeysT0`, `R6.KeysT1`, `R6.Knots`, `R6.Kron`, `R6.Lanes`, `R6.Leg35`, `R6.Market`, `R6.Maximum`, `R6.Order`, `R6.Outer`, `R6.OuterBound`, `R6.OuterE`, `R6.OuterN`, `R6.OuterT`, `R6.P11`, `R6.P12`, `R6.PassedE`, `R6.PassedN`, `R6.PassedT`, `R6.Patch`, `R6.PayE`, `R6.PayE0`, `R6.PayE1`, `R6.PayE2`, `R6.PayE3`, `R6.PayN`, `R6.PayN0`, `R6.PayN1`, `R6.PayT`, `R6.PayT0`, `R6.PayT1`, `R6.PayT2`, `R6.Pieces`, `R6.PlanE`, `R6.PlanN`, `R6.PlanT`, `R6.PlaneE`, `R6.PlaneN`, `R6.PlaneT`, `R6.Point`, `R6.PointsE`, `R6.PointsE0`, `R6.PointsE1`, `R6.PointsE2`, `R6.PointsE3`, `R6.PointsE4`, `R6.PointsE5`, `R6.PointsE6`, `R6.PointsE7`, `R6.PointsE8`, `R6.PointsN`, `R6.PointsN0`, `R6.PointsN1`, `R6.PointsN2`, `R6.PointsT`, `R6.PointsT0`, `R6.PointsT1`, `R6.PointsT2`, `R6.PointsT3`, `R6.PointsT4`, `R6.PointsT5`, `R6.RadFee`, `R6.RailsE`, `R6.RailsE0`, `R6.RailsE1`, `R6.RailsN`, `R6.RailsN0`, `R6.RailsT`, `R6.RailsT0`, `R6.Range`, `R6.Ready`, `R6.RingSum`, `R6.Scatter`, `R6.Slices`, `R6.Spans`, `R6.Stars`, `R6.Surface`, `R6.TreesN`, `R6.Vector`, `R6.VerifiedE`, `R6.VerifiedN`, `R6.VerifiedT`, `R6.Wheel`, `RateMono`

</details>

<details>
<summary>9b. The classes (7 modules)</summary>

`Close15`, `Count15`, `Exclusions15`, `Ledger15`, `Redis14`, `Reduce14`, `Totals15`

</details>

<details>
<summary>9c. Words around a vertex (46 modules)</summary>

`AltLower`, `Baseline13`, `Bill13`, `Blend13`, `Budget13`, `Cash`, `ChordSound`, `Cycle13`, `Duty17`, `Fast17`, `Finish13`, `Forest13`, `Hull13`, `Layer13`, `Matrix13`, `Mean13`, `Pack13`, `Page13`, `Paid13`, `Parent13`, `Path13`, `Permute13`, `Pin13`, `Plan13`, `Project13`, `Proof13`, `Radial13`, `Radix13`, `Receipts`, `Rim13`, `Ring13`, `Roof13`, `Sample13`, `Sector13`, `Settlement`, `Share13`, `SharpSound`, `Short13`, `SlipF0`, `SlipF1`, `SlipList`, `Spin17`, `Spread13`, `Sprint13`, `Step13`, `Trade13`

</details>

<details>
<summary>9d. Certificates of the classes (135 modules)</summary>

`Accounted4`, `Accounted5`, `Accounts13`, `Aligned4`, `Aligned5`, `Axis13H4`, `Axis13H5`, `AxisMap`, `BalGate`, `BindMat`, `Books4`, `Books5`, `BooksDue4`, `BooksDue5`, `Bought4`, `Bought5`, `Box13`, `BridgeLimit`, `BuyGate`, `CardG`, `Cashed13`, `Charges13`, `ChargesG`, `Chord13`, `ConcreteHue`, `Consume13`, `Demand`, `Demand5`, `Deny13`, `DirectRows4`, `DirectRows5`, `DuesGate`, `DuesUse`, `Equate13`, `FaceBridge`, `FaceRim`, `FitSpan`, `FixedRates`, `FrameG`, `G1Clear`, `G1Complete`, `G1Sector4`, `G1Sector5`, `GapDeny`, `Gate13`, `Goals`, `Guide13`, `Harmonic5`, `Heat4`, `Heat5`, `Hue`, `HueLaw`, `Ink4`, `Ink5`, `Issued13`, `Keys13`, `LegUse`, `Mapped13`, `MarketRule`, `Notices`, `Orbit13`, `PXH4`, `PaidRay4`, `PaidRay5`, `Pane13`, `PaneLink`, `PaySheet`, `Portrait`, `Pure13`, `RackCheck`, `RackWay`, `Rails4`, `Rails5`, `Rates31`, `RayLines4`, `RayLines5`, `ReachGate`, `ReadPrice`, `ReadWage`, `Receipt13`, `Receipt31`, `Redeem13`, `Rents4`, `Rents5`, `RimReach13`, `SectorRead`, `SectorSlot`, `SectorTrace`, `SetDues4`, `SetDues5`, `SharpCore`, `Sheet13H4`, `Sheet13H5`, `Signed31`, `Signs`, `SliceGate`, `Slices4`, `Slices5`, `Slopes4`, `Slopes5`, `SlotClear`, `SortedAll4`, `SortedAll5`, `Spokes4`, `Spokes5`, `Stamp`, `StmtNotes`, `StockLink4`, `StockLink5`, `Stored4`, `Stored5`, `Survey`, `Swift13`, `SwiftCorrect`, `Symmetry13`, `Timeline`, `TipPieces`, `Token4`, `Token5`, `Toll13`, `Toured13`, `TrackSpan4`, `TrackSpan5`, `Translate`, `TurnRay`, `UseOrbit`, `UsePane`, `UseRay`, `UseToll`, `Vectors`, `Verges4`, `Verges5`, `Wave4Shift`, `Wave5Shift`, `WordPool`

</details>

<details>
<summary>10a. The checker for the function of a face (134 modules)</summary>

`Alg13`, `Alg16`, `Align16`, `Angular13`, `Arc4`, `ArcAngle`, `ArcBound`, `ArcSpeed`, `Area13`, `Axis16`, `Batch16`, `BookContract16`, `BookRaw16`, `Borrow16`, `BorrowGate16`, `Box16`, `BoxGate16`, `Bridge16`, `Cache16`, `Capacity16`, `Cash16`, `ChordQ`, `ChordSum`, `Chunk16`, `Close16`, `Combine16`, `Contract13`, `Contract16`, `Core.Mixed`, `Corr16`, `Cuboid16`, `Dag16`, `DagRaw16`, `Deliver16`, `Div16`, `Edge`, `Entry34`, `Face13`, `FastBridge16`, `Faster`, `Field13`, `Full16`, `Gather16`, `Ge16`, `GenChunk`, `Geo`, `Gram16`, `Grid16`, `Header16`, `HitRails`, `Inherit16`, `Interval16`, `Key16`, `Knot13`, `Label`, `Lanes16`, `Linked16`, `Loss`, `Map16`, `Mask16`, `Memo16`, `Move16`, `Numbers`, `Ord16`, `Pages16`, `Parent16`, `Part16`, `Patch16`, `Pays16`, `Points16`, `Ports16`, `Projected`, `Pure16`, `Q13`, `QS16`, `Quotes13`, `R6.Jets`, `R6.Rail`, `RadialBank`, `Rat`, `RedArc`, `RedArcProof`, `RedGate`, `RedPage`, `RedPoint`, `Reuse16`, `Root4`, `Rounding4`, `Route16`, `RouteParent16`, `Same16`, `Scatter16`, `Settle13`, `Share16`, `Shift13`, `Signed16`, `Site13`, `Skip16`, `Slab16`, `Sort16`, `Speed`, `Strip`, `Tag13`, `Tariff13`, `Tile16`, `TileSplit16`, `TiltBound`, `TiltBox`, `TiltCell`, `TiltClose`, `TiltCost`, `TiltFinish`, `TiltFull`, `TiltLink`, `TiltRoute`, `TiltSquare`, `TiltStock`, `Tips16`, `Trace13`, `Track13`, `Tree16`, `Trial16`, `Under13`, `Vector16`, `Vertex13`, `Vtx16`, `WeightGate16`, `Wheels16`, `Width13`, `Width16`, `Windows16`, `Wire16`, `WireFees16`, `X2Fold`

</details>

<details>
<summary>10b. The three tables of the faces (34 modules)</summary>

`CalA`, `CalB`, `CalC`, `CatalogueA`, `CatalogueB`, `CatalogueC`, `CertA`, `CertB`, `CertC`, `FP17`, `Fan17`, `FinalA`, `FinalB`, `FinalC`, `Fold17`, `Fold31`, `FoldLink16`, `HalfA`, `HalfA1905`, `HalfB`, `HalfC`, `PoolA`, `PoolB`, `PoolC`, `ReadyA`, `ReadyB`, `ReadyC`, `SpecA`, `SpecB`, `SpecC`, `Tags17`, `TotalA`, `TotalB`, `TotalC`

</details>

<details>
<summary>10c. Partial triangulations and the steps of the search (33 modules)</summary>

`Archive`, `Base`, `Bridge`, `Core.Model`, `Core.Plain`, `Defs`, `Discharge`, `End`, `Extract`, `ExtractBad`, `Fold`, `FoldBase`, `Forest`, `Inline`, `KernelRfl`, `Keys`, `Legal`, `Local`, `Match`, `Payments`, `Pins`, `Price31`, `Reach`, `Residual`, `ResidualBits`, `Restore`, `RestoreNat`, `Search`, `Signals`, `Spread`, `Stubs`, `Transport`, `Wide`

</details>

<details>
<summary>10d. Many branches at once (101 modules)</summary>

`After`, `Aggregate`, `Atlas`, `Authentication`, `Before`, `Build`, `Candidates`, `Capacity`, `CapacityAll`, `Caps`, `Card`, `Chunks`, `Close`, `CloseLabel`, `Cover`, `Diagnose`, `EdgeRead`, `Edit`, `Exclusion`, `FitSweep`, `Flags`, `Forced`, `ForcedAll`, `GateGuard`, `Growth`, `Guarded`, `High`, `Hygiene`, `InitPass`, `Insert`, `Labels`, `Layout`, `Limb`, `Linear`, `Link`, `Lookup`, `Matrix`, `NextView`, `OneHot`, `Open`, `Options`, `Output`, `Pairs`, `Peel`, `Population`, `Post`, `Quota`, `RawGuards`, `Relay`, `RelayExit`, `RelayOne`, `RelayRun`, `RelayStamp`, `Room`, `RootWords`, `Route`, `RunProof`, `Safety`, `Sim`, `SimInsert`, `Slot`, `SlotAt`, `Split`, `Stage`, `StarArchive`, `StarBank`, `StarBytes`, `StarCenter`, `StarChecks`, `StarCycle`, `StarDigit`, `StarExclusion`, `StarGroup`, `StarLimb`, `StarLink`, `StarLookup`, `StarMask`, `StarMeaning`, `StarNet`, `StarPlace`, `StarRadius`, `StarRead`, `StarSettle`, `StarStrip`, `StarTrail`, `StarWalk`, `StarWord`, `Store`, `Stripe`, `Sums`, `Survive`, `Touch`, `Transpose`, `TreeCount`, `Trial`, `Upper`, `VBill`, `Verify`, `Visit`, `Widen`, `Width`

</details>

<details>
<summary>10e. Holes, first star and mirror image (25 modules)</summary>

`GeoAtlas`, `GeoCanonical`, `GeoChart`, `GeoDead`, `GeoFan`, `GeoFormat`, `GeoFront`, `GeoInk`, `GeoLaw`, `GeoMatch`, `GeoNumber`, `GeoOrder`, `GeoPaint`, `GeoPatch`, `GeoPin`, `GeoReady`, `GeoRim`, `GeoRings`, `GeoRoot`, `GeoSeal`, `GeoSelect`, `GeoSite`, `GeoSlot`, `GeoTopo`, `GeoTrace`

</details>

<details>
<summary>10f. Search with prices of the stars (35 modules)</summary>

`BillBlock`, `FastBill`, `InitialPay`, `OptBill`, `OptBlend`, `OptCache`, `OptEdges`, `OptEnd`, `OptExit`, `OptFast`, `OptJoint`, `OptMarks`, `OptMemo`, `OptMixed`, `OptNibble`, `OptQ`, `OptRead`, `OptRise`, `OptSelect`, `OptSource`, `OptSwap`, `OptUnlock`, `QuickInvoice`, `RootInvoice`, `Weighted`, `WildBook`, `WildContract`, `WildCount`, `WildDebit`, `WildLine`, `WildMove`, `WildRoom`, `WildTiles`, `YSparse`, `YSparseLaw`

</details>

<details>
<summary>10g. The results of the search (47 modules)</summary>

`GeoStarts`, `Pilot.Agenda`, `Pilot.AllPaid`, `Pilot.ByPrefix`, `Pilot.Complete`, `Pilot.Contain`, `Pilot.Cover`, `Pilot.CoverCost`, `Pilot.Delivered`, `Pilot.Dictionary`, `Pilot.G2Atlas`, `Pilot.G2Banks`, `Pilot.G2Done71`, `Pilot.G2Geometry`, `Pilot.G2Mark`, `Pilot.G2No`, `Pilot.G2Pay`, `Pilot.G2Post`, `Pilot.G2Proof`, `Pilot.G2Rates`, `Pilot.G2Roll`, `Pilot.G2Spoke`, `Pilot.G2Survey`, `Pilot.G3`, `Pilot.G3Final`, `Pilot.G3Pay`, `Pilot.Gather`, `Pilot.Initial`, `Pilot.Join`, `Pilot.Partition`, `Pilot.Pay`, `Pilot.Pool`, `Pilot.Prefix`, `Pilot.Register`, `Pilot.Rim`, `Pilot.RimShift`, `Pilot.RimTurn`, `Pilot.Single`, `Pilot.Surface`, `Pilot.Transfer`, `Pilot.Wheel`, `Pilot.WildBank`, `Pilot.WildCheck`, `Pilot.WildUniversal`, `Pilot.Zero`, `Pilot.ZeroClasses`, `Pilot.ZeroEnd`

</details>

<details>
<summary>11. Single triangulations (53 modules)</summary>

`AllPositions`, `BindCode`, `BindInputs`, `BindPricesB`, `BindPricesC`, `BindSlice`, `BindTables`, `BindWindow`, `End835`, `LabelAll`, `LabelBridge`, `LabelBulkBook`, `LabelBulkL7`, `LabelClose`, `LabelCore`, `LabelDeletes`, `LabelFastE`, `LabelLaw`, `LabelLedger`, `LabelMap`, `LabelPilotBook`, `LabelPlainBook`, `LabelShelf`, `LabelSum`, `LateKeys`, `Locator`, `MasterIndex`, `MixNat`, `MixNatProof`, `Mixed`, `MixedProof`, `Plain`, `PlainClose`, `PlainDeletes`, `PlainProof`, `Plainedge1`, `PlainnearA`, `Production`, `PublicShelf`, `QAttach`, `QB`, `QBSound`, `QBit`, `QBlock`, `QCheck`, `QExtras`, `QLegacy`, `QPages`, `QPublic`, `Quick`, `QuickProof`, `X3Route`, `X3RouteBook`

</details>

<details>
<summary>12a. Boxes: the inequality and the arithmetic (272 modules)</summary>

`Adjust`, `AggReady`, `AggStep`, `Angles4`, `AuxRad`, `Axes4`, `Axis4`, `AxisBlock`, `B4`, `Balance4`, `BankDefs`, `BankFast`, `BankGate`, `BankInt`, `BankMini`, `BankUse`, `Bill`, `BillFields`, `Binder4`, `Bit4`, `Block4`, `Blocks`, `BreakAt`, `BreakAway`, `BreakEnds`, `BreakPaid`, `BreakRat`, `BreakSum`, `Breaks4`, `Bridge4`, `Charges4`, `Check`, `Chunk4`, `Cleared4`, `Coeff4`, `Column4`, `ColumnAng`, `ColumnBill`, `ColumnCorner`, `ColumnCuts`, `ColumnDot`, `ColumnEnd`, `ColumnGrid`, `ColumnNode`, `ColumnPay`, `ColumnReal`, `ColumnSize`, `ColumnSum`, `ColumnTags`, `Common4`, `Compare4`, `Core.Charge`, `Coupled`, `CoupledVec`, `Dart4`, `Dchord`, `Dcompute`, `Ddecode`, `Debt`, `Deck4`, `DeckD`, `DeckI`, `DeckQ`, `DeckS`, `Dense32`, `DenseCheck`, `DenseDecode`, `DenseLower`, `DenseOuter`, `DensePack`, `DensePaid`, `DenseReal`, `DenseShared`, `Digits`, `Dmax`, `Dmix`, `Dshared`, `Dstep`, `Earned4`, `Edges`, `Endpoint4`, `Exclude5`, `Fast`, `Fee4`, `Fees4`, `Field4`, `FixAlpha`, `FixArcRange`, `FixArcSeries`, `FixBase`, `FixInverse`, `FixInvoice`, `FixJet`, `FixMul`, `FixReceipt`, `FixRoot`, `FixShape`, `FixSquare`, `FixedRadial`, `Frame`, `Gate4`, `GateJet`, `Grip4`, `GripA`, `GripBox`, `GripD`, `GripGate`, `GripJ`, `GripJoin`, `GripRow`, `Guard4`, `GuardAgg`, `GuardFix`, `GuardRow`, `GuardTicket`, `Harm`, `HarmData`, `Harmonic4`, `High4`, `Interval4`, `Inverses`, `IvCosts`, `JetAudit`, `JetComplete`, `JetCost`, `JetFixed`, `JetFlip`, `JetGuard`, `JetLayout`, `JetLift`, `JetMain`, `JetP`, `JetProj`, `JetRanges`, `JetRegion`, `JetRegular`, `JetShape`, `JetTabOK`, `JetTables`, `JetWeighted`, `JetWithin`, `JumpBlock`, `JumpBound`, `JumpCore`, `JumpLine`, `JumpMesh`, `JumpRamp`, `Key4`, `Knot23`, `KnotDelta`, `KnotDone`, `KnotRules`, `KnotTest`, `LaneAngles`, `LaneBill`, `LaneBranch`, `LaneCharge`, `LaneCurves`, `LaneNormalize`, `LanePenalty`, `LanePhysical`, `LaneSlack`, `LaneSlice`, `LaneSupport`, `LaneSurface`, `Lanes`, `Levels4`, `Lift5`, `Line4`, `LineEnc`, `LineJet`, `LinkBase4`, `Live4`, `Local4`, `LocalRows`, `Match4`, `Matrix4`, `Naturals`, `NetBox4`, `NetGeo4`, `NetStamp4`, `Normal4`, `Oct4`, `Offsets4`, `OuterRow`, `Overlay4`, `Own4`, `Pack4`, `PackedMax`, `PadCell4`, `PairMask`, `ParallelPay`, `PinMain`, `Pins4`, `Point`, `Poly`, `Pool5`, `PoolProof`, `PriceId4`, `Quad4`, `Rad32`, `RadLower`, `RadPack`, `RadReal`, `RawAngle`, `RawBill`, `RawBox`, `RawCost`, `RawEncl`, `RawGate`, `RawGeo`, `RawIV`, `RawJump`, `RawLine`, `RawOwn`, `RawPaid`, `RawSides`, `RealRoot`, `Receipt`, `Regroup4`, `Roles`, `Roll`, `RootSpot`, `RouteSound4`, `RowBill`, `Safe4`, `ScalarOct4`, `ScalarTerm4`, `Select4`, `Send4`, `Shift`, `Single4`, `Sizes128`, `SizesPages`, `Skip4`, `Slots4`, `Smooth23`, `Sp4`, `Sparse4`, `SpinSet`, `Spot4`, `SpotPrice`, `SpotRows`, `Strip4`, `Sum4`, `Ticket4`, `Tile4`, `TopN`, `Tree`, `TreeLink4`, `TreeNet4`, `TreeSound4`, `Triad5`, `TriadPay`, `TriadProof`, `TriadRelay`, `Trilinear`, `Turns4`, `UniJoin11`, `UnitG`, `ValidBill`, `Validate4`, `Wave4`, `WaveBounds`, `WaveJoin`, `WaveMesh`, `WaveP`, `WaveParts`, `WaveRead`, `WaveSpan`, `WaveTest`, `Window`

</details>

<details>
<summary>12b. Boxes: the function of a face on a grid (108 modules)</summary>

`AllBeta11`, `Beta11`, `FaceSum9`, `GeoAngle10`, `GeoAxis10`, `GeoBlock10`, `GeoCheck10`, `GeoCos10`, `GeoCurve10`, `GeoFee10`, `GeoFinal10`, `GeoHeight10`, `GeoJoin11`, `GeoLib11Axes`, `GeoNodes10`, `GeoPack10`, `GeoTables10`, `GeoTile10`, `Hint10`, `Hint11`, `Knots11`, `LoadL11`, `LoadR11`, `LoadU10`, `NodeAnalysis9`, `NodeApprox10`, `NodeBeta9`, `NodeBetaBlock10`, `NodeBlock9`, `NodeBoost10`, `NodeBound10`, `NodeBox10`, `NodeCaps10`, `NodeChild9`, `NodeCube10`, `NodeCurve9`, `NodeData10`, `NodeDead9`, `NodeDigits10`, `NodeEncode10`, `NodeError10`, `NodeExact10`, `NodeExpand10`, `NodeFan10`, `NodeFee10`, `NodeFeeCaps10`, `NodeFlagConst9`, `NodeFlags9`, `NodeFlat10`, `NodeGet10`, `NodeGram9`, `NodeGrid9`, `NodeHintProof10`, `NodeHop10`, `NodeInterp10`, `NodeJoint10`, `NodeK9`, `NodeLanes10`, `NodeLayout10`, `NodeLeg10`, `NodeLift10`, `NodeLift9`, `NodeLimits10`, `NodeLower9`, `NodeMask10`, `NodeNine9`, `NodePerm10`, `NodePitch9`, `NodePlaced10`, `NodePlan10`, `NodePlane10`, `NodePrice10`, `NodeRange9`, `NodeRaw10`, `NodeRead10`, `NodeReady10`, `NodeReal10`, `NodeRetry10`, `NodeRoot9`, `NodeRow10`, `NodeRule10`, `NodeScalar10`, `NodeScores10`, `NodeShape10`, `NodeSide10`, `NodeSlack10`, `NodeSorted10`, `NodeSpread10`, `NodeSum10`, `NodeTail10`, `NodeTensor10`, `NodeTest9`, `NodeToAxis10`, `NodeTuned10`, `NodeTwin10`, `NodeUnpack10`, `NodeValue9`, `NodeVisit10`, `NodeWalkProof10`, `NodeWidth10`, `NodeZ10`, `Rail11`, `Rat11`, `Rec10`, `Sample11`, `Scalar11`, `UniData11`, `Walk10`

</details>

<details>
<summary>12c. Assembly of the boxes and of the proof (21 modules)</summary>

`Active8`, `AllBills8`, `AllRoutes8`, `NetPaid8`, `PaidRoutes8`, `Payment8`, `Payment9`, `PublicFinish8`, `R6.ActualRun`, `R6.Assembly`, `R6.Common`, `R6.Dag`, `R6.End4`, `R6.Finish`, `R6.Ledger`, `R6.Packed`, `R6.Perm`, `R6.Reduce`, `Reduce31`, `Registry8`, `Wrap8`

</details>

