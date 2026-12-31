# The Thomson problem for 31 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=31$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, and
where it lies: it consists of one point on an axis of threefold symmetry, of six triples of points in
planes of symmetry through this axis, and of two sets of six points, and it is determined by ten
numbers, which are the only numbers in a box of side length $10^{-5}$ for which the thirty-one points
are in equilibrium.

The shape of the minimizer is as follows. Its symmetry group has six elements: the identity, the
rotations by $120^\circ$ and $240^\circ$ about an axis, and the reflections in three planes that
contain this axis. The two rotations fix only the point on the axis and permute the other thirty in
cycles of three. Each reflection fixes seven points, the point on the axis and one point of each of the
six triples, and exchanges the other twenty-four in pairs. As the group contains reflections, the
minimizer is not chiral: its mirror image arises from it by a rotation. The points are the vertices of
a convex polyhedron with 87 edges and 58 faces, all of them triangles. The axis passes through one of
the points and, on the opposite side, through the centre of a face, whose corners form one of the six
triples. Twelve of the points, namely four of the six triples, have five neighbours, the other nineteen
have six.

That these six maps are symmetries can be read off from the form of the points, see the table below.
That there are no others, and the edges and the faces, were computed from the ten numbers of the
theorem. They are not part of the theorem.

![The minimizer for 31 points on the unit sphere, rotating about its axis of threefold symmetry.](Visualization/thomson-31-minimizer.svg)

The picture shows this polyhedron.

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{30})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 30}\frac{1}{\lVert y_i-y_j\rVert}.
```

For ten real numbers $p=(p_0,\ldots,p_9)$ let $X(p)=(x_0,\ldots,x_{30})$ be the following thirty-one
points of $S^2$. Each point is given by its direction: the point is the vector of the table divided by
its length.

| Points | Directions |
| --- | --- |
| $x_0$ | $(1,1,1)$ |
| $x_1,x_2,x_3$ | $(1,p_0,1)$, $(p_0,1,1)$, $(1,1,p_0)$ |
| $x_4,x_5,x_6$ | $(1,p_1,1)$, $(p_1,1,1)$, $(1,1,p_1)$ |
| $x_7,\ldots,x_{12}$ | $(p_2,p_3,1)$, $(p_3,p_2,1)$, $(1,p_2,p_3)$, $(1,p_3,p_2)$, $(p_3,1,p_2)$, $(p_2,1,p_3)$ |
| $x_{13},x_{14},x_{15}$ | $(p_4,1,1)$, $(1,p_4,1)$, $(1,1,p_4)$ |
| $x_{16},x_{17},x_{18}$ | $(-1,-1,p_5)$, $(p_5,-1,-1)$, $(-1,p_5,-1)$ |
| $x_{19},\ldots,x_{24}$ | $(-1,p_7,p_6)$, $(p_7,-1,p_6)$, $(p_6,-1,p_7)$, $(p_6,p_7,-1)$, $(p_7,p_6,-1)$, $(-1,p_6,p_7)$ |
| $x_{25},x_{26},x_{27}$ | $(p_8,-1,-1)$, $(-1,p_8,-1)$, $(-1,-1,p_8)$ |
| $x_{28},x_{29},x_{30}$ | $(-1,-1,p_9)$, $(p_9,-1,-1)$, $(-1,p_9,-1)$ |

Every line of the table contains one vector and all vectors that arise from it by permutations of the
coordinates. So the six permutations of the coordinates map the set
$\lbrace x_0,\ldots,x_{30}\rbrace$ onto itself. The cyclic permutations are the rotations by
$\pm2\pi/3$ about the axis through $x_0$, and the exchange of two coordinates is the reflection in a
plane that contains this axis.

A configuration $Y$ is *in equilibrium* if at every point the component of the Coulomb force in the
tangent plane of the sphere vanishes:

```math
\sum_{j\ne i}\frac{y_j-\langle y_i,y_j\rangle\,y_i}{\lVert y_i-y_j\rVert^3}=0
\qquad(0\le i\le 30).
```

These are the equations for the critical points of the energy. Let $q_0,\ldots,q_9$ be the following
numbers.

```text
p₀ 0 =  4.72853      p₀ 5 =  1.41795
p₀ 1 = -0.18423      p₀ 6 = -0.13006
p₀ 2 = -0.49063      p₀ 7 =  0.36530
p₀ 3 =  0.10675      p₀ 8 =  0.19753
p₀ 4 = -1.50616      p₀ 9 = -2.44826
```

The number $q_k$ is `p₀ k`.

## Formalized theorem

**Theorem.** There exist real numbers $p=(p_0,\ldots,p_9)$ such that the configuration $X=X(p)$ has
the following properties:

1. The point $p$ is the only point of the box

   ```math
   q_k\le p_k\le q_k+10^{-5}\qquad(0\le k\le 9)
   ```

   for which the thirty-one points $X(p)$ are in equilibrium.
2. $X$ consists of 31 distinct points of $S^2$. Every configuration $Y$ of 31 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.

The first property determines $p$. By the second property every minimizer arises from $X$ by an
orthogonal transformation and a relabelling, so it has the symmetries of $X$ after the same
transformation. The minimal energy is $E(X)=385.5308380632\ldots$; this value is not part of the theorem, it
is the theorem `T31.Orbit.energy_bounds` in
[LeanCode/T31/OrbitValues.lean](LeanCode/T31/OrbitValues.lean).

`thomson_31_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_31_points :
    ∃ p : Fin 10 → ℝ,
      (∀ q, IsReferencePoint q ↔ q = p) ∧
      IsUniqueMinimizer (X p)
```

The configuration `X p` is the table above, and `E` is the energy. The two properties use the
following definitions of the same file. Here `p₀ k` is the number $q_k$, `inner ℝ u v` is the inner
product, `•` is the multiplication of a vector by a number, and `Congruent Y Z` says that `Y` arises
from `Z` by an orthogonal transformation and a relabelling. In the sum over `j` the term with `j = i`
is zero. Lean numbers the points from 0 to 30, as above.

```lean
def IsConfiguration (Y : Fin 31 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

def IsUniqueMinimizer (Z : Fin 31 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

def IsEquilibrium (Y : Fin 31 → Point) : Prop :=
  ∀ i, ∑ j, (1 / ‖Y i - Y j‖ ^ 3) • (Y j - inner ℝ (Y i) (Y j) • Y i) = 0

def IsReferencePoint (p : Fin 10 → ℝ) : Prop :=
  (∀ k, p₀ k ≤ p k ∧ p k ≤ p₀ k + 1 / 10 ^ 5) ∧ IsEquilibrium (X p)
```

<table><tr><td>

**Dependencies:** The proof of `thomson_31_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

[AnalyticArguments](AnalyticArguments) contains the mathematical proof.

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The lemmas before the
  theorem translate the definitions of the statement into those of the library `T31`.
- [LeanCode/T31/Final31.lean](LeanCode/T31/Final31.lean): the end of the proof. `T31.Solve.final31` is
  the theorem in the notation of the library; its statement `Thomson31.Statement` is in
  [LeanCode/T31/Showcase31.lean](LeanCode/T31/Showcase31.lean).
- [LeanCode/T31/Pilot/G2Done71.lean](LeanCode/T31/Pilot/G2Done71.lean): the results of the search in the
  71 classes of triangulations, put together. `T31.Solve.Sealed71.component` derives the theorem from the
  statement that the 835 triangulations which the search leaves contain no other minimizer.
- [LeanCode/T31/AllBills8.lean](LeanCode/T31/AllBills8.lean): this statement,
  `T31.Settlement8.paid`, from the 2,903 boxes of edge lengths.
- [LeanCode/T31/Geometry31.lean](LeanCode/T31/Geometry31.lean): the convex hull of a minimizer.
  `T31.Bounds31` and `T31.Ready31` collect the statements on the distances and on
  the triangulation that the rest of the proof uses.
- [LeanCode/T31/R6/Ledger.lean](LeanCode/T31/R6/Ledger.lean) and
  [LeanCode/T31/R6/Assembly.lean](LeanCode/T31/R6/Assembly.lean): the energy bounds for the classes of
  triangulations and what they give for a single minimizer.
- [LeanCode/T31/Minimizer.lean](LeanCode/T31/Minimizer.lean) and
  [LeanCode/T31/Stationary.lean](LeanCode/T31/Stationary.lean): existence of a minimizer
  (`T31.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`T31.stationary_of_minimizes`).
- [LeanCode/T31/OrbitRoot.lean](LeanCode/T31/OrbitRoot.lean) and
  [LeanCode/T31/OrbitValues.lean](LeanCode/T31/OrbitValues.lean): the ten numbers. There is exactly one
  equilibrium in the box (`T31.Orbit.exists_unique_reference`), its ten numbers are known up to
  $10^{-29}$ (`T31.Orbit.reference_near`), and the minimal energy lies between
  385.5308380632994252049248 and 385.5308380632994252049249 (`T31.Orbit.energy_bounds`).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: the library `T31` with the definitions, the soundness theorems of the checkers and the analytic arguments, and the reader of the stored numbers (`T31Reader`). |
| [Certificates](Certificates) | The description of the data of the certificates, the SHA-256 of all archives, and the program that unpacks the data. The data are 37,717 further modules of the library `T31` and their number files. They are stored in 47 compressed archives (28,249 MB), the files of the release `certificates` of this repository. |
| [Visualization](Visualization) | The animation above, an SVG file of 187 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.1 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.1. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To fetch and unpack the certificates and to compile both
showcase files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` needs Python 3 with
xz support and the archives of the release `certificates` (28,249 MB). It downloads them with
the GitHub command line program `gh` (sign in once with `gh auth login`). Without `gh`, download the
files of the release in a browser into the folder `Certificates/archives`, or into another folder
that is then named with `--from FOLDER`. The program compares every archive with its SHA-256 before
it unpacks anything. The unpacked data need 176,810 MB of disk space and the `.lake` directory,
without Mathlib, 213 GB.

`lake build` compiles 39,283 modules of this repository and the two showcase files on top of
Mathlib, in about 174 hours of CPU time. `LEAN_NUM_THREADS` is the number of threads of Lake,
so at most that many modules are compiled at a time. The largest module, `T31.Certificates.PartC.PartC2940X0`, needs
15.1 GB of memory.
