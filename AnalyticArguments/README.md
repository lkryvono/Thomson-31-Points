# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two parts. One part compares a configuration in equilibrium with the configuration $X$ of
the theorem and shows that it has larger energy, if it is not congruent to $X$ and lies in one of three
explicit neighbourhoods of $X$. The other part shows that every minimizer lies in one of these
neighbourhoods, after a relabelling of its points. It studies the triangulation of the sphere that the
convex hull of a minimizer defines. Both parts rest on certificates and on analytic arguments.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean).
  Section 2 describes the steps of the proof, lists the main statements with their Lean theorems
  (Table 2), deduces the theorem from them, and explains what a certificate is.
* Section 3 shows that a minimizer exists and is in equilibrium. Section 4 treats the configuration of
  the theorem: the ten equations of equilibrium have exactly one solution in the stated box, and the
  energy is less than $385.530838064$.
* Section 5 is the comparison with $X$. The equations of equilibrium of both configurations remove the
  terms of first order from the difference of the energies. The rest is a sum over the pairs of points,
  which is bounded from below by a positive polynomial.
* Section 6 contains lower bounds for the energy from Legendre polynomials, with marked points and with
  the equations of equilibrium as additional identities. They show that all distances of a minimizer
  exceed $0.519$, that every supporting plane of the convex hull has a distance of more than $0.845$ from
  the centre, and that every pair at a distance of at most $0.853$ is an edge of the hull.
* Section 7 describes the convex hull of a minimizer as a triangulation with 31 vertices, 87 edges and 58
  faces. Every vertex has at least four neighbours, every cycle of three edges is a face, and an edge and
  its opposite pair satisfy simple inequalities.
* Section 8 bounds the energy from below by a sum over the faces of the triangulation. The function of a
  face depends on its three sides only and is bounded on a grid.
* Section 9 applies this bound to all triangulations with given numbers of vertices of each degree. No
  vertex has degree nine or more, at most one has degree eight, and 71 of 262 classes of triangulations
  remain. For 67 of them the bound also assigns prices to the vertices and limits the sum of the prices.
* Section 10 describes the search that builds the triangulations of the 71 classes face by face. It leaves
  49,153 triangulations, up to reflection.
* Section 11 excludes all but 835 of these triangulations by bounds for single triangulations. Section 12
  divides the ranges of the edges of the last 835 into 2,903 boxes. In 2,823 boxes the energy is too
  large. In the other 80 boxes, which belong to the triangulation of $X$, a minimizer lies in one of the
  neighbourhoods of Section 5.
* Section 13 joins the statements and completes the proof that every minimizer is congruent to $X$.
* Section 14 describes the Lean files and lists the statements and the certificates with their theorems
  (Tables 7 and 8).

The numbers of classes, triangulations and boxes come from the record of the build. The theorem does not
depend on them.

The note states the finite parts of the proof as certificates: for each it says what is asserted, and
Table 8 names the Lean theorems and the data. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
