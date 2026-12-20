# Lean formalization of signed determinant maximization on the ball

This project formalizes the existence and optimality of a Borel Monge solution for every integer dimension at least two. See [the paper](../main.pdf) for the argument and the stronger density theorem for laws of orthonormal frames.

## Statements

The two top-level theorems in [Monge.lean](Monge.lean) take a natural number `d` and a proof of `2 ≤ d`. They require no additional geometric, analytic or transport hypotheses.

* `Monge.carlier_nazaret` proves [Attained](Monge/Attained.lean). One Borel mapping returns all columns, the first column is the input and each column preserves normalized Lebesgue measure on the ball. The joint pushforward is an admissible law concentrated on the graph. Its expected signed determinant equals the graph integral and the supremum over all couplings. This common value is $1/2$.
* `Monge.carlier_nazaret_on_ball` proves [OnBall](Monge/OnBall.lean). Here the maps take values in the actual product of balls, and the comparison is with every probability measure on this product having the stated marginals.

The [definitions](Monge/Basic.lean) use Euclidean space over the reals indexed by `Fin d`. Index $0$ denotes the first column. The matrix entry at row $i$ and column $j$ is the $i$th component of vector $j$. Graph concentration means that a random tuple almost surely equals the output obtained from its own first column. The Borel structures come from the metric spaces. The formalization uses the open unit ball, whose normalized Lebesgue measure agrees in ambient space with that of the closed ball in the paper.

## Road map

1. [Hadamard](Monge/Hadamard.lean), [Optimal](Monge/Optimal.lean) and [Mean](Monge/Mean.lean) bound every admissible coupling and evaluate the radial moment. The [two-dimensional solution](Monge/Plane.lean) is a positive quarter turn.
2. [Rotation](Monge/Rotation.lean) and [Haar](Monge/Haar.lean) supply an invariant [law of oriented frames](Monge/FrameLaw.lean), with averaging on the fibers over each column.
3. [Coord](Monge/Coord.lean) and [Equator](Monge/Equator.lean) control the null sets of one-coordinate distributions. [FunkCompact](Monge/FunkCompact.lean) obtains compactness of the double equatorial average via absolute continuity and rotation invariance. The explicit kernel constant in the paper is unnecessary here.
4. [Correction](Monge/Correction.lean) and [Matrix](Monge/Matrix.lean) give a simultaneous correction whose uniform norm is controlled by the largest marginal error.
5. [Predict](Monge/Predict.lean) splits a continuous density using a circle parameter. [Oscillate](Monge/Oscillate.lean) and [Approx](Monge/Approx.lean) replace that parameter by a rapidly varying function of the first column, preserving positivity and restoring the exact marginals. The code estimates mean distance with the maximum norm on vector tuples.
6. [Baire](Monge/Baire.lean), [PredictorLimit](Monge/PredictorLimit.lean) and [AngularGraph](Monge/AngularGraph.lean) recover a single graph law from arbitrarily accurate prediction. [Radial](Monge/Radial.lean) keeps the common radius to lift the solution to the ball.

The formal target is signed optimal attainment. The identification of *all* graph laws as a dense $G_\delta$ in the entire space of feasible frame laws is a further result in the paper.

## Build and audit

The [toolchain](lean-toolchain) selects Lean 4.33.1. The [Lake file](lakefile.toml) and [manifest](lake-manifest.json) pin Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` and fix the transitive dependencies.

Run the following in this directory, with elan installed and access to the pinned dependencies and caches.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Monge
lake env lean Audit.lean
sha256sum -c SHA256SUMS
~~~

The [audit](Audit.lean) prints the core definitions, both top-level theorem types and their axiom dependencies, together with several intermediate results. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The checksum list here covers the Lean sources and pinned build inputs. The [outer checksum list](../SHA256SUMS) also covers the documentation and paper.

## Third-party material

[CorrectionOnto.lean](Monge/CorrectionOnto.lean) adapts Bhavik Mehta's [FredholmAlternative.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean) from Mathlib. The adaptation uses compactness of the square of the perturbation. The original attribution and change notice appear in the source. The enclosed [Apache License 2.0](third_party/mathlib/LICENSE) accompanies this third-party material. No license for the rest of this distribution is specified here.
