# Monge solutions for the determinant on the ball in every dimension

Siyuan Li

For every integer $d\ge2$, the maximum expected signed determinant of $d$ uniform points in the unit ball of $\mathbb R^d$, with arbitrary dependence, equals $1/2$. The [paper](main.pdf) ([source](main.tex)) proves that the other $d-1$ points can be chosen as Borel functions of the first, preserving every marginal and attaining that maximum.

This answers the graph question in [Carlier and Nazaret, §6, p. 693](https://www.numdam.org/article/COCV_2008__14_4_678_0.pdf#page=16), including the odd-dimensional cases discussed in [Di Marino, Gerolin and Nenna, §5](https://arxiv.org/pdf/1506.04565v2#page=27). The prose before (33) lists the maps only through $T_{d-1}$ despite asking for $d-1$ of them. We follow (33) itself and use $T_2,\ldots,T_d$. The ordered frames are positively oriented, as required by the signed objective. Graph concentration is understood in the measure-theoretic sense.

## The argument

A uniform point has independent radius and direction. For the directional problem, each column of a random oriented orthonormal frame must be uniform on the sphere. The first column must determine the whole frame.

The proof uses rapid oscillation in one coordinate of the first column. This makes a frame nearly predictable while keeping the first marginal exact. The small errors in the remaining marginals can all be corrected at once. The key estimate comes from averaging twice over perpendicular spheres. A Baire category argument gives an exact graph. In fact, graph laws form a dense $G_\delta$ in the space of all probability laws on positively oriented orthonormal frames with uniform column marginals, in the weak topology. Restoring the common radius gives the desired ball maps. The proof is existential.

## Formal verification

The [Lean 4 project](lean/README.md) covers signed optimal attainment in every integer dimension $d\ge2$. Its entry points in [Monge.lean](lean/Monge.lean) are

- `Monge.carlier_nazaret`, which gives a Borel map with first coordinate the identity, verifies the joint pushforward and graph property, compares it with every other coupling and proves that the signed supremum equals $1/2$.
- `Monge.carlier_nazaret_on_ball`, which quantifies directly over maps and couplings on the open unit ball.

The paper uses the closed ball. Its boundary is Lebesgue null. A Borel map on the open ball can be extended by the identity in every component on the boundary, and every coupling of the closed-ball marginals gives full mass to the product of open balls. The signed attainment questions therefore agree. The Lean proof obtains one graph in the weak closure of positive continuous feasible densities. The stronger dense $G_\delta$ statement for the entire space of frame laws in Theorem 2 is a paper result.

## Reproduction

The paper is a single LaTeX source with an inline bibliography. PDF metadata can change on recompilation. Check the distributed bytes before rebuilding.

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

With elan installed, run the following to build the pinned Lean project and print the axiom dependencies.

~~~sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Monge
lake env lean Audit.lean
~~~

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proofs, drafted the manuscript, formalized the result in Lean and performed internal AI reviews. The [Lean guide](lean/README.md#third-party-material) credits the adapted Mathlib code. No independent human peer review is claimed.
