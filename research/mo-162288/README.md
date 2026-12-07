# Orthogonal decomposition of an acute polyhedral cone

Prepared for [@AmitPinchasi](https://github.com/AmitPinchasi) using Codex (GPT-6), 7 December 2026. Martin Winter's theorem gives the short mathematical argument below. A separate elementary argument has now been fully verified in Lean.

This gives an affirmative answer to the intrinsic-rank-at-least-three version of [Joe Neeman's MathOverflow question 162288](https://mathoverflow.net/questions/162288). The exact theorem proposed in statement PR160628 now has a complete kernel-verified proof. LeftToSolve acceptance and credit remain pending because that prerequisite statement has not merged. No priority claim is made for Winter's theorem, polygonal Fenchel, or general polytope rigidity.

## Verified Lean proof

- [Official single-file proof with the exact `type_of%` target](https://github.com/AmitPinchasi/open-math-agents/blob/5212535954b47dd5baa59ea452930adb5af66040/research/mo162288/OfficialProof.lean).
- [Independent self-contained proof, without importing the admitted target](https://github.com/AmitPinchasi/open-math-agents/blob/5212535954b47dd5baa59ea452930adb5af66040/research/mo162288/AssembledResearch.lean).
- [Successful verification run](https://github.com/AmitPinchasi/open-math-agents/actions/runs/47723653901), commit `5212535954b47dd5baa59ea452930adb5af66040`.
- [Verification receipt](verification.json) and [independent file, type, and axiom audit](independent-audit.json).

Lean 4.33.1 checked the modular proof, the independent single-file proof, and the official packaged proof. All three reports for `OMA.solution` are exactly `[propext, Classical.choice, Quot.sound]`; none includes `sorryAx`. The formal-conjectures checkout is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The official proof's SHA-256 is `b699e78daf80d0501a140de83cd5d97e320124884cf349665a38dec1a58af4ac`.

For the official import check, the exact pending statement from [Andyi955's PR160628](https://github.com/lefttosolve2/open-math-agents/pull/160628), commit `80dc6f3421ffb375bae57b4c4eca2214d4d0e45a`, was staged as a temporary target module. Its admitted conclusion is used only to specify the type, never as a proof premise. The separate self-contained check declares only its three definitions and proves the same theorem without importing that admitted declaration.

The formal proof follows an elementary planar-section argument and does not assume or formalize Winter's theorem. It chooses a finite planar section through two selected normalized rays, reflects the two color components on the cone boundary, and proves that the resulting polygon preserves every side while expanding every chord. Polygonal Fenchel and a vertex-deletion induction force all chord lengths to be preserved, which makes the selected cross-color inner product zero.

The finite convex-hull support and ordering code includes adapted Apache-2.0 material from [Math Lab's polygon formalization](https://github.com/SilverAsh7/p5-kernel-deficit-lean/tree/e62a622ed1ff1a70f4a10a860b4088ee35ee6b68). The proof preserves the original notices and includes the full license. The remaining cone, finite-section, reflection, Fenchel, and rigidity construction was prepared here for AmitPinchasi with Codex.

## Statement

Let $C$ be a finitely generated cone in a real Euclidean space. Let $x_1,\ldots,x_k$ be nonzero representatives of its distinct extreme rays. Assume

$$
\dim\operatorname{span}C\ge3,
\qquad \langle x_i,x_j\rangle\ge0\quad(1\le i,j\le k).
$$

Partition the indices into $A$ and $B$. Suppose that whenever $i\in A$, $j\in B$, and $x_i,x_j$ lie in a common facet of $C$, one has $\langle x_i,x_j\rangle=0$. Then

$$
\langle x_i,x_j\rangle=0\qquad(i\in A,\ j\in B).
$$

The dimension refers to the linear span of the cone. Thus the statement does not require that the ambient Euclidean space equal that span.

## The external theorem used

For a convex polytope $P=\operatorname{conv}\{p_1,\ldots,p_k\}$, choose the Wachspress coordinates $\alpha_i$ of a relative interior point. These weights satisfy $\alpha_i>0$ and $\sum_i\alpha_i=1$. Winter's Theorem 3.2 states that if points $q_i$ in any Euclidean space do not lengthen the edges of $P$, then

$$
\frac12\sum_{i,j}\alpha_i\alpha_j\|q_i-q_j\|^2
\le
\frac12\sum_{i,j}\alpha_i\alpha_j\|p_i-p_j\|^2.
\tag{1}
$$

Strict positivity of the weights at an interior point is recorded in Remark 3.7(i). The target points need not be the vertices of a combinatorially equivalent convex polytope; the theorem permits arbitrary graph embeddings and arbitrary target dimension. We use only inequality (1), not its equality characterization. See [Theorem 3.2 and Remark 3.7 in the preprint](https://arxiv.org/html/2302.14194v2#S3).

## Proof

Set $u=\sum_i x_i$. Since all pairwise inner products are nonnegative,

$$
\langle u,x_i\rangle\ge\langle x_i,x_i\rangle>0.
$$

Define

$$
p_i=\frac{x_i}{\langle u,x_i\rangle},
\qquad
P=C\cap\{x:\langle u,x\rangle=1\}.
$$

Every nonnegative combination $x=\sum_i c_i x_i$ in this hyperplane is the convex combination $\sum_i c_i\langle u,x_i\rangle p_i$. Conversely every convex combination of the $p_i$ belongs to that intersection. Hence $P=\operatorname{conv}\{p_i\}$ is a bounded polytope. Its vertices are exactly the $p_i$, because the $x_i$ represent distinct extreme rays. Its affine dimension is $\dim\operatorname{span}C-1\ge2$.

An edge of $P$ corresponds, on taking its conical hull, to a two-dimensional face of $C$. Because $\dim C\ge3$, this face is proper and is contained in a facet of $C$. Thus a cross-color edge $p_ip_j$ satisfies $\langle p_i,p_j\rangle=0$.

Now define

$$
q_i=\begin{cases}p_i,&i\in A,\\-p_i,&i\in B.\end{cases}
$$

For a same-color pair, $\|q_i-q_j\|=\|p_i-p_j\|$. For a cross-color pair, expansion of the squared norms gives

$$
\|q_i-q_j\|^2-\|p_i-p_j\|^2
=\|p_i+p_j\|^2-\|p_i-p_j\|^2
=4\langle p_i,p_j\rangle\ge0.
\tag{2}
$$

On every edge of $P$, the difference is zero: this is immediate for same-color edges, and follows from the facet hypothesis for cross-color edges. Consequently Winter's theorem applies. If desired, first identify the affine hull of $P$ isometrically with a Euclidean space of dimension $\dim C-1$; the source distances are unchanged. The $q_i$ remain points in the original ambient space, as allowed by the theorem.

Choose the strictly positive weights $\alpha_i$ in (1). By (2) and the same-color equality, every summand in

$$
\frac12\sum_{i,j}\alpha_i\alpha_j
\bigl(\|q_i-q_j\|^2-\|p_i-p_j\|^2\bigr)
$$

is nonnegative. Inequality (1) makes their sum nonpositive. Each summand therefore vanishes. Because $\alpha_i\alpha_j>0$, (2) yields $\langle p_i,p_j\rangle=0$ for every cross-color pair. Finally, the positive rescalings relating $p_i$ and $x_i$ give $\langle x_i,x_j\rangle=0$, as required. $\square$

## Scope and status

The original question does not explicitly exclude rank two. In rank two, facets are individual rays, so the facet condition is vacuous for a partition separating two distinct rays; a nonorthogonal acute wedge is an immediate exception. The [pending statement PR 160628](https://github.com/lefttosolve2/open-math-agents/pull/160628) explicitly excludes this degeneracy. The proof above addresses its intended nontrivial rank-at-least-three question.

The independent elementary proof described above has passed the Lean kernel and axiom audit. The first short argument using Winter is retained here with its original attribution. A best-effort source and literature audit found no earlier exact cone argument; this is not a claim of exhaustive priority verification.

The pending statement is not on upstream main. LeftToSolve's filing-order and prerequisite checks currently prevent a dependent proof submission, so neither platform acceptance nor open-problem credit is claimed. Once the prerequisite is approved and merged, the packaged proof must be checked against the actual merged statement before submission.

## Reference

Martin Winter, *Rigidity, Tensegrity, and Reconstruction of Polytopes Under Metric Constraints*, International Mathematics Research Notices **2024** (9), 7721–7747. [Published article, DOI 10.1093/imrn/rnad298](https://doi.org/10.1093/imrn/rnad298); [arXiv:2302.14194v2](https://arxiv.org/abs/2302.14194v2), Theorem 3.2 and Remark 3.7(i).
