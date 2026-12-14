# First Person and Third Person

[中文研究指南](docs/START.zh-CN.md) · [Mathematical framework](notes/2026-12-14-stage-03.md) · [Lean library](Perspective.lean)

A working research notebook on a possible meta-structural account of representation, perspective, invariance, and subjective experience.

The central suspicion is that many apparently unrelated phenomena in mathematics, algorithms, physics, and consciousness research repeatedly instantiate a common family of structures:

- one underlying relational object admits multiple presentations;
- transformations move between presentations;
- some structure is invariant under those transformations;
- different presentations make different primitives explicit or implicit;
- local/global, process/object, observer-relative/observer-neutral, and first-person/third-person distinctions may be special cases of this more general pattern.

The project is deliberately **not** yet a theory of consciousness. The immediate goal is to formalize the meta-language first: objects as relational profiles, relations between relations, classes of transformations, invariants, obstructions, and perspectival pointing. Consciousness is then treated as a test case: if first-person structure falls out naturally from this framework, the hard problem may be partly a problem of representation and perspectival structure rather than a search for a special physical substance.

## Current working hypothesis

Let an unpointed relational world be $W$. Introducing a perspective index $p$ yields a pointed structure

$$
(W,p).
$$

This does not necessarily add a new physical entity. Instead, it makes a new family of indexical relations well-defined: here/there, self/other, accessible/inaccessible, reachable/unreachable, before/after-relative-to-a-history, etc.

A forgetful operation

$$
U:(W,p)\to W
$$

removes the distinguished perspective. This suggests a structural asymmetry. First-person-to-third-person may be modeled by forgetting the index. In the reverse direction, there is no choice of $p$ that respects every isomorphism across all inhabited worlds in Stage 03. Particular worlds can still have distinguished points.

The unresolved step is the distinction between **extrinsic pointing** and **intrinsic perspective**. An external mathematician can mark a node $p$ in a graph without creating experience. A theory of subjectivity therefore needs a purely relational criterion for when a perspective is instantiated by the system itself rather than imposed by an observer.

A current refinement is that **what-it-is-like may itself be a perspective-indexed relational quantity**. In that picture, first-person structure is fundamental, phenomenal character is induced relative to an intrinsic perspective, and the idea of qualia as a separate private substance may be a later reification performed by intelligent self-modeling.

## Important separation

**Intelligence and subjective experience are separate axes.** Intelligence concerns computation, modeling, prediction, control, self-description, and reportability. Subjective experience, if this framework is on the right track, concerns intrinsic presentation or intrinsic perspectival structure. A system could in principle have experience without enough intelligence to model or report that experience; conversely, high intelligence alone does not establish experience.

## Stage notes

- [Stage 01 — Relational / Perspectival Meta-Structure](notes/2026-08-12-stage-01.md)
- [Stage 02 — Phenomenal Character as Perspective-Indexed Relation](notes/2026-08-12-stage-02-phenomenal-relations.md)
- [Stage 03 — What survives forgetting a point?](notes/2026-12-14-stage-03.md)

## Check the mathematics

Install [elan](https://lean-lang.org/install/) and Python 3.10 or newer. The repository pins Lean 4.36.0 and uses the bundled libraries and Python standard library. Run from the repository root, using `python3` where appropriate.

```sh
python scripts/check.py
python scripts/explore.py
python scripts/explore.py --extended
```

The [verification command](scripts/check.py) builds the library with warnings treated as errors, checks imports and axiom dependencies, replays declarations with Lean's kernel and runs finite regression tests. [GitHub Actions](.github/workflows/verify.yml) runs the same command on pushes and pull requests. For a quick edit cycle, use `lake build`.

The two searches compare five and six observable properties against exact symmetry classes on small directed graphs. [One three-vertex counterexample](Perspective/Counterexample.lean) has a separate Lean proof. The enumeration counts are experimental results.

## Status

The first model has a single binary relation. It gives precise results about point selection, forgetting, and distinguishability. A [dynamical extension](Perspective/Dynamics.lean) proves that a return path is necessary but insufficient for a local perturbation to affect its origin later, when edges encode permitted inputs. Intrinsic perspective and phenomenal character remain open.
