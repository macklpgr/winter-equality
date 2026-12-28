# Winter's flag inequality at every height

A complete flag of a convex polytope P is a chain vertex ⊂ edge ⊂ … ⊂ P with one face of each dimension. Martin Winter proved in 2026 that the volume of P, times the volume of the polar of P − P, is at most F(P)/(d!)², where F(P) is the number of complete flags and d is the dimension.

This paper cuts the inequality into slices. Take a point x of P and a direction u, and ask how far up x lies between the two supporting hyperplanes of P with normal u: 0 at the bottom, 1 at the top.

> **Theorem.** At every height z between 0 and 1, the density of these heights is at most F(P)/(d!)² times a fixed function k_d(z) that doesn't depend on P. If P is, up to an affine map, a face of a Hanner polytope, there is equality at every height. Otherwise the inequality is strict at every height.

Adding up over all heights gives Winter's inequality back. For origin-symmetric P it also follows that the volume of a ball in the Funk geometry of P, centred at the origin and divided by the number of flags, is largest for Hanner polytopes, whatever the radius. This is one limiting case, for polytopes, of a conjecture of Faifman, Vernicos and Walsh.

- The paper: [PDF](paper/main.pdf), [source](paper/main.tex), [Hexagon 2612.10290](https://hexagonmath.org/2612.10290), [interactive page](https://onlytheorems.com/paper/winter-equality)
- The Lean proof of the equality cases: [Audit.lean](lean/Audit.lean) has the statements with their definitions written out
- Tests: [equality.py](check/equality.py), [heights.py](check/heights.py), with their [output](check/output.txt)

## Earlier work

Winter conjectured that equality in his inequality holds exactly for faces of Hanner polytopes. [Zichen Huang proved this first](https://doi.org/10.5281/zenodo.25237831), in a preprint of 15 December 2026 with a Lean proof. We found our proof independently, before we knew of Huang's, and include it because the theorem above uses it. The paper says where the two agree and differ. [Jiménez Cuevas](https://arxiv.org/abs/2612.27953) had proved the conjecture up to dimension four and for zonotopes.

## Check it yourself

You need [Lean](https://lean-lang.org/install/).

```sh
cd lean
lake exe cache get
lake build
```

The build ends with the axioms behind each theorem. They should be `propext`, `Classical.choice` and `Quot.sound`, the standard three. Our build of this folder on 28 December 2026 passed, with the output in [lean/audit.txt](lean/audit.txt), and `leanchecker` replayed all 72 modules without an error. Lean covers Winter's inequality and its equality cases. The theorem on single heights and the result on Funk balls have ordinary proofs only.

The tests need Python 3. They take about half a minute.

```sh
sh check/all.sh
```

## Who did what

The mathematics was found and written by AI systems run by Mack Grenfell. GPT-6.3 Astra, working in Codex, found the proof of the equality cases and the comparison of distributions behind the theorem, and wrote the Lean proof and a first draft. Claude Opus 5.6 checked and rewrote the proofs, brought the comparison into its form for single heights, connected it with the conjecture on Funk balls, and wrote the tests and the text.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The folder [lean/ThirdParty/Funk](lean/ThirdParty/Funk) is adapted from [K. Kitamura's proof of Kalai's flag conjecture](https://github.com/KitaKen1/funk-volume-kalai-flags) and stays under its [Apache 2.0 licence](lean/ThirdParty/LICENSE).
