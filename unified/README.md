# Sharp bounds and stability for word-order optimality with three and four constituents

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · 29 December 2026 · Consolidated manuscript

[PDF](main.pdf) · [LaTeX](main.tex) · [Lean theorems](../WordOrderFour/Exact/) · [Statements and dependencies](checks/exact.log) · [Independent checks](checks/)

This revision combines the earlier [three-constituent paper](https://doi.org/10.5281/zenodo.25010612) and [four-constituent paper](https://doi.org/10.5281/zenodo.24994910). The endpoint values for two positive weights already appear in [Ferrer-i-Cancho, Appendix B.3](https://arxiv.org/pdf/2604.01938v7#page=19). His [question on larger supports](https://arxiv.org/pdf/2604.01938v7#page=21) concerns three constituents. The earlier papers extend the inequalities to all support sizes. They establish a lower endpoint of −3/2 and −66/49, respectively, and characterize equality.

## What this revision adds

If the score is ε above the endpoint, removing at most two extreme weights leaves a range at most (11/5)ε or 4ε times the original range. When two weights are removed, their orders are reverses of each other and both lie at the same end of the sorted list. The estimate also allows a single exception. Section 4.1 bounds the denominator by 14/5 or 1960/23 times the squared range. Both bounds are attained by putting unit weight on the orders in which one fixed constituent precedes another, and zero on all other orders.

## Verify the results

From the repository root, use a C++17 compiler (GCC or Clang) and Python 3. No numerical libraries are required.

~~~sh
bash unified/checks/replay.sh --tables
python3 unified/checks/examples.py
~~~

The first command recreates both tables by enumerating outer sets, checks the 300 four-constituent inequalities against the original inner-set table, and checks 20,670 triples over exact rationals. The output distinguishes the residual range (factors 11/5 and 4) from the error of moving to the midpoint (factors 11/10 and 2). The second runs additional finite regression tests. It does not compute the minimum over every placement of 24 weights.

For Lean 4.36.0, from the same directory, run

~~~sh
lake exe cache get
bash unified/checks/replay.sh
lake build WordOrderFour.Infimum
lake env lean audit/Check.lean
~~~

The replay script also builds `WordOrderFour.Exact` and checks the output of [audit/Exact.lean](../audit/Exact.lean) against the stored transcript. It defaults to one Lean worker. The two later commands concern the earlier four-constituent endpoint, equality and support proofs.

* [Three.lean](../WordOrderFour/Exact/Three.lean) and [FourStability.lean](../WordOrderFour/Exact/FourStability.lean) prove the residual range bounds for every admissible weight vector. The `sorted` theorems allow any tie breaking in nonincreasing order.
* [Sharp.lean](../WordOrderFour/Exact/Sharp.lean) proves the upper bounds and verifies explicit extremizers, including the zero and unit weights.
* [Stability.lean](../WordOrderFour/Stability.lean) proves the decomposition and summation argument. [Design.lean](../WordOrderFour/Exact/Design.lean) connects the integer tests to the real score. Finite checks for both metrics use `native_decide`, so the concrete proofs trust Lean's native compiler and evaluator. The C++ and Python checks run separately and are not inputs to Lean.

The [three-constituent project](https://github.com/piggy20060821/word-order-three-equality/tree/3bfd725c2755c6f6fe7ea37c65c93895628321e2) checks the original six-cycle results separately. The final section of the paper describes the division of work.

This revision was drafted and checked with OpenAI Codex. See the manuscript for provenance and attribution. The author makes the new manuscript and accompanying checks available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
