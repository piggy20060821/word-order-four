# Sharp bounds and stability for word-order optimality with three and four constituents

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · [Read the combined paper](unified/main.pdf) · [Proof and checks](unified/)

The revised treatment unifies the two endpoint proofs. It bounds the remaining spread of the frequencies when the score is close to its least possible value and gives sharp bounds for the denominator. [The earlier three-constituent project](https://github.com/piggy20060821/word-order-three-equality/tree/3bfd725c2755c6f6fe7ea37c65c93895628321e2) retains its own Lean proof.

## Original four-constituent study

The optimality index on the 24 four-constituent orders is bounded below by \(-66/49\). Equality requires two mutually reversed orders with weights both strictly above or both strictly below the common weight on the other 22 orders. The infimum is attained at support sizes 2, 22, 23, and 24.

[Paper PDF](paper/four-constituent-optimality.pdf) · [LaTeX source](paper/four-constituent-optimality.tex) · [Coefficient table](audit/coefficients.csv)

[Zenodo preprint DOI](https://doi.org/10.5281/zenodo.24994910)

## Check the result

The project pins Lean 4.36.0 and Mathlib v4.36.0. From the repository root, run:

```sh
lake exe cache get
lake build WordOrderFour.Infimum
lake env lean audit/Check.lean
node audit/replay.mjs
```

The main statements are `WordOrderFour.omega_lower_bound`, `WordOrderFour.omega_eq_iff`, `WordOrderFour.support_infimum`, and `WordOrderFour.support_attainment`. Separate lemmas identify the distance with shortest paths of adjacent swaps and the random baseline with the uniform mean over all reassignments. The finite checker verifies the nested-subset bounds via sixteen parallelizable subtrees. The coverage of the enumeration and the extension from integer coefficients to arbitrary real weights are proved in Lean. Closed finite checks use `native_decide`, so the axiom audit records the corresponding native evaluator dependencies.

The JavaScript replay independently computes all 300 coefficient rows. Its initial diagnostics are followed by the CSV header and data.
