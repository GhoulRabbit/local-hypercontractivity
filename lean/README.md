# The diagonal witness in Lean 4

The Lean development is self-contained mathematical verification of the explicit family in the last subsection of [the paper](../paper.pdf). It uses Lean 4.19.0 and the Mathlib revision in [lakefile.toml](lakefile.toml).

## Exact statement

In [Witness.lean](Radius/Witness.lean), `Radius.witness_family` quantifies over all integers k ≥ 1. At n = 1000k it constructs a strictly positive function on n fair bits, normalizes it to have mean one, and proves both the L^(3/2) distance bound 2 · 2^(−15k) and strict failure of contraction into L^6. The last statement `Radius.arbitrarily_small_failure` takes any positive real radius and produces such an n and such a function. All moments use finite weighted sums.

* [Moments](Radius/Moments.lean) uses M(x) = x√x on nonnegative reals. Thus (E M(f))⁴ is the sixth power of the input norm. The distance estimate uses M on absolute values.
* [Laws](Radius/Laws.lean) defines product weights and a product conditional expectation. A retained bit is observed as `some` with its true value. The erased outcome is `none`. Their one-site output masses are 99/2000 for each bit value and 901/1000 for erasure. The proof sums over all inputs and observations, deriving the moments of a tensor product from the single-bit law.
* [Scale](Radius/Scale.lean) proves the gain bound by integer comparison at exponent 125 and constructs the normalized coefficient. Using (9,1) instead of (9/5,1/5) has no effect after normalization. The coefficient a satisfies M(a) · 14^n = M(h).
* [Averages](Radius/Averages.lean) proves positivity, mean, distance and the estimates of the two moments after dividing by the mean.
* [Witness](Radius/Witness.lean) compares the two moments strictly and quantifies over all radii.

This is a classical counterexample on the diagonal. The embedding into qubit erasure, the tensor-power radius theorem, the transition interval and the noncommutative inequalities are outside these Lean statements.

## Rebuild

From this directory, install the pinned Lean toolchain and use the pinned Mathlib repository.

```text
lake update
lake exe cache get
lake build
lake env python verify.py
```

With the matching compiled Mathlib libraries and their dependencies already on LEAN_PATH, one can also run `python verify.py --lean /path/to/lean` directly. Python 3.11 or newer works. The audit copies only sources into a fresh directory, uses warnings as errors, and prints the axioms of all 55 named lemmas and theorems. It rejects unexpected axioms. The [record](verification.txt) lists the source hashes and dependencies of the statements.
