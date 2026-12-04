# arxiv-2612-04615

Lean 4 formalization of the differential spectra, differential uniformity, fiber geometry,
permutation classification, and fourth Walsh-Hadamard moments of the perturbed binary inverse
functions `f_a(x) = x^(2^m - 2) + a x^5` over finite fields `K` of cardinality `2^m` (`a != 0`),
resolving the odd-dimension differential-spectrum conjecture of Remark 8.10 (and the
differential-spectrum part of Section 10.1, Open Problem 5) together with the even-dimension
non-permutation problem of Section 9 in Marco Calderini, *On the Differential 4-Uniformity of
Polynomial Perturbations of the Inverse Function* (https://arxiv.org/abs/2612.04615, December 2,
2026).

## Main Results (`Arxiv261204615.lean`)

- **Odd-dimension differential spectrum** (`diffSpectrum_odd_param`, `diffSpectrum_odd`,
  `diffSpectrum_odd_galoisField`): for every odd `m >= 3`, `|K| = 2^m`, and `a != 0`,
  `omega_0 = 2^(m - 2) * (5 * 2^(m - 1) - 3)`, `omega_2 = 2^(2 * m - 2)`,
  `omega_4 = 2^(m - 2) * (2^(m - 1) - 1)`, and `omega_i = 0` for `i` outside `{0, 2, 4}` (also
  instantiated on `GaloisField 2 m`).
- **Kloosterman-Lucas sequence and exponential sums** (`kloostermanLucas_norm_identity`,
  `kloostermanLucas_abs_lt`, `carlitz_kloosterman_recurrence`, `binaryKloosterman_f4_ext`,
  `elliptic_f4_point_count`, `carlitz_cubic_trace_sum`): self-contained formal proofs of the
  discriminant `-15` norm relation and `|U_k| < 2 * 2^k` for `U_0 = 2`, `U_1 = -1`,
  `U_{k+2} = -U_{k+1} - 4 U_k`, Carlitz's binary Kloosterman extension recurrence, the evaluations
  `k(K; w) = (-1)^(k + 1) U_k` and `|E_w(K)| = 4^k + 1 - U_k` over `|K| = 4^k` at `w^2 + w = 1`,
  and Carlitz's cubic trace sums `-2(-2)^k` and `(-2)^k`.
- **Even-dimension differential spectra and uniformity classification** (`diffSpectrum_even_cube`,
  `diffSpectrum_even_noncube`, `diffUniformity_complete`): exact four-valued closed forms on
  `{0, 2, 4, 6}` in both the cube and non-cube regimes for all `k >= 1` (`|K| = 4^k`), and the
  equivalence `delta(f_a) = 4 <-> Odd m \/ m = 2 \/ (m = 4 /\ IsCubeElem a)` (with
  `delta(f_a) = 6` otherwise) for all `m >= 2`.
- **Dickson permutation, strict two-to-one property, Hermite invariant, and bijectivity**
  (`dicksonFive_bijective_odd`, `invQuinticParam_strictly_two_to_one_odd`,
  `hermite_power_sum_even`, `invQuinticParam_bijective_iff`): bijectivity of `D_5(w) = w^5 + w^3 + w`
  for odd `m`, strict two-to-one fibers with a fixed-point-free involution for odd `m >= 3`, the
  monomial Hermite sum `sum_x f_a(x)^(4^k - 7) = a^(2(4^k - 1)/3 - 1)` for `k >= 2`, and
  `Bijective f_a <-> m = 2 /\ ~IsCubeElem a` for all `m >= 2` and `a != 0`.
- **Fourth Walsh-Hadamard moments and second-order derivatives** (`walsh_fourth_moment_odd`,
  `walsh_fourth_moment_even`, `second_deriv_zero_count_odd`): exact fourth Walsh moments in odd and
  even dimensions, existence of `(u, v)` with `v != 0` and `W_{f_a}(u, v)^2 >= 3 * 2^m` for odd
  `m >= 3`, and exact count `2^m * (2^m - 2)` of vanishing nontrivial second-order derivatives for
  odd `m >= 3`. (A closed-form expression for the exact nonlinearity in general odd dimension
  remains open.)

## Repository Layout

- `Arxiv261204615.lean`: complete formalization (sole import `Mathlib.FieldTheory.Finite.Trace`).
- `Challenge.lean`, `Solution.lean`, `comparator.json`: statement stubs, solution entry point, and
  kernel comparator configuration for all 19 exported theorems.
- `paper/arxiv_2612_04615.tex`, `paper/arxiv_2612_04615.pdf`: companion mathematical exposition.
- `formalization.yaml`: formalization metadata and declaration alignment.

## Build

```sh
lake exe cache get
lake build
```

## License

Apache License 2.0 (see `LICENSE`).
