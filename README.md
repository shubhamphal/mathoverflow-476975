# mathoverflow-476975

Lean 4 formalization resolving MathOverflow question 476975, *Does double stochastic integral have
exponential moments?*, asked by Isao (<https://mathoverflow.net/questions/476975>), by determining
the two-parameter exponential-moment phase transition for the planar Brownian truncated logarithmic
double stochastic integral `I` and the mutual intersection local time `J`.

## Main Results

For independent standard planar Brownian motions `W = (W_1, W_2)` and `W' = (W'_1, W'_2)` on
`[0, 1]`, let `I = int_0^1 int_0^1 log_+(|W_s - W'_t|^(-1)) dW_{1, s} dW'_{1, t}` and let `J` be
the `L^2` heat-kernel limit of `int_0^1 int_0^1 p_eps(W_s - W'_t) ds dt` with unit-mass planar heat
kernel `p_eps(z) = (2 * pi * eps)^(-1) * exp(-|z|^2 / (2 * eps))` (`Mathoverflow476975.lean`,
importing `Mathlib.Probability.Distributions.Gaussian.Real` and
`Mathlib.Probability.Independence.InfinitePi`):

- `exists_indepPlanarBMs_with_integrals`, `doubleLogIntegral_exists_unique_and_moments`,
  `doubleLogIntegral_reg_tendsto`, `intersectionLocalTime_exists_unique_and_mean`, and
  `expMoment_invariance`: canonical Levy-Ciesielski Haar-Schauder realization on `Fin 4 -> N -> R`,
  plus realization-independent `L^2` existence, almost-sure uniqueness, mollified `L^2`
  convergence, two-parameter Ito isometry with `E[I] = 0` and `0 < E[I^2]`, exact mean
  `E[J] = (log 2) / pi`, and joint-law invariance of `(I, J)`.
- `expMoment_lt_top_of_abs_lt` and `doubleLogIntegral_abs_tail_le`: for all `|lam| < 1 / (3 * pi)`
  and all `mu >= 0`, `E[exp(lam * I - mu * J)] <= E[exp(lam * I)] <= smallLambdaBound lam < top`
  (so `exp(lam * I - mu * J)` is integrable already at `mu = 0`), and
  `P(|I| >= u) <= 4 * exp(-u / (4 * pi))` for all `u >= 0`.
- `ellipseThreshold_bounds`, `lintegral_exp_small_intersection_eq_top`,
  `lintegral_exp_sub_penalty_eq_top`, `expMoment_eq_top_of_abs_gt`, and
  `expMoment_eq_top_of_ge_rational`: the confocal Joukowsky ellipse variational threshold satisfies
  `0 < ellipseThreshold < 71 / 20`, and for every `|lam| > ellipseThreshold` (in particular
  `|lam| >= 71 / 20`) and every `eta > 0`, `E[exp(lam * I) * 1_{J <= eta}] = top`, forcing
  `E[exp(lam * I - mu * J)] = top` for all `mu >= 0` and `E[exp(lam * I - Phi(J))] = top` for
  every penalty `Phi` bounded above on `[0, eta]`.
- `critLambda_phase_transition`, `mutualAmpereanIto_expMoment_transition`,
  `doubleRawLogIntegral_expMoment_eq_top`, and `mo_476975`: monotonicity, realization invariance,
  and uniform bounds `[1 / (3 * pi), ellipseThreshold]` for the upper and lower critical curves
  `critLambda P I J mu` and `critLambda P (-I) J mu` (`mu >= 0`); companion two-sided phase
  transition (`|beta| < 1 / 3` finite, `|beta| > 4 * pi` divergent for both signs and all
  `mu >= 0`) for the truncated mutual Amperean Ito integral; universal divergence for all
  `lam != 0` and `mu >= 0` for the untruncated double integral `Iraw`; and the combined resolution
  of MathOverflow question 476975.

## Repository Layout

- `Mathoverflow476975.lean`: complete self-contained formalization and public theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry point
  verified by `comparator` via `comparator.json`.
- `paper/mathoverflow_476975.tex` and `paper/mathoverflow_476975.pdf`: mathematical exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
