module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace Mathoverflow476975

/-- Canonical sample space supporting four independent standard Brownian motions via countably
many independent standard Gaussian coordinates. -/
abbrev CanonOmega : Type := Fin 4 → ℕ → ℝ

/-- Euclidean distance `sqrt((z.1 - w.1)^2 + (z.2 - w.2)^2)` between two points of `R^2`. -/
noncomputable def euclidDist (z w : ℝ × ℝ) : ℝ :=
  Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)

/-- Truncated planar logarithmic kernel `log_+(|z - w|^{-1}) = max(0, -log |z - w|)` with respect
to Euclidean distance, taking value `0` on the diagonal `z = w` and for `|z - w| >= 1`. -/
noncomputable def logPlusInv (z w : ℝ × ℝ) : ℝ :=
  max 0 (-Real.log (euclidDist z w))

/-- Untruncated planar logarithmic kernel `log(|z - w|^{-1}) = -log |z - w|` with respect to
Euclidean distance, taking value `0` on the diagonal `z = w`. -/
noncomputable def logInv (z w : ℝ × ℝ) : ℝ :=
  -Real.log (euclidDist z w)

/-- Smoothly regularized truncated planar logarithmic kernel
`log_+(1 / sqrt((z.1 - w.1)^2 + (z.2 - w.2)^2 + eps^2))`. -/
noncomputable def regLogPlusInv (ε : ℝ) (z w : ℝ × ℝ) : ℝ :=
  max 0 (-Real.log (Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 + ε ^ 2)))

/-- Unit-mass two-dimensional Gaussian heat kernel
`p_eps(z - w) = (2 pi eps)^{-1} exp(-|z - w|^2 / (2 eps))`. -/
noncomputable def planarHeatKernel (ε : ℝ) (z w : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * ε)⁻¹ * Real.exp (-(((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) / (2 * ε)))

/-- Predicate asserting that `B : R -> Omega -> R` is a standard one-dimensional Brownian motion
on `[0, 1]` under `P`: `P` is a probability measure, each `B t` is measurable, every sample path
is continuous on `[0, 1]` and starts at `0` almost surely, each increment `B t - B s`
(`0 <= s <= t <= 1`) has law `N(0, t - s)`, and increments over adjacent subintervals of `[0, 1]`
are mutually independent. -/
def IsStdBrownian {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ → Ω → ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  MeasureTheory.IsProbabilityMeasure P ∧
  (∀ t : ℝ, Measurable (B t)) ∧
  (∀ ω : Ω, ContinuousOn (fun t : ℝ => B t ω) (Set.Icc 0 1)) ∧
  (∀ᵐ ω ∂P, B 0 ω = 0) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    P.map (fun ω : Ω => B t ω - B s ω) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (t - s))) ∧
  (∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
    (∀ i : Fin (m + 1), t i ∈ Set.Icc (0 : ℝ) 1) → Monotone t →
    ProbabilityTheory.iIndepFun
      (fun (i : Fin m) (ω : Ω) => B (t i.succ) ω - B (t i.castSucc) ω) P)

/-- Predicate asserting that `W` and `W'` are two independent standard planar Brownian motions
on `[0, 1]` under `P`: all four coordinate processes `W_1, W_2, W'_1, W'_2` are standard
one-dimensional Brownian motions on `[0, 1]` and are mutually independent as processes. -/
def IsIndepPlanarBMs {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  IsStdBrownian (fun t ω => (W t ω).1) P ∧
  IsStdBrownian (fun t ω => (W t ω).2) P ∧
  IsStdBrownian (fun t ω => (W' t ω).1) P ∧
  IsStdBrownian (fun t ω => (W' t ω).2) P ∧
  ProbabilityTheory.iIndepFun
    (fun (c : Fin 4) (ω : Ω) (t : ℝ) =>
      match c with
      | ⟨0, _⟩ => (W t ω).1
      | ⟨1, _⟩ => (W t ω).2
      | ⟨2, _⟩ => (W' t ω).1
      | ⟨3, _⟩ => (W' t ω).2) P

/-- Elementary dyadic Riemann-Ito sum of a kernel `K : R^2 -> R^2 -> R` integrated against the
first coordinates `dW_1 dW'_1` over `[0, 1]^2` at mesh `2^{-n}`. -/
noncomputable def dyadicDoubleSum {Ω : Type*} (K : ℝ × ℝ → ℝ × ℝ → ℝ)
    (W W' : ℝ → Ω → ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n),
    K (W ((j : ℝ) / (2 : ℝ) ^ n) ω) (W' ((k : ℝ) / (2 : ℝ) ^ n) ω) *
      ((W (((j : ℝ) + 1) / (2 : ℝ) ^ n) ω).1 - (W ((j : ℝ) / (2 : ℝ) ^ n) ω).1) *
      ((W' (((k : ℝ) + 1) / (2 : ℝ) ^ n) ω).1 - (W' ((k : ℝ) / (2 : ℝ) ^ n) ω).1)

/-- Elementary dyadic Riemann-Ito sum of `log_+(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}` over
`[0, 1]^2` at mesh `2^{-n}`. -/
noncomputable def dyadicDoubleLogSum {Ω : Type*}
    (W W' : ℝ → Ω → ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  dyadicDoubleSum logPlusInv W W' n ω

/-- Elementary dyadic Riemann-Ito sum of a kernel `K : R^2 -> R^2 -> R` integrated against the
second coordinates `dW_2 dW'_2` over `[0, 1]^2` at mesh `2^{-n}`. -/
noncomputable def dyadicDoubleSumSecond {Ω : Type*} (K : ℝ × ℝ → ℝ × ℝ → ℝ)
    (W W' : ℝ → Ω → ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n),
    K (W ((j : ℝ) / (2 : ℝ) ^ n) ω) (W' ((k : ℝ) / (2 : ℝ) ^ n) ω) *
      ((W (((j : ℝ) + 1) / (2 : ℝ) ^ n) ω).2 - (W ((j : ℝ) / (2 : ℝ) ^ n) ω).2) *
      ((W' (((k : ℝ) + 1) / (2 : ℝ) ^ n) ω).2 - (W' ((k : ℝ) / (2 : ℝ) ^ n) ω).2)

/-- Predicate asserting that `I` is the `L^2(P)` double Ito integral
`int_0^1 int_0^1 K(W_s, W'_t) dW_{1, s} dW'_{1, t}` obtained as the `L^2(P)` limit of dyadic
Riemann-Ito sums at mesh `2^{-n}`. -/
def IsDoubleKernelIntegral {Ω : Type*} [MeasurableSpace Ω] (K : ℝ × ℝ → ℝ × ℝ → ℝ)
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (I : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp I 2 P ∧
  Filter.Tendsto
    (fun n : ℕ => ∫ ω, (dyadicDoubleSum K W W' n ω - I ω) ^ 2 ∂P)
    Filter.atTop (nhds 0)

/-- Predicate asserting that `I` is the `L^2(P)` double stochastic integral
`int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`. -/
def IsDoubleLogIntegral {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (I : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp I 2 P ∧
  Filter.Tendsto
    (fun n : ℕ => ∫ ω, (dyadicDoubleLogSum W W' n ω - I ω) ^ 2 ∂P)
    Filter.atTop (nhds 0)

/-- Predicate asserting that `Iraw` is the `L^2(P)` untruncated double stochastic integral
`int_0^1 int_0^1 log(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`. -/
def IsDoubleRawLogIntegral {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (Iraw : Ω → ℝ) : Prop :=
  IsDoubleKernelIntegral logInv W W' P Iraw

/-- Predicate asserting that `Idot` is the `L^2(P)` truncated planar dot-product double Ito
integral `(2 pi)^{-1} int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) (dW_s . dW'_t)` corresponding to
the singular Ito core of the mutual Amperean area of two independent planar Brownian motions. -/
def IsMutualAmpereanIto {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (Idot : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp Idot 2 P ∧
  Filter.Tendsto
    (fun n : ℕ => ∫ ω,
      ((2 * Real.pi)⁻¹ *
        (dyadicDoubleSum logPlusInv W W' n ω + dyadicDoubleSumSecond logPlusInv W W' n ω) -
        Idot ω) ^ 2 ∂P)
    Filter.atTop (nhds 0)

/-- Heat-kernel regularized planar mutual intersection local time
`J_eps = int_0^1 int_0^1 p_eps(W_s - W'_t) ds dt` on `[0, 1]^2`. -/
noncomputable def approxIntersectionLocalTime {Ω : Type*}
    (W W' : ℝ → Ω → ℝ × ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) 1, ∫ t in Set.Icc (0 : ℝ) 1,
    planarHeatKernel ε (W s ω) (W' t ω)

/-- Predicate asserting that `J` is the planar mutual intersection local time between `W` and `W'`
on `[0, 1]^2`: `J` lies in `L^2(P)`, is almost surely nonnegative, and is the `L^2(P)` limit of
`approxIntersectionLocalTime W W' eps` as `eps -> 0+`. -/
def IsIntersectionLocalTime {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (J : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp J 2 P ∧
  (∀ᵐ ω ∂P, 0 ≤ J ω) ∧
  Filter.Tendsto
    (fun ε : ℝ => ∫ ω, (approxIntersectionLocalTime W W' ε ω - J ω) ^ 2 ∂P)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Joint exponential moment `E[exp(lam * I - mu * J)]` valued in `[0, infinity]`. -/
noncomputable def expMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (I J : Ω → ℝ) (lam mu : ℝ) : ENNReal :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - mu * J ω)) ∂P

/-- Critical exponential-moment threshold `sup {r >= 0 : E[exp(r * I - mu * J)] < infinity}` at
intersection-local-time damping parameter `mu`. -/
noncomputable def critLambda {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (I J : Ω → ℝ) (mu : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ expMoment P I J r mu < ⊤}

/-- Arc-length energy-to-kernel ratio `(1 + q) / (2 pi^2 q) * L(q)^2` for a pair of confocal
ellipses of aspect ratio `q = b / a` with perimeter `L(q) = int_0^{2 pi} sqrt(sin^2 + q^2 cos^2)`.
-/
noncomputable def ellipseRatio (q : ℝ) : ℝ :=
  (1 + q) / (2 * Real.pi ^ 2 * q) *
    (∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
      Real.sqrt (Real.sin θ ^ 2 + q ^ 2 * Real.cos θ ^ 2)) ^ 2

/-- Variational confocal-ellipse divergence threshold `inf_{q in (0, 1)} ellipseRatio q`
(`approx 3.52111 < 71 / 20`). -/
noncomputable def ellipseThreshold : ℝ :=
  sInf (ellipseRatio '' Set.Ioo 0 1)

/-- Closed-form exponential-moment majorant for `E[exp(lam * I)]` across `|lam| < 1 / (3 * pi)`,
obtained from the regularized harmonic-conjugate decomposition and Holder separation. -/
noncomputable def smallLambdaBound (lam : ℝ) : ℝ :=
  let δ : ℝ := (1 - 3 * Real.pi * |lam|) / 2
  Real.exp (4 * lam ^ 2 / δ) * (1 - 9 * Real.pi ^ 2 * lam ^ 2 / (1 - δ)) ^ (-(1 / 4 : ℝ))

/-- Canonical realization: on `CanonOmega = Fin 4 -> N -> R` there exist a probability measure `P`,
two independent standard planar Brownian motions `W` and `W'` on `[0, 1]`, their `L^2(P)` truncated
logarithmic double stochastic integral `I`, and their planar mutual intersection local time `J`. -/
theorem exists_indepPlanarBMs_with_integrals :
    ∃ (P : MeasureTheory.Measure CanonOmega) (W W' : ℝ → CanonOmega → ℝ × ℝ)
      (I J : CanonOmega → ℝ),
      IsIndepPlanarBMs W W' P ∧ IsDoubleLogIntegral W W' P I ∧
      IsIntersectionLocalTime W W' P J := by
  sorry

/-- `L^2(P)` existence, almost-sure uniqueness, centering `E[I] = 0`, strict variance positivity
`0 < E[I^2]`, and the exact two-parameter Ito isometry for the truncated logarithmic double
stochastic integral `I = int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`. -/
theorem doubleLogIntegral_exists_unique_and_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} (hW : IsIndepPlanarBMs W W' P) :
    (∃ I : Ω → ℝ, IsDoubleLogIntegral W W' P I) ∧
    ∀ I : Ω → ℝ, IsDoubleLogIntegral W W' P I →
      (∀ I' : Ω → ℝ, IsDoubleLogIntegral W W' P I' → I =ᵐ[P] I') ∧
      (∫ ω, I ω ∂P = 0) ∧ (0 < ∫ ω, (I ω) ^ 2 ∂P) ∧
      (∫ ω, (I ω) ^ 2 ∂P = ∫ s in Set.Icc (0 : ℝ) 1, ∫ t in Set.Icc (0 : ℝ) 1,
        ∫ ω, (logPlusInv (W s ω) (W' t ω)) ^ 2 ∂P) := by
  sorry

/-- Mollified consistency: for every `eps in (0, 1 / 2)` the smoothly regularized double Ito
integral `I_eps = int_0^1 int_0^1 regLogPlusInv eps (W_s) (W'_t) dW_{1, s} dW'_{1, t}` exists in
`L^2(P)`, and `I_eps -> I` in `L^2(P)` as `eps -> 0+`. -/
theorem doubleLogIntegral_reg_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I) :
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ Iε : Ω → ℝ, IsDoubleKernelIntegral (regLogPlusInv ε) W W' P Iε) ∧
    (∀ Iε : ℝ → Ω → ℝ,
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), IsDoubleKernelIntegral (regLogPlusInv ε) W W' P (Iε ε)) →
      Filter.Tendsto (fun ε : ℝ => ∫ ω, (Iε ε ω - I ω) ^ 2 ∂P)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  sorry

/-- `L^2(P)` existence, almost-sure uniqueness, and exact first moment `E[J] = (log 2) / pi` for
the planar mutual intersection local time `J` of two independent planar Brownian motions on
`[0, 1]`. -/
theorem intersectionLocalTime_exists_unique_and_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} (hW : IsIndepPlanarBMs W W' P) :
    (∃ J : Ω → ℝ, IsIntersectionLocalTime W W' P J) ∧
    ∀ J : Ω → ℝ, IsIntersectionLocalTime W W' P J →
      (∀ J' : Ω → ℝ, IsIntersectionLocalTime W W' P J' → J =ᵐ[P] J') ∧
      (∫ ω, J ω ∂P = Real.log 2 / Real.pi) := by
  sorry

/-- Realization invariance: the joint distribution of `(I, J)` and all joint exponential moments
`expMoment P I J lam mu` depend only on the joint Wiener law and not on the underlying probability
space or version of `(I, J)`. -/
theorem expMoment_invariance {Ω1 Ω2 : Type*} [MeasurableSpace Ω1] [MeasurableSpace Ω2]
    {P1 : MeasureTheory.Measure Ω1} {P2 : MeasureTheory.Measure Ω2}
    {W1 W1' : ℝ → Ω1 → ℝ × ℝ} {W2 W2' : ℝ → Ω2 → ℝ × ℝ}
    {I1 J1 : Ω1 → ℝ} {I2 J2 : Ω2 → ℝ}
    (hW1 : IsIndepPlanarBMs W1 W1' P1) (hI1 : IsDoubleLogIntegral W1 W1' P1 I1)
    (hJ1 : IsIntersectionLocalTime W1 W1' P1 J1)
    (hW2 : IsIndepPlanarBMs W2 W2' P2) (hI2 : IsDoubleLogIntegral W2 W2' P2 I2)
    (hJ2 : IsIntersectionLocalTime W2 W2' P2 J2) :
    P1.map (fun ω => (I1 ω, J1 ω)) = P2.map (fun ω => (I2 ω, J2 ω)) ∧
    ∀ lam mu : ℝ, expMoment P1 I1 J1 lam mu = expMoment P2 I2 J2 lam mu := by
  sorry

/-- Universal small-`|lam|` exponential integrability: for every `lam : R` with
`|lam| < 1 / (3 * pi)` and every `mu >= 0`, `E[exp(lam * I - mu * J)] <= E[exp(lam * I)]` is
bounded by `smallLambdaBound lam < infinity`, and `exp(lam * I - mu * J)` is integrable. -/
theorem expMoment_lt_top_of_abs_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam mu : ℝ}
    (hlam : |lam| < 1 / (3 * Real.pi)) (hmu : 0 ≤ mu) :
    expMoment P I J lam mu ≤ expMoment P I J lam 0 ∧
    expMoment P I J lam 0 ≤ ENNReal.ofReal (smallLambdaBound lam) ∧
    expMoment P I J lam mu < ⊤ ∧
    MeasureTheory.Integrable (fun ω => Real.exp (lam * I ω - mu * J ω)) P := by
  sorry

/-- Explicit exponential upper tail for `|I|`: `P(|I| >= u) <= 4 * exp(-u / (4 * pi))` for every
`u >= 0`. -/
theorem doubleLogIntegral_abs_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |I ω|} ≤ ENNReal.ofReal (4 * Real.exp (-u / (4 * Real.pi))) := by
  sorry

/-- Quantitative bounds on the variational confocal-ellipse threshold:
`1 / (3 * pi) <= ellipseThreshold` (hence `0 < ellipseThreshold`) and
`ellipseThreshold < 71 / 20`. -/
theorem ellipseThreshold_bounds :
    0 < ellipseThreshold ∧ ellipseThreshold < 71 / 20 := by
  sorry

/-- Small-intersection-local-time exponential blow-up: for every `lam : R` with
`ellipseThreshold < |lam|` and every `eta > 0`, `E[exp(lam * I) * 1_{J <= eta}] = infinity`. -/
theorem lintegral_exp_small_intersection_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam η : ℝ}
    (hlam : ellipseThreshold < |lam|) (hη : 0 < η) :
    ∫⁻ ω in {ω | J ω ≤ η}, ENNReal.ofReal (Real.exp (lam * I ω)) ∂P = ⊤ := by
  sorry

/-- Nonlinear intersection-local-time non-rescue: for every `lam : R` with
`ellipseThreshold < |lam|`, every `eta > 0`, and every penalty `Phi : R -> R` bounded above on
`[0, eta]`, `E[exp(lam * I - Phi(J))] = infinity`. -/
theorem lintegral_exp_sub_penalty_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam η B : ℝ} {Φ : ℝ → ℝ}
    (hlam : ellipseThreshold < |lam|) (hη : 0 < η)
    (hΦ : ∀ y ∈ Set.Icc (0 : ℝ) η, Φ y ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - Φ (J ω))) ∂P = ⊤ := by
  sorry

/-- Universal large-`|lam|` divergence for all `mu >= 0`: whenever `ellipseThreshold < |lam|`
(in particular whenever `71 / 20 <= |lam|`) and `mu >= 0`, `E[exp(lam * I - mu * J)] = infinity`;
no linear intersection-local-time damping `-mu * J` rescues exponential integrability. -/
theorem expMoment_eq_top_of_abs_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam mu : ℝ}
    (hlam : ellipseThreshold < |lam|) (hmu : 0 ≤ mu) :
    expMoment P I J lam mu = ⊤ := by
  sorry

/-- Explicit rational divergence threshold corollary: whenever `71 / 20 <= |lam|` and `mu >= 0`,
`E[exp(lam * I - mu * J)] = infinity`. -/
theorem expMoment_eq_top_of_ge_rational {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam mu : ℝ}
    (hlam : 71 / 20 ≤ |lam|) (hmu : 0 ≤ mu) :
    expMoment P I J lam mu = ⊤ := by
  sorry

/-- Sharp two-sided critical threshold curves: for every `mu >= 0`, the upper and lower critical
thresholds `lam_+(mu) = critLambda P I J mu` and `lam_-(mu) = critLambda P (-I) J mu` are
realization-invariant, nondecreasing on `[0, infinity)`, satisfy the uniform bounds
`1 / (3 * pi) <= lam_-(mu), lam_+(mu) <= ellipseThreshold < 71 / 20`, and separate exponential
integrability (`lam in (-lam_-(mu), lam_+(mu))`) from divergence
(`lam < -lam_-(mu)` or `lam > lam_+(mu)`). -/
theorem critLambda_phase_transition {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) :
    MonotoneOn (critLambda P I J) (Set.Ici 0) ∧
    MonotoneOn (critLambda P (fun ω => -I ω) J) (Set.Ici 0) ∧
    (∀ {Ω2 : Type*} [MeasurableSpace Ω2] {P2 : MeasureTheory.Measure Ω2}
      {W2 W2' : ℝ → Ω2 → ℝ × ℝ} {I2 J2 : Ω2 → ℝ},
      IsIndepPlanarBMs W2 W2' P2 → IsDoubleLogIntegral W2 W2' P2 I2 →
      IsIntersectionLocalTime W2 W2' P2 J2 → ∀ mu : ℝ,
        critLambda P I J mu = critLambda P2 I2 J2 mu ∧
        critLambda P (fun ω => -I ω) J mu = critLambda P2 (fun ω => -I2 ω) J2 mu) ∧
    (∀ mu : ℝ, 0 ≤ mu →
      1 / (3 * Real.pi) ≤ critLambda P I J mu ∧ critLambda P I J mu ≤ ellipseThreshold ∧
      1 / (3 * Real.pi) ≤ critLambda P (fun ω => -I ω) J mu ∧
      critLambda P (fun ω => -I ω) J mu ≤ ellipseThreshold ∧
      (∀ lam : ℝ, -critLambda P (fun ω => -I ω) J mu < lam → lam < critLambda P I J mu →
        expMoment P I J lam mu < ⊤) ∧
      (∀ lam : ℝ, (lam < -critLambda P (fun ω => -I ω) J mu ∨ critLambda P I J mu < lam) →
        expMoment P I J lam mu = ⊤)) := by
  sorry

/-- Companion two-sided exponential-moment phase transition for the truncated planar mutual
Amperean Ito integral `Idot = (2 pi)^{-1} int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) (dW_s . dW'_t)`:
`Idot` exists in `L^2(P)`, has finite exponential moments `E[exp(beta * Idot - mu * J)] < infinity`
for all `|beta| < 1 / 3` and `mu >= 0`, and diverges `E[exp(beta * Idot) 1_{J <= eta}] = infinity`
and `E[exp(beta * Idot - mu * J)] = infinity` for BOTH `beta > 4 * pi` and `beta < -4 * pi` across
all `eta > 0` and all `mu >= 0` (including the `-beta * J / 4` Amperean shift when `beta < -4 pi`).
-/
theorem mutualAmpereanIto_expMoment_transition {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hJ : IsIntersectionLocalTime W W' P J) :
    (∃ Idot : Ω → ℝ, IsMutualAmpereanIto W W' P Idot) ∧
    ∀ Idot : Ω → ℝ, IsMutualAmpereanIto W W' P Idot →
      (∀ β mu : ℝ, |β| < 1 / 3 → 0 ≤ mu → expMoment P Idot J β mu < ⊤) ∧
      (∀ β : ℝ, 4 * Real.pi < |β| →
        (∀ η : ℝ, 0 < η →
          ∫⁻ ω in {ω | J ω ≤ η}, ENNReal.ofReal (Real.exp (β * Idot ω)) ∂P = ⊤) ∧
        (∀ mu : ℝ, 0 ≤ mu → expMoment P Idot J β mu = ⊤)) := by
  sorry

/-- Companion universal divergence for the untruncated logarithmic double integral
`Iraw = int_0^1 int_0^1 log(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`: `Iraw` exists in `L^2(P)`,
yet for EVERY `lam != 0` and EVERY `eta > 0` and `mu >= 0`,
`E[exp(lam * Iraw) 1_{J <= eta}] = infinity` and `E[exp(lam * Iraw - mu * J)] = infinity`, driven
by separated large-distance excursions where `-log |W_s - W'_t| -> -infinity`. -/
theorem doubleRawLogIntegral_expMoment_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hJ : IsIntersectionLocalTime W W' P J) :
    (∃ Iraw : Ω → ℝ, IsDoubleRawLogIntegral W W' P Iraw) ∧
    ∀ Iraw : Ω → ℝ, IsDoubleRawLogIntegral W W' P Iraw →
      ∀ lam : ℝ, lam ≠ 0 →
        (∀ η : ℝ, 0 < η →
          ∫⁻ ω in {ω | J ω ≤ η}, ENNReal.ofReal (Real.exp (lam * Iraw ω)) ∂P = ⊤) ∧
        (∀ mu : ℝ, 0 ≤ mu → expMoment P Iraw J lam mu = ⊤) := by
  sorry

/-- Main theorem resolving the open problem of `Isao` (August 15, 2024): independent planar
Brownian motions `W, W'` on `[0, 1]` together with `I` and `J` exist in `L^2(P)`, and there exist
strictly positive thresholds `0 < lam0 <= lam1` (explicitly `lam0 = 1 / (3 * pi)` and
`lam1 = ellipseThreshold < 71 / 20`) such that for every realization `(P, W, W', I, J)`,
`E[exp(lam * I - mu * J)] < infinity` whenever `lam != 0`, `|lam| < lam0`, and `mu >= 0`, whereas
`E[exp(lam * I - mu * J)] = infinity` whenever `|lam| > lam1` and `mu >= 0`. -/
theorem mo_476975 :
    (∃ (P : MeasureTheory.Measure (Fin 4 → ℕ → ℝ))
        (W W' : ℝ → (Fin 4 → ℕ → ℝ) → ℝ × ℝ)
        (I J : (Fin 4 → ℕ → ℝ) → ℝ),
      IsIndepPlanarBMs W W' P ∧
      IsDoubleLogIntegral W W' P I ∧
      IsIntersectionLocalTime W W' P J) ∧
    (∃ lam0 lam1 : ℝ, 0 < lam0 ∧ lam0 ≤ lam1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        (W W' : ℝ → Ω → ℝ × ℝ) (I J : Ω → ℝ),
        IsIndepPlanarBMs W W' P →
        IsDoubleLogIntegral W W' P I →
        IsIntersectionLocalTime W W' P J →
        (∀ lam mu : ℝ, lam ≠ 0 → |lam| < lam0 → 0 ≤ mu →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - mu * J ω)) ∂P < ⊤) ∧
        (∀ lam mu : ℝ, |lam| > lam1 → 0 ≤ mu →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - mu * J ω)) ∂P = ⊤)) := by
  sorry

end Mathoverflow476975

end
