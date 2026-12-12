# Fourier extension at the dimensional endpoint in Lorentz spaces

**Research draft · Awaiting peer review · 12 December 2026**

[One-page overview](Endpoint-Review.pdf) · [Six-page draft](LorentzEndpoint.pdf) · [Lean statement](Lean/Statement.lean) · [Verification log](REPLAY.log) · [中文核验说明](Verification-ZH.md)

[Zixuan He, Theorem 1](https://doi.org/10.5281/zenodo.25029447) announced the ordinary strong endpoint for every intermediate Hausdorff dimension in a preprint posted on **10 December 2026**. This project does not claim priority for that endpoint. The question here is whether one measure can attain it with both Lorentz bounds and pointwise Fourier decay.

For each integer $d\ge 1$ and each $0<\alpha<d$, set $p=2d/\alpha$. The construction gives a compactly supported probability measure $\mu$ on $\mathbb{R}^d$. Its support has Hausdorff and box dimension $\alpha$. **The same measure** satisfies both estimates below.

$$
\left\|\int e^{2\pi i x\cdot\xi}g(\xi)\,d\mu(\xi)\right\|_{L^{p,s}(\mathbb{R}^d)}
\le C_s \|g\|_{L^2(\mu)},\qquad 0<s\le\infty,
$$

$$
|\widehat{\mu}(x)|\le C(1+\|x\|)^{-\alpha/2}\qquad(x\in\mathbb{R}^d).
$$

The case $s=p$ is the ordinary Lebesgue estimate. For example, $s=1$ gives stronger integrability at the same exponent. The second estimate makes the support a Salem set.

**AI contribution and review status.** Youran Zou initiated and directed the project and reran the verification locally. ChatGPT and Codex generated most of the mathematical argument, manuscript and Lean code. The formal statement passed Lean and Nanoda checks. Its correspondence with the intended problem, the exposition and priority await independent expert review. No claim of priority or endorsement is made.

## How this compares with earlier work

[Ryou, p. 2](https://arxiv.org/pdf/2301.08651#page=2) states the general endpoint question in the introduction to a paper on the parabola. The support here is free to vary. Requiring it to lie on a prescribed parabola is a separate problem. The project concerns the existence part of [Łaba, Question 3.5](https://personal.math.ubc.ca/~ilaba/preprints/ICM-Proceedings-paper.pdf#page=7). It leaves open the general characterization of measures admitting such estimates.

[Łaba and Wang, Theorem 2](https://arxiv.org/pdf/1607.08302#page=3) cover the strict range $p>2d/\alpha$. [Chen and Seeger, Theorem A](https://arxiv.org/pdf/1509.00460#page=2) attain the Lebesgue endpoint for $\alpha=d/m$ with integers $m\ge 2$.

[He, *The strong Fourier restriction endpoint at every intermediate Hausdorff dimension*](https://zenodo.org/records/25029447) (v1.0, Theorem 1) states the dual restriction bound with input exponent $2d/(2d-\alpha)$. He mixes random cyclic translates of sparse digit sets, invokes the iteration principle in [Jinjun Li, *Fourier Restriction Beyond Dimension Data*, Proposition 2.2](https://arxiv.org/pdf/2610.11227v2#page=7), and takes a product of one-dimensional measures. Li's separate moment criterion has a bounded frame hypothesis which He's sparse weights do not satisfy.

The present construction alternates sampling and smoothing in the ambient space. It controls the extension operator and Fourier decay together. For $d\ge 2$, [Fraser, Corollary 5.1](https://arxiv.org/pdf/2405.05878v2#page=11) rules out a Salem set of intermediate dimension on a Cartesian product support of the form used by He. This observation concerns that product construction only. The sampling argument here adapts the greedy method of [Burstein, Iosevich and Krause](https://arxiv.org/abs/2609.12566).

**Review question.** Does an earlier result give this combination of estimates for one measure at every prescribed dimension? The comparison concerns the statements of the cited papers. We have not independently verified the proofs in those papers.

The [overview](Endpoint-Review.tex) illustrates the mechanism in ordinary $L^p$. The [full argument](LorentzEndpoint.tex) and Lean proof use a weighted norm and a larger sample size. Both PDFs were compiled with Tectonic 0.17.0. To rebuild them, run `tectonic Endpoint-Review.tex` and `tectonic LorentzEndpoint.tex`.

## Read the theorem first

Start with [Statement.lean](Lean/Statement.lean), declaration `Lorentz.lorentz_extension`. Its type uses Mathlib objects throughout. The proof imports the other modules in the package.

For every natural dimension d and real α with 0 < α < d, there exists a probability measure μ on Euclidean d-space with compact support F, full mass on F, Hausdorff dimension α and a logarithmic covering-number limit equal to α. Set p = 2d/α. The same μ admits an L²(μ) Fourier extension bound into every L^{p,s}, for 0 < s ≤ ∞. The statement also contains an explicit ordinary Lᵖ estimate, a Fourier decay bound of order α/2 and failure of σ-finiteness of the critical Hausdorff measure on F.

The finite-s inequality bounds the s-th power of the Lorentz quasi-norm by C times the s-th power of the L² norm. The constant may depend on s and precedes the quantifier over the input. The infinite index is the pointwise bound on t^{1/p} times the decreasing rearrangement for all t > 0. The Fourier phase is exp(2πi⟨x,ξ⟩). All source functions are complex-valued with an explicit `MemLp` hypothesis. The target measure is Lebesgue volume, with no frequency cutoff.

## What to check

| Question | Lean files and declarations |
| --- | --- |
| Does the displayed type have the intended quantifiers and normalization? | [Statement.lean](Lean/Statement.lean), `lorentz_extension` |
| Are the quantiles and the ordinary Lᵖ conclusion genuine? | [StrongLp.lean](Lean/StrongLp.lean), `Rearr.measure_rearr` and `strong_of_finite` |
| Can the main power be lowered? | [DimObstruction.lean](Lean/DimObstruction.lean), `Geom.no_smaller_weak` and `Geom.no_smaller_strong` |
| Are the three quantitative estimates simultaneous? | [EndpointGeometry.lean](Lean/EndpointGeometry.lean) and [PolyEndpoint.lean](Lean/PolyEndpoint.lean) |
| What are the covering consequences? | [Consequences.lean](Lean/Consequences.lean), [CoverCost.lean](Lean/CoverCost.lean), [PolyCoverCost.lean](Lean/PolyCoverCost.lean) |

The exponential weight exp(√k) yields all positive secondary indices. The linear weight 1+k gives a separate law with s > 2/3 and the weak endpoint. For this second law the covering overhead is (1+j)¹⁰. Neither result claims a sharp secondary index or the optimal covering overhead. The covering-cost obstruction in equation (20) assumes the stronger uniform interpolation-energy bound.

## Replay

The repository contains all 140 local Lean modules needed by [Audit.lean](Lean/Audit.lean). Five modules reuse the finite entropy argument from the [related DJR project](https://github.com/adamzou-08/djr-normalized-restriction) and are included as source. No separate checkout of that project is needed.

Use Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The toolchain, Lake manifest and Lake configuration are included. With elan, Lake, Git and Python 3.10 or later, run the following from the extracted directory. Preparing the dependencies requires network access or a matching local cache.

```sh
lake exe cache get
python3 verify.py --jobs 2
```

An existing prepared Lake project with the same Mathlib revision also works.

```sh
python3 verify.py --project /absolute/path/to/prepared/project --jobs 2
```

The default run builds from source in an empty temporary directory. It checks the Lean version and Mathlib revision, enables warnings as errors, disables both forms of automatic implicit parameters, and checks the axiom lists of all public roots in a fresh import. With low memory use `--jobs 1`. The optional `--resume` directory is for development only.

For additional verification, install compatible `leanexport`, `leanchecker` with `--from-export` support, and `nanoda_bin` on the executable search path. Then run the following command.

```sh
python3 verify.py --jobs 2 --kernels
```

This exports the named declarations in [Audit.lean](Lean/Audit.lean) and their transitive dependencies, checks the export with the Lean kernel and then with the independent Nanoda implementation. [Audit.json](Audit.json) forbids axioms outside `propext`, `Classical.choice` and `Quot.sound`. It also requests a human-readable rendering of the main statement. The export is regenerated locally. Compiled libraries, binary tools and the large intermediate export are excluded from the archive.

The recorded run used an existing prepared Mathlib checkout. The main build checked 140 modules and 17 audit roots. Nanoda accepted 62,180 declarations, including dependencies. [review.json](review.json) gives the counts and toolchain revisions. The hashes in TOOLS.sha256 identify the macOS arm64 executables used for this run. They are not installation instructions. The default replay only needs Lean and its project dependencies plus Python and Git. [REPLAY.log](REPLAY.log) contains the actual build output, module hashes, axiom reports and kernel results. [TOOLS.sha256](TOOLS.sha256) records the executables used for that run. [SHA256SUMS](SHA256SUMS) covers the proofs, build files, papers, logs and project guide. The navigation note in Lean/README.md and the checksum list itself are excluded. Use `shasum -a 256 -c SHA256SUMS` to check the extracted files.

## Correspondence with the proof proposal

| Equations | Where to look |
| --- | --- |
| (1) | `Statement`, `MainEndpoint`, `StrongLp` |
| (2) | `EndpointGeometry`, `PolyEndpoint`, `DimPolynomial`, `RearrBall`, `PolyBall`, `PairDecay`, `PolyPairDecay` |
| (3)–(5) | `NormCore`, `NormSquare`, `NormSeries`, `NormBonami`, `NormMidpoint`, `NormBanach`, `NormRestrict` |
| (6)–(8) | `RearrVolume`, `RearrDsq`, `RearrX`, `RearrUniform`, `RearrPolynomial` |
| (9)–(13) | `GreedLFourier`, `GreedLNet`, `GreedLDual`, `PairSelect`, `PairTail`, `PairIID`, `DimFourier` |
| (14)–(17) | `SmoothEmpirical`, `SmoothUniform`, `DimParseval`, `FrameBuild`, `FrameDecay`, `SmoothWeight`, `SmoothX`, `Translate` |
| (18)–(19) | `PairStage`, `RearrIteration`, `Joint`, `PolyPairStage`, `PolyIteration`, `PolyJoint` |
| Weak limit and geometry | `WeakExtension`, `WeakLimit`, `WeakRearr`, `UniformLimit`, `CompactLimit`, `DimNest`, `DimCover`, `DimCritical` |
| (20) | `GaussianUpper`, `GaussTransform`, `GaussLower`, `CoverCost`, `PolyCoverCost` |

## Proof choices

The proof uses a two-point inequality for Lʳ smoothness. It proves the smoothing bound on the finite sources needed by the construction, including a single Dirac mass for the initial step. The noise law is the squared modulus of an L²-normalized Schwartz bump supported in a ball of radius 1/4. This supplies Parseval identities on a fundamental cube. Finite support avoids a measurable-selection problem for fibre coefficients.

Stage j in the Lean recursion corresponds to stage j+1 in the note. The smoothing scale is 2^{−j−1}. The one-step estimates use an integer decay order at least 2/δ. The limit is taken along a weakly convergent subsequence of probability laws. The weighted quantile argument and the separate convergence of the local interpolation energy retain the same law for all indices. Dyadic covering and mass statements use eventual bounds, which allow constants to absorb finitely many initial scales.

The formalisation proves the stated end results. A separate proof in [GeneralSmoothing.lean](Lean/GeneralSmoothing.lean) gives the smoothing estimate for arbitrary input probability laws, using a globally measurable representative to construct the fibre coefficients. Its cutoff is the normalized Schwartz bump supported in the ball of radius 1/4 used by this construction. The proof does not impose regularity from below on the support or place the support on a prescribed curve.

## Supplementary verification

A 141st module, independent of the proof of the main theorem, records the extension of (14) to arbitrary input probability laws. Run `python3 verify.py --modules GeneralSmoothing` for its Lean replay. The original [supplementary log](SMOOTHING.log) records 37 reused modules and one new module. A [separate clean replay](SMOOTHING-CLEAN.log) rebuilt all 38 modules from source and checked the export with both kernels. Nanoda accepted 52,492 declarations. Its extra export can be reproduced with the commands below after the dependency setup. A separate run of the main checker remains available through the default command. The main and supplementary kernel checks share dependencies. Their declaration counts must not be added.

```sh
python3 verify.py --modules GeneralSmoothing --resume smoothing-build
export LEAN_PATH="$PWD/smoothing-build:$(lake env printenv LEAN_PATH)"
leanexport GeneralSmoothing -- Lorentz.Smooth.general_smoothing > smoothing.jsonl
leanchecker --from-export smoothing.jsonl
nanoda_bin Smoothing.json < smoothing.jsonl
```
