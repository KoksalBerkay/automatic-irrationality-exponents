# Base Dependence of Irrationality Exponents for Automatic Sequences

The [paper](paper/Denktas%20-%20Base%20Dependence%20of%20Irrationality%20Exponents%20for%20Automatic%20Sequences.pdf) gives a single 2-automatic sequence whose digits represent
a number of irrationality exponent **36/5 in base 8** and **6 in every other base ≥ 7**.
Theorem B realizes the same pair with exceptional base `2w²` for every integer `w ≥ 2`
and bases `b ≥ 3w + 1`.

For a bounded sequence of nonnegative digits, Theorem A bounds the formal approximation
exponent of `Σ a_n z^n` by the irrationality exponent of `Σ a_n b^(-n-1)` via Hankel rank.
Section 5 gives a finite test for an increase in the polynomial gcd degree of a period
fraction. Determining the real exponent also requires error estimates and a covering argument.

## Citation

Köksal Berkay Denktaş. *Base Dependence of Irrationality Exponents for Automatic Sequences* (2026).
[doi:10.5281/zenodo.25157059](https://doi.org/10.5281/zenodo.25157059)

See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.

## License

© 2026 Köksal Berkay Denktaş. The paper, LaTeX source, original figures, notes, Lean proofs,
Python experiments and other original code are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
The [full license text](LICENSE) is included.

The modified [AMS bibliography style](paper/amsplain-doi.bst) retains its LaTeX Project Public License.

## Reproduction

From the repository root, run the following with Lean 4.31.0 and Lake. The project pins
Mathlib at `fabf563`.

```sh
lean/check.sh
```

The script builds all libraries and ends with
`AXIOM AUDIT OK (173 declarations; only propext, Classical.choice, Quot.sound)`.
The audit includes independent libraries, some with explicit hypotheses.
Appendix B distinguishes the formal statements from arguments given only in the paper.

Build the [manuscript](paper/Denktas%20-%20Base%20Dependence%20of%20Irrationality%20Exponents%20for%20Automatic%20Sequences.tex) using pdfLaTeX and BibTeX.

```sh
sh paper/build.sh
```

The first command below reproduces the normalized denominators in Section 2.
All four experiments use only the Python 3 standard library.

```sh
python3 experiments/aurifeuillean_family.py
python3 experiments/aurifeuillean_separation.py identity
python3 experiments/carry_control.py survey 1 1600 30
python3 experiments/hankel_gaps_modp.py 3000
```

## Lean libraries and supplementary notes

| Library | Contents |
|---|---|
| `HankelDigitRank`, `HankelSpectralTensor`, `HankelTransference`, `BaseFreeTransference` | Theorem A and Corollary 3.6 of the paper; tensor and spectral results of [hankel-spectral](notes/hankel-spectral.md) |
| `AurifeuilleanSeparation`, `AurifeuilleanExact`, `AurifeuilleanAutomatic`, `AurifeuilleanFamily` | Theorem B, automaticity and exact real exponents |
| `AurifeuilleanFormal` | Formal exponent upper bound for every `w ≥ 2`. The matching lower bound is on paper. |
| `AurifeuilleanSpecialization` | Divisibility for polynomial values in Lemma 4.4 and Proposition 5.1 |
| `CarryControl` | carries, repetitions and approximation chains ([carry-control](notes/carry-control.md)) |
| `CurvePeriodComplexity`, `CurvePeriodExponentialSums`, `CurvePeriodContinuedFractions`, `WindowedPeriodicDeviation`, `EffectiveAlgebraicDigitRuns` | partly conditional ([conditional-modules](notes/conditional-modules.md)) |
| `WittEnergyExtremality`, `ZonotopeCutDuality` | [atg-foundations](notes/atg-foundations.md) |
