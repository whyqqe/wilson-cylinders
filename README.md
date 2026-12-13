# Weak-coupling estimates for four-dimensional SU(2) Wilson cylinders

Hanyong Wang

## Manuscript

[WilsonCylinders](paper/WilsonCylinders.pdf) ([LaTeX](paper/WilsonCylinders.tex)) is the manuscript.

## Partial Lean 4 formalization

The accompanying Lean project uses Lean 4.33.1 and a pinned mathlib revision.

```sh
cd lean
lake exe cache get
lake build
```

### Formalization scope

- [`Wilson.Thermal`](lean/Wilson/Thermal.lean) proves the real determinant factor, strict convexity and endpoint maximization for positive finite sums of tilted modes, the Weiss endpoint difference, the thermal Legendre minimum, and a coexistence-location estimate from pressure errors and a supporting line.
- [`Wilson.ThermalSeries`](lean/Wilson/ThermalSeries.lean) evaluates the Stefan–Boltzmann coefficient, the Weiss cosine series through the fourth Bernoulli polynomial, and the first lattice correction coefficient through the sixth zeta value.
- [`Wilson.Spectrum`](lean/Wilson/Spectrum.lean) proves finite-spectrum dimension and multiplicity bounds from compressed distribution and trace estimates, together with a contraction bound and a covariance exception count.
- [`Wilson.SpectralMeasures`](lean/Wilson/SpectralMeasures.lean) proves the moment-to-distribution estimate in Proposition 9.1 using polynomial approximation and the absence of atoms in the reference measure. It carries finitely many unnormalized Laplace moment bounds to uniform energy-cutoff control.
- [`Wilson.SpectralCompression`](lean/Wilson/SpectralCompression.lean) uses singular values to bound the codimension of a common subspace on which each compressed operator is small.
- [`Wilson.SpectralBandCompression`](lean/Wilson/SpectralBandCompression.lean) combines the moment and dimension estimates to obtain a finite-spectrum multiplicity bound in each interval of positive reference mass.

Open inputs include the Wilson-to-Gaussian comparison, interacting thermal pressure asymptotics and infinite-volume Gibbs state construction, and deriving the compressed spectral estimates from the Wilson transfer and Maxwell probes. The vacuum application needs the Maxwell reference law and its small-energy asymptotic, probe packing, and the Wilson transfer's neutral slab map.
