# Weak-coupling estimates for four-dimensional SU(2) Wilson cylinders

Hanyong Wang

## Manuscript

[WilsonCylinders](paper/WilsonCylinders.pdf) ([LaTeX](paper/WilsonCylinders.tex)) is the manuscript.

## Lean 4

The accompanying Lean project uses Lean 4.33.1 and a pinned mathlib revision.

```sh
cd lean
lake exe cache get
lake build
```

### Formalization scope

- [`Wilson.Thermal`](lean/Wilson/Thermal.lean) proves the real determinant factor, strict convexity and endpoint maximization for positive finite sums of tilted modes, the Weiss endpoint difference, the thermal Legendre minimum, and a coexistence-location estimate from pressure errors and a supporting line.
- [`Wilson.Spectrum`](lean/Wilson/Spectrum.lean) proves finite-spectrum dimension and multiplicity bounds from compressed distribution and trace estimates, together with a contraction bound and a covariance exception count.

Open inputs include the Wilson-to-Gaussian comparison, thermal pressure asymptotics and infinite-volume Gibbs state construction, and deriving the compressed spectral estimates from the Wilson transfer and Maxwell probes.
