-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import XYHeisenberg.Proofs.Interfaces
public import XYHeisenberg.Proofs.CodingFKG
public import XYHeisenberg.Proofs.CodingSpinLaw
public import XYHeisenberg.Proofs.CodingSweep

@[expose] public section

/-!
# Proposition 11.2 (`prop:coding`): Finitary Coding Foundations and Stage 4 Exact Final Sweep

Entrypoint module publicly importing and re-exporting the proved, self-contained coding submodules:
- `XYHeisenberg.Proofs.CodingFKG`: translation-invariant lexicographic ordering `siteLe` /
  `sortedSites`, 1D inverse-CDF `invCDF1D`, multivariate continuous and discrete Boolean FKG and
  Holley inequalities, and sequential quantile samplers `cubeSeqSample` and `cubeSignSample` with
  subset monotone couplings and tie-free local constancy.
- `XYHeisenberg.Proofs.CodingSpinLaw`: quadrant (`circleSpinFromQuad`) and Archimedes cylindrical
  (`sphereSpinFromSpin2`) single-site factorizations of `uniformSpin 2` and `uniformSpin 3`, and
  uniform `[0, 1]^2 → Spin n` pushforward samplers `spinFromUnitPair2`, `spinFromUnitPair3`,
  `exists_spinFromUnitPair`.
- `XYHeisenberg.Proofs.CodingSweep`: greedy `(2d + 1)`-coloring `siteColor` (`iidQuantiles_goodPrio`),
  independent channel splitting on `Measure.infinitePi` and `iidSiteLabels d`, single-site Gibbs
  rejection sampler `rejectSample` (`map_rejectSample_eq_gibbsKernel`), color-by-color DLR measure
  preservation (`map_updateColor_of_proper`), and the Stage 4 upgrade theorem
  `finitaryCoding_of_approxCoding : ApproxFinitaryCoding μ → FinitaryCoding μ`.
-/

noncomputable section

namespace XYHeisenberg

export CodingSweep (ApproxFinitaryCoding finitaryCoding_of_approxCoding)

end XYHeisenberg
