-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section

/-!
# Core Definitions for the Classical XY and Heisenberg Lattice Models

This file defines the mathematical objects of the nearest-neighbor classical `O(n)` spin models
(`n = 2` for XY, `n = 3` for classical Heisenberg) on `ℤ^d` (`d ≥ 3`):

- Lattice sites `Site d = Fin d → ℤ`, cubes `box L = [-L, L]^d ∩ ℤ^d`, and unordered
  nearest-neighbor edges `touchingEdges Λ`, `internalEdges Λ`.
- Unit spins `Spin n = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` and normalized uniform
  surface probability measure `uniformSpin n`.
- Finite-volume Hamiltonians, Gibbs kernels `gibbsKernel`, zero-field Gibbs states
  `IsZeroFieldGibbsState`, stationarity `IsStationary`, and `O(n)`-invariance `IsOnInvariant`.
- Periodic torus spin measures `torusSpinLaw` / `periodicMeasure`, local convergence
  `LocalConverges`, periodic limits `IsPeriodicLimit`, and vanishing block second moment
  `VanishingBlockSecondMoment`.
- Free-boundary pressure `pressure`, spontaneous magnetization `spontaneousMag`, and
  critical inverse temperature `betaC`.
-/

noncomputable section

open MeasureTheory Filter Topology Classical
open scoped ENNReal

namespace XYHeisenberg

section Lattice

/-- Lattice sites in `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Unit basis vector `e_i` in `ℤ^d`. -/
def unitStep {d : ℕ} (i : Fin d) : Site d :=
  fun j => if j = i then 1 else 0

/-- The `ℓ¹` lattice distance on `ℤ^d`. -/
def l1Dist {d : ℕ} (x y : Site d) : ℕ :=
  ∑ i : Fin d, (x i - y i).natAbs

/-- The `ℓ^∞` lattice norm `|x| = ‖x‖_∞` on `ℤ^d`. -/
def linfNorm {d : ℕ} (x : Site d) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (x i).natAbs)

/-- Nearest-neighbor relation `x ~ y` on `ℤ^d`. -/
def IsNeighbor {d : ℕ} (x y : Site d) : Prop :=
  l1Dist x y = 1

/-- The centered lattice box `B_L = [-L, L]^d ∩ ℤ^d`. -/
def box {d : ℕ} (L : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(L : ℤ)) (L : ℤ))

/-- The shifted lattice box `B_L(x) = x + B_L`. -/
def shiftedBox {d : ℕ} (x : Site d) (L : ℕ) : Finset (Site d) :=
  (box (d := d) L).image (fun y => x + y)

/-- The `2d` nearest neighbors of `x` in `ℤ^d`. -/
def nnNeighbors {d : ℕ} (x : Site d) : Finset (Site d) :=
  (Finset.univ : Finset (Fin d)).biUnion (fun i => {x + unitStep i, x - unitStep i})

/-- Unordered nearest-neighbor edges `{x, y}` with `{x, y} ∩ Λ ≠ ∅`, each counted once. -/
def touchingEdges {d : ℕ} (Λ : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  Λ.biUnion (fun x => (nnNeighbors x).image (fun y => s(x, y)))

/-- Unordered nearest-neighbor edges with both endpoints inside `Λ`. -/
def internalEdges {d : ℕ} (Λ : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  (touchingEdges Λ).filter (fun e => ∀ v ∈ e, v ∈ Λ)

/-- Unordered nearest-neighbor edges crossing between `Λ` and `Λᶜ`. -/
def boundaryEdges {d : ℕ} (Λ : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  (touchingEdges Λ).filter (fun e => ¬ ∀ v ∈ e, v ∈ Λ)

end Lattice

section Spins

/-- Ambient Euclidean space `ℝ^n`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Spin space `S^{n-1} ⊂ ℝ^n`. -/
abbrev Spin (n : ℕ) := ↥(Metric.sphere (0 : Vec n) 1)

/-- Infinite-volume spin configuration `S : ℤ^d → S^{n-1}`. -/
abbrev Config (d n : ℕ) := Site d → Spin n

/-- Inner product `s · t` of two unit spins in `ℝ^n`. -/
def spinDot {n : ℕ} (s t : Spin n) : ℝ :=
  inner ℝ (s : Vec n) (t : Vec n)

lemma spinDot_symm {n : ℕ} (s t : Spin n) : spinDot s t = spinDot t s :=
  real_inner_comm (t : Vec n) (s : Vec n)

/-- Normalized uniform surface probability measure on `S^{n-1}`. -/
def uniformSpin (n : ℕ) : Measure (Spin n) :=
  (((volume : Measure (Vec n)).toSphere Set.univ)⁻¹) • (volume : Measure (Vec n)).toSphere

/-- Product of single-site uniform spin laws on a finite volume `Λ`. -/
def refMeasure {d : ℕ} (Λ : Finset (Site d)) (n : ℕ) : Measure (Λ → Spin n) :=
  Measure.pi (fun _ : Λ => uniformSpin n)

/-- Product of single-site uniform spin laws on all of `ℤ^d`. -/
def infiniteRefMeasure (d n : ℕ) : Measure (Config d n) :=
  Measure.infinitePi (fun _ : Site d => uniformSpin n)

/-- Glue an interior configuration `σ` on `Λ` to an exterior configuration `ω` outside `Λ`. -/
def glue {d n : ℕ} (Λ : Finset (Site d)) (σ : Λ → Spin n) (ω : Config d n) : Config d n :=
  fun x => if hx : x ∈ Λ then σ ⟨x, hx⟩ else ω x

/-- Translation action `(shiftSite z ω) x = ω (x + z)` on configurations. -/
def shiftSite {d n : ℕ} (z : Site d) (ω : Config d n) : Config d n :=
  fun x => ω (x + z)

/-- Simultaneous `O(n)` rotation of all spins by a linear isometry `R : ℝ^n ≃ₗᵢ[ℝ] ℝ^n`. -/
def rotateSpin {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (s : Spin n) : Spin n :=
  ⟨R s.1, mem_sphere_zero_iff_norm.mpr ((R.norm_map s.1).trans (mem_sphere_zero_iff_norm.mp s.2))⟩

/-- Simultaneous `O(n)` rotation of a spin configuration. -/
def rotateConfig {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n) : Config d n :=
  fun x => rotateSpin R (ω x)

end Spins

section Gibbs

/-- Nearest-neighbor edge interaction energy on all unordered edges touching `Λ`. -/
def edgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (η : Config d n) : ℝ :=
  β * ∑ e ∈ touchingEdges Λ,
    Sym2.lift ⟨fun x y => spinDot (η x) (η y), fun _ _ => spinDot_symm _ _⟩ e

/-- External field energy `h ∑_{x ∈ Λ} u · S_x`. -/
def fieldEnergy {d n : ℕ} (h : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η : Config d n) : ℝ :=
  h * ∑ x ∈ Λ, spinDot u (η x)

/-- Finite-volume Gibbs Hamiltonian with inverse temperature `β`, field `h` along `u`,
and exterior boundary condition encoded in `η`. -/
def hamiltonian {d n : ℕ} (β h : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η : Config d n) : ℝ :=
  edgeEnergy β Λ η + fieldEnergy h u Λ η

/-- Conditional Gibbs law on interior spins `Λ → Spin n` given exterior `ω`. -/
def finiteGibbsInterior {d n : ℕ} (β h : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (ω : Config d n) : Measure (Λ → Spin n) :=
  (refMeasure Λ n).tilted (fun σ => hamiltonian β h u Λ (glue Λ σ ω))

/-- Zero-field conditional Gibbs law on interior spins `Λ → Spin n` given exterior `ω`. -/
def zeroFieldGibbsInterior {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (ω : Config d n) : Measure (Λ → Spin n) :=
  (refMeasure Λ n).tilted (fun σ => edgeEnergy β Λ (glue Λ σ ω))

/-- Finite-volume Gibbs kernel on `Config d n` with parameters `(β, h, u)` and boundary `ω`. -/
def gibbsKernel {d n : ℕ} (β h : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (ω : Config d n) : Measure (Config d n) :=
  (finiteGibbsInterior β h u Λ ω).map (fun σ => glue Λ σ ω)

/-- Zero-field finite-volume Gibbs kernel on `Config d n` at inverse temperature `β`. -/
def zeroFieldGibbsKernel {d n : ℕ} (β : ℝ) (Λ : Finset (Site d))
    (ω : Config d n) : Measure (Config d n) :=
  (zeroFieldGibbsInterior β Λ ω).map (fun σ => glue Λ σ ω)

/-- DLR Gibbs state at inverse temperature `β`, external field `h` along unit vector `u`. -/
def IsGibbsState {d n : ℕ} (β h : ℝ) (u : Spin n) (μ : Measure (Config d n)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (Λ : Finset (Site d)) (A : Set (Config d n)), MeasurableSet A →
      μ A = ∫⁻ ω, gibbsKernel β h u Λ ω A ∂μ

/-- Zero-field DLR Gibbs state at inverse temperature `β`. -/
def IsZeroFieldGibbsState {d n : ℕ} (β : ℝ) (μ : Measure (Config d n)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (Λ : Finset (Site d)) (A : Set (Config d n)), MeasurableSet A →
      μ A = ∫⁻ ω, zeroFieldGibbsKernel β Λ ω A ∂μ

/-- Translation invariance (stationarity) under all shifts of `ℤ^d`. -/
def IsStationary {d n : ℕ} (μ : Measure (Config d n)) : Prop :=
  ∀ z : Site d, μ.map (shiftSite z) = μ

/-- Global `O(n)` rotational and reflection invariance. -/
def IsOnInvariant {d n : ℕ} (μ : Measure (Config d n)) : Prop :=
  ∀ R : Vec n ≃ₗᵢ[ℝ] Vec n, μ.map (rotateConfig R) = μ

end Gibbs

section TorusAndLimits

/-- Sites of the discrete `d`-dimensional torus `(ℤ/Lℤ)^d`. -/
abbrev TorusSite (d L : ℕ) := Fin d → ZMod L

/-- Coordinate step `e_i` on the torus `(ℤ/Lℤ)^d`. -/
def torusUnitStep {d L : ℕ} (i : Fin d) : TorusSite d L :=
  fun j => if j = i then 1 else 0

/-- Nearest neighbors of `x` on the torus `(ℤ/Lℤ)^d`. -/
def torusNeighbors {d L : ℕ} (x : TorusSite d L) : Finset (TorusSite d L) :=
  (Finset.univ : Finset (Fin d)).biUnion (fun i => {x + torusUnitStep i, x - torusUnitStep i})

/-- Unordered nearest-neighbor edges of the torus `(ℤ/Lℤ)^d`, each counted once. -/
def torusEdges (d L : ℕ) [NeZero L] : Finset (Sym2 (TorusSite d L)) :=
  (Finset.univ : Finset (TorusSite d L)).biUnion
    (fun x => (torusNeighbors x).image (fun y => s(x, y)))

/-- Zero-field Hamiltonian on the torus `(ℤ/Lℤ)^d` at inverse temperature `β`. -/
def torusEnergy {d n L : ℕ} [NeZero L] (β : ℝ) (σ : TorusSite d L → Spin n) : ℝ :=
  β * ∑ e ∈ torusEdges d L,
    Sym2.lift ⟨fun x y => spinDot (σ x) (σ y), fun _ _ => spinDot_symm _ _⟩ e

/-- Periodic zero-field spin measure on the finite torus `(ℤ/Lℤ)^d`. -/
def torusSpinLaw (d n L : ℕ) [NeZero L] (β : ℝ) : Measure (TorusSite d L → Spin n) :=
  (Measure.pi (fun _ : TorusSite d L => uniformSpin n)).tilted (torusEnergy β)

/-- Periodic extension of a torus spin configuration to all of `ℤ^d`. -/
def torusToConfig {d n L : ℕ} (σ : TorusSite d L → Spin n) : Config d n :=
  fun x => σ (fun i => (x i : ZMod L))

/-- Pushforward of the periodic torus measure onto `Config d n`. -/
def periodicMeasure (d n L : ℕ) [NeZero L] (β : ℝ) : Measure (Config d n) :=
  (torusSpinLaw d n L β).map torusToConfig

/-- Local (cylinder-continuous) convergence of a sequence of spin measures on `Config d n`. -/
def LocalConverges {d n : ℕ} (μs : ℕ → Measure (Config d n)) (μ : Measure (Config d n)) : Prop :=
  ∀ (Λ : Finset (Site d)) (f : (Λ → Spin n) → ℝ), Continuous f →
    Tendsto (fun k => ∫ ω, f (fun x : Λ => ω x) ∂(μs k)) atTop
      (nhds (∫ ω, f (fun x : Λ => ω x) ∂μ))

/-- `μ` is a local limit of periodic zero-field spin measures on tori of diverging side `L k`
(`L k ≥ 3`) with nonnegative inverse temperatures `βs k → β`. -/
def IsPeriodicLimit (d n : ℕ) (β : ℝ) (μ : Measure (Config d n)) : Prop :=
  ∃ (L : ℕ → ℕ) (βs : ℕ → ℝ) (hL_pos : ∀ k, NeZero (L k)),
    (∀ k, 3 ≤ L k) ∧
    (∀ k, 0 ≤ βs k) ∧
    Tendsto L atTop atTop ∧
    Tendsto βs atTop (nhds β) ∧
    LocalConverges (fun k => @periodicMeasure d n (L k) (hL_pos k) (βs k)) μ

/-- Vanishing second moment of the block spin average over expanding cubes `B_L`. -/
def VanishingBlockSecondMoment {d n : ℕ} (μ : Measure (Config d n)) : Prop :=
  Tendsto
    (fun L : ℕ =>
      ∫ ω, ‖((box (d := d) L).card : ℝ)⁻¹ • ∑ x ∈ box (d := d) L, (ω x : Vec n)‖ ^ 2 ∂μ)
    atTop (nhds 0)

end TorusAndLimits

section PressureAndCritical

/-- Interior spin dot product on a pair `(x, y)`, returning `0` outside `Λ`. -/
def freeEdgeDot {d n : ℕ} (Λ : Finset (Site d)) (σ : Λ → Spin n) (x y : Site d) : ℝ :=
  if hx : x ∈ Λ then
    if hy : y ∈ Λ then spinDot (σ ⟨x, hx⟩) (σ ⟨y, hy⟩) else 0
  else 0

lemma freeEdgeDot_symm {d n : ℕ} (Λ : Finset (Site d)) (σ : Λ → Spin n) (x y : Site d) :
    freeEdgeDot Λ σ x y = freeEdgeDot Λ σ y x := by
  unfold freeEdgeDot
  by_cases hx : x ∈ Λ <;> by_cases hy : y ∈ Λ
  · simp [hx, hy, spinDot_symm]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

/-- Free-boundary Hamiltonian inside a finite set `Λ` (only internal edges of `Λ`). -/
def freeHamiltonian {d n : ℕ} (β h : ℝ) (u : Spin n) (Λ : Finset (Site d))
    (σ : Λ → Spin n) : ℝ :=
  β * ∑ e ∈ internalEdges Λ,
    Sym2.lift ⟨freeEdgeDot Λ σ, freeEdgeDot_symm Λ σ⟩ e
  + h * ∑ x : Λ, spinDot u (σ x)

/-- Free-boundary partition function `Z_L(β, h)` on `B_L`. -/
def freePartition (d n : ℕ) (β h : ℝ) (u : Spin n) (L : ℕ) : ℝ :=
  ∫ σ, Real.exp (freeHamiltonian β h u (box (d := d) L) σ) ∂(refMeasure (box (d := d) L) n)

/-- Free-boundary pressure per site `p(β, h)`. -/
def pressure (d n : ℕ) (β h : ℝ) (u : Spin n) : ℝ :=
  Filter.limsup
    (fun L : ℕ => ((box (d := d) L).card : ℝ)⁻¹ * Real.log (freePartition d n β h u L))
    atTop

/-- Spontaneous magnetization `m(β) = ∂_h^+ p(β, 0)`. -/
def spontaneousMag (d n : ℕ) (β : ℝ) (u : Spin n) : ℝ :=
  derivWithin (fun h => pressure d n β h u) (Set.Ici 0) 0

/-- Critical inverse temperature `β_c = inf { β ≥ 0 : m(β) > 0 }`. -/
def betaC (d n : ℕ) (u : Spin n) : ℝ :=
  sInf { β : ℝ | 0 ≤ β ∧ 0 < spontaneousMag d n β u }

/-- Two-point spin correlation function `G(x) = μ(S_0 · S_x)`. -/
def twoPoint {d n : ℕ} (μ : Measure (Config d n)) (x : Site d) : ℝ :=
  ∫ ω, spinDot (ω 0) (ω x) ∂μ

end PressureAndCritical

section MainTheorems

/-- **Theorem 5.1 (`thm:stationary`)**:
Fix `d ≥ 3`, `n ∈ {2, 3}`, and `0 < β`. Suppose `μ` is a stationary probability measure on
`Config d n = (ℤ^d → S^{n-1})` that is a local limit of periodic zero-field spin measures on
tori `(ℤ/L_k ℤ)^d` (`L_k ≥ 3`, `L_k → ∞`) at nonnegative inverse temperatures `β_k → β`, and
satisfies the vanishing second moment condition
`lim_{L → ∞} μ(| |B_L|⁻¹ ∑_{x ∈ B_L} S_x |^2) = 0`.
Then at inverse temperature `β` there is a unique stationary (translation-invariant) zero-field
Gibbs state, namely `μ`, and it is `O(n)`-invariant. -/
theorem theorem_5_1_stationary_uniqueness
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 < β)
    (μ : Measure (Config d n)) [IsProbabilityMeasure μ]
    (hstat : IsStationary μ)
    (hper : IsPeriodicLimit d n β μ)
    (hvan : VanishingBlockSecondMoment μ) :
    IsZeroFieldGibbsState β μ ∧
    IsOnInvariant μ ∧
    ∀ ν : Measure (Config d n),
      IsZeroFieldGibbsState β ν → IsStationary ν → ν = μ := by
  sorry

/-- **Theorem 1.1 (`thm:main`)**:
Fix `d ≥ 3`, `n ∈ {2, 3}`, and any unit direction `u ∈ S^{n-1}`. Let `β_c = betaC d n u` be the
critical inverse temperature. Then:
1. `0 < β_c < ∞` (stated with explicit witness `∃ β ≥ 0, 0 < m(β)` alongside `0 < β_c`, ruling
   out the degenerate `sInf ∅ = 0` case on `ℝ`).
2. `m(β_c) = 0` and `lim_{β → β_c} m(β) = 0`.
3. For every `0 ≤ β ≤ β_c`, there is a unique stationary zero-field Gibbs state `μ`, it is
   `O(n)`-invariant, and its two-point function satisfies `lim_{|x| → ∞} μ(S_0 · S_x) = 0`
   (along `Filter.cofinite` on `ℤ^d`). -/
theorem theorem_1_1_continuous_transition
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n) :
    let βc := betaC d n u
    (∃ β : ℝ, 0 ≤ β ∧ 0 < spontaneousMag d n β u) ∧
    0 < βc ∧
    spontaneousMag d n βc u = 0 ∧
    Tendsto (fun β => spontaneousMag d n β u) (nhds βc) (nhds 0) ∧
    ∀ β : ℝ, 0 ≤ β → β ≤ βc →
      ∃ μ : Measure (Config d n),
        IsZeroFieldGibbsState β μ ∧
        IsStationary μ ∧
        IsOnInvariant μ ∧
        (∀ ν : Measure (Config d n),
          IsZeroFieldGibbsState β ν → IsStationary ν → ν = μ) ∧
        Tendsto (fun x : Site d => twoPoint μ x) cofinite (nhds 0) := by
  sorry

end MainTheorems

end XYHeisenberg
