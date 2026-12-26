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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Tactic.Ring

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

/-- Apply the orthogonal transformation `R` to a single spin. -/
def rotateSpin {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (s : Spin n) : Spin n :=
  ⟨R s.1, mem_sphere_zero_iff_norm.mpr ((R.norm_map s.1).trans (mem_sphere_zero_iff_norm.mp s.2))⟩

/-- Apply the same orthogonal transformation at every site. -/
def rotateConfig {d n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) (ω : Config d n) : Config d n :=
  fun x => rotateSpin R (ω x)

end Spins

section Gibbs

/-- Nearest-neighbor term in the Gibbs exponent on unordered edges touching `Λ`. -/
def edgeEnergy {d n : ℕ} (β : ℝ) (Λ : Finset (Site d)) (η : Config d n) : ℝ :=
  β * ∑ e ∈ touchingEdges Λ,
    Sym2.lift ⟨fun x y => spinDot (η x) (η y), fun _ _ => spinDot_symm _ _⟩ e

/-- External field term in the exponent `h ∑_{x ∈ Λ} u · S_x`. -/
def fieldEnergy {d n : ℕ} (h : ℝ) (u : Spin n) (Λ : Finset (Site d)) (η : Config d n) : ℝ :=
  h * ∑ x ∈ Λ, spinDot u (η x)

/-- Log of the unnormalized Gibbs weight with inverse temperature `β`, field `h` along `u`,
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

section FurtherDefinitions

/-- Nearest-neighbor bonds of `ℤ^d` indexed by `(x, i)` representing `{x, x + e_i}`. -/
abbrev LatticeBond (d : ℕ) := Site d × Fin d

/-- Bond configuration `ω : LatticeBond d → Bool` (`true` = open, `false` = closed). -/
abbrev BondConfig (d : ℕ) := LatticeBond d → Bool

/-- Simple graph on `Site d` determined by the open bonds of `ω`. -/
def openBondGraph {d : ℕ} (ω : BondConfig d) : SimpleGraph (Site d) where
  Adj u v :=
    (∃ i : Fin d, v = u + unitStep i ∧ ω (u, i) = true) ∨
    (∃ i : Fin d, u = v + unitStep i ∧ ω (v, i) = true)
  symm := ⟨fun _ _ h => by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨i, hi, _⟩ | ⟨i, hi, _⟩
    · have h0 := congrFun hi i; simp [unitStep] at h0
    · have h0 := congrFun hi i; simp [unitStep] at h0⟩

/-- The open cluster (connected component) of site `x` in `ω`. -/
def openCluster {d : ℕ} (ω : BondConfig d) (x : Site d) : Set (Site d) :=
  {y : Site d | (openBondGraph ω).Reachable x y}

/-- `x` lies in an infinite open cluster of `ω`. -/
def InInfiniteCluster {d : ℕ} (ω : BondConfig d) (x : Site d) : Prop :=
  (openCluster ω x).Infinite

section SignProducts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spin value `±1` associated to a Boolean sign. -/
def isingSpin (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Edge spin product `σ_u σ_v` on an unordered pair `e = s(u, v)`. -/
def edgeSpin (σ : V → Bool) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => isingSpin (σ u) * isingSpin (σ v), fun _ _ => mul_comm _ _⟩

end SignProducts

/-- Amplitude field `x ↦ |u · ω_x|` along a unit vector `u : Spin n`. -/
def ampField {d n : ℕ} (u : Spin n) (ω : Config d n) : Site d → ℝ :=
  fun x => |spinDot u (ω x)|

/-- Infinite-volume Ising sign configuration `σ : ℤ^d → Bool`. -/
abbrev SignConfig (d : ℕ) := Site d → Bool

/-- Glue interior signs `σ : Λ → Bool` to exterior signs `τ : SignConfig d`. -/
def glueSign {d : ℕ} (Λ : Finset (Site d)) (σ : Λ → Bool) (τ : SignConfig d) : SignConfig d :=
  fun x => if hx : x ∈ Λ then σ ⟨x, hx⟩ else τ x

/-- Embedded Ising edge coupling `β * r x * r y` on an unordered edge `s(x, y)`. -/
def embeddedCoupling {d : ℕ} (β : ℝ) (r : Site d → ℝ) : Sym2 (Site d) → ℝ :=
  Sym2.lift ⟨fun x y => β * r x * r y, fun x y => by ring⟩

/-- Finite-volume embedded Ising Gibbs kernel on `SignConfig d` in volume `Λ` with exterior
signs `τ` and fixed amplitude environment `r`. -/
def signGibbsKernel {d : ℕ} (β : ℝ) (r : Site d → ℝ) (Λ : Finset (Site d))
    (τ : SignConfig d) : Measure (SignConfig d) :=
  let w : (Λ → Bool) → ℝ := fun σ =>
    Real.exp (∑ e ∈ touchingEdges Λ,
      embeddedCoupling β r e * edgeSpin (glueSign Λ σ τ) e)
  let Z : ℝ := ∑ σ : Λ → Bool, w σ
  ∑ σ : Λ → Bool, ENNReal.ofReal (w σ / Z) • Measure.dirac (glueSign Λ σ τ)

/-- Zero-field DLR Gibbs state for the embedded Ising specification with environment `r`. -/
def IsSignGibbsState {d : ℕ} (β : ℝ) (r : Site d → ℝ) (ρ : Measure (SignConfig d)) : Prop :=
  IsProbabilityMeasure ρ ∧
    ∀ (Λ : Finset (Site d)) (A : Set (SignConfig d)), MeasurableSet A →
      ρ A = ∫⁻ τ, signGibbsKernel β r Λ τ A ∂ρ

/-- An amplitude environment `r` has a unique embedded Ising Gibbs measure at inverse
temperature `β`. -/
def HasUniqueSignGibbs {d : ℕ} (β : ℝ) (r : Site d → ℝ) : Prop :=
  ∃! ρ : Measure (SignConfig d), IsSignGibbsState β r ρ

open InformationTheory

variable {d n : ℕ}

/-- A lattice cube of any positive integral side, including even sides. -/
def IsLatticeCube (Λ : Finset (Site d)) : Prop :=
  ∃ (z : Site d) (m : ℕ),
    Λ = Fintype.piFinset (fun i => Finset.Icc (z i) (z i + m))

def exteriorSites (Λ : Finset (Site d)) : Finset (Site d) :=
  (Λ.biUnion nnNeighbors) \ Λ

/-- One axis for the XY model, two separated axes for the Heisenberg model. -/
def SufficientAxes (P : Spin n → Prop) : Prop :=
  (n = 2 ∧ ∃ u, P u) ∨
  (n = 3 ∧ ∃ u v, |spinDot u v| < 1 ∧ P u ∧ P v)

def CapBoundary (δ : ℝ) (Λ : Finset (Site d)) (b : Config d n) : Prop :=
  let fits := fun u => ∀ j ∈ exteriorSites Λ, 0 ≤ spinDot u (b j)
  (n = 2 ∧ ∃ u, fits u) ∨
  (n = 3 ∧ ∃ u v, |spinDot u v| ≤ 1 - δ ∧ fits u ∧ fits v)

/-- Uniformity concerns all admissible boundaries and all cubes containing a fixed box. -/
def UniformLocalLimit (β : ℝ) (μ : Measure (Config d n))
    (P : Finset (Site d) → Config d n → Prop) : Prop :=
  ∀ (D : Finset (Site d)) (f : (D → Spin n) → ℝ), Continuous f →
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ Λ : Finset (Site d), IsLatticeCube Λ →
      box R ⊆ Λ → ∀ b, P Λ b →
        |(∫ ω, f (D.restrict ω) ∂zeroFieldGibbsKernel β Λ b) -
          ∫ ω, f (D.restrict ω) ∂μ| < ε

def RegularAxis (β : ℝ) (η : Measure (Config d n)) (u : Spin n) : Prop :=
  ∀ᵐ ω ∂η, HasUniqueSignGibbs β (ampField u ω)

/-- Extremality in the full set of zero-field Gibbs states. -/
def ExtremalGibbs (β : ℝ) (η : Measure (Config d n)) : Prop :=
  IsZeroFieldGibbsState β η ∧
    ∀ ν ξ : Measure (Config d n), IsZeroFieldGibbsState β ν →
      IsZeroFieldGibbsState β ξ → ∀ t : ℝ, 0 < t → t < 1 →
      η = ENNReal.ofReal t • ν + ENNReal.ofReal (1 - t) • ξ → ν = η ∧ ξ = η

def boundaryCost (Λ : Finset (Site d)) (b c : Config d n) : ℝ :=
  ∑ i ∈ Λ, ‖∑ j ∈ nnNeighbors i \ Λ, ((b j : Vec n) - (c j : Vec n))‖

def boundaryEntropy (β : ℝ) (Λ : Finset (Site d)) (b c : Config d n) : ℝ≥0∞ :=
  klDiv (zeroFieldGibbsInterior β Λ b) (zeroFieldGibbsInterior β Λ c)

abbrev BondLabels (d : ℕ) := LatticeBond d → ℝ

def iidBondLabels (d : ℕ) : Measure (BondLabels d) :=
  Measure.infinitePi (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Use one independent uniform label per unoriented edge. -/
def fkBonds (β : ℝ) (u : Spin n) (ω : Config d n) (l : BondLabels d) : BondConfig d :=
  fun e =>
    let a := spinDot u (ω e.1)
    let b := spinDot u (ω (e.1 + unitStep e.2))
    decide (0 < a * b ∧ l e < 1 - Real.exp (-2 * β * |a| * |b|))

abbrev FKSample (d n : ℕ) := Config d n × BondConfig d

def fkLaw (β : ℝ) (η : Measure (Config d n)) (u : Spin n) : Measure (FKSample d n) :=
  (η.prod (iidBondLabels d)).map (fun p => (p.1, fkBonds β u p.1 p.2))

def oppositePair (u : Spin n) (p : FKSample d n) (x y : Site d) : Prop :=
  InInfiniteCluster p.2 x ∧ 0 < spinDot u (p.1 x) ∧
  InInfiniteCluster p.2 y ∧ spinDot u (p.1 y) < 0

def coexistence (u : Spin n) : Set (FKSample d n) :=
  {p | ∃ x y, oppositePair u p x y}

def contacts (u : Spin n) (p : FKSample d n) : Set (Site d × Site d) :=
  {xy | oppositePair u p xy.1 xy.2 ∧ IsNeighbor xy.1 xy.2}

def fkDensity (β : ℝ) (η : Measure (Config d n)) (u : Spin n)
    (z : Site d) (L : ℕ) : ℝ :=
  (∑ x ∈ shiftedBox z L, (fkLaw β η u).real {p | InInfiniteCluster p.2 x}) /
    ((box (d := d) L).card : ℝ)

/-- Total variation in the probability convention (supremum over events). -/
def patchTV (D : Finset (Site d)) (η μ : Measure (Config d n)) : ℝ :=
  sSup {r : ℝ | ∃ A : Set (D → Spin n), MeasurableSet A ∧
    r = |(η.map D.restrict).real A - (μ.map D.restrict).real A|}

def IsKernelMixture (β : ℝ) (D : Finset (Site d)) (η : Measure (Config d n)) : Prop :=
  ∃ ρ : Measure (Config d n), IsProbabilityMeasure ρ ∧ η = ρ.bind (zeroFieldGibbsKernel β D)

def SurfaceLimit (β : ℝ) (μ : Measure (Config d n)) : Prop :=
  ∀ (k : ℕ) (a : ℝ), 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∀ η : Measure (Config d n), IsKernelMixture β (box (4 * R)) η →
      ∀ A : Finset (Site d), A ⊆ box R → a * (R : ℝ) ^ (d - 1) ≤ (A.card : ℝ) →
        (∑ x ∈ A, patchTV (shiftedBox x k) η μ) / (A.card : ℝ) < ε

def TwistedSymmetry (η : Measure (Config d n)) : Prop :=
  ∃ z : Fin (d - 1) → Site d, LinearIndependent ℤ z ∧
    ∀ i, ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n, η.map (rotateConfig R ∘ shiftSite (z i)) = η

abbrev SiteLabels (d : ℕ) := Site d → ℕ → ℝ

def iidSiteLabels (d : ℕ) : Measure (SiteLabels d) :=
  Measure.infinitePi (fun _ => Measure.infinitePi (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)))

/-- On one full-measure domain, agreement on a finite box determines the output at the given site. -/
def FinitaryCoding (μ : Measure (Config d n)) : Prop :=
  ∃ F : SiteLabels d → Config d n, Measurable F ∧ (iidSiteLabels d).map F = μ ∧
    (∀ z l, F (fun x => l (x + z)) = shiftSite z (F l)) ∧
    ∃ E : Set (SiteLabels d), MeasurableSet E ∧ iidSiteLabels d E = 1 ∧
      ∀ l ∈ E, ∀ x, ∃ R, ∀ l' ∈ E, (∀ y ∈ shiftedBox x R, l' y = l y) →
        F l' x = F l x

/-- A list encodes a multi-index by its coordinate multiplicities. -/
def coordDiff : List (Fin d) → (Site d → ℝ) → Site d → ℝ
  | [], G => G
  | i :: is, G => fun x => coordDiff is G (x + unitStep i) - coordDiff is G x

def PointwiseDecay (G : Site d → ℝ) : Prop :=
  ∀ α : List (Fin d), ∃ C : ℝ, 0 < C ∧ ∀ x : Site d,
    |coordDiff α G x| * (1 + (linfNorm x : ℝ)) ^ (d - 2 + α.length) ≤ C

end FurtherDefinitions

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

/-- Theorem 7.1. For d ≥ 3 and 0 < β ≤ βc the zero-field kernels converge locally to the
stationary Gibbs state uniformly over coupled exterior spins in a common closed semicircle
(XY) or two closed hemispheres with |v · w| ≤ 1 − δ for fixed δ > 0 (Heisenberg).
This includes each fixed cap radius 0 ≤ θ < π/2 with arbitrary center. -/
theorem theorem_7_1_caps
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    (∀ δ : ℝ, 0 < δ → UniformLocalLimit β μ (CapBoundary δ)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ < Real.pi / 2 →
      UniformLocalLimit β μ (fun Λ b => ∃ w, ∀ j ∈ exteriorSites Λ, Real.cos θ ≤ spinDot w (b j))) := by
  sorry

/-- Theorem 9.1. For d ≥ 3 and 0 < β ≤ βc a zero-field Gibbs state with zero coexistence
probability on one XY or two nonparallel Heisenberg axes equals the stationary state.
In any other extremal state coexistence holds almost surely for each fixed axis with
at most one exception up to sign in Heisenberg and none in XY. The expected fraction
of sites in infinite clusters vanishes uniformly in Gibbs state, axis and box translate. -/
theorem theorem_9_1_opposite
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    (∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (fun v => fkLaw β η v (coexistence v) = 0) → η = μ) ∧
    (∀ η : Measure (Config d n), ExtremalGibbs β η → η ≠ μ →
      ¬ SufficientAxes (fun v => fkLaw β η v (coexistence v) ≠ 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ η : Measure (Config d n),
      IsZeroFieldGibbsState β η → ∀ v z, fkDensity β η v z L < ε) := by
  sorry

/-- Theorem 8.1. For d ≥ 3 and 0 < β ≤ βc a zero-field Gibbs state with one regular XY
axis or two nonparallel regular Heisenberg axes equals the stationary zero-field Gibbs
state. The latter is extremal among all zero-field Gibbs states. -/
theorem theorem_8_1_axes
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    (∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      SufficientAxes (RegularAxis β η) → η = μ) ∧ ExtremalGibbs β μ := by
  sorry

/-- Corollary 8.2. For d ≥ 3 and 0 < β ≤ βc the uniform local limit of Theorem 7.1 holds
for b compared to admissible c (XY semicircle or Heisenberg hemispheres with
|v · w| ≤ 1 − δ for fixed δ > 0) under any fixed bound on the relative entropy
of the interior law for b with respect to that for c, the boundary cost or the
number of changed exterior neighbors. -/
theorem corollary_8_2_cost
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ C : ℝ, 0 ≤ C → UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryEntropy β Λ b c ≤ ENNReal.ofReal C) ∧
    (∀ C : ℝ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ boundaryCost Λ b c ≤ C) ∧
    (∀ M : ℕ, UniformLocalLimit β μ fun Λ b =>
      ∃ c, CapBoundary δ Λ c ∧ ((exteriorSites Λ).filter fun j => b j ≠ c j).card ≤ M) := by
  sorry

/-- Proposition 10.2. For d ≥ 3 and 0 < β ≤ βc, if contacts are almost surely finite for
a zero-field Gibbs state along one XY axis or two nonparallel Heisenberg axes,
its translates converge locally at infinity to the stationary zero-field Gibbs state. -/
theorem proposition_10_2_far_contacts
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ)
    (η : Measure (Config d n)) (hη : IsZeroFieldGibbsState β η)
    (hfin : SufficientAxes (fun v => ∀ᵐ p ∂fkLaw β η v, (contacts v p).Finite)) :
    ∀ (D : Finset (Site d)) (f : (D → Spin n) → ℝ), Continuous f →
      Tendsto (fun z : Site d => ∫ ω, f (D.restrict (shiftSite z ω)) ∂η)
        cofinite (𝓝 (∫ ω, f (D.restrict ω) ∂μ)) := by
  sorry

/-- Lemma 10.1. For XY or Heisenberg, d ≥ 3, β ≥ 0 and integer R ≥ 1, count ordered pairs
of sites at ℓ¹ distance at most R in positive and negative infinite clusters, respectively.
The expectation restricted to at most M contacts is at most C(d,n,β,R) (M+1), uniformly over
zero-field Gibbs states, axes and integers M ≥ 0. Almost surely on the finite-contact
event there are finitely many such pairs and separation holds at infinity for all R. -/
theorem lemma_10_1_separation
    (d n : ℕ) (_hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (β : ℝ) (hβ : 0 ≤ β) :
    (∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 < C ∧ ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
      ∀ (u : Spin n) (M : ℕ),
        (∫⁻ p in {p | (contacts u p).encard ≤ M},
          (({xy : Site d × Site d | oppositePair u p xy.1 xy.2 ∧
            l1Dist xy.1 xy.2 ≤ R}.encard : ℕ∞) : ℝ≥0∞) ∂fkLaw β η u) ≤
          ENNReal.ofReal C * (M + 1)) ∧
    (∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → ∀ u : Spin n,
      ∀ᵐ p ∂fkLaw β η u, (contacts u p).Finite → ∀ R : ℕ, 1 ≤ R →
        {xy : Site d × Site d | oppositePair u p xy.1 xy.2 ∧ l1Dist xy.1 xy.2 ≤ R}.Finite ∧
        ∀ᶠ L : ℕ in atTop, ∀ x ∉ box L, ∀ y ∉ box L,
          oppositePair u p x y → R < l1Dist x y) := by
  sorry

/-- Proposition 11.2. For XY or Heisenberg, d ≥ 3 and 0 < β ≤ βc the stationary
zero-field Gibbs state admits a measurable equivariant coding from iid labels,
with exact determination at each site by a finite box on a common full-measure set. -/
theorem proposition_11_2_coding
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    FinitaryCoding μ := by
  sorry

/-- Theorem 11.1. For XY or Heisenberg, d ≥ 3 and 0 < β ≤ βc, fix k ≥ 0 and a > 0.
The mean total variation distance of radius-k patches from the stationary Gibbs law
tends to zero uniformly over both mixtures of zero-field kernels on B(4R) and sets
of centers A ⊆ B(R) with |A| ≥ a R^(d−1). A zero-field Gibbs state invariant under d−1
independent translations, each with an optional fixed orthogonal spin map,
equals the stationary state. -/
theorem theorem_11_1_surface
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    SurfaceLimit β μ ∧
    ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η → TwistedSymmetry η → η = μ := by
  sorry

/-- Theorem 12.1. For XY or Heisenberg, d ≥ 3 and 0 < β ≤ βc the stationary zero-field
Gibbs state's two-point function has every mixed forward coordinate difference of
order k bounded in absolute value by C (1 + ‖x‖∞)^(2−d−k), including k = 0. -/
theorem theorem_12_1_decay
    (d n : ℕ) (hd : 3 ≤ d) (hn : n = 2 ∨ n = 3) (u : Spin n)
    (β : ℝ) (hβ : 0 < β) (hc : β ≤ betaC d n u)
    (μ : Measure (Config d n)) (hg : IsZeroFieldGibbsState β μ) (hs : IsStationary μ) :
    PointwiseDecay (twoPoint μ) := by
  sorry

end MainTheorems

end XYHeisenberg
