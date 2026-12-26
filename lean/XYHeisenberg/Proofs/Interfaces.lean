-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import XYHeisenberg.Defs.Later
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Classical InformationTheory
open scoped ENNReal

namespace XYHeisenberg

variable {d n : ℕ}

/-- All increasing continuous q-tests are bounded by their aligned transverse law. -/
def TransverseBound (β : ℝ) (η : Measure (Config d n)) (u : Spin n) : Prop :=
  ∀ (D : Finset (Site d)), IsLatticeCube D →
    ∀ v : Spin n, spinDot u v = 0 →
    ∀ f : (D → ℝ) → ℝ, Continuous f → Monotone f →
      let q := fun ω : Config d n => fun x : D => Real.sqrt (1 - (spinDot u (ω x)) ^ 2)
      (∫ ω, f (q ω) ∂η) ≤ (∫ ω, f (q ω) ∂zeroFieldGibbsKernel β D (fun _ => v))

def TransverseCriterion (β : ℝ) (μ : Measure (Config d n)) : Prop :=
  ∀ η : Measure (Config d n), IsZeroFieldGibbsState β η →
    SufficientAxes (TransverseBound β η) → η = μ

/-- The two kinds of normals used for reflections. -/
def ReflectionNormal (h : Site d) : Prop :=
  (∃ i : Fin d, h = unitStep i ∨ h = -unitStep i) ∨
  ∃ i j : Fin d, i ≠ j ∧ ∃ s t : ℤ, s.natAbs = 1 ∧ t.natAbs = 1 ∧
    h = s • unitStep i + t • unitStep j

def latticeDot (x h : Site d) : ℤ := ∑ i, x i * h i

def reflectedSite (h x : Site d) : Site d :=
  x - (2 * latticeDot x h / latticeDot h h) • h

/-- Positivity for real linear combinations of single-site spins suffices. -/
def ReflectionBound (G : Site d → ℝ) : Prop :=
  ∀ h : Site d, ReflectionNormal h → ∀ m : ℕ, ∀ (N : ℕ) (y : Fin N → Site d),
    (∀ i, 0 ≤ latticeDot (y i) h) → ∀ c : Fin N → ℝ,
      0 ≤ ∑ i, ∑ j, c i * c j * G (y j - reflectedSite h (y i) + m • h)

def ReflectionSymmetry (G : Site d → ℝ) : Prop :=
  ∀ h : Site d, ReflectionNormal h → ∀ (m : ℕ) (x y : Site d),
    G (y - reflectedSite h x + m • h) = G (x - reflectedSite h y + m • h)

def normalDiff (h : Site d) : ℕ → (Site d → ℝ) → Site d → ℝ
  | 0, G => G
  | k+1, G => fun x => normalDiff h k G (x + h) - normalDiff h k G x

/-- Homogeneous form of (12.2), allowing any upper bound on the indicated tail. -/
def NormalEstimates (G : Site d → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ), 64 ≤ R →
    ∀ (x h : Site d), ReflectionNormal h → (R : ℤ) ≤ 2 * latticeDot x h →
    ∀ M : ℝ, 0 ≤ M → (∀ z : Site d, R ≤ 32 * linfNorm z → |G z| ≤ M) →
      |normalDiff h k G x| * (R : ℝ) ^ k ≤ C * M

def BoxMassBound (G : Site d → ℝ) : Prop :=
  (∀ x, 0 ≤ G x) ∧ ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
    ∑ z ∈ box R, G z ≤ C * (R : ℝ) ^ 2

def RadialBound (G : Site d → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, |G x| * (1 + (linfNorm x : ℝ)) ^ (d - 2) ≤ C

end XYHeisenberg
