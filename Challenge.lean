module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.ModEq

@[expose] public section

open Filter
open scoped Topology BigOperators
namespace EarlierGCD

/-- Two residue classes have a common solution precisely when this divisibility holds. -/
def Compatible (q a r b : ℕ) : Prop :=
  (Nat.gcd q r : ℤ) ∣ (a : ℤ) - b

/-- The distinct gcd values greater than one from earlier compatible rows in I. -/
noncomputable def earlierGCDBy (q a : ℕ → ℕ) (I : Set ℕ) (i : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.range i).filter fun j => j ∈ I ∧
    Compatible (q i) (a i) (q j) (a j) ∧ 1 < Nat.gcd (q i) (q j)).image fun j => Nat.gcd (q i) (q j)

/-- Row (q, a) removes n only once n reaches q. -/
def Eligible (q a n : ℕ) : Prop := q ≤ n ∧ n ≡ a [MOD q]

/-- Positive integers through X removed by at least one active row in I. -/
noncomputable def deletedBy (q a : ℕ → ℕ) (I : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter fun n => ∃ i ∈ I, Eligible (q i) (a i) n

/-- Fraction of the first X positive integers that survive all rows in I. -/
noncomputable def complementFraction (q a : ℕ → ℕ) (I : Set ℕ) (X : ℕ) : ℝ :=
  (((Finset.Icc 1 X) \ deletedBy q a I X).card : ℝ) / (X : ℝ)

/-- Residues in the half-open interval [0,L) satisfying E. -/
noncomputable def slice (L : ℕ) (E : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.range L).filter E

/-- Proportion of the L residues satisfying E. -/
noncomputable def fraction (L : ℕ) (E : ℕ → Prop) : ℝ := (slice L E).card / (L : ℝ)

/-- Membership in a finite union of residue classes, without activation cutoffs. -/
def rowsEvent (q a : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  ∃ i ∈ S, n ≡ a i [MOD q i]

/-- The product of the moduli in S, a common period. -/
def rowsPeriod (q : ℕ → ℕ) (S : Finset ℕ) : ℕ := ∏ i ∈ S, q i

/-- Fraction covered by the finite union over one common period. -/
noncomputable def rowsFraction (q a : ℕ → ℕ) (S : Finset ℕ) : ℝ :=
  fraction (rowsPeriod q S) (rowsEvent q a S)

/-- All coverage fractions obtained by choosing finite subsets of I. -/
def finiteFractions (q a : ℕ → ℕ) (I : Set ℕ) : Set ℝ :=
  {b | ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ I ∧ rowsFraction q a S = b}

/-- The supremum of the finite coverage fractions. -/
noncomputable def footSup (q a : ℕ → ℕ) (I : Set ℕ) : ℝ := sSup (finiteFractions q a I)

/-- The surviving positive integers have natural density one minus the supremum. -/
theorem survivor_natural_density (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    Tendsto (complementFraction q a I) atTop (𝓝 (1-footSup q a I)) := by
  sorry

/-- The same density holds with reciprocal weights and natural-log normalization. -/
theorem survivor_log_density (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X \ deletedBy q a I X, 1/(n : ℝ)) /
      Real.log (X:ℝ)) atTop (𝓝 (1-footSup q a I)) := by
  sorry

end EarlierGCD
