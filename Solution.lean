module

public import Logarithmic

@[expose] public section

open Filter
open scoped Topology BigOperators
namespace EarlierGCD

/-- The surviving positive integers have natural density one minus the supremum. -/
theorem survivor_natural_density (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    Tendsto (complementFraction q a I) atTop (𝓝 (1-footSup q a I)) := by
  exact ordered_gcd_complement_natural_density q a I K hq hK

/-- The same density holds with reciprocal weights and natural-log normalization. -/
theorem survivor_log_density (q a : ℕ → ℕ) (I : Set ℕ) (K : ℕ)
    (hq : ∀ i, 0 < q i) (hK : ∀ i ∈ I, (earlierGCDBy q a I i).card ≤ K) :
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X \ deletedBy q a I X, 1/(n : ℝ)) /
      Real.log (X:ℝ)) atTop (𝓝 (1-footSup q a I)) := by
  exact ordered_gcd_complement_log_density q a I K hq hK

end EarlierGCD

#print axioms EarlierGCD.survivor_natural_density
#print axioms EarlierGCD.survivor_log_density
