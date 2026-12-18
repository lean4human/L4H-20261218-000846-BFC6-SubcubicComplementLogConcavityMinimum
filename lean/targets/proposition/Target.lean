import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Bounds.Defs
import Mathlib.SetTheory.Cardinal.Finite

def wishpool_target_prop : Prop :=
  -- Every set of blue vertices closed under forcing and containing the initial
  -- blue vertices must contain the whole graph.
  let isSuccessful (n : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : Prop :=
    ∀ B : Set (Fin n),
      (∀ v : Fin n, v ∉ W → v ∈ B) →
      (∀ u v : Fin n, u ∈ B → G.Adj u v →
        (∀ w : Fin n, G.Adj u w → w ≠ v → w ∈ B) → v ∈ B) →
      ∀ v : Fin n, v ∈ B
  let whiteCoefficient (n : ℕ) (G : SimpleGraph (Fin n)) (j : ℕ) : ℕ :=
    Nat.card {W : Finset (Fin n) // W.card = j ∧ isSuccessful n G W}
  IsLeast
    {n : ℕ | ∃ H : SimpleGraph (Fin n),
      (∀ u : Fin n, Nat.card {v : Fin n // H.Adj u v} ≤ 3) ∧
      ∃ i : ℕ, i + 2 ≤ n ∧
        whiteCoefficient n Hᶜ (i + 1) ^ 2 <
          whiteCoefficient n Hᶜ i * whiteCoefficient n Hᶜ (i + 2)}
    35
