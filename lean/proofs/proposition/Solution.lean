-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (Black IsZeroForcing)
open D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicLogConcavity

private def BFC6.successful {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : Prop :=
  ∀ B : Set (Fin n),
    (∀ v : Fin n, v ∉ W → v ∈ B) →
    (∀ u v : Fin n, u ∈ B → G.Adj u v →
      (∀ w : Fin n, G.Adj u w → w ≠ v → w ∈ B) → v ∈ B) →
    ∀ v : Fin n, v ∈ B

-- The derivable blue vertices form the least closed set containing the initial blue vertices.
private theorem BFC6.successful_iff {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    BFC6.successful G W ↔ IsZeroForcing G (Wᶜ : Finset (Fin n)) := by
  constructor
  · intro h v
    let B : Set (Fin n) := {x | Black G (Wᶜ : Finset (Fin n)) x}
    refine h B ?_ ?_ v
    · intro x hx
      change Black G (Wᶜ : Finset (Fin n)) x
      constructor
      exact Finset.mem_compl.mpr hx
    · intro u w hu huw hrest
      exact Black.force hu huw hrest
  · intro h B hinitial hclosed v
    have hv : Black G (Wᶜ : Finset (Fin n)) v := h v
    induction hv
    · rename_i x hx
      exact hinitial x (Finset.mem_compl.mp hx)
    · rename_i u w hu huw hrest ihu ihrest
      exact hclosed u w ihu huw ihrest

private noncomputable def BFC6.coefficient {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) : ℕ :=
  Nat.card {W : Finset (Fin n) // W.card = j ∧ BFC6.successful G W}

-- Both counts use the same white finsets, with equivalent success predicates.
private theorem BFC6.coefficient_eq {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) :
    BFC6.coefficient G j = whiteCoefficient G j := by
  let e : {W : Finset (Fin n) // W.card = j ∧ BFC6.successful G W} ≃
      ↥(whiteSets G j) :=
    Equiv.subtypeEquivRight fun W =>
      (and_congr Iff.rfl (BFC6.successful_iff G W)).trans
        (mem_whiteSets (G := G) (k := j) (W := W)).symm
  calc
    BFC6.coefficient G j = Nat.card ↥(whiteSets G j) := Nat.card_congr e
    _ = whiteCoefficient G j := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_coe, whiteCoefficient]

private theorem BFC6.neighbor_card {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (u : Fin n) : Nat.card {v : Fin n // H.Adj u v} = (H.neighborFinset u).card := by
  change Nat.card ↥(H.neighborSet u) = H.degree u
  exact Nat.card_eq_fintype_card.trans (H.card_neighborSet_eq_degree u)

theorem wishpool_solution : wishpool_target_prop := by
  change IsLeast
    {n : ℕ | ∃ H : SimpleGraph (Fin n),
      (∀ u : Fin n, Nat.card {v : Fin n // H.Adj u v} ≤ 3) ∧
      ∃ i : ℕ, i + 2 ≤ n ∧
        BFC6.coefficient Hᶜ (i + 1) ^ 2 <
          BFC6.coefficient Hᶜ i * BFC6.coefficient Hᶜ (i + 2)}
    35
  have hminimum := D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum.order35_minimum
  constructor
  · obtain ⟨H, dec, hdegree, i, hfail⟩ := hminimum.1
    letI : DecidableRel H.Adj := dec
    refine ⟨H, ?_, i, ?_, ?_⟩
    · intro u
      exact (BFC6.neighbor_card H u).trans_le (hdegree u)
    · have hi := failure_rank_three H hdegree i hfail
      omega
    · simpa only [BFC6.coefficient_eq] using hfail
  · rintro n ⟨H, hdegree, i, _, hfail⟩
    letI dec : DecidableRel H.Adj := fun u v => Classical.propDecidable (H.Adj u v)
    apply hminimum.2
    refine ⟨H, dec, ?_, i, ?_⟩
    · intro u
      exact (BFC6.neighbor_card H u).symm.trans_le (hdegree u)
    · simpa only [BFC6.coefficient_eq] using hfail
