import Mathlib

abbrev E668Point := EuclideanSpace ℝ (Fin 2)

noncomputable def e668UnitPairCount (points : Finset E668Point) : ℕ :=
  let isUnitPair (pair : Finset E668Point) : Prop :=
    ∃ x ∈ pair, ∃ y ∈ pair, x ≠ y ∧ dist x y = 1
  letI : DecidablePred isUnitPair := Classical.decPred isUnitPair
  ((points.powersetCard 2).filter isUnitPair).card

def e668Maximizes (n : ℕ) (points : Finset E668Point) : Prop :=
  points.card = n ∧
    ∀ other : Finset E668Point,
      other.card = n → e668UnitPairCount other ≤ e668UnitPairCount points

def e668Congruent (left right : Finset E668Point) : Prop :=
  ∃ f : IsometryEquiv E668Point E668Point, f '' (left : Set E668Point) = (right : Set E668Point)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 < n →
    ∃ left right : Finset E668Point,
      e668Maximizes n left ∧ e668Maximizes n right ∧ ¬ e668Congruent left right
