import Mathlib.Combinatorics.SimpleGraph.Metric

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≤ 3) →
    (∀ v : V, G.degree v = 3 →
      ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 2) →
    (∃ v : V, G.degree v = 3) →
    (∀ v : V, G.degree v = 3 →
      ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v) →
    ∃ c : V → Fin 5, ∀ u v : V, u ≠ v → c u = c v →
      if c u = (4 : Fin 5) then (3 : ℕ∞) < G.edist u v
      else (2 : ℕ∞) < G.edist u v
