import Mathlib

open scoped Classical

noncomputable def caroZarbDegreeWindow {n : ℕ} (G : SimpleGraph (Fin n))
    (k a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => a ≤ G.degree v ∧ G.degree v ≤ a + k

noncomputable def caroZarbDegreeSpread {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.range (Fintype.card (Fin n) + 1)).sup fun a => (caroZarbDegreeWindow G k a).card

noncomputable def caroZarbEarlierNeighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Fin n ≃ Fin n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => G.Adj (order i) v ∧ order.symm v < i

def caroZarbIsSaturatedOrder {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ)
    (order : Fin n ≃ Fin n) : Prop :=
  ∀ i : Fin n, (caroZarbEarlierNeighbors G order i).card = min d i.val

/-- The saturated order characterization of edge-maximal degeneracy, as in Lemma 5. -/
def caroZarbIsMaximalDegenerate {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∃ order : Fin n ≃ Fin n, caroZarbIsSaturatedOrder G d order

/-- The first `d` vertices form the initial clique. Each later vertex attaches to a `d`-clique. -/
def caroZarbIsDTree {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  d ≤ n ∧ ∃ order : Fin n ≃ Fin n, caroZarbIsSaturatedOrder G d order ∧
    ∀ i : Fin n, d ≤ i.val → G.IsClique (caroZarbEarlierNeighbors G order i : Set (Fin n))

noncomputable def caroZarbMD (n d k : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ G : SimpleGraph (Fin n),
    caroZarbIsMaximalDegenerate G d ∧ caroZarbDegreeSpread G k = s}

noncomputable def caroZarbMT (n d k : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ G : SimpleGraph (Fin n),
    caroZarbIsDTree G d ∧ caroZarbDegreeSpread G k = s}

def wishpool_target_prop : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ d k : ℕ, 1 ≤ d → ∃ N : ℕ, d + 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        (caroZarbMT n d k : ℝ) ≤ (caroZarbMD n d k : ℝ) + C * (d : ℝ)
