-- trureturing-ref: 8b013adf0d46334d0e3a1b2bbf58506cb15727e8
import Target
import D5.S3.Combinatorics.Graph.DegreeSpread.CaroZarb

private theorem caroZarbDegreeWindow_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k a : ℕ) :
    caroZarbDegreeWindow G k a = G.degreeWindow k a := by
  ext v
  simp only [caroZarbDegreeWindow, SimpleGraph.degreeWindow, Finset.mem_filter,
    Finset.mem_univ, true_and]

private theorem caroZarbDegreeSpread_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    caroZarbDegreeSpread G k = G.degreeSpread k := by
  simp only [caroZarbDegreeSpread, SimpleGraph.degreeSpread, caroZarbDegreeWindow_eq]

private theorem caroZarbEarlierNeighbors_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Fin n ≃ Fin n) (i : Fin n) :
    caroZarbEarlierNeighbors G order i = CaroZarb.backNeighbors G order i := by
  ext v
  simp only [caroZarbEarlierNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    CaroZarb.mem_backNeighbors]

private theorem caroZarbIsSaturatedOrder_iff {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ)
    (order : Fin n ≃ Fin n) :
    caroZarbIsSaturatedOrder G d order ↔ CaroZarb.IsSaturatedOrder G d order := by
  simp only [caroZarbIsSaturatedOrder, CaroZarb.IsSaturatedOrder, caroZarbEarlierNeighbors_eq]

private theorem caroZarbIsMaximalDegenerate_iff {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    caroZarbIsMaximalDegenerate G d ↔ CaroZarb.IsMaximalDegenerate G d := by
  simp only [caroZarbIsMaximalDegenerate, caroZarbIsSaturatedOrder_iff,
    CaroZarb.isMaximalDegenerate_iff_exists_saturatedOrder]

private theorem caroZarbIsDTree_iff {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    caroZarbIsDTree G d ↔ CaroZarb.IsDTree G d := by
  simp only [caroZarbIsDTree, CaroZarb.IsDTree, caroZarbIsSaturatedOrder_iff,
    caroZarbEarlierNeighbors_eq]

private theorem caroZarbMD_eq (n d k : ℕ) : caroZarbMD n d k = CaroZarb.MD n d k := by
  unfold caroZarbMD CaroZarb.MD
  apply congrArg (sInf : Set ℕ → ℕ)
  apply Set.ext
  intro s
  change (∃ G : SimpleGraph (Fin n), caroZarbIsMaximalDegenerate G d ∧
      caroZarbDegreeSpread G k = s) ↔
    (∃ G : SimpleGraph (Fin n), CaroZarb.IsMaximalDegenerate G d ∧ G.degreeSpread k = s)
  simp only [caroZarbIsMaximalDegenerate_iff, caroZarbDegreeSpread_eq]

private theorem caroZarbMT_eq (n d k : ℕ) : caroZarbMT n d k = CaroZarb.MT n d k := by
  unfold caroZarbMT CaroZarb.MT
  apply congrArg (sInf : Set ℕ → ℕ)
  apply Set.ext
  intro s
  change (∃ G : SimpleGraph (Fin n), caroZarbIsDTree G d ∧ caroZarbDegreeSpread G k = s) ↔
    (∃ G : SimpleGraph (Fin n), CaroZarb.IsDTree G d ∧ G.degreeSpread k = s)
  simp only [caroZarbIsDTree_iff, caroZarbDegreeSpread_eq]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨2, by norm_num, ?_⟩
  intro d k _
  refine ⟨d + 1, le_rfl, ?_⟩
  intro n _
  rw [caroZarbMT_eq, caroZarbMD_eq]
  have hBound : CaroZarb.MT n d k ≤ CaroZarb.MD n d k + 2 * d :=
    (CaroZarb.mt_le_md_add (n := n) (d := d) k).trans
      (Nat.add_le_add_left (Nat.sub_le (2 * d) 1) (CaroZarb.MD n d k))
  exact_mod_cast hBound
