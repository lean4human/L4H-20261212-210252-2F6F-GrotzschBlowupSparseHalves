import Grotzsch.Residual

namespace Grotzsch

private theorem blue_green_order {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) :
    weight label (.pentagon 2) ≤ weight label .top ∧
      weight label (.shadow 4) ≤ weight label (.pentagon 1) := by
  have total := weight_sum label
  have dtop := top_degree h hd
  have d0 := shadow_degree h hd 0
  have d4 := shadow_degree h hd 4
  have d1 := pentagon_degree h hd 1
  have d2 := pentagon_degree h hd 2
  rw [Fin.sum_univ_five] at dtop
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at total
  have e0 : (0 : Fin 5) - 1 = 4 := by decide
  have e1 : (1 : Fin 5) - 1 = 0 := by decide
  have e2 : (2 : Fin 5) - 1 = 1 := by decide
  have e4 : (4 : Fin 5) - 1 = 3 := by decide
  have a0 : (0 : Fin 5) + 1 = 1 := by decide
  have a1 : (1 : Fin 5) + 1 = 2 := by decide
  have a2 : (2 : Fin 5) + 1 = 3 := by decide
  have a4 : (4 : Fin 5) + 1 = 0 := by decide
  rw [e0, a0] at d0
  rw [e4, a4] at d4
  rw [e1, a1] at d1
  rw [e2, a2] at d2
  exact ⟨by omega, by omega⟩

theorem large_pentagon {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) (noHalf : ¬ HasSparseHalf G)
    (large : n ≤ 10 * weight label (.pentagon 2)) : HasSparseHalf G := by
  let label' := rotate 2 ∘ label
  let f := toVega ∘ label'
  have h' : Blowup G label' := h.rotated 2
  have vf := as_vega h'
  have residual := remaining_bound h hd noHalf
  have hw1 := shadow_large h hd noHalf 1
  have hw3 := shadow_large h hd noHalf 3
  have hw1' : (n : ℚ) < 18 * (weight label (.shadow 1) : ℚ) := by exact_mod_cast hw1
  have hw3' : (n : ℚ) < 18 * (weight label (.shadow 3) : ℚ) := by exact_mod_cast hw3
  have cover : (n : ℚ) / 2 <
      (weight label .top : ℚ) + weight label (.pentagon 2) + weight label (.pentagon 0) +
        weight label (.pentagon 4) + weight label (.shadow 2) := by
    dsimp at residual
    linarith only [residual, hw1', hw3']
  have red : VegaBorderSize f .red = weight label (.pentagon 2) := by
    have bridge := vega_border_size label' 0
    change VegaBorderSize f .red = _ at bridge
    rw [bridge]
    simp only [borderClasses, vertices, Finset.singleton_biUnion]
    exact weight_rotated label 2 (.pentagon 2)
  have xb : VegaClassSize f (.cycleX .blue) = weight label .top := by
    exact (vega_class_size label' .top).trans (weight_rotated label 2 .top)
  have xg : VegaClassSize f (.cycleX .green) = weight label (.pentagon 0) := by
    exact (vega_class_size label' (.pentagon 2)).trans (weight_rotated label 2 (.pentagon 0))
  have yb : VegaClassSize f (.cycleY .blue) = weight label (.pentagon 4) := by
    exact (vega_class_size label' (.pentagon 1)).trans (weight_rotated label 2 (.pentagon 4))
  have yg : VegaClassSize f (.cycleY .green) = weight label (.shadow 2) := by
    exact (vega_class_size label' (.shadow 4)).trans (weight_rotated label 2 (.shadow 2))
  have left := VegaHalf.pair_size (t := .red) (j := .blue) (k := .green)
    vf.1 (by decide) (by decide) (by decide)
  have right := VegaHalf.pair_size (t := .red) (j := .green) (k := .blue)
    vf.1 (by decide) (by decide) (by decide)
  change (VegaClassSize f (.cycleX .blue) : ℚ) + VegaClassSize f (.cycleY .green) = _ at left
  change (VegaClassSize f (.cycleX .green) : ℚ) + VegaClassSize f (.cycleY .blue) = _ at right
  have red_large : (n : ℚ) / 10 ≤ VegaBorderSize f .red := by
    rw [red]
    have hr : (n : ℚ) ≤ 10 * (weight label (.pentagon 2) : ℚ) := by exact_mod_cast large
    linarith
  have slack : VegaColorSlack true true f .blue + VegaColorSlack true true f .green ≤
      (n : ℚ) / 15 := by
    unfold VegaColorSlack
    have hsum :
        (VegaClassSize f (.cycleX .blue) : ℚ) + VegaClassSize f (.cycleY .green) +
        (VegaClassSize f (.cycleX .green) : ℚ) + VegaClassSize f (.cycleY .blue) +
        VegaBorderSize f .red =
        2 * (n : ℚ) / 3 - VegaBorderSize f .red -
          (VegaSlack true true f (.cycleX .blue) + VegaSlack true true f (.cycleY .blue) +
           VegaSlack true true f (.cycleX .green) + VegaSlack true true f (.cycleY .green)) := by
      linarith only [left, right]
    have avail : (n : ℚ) / 2 <
        (VegaClassSize f (.cycleX .blue) : ℚ) + VegaClassSize f (.cycleY .green) +
        (VegaClassSize f (.cycleX .green) : ℚ) + VegaClassSize f (.cycleY .blue) +
        VegaBorderSize f .red := by
      rw [xb, xg, yb, yg, red]
      linarith only [cover]
    linarith only [hsum, avail, red_large]
  obtain ⟨hx, hy⟩ := blue_green_order h' hd
  have hx' : VegaClassSize f (.cycleX .green) ≤ VegaClassSize f (.cycleX .blue) := by
    change VegaClassSize f (toVega (.pentagon 2)) ≤ VegaClassSize f (toVega .top)
    rw [vega_class_size, vega_class_size]
    exact hx
  have hy' : VegaClassSize f (.cycleY .green) ≤ VegaClassSize f (.cycleY .blue) := by
    change VegaClassSize f (toVega (.shadow 4)) ≤ VegaClassSize f (toVega (.pentagon 1))
    rw [vega_class_size, vega_class_size]
    exact hy
  exact complete_border h' hd (t := .red) (j := .blue) (k := .green) (by decide) (by decide)
    (by decide) (Or.inl ⟨slack, red_large, hx', hy'⟩)

end Grotzsch
