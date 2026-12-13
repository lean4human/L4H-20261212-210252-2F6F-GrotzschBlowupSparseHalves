import Grotzsch.Rotation

namespace Grotzsch

private theorem rotated_degree {n : ℕ} (label : Fin n → Vertex) (r : Fin 5) (v : Vertex)
    (A : Finset Vertex) (ha : ∀ w, w ∈ A ↔ adjacent v w) :
    VegaDegree true true (toVega ∘ rotate r ∘ label) (toVega (rotate r v)) =
      ∑ w ∈ A, weight label w := by
  rw [VegaDegree, ← card_classes]
  have eq : {u | VegaAdj true true (toVega (rotate r v)) ((toVega ∘ rotate r ∘ label) u)}
      = (vertices label A : Set (Fin n)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Finset.mem_coe, mem_vertices, adj_toVega,
      adj_rotate]
    exact (ha _).symm
  rw [eq, Set.ncard_coe_finset]
  rfl

theorem remaining_bound {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) (noHalf : ¬ HasSparseHalf G) :
    let p := fun j => (weight label (.pentagon j) : ℚ)
    let w := fun j => (weight label (.shadow j) : ℚ)
    let z := (weight label .top : ℚ)
    (n : ℚ) / 2 - (z + p 2 + p 0 + p 4) < w 2 + (n : ℚ) / 9 - w 1 - w 3 := by
  intro p w z
  let label' := rotate 4 ∘ label
  let f := toVega ∘ label'
  have h' : Blowup G label' := h.rotated 4
  have pivot : weight label' (.shadow 1) = weight label (.shadow 2) :=
    weight_rotated label 4 (.shadow 2)
  have blueSize : VegaBorderSize f .blue =
      weight label (.shadow 1) + weight label (.shadow 3) := by
    have eq : {u | VegaBorderColor (f u) = some .blue} =
        (vertices label {.shadow 1, .shadow 3} : Set (Fin n)) := by
      ext u
      simp only [Set.mem_ofPred_eq, f, label', Function.comp_apply, Finset.mem_coe, mem_vertices]
      generalize label u = v
      rcases v with j | j | _
      all_goals
        (try fin_cases j) <;>
          norm_num [rotate, toVega, pentagonClass, shadowClass, VegaBorderColor, Fin.add_def]
    rw [VegaBorderSize, eq, Set.ncard_coe_finset, vertices, card_classes]
    simp
  have hw1 := shadow_large h hd noHalf 1
  have hw3 := shadow_large h hd noHalf 3
  have hblue : 5 * (n : ℚ) / 48 ≤ VegaBorderSize f .blue := by
    have hw1' : (n : ℚ) < 18 * w 1 := by dsimp [w]; exact_mod_cast hw1
    have hw3' : (n : ℚ) < 18 * w 3 := by dsimp [w]; exact_mod_cast hw3
    rw [blueSize, Nat.cast_add]
    change 5 * (n : ℚ) / 48 ≤ w 1 + w 3
    linarith only [hw1', hw3', Nat.cast_nonneg (α := ℚ) n]
  have hs := sum_slack label'
  rw [pivot] at hs
  have missing : (n : ℚ) / 18 <
      VegaColorSlack true true f .red + VegaColorSlack true true f .green := by
    by_contra hb
    exact noHalf (complete_border h' hd (t := .blue) (j := .red) (k := .green)
      (by decide) (by decide) (by decide) (Or.inr ⟨le_of_not_gt hb, hblue⟩))
  have degreeTop := rotated_degree label 4 .top
    {.shadow 0, .shadow 1, .shadow 2, .shadow 3, .shadow 4} (by
      intro v
      rcases v with j | j | _
      all_goals (try fin_cases j) <;> decide)
  have degreePivot := rotated_degree label 4 (.pentagon 2)
    {.pentagon 1, .pentagon 3, .shadow 1, .shadow 3} (by
      intro v
      rcases v with j | j | _
      all_goals (try fin_cases j) <;> decide)
  change VegaDegree true true f (.cycleX .blue) = _ at degreeTop
  change VegaDegree true true f (.cycleY .blue) = _ at degreePivot
  simp [Finset.sum_insert] at degreeTop degreePivot
  have total := weight_sum label
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at total
  have total' : p 0 + p 1 + p 2 + p 3 + p 4 +
      (w 0 + w 1 + w 2 + w 3 + w 4) + z = n := by dsimp [p, w, z]; exact_mod_cast total
  have blue : VegaColorSlack true true f .blue =
      w 0 + w 1 + w 2 + w 3 + w 4 + (p 1 + p 3 + w 1 + w 3) - 2 * (n : ℚ) / 3 := by
    unfold VegaColorSlack VegaSlack
    rw [degreeTop, degreePivot]
    push_cast
    change w 0 + (w 1 + (w 2 + (w 3 + w 4))) - (n : ℚ) / 3 +
      (p 1 + (p 3 + (w 1 + w 3)) - (n : ℚ) / 3) = _
    ring
  change VegaColorSlack true true f .red + VegaColorSlack true true f .blue +
    VegaColorSlack true true f .green = w 2 at hs
  rw [blue] at hs
  linarith only [total', hs, missing]

end Grotzsch
