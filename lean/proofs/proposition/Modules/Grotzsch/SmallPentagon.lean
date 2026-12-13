import Grotzsch.Residual

namespace Grotzsch

private theorem top_size {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) : 6 * weight label .top ≤ n := by
  let p := fun j => weight label (.pentagon j)
  let w := fun j => weight label (.shadow j)
  have d0 := pentagon_degree h hd 0
  have d1 := pentagon_degree h hd 1
  have d2 := pentagon_degree h hd 2
  have d3 := pentagon_degree h hd 3
  have d4 := pentagon_degree h hd 4
  change n < 3 * (p 4 + p 1 + w 4 + w 1) at d0
  change n < 3 * (p 0 + p 2 + w 0 + w 2) at d1
  change n < 3 * (p 1 + p 3 + w 1 + w 3) at d2
  change n < 3 * (p 2 + p 4 + w 2 + w 4) at d3
  change n < 3 * (p 3 + p 0 + w 3 + w 0) at d4
  have total := weight_sum label
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at total
  change p 0 + p 1 + p 2 + p 3 + p 4 + (w 0 + w 1 + w 2 + w 3 + w 4) +
    weight label .top = n at total
  omega

private def included : Finset Vertex := {.top, .pentagon 2, .pentagon 0, .pentagon 4}

private theorem edge_in_included (u v : Vertex)
    (hu : u ∈ insert (.shadow 2) included) (hv : v ∈ insert (.shadow 2) included) :
    adjacent u v → (u = .pentagon 0 ∧ v = .pentagon 4) ∨
      (v = .pentagon 0 ∧ u = .pentagon 4) ∨
      (u = .top ∧ v = .shadow 2) ∨ (v = .top ∧ u = .shadow 2) := by
  revert hu hv
  rcases u with j | j | _ <;> rcases v with k | k | _
  all_goals (try fin_cases j) <;> (try fin_cases k) <;> decide

theorem small_pentagon {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) (noHalf : ¬ HasSparseHalf G)
    (small : ∀ j : Fin 5, 10 * weight label (.pentagon j) < n)
    (least : ∀ j : Fin 5, weight label (.shadow 2) ≤ weight label (.shadow j)) :
    HasSparseHalf G := by
  classical
  let U := vertices label included
  let W := fiber label (.shadow 2)
  let m := n / 2 - U.card
  have uSize : U.card = weight label .top + weight label (.pentagon 2) +
      weight label (.pentagon 0) + weight label (.pentagon 4) := by
    change (included.biUnion (fiber label)).card = _
    rw [card_classes]
    simp [included, Finset.sum_insert]
    omega
  have zSize := top_size h hd
  have uFits : U.card ≤ n / 2 := by
    have p0 := small 0
    have p2 := small 2
    have p4 := small 4
    omega
  have residual := remaining_bound h hd noHalf
  have wLarge := shadow_large h hd noHalf 2
  have wLarge' : (n : ℚ) < 18 * (W.card : ℚ) := by
    change (n : ℚ) < 18 * (weight label (.shadow 2) : ℚ)
    exact_mod_cast wLarge
  have w1 : (W.card : ℚ) ≤ weight label (.shadow 1) := by
    change (weight label (.shadow 2) : ℚ) ≤ weight label (.shadow 1)
    exact_mod_cast least 1
  have w3 : (W.card : ℚ) ≤ weight label (.shadow 3) := by
    change (weight label (.shadow 2) : ℚ) ≤ weight label (.shadow 3)
    exact_mod_cast least 3
  have mBound : 18 * m ≤ n := by
    have hhalf : 2 * (n / 2) ≤ n := by omega
    have hhalf' : 2 * ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hhalf
    have fit : (m : ℚ) = ((n / 2 : ℕ) : ℚ) - U.card := Nat.cast_sub uFits
    dsimp at residual
    have rr : (n : ℚ) / 2 - U.card <
        (W.card : ℚ) + (n : ℚ) / 9 - weight label (.shadow 1) -
          weight label (.shadow 3) := by
      rw [uSize]
      change _ < (weight label (.shadow 2) : ℚ) + _ - _ - _
      push_cast
      linarith only [residual]
    have hh : 18 * (m : ℚ) ≤ n := by linarith only [rr, wLarge', w1, w3, hhalf', fit]
    exact_mod_cast hh
  have mFits : m ≤ W.card := by
    change n < 18 * W.card at wLarge
    omega
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq mFits
  have hU (u : Fin n) (hu : u ∈ U ∪ B) : label u ∈ insert (.shadow 2) included := by
    rcases Finset.mem_union.mp hu with hu | hu
    · exact Finset.mem_insert_of_mem (mem_vertices.mp hu)
    · exact Finset.mem_insert.mpr (Or.inl (mem_fiber.mp (hB hu)))
  have hdis : Disjoint U B := by
    rw [Finset.disjoint_left]
    intro u hu hb
    have hv : label u ∈ included := mem_vertices.mp hu
    rw [mem_fiber.mp (hB hb)] at hv
    exact (by decide : Vertex.shadow 2 ∉ included) hv
  refine ⟨U ∪ B, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hBc]
    dsimp [m]
    omega
  · rw [← VegaHalf.edgeCount_induce]
    have he := VegaHalf.edgeCount_le_biclique_cover G (U ∪ B)
      (fiber label (.pentagon 0)) (fiber label (.pentagon 4)) (fiber label .top) B (by
        intro u hu v hv huv
        rcases edge_in_included _ _ (hU u hu) (hU v hv) ((h.adj_iff u v).mp huv) with hh | hh | hh | hh
        · exact Or.inl ⟨mem_fiber.mpr hh.1, mem_fiber.mpr hh.2⟩
        · exact Or.inr (Or.inl ⟨mem_fiber.mpr hh.1, mem_fiber.mpr hh.2⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨mem_fiber.mpr hh.1, (Finset.mem_union.mp hv).resolve_left ?_⟩))
          intro hv'
          have hs : label v ∈ included := mem_vertices.mp hv'
          exact (by decide : Vertex.shadow 2 ∉ included) (hh.2 ▸ hs)
        · refine Or.inr (Or.inr (Or.inr ⟨mem_fiber.mpr hh.1, (Finset.mem_union.mp hu).resolve_left ?_⟩))
          intro hu'
          have hs : label u ∈ included := mem_vertices.mp hu'
          exact (by decide : Vertex.shadow 2 ∉ included) (hh.2 ▸ hs))
    rw [hBc] at he
    change VegaHalf.edgeCount G (U ∪ B) ≤ weight label (.pentagon 0) *
      weight label (.pentagon 4) + weight label .top * m at he
    apply (Nat.mul_le_mul_left 50 he).trans
    have bounds (j : Fin 5) : 0 ≤ (weight label (.pentagon j) : ℚ) ∧
        10 * (weight label (.pentagon j) : ℚ) ≤ n := ⟨by positivity, by
          exact_mod_cast (small j).le⟩
    have hZ : 6 * (weight label .top : ℚ) ≤ n := by exact_mod_cast zSize
    have hm : 18 * (m : ℚ) ≤ n := by exact_mod_cast mBound
    have h0 := bounds 0
    have h4 := bounds 4
    have pbound : (weight label (.pentagon 0) : ℚ) *
        weight label (.pentagon 4) ≤ (n : ℚ)^2 / 100 := by
      have eq := mul_le_mul h0.2 h4.2 (by positivity : 0 ≤ 10 * (weight label (.pentagon 4) : ℚ)) (by positivity)
      nlinarith only [eq]
    have zbound : (weight label .top : ℚ) * m ≤ (n : ℚ)^2 / 108 := by
      have eq := mul_le_mul hZ hm (by positivity : 0 ≤ 18 * (m : ℚ)) (by positivity)
      nlinarith only [eq]
    have q : 50 * ((weight label (.pentagon 0) : ℚ) * weight label (.pentagon 4) +
        (weight label .top : ℚ) * m) ≤ (n : ℚ)^2 := by
      nlinarith only [pbound, zbound, sq_nonneg (n : ℚ)]
    exact_mod_cast q

end Grotzsch
