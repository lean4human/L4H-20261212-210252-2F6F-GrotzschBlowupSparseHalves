import Grotzsch.SideClasses
import Grotzsch.Crossing

namespace Grotzsch

noncomputable def vertices {n : ℕ} (label : Fin n → Vertex) (classes : Finset Vertex) :
    Finset (Fin n) :=
  classes.biUnion (fiber label)

@[simp] theorem mem_vertices {n : ℕ} {label : Fin n → Vertex} {classes : Finset Vertex}
    {u : Fin n} : u ∈ vertices label classes ↔ label u ∈ classes := by
  simp [vertices, Finset.mem_biUnion]

theorem vertices_disjoint {n : ℕ} (label : Fin n → Vertex) {A B : Finset Vertex}
    (h : Disjoint A B) : Disjoint (vertices label A) (vertices label B) := by
  rw [Finset.disjoint_left] at *
  exact fun _ ha hb => h (mem_vertices.mp ha) (mem_vertices.mp hb)

private theorem side_neighbor_bound {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) (b : Bool) (c : Fin 3) (u : Fin n)
    (hu : label u ∈ borderClasses c) :
    n + 3 * (neighborsIn G (vertices label (sideClasses b)) u).card ≤
      3 * ((vertices label (sideClasses b)).card + (vertices label (borderClasses c)).card) := by
  classical
  let S := vertices label (sideClasses b)
  let C := vertices label (borderClasses c)
  let F := fiber label (cycleClass b c)
  have fs : F ⊆ S := by
    intro v hv
    exact mem_vertices.mpr ((mem_fiber.mp hv).symm ▸ cycle_mem_side b c)
  have neigh : neighborsIn G S u = F := by
    ext v
    simp only [mem_neighborsIn, F, mem_fiber, S, mem_vertices, h.adj_iff]
    constructor
    · exact fun ⟨hv, hv'⟩ => (adj_from_border b c _ _ hu hv).mp hv'
    · intro hv
      have hm := hv.symm ▸ cycle_mem_side b c
      exact ⟨hm, (adj_from_border b c _ _ hu hm).mpr hv⟩
  obtain ⟨w, hw⟩ := h.surjective (cycleClass (!b) c)
  have other : G.neighborSet w = ↑((S \ F) ∪ C) := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, h.adj_iff, hw, Finset.mem_coe,
      Finset.mem_union, Finset.mem_sdiff, S, F, C, mem_vertices, mem_fiber]
    exact adj_from_cycle b c _
  have hdis := (vertices_disjoint label (side_border_disjoint b c)).mono_left
    (Finset.sdiff_subset (s := S) (t := F))
  have hdeg := hd w
  rw [other, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdis,
    Finset.card_sdiff_of_subset fs] at hdeg
  change n < 3 * (S.card - F.card + C.card) at hdeg
  change n + 3 * (neighborsIn G S u).card ≤ 3 * (S.card + C.card)
  rw [neigh]
  have := Finset.card_le_card fs
  omega

theorem small_borders {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G)
    (hs : ∀ c : Fin 3, 48 * (vertices label (borderClasses c)).card ≤ 5 * n) :
    HasSparseHalf G := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, (vertices label (sideClasses (!b))).card ≤
      (vertices label (sideClasses b)).card := by
    by_cases ho : (vertices label (sideClasses true)).card ≤ (vertices label (sideClasses false)).card
    · exact ⟨false, ho⟩
    · exact ⟨true, le_of_not_ge ho⟩
  let S := vertices label (sideClasses b)
  let T := vertices label (sideClasses (!b))
  let P := vertices label (borderSide false)
  let Q := vertices label (borderSide true)
  have independent : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v :=
    fun u hu v hv => (side_independent b _ _ (mem_vertices.mp hu) (mem_vertices.mp hv)) ∘
      (h.adj_iff u v).mp
  by_cases enough : n / 2 ≤ S.card
  · obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq enough
    apply half_of_indep_pair G ∅ U 0 0 (by simp) (by simp) (by simp [hUc])
    · simp
    · exact fun u hu v hv => independent u (hU hu) v (hU hv)
    · simp
    · simp
  let m := n / 2 - S.card
  have hcard : S.card + T.card + P.card + Q.card = n := by
    have whole : S ∪ (T ∪ (P ∪ Q)) = Finset.univ := by
      ext u
      cases b <;>
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, S, T, P, Q, mem_vertices]
      · exact sides_partition _
      · rcases sides_partition (label u) with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have disjoint : Disjoint S (T ∪ (P ∪ Q)) := by
      rw [Finset.disjoint_left]
      refine fun u hu hv => (Finset.disjoint_left.mp (sides_disjoint b)) (mem_vertices.mp hu) ?_
      simpa only [Finset.mem_union, T, P, Q, mem_vertices] using hv
    have disjoint' : Disjoint T (P ∪ Q) := by
      rw [Finset.disjoint_left]
      refine fun u hu hv => (Finset.disjoint_left.mp (sides_disjoint (!b))) (mem_vertices.mp hu) ?_
      exact Finset.mem_union_right _ (by
        simpa only [Finset.mem_union, P, Q, mem_vertices] using hv)
    have count := congrArg Finset.card whole
    rw [Finset.card_union_of_disjoint disjoint, Finset.card_union_of_disjoint disjoint',
      Finset.card_union_of_disjoint (vertices_disjoint label border_sides_disjoint),
      Finset.card_univ, Fintype.card_fin] at count
    simpa only [Nat.add_assoc] using count
  change T.card ≤ S.card at hb
  change ¬ n / 2 ≤ S.card at enough
  have hsum : 2 * m ≤ P.card + Q.card := by dsimp [m]; omega
  obtain ⟨e, he⟩ : ∃ e, m ≤ (vertices label (borderSide e)).card := by
    by_cases hp : m ≤ P.card
    · exact ⟨false, hp⟩
    · exact ⟨true, by change m ≤ Q.card; omega⟩
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq he
  have hdis : Disjoint U S := by
    rw [Finset.disjoint_left]
    intro u hu hv
    apply (Finset.disjoint_left.mp (sides_disjoint b)) (mem_vertices.mp hv)
    exact Finset.mem_union_right _ (by
      cases e
      · exact Finset.mem_union_left _ (mem_vertices.mp (hU hu))
      · exact Finset.mem_union_right _ (mem_vertices.mp (hU hu)))
  have half : m + S.card = n / 2 := by dsimp [m]; omega
  have hm : 2 * (m + S.card) ≤ n := by omega
  let d := U.sup (fun u => (neighborsIn G S u).card)
  have dBound : d ≤ (13 * n - 48 * m) / 48 := by
    apply Finset.sup_le
    intro u hu
    obtain ⟨c, hc⟩ := border_side_color e (label u) (mem_vertices.mp (hU hu))
    have bound := side_neighbor_bound h hd b c u hc
    have size := hs c
    change n + 3 * (neighborsIn G S u).card ≤ 3 * (S.card + _) at bound
    omega
  have hmBound : 48 * m ≤ 13 * n := by
    by_cases hmZero : m = 0
    · simp [hmZero]
    have hpos : 0 < U.card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    obtain ⟨c, hc⟩ := border_side_color e (label u) (mem_vertices.mp (hU hu))
    have bound := side_neighbor_bound h hd b c u hc
    have size := hs c
    change n + 3 * (neighborsIn G S u).card ≤ 3 * (S.card + _) at bound
    omega
  have dScaled : 48 * (m + d) ≤ 13 * n := by omega
  have hbound : 50 * (m * d) ≤ n ^ 2 := by
    have hsc : 48 * ((m : ℚ) + d) ≤ 13 * (n : ℚ) := by exact_mod_cast dScaled
    have hn : 0 ≤ (n : ℚ) := by positivity
    have hs : 0 ≤ (m : ℚ) + d := by positivity
    have sq := mul_nonneg (sub_nonneg.mpr hsc) (show 0 ≤ 13 * (n : ℚ) + 48 * ((m : ℚ) + d) by positivity)
    have hq : 50 * ((m : ℚ) * d) ≤ (n : ℚ)^2 := by
      nlinarith only [sq, sq_nonneg ((m : ℚ) - d), sq_nonneg (n : ℚ)]
    exact_mod_cast hq
  exact half_of_indep_pair G U S m d hUc hdis half
    (fun u hu v hv => (border_side_independent e _ _ (mem_vertices.mp (hU hu))
      (mem_vertices.mp (hU hv))) ∘ (h.adj_iff u v).mp)
    independent (fun u hu => Finset.le_sup (f := fun v => (neighborsIn G S v).card) hu) hbound

end Grotzsch
