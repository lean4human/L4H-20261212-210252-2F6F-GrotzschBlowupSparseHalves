import VegaHalf.Counts
import VegaHalf.Estimates
import VegaHalf.Selection

namespace VegaHalf

theorem expanded_edge_bound {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hf : VegaBlowup G dY dR f) (hd : OneThirdMinimumDegree G)
    {t j k : VegaColor} (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k)
    {T : Finset (Fin n)} (hT : T ⊆ centersSet f) :
    let s := VegaColorSlack dY dR f j + VegaColorSlack dY dR f k
    let c := ((cycles f j k).card : ℚ)
    (8 * (edgeCount G (cycles f j k ∪ T) : ℚ) ≤ (c + 2 * T.card) ^ 2 + s ^ 2) ∧
    (VegaClassSize f (.cycleX k) ≤ VegaClassSize f (.cycleX j) →
      VegaClassSize f (.cycleY k) ≤ VegaClassSize f (.cycleY j) →
      8 * (edgeCount G (cycles f j k ∪ T) : ℚ) ≤ (c + 2 * T.card) ^ 2) := by
  dsimp
  let a : ℚ := VegaClassSize f (.cycleX j)
  let b : ℚ := VegaClassSize f (.cycleY k)
  let c : ℚ := VegaClassSize f (.cycleX k)
  let d : ℚ := VegaClassSize f (.cycleY j)
  let x : ℚ := (T ∩ fiber f .apexY).card
  let y : ℚ := (T ∩ fiber f .apexX).card
  let p := VegaSlack dY dR f (.cycleY j) + VegaSlack dY dR f (.cycleX k)
  let q := VegaSlack dY dR f (.cycleY k) + VegaSlack dY dR f (.cycleX j)
  have hnonneg (v : VegaVertex i) (hv : VegaAllowed dY dR v) : 0 ≤ VegaSlack dY dR f v :=
    sub_nonneg.mpr (degree_ge hf hd hv)
  have hp : 0 ≤ p := add_nonneg (hnonneg _ trivial) (hnonneg _ trivial)
  have hq : 0 ≤ q := add_nonneg (hnonneg _ trivial) (hnonneg _ trivial)
  have hab := pair_size hf.1 htj htk hjk
  have hcd := pair_size hf.1 htk htj hjk.symm
  change a + b = (n : ℚ) / 3 - VegaBorderSize f t -
    VegaSlack dY dR f (.cycleY j) - VegaSlack dY dR f (.cycleX k) at hab
  change c + d = (n : ℚ) / 3 - VegaBorderSize f t -
    VegaSlack dY dR f (.cycleY k) - VegaSlack dY dR f (.cycleX j) at hcd
  have hcard : ((cycles f j k).card : ℚ) = (a + b) + (c + d) := by
    rw [card_cycles f hjk]
    push_cast
    simp only [card_fiber, a, b, c, d]
  have hTcard : (T.card : ℚ) = x + y := by
    dsimp [x, y]
    exact_mod_cast (cycle_center_card f hT).symm
  have hle := cycle_edge_bound f hf (j := j) (k := k) hT
  simp only [card_fiber] at hle
  have hE : (edgeCount G (cycles f j k ∪ T) : ℚ) ≤ (a+x)*(b+y) + (c+x)*(d+y) := by
    dsimp [a, b, c, d, x, y]
    exact_mod_cast hle
  have hsum : ((a+x)+(b+y)) + ((c+x)+(d+y)) = (cycles f j k).card + 2 * T.card := by
    linarith only [hcard, hTcard]
  have hdiff : ((a+x)+(b+y)) - ((c+x)+(d+y)) = q - p := by
    dsimp only [p, q]
    linarith only [hab, hcd]
  have hs : p + q = VegaColorSlack dY dR f j + VegaColorSlack dY dR f k := by
    unfold p q VegaColorSlack
    ring
  constructor
  · have hprod := products (a+x) (b+y) (c+x) (d+y)
    rw [hsum, hdiff] at hprod
    have hdiff_sq : (q - p)^2 ≤ (p + q)^2 := by nlinarith [mul_nonneg hp hq]
    rw [hs] at hdiff_sq
    exact le_trans (mul_le_mul_of_nonneg_left hE (by norm_num)) (hprod.trans (by linarith))
  · intro hjx hjy
    have hx : c ≤ a := by dsimp [a, c]; exact_mod_cast hjx
    have hy : b ≤ d := by dsimp [b, d]; exact_mod_cast hjy
    have hprod := ordered_products (add_le_add_left hx x) (add_le_add_left hy y)
    rw [hsum] at hprod
    exact (mul_le_mul_of_nonneg_left hE (by norm_num)).trans hprod

end VegaHalf

namespace VegaHalf

theorem complete {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i) (hf : VegaBlowup G dY dR f)
    (hd : OneThirdMinimumDegree G) {t j k : VegaColor}
    (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k)
    (criteria :
      let s := VegaColorSlack dY dR f j + VegaColorSlack dY dR f k
      (s ≤ (n : ℚ) / 15 ∧ (n : ℚ) / 10 ≤ VegaBorderSize f t ∧
        VegaClassSize f (.cycleX k) ≤ VegaClassSize f (.cycleX j) ∧
        VegaClassSize f (.cycleY k) ≤ VegaClassSize f (.cycleY j)) ∨
      (s ≤ (n : ℚ) / 18 ∧ 5 * (n : ℚ) / 48 ≤ VegaBorderSize f t)) :
    ∃ S : Finset (Fin n), S.card = n / 2 ∧
      (∀ u, VegaBorderColor (f u) = some t → u ∈ S) ∧
      50 * (G.induce (↑S : Set (Fin n))).edgeSet.ncard ≤ n ^ 2 := by
  classical
  let B := border f t
  let C := cycles f j k
  let A := centersSet f
  let m := n / 2 - B.card
  let s := VegaColorSlack dY dR f j + VegaColorSlack dY dR f k
  change (s ≤ (n : ℚ) / 15 ∧ (n : ℚ) / 10 ≤ VegaBorderSize f t ∧ _ ∧ _) ∨
    (s ≤ (n : ℚ) / 18 ∧ 5 * (n : ℚ) / 48 ≤ VegaBorderSize f t) at criteria
  have hB : B.card = VegaBorderSize f t := card_border f t
  have hC : (C.card : ℚ) = (VegaClassSize f (.cycleX j) : ℚ) + VegaClassSize f (.cycleY k) +
      VegaClassSize f (.cycleX k) + VegaClassSize f (.cycleY j) := by
    dsimp [C]
    rw [card_cycles f hjk]
    push_cast
    simp only [card_fiber]
    ring
  have hA : (A.card : ℚ) = (VegaClassSize f .apexX : ℚ) + VegaClassSize f .apexY := by
    dsimp [A]
    rw [card_centersSet f]
    push_cast
    simp only [card_fiber, add_comm]
  have ⟨hb, havail⟩ := bounds hi hf hd htj htk hjk
  have hb3 : 3 * B.card ≤ n := by
    rw [hB]
    exact_mod_cast (show 3 * (VegaBorderSize f t : ℚ) ≤ (n : ℚ) by linarith)
  have hbhalf : B.card ≤ n / 2 := by omega
  have havail' : n ≤ 2 * (B.card + C.card + A.card) := by
    have h : (n : ℚ) ≤ 2 * ((B.card : ℚ) + C.card + A.card) := by
      rw [hB, hC, hA]
      linarith only [havail]
    exact_mod_cast h
  have hmavail : m ≤ C.card + A.card := by dsimp [m]; omega
  have hhalf : ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) / 2 := by
    have hn : 2 * (n / 2) ≤ n := by omega
    have hn' : 2 * ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hm : (m : ℚ) ≤ (n : ℚ) / 2 - VegaBorderSize f t := by
    dsimp [m]
    rw [Nat.cast_sub hbhalf, hB]
    linarith only [hhalf]
  have hs : 0 ≤ s := by
    have hs' (v : VegaVertex i) (hv : VegaAllowed dY dR v) : 0 ≤ VegaSlack dY dR f v :=
      sub_nonneg.mpr (degree_ge hf hd hv)
    exact add_nonneg (add_nonneg (hs' _ trivial) (hs' _ trivial))
      (add_nonneg (hs' _ trivial) (hs' _ trivial))
  have hcycle : (C.card : ℚ) = 2 * (n : ℚ) / 3 - 2 * VegaBorderSize f t - s := by
    rw [hC]
    have p := pair_size hf.1 htj htk hjk
    have q := pair_size hf.1 htk htj hjk.symm
    unfold s VegaColorSlack
    linarith only [p, q]
  have finish (U : Finset (Fin n)) (hU : U ⊆ C ∪ A) (hUm : U.card = m)
      (hedge : 50 * edgeCount G U ≤ n ^ 2) : ∃ S : Finset (Fin n), S.card = n / 2 ∧
      (∀ u, VegaBorderColor (f u) = some t → u ∈ S) ∧
      50 * (G.induce (↑S : Set (Fin n))).edgeSet.ncard ≤ n ^ 2 := by
    refine ⟨B ∪ U, ?_, fun u hu => Finset.mem_union_left _ ((mem_border f).mpr hu), ?_⟩
    · rw [Finset.card_union_of_disjoint (border_disjoint f hU), hUm]
      exact Nat.add_sub_of_le hbhalf
    · rw [← edgeCount_induce, edgeCount_union_isolated G B U (border_isolated f hf htj htk hU)]
      exact hedge
  by_cases hmC : m ≤ C.card
  · obtain ⟨U, hU, hUm, hscale⟩ := exists_sparse_subset G C m hmC
    have hCpos : 0 < C.card := by
      obtain ⟨u, hu⟩ := hf.2.1 (.cycleX j) trivial
      exact Finset.card_pos.mpr ⟨u, by
        have hu' : u ∈ fiber f (.cycleX j) := (mem_fiber f).mpr hu
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hu')⟩
    have hscale' : (edgeCount G U : ℚ) * (C.card : ℚ)^2 ≤
        (edgeCount G C : ℚ) * (m : ℚ)^2 := by exact_mod_cast hscale
    have ⟨hgen, hord⟩ := expanded_edge_bound hf hd htj htk hjk (T := ∅) (Finset.empty_subset _)
    simp only [Finset.union_empty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hgen hord
    refine finish U (hU.trans Finset.subset_union_left) hUm ?_
    have hmC' : (m : ℚ) ≤ C.card := by exact_mod_cast hmC
    have hCpos' : (0 : ℚ) < C.card := by exact_mod_cast hCpos
    have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg _
    have hc : 50 * (edgeCount G U : ℚ) ≤ (n : ℚ)^2 := by
      rcases criteria with ⟨_, hb10, hx, hy⟩ | ⟨hs18, hb48⟩
      · have hE : 8 * (edgeCount G C : ℚ) ≤ (C.card : ℚ)^2 + (0 : ℚ)^2 := by
          simpa using hord hx hy
        exact final_bound (scaled_bound hCpos' hm0 hmC' hscale' hE) hm0 (le_refl 0)
          (Or.inl ⟨by linarith only [hm, hb10], rfl⟩)
      · have hE : 8 * (edgeCount G C : ℚ) ≤ (C.card : ℚ)^2 + s^2 := hgen
        exact final_bound (scaled_bound hCpos' hm0 hmC' hscale' hE) hm0 hs
          (Or.inr ⟨by linarith only [hm, hb48], hs18⟩)
    exact_mod_cast hc
  · have hmC' : C.card ≤ m := by omega
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show m - C.card ≤ A.card by omega)
    let U := C ∪ T
    have hUm : U.card = m := by
      change (C ∪ T).card = m
      rw [Finset.card_union_of_disjoint ((cycles_disjoint_centers f j k).mono_right hT), hTc]
      exact Nat.add_sub_of_le hmC'
    have hU : U ⊆ C ∪ A := Finset.union_subset_union (Finset.Subset.refl _) hT
    refine finish U hU hUm ?_
    let w := (C.card : ℚ) + 2 * T.card
    have hw : 0 ≤ w := by positivity
    have hw' : w ≤ (n : ℚ) / 3 + s := by
      unfold w
      rw [hTc, Nat.cast_sub hmC']
      linarith only [hcycle, hm]
    have ⟨hgen, hord⟩ := expanded_edge_bound hf hd htj htk hjk hT
    have hc : 50 * (edgeCount G U : ℚ) ≤ (n : ℚ)^2 := by
      rcases criteria with ⟨hs15, _, hx, hy⟩ | ⟨hs18, _⟩
      · have hE : 8 * (edgeCount G U : ℚ) ≤ w^2 + (0 : ℚ)^2 := by
          simpa using hord hx hy
        exact final_bound hE hw (le_refl 0) (Or.inl ⟨by linarith only [hw', hs15], rfl⟩)
      · exact final_bound hgen hw hs (Or.inr ⟨by
          have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
          linarith only [hw', hs18, hn], hs18⟩)
    exact_mod_cast hc

end VegaHalf
