import VegaHalf.Definitions

open scoped BigOperators

noncomputable def VegaHalf.indicator (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

theorem VegaHalf.sum_indicator {n : ℕ} (p : Fin n → Prop) :
    (∑ u, VegaHalf.indicator (p u)) = ({u | p u}.ncard : ℚ) := by
  classical
  unfold VegaHalf.indicator
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card]
  have he : (Set.toFinite {u | p u}).toFinset = Finset.univ.filter p := by
    ext u
    simp
  rw [he]

theorem VegaHalf.degree_ge {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hf : VegaBlowup G dY dR f)
    (hd : OneThirdMinimumDegree G) {v : VegaVertex i} (hv : VegaAllowed dY dR v) :
    (n : ℚ) / 3 ≤ VegaDegree dY dR f v := by
  obtain ⟨u, rfl⟩ := hf.2.1 v hv
  have he : G.neighborSet u = {w | VegaAdj dY dR (f u) (f w)} := by
    ext w
    exact hf.2.2 u w
  have hh := hd u
  rw [he] at hh
  have hq : (n : ℚ) < 3 * ({w | VegaAdj dY dR (f u) (f w)}.ncard : ℚ) := by
    exact_mod_cast hh
  unfold VegaDegree
  linarith

-- The neighbors of the two apices partition the vertices outside the borders.
-- The second incidence count uses the formal neighbors of the second apex
-- even when that apex is deleted.
theorem VegaHalf.apex_count {i : ℕ} (dY dR : Bool) (w : VegaVertex i)
    (hw : VegaAllowed dY dR w) :
    VegaHalf.indicator (VegaBorderColor w = some .red) +
    VegaHalf.indicator (VegaBorderColor w = some .blue) +
    VegaHalf.indicator (VegaBorderColor w = some .green) +
    VegaHalf.indicator (VegaAdj dY dR .apexX w) +
    VegaHalf.indicator (VegaAdj false dR .apexY w) = 1 := by
  classical
  cases w with
  | cycleX c | cycleY c =>
    cases c <;> norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaHalf.indicator]
  | _ =>
    norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaHalf.indicator] at *
    all_goals norm_num [hw]

theorem VegaHalf.x_cycle_count {i : ℕ} (dY dR : Bool) (w : VegaVertex i)
    (hw : VegaAllowed dY dR w) :
    VegaHalf.indicator (VegaAdj dY dR (.cycleX .red) w) +
    VegaHalf.indicator (VegaAdj dY dR (.cycleX .blue) w) +
    VegaHalf.indicator (VegaAdj dY dR (.cycleX .green) w) =
    VegaHalf.indicator (VegaBorderColor w = some .red) +
    VegaHalf.indicator (VegaBorderColor w = some .blue) +
    VegaHalf.indicator (VegaBorderColor w = some .green) +
    (VegaHalf.indicator (VegaAdj false dR .apexY w) +
      VegaHalf.indicator (VegaAdj false dR .apexY w)) +
    VegaHalf.indicator (w = .apexX) := by
  classical
  cases w with
  | cycleX c | cycleY c =>
    cases c <;> norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaHalf.indicator]
  | _ =>
    norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaHalf.indicator] at *
    all_goals first | (norm_num [hw]; done) | grind

theorem VegaHalf.total_bound {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hf : VegaBlowup G dY dR f)
    (hd : OneThirdMinimumDegree G) :
    let total := (VegaBorderSize f .red : ℚ) + VegaBorderSize f .blue + VegaBorderSize f .green
    total ≤ (n : ℚ) / 3 + VegaClassSize f .apexX ∧
      (dY = false → total ≤ (n : ℚ) / 3) := by
  classical
  have hpartition := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun u _ => VegaHalf.apex_count dY dR (f u) (hf.1 u))
  have hcycle := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun u _ => VegaHalf.x_cycle_count dY dR (f u) (hf.1 u))
  simp only [Finset.sum_add_distrib, VegaHalf.sum_indicator, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hpartition hcycle
  change _ + (VegaDegree dY dR f .apexX : ℚ) + (VegaDegree false dR f .apexY : ℚ) = _ at hpartition
  have hx := VegaHalf.degree_ge hf hd (v := .apexX) trivial
  have hr := VegaHalf.degree_ge hf hd (v := .cycleX .red) trivial
  have hb := VegaHalf.degree_ge hf hd (v := .cycleX .blue) trivial
  have hg := VegaHalf.degree_ge hf hd (v := .cycleX .green) trivial
  constructor
  · unfold VegaBorderSize VegaClassSize VegaDegree at *
    linarith
  · intro hy
    subst dY
    have hy' := VegaHalf.degree_ge hf hd (v := .apexY) rfl
    unfold VegaBorderSize VegaDegree at *
    linarith

theorem VegaHalf.cycle_count {i : ℕ} (dY dR : Bool) (w : VegaVertex i)
    (hw : VegaAllowed dY dR w) :
    VegaHalf.indicator (VegaAdj dY dR (.cycleX .red) w) +
    VegaHalf.indicator (VegaAdj dY dR (.cycleY .red) w) +
    VegaHalf.indicator (VegaAdj dY dR (.cycleX .blue) w) +
    VegaHalf.indicator (VegaAdj dY dR (.cycleY .blue) w) +
    VegaHalf.indicator (VegaAdj dY dR (.cycleX .green) w) +
    VegaHalf.indicator (VegaAdj dY dR (.cycleY .green) w) =
      2 + VegaHalf.indicator (w = .apexX) + VegaHalf.indicator (w = .apexY) := by
  classical
  cases w with
  | cycleX c | cycleY c =>
    cases c <;> norm_num [VegaAdj, VegaAllowed, VegaForward, VegaHalf.indicator]
  | _ =>
    norm_num [VegaAdj, VegaAllowed, VegaForward, VegaHalf.indicator] at *
    all_goals norm_num [hw]

theorem VegaHalf.centers {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (hf : ∀ u, VegaAllowed dY dR (f u)) :
    VegaColorSlack dY dR f .red + VegaColorSlack dY dR f .blue +
      VegaColorSlack dY dR f .green =
      (VegaClassSize f .apexX : ℚ) + VegaClassSize f .apexY := by
  classical
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun u _ => VegaHalf.cycle_count dY dR (f u) (hf u))
  simp only [Finset.sum_add_distrib, VegaHalf.sum_indicator, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold VegaColorSlack VegaSlack VegaDegree VegaClassSize
  linarith

private theorem VegaHalf.complement_count {i : ℕ} (dY dR : Bool)
    {t j k : VegaColor} (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k)
    (w : VegaVertex i) (hw : VegaAllowed dY dR w) :
    VegaHalf.indicator (VegaAdj dY dR (.cycleY j) w) +
      VegaHalf.indicator (VegaAdj dY dR (.cycleX k) w) +
      VegaHalf.indicator (VegaBorderColor w = some t) +
      VegaHalf.indicator (w = .cycleX j) +
      VegaHalf.indicator (w = .cycleY k) = 1 := by
  classical
  cases t <;> cases j <;> cases k <;> try contradiction
  all_goals
    cases w with
    | cycleX c | cycleY c =>
      cases c <;> norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor,
        VegaHalf.indicator]
    | _ =>
      norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor,
        VegaHalf.indicator] at *
      all_goals first | (norm_num [hw]; done) | grind

theorem VegaHalf.pair_size {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (hf : ∀ u, VegaAllowed dY dR (f u)) {t j k : VegaColor}
    (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    (VegaClassSize f (.cycleX j) : ℚ) + VegaClassSize f (.cycleY k) =
      (n : ℚ) / 3 - VegaBorderSize f t -
      VegaSlack dY dR f (.cycleY j) - VegaSlack dY dR f (.cycleX k) := by
  classical
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun u _ => VegaHalf.complement_count dY dR htj htk hjk (f u) (hf u))
  simp only [Finset.sum_add_distrib, VegaHalf.sum_indicator, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  unfold VegaClassSize VegaBorderSize VegaSlack VegaDegree
  linarith

private theorem VegaHalf.border_edge {i : ℕ} (hi : 2 ≤ i) (dY dR : Bool)
    {j k : VegaColor} (hjk : j ≠ k) :
    ∃ v w : VegaVertex i, VegaBorderColor v = some j ∧
      VegaBorderColor w = some k ∧ VegaAdj dY dR v w := by
  let R : VegaVertex i := .red ⟨i - 1, by omega⟩
  let B : VegaVertex i := .blue ⟨i - 1, by omega⟩
  let b : VegaVertex i := .blue ⟨0, by omega⟩
  let g : VegaVertex i := .green ⟨0, by omega⟩
  have hRB : VegaAdj dY dR R B := by
    simp [R, B, VegaAdj, VegaAllowed, VegaForward, show i - 1 ≠ 0 by omega]
  have hRg : VegaAdj dY dR R g := by
    simp [R, g, VegaAdj, VegaAllowed, VegaForward, show i - 1 ≠ 0 by omega]
    omega
  have hbg : VegaAdj dY dR b g := by
    simp [b, g, VegaAdj, VegaAllowed, VegaForward]
  have flip (v w : VegaVertex i) (h : VegaAdj dY dR v w) : VegaAdj dY dR w v :=
    ⟨h.2.1, h.1, h.2.2.symm⟩
  cases j <;> cases k <;> try contradiction
  · exact ⟨R, B, rfl, rfl, hRB⟩
  · exact ⟨R, g, rfl, rfl, hRg⟩
  · exact ⟨B, R, rfl, rfl, flip _ _ hRB⟩
  · exact ⟨b, g, rfl, rfl, hbg⟩
  · exact ⟨g, R, rfl, rfl, flip _ _ hRg⟩
  · exact ⟨g, b, rfl, rfl, flip _ _ hbg⟩

private theorem VegaHalf.edge_neighbor_count {i : ℕ} (dY dR : Bool)
    {j k : VegaColor} (hjk : j ≠ k) {v w : VegaVertex i}
    (hv : VegaBorderColor v = some j) (hw : VegaBorderColor w = some k)
    (hvw : VegaAdj dY dR v w) (z : VegaVertex i) :
    VegaHalf.indicator (VegaAdj dY dR v z) + VegaHalf.indicator (VegaAdj dY dR w z) ≤
      VegaHalf.indicator (VegaBorderColor z = some .red) +
      VegaHalf.indicator (VegaBorderColor z = some .blue) +
      VegaHalf.indicator (VegaBorderColor z = some .green) +
      VegaHalf.indicator (z = .cycleX j) + VegaHalf.indicator (z = .cycleY j) +
      VegaHalf.indicator (z = .cycleX k) + VegaHalf.indicator (z = .cycleY k) := by
  classical
  cases v <;> simp only [VegaBorderColor, Option.some.injEq, reduceCtorEq] at hv
  all_goals subst j
  all_goals
    cases w <;> simp only [VegaBorderColor, Option.some.injEq, reduceCtorEq] at hw
  all_goals subst k
  all_goals try contradiction
  all_goals
    cases z with
    | cycleX c | cycleY c =>
      cases c <;> simp [VegaHalf.indicator, VegaAdj, VegaForward, VegaBorderColor]
      all_goals split_ifs <;> norm_num
    | _ =>
      simp [VegaHalf.indicator, VegaAdj, VegaForward, VegaBorderColor] at hvw ⊢
      all_goals split_ifs <;> norm_num <;> omega

theorem VegaHalf.available {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i) (hf : VegaBlowup G dY dR f)
    (hd : OneThirdMinimumDegree G) {j k : VegaColor} (hjk : j ≠ k) :
    2 * (n : ℚ) / 3 ≤
      (VegaBorderSize f .red : ℚ) + VegaBorderSize f .blue + VegaBorderSize f .green +
      VegaClassSize f (.cycleX j) + VegaClassSize f (.cycleY j) +
      VegaClassSize f (.cycleX k) + VegaClassSize f (.cycleY k) := by
  classical
  obtain ⟨v, w, hv, hw, hvw⟩ := VegaHalf.border_edge hi dY dR hjk
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun u _ => VegaHalf.edge_neighbor_count dY dR hjk hv hw hvw (f u))
  simp only [Finset.sum_add_distrib, VegaHalf.sum_indicator] at hs
  have hvd := VegaHalf.degree_ge hf hd hvw.1
  have hwd := VegaHalf.degree_ge hf hd hvw.2.1
  unfold VegaDegree VegaBorderSize VegaClassSize at *
  linarith

theorem VegaHalf.bounds {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i) (hf : VegaBlowup G dY dR f)
    (hd : OneThirdMinimumDegree G) {t j k : VegaColor}
    (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    let b := (VegaBorderSize f t : ℚ)
    let c := (VegaClassSize f (.cycleX j) : ℚ) + VegaClassSize f (.cycleY k) +
      VegaClassSize f (.cycleX k) + VegaClassSize f (.cycleY j)
    let a := (VegaClassSize f .apexX : ℚ) + VegaClassSize f .apexY
    b ≤ (n : ℚ) / 3 ∧ (n : ℚ) / 2 ≤ b + c + a := by
  have p := VegaHalf.pair_size hf.1 htj htk hjk
  have q := VegaHalf.pair_size hf.1 htk htj hjk.symm
  have hpos : ∀ v : VegaVertex i, VegaAllowed dY dR v → 0 ≤ VegaSlack dY dR f v := by
    intro v hv
    exact sub_nonneg.mpr (VegaHalf.degree_ge hf hd hv)
  have py := hpos (.cycleY j) trivial
  have px := hpos (.cycleX k) trivial
  have hX : 0 ≤ (VegaClassSize f (.cycleX j) : ℚ) := Nat.cast_nonneg _
  have hY : 0 ≤ (VegaClassSize f (.cycleY k) : ℚ) := Nat.cast_nonneg _
  have ha := VegaHalf.centers hf.1
  have hv := VegaHalf.available hi hf hd hjk
  have hb := (VegaHalf.total_bound hf hd).1
  dsimp
  refine ⟨by linarith, ?_⟩
  have heq : (VegaColorSlack dY dR f t + VegaColorSlack dY dR f j +
      VegaColorSlack dY dR f k) = (VegaClassSize f .apexX : ℚ) + VegaClassSize f .apexY := by
    cases t <;> cases j <;> cases k <;> try contradiction
    all_goals linarith only [ha]
  have hnonneg : 0 ≤ (VegaClassSize f .apexY : ℚ) := Nat.cast_nonneg _
  have htX := hpos (.cycleX t) trivial
  have htY := hpos (.cycleY t) trivial
  unfold VegaColorSlack at heq
  linarith
