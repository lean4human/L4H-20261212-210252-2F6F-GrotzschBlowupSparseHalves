import Mathlib

open scoped BigOperators

namespace VegaHalf

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edgeCount (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e => e.toFinset ⊆ S).card

theorem edgeCount_induce (G : SimpleGraph V) (S : Finset V) :
    edgeCount G S = (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  unfold edgeCount
  rw [G.card_filter_edgeFinset_toFinset_subset]
  exact (Set.ncard_eq_toFinset_card' _).symm

private theorem edgeCount_small (G : SimpleGraph V) (S : Finset V) (hS : S.card < 2) :
    edgeCount G S = 0 := by
  classical
  unfold edgeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hsubset
  have hc := Finset.card_le_card hsubset
  rw [Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeFinset he)] at hc
  omega

private theorem sum_edgeCounts (G : SimpleGraph V) (C : Finset V) (m : ℕ) (hm : 2 ≤ m) :
    ∑ S ∈ C.powersetCard m, edgeCount G S =
      edgeCount G C * (C.card - 2).choose (m - 2) := by
  classical
  let E := G.edgeFinset.filter fun e => e.toFinset ⊆ C
  have hfilter : ∀ S ⊆ C, G.edgeFinset.filter (fun e => e.toFinset ⊆ S) =
      E.filter (fun e => e.toFinset ⊆ S) := by
    intro S hS
    ext e
    simp only [E, Finset.mem_filter]
    exact ⟨fun ⟨he, h⟩ => ⟨⟨he, h.trans hS⟩, h⟩, fun ⟨⟨he, _⟩, h⟩ => ⟨he, h⟩⟩
  calc
    _ = ∑ S ∈ C.powersetCard m, ∑ e ∈ E, if e.toFinset ⊆ S then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [edgeCount, hfilter S (Finset.mem_powersetCard.mp hS).1, Finset.sum_boole]
      exact Nat.cast_id _ |>.symm
    _ = ∑ e ∈ E, ∑ S ∈ C.powersetCard m, if e.toFinset ⊆ S then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _e ∈ E, (C.card - 2).choose (m - 2) := by
      apply Finset.sum_congr rfl
      intro e he
      have h := Finset.mem_filter.mp he
      have hc := Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeFinset h.1)
      rw [Finset.sum_boole, Finset.card_filter_powersetCard_subset _ _ _ h.2 (hc ▸ hm), hc]
      exact Nat.cast_id _
    _ = _ := by simp [edgeCount, E]

theorem exists_sparse_subset (G : SimpleGraph V) (C : Finset V) (m : ℕ) (hm : m ≤ C.card) :
    ∃ S ⊆ C, S.card = m ∧ edgeCount G S * C.card ^ 2 ≤ edgeCount G C * m ^ 2 := by
  classical
  let F := C.powersetCard m
  have hF : F.Nonempty := Finset.card_pos.mp (by
    change 0 < (C.powersetCard m).card
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hm)
  obtain ⟨S, hS⟩ := hF
  have ⟨hSC, hSm⟩ := Finset.mem_powersetCard.mp hS
  by_cases h : m < 2
  · exact ⟨S, hSC, hSm, by simp [edgeCount_small G S (hSm ▸ h)]⟩
  have h2m : 2 ≤ m := by omega
  have h2C : 2 ≤ C.card := h2m.trans hm
  have hpos : 0 < C.card.choose m := Nat.choose_pos hm
  have hrel := Nat.choose_mul (n := C.card) (k := m) h2m
  have hsum := sum_edgeCounts G C m h2m
  have haverage : ∃ T ∈ F, edgeCount G T * C.card.choose m ≤
      edgeCount G C * (C.card - 2).choose (m - 2) := by
    by_contra! hall
    have hlt : ∑ _T ∈ F, edgeCount G C * (C.card - 2).choose (m - 2) <
        ∑ T ∈ F, edgeCount G T * C.card.choose m :=
      Finset.sum_lt_sum_of_nonempty ⟨S, hS⟩ hall
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hlt
    change (C.powersetCard m).card * (edgeCount G C * (C.card - 2).choose (m - 2)) <
      (∑ T ∈ C.powersetCard m, edgeCount G T) * C.card.choose m at hlt
    rw [Finset.card_powersetCard, hsum, mul_comm (C.card.choose m)] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨T, hT, hbound⟩ := haverage
  refine ⟨T, (Finset.mem_powersetCard.mp hT).1, (Finset.mem_powersetCard.mp hT).2, ?_⟩
  have hscaled : edgeCount G T * C.card.choose 2 ≤ edgeCount G C * m.choose 2 := by
    apply (Nat.le_of_mul_le_mul_right · hpos)
    have hh := Nat.mul_le_mul_right (C.card.choose 2) hbound
    convert hh using 1
    · ring
    · calc
        _ = edgeCount G C * (C.card.choose m * m.choose 2) := by ring
        _ = _ := by rw [hrel]; ring
  have mchoose := Nat.choose_mul (n := m) (k := 2) (s := 1) (by decide)
  have Cchoose := Nat.choose_mul (n := C.card) (k := 2) (s := 1) (by decide)
  norm_num [Nat.choose_one_right] at mchoose Cchoose
  have hchoose : edgeCount G T * (C.card * (C.card - 1)) ≤
      edgeCount G C * (m * (m - 1)) := by
    rw [← Cchoose, ← mchoose]
    simpa only [← mul_assoc] using Nat.mul_le_mul_right 2 hscaled
  let c : ℚ := C.card
  let k : ℚ := m
  let e : ℚ := edgeCount G T
  let E : ℚ := edgeCount G C
  have hQ : e * (c * (c - 1)) ≤ E * (k * (k - 1)) := by
    dsimp only [e, c, E, k]
    have hcast := (show ((edgeCount G T * (C.card * (C.card - 1)) : ℕ) : ℚ) ≤
        ((edgeCount G C * (m * (m - 1)) : ℕ) : ℚ) by exact_mod_cast hchoose)
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ C.card by omega),
      Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] using hcast
  have hk : k ≤ c := by dsimp only [k, c]; exact_mod_cast hm
  have hc : 0 < c := by dsimp only [c]; exact_mod_cast (by omega : 0 < C.card)
  have hc' : 0 < c - 1 := by
    have hh : (2 : ℚ) ≤ c := by dsimp only [c]; exact_mod_cast h2C
    linarith
  have hk' : 0 ≤ k := by positivity
  have hE : 0 ≤ E := by positivity
  have hratio : (k * (k - 1)) * c ≤ k ^ 2 * (c - 1) := by
    nlinarith [mul_nonneg hk' (sub_nonneg.mpr hk)]
  have h1 := mul_le_mul_of_nonneg_right hQ hc.le
  have h2 := mul_le_mul_of_nonneg_left hratio hE
  have h3 : (e * c ^ 2) * (c - 1) ≤ (E * k ^ 2) * (c - 1) := by
    calc
      _ = (e * (c * (c - 1))) * c := by ring
      _ ≤ (E * (k * (k - 1))) * c := h1
      _ = E * ((k * (k - 1)) * c) := by ring
      _ ≤ E * (k ^ 2 * (c - 1)) := h2
      _ = _ := by ring
  have hfinal := le_of_mul_le_mul_right h3 hc'
  dsimp only [e, c, E, k] at hfinal
  exact_mod_cast hfinal

end VegaHalf

namespace VegaHalf

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem ends_subset {u v : V} {S : Finset V} :
    (s(u, v) : Sym2 V).toFinset ⊆ S ↔ u ∈ S ∧ v ∈ S := by
  simp only [Finset.subset_iff, Sym2.mem_toFinset, Sym2.mem_iff]
  exact ⟨fun h => ⟨h (Or.inl rfl), h (Or.inr rfl)⟩,
    fun ⟨hu, hv⟩ _ h => h.elim (· ▸ hu) (· ▸ hv)⟩

theorem edgeCount_union_isolated (G : SimpleGraph V) (B S : Finset V)
    (h : ∀ u ∈ B, ∀ v ∈ B ∪ S, ¬ G.Adj u v) :
    edgeCount G (B ∪ S) = edgeCount G S := by
  classical
  unfold edgeCount
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [Finset.mem_filter, G.mem_edgeFinset, SimpleGraph.mem_edgeSet, ends_subset]
    constructor
    · rintro ⟨hadj, hu, hv⟩
      refine ⟨hadj, ?_, ?_⟩
      · exact (Finset.mem_union.mp hu).resolve_left (fun hb => h u hb v hv hadj)
      · exact (Finset.mem_union.mp hv).resolve_left (fun hb => h v hb u hu hadj.symm)
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨hadj, Finset.mem_union_right _ hu, Finset.mem_union_right _ hv⟩

theorem edgeCount_le_biclique_cover (G : SimpleGraph V) (S A B C D : Finset V)
    (h : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) ∨
        (u ∈ C ∧ v ∈ D) ∨ (v ∈ C ∧ u ∈ D)) :
    edgeCount G S ≤ A.card * B.card + C.card * D.card := by
  classical
  let edge (p : V × V) : Sym2 V := s(p.1, p.2)
  let E₁ := (A ×ˢ B).image edge
  let E₂ := (C ×ˢ D).image edge
  have hsubset : (G.edgeFinset.filter fun e => e.toFinset ⊆ S) ⊆ E₁ ∪ E₂ := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Finset.mem_filter, G.mem_edgeFinset, SimpleGraph.mem_edgeSet, ends_subset]
      rintro ⟨hadj, hu, hv⟩
      rcases h u hu v hv hadj with h₁ | h₂ | h₃ | h₄
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(u, v), Finset.mem_product.mpr h₁, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(v, u), Finset.mem_product.mpr h₂, Sym2.eq_swap⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(u, v), Finset.mem_product.mpr h₃, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(v, u), Finset.mem_product.mpr h₄, Sym2.eq_swap⟩)
  calc
    _ ≤ (E₁ ∪ E₂).card := Finset.card_le_card hsubset
    _ ≤ E₁.card + E₂.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add
      (Finset.card_image_le.trans_eq (Finset.card_product _ _))
      (Finset.card_image_le.trans_eq (Finset.card_product _ _))

end VegaHalf
