import VegaHalf.Definitions
import VegaHalf.Sampling

namespace VegaHalf

variable {n i : ℕ} (f : Fin n → VegaVertex i)

noncomputable def fiber (v : VegaVertex i) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => f u = v)

noncomputable def border (t : VegaColor) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => VegaBorderColor (f u) = some t)

@[simp] theorem mem_fiber {v : VegaVertex i} {u : Fin n} :
    u ∈ fiber f v ↔ f u = v := by
  classical
  simp [fiber]

@[simp] theorem mem_border {t : VegaColor} {u : Fin n} :
    u ∈ border f t ↔ VegaBorderColor (f u) = some t := by
  classical
  simp [border]

theorem card_fiber (v : VegaVertex i) : (fiber f v).card = VegaClassSize f v := by
  have he : (↑(fiber f v) : Set (Fin n)) = {u | f u = v} := by ext; simp
  rw [VegaClassSize, ← he, Set.ncard_coe_finset]

theorem card_border (t : VegaColor) : (border f t).card = VegaBorderSize f t := by
  have he : (↑(border f t) : Set (Fin n)) = {u | VegaBorderColor (f u) = some t} := by ext; simp
  rw [VegaBorderSize, ← he, Set.ncard_coe_finset]

theorem fiber_disjoint {v w : VegaVertex i} (h : v ≠ w) :
    Disjoint (fiber f v) (fiber f w) := by
  rw [Finset.disjoint_left]
  intro u hu hw
  exact h ((mem_fiber f).mp hu |>.symm.trans ((mem_fiber f).mp hw))

noncomputable def cycles (j k : VegaColor) : Finset (Fin n) :=
  (fiber f (.cycleX j) ∪ fiber f (.cycleY k)) ∪
  (fiber f (.cycleX k) ∪ fiber f (.cycleY j))

noncomputable def centersSet : Finset (Fin n) :=
  fiber f .apexY ∪ fiber f .apexX

theorem card_cycles {j k : VegaColor} (hjk : j ≠ k) : (cycles f j k).card =
    ((fiber f (.cycleX j)).card + (fiber f (.cycleY k)).card) +
      ((fiber f (.cycleX k)).card + (fiber f (.cycleY j)).card) := by
  unfold cycles
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  all_goals
    first | (apply fiber_disjoint; simp) |
      (simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
       exact ⟨⟨fiber_disjoint f (by simpa using hjk), fiber_disjoint f (by simp)⟩,
         ⟨fiber_disjoint f (by simp), fiber_disjoint f (by simpa using hjk.symm)⟩⟩)

theorem card_centersSet : (centersSet f).card =
    (fiber f .apexY).card + (fiber f .apexX).card := by
  apply Finset.card_union_of_disjoint
  exact fiber_disjoint f (by simp)

theorem cycles_disjoint_centers (j k : VegaColor) : Disjoint (cycles f j k) (centersSet f) := by
  simp only [cycles, centersSet, Finset.disjoint_union_left, Finset.disjoint_union_right]
  repeat' apply And.intro
  all_goals exact fiber_disjoint f (by simp)

theorem border_disjoint {t j k : VegaColor} {S : Finset (Fin n)}
    (hS : S ⊆ cycles f j k ∪ centersSet f) : Disjoint (border f t) S := by
  rw [Finset.disjoint_left]
  intro u hu hsu
  have h := hS hsu
  simp only [cycles, centersSet, Finset.mem_union, mem_fiber] at h
  rw [mem_border] at hu
  rcases h with ((he | he) | (he | he)) | (he | he) <;> simp [he, VegaBorderColor] at hu

theorem border_isolated {G : SimpleGraph (Fin n)} {dY dR : Bool} (hf : VegaBlowup G dY dR f)
    {t j k : VegaColor} (htj : t ≠ j) (htk : t ≠ k) {S : Finset (Fin n)}
    (hS : S ⊆ cycles f j k ∪ centersSet f) :
    ∀ u ∈ border f t, ∀ v ∈ border f t ∪ S, ¬ G.Adj u v := by
  intro u hu v hv hadj
  have h := (hf.2.2 u v).mp hadj |>.2.2
  rw [mem_border] at hu
  rcases Finset.mem_union.mp hv with hv | hv
  · rw [mem_border] at hv
    cases fu : f u <;> cases fv : f v <;> simp [fu, fv, VegaBorderColor] at hu hv
    all_goals subst t
    all_goals simp_all [VegaForward]
  · have hv' := hS hv
    simp only [cycles, centersSet, Finset.mem_union, mem_fiber] at hv'
    cases fu : f u <;> simp [fu, VegaBorderColor] at hu
    all_goals subst t
    all_goals
      rcases hv' with ((hh | hh) | (hh | hh)) | (hh | hh) <;>
        simp_all [VegaForward]

theorem cycle_center_card {T : Finset (Fin n)} (hT : T ⊆ centersSet f) :
    (T ∩ fiber f .apexY).card + (T ∩ fiber f .apexX).card = T.card := by
  have he : (T ∩ fiber f .apexY) ∪ (T ∩ fiber f .apexX) = T := by
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr hT
  have hd : Disjoint (T ∩ fiber f .apexY) (T ∩ fiber f .apexX) :=
    (fiber_disjoint f (by simp)).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hd, he]

private theorem cycle_cover {j k : VegaColor} {T : Finset (Fin n)}
    (hT : T ⊆ centersSet f) {u v : Fin n}
    (hu : u ∈ cycles f j k ∪ T) (hv : v ∈ cycles f j k ∪ T)
    (h : VegaForward (f u) (f v) ∨ VegaForward (f v) (f u)) :
    let X := T ∩ fiber f .apexY
    let Y := T ∩ fiber f .apexX
    let A := fiber f (.cycleX j) ∪ X
    let B := fiber f (.cycleY k) ∪ Y
    let C := fiber f (.cycleX k) ∪ X
    let D := fiber f (.cycleY j) ∪ Y
    (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) ∨
      (u ∈ C ∧ v ∈ D) ∨ (v ∈ C ∧ u ∈ D) := by
  dsimp
  have hclass (w : Fin n) (hw : w ∈ cycles f j k ∪ T) :
      (f w = .cycleX j ∨ f w = .cycleY k ∨ f w = .cycleX k ∨ f w = .cycleY j) ∨
      (w ∈ T ∧ (f w = .apexY ∨ f w = .apexX)) := by
    rcases Finset.mem_union.mp hw with hc | ht
    · have hh : ((f w = .cycleX j ∨ f w = .cycleY k) ∨
          (f w = .cycleX k ∨ f w = .cycleY j)) := by
        simpa only [cycles, Finset.mem_union, mem_fiber] using hc
      exact Or.inl (by tauto)
    · exact Or.inr ⟨ht, by simpa only [centersSet, Finset.mem_union, mem_fiber] using hT ht⟩
  have hu' := hclass u hu
  have hv' := hclass v hv
  simp only [Finset.mem_union, Finset.mem_inter, mem_fiber]
  rcases hu' with (h₁ | h₁ | h₁ | h₁) | ⟨ht, h₁ | h₁⟩ <;>
    rcases hv' with (h₂ | h₂ | h₂ | h₂) | ⟨hs, h₂ | h₂⟩ <;>
    simp [h₁, h₂, VegaForward] at h ⊢ <;> tauto

theorem cycle_edge_bound {G : SimpleGraph (Fin n)} {dY dR : Bool} (hf : VegaBlowup G dY dR f)
    {j k : VegaColor} {T : Finset (Fin n)} (hT : T ⊆ centersSet f) :
    let x := (T ∩ fiber f .apexY).card
    let y := (T ∩ fiber f .apexX).card
    edgeCount G (cycles f j k ∪ T) ≤
      ((fiber f (.cycleX j)).card + x) * ((fiber f (.cycleY k)).card + y) +
      ((fiber f (.cycleX k)).card + x) * ((fiber f (.cycleY j)).card + y) := by
  dsimp
  have hdis {v w : VegaVertex i} (hne : v ≠ w) :
      Disjoint (fiber f v) (T ∩ fiber f w) :=
    (fiber_disjoint f hne).mono_right Finset.inter_subset_right
  have hc := edgeCount_le_biclique_cover G (cycles f j k ∪ T)
    (fiber f (.cycleX j) ∪ (T ∩ fiber f .apexY)) (fiber f (.cycleY k) ∪ (T ∩ fiber f .apexX))
    (fiber f (.cycleX k) ∪ (T ∩ fiber f .apexY)) (fiber f (.cycleY j) ∪ (T ∩ fiber f .apexX))
    (fun u hu v hv ha => cycle_cover f hT hu hv ((hf.2.2 u v).mp ha).2.2)
  simpa only [Finset.card_union_of_disjoint (hdis (by simp : .cycleX j ≠ .apexY)),
    Finset.card_union_of_disjoint (hdis (by simp : .cycleY k ≠ .apexX)),
    Finset.card_union_of_disjoint (hdis (by simp : .cycleX k ≠ .apexY)),
    Finset.card_union_of_disjoint (hdis (by simp : .cycleY j ≠ .apexX))] using hc

end VegaHalf
