import Grotzsch.VegaView

namespace Grotzsch

theorem weight_rotated {n : ℕ} (label : Fin n → Vertex) (r : Fin 5) (v : Vertex) :
    weight (rotate r ∘ label) (rotate r v) = weight label v := by
  simp only [weight, fiber_rotated]

theorem shadow_large {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) (noHalf : ¬ HasSparseHalf G)
    (i : Fin 5) : n < 18 * weight label (.shadow i) := by
  let r : Fin 5 := 1 - i
  have rotated := weight_rotated label r (.shadow i)
  change weight (rotate r ∘ label) (.shadow (i + r)) = _ at rotated
  have hi : i + r = 1 := by dsimp [r]; abel
  rw [hi] at rotated
  by_contra hc
  exact noHalf (small_center (h.rotated r) hd (by rw [rotated]; exact le_of_not_gt hc))

theorem pentagon_or_minimal_shadow {n : ℕ} (label : Fin n → Vertex) :
    ∃ r : Fin 5,
      let lab := rotate r ∘ label
      10 * weight lab (.pentagon 2) ≥ n ∨
        ((∀ j : Fin 5, 10 * weight lab (.pentagon j) < n) ∧
          ∀ j : Fin 5, weight lab (.shadow 2) ≤ weight lab (.shadow j)) := by
  classical
  by_cases h : ∃ i : Fin 5, 10 * weight label (.pentagon i) ≥ n
  · obtain ⟨i, hi⟩ := h
    let r : Fin 5 := 2 - i
    refine ⟨r, Or.inl ?_⟩
    have eq := weight_rotated label r (.pentagon i)
    change weight (rotate r ∘ label) (.pentagon (i + r)) = _ at eq
    have hr : i + r = 2 := by dsimp [r]; abel
    rw [hr] at eq
    rwa [eq]
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5))
      (fun i => weight label (.shadow i)) Finset.univ_nonempty
    let r : Fin 5 := 2 - i
    have hr : i + r = 2 := by dsimp [r]; abel
    have shadow (j : Fin 5) : weight (rotate r ∘ label) (.shadow j) =
        weight label (.shadow (j - r)) := by
      have hh := weight_rotated label r (.shadow (j - r))
      change weight (rotate r ∘ label) (.shadow (j - r + r)) = _ at hh
      simpa using hh
    have pent (j : Fin 5) : weight (rotate r ∘ label) (.pentagon j) =
        weight label (.pentagon (j - r)) := by
      have hh := weight_rotated label r (.pentagon (j - r))
      change weight (rotate r ∘ label) (.pentagon (j - r + r)) = _ at hh
      simpa using hh
    have eq : 2 - r = i := by rw [← hr, add_sub_cancel_right]
    refine ⟨r, Or.inr ⟨fun j => ?_, fun j => ?_⟩⟩
    · rw [pent]
      exact lt_of_not_ge (fun hj => h ⟨j - r, hj⟩)
    · rw [shadow, shadow, eq]
      exact hi _ (Finset.mem_univ _)

end Grotzsch
