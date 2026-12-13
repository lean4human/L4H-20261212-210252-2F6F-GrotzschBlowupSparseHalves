import Grotzsch.SmallBorders
import VegaHalf.Completion

namespace Grotzsch

theorem as_vega {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) : VegaBlowup G true true (toVega ∘ label) := by
  refine ⟨fun u => allowed (label u), ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw⟩ := of_allowed v hv
    obtain ⟨u, hu⟩ := h.surjective w
    exact ⟨u, by simp [hu, hw]⟩
  · intro u v
    exact (h.adj_iff u v).trans (adj_toVega _ _).symm

theorem vega_class_size {n : ℕ} (label : Fin n → Vertex) (v : Vertex) :
    VegaClassSize (toVega ∘ label) (toVega v) = weight label v := by
  rw [VegaClassSize, weight]
  have eq : {u | (toVega ∘ label) u = toVega v} = (fiber label v : Set (Fin n)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Finset.mem_coe, mem_fiber]
    exact toVega_injective.eq_iff
  rw [eq, Set.ncard_coe_finset]

theorem vega_border_size {n : ℕ} (label : Fin n → Vertex) (c : Fin 3) :
    VegaBorderSize (toVega ∘ label) (![VegaColor.red, .blue, .green] c) =
      (vertices label (borderClasses c)).card := by
  rw [VegaBorderSize]
  have eq : {u | VegaBorderColor ((toVega ∘ label) u) = some (![VegaColor.red, .blue, .green] c)}
      = (vertices label (borderClasses c) : Set (Fin n)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Finset.mem_coe, mem_vertices]
    generalize label u = v
    fin_cases c <;> rcases v with j | j | _
    all_goals
      (try fin_cases j) <;>
        norm_num [borderClasses, toVega, pentagonClass, shadowClass, VegaBorderColor]
  rw [eq, Set.ncard_coe_finset]

theorem color_slack_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) (c : VegaColor) :
    0 ≤ VegaColorSlack true true (toVega ∘ label) c := by
  have hv := as_vega h
  have hx := VegaHalf.degree_ge (v := .cycleX c) hv hd trivial
  have hy := VegaHalf.degree_ge (v := .cycleY c) hv hd trivial
  unfold VegaColorSlack VegaSlack
  linarith

theorem sum_slack {n : ℕ} (label : Fin n → Vertex) :
    VegaColorSlack true true (toVega ∘ label) .red +
    VegaColorSlack true true (toVega ∘ label) .blue +
    VegaColorSlack true true (toVega ∘ label) .green = weight label (.shadow 1) := by
  have hs := VegaHalf.centers (fun u => allowed (label u))
  have hx := vega_class_size label (.shadow 1)
  change VegaClassSize (toVega ∘ label) .apexX = _ at hx
  have hy : VegaClassSize (toVega ∘ label) .apexY = 0 := by
    rw [VegaClassSize, Set.ncard_eq_zero]
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hu
    have hv : VegaAllowed true true ((toVega ∘ label) u) := allowed (label u)
    rw [hu] at hv
    simp [VegaAllowed] at hv
  change _ = (VegaClassSize (toVega ∘ label) .apexX : ℚ) +
    VegaClassSize (toVega ∘ label) .apexY at hs
  rw [hx, hy, Nat.cast_zero, add_zero] at hs
  exact hs

theorem complete_border {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) {t j k : VegaColor}
    (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k)
    (criteria :
      let f := toVega ∘ label
      let s := VegaColorSlack true true f j + VegaColorSlack true true f k
      (s ≤ (n : ℚ) / 15 ∧ (n : ℚ) / 10 ≤ VegaBorderSize f t ∧
        VegaClassSize f (.cycleX k) ≤ VegaClassSize f (.cycleX j) ∧
        VegaClassSize f (.cycleY k) ≤ VegaClassSize f (.cycleY j)) ∨
      (s ≤ (n : ℚ) / 18 ∧ 5 * (n : ℚ) / 48 ≤ VegaBorderSize f t)) : HasSparseHalf G := by
  obtain ⟨S, hS, _, he⟩ := VegaHalf.complete (le_refl 2) (as_vega h) hd htj htk hjk criteria
  exact ⟨S, hS, he⟩

theorem small_center {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G)
    (hc : 18 * weight label (.shadow 1) ≤ n) : HasSparseHalf G := by
  let f := toVega ∘ label
  have hs := sum_slack label
  have hc' : (weight label (.shadow 1) : ℚ) ≤ (n : ℚ) / 18 := by
    have hh : 18 * (weight label (.shadow 1) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hc
    linarith
  by_cases hr : 5 * n ≤ 48 * VegaBorderSize f .red
  · have hr' : 5 * (n : ℚ) ≤ 48 * (VegaBorderSize f .red : ℚ) := by exact_mod_cast hr
    exact complete_border h hd (t := .red) (j := .blue) (k := .green)
      (by decide) (by decide) (by decide)
      (Or.inr ⟨by linarith only [hs, hc', color_slack_nonneg h hd .red], by linarith⟩)
  by_cases hb : 5 * n ≤ 48 * VegaBorderSize f .blue
  · have hb' : 5 * (n : ℚ) ≤ 48 * (VegaBorderSize f .blue : ℚ) := by exact_mod_cast hb
    exact complete_border h hd (t := .blue) (j := .red) (k := .green)
      (by decide) (by decide) (by decide)
      (Or.inr ⟨by linarith only [hs, hc', color_slack_nonneg h hd .blue], by linarith⟩)
  by_cases hg : 5 * n ≤ 48 * VegaBorderSize f .green
  · have hg' : 5 * (n : ℚ) ≤ 48 * (VegaBorderSize f .green : ℚ) := by exact_mod_cast hg
    exact complete_border h hd (t := .green) (j := .red) (k := .blue)
      (by decide) (by decide) (by decide)
      (Or.inr ⟨by linarith only [hs, hc', color_slack_nonneg h hd .green], by linarith⟩)
  apply small_borders h hd
  intro c
  rw [← vega_border_size label c]
  fin_cases c
  · exact le_of_lt (not_le.mp hr)
  · exact le_of_lt (not_le.mp hb)
  · exact le_of_lt (not_le.mp hg)

end Grotzsch
