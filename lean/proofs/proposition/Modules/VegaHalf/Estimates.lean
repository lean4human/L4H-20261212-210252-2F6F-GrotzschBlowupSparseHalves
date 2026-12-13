import Mathlib

namespace VegaHalf

theorem ordered_products {a b c d : ℚ} (hx : c ≤ a) (hy : b ≤ d) :
    8 * (a * b + c * d) ≤ ((a + b) + (c + d)) ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
    sq_nonneg (a + c - (b + d))]

theorem products (a b c d : ℚ) :
    8 * (a * b + c * d) ≤ ((a + b) + (c + d)) ^ 2 + ((a + b) - (c + d)) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)]

theorem sq_le_sq {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (ha.trans hab))]

theorem scaled_bound {e E c m s : ℚ} (hc : 0 < c) (hm : 0 ≤ m) (hmc : m ≤ c)
    (hscale : e * c ^ 2 ≤ E * m ^ 2) (hE : 8 * E ≤ c ^ 2 + s ^ 2) :
    8 * e ≤ m ^ 2 + s ^ 2 := by
  apply (le_of_mul_le_mul_right · (pow_pos hc 2))
  have hsq := sq_le_sq hm hmc
  calc
    (8 * e) * c ^ 2 = 8 * (e * c ^ 2) := by ring
    _ ≤ 8 * (E * m ^ 2) := mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ = (8 * E) * m ^ 2 := by ring
    _ ≤ (c ^ 2 + s ^ 2) * m ^ 2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
    _ = m ^ 2 * c ^ 2 + s ^ 2 * m ^ 2 := by ring
    _ ≤ m ^ 2 * c ^ 2 + s ^ 2 * c ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg s)) (m ^ 2 * c ^ 2)
    _ = (m ^ 2 + s ^ 2) * c ^ 2 := by ring

theorem final_bound {e w s n : ℚ} (he : 8 * e ≤ w ^ 2 + s ^ 2)
    (hw : 0 ≤ w) (hs : 0 ≤ s)
    (h : (w ≤ 2 * n / 5 ∧ s = 0) ∨ (w ≤ 19 * n / 48 ∧ s ≤ n / 18)) :
    50 * e ≤ n ^ 2 := by
  rcases h with ⟨hw', rfl⟩ | ⟨hw', hs'⟩
  · nlinarith [sq_le_sq hw hw']
  · nlinarith [sq_le_sq hw hw', sq_le_sq hs hs', sq_nonneg n]

end VegaHalf
