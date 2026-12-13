import Grotzsch.Blowup

namespace Grotzsch

def classes : Finset Vertex :=
  { .pentagon 0, .pentagon 1, .pentagon 2, .pentagon 3, .pentagon 4,
    .shadow 0, .shadow 1, .shadow 2, .shadow 3, .shadow 4, .top }

theorem mem_classes (v : Vertex) : v ∈ classes := by
  cases v with
  | pentagon j | shadow j => fin_cases j <;> decide
  | top => decide

theorem weight_sum {n : ℕ} (label : Fin n → Vertex) :
    (∑ j : Fin 5, weight label (.pentagon j)) +
      (∑ j : Fin 5, weight label (.shadow j)) + weight label .top = n := by
  classical
  have h : classes.biUnion (fiber label) = Finset.univ := by
    ext u
    simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, mem_fiber]
    exact ⟨label u, mem_classes _, rfl⟩
  have hcard := card_classes label classes
  rw [h, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp [classes] at hcard
  omega

private def neighbors : Vertex → Finset Vertex
  | .pentagon j => {.pentagon (j - 1), .pentagon (j + 1), .shadow (j - 1), .shadow (j + 1)}
  | .shadow j => {.pentagon (j - 1), .pentagon (j + 1), .top}
  | .top => {.shadow 0, .shadow 1, .shadow 2, .shadow 3, .shadow 4}

private theorem mem_neighbors (u v : Vertex) : v ∈ neighbors u ↔ adjacent u v := by
  rcases u with j | j | _ <;> rcases v with k | k | _
  all_goals (try fin_cases j) <;> (try fin_cases k) <;> decide

private theorem neighbor_weights {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) (v : Vertex) :
    n < 3 * ∑ w ∈ neighbors v, weight label w := by
  obtain ⟨u, hu⟩ := h.surjective v
  have hsum := degree_classes h u (neighbors v) (by simpa only [hu] using mem_neighbors v)
  simpa only [hsum] using hd u

theorem pentagon_degree {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) (j : Fin 5) :
    n < 3 * (weight label (.pentagon (j - 1)) + weight label (.pentagon (j + 1)) +
      weight label (.shadow (j - 1)) + weight label (.shadow (j + 1))) := by
  have hsum := neighbor_weights h hd (.pentagon j)
  fin_cases j <;> simp (disch := decide) [neighbors, Finset.sum_insert] at hsum ⊢ <;> omega

theorem shadow_degree {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) (j : Fin 5) :
    n < 3 * (weight label (.pentagon (j - 1)) + weight label (.pentagon (j + 1)) + weight label .top) := by
  have hsum := neighbor_weights h hd (.shadow j)
  fin_cases j <;> simp (disch := decide) [neighbors, Finset.sum_insert] at hsum ⊢ <;> omega

theorem top_degree {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (hd : OneThirdMinimumDegree G) :
    n < 3 * ∑ j : Fin 5, weight label (.shadow j) := by
  have hsum := neighbor_weights h hd .top
  rw [Fin.sum_univ_five]
  simp [neighbors] at hsum
  omega

end Grotzsch
