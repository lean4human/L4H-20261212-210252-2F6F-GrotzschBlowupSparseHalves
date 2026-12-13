import Target
import VegaHalf.Sampling

namespace Grotzsch

noncomputable def neighborsIn {V : Type*} (G : SimpleGraph V) (B : Finset V) (u : V) : Finset V := by
  classical
  exact B.filter (G.Adj u)

@[simp] theorem mem_neighborsIn {V : Type*} {G : SimpleGraph V} {B : Finset V} {u v : V} :
    v ∈ neighborsIn G B u ↔ v ∈ B ∧ G.Adj u v := by
  classical
  simp [neighborsIn]

private theorem edgeCount_union_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (d : ℕ)
    (ha : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hd : ∀ u ∈ A, (neighborsIn G B u).card ≤ d) :
    VegaHalf.edgeCount G (A ∪ B) ≤ A.card * d := by
  classical
  let pairs := A.sigma (neighborsIn G B)
  let edge (p : Σ _ : V, V) : Sym2 V := s(p.1, p.2)
  have subset : (G.edgeFinset.filter fun e => e.toFinset ⊆ A ∪ B) ⊆ pairs.image edge := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Finset.mem_filter, G.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      rintro ⟨huv, hu, hv⟩
      rcases Finset.mem_union.mp hu with hu | hu
      · have hv := (Finset.mem_union.mp hv).resolve_left (fun hv => ha u hu v hv huv)
        exact Finset.mem_image.mpr ⟨⟨u, v⟩, Finset.mem_sigma.mpr
          ⟨hu, mem_neighborsIn.mpr ⟨hv, huv⟩⟩, rfl⟩
      · have hv := (Finset.mem_union.mp hv).resolve_right (fun hv => hb u hu v hv huv)
        exact Finset.mem_image.mpr ⟨⟨v, u⟩, Finset.mem_sigma.mpr
          ⟨hv, mem_neighborsIn.mpr ⟨hu, huv.symm⟩⟩, Sym2.eq_swap⟩
  unfold VegaHalf.edgeCount
  calc
    _ ≤ (pairs.image edge).card := Finset.card_le_card subset
    _ ≤ pairs.card := Finset.card_image_le
    _ = ∑ u ∈ A, (neighborsIn G B u).card := Finset.card_sigma _ _
    _ ≤ ∑ _u ∈ A, d := Finset.sum_le_sum hd
    _ = _ := by simp

theorem half_of_indep_pair {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (m d : ℕ)
    (hcard : A.card = m) (hdisj : Disjoint A B) (hhalf : m + B.card = n / 2)
    (ha : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hd : ∀ u ∈ A, (neighborsIn G B u).card ≤ d)
    (hbound : 50 * (m * d) ≤ n ^ 2) : HasSparseHalf G := by
  classical
  refine ⟨A ∪ B, by rw [Finset.card_union_of_disjoint hdisj, hcard, hhalf], ?_⟩
  rw [← VegaHalf.edgeCount_induce]
  have := edgeCount_union_le G A B d ha hb hd
  rw [hcard] at this
  exact (Nat.mul_le_mul_left 50 this).trans hbound

end Grotzsch
