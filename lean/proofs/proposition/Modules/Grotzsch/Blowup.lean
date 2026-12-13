import Grotzsch.Graph

namespace Grotzsch

structure Blowup {n : ℕ} (G : SimpleGraph (Fin n)) (label : Fin n → Vertex) : Prop where
  surjective : Function.Surjective label
  adj_iff : ∀ u v, G.Adj u v ↔ adjacent (label u) (label v)

theorem exists_label {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → VegaVertex 2}
    (h : VegaBlowup G true true f) : ∃ label, Blowup G label := by
  classical
  let label (u : Fin n) := (of_allowed (f u) (h.1 u)).choose
  have eq (u : Fin n) : toVega (label u) = f u := (of_allowed (f u) (h.1 u)).choose_spec
  refine ⟨label, ⟨?_, ?_⟩⟩
  · intro v
    obtain ⟨u, hu⟩ := h.2.1 (toVega v) (allowed v)
    exact ⟨u, toVega_injective ((eq u).trans hu)⟩
  · intro u v
    rw [h.2.2, ← eq, ← eq, adj_toVega]

theorem rotate_rotate (r s : Fin 5) (v : Vertex) :
    rotate r (rotate s v) = rotate (s + r) v := by
  cases v <;> simp [rotate, add_assoc]

@[simp] theorem rotate_zero (v : Vertex) : rotate 0 v = v := by
  cases v <;> simp [rotate]

theorem rotate_injective (r : Fin 5) : Function.Injective (rotate r) := by
  intro u v h
  simpa [rotate_rotate] using congrArg (rotate (-r)) h

theorem Blowup.rotated {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (r : Fin 5) : Blowup G (rotate r ∘ label) := by
  constructor
  · intro v
    obtain ⟨u, hu⟩ := h.surjective (rotate (-r) v)
    exact ⟨u, by simp [hu, rotate_rotate]⟩
  · intro u v
    exact (h.adj_iff u v).trans (adj_rotate r _ _).symm

noncomputable def fiber {n : ℕ} (label : Fin n → Vertex) (v : Vertex) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => label u = v)

@[simp] theorem mem_fiber {n : ℕ} {label : Fin n → Vertex} {v : Vertex} {u : Fin n} :
    u ∈ fiber label v ↔ label u = v := by
  classical
  simp [fiber]

theorem fiber_disjoint {n : ℕ} (label : Fin n → Vertex) {v w : Vertex} (h : v ≠ w) :
    Disjoint (fiber label v) (fiber label w) := by
  rw [Finset.disjoint_left]
  intro u hv hw
  exact h ((mem_fiber.mp hv).symm.trans (mem_fiber.mp hw))

theorem fiber_rotated {n : ℕ} (label : Fin n → Vertex) (r : Fin 5) (v : Vertex) :
    fiber (rotate r ∘ label) (rotate r v) = fiber label v := by
  ext u
  simp only [mem_fiber, Function.comp_apply]
  exact (rotate_injective r).eq_iff

noncomputable def weight {n : ℕ} (label : Fin n → Vertex) (v : Vertex) : ℕ :=
  (fiber label v).card

theorem card_classes {n : ℕ} (label : Fin n → Vertex) (V : Finset Vertex) :
    (V.biUnion (fiber label)).card = ∑ v ∈ V, weight label v := by
  classical
  apply Finset.card_biUnion
  intro v _ w _ h
  exact fiber_disjoint label h

theorem degree_classes {n : ℕ} {G : SimpleGraph (Fin n)} {label : Fin n → Vertex}
    (h : Blowup G label) (u : Fin n) (V : Finset Vertex)
    (hV : ∀ v, v ∈ V ↔ adjacent (label u) v) :
    (G.neighborSet u).ncard = ∑ v ∈ V, weight label v := by
  classical
  have eq : G.neighborSet u = ↑(V.biUnion (fiber label)) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, h.adj_iff, Finset.mem_coe, Finset.mem_biUnion, mem_fiber]
    exact ⟨fun hw => ⟨_, (hV _).mpr hw, rfl⟩, fun ⟨_, hv, hw⟩ => hw ▸ (hV _).mp hv⟩
  rw [eq, Set.ncard_coe_finset, card_classes]

end Grotzsch
