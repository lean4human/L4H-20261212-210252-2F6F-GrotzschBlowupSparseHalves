import Target

namespace Grotzsch

inductive Vertex where
  | pentagon : Fin 5 → Vertex
  | shadow : Fin 5 → Vertex
  | top : Vertex
  deriving DecidableEq

def near (j k : Fin 5) : Prop := k = j + 1 ∨ j = k + 1

def adjacent : Vertex → Vertex → Prop
  | .pentagon j, .pentagon k | .pentagon j, .shadow k | .shadow j, .pentagon k => near j k
  | .shadow _, .top | .top, .shadow _ => True
  | _, _ => False

instance (u v : Vertex) : Decidable (adjacent u v) := by
  cases u <;> cases v <;> unfold adjacent near <;> infer_instance

def pentagonClass (j : Fin 5) : VegaVertex 2 :=
  match j.val with
  | 0 => .cycleX .red
  | 1 => .cycleY .blue
  | 2 => .cycleX .green
  | 3 => .green 0
  | _ => .red 1

def shadowClass (j : Fin 5) : VegaVertex 2 :=
  match j.val with
  | 0 => .blue 1
  | 1 => .apexX
  | 2 => .blue 0
  | 3 => .cycleY .red
  | _ => .cycleY .green

def toVega : Vertex → VegaVertex 2
  | .pentagon j => pentagonClass j
  | .shadow j => shadowClass j
  | .top => .cycleX .blue

theorem allowed (v : Vertex) : VegaAllowed true true (toVega v) := by
  cases v with
  | pentagon j => fin_cases j <;> norm_num [toVega, pentagonClass, shadowClass, VegaAllowed]
  | shadow j => fin_cases j <;> norm_num [toVega, pentagonClass, shadowClass, VegaAllowed]
  | top => trivial

theorem toVega_injective : Function.Injective toVega := by
  rintro (j | j | _) (k | k | _) h <;>
    first | (fin_cases j <;> fin_cases k <;> (first | rfl | contradiction))
          | (fin_cases j <;> contradiction)
          | (fin_cases k <;> contradiction)
          | rfl

theorem of_allowed (v : VegaVertex 2) (h : VegaAllowed true true v) : ∃ w, toVega w = v := by
  cases v with
  | red j =>
    fin_cases j
    · simp [VegaAllowed] at h
    · exact ⟨.pentagon 4, rfl⟩
  | blue j =>
    fin_cases j
    · exact ⟨.shadow 2, rfl⟩
    · exact ⟨.shadow 0, rfl⟩
  | green j =>
    fin_cases j
    exact ⟨.pentagon 3, rfl⟩
  | cycleX c =>
    cases c
    · exact ⟨.pentagon 0, rfl⟩
    · exact ⟨.top, rfl⟩
    · exact ⟨.pentagon 2, rfl⟩
  | cycleY c =>
    cases c
    · exact ⟨.shadow 3, rfl⟩
    · exact ⟨.pentagon 1, rfl⟩
    · exact ⟨.shadow 4, rfl⟩
  | apexX => exact ⟨.shadow 1, rfl⟩
  | apexY => simp [VegaAllowed] at h

theorem adj_toVega (u v : Vertex) :
    VegaAdj true true (toVega u) (toVega v) ↔ adjacent u v := by
  rw [VegaAdj, and_iff_right (allowed u), and_iff_right (allowed v)]
  rcases u with j | j | _ <;> rcases v with k | k | _
  all_goals
    (try fin_cases j) <;> (try fin_cases k) <;>
      norm_num [VegaForward, toVega, pentagonClass, shadowClass, adjacent, near, Fin.add_def]


def rotate (r : Fin 5) : Vertex → Vertex
  | .pentagon j => .pentagon (j + r)
  | .shadow j => .shadow (j + r)
  | .top => .top

theorem adj_rotate (r : Fin 5) (u v : Vertex) : adjacent (rotate r u) (rotate r v) ↔ adjacent u v := by
  have near_rotate (j k : Fin 5) : near (j + r) (k + r) ↔ near j k := by
    simp only [near]
    rw [add_right_comm j r 1, add_right_comm k r 1, add_left_inj, add_left_inj]
  cases u <;> cases v <;> first | apply near_rotate | rfl

end Grotzsch
