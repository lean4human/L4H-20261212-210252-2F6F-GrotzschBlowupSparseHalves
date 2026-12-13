import Grotzsch.Weights

namespace Grotzsch

def sideClasses : Bool → Finset Vertex
  | false => {.pentagon 0, .top, .pentagon 2}
  | true => {.shadow 3, .pentagon 1, .shadow 4, .shadow 1}

def borderClasses : Fin 3 → Finset Vertex
  | 0 => {.pentagon 4}
  | 1 => {.shadow 0, .shadow 2}
  | _ => {.pentagon 3}

def borderSide : Bool → Finset Vertex
  | false => {.pentagon 4, .shadow 2}
  | true => {.pentagon 3, .shadow 0}

def cycleClass : Bool → Fin 3 → Vertex
  | false, 0 => .pentagon 0
  | false, 1 => .top
  | false, _ => .pentagon 2
  | true, 0 => .shadow 3
  | true, 1 => .pentagon 1
  | true, _ => .shadow 4

theorem sides_partition (v : Vertex) :
    v ∈ sideClasses false ∨ v ∈ sideClasses true ∨ v ∈ borderSide false ∨ v ∈ borderSide true := by
  cases v with
  | pentagon j | shadow j => fin_cases j <;> decide
  | top => decide

theorem sides_disjoint (b : Bool) :
    Disjoint (sideClasses b) (sideClasses (!b) ∪ (borderSide false ∪ borderSide true)) := by
  cases b <;> decide

theorem border_sides_disjoint : Disjoint (borderSide false) (borderSide true) := by decide

theorem border_side_color (b : Bool) (v : Vertex) (hv : v ∈ borderSide b) :
    ∃ c, v ∈ borderClasses c := by
  cases b <;> cases v with
  | pentagon j | shadow j =>
    fin_cases j <;>
      first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
        exact False.elim ((by decide : ¬ _ ∈ borderSide _) hv)
  | top => exact False.elim ((by decide : ¬ Vertex.top ∈ borderSide _) hv)

theorem side_independent (b : Bool) (u v : Vertex)
    (hu : u ∈ sideClasses b) (hv : v ∈ sideClasses b) : ¬ adjacent u v := by
  revert hu hv
  cases b <;> rcases u with j | j | _ <;> rcases v with k | k | _
  all_goals (try fin_cases j) <;> (try fin_cases k) <;> decide

theorem border_side_independent (b : Bool) (u v : Vertex)
    (hu : u ∈ borderSide b) (hv : v ∈ borderSide b) : ¬ adjacent u v := by
  revert hu hv
  cases b <;> rcases u with j | j | _ <;> rcases v with k | k | _
  all_goals (try fin_cases j) <;> (try fin_cases k) <;> decide

theorem cycle_mem_side (b : Bool) (c : Fin 3) : cycleClass b c ∈ sideClasses b := by
  cases b <;> fin_cases c <;> decide

theorem adj_from_border (b : Bool) (c : Fin 3) (u v : Vertex)
    (hu : u ∈ borderClasses c) (hv : v ∈ sideClasses b) :
    adjacent u v ↔ v = cycleClass b c := by
  revert hu hv
  cases b <;> fin_cases c <;> rcases u with j | j | _ <;> rcases v with k | k | _
  all_goals (try fin_cases j) <;> (try fin_cases k) <;> decide

theorem adj_from_cycle (b : Bool) (c : Fin 3) (v : Vertex) :
    adjacent (cycleClass (!b) c) v ↔
      (v ∈ sideClasses b ∧ v ≠ cycleClass b c) ∨ v ∈ borderClasses c := by
  cases b <;> fin_cases c <;> rcases v with k | k | _
  all_goals (try fin_cases k) <;> decide

theorem side_border_disjoint (b : Bool) (c : Fin 3) :
    Disjoint (sideClasses b) (borderClasses c) := by
  cases b <;> fin_cases c <;> decide

end Grotzsch
