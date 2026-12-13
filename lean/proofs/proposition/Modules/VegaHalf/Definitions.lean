import Target

noncomputable def VegaClassSize {n i : ℕ} (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  {u | f u = v}.ncard

def VegaBorderColor {i : ℕ} : VegaVertex i → Option VegaColor
  | .red _ => some .red
  | .blue _ => some .blue
  | .green _ => some .green
  | _ => none

noncomputable def VegaBorderSize {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) : ℕ :=
  {u | VegaBorderColor (f u) = some c}.ncard

noncomputable def VegaDegree {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  {u | VegaAdj dY dR v (f u)}.ncard

noncomputable def VegaSlack {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℚ :=
  (VegaDegree dY dR f v : ℚ) - (n : ℚ) / 3

noncomputable def VegaColorSlack {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i) (c : VegaColor) : ℚ :=
  VegaSlack dY dR f (.cycleX c) + VegaSlack dY dR f (.cycleY c)
