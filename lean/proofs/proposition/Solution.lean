import Target
import Grotzsch.LargePentagon
import Grotzsch.SmallPentagon

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i _ dY dR f h hd hi hy hr
  subst i
  subst dY
  subst dR
  obtain ⟨label, hl⟩ := Grotzsch.exists_label h
  obtain ⟨r, casesPivot⟩ := Grotzsch.pentagon_or_minimal_shadow label
  by_contra noHalf
  rcases casesPivot with large | ⟨small, least⟩
  · exact noHalf (Grotzsch.large_pentagon (hl.rotated r) hd noHalf large)
  · exact noHalf (Grotzsch.small_pentagon (hl.rotated r) hd noHalf small least)
