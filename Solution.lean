module
public import NTP2Resilience.Equivalence

/-!
# NTP₂ and resilience

A failure of resilience gives finite grids of unbounded size for one
formula. Conversely a TP₂ array yields two indiscernible sequences
witnessing a failure of resilience.
-/

open FirstOrder FirstOrder.Language
namespace NTP2Resilience
public section
variable {L : Language.{0,0}}

/-- Theorem 7.2 of *Simplicity and cuts in indiscernible sequences*.
A theory is NTP₂ if and only if it is resilient. -/
theorem ntp2_iff_resilient (T : L.Theory) : ¬ TP₂ T ↔ Resilient T := by
  exact ⟨ResProof.of_ntp₂, ResProof.of_resilient⟩

end
end NTP2Resilience
