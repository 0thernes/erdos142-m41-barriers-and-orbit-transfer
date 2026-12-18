import Separation
import Extremum

/-! The premise H2 from open-math-agents at bbb6516520f25cab040f7d79443838f3ec29202c.
Only its mathematical statement is needed. No reduction or oracle is imported. -/

open Filter
namespace R21

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ c * (r 3 N : ℝ)

theorem separation (k : ℕ) (hk : 17 ≤ k) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * (r 3 N : ℝ) < (r k N : ℝ) := by
  filter_upwards [FixedLength.escape_all k hk C hC] with N h
  unfold r
  rw [Extremum.eq_max (k:=3) (by decide), Extremum.eq_max (k:=k) (by omega)]
  exact h

theorem not_H2 : ¬ H2 := by
  intro h
  obtain ⟨c,hc,bd⟩ := h 17 (by decide)
  obtain ⟨N,le,lt⟩ := (bd.and (separation 17 (by decide) c hc)).exists
  exact (not_lt_of_ge le) lt

end R21
#print R21.H2
#print axioms R21.not_H2
#print axioms R21.separation
#print axioms Extremum.eq_max
#print axioms R3.CheckedQuarter.all_subquarter
#print axioms RankinK17Ghost16.rankin17_asymptotic

