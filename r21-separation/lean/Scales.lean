import Reduction

open Filter
namespace R21

/-- One threshold works simultaneously for all lengths from seventeen on.
The coefficient is arbitrary at any specified exponent below one quarter. -/
theorem scales (s : ℝ) (hs : s < 1/4) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 17 ≤ k →
      Real.exp (A * (Real.log N)^s) * (r 3 N : ℝ) < (r k N : ℝ) := by
  let d := max s (1/5 : ℝ)
  have hd : d < 1/4 := max_lt hs (by norm_num)
  obtain ⟨t,hdt,ht⟩ := exists_between hd
  obtain ⟨c,hc,upper⟩ := R3.CheckedQuarter.all_subquarter t ht
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => Real.log n ^ (t-d)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hdt)).comp hl
  filter_upwards [FixedLength.rankin_real,upper,hl.eventually (eventually_ge_atTop 1),
    hy.eventually (eventually_gt_atTop ((79+A)/c)),eventually_gt_atTop (0:ℕ)]
    with N lower h3 logN y pos
  have logpos : 0 < Real.log N := by linarith
  have beat : (79+A) * (Real.log N)^d < c * (Real.log N)^t := by
    have hh : 79+A < c * (Real.log N)^(t-d) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hc).mp y
    have h := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos logpos d)
    rwa [mul_assoc c, ← Real.rpow_add logpos, sub_add_cancel] at h
  let W := 79 * Real.log N ^ (1/5:ℝ)
  let B := A * Real.log N ^ s
  have exponent : W + B < c * Real.log N ^ t := by
    have sm := Real.rpow_le_rpow_of_exponent_le logN (show s ≤ d from le_max_left _ _)
    have fm := Real.rpow_le_rpow_of_exponent_le logN (show (1/5:ℝ) ≤ d from le_max_right _ _)
    unfold W B
    exact lt_of_le_of_lt (by nlinarith [mul_le_mul_of_nonneg_left sm hA.le]) beat
  have decay : Real.exp (W + B + -c * (Real.log N)^t) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have h3' : (RankinK17Ghost16.r 3 N : ℝ) ≤ (N:ℝ) * Real.exp (-c * Real.log N ^ t) :=
    le_trans (by exact_mod_cast FixedLength.boolean_three_le N) h3
  intro k hk
  unfold r
  rw [Extremum.eq_max (k:=3) (by decide), Extremum.eq_max (k:=k) (by omega)]
  refine lt_of_lt_of_le ?_ (show (RankinK17Ghost16.r 17 N : ℝ) ≤ _ from
    by exact_mod_cast FixedLength.length_mono k N hk)
  apply (mul_lt_mul_iff_of_pos_left (Real.exp_pos W)).mp
  calc
    _ ≤ Real.exp W * (Real.exp B * ((N:ℝ) * Real.exp (-c * Real.log N ^ t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3' (Real.exp_pos B).le)
        (Real.exp_pos _).le
    _ = (N:ℝ) * Real.exp (W + B + -c * Real.log N ^ t) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ < (N:ℝ) * 1 := mul_lt_mul_of_pos_left decay (by exact_mod_cast pos)
    _ ≤ _ := by rw [mul_one]; exact lower

end R21
#print axioms R21.scales

