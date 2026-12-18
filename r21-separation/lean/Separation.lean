import R3.CheckedQuarter
import RankinK17Ghost16

/-! A fixed-length witness against eventual domination by the three-term extremum.
The progression-free extremum is RankinK17Ghost16.r on [0,N).
No statement from the reduction tree is imported. -/

open Filter
open RankinK17Ghost16
namespace FixedLength

/-- The Boolean extremizer embeds in Mathlib's interval formulation. -/
theorem count_filter (A : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter (fun i => A i = true)).card = countAt id A N := by
  induction N with
  | zero => simp [countAt]
  | succ n ih =>
    have h : n ∉ (Finset.range n).filter (fun i => A i = true) := by simp
    rw [Finset.range_add_one, Finset.filter_insert, countAt]
    simp only [id_eq]
    split
    · rw [Finset.card_insert_of_notMem h, ih]
    · simpa using ih

theorem boolean_three_le (N : ℕ) : r 3 N ≤ rothNumberNat N := by
  obtain ⟨A,hA,he⟩ := (opt (show 0 < 3 by decide) N).1
  let S := (Finset.range N).filter (fun i => A i = true)
  have mem : ∀ i, i ∈ S ↔ i < N ∧ A i = true := by intro i; simp [S]
  have step (x y z : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (lt : x < y) (eq : x + z = y + y) : False := by
    apply hA x (y-x) (by omega)
    intro i hi
    apply (mem _).mp
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · simpa using hx
    · rwa [one_mul, show x + (y-x) = y by omega]
    · rwa [show x + 2*(y-x) = z by omega]
  have good : ThreeAPFree (S : Set ℕ) := by
    intro x hx y hy z hz heq
    rcases lt_trichotomy x y with h|h|h
    · exact (step x y z hx hy hz h heq).elim
    · exact h
    · exact (step z y x hz hy hx (by omega) (by omega)).elim
  exact ThreeAPFree.le_rothNumberNat S good (fun i h => ((mem i).mp h).1)
    ((count_filter A N).trans he)

/-- Adjacent integer fifth-root scales cover every sufficiently large length. -/
theorem interval {N : ℕ} (h : 2^(7^5:ℕ) ≤ N) :
    ∃ u : ℕ, 7 ≤ u ∧ 2^(u^5) ≤ N ∧ N ≤ 2^((u+1)^5) := by
  have ex : ∃ a : ℕ, N < 2^(a^5) := by
    refine ⟨N+1, lt_of_le_of_lt ?_ Nat.lt_two_pow_self⟩
    exact Nat.le_trans (Nat.le_succ N) (Nat.le_self_pow (by decide) _)
  let b := Nat.find ex
  have hb : N < 2^(b^5) := Nat.find_spec ex
  have gt : 7 < b := by
    by_contra! hle
    exact (not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_left hle 5)) h)) hb
  clear h
  refine ⟨b-1,by omega,?_,?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min ex (show b-1 < b by omega))
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
    exact hb.le

/-- Rankin at 17, expressed in natural logarithms at every large N. -/
theorem rankin_real :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ≤
      Real.exp (79 * (Real.log N) ^ (1/5:ℝ)) * (r 17 N : ℝ) := by
  filter_upwards [eventually_ge_atTop (2^(7^5:ℕ) : ℕ)] with N hN
  obtain ⟨u,hu,lo,hi⟩ := interval hN
  have bound := rankin17_asymptotic hu lo hi
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have lg : (u:ℝ)^5 * Real.log 2 ≤ Real.log N := by
    have low : (2:ℝ)^(u^5) ≤ N := by exact_mod_cast lo
    have hlog := Real.log_le_log (by positivity) low
    rw [Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  have coef : Real.log 2 ^ 5 ≤ Real.log 2 := by
    simpa using (pow_le_pow_of_le_one htwo.le hle (by decide : 1 ≤ 5))
  have scaled : (u:ℝ) * Real.log 2 ≤ Real.log N ^ (1/5:ℝ) := by
    have pow : ((u:ℝ) * Real.log 2)^5 ≤ Real.log N := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left coef (by positivity)).trans lg
    have step := Real.rpow_le_rpow (by positivity) pow (by norm_num : (0:ℝ) ≤ 1/5)
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(5:ℕ):ℝ)*(1/5)=1 by norm_num,
      Real.rpow_one] at step
    exact step
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have cost : (2:ℝ)^(49*u+30) ≤ Real.exp (79 * (Real.log N) ^ (1/5:ℝ)) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hu' htwo.le]
  have hr : (N:ℝ) ≤ (2:ℝ)^(49*u+30) * (r 17 N : ℝ) := by exact_mod_cast bound
  exact hr.trans (mul_le_mul_of_nonneg_right cost (by positivity))

/-- Every fixed factor eventually fails at length 17, with a real constant
and the ordinary atTop filter on natural interval lengths. -/
theorem escape (C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * (r 3 N : ℝ) < (r 17 N : ℝ) := by
  obtain ⟨c,hc,upper⟩ :=
    R3.CheckedQuarter.all_subquarter (6/25) (by norm_num)
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => Real.log n ^ (1/25 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/25)).comp hl
  filter_upwards [rankin_real, upper, hl.eventually (eventually_ge_atTop 1),
    hy.eventually (eventually_gt_atTop ((79+C)/c)), eventually_gt_atTop (0:ℕ)]
    with N lower h3 logN y pos
  let X := Real.log N ^ (1/5:ℝ)
  let Y := Real.log N ^ (1/25:ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow logN (by norm_num)
  have hY : 79+C < c*Y := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp y
  have hsplit : Real.log N ^ (6/25:ℝ) = X * Y := by
    unfold X Y
    rw [← Real.rpow_add (by linarith : 0 < Real.log N)]
    norm_num
  have expneg : 79*X + -c*(Real.log N ^ (6/25:ℝ)) < -C := by
    rw [hsplit]
    nlinarith [mul_lt_mul_of_pos_right hY (by linarith : 0 < X),
      mul_le_mul_of_nonneg_left hX hC.le]
  have scale : C * Real.exp (79*X + -c*(Real.log N ^ (6/25:ℝ))) < 1 := by
    rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith [Real.log_le_sub_one_of_pos hC]
  have h3' : (r 3 N : ℝ) ≤ (N:ℝ) * Real.exp (-c * Real.log N ^ (6/25:ℝ)) :=
    le_trans (by exact_mod_cast boolean_three_le N) h3
  apply (mul_lt_mul_iff_of_pos_left (Real.exp_pos (79*X))).mp
  calc
    _ ≤ Real.exp (79 * X) * (C * ((N:ℝ) * Real.exp (-c * Real.log N ^ (6/25:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3' hC.le) (Real.exp_pos _).le
    _ = (N:ℝ) * (C * Real.exp (79 * X + -c * Real.log N ^ (6/25:ℝ))) := by
      rw [Real.exp_add]
      ring
    _ < (N:ℝ) * 1 := mul_lt_mul_of_pos_left scale (by exact_mod_cast pos)
    _ ≤ _ := by rw [mul_one]; exact lower

theorem length_mono (k N : ℕ) (hk : 17 ≤ k) : r 17 N ≤ r k N := by
  obtain ⟨A,hA,ha⟩ := (opt (show 0 < 17 by decide) N).1
  rw [← ha]
  apply (opt (show 0 < k by omega) N).2
  intro a d hd all
  exact hA a d hd (fun i hi => all i (hi.trans_le hk))

theorem escape_all (k : ℕ) (hk : 17 ≤ k) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * (r 3 N : ℝ) < (r k N : ℝ) := by
  filter_upwards [escape C hC] with N h
  exact h.trans_le (by exact_mod_cast length_mono k N hk)

def H2 (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (f k N : ℝ) ≤ c * (f 3 N : ℝ)

theorem refute : ¬ H2 r := by
  intro h
  obtain ⟨c,hc,bd⟩ := h 17 (by decide)
  obtain ⟨N,le,lt⟩ := (bd.and (escape c hc)).exists
  exact (not_lt_of_ge le) lt

end FixedLength

#print axioms FixedLength.boolean_three_le
#print axioms FixedLength.rankin_real
#print axioms FixedLength.escape_all
#print axioms FixedLength.refute
