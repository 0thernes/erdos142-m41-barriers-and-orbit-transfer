/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Modified excerpt. Four definitions retained verbatim. Imports restricted
-- to Mathlib modules used here. The compatibility proof is new.
-- Source google-deepmind/formal-conjectures at f606af160664c5a10952e9a957b100a1cd45bbeb
-- FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import RankinK17Ghost16

variable {α : Type*} [AddCommMonoid α]

def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

noncomputable def Set.IsAPOfLengthFree.maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}

namespace Extremum
open RankinK17Ghost16

def sites (N : ℕ) (A : ℕ → Bool) : Finset ℕ :=
  ((Finset.range N).filter fun i => A i = true).image (fun x => x+1)

theorem site {x N : ℕ} {A : ℕ → Bool} :
    x ∈ sites N A ↔ 0 < x ∧ x ≤ N ∧ A (x-1) = true := by
  simp only [sites, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha⟩,rfl⟩
    exact ⟨by omega,by omega,by simpa using ha⟩
  · rintro ⟨a,b,c⟩
    exact ⟨x-1,⟨by omega,c⟩,by omega⟩

theorem sites_card (N : ℕ) (A : ℕ → Bool) : (sites N A).card = countAt id A N := by
  unfold sites
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun x : ℕ => x+1)
    from fun x y h => Nat.add_right_cancel h)]
  induction N with
  | zero => simp [countAt]
  | succ n ih =>
    have h : n ∉ (Finset.range n).filter (fun i => A i = true) := by simp
    rw [Finset.range_add_one, Finset.filter_insert, countAt]
    simp only [id_eq]
    split
    · rw [Finset.card_insert_of_notMem h, ih]
    · simpa using ih

theorem recover {S : Finset ℕ} {N : ℕ} (hs : S ⊆ Finset.Icc 1 N) :
    sites N (fun i => decide (i+1 ∈ S)) = S := by
  ext x
  rw [site]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a,_,h⟩
    rwa [Nat.sub_add_cancel a] at h
  · intro h
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (hs h)
    exact ⟨lo,hi,by rwa [Nat.sub_add_cancel lo]⟩

theorem free_iff {k N : ℕ} (hk : 2 ≤ k) (A : ℕ → Bool) :
    free k N A ↔ (sites N A : Set ℕ).IsAPOfLengthFree k := by
  have hgt : (1 : ℕ∞) < k := by exact_mod_cast (show 1 < k from hk)
  constructor
  · rintro h T sub ⟨a,d,card,eq⟩
    by_cases zd : d = 0
    · subst d
      have small : T ⊆ {a} := by
        rw [eq]
        rintro _ ⟨i,_,rfl⟩
        simp
      rw [← card, ENat.card_coe_set_eq]
      simpa using Set.encard_mono small
    · exfalso
      have each (i : ℕ) (hi : i < k) : a+i*d ∈ sites N A := by
        apply sub
        rw [eq]
        exact ⟨i,by exact_mod_cast hi, by simp [smul_eq_mul]⟩
      have ha : 0 < a := by simpa using (site.mp (each 0 (by omega))).1
      apply h (a-1) d (by omega)
      intro i hi
      obtain ⟨_,le,mem⟩ := site.mp (each i hi)
      exact ⟨by omega,by rw [show a-1+i*d = a+i*d-1 by omega]; exact mem⟩
  · intro h a d hd all
    let f := fun i : ℕ => a + i*d + 1
    let T := (Finset.range k).image f
    have inj : Function.Injective f := by
      intro i j he
      exact Nat.eq_of_mul_eq_mul_right hd
        (Nat.add_left_cancel (Nat.add_right_cancel he))
    have card : T.card = k := by
      unfold T
      rw [Finset.card_image_of_injective _ inj, Finset.card_range]
    have sub : (T : Set ℕ) ⊆ (sites N A : Set ℕ) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨lt,mem⟩ := all i (Finset.mem_range.mp hi)
      apply site.mpr
      unfold f
      exact ⟨by omega,by omega,by simpa using mem⟩
    apply (not_le_of_gt hgt)
    apply h _ sub
    refine ⟨a+1,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, card]
    · ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        have := Finset.mem_range.mp hi
        exact ⟨i,by exact_mod_cast this,by simp only [f,smul_eq_mul]; omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by exact_mod_cast hi),
          by simp only [f,smul_eq_mul]; omega⟩

theorem eq_max {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N = r k N := by
  have optimal := opt (show 0 < k by omega) N
  unfold Set.IsAPOfLengthFree.maxCard
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨A,ha,eq⟩ := optimal.1
    refine ⟨sites N A,?_,(free_iff hk A).mp ha,(sites_card N A).trans eq⟩
    intro i h
    have e := site.mp h
    exact Finset.mem_Icc.mpr ⟨e.1,e.2.1⟩
  · rintro x ⟨S,hs,hfree,rfl⟩
    let A := fun i : ℕ => decide (i+1 ∈ S)
    have e : sites N A = S := recover hs
    rw [← e,sites_card]
    exact optimal.2 A ((free_iff hk A).mpr (by rwa [e]))

end Extremum
#print axioms Extremum.eq_max
