-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-! # The eight classes under conjugation by the alternating group

Label the classes by fixed counts for a permutation and its square.
Only the five-cycles need a further test, the sign of the ordering
of the orbit of zero. The classification is checked on the group
itself, including a conjugator to the chosen representative.
-/

@[expose] public section
namespace IcoWreath.Classes
open Equiv.Perm

def rep : Fin 8 → S5 := ![1, dbl, cyc3, cyc5, cyc5 ^ 2, tr2, cyc4, cyc32]

def label (g : S5) : Fin 8 :=
  match fixCount g with
  | 5 => 0
  | 1 => if fixCount (g*g) = 5 then 1 else 6
  | 2 => 2
  | 3 => 5
  | _ => if fixCount (g*g) = 2 then 7 else
    if (∏ ij ∈ finPairsLT 5, if (g ^ ij.1.val) 0 ≤ (g ^ ij.2.val) 0 then (-1 : ℤ) else 1) = 1
    then 3 else 4

def weight : Fin 8 → ℕ := ![1,15,20,12,12,10,30,20]
def flipped : Fin 8 → Fin 8 := ![0,1,2,4,3,5,6,7]
def squared : Fin 8 → Fin 8 := ![0,0,2,4,3,0,1,2]
def fixed : Fin 8 → ℕ := ![5,1,2,0,0,3,1,0]
def shape : Fin 8 → Multiset ℕ := ![0,{2,2},{3},{5},{5},{2},{4},{3,2}]

set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

theorem label_rep : ∀ i, label (rep i) = i := by decide +kernel

theorem count : ∀ i, (Finset.univ.filter fun g : S5 => label g = i).card = weight i := by
  decide +kernel

theorem label_inv : ∀ g, label g⁻¹ = label g := by decide +kernel

theorem label_sq : ∀ g, label (g ^ 2) = squared (label g) := by decide +kernel

theorem isEven : ∀ g : S5, g ∈ A5 ↔ label g < 5 := by decide +kernel

theorem fix_label : ∀ g, fixCount g = fixed (label g) := by decide +kernel

section
local instance : Fintype S5 := fintypePerm

theorem has_rep : ∀ g, ∃ x : S5, x ∈ A5 ∧ x * rep (label g) * x⁻¹ = g := by
  decide +kernel

theorem label_rep_conj : ∀ i (x : S5),
    label (x * rep i * x⁻¹) = if x ∈ A5 then i else flipped i := by
  decide +kernel

end

theorem label_conj (x g : S5) :
    label (x⁻¹ * g * x) = if x ∈ A5 then label g else flipped (label g) := by
  obtain ⟨y,hy,he⟩ := has_rep g
  have hp : x⁻¹ * y ∈ A5 ↔ x ∈ A5 := by
    rw [A5.mul_mem_cancel_right hy, inv_mem_iff]
  have hx : x⁻¹ * g * x = (x⁻¹ * y) * rep (label g) * (x⁻¹ * y)⁻¹ := by
    calc
      _ = x⁻¹ * (y * rep (label g) * y⁻¹) * x := by rw [he]
      _ = _ := by group
  rw [hx, label_rep_conj]
  simp only [hp]

theorem fiveA (g : S5) : InClass5A g ↔ label g = 3 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (label_rep_conj 3 x).trans (ite_eq_left hx)
  · intro h
    obtain ⟨x,hx,he⟩ := has_rep g
    rw [h] at he
    exact ⟨x,hx,he⟩

theorem fiveB (g : S5) : InClass5B g ↔ label g = 4 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (label_rep_conj 4 x).trans (ite_eq_left hx)
  · intro h
    obtain ⟨x,hx,he⟩ := has_rep g
    rw [h] at he
    exact ⟨x,hx,he⟩

private theorem type_of_list (l : List (Fin 5)) (hl : l.Nodup) (hn : 2 ≤ l.length) :
    l.formPerm.cycleType = {l.length} := by
  rw [(List.isCycle_formPerm hl hn).cycleType, List.support_formPerm_of_nodup _ hl,
    List.toFinset_card_of_nodup hl]
  intro x hx
  simp [hx] at hn

theorem type_rep (i : Fin 8) : (rep i).cycleType = shape i := by
  have h32 : Disjoint cyc3 (c[3,4] : S5) := by
    rw [disjoint_iff_eq_or_eq]
    decide +kernel
  fin_cases i
  · exact cycleType_one
  · exact cycleType_swap_mul_swap_of_nodup (x := (0 : Fin 5)) (y := 1) (z := 2)
      (t := 3) (by decide)
  · exact type_of_list [0,1,2] (by decide) (by decide)
  · exact type_of_list [0,1,2,3,4] (by decide) (by decide)
  · change (cyc5 ^ 2).cycleType = {5}
    rw [show cyc5 ^ 2 = c[0,2,4,1,3] by decide +kernel]
    exact type_of_list [0,2,4,1,3] (by decide) (by decide)
  · exact type_of_list [0,1] (by decide) (by decide)
  · exact type_of_list [0,1,2,3] (by decide) (by decide)
  · change (cyc3 * (c[3,4] : S5)).cycleType = {3,2}
    rw [h32.cycleType_mul]
    exact congrArg₂ (· + ·) (type_of_list [0,1,2] (by decide) (by decide))
      (type_of_list [3,4] (by decide) (by decide))

theorem cycle_label (g : S5) : g.cycleType = shape (label g) := by
  obtain ⟨x,_,he⟩ := has_rep g
  exact (congrArg cycleType he.symm).trans (cycleType_conj.trans (type_rep _))

def signature (i : Fin 8) := (fixed i, fixed (squared i))

theorem sig_label (g : S5) : sig g = signature (label g) := by
  rw [sig, ← pow_two, fix_label, fix_label, label_sq]
  rfl

theorem same_shape : ∀ i j, shape i = shape j ↔ signature i = signature j := by
  decide +kernel

theorem isConj_sig (g h : S5) : IsConj g h ↔ sig g = sig h := by
  rw [isConj_iff_cycleType_eq, cycle_label, cycle_label, sig_label, sig_label, same_shape]

end IcoWreath.Classes
