-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Defs
import Mathlib.Tactic.Group

/-! # Coordinates in the two wreath products -/

namespace IcoWreath

public section

theorem swap_ne_one : swapC2 ≠ 1 := by decide +kernel

theorem swap_inv : swapC2⁻¹ = swapC2 := by decide +kernel

theorem swap_sq : swapC2 * swapC2 = 1 := by decide +kernel

theorem two_positions : ∀ t : C2, t = 1 ∨ t = swapC2 := by decide +kernel

variable {J : Type*} [Group J]

theorem diag_diag (a b c d : J) :
    diagEl a b * diagEl c d = diagEl (a*c) (b*d) := by
  apply RegularWreathProduct.ext
  · funext t
    rcases two_positions t with rfl | rfl <;> simp [diagEl, pairFn, swap_ne_one]
  · simp [diagEl]

theorem diag_exch (a b c d : J) :
    diagEl a b * exchEl c d = exchEl (a*c) (b*d) := by
  apply RegularWreathProduct.ext
  · have h := congrArg RegularWreathProduct.left (diag_diag a b c d)
    exact h
  · simp [diagEl, exchEl]

theorem exch_diag (a b c d : J) :
    exchEl a b * diagEl c d = exchEl (a*d) (b*c) := by
  apply RegularWreathProduct.ext
  · funext t
    rcases two_positions t with rfl | rfl <;>
      simp [diagEl, exchEl, pairFn, swap_ne_one, swap_inv, swap_sq]
  · simp [diagEl, exchEl]

theorem exch_exch (a b c d : J) :
    exchEl a b * exchEl c d = diagEl (a*d) (b*c) := by
  apply RegularWreathProduct.ext
  · have h := congrArg RegularWreathProduct.left (exch_diag a b c d)
    exact h
  · simp [diagEl, exchEl, swap_sq]

theorem diag_inv (a b : J) : (diagEl a b)⁻¹ = diagEl a⁻¹ b⁻¹ := by
  apply RegularWreathProduct.ext
  · funext t
    rcases two_positions t with rfl | rfl <;> simp [diagEl, pairFn, swap_ne_one]
  · simp [diagEl]

theorem exch_inv (a b : J) : (exchEl a b)⁻¹ = exchEl b⁻¹ a⁻¹ := by
  apply RegularWreathProduct.ext
  · funext t
    rcases two_positions t with rfl | rfl <;> simp [exchEl, pairFn, swap_ne_one, swap_sq]
  · exact swap_inv

theorem alt_diag_iff (a b : S5) : diagEl a b ∈ altWr ↔ a ∈ A5 ∧ b ∈ A5 := by
  change (∀ t, pairFn a b t ∈ A5) ↔ _
  constructor
  · intro h
    exact ⟨by simpa [pairFn] using h 1, by simpa [pairFn, swap_ne_one] using h swapC2⟩
  · rintro ⟨ha,hb⟩ t
    unfold pairFn
    split <;> assumption

theorem alt_exch_iff (a b : S5) : exchEl a b ∈ altWr ↔ a ∈ A5 ∧ b ∈ A5 :=
  alt_diag_iff a b

theorem nine_diag {a b : S5} (ha : a ∈ A5) (hb : b ∈ A5) :
    chiW9 (diagEl a b) = chiU a * chiU b := by
  have hp : diagEl a b ∈ baseP := ⟨(alt_diag_iff a b).mpr ⟨ha,hb⟩, rfl⟩
  rw [chiW9, asaiChar, ite_eq_left hp, swapWr, exch_inv, exch_diag, exch_exch]
  simp [diagEl, pairFn]

theorem nine_exch (a b : S5) : chiW9 (exchEl a b) = chiU (a*b) := by
  have hp : exchEl a b ∉ baseP := fun h ↦ swap_ne_one h.2
  rw [chiW9, asaiChar, ite_eq_right hp, pow_two, exch_exch]
  simp [diagEl, pairFn]

def wrCoords (J : Type*) [Group J] : J × J × Bool ≃ J ≀ᵣ C2 where
  toFun p := if p.2.2 then exchEl p.1 p.2.1 else diagEl p.1 p.2.1
  invFun w := (w.left 1, w.left swapC2, decide (w.right ≠ 1))
  left_inv := by
    rintro ⟨a,b,_|_⟩ <;> simp [exchEl, diagEl, pairFn, swap_ne_one]
  right_inv := by
    rintro ⟨f,s⟩
    rcases two_positions s with rfl | rfl <;> apply RegularWreathProduct.ext
    · funext t
      rcases two_positions t with rfl | rfl <;> simp [diagEl, pairFn, swap_ne_one]
    · simp [diagEl]
    · funext t
      rcases two_positions t with rfl | rfl <;> simp [exchEl, pairFn, swap_ne_one]
    · simp [exchEl, swap_ne_one]

def altCoords : A5 × A5 × Bool ≃ altWr where
  toFun p := ⟨wrCoords S5 (p.1, p.2.1, p.2.2), by
    rcases p with ⟨a,b,_|_⟩
    · exact (alt_diag_iff _ _).mpr ⟨a.2,b.2⟩
    · exact (alt_exch_iff _ _).mpr ⟨a.2,b.2⟩⟩
  invFun w := (⟨w.val.left 1, w.2 1⟩, ⟨w.val.left swapC2, w.2 swapC2⟩, decide (w.val.right ≠ 1))
  left_inv := by
    rintro ⟨a,b,_|_⟩ <;> simp [wrCoords, exchEl, diagEl, pairFn, swap_ne_one]
  right_inv := fun w ↦ Subtype.ext ((wrCoords S5).apply_symm_apply w.val)

theorem sum_wr (f : Wr → ℝ) :
    ∑ w, f w = ∑ a : S5, ∑ b : S5, (f (diagEl a b) + f (exchEl a b)) := by
  rw [← (wrCoords S5).sum_comp f]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

theorem sum_altWr (f : Wr → ℝ) :
    ∑ w : altWr, f w = ∑ a : A5, ∑ b : A5, (f (diagEl a.val b.val) + f (exchEl a.val b.val)) := by
  rw [← altCoords.sum_comp (fun w ↦ f w.val)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

theorem card_S5 : Fintype.card S5 = 120 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

theorem card_A5 : Fintype.card A5 = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  rfl

theorem card_wr : Fintype.card Wr = 28800 := by
  rw [← Fintype.card_congr (wrCoords S5)]
  simp [Fintype.card_prod, card_S5]

theorem card_altWr : Fintype.card altWr = 7200 := by
  rw [← Fintype.card_congr altCoords]
  rw [Fintype.card_prod, Fintype.card_prod, card_A5, Fintype.card_bool]

@[expose] def baseCoords : A5 × A5 ≃ baseP where
  toFun p := ⟨diagEl p.1.val p.2.val, (alt_diag_iff _ _).mpr ⟨p.1.2,p.2.2⟩, rfl⟩
  invFun w := (⟨w.val.left 1, w.2.1 1⟩, ⟨w.val.left swapC2, w.2.1 swapC2⟩)
  left_inv := by
    rintro ⟨a,b⟩
    simp [diagEl, pairFn, swap_ne_one]
  right_inv := by
    intro w
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext t
      rcases two_positions t with rfl | rfl <;> simp [diagEl, pairFn, swap_ne_one]
    · exact w.2.2.symm

theorem sec9_4a_exchanging_classes_proof {H : Type*} [Group H] :
    (∀ a b : H, exchEl a b ^ 2 = diagEl (a * b) (b * a)) ∧
    (∀ a b : H, IsConj (exchEl a b) (exchEl (a * b) 1)) ∧
    (∀ h h' : H, IsConj (exchEl h 1) (exchEl h' 1) ↔ IsConj h h') := by
  refine ⟨fun a b ↦ by rw [pow_two, exch_exch], ?_, ?_⟩
  · intro a b
    exact isConj_iff.mpr ⟨diagEl 1 b⁻¹, by
      simp [diag_inv, diag_exch, exch_diag]⟩
  intro h h'
  have factors (a b : H) (he : exchEl a b = exchEl h' 1) : a * b = h' := by
    have p := congrArg (fun w ↦ w.left 1) he
    have q := congrArg (fun w ↦ w.left swapC2) he
    simp only [exchEl, pairFn, ↓reduceIte, swap_ne_one] at p q
    rw [p, q, mul_one]
  constructor
  · intro he
    obtain ⟨w, hw⟩ := isConj_iff.mp he
    obtain ⟨⟨a,b,_|_⟩, rfl⟩ := (wrCoords H).surjective w
    · change diagEl a b * exchEl h 1 * (diagEl a b)⁻¹ = _ at hw
      rw [diag_inv, diag_exch, exch_diag] at hw
      exact isConj_iff.mpr ⟨a, by rw [← factors _ _ hw]; group⟩
    · change exchEl a b * exchEl h 1 * (exchEl a b)⁻¹ = _ at hw
      rw [exch_inv, exch_exch, diag_exch] at hw
      exact isConj_iff.mpr ⟨a, by rw [← factors _ _ hw]; group⟩
  · intro he
    obtain ⟨a,rfl⟩ := isConj_iff.mp he
    exact isConj_iff.mpr ⟨diagEl a a, by simp [diag_inv, diag_exch, exch_diag]⟩

end
end IcoWreath
