-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Defs
public import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# The action on Sylow five-subgroups

We parametrize the Sylow five-subgroups by the five-cycles sending zero to one.
Conjugation fixes such a subgroup exactly when it sends its chosen generator to
one of its four nonidentity elements.
-/

public section

namespace IcoWreath
namespace Sextic

private def six : Finset S5 :=
  {c[0, 1, 2, 3, 4], c[0, 1, 2, 4, 3], c[0, 1, 3, 2, 4],
   c[0, 1, 3, 4, 2], c[0, 1, 4, 2, 3], c[0, 1, 4, 3, 2]}

private def generators (c : S5) : List S5 := [c, c * c, c * c * c, c * c * c * c]

private def count (g : S5) : ℕ :=
  (six.attach.filter fun c => g * c.val * g⁻¹ ∈ generators c.val).card

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
local instance : Fintype S5 := fintypePerm

private theorem six_card : six.card = 6 := by decide +kernel

private theorem order_five : ∀ c ∈ six, c ^ 5 = 1 ∧ c ≠ 1 := by decide +kernel

private theorem distinct : ∀ c ∈ six, ∀ d ∈ six, c ∈ generators d → c = d := by
  decide +kernel

private theorem complete : ∀ x : S5, x ^ 5 = 1 → x ≠ 1 → ∃ c ∈ six, x ∈ generators c := by
  decide +kernel

-- Clearing the denominator lets the kernel check the identity over the integers.
private theorem character_int : ∀ g : S5,
    2 * (count g : ℤ) = 2 + (Equiv.Perm.sign g : ℤ) *
      (((fixCount g : ℤ) - 1) ^ 2 + ((fixCount (g * g) : ℤ) - 1) - 2 * fixCount g) := by
  decide +kernel

private theorem values :
    (count 1, count tr2, count dbl, count cyc3, count cyc32, count cyc4, count cyc5) =
      (6, 0, 2, 0, 0, 2, 1) := by decide +kernel

end

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem card_S5 : Nat.card S5 = 120 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

private theorem five_part : 5 ^ (Nat.card S5).factorization 5 = 5 := by
  rw [card_S5]
  decide +kernel

private theorem card_sylow_subgroup (P : Sylow 5 S5) : Nat.card P = 5 :=
  P.card_eq_multiplicity.trans five_part

private theorem order_rep (c : six) : orderOf c.val = 5 :=
  orderOf_eq_prime_iff.mpr (order_five c.val c.property)

private def toSylow (c : six) : Sylow 5 S5 :=
  Sylow.ofCard (Subgroup.zpowers c.val) (by rw [Nat.card_zpowers, order_rep, five_part])

/-- An element of order five generates a Sylow subgroup precisely when it belongs to it. -/
private theorem generates_iff {x : S5} (hx : orderOf x = 5) (P : Sylow 5 S5) :
    Subgroup.zpowers x = (P : Subgroup S5) ↔ x ∈ P := by
  constructor
  · intro h
    exact Subgroup.zpowers_le.mp h.le
  · intro h
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h)
    rw [Nat.card_zpowers, hx, card_sylow_subgroup]

private theorem generators_iff {x : S5} (hx : orderOf x = 5) (c : six) :
    x ∈ generators c.val ↔ Subgroup.zpowers x = Subgroup.zpowers c.val := by
  refine Iff.trans ?_ (generates_iff hx (toSylow c)).symm
  change x ∈ generators c.val ↔ x ∈ Subgroup.zpowers c.val
  rw [mem_zpowers_iff_mem_range_orderOf, order_rep,
    show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
  simp [generators, pow_succ, (orderOf_eq_prime_iff.mp hx).2]

private theorem toSylow_injective : Function.Injective toSylow := by
  intro c d h
  apply Subtype.ext
  apply distinct _ c.property _ d.property
  exact (generators_iff (order_rep c) d).mpr (congrArg Sylow.toSubgroup h)

private theorem toSylow_surjective : Function.Surjective toSylow := by
  intro P
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (P.ne_bot_of_dvd_card (by rw [card_S5]; decide))
  have hne : x.val ≠ 1 := fun h => hx (Subtype.ext h)
  have hdvd := P.toSubgroup.orderOf_dvd_natCard x.property
  rw [card_sylow_subgroup P] at hdvd
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hdvd
  obtain ⟨c, hc, hxc⟩ := complete x.val hpow hne
  have ho := orderOf_eq_prime hpow hne
  refine ⟨⟨c, hc⟩, Sylow.ext ?_⟩
  exact ((generators_iff ho ⟨c, hc⟩).mp hxc).symm.trans ((generates_iff ho P).mpr x.property)

private noncomputable def sylowEquiv : six ≃ Sylow 5 S5 :=
  Equiv.ofBijective toSylow ⟨toSylow_injective, toSylow_surjective⟩

private theorem card_sylow : Nat.card (Sylow 5 S5) = 6 := by
  rw [Nat.card_congr sylowEquiv.symm, Nat.card_eq_finsetCard, six_card]

private theorem card_normalizer (P : Sylow 5 S5) :
    Nat.card (Subgroup.normalizer ((P : Subgroup S5) : Set S5)) = 20 := by
  have h := (Subgroup.normalizer (P : Set S5)).card_mul_index
  rw [← P.card_eq_index_normalizer, card_sylow, card_S5] at h
  rw [P.coe_coe]
  omega

private theorem fixed_iff (g : S5) (c : six) :
    sylowEquiv c ∈ MulAction.fixedBy (Sylow 5 S5) g ↔ g * c.val * g⁻¹ ∈ generators c.val := by
  rw [MulAction.mem_fixedBy, Sylow.smul_eq_iff_mem_normalizer]
  change g ∈ Subgroup.normalizer (Subgroup.zpowers c.val : Set S5) ↔ _
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  exact (generators_iff (((MulAut.conj g).orderOf_eq c.val).trans (order_rep c)) c).symm

/-- Restrict the parametrization to the generators whose subgroups are fixed by `g`. -/
private theorem card_fixed (g : S5) :
    Nat.card (MulAction.fixedBy (Sylow 5 S5) g) = count g := by
  let e := sylowEquiv.subtypeEquiv
    (p := fun c => g * c.val * g⁻¹ ∈ generators c.val)
    (q := fun P => P ∈ MulAction.fixedBy (Sylow 5 S5) g) (fun c => (fixed_iff g c).symm)
  refine (Nat.card_congr e.symm).trans (Nat.subtype_card _ ?_)
  intro c
  simp

private theorem character (g : S5) :
    (Nat.card (MulAction.fixedBy (Sylow 5 S5) g) : ℝ) = 1 + sgn g * chiW g := by
  have h : 2 * (count g : ℝ) = 2 + sgn g *
      (((fixCount g : ℝ) - 1) ^ 2 + ((fixCount (g * g) : ℝ) - 1) - 2 * fixCount g) := by
    unfold sgn
    exact_mod_cast character_int g
  rw [card_fixed, ← mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num), h]
  unfold chiW sym2Char chiV
  rw [sq g]
  ring

end Sextic

open Sextic in
/-- The cardinalities, permutation character and fixed-point counts of the Sylow action. -/
theorem sec8_1_sextic_proof :
    Nat.card (Sylow 5 S5) = 6 ∧
    (∀ P : Sylow 5 S5, Nat.card (Subgroup.normalizer ((P : Subgroup S5) : Set S5)) = 20) ∧
    (∀ g : S5, (Nat.card (MulAction.fixedBy (Sylow 5 S5) g) : ℝ) = 1 + sgn g * chiW g) ∧
    (Nat.card (MulAction.fixedBy (Sylow 5 S5) (1 : S5)),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) tr2),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) dbl),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) cyc3),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) cyc32),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) cyc4),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) cyc5)) = (6, 0, 2, 0, 0, 2, 1) := by
  refine ⟨card_sylow, card_normalizer, character, ?_⟩
  simpa only [card_fixed] using values

end IcoWreath
