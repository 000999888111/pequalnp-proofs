import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3347

open Finset
abbrev Color := Fin 3
abbrev Bit := Fin 2
abbrev K := ZMod 2

def leftEntry (c : Color) (b : Bit) : K :=
  if c.val = b.val ∨ c.val = 2 then 1 else 0

def rightEntry (c : Color) (b : Bit) : K :=
  if c.val ≠ b.val then 1 else 0

theorem entry_pair : ∀ c d : Color,
    ∑ b : Bit, leftEntry c b * rightEntry d b = (if c ≠ d then 1 else 0) := by
  decide

def leftWord {w : Nat} (x : Fin w → Color) (z : Fin w → Bit) : K :=
  ∏ a, leftEntry (x a) (z a)

def rightWord {w : Nat} (y : Fin w → Color) (z : Fin w → Bit) : K :=
  ∏ a, rightEntry (y a) (z a)

theorem word_pair {w : Nat} (x y : Fin w → Color) :
    ∑ z, leftWord x z * rightWord y z = (if ∀ a, x a ≠ y a then 1 else 0) := by
  classical
  simp only [leftWord, rightWord, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (a : Fin w) (b : Bit) => leftEntry (x a) b * rightEntry (y a) b)]
  simp_rw [entry_pair]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨a,ha⟩ := h
    exact Finset.prod_eq_zero (mem_univ a) (by simp [ha])

end PEqualNP.Outside.L_lib_3347

namespace PEqualNP.Outside.L_lib_3347

open Finset
abbrev Palette := Equiv.Perm (Fin 3)

def perm : Fin 6 → Palette :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

theorem perms_different : ∀ p q : Fin 6, p ≠ q → ∃ c : Fin 3, perm p c ≠ perm q c := by
  decide

theorem perm_inj : Function.Injective perm := by
  intro p q h
  by_contra ne
  obtain ⟨c,hc⟩ := perms_different p q ne
  exact hc (congrArg (fun f : Palette => f c) h)

theorem perm_onto : Function.Surjective perm := by
  apply ((Fintype.bijective_iff_injective_and_card perm).2 ⟨perm_inj, ?_⟩).2
  simp [Fintype.card_perm]
  decide

def avoid (x y : Fin 3) : Finset (Fin 6) := univ.filter fun p => perm p x ≠ y

theorem four_choices : ∀ x y, (avoid x y).card = 4 := by decide

theorem one_forbidden : ∀ a b c d : Fin 3,
    avoid a b ⊆ avoid c d → a = c ∧ b = d := by decide

def localSet {w : Nat} (x y : Fin w → Fin 3) : Finset (Fin 6) :=
  univ.filter fun p => ∀ a, perm p (x a) ≠ y a

theorem local_subset {w : Nat} (x y : Fin w → Fin 3) (a : Fin w) :
    localSet x y ⊆ avoid (x a) (y a) := by
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2 a⟩

theorem local_card {w : Nat} (hw : 0 < w) (x y : Fin w → Fin 3) :
    (localSet x y).card ≤ 4 := by
  simpa [four_choices] using card_le_card (local_subset x y ⟨0,hw⟩)

theorem constant_of_four {w : Nat} (hw : 0 < w) (x y : Fin w → Fin 3)
    (h : (localSet x y).card = 4) :
    ∀ a, x ⟨0,hw⟩ = x a ∧ y ⟨0,hw⟩ = y a := by
  have he := eq_of_subset_of_card_le (local_subset x y ⟨0,hw⟩) (by rw [h,four_choices])
  intro a
  exact one_forbidden _ _ _ _ (he ▸ local_subset x y a)

theorem agree_to_avoid : ∀ c d : Fin 3, ∃ p : Fin 6, perm p c ≠ d := by decide

theorem unique_four {w t : Nat} (hw : 0 < w) (x y : Fin t → Fin w → Fin 3)
    (sep : ∀ i j, (localSet (x i) (y j)).Nonempty → i = j) :
    (univ.filter (fun i => (localSet (x i) (y i)).card = 4)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  have u := constant_of_four hw _ _ (mem_filter.mp hi).2
  have v := constant_of_four hw _ _ (mem_filter.mp hj).2
  obtain ⟨p,hp⟩ := agree_to_avoid (x i ⟨0,hw⟩) (y j ⟨0,hw⟩)
  apply sep i j
  exact ⟨p, mem_filter.mpr ⟨mem_univ _, fun a => by
    rw [← (u a).1, ← (v a).2]
    exact hp⟩⟩

end PEqualNP.Outside.L_lib_3347

namespace PEqualNP.Outside.L_lib_3347

open Finset

def relative : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 5, 4],
    ![1, 0, 4, 5, 3, 2],
    ![2, 5, 0, 4, 1, 3],
    ![3, 4, 5, 0, 2, 1],
    ![4, 3, 1, 2, 0, 5],
    ![5, 2, 3, 1, 4, 0]]

theorem relative_action : ∀ p q : Fin 6, ∀ c : Fin 3,
    perm q (perm (relative p q) c) = perm p c := by decide

def block (S : Finset (Fin 6)) (p q : Fin 6) : ZMod 2 :=
  if relative p q ∈ S then 1 else 0

def weight (S : Finset (Fin 6)) : Nat :=
  if S.card = 1 then 6 else if S.card = 2 then
    (if ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ c, perm p c = perm q c then 3 else 4)
  else if S.card = 3 then 4 else 2

def selectionCode : Nat → Nat
  | 63 => 1
  | 14 | 27 | 29 | 39 | 45 | 49 | 54 | 58 => 3
  | 23 | 43 | 60 => 5
  | 9 | 18 | 36 => 7
  | 5 | 24 | 34 => 11
  | 3 | 20 | 40 => 13
  | 7 | 11 | 13 | 19 | 21 | 22 | 25 | 26 | 28 | 35 | 37 | 38 | 41 | 42 | 44 | 50 | 52 | 56 => 15
  | 6 | 10 | 12 | 17 | 33 | 48 => 23
  | 15 | 30 | 46 | 51 | 53 | 57 => 31
  | 1 | 2 | 4 | 8 | 16 | 31 | 32 | 47 | 55 | 59 | 61 | 62 => 63
  | _ => 0

def selected (S : Finset (Fin 6)) : Finset (Fin 6) :=
  let key := S.sum fun p => 2^p.val
  univ.filter fun p => (selectionCode key).testBit p.val

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem selected_card : ∀ S : Finset (Fin 6), S.Nonempty →
    (∃ a b, S ⊆ avoid a b) → (selected S).card = weight S := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem separating_column : ∀ S U : Finset (Fin 6), U.Nonempty → U ⊆ selected S →
    ∃ q : Fin 6, ∑ p ∈ U, block S p q = 1 := by decide

end PEqualNP.Outside.L_lib_3347

namespace PEqualNP.Outside.L_lib_3347

open Finset

theorem block_pair {w : Nat} (x y : Fin w → Color) (p q : Fin 6) :
    ∑ z, leftWord (fun a => perm p (x a)) z * rightWord (fun a => perm q (y a)) z =
    block (localSet x y) p q := by
  classical
  rw [word_pair]
  unfold block localSet
  simp only [mem_filter, mem_univ, true_and]
  have he : (∀ a, perm p (x a) ≠ perm q (y a)) ↔
      (∀ a, perm (relative p q) (x a) ≠ y a) := by
    apply forall_congr'
    intro a
    rw [← relative_action p q, (perm q).injective.ne_iff]
  simp only [he]

theorem nonzero_bit : ∀ z : K, z ≠ 0 → z = 1 := by decide

theorem independent_budget {t w : Nat}
    (S : Fin t → Finset (Fin 6))
    (A B : Fin t → Fin 6 → (Fin w → Bit) → K)
    (pairs : ∀ i j p q, ∑ z, A i p z * B j q z =
      if i = j then block (S j) p q else 0) :
    (∑ i, (selected (S i)).card) ≤ 2^w := by
  classical
  let Rows := (i : Fin t) × ↥(selected (S i))
  let row : Rows → (Fin w → Bit) → K := fun s => A s.1 s.2.val
  have hli : LinearIndependent K row := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf s
    obtain ⟨j,p₀⟩ := s
    by_contra nz
    let T := (univ : Finset ↥(selected (S j))).filter (fun p => f ⟨j,p⟩ ≠ 0)
    let U := T.image Subtype.val
    have hi : p₀ ∈ T := mem_filter.mpr ⟨mem_univ _, nz⟩
    have hu : U.Nonempty := ⟨_,mem_image_of_mem _ hi⟩
    have hsub : U ⊆ selected (S j) := by
      intro p hp
      obtain ⟨v,_,rfl⟩ := mem_image.mp hp
      exact v.property
    obtain ⟨q,hq⟩ := separating_column (S j) U hu hsub
    have van (z : Fin w → Bit) : ∑ s : Rows, f s * A s.1 s.2 z = 0 := by
      simpa [row,Finset.sum_apply] using congrFun hf z
    have eq : (0 : K) = ∑ p ∈ U, block (S j) p q := calc
      0 = ∑ z, (∑ s : Rows, f s * A s.1 s.2 z) * B j q z := by simp [van]
      _ = ∑ s : Rows, f s * (∑ z, A s.1 s.2 z * B j q z) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = ∑ p : ↥(selected (S j)), f ⟨j,p⟩ * block (S j) p q := by
        simp_rw [pairs]
        change (∑ s : (i : Fin t) × ↥(selected (S i)), _) = _
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij]
        · simp
      _ = ∑ p ∈ U, block (S j) p q := by
        rw [show U = T.image Subtype.val from rfl, Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
        unfold T
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : f ⟨j,p⟩ = 0
        · simp [hp]
        · simp [nonzero_bit _ hp]
    exact zero_ne_one (eq.trans hq)
  have H := hli.fintype_card_le_finrank
  simpa [Rows,Module.finrank_fintype_fun_eq_card,Fintype.card_fun] using H

theorem rank_budget {t w : Nat} (hw : 0 < w) (x y : Fin t → Fin w → Color)
    (sep : ∀ i j, (localSet (x i) (y j)).Nonempty ↔ i = j) :
    (∑ i, weight (localSet (x i) (y i))) ≤ 2^w := by
  classical
  let S := fun i => localSet (x i) (y i)
  let A := fun i p => leftWord (fun a => perm p (x i a))
  let B := fun i p => rightWord (fun a => perm p (y i a))
  have hp : ∀ i j p q, ∑ z, A i p z * B j q z = if i = j then block (S j) p q else 0 := by
    intro i j p q
    change (∑ z, leftWord _ z * rightWord _ z) = _
    rw [block_pair]
    by_cases h : i = j
    · subst j
      simp [S]
    · have empty : localSet (x i) (y j) = ∅ := not_nonempty_iff_eq_empty.mp (fun hn => h ((sep i j).mp hn))
      simp [h,empty,block]
  have cards (i : Fin t) : (selected (S i)).card = weight (S i) :=
    selected_card _ ((sep i i).mpr rfl) ⟨_,_,local_subset _ _ ⟨0,hw⟩⟩
  simpa only [cards,S] using independent_budget S A B hp

end PEqualNP.Outside.L_lib_3347

namespace PEqualNP.Outside.L_lib_3347

open Finset

noncomputable def goodPerm {w : Nat} (x y : Fin w → Color) : Finset Palette := by
  classical
  exact univ.filter fun p => ∀ a, p (x a) ≠ y a

theorem good_image {w : Nat} (x y : Fin w → Color) :
    (localSet x y).image perm = goodPerm x y := by
  classical
  ext p
  obtain ⟨v,rfl⟩ := perm_onto p
  simp [goodPerm,localSet,perm_inj.eq_iff]

theorem good_card {w : Nat} (x y : Fin w → Color) :
    (goodPerm x y).card = (localSet x y).card := by
  rw [← good_image,card_image_of_injective _ perm_inj]

noncomputable def goodWeight (S : Finset Palette) : Nat := by
  classical
  exact if S.card = 1 then 6 else if S.card = 2 then
    (if ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ c, p c = q c then 3 else 4)
  else if S.card = 3 then 4 else 2

theorem good_weight {w : Nat} (x y : Fin w → Color) :
    goodWeight (goodPerm x y) = weight (localSet x y) := by
  classical
  rw [← good_image]
  simp only [goodWeight,weight,card_image_of_injective _ perm_inj,Finset.exists_mem_image,
    perm_inj.ne_iff]

theorem three_per_index {w t : Nat} (hw : 0 < w) (x y : Fin t → Fin w → Color)
    (sep : ∀ i j, (localSet (x i) (y j)).Nonempty ↔ i = j) : 3*t ≤ 2^w+1 := by
  classical
  let S := fun i => localSet (x i) (y i)
  have each (i : Fin t) : 3 ≤ weight (S i) + (if (S i).card = 4 then 1 else 0) := by
    have hp : 0 < (S i).card := card_pos.mpr ((sep i i).mpr rfl)
    have hc : (S i).card ≤ 4 := local_card hw _ _
    unfold weight
    split_ifs <;> omega
  have sum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin t))) => each i)
  have one := unique_four hw x y (fun i j => (sep i j).mp)
  have budget := rank_budget hw x y sep
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
    Finset.sum_boole] at sum
  dsimp only [S] at sum
  simp only [Nat.cast_id] at sum
  change t * 3 ≤ (∑ i, weight (localSet (x i) (y i))) +
    (univ.filter (fun i => (localSet (x i) (y i)).card = 4)).card at sum
  omega

end PEqualNP.Outside.L_lib_3347

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_3347 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ w t : Nat, 0 < w → ∀ x y : Fin t → Fin w → Fin 3,
  let good := fun (i j : Fin t) =>
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun p => ∀ a, p (x i a) ≠ y j a)
  let wt := fun (i : Fin t) =>
    let S := good i i
    if S.card = 1 then 6 else if S.card = 2 then
      (if ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ c, p c = q c then 3 else 4)
    else if S.card = 3 then 4 else 2
  (∀ i j : Fin t, (good i j).Nonempty ↔ i = j) →
    (∀ i, (good i i).card ≤ 4) ∧
    ((Finset.univ : Finset (Fin t)).filter (fun i => (good i i).card = 4)).card ≤ 1 ∧
    (∑ i, wt i) ≤ 2^w ∧ 3*t ≤ 2^w+1) := by
  classical
  intro w t hw x y G W sep
  have e (i j : Fin t) : G i j = PEqualNP.Outside.L_lib_3347.goodPerm (x i) (y j) := by
    ext p
    simp only [G,PEqualNP.Outside.L_lib_3347.goodPerm,Finset.mem_filter,Finset.mem_univ,true_and]
  have h : ∀ i j, (PEqualNP.Outside.L_lib_3347.localSet (x i) (y j)).Nonempty ↔ i = j := by
    intro i j
    rw [← Finset.image_nonempty (f := PEqualNP.Outside.L_lib_3347.perm), PEqualNP.Outside.L_lib_3347.good_image, ← e]
    exact sep i j
  have ca (i : Fin t) : (G i i).card = (PEqualNP.Outside.L_lib_3347.localSet (x i) (y i)).card :=
    (congrArg Finset.card (e i i)).trans (PEqualNP.Outside.L_lib_3347.good_card _ _)
  have wa (i : Fin t) : W i = PEqualNP.Outside.L_lib_3347.weight (PEqualNP.Outside.L_lib_3347.localSet (x i) (y i)) := by
    rw [← PEqualNP.Outside.L_lib_3347.good_weight]
    simp only [W,e,PEqualNP.Outside.L_lib_3347.goodWeight]
  refine ⟨fun i => (ca i).symm ▸ PEqualNP.Outside.L_lib_3347.local_card hw (x i) (y i), ?_, ?_, PEqualNP.Outside.L_lib_3347.three_per_index hw x y h⟩
  · convert PEqualNP.Outside.L_lib_3347.unique_four hw x y (fun i j => (h i j).mp) using 1
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,ca]
  · simpa only [wa] using PEqualNP.Outside.L_lib_3347.rank_budget hw x y h
