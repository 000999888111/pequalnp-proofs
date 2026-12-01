import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5166.Helpers

def bit (v : Bool) : ZMod 2 := if v then 1 else 0

def code (p : Fin 7 → Bool) : Nat :=
  ∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0

def ofCode (m : Nat) : Fin 7 → Bool := fun i => m.testBit i.val

def x0 : Fin 7 → Bool := ofCode 1

def supp : List (Nat × ZMod 2) := [(0, (1 : ZMod 2)), (4, (1 : ZMod 2)), (5, (1 : ZMod 2))]

def cWit (p : Fin 7 → Bool) : ZMod 2 :=
  supp.foldr (fun e acc => (if p = ofCode e.1 then e.2 else 0) + acc) 0

theorem sum_foldr_ite (R : Finset (Fin 7 → Bool)) (L : List (Nat × ZMod 2))
    (hmem : ∀ e ∈ L, ofCode e.1 ∈ R) :
    (∑ p ∈ R, L.foldr (fun e acc => (if p = ofCode e.1 then e.2 else 0) + acc) 0) =
      L.foldr (fun e acc => e.2 + acc) 0 := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldr_cons]
    rw [Finset.sum_add_distrib, ih (fun e' he' => hmem e' (List.mem_cons_of_mem e he'))]
    congr 1
    simp [hmem e (List.mem_cons_self ..)]

theorem sum_foldr_ite_mul (R : Finset (Fin 7 → Bool)) (L : List (Nat × ZMod 2)) (i : Fin 7)
    (hmem : ∀ e ∈ L, ofCode e.1 ∈ R) :
    (∑ p ∈ R, L.foldr (fun e acc => (if p = ofCode e.1 then e.2 else 0) + acc) 0 * bit (p i)) =
      L.foldr (fun e acc => e.2 * bit (ofCode e.1 i) + acc) 0 := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldr_cons]
    have hmul : ∀ p ∈ R, ((if p = ofCode e.1 then e.2 else 0) +
        rest.foldr (fun e acc => (if p = ofCode e.1 then e.2 else 0) + acc) 0) * bit (p i) =
        (if p = ofCode e.1 then e.2 * bit (ofCode e.1 i) else 0) +
        rest.foldr (fun e acc => (if p = ofCode e.1 then e.2 else 0) + acc) 0 * bit (p i) := by
      intro p _
      rw [add_mul]
      congr 1
      split_ifs with hp
      · subst hp; rfl
      · simp
    rw [Finset.sum_congr rfl hmul, Finset.sum_add_distrib,
        ih (fun e' he' => hmem e' (List.mem_cons_of_mem e he'))]
    congr 1
    simp [hmem e (List.mem_cons_self ..)]

def SList : List Nat := [1, 3, 9, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 59, 68, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 118, 124, 126]

def inRelB (m : Nat) : Bool :=
  (SList.contains m) == (false)

theorem inRelB_iff (m : Nat) :
    inRelB m = true ↔ (m ∈ ({1, 3, 9, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 59, 68, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 118, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1) := by
  unfold inRelB SList
  simp [List.contains_eq_mem]

theorem supp_in_rel : ∀ e ∈ supp, inRelB (code (ofCode e.1)) = true := by
  decide +kernel

theorem x0_not_in_rel : inRelB (code x0) = false := by
  decide +kernel

theorem supp_sum_one : supp.foldr (fun e acc => e.2 + acc) 0 = 1 := by
  decide +kernel

theorem supp_coords : ∀ i : Fin 7,
    supp.foldr (fun e acc => e.2 * bit (ofCode e.1 i) + acc) 0 = bit (x0 i) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5166.Helpers

theorem PEqualNP.Outside.L_lib_5166 :
(
¬ (
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 9, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 59, 68, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 118, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)
) := by
  intro h
  extract_lets bit InHull hull rel at h
  replace h := h.symm
  have hmem_supp : ∀ e ∈ PEqualNP.Outside.L_lib_5166.Helpers.supp, PEqualNP.Outside.L_lib_5166.Helpers.ofCode e.1 ∈ rel := by
    intro e he
    have ht := PEqualNP.Outside.L_lib_5166.Helpers.supp_in_rel e he
    have hiff := (PEqualNP.Outside.L_lib_5166.Helpers.inRelB_iff (PEqualNP.Outside.L_lib_5166.Helpers.code (PEqualNP.Outside.L_lib_5166.Helpers.ofCode e.1))).mp ht
    simpa [rel, PEqualNP.Outside.L_lib_5166.Helpers.code] using hiff
  have hin : InHull 2 rel PEqualNP.Outside.L_lib_5166.Helpers.x0 := by
    refine ⟨PEqualNP.Outside.L_lib_5166.Helpers.cWit, ?_, ?_⟩
    · exact (PEqualNP.Outside.L_lib_5166.Helpers.sum_foldr_ite rel PEqualNP.Outside.L_lib_5166.Helpers.supp hmem_supp).trans PEqualNP.Outside.L_lib_5166.Helpers.supp_sum_one
    · intro i
      exact (PEqualNP.Outside.L_lib_5166.Helpers.sum_foldr_ite_mul rel PEqualNP.Outside.L_lib_5166.Helpers.supp i hmem_supp).trans (PEqualNP.Outside.L_lib_5166.Helpers.supp_coords i)
  have hxrel : PEqualNP.Outside.L_lib_5166.Helpers.x0 ∈ rel := by
    have heq := Finset.ext_iff.mp h PEqualNP.Outside.L_lib_5166.Helpers.x0
    exact heq.mp (by simpa [hull] using hin)
  have htrue : PEqualNP.Outside.L_lib_5166.Helpers.inRelB (PEqualNP.Outside.L_lib_5166.Helpers.code PEqualNP.Outside.L_lib_5166.Helpers.x0) = true :=
    (PEqualNP.Outside.L_lib_5166.Helpers.inRelB_iff (PEqualNP.Outside.L_lib_5166.Helpers.code PEqualNP.Outside.L_lib_5166.Helpers.x0)).mpr (by simpa [rel, PEqualNP.Outside.L_lib_5166.Helpers.code] using hxrel)
  exact Bool.noConfusion (PEqualNP.Outside.L_lib_5166.Helpers.x0_not_in_rel.symm.trans htrue)
