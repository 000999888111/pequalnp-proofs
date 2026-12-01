import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4684.Helpers

def bit (v : Bool) : ZMod 4 := if v then 1 else 0

def code (p : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0

def ofCode (m : Nat) : Fin 6 → Bool := fun i => m.testBit i.val

def x0 : Fin 6 → Bool := ofCode 13

def supp : List (Nat × ZMod 4) := [(0, (3 : ZMod 4)), (1, (1 : ZMod 4)), (12, (1 : ZMod 4))]

def cWit (p : Fin 6 → Bool) : ZMod 4 :=
  supp.foldr (fun e acc => (if p = ofCode e.1 then e.2 else 0) + acc) 0

theorem sum_foldr_ite (R : Finset (Fin 6 → Bool)) (L : List (Nat × ZMod 4))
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

theorem sum_foldr_ite_mul (R : Finset (Fin 6 → Bool)) (L : List (Nat × ZMod 4)) (i : Fin 6)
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

def SList : List Nat := [0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63]

def inRelB (m : Nat) : Bool :=
  (SList.contains m) == (true)

theorem inRelB_iff (m : Nat) :
    inRelB m = true ↔ (m ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1) := by
  unfold inRelB SList
  simp [List.contains_eq_mem]

theorem supp_in_rel : ∀ e ∈ supp, inRelB (code (ofCode e.1)) = true := by
  decide +kernel

theorem x0_not_in_rel : inRelB (code x0) = false := by
  decide +kernel

theorem supp_sum_one : supp.foldr (fun e acc => e.2 + acc) 0 = 1 := by
  decide +kernel

theorem supp_coords : ∀ i : Fin 6,
    supp.foldr (fun e acc => e.2 * bit (ofCode e.1 i) + acc) 0 = bit (x0 i) := by
  decide +kernel

end PEqualNP.Outside.L_lib_4684.Helpers

theorem PEqualNP.Outside.L_lib_4684 :
(
¬ (
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)
) := by
  intro h
  extract_lets bit InHull hull rel at h
  replace h := h.symm
  have hmem_supp : ∀ e ∈ PEqualNP.Outside.L_lib_4684.Helpers.supp, PEqualNP.Outside.L_lib_4684.Helpers.ofCode e.1 ∈ rel := by
    intro e he
    have ht := PEqualNP.Outside.L_lib_4684.Helpers.supp_in_rel e he
    have hiff := (PEqualNP.Outside.L_lib_4684.Helpers.inRelB_iff (PEqualNP.Outside.L_lib_4684.Helpers.code (PEqualNP.Outside.L_lib_4684.Helpers.ofCode e.1))).mp ht
    simpa [rel, PEqualNP.Outside.L_lib_4684.Helpers.code] using hiff
  have hin : InHull 4 rel PEqualNP.Outside.L_lib_4684.Helpers.x0 := by
    refine ⟨PEqualNP.Outside.L_lib_4684.Helpers.cWit, ?_, ?_⟩
    · exact (PEqualNP.Outside.L_lib_4684.Helpers.sum_foldr_ite rel PEqualNP.Outside.L_lib_4684.Helpers.supp hmem_supp).trans PEqualNP.Outside.L_lib_4684.Helpers.supp_sum_one
    · intro i
      exact (PEqualNP.Outside.L_lib_4684.Helpers.sum_foldr_ite_mul rel PEqualNP.Outside.L_lib_4684.Helpers.supp i hmem_supp).trans (PEqualNP.Outside.L_lib_4684.Helpers.supp_coords i)
  have hxrel : PEqualNP.Outside.L_lib_4684.Helpers.x0 ∈ rel := by
    have heq := Finset.ext_iff.mp h PEqualNP.Outside.L_lib_4684.Helpers.x0
    exact heq.mp (by simpa [hull] using hin)
  have htrue : PEqualNP.Outside.L_lib_4684.Helpers.inRelB (PEqualNP.Outside.L_lib_4684.Helpers.code PEqualNP.Outside.L_lib_4684.Helpers.x0) = true :=
    (PEqualNP.Outside.L_lib_4684.Helpers.inRelB_iff (PEqualNP.Outside.L_lib_4684.Helpers.code PEqualNP.Outside.L_lib_4684.Helpers.x0)).mpr (by simpa [rel, PEqualNP.Outside.L_lib_4684.Helpers.code] using hxrel)
  exact Bool.noConfusion (PEqualNP.Outside.L_lib_4684.Helpers.x0_not_in_rel.symm.trans htrue)
