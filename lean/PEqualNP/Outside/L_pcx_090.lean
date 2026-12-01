import PEqualNP.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

namespace PEqualNP.Outside.L_pcx_090.Cert

abbrev V := Fin 4 → ZMod 2

def vec (i : Fin 16) : V :=
  ![if i.val.testBit 0 then 1 else 0, if i.val.testBit 1 then 1 else 0,
    if i.val.testBit 2 then 1 else 0, if i.val.testBit 3 then 1 else 0]

def quad (y : V) : ZMod 2 := y 0 * y 1 + y 2 * y 3

def label (i : Fin 16) : Bool := (30856 : Nat).testBit i.val

def triple (a b c : Fin 16) : Fin 16 := ⟨(a.val ^^^ b.val ^^^ c.val) % 16, Nat.mod_lt _ (by decide)⟩

theorem label_ok : ∀ i, quad (vec i) = (if label i then 1 else 0) := by decide +kernel

theorem triple_ok : ∀ a b c, vec (triple a b c) = vec a - vec b + vec c := by decide +kernel

theorem codes (y : V) : ∃ i, vec i = y := by
  have h : ∀ a b c d : ZMod 2, ∃ i, vec i = ![a,b,c,d] := by decide +kernel
  obtain ⟨i, hi⟩ := h (y 0) (y 1) (y 2) (y 3)
  refine ⟨i, hi.trans ?_⟩
  funext j
  fin_cases j <;> rfl

def pool (b : Bool) : List (Fin 16) := (List.finRange 16).filter (fun i => label i == b)

def safe (b : Bool) (s : List (Fin 16)) : Bool :=
  decide (s.length ≤ 4) || s.any (fun i => s.any (fun j => s.any (fun k => label (triple i j k) != b)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ b : Bool, (pool b).sublists.all (safe b) = true := by decide +kernel

theorem bound (A : AffineSubspace (ZMod 2) V) (b : Bool)
    (h : ∀ y ∈ A, quad y = if b then 1 else 0) : (A : Set V).ncard ≤ 4 := by
  classical
  have hl (i : Fin 16) (hi : vec i ∈ A) : label i = b := by
    have hc := (label_ok i).symm.trans (h (vec i) hi)
    cases ht : label i <;> cases b <;> simp_all
  let s := (pool b).filter (fun i => decide (vec i ∈ A))
  have hs : s ∈ (pool b).sublists := List.mem_sublists.mpr (List.filter_sublist ..)
  have hsafe := List.all_eq_true.mp (certificate b) s hs
  have represent (i : Fin 16) (hi : i ∈ s) : vec i ∈ A :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  have small : s.length ≤ 4 := by
    by_contra! too
    simp only [safe, Nat.not_le_of_lt too, decide_false, Bool.false_or, List.any_eq_true] at hsafe
    obtain ⟨i,hi,j,hj,k,hk,hbad⟩ := hsafe
    have hx : vec (triple i j k) ∈ A := by
      rw [triple_ok]
      exact A.vadd_mem_of_mem_direction (A.vsub_mem_direction (represent i hi) (represent j hj)) (represent k hk)
    simp [hl _ hx] at hbad
  have inc : (A : Set V) ⊆ ((s.map vec).toFinset : Set V) := by
    intro y hy
    obtain ⟨i, rfl⟩ := codes y
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨i, List.mem_filter.mpr ⟨?_, decide_eq_true hy⟩, rfl⟩
    simp [pool, hl i hy]
  calc
    (A : Set V).ncard ≤ ((s.map vec).toFinset : Set V).ncard := Set.ncard_le_ncard inc
    _ = (s.map vec).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (s.map vec).length := List.toFinset_card_le _
    _ = s.length := List.length_map _
    _ ≤ 4 := small

end PEqualNP.Outside.L_pcx_090.Cert

theorem PEqualNP.Outside.L_pcx_090 :
    ∀ (A : AffineSubspace (ZMod 2) (Fin 4 → ZMod 2)) (c : ZMod 2), (∀ y ∈ A, y 0 * y 1 + y 2 * y 3 = c) → Set.ncard (A : Set (Fin 4 → ZMod 2)) ≤ 4 := by
  intro A c hc
  have zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h := zero_or_one c
  rcases h with h | h
  · subst c
    exact L_pcx_090.Cert.bound A false hc
  · subst c
    exact L_pcx_090.Cert.bound A true hc

