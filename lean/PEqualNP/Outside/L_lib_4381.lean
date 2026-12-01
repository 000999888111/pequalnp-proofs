import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4381

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def R : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ ({2} : Finset Nat))

def InHull (k : Nat) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

-- The coordinate-sum argument follows the accepted file L_lib_4383.lean
-- at commit 55beacba3b823be2a5b1585de12511de49f39bac, specialized to weight two.
lemma self_mem (k : Nat) (x : Fin 4 → Bool) (hx : x ∈ R) : InHull k x := by
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp [Finset.sum_ite_eq', hx]
  · intro i
    simp [ite_mul, Finset.sum_ite_eq', hx]

lemma invariant (k : Nat) (key : ∀ p ∈ R, ∑ i, bit k (p i) = 2)
    (x : Fin 4 → Bool) (hx : InHull k x) : ∑ i, bit k (x i) = 2 := by
  obtain ⟨c, h1, h2⟩ := hx
  calc
    ∑ i, bit k (x i) = ∑ i, ∑ p ∈ R, c p * bit k (p i) := by simp only [h2]
    _ = ∑ p ∈ R, c p * ∑ i, bit k (p i) := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = ∑ p ∈ R, c p * 2 := Finset.sum_congr rfl (fun p hp => by rw [key p hp])
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

lemma back4 (x : Fin 4 → Bool) (hx : InHull 4 x) : x ∈ R := by
  have key : ∀ p ∈ R, ∑ i, bit 4 (p i) = 2 := by decide
  have back : ∀ x : Fin 4 → Bool, (∑ i, bit 4 (x i)) = 2 → x ∈ R := by decide
  exact back x (invariant 4 key x hx)

lemma back3 (x : Fin 4 → Bool) (hx : InHull 3 x) : x ∈ R := by
  have key : ∀ p ∈ R, ∑ i, bit 3 (p i) = 2 := by decide
  have back : ∀ x : Fin 4 → Bool, (∑ i, bit 3 (x i)) = 2 → x ∈ R := by decide
  exact back x (invariant 3 key x hx)

lemma zero_hull : InHull 2 (fun _ => false) := by
  refine ⟨fun p => if p = ![true, true, false, false] ∨
    p = ![true, false, true, false] ∨ p = ![false, true, true, false] then 1 else 0, ?_⟩
  decide

end PEqualNP.Outside.L_lib_4381

theorem PEqualNP.Outside.L_lib_4381 : (
let weightRel : Finset Nat → Finset (Fin 4 → Bool) := fun W => Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ W)
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
(weightRel {2}).card = 6 ∧
  hull 4 (weightRel {2}) = weightRel {2} ∧
  hull 3 (weightRel {2}) = weightRel {2} ∧
  hull 2 (weightRel {2}) ≠ weightRel {2}) := by
  classical
  intro weightRel bit InHull hull
  refine ⟨by decide, ?_, ?_, ?_⟩
  · ext x
    change x ∈ Finset.univ.filter (fun x => PEqualNP.Outside.L_lib_4381.InHull 4 x) ↔ x ∈ PEqualNP.Outside.L_lib_4381.R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨PEqualNP.Outside.L_lib_4381.back4 x, PEqualNP.Outside.L_lib_4381.self_mem 4 x⟩
  · ext x
    change x ∈ Finset.univ.filter (fun x => PEqualNP.Outside.L_lib_4381.InHull 3 x) ↔ x ∈ PEqualNP.Outside.L_lib_4381.R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨PEqualNP.Outside.L_lib_4381.back3 x, PEqualNP.Outside.L_lib_4381.self_mem 3 x⟩
  · intro h
    have hz : (fun _ : Fin 4 => false) ∈ hull 2 (weightRel {2}) := by
      change (fun _ : Fin 4 => false) ∈ Finset.univ.filter (fun x => PEqualNP.Outside.L_lib_4381.InHull 2 x)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_4381.zero_hull⟩
    rw [h] at hz
    have hn : (fun _ : Fin 4 => false) ∉ weightRel {2} := by decide
    exact hn hz
