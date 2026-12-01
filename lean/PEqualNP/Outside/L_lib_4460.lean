import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4460

def relD : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 6, 9, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))

def bitD (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHullD (k : Nat) (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitD k (p i)) = bitD k (x i)

noncomputable def hullD (k : Nat) (R : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  @Finset.filter (Fin 4 → Bool) (fun x => InHullD k R x) (fun x => Classical.propDecidable (InHullD k R x)) Finset.univ

def pt (a : Nat) : Fin 4 → Bool := fun i => a.testBit i.val

def cf (p : Fin 4 → Bool) : ZMod 3 := if p = pt 2 then 1 else if p = pt 4 then 1 else if p = pt 6 then 2 else 0

set_option maxRecDepth 100000 in
theorem in_hull : pt 0 ∈ hullD 3 relD := by
  have h1 : (∑ p ∈ relD, cf p) = 1 := by decide +kernel
  have h2 : ∀ i, (∑ p ∈ relD, cf p * bitD 3 (p i)) = bitD 3 (pt 0 i) := by decide +kernel
  exact (@Finset.mem_filter (Fin 4 → Bool) (fun x => InHullD 3 relD x) (fun x => Classical.propDecidable (InHullD 3 relD x)) Finset.univ (pt 0)).mpr ⟨Finset.mem_univ _, cf, h1, h2⟩

set_option maxRecDepth 100000 in
theorem not_in_rel : pt 0 ∉ relD := by decide +kernel

end PEqualNP.Outside.L_lib_4460

theorem PEqualNP.Outside.L_lib_4460 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 6, 9, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  change PEqualNP.Outside.L_lib_4460.relD = PEqualNP.Outside.L_lib_4460.hullD 3 PEqualNP.Outside.L_lib_4460.relD at h
  have hx := PEqualNP.Outside.L_lib_4460.in_hull
  rw [← h] at hx
  exact PEqualNP.Outside.L_lib_4460.not_in_rel hx
