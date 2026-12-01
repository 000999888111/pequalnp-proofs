import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5016

def relD : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 16, 18, 20, 24, 28, 30, 32, 33, 36, 40, 44, 45, 48, 49, 50, 52, 54, 56, 57, 60, 61, 62, 65, 66, 67, 70, 71, 73, 75, 77, 78, 79, 82, 83, 87, 91, 94, 95, 97, 99, 103, 107, 109, 111, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

def bitD (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHullD (k : Nat) (R : Finset (Fin 7 → Bool)) (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitD k (p i)) = bitD k (x i)

noncomputable def hullD (k : Nat) (R : Finset (Fin 7 → Bool)) : Finset (Fin 7 → Bool) :=
  @Finset.filter (Fin 7 → Bool) (fun x => InHullD k R x) (fun x => Classical.propDecidable (InHullD k R x)) Finset.univ

def pt (a : Nat) : Fin 7 → Bool := fun i => a.testBit i.val

def cf (p : Fin 7 → Bool) : ZMod 2 := if p = pt 0 then 1 else if p = pt 1 then 1 else if p = pt 2 then 1 else 0

set_option maxRecDepth 100000 in
theorem in_hull : pt 3 ∈ hullD 2 relD := by
  have h1 : (∑ p ∈ relD, cf p) = 1 := by decide +kernel
  have h2 : ∀ i, (∑ p ∈ relD, cf p * bitD 2 (p i)) = bitD 2 (pt 3 i) := by decide +kernel
  exact (@Finset.mem_filter (Fin 7 → Bool) (fun x => InHullD 2 relD x) (fun x => Classical.propDecidable (InHullD 2 relD x)) Finset.univ (pt 3)).mpr ⟨Finset.mem_univ _, cf, h1, h2⟩

set_option maxRecDepth 100000 in
theorem not_in_rel : pt 3 ∉ relD := by decide +kernel

end PEqualNP.Outside.L_lib_5016

theorem PEqualNP.Outside.L_lib_5016 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 16, 18, 20, 24, 28, 30, 32, 33, 36, 40, 44, 45, 48, 49, 50, 52, 54, 56, 57, 60, 61, 62, 65, 66, 67, 70, 71, 73, 75, 77, 78, 79, 82, 83, 87, 91, 94, 95, 97, 99, 103, 107, 109, 111, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel)) := by
  intro h
  change PEqualNP.Outside.L_lib_5016.relD = PEqualNP.Outside.L_lib_5016.hullD 2 PEqualNP.Outside.L_lib_5016.relD at h
  have hx := PEqualNP.Outside.L_lib_5016.in_hull
  rw [← h] at hx
  exact PEqualNP.Outside.L_lib_5016.not_in_rel hx
