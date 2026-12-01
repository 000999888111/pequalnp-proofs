import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_4874.Certificate


def bit (k : Nat) (b : Bool) : ZMod k := if b then 1 else 0

def InHull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  @Finset.filter _ (fun x => InHull k R x) (fun x => Classical.propDecidable _) Finset.univ


theorem unequal {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool)
    (hx : InHull k R x) (hout : x ∉ R) : hull k R ≠ R := by
  classical
  intro heq
  have hx' : x ∈ hull k R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  rw [heq] at hx'
  exact hout hx'
def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 24, 25, 33, 36, 41, 44, 57, 70, 83, 86, 91, 94, 102, 103, 113, 115, 117, 118, 119, 121, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
def outside : Fin 7 → Bool := ![true, false, true, false, false, false, false]
def coeff (p : Fin 7 → Bool) : ZMod 3 := if p = ![false, false, false, false, false, false, false] then 2 else if p = ![true, false, false, false, false, false, false] then 1 else if p = ![false, false, true, false, false, false, false] then 1 else 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem linear_combination :
    (∑ p ∈ rel, coeff p) = 1 ∧ ∀ i, (∑ p ∈ rel, coeff p * (if p i then 1 else 0 : ZMod 3)) =
      (if outside i then 1 else 0 : ZMod 3) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem outside_rel : outside ∉ rel := by decide +kernel
end PEqualNP.Outside.L_lib_4874.Certificate
open PEqualNP.Outside.L_lib_4874.Certificate in
theorem PEqualNP.Outside.L_lib_4874 : 
  ¬ (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 24, 25, 33, 36, 41, 44, 57, 70, 83, 86, 91, 94, 102, 103, 113, 115, 117, 118, 119, 121, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 3 rel) :=
  Ne.symm (unequal (k := 3) rel outside ⟨coeff,linear_combination⟩ outside_rel)
