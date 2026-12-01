import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4384_aux

abbrev Point := Fin 1 → Bool

def digit (k : ℕ) (b : Bool) : ZMod k := if b then 1 else 0

def inHull (k : ℕ) (R : Finset Point) (x : Point) : Prop :=
  ∃ c : Point → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * digit k (p i)) = digit k (x i)

noncomputable def hull (k : ℕ) (R : Finset Point) : Finset Point :=
  @Finset.filter Point (fun x => inHull k R x) (fun x => Classical.propDecidable (inHull k R x))
    Finset.univ

def relation : Finset Point :=
  Finset.univ.filter fun p =>
    (∑ i : Fin 1, if p i = true then 2 ^ (i : ℕ) else 0 : ℕ) ∈ ({} : Finset ℕ) ↔ (0 : ℕ) = 1

lemma relationIsUniverse : relation = Finset.univ := by
  ext x
  simp [relation]

lemma hullOfUniverse : hull 2 (Finset.univ : Finset Point) = Finset.univ := by
  classical
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp
  · intro i
    simp [ite_mul]

end PEqualNP.Outside.L_lib_4384_aux

open PEqualNP.Outside.L_lib_4384_aux in
theorem PEqualNP.Outside.L_lib_4384 :
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 1 → Bool) → (Fin 1 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 1 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 1 → Bool) → Finset (Fin 1 → Bool) := fun k R =>
    @Finset.filter (Fin 1 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 1 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 1, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
  rel = hull 2 rel := by
  change relation = hull 2 relation
  rw [relationIsUniverse, hullOfUniverse]
