import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4467

abbrev Pt (n : ℕ) := Fin n → Bool

def bitval (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

noncomputable def Hull (k : ℕ) {n : ℕ} (R : Finset (Pt n)) : Finset (Pt n) :=
  @Finset.filter (Pt n) (fun x => ∃ c : Pt n → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitval k (p i)) = bitval k (x i))
    (fun p => Classical.propDecidable _) Finset.univ

theorem included (k : ℕ) {n : ℕ} (R : Finset (Pt n)) (x : Pt n) (hx : x ∈ R) :
    x ∈ Hull k R := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp [hx]
  · intro i
    simp [ite_mul, hx]

theorem fullHull (k n : ℕ) :
    Hull k (Finset.univ : Finset (Pt n)) = Finset.univ := by
  apply Finset.Subset.antisymm
  · exact Finset.subset_univ _
  · intro x hx
    exact included k _ x hx

theorem emptyHull (k n : ℕ) (hne : (0 : ZMod k) ≠ 1) :
    Hull k (∅ : Finset (Pt n)) = ∅ := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨_, c, h, _⟩ := Finset.mem_filter.mp hx
    exact (hne (by simpa using h)).elim
  · intro hx
    exact included k ∅ x hx

def ev (k : ℕ) {n : ℕ} (a : Fin n → ZMod k) (x : Pt n) : ZMod k :=
  ∑ i, a i * bitval k (x i)

theorem affineSection (k : ℕ) {n t : ℕ} (R : Finset (Pt n)) (a : Fin t → Fin n → ZMod k)
    (b : Fin t → ZMod k) (spec : ∀ x, x ∈ R ↔ ∀ j, ev k (a j) x = b j) :
    Hull k R = R := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨_, c, hc, hm⟩ := Finset.mem_filter.mp hx
    apply (spec x).mpr
    intro j
    calc
      ev k (a j) x = ∑ i, a j i * (∑ p ∈ R, c p * bitval k (p i)) := by simp only [ev, hm]
      _ = ∑ i, ∑ p ∈ R, c p * (a j i * bitval k (p i)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = ∑ p ∈ R, c p * ev k (a j) p := by
        rw [Finset.sum_comm]
        simp only [ev, Finset.mul_sum]
      _ = ∑ p ∈ R, c p * b j := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(spec p).mp hp j]
      _ = b j := by rw [← Finset.sum_mul, hc, one_mul]
  · exact included k R x

def givenRelation : Finset (Pt 4) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))

def coefficients : Fin 1 → Fin 4 → ZMod 4 := ![![2, 2, 2, 2]]

def constants : Fin 1 → ZMod 4 := ![2]

end PEqualNP.Outside.L_lib_4467

open PEqualNP.Outside.L_lib_4467 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem PEqualNP.Outside.L_lib_4467 : (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 4 rel
  ) := by
  change givenRelation = Hull 4 givenRelation
  apply Eq.symm
  change Hull 4 givenRelation = givenRelation
  exact affineSection 4 givenRelation coefficients constants (by decide +kernel)
