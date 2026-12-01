import PEqualNP.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

namespace PEqualNP.Outside.L_pcx_078

open PEqualNP.ProofComplexity
open scoped BigOperators

private def assignmentVector {n : ℕ} (a : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i => if a i = true then 1 else 0

private theorem assignmentVector_injective (n : ℕ) :
    Function.Injective (assignmentVector (n := n)) := by
  intro a b h
  funext i
  have hi := congrFun h i
  cases ha : a i <;> cases hb : b i <;> simp [assignmentVector, ha, hb] at hi ⊢

private def row {n : ℕ} (q : LinEq (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ q.1 then 1 else 0

private theorem dotProduct_row {n : ℕ} (a : Fin n → Bool) (q : LinEq (Fin n)) :
    dotProduct (assignmentVector a) (row q) =
      ((q.1.filter (fun i => a i = true)).card : ZMod 2) := by
  rw [Finset.natCast_card_filter]
  unfold dotProduct
  have hs : Finset.univ.filter (fun i => i ∈ q.1) = q.1 := by
    ext i
    simp
  calc
    _ = ∑ i : Fin n, if i ∈ q.1 then assignmentVector a i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ q.1 <;> simp [row, hi]
    _ = _ := by
      rw [← Finset.sum_filter, hs]
      rfl

private theorem dotProduct_eq_of_falsify {n : ℕ} {a b : Fin n → Bool}
    {q : LinEq (Fin n)} (ha : ¬ LinEqSat a q) (hb : ¬ LinEqSat b q) :
    dotProduct (assignmentVector a) (row q) =
      dotProduct (assignmentVector b) (row q) := by
  have h : Odd (q.1.filter (fun i => a i = true)).card ↔
      Odd (q.1.filter (fun i => b i = true)).card := by
    by_cases hq : q.2 = true
    · simp only [LinEqSat, hq, iff_true] at ha hb
      exact iff_of_false ha hb
    · exact iff_of_true
        (Classical.byContradiction fun h => ha (iff_of_false h hq))
        (Classical.byContradiction fun h => hb (iff_of_false h hq))
  rw [dotProduct_row, dotProduct_row, ZMod.natCast_eq_natCast_iff']
  rw [Nat.odd_iff, Nat.odd_iff] at h
  omega

private theorem countFalsifiers (n : ℕ) (C : LinClause (Fin n)) :
    Nat.card {a : Fin n → Bool // ¬ LinClauseSat a C} * 2 ^ linRank C ≤ 2 ^ n := by
  classical
  let S : Set (Fin n → ZMod 2) := row '' (C : Set (LinEq (Fin n)))
  let W := Submodule.span (ZMod 2) S
  let F := {a : Fin n → Bool // ¬ LinClauseSat a C}
  change Nat.card F * 2 ^ linRank C ≤ 2 ^ n
  by_cases hF : Nonempty F
  · obtain ⟨a₀⟩ := hF
    let e := dotProductEquiv (ZMod 2) (Fin n)
    let f : F → W.dualAnnihilator := fun a =>
      ⟨e (assignmentVector a.val - assignmentVector a₀.val), by
        change _ ∈ ((Submodule.span (ZMod 2) S).dualAnnihilator :
          Set (Module.Dual (ZMod 2) (Fin n → ZMod 2)))
        rw [Submodule.coe_dualAnnihilator_span]
        intro w hw
        obtain ⟨q, hq, rfl⟩ := hw
        change dotProduct (assignmentVector a.val - assignmentVector a₀.val) (row q) = 0
        rw [sub_dotProduct, dotProduct_eq_of_falsify
          (fun h => a.property ⟨q, hq, h⟩) (fun h => a₀.property ⟨q, hq, h⟩), sub_self]⟩
    have hf : Function.Injective f := by
      intro a b hab
      have h := e.injective (congrArg Subtype.val hab)
      exact Subtype.ext (assignmentVector_injective n (sub_left_inj.mp h))
    letI : Finite (Module.Dual (ZMod 2) (Fin n → ZMod 2)) :=
      Finite.of_injective e.symm e.symm.injective
    have hcard := Nat.card_le_card_of_injective f hf
    have hfield : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ↥W.dualAnnihilator), hfield] at hcard
    calc
      _ ≤ 2 ^ Module.finrank (ZMod 2) W.dualAnnihilator * 2 ^ linRank C :=
        Nat.mul_le_mul_right _ hcard
      _ = _ := by
        have hr : linRank C = Module.finrank (ZMod 2) W := rfl
        rw [← pow_add, hr, add_comm, Subspace.finrank_add_finrank_dualAnnihilator_eq,
          Module.finrank_pi, Fintype.card_fin]
  · letI : IsEmpty F := ⟨fun a => hF ⟨a⟩⟩
    simp only [Nat.card_of_isEmpty, zero_mul, Nat.zero_le]

end PEqualNP.Outside.L_pcx_078

theorem PEqualNP.Outside.L_pcx_078 : ∀ (n : ℕ) (C : PEqualNP.ProofComplexity.LinClause (Fin n)), Nat.card {a : Fin n → Bool // ¬ PEqualNP.ProofComplexity.LinClauseSat a C} * 2 ^ PEqualNP.ProofComplexity.linRank C ≤ 2 ^ n := by
  exact PEqualNP.Outside.L_pcx_078.countFalsifiers
