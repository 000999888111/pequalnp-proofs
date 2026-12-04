import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Projection
import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Scores

namespace PEqualNP.CircuitLowerBounds.CliqueInnerProduct
open Finset PEqualNP.CircuitLowerBounds EdgeBalance97 CliqueBank97
open CliqueWindow.UniformCliqueLayer CliqueWindow.WindowParameters CliqueParity.ParityBlocks CliqueParity.ParityWindow
open scoped Classical

def IPBound : Prop :=
∀ (n m : ℕ) (c : Fin m → ℤ) (t0 : ℤ) (a b : Fin m → (Fin n → Bool) → ℤ) (t : Fin m → ℤ), 0 < n → (∀ x y : Fin n → Bool, (t0 ≤ ∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0)) ↔ (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1) → (2 : ℤ) ^ n ≤ (2 * (∑ j : Fin m, |c j|) * ((n : ℤ) + 2)) ^ 2

noncomputable def edgeScore {V : Type} [Fintype V] [DecidableEq V] (w : Edge (V:=V) → ℤ) (G : E V) :=
  ∑ e, w e * (if e.val∈G then 1 else 0)
noncomputable def accepts {V : Type} [Fintype V] [DecidableEq V] {m}
    (c th : Fin m → ℤ) (w : Fin m → Edge (V:=V) → ℤ) (cut : ℤ) (G : E V) : Prop :=
  cut ≤ ∑ j, c j * (if th j ≤ edgeScore (w j) G then 1 else 0)

theorem floor (prior : IPBound) {V : Type} [Fintype V] [DecidableEq V]
    (t m : Nat) (nt : 0<t) (k edges : Nat) (good : E V → Prop)
    (F : Finset (Input t) → E V) (sg : signedEdges F)
    (red : ∀ X, F X∈(edgeSet V).powersetCard edges ∧ good (F X) ∧ (clan (F X) k ↔ (hits X).card%2=1))
    (c th : Fin m → ℤ) (w : Fin m → Edge (V:=V) → ℤ) (cut : ℤ)
    (correct : ∀ G∈(edgeSet V).powersetCard edges, good G → (accepts c th w cut G ↔ clan G k)) :
    (2:ℤ)^t ≤ (2*(∑ j, |c j|)*((t:ℤ)+2))^2 := by
  choose a b eq using fun j => bankSplit (fun e : Edge (V:=V) => fun X => e.val∈F X)
    (fun e => sg e.val) (w j)
  apply prior t m c cut a b th nt
  intro x y
  let X := both x y
  obtain ⟨layer,highTheta,test⟩ := red X
  have scores (j : Fin m) : edgeScore (w j) (F X)=a j x+b j y := by
    rw [←eq j x y]
    apply Finset.sum_congr rfl
    intro e _
    by_cases on : e.val∈F (both x y) <;> simp [X,on]
  have h := (correct (F X) layer highTheta).trans test
  unfold accepts at h
  simp_rw [scores] at h
  simpa [X,hits,val,both] using h

theorem budget (u : Nat) : 0<k u/10 ∧ 4*(k u/10+2)≤k u := by
  have := kbig u
  omega

#print axioms floor
end PEqualNP.CircuitLowerBounds.CliqueInnerProduct
