import PEqualNP.CircuitLowerBounds.RegularClique.Model
import PEqualNP.CircuitLowerBounds.RegularClique.Score

open scoped Classical
namespace PEqualNP.CircuitLowerBounds.RegularClique.Reduction
theorem native (prior : PEqualNP.CircuitLowerBounds.CliqueInnerProduct.IPBound) :
∀ (m : ℕ), 6 ≤ m →
  let n := 32*m+1
  let U := (Finset.univ : Finset (Fin n)).powersetCard 2
  ∀ (b : ℕ) (w : Fin b → ↥U → ℝ) (cut : Fin b → ℝ) (c : Fin b → ℤ) (top : ℤ),
    (∀ g ∈ U.powersetCard (n.choose 2 / 2),
      (∀ x : Fin n, (g.filter (fun e => x∈e)).card = 16*m) →
      ((top ≤ ∑ j, c j * (if cut j ≤ ∑ e, w j e * (if e.val∈g then 1 else 0) then 1 else 0)) ↔
        ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (4*m), S.powersetCard 2 ⊆ g)) →
    (2 : ℤ)^m ≤ (2 * (∑ j, |c j|) * ((m:ℤ)+2))^2 := by
  intro m hm n es b w cut c top correct
  have eq (x y : Fin m → Bool) := Iff.trans
    (correct (graph x y) (layer hm x y) (regular hm x y))
    (Iff.trans (cliqueModel hm (extend x) (extend y)) (ipOdd x y))
  let classifier (x y : Fin m → Bool) (d : ∀ e : ↥(U m), Decidable (e.val∈graph x y)) :=
    (top ≤ ∑ j, c j * (if cut j ≤ ∑ e, w j e * @ite ℝ (e.val∈graph x y) (d e) 1 0 then 1 else 0)) ↔
      (Finset.univ.filter (fun i : Fin m => x i=true ∧ y i=true)).card%2=1
  have ok (x y : Fin m → Bool) : classifier x y (fun e => Classical.propDecidable (e.val∈graph x y)) := by
    have src : classifier x y (fun e => Finset.decidableMem e.val (graph x y)) := eq x y
    have same : (fun e : ↥(U m) => Finset.decidableMem e.val (graph x y)) =
        (fun e : ↥(U m) => Classical.propDecidable (e.val∈graph x y)) := Subsingleton.elim _ _
    exact (congrArg (classifier x y) same).mp src
  exact PEqualNP.CircuitLowerBounds.RegularClique.Score.floor (E:=↥(U m)) prior m b (lt_of_lt_of_le (by decide : 0<6) hm)
    (fun e x y => e.val∈graph x y) (oneEdge hm) w cut c top ok

#print axioms native
end PEqualNP.CircuitLowerBounds.RegularClique.Reduction
