import PEqualNP.CircuitLowerBounds.CliqueParity.Projection

namespace PEqualNP.CircuitLowerBounds.CliqueParity

namespace ParityLiterals
open Finset ParityBlocks ParityEdges ParityWindow
open PEqualNP.CircuitLowerBounds.CliqueWindow.WindowParameters
open PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open scoped Classical

inductive Lit (k : Nat)
  | constant (b : Bool)
  | signed (i : Fin k) (invert : Bool)
deriving DecidableEq

def Lit.eval {k} : Lit k → (Nat → Bool) → Bool
  | .constant b, _ => b
  | .signed i flip, x => x i.val ^^ flip

def byLiteral {V : Type} (k : Nat) (F : (Nat → Bool) → E V) :=
  ∀ e : Finset V, ∃ l : Lit k, ∀ x, (e∈F x ↔ l.eval x=true)

theorem active (n : Nat) : byLiteral (n+1) (graph n) := by
  classical
  intro e
  by_cases named : ∃ w : Wire n, pairSet w=e
  · obtain ⟨w,rfl⟩ := named
    have mem (x) : pairSet w∈graph n x ↔ w.2∈choices x w.1 := by
      rw [←wireMem]
      constructor
      · rintro h
        obtain ⟨v,hv,eq⟩ := mem_image.mp h
        exact embed eq ▸ hv
      · exact fun h => mem_image_of_mem _ h
    by_cases sp : cyclePair w.1
    · let j := index w.1
      have bound : j<n+1 := by
        dsimp [j,index]
        split <;> first | exact w.1.val.1.isLt | omega
      let a := w.2.1
      let b := w.2.2
      refine ⟨.signed ⟨j,bound⟩ (!(a ^^ b)),?_⟩
      intro x
      rw [mem]
      change (a,b)∈choices x w.1 ↔ (x j ^^ !(a ^^ b))=true
      have prop : ∀ a b t : Bool, (∃ z : Bool, (z,z ^^ t)=(a,b)) ↔ (t ^^ !(a ^^ b))=true := by decide
      simpa only [choices,ite_eq_left sp,mem_image,mem_univ,true_and,j] using prop a b (x j)
    · refine ⟨.constant true,fun x => ?_⟩
      rw [mem]; simp [choices,sp,Lit.eval]
  · refine ⟨.constant false,fun x => ?_⟩
    simp only [Lit.eval,Bool.false_eq_true,iff_false]
    intro hit
    obtain ⟨w,_,eq⟩ := mem_image.mp hit
    exact named ⟨w,eq⟩

theorem addFixed {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    {k : Nat} {F : (Nat → Bool) → E A} (literal : byLiteral k F) (fixed : E B) :
    byLiteral k (fun x => join (F x) fixed) := by
  classical
  intro e
  by_cases right : e∈lift (.inr : B ↪ A⊕B) fixed
  · exact ⟨.constant true,fun _ => iff_of_true (mem_union_right _ right) rfl⟩
  have eq (x) : e∈join (F x) fixed ↔ e∈lift .inl (F x) := mem_union.trans (or_iff_left right)
  by_cases left : ∃ z : Finset A, z.map (.inl : A ↪ A⊕B)=e
  · obtain ⟨z,rfl⟩ := left
    obtain ⟨l,yes⟩ := literal z
    exact ⟨l, fun x => (eq x).trans ((memLift _ _ _).trans (yes x))⟩
  · refine ⟨.constant false,fun x => ?_⟩
    rw [eq]; simp only [Lit.eval,Bool.false_eq_true,iff_false]
    intro hit
    obtain ⟨z,_,e⟩ := mem_map.mp hit
    exact left ⟨z,e⟩

theorem halfLayer (u : Nat) :
    ∃ F : (Nat → Bool) → E (Site u), byLiteral (k u) F ∧ ∀ x,
      F x∈(edgeSet (Site u)).powersetCard ((4*(k u)^2).choose 2/2) ∧
      ¬ PEqualNP.CircuitLowerBounds.CliqueWindow.ComplementTheta.low (rel (F x)) (k u) ∧
      (clan (F x) (k u) ↔ ParityPairs.parity x (k u)=false) := by
  obtain ⟨G,H,correct⟩ := projection u
  have big := kbig u
  have signed := addFixed (addFixed (active (k u-1)) G) H
  let F := fun x => join (join (graph (k u-1) x) G) H
  exact ⟨F,Eq.mp (congrArg (fun z => byLiteral z F) (Nat.sub_add_cancel (show 1≤k u by omega))) signed,correct⟩

end ParityLiterals

end PEqualNP.CircuitLowerBounds.CliqueParity
