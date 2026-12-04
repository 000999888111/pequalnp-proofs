import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Slots

namespace PEqualNP.CircuitLowerBounds.CliqueInnerProduct
open Finset EdgeBalance97 PEqualNP.CircuitLowerBounds
open CliqueParity.ParityBlocks CliqueWindow.UniformCliqueLayer
open scoped Classical

abbrev Input (t : Nat) := Fin t ⊕ Fin t
abbrev State := Bool × Bool
abbrev Slot (t : Nat) := Option (Fin (t+1))
abbrev Vertex (t : Nat) := Slot t × State
def val {t} (X : Finset (Input t)) (i : Input t) : Bool := decide (i∈X)
def anchor {t} (X : Finset (Input t)) (i : Fin (t+1)) (a : State) : Prop :=
  (i.val=0 → a.1=false) ∧ (if h : i.val<t then a.2=val X (.inl ⟨i.val,h⟩) else a.1=true)
def step {t} (X : Finset (Input t)) (i : Fin (t+1)) (a : State) (j : Fin (t+1)) (b : State) : Prop :=
  if h : i.val+1=j.val then b.1=(a.1 ^^ (a.2 && val X (.inr ⟨i.val,by have := j.isLt; omega⟩))) else True

def adj {t} (X : Finset (Input t)) : Vertex t → Vertex t → Prop
  | (none,_),(none,_) => False
  | (none,_),(some j,b) => anchor X j b
  | (some i,a),(none,_) => anchor X i a
  | (some i,a),(some j,b) => i≠j ∧ step X i a j b ∧ step X j b i a

theorem adjSym {t} (X : Finset (Input t)) (p q : Vertex t) : adj X p q → adj X q p := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  cases i <;> cases j <;> simp only [adj] <;> first | exact id | exact fun h => ⟨h.1.symm,h.2.2,h.2.1⟩
theorem adjApart {t} (X : Finset (Input t)) (p q : Vertex t) : adj X p q → p.1≠q.1 := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  cases i <;> cases j <;> simp [adj]; tauto

theorem anchorSigned {t} (i : Fin (t+1)) (a : State) : signed (fun X => anchor X i a) := by
  by_cases h : i.val<t
  · simpa only [anchor,dite_eq_left h,val] using
      oneBit (.inl ⟨i.val,h⟩ : Input t) (fun b => (i.val=0 → a.1=false) ∧ a.2=b)
  · simpa only [anchor,dite_eq_right h] using fixedBit (I:=Input t) ((i.val=0 → a.1=false) ∧ a.1=true)

theorem edgeSigned {t} (p q : Vertex t) : signed (fun X => adj X p q) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  cases i with
  | none => cases j with
    | none => exact fixedBit False
    | some j => exact anchorSigned j b
  | some i => cases j with
    | none => exact anchorSigned i a
    | some j =>
      by_cases h : i.val+1=j.val
      · have no : ¬j.val+1=i.val := by omega
        have lt : i.val<t := by have := j.isLt; omega
        simpa only [adj,step,dite_eq_left h,dite_eq_right no,and_true,val] using
          oneBit (.inr ⟨i.val,lt⟩ : Input t) (fun s => i≠j ∧ b.1=(a.1 ^^ (a.2 && s)))
      · by_cases h' : j.val+1=i.val
        · have lt : j.val<t := by have := i.isLt; omega
          simpa only [adj,step,dite_eq_right h,dite_eq_left h',true_and,val] using
            oneBit (.inr ⟨j.val,lt⟩ : Input t) (fun s => i≠j ∧ a.1=(b.1 ^^ (b.2 && s)))
        · simpa only [adj,step,dite_eq_right h,dite_eq_right h',and_true] using fixedBit (I:=Input t) (i≠j)

noncomputable def graphOf {t} (X : Finset (Input t)) := make (adj X)
theorem legalMake {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) : make R ⊆ edgeSet V := by
  intro e he
  exact (Finset.mem_filter.mp he).1

theorem legalGraph {t} (X : Finset (Input t)) : graphOf X⊆edgeSet (Vertex t) :=
  legalMake (adj X)

theorem graphSigns (t : Nat) : signedEdges (@graphOf t) := makeSigned adj adjSym edgeSigned
#print axioms graphSigns
end PEqualNP.CircuitLowerBounds.CliqueInnerProduct
