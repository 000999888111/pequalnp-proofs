import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Edges

namespace PEqualNP.CircuitLowerBounds.CliqueInnerProduct
open Finset PEqualNP.CircuitLowerBounds
open CliqueParity.ParityBlocks CliqueWindow.UniformCliqueLayer
open scoped Classical

def hits {t} (X : Finset (Input t)) :=
  (univ : Finset (Fin t)).filter (fun i => val X (.inl i)=true ∧ val X (.inr i)=true)
def before {t} (X : Finset (Input t)) (j : Nat) := (hits X).filter (fun i => i.val<j)
def parity {t} (X : Finset (Input t)) (j : Nat) : Bool := decide ((before X j).card%2=1)
theorem first {t} (X : Finset (Input t)) : parity X 0=false := by simp [parity,before]
theorem last {t} (X : Finset (Input t)) : parity X t=true ↔ (hits X).card%2=1 := by
  have full : before X t=hits X := filter_true_of_mem (fun i _ => i.isLt)
  simp [parity,full]

theorem next {t} (X : Finset (Input t)) (i : Fin t) :
    parity X (i.val+1)= (parity X i.val ^^ (val X (.inl i) && val X (.inr i))) := by
  have split : before X (i.val+1)=if i∈hits X then insert i (before X i.val) else before X i.val := by
    ext j
    by_cases eq : j=i
    · subst j; by_cases h : i∈hits X <;> simp [before,h]
    · have ne : j.val≠i.val := fun h => eq (Fin.ext h)
      have iff : j.val < i.val+1 ↔ j.val < i.val := by omega
      by_cases h : i∈hits X
      · simp only [before,mem_filter,ite_eq_left h,mem_insert,eq,false_or,iff]
      · simp only [before,mem_filter,ite_eq_right h,iff]
  have fresh : i∉before X i.val := by simp [before]
  cases a : val X (.inl i) <;> cases b : val X (.inr i) <;>
    simp [parity,split,hits,a,b,fresh,Nat.add_mod];
    first | omega | (apply Bool.eq_iff_iff.mpr; simp; omega)

theorem walk {t} (X : Finset (Input t)) :
    clan (graphOf X) (t+2) ↔ (hits X).card%2=1 := by
  have card : Fintype.card (Slot t)=t+2 := by simp [Slot]
  change clan (make (adj X)) _ ↔ _
  rw [←card,select _ (adjSym X) (adjApart X)]
  constructor
  · rintro ⟨s,all⟩
    have an (i : Fin (t+1)) : anchor X i (s (some i)) := all none (some i) (by simp)
    have starts : (s (some 0)).1=false := (an 0).1 rfl
    have ends : (s (some (Fin.last t))).1=true := by simpa [anchor] using (an (Fin.last t)).2
    have guessed (i : Fin t) : (s (some i.castSucc)).2=val X (.inl i) := by
      simpa [Fin.castSucc, i.isLt] using (an i.castSucc).2
    have follow (i : Fin t) : (s (some i.succ)).1 =
        ((s (some i.castSucc)).1 ^^ (val X (.inl i) && val X (.inr i))) := by
      have dif : some i.castSucc≠some i.succ := by
        intro eq
        have e := congrArg Fin.val (Option.some.inj eq)
        simp at e
      have both := all (some i.castSucc) (some i.succ) dif
      change _ ∧ step X _ _ _ _ ∧ _ at both
      simpa [step,guessed] using both.2.1
    have law (i : Fin (t+1)) : (s (some i)).1=parity X i.val := by
      induction i using Fin.induction with
      | zero => simpa [first] using starts
      | succ i ih =>
        change (s (some i.castSucc)).1=parity X i.val at ih
        rw [follow,Fin.val_succ,next,ih]
    exact (last X).1 ((law (Fin.last t)).symm.trans ends)
  · intro odd
    let state (i : Fin (t+1)) : State :=
      (parity X i.val,if h : i.val<t then val X (.inl ⟨i.val,h⟩) else false)
    let s : Slot t → State := fun j => match j with
      | none => (false,false)
      | some i => state i
    have an (i : Fin (t+1)) : anchor X i (state i) := by
      constructor
      · intro h; simp [state,h,first]
      · by_cases lt : i.val<t
        · simp [state,lt]
        · have eq : i.val=t := by have := i.isLt; omega
          simpa [state,lt,eq] using (last X).2 odd
    have st (i j : Fin (t+1)) : step X i (state i) j (state j) := by
      unfold step
      split
      · rename_i eq
        have lt : i.val<t := by have := j.isLt; omega
        simpa [state,lt,←eq] using next X (⟨i.val,lt⟩ : Fin t)
      · trivial
    refine ⟨s,?_⟩
    intro i j dif
    cases i with
    | none => cases j with
      | none => exact (dif rfl).elim
      | some j => exact an j
    | some i => cases j with
      | none => exact an i
      | some j => exact ⟨fun h => dif (congrArg some h),st i j,st j i⟩

#print axioms walk
end PEqualNP.CircuitLowerBounds.CliqueInnerProduct
