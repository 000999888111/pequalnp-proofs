import PEqualNP.CircuitLowerBounds.RegularClique.Degree
import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Scores
import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Walk

namespace PEqualNP.CircuitLowerBounds.RegularParity.Embedding
open Finset PEqualNP.CircuitLowerBounds.RegularClique.Cycle PEqualNP.CircuitLowerBounds.RegularClique.Transition PEqualNP.CircuitLowerBounds.RegularClique.Reduction
open PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open scoped Classical

def move {m} (s : Finset (Fin m)) (i : Fin m) (b : Bool) := b ^^ decide (i∈s)
def links {m} (s : Finset (Fin m)) (p q : Fin m × Bool) : Prop :=
    p.1≠q.1 ∧ (next p.1=q.1 → q.2=move s p.1 p.2) ∧ (next q.1=p.1 → p.2=move s q.1 q.2)
theorem symLinks {m} (s : Finset (Fin m)) (p q : Fin m × Bool) : links s p q → links s q p :=
  fun h => ⟨h.1.symm,h.2.2,h.2.1⟩

theorem selected {m} (hm : 2<m) (s : Finset (Fin m)) :
    clan (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make (links s)) m ↔ ∃ l : Fin m → Bool, ∀ i, l (next i)=move s i (l i) := by
  have eq := PEqualNP.CircuitLowerBounds.CliqueInnerProduct.select (links s) (symLinks s) (fun _ _ h => h.1)
  rw [Fintype.card_fin] at eq
  rw [eq]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨l,fun i => (h i (next i) (Ne.symm (nextNe (by omega) i))).2.1 rfl⟩
  · rintro ⟨l,h⟩
    refine ⟨l,fun i j ne => ⟨ne,?_,?_⟩⟩
    · intro eq; change next i=j at eq; subst j; exact h _
    · intro eq; change next j=i at eq; subst i; exact h _

theorem labelsParity {m} (hm : 0<m) (s : Finset (Fin m)) :
    (∃ l : Fin m → Bool, ∀ i, l (next i)=move s i (l i)) ↔ s.card%2=0 := by
  let X := PEqualNP.CircuitLowerBounds.CliqueInnerProduct.both (fun i => decide (i∈s)) (fun _ => true)
  let P := PEqualNP.CircuitLowerBounds.CliqueInnerProduct.parity X
  have start : P 0=false := PEqualNP.CircuitLowerBounds.CliqueInnerProduct.first X
  have step (i : Fin m) : P (i.val+1)=move s i (P i.val) := by
    simpa [P,X,PEqualNP.CircuitLowerBounds.CliqueInnerProduct.both,PEqualNP.CircuitLowerBounds.CliqueInnerProduct.val,move] using PEqualNP.CircuitLowerBounds.CliqueInnerProduct.next X i
  have last : P m=false ↔ s.card%2=0 := by
    have endtrue : P m=true ↔ s.card%2=1 := by
      have hits : PEqualNP.CircuitLowerBounds.CliqueInnerProduct.hits X=s := by ext; simp [X,PEqualNP.CircuitLowerBounds.CliqueInnerProduct.hits,PEqualNP.CircuitLowerBounds.CliqueInnerProduct.both,PEqualNP.CircuitLowerBounds.CliqueInnerProduct.val]
      simpa [P,hits] using PEqualNP.CircuitLowerBounds.CliqueInnerProduct.last X
    cases h : P m <;> simp_all <;> omega
  rw [←last]
  let z : Fin m := ⟨0,hm⟩
  constructor
  · rintro ⟨l,h⟩
    have path (k : Nat) (hk : k<m) : l ⟨k,hk⟩=(l z ^^ P k) := by
      induction k with
      | zero => simp [start,z]
      | succ k ih =>
        let i : Fin m := ⟨k,by omega⟩
        have follow : l ⟨k+1,hk⟩ = move s i (l i) := by simpa [next,i,hk] using h i
        rw [follow,show P (k+1)=move s i (P k) from step i]
        unfold move
        rw [show l i=(l z ^^ P k) from ih (by omega)]
        cases l z <;> cases P k <;> cases decide (i∈s) <;> decide
    let i : Fin m := ⟨m-1,by omega⟩
    have endpos : i.val+1=m := by dsimp [i]; omega
    have wrap : next i=z := by simp [next,z,endpos]
    have eq := h i
    rw [wrap,path i.val i.isLt] at eq
    have lastStep := step i
    rw [endpos] at lastStep
    rw [lastStep]
    unfold move at *
    have law : ∀ a b c : Bool, a=((a ^^ b) ^^ c) → (b ^^ c)=false := by decide
    exact law _ _ _ eq
  · intro endP
    refine ⟨fun i => P i.val,fun i => ?_⟩
    rw [←step i]
    by_cases h : i.val+1<m
    · simp [next,h]
    · have eq : i.val+1=m := by have := i.isLt; omega
      simp [next,h,eq,start,endP]

#print axioms labelsParity
end PEqualNP.CircuitLowerBounds.RegularParity.Embedding

namespace PEqualNP.CircuitLowerBounds.RegularParity.Embedding
open Finset PEqualNP.CircuitLowerBounds.RegularClique.Reduction PEqualNP.CircuitLowerBounds.RegularClique.Cycle EdgeBalance97
open scoped Classical

theorem litLinks {m} (hm : 2<m) (p q : Fin m × Bool) :
    signed (fun s => links s p q) := by
  by_cases same : p.1=q.1
  · simpa [links,same] using (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.fixedBit (I:=Fin m) False)
  by_cases forward : next p.1=q.1
  · have back := noTwoCycle hm p.1 q.1 forward
    simpa [links,same,forward,back,move] using
      PEqualNP.CircuitLowerBounds.CliqueInnerProduct.oneBit p.1 (fun t => q.2=(p.2 ^^ t))
  by_cases back : next q.1=p.1
  · simpa [links,same,forward,back,move] using
      PEqualNP.CircuitLowerBounds.CliqueInnerProduct.oneBit q.1 (fun t => p.2=(q.2 ^^ t))
  · simpa [links,same,forward,back] using (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.fixedBit (I:=Fin m) True)

theorem linkDegree {m} (hm : 2<m) (s : Finset (Fin m)) (u : Fin m × Bool) :
    degree (links s) u=2*(m:ℤ)-4 := by
  obtain ⟨p,hp⟩ := nextBij.2 u.1
  have hpne : p≠u.1 := fun e => nextNe (by omega) p (hp.trans e.symm)
  have hnne := nextNe (by omega) u.1
  have hnp := noTwoCycle hm p u.1 hp
  let c := fun j : Fin m => ∑ t : Bool, if links s u (j,t) then (1:ℤ) else 0
  unfold degree
  rw [Fintype.sum_prod_type]
  change (∑ j, c j)=_
  have pred (j : Fin m) : next j=u.1 ↔ p=j :=
    ⟨fun h => nextBij.1 (hp.trans h.symm),fun e => e ▸ hp⟩
  have fibers : ∀ x b : Bool, (∑ t : Bool, if t=(x ^^ b) then (1:ℤ) else 0)=1 ∧
      (∑ t : Bool, if x=(t ^^ b) then (1:ℤ) else 0)=1 := by decide +kernel
  have row (j : Fin m) : c j=2-(if u.1=j then 2 else 0)-(if p=j then 1 else 0)-(if next u.1=j then 1 else 0) := by
    by_cases self : u.1=j
    · subst j; simp [c,links,hpne,hnne]
    by_cases forward : next u.1=j
    · have back : p≠j := fun eq => hnp (forward.trans eq.symm)
      have ct (z : Bool) [d : DecidablePred (fun t : Bool => t=z)] :
          (({true,false}:Finset Bool).filter (fun t => t=z)).card=1 := by
        have singleton : ({true,false}:Finset Bool).filter (fun t => t=z)={z} := by
          ext t; cases t <;> cases z <;> simp
        rw [singleton,card_singleton]
      simp [c,links,move,self,forward,pred,back,ct]
    by_cases back : p=j
    · simpa [c,links,move,self,forward,pred,back] using (fibers u.2 (decide (j∈s))).2
    · simp [c,links,self,forward,pred,back]
  simp_rw [row,sum_sub_distrib]
  simp; ring

#print axioms linkDegree
#print axioms litLinks
end PEqualNP.CircuitLowerBounds.RegularParity.Embedding
