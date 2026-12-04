import PEqualNP.CircuitLowerBounds.RegularClique.Degree
import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Scores
import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Walk

namespace PEqualNP.CircuitLowerBounds.RegularClique.Reduction
open Finset PEqualNP.CircuitLowerBounds.RegularClique.Padding PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open scoped Classical

noncomputable def tag (m : Nat) : Block m ≃ Fin (4*m) × PEqualNP.CircuitLowerBounds.RegularClique.Transition.State :=
  Fintype.equivOfCardEq (by simp [Block,PEqualNP.CircuitLowerBounds.RegularClique.Transition.State]; ring)
noncomputable def vertices (m : Nat) : Fin (32*m+1) ≃ Block m ⊕ Outside m :=
  Fintype.equivOfCardEq (by simp [Block,Outside]; ring)
noncomputable def core {m} (x y : Nat → Bool) (a b : Block m) : Prop :=
  PEqualNP.CircuitLowerBounds.RegularClique.Cycle.rel x y (tag m a) (tag m b)
noncomputable def model {m} (x y : Nat → Bool) (a b : Fin (32*m+1)) : Prop :=
  full (core x y) (vertices m a) (vertices m b)

theorem symFull {m} (R : Block m → Block m → Prop) (sym : ∀ a b, R a b → R b a) :
    ∀ a b, full R a b → full R b a := by
  have inside : ∀ i j : Fin 16, PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.inside i j=true → PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.inside j i=true := by decide +kernel
  rintro (a|(_|⟨i,u⟩)) (b|(_|⟨j,v⟩)) <;> try exact id
  · exact sym _ _
  · by_cases eq : i=j
    · subst j; simpa [full,outEdge] using inside u v
    · simp [full,outEdge,eq,Ne.symm eq]

theorem irrFull {m} (R : Block m → Block m → Prop) (irr : ∀ a, ¬R a a) :
    ∀ a, ¬full R a a := by
  have inside : ∀ i : Fin 16, PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.inside i i=false := by decide +kernel
  rintro (a|(_|⟨i,u⟩))
  · exact irr _
  · exact id
  · simp [full,outEdge,inside]

theorem symModel {m} (x y : Nat → Bool) (a b : Fin (32*m+1)) :
    model x y a b → model x y b a :=
  symFull _ (fun _ _ => PEqualNP.CircuitLowerBounds.RegularClique.Cycle.relSym x y _ _) _ _

theorem irrModel {m} (x y : Nat → Bool) (a : Fin (32*m+1)) : ¬model x y a a :=
  irrFull _ (fun _ h => h.1 rfl) _

theorem degreeRename {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W) (R : W → W → Prop) (v : V) :
    degree (fun a b => R (e a) (e b)) v=degree R (e v) :=
  e.sum_comp (fun w => if R (e v) w then (1:ℤ) else 0)

theorem degreeModel {m} (hm : 6≤m) (x y : Nat → Bool) (a : Fin (32*m+1)) :
    degree (model x y) a=16*(m:ℤ) := by
  unfold model
  rw [degreeRename]
  apply degreeFull
  intro b
  unfold core
  rw [degreeRename,degreeCore (by omega)]
  push_cast
  ring

theorem cliqueModel {m} (hm : 6≤m) (x y : Nat → Bool) :
    clan (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make (model (m:=m) x y)) (4*m) ↔ PEqualNP.CircuitLowerBounds.RegularClique.Transition.ip x y m=true := by
  rw [completeMake _ (symModel x y)]
  change (∃ S : Finset _, S.card=4*m ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn (fun a b => full (core x y) (vertices m a) (vertices m b)) S) ↔ _
  rw [renameComplete,PEqualNP.CircuitLowerBounds.RegularClique.Padding.clique hm]
  change (∃ S : Finset _, S.card=4*m ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn (fun a b => PEqualNP.CircuitLowerBounds.RegularClique.Cycle.rel x y (tag m a) (tag m b)) S) ↔ _
  rw [renameComplete,←completeMake _ (PEqualNP.CircuitLowerBounds.RegularClique.Cycle.relSym x y)]
  exact PEqualNP.CircuitLowerBounds.RegularClique.Cycle.innerProduct m (by omega) x y

#print axioms degreeModel
#print axioms cliqueModel
end PEqualNP.CircuitLowerBounds.RegularClique.Reduction

namespace PEqualNP.CircuitLowerBounds.RegularClique.Reduction
open Finset PEqualNP.CircuitLowerBounds.RegularClique.Padding
open scoped Classical

def extend {m} (x : Fin m → Bool) (i : Nat) : Bool := if h : i<m then x ⟨i,h⟩ else false

theorem ipOdd {m} (x y : Fin m → Bool) :
    PEqualNP.CircuitLowerBounds.RegularClique.Transition.ip (extend x) (extend y) m=true ↔
      (univ.filter (fun i : Fin m => x i=true ∧ y i=true)).card%2=1 := by
  have same (k : Nat) (hk : k≤m) : PEqualNP.CircuitLowerBounds.RegularClique.Transition.ip (extend x) (extend y) k=PEqualNP.CircuitLowerBounds.CliqueInnerProduct.parity (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.both x y) k := by
    induction k with
    | zero => exact (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.first _).symm
    | succ k ih =>
      have lt : k<m := by omega
      have step := PEqualNP.CircuitLowerBounds.CliqueInnerProduct.next (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.both x y) (⟨k,lt⟩ : Fin m)
      simpa [PEqualNP.CircuitLowerBounds.RegularClique.Transition.ip,ih (by omega),extend,lt,PEqualNP.CircuitLowerBounds.CliqueInnerProduct.val,PEqualNP.CircuitLowerBounds.CliqueInnerProduct.both] using step.symm
  rw [same m (le_refl _),PEqualNP.CircuitLowerBounds.CliqueInnerProduct.last]
  simp [PEqualNP.CircuitLowerBounds.CliqueInnerProduct.hits,PEqualNP.CircuitLowerBounds.CliqueInnerProduct.val,PEqualNP.CircuitLowerBounds.CliqueInnerProduct.both]

abbrev U (m : Nat) := (univ : Finset (Fin (32*m+1))).powersetCard 2
noncomputable def graph {m} (x y : Fin m → Bool) := PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make (model (m:=m) (extend x) (extend y))

theorem oneEdge {m} (hm : 6≤m) (e : ↥(U m)) :
    (∃ f : (Fin m → Bool) → Prop, ∀ x y, e.val∈graph x y ↔ f x) ∨
    (∃ g : (Fin m → Bool) → Prop, ∀ x y, e.val∈graph x y ↔ g y) := by
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (mem_powersetCard.mp e.property).2
  have edge (x y : Fin m → Bool) : e.val∈graph x y ↔
      full (core (extend x) (extend y)) (vertices m a) (vertices m b) := by
    rw [eq]; exact PEqualNP.CircuitLowerBounds.CliqueInnerProduct.pair (symModel _ _) _ _ ne
  simp_rw [edge]
  cases vertices m a with
  | inl p =>
    cases vertices m b with
    | inl q =>
      rcases PEqualNP.CircuitLowerBounds.RegularClique.Cycle.eachEdge (L:=4*m) (by omega) (tag m p) (tag m q) with ⟨i,f,h⟩|⟨i,f,h⟩
      · exact Or.inl ⟨fun x => f (extend x i),fun x y => h (extend x) (extend y)⟩
      · exact Or.inr ⟨fun y => f (extend y i),fun x y => h (extend x) (extend y)⟩
    | inr q => exact Or.inl ⟨fun _ => cross p q,fun _ _ => Iff.rfl⟩
  | inr p =>
    cases vertices m b with
    | inl q => exact Or.inl ⟨fun _ => cross q p,fun _ _ => Iff.rfl⟩
    | inr q => exact Or.inl ⟨fun _ => outEdge p q,fun _ _ => Iff.rfl⟩

theorem regular {m} (hm : 6≤m) (x y : Fin m → Bool) (a : Fin (32*m+1)) :
    ((graph x y).filter (fun e => a∈e)).card = 16*m := by
  have h := (incidence _ (symModel (extend x) (extend y)) (irrModel _ _) a).trans (degreeModel hm _ _ a)
  exact_mod_cast h

theorem layer {m} (hm : 6≤m) (x y : Fin m → Bool) :
    graph x y ∈ (U m).powersetCard ((32*m+1).choose 2/2) := by
  apply mem_powersetCard.mpr
  refine ⟨PEqualNP.CircuitLowerBounds.CliqueInnerProduct.legalMake _,?_⟩
  have h := handshake _ (symModel (m:=m) (extend x) (extend y)) (irrModel _ _) _ (degreeModel hm _ _)
  rw [Fintype.card_fin] at h
  have hn : 2*(graph x y).card=(32*m+1)*(16*m) := by exact_mod_cast h
  have half := (PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.counts m hm).2.2.2.2
  rw [Nat.choose_two_right]
  simpa using (show (graph x y).card = ((32*m+1)*(32*m)/2)/2 by omega)

#print axioms layer
#print axioms oneEdge
#print axioms ipOdd
end PEqualNP.CircuitLowerBounds.RegularClique.Reduction
