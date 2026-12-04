import Mathlib.Tactic
import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Slots

namespace PEqualNP.CircuitLowerBounds.RegularClique.Transition
abbrev State := Bool × Bool
def a (x : Bool) (s : State) : State := (s.1 ^^ x,s.2)
def b (y : Bool) (s : State) : State := (s.1,s.2 ^^ (s.1 && y))
def twist (s : State) : State := (s.1,!s.2)
theorem perms (x : Bool) (s : State) : a x (a x s)=s ∧ b x (b x s)=s ∧ twist (twist s)=s := by
  obtain ⟨u,v⟩ := s; cases u <;> cases v <;> cases x <;> decide
theorem commutator (x y : Bool) (s : State) :
    b y (a x (b y (a x s))) = (s.1,s.2 ^^ (x && y)) := by
  obtain ⟨u,v⟩ := s; cases u <;> cases v <;> cases x <;> cases y <;> decide

-- Each consecutive-level edge is a constant or one literal of the local party.
theorem literal (f : Bool → Bool) :
    (∀ z, f z=false) ∨ (∀ z, f z=true) ∨ (∀ z, f z=z) ∨ (∀ z, f z=(!z)) := by
  cases h : f false <;> cases k : f true
  · exact Or.inl (by intro z; cases z <;> assumption)
  · exact Or.inr (Or.inr (Or.inl (by intro z; cases z <;> assumption)))
  · exact Or.inr (Or.inr (Or.inr (by intro z; cases z <;> assumption)))
  · exact Or.inr (Or.inl (by intro z; cases z <;> assumption))

def step (x y : Nat → Bool) (k : Nat) : State → State :=
  if k%2=0 then a (x (k/4)) else b (y (k/4))
def walk (x y : Nat → Bool) (s : State) : Nat → State
  | 0 => s
  | k+1 => step x y k (walk x y s k)
def ip (x y : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => (ip x y i) ^^ (x i && y i)
theorem full (x y : Nat → Bool) (q : State) (m : Nat) :
    walk x y q (4*m) = (q.1,q.2 ^^ ip x y m) := by
  induction m with
  | zero => obtain ⟨u,v⟩ := q; cases v <;> rfl
  | succ i ih =>
    rw [show 4*(i+1)=4*i+1+1+1+1 by omega]
    simp only [walk]
    have s0 : step x y (4*i)=a (x i) := by simp only [step,show 4*i%2=0 by omega,ite_true,show 4*i/4=i by omega]
    have s1 : step x y (4*i+1)=b (y i) := by
      simp only [step,show (4*i+1)%2≠0 by omega, ite_false,show (4*i+1)/4=i by omega]
    have s2 : step x y (4*i+2)=a (x i) := by
      simp only [step,show (4*i+2)%2=0 by omega, ite_true,show (4*i+2)/4=i by omega]
    have s3 : step x y (4*i+3)=b (y i) := by
      simp only [step,show (4*i+3)%2≠0 by omega, ite_false,show (4*i+3)/4=i by omega]
    rw [s3,s2,s1,s0,commutator,ih]
    simp only [ip]
    cases q.2 <;> cases ip x y i <;> cases (x i && y i) <;> rfl

theorem closes (x y : Nat → Bool) (m : Nat) :
    (∃ s : Nat → State, (∀ k < 4*m, s (k+1)=step x y k (s k)) ∧
      s (4*m)=twist (s 0)) ↔ ip x y m=true := by
  constructor
  · rintro ⟨s,h,wrap⟩
    have hw (k : Nat) (hk : k≤4*m) : s k = walk x y (s 0) k := by
      induction k with
      | zero => rfl
      | succ i ih => rw [h i (by omega),walk,ih (by omega)]
    rw [hw _ (by omega),full] at wrap
    have v := congrArg Prod.snd wrap
    change ((s 0).2 ^^ ip x y m) = !((s 0).2) at v
    cases hbit : ip x y m
    · rw [hbit] at v
      cases hval : (s 0).2 <;> rw [hval] at v <;> contradiction
    · rfl
  · intro h
    refine ⟨walk x y (false,false),fun _ _ => rfl,?_⟩
    rw [full,h]; rfl
#print axioms perms
#print axioms literal
#print axioms commutator
#print axioms closes
end PEqualNP.CircuitLowerBounds.RegularClique.Transition

namespace PEqualNP.CircuitLowerBounds.RegularClique.Cycle
open PEqualNP.CircuitLowerBounds.RegularClique.Transition PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open scoped Classical

def next {L : Nat} (i : Fin L) : Fin L :=
  if h : i.val+1<L then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
def advance {L : Nat} (x y : Nat → Bool) (i : Fin L) (q : State) : State :=
  if i.val+1<L then step x y i q else twist (step x y i q)

def rel {L : Nat} (x y : Nat → Bool) (p q : Fin L × State) : Prop :=
  p.1 ≠ q.1 ∧ (next p.1=q.1 → q.2=advance x y p.1 p.2) ∧
    (next q.1=p.1 → p.2=advance x y q.1 q.2)

theorem relSym {L : Nat} (x y : Nat → Bool) (p q : Fin L × State) :
    rel x y p q → rel x y q p := fun h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩

theorem labels {L : Nat} (hL : 1<L) (x y : Nat → Bool) :
    clan (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make (rel (L:=L) x y)) L ↔
      ∃ s : Fin L → State, ∀ i, s (next i)=advance x y i (s i) := by
  have hh := PEqualNP.CircuitLowerBounds.CliqueInnerProduct.select (rel (L:=L) x y) (relSym x y) (fun _ _ h => h.1)
  rw [Fintype.card_fin] at hh
  rw [hh]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,fun i => ?_⟩
    have ne : i≠next i := by
      intro eq
      have e := congrArg Fin.val eq
      have lt := i.isLt
      unfold next at e
      split at e
      · change i.val=i.val+1 at e; omega
      · change i.val=0 at e; omega
    exact (h i (next i) ne).2.1 rfl
  · rintro ⟨s,h⟩
    refine ⟨s,fun i j ne => ⟨ne,?_,?_⟩⟩
    · intro eq; change next i=j at eq; subst j; exact h i
    · intro eq; change next j=i at eq; subst i; exact h j

theorem cycle {L : Nat} (hL : 1<L) (x y : Nat → Bool) :
    (∃ s : Fin L → State, ∀ i, s (next i)=advance x y i (s i)) ↔
    ∃ v : Nat → State, (∀ k<L, v (k+1)=step x y k (v k)) ∧ v L=twist (v 0) := by
  let zero : Fin L := ⟨0,by omega⟩
  constructor
  · rintro ⟨s,h⟩
    let v := fun k : Nat => if hk : k<L then s ⟨k,hk⟩ else twist (s zero)
    refine ⟨v,?_,?_⟩
    · intro k hk
      have transition :=  h ⟨k,hk⟩
      by_cases hn : k+1<L
      · simpa [v,next,advance,hn,hk] using transition
      · have u : s zero=twist (step x y k (s ⟨k,hk⟩)) := by
          simpa [zero,next,advance,hn] using transition
        simpa [v,hk,hn,(perms false _).2.2] using congrArg twist u
    · simp [v,zero,show 0<L by omega]
  · rintro ⟨v,h,wrap⟩
    refine ⟨fun i => v i,fun i => ?_⟩
    by_cases hn : i.val+1<L
    · simpa [next,advance,hn] using h i i.isLt
    · have last : i.val+1=L := by omega
      have e : twist (v 0)=step x y i (v i) := by simpa [last,wrap] using h i i.isLt
      simpa [next,advance,hn,(perms false _).2.2] using congrArg twist e

theorem innerProduct (m : Nat) (hm : 0<m) (x y : Nat → Bool) :
    clan (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make (rel (L:=4*m) x y)) (4*m) ↔ ip x y m=true := by
  rw [labels (by omega),cycle (by omega)]
  exact closes x y m

#print axioms innerProduct
end PEqualNP.CircuitLowerBounds.RegularClique.Cycle

namespace PEqualNP.CircuitLowerBounds.RegularClique.Cycle
open PEqualNP.CircuitLowerBounds.RegularClique.Transition
def one (f : (Nat → Bool) → (Nat → Bool) → Prop) : Prop :=
  (∃ k, ∃ g : Bool → Prop, ∀ x y, f x y ↔ g (x k)) ∨
  (∃ k, ∃ g : Bool → Prop, ∀ x y, f x y ↔ g (y k))

theorem advanceOne {L} (i : Fin L) (s t : State) :
    one (fun x y => t=advance x y i s) := by
  by_cases even : i.val%2=0
  · exact Or.inl ⟨i.val/4, fun z => t=(if i.val+1<L then a z s else twist (a z s)),
      fun x y => by simp only [advance,step,even,ite_true]⟩
  · exact Or.inr ⟨i.val/4, fun z => t=(if i.val+1<L then b z s else twist (b z s)),
      fun x y => by simp only [advance,step,even,ite_false]⟩

theorem noTwoCycle {L : Nat} (hL : 2<L) (i j : Fin L) :
    next i=j → next j≠i := by
  intro a b
  have h := congrArg Fin.val a
  have g := congrArg Fin.val b
  unfold next at h g
  split at h <;> split at g <;> dsimp at h g <;> omega

theorem eachEdge {L} (hL : 2<L) (p q : Fin L × State) :
    one (fun x y => rel x y p q) := by
  by_cases same : p.1=q.1
  · exact Or.inl ⟨0,fun _ => False, fun x y => by simp [rel,same]⟩
  by_cases f : next p.1=q.1
  · have r := noTwoCycle hL _ _ f
    simpa [rel,same,f,r] using
      advanceOne p.1 p.2 q.2
  by_cases r : next q.1=p.1
  · simpa [rel,same,f,r] using
      advanceOne q.1 q.2 p.2
  · exact Or.inl ⟨0,fun _ => True,fun x y => by simp [rel,same,f,r]⟩

#print axioms eachEdge
end PEqualNP.CircuitLowerBounds.RegularClique.Cycle
