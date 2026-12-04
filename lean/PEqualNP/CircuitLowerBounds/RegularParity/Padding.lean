import PEqualNP.CircuitLowerBounds.RegularClique.Model
import PEqualNP.CircuitLowerBounds.RegularClique.Degree

namespace PEqualNP.CircuitLowerBounds.RegularParity.Embedding
open Finset PEqualNP.CircuitLowerBounds.RegularClique.Reduction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

def extEdge (B : V → V → Prop) : Option V → Option V → Prop
  | none,none => False
  | none,some _ | some _,none => True
  | some a,some b => a≠b ∧ ¬B a b

def bridge (B : V → V → Prop) (a : V) : Option V → Prop
  | none => False
  | some b => B a b

def overlay (R B : V → V → Prop) : V ⊕ Option V → V ⊕ Option V → Prop
  | .inl a,.inl b => R a b
  | .inl a,.inr o | .inr o,.inl a => bridge B a o
  | .inr a,.inr b => extEdge B a b

noncomputable def ind (P : Prop) : ℤ := @ite ℤ P (Classical.propDecidable P) 1 0
theorem indYes : ind True=1 := by unfold ind; split <;> simp_all
theorem indNo : ind False=0 := by unfold ind; split <;> simp_all
theorem sameCount {B : V → V → Prop} (a : V) :
    (∑ o : Option V, ind (bridge B a o))=degree B a := by
  rw [Fintype.sum_option]
  change ind False +degree B a=_
  rw [indNo,zero_add]

theorem deg {R B : V → V → Prop} (d : ℤ) (irr : ∀ v, ¬B v v)
    (core : ∀ a, degree R a=Fintype.card V-d) (row : ∀ a, degree B a=d)
    (col : ∀ a, (∑ b, if B b a then (1:ℤ) else 0)=d) :
    ∀ u, degree (overlay R B) u = Fintype.card V := by
  intro u
  unfold degree
  rw [Fintype.sum_sum_type]
  rcases u with a|(_|a)
  · change degree R a + (∑ o : Option V, ind (bridge B a o))=_
    rw [sameCount,core,row]; ring
  · change (∑ _v : V, ind False)+(∑ o : Option V, ind (extEdge B none o))=_
    rw [Fintype.sum_option]; simp [extEdge,indNo,indYes]
  · change (∑ b, if B b a then (1:ℤ) else 0) + (∑ o : Option V, ind (extEdge B (some a) o))=_
    rw [col,Fintype.sum_option]
    change d+(ind True+(∑ b, ind (a≠b ∧ ¬B a b)))=_
    rw [indYes]
    have eq (b : V) : ind (a≠b ∧ ¬B a b)=
        1-(if a=b then 1 else 0)-(if B a b then 1 else 0) := by
      by_cases h : a=b
      · subst b; simp [irr a,indNo]
      · by_cases g : B a b <;> simp [g,h,indNo,indYes]
    simp_rw [eq,sum_sub_distrib]
    change d+(1+((∑ _ : V, (1:ℤ))-(∑ b : V, if a=b then 1 else 0)-degree B a))=_
    rw [row]; simp; ring

theorem preserves {R B : V → V → Prop} {m k : Nat} (hm : 8<m) (hk : k+1<m)
    (row : ∀ a, degree B a=4) (col : ∀ a, (∑ b, if B b a then (1:ℤ) else 0)=4)
    (color : V → Fin k) (proper : ∀ a b, a≠b → ¬B a b → color a≠color b) :
    (∃ S : Finset (V ⊕ Option V), S.card=m ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn (overlay R B) S) ↔
    ∃ S : Finset V, S.card=m ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn R S := by
  let C := Option (Fin k)
  let f : Option V → C := Option.map color
  refine PEqualNP.CircuitLowerBounds.RegularClique.Mixed.preserves (overlay R B) m 4 (Fintype.card C) hm (by simpa [C] using hk)
    ?_ ?_ (fun v => Fintype.equivFin C (f v)) ?_
  · rintro (_|a)
    · have emp : (univ.filter (fun v : V => overlay R B (.inl v) (.inr none)))=∅ := filter_false_of_mem (fun _ _ h => h)
      rw [emp,card_empty]; decide
    · have h := col a; rw [sum_boole] at h
      exact_mod_cast h.le
  · intro a
    have h : (∑ o : Option V, ind (bridge B a o))=4 := (sameCount a).trans (row a)
    unfold ind at h
    rw [sum_boole] at h; exact_mod_cast h.le
  · rintro (_|a) (_|b) ne on eq
    all_goals have e := (Fintype.equivFin C).injective eq
    · exact ne rfl
    · cases e
    · cases e
    · exact proper a b on.1 on.2 (Option.some.inj e)

#print axioms deg
#print axioms preserves
end PEqualNP.CircuitLowerBounds.RegularParity.Embedding

namespace PEqualNP.CircuitLowerBounds.RegularParity.Embedding
open Finset PEqualNP.CircuitLowerBounds.RegularClique.Reduction
open scoped Classical

theorem blocksExist {m : Nat} (hm : 11≤m) : ∃ a b : Nat, 5*a+6*b=2*m ∧ a+2*b+1<m := by
  by_cases h : m%3=0
  · exact ⟨0,m/3,by omega,by omega⟩
  by_cases h' : m%3=1
  · exact ⟨4,(m-10)/3,by omega,by omega⟩
  · exact ⟨2,(m-5)/3,by omega,by omega⟩

abbrev Block (a b : Nat) := (Fin a × Fin 5) ⊕ (Fin b × (Fin 3 × Bool))
abbrev Color (a b : Nat) := Fin a ⊕ (Fin b × Bool)
def B {a b} : Block a b → Block a b → Prop
  | .inl (i,x),.inl (j,y) => i=j ∧ x≠y
  | .inr (i,x),.inr (j,y) => i=j ∧ x.1≠y.1
  | _,_ => False
def col {a b} : Block a b → Color a b
  | .inl (i,_) => .inl i
  | .inr (j,s) => .inr (j,s.2)

theorem bSym {a b} (x y : Block a b) : B x y → B y x := by
  rcases x with ⟨i,s⟩|⟨i,s⟩ <;> rcases y with ⟨j,t⟩|⟨j,t⟩ <;> first | exact id | exact fun h => ⟨h.1.symm,h.2.symm⟩
theorem bIrr {a b} (v : Block a b) : ¬B v v := by
  rcases v with ⟨i,s⟩|⟨i,t⟩ <;> simp [B]

theorem bDegree {a b} (v : Block a b) : degree B v=4 := by
  have five : ∀ x : Fin 5, (∑ y : Fin 5, if x≠y then (1:ℤ) else 0)=4 := by decide +kernel
  have six : ∀ x : Fin 3, (∑ y : Fin 3 × Bool, if x≠y.1 then (1:ℤ) else 0)=4 := by decide +kernel
  unfold degree
  rw [Fintype.sum_sum_type]
  rcases v with ⟨i,s⟩|⟨i,s⟩
  · have row (j : Fin a) : (∑ y : Fin 5, if B (.inl (i,s) : Block a b) (.inl (j,y)) then (1:ℤ) else 0)=
        if i=j then 4 else 0 := by
      by_cases eq : i=j <;> simp only [B,eq,true_and,false_and,ite_true,ite_false,five,sum_const_zero]
    rw [Fintype.sum_prod_type]
    simp_rw [row]; simp [B]
  · have row (j : Fin b) : (∑ y : Fin 3 × Bool, if B (.inr (i,s) : Block a b) (.inr (j,y)) then (1:ℤ) else 0)=
        if i=j then 4 else 0 := by
      by_cases eq : i=j <;> simp only [B,eq,true_and,false_and,ite_true,ite_false,six,sum_const_zero]
    rw [Fintype.sum_prod_type (α₁:=Fin b) (α₂:=Fin 3 × Bool)]
    simp_rw [row]; simp [B]

theorem bColor {a b} (x y : Block a b) (ne : x≠y) (off : ¬B x y) : col x≠col y := by
  intro eq
  rcases x with ⟨i,s⟩|⟨i,⟨s,u⟩⟩ <;> rcases y with ⟨j,t⟩|⟨j,⟨t,v⟩⟩
  · have same : i=j := Sum.inl.inj eq
    subst j; by_cases h : s=t
    · subst t; exact ne rfl
    · exact off ⟨rfl,h⟩
  · cases eq
  · cases eq
  · have same := Sum.inr.inj eq
    have ij : i=j := congrArg Prod.fst same
    have uv : u=v := congrArg Prod.snd same
    subst j; subst v
    by_cases h : s=t
    · subst t; exact ne rfl
    · exact off ⟨rfl,h⟩

#print axioms bDegree
#print axioms bColor
end PEqualNP.CircuitLowerBounds.RegularParity.Embedding
