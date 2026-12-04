import Mathlib.Tactic
import PEqualNP.CircuitLowerBounds.RegularClique.Walk
import Mathlib.Data.Finset.Sum

namespace PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign

-- In each 16-vertex exterior block use two independent sets of eight.
-- Across the two sets give each vertex five neighbors by cyclic offsets.
def inside (i j : Nat) : Bool :=
  if i/8 == j/8 then false else
  if i<8 then (j%8+8-i%8)%8 < 5 else (i%8+8-j%8)%8 < 5
def cross (i j : Nat) : Bool := (j+16-i)%16 < 10

theorem exterior : (List.range 16).all (fun i =>
    (List.range 16).countP (inside i)==5 && !(inside i i) &&
      (List.range 16).all fun j => (inside i j == inside j i) &&
        (!(inside i j) || i/8 != j/8)) = true := by decide +kernel
theorem crossDegrees : (List.range 16).all (fun i =>
    (List.range 16).countP (cross i)==10 &&
      (List.range 16).countP (fun j => cross j i)==10) = true := by decide +kernel

-- Other core levels supply four neighbors each except the current, next and
-- previous levels, where the counts are zero, one and one respectively.
open Finset in
theorem coreSum {J : Type} [Fintype J] [DecidableEq J] (i p n : J)
    (c : J → ℤ) (h : ∀ j, c j = 4 -
       (if i=j then 4 else 0) - (if p=j then 3 else 0) - (if n=j then 3 else 0)) :
    (∑ j, c j) = 4*(Fintype.card J : ℤ)-10 := by
  simp_rw [h,sum_sub_distrib]
  simp [mul_comm] <;> ring

theorem counts (m : ℕ) (hm : m≥6) :
    (4*m-3)*4+2+10=16*m ∧ (m-1)*16+5+1+10=16*m ∧
    2*m+1<4*m ∧ 10+10<4*m ∧
    (32*m+1)*(16*m)/2 = ((32*m+1)*(32*m)/2)/2 := by
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  have eq : (32*m+1)*(32*m)=((32*m+1)*(16*m))*2 := by ring
  rw [eq,Nat.mul_div_cancel _ (by decide : 0<2)]
theorem finite : 32*6+1=193 ∧ 16*6=96 ∧ 193*96/2=9264 ∧ 4*6=24 := by decide
#print axioms exterior
#print axioms crossDegrees
#print axioms coreSum
#print axioms counts
end PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign

namespace PEqualNP.CircuitLowerBounds.RegularClique.Mixed
open Finset
open scoped Classical

def completeOn {V : Type} (R : V → V → Prop) (s : Finset V) : Prop :=
  ∀ u∈s, ∀ v∈s, u≠v → R u v

-- An exterior coloring and the two cross-degree bounds eliminate all other
-- ways of choosing enough vertices, even when the core is incomplete.
theorem preserves {V W : Type} [Fintype V] [Fintype W]
    (R : V ⊕ W → V ⊕ W → Prop) (k h c : ℕ) (kh : 2*h<k) (kc : c<k)
    (neighborsLeft : ∀ w : W, (univ.filter (fun v => R (.inl v) (.inr w))).card≤h)
    (neighborsRight : ∀ v : V, (univ.filter (fun w => R (.inl v) (.inr w))).card≤h)
    (color : W → Fin c)
    (proper : ∀ w z, w≠z → R (.inr w) (.inr z) → color w≠color z) :
    (∃ S : Finset (V⊕W), S.card=k ∧ completeOn R S) ↔
    ∃ K : Finset V, K.card=k ∧ completeOn (fun v u => R (.inl v) (.inl u)) K := by
  classical
  constructor
  · rintro ⟨S,sz,all⟩
    have total : S.toLeft.card+S.toRight.card=k := card_toLeft_add_card_toRight.trans sz
    have extCap : S.toRight.card≤c := by
      have inj : Set.InjOn color (S.toRight : Set W) := by
        intro w hw z hz eq
        by_contra ne
        exact (proper _ _ ne (all _ (mem_toRight.mp hw) _ (mem_toRight.mp hz) (by simpa using ne))) eq
      have bound := card_le_univ (S.toRight.image color)
      rw [card_image_of_injOn inj,Fintype.card_fin] at bound
      exact bound
    have left : S.toLeft.Nonempty := card_pos.mp (by omega)
    have empty : S.toRight=∅ := by
      by_contra ne
      obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr ne
      obtain ⟨v,hv⟩ := left
      have lc : S.toLeft.card≤h := (card_le_card (show S.toLeft ⊆ univ.filter (fun a => R (.inl a) (.inr w)) from
        fun a ha => mem_filter.mpr ⟨mem_univ _,all _ (mem_toLeft.mp ha) _ (mem_toRight.mp hw) (by simp)⟩)).trans (neighborsLeft w)
      have rc : S.toRight.card≤h := (card_le_card (show S.toRight ⊆ univ.filter (fun b => R (.inl v) (.inr b)) from
        fun b hb => mem_filter.mpr ⟨mem_univ _,all _ (mem_toLeft.mp hv) _ (mem_toRight.mp hb) (by simp)⟩)).trans (neighborsRight v)
      omega
    refine ⟨S.toLeft,by simpa [empty] using total,fun a ha b hb ne =>
      all _ (mem_toLeft.mp ha) _ (mem_toLeft.mp hb) (by simpa using ne)⟩
  · rintro ⟨K,sz,all⟩
    refine ⟨K.image Sum.inl,by rw [card_image_of_injective _ Sum.inl_injective,sz],?_⟩
    intro u hu v hv ne
    obtain ⟨a,ka,rfl⟩ := mem_image.mp hu
    obtain ⟨b,kb,rfl⟩ := mem_image.mp hv
    exact all _ ka _ kb (fun h => ne (congrArg Sum.inl h))
#print axioms preserves
end PEqualNP.CircuitLowerBounds.RegularClique.Mixed

namespace PEqualNP.CircuitLowerBounds.RegularClique.Padding
open Finset
open scoped Classical
abbrev Block (m : ℕ) := Fin m × Fin 16
abbrev Outside (m : ℕ) := Option (Block m)

def cross {m} (p : Block m) : Outside m → Prop
  | none => False
  | some (i,j) => i=p.1 ∧ PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.cross p.2 j=true

def outEdge {m} : Outside m → Outside m → Prop
  | none,none => False
  | none,some _ | some _,none => True
  | some (i,a),some (j,b) => if i=j then PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.inside a b=true else True

def full {m} (core : Block m → Block m → Prop) : Block m ⊕ Outside m → Block m ⊕ Outside m → Prop
  | .inl a,.inl b => core a b
  | .inl a,.inr b | .inr b,.inl a => cross a b
  | .inr a,.inr b => outEdge a b

def color {m} : Outside m → Option (Fin m × Fin 2)
  | none => none
  | some (i,j) => some (i,⟨j.val/8,by omega⟩)

theorem localCounts : ∀ i : Fin 16,
    (univ.filter (fun j : Fin 16 => PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.cross i j=true)).card=10 ∧
    (univ.filter (fun j : Fin 16 => PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.cross j i=true)).card=10 ∧
    (univ.filter (fun j : Fin 16 => PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.inside i j=true)).card=5 := by decide +kernel

theorem crossRight {m} (v : Block m) :
    (univ.filter (fun w : Outside m => cross v w)).card=10 := by
  classical
  let f : Fin 16 ↪ Outside m := ⟨fun j => some (v.1,j),by intro _ _ h; simpa using h⟩
  have eq : univ.filter (fun w : Outside m => cross v w) =
      (univ.filter (fun j : Fin 16 => PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.cross v.2 j=true)).map f := by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_map]
    rcases w with _|⟨i,j⟩
    · constructor
      · intro h; exact h.elim
      · rintro ⟨a,_,eq⟩; cases eq
    · change (i=v.1 ∧ PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.cross v.2 j=true) ↔ ∃ a : Fin 16, PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.cross v.2 a=true ∧ some (v.1,a)=some (i,j)
      constructor
      · rintro ⟨rfl,h⟩; exact ⟨j,h,rfl⟩
      · rintro ⟨_,h,eq⟩; cases eq; exact ⟨rfl,h⟩
  rw [eq,card_map]
  exact (localCounts _).1

theorem crossLeft {m} (w : Outside m) :
    (univ.filter (fun v : Block m => cross v w)).card ≤ 10 := by
  classical
  rcases w with _|⟨i,j⟩
  · have emp : (univ.filter (fun v : Block m => cross v none))=∅ := filter_false_of_mem (by intro v _; cases v; simp [cross])
    rw [emp,card_empty]; decide
  let f : Fin 16 ↪ Block m := ⟨fun a => (i,a),by intro _ _ h; simpa using h⟩
  have eq : univ.filter (fun v : Block m => cross v (some (i,j))) =
      (univ.filter (fun a : Fin 16 => PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.cross a j=true)).map f := by
    ext v
    rcases v with ⟨c,a⟩
    simp only [mem_filter,mem_univ,true_and,mem_map]
    change (i=c ∧ PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.cross a j=true) ↔ ∃ z : Fin 16, PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.cross z j=true ∧ (i,z)=(c,a)
    constructor
    · rintro ⟨rfl,h⟩; exact ⟨a,h,rfl⟩
    · rintro ⟨_,h,eq⟩; cases eq; exact ⟨rfl,h⟩
  rw [eq,card_map,(localCounts j).2.1]

theorem proper {m} (w z : Outside m) (ne : w≠z) (edge : outEdge w z) : color w≠color z := by
  intro eq
  rcases w with _|⟨i,a⟩ <;> rcases z with _|⟨j,b⟩
  · exact ne rfl
  · contradiction
  · contradiction
  · have pairEq := Option.some.inj eq
    have blocks : i=j := congrArg Prod.fst pairEq
    subst j
    have on : PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.inside a b=true := by simpa [outEdge] using edge
    have rule : ∀ a b : Fin 16, PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.inside a b=true → a.val/8≠b.val/8 := by decide +kernel
    exact rule a b on (congrArg (fun z => (z.2 : Fin 2).val) pairEq)

theorem clique {m : ℕ} (hm : m≥6) (R : Block m → Block m → Prop) :
    (∃ s : Finset (Block m ⊕ Outside m), s.card=4*m ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn (full R) s) ↔
      ∃ s : Finset (Block m), s.card=4*m ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn R s := by
  classical
  let C := Option (Fin m × Fin 2)
  refine PEqualNP.CircuitLowerBounds.RegularClique.Mixed.preserves (full R) (4*m) 10 (Fintype.card C) (by omega) ?_ crossLeft (fun v => (crossRight v).le) (fun w => Fintype.equivFin C (color w)) ?_
  · simp [C]; omega
  · intro w z ne e eq
    exact proper w z ne e ((Fintype.equivFin C).injective eq)
#print axioms clique
end PEqualNP.CircuitLowerBounds.RegularClique.Padding
