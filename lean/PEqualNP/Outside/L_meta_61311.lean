import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61311
abbrev Pt := Fin 5 × Fin 5
abbrev W := Set Pt
abbrev Op := W × W × Bool
def out (g : Op) : W := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
def step (A : Set W) (g : Op) : Set W := A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z=out g}
def row (w : W) := ∃ a : Set (Fin 5), w={p | p.1∈a}
def col (w : W) := ∃ a : Set (Fin 5), w={p | p.2∈a}
def target : W := {p | Nat.testBit 29077601 (5*p.1.val+p.2.val)=true}
def respects (U : Finset W) (p q : Pt) := ∀ w∈U, p∈w → q∈w

theorem support (gs : List Op) (A : Set W) (S : Finset W)
    (hs : ∀ s∈S, s∈gs.foldl step A) :
    ∃ U : Finset W, (∀ u∈U, u∈A) ∧ U.card≤S.card+gs.length ∧
      ∀ p q, respects U p q → respects S p q := by
  classical
  induction gs generalizing A with
  | nil => exact ⟨S,hs,by simp,fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨V,live,card,mon⟩ := ih (step A g) hs
    by_cases all : ∀ u∈V, u∈A
    · exact ⟨V,all,by simp at *; omega,mon⟩
    push Not at all
    obtain ⟨w,hw,no⟩ := all
    have fromGate := (live w hw).resolve_left no
    obtain ⟨ha,hb,eq⟩ := fromGate
    let U := insert g.1 (insert g.2.1 (V.erase w))
    refine ⟨U,?_,?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|h
      · exact ha
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hb
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
      exact (live u mem).resolve_right (fun z => ne (z.2.2.trans eq.symm))
    · have h1 := Finset.card_insert_le g.1 (insert g.2.1 (V.erase w))
      have h2 := Finset.card_insert_le g.2.1 (V.erase w)
      have h3 := Finset.card_erase_add_one hw
      dsimp [U]
      omega
    · intro p q agree
      apply mon
      intro u hu pos
      by_cases e : u=w
      · subst u
        have l := agree g.1 (by simp [U])
        have r := agree g.2.1 (by simp [U])
        rw [eq] at pos ⊢
        cases b : g.2.2 with
        | false =>
          simp only [out,b,Bool.false_eq_true,ite_false,Set.mem_union] at pos ⊢
          exact pos.elim (fun h => Or.inl (l h)) (fun h => Or.inr (r h))
        | true =>
          simp only [out,b,ite_true,Set.mem_inter_iff] at pos ⊢
          exact ⟨l pos.1,r pos.2⟩
      · exact agree u (by simp [U,hu,e]) pos

def bit3 (c : Fin 8) (k : Fin 3) := c.val.testBit k.val
def le3 (a b : Fin 8) := (a.val &&& b.val) == a.val
theorem codes : ∀ f : Fin 3 → Bool, ∃ c : Fin 8, ∀ k, bit3 c k=f k := by decide +kernel
theorem bitSub : ∀ a b : Fin 8, le3 a b=true → ∀ k, bit3 a k=true → bit3 b k=true := by decide +kernel

theorem smallCode {α : Type} (U : Finset α) (bound : U.card≤3) (P : Fin 5 → α → Prop) :
    ∃ c : Fin 5 → Fin 8, ∀ i j, le3 (c i) (c j)=true → ∀ a∈U, P i a → P j a := by
  classical
  let idx (a : U) : Fin 3 := Fin.castLE (by simpa using bound) ((Fintype.equivFin U) a)
  have inj : Function.Injective idx := by
    intro a b h
    apply (Fintype.equivFin U).injective
    exact Fin.ext (congrArg (fun k : Fin 3 => k.val) h)
  let f (i : Fin 5) (k : Fin 3) := decide (∃ a : U, idx a=k ∧ P i a)
  choose c hc using fun i => codes (f i)
  refine ⟨c,?_⟩
  intro i j le t ht pos
  let r : U := ⟨t,ht⟩
  have hi : bit3 (c i) (idx r)=true := by rw [hc]; exact decide_eq_true ⟨r,rfl,pos⟩
  have hj := bitSub _ _ le _ hi
  rw [hc] at hj
  obtain ⟨v,hv,pv⟩ := of_decide_eq_true hj
  have eq : v=r := inj hv
  subst v
  exact pv

def matrix (b : Bool) (i k : Fin 5) : Bool :=
  if b then Nat.testBit 29077601 (5*k.val+i.val) else Nat.testBit 29077601 (5*i.val+k.val)
def below (b : Bool) (i j : Fin 5) := decide (∀ k, matrix b i k=true → matrix b j k=true)
def pair (b : Bool) (i j : Fin 5) (x y : Fin 8) :=
  (!le3 x y || below b i j) && (!le3 y x || below b j i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem checkCodes : ∀ b : Bool, ∀ x y : Fin 8, pair b 0 1 x y=true →
    ∀ z : Fin 8, (pair b 0 2 x z && pair b 1 2 y z)=true →
    ∀ v : Fin 8, (pair b 0 3 x v && pair b 1 3 y v && pair b 2 3 z v)=true →
    ∀ w : Fin 8, (pair b 0 4 x w && pair b 1 4 y w && pair b 2 4 z w && pair b 3 4 v w)=false := by
  decide +kernel

theorem noCodes (b : Bool) (c : Fin 5 → Fin 8)
    (h : ∀ i j, le3 (c i) (c j)=true → ∀ k, matrix b i k=true → matrix b j k=true) : False := by
  have ok (i j : Fin 5) : pair b i j (c i) (c j)=true := by
    unfold pair
    rw [Bool.and_eq_true]
    constructor
    · cases e : le3 (c i) (c j)
      · rfl
      · exact decide_eq_true (h i j e)
    · cases e : le3 (c j) (c i)
      · rfl
      · exact decide_eq_true (h j i e)
  have bad := checkCodes b (c 0) (c 1) (ok _ _) (c 2) (by simp only [ok];rfl)
      (c 3) (by simp only [ok];rfl) (c 4)
  simp [ok] at bad

theorem impossible (gs : List Op) (size : gs.length≤6) (live : target ∈ gs.foldl step {w | row w ∨ col w}) : False := by
  classical
  obtain ⟨U,base,card,agree⟩ := support gs _ {target} (by simpa using live)
  let R := U.filter row
  let C := U.filter (fun w => ¬row w)
  have parts : R.card+C.card=U.card := Finset.card_filter_add_card_filter_not _
  have small : U.card≤7 := by simp only [Finset.card_singleton] at card; omega
  have preserve (p q : Pt) (h : respects U p q) : p∈target → q∈target :=
    agree p q h target (by simp)
  have manyR : 4≤R.card := by
    by_contra! bad
    obtain ⟨c,ordered⟩ := smallCode R (by omega) (fun i w => (i,0)∈w)
    apply noCodes false c
    intro i j le k yes
    apply preserve (i,k) (j,k) ?_ yes
    intro w hw x
    by_cases r : row w
    · have cmp := ordered i j le w (Finset.mem_filter.mpr ⟨hw,r⟩)
      obtain ⟨a,rfl⟩ := r
      exact cmp x
    · obtain ⟨a,rfl⟩ := (base w hw).resolve_left r
      exact x
  have manyC : 4≤C.card := by
    by_contra! bad
    obtain ⟨c,ordered⟩ := smallCode C (by omega) (fun i w => (0,i)∈w)
    apply noCodes true c
    intro i j le k yes
    apply preserve (k,i) (k,j) ?_ yes
    intro w hw x
    by_cases r : row w
    · obtain ⟨a,rfl⟩ := r
      exact x
    · have cmp := ordered i j le w (Finset.mem_filter.mpr ⟨hw,r⟩)
      obtain ⟨a,rfl⟩ := (base w hw).resolve_left r
      exact cmp x
  omega

end PEqualNP.Outside.L_meta_61311

open PEqualNP.Outside.L_meta_61311 in
theorem PEqualNP.Outside.L_meta_61311 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29077601 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs,size,live⟩
  exact impossible gs size live
