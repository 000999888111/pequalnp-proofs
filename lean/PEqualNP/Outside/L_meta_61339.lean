import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61339
abbrev Pt := Fin 5 × Fin 5
abbrev W := Set Pt
abbrev Op := W × W × Bool
def out (g : Op) : W := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
def step (A : Set W) (g : Op) : Set W := A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z=out g}
def row (w : W) := ∃ a : Set (Fin 5), w={p | p.1∈a}
def col (w : W) := ∃ a : Set (Fin 5), w={p | p.2∈a}
def target : W := {p | Nat.testBit 30223553 (5*p.1.val+p.2.val)=true}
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

def chain (x : Fin 3 → Bool) : Fin 3 :=
  if x 0 then (if x 1 then 0 else if x 2 then 2 else 0)
  else if x 1 then 1 else if x 2 then 2 else 0

theorem chainOK : ∀ x y : Fin 3 → Bool, chain x=chain y →
    (∀ k, x k=true → y k=true) ∨ (∀ k, y k=true → x k=true) := by decide +kernel

theorem smallOrdered {α : Type} (U : Finset α) (bound : U.card≤3) (P : Fin 4 → α → Prop) :
    ∃ i j, i≠j ∧ ∀ a∈U, P i a → P j a := by
  classical
  let idx (a : U) : Fin 3 := Fin.castLE (by simpa using bound) ((Fintype.equivFin U) a)
  have inj : Function.Injective idx := by
    intro a b h
    apply (Fintype.equivFin U).injective
    exact Fin.ext (congrArg (fun k : Fin 3 => k.val) h)
  let f (i : Fin 4) (k : Fin 3) := decide (∃ a : U, idx a=k ∧ P i a)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (f:=fun i => chain (f i)) (by decide)
  have go (a b : Fin 4) (h : ∀ k, f a k=true → f b k=true) :
      ∀ t∈U, P a t → P b t := by
    intro t ht pos
    let r : U := ⟨t,ht⟩
    have bval := h (idx r) (by exact decide_eq_true ⟨r,rfl,pos⟩)
    obtain ⟨v,hv,pv⟩ := of_decide_eq_true bval
    have eq : v = r := inj hv
    subst v
    exact pv
  rcases chainOK _ _ eq with left|right
  · exact ⟨i,j,ne,go i j left⟩
  · exact ⟨j,i,ne.symm,go j i right⟩

def embRow : Fin 4 → Fin 5 := ![0, 1, 3, 4]
def embCol : Fin 4 → Fin 5 := ![0, 1, 2, 3]
theorem rowSep : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (embRow i,k)∈target ∧ (embRow j,k)∉target := by
  unfold target
  decide +kernel
theorem colSep : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (k,embCol i)∈target ∧ (k,embCol j)∉target := by
  unfold target
  decide +kernel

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
    obtain ⟨i,j,ne,ordered⟩ := smallOrdered R (by omega) (fun i w => (embRow i,0)∈w)
    obtain ⟨k,yes,no⟩ := rowSep i j ne
    apply no (preserve _ _ ?_ yes)
    intro w hw x
    by_cases r : row w
    · have cmp := ordered w (Finset.mem_filter.mpr ⟨hw,r⟩)
      obtain ⟨a,rfl⟩ := r
      exact cmp x
    · obtain ⟨a,rfl⟩ := (base w hw).resolve_left r
      exact x
  have manyC : 4≤C.card := by
    by_contra! bad
    obtain ⟨i,j,ne,ordered⟩ := smallOrdered C (by omega) (fun i w => (0,embCol i)∈w)
    obtain ⟨k,yes,no⟩ := colSep i j ne
    apply no (preserve _ _ ?_ yes)
    intro w hw x
    by_cases r : row w
    · obtain ⟨a,rfl⟩ := r
      exact x
    · have cmp := ordered w (Finset.mem_filter.mpr ⟨hw,r⟩)
      obtain ⟨a,rfl⟩ := (base w hw).resolve_left r
      exact cmp x
  omega
end PEqualNP.Outside.L_meta_61339

open PEqualNP.Outside.L_meta_61339 in
theorem PEqualNP.Outside.L_meta_61339 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30223553 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs,size,live⟩
  exact impossible gs size live
