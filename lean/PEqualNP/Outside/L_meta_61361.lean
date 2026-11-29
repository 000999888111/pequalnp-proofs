import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_meta_61361

variable {X : Type*}
abbrev Gate (X : Type*) := Set X × Set X × Bool

def out (g : Gate X) : Set X := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (pool : Set (Set X)) (g : Gate X) : Set (Set X) :=
  pool ∪ {z | g.1 ∈ pool ∧ g.2.1 ∈ pool ∧ z = out g}

def monoAt (seeds : Finset (Set X)) (p q : X) : Prop :=
  ∀ a ∈ seeds, p ∈ a → q ∈ a

theorem op_mono (g : Gate X) (p q : X) (a : p ∈ g.1 → q ∈ g.1)
    (b : p ∈ g.2.1 → q ∈ g.2.1) : p ∈ out g → q ∈ out g := by
  cases h : g.2.2
  · simp only [out, h, Bool.false_eq_true, ite_false, Set.mem_union]
    exact Or.imp a b
  · simp only [out, h, ite_true, Set.mem_inter_iff]
    exact fun h => ⟨a h.1,b h.2⟩

theorem frontier (seedPool : Set (Set X)) (gs : List (Gate X))
    (need : Finset (Set X)) (hne : ∀ a ∈ need, a ∈ gs.foldl step seedPool) :
    ∃ seeds : Finset (Set X), seeds.card ≤ need.card + gs.length ∧
      (∀ a ∈ seeds, a ∈ seedPool) ∧ ∀ p q, monoAt seeds p q → monoAt need p q := by
  classical
  induction gs using List.reverseRecOn generalizing need with
  | nil => exact ⟨need,by simp, hne,fun _ _ h => h⟩
  | append_singleton pre g ih =>
    let pool := pre.foldl step seedPool
    have hn : ∀ a ∈ need, a ∈ step pool g := by
      simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using hne
    by_cases hready : g.1 ∈ pool ∧ g.2.1 ∈ pool
    · by_cases ho : out g ∈ need
      · let prev := insert g.1 (insert g.2.1 (need.erase (out g)))
        have hp : ∀ a ∈ prev, a ∈ pool := by
          intro a ha
          simp only [prev,Finset.mem_insert,Finset.mem_erase] at ha
          rcases ha with rfl|rfl|⟨hne,hmem⟩
          · exact hready.1
          · exact hready.2
          · rcases hn a hmem with h | ⟨_,_,he⟩
            · exact h
            · exact False.elim (hne he)
        obtain ⟨s,hs,hpool,hm⟩ := ih prev hp
        have hpcount : prev.card ≤ need.card + 1 := by
          have h1 := Finset.card_insert_le g.1 (insert g.2.1 (need.erase (out g)))
          have h2 := Finset.card_insert_le g.2.1 (need.erase (out g))
          have h3 := Finset.card_erase_add_one ho
          dsimp [prev]
          omega
        refine ⟨s,by simp only [List.length_append,List.length_singleton]; omega,hpool,?_⟩
        intro p q h
        have h' := hm p q h
        intro a ha hp
        by_cases he : a = out g
        · subst a
          exact op_mono g p q (h' _ (by simp [prev])) (h' _ (by simp [prev])) hp
        · exact h' a (by simp [prev,he,ha]) hp
      · have hp : ∀ a ∈ need, a ∈ pool := by
          intro a ha
          rcases hn a ha with h | ⟨_,_,he⟩
          · exact h
          · exact False.elim (ho (he ▸ ha))
        obtain ⟨s,hs,hp,hm⟩ := ih need hp
        exact ⟨s,by simp only [List.length_append,List.length_singleton]; omega,hp,hm⟩
    · have hp : ∀ a ∈ need, a ∈ pool := by
        intro a ha
        rcases hn a ha with h | ⟨h1,h2,_⟩
        · exact h
        · exact False.elim (hready ⟨h1,h2⟩)
      obtain ⟨s,hs,hp,hm⟩ := ih need hp
      exact ⟨s,by simp only [List.length_append,List.length_singleton]; omega,hp,hm⟩

theorem one (seedPool : Set (Set X)) (gs : List (Gate X))
    (target : Set X) (h : target ∈ gs.foldl step seedPool) :
    ∃ seeds : Finset (Set X), seeds.card ≤ gs.length + 1 ∧
      (∀ a ∈ seeds, a ∈ seedPool) ∧ ∀ p q, monoAt seeds p q → p ∈ target → q ∈ target := by
  classical
  obtain ⟨s,hs,hp,hm⟩ := frontier seedPool gs {target} (by simpa using h)
  exact ⟨s,by simpa [Nat.add_comm] using hs,hp,fun p q h => hm p q h target (by simp)⟩


abbrev Grid := Fin 5 × Fin 5
def IsRow (s : Set Grid) : Prop := ∃ a : Set (Fin 5), s = {p | p.1 ∈ a}
def IsCol (s : Set Grid) : Prop := ∃ a : Set (Fin 5), s = {p | p.2 ∈ a}
def Free : Set (Set Grid) := {s | IsRow s ∨ IsCol s}
def goalSet : Set Grid := {p | Nat.testBit 31276257 (5*p.1.val + p.2.val) = true}

noncomputable def rows (s : Finset (Set Grid)) : Finset (Set Grid) :=
  open Classical in s.filter IsRow
noncomputable def cols (s : Finset (Set Grid)) : Finset (Set Grid) :=
  open Classical in s.filter (fun x => ¬ IsRow x)

theorem partition (s : Finset (Set Grid)) : (rows s).card + (cols s).card = s.card := by
  classical
  exact Finset.card_filter_add_card_filter_not _

noncomputable def shoreCode (S : Finset (Set Grid)) (loc : Fin 5 → Grid) (i : Fin 5) (k : Fin 3) : Bool :=
  open Classical in
  if h : k.val < S.card then decide (loc i ∈ ((Finset.equivFin S).symm ⟨k.val,h⟩).val) else false

theorem code_imp (S : Finset (Set Grid)) (hsmall : S.card ≤ 3) (loc : Fin 5 → Grid)
    (i j : Fin 5) (h : ∀ k, shoreCode S loc i k = true → shoreCode S loc j k = true) :
    ∀ a ∈ S, loc i ∈ a → loc j ∈ a := by
  classical
  intro a ha hi
  let e := Finset.equivFin S
  let f : Fin S.card := e ⟨a,ha⟩
  let k : Fin 3 := ⟨f.val,lt_of_lt_of_le f.isLt hsmall⟩
  have hk : k.val < S.card := f.isLt
  have hf : ((Finset.equivFin S).symm ⟨k.val,hk⟩).val = a :=
    congrArg Subtype.val (e.symm_apply_apply ⟨a,ha⟩)
  have q := h k
  simp only [shoreCode,dite_eq_left hk,hf,decide_eq_true_eq] at q
  exact q hi

def RowImp (i j : Fin 5) : Prop := ∀ l : Fin 5, (i,l) ∈ goalSet → (j,l) ∈ goalSet
def ColImp (i j : Fin 5) : Prop := ∀ l : Fin 5, (l,i) ∈ goalSet → (l,j) ∈ goalSet

theorem row_embed (S : Finset (Set Grid))
    (hf : ∀ a ∈ S, a ∈ Free)
    (hm : ∀ p q, monoAt S p q → p ∈ goalSet → q ∈ goalSet)
    (hsmall : (rows S).card ≤ 3) :
    ∃ f : Fin 5 → Fin 3 → Bool, ∀ i j, (∀ k, f i k = true → f j k = true) → RowImp i j := by
  classical
  refine ⟨shoreCode (rows S) (fun i => (i,0)),?_⟩
  intro i j h l hil
  apply hm (i,l) (j,l) _ hil
  intro a ha hs
  rcases hf a ha with hr | hc
  · have hsa : a ∈ rows S := Finset.mem_filter.mpr ⟨ha,hr⟩
    obtain ⟨u,rfl⟩ := hr
    exact code_imp _ hsmall _ _ _ h _ hsa hs
  · obtain ⟨u,rfl⟩ := hc
    exact hs

theorem col_embed (S : Finset (Set Grid))
    (hf : ∀ a ∈ S, a ∈ Free)
    (hm : ∀ p q, monoAt S p q → p ∈ goalSet → q ∈ goalSet)
    (hsmall : (cols S).card ≤ 3) :
    ∃ f : Fin 5 → Fin 3 → Bool, ∀ i j, (∀ k, f i k = true → f j k = true) → ColImp i j := by
  classical
  refine ⟨shoreCode (cols S) (fun i => (0,i)),?_⟩
  intro i j h l hil
  apply hm (l,i) (l,j) _ hil
  intro a ha hs
  by_cases hr : IsRow a
  · obtain ⟨u,rfl⟩ := hr
    exact hs
  · have hsa : a ∈ cols S := Finset.mem_filter.mpr ⟨ha,hr⟩
    rcases hf a ha with hrow | hc
    · exact False.elim (hr hrow)
    · obtain ⟨u,rfl⟩ := hc
      exact code_imp _ hsmall _ _ _ h _ hsa hs

theorem lower
    (rowObs : ¬ (∃ f : Fin 5 → Fin 3 → Bool, ∀ i j, (∀ k, f i k = true → f j k = true) → RowImp i j))
    (colObs : ¬ (∃ f : Fin 5 → Fin 3 → Bool, ∀ i j, (∀ k, f i k = true → f j k = true) → ColImp i j))
    (gs : List (Gate Grid)) (h : goalSet ∈ gs.foldl step Free) :
    7 ≤ gs.length := by
  obtain ⟨S,hs,hf,hm⟩ := one Free gs goalSet h
  have hp := partition S
  have hr : 4 ≤ (rows S).card := by by_contra! hc; exact rowObs (row_embed S hf hm (by omega))
  have hc : 4 ≤ (cols S).card := by by_contra! h; exact colObs (col_embed S hf hm (by omega))
  omega


def hit (i j : Fin 5) : Bool := Nat.testBit 31276257 (5*i.val+j.val)
def row (i j : Fin 5) : Prop := ∀ k : Fin 5, hit i k=true  →  hit j k=true
def col (i j : Fin 5) : Prop := ∀ k : Fin 5, hit k i=true  →  hit k j=true
def bitLe (a b : Fin 8) : Prop := (a.val &&& b.val)=a.val
def mid (j : Fin 6) : Fin 8 := ⟨j.val+1,by have h:=j.isLt; omega⟩


def rowBad (f : Fin 5 → Fin 8) : Prop := ¬bitLe (f 0) (f 3) ∧ ¬bitLe (f 1) (f 0) ∧ ¬bitLe (f 1) (f 3) ∧ ¬bitLe (f 1) (f 4) ∧ ¬bitLe (f 2) (f 0) ∧ ¬bitLe (f 2) (f 1) ∧ ¬bitLe (f 2) (f 3) ∧ ¬bitLe (f 2) (f 4) ∧ ¬bitLe (f 3) (f 0) ∧ ¬bitLe (f 3) (f 1) ∧ ¬bitLe (f 3) (f 2) ∧ ¬bitLe (f 3) (f 4) ∧ ¬bitLe (f 4) (f 0) ∧ ¬bitLe (f 4) (f 1) ∧ ¬bitLe (f 4) (f 2) ∧ ¬bitLe (f 4) (f 3)
theorem row_obligations (f : Fin 5 → Fin 8)
    (H : ∀ i j,bitLe (f i) (f j)  →  row i j) : rowBad f := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h; exact (by decide : hit 3 0≠true) (H 0 3 h 0 (by decide))
  · intro h; exact (by decide : hit 0 1≠true) (H 1 0 h 1 (by decide))
  · intro h; exact (by decide : hit 3 0≠true) (H 1 3 h 0 (by decide))
  · intro h; exact (by decide : hit 4 1≠true) (H 1 4 h 1 (by decide))
  · intro h; exact (by decide : hit 0 1≠true) (H 2 0 h 1 (by decide))
  · intro h; exact (by decide : hit 1 3≠true) (H 2 1 h 3 (by decide))
  · intro h; exact (by decide : hit 3 0≠true) (H 2 3 h 0 (by decide))
  · intro h; exact (by decide : hit 4 1≠true) (H 2 4 h 1 (by decide))
  · intro h; exact (by decide : hit 0 1≠true) (H 3 0 h 1 (by decide))
  · intro h; exact (by decide : hit 1 3≠true) (H 3 1 h 3 (by decide))
  · intro h; exact (by decide : hit 2 4≠true) (H 3 2 h 4 (by decide))
  · intro h; exact (by decide : hit 4 1≠true) (H 3 4 h 1 (by decide))
  · intro h; exact (by decide : hit 0 2≠true) (H 4 0 h 2 (by decide))
  · intro h; exact (by decide : hit 1 3≠true) (H 4 1 h 3 (by decide))
  · intro h; exact (by decide : hit 2 4≠true) (H 4 2 h 4 (by decide))
  · intro h; exact (by decide : hit 3 0≠true) (H 4 3 h 0 (by decide))

theorem row_lower_missing : ∀ i : Fin 5,∃ j : Fin 5,¬row i j := by unfold row; decide +kernel
theorem row_upper_missing : ∀ i : Fin 5,∃ j : Fin 5,¬row j i := by unfold row; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 50000 in
theorem row_compressed : ∀ a b c d e : Fin 6,
    ¬rowBad ![mid a,mid b,mid c,mid d,mid e] := by
  intro a b
  fin_cases a <;> fin_cases b <;> unfold rowBad bitLe <;> decide +kernel

def colBad (f : Fin 5 → Fin 8) : Prop := ¬bitLe (f 0) (f 1) ∧ ¬bitLe (f 0) (f 2) ∧ ¬bitLe (f 0) (f 3) ∧ ¬bitLe (f 0) (f 4) ∧ ¬bitLe (f 1) (f 0) ∧ ¬bitLe (f 1) (f 2) ∧ ¬bitLe (f 1) (f 3) ∧ ¬bitLe (f 1) (f 4) ∧ ¬bitLe (f 2) (f 1) ∧ ¬bitLe (f 2) (f 3) ∧ ¬bitLe (f 2) (f 4) ∧ ¬bitLe (f 3) (f 0) ∧ ¬bitLe (f 3) (f 1) ∧ ¬bitLe (f 3) (f 2) ∧ ¬bitLe (f 3) (f 4) ∧ ¬bitLe (f 4) (f 0) ∧ ¬bitLe (f 4) (f 1) ∧ ¬bitLe (f 4) (f 2)
theorem col_obligations (f : Fin 5 → Fin 8)
    (H : ∀ i j,bitLe (f i) (f j)  →  col i j) : colBad f := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h; exact (by decide : hit 0 1≠true) (H 0 1 h 0 (by decide))
  · intro h; exact (by decide : hit 0 2≠true) (H 0 2 h 0 (by decide))
  · intro h; exact (by decide : hit 0 3≠true) (H 0 3 h 0 (by decide))
  · intro h; exact (by decide : hit 0 4≠true) (H 0 4 h 0 (by decide))
  · intro h; exact (by decide : hit 3 0≠true) (H 1 0 h 3 (by decide))
  · intro h; exact (by decide : hit 3 2≠true) (H 1 2 h 3 (by decide))
  · intro h; exact (by decide : hit 1 3≠true) (H 1 3 h 1 (by decide))
  · intro h; exact (by decide : hit 1 4≠true) (H 1 4 h 1 (by decide))
  · intro h; exact (by decide : hit 4 1≠true) (H 2 1 h 4 (by decide))
  · intro h; exact (by decide : hit 1 3≠true) (H 2 3 h 1 (by decide))
  · intro h; exact (by decide : hit 1 4≠true) (H 2 4 h 1 (by decide))
  · intro h; exact (by decide : hit 3 0≠true) (H 3 0 h 3 (by decide))
  · intro h; exact (by decide : hit 4 1≠true) (H 3 1 h 4 (by decide))
  · intro h; exact (by decide : hit 3 2≠true) (H 3 2 h 3 (by decide))
  · intro h; exact (by decide : hit 2 4≠true) (H 3 4 h 2 (by decide))
  · intro h; exact (by decide : hit 3 0≠true) (H 4 0 h 3 (by decide))
  · intro h; exact (by decide : hit 4 1≠true) (H 4 1 h 4 (by decide))
  · intro h; exact (by decide : hit 3 2≠true) (H 4 2 h 3 (by decide))

theorem col_lower_missing : ∀ i : Fin 5,∃ j : Fin 5,¬col i j := by unfold col; decide +kernel
theorem col_upper_missing : ∀ i : Fin 5,∃ j : Fin 5,¬col j i := by unfold col; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 50000 in
theorem col_compressed : ∀ a b c d e : Fin 6,
    ¬colBad ![mid a,mid b,mid c,mid d,mid e] := by
  intro a b
  fin_cases a <;> fin_cases b <;> unfold colBad bitLe <;> decide +kernel

theorem mid_reach (x : Fin 8) (lo : x≠0) (hi : x≠7) : ∃ j : Fin 6,mid j=x := by
  revert x
  decide +kernel

theorem le_zero (x : Fin 8) : bitLe 0 x := by
  revert x
  unfold bitLe
  decide +kernel

theorem le_top (x : Fin 8) : bitLe x 7 := by
  revert x
  unfold bitLe
  decide +kernel

theorem fit_mid (f : Fin 5 → Fin 8)
    (lo : ∀ i,f i≠0) (hi : ∀ i,f i≠7) :
    ∃ a b c d e : Fin 6,f=![mid a,mid b,mid c,mid d,mid e] := by
  obtain ⟨a,ha⟩ := mid_reach (f 0) (lo 0) (hi 0)
  obtain ⟨b,hb⟩ := mid_reach (f 1) (lo 1) (hi 1)
  obtain ⟨c,hc⟩ := mid_reach (f 2) (lo 2) (hi 2)
  obtain ⟨d,hd⟩ := mid_reach (f 3) (lo 3) (hi 3)
  obtain ⟨e,he⟩ := mid_reach (f 4) (lo 4) (hi 4)
  refine ⟨a,b,c,d,e,?_⟩
  funext i
  fin_cases i
  · exact ha.symm
  · exact hb.symm
  · exact hc.symm
  · exact hd.symm
  · exact he.symm

def code (f : Fin 3 → Bool) : Fin 8 :=
  ⟨(if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0),by
    cases f 0 <;> cases f 1 <;> cases f 2 <;> decide⟩

theorem code_le : ∀ f g : Fin 3 → Bool, bitLe (code f) (code g) ↔ ∀ k,f k=true → g k=true := by
  unfold bitLe
  decide +kernel

theorem row_no_code (f : Fin 5 → Fin 8)
    (h : ∀ i j,bitLe (f i) (f j)  →  row i j) : False := by
  have lo (i : Fin 5) : f i≠0 := by
    intro e
    obtain ⟨j,n⟩ := row_lower_missing i
    exact n (h i j (e.symm ▸ le_zero (f j)))
  have hi (i : Fin 5) : f i≠7 := by
    intro e
    obtain ⟨j,n⟩ := row_upper_missing i
    exact n (h j i (e.symm ▸ le_top (f j)))
  have t := row_obligations f h
  obtain ⟨a,b,c,d,e,rfl⟩ := fit_mid f lo hi
  exact row_compressed a b c d e t

theorem row_no_three :
    ¬ ∃ f : Fin 5 → Fin 3 → Bool, ∀ i j, (∀ k, f i k=true  →  f j k=true)  →  row i j := by
  rintro ⟨f,h⟩
  exact row_no_code (fun i=>code (f i)) (fun i j q=>h i j ((code_le _ _).mp q))

theorem col_no_code (f : Fin 5 → Fin 8)
    (h : ∀ i j,bitLe (f i) (f j)  →  col i j) : False := by
  have lo (i : Fin 5) : f i≠0 := by
    intro e
    obtain ⟨j,n⟩ := col_lower_missing i
    exact n (h i j (e.symm ▸ le_zero (f j)))
  have hi (i : Fin 5) : f i≠7 := by
    intro e
    obtain ⟨j,n⟩ := col_upper_missing i
    exact n (h j i (e.symm ▸ le_top (f j)))
  have t := col_obligations f h
  obtain ⟨a,b,c,d,e,rfl⟩ := fit_mid f lo hi
  exact col_compressed a b c d e t

theorem col_no_three :
    ¬ ∃ f : Fin 5 → Fin 3 → Bool, ∀ i j, (∀ k, f i k=true  →  f j k=true)  →  col i j := by
  rintro ⟨f,h⟩
  exact col_no_code (fun i=>code (f i)) (fun i j q=>h i j ((code_le _ _).mp q))

end PEqualNP.Outside.L_meta_61361

theorem PEqualNP.Outside.L_meta_61361 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31276257 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hsize, hreached⟩
  have h := PEqualNP.Outside.L_meta_61361.lower PEqualNP.Outside.L_meta_61361.row_no_three PEqualNP.Outside.L_meta_61361.col_no_three gs hreached
  omega
