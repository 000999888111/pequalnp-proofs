import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61555_aux

open Finset

abbrev Cell := Fin 5 × Fin 5
abbrev Gate (X : Type) := Set X × Set X × Bool
abbrev Stock (X : Type) := Set (Set X)

def binary {X : Type} (g : Gate X) : Set X :=
  if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step {X : Type} (A : Stock X) (g : Gate X) : Stock X :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = binary g}

def Preserves {X : Type} (Q : Finset (Set X)) (z : Set X) : Prop :=
  ∀ x y : X, (∀ s ∈ Q, x ∈ s → y ∈ s) → x ∈ z → y ∈ z

lemma preserves_atom {X : Type} {Q : Finset (Set X)} {z : Set X} (h : z∈Q) :
    Preserves Q z := fun x y hyp => hyp z h

lemma preserves_gate {X : Type} {Q : Finset (Set X)} {g : Gate X}
    (left : Preserves Q g.1) (right : Preserves Q g.2.1) : Preserves Q (binary g) := by
  intro x y rel hx
  cases b : g.2.2
  · simp only [binary,b,Bool.false_eq_true,ite_false] at hx ⊢
    exact hx.elim (fun h => Or.inl (left x y rel h)) (fun h => Or.inr (right x y rel h))
  · simp only [binary,b,ite_true] at hx ⊢
    exact ⟨left x y rel hx.1,right x y rel hx.2⟩

def rowCylinder (r : Set (Fin 5)) : Set Cell := {p | p.1 ∈ r}
def colCylinder (c : Set (Fin 5)) : Set Cell := {p | p.2 ∈ c}
def Row (t : Set Cell) : Prop := ∃ r, t = rowCylinder r
def Col (t : Set Cell) : Prop := ∃ c, t = colCylinder c
def oneSided : Stock Cell := {t | Row t ∨ Col t}

def table (t : Nat) : Set Cell := {p | t.testBit (5*p.1.val+p.2.val) = true}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma width_three : ∀ code : Fin 4 → Fin 3 → Bool,
    ¬ (∀ i j : Fin 4, i ≠ j → ∃ k : Fin 3, code i k = true ∧ code j k = false) := by
  decide +kernel

lemma four_independent {α : Type} (R : Finset α) (bit : Fin 4 → α → Bool)
    (w : ∀ i j : Fin 4, i ≠ j → ∃ k ∈ R, bit i k = true ∧ bit j k = false) : 4 ≤ R.card := by
  classical
  by_contra! size
  let e : ↥R ≃ Fin R.card := Fintype.equivFinOfCardEq (by simp)
  let code (i : Fin 4) (k : Fin 3) : Bool :=
    if h : k.val < R.card then bit i (e.symm ⟨k.val,h⟩).val else false
  apply width_three code
  intro i j ne
  obtain ⟨x,hx,one,zero⟩ := w i j ne
  let k := e ⟨x,hx⟩
  let k' : Fin 3 := ⟨k.val,by have := k.isLt; omega⟩
  have h : k'.val < R.card := k.isLt
  have hk : (⟨k'.val,h⟩ : Fin R.card) = k := by rfl
  refine ⟨k',?_,?_⟩ <;> simp only [code,dif_pos h,hk,k,Equiv.symm_apply_apply]
  · exact one
  · exact zero

lemma rows_force (R S : Finset (Set Cell)) (T : Set Cell) (r : Fin 4 → Fin 5)
    (mono : Preserves R T)
    (hrow : ∀ z∈S, Row z) (hcol : ∀ z∈R, z∉S → Col z)
    (contrast : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (r i,k)∈T ∧ (r j,k)∉T) :
    4 ≤ S.card := by
  classical
  apply four_independent S (fun i z => decide ((r i,(0:Fin 5)) ∈ z))
  intro i j ne
  obtain ⟨k,yes,no⟩ := contrast i j ne
  by_contra! missing
  apply no
  apply mono (r i,k) (r j,k) _ yes
  intro z hz hin
  by_cases hs : z∈S
  · have order := missing z hs
    obtain ⟨u,rfl⟩ := hrow z hs
    have up : (r i,(0:Fin 5)) ∈ rowCylinder u := hin
    have hdec := order (decide_eq_true up)
    have d := Bool.eq_true_of_not_eq_false hdec
    exact of_decide_eq_true d
  · obtain ⟨v,rfl⟩ := hcol z hz hs
    exact hin

lemma cols_force (R S : Finset (Set Cell)) (T : Set Cell) (c : Fin 4 → Fin 5)
    (mono : Preserves R T)
    (hcol : ∀ z∈S, Col z) (hrow : ∀ z∈R, z∉S → Row z)
    (contrast : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (k,c i)∈T ∧ (k,c j)∉T) :
    4 ≤ S.card := by
  classical
  apply four_independent S (fun i z => decide (((0:Fin 5),c i) ∈ z))
  intro i j ne
  obtain ⟨k,yes,no⟩ := contrast i j ne
  by_contra! missing
  apply no
  apply mono (k,c i) (k,c j) _ yes
  intro z hz hin
  by_cases hs : z∈S
  · have order := missing z hs
    obtain ⟨u,rfl⟩ := hcol z hs
    have up : ((0:Fin 5),c i) ∈ colCylinder u := hin
    exact of_decide_eq_true (Bool.eq_true_of_not_eq_false (order (decide_eq_true up)))
  · obtain ⟨v,rfl⟩ := hrow z hz hs
    exact hin

lemma eight (R : Finset (Set Cell)) (T : Set Cell) (r c : Fin 4 → Fin 5)
    (side : ∀ z∈R, z∈oneSided) (mono : Preserves R T)
    (hr : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (r i,k)∈T ∧ (r j,k)∉T)
    (hc : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (k,c i)∈T ∧ (k,c j)∉T) :
    8 ≤ R.card := by
  classical
  let U := R.filter Row
  let V := R.filter (fun z => ¬ Row z)
  have ru : ∀ z∈U, Row z := fun _ hz => (mem_filter.mp hz).2
  have cv : ∀ z∈V, Col z := fun z hz => (side z (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2
  have notU : ∀ z∈R, z∉U → Col z := by
    intro z hz h
    exact cv _ (mem_filter.mpr ⟨hz,fun hR => h (mem_filter.mpr ⟨hz,hR⟩)⟩)
  have notV : ∀ z∈R, z∉V → Row z := by
    intro z hz h
    by_contra hn
    exact h (mem_filter.mpr ⟨hz,hn⟩)
  have a := rows_force R U T r mono ru notU hr
  have b := cols_force R V T c mono cv notV hc
  have sum : U.card+V.card=R.card := card_filter_add_card_filter_not (s:=R) (p:=Row)
  omega

end PEqualNP.Outside.L_meta_61555_aux
namespace PEqualNP.Outside.L_meta_61555_aux

open Finset

inductive Formula (X : Type)
  | atom (s : Set X)
  | join (meet : Bool) (a b : Formula X)

namespace Formula

variable {X : Type}

def value : Formula X → Set X
  | .atom s => s
  | .join op a b => binary (a.value,b.value,op)

noncomputable def inputs : Formula X → Finset (Set X)
  | .atom s => {s}
  | .join _ a b => by classical exact a.inputs ∪ b.inputs

def Once : Formula X → Prop
  | .atom _ => True
  | .join _ a b => Once a ∧ Once b ∧ Disjoint a.inputs b.inputs

lemma respects (a : Formula X) : Preserves a.inputs a.value := by
  classical
  induction a with
  | atom s => exact preserves_atom (mem_singleton_self s)
  | join op a b ha hb =>
    intro x y hw
    have wa : ∀ t ∈ a.inputs, x∈t → y∈t := fun t ht => hw t (mem_union_left _ ht)
    have wb : ∀ t ∈ b.inputs, x∈t → y∈t := fun t ht => hw t (mem_union_right _ ht)
    cases op
    · intro hx
      exact hx.elim (fun h=>Or.inl (ha x y wa h)) (fun h=>Or.inr (hb x y wb h))
    · intro hx
      exact ⟨ha x y wa hx.1,hb x y wb hx.2⟩

end Formula

def Packed {X : Type} (R Q : Finset (Set X)) (forms : Set X → Formula X) : Prop :=
  (∀ a ∈ Q, (forms a).value = a ∧ (forms a).inputs ⊆ R ∧ (forms a).Once) ∧
  ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (forms a).inputs (forms b).inputs

lemma pack_step {X : Type} {R Q : Finset (Set X)} {g : Gate X}
    (h : binary g ∈ Q) (move : (insert g.1 (insert g.2.1 (Q.erase (binary g)))).card = Q.card+1)
    (old : Set X → Formula X)
    (pack : Packed R (insert g.1 (insert g.2.1 (Q.erase (binary g)))) old) :
    ∃ f, Packed R Q f := by
  classical
  let z := binary g
  let T := Q.erase z
  let S := insert g.1 (insert g.2.1 T)
  have ct : T.card+1=Q.card := by rw [card_erase_of_mem h]; have := card_pos.mpr ⟨z,h⟩; omega
  have atail : g.1 ∉ insert g.2.1 T := by
    intro a
    change S.card = Q.card+1 at move
    have sz : S.card = (insert g.2.1 T).card := by
      change (insert g.1 (insert g.2.1 T)).card=_
      rw [insert_eq_of_mem a]
    have lower := card_insert_le g.2.1 T
    omega
  have btail : g.2.1 ∉ T := by
    intro b
    change S.card = Q.card+1 at move
    have sz : S.card = (insert g.1 T).card := by
      change (insert g.1 (insert g.2.1 T)).card=_
      rw [insert_eq_of_mem b]
    have lower := card_insert_le g.1 T
    omega
  have ab : g.1≠g.2.1 := fun e => atail (mem_insert.mpr (Or.inl e))
  have nei : ∀ w ∈ T, g.1≠w ∧ g.2.1≠w := by
    intro w hw
    refine ⟨fun e => atail (mem_insert_of_mem (e.symm ▸ hw)),fun e => btail (e.symm ▸ hw)⟩
  have la : g.1∈S := mem_insert_self _ _
  have lb : g.2.1∈S := mem_insert_of_mem (mem_insert_self _ _)
  have sub : T ⊆ S := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  let f (s : Set X) := if s=z then Formula.join g.2.2 (old g.1) (old g.2.1) else old s
  refine ⟨f,?_,?_⟩
  · intro w hw
    by_cases eq : w=z
    · rw [eq]
      simp only [f,if_pos rfl,Formula.value,Formula.inputs,Formula.Once]
      obtain ⟨av,asub,an⟩ := pack.1 g.1 la
      obtain ⟨bv,bsub,bn⟩ := pack.1 g.2.1 lb
      exact ⟨by rw [av,bv],union_subset asub bsub,an,bn,pack.2 _ la _ lb ab⟩
    · have wT : w∈T := mem_erase.mpr ⟨eq,hw⟩
      simpa only [f,if_neg eq] using pack.1 w (sub wT)
  · intro a ha b hb ne
    by_cases ea : a=z <;> by_cases eb : b=z
    · exact (ne (ea.trans eb.symm)).elim
    · have bT : b∈T := mem_erase.mpr ⟨eb,hb⟩
      simp only [f,ea,if_pos rfl,if_neg eb,Formula.inputs,disjoint_union_left]
      obtain ⟨nb₁,nb₂⟩ := nei b bT
      exact ⟨pack.2 _ la _ (sub bT) nb₁,pack.2 _ lb _ (sub bT) nb₂⟩
    · have aT : a∈T := mem_erase.mpr ⟨ea,ha⟩
      simp only [f,eb,if_pos rfl,if_neg ea,Formula.inputs,disjoint_union_right]
      obtain ⟨na₁,na₂⟩ := nei a aT
      exact ⟨pack.2 _ (sub aT) _ la na₁.symm,pack.2 _ (sub aT) _ lb na₂.symm⟩
    · have aT : a∈T := mem_erase.mpr ⟨ea,ha⟩
      have bT : b∈T := mem_erase.mpr ⟨eb,hb⟩
      simpa only [f,if_neg ea,if_neg eb] using pack.2 a (sub aT) b (sub bT) ne

lemma tight_inputs {X : Type} (raw : Stock X) (gs : List (Gate X)) :
    ∀ Q : Finset (Set X), (∀ z ∈ Q, z ∈ gs.foldl step raw) →
    ∃ R : Finset (Set X), R.card ≤ Q.card+gs.length ∧ (∀ z ∈ R, z ∈ raw) ∧
      (∀ z ∈ Q, Preserves R z) ∧
      (R.card = Q.card+gs.length → ∃ f, Packed R Q f) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro Q hQ
    refine ⟨Q,by simp,hQ,(fun _ hz=>preserves_atom hz),fun _=>⟨Formula.atom,?_,?_⟩⟩
    · intro w hw
      exact ⟨rfl,singleton_subset_iff.mpr hw,trivial⟩
    · intro a _ b _ ne
      simpa only [Formula.inputs,disjoint_singleton] using ne
  | append_singleton gs g ih =>
    intro Q hQ
    have hQ' : ∀ z ∈ Q, z ∈ step (gs.foldl step raw) g := by
      intro z hz
      simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using hQ z hz
    by_cases earlier : ∀ z ∈ Q, z∈gs.foldl step raw
    · obtain ⟨R,c,sound,agree,_⟩ := ih Q earlier
      refine ⟨R,?_,sound,agree,?_⟩
      · simp only [List.length_append,List.length_singleton]; omega
      · simp only [List.length_append,List.length_singleton]; omega
    · push Not at earlier
      obtain ⟨z,hz,hn⟩ := earlier
      have fromGate : g.1 ∈ gs.foldl step raw ∧ g.2.1 ∈ gs.foldl step raw ∧ z = binary g :=
        (hQ' z hz).resolve_left hn
      have gateMem : binary g ∈ Q := fromGate.2.2 ▸ hz
      let Q' := insert g.1 (insert g.2.1 (Q.erase (binary g)))
      have avail : ∀ z ∈ Q', z ∈ gs.foldl step raw := by
        intro w hw
        simp only [Q',mem_insert,mem_erase] at hw
        rcases hw with rfl|rfl|⟨ne,hm⟩
        · exact fromGate.1
        · exact fromGate.2.1
        · rcases hQ' w hm with this | after
          · exact this
          · exact (ne after.2.2).elim
      obtain ⟨R,c,sound,agree,tight⟩ := ih Q' avail
      have smaller : Q'.card ≤ Q.card+1 := by
        have hp : 0<Q.card := card_pos.mpr ⟨_,gateMem⟩
        calc
          Q'.card ≤ (insert g.2.1 (Q.erase (binary g))).card + 1 := card_insert_le _ _
          _ ≤ (Q.erase (binary g)).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
          _ = Q.card + 1 := by rw [card_erase_of_mem gateMem]; omega
      refine ⟨R,by simp only [List.length_append,List.length_singleton]; omega,sound,?_,?_⟩
      · intro w hw
        by_cases e : w=binary g
        · subst w
          exact preserves_gate (agree _ (mem_insert_self _ _))
            (agree _ (mem_insert_of_mem (mem_insert_self _ _)))
        · exact agree _ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨e,hw⟩)))
      · intro equal
        simp only [List.length_append,List.length_singleton] at equal
        have eq' : R.card = Q'.card+gs.length := by omega
        have move : Q'.card = Q.card+1 := by omega
        obtain ⟨plan,valid⟩ := tight eq'
        exact pack_step gateMem move plan valid

lemma tight_formula (T : Set Cell) (r c : Fin 4 → Fin 5)
    (hr : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (r i,k)∈T ∧ (r j,k)∉T)
    (hc : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (k,c i)∈T ∧ (k,c j)∉T)
    (gs : List (Gate Cell)) (len : gs.length ≤ 7) (mem : T∈gs.foldl step oneSided) :
    ∃ f : Formula Cell, f.value=T ∧ f.Once ∧ f.inputs.card=8 ∧ ∀ w∈f.inputs, w∈oneSided := by
  classical
  obtain ⟨R,hR,side,agree,full⟩ := tight_inputs oneSided gs {T}
    (fun w hw => by simpa only [mem_singleton.mp hw] using mem)
  have lower := eight R T r c side (agree _ (mem_singleton_self _)) hr hc
  simp only [card_singleton] at hR full
  obtain ⟨p,hp⟩ := full (by omega)
  obtain ⟨same,subset,once⟩ := hp.1 T (mem_singleton_self _)
  have sides : ∀ w∈(p T).inputs, w∈oneSided := fun w hw => side _ (subset hw)
  have monotonic := (p T).respects
  rw [same] at monotonic
  have more := eight (p T).inputs T r c sides monotonic hr hc
  exact ⟨_,same,once,by have := card_le_card subset; omega,sides⟩

end PEqualNP.Outside.L_meta_61555_aux
namespace PEqualNP.Outside.L_meta_61555_aux

open Finset

def bitset {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2^i.val

lemma mask8_facts : ∀ S : Finset (Fin 8),
    bitset S < 256 ∧ ∀ i : Fin 8, (bitset S).testBit i.val = decide (i∈S) := by
  decide +kernel

lemma mask8_union (S T : Finset (Fin 8)) :
    bitset (S∪T) = bitset S ||| bitset T := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<8
  · let i : Fin 8 := ⟨j,h⟩
    change (bitset (S∪T)).testBit i.val = (bitset S ||| bitset T).testBit i.val
    rw [Nat.testBit_or,(mask8_facts _).2 i,(mask8_facts _).2 i,(mask8_facts _).2 i]
    simp
  · have small (U : Finset (Fin 8)) : (bitset U).testBit j = false := by
      apply Nat.testBit_lt_two_pow
      exact (mask8_facts U).1.trans_le (show 256 ≤ 2^j from Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 8≤j by omega))
    rw [Nat.testBit_or,small,small,small]
    rfl

lemma mask8_disjoint {S T : Finset (Fin 8)} (h : Disjoint S T) :
    bitset S &&& bitset T = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.zero_testBit]
  by_cases small : j<8
  · let i : Fin 8 := ⟨j,small⟩
    change (bitset S &&& bitset T).testBit i.val = false
    rw [Nat.testBit_and,(mask8_facts _).2 i,(mask8_facts _).2 i]
    by_cases hs : i∈S
    · have ht : i ∉ T := fun ht=>disjoint_left.mp h hs ht
      simp [hs,ht]
    · simp [hs]
  · have z : (bitset S).testBit j = false := Nat.testBit_lt_two_pow
      ((mask8_facts S).1.trans_le (show 256 ≤ 2^j from Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 8≤j by omega)))
    simp [Nat.testBit_and,z]

lemma mask8_pos {S : Finset (Fin 8)} (h : S.Nonempty) : 0 < bitset S := by
  obtain ⟨i,hi⟩ := h
  have b := (mask8_facts S).2 i
  simp [hi] at b
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,Nat.zero_testBit] at b
  contradiction

def cellOf (p : Fin 25) : Cell := finProdFinEquiv.symm p

def cells (b : Fin 25 → Bool) : ℕ :=
  (List.finRange 25).foldr (fun p v => if b p then (2^p.val) ||| v else v) 0

lemma cells_bit (b : Fin 25 → Bool) (p : Fin 25) : (cells b).testBit p.val = b p := by
  have go (l : List (Fin 25)) :
      ((l.foldr (fun q v => if b q then (2^q.val) ||| v else v) 0).testBit p.val = true) ↔ p∈l ∧ b p=true := by
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.foldr_cons]
      by_cases same : p=q
      · subst q
        cases hp : b p <;> simp [hp,Nat.testBit_or,Nat.testBit_two_pow,ih]
      · have ne : q.val≠p.val := fun hv=>same (Fin.ext hv.symm)
        cases hq : b q <;> simp [hq,Nat.testBit_or,Nat.testBit_two_pow,ih,same,ne,ne.symm]
  apply Bool.eq_iff_iff.mpr
  simpa [cells] using go (List.finRange 25)

abbrev Codes := Fin 25 → ℕ

def projLE (code : Codes) (m : ℕ) (p q : Fin 25) : Bool :=
  Nat.beq ((code p &&& (code q ^^^ 255)) &&& m) 0

def forcedUp (code : Codes) (m word : ℕ) (p : Fin 25) : Bool :=
  (List.finRange 25).any fun q => word.testBit q.val && projLE code m q p

def forcedDown (code : Codes) (m word : ℕ) (p : Fin 25) : Bool :=
  (List.finRange 25).any fun q => word.testBit q.val && projLE code m p q

def meetBlocked (code : Codes) (a b yes no : ℕ) : Bool :=
  (List.finRange 25).any fun p =>
    no.testBit p.val && forcedUp code a yes p && forcedUp code b yes p

def joinBlocked (code : Codes) (a b yes no : ℕ) : Bool :=
  (List.finRange 25).any fun p =>
    yes.testBit p.val && forcedDown code a no p && forcedDown code b no p

def singletonMask (m : ℕ) : Bool := [1,2,4,8,16,32,64,128].contains m

def possible (fuel : ℕ) (code : Codes) (m yes no : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel+1 =>
    singletonMask m ||
    (List.range 256).any fun a =>
      let b := m ^^^ a
      !Nat.beq a 0 && !Nat.beq b 0 && Nat.beq (a &&& m) a &&
        ((!joinBlocked code a b yes no &&
          possible fuel code a (yes &&& cells (forcedDown code b no)) no &&
          possible fuel code b (yes &&& cells (forcedDown code a no)) no) ||
         (!meetBlocked code a b yes no &&
          possible fuel code a yes (no &&& cells (forcedUp code b yes)) &&
          possible fuel code b yes (no &&& cells (forcedUp code a yes))))

def Fits (f : Formula Cell) (yes no : ℕ) : Prop :=
  (∀ p : Fin 25, yes.testBit p.val=true → cellOf p ∈ f.value) ∧
  (∀ p : Fin 25, no.testBit p.val=true → cellOf p ∉ f.value)

noncomputable def labels (basis : Fin 8 → Set Cell) (f : Formula Cell) : Finset (Fin 8) := by
  classical exact univ.filter (fun j => basis j ∈ f.inputs)
def based (basis : Fin 8 → Set Cell) (f : Formula Cell) : Prop :=
  ∀ w ∈ f.inputs, ∃ j, basis j=w
def encodes (basis : Fin 8 → Set Cell) (code : Codes) : Prop :=
  ∀ (p : Fin 25) (j : Fin 8), (code p).testBit j.val=true ↔ cellOf p ∈ basis j

lemma label_mem {basis : Fin 8 → Set Cell} {f : Formula Cell} {j : Fin 8} :
    j∈labels basis f ↔ basis j∈f.inputs := by
  classical simp [labels]

lemma all_bits255 : ∀ i : Fin 8, (255:ℕ).testBit i.val=true := by decide +kernel

lemma agree_bits {basis : Fin 8 → Set Cell} {code : Codes} {f : Formula Cell}
    (covered : based basis f) (bc : encodes basis code) {p q : Fin 25}
    (h : projLE code (bitset (labels basis f)) p q = true) :
    ∀ w∈f.inputs, cellOf p ∈ w → cellOf q ∈ w := by
  intro w hw hp
  obtain ⟨j,rfl⟩ := covered w hw
  have one := all_bits255 j
  have ep := (bc p j).mpr hp
  have lj : (bitset (labels basis f)).testBit j.val = true := by
    rw [(mask8_facts _).2 j,decide_eq_true_eq]
    exact label_mem.mpr hw
  have eq := congrArg (fun n : ℕ=>n.testBit j.val) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and,Nat.testBit_xor,ep,one,lj,Nat.zero_testBit] at eq
  apply (bc q j).mp
  cases t : (code q).testBit j.val <;> simp_all

lemma up_sound {f : Formula Cell} {basis : Fin 8 → Set Cell} {code : Codes} {P : ℕ} {p : Fin 25}
    (covered : based basis f) (bc : encodes basis code)
    (accept : ∀ q : Fin 25, P.testBit q.val=true → cellOf q∈f.value)
    (h : forcedUp code (bitset (labels basis f)) P p = true) : cellOf p∈f.value := by
  obtain ⟨q,_,hq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hq
  obtain ⟨qp,rel⟩ := hq
  exact f.respects _ _ (agree_bits covered bc rel) (accept q qp)

lemma down_sound {f : Formula Cell} {basis : Fin 8 → Set Cell} {code : Codes} {N : ℕ} {p : Fin 25}
    (covered : based basis f) (bc : encodes basis code)
    (reject : ∀ q : Fin 25, N.testBit q.val=true → cellOf q∉f.value)
    (h : forcedDown code (bitset (labels basis f)) N p = true) : cellOf p∉f.value := by
  intro hit
  obtain ⟨q,_,hq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hq
  obtain ⟨qn,rel⟩ := hq
  exact reject q qn (f.respects _ _ (agree_bits covered bc rel) hit)

lemma supports_nonempty {X : Type} (f : Formula X) : f.inputs.Nonempty := by
  classical
  induction f with
  | atom => exact singleton_nonempty _
  | join o x y hx hy => exact hx.mono (subset_union_left)

lemma label_nonempty {basis : Fin 8 → Set Cell} {f : Formula Cell} (cov : based basis f) :
    (labels basis f).Nonempty := by
  obtain ⟨w,hw⟩ := supports_nonempty f
  obtain ⟨j,rfl⟩ := cov w hw
  exact ⟨j,label_mem.mpr hw⟩

lemma node_mask {basis : Fin 8 → Set Cell} {a b : Formula Cell} {meet : Bool} :
    labels basis (.join meet a b) = labels basis a ∪ labels basis b := by
  classical
  ext j
  simp only [label_mem,mem_union,Formula.inputs]

lemma node_based {basis : Fin 8 → Set Cell} {a b : Formula Cell} {meet : Bool}
    (h : based basis (.join meet a b)) : based basis a ∧ based basis b := by
  classical
  exact ⟨fun w hw=>h w (mem_union_left _ hw),fun w hw=>h w (mem_union_right _ hw)⟩

lemma node_disjoint {basis : Fin 8 → Set Cell} {a b : Formula Cell}
    (h : Disjoint a.inputs b.inputs) : Disjoint (labels basis a) (labels basis b) :=
  disjoint_left.mpr (fun _ x y=>disjoint_left.mp h (label_mem.mp x) (label_mem.mp y))

lemma singleton_has : ∀ j : Fin 8, singletonMask (bitset ({j} : Finset (Fin 8)))=true := by
  decide +kernel

lemma singleton_labels {basis : Fin 8 → Set Cell} (inj : Function.Injective basis) (j : Fin 8) :
    labels basis (.atom (basis j)) = {j} := by
  classical
  ext i
  simp only [label_mem,Formula.inputs,mem_singleton,inj.eq_iff]

lemma possible_sound (fuel : ℕ) (basis : Fin 8 → Set Cell) (inj : Function.Injective basis)
    (code : Codes) (bc : encodes basis code) :
    ∀ (f : Formula Cell) (yes no : ℕ), based basis f → f.Once → Fits f yes no →
      possible fuel code (bitset (labels basis f)) yes no = true := by
  classical
  induction fuel with
  | zero => intro f yes no cover once fit; rfl
  | succ fuel ih =>
    intro f yes no cover once fit
    cases f with
    | atom w =>
      obtain ⟨j,rfl⟩ := cover w (mem_singleton_self _)
      rw [singleton_labels inj j]
      simp only [possible,singleton_has,Bool.true_or]
    | join meet l r =>
      obtain ⟨coverL,coverR⟩ := node_based cover
      obtain ⟨ol,orr,dis⟩ := once
      let a := bitset (labels basis l)
      let b := bitset (labels basis r)
      have mask : bitset (labels basis (.join meet l r)) = a ||| b := by
        rw [node_mask,mask8_union]
      have apos : 0<a := mask8_pos (label_nonempty coverL)
      have bpos : 0<b := mask8_pos (label_nonempty coverR)
      have az : a &&& b = 0 := mask8_disjoint (node_disjoint dis)
      have tail : (a ||| b) ^^^ a = b := by
        apply Nat.eq_of_testBit_eq
        intro i
        have z := congrArg (fun n : ℕ=>n.testBit i) az
        simp only [Nat.testBit_and,Nat.zero_testBit] at z
        rw [Nat.testBit_xor,Nat.testBit_or]
        cases va : a.testBit i <;> cases vb : b.testBit i <;> simp_all
      have submask : a &&& (a ||| b) = a := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and,Nat.testBit_or]
        cases a.testBit i <;> simp
      rw [mask]
      simp only [possible,Bool.or_eq_true]
      right
      apply List.any_eq_true.mpr
      refine ⟨a,List.mem_range.mpr (mask8_facts _).1,?_⟩
      have azero : Nat.beq a 0=false := by
        cases e : Nat.beq a 0
        · rfl
        · exact ((Nat.ne_of_gt apos) (Nat.eq_of_beq_eq_true e)).elim
      have bzero : Nat.beq b 0=false := by
        cases e : Nat.beq b 0
        · rfl
        · exact ((Nat.ne_of_gt bpos) (Nat.eq_of_beq_eq_true e)).elim
      simp only [tail,submask,Nat.beq_refl,azero,bzero,Bool.not_false,Bool.true_and]
      cases meet
      · have noL : ∀ p : Fin 25, no.testBit p.val=true → cellOf p∉l.value :=
          fun p hn hit=> fit.2 p hn (Or.inl hit)
        have noR : ∀ p : Fin 25, no.testBit p.val=true → cellOf p∉r.value :=
          fun p hn hit=> fit.2 p hn (Or.inr hit)
        have leftFit : Fits l (yes &&& cells (forcedDown code b no)) no := by
          refine ⟨?_,noL⟩
          intro p hp
          rw [Nat.testBit_and,cells_bit] at hp
          simp only [Bool.and_eq_true] at hp
          obtain ⟨hy,down⟩ := hp
          exact (fit.1 p hy).resolve_right (down_sound coverR bc noR down)
        have rightFit : Fits r (yes &&& cells (forcedDown code a no)) no := by
          refine ⟨?_,noR⟩
          intro p hp
          rw [Nat.testBit_and,cells_bit] at hp
          simp only [Bool.and_eq_true] at hp
          obtain ⟨hy,down⟩ := hp
          exact (fit.1 p hy).resolve_left (down_sound coverL bc noL down)
        have clear : joinBlocked code a b yes no = false := by
          cases test : joinBlocked code a b yes no
          · rfl
          · obtain ⟨p,_,hp⟩ := List.any_eq_true.mp test
            simp only [Bool.and_eq_true] at hp
            obtain ⟨⟨hy,dl⟩,dr⟩ := hp
            exact ((fit.1 p hy).elim (down_sound coverL bc noL dl) (down_sound coverR bc noR dr)).elim
        have ll : possible fuel code a (yes &&& cells (forcedDown code b no)) no = true :=
          ih l _ _ coverL ol leftFit
        have rr : possible fuel code b (yes &&& cells (forcedDown code a no)) no = true :=
          ih r _ _ coverR orr rightFit
        simp only [clear,Bool.not_false,Bool.true_and,ll,rr,Bool.true_or,Bool.and_true]
      · have yesL : ∀ p : Fin 25, yes.testBit p.val=true → cellOf p∈l.value :=
          fun p hp=>(fit.1 p hp).1
        have yesR : ∀ p : Fin 25, yes.testBit p.val=true → cellOf p∈r.value :=
          fun p hp=>(fit.1 p hp).2
        have leftFit : Fits l yes (no &&& cells (forcedUp code b yes)) := by
          refine ⟨yesL,?_⟩
          intro p hp hit
          rw [Nat.testBit_and,cells_bit] at hp
          simp only [Bool.and_eq_true] at hp
          obtain ⟨hn,up⟩ := hp
          exact fit.2 p hn ⟨hit,up_sound coverR bc yesR up⟩
        have rightFit : Fits r yes (no &&& cells (forcedUp code a yes)) := by
          refine ⟨yesR,?_⟩
          intro p hp hit
          rw [Nat.testBit_and,cells_bit] at hp
          simp only [Bool.and_eq_true] at hp
          obtain ⟨hn,up⟩ := hp
          exact fit.2 p hn ⟨up_sound coverL bc yesL up,hit⟩
        have clear : meetBlocked code a b yes no = false := by
          cases test : meetBlocked code a b yes no
          · rfl
          · obtain ⟨p,_,hp⟩ := List.any_eq_true.mp test
            simp only [Bool.and_eq_true] at hp
            obtain ⟨⟨hn,ul⟩,ur⟩ := hp
            exact (fit.2 p hn ⟨up_sound coverL bc yesL ul,up_sound coverR bc yesR ur⟩).elim
        have ll : possible fuel code a yes (no &&& cells (forcedUp code b yes)) = true :=
          ih l _ _ coverL ol leftFit
        have rr : possible fuel code b yes (no &&& cells (forcedUp code a yes)) = true :=
          ih r _ _ coverR orr rightFit
        simp only [clear,Bool.not_false,Bool.true_and,ll,rr,Bool.or_true,Bool.and_true]

end PEqualNP.Outside.L_meta_61555_aux


namespace PEqualNP.Outside.L_meta_61555_aux

open Finset

def targetWord : Nat := 32427367
def target : Set Cell := table targetWord

def rContrast : Fin 4 → Fin 5 := ![0,1,2,3]
def cContrast : Fin 4 → Fin 5 := ![0,1,2,3]

lemma rowContra : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (rContrast i,k)∈target ∧ (rContrast j,k)∉target := by
  unfold target targetWord table
  decide +kernel

lemma colContra : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5, (k,cContrast i)∈target ∧ (k,cContrast j)∉target := by
  unfold target targetWord table
  decide +kernel

def rowWord (w : ℕ) : Set Cell := {p | w.testBit p.1.val = true}
def colWord (w : ℕ) : Set Cell := {p | w.testBit p.2.val = true}

def sectionWord (f : Fin 5 → Bool) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn f)).toNat

lemma sectionWord_lt (f : Fin 5 → Bool) : sectionWord f < 32 := by
  have bound := (BitVec.ofBoolListLE (List.ofFn f)).isLt
  simpa [sectionWord] using bound

lemma sectionWord_bit (f : Fin 5 → Bool) (i : Fin 5) :
    (sectionWord f).testBit i.val = f i := by
  simp only [sectionWord,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE]
  have bd : i.val < (List.ofFn f).length := by simpa using i.isLt
  rw [List.getD_eq_getElem _ _ bd,List.getElem_ofFn]

noncomputable def rowCode (S : Set Cell) : ℕ := by
  classical
  exact sectionWord (fun i => decide ((i,(0:Fin 5))∈S))

noncomputable def colCode (S : Set Cell) : ℕ := by
  classical
  exact sectionWord (fun j => decide (((0:Fin 5),j)∈S))

lemma rowReconstruct {S : Set Cell} (h : Row S) : rowWord (rowCode S)=S := by
  classical
  obtain ⟨row,rfl⟩ := h
  ext p
  simp only [rowWord,Set.mem_setOf_eq,rowCode,sectionWord_bit,decide_eq_true_eq,rowCylinder]

lemma colReconstruct {S : Set Cell} (h : Col S) : colWord (colCode S)=S := by
  classical
  obtain ⟨col,rfl⟩ := h
  ext p
  simp only [colWord,Set.mem_setOf_eq,colCode,sectionWord_bit,decide_eq_true_eq,colCylinder]

lemma axesDisjoint {S : Set Cell} (r : Row S) (c : Col S) : S=∅ ∨ S=Set.univ := by
  classical
  obtain ⟨R,rfl⟩ := r
  obtain ⟨C,eq⟩ := c
  by_cases on : (0:Fin 5) ∈ R
  · right
    have allC (j : Fin 5) : j∈C := by
      have h : ((0:Fin 5),j)∈rowCylinder R := on
      rw [eq] at h
      exact h
    ext p
    rw [eq]
    exact iff_of_true (allC p.2) (Set.mem_univ p)
  · left
    have noC (j : Fin 5) : j∉C := by
      intro h
      apply on
      have e : ((0:Fin 5),j)∈colCylinder C := h
      rw [←eq] at e
      exact e
    ext p
    rw [eq]
    exact iff_of_false (noC p.2) (by simp)

lemma nonconstantInputs (R : Finset (Set Cell))
    (count : R.card=8) (side : ∀ z∈R,z∈oneSided) (mono : Preserves R target) :
    ∀ z∈R, z≠∅ ∧ z≠Set.univ := by
  classical
  intro z hz
  suffices bad : z=∅ ∨ z=Set.univ → False from
    ⟨fun h => bad (Or.inl h),fun h => bad (Or.inr h)⟩
  intro bad
  have active : Preserves (R.erase z) target := by
    intro x y preserves hx
    apply mono x y _ hx
    intro a ha xa
    by_cases eq : a=z
    · subst a
      rcases bad with rfl|rfl
      · exact False.elim xa
      · exact Set.mem_univ y
    · exact preserves a (mem_erase.mpr ⟨eq,ha⟩) xa
  have bound := eight (R.erase z) target rContrast cContrast
    (fun a ha=>side a (mem_of_mem_erase ha)) active rowContra colContra
  rw [card_erase_of_mem hz,count] at bound
  omega

end PEqualNP.Outside.L_meta_61555_aux


namespace PEqualNP.Outside.L_meta_61555_aux

open Finset

def seat (column : Bool) (a b : Fin 5) : Cell := if column then (b,a) else (a,b)

def strip (column : Bool) (code : Nat) : Set Cell :=
  if column then colWord code else rowWord code

lemma seat_bit (column : Bool) (w : Nat) (a b : Fin 5) :
    seat column a b ∈ strip column w ↔ w.testBit a.val = true := by
  cases column <;> rfl

lemma other_seat (column : Bool) (w : Nat) (a b : Fin 5) :
    seat column a b ∈ strip (!column) w ↔ w.testBit b.val = true := by
  cases column <;> rfl

def tBit (p : Cell) : Bool := targetWord.testBit (5*p.1.val+p.2.val)

def mustDistinguish (column : Bool) (a b : Fin 5) : Bool :=
  (List.finRange 5).any (fun k => tBit (seat column a k) && !tBit (seat column b k))

def pairList : List (Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap (fun a => (List.finRange 5).map (fun b => (a,b)))

def required (_column : Bool) : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)]

lemma required_exact (column : Bool) (p : Fin 5 × Fin 5) :
    p ∈ required column ↔ mustDistinguish column p.1 p.2=true := by
  revert column p
  decide +kernel

def compatible (column : Bool) (family : List Nat) : Bool :=
  (required column).all (fun p => family.any (fun m => m.testBit p.1.val && !m.testBit p.2.val))

def rawLists : List (List Nat) := (List.range' 1 30).sublistsLen 4

def allowedFamilies (column : Bool) : List (List Nat) :=
  rawLists.filter (compatible column)

lemma familyInRaw (s : Finset Nat) (count : s.card=4)
    (room : ∀ m ∈ s, 1 ≤ m ∧ m < 31) : s.sort ∈ rawLists := by
  apply List.mem_sublistsLen.mpr
  have sub : s.sort ⊆ List.range' 1 30 := by
    intro m hm
    obtain ⟨l,r⟩ := room m ((Finset.mem_sort (·≤·)).mp hm)
    exact List.mem_range'_1.mpr (by omega)
  exact ⟨List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (Finset.sort_nodup _ _) sub)
      (s.pairwise_sort (·≤·)) (List.pairwise_le_range' _),by simp [count]⟩

lemma allowedSound (column : Bool) (R : Finset (Set Cell)) (current others : Finset Nat)
    (mono : Preserves R target)
    (casesR : ∀ t∈R, (∃ m∈current, t=strip column m) ∨ ∃ m∈others,t=strip (!column) m)
    (count : current.card=4) (room : ∀ m ∈ current, 1 ≤ m ∧ m < 31) :
    current.sort ∈ allowedFamilies column := by
  apply List.mem_filter.mpr
  refine ⟨familyInRaw current count room,?_⟩
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ req
  have flag := (required_exact column (a,b)).mp req
  obtain ⟨k,_,test⟩ := List.any_eq_true.mp flag
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp test
  have hit : seat column a k ∈ target := yes
  have miss : seat column b k ∉ target := by
    intro h
    have dt : tBit (seat column b k)=true := h
    simp [dt] at no
  by_contra fail
  apply miss
  apply mono (seat column a k) (seat column b k) _ hit
  intro z hz atA
  rcases casesR z hz with ⟨m,mCap,rfl⟩|⟨m,_,rfl⟩
  · have ha := (seat_bit column m a k).mp atA
    apply (seat_bit column m b k).mpr
    by_contra hb
    apply fail
    exact List.any_eq_true.mpr ⟨m,(Finset.mem_sort (·≤·)).mpr mCap,
      Bool.and_eq_true_iff.mpr ⟨ha,by cases eq : m.testBit b.val <;> simp_all⟩⟩
  · exact (other_seat column m b k).mpr ((other_seat column m a k).mp atA)

end PEqualNP.Outside.L_meta_61555_aux


namespace PEqualNP.Outside.L_meta_61555_aux

open Finset

lemma constant_strip (column : Bool) :
    strip column 0 = ∅ ∧ strip column 31 = Set.univ := by
  constructor <;> ext p <;> cases column
  all_goals
    simp [strip,rowWord,colWord]
  · have h : ∀ k : Fin 5, (31:ℕ).testBit k.val=true := by decide +kernel
    exact h p.1
  · have h : ∀ k : Fin 5, (31:ℕ).testBit k.val=true := by decide +kernel
    exact h p.2

lemma rowRoom {t : Set Cell} (r : Row t) (n0 : t≠∅) (n1 : t≠Set.univ) :
    1 ≤ rowCode t ∧ rowCode t < 31 := by
  have h : rowCode t <32 := by
    unfold rowCode
    exact sectionWord_lt _
  have no0 : rowCode t≠0 := fun eq =>
    n0 ((rowReconstruct r).symm.trans (by rw [eq]; exact (constant_strip false).1))
  have no1 : rowCode t≠31 := fun eq =>
    n1 ((rowReconstruct r).symm.trans (by rw [eq]; exact (constant_strip false).2))
  omega

lemma colRoom {t : Set Cell} (r : Col t) (n0 : t≠∅) (n1 : t≠Set.univ) :
    1 ≤ colCode t ∧ colCode t < 31 := by
  have h : colCode t <32 := by
    unfold colCode
    exact sectionWord_lt _
  have no0 : colCode t≠0 := fun eq =>
    n0 ((colReconstruct r).symm.trans (by rw [eq]; exact (constant_strip true).1))
  have no1 : colCode t≠31 := fun eq =>
    n1 ((colReconstruct r).symm.trans (by rw [eq]; exact (constant_strip true).2))
  omega

def indexedStrip (r c : List Nat) (i : Fin 8) : Set Cell :=
  if i.val<4 then rowWord (r.getD i.val 0) else colWord (c.getD (i.val-4) 0)

lemma rowIndexed (r c : List Nat) (len : r.length=4) {m : Nat} (h : m∈r) :
    ∃ i : Fin 8, indexedStrip r c i=rowWord m := by
  obtain ⟨a,bd,eq⟩ := List.mem_iff_getElem.mp h
  let i : Fin 8 := ⟨a,by omega⟩
  refine ⟨i,?_⟩
  have lt : i.val<4 := by dsimp [i];omega
  rw [indexedStrip,if_pos lt,List.getD_eq_getElem _ _ bd,eq]

lemma colIndexed (r c : List Nat) (len : c.length=4) {m : Nat} (h : m∈c) :
    ∃ i : Fin 8, indexedStrip r c i=colWord m := by
  obtain ⟨a,bd,eq⟩ := List.mem_iff_getElem.mp h
  let i : Fin 8 := ⟨4+a,by omega⟩
  refine ⟨i,?_⟩
  have ge : ¬ i.val<4 := by dsimp [i];omega
  have sub : i.val-4=a := by dsimp [i];omega
  rw [indexedStrip,if_neg ge,sub,List.getD_eq_getElem _ _ bd,eq]

structure Normalized (R : Finset (Set Cell)) where
  r : List Nat
  c : List Nat
  rows : r∈allowedFamilies false
  cols : c∈allowedFamilies true
  rowsLen : r.length = 4
  colsLen : c.length = 4
  covered : ∀ z∈R, ∃ i : Fin 8, indexedStrip r c i=z

theorem normalization (R : Finset (Set Cell))
    (cardR : R.card=8) (raw : ∀ t∈R,t∈oneSided) (mono : Preserves R target) :
    Nonempty (Normalized R) := by
  classical
  let rows := R.filter Row
  let cols := R.filter (fun z=>¬ Row z)
  have rowType : ∀ t∈rows, Row t := fun _ h=>(mem_filter.mp h).2
  have colType : ∀ t∈cols, Col t := fun t h=>(raw t (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2
  have notRows : ∀ t∈R,t∉rows → Col t := by
    intro t inside out
    exact (raw t inside).resolve_left (fun ht=>out (mem_filter.mpr ⟨inside,ht⟩))
  have notCols : ∀ t∈R,t∉cols → Row t := by
    intro t inside out
    by_contra no
    exact out (mem_filter.mpr ⟨inside,no⟩)
  have rfloor := rows_force R rows target rContrast mono rowType notRows rowContra
  have cfloor := cols_force R cols target cContrast mono colType notCols colContra
  have sum : rows.card+cols.card=R.card := card_filter_add_card_filter_not (s:=R) (p:=Row)
  have rn : rows.card=4 := by omega
  have cn : cols.card=4 := by omega
  let r := rows.image rowCode
  let c := cols.image colCode
  have rcard : r.card=4 := by
    rw [card_image_of_injOn (f:=rowCode) ?_,rn]
    intro a ha b hb eq
    exact (rowReconstruct (rowType a ha)).symm.trans
      ((congrArg rowWord eq).trans (rowReconstruct (rowType b hb)))
  have ccard : c.card=4 := by
    rw [card_image_of_injOn (f:=colCode) ?_,cn]
    intro a ha b hb eq
    exact (colReconstruct (colType a ha)).symm.trans
      ((congrArg colWord eq).trans (colReconstruct (colType b hb)))
  have rrange : ∀ m ∈ r, 1 ≤ m ∧ m < 31 := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have non := nonconstantInputs R cardR raw mono t (mem_filter.mp ht).1
    exact rowRoom (rowType t ht) non.1 non.2
  have crange : ∀ m ∈ c, 1 ≤ m ∧ m < 31 := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have non := nonconstantInputs R cardR raw mono t (mem_filter.mp ht).1
    exact colRoom (colType t ht) non.1 non.2
  have both (z : Set Cell) (hz : z∈R) :
      (∃ m∈r, z=rowWord m) ∨ (∃ m∈c, z=colWord m) := by
    by_cases h : Row z
    · exact Or.inl ⟨rowCode z,mem_image_of_mem _ (mem_filter.mpr ⟨hz,h⟩),(rowReconstruct h).symm⟩
    · exact Or.inr ⟨colCode z,mem_image_of_mem _ (mem_filter.mpr ⟨hz,h⟩),
        (colReconstruct ((raw z hz).resolve_left h)).symm⟩
  have rr := allowedSound false R r c mono both rcard rrange
  have cc := allowedSound true R c r mono (fun z hz=>(both z hz).symm) ccard crange
  have rl : r.sort.length=4 := by simp [rcard]
  have cl : c.sort.length=4 := by simp [ccard]
  refine ⟨⟨r.sort,c.sort,rr,cc,rl,cl,?_⟩⟩
  intro z hz
  rcases both z hz with ⟨m,hm,rfl⟩|⟨m,hm,rfl⟩
  · exact rowIndexed _ _ rl ((mem_sort _).mpr hm)
  · exact colIndexed _ _ cl ((mem_sort _).mpr hm)

end PEqualNP.Outside.L_meta_61555_aux


namespace PEqualNP.Outside.L_meta_61555_aux

open Finset

def digitOf (r c : List Nat) (p : Fin 25) (j : Fin 8) : Bool :=
  if j.val < 4 then (r.getD j.val 0).testBit (cellOf p).1.val
  else (c.getD (j.val-4) 0).testBit (cellOf p).2.val

def codeFor (r c : List Nat) : Codes := fun p =>
  (BitVec.ofBoolListLE (List.ofFn (digitOf r c p))).toNat

lemma encoded (r c : List Nat) : encodes (indexedStrip r c) (codeFor r c) := by
  intro p j
  have bd : j.val < (List.ofFn (digitOf r c p)).length := by simpa using j.isLt
  simp only [codeFor,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ bd,List.getElem_ofFn]
  by_cases row : j.val<4 <;> simp [digitOf,indexedStrip,row,rowWord,colWord]

lemma checkedBasis (basis : Fin 8 → Set Cell) (f : Formula Cell)
    (size : f.inputs.card=8) (cover : based basis f) :
    Function.Injective basis ∧ bitset (labels basis f)=255 := by
  classical
  have sub : f.inputs ⊆ (univ : Finset (Fin 8)).image basis := by
    intro s hs
    obtain ⟨i,eq⟩ := cover s hs
    exact mem_image.mpr ⟨i,mem_univ _,eq⟩
  have count : ((univ : Finset (Fin 8)).image basis).card=8 := by
    have floor := card_le_card sub
    have cap : ((univ : Finset (Fin 8)).image basis).card ≤ 8 := card_image_le.trans (by simp)
    omega
  have eq := eq_of_subset_of_card_le sub (by rw [size,count])
  have inj : Function.Injective basis := fun _ _ same =>
    injOn_of_card_image_eq (by simpa using count) (mem_univ _) (mem_univ _) same
  have full : labels basis f = univ := by
    ext j
    rw [label_mem,eq]
    exact iff_of_true (mem_image_of_mem _ (mem_univ j)) (mem_univ j)
  exact ⟨inj,full.symm ▸ (by decide +kernel : bitset (univ : Finset (Fin 8))=255)⟩

lemma targetAt (p : Fin 25) : cellOf p∈target ↔ targetWord.testBit p.val=true := by
  revert p
  unfold target targetWord table
  decide +kernel

lemma targetFit (f : Formula Cell) (eq : f.value=target) : Fits f targetWord 1127064 := by
  constructor
  · intro p h
    rw [eq,targetAt]
    exact h
  · intro p h
    rw [eq,targetAt]
    have no : ∀ i : Fin 25, (1127064:ℕ).testBit i.val=true → targetWord.testBit i.val=false := by
      decide +kernel
    rw [no p h]
    decide

end PEqualNP.Outside.L_meta_61555_aux


namespace PEqualNP.Outside.L_meta_61555_aux

def rowCandidates : List (List Nat) :=
  [[3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 14, 20, 25], [3, 14, 21, 24], [5, 10, 19, 28], [5, 10, 22, 25], [5, 11, 18, 28], [5, 11, 22, 24], [5, 14, 18, 25], [5, 14, 19, 24], [6, 9, 19, 28], [6, 9, 21, 26], [6, 11, 17, 28], [6, 11, 21, 24], [6, 13, 17, 26], [6, 13, 19, 24], [7, 9, 18, 28], [7, 9, 20, 26], [7, 10, 17, 28], [7, 10, 20, 25], [7, 12, 17, 26], [7, 12, 18, 25], [9, 14, 18, 21], [9, 14, 19, 20], [10, 13, 17, 22], [10, 13, 19, 20], [11, 12, 17, 22], [11, 12, 18, 21]]

def colCandidates : List (List Nat) :=
  [[3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 14, 20, 25], [3, 14, 21, 24], [5, 10, 19, 28], [5, 10, 22, 25], [5, 11, 18, 28], [5, 11, 22, 24], [5, 14, 18, 25], [5, 14, 19, 24], [6, 9, 19, 28], [6, 9, 21, 26], [6, 11, 17, 28], [6, 11, 21, 24], [6, 13, 17, 26], [6, 13, 19, 24], [7, 9, 18, 28], [7, 9, 20, 26], [7, 10, 17, 28], [7, 10, 20, 25], [7, 12, 17, 26], [7, 12, 18, 25], [9, 14, 18, 21], [9, 14, 19, 20], [10, 13, 17, 22], [10, 13, 19, 20], [11, 12, 17, 22], [11, 12, 18, 21]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowEnumerated :
    (allowedFamilies false).all (fun r => rowCandidates.contains r)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma colEnumerated :
    (allowedFamilies true).all (fun c => colCandidates.contains c)=true := by
  decide +kernel

lemma inRows (xs : List Nat) (h : xs∈allowedFamilies false) : xs∈rowCandidates :=
  List.contains_iff_mem.mp (List.all_eq_true.mp rowEnumerated xs h)

lemma inCols (xs : List Nat) (h : xs∈allowedFamilies true) : xs∈colCandidates :=
  List.contains_iff_mem.mp (List.all_eq_true.mp colEnumerated xs h)

end PEqualNP.Outside.L_meta_61555_aux
namespace PEqualNP.Outside.L_meta_61555_aux

open Finset

abbrev GridMove := (Fin 5 → Fin 5) × (Fin 5 → Fin 5)

def moves : List GridMove := [(![0, 1, 2, 3, 4],![0, 1, 2, 3, 4]), (![0, 1, 2, 4, 3],![1, 0, 2, 3, 4]), (![0, 2, 1, 3, 4],![0, 1, 2, 4, 3]), (![0, 2, 1, 4, 3],![1, 0, 2, 4, 3]), (![1, 0, 2, 3, 4],![0, 1, 3, 2, 4]), (![1, 0, 2, 4, 3],![1, 0, 3, 2, 4]), (![1, 2, 0, 3, 4],![0, 1, 3, 4, 2]), (![1, 2, 0, 4, 3],![1, 0, 3, 4, 2]), (![2, 0, 1, 3, 4],![0, 1, 4, 2, 3]), (![2, 0, 1, 4, 3],![1, 0, 4, 2, 3]), (![2, 1, 0, 3, 4],![0, 1, 4, 3, 2]), (![2, 1, 0, 4, 3],![1, 0, 4, 3, 2])]
def rowReps : List (List ℕ) := [[3, 12, 21, 26], [3, 13, 22, 24], [7, 9, 18, 28], [9, 14, 18, 21]]

def moveValid (m : GridMove) : Prop :=
  Function.Bijective m.1 ∧ Function.Bijective m.2 ∧
  ∀ p : Cell, (m.1 p.1,m.2 p.2)∈target ↔ p∈target

instance (m : GridMove) : Decidable (moveValid m) := by
  unfold moveValid Function.Bijective Function.Injective Function.Surjective target table
  infer_instance

lemma all_moves : moves.all (fun m => decide (moveValid m))=true := by decide +kernel

noncomputable def gridEquiv (m : GridMove) (ok : moveValid m) : Cell ≃ Cell :=
  (Equiv.ofBijective m.1 ok.1).prodCongr (Equiv.ofBijective m.2 ok.2.1)

def movedWord (s : Fin 5 → Fin 5) (w : ℕ) : ℕ :=
  sectionWord (fun i => w.testBit (s i).val)

def movedFamily (s : Fin 5 → Fin 5) (xs : List ℕ) : List ℕ :=
  (xs.map (movedWord s)).insertionSort (·≤·)

lemma transport_mem {s : Fin 5 → Fin 5} {xs : List ℕ} {w : ℕ} (h : w∈xs) :
    movedWord s w ∈ movedFamily s xs :=
  (List.mem_insertionSort _).mpr (List.mem_map_of_mem h)

lemma transport_length (s : Fin 5 → Fin 5) (xs : List ℕ) : (movedFamily s xs).length=xs.length := by
  simp [movedFamily]

lemma cover_row_moves : rowCandidates.all (fun r =>
    moves.any (fun m => rowReps.contains (movedFamily m.1 r)))=true := by decide +kernel

lemma cover_col_moves : moves.all (fun m =>
    colCandidates.all (fun c => colCandidates.contains (movedFamily m.2 c)))=true := by decide +kernel

def preimageEmbedding (e : Cell ≃ Cell) : Set Cell ↪ Set Cell :=
  ⟨Set.preimage e,by
    intro a b h
    ext p
    obtain ⟨q,rfl⟩ := e.surjective p
    show q ∈ e ⁻¹' a ↔ q∈e ⁻¹' b
    rw [h]⟩

def Formula.relabel (e : Cell ≃ Cell) : Formula Cell → Formula Cell
  | .atom s => .atom (e ⁻¹' s)
  | .join v a b => .join v (a.relabel e) (b.relabel e)

lemma Formula.relabel_value (e : Cell ≃ Cell) (f : Formula Cell) :
    (f.relabel e).value = e ⁻¹' f.value := by
  induction f with
  | atom => rfl
  | join b l r li ri => simp only [Formula.relabel,Formula.value,li,ri]; cases b <;> rfl

lemma Formula.relabel_inputs (e : Cell ≃ Cell) (f : Formula Cell) :
    (f.relabel e).inputs = f.inputs.map (preimageEmbedding e) := by
  classical
  induction f with
  | atom s => rfl
  | join b l r li ri => simp [Formula.relabel,Formula.inputs,li,ri,Finset.map_union]

lemma Formula.relabel_once (e : Cell ≃ Cell) {f : Formula Cell} (h : f.Once) :
    (f.relabel e).Once := by
  induction f with
  | atom => trivial
  | join b l r li ri =>
    obtain ⟨a,bh,d⟩ := h
    exact ⟨li a,ri bh,by
      rw [Formula.relabel_inputs,Formula.relabel_inputs]
      exact (Finset.disjoint_map _).mpr d⟩

lemma preimage_row {m : GridMove} (mv : moveValid m) (w : ℕ) :
    gridEquiv m mv ⁻¹' rowWord w = rowWord (movedWord m.1 w) := by
  ext p
  change w.testBit (m.1 p.1).val=true ↔ (movedWord m.1 w).testBit p.1.val=true
  rw [movedWord,sectionWord_bit]

lemma preimage_col {m : GridMove} (mv : moveValid m) (w : ℕ) :
    gridEquiv m mv ⁻¹' colWord w = colWord (movedWord m.2 w) := by
  ext p
  change w.testBit (m.2 p.2).val=true ↔ (movedWord m.2 w).testBit p.2.val=true
  rw [movedWord,sectionWord_bit]

lemma basis_transported {m : GridMove} {mv : moveValid m} (r c : List ℕ)
    (rn : r.length=4) (cn : c.length=4) (j : Fin 8) :
    ∃ i : Fin 8, indexedStrip (movedFamily m.1 r) (movedFamily m.2 c) i =
      gridEquiv m mv ⁻¹' indexedStrip r c j := by
  by_cases side : j.val<4
  · have lt : j.val<r.length := rn.symm ▸ side
    have hm : r.getD j.val 0 ∈ r := by rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem lt
    simp only [indexedStrip,side,ite_true]
    rw [preimage_row mv]
    exact rowIndexed _ _ (by rw [transport_length,rn]) (transport_mem hm)
  · have lt : j.val-4<c.length := by rw [cn]; have := j.isLt; omega
    have hm : c.getD (j.val-4) 0 ∈ c := by rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem lt
    simp only [indexedStrip,side,ite_false]
    rw [preimage_col mv]
    exact colIndexed _ _ (by rw [transport_length,cn]) (transport_mem hm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma reduced_certificates
    (checked : ∀ r∈rowReps, ∀ c∈colCandidates,
      possible 2 (codeFor r c) 255 targetWord 1127064=false) :
    ¬ ∃ gs : List (Gate Cell), gs.length ≤ 7 ∧ target ∈ gs.foldl step oneSided := by
  classical
  rintro ⟨gs,size,made⟩
  obtain ⟨f,fv,once,fc,fraw⟩ := tight_formula target rContrast cContrast rowContra colContra gs size made
  have monotonic := f.respects
  rw [fv] at monotonic
  obtain ⟨config⟩ := normalization f.inputs fc fraw monotonic
  have row := inRows config.r config.rows
  have col := inCols config.c config.cols
  obtain ⟨m,hm,reached⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover_row_moves _ row)
  have row' := List.contains_iff_mem.mp reached
  have col' := List.contains_iff_mem.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cover_col_moves _ hm) _ col)
  let e := gridEquiv m (of_decide_eq_true (List.all_eq_true.mp all_moves _ hm))
  let f' := f.relabel e
  let r := movedFamily m.1 config.r
  let c := movedFamily m.2 config.c
  have size' : f'.inputs.card=8 := by rw [Formula.relabel_inputs,Finset.card_map,fc]
  have value' : f'.value=target := by
    rw [Formula.relabel_value,fv]
    ext p
    exact (of_decide_eq_true (List.all_eq_true.mp all_moves _ hm) : moveValid m).2.2 p
  have cover : based (indexedStrip r c) f' := by
    intro w hw
    rw [Formula.relabel_inputs] at hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨j,rfl⟩ := config.covered v hv
    exact basis_transported _ _ config.rowsLen config.colsLen j
  obtain ⟨inj,mask⟩ := checkedBasis _ f' size' cover
  have allowed := possible_sound 2 _ inj _ (encoded r c) f' targetWord 1127064
    cover (Formula.relabel_once e once) (targetFit f' value')
  rw [mask] at allowed
  exact Bool.noConfusion ((checked r row' c col').symm.trans allowed)

end PEqualNP.Outside.L_meta_61555_aux
namespace PEqualNP.Outside.L_meta_61555_aux

lemma codeFor_bound (r c : List ℕ) (p : Fin 25) : codeFor r c p < 256 := by
  have bd := (BitVec.ofBoolListLE (List.ofFn (digitOf r c p))).isLt
  simpa [codeFor] using bd

end PEqualNP.Outside.L_meta_61555_aux
namespace PEqualNP.Outside.L_meta_61555_aux

def fullMasks : ℕ := 2^256-1
def oneMask (j : Fin 8) : ℕ := ![((((((0xaaaaaaaaaaaaaaaa <<< 64) ||| 0xaaaaaaaaaaaaaaaa) <<< 64) ||| 0xaaaaaaaaaaaaaaaa) <<< 64) ||| 0xaaaaaaaaaaaaaaaa), ((((((0xcccccccccccccccc <<< 64) ||| 0xcccccccccccccccc) <<< 64) ||| 0xcccccccccccccccc) <<< 64) ||| 0xcccccccccccccccc), ((((((0xf0f0f0f0f0f0f0f0 <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0), ((((((0xff00ff00ff00ff00 <<< 64) ||| 0xff00ff00ff00ff00) <<< 64) ||| 0xff00ff00ff00ff00) <<< 64) ||| 0xff00ff00ff00ff00), ((((((0xffff0000ffff0000 <<< 64) ||| 0xffff0000ffff0000) <<< 64) ||| 0xffff0000ffff0000) <<< 64) ||| 0xffff0000ffff0000), ((((((0xffffffff00000000 <<< 64) ||| 0xffffffff00000000) <<< 64) ||| 0xffffffff00000000) <<< 64) ||| 0xffffffff00000000), ((((((0xffffffffffffffff <<< 64) ||| 0x0) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0x0), ((((((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0x0) <<< 64) ||| 0x0)] j

def splitMask (side : Bool) (d : ℕ) : ℕ :=
  (List.finRange 8).foldr (fun i w =>
    if d.testBit i.val then w &&& (if side then oneMask i else fullMasks ^^^ oneMask i) else w)
    fullMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma splitMask_bit : ∀ d a : Fin 256,
    (splitMask false d.val).testBit a.val = Nat.beq (d.val &&& a.val) 0 ∧
    (splitMask true d.val).testBit a.val = Nat.beq (d.val &&& (255 ^^^ a.val)) 0 := by
  decide +kernel

def differences (code : Codes) (p q : Fin 25) : ℕ := code p &&& (code q ^^^ 255)

lemma split_bit {code : Codes} (short : ∀ p, code p < 256) (side : Bool)
    {a : ℕ} (bd : a<256) (p q : Fin 25) :
    (splitMask side (differences code p q)).testBit a =
      projLE code (if side then 255 ^^^ a else a) p q := by
  have lt : differences code p q < 256 :=
    (Nat.and_le_left : differences code p q ≤ code p).trans_lt (short p)
  have f := splitMask_bit ⟨differences code p q,lt⟩ ⟨a,bd⟩
  cases side
  · exact f.1
  · exact f.2

def accumulate {X : Type} (w : X → ℕ) (xs : List X) : ℕ :=
  xs.foldr (fun q n => w q ||| n) 0

lemma accum_bit {X : Type} (w : X → ℕ) (xs : List X) (j : ℕ) :
    (accumulate w xs).testBit j = xs.any (fun q => (w q).testBit j) := by
  induction xs with
  | nil => simp [accumulate]
  | cons x xs ih =>
    simp only [accumulate,List.foldr_cons,Nat.testBit_or,List.any_cons]
    rw [show (List.foldr (fun q n => w q ||| n) 0 xs).testBit j = _ from ih]

def axisMask (code : Codes) (meet side : Bool) (want : ℕ) (p : Fin 25) : ℕ :=
  accumulate (fun q : Fin 25 =>
    if want.testBit q.val then splitMask side
      (if meet then differences code q p else differences code p q) else 0)
    (List.finRange 25)

lemma axis_bit {code : Codes} (short : ∀ p, code p < 256) (meet side : Bool)
    (want : ℕ) (p : Fin 25) {a : ℕ} (ha : a<256) :
    (axisMask code meet side want p).testBit a =
    (if meet then forcedUp else forcedDown) code (if side then 255 ^^^ a else a) want p := by
  unfold axisMask
  rw [accum_bit]
  cases meet <;> simp only [Bool.false_eq_true,ite_false,ite_true,forcedUp,forcedDown]
  all_goals
    apply congrArg (List.any (List.finRange 25))
    funext q
    by_cases h : want.testBit q.val = true
    · simp only [h,ite_true,Bool.true_and,split_bit short side ha]
    · have g : want.testBit q.val = false := Bool.eq_false_of_not_eq_true h
      simp [g]

def allBlocked (code : Codes) (meet : Bool) (yes no : ℕ) : ℕ :=
  let w := if meet then no else yes
  let v := if meet then yes else no
  accumulate (fun p : Fin 25 =>
    if w.testBit p.val then axisMask code meet false v p &&& axisMask code meet true v p else 0)
    (List.finRange 25)

lemma blocked_bit {code : Codes} (short : ∀ p, code p<256) (meet : Bool) (yes no : ℕ)
    {a : ℕ} (ha : a<256) :
    (allBlocked code meet yes no).testBit a =
    (if meet then meetBlocked else joinBlocked) code a (255 ^^^ a) yes no := by
  unfold allBlocked
  rw [accum_bit]
  cases meet <;> simp only [Bool.false_eq_true,ite_false,ite_true,joinBlocked,meetBlocked]
  all_goals
    apply congrArg (List.any (List.finRange 25))
    funext p
  · cases h : yes.testBit p.val <;>
      simp [h,Nat.testBit_and,axis_bit short _ _ _ _ ha,Bool.and_assoc]
  · cases h : no.testBit p.val <;>
      simp [h,Nat.testBit_and,axis_bit short _ _ _ _ ha,Bool.and_assoc]

def evaluateNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (k 0) (fun j _ => k j.succ) n

lemma evaluateNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : evaluateNat n k = k n := by
  cases n <;> rfl

def rootPossible (fuel : ℕ) (code : Codes) (yes no : ℕ) : Bool :=
  evaluateNat (allBlocked code false yes no) fun cutOr =>
  evaluateNat (allBlocked code true yes no) fun cutAnd =>
  (List.range 256).any fun a =>
    let b := 255 ^^^ a
    !Nat.beq a 0 && !Nat.beq b 0 && Nat.beq (a &&& 255) a &&
      ((!cutOr.testBit a &&
         possible fuel code a (yes &&& cells (forcedDown code b no)) no &&
         possible fuel code b (yes &&& cells (forcedDown code a no)) no) ||
       (!cutAnd.testBit a &&
         possible fuel code a yes (no &&& cells (forcedUp code b yes)) &&
         possible fuel code b yes (no &&& cells (forcedUp code a yes))))

lemma root_eq (fuel : ℕ) {code : Codes} (short : ∀ p, code p<256) (yes no : ℕ) :
    possible (fuel+1) code 255 yes no = rootPossible fuel code yes no := by
  simp only [possible,show singletonMask 255=false from rfl,Bool.false_or,rootPossible,evaluateNat_eq]
  have congrAny (L : List ℕ) (f g : ℕ → Bool)
      (eq : ∀ a∈L, f a=g a) : L.any f=L.any g := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨a,ha,h⟩=>⟨a,ha,(eq a ha) ▸ h⟩,fun ⟨a,ha,h⟩=>⟨a,ha,(eq a ha).symm ▸ h⟩⟩
  apply congrAny
  intro a ha
  have lim := List.mem_range.mp ha
  simp only [blocked_bit short false _ _ lim,blocked_bit short true _ _ lim,
    ite_false,ite_true,Bool.false_eq_true]

end PEqualNP.Outside.L_meta_61555_aux

namespace PEqualNP.Outside.L_meta_61555_aux

def routeExcluded (r : List Nat) : Bool :=
  colCandidates.all (fun c => !rootPossible 1 (codeFor r c) targetWord 1127064)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejectRow0 : routeExcluded [3, 12, 21, 26]=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejectRow1 : routeExcluded [3, 13, 22, 24]=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejectRow2 : routeExcluded [7, 9, 18, 28]=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejectRow3 : routeExcluded [9, 14, 18, 21]=true := by decide +kernel

lemma noRoot : rowReps.all routeExcluded = true := by
  simp only [rowReps,List.all_cons,List.all_nil,rejectRow0, rejectRow1, rejectRow2, rejectRow3,Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exact_checks : ∀ r∈rowReps, ∀ c∈colCandidates,
    possible 2 (codeFor r c) 255 targetWord 1127064=false := by
  intro r hr c hc
  have done := List.all_eq_true.mp (List.all_eq_true.mp noRoot r hr) c hc
  change (!rootPossible 1 (codeFor r c) targetWord 1127064)=true at done
  rw [root_eq 1 (codeFor_bound r c)]
  simpa only [Bool.not_eq_true'] using done

end PEqualNP.Outside.L_meta_61555_aux

open PEqualNP.Outside.L_meta_61555_aux in
theorem PEqualNP.Outside.L_meta_61555 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 32427367 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  exact reduced_certificates exact_checks
