import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_61449_aux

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

lemma bounded_inputs {X : Type} (raw : Stock X) (gs : List (Gate X)) :
    ∀ Q : Finset (Set X), (∀ z ∈ Q, z ∈ gs.foldl step raw) →
    ∃ R : Finset (Set X), R.card ≤ Q.card+gs.length ∧ (∀ z ∈ R, z ∈ raw) ∧
      (∀ z ∈ Q, Preserves R z) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro Q hQ
    exact ⟨Q,by simp,hQ,fun _ hz => preserves_atom hz⟩
  | append_singleton gs g ih =>
    intro Q hQ
    have hQ' : ∀ z ∈ Q, z ∈ step (gs.foldl step raw) g := by
      intro z hz
      simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using hQ z hz
    by_cases earlier : ∀ z ∈ Q, z∈gs.foldl step raw
    · obtain ⟨R,c,sound,agree⟩ := ih Q earlier
      exact ⟨R,by simp only [List.length_append,List.length_singleton]; omega,sound,agree⟩
    · push_neg at earlier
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
      obtain ⟨R,c,sound,agree⟩ := ih Q' avail
      have smaller : Q'.card ≤ Q.card+1 := by
        have hp : 0<Q.card := card_pos.mpr ⟨_,gateMem⟩
        calc
          Q'.card ≤ (insert g.2.1 (Q.erase (binary g))).card + 1 := card_insert_le _ _
          _ ≤ (Q.erase (binary g)).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
          _ = Q.card + 1 := by rw [card_erase_of_mem gateMem]; omega
      refine ⟨R,by simp only [List.length_append,List.length_singleton]; omega,sound,?_⟩
      intro w hw
      by_cases e : w=binary g
      · subst w
        exact preserves_gate (agree _ (mem_insert_self _ _))
          (agree _ (mem_insert_of_mem (mem_insert_self _ _)))
      · exact agree _ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨e,hw⟩)))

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

lemma exceedsSix (t : Nat) (r c : Fin 4 → Fin 5)
    (hr : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5,
      t.testBit (5*(r i).val+k.val)=true ∧ t.testBit (5*(r j).val+k.val)=false)
    (hc : ∀ i j : Fin 4, i≠j → ∃ k : Fin 5,
      t.testBit (5*k.val+(c i).val)=true ∧ t.testBit (5*k.val+(c j).val)=false) :
    ¬ ∃ gs : List (Gate Cell), gs.length≤6 ∧ table t ∈ gs.foldl step oneSided := by
  classical
  rintro ⟨gs,len,mem⟩
  obtain ⟨R,k,side,keep⟩ := bounded_inputs oneSided gs {table t}
    (fun z hz => by simpa [mem_singleton.mp hz] using mem)
  have avoid_not_true : ∀ b : Bool, b=false → ¬ b=true := by decide
  have lower := eight R (table t) r c side (keep _ (mem_singleton_self _))
    (fun i j h => by obtain ⟨x,a,b⟩ := hr i j h; exact ⟨x,a,avoid_not_true _ b⟩)
    (fun i j h => by obtain ⟨x,a,b⟩ := hc i j h; exact ⟨x,a,avoid_not_true _ b⟩)
  simp only [card_singleton] at k
  omega

end PEqualNP.Outside.L_meta_61449_aux
namespace PEqualNP.Outside.L_meta_61449_aux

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

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

open Finset

def targetWord : Nat := 31041729
def target : Set Cell := table targetWord

def rContrast : Fin 4 → Fin 5 := ![1,2,3,4]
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

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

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

def required (column : Bool) : List (Fin 5 × Fin 5) :=
  if column then [(0,1), (0,2), (0,3), (0,4), (1,0), (1,2), (1,3), (1,4), (2,0), (2,1), (2,3), (2,4), (3,0), (3,1), (3,2), (3,4), (4,1), (4,2), (4,3)] else [(0,1), (0,2), (1,0), (1,2), (1,3), (1,4), (2,0), (2,1), (2,3), (2,4), (3,0), (3,1), (3,2), (3,4), (4,0), (4,1), (4,2), (4,3)]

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

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

def rowCandidates : List (List Nat) :=
  [[2, 12, 20, 25], [2, 12, 22, 25], [2, 14, 20, 25], [3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 14, 20, 25], [3, 14, 21, 24], [4, 10, 18, 25], [4, 10, 22, 25], [4, 14, 18, 25], [5, 10, 19, 28], [5, 10, 22, 25], [5, 11, 18, 28], [5, 11, 22, 24], [5, 14, 18, 25], [5, 14, 19, 24], [6, 9, 18, 28], [6, 9, 19, 28], [6, 9, 20, 26], [6, 9, 21, 26], [6, 10, 17, 28], [6, 10, 20, 25], [6, 11, 17, 28], [6, 11, 21, 24], [6, 12, 17, 26], [6, 12, 18, 25], [6, 13, 17, 26], [6, 13, 19, 24], [7, 9, 18, 28], [7, 9, 20, 26], [7, 10, 17, 28], [7, 10, 20, 25], [7, 12, 17, 26], [7, 12, 18, 25], [9, 14, 18, 20], [9, 14, 18, 21], [9, 14, 19, 20], [10, 12, 17, 22], [10, 12, 22, 25], [10, 13, 17, 22], [10, 13, 19, 20], [10, 13, 22, 25], [11, 12, 17, 22], [11, 12, 18, 21], [11, 12, 22, 25], [11, 13, 22, 24], [14, 18, 20, 25], [14, 18, 21, 25], [14, 19, 20, 25], [14, 19, 21, 24], [14, 22, 27, 29]]

def colCandidates : List (List Nat) :=
  [[3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 14, 20, 25], [3, 14, 21, 24], [3, 14, 21, 25], [5, 10, 19, 28], [5, 10, 22, 25], [5, 11, 18, 28], [5, 11, 22, 24], [5, 14, 18, 25], [5, 14, 19, 24], [5, 14, 19, 25], [6, 9, 19, 28], [6, 9, 21, 26], [6, 10, 13, 17], [6, 11, 12, 17], [6, 11, 17, 28], [6, 11, 21, 24], [6, 13, 17, 26], [6, 13, 19, 24], [7, 9, 18, 28], [7, 9, 20, 26], [7, 10, 12, 17], [7, 10, 17, 28], [7, 10, 20, 25], [7, 12, 17, 26], [7, 12, 18, 25], [9, 14, 18, 21], [9, 14, 19, 20], [9, 14, 19, 21], [10, 13, 17, 22], [10, 13, 19, 20], [11, 12, 17, 22], [11, 12, 18, 21]]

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

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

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

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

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

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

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

lemma targetFit (f : Formula Cell) (eq : f.value=target) : Fits f targetWord 2512702 := by
  constructor
  · intro p h
    rw [eq,targetAt]
    exact h
  · intro p h
    rw [eq,targetAt]
    have no : ∀ i : Fin 25, (2512702:ℕ).testBit i.val=true → targetWord.testBit i.val=false := by
      decide +kernel
    rw [no p h]
    decide

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

abbrev EncodedFamily := List Nat × List Nat

def profileValid (row : EncodedFamily) : Prop :=
  (∀ i : Fin 5, row.2.getD i.val 0 < 16) ∧
    ∀ (i : Fin 5) (j : Fin 4), (row.2.getD i.val 0).testBit j.val =
      (row.1.getD j.val 0).testBit i.val

instance (row : EncodedFamily) : Decidable (profileValid row) := by
  unfold profileValid
  infer_instance

def byteFrom (r c : EncodedFamily) : Codes :=
  fun p => r.2.getD (cellOf p).1.val 0 + 16*c.2.getD (cellOf p).2.val 0

lemma nibble (a b : Fin 16) (j : Fin 8) :
    (a.val+16*b.val).testBit j.val =
      if j.val<4 then a.val.testBit j.val else b.val.testBit (j.val-4) := by
  revert a b j
  decide +kernel

lemma encodedFrom (r c : EncodedFamily) (hr : profileValid r) (hc : profileValid c) :
    encodes (indexedStrip r.1 c.1) (byteFrom r c) := by
  intro p j
  let q := cellOf p
  have hw := nibble ⟨r.2.getD q.1.val 0,hr.1 q.1⟩ ⟨c.2.getD q.2.val 0,hc.1 q.2⟩ j
  change (r.2.getD q.1.val 0+16*c.2.getD q.2.val 0).testBit j.val=true ↔ _
  rw [hw]
  by_cases side : j.val<4
  · have step := hr.2 q.1 (⟨j.val,side⟩ : Fin 4)
    simpa only [side,ite_true,indexedStrip,rowWord,Set.mem_setOf_eq] using
      (show (r.2.getD q.1.val 0).testBit j.val = true ↔
        (r.1.getD j.val 0).testBit q.1.val = true from congrArg (· = true) step ▸ Iff.rfl)
  · let k : Fin 4 := ⟨j.val-4,by have := j.isLt;omega⟩
    have step := hc.2 q.2 k
    simpa only [side,ite_false,indexedStrip,colWord,Set.mem_setOf_eq] using
      (show (c.2.getD q.2.val 0).testBit k.val = true ↔
        (c.1.getD k.val 0).testBit q.2.val = true from congrArg (· = true) step ▸ Iff.rfl)

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

def rowsByte : List EncodedFamily :=
  [([2, 12, 20, 25], [8, 1, 6, 10, 12]),
  ([2, 12, 22, 25], [8, 5, 6, 10, 12]),
  ([2, 14, 20, 25], [8, 3, 6, 10, 12]),
  ([3, 12, 21, 26], [5, 9, 6, 10, 12]),
  ([3, 12, 22, 25], [9, 5, 6, 10, 12]),
  ([3, 13, 20, 26], [3, 9, 6, 10, 12]),
  ([3, 13, 22, 24], [3, 5, 6, 10, 12]),
  ([3, 14, 20, 25], [9, 3, 6, 10, 12]),
  ([3, 14, 21, 24], [5, 3, 6, 10, 12]),
  ([4, 10, 18, 25], [8, 6, 1, 10, 12]),
  ([4, 10, 22, 25], [8, 6, 5, 10, 12]),
  ([4, 14, 18, 25], [8, 6, 3, 10, 12]),
  ([5, 10, 19, 28], [5, 6, 9, 10, 12]),
  ([5, 10, 22, 25], [9, 6, 5, 10, 12]),
  ([5, 11, 18, 28], [3, 6, 9, 10, 12]),
  ([5, 11, 22, 24], [3, 6, 5, 10, 12]),
  ([5, 14, 18, 25], [9, 6, 3, 10, 12]),
  ([5, 14, 19, 24], [5, 6, 3, 10, 12]),
  ([6, 9, 18, 28], [2, 5, 9, 10, 12]),
  ([6, 9, 19, 28], [6, 5, 9, 10, 12]),
  ([6, 9, 20, 26], [2, 9, 5, 10, 12]),
  ([6, 9, 21, 26], [6, 9, 5, 10, 12]),
  ([6, 10, 17, 28], [4, 3, 9, 10, 12]),
  ([6, 10, 20, 25], [8, 3, 5, 10, 12]),
  ([6, 11, 17, 28], [6, 3, 9, 10, 12]),
  ([6, 11, 21, 24], [6, 3, 5, 10, 12]),
  ([6, 12, 17, 26], [4, 9, 3, 10, 12]),
  ([6, 12, 18, 25], [8, 5, 3, 10, 12]),
  ([6, 13, 17, 26], [6, 9, 3, 10, 12]),
  ([6, 13, 19, 24], [6, 5, 3, 10, 12]),
  ([7, 9, 18, 28], [3, 5, 9, 10, 12]),
  ([7, 9, 20, 26], [3, 9, 5, 10, 12]),
  ([7, 10, 17, 28], [5, 3, 9, 10, 12]),
  ([7, 10, 20, 25], [9, 3, 5, 10, 12]),
  ([7, 12, 17, 26], [5, 9, 3, 10, 12]),
  ([7, 12, 18, 25], [9, 5, 3, 10, 12]),
  ([9, 14, 18, 20], [1, 6, 10, 3, 12]),
  ([9, 14, 18, 21], [9, 6, 10, 3, 12]),
  ([9, 14, 19, 20], [5, 6, 10, 3, 12]),
  ([10, 12, 17, 22], [4, 9, 10, 3, 12]),
  ([10, 12, 22, 25], [8, 5, 6, 11, 12]),
  ([10, 13, 17, 22], [6, 9, 10, 3, 12]),
  ([10, 13, 19, 20], [6, 5, 10, 3, 12]),
  ([10, 13, 22, 25], [10, 5, 6, 11, 12]),
  ([11, 12, 17, 22], [5, 9, 10, 3, 12]),
  ([11, 12, 18, 21], [9, 5, 10, 3, 12]),
  ([11, 12, 22, 25], [9, 5, 6, 11, 12]),
  ([11, 13, 22, 24], [3, 5, 6, 11, 12]),
  ([14, 18, 20, 25], [8, 3, 5, 9, 14]),
  ([14, 18, 21, 25], [12, 3, 5, 9, 14]),
  ([14, 19, 20, 25], [10, 3, 5, 9, 14]),
  ([14, 19, 21, 24], [6, 3, 5, 9, 14]),
  ([14, 22, 27, 29], [12, 7, 11, 13, 14])]

def colsByte : List EncodedFamily :=
  [([3, 12, 21, 26], [5, 9, 6, 10, 12]),
  ([3, 12, 22, 25], [9, 5, 6, 10, 12]),
  ([3, 13, 20, 26], [3, 9, 6, 10, 12]),
  ([3, 13, 22, 24], [3, 5, 6, 10, 12]),
  ([3, 14, 20, 25], [9, 3, 6, 10, 12]),
  ([3, 14, 21, 24], [5, 3, 6, 10, 12]),
  ([3, 14, 21, 25], [13, 3, 6, 10, 12]),
  ([5, 10, 19, 28], [5, 6, 9, 10, 12]),
  ([5, 10, 22, 25], [9, 6, 5, 10, 12]),
  ([5, 11, 18, 28], [3, 6, 9, 10, 12]),
  ([5, 11, 22, 24], [3, 6, 5, 10, 12]),
  ([5, 14, 18, 25], [9, 6, 3, 10, 12]),
  ([5, 14, 19, 24], [5, 6, 3, 10, 12]),
  ([5, 14, 19, 25], [13, 6, 3, 10, 12]),
  ([6, 9, 19, 28], [6, 5, 9, 10, 12]),
  ([6, 9, 21, 26], [6, 9, 5, 10, 12]),
  ([6, 10, 13, 17], [12, 3, 5, 6, 8]),
  ([6, 11, 12, 17], [10, 3, 5, 6, 8]),
  ([6, 11, 17, 28], [6, 3, 9, 10, 12]),
  ([6, 11, 21, 24], [6, 3, 5, 10, 12]),
  ([6, 13, 17, 26], [6, 9, 3, 10, 12]),
  ([6, 13, 19, 24], [6, 5, 3, 10, 12]),
  ([7, 9, 18, 28], [3, 5, 9, 10, 12]),
  ([7, 9, 20, 26], [3, 9, 5, 10, 12]),
  ([7, 10, 12, 17], [9, 3, 5, 6, 8]),
  ([7, 10, 17, 28], [5, 3, 9, 10, 12]),
  ([7, 10, 20, 25], [9, 3, 5, 10, 12]),
  ([7, 12, 17, 26], [5, 9, 3, 10, 12]),
  ([7, 12, 18, 25], [9, 5, 3, 10, 12]),
  ([9, 14, 18, 21], [9, 6, 10, 3, 12]),
  ([9, 14, 19, 20], [5, 6, 10, 3, 12]),
  ([9, 14, 19, 21], [13, 6, 10, 3, 12]),
  ([10, 13, 17, 22], [6, 9, 10, 3, 12]),
  ([10, 13, 19, 20], [6, 5, 10, 3, 12]),
  ([11, 12, 17, 22], [5, 9, 10, 3, 12]),
  ([11, 12, 18, 21], [9, 5, 10, 3, 12])]

lemma row_fst : rowsByte.map Prod.fst = rowCandidates := by decide +kernel
lemma col_fst : colsByte.map Prod.fst = colCandidates := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma row_codes : ∀ E ∈ rowsByte, profileValid E := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma col_codes : ∀ E ∈ colsByte, profileValid E := by decide +kernel

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

open Finset

abbrev GridMove := (Fin 5 → Fin 5) × (Fin 5 → Fin 5)

def moves : List GridMove := [(![0,1,2,3,4],![0,1,2,3,4]), (![0,2,1,3,4],![0,1,3,2,4])]
def rowReps : List (List ℕ) := [[2, 12, 20, 25], [2, 12, 22, 25], [2, 14, 20, 25], [3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 14, 20, 25], [3, 14, 21, 24], [6, 9, 18, 28], [6, 9, 19, 28], [6, 10, 17, 28], [6, 10, 20, 25], [6, 11, 17, 28], [6, 11, 21, 24], [7, 9, 18, 28], [7, 10, 17, 28], [7, 10, 20, 25], [9, 14, 18, 20], [9, 14, 18, 21], [10, 12, 17, 22], [10, 12, 22, 25], [10, 13, 17, 22], [10, 13, 19, 20], [10, 13, 22, 25], [11, 13, 22, 24], [14, 18, 20, 25], [14, 18, 21, 25], [14, 19, 21, 24], [14, 22, 27, 29]]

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
  (List.mem_insertionSort _).mpr (List.mem_map.mpr ⟨w,h,rfl⟩)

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
      ∃ code : Codes, encodes (indexedStrip r c) code ∧
        possible 3 code 255 targetWord 2512702=false) :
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
  obtain ⟨code,coding,exclusion⟩ := checked r row' c col'
  have allowed := possible_sound 3 _ inj code coding f' targetWord 2512702
    cover (Formula.relabel_once e once) (targetFit f' value')
  rw [mask] at allowed
  exact Bool.noConfusion (exclusion.symm.trans allowed)

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

def fullMasks : ℕ := 2^256-1
def oneMask (j : Fin 8) : ℕ := ![((((((0xaaaaaaaaaaaaaaaa <<< 64) ||| 0xaaaaaaaaaaaaaaaa) <<< 64) ||| 0xaaaaaaaaaaaaaaaa) <<< 64) ||| 0xaaaaaaaaaaaaaaaa), ((((((0xcccccccccccccccc <<< 64) ||| 0xcccccccccccccccc) <<< 64) ||| 0xcccccccccccccccc) <<< 64) ||| 0xcccccccccccccccc), ((((((0xf0f0f0f0f0f0f0f0 <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0), ((((((0xff00ff00ff00ff00 <<< 64) ||| 0xff00ff00ff00ff00) <<< 64) ||| 0xff00ff00ff00ff00) <<< 64) ||| 0xff00ff00ff00ff00), ((((((0xffff0000ffff0000 <<< 64) ||| 0xffff0000ffff0000) <<< 64) ||| 0xffff0000ffff0000) <<< 64) ||| 0xffff0000ffff0000), ((((((0xffffffff00000000 <<< 64) ||| 0xffffffff00000000) <<< 64) ||| 0xffffffff00000000) <<< 64) ||| 0xffffffff00000000), ((((((0xffffffffffffffff <<< 64) ||| 0x0) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0x0), ((((((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0x0) <<< 64) ||| 0x0)] j

def splitMask (side : Bool) (d : ℕ) : ℕ :=
  (List.finRange 8).foldr (fun i w =>
    if d.testBit i.val then w &&& (if side then oneMask i else fullMasks ^^^ oneMask i) else w)
    fullMasks

lemma oneMask_bit : ∀ (i : Fin 8) (a : Fin 256),
    (oneMask i).testBit a.val = a.val.testBit i.val := by decide +kernel

lemma fullMasks_bit : ∀ a : Fin 256, fullMasks.testBit a.val = true := by decide +kernel

lemma byte_bit : ∀ i : Fin 8, (255 : ℕ).testBit i.val = true := by decide +kernel

lemma and_mask_zero (d m : ℕ) (short : d<256) :
    (List.finRange 8).all (fun i => !(d.testBit i.val && m.testBit i.val)) =
      Nat.beq (d &&& m) 0 := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro allBits
    have h : d &&& m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and,Nat.zero_testBit]
      by_cases shortBit : j<8
      · let i : Fin 8 := ⟨j,shortBit⟩
        have bit := List.all_eq_true.mp allBits i (List.mem_finRange _)
        simpa only [Bool.not_eq_true'] using bit
      · have hb : d.testBit j = false := Nat.testBit_lt_two_pow
          (short.trans_le (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 8≤j)))
        simp [hb]
    simp [h]
  · intro zero
    apply List.all_eq_true.mpr
    intro i _
    have h := congrArg (fun n : ℕ => n.testBit i.val) (Nat.eq_of_beq_eq_true zero)
    simpa only [Nat.testBit_and,Nat.zero_testBit,Bool.not_eq_true'] using h

lemma splitMask_fold (side : Bool) (d : ℕ) (a : Fin 256) :
    (splitMask side d).testBit a.val = (List.finRange 8).all
      (fun i => !(d.testBit i.val && (if side then 255 ^^^ a.val else a.val).testBit i.val)) := by
  unfold splitMask
  generalize List.finRange 8 = l
  induction l with
  | nil => exact fullMasks_bit a
  | cons i rest ih =>
    cases hb : d.testBit i.val <;> cases side <;>
      simp [hb,Nat.testBit_and,Nat.testBit_xor,oneMask_bit,fullMasks_bit,byte_bit,Bool.and_comm] at ih ⊢ <;> rw [ih]

lemma splitMask_bit : ∀ d a : Fin 256,
    (splitMask false d.val).testBit a.val = Nat.beq (d.val &&& a.val) 0 ∧
    (splitMask true d.val).testBit a.val = Nat.beq (d.val &&& (255 ^^^ a.val)) 0 := by
  intro d a
  exact ⟨(splitMask_fold false d.val a).trans (and_mask_zero _ _ d.isLt),
    (splitMask_fold true d.val a).trans (and_mask_zero _ _ d.isLt)⟩

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

def lowerTable (side : Bool) : ℕ := if side then 0x8000c000a000f0008800cc00aa00ff008080c0c0a0a0f0f08888ccccaaaaffff else 0x100030005000f00110033005500ff0101030305050f0f111133335555ffff
def upperTable (side : Bool) : ℕ := if side then 0xffff000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffff000000000000ffff00000000000000000000000000000000000000000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ffff0000ffff00000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0xffff00000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000ffff000000000000ffff0000000000000000000000000000000000000000ffffffff00000000ffffffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000ffff0000000000000000000000000000ffff000000000000000000000000ffffffff000000000000000000000000ffffffff00000000000000000000ffff0000ffff00000000000000000000ffff0000ffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def fastSplitMask (side : Bool) (d : ℕ) : ℕ :=
  let low := (lowerTable side >>> (16*(d &&& 15))) &&& 65535
  let repeatedByte := 0x1000100010001000100010001000100010001000100010001000100010001
  let high := (upperTable side >>> (256*(d >>> 4))) &&& fullMasks
  (low*repeatedByte) &&& high

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fastSplit_eq : ∀ (d : Fin 256) (side : Bool),
    fastSplitMask side d.val = splitMask side d.val := by decide +kernel

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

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

def evaluateNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (k 0) (fun j _ => k j.succ) n

lemma evaluateNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : evaluateNat n k = k n := by
  cases n <;> rfl

lemma fast_split_bit {code : Codes} (short : ∀ p, code p < 256) (side : Bool)
    {a : ℕ} (bd : a<256) (p q : Fin 25) :
    (fastSplitMask side (differences code p q)).testBit a =
      projLE code (if side then 255 ^^^ a else a) p q := by
  have lt : differences code p q < 256 := by
    unfold differences
    exact Nat.and_le_left.trans_lt (short p)
  rw [fastSplit_eq ⟨differences code p q,lt⟩ side]
  exact split_bit short side bd p q

def witnessCell (offset : ℕ) (entry : ℕ) : Fin 25 :=
  Fin.ofNat 25 (entry / offset % 32)

def witnessMask (code : Codes) (meet : Bool) (yes no : ℕ) (entry : ℕ) : ℕ :=
  let p := witnessCell 1024 entry
  let q := witnessCell 32 entry
  let r := witnessCell 1 entry
  let outer := if meet then no else yes
  let inner := if meet then yes else no
  if outer.testBit p.val && inner.testBit q.val && inner.testBit r.val then
    fastSplitMask false (if meet then differences code q p else differences code p q) &&&
    fastSplitMask true (if meet then differences code r p else differences code p r)
  else 0

def certified (code : Codes) (meet : Bool) (yes no : ℕ) (entries : List ℕ) : ℕ :=
  accumulate (witnessMask code meet yes no) entries

lemma witness_sound {code : Codes} (short : ∀ p, code p<256) (meet : Bool)
    (yes no entry : ℕ) {a : ℕ} (ha : a<256)
    (h : (witnessMask code meet yes no entry).testBit a = true) :
    (if meet then meetBlocked else joinBlocked) code a (255 ^^^ a) yes no = true := by
  let p := witnessCell 1024 entry
  let q := witnessCell 32 entry
  let r := witnessCell 1 entry
  cases meet
  · change (if yes.testBit p.val && no.testBit q.val && no.testBit r.val then _ else 0).testBit a = true at h
    split at h
    next bits =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at bits
      simp only [Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,
        fast_split_bit short false ha,fast_split_bit short true ha] at h ⊢
      rw [Bool.and_eq_true] at h
      unfold joinBlocked forcedDown
      exact List.any_eq_true.mpr ⟨p,List.mem_finRange _,by
        simp only [bits.1.1,Bool.true_and,Bool.and_eq_true]
        exact ⟨List.any_eq_true.mpr ⟨q,List.mem_finRange _,by simp only [bits.1.2,Bool.true_and]; exact h.1⟩,
          List.any_eq_true.mpr ⟨r,List.mem_finRange _,by simp only [bits.2,Bool.true_and]; exact h.2⟩⟩⟩
    next => simp at h
  · change (if no.testBit p.val && yes.testBit q.val && yes.testBit r.val then _ else 0).testBit a = true at h
    split at h
    next bits =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at bits
      simp only [Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,
        fast_split_bit short false ha,fast_split_bit short true ha] at h ⊢
      rw [Bool.and_eq_true] at h
      unfold meetBlocked forcedUp
      exact List.any_eq_true.mpr ⟨p,List.mem_finRange _,by
        simp only [bits.1.1,Bool.true_and,Bool.and_eq_true]
        exact ⟨List.any_eq_true.mpr ⟨q,List.mem_finRange _,by simp only [bits.1.2,Bool.true_and]; exact h.1⟩,
          List.any_eq_true.mpr ⟨r,List.mem_finRange _,by simp only [bits.2,Bool.true_and]; exact h.2⟩⟩⟩
    next => simp at h

lemma certified_sound {code : Codes} (short : ∀ p, code p<256) (meet : Bool)
    (yes no : ℕ) (entries : List ℕ) {a : ℕ} (ha : a<256)
    (h : (certified code meet yes no entries).testBit a = true) :
    (if meet then meetBlocked else joinBlocked) code a (255 ^^^ a) yes no = true := by
  rw [certified,accum_bit] at h
  obtain ⟨entry,_,he⟩ := List.any_eq_true.mp h
  exact witness_sound short meet yes no entry ha he

def validSplits : ℕ := 2^255-2

def coversAll (cut : ℕ) : Bool := Nat.beq (cut &&& validSplits) validSplits

lemma covers_bit {cut a : ℕ} (all : coversAll cut = true) (range : a<256)
    (nonzero : a≠0) (nonfull : a≠255) : cut.testBit a = true := by
  have bit : ∀ i : Fin 256, i.val ≠ 0 → i.val ≠ 255 → validSplits.testBit i.val = true := by
    decide +kernel
  have ha := bit ⟨a,range⟩ nonzero nonfull
  unfold coversAll at all
  have h := congrArg (fun n : ℕ => n.testBit a) (beq_iff_eq.mp all)
  simpa only [Nat.testBit_and,ha,Bool.and_true] using h

def candidateSplits (fuel : ℕ) (code : Codes) (yes no cutOr cutAnd : ℕ) : Bool :=
  if coversAll cutOr && coversAll cutAnd then false else
    (List.range 256).any fun a =>
      let b := 255 ^^^ a
      !Nat.beq a 0 && !Nat.beq b 0 && Nat.beq (a &&& 255) a &&
        ((!cutOr.testBit a &&
          possible fuel code a (yes &&& cells (forcedDown code b no)) no &&
          possible fuel code b (yes &&& cells (forcedDown code a no)) no) ||
         (!cutAnd.testBit a &&
          possible fuel code a yes (no &&& cells (forcedUp code b yes)) &&
          possible fuel code b yes (no &&& cells (forcedUp code a yes))))

def sparsePossible (fuel : ℕ) (code : Codes) (yes no : ℕ) (joins meets : List ℕ) : Bool :=
  evaluateNat (certified code false yes no joins) fun cutOr =>
  evaluateNat (certified code true yes no meets) fun cutAnd =>
  candidateSplits fuel code yes no cutOr cutAnd

lemma candidate_sound (fuel : ℕ) {code : Codes} (yes no cutOr cutAnd : ℕ)
    (joinGood : ∀ a<256, cutOr.testBit a = true → joinBlocked code a (255 ^^^ a) yes no = true)
    (meetGood : ∀ a<256, cutAnd.testBit a = true → meetBlocked code a (255 ^^^ a) yes no = true)
    (pass : possible (fuel+1) code 255 yes no = true) :
    candidateSplits fuel code yes no cutOr cutAnd = true := by
  simp only [possible,show singletonMask 255=false from rfl,Bool.false_or] at pass
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp pass
  have lim := List.mem_range.mp ha
  let b := 255 ^^^ a
  change (!Nat.beq a 0 && !Nat.beq b 0 && Nat.beq (a &&& 255) a && _) = true at h
  rw [Bool.and_eq_true] at h
  have shape := h.1
  have ha0 : a ≠ 0 := by
    intro e
    subst a
    simp at shape
  have ha255 : a ≠ 255 := by
    intro e
    subst a
    simp [b] at shape
  have allowed :
      (!Nat.beq a 0 && !Nat.beq b 0 && Nat.beq (a &&& 255) a &&
        ((!cutOr.testBit a &&
          possible fuel code a (yes &&& cells (forcedDown code b no)) no &&
          possible fuel code b (yes &&& cells (forcedDown code a no)) no) ||
         (!cutAnd.testBit a &&
          possible fuel code a yes (no &&& cells (forcedUp code b yes)) &&
          possible fuel code b yes (no &&& cells (forcedUp code a yes))))) = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨shape,?_⟩
    rcases (Iff.of_eq (Bool.or_eq_true _ _)).mp h.2 with join | meet
    · have jp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp join).1).1
      have zero : cutOr.testBit a = false := Bool.eq_false_of_not_eq_true fun hb => by
        simpa [b,joinGood a lim hb] using jp
      apply (Iff.of_eq (Bool.or_eq_true _ _)).mpr
      left
      simpa only [zero,Bool.not_false,Bool.true_and] using
        (show (possible fuel code a (yes &&& cells (forcedDown code b no)) no &&
          possible fuel code b (yes &&& cells (forcedDown code a no)) no) = true from
            Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp join).1).2,
              (Bool.and_eq_true_iff.mp join).2⟩)
    · have mp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp meet).1).1
      have zero : cutAnd.testBit a = false := Bool.eq_false_of_not_eq_true fun hb => by
        simpa [b,meetGood a lim hb] using mp
      apply (Iff.of_eq (Bool.or_eq_true _ _)).mpr
      right
      simpa only [zero,Bool.not_false,Bool.true_and] using
        (show (possible fuel code a yes (no &&& cells (forcedUp code b yes)) &&
          possible fuel code b yes (no &&& cells (forcedUp code a yes))) = true from
            Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp meet).1).2,
              (Bool.and_eq_true_iff.mp meet).2⟩)
  unfold candidateSplits
  split
  next both =>
    obtain ⟨jo,me⟩ := Bool.and_eq_true_iff.mp both
    have first := covers_bit jo lim ha0 ha255
    have second := covers_bit me lim ha0 ha255
    simp [first,second] at allowed
  next => exact List.any_eq_true.mpr ⟨a,ha,allowed⟩

lemma sparse_safe (fuel : ℕ) {code : Codes} (short : ∀ p, code p<256)
    (yes no : ℕ) (joins meets : List ℕ)
    (h : sparsePossible fuel code yes no joins meets = false) :
    possible (fuel+1) code 255 yes no = false := by
  simp only [sparsePossible,evaluateNat_eq] at h
  apply Bool.eq_false_of_not_eq_true
  intro pass
  have safe := candidate_sound fuel yes no _ _
    (fun _ lim mark => certified_sound short false yes no joins lim mark)
    (fun _ lim mark => certified_sound short true yes no meets lim mark) pass
  rw [h] at safe
  contradiction

end PEqualNP.Outside.L_meta_61449_aux

namespace PEqualNP.Outside.L_meta_61449_aux

lemma byte_short (r c : EncodedFamily) (hr : profileValid r) (hc : profileValid c)
    (p : Fin 25) : byteFrom r c p < 256 := by
  unfold byteFrom
  have rLt := hr.1 (cellOf p).1
  have cLt := hc.1 (cellOf p).2
  omega

abbrev Certificate := ℕ × ℕ

def decodeWitnesses (data : ℕ) : List ℕ :=
  (List.range (data &&& 15)).map fun i => (data >>> (4+15*i)) &&& 32767

def testRow (r : EncodedFamily) (entries : List Certificate) : Bool :=
  Nat.beq entries.length colsByte.length && (colsByte.zip entries).all fun entry =>
    !(sparsePossible 2 (byteFrom r entry.1) targetWord 2512702
      (decodeWitnesses entry.2.1) (decodeWitnesses entry.2.2))

lemma testRow_sound (r : EncodedFamily) (hr : r ∈ rowsByte) (entries : List Certificate)
    (pass : testRow r entries = true) (c : EncodedFamily) (hc : c ∈ colsByte) :
    possible 3 (byteFrom r c) 255 targetWord 2512702 = false := by
  unfold testRow at pass
  obtain ⟨len,tests⟩ := Bool.and_eq_true_iff.mp pass
  have same : colsByte.length = entries.length := (Nat.eq_of_beq_eq_true len).symm
  have f : (colsByte.zip entries).map Prod.fst = colsByte := List.map_fst_zip same.le
  have hcMap : c ∈ (colsByte.zip entries).map Prod.fst := f.symm ▸ hc
  obtain ⟨entry,he,hec⟩ := List.mem_map.mp hcMap
  subst c
  have closed : sparsePossible 2 (byteFrom r entry.1) targetWord 2512702
      (decodeWitnesses entry.2.1) (decodeWitnesses entry.2.2) = false := by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp tests entry he
  exact sparse_safe 2 (byte_short r entry.1 (row_codes r hr) (col_codes entry.1 hc)) _ _ _ _ closed

def rowsRepsByte : List EncodedFamily := [([2, 12, 20, 25], [8, 1, 6, 10, 12]),
  ([2, 12, 22, 25], [8, 5, 6, 10, 12]),
  ([2, 14, 20, 25], [8, 3, 6, 10, 12]),
  ([3, 12, 21, 26], [5, 9, 6, 10, 12]),
  ([3, 12, 22, 25], [9, 5, 6, 10, 12]),
  ([3, 13, 20, 26], [3, 9, 6, 10, 12]),
  ([3, 13, 22, 24], [3, 5, 6, 10, 12]),
  ([3, 14, 20, 25], [9, 3, 6, 10, 12]),
  ([3, 14, 21, 24], [5, 3, 6, 10, 12]),
  ([6, 9, 18, 28], [2, 5, 9, 10, 12]),
  ([6, 9, 19, 28], [6, 5, 9, 10, 12]),
  ([6, 10, 17, 28], [4, 3, 9, 10, 12]),
  ([6, 10, 20, 25], [8, 3, 5, 10, 12]),
  ([6, 11, 17, 28], [6, 3, 9, 10, 12]),
  ([6, 11, 21, 24], [6, 3, 5, 10, 12]),
  ([7, 9, 18, 28], [3, 5, 9, 10, 12]),
  ([7, 10, 17, 28], [5, 3, 9, 10, 12]),
  ([7, 10, 20, 25], [9, 3, 5, 10, 12]),
  ([9, 14, 18, 20], [1, 6, 10, 3, 12]),
  ([9, 14, 18, 21], [9, 6, 10, 3, 12]),
  ([10, 12, 17, 22], [4, 9, 10, 3, 12]),
  ([10, 12, 22, 25], [8, 5, 6, 11, 12]),
  ([10, 13, 17, 22], [6, 9, 10, 3, 12]),
  ([10, 13, 19, 20], [6, 5, 10, 3, 12]),
  ([10, 13, 22, 25], [10, 5, 6, 11, 12]),
  ([11, 13, 22, 24], [3, 5, 6, 11, 12]),
  ([14, 18, 20, 25], [8, 3, 5, 9, 14]),
  ([14, 18, 21, 25], [12, 3, 5, 9, 14]),
  ([14, 19, 21, 24], [6, 3, 5, 9, 14]),
  ([14, 22, 27, 29], [12, 7, 11, 13, 14])]

lemma repRow_fst : rowsRepsByte.map Prod.fst = rowReps := by decide +kernel
lemma repRow_mem : ∀ r∈rowsRepsByte, r∈rowsByte := by decide +kernel

def rowPass (r : EncodedFamily) : Prop := ∃ entries, testRow r entries = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass0 : rowPass ([2, 12, 20, 25], [8, 1, 6, 10, 12]) := by
  refine ⟨[(0x1b2635925d54b554e511c45320260a0c509825014200940208022e, 0x127324c729c0501ca6014061580205847008070c0010402600406e),
      (0x1b2535525d54b554e911c49324260a4c509825014200940308023e, 0x127324c7434e83b4a6014061dc0305c56388f60c0010402600406e),
      (0x1b2535525d54b554e511c45320260a0c509825014200940208022e, 0x107320c729c0501ca6014061580205847008070c0010402600406e),
      (0x1b2535526b94d5397552d55324260a4c509825014200940208022e, 0x14d0280d434e83b4a6014061580205847008070c0010402600406e),
      (0x1b2535525d54b554e811c48320260a0c509825014200940308023e, 0x1963b0f641cc831ca6014061dc0305c56388f60c0010402600406e),
      (0x1b2635926b98d6397552d55320260a0c509825014200940208022e, 0x1963b0f6634ec3b4a6014061580205847008070c0010402600406e),
      (0x1b2535526b14d5317552d553a047120c809828314260940520085e, 0x1963b0f6634ec3b507320c7298050189301013158e23d830304d0e),
      (0x1b2635925d54b554e511c45320260a0c509825014200940208022e, 0x127324c729c0501ca6014061580205847008070c0010402600406e),
      (0x1b2535525d58b654e911c49324260a4c809828014401140310043e, 0x127324c7434c8334a7014071dc0305c560081611c0201c30304d0e),
      (0x1b2535525d54b554e511c45324260a4c509825014200940208022e, 0x107320c729c0501ca6014061580205847008070c0010402600406e),
      (0x1b2535526b94d5397552d55324260a4c509825014200940208022e, 0x14d0280d434c8334a6014061580205847008070c0010402600406e),
      (0x1b2535525d58b654e811c48324260a4c809828014401140310043e, 0x1963b0f641cc831ca7014071dc0305c560081611c0201c30304d0e),
      (0x1b2635926b98d6397552d55320260a0c509825014200940208022e, 0x1963b0f6634ec3b4a6014061580205847008070c0010402600406e),
      (0x1b2535526b14d5317552d553a047120c809828314260940520085e, 0x1963b0f6634ec3b507320c7298050189301013158e23d830304d0e),
      (0x1b2535526b14d5317552d555b14b530c509825014200940308023e, 0x14d0280d434e83b4a6014061dc0305c56388f60c0010402600406e),
      (0x1b2535526b94d5397562d955b98b638c809828014401140310043e, 0x14d0280d434c8334a7014071dc0305c560081611c0201c30304d0e),
      (0x26a24c8a848300c9b2535525d58b654c809828014401140410044e, 0x14d0280d434c8334a70140724c0404c560081611c0201c30304d0e),
      (0x1b2535526b14d5317552d555b14b530c509825014200940408024e, 0x14d0280d434c8334a60140624c0404c56388f60c0010402600406e),
      (0x1b2535526b14d5317552d555b14b530c509825014200940408024e, 0x14d0280d434c8334a60140624c0404c56388f60c0010402600406e),
      (0x1b2535526b94d5397552d555b14b530c509825014200940208022e, 0x14d0280d434c8334a6014061580205847008070c0010402600406e),
      (0x1b2535526b94d5397562d955b98b638c809828014401140410044e, 0x14d0280d434c8334a70140724c0404c560081611c0201c30304d0e),
      (0x1b2535526b94d5397552d555b14b530c509825014200940208022e, 0x14d0280d434e83b4a6014061580205847008070c0010402600406e),
      (0x1b2535525d54b554e511c45324260a4c509825014200940308023e, 0x18b3b0eb29c0501ca6014061dc0305c56008160c0010402600406e),
      (0x1b2535525d54b554e511c45320260a0c509825014200940308023e, 0x18b3b0eb29c0501ca6014061dc0305c56008160c0010402600406e),
      (0x1b2635925d54b554e511c45320260a0c509825014200940408024e, 0x18b3b0eb29c0501ca60140624c0404c56008160c0010402600406e),
      (0x1b2635925d54b554e511c45320260a0c509825014200940408024e, 0x18b3b0eb29c0501ca60140624c0404c56008160c0010402600406e),
      (0x1b2535525d54b554e511c45320260a0c509825014200940308023e, 0x18b3b0eb29c0501ca6014061dc0305c56008160c0010402600406e),
      (0x1b2635925d54b554e511c45320260a0c509825014200940408024e, 0x18b3b0eb29c0501ca60140624c0404c56008160c0010402600406e),
      (0x1b2535525d54b554e511c45324260a4c509825014200940308023e, 0x18b3b0eb29c0501ca6014061dc0305c56008160c0010402600406e),
      (0x1b2535525d58b654e811c48324260a4c809828014401140310043e, 0x1963b0f641cc831ca7014071dc0305c560081611c0201c30304d0e),
      (0x1b2535525d54b554e811c48320260a0c509825014200940308023e, 0x1963b0f641cc831ca6014061dc0305c56388f60c0010402600406e),
      (0x1b2535525d54b55404180643a047120c809828314260940520085e, 0x1963b0f61dc0305d07320c7298050189301013158e23d830304d0e),
      (0x1b2535525d58b654e911c49324260a4c809828014401140410044e, 0x127324c7434c8334a70140724c0404c560081611c0201c30304d0e),
      (0x1b2535525d54b554e511c45320260a0c509825014200940208022e, 0x107320c729c0501ca6014061580205847008070c0010402600406e),
      (0x1b2535525d54b554e911c49324260a4c509825014200940408024e, 0x127324c7434c8334a60140624c0404c56388f60c0010402600406e),
      (0x1b2535525d54b554e511c45324260a4c509825014200940208022e, 0x107320c729c0501ca6014061580205847008070c0010402600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass1 : rowPass ([2, 12, 22, 25], [8, 5, 6, 10, 12]) := by
  refine ⟨[(0x1b2435125d54b554e829ca8354a62d4c8298a8014200940208022e, 0x18d3b0ed45cc835ca701407298050187798e77158020583000410e),
      (0x1b2435125d54b554e941d09354a62d4c9298a9014200940308023e, 0x18b3b0eb49cc931d0d3a0ed298050187700c1715a629d83000410e),
      (0x1b2435125d54b554e929ca9354a62d4c8298a8014200940208022e, 0x18d3b0ed41cc831ca701407298050189899278158020583000410e),
      (0x1b2435126a90d4297552d55354a62d4c9298a9014200940208022e, 0x18b3b0eb5340a0350d3a0ed298050189899278158020583000410e),
      (0x1b2435125d54b554e941d09354a62d4c8298a8014200940308023e, 0x18b3b0eb45cc835d07320c7298050187700c1715a629d83000410e),
      (0x1b2435126b10d4317552d55354a62d4c8298a8014200940208022e, 0x18d3b0ed62cec3ad17320d7298050187798e77158020583000410e),
      (0x1b2435126b10d4317552d553a0a72a0d5298b5320a62a00520085e, 0x18d3b0ed62cec3ad17320d741cc831ca60140615a028589301013e),
      (0x1b2435125d54b554e829ca8354a62d4c8298a8014200940208022e, 0x18d3b0ed45cc835ca701407298050189801018158020583000410e),
      (0x1b2435125d58b654e929ca935506454c941909014401140310043e, 0x18b3b0eb49cc931d0d320cd29c0501c7700c170de0185c5600816e),
      (0x1b2435125d54b554e829ca8354a62d4c9298a9014200940208022e, 0x18d3b0ed41cc831ca701407298050187700c17158020583000410e),
      (0x1b2435126a90d4297552d55354a62d4c9298a9014200940208022e, 0x18b3b0eb5340a0350d320cd298050187700c17158020583000410e),
      (0x1b2435125d58b654e829ca835506454c941909014401140310043e, 0x18b3b0eb45cc835d07320c729c0501c7700c170de0185c5600816e),
      (0x1b2435126b10d4317552d55354a62d4c8298a8014200940208022e, 0x18d3b0ed62cec3ad17320d7298050189801018158020583000410e),
      (0x1b2435126b10d4317552d553a0a72a0d5298b5320a62a00520085e, 0x18d3b0ed62cec3ad17320d741cc831ca601406260040609301013e),
      (0x1b2435126a90d4297552d555b14b530d5298b5014200940308023e, 0x18b3b0eb5340a0350d3a0ed2980501898010181dc0305c3000410e),
      (0x1b2435126b90d4397562d955b98b638d541915014401140310043e, 0x18b3b0eb5340a0350d320cd29c0501c7700c170de0185c5600816e),
      (0x26a24c8a848300c9b2435125d58b654d541915014401140410044e, 0x18b3b0eb5340a0350d320cd29c0501c93010130e2018605600816e),
      (0x1b2435126a90d4297552d555b14b530d5298b5014200940408024e, 0x18b3b0eb5340a0350d320cd29805018930101315a629d83000410e),
      (0x1b2435126a90d4297552d555b14b530d5298b5014200940408024e, 0x18b3b0eb5340a0350d320cd29805018930101315a629d83000410e),
      (0x1b2435126a90d4297552d555b14b530d5298b5014200940208022e, 0x18b3b0eb5340a0350d320cd298050187700c17158020583000410e),
      (0x1b2435126b90d4397562d955b98b638d541915014401140410044e, 0x18b3b0eb5340a0350d320cd29c0501c93010130e2018605600816e),
      (0x1b2435126a90d4297552d555b14b530d5298b5014200940208022e, 0x18b3b0eb5340a0350d3a0ed298050189801018158020583000410e),
      (0x1b2435125d54b554e829ca8354a62d4c9298a9014200940308023e, 0x18b3b0eb45ce83dca701407298050187700c17158020583000410e),
      (0x1b2435125d54b554e929ca9354a62d4c8298a8014200940308023e, 0x18b3b0eb45cc835ca701407298050187700c17158020583000410e),
      (0x1b2435125d54b554e829ca8354a62d4c8298a8014200940408024e, 0x18b3b0eb45cc835ca701407298050189301013158020583000410e),
      (0x1b2435125d54b554e829ca8354a62d4c8298a8014200940408024e, 0x18b3b0eb45cc835ca701407298050189301013158020583000410e),
      (0x1b2435125d54b554e929ca9354a62d4c8298a8014200940308023e, 0x18b3b0eb45cc835ca701407298050187700c17158020583000410e),
      (0x1b2435125d54b554e829ca8354a62d4c8298a8014200940408024e, 0x18b3b0eb45cc835ca701407298050189301013158020583000410e),
      (0x1b2435125d54b554e829ca8354a62d4c9298a9014200940308023e, 0x18b3b0eb45ce83dca701407298050187700c17158020583000410e),
      (0x1b2435125d58b654e829ca835506454c941909014401140310043e, 0x18b3b0eb45cc835d07320c729c0501c7700c170de0185c5600816e),
      (0x1b2435125d54b554e941d09354a62d4c8298a8014200940308023e, 0x18b3b0eb45cc835d07320c72980501898010181dc0305c3000410e),
      (0x1b2435125d54b55404180643a0a72a0d5298b5320a62a00520085e, 0x18b3b0eb45cc835c7700c1741cc831ca601406260040609301013e),
      (0x1b2435125d58b654e929ca935506454c941909014401140410044e, 0x18b3b0eb49cc931d0d320cd29c0501c93010130e2018605600816e),
      (0x1b2435125d54b554e929ca9354a62d4c8298a8014200940208022e, 0x18d3b0ed41cc831ca701407298050189801018158020583000410e),
      (0x1b2435125d54b554e941d09354a62d4c9298a9014200940408024e, 0x18b3b0eb49cc931d0d320cd29805018930101315a629d83000410e),
      (0x1b2435125d54b554e829ca8354a62d4c9298a9014200940208022e, 0x18d3b0ed41cc831ca701407298050187700c17158020583000410e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass2 : rowPass ([2, 14, 20, 25], [8, 3, 6, 10, 12]) := by
  refine ⟨[(0x1ac4350c5d54b554ec29cac3a0a72a0c8298a8014200940208022e, 0x18d3b0ed49cc931ca701407298050187798e77158020583000410e),
      (0x1aa4350a5d54b554ec41d0c3a507424c9298a9014200940308023e, 0x18b3b0eb49cc931d0d3a0ed298050187700c1715a629d83000410e),
      (0x1aa4350a5d54b554ec29cac3a4a72a4c8298a8014200940208022e, 0x18d3b0ed41cc831ca701407298050189899278158020583000410e),
      (0x1ae4350e6a90d4297552d553b0a72b0c9298a9014200940208022e, 0x18b3b0eb5340a0350d3a0ed298050189899278158020583000410e),
      (0x1aa4350a5d54b554ec41d0c3a507424c8298a8014200940308023e, 0x1963b0f662cec3ad07320c7298050187700c1715a629d83000410e),
      (0x1ae4350e6b10d4317552d553b0a72b0c8298a8014200940208022e, 0x1963b0f6634ec3b58b3b0eb298050187798e77158020583000410e),
      (0x1ac4350c6a90d4297552d553b0a72b0e829ca8320a62a00520085e, 0x1963b0f6634ec3b58b3b0eb41cc831ca60140615a028589301013e),
      (0x1ac4350c5d54b554ec29cac3a0a72a0c8298a8014200940208022e, 0x18d3b0ed49cc931ca701407298050189801018158020583000410e),
      (0x1aa4350a5d58b654ec29cac3a4a72a4c941909014401140310043e, 0x18b3b0eb49cc931d0d320cd29c0501c7700c170de0185c5600816e),
      (0x1aa4350a5d54b554ec29cac3a0a72a0c9298a9014200940208022e, 0x18d3b0ed41cc831ca701407298050187700c17158020583000410e),
      (0x1ae4350e6a90d4297552d553b0a72b0c9298a9014200940208022e, 0x18b3b0eb5340a0350d320cd298050187700c17158020583000410e),
      (0x1aa4350a5d58b654ec29cac3a0a72a0c941909014401140310043e, 0x1963b0f662cec3ad07320c729c0501c7700c170de0185c5600816e),
      (0x1ae4350e6b10d4317552d553b0a72b0c8298a8014200940208022e, 0x1963b0f6634ec3b58b3b0eb298050189801018158020583000410e),
      (0x1ac4350c6a90d4297552d553b0a72b0e829ca8320a62a00520085e, 0x1963b0f6634ec3b58b3b0eb41cc831ca601406260040609301013e),
      (0x1ac4350c6a90d4297552d555b14b530ec41d0c014200940308023e, 0x18b3b0eb5340a0350d3a0ed2980501898010181dc0305c3000410e),
      (0x1ae4350e6a90d4297562d955b98b638ec29cac014401140310043e, 0x18b3b0eb5340a0350d320cd29c0501c7700c170de0185c5600816e),
      (0x26524c85848300c9aa4350a5d58b654ec29cac014401140410044e, 0x18b3b0eb5340a0350d320cd29c0501c93010130e2018605600816e),
      (0x1ac4350c6a90d4297552d555b14b530ec41d0c014200940408024e, 0x18b3b0eb5340a0350d320cd29805018930101315a629d83000410e),
      (0x1ac4350c6a90d4297552d555b14b530ec41d0c014200940408024e, 0x18b3b0eb5340a0350d320cd29805018930101315a629d83000410e),
      (0x1ae4350e6a90d4297552d555b14b530ec29cac014200940208022e, 0x18b3b0eb5340a0350d320cd298050187700c17158020583000410e),
      (0x1ae4350e6a90d4297562d955b98b638ec29cac014401140410044e, 0x18b3b0eb5340a0350d320cd29c0501c93010130e2018605600816e),
      (0x1ae4350e6a90d4297552d555b14b530ec29cac014200940208022e, 0x18b3b0eb5340a0350d3a0ed298050189801018158020583000410e),
      (0x1aa4350a5d54b554ec29cac3a0a72a0c9298a9014200940308023e, 0x18b3b0eb44ce83cca701407298050187700c17158020583000410e),
      (0x1aa4350a5d54b554ec29cac3a4a72a4c8298a8014200940308023e, 0x18b3b0eb44cc834ca701407298050187700c17158020583000410e),
      (0x1ac4350c5d54b554ec29cac3a0a72a0c8298a8014200940408024e, 0x2270440762cec3aca701407298050189301013158020583000410e),
      (0x1ac4350c5d54b554ec29cac3a0a72a0c8298a8014200940408024e, 0x18b3b0eb4cce93cca701407298050189301013158020583000410e),
      (0x1aa4350a5d54b554ec29cac3a4a72a4c8298a8014200940308023e, 0x18b3b0eb44cc834ca701407298050187700c17158020583000410e),
      (0x1ac4350c5d54b554ec29cac3a0a72a0c8298a8014200940408024e, 0x18b3b0eb4ccc934ca701407298050189301013158020583000410e),
      (0x1aa4350a5d54b554ec29cac3a0a72a0c9298a9014200940308023e, 0x18b3b0eb44ce83cca701407298050187700c17158020583000410e),
      (0x1aa4350a5d58b654ec29cac3a0a72a0c941909014401140310043e, 0x1963b0f662cec3ad07320c729c0501c7700c170de0185c5600816e),
      (0x1aa4350a5d54b554ec41d0c3a507424c8298a8014200940308023e, 0x1963b0f662cec3ad07320c72980501898010181dc0305c3000410e),
      (0x1aa4350a5d54b554ec29cac01060190e829ca8320a62a00520085e, 0x1963b0f662cec3ac7700c1741cc831ca601406260040609301013e),
      (0x1aa4350a5d58b654ec29cac3a4a72a4c941909014401140410044e, 0x18b3b0eb49cc931d0d320cd29c0501c93010130e2018605600816e),
      (0x1aa4350a5d54b554ec29cac3a4a72a4c8298a8014200940208022e, 0x18d3b0ed41cc831ca701407298050189801018158020583000410e),
      (0x1aa4350a5d54b554ec41d0c3a507424c9298a9014200940408024e, 0x18b3b0eb49cc931d0d320cd29805018930101315a629d83000410e),
      (0x1aa4350a5d54b554ec29cac3a0a72a0c9298a9014200940208022e, 0x18d3b0ed41cc831ca701407298050187700c17158020583000410e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass3 : rowPass ([3, 12, 21, 26], [5, 9, 6, 10, 12]) := by
  refine ⟨[(0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3a447124c909829314260940a0802a014200940308023e, 0x14b0280b49cc931caf0140f298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f2980501847008070ac0102c2600406e),
      (0x16a0ac2a3a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831caf0140f298050186d00c0d0ac0102c2600406e),
      (0x1ac1b46c5a82b0a8c809828314260940a0802a014200940208022e, 0x18d5b16d52c0a02caf0140f2980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8e811c48320260a0c509825028802280520085e, 0x18d5b16d52c0a02d07320c72bc0503ca601406260040602b304cbe),
      (0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x16c0ac2c354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d49cc931caf0140f29c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a39447114c909829314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f2980501847008070ac0102c2600406e),
      (0x16c0ac2c354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831caf0140f29c0501c6d00c0d11c0201c2b304cbe),
      (0x1ac1b46c5a82b0a8c809828314260940a0802a014200940208022e, 0x18d5b16d52c0a02caf0140f2980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8d509835320260a0c509825028802280520085e, 0x18d5b16d52c0a02d07320c72bc0503ca601406260040602b304cbe),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940308023e, 0x14d0280d52c0a02caf0140f298050186d00c0d0ac0102c2600406e),
      (0x16e0ac2e5b02b0b0d509835320260a00a1004a014401140310043e, 0x14f0280f5340a034af0140f29c0501c6d00c0d11c0201c2b304cbe),
      (0x1720ac325b02b0b0d509835320260a00a1004a014401140410044e, 0x14f0280f5340a034af0140f29c0501c980101811c0201c2b304cbe),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940408024e, 0x14d0280d52c0a02caf0140f2980501898010180ac0102c2600406e),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940408024e, 0x14d0280d52c0a02caf0140f2980501898010180ac0102c2600406e),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f2980501847008070ac0102c2600406e),
      (0x16e0ac2e5b02b0b0d509835320260a00a1004a014401140410044e, 0x14f0280f5340a034af0140f29c0501c980101811c0201c2b304cbe),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f2980501847008070ac0102c2600406e),
      (0x16a0ac2a39447114c909829314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca7014072980501898010180ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca7014072980501898010180ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca7014072980501898010180ac0102c2600406e),
      (0x16a0ac2a39447114c909829314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d0ac0102c2600406e),
      (0x16c0ac2c354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831caf0140f29c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a3a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831caf0140f298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3a047120d509835320260a0c509825028802280520085e, 0x14b0280b1b40303507320c72bc0503ca601406260040602b304cbe),
      (0x16c0ac2c354260d4c909829320260a00a1004a014401140410044e, 0x14d0280d49cc931caf0140f29c0501c980101811c0201c2b304cbe),
      (0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3a447124c909829314260940a0802a014200940408024e, 0x14b0280b49cc931caf0140f2980501898010180ac0102c2600406e),
      (0x16a0ac2a39447114c909829314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070ac0102c2600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass4 : rowPass ([3, 12, 22, 25], [9, 5, 6, 10, 12]) := by
  refine ⟨[(0x17552d5539447114d509835320260a0c509825014200940208022e, 0x18d3b0ed45cc835ca7014072980501847008070c0010402600406e),
      (0x17552d553a447124d509835324260a4c509825014200940308023e, 0x18b3b0eb49cc931d0d3a0ed298050187700c170c0010402600406e),
      (0x17552d5539447114d509835320260a0c509825014200940208022e, 0x18d3b0ed41cc831ca7014072980501847008070c0010402600406e),
      (0x1aa4350a5d54b554d509835324260a4c509825014200940208022e, 0x18b3b0eb5356a5b50d3a0ed2980501847008070c0010402600406e),
      (0x17552d553a047120d509835320260a0c509825014200940308023e, 0x18b3b0eb45cc835d07320c7298050187700c170c0010402600406e),
      (0x1ac4350c5d54b554d509835320260a0c509825014200940208022e, 0x18d3b0ed62cec3ad17320d72980501847008070c0010402600406e),
      (0x1ac4350c5d54b554e811c48354260d4c809828314260940520085e, 0x18d3b0ed62cec3ad17320d741cc831ca60140624c0404c30304d0e),
      (0x17552d5539447114d509835320260a0c509825014200940208022e, 0x18d3b0ed45cc835ca7014072980501847008070c0010402600406e),
      (0x17562d953a447124d509835324260a4c809828014401140310043e, 0x18b3b0eb49cc931d0d320cd29c0501c7700c1711c0201c30304d0e),
      (0x17552d5539447114d509835324260a4c509825014200940208022e, 0x18d3b0ed41cc831ca7014072980501847008070c0010402600406e),
      (0x1aa4350a5d54b554d509835324260a4c509825014200940208022e, 0x18b3b0eb5356a5b50d320cd2980501847008070c0010402600406e),
      (0x17562d953a047120d509835324260a4c809828014401140310043e, 0x18b3b0eb45cc835d07320c729c0501c7700c1711c0201c30304d0e),
      (0x1ac4350c5d54b554d509835320260a0c509825014200940208022e, 0x18d3b0ed62cec3ad17320d72980501847008070c0010402600406e),
      (0x1ac4350c5d54b554e811c48354260d4c809828314260940520085e, 0x18d3b0ed62cec3ad17320d741cc831ca60140624c0404c30304d0e),
      (0x1aa4350a5d54b5556c52d4c354260d4c509825014200940308023e, 0x18b3b0eb5356a5b50d3a0ed298050187700c170c0010402600406e),
      (0x1ae4350e5d58b6556e62d8e354260d4c809828014401140310043e, 0x18b3b0eb53daa6bd0d320cd29c0501c7700c1711c0201c30304d0e),
      (0x26a24c8a5d58b6557262d92354260d4c809828014401140410044e, 0x18b3b0eb53daa6bd0d320cd29c0501c930101311c0201c30304d0e),
      (0x1aa4350a5d54b5556c52d4c354260d4c509825014200940408024e, 0x18b3b0eb5356a5b50d320cd2980501893010130c0010402600406e),
      (0x1aa4350a5d54b5556c52d4c354260d4c509825014200940408024e, 0x18b3b0eb5356a5b50d320cd2980501893010130c0010402600406e),
      (0x1aa4350a5d54b5556c52d4c354260d4c509825014200940208022e, 0x18b3b0eb5356a5b50d320cd2980501847008070c0010402600406e),
      (0x1ae4350e5d58b6556e62d8e354260d4c809828014401140410044e, 0x18b3b0eb53daa6bd0d320cd29c0501c930101311c0201c30304d0e),
      (0x1aa4350a5d54b5556c52d4c354260d4c509825014200940208022e, 0x18b3b0eb5356a5b50d3a0ed2980501847008070c0010402600406e),
      (0x17552d5539447114d509835324260a4c509825014200940308023e, 0x18b3b0eb45ce83dca701407298050187700c170c0010402600406e),
      (0x17552d5539447114d509835320260a0c509825014200940308023e, 0x18b3b0eb45cc835ca701407298050187700c170c0010402600406e),
      (0x17552d5539447114d509835320260a0c509825014200940408024e, 0x18b3b0eb45cc835ca7014072980501893010130c0010402600406e),
      (0x17552d5539447114d509835320260a0c509825014200940408024e, 0x18b3b0eb45cc835ca7014072980501893010130c0010402600406e),
      (0x17552d5539447114d509835320260a0c509825014200940308023e, 0x18b3b0eb45cc835ca701407298050187700c170c0010402600406e),
      (0x17552d5539447114d509835320260a0c509825014200940408024e, 0x18b3b0eb45cc835ca7014072980501893010130c0010402600406e),
      (0x17552d5539447114d509835324260a4c509825014200940308023e, 0x18b3b0eb45ce83dca701407298050187700c170c0010402600406e),
      (0x17562d953a047120d509835324260a4c809828014401140310043e, 0x18b3b0eb45cc835d07320c729c0501c7700c1711c0201c30304d0e),
      (0x17552d553a047120d509835320260a0c509825014200940308023e, 0x18b3b0eb45cc835d07320c7298050187700c170c0010402600406e),
      (0x17552d5501060190e811c48354260d4c809828314260940520085e, 0x18b3b0eb45cc835c7700c1741cc831ca60140624c0404c30304d0e),
      (0x17562d953a447124d509835324260a4c809828014401140410044e, 0x18b3b0eb49cc931d0d320cd29c0501c930101311c0201c30304d0e),
      (0x17552d5539447114d509835320260a0c509825014200940208022e, 0x18d3b0ed41cc831ca7014072980501847008070c0010402600406e),
      (0x17552d553a447124d509835324260a4c509825014200940408024e, 0x18b3b0eb49cc931d0d320cd2980501893010130c0010402600406e),
      (0x17552d5539447114d509835324260a4c509825014200940208022e, 0x18d3b0ed41cc831ca7014072980501847008070c0010402600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass5 : rowPass ([3, 13, 20, 26], [3, 9, 6, 10, 12]) := by
  refine ⟨[(0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3a447124c909829314260940a0802a014200940308023e, 0x14b0280b49cc931cb401414298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x16a0ac2a3a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831cb401414298050186d00c0d0ac0102c2600406e),
      (0x1ac1b46c5a82b0a8c809828314260940a0802a014200940208022e, 0x18d5b16d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8e811c48320260a0c509825028802280520085e, 0x18d5b16d52c0a02d07320c72d005050a60140624c0404c2b304cbe),
      (0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x16c0ac2c354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d49cc931cb40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a39447114c909829314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x16c0ac2c354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831cb40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x1ac1b46c5a82b0a8c809828314260940a0802a014200940208022e, 0x18d5b16d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8d509835320260a0c509825028802280520085e, 0x18d5b16d52c0a02d07320c72d005050a60140624c0404c2b304cbe),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940308023e, 0x14d0280d52c0a02cb401414298050186d00c0d0ac0102c2600406e),
      (0x16e0ac2e5b02b0b0d509835320260a00a1004a014401140310043e, 0x14f0280f5340a034b40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x1750ac355b02b0b0d509835320260a00a1004a014401140410044e, 0x14f0280f5340a034b40141429c0501c930101311c0201c2b304cbe),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940408024e, 0x14d0280d52c0a02cb4014142980501893010130ac0102c2600406e),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940408024e, 0x14d0280d52c0a02cb4014142980501893010130ac0102c2600406e),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x16e0ac2e5b02b0b0d509835320260a00a1004a014401140410044e, 0x14f0280f5340a034b40141429c0501c930101311c0201c2b304cbe),
      (0x1aa1b46a5a82b0a8d509835314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x16a0ac2a39447114c909829314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114c909829314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16c0ac2c354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831cb40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a3a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831cb401414298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3a047120d509835320260a0c509825028802280520085e, 0x14b0280b1b40303507320c72d005050a60140624c0404c2b304cbe),
      (0x16c0ac2c354260d4c909829320260a00a1004a014401140410044e, 0x14d0280d49cc931cb40141429c0501c930101311c0201c2b304cbe),
      (0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3a447124c909829314260940a0802a014200940408024e, 0x14b0280b49cc931cb4014142980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114c909829314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass6 : rowPass ([3, 13, 22, 24], [3, 5, 6, 10, 12]) := by
  refine ⟨[(0x1f153d5139447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x1f253d523a447124c909829314260940a0802a014200940308023e, 0x14b0280b49cc931cb401414298050186d00c0d0c0010402600406e),
      (0x1f153d5139447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x1f153d516a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070c0010402600406e),
      (0x1f253d523a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831cb401414298050186d00c0d0c0010402600406e),
      (0x1f153d516b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02cb4014142980501847008070c0010402600406e),
      (0x1f153d516b06d1b0e811c48320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72d005050a60140624c0404c30304d0e),
      (0x1f153d5139447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x1f153d51354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d49cc931cb40141429c0501c6d00c0d11c0201c30304d0e),
      (0x1f153d5139447114c909829314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x1f153d516a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070c0010402600406e),
      (0x1f153d51354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831cb40141429c0501c6d00c0d11c0201c30304d0e),
      (0x1f153d516b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02cb4014142980501847008070c0010402600406e),
      (0x1f153d516b06d1b0d509835320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72d005050a60140624c0404c30304d0e),
      (0x1f253d526a86d1a8d509835314260940a0802a014200940308023e, 0x14d0280d52c0a02cb401414298050186d00c0d0c0010402600406e),
      (0x1f153d515b02b0b0d509835320260a00a1004a014401140310043e, 0x14f0280f5340a034b40141429c0501c6d00c0d11c0201c30304d0e),
      (0x1f153d515b02b0b0d509835320260a00a1004a014401140410044e, 0x14f0280f5340a034b40141429c0501c930101311c0201c30304d0e),
      (0x1f253d526a86d1a8d509835314260940a0802a014200940408024e, 0x14d0280d52c0a02cb4014142980501893010130c0010402600406e),
      (0x1f253d526a86d1a8d509835314260940a0802a014200940408024e, 0x14d0280d52c0a02cb4014142980501893010130c0010402600406e),
      (0x1f153d516a86d1a8d509835314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070c0010402600406e),
      (0x1f153d515b02b0b0d509835320260a00a1004a014401140410044e, 0x14f0280f5340a034b40141429c0501c930101311c0201c30304d0e),
      (0x1f153d516a86d1a8d509835314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070c0010402600406e),
      (0x1f153d5139447114c909829314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0c0010402600406e),
      (0x1f153d5139447114c809828314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0c0010402600406e),
      (0x1f153d5139447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130c0010402600406e),
      (0x1f153d5139447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130c0010402600406e),
      (0x1f153d5139447114c809828314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0c0010402600406e),
      (0x1f153d5139447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130c0010402600406e),
      (0x1f153d5139447114c909829314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0c0010402600406e),
      (0x1f153d51354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831cb40141429c0501c6d00c0d11c0201c30304d0e),
      (0x1f253d523a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831cb401414298050186d00c0d0c0010402600406e),
      (0x1f153d513a047120d509835320260a0c509825028802280520085e, 0x14b0280b1b40303507320c72d005050a60140624c0404c30304d0e),
      (0x1f153d51354260d4c909829320260a00a1004a014401140410044e, 0x14d0280d49cc931cb40141429c0501c930101311c0201c30304d0e),
      (0x1f153d5139447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x1f253d523a447124c909829314260940a0802a014200940408024e, 0x14b0280b49cc931cb4014142980501893010130c0010402600406e),
      (0x1f153d5139447114c909829314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass7 : rowPass ([3, 14, 20, 25], [9, 3, 6, 10, 12]) := by
  refine ⟨[(0x1ac4350c3b047130e511c45320260a0c509825014200940208022e, 0x18d3b0ed49cc931ca70140729805018560081611c0201c2600406e),
      (0x1aa4350a3b047130e911c49324260a4c509825014200940308023e, 0x18b3b0eb49cc931d0d3a0ed298050187700c17158e23d82600406e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940208022e, 0x18d3b0ed41cc831ca70140729805018560081611c0201c2600406e),
      (0x1ae4350e6a90d428ec11c4c324260a4c509825014200940208022e, 0x18b3b0eb5356a5b50d3a0ed29805018560081611c0201c2600406e),
      (0x1aa4350a3b047130e811c48320260a0c509825014200940308023e, 0x1963b0f662cec3ad07320c7298050187700c17158e23d82600406e),
      (0x1ae4350e6b10d430ec11c4c320260a0c509825014200940208022e, 0x1963b0f6634ec3b58b3b0eb29805018560081611c0201c2600406e),
      (0x1ac4350c6a90d428ec11c4c3a047120c809828314260940520085e, 0x1963b0f6634ec3b58b3b0eb41cc831ca60140624c0404c56388f6e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940208022e, 0x18d3b0ed49cc931ca70140729805018560081611c0201c2600406e),
      (0x1aa4350a3b047130e911c49324260a4c809828014401140310043e, 0x18b3b0eb49cc931d0d320cd29c0501c7700c17158020584700807e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940208022e, 0x18d3b0ed41cc831ca70140729805018560081611c0201c2600406e),
      (0x1ae4350e6a90d428ec11c4c324260a4c509825014200940208022e, 0x18b3b0eb5356a5b50d320cd29805018560081611c0201c2600406e),
      (0x1aa4350a3b047130e811c48324260a4c809828014401140310043e, 0x1963b0f662cec3ad07320c729c0501c7700c17158020584700807e),
      (0x1ae4350e6b10d430ec11c4c320260a0c509825014200940208022e, 0x1963b0f6634ec3b58b3b0eb29805018560081611c0201c2600406e),
      (0x1ac4350c6a90d428ec11c4c3a047120c809828314260940520085e, 0x1963b0f6634ec3b58b3b0eb41cc831ca60140624c0404c56388f6e),
      (0x1ac4350c6a90d4296c52d4c3b047130c509825014200940308023e, 0x18b3b0eb5356a5b50d3a0ed298050187700c17158e23d82600406e),
      (0x1ae4350e6a90d4296e62d8e3b047130c809828014401140310043e, 0x18b3b0eb53daa6bd0d320cd29c0501c7700c17158020584700807e),
      (0x26524c856a90d4297562d953b047130c809828014401140410044e, 0x18b3b0eb53daa6bd0d320cd29c0501c9301013158020584700807e),
      (0x1ac4350c6a90d4296c52d4c3b047130c509825014200940408024e, 0x18b3b0eb5356a5b50d320cd298050189301013158e23d82600406e),
      (0x1ac4350c6a90d4296c52d4c3b047130c509825014200940408024e, 0x18b3b0eb5356a5b50d320cd298050189301013158e23d82600406e),
      (0x1ae4350e6a90d4296c52d4c3b047130c509825014200940208022e, 0x18b3b0eb5356a5b50d320cd29805018560081611c0201c2600406e),
      (0x1ae4350e6a90d4296e62d8e3b047130c809828014401140410044e, 0x18b3b0eb53daa6bd0d320cd29c0501c9301013158020584700807e),
      (0x1ae4350e6a90d4296c52d4c3b047130c509825014200940208022e, 0x18b3b0eb5356a5b50d3a0ed29805018560081611c0201c2600406e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940308023e, 0x18b3b0eb44ce83cca701407298050187700c17158020582600406e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940308023e, 0x18b3b0eb44cc834ca701407298050187700c17158020582600406e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940408024e, 0x22f3c4ef62cec3aca701407298050189301013158020582600406e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940408024e, 0x18b3b0eb4cce93cca701407298050189301013158020582600406e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940308023e, 0x18b3b0eb44cc834ca701407298050187700c17158020582600406e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940408024e, 0x18b3b0eb4ccc934ca701407298050189301013158020582600406e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940308023e, 0x18b3b0eb44ce83cca701407298050187700c17158020582600406e),
      (0x1aa4350a3b047130e811c48324260a4c809828014401140310043e, 0x1963b0f662cec3ad07320c729c0501c7700c17158020584700807e),
      (0x1aa4350a3b047130e811c48320260a0c509825014200940308023e, 0x1963b0f662cec3ad07320c7298050187700c17158e23d82600406e),
      (0x1aa4350a3b04713004180643a047120c809828314260940520085e, 0x1963b0f662cec3ac7700c1741cc831ca60140624c0404c56388f6e),
      (0x1aa4350a3b047130e911c49324260a4c809828014401140410044e, 0x18b3b0eb49cc931d0d320cd29c0501c9301013158020584700807e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940208022e, 0x18d3b0ed41cc831ca70140729805018560081611c0201c2600406e),
      (0x1aa4350a3b047130e911c49324260a4c509825014200940408024e, 0x18b3b0eb49cc931d0d320cd298050189301013158e23d82600406e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940208022e, 0x18d3b0ed41cc831ca70140729805018560081611c0201c2600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass8 : rowPass ([3, 14, 21, 24], [5, 3, 6, 10, 12]) := by
  refine ⟨[(0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f22bcb23a447124c909829314260940a0802a014200940308023e, 0x14b0280b49cc931caf0140f298050186d00c0d158e23d82600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f12bcb16a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f22bcb23a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831caf0140f298050186d00c0d158e23d82600406e),
      (0x1f12bcb16b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb16b06d1b0e811c48320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72bc0503ca6014062600406056388f6e),
      (0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f12bcb13a447124c909829320260a00a1004a014401140310043e, 0x14d0280d49cc931caf0140f29c0501c6d00c0d158020584700807e),
      (0x1f12bcb139447114c909829314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f12bcb16a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb13a047120c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831caf0140f29c0501c6d00c0d158020584700807e),
      (0x1f12bcb16b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb16b06d1b0e811c48320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72bc0503ca6014062600406056388f6e),
      (0x1f22bcb26a86d1a8cc0982c314260940a0802a014200940308023e, 0x14d0280d52c0a02caf0140f298050186d00c0d158e23d82600406e),
      (0x1f12bcb15b02b0b0ec11c4c320260a00a1004a014401140310043e, 0x14f0280f5340a034af0140f29c0501c6d00c0d158020584700807e),
      (0x1f12bcb15b02b0b0ec11c4c320260a00a1004a014401140410044e, 0x14f0280f5340a034af0140f29c0501c9801018158020584700807e),
      (0x1f22bcb26a86d1a8cc0982c314260940a0802a014200940408024e, 0x14d0280d52c0a02caf0140f298050189801018158e23d82600406e),
      (0x1f22bcb26a86d1a8cc0982c314260940a0802a014200940408024e, 0x14d0280d52c0a02caf0140f298050189801018158e23d82600406e),
      (0x1f12bcb16a86d1a8cc0982c314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb15b02b0b0ec11c4c320260a00a1004a014401140410044e, 0x14f0280f5340a034af0140f29c0501c9801018158020584700807e),
      (0x1f12bcb16a86d1a8cc0982c314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb139447114c909829314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca701407298050189801018158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca701407298050189801018158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca701407298050189801018158020582600406e),
      (0x1f12bcb139447114c909829314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d158020582600406e),
      (0x1f12bcb13a047120c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831caf0140f29c0501c6d00c0d158020584700807e),
      (0x1f22bcb23a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831caf0140f298050186d00c0d158e23d82600406e),
      (0x1f12bcb101060190e811c48320260a0c509825028802280520085e, 0x14b0280b1b40303507320c72bc0503ca6014062600406056388f6e),
      (0x1f12bcb13a447124c909829320260a00a1004a014401140410044e, 0x14d0280d49cc931caf0140f29c0501c9801018158020584700807e),
      (0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f22bcb23a447124c909829314260940a0802a014200940408024e, 0x14b0280b49cc931caf0140f298050189801018158e23d82600406e),
      (0x1f12bcb139447114c909829314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass9 : rowPass ([6, 9, 18, 28], [2, 5, 9, 10, 12]) := by
  refine ⟨[(0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940208022e, 0x2506c9b05500a050b40141429c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b107430e941d09354a62d4c9298a9014200940308023e, 0x24d0480d5500a05127324c72d005050a60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940208022e, 0x24d0480d5500a05053008132d005050a701407298050183000410e),
      (0x1ae4350e6a90d428ec29cac354a62d4c9298a9014200940208022e, 0x24d0480d5500a0514d0280d1cc0304cb401414298050183000410e),
      (0x1aa4350a3b107430e941d09354a62d4c8298a8014200940308023e, 0x24d0480d5500a05107320c72d005050a60140624c0404c3000410e),
      (0x1ae4350e6b10d430ec29cac354a62d4c8298a8014200940208022e, 0x2506c9b0634ec3b554028142d005050a60140624c0404c3000410e),
      (0x1ac4350c6a90d428ec29cac3a0a72a0d5298b5320a62a00520085e, 0x2506c9b0634ec3b5540281441cc831cb401414298050189301013e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940208022e, 0x2506c9b05500a05107320c72d005050a701407298050183000410e),
      (0x1aa4350a3b0a72b0e929ca935506454c941909014401140310043e, 0x24d0480d5500a050500081049cc931cb40141429c0501c9301013e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940208022e, 0x24d0480d5500a05053008132d005050a701407298050183000410e),
      (0x1ae4350e6a90d428ec29cac354a62d4c9298a9014200940208022e, 0x24d0480d5500a0514d0280d49cc931cb401414298050183000410e),
      (0x1aa4350a3b0a72b0e829ca835506454c941909014401140310043e, 0x24d0480d5500a050500081041cc831cb40141429c0501c9301013e),
      (0x1ae4350e6b10d430ec29cac354a62d4c8298a8014200940208022e, 0x2506c9b0634ec3b5540281441cc831cb401414298050183000410e),
      (0x1ac4350c6a90d428ec29cac3a0a72a0d5298b5320a62a00520085e, 0x2506c9b0634ec3b5540281441cc831cb401414298050189301013e),
      (0x1ac4350c6a90d4296c52d4c3b107430d5298b5014200940308023e, 0x24d0480d1dc0305d54028145340a034b401414298050183000410e),
      (0x1ae4350e6a90d4296e62d8e3b0a72b0d541915014401140310043e, 0x24d0480d5500a0514d0280d1c003040b40141429c0501c9301013e),
      (0x2150c0356a90d4297562d953b0a72b0d541915014401140410044e, 0x24d0480d5500a0514d0280d1c003040b40141429c0501c9301013e),
      (0x1ac4350c6a90d4296c52d4c3b107430d5298b5014200940408024e, 0x24d0480d5500a0514d0280d2d005050a60140624c0404c3000410e),
      (0x1ac4350c6a90d4296c52d4c3b107430d5298b5014200940408024e, 0x24d0480d5500a0514d0280d2d005050a60140624c0404c3000410e),
      (0x1ae4350e6a90d4296c52d4c3b0a72b0d5298b5014200940208022e, 0x24d0480d5500a0514d0280d2d005050a60140624c0404c3000410e),
      (0x1ae4350e6a90d4296e62d8e3b0a72b0d541915014401140410044e, 0x24d0480d5500a0514d0280d1c003040b40141429c0501c9301013e),
      (0x1ae4350e6a90d4296c52d4c3b0a72b0d5298b5014200940208022e, 0x24d0480d1580205954028145340a034b401414298050183000410e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940308023e, 0x24d0480d5500a0507300c132d005050a701407298050183000410e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940308023e, 0x24d0480d5500a0507300c132d005050a701407298050183000410e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940408024e, 0x2506c9b05500a050b40141429c0501ca60140624c0404c3000410e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940408024e, 0x2506c9b05500a050b40141429c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940308023e, 0x24d0480d5500a050b40141429c0501ca60140624c0404c3000410e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940408024e, 0x2506c9b05500a050b40141429c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940308023e, 0x24d0480d5500a050b40141429c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e829ca835506454c941909014401140310043e, 0x24d0480d5500a0510d320cd41cc831cb40141429c0501c9301013e),
      (0x1aa4350a3b107430e941d09354a62d4c8298a8014200940308023e, 0x24d0480d5500a0510d320cd41cc831cb401414298050183000410e),
      (0x1aa4350a3b0a72b004180643a0a72a0d5298b5320a62a00520085e, 0x2506c9b05500a0510d320cd41cc831cb401414298050189301013e),
      (0x1aa4350a3b0a72b0e929ca935506454c941909014401140410044e, 0x24d0480d5500a05127324c71c003040b40141429c0501c9301013e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940208022e, 0x24d0480d5500a05107320c72d005050a701407298050183000410e),
      (0x1aa4350a3b107430e941d09354a62d4c9298a9014200940408024e, 0x24d0480d5500a05127324c72d005050a60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940208022e, 0x24d0480d5500a050b40141429c0501ca60140624c0404c3000410e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass10 : rowPass ([6, 9, 19, 28], [6, 5, 9, 10, 12]) := by
  refine ⟨[(0x1ac4350c3b047130e511c45320260a0c509825014200940208022e, 0x1545a9742d005050a7014072980501847008070c0010402600406e),
      (0x1aa4350a3b047130e911c49324260a4c509825014200940308023e, 0x1545a97449cc931cb401414298050187700c170c0010402600406e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940208022e, 0x1545a9742d005050a7014072980501847008070c0010402600406e),
      (0x1ae4350e6a90d428ec11c4c324260a4c509825014200940208022e, 0x1545a9745356a5b4b4014142980501847008070c0010402600406e),
      (0x1aa4350a3b047130e811c48320260a0c509825014200940308023e, 0x1545a97441cc831cb401414298050187700c170c0010402600406e),
      (0x1ae4350e6b10d430ec11c4c320260a0c509825014200940208022e, 0x18d3b0ed5516a5d0b4014142980501847008070c0010402600406e),
      (0x1ac4350c6a90d428ec11c4c3a047120c809828314260940520085e, 0x18d3b0ed5516a5d107320c72d005050a60140624c0404c30304d0e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940208022e, 0x1545a9742d005050a7014072980501847008070c0010402600406e),
      (0x1aa4350a3b047130e911c49324260a4c809828014401140310043e, 0x1546a9b449cc931cb40141429c0501c7700c1711c0201c30304d0e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940208022e, 0x1545a9742d005050a7014072980501847008070c0010402600406e),
      (0x1ae4350e6a90d428ec11c4c324260a4c509825014200940208022e, 0x1545a9745356a5b4b4014142980501847008070c0010402600406e),
      (0x1aa4350a3b047130e811c48324260a4c809828014401140310043e, 0x1546a9b441cc831cb40141429c0501c7700c1711c0201c30304d0e),
      (0x1ae4350e6b10d430ec11c4c320260a0c509825014200940208022e, 0x18d3b0ed5516a5d0b4014142980501847008070c0010402600406e),
      (0x1ac4350c6a90d428ec11c4c3a047120c809828314260940520085e, 0x18d3b0ed5516a5d107320c72d005050a60140624c0404c30304d0e),
      (0x1ac4350c6a90d4296c52d4c3b047130c509825014200940308023e, 0x1545a9745356a5b4b401414298050187700c170c0010402600406e),
      (0x1ae4350e6a90d4296e62d8e3b047130c809828014401140310043e, 0x1546a9b453daa6bcb40141429c0501c7700c1711c0201c30304d0e),
      (0x2150c0356a90d4297562d953b047130c809828014401140410044e, 0x1546a9b453daa6bcb40141429c0501c930101311c0201c30304d0e),
      (0x1ac4350c6a90d4296c52d4c3b047130c509825014200940408024e, 0x1545a9745356a5b4b4014142980501893010130c0010402600406e),
      (0x1ac4350c6a90d4296c52d4c3b047130c509825014200940408024e, 0x1545a9745356a5b4b4014142980501893010130c0010402600406e),
      (0x1ae4350e6a90d4296c52d4c3b047130c509825014200940208022e, 0x1545a9745356a5b4b4014142980501847008070c0010402600406e),
      (0x1ae4350e6a90d4296e62d8e3b047130c809828014401140410044e, 0x1546a9b453daa6bcb40141429c0501c930101311c0201c30304d0e),
      (0x1ae4350e6a90d4296c52d4c3b047130c509825014200940208022e, 0x1545a9745356a5b4b4014142980501847008070c0010402600406e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940308023e, 0x1545a9742d005050a701407298050187700c170c0010402600406e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940308023e, 0x1545a9742d005050a701407298050187700c170c0010402600406e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940408024e, 0x1545a9742d005050a7014072980501893010130c0010402600406e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940408024e, 0x1545a9742d005050a7014072980501893010130c0010402600406e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940308023e, 0x1545a9742d005050a701407298050187700c170c0010402600406e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940408024e, 0x1545a9742d005050a7014072980501893010130c0010402600406e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940308023e, 0x1545a9742d005050a701407298050187700c170c0010402600406e),
      (0x1aa4350a3b047130e811c48324260a4c809828014401140310043e, 0x1546a9b441cc831cb40141429c0501c7700c1711c0201c30304d0e),
      (0x1aa4350a3b047130e811c48320260a0c509825014200940308023e, 0x1545a97441cc831cb401414298050187700c170c0010402600406e),
      (0x1aa4350a3b04713004180643a047120c809828314260940520085e, 0x1545a9741dc0305d07320c72d005050a60140624c0404c30304d0e),
      (0x1aa4350a3b047130e911c49324260a4c809828014401140410044e, 0x1546a9b449cc931cb40141429c0501c930101311c0201c30304d0e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940208022e, 0x1545a9742d005050a7014072980501847008070c0010402600406e),
      (0x1aa4350a3b047130e911c49324260a4c509825014200940408024e, 0x1545a97449cc931cb4014142980501893010130c0010402600406e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940208022e, 0x1545a9742d005050a7014072980501847008070c0010402600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass11 : rowPass ([6, 10, 17, 28], [4, 3, 9, 10, 12]) := by
  refine ⟨[(0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940208022e, 0x22f3c4ef53c0a03c37004172bc0503ca701407298050185600816e),
      (0x1aa4350a3c507444ec41d0c3a507424c9298a9014200940308023e, 0x2303c4f053c0a03c360041649cc931caf0140f298050187700c17e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c8298a8014200940208022e, 0x22f3c4ef53c0a03c38004182bc0503ca701407298050185600816e),
      (0x1ae4350e6a90d428f129cb13b0a72b0c9298a9014200940208022e, 0x22f3c4ef53c0a03d4d0280d49cc931caf0140f298050185600816e),
      (0x1aa4350a3c507444ec41d0c3a507424c8298a8014200940308023e, 0x2303c4f053c0a03c360041641cc831caf0140f298050187700c17e),
      (0x1ae4350e6b10d430f129cb13b0a72b0c8298a8014200940208022e, 0x22f3c4ef634ec3b54f0280f41cc831caf0140f298050185600816e),
      (0x1ac4350c6a90d428f129cb13b0a72b0e829ca8320a62a00520085e, 0x2303c4f0634ec3b54f0280f41cc831caf0140f298050189801018e),
      (0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940208022e, 0x22f3c4ef53c0a03caf0140f29c0501ca601406260040605600816e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c941909014401140310043e, 0x22f3c4ef53c0a03d27324c72bc0503ca7014071dc0305c5600816e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c9298a9014200940208022e, 0x22f3c4ef53c0a03caf0140f29c0501ca6014061dc0305c5600816e),
      (0x1ae4350e6a90d428f129cb13b0a72b0c9298a9014200940208022e, 0x22f3c4ef53c0a03d4d0280d2bc0503ca6014061dc0305c5600816e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c941909014401140310043e, 0x22f3c4ef53c0a03d07320c72bc0503ca7014071dc0305c5600816e),
      (0x1ae4350e6b10d430f129cb13b0a72b0c8298a8014200940208022e, 0x22f3c4ef634ec3b54f0280f2bc0503ca601406260040605600816e),
      (0x1ac4350c6a90d428f129cb13b0a72b0e829ca8320a62a00520085e, 0x2303c4f0634ec3b54f0280f41cc831caf0140f298050189801018e),
      (0x1ac4350c6a90d4296c52d4c3c507444ec41d0c014200940308023e, 0x2303c4f053c0a03d4d0280d2bc0503ca601406260040607700c17e),
      (0x1ae4350e6a90d4296e62d8e3c4a72c4ec29cac014401140310043e, 0x22f3c4ef53c0a03d4d0280d2bc0503ca7014071dc0305c5600816e),
      (0x1f12bcb16a90d4297562d953c4a72c4ec29cac014401140410044e, 0x22f3c4ef53c0a03d4d0280d2bc0503ca701407260040605600816e),
      (0x1ac4350c6a90d4296c52d4c3c507444ec41d0c014200940408024e, 0x2303c4f053c0a03d4d0280d2bc0503ca601406260040607700c17e),
      (0x1ac4350c6a90d4296c52d4c3c507444ec41d0c014200940408024e, 0x2303c4f053c0a03d4d0280d2bc0503ca601406260040607700c17e),
      (0x1ae4350e6a90d4296c52d4c3c4a72c4ec29cac014200940208022e, 0x22f3c4ef53c0a03d4d0280d2bc0503ca6014061dc0305c5600816e),
      (0x1ae4350e6a90d4296e62d8e3c4a72c4ec29cac014401140410044e, 0x22f3c4ef53c0a03d4d0280d2bc0503ca701407260040605600816e),
      (0x1ae4350e6a90d4296c52d4c3c4a72c4ec29cac014200940208022e, 0x22f3c4ef53c0a03d4d0280d2bc0503ca601406260040605600816e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c9298a9014200940308023e, 0x22f3c4ef53c0a03caf0140f29c0501ca6014061dc0305c5600816e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c8298a8014200940308023e, 0x22f3c4ef53c0a03caf0140f29c0501ca6014061dc0305c5600816e),
      (0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940408024e, 0x22f3c4ef53c0a03caf0140f29c0501ca601406260040605600816e),
      (0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940408024e, 0x22f3c4ef53c0a03caf0140f29c0501ca601406260040605600816e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c8298a8014200940308023e, 0x22f3c4ef53c0a03caf0140f29c0501ca6014061dc0305c5600816e),
      (0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940408024e, 0x22f3c4ef53c0a03caf0140f29c0501ca601406260040605600816e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c9298a9014200940308023e, 0x22f3c4ef53c0a03caf0140f29c0501ca6014061dc0305c5600816e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c941909014401140310043e, 0x22f3c4ef53c0a03d07320c72bc0503ca7014071dc0305c5600816e),
      (0x1aa4350a3c507444ec41d0c3a507424c8298a8014200940308023e, 0x2303c4f053c0a03d07320c72bc0503ca601406260040607700c17e),
      (0x1aa4350a3c4a72c4ec29cac01060190e829ca8320a62a00520085e, 0x2303c4f053c0a03c7700c1741cc831caf0140f298050189801018e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c941909014401140410044e, 0x22f3c4ef53c0a03d27324c72bc0503ca701407260040605600816e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c8298a8014200940208022e, 0x22f3c4ef53c0a03caf0140f29c0501ca601406260040605600816e),
      (0x1aa4350a3c507444ec41d0c3a507424c9298a9014200940408024e, 0x2303c4f053c0a03d27324c72bc0503ca601406260040607700c17e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c9298a9014200940208022e, 0x22f3c4ef53c0a03caf0140f29c0501ca6014061dc0305c5600816e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass12 : rowPass ([6, 10, 20, 25], [8, 3, 5, 10, 12]) := by
  refine ⟨[(0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940208022e, 0x2270440749cc931ca701407298050187798e77158020583000410e),
      (0x1aa4350a3c507444ec41d0c3a507424c9298a9014200940308023e, 0x2303c4f049cc931d0d3a0ed298050187700c1715a629d83000410e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c8298a8014200940208022e, 0x2270440741cc831ca701407298050189899278158020583000410e),
      (0x1ae4350e6a90d428f129cb13b0a72b0c9298a9014200940208022e, 0x227044075340a0350d3a0ed298050189899278158020583000410e),
      (0x1aa4350a3c507444ec41d0c3a507424c8298a8014200940308023e, 0x2303c4f0658ec3d907320c7298050187700c1715a629d83000410e),
      (0x1ae4350e6b10d430f129cb13b0a72b0c8298a8014200940208022e, 0x22704407658ec3d98d3b0ed298050187798e77158020583000410e),
      (0x1ac4350c6a90d428f129cb13b0a72b0e829ca8320a62a00520085e, 0x2303c4f0658ec3d98d3b0ed41cc831ca60140615a028589301013e),
      (0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940208022e, 0x2270440749cc931ca701407298050189801018158020583000410e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c941909014401140310043e, 0x2270440749cc931d0d320cd29c0501c7700c170de0185c5600816e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c9298a9014200940208022e, 0x2270440741cc831ca701407298050187700c17158020583000410e),
      (0x1ae4350e6a90d428f129cb13b0a72b0c9298a9014200940208022e, 0x227044075340a0350d320cd298050187700c17158020583000410e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c941909014401140310043e, 0x22704407658ec3d907320c729c0501c7700c170de0185c5600816e),
      (0x1ae4350e6b10d430f129cb13b0a72b0c8298a8014200940208022e, 0x22704407658ec3d98d3b0ed298050189801018158020583000410e),
      (0x1ac4350c6a90d428f129cb13b0a72b0e829ca8320a62a00520085e, 0x2303c4f0658ec3d98d3b0ed41cc831ca601406260040609301013e),
      (0x1ac4350c6a90d4296c52d4c3c507444ec41d0c014200940308023e, 0x2303c4f05340a0350d3a0ed2980501898010181dc0305c3000410e),
      (0x1ae4350e6a90d4296e62d8e3c4a72c4ec29cac014401140310043e, 0x227044075340a0350d320cd29c0501c7700c170de0185c5600816e),
      (0x26524c856a90d4297562d953c4a72c4ec29cac014401140410044e, 0x227044075340a0350d320cd29c0501c93010130e2018605600816e),
      (0x1ac4350c6a90d4296c52d4c3c507444ec41d0c014200940408024e, 0x2303c4f05340a0350d320cd29805018930101315a629d83000410e),
      (0x1ac4350c6a90d4296c52d4c3c507444ec41d0c014200940408024e, 0x2303c4f05340a0350d320cd29805018930101315a629d83000410e),
      (0x1ae4350e6a90d4296c52d4c3c4a72c4ec29cac014200940208022e, 0x227044075340a0350d320cd298050187700c17158020583000410e),
      (0x1ae4350e6a90d4296e62d8e3c4a72c4ec29cac014401140410044e, 0x227044075340a0350d320cd29c0501c93010130e2018605600816e),
      (0x1ae4350e6a90d4296c52d4c3c4a72c4ec29cac014200940208022e, 0x227044075340a0350d3a0ed298050189801018158020583000410e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c9298a9014200940308023e, 0x2270440744ce83cca701407298050187700c17158020583000410e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c8298a8014200940308023e, 0x2270440744cc834ca701407298050187700c17158020583000410e),
      (0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940408024e, 0x2270440762cec3aca701407298050189301013158020583000410e),
      (0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940408024e, 0x227044074cce93cca701407298050189301013158020583000410e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c8298a8014200940308023e, 0x2270440744cc834ca701407298050187700c17158020583000410e),
      (0x1ac4350c3c4a72c4ec29cac3a0a72a0c8298a8014200940408024e, 0x227044074ccc934ca701407298050189301013158020583000410e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c9298a9014200940308023e, 0x2270440744ce83cca701407298050187700c17158020583000410e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c941909014401140310043e, 0x22704407658ec3d907320c729c0501c7700c170de0185c5600816e),
      (0x1aa4350a3c507444ec41d0c3a507424c8298a8014200940308023e, 0x2303c4f0658ec3d907320c72980501898010181dc0305c3000410e),
      (0x1aa4350a3c4a72c4ec29cac01060190e829ca8320a62a00520085e, 0x2303c4f0658ec3d87700c1741cc831ca601406260040609301013e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c941909014401140410044e, 0x2270440749cc931d0d320cd29c0501c93010130e2018605600816e),
      (0x1aa4350a3c4a72c4ec29cac3a4a72a4c8298a8014200940208022e, 0x2270440741cc831ca701407298050189801018158020583000410e),
      (0x1aa4350a3c507444ec41d0c3a507424c9298a9014200940408024e, 0x2303c4f049cc931d0d320cd29805018930101315a629d83000410e),
      (0x1aa4350a3c4a72c4ec29cac3a0a72a0c9298a9014200940208022e, 0x2270440741cc831ca701407298050187700c17158020583000410e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass13 : rowPass ([6, 11, 17, 28], [6, 3, 9, 10, 12]) := by
  refine ⟨[(0x1ac4350c3b047130e511c45320260a0c509825014200940208022e, 0x14f5a96f2bc0503ca7014072980501847008070c0010402600406e),
      (0x1aa4350a3b047130e911c49324260a4c509825014200940308023e, 0x14f5a96f49cc931caf0140f298050187700c170c0010402600406e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940208022e, 0x14f5a96f2bc0503ca7014072980501847008070c0010402600406e),
      (0x1ae4350e6a90d428ec11c4c324260a4c509825014200940208022e, 0x14f5a96f5356a5b4af0140f2980501847008070c0010402600406e),
      (0x1aa4350a3b047130e811c48320260a0c509825014200940308023e, 0x14f5a96f41cc831caf0140f298050187700c170c0010402600406e),
      (0x1ae4350e6b10d430ec11c4c320260a0c509825014200940208022e, 0x18d3b0ed53d6a5bcaf0140f2980501847008070c0010402600406e),
      (0x1ac4350c6a90d428ec11c4c3a047120c809828314260940520085e, 0x18d3b0ed53d6a5bd07320c72bc0503ca60140624c0404c30304d0e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940208022e, 0x14f5a96f2bc0503ca7014072980501847008070c0010402600406e),
      (0x1aa4350a3b047130e911c49324260a4c809828014401140310043e, 0x14f6a9af49cc931caf0140f29c0501c7700c1711c0201c30304d0e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940208022e, 0x14f5a96f2bc0503ca7014072980501847008070c0010402600406e),
      (0x1ae4350e6a90d428ec11c4c324260a4c509825014200940208022e, 0x14f5a96f5356a5b4af0140f2980501847008070c0010402600406e),
      (0x1aa4350a3b047130e811c48324260a4c809828014401140310043e, 0x14f6a9af41cc831caf0140f29c0501c7700c1711c0201c30304d0e),
      (0x1ae4350e6b10d430ec11c4c320260a0c509825014200940208022e, 0x18d3b0ed53d6a5bcaf0140f2980501847008070c0010402600406e),
      (0x1ac4350c6a90d428ec11c4c3a047120c809828314260940520085e, 0x18d3b0ed53d6a5bd07320c72bc0503ca60140624c0404c30304d0e),
      (0x1ac4350c6a90d4296c52d4c3b047130c509825014200940308023e, 0x14f5a96f5356a5b4af0140f298050187700c170c0010402600406e),
      (0x1ae4350e6a90d4296e62d8e3b047130c809828014401140310043e, 0x1546a9b453daa6bcaf0140f29c0501c7700c1711c0201c30304d0e),
      (0x1f12bcb16a90d4297562d953b047130c809828014401140410044e, 0x1546a9b453daa6bcaf0140f29c0501c930101311c0201c30304d0e),
      (0x1ac4350c6a90d4296c52d4c3b047130c509825014200940408024e, 0x14f5a96f5356a5b4af0140f2980501893010130c0010402600406e),
      (0x1ac4350c6a90d4296c52d4c3b047130c509825014200940408024e, 0x14f5a96f5356a5b4af0140f2980501893010130c0010402600406e),
      (0x1ae4350e6a90d4296c52d4c3b047130c509825014200940208022e, 0x14f5a96f5356a5b4af0140f2980501847008070c0010402600406e),
      (0x1ae4350e6a90d4296e62d8e3b047130c809828014401140410044e, 0x1546a9b453daa6bcaf0140f29c0501c930101311c0201c30304d0e),
      (0x1ae4350e6a90d4296c52d4c3b047130c509825014200940208022e, 0x14f5a96f5356a5b4af0140f2980501847008070c0010402600406e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940308023e, 0x14f5a96f2bc0503ca701407298050187700c170c0010402600406e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940308023e, 0x14f5a96f2bc0503ca701407298050187700c170c0010402600406e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940408024e, 0x14f5a96f2bc0503ca7014072980501893010130c0010402600406e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940408024e, 0x14f5a96f2bc0503ca7014072980501893010130c0010402600406e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940308023e, 0x14f5a96f2bc0503ca701407298050187700c170c0010402600406e),
      (0x1ac4350c3b047130e511c45320260a0c509825014200940408024e, 0x14f5a96f2bc0503ca7014072980501893010130c0010402600406e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940308023e, 0x14f5a96f2bc0503ca701407298050187700c170c0010402600406e),
      (0x1aa4350a3b047130e811c48324260a4c809828014401140310043e, 0x14f6a9af41cc831caf0140f29c0501c7700c1711c0201c30304d0e),
      (0x1aa4350a3b047130e811c48320260a0c509825014200940308023e, 0x14f5a96f41cc831caf0140f298050187700c170c0010402600406e),
      (0x1aa4350a3b04713004180643a047120c809828314260940520085e, 0x14f5a96f1dc0305d07320c72bc0503ca60140624c0404c30304d0e),
      (0x1aa4350a3b047130e911c49324260a4c809828014401140410044e, 0x14f6a9af49cc931caf0140f29c0501c930101311c0201c30304d0e),
      (0x1aa4350a3b047130e511c45320260a0c509825014200940208022e, 0x14f5a96f2bc0503ca7014072980501847008070c0010402600406e),
      (0x1aa4350a3b047130e911c49324260a4c509825014200940408024e, 0x14f5a96f49cc931caf0140f2980501893010130c0010402600406e),
      (0x1aa4350a3b047130e511c45324260a4c509825014200940208022e, 0x14f5a96f2bc0503ca7014072980501847008070c0010402600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass14 : rowPass ([6, 11, 21, 24], [6, 3, 5, 10, 12]) := by
  refine ⟨[(0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070c0010402600406e),
      (0x1f22bcb23a447124c909829314260940a0802a014200940308023e, 0x14b0280b49cc931caf0140f298050186d00c0d0c0010402600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070c0010402600406e),
      (0x1f12bcb16a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f2980501847008070c0010402600406e),
      (0x1f22bcb23a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831caf0140f298050186d00c0d0c0010402600406e),
      (0x1f12bcb16b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02caf0140f2980501847008070c0010402600406e),
      (0x1f12bcb16b06d1b0e811c48320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72bc0503ca60140624c0404c30304d0e),
      (0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070c0010402600406e),
      (0x1f12bcb13a447124c909829320260a00a1004a014401140310043e, 0x14d0280d49cc931caf0140f29c0501c6d00c0d11c0201c30304d0e),
      (0x1f12bcb139447114c909829314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070c0010402600406e),
      (0x1f12bcb16a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f2980501847008070c0010402600406e),
      (0x1f12bcb13a047120c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831caf0140f29c0501c6d00c0d11c0201c30304d0e),
      (0x1f12bcb16b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02caf0140f2980501847008070c0010402600406e),
      (0x1f12bcb16b06d1b0e811c48320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72bc0503ca60140624c0404c30304d0e),
      (0x1f22bcb26a86d1a8cc0982c314260940a0802a014200940308023e, 0x14d0280d52c0a02caf0140f298050186d00c0d0c0010402600406e),
      (0x1f12bcb15b02b0b0ec11c4c320260a00a1004a014401140310043e, 0x154028145340a034af0140f29c0501c6d00c0d11c0201c30304d0e),
      (0x1f12bcb15b02b0b0ec11c4c320260a00a1004a014401140410044e, 0x154028145340a034af0140f29c0501c930101311c0201c30304d0e),
      (0x1f22bcb26a86d1a8cc0982c314260940a0802a014200940408024e, 0x14d0280d52c0a02caf0140f2980501893010130c0010402600406e),
      (0x1f22bcb26a86d1a8cc0982c314260940a0802a014200940408024e, 0x14d0280d52c0a02caf0140f2980501893010130c0010402600406e),
      (0x1f12bcb16a86d1a8cc0982c314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f2980501847008070c0010402600406e),
      (0x1f12bcb15b02b0b0ec11c4c320260a00a1004a014401140410044e, 0x154028145340a034af0140f29c0501c930101311c0201c30304d0e),
      (0x1f12bcb16a86d1a8cc0982c314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f2980501847008070c0010402600406e),
      (0x1f12bcb139447114c909829314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d0c0010402600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d0c0010402600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca7014072980501893010130c0010402600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca7014072980501893010130c0010402600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d0c0010402600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca7014072980501893010130c0010402600406e),
      (0x1f12bcb139447114c909829314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d0c0010402600406e),
      (0x1f12bcb13a047120c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831caf0140f29c0501c6d00c0d11c0201c30304d0e),
      (0x1f22bcb23a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831caf0140f298050186d00c0d0c0010402600406e),
      (0x1f12bcb101060190e811c48320260a0c509825028802280520085e, 0x14b0280b1b40303507320c72bc0503ca60140624c0404c30304d0e),
      (0x1f12bcb13a447124c909829320260a00a1004a014401140410044e, 0x14d0280d49cc931caf0140f29c0501c930101311c0201c30304d0e),
      (0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070c0010402600406e),
      (0x1f22bcb23a447124c909829314260940a0802a014200940408024e, 0x14b0280b49cc931caf0140f2980501893010130c0010402600406e),
      (0x1f12bcb139447114c909829314260940a0802a014200940208022e, 0x14b0280b2bc0503ca7014072980501847008070c0010402600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass15 : rowPass ([7, 9, 18, 28], [3, 5, 9, 10, 12]) := by
  refine ⟨[(0x16a0ac2a39447114d509835320260a0c509825014200940208022e, 0x2506c9b02d005050a7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3a447124d509835324260a4c509825014200940308023e, 0x24f6c9af49cc931cb401414298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114d509835320260a0c509825014200940208022e, 0x24f6c9af2d005050a7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8d509835324260a4c509825014200940208022e, 0x24f6c9af5340a034b4014142980501847008070ac0102c2600406e),
      (0x16a0ac2a3a047120d509835320260a0c509825014200940308023e, 0x24f6c9af41cc831cb401414298050186d00c0d0ac0102c2600406e),
      (0x1ac1b46c5a82b0a8d509835320260a0c509825014200940208022e, 0x2506c9b0634ec3b4b4014142980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8e811c48354260d4c809828314260940520085e, 0x2506c9b0634ec3b507320c72d005050a60140624c0404c2b304cbe),
      (0x16a0ac2a39447114d509835320260a0c509825014200940208022e, 0x2506c9b02d005050a7014072980501847008070ac0102c2600406e),
      (0x16c0ac2c3a447124d509835324260a4c809828014401140310043e, 0x24f6c9af49cc931cb40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a39447114d509835324260a4c509825014200940208022e, 0x24f6c9af2d005050a7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8d509835324260a4c509825014200940208022e, 0x24f6c9af5340a034b4014142980501847008070ac0102c2600406e),
      (0x16c0ac2c3a047120d509835324260a4c809828014401140310043e, 0x24f6c9af41cc831cb40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x1ac1b46c5a82b0a8d509835320260a0c509825014200940208022e, 0x2506c9b0634ec3b4b4014142980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8e811c48354260d4c809828314260940520085e, 0x2506c9b0634ec3b507320c72d005050a60140624c0404c2b304cbe),
      (0x1aa1b46a5b02b0b16a0ac2a354260d4c509825014200940308023e, 0x24f6c9af5340a034b401414298050186d00c0d0ac0102c2600406e),
      (0x1ae1b46e5b82b0b96c0ac2c354260d4c809828014401140310043e, 0x24f6c9af5340a034b40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x2150c0355d42b0d56c0ac2c354260d4c809828014401140410044e, 0x24f6c9af5340a034b40141429c0501c930101311c0201c2b304cbe),
      (0x1aa1b46a5b02b0b16a0ac2a354260d4c509825014200940408024e, 0x24f6c9af5340a034b4014142980501893010130ac0102c2600406e),
      (0x1aa1b46a5b02b0b16a0ac2a354260d4c509825014200940408024e, 0x24f6c9af5340a034b4014142980501893010130ac0102c2600406e),
      (0x1aa1b46a5b02b0b16a0ac2a354260d4c509825014200940208022e, 0x24f6c9af5340a034b4014142980501847008070ac0102c2600406e),
      (0x1ae1b46e5b82b0b96c0ac2c354260d4c809828014401140410044e, 0x24f6c9af5340a034b40141429c0501c930101311c0201c2b304cbe),
      (0x1aa1b46a5b02b0b16a0ac2a354260d4c509825014200940208022e, 0x24f6c9af5340a034b4014142980501847008070ac0102c2600406e),
      (0x16a0ac2a39447114d509835324260a4c509825014200940308023e, 0x24f6c9af2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114d509835320260a0c509825014200940308023e, 0x24f6c9af2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114d509835320260a0c509825014200940408024e, 0x2506c9b02d005050a7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114d509835320260a0c509825014200940408024e, 0x2506c9b02d005050a7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114d509835320260a0c509825014200940308023e, 0x24f6c9af2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114d509835320260a0c509825014200940408024e, 0x2506c9b02d005050a7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114d509835324260a4c509825014200940308023e, 0x24f6c9af2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16c0ac2c3a047120d509835324260a4c809828014401140310043e, 0x24f6c9af41cc831cb40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a3a047120d509835320260a0c509825014200940308023e, 0x24f6c9af41cc831cb401414298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a01060190e811c48354260d4c809828314260940520085e, 0x2506c9b01b40303507320c72d005050a60140624c0404c2b304cbe),
      (0x16c0ac2c3a447124d509835324260a4c809828014401140410044e, 0x24f6c9af49cc931cb40141429c0501c930101311c0201c2b304cbe),
      (0x16a0ac2a39447114d509835320260a0c509825014200940208022e, 0x24f6c9af2d005050a7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3a447124d509835324260a4c509825014200940408024e, 0x24f6c9af49cc931cb4014142980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114d509835324260a4c509825014200940208022e, 0x24f6c9af2d005050a7014072980501847008070ac0102c2600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass16 : rowPass ([7, 10, 17, 28], [5, 3, 9, 10, 12]) := by
  refine ⟨[(0x16a0ac2a3c447144e511c45320260a0c509825014200940208022e, 0x22f3c4ef2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3c447144e911c49324260a4c509825014200940308023e, 0x2303c4f049cc931caf0140f298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940208022e, 0x22f3c4ef2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8f111c51324260a4c509825014200940208022e, 0x22f3c4ef5340a034af0140f2980501847008070ac0102c2600406e),
      (0x16a0ac2a3c447144e811c48320260a0c509825014200940308023e, 0x2303c4f041cc831caf0140f298050186d00c0d0ac0102c2600406e),
      (0x1ac1b46c5a82b0a8f111c51320260a0c509825014200940208022e, 0x22f3c4ef634ec3b4af0140f2980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8f111c513a047120c809828314260940520085e, 0x2303c4f0634ec3b507320c72bc0503ca601406260040602b304cbe),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940208022e, 0x22f3c4ef2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x16c0ac2c3c447144e911c49324260a4c809828014401140310043e, 0x22f3c4ef49cc931caf0140f29c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a3c447144e511c45324260a4c509825014200940208022e, 0x22f3c4ef2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8f111c51324260a4c509825014200940208022e, 0x22f3c4ef5340a034af0140f2980501847008070ac0102c2600406e),
      (0x16c0ac2c3c447144e811c48324260a4c809828014401140310043e, 0x22f3c4ef41cc831caf0140f29c0501c6d00c0d11c0201c2b304cbe),
      (0x1ac1b46c5a82b0a8f111c51320260a0c509825014200940208022e, 0x22f3c4ef634ec3b4af0140f2980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8f111c513a047120c809828314260940520085e, 0x2303c4f0634ec3b507320c72bc0503ca601406260040602b304cbe),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940308023e, 0x2303c4f05340a034af0140f298050186d00c0d0ac0102c2600406e),
      (0x1ae1b46e5b82b0b96c0ac2c3c447144c809828014401140310043e, 0x22f3c4ef5340a034af0140f29c0501c6d00c0d11c0201c2b304cbe),
      (0x1f12bcb15d42b0d56c0ac2c3c447144c809828014401140410044e, 0x22f3c4ef5340a034af0140f29c0501c980101811c0201c2b304cbe),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940408024e, 0x2303c4f05340a034af0140f2980501898010180ac0102c2600406e),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940408024e, 0x2303c4f05340a034af0140f2980501898010180ac0102c2600406e),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940208022e, 0x22f3c4ef5340a034af0140f2980501847008070ac0102c2600406e),
      (0x1ae1b46e5b82b0b96c0ac2c3c447144c809828014401140410044e, 0x22f3c4ef5340a034af0140f29c0501c980101811c0201c2b304cbe),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940208022e, 0x22f3c4ef5340a034af0140f2980501847008070ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45324260a4c509825014200940308023e, 0x22f3c4ef2bc0503ca701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940308023e, 0x22f3c4ef2bc0503ca701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940408024e, 0x22f3c4ef2bc0503ca7014072980501898010180ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940408024e, 0x22f3c4ef2bc0503ca7014072980501898010180ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940308023e, 0x22f3c4ef2bc0503ca701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940408024e, 0x22f3c4ef2bc0503ca7014072980501898010180ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45324260a4c509825014200940308023e, 0x22f3c4ef2bc0503ca701407298050186d00c0d0ac0102c2600406e),
      (0x16c0ac2c3c447144e811c48324260a4c809828014401140310043e, 0x22f3c4ef41cc831caf0140f29c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a3c447144e811c48320260a0c509825014200940308023e, 0x2303c4f041cc831caf0140f298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c44714404180643a047120c809828314260940520085e, 0x2303c4f01b40303507320c72bc0503ca601406260040602b304cbe),
      (0x16c0ac2c3c447144e911c49324260a4c809828014401140410044e, 0x22f3c4ef49cc931caf0140f29c0501c980101811c0201c2b304cbe),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940208022e, 0x22f3c4ef2bc0503ca7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3c447144e911c49324260a4c509825014200940408024e, 0x2303c4f049cc931caf0140f2980501898010180ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45324260a4c509825014200940208022e, 0x22f3c4ef2bc0503ca7014072980501847008070ac0102c2600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass17 : rowPass ([7, 10, 20, 25], [9, 3, 5, 10, 12]) := by
  refine ⟨[(0x16a0ac2a3c447144e511c45320260a0c509825014200940208022e, 0x22f3c4ef49cc931ca7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3c447144e911c49324260a4c509825014200940308023e, 0x2303c4f049cc931d0d3a0ed298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940208022e, 0x22f3c4ef41cc831ca7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8f111c51324260a4c509825014200940208022e, 0x22f3c4ef5340a0350d3a0ed2980501847008070ac0102c2600406e),
      (0x16a0ac2a3c447144e811c48320260a0c509825014200940308023e, 0x2303c4f0658ec3d907320c7298050186d00c0d0ac0102c2600406e),
      (0x1ac1b46c5a82b0a8f111c51320260a0c509825014200940208022e, 0x22f3c4ef658ec3d98d3b0ed2980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8f111c513a047120c809828314260940520085e, 0x2303c4f0658ec3d98d3b0ed41cc831ca60140624c0404c2b304cbe),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940208022e, 0x22f3c4ef49cc931ca7014072980501847008070ac0102c2600406e),
      (0x16c0ac2c3c447144e911c49324260a4c809828014401140310043e, 0x22f3c4ef49cc931d0d320cd29c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a3c447144e511c45324260a4c509825014200940208022e, 0x22f3c4ef41cc831ca7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8f111c51324260a4c509825014200940208022e, 0x22f3c4ef5340a0350d320cd2980501847008070ac0102c2600406e),
      (0x16c0ac2c3c447144e811c48324260a4c809828014401140310043e, 0x22f3c4ef658ec3d907320c729c0501c6d00c0d11c0201c2b304cbe),
      (0x1ac1b46c5a82b0a8f111c51320260a0c509825014200940208022e, 0x22f3c4ef658ec3d98d3b0ed2980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8f111c513a047120c809828314260940520085e, 0x2303c4f0658ec3d98d3b0ed41cc831ca60140624c0404c2b304cbe),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940308023e, 0x2303c4f05340a0350d3a0ed298050186d00c0d0ac0102c2600406e),
      (0x1ae1b46e5b82b0b96c0ac2c3c447144c809828014401140310043e, 0x22f3c4ef5340a0350d320cd29c0501c6d00c0d11c0201c2b304cbe),
      (0x26524c855d42b0d56c0ac2c3c447144c809828014401140410044e, 0x22f3c4ef5340a0350d320cd29c0501c930101311c0201c2b304cbe),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940408024e, 0x2303c4f05340a0350d320cd2980501893010130ac0102c2600406e),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940408024e, 0x2303c4f05340a0350d320cd2980501893010130ac0102c2600406e),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940208022e, 0x22f3c4ef5340a0350d320cd2980501847008070ac0102c2600406e),
      (0x1ae1b46e5b82b0b96c0ac2c3c447144c809828014401140410044e, 0x22f3c4ef5340a0350d320cd29c0501c930101311c0201c2b304cbe),
      (0x1aa1b46a5b02b0b16a0ac2a3c447144c509825014200940208022e, 0x22f3c4ef5340a0350d3a0ed2980501847008070ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45324260a4c509825014200940308023e, 0x22f3c4ef44ce83cca701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940308023e, 0x22f3c4ef44cc834ca701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940408024e, 0x22f3c4ef62cec3aca7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940408024e, 0x22f3c4ef4cce93cca7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940308023e, 0x22f3c4ef44cc834ca701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940408024e, 0x22f3c4ef4ccc934ca7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45324260a4c509825014200940308023e, 0x22f3c4ef44ce83cca701407298050186d00c0d0ac0102c2600406e),
      (0x16c0ac2c3c447144e811c48324260a4c809828014401140310043e, 0x22f3c4ef658ec3d907320c729c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a3c447144e811c48320260a0c509825014200940308023e, 0x2303c4f0658ec3d907320c7298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a3c44714404180643a047120c809828314260940520085e, 0x2303c4f0658ec3d86d00c0d41cc831ca60140624c0404c2b304cbe),
      (0x16c0ac2c3c447144e911c49324260a4c809828014401140410044e, 0x22f3c4ef49cc931d0d320cd29c0501c930101311c0201c2b304cbe),
      (0x16a0ac2a3c447144e511c45320260a0c509825014200940208022e, 0x22f3c4ef41cc831ca7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3c447144e911c49324260a4c509825014200940408024e, 0x2303c4f049cc931d0d320cd2980501893010130ac0102c2600406e),
      (0x16a0ac2a3c447144e511c45324260a4c509825014200940208022e, 0x22f3c4ef41cc831ca7014072980501847008070ac0102c2600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass18 : rowPass ([9, 14, 18, 20], [1, 6, 10, 3, 12]) := by
  refine ⟨[(0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940208022e, 0x15402814434c8334b40141429c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b107430e941d09354a62d4c9298a9014200940308023e, 0x154028144ccc934d27324c72d005050a60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940208022e, 0x1540281449cc931d07320c72d005050a701407298050183000410e),
      (0x1ae4350e6a90d428ec29cac354a62d4c9298a9014200940208022e, 0x154028145340a03533324d349cc931cb401414298050183000410e),
      (0x1aa4350a3b107430e941d09354a62d4c8298a8014200940308023e, 0x15402814434c833507320c72d005050a60140624c0404c3000410e),
      (0x1ae4350e6b10d430ec29cac354a62d4c8298a8014200940208022e, 0x18d3b0ed5500a0510d320cd2d005050a60140624c0404c3000410e),
      (0x1ac4350c6a90d428ec29cac3a0a72a0d5298b5320a62a00520085e, 0x18d3b0ed5500a0510d320cd41cc831cb401414298050189301013e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940208022e, 0x15402814434c833507320c72d005050a701407298050183000410e),
      (0x1aa4350a3b0a72b0e929ca935506454c941909014401140310043e, 0x154028144ccc934c500081049cc931cb40141429c0501c9301013e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940208022e, 0x1540281414c0204d07320c72d005050a701407298050183000410e),
      (0x1ae4350e6a90d428ec29cac354a62d4c9298a9014200940208022e, 0x154028145340a03533324d349cc931cb401414298050183000410e),
      (0x1aa4350a3b0a72b0e829ca835506454c941909014401140310043e, 0x15402814434c8334500081041cc831cb40141429c0501c9301013e),
      (0x1ae4350e6b10d430ec29cac354a62d4c8298a8014200940208022e, 0x18d3b0ed5500a0510d320cd41cc831cb401414298050183000410e),
      (0x1ac4350c6a90d428ec29cac3a0a72a0d5298b5320a62a00520085e, 0x18d3b0ed5500a0510d320cd41cc831cb401414298050189301013e),
      (0x1ac4350c6a90d4296c52d4c3b107430d5298b5014200940308023e, 0x6700c070d80105954028145340a034b401414298050183000410e),
      (0x1ae4350e6a90d4296e62d8e3b0a72b0d541915014401140310043e, 0x6d00c0d1580205954028145340a034b40141429c0501c9301013e),
      (0x26524c856a90d4297562d953b0a72b0d541915014401140410044e, 0x38806181580205954028145340a034b40141429c0501c9301013e),
      (0x1ac4350c6a90d4296c52d4c3b107430d5298b5014200940408024e, 0x36004165500a0514d0280d2d005050a60140624c0404c3000410e),
      (0x1ac4350c6a90d4296c52d4c3b107430d5298b5014200940408024e, 0x36004165500a0514d0280d2d005050a60140624c0404c3000410e),
      (0x1ae4350e6a90d4296c52d4c3b0a72b0d5298b5014200940208022e, 0x37004175500a0514d0280d2d005050a60140624c0404c3000410e),
      (0x1ae4350e6a90d4296e62d8e3b0a72b0d541915014401140410044e, 0x38806181580205954028145340a034b40141429c0501c9301013e),
      (0x1ae4350e6a90d4296c52d4c3b0a72b0d5298b5014200940208022e, 0x47008070e00106154028145340a034b401414298050183000410e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940308023e, 0x36004165500a0510d3a0ed2d005050a701407298050183000410e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940308023e, 0x36004165500a0510d320cd2d005050a701407298050183000410e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940408024e, 0x15402814434c8334b40141429c0501ca60140624c0404c3000410e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940408024e, 0x15402814434c8334b40141429c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940308023e, 0x15402814434c8334b40141429c0501ca60140624c0404c3000410e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940408024e, 0x15402814434c8334b40141429c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940308023e, 0x15402814434e83b4b40141429c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e829ca835506454c941909014401140310043e, 0x36806165500a0510d320cd41cc831cb40141429c0501c9301013e),
      (0x1aa4350a3b107430e941d09354a62d4c8298a8014200940308023e, 0x36004165500a0510d320cd41cc831cb401414298050183000410e),
      (0x1aa4350a3b0a72b004180643a0a72a0d5298b5320a62a00520085e, 0x36806165500a0510d320cd41cc831cb401414298050189301013e),
      (0x1aa4350a3b0a72b0e929ca935506454c941909014401140410044e, 0x154028144ccc934c500081049cc931cb40141429c0501c9301013e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940208022e, 0x1540281449cc931d07320c72d005050a701407298050183000410e),
      (0x1aa4350a3b107430e941d09354a62d4c9298a9014200940408024e, 0x154028144ccc934d27324c72d005050a60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940208022e, 0x1540281441cc831cb40141429c0501ca60140624c0404c3000410e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass19 : rowPass ([9, 14, 18, 21], [9, 6, 10, 3, 12]) := by
  refine ⟨[(0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80208022e, 0x10d320cd2d0c5350af314cf29cc531c7768db7158020582b0040be),
      (0x1a81b4683b107430e941d09354a62d4c9298a9028200a80308023e, 0x133324d349cc931cb4314d42bcc533c6d00c0d159a26d82b0040be),
      (0x1a81b4683b0a72b0e929ca9354a62d4c8298a8028200a80208022e, 0x107320c72d0c5350af314cf29cc531c6d00c0d158020582b0040be),
      (0x1aa1b46a6a06d1a0ec29cac354a62d4c9298a9028200a80208022e, 0x14d0280d4ccc934cb4314d42bcc533c6d00c0d158020582b0040be),
      (0x1a81b4683b107430e941d09354a62d4c8298a8028200a80308023e, 0x10d320cd41cc831cb4314d42bcc533c6d00c0d159a26d82b0040be),
      (0x1ac1b46c6a06d1a0ec29cac354a62d4c8298a8028200a80208022e, 0x18d3b0ed434c8334b4314d42bcc533c7768db7158020582b0040be),
      (0x1ac1b46c6a06d1a0ec29cac3a0a72a0d5298b5320a62a00a2008ae, 0x18d3b0ed434c833507320c72d0c5350af314cf24c0404c7768db7e),
      (0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80208022e, 0x10d320cd2d0c5350af314cf29cc531c7768db7158020582b0040be),
      (0x1a81b4683b0a72b0e929ca935506454c941909028401280310043e, 0x133324d349cc931cb4394f42bce53bc6d00c0d0dd615dc5600816e),
      (0x1a81b4683b0a72b0e829ca8354a62d4c9298a9028200a80208022e, 0x107320c72d0c5350af314cf29cc531c7700c17158020582b0040be),
      (0x1aa1b46a6a06d1a0ec29cac354a62d4c9298a9028200a80208022e, 0x14d0280d4ccc934cb4314d42bcc533c7700c17158020582b0040be),
      (0x1a81b4683b0a72b0e829ca835506454c941909028401280310043e, 0x10d320cd41cc831cb4394f42bce53bc6d00c0d0dd615dc5600816e),
      (0x1ac1b46c6a06d1a0ec29cac354a62d4c8298a8028200a80208022e, 0x18d3b0ed434c8334b4314d42bcc533c7768db7158020582b0040be),
      (0x1ac1b46c6a06d1a0ec29cac3a0a72a0d5298b5320a62a00a2008ae, 0x18d3b0ed434c833507320c72d0c5350af314cf24c0404c7768db7e),
      (0x1aa1b46a6a06d1a16c0ac2c3b107430d5298b5028200a80308023e, 0x154028145340a034b4314d42bcc533c6d00c0d159a26d82b0040be),
      (0x1ae1b46e6a06d1a16c0ac2c3b0a72b0d541915028401280310043e, 0x154028145340a034b4394f42bce53bc6d00c0d0dd615dc5600816e),
      (0x26524c856a06d1a16c0ac2c3b0a72b0d541915028401280410044e, 0x154028145340a034b4394f42bce53bc93010130e1615e05600816e),
      (0x1aa1b46a6a06d1a16c0ac2c3b107430d5298b5028200a80408024e, 0x154028145340a034b4314d42bcc533c930101315a629d82b0040be),
      (0x1aa1b46a6a06d1a16c0ac2c3b107430d5298b5028200a80408024e, 0x154028145340a034b4314d42bcc533c930101315a629d82b0040be),
      (0x1aa1b46a6a06d1a16c0ac2c3b0a72b0d5298b5028200a80208022e, 0x154028145340a034b4314d42bcc533c7700c17158020582b0040be),
      (0x1ae1b46e6a06d1a16c0ac2c3b0a72b0d541915028401280410044e, 0x154028145340a034b4394f42bce53bc93010130e1615e05600816e),
      (0x1aa1b46a6a06d1a16c0ac2c3b0a72b0d5298b5028200a80208022e, 0x154028145340a034b4314d42bcc533c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c9298a9028200a80308023e, 0x10d3a0ed2d0c5350af314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e929ca9354a62d4c8298a8028200a80308023e, 0x10d320cd2d0c5350af314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80408024e, 0x10d320cd2d0c5350af314cf29cc531c9301013158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80408024e, 0x10d320cd2d0c5350af314cf29cc531c9301013158020582b0040be),
      (0x1a81b4683b0a72b0e929ca9354a62d4c8298a8028200a80308023e, 0x10d320cd2d0c5350af314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80408024e, 0x10d320cd2d0c5350af314cf29cc531c9301013158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c9298a9028200a80308023e, 0x10d3a0ed2d0c5350af314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e829ca835506454c941909028401280310043e, 0x10d320cd41cc831cb4394f42bce53bc6d00c0d0dd615dc5600816e),
      (0x1a81b4683b107430e941d09354a62d4c8298a8028200a80308023e, 0x10d320cd41cc831cb4314d42bcc533c6d00c0d159a26d82b0040be),
      (0x1a81b4683b0a72b004180643a0a72a0d5298b5320a62a00a2008ae, 0x10d320cd1b40303507320c72d0c5350af314cf24c0404c7768db7e),
      (0x1a81b4683b0a72b0e929ca935506454c941909028401280410044e, 0x133324d349cc931cb4394f42bce53bc93010130e1615e05600816e),
      (0x1a81b4683b0a72b0e929ca9354a62d4c8298a8028200a80208022e, 0x107320c72d0c5350af314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b107430e941d09354a62d4c9298a9028200a80408024e, 0x133324d349cc931cb4314d42bcc533c930101315a629d82b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c9298a9028200a80208022e, 0x107320c72d0c5350af314cf29cc531c7700c17158020582b0040be)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass20 : rowPass ([10, 12, 17, 22], [4, 9, 10, 3, 12]) := by
  refine ⟨[(0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940208022e, 0x14f0280f434c833507320c72bc0503ca701407298050185600816e),
      (0x17552d553c507444e941d09354a62d4c9298a9014200940308023e, 0x14f0280f4ccc934c360041649cc931caf0140f298050187700c17e),
      (0x17552d553c4a72c4e929ca9354a62d4c8298a8014200940208022e, 0x14f0280f0ac0102d07320c72bc0503ca701407298050185600816e),
      (0x1aa4350a5d54b554f129cb1354a62d4c9298a9014200940208022e, 0x14f0280f5340a03533324d349cc931caf0140f298050185600816e),
      (0x17552d553c507444e941d09354a62d4c8298a8014200940308023e, 0x14f0280f434c8334360041641cc831caf0140f298050187700c17e),
      (0x1ac4350c5d54b554f129cb1354a62d4c8298a8014200940208022e, 0x18d3b0ed53c0a03d0d320cd41cc831caf0140f298050185600816e),
      (0x1ac4350c5d54b554f129cb13a0a72a0d5298b5320a62a00520085e, 0x18d3b0ed53c0a03d0d320cd41cc831caf0140f298050189801018e),
      (0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940208022e, 0x14f0280f434c8334af0140f29c0501ca601406260040605600816e),
      (0x17562d953c4a72c4e929ca935506454c941909014401140310043e, 0x14f0280f4ccc934d27324c72bc0503ca7014071dc0305c5600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c9298a9014200940208022e, 0x14f0280f41cc831caf0140f29c0501ca6014061dc0305c5600816e),
      (0x1aa4350a5d54b554f129cb1354a62d4c9298a9014200940208022e, 0x14f0280f5340a03533324d32bc0503ca6014061dc0305c5600816e),
      (0x17562d953c4a72c4e829ca835506454c941909014401140310043e, 0x14f0280f434c833507320c72bc0503ca7014071dc0305c5600816e),
      (0x1ac4350c5d54b554f129cb1354a62d4c8298a8014200940208022e, 0x18d3b0ed53c0a03d0d320cd2bc0503ca601406260040605600816e),
      (0x1ac4350c5d54b554f129cb13a0a72a0d5298b5320a62a00520085e, 0x18d3b0ed53c0a03d0d320cd41cc831caf0140f298050189801018e),
      (0x1aa4350a5d54b5556c52d4c3c507444d5298b5014200940308023e, 0x300041053c0a03d4d0280d2bc0503ca601406260040607700c17e),
      (0x1ae4350e5d58b6556e62d8e3c4a72c4d541915014401140310043e, 0x300041053c0a03d4d0280d2bc0503ca7014071dc0305c5600816e),
      (0x1f12bcb15d58b6557262d923c4a72c4d541915014401140410044e, 0x300041053c0a03d4d0280d2bc0503ca701407260040605600816e),
      (0x1aa4350a5d54b5556c52d4c3c507444d5298b5014200940408024e, 0x300041053c0a03d4d0280d2bc0503ca601406260040607700c17e),
      (0x1aa4350a5d54b5556c52d4c3c507444d5298b5014200940408024e, 0x300041053c0a03d4d0280d2bc0503ca601406260040607700c17e),
      (0x1aa4350a5d54b5556c52d4c3c4a72c4d5298b5014200940208022e, 0x300041053c0a03d4d0280d2bc0503ca6014061dc0305c5600816e),
      (0x1ae4350e5d58b6556e62d8e3c4a72c4d541915014401140410044e, 0x300041053c0a03d4d0280d2bc0503ca701407260040605600816e),
      (0x1aa4350a5d54b5556c52d4c3c4a72c4d5298b5014200940208022e, 0x300041053c0a03d4d0280d2bc0503ca601406260040605600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c9298a9014200940308023e, 0x14f0280f434e83b4af0140f29c0501ca6014061dc0305c5600816e),
      (0x17552d553c4a72c4e929ca9354a62d4c8298a8014200940308023e, 0x14f0280f434c8334af0140f29c0501ca6014061dc0305c5600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940408024e, 0x14f0280f434c8334af0140f29c0501ca601406260040605600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940408024e, 0x14f0280f434c8334af0140f29c0501ca601406260040605600816e),
      (0x17552d553c4a72c4e929ca9354a62d4c8298a8014200940308023e, 0x14f0280f434c8334af0140f29c0501ca6014061dc0305c5600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940408024e, 0x14f0280f434c8334af0140f29c0501ca601406260040605600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c9298a9014200940308023e, 0x14f0280f434e83b4af0140f29c0501ca6014061dc0305c5600816e),
      (0x17562d953c4a72c4e829ca835506454c941909014401140310043e, 0x14f0280f434c833507320c72bc0503ca7014071dc0305c5600816e),
      (0x17552d553c507444e941d09354a62d4c8298a8014200940308023e, 0x14f0280f434c833507320c72bc0503ca601406260040607700c17e),
      (0x17552d553c4a72c404180643a0a72a0d5298b5320a62a00520085e, 0x14f0280f434c83347700c1741cc831caf0140f298050189801018e),
      (0x17562d953c4a72c4e929ca935506454c941909014401140410044e, 0x14f0280f4ccc934d27324c72bc0503ca701407260040605600816e),
      (0x17552d553c4a72c4e929ca9354a62d4c8298a8014200940208022e, 0x14f0280f41cc831caf0140f29c0501ca601406260040605600816e),
      (0x17552d553c507444e941d09354a62d4c9298a9014200940408024e, 0x14f0280f4ccc934d27324c72bc0503ca601406260040607700c17e),
      (0x17552d553c4a72c4e829ca8354a62d4c9298a9014200940208022e, 0x14f0280f41cc831caf0140f29c0501ca6014061dc0305c5600816e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass21 : rowPass ([10, 12, 22, 25], [8, 5, 6, 11, 12]) := by
  refine ⟨[(0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940208022e, 0x18d3b0ed45cc835d0d320cd41cc831ca701407298050185600816e),
      (0x17552d553c507444e941d09354a62d4c9298a9014200940308023e, 0x18b3b0eb4e0c9360360041649cc931d0d3a0ed298050187700c17e),
      (0x17552d553c4a72c4e929ca9354a62d4c8298a8014200940208022e, 0x18d3b0ed434c8334380041841cc831ca701407298050185600816e),
      (0x1aa4350a5d54b554f129cb1354a62d4c9298a9014200940208022e, 0x18b3b0eb5340a03538324d849cc931d0d3a0ed298050185600816e),
      (0x17552d553c507444e941d09354a62d4c8298a8014200940308023e, 0x18b3b0eb45cc835d0d320cd0d80105907320c7298050187700c17e),
      (0x1ac4350c5d54b554f129cb1354a62d4c8298a8014200940208022e, 0x18d3b0ed62cec3ad17320d7434c833507320c7298050185600816e),
      (0x1ac4350c5d54b554f129cb13a0a72a0d5298b5320a62a00520085e, 0x18d3b0ed62cec3ad17320d7434c833507320c7298050189801018e),
      (0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940208022e, 0x18d3b0ed45cc835d0d320cd29c0501ca601406260040605600816e),
      (0x17562d953c4a72c4e929ca935506454c941909014401140310043e, 0x18b3b0eb4e0c936127324c7434c8334a7014071dc0305c5600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c9298a9014200940208022e, 0x18d3b0ed434c833507320c729c0501ca6014061dc0305c5600816e),
      (0x1aa4350a5d54b554f129cb1354a62d4c9298a9014200940208022e, 0x18b3b0eb5340a03538324d8434c8334a6014061dc0305c5600816e),
      (0x17562d953c4a72c4e829ca835506454c941909014401140310043e, 0x18b3b0eb45cc835d0d320cd41cc831ca7014071dc0305c5600816e),
      (0x1ac4350c5d54b554f129cb1354a62d4c8298a8014200940208022e, 0x18d3b0ed62cec3ad17320d7434c8334a601406260040605600816e),
      (0x1ac4350c5d54b554f129cb13a0a72a0d5298b5320a62a00520085e, 0x18d3b0ed62cec3ad17320d7434c833507320c7298050189801018e),
      (0x1aa4350a5d54b5556c52d4c3c507444d5298b5014200940308023e, 0x1963b0f662cec3ad4d0280d434e83b4a601406260040607700c17e),
      (0x1ae4350e5d58b6556e62d8e3c4a72c4d541915014401140310043e, 0x300041062cec3ad4d0280d434c8334a7014071dc0305c5600816e),
      (0x27124c915d58b6557262d923c4a72c4d541915014401140410044e, 0x300041062cec3ad4d0280d434c8334a701407260040605600816e),
      (0x1aa4350a5d54b5556c52d4c3c507444d5298b5014200940408024e, 0x1963b0f662cec3ad4d0280d434c8334a601406260040607700c17e),
      (0x1aa4350a5d54b5556c52d4c3c507444d5298b5014200940408024e, 0x1963b0f662cec3ad4d0280d434c8334a601406260040607700c17e),
      (0x1aa4350a5d54b5556c52d4c3c4a72c4d5298b5014200940208022e, 0x1963b0f662cec3ad4d0280d434c8334a6014061dc0305c5600816e),
      (0x1ae4350e5d58b6556e62d8e3c4a72c4d541915014401140410044e, 0x300041062cec3ad4d0280d434c8334a701407260040605600816e),
      (0x1aa4350a5d54b5556c52d4c3c4a72c4d5298b5014200940208022e, 0x18d3b0ed62cec3ad4d0280d434e83b4a601406260040605600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c9298a9014200940308023e, 0x18b3b0eb45ce83dd0d3a0ed29c0501ca6014061dc0305c5600816e),
      (0x17552d553c4a72c4e929ca9354a62d4c8298a8014200940308023e, 0x18b3b0eb45cc835d0d320cd29c0501ca6014061dc0305c5600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940408024e, 0x18b3b0eb45cc835d0d320cd29c0501ca601406260040605600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940408024e, 0x18b3b0eb45cc835d0d320cd29c0501ca601406260040605600816e),
      (0x17552d553c4a72c4e929ca9354a62d4c8298a8014200940308023e, 0x18b3b0eb45cc835d0d320cd29c0501ca6014061dc0305c5600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c8298a8014200940408024e, 0x18b3b0eb45cc835d0d320cd29c0501ca601406260040605600816e),
      (0x17552d553c4a72c4e829ca8354a62d4c9298a9014200940308023e, 0x18b3b0eb45ce83dd0d3a0ed29c0501ca6014061dc0305c5600816e),
      (0x17562d953c4a72c4e829ca835506454c941909014401140310043e, 0x18b3b0eb45cc835d0d320cd41cc831ca7014071dc0305c5600816e),
      (0x17552d553c507444e941d09354a62d4c8298a8014200940308023e, 0x18b3b0eb45cc835d0d320cd41cc831ca601406260040607700c17e),
      (0x17552d553c4a72c404180643a0a72a0d5298b5320a62a00520085e, 0x18b3b0eb45cc835d0d320cd1dc0305d07320c7298050189801018e),
      (0x17562d953c4a72c4e929ca935506454c941909014401140410044e, 0x18b3b0eb4e0c936127324c7434c8334a701407260040605600816e),
      (0x17552d553c4a72c4e929ca9354a62d4c8298a8014200940208022e, 0x18d3b0ed434c833507320c729c0501ca601406260040605600816e),
      (0x17552d553c507444e941d09354a62d4c9298a9014200940408024e, 0x18b3b0eb4e0c936127324c7434c8334a601406260040607700c17e),
      (0x17552d553c4a72c4e829ca8354a62d4c9298a9014200940208022e, 0x18d3b0ed434c833507320c729c0501ca6014061dc0305c5600816e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass22 : rowPass ([10, 13, 17, 22], [6, 9, 10, 3, 12]) := by
  refine ⟨[(0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80208022e, 0x10d320cd2d0c5350af314cf29cc531c56008160c0010402b0040be),
      (0x1750ac353c507444e941d09354a62d4c9298a9028200a80308023e, 0x133324d349cc931cb4314d42bcc533c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e929ca9354a62d4c8298a8028200a80208022e, 0x107320c72d0c5350af314cf29cc531c56008160c0010402b0040be),
      (0x1aa1b46a5d42b0d4f129cb1354a62d4c9298a9028200a80208022e, 0x14d0280d4ccc934cb4314d42bcc533c56008160c0010402b0040be),
      (0x1750ac353c507444e941d09354a62d4c8298a8028200a80308023e, 0x10d320cd41cc831cb4314d42bcc533c6d00c0d0c0010402b0040be),
      (0x1ac1b46c5d42b0d4f129cb1354a62d4c8298a8028200a80208022e, 0x18d3b0ed434c8334b4314d42bcc533c56008160c0010402b0040be),
      (0x1ac1b46c5d42b0d4f129cb13a0a72a0d5298b5320a62a00a2008ae, 0x18d3b0ed434c833507320c72d0c5350af314cf24c0404c3058570e),
      (0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80208022e, 0x10d320cd2d0c5350af314cf29cc531c56008160c0010402b0040be),
      (0x1750ac353c4a72c4e929ca935506454c941909028401280310043e, 0x133324d349cc931cb4394f42bce53bc6d00c0d158020583058570e),
      (0x1750ac353c4a72c4e829ca8354a62d4c9298a9028200a80208022e, 0x107320c72d0c5350af314cf29cc531c56008160c0010402b0040be),
      (0x1aa1b46a5d42b0d4f129cb1354a62d4c9298a9028200a80208022e, 0x14d0280d4ccc934cb4314d42bcc533c56008160c0010402b0040be),
      (0x1750ac353c4a72c4e829ca835506454c941909028401280310043e, 0x10d320cd41cc831cb4394f42bce53bc6d00c0d158020583058570e),
      (0x1ac1b46c5d42b0d4f129cb1354a62d4c8298a8028200a80208022e, 0x18d3b0ed434c8334b4314d42bcc533c56008160c0010402b0040be),
      (0x1ac1b46c5d42b0d4f129cb13a0a72a0d5298b5320a62a00a2008ae, 0x18d3b0ed434c833507320c72d0c5350af314cf24c0404c3058570e),
      (0x1aa1b46a5d42b0d56c0ac2c3c507444d5298b5028200a80308023e, 0x14f0280f5340a034b4314d42bcc533c6d00c0d0c0010402b0040be),
      (0x1ae1b46e5d42b0d56c0ac2c3c4a72c4d541915028401280310043e, 0x14f0280f5340a034b4394f42bce53bc6d00c0d158020583058570e),
      (0x1f12bcb15d42b0d56c0ac2c3c4a72c4d541915028401280410044e, 0x14f0280f5340a034b4394f42bce53bc9301013158020583058570e),
      (0x1aa1b46a5d42b0d56c0ac2c3c507444d5298b5028200a80408024e, 0x14f0280f5340a034b4314d42bcc533c93010130c0010402b0040be),
      (0x1aa1b46a5d42b0d56c0ac2c3c507444d5298b5028200a80408024e, 0x14f0280f5340a034b4314d42bcc533c93010130c0010402b0040be),
      (0x1aa1b46a5d42b0d56c0ac2c3c4a72c4d5298b5028200a80208022e, 0x14f0280f5340a034b4314d42bcc533c56008160c0010402b0040be),
      (0x1ae1b46e5d42b0d56c0ac2c3c4a72c4d541915028401280410044e, 0x14f0280f5340a034b4394f42bce53bc9301013158020583058570e),
      (0x1aa1b46a5d42b0d56c0ac2c3c4a72c4d5298b5028200a80208022e, 0x14f0280f5340a034b4314d42bcc533c56008160c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c9298a9028200a80308023e, 0x10d3a0ed2d0c5350af314cf29cc531c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e929ca9354a62d4c8298a8028200a80308023e, 0x10d320cd2d0c5350af314cf29cc531c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80408024e, 0x10d320cd2d0c5350af314cf29cc531c93010130c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80408024e, 0x10d320cd2d0c5350af314cf29cc531c93010130c0010402b0040be),
      (0x1750ac353c4a72c4e929ca9354a62d4c8298a8028200a80308023e, 0x10d320cd2d0c5350af314cf29cc531c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80408024e, 0x10d320cd2d0c5350af314cf29cc531c93010130c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c9298a9028200a80308023e, 0x10d3a0ed2d0c5350af314cf29cc531c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e829ca835506454c941909028401280310043e, 0x10d320cd41cc831cb4394f42bce53bc6d00c0d158020583058570e),
      (0x1750ac353c507444e941d09354a62d4c8298a8028200a80308023e, 0x10d320cd41cc831cb4314d42bcc533c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c404180643a0a72a0d5298b5320a62a00a2008ae, 0x10d320cd1b40303507320c72d0c5350af314cf24c0404c3058570e),
      (0x1750ac353c4a72c4e929ca935506454c941909028401280410044e, 0x133324d349cc931cb4394f42bce53bc9301013158020583058570e),
      (0x1750ac353c4a72c4e929ca9354a62d4c8298a8028200a80208022e, 0x107320c72d0c5350af314cf29cc531c56008160c0010402b0040be),
      (0x1750ac353c507444e941d09354a62d4c9298a9028200a80408024e, 0x133324d349cc931cb4314d42bcc533c93010130c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c9298a9028200a80208022e, 0x107320c72d0c5350af314cf29cc531c56008160c0010402b0040be)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass23 : rowPass ([10, 13, 19, 20], [6, 5, 10, 3, 12]) := by
  refine ⟨[(0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3a447124c909829314260940a0802a014200940308023e, 0x14b0280b49cc931cb401414298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x16a0ac2a3a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831cb401414298050186d00c0d0ac0102c2600406e),
      (0x1ac1b46c5a82b0a8c809828314260940a0802a014200940208022e, 0x18d5b16d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8e811c48320260a0c509825028802280520085e, 0x18d5b16d52c0a02d07320c72d005050a60140624c0404c2b304cbe),
      (0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x16c0ac2c3a447124c909829320260a00a1004a014401140310043e, 0x14d0280d49cc931cb40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a39447114c909829314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x1aa1b46a5a82b0a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x16c0ac2c3a047120c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831cb40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x1ac1b46c5a82b0a8c809828314260940a0802a014200940208022e, 0x18d5b16d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x1ac1b46c5a82b0a8e811c48320260a0c509825028802280520085e, 0x18d5b16d52c0a02d07320c72d005050a60140624c0404c2b304cbe),
      (0x1aa1b46a5a82b0a8d109831314260940a0802a014200940308023e, 0x14d0280d52c0a02cb401414298050186d00c0d0ac0102c2600406e),
      (0x16e0ac2e5b02b0b0f111c51320260a00a1004a014401140310043e, 0x14f0280f5340a034b40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x1750ac355b02b0b0f111c51320260a00a1004a014401140410044e, 0x14f0280f5340a034b40141429c0501c930101311c0201c2b304cbe),
      (0x1aa1b46a5a82b0a8d109831314260940a0802a014200940408024e, 0x14d0280d52c0a02cb4014142980501893010130ac0102c2600406e),
      (0x1aa1b46a5a82b0a8d109831314260940a0802a014200940408024e, 0x14d0280d52c0a02cb4014142980501893010130ac0102c2600406e),
      (0x1aa1b46a5a82b0a8d109831314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x16e0ac2e5b02b0b0f111c51320260a00a1004a014401140410044e, 0x14f0280f5340a034b40141429c0501c930101311c0201c2b304cbe),
      (0x1aa1b46a5a82b0a8d109831314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070ac0102c2600406e),
      (0x16a0ac2a39447114c909829314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a39447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114c909829314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0ac0102c2600406e),
      (0x16c0ac2c3a047120c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831cb40141429c0501c6d00c0d11c0201c2b304cbe),
      (0x16a0ac2a3a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831cb401414298050186d00c0d0ac0102c2600406e),
      (0x16a0ac2a01060190e811c48320260a0c509825028802280520085e, 0x14b0280b1b40303507320c72d005050a60140624c0404c2b304cbe),
      (0x16c0ac2c3a447124c909829320260a00a1004a014401140410044e, 0x14d0280d49cc931cb40141429c0501c930101311c0201c2b304cbe),
      (0x16a0ac2a39447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e),
      (0x16a0ac2a3a447124c909829314260940a0802a014200940408024e, 0x14b0280b49cc931cb4014142980501893010130ac0102c2600406e),
      (0x16a0ac2a39447114c909829314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070ac0102c2600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass24 : rowPass ([10, 13, 22, 25], [10, 5, 6, 11, 12]) := by
  refine ⟨[(0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80208022e, 0x117320d7434c8334b4314d429cc531c56008160c0010402b0040be),
      (0x1750ac353c507444e941d09354a62d4c9298a9028200a80308023e, 0x138324d849cc931d0d3a0ed2d0c53506d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e929ca9354a62d4c8298a8028200a80208022e, 0x10d320cd41cc831cb4314d429cc531c56008160c0010402b0040be),
      (0x1aa1b46a5d42b0d4f129cb1354a62d4c9298a9028200a80208022e, 0x14d0280d4e0c93610d3a0ed2d0c535056008160c0010402b0040be),
      (0x1750ac353c507444e941d09354a62d4c8298a8028200a80308023e, 0x117320d7434c833507320c72d0c53506d00c0d0c0010402b0040be),
      (0x1ac1b46c5d42b0d4f129cb1354a62d4c8298a8028200a80208022e, 0x18d3b0ed45cc835d0d320cd2d0c535056008160c0010402b0040be),
      (0x1ac1b46c5d42b0d4f129cb13a0a72a0d5298b5320a62a00a2008ae, 0x18d3b0ed45cc835d0d320cd41cc831cb4314d424c0404c3058570e),
      (0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80208022e, 0x117320d7434c8334b4314d429cc531c56008160c0010402b0040be),
      (0x1750ac353c4a72c4e929ca935506454c941909028401280310043e, 0x138324d849cc931d0d320cd2d0e53d06d00c0d158020583058570e),
      (0x1750ac353c4a72c4e829ca8354a62d4c9298a9028200a80208022e, 0x10d320cd41cc831cb4314d429cc531c56008160c0010402b0040be),
      (0x1aa1b46a5d42b0d4f129cb1354a62d4c9298a9028200a80208022e, 0x14d0280d4e0c93610d320cd2d0c535056008160c0010402b0040be),
      (0x1750ac353c4a72c4e829ca835506454c941909028401280310043e, 0x117320d7434c833507320c72d0e53d06d00c0d158020583058570e),
      (0x1ac1b46c5d42b0d4f129cb1354a62d4c8298a8028200a80208022e, 0x18d3b0ed45cc835d0d320cd2d0c535056008160c0010402b0040be),
      (0x1ac1b46c5d42b0d4f129cb13a0a72a0d5298b5320a62a00a2008ae, 0x18d3b0ed45cc835d0d320cd41cc831cb4314d424c0404c3058570e),
      (0x1aa1b46a5d42b0d56c0ac2c3c507444d5298b5028200a80308023e, 0x1963b0f65340a0350d3a0ed2d0c53506d00c0d0c0010402b0040be),
      (0x1ae1b46e5d42b0d56c0ac2c3c4a72c4d541915028401280310043e, 0x18b3b0eb5340a0350d320cd2d0e53d06d00c0d158020583058570e),
      (0x27124c915d42b0d56c0ac2c3c4a72c4d541915028401280410044e, 0x18b3b0eb5340a0350d320cd2d0e53d09301013158020583058570e),
      (0x1aa1b46a5d42b0d56c0ac2c3c507444d5298b5028200a80408024e, 0x1963b0f65340a0350d320cd2d0c535093010130c0010402b0040be),
      (0x1aa1b46a5d42b0d56c0ac2c3c507444d5298b5028200a80408024e, 0x1963b0f65340a0350d320cd2d0c535093010130c0010402b0040be),
      (0x1aa1b46a5d42b0d56c0ac2c3c4a72c4d5298b5028200a80208022e, 0x1963b0f65340a0350d320cd2d0c535056008160c0010402b0040be),
      (0x1ae1b46e5d42b0d56c0ac2c3c4a72c4d541915028401280410044e, 0x18b3b0eb5340a0350d320cd2d0e53d09301013158020583058570e),
      (0x1aa1b46a5d42b0d56c0ac2c3c4a72c4d5298b5028200a80208022e, 0x18d3b0ed5340a0350d3a0ed2d0c535056008160c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c9298a9028200a80308023e, 0x1173a0f7434e83b4b4314d429cc531c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e929ca9354a62d4c8298a8028200a80308023e, 0x117320d7434c8334b4314d429cc531c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80408024e, 0x117320d7434c8334b4314d429cc531c93010130c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80408024e, 0x117320d7434c8334b4314d429cc531c93010130c0010402b0040be),
      (0x1750ac353c4a72c4e929ca9354a62d4c8298a8028200a80308023e, 0x117320d7434c8334b4314d429cc531c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c8298a8028200a80408024e, 0x117320d7434c8334b4314d429cc531c93010130c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c9298a9028200a80308023e, 0x1173a0f7434e83b4b4314d429cc531c6d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c4e829ca835506454c941909028401280310043e, 0x117320d7434c833507320c72d0e53d06d00c0d158020583058570e),
      (0x1750ac353c507444e941d09354a62d4c8298a8028200a80308023e, 0x117320d7434c833507320c72d0c53506d00c0d0c0010402b0040be),
      (0x1750ac353c4a72c404180643a0a72a0d5298b5320a62a00a2008ae, 0x117320d7434c83346d00c0d41cc831cb4314d424c0404c3058570e),
      (0x1750ac353c4a72c4e929ca935506454c941909028401280410044e, 0x138324d849cc931d0d320cd2d0e53d09301013158020583058570e),
      (0x1750ac353c4a72c4e929ca9354a62d4c8298a8028200a80208022e, 0x10d320cd41cc831cb4314d429cc531c56008160c0010402b0040be),
      (0x1750ac353c507444e941d09354a62d4c9298a9028200a80408024e, 0x138324d849cc931d0d320cd2d0c535093010130c0010402b0040be),
      (0x1750ac353c4a72c4e829ca8354a62d4c9298a9028200a80208022e, 0x10d320cd41cc831cb4314d429cc531c56008160c0010402b0040be)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass25 : rowPass ([11, 13, 22, 24], [3, 5, 6, 11, 12]) := by
  refine ⟨[(0x2120c03239447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x2110c0313a447124c909829314260940a0802a014200940308023e, 0x14b0280b49cc931cb401414298050186d00c0d0c0010402600406e),
      (0x2120c03239447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x2110c0316a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070c0010402600406e),
      (0x2110c0313a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831cb401414298050186d00c0d0c0010402600406e),
      (0x2110c0316b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02cb4014142980501847008070c0010402600406e),
      (0x2110c0316b06d1b0e811c48320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72d005050a60140624c0404c30304d0e),
      (0x2120c03239447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x2110c031354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d49cc931cb40141429c0501c6d00c0d11c0201c30304d0e),
      (0x2120c03239447114c909829314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x2110c0316a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070c0010402600406e),
      (0x2110c031354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831cb40141429c0501c6d00c0d11c0201c30304d0e),
      (0x2110c0316b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02cb4014142980501847008070c0010402600406e),
      (0x2110c0316b06d1b0d509835320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72d005050a60140624c0404c30304d0e),
      (0x2110c0316a86d1a8d509835314260940a0802a014200940308023e, 0x14d0280d52c0a02cb401414298050186d00c0d0c0010402600406e),
      (0x2110c0315b02b0b0d509835320260a00a1004a014401140310043e, 0x154028145340a034b40141429c0501c6d00c0d11c0201c30304d0e),
      (0x2110c0315b02b0b0d509835320260a00a1004a014401140410044e, 0x154028145340a034b40141429c0501c930101311c0201c30304d0e),
      (0x2110c0316a86d1a8d509835314260940a0802a014200940408024e, 0x14d0280d52c0a02cb4014142980501893010130c0010402600406e),
      (0x2110c0316a86d1a8d509835314260940a0802a014200940408024e, 0x14d0280d52c0a02cb4014142980501893010130c0010402600406e),
      (0x2110c0316a86d1a8d509835314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070c0010402600406e),
      (0x2110c0315b02b0b0d509835320260a00a1004a014401140410044e, 0x154028145340a034b40141429c0501c930101311c0201c30304d0e),
      (0x2110c0316a86d1a8d509835314260940a0802a014200940208022e, 0x14d0280d52c0a02cb4014142980501847008070c0010402600406e),
      (0x2110c03139447114c909829314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0c0010402600406e),
      (0x2110c03139447114c809828314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0c0010402600406e),
      (0x2110c03139447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130c0010402600406e),
      (0x2110c03139447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130c0010402600406e),
      (0x2110c03139447114c809828314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0c0010402600406e),
      (0x2110c03139447114c809828314260940a0802a014200940408024e, 0x14b0280b2d005050a7014072980501893010130c0010402600406e),
      (0x2110c03139447114c909829314260940a0802a014200940308023e, 0x14b0280b2d005050a701407298050186d00c0d0c0010402600406e),
      (0x2110c031354260d4c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831cb40141429c0501c6d00c0d11c0201c30304d0e),
      (0x2110c0313a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831cb401414298050186d00c0d0c0010402600406e),
      (0x2110c0313a047120d509835320260a0c509825028802280520085e, 0x14b0280b1b40303507320c72d005050a60140624c0404c30304d0e),
      (0x2110c031354260d4c909829320260a00a1004a014401140410044e, 0x14d0280d49cc931cb40141429c0501c930101311c0201c30304d0e),
      (0x2120c03239447114c809828314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e),
      (0x2110c0313a447124c909829314260940a0802a014200940408024e, 0x14b0280b49cc931cb4014142980501893010130c0010402600406e),
      (0x2120c03239447114c909829314260940a0802a014200940208022e, 0x14b0280b2d005050a7014072980501847008070c0010402600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass26 : rowPass ([14, 18, 20, 25], [8, 3, 5, 9, 14]) := by
  refine ⟨[(0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940208022e, 0x1870300749cc931d0d320cd29c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b107430e941d09354a62d4c9298a9014200940308023e, 0x18b3b0eb4ccc934d27324c7434e83b4a60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940208022e, 0x1870300749cc931d0d320cd41cc831ca701407298050183000410e),
      (0x1ae4350e6a90d428ec29cac354a62d4c9298a9014200940208022e, 0x18b3b0eb5340a03533324d349cc931d0d3a0ed298050183000410e),
      (0x1aa4350a3b107430e941d09354a62d4c8298a8014200940308023e, 0x62cec3ad0d320cd41cc831ca60140624c0404c3000410c),
      (0x1ae4350e6b10d430ec29cac354a62d4c8298a8014200940208022e, 0x634ec3b58b3b0eb434c8334a60140624c0404c3000410c),
      (0x1ac4350c6a90d428ec29cac3a0a72a0d5298b5320a62a00520085e, 0x634ec3b58b3b0eb434c833507320c7298050189301013c),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940208022e, 0x1870300749cc931d0d320cd41cc831ca701407298050183000410e),
      (0x1aa4350a3b0a72b0e929ca935506454c941909014401140310043e, 0x187030074ccc934c500081049cc931d0d320cd29c0501c9301013e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940208022e, 0x18d3b0ed434c8334530081341cc831ca701407298050183000410e),
      (0x1ae4350e6a90d428ec29cac354a62d4c9298a9014200940208022e, 0x18b3b0eb5340a03533324d349cc931d0d320cd298050183000410e),
      (0x1aa4350a3b0a72b0e829ca835506454c941909014401140310043e, 0x62cec3ad0d320cd1400204107320c729c0501c9301013c),
      (0x1ae4350e6b10d430ec29cac354a62d4c8298a8014200940208022e, 0x634ec3b58b3b0eb434c833507320c7298050183000410c),
      (0x1ac4350c6a90d428ec29cac3a0a72a0d5298b5320a62a00520085e, 0x634ec3b58b3b0eb434c833507320c7298050189301013c),
      (0x1ac4350c6a90d4296c52d4c3b107430d5298b5014200940308023e, 0x1cd5b96d634ec3b58b3b0eb5340a0350d3a0ed298050183000410e),
      (0x1ae4350e6a90d4296e62d8e3b0a72b0d541915014401140310043e, 0x6d00c0d158020598b3b0eb5340a0350d320cd29c0501c9301013e),
      (0x26524c856a90d4297562d953b0a72b0d541915014401140410044e, 0x3880618158020598b3b0eb5340a0350d320cd29c0501c9301013e),
      (0x1ac4350c6a90d4296c52d4c3b107430d5298b5014200940408024e, 0x24d0480d62cec3ad4d0280d434c8334a60140624c0404c3000410e),
      (0x1ac4350c6a90d4296c52d4c3b107430d5298b5014200940408024e, 0x1d36b9b362cec3ad4d0280d434c8334a60140624c0404c3000410e),
      (0x1ae4350e6a90d4296c52d4c3b0a72b0d5298b5014200940208022e, 0x1933b0f362cec3ad4d0280d434c8334a60140624c0404c3000410e),
      (0x1ae4350e6a90d4296e62d8e3b0a72b0d541915014401140410044e, 0x3880618158020598b3b0eb5340a0350d320cd29c0501c9301013e),
      (0x1ae4350e6a90d4296c52d4c3b0a72b0d5298b5014200940208022e, 0x3800418634ec3b58b3b0eb5340a0350d3a0ed298050183000410e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940308023e, 0x360041662cec3ad133a0f3434e83b4a701407298050183000410e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940308023e, 0x360041662cec3ad13320d3434c8334a701407298050183000410e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940408024e, 0x2270440762cec3ad0d320cd29c0501ca60140624c0404c3000410e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940408024e, 0x187030074cce93cd0d320cd29c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940308023e, 0x1870300744cc834d0d320cd29c0501ca60140624c0404c3000410e),
      (0x1ac4350c3b0a72b0e829ca8354a62d4c8298a8014200940408024e, 0x187030074ccc934d0d320cd29c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940308023e, 0x18b3b0eb44ce83cd0d3a0ed29c0501ca60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e829ca835506454c941909014401140310043e, 0xda018598b3b0eb434c833507320c729c0501c9301013c),
      (0x1aa4350a3b107430e941d09354a62d4c8298a8014200940308023e, 0xd8010598b3b0eb434c833507320c7298050183000410c),
      (0x1aa4350a3b0a72b004180643a0a72a0d5298b5320a62a00520085e, 0xda018598b3b0eb434c833507320c7298050189301013c),
      (0x1aa4350a3b0a72b0e929ca935506454c941909014401140410044e, 0x187030074ccc934c500081049cc931d0d320cd29c0501c9301013e),
      (0x1aa4350a3b0a72b0e929ca9354a62d4c8298a8014200940208022e, 0x1870300749cc931d0d320cd41cc831ca701407298050183000410e),
      (0x1aa4350a3b107430e941d09354a62d4c9298a9014200940408024e, 0x18b3b0eb4ccc934d27324c7434c8334a60140624c0404c3000410e),
      (0x1aa4350a3b0a72b0e829ca8354a62d4c9298a9014200940208022e, 0x18d3b0ed434c833507320c729c0501ca60140624c0404c3000410e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass27 : rowPass ([14, 18, 21, 25], [12, 3, 5, 9, 14]) := by
  refine ⟨[(0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80208022e, 0x127324c7434c8334af314cf29cc531c7768db7158020582b0040be),
      (0x1a81b4683b107430e941d09354a62d4c9298a9028200a80308023e, 0x133324d349cc931d0d3a0ed2bcc533c6d00c0d159a26d82b0040be),
      (0x1a81b4683b0a72b0e929ca9354a62d4c8298a8028200a80208022e, 0x10d320cd41cc831caf314cf29cc531c6d00c0d158020582b0040be),
      (0x1aa1b46a6a06d1a0ec29cac354a62d4c9298a9028200a80208022e, 0x14d0280d4ccc934d0d3a0ed2bcc533c6d00c0d158020582b0040be),
      (0x1a81b4683b107430e941d09354a62d4c8298a8028200a80308023e, 0x434c833507320c72bcc533c6d00c0d159a26d82b0040bc),
      (0x1ac1b46c6a06d1a0ec29cac354a62d4c8298a8028200a80208022e, 0x634ec3b50d320cd2bcc533c7768db7158020582b0040bc),
      (0x1ac1b46c6a06d1a0ec29cac3a0a72a0d5298b5320a62a00a2008ae, 0x634ec3b50d320cd41cc831caf314cf24c0404c7768db7c),
      (0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80208022e, 0x127324c7434c8334af314cf29cc531c7768db7158020582b0040be),
      (0x1a81b4683b0a72b0e929ca935506454c941909028401280310043e, 0x133324d349cc931d0d320cd2bce53bc6d00c0d0dd615dc5600816e),
      (0x1a81b4683b0a72b0e829ca8354a62d4c9298a9028200a80208022e, 0x10d320cd41cc831caf314cf29cc531c7700c17158020582b0040be),
      (0x1aa1b46a6a06d1a0ec29cac354a62d4c9298a9028200a80208022e, 0x14d0280d4ccc934d0d320cd2bcc533c7700c17158020582b0040be),
      (0x1a81b4683b0a72b0e829ca835506454c941909028401280310043e, 0x434c833507320c72bce53bc6d00c0d0dd615dc5600816c),
      (0x1ac1b46c6a06d1a0ec29cac354a62d4c8298a8028200a80208022e, 0x634ec3b50d320cd2bcc533c7768db7158020582b0040bc),
      (0x1ac1b46c6a06d1a0ec29cac3a0a72a0d5298b5320a62a00a2008ae, 0x634ec3b50d320cd41cc831caf314cf24c0404c7768db7c),
      (0x1aa1b46a6a06d1a16c0ac2c3b107430d5298b5028200a80308023e, 0x1cd5b96d5340a0350d3a0ed2bcc533c6d00c0d159a26d82b0040be),
      (0x1ae1b46e6a06d1a16c0ac2c3b0a72b0d541915028401280310043e, 0x18b3b0eb5340a0350d320cd2bce53bc6d00c0d0dd615dc5600816e),
      (0x26524c856a06d1a16c0ac2c3b0a72b0d541915028401280410044e, 0x18b3b0eb5340a0350d320cd2bce53bc93010130e1615e05600816e),
      (0x1aa1b46a6a06d1a16c0ac2c3b107430d5298b5028200a80408024e, 0x24f6c9af5340a0350d320cd2bcc533c930101315a629d82b0040be),
      (0x1aa1b46a6a06d1a16c0ac2c3b107430d5298b5028200a80408024e, 0x1d36b9b35340a0350d320cd2bcc533c930101315a629d82b0040be),
      (0x1aa1b46a6a06d1a16c0ac2c3b0a72b0d5298b5028200a80208022e, 0x1933b0f35340a0350d320cd2bcc533c7700c17158020582b0040be),
      (0x1ae1b46e6a06d1a16c0ac2c3b0a72b0d541915028401280410044e, 0x18b3b0eb5340a0350d320cd2bce53bc93010130e1615e05600816e),
      (0x1aa1b46a6a06d1a16c0ac2c3b0a72b0d5298b5028200a80208022e, 0x18d3b0ed5340a0350d3a0ed2bcc533c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c9298a9028200a80308023e, 0x1133a0f3434e83b4af314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e929ca9354a62d4c8298a8028200a80308023e, 0x113320d3434c8334af314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80408024e, 0x18b3b0eb434c8334af314cf29cc531c9301013158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80408024e, 0x1333a4f3434c8334af314cf29cc531c9301013158020582b0040be),
      (0x1a81b4683b0a72b0e929ca9354a62d4c8298a8028200a80308023e, 0x113320d3434c8334af314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c8298a8028200a80408024e, 0x133324d3434c8334af314cf29cc531c9301013158020582b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c9298a9028200a80308023e, 0x1133a0f3434e83b4af314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b0a72b0e829ca835506454c941909028401280310043e, 0x434c833507320c72bce53bc6d00c0d0dd615dc5600816c),
      (0x1a81b4683b107430e941d09354a62d4c8298a8028200a80308023e, 0x434c833507320c72bcc533c6d00c0d159a26d82b0040bc),
      (0x1a81b4683b0a72b004180643a0a72a0d5298b5320a62a00a2008ae, 0x434c83346d00c0d41cc831caf314cf24c0404c7768db7c),
      (0x1a81b4683b0a72b0e929ca935506454c941909028401280410044e, 0x133324d349cc931d0d320cd2bce53bc93010130e1615e05600816e),
      (0x1a81b4683b0a72b0e929ca9354a62d4c8298a8028200a80208022e, 0x10d320cd41cc831caf314cf29cc531c6d00c0d158020582b0040be),
      (0x1a81b4683b107430e941d09354a62d4c9298a9028200a80408024e, 0x133324d349cc931d0d320cd2bcc533c930101315a629d82b0040be),
      (0x1a81b4683b0a72b0e829ca8354a62d4c9298a9028200a80208022e, 0x10d320cd41cc831caf314cf29cc531c7700c17158020582b0040be)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass28 : rowPass ([14, 19, 21, 24], [6, 3, 5, 9, 14]) := by
  refine ⟨[(0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f22bcb23a447124c909829314260940a0802a014200940308023e, 0x14b0280b49cc931caf0140f298050186d00c0d158e23d82600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f12bcb16a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f22bcb23a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831caf0140f298050186d00c0d158e23d82600406e),
      (0x1f12bcb16b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb16b06d1b0e811c48320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72bc0503ca6014062600406056388f6e),
      (0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f12bcb13a447124c909829320260a00a1004a014401140310043e, 0x14d0280d49cc931caf0140f29c0501c6d00c0d158020584700807e),
      (0x1f12bcb139447114c909829314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f12bcb16a86d1a8c909829314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb13a047120c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831caf0140f29c0501c6d00c0d158020584700807e),
      (0x1f12bcb16b06d1b0c809828314260940a0802a014200940208022e, 0x18d3b0ed52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb16b06d1b0e811c48320260a0c509825028802280520085e, 0x18d3b0ed52c0a02d07320c72bc0503ca6014062600406056388f6e),
      (0x1f22bcb26a86d1a8cc0982c314260940a0802a014200940308023e, 0x14d0280d52c0a02caf0140f298050186d00c0d158e23d82600406e),
      (0x1f12bcb15b02b0b0ec11c4c320260a00a1004a014401140310043e, 0x14f0280f5340a034af0140f29c0501c6d00c0d158020584700807e),
      (0x1f12bcb15b02b0b0ec11c4c320260a00a1004a014401140410044e, 0x14f0280f5340a034af0140f29c0501c9801018158020584700807e),
      (0x1f22bcb26a86d1a8cc0982c314260940a0802a014200940408024e, 0x14d0280d52c0a02caf0140f298050189801018158e23d82600406e),
      (0x1f22bcb26a86d1a8cc0982c314260940a0802a014200940408024e, 0x14d0280d52c0a02caf0140f298050189801018158e23d82600406e),
      (0x1f12bcb16a86d1a8cc0982c314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb15b02b0b0ec11c4c320260a00a1004a014401140410044e, 0x14f0280f5340a034af0140f29c0501c9801018158020584700807e),
      (0x1f12bcb16a86d1a8cc0982c314260940a0802a014200940208022e, 0x14d0280d52c0a02caf0140f29805018560081611c0201c2600406e),
      (0x1f12bcb139447114c909829314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca701407298050189801018158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca701407298050189801018158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d158020582600406e),
      (0x1f12bcb139447114c809828314260940a0802a014200940408024e, 0x14b0280b2bc0503ca701407298050189801018158020582600406e),
      (0x1f12bcb139447114c909829314260940a0802a014200940308023e, 0x14b0280b2bc0503ca701407298050186d00c0d158020582600406e),
      (0x1f12bcb13a047120c909829320260a00a1004a014401140310043e, 0x14d0280d41cc831caf0140f29c0501c6d00c0d158020584700807e),
      (0x1f22bcb23a047120c809828314260940a0802a014200940308023e, 0x14b0280b41cc831caf0140f298050186d00c0d158e23d82600406e),
      (0x1f12bcb101060190e811c48320260a0c509825028802280520085e, 0x14b0280b1b40303507320c72bc0503ca6014062600406056388f6e),
      (0x1f12bcb13a447124c909829320260a00a1004a014401140410044e, 0x14d0280d49cc931caf0140f29c0501c9801018158020584700807e),
      (0x1f12bcb139447114c809828314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e),
      (0x1f22bcb23a447124c909829314260940a0802a014200940408024e, 0x14b0280b49cc931caf0140f298050189801018158e23d82600406e),
      (0x1f12bcb139447114c909829314260940a0802a014200940208022e, 0x14b0280b2bc0503ca70140729805018560081611c0201c2600406e)], ?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPass29 : rowPass ([14, 22, 27, 29], [12, 7, 11, 13, 14]) := by
  refine ⟨[(0xf129cb13a0a72a0d5298b5320a62a00a0802a014200940208022e, 0x14b0280b434c8334a701407298050187798e77158020583000410e),
      (0xf141d113a507424d5298b5324a62a40a0802a014200940308023e, 0x14b0280b4ccc934d27324c7298050187700c1715a629d83000410e),
      (0xf129cb13a4a72a4d5298b5320a62a00a0802a014200940208022e, 0x14b0280b41cc831ca701407298050189899278158020583000410e),
      (0x1aa4350a3c4a72c4d5298b5324a62a40a0802a014200940208022e, 0x14d0280d52c0a02d33324d3298050189899278158020583000410e),
      (0xf141d113a507424d5298b5320a62a00a0802a014200940308023e, 0x14b0280b434c833507320c7298050187700c1715a629d83000410e),
      (0x1ac4350c3c4a72c4d5298b5320a62a00a0802a014200940208022e, 0x18d3b0ed52c0a02d0d320cd298050187798e77158020583000410e),
      (0x1ac4350c3c4a72c4e829ca8354a62d4c8298a8028802280520085e, 0x18d3b0ed52c0a02d0d320cd41cc831ca60140615a028589301013e),
      (0xf129cb13a0a72a0d5298b5320a62a00a0802a014200940208022e, 0x14b0280b434c8334a701407298050189801018158020583000410e),
      (0xf129cb13a4a72a4d541915325064240a1004a014401140310043e, 0x14d0280d4ccc934d27324c729c0501c7700c170de0185c5600816e),
      (0xf129cb13a0a72a0d5298b5324a62a40a0802a014200940208022e, 0x14b0280b41cc831ca701407298050187700c17158020583000410e),
      (0x1aa4350a3c4a72c4d5298b5324a62a40a0802a014200940208022e, 0x14d0280d52c0a02d33324d3298050187700c17158020583000410e),
      (0xf129cb13a0a72a0d541915325064240a1004a014401140310043e, 0x14d0280d434c833507320c729c0501c7700c170de0185c5600816e),
      (0x1ac4350c3c4a72c4d5298b5320a62a00a0802a014200940208022e, 0x18d3b0ed52c0a02d0d320cd298050189801018158020583000410e),
      (0x1ac4350c3c4a72c4e829ca8354a62d4c8298a8028802280520085e, 0x18d3b0ed52c0a02d0d320cd41cc831ca601406260040609301013e),
      (0x1aa4350a3c507444d5298b5330a62b00a0802a014200940308023e, 0x18b3b0eb5340a0354b0280b2980501898010181dc0305c3000410e),
      (0x16e62d8e3c4a72c4ec29cac355064540a1004a014401140310043e, 0x1d35b9737356e5b54d0280d29c0501c7700c170de0185c5600816e),
      (0x16c42d0c3c4a72c4ec29cac355064540a1004a014401140410044e, 0x250048108c0110414d0280d29c0501c93010130e2018605600816e),
      (0x1aa4350a3c507444d5298b5330a62b00a0802a014200940408024e, 0x18b3b0eb5340a0354b0280b29805018930101315a629d83000410e),
      (0x1aa4350a3c507444d5298b5330a62b00a0802a014200940408024e, 0x18b3b0eb5340a0354b0280b29805018930101315a629d83000410e),
      (0x1aa4350a3c4a72c4d5298b5330a62b00a0802a014200940208022e, 0x18b3b0eb5340a0354b0280b298050187700c17158020583000410e),
      (0x16e62d8e3c4a72c4ec29cac355064540a1004a014401140410044e, 0x1d35b9737356e5b54d0280d29c0501c93010130e2018605600816e),
      (0x1aa4350a3c4a72c4d5298b5330a62b00a0802a014200940208022e, 0x18b3b0eb5340a0354b0280b298050189801018158020583000410e),
      (0xf129cb13a0a72a0d5298b5324a62a40a0802a014200940308023e, 0x14b0280b434e83b4a701407298050187700c17158020583000410e),
      (0xf129cb13a4a72a4d5298b5320a62a00a0802a014200940308023e, 0x14b0280b434c8334a701407298050187700c17158020583000410e),
      (0xf129cb13a0a72a0d5298b5320a62a00a0802a014200940408024e, 0x14b0280b434c8334a701407298050189301013158020583000410e),
      (0xf129cb13a0a72a0d5298b5320a62a00a0802a014200940408024e, 0x14b0280b434c8334a701407298050189301013158020583000410e),
      (0xf129cb13a4a72a4d5298b5320a62a00a0802a014200940308023e, 0x14b0280b434c8334a701407298050187700c17158020583000410e),
      (0xf129cb13a0a72a0d5298b5320a62a00a0802a014200940408024e, 0x14b0280b434c8334a701407298050189301013158020583000410e),
      (0xf129cb13a0a72a0d5298b5324a62a40a0802a014200940308023e, 0x14b0280b434e83b4a701407298050187700c17158020583000410e),
      (0xf129cb13a0a72a0d541915325064240a1004a014401140310043e, 0x14d0280d434c833507320c729c0501c7700c170de0185c5600816e),
      (0xf141d113a507424d5298b5320a62a00a0802a014200940308023e, 0x14b0280b434c833507320c72980501898010181dc0305c3000410e),
      (0xf129cb101060190e829ca8354a62d4c8298a8028802280520085e, 0x14b0280b434c83347700c1741cc831ca601406260040609301013e),
      (0xf129cb13a4a72a4d541915325064240a1004a014401140410044e, 0x14d0280d4ccc934d27324c729c0501c93010130e2018605600816e),
      (0xf129cb13a4a72a4d5298b5320a62a00a0802a014200940208022e, 0x14b0280b41cc831ca701407298050189801018158020583000410e),
      (0xf141d113a507424d5298b5324a62a40a0802a014200940408024e, 0x14b0280b4ccc934d27324c729805018930101315a629d83000410e),
      (0xf129cb13a0a72a0d5298b5324a62a40a0802a014200940208022e, 0x14b0280b41cc831ca701407298050187700c17158020583000410e)], ?_⟩
  decide +kernel

lemma passRows : ∀ r ∈ rowsRepsByte, rowPass r := by
  simp only [rowsRepsByte,List.mem_cons,List.not_mem_nil,or_false]
  intro r h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowPass0
  · exact rowPass1
  · exact rowPass2
  · exact rowPass3
  · exact rowPass4
  · exact rowPass5
  · exact rowPass6
  · exact rowPass7
  · exact rowPass8
  · exact rowPass9
  · exact rowPass10
  · exact rowPass11
  · exact rowPass12
  · exact rowPass13
  · exact rowPass14
  · exact rowPass15
  · exact rowPass16
  · exact rowPass17
  · exact rowPass18
  · exact rowPass19
  · exact rowPass20
  · exact rowPass21
  · exact rowPass22
  · exact rowPass23
  · exact rowPass24
  · exact rowPass25
  · exact rowPass26
  · exact rowPass27
  · exact rowPass28
  · exact rowPass29

lemma complete : ∀ r ∈ rowsRepsByte, ∀ c ∈ colsByte,
    possible 3 (byteFrom r c) 255 targetWord 2512702 = false := by
  intro r hr c hc
  obtain ⟨entries,pass⟩ := passRows r hr
  exact testRow_sound r (repRow_mem r hr) entries pass c hc

theorem exactNegation :
    ¬ ∃ gs : List (Gate Cell), gs.length ≤ 7 ∧ target ∈ gs.foldl step oneSided :=
  by
    apply reduced_certificates
    intro r hm c hn
    rw [←repRow_fst] at hm
    rw [←col_fst] at hn
    obtain ⟨a,aIn,rfl⟩ := List.mem_map.mp hm
    obtain ⟨b,bIn,rfl⟩ := List.mem_map.mp hn
    exact ⟨byteFrom a b, encodedFrom a b (row_codes a (repRow_mem a aIn)) (col_codes b bIn),
      complete a aIn b bIn⟩

end PEqualNP.Outside.L_meta_61449_aux

theorem PEqualNP.Outside.L_meta_61449 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31041729 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) :=
  PEqualNP.Outside.L_meta_61449_aux.exactNegation
