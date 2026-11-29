import Mathlib.Data.Tree.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_meta_61263

open Classical

abbrev Cell := Fin 5 × Fin 5
abbrev Table := Set Cell
abbrev Gate := Table × Table × Bool
abbrev Term := BinaryTree (Table ⊕ Bool)

def gateSet (b : Bool) (x y : Table) : Table := if b then x ∩ y else x ∪ y
def extend (A : Set Table) (g : Gate) : Set Table :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = gateSet g.2.2 g.1 g.2.1}
def rowLike (x : Table) : Prop := ∃ t : Set (Fin 5), x = {p | p.1 ∈ t}
def colLike (x : Table) : Prop := ∃ t : Set (Fin 5), x = {p | p.2 ∈ t}
def free : Set Table := {t | rowLike t ∨ colLike t}

def atom (x : Table) : Term := .node (.inl x) .nil .nil
def join (op : Bool) (x y : Term) : Term := .node (.inr op) x y

noncomputable def atoms : Term → Finset Table
  | .nil => ∅
  | .node (.inl x) _ _ => {x}
  | .node (.inr _) x y => atoms x ∪ atoms y

noncomputable def linear : Term → Prop
  | .nil => True
  | .node (.inl _) _ _ => True
  | .node (.inr _) x y => linear x ∧ linear y ∧ Disjoint (atoms x) (atoms y)

def value : Term → Table
  | .nil => ∅
  | .node (.inl x) _ _ => x
  | .node (.inr b) x y => gateSet b (value x) (value y)

noncomputable def replace (o a b : Table) (k : Bool) : Term → Term
  | .nil => .nil
  | .node (.inl x) l r => if x = o then join k (atom a) (atom b) else .node (.inl x) l r
  | .node (.inr op) l r => join op (replace o a b k l) (replace o a b k r)

lemma replace_mem (t : Term) (o a b x : Table) (op : Bool) :
    x ∈ atoms (replace o a b op t) ↔
      (x ∈ atoms t ∧ x ≠ o) ∨ (o ∈ atoms t ∧ (x = a ∨ x = b)) := by
  classical
  induction t with
  | nil => simp [atoms, replace]
  | node v l r ihl ihr =>
    cases v with
    | inl u =>
      by_cases h : u = o
      · subst u
        simp [atoms, replace, join, atom]
      · simp only [replace, ite_eq_right h, atoms, Finset.mem_singleton]
        constructor
        · intro he
          exact Or.inl ⟨he, fun hc => h (he.symm.trans hc)⟩
        · rintro (⟨he, _⟩ | ⟨ho, _⟩)
          · exact he
          · exact (h ho.symm).elim
    | inr k =>
      simp only [replace, join, atoms, Finset.mem_union, ihl, ihr]
      constructor
      · intro h
        rcases h with h | h
        · rcases h with ⟨hx, hn⟩ | ⟨ho, hc⟩
          · exact Or.inl ⟨Or.inl hx, hn⟩
          · exact Or.inr ⟨Or.inl ho, hc⟩
        · rcases h with ⟨hx, hn⟩ | ⟨ho, hc⟩
          · exact Or.inl ⟨Or.inr hx, hn⟩
          · exact Or.inr ⟨Or.inr ho, hc⟩
      · intro h
        rcases h with ⟨hx, hn⟩ | ⟨ho, hc⟩
        · rcases hx with hx | hx
          · exact Or.inl (Or.inl ⟨hx, hn⟩)
          · exact Or.inr (Or.inl ⟨hx, hn⟩)
        · rcases ho with ho | ho
          · exact Or.inl (Or.inr ⟨ho, hc⟩)
          · exact Or.inr (Or.inr ⟨ho, hc⟩)

lemma replace_linear (t : Term) (o a b : Table) (op : Bool) (h : linear t) (hab : a ≠ b)
    (fresh : ∀ x ∈ atoms t, x ≠ o → x ≠ a ∧ x ≠ b) :
    linear (replace o a b op t) := by
  classical
  induction t with
  | nil => trivial
  | node v l r ihl ihr =>
    cases v with
    | inl u =>
      by_cases h' : u = o <;> simp [replace, h', join, atom, linear, atoms, hab]
    | inr k =>
      obtain ⟨hl, hr, hd⟩ := h
      have fl : ∀ x ∈ atoms l, x ≠ o → x ≠ a ∧ x ≠ b :=
        fun x hx => fresh x (Finset.mem_union_left _ hx)
      have fr : ∀ x ∈ atoms r, x ≠ o → x ≠ a ∧ x ≠ b :=
        fun x hx => fresh x (Finset.mem_union_right _ hx)
      refine ⟨ihl hl fl, ihr hr fr, Finset.disjoint_left.mpr ?_⟩
      intro x hx hy
      rw [replace_mem] at hx hy
      rcases hx with ⟨hx, hxo⟩ | ⟨ho, hxa | hxb⟩ <;>
        rcases hy with ⟨hy, hyo⟩ | ⟨ho', hya | hyb⟩
      · exact (Finset.disjoint_left.mp hd) hx hy
      · exact (fl x hx hxo).1 hya
      · exact (fl x hx hxo).2 hyb
      · exact (fr x hy hyo).1 hxa
      · exact (Finset.disjoint_left.mp hd) ho ho'
      · exact (Finset.disjoint_left.mp hd) ho ho'
      · exact (fr x hy hyo).2 hxb
      · exact (Finset.disjoint_left.mp hd) ho ho'
      · exact (Finset.disjoint_left.mp hd) ho ho'

lemma replace_value (t : Term) (o a b : Table) (op : Bool) (h : gateSet op a b = o) :
    value (replace o a b op t) = value t := by
  classical
  induction t with
  | nil => rfl
  | node v l r ihl ihr =>
    cases v with
    | inl x =>
      by_cases hx : x = o
      · simp [replace, hx, value, join, atom, h]
      · simp [replace, hx, value]
    | inr k => simp [replace, join, value, ihl, ihr]

def closed (P : Table → Prop) : Prop :=
  ∀ b a c, P a → P c → P (gateSet b a c)

def derives (V W : Finset Table) : Prop :=
  ∀ P, closed P → (∀ v ∈ V, P v) → ∀ w ∈ W, P w

lemma frontier (gs : List Gate) (A : Set Table) (W : Finset Table)
    (hW : ∀ w ∈ W, w ∈ gs.foldl extend A) :
    ∃ V : Finset Table, (∀ v ∈ V, v ∈ A) ∧ V.card ≤ W.card + gs.length ∧ derives V W ∧
      (V.card = W.card + gs.length → ∀ f : Term, linear f → atoms f = W →
       ∃ f' : Term, linear f' ∧ atoms f' = V ∧ value f' = value f) := by
  classical
  induction gs generalizing A with
  | nil =>
    exact ⟨W, hW, by simp, fun _ _ hp => hp, fun _ f hf hs => ⟨f, hf, hs, rfl⟩⟩
  | cons g gs ih =>
    obtain ⟨V, hV, hsize, hderive, hform⟩ := ih (extend A g) hW
    let o := gateSet g.2.2 g.1 g.2.1
    have previous : ∀ v ∈ V, v ≠ o → v ∈ A := by
      intro v hv hn
      rcases hV v hv with ha | ⟨_, _, he⟩
      · exact ha
      · exact (hn he).elim
    by_cases hcase : o ∈ V ∧ o ∉ A
    · obtain ⟨hg1, hg2⟩ : g.1 ∈ A ∧ g.2.1 ∈ A := by
        rcases hV o hcase.1 with ha | ⟨h1, h2, _⟩
        · exact (hcase.2 ha).elim
        · exact ⟨h1, h2⟩
      let old := V.erase o
      let U := insert g.1 (insert g.2.1 old)
      have ho : old.card + 1 = V.card := Finset.card_erase_add_one hcase.1
      have h1 := Finset.card_insert_le g.1 (insert g.2.1 old)
      have h2 := Finset.card_insert_le g.2.1 old
      refine ⟨U, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases (show u = g.1 ∨ u = g.2.1 ∨ u ∈ old by simpa [U] using hu) with rfl | rfl | hx
        · exact hg1
        · exact hg2
        · exact previous u (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
      · dsimp [U]
        omega
      · intro P hp hu
        apply hderive P hp
        intro v hv
        by_cases he : v = o
        · subst v
          exact hp _ _ _ (hu _ (by simp [U])) (hu _ (by simp [U]))
        · exact hu v (by simp [U, old, hv, he])
      · intro hsat f hf hatoms
        simp only [List.length_cons] at hsat
        have hu : U.card ≤ old.card + 2 := by dsimp [U]; omega
        have hVeq : V.card = W.card + gs.length := by omega
        have hUeq : U.card = old.card + 2 := by omega
        have hnotA : g.1 ∉ insert g.2.1 old := by
          intro hh
          have heq : U = insert g.2.1 old := Finset.insert_eq_of_mem hh
          rw [heq] at hUeq
          omega
        have hnotB : g.2.1 ∉ old := by
          intro hh
          have heq : U = insert g.1 old := by simp [U, Finset.insert_eq_of_mem hh]
          have hb := Finset.card_insert_le g.1 old
          rw [heq] at hUeq
          omega
        obtain ⟨f', hf', hfv, hval⟩ := hform hVeq f hf hatoms
        refine ⟨replace o g.1 g.2.1 g.2.2 f', replace_linear f' _ _ _ _ hf' ?_ ?_, ?_, ?_⟩
        · exact fun he => hnotA (by simp [he])
        · intro x hx hxne
          have hm : x ∈ old := Finset.mem_erase.mpr ⟨hxne, hfv ▸ hx⟩
          exact ⟨fun he => hnotA (Finset.mem_insert_of_mem (he ▸ hm)), fun he => hnotB (he ▸ hm)⟩
        · ext x
          rw [replace_mem, hfv]
          simp [U, old, hcase.1, Finset.mem_erase]
          tauto
        · exact (replace_value f' o _ _ _ rfl).trans hval
    · refine ⟨V, ?_, ?_, hderive, ?_⟩
      · intro v hv
        by_cases he : v = o
        · subst v
          by_contra hn
          exact hcase ⟨hv, hn⟩
        · exact previous v hv he
      · simp only [List.length_cons]
        omega
      · intro hs
        simp only [List.length_cons] at hs
        omega

abbrev Mask := Fin 32
abbrev Break := Fin 5 × Fin 5 × Fin 5
def bit (a : Mask) (i : Fin 5) : Bool := Nat.testBit a.val i.val

def pack (f : Fin 5 → Bool) : Mask :=
  ⟨(f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat + 16*(f 4).toNat, by
    have lim (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have h0 := lim (f 0)
    have h1 := lim (f 1)
    have h2 := lim (f 2)
    have h3 := lim (f 3)
    have h4 := lim (f 4)
    omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma bit_pack : ∀ f : Fin 5 → Bool, ∀ i : Fin 5, bit (pack f) i = f i := by decide +kernel

def im (a : Mask) (i j : Fin 5) : Bool := !bit a i || bit a j
def avoids (cuts : List Break) (a b c : Mask) : Bool :=
  cuts.all fun (i,j,_) => !(im a i j && (im b i j && im c i j))

def rowCuts : List Break :=
  [(4,3,4),(3,2,3),(2,4,1),(1,0,1),(0,1,0),(4,1,0),
   (1,3,1),(3,0,2),(2,1,0),(1,4,1),(3,1,0),(4,2,3)]
def colCuts : List Break :=
  [(4,1,4),(3,4,3),(1,3,1),(0,2,0),(2,4,2),(1,0,1),
   (2,1,3),(0,3,0),(2,3,2),(3,1,3),(1,2,1)]

def target : Table := {p | Nat.testBit 30841921 (5 * p.1.val + p.2.val) = true}
def hit (p : Cell) : Bool := Nat.testBit 30841921 (5 * p.1.val + p.2.val)
def rowSet (a : Mask) : Table := {p | bit a p.1 = true}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma force_rows : ∀ a b c : Mask, avoids rowCuts a b c = true →
    ({a,b,c} : Finset Mask) = {6,21,24} := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma force_cols : ∀ a b c : Mask, avoids colCuts a b c = false := by decide +kernel

lemma row_cert : ∀ d ∈ rowCuts,
    hit (d.1,d.2.2) = true ∧ hit (d.2.1,d.2.2) = false := by decide +kernel

lemma col_cert : ∀ d ∈ colCuts,
    hit (d.2.2,d.1) = true ∧ hit (d.2.2,d.2.1) = false := by decide +kernel

lemma bit_follow (a : Mask) (i j : Fin 5) (hc : im a i j = true)
    (hi : bit a i = true) : bit a j = true := by simpa [im, hi] using hc

lemma axis_codes (m : Fin 5 → Fin 5 → Cell) (cuts : List Break) (S V : Finset Table)
    (hS : S.card ≤ 3)
    (same : ∀ s ∈ S, ∀ i j k, m i j ∈ s ↔ m i k ∈ s)
    (other : ∀ s ∈ V, s ∉ S → ∀ i j k, m i k ∈ s ↔ m j k ∈ s)
    (us : ∀ P, closed P → (∀ s ∈ V, P s) → P target)
    (cert : ∀ d ∈ cuts, hit (m d.1 d.2.2) = true ∧ hit (m d.2.1 d.2.2) = false) :
    ∃ a b c : Mask, avoids cuts a b c = true ∧
      (∀ s ∈ S, ∃ d ∈ ({a,b,c} : Finset Mask),
        ∀ i j, m i j ∈ s ↔ bit d i = true) ∧
      (S.card < 3 → c = 0) := by
  classical
  let pick (n : Nat) := S.toList.getD n ∅
  let get (n : Nat) := pack (fun i => decide (m i 0 ∈ pick n))
  have same_pick (n : Nat) (i j : Fin 5) : m i j ∈ pick n ↔ bit (get n) i = true := by
    simp only [get, bit_pack, decide_eq_true_eq]
    by_cases hn : n < S.toList.length
    · have hp : pick n ∈ S := by
        rw [← Finset.mem_toList]
        simp only [pick, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
        exact List.getElem_mem hn
      exact same _ hp i j 0
    · simp [pick, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)]
  have codes : ∀ s ∈ S, ∃ d ∈ ({get 0, get 1, get 2} : Finset Mask),
      ∀ i j, m i j ∈ s ↔ bit d i = true := by
    intro s hs
    obtain ⟨n, hn, he⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hs)
    have hp : pick n = s := by
      simp [pick, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, he]
    refine ⟨get n, ?_, fun i j => hp ▸ same_pick n i j⟩
    have hn3 : n < 3 := lt_of_lt_of_le hn (by simpa using hS)
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl | rfl <;> simp
  refine ⟨get 0, get 1, get 2, ?_, codes, ?_⟩
  · rw [avoids, List.all_eq_true]
    rintro ⟨i,j,k⟩ hd
    cases hc : im (get 0) i j && (im (get 1) i j && im (get 2) i j) with
    | false => simp [hc]
    | true =>
      exfalso
      simp only [Bool.and_eq_true] at hc
      have hkeep : m i k ∈ target → m j k ∈ target := by
        refine us (fun s => m i k ∈ s → m j k ∈ s) ?_ ?_
        · intro b x y hx hy
          cases b
          · exact Or.imp hx hy
          · exact fun h => ⟨hx h.1, hy h.2⟩
        · intro s hv hh
          by_cases hs : s ∈ S
          · obtain ⟨d, hd, hh'⟩ := codes s hs
            have hb := (hh' i k).mp hh
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            apply (hh' j k).mpr
            rcases hd with rfl | rfl | rfl
            · exact bit_follow _ _ _ hc.1 hb
            · exact bit_follow _ _ _ hc.2.1 hb
            · exact bit_follow _ _ _ hc.2.2 hb
          · exact (other s hv hs i j k).mp hh
      obtain ⟨hpos, hneg⟩ := cert (i,j,k) hd
      have hv : hit (m j k) = true := hkeep hpos
      rw [hneg] at hv
      contradiction
  · intro hlt
    have hn : S.toList.length ≤ 2 := by simpa using (show S.card ≤ 2 by omega)
    have hp : pick 2 = ∅ := by
      simp [pick, List.getD_eq_getElem?_getD, List.getElem?_eq_none hn]
    simp only [get, hp, Set.mem_empty_iff_false, decide_false]
    decide

def combine (k a b : Bool) : Bool := if k then a && b else a || b
def run (e : Table → Bool) : Term → Bool
  | .nil => false
  | .node (.inl x) _ _ => e x
  | .node (.inr b) l r => combine b (run e l) (run e r)

lemma run_eq (t : Term) (e d : Table → Bool) (h : ∀ s ∈ atoms t, e s = d s) :
    run e t = run d t := by
  classical
  induction t with
  | nil => rfl
  | node v l r ihl ihr =>
    cases v with
    | inl s => exact h s (by simp [atoms])
    | inr b =>
      have hl := ihl fun s hs => h s (Finset.mem_union_left _ hs)
      have hr := ihr fun s hs => h s (Finset.mem_union_right _ hs)
      simp only [run, hl, hr]

lemma combine_imp : ∀ b x y x' y' : Bool,
    (x = true → x' = true) → (y = true → y' = true) →
    combine b x y = true → combine b x' y' = true := by decide

lemma run_imp (t : Term) (e d : Table → Bool)
    (h : ∀ s ∈ atoms t, e s = true → d s = true) :
    run e t = true → run d t = true := by
  classical
  induction t with
  | nil => simp [run]
  | node v l r ihl ihr =>
    cases v with
    | inl s => exact h s (by simp [atoms])
    | inr b =>
      exact combine_imp b _ _ _ _ (ihl fun s hs => h s (Finset.mem_union_left _ hs))
        (ihr fun s hs => h s (Finset.mem_union_right _ hs))

open Classical in
noncomputable def reads (p : Cell) (s : Table) : Bool := decide (p ∈ s)

lemma run_mem (t : Term) (p : Cell) : run (reads p) t = true ↔ p ∈ value t := by
  induction t with
  | nil => simp [run, value]
  | node v l r ihl ihr =>
    cases v with
    | inl s => simp [reads, run, value]
    | inr b =>
      cases b <;> simp [run, value, combine, gateSet, Bool.and_eq_true, Bool.or_eq_true, ihl, ihr]

noncomputable def assign (e : Table → Bool) (u v : Table) (x y : Bool) (s : Table) : Bool :=
  if s = u then x else if s = v then y else e s

lemma ignore_first (t : Term) (e : Table → Bool) (u v : Table)
    (hu : u ∉ atoms t) (x x' y : Bool) :
    run (assign e u v x y) t = run (assign e u v x' y) t := by
  refine run_eq _ _ _ (fun s hs => ?_)
  have h : s ≠ u := by rintro rfl; exact hu hs
  simp [assign, h]

lemma ignore_second (t : Term) (e : Table → Bool) (u v : Table)
    (hv : v ∉ atoms t) (x y y' : Bool) :
    run (assign e u v x y) t = run (assign e u v x y') t := by
  refine run_eq _ _ _ (fun s hs => ?_)
  have h : s ≠ v := by rintro rfl; exact hv hs
  simp [assign, h]

def projects (t : Term) (e : Table → Bool) (u v : Table) (op : Bool) : Prop :=
  ∀ x y, run (assign e u v x y) t = combine op x y

lemma both_used (t : Term) (e : Table → Bool) (u v : Table)
    (h : projects t e u v true) : u ∈ atoms t ∧ v ∈ atoms t := by
  classical
  constructor
  · by_contra hu
    have he := ignore_first t e u v hu false true true
    rw [h false true, h true true] at he
    contradiction
  · by_contra hv
    have he := ignore_second t e u v hv true false true
    rw [h true false, h true true] at he
    contradiction

lemma combine_comm (b x y : Bool) : combine b x y = combine b y x := by
  cases b <;> simp [combine, Bool.and_comm, Bool.or_comm]

lemma cancel_constant : ∀ b op c : Bool, ∀ f : Bool → Bool → Bool,
    (∀ x y, combine b (f x y) c = combine op x y) →
    (∀ x y, f x y = combine op x y) := by decide

lemma no_cross : ∀ b : Bool, ∀ l r : Bool → Bool,
    (∀ x y, combine b (l x) (r y) = combine (!b) x y) → False := by decide

lemma projects_swap (t s : Term) (e : Table → Bool) (u v : Table) (b op : Bool)
    (h : projects (join b t s) e u v op) : projects (join b s t) e u v op := by
  intro x y
  exact (combine_comm b _ _).trans (h x y)

lemma projects_drop (t s : Term) (e : Table → Bool) (u v : Table) (b op : Bool)
    (hu : u ∉ atoms s) (hv : v ∉ atoms s)
    (h : projects (join b t s) e u v op) : projects t e u v op := by
  apply cancel_constant b op (run (assign e u v false false) s)
  intro x y
  have ht := h x y
  change combine b (run (assign e u v x y) t) (run (assign e u v x y) s) = _ at ht
  rw [ignore_first s e u v hu x false y, ignore_second s e u v hv false y false] at ht
  exact ht

lemma projects_cross (t s : Term) (e : Table → Bool) (u v : Table) (b : Bool)
    (hv : v ∉ atoms t) (hu : u ∉ atoms s)
    (h : projects (join b t s) e u v (!b)) : False := by
  apply no_cross b (fun x => run (assign e u v x false) t)
    (fun y => run (assign e u v false y) s)
  intro x y
  have ht := h x y
  change combine b (run (assign e u v x y) t) (run (assign e u v x y) s) = _ at ht
  rw [ignore_second t e u v hv x y false, ignore_first s e u v hu x false y] at ht
  exact ht

lemma projects_cannot_flip (t : Term) (u v : Table) (e d : Table → Bool)
    (huv : u ≠ v) (hl : linear t)
    (hA : projects t e u v true) (hO : projects t d u v false) : False := by
  classical
  have crosses (l r : Term) (b : Bool) (hv : v ∉ atoms l) (hu : u ∉ atoms r)
      (ha : projects (join b l r) e u v true) (ho : projects (join b l r) d u v false) : False := by
    cases b
    · exact projects_cross l r e u v false hv hu ha
    · exact projects_cross l r d u v true hv hu ho
  induction t with
  | nil =>
    have h := hA true true
    contradiction
  | node x l r ihl ihr =>
    have ⟨hu, hv⟩ := both_used _ _ _ _ hA
    cases x with
    | inl a =>
      simp only [atoms, Finset.mem_singleton] at hu hv
      exact huv (hu.trans hv.symm)
    | inr b =>
      obtain ⟨hl', hr', hd⟩ := hl
      have swapA := projects_swap l r e u v b true hA
      have swapO := projects_swap l r d u v b false hO
      have hdisj := Finset.disjoint_left.mp hd
      rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
      · exact ihl hl' (projects_drop l r e u v b true (hdisj hu) (hdisj hv) hA)
          (projects_drop l r d u v b false (hdisj hu) (hdisj hv) hO)
      · exact crosses l r b (fun h => hdisj h hv) (hdisj hu) hA hO
      · exact crosses r l b (hdisj hv) (fun h => hdisj h hu) swapA swapO
      · exact ihr hr' (projects_drop r l e u v b true (fun h => hdisj h hu) (fun h => hdisj h hv) swapA)
          (projects_drop r l d u v b false (fun h => hdisj h hu) (fun h => hdisj h hv) swapO)

def ownSources (s : Table) : Prop :=
  s = rowSet 6 ∨ s = rowSet 21 ∨ s = rowSet 24 ∨ colLike s

lemma row_const {s : Table} (h : rowLike s) (i j k : Fin 5) :
    (i,j) ∈ s ↔ (i,k) ∈ s := by
  obtain ⟨u, rfl⟩ := h
  rfl

lemma col_const {s : Table} (h : colLike s) (i j k : Fin 5) :
    (j,i) ∈ s ↔ (k,i) ∈ s := by
  obtain ⟨u, rfl⟩ := h
  rfl

lemma small_tree (gs : List Gate) (hlim : gs.length ≤ 6) (hm : target ∈ gs.foldl extend free) :
    ∃ t : Term, linear t ∧ value t = target ∧ ∀ s ∈ atoms t, ownSources s := by
  classical
  have hsingle : ∀ w ∈ ({target} : Finset Table), w ∈ gs.foldl extend free := by simpa
  obtain ⟨V, hV, hcard, huse, hform⟩ := frontier gs free {target} hsingle
  have use : ∀ P, closed P → (∀ v ∈ V, P v) → P target :=
    fun P hp hbase => huse P hp hbase target (by simp)
  let rows := V.filter rowLike
  let cols := V.filter (fun s => ¬rowLike s)
  have hsum : rows.card + cols.card = V.card := Finset.card_filter_add_card_filter_not rowLike
  have hv7 : V.card ≤ 7 := by
    simp only [Finset.card_singleton] at hcard
    omega
  have colOf (s : Table) (hs : s ∈ V) (hn : ¬rowLike s) : colLike s :=
    (hV s hs).resolve_left hn
  have hcols : 4 ≤ cols.card := by
    by_contra hc
    have hc3 : cols.card ≤ 3 := by omega
    have other : ∀ s ∈ V, s ∉ cols → ∀ i j k : Fin 5, (k,i) ∈ s ↔ (k,j) ∈ s := by
      intro s hs hns i j k
      have hr : rowLike s := by
        by_contra hn
        exact hns (Finset.mem_filter.mpr ⟨hs,hn⟩)
      exact row_const hr k i j
    obtain ⟨a,b,c,habc,_,_⟩ := axis_codes (fun j i => (i,j)) colCuts cols V hc3
      (fun s hs i j k =>
        let h := Finset.mem_filter.mp hs
        col_const (colOf s h.1 h.2) i j k) other use col_cert
    have hz := force_cols a b c
    rw [hz] at habc
    contradiction
  have hrows : rows.card ≤ 3 := by omega
  obtain ⟨a,b,c,habc,hcodes,hpad⟩ := axis_codes (fun i j => (i,j)) rowCuts rows V hrows
    (fun s hs i j k => row_const (Finset.mem_filter.mp hs).2 i j k)
    (fun s hs hn i j k => col_const (colOf s hs (fun hr => hn (Finset.mem_filter.mpr ⟨hs,hr⟩))) k i j)
    use row_cert
  have hrigid := force_rows a b c habc
  have hrow3 : 3 ≤ rows.card := by
    by_contra hl
    have hz := hpad (by omega)
    have hmem : (0 : Mask) ∈ ({a,b,c} : Finset Mask) := by rw [← hz]; simp
    rw [hrigid] at hmem
    exact (show (0 : Mask) ∉ ({6,21,24} : Finset Mask) by decide) hmem
  have hsat : V.card = ({target} : Finset Table).card + gs.length := by
    simp only [Finset.card_singleton] at hcard ⊢
    omega
  obtain ⟨t, ht, hstock, hv⟩ := hform hsat (atom target) trivial rfl
  refine ⟨t, ht, hv, ?_⟩
  intro s hs
  rw [hstock] at hs
  by_cases hr : rowLike s
  · obtain ⟨d, hd, hm⟩ := hcodes s (Finset.mem_filter.mpr ⟨hs,hr⟩)
    have hset : s = rowSet d := by
      ext p
      exact hm p.1 p.2
    rw [hrigid] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [hset]
    rcases hd with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (colOf s hs hr)))

lemma row_eval (a : Mask) (i j : Fin 5) : reads (i,j) (rowSet a) = bit a i := by
  cases h : bit a i <;> simp [reads, rowSet, h]

lemma col_eval {s : Table} (h : colLike s) (i i' j : Fin 5) :
    reads (i,j) s = reads (i',j) s := by
  obtain ⟨u,rfl⟩ := h
  rfl

lemma view_row (t : Term) (h : ∀ s ∈ atoms t, ownSources s) (i j : Fin 5)
    (h6 : bit 6 i = false) :
    run (assign (reads (0,j)) (rowSet 21) (rowSet 24) (bit 21 i) (bit 24 i)) t =
      run (reads (i,j)) t := by
  apply run_eq
  intro s hs
  by_cases h21 : s = rowSet 21
  · subst s
    simp [assign, row_eval]
  by_cases h24 : s = rowSet 24
  · subst s
    simp [assign, h21, row_eval]
  simp only [assign, ite_eq_right h21, ite_eq_right h24]
  rcases h s hs with h6' | h21' | h24' | hc
  · subst s
    rw [row_eval, row_eval, h6]
    decide
  · exact (h21 h21').elim
  · exact (h24 h24').elim
  · exact col_eval hc _ _ _

lemma zero_to_one (t : Term) (h : ∀ s ∈ atoms t, ownSources s) (j : Fin 5) :
    run (assign (reads (0,j)) (rowSet 21) (rowSet 24) false false) t = true →
      run (reads (1,j)) t = true := by
  apply run_imp
  intro s hs
  by_cases h21 : s = rowSet 21
  · simp [assign, h21]
  by_cases h24 : s = rowSet 24
  · simp [assign, h24]
  simp only [assign, ite_eq_right h21, ite_eq_right h24]
  rcases h s hs with h6' | h21' | h24' | hc
  · subst s
    rw [row_eval, row_eval]
    decide
  · exact (h21 h21').elim
  · exact (h24 h24').elim
  · rw [col_eval hc (0 : Fin 5) 1 j]
    exact id

lemma target_read (t : Term) (h : value t = target) (i j : Fin 5) :
    run (reads (i,j)) t = hit (i,j) := by
  have he := run_mem t (i,j)
  rw [h] at he
  change run (reads (i,j)) t = true ↔ hit (i,j) = true at he
  cases hu : run (reads (i,j)) t <;> cases hv : hit (i,j) <;> simp_all

lemma column_view (t : Term) (h : ∀ s ∈ atoms t, ownSources s) (hval : value t = target)
    (j : Fin 5) :
    (run (assign (reads (0,j)) (rowSet 21) (rowSet 24) true false) t = hit (0,j)) ∧
    (run (assign (reads (0,j)) (rowSet 21) (rowSet 24) false true) t = hit (3,j)) ∧
    (run (assign (reads (0,j)) (rowSet 21) (rowSet 24) true true) t = hit (4,j)) := by
  exact ⟨(view_row t h 0 j (by decide)).trans (target_read t hval 0 j),
    (view_row t h 3 j (by decide)).trans (target_read t hval 3 j),
    (view_row t h 4 j (by decide)).trans (target_read t hval 4 j)⟩

lemma zero_view (t : Term) (h : ∀ s ∈ atoms t, ownSources s) (hval : value t = target)
    (j : Fin 5) (hzero : hit (1,j) = false) :
    run (assign (reads (0,j)) (rowSet 21) (rowSet 24) false false) t = false := by
  cases hv : run (assign (reads (0,j)) (rowSet 21) (rowSet 24) false false) t
  · rfl
  · have hp := zero_to_one t h j hv
    rw [target_read t hval 1 j, hzero] at hp
    contradiction

lemma masks_distinct : rowSet 21 ≠ rowSet 24 := by
  intro h
  have hd : (0,0) ∈ rowSet 21 := by
    change bit 21 0 = true
    decide
  rw [h] at hd
  have hn : ¬((0,0) ∈ rowSet 24) := by
    change ¬ bit 24 0 = true
    decide
  exact hn hd

lemma impossible (gs : List Gate) (hlim : gs.length ≤ 6) (hm : target ∈ gs.foldl extend free) :
    False := by
  obtain ⟨t, ht, hv, hs⟩ := small_tree gs hlim hm
  have hA : projects t (reads (0,4)) (rowSet 21) (rowSet 24) true := by
    obtain ⟨h10,h01,h11⟩ := column_view t hs hv 4
    have h00 := zero_view t hs hv 4 (by decide)
    intro a b
    cases a <;> cases b
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hO : projects t (reads (0,0)) (rowSet 21) (rowSet 24) false := by
    obtain ⟨h10,h01,h11⟩ := column_view t hs hv 0
    have h00 := zero_view t hs hv 0 (by decide)
    intro a b
    cases a <;> cases b
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  exact projects_cannot_flip t _ _ _ _ masks_distinct ht hA hO

end PEqualNP.Outside.L_meta_61263

open PEqualNP.Outside.L_meta_61263 in
theorem PEqualNP.Outside.L_meta_61263 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30841921 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlim, hm⟩
  exact impossible gs hlim hm
