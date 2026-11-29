import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61513_aux

def code (a b c d e : Fin 8) (j : Fin 5) : Fin 8 := [a,b,c,d,e].getD j.val 0
def line (side : Bool) (j : Fin 5) := (if side then [1,6,11,19,28] else [13,14,18,20,24]).getD j.val 0
def clash (side : Bool) (a b c d e : Fin 8) (i j : Fin 5) : Bool :=
  let x := (code a b c d e i).val
  let y := (code a b c d e j).val
  decide (x &&& y = x) && decide (line side i &&& line side j ≠ line side i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem three_bits_fail : ∀ (side : Bool) (a b c d e : Fin 8),
    ∃ i j : Fin 5, clash side a b c d e i j = true := by
  decide +kernel

theorem projection_layout (i j : Fin 5) :
    (line true i).testBit j.val = (29994177 : Nat).testBit (5*i.val+j.val) ∧
    (line false j).testBit i.val = (29994177 : Nat).testBit (5*i.val+j.val) := by
  fin_cases i <;> fin_cases j <;> decide

def cell (color : Bool) (p : Fin 5 × Fin 5) : Prop :=
  (29994177 : Nat).testBit (5*p.1.val+p.2.val) = color
def diag (color : Bool) (i : Fin 5) : Fin 5 :=
  (if color then [0,1,3,4,2] else [1,3,4,2,0]).getD i.val 0
instance (b : Bool) (p : Fin 5 × Fin 5) : Decidable (cell b p) := by unfold cell; infer_instance

theorem pairs : ∀ b : Bool, (∀ i, cell b (i,diag b i)) ∧
    ∀ i j, i ≠ j → ¬cell b (i,diag b j) ∨ ¬cell b (j,diag b i) := by decide +kernel

theorem five_rectangles (b : Bool) (k : Nat) (A B : Fin k → Set (Fin 5))
    (cover : ∀ i j, cell b (i,j) ↔ ∃ t, i ∈ A t ∧ j ∈ B t) : 5 ≤ k := by
  classical
  have h i := (cover i (diag b i)).mp ((pairs b).1 i)
  choose pick hh using h
  have hinj : Function.Injective pick := by
    intro i j e
    by_contra hne
    have ri := (hh i).1; have ci := (hh i).2
    have rj := (hh j).1; have cj := (hh j).2
    rw [←e] at rj cj
    exact ((pairs b).2 i j hne).elim (fun f => f ((cover _ _).mpr ⟨_,ri,cj⟩))
      (fun f => f ((cover _ _).mpr ⟨_,rj,ci⟩))
  simpa using Fintype.card_le_of_injective pick hinj

abbrev U := Fin 5 × Fin 5
abbrev G := Set U × Set U × Bool
def free : Set (Set U) := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
  (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
def addGate (A : Set (Set U)) (g : G) := A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧
  z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def respects (S : Finset (Set U)) (p q : U) := ∀ t ∈ S, p ∈ t → q ∈ t

theorem cone (gs : List G) (A : Set (Set U)) (T : Finset (Set U))
    (avail : ∀ t ∈ T, t ∈ gs.foldl addGate A) :
    ∃ S : Finset (Set U), (∀ t ∈ S, t ∈ A) ∧ S.card ≤ T.card+gs.length ∧
      ∀ p q, respects S p q → respects T p q := by
  classical
  induction gs generalizing A T with
  | nil => exact ⟨T,avail,by simp,fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨X,ok,sz,rel⟩ := ih (addGate A g) T avail
    let a := g.1
    let b := g.2.1
    let z := if g.2.2 then a ∩ b else a ∪ b
    by_cases yes : z ∈ X ∧ z ∉ A
    · have hg := ok z yes.1
      obtain ⟨ha,hb,_⟩ := hg.resolve_left yes.2
      let S := insert a (insert b (X.erase z))
      have old {t} (ht : t ∈ X) (hne : t ≠ z) : t ∈ A := by
        rcases ok t ht with h | ⟨_,_,eq⟩
        · exact h
        · exact (hne eq).elim
      refine ⟨S,?_,?_,?_⟩
      · intro t ht
        simp only [S,Finset.mem_insert,Finset.mem_erase] at ht
        rcases ht with rfl | rfl | ⟨h₁,h₂⟩
        · exact ha
        · exact hb
        · exact old h₂ h₁
      · have u := Finset.card_insert_le a (insert b (X.erase z))
        have v := Finset.card_insert_le b (X.erase z)
        have e := Finset.card_erase_of_mem yes.1
        have s := Finset.card_pos.mpr ⟨z,yes.1⟩
        dsimp only [S]; simp only [List.length_cons]; omega
      · intro p q h
        apply rel p q
        intro t ht hp
        by_cases he : t = z
        · subst t
          have ra := h a (by simp [S])
          have rb := h b (by simp [S])
          unfold z at hp ⊢
          by_cases f : g.2.2 = true
          · rw [if_pos f] at hp ⊢; exact ⟨ra hp.1,rb hp.2⟩
          · rw [if_neg f] at hp ⊢; exact hp.elim (fun u => Or.inl (ra u)) (fun v => Or.inr (rb v))
        · exact h t (by simp [S,he,ht]) hp
    · refine ⟨X,?_,by simp only [List.length_cons]; omega,rel⟩
      intro t ht
      rcases ok t ht with h | ⟨_,_,eq⟩
      · exact h
      · change t = z at eq
        subst t
        by_contra h
        exact yes ⟨ht,h⟩

end PEqualNP.Outside.L_meta_61513_aux

namespace PEqualNP.Outside.L_meta_61513_aux
def xy (b : Bool) (i k : Fin 5) : U := if b then (i,k) else (k,i)
def sided (b : Bool) (t : Set U) := ∀ i k l : Fin 5, xy b i k ∈ t ↔ xy b i l ∈ t
def enc (a b c : Bool) : Fin 8 :=
  ⟨(if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0),by
    cases a <;> cases b <;> cases c <;> decide⟩
theorem enc_le : ∀ (a b c u v w : Bool),
    ((enc a b c).val &&& (enc u v w).val = (enc a b c).val) →
      (a → u) ∧ (b → v) ∧ (c → w) := by decide +kernel
theorem differs : ∀ x y : Fin 32, x.val &&& y.val ≠ x.val →
    ∃ k : Fin 5, x.val.testBit k.val = true ∧ y.val.testBit k.val = false := by decide +kernel

theorem obstruction (b : Bool) (C : Fin 5 → Fin 8) :
    ∃ i j k : Fin 5, ((C i).val &&& (C j).val = (C i).val) ∧
      cell true (xy b i k) ∧ ¬cell true (xy b j k) := by
  obtain ⟨i,j,cl⟩ := three_bits_fail b (C 0) (C 1) (C 2) (C 3) (C 4)
  have cc (v : Fin 5) : code (C 0) (C 1) (C 2) (C 3) (C 4) v = C v := by fin_cases v <;> rfl
  simp only [clash,cc,Bool.and_eq_true,decide_eq_true_eq] at cl
  have bound (v : Fin 5) : line b v < 32 := by cases b <;> fin_cases v <;> decide
  obtain ⟨k,hi,hj⟩ := differs ⟨_,bound i⟩ ⟨_,bound j⟩ cl.2
  refine ⟨i,j,k,cl.1,?_⟩
  cases b
  · exact ⟨((projection_layout k i).2).symm.trans hi,fun h => Bool.noConfusion
      (hj.symm.trans (((projection_layout k j).2).trans h))⟩
  · exact ⟨((projection_layout i k).1).symm.trans hi,fun h => Bool.noConfusion
      (hj.symm.trans (((projection_layout j k).1).trans h))⟩

theorem opposite (b : Bool) (t : Set U) (hf : t ∈ free) (hn : ¬sided b t) : sided (!b) t := by
  rcases hf with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> cases b <;> first | exact fun _ _ _ => Iff.rfl | exact (hn (fun _ _ _ => Iff.rfl)).elim

theorem side_count (b : Bool) (S : Finset (Set U)) (sf : ∀ t ∈ S, t ∈ free)
    (ok : ∀ p q, respects S p q → cell true p → cell true q) :
    4 ≤ (S.toList.filter (fun t => @decide (sided b t) (Classical.propDecidable _))).length := by
  classical
  let test := fun t => @decide (sided b t) (Classical.propDecidable _)
  let L := S.toList.filter test
  change 4 ≤ L.length
  by_contra! small
  let read := fun (j : Nat) (i : Fin 5) => decide (xy b i 0 ∈ L.getD j ∅)
  let C := fun i => enc (read 0 i) (read 1 i) (read 2 i)
  obtain ⟨i,j,k,leq,on,off⟩ := obstruction b C
  have ⟨h₀,h₁,h₂⟩ := enc_le _ _ _ _ _ _ leq
  apply off (ok _ _ ?_ on)
  intro t ht hit
  by_cases sd : sided b t
  · have mt : t ∈ L := List.mem_filter.mpr ⟨Finset.mem_toList.mpr ht,by simp [test,sd]⟩
    obtain ⟨n,h,he⟩ := List.mem_iff_getElem.mp mt
    have hget : L.getD n ∅ = t := (List.getD_eq_getElem _ _ h).trans he
    have path : read n i → read n j := by
      have bnd : n < 3 := by omega
      interval_cases n <;> assumption
    have path' : xy b i 0 ∈ t → xy b j 0 ∈ t := by simpa only [read,hget,decide_eq_true_eq] using path
    exact (sd j 0 k).1 (path' ((sd i k 0).1 hit))
  · have o := opposite b t (sf t ht) sd
    cases b <;> exact (o k i j).1 hit

theorem both_sides {t : Set U} (a : sided true t) (b : sided false t) (h : t.Nonempty) :
    t = Set.univ := by
  obtain ⟨⟨u,v⟩,hv⟩ := h
  apply Set.eq_univ_of_forall
  rintro ⟨i,j⟩
  exact (b j u i).mp ((a u v j).mp hv)

theorem count_sep {α : Type} (f g : α → Bool) (l : List α)
    (dis : ∀ x ∈ l, f x → ¬g x = true) :
    (l.filter f).length + (l.filter g).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ih (fun x hx => dis x (by simp [hx]))
    have ha := dis a (by simp)
    cases ef : f a <;> cases eg : g a <;> simp_all [List.filter_cons] <;> omega

theorem eight_sources (S : Finset (Set U)) (sf : ∀ t ∈ S, t ∈ free)
    (ok : ∀ p q, respects S p q → cell true p → cell true q) : 8 ≤ S.card := by
  classical
  let D := S.filter (fun t => t.Nonempty ∧ t ≠ Set.univ)
  have sub : D ⊆ S := Finset.filter_subset _ _
  have dok : ∀ p q, respects D p q → cell true p → cell true q := by
    intro p q h; apply ok
    intro t ht hp
    by_cases eq : t = Set.univ
    · simp [eq]
    · exact h _ (Finset.mem_filter.mpr ⟨ht,⟨p,hp⟩,eq⟩) hp
  let test := fun (b : Bool) (t : Set U) => @decide (sided b t) (Classical.propDecidable _)
  have f (b : Bool) : 4 ≤ (D.toList.filter (test b)).length := side_count b D (fun t ht => sf t (sub ht)) dok
  have dis := count_sep (test true) (test false) D.toList (by
    intro t ht h₁ h₂
    have hn := (Finset.mem_filter.mp (Finset.mem_toList.mp ht : t ∈ D)).2
    exact hn.2 (both_sides (of_decide_eq_true h₁) (of_decide_eq_true h₂) hn.1))
  have a := f true
  have b := f false
  have c := Finset.card_le_card sub
  simp only [Finset.length_toList] at dis
  omega

theorem program_floor (gs : List G)
    (sol : {p | cell true p} ∈ gs.foldl addGate free) : 7 ≤ gs.length := by
  classical
  obtain ⟨S,hf,sz,h⟩ := cone gs free {{p | cell true p}} (fun t ht => (Finset.mem_singleton.mp ht) ▸ sol)
  have lo := eight_sources S hf (fun p q h₁ => h p q h₁ _ (Finset.mem_singleton_self _))
  simp only [Finset.card_singleton] at sz
  omega

end PEqualNP.Outside.L_meta_61513_aux


namespace PEqualNP.Outside.L_meta_61513_aux.Search
def pos := [0,6,7,10,11,13,15,16,19,22,23,24]
def full := (2^25-1 : Nat)
def tar := (29994177 : Nat)
def sig (v : Nat) : Nat :=
  pos.foldr (fun p s => (s <<< 25) ||| (if v.testBit p then full ^^^ v else 0)) 0
def goal := sig tar
abbrev W := Nat × Nat
def wire (v : Nat) : W := (v,sig v)
def joint (ws : List W) := ws.foldr (fun w s => w.2 ||| s) 0
def small (v : Nat) (t : Nat) : Bool := (v &&& t) == v
def okay (ws : List W) : Bool := small goal (joint ws)
def proveDFS : Nat → List W → Bool
  | 0,ws => !(ws.any (fun w => w.1 == tar))
  | k+1,ws =>
    ws.all fun a => ws.all fun b =>
      if a.1 < b.1 then
        let rest := (ws.erase a).erase b
        let s := joint rest
        [a.1 &&& b.1,a.1 ||| b.1].all fun c =>
          let w := wire c
          !(small goal (w.2 ||| s)) || proveDFS k (w :: rest)
      else true
def row (a : Nat) : Nat := (List.range 5).foldr (fun i s => (s <<< 5) ||| (if a.testBit i then 31 else 0)) 0
def col (b : Nat) : Nat := b ||| (b <<< 5) ||| (b <<< 10) ||| (b <<< 15) ||| (b <<< 20)
def mask4 (side : Bool) (s : List Nat) : Bool :=
  let other := if side then col else row
  let own := if side then row else col
  okay ((s.map (fun a => wire (own a))) ++ ([1,2,4,8,16].map (fun a => wire (other a))))
def choices : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,a::xs => (choices k xs).map (a::·) ++ choices (k+1) xs
def pool := (List.range 30).map (·+1)
def possible (b : Bool) := (choices 4 pool).filter (mask4 b)
def start (a b : List Nat) := a.map (fun v => wire (row v)) ++ b.map (fun v => wire (col v))

def rows : List (List Nat) := [[2,13,20,24],
  [2,13,20,26],
  [2,13,22,24],
  [3,12,21,26],
  [3,12,22,25],
  [3,13,20,26],
  [3,13,22,24],
  [3,14,20,25],
  [3,14,21,24],
  [5,10,18,28],
  [5,10,19,28],
  [5,10,22,24],
  [5,10,22,25],
  [5,11,18,28],
  [5,11,22,24],
  [5,14,18,24],
  [5,14,18,25],
  [5,14,19,24],
  [6,9,18,28],
  [6,9,19,28],
  [6,9,20,26],
  [6,9,21,26],
  [6,10,13,16],
  [6,11,17,28],
  [6,11,21,24],
  [6,13,16,26],
  [6,13,17,26],
  [6,13,18,24],
  [6,13,19,24],
  [6,13,20,26],
  [6,13,21,26],
  [7,9,18,28],
  [7,9,20,26],
  [7,10,17,28],
  [7,10,20,25],
  [7,12,17,26],
  [7,12,18,25],
  [7,12,21,26],
  [7,13,20,26],
  [9,14,18,20],
  [9,14,18,21],
  [9,14,19,20],
  [10,13,16,22],
  [10,13,17,22],
  [10,13,18,20],
  [10,13,19,20],
  [10,13,22,24],
  [10,13,22,25],
  [11,12,17,22],
  [11,12,18,21],
  [11,12,22,25],
  [11,13,22,24],
  [15,22,26,29]]
def cols : List (List Nat) := [[3,12,21,26],
  [3,12,22,25],
  [3,13,20,26],
  [3,13,22,24],
  [3,14,20,25],
  [3,14,21,24],
  [5,10,19,28],
  [5,10,22,25],
  [5,11,18,28],
  [5,11,22,24],
  [5,14,18,25],
  [5,14,19,24],
  [6,9,19,28],
  [6,9,21,26],
  [6,11,17,28],
  [6,11,21,24],
  [6,13,17,26],
  [6,13,19,24],
  [7,9,18,28],
  [7,9,20,26],
  [7,10,17,28],
  [7,10,20,25],
  [7,12,17,26],
  [7,12,18,25],
  [9,14,18,21],
  [9,14,19,20],
  [10,13,17,22],
  [10,13,19,20],
  [11,12,17,22],
  [11,12,18,21]]

def checkRow (a : List Nat) := cols.all (fun b => proveDFS 7 (start a b))


set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear0 : checkRow (rows.getD 0 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear1 : checkRow (rows.getD 1 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear2 : checkRow (rows.getD 2 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear3 : checkRow (rows.getD 3 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear4 : checkRow (rows.getD 4 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear5 : checkRow (rows.getD 5 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear6 : checkRow (rows.getD 6 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear7 : checkRow (rows.getD 7 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear8 : checkRow (rows.getD 8 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear9 : checkRow (rows.getD 9 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear10 : checkRow (rows.getD 10 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear11 : checkRow (rows.getD 11 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear12 : checkRow (rows.getD 12 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear13 : checkRow (rows.getD 13 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear14 : checkRow (rows.getD 14 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear15 : checkRow (rows.getD 15 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear16 : checkRow (rows.getD 16 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear17 : checkRow (rows.getD 17 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear18 : checkRow (rows.getD 18 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear19 : checkRow (rows.getD 19 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear20 : checkRow (rows.getD 20 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear21 : checkRow (rows.getD 21 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear22 : checkRow (rows.getD 22 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear23 : checkRow (rows.getD 23 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear24 : checkRow (rows.getD 24 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear25 : checkRow (rows.getD 25 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear26 : checkRow (rows.getD 26 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear27 : checkRow (rows.getD 27 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear28 : checkRow (rows.getD 28 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear29 : checkRow (rows.getD 29 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear30 : checkRow (rows.getD 30 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear31 : checkRow (rows.getD 31 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear32 : checkRow (rows.getD 32 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear33 : checkRow (rows.getD 33 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear34 : checkRow (rows.getD 34 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear35 : checkRow (rows.getD 35 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear36 : checkRow (rows.getD 36 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear37 : checkRow (rows.getD 37 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear38 : checkRow (rows.getD 38 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear39 : checkRow (rows.getD 39 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear40 : checkRow (rows.getD 40 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear41 : checkRow (rows.getD 41 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear42 : checkRow (rows.getD 42 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear43 : checkRow (rows.getD 43 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear44 : checkRow (rows.getD 44 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear45 : checkRow (rows.getD 45 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear46 : checkRow (rows.getD 46 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear47 : checkRow (rows.getD 47 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear48 : checkRow (rows.getD 48 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear49 : checkRow (rows.getD 49 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear50 : checkRow (rows.getD 50 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear51 : checkRow (rows.getD 51 []) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem clear52 : checkRow (rows.getD 52 []) = true := by decide +kernel
theorem checked (i : Fin 53) : checkRow (rows.getD i.val []) = true := by
  fin_cases i
  · exact clear0
  · exact clear1
  · exact clear2
  · exact clear3
  · exact clear4
  · exact clear5
  · exact clear6
  · exact clear7
  · exact clear8
  · exact clear9
  · exact clear10
  · exact clear11
  · exact clear12
  · exact clear13
  · exact clear14
  · exact clear15
  · exact clear16
  · exact clear17
  · exact clear18
  · exact clear19
  · exact clear20
  · exact clear21
  · exact clear22
  · exact clear23
  · exact clear24
  · exact clear25
  · exact clear26
  · exact clear27
  · exact clear28
  · exact clear29
  · exact clear30
  · exact clear31
  · exact clear32
  · exact clear33
  · exact clear34
  · exact clear35
  · exact clear36
  · exact clear37
  · exact clear38
  · exact clear39
  · exact clear40
  · exact clear41
  · exact clear42
  · exact clear43
  · exact clear44
  · exact clear45
  · exact clear46
  · exact clear47
  · exact clear48
  · exact clear49
  · exact clear50
  · exact clear51
  · exact clear52

end PEqualNP.Outside.L_meta_61513_aux.Search


namespace PEqualNP.Outside.L_meta_61513_aux

def output : Set U := {p | cell true p}
def Fits (X : Finset (Set U)) := ∀ p q, respects X p q → p ∈ output → q ∈ output
def blend (op : Bool) (a b : Set U) := if op then a ∩ b else a ∪ b

theorem fit_step (r : Finset (Set U)) (a b : Set U) (op : Bool)
    (h : Fits (insert (blend op a b) r)) : Fits (insert a (insert b r)) := by
  classical
  intro p q hp; apply h
  intro t ht hit
  rcases Finset.mem_insert.mp ht with rfl | ht
  · have l := hp a (by simp)
    have r' := hp b (by simp)
    cases op
    · exact hit.elim (fun p => Or.inl (l p)) (fun p => Or.inr (r' p))
    · exact ⟨l hit.1,r' hit.2⟩
  · exact hp _ (by simp [ht]) hit

noncomputable section
open Classical in
inductive Trail : Finset (Set U) → Nat → Prop
  | stop : Trail {output} 0
  | merge {r : Finset (Set U)} {a b : Set U} {op : Bool} {n : Nat} :
    a ≠ b → a ∉ r → b ∉ r → blend op a b ∉ r → Trail (insert (blend op a b) r) n →
    Trail (insert a (insert b r)) (n+1)

theorem trail_fits {X n} (h : Trail X n) : Fits X := by
  induction h with
  | stop => exact fun p q h => h output (Finset.mem_singleton_self _)
  | merge _ _ _ _ _ ih => exact fit_step _ _ _ _ ih

abbrev Has (gs : List G) (X : Finset (Set U)) := ∀ t ∈ X, t ∈ gs.foldl addGate free
theorem floor_front {gs X} (ha : Has gs X) (f : Fits X) : 8 ≤ X.card + gs.length := by
  obtain ⟨S,h₁,h₂,h₃⟩ := cone gs free X ha
  exact (eight_sources S h₁ (fun p q h => f p q (h₃ p q h))).trans h₂

theorem unwind (gs : List G) (X : Finset (Set U)) (n : Nat) (t : Trail X n) (a : Has gs X)
    (budget : X.card+gs.length ≤ 8) :
    ∃ S : Finset (Set U), Has [] S ∧ S.card = 8 ∧ Trail S (gs.length + n) := by
  classical
  induction gs using List.reverseRecOn generalizing X n with
  | nil =>
    refine ⟨X,a,?_,by simpa using t⟩
    have := floor_front a (trail_fits t); simp at budget this; omega
  | append_singleton gs g ih =>
    let A := gs.foldl addGate free
    let z := blend g.2.2 g.1 g.2.1
    have mem (u) (hu : u ∈ X) : u ∈ addGate A g := by simpa [A,List.foldl_append] using a u hu
    have notall : ¬Has gs X := by
      intro ha
      have := floor_front ha (trail_fits t)
      simp only [List.length_append,List.length_singleton] at budget; omega
    obtain ⟨u,hh⟩ := Classical.not_forall.mp notall
    obtain ⟨hu,hna⟩ := Classical.not_imp.mp hh
    obtain ⟨hleft,hright,he⟩ := (mem u hu).resolve_left hna
    change u = z at he
    subst u
    let r := X.erase z
    have hx : insert z r = X := Finset.insert_erase hu
    have hr : ∀ u ∈ r, u ∈ A := by
      intro u hu
      obtain ⟨ne,memX⟩ := Finset.mem_erase.mp hu
      rcases mem u memX with h | ⟨_,_,h⟩
      · exact h
      · exact (ne h).elim
    let Y := insert g.1 (insert g.2.1 r)
    have hy : Has gs Y := by
      intro u hu; simp only [Y,Finset.mem_insert] at hu
      rcases hu with rfl | rfl | hu
      · exact hleft
      · exact hright
      · exact hr u hu
    have tz : Trail (insert z r) n := hx ▸ t
    have low := floor_front hy (fit_step r g.1 g.2.1 g.2.2 (trail_fits tz))
    have rel := Finset.card_erase_of_mem hu
    have pos := Finset.card_pos.mpr ⟨z,hu⟩
    change r.card = X.card-1 at rel
    have a₁ := Finset.card_insert_le g.2.1 r
    have a₂ := Finset.card_insert_le g.1 (insert g.2.1 r)
    simp only [List.length_append,List.length_singleton] at budget ⊢
    have sharp : Y.card = r.card+2 := by dsimp only [Y] at *; omega
    have more : g.1 ∉ insert g.2.1 r := by
      intro h; rw [show Y = insert g.2.1 r by exact Finset.insert_eq_of_mem h] at sharp; omega
    have both : g.1 ≠ g.2.1 ∧ g.1 ∉ r := by simpa only [Finset.mem_insert,not_or] using more
    have back : g.2.1 ∉ r := by
      intro h; dsimp only [Y] at sharp
      rw [Finset.insert_eq_of_mem h] at sharp
      have := Finset.card_insert_le g.1 r; omega
    have tr : Trail Y (n+1) := Trail.merge both.1 both.2 back (Finset.notMem_erase _ _) tz
    obtain ⟨S,hs,sz,path⟩ := ih Y (n+1) tr hy (by omega)
    exact ⟨S,hs,sz,by simpa only [Nat.add_assoc,Nat.add_comm 1 n] using path⟩

end
end PEqualNP.Outside.L_meta_61513_aux
namespace PEqualNP.Outside.L_meta_61513_aux
open Search
def view (v : Nat) : Set U := {p | v.testBit (5*p.1.val+p.2.val)}
def valSet (w : W) := view w.1
noncomputable def Vset (ws : List W) : Finset (Set U) := open Classical in (ws.map valSet).toFinset
def stable (ws : List W) := ∀ w ∈ ws, w.2 = sig w.1 ∧ w.1 < 2^25
theorem vmem {ws t} : t ∈ Vset ws ↔ ∃ w ∈ ws, valSet w = t := by
  classical
  simp only [Vset,List.mem_toFinset,List.mem_map]
theorem vcons (w : W) (ws : List W) : Vset (w::ws) = insert (valSet w) (Vset ws) := by
  classical
  ext t; simp [vmem,eq_comm]
theorem inj_view {v w : Nat} (hv : v<2^25) (hw : w<2^25) (eq : view v = view w) : v=w := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases lt : k<25
  · let p : U := (⟨k/5,by omega⟩,⟨k % 5,by omega⟩)
    have h : (p∈view v) ↔ (p∈view w) := eq ▸ Iff.rfl
    have kk : 5*p.1.val+p.2.val=k := by dsimp [p];omega
    change (v.testBit _ = true) ↔ (w.testBit _ = true) at h
    rw [kk] at h; exact Bool.eq_iff_iff.mpr h
  · have hp : 2^25 ≤ (2:Nat)^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hv.trans_le hp),Nat.testBit_lt_two_pow (hw.trans_le hp)]
theorem view_op (b : Bool) (v w : Nat) :
    view (if b then v &&& w else v ||| w) = blend b (view v) (view w) := by
  ext p; cases b <;> simp [view,blend,Nat.testBit_and,Nat.testBit_or]

theorem distinguish {ws : List W} (ok : Fits (Vset ws)) {p q : U}
    (hp : p ∈ output) (hq : q ∉ output) : ∃ w ∈ ws, p∈valSet w ∧ q∉valSet w := by
  classical
  by_contra! h
  apply hq (ok _ _ ?_ hp)
  intro t ht ht'
  obtain ⟨w,hw,rfl⟩ := vmem.mp ht
  exact h _ hw ht'

def sigList (ps : List Nat) (v : Nat) := ps.foldr
    (fun p s => (s <<< 25) ||| (if v.testBit p then full ^^^ v else 0)) 0
theorem block (p v k : Nat) (hv : v < 2^25) :
    (if v.testBit p then full ^^^ v else 0).testBit k = true ↔
      k<25 ∧ v.testBit p = true ∧ v.testBit k = false := by
  by_cases h : v.testBit p = true
  · rw [if_pos h,Nat.testBit_xor]
    unfold full
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hk : k<25
    · simp [hk,h]
    · have hp : 2^25 ≤ (2:Nat)^k := Nat.pow_le_pow_right (by decide) (by omega)
      simp [hk,h,Nat.testBit_lt_two_pow (hv.trans_le hp)]
  · simp [h]

theorem sig_sep (ps : List Nat) (st : stable ws) (ok : Fits (Vset ws))
    (hp : ∀ p ∈ ps, p<25 ∧ tar.testBit p = true) (k : Nat) (need : (sigList ps tar).testBit k = true) :
    ∃ w ∈ ws, (sigList ps w.1).testBit k = true := by
  induction ps generalizing k with
  | nil => simp [sigList] at need
  | cons p ps ih =>
    have peel (v u : Nat) : (sigList (p::ps) v).testBit u = true ↔
      (25 ≤ u ∧ (sigList ps v).testBit (u-25) = true) ∨
        (if v.testBit p then full ^^^ v else 0).testBit u = true := by
      simp only [sigList,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq]
    rcases (peel _ _).mp need with ⟨hk,need'⟩ | need'
    · obtain ⟨w,hw,hh⟩ := ih (fun p h => hp p (by simp [h])) _ need'
      exact ⟨w,hw,(peel _ _).mpr (Or.inl ⟨hk,hh⟩)⟩
    · obtain ⟨hk,hp',hf⟩ := (block p tar k (by decide)).mp need'
      have plt := (hp p (by simp)).1
      let v : U := (⟨p/5,by omega⟩,⟨p % 5,by omega⟩)
      let u : U := (⟨k/5,by omega⟩,⟨k % 5,by omega⟩)
      have e₁ : 5*v.1.val+v.2.val=p := by dsimp [v]; omega
      have e₂ : 5*u.1.val+u.2.val=k := by dsimp [u]; omega
      have hit : v ∈ output := by change tar.testBit _ = true; rwa [e₁]
      have miss : u ∉ output := by change ¬tar.testBit _ = true; rw [e₂,hf]; decide
      obtain ⟨a,ha,hv,hu⟩ := distinguish ok hit miss
      change a.1.testBit _ = true at hv
      change ¬a.1.testBit _ = true at hu
      rw [e₁] at hv; rw [e₂] at hu
      exact ⟨a,ha,(peel _ _).mpr (Or.inr ((block _ _ _ (st _ ha).2).mpr ⟨hk,hv,by simpa using hu⟩))⟩

theorem joint_has {ws : List W} {w : W} (hw : w ∈ ws) {k} (h : w.2.testBit k = true) :
    (joint ws).testBit k = true := by
  induction ws with
  | nil => cases hw
  | cons a xs ih =>
    rw [joint,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hx
    · exact Or.inl h
    · exact Or.inr (ih hx)

theorem okay_fits (ws : List W) (st : stable ws) (ok : Fits (Vset ws)) : okay ws = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro k; rw [Nat.testBit_and]
  cases h : goal.testBit k with
  | false => rfl
  | true =>
    obtain ⟨w,hw,hs⟩ := sig_sep pos st ok (by decide) k h
    have a := (st _ hw).1
    have jj : (joint ws).testBit k = true := joint_has hw (a ▸ hs)
    simp [jj]

end PEqualNP.Outside.L_meta_61513_aux
namespace PEqualNP.Outside.L_meta_61513_aux
open PEqualNP.Outside.L_meta_61513_aux.Search

theorem dfs_pick (ws : List W) (k : Nat) (a b : W) (ha : a∈ws) (hb : b∈ws) (ne : a.1 ≠ b.1)
    (h : proveDFS (k+1) ws = true) (c : Nat) (hc : c = a.1 &&& b.1 ∨ c = a.1 ||| b.1)
    (ok : okay (wire c :: (ws.erase a).erase b) = true) :
    proveDFS k (wire c :: (ws.erase a).erase b) = true := by
  have ordered (a b : W) (ha : a∈ws) (hb : b∈ws) (lt : a.1<b.1)
      (hc : c = a.1 &&& b.1 ∨ c = a.1 ||| b.1) (o : okay (wire c :: (ws.erase a).erase b) = true) :
      proveDFS k (wire c :: (ws.erase a).erase b) = true := by
    have both := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
    rw [if_pos lt] at both
    have co := List.all_eq_true.mp both c (by simpa using hc)
    change (!small goal ((wire c).2 ||| joint ((ws.erase a).erase b)) || _) = true at co
    change small goal ((wire c).2 ||| joint ((ws.erase a).erase b)) = true at o
    simpa only [o,Bool.not_true,Bool.false_or] using co
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ordered a b ha hb lt hc ok
  · rw [List.erase_comm] at ok ⊢
    exact ordered b a hb ha gt (by simpa only [Nat.and_comm b.1 a.1,Nat.or_comm b.1 a.1] using hc) ok

theorem dfs_sound {X n} (t : Trail X n) (ws : List W) (eq : Vset ws = X) (nd : ws.Nodup)
    (st : stable ws) (h : proveDFS n ws = true) : False := by
  classical
  induction t generalizing ws with
  | stop =>
    have e : output ∈ Vset ws := eq ▸ Finset.mem_singleton_self _
    obtain ⟨w,hw,he⟩ := vmem.mp e
    have en : w.1 = tar := inj_view (st w hw).2 (by decide) he
    have on : ws.any (fun z : W => z.1 == tar) = true := List.any_eq_true.mpr ⟨w,hw,beq_iff_eq.mpr en⟩
    simp only [proveDFS,on,Bool.not_true,Bool.false_eq_true] at h
  | @merge r a b op k neq nra nrb nrz t ih =>
    have left : a ∈ Vset ws := eq ▸ (by simp)
    have right : b ∈ Vset ws := eq ▸ (by simp)
    obtain ⟨u,hu,hua⟩ := vmem.mp left
    obtain ⟨v,hv,hvb⟩ := vmem.mp right
    have ne : u.1 ≠ v.1 := by
      intro e; apply neq; rw [←hua,←hvb]; exact congrArg view e
    let rs := (ws.erase u).erase v
    have rmem (w : W) : w ∈ rs ↔ w ≠ v ∧ w ≠ u ∧ w ∈ ws := by
      rw [show rs = _ by rfl,(nd.erase _).mem_erase_iff,nd.mem_erase_iff]
    have vinj {p q : W} (hp : p∈ws) (hq : q∈ws) (h : valSet p = valSet q) : p=q := by
      have en := inj_view (st p hp).2 (st q hq).2 h
      exact Prod.ext en (by rw [(st _ hp).1,(st _ hq).1,en])
    have sr : Vset rs = r := by
      ext f
      constructor
      · intro fh
        obtain ⟨w,wmem,rfl⟩ := vmem.mp fh
        obtain ⟨nv,nu,win⟩ := (rmem _).mp wmem
        have s : valSet w ∈ Vset ws := vmem.mpr ⟨w,win,rfl⟩
        rw [eq] at s
        rcases Finset.mem_insert.mp s with sa | sb
        · exact (nu (vinj win hu (sa.trans hua.symm))).elim
        · rcases Finset.mem_insert.mp sb with sb | ok
          · exact (nv (vinj win hv (sb.trans hvb.symm))).elim
          · exact ok
      · intro fr
        have inws : f ∈ Vset ws := eq ▸ (by simp [fr])
        obtain ⟨w,win,rfl⟩ := vmem.mp inws
        refine vmem.mpr ⟨w,(rmem w).mpr ⟨?_,?_,win⟩,rfl⟩
        · rintro rfl; exact nrb (hvb ▸ fr)
        · rintro rfl; exact nra (hua ▸ fr)
    let c := if op then u.1 &&& v.1 else u.1 ||| v.1
    have ce : valSet (wire c) = blend op a b := by
      change view _ = _; rw [←hua,←hvb]; exact view_op op u.1 v.1
    have ve : Vset (wire c::rs) = insert (blend op a b) r := by rw [vcons,sr,ce]
    have ss : stable (wire c::rs) := by
      intro w mem; rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨rfl,?_⟩
        cases op
        · exact Nat.or_lt_two_pow (st _ hu).2 (st _ hv).2
        · exact Nat.and_lt_two_pow u.1 (st _ hv).2
      · exact st _ ((rmem w).mp mem).2.2
    have on := okay_fits _ ss (ve ▸ trail_fits t)
    apply ih _ ve _ ss (dfs_pick _ k u v hu hv ne h c (by cases op <;> simp [c]) on)
    apply List.nodup_cons.mpr ⟨?_,(nd.erase _).erase _⟩
    intro mem; apply nrz
    rw [←ce,←sr]; exact vmem.mpr ⟨_,mem,rfl⟩

end PEqualNP.Outside.L_meta_61513_aux
namespace PEqualNP.Outside.L_meta_61513_aux
open PEqualNP.Outside.L_meta_61513_aux.Search

def oneSig (m : Nat) := ([0, 30, 928, 924, 27648, 26650, 26400, 25368, 753664, 720918, 688800, 656020, 642048, 608274, 575008, 541200, 15728640, 14680078, 13631904, 12583308, 11545600, 10496010, 9446688, 8397064, 7569408, 6488070, 5406880, 4325508, 3247104, 2164738, 1082400, 0] : List Nat).getD m 0
def needSide (b : Bool) : Nat := if b then 16510898 else 16510910
def liftM (b : Bool) (m : Nat) := if b then row m else col m
def sumSig (ls : List Nat) := ls.foldr (fun m v => oneSig m ||| v) 0
def goodSide (b : Bool) (ls : List Nat) := small (needSide b) (sumSig ls)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem side_lists :
    (choices 4 pool).filter (goodSide true) = rows ∧
    (choices 4 pool).filter (goodSide false) = cols := by decide +kernel

theorem selector_info : ∀ (b : Bool) (m : Fin 32) (i j : Fin 5),
    (liftM b m.val).testBit (5*(xy b i j).1.val+(xy b i j).2.val) = m.val.testBit i.val ∧
    ((oneSig m.val).testBit (5*i.val+j.val) = true ↔ m.val.testBit i.val = true ∧ m.val.testBit j.val = false) ∧
    ((needSide b).testBit (5*i.val+j.val) = true ↔ ∃ k : Fin 5, cell true (xy b i k) ∧ ¬cell true (xy b j k)) := by
  decide +kernel

theorem sum_has {ls : List Nat} {m k : Nat} (h : m ∈ ls) (bit : (oneSig m).testBit k = true) :
    (sumSig ls).testBit k = true := by
  induction ls with
  | nil => cases h
  | cons a xs ih =>
    rw [sumSig,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl bit
    · exact Or.inr (ih h)

theorem choice_mem {l r : List Nat} (sub : l.Sublist r) : l ∈ choices l.length r := by
  induction sub with
  | slnil => simp [choices]
  | @cons xs ys a sub ih =>
    cases xs with
    | nil => simp [choices]
    | cons x xs => exact List.mem_append_right _ ih
  | @cons_cons xs ys a sub ih =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨xs,ih,rfl⟩)

noncomputable def encodeM (b : Bool) (t : Set U) : Nat := open Classical in
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 5 => decide (xy b i 0 ∈ t))).toNat
theorem encM_lt (b : Bool) (t : Set U) : encodeM b t < 32 := by
  classical
  unfold encodeM
  generalize_proofs h
  exact lt_of_lt_of_eq (BitVec.isLt _) (by simp)
theorem encM_bit (b : Bool) (t : Set U) (i : Fin 5) :
    (encodeM b t).testBit i.val = true ↔ xy b i 0 ∈ t := by
  classical
  simp only [encodeM,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,decide_eq_true_eq]
theorem coord (b : Bool) (p : U) : ∃ i j : Fin 5, xy b i j = p := by
  cases b
  · exact ⟨p.2,p.1,rfl⟩
  · exact ⟨p.1,p.2,rfl⟩

theorem masks_sided {b : Bool} {t : Set U} (ht : sided b t) :
    view (liftM b (encodeM b t)) = t := by
  ext p; obtain ⟨i,j,rfl⟩ := coord b p
  change (liftM b _).testBit _ = true ↔ _
  rw [(selector_info b ⟨_,encM_lt b t⟩ i j).1,encM_bit]
  exact ht i 0 j

theorem nonconstant_start {S : Finset (Set U)} (sz : S.card = 8) (fr : ∀ t ∈ S, t ∈ free)
    (f : Fits S) : ∀ t ∈ S, t.Nonempty ∧ t ≠ Set.univ := by
  classical
  let D := S.filter (fun t => t.Nonempty ∧ t ≠ Set.univ)
  have sub : D ⊆ S := Finset.filter_subset _ _
  have ok : Fits D := by
    intro p q h; apply f
    intro t ht hp
    by_cases eq : t = Set.univ
    · simp [eq]
    · exact h _ (Finset.mem_filter.mpr ⟨ht,⟨p,hp⟩,eq⟩) hp
  have lo := eight_sources D (fun t ht => fr t (sub ht)) ok
  have eq : D = S := Finset.eq_of_subset_of_card_le sub (sz ▸ lo)
  intro t ht
  exact (Finset.mem_filter.mp (eq ▸ ht : t ∈ D)).2

noncomputable def selectM (b : Bool) (S : Finset (Set U)) := open Classical in
  pool.filter fun m => decide (view (liftM b m) ∈ S)

theorem select_rep {S : Finset (Set U)} {b : Bool} {t : Set U} (ht : t ∈ S) (hd : sided b t)
    (hn : t.Nonempty ∧ t ≠ Set.univ) :
    ∃ m ∈ selectM b S, view (liftM b m) = t := by
  classical
  let m := encodeM b t
  have mt : m<32 := encM_lt b t
  have eq : view (liftM b m) = t := masks_sided hd
  have zero : m ≠ 0 := by
    rintro h
    obtain ⟨p,hp⟩ := hn.1
    obtain ⟨i,j,rfl⟩ := coord b p
    have hz : m.testBit i.val = true := (encM_bit b t i).mpr ((hd i j 0).mp hp)
    simp [h] at hz
  have one : m ≠ 31 := by
    intro h
    apply hn.2
    apply Set.eq_univ_of_forall
    intro p; obtain ⟨i,j,rfl⟩ := coord b p
    apply (hd i 0 j).mp
    apply (encM_bit b t i).mp
    change m.testBit i.val = true
    rw [h]; fin_cases i <;> decide
  refine ⟨m,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m-1,List.mem_range.mpr (by omega),by omega⟩,?_⟩,eq⟩
  simpa only [eq,decide_eq_true_eq] using ht

theorem select_small {m : Nat} (h : m ∈ selectM b S) : m < 32 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  have := List.mem_range.mp hu; change u+1<32; omega

theorem four_at_least (b : Bool) (S : Finset (Set U)) (sz : S.card = 8)
    (fr : ∀ t ∈ S, t ∈ free) (f : Fits S) : 4 ≤ (selectM b S).length := by
  classical
  let L := S.toList.filter (fun t => @decide (sided b t) (Classical.propDecidable _))
  have lo : 4 ≤ L.length := side_count b S fr f
  let V := (selectM b S).map (fun m => view (liftM b m))
  have sub : L.toFinset ⊆ V.toFinset := by
    intro t ht
    obtain ⟨ht,hd⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht : t ∈ L)
    have hs := Finset.mem_toList.mp ht
    obtain ⟨m,hm,he⟩ := select_rep hs (of_decide_eq_true hd) (nonconstant_start sz fr f t hs)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,he⟩)
  have szL : L.toFinset.card = L.length := List.toFinset_card_of_nodup (S.nodup_toList.filter _)
  have szV : V.toFinset.card ≤ (selectM b S).length := by simpa [V] using V.toFinset_card_le
  exact lo.trans (szL ▸ (Finset.card_le_card sub).trans szV)

theorem select_good (b : Bool) (S : Finset (Set U)) (sz : S.card = 8)
    (fr : ∀ t ∈ S, t ∈ free) (f : Fits S) : goodSide b (selectM b S) = true := by
  classical
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
  cases h : (needSide b).testBit k with
  | false => rfl
  | true =>
    have lt : k<25 := by
      by_contra! ge
      have nb : needSide b < 2^25 := by cases b <;> decide
      rw [Nat.testBit_lt_two_pow (nb.trans_le (Nat.pow_le_pow_right (by decide) ge))] at h
      cases h
    let i : Fin 5 := ⟨k/5,by omega⟩
    let j : Fin 5 := ⟨k % 5,by omega⟩
    have eq : 5*i.val + j.val = k := by dsimp [i,j]; omega
    obtain ⟨v,hp,hq⟩ := ((selector_info b 0 i j).2.2).mp (eq ▸ h)
    have wit : ∃ t ∈ S, xy b i v ∈ t ∧ xy b j v ∉ t := by
      by_contra! no
      exact hq (f _ _ (fun t ht => no t ht) hp)
    obtain ⟨t,ht,hi,hj⟩ := wit
    have hd : sided b t := by
      by_contra no
      have o := opposite b t (fr t ht) no
      cases b <;> exact hj ((o v i j).mp hi)
    obtain ⟨m,mem,he⟩ := select_rep ht hd (nonconstant_start sz fr f t ht)
    rw [←he] at hi hj
    change (liftM b m).testBit _ = true at hi
    change ¬(liftM b m).testBit _ = true at hj
    let mm : Fin 32 := ⟨m,select_small mem⟩
    rw [(selector_info b mm i v).1] at hi
    rw [(selector_info b mm j v).1] at hj
    have z := ((selector_info b mm i j).2.1).mpr ⟨hi,by simpa using hj⟩
    rw [eq] at z
    simp only [Bool.true_and]; exact sum_has mem z

theorem sources_pool : (start pool pool).Nodup ∧
    (∀ w ∈ start pool pool, w.2 = sig w.1 ∧ w.1 < 2^25) := by decide +kernel

theorem arrange (S : Finset (Set U)) (sz : S.card = 8) (fr : ∀ t ∈ S, t ∈ free) (f : Fits S) :
    ∃ a ∈ rows, ∃ b ∈ cols, Vset (start a b) = S ∧ (start a b).Nodup ∧ stable (start a b) := by
  classical
  let a := selectM true S
  let b := selectM false S
  let W := start a b
  have sl (c : Bool) : (selectM c S).Sublist pool := List.filter_sublist
  have sw : W.Sublist (start pool pool) :=
    ((sl true).map _).append ((sl false).map _)
  have nd : W.Nodup := sw.nodup sources_pool.1
  have st : stable W := fun w hw => sources_pool.2 w (sw.subset hw)
  have vset : Vset W = S := by
    ext t
    rw [vmem]
    constructor
    · rintro ⟨w,hw,rfl⟩
      rcases List.mem_append.mp hw with h | h <;> obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h <;>
        exact of_decide_eq_true (List.mem_filter.mp hm).2
    · intro ht
      by_cases hd : sided true t
      · obtain ⟨m,hm,e⟩ := select_rep ht hd (nonconstant_start sz fr f t ht)
        exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨m,hm,rfl⟩),e⟩
      · have hd' : sided false t := opposite true t (fr t ht) hd
        obtain ⟨m,hm,e⟩ := select_rep ht hd' (nonconstant_start sz fr f t ht)
        exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨m,hm,rfl⟩),e⟩
  have nd' : (W.map valSet).Nodup := List.Nodup.map_on (fun x hx y hy he => by
    have h := inj_view (st x hx).2 (st y hy).2 he
    exact Prod.ext h (by rw [(st _ hx).1,(st _ hy).1,h])) nd
  have len : a.length + b.length = 8 := by
    have eq := List.toFinset_card_of_nodup nd'
    change (Vset W).card = _ at eq
    rw [vset,sz] at eq
    simpa [W,start] using eq.symm
  have la : 4 ≤ a.length := four_at_least true S sz fr f
  have lb : 4 ≤ b.length := four_at_least false S sz fr f
  have mem (c : Bool) (l : (selectM c S).length = 4) :
      selectM c S ∈ (choices 4 pool).filter (goodSide c) := by
    exact List.mem_filter.mpr ⟨l ▸ choice_mem (sl c), select_good c S sz fr f⟩
  refine ⟨a,?_,b,?_,vset,nd,st⟩
  · rw [←side_lists.1]; exact mem true (by change a.length = 4; omega)
  · rw [←side_lists.2]; exact mem false (by change b.length = 4; omega)

end PEqualNP.Outside.L_meta_61513_aux
namespace PEqualNP.Outside.L_meta_61513_aux
open PEqualNP.Outside.L_meta_61513_aux.Search
theorem no_seven (gs : List G) (hs : gs.length ≤ 7) (sol : output ∈ gs.foldl addGate free) : False := by
  classical
  have hn : gs.length = 7 := Nat.le_antisymm hs (program_floor gs sol)
  obtain ⟨S,fr,sz,t⟩ := unwind gs {output} 0 Trail.stop (fun x hx => (Finset.mem_singleton.mp hx) ▸ sol)
    (by simp [hn])
  have tr : Trail S 7 := by simpa [hn] using t
  obtain ⟨a,ha,b,hb,vs,nd,st⟩ := arrange S sz fr (trail_fits tr)
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp ha
  have ls : rows.length = 53 := by decide
  have pass := checked ⟨j,ls ▸ hj⟩
  simp only [List.getD_eq_getElem _ _ hj,e] at pass
  exact dfs_sound tr _ vs nd st (List.all_eq_true.mp pass b hb)
end PEqualNP.Outside.L_meta_61513_aux

theorem PEqualNP.Outside.L_meta_61513 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29994177 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs,hs,sol⟩
  exact PEqualNP.Outside.L_meta_61513_aux.no_seven gs hs sol
