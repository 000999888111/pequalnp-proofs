import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61435_aux
open scoped Classical
abbrev Cell := Fin 5 × Fin 5
abbrev Tab := Set Cell
abbrev G := Tab × Tab × Bool
def value (g : G) : Tab := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
def step (A : Set Tab) (g : G) : Set Tab :=
  A ∪ {u | g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = value g}
def free : Set Tab := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
  (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
private theorem extract (gs : List (G)) (A : Set (Tab)) (D : Finset (Tab))
    (hd : ∀ u ∈ D, u ∈ gs.foldl step A) :
    ∃ P : Finset (Tab), (∀ u ∈ P, u ∈ A) ∧ P.card ≤ D.card + gs.length ∧
      ∀ B : Set (Tab), (∀ u ∈ P, u ∈ B) → ∀ u ∈ D, u ∈ gs.foldl step B := by
  classical
  induction gs generalizing A D with
  | nil => exact ⟨D, hd, by simp, fun _ h => h⟩
  | cons g gs ih =>
    obtain ⟨P,hP,hc,run⟩ := ih (step A g) D hd
    by_cases h : ∀ u ∈ P, u ∈ A
    · refine ⟨P,h,by simp only [List.length_cons]; omega,?_⟩
      intro B hB
      exact run (step B g) (fun u hu => Or.inl (hB u hu))
    · obtain ⟨u,hu,hbad⟩ : ∃ u ∈ P, u ∉ A := by simpa using h
      obtain ⟨h1,h2,hv⟩ := (hP u hu).resolve_left hbad
      subst u
      let Q := insert g.1 (insert g.2.1 (P.erase (value g)))
      refine ⟨Q,?_,?_,?_⟩
      · intro v hv
        simp only [Q,Finset.mem_insert,Finset.mem_erase] at hv
        rcases hv with rfl | rfl | ⟨hn,hv⟩
        · exact h1
        · exact h2
        · rcases hP v hv with ha | ha
          · exact ha
          · exact (hn ha.2.2).elim
      · have a := Finset.card_insert_le g.1 (insert g.2.1 (P.erase (value g)))
        have b := Finset.card_insert_le g.2.1 (P.erase (value g))
        have c := Finset.card_erase_add_one hu
        simp only [Q,List.length_cons]
        omega
      · intro B hB
        apply run (step B g)
        intro v hv
        by_cases eq : v = value g
        · exact Or.inr ⟨hB _ (by simp [Q]),hB _ (by simp [Q]),eq⟩
        · exact Or.inl (hB _ (by simp [Q,hv,eq]))
private theorem inherits (gs : List (G)) {A : Set (Tab)} {p q : Cell}
    (h : ∀ u ∈ A, p ∈ u → q ∈ u) : ∀ u ∈ gs.foldl step A, p ∈ u → q ∈ u := by
  induction gs generalizing A with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    intro u hu hp
    rcases hu with hu | ⟨h1,h2,rfl⟩
    · exact h u hu hp
    · cases b : g.2.2 <;> simp only [value,b, if_true, if_false, Bool.false_eq_true,
        Set.mem_inter_iff, Set.mem_union] at hp ⊢
      · exact hp.imp (h _ h1) (h _ h2)
      · exact ⟨h _ h1 hp.1,h _ h2 hp.2⟩


inductive Tr where
  | leaf (a : Tab) : Tr
  | node (op : Bool) (a b : Tr) : Tr

noncomputable def tv : Tr → Tab := Tr.rec id (fun op _ _ a b => if op then a ∩ b else a ∪ b)
noncomputable def leaves : Tr → List Tab := Tr.rec (fun a => [a]) (fun _ _ _ a b => a ++ b)
noncomputable def rep (u : Tab) (s : Tr) : Tr → Tr := Tr.rec
  (fun a => if a = u then s else Tr.leaf a) (fun op _ _ a b => Tr.node op a b)
private theorem rep_val (t s : Tr) (u : Tab) (h : tv s = u) : tv (rep u s t) = tv t := by
  induction t with
  | leaf a => by_cases e : a = u <;> simp [rep,tv,e,h] <;> exact h
  | node op a b ia ib => cases op <;> change _ = _ <;> simp only [rep,tv] at * <;> simp_all
private lemma leaf_mono (t : Tr) (p q : Cell)
    (h : ∀ u ∈ leaves t, p ∈ u → q ∈ u) : p ∈ tv t → q ∈ tv t := by
  induction t with
  | leaf a => exact h a (by simp [leaves])
  | node op a b ia ib =>
    have ha := ia (fun u hu => h u (List.mem_append_left _ hu))
    have hb := ib (fun u hu => h u (List.mem_append_right _ hu))
    cases op
    · exact fun h => h.imp ha hb
    · exact fun h => ⟨ha h.1,hb h.2⟩
def separates (P : Finset Tab) (R : Tab) :=
  ∀ p q : Cell, (∀ u ∈ P, p ∈ u → q ∈ u) → p ∈ R → q ∈ R
private lemma bound (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (t : Tr) (v : tv t = R) (h : ∀ u ∈ leaves t, u ∈ gs.foldl step free) :
    8 ≤ (leaves t).toFinset.card + gs.length := by
  classical
  obtain ⟨P,hP,hc,run⟩ := extract gs free (leaves t).toFinset (by simpa using h)
  apply le_trans (lb P hP _) hc
  intro p q hp
  rw [← v]
  apply leaf_mono t p q
  intro u hu
  apply inherits gs (A := ↑P) hp u
  exact run _ (fun _ ht => ht) u (List.mem_toFinset.mpr hu)

private lemma repl_len (t s : Tr) (u : Tab) :
    (leaves (rep u s t)).length + (leaves t).count u =
    (leaves t).length + (leaves t).count u * (leaves s).length := by
  classical
  induction t with
  | leaf a => by_cases h : a = u <;> simp [rep,leaves,h,Ne.symm,eq_comm,Nat.add_comm]
  | node op a b ia ib =>
    simp only [rep,leaves,List.length_append,List.count_append,Nat.add_mul] at *
    omega
private lemma repl_mem (t s : Tr) (u v : Tab) (h : v ∈ leaves (rep u s t)) :
    (v ∈ leaves t ∧ v ≠ u) ∨ v ∈ leaves s := by
  classical
  induction t with
  | leaf a => by_cases e : a = u
              · right;simpa [rep,e] using h
              · left;have hv : v = a := by simpa [rep,leaves,e] using h
                exact ⟨by simp [leaves,hv],hv ▸ e⟩
  | node op a b ia ib =>
    rcases List.mem_append.mp h with ha | hb
    · exact (ia ha).imp_left (fun h => ⟨List.mem_append_left _ h.1,h.2⟩)
    · exact (ib hb).imp_left (fun h => ⟨List.mem_append_right _ h.1,h.2⟩)

private lemma nodup_of_le (l : List Tab) (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  apply (Multiset.dedup_card_eq_card_iff_nodup (m := (l : Multiset Tab))).mp
  exact Nat.le_antisymm (List.toFinset_card_le l) h

private theorem flatten (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (t : Tr) (v : tv t = R) (h : ∀ u ∈ leaves t, u ∈ gs.foldl step free)
    (budget : (leaves t).length + gs.length ≤ 8) :
    ∃ z : Tr, tv z = R ∧ (∀ u ∈ leaves z, u ∈ free) ∧ (leaves z).Nodup ∧ (leaves z).length ≤ 8 := by
  classical
  have hc := bound R lb gs t v h
  have nodup : (leaves t).Nodup := nodup_of_le _ (by omega)
  induction gs using List.reverseRecOn generalizing t with
  | nil => exact ⟨t,v,h,nodup,by simpa using budget⟩
  | append_singleton pre g ih =>
    have hb : (leaves t).length+1+pre.length ≤ 8 := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using budget
    by_cases ok : ∀ u ∈ leaves t, u ∈ pre.foldl step free
    · exact ih t v ok (by omega) (bound R lb pre t v ok) nodup
    · obtain ⟨u,hu,hn⟩ : ∃ u ∈ leaves t, u ∉ pre.foldl step free := by simpa using ok
      have hz : u ∈ step (pre.foldl step free) g := by simpa using h u hu
      obtain ⟨ha,hb',he⟩ := hz.resolve_left hn
      let s := Tr.node g.2.2 (.leaf g.1) (.leaf g.2.1)
      have vs : tv s = u := he.symm
      let z := rep u s t
      have vz : tv z = R := (rep_val t s u vs).trans v
      have cnt : (leaves t).count u = 1 := (List.nodup_iff_count_eq_one.mp nodup) _ hu
      have length := repl_len t s u
      have sl : (leaves s).length = 2 := rfl
      rw [cnt,sl] at length
      have small : (leaves z).length+pre.length ≤ 8 := by dsimp only [z]; omega
      have hz' : ∀ w ∈ leaves z, w ∈ pre.foldl step free := by
        intro w hw
        rcases repl_mem t s u w hw with ⟨hmem,ne⟩ | hs
        · have hw' : w ∈ step (pre.foldl step free) g := by simpa using h w hmem
          exact hw'.resolve_right (fun h => ne (h.2.2.trans he.symm))
        · rcases (show w = g.1 ∨ w = g.2.1 by simpa [s,leaves] using hs) with e|e
          · exact e ▸ ha
          · exact e ▸ hb'
      have c := bound R lb pre z vz hz'
      exact ih z vz hz' small c (nodup_of_le _ (by omega))
noncomputable def cert (s : Bool) (p : Cell) : Tr → Finset Tab := Tr.rec
  (fun a => {a}) (fun op a _ l r => if s = op then l ∪ r else if decide (p ∈ tv a) = s then l else r)
private lemma cert_sub (t : Tr) (s : Bool) (p : Cell) {u : Tab} (h : u ∈ cert s p t) : u ∈ leaves t := by
  induction t with
  | leaf a => simpa [cert,leaves] using h
  | node op a b ia ib =>
    change u ∈ leaves a ++ leaves b
    change u ∈ (if s = op then cert s p a ∪ cert s p b else if _ then cert s p a else cert s p b) at h
    split_ifs at h
    · exact List.mem_append.mpr ((Finset.mem_union.mp h).imp ia ib)
    · exact List.mem_append_left _ (ia h)
    · exact List.mem_append_right _ (ib h)

private lemma positive (t : Tr) (p q : Cell) (hp : p ∈ tv t) (hn : q ∉ tv t) :
    ∃ u ∈ cert true p t, p ∈ u ∧ q ∉ u := by
  classical
  induction t with
  | leaf a => exact ⟨a,Finset.mem_singleton_self _,hp,hn⟩
  | node op a b ia ib =>
    cases op
    · change p ∈ tv a ∨ p ∈ tv b at hp
      change ¬ (q ∈ tv a ∨ q ∈ tv b) at hn
      by_cases ha : p ∈ tv a
      · simpa only [cert,decide_eq_true ha,ite_true,Bool.true_eq_false,if_false] using ia ha (fun h => hn (Or.inl h))
      · simpa only [cert,decide_eq_false ha,Bool.false_eq_true,Bool.true_eq_false,if_false] using ib (hp.resolve_left ha) (fun h => hn (Or.inr h))
    · change p ∈ tv a ∧ p ∈ tv b at hp
      change ¬ (q ∈ tv a ∧ q ∈ tv b) at hn
      by_cases hq : q ∈ tv a
      · obtain ⟨u,hu,h⟩ := ib hp.2 (fun h => hn ⟨hq,h⟩)
        exact ⟨u,Finset.mem_union_right _ hu,h⟩
      · obtain ⟨u,hu,h⟩ := ia hp.1 hq
        exact ⟨u,Finset.mem_union_left _ hu,h⟩
private lemma negative (t : Tr) (p q : Cell) (hp : p ∈ tv t) (hn : q ∉ tv t) :
    ∃ u ∈ cert false q t, p ∈ u ∧ q ∉ u := by
  classical
  induction t with
  | leaf a => exact ⟨a,Finset.mem_singleton_self _,hp,hn⟩
  | node op a b ia ib =>
    cases op
    · change p ∈ tv a ∨ p ∈ tv b at hp
      change ¬ (q ∈ tv a ∨ q ∈ tv b) at hn
      rcases hp with hp|hp
      · obtain ⟨u,hu,h⟩ := ia hp (fun h => hn (Or.inl h))
        exact ⟨u,Finset.mem_union_left _ hu,h⟩
      · obtain ⟨u,hu,h⟩ := ib hp (fun h => hn (Or.inr h))
        exact ⟨u,Finset.mem_union_right _ hu,h⟩
    · change p ∈ tv a ∧ p ∈ tv b at hp
      change ¬(q ∈ tv a ∧ q ∈ tv b) at hn
      by_cases ha : q ∈ tv a
      · simpa only [cert,decide_eq_true ha,Bool.true_eq_false,Bool.false_eq_true,if_false] using ib hp.2 (fun h => hn ⟨ha,h⟩)
      · simpa only [cert,decide_eq_false ha,Bool.false_eq_true,if_false,ite_true] using ia hp.1 ha

private lemma cross_unique (t : Tr) (p q : Cell) (distinct : (leaves t).Nodup) {u v : Tab}
    (up : u ∈ cert true p t) (un : u ∈ cert false q t)
    (vp : v ∈ cert true p t) (vn : v ∈ cert false q t) : u = v := by
  classical
  induction t with
  | leaf a => simpa [cert] using ((Finset.mem_singleton.mp up).trans (Finset.mem_singleton.mp vp).symm)
  | node op a b ia ib =>
    obtain ⟨da,db,dj⟩ := List.nodup_append'.mp distinct
    have dis (w : Tab) {s₁ s₂ : Bool} {p₁ p₂ : Cell} (l : w ∈ cert s₁ p₁ a) (r : w ∈ cert s₂ p₂ b) :
        False := dj (cert_sub _ _ _ l) (cert_sub _ _ _ r)
    have node_cert (s o : Bool) (z : Cell) : cert s z (.node o a b) =
        (if s = o then cert s z a ∪ cert s z b else if decide (z ∈ tv a) = s then cert s z a else cert s z b) := rfl
    cases op
    · simp only [node_cert,Bool.true_eq_false,if_false,if_true,Finset.mem_union,decide_eq_true_eq] at up un vp vn
      by_cases h : p ∈ tv a
      · rw [if_pos h] at up vp
        exact ia da up (un.resolve_right (dis u up)) vp (vn.resolve_right (dis v vp))
      · rw [if_neg h] at up vp
        exact ib db up (un.resolve_left (fun l => dis u l up)) vp (vn.resolve_left (fun l => dis v l vp))
    · simp only [node_cert,Bool.false_eq_true,if_false,if_true,Finset.mem_union,decide_eq_false_iff_not] at up un vp vn
      by_cases h : q ∉ tv a
      · rw [if_pos h] at un vn
        exact ia da (up.resolve_right (dis u un)) un (vp.resolve_right (dis v vn)) vn
      · rw [if_neg h] at un vn
        exact ib db (up.resolve_left (fun l => dis u l un)) un (vp.resolve_left (fun l => dis v l vn)) vn
abbrev M := Fin 32
def bit (m : M) (i : Fin 5) : Bool := m.val.testBit i.val
def den (ax : Bool) (m : M) : Tab := {p | bit m (if ax then p.2 else p.1) = true}
private lemma representSet (a : Set (Fin 5)) : ∃ m : M, ∀ i, bit m i = true ↔ i ∈ a := by
  classical
  have all : ∀ f : Fin 5 → Bool, ∃ m : M, ∀ i, bit m i = f i := by decide +kernel
  obtain ⟨m,hm⟩ := all (fun i => decide (i ∈ a))
  exact ⟨m, fun i => by simp [hm]⟩
def covers (P : Finset Tab) (A B : Finset M) :=
  ∀ u ∈ P, (∃ m ∈ A, u = den false m) ∨ (∃ m ∈ B, u = den true m)
private lemma get_families (P : Finset Tab) (f : ∀ u ∈ P, u ∈ free) :
    ∃ A B : Finset M, A.card+B.card ≤ P.card ∧ covers P A B := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp,by simp [covers]⟩
  | @insert u P hu ih =>
    obtain ⟨A,B,hc,h⟩ := ih (fun w hw => f w (Finset.mem_insert_of_mem hw))
    rcases f u (Finset.mem_insert_self ..) with ⟨a,ha⟩ | ⟨a,ha⟩
    · obtain ⟨m,hm⟩ := representSet a
      have eu : u = den false m := by rw [ha]; ext x; exact (hm x.1).symm
      refine ⟨insert m A,B,?_,?_⟩
      · have hh := Finset.card_insert_le m A; rw [Finset.card_insert_of_notMem hu]; omega
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inl ⟨m,Finset.mem_insert_self ..,eu⟩
        · exact (h w hw).imp_left (fun ⟨k,hk,e⟩ => ⟨k,Finset.mem_insert_of_mem hk,e⟩)
    · obtain ⟨m,hm⟩ := representSet a
      have eu : u = den true m := by rw [ha]; ext x; exact (hm x.2).symm
      refine ⟨A,insert m B,?_,?_⟩
      · have hh := Finset.card_insert_le m B; rw [Finset.card_insert_of_notMem hu]; omega
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr ⟨m,Finset.mem_insert_self ..,eu⟩
        · exact (h w hw).imp_right (fun ⟨k,hk,e⟩ => ⟨k,Finset.mem_insert_of_mem hk,e⟩)

def atCell (axis : Bool) (i k : Fin 5) : Cell := if axis then (k,i) else (i,k)
def table (n : Nat) (p : Cell) : Bool := n.testBit (5*p.1.val+p.2.val)
def clauses (n : Nat) (axis : Bool) : List (List M) := (List.finRange 5).flatMap fun i =>
  ((List.finRange 5).filter fun j => (List.finRange 5).any fun k =>
    table n (atCell axis i k) && !(table n (atCell axis j k))).map fun j =>
      (List.finRange 32).filter fun m => bit m i && !bit m j
def hits (A : Finset M) (cs : List (List M)) := ∀ c ∈ cs, ∃ m ∈ c, m ∈ A
private lemma forces_hits {P : Finset Tab} {A B : Finset M} {n : Nat}
    (h : covers P A B) (sep : separates P {p | table n p = true}) (axis : Bool) :
    hits (if axis then B else A) (clauses n axis) := by
  classical
  intro c hc
  simp only [clauses,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,
    List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hc
  obtain ⟨i,j,⟨k,hpos,hneg⟩,rfl⟩ := hc
  have bad : ¬ (∀ u ∈ P, atCell axis i k ∈ u → atCell axis j k ∈ u) := by
    intro hh
    exact Bool.noConfusion (hneg.symm.trans (sep _ _ hh hpos))
  push_neg at bad
  obtain ⟨u,hu,h1,h2⟩ := bad
  rcases h _ hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩ <;> cases axis <;>
    simp_all [atCell,den] <;> exact ⟨m,by simp_all⟩

def missing (cs : List (List M)) (s : List M) : Option (List M) :=
  cs.find? (fun c => !(c.any fun x => s.contains x))
def accepted (can : List (List M)) (s : List M) : Bool :=
  can.any fun v => v.all fun x => s.contains x
def scan (cs can : List (List M)) : Nat → List M → Bool
  | 0,s => (missing cs s).isSome || accepted can s
  | d+1,s => (missing cs s).elim (accepted can s) (fun c => c.all fun x => scan cs can d (x::s))
private lemma found {cs : List (List M)} {v : List M} {seen : List M}
    (h : missing cs seen = some v) : v ∈ cs ∧ ∀ x ∈ v, x ∉ seen := by
  have hp := List.find?_some (by exact h : cs.find? _ = some v)
  exact ⟨List.mem_of_find?_eq_some h,by simpa using hp⟩
private lemma finish_scan {can : List (List M)} {seen : List M} {A : Finset M} (hs : ∀ x ∈ seen, x ∈ A)
    (ok : accepted can seen = true) : ∃ v ∈ can, ∀ x ∈ v, x ∈ A := by
  obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp ok
  exact ⟨v,hv,fun x hx => hs x (by simpa using List.all_eq_true.mp hh x hx)⟩
private lemma completeness (cs can : List (List M)) (A : Finset M) (hit : hits A cs)
    (d : Nat) (seen : List M) (hs : ∀ x ∈ seen, x ∈ A)
    (bound : A.card ≤ seen.toFinset.card+d) (ok : scan cs can d seen = true) :
    ∃ v ∈ can, ∀ x ∈ v, x ∈ A := by
  classical
  induction d generalizing seen with
  | zero =>
    cases e : missing cs seen with
    | none => exact finish_scan hs (by simpa [scan,e] using ok)
    | some c =>
      obtain ⟨hc,hn⟩ := found e
      obtain ⟨x,hx,ha⟩ := hit c hc
      have sub : seen.toFinset ⊆ A := fun x hx => hs x (List.mem_toFinset.mp hx)
      have eq := Finset.eq_of_subset_of_card_le sub (by omega)
      have : x ∈ seen.toFinset := eq ▸ ha
      exact (hn x hx (by simpa using this)).elim
  | succ d ih =>
    cases e : missing cs seen with
    | none => exact finish_scan hs (by simpa [scan,e] using ok)
    | some c =>
      obtain ⟨hc,hn⟩ := found e
      obtain ⟨x,hx,ha⟩ := hit c hc
      have xn : x ∉ seen.toFinset := by simpa using hn x hx
      have hscan : c.all (fun x => scan cs can d (x::seen)) = true := by simpa [scan,e] using ok
      apply ih (x::seen) _ _ (List.all_eq_true.mp hscan x hx)
      · intro y hy; rcases List.mem_cons.mp hy with rfl|hy
        · exact ha
        · exact hs y hy
      · simp only [List.toFinset_cons,Finset.card_insert_of_notMem xn]; omega

def allFour (can : List (List M)) : Bool := can.all fun v => decide (v.toFinset.card = 4)
private lemma pick_small {cs can : List (List M)} {A : Finset M} (hit : hits A cs)
    (hs : scan cs can 4 [] = true) (hf : allFour can = true) (ha : A.card ≤ 4) :
    ∃ v ∈ can, v.toFinset = A ∧ A.card = 4 := by
  obtain ⟨v,hv,sub⟩ := completeness cs can A hit 4 [] (by simp) (by simpa using ha) hs
  have h4 : v.toFinset.card = 4 := of_decide_eq_true (List.all_eq_true.mp hf v hv)
  have hsub : v.toFinset ⊆ A := fun x hx => sub x (List.mem_toFinset.mp hx)
  have e := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact ⟨v,hv,e,e ▸ h4⟩
private lemma min_four {cs can : List (List M)} {A : Finset M} (hit : hits A cs)
    (hs : scan cs can 4 [] = true) (hf : allFour can = true) : 4 ≤ A.card := by
  by_contra! h
  obtain ⟨_,_,_,e⟩ := pick_small hit hs hf (by omega)
  omega
def pt (x : Nat) : Cell := (Fin.ofNat 5 ((x % 25) / 5), Fin.ofNat 5 x)
def onlySep (v : List M) (i j : Fin 5) (m : M) : Bool :=
  v.all fun a => !(bit a i && !bit a j) || a == m
private lemma only_mem {v : List M} {i j : Fin 5} {m a : M} (h : onlySep v i j m = true)
    (ha : a ∈ v.toFinset) (hi : bit a i = true) (hj : ¬ bit a j = true) : a = m := by
  have := List.all_eq_true.mp h a (List.mem_toFinset.mp ha)
  simpa [hi,Bool.eq_false_iff.mpr hj] using this
private lemma row_force {P : Finset Tab} {r c : List M} (h : covers P r.toFinset c.toFinset)
    {i j k : Fin 5} {m : M} (hs : onlySep r i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (i,k) ∈ u) (hj : (j,k) ∉ u) : u = den false m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · rw [only_mem hs ha hi hj]
  · exact False.elim (hj hi)
private lemma col_force {P : Finset Tab} {r c : List M} (h : covers P r.toFinset c.toFinset)
    {i j k : Fin 5} {m : M} (hs : onlySep c i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (k,i) ∈ u) (hj : (k,j) ∉ u) : u = den true m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · exact False.elim (hj hi)
  · rw [only_mem hs ha hi hj]

def validAt (n : Nat) (r c : List M) (p q : Cell) (rp rn cp cn : Fin 5) (m k : M) : Bool :=
  table n p && (!table n q && (!table n (rp,p.2) && (table n (rn,q.2) &&
  (!table n (p.1,cp) && (table n (q.1,cn) && (onlySep r p.1 rp m &&
  (onlySep r rn q.1 m && (onlySep c p.2 cp k && onlySep c cn q.2 k))))))))
def valid (n : Nat) (r c : List M) (x : Nat) : Bool :=
  validAt n r c (pt x) (pt (x/25)) (Fin.ofNat 5 (x/625)) (Fin.ofNat 5 (x/3125))
    (Fin.ofNat 5 (x/15625)) (Fin.ofNat 5 (x/78125)) (Fin.ofNat 32 (x/390625)) (Fin.ofNat 32 (x/12500000))
private lemma impossible_at {n : Nat} {r c : List M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset r.toFinset c.toFinset)
    {p q : Cell} {rp rn cp cn : Fin 5} {m k : M}
    (ok : validAt n r c p q rp rn cp cn m k = true) : False := by
  classical
  simp only [validAt,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨pp,nn,pr,nr,pc,nc,spr,snr,spc,snc⟩ := ok
  have po (j : Cell) (e : table n j = true) : j ∈ tv t := v ▸ e
  have ne (j : Cell) (e : table n j = false) : j ∉ tv t := by
    rw [v]; exact fun e' => Bool.noConfusion (e.symm.trans e')
  obtain ⟨u,hu,up,ub⟩ := positive t p (rp,p.2) (po _ pp) (ne _ pr)
  obtain ⟨w,hw,wp,wb⟩ := negative t (rn,q.2) q (po _ nr) (ne _ nn)
  obtain ⟨y,hy,yp,yb⟩ := positive t p (p.1,cp) (po _ pp) (ne _ pc)
  obtain ⟨z,hz,zp,zb⟩ := negative t (q.1,cn) q (po _ nc) (ne _ nn)
  have ueq := row_force h spr (List.mem_toFinset.mpr (cert_sub _ _ _ hu)) up ub
  have weq := row_force h snr (List.mem_toFinset.mpr (cert_sub _ _ _ hw)) wp wb
  have yeq := col_force h spc (List.mem_toFinset.mpr (cert_sub _ _ _ hy)) yp yb
  have zeq := col_force h snc (List.mem_toFinset.mpr (cert_sub _ _ _ hz)) zp zb
  rw [weq,← ueq] at hw
  rw [zeq,← yeq] at hz
  have uy := cross_unique t p q nd hu hw hy hz
  rw [uy,yeq] at up ub
  exact ub up

def zipOK (f : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => f a b && zipOK f as bs
  | _,_ => false
private lemma zip_sound {f : α → β → Bool} {xs : List α} {ys : List β} (h : zipOK f xs ys = true) :
    ∀ a ∈ xs, ∃ b ∈ ys, f a b = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have hh : f x y = true ∧ zipOK f xs ys = true := by simpa only [zipOK,Bool.and_eq_true] using h
      obtain ⟨hf,ht⟩ := hh
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h'
      · exact ⟨y,List.mem_cons_self ..,hf⟩
      · obtain ⟨b,hb,hf⟩ := ih ht a h'
        exact ⟨b,List.mem_cons_of_mem _ hb,hf⟩
def gridOK (n : Nat) (rows cols : List (List M)) (grid : List (List Nat)) :=
  zipOK (fun r g => zipOK (valid n r) cols g) rows grid

private theorem exclude (n : Nat) (rows cols : List (List M)) (grid : List (List Nat))
    (sr : scan (clauses n false) rows 4 [] = true) (sc : scan (clauses n true) cols 4 [] = true)
    (fr : allFour rows = true) (fc : allFour cols = true) (ok : gridOK n rows cols grid = true)
    (gs : List G) (budget : gs.length ≤ 7) (out : {p | table n p = true} ∈ gs.foldl step free) : False := by
  classical
  let R : Tab := {p | table n p = true}
  have lb (P : Finset Tab) (F : ∀ u ∈ P, u ∈ free) (S : separates P R) : 8 ≤ P.card := by
    obtain ⟨A,B,hc,h⟩ := get_families P F
    have aa := min_four (forces_hits h S false) sr fr
    have bb := min_four (forces_hits h S true) sc fc
    change 4 ≤ A.card at aa
    change 4 ≤ B.card at bb
    omega
  obtain ⟨t,v,f,nd,sz⟩ := flatten R lb gs (.leaf R) rfl (by simpa [leaves,R] using out) (by change 1 + gs.length ≤ 8; omega)
  let P := (leaves t).toFinset
  obtain ⟨A,B,hc,h⟩ := get_families P (fun u hu => f u (List.mem_toFinset.mp hu))
  have hs : separates P R := fun p q h => v ▸ leaf_mono t p q (fun u hu => h u (List.mem_toFinset.mpr hu))
  have ar : hits A (clauses n false) := forces_hits h hs false
  have ac : hits B (clauses n true) := forces_hits h hs true
  have aa := min_four ar sr fr
  have bb := min_four ac sc fc
  have pc : P.card ≤ (leaves t).length := List.toFinset_card_le _
  obtain ⟨r,hr,er,_⟩ := pick_small ar sr fr (by omega)
  obtain ⟨c,hc',ec,_⟩ := pick_small ac sc fc (by omega)
  obtain ⟨g,_,hg⟩ := zip_sound ok r hr
  obtain ⟨x,_,hx⟩ := zip_sound hg c hc'
  rw [← er,← ec] at h
  exact impossible_at v nd h hx

private def rows : List (List M) :=
[[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,14,20,25],
[3,14,21,24],
[4,8,17,18],
[5,9,18,28],
[5,10,19,28],
[5,10,22,25],
[5,11,18,28],
[5,11,22,24],
[5,12,18,25],
[5,14,18,25],
[5,14,19,24],
[6,9,19,28],
[6,9,21,26],
[6,10,17,28],
[6,11,17,28],
[6,11,21,24],
[6,12,17,26],
[6,13,17,26],
[6,13,19,24],
[7,9,18,28],
[7,9,20,26],
[7,10,17,28],
[7,10,20,25],
[7,12,17,26],
[7,12,18,25],
[9,12,18,21],
[9,14,18,21],
[9,14,19,20],
[10,12,17,22],
[10,13,17,22],
[10,13,19,20],
[11,12,17,22],
[11,12,18,21],
[12,17,22,26],
[12,17,22,27],
[12,17,23,26],
[12,18,21,25],
[12,18,21,27],
[12,18,23,25],
[12,19,21,26],
[12,19,22,25],
[12,21,22,27],
[12,23,25,26],
[13,17,22,26],
[13,19,20,26],
[13,19,22,24],
[14,18,21,25],
[14,19,20,25],
[14,19,21,24]]

private def cols : List (List M) :=
[[3,12,21,26],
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

private def grid : List (List Nat) :=
[[45825825,45841475,45825825,45825850,45841450,45825825,245825825,321060400,145825850,145825850,321060400,245825825,246069825,270919775,221038575,270888525,221060400,170888525,95841475,95841450,95857075,95841450,95857075,95841475,270919775,245841450,221060400,245825825,145857100,145825850],
[47388325,47403975,47388325,47388350,47403950,47388325,247388325,322544650,147388350,147388350,322544650,247388325,122525975,122544650,147572850,272450900,172497775,172450900,97403975,97403950,97419575,97403950,97419575,97403975,122544650,247403950,172497775,247388325,147419600,147388350],
[42697725,42713300,42697725,42697675,42713300,42697675,242616800,314020400,142697725,142697675,314020400,242697675,242713300,263879775,142728925,142697675,214020400,242697675,92713350,92713350,217601175,317601175,92728975,92713350,263879775,242713300,214020400,242616800,142728925,142697725],
[42694575,42710175,42694575,42694550,42710175,42694550,242694575,313942150,142616800,142694550,313942150,242694550,242710175,113942150,142725800,142694550,163895275,242694550,117601175,92710200,92725825,92710200,92725825,317601175,113942150,242710175,163895275,242694575,142725800,142616800],
[47385225,47400800,47385225,47385175,47400800,47385175,72447850,322544650,147385225,147385175,322544650,247385175,247400800,122544650,147416425,147385175,172497775,247385175,97400850,97400850,97494725,322529025,97416475,97400850,122544650,247400800,172497775,172529025,147416425,147385225],
[45819575,45835175,45819575,45819550,45835175,45819550,245819575,313942150,70882325,145819550,313942150,245819550,245835175,113942150,145850800,145819550,163895275,245819550,95913575,95835200,95850825,95835200,95850825,321044775,113942150,245835175,163895275,245819575,145850800,271044775],
[44263325,44278975,44263325,44263350,44278950,44263325,244263325,64084462,144263350,144263350,64084462,244263325,244575081,264084462,144575106,144575106,76647087,244575081,94278975,94278950,94294575,94278950,94294575,94278975,264084462,244278950,276647087,244263325,144294600,144263350],
[264633575,316276800,166198475,166198475,316276800,264633575,66198475,66229725,66198475,66198475,64664825,64633575,116276600,116292225,141323475,141292225,166323475,166276600,116276600,116276600,91245350,91229725,214789825,89664825,264664825,116276800,166245350,166198475,216354925,264633575],
[270254775,320254775,170185900,170107775,320185900,270107775,70107850,320201525,70107850,70107775,320201525,70107775,120185975,120201525,145232850,270107775,170154650,170107775,120185975,120185900,95154725,320185900,220254775,320254775,120201525,120185900,170154650,170185900,220254775,270254775],
[47388950,47401425,47388950,47385800,47401425,47385800,247388950,322545275,147385850,147385800,322545275,247385800,247401425,122545275,147417050,147385800,172498400,247385800,97401475,97404575,97420200,97404575,97420200,97401475,122545275,247401425,172498400,247388950,147417050,147385850],
[264632325,314710550,166979725,166979725,314710550,264632325,66979725,67010975,66979725,66979725,64663575,64632325,117057850,117073475,142104725,142073475,167104725,167057850,117057850,117057850,92026600,92010975,214788575,89663575,264663575,114710550,167026600,166979725,214788675,264632325],
[39569575,39585175,39569575,39569550,39585175,39569550,239569575,317067150,139491800,139569550,317067150,239569550,239585175,117067150,139600800,139569550,167020275,239569550,114476175,89585200,89600825,89585200,89600825,314476175,117067150,239585175,167020275,239569575,139600800,139491800],
[47388950,47404600,47388950,47388975,47404575,47388950,247388950,72479725,147388975,147388975,64664825,247388950,122526600,122542225,147573475,147542225,172573475,172526600,97404600,97404575,97420200,97404575,97420200,97404600,264664825,247404575,172495350,247388950,147420225,147388975],
[47388950,47401425,47388950,47385800,47401425,47385800,247388950,72479725,147385850,147385800,64664825,247385800,247401425,122542225,147417050,147385800,172573475,247385800,97401475,97404575,97420200,97404575,97420200,97401475,264664825,247401425,172495350,247388950,147417050,147385850],
[39569575,39585175,39569575,39569550,39585175,39569550,239569575,320192150,64632325,139569550,320192150,239569550,239585175,120192150,139600800,139569550,170145275,239569550,89663575,89585200,89600825,89585200,89600825,320254775,120192150,239585175,170145275,239569575,139600800,270254775],
[270264775,320264775,170177150,170099025,320177150,270099025,66197850,320192775,66197850,70099025,320192775,70099025,116275975,120192775,141322850,270099025,170145900,170099025,116275975,120177150,91244725,320177150,220264775,320264775,120192775,120177150,170145900,170177150,220264775,270264775],
[45820825,41151425,45820825,41135800,41151425,41135800,245820825,321061650,141135850,141135800,321061650,241135800,241151425,270921025,141167050,141135800,221061650,241135800,91151475,95836450,95852075,95836450,95852075,91151475,270921025,241151425,221061650,245820825,141167050,141135850],
[269482275,319482275,169404025,169325900,319404025,269325900,69325975,319419650,69325975,69325900,319419650,69325900,119404100,119419650,144450975,269325900,169372775,169325900,119404100,119404025,94372850,319404025,219482275,319482275,119419650,119404025,169372775,169404025,219482275,269482275],
[269482275,319482275,169404025,169325900,319404025,269325900,69325975,319419650,69325975,69325900,319419650,69325900,119404100,119419650,144450975,269325900,169372775,169325900,119404100,119404025,94372850,319404025,219482275,319482275,119419650,119404025,169372775,169404025,219482275,269482275],
[45819575,45835175,45819575,45819550,45835175,45819550,245819575,317067150,70888575,145819550,317067150,245819550,245835175,117067150,145850800,145819550,167020275,245819550,95919825,95835200,95850825,95835200,95850825,321044775,117067150,245835175,167020275,245819575,145850800,271044775],
[44263325,44278975,44263325,44263350,44278950,44263325,244263325,319497900,144263350,144263350,319497900,244263325,244513575,269357275,219482325,269326025,219497900,169326025,94278975,94278950,94294575,94278950,94294575,94278975,269357275,244278950,219497900,244263325,144294600,144263350],
[44263950,44279600,44263950,44263975,44279575,44263950,244263950,319498525,144263975,144263975,319498525,244263950,244514200,269357900,219482950,269326650,219498525,169326650,94279600,94279575,94295200,94279575,94295200,94279600,269357900,244279575,219498525,244263950,144295225,144263975],
[42694575,42710175,42694575,42694550,42710175,42694550,242694575,320192150,70107950,142694550,320192150,242694550,242710175,120192150,142725800,142694550,170145275,242694550,95139200,92710200,92725825,92710200,92725825,320264150,120192150,242710175,170145275,242694575,142725800,270264150],
[265414825,316276175,166197850,166197850,316276175,265414825,66197850,66229100,66197850,66197850,65446075,65414825,116275975,116291600,141322850,141291600,166322850,166275975,116275975,116275975,91244725,91229100,215571075,90446075,265446075,116276175,166244725,166197850,216354300,265414825],
[41135225,41150800,41135225,41135175,41150800,41135175,241057425,315583525,141135225,141135175,315583525,241135175,241150800,265442900,141166425,141135175,215583525,241135175,91150850,91150850,216041800,316041800,91166475,91150850,265442900,241150800,215583525,241057425,141166425,141135225],
[269482275,319482275,169404025,169325900,319404025,269325900,69325975,319419650,69325975,69325900,319419650,69325900,119404100,119419650,144450975,269325900,169372775,169325900,119404100,119404025,94372850,319404025,219482275,319482275,119419650,119404025,169372775,169404025,219482275,269482275],
[47385225,47400800,47385225,47385175,47400800,47385175,72450975,322544650,147385225,147385175,322544650,247385175,247400800,122544650,147416425,147385175,172497775,247385175,97400850,97400850,97497850,322529025,97416475,97400850,122544650,247400800,172497775,172529025,147416425,147385225],
[44263325,44278975,44263325,44263350,44278950,44263325,244263325,319497900,144263350,144263350,319497900,244263325,244513575,269357275,219482325,269326025,219497900,169326025,94278975,94278950,94294575,94278950,94294575,94278975,269357275,244278950,219497900,244263325,144294600,144263350],
[47388325,47403975,47388325,47388350,47403950,47388325,247388325,72479100,147388350,147388350,65446075,247388325,122525975,122541600,147572850,147541600,172572850,172525975,97403975,97403950,97419575,97403950,97419575,97403975,265446075,247403950,172494725,247388325,147419600,147388350],
[45827075,45842725,45827075,45827100,45842700,45827075,245827075,66229725,145827100,145827100,70914825,245827075,116276600,116292225,141323475,141292225,166323475,166276600,95842725,95842700,95858325,95842700,95858325,95842725,270914825,245842700,166245350,245827075,145858350,145827100],
[45820825,41151425,45820825,41135800,41151425,41135800,245820825,66229725,141135850,141135800,70914825,241135800,241151425,116292225,141167050,141135800,166323475,241135800,91151475,95836450,95852075,95836450,95852075,91151475,270914825,241151425,166245350,245820825,141167050,141135850],
[41135225,41150800,41135225,41135175,41150800,41135175,66197850,320192775,141135225,141135175,320192775,241135175,241150800,120192775,141166425,141135175,170145900,241135175,91150850,91150850,91244725,320177150,91166475,91150850,120192775,241150800,170145900,170177150,141166425,141135225],
[44263325,44278975,44263325,44263350,44278950,44263325,244263325,319419650,144263350,144263350,319419650,244263325,119404100,119419650,144450975,269325900,169372775,169325900,94278975,94278950,94294575,94278950,94294575,94278975,119419650,244278950,169372775,244263325,144294600,144263350],
[44263950,44279600,44263950,44263975,44279575,44263950,244263950,319420275,144263975,144263975,319420275,244263950,119404725,119420275,144451600,269326525,169373400,169326525,94279600,94279575,94295200,94279575,94295200,94279600,119420275,244279575,169373400,244263950,144295225,144263975],
[42697725,42713300,42697725,42697675,42713300,42697675,70107850,320201525,142697725,142697675,320201525,242697675,242713300,120201525,142728925,142697675,170154650,242697675,92713350,92713350,95154725,320185900,92728975,92713350,120201525,242713300,170154650,170185900,142728925,142697725],
[44263325,44278975,44263325,44263350,44278950,44263325,244263325,319419650,144263350,144263350,319419650,244263325,119404100,119419650,144450975,269325900,169372775,169325900,94278975,94278950,94294575,94278950,94294575,94278975,119419650,244278950,169372775,244263325,144294600,144263350],
[45825825,45841475,45825825,45825850,45841450,45825825,245825825,67010975,145825850,145825850,70913575,245825825,117057850,117073475,142104725,142073475,167104725,167057850,95841475,95841450,95857075,95841450,95857075,95841475,270913575,245841450,167026600,245825825,145857100,145825850],
[44263325,44278975,44263325,44263350,44278950,44263325,244263325,135432856,144263350,144263350,185464106,244263325,85323481,85370356,85323481,85323481,83805456,83758581,94278975,94278950,94294575,94278950,94294575,94278975,185385981,244278950,283805456,244263325,144294600,144263350],
[44263325,44278975,44263325,44263350,44278950,44263325,244263325,135823481,144263350,144263350,185854731,244263325,246137581,85760981,146137606,146137606,83803581,246137581,94278975,94278950,94294575,94278950,94294575,94278975,185776606,244278950,283803581,244263325,144294600,144263350],
[44263325,44278975,44263325,44263350,44278950,44263325,244263325,135431606,144263350,144263350,185462856,244263325,247700081,85369106,147700106,147700106,84196081,247700081,94278975,94278950,94294575,94278950,94294575,94278975,185384731,244278950,284196081,244263325,144294600,144263350],
[270883575,44575081,172448475,172448475,44575081,270883575,72448475,72479725,72448475,72448475,70914825,70883575,122526600,122542225,147573475,147542225,172573475,172526600,122526600,122526600,97495350,97479725,221039825,95914825,270914825,244575081,172495350,172448475,144575106,270883575],
[45825825,45841475,45825825,45825850,45841450,45825825,245825825,73260975,145825850,145825850,70913575,245825825,123307850,123323475,148354725,148323475,173354725,173307850,95841475,95841450,95857075,95841450,95857075,95841475,270913575,245841450,173276600,245825825,145857100,145825850],
[47388325,47403975,47388325,47388350,47403950,47388325,247388325,72479100,147388350,147388350,71696075,247388325,122525975,122541600,147572850,147541600,172572850,172525975,97403975,97403950,97419575,97403950,97419575,97403975,271696075,247403950,172494725,247388325,147419600,147388350],
[45825825,45841475,45825825,45825850,45841450,45825825,245825825,320270400,145825850,145825850,320270400,245825825,246069825,270129775,221038575,270098525,220270400,170098525,95841475,95841450,95857075,95841450,95857075,95841475,270129775,245841450,220270400,245825825,145857100,145825850],
[47388325,47403975,47388325,47388350,47403950,47388325,247388325,320192775,147388350,147388350,320192775,247388325,122525975,120192775,147572850,270099025,170145900,170099025,97403975,97403950,97419575,97403950,97419575,97403975,120192775,247403950,170145900,247388325,147419600,147388350],
[45825825,45841475,45825825,45825850,45841450,45825825,245825825,323317150,145825850,145825850,323317150,245825825,123307850,123317150,148354725,273223400,173270275,173223400,95841475,95841450,95857075,95841450,95857075,95841475,123317150,245841450,173270275,245825825,145857100,145825850],
[47388325,47403975,47388325,47388350,47403950,47388325,247388325,321833525,147388350,147388350,321833525,247388325,246852325,271692900,221821075,271661650,221833525,171661650,97403975,97403950,97419575,97403950,97419575,97403975,271692900,247403950,221833525,247388325,147419600,147388350],
[44263950,44279600,44263950,44263975,44279575,44263950,244263950,135432856,144263975,144263975,185464106,244263950,246133206,85370356,147698231,147698181,83805456,247698181,94279600,94279575,94295200,94279575,94295200,94279600,185385981,244279575,283805456,244263950,144295225,144263975],
[42697725,42713300,42697725,42697675,42713300,42697675,242616800,320270400,142697725,142697675,320270400,242697675,242713300,270129775,142728925,142697675,220270400,242697675,92713350,92713350,217601175,317601175,92728975,92713350,270129775,242713300,220270400,242616800,142728925,142697725],
[42694575,42710175,42694575,42694550,42710175,42694550,242694575,320192150,142616800,142694550,320192150,242694550,242710175,120192150,142725800,142694550,170145275,242694550,117601175,92710200,92725825,92710200,92725825,317601175,120192150,242710175,170145275,242694575,142725800,142616800],
[45820825,47401425,45820825,47385800,47401425,47385800,245820825,72479725,147385850,147385800,70914825,247385800,247401425,122542225,147417050,147385800,172573475,247385800,97401475,95836450,95852075,95836450,95852075,97401475,270914825,247401425,172495350,245820825,147417050,147385850],
[47385225,47400800,47385225,47385175,47400800,47385175,72447850,320192775,147385225,147385175,320192775,247385175,247400800,120192775,147416425,147385175,170145900,247385175,97400850,97400850,97494725,320177150,97416475,97400850,120192775,247400800,170145900,170177150,147416425,147385225],
[45819575,45835175,45819575,45819550,45835175,45819550,245819575,320192150,70882325,145819550,320192150,245819550,245835175,120192150,145850800,145819550,170145275,245819550,95913575,95835200,95850825,95835200,95850825,320254775,120192150,245835175,170145275,245819575,145850800,270254775]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fr : allFour rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fc : allFour cols = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sr : scan (clauses 28979265 false) rows 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sc : scan (clauses 28979265 true) cols 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem ok : gridOK 28979265 rows cols grid = true := by decide +kernel

end PEqualNP.Outside.L_meta_61435_aux

open PEqualNP.Outside.L_meta_61435_aux

theorem PEqualNP.Outside.L_meta_61435 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 28979265 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  intro ⟨gs,len,h⟩
  exact exclude 28979265 rows cols grid sr sc fr fc ok gs len h
