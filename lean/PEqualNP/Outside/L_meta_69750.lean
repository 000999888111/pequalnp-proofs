import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69750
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

private theorem lb_of (n : Nat) (rows cols : List (List M))
    (sr : scan (clauses n false) rows 4 [] = true) (sc : scan (clauses n true) cols 4 [] = true)
    (fr : allFour rows = true) (fc : allFour cols = true) :
    ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P {p | table n p = true} → 8 ≤ P.card := by
  intro P F S
  obtain ⟨A,B,hc,h⟩ := get_families P F
  have aa := min_four (forces_hits h S false) sr fr
  have bb := min_four (forces_hits h S true) sc fc
  change 4 ≤ A.card at aa
  change 4 ≤ B.card at bb
  omega

private theorem readonce8_of (n : Nat) (rows cols : List (List M)) (grid : List (List Nat))
    (sr : scan (clauses n false) rows 4 [] = true) (sc : scan (clauses n true) cols 4 [] = true)
    (fr : allFour rows = true) (fc : allFour cols = true) (ok : gridOK n rows cols grid = true)
    (t : Tr) (v : tv t = {p | table n p = true}) (f : ∀ u ∈ leaves t, u ∈ free)
    (nd : (leaves t).Nodup) (sz : (leaves t).length ≤ 8) : False := by
  classical
  let P := (leaves t).toFinset
  obtain ⟨A,B,hc,h⟩ := get_families P (fun u hu => f u (List.mem_toFinset.mp hu))
  have hs : separates P {p | table n p = true} :=
    fun p q h => v ▸ leaf_mono t p q (fun u hu => h u (List.mem_toFinset.mpr hu))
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

private lemma fold_snoc (pre : List G) (g : G) (A : Set Tab) :
    (pre ++ [g]).foldl step A = step (pre.foldl step A) g := by simp

private lemma boundL (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (D : List Tab) (hD : ∀ u ∈ D, u ∈ gs.foldl step free)
    (sep : ∀ p q : Cell, (∀ u ∈ D, p ∈ u → q ∈ u) → p ∈ R → q ∈ R) :
    8 ≤ D.toFinset.card + gs.length := by
  classical
  obtain ⟨P,hP,hc,run⟩ := extract gs free D.toFinset (by simpa using hD)
  apply le_trans (lb P hP _) hc
  intro p q hp
  apply sep p q
  intro u hu
  apply inherits gs (A := ↑P) hp u
  exact run _ (fun _ ht => ht) u (List.mem_toFinset.mpr hu)

private lemma sepB {R H : Tab} {t s : Tr} {L : List Tab} (v : tv t = R) (vs : tv s = H)
    (perm : (leaves t).Perm (H :: H :: L)) :
    ∀ p q : Cell, (∀ u ∈ L ++ leaves s, p ∈ u → q ∈ u) → p ∈ R → q ∈ R := by
  intro p q hpq
  have hH : p ∈ H → q ∈ H := by
    rw [← vs]
    exact leaf_mono s p q (fun w hw => hpq w (List.mem_append_right _ hw))
  rw [← v]
  apply leaf_mono t p q
  intro u hu
  have hu' := perm.subset hu
  simp only [List.mem_cons] at hu'
  rcases hu' with e | e | hu'
  · rw [e]; exact hH
  · rw [e]; exact hH
  · exact hpq u (List.mem_append_left _ hu')

noncomputable def fsub (u : Tab) (w : List Tab) (a : Tab) : List Tab := if a = u then w else [a]

private lemma leaves_rep (t s : Tr) (u : Tab) :
    leaves (rep u s t) = (leaves t).flatMap (fsub u (leaves s)) := by
  induction t with
  | leaf a =>
    show leaves (if a = u then s else Tr.leaf a) = [a].flatMap (fsub u (leaves s))
    by_cases e : a = u <;> simp [e, fsub, leaves]
  | node op a b ia ib =>
    show leaves (rep u s a) ++ leaves (rep u s b) = (leaves a ++ leaves b).flatMap (fsub u (leaves s))
    rw [List.flatMap_append, ia, ib]

private lemma flat_len (l w : List Tab) (u : Tab) :
    (l.flatMap (fsub u w)).length + l.count u = l.length + l.count u * w.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases e : a = u
    · subst e
      simp only [List.flatMap_cons, fsub, if_true, List.length_append, List.count_cons_self,
        List.length_cons]
      nlinarith [ih]
    · have ne : (a == u) = false := by simpa using e
      have h1 : (List.flatMap (fsub u w) (a :: l)).length = (List.flatMap (fsub u w) l).length + 1 := by
        rw [List.flatMap_cons, fsub, if_neg e, List.length_append, List.length_singleton, Nat.add_comm]
      have h2 : (a :: l).count u = l.count u := by simp [List.count_cons, ne]
      rw [h1, h2, List.length_cons]
      omega

private lemma flat_mem {l w : List Tab} {u v : Tab} (h : v ∈ l.flatMap (fsub u w)) :
    (v ∈ l ∧ v ≠ u) ∨ v ∈ w := by
  obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp h
  by_cases e : a = u
  · rw [fsub, if_pos e] at hv; exact Or.inr hv
  · rw [fsub, if_neg e] at hv
    have : v = a := List.mem_singleton.mp hv
    subst this; exact Or.inl ⟨ha, e⟩

private lemma split2 (l : List Tab) (u : Tab) (hc : 2 ≤ l.count u)
    (hb : l.length ≤ l.toFinset.card + 1) :
    ∃ L : List Tab, l.Perm (u :: u :: L) ∧ u ∉ L ∧ L.Nodup := by
  classical
  have m1 : u ∈ l := List.count_pos_iff.mp (by omega)
  have m2 : u ∈ l.erase u := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
  have p : l.Perm (u :: u :: (l.erase u).erase u) :=
    (List.perm_cons_erase m1).trans (List.Perm.cons u (List.perm_cons_erase m2))
  refine ⟨(l.erase u).erase u, p, ?_⟩
  have len := p.length_eq
  simp only [List.length_cons] at len
  have e1 : l.toFinset = insert u ((l.erase u).erase u).toFinset := by
    rw [List.toFinset_eq_of_perm _ _ p]; simp
  have cl := List.toFinset_card_le ((l.erase u).erase u)
  have uL : u ∉ (l.erase u).erase u := by
    intro hm
    rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hm)] at e1
    rw [e1] at hb
    omega
  refine ⟨uL, nodup_of_le _ ?_⟩
  rw [e1, Finset.card_insert_of_notMem (by simpa using uL)] at hb
  omega

private theorem flattenB (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) :
    ∀ (t s : Tr) (H : Tab) (L : List Tab), tv t = R → tv s = H → (leaves t).Perm (H :: H :: L) →
      H ∉ gs.foldl step free → (∀ u ∈ L ++ leaves s, u ∈ gs.foldl step free) →
      (L ++ leaves s).length + gs.length ≤ 8 →
    ∃ (t s : Tr) (H : Tab) (L : List Tab), tv t = R ∧ tv s = H ∧ (leaves t).Perm (H :: H :: L) ∧
      H ∉ L ∧ (∀ u ∈ L ++ leaves s, u ∈ free) ∧ (L ++ leaves s).Nodup ∧
      (L ++ leaves s).length ≤ 8 := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro t s H L v vs perm hH hin budget
    have hb := boundL R lb [] (L ++ leaves s) hin (sepB v vs perm)
    refine ⟨t, s, H, L, v, vs, perm, ?_, hin, nodup_of_le _ (by omega), by omega⟩
    intro hL; exact hH (hin H (List.mem_append_left _ hL))
  | append_singleton pre g ih =>
    intro t s H L v vs perm hH hin budget
    have len : (pre ++ [g]).length = pre.length + 1 := by simp
    have hH' : H ∉ pre.foldl step free := fun h => hH (by rw [fold_snoc]; exact Or.inl h)
    have hb := boundL R lb (pre ++ [g]) (L ++ leaves s) hin (sepB v vs perm)
    have nd : (L ++ leaves s).Nodup := nodup_of_le _ (by omega)
    by_cases ok : ∀ u ∈ L ++ leaves s, u ∈ pre.foldl step free
    · exact ih t s H L v vs perm hH' ok (by omega)
    · obtain ⟨u,hu,hn⟩ : ∃ u ∈ L ++ leaves s, u ∉ pre.foldl step free := by simpa using ok
      have hz : u ∈ step (pre.foldl step free) g := by have := hin u hu; rwa [fold_snoc] at this
      obtain ⟨ha,hb',he⟩ := hz.resolve_left hn
      let sg := Tr.node g.2.2 (.leaf g.1) (.leaf g.2.1)
      have vsg : tv sg = u := he.symm
      have uH : H ≠ u := fun e => hH (e ▸ hin u hu)
      have fH : fsub u (leaves sg) H = [H] := if_neg uH
      refine ih (rep u sg t) (rep u sg s) H (L.flatMap (fsub u (leaves sg)))
        ((rep_val t sg u vsg).trans v) ((rep_val s sg u vsg).trans vs) ?_ hH' ?_ ?_
      · rw [leaves_rep]
        have e2 : (H :: H :: L).flatMap (fsub u (leaves sg)) =
            H :: H :: L.flatMap (fsub u (leaves sg)) := by
          simp only [List.flatMap_cons, fH, List.singleton_append]
        exact e2 ▸ perm.flatMap_right _
      · intro w hw
        rw [leaves_rep, ← List.flatMap_append] at hw
        rcases flat_mem hw with ⟨hmem,ne⟩ | hs
        · have hw' : w ∈ step (pre.foldl step free) g := by have := hin w hmem; rwa [fold_snoc] at this
          exact hw'.resolve_right (fun h => ne (h.2.2.trans he.symm))
        · rcases (show w = g.1 ∨ w = g.2.1 by simpa [sg,leaves] using hs) with e|e
          · exact e ▸ ha
          · exact e ▸ hb'
      · rw [leaves_rep, ← List.flatMap_append]
        have cnt : (L ++ leaves s).count u = 1 := (List.nodup_iff_count_eq_one.mp nd) _ hu
        have hl := flat_len (L ++ leaves s) (leaves sg) u
        have sl : (leaves sg).length = 2 := rfl
        rw [cnt, sl] at hl
        omega

private theorem flattenA (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) :
    ∀ t : Tr, tv t = R → (∀ u ∈ leaves t, u ∈ gs.foldl step free) → (leaves t).length + gs.length ≤ 9 →
    (∃ z : Tr, tv z = R ∧ (∀ u ∈ leaves z, u ∈ free) ∧ (leaves z).Nodup ∧ (leaves z).length ≤ 9) ∨
    (∃ (t s : Tr) (H : Tab) (L : List Tab), tv t = R ∧ tv s = H ∧ (leaves t).Perm (H :: H :: L) ∧
      H ∉ L ∧ (∀ u ∈ L ++ leaves s, u ∈ free) ∧ (L ++ leaves s).Nodup ∧
      (L ++ leaves s).length ≤ 8) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro t v h budget
    have hc := bound R lb [] t v h
    by_cases nd : (leaves t).Nodup
    · exact Or.inl ⟨t, v, h, nd, by simpa using budget⟩
    · right
      obtain ⟨u, hu⟩ : ∃ u, 2 ≤ (leaves t).count u := by
        by_contra hne
        push_neg at hne
        exact nd (List.nodup_iff_count_le_one.mpr (fun a => by have := hne a; omega))
      obtain ⟨L, perm, uL, Lnd⟩ := split2 (leaves t) u hu (by omega)
      have umem : u ∈ leaves t := List.count_pos_iff.mp (by omega)
      have e := perm.length_eq
      simp only [List.length_cons] at e
      refine ⟨t, .leaf u, u, L, v, rfl, perm, uL, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact h w (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        · have : w = u := by simpa [leaves] using hw
          exact this ▸ h u umem
      · show (L ++ [u]).Nodup
        exact (List.perm_append_singleton u L).nodup_iff.mpr (List.nodup_cons.mpr ⟨uL, Lnd⟩)
      · show (L ++ [u]).length ≤ 8
        simp only [List.length_append, List.length_singleton]
        omega
  | append_singleton pre g ih =>
    intro t v h budget
    have len : (pre ++ [g]).length = pre.length + 1 := by simp
    by_cases ok : ∀ u ∈ leaves t, u ∈ pre.foldl step free
    · exact ih t v ok (by omega)
    · obtain ⟨u,hu,hn⟩ : ∃ u ∈ leaves t, u ∉ pre.foldl step free := by simpa using ok
      have hz : u ∈ step (pre.foldl step free) g := by have := h u hu; rwa [fold_snoc] at this
      obtain ⟨ha,hb',he⟩ := hz.resolve_left hn
      let s := Tr.node g.2.2 (.leaf g.1) (.leaf g.2.1)
      have vs : tv s = u := he.symm
      have hc := bound R lb (pre ++ [g]) t v h
      have sl : (leaves s).length = 2 := rfl
      by_cases c1 : (leaves t).count u ≤ 1
      · have cnt : (leaves t).count u = 1 := by have := List.count_pos_iff.mpr hu; omega
        let z := rep u s t
        have vz : tv z = R := (rep_val t s u vs).trans v
        have length := repl_len t s u
        rw [cnt,sl] at length
        have hz' : ∀ w ∈ leaves z, w ∈ pre.foldl step free := by
          intro w hw
          rcases repl_mem t s u w hw with ⟨hmem,ne⟩ | hs
          · have hw' : w ∈ step (pre.foldl step free) g := by have := h w hmem; rwa [fold_snoc] at this
            exact hw'.resolve_right (fun h => ne (h.2.2.trans he.symm))
          · rcases (show w = g.1 ∨ w = g.2.1 by simpa [s,leaves] using hs) with e|e
            · exact e ▸ ha
            · exact e ▸ hb'
        exact ih z vz hz' (by dsimp only [z]; omega)
      · right
        obtain ⟨L, perm, uL, Lnd⟩ := split2 (leaves t) u (by omega) (by omega)
        have e := perm.length_eq
        simp only [List.length_cons] at e
        apply flattenB R lb pre t s u L v vs perm hn
        · intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · have hmem : w ∈ leaves t :=
              perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
            have hw' : w ∈ step (pre.foldl step free) g := by have := h w hmem; rwa [fold_snoc] at this
            refine hw'.resolve_right (fun h' => uL ?_)
            have e1 : w = u := h'.2.2.trans he.symm
            rw [← e1]; exact hw
          · rcases (show w = g.1 ∨ w = g.2.1 by simpa [s,leaves] using hw) with e|e
            · exact e ▸ ha
            · exact e ▸ hb'
        · rw [List.length_append, sl]; omega

private theorem reduce (R : Tab)
    (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (budget : gs.length ≤ 8) (out : R ∈ gs.foldl step free) :
    (∃ z : Tr, tv z = R ∧ (∀ u ∈ leaves z, u ∈ free) ∧ (leaves z).Nodup ∧ (leaves z).length ≤ 9) ∨
    (∃ (t s : Tr) (H : Tab) (L : List Tab), tv t = R ∧ tv s = H ∧ (leaves t).Perm (H :: H :: L) ∧
      H ∉ L ∧ (∀ u ∈ L ++ leaves s, u ∈ free) ∧ (L ++ leaves s).Nodup ∧
      (L ++ leaves s).length ≤ 8) :=
  flattenA R lb gs (.leaf R) rfl (by simpa [leaves] using out) (by change 1 + gs.length ≤ 9; omega)

private lemma den_inj : ∀ m1 m2 : M, (∀ i : Fin 5, bit m1 i = bit m2 i) → m1 = m2 := by
  decide +kernel

private lemma den_eq_row {m1 m2 : M} (e : den false m1 = den false m2) : m1 = m2 := by
  apply den_inj
  intro i
  have h := congrArg (fun S : Tab => (i, (0 : Fin 5)) ∈ S) e
  simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false] at h
  exact Bool.eq_iff_iff.mpr (by simpa using h)

private lemma den_eq_col {m1 m2 : M} (e : den true m1 = den true m2) : m1 = m2 := by
  apply den_inj
  intro i
  have h := congrArg (fun S : Tab => ((0 : Fin 5), i) ∈ S) e
  simp only [den, Set.mem_setOf_eq, if_true] at h
  exact Bool.eq_iff_iff.mpr (by simpa using h)

private lemma row_force' {P : Finset Tab} {r : List M} {B : Finset M} (h : covers P r.toFinset B)
    {i j k : Fin 5} {m : M} (hs : onlySep r i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (i,k) ∈ u) (hj : (j,k) ∉ u) : u = den false m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · rw [only_mem hs ha hi hj]
  · exact False.elim (hj hi)

private lemma col_force' {P : Finset Tab} {c : List M} {A : Finset M} (h : covers P A c.toFinset)
    {i j k : Fin 5} {m : M} (hs : onlySep c i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (k,i) ∈ u) (hj : (k,j) ∉ u) : u = den true m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · exact False.elim (hj hi)
  · rw [only_mem hs ha hi hj]

def validRAt (n : Nat) (r : List M) (p q : Cell) (rp rn rp2 rn2 : Fin 5) (m1 m2 : M) : Bool :=
  table n p && (!table n q && (!table n (rp,p.2) && (table n (rn,q.2) &&
  (!table n (rp2,p.2) && (table n (rn2,q.2) && (onlySep r p.1 rp m1 && (onlySep r rn q.1 m1 &&
  (onlySep r p.1 rp2 m2 && (onlySep r rn2 q.1 m2 && !(m1 == m2))))))))))

def validCAt (n : Nat) (c : List M) (p q : Cell) (cp cn cp2 cn2 : Fin 5) (k1 k2 : M) : Bool :=
  table n p && (!table n q && (!table n (p.1,cp) && (table n (q.1,cn) &&
  (!table n (p.1,cp2) && (table n (q.1,cn2) && (onlySep c p.2 cp k1 && (onlySep c cn q.2 k1 &&
  (onlySep c p.2 cp2 k2 && (onlySep c cn2 q.2 k2 && !(k1 == k2))))))))))

def validR (n : Nat) (r : List M) : List Nat → Bool
  | [a,b,c,d,e,f,g,h,i,j] => validRAt n r (Fin.ofNat 5 a, Fin.ofNat 5 b) (Fin.ofNat 5 c, Fin.ofNat 5 d)
      (Fin.ofNat 5 e) (Fin.ofNat 5 f) (Fin.ofNat 5 g) (Fin.ofNat 5 h) (Fin.ofNat 32 i) (Fin.ofNat 32 j)
  | _ => false

def validC (n : Nat) (c : List M) : List Nat → Bool
  | [a,b,c',d,e,f,g,h,i,j] => validCAt n c (Fin.ofNat 5 a, Fin.ofNat 5 b) (Fin.ofNat 5 c', Fin.ofNat 5 d)
      (Fin.ofNat 5 e) (Fin.ofNat 5 f) (Fin.ofNat 5 g) (Fin.ofNat 5 h) (Fin.ofNat 32 i) (Fin.ofNat 32 j)
  | _ => false

private lemma impossible_rows {n : Nat} {r : List M} {B : Finset M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset r.toFinset B)
    {p q : Cell} {rp rn rp2 rn2 : Fin 5} {m1 m2 : M}
    (ok : validRAt n r p q rp rn rp2 rn2 m1 m2 = true) : False := by
  classical
  simp only [validRAt,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨pp,nn,pr,nr,pr2,nr2,s1,s2,s3,s4,hne⟩ := ok
  have po (j : Cell) (e : table n j = true) : j ∈ tv t := v ▸ e
  have ne (j : Cell) (e : table n j = false) : j ∉ tv t := by
    rw [v]; exact fun e' => Bool.noConfusion (e.symm.trans e')
  obtain ⟨u,hu,up,ub⟩ := positive t p (rp,p.2) (po _ pp) (ne _ pr)
  obtain ⟨w,hw,wp,wb⟩ := negative t (rn,q.2) q (po _ nr) (ne _ nn)
  obtain ⟨y,hy,yp,yb⟩ := positive t p (rp2,p.2) (po _ pp) (ne _ pr2)
  obtain ⟨z,hz,zp,zb⟩ := negative t (rn2,q.2) q (po _ nr2) (ne _ nn)
  have ueq := row_force' h s1 (List.mem_toFinset.mpr (cert_sub _ _ _ hu)) up ub
  have weq := row_force' h s2 (List.mem_toFinset.mpr (cert_sub _ _ _ hw)) wp wb
  have yeq := row_force' h s3 (List.mem_toFinset.mpr (cert_sub _ _ _ hy)) yp yb
  have zeq := row_force' h s4 (List.mem_toFinset.mpr (cert_sub _ _ _ hz)) zp zb
  rw [weq,← ueq] at hw
  rw [zeq,← yeq] at hz
  have uy := cross_unique t p q nd hu hw hy hz
  rw [ueq, yeq] at uy
  have e := den_eq_row uy
  rw [e] at hne
  simp at hne

private lemma impossible_cols {n : Nat} {c : List M} {A : Finset M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset A c.toFinset)
    {p q : Cell} {cp cn cp2 cn2 : Fin 5} {k1 k2 : M}
    (ok : validCAt n c p q cp cn cp2 cn2 k1 k2 = true) : False := by
  classical
  simp only [validCAt,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨pp,nn,pr,nr,pr2,nr2,s1,s2,s3,s4,hne⟩ := ok
  have po (j : Cell) (e : table n j = true) : j ∈ tv t := v ▸ e
  have ne (j : Cell) (e : table n j = false) : j ∉ tv t := by
    rw [v]; exact fun e' => Bool.noConfusion (e.symm.trans e')
  obtain ⟨u,hu,up,ub⟩ := positive t p (p.1,cp) (po _ pp) (ne _ pr)
  obtain ⟨w,hw,wp,wb⟩ := negative t (q.1,cn) q (po _ nr) (ne _ nn)
  obtain ⟨y,hy,yp,yb⟩ := positive t p (p.1,cp2) (po _ pp) (ne _ pr2)
  obtain ⟨z,hz,zp,zb⟩ := negative t (q.1,cn2) q (po _ nr2) (ne _ nn)
  have ueq := col_force' h s1 (List.mem_toFinset.mpr (cert_sub _ _ _ hu)) up ub
  have weq := col_force' h s2 (List.mem_toFinset.mpr (cert_sub _ _ _ hw)) wp wb
  have yeq := col_force' h s3 (List.mem_toFinset.mpr (cert_sub _ _ _ hy)) yp yb
  have zeq := col_force' h s4 (List.mem_toFinset.mpr (cert_sub _ _ _ hz)) zp zb
  rw [weq,← ueq] at hw
  rw [zeq,← yeq] at hz
  have uy := cross_unique t p q nd hu hw hy hz
  rw [ueq, yeq] at uy
  have e := den_eq_col uy
  rw [e] at hne
  simp at hne

private lemma validR_sound {n : Nat} {r : List M} {B : Finset M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset r.toFinset B) {w : List Nat} (ok : validR n r w = true) : False := by
  match w, ok with
  | [_,_,_,_,_,_,_,_,_,_], ok => exact impossible_rows v nd h ok

private lemma validC_sound {n : Nat} {c : List M} {A : Finset M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset A c.toFinset) {w : List Nat} (ok : validC n c w = true) : False := by
  match w, ok with
  | [_,_,_,_,_,_,_,_,_,_], ok => exact impossible_cols v nd h ok

theorem cross_unique1 (t : Tr) (p q : Cell) {u v : Tab}
    (cu : (leaves t).count u = 1) (cv : (leaves t).count v = 1)
    (up : u ∈ cert true p t) (un : u ∈ cert false q t)
    (vp : v ∈ cert true p t) (vn : v ∈ cert false q t) : u = v := by
  classical
  induction t with
  | leaf a => simpa [cert] using ((Finset.mem_singleton.mp up).trans (Finset.mem_singleton.mp vp).symm)
  | node op a b ia ib =>
    have cnt (w : Tab) : (leaves (Tr.node op a b)).count w = (leaves a).count w + (leaves b).count w :=
      List.count_append
    have one (w : Tab) (hw : (leaves (Tr.node op a b)).count w = 1) {s₁ s₂ : Bool} {p₁ p₂ : Cell}
        (l : w ∈ cert s₁ p₁ a) (r : w ∈ cert s₂ p₂ b) : False := by
      have h1 := List.count_pos_iff.mpr (cert_sub _ _ _ l)
      have h2 := List.count_pos_iff.mpr (cert_sub _ _ _ r)
      rw [cnt] at hw; omega
    have ca (w : Tab) (hw : (leaves (Tr.node op a b)).count w = 1) {s₁ : Bool} {p₁ : Cell}
        (l : w ∈ cert s₁ p₁ a) : (leaves a).count w = 1 := by
      have h1 := List.count_pos_iff.mpr (cert_sub _ _ _ l)
      rw [cnt] at hw; omega
    have cb (w : Tab) (hw : (leaves (Tr.node op a b)).count w = 1) {s₁ : Bool} {p₁ : Cell}
        (l : w ∈ cert s₁ p₁ b) : (leaves b).count w = 1 := by
      have h1 := List.count_pos_iff.mpr (cert_sub _ _ _ l)
      rw [cnt] at hw; omega
    have node_cert (s o : Bool) (z : Cell) : cert s z (.node o a b) =
        (if s = o then cert s z a ∪ cert s z b else if decide (z ∈ tv a) = s then cert s z a else cert s z b) := rfl
    cases op
    · simp only [node_cert,Bool.true_eq_false,if_false,if_true,Finset.mem_union,decide_eq_true_eq] at up un vp vn
      by_cases h : p ∈ tv a
      · rw [if_pos h] at up vp
        exact ia (ca u cu up) (ca v cv vp) up (un.resolve_right (one u cu up))
          vp (vn.resolve_right (one v cv vp))
      · rw [if_neg h] at up vp
        exact ib (cb u cu up) (cb v cv vp) up (un.resolve_left (fun l => one u cu l up))
          vp (vn.resolve_left (fun l => one v cv l vp))
    · simp only [node_cert,Bool.false_eq_true,if_false,if_true,Finset.mem_union,decide_eq_false_iff_not] at up un vp vn
      by_cases h : q ∉ tv a
      · rw [if_pos h] at un vn
        exact ia (ca u cu un) (ca v cv vn) (up.resolve_right (one u cu un)) un
          (vp.resolve_right (one v cv vn)) vn
      · rw [if_neg h] at un vn
        exact ib (cb u cu un) (cb v cv vn) (up.resolve_left (fun l => one u cu l un)) un
          (vp.resolve_left (fun l => one v cv l vn)) vn

theorem shared_unfold (t s : Tr) (H : Tab) (L : List Tab) (R : Tab) (v : tv t = R)
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup) :
    tv (rep H s t) = R ∧ (∀ u ∈ leaves (rep H s t), u ∈ free) ∧
      (leaves (rep H s t)).Perm (leaves s ++ leaves s ++ L) ∧
      ∀ u ∈ L, (leaves (rep H s t)).count u = 1 := by
  classical
  have fL : L.flatMap (fsub H (leaves s)) = L := by
    have : ∀ l : List Tab, H ∉ l → l.flatMap (fsub H (leaves s)) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro hl
        have ha : a ≠ H := fun e => hl (e ▸ List.mem_cons_self ..)
        rw [List.flatMap_cons, fsub, if_neg ha, ih (fun h => hl (List.mem_cons_of_mem _ h))]
        rfl
    exact this L hL
  have pm : (leaves (rep H s t)).Perm (leaves s ++ leaves s ++ L) := by
    rw [leaves_rep]
    have e2 : (H :: H :: L).flatMap (fsub H (leaves s)) = leaves s ++ leaves s ++ L := by
      simp only [List.flatMap_cons, fsub, if_true, fL, List.append_assoc]
    exact e2 ▸ perm.flatMap_right _
  refine ⟨(rep_val t s H vs).trans v, ?_, pm, ?_⟩
  · intro u hu
    have hu' := pm.subset hu
    simp only [List.mem_append] at hu'
    rcases hu' with (h | h) | h
    · exact f u (List.mem_append_right _ h)
    · exact f u (List.mem_append_right _ h)
    · exact f u (List.mem_append_left _ h)
  · intro u hu
    have c1 := (List.nodup_iff_count_eq_one.mp nd) u (List.mem_append_left _ hu)
    rw [pm.count_eq, List.count_append, List.count_append]
    rw [List.count_append] at c1
    have hs : u ∉ leaves s := fun h => (List.disjoint_of_nodup_append nd) hu h
    rw [List.count_eq_zero_of_not_mem hs] at c1 ⊢
    omega

private def rowsGood : List (List M) :=
[[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,14,20,25],
[3,14,21,24],
[4,9,10,16],
[5,10,17,28],
[5,10,19,28],
[5,10,20,25],
[5,10,22,25],
[5,11,18,28],
[5,11,22,24],
[5,14,18,25],
[5,14,19,24],
[6,9,18,28],
[6,9,19,28],
[6,9,20,26],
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
[9,14,18,20],
[9,14,18,21],
[9,14,19,20],
[9,14,20,26],
[9,14,20,27],
[9,14,21,26],
[9,15,20,26],
[10,13,17,20],
[10,13,17,22],
[10,13,19,20],
[10,13,20,25],
[10,13,20,27],
[10,13,22,25],
[10,15,20,25],
[11,12,17,22],
[11,12,18,21],
[11,12,21,26],
[11,12,22,25],
[11,13,20,26],
[11,13,22,24],
[11,14,20,25],
[11,14,21,24],
[13,14,20,27]]

def rowsBad : List (List M) :=
[[15,20,25,26]]

private def colsGood : List (List M) :=
[[1,4,10,18],
[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,13,22,26],
[3,14,20,25],
[3,14,21,24],
[3,14,21,26],
[5,9,14,18],
[5,10,17,22],
[5,10,19,20],
[5,10,19,22],
[5,10,19,28],
[5,10,19,30],
[5,10,22,25],
[5,10,22,27],
[5,11,12,18],
[5,11,14,18],
[5,11,18,28],
[5,11,18,30],
[5,11,19,30],
[5,11,22,24],
[5,11,22,26],
[5,14,18,25],
[5,14,18,27],
[5,14,19,24],
[5,14,19,26],
[5,14,22,27],
[6,9,19,28],
[6,9,21,26],
[6,11,17,28],
[6,11,21,24],
[6,11,21,26],
[6,13,17,26],
[6,13,19,24],
[6,13,19,26],
[7,9,12,18],
[7,9,18,28],
[7,9,20,26],
[7,10,17,20],
[7,10,17,28],
[7,10,20,25],
[7,12,17,26],
[7,12,18,25],
[9,14,18,21],
[9,14,19,20],
[10,13,17,22],
[10,13,19,20],
[10,13,19,22],
[11,12,17,22],
[11,12,18,21]]

def colsBad : List (List M) :=
[[11,14,18,21]]

private def rows : List (List M) := rowsGood ++ rowsBad

private def cols : List (List M) := colsGood ++ colsBad

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fr : allFour rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fc : allFour cols = true := by decide +kernel

def mkB (l : List M) : Nat := l.foldr (fun m acc => 2 ^ m.val ||| acc) 0
def acceptedN (can : List Nat) (sm : Nat) : Bool :=
  can.any fun v => v &&& sm == v
def missingN (cs : List (List M × Nat)) (sm : Nat) : Option (List M) :=
  (cs.find? (fun c => c.2 &&& sm == 0)).map Prod.fst
def scanN (cs : List (List M × Nat)) (can : List Nat) : Nat → Nat → Bool
  | 0,sm => (missingN cs sm).isSome || acceptedN can sm
  | d+1,sm => (missingN cs sm).elim (acceptedN can sm) (fun c => c.all fun x => scanN cs can d (2 ^ x.val ||| sm))

theorem mkB_testBit (l : List M) (i : Nat) : (mkB l).testBit i = l.any (fun x => decide (x.val = i)) := by
  induction l with
  | nil => simp [mkB]
  | cons a l ih =>
    have : mkB (a :: l) = 2 ^ a.val ||| mkB l := rfl
    rw [this, Nat.testBit_or, ih, Nat.testBit_two_pow, List.any_cons]

theorem mkB_disj (c s : List M) : (mkB c &&& mkB s == 0) = !(c.any fun x => s.contains x) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Bool.not_eq_true', List.any_eq_false]
  constructor
  · intro h x hx hs
    have := congrArg (fun n => n.testBit x.val) h
    simp only [Nat.testBit_and, mkB_testBit, Nat.zero_testBit, Bool.and_eq_false_iff, List.any_eq_false,
      decide_eq_true_eq] at this
    rcases this with h1 | h1
    · exact h1 x hx rfl
    · exact h1 x (by simpa using hs) rfl
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, mkB_testBit, mkB_testBit, Nat.zero_testBit]
    cases h1 : c.any (fun x => decide (x.val = i))
    · rfl
    · obtain ⟨x, hx, ex⟩ := List.any_eq_true.mp h1
      cases h2 : s.any (fun y => decide (y.val = i))
      · rfl
      · obtain ⟨y, hy, ey⟩ := List.any_eq_true.mp h2
        have hxy : x = y := Fin.ext ((of_decide_eq_true ex).trans (of_decide_eq_true ey).symm)
        subst hxy
        exact absurd (by simpa using hy) (h x hx)

theorem mkB_sub (v s : List M) : (mkB v &&& mkB s == mkB v) = v.all fun x => s.contains x := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, List.all_eq_true]
  constructor
  · intro h x hx
    have := congrArg (fun n => n.testBit x.val) h
    simp only [Nat.testBit_and, mkB_testBit] at this
    have h1 : v.any (fun y => decide (y.val = x.val)) = true := List.any_eq_true.mpr ⟨x, hx, by simp⟩
    rw [h1, Bool.true_and] at this
    obtain ⟨y, hy, ey⟩ := List.any_eq_true.mp this
    have hxy : y = x := Fin.ext (of_decide_eq_true ey)
    subst hxy; simpa using hy
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, mkB_testBit, mkB_testBit]
    cases h1 : v.any (fun y => decide (y.val = i))
    · rfl
    · obtain ⟨y, hy, ey⟩ := List.any_eq_true.mp h1
      have hs : s.contains y = true := h y hy
      have : s.any (fun x => decide (x.val = i)) = true :=
        List.any_eq_true.mpr ⟨y, by simpa using hs, ey⟩
      rw [this]; rfl

theorem missing_eqN (cs : List (List M)) (s : List M) :
    missing cs s = missingN (cs.map fun c => (c, mkB c)) (mkB s) := by
  unfold missing missingN
  rw [List.find?_map, Option.map_map]
  have : ((fun c : List M × Nat => c.2 &&& mkB s == 0) ∘ fun c => (c, mkB c)) =
      (fun c => !(c.any fun x => s.contains x)) := by
    funext c; exact mkB_disj c s
  rw [this]
  cases cs.find? (fun c => !(c.any fun x => s.contains x)) <;> rfl

theorem accepted_eqN (can : List (List M)) (s : List M) :
    accepted can s = acceptedN (can.map mkB) (mkB s) := by
  unfold accepted acceptedN
  rw [List.any_map]
  congr 1
  funext v
  exact (mkB_sub v s).symm

theorem scan_eqN (cs can : List (List M)) (d : Nat) (s : List M) :
    scan cs can d s = scanN (cs.map fun c => (c, mkB c)) (can.map mkB) d (mkB s) := by
  induction d generalizing s with
  | zero => simp only [scan, scanN, missing_eqN, accepted_eqN]
  | succ d ih =>
    simp only [scan, scanN, missing_eqN, accepted_eqN]
    congr 1
    funext c
    congr 1
    funext x
    exact ih (x :: s)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem srN : scanN ((clauses 28031139 false).map fun c => (c, mkB c)) (rows.map mkB) 4 0 = true := by
  decide +kernel

private theorem sr : scan (clauses 28031139 false) rows 4 [] = true := (scan_eqN _ _ _ _).trans srN

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem scN : scanN ((clauses 28031139 true).map fun c => (c, mkB c)) (cols.map mkB) 4 0 = true := by
  decide +kernel

private theorem sc : scan (clauses 28031139 true) cols 4 [] = true := (scan_eqN _ _ _ _).trans scN

theorem lb69 : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P {p | table 28031139 p = true} →
    8 ≤ P.card :=
  lb_of 28031139 rows cols sr sc fr fc

def cs (S : Nat) : Tab := {p | S.testBit (5*p.1.val+p.2.val) = true}

def LB (P Q k : Nat) : Prop :=
  ∀ z : Tr, (∀ u ∈ leaves z, u ∈ free) → cs P ⊆ tv z → (∀ q ∈ cs Q, q ∉ tv z) → k ≤ (leaves z).length

def pairMask (f : Fin 5 → Fin 5 → Bool) : Nat :=
  (List.finRange 25).foldl
    (fun acc b => if f (Fin.ofNat 5 (b.val / 5)) (Fin.ofNat 5 b.val) then acc ||| 2 ^ b.val else acc) 0

def relRow (P Q : Nat) : Nat := pairMask fun i i' =>
  (List.finRange 5).any fun j => P.testBit (5*i.val+j.val) && Q.testBit (5*i'.val+j.val)

def relCol (P Q : Nat) : Nat := pairMask fun j j' =>
  (List.finRange 5).any fun i => P.testBit (5*i.val+j.val) && Q.testBit (5*i.val+j'.val)

def coverMask (m : M) : Nat := pairMask fun i i' => bit m i && !bit m i'
def firstPair (R : Nat) : Option (Fin 5 × Fin 5) :=
  ((List.finRange 5).flatMap fun i => (List.finRange 5).map fun i' => (i,i')).find?
    fun x => R.testBit (5*x.1.val+x.2.val)

def noCover : Nat → Nat → Bool
  | 0, R => (firstPair R).isSome
  | d+1, R => match firstPair R with
    | none => false
    | some x => (List.finRange 32).all fun m =>
        !(bit m x.1 && !bit m x.2) || noCover d (R - (R &&& coverMask m))
def rhoLB (R : Nat) : Nat := (List.range 4).foldl (fun acc d => if noCover d R then d+1 else acc) 0
def rk (P Q : Nat) : Nat := rhoLB (relRow P Q) + rhoLB (relCol P Q)

theorem cs_T : cs 28031139 = {p | table 28031139 p = true} := rfl

theorem snd_cs_compl (T : Nat) (hT : T < 2 ^ 25) (p : Cell) :
    p ∈ cs (2 ^ 25 - (T + 1)) ↔ p ∉ cs T := by
  simp only [cs, Set.mem_setOf_eq]
  rw [Nat.testBit_two_pow_sub_succ hT]
  have h25 : 5*p.1.val+p.2.val < 25 := by omega
  simp [h25]
theorem cs_Tc (p : Cell) : p ∈ cs 5523292 ↔ p ∉ cs 28031139 := by
  have e : (5523292 : Nat) = 2 ^ 25 - (28031139 + 1) := by norm_num
  rw [e]
  exact snd_cs_compl 28031139 (by norm_num) p
theorem LB_mono {P Q P' Q' k : Nat} (h : LB P Q k) (hP : cs P ⊆ cs P') (hQ : cs Q ⊆ cs Q') :
    LB P' Q' k := by
  intro z fz hP' hQ'
  exact h z fz (hP.trans hP') (fun q hq => hQ' q (hQ hq))

theorem snd_fold_bit (g : Fin 25 → Bool) (n : Nat) : ∀ (l : List (Fin 25)) (acc : Nat),
    (l.foldl (fun acc b => if g b then acc ||| 2 ^ b.val else acc) acc).testBit n =
      (acc.testBit n || l.any (fun b => decide (b.val = n) && g b))
  | [], acc => by simp
  | b :: l, acc => by
    rw [List.foldl_cons, snd_fold_bit g n l, List.any_cons]
    by_cases hb : g b = true
    · simp only [hb, if_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_true, Bool.or_assoc]
    · simp only [hb, Bool.false_eq_true, if_false, Bool.and_false, Bool.false_or]
theorem pairMask_spec (f : Fin 5 → Fin 5 → Bool) (i i' : Fin 5) :
    (pairMask f).testBit (5*i.val+i'.val) = f i i' := by
  have h25 : 5*i.val+i'.val < 25 := by omega
  unfold pairMask
  rw [snd_fold_bit (fun b => f (Fin.ofNat 5 (b.val / 5)) (Fin.ofNat 5 b.val)) _ (List.finRange 25) 0]
  have e1 : (Fin.ofNat 5 ((5*i.val+i'.val) / 5) : Fin 5) = i := by
    apply Fin.ext; simp only [Fin.val_ofNat]; omega
  have e2 : (Fin.ofNat 5 (5*i.val+i'.val) : Fin 5) = i' := by
    apply Fin.ext; simp only [Fin.val_ofNat]; omega
  rw [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, -, hb⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hb1, hb2⟩ := hb
    rw [hb1, e1, e2] at hb2
    exact hb2
  · intro hf
    refine ⟨⟨5*i.val+i'.val, h25⟩, List.mem_finRange _, ?_⟩
    simp only [decide_true, Bool.true_and]
    rw [e1, e2]
    exact hf
theorem snd_sub_bit : ∀ (a b : Nat), b &&& a = b → ∀ i, (a - b).testBit i = (a.testBit i && !b.testBit i) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b hb i
    have hb0 : b.testBit 0 = true → a.testBit 0 = true := by
      intro h
      have := congrArg (fun x => x.testBit 0) hb
      simp only [Nat.testBit_and] at this
      rw [h] at this
      simpa using this
    have hhalf : b / 2 &&& a / 2 = b / 2 := by
      apply Nat.eq_of_testBit_eq
      intro j
      have : (b &&& a).testBit (j+1) = b.testBit (j+1) := congrArg (fun x => x.testBit (j+1)) hb
      rw [Nat.testBit_and] at this
      simp only [Nat.testBit_succ] at this
      rw [Nat.testBit_and]
      exact this
    have hle2 : b / 2 ≤ a / 2 := by
      rw [← hhalf]; exact Nat.and_le_right
    have hmod : b % 2 ≤ a % 2 := by
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · omega
      · have h1 : b.testBit 0 = true := by simp [Nat.testBit_zero, h]
        have h2 := hb0 h1
        simp only [Nat.testBit_zero, decide_eq_true_eq] at h2
        omega
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have : (a - b) % 2 = a % 2 - b % 2 := by omega
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp [h, h']
    | succ j =>
      simp only [Nat.testBit_succ]
      have : (a - b) / 2 = a / 2 - b / 2 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        simp
      · exact ih (a / 2) (by omega) (b / 2) hhalf j
theorem snd_diff_bit (R C n : Nat) :
    (R - (R &&& C)).testBit n = (R.testBit n && !C.testBit n) := by
  have hs : (R &&& C) &&& R = R &&& C := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and]
    cases R.testBit j <;> cases C.testBit j <;> rfl
  rw [snd_sub_bit R (R &&& C) hs n, Nat.testBit_and]
  cases R.testBit n <;> cases C.testBit n <;> rfl
theorem snd_firstPair (R : Nat) (x : Fin 5 × Fin 5) (h : firstPair R = some x) :
    R.testBit (5*x.1.val+x.2.val) = true := by
  unfold firstPair at h
  have := List.find?_some h
  simpa using this
theorem noCover_sound (d R : Nat) (h : noCover d R = true) (S : Finset M)
    (cov : ∀ i i' : Fin 5, R.testBit (5*i.val+i'.val) = true → ∃ m ∈ S, bit m i = true ∧ bit m i' = false) :
    d < S.card := by
  induction d generalizing R S with
  | zero =>
    simp only [noCover, Option.isSome_iff_exists] at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨m, hm, -⟩ := cov x.1 x.2 (snd_firstPair R x hx)
    exact Finset.card_pos.mpr ⟨m, hm⟩
  | succ d ih =>
    unfold noCover at h
    cases hx : firstPair R with
    | none => rw [hx] at h; exact absurd h Bool.false_ne_true
    | some x =>
      rw [hx] at h
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
      obtain ⟨m, hm, hm1, hm2⟩ := cov x.1 x.2 (snd_firstPair R x hx)
      have hm' := h m
      rw [hm1, hm2] at hm'
      simp only [Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or] at hm'
      have cov' : ∀ i i' : Fin 5, (R - (R &&& coverMask m)).testBit (5*i.val+i'.val) = true →
          ∃ m' ∈ S.erase m, bit m' i = true ∧ bit m' i' = false := by
        intro i i' hii
        rw [snd_diff_bit, Bool.and_eq_true, coverMask, pairMask_spec] at hii
        obtain ⟨hR, hC⟩ := hii
        obtain ⟨m', hm'S, h1, h2⟩ := cov i i' hR
        refine ⟨m', Finset.mem_erase.mpr ⟨?_, hm'S⟩, h1, h2⟩
        rintro rfl
        rw [h1, h2] at hC
        exact absurd hC (by decide)
      have := ih _ hm' (S.erase m) cov'
      rw [Finset.card_erase_of_mem hm] at this
      omega
theorem snd_rho_fold (R : Nat) (S : Finset M) (hS : ∀ d, noCover d R = true → d < S.card) :
    ∀ (l : List Nat) (acc : Nat), acc ≤ S.card →
      l.foldl (fun acc d => if noCover d R then d+1 else acc) acc ≤ S.card
  | [], acc, h => h
  | d :: l, acc, h => by
    rw [List.foldl_cons]
    apply snd_rho_fold R S hS l
    by_cases hd : noCover d R = true
    · rw [if_pos hd]; exact hS d hd
    · rw [if_neg hd]; exact h
theorem rhoLB_sound (R : Nat) (S : Finset M)
    (cov : ∀ i i' : Fin 5, R.testBit (5*i.val+i'.val) = true → ∃ m ∈ S, bit m i = true ∧ bit m i' = false) :
    rhoLB R ≤ S.card :=
  snd_rho_fold R S (fun d hd => noCover_sound d R hd S cov) _ 0 (Nat.zero_le _)
theorem rk_sound (P Q : Nat) : LB P Q (rk P Q) := by
  intro z fz hP hQ
  have sep : ∀ p q : Cell, p ∈ tv z → q ∉ tv z → ∃ u ∈ leaves z, p ∈ u ∧ q ∉ u := by
    intro p q hp hq
    by_contra hne
    exact hq (leaf_mono z p q
      (fun u hu hpu => Classical.byContradiction fun hqu => hne ⟨u, hu, hpu, hqu⟩) hp)
  let SR : Finset M := Finset.univ.filter
    (fun m => den false m ∈ leaves z ∧ ∃ i : Fin 5, bit m i = true ∧ ∃ i' : Fin 5, bit m i' = false)
  let SC : Finset M := Finset.univ.filter (fun m => den true m ∈ leaves z)
  have covR : ∀ i i' : Fin 5, (relRow P Q).testBit (5*i.val+i'.val) = true →
      ∃ m ∈ SR, bit m i = true ∧ bit m i' = false := by
    intro i i' h
    rw [relRow, pairMask_spec, List.any_eq_true] at h
    obtain ⟨j, -, hj⟩ := h
    rw [Bool.and_eq_true] at hj
    have hp : ((i, j) : Cell) ∈ tv z := hP hj.1
    have hq : ((i', j) : Cell) ∉ tv z := hQ (i', j) hj.2
    obtain ⟨u, hu, hpu, hqu⟩ := sep _ _ hp hq
    rcases fz u hu with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨m, hm⟩ := representSet a
      have eu : {p : Cell | p.1 ∈ a} = den false m := by
        ext x; simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false]; exact (hm x.1).symm
      have hmi : bit m i = true := (hm i).mpr hpu
      have hmi' : bit m i' = false := by
        cases e : bit m i'
        · rfl
        · exact absurd ((hm i').mp e) hqu
      refine ⟨m, ?_, hmi, hmi'⟩
      simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨eu ▸ hu, i, hmi, i', hmi'⟩
    · exact absurd hpu hqu
  have covC : ∀ j j' : Fin 5, (relCol P Q).testBit (5*j.val+j'.val) = true →
      ∃ m ∈ SC, bit m j = true ∧ bit m j' = false := by
    intro j j' h
    rw [relCol, pairMask_spec, List.any_eq_true] at h
    obtain ⟨i, -, hi⟩ := h
    rw [Bool.and_eq_true] at hi
    have hp : ((i, j) : Cell) ∈ tv z := hP hi.1
    have hq : ((i, j') : Cell) ∉ tv z := hQ (i, j') hi.2
    obtain ⟨u, hu, hpu, hqu⟩ := sep _ _ hp hq
    rcases fz u hu with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact absurd hpu hqu
    · obtain ⟨m, hm⟩ := representSet a
      have eu : {p : Cell | p.2 ∈ a} = den true m := by
        ext x; simp only [den, Set.mem_setOf_eq, if_true]; exact (hm x.2).symm
      have hmj : bit m j = true := (hm j).mpr hpu
      have hmj' : bit m j' = false := by
        cases e : bit m j'
        · rfl
        · exact absurd ((hm j').mp e) hqu
      refine ⟨m, ?_, hmj, hmj'⟩
      simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and]
      exact eu ▸ hu
  have cR := rhoLB_sound _ SR covR
  have cC := rhoLB_sound _ SC covC
  have injR : Function.Injective (den false) := fun _ _ e => den_eq_row e
  have injC : Function.Injective (den true) := fun _ _ e => den_eq_col e
  have hdisj : Disjoint (SR.image (den false)) (SC.image (den true)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨m', -, e⟩ := Finset.mem_image.mp hu2
    simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨-, i, hi, i', hi'⟩ := hm
    have h1 : ((i, (0 : Fin 5)) : Cell) ∈ den true m' := by
      rw [e]; simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false]; exact hi
    have h2 : ((i', (0 : Fin 5)) : Cell) ∉ den true m' := by
      rw [e]; simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false, hi']; decide
    simp only [den, Set.mem_setOf_eq, if_true] at h1 h2
    exact h2 h1
  have hsub : SR.image (den false) ∪ SC.image (den true) ⊆ (leaves z).toFinset := by
    intro u hu
    rw [List.mem_toFinset]
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.1
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
  have hcard : SR.card + SC.card ≤ (leaves z).length := by
    calc SR.card + SC.card
        = (SR.image (den false)).card + (SC.image (den true)).card := by
          rw [Finset.card_image_of_injective _ injR, Finset.card_image_of_injective _ injC]
      _ = (SR.image (den false) ∪ SC.image (den true)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (leaves z).toFinset.card := Finset.card_le_card hsub
      _ ≤ (leaves z).length := List.toFinset_card_le _
  unfold rk
  omega

namespace F9
abbrev Point := Cell
abbrev Wire := Tab
def op (b : Bool) (x y : Wire) : Wire := if b then x ∩ y else x ∪ y

lemma op_pres {x y : Wire} (b : Bool) {p q : Point}
    (hx : p ∈ x → q ∈ x) (hy : p ∈ y → q ∈ y) : p ∈ op b x y → q ∈ op b x y := by
  cases b
  · exact fun h => h.imp hx hy
  · exact fun h => ⟨hx h.1, hy h.2⟩

def ix (p : Point) : Nat := 5 * p.1.val + p.2.val

lemma ix_lt (p : Point) : ix p < 25 := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  unfold ix
  omega

lemma ix_inj : Function.Injective ix := by
  intro p q h
  have ha := p.2.isLt
  have hb := q.2.isLt
  unfold ix at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def bitmap : List Nat → Nat
  | [] => 0
  | i :: is => 2 ^ i ||| bitmap is

lemma bitmap_bit (is : List Nat) (i : Nat) : (bitmap is).testBit i = true ↔ i ∈ is := by
  induction is with
  | nil => simp [bitmap]
  | cons j js ih =>
    simp only [bitmap, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def fit (w : Wire) (P N : Nat) : Prop :=
  (∀ p, P.testBit (ix p) = true → p ∈ w) ∧
  (∀ p, N.testBit (ix p) = true → p ∉ w)

def axis (vertical : Bool) (p : Point) : Fin 5 := if vertical then p.1 else p.2
def point (vertical : Bool) (i j : Fin 5) : Point := if vertical then (i, j) else (j, i)

def slice (vertical : Bool) (P : Nat) (i : Fin 5) : Nat :=
  if vertical then (P >>> (5 * i.val)) &&& 31 else (P >>> i.val) &&& 1082401

lemma slice_bit (vertical : Bool) (P : Nat) (i j : Fin 5) :
    (slice vertical P i).testBit (if vertical then j.val else 5 * j.val) =
      P.testBit (ix (point vertical i j)) := by
  have hr : (31 : Nat).testBit j.val = true := by
    fin_cases j <;> decide
  have hc : (1082401 : Nat).testBit (5 * j.val) = true := by
    fin_cases j <;> decide
  cases vertical <;> simp [slice, point, ix, hr, hc, Nat.add_comm]

lemma slice_witness (vertical : Bool) (P N : Nat) (i j : Fin 5)
    (h : slice vertical P i &&& slice vertical N j ≠ 0) :
    ∃ k : Fin 5, P.testBit (ix (point vertical i k)) = true ∧
      N.testBit (ix (point vertical j k)) = true := by
  obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [Nat.testBit_and, Bool.and_eq_true] at hn
  have matrix :
      ∀ m : Fin 21, (1082401 : Nat).testBit m.val = true →
        ∃ k : Fin 5, m.val = 5 * k.val := by decide +kernel
  cases vertical
  · have hn0 := hn.1
    simp only [slice, Bool.false_eq_true, ite_false, Nat.testBit_and, Bool.and_eq_true] at hn0
    have hn21 : n < 21 := by
      by_contra hge
      have hf : (1082401 : Nat).testBit n = false := by
        apply Nat.testBit_eq_false_of_lt
        exact lt_of_lt_of_le (by decide : 1082401 < 2 ^ 21) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hf] at hn0
    obtain ⟨k, hk⟩ := matrix ⟨n, hn21⟩ hn0.2
    change n = 5 * k.val at hk
    have h₁ := slice_bit false P i k
    have h₂ := slice_bit false N j k
    simp only [Bool.false_eq_true, ite_false] at h₁ h₂
    rw [hk, h₁, h₂] at hn
    exact ⟨k, hn⟩
  · have hn0 := hn.1
    simp only [slice, ite_true, Nat.testBit_and, Bool.and_eq_true] at hn0
    have hn5 : n < 5 := by
      have hn' := hn0.2
      rwa [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq] at hn'
    exact ⟨⟨n, hn5⟩, by simpa only [← slice_bit true, ite_true] using hn⟩

def pairBits (p : Fin 5 → Fin 5 → Bool) : Nat :=
  bitmap ((List.finRange 5).flatMap fun i =>
    ((List.finRange 5).filter (p i)).map fun j => ix (i, j))

lemma pairBits_bit (p : Fin 5 → Fin 5 → Bool) (i j : Fin 5) :
    (pairBits p).testBit (ix (i, j)) = p i j := by
  apply Bool.eq_iff_iff.mpr
  rw [pairBits, bitmap_bit, List.mem_flatMap]
  constructor
  · rintro ⟨a, _, ha⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
    have hpair : (a, b) = (i, j) := ix_inj he
    have ha' : a = i := congrArg Prod.fst hpair
    have hb' : b = j := congrArg Prod.snd hpair
    subst a
    subst b
    exact (List.mem_filter.mp hb).2
  · intro h
    exact ⟨i, List.mem_finRange _, List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, h⟩, rfl⟩⟩

lemma pairBits_subset {p q : Fin 5 → Fin 5 → Bool}
    (h : ∀ i j, p i j = true → q i j = true) :
    pairBits p &&& pairBits q = pairBits p := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and]
  cases hbit : (pairBits p).testBit n
  · simp
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ((bitmap_bit _ _).mp hbit)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [pairBits_bit] at hbit
    rw [pairBits_bit, h i j hbit]
    simp

def req (vertical : Bool) (P N : Nat) : Nat :=
  pairBits (fun i j => slice vertical P i &&& slice vertical N j != 0)

def maskCut (r : Fin 32) : Nat :=
  (#[0x0, 0x1e, 0x3a0, 0x39c, 0x6c00, 0x681a, 0x6720, 0x6318,
     0xb8000, 0xb0016, 0xa82a0, 0xa0294, 0x9cc00, 0x94812, 0x8c620, 0x84210,
     0xf00000, 0xe0000e, 0xd001a0, 0xc0018c, 0xb02c00, 0xa0280a, 0x902520, 0x802108,
     0x738000, 0x630006, 0x5280a0, 0x420084, 0x318c00, 0x210802, 0x108420, 0x0]
       : Array Nat)[r.val]!

lemma maskCut_eval : ∀ r : Fin 32,
    maskCut r = pairBits (fun i j => r.val.testBit i.val && !(r.val.testBit j.val)) := by
  decide +kernel

def joinCut (rs : List (Fin 32)) : Nat :=
  rs.foldr (fun r c => maskCut r ||| c) 0

lemma joinCut_bit (rs : List (Fin 32)) (i j : Fin 5) :
    (joinCut rs).testBit (ix (i, j)) = (rs.any fun r =>
      r.val.testBit i.val && !(r.val.testBit j.val)) := by
  induction rs with
  | nil => simp [joinCut]
  | cons r rs ih =>
    change (maskCut r ||| joinCut rs).testBit (ix (i, j)) = _
    simp only [Nat.testBit_or, maskCut_eval, pairBits_bit, ih, List.any_cons]

def admits (rs cs : List (Fin 32)) (p q : Point) : Prop :=
  (∀ r ∈ rs, r.val.testBit p.1.val = true → r.val.testBit q.1.val = true) ∧
  (∀ c ∈ cs, c.val.testBit p.2.val = true → c.val.testBit q.2.val = true)

def supported (rs cs : List (Fin 32)) (w : Wire) : Prop :=
  ∀ p q, admits rs cs p q → p ∈ w → q ∈ w

lemma req_subset {rs cs : List (Fin 32)} {w : Wire} (hs : supported rs cs w)
    {P N : Nat} (hf : fit w P N) (b : Bool) :
    req b P N &&& joinCut (if b then rs else cs) = req b P N := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and]
  cases hn : (req b P N).testBit n
  · simp
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ((bitmap_bit _ _).mp hn)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [req, pairBits_bit] at hn
    have hne : slice b P i &&& slice b N j ≠ 0 := by simpa using hn
    obtain ⟨k, hp, hq⟩ := slice_witness b P N i j hne
    rw [joinCut_bit]
    have hm := hf.1 _ hp
    have hnm := hf.2 _ hq
    have hsep : ¬ admits rs cs (point b i k) (point b j k) :=
      fun ha => hnm (hs _ _ ha hm)
    have hsep' : ¬ ∀ r ∈ (if b then rs else cs),
        r.val.testBit i.val = true → r.val.testBit j.val = true := by
      intro h
      apply hsep
      cases b
      · exact ⟨fun _ _ h => h, h⟩
      · exact ⟨h, fun _ _ h => h⟩
    have he : (List.any (if b then rs else cs) (fun r =>
        r.val.testBit i.val && !(r.val.testBit j.val))) = true := by
      push Not at hsep'
      obtain ⟨r, hr, h₁, h₂⟩ := hsep'
      exact List.any_eq_true.mpr ⟨r, hr, by simp [h₁, show r.val.testBit j.val = false by simpa using h₂]⟩
    simp [he]

lemma axisMask (s : Set (Fin 5)) : ∃ r : Fin 32, ∀ i : Fin 5,
    r.val.testBit i.val = true ↔ i ∈ s := by
  classical
  let l := ((List.finRange 5).filter fun i => i ∈ s).map Fin.val
  have hl : bitmap l < 32 := by
    change bitmap l < 2 ^ 5
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro h
    have hm := (bitmap_bit l i).mp h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    exact Nat.not_le_of_lt k.isLt hi
  refine ⟨⟨bitmap l, hl⟩, fun i => ?_⟩
  change (bitmap l).testBit i.val = true ↔ i ∈ s
  rw [bitmap_bit]
  simp only [l, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, he⟩ => (Fin.ext he) ▸ hj, fun h => ⟨i, h, rfl⟩⟩

def cap1 : List (Nat × Nat) := [
  (1, 0x4189228),
  (2, 0x81a1281),
  (3, 0x101a800b),
  (4, 0x9002ab),
  (5, 0x2244914),
  (7, 0x8260981),
  (8, 0x10264007),
  (9, 0xa00197),
  (10, 0x2414454),
  (11, 0x4418468),
  (13, 0x1041c00e),
  (14, 0xc0007e),
  (15, 0x3002d50),
  (16, 0x5003660),
  (17, 0x9003b80),
  (19, 0x18003f0),
  (20, 0x22056c00),
  (21, 0x2409b400),
  (22, 0x280e3800),
  (23, 0x300fc000)]

def cap2 : List (Nat × Nat) := [
  (1, 0x14474b885c5fff800400ebf86211dfc2a17fb22fc22f5d9abe2a794f4574edf6a3d8f86),
  (2, 0x18784ba0687fff839fe0010068135fcbf851c43fcf84673adf3c489f54b65bf1ed61e2d),
  (3, 0x1f804b014d7fff869fe1abf8ff00080228431e9246a6ffa2fe7cf983111d77e3c78b2db),
  (4, 0x9092cba8052604900da40971ea500f1aab53febfcfafff000f6ac9d355fff016ad7b3ff),
  (5, 0x2225d5449a90017ffc02760fd124f07e54acfd48be59db4f31d517a4fa6abd7e52f4dc6),
  (7, 0x28791560b0b073ffffe004081826b17ff8b14459ff912e2f69fc0c95f8ce571fdf211eb),
  (8, 0x2f81150193b0d3ffffe3561fff00204018870d90d4d3bf6973fc9f81321bda3fc47765d),
  (9, 0xa0939564032201b029a4143b996023785ebf4dd9ffdbff000bd59cb53afff1605fa7e7f),
  (10, 0x422ce6162ac00809f05fff07c58f40a557ccfd64397cf355d087b7a8afa3bae97cf4c3d),
  (11, 0x444f261a34c13e00405ffff8068f8485a7ff3267217f3c95e40bfb4a8fc5e68fbf981bb),
  (13, 0x4f88260327c1ae0d707fffffff08008438061b8631e2bfd4724fff82231fac223ffe6d6),
  (14, 0xc09aa61c07020c1060ec187387c806b5ff0e3be739ffff0006cfb36aa3fff0efc09efd7),
  (15, 0x10324f857c808006e821ba08615fff83f47e8fff83e7cc0e78091267cffe937c9528f9fb),
  (16, 0x10547389bd00dd040021bc0c426ffffc187ffa3ffc07f00f98422627fcff1ca9da05ff3d),
  (17, 0x1097838e3e00de06f0310008438fffffff830c3ffff8000fe0930447ffcfe0d103b6ffe6),
  (19, 0x18192b8fc000e0070039c00e73ff00739c738e3ffffffc0000db3667cccfff1ddfbf0927),
  (20, 0x1f224c0fffff0007ffc1fff07c0fff83e07c0fc00000000fff1c387f0ff000e1e3c7f1f8),
  (21, 0x1f44700ffffffff80001ffff800ffffc007ff0000000000fffe03f87f0f000fe03f8fe38),
  (22, 0x1f87800ffffffffffffe0000000fffffff8000000000000fffffc007ff0000fffc00ffc0),
  (23, 0x1ff8000ffffffffffffffffffff00000000000000000000ffffffff8000000ffffff0000)]

def cap3 : List (Nat × Nat) := [
  (1, 0xabfc0f5a3ff7ff7ffff8012218fffedd47fffb77ffdf7be1e3dfe3711fff591ffcffffffc3f3ff188fe9dfffefd91dfdffffddbafffffbe8fff7f3df57f7a3fffffdff5ffe7eb5fdefa8f7fde8f),
  (2, 0x4aafde05a5ffefbfffffb1fffc00910de4bfffffdbbebfe867cffebbf4d1bea37dfefffffd5fc6fffa3f77c727fea36bffff76fff6fa8ffffffcfdfe1fff1ef7ffff3fd3bfbfe7ffeb8fd5ffc7bd),
  (3, 0xa2eb4aada9ff6fffffffb2fffd97fffff0042435d9f7dbfea37644773cd3ffffc3fffffffecd4ffffd5ab7fff97fdf47bc0fbfedff7c33c63d1bffffffffffffffff497fff8abfffc7b9ffffebd7),
  (4, 0x12e2ddeff802146db7fe794fbed27dfbdf53fe777fbffffff5d8bff5bfa7fcbdf42f79457c0bfbff39e3f7fcf6fffffc7bc3ffffffff9518f57fd2c5c73ffaf5c6ad6ffffffffffffffffffffffff),
  (5, 0x155e395ede5fbfee0048ffffe2f97f7ebbcbfdfaff7feef99e3c37fec3befd8cffdb87e7ffffffec61ebcefbfffd8cfdeff7ffdedbfffefbeaefffa7ecbdffabbfebfffffff55f2f7ff66aef7fea),
  (7, 0x5556fe12de9ffdbec7fffffffc402262ebd3ffffefaebff079f2bbfff7278f269fff2bfa5ffffffffbc5fbdff19b26b6fddbfffffdd877ffff3ffefb3b97ffccf7cdffffffde7ff3ff9df3a5fff3),
  (8, 0xa5726b3adf1fbdfecbfffffffefa7ffff2004989ede7ddfba95e7644ef2f9ffffc3fd9aafffffffffdb2ebe5ffffdfb87eff03f77fe98d61f3fc9ffffffffffd19ffffffff99f5e5ffc7fff3fffc),
  (9, 0x13654ff7f900294dc53efdff9ee7c6ff6fbe3ebebffeffffdd7a35bfffbc97fdfac3d97f7fca2be0e77c5fffff3bbfff87fff0ffffffe0875fc47fcc38fcffff3ffff24fa7fffffffffffffffffff),
  (10, 0x1d98835cf7fe4fbee20116f2ff7ffff1f3ffc9efefe7fef79e6cd8daafffc7ee87f7eec5dff55f36ffffffff09ffee87f77fddb7ffeffee79fff6d7ffceebd5ffdd7fb68fdbffffffffe77cdaf57f),
  (11, 0x1d99185f37fe8ff77bcbf880457ffffe35ffd1fdf7ff9f7de78f1ab8d7fffe370b7ff6abf2f62fdf7fffffffffc4770bfbb6effbfffdff79e7fbbebfff372e7fee63ffb3fe7fffffffff9bf1cb9ff),
  (13, 0x1e1e127ab7ff0fb7fbd3fef4ffffffffffc0012ddc4f3f9ff80ffcdcdfc0e73ffffe1f339bf99d9f8ffffffffffffff3fc3bfeff81fb7f81f80ffff0fffffffff0ff3c3fccdfffffffffe3fff3e7f),
  (14, 0x1fe01b7ffe000d2793e37cf8dff7fcfb77ffe13fff6fbffffff01f1f18fffffff3ba1fc5fffe2fffffe057c38de67ffffc3fffff87fffffe000c303fffc7cf9ffffffffffffe198ffffffffffffff),
  (15, 0x1fffe39cc7fff0381c0007ff69bffb4dfbffffc7ebf5ffe7ffffe01fe0ff07c7fc3deffedc3fc63bf7ff9877eff8fffffffc0ffefff7fffffff03f3f3ff80fffff7bdfc2f76fe1ebaf57fffffffff),
  (16, 0x1ffffc1f07fff1c01ffda70001bffb8fbdfffff8f3ffd7f9ffffffe000fff807ffc1f7f8e37ff7c1fbffe0bbf1ff7fffffffff037ffeffffffffc03fcffff01fff83effcfbb7fe0dcb9ffffffffff),
  (17, 0x1fffffe007fffe001ffdc7ff71f8000dbefffffffc79e7fe7fffffffff000007fffe07ff03bff81dfc7fff03feffbffffffffffff81b7fffffffffc00fffffe03ffc0fff03c7fff1f3e7fffffffff),
  (19, 0x1ffffffff80000001ffe07ff81fffc0ffffffe36fb7df7fffffffffffffffff8000007fffc3fffe1ffffffc3fffffffc003f0fc3fe1ffffffffffffff00000003ffffffffffffffffffffc01fffff),
  (20, 0x1fffffffffffffffe00007fffe3ffff1c0ffffc70381f8007ffffffffffffffffffff800003ffffe007ffffc00ffc7ffffc00ffc7fe3ffffffffffffffffffffc0000ffffc07fffe03fffffe03fff),
  (21, 0x1ffffffffffffffffffff800003ffffe00fffff803fe00007fffffffffffffffffffffffffc00000007fffffff0007fffffff0007ffc7ffffffffffffffffffffffff0000007fffffc07fffffc07f),
  (22, 0x1fffffffffffffffffffffffffc0000000fffffffc0000007fffffffffffffffffffffffffffffffff800000000007ffffffffff80007ffffffffffffffffffffffffffffff800000007fffffff80),
  (23, 0x1fffffffffffffffffffffffffffffffff000000000000007ffffffffffffffffffffffffffffffffffffffffffff8000000000000007ffffffffffffffffffffffffffffffffffffff8000000000)]

def filterCovers (q : Nat) (cs : List (Nat × Nat)) : Nat :=
  cs.foldr (fun (i, m) acc => if q.testBit i then m &&& acc else acc)
    0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def canCover (cs : List (Nat × Nat)) (q : Nat) : Bool := filterCovers q cs != 0

lemma filter_mono {q r : Nat} (h : ∀ i, q.testBit i = true → r.testBit i = true)
    (cs : List (Nat × Nat)) (k : Nat) :
    (filterCovers r cs).testBit k = true → (filterCovers q cs).testBit k = true := by
  induction cs with
  | nil => exact id
  | cons c cs ih =>
    obtain ⟨i, m⟩ := c
    simp only [filterCovers, List.foldr_cons]
    by_cases hq : q.testBit i = true
    · simp only [hq, h i hq, ite_true, Nat.testBit_and, Bool.and_eq_true]
      exact fun h₁ => ⟨h₁.1, ih h₁.2⟩
    · rw [ite_eq_right hq]
      by_cases hr : r.testBit i = true
      · simp only [hr, ite_true, Nat.testBit_and, Bool.and_eq_true]
        exact fun h₁ => ih h₁.2
      · rw [ite_eq_right hr]
        exact ih

lemma canCover_of {xs : List (Nat × Nat)} {q r : Nat} (h : q &&& r = q)
    (hc : canCover xs r = true) : canCover xs q = true := by
  have h₁ : filterCovers r xs ≠ 0 := by simpa [canCover] using hc
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h₁
  have hqr (i : Nat) (hi : q.testBit i = true) : r.testBit i = true := by
    have hh := congrArg (fun x => Nat.testBit x i) h
    simpa only [Nat.testBit_and, hi, Bool.true_and] using hh
  have h₂ := filter_mono hqr xs k hk
  have hn : filterCovers q xs ≠ 0 := by
    intro he
    rw [he] at h₂
    simp only [Nat.zero_testBit, Bool.false_eq_true] at h₂
  simpa [canCover] using hn

set_option maxHeartbeats 50000 in
lemma cap1_ok : ∀ a : Fin 32, canCover cap1 (joinCut [a]) = true := by
  decide +kernel

theorem filterCovers_or (q1 q2 : Nat) (cs : List (Nat × Nat)) :
    filterCovers (q1 ||| q2) cs = filterCovers q1 cs &&& filterCovers q2 cs := by
  induction cs with
  | nil =>
    apply Nat.eq_of_testBit_eq; intro k
    simp only [filterCovers, List.foldr_nil, Nat.testBit_and, Bool.and_self]
  | cons e cs ih =>
    obtain ⟨i, m⟩ := e
    have h : ∀ q, filterCovers q ((i, m) :: cs) =
        if q.testBit i then m &&& filterCovers q cs else filterCovers q cs := fun q => rfl
    rw [h, h, h, ih, Nat.testBit_or]
    apply Nat.eq_of_testBit_eq; intro k
    cases q1.testBit i <;> cases q2.testBit i <;>
      simp only [Bool.or_true, Bool.or_false, ite_true, ite_false, Bool.false_eq_true, Nat.testBit_and] <;>
      cases m.testBit k <;> simp

def FL2 : List Nat := [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x10004b0000060480040001006000080220410002420445000e284803001440008100200,
  0x200115000000013028000408100020401080040094110a0001d40480300a10004020040,
  0x1000020008009a0000008000000080104104480260000000881100050000401009,
  0x4008260000000800404c18000408008400041004216030000003b3000301a0000090010,
  0x2000400040000000870020000002002120200221c0000080102010420020008082,
  0x400020000002000100381000000100409001040930000041000220280200004404,
  0x800000010000000020001080000000080208800082bf0002408000001900000002250,
  0x101003800000800400210008400f00001002083f8000000000000007ccce000000000920,
  0x8800004000000000000201007008010802fc000000000204000443000102040004,
  0x1040000000200000000010200038402040483e00000000100404084801001200002,
  0x10002000000000010000000800010800104019cf80000009000010008600000920020,
  0x201000000000000800000480000107082060007c000000002208808100890000001,
  0x2000800000000000000400200040081002227002f0000040200400040c0048010100,
  0x8004000000000000000201000020440801403858c00000810020002030404080800,
  0x8092800000020010008400210040021002000081098bc0000000000000fff0000000007,
  0x1f00000fffff00000000000000000000000000000000000fff000000000000e000000000,
  0x10000000485fff80000000000000000000000000000000029e000000000001e00000000,
  0x200000009090007ffc00000000000000000000000000000921c000000000001e0000000,
  0x8000000003053829fe00000000000000000000000000020403c000000000201c000000,
  0x4000000220c00000001fff0000000000000000000000001440038000000000003c00000,
  0x400000004412e000000abf800000000000000000000008020007800000004000380000,
  0x20000000280000970025607c0000000000000000000004010000780000008000070000,
  0xf8000010100820410610218ff0000000000000000000000724c9980000000220400000,
  0x100000003c00000000000000000fff80000000000000000e00000007000000000000f000,
  0x400080400dc0000000000000115fc000000000000000180000000f000008000000e00,
  0x2000408000006e000000000024b03e000000000000000600000000f000040000001c0,
  0x878002020006003030000000002114bf80000000000002a09300015500001100001000,
  0x4001200000000001b8000008f000007c0000000000001800000000f0002000000038,
  0x4470008100110000000c0c000018480017f0000000000908402604a050000802008000,
  0x224c0040800000880022006000440240480fc000000004500810620aa0000081004000,
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]
def FL3 : List Nat := [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x2294005802146937fe780122000910dc004243559b493a8000044131051808140c69457c00d06f1881a15c7207c81439c0f34c9a678018605182c1c117f0a146ad60951bf82a35fc288857fc285,
  0x45028129002948c0048dff9e0402262a2004988ed268cf000001244c3000d048c1901a25ca2be0c6180cac1f19904b06cd303d659c80061e0049c830885ff8011c924fa7f9055217f8462a17fe0,
  0x4a008000049843e790f9ec000000e0000001c9a699e00102000020010a020034000240000602100023c5211a02003c0b02e57448000010000c4003870e4000c400523f8825e1c381d1a1c390,
  0x1c00005836000d26020110804577fcf031c0012dc4471e158000181800c0c6260332060192f00d160fe057c309c46603f032ccb381e97e0000082030fc060c1fe0433820cc1e198ffffe03c18307f,
  0x100a1000042513c2780000107cfa15000001540f1d19e000000010002411002810011000009f08800140848451007800ead880f1010000001000c7070201c02124134c580885fc6b80f1c0807,
  0x210a0000904800004f09e2784f1630000088c463c879800000008008108828008000bc009008600048209220883842b503501aa00800004000038c08d1a109630088498110257fc628c23468,
  0x200002280000005800278009ec004fb470000001c0e3d9f800004040080003df0021900080800800140020004023df00000f03e01f20000000000000004ca95008d200784d8090e5c7803ff32a54,
  0x1fffe000000000001c00070001b8000db8fffe00e071c7e07fffe00000000000000007f8003fc001f07f8003e0f83ffc003c0f0278127ffffff00000000000003f000fc00307e0018307fc01fffff,
  0xa2dc000000000017fc0000000000009c43fe307039c37800409fe000000000000001400001f0011803e000706f081400030701380a0018e07fc00000000000068001fc03827e01c080a801fc68d,
  0x145438000000000000005ff000000042abc3e06a870e2e60102001fe00000000000003e000a0000c41c1801ae189048001c00c0e81100071e803f00000000000b780242034541e02341440057fe2,
  0x4de000000000043c010f00c000000e003e363838e3fe041821a1bf0000000000000500002800202057007219a22000010043f8090000554042c000000000062c024d03c1e67132a0dc005c7b1,
  0x1d80001c00000000000000000137f80031ffc000e36596618600000000ff000000000680c034060073e0000301c0660000340d020604fe600000003f000000002c03cb00f02600098b1610018b17f,
  0x80180f0000000013c000000010780a1543c030732d9779e1801a000007f80000000000600223c11880408080c4510800020f01021c951800080001c000000006016db05a361805c98f8801c988f,
  0x1000314c0000000000004f00027800163bc0006ab64b6e79860001a003807c0000000445c000220c600104309200884003c00808407e086000020083000000039529240a52e0182a7566400a756a,
  0x12600967f80000000122004880c2440b471220363b2cb7ffd550151518a494b8000001457c0a2be0216057c084223ffc000300c3861f8000000410040000000006ad624fa7fe198ffffffc01fffff,
  0x1fffffffffffffffe00000000000000000000000000000007ffffffffffffffffffff8000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000,
  0x2ab4005a1ff6fb7ffff80000000000000000000000000000204443310d1b48141cefffffc000000000000000000000000000000000003860d187d3c157f1a37ffff000000000000000000000000,
  0x5522812de1fbdae00007fffe0000000000000000000000008103244c3268d049c1b000003ffffe000000000000000000000000000000461e22c9ea32895ff880000ffffc0000000000000000000,
  0x24a00801f2dbec3ffb0fffc00000000000000000000002142000024018e22003e09aa5c4d46fff800000000000000000000000000014031189cfa1b971ec411cd0953bf800000000000000000,
  0x1c18005837fe0fb660000000003ffff00000000000000000000c189887c0c6260376000000000000007ffffc000000000000000000007e01800b2c30fc262c5fc00000000007fffe0000000000000,
  0x8100a121e06b77bc3f80000187ffe00000000000000006003000051002611083c162392c000000005a95fff00000000000000000043006001b6b0df172623e063300000002ab5fc00000000000,
  0x100210a5e00b96e00006f0fe2f87f1c0000000000000001800c0400c00c10887c0080000311d16001a2cac00ffc0000000000000001880180e49707cca9d5a80000828cc01155203f8000000000,
  0xa06002280910297e893fa24ffc927ffff000000000000002805644442c0213ffc021d128be8949f8fd12a3e5f97f8000000000000000000000189f0ffffffffd09f3417ccd88b5e5c78000000000,
  0x1fffe00007fff000000000000000000000ffffc0000000007fffe00000000007fc0000000000000000000000000007ffffc0000000007ffffff000000ff8000000000000000000000007fffe00000,
  0xaafc00021ff0001ffd8000000000000043fff8000000000060dfe00000000017c007f8030000000000000000000014bdfff000000028fbe8ffc0000157f0003f800000000000000000a857fc000,
  0x155638005e1f000000007ff6000000000bc3fc7000000000183001fe0000000483c0000003fc018000000000000004b4ec00ffc0000076fbea03f0002880fe000000fc2000000000001462a03f80,
  0x4006de00049fe000c7dc31f71c0000000093ffffc000000061c2babbf00000221de02bf0195f80dfc000000000002222fddb76f8000007ffff3cfc001b971e00f7c03fd03c000000000dd1a5c780,
  0x1d98001c07fe000000000000003ffb0000ffc1c003800000060c000000ff00060001e00000000000007f803000000603f30000007fe07e6187f0003f0c20001fc00000000007e008000613c00007f,
  0x89180f023e81c01bc9a0000018fb8e0047d1f803fe000061831aa0001ff8010b40f6a8e2400000000fe09bf1000109f9b6e0003afc7f79e0fb8033cf172003ee03e00000067e05c80788f1c800f,
  0x1108314c5e44038000006f2682f9341c0bc89c70381f8001860c01aa03b07c08435a80000354632001e986400f8c087d6400db46da3fee79ea02d3a3cc80d5a80000b40f40741e20356668c0356a,
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

set_option maxRecDepth 20000 in
theorem FL2_ok : ∀ r : Fin 32, filterCovers (maskCut r) cap2 = FL2.getD r.val 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem FL3_ok : ∀ r : Fin 32, filterCovers (maskCut r) cap3 = FL3.getD r.val 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem cap2_FL : ((List.finRange 32).all fun a => (List.finRange 32).all fun b =>
    (FL2.getD a.val 0 &&& FL2.getD b.val 0) != 0) = true := by
  decide +kernel

lemma cap2_ok : ∀ a b : Fin 32, canCover cap2 (joinCut [a, b]) = true := by
  intro a b
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp cap2_FL a (List.mem_finRange a)) b (List.mem_finRange b)
  have e : joinCut [a, b] = maskCut a ||| maskCut b := by
    simp only [joinCut, List.foldr_cons, List.foldr_nil, Nat.or_zero]
  unfold canCover
  rw [e, filterCovers_or, FL2_ok, FL2_ok]
  exact h2

set_option maxRecDepth 20000 in
theorem cap3_FL : ((List.finRange 32).all fun a => ((List.finRange 32).filter (fun b => decide (a ≤ b))).all
    fun b => ((List.finRange 32).filter (fun c => decide (b ≤ c))).all fun c =>
      (FL3.getD a.val 0 &&& (FL3.getD b.val 0 &&& FL3.getD c.val 0)) != 0) = true := by
  decide +kernel

lemma cap3_ordered : ∀ a b c : Fin 32, a ≤ b → b ≤ c →
    canCover cap3 (joinCut [a, b, c]) = true := by
  intro a b c hab hbc
  have h1 := List.all_eq_true.mp cap3_FL a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b (List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hab⟩)
  have h3 := List.all_eq_true.mp h2 c (List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hbc⟩)
  have e : joinCut [a, b, c] = maskCut a ||| (maskCut b ||| maskCut c) := by
    simp only [joinCut, List.foldr_cons, List.foldr_nil, Nat.or_zero]
  unfold canCover
  rw [e, filterCovers_or, filterCovers_or, FL3_ok, FL3_ok, FL3_ok]
  exact h3

lemma cap3_ok (a b c : Fin 32) : canCover cap3 (joinCut [a, b, c]) = true := by
  rcases le_total a b with h | h
  · rcases le_total b c with h' | h'
    · exact cap3_ordered a b c h h'
    · rcases le_total a c with h'' | h''
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered a c b h'' h'
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered c a b h'' h
  · rcases le_total a c with h' | h'
    · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered b a c h h'
    · rcases le_total b c with h'' | h''
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered b c a h'' h'
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered c b a h'' h

def axisCost (q : Nat) : Nat :=
  if q = 0 then 0 else if canCover cap1 q then 1 else
    if canCover cap2 q then 2 else if canCover cap3 q then 3 else 4

lemma axisCost_sound {q : Nat} {xs : List (Fin 32)} (h : q &&& joinCut xs = q) :
    axisCost q ≤ xs.length := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩
  · have hq : q = 0 := by simpa [joinCut, eq_comm] using h
    simp [axisCost, hq]
  · have h₁ := canCover_of h (cap1_ok a)
    simp [axisCost, h₁]
    split <;> omega
  · have h₂ := canCover_of h (cap2_ok a b)
    unfold axisCost
    simp only [h₂, ite_true, List.length_cons, List.length_nil]
    split_ifs <;> omega
  · have h₃ := canCover_of h (cap3_ok a b c)
    unfold axisCost
    simp only [h₃, ite_true, List.length_cons, List.length_nil]
    split_ifs <;> omega
  · unfold axisCost
    split_ifs <;> simp only [List.length_cons] <;> omega

def lower (P N : Nat) : Nat :=
  max 1 (axisCost (req true P N) + axisCost (req false P N))

lemma lower_sound {rs cs : List (Fin 32)} {w : Wire} (hs : supported rs cs w)
    {P N : Nat} (hf : fit w P N) (hpos : 0 < rs.length + cs.length) :
    lower P N ≤ rs.length + cs.length := by
  have hr := axisCost_sound (req_subset hs hf true)
  have hc := axisCost_sound (req_subset hs hf false)
  exact max_le (by omega) (Nat.add_le_add hr hc)

def cuts (p : Nat) : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | n + 1 =>
    if p.testBit n then
      (cuts p n).flatMap fun (a, b) => [(a ||| 2 ^ n, b), (a, b ||| 2 ^ n)]
    else cuts p n

lemma findCut (p : Nat) (s : Nat → Prop) (n : Nat) :
    ∃ ab ∈ cuts p n, ∀ i,
      (ab.1.testBit i = true ↔ i < n ∧ p.testBit i = true ∧ s i) ∧
      (ab.2.testBit i = true ↔ i < n ∧ p.testBit i = true ∧ ¬ s i) := by
  classical
  induction n with
  | zero => exact ⟨(0, 0), by simp [cuts], fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨⟨a, b⟩, hab, h⟩ := ih
    by_cases hp : p.testBit n = true
    · by_cases hs : s n
      · refine ⟨(a ||| 2 ^ n, b), ?_, ?_⟩
        · simp only [cuts, hp, ite_true, List.mem_flatMap]
          exact ⟨(a, b), hab, by simp⟩
        · intro i
          rcases eq_or_ne n i with rfl | hi
          · simp [(h n).2, hp, hs]
          · have hle : i < n + 1 ↔ i < n := by omega
            simp [Nat.testBit_or, hi, (h i).1, (h i).2, hle]
      · refine ⟨(a, b ||| 2 ^ n), ?_, ?_⟩
        · simp only [cuts, hp, ite_true, List.mem_flatMap]
          exact ⟨(a, b), hab, by simp⟩
        · intro i
          rcases eq_or_ne n i with rfl | hi
          · simp [(h n).1, hp, hs]
          · have hle : i < n + 1 ↔ i < n := by omega
            simp [Nat.testBit_or, hi, (h i).1, (h i).2, hle]
    · refine ⟨(a, b), by simpa [cuts, hp] using hab, fun i => ?_⟩
      rcases eq_or_ne n i with rfl | hi
      · simp [(h n).1, (h n).2, hp]
      · have hle : i < n + 1 ↔ i < n := by omega
        simp [(h i).1, (h i).2, hle]

lemma wireCut (p : Nat) (w : Wire) :
    ∃ ab ∈ cuts p 25, ∀ x : Point,
      (ab.1.testBit (ix x) = true ↔ p.testBit (ix x) = true ∧ x ∈ w) ∧
      (ab.2.testBit (ix x) = true ↔ p.testBit (ix x) = true ∧ x ∉ w) := by
  obtain ⟨ab, hab, h⟩ := findCut p (fun i => ∃ x ∈ w, ix x = i) 25
  refine ⟨ab, hab, fun x => ?_⟩
  have he : (∃ y ∈ w, ix y = ix x) ↔ x ∈ w :=
    ⟨fun ⟨y, hy, h⟩ => ix_inj h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  simpa only [ix_lt x, true_and, he] using h (ix x)

lemma bit_mono {a b : Nat} (h : a &&& b = a) (k : Nat) (hk : a.testBit k = true) :
    b.testBit k = true := by
  have h' := congrArg (fun x : Nat => x.testBit k) h
  simpa only [Nat.testBit_and, hk, Bool.true_and] using h'

lemma req_mono (b : Bool) {P P' N N' : Nat} (hp : P &&& P' = P) (hn : N &&& N' = N) :
    req b P N &&& req b P' N' = req b P N := by
  apply pairBits_subset
  intro i j hij
  have hne : slice b P i &&& slice b N j ≠ 0 := by simpa using hij
  obtain ⟨k, hk, hk'⟩ := slice_witness b P N i j hne
  have hbut : slice b P' i &&& slice b N' j ≠ 0 := by
    intro h
    have h' := congrArg (fun x : Nat => x.testBit (if b then k.val else 5 * k.val)) h
    simp only [Nat.testBit_and, slice_bit, bit_mono hp _ hk, bit_mono hn _ hk',
      Bool.and_self, Nat.zero_testBit] at h'
    contradiction
  simpa using hbut

set_option maxHeartbeats 100000 in
lemma axisCost_mono {q r : Nat} (h : q &&& r = q) : axisCost q ≤ axisCost r := by
  have h0 : r = 0 → q = 0 := by intro hr; simpa [hr, eq_comm] using h
  have h1 : canCover cap1 r = true → canCover cap1 q = true := canCover_of h
  have h2 : canCover cap2 r = true → canCover cap2 q = true := canCover_of h
  have h3 : canCover cap3 r = true → canCover cap3 q = true := canCover_of h
  unfold axisCost
  split_ifs <;> grind

lemma lower_mono {P P' N N' : Nat} (hp : P &&& P' = P) (hn : N &&& N' = N) :
    lower P N ≤ lower P' N' := by
  apply max_le_max le_rfl
  exact Nat.add_le_add (axisCost_mono (req_mono true hp hn)) (axisCost_mono (req_mono false hp hn))

def pruned (p : Nat) (ok : Nat → Nat → Bool) : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | n + 1 =>
    if p.testBit n then
      (pruned p ok n).flatMap fun (a, b) =>
        [(a ||| 2 ^ n, b), (a, b ||| 2 ^ n)].filter fun (c, d) => ok c d
    else pruned p ok n

lemma or_contains_left (a b : Nat) : a &&& (a ||| b) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> simp

lemma mem_pruned {p n a b : Nat} {ok : Nat → Nat → Bool}
    (hmon : ∀ a b c d, a &&& c = a → b &&& d = b → ok c d = true → ok a b = true)
    (hab : (a, b) ∈ cuts p n) (hok : ok a b = true) : (a, b) ∈ pruned p ok n := by
  induction n generalizing a b with
  | zero => simpa only [pruned, cuts] using hab
  | succ n ih =>
    by_cases hp : p.testBit n = true
    · simp only [cuts, hp, ite_true, List.mem_flatMap] at hab
      obtain ⟨⟨c, d⟩, hcd, hor⟩ := hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hor
      simp only [pruned, hp, ite_true, List.mem_flatMap]
      have hok' : ok c d = true := by
        rcases hor with h | h
        · cases h
          exact hmon _ _ _ _ (or_contains_left _ _) (Nat.and_self _) hok
        · cases h
          exact hmon _ _ _ _ (Nat.and_self _) (or_contains_left _ _) hok
      exact ⟨(c, d), ih hcd hok', List.mem_filter.mpr ⟨by simpa using hor, hok⟩⟩
    · simp only [cuts, pruned, ite_eq_right hp] at hab ⊢
      exact ih hab hok

def prunedL (p : Nat) (ok : Nat → Nat → Bool) : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | n + 1 =>
    if p.testBit n then
      (prunedL p ok n).flatMap fun (a, b) =>
        (if p % 2 ^ n = 0 then [(a ||| 2 ^ n, b)] else [(a ||| 2 ^ n, b), (a, b ||| 2 ^ n)]).filter
          fun (c, d) => ok c d
    else prunedL p ok n

lemma pruned_lt {p : Nat} {ok : Nat → Nat → Bool} (n : Nat) :
    ∀ {a b : Nat}, (a, b) ∈ pruned p ok n → a < 2 ^ n := by
  induction n with
  | zero =>
    intro a b h
    simp only [pruned, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rw [h.1]; decide
  | succ n ih =>
    intro a b h
    have h2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    by_cases hp : p.testBit n = true
    · simp only [pruned, hp, ite_true, List.mem_flatMap, List.mem_filter] at h
      obtain ⟨⟨c, d⟩, hcd, hor, _⟩ := h
      have hc := ih hcd
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hor
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Nat.or_lt_two_pow (by omega) h2
      · omega
    · simp only [pruned, hp, Bool.false_eq_true, ite_false] at h
      have := ih h
      omega

lemma mem_prunedL {p : Nat} {ok : Nat → Nat → Bool} (n : Nat) :
    ∀ {a b : Nat}, (a, b) ∈ pruned p ok n →
    (∀ i, i < n → p.testBit i = true → p % 2 ^ i = 0 → a.testBit i = true) →
    (a, b) ∈ prunedL p ok n := by
  induction n with
  | zero => intro a b h _; simpa only [pruned, prunedL] using h
  | succ n ih =>
    intro a b h hl
    by_cases hp : p.testBit n = true
    · simp only [pruned, hp, ite_true, List.mem_flatMap, List.mem_filter] at h
      obtain ⟨⟨c, d⟩, hcd, hor, hok⟩ := h
      have hc := pruned_lt n hcd
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hor
      have hl' : ∀ i, i < n → p.testBit i = true → p % 2 ^ i = 0 → c.testBit i = true := by
        intro i hi h1 h2
        have := hl i (by omega) h1 h2
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Nat.testBit_or, Nat.testBit_two_pow] at this
          simpa [show n ≠ i by omega] using this
        · exact this
      have hmem := ih hcd hl'
      simp only [prunedL, hp, ite_true, List.mem_flatMap, List.mem_filter]
      refine ⟨(c, d), hmem, ?_, hok⟩
      by_cases hz : p % 2 ^ n = 0
      · simp only [hz, ite_true, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rcases hor with e | ⟨rfl, rfl⟩
        · exact e
        · exfalso
          have := hl n (by omega) hp hz
          rw [Nat.testBit_lt_two_pow hc] at this
          exact Bool.false_ne_true this
      · simp only [hz, ite_false, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        exact hor
    · simp only [pruned, prunedL, hp, Bool.false_eq_true, ite_false] at h ⊢
      exact ih h (fun i hi h1 h2 => hl i (by omega) h1 h2)

lemma low_unique {p i j : Nat} (hi : p.testBit i = true) (hi0 : p % 2 ^ i = 0)
    (hj : p.testBit j = true) (hj0 : p % 2 ^ j = 0) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := congrArg (fun x => x.testBit i) hj0
    simp [Nat.testBit_mod_two_pow, h, hi] at this
  · exact h
  · have := congrArg (fun x => x.testBit j) hi0
    simp [Nat.testBit_mod_two_pow, h, hj] at this

lemma ix_surj (i : Nat) (h : i < 25) : ∃ x : Point, ix x = i :=
  ⟨(⟨i / 5, by omega⟩, ⟨i % 5, by omega⟩), by show 5 * (i / 5) + i % 5 = i; omega⟩

lemma op_comm (b : Bool) (x y : Wire) : op b x y = op b y x := by
  cases b
  · exact Set.union_comm x y
  · exact Set.inter_comm x y

def okCut (k P N : Nat) (b : Bool) (a c : Nat) : Bool :=
  if b then decide (lower P c + lower P a ≤ k) else decide (lower a N + lower c N ≤ k)

lemma okCut_mono (k P N : Nat) (b : Bool) (a c a' c' : Nat)
    (ha : a &&& a' = a) (hc : c &&& c' = c) :
    okCut k P N b a' c' = true → okCut k P N b a c = true := by
  cases b <;> simp only [okCut, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq]
  · have h₁ := lower_mono ha (Nat.and_self N)
    have h₂ := lower_mono hc (Nat.and_self N)
    omega
  · have h₁ := lower_mono (Nat.and_self P) ha
    have h₂ := lower_mono (Nat.and_self P) hc
    omega

lemma pairBits_at (f : Fin 5 → Fin 5 → Bool) (n : Nat) :
    (pairBits f).testBit n = true ↔ ∃ i j, ix (i, j) = n ∧ f i j = true := by
  rw [pairBits, bitmap_bit, List.mem_flatMap]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨j, hj, he⟩ := List.mem_map.mp h
    exact ⟨i, j, he, (List.mem_filter.mp hj).2⟩
  · rintro ⟨i, j, he, hj⟩
    exact ⟨i, List.mem_finRange _, List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, hj⟩, he⟩⟩

lemma pairBits_or (f g : Fin 5 → Fin 5 → Bool) :
    pairBits (fun i j => f i j || g i j) = pairBits f ||| pairBits g := by
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or, Bool.or_eq_true, pairBits_at]
  constructor
  · rintro ⟨i, j, h, hf | hg⟩
    · exact Or.inl ⟨i, j, h, hf⟩
    · exact Or.inr ⟨i, j, h, hg⟩
  · rintro (⟨i, j, h, hf⟩ | ⟨i, j, h, hg⟩)
    · exact ⟨i, j, h, Or.inl hf⟩
    · exact ⟨i, j, h, Or.inr hg⟩

lemma slice_or (b : Bool) (x y : Nat) (i : Fin 5) :
    slice b (x ||| y) i = slice b x i ||| slice b y i := by
  cases b <;> simp [slice, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

lemma req_or_left (b : Bool) (P Q N : Nat) :
    req b (P ||| Q) N = req b P N ||| req b Q N := by
  unfold req
  rw [← pairBits_or]
  congr
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [slice_or, Nat.and_or_distrib_right, Nat.or_eq_zero_iff]
  tauto

lemma req_or_right (b : Bool) (P N M : Nat) :
    req b P (N ||| M) = req b P N ||| req b P M := by
  unfold req
  rw [← pairBits_or]
  congr
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [slice_or, Nat.and_or_distrib_left, Nat.or_eq_zero_iff]
  tauto

abbrev CutState := Nat × Nat × Nat

def packSide (b : Bool) (P N s : Nat) : CutState :=
  if b then (s, req true P s, req false P s) else (s, req true s N, req false s N)

def addSide (x y : CutState) : CutState :=
  (x.1 ||| y.1, x.2.1 ||| y.2.1, x.2.2 ||| y.2.2)

def sideCost (x : CutState) : Nat := max 1 (axisCost x.2.1 + axisCost x.2.2)

lemma pack_zero (b : Bool) (P N : Nat) : packSide b P N 0 = (0, 0, 0) := by
  have hnil (l : List (Fin 5)) : l.flatMap (fun _ => ([] : List Nat)) = [] := by
    induction l <;> simp [*]
  cases b <;> simp [packSide, req, slice, pairBits, hnil, bitmap]

lemma pack_or (b : Bool) (P N a x : Nat) :
    addSide (packSide b P N a) (packSide b P N x) = packSide b P N (a ||| x) := by
  cases b <;> simp [packSide, addSide, req_or_left, req_or_right]

lemma packed_ok (b : Bool) (k P N a c : Nat) :
    (decide (sideCost (packSide b P N a) + sideCost (packSide b P N c) ≤ k)) =
      okCut k P N b a c := by
  cases b <;> simp [sideCost, packSide, okCut, lower, Nat.add_comm]

def packedCuts (k P N : Nat) (b : Bool) : Nat → List (CutState × CutState)
  | 0 => [((0, 0, 0), (0, 0, 0))]
  | n + 1 =>
    if (if b then N else P).testBit n then
      let z := packSide b P N (2 ^ n)
      (packedCuts k P N b n).flatMap fun (a, c) =>
        (if (if b then N else P) % 2 ^ n = 0 then [(addSide a z, c)] else
          [(addSide a z, c), (a, addSide c z)]).filter fun (x, y) =>
          decide (sideCost x + sideCost y ≤ k)
    else packedCuts k P N b n

lemma packedCuts_eq (k P N : Nat) (b : Bool) (n : Nat) :
    packedCuts k P N b n =
      (prunedL (if b then N else P) (okCut k P N b) n).map
        fun (a, c) => (packSide b P N a, packSide b P N c) := by
  induction n with
  | zero => simp [packedCuts, prunedL, pack_zero]
  | succ n ih =>
    by_cases h : (if b then N else P).testBit n = true
    · simp only [packedCuts, prunedL, h, ite_true, ih]
      rw [List.flatMap_map, List.map_flatMap]
      congr 1
      funext q
      obtain ⟨a, c⟩ := q
      let f := fun (p : Nat × Nat) => (packSide b P N p.1, packSide b P N p.2)
      have hpred : (fun (x : CutState × CutState) => decide (sideCost x.1 + sideCost x.2 ≤ k)) ∘ f =
          (fun x : Nat × Nat => okCut k P N b x.1 x.2) := by
        funext x
        exact packed_ok b k P N x.1 x.2
      by_cases hz : (if b then N else P) % 2 ^ n = 0
      · simp only [hz, ite_true]
        have hmap : [(addSide (packSide b P N a) (packSide b P N (2 ^ n)), packSide b P N c)] =
            [(a ||| 2 ^ n, c)].map f := by
          simp [f, pack_or]
        rw [hmap, List.filter_map, hpred]
      · simp only [hz, ite_false]
        have hmap : [(addSide (packSide b P N a) (packSide b P N (2 ^ n)), packSide b P N c),
            (packSide b P N a, addSide (packSide b P N c) (packSide b P N (2 ^ n)))] =
            [(a ||| 2 ^ n, c), (a, c ||| 2 ^ n)].map f := by
          simp [f, pack_or]
        rw [hmap, List.filter_map, hpred]
    · simp only [packedCuts, prunedL, h, Bool.false_eq_true, ite_false, ih]

def fastPruned (k P N : Nat) (b : Bool) : List (Nat × Nat) :=
  (packedCuts k P N b 25).map fun (a, c) => (a.1, c.1)

lemma fastPruned_eq (k P N : Nat) (b : Bool) :
    fastPruned k P N b = prunedL (if b then N else P) (okCut k P N b) 25 := by
  rw [fastPruned, packedCuts_eq, List.map_map]
  apply List.map_id''
  rintro ⟨a, c⟩
  cases b <;> rfl

inductive Fm : Nat → Wire → Prop where
  | leaf (w : Wire) : w ∈ free → Fm 1 w
  | join (i j : Nat) (u v : Wire) (b : Bool) : Fm i u → Fm j v → Fm (i + j) (op b u v)

lemma Fm_supp {k : Nat} {w : Wire} (h : Fm k w) :
    ∃ rs cs : List (Fin 32), rs.length + cs.length = k ∧ 0 < k ∧ supported rs cs w := by
  induction h with
  | leaf w hw =>
    rcases hw with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · obtain ⟨r, hr⟩ := axisMask s
      exact ⟨[r], [], rfl, by decide, fun p q h hp => (hr _).mp (h.1 r (by simp) ((hr _).mpr hp))⟩
    · obtain ⟨c, hc⟩ := axisMask s
      exact ⟨[], [c], rfl, by decide, fun p q h hp => (hc _).mp (h.2 c (by simp) ((hc _).mpr hp))⟩
  | join i j u v b _ _ iu iv =>
    obtain ⟨rs, cs, hlen, hi, hs⟩ := iu
    obtain ⟨rt, ct, hlen', hj, ht⟩ := iv
    refine ⟨rs ++ rt, cs ++ ct, by simp only [List.length_append]; omega, by omega, ?_⟩
    intro p q hp
    apply op_pres
    · exact hs p q ⟨fun r hr => hp.1 r (List.mem_append_left _ hr),
        fun c hc => hp.2 c (List.mem_append_left _ hc)⟩
    · exact ht p q ⟨fun r hr => hp.1 r (List.mem_append_right _ hr),
        fun c hc => hp.2 c (List.mem_append_right _ hc)⟩

lemma Fm_lower {k : Nat} {w : Wire} (h : Fm k w) {P N : Nat} (hf : fit w P N) : lower P N ≤ k := by
  obtain ⟨rs, cs, hn, hk, hs⟩ := Fm_supp h
  simpa only [hn] using lower_sound hs hf (by omega)

def NoF (k P N : Nat) : Prop := ∀ w, Fm k w → ¬ fit w P N

lemma fit_mono {w : Wire} {P N P' N' : Nat} (hf : fit w P' N') (hp : P &&& P' = P) (hn : N &&& N' = N) :
    fit w P N :=
  ⟨fun p h => hf.1 p (bit_mono hp _ h), fun p h => hf.2 p (bit_mono hn _ h)⟩

lemma NoF_mono {k P N P' N' : Nat} (h : NoF k P N) (hp : P &&& P' = P) (hn : N &&& N' = N) :
    NoF k P' N' := fun w hw hf => h w hw (fit_mono hf hp hn)

lemma NoF_low {k P N : Nat} (h : k < lower P N) : NoF k P N :=
  fun _ hw hf => absurd (Fm_lower hw hf) (by omega)

def CutOK (k X Y X' Y' : Nat) : Prop :=
  ∀ i j, i + j = k → lower X Y ≤ i → lower X' Y' ≤ j → NoF i X Y ∨ NoF j X' Y'

lemma cut_ok {k lo hi X Y X' Y' : Nat} (hlo : lower X Y = lo) (hhi : lower X' Y' = hi)
    (h : ∀ off, off < k + 1 - (lo + hi) → NoF (lo + off) X Y ∨ NoF (k - (lo + off)) X' Y') :
    CutOK k X Y X' Y' := by
  intro i j hij hi hj
  have e := h (i - lo) (by omega)
  rwa [show lo + (i - lo) = i by omega, show k - i = j by omega] at e

lemma noF_of_cuts (k P N : Nat) (hlo : ¬ lower P N ≤ 1)
    (hf : ∀ x ∈ fastPruned k P N false, CutOK k x.1 N x.2 N)
    (ht : ∀ x ∈ fastPruned k P N true, CutOK k P x.2 P x.1) : NoF k P N := by
  intro w hw hfit
  have key (b : Bool) (i j : Nat) (u v : Wire) (hu : Fm i u) (hv : Fm j v) (hk : i + j = k)
      (a c : Nat) (hab : (a, c) ∈ cuts (if b then N else P) 25)
      (hl : ∀ n, n < 25 → (if b then N else P).testBit n = true →
        (if b then N else P) % 2 ^ n = 0 → a.testBit n = true)
      (ha : fit u (if b then P else a) (if b then c else N))
      (hc : fit v (if b then P else c) (if b then a else N)) : False := by
    have hlow := Fm_lower hu ha
    have hhigh := Fm_lower hv hc
    have hok : okCut k P N b a c = true := by
      subst hk
      cases b <;> simp [okCut] at hlow hhigh ⊢ <;> omega
    have hm : (a, c) ∈ fastPruned k P N b := by
      rw [fastPruned_eq]
      exact mem_prunedL 25 (mem_pruned (okCut_mono _ _ _ _) hab hok) hl
    cases b
    · rcases hf (a, c) hm i j hk hlow hhigh with h | h
      · exact h u hu ha
      · exact h v hv hc
    · rcases ht (a, c) hm i j hk hlow hhigh with h | h
      · exact h u hu ha
      · exact h v hv hc

  have hfree : ∀ (p : Nat) (x y : Point), p.testBit (ix x) = true → p % 2 ^ (ix x) = 0 →
      p.testBit (ix y) = true → p % 2 ^ (ix y) = 0 → x = y :=
    fun p x y h1 h2 h3 h4 => ix_inj (low_unique h1 h2 h3 h4)
  have orC (i j : Nat) (u v : Wire) (hu : Fm i u) (hv : Fm j v) (hk : i + j = k)
      (hfit : fit (op false u v) P N)
      (hx : ∀ x : Point, P.testBit (ix x) = true → P % 2 ^ (ix x) = 0 → x ∈ u) : False := by
    obtain ⟨⟨a, c⟩, hab, h⟩ := wireCut P u
    apply key false i j u v hu hv hk a c hab
    · intro n hn h1 h2
      obtain ⟨x, rfl⟩ := ix_surj n hn
      exact (h x).1.mpr ⟨h1, hx x h1 h2⟩
    · exact ⟨fun x hx => ((h x).1.mp hx).2, fun x hx hu => hfit.2 x hx (Or.inl hu)⟩
    · refine ⟨fun x hx => ?_, fun x hx hv => hfit.2 x hx (Or.inr hv)⟩
      obtain ⟨hx, hn⟩ := (h x).2.mp hx
      exact (hfit.1 x hx : x ∈ u ∨ x ∈ v).resolve_left hn
  have andC (i j : Nat) (u v : Wire) (hu : Fm i u) (hv : Fm j v) (hk : i + j = k)
      (hfit : fit (op true u v) P N)
      (hx : ∀ x : Point, N.testBit (ix x) = true → N % 2 ^ (ix x) = 0 → x ∉ v) : False := by
    classical
    obtain ⟨⟨a, c⟩, hab, h⟩ := findCut N (fun n => ¬ ∃ y ∈ v, ix y = n) 25
    have hs : ∀ x : Point, (¬ ∃ y ∈ v, ix y = ix x) ↔ x ∉ v :=
      fun x => ⟨fun h hx => h ⟨x, hx, rfl⟩, fun h ⟨y, hy, e⟩ => h (ix_inj e ▸ hy)⟩
    apply key true i j u v hu hv hk a c hab
    · intro n hn h1 h2
      obtain ⟨x, rfl⟩ := ix_surj n hn
      exact (h (ix x)).1.mpr ⟨hn, h1, (hs x).mpr (hx x h1 h2)⟩
    · refine ⟨fun x hx => (hfit.1 x hx).1, fun x hx hu => ?_⟩
      obtain ⟨_, hn, hv⟩ := (h (ix x)).2.mp hx
      exact hfit.2 x hn ⟨hu, not_not.mp (mt (hs x).mpr hv)⟩
    · refine ⟨fun x hx => (hfit.1 x hx).2, fun x hx => ?_⟩
      obtain ⟨_, _, hv⟩ := (h (ix x)).1.mp hx
      exact (hs x).mp hv
  cases hw with
  | leaf w _ => exact hlo (Fm_lower (Fm.leaf w ‹_›) hfit)
  | join i j u v b hu hv =>
    cases b
    · by_cases hx : ∀ x : Point, P.testBit (ix x) = true → P % 2 ^ (ix x) = 0 → x ∈ u
      · exact orC i j u v hu hv rfl hfit hx
      · push_neg at hx
        obtain ⟨x0, h1, h2, h3⟩ := hx
        refine orC j i v u hv hu (Nat.add_comm j i) (by rw [op_comm]; exact hfit) (fun x hx1 hx2 => ?_)
        rw [hfree P x x0 hx1 hx2 h1 h2]
        exact (hfit.1 x0 h1 : x0 ∈ u ∨ x0 ∈ v).resolve_left h3
    · by_cases hx : ∀ x : Point, N.testBit (ix x) = true → N % 2 ^ (ix x) = 0 → x ∉ v
      · exact andC i j u v hu hv rfl hfit hx
      · push_neg at hx
        obtain ⟨x0, h1, h2, h3⟩ := hx
        refine andC j i v u hv hu (Nat.add_comm j i) (by rw [op_comm]; exact hfit) (fun x hx1 hx2 hxu => ?_)
        rw [hfree N x x0 hx1 hx2 h1 h2] at hxu
        exact hfit.2 x0 h1 ⟨hxu, h3⟩

theorem FmTr (z : Tr) (f : ∀ u ∈ leaves z, u ∈ free) : Fm (leaves z).length (tv z) := by
  induction z with
  | leaf a => exact Fm.leaf a (f a (by simp [leaves]))
  | node o a b ia ib =>
    have ha := ia (fun u hu => f u (List.mem_append_left _ hu))
    have hb := ib (fun u hu => f u (List.mem_append_right _ hu))
    have h := Fm.join _ _ _ _ o ha hb
    change Fm ((leaves a) ++ (leaves b)).length (if o then tv a ∩ tv b else tv a ∪ tv b)
    rw [List.length_append]
    exact h

theorem fit_of_cs {w : Tab} {P Q : Nat} (h1 : cs P ⊆ w) (h2 : ∀ q ∈ cs Q, q ∉ w) : fit w P Q :=
  ⟨fun p hp => h1 hp, fun p hp => h2 p hp⟩

theorem LB_lower (P Q : Nat) : LB P Q (lower P Q) :=
  fun z f h1 h2 => Fm_lower (FmTr z f) (fit_of_cs h1 h2)

theorem LB_of_NoF {P Q k : Nat} (h : ∀ n, n < k → lower P Q ≤ n → NoF n P Q) : LB P Q k := by
  intro z f h1 h2
  by_contra hc
  have hfit := fit_of_cs h1 h2
  exact h _ (by omega) (Fm_lower (FmTr z f) hfit) _ (FmTr z f) hfit

theorem LB_mono' {P Q P' Q' k : Nat} (h : LB P Q k) (hp : P &&& P' = P) (hq : Q &&& Q' = Q) :
    LB P' Q' k :=
  fun z f h1 h2 => h z f (fun p hp' => h1 (bit_mono hp _ hp')) (fun q hq' => h2 q (bit_mono hq _ hq'))

def lookF (fs : List (Nat × Nat × Nat)) (P Q : Nat) : Nat :=
  fs.foldl (fun acc x => if (x.1 &&& P == x.1 && x.2.1 &&& Q == x.2.1) then max acc x.2.2 else acc)
    (lower P Q)

theorem lookF_sound (fs : List (Nat × Nat × Nat)) (hfs : ∀ x ∈ fs, LB x.1 x.2.1 x.2.2) (P Q : Nat) :
    LB P Q (lookF fs P Q) := by
  unfold lookF
  suffices H : ∀ acc, LB P Q acc → LB P Q (fs.foldl (fun acc x =>
      if (x.1 &&& P == x.1 && x.2.1 &&& Q == x.2.1) then max acc x.2.2 else acc) acc) from
    H _ (LB_lower P Q)
  induction fs with
  | nil => exact fun acc h => h
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih (fun y hy => hfs y (List.mem_cons_of_mem _ hy))
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hx := LB_mono' (hfs x (by simp)) hc.1 hc.2
      intro z f h1 h2
      exact max_le (hacc z f h1 h2) (hx z f h1 h2)
    · exact hacc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk0Cf : fastPruned 6 735362 279388 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk0Ct : fastPruned 6 735362 279388 true =
    [] := by
  decide +kernel

lemma blk0 : NoF 6 735362 279388 := by
  refine noF_of_cuts 6 735362 279388 (by decide +kernel) ?_ ?_
  · rw [blk0Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk0Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk1Cf : fastPruned 8 25901219 5523292 false =
    [(735395, 25165824), (33, 25901186)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk1Ct : fastPruned 8 25901219 5523292 true =
    [(280412, 5242880), (4473692, 1049600)] := by
  decide +kernel

lemma blk1 : NoF 8 25901219 5523292 := by
  refine noF_of_cuts 8 25901219 5523292 (by decide +kernel) ?_ ?_
  · rw [blk1Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 735395) (Y := 5523292) (X' := 25165824) (Y' := 5523292) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 735395) (N' := 5523292) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 33) (Y := 5523292) (X' := 25901186) (Y' := 5523292) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25901186) (N' := 5523292) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk1Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 25901219) (Y := 5242880) (X' := 25901219) (Y' := 280412) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25901219) (N' := 280412) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25901219) (Y := 1049600) (X' := 25901219) (Y' := 4473692) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25901219) (N' := 4473692) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk2Cf : fastPruned 6 536739 264020 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk2Ct : fastPruned 6 536739 264020 true =
    [] := by
  decide +kernel

lemma blk2 : NoF 6 536739 264020 := by
  refine noF_of_cuts 6 536739 264020 (by decide +kernel) ?_ ?_
  · rw [blk2Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk2Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk3Cf : fastPruned 4 524449 1556 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk3Ct : fastPruned 4 524449 1556 true =
    [] := by
  decide +kernel

lemma blk3 : NoF 4 524449 1556 := by
  refine noF_of_cuts 4 524449 1556 (by decide +kernel) ?_ ?_
  · rw [blk3Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk3Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk4Cf : fastPruned 5 524451 263764 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk4Ct : fastPruned 5 524451 263764 true =
    [(1620, 262144)] := by
  decide +kernel

lemma blk4 : NoF 5 524451 263764 := by
  refine noF_of_cuts 5 524451 263764 (by decide +kernel) ?_ ?_
  · rw [blk4Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk4Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 524451) (Y := 262144) (X' := 524451) (Y' := 1620) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 524451) (N' := 1620) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk5Cf : fastPruned 7 733347 264020 false =
    [(733347, 0), (721059, 12288)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk5Ct : fastPruned 7 733347 264020 true =
    [(264020, 0)] := by
  decide +kernel

lemma blk5 : NoF 7 733347 264020 := by
  refine noF_of_cuts 7 733347 264020 (by decide +kernel) ?_ ?_
  · rw [blk5Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 733347) (Y := 264020) (X' := 0) (Y' := 264020) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 733347) (N' := 264020) blk2 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 721059) (Y := 264020) (X' := 12288) (Y' := 264020) (lo := 5) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 721059) (N' := 264020) blk4 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk5Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 733347) (Y := 0) (X' := 733347) (Y' := 264020) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 733347) (N' := 264020) blk2 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk6Cf : fastPruned 4 524449 1049108 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk6Ct : fastPruned 4 524449 1049108 true =
    [] := by
  decide +kernel

lemma blk6 : NoF 4 524449 1049108 := by
  refine noF_of_cuts 4 524449 1049108 (by decide +kernel) ?_ ?_
  · rw [blk6Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk6Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk7Cf : fastPruned 5 524451 1311316 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk7Ct : fastPruned 5 524451 1311316 true =
    [(1049172, 262144)] := by
  decide +kernel

lemma blk7 : NoF 5 524451 1311316 := by
  refine noF_of_cuts 5 524451 1311316 (by decide +kernel) ?_ ?_
  · rw [blk7Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk7Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 524451) (Y := 262144) (X' := 524451) (Y' := 1049172) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 524451) (N' := 1049172) blk6 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk8Cf : fastPruned 7 25690275 1311316 false =
    [(524451, 25165824)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk8Ct : fastPruned 7 25690275 1311316 true =
    [] := by
  decide +kernel

lemma blk8 : NoF 7 25690275 1311316 := by
  refine noF_of_cuts 7 25690275 1311316 (by decide +kernel) ?_ ?_
  · rw [blk8Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 524451) (Y := 1311316) (X' := 25165824) (Y' := 1311316) (lo := 5) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl blk7
          | _ + 1, h => absurd h (by omega))
  · rw [blk8Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk9Cf : fastPruned 4 25690114 1310744 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk9Ct : fastPruned 4 25690114 1310744 true =
    [] := by
  decide +kernel

lemma blk9 : NoF 4 25690114 1310744 := by
  refine noF_of_cuts 4 25690114 1310744 (by decide +kernel) ?_ ?_
  · rw [blk9Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk9Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk10Cf : fastPruned 5 25698306 1327192 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk10Ct : fastPruned 5 25698306 1327192 true =
    [(1327128, 64)] := by
  decide +kernel

lemma blk10 : NoF 5 25698306 1327192 := by
  refine noF_of_cuts 5 25698306 1327192 (by decide +kernel) ?_ ?_
  · rw [blk10Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk10Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25698306) (Y := 64) (X' := 25698306) (Y' := 1327128) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25698306) (N' := 1327128) blk9 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk11Cf : fastPruned 7 25698339 1327192 false =
    [(33, 25698306)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk11Ct : fastPruned 7 25698339 1327192 true =
    [] := by
  decide +kernel

lemma blk11 : NoF 7 25698339 1327192 := by
  refine noF_of_cuts 7 25698339 1327192 (by decide +kernel) ?_ ?_
  · rw [blk11Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 33) (Y := 1327192) (X' := 25698306) (Y' := 1327192) (lo := 2) (hi := 5)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr blk10
          | _ + 1, h => absurd h (by omega))
  · rw [blk11Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk12Cf : fastPruned 6 25829506 4473432 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk12Ct : fastPruned 6 25829506 4473432 true =
    [] := by
  decide +kernel

lemma blk12 : NoF 6 25829506 4473432 := by
  refine noF_of_cuts 6 25829506 4473432 (by decide +kernel) ?_ ?_
  · rw [blk12Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk12Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk13Cf : fastPruned 4 25690114 4456472 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk13Ct : fastPruned 4 25690114 4456472 true =
    [] := by
  decide +kernel

lemma blk13 : NoF 4 25690114 4456472 := by
  refine noF_of_cuts 4 25690114 4456472 (by decide +kernel) ?_ ?_
  · rw [blk13Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk13Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk14Cf : fastPruned 5 25698306 4472920 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk14Ct : fastPruned 5 25698306 4472920 true =
    [(4472856, 64)] := by
  decide +kernel

lemma blk14 : NoF 5 25698306 4472920 := by
  refine noF_of_cuts 5 25698306 4472920 (by decide +kernel) ?_ ?_
  · rw [blk14Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk14Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25698306) (Y := 64) (X' := 25698306) (Y' := 4472856) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25698306) (N' := 4472856) blk13 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk15Cf : fastPruned 7 25897090 4473432 false =
    [(25897090, 0), (25765890, 131200)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk15Ct : fastPruned 7 25897090 4473432 true =
    [(4473432, 0)] := by
  decide +kernel

lemma blk15 : NoF 7 25897090 4473432 := by
  refine noF_of_cuts 7 25897090 4473432 (by decide +kernel) ?_ ?_
  · rw [blk15Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 25897090) (Y := 4473432) (X' := 0) (Y' := 4473432) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25897090) (N' := 4473432) blk12 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25765890) (Y := 4473432) (X' := 131200) (Y' := 4473432) (lo := 5) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25765890) (N' := 4473432) blk14 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk15Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25897090) (Y := 0) (X' := 25897090) (Y' := 4473432) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25897090) (N' := 4473432) blk12 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk16Cf : fastPruned 9 25901219 5523292 false =
    [(25901219, 0), (735395, 25165824), (25886883, 14336), (721059, 25180160), (25765923, 135296), (135329, 25765890), (33, 25901186)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk16Ct : fastPruned 9 25901219 5523292 true =
    [(5523292, 0), (280412, 5242880), (4473692, 1049600), (5505884, 17408), (4194308, 1328984)] := by
  decide +kernel

lemma blk16 : NoF 9 25901219 5523292 := by
  refine noF_of_cuts 9 25901219 5523292 (by decide +kernel) ?_ ?_
  · rw [blk16Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut_ok (X := 25901219) (Y := 5523292) (X' := 0) (Y' := 5523292) (lo := 8) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl blk1
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 735395) (Y := 5523292) (X' := 25165824) (Y' := 5523292) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 735395) (N' := 5523292) blk0 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 735395) (N' := 5523292) blk5 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 25886883) (Y := 5523292) (X' := 14336) (Y' := 5523292) (lo := 7) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25886883) (N' := 5523292) blk8 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 721059) (Y := 5523292) (X' := 25180160) (Y' := 5523292) (lo := 5) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 721059) (N' := 5523292) blk4 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25765923) (Y := 5523292) (X' := 135296) (Y' := 5523292) (lo := 7) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25765923) (N' := 5523292) blk11 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 135329) (Y := 5523292) (X' := 25765890) (Y' := 5523292) (lo := 4) (hi := 5)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25765890) (N' := 5523292) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 33) (Y := 5523292) (X' := 25901186) (Y' := 5523292) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25901186) (N' := 5523292) blk15 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 25901186) (N' := 5523292) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
  · rw [blk16Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact cut_ok (X := 25901219) (Y := 0) (X' := 25901219) (Y' := 5523292) (lo := 1) (hi := 8)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr blk1
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25901219) (Y := 5242880) (X' := 25901219) (Y' := 280412) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25901219) (N' := 280412) blk5 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 25901219) (N' := 280412) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 25901219) (Y := 1049600) (X' := 25901219) (Y' := 4473692) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25901219) (N' := 4473692) blk15 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 25901219) (N' := 4473692) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 25901219) (Y := 17408) (X' := 25901219) (Y' := 5505884) (lo := 2) (hi := 7)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25901219) (N' := 5505884) blk8 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25901219) (Y := 1328984) (X' := 25901219) (Y' := 4194308) (lo := 7) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25901219) (N' := 1328984) blk11 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk17Cf : fastPruned 4 8392864 5243968 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk17Ct : fastPruned 4 8392864 5243968 true =
    [] := by
  decide +kernel

lemma blk17 : NoF 4 8392864 5243968 := by
  refine noF_of_cuts 4 8392864 5243968 (by decide +kernel) ?_ ?_
  · rw [blk17Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk17Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk18Cf : fastPruned 4 25174048 1328128 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk18Ct : fastPruned 4 25174048 1328128 true =
    [] := by
  decide +kernel

lemma blk18 : NoF 4 25174048 1328128 := by
  refine noF_of_cuts 4 25174048 1328128 (by decide +kernel) ?_ ?_
  · rw [blk18Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk18Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk19Cf : fastPruned 4 528416 4474368 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk19Ct : fastPruned 4 528416 4474368 true =
    [] := by
  decide +kernel

lemma blk19 : NoF 4 528416 4474368 := by
  refine noF_of_cuts 4 528416 4474368 (by decide +kernel) ?_ ?_
  · rw [blk19Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk19Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk20Cf : fastPruned 4 10489858 4194380 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk20Ct : fastPruned 4 10489858 4194380 true =
    [] := by
  decide +kernel

lemma blk20 : NoF 4 10489858 4194380 := by
  refine noF_of_cuts 4 10489858 4194380 (by decide +kernel) ?_ ?_
  · rw [blk20Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk20Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk21Cf : fastPruned 4 17338368 1328128 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk21Ct : fastPruned 4 17338368 1328128 true =
    [] := by
  decide +kernel

lemma blk21 : NoF 4 17338368 1328128 := by
  refine noF_of_cuts 4 17338368 1328128 (by decide +kernel) ?_ ?_
  · rw [blk21Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk21Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

theorem fitT : fit {p | table 28031139 p = true} 28031139 5523292 := by
  have h : ∀ i j : Fin 5, Nat.testBit 5523292 (5*i.val+j.val) = true → Nat.testBit 28031139 (5*i.val+j.val) = false := by
    decide
  refine ⟨fun _ hp => hp, fun p hp hm => ?_⟩
  have h2 := h p.1 p.2 hp
  change Nat.testBit 28031139 (5*p.1.val+p.2.val) = true at hm
  rw [h2] at hm
  exact Bool.false_ne_true hm

theorem lowT : lower 28031139 5523292 = 8 := by decide +kernel

theorem keyT : ∀ n, 8 ≤ n → n ≤ 9 → NoF n 28031139 5523292 := by
  intro n h1 h2
  interval_cases n
  · exact (NoF_mono (P' := 28031139) (N' := 5523292) blk1 (by decide +kernel) (by decide +kernel))
  · exact (NoF_mono (P' := 28031139) (N' := 5523292) blk16 (by decide +kernel) (by decide +kernel))

theorem lbFact0 : LB 28031139 5523292 10 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 28031139 5523292 = 8 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 28031139) (N' := 5523292) blk1 (by decide +kernel) (by decide +kernel))
  · exact (NoF_mono (P' := 28031139) (N' := 5523292) blk16 (by decide +kernel) (by decide +kernel))

theorem lbFact1 : LB 27998338 5523292 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 27998338 5523292 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 27998338) (N' := 5523292) blk0 (by decide +kernel) (by decide +kernel))

theorem lbFact2 : LB 768163 5523292 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 768163 5523292 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 768163) (N' := 5523292) blk0 (by decide +kernel) (by decide +kernel))

theorem lbFact3 : LB 28031139 280412 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 28031139 280412 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 28031139) (N' := 280412) blk0 (by decide +kernel) (by decide +kernel))

theorem lbFact4 : LB 28031139 4473692 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 28031139 4473692 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 28031139) (N' := 4473692) blk0 (by decide +kernel) (by decide +kernel))

theorem lbFact5 : LB 9089185 5260372 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 9089185 5260372 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 9089185) (N' := 5260372) blk17 (by decide +kernel) (by decide +kernel))

theorem lbFact6 : LB 27277474 5522452 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 27277474 5522452 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 27277474) (N' := 5522452) blk18 (by decide +kernel) (by decide +kernel))

theorem lbFact7 : LB 757923 5523272 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 757923 5523272 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 757923) (N' := 5523272) blk19 (by decide +kernel) (by decide +kernel))

theorem lbFact8 : LB 27867139 5505868 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 27867139 5505868 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 27867139) (N' := 5505868) blk20 (by decide +kernel) (by decide +kernel))

theorem lbFact9 : LB 27867138 5506892 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 27867138 5506892 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 27867138) (N' := 5506892) blk20 (by decide +kernel) (by decide +kernel))

theorem lbFact10 : LB 17535139 1328968 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 17535139 1328968 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 17535139) (N' := 1328968) blk21 (by decide +kernel) (by decide +kernel))

def factsF : List (Nat × Nat × Nat) := [(28031139, 5523292, 10), (27998338, 5523292, 7), (768163, 5523292, 7), (28031139, 280412, 7), (28031139, 4473692, 7), (9089185, 5260372, 5), (27277474, 5522452, 5), (757923, 5523272, 5), (27867139, 5505868, 5), (27867138, 5506892, 5), (17535139, 1328968, 5)]

theorem factsF_ok : ∀ x ∈ factsF, LB x.1 x.2.1 x.2.2 := by
  intro x hx
  simp only [factsF, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lbFact0
  · exact lbFact1
  · exact lbFact2
  · exact lbFact3
  · exact lbFact4
  · exact lbFact5
  · exact lbFact6
  · exact lbFact7
  · exact lbFact8
  · exact lbFact9
  · exact lbFact10

end F9

theorem formula9 (z : Tr) (v : tv z = {p | table 28031139 p = true})
    (f : ∀ u ∈ leaves z, u ∈ free) (sz : (leaves z).length ≤ 9) : False := by
  have hF := F9.FmTr z f
  have hfit : F9.fit (tv z) 28031139 5523292 := by rw [v]; exact F9.fitT
  have hlo := F9.Fm_lower hF hfit
  rw [F9.lowT] at hlo
  exact F9.keyT _ hlo sz _ hF hfit

def sepBy (Lm : List (Bool × M)) (p q : Cell) : Bool :=
  Lm.any fun x => bit x.2 (if x.1 then p.2 else p.1) && !bit x.2 (if x.1 then q.2 else q.1)
def allCells : List Cell := (List.finRange 5).flatMap fun i => (List.finRange 5).map fun j => (i,j)
def cellsMask (f : Cell → Bool) : Nat :=
  (List.finRange 25).foldl
    (fun acc b => if f (Fin.ofNat 5 (b.val / 5), Fin.ofNat 5 b.val) then acc ||| 2 ^ b.val else acc) 0

def unsepP (Lm : List (Bool × M)) : Nat := cellsMask fun p =>
  table 28031139 p && allCells.any fun q => !table 28031139 q && !sepBy Lm p q
def unsepQ (Lm : List (Bool × M)) : Nat := cellsMask fun q =>
  !table 28031139 q && allCells.any fun p => table 28031139 p && !sepBy Lm p q

theorem shd_fold_testBit (g : Fin 25 → Bool) (n : Nat) : ∀ (l : List (Fin 25)) (a : Nat),
    (l.foldl (fun acc b => if g b then acc ||| 2 ^ b.val else acc) a).testBit n =
      (a.testBit n || l.any fun b => g b && decide (b.val = n)) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hb : g b = true
    · rw [if_pos hb, Nat.testBit_or, Nat.testBit_two_pow]
      simp only [List.any_cons, hb, Bool.true_and, Bool.or_assoc]
    · rw [if_neg hb]
      simp only [List.any_cons]
      simp [Bool.eq_false_iff.mpr hb]

theorem shd_cell : ∀ p : Cell,
    (Fin.ofNat 5 ((5*p.1.val+p.2.val)/5), Fin.ofNat 5 (5*p.1.val+p.2.val)) = p := by
  decide +kernel

theorem shd_cellsMask (f : Cell → Bool) (p : Cell) :
    (cellsMask f).testBit (5*p.1.val+p.2.val) = f p := by
  unfold cellsMask
  refine (shd_fold_testBit (fun b => f (Fin.ofNat 5 (b.val/5), Fin.ofNat 5 b.val)) _
    (List.finRange 25) 0).trans ?_
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, e⟩
    rw [e, shd_cell] at hb
    exact hb
  · intro hp
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    refine ⟨⟨5*p.1.val+p.2.val, by omega⟩, ?_, rfl⟩
    show f (Fin.ofNat 5 ((5*p.1.val+p.2.val)/5), Fin.ofNat 5 (5*p.1.val+p.2.val)) = true
    rw [shd_cell]
    exact hp

theorem shared_rect (t s : Tr) (H : Tab) (L : List Tab) (Lm : List (Bool × M))
    (v : tv t = {p | table 28031139 p = true}) (vs : tv s = H)
    (perm : (leaves t).Perm (H :: H :: L)) (hLm : ∀ u ∈ L, ∃ x ∈ Lm, u = den x.1 x.2)
    (fs : ∀ u ∈ leaves s, u ∈ free) {k : Nat} (hk : LB (unsepP Lm) (unsepQ Lm) k) :
    k ≤ (leaves s).length := by
  have key : ∀ p q : Cell, table 28031139 p = true → table 28031139 q = false →
      sepBy Lm p q = false → p ∈ H ∧ q ∉ H := by
    intro p q hp hq hs
    have hL : ∀ u ∈ L, p ∈ u → q ∈ u := by
      intro u hu hpu
      obtain ⟨x, hx, rfl⟩ := hLm u hu
      have h1 : (bit x.2 (if x.1 then p.2 else p.1) && !bit x.2 (if x.1 then q.2 else q.1)) = false := by
        cases hh : (bit x.2 (if x.1 then p.2 else p.1) && !bit x.2 (if x.1 then q.2 else q.1))
        · rfl
        · have h2 : sepBy Lm p q = true := List.any_eq_true.mpr ⟨x, hx, hh⟩
          rw [hs] at h2
          exact Bool.noConfusion h2
      change bit x.2 (if x.1 then p.2 else p.1) = true at hpu
      change bit x.2 (if x.1 then q.2 else q.1) = true
      rw [hpu] at h1
      simpa using h1
    have hall : (p ∈ H → q ∈ H) → False := by
      intro hH
      have hq' : q ∈ tv t := by
        apply leaf_mono t p q _ (by rw [v]; exact hp)
        intro u hu hpu
        have hu' := perm.subset hu
        simp only [List.mem_cons] at hu'
        rcases hu' with e | e | hu'
        · rw [e] at hpu ⊢; exact hH hpu
        · rw [e] at hpu ⊢; exact hH hpu
        · exact hL u hu' hpu
      rw [v] at hq'
      have : table 28031139 q = true := hq'
      rw [hq] at this
      exact Bool.noConfusion this
    exact ⟨by by_contra h; exact hall (fun h' => absurd h' h), fun h => hall (fun _ => h)⟩
  apply hk s fs
  · intro p hp
    change (unsepP Lm).testBit (5*p.1.val+p.2.val) = true at hp
    rw [unsepP, shd_cellsMask] at hp
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨hp1, q, _, hq1, hq2⟩ := hp
    rw [vs]
    exact (key p q hp1 hq1 hq2).1
  · intro q hq
    change (unsepQ Lm).testBit (5*q.1.val+q.2.val) = true at hq
    rw [unsepQ, shd_cellsMask] at hq
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hq
    obtain ⟨hq1, p, _, hp1, hp2⟩ := hq
    rw [vs]
    exact (key p q hp1 hq1 hp2).2

theorem shared_family (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 28031139 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) :
    ∃ r ∈ rows, ∃ c ∈ cols, (L ++ leaves s).length = 8 ∧
      covers (L ++ leaves s).toFinset r.toFinset c.toFinset := by
  classical
  obtain ⟨A,B,hc,h⟩ := get_families (L ++ leaves s).toFinset
    (fun u hu => f u (List.mem_toFinset.mp hu))
  have hs : separates (L ++ leaves s).toFinset {p | table 28031139 p = true} :=
    fun p q hpq => sepB v vs perm p q (fun u hu => hpq u (List.mem_toFinset.mpr hu))
  have ar : hits A (clauses 28031139 false) := forces_hits h hs false
  have ac : hits B (clauses 28031139 true) := forces_hits h hs true
  have aa := min_four ar sr fr
  have bb := min_four ac sc fc
  have pc : (L ++ leaves s).toFinset.card ≤ (L ++ leaves s).length := List.toFinset_card_le _
  obtain ⟨r,hr,er,_⟩ := pick_small ar sr fr (by omega)
  obtain ⟨c,hc',ec,_⟩ := pick_small ac sc fc (by omega)
  refine ⟨r, hr, c, hc', by omega, ?_⟩
  rw [er, ec]
  exact h

def selM (l : List M) (w : Nat) : List M := (l.zipIdx.filter fun x => w.testBit x.2).map Prod.fst
def tagL (lr lc : List M) : List (Bool × M) := lr.map (fun m => (false,m)) ++ lc.map (fun m => (true,m))

def subsR : List (List M) := [[],[3],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[26],[3,26],[12,26],[3,12,26],[21,26],[3,21,26],[12,21,26],[3,12,21,26],[22],[3,22],[12,22],[3,12,22],[25],[3,25],[12,25],[3,12,25],[22,25],[3,22,25],[12,22,25],[3,12,22,25],[13],[3,13],[20],[3,20],[13,20],[3,13,20],[13,26],[3,13,26],[20,26],[3,20,26],[13,20,26],[3,13,20,26],[13,22],[3,13,22],[24],[3,24],[13,24],[3,13,24],[22,24],[3,22,24],[13,22,24],[3,13,22,24],[14],[3,14],[14,20],[3,14,20],[14,25],[3,14,25],[20,25],[3,20,25],[14,20,25],[3,14,20,25],[14,21],[3,14,21],[14,24],[3,14,24],[21,24],[3,21,24],[14,21,24],[3,14,21,24],[4],[9],[4,9],[10],[4,10],[9,10],[4,9,10],[16],[4,16],[9,16],[4,9,16],[10,16],[4,10,16],[9,10,16],[4,9,10,16],[5],[5,10],[17],[5,17],[10,17],[5,10,17],[28],[5,28],[10,28],[5,10,28],[17,28],[5,17,28],[10,17,28],[5,10,17,28],[19],[5,19],[10,19],[5,10,19],[19,28],[5,19,28],[10,19,28],[5,10,19,28],[5,20],[10,20],[5,10,20],[5,25],[10,25],[5,10,25],[5,20,25],[10,20,25],[5,10,20,25],[5,22],[10,22],[5,10,22],[5,22,25],[10,22,25],[5,10,22,25],[11],[5,11],[18],[5,18],[11,18],[5,11,18],[11,28],[5,11,28],[18,28],[5,18,28],[11,18,28],[5,11,18,28],[11,22],[5,11,22],[5,24],[11,24],[5,11,24],[5,22,24],[11,22,24],[5,11,22,24],[5,14],[14,18],[5,14,18],[5,14,25],[18,25],[5,18,25],[14,18,25],[5,14,18,25],[14,19],[5,14,19],[5,14,24],[19,24],[5,19,24],[14,19,24],[5,14,19,24],[6],[6,9],[6,18],[9,18],[6,9,18],[6,28],[9,28],[6,9,28],[6,18,28],[9,18,28],[6,9,18,28],[6,19],[9,19],[6,9,19],[6,19,28],[9,19,28],[6,9,19,28],[6,20],[9,20],[6,9,20],[6,26],[9,26],[6,9,26],[6,20,26],[9,20,26],[6,9,20,26],[6,21],[9,21],[6,9,21],[6,21,26],[9,21,26],[6,9,21,26],[6,11],[6,17],[11,17],[6,11,17],[6,11,28],[6,17,28],[11,17,28],[6,11,17,28],[11,21],[6,11,21],[6,24],[6,11,24],[6,21,24],[11,21,24],[6,11,21,24],[6,13],[13,17],[6,13,17],[6,13,26],[17,26],[6,17,26],[13,17,26],[6,13,17,26],[13,19],[6,13,19],[6,13,24],[6,19,24],[13,19,24],[6,13,19,24],[7],[7,9],[7,18],[7,9,18],[7,28],[7,9,28],[7,18,28],[7,9,18,28],[7,20],[7,9,20],[7,26],[7,9,26],[7,20,26],[7,9,20,26],[7,10],[7,17],[7,10,17],[7,10,28],[7,17,28],[7,10,17,28],[7,10,20],[7,25],[7,10,25],[7,20,25],[7,10,20,25],[7,12],[12,17],[7,12,17],[7,12,26],[7,17,26],[12,17,26],[7,12,17,26],[12,18],[7,12,18],[7,12,25],[7,18,25],[12,18,25],[7,12,18,25],[9,14],[9,14,18],[9,14,20],[18,20],[9,18,20],[14,18,20],[9,14,18,20],[9,14,21],[18,21],[9,18,21],[14,18,21],[9,14,18,21],[9,14,19],[19,20],[9,19,20],[14,19,20],[9,14,19,20],[14,26],[9,14,26],[14,20,26],[9,14,20,26],[27],[9,27],[14,27],[9,14,27],[20,27],[9,20,27],[14,20,27],[9,14,20,27],[14,21,26],[9,14,21,26],[15],[9,15],[15,20],[9,15,20],[15,26],[9,15,26],[15,20,26],[9,15,20,26],[10,13],[10,13,17],[10,13,20],[17,20],[10,17,20],[13,17,20],[10,13,17,20],[10,13,22],[17,22],[10,17,22],[13,17,22],[10,13,17,22],[10,13,19],[10,19,20],[13,19,20],[10,13,19,20],[13,25],[10,13,25],[13,20,25],[10,13,20,25],[10,27],[13,27],[10,13,27],[10,20,27],[13,20,27],[10,13,20,27],[13,22,25],[10,13,22,25],[10,15],[10,15,20],[15,25],[10,15,25],[15,20,25],[10,15,20,25],[11,12],[11,12,17],[11,12,22],[11,17,22],[12,17,22],[11,12,17,22],[11,12,18],[11,12,21],[11,18,21],[12,18,21],[11,12,18,21],[11,26],[11,12,26],[11,21,26],[11,12,21,26],[11,25],[11,12,25],[11,22,25],[11,12,22,25],[11,13],[11,20],[11,13,20],[11,13,26],[11,20,26],[11,13,20,26],[11,13,22],[11,13,24],[11,13,22,24],[11,14],[11,14,20],[11,14,25],[11,20,25],[11,14,20,25],[11,14,21],[11,14,24],[11,14,21,24],[13,14],[13,14,20],[13,14,27],[13,14,20,27],[25,26],[15,25,26],[20,25,26],[15,20,25,26]]
def subsC : List (List M) := [[],[1],[4],[1,4],[10],[1,10],[4,10],[1,4,10],[18],[1,18],[4,18],[1,4,18],[10,18],[1,10,18],[4,10,18],[1,4,10,18],[3],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[26],[3,26],[12,26],[3,12,26],[21,26],[3,21,26],[12,21,26],[3,12,21,26],[22],[3,22],[12,22],[3,12,22],[25],[3,25],[12,25],[3,12,25],[22,25],[3,22,25],[12,22,25],[3,12,22,25],[13],[3,13],[20],[3,20],[13,20],[3,13,20],[13,26],[3,13,26],[20,26],[3,20,26],[13,20,26],[3,13,20,26],[13,22],[3,13,22],[24],[3,24],[13,24],[3,13,24],[22,24],[3,22,24],[13,22,24],[3,13,22,24],[22,26],[3,22,26],[13,22,26],[3,13,22,26],[14],[3,14],[14,20],[3,14,20],[14,25],[3,14,25],[20,25],[3,20,25],[14,20,25],[3,14,20,25],[14,21],[3,14,21],[14,24],[3,14,24],[21,24],[3,21,24],[14,21,24],[3,14,21,24],[14,26],[3,14,26],[14,21,26],[3,14,21,26],[5],[9],[5,9],[5,14],[9,14],[5,9,14],[5,18],[9,18],[5,9,18],[14,18],[5,14,18],[9,14,18],[5,9,14,18],[5,10],[17],[5,17],[10,17],[5,10,17],[5,22],[10,22],[5,10,22],[17,22],[5,17,22],[10,17,22],[5,10,17,22],[19],[5,19],[10,19],[5,10,19],[5,20],[10,20],[5,10,20],[19,20],[5,19,20],[10,19,20],[5,10,19,20],[19,22],[5,19,22],[10,19,22],[5,10,19,22],[28],[5,28],[10,28],[5,10,28],[19,28],[5,19,28],[10,19,28],[5,10,19,28],[30],[5,30],[10,30],[5,10,30],[19,30],[5,19,30],[10,19,30],[5,10,19,30],[5,25],[10,25],[5,10,25],[5,22,25],[10,22,25],[5,10,22,25],[27],[5,27],[10,27],[5,10,27],[22,27],[5,22,27],[10,22,27],[5,10,22,27],[11],[5,11],[5,12],[11,12],[5,11,12],[11,18],[5,11,18],[12,18],[5,12,18],[11,12,18],[5,11,12,18],[11,14],[5,11,14],[11,14,18],[5,11,14,18],[11,28],[5,11,28],[18,28],[5,18,28],[11,18,28],[5,11,18,28],[11,30],[5,11,30],[18,30],[5,18,30],[11,18,30],[5,11,18,30],[11,19],[5,11,19],[11,19,30],[5,11,19,30],[11,22],[5,11,22],[5,24],[11,24],[5,11,24],[5,22,24],[11,22,24],[5,11,22,24],[5,26],[11,26],[5,11,26],[5,22,26],[11,22,26],[5,11,22,26],[5,14,25],[18,25],[5,18,25],[14,18,25],[5,14,18,25],[14,27],[5,14,27],[18,27],[5,18,27],[14,18,27],[5,14,18,27],[14,19],[5,14,19],[5,14,24],[19,24],[5,19,24],[14,19,24],[5,14,19,24],[5,14,26],[19,26],[5,19,26],[14,19,26],[5,14,19,26],[14,22],[5,14,22],[14,22,27],[5,14,22,27],[6],[6,9],[6,19],[9,19],[6,9,19],[6,28],[9,28],[6,9,28],[6,19,28],[9,19,28],[6,9,19,28],[6,21],[9,21],[6,9,21],[6,26],[9,26],[6,9,26],[6,21,26],[9,21,26],[6,9,21,26],[6,11],[6,17],[11,17],[6,11,17],[6,11,28],[17,28],[6,17,28],[11,17,28],[6,11,17,28],[11,21],[6,11,21],[6,24],[6,11,24],[6,21,24],[11,21,24],[6,11,21,24],[6,11,26],[11,21,26],[6,11,21,26],[6,13],[13,17],[6,13,17],[6,13,26],[17,26],[6,17,26],[13,17,26],[6,13,17,26],[13,19],[6,13,19],[6,13,24],[6,19,24],[13,19,24],[6,13,19,24],[6,19,26],[13,19,26],[6,13,19,26],[7],[7,9],[7,12],[9,12],[7,9,12],[7,18],[7,9,18],[7,12,18],[9,12,18],[7,9,12,18],[7,28],[7,9,28],[7,18,28],[9,18,28],[7,9,18,28],[7,20],[9,20],[7,9,20],[7,26],[7,9,26],[7,20,26],[9,20,26],[7,9,20,26],[7,10],[7,17],[7,10,17],[7,10,20],[17,20],[7,17,20],[10,17,20],[7,10,17,20],[7,10,28],[7,17,28],[10,17,28],[7,10,17,28],[7,25],[7,10,25],[7,20,25],[10,20,25],[7,10,20,25],[12,17],[7,12,17],[7,12,26],[7,17,26],[12,17,26],[7,12,17,26],[7,12,25],[7,18,25],[12,18,25],[7,12,18,25],[9,14,21],[18,21],[9,18,21],[14,18,21],[9,14,18,21],[9,14,19],[9,14,20],[9,19,20],[14,19,20],[9,14,19,20],[10,13],[10,13,17],[10,13,22],[13,17,22],[10,13,17,22],[10,13,19],[10,13,20],[13,19,20],[10,13,19,20],[13,19,22],[10,13,19,22],[11,12,17],[11,12,22],[11,17,22],[12,17,22],[11,12,17,22],[11,12,21],[11,18,21],[12,18,21],[11,12,18,21],[11,14,21],[11,14,18,21]]

def TN : Nat := 22918986828514851266401764984824991110310744830552020164265083588773829500961937393512599528985869113922881320452359041251115451589361305682596393753081936043849592437764423193949562488668
def TNt : Nat := 103309048155224384568323164469387407054940500092432223888888564526643014372696074606778434837084015106047334233169782337542536000139579243958439558373802072636701656332894208

def sepTab : List Nat := [0, 42535256567947529710887724961006354400, 1809197905797283844036531739866805978853514827091431423473436474520683675648, 1809196234280540665616007836713870273230070907792318391275790266954508401664, 76884238530097225597769506508225479210782747821041815973848088770353453951582478064241545369525843959861045362688, 76884167431638011006349864912827659370450272853710514270726999780954964476211725357948288135033548883322550060000, 76881963379402358672340975455495244321951035139092430615393296020862434115250677371222994503385524915096434769920, 76881892280943144080921333860097424481618558500244385733851683128311008934213945489062676706984695906030757838848, 3174293818961596561207495504023225570613694913834411567253379807891020372535091681392817545836320815113072320484051589687246964856262638637401835044864, 3174290794767598314585522674000251804330079008375156918808097263058866761682181630840213547279162421349904515096571213932871239973702923512139834490848, 3174197044753652669304364943288065049537985939138262817004338373262104825243724489354646405367561487916172150799448729490495124363495796023146577920000, 3174194020559654422682392113265091283254370033679008168559055828429951214390814437130525663631982570249851409706302374560252338919027546965357395737600, 3171197044307392020307317560498088896265562207776205053243007608278187810351442933835270631408129685789889927272190413931441859299082345842765639712768, 3171194020113393773685344730475115129981946231218491190206305421850636379658200408315335331147850203037323632409296750214204929652319447916004137501664, 3171100270099448128404186999762928375189850957929361436068537642596542028169434831209352821736879034103631931772402238214580036516701747709225088319488, 3171097245905449881782214169739954608906234981371647573031835456168990597476192304017900778298179027447912701203842595321476046308030315849936404480000, 4351078417311628918336394156080265640708229383666823835639728326531349649858503479659937690062705838473293974958645568150225865758524862922822550310951457909606604768032634512814060339200, 4350949782325159986217596332158430303956102015466271970929140307955546801384006554205993567736318175329510581197375541673709968467593347036261639075171236425742087811170443106776247173088, 4346962097744623090534863790581534864640153601249164164900911732105658498674601865133725775618300617872225374598061206467019380813480613800029692336333631486195021466575926582901487960064, 4346833462758154158416065966659699527888026233048612300190323713529855650200104939679781653291912954728441980836791178318986740344128574010315845394887430826463443947805201244336493165568, 4219356191167442428687422460120880806529804346301714371997597304909232811975983915381854240997402749882987346163649859631974203919492536344302727900582118131769291515243268293462589440000, 4219227556180973496568624636199045469777676978101162507287009286333429963501486918829450904079595445143806132562047358188127004925439931468343327189388608685043569794177894085925274616800, 4215239871600436600885892094622150030461728563884054701258780710483541660792080025704947459627568998229188510912424587361021049771956962732152044110778976188247725924172804844264722792448, 4215111236613967668767094270700314693709601195683502836548192691907738812317583029152544122709761693490007297310822084245657107599483833953039707693919487565654943641198896704200226340864, 135967180697661249569299885379950947001824761039467678516816968906881799325262275251100705655409830565413877188341419779729911431034499763253470831454910198785256382050756502110022402048, 135838545711192317450502061458115610249694368644917567184256120308105184567149444337901934883739622589476872574161342750610015582944590113524754208151777703977067012917962245849202327520, 131850861130655421767769519881220170933652204413864115874869813746030127065651686028740040961963175335429729534580668152555002173194391703693637193380708751530401164353769483421509222400, 131722226144186489648971695959384834181521812019314004542308965147253512307538855115541270190292967359492724920400589451918363146683958150811984864411597080855151233312441294633507519488, 4244954553474759920328189420566112820302949020153673974508003759628287017725766384713516981965035854049206998914215882889519189962955091197801257641916600901292202555253528261310808064, 4116319567005827801530365498730776068172556625603562641947155160851672259612864373055531618875186282714382544401663886438321638751956452070595158925496143231898069219276470500989076448, 128634986468932118797823921835336752130392394550111332560848598776614758112902011657985363089849571334824454512553667967940729631522542280141804382399633536454695244510990287503360000, 0, 0, 106293638021321755687324396231076704501252318438820037817325397894385001145509147332395541699983079372288702474160980027617332119639630751810261988723949272030, 3447735227385086887953241724767495582372319339434475348539577702669415212665011829891419347706071750016461819819550816010375762875535059414502102376061771865787465728, 3328847904958513861142515709094374745778198046140048120798983882655783757332449272715195271239402448735733768904424246514288992230716242592599926972212210587480781724, 107708397431552785051372553555116843133908085339591502811471865585838000113607217658026011824978241176631238254163689427994687945037661089585396772997733968982487014517506048, 103719197526680551800252447828226703884166000963861644533426665689654552902522162508063078235684512912892147193048638395685177108811549428695996876492617613099081426587708250, 99730000593993675156039272919409802669403422697981345666140437821133460260818009388188817049575076059586307784649301677513345551923300422650801743566125455113664233629286400, 95740800570234013184708119060037960422144270651425692841349571364318375710703604520662180774909938933636215459726827441374791058630390499610465385528081885118708643443532568, 3078672749676232938873652876423152088696365633588257768292698343533416695186836673005739280158735214294076891878818050998430852566617649585162940625524211636118455686990570312433664, 2944817412733788028487919830463940822243447977264845002732838464355340669220938798311771715529485317482088319976985659561053247503506629249422485772316691786954488037652276412373718, 2810962075791345614737885200507745882206656272197324237961760476856737799077682043760184316068041353913999653953306523252029028569886479173699699736698563854440160646496354566144000, 2677106738848900585464723434337486483272035618356843801576106050932995212480146830036867033875088771730602219840472868007228219677731801771160982732554582472348978885608058410128020, 2543251477701251489904590971102871054890975876889870416321483057722782649987203321897420881286309714087524701645225084109061686635029768468029766005977955506181179086590962825166848, 2409396136769606674646518380385532739792231646428142198327263648181067907800040910720503781692980718834475470462601648477260760559933750926150032931250899521149045291858357046037074, 2275540795837963880474486014767296259452501283498691872061048611239327449595806170447444982346591186884934640603033070386452292606140194566442982647497863790791994115502100403191808, 2141685454906318946328984703838909811872054055519895983241034654951946146777006420241178165189559506260476547209408370947228162702000519957764987421834346272832646209219492368106000, 67371597019085334889301831761007647816839240847417898663901588694307393625855285938789552795096889100458281133469012521260465314662128734568594413134254102411573129539655462732461391216640, 62880157217812979230015042976990074993459908276910790137882651910120818466069716227185001127774476160962299993326196272636426397391721546751963242938191917239966748587856554145035141462478, 58388717416540623570729799729354536365267918808305465420527497793161096826759558658794671125788498547539312216300276791968847433752844472049384177069826496427008960336582624127935110447104, 53897277615268267911442892057908243330840453756095359377440890183179974921307428315552780429116368044340645704748598332343544709059233455189095940075502160318941046457569603990506604736908, 49405837813995956133353630220318036735981706483857365427192229320511752591942818733556829445270838610192742266790347809799185519662735440223169066456674691374579664442919887757773897728000, 44914398012723596484866936563960919154475325267523682762857840101965647068518532800687741294998890706617662685586872280384102407969007240421540690121334284683437147622954833776035768904010, 40422958211451236836381312894327644864241795495979700183573124489868875986070787171319425571541513208249106527108788963827081662545881145545555340268704615735571561528957118558600941273088, 35931518410178877187894500350541807071687281797943020002171064445528223716979940606812998391919847740971341574496451223410734743428949116700269897135102058107967511781777953026860556493064, 31440079545893848212121894189147198037513295911746878874362960726135699839917258060182517871342676990843422502511839603474870349263310857276512773787604858458856509125572106185322222583808, 26948639610766155610390195019290285616901375132634789628700181677587993183616842344862766112158314420952035403048055911318456915243009903874700287823470487960090648257995286270878123497670, 22457199675638463008659090286499025583647814141200316744472967174712101888794095093330337541266657335400701785918159876921708260132383047210121750497060828589230056141828165314714408058880, 17965759740510770406927272229213392951987760880385229981742517300369848486827118746373246752732577201806629315045513973764031018688878264764652197734664307154002662347037233850268053016708, 13474319805383089772794812126610630263821172625953455031180909789621961523505159817316329805980569602140558451039808027182369501205323636655261272315761242478833916357590948324012724322304, 8982879870255393181863208084414173085082203201014791647202678306714724503566027880732041563846672068170072910515365054234911872761701671268451580212348650460531919621847983015256746166338, 4491439935127696590931722929625177389787101906641660901045902308701783765605692568221627271483615097673170911933305183948721435866825794430466758901674742954763529662957076858758234112000, 0]
def sepTabT : List Nat := [0, 128634986468932118797823921835336752130392394550111332560848598776614758112902011657985363089849571334824454512553667967940729631522542280141804382399633536454695244510990287503360000, 4116319567005827801530365498730776068172556625603562641947155160851672259612864373055531618875186282714382544401663886438321638751956452070595158925496143231898069219276470500989076448, 4244954553474759920328189420566112820302949020153673974508003759628287017725766384713516981965035854049206998914215882889519189962955091197801257641916600901292202555253528261310808064, 131722226144186489648971695959384834181521812019314004542308965147253512307538855115541270190292967359492724920400589451918363146683958150811984864411597080855151233312441294633507519488, 131850861130655421767769519881220170933652204413864115874869813746030127065651686028740040961963175335429729534580668152555002173194391703693637193380708751530401164353769483421509222400, 135838545711192317450502061458115610249694368644917567184256120308105184567149444337901934883739622589476872574161342750610015582944590113524754208151777703977067012917962245849202327520, 135967180697661249569299885379950947001824761039467678516816968906881799325262275251100705655409830565413877188341419779729911431034499763253470831454910198785256382050756502110022402048, 4215111236613967668767094270700314693709601195683502836548192691907738812317583029152544122709761693490007297310822084245657107599483833953039707693919487565654943641198896704200226340864, 4215239871600436600885892094622150030461728563884054701258780710483541660792080025704947459627568998229188510912424587361021049771956962732152044110778976188247725924172804844264722792448, 4219227556180973496568624636199045469777676978101162507287009286333429963501486918829450904079595445143806132562047358188127004925439931468343327189388608685043569794177894085925274616800, 4219356191167442428687422460120880806529804346301714371997597304909232811975983915381854240997402749882987346163649859631974203919492536344302727900582118131769291515243268293462589440000, 4346833462758154158416065966659699527888026233048612300190323713529855650200104939679781653291912954728441980836791178318986740344128574010315845394887430826463443947805201244336493165568, 4346962097744623090534863790581534864640153601249164164900911732105658498674601865133725775618300617872225374598061206467019380813480613800029692336333631486195021466575926582901487960064, 4350949782325159986217596332158430303956102015466271970929140307955546801384006554205993567736318175329510581197375541673709968467593347036261639075171236425742087811170443106776247173088, 4351078417311628918336394156080265640708229383666823835639728326531349649858503479659937690062705838473293974958645568150225865758524862922822550310951457909606604768032634512814060339200, 3171097245905449881782214169739954608906234981371647573031835456168990597476192304017900778298179027447912701203842595321476046308030315849936404480000, 3171100270099448128404186999762928375189850957929361436068537642596542028169434831209352821736879034103631931772402238214580036516701747709225088319488, 3171194020113393773685344730475115129981946231218491190206305421850636379658200408315335331147850203037323632409296750214204929652319447916004137501664, 3171197044307392020307317560498088896265562207776205053243007608278187810351442933835270631408129685789889927272190413931441859299082345842765639712768, 3174194020559654422682392113265091283254370033679008168559055828429951214390814437130525663631982570249851409706302374560252338919027546965357395737600, 3174197044753652669304364943288065049537985939138262817004338373262104825243724489354646405367561487916172150799448729490495124363495796023146577920000, 3174290794767598314585522674000251804330079008375156918808097263058866761682181630840213547279162421349904515096571213932871239973702923512139834490848, 3174293818961596561207495504023225570613694913834411567253379807891020372535091681392817545836320815113072320484051589687246964856262638637401835044864, 76881892280943144080921333860097424481618558500244385733851683128311008934213945489062676706984695906030757838848, 76881963379402358672340975455495244321951035139092430615393296020862434115250677371222994503385524915096434769920, 76884167431638011006349864912827659370450272853710514270726999780954964476211725357948288135033548883322550060000, 76884238530097225597769506508225479210782747821041815973848088770353453951582478064241545369525843959861045362688, 1809196234280540665616007836713870273230070907792318391275790266954508401664, 1809197905797283844036531739866805978853514827091431423473436474520683675648, 42535256567947529710887724961006354400, 0, 0, 4491439935127696590931722929625177389787101906641660901045902308701783765605692568221627271483615097673170911933305183948721435866825794430466758901674742954763529662957076858758234112000, 8982879870255393181863208084414173085082203201014791647202678306714724503566027880732041563846672068170072910515365054234911872761701671268451580212348650460531919621847983015256746166338, 13474319805383089772794812126610630263821172625953455031180909789621961523505159817316329805980569602140558451039808027182369501205323636655261272315761242478833916357590948324012724322304, 17965759740510770406927272229213392951987760880385229981742517300369848486827118746373246752732577201806629315045513973764031018688878264764652197734664307154002662347037233850268053016708, 22457199675638463008659090286499025583647814141200316744472967174712101888794095093330337541266657335400701785918159876921708260132383047210121750497060828589230056141828165314714408058880, 26948639610766155610390195019290285616901375132634789628700181677587993183616842344862766112158314420952035403048055911318456915243009903874700287823470487960090648257995286270878123497670, 31440079545893848212121894189147198037513295911746878874362960726135699839917258060182517871342676990843422502511839603474870349263310857276512773787604858458856509125572106185322222583808, 35931518410178877187894500350541807071687281797943020002171064445528223716979940606812998391919847740971341574496451223410734743428949116700269897135102058107967511781777953026860556493064, 40422958211451236836381312894327644864241795495979700183573124489868875986070787171319425571541513208249106527108788963827081662545881145545555340268704615735571561528957118558600941273088, 44914398012723596484866936563960919154475325267523682762857840101965647068518532800687741294998890706617662685586872280384102407969007240421540690121334284683437147622954833776035768904010, 49405837813995956133353630220318036735981706483857365427192229320511752591942818733556829445270838610192742266790347809799185519662735440223169066456674691374579664442919887757773897728000, 53897277615268267911442892057908243330840453756095359377440890183179974921307428315552780429116368044340645704748598332343544709059233455189095940075502160318941046457569603990506604736908, 58388717416540623570729799729354536365267918808305465420527497793161096826759558658794671125788498547539312216300276791968847433752844472049384177069826496427008960336582624127935110447104, 62880157217812979230015042976990074993459908276910790137882651910120818466069716227185001127774476160962299993326196272636426397391721546751963242938191917239966748587856554145035141462478, 67371597019085334889301831761007647816839240847417898663901588694307393625855285938789552795096889100458281133469012521260465314662128734568594413134254102411573129539655462732461391216640, 2141685454906318946328984703838909811872054055519895983241034654951946146777006420241178165189559506260476547209408370947228162702000519957764987421834346272832646209219492368106000, 2275540795837963880474486014767296259452501283498691872061048611239327449595806170447444982346591186884934640603033070386452292606140194566442982647497863790791994115502100403191808, 2409396136769606674646518380385532739792231646428142198327263648181067907800040910720503781692980718834475470462601648477260760559933750926150032931250899521149045291858357046037074, 2543251477701251489904590971102871054890975876889870416321483057722782649987203321897420881286309714087524701645225084109061686635029768468029766005977955506181179086590962825166848, 2677106738848900585464723434337486483272035618356843801576106050932995212480146830036867033875088771730602219840472868007228219677731801771160982732554582472348978885608058410128020, 2810962075791345614737885200507745882206656272197324237961760476856737799077682043760184316068041353913999653953306523252029028569886479173699699736698563854440160646496354566144000, 2944817412733788028487919830463940822243447977264845002732838464355340669220938798311771715529485317482088319976985659561053247503506629249422485772316691786954488037652276412373718, 3078672749676232938873652876423152088696365633588257768292698343533416695186836673005739280158735214294076891878818050998430852566617649585162940625524211636118455686990570312433664, 95740800570234013184708119060037960422144270651425692841349571364318375710703604520662180774909938933636215459726827441374791058630390499610465385528081885118708643443532568, 99730000593993675156039272919409802669403422697981345666140437821133460260818009388188817049575076059586307784649301677513345551923300422650801743566125455113664233629286400, 103719197526680551800252447828226703884166000963861644533426665689654552902522162508063078235684512912892147193048638395685177108811549428695996876492617613099081426587708250, 107708397431552785051372553555116843133908085339591502811471865585838000113607217658026011824978241176631238254163689427994687945037661089585396772997733968982487014517506048, 3328847904958513861142515709094374745778198046140048120798983882655783757332449272715195271239402448735733768904424246514288992230716242592599926972212210587480781724, 3447735227385086887953241724767495582372319339434475348539577702669415212665011829891419347706071750016461819819550816010375762875535059414502102376061771865787465728, 106293638021321755687324396231076704501252318438820037817325397894385001145509147332395541699983079372288702474160980027617332119639630751810261988723949272030, 0]

def rowsT : List Nat := [0, 1, 5, 7, 11, 12, 13, 15, 16, 17, 19, 21, 23, 24]
def rowsN : List Nat := [2, 3, 4, 6, 8, 9, 10, 14, 18, 20, 22]

def factsS : List (Nat × Nat × Nat) := [(8916992, 4472832, 6), (16777250, 1048656, 5), (4128, 4195392, 4), (532480, 278528, 4), (8519680, 4456448, 4), (16781312, 4210688, 4), (139265, 263172, 5), (16777217, 1048592, 4), (130, 4194376, 4), (25698339, 1327192, 7), (8392705, 4195336, 5), (524320, 263680, 4), (16785536, 16640, 4), (16781344, 4195840, 6), (8388640, 1048832, 4), (524418, 262740, 5), (8454144, 4456512, 4), (528386, 16388, 4), (8912897, 1310736, 5), (8388738, 4194376, 5), (16779296, 1065024, 5), (25821315, 5505620, 7), (8226, 1096, 5), (8425472, 4457472, 6), (16781313, 4195328, 4), (8394912, 4195392, 5), (768163, 5523292, 7), (16785440, 1536, 4), (4128, 4195840, 4), (130, 4194384, 4), (28031139, 5523292, 10), (8912928, 1310720, 4), (16781313, 4195344, 5), (532480, 263680, 4), (28031139, 280412, 7), (16777345, 1049092, 5), (8392705, 4195328, 4), (524289, 1310736, 4), (532482, 278616, 5), (532512, 263680, 5), (16779264, 4210752, 4), (16779392, 4210752, 5), (8916992, 4456448, 4), (16781344, 1536, 4), (139296, 263168, 4), (8913024, 4456960, 5), (8320, 16644, 4), (528545, 1540, 5), (524416, 4456960, 4), (16785409, 1064968, 5), (16777248, 1049088, 4), (25178114, 4210696, 5), (532608, 279300, 5), (8519681, 1310724, 5), (8978466, 4456528, 5), (139394, 278604, 5), (73760, 263168, 4), (40962, 1032, 4), (27998338, 5523292, 7), (16781344, 5260352, 5), (8532000, 4457472, 5), (757923, 5523272, 5), (16781313, 5260296, 5), (27867138, 5506892, 5), (16783490, 16452, 5), (528385, 279572, 5), (204930, 262212, 5), (8980608, 1327168, 5), (16781314, 4210772, 5), (8978466, 263248, 5), (8912896, 4472832, 4), (8425472, 263168, 4), (16785410, 16392, 4), (25702401, 5522456, 7), (16781347, 5260884, 7), (8532003, 4457548, 7), (25833504, 5522944, 7), (25802880, 5522496, 7), (28031139, 4473692, 7), (9089185, 5260372, 5), (27277474, 5522452, 5), (16789505, 5244424, 5), (27867139, 5505868, 5), (17535139, 1328968, 5), (8388642, 1048648, 5), (16910337, 5521412, 5), (16785409, 1066256, 5), (2273280, 4457472, 5)]

def cidx (p : Cell) : Nat := 5*p.1.val+p.2.val
def sepAt (tab : List Nat) (ax : Bool) (m : M) : Nat := tab.getD ((if ax then 32 else 0) + m.val) 0
def SL (tab : List Nat) (ax : Bool) (l : List M) : Nat := l.foldl (fun acc m => acc ||| sepAt tab ax m) 0

def orS (x s : Nat) : Nat := Nat.lor x (Nat.shiftRight x s)

def fold25 (U : Nat) : Nat := orS (orS (orS (orS (orS U 1) 2) 4) 8) 9

def spread (P : Nat) : Nat :=
  (List.range 25).foldl (fun acc i => if P.testBit i then acc ||| 2 ^ (25 * i) else acc) 0

def factsW : List (Nat × Nat × Nat) := factsS.map fun f => (spread f.1, spread f.2.1, f.2.2)
def fastCore (n W V : Nat) : Bool :=
  factsW.any fun f => Nat.ble 9 (f.2.2 + n) && Nat.beq (Nat.land f.1 W) f.1 && Nat.beq (Nat.land f.2.1 V) f.2.1
def fastOK (lr lc : List M) : Bool :=
  fastCore (lr.length + lc.length) (fold25 (TN ^^^ (TN &&& (SL sepTab false lr ||| SL sepTab true lc))))
    (fold25 (TNt ^^^ (TNt &&& (SL sepTabT false lr ||| SL sepTabT true lc))))

def kPrj : List Cell → (Cell → Bool) → Nat
  | [], _ => 0
  | p :: wl, f => (if f p then 1 else 0) + 2 * kPrj wl f
def kAgree (wl : List Cell) (x : Nat) (S : Tab) : Prop :=
  ∀ k, k < wl.length → (x.testBit k = true ↔ wl.getD k (0, 0) ∈ S)

def kAcc : List Nat → Nat → Nat
  | [], b => b
  | v :: vs, b => if b.testBit v then kAcc vs b else kAcc vs (b ||| 2 ^ v)
def kBits (b : Nat) : List Nat := (List.range (b.log2 + 1)).filter fun v => b.testBit v

def kNext (Xs : List Nat) : List (List Nat) → List Nat
  | [] => Xs
  | a :: l => kBits (kAcc (((List.range (l.length + 1)).filter fun i => decide (i ≤ l.length - i)).flatMap fun i =>
      ((a :: l).getD i []).flatMap fun x => ((a :: l).getD (l.length - i) []).flatMap fun y =>
        [x &&& y, x ||| y]) 0)
def kLvls (Xs : List Nat) : Nat → List (List Nat)
  | 0 => []
  | n + 1 => kLvls Xs n ++ [kNext Xs (kLvls Xs n)]
def kReach (Xs : List Nat) (n : Nat) : List Nat := kNext Xs (kLvls Xs (n - 1))
def kMem (e : Bool × M) (p : Cell) : Bool := bit e.2 (if e.1 then p.2 else p.1)
def kFit (x P Q : Nat) : Bool := x &&& P == P && x &&& Q == 0

theorem kAcc_ok : ∀ (vs : List Nat) (b : Nat), (∀ v ∈ vs, (kAcc vs b).testBit v = true) ∧
    (∀ w, b.testBit w = true → (kAcc vs b).testBit w = true) := by
  intro vs
  induction vs with
  | nil => intro b; exact ⟨fun v hv => absurd hv List.not_mem_nil, fun w hw => hw⟩
  | cons v vs ih =>
    intro b
    by_cases hv : b.testBit v = true
    · have e : kAcc (v :: vs) b = kAcc vs b := by simp only [kAcc, hv, ite_true]
      rw [e]
      obtain ⟨i1, i2⟩ := ih b
      refine ⟨fun w hw => ?_, i2⟩
      rcases List.mem_cons.mp hw with e2 | hw
      · rw [e2]; exact i2 v hv
      · exact i1 w hw
    · have e : kAcc (v :: vs) b = kAcc vs (b ||| 2 ^ v) := by
        simp only [kAcc, hv, ite_false, Bool.false_eq_true]
      rw [e]
      obtain ⟨i1, i2⟩ := ih (b ||| 2 ^ v)
      have hb : ∀ w, b.testBit w = true → (b ||| 2 ^ v).testBit w = true := by
        intro w hw; simp [Nat.testBit_or, hw]
      have hv' : (b ||| 2 ^ v).testBit v = true := by simp [Nat.testBit_or, Nat.testBit_two_pow]
      refine ⟨fun w hw => ?_, fun w hw => i2 w (hb w hw)⟩
      rcases List.mem_cons.mp hw with e2 | hw
      · rw [e2]; exact i2 v hv'
      · exact i1 w hw

theorem kBits_mem (b v : Nat) (h : b.testBit v = true) : v ∈ kBits b := by
  unfold kBits
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, h⟩
  by_contra hc
  have h1 : b < 2 ^ v := lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_eq_false_of_lt h1] at h
  exact Bool.noConfusion h

theorem kLvls_len (Xs : List Nat) : ∀ n, (kLvls Xs n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [kLvls, ih]

theorem kLvls_get (Xs : List Nat) : ∀ n i, i < n → (kLvls Xs n).getD i [] = kReach Xs (i + 1) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [kLvls]
    by_cases h : i < n
    · rw [List.getD_append _ _ _ _ (by rw [kLvls_len]; exact h)]
      exact ih i h
    · have e : i = n := by omega
      subst e
      rw [List.getD_append_right _ _ _ _ (by rw [kLvls_len])]
      simp [kLvls_len, kReach]

theorem kReach_one (Xs : List Nat) : kReach Xs 1 = Xs := rfl

theorem kReach_op (Xs : List Nat) (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (x y : Nat)
    (hx : x ∈ kReach Xs a) (hy : y ∈ kReach Xs b) :
    x &&& y ∈ kReach Xs (a + b) ∧ x ||| y ∈ kReach Xs (a + b) := by
  have hlen := kLvls_len Xs (a + b - 1)
  have hga := kLvls_get Xs (a + b - 1) (a - 1) (by omega)
  have hgb := kLvls_get Xs (a + b - 1) (b - 1) (by omega)
  rw [show a - 1 + 1 = a by omega] at hga
  rw [show b - 1 + 1 = b by omega] at hgb
  unfold kReach
  generalize kLvls Xs (a + b - 1) = pv at hlen hga hgb
  cases pv with
  | nil => simp at hlen; omega
  | cons c l =>
    simp only [List.length_cons] at hlen
    have mem : ∀ i, i ≤ l.length → i ≤ l.length - i → ∀ x' ∈ (c :: l).getD i [],
        ∀ y' ∈ (c :: l).getD (l.length - i) [], x' &&& y' ∈ kNext Xs (c :: l) ∧ x' ||| y' ∈ kNext Xs (c :: l) := by
      intro i hi1 hi2 x' hx' y' hy'
      let cands : List Nat := ((List.range (l.length + 1)).filter fun i => decide (i ≤ l.length - i)).flatMap fun i =>
          ((c :: l).getD i []).flatMap fun x => ((c :: l).getD (l.length - i) []).flatMap fun y =>
            [x &&& y, x ||| y]
      have m1 : ∀ v, (v = x' &&& y' ∨ v = x' ||| y') → v ∈ cands := by
        intro v hv
        refine List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hi2]⟩,
          List.mem_flatMap.mpr ⟨x', hx', List.mem_flatMap.mpr ⟨y', hy', ?_⟩⟩⟩
        rcases hv with hv | hv <;> rw [hv] <;> simp
      have d := (kAcc_ok cands 0).1
      exact ⟨kBits_mem _ _ (d _ (m1 _ (Or.inl rfl))), kBits_mem _ _ (d _ (m1 _ (Or.inr rfl)))⟩
    by_cases hab : a ≤ b
    · have e2 : l.length - (a - 1) = b - 1 := by omega
      have hy' : y ∈ (c :: l).getD (l.length - (a - 1)) [] := by rw [e2, hgb]; exact hy
      have hx' : x ∈ (c :: l).getD (a - 1) [] := by rw [hga]; exact hx
      exact mem (a - 1) (by omega) (by omega) x hx' y hy'
    · have e2 : l.length - (b - 1) = a - 1 := by omega
      have hx' : x ∈ (c :: l).getD (l.length - (b - 1)) [] := by rw [e2, hga]; exact hx
      have hy' : y ∈ (c :: l).getD (b - 1) [] := by rw [hgb]; exact hy
      have r := mem (b - 1) (by omega) (by omega) y hy' x hx'
      rw [Nat.land_comm, Nat.lor_comm] at r
      exact r

theorem k_leaves_pos (z : Tr) : 1 ≤ (leaves z).length := by
  induction z with
  | leaf a => simp [leaves]
  | node op a b ia ib =>
    change 1 ≤ (leaves a ++ leaves b).length
    simp only [List.length_append]
    omega

theorem kTree (wl : List Cell) (Xs : List Nat) : ∀ (z : Tr), (∀ u ∈ leaves z, ∃ x ∈ Xs, kAgree wl x u) →
    ∃ y ∈ kReach Xs (leaves z).length, kAgree wl y (tv z) := by
  intro z
  induction z with
  | leaf a =>
    intro h
    obtain ⟨x, hx, ag⟩ := h a (by simp [leaves])
    exact ⟨x, hx, ag⟩
  | node op a b ia ib =>
    intro h
    obtain ⟨xa, hxa, aga⟩ := ia (fun u hu => h u (List.mem_append_left _ hu))
    obtain ⟨xb, hxb, agb⟩ := ib (fun u hu => h u (List.mem_append_right _ hu))
    have ka := k_leaves_pos a
    have kb := k_leaves_pos b
    have r := kReach_op Xs _ _ ka kb xa xb hxa hxb
    have el : (leaves (Tr.node op a b)).length = (leaves a).length + (leaves b).length := by
      change (leaves a ++ leaves b).length = _
      exact List.length_append
    rw [el]
    cases op
    · refine ⟨xa ||| xb, r.2, ?_⟩
      intro k hk
      change _ ↔ _ ∈ tv a ∪ tv b
      rw [Nat.testBit_or, Bool.or_eq_true, Set.mem_union, aga k hk, agb k hk]
    · refine ⟨xa &&& xb, r.1, ?_⟩
      intro k hk
      change _ ↔ _ ∈ tv a ∩ tv b
      rw [Nat.testBit_and, Bool.and_eq_true, Set.mem_inter_iff, aga k hk, agb k hk]

theorem kPrj_bit (f : Cell → Bool) : ∀ (wl : List Cell) (k : Nat),
    (kPrj wl f).testBit k = (decide (k < wl.length) && f (wl.getD k (0, 0))) := by
  intro wl
  induction wl with
  | nil => intro k; simp [kPrj]
  | cons p wl ih =>
    intro k
    cases k with
    | zero =>
      simp only [kPrj, Nat.testBit_zero, List.length_cons, List.getD_cons_zero]
      cases f p <;> simp
    | succ k =>
      rw [Nat.testBit_succ, kPrj, List.length_cons, List.getD_cons_succ]
      have : ((if f p = true then 1 else 0) + 2 * kPrj wl f) / 2 = kPrj wl f := by
        split <;> omega
      rw [this, ih k]
      simp

theorem kAgree_den (wl : List Cell) (e : Bool × M) : kAgree wl (kPrj wl (kMem e)) (den e.1 e.2) := by
  intro k hk
  rw [kPrj_bit, decide_eq_true hk, Bool.true_and]
  rfl

theorem kFit_of (wl : List Cell) (x : Nat) (S : Tab) (ag : kAgree wl x S) (fP fQ : Cell → Bool)
    (hP : ∀ p, fP p = true → p ∈ S) (hQ : ∀ p, fQ p = true → p ∉ S) :
    kFit x (kPrj wl fP) (kPrj wl fQ) = true := by
  unfold kFit
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, kPrj_bit]
    cases hk : decide (k < wl.length)
    · simp
    · cases hf : fP (wl.getD k (0, 0))
      · simp
      · have := (ag k (of_decide_eq_true hk)).mpr (hP _ hf)
        simp [this]
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, kPrj_bit, Nat.zero_testBit]
    cases hk : decide (k < wl.length)
    · simp
    · cases hf : fQ (wl.getD k (0, 0))
      · simp
      · have h1 := hQ _ hf
        have h2 : x.testBit k = false := by
          cases hx : x.testBit k
          · rfl
          · exact absurd ((ag k (of_decide_eq_true hk)).mp hx) h1
        simp [h2]

def kCert : List (List M × List M × Nat × Nat × List (List M × List M × List Cell)) := [
  ([3, 25], [3, 14], 25868448, 5505372, [([3, 12, 22, 25], [3, 14, 20, 25], [(4, 0), (4, 3)]), ([3, 12, 22, 25], [3, 14, 21, 24], [(1, 3), (4, 3)]), ([3, 12, 22, 25], [3, 14, 21, 26], [(1, 3), (4, 3)]), ([3, 14, 20, 25], [3, 14, 20, 25], [(4, 0), (4, 3)]), ([3, 14, 20, 25], [3, 14, 21, 24], [(1, 0), (1, 1), (2, 3), (2, 4), (4, 0), (4, 1), (4, 2), (4, 4)]), ([3, 14, 20, 25], [3, 14, 21, 26], [(1, 0), (1, 1), (2, 3), (2, 4), (3, 1), (4, 0), (4, 2), (4, 4)])]),
  ([13, 20], [5, 22], 28027043, 5260308, [([3, 13, 20, 26], [5, 10, 17, 22], [(4, 0), (4, 4)]), ([3, 13, 20, 26], [5, 10, 19, 22], [(4, 0), (4, 4)]), ([3, 13, 20, 26], [5, 10, 22, 25], [(4, 0), (4, 4)]), ([3, 13, 20, 26], [5, 10, 22, 27], [(4, 0), (4, 4)]), ([3, 13, 20, 26], [5, 11, 22, 24], [(4, 0), (4, 1)]), ([3, 13, 20, 26], [5, 11, 22, 26], [(3, 2), (4, 2)]), ([3, 13, 20, 26], [5, 14, 22, 27], [(4, 0), (4, 4)]), ([10, 13, 17, 20], [5, 10, 17, 22], [(4, 0), (4, 4)]), ([10, 13, 17, 20], [5, 10, 19, 22], [(4, 0), (4, 4)]), ([10, 13, 17, 20], [5, 10, 22, 25], [(4, 0), (4, 4)]), ([10, 13, 17, 20], [5, 10, 22, 27], [(4, 0), (4, 4)]), ([10, 13, 17, 20], [5, 11, 22, 24], [(4, 0), (4, 1)]), ([10, 13, 17, 20], [5, 11, 22, 26], [(0, 4), (4, 4)]), ([10, 13, 17, 20], [5, 14, 22, 27], [(4, 0), (4, 4)]), ([10, 13, 19, 20], [5, 10, 17, 22], [(4, 0), (4, 4)]), ([10, 13, 19, 20], [5, 10, 19, 22], [(4, 0), (4, 4)]), ([10, 13, 19, 20], [5, 10, 22, 25], [(4, 0), (4, 4)]), ([10, 13, 19, 20], [5, 10, 22, 27], [(4, 0), (4, 4)]), ([10, 13, 19, 20], [5, 11, 22, 24], [(4, 0), (4, 1)]), ([10, 13, 19, 20], [5, 11, 22, 26], [(0, 4), (4, 4)]), ([10, 13, 19, 20], [5, 14, 22, 27], [(4, 0), (4, 4)]), ([10, 13, 20, 25], [5, 10, 17, 22], [(4, 0), (4, 4)]), ([10, 13, 20, 25], [5, 10, 19, 22], [(4, 0), (4, 4)]), ([10, 13, 20, 25], [5, 10, 22, 25], [(4, 0), (4, 4)]), ([10, 13, 20, 25], [5, 10, 22, 27], [(4, 0), (4, 4)]), ([10, 13, 20, 25], [5, 11, 22, 24], [(4, 0), (4, 1)]), ([10, 13, 20, 25], [5, 11, 22, 26], [(0, 4), (4, 4)]), ([10, 13, 20, 25], [5, 14, 22, 27], [(4, 0), (4, 4)]), ([10, 13, 20, 27], [5, 10, 17, 22], [(4, 0), (4, 4)]), ([10, 13, 20, 27], [5, 10, 19, 22], [(4, 0), (4, 4)]), ([10, 13, 20, 27], [5, 10, 22, 25], [(4, 0), (4, 4)]), ([10, 13, 20, 27], [5, 10, 22, 27], [(4, 0), (4, 4)]), ([10, 13, 20, 27], [5, 11, 22, 24], [(4, 0), (4, 1)]), ([10, 13, 20, 27], [5, 11, 22, 26], [(0, 4), (4, 4)]), ([10, 13, 20, 27], [5, 14, 22, 27], [(4, 0), (4, 4)]), ([11, 13, 20, 26], [5, 10, 17, 22], [(4, 0), (4, 4)]), ([11, 13, 20, 26], [5, 10, 19, 22], [(4, 0), (4, 4)]), ([11, 13, 20, 26], [5, 10, 22, 25], [(4, 0), (4, 4)]), ([11, 13, 20, 26], [5, 10, 22, 27], [(4, 0), (4, 4)]), ([11, 13, 20, 26], [5, 11, 22, 24], [(4, 0), (4, 1)]), ([11, 13, 20, 26], [5, 11, 22, 26], [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 0), (2, 2), (2, 3)]), ([11, 13, 20, 26], [5, 14, 22, 27], [(4, 0), (4, 4)]), ([13, 14, 20, 27], [5, 10, 17, 22], [(4, 0), (4, 4)]), ([13, 14, 20, 27], [5, 10, 19, 22], [(4, 0), (4, 4)]), ([13, 14, 20, 27], [5, 10, 22, 25], [(4, 0), (4, 4)]), ([13, 14, 20, 27], [5, 10, 22, 27], [(4, 0), (4, 4)]), ([13, 14, 20, 27], [5, 11, 22, 24], [(4, 0), (4, 1)]), ([13, 14, 20, 27], [5, 11, 22, 26], [(0, 4), (4, 4)]), ([13, 14, 20, 27], [5, 14, 22, 27], [(4, 0), (4, 4)])]),
  ([22, 24], [19, 26], 178339, 5523280, [([3, 13, 22, 24], [5, 14, 19, 26], [(2, 3), (3, 3)]), ([3, 13, 22, 24], [6, 13, 19, 26], [(3, 0), (3, 3)]), ([5, 11, 22, 24], [5, 14, 19, 26], [(0, 0), (0, 2), (0, 4), (1, 2), (3, 1), (3, 2), (3, 3), (4, 0)]), ([5, 11, 22, 24], [6, 13, 19, 26], [(3, 0), (3, 3)]), ([11, 13, 22, 24], [5, 14, 19, 26], [(0, 1), (3, 3)]), ([11, 13, 22, 24], [6, 13, 19, 26], [(3, 0), (3, 3)])]),
  ([14, 20], [11, 14], 17531043, 5523272, [([3, 14, 20, 25], [5, 11, 14, 18], [(3, 2), (4, 2)]), ([3, 14, 20, 25], [11, 14, 18, 21], [(3, 2), (4, 2)]), ([9, 14, 18, 20], [5, 11, 14, 18], [(1, 1), (4, 4)]), ([9, 14, 18, 20], [11, 14, 18, 21], [(1, 2), (4, 0)]), ([9, 14, 19, 20], [5, 11, 14, 18], [(1, 1), (4, 4)]), ([9, 14, 19, 20], [11, 14, 18, 21], [(1, 2), (4, 0)]), ([9, 14, 20, 26], [5, 11, 14, 18], [(1, 4), (4, 4)]), ([9, 14, 20, 26], [11, 14, 18, 21], [(1, 4), (4, 4)]), ([9, 14, 20, 27], [5, 11, 14, 18], [(1, 4), (4, 4)]), ([9, 14, 20, 27], [11, 14, 18, 21], [(1, 4), (4, 4)]), ([11, 14, 20, 25], [5, 11, 14, 18], [(0, 4), (2, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 3), (4, 4)]), ([11, 14, 20, 25], [11, 14, 18, 21], [(1, 2), (1, 4)]), ([13, 14, 20, 27], [5, 11, 14, 18], [(1, 4), (4, 4)]), ([13, 14, 20, 27], [11, 14, 18, 21], [(1, 4), (4, 4)])]),
  ([20, 25], [5, 18], 9156771, 5260308, [([3, 14, 20, 25], [5, 9, 14, 18], [(2, 4), (3, 4)]), ([3, 14, 20, 25], [5, 11, 12, 18], [(2, 4), (3, 4)]), ([3, 14, 20, 25], [5, 11, 14, 18], [(2, 4), (3, 4)]), ([3, 14, 20, 25], [5, 11, 18, 28], [(2, 4), (3, 4)]), ([3, 14, 20, 25], [5, 11, 18, 30], [(2, 4), (3, 4)]), ([3, 14, 20, 25], [5, 14, 18, 25], [(2, 4), (3, 4)]), ([3, 14, 20, 25], [5, 14, 18, 27], [(2, 4), (3, 4)]), ([5, 10, 20, 25], [5, 9, 14, 18], [(0, 1), (0, 2)]), ([5, 10, 20, 25], [5, 11, 12, 18], [(0, 0), (2, 0)]), ([5, 10, 20, 25], [5, 11, 14, 18], [(0, 0), (2, 0)]), ([5, 10, 20, 25], [5, 11, 18, 28], [(2, 2), (2, 4)]), ([5, 10, 20, 25], [5, 11, 18, 30], [(2, 2), (2, 4)]), ([5, 10, 20, 25], [5, 14, 18, 25], [(0, 1), (0, 2)]), ([5, 10, 20, 25], [5, 14, 18, 27], [(0, 0), (0, 4)]), ([7, 10, 20, 25], [5, 9, 14, 18], [(0, 1), (0, 2)]), ([7, 10, 20, 25], [5, 11, 12, 18], [(0, 0), (2, 0)]), ([7, 10, 20, 25], [5, 11, 14, 18], [(0, 0), (2, 0)]), ([7, 10, 20, 25], [5, 11, 18, 28], [(2, 2), (2, 4)]), ([7, 10, 20, 25], [5, 11, 18, 30], [(2, 2), (2, 4)]), ([7, 10, 20, 25], [5, 14, 18, 25], [(0, 1), (0, 2)]), ([7, 10, 20, 25], [5, 14, 18, 27], [(0, 0), (0, 4)]), ([10, 13, 20, 25], [5, 9, 14, 18], [(0, 1), (0, 2)]), ([10, 13, 20, 25], [5, 11, 12, 18], [(0, 0), (2, 0)]), ([10, 13, 20, 25], [5, 11, 14, 18], [(0, 0), (2, 0)]), ([10, 13, 20, 25], [5, 11, 18, 28], [(2, 2), (2, 4)]), ([10, 13, 20, 25], [5, 11, 18, 30], [(2, 2), (2, 4)]), ([10, 13, 20, 25], [5, 14, 18, 25], [(0, 1), (0, 2)]), ([10, 13, 20, 25], [5, 14, 18, 27], [(0, 0), (0, 4)]), ([10, 15, 20, 25], [5, 9, 14, 18], [(0, 1), (0, 2)]), ([10, 15, 20, 25], [5, 11, 12, 18], [(0, 0), (2, 0)]), ([10, 15, 20, 25], [5, 11, 14, 18], [(0, 0), (2, 0)]), ([10, 15, 20, 25], [5, 11, 18, 28], [(2, 2), (2, 4)]), ([10, 15, 20, 25], [5, 11, 18, 30], [(2, 2), (2, 4)]), ([10, 15, 20, 25], [5, 14, 18, 25], [(0, 1), (0, 2)]), ([10, 15, 20, 25], [5, 14, 18, 27], [(0, 0), (0, 4)]), ([11, 14, 20, 25], [5, 9, 14, 18], [(0, 1), (0, 2)]), ([11, 14, 20, 25], [5, 11, 12, 18], [(2, 0), (2, 1)]), ([11, 14, 20, 25], [5, 11, 14, 18], [(0, 4), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (4, 4)]), ([11, 14, 20, 25], [5, 11, 18, 28], [(2, 2), (2, 4)]), ([11, 14, 20, 25], [5, 11, 18, 30], [(2, 2), (2, 4)]), ([11, 14, 20, 25], [5, 14, 18, 25], [(0, 1), (0, 2)]), ([11, 14, 20, 25], [5, 14, 18, 27], [(0, 0), (0, 4)]), ([15, 20, 25, 26], [5, 9, 14, 18], [(0, 1), (0, 2)]), ([15, 20, 25, 26], [5, 11, 12, 18], [(0, 0), (2, 0)]), ([15, 20, 25, 26], [5, 11, 14, 18], [(0, 0), (2, 0)]), ([15, 20, 25, 26], [5, 11, 18, 28], [(2, 2), (2, 4)]), ([15, 20, 25, 26], [5, 11, 18, 30], [(2, 2), (2, 4)]), ([15, 20, 25, 26], [5, 14, 18, 25], [(0, 1), (0, 2)]), ([15, 20, 25, 26], [5, 14, 18, 27], [(0, 0), (0, 4)])]),
  ([14, 24], [19, 24], 10631331, 1328976, [([3, 14, 21, 24], [5, 14, 19, 24], [(0, 0), (0, 1), (0, 4), (1, 1), (2, 0), (3, 2)]), ([3, 14, 21, 24], [6, 13, 19, 24], [(4, 0), (4, 3)]), ([5, 14, 19, 24], [5, 14, 19, 24], [(1, 1), (4, 1)]), ([5, 14, 19, 24], [6, 13, 19, 24], [(4, 0), (4, 3)]), ([11, 14, 21, 24], [5, 14, 19, 24], [(0, 1), (0, 2), (2, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 4)]), ([11, 14, 21, 24], [6, 13, 19, 24], [(4, 0), (4, 3)])]),
  ([14, 24], [19, 26], 8534179, 1328976, [([3, 14, 21, 24], [5, 14, 19, 26], [(0, 0), (0, 1), (0, 4), (1, 1), (2, 0), (3, 2)]), ([3, 14, 21, 24], [6, 13, 19, 26], [(4, 0), (4, 3)]), ([5, 14, 19, 24], [5, 14, 19, 26], [(1, 3), (4, 3)]), ([5, 14, 19, 24], [6, 13, 19, 26], [(4, 0), (4, 3)]), ([11, 14, 21, 24], [5, 14, 19, 26], [(0, 0), (0, 2), (1, 1), (1, 2), (3, 1), (3, 3), (4, 0), (4, 3)]), ([11, 14, 21, 24], [6, 13, 19, 26], [(4, 0), (4, 3)])]),
  ([14, 24], [7, 12], 27797539, 5506372, [([3, 14, 21, 24], [7, 9, 12, 18], [(4, 0), (4, 3)]), ([3, 14, 21, 24], [7, 12, 17, 26], [(0, 2), (1, 0), (1, 1), (2, 0), (3, 4), (4, 1)]), ([3, 14, 21, 24], [7, 12, 18, 25], [(4, 0), (4, 3)]), ([5, 14, 19, 24], [7, 9, 12, 18], [(4, 0), (4, 3)]), ([5, 14, 19, 24], [7, 12, 17, 26], [(1, 1), (4, 1)]), ([5, 14, 19, 24], [7, 12, 18, 25], [(4, 0), (4, 3)]), ([11, 14, 21, 24], [7, 9, 12, 18], [(4, 0), (4, 3)]), ([11, 14, 21, 24], [7, 12, 17, 26], [(0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 3), (2, 4), (4, 4)]), ([11, 14, 21, 24], [7, 12, 18, 25], [(4, 0), (4, 3)])]),
  ([6, 28], [3, 14], 25854115, 5522752, [([6, 9, 18, 28], [3, 14, 20, 25], [(4, 0), (4, 3)]), ([6, 9, 18, 28], [3, 14, 21, 24], [(1, 3), (4, 3)]), ([6, 9, 18, 28], [3, 14, 21, 26], [(1, 3), (4, 3)]), ([6, 9, 19, 28], [3, 14, 20, 25], [(4, 0), (4, 3)]), ([6, 9, 19, 28], [3, 14, 21, 24], [(1, 3), (4, 3)]), ([6, 9, 19, 28], [3, 14, 21, 26], [(1, 3), (4, 3)]), ([6, 11, 17, 28], [3, 14, 20, 25], [(4, 0), (4, 3)]), ([6, 11, 17, 28], [3, 14, 21, 24], [(0, 1), (1, 1), (2, 4), (3, 2), (4, 0), (4, 4)]), ([6, 11, 17, 28], [3, 14, 21, 26], [(0, 0), (0, 2), (1, 1), (1, 2), (1, 4), (2, 1), (3, 2), (3, 3)])]),
  ([9, 20], [5, 19], 27998370, 5260308, [([6, 9, 20, 26], [5, 10, 19, 20], [(4, 2), (4, 4)]), ([6, 9, 20, 26], [5, 10, 19, 22], [(4, 2), (4, 4)]), ([6, 9, 20, 26], [5, 10, 19, 28], [(4, 2), (4, 4)]), ([6, 9, 20, 26], [5, 10, 19, 30], [(4, 2), (4, 4)]), ([6, 9, 20, 26], [5, 11, 19, 30], [(4, 2), (4, 4)]), ([6, 9, 20, 26], [5, 14, 19, 24], [(4, 1), (4, 2)]), ([6, 9, 20, 26], [5, 14, 19, 26], [(3, 2), (4, 2)]), ([7, 9, 20, 26], [5, 10, 19, 20], [(4, 2), (4, 4)]), ([7, 9, 20, 26], [5, 10, 19, 22], [(4, 2), (4, 4)]), ([7, 9, 20, 26], [5, 10, 19, 28], [(4, 2), (4, 4)]), ([7, 9, 20, 26], [5, 10, 19, 30], [(4, 2), (4, 4)]), ([7, 9, 20, 26], [5, 11, 19, 30], [(4, 2), (4, 4)]), ([7, 9, 20, 26], [5, 14, 19, 24], [(4, 1), (4, 2)]), ([7, 9, 20, 26], [5, 14, 19, 26], [(3, 2), (4, 2)]), ([9, 14, 18, 20], [5, 10, 19, 20], [(4, 2), (4, 4)]), ([9, 14, 18, 20], [5, 10, 19, 22], [(4, 2), (4, 4)]), ([9, 14, 18, 20], [5, 10, 19, 28], [(4, 2), (4, 4)]), ([9, 14, 18, 20], [5, 10, 19, 30], [(4, 2), (4, 4)]), ([9, 14, 18, 20], [5, 11, 19, 30], [(4, 2), (4, 4)]), ([9, 14, 18, 20], [5, 14, 19, 24], [(4, 1), (4, 2)]), ([9, 14, 18, 20], [5, 14, 19, 26], [(2, 4), (3, 4)]), ([9, 14, 19, 20], [5, 10, 19, 20], [(4, 2), (4, 4)]), ([9, 14, 19, 20], [5, 10, 19, 22], [(4, 2), (4, 4)]), ([9, 14, 19, 20], [5, 10, 19, 28], [(4, 2), (4, 4)]), ([9, 14, 19, 20], [5, 10, 19, 30], [(4, 2), (4, 4)]), ([9, 14, 19, 20], [5, 11, 19, 30], [(4, 2), (4, 4)]), ([9, 14, 19, 20], [5, 14, 19, 24], [(4, 1), (4, 2)]), ([9, 14, 19, 20], [5, 14, 19, 26], [(2, 4), (3, 4)]), ([9, 14, 20, 26], [5, 10, 19, 20], [(4, 2), (4, 4)]), ([9, 14, 20, 26], [5, 10, 19, 22], [(4, 2), (4, 4)]), ([9, 14, 20, 26], [5, 10, 19, 28], [(4, 2), (4, 4)]), ([9, 14, 20, 26], [5, 10, 19, 30], [(4, 2), (4, 4)]), ([9, 14, 20, 26], [5, 11, 19, 30], [(4, 2), (4, 4)]), ([9, 14, 20, 26], [5, 14, 19, 24], [(4, 1), (4, 2)]), ([9, 14, 20, 26], [5, 14, 19, 26], [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (2, 1)]), ([9, 14, 20, 27], [5, 10, 19, 20], [(4, 2), (4, 4)]), ([9, 14, 20, 27], [5, 10, 19, 22], [(4, 2), (4, 4)]), ([9, 14, 20, 27], [5, 10, 19, 28], [(4, 2), (4, 4)]), ([9, 14, 20, 27], [5, 10, 19, 30], [(4, 2), (4, 4)]), ([9, 14, 20, 27], [5, 11, 19, 30], [(4, 2), (4, 4)]), ([9, 14, 20, 27], [5, 14, 19, 24], [(4, 1), (4, 2)]), ([9, 14, 20, 27], [5, 14, 19, 26], [(0, 4), (4, 4)]), ([9, 15, 20, 26], [5, 10, 19, 20], [(4, 2), (4, 4)]), ([9, 15, 20, 26], [5, 10, 19, 22], [(4, 2), (4, 4)]), ([9, 15, 20, 26], [5, 10, 19, 28], [(4, 2), (4, 4)]), ([9, 15, 20, 26], [5, 10, 19, 30], [(4, 2), (4, 4)]), ([9, 15, 20, 26], [5, 11, 19, 30], [(4, 2), (4, 4)]), ([9, 15, 20, 26], [5, 14, 19, 24], [(4, 1), (4, 2)]), ([9, 15, 20, 26], [5, 14, 19, 26], [(0, 2), (2, 2)])]),
  ([14, 26], [5, 14], 27863043, 5506892, [([9, 14, 20, 26], [5, 9, 14, 18], [(4, 0), (4, 3)]), ([9, 14, 20, 26], [5, 11, 14, 18], [(4, 0), (4, 3)]), ([9, 14, 20, 26], [5, 14, 18, 25], [(4, 0), (4, 3)]), ([9, 14, 20, 26], [5, 14, 18, 27], [(4, 0), (4, 3)]), ([9, 14, 20, 26], [5, 14, 19, 24], [(4, 0), (4, 1)]), ([9, 14, 20, 26], [5, 14, 19, 26], [(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (1, 1), (2, 0), (2, 2)]), ([9, 14, 20, 26], [5, 14, 22, 27], [(4, 0), (4, 3)]), ([9, 14, 21, 26], [5, 9, 14, 18], [(4, 0), (4, 3)]), ([9, 14, 21, 26], [5, 11, 14, 18], [(4, 0), (4, 3)]), ([9, 14, 21, 26], [5, 14, 18, 25], [(4, 0), (4, 3)]), ([9, 14, 21, 26], [5, 14, 18, 27], [(4, 0), (4, 3)]), ([9, 14, 21, 26], [5, 14, 19, 24], [(4, 0), (4, 1)]), ([9, 14, 21, 26], [5, 14, 19, 26], [(0, 3), (4, 3)]), ([9, 14, 21, 26], [5, 14, 22, 27], [(4, 0), (4, 3)])]),
  ([11, 25], [3, 13], 27932800, 5506396, [([11, 12, 22, 25], [3, 13, 20, 26], [(1, 3), (4, 3)]), ([11, 12, 22, 25], [3, 13, 22, 24], [(4, 1), (4, 2)]), ([11, 12, 22, 25], [3, 13, 22, 26], [(1, 3), (4, 3)]), ([11, 14, 20, 25], [3, 13, 20, 26], [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 4), (2, 0), (2, 1)]), ([11, 14, 20, 25], [3, 13, 22, 24], [(4, 1), (4, 2)]), ([11, 14, 20, 25], [3, 13, 22, 26], [(1, 1), (3, 4)])]),
  ([11, 25], [3, 14], 25835680, 5505372, [([11, 12, 22, 25], [3, 14, 20, 25], [(4, 0), (4, 3)]), ([11, 12, 22, 25], [3, 14, 21, 24], [(1, 3), (4, 3)]), ([11, 12, 22, 25], [3, 14, 21, 26], [(1, 3), (4, 3)]), ([11, 14, 20, 25], [3, 14, 20, 25], [(4, 0), (4, 3)]), ([11, 14, 20, 25], [3, 14, 21, 24], [(1, 0), (1, 1), (2, 3), (2, 4), (4, 0), (4, 1), (4, 2), (4, 4)]), ([11, 14, 20, 25], [3, 14, 21, 26], [(1, 0), (1, 1), (2, 3), (2, 4), (3, 1), (3, 3), (4, 0), (4, 4)])])]
def kPairs : List (List M × List M) := kCert.map fun e => (e.1, e.2.1)

def kCore (Xs Lw : List Nat) (P Q TP TQ : Nat) : Bool :=
  (kReach Xs 4).all fun x => !kFit x P Q || (kReach (x :: Lw) 6).all fun y => !kFit y TP TQ
def kRest (lr lc r c : List M) : List (Bool × M) :=
  tagL (r.filter fun m => decide (m ∉ lr)) (c.filter fun m => decide (m ∉ lc))

def kInst (Pm Qm : Nat) (lr lc r c : List M) (wl : List Cell) : Bool :=
  kCore ((kRest lr lc r c).map fun e => kPrj wl (kMem e)) ((tagL lr lc).map fun e => kPrj wl (kMem e))
    (kPrj wl fun p => Pm.testBit (cidx p)) (kPrj wl fun p => Qm.testBit (cidx p))
    (kPrj wl fun p => table 28031139 p) (kPrj wl fun p => !table 28031139 p)
def kSub (a b : List M) : Bool := a.all fun m => decide (m ∈ b)
def kG (e : List M × List M × Nat × Nat × List (List M × List M × List Cell)) : Bool :=
  decide (e.1.length + e.2.1.length = 4) && e.2.2.1 == unsepP (tagL e.1 e.2.1) &&
  e.2.2.2.1 == unsepQ (tagL e.1 e.2.1) &&
  rows.all fun r => !kSub e.1 r || cols.all fun c => !kSub e.2.1 c ||
    e.2.2.2.2.any fun i => i.1 == r && i.2.1 == c && kInst e.2.2.1 e.2.2.2.1 e.1 e.2.1 r c i.2.2
def kOK : Bool := kCert.all kG

theorem k_all_split {α : Type} (g : α → Bool) (l : List α) (n : Nat) (h1 : (l.take n).all g = true)
    (h2 : (l.drop n).all g = true) : l.all g = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c0 : (kCert.take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c1 : ((kCert.drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c2 : (((kCert.drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c3 : ((((kCert.drop 1).drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c4 : (((((kCert.drop 1).drop 1).drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c5 : ((((((kCert.drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c6 : (((((((kCert.drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c7 : ((((((((kCert.drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c8 : (((((((((kCert.drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c9 : ((((((((((kCert.drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c10 : (((((((((((kCert.drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c11 : ((((((((((((kCert.drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c12 : ((((((((((((kCert.drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all kG = true := by decide +kernel

theorem kOK_true : kOK = true := k_all_split _ _ 1 kOK_c0 (k_all_split _ _ 1 kOK_c1 (k_all_split _ _ 1 kOK_c2 (k_all_split _ _ 1 kOK_c3 (k_all_split _ _ 1 kOK_c4 (k_all_split _ _ 1 kOK_c5 (k_all_split _ _ 1 kOK_c6 (k_all_split _ _ 1 kOK_c7 (k_all_split _ _ 1 kOK_c8 (k_all_split _ _ 1 kOK_c9 (k_all_split _ _ 1 kOK_c10 (k_all_split _ _ 1 kOK_c11 (kOK_c12))))))))))))

theorem k_exc (lr lc : List M) (hx : (lr, lc) ∈ kPairs) (r c : List M) (hr : r ∈ rows) (hc : c ∈ cols)
    (hsr : kSub lr r = true) (hsc : kSub lc c = true) :
    ∃ wl, lr.length + lc.length = 4 ∧ kInst (unsepP (tagL lr lc)) (unsepQ (tagL lr lc)) lr lc r c wl = true := by
  obtain ⟨e, he, hee⟩ := List.mem_map.mp hx
  have h := List.all_eq_true.mp kOK_true e he
  obtain ⟨lr', lc', Pm, Qm, ins⟩ := e
  simp only [Prod.mk.injEq] at hee
  obtain ⟨rfl, rfl⟩ := hee
  simp only [kG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h4, hP⟩, hQ⟩, hall⟩ := h
  have h1 := List.all_eq_true.mp hall r hr
  simp only [hsr, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 c hc
  simp only [hsc, Bool.not_true, Bool.false_or] at h2
  obtain ⟨i, _, hi2⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true] at hi2
  rw [hP, hQ] at hi2
  exact ⟨i.2.2, h4, hi2.2⟩

theorem shared_fit (t : Tr) (H : Tab) (L : List Tab) (Lm : List (Bool × M))
    (v : tv t = {p | table 28031139 p = true})
    (perm : (leaves t).Perm (H :: H :: L)) (hLm : ∀ u ∈ L, ∃ x ∈ Lm, u = den x.1 x.2) :
    (∀ p : Cell, (unsepP Lm).testBit (cidx p) = true → p ∈ H) ∧
      (∀ q : Cell, (unsepQ Lm).testBit (cidx q) = true → q ∉ H) := by
  have key : ∀ p q : Cell, table 28031139 p = true → table 28031139 q = false →
      sepBy Lm p q = false → p ∈ H ∧ q ∉ H := by
    intro p q hp hq hs
    have hL : ∀ u ∈ L, p ∈ u → q ∈ u := by
      intro u hu hpu
      obtain ⟨x, hx, rfl⟩ := hLm u hu
      have h1 : (bit x.2 (if x.1 then p.2 else p.1) && !bit x.2 (if x.1 then q.2 else q.1)) = false := by
        cases hh : (bit x.2 (if x.1 then p.2 else p.1) && !bit x.2 (if x.1 then q.2 else q.1))
        · rfl
        · have h2 : sepBy Lm p q = true := List.any_eq_true.mpr ⟨x, hx, hh⟩
          rw [hs] at h2
          exact Bool.noConfusion h2
      change bit x.2 (if x.1 then p.2 else p.1) = true at hpu
      change bit x.2 (if x.1 then q.2 else q.1) = true
      rw [hpu] at h1
      simpa using h1
    have hall : (p ∈ H → q ∈ H) → False := by
      intro hH
      have hq' : q ∈ tv t := by
        apply leaf_mono t p q _ (by rw [v]; exact hp)
        intro u hu hpu
        have hu' := perm.subset hu
        simp only [List.mem_cons] at hu'
        rcases hu' with e | e | hu'
        · rw [e] at hpu ⊢; exact hH hpu
        · rw [e] at hpu ⊢; exact hH hpu
        · exact hL u hu' hpu
      rw [v] at hq'
      have : table 28031139 q = true := hq'
      rw [hq] at this
      exact Bool.noConfusion this
    exact ⟨by by_contra h; exact hall (fun h' => absurd h' h), fun h => hall (fun _ => h)⟩
  constructor
  · intro p hp
    change (unsepP Lm).testBit (5*p.1.val+p.2.val) = true at hp
    rw [unsepP, shd_cellsMask] at hp
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨hp1, q, _, hq1, hq2⟩ := hp
    exact (key p q hp1 hq1 hq2).1
  · intro q hq
    change (unsepQ Lm).testBit (5*q.1.val+q.2.val) = true at hq
    rw [unsepQ, shd_cellsMask] at hq
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hq
    obtain ⟨hq1, p, _, hp1, hp2⟩ := hq
    exact (key p q hp1 hq1 hp2).2

def sharedG (lr : List M) : Bool := subsC.all fun lc => decide (5 < lr.length + lc.length) || fastOK lr lc || decide ((lr, lc) ∈ kPairs)
def specOK : Bool := allCells.all fun p => allCells.all fun q =>
  (TN.testBit (25 * cidx p + cidx q) == (table 28031139 p && !table 28031139 q)) &&
  (TNt.testBit (25 * cidx q + cidx p) == (table 28031139 p && !table 28031139 q)) &&
  ([false, true].all fun ax => (List.finRange 32).all fun m =>
    ((sepAt sepTab ax m).testBit (25 * cidx p + cidx q) ==
      (bit m (if ax then p.2 else p.1) && !bit m (if ax then q.2 else q.1))) &&
    ((sepAt sepTabT ax m).testBit (25 * cidx q + cidx p) ==
      (bit m (if ax then p.2 else p.1) && !bit m (if ax then q.2 else q.1))))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem asm_specOK : specOK = true := by decide +kernel

theorem asm_mem_allCells (p : Cell) : p ∈ allCells := by
  obtain ⟨i, j⟩ := p
  simp [allCells]

theorem asm_spec (p q : Cell) :
    TN.testBit (25 * cidx p + cidx q) = (table 28031139 p && !table 28031139 q) ∧
    TNt.testBit (25 * cidx q + cidx p) = (table 28031139 p && !table 28031139 q) ∧
    ∀ (ax : Bool) (m : M),
      (sepAt sepTab ax m).testBit (25 * cidx p + cidx q) =
        (bit m (if ax then p.2 else p.1) && !bit m (if ax then q.2 else q.1)) ∧
      (sepAt sepTabT ax m).testBit (25 * cidx q + cidx p) =
        (bit m (if ax then p.2 else p.1) && !bit m (if ax then q.2 else q.1)) := by
  have h := asm_specOK
  unfold specOK at h
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h p (asm_mem_allCells p)) q (asm_mem_allCells q)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  refine ⟨h2.1.1, h2.1.2, fun ax m => ?_⟩
  have h3 := List.all_eq_true.mp h2.2 ax (by cases ax <;> simp)
  have h4 := List.all_eq_true.mp h3 m (List.mem_finRange m)
  simp only [Bool.and_eq_true, beq_iff_eq] at h4
  exact h4

theorem asm_SL_fold (tab : List Nat) (ax : Bool) (i : Nat) : ∀ (l : List M) (a : Nat),
    (l.foldl (fun acc m => acc ||| sepAt tab ax m) a).testBit i =
      (a.testBit i || l.any fun m => (sepAt tab ax m).testBit i) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons m l ih =>
    intro a
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, Nat.testBit_or, Bool.or_assoc]

theorem asm_SL (tab : List Nat) (ax : Bool) (l : List M) (i : Nat) :
    (SL tab ax l).testBit i = l.any fun m => (sepAt tab ax m).testBit i := by
  unfold SL
  rw [asm_SL_fold]
  simp

theorem asm_cellOf : ∀ j : Fin 25, ∃ q : Cell, cidx q = j.val := by decide +kernel

theorem asm_orS (x s i : Nat) (h : (orS x s).testBit i = true) : ∃ j, j ≤ s ∧ x.testBit (i + j) = true := by
  have h' : (x ||| x >>> s).testBit i = true := h
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h'
  rcases h' with h' | h'
  · exact ⟨0, Nat.zero_le _, by simpa using h'⟩
  · exact ⟨s, le_refl _, by rw [Nat.add_comm]; exact h'⟩

theorem asm_fold25 (U i : Nat) (h : (fold25 U).testBit i = true) : ∃ j, j < 25 ∧ U.testBit (i + j) = true := by
  obtain ⟨a, ha, h⟩ := asm_orS _ _ _ h
  obtain ⟨b, hb, h⟩ := asm_orS _ _ _ h
  obtain ⟨c, hc, h⟩ := asm_orS _ _ _ h
  obtain ⟨d, hd, h⟩ := asm_orS _ _ _ h
  obtain ⟨e, he, h⟩ := asm_orS _ _ _ h
  refine ⟨a + b + c + d + e, by omega, ?_⟩
  rw [show i + (a + b + c + d + e) = i + a + b + c + d + e by omega]
  exact h

theorem asm_projW (U : Nat) (p : Cell) (h : (fold25 U).testBit (25 * cidx p) = true) :
    ∃ q : Cell, U.testBit (25 * cidx p + cidx q) = true := by
  obtain ⟨j, hj, hb⟩ := asm_fold25 U _ h
  obtain ⟨q, hq⟩ := asm_cellOf ⟨j, hj⟩
  exact ⟨q, by rw [hq]; exact hb⟩

theorem asm_spread_fold (P n : Nat) : ∀ (l : List Nat) (a : Nat),
    (l.foldl (fun acc i => if P.testBit i then acc ||| 2 ^ (25 * i) else acc) a).testBit n =
      (a.testBit n || l.any fun i => P.testBit i && decide (25 * i = n)) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hb : P.testBit b = true
    · rw [if_pos hb, Nat.testBit_or, Nat.testBit_two_pow]
      simp only [List.any_cons, hb, Bool.true_and, Bool.or_assoc]
    · rw [if_neg hb]
      simp only [List.any_cons]
      simp [Bool.eq_false_iff.mpr hb]

theorem asm_bitW {P W : Nat} (h : Nat.land (spread P) W = spread P) (p : Cell) (hp : p ∈ cs P) :
    W.testBit (25 * cidx p) = true := by
  have hp' : P.testBit (cidx p) = true := hp
  have hlt : cidx p < 25 := by
    unfold cidx
    have := p.1.isLt
    have := p.2.isLt
    omega
  have hs : (spread P).testBit (25 * cidx p) = true := by
    unfold spread
    rw [asm_spread_fold]
    simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.mem_range]
    exact ⟨cidx p, hlt, hp', rfl⟩
  have h' : (spread P &&& W) = spread P := h
  rw [← h', Nat.testBit_and, Bool.and_eq_true] at hs
  exact hs.2

theorem asm_xa (A X i : Nat) : (A ^^^ (A &&& X)).testBit i = (A.testBit i && !X.testBit i) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases A.testBit i <;> cases X.testBit i <;> rfl

theorem asm_sepBy (lr lc : List M) (p q : Cell) : sepBy (tagL lr lc) p q =
    (lr.any (fun m => bit m p.1 && !bit m q.1) || lc.any (fun m => bit m p.2 && !bit m q.2)) := by
  unfold sepBy tagL
  rw [List.any_append, List.any_map, List.any_map]
  rfl

theorem asm_unsepP (lr lc : List M) (p : Cell)
    (h : (fold25 (TN ^^^ (TN &&& (SL sepTab false lr ||| SL sepTab true lc)))).testBit (25 * cidx p) = true) :
    p ∈ cs (unsepP (tagL lr lc)) := by
  obtain ⟨q, hq⟩ := asm_projW _ p h
  obtain ⟨e1, -, e3⟩ := asm_spec p q
  rw [asm_xa, Nat.testBit_or, asm_SL, asm_SL, e1] at hq
  simp only [fun ax m => (e3 ax m).1] at hq
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.false_eq_true, if_false,
    if_true] at hq
  show (unsepP (tagL lr lc)).testBit (5*p.1.val+p.2.val) = true
  unfold unsepP
  rw [shd_cellsMask]
  simp only [Bool.and_eq_true]
  refine ⟨hq.1.1, List.any_eq_true.mpr ⟨q, asm_mem_allCells q, ?_⟩⟩
  rw [asm_sepBy]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
  exact ⟨hq.1.2, hq.2⟩

theorem asm_unsepQ (lr lc : List M) (q : Cell)
    (h : (fold25 (TNt ^^^ (TNt &&& (SL sepTabT false lr ||| SL sepTabT true lc)))).testBit (25 * cidx q) = true) :
    q ∈ cs (unsepQ (tagL lr lc)) := by
  obtain ⟨p, hp⟩ := asm_projW _ q h
  obtain ⟨-, e2, e3⟩ := asm_spec p q
  rw [asm_xa, Nat.testBit_or, asm_SL, asm_SL, e2] at hp
  simp only [fun ax m => (e3 ax m).2] at hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.false_eq_true, if_false,
    if_true] at hp
  show (unsepQ (tagL lr lc)).testBit (5*q.1.val+q.2.val) = true
  unfold unsepQ
  rw [shd_cellsMask]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨hp.1.2, List.any_eq_true.mpr ⟨p, asm_mem_allCells p, ?_⟩⟩
  rw [asm_sepBy]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
  exact ⟨hp.1.1, hp.2⟩

theorem asm_sub {A B : Nat} (h : A &&& B = A) (p : Cell) (hp : p ∈ cs A) : p ∈ cs B := by
  change A.testBit _ = true at hp
  change B.testBit _ = true
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hp
  exact hp.2

theorem asm_fast_sound (hF : ∀ f ∈ factsS, LB f.1 f.2.1 f.2.2) (lr lc : List M) (h : fastOK lr lc = true) :
    LB (unsepP (tagL lr lc)) (unsepQ (tagL lr lc)) (9 - (lr.length + lc.length)) := by
  unfold fastOK fastCore at h
  obtain ⟨f', hf', hc⟩ := List.any_eq_true.mp h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
  obtain ⟨⟨hb, hP⟩, hQ⟩ := hc
  intro z fz h1 h2
  have := hF f hf z fz (fun p hp => h1 (asm_unsepP lr lc p (asm_bitW hP p hp)))
    (fun q hq => h2 q (asm_unsepQ lr lc q (asm_bitW hQ q hq)))
  omega

theorem asm_all_split {α : Type} (g : α → Bool) (l : List α) (n : Nat) (h1 : (l.take n).all g = true)
    (h2 : (l.drop n).all g = true) : l.all g = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem asm_factsS_le : factsS.all (fun f => decide (f.2.2 ≤ F9.lookF F9.factsF f.1 f.2.1)) = true := by
  decide +kernel

theorem asm_factsS_ok : ∀ f ∈ factsS, LB f.1 f.2.1 f.2.2 := by
  intro f hf
  have h := of_decide_eq_true (List.all_eq_true.mp asm_factsS_le f hf)
  intro z fz h1 h2
  exact le_trans h (F9.lookF_sound F9.factsF F9.factsF_ok f.1 f.2.1 z fz h1 h2)

def sharedOK : Bool :=
  (rows.all fun r => (List.range 16).all fun w => subsR.contains (selM r w)) &&
  (cols.all fun c => (List.range 16).all fun w => subsC.contains (selM c w)) &&
  (subsR.all fun lr => subsC.all fun lc =>
    decide (5 < lr.length + lc.length) || fastOK lr lc || decide ((lr, lc) ∈ kPairs))

def idxOK (subs fam : List (List M)) (ix : List (List Nat)) : Bool :=
  zipOK (fun r is => zipOK (fun w i => decide (subs[i]? = some (selM r w))) (List.range 16) is) fam ix

theorem asm_idx_sound {subs fam : List (List M)} {ix : List (List Nat)} (h : idxOK subs fam ix = true) :
    (fam.all fun r => (List.range 16).all fun w => subs.contains (selM r w)) = true := by
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨is, -, hi⟩ := zip_sound h r hr
  rw [List.all_eq_true]
  intro w hw
  obtain ⟨i, -, hw2⟩ := zip_sound hi w hw
  have he : subs[i]? = some (selM r w) := of_decide_eq_true hw2
  have hm : selM r w ∈ subs := List.mem_of_getElem? he
  simpa using hm

def idxR : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,16,17,18,19,20,21,22,23,24,25,26,27],[0,1,28,29,30,31,32,33,8,9,34,35,36,37,38,39],[0,1,28,29,16,17,40,41,42,43,44,45,46,47,48,49],[0,1,50,51,30,31,52,53,20,21,54,55,56,57,58,59],[0,1,50,51,4,5,60,61,42,43,62,63,64,65,66,67],[0,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82],[0,83,71,84,85,86,87,88,89,90,91,92,93,94,95,96],[0,83,71,84,97,98,99,100,89,90,91,92,101,102,103,104],[0,83,71,84,30,105,106,107,20,108,109,110,56,111,112,113],[0,83,71,84,16,114,115,116,20,108,109,110,24,117,118,119],[0,83,120,121,122,123,124,125,89,90,126,127,128,129,130,131],[0,83,120,121,16,114,132,133,42,134,135,136,46,137,138,139],[0,83,50,140,122,123,141,142,20,108,54,143,144,145,146,147],[0,83,50,140,97,98,148,149,42,134,62,150,151,152,153,154],[0,155,69,156,122,157,158,159,89,160,161,162,128,163,164,165],[0,155,69,156,97,166,167,168,89,160,161,162,101,169,170,171],[0,155,69,156,30,172,173,174,8,175,176,177,36,178,179,180],[0,155,69,156,4,181,182,183,8,175,176,177,12,184,185,186],[0,155,120,187,85,188,189,190,89,160,126,191,93,192,193,194],[0,155,120,187,4,181,195,196,42,197,135,198,64,199,200,201],[0,155,28,202,85,188,203,204,8,175,34,205,206,207,208,209],[0,155,28,202,97,166,210,211,42,197,44,212,151,213,214,215],[0,216,69,217,122,218,158,219,89,220,161,221,128,222,164,223],[0,216,69,217,30,224,173,225,8,226,176,227,36,228,179,229],[0,216,71,230,85,231,87,232,89,220,91,233,93,234,95,235],[0,216,71,230,30,224,106,236,20,237,109,238,56,239,112,240],[0,216,2,241,85,231,242,243,8,226,10,244,206,245,246,247],[0,216,2,241,122,218,248,249,20,237,22,250,144,251,252,253],[0,69,50,254,122,158,141,255,30,173,52,256,257,258,259,260],[0,69,50,254,122,158,141,255,4,182,60,261,262,263,264,265],[0,69,50,254,97,167,148,266,30,173,52,256,267,268,269,270],[0,69,50,254,30,173,52,256,8,176,271,272,36,179,273,274],[0,69,50,254,30,173,52,256,275,276,277,278,279,280,281,282],[0,69,50,254,4,182,60,261,8,176,271,272,12,185,283,284],[0,69,285,286,30,173,287,288,8,176,289,290,36,179,291,292],[0,71,28,293,85,87,203,294,30,106,32,295,296,297,298,299],[0,71,28,293,85,87,203,294,16,115,40,300,301,302,303,304],[0,71,28,293,97,99,210,305,30,106,32,295,267,306,307,308],[0,71,28,293,30,106,32,295,20,109,309,310,56,112,311,312],[0,71,28,293,30,106,32,295,275,313,314,315,279,316,317,318],[0,71,28,293,16,115,40,300,20,109,309,310,24,118,319,320],[0,71,285,321,30,106,287,322,20,109,323,324,56,112,325,326],[0,120,2,327,85,189,242,328,16,132,18,329,301,330,331,332],[0,120,2,327,122,124,248,333,4,195,6,334,262,335,336,337],[0,120,2,327,4,195,6,334,8,338,10,339,12,340,14,341],[0,120,2,327,16,132,18,329,20,342,22,343,24,344,26,345],[0,120,28,346,30,347,32,348,8,338,34,349,36,350,38,351],[0,120,28,346,16,132,40,352,42,135,44,353,46,138,48,354],[0,120,50,355,30,347,52,356,20,342,54,357,56,358,58,359],[0,120,50,355,4,195,60,360,42,135,62,361,64,200,66,362],[0,28,50,363,30,32,52,364,275,314,277,365,279,317,281,366],[0,285,30,287,20,323,56,325,8,289,36,291,367,368,369,370]]
def idxC : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30],[0,16,17,18,31,32,33,34,35,36,37,38,39,40,41,42],[0,16,43,44,45,46,47,48,23,24,49,50,51,52,53,54],[0,16,43,44,31,32,55,56,57,58,59,60,61,62,63,64],[0,16,43,44,31,32,55,56,23,24,49,50,65,66,67,68],[0,16,69,70,45,46,71,72,35,36,73,74,75,76,77,78],[0,16,69,70,19,20,79,80,57,58,81,82,83,84,85,86],[0,16,69,70,19,20,79,80,23,24,87,88,27,28,89,90],[0,91,92,93,69,94,95,96,8,97,98,99,100,101,102,103],[0,91,4,104,105,106,107,108,31,109,110,111,112,113,114,115],[0,91,4,104,116,117,118,119,45,120,121,122,123,124,125,126],[0,91,4,104,116,117,118,119,31,109,110,111,127,128,129,130],[0,91,4,104,116,117,118,119,131,132,133,134,135,136,137,138],[0,91,4,104,116,117,118,119,139,140,141,142,143,144,145,146],[0,91,4,104,31,109,110,111,35,147,148,149,39,150,151,152],[0,91,4,104,31,109,110,111,153,154,155,156,157,158,159,160],[0,91,161,162,17,163,164,165,8,97,166,167,168,169,170,171],[0,91,161,162,69,94,172,173,8,97,166,167,100,101,174,175],[0,91,161,162,8,97,166,167,131,132,176,177,178,179,180,181],[0,91,161,162,8,97,166,167,139,140,182,183,184,185,186,187],[0,91,161,162,116,117,188,189,139,140,182,183,143,144,190,191],[0,91,161,162,31,109,192,193,57,194,195,196,61,197,198,199],[0,91,161,162,31,109,192,193,23,200,201,202,65,203,204,205],[0,91,69,94,8,97,100,101,35,147,73,206,207,208,209,210],[0,91,69,94,8,97,100,101,153,154,211,212,213,214,215,216],[0,91,69,94,116,117,217,218,57,194,81,219,220,221,222,223],[0,91,69,94,116,117,217,218,23,200,87,224,225,226,227,228],[0,91,69,94,31,109,229,230,153,154,211,212,157,158,231,232],[0,233,92,234,116,235,236,237,131,238,239,240,135,241,242,243],[0,233,92,234,19,244,245,246,23,247,248,249,27,250,251,252],[0,233,161,253,105,254,255,256,131,238,176,257,258,259,260,261],[0,233,161,253,19,244,262,263,57,264,195,265,83,266,267,268],[0,233,161,253,19,244,262,263,23,247,201,269,27,250,270,271],[0,233,43,272,105,254,273,274,23,247,49,275,276,277,278,279],[0,233,43,272,116,235,280,281,57,264,59,282,220,283,284,285],[0,233,43,272,116,235,280,281,23,247,49,275,225,286,287,288],[0,289,92,290,17,291,292,293,8,294,98,295,168,296,297,298],[0,289,92,290,8,294,98,295,131,299,239,300,178,301,302,303],[0,289,92,290,45,304,305,306,23,307,248,308,51,309,310,311],[0,289,4,312,105,313,107,314,45,304,121,315,316,317,318,319],[0,289,4,312,105,313,107,314,131,299,133,320,258,321,322,323],[0,289,4,312,45,304,121,315,35,324,148,325,75,326,327,328],[0,289,17,291,105,313,329,330,23,307,25,331,276,332,333,334],[0,289,17,291,8,294,168,296,35,324,37,335,207,336,337,338],[0,92,69,95,8,98,100,102,19,245,79,339,340,341,342,343],[0,92,69,95,116,236,217,344,45,305,71,345,123,346,347,348],[0,4,43,349,105,107,273,350,31,110,55,351,112,114,352,353],[0,4,43,349,116,118,280,354,45,121,47,355,123,125,356,357],[0,4,43,349,116,118,280,354,31,110,55,351,127,129,358,359],[0,161,17,164,105,255,329,360,31,192,33,361,112,362,363,364],[0,161,17,164,8,166,168,170,19,262,21,365,340,366,367,368],[0,161,69,172,8,166,100,174,19,262,79,369,340,366,342,370]]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem asm_c1i : idxOK subsR rows idxR = true := by decide +kernel

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem asm_c2i : idxOK subsC cols idxC = true := by decide +kernel

theorem asm_c1 : (rows.all fun r => (List.range 16).all fun w => subsR.contains (selM r w)) = true :=
  asm_idx_sound asm_c1i

theorem asm_c2 : (cols.all fun c => (List.range 16).all fun w => subsC.contains (selM c w)) = true :=
  asm_idx_sound asm_c2i

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem asm_c3 : (subsR.all fun lr => subsC.all fun lc =>
    decide (5 < lr.length + lc.length) || fastOK lr lc || decide ((lr, lc) ∈ kPairs)) = true := by
  show subsR.all sharedG = true
  have c0 : (subsR.take 31).all sharedG = true := by decide +kernel
  have c1 : ((subsR.drop 31).take 31).all sharedG = true := by decide +kernel
  have c2 : (((subsR.drop 31).drop 31).take 31).all sharedG = true := by decide +kernel
  have c3 : ((((subsR.drop 31).drop 31).drop 31).take 31).all sharedG = true := by decide +kernel
  have c4 : (((((subsR.drop 31).drop 31).drop 31).drop 31).take 31).all sharedG = true := by decide +kernel
  have c5 : ((((((subsR.drop 31).drop 31).drop 31).drop 31).drop 31).take 31).all sharedG = true := by decide +kernel
  have c6 : (((((((subsR.drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).take 31).all sharedG = true := by decide +kernel
  have c7 : ((((((((subsR.drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).take 31).all sharedG = true := by decide +kernel
  have c8 : (((((((((subsR.drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).take 31).all sharedG = true := by decide +kernel
  have c9 : ((((((((((subsR.drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).take 31).all sharedG = true := by decide +kernel
  have c10 : (((((((((((subsR.drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).take 31).all sharedG = true := by decide +kernel
  have c11 : (((((((((((subsR.drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).drop 31).all sharedG = true := by decide +kernel
  exact asm_all_split _ _ 31 c0 (asm_all_split _ _ 31 c1 (asm_all_split _ _ 31 c2 (asm_all_split _ _ 31 c3 (asm_all_split _ _ 31 c4 (asm_all_split _ _ 31 c5 (asm_all_split _ _ 31 c6 (asm_all_split _ _ 31 c7 (asm_all_split _ _ 31 c8 (asm_all_split _ _ 31 c9 (asm_all_split _ _ 31 c10 (c11)))))))))))

theorem sharedOK_true : sharedOK = true := by
  have h1 := asm_c1
  have h2 := asm_c2
  have h3 := asm_c3
  unfold sharedOK
  rw [h1, h2, h3]
  rfl

theorem shd_leaves_pos (z : Tr) : 1 ≤ (leaves z).length := by
  induction z with
  | leaf a => simp [leaves]
  | node op a b ia ib =>
    change 1 ≤ (leaves a ++ leaves b).length
    simp only [List.length_append]
    omega

theorem shd_LB_max {P Q a b : Nat} (ha : LB P Q a) (hb : LB P Q b) : LB P Q (max a b) := by
  intro z f h1 h2
  have := ha z f h1 h2
  have := hb z f h1 h2
  omega

theorem shd_LB_mono {P Q P' Q' k : Nat} (h : LB P Q k) (hP : cs P ⊆ cs P') (hQ : cs Q ⊆ cs Q') :
    LB P' Q' k :=
  fun z f h1 h2 => h z f (hP.trans h1) (fun q hq => h2 q (hQ hq))

theorem shd_rowsD : rows.all (fun r => decide (r.length = 4) && decide r.Nodup &&
    r.all (fun m => decide (0 < m.val) && decide (m.val < 31))) = true := by
  decide +kernel

theorem shd_colsD : cols.all (fun r => decide (r.length = 4) && decide r.Nodup &&
    r.all (fun m => decide (0 < m.val) && decide (m.val < 31))) = true := by
  decide +kernel

theorem shd_famOK {fam : List (List M)} (hD : fam.all (fun r => decide (r.length = 4) && decide r.Nodup &&
    r.all (fun m => decide (0 < m.val) && decide (m.val < 31))) = true) (r : List M) (hr : r ∈ fam) :
    r.length = 4 ∧ r.Nodup ∧ ∀ m ∈ r, 0 < m.val ∧ m.val < 31 := by
  have h := List.all_eq_true.mp hD r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem shd_rcD : ∀ m : M, 0 < m.val → m.val < 31 → ∃ i : Fin 5, bit m i ≠ bit m 0 := by
  decide +kernel

theorem shd_rc (m m' : M) (h0 : 0 < m.val) (h1 : m.val < 31) (e : den false m = den true m') : False := by
  obtain ⟨i, hne⟩ := shd_rcD m h0 h1
  have hi := congrArg (fun S : Tab => (i, (0 : Fin 5)) ∈ S) e
  have h0' := congrArg (fun S : Tab => ((0 : Fin 5), (0 : Fin 5)) ∈ S) e
  simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false, if_true] at hi h0'
  apply hne
  rw [Bool.eq_iff_iff.mpr (Iff.of_eq hi), Bool.eq_iff_iff.mpr (Iff.of_eq h0')]

theorem shd_sel4 (r : List M) (hr : r.length = 4) (P : M → Bool) :
    ∃ w ∈ List.range 16, selM r w = r.filter P := by
  match r, hr with
  | [a,b,c,d], _ =>
    cases ha : P a <;> cases hb : P b <;> cases hc : P c <;> cases hd : P d
    · exact ⟨0, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨8, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨4, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨12, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨2, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨10, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨6, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨14, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨1, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨9, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨5, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨13, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨3, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨11, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨7, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨15, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩

theorem shared_k3 (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 28031139 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) (k3 : 3 ≤ (leaves s).length) (k7 : (leaves s).length ≤ 7) :
    False := by
  classical
  obtain ⟨r, hr, c, hc, len8, cov⟩ := shared_family t s H L v vs perm hL f nd sz
  have r4 := shd_famOK shd_rowsD r hr
  have c4 := shd_famOK shd_colsD c hc
  obtain ⟨wr, hwr, er⟩ := shd_sel4 r r4.1 (fun m => decide (den false m ∈ L))
  obtain ⟨wc, hwc, ec⟩ := shd_sel4 c c4.1 (fun m => decide (den true m ∈ L))
  have hok := sharedOK_true
  unfold sharedOK at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨hR, hC⟩, hP⟩ := hok
  have mr : r.filter (fun m => decide (den false m ∈ L)) ∈ subsR := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hR r hr) wr hwr
    rw [er] at this
    simpa using this
  have mc : c.filter (fun m => decide (den true m ∈ L)) ∈ subsC := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hC c hc) wc hwc
    rw [ec] at this
    simpa using this
  generalize hlr : r.filter (fun m => decide (den false m ∈ L)) = lr at mr
  generalize hlc : c.filter (fun m => decide (den true m ∈ L)) = lc at mc
  have hcond := List.all_eq_true.mp (List.all_eq_true.mp hP lr mr) lc mc
  have memr : ∀ m, m ∈ lr ↔ m ∈ r ∧ den false m ∈ L := by
    intro m; rw [← hlr, List.mem_filter, decide_eq_true_iff]
  have memc : ∀ m, m ∈ lc ↔ m ∈ c ∧ den true m ∈ L := by
    intro m; rw [← hlc, List.mem_filter, decide_eq_true_iff]
  have hLm : ∀ u ∈ L, ∃ x ∈ tagL lr lc, u = den x.1 x.2 := by
    intro u hu
    rcases cov u (List.mem_toFinset.mpr (List.mem_append_left _ hu)) with ⟨m, hm, e⟩ | ⟨m, hm, e⟩
    · refine ⟨(false, m), ?_, e⟩
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨m, (memr m).mpr ⟨List.mem_toFinset.mp hm, ?_⟩, rfl⟩
      rw [← e]; exact hu
    · refine ⟨(true, m), ?_, e⟩
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨m, (memc m).mpr ⟨List.mem_toFinset.mp hm, ?_⟩, rfl⟩
      rw [← e]; exact hu
  have cnt : lr.length + lc.length ≤ L.length := by
    have injr : Function.Injective (den false) := fun a b h => den_eq_row h
    have injc : Function.Injective (den true) := fun a b h => den_eq_col h
    have ndr : lr.Nodup := by rw [← hlr]; exact List.Nodup.filter _ r4.2.1
    have ndc : lc.Nodup := by rw [← hlc]; exact List.Nodup.filter _ c4.2.1
    have nd2 : (lr.map (den false) ++ lc.map (den true)).Nodup := by
      refine List.nodup_append'.mpr ⟨ndr.map injr, ndc.map injc, ?_⟩
      intro u h1 h2
      obtain ⟨m, hm, e1⟩ := List.mem_map.mp h1
      obtain ⟨m', _, e2⟩ := List.mem_map.mp h2
      have hm0 := r4.2.2 m ((memr m).mp hm).1
      exact shd_rc m m' hm0.1 hm0.2 (e1.trans e2.symm)
    have sub : lr.map (den false) ++ lc.map (den true) ⊆ L := by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
        rw [← e]; exact ((memr m).mp hm).2
      · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
        rw [← e]; exact ((memc m).mp hm).2
    have := (List.subperm_of_subset nd2 sub).length_le
    simpa using this
  have lenL : L.length + (leaves s).length = 8 := by simpa using len8
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with (h5 | hfast) | hexc
  · omega
  · have hlook := asm_fast_sound asm_factsS_ok lr lc hfast
    have hk := shared_rect t s H L (tagL lr lc) v vs perm hLm
      (fun u hu => f u (List.mem_append_right _ hu)) hlook
    omega
  · obtain ⟨wl, h4, hinst⟩ := k_exc lr lc hexc r c hr hc
      (by simp only [kSub, List.all_eq_true, decide_eq_true_eq]; exact fun m hm => ((memr m).mp hm).1)
      (by simp only [kSub, List.all_eq_true, decide_eq_true_eq]; exact fun m hm => ((memc m).mp hm).1)
    have ndL : L.Nodup := List.Nodup.sublist (List.sublist_append_left L (leaves s)) nd
    have subL : L ⊆ (tagL lr lc).map (fun e => den e.1 e.2) := by
      intro u hu
      obtain ⟨e, he, rfl⟩ := hLm u hu
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    have hL4 : L.length ≤ lr.length + lc.length := by
      have := (List.subperm_of_subset ndL subL).length_le
      simpa [tagL] using this
    have ls4 : (leaves s).length = 4 := by omega
    have lt6 : (leaves t).length = 6 := by rw [perm.length_eq]; simp only [List.length_cons]; omega
    have hs : ∀ u ∈ leaves s, ∃ x ∈ (kRest lr lc r c).map (fun e => kPrj wl (kMem e)), kAgree wl x u := by
      intro u hu
      have hu' : u ∉ L := fun h => (List.disjoint_of_nodup_append nd) h hu
      rcases cov u (List.mem_toFinset.mpr (List.mem_append_right _ hu)) with ⟨m, hm, e⟩ | ⟨m, hm, e⟩
      · refine ⟨kPrj wl (kMem (false, m)), List.mem_map.mpr ⟨(false, m), ?_, rfl⟩,
          by rw [e]; exact kAgree_den wl (false, m)⟩
        apply List.mem_append_left
        apply List.mem_map.mpr
        refine ⟨m, List.mem_filter.mpr ⟨List.mem_toFinset.mp hm, ?_⟩, rfl⟩
        have : m ∉ lr := fun h => hu' (e ▸ ((memr m).mp h).2)
        simpa using this
      · refine ⟨kPrj wl (kMem (true, m)), List.mem_map.mpr ⟨(true, m), ?_, rfl⟩,
          by rw [e]; exact kAgree_den wl (true, m)⟩
        apply List.mem_append_right
        apply List.mem_map.mpr
        refine ⟨m, List.mem_filter.mpr ⟨List.mem_toFinset.mp hm, ?_⟩, rfl⟩
        have : m ∉ lc := fun h => hu' (e ▸ ((memc m).mp h).2)
        simpa using this
    obtain ⟨x, hx, agx⟩ := kTree wl _ s hs
    rw [ls4] at hx
    rw [vs] at agx
    obtain ⟨fP, fQ⟩ := shared_fit t H L (tagL lr lc) v perm hLm
    have hfit := kFit_of wl x H agx (fun p => (unsepP (tagL lr lc)).testBit (cidx p))
      (fun p => (unsepQ (tagL lr lc)).testBit (cidx p)) fP fQ
    unfold kInst kCore at hinst
    have h6 := List.all_eq_true.mp hinst x hx
    simp only [hfit, Bool.not_true, Bool.false_or] at h6
    have ht : ∀ u ∈ leaves t, ∃ y ∈ x :: (tagL lr lc).map (fun e => kPrj wl (kMem e)), kAgree wl y u := by
      intro u hu
      rcases List.mem_cons.mp (perm.subset hu) with e | hu2
      · exact ⟨x, List.mem_cons_self .., by rw [e]; exact agx⟩
      · rcases List.mem_cons.mp hu2 with e | hu3
        · exact ⟨x, List.mem_cons_self .., by rw [e]; exact agx⟩
        · obtain ⟨e', he', rfl⟩ := hLm u hu3
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e', he', rfl⟩), kAgree_den wl e'⟩
    obtain ⟨y, hy, agy⟩ := kTree wl _ t ht
    rw [lt6] at hy
    rw [v] at agy
    have hfy := kFit_of wl y _ agy (fun p => table 28031139 p) (fun p => !table 28031139 p)
      (fun p hp => hp) (fun p hp hm => by
        rw [Set.mem_setOf_eq] at hm
        rw [hm] at hp
        exact absurd hp (by decide))
    have h7 := List.all_eq_true.mp h6 y hy
    rw [hfy] at h7
    exact absurd h7 (by decide)

def memT (x : Bool × M) (p : Cell) : Bool := bit x.2 (if x.1 then p.2 else p.1)
def getF (r c : List M) (i : Nat) : Bool × M := (tagL r c).getD i (false, 0)
def cellOf (a b : Nat) : Cell := (Fin.ofNat 5 a, Fin.ofNat 5 b)

def forcedZ (r c : List M) (p q : Cell) (i a b : Nat) : Bool :=
  decide (i < 8) &&
  (if (getF r c i).1 then
    !table 28031139 (p.1, Fin.ofNat 5 a) && table 28031139 (q.1, Fin.ofNat 5 b) &&
    onlySep c p.2 (Fin.ofNat 5 a) (getF r c i).2 && onlySep c (Fin.ofNat 5 b) q.2 (getF r c i).2
  else
    !table 28031139 (Fin.ofNat 5 a, p.2) && table 28031139 (Fin.ofNat 5 b, q.2) &&
    onlySep r p.1 (Fin.ofNat 5 a) (getF r c i).2 && onlySep r (Fin.ofNat 5 b) q.1 (getF r c i).2)

def dg (w k : Nat) : Nat := w / 8 ^ k % 8

def zwValid (r c : List M) (w : Nat) : Bool :=
  table 28031139 (cellOf (dg w 1) (dg w 2)) && !table 28031139 (cellOf (dg w 3) (dg w 4)) &&
  !(dg w 5 == dg w 8) &&
  forcedZ r c (cellOf (dg w 1) (dg w 2)) (cellOf (dg w 3) (dg w 4)) (dg w 5) (dg w 6) (dg w 7) &&
  forcedZ r c (cellOf (dg w 1) (dg w 2)) (cellOf (dg w 3) (dg w 4)) (dg w 8) (dg w 9) (dg w 10)
def zwAvoid (i j w : Nat) : Bool :=
  dg w 0 == 0 && !(dg w 5 == i) && !(dg w 5 == j) && !(dg w 8 == i) && !(dg w 8 == j)
def restF (r c : List M) (i j : Nat) : List (Bool × M) :=
  (tagL r c).filter fun e => !(e == getF r c i) && !(e == getF r c j)
def hb (op : Bool) (x y : Bool × M) (p : Cell) : Bool :=
  if op then memT x p && memT y p else memT x p || memT y p
def onlyT (Lp : List (Bool × M)) (hf : Cell → Bool) (p p2 : Cell) (e : Bool × M) : Bool :=
  !(hf p && !hf p2) && Lp.all fun e' => !(memT e' p && !memT e' p2) || e' == e

def twOK (r c : List M) (i j : Nat) (op : Bool) (w o : Nat) : Bool :=
  table 28031139 (cellOf (dg w o) (dg w (o+1))) && !table 28031139 (cellOf (dg w (o+2)) (dg w (o+3))) &&
  !table 28031139 (cellOf (dg w (o+5)) (dg w (o+6))) && table 28031139 (cellOf (dg w (o+7)) (dg w (o+8))) &&
  !table 28031139 (cellOf (dg w (o+10)) (dg w (o+11))) && table 28031139 (cellOf (dg w (o+12)) (dg w (o+13))) &&
  decide (dg w (o+4) < 8) && decide (dg w (o+9) < 8) && !(dg w (o+4) == dg w (o+9)) &&
  onlyT (restF r c i j) (hb op (getF r c i) (getF r c j)) (cellOf (dg w o) (dg w (o+1)))
    (cellOf (dg w (o+5)) (dg w (o+6))) (getF r c (dg w (o+4))) &&
  onlyT (restF r c i j) (hb op (getF r c i) (getF r c j)) (cellOf (dg w (o+7)) (dg w (o+8)))
    (cellOf (dg w (o+2)) (dg w (o+3))) (getF r c (dg w (o+4))) &&
  onlyT (restF r c i j) (hb op (getF r c i) (getF r c j)) (cellOf (dg w o) (dg w (o+1)))
    (cellOf (dg w (o+10)) (dg w (o+11))) (getF r c (dg w (o+9))) &&
  onlyT (restF r c i j) (hb op (getF r c i) (getF r c j)) (cellOf (dg w (o+12)) (dg w (o+13)))
    (cellOf (dg w (o+2)) (dg w (o+3))) (getF r c (dg w (o+9)))

def rankE (r c : List M) (i j w : Nat) : Bool :=
  dg w 0 == 1 && dg w 1 == i && dg w 2 == j && decide (3 ≤ rk (unsepP (restF r c i j)) (unsepQ (restF r c i j)))

def tlE (r c : List M) (i j w : Nat) : Bool :=
  dg w 0 == 2 && dg w 1 == i && dg w 2 == j && twOK r c i j false w 3 && twOK r c i j true w 17

def k2xData (r c : List M) (i j : Nat) (op : Bool) (wl : List Cell) (Xs : List Nat) (TP TQ : Nat) : Bool :=
  decide (Xs = kPrj wl (hb op (getF r c i) (getF r c j)) :: (restF r c i j).map fun e => kPrj wl (kMem e)) &&
  decide (TP = kPrj wl fun p => table 28031139 p) && decide (TQ = kPrj wl fun p => !table 28031139 p)

def k2xTopL (lv : List (List Nat)) (TP TQ : Nat) : Bool :=
  (List.range 7).all fun a =>
    (((lv.getD a []).filter fun x => x &&& TP == TP).all fun x =>
      ((lv.getD (6 - a) []).filter fun y => y &&& TP == TP).all fun y => !kFit (x &&& y) TP TQ) &&
    (((lv.getD a []).filter fun x => x &&& TQ == 0).all fun x =>
      ((lv.getD (6 - a) []).filter fun y => y &&& TQ == 0).all fun y => !kFit (x ||| y) TP TQ)
def k2xTop (Xs : List Nat) (TP TQ : Nat) : Bool := k2xTopL (kLvls Xs 7) TP TQ
theorem k2x_lv_succ (Xs : List Nat) (n : Nat) (l : List (List Nat)) (y : List Nat)
    (h : kLvls Xs n = l) (hy : kNext Xs l = y) : kLvls Xs (n + 1) = l ++ [y] := by
  show kLvls Xs n ++ [kNext Xs (kLvls Xs n)] = l ++ [y]
  rw [h, hy]
def k2xInst (r c : List M) (i j : Nat) (op : Bool) (d : List Cell × List Nat × Nat × Nat) : Bool :=
  k2xData r c i j op d.1 d.2.1 d.2.2.1 d.2.2.2 && k2xTop d.2.1 d.2.2.1 d.2.2.2

def k2xL : List (List M × List M × Nat × Nat × (List Cell × List Nat × Nat × Nat) × (List Cell × List Nat × Nat × Nat)) :=
  [([9, 14, 20, 26], [5, 14, 19, 26], 0, 6, ([(1, 1), (3, 1)], [3, 3, 0, 3, 0, 3, 3], 2, 1), ([(0, 0), (0, 4), (1, 0), (1, 4), (2, 0), (2, 2), (3, 4), (4, 0), (4, 4)], [67, 124, 432, 460, 181, 32, 330], 357, 154)),
  ([10, 13, 20, 25], [3, 14, 21, 26], 0, 6, ([(0, 2), (3, 2)], [3, 3, 0, 3, 0, 3, 0], 2, 1), ([(0, 0), (0, 4), (1, 0), (1, 4), (2, 0), (2, 2), (3, 4), (4, 0), (4, 4)], [76, 115, 432, 451, 149, 32, 330], 357, 154)),
  ([11, 14, 20, 25], [5, 11, 14, 18], 3, 7, ([(0, 1), (0, 3)], [3, 3, 0, 0, 0, 3, 3], 1, 2), ([(0, 0), (0, 1), (0, 3), (0, 4), (2, 2), (4, 0), (4, 2), (4, 3), (4, 4)], [266, 15, 16, 496, 113, 167, 214], 403, 108)),
  ([11, 14, 21, 24], [5, 10, 19, 22], 2, 5, ([(0, 1), (0, 4)], [3, 3, 0, 0, 0, 3, 3], 1, 2), ([(0, 0), (0, 1), (0, 3), (0, 4), (2, 3), (4, 0), (4, 2), (4, 3), (4, 4)], [150, 15, 16, 480, 97, 299, 330], 403, 108))]
def k2xG (e : List M × List M × Nat × Nat × (List Cell × List Nat × Nat × Nat) × (List Cell × List Nat × Nat × Nat)) :
    Bool :=
  k2xInst e.1 e.2.1 e.2.2.1 e.2.2.2.1 false e.2.2.2.2.1 && k2xInst e.1 e.2.1 e.2.2.1 e.2.2.2.1 true e.2.2.2.2.2
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_dF0 : k2xData [9, 14, 20, 26] [5, 14, 19, 26] 0 6 false [(1, 1), (3, 1)] [3, 3, 0, 3, 0, 3, 3] 2 1 = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF0_2 : kNext [3, 3, 0, 3, 0, 3, 3] [[3, 3, 0, 3, 0, 3, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF0_3 : kNext [3, 3, 0, 3, 0, 3, 3] [[3, 3, 0, 3, 0, 3, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF0_4 : kNext [3, 3, 0, 3, 0, 3, 3] [[3, 3, 0, 3, 0, 3, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF0_5 : kNext [3, 3, 0, 3, 0, 3, 3] [[3, 3, 0, 3, 0, 3, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF0_6 : kNext [3, 3, 0, 3, 0, 3, 3] [[3, 3, 0, 3, 0, 3, 3], [0, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF0_7 : kNext [3, 3, 0, 3, 0, 3, 3] [[3, 3, 0, 3, 0, 3, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
theorem k2x_vF0 : kLvls [3, 3, 0, 3, 0, 3, 3] 7 = [[3, 3, 0, 3, 0, 3, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3]] :=
  k2x_lv_succ _ 6 _ _ (k2x_lv_succ _ 5 _ _ (k2x_lv_succ _ 4 _ _ (k2x_lv_succ _ 3 _ _ (k2x_lv_succ _ 2 _ _ (k2x_lv_succ _ 1 _ _ (k2x_lv_succ _ 0 [] _ rfl rfl) k2x_nF0_2) k2x_nF0_3) k2x_nF0_4) k2x_nF0_5) k2x_nF0_6) k2x_nF0_7
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_tF0 : k2xTop [3, 3, 0, 3, 0, 3, 3] 2 1 = true := by
  unfold k2xTop
  rw [k2x_vF0]
  decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_dT0 : k2xData [9, 14, 20, 26] [5, 14, 19, 26] 0 6 true [(0, 0), (0, 4), (1, 0), (1, 4), (2, 0), (2, 2), (3, 4), (4, 0), (4, 4)] [67, 124, 432, 460, 181, 32, 330] 357 154 = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT0_2 : kNext [67, 124, 432, 460, 181, 32, 330] [[67, 124, 432, 460, 181, 32, 330]] = [0, 1, 32, 48, 52, 64, 66, 67, 72, 76, 99, 124, 127, 132, 176, 181, 247, 253, 256, 328, 330, 331, 362, 382, 384, 432, 437, 460, 462, 463, 492, 499, 506, 508, 509, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT0_3 : kNext [67, 124, 432, 460, 181, 32, 330] [[67, 124, 432, 460, 181, 32, 330], [0, 1, 32, 48, 52, 64, 66, 67, 72, 76, 99, 124, 127, 132, 176, 181, 247, 253, 256, 328, 330, 331, 362, 382, 384, 432, 437, 460, 462, 463, 492, 499, 506, 508, 509, 511]] = [0, 1, 4, 32, 33, 48, 52, 53, 64, 65, 66, 67, 72, 74, 75, 76, 79, 96, 98, 99, 104, 108, 112, 115, 116, 119, 120, 124, 125, 126, 127, 128, 132, 133, 164, 176, 177, 180, 181, 196, 199, 204, 243, 245, 247, 252, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 360, 362, 363, 378, 380, 382, 383, 384, 388, 416, 432, 433, 436, 437, 448, 451, 456, 458, 460, 461, 462, 463, 492, 494, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT0_4 : kNext [67, 124, 432, 460, 181, 32, 330] [[67, 124, 432, 460, 181, 32, 330], [0, 1, 32, 48, 52, 64, 66, 67, 72, 76, 99, 124, 127, 132, 176, 181, 247, 253, 256, 328, 330, 331, 362, 382, 384, 432, 437, 460, 462, 463, 492, 499, 506, 508, 509, 511], [0, 1, 4, 32, 33, 48, 52, 53, 64, 65, 66, 67, 72, 74, 75, 76, 79, 96, 98, 99, 104, 108, 112, 115, 116, 119, 120, 124, 125, 126, 127, 128, 132, 133, 164, 176, 177, 180, 181, 196, 199, 204, 243, 245, 247, 252, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 360, 362, 363, 378, 380, 382, 383, 384, 388, 416, 432, 433, 436, 437, 448, 451, 456, 458, 460, 461, 462, 463, 492, 494, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511]] = [0, 1, 4, 5, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 104, 106, 107, 108, 111, 112, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 164, 165, 176, 177, 180, 181, 192, 195, 196, 198, 199, 204, 205, 207, 228, 231, 236, 240, 241, 242, 243, 244, 245, 247, 248, 252, 253, 255, 256, 257, 288, 304, 308, 320, 322, 323, 328, 329, 330, 331, 332, 334, 335, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 416, 420, 432, 433, 436, 437, 448, 450, 451, 452, 455, 456, 458, 459, 460, 461, 462, 463, 480, 483, 488, 490, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT0_5 : kNext [67, 124, 432, 460, 181, 32, 330] [[67, 124, 432, 460, 181, 32, 330], [0, 1, 32, 48, 52, 64, 66, 67, 72, 76, 99, 124, 127, 132, 176, 181, 247, 253, 256, 328, 330, 331, 362, 382, 384, 432, 437, 460, 462, 463, 492, 499, 506, 508, 509, 511], [0, 1, 4, 32, 33, 48, 52, 53, 64, 65, 66, 67, 72, 74, 75, 76, 79, 96, 98, 99, 104, 108, 112, 115, 116, 119, 120, 124, 125, 126, 127, 128, 132, 133, 164, 176, 177, 180, 181, 196, 199, 204, 243, 245, 247, 252, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 360, 362, 363, 378, 380, 382, 383, 384, 388, 416, 432, 433, 436, 437, 448, 451, 456, 458, 460, 461, 462, 463, 492, 494, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 104, 106, 107, 108, 111, 112, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 164, 165, 176, 177, 180, 181, 192, 195, 196, 198, 199, 204, 205, 207, 228, 231, 236, 240, 241, 242, 243, 244, 245, 247, 248, 252, 253, 255, 256, 257, 288, 304, 308, 320, 322, 323, 328, 329, 330, 331, 332, 334, 335, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 416, 420, 432, 433, 436, 437, 448, 450, 451, 452, 455, 456, 458, 459, 460, 461, 462, 463, 480, 483, 488, 490, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511]] = [0, 1, 4, 5, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 204, 205, 206, 207, 224, 227, 228, 230, 231, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 288, 289, 304, 305, 308, 309, 320, 321, 322, 323, 328, 329, 330, 331, 332, 333, 334, 335, 352, 354, 355, 360, 361, 362, 363, 364, 366, 367, 368, 370, 371, 372, 374, 375, 376, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 482, 483, 484, 487, 488, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT0_6 : kNext [67, 124, 432, 460, 181, 32, 330] [[67, 124, 432, 460, 181, 32, 330], [0, 1, 32, 48, 52, 64, 66, 67, 72, 76, 99, 124, 127, 132, 176, 181, 247, 253, 256, 328, 330, 331, 362, 382, 384, 432, 437, 460, 462, 463, 492, 499, 506, 508, 509, 511], [0, 1, 4, 32, 33, 48, 52, 53, 64, 65, 66, 67, 72, 74, 75, 76, 79, 96, 98, 99, 104, 108, 112, 115, 116, 119, 120, 124, 125, 126, 127, 128, 132, 133, 164, 176, 177, 180, 181, 196, 199, 204, 243, 245, 247, 252, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 360, 362, 363, 378, 380, 382, 383, 384, 388, 416, 432, 433, 436, 437, 448, 451, 456, 458, 460, 461, 462, 463, 492, 494, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 104, 106, 107, 108, 111, 112, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 164, 165, 176, 177, 180, 181, 192, 195, 196, 198, 199, 204, 205, 207, 228, 231, 236, 240, 241, 242, 243, 244, 245, 247, 248, 252, 253, 255, 256, 257, 288, 304, 308, 320, 322, 323, 328, 329, 330, 331, 332, 334, 335, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 416, 420, 432, 433, 436, 437, 448, 450, 451, 452, 455, 456, 458, 459, 460, 461, 462, 463, 480, 483, 488, 490, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 204, 205, 206, 207, 224, 227, 228, 230, 231, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 288, 289, 304, 305, 308, 309, 320, 321, 322, 323, 328, 329, 330, 331, 332, 333, 334, 335, 352, 354, 355, 360, 361, 362, 363, 364, 366, 367, 368, 370, 371, 372, 374, 375, 376, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 482, 483, 484, 487, 488, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]] = [0, 1, 4, 5, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 224, 225, 226, 227, 228, 229, 230, 231, 232, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 288, 289, 292, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 352, 353, 354, 355, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 481, 482, 483, 484, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT0_7 : kNext [67, 124, 432, 460, 181, 32, 330] [[67, 124, 432, 460, 181, 32, 330], [0, 1, 32, 48, 52, 64, 66, 67, 72, 76, 99, 124, 127, 132, 176, 181, 247, 253, 256, 328, 330, 331, 362, 382, 384, 432, 437, 460, 462, 463, 492, 499, 506, 508, 509, 511], [0, 1, 4, 32, 33, 48, 52, 53, 64, 65, 66, 67, 72, 74, 75, 76, 79, 96, 98, 99, 104, 108, 112, 115, 116, 119, 120, 124, 125, 126, 127, 128, 132, 133, 164, 176, 177, 180, 181, 196, 199, 204, 243, 245, 247, 252, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 360, 362, 363, 378, 380, 382, 383, 384, 388, 416, 432, 433, 436, 437, 448, 451, 456, 458, 460, 461, 462, 463, 492, 494, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 104, 106, 107, 108, 111, 112, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 164, 165, 176, 177, 180, 181, 192, 195, 196, 198, 199, 204, 205, 207, 228, 231, 236, 240, 241, 242, 243, 244, 245, 247, 248, 252, 253, 255, 256, 257, 288, 304, 308, 320, 322, 323, 328, 329, 330, 331, 332, 334, 335, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 416, 420, 432, 433, 436, 437, 448, 450, 451, 452, 455, 456, 458, 459, 460, 461, 462, 463, 480, 483, 488, 490, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 204, 205, 206, 207, 224, 227, 228, 230, 231, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 288, 289, 304, 305, 308, 309, 320, 321, 322, 323, 328, 329, 330, 331, 332, 333, 334, 335, 352, 354, 355, 360, 361, 362, 363, 364, 366, 367, 368, 370, 371, 372, 374, 375, 376, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 482, 483, 484, 487, 488, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 224, 225, 226, 227, 228, 229, 230, 231, 232, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 288, 289, 292, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 352, 353, 354, 355, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 481, 482, 483, 484, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]] = [0, 1, 4, 5, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 288, 289, 292, 293, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 352, 353, 354, 355, 356, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] := by decide +kernel
theorem k2x_vT0 : kLvls [67, 124, 432, 460, 181, 32, 330] 7 = [[67, 124, 432, 460, 181, 32, 330], [0, 1, 32, 48, 52, 64, 66, 67, 72, 76, 99, 124, 127, 132, 176, 181, 247, 253, 256, 328, 330, 331, 362, 382, 384, 432, 437, 460, 462, 463, 492, 499, 506, 508, 509, 511], [0, 1, 4, 32, 33, 48, 52, 53, 64, 65, 66, 67, 72, 74, 75, 76, 79, 96, 98, 99, 104, 108, 112, 115, 116, 119, 120, 124, 125, 126, 127, 128, 132, 133, 164, 176, 177, 180, 181, 196, 199, 204, 243, 245, 247, 252, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 360, 362, 363, 378, 380, 382, 383, 384, 388, 416, 432, 433, 436, 437, 448, 451, 456, 458, 460, 461, 462, 463, 492, 494, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 104, 106, 107, 108, 111, 112, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 164, 165, 176, 177, 180, 181, 192, 195, 196, 198, 199, 204, 205, 207, 228, 231, 236, 240, 241, 242, 243, 244, 245, 247, 248, 252, 253, 255, 256, 257, 288, 304, 308, 320, 322, 323, 328, 329, 330, 331, 332, 334, 335, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 416, 420, 432, 433, 436, 437, 448, 450, 451, 452, 455, 456, 458, 459, 460, 461, 462, 463, 480, 483, 488, 490, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 204, 205, 206, 207, 224, 227, 228, 230, 231, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 288, 289, 304, 305, 308, 309, 320, 321, 322, 323, 328, 329, 330, 331, 332, 333, 334, 335, 352, 354, 355, 360, 361, 362, 363, 364, 366, 367, 368, 370, 371, 372, 374, 375, 376, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 482, 483, 484, 487, 488, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 224, 225, 226, 227, 228, 229, 230, 231, 232, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 288, 289, 292, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 352, 353, 354, 355, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 481, 482, 483, 484, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 288, 289, 292, 293, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 352, 353, 354, 355, 356, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]] :=
  k2x_lv_succ _ 6 _ _ (k2x_lv_succ _ 5 _ _ (k2x_lv_succ _ 4 _ _ (k2x_lv_succ _ 3 _ _ (k2x_lv_succ _ 2 _ _ (k2x_lv_succ _ 1 _ _ (k2x_lv_succ _ 0 [] _ rfl rfl) k2x_nT0_2) k2x_nT0_3) k2x_nT0_4) k2x_nT0_5) k2x_nT0_6) k2x_nT0_7
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_tT0 : k2xTop [67, 124, 432, 460, 181, 32, 330] 357 154 = true := by
  unfold k2xTop
  rw [k2x_vT0]
  decide +kernel
theorem k2x_g0 : k2xG ([9, 14, 20, 26], [5, 14, 19, 26], 0, 6, ([(1, 1), (3, 1)], [3, 3, 0, 3, 0, 3, 3], 2, 1), ([(0, 0), (0, 4), (1, 0), (1, 4), (2, 0), (2, 2), (3, 4), (4, 0), (4, 4)], [67, 124, 432, 460, 181, 32, 330], 357, 154)) = true := by
  simp only [k2xG, k2xInst, k2x_dF0, k2x_tF0, k2x_dT0, k2x_tT0, Bool.and_self]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_dF1 : k2xData [10, 13, 20, 25] [3, 14, 21, 26] 0 6 false [(0, 2), (3, 2)] [3, 3, 0, 3, 0, 3, 0] 2 1 = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF1_2 : kNext [3, 3, 0, 3, 0, 3, 0] [[3, 3, 0, 3, 0, 3, 0]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF1_3 : kNext [3, 3, 0, 3, 0, 3, 0] [[3, 3, 0, 3, 0, 3, 0], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF1_4 : kNext [3, 3, 0, 3, 0, 3, 0] [[3, 3, 0, 3, 0, 3, 0], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF1_5 : kNext [3, 3, 0, 3, 0, 3, 0] [[3, 3, 0, 3, 0, 3, 0], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF1_6 : kNext [3, 3, 0, 3, 0, 3, 0] [[3, 3, 0, 3, 0, 3, 0], [0, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF1_7 : kNext [3, 3, 0, 3, 0, 3, 0] [[3, 3, 0, 3, 0, 3, 0], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
theorem k2x_vF1 : kLvls [3, 3, 0, 3, 0, 3, 0] 7 = [[3, 3, 0, 3, 0, 3, 0], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3]] :=
  k2x_lv_succ _ 6 _ _ (k2x_lv_succ _ 5 _ _ (k2x_lv_succ _ 4 _ _ (k2x_lv_succ _ 3 _ _ (k2x_lv_succ _ 2 _ _ (k2x_lv_succ _ 1 _ _ (k2x_lv_succ _ 0 [] _ rfl rfl) k2x_nF1_2) k2x_nF1_3) k2x_nF1_4) k2x_nF1_5) k2x_nF1_6) k2x_nF1_7
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_tF1 : k2xTop [3, 3, 0, 3, 0, 3, 0] 2 1 = true := by
  unfold k2xTop
  rw [k2x_vF1]
  decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_dT1 : k2xData [10, 13, 20, 25] [3, 14, 21, 26] 0 6 true [(0, 0), (0, 4), (1, 0), (1, 4), (2, 0), (2, 2), (3, 4), (4, 0), (4, 4)] [76, 115, 432, 451, 149, 32, 330] 357 154 = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT1_2 : kNext [76, 115, 432, 451, 149, 32, 330] [[76, 115, 432, 451, 149, 32, 330]] = [0, 4, 17, 32, 48, 64, 66, 67, 72, 76, 108, 115, 127, 129, 144, 149, 181, 221, 247, 256, 322, 330, 334, 362, 379, 384, 432, 437, 451, 459, 463, 471, 479, 483, 499, 506, 508] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT1_3 : kNext [76, 115, 432, 451, 149, 32, 330] [[76, 115, 432, 451, 149, 32, 330], [0, 4, 17, 32, 48, 64, 66, 67, 72, 76, 108, 115, 127, 129, 144, 149, 181, 221, 247, 256, 322, 330, 334, 362, 379, 384, 432, 437, 451, 459, 463, 471, 479, 483, 499, 506, 508]] = [0, 1, 4, 16, 17, 21, 32, 36, 48, 49, 64, 66, 67, 68, 72, 74, 76, 78, 79, 81, 83, 93, 96, 98, 99, 104, 108, 112, 114, 115, 119, 123, 124, 127, 128, 129, 133, 144, 145, 148, 149, 161, 176, 181, 193, 195, 205, 213, 215, 220, 221, 243, 247, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 347, 354, 362, 366, 371, 378, 379, 383, 384, 385, 400, 405, 416, 432, 433, 436, 437, 448, 450, 451, 455, 458, 459, 460, 463, 467, 471, 474, 479, 483, 491, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT1_4 : kNext [76, 115, 432, 451, 149, 32, 330] [[76, 115, 432, 451, 149, 32, 330], [0, 4, 17, 32, 48, 64, 66, 67, 72, 76, 108, 115, 127, 129, 144, 149, 181, 221, 247, 256, 322, 330, 334, 362, 379, 384, 432, 437, 451, 459, 463, 471, 479, 483, 499, 506, 508], [0, 1, 4, 16, 17, 21, 32, 36, 48, 49, 64, 66, 67, 68, 72, 74, 76, 78, 79, 81, 83, 93, 96, 98, 99, 104, 108, 112, 114, 115, 119, 123, 124, 127, 128, 129, 133, 144, 145, 148, 149, 161, 176, 181, 193, 195, 205, 213, 215, 220, 221, 243, 247, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 347, 354, 362, 366, 371, 378, 379, 383, 384, 385, 400, 405, 416, 432, 433, 436, 437, 448, 450, 451, 455, 458, 459, 460, 463, 467, 471, 474, 479, 483, 491, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511]] = [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 87, 89, 92, 93, 95, 96, 98, 99, 100, 104, 106, 108, 110, 111, 112, 113, 114, 115, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 165, 176, 177, 180, 181, 192, 193, 195, 199, 201, 204, 205, 207, 208, 209, 210, 211, 213, 215, 216, 220, 221, 223, 225, 227, 237, 242, 243, 244, 245, 247, 252, 253, 255, 256, 260, 272, 273, 288, 304, 305, 320, 322, 323, 326, 328, 330, 331, 332, 334, 335, 339, 346, 347, 351, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 400, 401, 405, 416, 417, 432, 433, 436, 437, 448, 449, 450, 451, 455, 456, 458, 459, 460, 461, 462, 463, 466, 467, 468, 469, 471, 474, 475, 476, 477, 478, 479, 480, 482, 483, 487, 490, 491, 492, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT1_5 : kNext [76, 115, 432, 451, 149, 32, 330] [[76, 115, 432, 451, 149, 32, 330], [0, 4, 17, 32, 48, 64, 66, 67, 72, 76, 108, 115, 127, 129, 144, 149, 181, 221, 247, 256, 322, 330, 334, 362, 379, 384, 432, 437, 451, 459, 463, 471, 479, 483, 499, 506, 508], [0, 1, 4, 16, 17, 21, 32, 36, 48, 49, 64, 66, 67, 68, 72, 74, 76, 78, 79, 81, 83, 93, 96, 98, 99, 104, 108, 112, 114, 115, 119, 123, 124, 127, 128, 129, 133, 144, 145, 148, 149, 161, 176, 181, 193, 195, 205, 213, 215, 220, 221, 243, 247, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 347, 354, 362, 366, 371, 378, 379, 383, 384, 385, 400, 405, 416, 432, 433, 436, 437, 448, 450, 451, 455, 458, 459, 460, 463, 467, 471, 474, 479, 483, 491, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 87, 89, 92, 93, 95, 96, 98, 99, 100, 104, 106, 108, 110, 111, 112, 113, 114, 115, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 165, 176, 177, 180, 181, 192, 193, 195, 199, 201, 204, 205, 207, 208, 209, 210, 211, 213, 215, 216, 220, 221, 223, 225, 227, 237, 242, 243, 244, 245, 247, 252, 253, 255, 256, 260, 272, 273, 288, 304, 305, 320, 322, 323, 326, 328, 330, 331, 332, 334, 335, 339, 346, 347, 351, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 400, 401, 405, 416, 417, 432, 433, 436, 437, 448, 449, 450, 451, 455, 456, 458, 459, 460, 461, 462, 463, 466, 467, 468, 469, 471, 474, 475, 476, 477, 478, 479, 480, 482, 483, 487, 490, 491, 492, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511]] = [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 231, 233, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255, 256, 257, 260, 272, 273, 277, 288, 292, 304, 305, 308, 309, 320, 322, 323, 324, 326, 327, 328, 330, 331, 332, 334, 335, 337, 338, 339, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 354, 355, 358, 360, 362, 363, 364, 366, 367, 368, 370, 371, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 400, 401, 404, 405, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 487, 488, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT1_6 : kNext [76, 115, 432, 451, 149, 32, 330] [[76, 115, 432, 451, 149, 32, 330], [0, 4, 17, 32, 48, 64, 66, 67, 72, 76, 108, 115, 127, 129, 144, 149, 181, 221, 247, 256, 322, 330, 334, 362, 379, 384, 432, 437, 451, 459, 463, 471, 479, 483, 499, 506, 508], [0, 1, 4, 16, 17, 21, 32, 36, 48, 49, 64, 66, 67, 68, 72, 74, 76, 78, 79, 81, 83, 93, 96, 98, 99, 104, 108, 112, 114, 115, 119, 123, 124, 127, 128, 129, 133, 144, 145, 148, 149, 161, 176, 181, 193, 195, 205, 213, 215, 220, 221, 243, 247, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 347, 354, 362, 366, 371, 378, 379, 383, 384, 385, 400, 405, 416, 432, 433, 436, 437, 448, 450, 451, 455, 458, 459, 460, 463, 467, 471, 474, 479, 483, 491, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 87, 89, 92, 93, 95, 96, 98, 99, 100, 104, 106, 108, 110, 111, 112, 113, 114, 115, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 165, 176, 177, 180, 181, 192, 193, 195, 199, 201, 204, 205, 207, 208, 209, 210, 211, 213, 215, 216, 220, 221, 223, 225, 227, 237, 242, 243, 244, 245, 247, 252, 253, 255, 256, 260, 272, 273, 288, 304, 305, 320, 322, 323, 326, 328, 330, 331, 332, 334, 335, 339, 346, 347, 351, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 400, 401, 405, 416, 417, 432, 433, 436, 437, 448, 449, 450, 451, 455, 456, 458, 459, 460, 461, 462, 463, 466, 467, 468, 469, 471, 474, 475, 476, 477, 478, 479, 480, 482, 483, 487, 490, 491, 492, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 231, 233, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255, 256, 257, 260, 272, 273, 277, 288, 292, 304, 305, 308, 309, 320, 322, 323, 324, 326, 327, 328, 330, 331, 332, 334, 335, 337, 338, 339, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 354, 355, 358, 360, 362, 363, 364, 366, 367, 368, 370, 371, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 400, 401, 404, 405, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 487, 488, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]] = [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 231, 232, 233, 235, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 272, 273, 276, 277, 288, 289, 292, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 354, 355, 356, 358, 359, 360, 362, 363, 364, 366, 367, 368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 400, 401, 404, 405, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT1_7 : kNext [76, 115, 432, 451, 149, 32, 330] [[76, 115, 432, 451, 149, 32, 330], [0, 4, 17, 32, 48, 64, 66, 67, 72, 76, 108, 115, 127, 129, 144, 149, 181, 221, 247, 256, 322, 330, 334, 362, 379, 384, 432, 437, 451, 459, 463, 471, 479, 483, 499, 506, 508], [0, 1, 4, 16, 17, 21, 32, 36, 48, 49, 64, 66, 67, 68, 72, 74, 76, 78, 79, 81, 83, 93, 96, 98, 99, 104, 108, 112, 114, 115, 119, 123, 124, 127, 128, 129, 133, 144, 145, 148, 149, 161, 176, 181, 193, 195, 205, 213, 215, 220, 221, 243, 247, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 347, 354, 362, 366, 371, 378, 379, 383, 384, 385, 400, 405, 416, 432, 433, 436, 437, 448, 450, 451, 455, 458, 459, 460, 463, 467, 471, 474, 479, 483, 491, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 87, 89, 92, 93, 95, 96, 98, 99, 100, 104, 106, 108, 110, 111, 112, 113, 114, 115, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 165, 176, 177, 180, 181, 192, 193, 195, 199, 201, 204, 205, 207, 208, 209, 210, 211, 213, 215, 216, 220, 221, 223, 225, 227, 237, 242, 243, 244, 245, 247, 252, 253, 255, 256, 260, 272, 273, 288, 304, 305, 320, 322, 323, 326, 328, 330, 331, 332, 334, 335, 339, 346, 347, 351, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 400, 401, 405, 416, 417, 432, 433, 436, 437, 448, 449, 450, 451, 455, 456, 458, 459, 460, 461, 462, 463, 466, 467, 468, 469, 471, 474, 475, 476, 477, 478, 479, 480, 482, 483, 487, 490, 491, 492, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 231, 233, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255, 256, 257, 260, 272, 273, 277, 288, 292, 304, 305, 308, 309, 320, 322, 323, 324, 326, 327, 328, 330, 331, 332, 334, 335, 337, 338, 339, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 354, 355, 358, 360, 362, 363, 364, 366, 367, 368, 370, 371, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 400, 401, 404, 405, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 487, 488, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 231, 232, 233, 235, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 272, 273, 276, 277, 288, 289, 292, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 354, 355, 356, 358, 359, 360, 362, 363, 364, 366, 367, 368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 400, 401, 404, 405, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]] = [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 272, 273, 276, 277, 288, 289, 292, 293, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 400, 401, 404, 405, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] := by decide +kernel
theorem k2x_vT1 : kLvls [76, 115, 432, 451, 149, 32, 330] 7 = [[76, 115, 432, 451, 149, 32, 330], [0, 4, 17, 32, 48, 64, 66, 67, 72, 76, 108, 115, 127, 129, 144, 149, 181, 221, 247, 256, 322, 330, 334, 362, 379, 384, 432, 437, 451, 459, 463, 471, 479, 483, 499, 506, 508], [0, 1, 4, 16, 17, 21, 32, 36, 48, 49, 64, 66, 67, 68, 72, 74, 76, 78, 79, 81, 83, 93, 96, 98, 99, 104, 108, 112, 114, 115, 119, 123, 124, 127, 128, 129, 133, 144, 145, 148, 149, 161, 176, 181, 193, 195, 205, 213, 215, 220, 221, 243, 247, 253, 255, 256, 288, 304, 322, 323, 328, 330, 331, 332, 334, 347, 354, 362, 366, 371, 378, 379, 383, 384, 385, 400, 405, 416, 432, 433, 436, 437, 448, 450, 451, 455, 458, 459, 460, 463, 467, 471, 474, 479, 483, 491, 495, 496, 498, 499, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 87, 89, 92, 93, 95, 96, 98, 99, 100, 104, 106, 108, 110, 111, 112, 113, 114, 115, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 165, 176, 177, 180, 181, 192, 193, 195, 199, 201, 204, 205, 207, 208, 209, 210, 211, 213, 215, 216, 220, 221, 223, 225, 227, 237, 242, 243, 244, 245, 247, 252, 253, 255, 256, 260, 272, 273, 288, 304, 305, 320, 322, 323, 326, 328, 330, 331, 332, 334, 335, 339, 346, 347, 351, 354, 355, 360, 362, 363, 364, 366, 370, 371, 376, 378, 379, 380, 382, 383, 384, 385, 388, 389, 400, 401, 405, 416, 417, 432, 433, 436, 437, 448, 449, 450, 451, 455, 456, 458, 459, 460, 461, 462, 463, 466, 467, 468, 469, 471, 474, 475, 476, 477, 478, 479, 480, 482, 483, 487, 490, 491, 492, 495, 496, 497, 498, 499, 500, 501, 503, 504, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 231, 233, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255, 256, 257, 260, 272, 273, 277, 288, 292, 304, 305, 308, 309, 320, 322, 323, 324, 326, 327, 328, 330, 331, 332, 334, 335, 337, 338, 339, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 354, 355, 358, 360, 362, 363, 364, 366, 367, 368, 370, 371, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 400, 401, 404, 405, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 487, 488, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 231, 232, 233, 235, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 272, 273, 276, 277, 288, 289, 292, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 354, 355, 356, 358, 359, 360, 362, 363, 364, 366, 367, 368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 400, 401, 404, 405, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511], [0, 1, 4, 5, 16, 17, 20, 21, 32, 33, 36, 37, 48, 49, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 144, 145, 148, 149, 160, 161, 164, 165, 176, 177, 180, 181, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 260, 261, 272, 273, 276, 277, 288, 289, 292, 293, 304, 305, 308, 309, 320, 321, 322, 323, 324, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 400, 401, 404, 405, 416, 417, 420, 421, 432, 433, 436, 437, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]] :=
  k2x_lv_succ _ 6 _ _ (k2x_lv_succ _ 5 _ _ (k2x_lv_succ _ 4 _ _ (k2x_lv_succ _ 3 _ _ (k2x_lv_succ _ 2 _ _ (k2x_lv_succ _ 1 _ _ (k2x_lv_succ _ 0 [] _ rfl rfl) k2x_nT1_2) k2x_nT1_3) k2x_nT1_4) k2x_nT1_5) k2x_nT1_6) k2x_nT1_7
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_tT1 : k2xTop [76, 115, 432, 451, 149, 32, 330] 357 154 = true := by
  unfold k2xTop
  rw [k2x_vT1]
  decide +kernel
theorem k2x_g1 : k2xG ([10, 13, 20, 25], [3, 14, 21, 26], 0, 6, ([(0, 2), (3, 2)], [3, 3, 0, 3, 0, 3, 0], 2, 1), ([(0, 0), (0, 4), (1, 0), (1, 4), (2, 0), (2, 2), (3, 4), (4, 0), (4, 4)], [76, 115, 432, 451, 149, 32, 330], 357, 154)) = true := by
  simp only [k2xG, k2xInst, k2x_dF1, k2x_tF1, k2x_dT1, k2x_tT1, Bool.and_self]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_dF2 : k2xData [11, 14, 20, 25] [5, 11, 14, 18] 3 7 false [(0, 1), (0, 3)] [3, 3, 0, 0, 0, 3, 3] 1 2 = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF2_2 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF2_3 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF2_4 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF2_5 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF2_6 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF2_7 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
theorem k2x_vF2 : kLvls [3, 3, 0, 0, 0, 3, 3] 7 = [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3]] :=
  k2x_lv_succ _ 6 _ _ (k2x_lv_succ _ 5 _ _ (k2x_lv_succ _ 4 _ _ (k2x_lv_succ _ 3 _ _ (k2x_lv_succ _ 2 _ _ (k2x_lv_succ _ 1 _ _ (k2x_lv_succ _ 0 [] _ rfl rfl) k2x_nF2_2) k2x_nF2_3) k2x_nF2_4) k2x_nF2_5) k2x_nF2_6) k2x_nF2_7
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_tF2 : k2xTop [3, 3, 0, 0, 0, 3, 3] 1 2 = true := by
  unfold k2xTop
  rw [k2x_vF2]
  decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_dT2 : k2xData [11, 14, 20, 25] [5, 11, 14, 18] 3 7 true [(0, 0), (0, 1), (0, 3), (0, 4), (2, 2), (4, 0), (4, 2), (4, 3), (4, 4)] [266, 15, 16, 496, 113, 167, 214] 403 108 = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT2_2 : kNext [266, 15, 16, 496, 113, 167, 214] [[266, 15, 16, 496, 113, 167, 214]] = [0, 1, 2, 6, 7, 10, 15, 16, 31, 33, 80, 112, 113, 127, 134, 160, 167, 175, 183, 208, 214, 223, 247, 256, 266, 271, 282, 379, 431, 478, 496, 497, 502, 503, 506, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT2_3 : kNext [266, 15, 16, 496, 113, 167, 214] [[266, 15, 16, 496, 113, 167, 214], [0, 1, 2, 6, 7, 10, 15, 16, 31, 33, 80, 112, 113, 127, 134, 160, 167, 175, 183, 208, 214, 223, 247, 256, 266, 271, 282, 379, 431, 478, 496, 497, 502, 503, 506, 511]] = [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 31, 32, 33, 35, 39, 47, 49, 80, 81, 82, 86, 95, 112, 113, 115, 119, 123, 127, 128, 134, 135, 143, 150, 160, 161, 162, 166, 167, 175, 176, 183, 191, 208, 210, 214, 215, 222, 223, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 287, 299, 346, 368, 369, 378, 379, 383, 398, 416, 423, 426, 431, 447, 464, 470, 474, 478, 479, 496, 497, 498, 502, 503, 506, 507, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT2_4 : kNext [266, 15, 16, 496, 113, 167, 214] [[266, 15, 16, 496, 113, 167, 214], [0, 1, 2, 6, 7, 10, 15, 16, 31, 33, 80, 112, 113, 127, 134, 160, 167, 175, 183, 208, 214, 223, 247, 256, 266, 271, 282, 379, 431, 478, 496, 497, 502, 503, 506, 511], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 31, 32, 33, 35, 39, 47, 49, 80, 81, 82, 86, 95, 112, 113, 115, 119, 123, 127, 128, 134, 135, 143, 150, 160, 161, 162, 166, 167, 175, 176, 183, 191, 208, 210, 214, 215, 222, 223, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 287, 299, 346, 368, 369, 378, 379, 383, 398, 416, 423, 426, 431, 447, 464, 470, 474, 478, 479, 496, 497, 498, 502, 503, 506, 507, 510, 511]] = [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 55, 63, 80, 81, 82, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 127, 128, 130, 134, 135, 142, 143, 144, 150, 151, 159, 160, 161, 162, 163, 166, 167, 170, 175, 176, 177, 178, 182, 183, 191, 208, 209, 210, 214, 215, 218, 222, 223, 240, 241, 242, 243, 246, 247, 255, 256, 257, 258, 262, 263, 266, 267, 270, 271, 272, 274, 282, 283, 286, 287, 288, 289, 298, 299, 303, 315, 336, 346, 347, 350, 351, 368, 369, 370, 371, 378, 379, 383, 384, 390, 394, 398, 399, 414, 416, 417, 422, 423, 426, 427, 430, 431, 432, 439, 442, 447, 464, 470, 474, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT2_5 : kNext [266, 15, 16, 496, 113, 167, 214] [[266, 15, 16, 496, 113, 167, 214], [0, 1, 2, 6, 7, 10, 15, 16, 31, 33, 80, 112, 113, 127, 134, 160, 167, 175, 183, 208, 214, 223, 247, 256, 266, 271, 282, 379, 431, 478, 496, 497, 502, 503, 506, 511], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 31, 32, 33, 35, 39, 47, 49, 80, 81, 82, 86, 95, 112, 113, 115, 119, 123, 127, 128, 134, 135, 143, 150, 160, 161, 162, 166, 167, 175, 176, 183, 191, 208, 210, 214, 215, 222, 223, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 287, 299, 346, 368, 369, 378, 379, 383, 398, 416, 423, 426, 431, 447, 464, 470, 474, 478, 479, 496, 497, 498, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 55, 63, 80, 81, 82, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 127, 128, 130, 134, 135, 142, 143, 144, 150, 151, 159, 160, 161, 162, 163, 166, 167, 170, 175, 176, 177, 178, 182, 183, 191, 208, 209, 210, 214, 215, 218, 222, 223, 240, 241, 242, 243, 246, 247, 255, 256, 257, 258, 262, 263, 266, 267, 270, 271, 272, 274, 282, 283, 286, 287, 288, 289, 298, 299, 303, 315, 336, 346, 347, 350, 351, 368, 369, 370, 371, 378, 379, 383, 384, 390, 394, 398, 399, 414, 416, 417, 422, 423, 426, 427, 430, 431, 432, 439, 442, 447, 464, 470, 474, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511]] = [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 47, 48, 49, 50, 51, 55, 59, 63, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 134, 135, 138, 142, 143, 144, 146, 150, 151, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 191, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 295, 298, 299, 303, 304, 305, 314, 315, 319, 336, 337, 338, 342, 346, 347, 350, 351, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 390, 391, 394, 398, 399, 400, 406, 410, 414, 415, 416, 417, 418, 422, 423, 426, 427, 430, 431, 432, 433, 438, 439, 442, 443, 446, 447, 464, 465, 466, 470, 471, 474, 475, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT2_6 : kNext [266, 15, 16, 496, 113, 167, 214] [[266, 15, 16, 496, 113, 167, 214], [0, 1, 2, 6, 7, 10, 15, 16, 31, 33, 80, 112, 113, 127, 134, 160, 167, 175, 183, 208, 214, 223, 247, 256, 266, 271, 282, 379, 431, 478, 496, 497, 502, 503, 506, 511], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 31, 32, 33, 35, 39, 47, 49, 80, 81, 82, 86, 95, 112, 113, 115, 119, 123, 127, 128, 134, 135, 143, 150, 160, 161, 162, 166, 167, 175, 176, 183, 191, 208, 210, 214, 215, 222, 223, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 287, 299, 346, 368, 369, 378, 379, 383, 398, 416, 423, 426, 431, 447, 464, 470, 474, 478, 479, 496, 497, 498, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 55, 63, 80, 81, 82, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 127, 128, 130, 134, 135, 142, 143, 144, 150, 151, 159, 160, 161, 162, 163, 166, 167, 170, 175, 176, 177, 178, 182, 183, 191, 208, 209, 210, 214, 215, 218, 222, 223, 240, 241, 242, 243, 246, 247, 255, 256, 257, 258, 262, 263, 266, 267, 270, 271, 272, 274, 282, 283, 286, 287, 288, 289, 298, 299, 303, 315, 336, 346, 347, 350, 351, 368, 369, 370, 371, 378, 379, 383, 384, 390, 394, 398, 399, 414, 416, 417, 422, 423, 426, 427, 430, 431, 432, 439, 442, 447, 464, 470, 474, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 47, 48, 49, 50, 51, 55, 59, 63, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 134, 135, 138, 142, 143, 144, 146, 150, 151, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 191, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 295, 298, 299, 303, 304, 305, 314, 315, 319, 336, 337, 338, 342, 346, 347, 350, 351, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 390, 391, 394, 398, 399, 400, 406, 410, 414, 415, 416, 417, 418, 422, 423, 426, 427, 430, 431, 432, 433, 438, 439, 442, 443, 446, 447, 464, 465, 466, 470, 471, 474, 475, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511]] = [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 63, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 150, 151, 154, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 187, 190, 191, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 275, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 311, 314, 315, 319, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 391, 394, 395, 398, 399, 400, 406, 407, 410, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 438, 439, 442, 443, 446, 447, 464, 465, 466, 470, 471, 474, 475, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT2_7 : kNext [266, 15, 16, 496, 113, 167, 214] [[266, 15, 16, 496, 113, 167, 214], [0, 1, 2, 6, 7, 10, 15, 16, 31, 33, 80, 112, 113, 127, 134, 160, 167, 175, 183, 208, 214, 223, 247, 256, 266, 271, 282, 379, 431, 478, 496, 497, 502, 503, 506, 511], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 31, 32, 33, 35, 39, 47, 49, 80, 81, 82, 86, 95, 112, 113, 115, 119, 123, 127, 128, 134, 135, 143, 150, 160, 161, 162, 166, 167, 175, 176, 183, 191, 208, 210, 214, 215, 222, 223, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 287, 299, 346, 368, 369, 378, 379, 383, 398, 416, 423, 426, 431, 447, 464, 470, 474, 478, 479, 496, 497, 498, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 55, 63, 80, 81, 82, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 127, 128, 130, 134, 135, 142, 143, 144, 150, 151, 159, 160, 161, 162, 163, 166, 167, 170, 175, 176, 177, 178, 182, 183, 191, 208, 209, 210, 214, 215, 218, 222, 223, 240, 241, 242, 243, 246, 247, 255, 256, 257, 258, 262, 263, 266, 267, 270, 271, 272, 274, 282, 283, 286, 287, 288, 289, 298, 299, 303, 315, 336, 346, 347, 350, 351, 368, 369, 370, 371, 378, 379, 383, 384, 390, 394, 398, 399, 414, 416, 417, 422, 423, 426, 427, 430, 431, 432, 439, 442, 447, 464, 470, 474, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 47, 48, 49, 50, 51, 55, 59, 63, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 134, 135, 138, 142, 143, 144, 146, 150, 151, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 191, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 295, 298, 299, 303, 304, 305, 314, 315, 319, 336, 337, 338, 342, 346, 347, 350, 351, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 390, 391, 394, 398, 399, 400, 406, 410, 414, 415, 416, 417, 418, 422, 423, 426, 427, 430, 431, 432, 433, 438, 439, 442, 443, 446, 447, 464, 465, 466, 470, 471, 474, 475, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 63, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 150, 151, 154, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 187, 190, 191, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 275, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 311, 314, 315, 319, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 391, 394, 395, 398, 399, 400, 406, 407, 410, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 438, 439, 442, 443, 446, 447, 464, 465, 466, 470, 471, 474, 475, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511]] = [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 62, 63, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 147, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 187, 190, 191, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 275, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 311, 314, 315, 318, 319, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 391, 394, 395, 398, 399, 400, 401, 402, 406, 407, 410, 411, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 435, 438, 439, 442, 443, 446, 447, 464, 465, 466, 467, 470, 471, 474, 475, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511] := by decide +kernel
theorem k2x_vT2 : kLvls [266, 15, 16, 496, 113, 167, 214] 7 = [[266, 15, 16, 496, 113, 167, 214], [0, 1, 2, 6, 7, 10, 15, 16, 31, 33, 80, 112, 113, 127, 134, 160, 167, 175, 183, 208, 214, 223, 247, 256, 266, 271, 282, 379, 431, 478, 496, 497, 502, 503, 506, 511], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 31, 32, 33, 35, 39, 47, 49, 80, 81, 82, 86, 95, 112, 113, 115, 119, 123, 127, 128, 134, 135, 143, 150, 160, 161, 162, 166, 167, 175, 176, 183, 191, 208, 210, 214, 215, 222, 223, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 287, 299, 346, 368, 369, 378, 379, 383, 398, 416, 423, 426, 431, 447, 464, 470, 474, 478, 479, 496, 497, 498, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 55, 63, 80, 81, 82, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 127, 128, 130, 134, 135, 142, 143, 144, 150, 151, 159, 160, 161, 162, 163, 166, 167, 170, 175, 176, 177, 178, 182, 183, 191, 208, 209, 210, 214, 215, 218, 222, 223, 240, 241, 242, 243, 246, 247, 255, 256, 257, 258, 262, 263, 266, 267, 270, 271, 272, 274, 282, 283, 286, 287, 288, 289, 298, 299, 303, 315, 336, 346, 347, 350, 351, 368, 369, 370, 371, 378, 379, 383, 384, 390, 394, 398, 399, 414, 416, 417, 422, 423, 426, 427, 430, 431, 432, 439, 442, 447, 464, 470, 474, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 47, 48, 49, 50, 51, 55, 59, 63, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 134, 135, 138, 142, 143, 144, 146, 150, 151, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 191, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 295, 298, 299, 303, 304, 305, 314, 315, 319, 336, 337, 338, 342, 346, 347, 350, 351, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 390, 391, 394, 398, 399, 400, 406, 410, 414, 415, 416, 417, 418, 422, 423, 426, 427, 430, 431, 432, 433, 438, 439, 442, 443, 446, 447, 464, 465, 466, 470, 471, 474, 475, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 63, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 150, 151, 154, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 187, 190, 191, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 275, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 311, 314, 315, 319, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 391, 394, 395, 398, 399, 400, 406, 407, 410, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 438, 439, 442, 443, 446, 447, 464, 465, 466, 470, 471, 474, 475, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 62, 63, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 147, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 187, 190, 191, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 275, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 311, 314, 315, 318, 319, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 391, 394, 395, 398, 399, 400, 401, 402, 406, 407, 410, 411, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 435, 438, 439, 442, 443, 446, 447, 464, 465, 466, 467, 470, 471, 474, 475, 478, 479, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511]] :=
  k2x_lv_succ _ 6 _ _ (k2x_lv_succ _ 5 _ _ (k2x_lv_succ _ 4 _ _ (k2x_lv_succ _ 3 _ _ (k2x_lv_succ _ 2 _ _ (k2x_lv_succ _ 1 _ _ (k2x_lv_succ _ 0 [] _ rfl rfl) k2x_nT2_2) k2x_nT2_3) k2x_nT2_4) k2x_nT2_5) k2x_nT2_6) k2x_nT2_7
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_tT2 : k2xTop [266, 15, 16, 496, 113, 167, 214] 403 108 = true := by
  unfold k2xTop
  rw [k2x_vT2]
  decide +kernel
theorem k2x_g2 : k2xG ([11, 14, 20, 25], [5, 11, 14, 18], 3, 7, ([(0, 1), (0, 3)], [3, 3, 0, 0, 0, 3, 3], 1, 2), ([(0, 0), (0, 1), (0, 3), (0, 4), (2, 2), (4, 0), (4, 2), (4, 3), (4, 4)], [266, 15, 16, 496, 113, 167, 214], 403, 108)) = true := by
  simp only [k2xG, k2xInst, k2x_dF2, k2x_tF2, k2x_dT2, k2x_tT2, Bool.and_self]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_dF3 : k2xData [11, 14, 21, 24] [5, 10, 19, 22] 2 5 false [(0, 1), (0, 4)] [3, 3, 0, 0, 0, 3, 3] 1 2 = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF3_2 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF3_3 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF3_4 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF3_5 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF3_6 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nF3_7 : kNext [3, 3, 0, 0, 0, 3, 3] [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3]] = [0, 3] := by decide +kernel
theorem k2x_vF3 : kLvls [3, 3, 0, 0, 0, 3, 3] 7 = [[3, 3, 0, 0, 0, 3, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3], [0, 3]] :=
  k2x_lv_succ _ 6 _ _ (k2x_lv_succ _ 5 _ _ (k2x_lv_succ _ 4 _ _ (k2x_lv_succ _ 3 _ _ (k2x_lv_succ _ 2 _ _ (k2x_lv_succ _ 1 _ _ (k2x_lv_succ _ 0 [] _ rfl rfl) k2x_nF3_2) k2x_nF3_3) k2x_nF3_4) k2x_nF3_5) k2x_nF3_6) k2x_nF3_7
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_tF3 : k2xTop [3, 3, 0, 0, 0, 3, 3] 1 2 = true := by
  unfold k2xTop
  rw [k2x_vF3]
  decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_dT3 : k2xData [11, 14, 21, 24] [5, 10, 19, 22] 2 5 true [(0, 0), (0, 1), (0, 3), (0, 4), (2, 3), (4, 0), (4, 2), (4, 3), (4, 4)] [150, 15, 16, 480, 97, 299, 330] 403 108 = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT3_2 : kNext [150, 15, 16, 480, 97, 299, 330] [[150, 15, 16, 480, 97, 299, 330]] = [0, 1, 2, 6, 10, 11, 15, 16, 31, 33, 64, 96, 97, 111, 113, 128, 150, 159, 247, 266, 288, 299, 303, 315, 320, 330, 335, 346, 363, 447, 478, 480, 481, 490, 491, 495, 496, 502] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT3_3 : kNext [150, 15, 16, 480, 97, 299, 330] [[150, 15, 16, 480, 97, 299, 330], [0, 1, 2, 6, 10, 11, 15, 16, 31, 33, 64, 96, 97, 111, 113, 128, 150, 159, 247, 266, 288, 299, 303, 315, 320, 330, 335, 346, 363, 447, 478, 480, 481, 490, 491, 495, 496, 502]] = [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 26, 27, 31, 32, 33, 35, 43, 47, 49, 64, 65, 66, 74, 79, 80, 96, 97, 99, 103, 107, 111, 112, 113, 127, 128, 130, 134, 143, 144, 150, 151, 158, 159, 183, 214, 224, 225, 246, 247, 255, 256, 266, 267, 271, 282, 288, 289, 290, 298, 299, 303, 304, 315, 319, 320, 322, 330, 331, 334, 335, 336, 346, 351, 352, 353, 362, 363, 367, 379, 414, 416, 427, 438, 447, 448, 458, 470, 478, 479, 480, 481, 482, 486, 490, 491, 495, 496, 497, 502, 503, 506, 507, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT3_4 : kNext [150, 15, 16, 480, 97, 299, 330] [[150, 15, 16, 480, 97, 299, 330], [0, 1, 2, 6, 10, 11, 15, 16, 31, 33, 64, 96, 97, 111, 113, 128, 150, 159, 247, 266, 288, 299, 303, 315, 320, 330, 335, 346, 363, 447, 478, 480, 481, 490, 491, 495, 496, 502], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 26, 27, 31, 32, 33, 35, 43, 47, 49, 64, 65, 66, 74, 79, 80, 96, 97, 99, 103, 107, 111, 112, 113, 127, 128, 130, 134, 143, 144, 150, 151, 158, 159, 183, 214, 224, 225, 246, 247, 255, 256, 266, 267, 271, 282, 288, 289, 290, 298, 299, 303, 304, 315, 319, 320, 322, 330, 331, 334, 335, 336, 346, 351, 352, 353, 362, 363, 367, 379, 414, 416, 427, 438, 447, 448, 458, 470, 478, 479, 480, 481, 482, 486, 490, 491, 495, 496, 497, 502, 503, 506, 507, 510, 511]] = [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 59, 63, 64, 65, 66, 70, 71, 74, 75, 78, 79, 80, 81, 82, 90, 95, 96, 97, 98, 99, 102, 103, 106, 107, 111, 112, 113, 115, 119, 123, 127, 128, 129, 130, 134, 138, 139, 143, 144, 146, 150, 151, 158, 159, 160, 161, 182, 183, 191, 192, 214, 215, 222, 223, 224, 225, 226, 227, 231, 239, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 283, 287, 288, 289, 290, 291, 294, 298, 299, 303, 304, 305, 306, 314, 315, 319, 320, 321, 322, 326, 330, 331, 334, 335, 336, 338, 346, 347, 350, 351, 352, 353, 354, 355, 362, 363, 367, 368, 369, 378, 379, 383, 384, 394, 406, 414, 415, 416, 417, 426, 427, 431, 432, 438, 439, 443, 446, 447, 448, 458, 462, 463, 464, 470, 474, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 502, 503, 506, 507, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT3_5 : kNext [150, 15, 16, 480, 97, 299, 330] [[150, 15, 16, 480, 97, 299, 330], [0, 1, 2, 6, 10, 11, 15, 16, 31, 33, 64, 96, 97, 111, 113, 128, 150, 159, 247, 266, 288, 299, 303, 315, 320, 330, 335, 346, 363, 447, 478, 480, 481, 490, 491, 495, 496, 502], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 26, 27, 31, 32, 33, 35, 43, 47, 49, 64, 65, 66, 74, 79, 80, 96, 97, 99, 103, 107, 111, 112, 113, 127, 128, 130, 134, 143, 144, 150, 151, 158, 159, 183, 214, 224, 225, 246, 247, 255, 256, 266, 267, 271, 282, 288, 289, 290, 298, 299, 303, 304, 315, 319, 320, 322, 330, 331, 334, 335, 336, 346, 351, 352, 353, 362, 363, 367, 379, 414, 416, 427, 438, 447, 448, 458, 470, 478, 479, 480, 481, 482, 486, 490, 491, 495, 496, 497, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 59, 63, 64, 65, 66, 70, 71, 74, 75, 78, 79, 80, 81, 82, 90, 95, 96, 97, 98, 99, 102, 103, 106, 107, 111, 112, 113, 115, 119, 123, 127, 128, 129, 130, 134, 138, 139, 143, 144, 146, 150, 151, 158, 159, 160, 161, 182, 183, 191, 192, 214, 215, 222, 223, 224, 225, 226, 227, 231, 239, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 283, 287, 288, 289, 290, 291, 294, 298, 299, 303, 304, 305, 306, 314, 315, 319, 320, 321, 322, 326, 330, 331, 334, 335, 336, 338, 346, 347, 350, 351, 352, 353, 354, 355, 362, 363, 367, 368, 369, 378, 379, 383, 384, 394, 406, 414, 415, 416, 417, 426, 427, 431, 432, 438, 439, 443, 446, 447, 448, 458, 462, 463, 464, 470, 474, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 502, 503, 506, 507, 510, 511]] = [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 47, 48, 49, 50, 51, 55, 59, 63, 64, 65, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 167, 171, 175, 176, 177, 182, 183, 191, 192, 193, 194, 198, 202, 207, 208, 214, 215, 222, 223, 224, 225, 226, 227, 230, 231, 234, 235, 239, 240, 241, 242, 243, 246, 247, 254, 255, 256, 257, 258, 262, 266, 267, 270, 271, 272, 274, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 314, 315, 319, 320, 321, 322, 323, 326, 327, 330, 331, 334, 335, 336, 337, 338, 342, 346, 347, 350, 351, 352, 353, 354, 355, 358, 359, 362, 363, 366, 367, 368, 369, 370, 371, 378, 379, 383, 384, 394, 395, 398, 399, 400, 406, 410, 414, 415, 416, 417, 418, 422, 426, 427, 431, 432, 433, 438, 439, 442, 443, 446, 447, 448, 449, 450, 454, 458, 459, 462, 463, 464, 470, 471, 474, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT3_6 : kNext [150, 15, 16, 480, 97, 299, 330] [[150, 15, 16, 480, 97, 299, 330], [0, 1, 2, 6, 10, 11, 15, 16, 31, 33, 64, 96, 97, 111, 113, 128, 150, 159, 247, 266, 288, 299, 303, 315, 320, 330, 335, 346, 363, 447, 478, 480, 481, 490, 491, 495, 496, 502], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 26, 27, 31, 32, 33, 35, 43, 47, 49, 64, 65, 66, 74, 79, 80, 96, 97, 99, 103, 107, 111, 112, 113, 127, 128, 130, 134, 143, 144, 150, 151, 158, 159, 183, 214, 224, 225, 246, 247, 255, 256, 266, 267, 271, 282, 288, 289, 290, 298, 299, 303, 304, 315, 319, 320, 322, 330, 331, 334, 335, 336, 346, 351, 352, 353, 362, 363, 367, 379, 414, 416, 427, 438, 447, 448, 458, 470, 478, 479, 480, 481, 482, 486, 490, 491, 495, 496, 497, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 59, 63, 64, 65, 66, 70, 71, 74, 75, 78, 79, 80, 81, 82, 90, 95, 96, 97, 98, 99, 102, 103, 106, 107, 111, 112, 113, 115, 119, 123, 127, 128, 129, 130, 134, 138, 139, 143, 144, 146, 150, 151, 158, 159, 160, 161, 182, 183, 191, 192, 214, 215, 222, 223, 224, 225, 226, 227, 231, 239, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 283, 287, 288, 289, 290, 291, 294, 298, 299, 303, 304, 305, 306, 314, 315, 319, 320, 321, 322, 326, 330, 331, 334, 335, 336, 338, 346, 347, 350, 351, 352, 353, 354, 355, 362, 363, 367, 368, 369, 378, 379, 383, 384, 394, 406, 414, 415, 416, 417, 426, 427, 431, 432, 438, 439, 443, 446, 447, 448, 458, 462, 463, 464, 470, 474, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 47, 48, 49, 50, 51, 55, 59, 63, 64, 65, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 167, 171, 175, 176, 177, 182, 183, 191, 192, 193, 194, 198, 202, 207, 208, 214, 215, 222, 223, 224, 225, 226, 227, 230, 231, 234, 235, 239, 240, 241, 242, 243, 246, 247, 254, 255, 256, 257, 258, 262, 266, 267, 270, 271, 272, 274, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 314, 315, 319, 320, 321, 322, 323, 326, 327, 330, 331, 334, 335, 336, 337, 338, 342, 346, 347, 350, 351, 352, 353, 354, 355, 358, 359, 362, 363, 366, 367, 368, 369, 370, 371, 378, 379, 383, 384, 394, 395, 398, 399, 400, 406, 410, 414, 415, 416, 417, 418, 422, 426, 427, 431, 432, 433, 438, 439, 442, 443, 446, 447, 448, 449, 450, 454, 458, 459, 462, 463, 464, 470, 471, 474, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511]] = [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 63, 64, 65, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 147, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 175, 176, 177, 178, 179, 182, 183, 187, 190, 191, 192, 193, 194, 195, 198, 199, 202, 203, 206, 207, 208, 209, 210, 214, 215, 218, 222, 223, 224, 225, 226, 227, 230, 231, 234, 235, 238, 239, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 278, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 311, 314, 315, 318, 319, 320, 321, 322, 323, 326, 327, 330, 331, 334, 335, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 352, 353, 354, 355, 358, 359, 362, 363, 366, 367, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 394, 395, 398, 399, 400, 406, 407, 410, 411, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 438, 439, 442, 443, 446, 447, 448, 449, 450, 454, 455, 458, 459, 462, 463, 464, 465, 466, 470, 471, 474, 475, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511] := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_nT3_7 : kNext [150, 15, 16, 480, 97, 299, 330] [[150, 15, 16, 480, 97, 299, 330], [0, 1, 2, 6, 10, 11, 15, 16, 31, 33, 64, 96, 97, 111, 113, 128, 150, 159, 247, 266, 288, 299, 303, 315, 320, 330, 335, 346, 363, 447, 478, 480, 481, 490, 491, 495, 496, 502], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 26, 27, 31, 32, 33, 35, 43, 47, 49, 64, 65, 66, 74, 79, 80, 96, 97, 99, 103, 107, 111, 112, 113, 127, 128, 130, 134, 143, 144, 150, 151, 158, 159, 183, 214, 224, 225, 246, 247, 255, 256, 266, 267, 271, 282, 288, 289, 290, 298, 299, 303, 304, 315, 319, 320, 322, 330, 331, 334, 335, 336, 346, 351, 352, 353, 362, 363, 367, 379, 414, 416, 427, 438, 447, 448, 458, 470, 478, 479, 480, 481, 482, 486, 490, 491, 495, 496, 497, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 59, 63, 64, 65, 66, 70, 71, 74, 75, 78, 79, 80, 81, 82, 90, 95, 96, 97, 98, 99, 102, 103, 106, 107, 111, 112, 113, 115, 119, 123, 127, 128, 129, 130, 134, 138, 139, 143, 144, 146, 150, 151, 158, 159, 160, 161, 182, 183, 191, 192, 214, 215, 222, 223, 224, 225, 226, 227, 231, 239, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 283, 287, 288, 289, 290, 291, 294, 298, 299, 303, 304, 305, 306, 314, 315, 319, 320, 321, 322, 326, 330, 331, 334, 335, 336, 338, 346, 347, 350, 351, 352, 353, 354, 355, 362, 363, 367, 368, 369, 378, 379, 383, 384, 394, 406, 414, 415, 416, 417, 426, 427, 431, 432, 438, 439, 443, 446, 447, 448, 458, 462, 463, 464, 470, 474, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 47, 48, 49, 50, 51, 55, 59, 63, 64, 65, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 167, 171, 175, 176, 177, 182, 183, 191, 192, 193, 194, 198, 202, 207, 208, 214, 215, 222, 223, 224, 225, 226, 227, 230, 231, 234, 235, 239, 240, 241, 242, 243, 246, 247, 254, 255, 256, 257, 258, 262, 266, 267, 270, 271, 272, 274, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 314, 315, 319, 320, 321, 322, 323, 326, 327, 330, 331, 334, 335, 336, 337, 338, 342, 346, 347, 350, 351, 352, 353, 354, 355, 358, 359, 362, 363, 366, 367, 368, 369, 370, 371, 378, 379, 383, 384, 394, 395, 398, 399, 400, 406, 410, 414, 415, 416, 417, 418, 422, 426, 427, 431, 432, 433, 438, 439, 442, 443, 446, 447, 448, 449, 450, 454, 458, 459, 462, 463, 464, 470, 471, 474, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 63, 64, 65, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 147, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 175, 176, 177, 178, 179, 182, 183, 187, 190, 191, 192, 193, 194, 195, 198, 199, 202, 203, 206, 207, 208, 209, 210, 214, 215, 218, 222, 223, 224, 225, 226, 227, 230, 231, 234, 235, 238, 239, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 278, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 311, 314, 315, 318, 319, 320, 321, 322, 323, 326, 327, 330, 331, 334, 335, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 352, 353, 354, 355, 358, 359, 362, 363, 366, 367, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 394, 395, 398, 399, 400, 406, 407, 410, 411, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 438, 439, 442, 443, 446, 447, 448, 449, 450, 454, 455, 458, 459, 462, 463, 464, 465, 466, 470, 471, 474, 475, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511]] = [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 62, 63, 64, 65, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 147, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 187, 190, 191, 192, 193, 194, 195, 198, 199, 202, 203, 206, 207, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 224, 225, 226, 227, 230, 231, 234, 235, 238, 239, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 275, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 311, 314, 315, 318, 319, 320, 321, 322, 323, 326, 327, 330, 331, 334, 335, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 352, 353, 354, 355, 358, 359, 362, 363, 366, 367, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 391, 394, 395, 398, 399, 400, 401, 402, 406, 407, 410, 411, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 435, 438, 439, 442, 443, 446, 447, 448, 449, 450, 451, 454, 455, 458, 459, 462, 463, 464, 465, 466, 470, 471, 474, 475, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511] := by decide +kernel
theorem k2x_vT3 : kLvls [150, 15, 16, 480, 97, 299, 330] 7 = [[150, 15, 16, 480, 97, 299, 330], [0, 1, 2, 6, 10, 11, 15, 16, 31, 33, 64, 96, 97, 111, 113, 128, 150, 159, 247, 266, 288, 299, 303, 315, 320, 330, 335, 346, 363, 447, 478, 480, 481, 490, 491, 495, 496, 502], [0, 1, 2, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 26, 27, 31, 32, 33, 35, 43, 47, 49, 64, 65, 66, 74, 79, 80, 96, 97, 99, 103, 107, 111, 112, 113, 127, 128, 130, 134, 143, 144, 150, 151, 158, 159, 183, 214, 224, 225, 246, 247, 255, 256, 266, 267, 271, 282, 288, 289, 290, 298, 299, 303, 304, 315, 319, 320, 322, 330, 331, 334, 335, 336, 346, 351, 352, 353, 362, 363, 367, 379, 414, 416, 427, 438, 447, 448, 458, 470, 478, 479, 480, 481, 482, 486, 490, 491, 495, 496, 497, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 39, 43, 47, 48, 49, 51, 59, 63, 64, 65, 66, 70, 71, 74, 75, 78, 79, 80, 81, 82, 90, 95, 96, 97, 98, 99, 102, 103, 106, 107, 111, 112, 113, 115, 119, 123, 127, 128, 129, 130, 134, 138, 139, 143, 144, 146, 150, 151, 158, 159, 160, 161, 182, 183, 191, 192, 214, 215, 222, 223, 224, 225, 226, 227, 231, 239, 240, 241, 246, 247, 255, 256, 258, 266, 267, 270, 271, 272, 282, 283, 287, 288, 289, 290, 291, 294, 298, 299, 303, 304, 305, 306, 314, 315, 319, 320, 321, 322, 326, 330, 331, 334, 335, 336, 338, 346, 347, 350, 351, 352, 353, 354, 355, 362, 363, 367, 368, 369, 378, 379, 383, 384, 394, 406, 414, 415, 416, 417, 426, 427, 431, 432, 438, 439, 443, 446, 447, 448, 458, 462, 463, 464, 470, 474, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 47, 48, 49, 50, 51, 55, 59, 63, 64, 65, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 167, 171, 175, 176, 177, 182, 183, 191, 192, 193, 194, 198, 202, 207, 208, 214, 215, 222, 223, 224, 225, 226, 227, 230, 231, 234, 235, 239, 240, 241, 242, 243, 246, 247, 254, 255, 256, 257, 258, 262, 266, 267, 270, 271, 272, 274, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 314, 315, 319, 320, 321, 322, 323, 326, 327, 330, 331, 334, 335, 336, 337, 338, 342, 346, 347, 350, 351, 352, 353, 354, 355, 358, 359, 362, 363, 366, 367, 368, 369, 370, 371, 378, 379, 383, 384, 394, 395, 398, 399, 400, 406, 410, 414, 415, 416, 417, 418, 422, 426, 427, 431, 432, 433, 438, 439, 442, 443, 446, 447, 448, 449, 450, 454, 458, 459, 462, 463, 464, 470, 471, 474, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 63, 64, 65, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 147, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 175, 176, 177, 178, 179, 182, 183, 187, 190, 191, 192, 193, 194, 195, 198, 199, 202, 203, 206, 207, 208, 209, 210, 214, 215, 218, 222, 223, 224, 225, 226, 227, 230, 231, 234, 235, 238, 239, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 278, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 311, 314, 315, 318, 319, 320, 321, 322, 323, 326, 327, 330, 331, 334, 335, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 352, 353, 354, 355, 358, 359, 362, 363, 366, 367, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 394, 395, 398, 399, 400, 406, 407, 410, 411, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 438, 439, 442, 443, 446, 447, 448, 449, 450, 454, 455, 458, 459, 462, 463, 464, 465, 466, 470, 471, 474, 475, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511], [0, 1, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 62, 63, 64, 65, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 146, 147, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 182, 183, 186, 187, 190, 191, 192, 193, 194, 195, 198, 199, 202, 203, 206, 207, 208, 209, 210, 211, 214, 215, 218, 219, 222, 223, 224, 225, 226, 227, 230, 231, 234, 235, 238, 239, 240, 241, 242, 243, 246, 247, 250, 251, 254, 255, 256, 257, 258, 259, 262, 263, 266, 267, 270, 271, 272, 273, 274, 275, 278, 279, 282, 283, 286, 287, 288, 289, 290, 291, 294, 295, 298, 299, 302, 303, 304, 305, 306, 307, 310, 311, 314, 315, 318, 319, 320, 321, 322, 323, 326, 327, 330, 331, 334, 335, 336, 337, 338, 339, 342, 343, 346, 347, 350, 351, 352, 353, 354, 355, 358, 359, 362, 363, 366, 367, 368, 369, 370, 371, 374, 375, 378, 379, 382, 383, 384, 385, 386, 390, 391, 394, 395, 398, 399, 400, 401, 402, 406, 407, 410, 411, 414, 415, 416, 417, 418, 419, 422, 423, 426, 427, 430, 431, 432, 433, 434, 435, 438, 439, 442, 443, 446, 447, 448, 449, 450, 451, 454, 455, 458, 459, 462, 463, 464, 465, 466, 470, 471, 474, 475, 478, 479, 480, 481, 482, 483, 486, 487, 490, 491, 494, 495, 496, 497, 498, 499, 502, 503, 506, 507, 510, 511]] :=
  k2x_lv_succ _ 6 _ _ (k2x_lv_succ _ 5 _ _ (k2x_lv_succ _ 4 _ _ (k2x_lv_succ _ 3 _ _ (k2x_lv_succ _ 2 _ _ (k2x_lv_succ _ 1 _ _ (k2x_lv_succ _ 0 [] _ rfl rfl) k2x_nT3_2) k2x_nT3_3) k2x_nT3_4) k2x_nT3_5) k2x_nT3_6) k2x_nT3_7
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem k2x_tT3 : k2xTop [150, 15, 16, 480, 97, 299, 330] 403 108 = true := by
  unfold k2xTop
  rw [k2x_vT3]
  decide +kernel
theorem k2x_g3 : k2xG ([11, 14, 21, 24], [5, 10, 19, 22], 2, 5, ([(0, 1), (0, 4)], [3, 3, 0, 0, 0, 3, 3], 1, 2), ([(0, 0), (0, 1), (0, 3), (0, 4), (2, 3), (4, 0), (4, 2), (4, 3), (4, 4)], [150, 15, 16, 480, 97, 299, 330], 403, 108)) = true := by
  simp only [k2xG, k2xInst, k2x_dF3, k2x_tF3, k2x_dT3, k2x_tT3, Bool.and_self]
theorem k2xOK : k2xL.all k2xG = true := by
  simp only [k2xL, List.all_cons, List.all_nil, k2x_g0, k2x_g1, k2x_g2, k2x_g3, Bool.and_self]

def k2xE (r c : List M) (i j w : Nat) : Bool :=
  dg w 0 == 3 && k2xL.any fun e => decide (e.1 = r ∧ e.2.1 = c ∧
    (e.2.2.1 = i ∧ e.2.2.2.1 = j ∨ e.2.2.1 = j ∧ e.2.2.2.1 = i))

theorem k2x_and_cov (x y P Q : Nat) (h : kFit (x &&& y) P Q = true) : x &&& P = P ∧ y &&& P = P := by
  unfold kFit at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  have h1 := h.1
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    have := congrArg (fun n => n.testBit k) h1
    simp only [Nat.testBit_and] at this ⊢
    cases hx : x.testBit k <;> cases hy : y.testBit k <;> cases hP : P.testBit k <;> simp_all
  · apply Nat.eq_of_testBit_eq
    intro k
    have := congrArg (fun n => n.testBit k) h1
    simp only [Nat.testBit_and] at this ⊢
    cases hx : x.testBit k <;> cases hy : y.testBit k <;> cases hP : P.testBit k <;> simp_all

theorem k2x_or_avoid (x y P Q : Nat) (h : kFit (x ||| y) P Q = true) : x &&& Q = 0 ∧ y &&& Q = 0 := by
  unfold kFit at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  have h2 := h.2
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    have := congrArg (fun n => n.testBit k) h2
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at this ⊢
    cases hx : x.testBit k <;> cases hy : y.testBit k <;> cases hQ : Q.testBit k <;> simp_all
  · apply Nat.eq_of_testBit_eq
    intro k
    have := congrArg (fun n => n.testBit k) h2
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at this ⊢
    cases hx : x.testBit k <;> cases hy : y.testBit k <;> cases hQ : Q.testBit k <;> simp_all

theorem k2x_root (wl : List Cell) (Xs : List Nat) (TP TQ : Nat) (z : Tr)
    (hz : ∀ u ∈ leaves z, ∃ x ∈ Xs, kAgree wl x u) (len : (leaves z).length = 8)
    (ag : ∀ y, kAgree wl y (tv z) → kFit y TP TQ = true) (hc : k2xTop Xs TP TQ = true) : False := by
  cases z with
  | leaf a => simp [leaves] at len
  | node op t1 t2 =>
    obtain ⟨x, hx, agx⟩ := kTree wl Xs t1 (fun u hu => hz u (List.mem_append_left _ hu))
    obtain ⟨y, hy, agy⟩ := kTree wl Xs t2 (fun u hu => hz u (List.mem_append_right _ hu))
    have l1 := k_leaves_pos t1
    have l2 := k_leaves_pos t2
    have hl : (leaves t1).length + (leaves t2).length = 8 := by
      have e : (leaves (Tr.node op t1 t2)).length = (leaves t1 ++ leaves t2).length := rfl
      rw [List.length_append] at e
      omega
    unfold k2xTop k2xTopL at hc
    have hc2 := List.all_eq_true.mp hc ((leaves t1).length - 1) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true] at hc2
    have e1 : (leaves t1).length - 1 + 1 = (leaves t1).length := by omega
    have e2 : 6 - ((leaves t1).length - 1) + 1 = (leaves t2).length := by omega
    rw [kLvls_get Xs 7 ((leaves t1).length - 1) (by omega), kLvls_get Xs 7 (6 - ((leaves t1).length - 1)) (by omega),
      e1, e2] at hc2
    cases op
    · have hf := ag (x ||| y) (by
        intro k hk
        change _ ↔ _ ∈ tv t1 ∪ tv t2
        rw [Nat.testBit_or, Bool.or_eq_true, Set.mem_union, agx k hk, agy k hk])
      obtain ⟨hx0, hy0⟩ := k2x_or_avoid x y TP TQ hf
      have h7 := List.all_eq_true.mp (List.all_eq_true.mp hc2.2 x
        (List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hx0⟩)) y (List.mem_filter.mpr ⟨hy, beq_iff_eq.mpr hy0⟩)
      rw [hf] at h7
      exact absurd h7 (by decide)
    · have hf := ag (x &&& y) (by
        intro k hk
        change _ ↔ _ ∈ tv t1 ∩ tv t2
        rw [Nat.testBit_and, Bool.and_eq_true, Set.mem_inter_iff, agx k hk, agy k hk])
      obtain ⟨hx0, hy0⟩ := k2x_and_cov x y TP TQ hf
      have h7 := List.all_eq_true.mp (List.all_eq_true.mp hc2.1 x
        (List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hx0⟩)) y (List.mem_filter.mpr ⟨hy, beq_iff_eq.mpr hy0⟩)
      rw [hf] at h7
      exact absurd h7 (by decide)

def k2fam (r c : List M) (E : List Nat) : Bool :=
  E.all (fun w => !(dg w 0 == 0) || zwValid r c w) &&
  (List.range 8).all fun i => (List.range 8).all fun j => (i == j || E.any (zwAvoid i j)) ||
    (E.any (rankE r c i j) || E.any (tlE r c i j) || E.any (k2xE r c i j))

theorem shd_zipOK_append {α β : Type} {f : α → β → Bool} : ∀ (a : List α) (b : List β) (a' : List α)
    (b' : List β), zipOK f a b = true → zipOK f a' b' = true → zipOK f (a ++ a') (b ++ b') = true
  | [], [], _, _, _, h => h
  | x :: a, y :: b, a', b', h, h' => by
    have hh : f x y = true ∧ zipOK f a b = true := by simpa only [zipOK, Bool.and_eq_true] using h
    show (f x y && zipOK f (a ++ a') (b ++ b')) = true
    rw [Bool.and_eq_true]
    exact ⟨hh.1, shd_zipOK_append a b a' b' hh.2 h'⟩
  | [], _ :: _, _, _, h, _ => by simp [zipOK] at h
  | _ :: _, [], _, _, h, _ => by simp [zipOK] at h

theorem shd_zip_chunks {α β : Type} {f : α → β → Bool} (n : Nat) (xs : List α) (ys : List β)
    (h1 : zipOK f (xs.take n) (ys.take n) = true) (h2 : zipOK f (xs.drop n) (ys.drop n) = true) :
    zipOK f xs ys = true := by
  rw [← List.take_append_drop n xs, ← List.take_append_drop n ys]
  exact shd_zipOK_append _ _ _ _ h1 h2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
def k2grid : List (List (List Nat)) :=
[[[1598371392,3272606856,2237698704],
 [478495296,3272606856,2237710992],
 [1546135552,3445720200,442536656],
 [478491200,3272606856,627085968],
 [1411917824,1583449224,627085968],
 [612708928,3272606856,627085968],
 [1546135552,1700889736,442536656],
 [1411917824,1700889736,442536656],
 [478495296,3272606856,2237710992],
 [3576178688,1464153664,209825928],
 [4666697728,2674558016,209830024],
 [4666697728,612483208,4418734224],
 [4666697728,209830024,4418734224],
 [1448228352,3272606856,4418734224],
 [1448228352,3272606856,4418734224],
 [4683474944,2657780800,209825928],
 [4683474944,2658305088,209825928],
 [3576178688,1598371392,478261384],
 [3576178688,1598371392,209825928],
 [1431192576,1581594176,3272606856],
 [1431192576,1581594176,3272606856],
 [1581594176,3272606856,610308752],
 [1431192576,1581594176,3272606856],
 [1431192576,1581594176,3272606856],
 [3609733120,1447376448,209825928],
 [3609733120,1581594176,209825928],
 [1448228352,3272606856,1163954320],
 [1448228352,3272606856,442536656],
 [1462249472,1581594176,209825928],
 [3844614144,2760192576,3479274632],
 [2625978944,243380360,624992464],
 [1697130496,2625974848,3479274632],
 [1428695040,2625978944,243380360],
 [2625978944,243380360,624992464],
 [2625974848,226607240,1195417808],
 [1445472256,2760192576,226607240],
 [2760192576,226607240,3344992464],
 [3576178688,612708928,2388755592],
 [3576579072,4668601920,3272606856],
 [3576579072,3272606856,2254475920],
 [4666697728,478495296,2405532808],
 [4667356672,3272606856,2271253136],
 [4683474944,478491200,2388755592],
 [4667356672,3272606856,2237698704],
 [3609733120,612708928,2371978376],
 [3559401472,2776973888,260157576],
 [3827836928,377827904,1703002248],
 [4666697728,2676306496,226607240],
 [4666697728,629260424,4418734224],
 [4666697728,226607240,4418734224],
 [1680353280,2676306496,3445720200],
 [3559401472,1581594176,528593032],
 [3559401472,1581594176,260157576]],
[[3865412672,2368734344,1516544208],
 [478528064,2771387528,2655073928],
 [1546659840,1583776904,1516544208],
 [478523968,2653947016,1197770832],
 [1412442112,2655073928,626037392],
 [612741696,2653947016,626037392],
 [1546659840,2386638472,1164216400],
 [1412442112,2386638472,1164216400],
 [478528064,2771387528,2386638472],
 [3576702976,2791670848,209793160],
 [4667222016,3580200000,209797256],
 [4667222016,1701151808,612450440],
 [4667222016,3848635456,209797256],
 [1448228352,1701151808,4419782800],
 [1448228352,1701168192,4419782800],
 [4683999232,3580200000,209793160],
 [4683999232,3848635456,209793160],
 [3576702976,1600488512,478228616],
 [3576702976,209793160,3329263760],
 [1431192576,1583711296,3346040976],
 [1431192576,3346040976,1451307296],
 [1701168192,2353084040,1197770832],
 [1431192576,1583711296,1516544208],
 [1431192576,2657453120,1516544208],
 [3610257408,2774893632,209793160],
 [3610257408,2774893632,209793160],
 [1448228352,1701151808,1516544208],
 [1448228352,2774893632,1516544208],
 [1462773760,3848635456,209793160],
 [3845138432,2760225344,1516544208],
 [2626011712,243347592,627351760],
 [1697654784,2626007616,1516544208],
 [1429219328,2626011712,243347592],
 [2626011712,243347592,627351760],
 [2626007616,226574472,1197777104],
 [1445996544,2760225344,226574472],
 [2760225344,226574472,3345254608],
 [3576702976,612741696,1197776976],
 [3576579072,1449493568,2402288776],
 [3576579072,1466270784,2385511560],
 [4667222016,478528064,1164222544],
 [4667356672,1432716352,2402288776],
 [4683999232,478523968,4534122120],
 [4667356672,1466270784,2368734344],
 [3610257408,612741696,1180999760],
 [3559925760,2777006656,260124808],
 [3828361216,377860672,1702969480],
 [4667222016,2676339264,226574472],
 [4667222016,1684374592,629227656],
 [4667222016,3831858240,226574472],
 [1680877568,2676339264,2773521040],
 [3559925760,1583711296,528560264],
 [3559925760,260124808,3312486544]],
[[3865348160,3272606856,2239828624],
 [476365376,3272606856,2239840912],
 [1546135552,3445720200,4329607824],
 [2368619528,3272606856,4329607824],
 [1411917824,1583449224,4329607824],
 [2368619528,3272606856,4329607824],
 [1546135552,1700889736,4329607824],
 [1411917824,1700889736,4329607824],
 [476365376,3272606856,2239840912],
 [3576178688,3865348160,1596039448],
 [4666697728,2674558016,207732872],
 [4666697728,1701087296,610386056],
 [4666697728,3848570944,207732872],
 [1448228352,1701087296,3272606856],
 [1448228352,3846481984,3272606856],
 [4683474944,2657780800,207732872],
 [4683474944,2658305088,207732872],
 [3576178688,1600424000,1397039392],
 [3576178688,4821649472,1397039392],
 [1431192576,1583646784,3272606856],
 [1431192576,4802783296,3272606856],
 [3846481984,3272606856,612438672],
 [1431192576,1583646784,3272606856],
 [1431192576,3272606856,1178677392],
 [3609733120,3848570944,207732872],
 [3609733120,3848570944,207732872],
 [1448228352,1701087296,3272606856],
 [1448228352,3272606856,4329607824],
 [1462249472,3848570944,207732872],
 [3844614144,374485568,3479274632],
 [2623849024,3272606856,625025232],
 [1697130496,2623849024,3479274632],
 [1428695040,2623849024,1397039392],
 [2623849024,3272606856,625025232],
 [3612214336,224510088,4329607824],
 [1445472256,1684310080,224510088],
 [1549910152,4329607824,224510088,221134984],
 [3576178688,4682036800,2388755592],
 [3576579072,1449429056,3272606856],
 [3576579072,1466206272,3272606856],
 [4666697728,476365376,2405532808],
 [4667356672,1432651840,3272606856],
 [4683474944,476365376,2388755592],
 [4667356672,1466206272,3272606856],
 [3609733120,610583104,2371978376],
 [3559401472,2774843968,1447370848],
 [3827836928,2774843968,1579786264],
 [4666697728,2674525248,224510088],
 [4666697728,1684310080,627163272],
 [4666697728,3831793728,224510088],
 [1680353280,1600424000,3445720200],
 [3559401472,1583646784,2774631560],
 [3559401472,4804872256,2774631560]],
[[3865348160,2366637192,476684312],
 [2385655304,2769290376,1197770832],
 [1546135552,1583776904,4614820376],
 [474264128,2651849864,1197835360],
 [1411917824,2655073928,621843088],
 [608481856,2651849864,3408732384],
 [1546135552,2386638472,1164216400],
 [1411917824,2386638472,1164216400],
 [2385655304,2769290376,4614820376],
 [3576178688,3865348160,205598856],
 [4666697728,2674558016,2752549520],
 [4666697728,1701087296,3408732384],
 [4666697728,3848570944,3408732384],
 [1448228352,1701087296,3408732384],
 [1448228352,3846481984,3408732384],
 [4683474944,2657780800,205598856],
 [4683474944,2658305088,205598856],
 [3576178688,1600424000,474034312],
 [3576178688,4821649472,205598856],
 [1431192576,1583646784,3408732384],
 [1431192576,4802783296,3408732384],
 [3846481984,2353084040,1197835360],
 [1431192576,1583646784,3408732384],
 [1431192576,1178677392,3345254608],
 [3609733120,3848570944,205598856],
 [3609733120,3848570944,205598856],
 [1448228352,1701087296,3408732384],
 [1448228352,4614820376,2353084040,509714712,281,225],
 [1462249472,3848570944,205598856],
 [3844614144,2755965504,1583980568],
 [3612214336,239153288,4614820376],
 [1697130496,2621747776,512332312],
 [1428695040,1550092352,239153288],
 [1681993864,3345254608,512332312],
 [2621747776,1193353424,510238744],
 [1445472256,2755965504,3408732384],
 [2755965504,510238744,221134984,621056720],
 [3576178688,608481856,1600233752],
 [3576579072,1449429056,2400191624],
 [3576579072,1466206272,2383414408],
 [4666697728,3578676288,2266010256],
 [4667356672,1432651840,2400191624],
 [4683474944,474264128,4534122120],
 [4667356672,1466206272,2366637192],
 [3609733120,608481856,1583456536],
 [3559401472,3848570944,255930504],
 [3827836928,373600832,2403415688],
 [4666697728,2672079424,1143021776],
 [4666697728,1684310080,2671851144],
 [4666697728,3831793728,2671851144],
 [1680353280,2672079424,512332312],
 [3559401472,1583646784,524365960],
 [3559401472,4804872256,255930504]],
[[3865412672,472948760,1199649056],
 [476430912,2385655304,503681816,1686450256,323031840,503215520567373703962001690,503215520567373703962001634],
 [342213184,1583776904,390140640],
 [1550173248,625283792,472948760,2657453336],
 [1415955520,1583384712,625283792],
 [1684390976,625283792,472948760,2657453336],
 [342213184,1700825224,390140640],
 [342213184,1700825224,2385655304,503681816],
 [476430912,2385655304,503681816,323031840,1742142685334019324496413082,1742142685334019324496412914,503215520567373703962001690,503215520567373703962001634],
 [2791670848,1595973912,1720008784,2617872920],
 [3580200000,207667336,1199649056],
 [1701151808,610320520,1451307296],
 [3848635456,207667336,1703231568,323031840],
 [1448228352,1701151808,4419782800],
 [1448228352,1701168192,4419782800],
 [3580200000,207667336,1182871840],
 [3848635456,207667336,1182871840],
 [1600488512,1703231568,3329263760],
 [3329263760,470389272,1199649056],
 [1431192576,1583711296,3346040976],
 [1431192576,3346040976,1451307296],
 [1701168192,1198557328,1451307296],
 [1431192576,1583711296,1183133776,323031840],
 [1431192576,2657453120,1703231568,1175597200,470389272],
 [2774893632,207667336,1182871840],
 [2774893632,207667336,1182871840],
 [1448228352,1701151808,207667336,505454872],
 [1448228352,2774893632,207667336,505454872],
 [3848635456,207667336,1182871840],
 [1584572416,2758132288,3479210120],
 [2623914560,1192403152,238170248,2651427352],
 [4801603584,2623914560,3479210120],
 [2623914560,629489872,238170248,503943704],
 [2623914560,629489872,238170248,503943704],
 [2623898688,224444552,3613754432,3612214336],
 [374485568,224444552,323031840],
 [2758116416,224444552,1686454352,323031840],
 [1466270784,1549844616,2252673744],
 [3576579072,1449493568,3479210120],
 [3576579072,1466270784,1684062344,625283792],
 [476430912,4552951944,373363488],
 [4667356672,1432716352,4552951944],
 [476430912,4536174728,390140704],
 [4667356672,1466270784,2772767440],
 [610648640,3445655688,4400166480],
 [2774909504,344015072,4671572032,2668204568],
 [1584539648,2774909504,4552951944],
 [3563422784,224444552,377565472],
 [1684374592,627097736,377565472],
 [3831858240,224444552,377565472],
 [4801570816,1600488512,3445655688],
 [610648640,3848308872,1183133776],
 [3848308872,520720920,344015072]],
[[1598371392,3328215248,478785560],
 [1548039744,4619022360,2385655304,509973272,281,225],
 [340079168,1583776904,4619022360],
 [474296896,1197508816,2657453336],
 [340079168,1583384712,3345056992],
 [608514624,3344992464,2657453336],
 [340079168,1700825224,2657456920],
 [1413822016,1700825224,509973272],
 [1548039744,4619022360,2385655304,509973272,281,225],
 [1464153664,205566088,1182908640],
 [2674558016,4619022360,1598371392,1159766224,1166131424],
 [1581594176,4418734224,1166131424],
 [4418734224,1166131424,3272413920,3311438032,5611309622427881229374849226,5611309622427881229374849114],
 [1448228352,4418734224,1434566880],
 [1448228352,4418734224,1434566880],
 [2657780800,205566088,3272413920],
 [2658305088,205566088,3272413920],
 [1598371392,474001544,1434566880],
 [1598371392,205566088,2254537952],
 [1431192576,1581594176,3344992400],
 [1431192576,1581594176,3344992400],
 [1581594176,1197508752,1434566880],
 [1431192576,1581594176,3344992464],
 [1431192576,1581594176,3344992464],
 [1447376448,205566088,1166131424],
 [1581594176,205566088,1166131424],
 [1448228352,1163954320,3272413920],
 [1448228352,4619022360,1581594176,3272413920,23018007513920721359245722,23018007513920721359245554],
 [1581594176,205566088,1166131424],
 [1584572416,2755998272,3479210120],
 [3612214336,239120520,3272413920],
 [4801603584,2621780544,3479210120],
 [357450304,239120520,3272413920],
 [1548039744,239120520,3345056992],
 [2621780544,1193320656,512339992],
 [2755998272,3344992464,512339992],
 [2755998272,3344992464,512339992],
 [608514624,3462432904,1600488728],
 [3576579072,4668601920,3479210120],
 [3576579072,1193320656,2657456920],
 [3578676288,4552951944,3272413920],
 [4667356672,4552951944,3272413920],
 [474296896,4536174728,1164018912],
 [4667356672,2768573136,4619022360],
 [608514624,3445655688,1583711512],
 [1447376448,255897736,344047840],
 [1584539648,1700825224,3272413920],
 [2672112192,1142989008,512339992],
 [507851328,4821387400,1149354208],
 [4821387400,512339992,3294660816,1149354208,2265658144],
 [4801570816,2672112192,3445655688],
 [1581594176,524333192,344047840],
 [1581594176,255897736,344047840]],
[[336105984,4822599744,2367751304],
 [342409728,2770404488,3343132752],
 [476627456,3475580936,1583776904],
 [472457224,3343132752,2651096344],
 [472457224,2252616272,2368619528,1107592472],
 [472457224,624956048,2651096344],
 [476627456,3475580936,4533160072],
 [342409728,1696662664,2385655304,503616280],
 [342409728,2770404488,2385655304,503616280],
 [2617807360,4688382016,1596006680,1182908640],
 [2752025088,2674558016,610877448,1107592472],
 [604541440,4805797952,208224264,1107592472],
 [604541440,3846449232,208224264,1107592472],
 [604541440,4805797952,208224264,1107592472],
 [604541440,4805797952,208224264,1107592472],
 [2617807360,2657780800,476659720,1107592472],
 [470323712,2658305088,208224264,1107592472],
 [470323712,4822575168,625221712,1195651152],
 [470323712,4817226008,1199681824,1107592472,50039996142903788873450442,50039996142903788873450106],
 [470323712,4805797952,625221712,1178873936],
 [470323712,4805797952,625221712,4800456984],
 [4805797952,608178832,1107592472],
 [470323712,625221712,1579222296],
 [470323712,625221712,2652964120],
 [2617807360,4671572032,476659720,1107592472],
 [470323712,4805789760,208224264,1107592472],
 [604541440,505487640,1166393440],
 [604541440,505487640,2768536640,1448228352,208224264],
 [470323712,4805789760,208224264,1107592472],
 [621318656,374485568,3475047560],
 [2651361792,3612214336,623452168],
 [503878144,357450304,3475047560],
 [503878144,357450304,4416612560],
 [503878144,623452168,1145057424],
 [2768802304,3612214336,506011656],
 [621318656,374485568,3342870736],
 [621318656,506011656,2755932752],
 [352883200,4682036800,2384528520],
 [352883200,4665259584,2401305736],
 [352883200,1550401544,1195647056],
 [369660416,3578676288,2401305736],
 [369660416,3578676288,2401305736],
 [386437632,3578676288,2384528520],
 [369660416,610877448,1195647056],
 [386437632,4665259584,2367751304],
 [2668139008,4671572032,606674952],
 [604541440,1579753480,4549937288],
 [2768802304,2674525248,506011656],
 [621318656,4805765184,2669741192],
 [621318656,506011656,3829672016],
 [503878144,1680416776,1600554120],
 [520655360,4805765184,2770404488],
 [520655360,606674952,2239873760]],
[[4602213888,4822599744,203989000],
 [1418281984,2770371720,509973272],
 [1552499712,3475548168,1583776904],
 [1418281984,2372453384,2253403792],
 [1418281984,2372453384,2253403792],
 [1418281984,2372453384,2253403792],
 [4602213888,1546166280,4533160072],
 [4602213888,606642184,2237776528],
 [4602213888,606642184,2237776528],
 [4602213888,4688382016,2334695704],
 [2760459264,4669319168,2674558016],
 [2760459264,1448097280,1166131408],
 [2760459264,4669319168,1166131408],
 [2760459264,1448097280,1703002320],
 [2760459264,1448097280,1703002320],
 [2626241536,4686096384,2657780800],
 [2626241536,4686096384,2658305088],
 [1435059200,475018752,1598402648],
 [4602213888,1598402648,475018752,478754304],
 [2626241536,3578800128,1581625432],
 [2626241536,3578800128,1581625432],
 [4602213888,4805797952,2355676168],
 [2626241536,1431316480,1178710160],
 [2626241536,1178710160,3339454672],
 [4602213888,4671572032,2334695704],
 [4602213888,4805789760,2334695704],
 [4602213888,1448228352,1166131344],
 [4602213888,1448228352,1166131344],
 [4602213888,4805789760,2334695704],
 [3850978304,508573184,1545634952],
 [3582542848,508573184,3612214336],
 [3850978304,508573184,1545634952],
 [3582542848,508573184,1679852680],
 [3582542848,508573184,2753594504],
 [3850978304,374355456,3612214336],
 [3850978304,374355456,1545634952],
 [3850978304,374355456,2619376776],
 [1552499712,3578800128,2384495752],
 [1552499712,3578800128,2401272968],
 [1552499712,220766216,2254541456],
 [2760459264,4669319168,2401272968],
 [2760459264,4669322752,2401272968],
 [2626241536,4686096384,2384495752],
 [1686717440,4669322752,2367718536],
 [1552499712,3612354560,2367718536],
 [4602213888,4671572032,606642184],
 [4602213888,1584539648,1696629896],
 [2777236480,374355456,2674525248],
 [2777236480,374355456,2669708424],
 [2777236480,374355456,2669708424],
 [1686717440,508573184,3441460360],
 [1418281984,525350400,2770371720],
 [4602213888,606642184,2237776528]],
[[336597504,4822599744,2371912840],
 [1418281984,2774566024,3272610448],
 [1552499712,3476072456,1583776904],
 [1418281984,2372977672,3272610448],
 [1418281984,2372977672,3272610448],
 [1418281984,2372977672,3272610448],
 [4602213888,1546690568,4533160072],
 [4602213888,607166472,2237776528],
 [4602213888,607166472,2237776528],
 [2618298880,4688382016,2334695704],
 [2752516608,2674558016,2334695704],
 [605032960,1451832832,1166131408],
 [605032960,1166131408,2265515296],
 [605032960,1451832832,1703002320],
 [605032960,1451832832,1703002320],
 [2618298880,2657780800,2334695704],
 [470815232,2658305088,2334695704],
 [470815232,1435059200,1598402648],
 [470815232,1598402648,2249000160],
 [470815232,1435059200,1581625432],
 [470815232,1435059200,1581625432],
 [4602213888,4805797952,2356200456],
 [470815232,1435059200,1178710160],
 [470815232,1435059200,1178710160],
 [2618298880,4671572032,2334695704],
 [470815232,4805789760,2334695704],
 [605032960,1451832832,1166131344],
 [605032960,1451832832,1166131344],
 [470815232,4805789760,2334695704],
 [621810176,512308736,1549829256],
 [2651853312,3582542848,3612214336],
 [504369664,3850978304,1549829256],
 [504369664,3582542848,1684046984],
 [504369664,3582542848,2757788808],
 [2769293824,378091008,3612214336],
 [621810176,378091008,1549829256],
 [621810176,378091008,2623571080],
 [353374720,1552499712,2388690056],
 [353374720,1552499712,2405467272],
 [353374720,1552499712,2388690056],
 [370151936,2760459264,2405467272],
 [370151936,2760459264,2405467272],
 [386929152,2626241536,2388690056],
 [370151936,1686717440,2371912840],
 [386929152,1552499712,2371912840],
 [2668630528,4671572032,607166472],
 [605032960,512308736,1700824200],
 [2769293824,378091008,2674525248],
 [621810176,378091008,2673902728],
 [621810176,378091008,2673902728],
 [504369664,1686717440,3445654664],
 [521146880,1418281984,2774566024],
 [521146880,607166472,2237776528]],
[[342462976,4822599744,2367718536],
 [342475264,2770371720,2385655304,509973272],
 [476692992,3475548168,1583776904],
 [1418314752,2652931208,2368619528,1460241696],
 [1418314752,1579189384,1414539264,3607725344],
 [1418314752,2652931208,2368619528,3607725344],
 [476692992,3475548168,4533160072],
 [342475264,1696629896,1414539264,509973272],
 [342475264,2770371720,2385655304,509973272],
 [2624164352,3578800128,4688382016],
 [2758382080,4669319168,2674558016],
 [610898432,4669319168,1166098640],
 [610898432,4669319168,1166098640],
 [610898432,4669319168,1702969552],
 [610898432,4669319168,1702969552],
 [2624164352,4686096384,2657780800],
 [476680704,4686096384,2658305088],
 [476680704,3578800128,1595966744],
 [476680704,3578800128,4817193240],
 [476680704,3578800128,1579189528],
 [476680704,3578800128,4800424216],
 [4805797952,2759931536,1192233104],
 [476680704,1431316480,1178677392],
 [476680704,1178677392,1435091968,1431192576],
 [2624164352,3612354560,4671572032],
 [476680704,3612354560,4805789760],
 [610898432,1448093696,1166098576],
 [610898432,1166098576,505454872],
 [476680704,1464870912,4805789760],
 [627675648,1582311424,1549844616],
 [2657718784,3612214336,623419400],
 [510235136,1699751936,1545634952],
 [510235136,1431316480,1679852680],
 [510235136,623419400,1145122960],
 [2775159296,3612214336,505978888],
 [627675648,1448093696,1549844616],
 [627675648,505978888,1149321360],
 [359240192,4682036800,2384495752],
 [359240192,4665259584,2401272968],
 [359240192,1550368776,4404098704],
 [376017408,3578676288,2401272968],
 [376017408,3578676288,2401272968],
 [392794624,3578676288,2384495752],
 [376017408,610844680,1463886048],
 [392794624,4665259584,2367718536],
 [2674496000,3562022912,4671572032],
 [610898432,1582311424,1700839560],
 [2775159296,4669319168,2674525248],
 [627675648,4669319168,2669708424],
 [627675648,4669319168,2669708424],
 [510235136,1682974720,3441460360],
 [527012352,3562022912,2770371720],
 [527012352,3562022912,2770371720]],
[[3545240064,4822599744,208183304],
 [3545240064,610836488,2385655304,2771420296],
 [3545240064,1550360584,1583776904],
 [3545240064,476618760,2256615056],
 [3545240064,476618760,2256615056],
 [3545240064,476618760,2256615056],
 [3545240064,1550360584,4533160072],
 [3545240064,610836488,2385655304,1697678472],
 [3545240064,610836488,2385655304,2771420296],
 [3545240064,4688382016,356589792],
 [3545240064,2674558016,610844680],
 [3545240064,4805797952,208191496],
 [3545240064,208191496,1166098640],
 [3545240064,1448228352,1702969552],
 [3545240064,1448228352,1702969552],
 [3545240064,2657780800,476626952],
 [3545240064,2658305088,208191496],
 [3545240064,4822575168,475009536,476680704],
 [3545240064,4817193240,356589792],
 [3545240064,1431192576,1579189528],
 [3545240064,1431192576,4800424216],
 [3545240064,4805797952,2759931536],
 [3545240064,1431192576,1178677392],
 [3545240064,1431192576,1178677392],
 [3545240064,4671572032,476626952],
 [3545240064,4805789760,208191496],
 [3545240064,1448228352,1166098576],
 [3545240064,1448228352,1166098576],
 [3545240064,4805789760,208191496],
 [3545240064,1584572416,1550893192],
 [3545240064,3612214336,627613704],
 [3545240064,4801603584,1546683528],
 [3545240064,357450304,508563968,510235136],
 [3545240064,627613704,238170248],
 [3545240064,3612214336,510173192],
 [3545240064,374485568,224968712],
 [3545240064,510173192,221134984],
 [3545240064,4682036800,224960520],
 [3545240064,3576579072,2402321544],
 [3545240064,3576579072,2385544328],
 [3545240064,3578676288,241737736],
 [3545240064,4667356672,2402321544],
 [3545240064,3578676288,258514952],
 [3545240064,4667356672,2368767112],
 [3545240064,4665259584,258514952],
 [3545240064,4671572032,610836488],
 [3545240064,1584539648,1701888136],
 [3545240064,2674525248,510173192],
 [3545240064,4805765184,224968712],
 [3545240064,510173192,629227664],
 [3545240064,4801570816,3442508936],
 [3545240064,4805765184,2771420296],
 [3545240064,610836488,1178677536]],
[[1598305856,2366669960,1180811472],
 [1416152064,2776712328,3272610448],
 [1550369792,1583776904,3272610448],
 [1416152064,2776712328,3272610448],
 [1416152064,2374059144,3272610448],
 [1416152064,2374059144,3272610448],
 [1546168320,2776712328,3272610448],
 [1411950592,2776712328,3272610448],
 [1547974208,2769323144,2390832776],
 [3576211456,1464088128,209794696],
 [2758329344,2674558016,3272610448],
 [2758329344,1581528640,1164034256],
 [2758329344,3846449216,2334990560],
 [2758329344,1581528640,1700905168],
 [2758329344,1581528640,1700905168],
 [2624111616,2657780800,3272610448],
 [2624111616,2658305088,3272610448],
 [1432929280,1598305856,478230152],
 [3576211456,1598305856,209794696],
 [2624111616,1581528640,625058000],
 [2624111616,1581528640,625058000],
 [1581528640,2356200456,1700905168],
 [2624111616,1581528640,625058000],
 [2624111616,1581528640,625058000],
 [3609765888,1447310912,209794696],
 [3609765888,1581528640,209794696],
 [1448228352,4335912072,1164034192],
 [1448228352,4335912072,1164034192],
 [1462282240,1581528640,209794696],
 [3848848384,374485568,3272610448],
 [3580412928,3612214336,243349128],
 [3848848384,1547974208,2271318736],
 [3580412928,1547974208,243349128],
 [3580412928,1547974208,243349128],
 [3848848384,3612214336,3272610448],
 [3848848384,374485568,3272610448],
 [3848848384,2755933760,507617560],
 [1550369792,4685313600,2254541456],
 [1550369792,4668536384,2271318672],
 [1550369792,1464084544,4538316424],
 [2758329344,1430530112,2271318672],
 [2758329344,1430530112,2271318672],
 [2624111616,1430530112,4538316424],
 [1684587520,1464084544,3447800968],
 [1550369792,4668536384,3447800968],
 [3559434240,1447310912,1702970504],
 [3827869696,373569088,1702970504],
 [2775106560,2674525248,3272610448],
 [2775106560,507786816,2676045448],
 [2775106560,3829672000,2676045448],
 [1684587520,1598305856,2374059144],
 [1416152064,1581528640,2776712328],
 [3559434240,1581528640,2776712328]],
[[4822599744,2366669960,3408732384],
 [2385655304,2769323144,3343132752],
 [1546168320,1583776904,3408732384],
 [474231360,2651882632,3408732384],
 [1411950592,2659268232,621810320],
 [608449088,2651882632,3408732384],
 [1546168320,2390832776,2238038624],
 [1411950592,2390832776,2238038624],
 [2385655304,2769323144,3408732384],
 [3576211456,4688382016,205598856],
 [4666730496,2674558016,2752516752],
 [4666730496,3846449216,3408732384],
 [4666730496,3846449216,3408732384],
 [1448228352,3846449216,3408732384],
 [1448228352,3846449216,3408732384],
 [4683507712,2657780800,205598856],
 [4683507712,2658305088,205598856],
 [3576211456,4819527744,474034312],
 [3576211456,4819527744,205598856],
 [1431192576,4802750528,3408732384],
 [1431192576,4802750528,3408732384],
 [3846449216,2357278344,4802750528,4805797952],
 [1431192576,1178677392,4416874704],
 [1431192576,1178677392,4416874704],
 [3609765888,4671572032,205598856],
 [3609765888,4805789760,205598856],
 [1448228352,1164296288,1445505024,2357278344],
 [1448228352,3408732384,2357278344,509976664,476168344,281,225],
 [1462282240,4805789760,205598856],
 [3844646912,2755932736,1583456536],
 [3612214336,239153288,1464084544,2752545928],
 [1697163264,2621715008,509711128],
 [1428727808,1681993864,4416874704],
 [1681993864,4416874704,509711128],
 [2621715008,1193353424,509714712],
 [1445505024,2755932736,3408732384],
 [2755932736,509714712,221134984,621023952],
 [3576211456,608449088,1600233752],
 [3576579072,1447307328,2400224392],
 [3576579072,1464084544,2383447176],
 [4666730496,3578676288,2265977488],
 [4667356672,1430530112,2400224392],
 [4683507712,474231360,4538316424],
 [4667356672,1464084544,2366669960],
 [3609765888,608449088,1583456536],
 [3559434240,4671572032,255930504],
 [3827869696,373568064,2407609992],
 [4666730496,2672046656,1143021776],
 [4666730496,3829672000,2676045448],
 [4666730496,3829672000,2676045448],
 [1680386048,2672046656,3408732384],
 [3559434240,4802750528,524365960],
 [3559434240,4802750528,255930504]],
[[3545240064,4822599744,206610440],
 [3545240064,609263624,2391356936],
 [3545240064,1548787720,1583776904],
 [3545240064,475045896,1193346272],
 [3545240064,475045896,3340829920],
 [3545240064,475045896,3340829920],
 [3545240064,1548787720,4533160072],
 [3545240064,609263624,2391356936],
 [3545240064,609263624,2391356936],
 [3545240064,4688382016,4602245128],
 [3545240064,2674558016,4602245128],
 [3545240064,4805797952,4602245128],
 [3545240064,4602245128,609227264,610898432],
 [3545240064,1448228352,4602245128],
 [3545240064,1448228352,4602245128],
 [3545240064,2657780800,4602245128],
 [3545240064,2658305088,4602245128],
 [3545240064,4822575168,4602245128],
 [3545240064,4602245128,475009536,476680704],
 [3545240064,1431192576,4602245128],
 [3545240064,1431192576,4602245128],
 [3545240064,4805797952,4602245128],
 [3545240064,1431192576,4602245128],
 [3545240064,1431192576,4602245128],
 [3545240064,4671572032,4602245128],
 [3545240064,4805789760,4602245128],
 [3545240064,1448228352,4602245128],
 [3545240064,1448228352,4602245128],
 [3545240064,4805789760,4602245128],
 [3545240064,1584572416,4602245128],
 [3545240064,3612214336,626040840],
 [3545240064,4801603584,4602245128],
 [3545240064,357450304,4602245128],
 [3545240064,626040840,243871752],
 [3545240064,3612214336,508600328],
 [3545240064,374485568,4602245128],
 [3545240064,508600328,227098632],
 [3545240064,4682036800,223387656],
 [3545240064,3576579072,4602245128],
 [3545240064,3576579072,4602245128],
 [3545240064,3578676288,240164872],
 [3545240064,4667356672,4602245128],
 [3545240064,3578676288,256942088],
 [3545240064,4667356672,4602245128],
 [3545240064,4665259584,256942088],
 [3545240064,4671572032,609263624],
 [3545240064,1584539648,4602245128],
 [3545240064,2674525248,508600328],
 [3545240064,4805765184,4602245128],
 [3545240064,508600328,227098632],
 [3545240064,4801570816,4602245128],
 [3545240064,4805765184,4602245128],
 [3545240064,609263624,260648968]],
[[336597504,4822599744,4619022360],
 [4602213888,607166472,509973272],
 [475017728,3476072456,1583776904],
 [340800000,1193314512,2659562264],
 [340800000,1579190408,3272410336],
 [340800000,3340798160,2659562264],
 [475017728,3476072456,4533160072],
 [4602213888,607166472,509973272],
 [4602213888,607166472,509973272],
 [2618298880,4688382016,4619022360],
 [2752516608,2674558016,4619022360],
 [605032960,1451832832,4414539920],
 [605032960,4414539920,1166131424],
 [605032960,1451832832,4414539920],
 [605032960,1451832832,4414539920],
 [2618298880,2657780800,4619022360],
 [470815232,2658305088,4619022360],
 [470815232,4822575168,3324020880],
 [470815232,3324020880,1602596952],
 [470815232,4805797952,3340798096],
 [470815232,4805797952,3340798096],
 [4602213888,4805797952,1193314448],
 [470815232,1178644624,4415727824],
 [470815232,1178644624,3272410336],
 [2618298880,4671572032,4619022360],
 [470815232,4805789760,4619022360],
 [605032960,1451832832,1159760016],
 [605032960,1451832832,4619022360],
 [470815232,4805789760,4619022360],
 [621810176,512308736,3475899528],
 [2651853312,3612214336,623943688],
 [504369664,357450304,3475015816],
 [504369664,357450304,3340798160],
 [504369664,623943688,1552265304],
 [2769293824,378091008,3612214336],
 [621810176,378091008,1545635976],
 [621810176,378091008,3340798160],
 [353374720,478754304,3458238600],
 [353374720,478754304,3475015816],
 [353374720,478754304,1193320656],
 [370151936,1686713856,4548757640],
 [370151936,1686713856,4548757640],
 [386929152,478754304,4531980424],
 [370151936,1686713856,4619022360],
 [386929152,478754304,3441461384],
 [2668630528,4671572032,607166472],
 [605032960,512308736,1696630920],
 [2769293824,378091008,2674525248],
 [621810176,378091008,4817193096],
 [621810176,378091008,4817193096],
 [504369664,1680908296,1600554120],
 [521146880,4805765184,3844114568],
 [521146880,607166472,1585819736]],
[[336105984,4822599744,4602213896],
 [1416152064,4602213896,2777006800],
 [1550369792,4602213896,1583776904],
 [1416152064,2374583304,2656056968],
 [1416152064,2374583304,2656056968],
 [1416152064,2374583304,2656056968],
 [1550362624,4602213896,4533160072],
 [1416144896,4602213896,2240135760],
 [4602213896,2385655304,2777006800],
 [2617807360,4688382016,4602213896],
 [2752025088,2674558016,4602213896],
 [604541440,4805797952,4602213896],
 [604541440,4602213896,1701167184],
 [604541440,4805797952,4602213896],
 [604541440,4805797952,4602213896],
 [2617807360,2657780800,4602213896],
 [470323712,2658305088,4602213896],
 [470323712,4822575168,4602213896],
 [470323712,4602213896,358981856],
 [470323712,4805797952,4602213896],
 [470323712,4805797952,4602213896],
 [1701102656,2357806088,1194330256],
 [470323712,4602213896,627417168],
 [470323712,4602213896,627417168],
 [2617807360,4671572032,4602213896],
 [470323712,4805789760,4602213896],
 [604541440,4602213896,1164296272],
 [604541440,4602213896,1701167184],
 [470323712,4805789760,4602213896],
 [621318656,374485568,4602213896],
 [2651361792,3612214336,3850978312],
 [503878144,357450304,4602213896],
 [503878144,357450304,4602213896],
 [503878144,3850978312,1682978440],
 [2768802304,3612214336,4602213896],
 [621318656,374485568,4602213896],
 [621318656,4602213896,1684389968],
 [352883200,4682036800,4602213896],
 [352883200,4665259584,4602213896],
 [352883200,1552499720,4535105160],
 [369660416,3578676288,4602213896],
 [369660416,3578676288,4602213896],
 [386437632,3578676288,4602213896],
 [369660416,1686717448,1197842512],
 [386437632,4665259584,4602213896],
 [2668139008,4671572032,4602213896],
 [604541440,4602213896,4549937288],
 [2768802304,2674525248,4602213896],
 [621318656,4805765184,4602213896],
 [621318656,4602213896,1684389968],
 [503878144,1686717448,1600554120],
 [520655360,4805765184,4602213896],
 [520655360,4602213896,2240135888]],
[[336630272,4822599744,4602213896],
 [1416676352,4602213896,2777006800],
 [1550894080,4602213896,1583776904],
 [1416676352,2374583304,2655008392],
 [1416676352,2374583304,2655008392],
 [1416676352,2374583304,2655008392],
 [1550886912,4602213896,4533160072],
 [1416669184,4602213896,2240135760],
 [607133704,2391356936,2777006800],
 [2618331648,4688382016,4602213896],
 [2752549376,2674558016,4602213896],
 [605065728,4805797952,4602213896],
 [605065728,4602213896,1701167184],
 [605065728,4805797952,4602213896],
 [605065728,4805797952,4602213896],
 [2618331648,2657780800,4602213896],
 [470848000,2658305088,4602213896],
 [470848000,4822575168,4602213896],
 [470848000,4602213896,1602335000],
 [470848000,4805797952,4602213896],
 [470848000,4805797952,4602213896],
 [1701102656,2357806088,1194330256],
 [470848000,4602213896,627417168],
 [470848000,4602213896,627417168],
 [2618331648,4671572032,4602213896],
 [470848000,4805789760,4602213896],
 [605065728,4602213896,1164296272],
 [605065728,4602213896,1701167184],
 [470848000,4805789760,4602213896],
 [621842944,374485568,4602213896],
 [2651886080,3612214336,623910920],
 [504402432,357450304,4602213896],
 [504402432,357450304,4602213896],
 [504402432,623910920,3341616352],
 [2769326592,3612214336,506470408],
 [621842944,374485568,4602213896],
 [621842944,506470408,1684389968],
 [353407488,4682036800,4602213896],
 [353407488,4665259584,4602213896],
 [353407488,1552499720,4534056584],
 [370184704,3578676288,4602213896],
 [370184704,3578676288,4602213896],
 [386961920,3578676288,4602213896],
 [370184704,1686717448,1197842512],
 [386961920,4665259584,4602213896],
 [2668663296,4671572032,607133704],
 [605065728,1580212232,4549937288],
 [2769326592,2674525248,506470408],
 [621842944,4805765184,4602213896],
 [621842944,506470408,1684389968],
 [504402432,1680875528,1600554120],
 [521179648,4805765184,4602213896],
 [521179648,607133704,2240135888]],
[[336105984,4822599744,2636219544],
 [342409728,2776974032,1193903392],
 [476627456,3476039688,1583776904],
 [476684296,625283792,2651882648],
 [1416144896,2374616072,1580206216],
 [476684296,625283792,2651882648],
 [476627456,3476039688,4533160072],
 [342409728,1697646728,610902024,504402584],
 [342409728,2776974032,610902024,504402584],
 [2617807360,4688382016,3580405760,3325036688,1600233752],
 [2752025088,2674558016,376021280],
 [604541440,4805797952,4415555728],
 [604541440,4415555728,376021280],
 [604541440,4805797952,4415555728],
 [604541440,4805797952,4415555728],
 [2617807360,2657780800,392798496],
 [470323712,2658305088,392798496],
 [470323712,4822575168,3325036688],
 [470323712,3325036688,1199912736],
 [470323712,4805797952,3341813904],
 [470323712,4805797952,3341813904],
 [3848579136,2357838856,1194330256],
 [470323712,1183135312,4415727824],
 [470323712,2652996888,1431192576,2651096128,1125155992],
 [2617807360,4671572032,3613960192,476692488],
 [470323712,4805789760,3613960192,208257032],
 [604541440,1160775824,509714712],
 [604541440,509714712,2768536640,1448228352,208257032],
 [470323712,4805789760,392798496],
 [621318656,374485568,3476031624],
 [2651361792,3612214336,627679240],
 [503878144,357450304,3476031624],
 [503878144,357450304,3341387040],
 [503878144,627679240,2623849024,238170248],
 [2768802304,3612214336,510238728],
 [621318656,374485568,3341387040],
 [621318656,510238728,2755998288],
 [352883200,4682036800,3459254408],
 [352883200,4665259584,3476031624],
 [352883200,1550434312,1459913792,1192403152],
 [369660416,3578676288,4549773448],
 [369660416,3578676288,4549773448],
 [386437632,3578676288,4532996232],
 [369660416,610910216,2772767440],
 [386437632,4665259584,3442477192],
 [2668139008,4671572032,610902024],
 [604541440,1583980552,1697646728],
 [2768802304,2674525248,510238728],
 [621318656,4805765184,4818208904],
 [621318656,510238728,4818208904],
 [503878144,1684643848,1600554120],
 [520655360,4805765184,3845130376],
 [520655360,610902024,3845130376]],
[[342397440,4822599744,3545243656],
 [342409728,3545243656,2776974032],
 [476627456,3545243656,1583776904],
 [3545243656,2368619528,2651882648],
 [1416144896,3545243656,2252681808],
 [3545243656,2368619528,2651882648],
 [476627456,3545243656,4533160072],
 [342409728,3545243656,2240102992],
 [342409728,3545243656,2776974032],
 [2624098816,4688382016,3545243656],
 [2758316544,2674558016,3545243656],
 [610832896,4805797952,3545243656],
 [610832896,3545243656,4670924800,208257032,4414507152],
 [610832896,4805797952,3545243656],
 [610832896,4805797952,3545243656],
 [2624098816,2657780800,3545243656],
 [476615168,2658305088,3545243656],
 [476615168,4822575168,3545243656],
 [476615168,3545243656,1199912736],
 [476615168,4805797952,3545243656],
 [476615168,4805797952,3545243656],
 [4805797952,3545243656,477139608],
 [476615168,3545243656,1183135312],
 [476615168,3545243656,1431192576,2651096152],
 [2624098816,4671572032,3545243656],
 [476615168,4805789760,3545243656],
 [610832896,3545243656,1451570784],
 [610832896,3545243656,1448228352,1125155992,2864248171741163449893028122,2864248171741163449893028066],
 [476615168,4805789760,3545243656],
 [627610112,374485568,3545243656],
 [2657653248,3612214336,3545243656],
 [510169600,357450304,3545243656],
 [510169600,357450304,3545243656],
 [510169600,3545243656,629490384],
 [2775093760,3612214336,3545243656],
 [627610112,374485568,3545243656],
 [627610112,3545243656,2755998288],
 [359174656,4682036800,3545243656],
 [359174656,4665259584,3545243656],
 [359174656,3545243656,4531041928],
 [375951872,3578676288,3545243656],
 [375951872,3578676288,3545243656],
 [392729088,3578676288,3545243656],
 [375951872,3545243656,3442361480],
 [392729088,4665259584,3545243656],
 [2674430464,4671572032,3545243656],
 [610832896,3545243656,4549937288],
 [2775093760,2674525248,3545243656],
 [627610112,4805765184,3545243656],
 [627610112,3545243656,373633824],
 [510169600,3545243656,1600554120],
 [526946816,4805765184,3545243656],
 [526946816,3545243656,2240103120]],
[[1720009792,2369795720,1602596952],
 [1416676352,2655008392,2774909648],
 [1550894080,1583776904,3408666832],
 [1416676352,2655008392,625316560],
 [1416676352,2655008392,625316560],
 [1416676352,2655008392,625316560],
 [1550886912,2386572936,2238038608],
 [1416669184,2386572936,2238038608],
 [1552234048,2386572936,2774909648],
 [3580930048,1720009792,205534856],
 [2758853632,2674558016,3408666832],
 [2758853632,1703232576,3408666832],
 [2758853632,1703232576,3408666832],
 [2758853632,1703232576,3408666832],
 [2758853632,1703232576,3408666832],
 [2624635904,2657780800,3408666832],
 [2624635904,2658305088,3408666832],
 [1433453568,1602565696,473970312],
 [3580930048,1602565696,205534856],
 [2624635904,1703232576,1183166544],
 [2624635904,1703232576,3408666832],
 [1703232576,2355676168,3408666832],
 [2624635904,1434797120,1183166544],
 [2624635904,1703232576,1179661968],
 [3614484480,1703232576,205534856],
 [3614484480,1703232576,205534856],
 [1448228352,1703232576,3408666832],
 [1448228352,1703232576,3408666832],
 [1467000832,1703232576,205534856],
 [3849372672,374485568,3408666832],
 [3580937216,3612214336,239089288],
 [3849372672,2625979456,3408666832],
 [3580937216,2625979456,239089288],
 [3580937216,2625979456,239089288],
 [3849372672,3612214336,3408666832],
 [3849372672,374485568,3408666832],
 [3849372672,1686455360,3408666832],
 [1550894080,4689573440,3408666832],
 [1550894080,4672796224,3408666832],
 [1550894080,4534056584,1197842512],
 [2758853632,3582280768,3408666832],
 [2758853632,3582280768,3408666832],
 [2624635904,3582280768,4534056584],
 [1685111808,1197842512,4667356672,3408666832,195281753513907139161625882,195281753513907139161625826],
 [1550894080,4672796224,3408666832],
 [3564152832,1703232576,255866504],
 [3832588288,1703232576,2403350152],
 [2775630848,2674525248,3408666832],
 [2775630848,1686455360,2671785608],
 [2775630848,1686455360,2671785608],
 [1685111808,1602565696,3408666832],
 [1416676352,1585788480,524301960],
 [3564152832,1585788480,255866504]],
[[1602565696,3326093520,2640417432],
 [1552234048,509711000,2385655304,476422232,3272413920,281,225],
 [1550362624,1583776904,3272413920],
 [474296896,3342870736,2651882648],
 [1416144896,2252681808,3342870736],
 [608514624,3342870736,2651882648],
 [1550362624,4533160072,3272413920],
 [1416144896,509711000,1418016320,3272413920,281,225],
 [1552234048,509711000,2385655304,476422232,3272413920,281,225],
 [3580405760,1468347968,205533320],
 [4670924800,2674558016,3272413920],
 [4670924800,3309316304,3272413920],
 [4670924800,3309316304,3272413920],
 [1448228352,3846187216,3272413920],
 [1448228352,3846187216,3272413920],
 [4687702016,2657780800,205533320],
 [4687702016,2658305088,205533320],
 [3580405760,1602565696,473968776],
 [3580405760,1602565696,205533320],
 [1431192576,1585788480,3580405760,473968776],
 [1431192576,1585788480,3580405760,205533320],
 [1585788480,3846187216,476156568],
 [1431192576,1585788480,4416612560],
 [1431192576,1585788480,4416612560],
 [3613960192,1451570752,205533320],
 [3613960192,1585788480,205533320],
 [1448228352,3272413920,1449699328,476168344,1626308944106127608240968090,1626308944106127608240967922],
 [1448228352,3272413920,1585788480,509976664,476168344,23017998290548684504469914,23017998290548684504469746],
 [1466476544,1585788480,205533320],
 [3848841216,2755998272,1583456536],
 [3612214336,239087752,3272413920],
 [1701357568,2621780544,511815960],
 [1432922112,1552234048,239087752],
 [1552234048,239087752,622862544,511815960],
 [2621780544,1193287888,509714712],
 [1449699328,2755998272,3342870736],
 [2755998272,3342870736,509714712],
 [3580405760,608514624,1600233752],
 [3576579072,4672796224,2271318752],
 [3576579072,1193287888,2657194776],
 [4670924800,3578676288,3272413920],
 [4667356672,1696604368,3272413920],
 [4687702016,474296896,1159733456],
 [4667356672,2768573136,1466015968],
 [3613960192,608514624,1583456536],
 [3563628544,1451570752,255864968],
 [3832064000,373633600,4549937288],
 [4670924800,2672112192,1142956240],
 [4670924800,3292539088,3272413920],
 [4670924800,3292539088,3272413920],
 [1684580352,2672112192,2237764320],
 [3563628544,1585788480,524300424],
 [3563628544,1585788480,255864968]],
[[4602237440,4822599744,3545243656],
 [4602237440,3545243656,2385655304],
 [4602237440,3545243656,3475908616],
 [4602237440,3545243656,2368619528],
 [4602237440,3545243656,2368619528],
 [4602237440,3545243656,2368619528],
 [4602237440,3545243656,3475908616],
 [4602237440,3545243656,2385655304],
 [4602237440,3545243656,2385655304],
 [4602237440,4688382016,3545243656],
 [4602237440,2674558016,3545243656],
 [4602237440,4805797952,3545243656],
 [4602237440,3545243656,609260032,612962816],
 [4602237440,1448228352,3545243656],
 [4602237440,1448228352,3545243656],
 [4602237440,2657780800,3545243656],
 [4602237440,2658305088,3545243656],
 [4602237440,4822575168,3545243656],
 [4602237440,3545243656,475042304,478745088],
 [4602237440,1431192576,3545243656],
 [4602237440,1431192576,3545243656],
 [4602237440,4805797952,3545243656],
 [4602237440,1431192576,3545243656],
 [4602237440,1431192576,3545243656],
 [4602237440,4671572032,3545243656],
 [4602237440,4805789760,3545243656],
 [4602237440,1448228352,3545243656],
 [4602237440,1448228352,3545243656],
 [4602237440,4805789760,3545243656],
 [4602237440,1584572416,3545243656],
 [4602237440,3612214336,3545243656],
 [4602237440,4801603584,3545243656],
 [4602237440,357450304,3545243656],
 [4602237440,3545243656,238170248],
 [4602237440,3612214336,3545243656],
 [4602237440,374485568,3545243656],
 [4602237440,3545243656,221134984],
 [4602237440,4682036800,3545243656],
 [4602237440,3576579072,3545243656],
 [4602237440,3576579072,3545243656],
 [4602237440,3578676288,3545243656],
 [4602237440,4667356672,3545243656],
 [4602237440,3578676288,3545243656],
 [4602237440,4667356672,3545243656],
 [4602237440,4665259584,3545243656],
 [4602237440,4671572032,3545243656],
 [4602237440,1584539648,3545243656],
 [4602237440,2674525248,3545243656],
 [4602237440,4805765184,3545243656],
 [4602237440,3545243656,2265658144],
 [4602237440,4801570816,3545243656],
 [4602237440,4805765184,3545243656],
 [4602237440,3545243656,2232042208]],
[[336630272,4822599744,4602213896],
 [1418278400,2387621384,1191479376],
 [475050496,4602213896,1583776904],
 [340832768,4602213896,2659299992],
 [340832768,4602213896,2659299992],
 [340832768,4602213896,2659299992],
 [475050496,4602213896,4533160072],
 [1418278400,2387621384,1157924944],
 [1418278400,2387621384,4614820376],
 [2618331648,4688382016,4602213896],
 [2752549376,2674558016,4602213896],
 [605065728,1451832832,4414507152],
 [605065728,4602213896,1164034272],
 [605065728,1451832832,4414507152],
 [605065728,1451832832,4414507152],
 [2618331648,2657780800,4602213896],
 [470848000,2658305088,4602213896],
 [470848000,4822575168,4602213896],
 [470848000,4602213896,1602335000],
 [470848000,4805797952,4602213896],
 [470848000,4805797952,4602213896],
 [3848579136,4602213896,478253720],
 [470848000,4602213896,4415727824],
 [470848000,4602213896,1585557784],
 [2618331648,4671572032,4602213896],
 [470848000,4805789760,4602213896],
 [605065728,1451832832,1159727248],
 [605065728,1451832832,4602213896,509714712],
 [470848000,4805789760,4602213896],
 [621842944,512308736,3475899528],
 [2651886080,3612214336,623910920],
 [504402432,357450304,4602213896],
 [504402432,357450304,4602213896],
 [504402432,623910920,3272410336],
 [2769326592,378091008,3612214336],
 [621842944,378091008,2621453960],
 [621842944,378091008,2621453960],
 [353407488,478754304,3458205832],
 [353407488,478754304,3474983048],
 [353407488,478754304,4534056584],
 [370184704,1686713856,4548724872],
 [370184704,1686713856,4548724872],
 [386961920,478754304,4534056584],
 [370184704,1686713856,1197842528],
 [386961920,478754304,3441428616],
 [2668663296,4671572032,607133704],
 [605065728,512308736,2403350152],
 [2769326592,378091008,2674525248],
 [621842944,378091008,2671785608],
 [621842944,378091008,2671785608],
 [504402432,1680875528,1600554120],
 [521179648,4805765184,4602213896],
 [521179648,607133704,2239873760]],
[[336105984,4822599744,4602213896],
 [1416152064,4602213896,2239873680],
 [1550369792,4602213896,1583776904],
 [1416152064,2374583304,2656056968],
 [1416152064,2374583304,2656056968],
 [1416152064,2374583304,2656056968],
 [1550362624,4602213896,4533160072],
 [1416144896,4602213896,2240135760],
 [606674952,2387621384,2239873680],
 [2617807360,4688382016,4602213896],
 [2752025088,2674558016,4602213896],
 [604541440,4805797952,4602213896],
 [604541440,4602213896,1701167184],
 [604541440,4805797952,4602213896],
 [604541440,4805797952,4602213896],
 [2617807360,2657780800,4602213896],
 [470323712,2658305088,4602213896],
 [470323712,4822575168,4602213896],
 [470323712,4602213896,1598140696],
 [470323712,4805797952,4602213896],
 [470323712,4805797952,4602213896],
 [1701102656,2357806088,1194330256],
 [470323712,4602213896,625320016],
 [470323712,4602213896,625320016],
 [2617807360,4671572032,4602213896],
 [470323712,4805789760,4602213896],
 [604541440,4602213896,1164296272],
 [604541440,4602213896,1701167184],
 [470323712,4805789760,4602213896],
 [621318656,374485568,4602213896],
 [2651361792,3612214336,623452168],
 [503878144,357450304,4602213896],
 [503878144,357450304,4602213896],
 [503878144,623452168,1682978440],
 [2768802304,3612214336,506011656],
 [621318656,374485568,4602213896],
 [621318656,506011656,2622502536],
 [352883200,4682036800,4602213896],
 [352883200,4665259584,4602213896],
 [352883200,1552499720,4535105160],
 [369660416,3578676288,4602213896],
 [369660416,3578676288,4602213896],
 [386437632,3578676288,4602213896],
 [369660416,1686717448,1195745360],
 [386437632,4665259584,4602213896],
 [2668139008,4671572032,606674952],
 [604541440,1579753480,2404398728],
 [2768802304,2674525248,506011656],
 [621318656,4805765184,4602213896],
 [621318656,506011656,2672834184],
 [503878144,1680416776,1600554120],
 [520655360,4805765184,4602213896],
 [520655360,606674952,3845130376]],
[[336105984,4822599744,2367784072],
 [342409728,2770437256,2385655304,504402584],
 [476627456,3476039688,3441525896],
 [472489992,625021584,2651882648],
 [1416144896,2374616072,1580206216],
 [472489992,625021584,2651882648],
 [476627456,3476039688,1696695432],
 [342409728,1696695432,2385655304,504402584],
 [342409728,2770437256,2385655304,504402584],
 [2617807360,4688382016,356851936],
 [2752025088,2674558016,1397039392],
 [604541440,4805797952,4415555728],
 [604541440,4415555728,1397039392],
 [604541440,4805797952,4415555728],
 [604541440,4805797952,4415555728],
 [2617807360,2657780800,1397039392],
 [470323712,2658305088,1397039392],
 [470323712,4822575168,3325036688],
 [470323712,3325036688,356851936],
 [470323712,4805797952,3341813904],
 [470323712,4805797952,3341813904],
 [3848579136,2357838856,1194330256],
 [470323712,625287248,1177553040],
 [470323712,625287248,2652996888],
 [2617807360,4671572032,390406368],
 [470323712,4805789760,390406368],
 [604541440,1160775824,505520408],
 [604541440,505520408,2768536640,1448228352,208257032],
 [470323712,4805789760,390406240],
 [621318656,374485568,3475080328],
 [2651361792,3612214336,623484936],
 [503878144,357450304,3475080328],
 [503878144,357450304,1397039392],
 [503878144,623484936,1145122960],
 [2768802304,3612214336,506044424],
 [621318656,374485568,1397039392],
 [621318656,506044424,2755998288],
 [352883200,4682036800,2384561288],
 [352883200,4665259584,2401338504],
 [352883200,1550434312,1195712592],
 [369660416,3578676288,2401338504],
 [369660416,3578676288,2401338504],
 [386437632,3578676288,2384561288],
 [369660416,610910216,1195712592],
 [386437632,4665259584,2367784072],
 [2668139008,4671572032,606707720],
 [604541440,1579786248,1697646728],
 [2768802304,2674525248,506044424],
 [621318656,4805765184,2669773960],
 [621318656,506044424,4818208904],
 [503878144,1680449544,1600554120],
 [520655360,4805765184,2770437256],
 [520655360,606707720,3845130376]],
[[336138752,4822599744,2367718536],
 [1418281984,2770371720,507876120],
 [1552499712,3479742472,1583776904],
 [1418281984,2372453384,2252452496],
 [1418281984,2372453384,2252714576],
 [1418281984,2372453384,2252452496],
 [4602213888,1546166280,4533160072],
 [4602213888,606642184,2238038608],
 [4602213888,606642184,2237776528],
 [2617840128,3578800128,4688382016],
 [2752057856,4669319168,2674558016],
 [604574208,1448097280,1166393424],
 [604574208,4669319168,1703264336],
 [604574208,1448097280,1166393424],
 [604574208,1448097280,1703264336],
 [2617840128,4686096384,2657780800],
 [470356480,4686096384,2658305088],
 [470356480,3578800128,1195749456],
 [470356480,3578800128,1598402648],
 [470356480,3578800128,1178972240],
 [470356480,3578800128,1581625432],
 [4602213888,4805797952,2355676168],
 [470356480,1431316480,1178972240],
 [470356480,625320016,1179661968],
 [2617840128,3612354560,4671572032],
 [470356480,3612354560,4805789760],
 [604574208,1448097280,1166393424],
 [604574208,1448097280,1703264336],
 [470356480,1464870912,4805789760],
 [621351424,508573184,1545634952],
 [2651394560,3612214336,623419400],
 [503910912,1699751936,1545634952],
 [503910912,1431316480,1679852680],
 [503910912,623419400,1145155728],
 [2768835072,374355456,3612214336],
 [621351424,374355456,1545634952],
 [621351424,374355456,2619376776],
 [352915968,475018752,2384495752],
 [352915968,475018752,2401272968],
 [352915968,475018752,2384495752],
 [369693184,1682978304,2401272968],
 [369693184,1682978304,2401272968],
 [386470400,475018752,2384495752],
 [369693184,1682978304,2367718536],
 [386470400,475018752,2367718536],
 [2668171776,3562022912,4671572032],
 [604574208,508573184,1696629896],
 [2768835072,374355456,2674525248],
 [621351424,374355456,2669708424],
 [621351424,374355456,2669708424],
 [503910912,1682974720,3441460360],
 [520688128,3562022912,2770371720],
 [520688128,3562022912,2770371720]],
[[336171520,4822599744,2367718536],
 [342475264,2770371720,2385655304,503681816],
 [476692992,3479742472,1583776904],
 [1418314752,2652931208,625021584],
 [1418314752,1579189384,625021584],
 [1418314752,2652931208,625021584],
 [476692992,3479742472,4533160072],
 [342475264,1696629896,1414539264,503681816],
 [342475264,2770371720,2385655304,503681816],
 [2617872896,3578800128,4688382016],
 [2752090624,4669319168,2674558016],
 [604606976,4669319168,1166360656],
 [604606976,4669319168,1703231568],
 [604606976,4669319168,1166360656],
 [604606976,4669319168,1703231568],
 [2617872896,4686096384,2657780800],
 [470389248,4686096384,2658305088],
 [470389248,3578800128,1195716688],
 [470389248,3578800128,4821387544],
 [470389248,3578800128,1178939472],
 [470389248,3578800128,4804618520],
 [1703265344,608244368,1192233104],
 [470389248,1431316480,1178939472],
 [470389248,625287248,2652931352],
 [2617872896,3612354560,4671572032],
 [470389248,3612354560,4805789760],
 [604606976,1448093696,1166360656],
 [604606976,1703231568,505454872],
 [470389248,1464870912,4805789760],
 [621384192,1582311424,1549844616],
 [2651427328,3612214336,623419400],
 [503943680,1699751936,1545634952],
 [503943680,1431316480,1679852680],
 [503943680,623419400,1145122960],
 [2768867840,3612214336,505978888],
 [621384192,1448093696,1549844616],
 [621384192,505978888,1686454352],
 [352948736,4682036800,2384495752],
 [352948736,4665259584,2401272968],
 [352948736,1550368776,1195712592],
 [369725952,3578676288,2401272968],
 [369725952,3578676288,2401272968],
 [386503168,3578676288,2384495752],
 [369725952,610844680,1195712592],
 [386503168,4665259584,2367718536],
 [2668204544,3562022912,4671572032],
 [604606976,1582311424,1700839560],
 [2768867840,4669319168,2674525248],
 [621384192,4669319168,2669708424],
 [621384192,4669319168,2669708424],
 [503943680,1682974720,3441460360],
 [520720896,3562022912,2770371720],
 [520720896,3562022912,2770371720]],
[[336138752,4822599744,2367784072],
 [344539648,2387621384,2770437256],
 [478753280,3476039688,3441525896],
 [344535552,2372518920,2656056968],
 [344535552,2372518920,2656056968],
 [344535552,2372518920,2656056968],
 [478753280,3476039688,1696695432],
 [344539648,2387621384,1696695432],
 [344539648,2387621384,2770437256],
 [2617840128,3576702976,4688382016],
 [2752057856,4667222016,2674558016],
 [604574208,1448097280,1164216400],
 [604574208,4667222016,3848570960],
 [604574208,1448097280,1164216400],
 [604574208,1448097280,3848579152],
 [2617840128,4683999232,2657780800],
 [470356480,4683999232,2658305088],
 [470356480,3576702976,1195683920],
 [470356480,3576702976,3328215184],
 [470356480,3576702976,1178906704],
 [470356480,3576702976,3344992400],
 [4602213888,4805797952,2355741704],
 [470356480,1429219328,1178906704],
 [470356480,625254480,3339454672],
 [2617840128,3610257408,4671572032],
 [470356480,3610257408,4805789760],
 [604574208,1448097280,1164216400],
 [604574208,1448097280,1397792792],
 [470356480,1462773760,4805789760],
 [621351424,508573184,1552007304],
 [2651394560,3612214336,623484936],
 [503910912,1697654784,1552003208],
 [503910912,1429219328,1686220936],
 [503910912,623484936,1682978440],
 [2768835072,374355456,3612214336],
 [621351424,374355456,1552007304],
 [621351424,374355456,1552007304],
 [352915968,475018752,2384561288],
 [352915968,475018752,2401338504],
 [352915968,475018752,2384561288],
 [369693184,1682978304,2401338504],
 [369693184,1682978304,2401338504],
 [386470400,475018752,2384561288],
 [369693184,1682978304,2367784072],
 [386470400,475018752,2367784072],
 [2668171776,3559925760,4671572032],
 [604574208,508573184,1703002248],
 [2768835072,374355456,2674525248],
 [621351424,374355456,2669773960],
 [621351424,374355456,2669773960],
 [503910912,1680877568,1602334856],
 [520688128,3559925760,2770437256],
 [520688128,3559925760,2770437256]],
[[336171520,4822599744,4602213896],
 [344572416,4602213896,1197770832],
 [478786048,4602213896,1583776904],
 [344568320,4602213896,1197770832],
 [344568320,4602213896,2252649040],
 [344568320,4602213896,624988816],
 [478786048,4602213896,4533160072],
 [344572416,4602213896,1164216400],
 [344572416,4602213896,507548312],
 [2617872896,3576702976,4688382016],
 [2752090624,4667222016,2674558016],
 [604606976,1448097280,1164230736],
 [604606976,4667222016,1701101648],
 [604606976,1448097280,1164230736],
 [604606976,1448097280,1701101648],
 [2617872896,4683999232,2657780800],
 [470389248,4683999232,2658305088],
 [470389248,3576702976,1195683920],
 [470389248,3576702976,3328215184],
 [470389248,3576702976,1178906704],
 [470389248,3576702976,3344992400],
 [1701168192,4602213896,1197770832],
 [470389248,1429219328,1178906704],
 [470389248,4602213896,625254480],
 [2617872896,3610257408,4671572032],
 [470389248,3610257408,4805789760],
 [604606976,1448097280,1164230736],
 [604606976,1448097280,1701101648],
 [470389248,1462773760,4805789760],
 [621384192,508573184,1551974536],
 [2651427328,3612214336,623452168],
 [503943680,1697654784,1551970440],
 [503943680,1429219328,1686188168],
 [503943680,623452168,1682978440],
 [2768867840,374355456,3612214336],
 [621384192,374355456,1551974536],
 [621384192,374355456,1551974536],
 [352948736,475018752,2384528520],
 [352948736,475018752,2401305736],
 [352948736,475018752,2384528520],
 [369725952,1682978304,2401305736],
 [369725952,1682978304,2401305736],
 [386503168,475018752,2384528520],
 [369725952,1682978304,2367751304],
 [386503168,475018752,2367751304],
 [2668204544,3559925760,4671572032],
 [604606976,508573184,1702969480],
 [2768867840,374355456,2674525248],
 [621384192,374355456,2669741192],
 [621384192,374355456,2669741192],
 [503943680,1680877568,1602302088],
 [520720896,3559925760,2770404488],
 [520720896,3559925760,2770404488]],
[[336073216,4822599744,208707592,1090783512],
 [342376960,2777006800,1193870624],
 [476594688,3476072456,1583776904],
 [1416119296,2374583304,477143048,2651063576],
 [1416119296,2374583304,1580238984],
 [1416119296,2374583304,477143048,2651063576],
 [476594688,3476072456,4533160072],
 [342376960,1697679496,2385655304,503583512],
 [342376960,2777006800,611360776,503583512],
 [2617774592,4688382016,1181794448,1600168216],
 [2751992320,2674558016,611368968,1090783512],
 [604508672,4805797952,4415588496],
 [604508672,4415588496,3842245696,2357806088],
 [604508672,4805797952,4415588496],
 [604508672,4805797952,4415588496],
 [2617774592,2657780800,477151240,1090783512],
 [470290944,2658305088,208715784,1090783512],
 [470290944,4822575168,3325069456],
 [470290944,3325069456,1195751200],
 [470290944,4805797952,3341846672],
 [470290944,4805797952,3341846672],
 [1701069888,2357806088,1194363024],
 [470290944,1178973776,4415727824],
 [470290944,3609789728,1432896512,1431192576],
 [2617774592,4671572032,477151240,1090783512],
 [470290944,4805789760,208715784,1090783512],
 [604508672,1165017232,1447409248],
 [604508672,1165017232,1448228352,2768503872,509649176],
 [470290944,4805789760,208715784,1090783512],
 [621285888,374485568,3476064392],
 [2651329024,3612214336,628137992],
 [503845376,357450304,3476064392],
 [503845376,357450304,3341354272],
 [503845376,628137992,3341354272],
 [2768769536,3612214336,510697480],
 [621285888,374485568,3341354272],
 [621285888,510697480,2756031056],
 [352850432,4682036800,3459287176],
 [352850432,4665259584,3476064392],
 [352850432,1550893064,1462306080],
 [369627648,3578676288,4549806216],
 [369627648,3578676288,4549806216],
 [386404864,3578676288,4533029000],
 [369627648,611368968,2772800208],
 [386404864,4665259584,3442509960],
 [2668106240,4671572032,611360776],
 [604508672,1584439304,4549937288],
 [2768769536,2674525248,510697480],
 [621285888,4805765184,4818241672],
 [621285888,510697480,2269492000],
 [503845376,1685102600,1600554120],
 [520622592,4805765184,3845163144],
 [520622592,611360776,2240135888]],
[[342364672,4822599744,4602245128],
 [342376960,4602245128,2777006800],
 [476594688,4602245128,1583776904],
 [1416119296,4602245128,625316560],
 [1416119296,4602245128,2252714576],
 [1416119296,4602245128,625316560],
 [476594688,4602245128,4533160072],
 [342376960,4602245128,2240135760],
 [342376960,4602245128,2777006800],
 [2624066048,4688382016,4602245128],
 [2758283776,2674558016,4602245128],
 [610800128,4805797952,4602245128],
 [610800128,4602245128,4414539920,1166098656],
 [610800128,4805797952,4602245128],
 [610800128,4805797952,4602245128],
 [2624066048,2657780800,4602245128],
 [476582400,2658305088,4602245128],
 [476582400,4822575168,4602245128],
 [476582400,4602245128,1195751200],
 [476582400,4805797952,4602245128],
 [476582400,4805797952,4602245128],
 [4805797952,4602245128,2357806088,1193314448],
 [476582400,4602245128,1178973776],
 [476582400,4602245128,1432896512,1431192576],
 [2624066048,4671572032,4602245128],
 [476582400,4805789760,4602245128],
 [610800128,4602245128,1447409248],
 [610800128,4602245128,1448228352,1163968656,1762132859283451886420394250,1762132859283451886420394082],
 [476582400,4805789760,4602245128],
 [627577344,374485568,4602245128],
 [2657620480,3612214336,626040840],
 [510136832,357450304,4602245128],
 [510136832,357450304,4602245128],
 [510136832,626040840,3340829920],
 [2775060992,3612214336,508600328],
 [627577344,374485568,4602245128],
 [627577344,508600328,2756031056],
 [359141888,4682036800,4602245128],
 [359141888,4665259584,4602245128],
 [359141888,4602245128,4531041928],
 [375919104,3578676288,4602245128],
 [375919104,3578676288,4602245128],
 [392696320,3578676288,4602245128],
 [375919104,4602245128,3442361480],
 [392696320,4665259584,4602245128],
 [2674397696,4671572032,609263624],
 [610800128,1582342152,4549937288],
 [2775060992,2674525248,508600328],
 [627577344,4805765184,4602245128],
 [627577344,508600328,1149321440],
 [510136832,1683005448,1600554120],
 [526914048,4805765184,4602245128],
 [526914048,609263624,2240135888]],
[[336597504,4822599744,204513288,1090783512],
 [342901248,2777006800,1193870624],
 [477118976,3476072456,1583776904],
 [1416643584,2374583304,472948744,2657355032],
 [1416643584,2374583304,1579190408],
 [1416643584,2374583304,472948744,2657355032],
 [477118976,3476072456,4533160072],
 [342901248,1696630920,2385655304,503583512],
 [342901248,2777006800,607166472,503583512],
 [2618298880,4688382016,1720041552,1595973912],
 [2752516608,2674558016,611368968,1090783512],
 [605032960,4805797952,4415588496],
 [605032960,1703264336,4415588496],
 [605032960,4805797952,4415588496],
 [605032960,4805797952,4415588496],
 [2618298880,2657780800,477151240,1090783512],
 [470815232,2658305088,208715784,1090783512],
 [470815232,4822575168,3325069456],
 [470815232,3325069456,1199681824],
 [470815232,4805797952,3341846672],
 [470815232,4805797952,3341846672],
 [1701069888,2357806088,1194363024],
 [470815232,1183166544,4415727824],
 [470815232,1703264336,3609789728],
 [2618298880,4671572032,477151240,1090783512],
 [470815232,4805789760,208715784,1090783512],
 [605032960,1166393424,505454872],
 [605032960,1703264336,505454872],
 [470815232,4805789760,208715784,1090783512],
 [621810176,374485568,3475015816],
 [2651853312,3612214336,623943688],
 [504369664,357450304,3475015816],
 [504369664,357450304,3341354272],
 [504369664,623943688,3341354272],
 [2769293824,3612214336,506503176],
 [621810176,374485568,3341354272],
 [621810176,506503176,1686487120],
 [353374720,4682036800,3458238600],
 [353374720,4665259584,3475015816],
 [353374720,1550893064,1462306080],
 [370151936,3578676288,4548757640],
 [370151936,3578676288,4548757640],
 [386929152,3578676288,4531980424],
 [370151936,611368968,2772800208],
 [386929152,4665259584,3441461384],
 [2668630528,4671572032,607166472],
 [605032960,1580245000,4549937288],
 [2769293824,2674525248,506503176],
 [621810176,4805765184,4817193096],
 [621810176,506503176,1686487120],
 [504369664,1680908296,1600554120],
 [521146880,4805765184,3844114568],
 [521146880,607166472,2240135888]],
[[336073216,4822599744,1195718432,3859022912,23139775912303416482792386,23139775912303416482791994],
 [342376960,2776974032,1193903392],
 [476594688,3476072456,1583776904],
 [1552532488,625283792,2651063576],
 [1552532488,1580238984,625283792],
 [1552532488,625283792,2651063576],
 [476594688,3476072456,4533160072],
 [342376960,1697679496,2385655304,503583512],
 [342376960,2776974032,2385655304,503583512],
 [2617774592,4688382016,3325069456,1464153696],
 [2751992320,2674558016,2760492040,3573810240,2667840576],
 [604508672,4805797952,4415588496],
 [604508672,4415588496,3842245696,2357838856],
 [604508672,4805797952,4415588496],
 [604508672,4805797952,4415588496],
 [2617774592,2657780800,2626274312,3573810240,2651063360],
 [470290944,2658305088,2357838856,3842245696,2651063360],
 [470290944,4822575168,3325069456],
 [470290944,3325069456,1195718432],
 [470290944,4805797952,3341846672],
 [470290944,4805797952,3341846672],
 [4805797952,2357838856,1194363024],
 [470290944,1178941008,4415727824],
 [470290944,3609822496,1431192576,2651063360],
 [2617774592,4671572032,3308292240,1447376480],
 [470290944,4805789760,3308292240,1178941216],
 [604508672,1160808592,1447376480],
 [604508672,1448228352,2768503872,3,1321828844794941858416034562,1321828844794941858416034338,1559219334957057370036666722,1559219334957057370036666666],
 [470290944,4805789760,1178941216,3842245696,23139775912303416482792322,23139775912303416482791986],
 [621285888,374485568,3476064392],
 [2651329024,3612214336,3851011080],
 [503845376,357450304,3476064392],
 [503845376,357450304,3341387040],
 [503845376,3851011080,2623816256,238170248],
 [2768769536,3612214336,3851011080,2617508928,3607364672],
 [621285888,374485568,3341387040],
 [621285888,2755998288,3341387040],
 [352850432,4682036800,3459287176],
 [352850432,4665259584,3476064392],
 [352850432,1552532488,1459881024,1192403152],
 [369627648,3578676288,4549806216],
 [369627648,3578676288,4549806216],
 [386404864,3578676288,4533029000],
 [369627648,1686750216,2772767440],
 [386404864,4665259584,3442509960],
 [2668106240,4671572032,3828393992],
 [604508672,1580247048,4549937288],
 [2768769536,2674525248,4801472520],
 [621285888,4805765184,4818241672],
 [621285888,4801472520,2269459232],
 [503845376,1686750216,1600554120],
 [520622592,4805765184,3845163144],
 [520622592,3828393992,2240103120]],
[[336597504,4822599744,204513288,1090783512],
 [342901248,2776974032,1193903392],
 [477118976,3476072456,1583776904],
 [472948744,2374616072,612708432,1090783512],
 [472948744,2374616072,2252681808],
 [472948744,2374616072,612708432,1090783512],
 [477118976,3476072456,4533160072],
 [342901248,1696630920,2385655304,503583512],
 [342901248,2776974032,607166472,503583512],
 [2618298880,4688382016,1720008784,1595973912],
 [2752516608,2674558016,611368968,1090783512],
 [605032960,4805797952,4415588496],
 [605032960,1703231568,4415588496],
 [605032960,4805797952,4415588496],
 [605032960,4805797952,4415588496],
 [2618298880,2657780800,477151240,1090783512],
 [470815232,2658305088,208715784,1090783512],
 [470815232,4822575168,3325069456],
 [470815232,3325069456,1199649056],
 [470815232,4805797952,3341846672],
 [470815232,4805797952,3341846672],
 [4805797952,2357838856,1194363024],
 [470815232,1183133776,4415727824],
 [470815232,1703231568,3609822496],
 [2618298880,4671572032,477151240,1090783512],
 [470815232,4805789760,208715784,1090783512],
 [605032960,1166360656,505454872],
 [605032960,1703231568,505454872],
 [470815232,4805789760,208715784,1090783512],
 [621810176,374485568,3475015816],
 [2651853312,3612214336,623943688],
 [504369664,357450304,3475015816],
 [504369664,357450304,3341387040],
 [504369664,623943688,3341387040],
 [2769293824,3612214336,506503176],
 [621810176,374485568,3341387040],
 [621810176,506503176,1686454352],
 [353374720,4682036800,3458238600],
 [353374720,4665259584,3475015816],
 [353374720,1550893064,1462338848],
 [370151936,3578676288,4548757640],
 [370151936,3578676288,4548757640],
 [386929152,3578676288,4531980424],
 [370151936,611368968,2772767440],
 [386929152,4665259584,3441461384],
 [2668630528,4671572032,607166472],
 [605032960,1580245000,4549937288],
 [2769293824,2674525248,506503176],
 [621810176,4805765184,4817193096],
 [621810176,506503176,1686454352],
 [504369664,1680908296,1600554120],
 [521146880,4805765184,3844114568],
 [521146880,607166472,2240103120]],
[[342364672,4822599744,4619022344],
 [342376960,4619022344,2776974032],
 [476594688,4619022344,1583776904],
 [475045896,2374616072,2651063576],
 [475045896,2374616072,2252681808],
 [475045896,2374616072,2651063576],
 [476594688,4619022344,4533160072],
 [342376960,4619022344,2240102992],
 [342376960,4619022344,2776974032],
 [2624066048,4688382016,4619022344],
 [2758283776,2674558016,4619022344],
 [610800128,4805797952,4619022344],
 [610800128,4619022344,4414539920,1166131424],
 [610800128,4805797952,4619022344],
 [610800128,4805797952,4619022344],
 [2624066048,2657780800,4619022344],
 [476582400,2658305088,4619022344],
 [476582400,4822575168,4619022344],
 [476582400,4619022344,1195718432],
 [476582400,4805797952,4619022344],
 [476582400,4805797952,4619022344],
 [4805797952,4619022344,2357838856,1193314448],
 [476582400,4619022344,1178941008],
 [476582400,4619022344,1431192576,2651063384],
 [2624066048,4671572032,4619022344],
 [476582400,4805789760,4619022344],
 [610800128,4619022344,1447376480],
 [610800128,4619022344,1448228352,1244453377132513098206052634,1244453377132513098206052578,1762132850060079849565618442,1762132850060079849565618274],
 [476582400,4805789760,4619022344],
 [627577344,374485568,4619022344],
 [2657620480,3612214336,626040840],
 [510136832,357450304,4619022344],
 [510136832,357450304,4619022344],
 [510136832,626040840,3340862688],
 [2775060992,3612214336,508600328],
 [627577344,374485568,4619022344],
 [627577344,508600328,2755998288],
 [359141888,4682036800,4619022344],
 [359141888,4665259584,4619022344],
 [359141888,4619022344,4531041928],
 [375919104,3578676288,4619022344],
 [375919104,3578676288,4619022344],
 [392696320,3578676288,4619022344],
 [375919104,4619022344,3442361480],
 [392696320,4665259584,4619022344],
 [2674397696,4671572032,609263624],
 [610800128,1582342152,4549937288],
 [2775060992,2674525248,508600328],
 [627577344,4805765184,4619022344],
 [627577344,508600328,1149354208],
 [510136832,1683005448,1600554120],
 [526914048,4805765184,4619022344],
 [526914048,609263624,2240103120]],
[[336073216,4822599744,2367784072],
 [342376960,2770437256,2385655304,503583512],
 [476594688,3476072456,3441525896],
 [472489992,625021584,2651063576],
 [472489992,1580238984,625021584],
 [472489992,625021584,2651063576],
 [476594688,3476072456,1696695432],
 [342376960,1696695432,2385655304,503583512],
 [342376960,2770437256,2385655304,503583512],
 [2617774592,4688382016,356851936],
 [2751992320,2674558016,1397039392],
 [604508672,4805797952,4415588496],
 [604508672,4415588496,1397039392],
 [604508672,4805797952,4415588496],
 [604508672,4805797952,4415588496],
 [2617774592,2657780800,1397039392],
 [470290944,2658305088,1397039392],
 [470290944,4822575168,3325069456],
 [470290944,3325069456,356851936],
 [470290944,4805797952,3341846672],
 [470290944,4805797952,3341846672],
 [4805797952,2357838856,1194363024],
 [470290944,625287248,1177585808],
 [470290944,625287248,2652996888],
 [2617774592,4671572032,390406368],
 [470290944,4805789760,390406368],
 [604508672,1160808592,505520408],
 [604508672,505520408,2768503872,1448228352,208257032],
 [470290944,4805789760,390406240],
 [621285888,374485568,3475080328],
 [2651329024,3612214336,623484936],
 [503845376,357450304,3475080328],
 [503845376,357450304,1397039392],
 [503845376,623484936,1145122960],
 [2768769536,3612214336,506044424],
 [621285888,374485568,1397039392],
 [621285888,506044424,2755998288],
 [352850432,4682036800,2384561288],
 [352850432,4665259584,2401338504],
 [352850432,1550434312,1195712592],
 [369627648,3578676288,2401338504],
 [369627648,3578676288,2401338504],
 [386404864,3578676288,2384561288],
 [369627648,610910216,1195712592],
 [386404864,4665259584,2367784072],
 [2668106240,4671572032,606707720],
 [604508672,1579786248,1697679496],
 [2768769536,2674525248,506044424],
 [621285888,4805765184,2669773960],
 [621285888,506044424,4818241672],
 [503845376,1680449544,1600554120],
 [520622592,4805765184,2770437256],
 [520622592,606707720,3845163144]],
[[342921728,4822599744,2367685768],
 [342934016,2770338952,1191773472],
 [477151744,3475515400,1583776904],
 [1418281984,2372420616,2252453520],
 [1418281984,2372420616,2252453520],
 [1418281984,2372420616,2252453520],
 [477151744,3475515400,4533160072],
 [342934016,1696597128,2385655304,509907736],
 [342934016,2770338952,2385655304,509907736],
 [2624623104,4688382016,356622560],
 [2758840832,2674558016,373399840],
 [611357184,4805797952,2265515296],
 [611357184,1166131408,2265515296],
 [611357184,4805797952,2265515296],
 [611357184,4805797952,2265515296],
 [2624623104,2657780800,390177056],
 [477139456,2658305088,390177056],
 [477139456,1435059200,1595933976],
 [477139456,4817160472,356622560],
 [477139456,1435059200,1579156760],
 [477139456,1435059200,4800391448],
 [4805797952,2355643400,1192265872],
 [477139456,1435059200,1178710160],
 [477139456,1435059200,1178710160],
 [2624623104,4671572032,390176992],
 [477139456,4805789760,390176992],
 [611357184,1166131344,505422104],
 [611357184,1166131344,505422104],
 [477139456,4805789760,390176992],
 [628134400,374485568,3474982024],
 [2658177536,3582542848,3612214336],
 [510693888,3850978304,1545602184],
 [510693888,3582542848,1679819912],
 [510693888,3582542848,2753561736],
 [2775618048,3612214336,505946120],
 [628134400,374485568,3339257120],
 [628134400,505946120,1149354128],
 [359698944,1552499712,2384462984],
 [359698944,1552499712,2401240200],
 [359698944,1552499712,2384462984],
 [376476160,2760459264,2401240200],
 [376476160,2760459264,2401240200],
 [393253376,2626241536,2384462984],
 [376476160,1686717440,2367685768],
 [393253376,1552499712,2367685768],
 [2674954752,4671572032,606609416],
 [611357184,1579687944,4549937288],
 [2775618048,2674525248,505946120],
 [628134400,4805765184,2669675656],
 [628134400,505946120,2269230736],
 [510693888,1686717440,3441427592],
 [527471104,1418281984,2770338952],
 [527471104,606609416,1178710304]],
[[4602237440,4822599744,208150536],
 [4602237440,610803720,2385655304,2771387528],
 [4602237440,1550327816,1583776904],
 [4602237440,476585992,2252453520],
 [4602237440,476585992,2252453520],
 [4602237440,476585992,2252453520],
 [4602237440,1550327816,4533160072],
 [4602237440,610803720,2385655304,1697645704],
 [4602237440,610803720,2385655304,2771387528],
 [4602237440,4688382016,356622560],
 [4602237440,2674558016,610811912],
 [4602237440,4805797952,208158728],
 [4602237440,208158728,1166131408],
 [4602237440,1448228352,1703002320],
 [4602237440,1448228352,1703002320],
 [4602237440,2657780800,476594184],
 [4602237440,2658305088,208158728],
 [4602237440,4822575168,475042304,478745088],
 [4602237440,4817160472,356622560],
 [4602237440,1431192576,1579156760],
 [4602237440,1431192576,4800391448],
 [4602237440,4805797952,2355643400],
 [4602237440,1431192576,1178710160],
 [4602237440,1431192576,1178710160],
 [4602237440,4671572032,476594184],
 [4602237440,4805789760,208158728],
 [4602237440,1448228352,1166131344],
 [4602237440,1448228352,1166131344],
 [4602237440,4805789760,208158728],
 [4602237440,1584572416,1550860424],
 [4602237440,3612214336,627580936],
 [4602237440,4801603584,1546650760],
 [4602237440,357450304,508596736,512299520],
 [4602237440,627580936,238170248],
 [4602237440,3612214336,510140424],
 [4602237440,374485568,224935944],
 [4602237440,510140424,221134984],
 [4602237440,4682036800,224927752],
 [4602237440,3576579072,2402288776],
 [4602237440,3576579072,2385511560],
 [4602237440,3578676288,241704968],
 [4602237440,4667356672,2402288776],
 [4602237440,3578676288,258482184],
 [4602237440,4667356672,2368734344],
 [4602237440,4665259584,258482184],
 [4602237440,4671572032,610803720],
 [4602237440,1584539648,1701855368],
 [4602237440,2674525248,510140424],
 [4602237440,4805765184,224935944],
 [4602237440,510140424,629260432],
 [4602237440,4801570816,3442476168],
 [4602237440,4805765184,2771387528],
 [4602237440,610803720,1178710304]],
[[336630272,4822599744,2371880072],
 [342934016,2774533256,1191773472],
 [477151744,3476039688,1583776904],
 [1418281984,2372944904,4346385040],
 [1418281984,2372944904,4346385040],
 [1418281984,2372944904,4346385040],
 [477151744,3476039688,4533160072],
 [342934016,1700791432,2385655304,4346385040],
 [342934016,2774533256,2385655304,4346385040],
 [2618331648,4688382016,356622560],
 [2752549376,2674558016,373399840],
 [605065728,4805797952,2265515296],
 [605065728,1166131408,2265515296],
 [605065728,4805797952,2265515296],
 [605065728,4805797952,2265515296],
 [2618331648,2657780800,390177056],
 [470848000,2658305088,390177056],
 [470848000,1435059200,1600128280],
 [470848000,4817160472,356622560],
 [470848000,1435059200,1583351064],
 [470848000,1435059200,4800391448],
 [3846481984,2356167688,1447145760],
 [470848000,1435059200,1178710160],
 [470848000,1435059200,1178710160],
 [2618331648,4671572032,390176992],
 [470848000,4805789760,390176992],
 [605065728,1166131344,505422104],
 [605065728,1166131344,505422104],
 [470848000,4805789760,390439008],
 [621842944,374485568,3479176328],
 [2651886080,3582542848,3612214336],
 [504402432,3850978304,1549796488],
 [504402432,3582542848,1684014216],
 [504402432,3582542848,2757756040],
 [2769326592,3612214336,506470408],
 [621842944,374485568,3339257120],
 [621842944,506470408,1149354128],
 [353407488,1552499712,2388657288],
 [353407488,1552499712,2405434504],
 [353407488,1552499712,2388657288],
 [370184704,2760459264,2405434504],
 [370184704,2760459264,2405434504],
 [386961920,2626241536,2388657288],
 [370184704,1686717440,2371880072],
 [386961920,1552499712,2371880072],
 [2668663296,4671572032,607133704],
 [605065728,1580212232,4549937288],
 [2769326592,2674525248,506470408],
 [621842944,4805765184,2673869960],
 [621842944,506470408,2273424016],
 [504402432,1686717440,3445621896],
 [521179648,1418281984,2774533256],
 [521179648,607133704,2239873680]],
[[4822599744,203956232,2235643536],
 [1418314752,2770338952,2385655304,1191806240],
 [1552532480,3475515400,1583776904],
 [1418314752,2652898440,2368619528,1460241696],
 [1418314752,1579156616,1414572032,3607725344],
 [1418314752,2652898440,2368619528,3607725344],
 [1548789760,3475515400,4533160072],
 [1414572032,1696597128,2385655304,1158711440,4035094691197324806073353058,4035094691197324806073353002],
 [606609416,2385655304,2770338952,3,5611614111321590103342720258,5611614111321590103342720034,4035094691197324806073353058,4035094691197324806073353002],
 [3578832896,4688382016,1182875792,1595941144],
 [2760492032,4669351936,2674558016],
 [2760492032,4669351936,1166098640],
 [2760492032,4669351936,1166098640],
 [2760492032,4669351936,1702969552],
 [2760492032,4669351936,1702969552],
 [2626274304,4686129152,2657780800],
 [2626274304,4686129152,2658305088],
 [1435091968,3322972304,1595933976],
 [3578832896,4817160472,3322972304,356589792],
 [2626274304,3578832896,1579156760],
 [2626274304,3578832896,4800391448],
 [4805797952,2755737232,1192265872],
 [2626274304,1431349248,1178677392],
 [2626274304,1178677392,1435091968,1431192576],
 [3612387328,4671572032,476594184],
 [3612387328,4805789760,208158728],
 [1448228352,1166098576,1448126464,208158728],
 [1448228352,1166098576,208158728,505422104],
 [1464903680,4805789760,208158728],
 [3851011072,1582344192,1549811848],
 [3582575616,3612214336,623386632,238170248,1195450576],
 [3851011072,4803569664,1545602184],
 [3582575616,238170248,1431349248,3339289888],
 [3582575616,238170248,623386632,3339289888],
 [3851011072,3612214336,505946120],
 [3851011072,1448126464,1549811848],
 [3851011072,505946120,1149321360],
 [1552532480,3578832896,2384462984],
 [1552532480,3578832896,2401240200],
 [1552532480,220733448,4399904400],
 [2760492032,4669351936,2401240200],
 [2760492032,4669351936,2401240200],
 [2626274304,4686129152,2384462984],
 [1686750208,237510664,1463886048],
 [1552532480,3612387328,2367685768],
 [3562055680,4671572032,606609416,1700806792,1178673440],
 [3830491136,1579687944,4549937288],
 [2777269248,4669351936,2674525248],
 [2777269248,4669351936,2669675656],
 [2777269248,4669351936,2669675656],
 [1686750208,4803569664,3441427592],
 [1418314752,2770338952,1178677536],
 [3562055680,2770338952,1178677536]],
[[336630272,4822599744,2239828624],
 [342934016,2239840912,1191806240],
 [477151744,3476039688,1583776904],
 [1418314752,4329607824,472915976,1460241696],
 [1418314752,1579157640,4329607824],
 [1418314752,4329607824,472915976,3607725344],
 [477151744,3476039688,4533160072],
 [342934016,1696598152,2385655304,4329607824],
 [342934016,2239840912,607133704,503616280],
 [2618331648,4688382016,356589792],
 [2752549376,2674558016,373367072],
 [605065728,4805797952,2265548064],
 [605065728,1166098640,2265548064],
 [605065728,4805797952,2265548064],
 [605065728,4805797952,2265548064],
 [2618331648,2657780800,390144288],
 [470848000,2658305088,390144288],
 [470848000,1435091968,1595935000],
 [470848000,4817160472,356589792],
 [470848000,1435091968,1579157784],
 [470848000,1435091968,4800391448],
 [3846481984,612438672,4800391448],
 [470848000,1435091968,1178677392],
 [470848000,1435091968,1178677392],
 [2618331648,4671572032,390144224],
 [470848000,4805789760,390144224],
 [605065728,1166098576,505422104],
 [605065728,1166098576,505422104],
 [470848000,4805789760,390406240],
 [621842944,374485568,3474983048],
 [2651886080,3582575616,3612214336],
 [504402432,3851011072,3475899528],
 [504402432,3582575616,1679820936],
 [504402432,3582575616,1145122960],
 [2769326592,3612214336,506470408],
 [621842944,374485568,3339289888],
 [621842944,506470408,1149321360],
 [353407488,1552532480,3458205832],
 [353407488,1552532480,3474983048],
 [353407488,1552532480,2256605840],
 [370184704,2760492032,4548724872],
 [370184704,2760492032,4548724872],
 [386961920,2626274304,4531947656],
 [370184704,1686750208,2239828624],
 [386961920,1552532480,3441428616],
 [2668663296,4671572032,607133704],
 [605065728,1580212232,4549937288],
 [2769326592,2674525248,506470408],
 [621842944,4805765184,4817160328],
 [621842944,506470408,2273391248],
 [504402432,1686750208,1600554120],
 [521179648,1418314752,3844081800],
 [521179648,607133704,2239840912]],
[[4619014656,4822599744,208150536],
 [4619014656,610803720,2385655304,2771387528],
 [4619014656,1550327816,1583776904],
 [4619014656,476585992,2252420752],
 [4619014656,476585992,2252420752],
 [4619014656,476585992,2252420752],
 [4619014656,1550327816,4533160072],
 [4619014656,610803720,2385655304,1697645704],
 [4619014656,610803720,2385655304,2771387528],
 [4619014656,4688382016,356589792],
 [4619014656,2674558016,610811912],
 [4619014656,4805797952,208158728],
 [4619014656,208158728,1166098640],
 [4619014656,1448228352,1702969552],
 [4619014656,1448228352,1702969552],
 [4619014656,2657780800,476594184],
 [4619014656,2658305088,208158728],
 [4619014656,4822575168,475042304,478777856],
 [4619014656,4817160472,356589792],
 [4619014656,1431192576,1579156760],
 [4619014656,1431192576,4800391448],
 [4619014656,4805797952,2755737232],
 [4619014656,1431192576,1178677392],
 [4619014656,1431192576,1178677392],
 [4619014656,4671572032,476594184],
 [4619014656,4805789760,208158728],
 [4619014656,1448228352,1166098576],
 [4619014656,1448228352,1166098576],
 [4619014656,4805789760,208158728],
 [4619014656,1584572416,1550860424],
 [4619014656,3612214336,627580936],
 [4619014656,4801603584,1546650760],
 [4619014656,357450304,508596736,512332288],
 [4619014656,627580936,238170248],
 [4619014656,3612214336,510140424],
 [4619014656,374485568,224935944],
 [4619014656,510140424,221134984],
 [4619014656,4682036800,224927752],
 [4619014656,3576579072,2402288776],
 [4619014656,3576579072,2385511560],
 [4619014656,3578676288,241704968],
 [4619014656,4667356672,2402288776],
 [4619014656,3578676288,258482184],
 [4619014656,4667356672,2368734344],
 [4619014656,4665259584,258482184],
 [4619014656,4671572032,610803720],
 [4619014656,1584539648,1701855368],
 [4619014656,2674525248,510140424],
 [4619014656,4805765184,224935944],
 [4619014656,510140424,629227664],
 [4619014656,4801570816,3442476168],
 [4619014656,4805765184,2771387528],
 [4619014656,610803720,1178677536]],
[[336171520,4822599744,2367685768],
 [342475264,2770338952,2385655304,503681816],
 [476692992,3441427592,2252681808],
 [1418314752,2652898440,625021584],
 [1418314752,1579156616,625021584],
 [1418314752,2652898440,625021584],
 [476692992,1696597128,390140640],
 [342475264,1696597128,1414572032,503681816],
 [342475264,2770338952,2385655304,503681816],
 [2617872896,3578832896,4688382016],
 [2752090624,4669351936,2674558016],
 [604606976,4669351936,1166360656],
 [604606976,4669351936,1703231568],
 [604606976,4669351936,1166360656],
 [604606976,4669351936,1703231568],
 [2617872896,4686129152,2657780800],
 [470389248,4686129152,2658305088],
 [470389248,3578832896,1195716688],
 [470389248,3578832896,1195454752],
 [470389248,3578832896,1178939472],
 [470389248,3578832896,1447112992],
 [1703265344,608244368,1192265872],
 [470389248,1431349248,1178939472],
 [470389248,625287248,2652898584],
 [2617872896,3612387328,4671572032],
 [470389248,3612387328,4805789760],
 [604606976,1448126464,1166360656],
 [604606976,1703231568,505422104],
 [470389248,1464903680,4805789760],
 [621384192,1582344192,1549811848],
 [2651427328,3612214336,623386632],
 [503943680,1699784704,1545602184],
 [503943680,1431349248,1679819912],
 [503943680,623386632,1145122960],
 [2768867840,3612214336,505946120],
 [621384192,1448126464,1549811848],
 [621384192,505946120,1686454352],
 [352948736,4682036800,2384462984],
 [352948736,4665259584,2401240200],
 [352948736,1550336008,1195712592],
 [369725952,3578676288,2401240200],
 [369725952,3578676288,2401240200],
 [386503168,3578676288,2384462984],
 [369725952,610811912,1195712592],
 [386503168,4665259584,2367685768],
 [2668204544,3562055680,4671572032],
 [604606976,1582344192,1700806792],
 [2768867840,4669351936,2674525248],
 [621384192,4669351936,2669675656],
 [621384192,4669351936,2669675656],
 [503943680,1683007488,3441427592],
 [520720896,3562055680,2770338952],
 [520720896,3562055680,2770338952]],
[[1720009792,2368734344,1533321424],
 [1416643584,2655106696,3343165520],
 [1550861312,1583776904,1533321424],
 [1416643584,2655106696,3343165520],
 [1416643584,2655106696,626037392],
 [1416643584,2655106696,626037392],
 [1546659840,2386671240,2237973072],
 [1412442112,2386671240,2237973072],
 [478495296,2771387528,2386671240],
 [3576702976,1720009792,209825928],
 [2758820864,2674558016,1533321424],
 [2758820864,1703232576,1533321424],
 [2758820864,1703232576,1533321424],
 [2758820864,1703232576,1533321424],
 [2758820864,1703232576,1533321424],
 [2624603136,2657780800,1533321424],
 [2624603136,2658305088,1533321424],
 [1433420800,478261384,4416907344],
 [3576702976,209825928,4819560536],
 [2624603136,1703232576,4400130128],
 [2624603136,1703232576,1533321424],
 [1703232576,2355643400,1533321424],
 [2624603136,1434797120,1533321424],
 [2624603136,1703232576,1533321424],
 [3610257408,1703232576,209825928],
 [3610257408,1703232576,209825928],
 [1448228352,1703232576,1533321424],
 [1448228352,1703232576,1533321424],
 [1462773760,1703232576,209825928],
 [3849339904,2760192576,1533321424],
 [3580904448,2625978944,243380360],
 [3849339904,2625974848,1533321424],
 [3580904448,2625978944,243380360],
 [3580904448,2625978944,243380360],
 [3849339904,2625974848,1533321424],
 [3849339904,2760192576,1533321424],
 [3849339904,2760192576,1533321424],
 [1550861312,1197776976,354525408],
 [1550861312,1180999760,623747280],
 [1550861312,4534154888,1197776976],
 [2758820864,3582280768,2270204560],
 [2758820864,3582280768,2270204560],
 [2624603136,3582280768,4534154888],
 [1685079040,1197776976,4667356672,2368734344],
 [1550861312,1180999760,388079840],
 [3559925760,2776973888,260157576],
 [3828361216,377827904,1703002248],
 [2775598080,2676306496,1684316240],
 [2775598080,512045632,2671883912],
 [2775598080,1686455360,2671883912],
 [1685079040,2676306496,2773521040],
 [1416643584,528593032,4400130128],
 [3559925760,260157576,2238759568]],
[[1598404160,2366637192,1180745936],
 [1416119296,2776712328,459313872],
 [1550337024,1583776904,459313872],
 [1416119296,2776712328,459313872],
 [1416119296,2374059144,459313872],
 [1416119296,2374059144,459313872],
 [1546135552,2776712328,459313872],
 [1411917824,2776712328,459313872],
 [478528064,2769290376,509645464],
 [3576178688,1464186432,209793160],
 [2758296576,2674558016,459313872],
 [2758296576,1581626944,1163968720],
 [2758296576,1163968720,371269920],
 [2758296576,1581626944,1700839632],
 [2758296576,1581626944,1700839632],
 [2624078848,2657780800,459313872],
 [2624078848,2658305088,459313872],
 [1432896512,1598404160,478228616],
 [3576178688,1598404160,209793160],
 [2624078848,1581626944,624992464],
 [2624078848,1581626944,624992464],
 [1581626944,2356167688,1700839632],
 [2624078848,1581626944,624992464],
 [2624078848,1581626944,624992464],
 [3609733120,1447409216,209793160],
 [3609733120,1581626944,209793160],
 [1448228352,4335879304,1163968656],
 [1448228352,4335879304,1163968656],
 [1462249472,1581626944,209793160],
 [3848815616,2760225344,2271253200],
 [3580380160,2626011712,243347592],
 [3848815616,2626007616,2271253200],
 [3580380160,2626011712,243347592],
 [3580380160,2626011712,243347592],
 [3848815616,2626007616,1195417808],
 [3848815616,2760225344,3342903504],
 [3848815616,2760225344,3342903504],
 [1550337024,4685411904,2254475920],
 [1550337024,4668634688,2271253136],
 [1550337024,2254475920,1192403152],
 [2758296576,2271253136,1159799008],
 [2758296576,2271253136,1428234464],
 [2624078848,2254475920,1159799008],
 [1684554752,3447800968,459313872],
 [1550337024,4668634688,3447800968],
 [3559401472,2777006656,260124808],
 [3827836928,377860672,1702969480],
 [2775073792,2676339264,1145086160],
 [2775073792,512078400,1147191504],
 [2775073792,1147191504,371269920],
 [1684554752,2676339264,2374059144],
 [1416119296,1581626944,528560264],
 [3559401472,1581626944,260124808]],
[[1598371392,2366637192,3326126288],
 [478495296,2769290376,509907736],
 [1546135552,1583776904,442536656],
 [478491200,2651849864,2776745096],
 [1411917824,2374091912,442536656],
 [612708928,2651849864,2374091912],
 [1546135552,2776745096,442536656],
 [1411917824,2776745096,442536656],
 [478495296,2769290376,509907736],
 [3576178688,1464153664,209825928],
 [4666697728,2674558016,209830024],
 [4666697728,612483208,442536656],
 [4666697728,209830024,442536656],
 [1448228352,442536656,1434566880],
 [1448228352,442536656,1434566880],
 [4683474944,2657780800,209825928],
 [4683474944,2658305088,209825928],
 [3576178688,1598371392,478261384],
 [3576178688,1598371392,209825928],
 [1431192576,1581594176,3576178688,478261384],
 [1431192576,1581594176,3576178688,209825928],
 [1581594176,2357314696,3846219984],
 [1431192576,1581594176,4416645328],
 [1431192576,1581594176,4416645328],
 [3609733120,1447376448,209825928],
 [3609733120,1581594176,209825928],
 [1448228352,442536656,1445472256,209830024],
 [1448228352,442536656,209830024,1581594176,507813976],
 [1462249472,1581594176,209825928],
 [3844614144,2760192576,2271253200],
 [2625978944,243380360,624992464],
 [1697130496,2625974848,2271253200],
 [1428695040,2625978944,243380360],
 [2625978944,243380360,624992464],
 [2625974848,226607240,1195417808],
 [1445472256,2760192576,226607240],
 [2760192576,226607240,3342903504],
 [3576178688,612708928,2254475920],
 [3576579072,4668601920,2400191624],
 [3576579072,2383414408,1195417808],
 [4666697728,478495296,2271253136],
 [4667356672,2400191624,1698734288],
 [4683474944,478491200,2254475920],
 [4667356672,2366637192,442536656],
 [3609733120,612708928,3447833736],
 [3559401472,2776973888,260157576],
 [3827836928,377827904,1703002248],
 [4666697728,2676306496,226607240],
 [4666697728,629260424,442536656],
 [4666697728,226607240,442536656],
 [1680353280,2676306496,2374091912],
 [3559401472,1581594176,528593032],
 [3559401472,1581594176,260157576]],
[[1720042560,2368734344,1516544208],
 [478528064,2771387528,2655073928],
 [1546659840,1583776904,1516544208],
 [478523968,2653947016,3343165520],
 [1412442112,2655073928,626037392],
 [612741696,2653947016,626037392],
 [1546659840,2386638472,2240135776],
 [1412442112,2386638472,2240135776],
 [478528064,2771387528,2386638472],
 [3576702976,1720042560,209793160],
 [4667222016,2674558016,209797256],
 [4667222016,1703265344,612450440],
 [4667222016,1703265344,209797256],
 [1448228352,1703265344,1516544208],
 [1448228352,1703265344,1516544208],
 [4683999232,2657780800,209793160],
 [4683999232,2658305088,209793160],
 [3576702976,478228616,4416907344],
 [3576702976,209793160,4819298584],
 [1431192576,4400130128,3576702976,478228616],
 [1431192576,1516544208,3576702976,209793160,609260176],
 [1703265344,2353084040,4802521368],
 [1431192576,1516544208,1429219328,1175597200],
 [1431192576,1516544208,1703265344,1175597200],
 [3610257408,1703265344,209793160],
 [3610257408,1703265344,209793160],
 [1448228352,1703265344,1516544208],
 [1448228352,1703265344,1516544208],
 [1462773760,1703265344,209793160],
 [3845138432,2760225344,1516544208],
 [2626011712,243347592,627351760],
 [1697654784,2626007616,1516544208],
 [1429219328,2626011712,243347592],
 [2626011712,243347592,627351760],
 [2626007616,226574472,1197777104],
 [1445996544,2760225344,226574472],
 [2760225344,226574472,3343165648],
 [3576702976,612741696,1197776976],
 [3576579072,2402288776,1180999760],
 [3576579072,2385511560,1197776976],
 [4667222016,478528064,1164222544],
 [4667356672,3582313536,2402288776],
 [4683999232,478523968,4534122120],
 [4667356672,2368734344,1197776976],
 [3610257408,612741696,1180999760],
 [3559925760,2777006656,260124808],
 [3828361216,377860672,1702969480],
 [4667222016,2676339264,226574472],
 [4667222016,1686488128,629227656],
 [4667222016,1686488128,226574472],
 [1680877568,2676339264,2773521040],
 [3559925760,528560264,4400130128],
 [3559925760,260124808,2240135904]],
[[4822599744,2366637192,4329607824],
 [476365376,2769290376,1397039392],
 [1546135552,1583776904,4329607824],
 [2368619528,2651849864,4329607824],
 [1411917824,2374091912,4329607824],
 [2368619528,2651849864,4329607824],
 [1546135552,2776745096,4329607824],
 [1411917824,2776745096,4329607824],
 [476365376,2769290376,1397039392],
 [3576178688,4688382016,4329607824],
 [4666697728,2674558016,207732872],
 [4666697728,3846481984,610386056],
 [4666697728,3846481984,207732872],
 [1448228352,3846481984,1397039392],
 [1448228352,3846481984,1397039392],
 [4683474944,2657780800,207732872],
 [4683474944,2658305088,207732872],
 [3576178688,4819560512,1397039392],
 [3576178688,4819560512,1397039392],
 [1431192576,4802783296,1397039392],
 [1431192576,4802783296,1397039392],
 [3846481984,2357314696,1447375136],
 [1431192576,1178677392,1428695040,2357314696],
 [1431192576,1178677392,2357314696,4329607824,273,161],
 [3609733120,4671572032,207732872],
 [3609733120,4805789760,207732872],
 [1448228352,4329607824,1445472256,207732872],
 [1448228352,4329607824,207732872,505520408],
 [1462249472,4805789760,207732872],
 [3844614144,374485568,4329607824],
 [2623849024,625025232,1193910560],
 [1697130496,2623849024,2273383120],
 [1428695040,2623849024,1397039392],
 [2623849024,625025232,238170248,503616280],
 [3612214336,224510088,4329607824],
 [1445472256,1549910152,4329607824],
 [1549910152,4329607824,224510088,221134984],
 [3576178688,4682036800,4329607824],
 [3576579072,1447340096,2400191624],
 [3576579072,1464117312,2383414408],
 [4666697728,476365376,2273383056],
 [4667356672,1430562880,2400191624],
 [4683474944,476365376,2256605840],
 [4667356672,1464117312,2366637192],
 [3609733120,610583104,3447833736],
 [3559401472,2774843968,1447370848],
 [3827836928,2774843968,1447370848],
 [4666697728,2674525248,224510088],
 [4666697728,3829704768,627163272],
 [4666697728,3829704768,224510088],
 [1680353280,1600554120,4329607824],
 [3559401472,4802783296,2776745096],
 [3559401472,4802783296,2776745096]],
[[4822599744,2366637192,3408732384],
 [2385655304,2769290376,3343165520],
 [1546135552,1583776904,3408732384],
 [474264128,2651849864,3408732384],
 [1411917824,2655073928,621843088],
 [608481856,2651849864,3408732384],
 [1546135552,2386638472,2240135776],
 [1411917824,2386638472,2240135776],
 [2385655304,2769290376,3408732384],
 [3576178688,4688382016,205598856],
 [4666697728,2674558016,2752549520],
 [4666697728,3846481984,3408732384],
 [4666697728,3846481984,3408732384],
 [1448228352,3846481984,3408732384],
 [1448228352,3846481984,3408732384],
 [4683474944,2657780800,205598856],
 [4683474944,2658305088,205598856],
 [3576178688,4819560512,474034312],
 [3576178688,4819560512,205598856],
 [1431192576,4802783296,3408732384],
 [1431192576,4802783296,3408732384],
 [3846481984,2353084040,4802783296,4805797952],
 [1431192576,1178677392,4416907472],
 [1431192576,1178677392,4416907472],
 [3609733120,4671572032,205598856],
 [3609733120,4805789760,205598856],
 [1448228352,1164296288,1445472256,2353084040],
 [1448228352,3408732384,2353084040,476168344,509714712,281,225],
 [1462249472,4805789760,205598856],
 [3844614144,2755965504,1583456536],
 [3612214336,239153288,1464117312,2752513160],
 [1697130496,2621747776,511808280],
 [1428695040,1681993864,4416907472],
 [1681993864,4416907472,511808280],
 [2621747776,1193353424,509714712],
 [1445472256,2755965504,3408732384],
 [2755965504,509714712,221134984,621056720],
 [3576178688,608481856,1600233752],
 [3576579072,1447340096,2400191624],
 [3576579072,1464117312,2383414408],
 [4666697728,3578676288,2266010256],
 [4667356672,1430562880,2400191624],
 [4683474944,474264128,4534122120],
 [4667356672,1464117312,2366637192],
 [3609733120,608481856,1583456536],
 [3559401472,4671572032,255930504],
 [3827836928,373600832,2403415688],
 [4666697728,2672079424,1143021776],
 [4666697728,3829704768,2671851144],
 [4666697728,3829704768,2671851144],
 [1680353280,2672079424,3408732384],
 [3559401472,4802783296,524365960],
 [3559401472,4802783296,255930504]],
[[1720042560,4819298584,1720008784,323031840],
 [476430912,2385655304,503681816,1686450256,323031840,2714389788090079669486617370,2714389788090079669486617314],
 [342213184,1583776904,390140640],
 [1552270400,625283792,2368619528,612708432,323031840,273,161],
 [1418052672,2252681808,2368619528,625283792,273,161],
 [1686488128,625283792,2368619528,612708432,323031840,273,161],
 [342213184,4533160072,390140640],
 [342213184,2385655304,503681816,2232042080,323031840,5593101516411036476446413082,5593101516411036476446413026],
 [476430912,2385655304,503681816,323031840,4355237033855105391789876634,4355237033855105391789876466,2714511388992255328029577498,2714511388992255328029577442],
 [1720042560,1595973912,1720008784,323031840],
 [2674558016,207667336,323031840],
 [1703265344,610320520,1451307296],
 [1703265344,207667336,1703231568,323031840],
 [1448228352,1703265344,476102792,505454872],
 [1448228352,1703265344,207667336,505454872],
 [2657780800,207667336,323031840],
 [2658305088,207667336,323031840],
 [1703265344,1199910992,4819298584,1703231568,323031840],
 [4819298584,323031840,1199649056,3,4373067499262359058730582154,4373067499262359058730582098,23093565413624923887311314,23093565413624923887311034],
 [1431192576,1183133776,1703265344,4802521368,323031840],
 [1431192576,4802521368,323031840],
 [1703265344,4802521368,1703231568,323031840],
 [1431192576,1183133776,1434829888,1175597200,323031840],
 [1431192576,323031840,1175597200,1703265344,1703231568],
 [1703265344,207667336,1182871840],
 [1703265344,207667336,1182871840],
 [1448228352,1703265344,207667336,505454872],
 [1448228352,1703265344,207667336,505454872],
 [1703265344,207667336,1182871840],
 [1584572416,2758132288,2269450960],
 [2623914560,1192403152,238170248,2651165464],
 [4801603584,2623914560,2269450960],
 [2623914560,629489872,238170248,503681816],
 [2623914560,629489872,238170248,503681816],
 [3612214336,224444552,323031840],
 [374485568,224444552,323031840],
 [1686488128,224444552,1686454352,323031840],
 [1686488128,4416943696,2248839904],
 [3576579072,4400166480,2758132288,2266141392],
 [3576579072,2651165464,1684062344,1192403152],
 [476430912,373363488,3582313536,3578676288],
 [4667356672,3582313536,2269188896],
 [476430912,2252411680,3582313536,3578676288],
 [4667356672,2772767440,476430912,505454872],
 [610648640,4400166480,390238944],
 [2774909504,344015072,4671572032,1182871840,1305118075242039094601351506,1305118075242039094601351338],
 [1584539648,2774909504,2269188896],
 [2674525248,224444552,377565472],
 [1686488128,627097736,377565472],
 [1686488128,224444552,377565472],
 [4801570816,1600554120,323031840],
 [610648640,1183133776,2232042208,323031840,214926807306099306273739026,214926807306099306273738914],
 [344015072,2232042208,1182871840,323031840,214926807306099306273739026,214926807306099306273738914,5630574405256083304172552530,5630574405256083304172552362]],
[[1598371392,3326126288,1602596952,3272413920],
 [1548039744,509973272,2385655304,1552265304,3272413920,281,225],
 [340079168,1583776904,392270560],
 [474296896,3342903504,2368619528,621089488],
 [340079168,3342903504,2368619528,2252681808],
 [608514624,3342903504,2368619528,621089488],
 [340079168,4533160072,392270560],
 [1413822016,509973272,2232042080,3272413920,281,225],
 [1548039744,509973272,2385655304,1552265304,3272413920,281,225],
 [1464153664,205566088,1182908640],
 [2674558016,3272413920,1195421840,1159766224],
 [1581594176,3309349072,1585819736,3272413920],
 [3309349072,3272413920,1166131424,3,2863983198073212277497144666,2863983198073212277497144554,5611309622428417672938062026,5611309622428417672938061914],
 [1448228352,3846219984,3272413920],
 [1448228352,3846219984,3272413920],
 [2657780800,205566088,3272413920],
 [2658305088,205566088,3272413920],
 [1598371392,474001544,1434566880],
 [1598371392,205566088,1602596952,3272413920],
 [1431192576,1581594176,474001544,622895312],
 [1431192576,1581594176,205566088,622895312],
 [1581594176,3846219984,1585819736,3272413920],
 [1431192576,1581594176,4416645328],
 [1431192576,1581594176,4416645328],
 [1447376448,205566088,1166131424],
 [1581594176,205566088,1166131424],
 [1448228352,3272413920,1447376448,1585819736,1244287605467220073942946194,1244287605467220073942945970,1626308934882755571386192282,1626308934882755571386192114],
 [1448228352,3272413920,1581594176,1585819736,1244287605466855527791985554,1244287605466855527791985330,23018007513920721359245722,23018007513920721359245554],
 [1581594176,205566088,1166131424],
 [1584572416,2755998272,2271318752],
 [3612214336,239120520,3272413920],
 [4801603584,2621780544,2271318752],
 [357450304,239120520,3272413920],
 [1548039744,239120520,622895312,512078104],
 [2621780544,1193320656,512078104],
 [2755998272,3342903504,512078104],
 [2755998272,3342903504,512078104],
 [608514624,358716128,4685379136,4682036800],
 [3576579072,4668601920,2271318752],
 [3576579072,1193320656,2657456920],
 [3578676288,3272413920,2265649952],
 [4667356672,1696637136,3272413920],
 [474296896,1159766224,2657456920],
 [4667356672,2768573136,1547743368,509973272],
 [608514624,2237764320,4668601920,4665259584],
 [1447376448,255897736,344047840],
 [1584539648,4549937288,3272413920],
 [2672112192,1142989008,377598240],
 [507851328,3292571856,512077912,3272413920],
 [3292571856,3272413920,2265658144],
 [4801570816,2672112192,2237764320],
 [1581594176,524333192,344047840],
 [1581594176,255897736,344047840]],
[[336597504,4822599744,204513288,1090783512],
 [342901248,2777498320,1191806240],
 [477118976,3476072456,1583776904],
 [1416217600,630002384,1090783512],
 [1416217600,1579190408,630002384],
 [1416217600,630002384,1090783512],
 [477118976,3476072456,4533160072],
 [342901248,1696630920,2385655304,503583512],
 [342901248,2777498320,607166472,503583512],
 [2618298880,4688382016,1183662288,1595973912],
 [2752516608,2674558016,2758394880,1090783512],
 [605032960,4805797952,2265548064],
 [605032960,1166885072,2265548064],
 [605032960,4805797952,2265548064],
 [605032960,4805797952,2265548064],
 [2618298880,2657780800,2624177152,1090783512],
 [470815232,2658305088,2624177152,1090783512],
 [470815232,1432994816,1595967768],
 [470815232,4817193240,1199649056,1090783512,1863565358882330059584832450,1863565358882330059584832058],
 [470815232,1432994816,1579190552],
 [470815232,1432994816,4800424216],
 [4805797952,2355741704,1090783512],
 [470815232,1432994816,1579190552],
 [470815232,1432994816,1175597200,1090783512],
 [2618298880,4671572032,477151240,1090783512],
 [470815232,4805789760,208715784,1090783512],
 [605032960,1703755984,505454872],
 [605032960,1703755984,505454872],
 [470815232,4805789760,208715784,1090783512],
 [621810176,374485568,3475015816],
 [2651853312,3580478464,3612214336],
 [504369664,3848913920,3475899528],
 [504369664,3580478464,1679853704],
 [504369664,3580478464,2623816256,238170248],
 [2769293824,3612214336,506503176],
 [621810176,374485568,3339289888],
 [621810176,506503176,3339289888],
 [353374720,1550435328,3458238600],
 [353374720,1550435328,3475015816],
 [353374720,1550435328,1459882048,221290504],
 [370151936,2758394880,4548757640],
 [370151936,2758394880,4548757640],
 [386929152,2624177152,4531980424],
 [370151936,1684653056,2777486032],
 [386929152,1550435328,3441461384],
 [2668630528,4671572032,607166472],
 [605032960,1580245000,4549937288],
 [2769293824,2674525248,506503176],
 [621810176,4805765184,4817193096],
 [621810176,506503176,1150107856],
 [504369664,1684653056,1600554120],
 [521146880,1416217600,3844114568],
 [521146880,607166472,2240627408]],
[[336138752,4822599744,2367784072],
 [342442496,2770437256,2385655304,503649048],
 [476660224,3476039688,3441525896],
 [472489992,624988816,2651129112],
 [1412442112,1579254920,624988816],
 [472489992,624988816,2651129112],
 [476660224,3476039688,1696695432],
 [342442496,1696695432,1412442112,503649048],
 [342442496,2770437256,2385655304,503649048],
 [2617840128,3576702976,4688382016],
 [2752057856,4667222016,2674558016],
 [604574208,4667222016,1694827584,208257032],
 [604574208,4667222016,3842311232,208257032],
 [604574208,4667222016,1694827584,208257032],
 [604574208,4667222016,4805797952,4413458576],
 [2617840128,4683999232,2657780800],
 [470356480,4683999232,2658305088],
 [470356480,3576702976,1195683920],
 [470356480,3576702976,3322939536,357343456],
 [470356480,3576702976,1178906704],
 [470356480,3576702976,4805797952,3339716752],
 [4805797952,608211600,1192233104],
 [470356480,1429219328,1178906704],
 [470356480,625254480,2652996888],
 [2617840128,3610257408,4671572032],
 [470356480,3610257408,4805789760],
 [604574208,1445996544,1694827584,208257032],
 [604574208,505520408,2768569408,1448228352,208257032],
 [470356480,1462773760,4805789760],
 [621351424,1580214272,1549910152],
 [2651394560,3612214336,623484936],
 [503910912,1697654784,1545700488],
 [503910912,1429219328,1679918216],
 [503910912,623484936,1145090192],
 [2768835072,3612214336,506044424],
 [621351424,1445996544,1549910152],
 [621351424,506044424,2755965520],
 [352915968,4682036800,2384561288],
 [352915968,4665259584,2401338504],
 [352915968,1550434312,1195679824],
 [369693184,3578676288,2401338504],
 [369693184,3578676288,2401338504],
 [386470400,3578676288,2384561288],
 [369693184,610910216,1195679824],
 [386470400,4665259584,2367784072],
 [2668171776,3559925760,4671572032],
 [604574208,1580214272,1700905096],
 [2768835072,4667222016,2674525248],
 [621351424,4667222016,2669773960],
 [621351424,4667222016,2669773960],
 [503910912,1680877568,3441525896],
 [520688128,3559925760,2770437256],
 [520688128,3559925760,2770437256]]]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
theorem k2OK_c0 : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) (List.take 12 rows) (List.take 12 k2grid) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
theorem k2OK_c1 : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) (List.take 12 (List.drop 12 rows)) (List.take 12 (List.drop 12 k2grid)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
theorem k2OK_c2 : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) (List.take 12 (List.drop 12 (List.drop 12 rows))) (List.take 12 (List.drop 12 (List.drop 12 k2grid))) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
theorem k2OK_c3 : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) (List.take 12 (List.drop 12 (List.drop 12 (List.drop 12 rows)))) (List.take 12 (List.drop 12 (List.drop 12 (List.drop 12 k2grid)))) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
theorem k2OK_c4 : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 rows)))) (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 k2grid)))) = true := by
  decide +kernel

theorem k2OK : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) rows k2grid = true :=
  shd_zip_chunks 12 _ _ k2OK_c0 (shd_zip_chunks 12 _ _ k2OK_c1 (shd_zip_chunks 12 _ _ k2OK_c2 (shd_zip_chunks 12 _ _ k2OK_c3 (k2OK_c4))))

theorem shd_two (s : Tr) (h : (leaves s).length = 2) :
    ∃ op a b, s = Tr.node op (Tr.leaf a) (Tr.leaf b) := by
  cases s with
  | leaf a => simp [leaves] at h
  | node op s1 s2 =>
    change (leaves s1 ++ leaves s2).length = 2 at h
    rw [List.length_append] at h
    have h1 := shd_leaves_pos s1
    have h2 := shd_leaves_pos s2
    cases s1 with
    | node _ x y =>
      have := shd_leaves_pos x
      have := shd_leaves_pos y
      change (leaves x ++ leaves y).length + _ = 2 at h
      rw [List.length_append] at h
      omega
    | leaf a =>
      cases s2 with
      | node _ x y =>
        have := shd_leaves_pos x
        have := shd_leaves_pos y
        change _ + (leaves x ++ leaves y).length = 2 at h
        rw [List.length_append] at h
        omega
      | leaf b => exact ⟨op, a, b, rfl⟩

theorem shd_mem_tagL {r c : List M} {e : Bool × M} (h : e ∈ tagL r c) :
    (e.1 = false ∧ e.2 ∈ r) ∨ (e.1 = true ∧ e.2 ∈ c) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨rfl, hm⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨rfl, hm⟩

theorem shd_fam_inj {r c : List M} (hr : ∀ m ∈ r, 0 < m.val ∧ m.val < 31) {e e' : Bool × M}
    (he : e ∈ tagL r c) (he' : e' ∈ tagL r c) (h : den e.1 e.2 = den e'.1 e'.2) : e = e' := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨e1', e2'⟩ := e'
  rcases shd_mem_tagL he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases shd_mem_tagL he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
    simp only at h1 h2 h1' h2' h <;> subst h1 h1'
  · rw [den_eq_row h]
  · exact (shd_rc e2 e2' (hr e2 h2).1 (hr e2 h2).2 h).elim
  · exact (shd_rc e2' e2 (hr e2' h2').1 (hr e2' h2').2 h.symm).elim
  · rw [den_eq_col h]

theorem shd_tagL_nodup {r c : List M} (hr : r.Nodup) (hc : c.Nodup) : (tagL r c).Nodup := by
  refine List.nodup_append'.mpr ⟨hr.map (by intro a b h; simpa using h),
    hc.map (by intro a b h; simpa using h), ?_⟩
  intro e h1 h2
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨m', _, e'⟩ := List.mem_map.mp h2
  simp at e'

theorem shd_getF_mem {r c : List M} (hl : (tagL r c).length = 8) {i : Nat} (hi : i < 8) :
    getF r c i ∈ tagL r c := by
  simp only [getF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (tagL r c).length by omega),
    Option.getD_some]
  exact List.getElem_mem _

theorem shd_idx {r c : List M} (hl : (tagL r c).length = 8) {e : Bool × M} (he : e ∈ tagL r c) :
    ∃ i < 8, getF r c i = e := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact ⟨i, by omega, by simp only [getF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]⟩

theorem shd_getF_inj {r c : List M} (hl : (tagL r c).length = 8) (nd : (tagL r c).Nodup) {i j : Nat}
    (hi : i < 8) (hj : j < 8) (h : getF r c i = getF r c j) : i = j := by
  simp only [getF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (tagL r c).length by omega),
    List.getElem?_eq_getElem (show j < (tagL r c).length by omega), Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff nd).mp h

theorem shd_zforced {r c : List M} {z : Tr} {P : Finset Tab} (vz : tv z = {p | table 28031139 p = true})
    (hP : ∀ u ∈ leaves z, u ∈ P) (cov : covers P r.toFinset c.toFinset) {p q : Cell}
    (hp : table 28031139 p = true) (hq : table 28031139 q = false) {i a b : Nat}
    (h : forcedZ r c p q i a b = true) :
    i < 8 ∧ den (getF r c i).1 (getF r c i).2 ∈ leaves z ∧
      den (getF r c i).1 (getF r c i).2 ∈ cert true p z ∧ den (getF r c i).1 (getF r c i).2 ∈ cert false q z := by
  have po (j : Cell) (e : table 28031139 j = true) : j ∈ tv z := vz ▸ e
  have ne (j : Cell) (e : table 28031139 j = false) : j ∉ tv z := by
    rw [vz]; exact fun e' => Bool.noConfusion (e.symm.trans e')
  unfold forcedZ at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨hi, h⟩ := h
  refine ⟨hi, ?_⟩
  generalize getF r c i = e at h ⊢
  obtain ⟨e1, m⟩ := e
  cases e1
  · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨u, hu, up, ub⟩ := positive z p (Fin.ofNat 5 a, p.2) (po _ hp) (ne _ h1)
    obtain ⟨w, hw, wp, wb⟩ := negative z (Fin.ofNat 5 b, q.2) q (po _ h2) (ne _ hq)
    have ueq := row_force cov h3 (hP u (cert_sub _ _ _ hu)) up ub
    have weq := row_force cov h4 (hP w (cert_sub _ _ _ hw)) wp wb
    rw [ueq] at hu
    rw [weq] at hw
    exact ⟨cert_sub _ _ _ hu, hu, hw⟩
  · simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨u, hu, up, ub⟩ := positive z p (p.1, Fin.ofNat 5 a) (po _ hp) (ne _ h1)
    obtain ⟨w, hw, wp, wb⟩ := negative z (q.1, Fin.ofNat 5 b) q (po _ h2) (ne _ hq)
    have ueq := col_force cov h3 (hP u (cert_sub _ _ _ hu)) up ub
    have weq := col_force cov h4 (hP w (cert_sub _ _ _ hw)) wp wb
    rw [ueq] at hu
    rw [weq] at hw
    exact ⟨cert_sub _ _ _ hu, hu, hw⟩

theorem shd_tforced {t : Tr} {H : Tab} {L : List Tab} {Lp : List (Bool × M)} {hf : Cell → Bool}
    (perm : (leaves t).Perm (H :: H :: L))
    (hLm : ∀ u ∈ L, ∃ e ∈ Lp, u = den e.1 e.2) (hH : ∀ p, p ∈ H ↔ hf p = true)
    {p p2 : Cell} {e : Bool × M} {u : Tab} (hu : u ∈ leaves t) (up : p ∈ u) (ub : p2 ∉ u)
    (h : onlyT Lp hf p p2 e = true) : u = den e.1 e.2 ∧ u ∈ L := by
  unfold onlyT at h
  rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨hH0, hall⟩ := h
  have hu' := perm.subset hu
  simp only [List.mem_cons] at hu'
  rcases hu' with eH | eH | huL
  · exfalso
    rw [eH] at up ub
    have a1 := (hH p).mp up
    have a2 : hf p2 = false := Bool.eq_false_iff.mpr (fun h' => ub ((hH p2).mpr h'))
    simp [a1, a2] at hH0
  · exfalso
    rw [eH] at up ub
    have a1 := (hH p).mp up
    have a2 : hf p2 = false := Bool.eq_false_iff.mpr (fun h' => ub ((hH p2).mpr h'))
    simp [a1, a2] at hH0
  · obtain ⟨e', he', rfl⟩ := hLm u huL
    have h3 := hall e' he'
    have m1 : memT e' p = true := up
    have m2 : memT e' p2 = false := Bool.eq_false_iff.mpr ub
    rw [m1, m2] at h3
    have e3 : e' = e := by simpa using h3
    subst e3
    exact ⟨rfl, huL⟩

theorem shd_hb (op : Bool) (x y : Bool × M) (p : Cell) :
    p ∈ tv (Tr.node op (Tr.leaf (den x.1 x.2)) (Tr.leaf (den y.1 y.2))) ↔ hb op x y p = true := by
  cases op
  · change p ∈ den x.1 x.2 ∪ den y.1 y.2 ↔ (memT x p || memT y p) = true
    rw [Set.mem_union, Bool.or_eq_true]
    exact Iff.rfl
  · change p ∈ den x.1 x.2 ∩ den y.1 y.2 ↔ (memT x p && memT y p) = true
    rw [Set.mem_inter_iff, Bool.and_eq_true]
    exact Iff.rfl

theorem shd_k2_fam (r c : List M) (hr : r ∈ rows) (hc : c ∈ cols) (E : List Nat)
    (hk : k2fam r c E = true)
    (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 28031139 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (cov : covers (L ++ leaves s).toFinset r.toFinset c.toFinset) (k2 : (leaves s).length = 2)
    (len8 : (L ++ leaves s).length = 8) : False := by
  classical
  have r4 := shd_famOK shd_rowsD r hr
  have c4 := shd_famOK shd_colsD c hc
  have hl8 : (tagL r c).length = 8 := by simp [tagL, r4.1, c4.1]
  have fnd := shd_tagL_nodup r4.2.1 c4.2.1
  have famOf : ∀ u ∈ L ++ leaves s, ∃ e ∈ tagL r c, u = den e.1 e.2 := by
    intro u hu
    rcases cov u (List.mem_toFinset.mpr hu) with ⟨m, hm, e⟩ | ⟨m, hm, e⟩
    · exact ⟨(false, m), List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_toFinset.mp hm, rfl⟩), e⟩
    · exact ⟨(true, m), List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_toFinset.mp hm, rfl⟩), e⟩
  have inj := fun {e e' : Bool × M} (he : e ∈ tagL r c) (he' : e' ∈ tagL r c) => shd_fam_inj r4.2.2 he he'
  have Lnd : L.Nodup := (List.nodup_append.mp nd).1
  have dis := List.disjoint_of_nodup_append nd
  obtain ⟨op, a, b, rfl⟩ := shd_two s k2
  have hsl : leaves (Tr.node op (Tr.leaf a) (Tr.leaf b)) = [a, b] := rfl
  obtain ⟨x, hx, rfl⟩ := famOf a (by rw [hsl]; simp)
  obtain ⟨y, hy, rfl⟩ := famOf b (by rw [hsl]; simp)
  obtain ⟨i, hi, rfl⟩ := shd_idx hl8 hx
  obtain ⟨j, hj, rfl⟩ := shd_idx hl8 hy
  have hab : den (getF r c i).1 (getF r c i).2 ≠ den (getF r c j).1 (getF r c j).2 := by
    intro e
    have nd2 := (List.nodup_append.mp nd).2.1
    rw [hsl, e] at nd2
    simp at nd2
  have hij : i ≠ j := fun e => hab (by rw [e])

  have hLm : ∀ u ∈ L, ∃ e ∈ restF r c i j, u = den e.1 e.2 := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := famOf u (List.mem_append_left _ hu)
    refine ⟨e, ?_, rfl⟩
    unfold restF
    rw [List.mem_filter]
    refine ⟨he, ?_⟩
    have n1 : e ≠ getF r c i := by
      intro h; subst h; exact dis hu (by rw [hsl]; simp)
    have n2 : e ≠ getF r c j := by
      intro h; subst h; exact dis hu (by rw [hsl]; simp)
    simp [n1, n2]
  have fs : ∀ u ∈ leaves (Tr.node op (Tr.leaf (den (getF r c i).1 (getF r c i).2))
      (Tr.leaf (den (getF r c j).1 (getF r c j).2))), u ∈ free :=
    fun u hu => f u (List.mem_append_right _ hu)
  have cntL : ∀ u ∈ L, (leaves t).count u = 1 := by
    intro u hu
    have hne : H ≠ u := fun e => hL (e ▸ hu)
    rw [perm.count_eq, List.count_cons_of_ne hne, List.count_cons_of_ne hne]
    exact List.count_eq_one_of_mem Lnd hu
  unfold k2fam at hk
  rw [Bool.and_eq_true] at hk
  obtain ⟨hW, hcov⟩ := hk
  have hcase := List.all_eq_true.mp (List.all_eq_true.mp hcov i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true, List.any_eq_true,
    List.any_eq_true, List.any_eq_true] at hcase
  rcases hcase with (hij0 | ⟨w, hw, hav⟩) | ((⟨e, he, hre⟩ | ⟨e, he, hte⟩) | ⟨e, he, hxe⟩)
  · exact hij (by simpa using hij0)
  ·
    have hv := List.all_eq_true.mp hW w hw
    obtain ⟨vz, fz, pz, cz⟩ := shared_unfold t _ _ L _ v vs perm hL f nd
    have hP : ∀ u ∈ leaves (rep H (Tr.node op (Tr.leaf (den (getF r c i).1 (getF r c i).2))
        (Tr.leaf (den (getF r c j).1 (getF r c j).2))) t), u ∈ (L ++ leaves (Tr.node op
        (Tr.leaf (den (getF r c i).1 (getF r c i).2)) (Tr.leaf (den (getF r c j).1 (getF r c j).2)))).toFinset := by
      intro u hu
      have := pz.subset hu
      rw [List.mem_toFinset]
      simp only [List.mem_append] at this ⊢
      tauto
    have inL : ∀ k, k < 8 → k ≠ i → k ≠ j →
        den (getF r c k).1 (getF r c k).2 ∈ leaves (rep H (Tr.node op (Tr.leaf (den (getF r c i).1 (getF r c i).2))
        (Tr.leaf (den (getF r c j).1 (getF r c j).2))) t) → den (getF r c k).1 (getF r c k).2 ∈ L := by
      intro k hk hki hkj hm
      have := pz.subset hm
      rw [hsl] at this
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with ((e | e) | (e | e)) | e
      · exact absurd (shd_getF_inj hl8 fnd hk hi (inj (shd_getF_mem hl8 hk) (shd_getF_mem hl8 hi) e)) hki
      · exact absurd (shd_getF_inj hl8 fnd hk hj (inj (shd_getF_mem hl8 hk) (shd_getF_mem hl8 hj) e)) hkj
      · exact absurd (shd_getF_inj hl8 fnd hk hi (inj (shd_getF_mem hl8 hk) (shd_getF_mem hl8 hi) e)) hki
      · exact absurd (shd_getF_inj hl8 fnd hk hj (inj (shd_getF_mem hl8 hk) (shd_getF_mem hl8 hj) e)) hkj
      · exact e
    have hz0 : dg w 0 = 0 := by
      simp only [zwAvoid, Bool.and_eq_true, beq_iff_eq] at hav
      exact hav.1.1.1.1
    simp only [hz0, beq_self_eq_true, Bool.not_true, Bool.false_or] at hv
    simp only [zwValid, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hv
    simp only [zwAvoid, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hav
    obtain ⟨⟨⟨⟨hp, hq⟩, h12⟩, f1⟩, f2⟩ := hv
    obtain ⟨⟨⟨⟨_, n1⟩, n2⟩, n3⟩, n4⟩ := hav
    obtain ⟨k1, m1, t1, u1⟩ := shd_zforced vz hP cov hp hq f1
    obtain ⟨k2', m2, t2, u2⟩ := shd_zforced vz hP cov hp hq f2
    have c1 := cz _ (inL _ k1 n1 n2 m1)
    have c2 := cz _ (inL _ k2' n3 n4 m2)
    have e12 := cross_unique1 _ _ _ c1 c2 t1 u1 t2 u2
    exact h12 (shd_getF_inj hl8 fnd k1 k2' (inj (shd_getF_mem hl8 k1) (shd_getF_mem hl8 k2') e12))
  ·
    simp only [rankE, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hre
    obtain ⟨⟨⟨_, _⟩, _⟩, hrk⟩ := hre
    have hk3 : LB (unsepP (restF r c i j)) (unsepQ (restF r c i j)) 3 :=
      fun z hz h1 h2 => le_trans hrk (rk_sound _ _ z hz h1 h2)
    have := shared_rect t _ H L (restF r c i j) v vs perm hLm fs hk3
    rw [hsl] at this
    simp at this
  ·
    simp only [tlE, Bool.and_eq_true, beq_iff_eq] at hte
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, hw0⟩, hw1⟩ := hte
    have hH : ∀ p, p ∈ H ↔ hb op (getF r c i) (getF r c j) p = true := by
      intro p; rw [← vs]; exact shd_hb op _ _ p
    have key : ∀ w o, twOK r c i j op w o = true → False := by
      intro w o hw
      simp only [twOK, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
          decide_eq_true_eq] at hw
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hpa⟩, hqa⟩, hpb⟩, hqb⟩, k1⟩, k2'⟩, h12⟩, o1⟩, o2⟩, o3⟩, o4⟩ := hw
      have po (j : Cell) (e : table 28031139 j = true) : j ∈ tv t := v ▸ e
      have ne (j : Cell) (e : table 28031139 j = false) : j ∉ tv t := by
        rw [v]; exact fun e' => Bool.noConfusion (e.symm.trans e')
      obtain ⟨u1, hu1, up1, ub1⟩ := positive t _ _ (po _ hp) (ne _ hpa)
      obtain ⟨w1, hw1, wp1, wb1⟩ := negative t _ _ (po _ hqa) (ne _ hq)
      obtain ⟨u2, hu2, up2, ub2⟩ := positive t _ _ (po _ hp) (ne _ hpb)
      obtain ⟨w2, hw2, wp2, wb2⟩ := negative t _ _ (po _ hqb) (ne _ hq)
      obtain ⟨eu1, Lu1⟩ := shd_tforced perm hLm hH (cert_sub _ _ _ hu1) up1 ub1 o1
      obtain ⟨ew1, _⟩ := shd_tforced perm hLm hH (cert_sub _ _ _ hw1) wp1 wb1 o2
      obtain ⟨eu2, Lu2⟩ := shd_tforced perm hLm hH (cert_sub _ _ _ hu2) up2 ub2 o3
      obtain ⟨ew2, _⟩ := shd_tforced perm hLm hH (cert_sub _ _ _ hw2) wp2 wb2 o4
      rw [eu1] at hu1 Lu1
      rw [ew1] at hw1
      rw [eu2] at hu2 Lu2
      rw [ew2] at hw2
      have e12 := cross_unique1 _ _ _ (cntL _ Lu1) (cntL _ Lu2) hu1 hw1 hu2 hw2
      exact h12 (shd_getF_inj hl8 fnd k1 k2' (inj (shd_getF_mem hl8 k1) (shd_getF_mem hl8 k2') e12))
    cases op
    · exact key _ _ hw0
    · exact key _ _ hw1
  ·
    simp only [k2xE, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hxe
    obtain ⟨_, ⟨r', c', a, b, wf, wt⟩, hxm, hr', hc', hord⟩ := hxe
    have hg := List.all_eq_true.mp k2xOK _ hxm
    simp only [k2xG, Bool.and_eq_true] at hg
    dsimp only at hr' hc' hord hg
    subst hr' hc'
    have lt8 : (leaves t).length = 8 := by
      rw [perm.length_eq]
      rw [List.length_append, hsl] at len8
      simp only [List.length_cons, List.length_nil] at len8 ⊢
      omega
    have key : ∀ a b (d : List Cell × List Nat × Nat × Nat),
        (∀ p, p ∈ H ↔ hb op (getF r' c' a) (getF r' c' b) p = true) →
        (∀ u ∈ L, ∃ e ∈ restF r' c' a b, u = den e.1 e.2) → k2xInst r' c' a b op d = true → False := by
      intro a b d hH hLm hx
      obtain ⟨wl, Xs, TP, TQ⟩ := d
      simp only [k2xInst, k2xData, Bool.and_eq_true, decide_eq_true_eq] at hx
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, htop⟩ := hx
      have agH : kAgree wl (kPrj wl (hb op (getF r' c' a) (getF r' c' b))) H := by
        intro k hk
        rw [kPrj_bit, decide_eq_true hk, Bool.true_and]
        exact (hH _).symm
      have ht : ∀ u ∈ leaves t, ∃ y ∈ kPrj wl (hb op (getF r' c' a) (getF r' c' b)) ::
          (restF r' c' a b).map (fun e => kPrj wl (kMem e)), kAgree wl y u := by
        intro u hu
        rcases List.mem_cons.mp (perm.subset hu) with e | hu2
        · exact ⟨_, List.mem_cons_self .., by rw [e]; exact agH⟩
        · rcases List.mem_cons.mp hu2 with e | hu3
          · exact ⟨_, List.mem_cons_self .., by rw [e]; exact agH⟩
          · obtain ⟨e', he', rfl⟩ := hLm u hu3
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e', he', rfl⟩), kAgree_den wl e'⟩
      refine k2x_root wl _ _ _ t ht lt8 (fun y agy => ?_) htop
      rw [v] at agy
      exact kFit_of wl y _ agy (fun p => table 28031139 p) (fun p => !table 28031139 p)
        (fun p hp => hp) (fun p hp hm => by
          rw [Set.mem_setOf_eq] at hm
          rw [hm] at hp
          exact absurd hp (by decide))
    have hH : ∀ p, p ∈ H ↔ hb op (getF r' c' i) (getF r' c' j) p = true := by
      intro p; rw [← vs]; exact shd_hb op _ _ p
    have hHs : ∀ p, p ∈ H ↔ hb op (getF r' c' j) (getF r' c' i) p = true := by
      intro p; rw [hH p]; cases op <;> simp [hb, Bool.and_comm, Bool.or_comm]
    have hrs : restF r' c' j i = restF r' c' i j := by
      unfold restF; congr 1; funext e; exact Bool.and_comm _ _
    have hLms : ∀ u ∈ L, ∃ e ∈ restF r' c' j i, u = den e.1 e.2 := by rw [hrs]; exact hLm
    rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases op
      · exact key _ _ _ hH hLm hg.1
      · exact key _ _ _ hH hLm hg.2
    · cases op
      · exact key _ _ _ hHs hLms hg.1
      · exact key _ _ _ hHs hLms hg.2

theorem shared_k2 (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 28031139 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) (k2 : (leaves s).length = 2) : False := by
  obtain ⟨r, hr, c, hc, len8, cov⟩ := shared_family t s H L v vs perm hL f nd sz
  obtain ⟨g, -, hg⟩ := zip_sound k2OK r hr
  obtain ⟨we, -, hwe⟩ := zip_sound hg c hc
  exact shd_k2_fam r c hr hc we hwe t s H L v vs perm hL f nd cov k2 len8

theorem shd_allH (t : Tr) (H : Tab) (h : ∀ u ∈ leaves t, u = H) : tv t = H := by
  induction t with
  | leaf a => exact h a (by simp [leaves])
  | node op a b ia ib =>
    have ha := ia (fun u hu => h u (List.mem_append_left _ hu))
    have hb := ib (fun u hu => h u (List.mem_append_right _ hu))
    change (if op then tv a ∩ tv b else tv a ∪ tv b) = H
    rw [ha, hb]
    cases op <;> simp

theorem shared_k1 (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 28031139 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) (k1 : (leaves s).length ≤ 1 ∨ 8 ≤ (leaves s).length) :
    False := by
  classical
  have sz' : L.length + (leaves s).length ≤ 8 := by simpa using sz
  rcases k1 with k1 | k8
  · obtain ⟨vz, fz, pz, _⟩ := shared_unfold t s H L _ v vs perm hL f nd
    apply formula9 (rep H s t) vz fz
    rw [pz.length_eq]
    simp only [List.length_append]
    omega
  · have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL0
    have allH : ∀ u ∈ leaves t, u = H := by
      intro u hu
      simpa using perm.subset hu
    have tH : tv t = H := shd_allH t H allH
    exact formula9 s ((vs.trans tH.symm).trans v) (fun u hu => f u (by simpa using hu)) (by omega)

theorem gap_shared (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 28031139 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) : False := by
  by_cases h1 : (leaves s).length ≤ 1 ∨ 8 ≤ (leaves s).length
  · exact shared_k1 t s H L v vs perm hL f nd sz h1
  · by_cases h2 : (leaves s).length = 2
    · exact shared_k2 t s H L v vs perm hL f nd sz h2
    · exact shared_k3 t s H L v vs perm hL f nd sz (by omega) (by omega)

private theorem exclude8 (gs : List G) (budget : gs.length ≤ 8)
    (out : {p | table 28031139 p = true} ∈ gs.foldl step free) : False := by
  have lb := lb69
  rcases reduce _ lb gs budget out with ⟨z,v,f,_,sz⟩ | ⟨t,s,H,L,v,vs,perm,hL,f,nd,sz⟩
  · exact formula9 z v f sz
  · exact gap_shared t s H L v vs perm hL f nd sz

end PEqualNP.Outside.L_meta_69750

open PEqualNP.Outside.L_meta_69750

theorem PEqualNP.Outside.L_meta_69750 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 28031139 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  intro ⟨gs,len,h⟩
  exact exclude8 gs len h
