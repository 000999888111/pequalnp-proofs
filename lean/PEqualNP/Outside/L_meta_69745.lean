import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69745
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
[[3,8,18,20],
[3,8,20,26],
[3,9,20,26],
[3,10,20,24],
[3,10,20,25],
[3,12,20,26],
[3,12,21,26],
[3,12,22,24],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,14,20,24],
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
[6,11,19,28],
[6,11,21,24],
[6,13,17,26],
[6,13,19,24],
[7,9,18,28],
[7,9,20,26],
[7,10,17,28],
[7,10,19,28],
[7,10,20,25],
[7,11,18,28],
[7,12,17,26],
[7,12,18,25],
[9,10,19,20],
[9,14,18,21],
[9,14,19,20],
[10,13,17,22],
[10,13,19,20],
[11,12,17,22],
[11,12,18,21],
[11,17,22,28],
[11,18,21,28],
[11,18,23,28],
[11,19,22,28],
[11,21,22,24]]

def rowsBad : List (List M) :=
[[11,23,26,28]]

private def colsGood : List (List M) :=
[[3,4,9,24],
[3,4,13,24],
[3,5,12,24],
[3,5,14,24],
[3,6,13,24],
[3,12,20,25],
[3,12,21,24],
[3,12,21,26],
[3,12,22,25],
[3,13,20,24],
[3,13,20,26],
[3,13,22,24],
[3,14,20,25],
[3,14,21,24],
[5,6,11,24],
[5,10,19,28],
[5,10,22,25],
[5,11,18,28],
[5,11,19,28],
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
[7,9,19,28],
[7,9,20,26],
[7,9,26,28],
[7,9,27,28],
[7,10,17,28],
[7,10,20,25],
[7,10,25,28],
[7,11,17,28],
[7,11,25,28],
[7,12,17,26],
[7,12,18,25],
[7,12,25,26],
[7,13,27,28],
[9,14,18,21],
[9,14,19,20],
[10,13,17,22],
[10,13,19,20],
[11,12,17,22]]

def colsBad : List (List M) :=
[[11,12,18,21]]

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
private theorem srN : scanN ((clauses 30191843 false).map fun c => (c, mkB c)) (rows.map mkB) 4 0 = true := by
  decide +kernel

private theorem sr : scan (clauses 30191843 false) rows 4 [] = true := (scan_eqN _ _ _ _).trans srN

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem scN : scanN ((clauses 30191843 true).map fun c => (c, mkB c)) (cols.map mkB) 4 0 = true := by
  decide +kernel

private theorem sc : scan (clauses 30191843 true) cols 4 [] = true := (scan_eqN _ _ _ _).trans scN

theorem lb69 : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P {p | table 30191843 p = true} →
    8 ≤ P.card :=
  lb_of 30191843 rows cols sr sc fr fc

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

theorem cs_T : cs 30191843 = {p | table 30191843 p = true} := rfl

theorem snd_cs_compl (T : Nat) (hT : T < 2 ^ 25) (p : Cell) :
    p ∈ cs (2 ^ 25 - (T + 1)) ↔ p ∉ cs T := by
  simp only [cs, Set.mem_setOf_eq]
  rw [Nat.testBit_two_pow_sub_succ hT]
  have h25 : 5*p.1.val+p.2.val < 25 := by omega
  simp [h25]
theorem cs_Tc (p : Cell) : p ∈ cs 3362588 ↔ p ∉ cs 30191843 := by
  have e : (3362588 : Nat) = 2 ^ 25 - (30191843 + 1) := by norm_num
  rw [e]
  exact snd_cs_compl 30191843 (by norm_num) p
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
lemma blk0Cf : fastPruned 4 32898 197892 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk0Ct : fastPruned 4 32898 197892 true =
    [] := by
  decide +kernel

lemma blk0 : NoF 4 32898 197892 := by
  refine noF_of_cuts 4 32898 197892 (by decide +kernel) ?_ ?_
  · rw [blk0Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk0Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk1Cf : fastPruned 4 32962 196868 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk1Ct : fastPruned 4 32962 196868 true =
    [] := by
  decide +kernel

lemma blk1 : NoF 4 32962 196868 := by
  refine noF_of_cuts 4 32962 196868 (by decide +kernel) ?_ ?_
  · rw [blk1Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk1Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk2Cf : fastPruned 6 4235458 3343620 false =
    [(32962, 4202496)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk2Ct : fastPruned 6 4235458 3343620 true =
    [(196868, 3146752)] := by
  decide +kernel

lemma blk2 : NoF 6 4235458 3343620 := by
  refine noF_of_cuts 6 4235458 3343620 (by decide +kernel) ?_ ?_
  · rw [blk2Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 32962) (Y := 3343620) (X' := 4202496) (Y' := 3343620) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32962) (N' := 3343620) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk2Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 4235458) (Y := 3146752) (X' := 4235458) (Y' := 196868) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 4235458) (N' := 196868) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk3Cf : fastPruned 4 16785536 2114308 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk3Ct : fastPruned 4 16785536 2114308 true =
    [] := by
  decide +kernel

lemma blk3 : NoF 4 16785536 2114308 := by
  refine noF_of_cuts 4 16785536 2114308 (by decide +kernel) ?_ ?_
  · rw [blk3Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk3Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk4Cf : fastPruned 4 16789633 16644 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk4Ct : fastPruned 4 16789633 16644 true =
    [] := by
  decide +kernel

lemma blk4 : NoF 4 16789633 16644 := by
  refine noF_of_cuts 4 16789633 16644 (by decide +kernel) ?_ ?_
  · rw [blk4Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk4Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk5Cf : fastPruned 6 16789699 2115348 false =
    [(67, 16789632)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk5Ct : fastPruned 6 16789699 2115348 true =
    [(17172, 2098176)] := by
  decide +kernel

lemma blk5 : NoF 6 16789699 2115348 := by
  refine noF_of_cuts 6 16789699 2115348 (by decide +kernel) ?_ ?_
  · rw [blk5Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 67) (Y := 2115348) (X' := 16789632) (Y' := 2115348) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 16789632) (N' := 2115348) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk5Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 16789699) (Y := 2098176) (X' := 16789699) (Y' := 17172) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 16789699) (N' := 17172) blk4 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk6Cf : fastPruned 4 16818176 1197312 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk6Ct : fastPruned 4 16818176 1197312 true =
    [] := by
  decide +kernel

lemma blk6 : NoF 4 16818176 1197312 := by
  refine noF_of_cuts 4 16818176 1197312 (by decide +kernel) ?_ ?_
  · rw [blk6Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk6Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk7Cf : fastPruned 4 32898 1245444 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk7Ct : fastPruned 4 32898 1245444 true =
    [] := by
  decide +kernel

lemma blk7 : NoF 4 32898 1245444 := by
  refine noF_of_cuts 4 32898 1245444 (by decide +kernel) ?_ ?_
  · rw [blk7Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk7Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk8Cf : fastPruned 4 32899 1245188 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk8Ct : fastPruned 4 32899 1245188 true =
    [] := by
  decide +kernel

lemma blk8 : NoF 4 32899 1245188 := by
  refine noF_of_cuts 4 32899 1245188 (by decide +kernel) ?_ ?_
  · rw [blk8Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk8Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk9Cf : fastPruned 6 17334403 1245972 false =
    [(32899, 17301504)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk9Ct : fastPruned 6 17334403 1245972 true =
    [(1245188, 784)] := by
  decide +kernel

lemma blk9 : NoF 6 17334403 1245972 := by
  refine noF_of_cuts 6 17334403 1245972 (by decide +kernel) ?_ ?_
  · rw [blk9Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 32899) (Y := 1245972) (X' := 17301504) (Y' := 1245972) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32899) (N' := 1245972) blk7 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk9Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 17334403) (Y := 784) (X' := 17334403) (Y' := 1245188) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17334403) (N' := 1245188) blk8 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk10Cf : fastPruned 4 17342464 1131520 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk10Ct : fastPruned 4 17342464 1131520 true =
    [] := by
  decide +kernel

lemma blk10 : NoF 4 17342464 1131520 := by
  refine noF_of_cuts 4 17342464 1131520 (by decide +kernel) ?_ ?_
  · rw [blk10Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk10Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk11Cf : fastPruned 6 17342467 1131544 false =
    [(3, 17342464)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk11Ct : fastPruned 6 17342467 1131544 true =
    [(24, 1131520)] := by
  decide +kernel

lemma blk11 : NoF 6 17342467 1131544 := by
  refine noF_of_cuts 6 17342467 1131544 (by decide +kernel) ?_ ?_
  · rw [blk11Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 3) (Y := 1131544) (X' := 17342464) (Y' := 1131544) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17342464) (N' := 1131544) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk11Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 17342467) (Y := 1131520) (X' := 17342467) (Y' := 24) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17342467) (N' := 1131520) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk12Cf : fastPruned 4 16785536 1196800 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk12Ct : fastPruned 4 16785536 1196800 true =
    [] := by
  decide +kernel

lemma blk12 : NoF 4 16785536 1196800 := by
  refine noF_of_cuts 4 16785536 1196800 (by decide +kernel) ?_ ?_
  · rw [blk12Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk12Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk13Cf : fastPruned 4 25206784 1066240 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk13Ct : fastPruned 4 25206784 1066240 true =
    [] := by
  decide +kernel

lemma blk13 : NoF 4 25206784 1066240 := by
  refine noF_of_cuts 4 25206784 1066240 (by decide +kernel) ?_ ?_
  · rw [blk13Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk13Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk14Cf : fastPruned 6 29925504 1197824 false =
    [(29368448, 557056), (4194432, 25731072)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk14Ct : fastPruned 6 29925504 1197824 true =
    [(1066752, 131072)] := by
  decide +kernel

lemma blk14 : NoF 6 29925504 1197824 := by
  refine noF_of_cuts 6 29925504 1197824 (by decide +kernel) ?_ ?_
  · rw [blk14Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 29368448) (Y := 1197824) (X' := 557056) (Y' := 1197824) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 29368448) (N' := 1197824) blk12 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 4194432) (Y := 1197824) (X' := 25731072) (Y' := 1197824) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 1197824) blk6 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk14Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 29925504) (Y := 131072) (X' := 29925504) (Y' := 1066752) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 29925504) (N' := 1066752) blk13 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk15Cf : fastPruned 4 8322 82188 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk15Ct : fastPruned 4 8322 82188 true =
    [] := by
  decide +kernel

lemma blk15 : NoF 4 8322 82188 := by
  refine noF_of_cuts 4 8322 82188 (by decide +kernel) ?_ ?_
  · rw [blk15Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk15Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk16Cf : fastPruned 4 536706 16644 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk16Ct : fastPruned 4 536706 16644 true =
    [] := by
  decide +kernel

lemma blk16 : NoF 4 536706 16644 := by
  refine noF_of_cuts 4 536706 16644 (by decide +kernel) ?_ ?_
  · rw [blk16Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk16Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk17Cf : fastPruned 6 798850 213260 false =
    [(12418, 786432)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk17Ct : fastPruned 6 798850 213260 true =
    [(16652, 196608)] := by
  decide +kernel

lemma blk17 : NoF 6 798850 213260 := by
  refine noF_of_cuts 6 798850 213260 (by decide +kernel) ?_ ?_
  · rw [blk17Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 12418) (Y := 213260) (X' := 786432) (Y' := 213260) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 12418) (N' := 213260) blk15 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk17Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 798850) (Y := 196608) (X' := 798850) (Y' := 16652) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 798850) (N' := 16652) blk16 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk18Cf : fastPruned 4 17334274 3227648 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk18Ct : fastPruned 4 17334274 3227648 true =
    [] := by
  decide +kernel

lemma blk18 : NoF 4 17334274 3227648 := by
  refine noF_of_cuts 4 17334274 3227648 (by decide +kernel) ?_ ?_
  · rw [blk18Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk18Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk19Cf : fastPruned 6 21532674 3358724 false =
    [(17334274, 4198400)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk19Ct : fastPruned 6 21532674 3358724 true =
    [(131076, 3227648)] := by
  decide +kernel

lemma blk19 : NoF 6 21532674 3358724 := by
  refine noF_of_cuts 6 21532674 3358724 (by decide +kernel) ?_ ?_
  · rw [blk19Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 17334274) (Y := 3358724) (X' := 4198400) (Y' := 3358724) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17334274) (N' := 3358724) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk19Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 21532674) (Y := 3227648) (X' := 21532674) (Y' := 131076) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21532674) (N' := 3227648) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk20Cf : fastPruned 8 30191811 3360540 false =
    [(12628163, 17563648), (4239555, 25952256), (29372611, 819200), (4198595, 25993216), (25985219, 4206592), (17596611, 12595200), (32963, 30158848), (25993283, 4198528), (819267, 29372544), (67, 30191744)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk20Ct : fastPruned 8 30191811 3360540 true =
    [(3163932, 196608), (213788, 3146752), (17180, 3343360), (131868, 3228672), (3359748, 792), (131076, 3229464)] := by
  decide +kernel

lemma blk20 : NoF 8 30191811 3360540 := by
  refine noF_of_cuts 8 30191811 3360540 (by decide +kernel) ?_ ?_
  · rw [blk20Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut_ok (X := 12628163) (Y := 3360540) (X' := 17563648) (Y' := 3360540) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 12628163) (N' := 3360540) blk2 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 4239555) (Y := 3360540) (X' := 25952256) (Y' := 3360540) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 4239555) (N' := 3360540) blk2 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 29372611) (Y := 3360540) (X' := 819200) (Y' := 3360540) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 29372611) (N' := 3360540) blk5 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 4198595) (Y := 3360540) (X' := 25993216) (Y' := 3360540) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25993216) (N' := 3360540) blk6 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25985219) (Y := 3360540) (X' := 4206592) (Y' := 3360540) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25985219) (N' := 3360540) blk9 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 17596611) (Y := 3360540) (X' := 12595200) (Y' := 3360540) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17596611) (N' := 3360540) blk9 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 32963) (Y := 3360540) (X' := 30158848) (Y' := 3360540) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32963) (N' := 3360540) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25993283) (Y := 3360540) (X' := 4198528) (Y' := 3360540) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25993283) (N' := 3360540) blk11 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 819267) (Y := 3360540) (X' := 29372544) (Y' := 3360540) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 29372544) (N' := 3360540) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 67) (Y := 3360540) (X' := 30191744) (Y' := 3360540) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191744) (N' := 3360540) blk14 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk20Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut_ok (X := 30191811) (Y := 196608) (X' := 30191811) (Y' := 3163932) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 3163932) blk5 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 3146752) (X' := 30191811) (Y' := 213788) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 213788) blk17 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 3343360) (X' := 30191811) (Y' := 17180) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 17180) blk4 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 3228672) (X' := 30191811) (Y' := 131868) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 30191811) (N' := 3228672) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 792) (X' := 30191811) (Y' := 3359748) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 3359748) blk19 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 3229464) (X' := 30191811) (Y' := 131076) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 30191811) (N' := 3229464) blk11 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk21Cf : fastPruned 6 4235459 1248524 false =
    [(32963, 4202496)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk21Ct : fastPruned 6 4235459 1248524 true =
    [(196876, 1051648)] := by
  decide +kernel

lemma blk21 : NoF 6 4235459 1248524 := by
  refine noF_of_cuts 6 4235459 1248524 (by decide +kernel) ?_ ?_
  · rw [blk21Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 32963) (Y := 1248524) (X' := 4202496) (Y' := 1248524) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32963) (N' := 1248524) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk21Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 4235459) (Y := 1051648) (X' := 4235459) (Y' := 196876) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 4235459) (N' := 196876) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk22Cf : fastPruned 5 32963 1245444 false =
    [(32963, 0)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk22Ct : fastPruned 5 32963 1245444 true =
    [(1245444, 0), (196868, 1048576), (1245188, 256)] := by
  decide +kernel

lemma blk22 : NoF 5 32963 1245444 := by
  refine noF_of_cuts 5 32963 1245444 (by decide +kernel) ?_ ?_
  · rw [blk22Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 32963) (Y := 1245444) (X' := 0) (Y' := 1245444) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32963) (N' := 1245444) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk22Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 32963) (Y := 0) (X' := 32963) (Y' := 1245444) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 32963) (N' := 1245444) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 32963) (Y := 1048576) (X' := 32963) (Y' := 196868) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 32963) (N' := 196868) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 32963) (Y := 256) (X' := 32963) (Y' := 1245188) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 32963) (N' := 1245188) blk8 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk23Cf : fastPruned 4 8386 65804 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk23Ct : fastPruned 4 8386 65804 true =
    [] := by
  decide +kernel

lemma blk23 : NoF 4 8386 65804 := by
  refine noF_of_cuts 4 8386 65804 (by decide +kernel) ?_ ?_
  · rw [blk23Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk23Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk24Cf : fastPruned 5 41154 196876 false =
    [(41154, 0), (8386, 32768), (32962, 8192)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk24Ct : fastPruned 5 41154 196876 true =
    [(196876, 0)] := by
  decide +kernel

lemma blk24 : NoF 5 41154 196876 := by
  refine noF_of_cuts 5 41154 196876 (by decide +kernel) ?_ ?_
  · rw [blk24Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 41154) (Y := 196876) (X' := 0) (Y' := 196876) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 41154) (N' := 196876) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 8386) (Y := 196876) (X' := 32768) (Y' := 196876) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 8386) (N' := 196876) blk23 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 32962) (Y := 196876) (X' := 8192) (Y' := 196876) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32962) (N' := 196876) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk24Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 41154) (Y := 0) (X' := 41154) (Y' := 196876) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 41154) (N' := 196876) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk25Cf : fastPruned 7 4235459 1248524 false =
    [(4235459, 0), (32963, 4202496)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk25Ct : fastPruned 7 4235459 1248524 true =
    [(1248524, 0), (196876, 1051648)] := by
  decide +kernel

lemma blk25 : NoF 7 4235459 1248524 := by
  refine noF_of_cuts 7 4235459 1248524 (by decide +kernel) ?_ ?_
  · rw [blk25Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 4235459) (Y := 1248524) (X' := 0) (Y' := 1248524) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl blk21
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 32963) (Y := 1248524) (X' := 4202496) (Y' := 1248524) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32963) (N' := 1248524) blk0 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 32963) (N' := 1248524) blk22 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
  · rw [blk25Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 4235459) (Y := 0) (X' := 4235459) (Y' := 1248524) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr blk21
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 4235459) (Y := 1051648) (X' := 4235459) (Y' := 196876) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 4235459) (N' := 196876) blk24 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 4235459) (N' := 196876) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk26Cf : fastPruned 4 12418 16652 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk26Ct : fastPruned 4 12418 16652 true =
    [] := by
  decide +kernel

lemma blk26 : NoF 4 12418 16652 := by
  refine noF_of_cuts 4 12418 16652 (by decide +kernel) ?_ ?_
  · rw [blk26Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk26Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk27Cf : fastPruned 5 17051778 147724 false =
    [(274562, 16777216)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk27Ct : fastPruned 5 17051778 147724 true =
    [] := by
  decide +kernel

lemma blk27 : NoF 5 17051778 147724 := by
  refine noF_of_cuts 5 17051778 147724 (by decide +kernel) ?_ ?_
  · rw [blk27Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 274562) (Y := 147724) (X' := 16777216) (Y' := 147724) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 274562) (N' := 147724) blk26 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk27Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk28Cf : fastPruned 7 21246083 2245900 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk28Ct : fastPruned 7 21246083 2245900 true =
    [(147724, 2098176)] := by
  decide +kernel

lemma blk28 : NoF 7 21246083 2245900 := by
  refine noF_of_cuts 7 21246083 2245900 (by decide +kernel) ?_ ?_
  · rw [blk28Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk28Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 21246083) (Y := 2098176) (X' := 21246083) (Y' := 147724) (lo := 2) (hi := 5)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21246083) (N' := 147724) blk27 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk29Cf : fastPruned 6 16789697 3164932 false =
    [(65, 16789632)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk29Ct : fastPruned 6 16789697 3164932 true =
    [(17156, 3147776)] := by
  decide +kernel

lemma blk29 : NoF 6 16789697 3164932 := by
  refine noF_of_cuts 6 16789697 3164932 (by decide +kernel) ?_ ?_
  · rw [blk29Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 65) (Y := 3164932) (X' := 16789632) (Y' := 3164932) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 16789632) (N' := 3164932) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk29Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 16789697) (Y := 3147776) (X' := 16789697) (Y' := 17156) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 16789697) (N' := 17156) blk4 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk30Cf : fastPruned 4 16789632 17156 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk30Ct : fastPruned 4 16789632 17156 true =
    [] := by
  decide +kernel

lemma blk30 : NoF 4 16789632 17156 := by
  refine noF_of_cuts 4 16789632 17156 (by decide +kernel) ?_ ?_
  · rw [blk30Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk30Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk31Cf : fastPruned 4 25174144 2114304 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk31Ct : fastPruned 4 25174144 2114304 true =
    [] := by
  decide +kernel

lemma blk31 : NoF 4 25174144 2114304 := by
  refine noF_of_cuts 4 25174144 2114304 (by decide +kernel) ?_ ?_
  · rw [blk31Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk31Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk32Cf : fastPruned 5 25178240 2114308 false =
    [(25178240, 0)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk32Ct : fastPruned 5 25178240 2114308 true =
    [(2114308, 0), (17156, 2097152), (4, 2114304)] := by
  decide +kernel

lemma blk32 : NoF 5 25178240 2114308 := by
  refine noF_of_cuts 5 25178240 2114308 (by decide +kernel) ?_ ?_
  · rw [blk32Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25178240) (Y := 2114308) (X' := 0) (Y' := 2114308) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25178240) (N' := 2114308) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk32Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 25178240) (Y := 0) (X' := 25178240) (Y' := 2114308) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25178240) (N' := 2114308) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25178240) (Y := 2097152) (X' := 25178240) (Y' := 17156) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25178240) (N' := 17156) blk30 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25178240) (Y := 2114304) (X' := 25178240) (Y' := 4) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25178240) (N' := 2114304) blk31 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk33Cf : fastPruned 5 16789634 17164 false =
    [(16789634, 0), (12418, 16777216), (2, 16789632)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk33Ct : fastPruned 5 16789634 17164 true =
    [(17164, 0)] := by
  decide +kernel

lemma blk33 : NoF 5 16789634 17164 := by
  refine noF_of_cuts 5 16789634 17164 (by decide +kernel) ?_ ?_
  · rw [blk33Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 16789634) (Y := 17164) (X' := 0) (Y' := 17164) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 16789634) (N' := 17164) blk26 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 12418) (Y := 17164) (X' := 16777216) (Y' := 17164) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 12418) (N' := 17164) blk26 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 2) (Y := 17164) (X' := 16789632) (Y' := 17164) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 16789632) (N' := 17164) blk30 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk33Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 16789634) (Y := 0) (X' := 16789634) (Y' := 17164) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 16789634) (N' := 17164) blk26 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk34Cf : fastPruned 7 25178307 3164940 false =
    [(25178307, 0), (67, 25178240)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk34Ct : fastPruned 7 25178307 3164940 true =
    [(3164940, 0), (17164, 3147776)] := by
  decide +kernel

lemma blk34 : NoF 7 25178307 3164940 := by
  refine noF_of_cuts 7 25178307 3164940 (by decide +kernel) ?_ ?_
  · rw [blk34Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 25178307) (Y := 3164940) (X' := 0) (Y' := 3164940) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25178307) (N' := 3164940) blk29 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 67) (Y := 3164940) (X' := 25178240) (Y' := 3164940) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25178240) (N' := 3164940) blk32 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 25178240) (N' := 3164940) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
  · rw [blk34Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 25178307) (Y := 0) (X' := 25178307) (Y' := 3164940) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25178307) (N' := 3164940) blk29 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25178307) (Y := 3147776) (X' := 25178307) (Y' := 17164) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25178307) (N' := 17164) blk33 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 25178307) (N' := 17164) blk4 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk35Cf : fastPruned 4 25206784 1065992 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk35Ct : fastPruned 4 25206784 1065992 true =
    [] := by
  decide +kernel

lemma blk35 : NoF 4 25206784 1065992 := by
  refine noF_of_cuts 4 25206784 1065992 (by decide +kernel) ?_ ?_
  · rw [blk35Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk35Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk36Cf : fastPruned 5 25731072 1131528 false =
    [(25731072, 0)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk36Ct : fastPruned 5 25731072 1131528 true =
    [(1131528, 0), (1065992, 65536), (8, 1131520)] := by
  decide +kernel

lemma blk36 : NoF 5 25731072 1131528 := by
  refine noF_of_cuts 5 25731072 1131528 (by decide +kernel) ?_ ?_
  · rw [blk36Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25731072) (Y := 1131528) (X' := 0) (Y' := 1131528) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25731072) (N' := 1131528) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk36Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 25731072) (Y := 0) (X' := 25731072) (Y' := 1131528) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 1131528) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25731072) (Y := 65536) (X' := 25731072) (Y' := 1065992) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 1065992) blk35 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25731072) (Y := 1131520) (X' := 25731072) (Y' := 8) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25731072) (N' := 1131520) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk37Cf : fastPruned 6 17072323 3343124 false =
    [(32963, 17039360)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk37Ct : fastPruned 6 17072323 3343124 true =
    [(3342340, 784)] := by
  decide +kernel

lemma blk37 : NoF 6 17072323 3343124 := by
  refine noF_of_cuts 6 17072323 3343124 (by decide +kernel) ?_ ?_
  · rw [blk37Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 32963) (Y := 3343124) (X' := 17039360) (Y' := 3343124) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32963) (N' := 3343124) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk37Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 17072323) (Y := 784) (X' := 17072323) (Y' := 3342340) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17072323) (N' := 3342340) blk8 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk38Cf : fastPruned 4 16809987 3211268 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk38Ct : fastPruned 4 16809987 3211268 true =
    [] := by
  decide +kernel

lemma blk38 : NoF 4 16809987 3211268 := by
  refine noF_of_cuts 4 16809987 3211268 (by decide +kernel) ?_ ?_
  · rw [blk38Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk38Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk39Cf : fastPruned 5 16810115 3342340 false =
    [(16810115, 0), (32899, 16777216), (16809987, 128)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk39Ct : fastPruned 5 16810115 3342340 true =
    [(3342340, 0)] := by
  decide +kernel

lemma blk39 : NoF 5 16810115 3342340 := by
  refine noF_of_cuts 5 16810115 3342340 (by decide +kernel) ?_ ?_
  · rw [blk39Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 16810115) (Y := 3342340) (X' := 0) (Y' := 3342340) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 16810115) (N' := 3342340) blk8 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 32899) (Y := 3342340) (X' := 16777216) (Y' := 3342340) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32899) (N' := 3342340) blk8 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 16809987) (Y := 3342340) (X' := 128) (Y' := 3342340) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 16809987) (N' := 3342340) blk38 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk39Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 16810115) (Y := 0) (X' := 16810115) (Y' := 3342340) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 16810115) (N' := 3342340) blk8 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk40Cf : fastPruned 7 17072323 3343124 false =
    [(17072323, 0), (32963, 17039360)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk40Ct : fastPruned 7 17072323 3343124 true =
    [(3343124, 0), (3342340, 784)] := by
  decide +kernel

lemma blk40 : NoF 7 17072323 3343124 := by
  refine noF_of_cuts 7 17072323 3343124 (by decide +kernel) ?_ ?_
  · rw [blk40Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 17072323) (Y := 3343124) (X' := 0) (Y' := 3343124) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl blk37
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 32963) (Y := 3343124) (X' := 17039360) (Y' := 3343124) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32963) (N' := 3343124) blk1 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 32963) (N' := 3343124) blk22 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
  · rw [blk40Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 17072323) (Y := 0) (X' := 17072323) (Y' := 3343124) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr blk37
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 17072323) (Y := 784) (X' := 17072323) (Y' := 3342340) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17072323) (N' := 3342340) blk39 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 17072323) (N' := 3342340) blk8 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk41Cf : fastPruned 5 21536770 3358720 false =
    [(21528578, 8192)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk41Ct : fastPruned 5 21536770 3358720 true =
    [] := by
  decide +kernel

lemma blk41 : NoF 5 21536770 3358720 := by
  refine noF_of_cuts 5 21536770 3358720 (by decide +kernel) ?_ ?_
  · rw [blk41Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 21528578) (Y := 3358720) (X' := 8192) (Y' := 3358720) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21528578) (N' := 3358720) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk41Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk42Cf : fastPruned 7 21536770 3358744 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk42Ct : fastPruned 7 21536770 3358744 true =
    [(24, 3358720)] := by
  decide +kernel

lemma blk42 : NoF 7 21536770 3358744 := by
  refine noF_of_cuts 7 21536770 3358744 (by decide +kernel) ?_ ?_
  · rw [blk42Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk42Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 21536770) (Y := 3358720) (X' := 21536770) (Y' := 24) (lo := 5) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl blk41
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk43Cf : fastPruned 6 25731139 3229192 false =
    [(67, 25731072)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk43Ct : fastPruned 6 25731139 3229192 true =
    [(520, 3228672)] := by
  decide +kernel

lemma blk43 : NoF 6 25731139 3229192 := by
  refine noF_of_cuts 6 25731139 3229192 (by decide +kernel) ?_ ?_
  · rw [blk43Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 67) (Y := 3229192) (X' := 25731072) (Y' := 3229192) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 3229192) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk43Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25731139) (Y := 3228672) (X' := 25731139) (Y' := 520) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25731139) (N' := 3228672) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk44Cf : fastPruned 5 17342466 3228672 false =
    [(17342466, 0), (17334274, 8192), (2, 17342464)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk44Ct : fastPruned 5 17342466 3228672 true =
    [(3228672, 0)] := by
  decide +kernel

lemma blk44 : NoF 5 17342466 3228672 := by
  refine noF_of_cuts 5 17342466 3228672 (by decide +kernel) ?_ ?_
  · rw [blk44Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 17342466) (Y := 3228672) (X' := 0) (Y' := 3228672) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17342466) (N' := 3228672) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 17334274) (Y := 3228672) (X' := 8192) (Y' := 3228672) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17334274) (N' := 3228672) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 2) (Y := 3228672) (X' := 17342464) (Y' := 3228672) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17342464) (N' := 3228672) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk44Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 17342466) (Y := 0) (X' := 17342466) (Y' := 3228672) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17342466) (N' := 3228672) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk45Cf : fastPruned 7 25731139 3229192 false =
    [(25731139, 0), (67, 25731072)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk45Ct : fastPruned 7 25731139 3229192 true =
    [(3229192, 0), (520, 3228672)] := by
  decide +kernel

lemma blk45 : NoF 7 25731139 3229192 := by
  refine noF_of_cuts 7 25731139 3229192 (by decide +kernel) ?_ ?_
  · rw [blk45Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 25731139) (Y := 3229192) (X' := 0) (Y' := 3229192) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl blk43
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 67) (Y := 3229192) (X' := 25731072) (Y' := 3229192) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 3229192) blk36 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 3229192) blk10 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
  · rw [blk45Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 25731139) (Y := 0) (X' := 25731139) (Y' := 3229192) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr blk43
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25731139) (Y := 3228672) (X' := 25731139) (Y' := 520) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25731139) (N' := 3228672) blk10 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 25731139) (N' := 3228672) blk44 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk46Cf : fastPruned 6 25735296 1197824 false =
    [(25178240, 557056), (4224, 25731072)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk46Ct : fastPruned 6 25735296 1197824 true =
    [(1066752, 131072)] := by
  decide +kernel

lemma blk46 : NoF 6 25735296 1197824 := by
  refine noF_of_cuts 6 25735296 1197824 (by decide +kernel) ?_ ?_
  · rw [blk46Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 25178240) (Y := 1197824) (X' := 557056) (Y' := 1197824) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25178240) (N' := 1197824) blk12 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 4224) (Y := 1197824) (X' := 25731072) (Y' := 1197824) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 1197824) blk6 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk46Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25735296) (Y := 131072) (X' := 25735296) (Y' := 1066752) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25735296) (N' := 1066752) blk13 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk47Cf : fastPruned 4 16789632 148224 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk47Ct : fastPruned 4 16789632 148224 true =
    [] := by
  decide +kernel

lemma blk47 : NoF 4 16789632 148224 := by
  refine noF_of_cuts 4 16789632 148224 (by decide +kernel) ?_ ?_
  · rw [blk47Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk47Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk48Cf : fastPruned 4 25174144 1065728 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk48Ct : fastPruned 4 25174144 1065728 true =
    [] := by
  decide +kernel

lemma blk48 : NoF 4 25174144 1065728 := by
  refine noF_of_cuts 4 25174144 1065728 (by decide +kernel) ?_ ?_
  · rw [blk48Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk48Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk49Cf : fastPruned 5 25178240 1196800 false =
    [(25178240, 0)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk49Ct : fastPruned 5 25178240 1196800 true =
    [(1196800, 0), (148224, 1048576), (1065728, 131072)] := by
  decide +kernel

lemma blk49 : NoF 5 25178240 1196800 := by
  refine noF_of_cuts 5 25178240 1196800 (by decide +kernel) ?_ ?_
  · rw [blk49Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25178240) (Y := 1196800) (X' := 0) (Y' := 1196800) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25178240) (N' := 1196800) blk12 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk49Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 25178240) (Y := 0) (X' := 25178240) (Y' := 1196800) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25178240) (N' := 1196800) blk12 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25178240) (Y := 1048576) (X' := 25178240) (Y' := 148224) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25178240) (N' := 148224) blk47 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25178240) (Y := 131072) (X' := 25178240) (Y' := 1065728) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25178240) (N' := 1065728) blk48 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk50Cf : fastPruned 4 17342464 1197056 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk50Ct : fastPruned 4 17342464 1197056 true =
    [] := by
  decide +kernel

lemma blk50 : NoF 4 17342464 1197056 := by
  refine noF_of_cuts 4 17342464 1197056 (by decide +kernel) ?_ ?_
  · rw [blk50Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk50Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk51Cf : fastPruned 5 25731072 1197312 false =
    [(25731072, 0)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk51Ct : fastPruned 5 25731072 1197312 true =
    [(1197312, 0), (1066240, 131072), (256, 1197056)] := by
  decide +kernel

lemma blk51 : NoF 5 25731072 1197312 := by
  refine noF_of_cuts 5 25731072 1197312 (by decide +kernel) ?_ ?_
  · rw [blk51Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25731072) (Y := 1197312) (X' := 0) (Y' := 1197312) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25731072) (N' := 1197312) blk6 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk51Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 25731072) (Y := 0) (X' := 25731072) (Y' := 1197312) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 1197312) blk6 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25731072) (Y := 131072) (X' := 25731072) (Y' := 1066240) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 1066240) blk13 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25731072) (Y := 1197056) (X' := 25731072) (Y' := 256) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25731072) (N' := 1197056) blk50 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk52Cf : fastPruned 5 25206912 1066752 false =
    [(25206912, 0), (25174144, 32768), (128, 25206784)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk52Ct : fastPruned 5 25206912 1066752 true =
    [(1066752, 0)] := by
  decide +kernel

lemma blk52 : NoF 5 25206912 1066752 := by
  refine noF_of_cuts 5 25206912 1066752 (by decide +kernel) ?_ ?_
  · rw [blk52Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 25206912) (Y := 1066752) (X' := 0) (Y' := 1066752) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25206912) (N' := 1066752) blk13 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25174144) (Y := 1066752) (X' := 32768) (Y' := 1066752) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25174144) (N' := 1066752) blk48 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 128) (Y := 1066752) (X' := 25206784) (Y' := 1066752) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25206784) (N' := 1066752) blk13 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk52Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 25206912) (Y := 0) (X' := 25206912) (Y' := 1066752) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25206912) (N' := 1066752) blk13 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk53Cf : fastPruned 7 25735296 1197824 false =
    [(25735296, 0), (25178240, 557056), (4224, 25731072)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk53Ct : fastPruned 7 25735296 1197824 true =
    [(1197824, 0), (1066752, 131072)] := by
  decide +kernel

lemma blk53 : NoF 7 25735296 1197824 := by
  refine noF_of_cuts 7 25735296 1197824 (by decide +kernel) ?_ ?_
  · rw [blk53Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 25735296) (Y := 1197824) (X' := 0) (Y' := 1197824) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl blk46
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25178240) (Y := 1197824) (X' := 557056) (Y' := 1197824) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25178240) (N' := 1197824) blk12 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 25178240) (N' := 1197824) blk49 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 4224) (Y := 1197824) (X' := 25731072) (Y' := 1197824) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 1197824) blk51 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 25731072) (N' := 1197824) blk6 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
  · rw [blk53Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 25735296) (Y := 0) (X' := 25735296) (Y' := 1197824) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr blk46
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25735296) (Y := 131072) (X' := 25735296) (Y' := 1066752) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25735296) (N' := 1066752) blk52 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 25735296) (N' := 1066752) blk13 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk54Cf : fastPruned 5 12482 82188 false =
    [(12482, 0)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk54Ct : fastPruned 5 12482 82188 true =
    [(82188, 0), (16652, 65536), (65804, 16384)] := by
  decide +kernel

lemma blk54 : NoF 5 12482 82188 := by
  refine noF_of_cuts 5 12482 82188 (by decide +kernel) ?_ ?_
  · rw [blk54Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 12482) (Y := 82188) (X' := 0) (Y' := 82188) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 12482) (N' := 82188) blk15 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk54Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 12482) (Y := 0) (X' := 12482) (Y' := 82188) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 12482) (N' := 82188) blk15 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 12482) (Y := 65536) (X' := 12482) (Y' := 16652) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 12482) (N' := 16652) blk26 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 12482) (Y := 16384) (X' := 12482) (Y' := 65804) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 12482) (N' := 65804) blk23 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk55Cf : fastPruned 4 536704 17156 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk55Ct : fastPruned 4 536704 17156 true =
    [] := by
  decide +kernel

lemma blk55 : NoF 4 536704 17156 := by
  refine noF_of_cuts 4 536704 17156 (by decide +kernel) ?_ ?_
  · rw [blk55Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk55Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk56Cf : fastPruned 5 536706 17164 false =
    [(536706, 0), (12418, 524288), (2, 536704)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk56Ct : fastPruned 5 536706 17164 true =
    [(17164, 0)] := by
  decide +kernel

lemma blk56 : NoF 5 536706 17164 := by
  refine noF_of_cuts 5 536706 17164 (by decide +kernel) ?_ ?_
  · rw [blk56Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 536706) (Y := 17164) (X' := 0) (Y' := 17164) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 536706) (N' := 17164) blk16 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 12418) (Y := 17164) (X' := 524288) (Y' := 17164) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 12418) (N' := 17164) blk26 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 2) (Y := 17164) (X' := 536704) (Y' := 17164) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 536704) (N' := 17164) blk55 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk56Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 536706) (Y := 0) (X' := 536706) (Y' := 17164) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 536706) (N' := 17164) blk16 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk57Cf : fastPruned 7 798914 213772 false =
    [(798914, 0), (12482, 786432)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk57Ct : fastPruned 7 798914 213772 true =
    [(213772, 0), (17164, 196608)] := by
  decide +kernel

lemma blk57 : NoF 7 798914 213772 := by
  refine noF_of_cuts 7 798914 213772 (by decide +kernel) ?_ ?_
  · rw [blk57Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 798914) (Y := 213772) (X' := 0) (Y' := 213772) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 798914) (N' := 213772) blk17 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 12482) (Y := 213772) (X' := 786432) (Y' := 213772) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 12482) (N' := 213772) blk15 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 12482) (N' := 213772) blk54 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
  · rw [blk57Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 798914) (Y := 0) (X' := 798914) (Y' := 213772) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 798914) (N' := 213772) blk17 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 798914) (Y := 196608) (X' := 798914) (Y' := 17164) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 798914) (N' := 17164) blk56 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 798914) (N' := 17164) blk16 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk58Cf : fastPruned 5 17334275 3227652 false =
    [(17334275, 0)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk58Ct : fastPruned 5 17334275 3227652 true =
    [(3227652, 0), (3211268, 16384), (4, 3227648)] := by
  decide +kernel

lemma blk58 : NoF 5 17334275 3227652 := by
  refine noF_of_cuts 5 17334275 3227652 (by decide +kernel) ?_ ?_
  · rw [blk58Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 17334275) (Y := 3227652) (X' := 0) (Y' := 3227652) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17334275) (N' := 3227652) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk58Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 17334275) (Y := 0) (X' := 17334275) (Y' := 3227652) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17334275) (N' := 3227652) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 17334275) (Y := 16384) (X' := 17334275) (Y' := 3211268) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17334275) (N' := 3211268) blk38 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 17334275) (Y := 3227648) (X' := 17334275) (Y' := 4) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17334275) (N' := 3227648) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk59Cf : fastPruned 4 17338368 1131520 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk59Ct : fastPruned 4 17338368 1131520 true =
    [] := by
  decide +kernel

lemma blk59 : NoF 4 17338368 1131520 := by
  refine noF_of_cuts 4 17338368 1131520 (by decide +kernel) ?_ ?_
  · rw [blk59Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk59Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk60Cf : fastPruned 5 17338370 3228672 false =
    [(17338370, 0), (17334274, 4096), (2, 17338368)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk60Ct : fastPruned 5 17338370 3228672 true =
    [(3228672, 0)] := by
  decide +kernel

lemma blk60 : NoF 5 17338370 3228672 := by
  refine noF_of_cuts 5 17338370 3228672 (by decide +kernel) ?_ ?_
  · rw [blk60Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cut_ok (X := 17338370) (Y := 3228672) (X' := 0) (Y' := 3228672) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17338370) (N' := 3228672) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 17334274) (Y := 3228672) (X' := 4096) (Y' := 3228672) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17334274) (N' := 3228672) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 2) (Y := 3228672) (X' := 17338368) (Y' := 3228672) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17338368) (N' := 3228672) blk59 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk60Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact cut_ok (X := 17338370) (Y := 0) (X' := 17338370) (Y' := 3228672) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 17338370) (N' := 3228672) blk18 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk61Cf : fastPruned 7 21532675 3359748 false =
    [(21532675, 0), (17334275, 4198400)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk61Ct : fastPruned 7 21532675 3359748 true =
    [(3359748, 0), (131076, 3228672)] := by
  decide +kernel

lemma blk61 : NoF 7 21532675 3359748 := by
  refine noF_of_cuts 7 21532675 3359748 (by decide +kernel) ?_ ?_
  · rw [blk61Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 21532675) (Y := 3359748) (X' := 0) (Y' := 3359748) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21532675) (N' := 3359748) blk19 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 17334275) (Y := 3359748) (X' := 4198400) (Y' := 3359748) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17334275) (N' := 3359748) blk18 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 17334275) (N' := 3359748) blk58 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
  · rw [blk61Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 21532675) (Y := 0) (X' := 21532675) (Y' := 3359748) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21532675) (N' := 3359748) blk19 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21532675) (Y := 3228672) (X' := 21532675) (Y' := 131076) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21532675) (N' := 3228672) blk18 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 21532675) (N' := 3228672) blk60 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk62Cf : fastPruned 9 30191811 3362588 false =
    [(30191811, 0), (12628163, 17563648), (4239555, 25952256), (29634755, 557056), (29372611, 819200), (4198595, 25993216), (25985219, 4206592), (17596611, 12595200), (32963, 30158848), (30187587, 4224), (25993283, 4198528), (819267, 29372544), (67, 30191744)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk62Ct : fastPruned 9 30191811 3362588 true =
    [(3362588, 0), (3165980, 196608), (213788, 3148800), (17180, 3345408), (131868, 3230720), (3361796, 792), (131076, 3231512)] := by
  decide +kernel

lemma blk62 : NoF 9 30191811 3362588 := by
  refine noF_of_cuts 9 30191811 3362588 (by decide +kernel) ?_ ?_
  · rw [blk62Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut_ok (X := 30191811) (Y := 3362588) (X' := 0) (Y' := 3362588) (lo := 8) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 30191811) (N' := 3362588) blk20 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 12628163) (Y := 3362588) (X' := 17563648) (Y' := 3362588) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 12628163) (N' := 3362588) blk2 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 12628163) (N' := 3362588) blk25 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 4239555) (Y := 3362588) (X' := 25952256) (Y' := 3362588) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 4239555) (N' := 3362588) blk2 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 4239555) (N' := 3362588) blk25 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 29634755) (Y := 3362588) (X' := 557056) (Y' := 3362588) (lo := 7) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 29634755) (N' := 3362588) blk28 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 29372611) (Y := 3362588) (X' := 819200) (Y' := 3362588) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 29372611) (N' := 3362588) blk5 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 29372611) (N' := 3362588) blk34 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 4198595) (Y := 3362588) (X' := 25993216) (Y' := 3362588) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 25993216) (N' := 3362588) blk36 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 25993216) (N' := 3362588) blk6 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 25985219) (Y := 3362588) (X' := 4206592) (Y' := 3362588) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25985219) (N' := 3362588) blk9 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 25985219) (N' := 3362588) blk40 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 17596611) (Y := 3362588) (X' := 12595200) (Y' := 3362588) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 17596611) (N' := 3362588) blk9 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 17596611) (N' := 3362588) blk40 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 32963) (Y := 3362588) (X' := 30158848) (Y' := 3362588) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 32963) (N' := 3362588) blk0 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 32963) (N' := 3362588) blk22 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 30187587) (Y := 3362588) (X' := 4224) (Y' := 3362588) (lo := 7) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 30187587) (N' := 3362588) blk42 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 25993283) (Y := 3362588) (X' := 4198528) (Y' := 3362588) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 25993283) (N' := 3362588) blk11 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 25993283) (N' := 3362588) blk45 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 819267) (Y := 3362588) (X' := 29372544) (Y' := 3362588) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 29372544) (N' := 3362588) blk32 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 29372544) (N' := 3362588) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 67) (Y := 3362588) (X' := 30191744) (Y' := 3362588) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191744) (N' := 3362588) blk53 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 30191744) (N' := 3362588) blk14 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
  · rw [blk62Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut_ok (X := 30191811) (Y := 0) (X' := 30191811) (Y' := 3362588) (lo := 1) (hi := 8)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 3362588) blk20 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 196608) (X' := 30191811) (Y' := 3165980) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 3165980) blk34 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 3165980) blk5 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 3148800) (X' := 30191811) (Y' := 213788) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 213788) blk57 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 213788) blk17 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 3345408) (X' := 30191811) (Y' := 17180) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 17180) blk33 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 17180) blk4 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 3230720) (X' := 30191811) (Y' := 131868) (lo := 4) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 30191811) (N' := 3230720) blk10 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 30191811) (N' := 3230720) blk44 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 792) (X' := 30191811) (Y' := 3361796) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 3361796) blk61 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 30191811) (N' := 3361796) blk19 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 30191811) (Y := 3231512) (X' := 30191811) (Y' := 131076) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 30191811) (N' := 3231512) blk11 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 30191811) (N' := 3231512) blk45 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk63Cf : fastPruned 4 528546 197892 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk63Ct : fastPruned 4 528546 197892 true =
    [] := by
  decide +kernel

lemma blk63 : NoF 4 528546 197892 := by
  refine noF_of_cuts 4 528546 197892 (by decide +kernel) ?_ ?_
  · rw [blk63Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk63Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk64Cf : fastPruned 4 299009 1179660 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk64Ct : fastPruned 4 299009 1179660 true =
    [] := by
  decide +kernel

lemma blk64 : NoF 4 299009 1179660 := by
  refine noF_of_cuts 4 299009 1179660 (by decide +kernel) ?_ ?_
  · rw [blk64Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk64Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk65Cf : fastPruned 4 274434 132108 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk65Ct : fastPruned 4 274434 132108 true =
    [] := by
  decide +kernel

lemma blk65 : NoF 4 274434 132108 := by
  refine noF_of_cuts 4 274434 132108 (by decide +kernel) ?_ ?_
  · rw [blk65Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk65Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk66Cf : fastPruned 4 8683522 3211520 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk66Ct : fastPruned 4 8683522 3211520 true =
    [] := by
  decide +kernel

lemma blk66 : NoF 4 8683522 3211520 := by
  refine noF_of_cuts 4 8683522 3211520 (by decide +kernel) ?_ ?_
  · rw [blk66Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk66Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk67Cf : fastPruned 4 20971649 2097684 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk67Ct : fastPruned 4 20971649 2097684 true =
    [] := by
  decide +kernel

lemma blk67 : NoF 4 20971649 2097684 := by
  refine noF_of_cuts 4 20971649 2097684 (by decide +kernel) ?_ ?_
  · rw [blk67Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk67Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk68Cf : fastPruned 4 4464802 1248784 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk68Ct : fastPruned 4 4464802 1248784 true =
    [] := by
  decide +kernel

lemma blk68 : NoF 4 4464802 1248784 := by
  refine noF_of_cuts 4 4464802 1248784 (by decide +kernel) ?_ ?_
  · rw [blk68Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk68Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk69Cf : fastPruned 4 4751394 198148 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk69Ct : fastPruned 4 4751394 198148 true =
    [] := by
  decide +kernel

lemma blk69 : NoF 4 4751394 198148 := by
  refine noF_of_cuts 4 4751394 198148 (by decide +kernel) ?_ ?_
  · rw [blk69Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk69Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk70Cf : fastPruned 4 274496 198664 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk70Ct : fastPruned 4 274496 198664 true =
    [] := by
  decide +kernel

lemma blk70 : NoF 4 274496 198664 := by
  refine noF_of_cuts 4 274496 198664 (by decide +kernel) ?_ ?_
  · rw [blk70Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk70Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

theorem fitT : fit {p | table 30191843 p = true} 30191843 3362588 := by
  have h : ∀ i j : Fin 5, Nat.testBit 3362588 (5*i.val+j.val) = true → Nat.testBit 30191843 (5*i.val+j.val) = false := by
    decide
  refine ⟨fun _ hp => hp, fun p hp hm => ?_⟩
  have h2 := h p.1 p.2 hp
  change Nat.testBit 30191843 (5*p.1.val+p.2.val) = true at hm
  rw [h2] at hm
  exact Bool.false_ne_true hm

theorem lowT : lower 30191843 3362588 = 8 := by decide +kernel

theorem keyT : ∀ n, 8 ≤ n → n ≤ 9 → NoF n 30191843 3362588 := by
  intro n h1 h2
  interval_cases n
  · exact (NoF_mono (P' := 30191843) (N' := 3362588) blk20 (by decide +kernel) (by decide +kernel))
  · exact (NoF_mono (P' := 30191843) (N' := 3362588) blk62 (by decide +kernel) (by decide +kernel))

theorem lbFact0 : LB 30191843 3362588 10 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191843 3362588 = 8 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191843) (N' := 3362588) blk20 (by decide +kernel) (by decide +kernel))
  · exact (NoF_mono (P' := 30191843) (N' := 3362588) blk62 (by decide +kernel) (by decide +kernel))

theorem lbFact1 : LB 30191744 3362588 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191744 3362588 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191744) (N' := 3362588) blk14 (by decide +kernel) (by decide +kernel))

theorem lbFact2 : LB 30191843 213788 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191843 213788 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191843) (N' := 213788) blk17 (by decide +kernel) (by decide +kernel))

theorem lbFact3 : LB 17596643 3362588 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 17596643 3362588 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 17596643) (N' := 3362588) blk9 (by decide +kernel) (by decide +kernel))

theorem lbFact4 : LB 30191843 3361796 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191843 3361796 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191843) (N' := 3361796) blk19 (by decide +kernel) (by decide +kernel))

theorem lbFact5 : LB 4239587 3362588 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 4239587 3362588 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 4239587) (N' := 3362588) blk2 (by decide +kernel) (by decide +kernel))

theorem lbFact6 : LB 29372643 3362588 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 29372643 3362588 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 29372643) (N' := 3362588) blk5 (by decide +kernel) (by decide +kernel))

theorem lbFact7 : LB 25993315 3362588 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 25993315 3362588 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 25993315) (N' := 3362588) blk11 (by decide +kernel) (by decide +kernel))

theorem lbFact8 : LB 30191843 3165980 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191843 3165980 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191843) (N' := 3165980) blk5 (by decide +kernel) (by decide +kernel))

theorem lbFact9 : LB 30191843 3231512 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191843 3231512 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191843) (N' := 3231512) blk11 (by decide +kernel) (by decide +kernel))

theorem lbFact10 : LB 17596643 3345412 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 17596643 3345412 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 17596643) (N' := 3345412) blk8 (by decide +kernel) (by decide +kernel))

theorem lbFact11 : LB 4239587 197404 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 4239587 197404 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 4239587) (N' := 197404) blk1 (by decide +kernel) (by decide +kernel))

theorem lbFact12 : LB 17596515 3361796 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 17596515 3361796 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 17596515) (N' := 3361796) blk18 (by decide +kernel) (by decide +kernel))

theorem lbFact13 : LB 4206819 213788 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 4206819 213788 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 4206819) (N' := 213788) blk15 (by decide +kernel) (by decide +kernel))

theorem lbFact14 : LB 29372643 148252 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 29372643 148252 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 29372643) (N' := 148252) blk4 (by decide +kernel) (by decide +kernel))

theorem lbFact15 : LB 25993315 3361792 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 25993315 3361792 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 25993315) (N' := 3361792) blk10 (by decide +kernel) (by decide +kernel))

theorem lbFact16 : LB 827619 3361796 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 827619 3361796 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 827619) (N' := 3361796) blk8 (by decide +kernel) (by decide +kernel))

theorem lbFact17 : LB 21008611 213788 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 21008611 213788 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 21008611) (N' := 213788) blk1 (by decide +kernel) (by decide +kernel))

theorem lbFact18 : LB 17334499 3362056 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 17334499 3362056 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 17334499) (N' := 3362056) blk18 (by decide +kernel) (by decide +kernel))

theorem lbFact19 : LB 45283 3293980 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 45283 3293980 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 45283) (N' := 3293980) blk26 (by decide +kernel) (by decide +kernel))

theorem lbFact20 : LB 29372544 3362588 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 29372544 3362588 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 29372544) (N' := 3362588) blk3 (by decide +kernel) (by decide +kernel))

theorem lbFact21 : LB 25993216 3362588 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 25993216 3362588 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 25993216) (N' := 3362588) blk6 (by decide +kernel) (by decide +kernel))

theorem lbFact22 : LB 30191744 3165976 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191744 3165976 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191744) (N' := 3165976) blk13 (by decide +kernel) (by decide +kernel))

theorem lbFact23 : LB 30191682 1066780 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191682 1066780 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191682) (N' := 1066780) blk13 (by decide +kernel) (by decide +kernel))

theorem lbFact24 : LB 30191616 3231512 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191616 3231512 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191616) (N' := 3231512) blk10 (by decide +kernel) (by decide +kernel))

theorem lbFact25 : LB 32995 3362588 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 32995 3362588 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 32995) (N' := 3362588) blk0 (by decide +kernel) (by decide +kernel))

theorem lbFact26 : LB 21500131 3345676 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 21500131 3345676 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 21500131) (N' := 3345676) blk63 (by decide +kernel) (by decide +kernel))

theorem lbFact27 : LB 9216227 3361796 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 9216227 3361796 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 9216227) (N' := 3361796) blk8 (by decide +kernel) (by decide +kernel))

theorem lbFact28 : LB 30158976 3165980 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30158976 3165980 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30158976) (N' := 3165980) blk3 (by decide +kernel) (by decide +kernel))

theorem lbFact29 : LB 831587 3343132 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 831587 3343132 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 831587) (N' := 3343132) blk64 (by decide +kernel) (by decide +kernel))

theorem lbFact30 : LB 30159042 1181468 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30159042 1181468 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30159042) (N' := 1181468) blk65 (by decide +kernel) (by decide +kernel))

theorem lbFact31 : LB 30158979 3231488 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30158979 3231488 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30158979) (N' := 3231488) blk31 (by decide +kernel) (by decide +kernel))

theorem lbFact32 : LB 30191619 3346176 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191619 3346176 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191619) (N' := 3346176) blk66 (by decide +kernel) (by decide +kernel))

theorem lbFact33 : LB 29397219 213788 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 29397219 213788 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 29397219) (N' := 213788) blk1 (by decide +kernel) (by decide +kernel))

theorem lbFact34 : LB 30191843 3230720 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191843 3230720 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191843) (N' := 3230720) blk10 (by decide +kernel) (by decide +kernel))

theorem lbFact35 : LB 30191843 17180 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191843 17180 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191843) (N' := 17180) blk4 (by decide +kernel) (by decide +kernel))

theorem lbFact36 : LB 30191777 2296604 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191777 2296604 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191777) (N' := 2296604) blk67 (by decide +kernel) (by decide +kernel))

theorem lbFact37 : LB 12857571 3362324 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 12857571 3362324 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 12857571) (N' := 3362324) blk68 (by decide +kernel) (by decide +kernel))

theorem lbFact38 : LB 30179427 216860 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30179427 216860 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30179427) (N' := 216860) blk69 (by decide +kernel) (by decide +kernel))

theorem lbFact39 : LB 30191840 3345436 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 30191840 3345436 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 30191840) (N' := 3345436) blk70 (by decide +kernel) (by decide +kernel))

def factsF : List (Nat × Nat × Nat) := [(30191843, 3362588, 10), (30191744, 3362588, 7), (30191843, 213788, 7), (17596643, 3362588, 7), (30191843, 3361796, 7), (4239587, 3362588, 7), (29372643, 3362588, 7), (25993315, 3362588, 7), (30191843, 3165980, 7), (30191843, 3231512, 7), (17596643, 3345412, 5), (4239587, 197404, 5), (17596515, 3361796, 5), (4206819, 213788, 5), (29372643, 148252, 5), (25993315, 3361792, 5), (827619, 3361796, 5), (21008611, 213788, 5), (17334499, 3362056, 5), (45283, 3293980, 5), (29372544, 3362588, 5), (25993216, 3362588, 5), (30191744, 3165976, 5), (30191682, 1066780, 5), (30191616, 3231512, 5), (32995, 3362588, 5), (21500131, 3345676, 5), (9216227, 3361796, 5), (30158976, 3165980, 5), (831587, 3343132, 5), (30159042, 1181468, 5), (30158979, 3231488, 5), (30191619, 3346176, 5), (29397219, 213788, 5), (30191843, 3230720, 5), (30191843, 17180, 5), (30191777, 2296604, 5), (12857571, 3362324, 5), (30179427, 216860, 5), (30191840, 3345436, 5)]

theorem factsF_ok : ∀ x ∈ factsF, LB x.1 x.2.1 x.2.2 := by
  intro x hx
  simp only [factsF, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact lbFact11
  · exact lbFact12
  · exact lbFact13
  · exact lbFact14
  · exact lbFact15
  · exact lbFact16
  · exact lbFact17
  · exact lbFact18
  · exact lbFact19
  · exact lbFact20
  · exact lbFact21
  · exact lbFact22
  · exact lbFact23
  · exact lbFact24
  · exact lbFact25
  · exact lbFact26
  · exact lbFact27
  · exact lbFact28
  · exact lbFact29
  · exact lbFact30
  · exact lbFact31
  · exact lbFact32
  · exact lbFact33
  · exact lbFact34
  · exact lbFact35
  · exact lbFact36
  · exact lbFact37
  · exact lbFact38
  · exact lbFact39

end F9

theorem formula9 (z : Tr) (v : tv z = {p | table 30191843 p = true})
    (f : ∀ u ∈ leaves z, u ∈ free) (sz : (leaves z).length ≤ 9) : False := by
  have hF := F9.FmTr z f
  have hfit : F9.fit (tv z) 30191843 3362588 := by rw [v]; exact F9.fitT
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
  table 30191843 p && allCells.any fun q => !table 30191843 q && !sepBy Lm p q
def unsepQ (Lm : List (Bool × M)) : Nat := cellsMask fun q =>
  !table 30191843 q && allCells.any fun p => table 30191843 p && !sepBy Lm p q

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
    (v : tv t = {p | table 30191843 p = true}) (vs : tv s = H)
    (perm : (leaves t).Perm (H :: H :: L)) (hLm : ∀ u ∈ L, ∃ x ∈ Lm, u = den x.1 x.2)
    (fs : ∀ u ∈ leaves s, u ∈ free) {k : Nat} (hk : LB (unsepP Lm) (unsepQ Lm) k) :
    k ≤ (leaves s).length := by
  have key : ∀ p q : Cell, table 30191843 p = true → table 30191843 q = false →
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
      have : table 30191843 q = true := hq'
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

theorem shared_family (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 30191843 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) :
    ∃ r ∈ rows, ∃ c ∈ cols, (L ++ leaves s).length = 8 ∧
      covers (L ++ leaves s).toFinset r.toFinset c.toFinset := by
  classical
  obtain ⟨A,B,hc,h⟩ := get_families (L ++ leaves s).toFinset
    (fun u hu => f u (List.mem_toFinset.mp hu))
  have hs : separates (L ++ leaves s).toFinset {p | table 30191843 p = true} :=
    fun p q hpq => sepB v vs perm p q (fun u hu => hpq u (List.mem_toFinset.mpr hu))
  have ar : hits A (clauses 30191843 false) := forces_hits h hs false
  have ac : hits B (clauses 30191843 true) := forces_hits h hs true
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

def subsR : List (List M) := [[],[3],[8],[3,8],[18],[3,18],[8,18],[3,8,18],[20],[3,20],[8,20],[3,8,20],[18,20],[3,18,20],[8,18,20],[3,8,18,20],[26],[3,26],[8,26],[3,8,26],[20,26],[3,20,26],[8,20,26],[3,8,20,26],[9],[3,9],[9,20],[3,9,20],[9,26],[3,9,26],[9,20,26],[3,9,20,26],[10],[3,10],[10,20],[3,10,20],[24],[3,24],[10,24],[3,10,24],[20,24],[3,20,24],[10,20,24],[3,10,20,24],[25],[3,25],[10,25],[3,10,25],[20,25],[3,20,25],[10,20,25],[3,10,20,25],[12],[3,12],[12,20],[3,12,20],[12,26],[3,12,26],[12,20,26],[3,12,20,26],[21],[3,21],[12,21],[3,12,21],[21,26],[3,21,26],[12,21,26],[3,12,21,26],[22],[3,22],[12,22],[3,12,22],[12,24],[3,12,24],[22,24],[3,22,24],[12,22,24],[3,12,22,24],[12,25],[3,12,25],[22,25],[3,22,25],[12,22,25],[3,12,22,25],[13],[3,13],[13,20],[3,13,20],[13,26],[3,13,26],[13,20,26],[3,13,20,26],[13,22],[3,13,22],[13,24],[3,13,24],[13,22,24],[3,13,22,24],[14],[3,14],[14,20],[3,14,20],[14,24],[3,14,24],[14,20,24],[3,14,20,24],[14,25],[3,14,25],[14,20,25],[3,14,20,25],[14,21],[3,14,21],[21,24],[3,21,24],[14,21,24],[3,14,21,24],[5],[5,10],[19],[5,19],[10,19],[5,10,19],[28],[5,28],[10,28],[5,10,28],[19,28],[5,19,28],[10,19,28],[5,10,19,28],[5,22],[10,22],[5,10,22],[5,25],[5,10,25],[5,22,25],[10,22,25],[5,10,22,25],[11],[5,11],[5,18],[11,18],[5,11,18],[11,28],[5,11,28],[18,28],[5,18,28],[11,18,28],[5,11,18,28],[11,22],[5,11,22],[5,24],[11,24],[5,11,24],[5,22,24],[11,22,24],[5,11,22,24],[5,14],[14,18],[5,14,18],[5,14,25],[18,25],[5,18,25],[14,18,25],[5,14,18,25],[14,19],[5,14,19],[5,14,24],[19,24],[5,19,24],[14,19,24],[5,14,19,24],[6],[6,9],[6,19],[9,19],[6,9,19],[6,28],[9,28],[6,9,28],[6,19,28],[9,19,28],[6,9,19,28],[6,21],[9,21],[6,9,21],[6,26],[6,9,26],[6,21,26],[9,21,26],[6,9,21,26],[6,11],[17],[6,17],[11,17],[6,11,17],[6,11,28],[17,28],[6,17,28],[11,17,28],[6,11,17,28],[11,19],[6,11,19],[11,19,28],[6,11,19,28],[11,21],[6,11,21],[6,24],[6,11,24],[6,21,24],[11,21,24],[6,11,21,24],[6,13],[13,17],[6,13,17],[6,13,26],[17,26],[6,17,26],[13,17,26],[6,13,17,26],[13,19],[6,13,19],[6,13,24],[6,19,24],[13,19,24],[6,13,19,24],[7],[7,9],[7,18],[9,18],[7,9,18],[7,28],[7,9,28],[7,18,28],[9,18,28],[7,9,18,28],[7,20],[7,9,20],[7,26],[7,9,26],[7,20,26],[7,9,20,26],[7,10],[7,17],[10,17],[7,10,17],[7,10,28],[7,17,28],[10,17,28],[7,10,17,28],[7,19],[7,10,19],[7,19,28],[7,10,19,28],[7,10,20],[7,25],[7,10,25],[7,20,25],[7,10,20,25],[7,11],[7,11,18],[7,11,28],[7,11,18,28],[7,12],[12,17],[7,12,17],[7,12,26],[7,17,26],[12,17,26],[7,12,17,26],[12,18],[7,12,18],[7,12,25],[7,18,25],[12,18,25],[7,12,18,25],[9,10],[9,10,19],[9,10,20],[19,20],[9,19,20],[10,19,20],[9,10,19,20],[9,14],[9,14,18],[9,14,21],[18,21],[9,18,21],[14,18,21],[9,14,18,21],[9,14,19],[9,14,20],[14,19,20],[9,14,19,20],[10,13],[10,13,17],[10,13,22],[17,22],[10,17,22],[13,17,22],[10,13,17,22],[10,13,19],[10,13,20],[13,19,20],[10,13,19,20],[11,12],[11,12,17],[11,12,22],[11,17,22],[12,17,22],[11,12,17,22],[11,12,18],[11,12,21],[11,18,21],[12,18,21],[11,12,18,21],[22,28],[11,22,28],[17,22,28],[11,17,22,28],[21,28],[11,21,28],[18,21,28],[11,18,21,28],[23],[11,23],[18,23],[11,18,23],[23,28],[11,23,28],[18,23,28],[11,18,23,28],[19,22],[11,19,22],[19,22,28],[11,19,22,28],[21,22],[11,21,22],[21,22,24],[11,21,22,24],[11,26],[23,26],[11,23,26],[26,28],[11,26,28],[23,26,28],[11,23,26,28]]
def subsC : List (List M) := [[],[3],[4],[3,4],[9],[3,9],[4,9],[3,4,9],[24],[3,24],[4,24],[3,4,24],[9,24],[3,9,24],[4,9,24],[3,4,9,24],[13],[3,13],[4,13],[3,4,13],[13,24],[3,13,24],[4,13,24],[3,4,13,24],[5],[3,5],[12],[3,12],[5,12],[3,5,12],[5,24],[3,5,24],[12,24],[3,12,24],[5,12,24],[3,5,12,24],[14],[3,14],[5,14],[3,5,14],[14,24],[3,14,24],[5,14,24],[3,5,14,24],[6],[3,6],[6,13],[3,6,13],[6,24],[3,6,24],[6,13,24],[3,6,13,24],[20],[3,20],[12,20],[3,12,20],[25],[3,25],[12,25],[3,12,25],[20,25],[3,20,25],[12,20,25],[3,12,20,25],[21],[3,21],[12,21],[3,12,21],[21,24],[3,21,24],[12,21,24],[3,12,21,24],[26],[3,26],[12,26],[3,12,26],[21,26],[3,21,26],[12,21,26],[3,12,21,26],[22],[3,22],[12,22],[3,12,22],[22,25],[3,22,25],[12,22,25],[3,12,22,25],[13,20],[3,13,20],[20,24],[3,20,24],[13,20,24],[3,13,20,24],[13,26],[3,13,26],[20,26],[3,20,26],[13,20,26],[3,13,20,26],[13,22],[3,13,22],[22,24],[3,22,24],[13,22,24],[3,13,22,24],[14,20],[3,14,20],[14,25],[3,14,25],[14,20,25],[3,14,20,25],[14,21],[3,14,21],[14,21,24],[3,14,21,24],[5,6],[11],[5,11],[6,11],[5,6,11],[5,6,24],[11,24],[5,11,24],[6,11,24],[5,6,11,24],[10],[5,10],[19],[5,19],[10,19],[5,10,19],[28],[5,28],[10,28],[5,10,28],[19,28],[5,19,28],[10,19,28],[5,10,19,28],[5,22],[10,22],[5,10,22],[5,25],[10,25],[5,10,25],[5,22,25],[10,22,25],[5,10,22,25],[18],[5,18],[11,18],[5,11,18],[11,28],[5,11,28],[18,28],[5,18,28],[11,18,28],[5,11,18,28],[11,19],[5,11,19],[11,19,28],[5,11,19,28],[11,22],[5,11,22],[5,22,24],[11,22,24],[5,11,22,24],[14,18],[5,14,18],[5,14,25],[18,25],[5,18,25],[14,18,25],[5,14,18,25],[14,19],[5,14,19],[19,24],[5,19,24],[14,19,24],[5,14,19,24],[6,9],[6,19],[9,19],[6,9,19],[6,28],[9,28],[6,9,28],[6,19,28],[9,19,28],[6,9,19,28],[6,21],[9,21],[6,9,21],[6,26],[9,26],[6,9,26],[6,21,26],[9,21,26],[6,9,21,26],[17],[6,17],[11,17],[6,11,17],[6,11,28],[17,28],[6,17,28],[11,17,28],[6,11,17,28],[11,21],[6,11,21],[6,21,24],[11,21,24],[6,11,21,24],[13,17],[6,13,17],[6,13,26],[17,26],[6,17,26],[13,17,26],[6,13,17,26],[13,19],[6,13,19],[6,19,24],[13,19,24],[6,13,19,24],[7],[7,9],[7,18],[9,18],[7,9,18],[7,28],[7,9,28],[7,18,28],[9,18,28],[7,9,18,28],[7,19],[7,9,19],[7,19,28],[7,9,19,28],[7,20],[9,20],[7,9,20],[7,26],[7,9,26],[7,20,26],[9,20,26],[7,9,20,26],[26,28],[7,26,28],[9,26,28],[7,9,26,28],[27],[7,27],[9,27],[7,9,27],[27,28],[7,27,28],[9,27,28],[7,9,27,28],[7,10],[7,17],[10,17],[7,10,17],[7,10,28],[7,17,28],[10,17,28],[7,10,17,28],[10,20],[7,10,20],[7,25],[7,10,25],[7,20,25],[10,20,25],[7,10,20,25],[25,28],[7,25,28],[10,25,28],[7,10,25,28],[7,11],[7,11,17],[7,11,28],[7,11,17,28],[11,25],[7,11,25],[11,25,28],[7,11,25,28],[7,12],[12,17],[7,12,17],[7,12,26],[7,17,26],[12,17,26],[7,12,17,26],[12,18],[7,12,18],[7,12,25],[7,18,25],[12,18,25],[7,12,18,25],[25,26],[7,25,26],[12,25,26],[7,12,25,26],[7,13],[13,27],[7,13,27],[13,28],[7,13,28],[13,27,28],[7,13,27,28],[9,14],[9,14,18],[9,14,21],[18,21],[9,18,21],[14,18,21],[9,14,18,21],[9,14,19],[9,14,20],[19,20],[9,19,20],[14,19,20],[9,14,19,20],[10,13],[10,13,17],[10,13,22],[17,22],[10,17,22],[13,17,22],[10,13,17,22],[10,13,19],[10,13,20],[10,19,20],[13,19,20],[10,13,19,20],[11,12],[11,12,17],[11,12,22],[11,17,22],[12,17,22],[11,12,17,22],[11,12,18],[11,12,21],[11,18,21],[12,18,21],[11,12,18,21]]

def TN : Nat := 13953111673567532757552441815062189212550588681385049071555169099829962747138815311382538484221180985504818666680030705322837294080972615229596917035847632492563452113596103075022188531484
def TNt : Nat := 3316174389732586959419008393446286747960445724093044994790134695044574777180386657655475391109093350918030481260734703954454850721961809586785068095449717649277190144

def sepTab : List Nat := [0, 42535256567947529710887724961006354400, 1809197905797283844036531739866805978853514827091431423473436474520683675648, 1809196234280540665616007836713870273230070907792318391275790266954508401664, 76884238530097225597769506508225479210782747821041815973848088770353453951582478064241545369525843959861045362688, 76884167431638011006349864912827659370450272853710514270726999780954964476211725357948288135033548883322550060000, 76881963379402358672340975455495244321951035139092430615393296020862434115250677371222994503385524915096434769920, 76881892280943144080921333860097424481618558500244385733851683128311008934213945489062676706984695906030757838848, 3174293818961596561207495504023225570613694913834411567253379807891020372535091681392817545836320815113072320484051589687246964856262638637401835044864, 3174290794767598314585522674000251804330079008375156918808097263058866761682181630840213547279162421349904515096571213932871239973702923512139834490848, 3174197044753652669304364943288065049537985939138262817004338373262104825243724489354646405367561487916172150799448729490495124363495796023146577920000, 3174194020559654422682392113265091283254370033679008168559055828429951214390814437130525663631982570249851409706302374560252338919027546965357395737600, 3171197044307392020307317560498088896265562207776205053243007608278187810351442933835270631408129685789889927272190413931441859299082345842765639712768, 3171194020113393773685344730475115129981946231218491190206305421850636379658200408315335331147850203037323632409296750214204929652319447916004137501664, 3171100270099448128404186999762928375189850957929361436068537642596542028169434831209352821736879034103631931772402238214580036516701747709225088319488, 3171097245905449881782214169739954608906234981371647573031835456168990597476192304017900778298179027447912701203842595321476046308030315849936404480000, 4351078417311628918336394156080265640708229383666823835639728326531349649858503479659937690062705838473293974958645568150225865758524862922822550310951457909606604768032634512814060339200, 4350949782325159986217596332158430303956102015466271970929140307955546801384006554205993567736318175329510581197375541673709968467593347036261639075171236425742087811170443106776247173088, 4346962097744623090534863790581534864640153601249164164900911732105658498674601865133725775618300617872225374598061206467019380813480613800029692336333631486195021466575926582901487960064, 4346833462758154158416065966659699527888026233048612300190323713529855650200104939679781653291912954728441980836791178318986740344128574010315845394887430826463443947805201244336493165568, 4219356191167442428687422460120880806529804346301714371997597304909232811975983915381854240997402749882987346163649859631974203919492536344302727900582118131769291515243268293462589440000, 4219227556180973496568624636199045469777676978101162507287009286333429963501486918829450904079595445143806132562047358188127004925439931468343327189388608685043569794177894085925274616800, 4215239871600436600885892094622150030461728563884054701258780710483541660792080025704947459627568998229188510912424587361021049771956962732152044110778976188247725924172804844264722792448, 4215111236613967668767094270700314693709601195683502836548192691907738812317583029152544122709761693490007297310822084245657107599483833953039707693919487565654943641198896704200226340864, 135967180697661249569299885379950947001824761039467678516816968906881799325262275251100705655409830565413877188341419779729911431034499763253470831454910198785256382050756502110022402048, 135838545711192317450502061458115610249694368644917567184256120308105184567149444337901934883739622589476872574161342750610015582944590113524754208151777703977067012917962245849202327520, 131850861130655421767769519881220170933652204413864115874869813746030127065651686028740040961963175335429729534580668152555002173194391703693637193380708751530401164353769483421509222400, 131722226144186489648971695959384834181521812019314004542308965147253512307538855115541270190292967359492724920400589451918363146683958150811984864411597080855151233312441294633507519488, 4244954553474759920328189420566112820302949020153673974508003759628287017725766384713516981965035854049206998914215882889519189962955091197801257641916600901292202555253528261310808064, 4116319567005827801530365498730776068172556625603562641947155160851672259612864373055531618875186282714382544401663886438321638751956452070595158925496143231898069219276470500989076448, 128634986468932118797823921835336752130392394550111332560848598776614758112902011657985363089849571334824454512553667967940729631522542280141804382399633536454695244510990287503360000, 0, 0, 106293638021321755687324396231076704501252318438820037817325397894385001145509147332395541699983079372288702474160980027617332119639630751810261988723949272030, 3447735227385086887953241724767495582372319339434475348539577702669415212665011829891419347706071750016461819819550816010375762875535059414502102376061771865787465728, 3328847904958513861142515709094374745778198046140048120798983882655783757332449272715195271239402448735733768904424246514288992230716242592599926972212210587480781724, 107708397431552785051372553555116843133908085339591502811471865585838000113607217658026011824978241176631238254163689427994687945037661089585396772997733968982487014517506048, 103719197526680551800252447828226703884166000963861644533426665689654552902522162508063078235684512912892147193048638395685177108811549428695996876492617613099081426587708250, 99730000593993675156039272919409802669403422697981345666140437821133460260818009388188817049575076059586307784649301677513345551923300422650801743566125455113664233629286400, 95740800570234013184708119060037960422144270651425692841349571364318375710703604520662180774909938933636215459726827441374791058630390499610465385528081885118708643443532568, 3078672749676232938873652876423152088696365633588257768292698343533416695186836673005739280158735214294076891878818050998430852566617649585162940625524211636118455686990570312433664, 2944817412733788028487919830463940822243447977264845002732838464355340669220938798311771715529485317482088319976985659561053247503506629249422485772316691786954488037652276412373718, 2810962075791345614737885200507745882206656272197324237961760476856737799077682043760184316068041353913999653953306523252029028569886479173699699736698563854440160646496354566144000, 2677106738848900585464723434337486483272035618356843801576106050932995212480146830036867033875088771730602219840472868007228219677731801771160982732554582472348978885608058410128020, 2543251477701251489904590971102871054890975876889870416321483057722782649987203321897420881286309714087524701645225084109061686635029768468029766005977955506181179086590962825166848, 2409396136769606674646518380385532739792231646428142198327263648181067907800040910720503781692980718834475470462601648477260760559933750926150032931250899521149045291858357046037074, 2275540795837963880474486014767296259452501283498691872061048611239327449595806170447444982346591186884934640603033070386452292606140194566442982647497863790791994115502100403191808, 2141685454906318946328984703838909811872054055519895983241034654951946146777006420241178165189559506260476547209408370947228162702000519957764987421834346272832646209219492368106000, 67371597019085334889301831761007647816839240847417898663901588694307393625855285938789552795096889100458281133469012521260465314662128734568594413134254102411573129539655462732461391216640, 62880157217812979230015042976990074993459908276910790137882651910120818466069716227185001127774476160962299993326196272636426397391721546751963242938191917239966748587856554145035141462478, 58388717416540623570729799729354536365267918808305465420527497793161096826759558658794671125788498547539312216300276791968847433752844472049384177069826496427008960336582624127935110447104, 53897277615268267911442892057908243330840453756095359377440890183179974921307428315552780429116368044340645704748598332343544709059233455189095940075502160318941046457569603990506604736908, 49405837813995956133353630220318036735981706483857365427192229320511752591942818733556829445270838610192742266790347809799185519662735440223169066456674691374579664442919887757773897728000, 44914398012723596484866936563960919154475325267523682762857840101965647068518532800687741294998890706617662685586872280384102407969007240421540690121334284683437147622954833776035768904010, 40422958211451236836381312894327644864241795495979700183573124489868875986070787171319425571541513208249106527108788963827081662545881145545555340268704615735571561528957118558600941273088, 35931518410178877187894500350541807071687281797943020002171064445528223716979940606812998391919847740971341574496451223410734743428949116700269897135102058107967511781777953026860556493064, 31440079545893848212121894189147198037513295911746878874362960726135699839917258060182517871342676990843422502511839603474870349263310857276512773787604858458856509125572106185322222583808, 26948639610766155610390195019290285616901375132634789628700181677587993183616842344862766112158314420952035403048055911318456915243009903874700287823470487960090648257995286270878123497670, 22457199675638463008659090286499025583647814141200316744472967174712101888794095093330337541266657335400701785918159876921708260132383047210121750497060828589230056141828165314714408058880, 17965759740510770406927272229213392951987760880385229981742517300369848486827118746373246752732577201806629315045513973764031018688878264764652197734664307154002662347037233850268053016708, 13474319805383089772794812126610630263821172625953455031180909789621961523505159817316329805980569602140558451039808027182369501205323636655261272315761242478833916357590948324012724322304, 8982879870255393181863208084414173085082203201014791647202678306714724503566027880732041563846672068170072910515365054234911872761701671268451580212348650460531919621847983015256746166338, 4491439935127696590931722929625177389787101906641660901045902308701783765605692568221627271483615097673170911933305183948721435866825794430466758901674742954763529662957076858758234112000, 0]
def sepTabT : List Nat := [0, 128634986468932118797823921835336752130392394550111332560848598776614758112902011657985363089849571334824454512553667967940729631522542280141804382399633536454695244510990287503360000, 4116319567005827801530365498730776068172556625603562641947155160851672259612864373055531618875186282714382544401663886438321638751956452070595158925496143231898069219276470500989076448, 4244954553474759920328189420566112820302949020153673974508003759628287017725766384713516981965035854049206998914215882889519189962955091197801257641916600901292202555253528261310808064, 131722226144186489648971695959384834181521812019314004542308965147253512307538855115541270190292967359492724920400589451918363146683958150811984864411597080855151233312441294633507519488, 131850861130655421767769519881220170933652204413864115874869813746030127065651686028740040961963175335429729534580668152555002173194391703693637193380708751530401164353769483421509222400, 135838545711192317450502061458115610249694368644917567184256120308105184567149444337901934883739622589476872574161342750610015582944590113524754208151777703977067012917962245849202327520, 135967180697661249569299885379950947001824761039467678516816968906881799325262275251100705655409830565413877188341419779729911431034499763253470831454910198785256382050756502110022402048, 4215111236613967668767094270700314693709601195683502836548192691907738812317583029152544122709761693490007297310822084245657107599483833953039707693919487565654943641198896704200226340864, 4215239871600436600885892094622150030461728563884054701258780710483541660792080025704947459627568998229188510912424587361021049771956962732152044110778976188247725924172804844264722792448, 4219227556180973496568624636199045469777676978101162507287009286333429963501486918829450904079595445143806132562047358188127004925439931468343327189388608685043569794177894085925274616800, 4219356191167442428687422460120880806529804346301714371997597304909232811975983915381854240997402749882987346163649859631974203919492536344302727900582118131769291515243268293462589440000, 4346833462758154158416065966659699527888026233048612300190323713529855650200104939679781653291912954728441980836791178318986740344128574010315845394887430826463443947805201244336493165568, 4346962097744623090534863790581534864640153601249164164900911732105658498674601865133725775618300617872225374598061206467019380813480613800029692336333631486195021466575926582901487960064, 4350949782325159986217596332158430303956102015466271970929140307955546801384006554205993567736318175329510581197375541673709968467593347036261639075171236425742087811170443106776247173088, 4351078417311628918336394156080265640708229383666823835639728326531349649858503479659937690062705838473293974958645568150225865758524862922822550310951457909606604768032634512814060339200, 3171097245905449881782214169739954608906234981371647573031835456168990597476192304017900778298179027447912701203842595321476046308030315849936404480000, 3171100270099448128404186999762928375189850957929361436068537642596542028169434831209352821736879034103631931772402238214580036516701747709225088319488, 3171194020113393773685344730475115129981946231218491190206305421850636379658200408315335331147850203037323632409296750214204929652319447916004137501664, 3171197044307392020307317560498088896265562207776205053243007608278187810351442933835270631408129685789889927272190413931441859299082345842765639712768, 3174194020559654422682392113265091283254370033679008168559055828429951214390814437130525663631982570249851409706302374560252338919027546965357395737600, 3174197044753652669304364943288065049537985939138262817004338373262104825243724489354646405367561487916172150799448729490495124363495796023146577920000, 3174290794767598314585522674000251804330079008375156918808097263058866761682181630840213547279162421349904515096571213932871239973702923512139834490848, 3174293818961596561207495504023225570613694913834411567253379807891020372535091681392817545836320815113072320484051589687246964856262638637401835044864, 76881892280943144080921333860097424481618558500244385733851683128311008934213945489062676706984695906030757838848, 76881963379402358672340975455495244321951035139092430615393296020862434115250677371222994503385524915096434769920, 76884167431638011006349864912827659370450272853710514270726999780954964476211725357948288135033548883322550060000, 76884238530097225597769506508225479210782747821041815973848088770353453951582478064241545369525843959861045362688, 1809196234280540665616007836713870273230070907792318391275790266954508401664, 1809197905797283844036531739866805978853514827091431423473436474520683675648, 42535256567947529710887724961006354400, 0, 0, 4491439935127696590931722929625177389787101906641660901045902308701783765605692568221627271483615097673170911933305183948721435866825794430466758901674742954763529662957076858758234112000, 8982879870255393181863208084414173085082203201014791647202678306714724503566027880732041563846672068170072910515365054234911872761701671268451580212348650460531919621847983015256746166338, 13474319805383089772794812126610630263821172625953455031180909789621961523505159817316329805980569602140558451039808027182369501205323636655261272315761242478833916357590948324012724322304, 17965759740510770406927272229213392951987760880385229981742517300369848486827118746373246752732577201806629315045513973764031018688878264764652197734664307154002662347037233850268053016708, 22457199675638463008659090286499025583647814141200316744472967174712101888794095093330337541266657335400701785918159876921708260132383047210121750497060828589230056141828165314714408058880, 26948639610766155610390195019290285616901375132634789628700181677587993183616842344862766112158314420952035403048055911318456915243009903874700287823470487960090648257995286270878123497670, 31440079545893848212121894189147198037513295911746878874362960726135699839917258060182517871342676990843422502511839603474870349263310857276512773787604858458856509125572106185322222583808, 35931518410178877187894500350541807071687281797943020002171064445528223716979940606812998391919847740971341574496451223410734743428949116700269897135102058107967511781777953026860556493064, 40422958211451236836381312894327644864241795495979700183573124489868875986070787171319425571541513208249106527108788963827081662545881145545555340268704615735571561528957118558600941273088, 44914398012723596484866936563960919154475325267523682762857840101965647068518532800687741294998890706617662685586872280384102407969007240421540690121334284683437147622954833776035768904010, 49405837813995956133353630220318036735981706483857365427192229320511752591942818733556829445270838610192742266790347809799185519662735440223169066456674691374579664442919887757773897728000, 53897277615268267911442892057908243330840453756095359377440890183179974921307428315552780429116368044340645704748598332343544709059233455189095940075502160318941046457569603990506604736908, 58388717416540623570729799729354536365267918808305465420527497793161096826759558658794671125788498547539312216300276791968847433752844472049384177069826496427008960336582624127935110447104, 62880157217812979230015042976990074993459908276910790137882651910120818466069716227185001127774476160962299993326196272636426397391721546751963242938191917239966748587856554145035141462478, 67371597019085334889301831761007647816839240847417898663901588694307393625855285938789552795096889100458281133469012521260465314662128734568594413134254102411573129539655462732461391216640, 2141685454906318946328984703838909811872054055519895983241034654951946146777006420241178165189559506260476547209408370947228162702000519957764987421834346272832646209219492368106000, 2275540795837963880474486014767296259452501283498691872061048611239327449595806170447444982346591186884934640603033070386452292606140194566442982647497863790791994115502100403191808, 2409396136769606674646518380385532739792231646428142198327263648181067907800040910720503781692980718834475470462601648477260760559933750926150032931250899521149045291858357046037074, 2543251477701251489904590971102871054890975876889870416321483057722782649987203321897420881286309714087524701645225084109061686635029768468029766005977955506181179086590962825166848, 2677106738848900585464723434337486483272035618356843801576106050932995212480146830036867033875088771730602219840472868007228219677731801771160982732554582472348978885608058410128020, 2810962075791345614737885200507745882206656272197324237961760476856737799077682043760184316068041353913999653953306523252029028569886479173699699736698563854440160646496354566144000, 2944817412733788028487919830463940822243447977264845002732838464355340669220938798311771715529485317482088319976985659561053247503506629249422485772316691786954488037652276412373718, 3078672749676232938873652876423152088696365633588257768292698343533416695186836673005739280158735214294076891878818050998430852566617649585162940625524211636118455686990570312433664, 95740800570234013184708119060037960422144270651425692841349571364318375710703604520662180774909938933636215459726827441374791058630390499610465385528081885118708643443532568, 99730000593993675156039272919409802669403422697981345666140437821133460260818009388188817049575076059586307784649301677513345551923300422650801743566125455113664233629286400, 103719197526680551800252447828226703884166000963861644533426665689654552902522162508063078235684512912892147193048638395685177108811549428695996876492617613099081426587708250, 107708397431552785051372553555116843133908085339591502811471865585838000113607217658026011824978241176631238254163689427994687945037661089585396772997733968982487014517506048, 3328847904958513861142515709094374745778198046140048120798983882655783757332449272715195271239402448735733768904424246514288992230716242592599926972212210587480781724, 3447735227385086887953241724767495582372319339434475348539577702669415212665011829891419347706071750016461819819550816010375762875535059414502102376061771865787465728, 106293638021321755687324396231076704501252318438820037817325397894385001145509147332395541699983079372288702474160980027617332119639630751810261988723949272030, 0]

def rowsT : List Nat := [0, 1, 5, 6, 7, 12, 13, 15, 18, 19, 22, 23, 24]
def rowsN : List Nat := [2, 3, 4, 8, 9, 10, 11, 14, 16, 17, 20, 21]

def factsS : List (Nat × Nat × Nat) := [(16814080, 1196032, 6), (524290, 65552, 4), (16777345, 1049092, 5), (41024, 66816, 5), (8320, 147712, 4), (4227072, 1179648, 4), (16818176, 1064960, 4), (532608, 147712, 6), (4194306, 1114116, 4), (528384, 147456, 4), (16777280, 2097664, 4), (30191843, 3165980, 7), (32770, 1114116, 4), (532608, 16640, 4), (532608, 131328, 4), (4456450, 2228232, 5), (16781314, 16388, 4), (32896, 1179904, 4), (8224, 1065216, 4), (41088, 132352, 6), (524418, 133652, 5), (16809986, 1114128, 5), (4239587, 197404, 5), (16810112, 1180160, 6), (532482, 81920, 4), (16785472, 2113792, 5), (29372643, 3362588, 7), (25993315, 3362588, 7), (130, 2097668, 4), (4227074, 1114116, 5), (528386, 81924, 5), (30191843, 3362588, 10), (130, 66052, 4), (4206819, 213788, 5), (4227136, 1114112, 4), (532480, 147712, 4), (30191843, 3231512, 7), (8421376, 1179904, 4), (17596515, 3361796, 5), (8425536, 1247744, 5), (8320, 132352, 4), (30191744, 3165976, 5), (16777218, 2113540, 4), (4726976, 2230528, 5), (262274, 65796, 5), (16781314, 2113540, 5), (41024, 65792, 4), (16810112, 131584, 4), (532482, 81928, 5), (528416, 132608, 5), (16810112, 1049088, 4), (16781312, 2244608, 4), (536706, 2113796, 5), (16809984, 1180160, 4), (16809986, 1114112, 4), (16789634, 1065220, 5), (17342466, 1130752, 5), (16785408, 2113792, 4), (8421504, 1179904, 5), (16810114, 1245444, 5), (45283, 3293980, 5), (40960, 66816, 4), (528448, 133632, 5), (36866, 65540, 4), (798784, 147712, 5), (25206848, 1196288, 5), (4227136, 3342592, 5), (4456449, 1179656, 5), (4751456, 1114624, 5), (17596643, 3345412, 5), (29372643, 148252, 5), (25993315, 3361792, 5), (827619, 3361796, 5), (21008611, 213788, 5), (30191682, 1066780, 5), (21500131, 3345676, 5), (21499968, 2244608, 5), (16781376, 2247168, 5), (524418, 2228756, 5), (532544, 150272, 5), (30191744, 3362588, 7), (30191843, 213788, 7), (17596643, 3362588, 7), (30191843, 3361796, 7), (4239587, 3362588, 7), (4235424, 1179904, 5), (41090, 1245444, 5), (17072192, 3227904, 5), (17334499, 3362056, 5), (29372544, 3362588, 5), (25993216, 3362588, 5), (30191616, 3231512, 5), (32995, 3362588, 5), (30158976, 3165980, 5), (831587, 3343132, 5), (30159042, 1181468, 5), (30158979, 3231488, 5), (21499906, 2244608, 5), (30191619, 3346176, 5), (30191843, 3230720, 5), (30191843, 17180, 5), (4718656, 2228736, 5), (30191777, 2296604, 5), (4988960, 2244864, 5), (4718786, 2097668, 5), (12857571, 3362324, 5), (4718594, 2228240, 5), (30179427, 216860, 5), (30191840, 3345436, 5)]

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
  ([18, 20], [12, 20], 819299, 3362588, [([3, 8, 18, 20], [3, 12, 20, 25], [(0, 0), (0, 2), (1, 2), (1, 3), (1, 4), (2, 0), (2, 3), (4, 4)])]),
  ([3, 26], [7, 11], 30191616, 3346188, [([3, 8, 20, 26], [7, 11, 17, 28], [(3, 2), (3, 3)]), ([3, 8, 20, 26], [7, 11, 25, 28], [(0, 0), (0, 2), (0, 3), (1, 2), (2, 0), (2, 2), (2, 3), (2, 4)]), ([3, 9, 20, 26], [7, 11, 17, 28], [(3, 2), (3, 3)]), ([3, 9, 20, 26], [7, 11, 25, 28], [(0, 3), (3, 4)]), ([3, 12, 20, 26], [7, 11, 17, 28], [(3, 2), (3, 3)]), ([3, 12, 20, 26], [7, 11, 25, 28], [(2, 0), (3, 0)]), ([3, 12, 21, 26], [7, 11, 17, 28], [(3, 2), (3, 3)]), ([3, 12, 21, 26], [7, 11, 25, 28], [(0, 3), (4, 4)]), ([3, 13, 20, 26], [7, 11, 17, 28], [(3, 2), (3, 3)]), ([3, 13, 20, 26], [7, 11, 25, 28], [(0, 3), (3, 4)])]),
  ([3, 10], [3, 5], 30158848, 3362588, [([3, 10, 20, 24], [3, 5, 12, 24], [(0, 0), (0, 2), (1, 2), (1, 3), (2, 0), (2, 2), (3, 0), (3, 2)]), ([3, 10, 20, 24], [3, 5, 14, 24], [(4, 1), (4, 2)]), ([3, 10, 20, 25], [3, 5, 12, 24], [(0, 4), (3, 4)]), ([3, 10, 20, 25], [3, 5, 14, 24], [(4, 1), (4, 2)])]),
  ([12, 24], [9, 24], 4198627, 3362588, [([3, 12, 22, 24], [3, 4, 9, 24], [(0, 0), (0, 3), (2, 0), (2, 3), (2, 4), (3, 0), (3, 1), (3, 4)])]),
  ([12, 24], [7, 9], 29896931, 3345412, [([3, 12, 22, 24], [7, 9, 18, 28], [(0, 0), (0, 2)]), ([3, 12, 22, 24], [7, 9, 19, 28], [(0, 0), (1, 3), (2, 0), (2, 3), (2, 4), (3, 0), (3, 1), (3, 4)]), ([3, 12, 22, 24], [7, 9, 20, 26], [(4, 1), (4, 3)]), ([3, 12, 22, 24], [7, 9, 26, 28], [(0, 0), (0, 2)]), ([3, 12, 22, 24], [7, 9, 27, 28], [(0, 0), (0, 3), (2, 0), (2, 3), (2, 4), (3, 0), (3, 1), (3, 4)])]),
  ([13, 24], [7, 9], 29896931, 3345420, [([3, 13, 22, 24], [7, 9, 18, 28], [(0, 0), (0, 2)]), ([3, 13, 22, 24], [7, 9, 19, 28], [(0, 1), (0, 3), (0, 4), (1, 3), (2, 3), (3, 0), (3, 1), (3, 4)]), ([3, 13, 22, 24], [7, 9, 20, 26], [(4, 1), (4, 3)]), ([3, 13, 22, 24], [7, 9, 26, 28], [(0, 0), (0, 2)]), ([3, 13, 22, 24], [7, 9, 27, 28], [(0, 0), (0, 3)]), ([6, 13, 19, 24], [7, 9, 18, 28], [(0, 3), (4, 3)]), ([6, 13, 19, 24], [7, 9, 19, 28], [(0, 2), (4, 3)]), ([6, 13, 19, 24], [7, 9, 20, 26], [(4, 1), (4, 3)]), ([6, 13, 19, 24], [7, 9, 26, 28], [(0, 3), (4, 4)]), ([6, 13, 19, 24], [7, 9, 27, 28], [(0, 3), (4, 4)])]),
  ([14, 24], [18, 25], 12595427, 3362584, [([3, 14, 20, 24], [5, 14, 18, 25], [(4, 1), (4, 3)]), ([3, 14, 20, 24], [7, 12, 18, 25], [(0, 2), (1, 2), (2, 4), (3, 2), (3, 3), (4, 0), (4, 3), (4, 4)]), ([3, 14, 21, 24], [5, 14, 18, 25], [(4, 1), (4, 3)]), ([3, 14, 21, 24], [7, 12, 18, 25], [(0, 3), (4, 3)]), ([5, 14, 19, 24], [5, 14, 18, 25], [(4, 1), (4, 3)]), ([5, 14, 19, 24], [7, 12, 18, 25], [(1, 3), (4, 3)])]),
  ([14, 24], [25, 26], 4206819, 3362584, [([3, 14, 20, 24], [7, 12, 25, 26], [(0, 1), (0, 2), (0, 3), (1, 0), (4, 0), (4, 1), (4, 2), (4, 4)]), ([3, 14, 21, 24], [7, 12, 25, 26], [(0, 3), (2, 3)]), ([5, 14, 19, 24], [7, 12, 25, 26], [(1, 1), (4, 1)])]),
  ([5, 22], [12, 21], 25985123, 3297052, [([5, 10, 22, 25], [3, 12, 21, 24], [(0, 3), (4, 4)]), ([5, 10, 22, 25], [3, 12, 21, 26], [(0, 3), (4, 4)]), ([5, 10, 22, 25], [11, 12, 18, 21], [(0, 0), (0, 3)]), ([5, 11, 22, 24], [3, 12, 21, 24], [(1, 3), (2, 3), (3, 0), (3, 1), (3, 2), (4, 0), (4, 2), (4, 3)]), ([5, 11, 22, 24], [3, 12, 21, 26], [(4, 1), (4, 4)]), ([5, 11, 22, 24], [11, 12, 18, 21], [(0, 0), (0, 3)])]),
  ([5, 22], [10, 25], 30183651, 3165976, [([5, 10, 22, 25], [5, 10, 22, 25], [(4, 1), (4, 4)]), ([5, 10, 22, 25], [7, 10, 20, 25], [(0, 3), (4, 3)]), ([5, 10, 22, 25], [7, 10, 25, 28], [(0, 4), (4, 4)]), ([5, 11, 22, 24], [5, 10, 22, 25], [(4, 1), (4, 4)]), ([5, 11, 22, 24], [7, 10, 20, 25], [(4, 1), (4, 3)]), ([5, 11, 22, 24], [7, 10, 25, 28], [(0, 1), (0, 3), (1, 1), (2, 3), (2, 4), (3, 1), (3, 4), (4, 1)])]),
  ([11, 18], [12, 20], 25997411, 197404, [([5, 11, 18, 28], [3, 12, 20, 25], [(1, 1), (3, 1)]), ([7, 11, 18, 28], [3, 12, 20, 25], [(0, 0), (0, 2), (1, 2), (1, 3), (1, 4), (2, 0), (2, 3), (4, 4)]), ([11, 12, 18, 21], [3, 12, 20, 25], [(0, 3), (4, 4)]), ([11, 18, 21, 28], [3, 12, 20, 25], [(1, 1), (3, 1)]), ([11, 18, 23, 28], [3, 12, 20, 25], [(0, 0), (0, 2), (1, 2), (1, 3), (1, 4), (2, 0), (2, 3), (4, 4)])]),
  ([11, 18], [12, 22], 25997411, 2294556, [([5, 11, 18, 28], [3, 12, 22, 25], [(1, 1), (3, 1)]), ([5, 11, 18, 28], [11, 12, 17, 22], [(4, 1), (4, 3)]), ([7, 11, 18, 28], [3, 12, 22, 25], [(0, 3), (1, 0), (1, 2), (1, 4), (2, 3), (2, 4), (4, 0), (4, 4)]), ([7, 11, 18, 28], [11, 12, 17, 22], [(4, 1), (4, 3)]), ([11, 12, 18, 21], [3, 12, 22, 25], [(0, 3), (4, 4)]), ([11, 12, 18, 21], [11, 12, 17, 22], [(4, 1), (4, 3)]), ([11, 18, 21, 28], [3, 12, 22, 25], [(1, 1), (3, 1)]), ([11, 18, 21, 28], [11, 12, 17, 22], [(4, 1), (4, 3)]), ([11, 18, 23, 28], [3, 12, 22, 25], [(0, 1), (4, 1)]), ([11, 18, 23, 28], [11, 12, 17, 22], [(4, 1), (4, 3)])]),
  ([11, 19], [3, 13], 30158976, 3344156, [([6, 11, 19, 28], [3, 4, 13, 24], [(3, 2), (4, 2)]), ([6, 11, 19, 28], [3, 6, 13, 24], [(4, 1), (4, 2)]), ([6, 11, 19, 28], [3, 13, 20, 24], [(3, 2), (4, 2)]), ([6, 11, 19, 28], [3, 13, 20, 26], [(4, 1), (4, 3)]), ([6, 11, 19, 28], [3, 13, 22, 24], [(4, 1), (4, 2)]), ([11, 19, 22, 28], [3, 4, 13, 24], [(0, 1), (0, 2), (2, 0), (2, 2), (2, 4), (3, 0), (3, 1), (3, 4)]), ([11, 19, 22, 28], [3, 6, 13, 24], [(4, 1), (4, 2)]), ([11, 19, 22, 28], [3, 13, 20, 24], [(1, 2), (1, 4)]), ([11, 19, 22, 28], [3, 13, 20, 26], [(4, 1), (4, 3)]), ([11, 19, 22, 28], [3, 13, 22, 24], [(4, 1), (4, 2)])]),
  ([11, 19], [13, 28], 30191843, 131868, [([6, 11, 19, 28], [7, 13, 27, 28], [(3, 2), (4, 2)]), ([11, 19, 22, 28], [7, 13, 27, 28], [(0, 3), (1, 1), (2, 3), (2, 4), (3, 1), (3, 4), (4, 1), (4, 4)])]),
  ([17, 22], [18, 25], 13414627, 3165976, [([10, 13, 17, 22], [5, 14, 18, 25], [(4, 1), (4, 3)]), ([10, 13, 17, 22], [7, 12, 18, 25], [(0, 0), (2, 0)]), ([11, 12, 17, 22], [5, 14, 18, 25], [(4, 1), (4, 3)]), ([11, 12, 17, 22], [7, 12, 18, 25], [(1, 3), (4, 3)]), ([11, 17, 22, 28], [5, 14, 18, 25], [(4, 1), (4, 3)]), ([11, 17, 22, 28], [7, 12, 18, 25], [(0, 1), (0, 3), (1, 1), (2, 4), (3, 1), (3, 4), (4, 1), (4, 4)])]),
  ([17, 22], [25, 26], 5026019, 3165976, [([10, 13, 17, 22], [7, 12, 25, 26], [(0, 0), (2, 0)]), ([11, 12, 17, 22], [7, 12, 25, 26], [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3), (3, 1), (4, 3)]), ([11, 17, 22, 28], [7, 12, 25, 26], [(0, 1), (0, 4), (1, 1), (1, 4), (3, 1), (3, 4), (4, 0), (4, 4)])]),
  ([21, 22], [12, 21], 17596515, 3297052, [([11, 21, 22, 24], [3, 12, 21, 24], [(0, 1), (0, 3), (1, 1), (1, 3), (2, 3), (3, 1), (3, 4), (4, 1)]), ([11, 21, 22, 24], [3, 12, 21, 26], [(4, 1), (4, 4)]), ([11, 21, 22, 24], [11, 12, 18, 21], [(0, 0), (0, 3)])]),
  ([21, 22], [10, 25], 21795043, 3165976, [([11, 21, 22, 24], [5, 10, 22, 25], [(4, 1), (4, 4)]), ([11, 21, 22, 24], [7, 10, 20, 25], [(0, 1), (0, 2), (0, 3), (2, 0), (2, 3), (3, 1), (4, 1), (4, 4)]), ([11, 21, 22, 24], [7, 10, 25, 28], [(0, 1), (0, 2), (0, 3), (2, 3), (2, 4), (3, 1), (4, 1), (4, 4)])]),
  ([26, 28], [7, 11], 30191843, 3345408, [([11, 23, 26, 28], [7, 11, 17, 28], [(3, 2), (3, 3)]), ([11, 23, 26, 28], [7, 11, 25, 28], [(0, 0), (0, 2), (0, 3), (1, 2), (2, 0), (2, 2), (2, 3), (2, 4)])])]
def kPairs : List (List M × List M) := kCert.map fun e => (e.1, e.2.1)

def kCore (Xs Lw : List Nat) (P Q TP TQ : Nat) : Bool :=
  (kReach Xs 4).all fun x => !kFit x P Q || (kReach (x :: Lw) 6).all fun y => !kFit y TP TQ
def kRest (lr lc r c : List M) : List (Bool × M) :=
  tagL (r.filter fun m => decide (m ∉ lr)) (c.filter fun m => decide (m ∉ lc))

def kInst (Pm Qm : Nat) (lr lc r c : List M) (wl : List Cell) : Bool :=
  kCore ((kRest lr lc r c).map fun e => kPrj wl (kMem e)) ((tagL lr lc).map fun e => kPrj wl (kMem e))
    (kPrj wl fun p => Pm.testBit (cidx p)) (kPrj wl fun p => Qm.testBit (cidx p))
    (kPrj wl fun p => table 30191843 p) (kPrj wl fun p => !table 30191843 p)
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
theorem kOK_c0 : (kCert.take 2).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c1 : ((kCert.drop 2).take 2).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c2 : (((kCert.drop 2).drop 2).take 2).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c3 : ((((kCert.drop 2).drop 2).drop 2).take 2).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c4 : (((((kCert.drop 2).drop 2).drop 2).drop 2).take 2).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c5 : ((((((kCert.drop 2).drop 2).drop 2).drop 2).drop 2).take 2).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c6 : (((((((kCert.drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).take 2).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c7 : ((((((((kCert.drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).take 2).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c8 : (((((((((kCert.drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).take 2).all kG = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem kOK_c9 : (((((((((kCert.drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).drop 2).all kG = true := by decide +kernel

theorem kOK_true : kOK = true := k_all_split _ _ 2 kOK_c0 (k_all_split _ _ 2 kOK_c1 (k_all_split _ _ 2 kOK_c2 (k_all_split _ _ 2 kOK_c3 (k_all_split _ _ 2 kOK_c4 (k_all_split _ _ 2 kOK_c5 (k_all_split _ _ 2 kOK_c6 (k_all_split _ _ 2 kOK_c7 (k_all_split _ _ 2 kOK_c8 (kOK_c9)))))))))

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
    (v : tv t = {p | table 30191843 p = true})
    (perm : (leaves t).Perm (H :: H :: L)) (hLm : ∀ u ∈ L, ∃ x ∈ Lm, u = den x.1 x.2) :
    (∀ p : Cell, (unsepP Lm).testBit (cidx p) = true → p ∈ H) ∧
      (∀ q : Cell, (unsepQ Lm).testBit (cidx q) = true → q ∉ H) := by
  have key : ∀ p q : Cell, table 30191843 p = true → table 30191843 q = false →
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
      have : table 30191843 q = true := hq'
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
  (TN.testBit (25 * cidx p + cidx q) == (table 30191843 p && !table 30191843 q)) &&
  (TNt.testBit (25 * cidx q + cidx p) == (table 30191843 p && !table 30191843 q)) &&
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
    TN.testBit (25 * cidx p + cidx q) = (table 30191843 p && !table 30191843 q) ∧
    TNt.testBit (25 * cidx q + cidx p) = (table 30191843 p && !table 30191843 q) ∧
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

def idxR : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,8,9,10,11,16,17,18,19,20,21,22,23],[0,1,24,25,8,9,26,27,16,17,28,29,20,21,30,31],[0,1,32,33,8,9,34,35,36,37,38,39,40,41,42,43],[0,1,32,33,8,9,34,35,44,45,46,47,48,49,50,51],[0,1,52,53,8,9,54,55,16,17,56,57,20,21,58,59],[0,1,52,53,60,61,62,63,16,17,56,57,64,65,66,67],[0,1,52,53,68,69,70,71,36,37,72,73,74,75,76,77],[0,1,52,53,68,69,70,71,44,45,78,79,80,81,82,83],[0,1,84,85,8,9,86,87,16,17,88,89,20,21,90,91],[0,1,84,85,68,69,92,93,36,37,94,95,74,75,96,97],[0,1,98,99,8,9,100,101,36,37,102,103,40,41,104,105],[0,1,98,99,8,9,100,101,44,45,106,107,48,49,108,109],[0,1,98,99,60,61,110,111,36,37,102,103,112,113,114,115],[0,116,32,117,118,119,120,121,122,123,124,125,126,127,128,129],[0,116,32,117,68,130,131,132,44,133,46,134,80,135,136,137],[0,116,138,139,4,140,141,142,122,123,143,144,145,146,147,148],[0,116,138,139,68,130,149,150,36,151,152,153,74,154,155,156],[0,116,98,157,4,140,158,159,44,133,106,160,161,162,163,164],[0,116,98,157,118,119,165,166,36,151,102,167,168,169,170,171],[0,172,24,173,118,174,175,176,122,177,178,179,126,180,181,182],[0,172,24,173,60,183,184,185,16,186,28,187,64,188,189,190],[0,172,138,191,192,193,194,195,122,177,143,196,197,198,199,200],[0,172,138,191,118,174,201,202,122,177,143,196,126,180,203,204],[0,172,138,191,60,183,205,206,36,207,152,208,112,209,210,211],[0,172,84,212,192,193,213,214,16,186,88,215,216,217,218,219],[0,172,84,212,118,174,220,221,36,207,94,222,168,223,224,225],[0,226,24,227,4,228,229,230,122,231,178,232,145,233,234,235],[0,226,24,227,8,236,26,237,16,238,28,239,20,240,30,241],[0,226,32,242,192,243,244,245,122,231,124,246,197,247,248,249],[0,226,32,242,118,250,120,251,122,231,124,246,126,252,128,253],[0,226,32,242,8,236,34,254,44,255,46,256,48,257,50,258],[0,226,138,259,4,228,141,260,122,231,143,261,145,233,147,262],[0,226,52,263,192,243,264,265,16,238,56,266,216,267,268,269],[0,226,52,263,4,228,270,271,44,255,78,272,161,273,274,275],[0,24,32,276,118,175,120,277,8,26,34,278,279,280,281,282],[0,24,98,283,4,229,158,284,60,184,110,285,286,287,288,289],[0,24,98,283,118,175,165,290,8,26,100,291,279,280,292,293],[0,32,84,294,192,244,213,295,68,131,92,296,297,298,299,300],[0,32,84,294,118,120,220,301,8,34,86,302,279,281,303,304],[0,138,52,305,192,194,264,306,68,149,70,307,297,308,309,310],[0,138,52,305,4,141,270,311,60,205,62,312,286,313,314,315],[0,138,192,194,68,149,297,308,122,143,197,199,316,317,318,319],[0,138,4,141,60,205,286,313,122,143,145,147,320,321,322,323],[0,138,4,141,324,325,326,327,122,143,145,147,328,329,330,331],[0,138,118,201,68,149,332,333,122,143,126,203,316,317,334,335],[0,138,60,205,68,149,336,337,36,152,112,210,74,155,338,339],[0,138,324,325,16,340,341,342,122,143,328,329,343,344,345,346]]
def idxC : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,16,17,18,19,8,9,10,11,20,21,22,23],[0,1,24,25,26,27,28,29,8,9,30,31,32,33,34,35],[0,1,24,25,36,37,38,39,8,9,30,31,40,41,42,43],[0,1,44,45,16,17,46,47,8,9,48,49,20,21,50,51],[0,1,26,27,52,53,54,55,56,57,58,59,60,61,62,63],[0,1,26,27,64,65,66,67,8,9,32,33,68,69,70,71],[0,1,26,27,64,65,66,67,72,73,74,75,76,77,78,79],[0,1,26,27,80,81,82,83,56,57,58,59,84,85,86,87],[0,1,16,17,52,53,88,89,8,9,20,21,90,91,92,93],[0,1,16,17,52,53,88,89,72,73,94,95,96,97,98,99],[0,1,16,17,80,81,100,101,8,9,20,21,102,103,104,105],[0,1,36,37,52,53,106,107,56,57,108,109,60,61,110,111],[0,1,36,37,64,65,112,113,8,9,40,41,68,69,114,115],[0,24,44,116,117,118,119,120,8,30,48,121,122,123,124,125],[0,24,126,127,128,129,130,131,132,133,134,135,136,137,138,139],[0,24,126,127,80,140,141,142,56,143,144,145,84,146,147,148],[0,24,117,118,149,150,151,152,132,133,153,154,155,156,157,158],[0,24,117,118,128,129,159,160,132,133,153,154,136,137,161,162],[0,24,117,118,80,140,163,164,8,30,122,123,102,165,166,167],[0,24,36,38,149,150,168,169,56,143,108,170,171,172,173,174],[0,24,36,38,128,129,175,176,8,30,40,42,177,178,179,180],[0,44,4,181,128,182,183,184,132,185,186,187,136,188,189,190],[0,44,4,181,64,191,192,193,72,194,195,196,76,197,198,199],[0,44,117,119,200,201,202,203,132,185,153,204,205,206,207,208],[0,44,117,119,64,191,209,210,8,48,122,124,68,211,212,213],[0,44,16,46,200,201,214,215,72,194,94,216,217,218,219,220],[0,44,16,46,128,182,221,222,8,48,20,50,177,223,224,225],[0,226,4,227,149,228,229,230,132,231,186,232,155,233,234,235],[0,226,4,227,128,236,183,237,132,231,186,232,136,238,189,239],[0,226,4,227,52,240,241,242,72,243,195,244,96,245,246,247],[0,226,4,227,72,243,195,244,132,231,186,232,248,249,250,251],[0,226,4,227,252,253,254,255,132,231,186,232,256,257,258,259],[0,226,126,260,200,261,262,263,132,231,134,264,205,265,266,267],[0,226,126,260,52,240,268,269,56,270,144,271,60,272,273,274],[0,226,126,260,56,270,144,271,132,231,134,264,275,276,277,278],[0,226,117,279,200,261,202,280,132,231,153,281,205,265,207,282],[0,226,117,279,56,270,283,284,132,231,153,281,275,276,285,286],[0,226,26,287,200,261,288,289,72,243,74,290,217,291,292,293],[0,226,26,287,149,228,294,295,56,270,58,296,171,297,298,299],[0,226,26,287,56,270,58,296,72,243,74,290,300,301,302,303],[0,226,16,304,252,253,305,306,132,231,307,308,256,257,309,310],[0,4,36,311,149,229,168,312,64,192,112,313,314,315,316,317],[0,4,36,311,128,183,175,318,52,241,106,319,320,321,322,323],[0,126,16,324,200,262,214,325,80,141,100,326,327,328,329,330],[0,126,16,324,128,130,221,331,52,268,88,332,320,333,334,335],[0,117,26,336,200,202,288,337,80,163,82,338,327,339,340,341],[0,117,26,336,149,151,294,342,64,209,66,343,314,344,345,346]]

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
  have c0 : (subsR.take 29).all sharedG = true := by decide +kernel
  have c1 : ((subsR.drop 29).take 29).all sharedG = true := by decide +kernel
  have c2 : (((subsR.drop 29).drop 29).take 29).all sharedG = true := by decide +kernel
  have c3 : ((((subsR.drop 29).drop 29).drop 29).take 29).all sharedG = true := by decide +kernel
  have c4 : (((((subsR.drop 29).drop 29).drop 29).drop 29).take 29).all sharedG = true := by decide +kernel
  have c5 : ((((((subsR.drop 29).drop 29).drop 29).drop 29).drop 29).take 29).all sharedG = true := by decide +kernel
  have c6 : (((((((subsR.drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).take 29).all sharedG = true := by decide +kernel
  have c7 : ((((((((subsR.drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).take 29).all sharedG = true := by decide +kernel
  have c8 : (((((((((subsR.drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).take 29).all sharedG = true := by decide +kernel
  have c9 : ((((((((((subsR.drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).take 29).all sharedG = true := by decide +kernel
  have c10 : (((((((((((subsR.drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).take 29).all sharedG = true := by decide +kernel
  have c11 : (((((((((((subsR.drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).drop 29).all sharedG = true := by decide +kernel
  exact asm_all_split _ _ 29 c0 (asm_all_split _ _ 29 c1 (asm_all_split _ _ 29 c2 (asm_all_split _ _ 29 c3 (asm_all_split _ _ 29 c4 (asm_all_split _ _ 29 c5 (asm_all_split _ _ 29 c6 (asm_all_split _ _ 29 c7 (asm_all_split _ _ 29 c8 (asm_all_split _ _ 29 c9 (asm_all_split _ _ 29 c10 (c11)))))))))))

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

theorem shared_k3 (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 30191843 p = true})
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
    have hfy := kFit_of wl y _ agy (fun p => table 30191843 p) (fun p => !table 30191843 p)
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
    !table 30191843 (p.1, Fin.ofNat 5 a) && table 30191843 (q.1, Fin.ofNat 5 b) &&
    onlySep c p.2 (Fin.ofNat 5 a) (getF r c i).2 && onlySep c (Fin.ofNat 5 b) q.2 (getF r c i).2
  else
    !table 30191843 (Fin.ofNat 5 a, p.2) && table 30191843 (Fin.ofNat 5 b, q.2) &&
    onlySep r p.1 (Fin.ofNat 5 a) (getF r c i).2 && onlySep r (Fin.ofNat 5 b) q.1 (getF r c i).2)

def dg (w k : Nat) : Nat := w / 8 ^ k % 8

def zwValid (r c : List M) (w : Nat) : Bool :=
  table 30191843 (cellOf (dg w 1) (dg w 2)) && !table 30191843 (cellOf (dg w 3) (dg w 4)) &&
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
  table 30191843 (cellOf (dg w o) (dg w (o+1))) && !table 30191843 (cellOf (dg w (o+2)) (dg w (o+3))) &&
  !table 30191843 (cellOf (dg w (o+5)) (dg w (o+6))) && table 30191843 (cellOf (dg w (o+7)) (dg w (o+8))) &&
  !table 30191843 (cellOf (dg w (o+10)) (dg w (o+11))) && table 30191843 (cellOf (dg w (o+12)) (dg w (o+13))) &&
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
def k2fam (r c : List M) (E : List Nat) : Bool :=
  E.all (fun w => !(dg w 0 == 0) || zwValid r c w) &&
  (List.range 8).all fun i => (List.range 8).all fun j => (i == j || E.any (zwAvoid i j)) ||
    (E.any (rankE r c i j) || E.any (tlE r c i j))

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
[[[2642494600,4413658832,2235675280,2334728480],
 [2235675280,4413658832,342405144],
 [1416146968,2334728480,2372448792,2368352792],
 [2369893008,4552067280,1416146968],
 [2235675280,4413658832,342405144],
 [2776712328,2252714784,4805789832,2776744592,2334728480,345,233],
 [2776712328,1416146968,3343230752],
 [2776712328,1416146968,2386932512],
 [2776712328,2252714784,3477448480,4805789832,5632990742553469031985980250,5632990742553469031985980138],
 [2776712328,2252452496,342405144],
 [2776712328,2252452496,342405144],
 [2776712328,2252452496,342405144],
 [2776712328,2386670224,3477186256,4805789832,345,233],
 [2776712328,2386670224,1416146968],
 [2617775104,1161932944,4413662928],
 [1448227328,1703002832,2405467352],
 [2617775104,2657780800,255959248],
 [1431192064,2405467352,2334728480],
 [4805797440,2625717384,2405467352],
 [1431192064,2651325504,4416710352],
 [2617775104,4669474880,255959248],
 [1448227328,2768766016,3477186256],
 [621286912,374485568,3479209240],
 [3574076416,3612214336,239186064],
 [503846400,357450304,3479209176],
 [2651329536,357450304,4416710352],
 [2768770048,3612214336,375959576],
 [2768770048,374485568,3342968528],
 [3578676224,2405467416,2334728480],
 [2625717384,4413626064,2755768976,2334728480],
 [3574076416,2759935112,1195483344],
 [3578676224,2405467416,2334728480],
 [2625717384,4413626064,608284816,2334728480],
 [369628672,3578676288,2405467352],
 [3607630848,3578676288,2334728480],
 [369628672,3578676288,2334728480],
 [3578676288,2405467352,2334728480],
 [3578676288,2334728480,2625717384,608284816,1698799824,281,225],
 [369628672,2371912920,2334728480],
 [386405888,2334728480,4664592448,253960480],
 [369628672,2334728480,4681369664,1191649568],
 [4413626064,2334728480,3446195224,2405467416],
 [3557299200,4669474880,255963280],
 [3825734656,2776712328,2403447440],
 [2768770048,2674525248,375959576],
 [3842511872,510797376,2269229712],
 [503846400,2776712328,341885144],
 [520623616,4799473216,2776712328]],
[[2634810504,4413658832,1397039392],
 [338175488,2235642512,4413658832],
 [338175488,2372973080,1397039392],
 [338175488,2369860240,4552067280],
 [338175488,2235642512,4413658832],
 [3842770056,1397039392,4799072392,4805789832],
 [338175488,2776745096,2389750296],
 [338175488,2776745096,2389750296],
 [3842770056,1397039392,4799072392,4805789832],
 [338175488,2776745096,2252419728],
 [338175488,2776745096,2252419728],
 [338175488,2776745096,2252419728],
 [3842770056,2386637456,2776745096,2651591816,3477153488],
 [338175488,2776745096,2386637456],
 [2617775104,1161900176,4413662928],
 [1448227328,3844613696,2405730520],
 [2617775104,2657780800,255926480],
 [1431192064,4800915008,2405730520],
 [3844613696,2625750152,2405730520],
 [1431192064,2651325504,4416677584],
 [2617775104,4669474880,255926480],
 [1448227328,2768766016,3477153488],
 [621286912,374485568,3479472408],
 [3574076416,3612214336,239153296],
 [503846400,357450304,3479472344],
 [2651329536,357450304,4416677584],
 [2768770048,3612214336,376484376],
 [2768770048,374485568,3342935760],
 [3578676224,4666697280,2405730584],
 [4666697280,2625750152,4413626064],
 [3574076416,2759967880,1195450576],
 [3578676224,4666697280,2405730584],
 [4666697280,2625750152,4413626064],
 [369628672,3578676288,2405730520],
 [3607630848,3578676288,1397039392],
 [369628672,3578676288,1397039392],
 [3578676288,2405730520,1397039392],
 [3578676288,1397039392,2625750152,608252048,1698767056,1319322381750950868885555474,1319322381750950868885555362],
 [369628672,2372176088,1397039392],
 [386405888,1397039392,4664592448,253960480],
 [369628672,1397039392,4681369664,1191649568],
 [371729920,4413626064,1397039392],
 [3557299200,4669474880,255930512],
 [3825734656,2776745096,2403414672],
 [2768770048,2674525248,376484376],
 [3842511872,510797376,2269196944],
 [503846400,2776745096,342147800],
 [520623616,4799473216,2776745096]],
[[2642527368,4413658832,2636908680,1397039392],
 [338437696,2235642512,4413658832],
 [338437696,2372973080,1397039392],
 [338437696,2369860240,4552067280],
 [338437696,2235642512,4413658832],
 [2776745096,4801169544,2776711824,1397039392],
 [338437696,2776745096,2389750296],
 [472655424,2776745096,2389750296],
 [2776745096,4801169544,3477415712],
 [338437696,2776745096,2252419728],
 [472655424,2776745096,2252419728],
 [338437696,2776745096,2252419728],
 [2776745096,4801169544,3477153488],
 [338437696,2776745096,2386637456],
 [371992128,205598864,3479472344],
 [1448227328,3844875840,2405730520],
 [3612218368,2657780800,1397039392],
 [1431192064,4801177152,2405730520],
 [3844875840,2625750152,2405730520],
 [1431192064,2653685824,4416677584],
 [3612218368,2771126336,1397039392],
 [1448227328,2771126336,3477153488],
 [4805797376,1549910152,3479472408],
 [2657784832,3612214336,1397039392],
 [4805797376,1549906056,3479472344],
 [357450304,504370696,4416677584],
 [4671575552,3612214336,1397039392],
 [374485568,621811208,3342935760],
 [3578676224,4666959424,2405730584],
 [4666959424,1549910152,4413626064],
 [3578676224,4683736640,2388953368],
 [3578676224,4666959424,2405730584],
 [4666959424,476164232,4413626064],
 [3578676288,2405730520,371302680],
 [3578676288,255926480,3576432704,610381960],
 [3578676288,371302680,608252048,1698767056],
 [3578676288,2405730520,1397039392],
 [3578676288,1397039392,476164232,608252048,1698767056,233792056121644142217775378,233792056121644142217775266],
 [3609994816,1549906056,2372176088],
 [4666951744,476164232,256188704],
 [4683728960,476164232,239411488],
 [371992128,476164232,4413626064],
 [2674529280,4666959424,1700905096],
 [4805764608,3844868160,2403414672],
 [4671575552,2674525248,1397039392],
 [3828098624,627163272,2269196944],
 [4805764608,4817946688,2776745096],
 [606873152,526495880,2239840912]],
[[2634810504,4413658832,3238791304,2640349320],
 [338175488,2640349320,4413658832],
 [338175488,487331464,338731032,3238791304,2368352792,257,33],
 [338175488,2369860240,4552067280],
 [338175488,2640349320,4413658832],
 [3842770056,4804610184,2255074080,3238791304,3848308872],
 [338175488,2774567048,504108680,2385130008],
 [338175488,510826120,3238791304,338731032],
 [3842770056,4804610184,2255074080,3238791304,3848308872],
 [338175488,2657126536,3342935760],
 [338175488,4799501960,3342935760],
 [338175488,2657126536,4413626064],
 [3842770056,4804610184,3477153488],
 [338175488,2774567048,2386637456],
 [2617775104,1161900176,4413662928],
 [1448227328,3844613696,3238791304,3846252240],
 [2617775104,2657780800,255926480],
 [1431192064,4800915008,3238791304,1449505560],
 [3844613696,2755736208,1449505560],
 [1431192064,2651325504,4416677584],
 [2617775104,4669474880,255926480],
 [1448227328,2768766016,3477153488],
 [621286912,374485568,3238791304,4413626064],
 [3574076416,3612214336,239153296],
 [503846400,357450304,3238791304,375763736],
 [2651329536,357450304,4416677584],
 [2768770048,3612214336,372285464],
 [2768770048,374485568,3342935760],
 [3578676224,4666697280,3238791304,608252048,625025232],
 [4666697280,2755736208,4413626064],
 [3574076416,608252048,3611755800],
 [3578676224,4666697280,3238791304,608252048,625025232],
 [4666697280,608252048,4413626064],
 [369628672,3578676288,3238791304,238067736],
 [3607630848,3578676288,3238791304,255926480],
 [369628672,3578676288,3238791304,238067736],
 [3578676288,3238791304,1681993872,1698767056],
 [3578676288,3238791304,608252048,1698767056],
 [369628672,3448095960,3609732672,238067736],
 [386405888,4664592448,254844952,3238791304,253960480,449,57],
 [369628672,4681369664,238067736,3238791304,1191649568,385,49],
 [371729920,4413626064,3238791304,372285464],
 [3557299200,4669474880,255930512],
 [3825734656,3848308872,2403414672],
 [2768770048,2674525248,372285464],
 [3842511872,510797376,2673903752],
 [503846400,3848308872,342213336],
 [520623616,4799473216,2774567048]],
[[3238791304,2235642512,4413658832],
 [338699776,2640349320,4413658832],
 [338699776,4687169752,3544265504],
 [338699776,2369860240,4552067280],
 [338699776,2640349320,4413658832],
 [3238791304,4805789832,3544265504],
 [338699776,2774567048,3544265504],
 [338699776,510826120,4687169752],
 [3238791304,4805789832,3544265504],
 [338699776,2657126536,3342935760],
 [338699776,4799501960,3342935760],
 [338699776,2657126536,4413626064],
 [3238791304,4805789832,3477153488],
 [338699776,2774567048,2386637456],
 [470816256,1161900176,4413662928],
 [1448227328,3844875840,2405468376],
 [3612218368,2657780800,3238791304],
 [1431192064,4801177152,2405468376],
 [3844875840,2755736208,2405468376],
 [1431192064,2651588672,4416677584],
 [3612218368,2769029184,1178673440],
 [1448227328,2769029184,3477153488],
 [621811200,374485568,3479210264],
 [2657784832,3612214336,3238791304],
 [504370688,357450304,3479210200],
 [504370688,357450304,4416677584],
 [3843036672,3612214336,372285464],
 [621811200,374485568,3342935760],
 [3578676224,4666959424,2405468440],
 [4666959424,1549844616,4413626064],
 [3578676224,4683736640,2388691224],
 [3578676224,4666959424,2405468440],
 [4666959424,476098696,4413626064],
 [370152960,3578676288,2405468376],
 [386930176,3578676288,3544265504],
 [370152960,3578676288,3544265504],
 [3578676288,3238791304,3544265504],
 [3578676288,3238791304,3544265504],
 [370152960,1549840520,3448095960],
 [386930176,476098696,1178673440],
 [370152960,476098696,1195450656],
 [372254208,476098696,4413626064],
 [2674529280,4666959424,1700839560],
 [605033984,1700839560,2403414672],
 [3843036672,2674525248,372285464],
 [621811200,510797376,2673903752],
 [504370688,1600172168,342213336],
 [521147904,4799473216,2774567048]],
[[3272344712,2240623248,4413658832],
 [338175488,2640413832,4413658832],
 [338175488,2372973080,3343197984],
 [338175488,2374840976,4552067280],
 [338175488,2640413832,4413658832],
 [3272344712,4805789832,2777498256,2256876320],
 [338175488,2774631560,2389750296],
 [338175488,2774631560,2389750296],
 [3272344712,4805789832,3477415712],
 [338175488,2657191048,2777498256],
 [338175488,2657191048,2777498256],
 [338175488,2657191048,2374845072],
 [3272344712,4805789832,3477415648],
 [338175488,2774631560,2391618192],
 [2617775104,1166881424,4413662928],
 [1448227328,3844613696,2405730520],
 [2617775104,2657780800,388603928],
 [1431192064,4800915008,2405730520],
 [3844613696,2623653000,2405730520],
 [1431192064,2651325504,3479472344],
 [2617775104,4669474880,388603928],
 [1448227328,2768766016,4553214168],
 [621286912,374485568,3479799064],
 [3574076416,3612214336,244134544],
 [503846400,357450304,3479472344],
 [2651329536,357450304,3479472344],
 [2768770048,3612214336,371826712],
 [2768770048,374485568,3613690072],
 [3578676224,4666697280,2406057240],
 [4666697280,2623653000,4413626064],
 [3574076416,2757870728,3611755800],
 [3578676224,4666697280,2406057240],
 [4666697280,2623653000,4413626064],
 [369628672,3578676288,2405730520],
 [3607630848,3578676288,2255062304],
 [369628672,3578676288,2271839520],
 [3578676288,3272344712,2405730520],
 [3578676288,3272344712,613233296,2271839520,83885180619206505932142362,83885180619206505932142306],
 [369628672,2372176088,1193910560],
 [386405888,1177133344,256190240,4664592448,3272344712],
 [369628672,1193910560,239413024,4681369664,3272344712],
 [371729920,4413626064,3272344712,371826712],
 [3557299200,4669474880,260911760],
 [3825734656,3848373384,2408395408],
 [2768770048,2674525248,371826712],
 [3842511872,510797376,2673968264],
 [503846400,3848373384,342147800],
 [520623616,4799473216,2774631560]],
[[3272344712,4737512080,4413658832],
 [338175488,2640413832,4737512080],
 [338175488,4737512080,2254537888],
 [338175488,4737512080,4552067280],
 [338175488,2640413832,4737512080],
 [3272344712,4805789832,4737512080],
 [338175488,2774631560,4737512080],
 [338175488,2774631560,4737512080],
 [3272344712,4805789832,4737512080],
 [338175488,2657191048,4737512080],
 [338175488,2657191048,4737512080],
 [338175488,2657191048,4737512080],
 [3272344712,4805789832,4737512080],
 [338175488,2774631560,4737512080],
 [2617775104,1161867408,4413662928],
 [1448227328,3844613696,4737512080],
 [2617775104,2657780800,4737512080],
 [1431192064,4800915008,4737512080],
 [3844613696,2623653000,4737512080],
 [1431192064,2651325504,4737512080],
 [2617775104,4669474880,4737512080],
 [1448227328,2768766016,4737512080],
 [623384064,374485568,4737512080],
 [3574076416,3612214336,239120528],
 [505943552,357450304,4737512080],
 [2651329536,357450304,4737512080],
 [2768770048,3612214336,4737512080],
 [2768770048,374485568,4737512080],
 [3578676224,4666697280,4737512080],
 [4666697280,1552007304,4737512080],
 [3574076416,612479112,4737512080],
 [3578676224,4666697280,4737512080],
 [4666697280,478261384,4737512080],
 [371725824,3578676288,4737512080],
 [3607630848,3578676288,4737512080],
 [371725824,3578676288,4737512080],
 [3578676288,3272344712,4737512080],
 [3578676288,3272344712,4737512080],
 [371725824,1552003208,4737512080],
 [388503040,478261384,4737512080],
 [371725824,478261384,4737512080],
 [371729920,478261384,4737512080],
 [3557299200,4669474880,528593032],
 [3825734656,1703002248,4737512080],
 [2768770048,2674525248,4737512080],
 [3842511872,510797376,2673968264],
 [505943552,1602334856,4737512080],
 [522720768,4799473216,2774631560]],
[[4413658832,4619022872,3345254608,3463037976,3479799064,473,249],
 [4413658832,4619022872,340832792,344568344],
 [2791606480,1418310168,2370875928,2374611480,2368352792],
 [2791606480,1418310168,4553214160,4552067280],
 [4413658832,4619022872,340832792,344568344],
 [4805789832,4619022872,3311700176,2240135904,2256909088,523545312598169276759259482,523545312598169276759259370],
 [2774829264,1418310168,2387653144,2391388696,2385130008],
 [510826120,4619022872,1414574616,1418310168],
 [4805789832,4619022872,3311700176,2240135904,2256909088,523545312597854461893124954,523545312597854461893124842],
 [3345254608,344568344,2374615576,2368356888],
 [4799501960,3345254608,344568344],
 [4413626064,4619022872,340832792,344568344],
 [4805789832,4619022872,3311700176,2240135904,2256909088,523545312598168177247631706,523545312598168177247631594],
 [2774829264,1418310168,4553214160,4552034512],
 [2617775104,4413662928,4619022872],
 [1448227328,2405730512,604509696,510830144],
 [2617775104,2657780800,4619022872],
 [1431192064,2271512784,1451864856],
 [4805797440,3339851408,4619022872],
 [1431192064,2651325504,3345254608],
 [2617775104,4669474880,4619022872],
 [1448227328,2768766016,4553214160],
 [621286912,374485568,3345254608],
 [3574076416,3612214336,4619022872],
 [503846400,357450304,3345254608],
 [2651329536,357450304,3345254608],
 [2768770048,3612214336,4619022872],
 [2768770048,374485568,3345254608],
 [3578676224,2271512784,352851456,4619022872,2406057240],
 [4413626064,4619022872,2271512784,3446260760,2406057240,2824693105660220143810941402,2824693105660220143810941178],
 [3574076416,3345254608,2389280024],
 [3578676224,4619022872,352851456,2406057240,5456487427457553886993813850,5456487427457553886993813738],
 [4413626064,4619022872,2271512784,3446260760,2406057240,2824693105658958328317617114,2824693105658958328317616890],
 [369628672,3578676288,2405730512],
 [3607630848,3578676288,4619022872],
 [369628672,3578676288,4619022872],
 [3578676288,2271512784,4619022872,2271577312],
 [3578676288,2271512784,4619022872,2271577312],
 [369628672,2372176080,4681369664,1191649568],
 [386405888,2237958352,4664592448,253960480],
 [369628672,2774829264,4681369664,1191649568],
 [4413626064,4619022872,2271512784,3446260760,2406057240,473,249],
 [3557299200,4669474880,4619022872],
 [3825734656,4822567048,4619022872],
 [2768770048,2674525248,4619022872],
 [3842511872,510797376,4619022872],
 [503846400,4822567048,4619022872],
 [520623616,4799473216,2237958352]],
[[4413658832,4619022872,4416677600,3463037976,473,249],
 [4413658832,342929432,4619022872,344568344],
 [2791606480,1418310168,3342935840],
 [2791606480,1418310168,3477153504],
 [4413658832,342929432,4619022872,344568344],
 [4805789832,4619022872,3311700176,2240135904,2256909088,523545312598169276759259482,523545312598169276759259370],
 [2774829264,1418310168,3342935840],
 [510826120,1416671256,3342935840],
 [4805789832,4619022872,3477153568],
 [3345254608,344568344,2374615576,2368356888],
 [4799501960,3345254608,344568344],
 [4413626064,342929432,4619022872,344568344],
 [4805789832,4619022872,3477153504],
 [2774829264,1418310168,3477153504],
 [2620396544,1166880912,4413662928],
 [1448227328,1701101776,2406057240],
 [2620396544,2657780800,4619022872],
 [1431192064,2271512784,1451864856],
 [4805797440,3339851408,4619022872],
 [1431192064,2653684800,3345254608],
 [2620396544,4669474880,4619022872],
 [1448227328,2771125312,4553214160],
 [621811200,374485568,3345254608],
 [3576697856,3612214336,244134032],
 [504370688,357450304,3345254608],
 [2653950976,357450304,3345254608],
 [2771391488,3612214336,376483864],
 [2771391488,374485568,3345254608],
 [3578676224,2271512784,353375744,478228616],
 [1551974536,4413626064,4619022872],
 [3576697856,612446344,3345254608],
 [3578676224,4619022872,353375744,478228616],
 [478228616,4413626064,4619022872],
 [370152960,3578676288,2405730512],
 [3610252288,3578676288,4619022872],
 [370152960,3578676288,4619022872],
 [3578676288,2271512784,1551970440,4619022872,2271577312],
 [3578676288,2271512784,478228616,4619022872,2271577312],
 [370152960,1551970440,2372176080],
 [386930176,478228616,2237958352],
 [370152960,478228616,2774829264],
 [478228616,4413626064,4619022872],
 [3559920640,4669474880,528560264],
 [3828356096,1702969480,4619022872],
 [2771391488,2674525248,376483864],
 [3845133312,510797376,4619022872],
 [504370688,1602302088,3311700176],
 [521147904,4799473216,2237958352]],
[[3272344712,2239836816,4413658832],
 [338175488,2640413832,4413658832],
 [338175488,2372973080,1397039392],
 [338175488,2374054544,4552067280],
 [338175488,2640413832,4413658832],
 [3272344712,4805789832,2776711824,2256876320],
 [338175488,2774631560,2389750296],
 [338175488,2774631560,2389750296],
 [3272344712,4805789832,3477415712],
 [338175488,2657191048,2776711824],
 [338175488,2657191048,2776711824],
 [338175488,2657191048,2374058640],
 [3272344712,4805789832,3477153488],
 [338175488,2774631560,2390831760],
 [2617775104,1161900176,4413662928],
 [1448227328,3844613696,2405532888],
 [2617775104,2657780800,255926480],
 [1431192064,4800915008,2405532888],
 [3844613696,2623653000,2405730520],
 [1431192064,2651325504,4416677584],
 [2617775104,4669474880,255926480],
 [1448227328,2768766016,3477153488],
 [621286912,374485568,3479274776],
 [3574076416,3612214336,239153296],
 [503846400,357450304,3479274712],
 [2651329536,357450304,4416677584],
 [2768770048,3612214336,371826712],
 [2768770048,374485568,3342935760],
 [3578676224,4666697280,2405532952],
 [4666697280,1549910152,4413626064],
 [3574076416,610381960,1195450576],
 [3578676224,4666697280,2405532952],
 [4666697280,476164232,4413626064],
 [369628672,3578676288,2405532888],
 [3607630848,3578676288,1397039392],
 [369628672,3578676288,1397039392],
 [3578676288,3272344712,2405730520],
 [3578676288,3272344712,608252048,1698767056],
 [369628672,1549906056,2372176088],
 [386405888,476164232,1178935584],
 [369628672,476164232,1195712800],
 [371729920,476164232,4413626064],
 [3557299200,4669474880,526495880],
 [3825734656,1700905096,2407608976],
 [2768770048,2674525248,371826712],
 [3842511872,510797376,2673968264],
 [503846400,1600237704,2374058640],
 [520623616,4799473216,2774631560]],
[[4413658832,4619022872,4416677584,3463037976,214102959582225413367150042,214102959582225413367149818],
 [4413658832,342470680,3342935760,4619022872,340832792],
 [2791606480,1416212504,2370875928,2374611480,2368352792],
 [3477153488,2791606480,1416212504],
 [4413658832,342470680,3342935760,4619022872,340832792],
 [4805789832,4619022872,3311700176,2240135904,2256909088,523545312598457838297949018,523545312598457838297948906],
 [2774829264,1416212504,2387653144,2391388696,2385130008],
 [510826120,1416212504,2372176080,2387653144],
 [4805789832,4619022872,3311700176,2240135904,2256909088,523545312598457838297949018,523545312598457838297948906],
 [3342935760,342470680,3345254608,4619022872,340832792],
 [4799501960,3342935760,342470680],
 [4413626064,342470680,3342935760,4619022872,340832792],
 [4805789832,3477153488,4619022872],
 [3477153488,2774829264,1416212504],
 [2617775104,1161900176,4413662928],
 [1448227328,3846252240,2405730512],
 [2617775104,2657780800,253829328],
 [1431192064,2271512784,1449242904],
 [4805797440,3339851408,4619022872],
 [1431192064,2651325504,4416677584],
 [2617775104,4669474880,253829328],
 [1448227328,2768766016,3477153488],
 [621286912,374485568,3345254608],
 [3574076416,3612214336,239153296],
 [503846400,357450304,3345254608],
 [2651329536,357450304,4416677584],
 [2768770048,3612214336,376025112],
 [2768770048,374485568,3342935760],
 [3578676224,2271512784,352851456,474034312],
 [4413626064,4619022872,3846252240,2271512784,2405532952],
 [3574076416,608252040,3345254608],
 [3578676224,4619022872,352851456,474034312],
 [474034312,4413626064,4619022872],
 [369628672,3578676288,2405730512],
 [3607630848,3578676288,4619022872],
 [369628672,3578676288,4619022872],
 [3578676288,2271512784,1547776136,1696669904],
 [3578676288,2271512784,474034312,1696669904],
 [369628672,1547776136,2372176080],
 [386405888,474034312,2237958352],
 [369628672,474034312,2774829264],
 [474034312,4413626064,4619022872],
 [3557299200,4669474880,524365960],
 [3825734656,4822567048,4619022872],
 [2768770048,2674525248,376025112],
 [3842511872,510797376,4619022872],
 [503846400,1598107784,3311700176],
 [520623616,4799473216,2237958352]],
[[2634810504,4413658832,3238791304,2640349320],
 [338175488,2640349320,4413658832],
 [338175488,2372514328,3238791304,338731032],
 [338175488,2370646672,4552067280],
 [338175488,2640349320,4413658832],
 [3842770056,4804610184,2255074080,3238791304,3848308872],
 [338175488,2774567048,2389291544],
 [338175488,510826120,3238791304,338731032],
 [3842770056,4804610184,2255074080,3238791304,3848308872],
 [338175488,2657126536,3343197904],
 [338175488,4799501960,3343197904],
 [338175488,2657126536,4413626064],
 [3842770056,4804610184,3477415632],
 [338175488,2774567048,2387423888],
 [2617775104,1162687120,4413662928],
 [1448227328,3844613696,2405795032],
 [2617775104,2657780800,256190160],
 [1431192064,4800915008,2405795032],
 [3844613696,2756522640,2405795032],
 [1431192064,2651325504,4416939728],
 [2617775104,4669474880,256190160],
 [1448227328,2768766016,3477415632],
 [621286912,374485568,3479536920],
 [3574076416,3612214336,239940240],
 [503846400,357450304,3479536856],
 [2651329536,357450304,4416939728],
 [2768770048,3612214336,372285464],
 [2768770048,374485568,3343197904],
 [3578676224,4666697280,2405795096],
 [4666697280,2756522640,4413626064],
 [3574076416,609038992,2389017880],
 [3578676224,4666697280,2405795096],
 [4666697280,609038992,4413626064],
 [369628672,3578676288,2405795032],
 [3607630848,3578676288,2255062304],
 [369628672,3578676288,2271839520],
 [3578676288,3238791304,2405795032],
 [3578676288,3238791304,2271839520],
 [369628672,2372240600,3609732672,238067736],
 [386405888,4664592448,254844952,3238791304,253960480,1244670308517582538991018946,1244670308517582538991018554],
 [369628672,4681369664,238067736,3238791304,1191649568,1244972539972486196284695426,1244972539972486196284695090],
 [371729920,4413626064,3238791304,372285464],
 [3557299200,4669474880,256717456],
 [3825734656,3848308872,2404201104],
 [2768770048,2674525248,372285464],
 [3842511872,510797376,2673903752],
 [503846400,3848308872,342213336],
 [520623616,4799473216,2774567048]],
[[2636907656,4413658832,3544265504],
 [338699776,2640349320,4413658832],
 [338699776,2372514328,4687169752],
 [338699776,2370646672,4552067280],
 [338699776,2640349320,4413658832],
 [3844867208,4804610184,3544265504],
 [338699776,2774567048,2389291544],
 [338699776,510826120,4687169752],
 [3844867208,4804610184,3544265504],
 [338699776,2657126536,3343197904],
 [338699776,4799501960,3343197904],
 [338699776,2657126536,4413626064],
 [3844867208,4804610184,3477415632],
 [338699776,2774567048,2387423888],
 [2620396544,1166880912,4413662928],
 [1448227328,3844875840,2405795032],
 [2620396544,2657780800,260382928],
 [1431192064,4801177152,2405795032],
 [3844875840,2756522640,2405795032],
 [1431192064,2653684800,4416939728],
 [2620396544,4669474880,260382928],
 [1448227328,2771125312,3477415632],
 [621811200,374485568,3479536920],
 [3576697856,3612214336,244134032],
 [504370688,357450304,3479536856],
 [2653950976,357450304,4416939728],
 [2771391488,3612214336,372285464],
 [2771391488,374485568,3343197904],
 [3578676224,4666959424,2405795096],
 [4666959424,1549844616,4413626064],
 [3576697856,610316424,1199907024],
 [3578676224,4666959424,2405795096],
 [4666959424,476098696,4413626064],
 [370152960,3578676288,2405795032],
 [3610252288,3578676288,3544265504],
 [370152960,3578676288,3544265504],
 [3578676288,3238791304,2405795032],
 [3578676288,3238791304,3544265504],
 [370152960,1549840520,2372240600],
 [386930176,476098696,1182867744],
 [370152960,476098696,1199644960],
 [372254208,476098696,4413626064],
 [3559920640,4669474880,526430344],
 [3828356096,1700839560,2404201104],
 [2771391488,2674525248,372285464],
 [3845133312,510797376,2673903752],
 [504370688,1600172168,342213336],
 [521147904,4799473216,2774567048]],
[[2634810504,4413658832,4616921112],
 [338175488,2640349320,4413658832],
 [338175488,2254473360,2372514328],
 [338175488,2370646672,2254473360],
 [338175488,2640349320,4413658832],
 [3842770056,4804610184,3276616352],
 [338175488,2774567048,2389291544],
 [338175488,510826120,4616921112],
 [3842770056,4804610184,3276616352],
 [338175488,2657126536,3343197904],
 [338175488,4799501960,3343197904],
 [338175488,2657126536,4413626064],
 [3842770056,4804610184,3477415632],
 [338175488,2774567048,2387423888],
 [2617775104,1161867408,642066128],
 [1448227328,3844613696,2271250576],
 [2617775104,2657780800,253796560],
 [1431192064,4800915008,2271250576],
 [3844613696,2756522640,2271250576],
 [1431192064,2651325504,4416939728],
 [2617775104,4669474880,253796560],
 [1448227328,2768766016,3477415632],
 [623384064,374485568,3479210128],
 [3574076416,3612214336,239120528],
 [505943552,357450304,3479210128],
 [2651329536,357450304,4416939728],
 [2768770048,3612214336,4616921112],
 [2768770048,374485568,3343197904],
 [3578676224,4666697280,2271250576],
 [4666697280,2756522640,2271250576],
 [3574076416,608219272,4416939728],
 [3578676224,4666697280,2271250576],
 [4666697280,474001544,4413626064],
 [371725824,3578676288,2271250576],
 [3607630848,3578676288,2254473360],
 [371725824,3578676288,2271250576],
 [3578676288,3238791304,2405795032],
 [3578676288,3238791304,3276616352],
 [371725824,1547743368,1468375256],
 [388503040,474001544,3276616352],
 [371725824,474001544,3276616352],
 [371729920,474001544,4413626064],
 [3557299200,4669474880,524333192],
 [3825734656,3848308872,2404201104],
 [2768770048,2674525248,4616921112],
 [3842511872,510797376,2673903752],
 [505943552,1598075016,1418043608],
 [522720768,4799473216,2774567048]],
[[1380984320,1546690568,2237772432],
 [1380984320,472948744,2237772432],
 [1380984320,472948808,489494152,2248935568],
 [1380984320,472948808,2371990160],
 [1380984320,472948744,2237772432],
 [1380984320,1546690568,4805789832],
 [1380984320,607166472,2237776528],
 [1380984320,607166472,510826120],
 [1380984320,1546690568,4805789832],
 [1380984320,472948744,2254549648],
 [1380984320,472948744,4799501960],
 [1380984320,472948744,2254549648],
 [1380984320,1546690568,4805789832],
 [1380984320,607166472,2388767376],
 [2617840640,374351360,2641396808],
 [1448227328,1380984320,3849372744],
 [2617840640,391128576,2657780800],
 [1431192064,1380984320,2334695704],
 [1380984320,4805797440,2623587464],
 [1431192064,1380984320,2658174024],
 [2617840640,391128576,4669474880],
 [1448227328,1380984320,2775614536],
 [3850978304,4803536384,2758853704],
 [3574141952,2651854848,3612214336],
 [3850978304,4803536384,2624635976],
 [2651395072,357574144,2624619592],
 [2768835584,374351360,3612214336],
 [2768835584,374351360,2758837320],
 [2626241536,357574144,2334695704],
 [1380984320,2758853704,4413626064],
 [3574141952,4686095936,2624635912],
 [2626241536,357574144,2334695704],
 [2626241536,4669318720,4413626064],
 [2760459264,374351360,1698799824],
 [3607696384,3578676288,2248935568],
 [2626241536,374351360,1698799824],
 [1380984320,3578676288,2334695704],
 [2626241536,2265712784,1698799824],
 [371791360,3612354112,2334695704],
 [388568576,4665116736,2334695704],
 [371791360,4681893952,2334695704],
 [1380984320,4413626064,371761176],
 [3557364736,2668632064,4669474880],
 [3825800192,4803536384,3849356360],
 [2768835584,374351360,2674525248],
 [3842577408,374351360,3832579144],
 [506009088,3830457856,4818241608],
 [522786304,340796928,4801464392]],
[[3545248256,476622856,639702736],
 [3545248256,476622856,639702736],
 [3545248256,474816584,4682975448],
 [3545248256,474816584,4552067280],
 [3545248256,476622856,237049488],
 [3545248256,476622856,4805789832],
 [3545248256,1684582408,506271368],
 [3545248256,1684582408,3844937352],
 [3545248256,476622856,4805789832],
 [3545248256,476622856,623711880],
 [3545248256,476622856,623711880],
 [3545248256,476622856,623711880],
 [3545248256,476622856,4805789832],
 [3545248256,1684582408,506271368],
 [3545248256,476622856,1565339720],
 [3545248256,1448227328,2590552136],
 [3545248256,3612218368,2657780800],
 [3545248256,1431192064,2590552136],
 [3545248256,4805797440,2590552136],
 [3545248256,1431192064,2590552136],
 [3545248256,3612218368,4669474880],
 [3545248256,1448227328,2590552136],
 [3545248256,4805797376,2590552136],
 [3545248256,2657784832,3612214336],
 [3545248256,4805797376,2590552136],
 [3545248256,357450304,510177288],
 [3545248256,4671575552,3612214336],
 [3545248256,374485568,627621896],
 [3545248256,3578676224,2590552136],
 [3545248256,2590552136,4413626064],
 [3545248256,3578676224,2590552136],
 [3545248256,3578676224,2590552136],
 [3545248256,476622856,4414576272],
 [3545248256,3578676288,2590552136],
 [3545248256,3578676288,2590552136],
 [3545248256,3578676288,2590552136],
 [3545248256,3578676288,2590552136],
 [3545248256,3578676288,2590552136],
 [3545248256,1684582408,3307280016],
 [3545248256,476622856,1178673440],
 [3545248256,476622856,239149344],
 [3545248256,476622856,4414576272],
 [3545248256,2674529280,4669474880],
 [3545248256,4805764608,2590552136],
 [3545248256,4671575552,2674525248],
 [3545248256,510797376,627621896],
 [3545248256,4805764608,2590552136],
 [3545248256,4799473216,526954504]],
[[1546461256,2237772432,4413658832],
 [340534848,4738565192,2237772432],
 [340534848,4738565192,488707720,4549282072],
 [340534848,4738565192,2371990160],
 [340534848,4738565192,2237772432],
 [1546461256,4805789832,4738565192,2774647440,2254811936],
 [340534848,4738565192,2237776528],
 [474752576,4738565192,510826120],
 [1680678984,4805789832,4549285912],
 [340534848,4738565192,2254549648],
 [474752576,4738565192,4799501960],
 [340534848,4738565192,2254549648],
 [1546461256,4805789832,3473445912],
 [340534848,4738565192,2388767376],
 [2617807872,374089280,1161932944],
 [1448227328,3848848448,3339458192],
 [2617807872,2657780800,255959248],
 [1431192064,4803274304,4738565192],
 [3848848448,4803274304,2625717384],
 [1431192064,2651358272,2334728480],
 [2617807872,4669474880,255959248],
 [1448227328,2768798784,2334728480],
 [3848848384,374485568,4547417744],
 [3574109184,3612214336,239186064],
 [3848848384,2626503752,3473675920],
 [2651362304,357450304,2334728480],
 [2768802816,3612214336,239182104],
 [2768802816,374485568,2334728480],
 [2624111616,4669056576,625058000],
 [2758329408,4669056576,4413626064],
 [3574109184,4685833792,2626503752],
 [2624111616,4669056576,625058000],
 [2624111616,4669056576,4413626064],
 [2758329344,3578537536,373399832],
 [3607663616,3578676288,2334728480],
 [2624111616,1698799824,4738565192,2626503752],
 [2624111680,3578537536,3341620896],
 [2624111616,1698799824,4738565192,2626503752],
 [4666726400,3612091968,3314369696],
 [4683503616,3314369696,1178968352],
 [4666726400,3314369696,1195745568],
 [374089280,4738565192,4413626064],
 [3557331968,4669056576,2777498696],
 [3825767424,4669056576,2777498696],
 [2768802816,2674525248,239182104],
 [3842544640,3830195776,506273864],
 [4805764608,4817717312,2776712328],
 [4817721344,608970304,4801242696]],
[[340537920,639702736,4412675792,1546461256,4413658832],
 [340537920,639702736,4412675792,472719432,4413658832],
 [1414279744,488707720,472719432,1107564240,2368352792,273,161],
 [1414279744,488707720,4552067280],
 [340537920,237049488,4412675792,4414576336,4413658832],
 [340537920,4805789832,1546461256,1107564240],
 [1414279744,505484936,472719432,1107564240,2385130008,2690504629057934787068605714,2690504629057934787068605602],
 [1548497472,3844150920,4533032984],
 [340537920,4805789832,4549810200],
 [340537920,622925448,3340838608,621024976,2368356888],
 [474755648,622925448,2388767512],
 [340537920,622925448,4412675792,606937160,4413626064],
 [340537920,4805789832,253826768],
 [1414279744,505484936,4552034512],
 [2617807872,1565274688,639705296],
 [1448227328,3844941384,3473151696],
 [2617807872,1582051904,1697456200],
 [1431192064,1582051904,3340834448],
 [1582051904,3844941384,3339851408],
 [1431192064,1582051904,3340834512],
 [2617807872,1447834176,253829328],
 [1448227328,2768798784,1107564240],
 [4805797376,2756457024,4548794000],
 [3574109184,1548497472,239153296],
 [4805797376,1548497472,3475052176],
 [2651362304,1548497472,622928080],
 [2768802816,1548497472,1193353424],
 [2768802816,2756457024,4414576336],
 [3578676224,4414576272,608973376,621024976],
 [2756457024,4414576272,3582051544],
 [3574109184,474755648,4397799056],
 [3578676224,4414576272,474755648,621024976],
 [474755648,4414576272,621024976,474820680,4413626064],
 [1548497472,3340834448,3582051544],
 [3607663616,474755648,1159798992],
 [474755648,1696669904,3578676288,474820680,1107564240,504766154880689479182811410,504766154880689479182811298],
 [1548497472,3340834448,3582051544],
 [474755648,1696669904,3578676288,474820680,1107564240,273,161],
 [4666726400,1548497472,3307280016],
 [4683503616,608973376,3313878240],
 [4666726400,474755648,4683499584,1191649568],
 [474755648,4414576272,621024976,474820680,4413626064],
 [3557331968,1447834176,524365960],
 [3825767424,374092352,4817229448],
 [2768802816,1598829120,1680678984],
 [3842544640,508310080,3828164168],
 [4805764608,1598829120,3844150920],
 [4817721344,1582051904,606937160]],
[[3545248256,4602241032,4413658832],
 [3545248256,4602241032,4413658832],
 [3545248256,4602241032,2368352792],
 [3545248256,4602241032,4552067280],
 [3545248256,4602241032,4413658832],
 [3545248256,4602241032,4805789832],
 [3545248256,4602241032,2385130008],
 [3545248256,4602241032,510826120],
 [3545248256,4602241032,4805789832],
 [3545248256,4602241032,2368356888],
 [3545248256,4602241032,4799501960],
 [3545248256,4602241032,4413626064],
 [3545248256,4602241032,4805789832],
 [3545248256,4602241032,4552034512],
 [3545248256,4602241032,1158033552],
 [3545248256,1448227328,4602241032],
 [3545248256,3612218368,2657780800],
 [3545248256,1431192064,4602241032],
 [3545248256,4805797440,4602241032],
 [3545248256,1431192064,4602241032],
 [3545248256,3612218368,4669474880],
 [3545248256,1448227328,4602241032],
 [3545248256,4805797376,4602241032],
 [3545248256,2657784832,3612214336],
 [3545248256,4805797376,4602241032],
 [3545248256,357450304,4602241032],
 [3545248256,4671575552,3612214336],
 [3545248256,374485568,4602241032],
 [3545248256,3578676224,4602241032],
 [3545248256,4602241032,4413626064],
 [3545248256,3578676224,4602241032],
 [3545248256,3578676224,4602241032],
 [3545248256,4602241032,4413626064],
 [3545248256,3578676288,4602241032],
 [3545248256,3578676288,4602241032],
 [3545248256,3578676288,4602241032],
 [3545248256,3578676288,4602241032],
 [3545248256,3578676288,4602241032],
 [3545248256,4602241032,4685465816],
 [3545248256,4602241032,253960480],
 [3545248256,4602241032,1191649568],
 [3545248256,4602241032,4413626064],
 [3545248256,2674529280,4669474880],
 [3545248256,4805764608,4602241032],
 [3545248256,4671575552,2674525248],
 [3545248256,510797376,4602241032],
 [3545248256,4805764608,4602241032],
 [3545248256,4799473216,4602241032]],
[[475017728,2634876040,4413658832],
 [340800000,2634876040,4413658832],
 [1414541824,489494152,2250279056],
 [1414541824,2634880136,2250279056],
 [340800000,2634876040,2384500880],
 [475017728,3842835592,4800415880],
 [1414541824,2769093768,4616921112],
 [1414541824,2769093768,4800419976],
 [475017728,3842835592,4800415880],
 [340800000,2651653256,3340798160],
 [340800000,2651653256,3844118664],
 [340800000,2651653256,2770376840],
 [475017728,3842835592,4800415880],
 [1414541824,2769093768,2652936328],
 [475017728,371795456,1565569096],
 [2756719104,371795456,2267056272],
 [475017728,3607696384,2657780800],
 [475017728,355018240,1582346312],
 [1380984320,4805797440,3339851408],
 [475017728,355018240,1582346312],
 [475017728,3607696384,4669474880],
 [2756719104,371795456,2771421256],
 [508572160,623449600,3475015824],
 [508572160,3574141952,3612214336],
 [508572160,3844679168,1548791880],
 [508572160,355018240,1548791880],
 [374354432,2768835584,3612214336],
 [374354432,2768835584,2754644040],
 [475017728,355014144,2267056272],
 [1380984320,2267056272,3446260760],
 [475017728,3574141952,2250279056],
 [475017728,355014144,2267056272],
 [475017728,4666762816,2267056272],
 [1682977280,371791360,2267056272],
 [475017728,3607696384,2250279056],
 [475017728,371791360,2267056272],
 [1380984320,3578676288,2267056272],
 [475017728,2267056272,3272410272],
 [1682977280,371791360,2233501840],
 [475017728,388568576,2233501840],
 [475017728,371791360,2233501840],
 [475017728,371795456,2267056272],
 [525349376,3557364736,4669474880],
 [508572160,3825800192,3845163080],
 [374354432,2768835584,2674525248],
 [374354432,3842577408,3828385864],
 [508572160,3827901952,1599123528],
 [525349376,338241024,1582346312]],
[[1517323328,1546657800,4413658832],
 [1517323328,472915976,4413658832],
 [1517323328,472916040,2251032720,2368352792],
 [1517323328,472916040,4552067280],
 [1517323328,472915976,4413658832],
 [1517323328,1546657800,4805789832],
 [1517323328,607133704,2777006800],
 [1517323328,607133704,510826120],
 [1517323328,1546657800,4805789832],
 [1517323328,472915976,2777006800],
 [1517323328,472915976,4799501960],
 [1517323328,472915976,2777006800],
 [1517323328,1546657800,4805789832],
 [1517323328,607133704,2777006800],
 [3597714432,2636973120,2620397576],
 [1448227328,1517323328,3847235144],
 [3612218368,1517323328,2657780800],
 [1431192064,1517323328,4803536456],
 [1517323328,4805797440,3339851408],
 [1431192064,1517323328,2653947976],
 [3612218368,1517323328,4669474880],
 [1448227328,1517323328,2771388488],
 [3849372672,374485568,4602209800],
 [2657784832,1517323328,3612214336],
 [3849372672,2626503744,4803536392],
 [3580937216,2620195904,2653952008],
 [3849372672,2620195904,506470408],
 [3849372672,374485568,4602209800],
 [2624635904,4673316416,2267809936],
 [1517323328,2267809936,1451335960],
 [2624635904,3610051648,2251032720],
 [2624635904,4673316416,2267809936],
 [2624635904,4673316416,2267809936],
 [2758853632,3582805056,2267809936],
 [2624635904,3576497216,2251032720],
 [2624635904,3582805056,2267809936],
 [1517323328,3578676288,2267809936],
 [2624635904,3582805056,2267809936],
 [4665153536,3616351808,2234255504],
 [4681930752,4602209800,1182900512],
 [4665153536,4602209800,1199677728],
 [1517323328,2267809936,377594072],
 [2674529280,1517323328,4669474880],
 [4805764608,1517323328,3845130312],
 [2775630848,3559720000,506470408],
 [2775630848,3828155456,506470408],
 [4805764608,1517323328,4818208840],
 [4816148480,613230144,4803536456]],
[[476623360,4618985480,637867728],
 [342405632,4618985480,637867728],
 [1416147456,4618985480,4412741408],
 [1416147456,4618985480,3473217232],
 [342405632,4618985480,637867728],
 [476623360,4618985480,4805789832],
 [1416147456,4618985480,2776974032],
 [1416147456,4618985480,510826120],
 [476623360,4618985480,4805789832],
 [342405632,4618985480,2776974032],
 [342405632,4618985480,4799501960],
 [342405632,4618985480,2776974032],
 [476623360,4618985480,4805789832],
 [1416147456,4618985480,2776974032],
 [476623360,1565340224,4618985480],
 [2758324736,1582117440,4618985480],
 [476623360,1582117440,4618985480],
 [476623360,1582117440,4618985480],
 [2590552640,4805797440,4618985480],
 [476623360,1582117440,4618985480],
 [476623360,1447899712,4618985480],
 [2758324736,1447899712,4618985480],
 [510177792,2756522560,4618985480],
 [510177792,1548563008,4618985480],
 [510177792,1548563008,4618985480],
 [510177792,1548563008,4618985480],
 [375960064,1548563008,4618985480],
 [375960064,2756522560,4618985480],
 [476623360,4673316416,4618985480],
 [2590552640,4618985480,4413626064],
 [476623360,4690093632,4618985480],
 [476623360,4673316416,4618985480],
 [476623360,4673316416,4618985480],
 [1684582912,3582797376,4618985480],
 [476623360,4618985480,253927632],
 [476623360,4618985480,2590552640,474821184],
 [2590552640,3578676288,4618985480],
 [476623360,4618985480,2590552640,474821184],
 [1684582912,3616351808,4618985480],
 [476623360,4618985480,253960480],
 [476623360,4618985480,1191649568],
 [476623360,378349120,4618985480],
 [526955008,1447899712,4618985480],
 [510177792,1703756352,4618985480],
 [375960064,1598894656,4618985480],
 [375960064,1686979136,4618985480],
 [510177792,1598894656,4618985480],
 [526955008,1582117440,4618985480]],
[[4738565184,1546395720,4413658832],
 [4738565184,472653896,4413658832],
 [4738565184,472653896,488642184,2368352792],
 [4738565184,472653896,4552067280],
 [4738565184,237770384,2235675296],
 [4738565184,1546395720,4805789832],
 [4738565184,472653896,2774909648],
 [4738565184,472653896,510826120],
 [4738565184,1680613448,4805789832],
 [4738565184,472653896,2774909648],
 [4738565184,472653896,4799501960],
 [4738565184,606871624,2774909648],
 [4738565184,1546395720,4805789832],
 [4738565184,472653896,2774909648],
 [2620429312,3599582272,1164030112],
 [1448227328,4738565184,3844875848],
 [2620429312,2657780800,260415696],
 [1431192064,4738565184,4801177160],
 [4738565184,4805797440,471864968],
 [1431192064,2653979712,3473479456],
 [2620429312,3851240512,1579950152],
 [1448227328,2771420224,3339261728],
 [3849372672,374485568,4549514896],
 [3576730624,3612214336,4532737680],
 [3849372672,2626503744,3475773072],
 [2653983744,357450304,3339261728],
 [2771424256,3612214336,243376408],
 [2771424256,374485568,4413003552],
 [2624635904,4673316416,4415297168],
 [4738565184,4415297168,1451335960],
 [3576730624,2626503744,4398519952],
 [2624635904,4673316416,4415297168],
 [2624635904,4673316416,4415297168],
 [2758853632,3582805056,3341555344],
 [3610285056,2626503744,1166385360],
 [2624635904,3582805056,377594136],
 [4738565184,3578676288,3341555344],
 [2624635904,3582805056,1703256272,4738565184,2626503744],
 [4665153536,3616351808,3308000912],
 [4681930752,3314369696,1182900512],
 [4665153536,3314369696,1199677728],
 [4738565184,4415297168,377594072],
 [3559953408,2777498688,1579950152],
 [3828388864,2777498688,1579950152],
 [2771424256,2674525248,243376408],
 [3845166080,3834455616,506208328],
 [4805764608,4738565184,3844085384],
 [4816148480,613230144,4801177160]],
[[4738565184,4413658832,2235675296],
 [4738565184,4413658832,2235675296],
 [4738565184,2368352792,4547184920,3331146912],
 [4738565184,4552067280,2368352792],
 [4738565184,4413658832,2235675296],
 [4738565184,4805789832,2238038736,2252452640],
 [4738565184,2774909648,2385130008],
 [4738565184,510826120,479012416,4681402648],
 [4738565184,4805789832,2238038736,2252452640],
 [4738565184,2774909648,344794688,3613951256],
 [4738565184,4799501960,479012416,3613951256],
 [4738565184,2774909648,344794688,3479733528],
 [4738565184,4805789832,2238038736,2386670240],
 [4738565184,2774909648,2385130008],
 [3597714432,1158033552,3339261728],
 [1448227328,4738565184,1701167312],
 [3612218368,3580920896,1180807328],
 [1431192064,4738565184,1449242904],
 [4738565184,4805797440,3339851408],
 [1431192064,2658174016,3473479456],
 [3612218368,2775614528,1182900512],
 [1448227328,2775614528,3339261728],
 [3849372672,374485568,4547483296],
 [2657784832,2624619584,4690093632],
 [3849372672,2626503744,375501080],
 [3580937216,2626503744,241283232],
 [3849372672,3612214336,243376408],
 [3849372672,374485568,4413003552],
 [2624635904,4673316416,629514448],
 [4738565184,4413626064,1451335960],
 [2624635904,4690093632,226861264],
 [2624635904,4673316416,629514448],
 [2624635904,4673316416,4413626064],
 [2758853632,3582805056,377594136],
 [2624635904,3582805056,260415696],
 [2624635904,3582805056,377594136],
 [4738565184,3578676288,1703256272,2624635968,2626503744],
 [2624635904,3582805056,1703256272,4738565184,2626503744],
 [4665153536,3616351808,1468113112,3314369696],
 [4681930752,3314369696,1182900512],
 [4665153536,3314369696,1199677728],
 [4738565184,4413626064,377594072],
 [2674529280,2775614528,4673316416],
 [4805764608,3849356352,2403447576],
 [2775630848,2674525248,243376408],
 [2775630848,3834455616,377594136],
 [4805764608,4738565184,4822567048],
 [4816148480,613230144,2238038736]],
[[340603456,639637200,2237772448],
 [340603456,639637200,2237772448],
 [1414345280,488642184,3330393248],
 [1414345280,488642184,4552067280],
 [340603456,236983952,2237772448],
 [340603456,4805789832,1546395720,169875152],
 [1414345280,505419400,2237776544],
 [1548563008,3844085384,4530935832],
 [340603456,4805789832,4547713048],
 [340603456,622859912,2254549664],
 [474821184,622859912,2388767512],
 [340603456,622859912,2254549664],
 [340603456,4805789832,253761232],
 [1414345280,505419400,4552034512],
 [2617807872,1565340224,639639760],
 [1448227328,3851232832,3340768912],
 [2617807872,1582117440,1697390664],
 [1431192064,1582117440,3340768912],
 [1582117440,3844875848,3339851408],
 [1431192064,1582117440,3340768976],
 [2617807872,1447899712,253763792],
 [1448227328,2768798784,169875152],
 [4805797376,2756522560,4548728464],
 [3574109184,1548563008,239087760],
 [4805797376,1548563008,3474986640],
 [2651362304,1548563008,622862544],
 [2768802816,1548563008,1193287888],
 [2768802816,2756522560,4414510800],
 [3578676224,4673316416,4414510736],
 [2756522560,4414510736,3582051544],
 [3574109184,474821184,4397733520],
 [3578676224,4673316416,4414510736],
 [474821184,4414510736,1451335960],
 [1548563008,3340768912,1434558680],
 [3607663616,474821184,1159733456],
 [474821184,1696604368,377594136],
 [1548563008,3340768912,1434558680],
 [474821184,1696604368,3276616352,3578676288,474755144],
 [4664629248,1548563008,3307214480],
 [4681406464,609038912,3313616032],
 [4664629248,474821184,3313616032],
 [474821184,4414510736,377594072],
 [3557331968,1447899712,524300424],
 [3825767424,374157888,4817163912],
 [2768802816,1598894656,1680613448],
 [3842544640,508375616,3828098632],
 [4805764608,1598894656,3844085384],
 [4815624192,1582117440,606871624]],
[[4602245632,4618985480,4413658832],
 [4602245632,4618985480,4413658832],
 [4602245632,4618985480,2368352792],
 [4602245632,4618985480,4552067280],
 [4602245632,4618985480,4413658832],
 [4602245632,4618985480,4805789832],
 [4602245632,4618985480,2385130008],
 [4602245632,4618985480,510826120],
 [4602245632,4618985480,4805789832],
 [4602245632,4618985480,2368356888],
 [4602245632,4618985480,4799501960],
 [4602245632,4618985480,4413626064],
 [4602245632,4618985480,4805789832],
 [4602245632,4618985480,4552034512],
 [4602245632,4618985480,1158033552],
 [4602245632,1448227328,4618985480],
 [4602245632,3612218368,2657780800],
 [4602245632,1431192064,4618985480],
 [4602245632,4805797440,4618985480],
 [4602245632,1431192064,4618985480],
 [4602245632,3612218368,4669474880],
 [4602245632,1448227328,4618985480],
 [4602245632,4805797376,4618985480],
 [4602245632,2657784832,3612214336],
 [4602245632,4805797376,4618985480],
 [4602245632,357450304,4618985480],
 [4602245632,4671575552,3612214336],
 [4602245632,374485568,4618985480],
 [4602245632,3578676224,4618985480],
 [4602245632,4618985480,4413626064],
 [4602245632,3578676224,4618985480],
 [4602245632,3578676224,4618985480],
 [4602245632,4618985480,4413626064],
 [4602245632,3578676288,4618985480],
 [4602245632,3578676288,4618985480],
 [4602245632,3578676288,4618985480],
 [4602245632,3578676288,4618985480],
 [4602245632,3578676288,4618985480],
 [4602245632,4618985480,4685465816],
 [4602245632,4618985480,253960480],
 [4602245632,4618985480,1191649568],
 [4602245632,4618985480,4413626064],
 [4602245632,2674529280,4669474880],
 [4602245632,4805764608,4618985480],
 [4602245632,4671575552,2674525248],
 [4602245632,510797376,4618985480],
 [4602245632,4805764608,4618985480],
 [4602245632,4799473216,4618985480]],
[[475050496,4602209800,4413658832],
 [340832768,4602209800,4413658832],
 [1414574592,4602209800,2374611480],
 [1414574592,4602209800,4552067280],
 [340832768,4602209800,4413658832],
 [475050496,4602209800,4805789832],
 [1414574592,4602209800,2391388696],
 [1414574592,4602209800,510826120],
 [475050496,4602209800,4805789832],
 [340832768,4602209800,2374615576],
 [340832768,4602209800,4799501960],
 [340832768,4602209800,4413626064],
 [475050496,4602209800,4805789832],
 [1414574592,4602209800,4552034512],
 [475050496,378086912,1565536328],
 [2756751872,378086912,3847235144],
 [475050496,3607696384,2657780800],
 [475050496,361309696,1582313544],
 [1582346816,3850970688,3339851408],
 [475050496,361309696,1582313544],
 [475050496,3607696384,4669474880],
 [2756751872,378086912,2771388488],
 [508604928,621352448,3474983056],
 [508604928,3574141952,3612214336],
 [508604928,3850970624,1548759112],
 [508604928,361309696,1548759112],
 [374387200,2768835584,3612214336],
 [374387200,2768835584,2754611272],
 [475050496,352916992,2267023504],
 [2756751936,4673054272,2267023504],
 [475050496,3574141952,2250246288],
 [475050496,352916992,2267023504],
 [475050496,4673054272,2267023504],
 [1683010048,369694208,2267023504],
 [475050496,3607696384,2250246288],
 [475050496,369694208,2267023504],
 [1548792384,3582535232,2267023504],
 [475050496,4602209800,2271315104],
 [1683010048,369694208,2233469072],
 [475050496,386471424,2233469072],
 [475050496,369694208,2233469072],
 [475050496,378086912,2267023504],
 [525382144,3557364736,4669474880],
 [508604928,3825800192,3845130312],
 [374387200,2768835584,2674525248],
 [374387200,3842577408,3830457928],
 [508604928,3834193408,1599090760],
 [525382144,344532480,1582313544]],
[[3509323840,1546199048,2235675280],
 [340534848,2636186760,4413658832],
 [340534848,4553476376,2251097248],
 [340534848,2636190856,4552067280],
 [340534848,2636186760,4413658832],
 [3509323840,1546199048,4805789832],
 [340534848,2770404488,4687694104],
 [474752576,2770404488,2386670360],
 [3509323840,1546199048,4805789832],
 [340534848,2652963976,2776744592],
 [474752576,2652963976,2776744592],
 [340534848,2652963976,2374091408],
 [3509323840,1546199048,4805789832],
 [340534848,2770404488,2386670224],
 [2617807872,374089280,2636710984],
 [1448227328,3848848448,4602209800],
 [2617807872,2657780800,4602209800],
 [1431192064,4803274304,2399700248],
 [3848848448,4803274304,2625717384],
 [1431192064,2651358272,4602209800],
 [2617807872,2771126336,1579753544],
 [1448227328,2768798784,4602209800],
 [3848848384,374485568,4602209800],
 [3574109184,3612214336,2653492232],
 [3848848384,504370696,2626241608],
 [2651362304,357450304,4602209800],
 [2768802816,3612214336,506011656],
 [2768802816,374485568,4602209800],
 [2624111616,4669056576,625058000],
 [2758329408,4669056576,4413626064],
 [3574109184,4685833792,2626241544],
 [2624111616,4669056576,625058000],
 [2624111616,4669056576,4413626064],
 [2758329344,3578537536,373399832],
 [3607663616,3578676288,4602209800],
 [2624111616,4602209800,1698799824],
 [2624111680,3578537536,2267874464],
 [2624111616,4602209800,1698799824],
 [3612091968,239182104,2234320032],
 [3509323840,390176984,2234320032],
 [3509323840,239182104,2234320032],
 [374089280,4413626064,2334728480],
 [3557331968,4669056576,2670269448],
 [3825767424,4669056576,3844670536],
 [2768802816,2674525248,506011656],
 [3842544640,3830195776,506011656],
 [4805764608,3509323840,3844146312],
 [608970304,4805134400,2770404488]],
[[476623360,2636219528,4413658832],
 [342405632,2636219528,4413658832],
 [1416147456,487331464,1397039392],
 [1416147456,2636223624,3481347792],
 [342405632,2636219528,4413658832],
 [476623360,3844179080,4801169544],
 [1416147456,2770437256,504108680],
 [1416147456,2770437256,504108680],
 [476623360,3844179080,4801169544],
 [342405632,2652996744,621549192],
 [342405632,2652996744,621549192],
 [342405632,2652996744,621549192],
 [476623360,3844179080,4801169544],
 [1416147456,2770437256,504108680],
 [476623360,371992128,1567207496],
 [2758324736,3844875840,506044488],
 [476623360,2657780800,255926480],
 [476623360,623650368,1583984712],
 [1583919680,3844875840,2625750152],
 [476623360,355214912,1583984712],
 [476623360,2771126336,1579786312],
 [2758324736,371992128,1701429320],
 [510177792,627687432,2755736208],
 [510177792,3612214336,623484936],
 [510177792,357450304,3475080408],
 [510177792,357450304,4420871888],
 [375960064,3612214336,627687432],
 [375960064,2754349120,627687432],
 [476623360,4666959424,625025232],
 [2758324800,4666959424,4413626064],
 [476623360,4683736640,222372048],
 [476623360,4666959424,625025232],
 [476623360,4666959424,4413626064],
 [1684582912,3576440384,2401338584],
 [476623360,3576432704,255926480],
 [476623360,1698767056,371302680],
 [1550365248,3576440384,2401338584],
 [476623360,1698767056,2267645216],
 [1684582912,3609994816,2367784152],
 [476623360,4666951744,388079832],
 [476623360,4683728960,237084952],
 [476623360,371992128,4413626064],
 [526955008,4666959424,606707720],
 [510177792,3844868160,610910216],
 [375960064,2674525248,627687432],
 [375960064,3828098624,627687432],
 [510177792,3559663168,1600761928],
 [526955008,606873152,1583984712]],
[[4600112640,1546166280,2235675280],
 [4600112640,472424456,2235675280],
 [4600112640,472424520,489428616,2249000096],
 [4600112640,472424520,2369893008],
 [4600112640,472424456,2235675280],
 [4600112640,1546166280,4805789832],
 [4600112640,606642184,2237776528],
 [4600112640,606642184,510826120],
 [4600112640,1546166280,4805789832],
 [4600112640,472424456,2252452496],
 [4600112640,472424456,4799501960],
 [4600112640,472424456,2252452496],
 [4600112640,1546166280,4805789832],
 [4600112640,606642184,2386670224],
 [2617840640,372254208,2636678216],
 [1448227328,4600112640,3848848456],
 [2617840640,3610252800,2657780800],
 [1431192064,4600112640,2334695704],
 [4600112640,4805797440,2623587464],
 [1431192064,4600112640,2653455432],
 [2617840640,3610252800,4669474880],
 [1448227328,4600112640,2770895944],
 [3850978304,4801439232,2758329416],
 [3574141952,4801435136,3612214336],
 [3850978304,506467840,2624111688],
 [2651395072,355476992,2619901000],
 [2768835584,4667217408,3612214336],
 [2768835584,372254208,2754118728],
 [2626241536,355472896,2334695704],
 [4600112640,2758329416,4413626064],
 [3574141952,4683998784,2624111624],
 [2626241536,355472896,2334695704],
 [2626241536,4667221568,4413626064],
 [2760459264,372250112,1698799824],
 [3607696384,3578676288,3507226696],
 [2626241536,372250112,1698799824],
 [4600112640,3578676288,2334695704],
 [2626241536,3507226696,1698799824],
 [372250112,3616089664,2334695704],
 [389027328,2334695704,2232222880],
 [372250112,2334695704,2232222880],
 [4600112640,4413626064,371761176],
 [3557364736,4818212352,4669474880],
 [3825800192,4801439232,3844637768],
 [2768835584,4667217408,2674525248],
 [3842577408,372254208,3827860552],
 [506467840,3834193408,4821911624],
 [523245056,344532480,4805134408]],
[[4602209792,2640348296,4413658832],
 [4602209792,2640348296,4413658832],
 [4602209792,338206744,2248935568,2249000096],
 [4602209792,2369893008,4552067280],
 [4602209792,2640348296,4413658832],
 [4602209792,3848307848,2252452640],
 [4602209792,2774566024,2385130008],
 [4602209792,2774566024,2385130008],
 [4602209792,3848307848,2252452640],
 [4602209792,2657125512,2774647440],
 [4602209792,2657125512,2774647440],
 [4602209792,2657125512,2371994256],
 [4602209792,3848307848,2386670224],
 [4602209792,2774566024,2386670224],
 [2617840640,374351360,1161932944],
 [1448227328,4602209792,1703002320],
 [2617840640,391128576,2657780800],
 [1431192064,4602209792,2334695704],
 [4602209792,4805797440,2623587464],
 [1431192064,4602209792,1178710160],
 [2617840640,391128576,4669474880],
 [1448227328,4602209792,1166131344],
 [3850978304,4803536384,2623587464],
 [3574141952,2651854848,3612214336],
 [3850978304,4803536384,2623587464],
 [2651395072,357574144,2757788808],
 [2768835584,374351360,3612214336],
 [2768835584,374351360,2623571080],
 [2626241536,357574144,2334695704],
 [4602209792,2623587464,4413626064],
 [3574141952,4686095936,2757805192],
 [2626241536,357574144,2334695704],
 [2626241536,4669318720,4413626064],
 [2760459264,374351360,1698799824],
 [3607696384,3578676288,2248935568],
 [2626241536,374351360,1698799824],
 [4602209792,3578676288,2334695704],
 [2626241536,2265712784,1698799824],
 [4602209792,237543448,1464180952],
 [4602209792,254320664,1178706208],
 [4602209792,237543448,1195483424],
 [4602209792,4413626064,371761176],
 [3557364736,2668632064,4669474880],
 [3825800192,4803536384,3848307848],
 [2768835584,374351360,2674525248],
 [3842577408,374351360,2673902728],
 [4602209792,4805764608,3848307848],
 [4602209792,4799473216,2774566024]],
[[476688896,3507226696,2235642512],
 [342471168,3507226696,2235642512],
 [1416212992,3507226696,3347130144],
 [1416212992,3507226696,2369860240],
 [342471168,3507226696,2235642512],
 [476688896,3507226696,4805789832],
 [1416212992,3507226696,3347130144],
 [1416212992,3507226696,510826120],
 [476688896,3507226696,4805789832],
 [342471168,3507226696,2252419728],
 [342471168,3507226696,4799501960],
 [342471168,3507226696,2252419728],
 [476688896,3507226696,4805789832],
 [1416212992,3507226696,2386637456],
 [476688896,372254208,1567141960],
 [2758390272,372254208,1701363784],
 [476688896,3608155648,2657780800],
 [476688896,355476992,1583919176],
 [1583985216,3844875840,2755736208],
 [476688896,355476992,1583919176],
 [476688896,3608155648,4669474880],
 [2758390272,372254208,1701363784],
 [510243328,621811200,1684586568],
 [510243328,3574601216,3612214336],
 [510243328,3845137920,1550364744],
 [510243328,355476992,1550364744],
 [376025600,3843036672,3612214336],
 [376025600,621811200,1684586568],
 [476688896,353375744,1444978968],
 [2758390336,4666959424,4413626064],
 [476688896,353375744,1195450576],
 [476688896,353375744,1444978968],
 [476688896,4666959424,4413626064],
 [1684648448,370152960,1698767056],
 [476688896,386930176,1161896144],
 [476688896,370152960,1698767056],
 [1550430784,3576440384,2401273048],
 [476688896,3507226696,1698767056],
 [1684648448,370152960,1461756120],
 [476688896,386930176,1178673440],
 [476688896,370152960,1195450656],
 [476688896,372254208,4413626064],
 [527020544,3557824000,4669474880],
 [510243328,605033984,1701363784],
 [376025600,3843036672,2674525248],
 [376025600,621811200,1684586568],
 [510243328,3828360704,1600696392],
 [527020544,338699776,1583919176]],
[[2642494600,4413658832,2235675280,2334728480],
 [340534848,2235675280,4413658832],
 [340534848,4553476376,3331146912],
 [340534848,2369893008,4552067280],
 [340534848,2235675280,4413658832],
 [2776712328,2252714784,4805789832,2774647440,2334728480,5444739249114873484384801114,5444739249114873484384801002],
 [340534848,2776712328,4687694104],
 [474752576,2776712328,2386670360],
 [2776712328,2252714784,3481872160,4805789832,2371994256],
 [340534848,2776712328,2252452496],
 [474752576,2776712328,2252452496],
 [340534848,2776712328,2252452496],
 [2776712328,2386670224,3473445912],
 [340534848,2776712328,2386670224],
 [2617807872,374089280,1161932944],
 [1448227328,3848848448,3339458192],
 [2617807872,2657780800,255959248],
 [1431192064,4803274304,2399700248],
 [3848848448,4803274304,2625717384],
 [1431192064,2651358272,2334728480],
 [2617807872,4669474880,255959248],
 [1448227328,2768798784,2334728480],
 [3848848384,374485568,4547417744],
 [3574109184,3612214336,239186064],
 [3848848384,2625717384,3473675920],
 [2651362304,357450304,2334728480],
 [2768802816,3612214336,239182104],
 [2768802816,374485568,2334728480],
 [2624111616,4669056576,625058000],
 [2758329408,4669056576,4413626064],
 [3574109184,4685833792,2759935112],
 [2624111616,4669056576,625058000],
 [2624111616,4669056576,4413626064],
 [2758329344,3578537536,373399832],
 [3607663616,3578676288,2334728480],
 [2624111616,1698799824,2625717384,3580412992,373399832],
 [2624111680,3578537536,2334728480],
 [2624111616,1698799824,2625717384,3580412992,2334728480],
 [3612091968,239182104,3314369696],
 [4670916672,390176984,3314369696],
 [4687693888,239182104,3314369696],
 [374089280,4413626064,2334728480],
 [3557331968,4669056576,2776712328],
 [3825767424,4669056576,2776712328],
 [2768802816,2674525248,239182104],
 [3842544640,3830195776,2269229712],
 [4805764608,4821911616,2776712328],
 [608970304,4805134400,2776712328]],
[[478753280,2636219528,3238791312],
 [344535552,2636219528,3238791312],
 [1418277376,489428616,2254473360],
 [1418277376,2636223624,3238791312],
 [344535552,2636219528,237770384],
 [478753280,3844179080,4799072392],
 [1418277376,2770437256,506205832],
 [1418277376,2770437256,506205832],
 [478753280,3844179080,4799072392],
 [344535552,2652996744,623646344],
 [344535552,2652996744,623646344],
 [344535552,2652996744,623646344],
 [478753280,3844179080,4799072392],
 [1418277376,2770437256,506205832],
 [478753280,372254208,1569304648],
 [2760454656,372254208,1703526472],
 [478753280,3610252800,2657780800],
 [478753280,355476992,1586081864],
 [4600112640,4805797440,2623653000],
 [478753280,355476992,1586081864],
 [478753280,3610252800,4669474880],
 [2760454656,372254208,1703526472],
 [512307712,623908352,1686749256],
 [512307712,3576698368,3612214336],
 [512307712,3845137920,1552527432],
 [512307712,355476992,1552527432],
 [378089984,3845133824,3612214336],
 [378089984,623908352,1686749256],
 [478753280,355472896,2271250576],
 [4600112640,1686749256,2271250576],
 [478753280,355472896,2254473360],
 [478753280,355472896,2271250576],
 [478753280,4667221568,2271250576],
 [1686712832,372250112,2271250576],
 [478753280,389027328,2254473360],
 [478753280,372250112,2271250576],
 [4600112640,3578676288,2271250576],
 [478753280,3238791312,2267120800],
 [1686712832,372250112,2237696144],
 [478753280,389027328,2237696144],
 [478753280,372250112,2237696144],
 [478753280,372254208,2271250576],
 [529084928,3559921152,4669474880],
 [512307712,607131136,1703526472],
 [378089984,3845133824,2674525248],
 [378089984,623908352,1686749256],
 [512307712,3828360704,1602859080],
 [529084928,338699776,1586081864]],
[[478786048,4602209800,2235609744],
 [344568320,4602209800,2235609744],
 [1418310144,4602209800,2254473360],
 [1418310144,4602209800,2369827472],
 [344568320,4602209800,2235609744],
 [478786048,4602209800,4805789832],
 [1418310144,4602209800,2237696144],
 [1418310144,4602209800,510826120],
 [478786048,4602209800,4805789832],
 [344568320,4602209800,2252386960],
 [344568320,4602209800,4799501960],
 [344568320,4602209800,2252386960],
 [478786048,4602209800,4805789832],
 [1418310144,4602209800,2386604688],
 [478786048,374351360,1569271880],
 [2760487424,374351360,1703493704],
 [478786048,3608155648,2657780800],
 [478786048,357574144,1586049096],
 [1586082368,3846972992,2755703440],
 [478786048,357574144,1586049096],
 [478786048,3608155648,4669474880],
 [2760487424,374351360,1703493704],
 [512340480,621811200,1686716488],
 [512340480,3574601216,3612214336],
 [512340480,3847235072,1552494664],
 [512340480,357574144,1552494664],
 [378122752,3843036672,3612214336],
 [378122752,621811200,1686716488],
 [478786048,353375744,2271250576],
 [2760487488,4669056576,2271250576],
 [478786048,353375744,2254473360],
 [478786048,353375744,2271250576],
 [478786048,4669056576,2271250576],
 [1686745600,370152960,2271250576],
 [478786048,386930176,2254473360],
 [478786048,370152960,2271250576],
 [1552527936,3578537536,2271250576],
 [478786048,4602209800,2271250576],
 [1686745600,370152960,2237696144],
 [478786048,386930176,2237696144],
 [478786048,370152960,2237696144],
 [478786048,374351360,2271250576],
 [529117696,3557824000,4669474880],
 [512340480,605033984,1703493704],
 [378122752,3843036672,2674525248],
 [378122752,621811200,1686716488],
 [512340480,3830457856,1602826312],
 [529117696,340796928,1586049096]],
[[477114880,2643281032,4413658832],
 [342897152,2636155016,4413658832],
 [1416638976,487397000,4682975448],
 [1416638976,487397000,3477186256],
 [342897152,2636155016,4413658832],
 [477114880,2777498760,4800415880],
 [1416638976,2777498760,4682975448],
 [1416638976,2777498760,4800419976],
 [477114880,2777498760,4800415880],
 [342897152,2777498760,2652932232],
 [342897152,2777498760,2652932232],
 [342897152,2777498760,2652932232],
 [477114880,2777498760,4800415880],
 [1416638976,2777498760,2652936328],
 [477114880,3599582272,1567666248],
 [2758816256,3851240512,506503240],
 [477114880,2657780800,255959248],
 [477114880,3851240512,1584443464],
 [1584411200,3851240512,2755768976],
 [477114880,3582805056,1584443464],
 [477114880,3851240512,1580245064],
 [2758816256,3851240512,506503240],
 [510669312,2760721472,628146184],
 [510669312,3612214336,623943688],
 [510669312,357450304,3475015896],
 [510669312,357450304,4416710352],
 [376451584,3612214336,628146184],
 [376451584,628146184,1149354128],
 [477114880,4667024960,625058000],
 [2758816320,4667024960,4413626064],
 [477114880,4683802176,222404816],
 [477114880,4667024960,625058000],
 [477114880,4667024960,4413626064],
 [1685074432,3582805056,2401274072],
 [477114880,3582805056,255959248],
 [477114880,3582805056,371237144],
 [1550856768,3582805056,2401274072],
 [477114880,3582805056,477147144,1090783448],
 [1685074432,3610060352,2367719640],
 [477114880,388014296,1178706208],
 [477114880,237019416,1195483424],
 [477114880,372057664,4413626064],
 [527446528,2777498688,607166472],
 [510669312,2777498688,611368968],
 [376451584,2674525248,628146184],
 [376451584,3828164160,628146184],
 [510669312,3559728704,1601220680],
 [527446528,606938688,1584443464]],
[[476590592,4602241032,2236461712],
 [342372864,4602241032,2236461712],
 [1416114688,4602241032,4412774176],
 [1416114688,4602241032,2370679440],
 [342372864,4602241032,2236461712],
 [476590592,4602241032,4805789832],
 [1416114688,4602241032,2240660112],
 [1416114688,4602241032,510826120],
 [476590592,4602241032,4805789832],
 [342372864,4602241032,2253238928],
 [342372864,4602241032,4799501960],
 [342372864,4602241032,2253238928],
 [476590592,4602241032,4805789832],
 [1416114688,4602241032,2387456656],
 [476590592,1565372992,4602241032],
 [2758291968,1582150208,4602241032],
 [476590592,1582150208,4602241032],
 [476590592,1582150208,4602241032],
 [2607297088,4805797440,4602241032],
 [476590592,1582150208,4602241032],
 [476590592,1447932480,4602241032],
 [2758291968,1447932480,4602241032],
 [510145024,2756555328,4602241032],
 [510145024,1548595776,4602241032],
 [510145024,1548595776,4602241032],
 [510145024,1548595776,4602241032],
 [375927296,1548595776,4602241032],
 [375927296,2756555328,4602241032],
 [476590592,4669154880,4602241032],
 [2607297088,4602241032,4413626064],
 [476590592,4685932096,4602241032],
 [476590592,4669154880,4602241032],
 [476590592,4669154880,4602241032],
 [1684550144,3578635840,4602241032],
 [476590592,4602241032,253927632],
 [476590592,4602241032,2607297088,474853952],
 [2607297088,3578676288,4602241032],
 [476590592,4602241032,2607297088,474853952],
 [1684550144,3612190272,4602241032],
 [476590592,4602241032,253960480],
 [476590592,4602241032,1191649568],
 [476590592,374187584,4602241032],
 [526922240,1447932480,4602241032],
 [510145024,1703789120,4602241032],
 [375927296,1598927424,4602241032],
 [375927296,1687011904,4602241032],
 [510145024,1598927424,4602241032],
 [526922240,1582150208,4602241032]],
[[477114880,2636973192,4413658832],
 [342897152,2636973192,4413658832],
 [1416638976,487397000,4682975448],
 [1416638976,2636977288,3477448400],
 [342897152,2636973192,4413658832],
 [477114880,3844932744,4800415880],
 [1416638976,2771190920,4682975448],
 [1416638976,2771190920,4800419976],
 [477114880,3844932744,4800415880],
 [342897152,2653750408,2777531024],
 [342897152,2653750408,3844118664],
 [342897152,2653750408,2770376840],
 [477114880,3844932744,4800415880],
 [1416638976,2771190920,2652936328],
 [477114880,2636973120,646291664],
 [2758816256,3851240512,506503240],
 [477114880,3576497216,1584443464],
 [477114880,3851240512,1584443464],
 [1584411200,3851240512,2756555408],
 [477114880,2653750336,623943752],
 [477114880,2771190848,1580245064],
 [2758816256,2771190848,506503240],
 [510669312,2760721472,628146184],
 [510669312,2620195904,623943688],
 [510669312,357450304,3475015896],
 [510669312,357450304,4416972496],
 [376451584,2620195904,628146184],
 [376451584,2754413632,628146184],
 [477114880,4667024960,629514448],
 [2758816320,4667024960,4413626064],
 [477114880,3610051648,226861264],
 [477114880,4667024960,629514448],
 [477114880,4667024960,4413626064],
 [1685074432,3582805056,2401274072],
 [477114880,3576497216,260415696],
 [477114880,3582805056,371237144],
 [1550856768,3582805056,2401274072],
 [477114880,3582805056,477147144,1090783448],
 [1685074432,3610060352,2367719640],
 [477114880,388014296,1182900512],
 [477114880,237019416,1199677728],
 [477114880,372057664,4413626064],
 [527446528,2771190848,607166472],
 [510669312,3844932672,611368968],
 [376451584,3559720000,628146184],
 [376451584,3828155456,628146184],
 [510669312,3559728704,1601220680],
 [527446528,606938688,1584443464]],
[[4602245632,476590088,639735504],
 [4602245632,476590088,639735504],
 [4602245632,474849352,4682942680],
 [4602245632,474849352,4552067280],
 [4602245632,476590088,237082256],
 [4602245632,476590088,4805789832],
 [4602245632,1684549640,506304136],
 [4602245632,1684549640,3844970120],
 [4602245632,476590088,4805789832],
 [4602245632,476590088,623744648],
 [4602245632,476590088,623744648],
 [4602245632,476590088,623744648],
 [4602245632,476590088,4805789832],
 [4602245632,1684549640,506304136],
 [4602245632,476590088,1565372488],
 [4602245632,1448227328,2607296584],
 [4602245632,3612218368,2657780800],
 [4602245632,1431192064,2607296584],
 [4602245632,4805797440,2607296584],
 [4602245632,1431192064,2607296584],
 [4602245632,3612218368,4669474880],
 [4602245632,1448227328,2607296584],
 [4602245632,4805797376,2607296584],
 [4602245632,2657784832,3612214336],
 [4602245632,4805797376,2607296584],
 [4602245632,357450304,510144520],
 [4602245632,4671575552,3612214336],
 [4602245632,374485568,627589128],
 [4602245632,3578676224,2607296584],
 [4602245632,2607296584,4413626064],
 [4602245632,3578676224,2607296584],
 [4602245632,3578676224,2607296584],
 [4602245632,476590088,4414609040],
 [4602245632,3578676288,2607296584],
 [4602245632,3578676288,2607296584],
 [4602245632,3578676288,2607296584],
 [4602245632,3578676288,2607296584],
 [4602245632,3578676288,2607296584],
 [4602245632,1684549640,3307312784],
 [4602245632,476590088,1178706208],
 [4602245632,476590088,239182112],
 [4602245632,476590088,4414609040],
 [4602245632,2674529280,4669474880],
 [4602245632,4805764608,2607296584],
 [4602245632,4671575552,2674525248],
 [4602245632,510797376,627589128],
 [4602245632,4805764608,2607296584],
 [4602245632,4799473216,526921736]],
[[477147648,443548744,2239869584],
 [342929920,443548744,2239869584],
 [1416671744,443548744,3342968608],
 [1416671744,443548744,2374087312],
 [342929920,443548744,2239869584],
 [477147648,443548744,4805789832],
 [1416671744,443548744,2239873680],
 [1416671744,443548744,510826120],
 [477147648,443548744,4805789832],
 [342929920,443548744,2256646800],
 [342929920,443548744,4799501960],
 [342929920,443548744,2256646800],
 [477147648,443548744,4805789832],
 [1416671744,443548744,2390864528],
 [477147648,3599320064,1567633480],
 [2758849024,371795456,1701855304],
 [477147648,3607696384,2657780800],
 [477147648,3582542848,1584410696],
 [1584443968,3850978368,2623554696],
 [477147648,3582542848,1584410696],
 [477147648,3607696384,4669474880],
 [2758849024,371795456,1701855304],
 [510702080,3850978304,1685078088],
 [510702080,3574141952,3612214336],
 [510702080,3850978304,1550856264],
 [510702080,3582542848,1550856264],
 [376484352,2768835584,3612214336],
 [376484352,2768835584,1685078088],
 [477147648,3582542848,1444946200],
 [2758849088,4666762816,4413626064],
 [477147648,3574141952,1195483344],
 [477147648,3582542848,1444946200],
 [477147648,4666762816,4413626064],
 [1685107200,369694208,1698799824],
 [477147648,3607696384,1161928912],
 [477147648,369694208,1698799824],
 [1550889536,3582542912,2405434584],
 [477147648,3582542912,477114376,153094360],
 [1685107200,369694208,1461723352],
 [477147648,386471424,1178706208],
 [477147648,369694208,1195483424],
 [477147648,371795456,4413626064],
 [527479296,3557364736,4669474880],
 [510702080,3825800192,1701855304],
 [376484352,2768835584,2674525248],
 [376484352,3842577408,1685078088],
 [510702080,3827901952,1601187912],
 [527479296,338241024,1584410696]],
[[344797760,4413658832,4738532416,1546494024],
 [344797760,4413658832,4738532416,472752200],
 [1418539584,488740488,4547152152],
 [1418539584,488740488,4552067280],
 [344797760,237868688,3475506456],
 [344797760,4805789832,4738532416,1546494024],
 [1418539584,505517704,2774844112],
 [1552757312,3844183688,4530378776],
 [344797760,4805789832,4547155992],
 [344797760,622958216,3609724184],
 [479015488,622958216,2386604824],
 [344797760,622958216,3475506456],
 [344797760,4805789832,3475510296],
 [1418539584,505517704,2774844112],
 [2620396544,1569534528,4413662928],
 [1448227328,1703756352,3341653648],
 [2620396544,1586311744,1697488968],
 [1431192064,1586311744,3341653648],
 [1586311744,3849339968,471963272],
 [1431192064,1586311744,3475506456],
 [2620396544,1452094016,1703788616],
 [1448227328,1703756352,3475510552],
 [3849339904,2760716864,4549613200],
 [3576697856,1552757312,244166800],
 [3849339904,1552757312,3475871376],
 [2653950976,1552757312,627359952],
 [2771391488,1552757312,241217816],
 [2771391488,2760716864,4414609120],
 [2624603136,4415395472,3580904448,3578676224],
 [2760716864,4415395472,3446162456],
 [3576697856,479015488,4398618256],
 [2624603136,4415395472,3580904448,3578676224],
 [2624603136,4415395472,479015488,4738532416],
 [2758820864,3582805056,3341653648],
 [3610252288,479015488,1159831776],
 [2624603136,3582805056,479047752,4738532416,3580904512],
 [1552757312,3580904512,3341653648],
 [2624603136,3582805056,479047752,4738532416,3580904512],
 [4665120768,1552757312,3308099216],
 [4681897984,613233216,1176609056],
 [4665120768,479015488,1193386272],
 [479015488,4415395472,3446162456],
 [3559920640,1452094016,1703788616],
 [3828356096,378352192,1703788616],
 [2771391488,1603088960,1680711752],
 [3845133312,512569920,1687011400],
 [4805764608,1603088960,3844183688],
 [4816115712,1586311744,606969928]],
[[344830528,4738532424,2237706896],
 [344830528,4738532424,2237706896],
 [1418572352,4738532424,488707720,4547152152],
 [1418572352,4738532424,2371924624],
 [344830528,4738532424,2237706896],
 [344830528,4738532424,4805789832],
 [1418572352,4738532424,2237710992],
 [1552790080,4738532424,510826120],
 [344830528,4738532424,4805789832],
 [344830528,4738532424,2254484112],
 [479048256,4738532424,4799501960],
 [344830528,4738532424,2254484112],
 [344830528,4738532424,4805789832],
 [1418572352,4738532424,2388701840],
 [2617775104,1569567296,641769680],
 [1448227328,1703789120,4738532424],
 [2617775104,1586344512,1697456200],
 [1431192064,1586344512,4738532424],
 [1586344512,3848815680,2625717384],
 [1431192064,1586344512,4738532424],
 [2617775104,1452126784,1703755848],
 [1448227328,1703789120,4738532424],
 [3848815616,2760749632,1447076120],
 [3574076416,1552790080,239120528],
 [3848815616,1552790080,373338392],
 [2651329536,1552790080,624992464],
 [2768770048,1552790080,1195417808],
 [2768770048,2760749632,4414576352],
 [2624078848,4669154880,624992464],
 [2760749632,4738532424,4413626064],
 [3574076416,479048256,1195417808],
 [2624078848,4669154880,624992464],
 [2624078848,4669154880,4413626064],
 [2758296576,3578635840,373334296],
 [3607630848,479048256,1161863376],
 [2624078848,4754289296,3580380224,3578676288],
 [1552790080,3580380224,3340834464],
 [2624078848,4754289296,3580380224,3578676288],
 [4664596480,1552790080,1463853272],
 [4681373696,613265984,3313583264],
 [4664596480,479048256,3313583264],
 [479048256,4738532424,4413626064],
 [3557299200,1452126784,1703755848],
 [3825734656,378384960,1703755848],
 [2768770048,1603121728,1680678984],
 [3842511872,512602688,1686978632],
 [4805764608,1603121728,4738532424],
 [4815591424,1586344512,606937160]],
[[4721755200,1546461256,4413658832],
 [4721755200,472719432,4413658832],
 [4721755200,472719432,488707720,2368352792],
 [4721755200,472719432,4552067280],
 [4721755200,237835920,4413658832,3475506456,4412970784],
 [4721755200,1546461256,4805789832],
 [4721755200,472719432,2774909648],
 [4721755200,472719432,510826120],
 [4721755200,1680678984,4805789832],
 [4721755200,472719432,2774909648],
 [4721755200,472719432,4799501960],
 [4721755200,606937160,2774909648],
 [4721755200,1546461256,4805789832],
 [4721755200,472719432,2774909648],
 [2620396544,3599549504,2637169728,1158033552],
 [1448227328,4721755200,3844941384],
 [2620396544,2657780800,3473446688],
 [1431192064,4721755200,4801242696],
 [4721755200,4805797440,471930504],
 [1431192064,2653946944,3473446688],
 [2620396544,3851207744,1580015688],
 [1448227328,2771387456,3339228960],
 [3849339904,374485568,4549580432],
 [3576697856,3612214336,4532803216],
 [3849339904,2626470976,3475838608],
 [2653950976,357450304,3339228960],
 [2771391488,3612214336,241283352],
 [2771391488,374485568,4412970784],
 [2624603136,4415362704,3580904448,3578676224],
 [4721755200,4415362704,2758820928,2760688704],
 [3576697856,2626470976,4398585488],
 [2624603136,4415362704,3580904448,3578676224],
 [2624603136,4415362704,4721755200,2626470976],
 [2758820864,3582772288,3341620880],
 [3610252288,2626470976,3576693824,253927632],
 [2624603136,3582772288,4721755200,3580904512,2626470976,3578676288],
 [4721755200,3578676288,3341620880],
 [2624603136,3582772288,4721755200,3580904512,2626470976,3578676288],
 [4665120768,3308066448,4721755200,1191649568],
 [4681897984,4721755200,253960480,4665116736,252221216,1471433479675501483251532226,1471433479675501483251531834],
 [4665120768,4721755200,1191649568,4681893952,235444000,1452090666561667416456233346,1452090666561667416456233010],
 [4721755200,4415362704,4413626064,3446162456,185305819026611552683889090,185305819026611552683888698],
 [3559920640,2777465920,1580015688],
 [3828356096,2777465920,1580015688],
 [2771391488,2674525248,241283352],
 [3845133312,510797376,4817229448],
 [4805764608,4721755200,3844150920],
 [4816115712,4799473216,3844150920]],
[[1546428488,2237772432,4413658832],
 [340600384,4721755208,2237772432],
 [340600384,4721755208,488674952,4547152152],
 [340600384,4721755208,2371990160],
 [340600384,4721755208,2237772432],
 [1546428488,4805789832,4721755208,2774647440,1432662931700039264357683530,1432662931700039264357683306],
 [340600384,4721755208,2237776528],
 [474818112,4721755208,510826120],
 [1680646216,4805789832,4547155992],
 [340600384,4721755208,2254549648],
 [474818112,4721755208,4799501960],
 [340600384,4721755208,2254549648],
 [1546428488,4805789832,3473413144],
 [340600384,4721755208,2388767376],
 [2617775104,374154816,1161932944],
 [1448227328,3848815680,3339523728],
 [2617775104,2657780800,255959248],
 [1431192064,4803339840,4721755208],
 [3848815680,4803339840,2625684616],
 [1431192064,2651325504,3475543840],
 [2617775104,4669474880,255959248],
 [1448227328,2768766016,3341326112],
 [3848815616,374485568,4547483280],
 [3574076416,3612214336,239186064],
 [3848815616,2626470984,3473741456],
 [2651329536,357450304,3341326112],
 [2768770048,3612214336,239182104],
 [2768770048,374485568,4415067936],
 [2624078848,4669122112,625058000],
 [2758296640,4669122112,4413626064],
 [3574076416,4685899328,2626470984],
 [2624078848,4669122112,625058000],
 [2624078848,4669122112,4413626064],
 [2758296576,3578603072,373399832],
 [3607630848,3578676288,4721755208,255959248],
 [2624078848,1698799824,4721755208,2626470984],
 [2624078912,3578603072,3341326112],
 [2624078848,1698799824,4721755208,2626470984],
 [4664596480,3612157504,4721755208,239182104],
 [4681373696,1177067808,390176984,4664592448,4721755208],
 [4664596480,1193845024,239182104,4681369664,4721755208],
 [374154816,4721755208,4413626064],
 [3557299200,4669122112,2777465928],
 [3825734656,4669122112,2777465928],
 [2768770048,2674525248,239182104],
 [3842511872,3830261312,506241096],
 [4805764608,4815587392,2776679560],
 [4815591424,609035840,4801209928]],
[[2642461832,4413658832,2235675280,2334695712],
 [340600384,2235675280,4413658832],
 [340600384,4547152152,2334695712],
 [340600384,2369893008,4552067280],
 [340600384,2235675280,4413658832],
 [2776679560,2252714784,4805789832,2774647440,2334695712,5444739249115414240181363546,5444739249115414240181363434],
 [340600384,2776679560,4681369880],
 [474818112,2776679560,4530378776],
 [2776679560,4547155992,2252714784],
 [340600384,2776679560,2252452496],
 [474818112,2776679560,2252452496],
 [340600384,2776679560,2252452496],
 [2776679560,2386670224,3473413144],
 [340600384,2776679560,2386670224],
 [2617775104,374154816,1161932944],
 [1448227328,3848815680,3339523728],
 [2617775104,2657780800,255959248],
 [1431192064,4803339840,2399667480],
 [3848815680,4803339840,2625684616],
 [1431192064,2651325504,2334695712],
 [2617775104,4669474880,255959248],
 [1448227328,2768766016,2334695712],
 [3848815616,374485568,4547483280],
 [3574076416,3612214336,239186064],
 [3848815616,2625684616,3473741456],
 [2651329536,357450304,2334695712],
 [2768770048,3612214336,239182104],
 [2768770048,374485568,2334695712],
 [2624078848,4669122112,625058000],
 [2758296640,4669122112,4413626064],
 [3574076416,4685899328,2759902344],
 [2624078848,4669122112,625058000],
 [2624078848,4669122112,4413626064],
 [2758296576,3578603072,373399832],
 [3607630848,3578676288,2334695712],
 [2624078848,1698799824,2625684616,3580380224,373399832],
 [2624078912,3578603072,2334695712],
 [2624078848,1698799824,2625684616,3580380224,2334695712],
 [4664596480,3612157504,2334695712],
 [4681373696,2334695712,4664592448,253960480],
 [4664596480,2334695712,4681369664,1191649568],
 [374154816,4413626064,2334695712],
 [3557299200,4669122112,2776679560],
 [3825734656,4669122112,2776679560],
 [2768770048,2674525248,239182104],
 [3842511872,3830261312,2269229712],
 [4805764608,4815587392,2776679560],
 [4815591424,609035840,2776679560]],
[[4721755200,4413658832,3462939672,3479700760,4412970784,449,57],
 [4721755200,4413658832,3462939672,3479700760,4412970784,4054170673248962348505904578,4054170673248962348505904186],
 [4721755200,2368352792,4547152152,4412970784],
 [4721755200,4552067280,2368352792],
 [4721755200,4413658832,3462939672,3479700760,4412970784,2816230633963582073606780354,2816230633963582073606779962],
 [4721755200,4805789832,2238038736,2252714784],
 [4721755200,2774909648,2385130008],
 [4721755200,510826120,2372256464,2385130008],
 [4721755200,4805789832,2238038736,2252714784],
 [4721755200,2774909648,2368356888,3613918488,2637396923302582438889268546,2637396923302582438889268266],
 [4721755200,4799501960,2372256464,2386670360],
 [4721755200,2774909648,4413626064,3479700760,4547188512],
 [4721755200,4805789832,2238038736,2252714784],
 [4721755200,2774909648,2385130008],
 [3597681664,1158033552,3339228960],
 [1448227328,4721755200,1701167312],
 [3612218368,3580888128,1181069600],
 [1431192064,4721755200,1449242904],
 [4721755200,4805797440,3339851408],
 [1431192064,2658141248,3473446688],
 [3612218368,2775581760,1181069600],
 [1448227328,2775581760,3339228960],
 [3849339904,374485568,4412970784],
 [2657784832,2624586816,3614442560,3612214336],
 [3849339904,2626470976,375501080],
 [3580904448,2626470976,2651854848,627425488],
 [3849339904,3612214336,241283352],
 [3849339904,374485568,4412970784],
 [2624603136,4413626064,4721755200,2760688704],
 [4721755200,4413626064,2758820928,2760688704],
 [2624603136,1191616720,4530411296],
 [2624603136,4547188512,3580904448,3578676224],
 [2624603136,4413626064,4721755200,2626470976],
 [2758820864,3582772288,3339228960,3580904512,3578676288],
 [2624603136,3582772288,3608156160,2626470976,3578676288],
 [2624603136,3582772288,4721755200,3580904512,2626470976,3578676288],
 [4721755200,3578676288,3339228960,2624603200,3580904512],
 [2624603136,3582772288,4721755200,3580904512,2626470976,3578676288],
 [4665120768,4685465816,4721755200,235444000],
 [4681897984,4721755200,253960480,4665116736,252221216,449,57],
 [4665120768,4721755200,1191649568,4681893952,235444000,385,49],
 [4721755200,4413626064,3446162456,2405958936,4412970784,449,57],
 [2674529280,2775581760,1449242904],
 [4805764608,3849323584,2403447576],
 [2775598080,2674525248,241283352],
 [2775598080,510797376,2403447576],
 [4805764608,4721755200,4822567048],
 [4816115712,4799473216,2238038736]],
[[340570688,639702736,4412708560,1546461256,4413658832],
 [340570688,639702736,4412708560,472719432,4413658832],
 [1414312512,488707720,472719432,1107597008,2368352792,273,161],
 [1414312512,488707720,4552067280],
 [340570688,237049488,4412708560,4414576336,4413658832],
 [340570688,4805789832,1546461256,1107597008],
 [1414312512,505484936,472719432,1107597008,2385130008,2690504638281306823925478674,2690504638281306823925478562],
 [1548530240,3844150920,4530903064],
 [340570688,4805789832,4547680280],
 [340570688,622925448,3340838608,621057744,2368356888],
 [474788416,622925448,2388767512],
 [340570688,622925448,4412708560,606937160,4413626064],
 [340570688,4805789832,253826768],
 [1414312512,505484936,4552034512],
 [2617775104,1565307456,639705296],
 [1448227328,3844941384,3473184464],
 [2617775104,1582084672,1697456200],
 [1431192064,1582084672,3340834448],
 [1582084672,3844941384,3339851408],
 [1431192064,1582084672,3340834512],
 [2617775104,1447866944,253829328],
 [1448227328,2768766016,1107597008],
 [4805797376,2756489792,4548794000],
 [3574076416,1548530240,239153296],
 [4805797376,1548530240,3475052176],
 [2651329536,1548530240,622928080],
 [2768770048,1548530240,1193353424],
 [2768770048,2756489792,4414576336],
 [3578676224,4414576272,609006144,621057744],
 [2756489792,4414576272,3582051544],
 [3574076416,474788416,4397799056],
 [3578676224,4414576272,474788416,621057744],
 [474788416,4414576272,621057744,474820680,4413626064],
 [1548530240,3340834448,3582051544],
 [3607630848,474788416,1159798992],
 [474788416,1696669904,3578676288,474820680,1107597008,504766164104061516039684370,504766164104061516039684258],
 [1548530240,3340834448,3582051544],
 [474788416,1696669904,3578676288,474820680,1107597008,273,161],
 [4664596480,1548530240,3307280016],
 [4681373696,609006144,4664592448,253960480],
 [4664596480,474788416,4681369664,1191649568],
 [474788416,4414576272,621057744,474820680,4413626064],
 [3557299200,1447866944,524365960],
 [3825734656,374125120,4817229448],
 [2768770048,1598861888,1680678984],
 [3842511872,508342848,3828164168],
 [4805764608,1598861888,3844150920],
 [4815591424,1582084672,606937160]],
[[2642494600,4413658832,2235675280,2334728480],
 [338470464,2235675280,4413658832],
 [338470464,2334728480,487364232,2368352792],
 [338470464,2369893008,4552067280],
 [338470464,2235675280,4413658832],
 [2776712328,2252714784,4805789832,2774647440,2334728480,345,233],
 [338470464,2776712328,504141448,2385130008],
 [472688192,2776712328,4530903064],
 [2776712328,4547680280,2252714784],
 [338470464,2776712328,2252452496],
 [472688192,2776712328,2252452496],
 [338470464,2776712328,2252452496],
 [2776712328,2386670224,3473937432],
 [338470464,2776712328,2386670224],
 [2617775104,372024896,1161932944],
 [1448227328,3844908608,2334728480],
 [2617775104,2657780800,255959248],
 [1431192064,4801209920,2334728480],
 [3844908608,2625717384,1447407896],
 [1431192064,2651325504,2334728480],
 [2617775104,4669474880,255959248],
 [1448227328,2768766016,2334728480],
 [4805797376,2625717384,4547450512],
 [3574076416,3612214336,239186064],
 [4805797376,2625717384,3473708688],
 [2651329536,357450304,2334728480],
 [2768770048,3612214336,239444248],
 [2768770048,374485568,2334728480],
 [3578676224,4666992192,2334728480],
 [4666992192,2625717384,4413626064],
 [3574076416,4683769408,2759935112],
 [3578676224,4666992192,2334728480],
 [4666992192,2625717384,4413626064],
 [3578676288,3339490960,373661976],
 [3607630848,3578676288,2334728480],
 [3578676288,373661976,2625717384,1698799824,4063502653968289988485386522,4063502653968289988485386466],
 [3578676288,3339490960,2334728480],
 [3578676288,2334728480,2625717384,608284816,1698799824,281,225],
 [4664596480,3610027584,2334728480],
 [4681373696,2334728480,4664592448,253960480],
 [4664596480,2334728480,4681369664,1191649568],
 [372024896,4413626064,2334728480],
 [3557299200,4666992192,2776712328],
 [3825734656,4666992192,2776712328],
 [2768770048,2674525248,239444248],
 [3842511872,3828131392,2269229712],
 [4805764608,4815587392,2776712328],
 [4815591424,606905920,2776712328]]]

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
theorem k2OK_c3 : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) (List.drop 12 (List.drop 12 (List.drop 12 rows))) (List.drop 12 (List.drop 12 (List.drop 12 k2grid))) = true := by
  decide +kernel

theorem k2OK : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) rows k2grid = true :=
  shd_zip_chunks 12 _ _ k2OK_c0 (shd_zip_chunks 12 _ _ k2OK_c1 (shd_zip_chunks 12 _ _ k2OK_c2 (k2OK_c3)))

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

theorem shd_zforced {r c : List M} {z : Tr} {P : Finset Tab} (vz : tv z = {p | table 30191843 p = true})
    (hP : ∀ u ∈ leaves z, u ∈ P) (cov : covers P r.toFinset c.toFinset) {p q : Cell}
    (hp : table 30191843 p = true) (hq : table 30191843 q = false) {i a b : Nat}
    (h : forcedZ r c p q i a b = true) :
    i < 8 ∧ den (getF r c i).1 (getF r c i).2 ∈ leaves z ∧
      den (getF r c i).1 (getF r c i).2 ∈ cert true p z ∧ den (getF r c i).1 (getF r c i).2 ∈ cert false q z := by
  have po (j : Cell) (e : table 30191843 j = true) : j ∈ tv z := vz ▸ e
  have ne (j : Cell) (e : table 30191843 j = false) : j ∉ tv z := by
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
    (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 30191843 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (cov : covers (L ++ leaves s).toFinset r.toFinset c.toFinset) (k2 : (leaves s).length = 2) : False := by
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
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true, List.any_eq_true,
    List.any_eq_true] at hcase
  rcases hcase with (hij0 | ⟨w, hw, hav⟩) | (⟨e, he, hre⟩ | ⟨e, he, hte⟩)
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
      have po (j : Cell) (e : table 30191843 j = true) : j ∈ tv t := v ▸ e
      have ne (j : Cell) (e : table 30191843 j = false) : j ∉ tv t := by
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

theorem shared_k2 (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 30191843 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) (k2 : (leaves s).length = 2) : False := by
  obtain ⟨r, hr, c, hc, _, cov⟩ := shared_family t s H L v vs perm hL f nd sz
  obtain ⟨g, -, hg⟩ := zip_sound k2OK r hr
  obtain ⟨we, -, hwe⟩ := zip_sound hg c hc
  exact shd_k2_fam r c hr hc we hwe t s H L v vs perm hL f nd cov k2

theorem shd_allH (t : Tr) (H : Tab) (h : ∀ u ∈ leaves t, u = H) : tv t = H := by
  induction t with
  | leaf a => exact h a (by simp [leaves])
  | node op a b ia ib =>
    have ha := ia (fun u hu => h u (List.mem_append_left _ hu))
    have hb := ib (fun u hu => h u (List.mem_append_right _ hu))
    change (if op then tv a ∩ tv b else tv a ∪ tv b) = H
    rw [ha, hb]
    cases op <;> simp

theorem shared_k1 (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 30191843 p = true})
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

theorem gap_shared (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 30191843 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) : False := by
  by_cases h1 : (leaves s).length ≤ 1 ∨ 8 ≤ (leaves s).length
  · exact shared_k1 t s H L v vs perm hL f nd sz h1
  · by_cases h2 : (leaves s).length = 2
    · exact shared_k2 t s H L v vs perm hL f nd sz h2
    · exact shared_k3 t s H L v vs perm hL f nd sz (by omega) (by omega)

private theorem exclude8 (gs : List G) (budget : gs.length ≤ 8)
    (out : {p | table 30191843 p = true} ∈ gs.foldl step free) : False := by
  have lb := lb69
  rcases reduce _ lb gs budget out with ⟨z,v,f,_,sz⟩ | ⟨t,s,H,L,v,vs,perm,hL,f,nd,sz⟩
  · exact formula9 z v f sz
  · exact gap_shared t s H L v vs perm hL f nd sz


def decodeT (m : Nat) : Tab := {p | m.testBit (5*p.1.val+p.2.val) = true}
def moveBoard (r c : Fin 5 → Fin 5) (p : Cell) : Cell := (r p.1,c p.2)
def pullTable (phi : Cell → Cell) (u : Tab) : Tab := (phi ⁻¹' u)ᶜ
def pullGate (phi : Cell → Cell) (g : G) : G :=
  (pullTable phi g.1,pullTable phi g.2.1,!g.2.2)
private theorem value_pull (phi : Cell → Cell) (g : G) :
    value (pullGate phi g) = pullTable phi (value g) := by
  rcases g with ⟨a,b,op⟩
  cases op <;> ext p <;> simp [value,pullGate,pullTable] <;> tauto
private theorem keeps_free (r c : Fin 5 → Fin 5) (u : Tab) (h : u ∈ free) :
    pullTable (moveBoard r c) u ∈ free := by
  rcases h with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact Or.inl ⟨(r ⁻¹' a)ᶜ,rfl⟩
  · exact Or.inr ⟨(c ⁻¹' a)ᶜ,rfl⟩
private theorem pulls_fold (phi : Cell → Cell) (gs : List G) (A B : Set Tab)
    (available : ∀ u ∈ A, pullTable phi u ∈ B) :
    ∀ u ∈ gs.foldl step A, pullTable phi u ∈ (gs.map (pullGate phi)).foldl step B := by
  induction gs generalizing A B with
  | nil => exact available
  | cons g gs ih =>
    apply ih (step A g) (step B (pullGate phi g))
    intro u hu
    rcases hu with old|⟨ha,hb,rfl⟩
    · exact Or.inl (available _ old)
    · exact Or.inr ⟨available _ ha,available _ hb,(value_pull phi g).symm⟩
private def rowMove (i : Fin 5) : Fin 5 := (#[4,3,2,1,0] : Array (Fin 5))[i.val]!
private def colMove (i : Fin 5) : Fin 5 := (#[1,0,2,4,3] : Array (Fin 5))[i.val]!
private theorem tableBits : ∀ p : Cell, (!(table 30157987 (moveBoard rowMove colMove p))) = table 30191843 p := by decide +kernel
private theorem tablePull : pullTable (moveBoard rowMove colMove) (decodeT 30157987) = decodeT 30191843 := by
  ext p
  have e := tableBits p
  change ¬ ((table 30157987 (moveBoard rowMove colMove p)) = true) ↔ table 30191843 p = true
  cases h : table 30157987 (moveBoard rowMove colMove p) <;> simp_all
private theorem transport (gs : List G) (budget : gs.length ≤ 8)
    (out : decodeT 30157987 ∈ gs.foldl step free) : False := by
  have h := pulls_fold (moveBoard rowMove colMove) gs free free
    (keeps_free rowMove colMove) (decodeT 30157987) out
  rw [tablePull] at h
  exact exclude8 (gs.map (pullGate (moveBoard rowMove colMove))) (by simpa using budget) h
end PEqualNP.Outside.L_meta_69745

open PEqualNP.Outside.L_meta_69745

theorem PEqualNP.Outside.L_meta_69745 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30157987 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,result⟩
  exact transport gs len result
