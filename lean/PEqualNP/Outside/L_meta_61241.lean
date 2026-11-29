import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61241_aux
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

abbrev PtI := Fin 25
def tblMask (axis : Bool) (m : M) : Nat :=
  ((List.finRange 25).filter (fun i => bit m (if axis then (pt i.val).2 else (pt i.val).1))).foldl
    (fun a i => a + 2^i.val) 0
private theorem tblMask_ok : ∀ b : Bool, ∀ m : M, ∀ i : PtI,
    (tblMask b m).testBit i.val = bit m (if b then (pt i.val).2 else (pt i.val).1) := by decide +kernel
def tags (r c : List M) : List Nat := (r.map (tblMask false)) ++ (c.map (tblMask true))
def positivePts (n : Nat) := (List.finRange 25).filter (fun i => table n (pt i.val))
def negativePts (n : Nat) := (List.finRange 25).filter (fun i => !(table n (pt i.val)))
def survives (l : List Nat) (i j : PtI) := l.all fun m => !(m.testBit i.val) || m.testBit j.val
def forceP (l : List Nat) (ps ns : List PtI) := ps.filter fun p => ns.any (survives l p)
def forceN (l : List Nat) (ps ns : List PtI) := ns.filter fun q => ps.any (fun p => survives l p q)
def parts : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | x::xs => (parts xs).flatMap fun (a,b) => [(x::a,b),(a,x::b)]
def mayFit : Nat → List Nat → List PtI → List PtI → Bool
  | 0,l,ps,ns => (forceP l ps ns).isEmpty
  | d+1,l,ps,ns =>
    if ps.isEmpty || ns.isEmpty then true
    else if !(forceP l ps ns).isEmpty then false
    else if l.any (fun m => ps.all (fun p => m.testBit p.val) && ns.all (fun q => !(m.testBit q.val))) then true
    else (parts l).any fun (a,b) =>
      !a.isEmpty && !b.isEmpty &&
      ((mayFit d a (forceP b ps ns) ns && mayFit d b (forceP a ps ns) ns) ||
       (mayFit d a ps (forceN b ps ns) && mayFit d b ps (forceN a ps ns)))

def decode (m : Nat) : Tab := {p | m.testBit (5*p.1.val+p.2.val) = true}
private theorem pt_index : ∀ i : PtI, 5*(pt i.val).1.val+(pt i.val).2.val = i.val := by decide +kernel
private theorem pt_surj : ∀ p : Cell, ∃ i : PtI, pt i.val = p := by decide +kernel
private lemma dm (m : Nat) (i : PtI) : pt i.val ∈ decode m ↔ m.testBit i.val = true := by
  change m.testBit _ = true ↔ _
  rw [pt_index i]
private lemma dm_den (b : Bool) (m : M) : den b m = decode (tblMask b m) := by
  ext p
  obtain ⟨i,rfl⟩ := pt_surj p
  rw [dm,tblMask_ok]
  rfl
def coversTr (l : List Nat) (t : Tr) := ∀ u ∈ leaves t, ∃ m ∈ l, u = decode m
def fits (t : Tr) (ps ns : List PtI) := (∀ p ∈ ps, pt p.val ∈ tv t) ∧ (∀ q ∈ ns, pt q.val ∉ tv t)
private lemma coversTags {r c : List M} {t : Tr} (h : covers (leaves t).toFinset r.toFinset c.toFinset) :
    coversTr (tags r c) t := by
  intro u hu
  rcases h u (List.mem_toFinset.mpr hu) with ⟨m,hm,e⟩|⟨m,hm,e⟩
  · exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩),e.trans (dm_den false m)⟩
  · exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩),e.trans (dm_den true m)⟩
private lemma inheritsMask {l : List Nat} {t : Tr} (c : coversTr l t) {p q : PtI}
    (h : survives l p q = true) : pt p.val ∈ tv t → pt q.val ∈ tv t := by
  apply leaf_mono
  intro u hu hp
  obtain ⟨m,hm,rfl⟩ := c u hu
  have good := List.all_eq_true.mp h m hm
  exact (dm m q).mpr (by simpa [(dm m p).mp hp] using good)
private lemma forcedP {l : List Nat} {ps ns : List PtI} {t : Tr} (c : coversTr l t)
    (hn : ∀ q ∈ ns, pt q.val ∉ tv t) {p : PtI} (hp : p ∈ forceP l ps ns) : p ∈ ps ∧ pt p.val ∉ tv t := by
  obtain ⟨hp,h⟩ := List.mem_filter.mp hp
  obtain ⟨q,hq,h⟩ := List.any_eq_true.mp h
  exact ⟨hp,fun hpos => hn q hq (inheritsMask c h hpos)⟩
private lemma forcedN {l : List Nat} {ps ns : List PtI} {t : Tr} (c : coversTr l t)
    (hp : ∀ p ∈ ps, pt p.val ∈ tv t) {q : PtI} (hq : q ∈ forceN l ps ns) : q ∈ ns ∧ pt q.val ∈ tv t := by
  obtain ⟨hq,h⟩ := List.mem_filter.mp hq
  obtain ⟨p,hi,h⟩ := List.any_eq_true.mp h
  exact ⟨hq,inheritsMask c h (hp p hi)⟩
private lemma noForced {l : List Nat} {t : Tr} {ps ns : List PtI} (c : coversTr l t) (f : fits t ps ns) :
    (forceP l ps ns).isEmpty = true := by
  apply List.isEmpty_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨hi,h⟩ := forcedP c f.2 hp
  exact h (f.1 p hi)
private lemma parts_filter (l : List Nat) (p : Nat → Bool) :
    (l.filter p,l.filter (fun x => !(p x))) ∈ parts l := by
  induction l with
  | nil => simp [parts]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_,ih,?_⟩
    cases e : p x <;> simp [List.filter,e]
private lemma leaf_exists (t : Tr) : ∃ u, u ∈ leaves t := by
  induction t with
  | leaf u => exact ⟨u, List.mem_singleton_self _⟩
  | node _ a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    exact ⟨u,List.mem_append_left _ hu⟩
private lemma hasTags {l : List Nat} {t : Tr} (c : coversTr l t) : l.isEmpty = false := by
  obtain ⟨u,hu⟩ := leaf_exists t
  obtain ⟨m,hm,_⟩ := c u hu
  cases l <;> simp_all
private lemma split_cover {l : List Nat} {b : Bool} {t s : Tr} (c : coversTr l (.node b t s))
    (nd : (leaves (.node b t s)).Nodup) :
    ∃ a b, (a,b) ∈ parts l ∧ coversTr a t ∧ coversTr b s := by
  classical
  let pre := fun m => decide (decode m ∈ leaves t)
  refine ⟨l.filter pre,l.filter (fun m => !pre m),parts_filter l pre,?_,?_⟩
  · intro u hu
    obtain ⟨m,hm,rfl⟩ := c u (List.mem_append_left _ hu)
    exact ⟨m,List.mem_filter.mpr ⟨hm,by simpa [pre] using hu⟩,rfl⟩
  · intro u hu
    obtain ⟨m,hm,rfl⟩ := c u (List.mem_append_right _ hu)
    have dis := (List.nodup_append'.mp nd).2.2
    have hi : decode m ∉ leaves t := fun h => dis h hu
    exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [pre,hi]⟩,rfl⟩
private theorem may_sound (d : Nat) {t : Tr} {l : List Nat} {ps ns : List PtI}
    (c : coversTr l t) (f : fits t ps ns) (nd : (leaves t).Nodup) : mayFit d l ps ns = true := by
  induction d generalizing t l ps ns with
  | zero => exact noForced c f
  | succ d ih =>
    simp only [mayFit,noForced c f, Bool.not_true, Bool.false_eq_true, if_false]
    split
    · rfl
    split
    · rfl
    next hn =>
      cases t with
      | leaf u =>
        obtain ⟨m,hm,rfl⟩ := c u (List.mem_singleton_self _)
        exfalso
        apply hn
        apply List.any_eq_true.mpr
        refine ⟨m,hm,?_⟩
        simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
        exact ⟨fun p hp => (dm m p).mp (f.1 _ hp),
          fun q hq => Bool.eq_false_iff.mpr (fun h => f.2 _ hq ((dm m q).mpr h))⟩
      | node op t s =>
        obtain ⟨a,b,hab,ca,cb⟩ := split_cover c nd
        obtain ⟨da,db,_⟩ := List.nodup_append'.mp nd
        apply List.any_eq_true.mpr
        refine ⟨(a,b),hab,?_⟩
        simp only [hasTags ca,hasTags cb,Bool.not_false,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true]
        cases op
        · left
          have na (q) (h : q ∈ ns) : pt q.val ∉ tv t := fun hh => f.2 q h (Or.inl hh)
          have nb (q) (h : q ∈ ns) : pt q.val ∉ tv s := fun hh => f.2 q h (Or.inr hh)
          constructor
          · apply ih ca _ da
            exact ⟨fun p hp => (show _ ∨ _ from f.1 p (forcedP cb nb hp).1).resolve_right (forcedP cb nb hp).2,na⟩
          · apply ih cb _ db
            exact ⟨fun p hp => (show _ ∨ _ from f.1 p (forcedP ca na hp).1).resolve_left (forcedP ca na hp).2,nb⟩
        · right
          have pa (p) (h : p ∈ ps) : pt p.val ∈ tv t := (show _ ∧ _ from f.1 p h).1
          have pb (p) (h : p ∈ ps) : pt p.val ∈ tv s := (show _ ∧ _ from f.1 p h).2
          constructor
          · apply ih ca _ da
            exact ⟨pa,fun q hq hh => f.2 _ (forcedN cb pb hq).1 ⟨hh,(forcedN cb pb hq).2⟩⟩
          · apply ih cb _ db
            exact ⟨pb,fun q hq hh => f.2 _ (forcedN ca pa hq).1 ⟨(forcedN ca pa hq).2,hh⟩⟩
private theorem fit_table {t : Tr} {n : Nat} (v : tv t = {p | table n p = true}) :
    fits t (positivePts n) (negativePts n) := by
  constructor
  · intro p hp; rw [v]; exact (List.mem_filter.mp hp).2
  · intro q hq; rw [v]; have h := (List.mem_filter.mp hq).2
    simpa using h

noncomputable def before (g : G) (w : Finset Tab) :=
  insert g.1 (insert g.2.1 (w.erase (value g)))
inductive Route (R : Tab) : Nat → Finset Tab → Prop where
  | goal : Route R 0 {R}
  | skip {s w} : Route R s w → Route R (s+1) w
  | gate {s w} (g : G) (use : value g ∈ w) (fresh : value g ∉ before g w) :
      Route R s w → Route R (s+1) (before g w)
private theorem recover {R : Tab} (gs : List G) (A : Set Tab) (h : R ∈ gs.foldl step A) :
    ∃ w : Finset Tab, (∀ u ∈ w, u ∈ A) ∧ Route R gs.length w := by
  classical
  induction gs generalizing A with
  | nil => exact ⟨{R},by simpa using h,Route.goal⟩
  | cons g gs ih =>
    obtain ⟨w,hw,rt⟩ := ih (step A g) h
    by_cases all : ∀ u ∈ w, u ∈ A
    · exact ⟨w,all,rt.skip⟩
    · obtain ⟨u,hu,bad⟩ : ∃ u ∈ w, u ∉ A := by simpa using all
      obtain ⟨ha,hb,rfl⟩ := (hw u hu).resolve_left bad
      have pre : ∀ u ∈ before g w, u ∈ A := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl|h2
        · exact ha
        rcases Finset.mem_insert.mp h2 with rfl|h3
        · exact hb
        obtain ⟨hne,mem⟩ := Finset.mem_erase.mp h3
        exact (hw v mem).resolve_right (fun h => hne h.2.2)
      exact ⟨_,pre,Route.gate g hu (fun hh => bad (pre _ hh)) rt⟩
private theorem route_size {R : Tab} {s : Nat} {w : Finset Tab} (rt : Route R s w) : w.card ≤ s+1 := by
  induction rt with
  | goal => simp
  | skip h ih => omega
  | gate g use fresh h ih =>
    rename_i s w
    have e := Finset.card_erase_add_one use
    have f := Finset.card_insert_le g.2.1 (w.erase (value g))
    have k := Finset.card_insert_le g.1 (insert g.2.1 (w.erase (value g)))
    unfold before
    omega
private theorem route_sep {R : Tab} {s : Nat} {w : Finset Tab} (rt : Route R s w) : separates w R := by
  induction rt with
  | goal => intro p q hh; exact hh _ (Finset.mem_singleton_self _)
  | skip h ih => exact ih
  | gate g use fresh h ih =>
    intro p q hh
    apply ih p q
    intro u hu
    by_cases he : u = value g
    · subst u
      have ha := hh g.1 (Finset.mem_insert_self ..)
      have hb := hh g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      cases e : g.2.2 <;> simp only [value,e,if_true,if_false,Bool.false_eq_true,Set.mem_inter_iff,Set.mem_union]
      · exact fun hp => hp.imp ha hb
      · exact fun hp => ⟨ha hp.1,hb hp.2⟩
    · exact hh u (by simp [before,he,hu])

def wrVal (op : Bool) (a b : Nat) := if op then a &&& b else a ||| b
private theorem wr_eval (op : Bool) (a b : Nat) :
    decode (wrVal op a b) = (if op then decode a ∩ decode b else decode a ∪ decode b) := by
  ext p
  cases op <;> simp [decode,wrVal,Nat.testBit_and,Nat.testBit_or]
noncomputable def reps (l : List Nat) : Finset Tab := l.toFinset.image decode
private lemma mem_reps {u : Tab} {l : List Nat} : u ∈ reps l ↔ ∃ x ∈ l, decode x = u := by
  simp [reps]
def keepRest (l : List Nat) (a b : Nat) := l.filter (fun x => x != a && x != b)
def inserted (v a b : Nat) (rest : List Nat) (ka kb : Bool) :=
  v :: (if ka then [a] else []) ++ (if kb then [b] else []) ++ rest
private theorem simulate_undo {g : G} {w : Finset Tab} {l : List Nat} (e : before g w = reps l)
    (nd : (l.map decode).Nodup) (hu : value g ∈ w) (fresh : value g ∉ before g w) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ ∃ ka kb : Bool,
      let n := inserted (wrVal g.2.2 a b) a b (keepRest l a b) ka kb
      w = reps n ∧ (n.map decode).Nodup := by
  classical
  obtain ⟨a,ha,ea⟩ := mem_reps.mp (by rw [← e]; exact Finset.mem_insert_self ..)
  obtain ⟨b,hb,eb⟩ := mem_reps.mp (by rw [← e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have ev : decode (wrVal g.2.2 a b) = value g := by rw [wr_eval,ea,eb]; rfl
  have ne : g.1 ≠ g.2.1 := by
    intro h
    have h' : value g = g.1 := by cases h0 : g.2.2 <;> simp [value,h0,h]
    exact fresh (h' ▸ Finset.mem_insert_self ..)
  have nab : a ≠ b := fun h => ne (ea.symm.trans (h ▸ eb))
  have inj : ∀ x ∈ l, ∀ y ∈ l, decode x = decode y → x = y := by
    exact (List.nodup_map_iff_inj_on (d := (List.Nodup.of_map _ nd))).mp nd
  let rest := keepRest l a b
  have restSub (x) (hx : x ∈ rest) : x ∈ l := (List.mem_filter.mp hx).1
  have restNe (x) (hx : x ∈ rest) : x ≠ a ∧ x ≠ b := by simpa [keepRest,rest] using (List.mem_filter.mp hx).2
  have restmem (u : Tab) : u ∈ reps rest ↔ u ∈ w ∧ u ≠ g.1 ∧ u ≠ g.2.1 ∧ u ≠ value g := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_reps.mp h
      have hi : decode x ∈ before g w := e ▸ mem_reps.mpr ⟨x,restSub x hx,rfl⟩
      have xa : decode x ≠ g.1 := fun h => (restNe x hx).1 (inj _ (restSub _ hx) _ ha (h.trans ea.symm))
      have xb : decode x ≠ g.2.1 := fun h => (restNe x hx).2 (inj _ (restSub _ hx) _ hb (h.trans eb.symm))
      have hv := (Finset.mem_erase.mp ((Finset.mem_insert.mp ((Finset.mem_insert.mp hi).resolve_left xa)).resolve_left xb))
      exact ⟨hv.2,xa,xb,hv.1⟩
    · rintro ⟨h,xa,xb,xv⟩
      have pre : u ∈ before g w := by simp [before,xv,h]
      obtain ⟨x,hx,rfl⟩ := mem_reps.mp (e ▸ pre)
      exact mem_reps.mpr ⟨x,List.mem_filter.mpr ⟨hx,by
        have hxa : x ≠ a := fun h => xa (h ▸ ea)
        have hxb : x ≠ b := fun h => xb (h ▸ eb)
        simp [hxa,hxb]⟩,rfl⟩
  have restNd : (rest.map decode).Nodup := (List.Sublist.map _ (List.filter_sublist ..)).nodup nd
  have remN (v : Tab) : v ∈ rest.map decode ↔ v ∈ reps rest := by simp [reps]
  refine ⟨a,ha,b,hb,nab,decide (g.1 ∈ w),decide (g.2.1 ∈ w),?_⟩
  have imp1 : value g ≠ g.1 := fun he => fresh (he ▸ Finset.mem_insert_self ..)
  have imp2 : value g ≠ g.2.1 := fun he => fresh (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have rA : g.1 ∉ rest.map decode := fun hh => (restmem _ |>.mp ((remN _).mp hh)).2.1 rfl
  have rB : g.2.1 ∉ rest.map decode := fun hh => (restmem _ |>.mp ((remN _).mp hh)).2.2.1 rfl
  have rV : value g ∉ rest.map decode := fun hh => (restmem _ |>.mp ((remN _).mp hh)).2.2.2 rfl
  have rep_cons (x : Nat) (xs : List Nat) : reps (x::xs) = insert (decode x) (reps xs) := by simp [reps]
  by_cases h1 : g.1 ∈ w <;> by_cases h2 : g.2.1 ∈ w
  all_goals
    constructor
    · ext u
      simp only [inserted, h1,h2,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,List.nil_append,List.cons_append,
        rep_cons,ev,ea,eb,Finset.mem_insert]
      change _ ↔ _
      rw [show keepRest l a b = rest from rfl,restmem]
      grind only
    · simp [inserted,h1,h2,show keepRest l a b = rest from rfl,ev,ea,eb,restNd,rA,rB,rV,ne,imp1,imp2]


private theorem repl_both (t z : Tr) (u v : Tab) : v ∈ leaves (rep u z t) ↔
    (v ∈ leaves t ∧ v ≠ u) ∨ (u ∈ leaves t ∧ v ∈ leaves z) := by
  classical
  induction t with
  | leaf a =>
    by_cases e : a = u
    · subst a; simp [leaves,rep]
    · simp [leaves,rep,e,Ne.symm e]; rintro rfl; exact e
  | node op a b ha hb =>
    change v ∈ leaves (rep u z a) ++ leaves (rep u z b) ↔ _
    simp only [List.mem_append,ha,hb]
    change _ ↔ (v ∈ leaves a ++ leaves b ∧ _) ∨ (u ∈ leaves a ++ leaves b ∧ _)
    simp only [List.mem_append]
    tauto
private theorem tight_tree {R : Tab} {s : Nat} {w : Finset Tab} (rt : Route R s w) (tight : s+1 ≤ w.card) :
    ∃ t : Tr, tv t = R ∧ (leaves t).toFinset = w ∧ (leaves t).Nodup := by
  classical
  induction rt with
  | goal => exact ⟨.leaf R,rfl,by simp [leaves],by simp [leaves]⟩
  | skip h ih => have := route_size h; omega
  | gate g use fresh h ih =>
    rename_i s w
    have q := Finset.card_erase_add_one use
    have a := Finset.card_insert_le g.2.1 (w.erase (value g))
    have b := Finset.card_insert_le g.1 (insert g.2.1 (w.erase (value g)))
    change s+1+1 ≤ (insert g.1 (insert g.2.1 (w.erase (value g)))).card at tight
    obtain ⟨t,val,eq,nd⟩ := ih (by omega)
    let u := value g
    let z := Tr.node g.2.2 (.leaf g.1) (.leaf g.2.1)
    have zu : tv z = u := rfl
    have mem : u ∈ leaves t := List.mem_toFinset.mp (eq ▸ use)
    have count := List.nodup_iff_count_eq_one.mp nd u mem
    have leq : (leaves (rep u z t)).toFinset = before g w := by
      ext x
      simp only [List.mem_toFinset,repl_both,mem,true_and]
      have ew : x ∈ leaves t ↔ x ∈ w := by rw [← eq,List.mem_toFinset]
      simp only [ew, before, Finset.mem_insert,Finset.mem_erase]
      change (_ ∧ _) ∨ x ∈ [g.1,g.2.1] ↔ _
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      tauto
    refine ⟨rep u z t,(rep_val t z u zu).trans val,leq,nodup_of_le _ ?_⟩
    have length := repl_len t z u
    have zl : (leaves z).length = 2 := rfl
    rw [count,zl] at length
    have lc : (leaves t).length = w.card := by rw [← eq,List.toFinset_card_of_nodup nd]
    have cap := route_size h
    rw [leq]; unfold before;omega

abbrev fullPairs : Nat := 2^625-1
def fieldsOK (x : Nat) := ∀ p q : PtI,
  x.testBit (25*p.val+q.val) = x.testBit q.val ∧ x.testBit (625+(25*p.val+q.val)) = x.testBit p.val
def oneCov (v : Nat) := (v >>> 625) &&& (fullPairs ^^^ v)
def unions : List Nat → Nat | [] => 0 | x::xs => oneCov x ||| unions xs
private theorem field_op {a b : Nat} (ha : fieldsOK a) (hb : fieldsOK b) (op : Bool) : fieldsOK (wrVal op a b) := by
  intro p q
  cases op <;> simp [wrVal,Nat.testBit_and,Nat.testBit_or,(ha p q).1,(ha p q).2,(hb p q).1,(hb p q).2]
private lemma ins_fields {l : List Nat} (h : ∀ x ∈ l, fieldsOK x) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (op ka kb) :
    ∀ x ∈ inserted (wrVal op a b) a b (keepRest l a b) ka kb, fieldsOK x := by
  intro x hx
  cases ka <;> cases kb <;> simp [inserted,keepRest] at hx <;>
    first | grind only [field_op] | aesop
private theorem bit_unions (l : List Nat) (j : Nat) :
    (unions l).testBit j = true ↔ ∃ x ∈ l, (oneCov x).testBit j = true := by
  induction l with
  | nil => simp [unions]
  | cons x xs ih => simp [unions,Nat.testBit_or,ih]
private lemma cov_survives {R : Tab} {D : Nat} (small : D < 2^625)
    (domain : ∀ p q : PtI, D.testBit (25*p.val+q.val) = true → pt p.val ∈ R ∧ pt q.val ∉ R)
    {l : List Nat} (f : ∀ x ∈ l, fieldsOK x) (sep : separates (reps l) R) : D &&& unions l = D := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : D.testBit j = true
  · have lt : j < 625 := by
      by_contra! ge
      have z := Nat.testBit_lt_two_pow (i := j) (x := D) (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) ge))
      simp_all
    let p : PtI := ⟨j/25,by omega⟩
    let q : PtI := ⟨j%25,by omega⟩
    have key : 25*p.val+q.val = j := by dsimp [p,q];omega
    obtain ⟨yes,no⟩ := domain p q (key ▸ hj)
    have fail : ¬ (∀ u ∈ reps l, pt p.val ∈ u → pt q.val ∈ u) := fun h => no (sep _ _ h yes)
    classical
    push_neg at fail
    obtain ⟨u,hu,hp,hq⟩ := fail
    obtain ⟨x,hx,rfl⟩ := mem_reps.mp hu
    have aa := (f _ hx p q).1
    have bb := (f _ hx p q).2
    rw [key] at aa bb
    have yp := (dm x p).mp hp
    have nq := Bool.eq_false_iff.mpr (fun h => hq ((dm x q).mpr h))
    have bit : (unions l).testBit j = true := (bit_unions l j).mpr ⟨x,hx,by
      simp [oneCov,fullPairs,Nat.testBit_and,Nat.testBit_xor,aa,bb,yp,nq,lt]⟩
    simp [hj,bit]
  · simp [Bool.eq_false_iff.mpr hj]
def testGoal (n x : Nat) := (List.finRange 25).all (fun i => x.testBit i.val == table n (pt i.val))
def live : Nat → Nat → Nat → List Nat → Bool
  | n,_,0,l => l.any (testGoal n)
  | n,D,d+1,l => decide (l.length ≤ d+2) && ((D &&& unions l) == D) &&
    ((decide (l.length ≤ d+1) && live n D d l) || l.any (fun a => l.any (fun b =>
      a != b && [false,true].any (fun op =>
        let v := wrVal op a b
        let rest := keepRest l a b
        [false,true].any (fun ka => [false,true].any (fun kb =>
          let next := inserted v a b rest ka kb
          decide (next.length ≤ d+1) && live n D d next))))))
private lemma ls_card (l : List Nat) (nd : (l.map decode).Nodup) : (reps l).card = l.length := by
  have he : reps l = (l.map decode).toFinset := by ext u;simp [reps]
  simpa [he] using List.toFinset_card_of_nodup nd
private theorem live_sound (n D : Nat) (small : D < 2^625) (domain : ∀ p q : PtI, D.testBit (25*p.val+q.val) = true →
    pt p.val ∈ decode n ∧ pt q.val ∉ decode n) {s : Nat} {w : Finset Tab} (rt : Route (decode n) s w)
    (l : List Nat) (e : w = reps l) (nd : (l.map decode).Nodup) (ok : ∀ x ∈ l, fieldsOK x) : live n D s l = true := by
  induction rt generalizing l with
  | goal =>
    have mem : decode n ∈ reps l := e ▸ Finset.mem_singleton_self _
    obtain ⟨x,hx,eq⟩ := mem_reps.mp mem
    refine List.any_eq_true.mpr ⟨x,hx,List.all_eq_true.mpr ?_⟩
    intro i hi
    have hi' := Set.ext_iff.mp eq (pt i.val)
    simpa [dm,table,pt_index] using hi'
  | skip rt ih =>
    have sz := route_size rt
    rw [e,ls_card _ nd] at sz
    have sep := cov_survives small domain ok (e ▸ route_sep rt)
    change (_ && _ && (_ || _)) = true
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at *
    exact ⟨⟨by omega,sep⟩,Or.inl ⟨sz,ih l e nd ok⟩⟩
  | gate g use fresh rt ih =>
    rename_i d w
    have entire := Route.gate g use fresh rt
    have sz := route_size entire
    rw [e,ls_card _ nd] at sz
    have sep := cov_survives small domain ok (e ▸ route_sep entire)
    obtain ⟨a,ha,b,hb,ne,ka,kb,eq,nd'⟩ := simulate_undo e nd use fresh
    let next := inserted (wrVal g.2.2 a b) a b (keepRest l a b) ka kb
    have cap := route_size rt
    rw [eq,ls_card _ nd'] at cap
    have result :=  ih next eq nd' (ins_fields ok ha hb _ _ _)
    have memB (v : Bool) : v ∈ [false,true] := by cases v <;> simp
    change (_ && _ && (_ || _)) = true
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,List.any_eq_true,bne_iff_ne]
    exact ⟨⟨sz,sep⟩,Or.inr ⟨a,ha,b,hb,ne,g.2.2,memB _,ka,memB _,kb,memB _,cap,result⟩⟩

def maskKey : List M → Nat | [] => 0 | x::xs => 2^x.val ||| maskKey xs
private lemma bit_key (l : List M) (x : M) : (maskKey l).testBit x.val = true ↔ x ∈ l := by
  induction l with
  | nil => simp [maskKey]
  | cons y ys ih => simp only [maskKey,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]; grind only [Fin.ext]
private lemma key_eq {a b : List M} (e : maskKey a = maskKey b) : a.toFinset = b.toFinset := by
  ext m
  simp only [List.mem_toFinset,← bit_key,e]
def exactScan (cs : List (List M)) (keys : List Nat) : Nat → List M → Bool
  | d,s =>
    let miss := missing cs s
    (miss.isSome || keys.contains (maskKey s)) &&
    (match d with
     | 0 => true
     | k+1 => (miss.getD ((List.finRange 32).filter (fun x => !s.contains x))).all (fun x => exactScan cs keys k (x::s)))
private lemma scan_exact (cs can : List (List M)) (A : Finset M) (hit : hits A cs) (d : Nat) (seen : List M)
    (hs : ∀ x ∈ seen, x ∈ A) (cap : A.card ≤ seen.toFinset.card+d)
    (ok : exactScan cs (can.map maskKey) d seen = true) : ∃ v ∈ can, v.toFinset = A := by
  classical
  have sub : seen.toFinset ⊆ A := fun x hx => hs x (List.mem_toFinset.mp hx)
  by_cases eq : seen.toFinset = A
  · have miss : missing cs seen = none := by
      cases h : missing cs seen with
      | none => rfl
      | some v =>
        obtain ⟨hc,no⟩ := found h
        obtain ⟨x,hx,ha⟩ := hit v hc
        exact False.elim (no x hx (List.mem_toFinset.mp (eq ▸ ha)))
    have has : (can.map maskKey).contains (maskKey seen) = true := by
      unfold exactScan at ok
      have h := (Bool.and_eq_true_iff.mp ok).1
      simpa [miss] using h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp has)
    exact ⟨v,hv,(key_eq e).trans eq⟩
  · cases d with
    | zero =>
      have := Finset.eq_of_subset_of_card_le sub (by omega)
      contradiction
    | succ d =>
      let m := missing cs seen
      have step : (m.getD ((List.finRange 32).filter (fun x => !seen.contains x))).all
          (fun x => exactScan cs (can.map maskKey) d (x::seen)) = true := by
        unfold exactScan at ok; exact (Bool.and_eq_true_iff.mp ok).2
      have pick : ∃ x ∈ m.getD ((List.finRange 32).filter (fun x => !seen.contains x)), x ∈ A ∧ x ∉ seen := by
        cases h : missing cs seen with
        | none =>
          obtain ⟨x,ha,hx⟩ : ∃ x ∈ A, x ∉ seen.toFinset := by
            by_contra! bad
            exact eq (Finset.Subset.antisymm sub bad)
          exact ⟨x,by simp_all [m],ha,by simpa using hx⟩
        | some v =>
          obtain ⟨hv,miss⟩ := found h
          obtain ⟨x,hx,ha⟩ := hit v hv
          exact ⟨x,by simpa [m,h] using hx,ha,miss x hx⟩
      obtain ⟨x,hx,ha,hn⟩ := pick
      have hs' : ∀ y ∈ x::seen, y ∈ A := by simpa [ha] using hs
      have hn' : x ∉ seen.toFinset := by simpa using hn
      have cap' : A.card ≤ (x::seen).toFinset.card+d := by simp only [List.toFinset_cons,Finset.card_insert_of_notMem hn']; omega
      exact scan_exact cs can A hit d (x::seen) hs' cap' (List.all_eq_true.mp step x hx)
termination_by d

def leafCodes (f : Bool → M → Nat) (r c : List M) := r.map (f false) ++ c.map (f true)
private theorem root_repr {P : Finset Tab} {r c : List M} {f : Bool → M → Nat}
    (spec : ∀ b m, decode (f b m) = den b m) (cov : covers P r.toFinset c.toFinset)
    (hr : r.Nodup) (hc : c.Nodup) (cap : r.toFinset.card+c.toFinset.card ≤ P.card) :
    P = reps (leafCodes f r c) ∧ ((leafCodes f r c).map decode).Nodup ∧ P.card = r.length+c.length := by
  classical
  let l := leafCodes f r c
  have sub : P ⊆ reps l := by
    intro u hu
    rcases cov u hu with ⟨m,hm,rfl⟩|⟨m,hm,rfl⟩
    · exact mem_reps.mpr ⟨f false m,List.mem_append_left _ (List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩),spec ..⟩
    · exact mem_reps.mpr ⟨f true m,List.mem_append_right _ (List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩),spec ..⟩
  have size := Finset.card_image_le (f := decode) (s := l.toFinset)
  have lens : l.length = r.length+c.length := by simp [l,leafCodes]
  rw [List.toFinset_card_of_nodup hr,List.toFinset_card_of_nodup hc] at cap
  have hl := List.toFinset_card_le l
  change (reps l).card ≤ _ at size
  have e : P = reps l := Finset.eq_of_subset_of_card_le sub (by omega)
  have eq : (l.map decode).toFinset = reps l := by ext;simp [reps]
  have m : (l.map decode).Nodup := nodup_of_le _ (by rw [eq,← e,List.length_map];omega)
  have same := congrArg Finset.card e
  exact ⟨e,m,by omega⟩
private lemma route_pad {s : Nat} {P : Finset Tab} {R : Tab} (rt : Route R s P) (k : Nat) : Route R (s+k) P := by
  induction k with
  | zero => exact rt
  | succ k h => exact h.skip
def verifyPair (n D : Nat) (f : Bool → M → Nat) (r c : List M) (x : Nat) : Bool :=
  if r.length+c.length > 7 then true else if r.length+c.length < 7 then !(live n D 6 (leafCodes f r c))
  else if x=0 then !(mayFit 4 (tags r c) (positivePts n) (negativePts n)) else valid n r c x
private theorem finish_six (n D : Nat) (f : Bool → M → Nat) (rows cols : List (List M))
    (small : D < 2^625)
    (domain : ∀ p q : PtI, D.testBit (25*p.val+q.val) = true → pt p.val ∈ decode n ∧ pt q.val ∉ decode n)
    (goodf : ∀ b m, fieldsOK (f b m)) (spec : ∀ b m, decode (f b m) = den b m)
    (rmin : scan (clauses n false) [] 2 [] = true) (cmin : scan (clauses n true) [] 2 [] = true)
    (rall : exactScan (clauses n false) (rows.map maskKey) 4 [] = true)
    (call : exactScan (clauses n true) (cols.map maskKey) 4 [] = true)
    (rn : ∀ v ∈ rows, List.Nodup v) (cn : ∀ v ∈ cols, List.Nodup v)
    (ok : ∀ r ∈ rows, ∀ c ∈ cols, ∃ x, verifyPair n D f r c x = true)
    (gs : List G) (len : gs.length ≤ 6) (out : decode n ∈ gs.foldl step free) : False := by
  classical
  obtain ⟨P,freeP,rt₀⟩ := recover gs free out
  have rt : Route (decode n) 6 P := by simpa only [Nat.add_sub_of_le len] using route_pad rt₀ (6-gs.length)
  obtain ⟨A,B,hc,cov⟩ := get_families P freeP
  have sep := route_sep rt
  have hitA : hits A (clauses n false) := forces_hits cov sep false
  have hitB : hits B (clauses n true) := forces_hits cov sep true
  have min3 {cs : List (List M)} {U : Finset M} (hit : hits U cs) (ss : scan cs [] 2 []=true) : 3 ≤ U.card := by
    by_contra! h
    obtain ⟨v,X,_⟩ := completeness cs [] U hit 2 [] (by simp) (by simp;omega) ss
    exact List.not_mem_nil X
  have a := min3 hitA rmin
  have b := min3 hitB cmin
  have sz := route_size rt
  obtain ⟨r,hr,er⟩ := scan_exact _ rows A hitA 4 [] (by simp) (by simp;omega) rall
  obtain ⟨c,hm,ec⟩ := scan_exact _ cols B hitB 4 [] (by simp) (by simp;omega) call
  rw [← er,← ec] at cov hc
  obtain ⟨eq,nd,card⟩ := root_repr spec cov (rn r hr) (cn c hm) hc
  obtain ⟨x,hx⟩ := ok r hr c hm
  have cap : ¬ r.length+c.length>7 := by omega
  simp only [verifyPair,if_neg cap] at hx
  by_cases loose : r.length+c.length<7
  · rw [if_pos loose] at hx
    have validF : ∀ v ∈ leafCodes f r c, fieldsOK v := by
      intro v hv
      rcases List.mem_append.mp hv with hv|hv <;> obtain ⟨m,_,rfl⟩ := List.mem_map.mp hv <;> exact goodf _ _
    have yes := live_sound n D small domain rt _ eq nd validF
    simp [yes] at hx
  · obtain ⟨t,vt,leaf,dt⟩ := tight_tree rt (by omega)
    rw [← leaf] at cov
    rw [if_neg loose] at hx
    by_cases z : x=0
    · have yes := may_sound 4 (coversTags cov) (fit_table vt) dt
      simp [z,yes] at hx
    · have v : valid n r c x = true := by simpa [z] using hx
      exact impossible_at vt dt cov v


private def enc : Array Nat := #[0x0,0x3ffffffffffffffffffffffffffffffe00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f,0x7ffffffffffffffffffffffffffffffc00000000000000000000000000000000003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e0,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff,0xfffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00,0xfffffffffffffffffffffffffffffff80000000000000000000000000000003ffffffffffffffffffffffffffffffe007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff,0x1fffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f8000,0x1fffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffe0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f,0x1fffffffffffffffffffffffffffffff00000000000000000000000000000007ffffffffffffffffffffffffffffffc00000000000000000000000000000000f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e0,0x1fffffffffffffffffffffffffffffff00000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc00,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000003ffffffffffffffffffffffffffffffe0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f,0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe0,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff,0x3ffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000,0x3ffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001f,0x3ffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffc0000000000000000000000000000001f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0,0x3ffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003ff,0x3ffffffffffffffffffffffffffffffe0000000000000000000000000000000fffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000001f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00f83e007c1f003e0f801f07c00,0x3ffffffffffffffffffffffffffffffe0000000000000000000000000000000fffffffffffffffffffffffffffffff80000000000000000000000000000003ffffffffffffffffffffffffffffffff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1f,0x3ffffffffffffffffffffffffffffffe0000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000001f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0,0x3ffffffffffffffffffffffffffffffe0000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07fff,0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000ffc0007fe0003ff0001ff8000,0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801f,0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000007ffffffffffffffffffffffffffffffc0000000000000000000000000000001ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0ffc1f07fe0f83ff07c1ff83e0,0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ff,0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000001fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00fffe007fff003fff801fffc00,0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000003ffffffffffffffffffffffffffffffffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1f,0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000001ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0fffff07ffff83ffffc1ffffe0,0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x3fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421,0x7fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc000000210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842,0x7fffffffffffe0000000000000000003ffffffffffff0000000000000000001ffffffffffff8000000000000000000ffffffffffffc0000000000000000007fffffffffffe318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c63,0xffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff8000000000000421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084,0xffffff8000003fffffe0000000000007fffffc000001ffffff0000000000003fffffe000000ffffff8000000000001ffffff0000007fffffc000000000000ffffff8000003fffffe5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5,0xffffffffffffc0000000000000000007fffffffffffe0000000000000000003ffffffffffff0000000000000000001ffffffffffff8000000000000000000ffffffffffffc0000006318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6,0xffffffffffffffffffe0000000000007ffffffffffffffffff0000000000003ffffffffffffffffff8000000000001ffffffffffffffffffc000000000000ffffffffffffffffffe739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7,0x1ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108,0x1ffffff0000000000003fffffe000000ffffff8000000000001ffffff0000007fffffc000000000000ffffff8000003fffffe0000000000007fffffc000001ffffff0000000000003fffffe94a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a529,0x1ffffff0000007fffffc000000000000ffffff8000003fffffe0000000000007fffffc000001ffffff0000000000003fffffe000000ffffff8000000000001ffffff0000007fffffc000000a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a,0x1ffffff0000007fffffffffffe000000ffffff8000003ffffffffffff0000007fffffc000001ffffffffffff8000003fffffe000000ffffffffffffc000001ffffff0000007fffffffffffeb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b,0x1ffffffffffff8000000000000000000ffffffffffffc0000000000000000007fffffffffffe0000000000000000003ffffffffffff0000000000000000001ffffffffffff8000000000000c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c,0x1ffffffffffff8000003fffffe000000ffffffffffffc000001ffffff0000007fffffffffffe000000ffffff8000003ffffffffffff0000007fffffc000001ffffffffffff8000003fffffed6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad,0x1ffffffffffffffffffc000000000000ffffffffffffffffffe0000000000007ffffffffffffffffff0000000000003ffffffffffffffffff8000000000001ffffffffffffffffffc000000e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce,0x1ffffffffffffffffffffffffe000000fffffffffffffffffffffffff0000007ffffffffffffffffffffffff8000003ffffffffffffffffffffffffc000001ffffffffffffffffffffffffef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef,0x3fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210,0x3fffffe0000000000000000003ffffffffffff0000000000000000001ffffffffffff8000000000000000000ffffffffffffc0000000000000000007fffffffffffe0000000000000000003ffffff18c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c631,0x3fffffe0000000000007fffffc000001ffffff0000000000003fffffe000000ffffff8000000000001ffffff0000007fffffc000000000000ffffff8000003fffffe0000000000007fffffc000001294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52,0x3fffffe0000000000007ffffffffffffffffff0000000000003ffffffffffffffffff8000000000001ffffffffffffffffffc000000000000ffffffffffffffffffe0000000000007ffffffffffff39ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce73,0x3fffffe000000ffffff8000000000001ffffff0000007fffffc000000000000ffffff8000003fffffe0000000000007fffffc000001ffffff0000000000003fffffe000000ffffff80000000000014a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294,0x3fffffe000000ffffff8000003ffffffffffff0000007fffffc000001ffffffffffff8000003fffffe000000ffffffffffffc000001ffffff0000007fffffffffffe000000ffffff8000003ffffff5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5,0x3fffffe000000ffffffffffffc000001ffffff0000007fffffffffffe000000ffffff8000003ffffffffffff0000007fffffc000001ffffffffffff8000003fffffe000000ffffffffffffc0000016b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6,0x3fffffe000000fffffffffffffffffffffffff0000007ffffffffffffffffffffffff8000003ffffffffffffffffffffffffc000001ffffffffffffffffffffffffe000000fffffffffffffffffff7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7,0x3ffffffffffff0000000000000000001ffffffffffff8000000000000000000ffffffffffffc0000000000000000007fffffffffffe0000000000000000003ffffffffffff00000000000000000018c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318,0x3ffffffffffff0000000000003ffffffffffffffffff8000000000001ffffffffffffffffffc000000000000ffffffffffffffffffe0000000000007ffffffffffffffffff0000000000003ffffff9ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739,0x3ffffffffffff0000007fffffc000001ffffffffffff8000003fffffe000000ffffffffffffc000001ffffff0000007fffffffffffe000000ffffff8000003ffffffffffff0000007fffffc000001ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,0x3ffffffffffff0000007ffffffffffffffffffffffff8000003ffffffffffffffffffffffffc000001ffffffffffffffffffffffffe000000fffffffffffffffffffffffff0000007ffffffffffffbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7b,0x3ffffffffffffffffff8000000000001ffffffffffffffffffc000000000000ffffffffffffffffffe0000000000007ffffffffffffffffff0000000000003ffffffffffffffffff8000000000001ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739c,0x3ffffffffffffffffff8000003ffffffffffffffffffffffffc000001ffffffffffffffffffffffffe000000fffffffffffffffffffffffff0000007ffffffffffffffffffffffff8000003ffffffdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bd,0x3ffffffffffffffffffffffffc000001ffffffffffffffffffffffffe000000fffffffffffffffffffffffff0000007ffffffffffffffffffffffff8000003ffffffffffffffffffffffffc000001ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde,0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]
private def code (i : Nat) := enc[i]!
private def targD : Nat := 0x886fbe000000221bef910df7c886fbe000000221bef910df7c886fbe4437df0000000000000886fbe0000000000000000000000000000000221bef80000000000000000000000000000000886fbe

private def tabCode (b : Bool) (m : M) := code (if b then 32+m.val else m.val)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem dsmall : targD < 2^625 := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem domain_ok : ∀ p q : PtI, targD.testBit (25*p.val+q.val) = true → pt p.val ∈ decode 24612929 ∧ pt q.val ∉ decode 24612929 := by
  change ∀ p q : PtI, _ → (Nat.testBit 24612929 (5*(pt p.val).1.val+(pt p.val).2.val) = true) ∧ ¬(Nat.testBit 24612929 (5*(pt q.val).1.val+(pt q.val).2.val) = true)
  decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww0 : fieldsOK (tabCode false 0) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww1 : fieldsOK (tabCode false 1) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww2 : fieldsOK (tabCode false 2) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww3 : fieldsOK (tabCode false 3) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww4 : fieldsOK (tabCode false 4) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww5 : fieldsOK (tabCode false 5) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww6 : fieldsOK (tabCode false 6) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww7 : fieldsOK (tabCode false 7) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww8 : fieldsOK (tabCode false 8) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww9 : fieldsOK (tabCode false 9) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww10 : fieldsOK (tabCode false 10) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww11 : fieldsOK (tabCode false 11) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww12 : fieldsOK (tabCode false 12) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww13 : fieldsOK (tabCode false 13) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww14 : fieldsOK (tabCode false 14) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww15 : fieldsOK (tabCode false 15) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww16 : fieldsOK (tabCode false 16) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww17 : fieldsOK (tabCode false 17) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww18 : fieldsOK (tabCode false 18) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww19 : fieldsOK (tabCode false 19) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww20 : fieldsOK (tabCode false 20) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww21 : fieldsOK (tabCode false 21) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww22 : fieldsOK (tabCode false 22) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww23 : fieldsOK (tabCode false 23) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww24 : fieldsOK (tabCode false 24) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww25 : fieldsOK (tabCode false 25) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww26 : fieldsOK (tabCode false 26) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww27 : fieldsOK (tabCode false 27) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww28 : fieldsOK (tabCode false 28) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww29 : fieldsOK (tabCode false 29) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww30 : fieldsOK (tabCode false 30) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rww31 : fieldsOK (tabCode false 31) := by unfold fieldsOK; decide +kernel
private theorem rwwell (m : M) : fieldsOK (tabCode false m) := by
  fin_cases m <;> first | exact rww0 | exact rww1 | exact rww2 | exact rww3 | exact rww4 | exact rww5 | exact rww6 | exact rww7 | exact rww8 | exact rww9 | exact rww10 | exact rww11 | exact rww12 | exact rww13 | exact rww14 | exact rww15 | exact rww16 | exact rww17 | exact rww18 | exact rww19 | exact rww20 | exact rww21 | exact rww22 | exact rww23 | exact rww24 | exact rww25 | exact rww26 | exact rww27 | exact rww28 | exact rww29 | exact rww30 | exact rww31
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw0 : fieldsOK (tabCode true 0) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw1 : fieldsOK (tabCode true 1) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw2 : fieldsOK (tabCode true 2) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw3 : fieldsOK (tabCode true 3) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw4 : fieldsOK (tabCode true 4) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw5 : fieldsOK (tabCode true 5) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw6 : fieldsOK (tabCode true 6) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw7 : fieldsOK (tabCode true 7) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw8 : fieldsOK (tabCode true 8) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw9 : fieldsOK (tabCode true 9) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw10 : fieldsOK (tabCode true 10) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw11 : fieldsOK (tabCode true 11) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw12 : fieldsOK (tabCode true 12) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw13 : fieldsOK (tabCode true 13) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw14 : fieldsOK (tabCode true 14) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw15 : fieldsOK (tabCode true 15) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw16 : fieldsOK (tabCode true 16) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw17 : fieldsOK (tabCode true 17) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw18 : fieldsOK (tabCode true 18) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw19 : fieldsOK (tabCode true 19) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw20 : fieldsOK (tabCode true 20) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw21 : fieldsOK (tabCode true 21) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw22 : fieldsOK (tabCode true 22) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw23 : fieldsOK (tabCode true 23) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw24 : fieldsOK (tabCode true 24) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw25 : fieldsOK (tabCode true 25) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw26 : fieldsOK (tabCode true 26) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw27 : fieldsOK (tabCode true 27) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw28 : fieldsOK (tabCode true 28) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw29 : fieldsOK (tabCode true 29) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw30 : fieldsOK (tabCode true 30) := by unfold fieldsOK; decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem clw31 : fieldsOK (tabCode true 31) := by unfold fieldsOK; decide +kernel
private theorem clwell (m : M) : fieldsOK (tabCode true m) := by
  fin_cases m <;> first | exact clw0 | exact clw1 | exact clw2 | exact clw3 | exact clw4 | exact clw5 | exact clw6 | exact clw7 | exact clw8 | exact clw9 | exact clw10 | exact clw11 | exact clw12 | exact clw13 | exact clw14 | exact clw15 | exact clw16 | exact clw17 | exact clw18 | exact clw19 | exact clw20 | exact clw21 | exact clw22 | exact clw23 | exact clw24 | exact clw25 | exact clw26 | exact clw27 | exact clw28 | exact clw29 | exact clw30 | exact clw31
private theorem well (b : Bool) (m : M) : fieldsOK (tabCode b m) := by cases b <;> first | exact rwwell _ | exact clwell _
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem spec_test : ∀ b : Bool, ∀ m : M, ∀ p : PtI, (tabCode b m).testBit p.val = bit m (if b then (pt p.val).2 else (pt p.val).1) := by decide +kernel
private theorem f_spec (b : Bool) (m : M) : decode (tabCode b m) = den b m := by
  ext p; obtain ⟨i,rfl⟩ := pt_surj p; rw [dm,spec_test]; rfl
private theorem exact_first {cs : List (List M)} {keys : List Nat} {cl : List M} (h : missing cs [] = some cl)
    (k : cl.all (fun m => exactScan cs keys 3 [m]) = true) : exactScan cs keys 4 [] = true := by
  unfold exactScan
  rw [h]
  exact k
private theorem check_layers {f : List M → List M → Nat → Bool} {roots : List (List M)}
    {blocks : List (List (List M))} {grid : List (List (List Nat))}
    (h : zipOK (fun a g => zipOK (fun b codes => zipOK (f a) b codes) blocks g) roots grid = true) :
    ∀ a ∈ roots, ∀ b ∈ blocks.flatten, ∃ x, f a b x = true := by
  intro a ha b hb
  obtain ⟨blk,hblk,hb⟩ := List.mem_flatten.mp hb
  obtain ⟨g,_,hg⟩ := zip_sound h a ha
  obtain ⟨v,_,hv⟩ := zip_sound hg blk hblk
  obtain ⟨x,_,hx⟩ := zip_sound hv b hb
  exact ⟨x,hx⟩
private def rS : List (List M) := [[9,18,28],[9,20,26],[10,17,28],[10,20,25],[12,17,26],[12,18,25]]
private def rSS : List (List (List M)) := [rS]
private def r0 : List (List M) := [[0,9,18,28],[0,9,20,26],[0,10,17,28],[0,10,20,25],[0,12,17,26],[0,12,18,25],[1,8,18,20],[1,8,18,28],[1,8,20,26],[1,9,18,28],[1,9,20,26],[1,10,12,16],[1,10,16,28],[1,10,17,28],[1,10,18,28],[1,10,19,28],[1,10,20,24],[1,10,20,25],[1,11,18,28],[1,12,16,26],[1,12,17,26],[1,12,18,24],[1,12,18,25],[1,12,20,26]]
private def r1 : List (List M) := [[1,12,21,26],[1,13,20,26],[2,8,17,20],[2,8,17,28],[2,8,20,25],[2,9,12,16],[2,9,16,28],[2,9,17,28],[2,9,18,28],[2,9,19,28],[2,9,20,24],[2,9,20,26],[2,10,17,28],[2,10,20,25],[2,11,17,28],[2,12,16,25],[2,12,17,24],[2,12,17,26],[2,12,18,25],[2,12,20,25],[2,12,22,25],[2,14,20,25],[3,9,18,28],[3,9,20,26]]
private def r2 : List (List M) := [[3,10,17,28],[3,10,20,25],[3,12,17,26],[3,12,18,25],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[4,8,17,18],[4,8,17,26],[4,8,18,25],[4,9,10,16],[4,9,16,26],[4,9,17,26],[4,9,18,24],[4,9,18,28],[4,9,20,26],[4,9,21,26],[4,10,16,25],[4,10,17,24],[4,10,17,28],[4,10,18,25]]
private def r3 : List (List M) := [[4,10,20,25],[4,10,22,25],[4,12,17,26],[4,12,18,25],[4,13,17,26],[4,14,18,25],[5,9,18,28],[5,9,20,26],[5,10,17,28],[5,10,19,28],[5,10,20,25],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,12,17,26],[5,12,18,25],[5,14,18,25],[5,14,19,24],[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,10,17,28],[6,10,20,25]]
private def r4 : List (List M) := [[6,11,17,28],[6,11,21,24],[6,12,17,26],[6,12,18,25],[6,13,17,26],[6,13,19,24],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[8,9,18,20],[8,9,18,28],[8,9,20,26],[8,10,17,20],[8,10,17,28],[8,10,20,25],[8,12,17,18],[8,12,17,26],[8,12,18,25],[8,17,18,20],[8,17,18,28],[8,17,20,26]]
private def r5 : List (List M) := [[8,17,26,28],[8,18,20,25],[8,18,25,28],[8,19,21,22],[8,19,21,30],[8,19,22,29],[8,19,29,30],[8,20,25,26],[8,21,22,27],[8,21,27,30],[8,22,27,29],[9,10,12,16],[9,10,16,20],[9,10,16,28],[9,10,17,20],[9,10,17,28],[9,10,18,20],[9,10,18,28],[9,10,19,20],[9,10,19,28],[9,10,20,24],[9,10,20,25],[9,10,20,26],[9,10,20,27]]
private def r6 : List (List M) := [[9,11,18,28],[9,11,20,26],[9,12,16,18],[9,12,16,26],[9,12,17,18],[9,12,17,26],[9,12,18,20],[9,12,18,21],[9,12,18,24],[9,12,18,25],[9,12,18,28],[9,12,18,29],[9,12,20,26],[9,12,21,26],[9,13,18,28],[9,13,20,26],[9,14,18,20],[9,14,18,21],[9,14,18,28],[9,14,18,29],[9,14,19,20],[9,14,19,28],[9,14,20,26],[9,14,20,27]]
private def r7 : List (List M) := [[9,14,21,26],[9,15,18,28],[9,15,20,26],[9,16,18,28],[9,16,20,26],[9,16,26,28],[9,17,18,28],[9,17,20,26],[9,17,26,28],[9,18,19,28],[9,18,20,24],[9,18,20,26],[9,18,20,28],[9,18,20,30],[9,18,21,28],[9,18,21,30],[9,18,22,28],[9,18,23,28],[9,18,24,28],[9,18,25,28],[9,18,26,28],[9,18,27,28],[9,18,28,29],[9,18,28,30]]
private def r8 : List (List M) := [[9,18,28,31],[9,18,29,30],[9,19,20,26],[9,19,20,30],[9,19,21,30],[9,19,22,28],[9,19,26,28],[9,19,28,30],[9,19,29,30],[9,20,21,26],[9,20,22,26],[9,20,23,26],[9,20,24,26],[9,20,25,26],[9,20,26,27],[9,20,26,28],[9,20,26,29],[9,20,26,30],[9,20,26,31],[9,20,27,30],[9,21,22,26],[9,21,26,28],[9,21,26,30],[9,21,27,30]]
private def r9 : List (List M) := [[9,22,26,28],[9,22,26,29],[9,22,27,28],[9,23,26,28],[10,11,17,28],[10,11,20,25],[10,12,16,17],[10,12,16,25],[10,12,17,18],[10,12,17,20],[10,12,17,22],[10,12,17,24],[10,12,17,26],[10,12,17,28],[10,12,17,30],[10,12,18,25],[10,12,20,25],[10,12,22,25],[10,13,17,20],[10,13,17,22],[10,13,17,28],[10,13,17,30],[10,13,19,20],[10,13,19,28]]
private def r10 : List (List M) := [[10,13,20,25],[10,13,20,27],[10,13,22,25],[10,14,17,28],[10,14,20,25],[10,15,17,28],[10,15,20,25],[10,16,17,28],[10,16,20,25],[10,16,25,28],[10,17,18,28],[10,17,19,28],[10,17,20,24],[10,17,20,25],[10,17,20,28],[10,17,20,29],[10,17,21,28],[10,17,22,28],[10,17,22,29],[10,17,23,28],[10,17,24,28],[10,17,25,28],[10,17,26,28],[10,17,27,28]]
private def r11 : List (List M) := [[10,17,28,29],[10,17,28,30],[10,17,28,31],[10,17,29,30],[10,18,20,25],[10,18,25,28],[10,19,20,25],[10,19,20,29],[10,19,21,28],[10,19,22,29],[10,19,25,28],[10,19,28,29],[10,19,29,30],[10,20,21,25],[10,20,22,25],[10,20,23,25],[10,20,24,25],[10,20,25,26],[10,20,25,27],[10,20,25,28],[10,20,25,29],[10,20,25,30],[10,20,25,31],[10,20,27,29]]
private def r12 : List (List M) := [[10,21,22,25],[10,21,25,28],[10,21,25,30],[10,21,27,28],[10,22,25,28],[10,22,25,29],[10,22,27,29],[10,23,25,28],[11,12,17,18],[11,12,17,22],[11,12,17,26],[11,12,17,30],[11,12,18,21],[11,12,18,25],[11,12,18,29],[11,12,21,26],[11,12,22,25],[11,13,14,16],[11,13,16,30],[11,13,17,30],[11,13,18,28],[11,13,20,26],[11,13,22,24],[11,14,16,29]]
private def r13 : List (List M) := [[11,14,17,28],[11,14,18,29],[11,14,20,25],[11,14,21,24],[11,16,29,30],[11,17,18,28],[11,17,22,28],[11,17,26,28],[11,17,28,30],[11,17,29,30],[11,18,21,28],[11,18,25,28],[11,18,28,29],[11,18,29,30],[11,19,29,30],[11,20,25,26],[11,20,25,30],[11,20,26,29],[11,21,22,24],[11,21,24,30],[11,21,25,30],[11,21,26,28],[11,22,24,29],[11,22,25,28]]
private def r14 : List (List M) := [[11,22,26,29],[12,13,17,26],[12,13,18,25],[12,14,17,26],[12,14,18,25],[12,15,17,26],[12,15,18,25],[12,16,17,26],[12,16,18,25],[12,16,25,26],[12,17,18,24],[12,17,18,25],[12,17,18,26],[12,17,18,27],[12,17,19,26],[12,17,20,26],[12,17,21,26],[12,17,22,26],[12,17,22,27],[12,17,23,26],[12,17,24,26],[12,17,25,26],[12,17,26,27],[12,17,26,28]]
private def r15 : List (List M) := [[12,17,26,29],[12,17,26,30],[12,17,26,31],[12,17,27,30],[12,18,19,25],[12,18,20,25],[12,18,21,25],[12,18,21,27],[12,18,22,25],[12,18,23,25],[12,18,24,25],[12,18,25,26],[12,18,25,27],[12,18,25,28],[12,18,25,29],[12,18,25,30],[12,18,25,31],[12,18,27,29],[12,19,21,26],[12,19,22,25],[12,19,25,26],[12,19,25,30],[12,19,26,29],[12,20,25,26]]
private def r16 : List (List M) := [[12,21,22,27],[12,21,25,26],[12,21,26,27],[12,21,27,30],[12,22,25,26],[12,22,25,27],[12,22,27,29],[12,23,25,26],[13,14,16,27],[13,14,17,26],[13,14,18,25],[13,14,19,24],[13,14,20,27],[13,16,27,30],[13,17,20,26],[13,17,22,26],[13,17,26,28],[13,17,26,30],[13,17,27,30],[13,18,25,28],[13,18,25,30],[13,18,27,28],[13,19,20,26],[13,19,22,24]]
private def r17 : List (List M) := [[13,19,24,30],[13,19,25,30],[13,19,26,28],[13,20,25,26],[13,20,26,27],[13,20,27,30],[13,21,27,30],[13,22,24,27],[13,22,25,26],[13,22,27,28],[14,16,27,29],[14,17,26,28],[14,17,26,29],[14,17,27,28],[14,18,20,25],[14,18,21,25],[14,18,25,28],[14,18,25,29],[14,18,27,29],[14,19,20,25],[14,19,21,24],[14,19,24,29],[14,19,25,28],[14,19,26,29]]
private def r18 : List (List M) := [[14,20,25,26],[14,20,25,27],[14,20,27,29],[14,21,24,27],[14,21,25,26],[14,21,27,28],[14,22,27,29],[15,17,26,28],[15,18,25,28],[15,20,25,26]]
private def rB : List (List (List M)) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18]
private def rA : List (List M) := rS ++ rB.flatten
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rmin : scan (clauses 24612929 false) [] 2 [] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rnodup : rA.all (fun a => decide a.Nodup) = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rfour : rB.flatten.all (fun a => decide (a.length=4)) = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rfirst : missing (clauses 24612929 false) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan1 : exactScan (clauses 24612929 false) (rA.map maskKey) 3 [1] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan5 : exactScan (clauses 24612929 false) (rA.map maskKey) 3 [5] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan9 : exactScan (clauses 24612929 false) (rA.map maskKey) 3 [9] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan13 : exactScan (clauses 24612929 false) (rA.map maskKey) 3 [13] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan17 : exactScan (clauses 24612929 false) (rA.map maskKey) 3 [17] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan21 : exactScan (clauses 24612929 false) (rA.map maskKey) 3 [21] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan25 : exactScan (clauses 24612929 false) (rA.map maskKey) 3 [25] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan29 : exactScan (clauses 24612929 false) (rA.map maskKey) 3 [29] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan : exactScan (clauses 24612929 false) (rA.map maskKey) 4 [] = true := by
  apply exact_first rfirst
  simp only [List.all_cons,List.all_nil,rscan1,rscan5,rscan9,rscan13,rscan17,rscan21,rscan25,rscan29,Bool.true_and]
private def cS : List (List M) := [[3,13,22],[3,14,21],[5,11,22],[5,14,19],[6,11,21],[6,13,19]]
private def cSS : List (List (List M)) := [cS]
private def c0 : List (List M) := [[0,3,13,22],[0,3,14,21],[0,5,11,22],[0,5,14,19],[0,6,11,21],[0,6,13,19],[1,2,12,20],[1,2,12,21],[1,2,12,22],[1,2,12,23],[1,2,13,20],[1,2,13,22],[1,2,14,20],[1,2,14,21],[1,2,15,20],[1,3,12,22],[1,3,13,22],[1,3,14,20],[1,3,14,21],[1,4,10,18],[1,4,10,19],[1,4,10,22],[1,4,10,23],[1,4,11,18]]
private def c1 : List (List M) := [[1,4,11,22],[1,4,14,18],[1,4,14,19],[1,4,15,18],[1,5,10,22],[1,5,11,22],[1,5,14,18],[1,5,14,19],[1,6,10,20],[1,6,10,21],[1,6,11,20],[1,6,11,21],[1,6,12,18],[1,6,12,19],[1,6,13,18],[1,6,13,19],[1,7,10,20],[1,7,12,18],[1,10,12,22],[1,10,12,23],[1,10,13,22],[1,11,12,22],[1,11,13,22],[1,14,18,20]]
private def c2 : List (List M) := [[1,14,18,21],[1,14,19,20],[1,14,19,21],[1,15,18,20],[2,3,12,21],[2,3,13,20],[2,3,13,22],[2,3,14,21],[2,4,9,17],[2,4,9,19],[2,4,9,21],[2,4,9,23],[2,4,11,17],[2,4,11,21],[2,4,13,17],[2,4,13,19],[2,4,15,17],[2,5,9,20],[2,5,9,22],[2,5,11,20],[2,5,11,22],[2,5,12,17],[2,5,12,19],[2,5,14,17]]
private def c3 : List (List M) := [[2,5,14,19],[2,6,9,21],[2,6,11,21],[2,6,13,17],[2,6,13,19],[2,7,9,20],[2,7,12,17],[2,9,12,21],[2,9,12,23],[2,9,14,21],[2,11,12,21],[2,11,14,21],[2,13,17,20],[2,13,17,22],[2,13,19,20],[2,13,19,22],[2,15,17,20],[3,4,9,18],[3,4,9,22],[3,4,10,17],[3,4,10,21],[3,4,13,18],[3,4,13,22],[3,4,14,17]]
private def c4 : List (List M) := [[3,4,14,21],[3,5,8,22],[3,5,9,22],[3,5,10,20],[3,5,10,22],[3,5,11,22],[3,5,12,18],[3,5,12,22],[3,5,13,22],[3,5,14,16],[3,5,14,17],[3,5,14,18],[3,5,14,19],[3,5,14,20],[3,5,14,21],[3,5,14,22],[3,5,14,23],[3,5,15,22],[3,6,8,21],[3,6,9,20],[3,6,9,21],[3,6,10,21],[3,6,11,21],[3,6,12,17]]
private def c5 : List (List M) := [[3,6,12,21],[3,6,13,16],[3,6,13,17],[3,6,13,18],[3,6,13,19],[3,6,13,20],[3,6,13,21],[3,6,13,22],[3,6,13,23],[3,6,14,21],[3,6,15,21],[3,7,13,22],[3,7,14,21],[3,8,13,22],[3,8,14,21],[3,9,12,22],[3,9,13,22],[3,9,14,20],[3,9,14,21],[3,10,12,21],[3,10,13,20],[3,10,13,22],[3,10,14,21],[3,11,13,22]]
private def c6 : List (List M) := [[3,11,14,21],[3,12,13,22],[3,12,14,21],[3,12,17,22],[3,12,18,21],[3,12,21,22],[3,12,21,26],[3,12,21,30],[3,12,22,25],[3,12,22,29],[3,13,14,20],[3,13,14,21],[3,13,14,22],[3,13,14,23],[3,13,15,22],[3,13,16,22],[3,13,17,22],[3,13,18,20],[3,13,18,22],[3,13,19,22],[3,13,20,22],[3,13,20,26],[3,13,20,30],[3,13,21,22]]
private def c7 : List (List M) := [[3,13,21,30],[3,13,22,23],[3,13,22,24],[3,13,22,25],[3,13,22,26],[3,13,22,27],[3,13,22,28],[3,13,22,29],[3,13,22,30],[3,13,22,31],[3,13,23,30],[3,14,15,21],[3,14,16,21],[3,14,17,20],[3,14,17,21],[3,14,18,21],[3,14,19,21],[3,14,20,21],[3,14,20,25],[3,14,20,29],[3,14,21,22],[3,14,21,23],[3,14,21,24],[3,14,21,25]]
private def c8 : List (List M) := [[3,14,21,26],[3,14,21,27],[3,14,21,28],[3,14,21,29],[3,14,21,30],[3,14,21,31],[3,14,22,29],[3,14,23,29],[3,15,21,22],[3,15,21,30],[3,15,22,29],[4,5,10,19],[4,5,11,18],[4,5,11,22],[4,5,14,19],[4,6,9,19],[4,6,11,17],[4,6,11,21],[4,6,13,19],[4,7,9,18],[4,7,10,17],[4,9,10,19],[4,9,10,23],[4,9,14,19]]
private def c9 : List (List M) := [[4,10,13,19],[4,11,17,18],[4,11,17,22],[4,11,18,21],[4,11,21,22],[4,13,14,19],[4,15,17,18],[5,6,8,19],[5,6,9,18],[5,6,9,19],[5,6,10,17],[5,6,10,19],[5,6,11,16],[5,6,11,17],[5,6,11,18],[5,6,11,19],[5,6,11,20],[5,6,11,21],[5,6,11,22],[5,6,11,23],[5,6,12,19],[5,6,13,19],[5,6,14,19],[5,6,15,19]]
private def c10 : List (List M) := [[5,7,11,22],[5,7,14,19],[5,8,11,22],[5,8,14,19],[5,9,10,22],[5,9,11,22],[5,9,14,18],[5,9,14,19],[5,10,11,22],[5,10,12,19],[5,10,14,19],[5,10,17,22],[5,10,19,20],[5,10,19,22],[5,10,19,28],[5,10,19,30],[5,10,22,25],[5,10,22,27],[5,11,12,18],[5,11,12,22],[5,11,13,22],[5,11,14,18],[5,11,14,19],[5,11,14,22]]
private def c11 : List (List M) := [[5,11,14,23],[5,11,15,22],[5,11,16,22],[5,11,17,22],[5,11,18,20],[5,11,18,22],[5,11,18,28],[5,11,18,30],[5,11,19,22],[5,11,19,30],[5,11,20,22],[5,11,21,22],[5,11,22,23],[5,11,22,24],[5,11,22,25],[5,11,22,26],[5,11,22,27],[5,11,22,28],[5,11,22,29],[5,11,22,30],[5,11,22,31],[5,11,23,30],[5,12,14,19],[5,13,14,19]]
private def c12 : List (List M) := [[5,14,15,19],[5,14,16,19],[5,14,17,18],[5,14,17,19],[5,14,18,19],[5,14,18,25],[5,14,18,27],[5,14,19,20],[5,14,19,21],[5,14,19,22],[5,14,19,23],[5,14,19,24],[5,14,19,25],[5,14,19,26],[5,14,19,27],[5,14,19,28],[5,14,19,29],[5,14,19,30],[5,14,19,31],[5,14,22,27],[5,14,23,27],[5,15,19,22],[5,15,19,30],[5,15,22,27]]
private def c13 : List (List M) := [[6,7,11,21],[6,7,13,19],[6,8,11,21],[6,8,13,19],[6,9,10,21],[6,9,11,21],[6,9,12,19],[6,9,13,19],[6,9,18,21],[6,9,19,20],[6,9,19,21],[6,9,19,28],[6,9,19,29],[6,9,21,26],[6,9,21,27],[6,10,11,21],[6,10,13,17],[6,10,13,19],[6,11,12,17],[6,11,12,21],[6,11,13,17],[6,11,13,19],[6,11,13,21],[6,11,13,23]]
private def c14 : List (List M) := [[6,11,14,21],[6,11,15,21],[6,11,16,21],[6,11,17,20],[6,11,17,21],[6,11,17,28],[6,11,17,29],[6,11,18,21],[6,11,19,21],[6,11,19,29],[6,11,20,21],[6,11,21,22],[6,11,21,23],[6,11,21,24],[6,11,21,25],[6,11,21,26],[6,11,21,27],[6,11,21,28],[6,11,21,29],[6,11,21,30],[6,11,21,31],[6,11,23,29],[6,12,13,19],[6,13,14,19]]
private def c15 : List (List M) := [[6,13,15,19],[6,13,16,19],[6,13,17,18],[6,13,17,19],[6,13,17,26],[6,13,17,27],[6,13,18,19],[6,13,19,20],[6,13,19,21],[6,13,19,22],[6,13,19,23],[6,13,19,24],[6,13,19,25],[6,13,19,26],[6,13,19,27],[6,13,19,28],[6,13,19,29],[6,13,19,30],[6,13,19,31],[6,13,21,27],[6,13,23,27],[6,15,19,21],[6,15,19,29],[6,15,21,27]]
private def c16 : List (List M) := [[7,9,10,20],[7,9,12,18],[7,9,18,20],[7,9,18,28],[7,9,20,26],[7,10,12,17],[7,10,17,20],[7,10,17,28],[7,10,20,25],[7,11,13,22],[7,11,14,21],[7,11,21,22],[7,11,21,30],[7,11,22,29],[7,12,17,18],[7,12,17,26],[7,12,18,25],[7,13,14,19],[7,13,19,22],[7,13,19,30],[7,13,22,27],[7,14,19,21],[7,14,19,29],[7,14,21,27]]
private def c17 : List (List M) := [[9,10,12,23],[9,14,18,21],[9,14,19,20],[9,14,19,21],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21],[11,12,21,22],[11,13,14,23],[11,13,17,22],[11,13,19,22],[11,13,21,22],[11,13,22,23],[11,13,23,30],[11,14,18,21],[11,14,19,21],[11,14,21,22],[11,14,21,23],[11,14,23,29],[11,15,21,22],[13,14,19,20],[13,14,19,21]]
private def c18 : List (List M) := [[13,14,19,22],[13,14,19,23],[13,14,23,27],[13,15,19,22],[14,15,19,21],[15,17,18,20],[15,19,21,22],[15,19,21,30],[15,19,22,29],[15,21,22,27]]
private def cB : List (List (List M)) := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18]
private def cA : List (List M) := cS ++ cB.flatten
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cmin : scan (clauses 24612929 true) [] 2 [] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cnodup : cA.all (fun a => decide a.Nodup) = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cfour : cB.flatten.all (fun a => decide (a.length=4)) = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cfirst : missing (clauses 24612929 true) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan1 : exactScan (clauses 24612929 true) (cA.map maskKey) 3 [1] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan5 : exactScan (clauses 24612929 true) (cA.map maskKey) 3 [5] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan9 : exactScan (clauses 24612929 true) (cA.map maskKey) 3 [9] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan13 : exactScan (clauses 24612929 true) (cA.map maskKey) 3 [13] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan17 : exactScan (clauses 24612929 true) (cA.map maskKey) 3 [17] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan21 : exactScan (clauses 24612929 true) (cA.map maskKey) 3 [21] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan25 : exactScan (clauses 24612929 true) (cA.map maskKey) 3 [25] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan29 : exactScan (clauses 24612929 true) (cA.map maskKey) 3 [29] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan : exactScan (clauses 24612929 true) (cA.map maskKey) 4 [] = true := by
  apply exact_first cfirst
  simp only [List.all_cons,List.all_nil,cscan1,cscan5,cscan9,cscan13,cscan17,cscan21,cscan25,cscan29,Bool.true_and]
private def ssv0_0 : List Nat := [0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv0_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) cS ssv0_0 = true := by decide +kernel
private def ssg0 : List (List Nat) := [ssv0_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg0ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) b codes) cSS ssg0 = true := by
  simp only [cSS,ssg0,zipOK,ssv0_0ok,Bool.true_and]
private def ssv1_0 : List Nat := [0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv1_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) cS ssv1_0 = true := by decide +kernel
private def ssg1 : List (List Nat) := [ssv1_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg1ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) b codes) cSS ssg1 = true := by
  simp only [cSS,ssg1,zipOK,ssv1_0ok,Bool.true_and]
private def ssv2_0 : List Nat := [0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv2_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) cS ssv2_0 = true := by decide +kernel
private def ssg2 : List (List Nat) := [ssv2_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg2ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) b codes) cSS ssg2 = true := by
  simp only [cSS,ssg2,zipOK,ssv2_0ok,Bool.true_and]
private def ssv3_0 : List Nat := [0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv3_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) cS ssv3_0 = true := by decide +kernel
private def ssg3 : List (List Nat) := [ssv3_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg3ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) b codes) cSS ssg3 = true := by
  simp only [cSS,ssg3,zipOK,ssv3_0ok,Bool.true_and]
private def ssv4_0 : List Nat := [0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv4_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) cS ssv4_0 = true := by decide +kernel
private def ssg4 : List (List Nat) := [ssv4_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg4ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) b codes) cSS ssg4 = true := by
  simp only [cSS,ssg4,zipOK,ssv4_0ok,Bool.true_and]
private def ssv5_0 : List Nat := [0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv5_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) cS ssv5_0 = true := by decide +kernel
private def ssg5 : List (List Nat) := [ssv5_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg5ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) b codes) cSS ssg5 = true := by
  simp only [cSS,ssg5,zipOK,ssv5_0ok,Bool.true_and]
private def ssg : List (List (List Nat)) := [ssg0,ssg1,ssg2,ssg3,ssg4,ssg5]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssgrid : zipOK (fun a g => zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) a) b codes) cSS g) rS ssg = true := by
  simp only [rS,ssg,zipOK,ssg0ok,ssg1ok,ssg2ok,ssg3ok,ssg4ok,ssg5ok,Bool.true_and]
private def slv0_0 : List Nat := [166198400,266198400,66229650,66245275,266229650,166245275,16089325,32186106,16089325,32186106,16073700,16073700,16089325,178746518,16073700,44686106,282201506,182201606,182201506,16089325,132342356,16089325,132342356,16073700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c0 slv0_0 = true := by decide +kernel
private def slv0_1 : List Nat := [16073700,16089325,182342356,16073700,282248381,282248381,182264006,182264006,16089325,82248381,16073700,82248381,16089325,82186106,16073700,82264006,94748481,94686106,16089325,132186106,16073700,16073700,16073700,16089325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c1 slv0_1 = true := by decide +kernel
private def slv0_2 : List Nat := [182264006,182264106,182264006,16073700,266198450,41073700,166198400,266198400,216386200,241386200,266386200,291386200,216386200,266386200,216386200,241386200,216386200,66073700,66229650,66073700,66229650,66245325,66245325,66245275]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c2 slv0_2 = true := by decide +kernel
private def slv0_3 : List Nat := [66245275,266229650,266229650,166245275,166245275,91073700,91245325,266229700,291229700,266229650,266229700,266229650,216073700,166245275,241073700,166245275,216073700,41073700,41073700,41167450,41167450,41073700,41073700,41167450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c3 slv0_3 = true := by decide +kernel
private def slv0_4 : List Nat := [41167450,66198400,282201506,41136200,66198400,66198400,66198450,44686106,282201506,66198400,182201506,66198400,66198400,41136200,41136200,66198400,66198400,66198400,266198400,41073700,82201506,266198400,266198400,216354950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c4 slv0_4 = true := by decide +kernel
private def slv0_5 : List Nat := [266354950,166198400,82201506,166198400,166198400,41073700,82201506,166198400,166198400,266198400,266198400,166198400,266198400,166198400,266198400,41073700,41073700,41151825,182201506,266198450,41151825,166198400,266198400,166198400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c5 slv0_5 = true := by decide +kernel
private def slv0_6 : List Nat := [266198400,41073700,266198450,44686106,266198450,44686106,266198450,266198450,41089325,41089325,41151825,41136200,166198400,166198400,166198400,166198400,282201506,41073700,166198400,166198400,41073700,41151825,41151825,282201506]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c6 slv0_6 = true := by decide +kernel
private def slv0_7 : List Nat := [41136200,166198400,166198400,41073700,166198400,166198400,41073700,41073700,166198400,166198400,166198400,266198400,266198400,41167450,41167450,266198400,266198400,41167450,41167450,41167450,266198400,266198400,266198400,41167450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c7 slv0_7 = true := by decide +kernel
private def slv0_8 : List Nat := [266198400,266198400,266198450,41167450,266198400,266198400,366198400,366198400,266198400,266198400,366198400,241370575,66073700,66073700,241370575,241386200,216386200,266386200,241386200,91073700,91167450,241386200,291386200,241386200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c8 slv0_8 = true := by decide +kernel
private def slv0_9 : List Nat := [241386200,216073700,216073700,266073700,266073700,241386200,216073700,66245275,66229650,82264006,66245275,66245275,66229650,82248381,66229650,66198400,66073700,82248381,66229650,66198400,241370575,241370575,66245275,66198400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c9 slv0_9 = true := by decide +kernel
private def slv0_10 : List Nat := [66198400,66198400,66229650,66245275,66229650,66229650,66229650,182264006,66229650,66245325,66245275,66245275,241136200,66245275,66245325,66245275,66245275,66245275,66229700,66073700,66073700,66229650,66198400,66229650]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c10 slv0_10 = true := by decide +kernel
private def slv0_11 : List Nat := [66198400,66229650,66229650,282248381,66073700,66229650,66229700,66229650,66198400,66198400,66073700,282248381,66198400,66229650,66229650,66229650,66229650,66073700,66073700,66229650,66229650,66198400,66245325,241370575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c11 slv0_11 = true := by decide +kernel
private def slv0_12 : List Nat := [66198400,66245275,66245275,66245275,66245275,66245275,66245275,241136200,241136200,66245275,66245275,66245275,66245275,66245275,66245275,66245325,66245325,66245275,66245275,66245275,66245275,66198400,66198400,66229650]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c12 slv0_12 = true := by decide +kernel
private def slv0_13 : List Nat := [266198400,166198400,266229650,166245275,266229650,266229650,241386200,241386200,266229650,241073700,82264006,241386200,241386200,266229650,266229650,266229650,166245275,166245275,216386200,266386200,216386200,166198400,266386200,166198400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c13 slv0_13 = true := by decide +kernel
private def slv0_14 : List Nat := [266229650,266229650,266229650,216073700,82248381,216386200,216386200,266229650,266198400,366198400,266073700,266229650,266198400,266229650,266229650,266229650,266229650,266386200,266386200,266229650,266229650,366198400,241386200,166245275]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c14 slv0_14 = true := by decide +kernel
private def slv0_15 : List Nat := [166198400,166245275,166245275,166245275,166245275,166245275,166245275,241073700,82264006,166245275,166245275,166245275,166245275,166245275,166245275,241386200,241386200,166245275,166245275,266386200,166245275,266198400,366198400,266229650]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c15 slv0_15 = true := by decide +kernel
private def slv0_16 : List Nat := [91151825,91229700,91073700,91229700,91151825,91245325,91167450,91245325,91167450,166198400,266198400,266198400,266198400,366198400,91245325,91245325,91245325,166198400,166198400,166198400,166198400,266198400,366198400,266198400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c16 slv0_16 = true := by decide +kernel
private def slv0_17 : List Nat := [291229700,266229650,241151825,182264006,166245275,241151825,166245275,216073700,266229700,266073700,166198400,216073700,166198400,266073700,166198400,166198400,266229650,266198400,266229650,266198400,366198400,266229650,241151825,241136200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c17 slv0_17 = true := by decide +kernel
private def slv0_18 : List Nat := [166245275,166245275,166245275,166198400,266198400,216073700,266198400,266198400,366198400,266229650]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) c18 slv0_18 = true := by decide +kernel
private def slg0 : List (List Nat) := [slv0_0,slv0_1,slv0_2,slv0_3,slv0_4,slv0_5,slv0_6,slv0_7,slv0_8,slv0_9,slv0_10,slv0_11,slv0_12,slv0_13,slv0_14,slv0_15,slv0_16,slv0_17,slv0_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg0ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,18,28]) b codes) cB slg0 = true := by
  simp only [cB,slg0,zipOK,slv0_0ok,slv0_1ok,slv0_2ok,slv0_3ok,slv0_4ok,slv0_5ok,slv0_6ok,slv0_7ok,slv0_8ok,slv0_9ok,slv0_10ok,slv0_11ok,slv0_12ok,slv0_13ok,slv0_14ok,slv0_15ok,slv0_16ok,slv0_17ok,slv0_18ok,Bool.true_and]
private def slv1_0 : List Nat := [41151425,41167050,141135800,241135800,141167050,241151425,16089325,158122987,16089325,158122987,16073700,16073700,16089325,183122987,16073700,282950762,285326506,185326606,185326506,16089325,58044862,16089325,58044862,16073700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c0 slv1_0 = true := by decide +kernel
private def slv1_1 : List Nat := [16073700,16089325,178668268,16073700,285373381,285373381,185389006,185389006,16089325,85373381,16073700,85373381,16089325,82950762,16073700,85389006,97873481,95450862,16089325,158044862,16073700,16073700,16073700,16089325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c1 slv1_1 = true := by decide +kernel
private def slv1_2 : List Nat := [185389006,185389106,185389006,16073700,266354950,41073700,41073700,266354950,216386200,241386200,266386200,291386200,216386200,266386200,216386200,241386200,216386200,66073700,66073700,66073700,66073700,66245575,66245575,66245575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c2 slv1_2 = true := by decide +kernel
private def slv1_3 : List Nat := [66245575,266386200,266386200,216386200,241386200,91073700,91245575,266386200,291386200,266386200,266386200,266386200,216073700,216073700,241073700,241073700,216073700,41073700,41151425,41167075,41167075,41073700,41151425,41167050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c3 slv1_3 = true := by decide +kernel
private def slv1_4 : List Nat := [41167050,41135800,285326506,41135825,70544862,285326506,66198700,41135800,41135800,41135800,185326506,66198700,66198700,41135800,41135800,41135800,41135800,41135800,41167050,41151425,85326506,266354950,266354950,41167050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c4 slv1_4 = true := by decide +kernel
private def slv1_5 : List Nat := [41167050,41151425,85326506,41073700,85326506,41151425,41135800,41151425,41135800,41167050,41135800,41135800,41135800,41151425,41167050,41151425,41151425,41151425,185326506,41167075,41151450,41073700,41167075,41073700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c5 slv1_5 = true := by decide +kernel
private def slv1_6 : List Nat := [266354950,41151425,41167050,41167050,266198700,41167050,41167075,41167050,41167050,41167050,41151425,41135800,41151425,41135800,41151425,41151425,285326506,41073700,41073700,285326506,41151425,41151450,41151425,41135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c6 slv1_6 = true := by decide +kernel
private def slv1_7 : List Nat := [41135800,41135800,41151425,41151425,41073700,41073700,41151425,41151425,41151425,41151425,41135800,41135800,41167050,41167050,41167050,266198700,266198700,41167050,41167050,41167050,41167050,41167050,41167050,41167050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c7 slv1_7 = true := by decide +kernel
private def slv1_8 : List Nat := [41167075,41167075,41167050,41167050,41167050,41167050,41167050,41167050,41135800,41135800,41151425,241135825,66073700,141135800,241135800,241151425,141167050,141167050,241151425,91073700,91167075,241151450,291151450,241151425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c8 slv1_8 = true := by decide +kernel
private def slv1_9 : List Nat := [241151450,216073700,141167050,266073700,141167050,241151425,216073700,241135800,66073700,85389006,216370575,241370575,141135800,85373381,66073700,85326506,141135800,141135800,141135800,141135800,241135800,241135800,241135800,241135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c9 slv1_9 = true := by decide +kernel
private def slv1_10 : List Nat := [141135800,241135800,141135800,241135800,66073700,66073700,66229950,185389006,66073700,241135825,241135825,285373381,241135825,70544862,241135825,241135825,66089325,66089325,66229950,141135800,141135800,66229950,66198700,141135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c10 slv1_10 = true := by decide +kernel
private def slv1_11 : List Nat := [141135800,141135800,141135800,285373381,66073700,66073700,66229950,66229950,285326506,66198700,141135800,141135800,141135800,141135800,66073700,66073700,66073700,141135800,141135800,141135800,141135800,141135800,241135800,241135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c11 slv1_11 = true := by decide +kernel
private def slv1_12 : List Nat := [241135800,241135800,66245575,66245575,66245575,66245575,66245575,241135800,241135800,241135800,241135800,241135800,66245575,241135825,66245575,241135800,241135800,241135800,241135800,341135800,341135800,241135800,241135800,341135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c12 slv1_12 = true := by decide +kernel
private def slv1_13 : List Nat := [141135800,241135800,141167050,241151425,266386200,266386200,241151425,241151425,266073700,241151425,85389006,241151425,241151425,266386200,266386200,266386200,216386200,241386200,141167050,141167050,216386200,241386200,141135800,141135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c13 slv1_13 = true := by decide +kernel
private def slv1_14 : List Nat := [141167050,141135800,141167050,141167050,141167050,141167050,141167050,266073700,85326506,241386200,141167050,141167050,141167050,141167050,141167050,266386200,266386200,141167050,141167050,141167050,141167050,141167050,241151425,241151425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c14 slv1_14 = true := by decide +kernel
private def slv1_15 : List Nat := [241151425,241151425,216073700,85389006,216386200,216386200,241073700,241151425,241135800,241151425,241135800,241151425,241151425,241386200,241386200,241151425,241151425,241151425,241151425,341135800,341135800,241135800,241151425,341135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c15 slv1_15 = true := by decide +kernel
private def slv1_16 : List Nat := [91151450,91229950,91073700,91229950,91151450,91167075,91167075,91167075,91167075,141135800,141135800,141135800,141135800,141135800,91245575,91167075,91245575,241135800,241135800,241135800,341135800,241135800,241135800,341135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c16 slv1_16 = true := by decide +kernel
private def slv1_17 : List Nat := [291151450,266229950,241151425,185389006,216073700,241151450,241073700,141167050,266229950,141167050,141135800,216073700,241073700,141135800,141135800,141135800,266229950,266198700,141167050,141167050,141167050,141135800,241151425,241135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c17 slv1_17 = true := by decide +kernel
private def slv1_18 : List Nat := [241151425,241135800,341135800,241151425,241135800,216073700,241135800,241135800,241151425,341135800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) c18 slv1_18 = true := by decide +kernel
private def slg1 : List (List Nat) := [slv1_0,slv1_1,slv1_2,slv1_3,slv1_4,slv1_5,slv1_6,slv1_7,slv1_8,slv1_9,slv1_10,slv1_11,slv1_12,slv1_13,slv1_14,slv1_15,slv1_16,slv1_17,slv1_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg1ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [9,20,26]) b codes) cB slg1 = true := by
  simp only [cB,slg1,zipOK,slv1_0ok,slv1_1ok,slv1_2ok,slv1_3ok,slv1_4ok,slv1_5ok,slv1_6ok,slv1_7ok,slv1_8ok,slv1_9ok,slv1_10ok,slv1_11ok,slv1_12ok,slv1_13ok,slv1_14ok,slv1_15ok,slv1_16ok,slv1_17ok,slv1_18ok,Bool.true_and]
private def slv2_0 : List Nat := [169326525,269326525,69357775,69373400,269357775,169373400,19217350,19217350,19217350,19217350,29058081,166637168,19217350,19217350,29042456,279073456,279073381,41542456,179073381,19217350,19217350,19217350,19217350,229276831]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c0 slv2_0 = true := by decide +kernel
private def slv2_1 : List Nat := [279276831,19217350,19217350,229276831,279120256,279120256,179135881,179135881,19217350,19217350,79042456,79120256,19217350,19217350,79135881,79135881,91542456,91635956,19217350,19217350,279120256,279120331,279120256,19217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c1 slv2_1 = true := by decide +kernel
private def slv2_2 : List Nat := [19217350,19217350,19217350,229042456,44217350,169326600,169326525,269326525,119451725,119451725,119451725,119451725,144451725,144451725,169451725,169451725,194451725,69357850,69357775,69357850,69357775,69217350,69217350,69373400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c2 slv2_2 = true := by decide +kernel
private def slv2_3 : List Nat := [69373400,269357775,269357775,169373400,169373400,94357850,94217350,119217350,119217350,269357775,144217350,269357775,169373475,169373400,169373475,169373400,194373475,44279850,44279850,44217350,44217350,44279850,44279850,44217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c3 slv2_3 = true := by decide +kernel
private def slv2_4 : List Nat := [44217350,69326525,279073381,69326600,69326525,69326525,44264225,44264225,44264225,69326525,179073381,69326525,69326525,41542456,179073381,69326525,69326525,69326525,269326525,119404850,79073381,269326525,269326525,44217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c4 slv2_4 = true := by decide +kernel
private def slv2_5 : List Nat := [44217350,169326525,79073381,169326525,169326525,169404850,79073381,169326525,169326525,269326525,269326525,169326525,269326525,169326525,269326525,44279850,44279850,41542456,179073381,44217350,169326600,169326525,269326525,169326525]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c5 slv2_5 = true := by decide +kernel
private def slv2_6 : List Nat := [269326525,44279850,44217350,44295475,44295475,44295475,44295475,44295475,44295475,44295475,41542456,179073381,169326525,169326525,169326525,169326525,279073381,169326600,169326525,169326525,169326600,169326600,169326600,44264225]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c6 slv2_6 = true := by decide +kernel
private def slv2_7 : List Nat := [44264225,169326525,169326525,44279850,169326525,169326525,169326600,44279850,169326525,169326525,169326525,269326525,269326525,44217350,44217350,269326525,269326525,44217350,44217350,44217350,269326525,269326525,269326525,44217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c7 slv2_7 = true := by decide +kernel
private def slv2_8 : List Nat := [269326525,269326525,44217350,44217350,269326525,269326525,369326525,369326525,269326525,269326525,369326525,69217350,144420475,144420475,69217350,119451725,144451725,144451725,169451725,94279850,94217350,119217350,119217350,119217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c8 slv2_8 = true := by decide +kernel
private def slv2_9 : List Nat := [169217350,144451725,144451725,144451725,144451725,169217350,194451725,69373400,69357775,79135881,69373400,69373400,69357775,79120256,69357775,69326525,144420475,144420475,69357775,69326525,69217350,79135881,69373400,69326525]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c9 slv2_9 = true := by decide +kernel
private def slv2_10 : List Nat := [69326525,69326525,69357775,69373400,69357775,69357775,69357775,179135881,69357775,69217350,69373400,69373400,69373475,69373400,69373475,69373400,69373400,69373400,144264225,144264225,144264225,69357775,69326525,69357775]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c10 slv2_10 = true := by decide +kernel
private def slv2_11 : List Nat := [69326525,69357775,69357775,279120256,69357850,69357775,69357850,69357775,69326525,69326525,69357850,144420475,69326525,69357775,69357775,69357775,69357775,69357850,69357850,69357775,69357775,69326525,69217350,179135881]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c11 slv2_11 = true := by decide +kernel
private def slv2_12 : List Nat := [69326525,69373400,69373400,69373400,69373400,69373400,69373400,69217350,69217350,69373400,69373400,69373400,69373400,69373400,69373400,69217350,69217350,69373400,69373400,69373400,69373400,69326525,69326525,69357775]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c12 slv2_12 = true := by decide +kernel
private def slv2_13 : List Nat := [269326525,169326525,269357775,169373400,269357775,269357775,119217350,79135881,269357775,119451725,119451725,119451725,119451725,269357775,269357775,269357775,169373400,169373400,144217350,144217350,79120256,169326525,79120256,169326525]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c13 slv2_13 = true := by decide +kernel
private def slv2_14 : List Nat := [269357775,269357775,269357775,144451725,144451725,144451725,144451725,269357775,269326525,369326525,144451725,269357775,269326525,269357775,269357775,269357775,269357775,144451725,144451725,269357775,269357775,369326525,169217350,169373400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c14 slv2_14 = true := by decide +kernel
private def slv2_15 : List Nat := [169326525,169373400,169373400,169373400,169373400,169373400,169373400,169451725,169451725,169373400,169373400,169373400,169373400,169373400,169373400,169451725,169451725,169373400,169373400,169451725,169373400,269326525,369326525,269357775]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c15 slv2_15 = true := by decide +kernel
private def slv2_16 : List Nat := [94357850,94279850,94357850,94357850,94357850,94217350,94373475,94373475,94373475,169326525,269326525,269326525,269326525,369326525,94295475,94295475,94295475,169326525,169326525,169326525,169326525,269326525,369326525,269326525]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c16 slv2_16 = true := by decide +kernel
private def slv2_17 : List Nat := [119217350,269357775,119217350,119217350,169373400,169373475,169373400,144295475,144295475,144295475,169326525,279120256,169326525,144264225,169326525,169326525,269357775,269326525,269357775,269326525,369326525,269357775,169217350,169217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c17 slv2_17 = true := by decide +kernel
private def slv2_18 : List Nat := [169373400,169373400,169373400,169326525,269326525,194373475,269326525,269326525,369326525,269357775]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) c18 slv2_18 = true := by decide +kernel
private def slg2 : List (List Nat) := [slv2_0,slv2_1,slv2_2,slv2_3,slv2_4,slv2_5,slv2_6,slv2_7,slv2_8,slv2_9,slv2_10,slv2_11,slv2_12,slv2_13,slv2_14,slv2_15,slv2_16,slv2_17,slv2_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg2ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,17,28]) b codes) cB slg2 = true := by
  simp only [cB,slg2,zipOK,slv2_0ok,slv2_1ok,slv2_2ok,slv2_3ok,slv2_4ok,slv2_5ok,slv2_6ok,slv2_7ok,slv2_8ok,slv2_9ok,slv2_10ok,slv2_11ok,slv2_12ok,slv2_13ok,slv2_14ok,slv2_15ok,slv2_16ok,slv2_17ok,slv2_18ok,Bool.true_and]
private def slv3_0 : List Nat := [47401425,47417050,147385800,247385800,147417050,247401425,29058081,29058081,158122987,158122987,29058081,170622987,29042456,29042456,29042456,279229956,279229956,41542456,41542456,229276831,241776831,279276831,291776831,229276831]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c0 slv3_0 = true := by decide +kernel
private def slv3_1 : List Nat := [279276831,229276831,241776831,229276831,279276831,279276831,229276831,241776831,79042456,79042456,79042456,79042456,79136206,79136206,79136206,79136206,91542456,91636206,279276831,291776831,279276831,279276831,279276831,229042456]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c1 slv3_1 = true := by decide +kernel
private def slv3_2 : List Nat := [229042456,241542456,241542456,229042456,270372537,172451600,172451525,272451525,29058081,58044862,29058081,58044862,29042456,29042456,29058081,166480668,29042456,72482850,72482775,72482850,72482775,29058081,70372537,72498400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c2 slv3_2 = true := by decide +kernel
private def slv3_3 : List Nat := [72498400,272482775,272482775,172498400,172498400,97482850,95372612,29058081,158044862,272482775,29042456,272482775,172498475,172498400,172498475,172498400,197498475,41479456,47401425,47417075,47417075,41479431,47401425,47417050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c3 slv3_3 = true := by decide +kernel
private def slv3_4 : List Nat := [47417050,47385800,279229956,47385825,72451525,72451525,41479431,47385800,47385800,47385800,41542456,72451525,72451525,47385800,47385800,47385800,47385800,47385800,47417050,47401425,83044862,272451525,272451525,47417050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c4 slv3_4 = true := by decide +kernel
private def slv3_5 : List Nat := [47417050,47401425,79073706,172451525,172451525,47401425,47385800,47401425,47385800,47417050,47385800,47385800,47385800,47401425,47417050,47401425,47401425,47401425,41542456,47417075,47401450,172451525,47417075,172451525]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c5 slv3_5 = true := by decide +kernel
private def slv3_6 : List Nat := [272451525,47401425,47417050,47417050,41479431,47417050,47417075,47417050,47417050,47417050,47401425,47385800,47401425,47385800,47401425,47401425,279073706,172451600,172451525,172451525,47401425,47401450,47401425,47385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c6 slv3_6 = true := by decide +kernel
private def slv3_7 : List Nat := [47385800,47385800,47401425,47401425,172451525,172451525,47401425,47401425,47401425,47401425,47385800,47385800,47417050,47417050,47417050,272451525,272451525,47417050,47417050,47417050,47417050,47417050,47417050,47417050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c7 slv3_7 = true := by decide +kernel
private def slv3_8 : List Nat := [47417075,47417075,47417050,47417050,47417050,47417050,47417050,47417050,47385800,47385800,47401425,247385825,141479431,147385800,247385800,247401425,147417050,147417050,247401425,91479456,97417075,247401450,297401450,247401425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c8 slv3_8 = true := by decide +kernel
private def slv3_9 : List Nat := [247401450,229042456,147417050,141479431,147417050,247401425,229042456,247385800,72482775,241761206,72498400,72498400,147385800,79042456,72482775,72451525,147385800,147385800,147385800,147385800,247385800,247385800,247385800,247385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c9 slv3_9 = true := by decide +kernel
private def slv3_10 : List Nat := [147385800,247385800,147385800,247385800,72482775,72482775,72482775,241776831,72482775,247385825,247385825,72498400,247385825,72498400,247385825,247385825,72498400,72498400,141479431,147385800,147385800,72482775,72451525,147385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c10 slv3_10 = true := by decide +kernel
private def slv3_11 : List Nat := [147385800,147385800,147385800,279042456,72482850,72482775,72482850,72482775,72451525,72451525,147385800,147385800,147385800,147385800,72482775,72482775,72482775,147385800,147385800,147385800,147385800,147385800,247385800,247385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c11 slv3_11 = true := by decide +kernel
private def slv3_12 : List Nat := [247385800,247385800,72498400,72498400,72498400,72498400,72498400,247385800,247385800,247385800,247385800,247385800,72498400,247385825,72498400,247385800,247385800,247385800,247385800,347385800,347385800,247385800,247385800,347385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c12 slv3_12 = true := by decide +kernel
private def slv3_13 : List Nat := [147385800,247385800,147417050,247401425,272482775,272482775,247401425,247401425,272482775,247401425,83044862,247401425,247401425,272482775,272482775,272482775,172498400,172498400,147417050,147417050,79120581,172451525,147385800,147385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c13 slv3_13 = true := by decide +kernel
private def slv3_14 : List Nat := [147417050,147385800,147417050,147417050,147417050,147417050,147417050,272482775,272451525,372451525,147417050,147417050,147417050,147417050,147417050,272482775,272482775,147417050,147417050,147417050,147417050,147417050,247401425,247401425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c14 slv3_14 = true := by decide +kernel
private def slv3_15 : List Nat := [247401425,247401425,172498400,172498400,172498400,172498400,172498400,247401425,247385800,247401425,247385800,247401425,247401425,172498400,172498400,247401425,247401425,247401425,247401425,347385800,347385800,247385800,247401425,347385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c15 slv3_15 = true := by decide +kernel
private def slv3_16 : List Nat := [97401450,91479456,97482850,97482850,97401450,97417075,97417075,97417075,97417075,147385800,147385800,147385800,147385800,147385800,91636206,97417075,91479456,247385800,247385800,247385800,347385800,247385800,247385800,347385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c16 slv3_16 = true := by decide +kernel
private def slv3_17 : List Nat := [297401450,272482775,247401425,241542456,172498400,247401450,172498400,147417050,141479431,147417050,147385800,279120581,172451525,147385800,147385800,147385800,272482775,272451525,147417050,147417050,147417050,147385800,247401425,247385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c17 slv3_17 = true := by decide +kernel
private def slv3_18 : List Nat := [247401425,247385800,347385800,247401425,247385800,197498475,247385800,247385800,247401425,347385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) c18 slv3_18 = true := by decide +kernel
private def slg3 : List (List Nat) := [slv3_0,slv3_1,slv3_2,slv3_3,slv3_4,slv3_5,slv3_6,slv3_7,slv3_8,slv3_9,slv3_10,slv3_11,slv3_12,slv3_13,slv3_14,slv3_15,slv3_16,slv3_17,slv3_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg3ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [10,20,25]) b codes) cB slg3 = true := by
  simp only [cB,slg3,zipOK,slv3_0ok,slv3_1ok,slv3_2ok,slv3_3ok,slv3_4ok,slv3_5ok,slv3_6ok,slv3_7ok,slv3_8ok,slv3_9ok,slv3_10ok,slv3_11ok,slv3_12ok,slv3_13ok,slv3_14ok,slv3_15ok,slv3_16ok,slv3_17ok,slv3_18ok,Bool.true_and]
private def slv4_0 : List Nat := [44279550,44295175,144263925,244263925,144295175,244279550,19217350,19217350,19217350,19217350,255057462,280057462,19217350,19217350,255057462,285323456,285323381,179838262,185323381,19217350,19217350,19217350,19217350,54916837]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c0 slv4_0 = true := by decide +kernel
private def slv4_1 : List Nat := [142340193,19217350,19217350,54901212,285370256,285370256,185385881,185385881,19217350,19217350,79838262,85370256,19217350,19217350,85385881,85385881,92338337,97885956,19217350,19217350,285370256,285370331,285370256,19217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c1 slv4_1 = true := by decide +kernel
private def slv4_2 : List Nat := [19217350,19217350,19217350,254901212,44217350,169404850,169404850,44217350,119451725,119451725,119451725,119451725,144451725,144451725,169451725,169451725,194451725,69357975,69357975,69357975,69357975,69217350,69217350,69217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c2 slv4_2 = true := by decide +kernel
private def slv4_3 : List Nat := [69217350,119451725,144451725,169451725,169451725,94357975,94217350,119217350,119217350,119217350,144217350,144217350,169451725,169451725,169451725,169451725,194451725,44279600,44279550,44217350,44217350,44279600,44279550,44295175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c3 slv4_3 = true := by decide +kernel
private def slv4_4 : List Nat := [44295175,44263925,285323381,69326725,69326725,69326725,44263975,44263925,44263925,44263925,185323381,67401212,185323381,44263925,44263925,44263925,44263925,44263925,44295175,44279550,85323381,44217350,85323381,44295175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c4 slv4_4 = true := by decide +kernel
private def slv4_5 : List Nat := [44295175,44279550,85323381,169404850,169404850,44279550,44263925,44279550,44263925,44295175,44263925,44263925,44263925,44279550,44295175,44279550,44279550,44279550,185323381,44217350,169326725,169326725,44217350,169326725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c5 slv4_5 = true := by decide +kernel
private def slv4_6 : List Nat := [185323381,44279550,44295175,44295175,44295225,44295175,44295225,44295175,44295175,44295175,44279550,44263925,44279550,44263925,44279550,44279550,285323381,44279600,44279600,169404850,44279550,44279600,44279550,44263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c6 slv4_6 = true := by decide +kernel
private def slv4_7 : List Nat := [44263925,44263925,44279550,44279550,44279600,44279600,44279550,44279550,44279550,44279550,44263925,44263925,44295175,44295175,44295175,44217350,44217350,44295175,44295175,44295175,44295175,44295175,44295175,44295175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c7 slv4_7 = true := by decide +kernel
private def slv4_8 : List Nat := [44217350,44217350,44295175,44295175,44295175,44295175,44295175,44295175,44263925,44263925,44279550,69217350,144263975,144263925,244263925,244279550,144295175,144295175,244279550,94279600,94217350,119217350,119217350,244279550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c8 slv4_8 = true := by decide +kernel
private def slv4_9 : List Nat := [169217350,144295225,144295175,144295225,144295175,244279550,194295225,244263925,119420475,85385881,69217350,69217350,144263925,85370256,144420475,85323381,144263925,144263925,144263925,144263925,244263925,244263925,244263925,244263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c9 slv4_9 = true := by decide +kernel
private def slv4_10 : List Nat := [144263925,244263925,144263925,244263925,69357975,69357975,185385881,185385881,69357975,69217350,69217350,69373600,69373600,69373600,69373600,69373600,69373600,69373600,144263975,144263925,144263925,67401212,185323381,144263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c10 slv4_10 = true := by decide +kernel
private def slv4_11 : List Nat := [144263925,144263925,144263925,285370256,144263975,144263975,144263975,144263975,69326725,69326725,144263925,144263925,144263925,144263925,69357975,144263975,69357975,144263925,144263925,144263925,144263925,144263925,244263925,244263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c11 slv4_11 = true := by decide +kernel
private def slv4_12 : List Nat := [244263925,244263925,69217350,69217350,69217350,69217350,69217350,244263925,244263925,244263925,244263925,244263925,69217350,69217350,69217350,244263925,244263925,244263925,244263925,344263925,344263925,244263925,244263925,344263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c12 slv4_12 = true := by decide +kernel
private def slv4_13 : List Nat := [144263925,244263925,144295175,244279550,119217350,85370256,244279550,244279550,119451725,244279550,119451725,244279550,244279550,119451725,119451725,144217350,169217350,169217350,144295175,144295175,85370256,85323381,144263925,144263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c13 slv4_13 = true := by decide +kernel
private def slv4_14 : List Nat := [144295175,144263925,144295175,144295175,144295175,144295175,144295175,144451725,144451725,144451725,144295175,144295175,144295175,144295175,144295175,144451725,144451725,144295175,144295175,144295175,144295175,144295175,244279550,244279550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c14 slv4_14 = true := by decide +kernel
private def slv4_15 : List Nat := [244279550,244279550,169451725,169451725,169451725,169451725,169451725,244279550,244263925,244279550,244263925,244279550,244279550,169451725,169451725,244279550,244279550,244279550,244279550,344263925,344263925,244263925,244279550,344263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c15 slv4_15 = true := by decide +kernel
private def slv4_16 : List Nat := [94357975,94279600,94279600,94279600,94279600,94217350,94373600,94373600,94373600,144263925,144263925,144263925,144263925,144263925,94295225,94295225,94295225,244263925,244263925,244263925,344263925,244263925,244263925,344263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c16 slv4_16 = true := by decide +kernel
private def slv4_17 : List Nat := [119217350,119217350,244279550,119217350,169373600,169373600,169373600,144295175,144295225,144295175,144263925,285370256,169326725,144263925,144263925,144263925,144217350,144217350,144295175,144295175,144295175,144263925,244279550,244263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c17 slv4_17 = true := by decide +kernel
private def slv4_18 : List Nat := [244279550,244263925,344263925,244279550,244263925,194295225,244263925,244263925,244279550,344263925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) c18 slv4_18 = true := by decide +kernel
private def slg4 : List (List Nat) := [slv4_0,slv4_1,slv4_2,slv4_3,slv4_4,slv4_5,slv4_6,slv4_7,slv4_8,slv4_9,slv4_10,slv4_11,slv4_12,slv4_13,slv4_14,slv4_15,slv4_16,slv4_17,slv4_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg4ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,17,26]) b codes) cB slg4 = true := by
  simp only [cB,slg4,zipOK,slv4_0ok,slv4_1ok,slv4_2ok,slv4_3ok,slv4_4ok,slv4_5ok,slv4_6ok,slv4_7ok,slv4_8ok,slv4_9ok,slv4_10ok,slv4_11ok,slv4_12ok,slv4_13ok,slv4_14ok,slv4_15ok,slv4_16ok,slv4_17ok,slv4_18ok,Bool.true_and]
private def slv5_0 : List Nat := [47404550,47420175,147388925,247388925,147420175,247404550,32186106,32186106,32186106,32186106,32186106,32186106,255057462,267557462,255057462,44686106,44686106,182279856,182279856,132342356,132342356,132342356,132342356,144842356]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c0 slv5_0 = true := by decide +kernel
private def slv5_1 : List Nat := [144842356,182342356,182342356,194842356,132342356,144842356,182342356,182342356,82248606,82248606,82248606,82248606,82186106,82186106,82186106,82186106,94748606,94686106,132186106,132186106,132186106,144686106,144686106,182342356]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c1 slv5_1 = true := by decide +kernel
private def slv5_2 : List Nat := [182342356,182342356,182342356,194842356,272448450,167260037,172448400,272448400,32186106,32186106,32186106,32186106,54916837,142261943,32186106,32186106,54901212,32186106,72479650,67260037,72479650,72495325,72495325,72495275]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c2 slv5_2 = true := by decide +kernel
private def slv5_3 : List Nat := [72495275,272479650,272479650,172495275,172495275,92260087,97495325,272479700,297479700,272479650,272479700,272479650,32186106,172495275,32186106,172495275,254901212,47404600,47404550,44591981,44591931,47404600,47404550,47420175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c3 slv5_3 = true := by decide +kernel
private def slv5_4 : List Nat := [47420175,47388925,44686106,44591931,72448400,72448400,47388975,47388925,47388925,47388925,182279856,72448400,72448400,47388925,47388925,47388925,47388925,47388925,47420175,47404550,82201731,272448400,272448400,47420175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c4 slv5_4 = true := by decide +kernel
private def slv5_5 : List Nat := [47420175,47404550,79901212,172448400,172448400,47404550,47388925,47404550,47388925,47420175,47388925,47388925,47388925,47404550,47420175,47404550,47404550,47404550,182201731,272448450,44591931,172448400,272448400,172448400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c5 slv5_5 = true := by decide +kernel
private def slv5_6 : List Nat := [272448400,47404550,47420175,47420175,47420225,47420175,47420225,47420175,47420175,47420175,47404550,47388925,47404550,47388925,47404550,47404550,44686106,47404600,47404600,172448400,47404550,47404600,47404550,47388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c6 slv5_6 = true := by decide +kernel
private def slv5_7 : List Nat := [47388925,47388925,47404550,47404550,47404600,47404600,47404550,47404550,47404550,47404550,47388925,47388925,47420175,47420175,47420175,272448400,272448400,47420175,47420175,47420175,47420175,47420175,47420175,47420175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c7 slv5_7 = true := by decide +kernel
private def slv5_8 : List Nat := [272448400,272448400,47420175,47420175,47420175,47420175,47420175,47420175,47388925,47388925,47404550,244591931,147388975,147388925,247388925,247404550,147420175,147420175,247404550,97404600,94591981,132186106,132186106,247404550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c8 slv5_8 = true := by decide +kernel
private def slv5_9 : List Nat := [244591931,147420225,147420175,147420225,147420175,247404550,197420225,247388925,72479650,82186106,72495275,72495275,147388925,144811106,72479650,72448400,147388925,147388925,147388925,147388925,247388925,247388925,247388925,247388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c9 slv5_9 = true := by decide +kernel
private def slv5_10 : List Nat := [147388925,247388925,147388925,247388925,72479650,72479650,72479650,182186106,72479650,72495325,72495275,72495275,244591931,72495275,72495325,72495275,72495275,72495275,147388975,147388925,147388925,72479650,72448400,147388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c10 slv5_10 = true := by decide +kernel
private def slv5_11 : List Nat := [147388925,147388925,147388925,144842356,147388975,147388975,147388975,147388975,72448400,72448400,147388925,147388925,147388925,147388925,72479650,147388975,72479650,147388925,147388925,147388925,147388925,147388925,247388925,247388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c11 slv5_11 = true := by decide +kernel
private def slv5_12 : List Nat := [247388925,247388925,72495275,72495275,72495275,72495275,72495275,247388925,247388925,247388925,247388925,247388925,72495275,72495275,72495275,247388925,247388925,247388925,247388925,347388925,347388925,247388925,247388925,347388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c12 slv5_12 = true := by decide +kernel
private def slv5_13 : List Nat := [147388925,247388925,147420175,247404550,272479650,272479650,247404550,247404550,272479650,247404550,82264231,247404550,247404550,272479650,272479650,272479650,172495275,172495275,147420175,147420175,79901212,172448400,147388925,147388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c13 slv5_13 = true := by decide +kernel
private def slv5_14 : List Nat := [147420175,147388925,147420175,147420175,147420175,147420175,147420175,272479650,272448400,372448400,147420175,147420175,147420175,147420175,147420175,272479650,272479650,147420175,147420175,147420175,147420175,147420175,247404550,247404550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c14 slv5_14 = true := by decide +kernel
private def slv5_15 : List Nat := [247404550,247404550,172495275,172495275,172495275,172495275,172495275,247404550,247388925,247404550,247388925,247404550,247404550,172495275,172495275,247404550,247404550,247404550,247404550,347388925,347388925,247388925,247404550,347388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c15 slv5_15 = true := by decide +kernel
private def slv5_16 : List Nat := [94748606,97404600,97404600,97404600,97404600,97495325,94591981,97495325,94591981,147388925,147388925,147388925,147388925,147388925,97420225,97420225,97420225,247388925,247388925,247388925,347388925,247388925,247388925,347388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c16 slv5_16 = true := by decide +kernel
private def slv5_17 : List Nat := [297479700,272479650,247404550,182264231,172495275,244591931,172495275,147420175,147420225,147420175,147388925,144686106,172448400,147388925,147388925,147388925,272479650,272448400,147420175,147420175,147420175,147388925,247404550,247388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c17 slv5_17 = true := by decide +kernel
private def slv5_18 : List Nat := [247404550,247388925,347388925,247404550,247388925,197420225,247388925,247388925,247404550,347388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) c18 slv5_18 = true := by decide +kernel
private def slg5 : List (List Nat) := [slv5_0,slv5_1,slv5_2,slv5_3,slv5_4,slv5_5,slv5_6,slv5_7,slv5_8,slv5_9,slv5_10,slv5_11,slv5_12,slv5_13,slv5_14,slv5_15,slv5_16,slv5_17,slv5_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg5ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) [12,18,25]) b codes) cB slg5 = true := by
  simp only [cB,slg5,zipOK,slv5_0ok,slv5_1ok,slv5_2ok,slv5_3ok,slv5_4ok,slv5_5ok,slv5_6ok,slv5_7ok,slv5_8ok,slv5_9ok,slv5_10ok,slv5_11ok,slv5_12ok,slv5_13ok,slv5_14ok,slv5_15ok,slv5_16ok,slv5_17ok,slv5_18ok,Bool.true_and]
private def slg : List (List (List Nat)) := [slg0,slg1,slg2,slg3,slg4,slg5]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slgrid : zipOK (fun a g => zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode a b x) a) b codes) cB g) rS slg = true := by
  simp only [rS,slg,zipOK,slg0ok,slg1ok,slg2ok,slg3ok,slg4ok,slg5ok,Bool.true_and]
private def lsv0_0 : List Nat := [166198400,41151425,169326525,47401425,44279550,47404550,282201506,282201506,285326506,282201506,47729431,279073381,279073381,279073381,286075762,279072131,41479956,41479431,282200256,285323381,47732556,44686106,44607556,285326506]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r0 lsv0_0 = true := by decide +kernel
private def lsv0_1 : List Nat := [47732556,47729431,169326525,169326525,172451525,166198400,166198400,173513162,166198400,166197775,41073700,41151425,169326525,47401425,169325900,172448400,44279850,44279550,47404550,172451525,47404550,47401425,166197775,41150800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r1 lsv0_1 = true := by decide +kernel
private def lsv0_2 : List Nat := [169325900,47400800,44278925,47403925,45841425,47403925,42713300,42710175,47400800,45835175,44279550,44279550,47404550,41151425,41151425,47732556,41073700,166198400,41151425,41151425,47401425,44279850,169326525,47404550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r2 lsv0_2 = true := by decide +kernel
private def lsv0_3 : List Nat := [47401425,47404550,44279550,47404550,44279550,47404550,166198400,41151425,169326525,170107775,47401425,47404550,166979650,39585175,44279550,47404550,47404550,39585175,166198400,166197775,41151425,41151425,169326525,47401425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r3 lsv0_3 = true := by decide +kernel
private def lsv0_4 : List Nat := [169325900,45835175,44279550,47404550,44279550,42710175,166198400,41151425,169326525,47401425,44279550,47404550,282201506,282201506,285326506,169326525,169326525,172451525,44279550,44279550,47404550,40698191,40698716,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r4 lsv0_4 = true := by decide +kernel
private def lsv0_5 : List Nat := [44279850,40696941,44686106,45841425,45841425,48966425,48966425,170622987,45841425,45841425,48966425,43810695,41151425,43889245,41479431,173513162,41151425,286075762,41150800,173513162,170622987,41479431,41151425,41150800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r5 lsv0_5 = true := by decide +kernel
private def lsv0_6 : List Nat := [282200256,41150800,166198400,43888320,44607556,47732556,166198400,166198400,44686106,44607556,166198400,166198400,285326506,47732556,166198400,47729431,41151425,41151425,166198400,166198400,41150800,166197775,41151425,41150800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r6 lsv0_6 = true := by decide +kernel
private def lsv0_7 : List Nat := [41151425,166198400,41151425,166198400,41151425,41073700,173510037,47729431,0,166197775,41073700,41151425,166198400,41151425,166198400,41151425,166198400,166198400,41073700,44686106,41073700,41073075,166198400,166198400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r7 lsv0_7 = true := by decide +kernel
private def lsv0_8 : List Nat := [166198400,166198400,41150800,41150800,49293806,166197775,41073075,166197775,49293806,41151425,41151425,41151425,41073700,47729431,41150800,41073700,41073700,41151425,41151425,41150800,41151425,41073700,41151425,49293806]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r8 lsv0_8 = true := by decide +kernel
private def lsv0_9 : List Nat := [41073700,41073700,41073075,41073700,169325900,47400800,279073381,0,44279550,169326525,44279550,44279850,44279550,169326525,44279550,47404550,172451525,47404550,169326525,44279550,169326525,44279550,42713300,170107775]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r9 lsv0_9 = true := by decide +kernel
private def lsv0_10 : List Nat := [172451525,42713300,47404550,169326525,47401425,169326525,47401425,279073381,47401425,41479956,286072637,279072131,41479956,41479431,169326525,169326525,169326525,169326525,169326525,169326525,44279850,41479956,44279850,44279225]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r10 lsv0_10 = true := by decide +kernel
private def lsv0_11 : List Nat := [169326525,169326525,169326525,169326525,47401425,0,47400800,48963300,170107775,48966425,41478706,170107775,48966425,47401425,47401425,47401425,41479956,47401425,47400800,172451525,172451525,47401425,47401425,48963300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r11 lsv0_11 = true := by decide +kernel
private def lsv0_12 : List Nat := [47401425,172451525,47401425,173232775,172451525,172451525,48966425,172451525,44278925,44278925,44278925,44278925,45841425,47403925,48966425,45841425,47403925,42713300,42713300,49293806,166979650,42713300,42710175,48963300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r12 lsv0_12 = true := by decide +kernel
private def lsv0_13 : List Nat := [169325900,48966425,47400800,45835175,48963300,173510037,169325900,44279225,169325900,49293806,166979650,44684856,166979650,48966425,48966425,47400800,47400800,48963300,45835175,45835175,49293806,45841725,48960175,172450900]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r13 lsv0_13 = true := by decide +kernel
private def lsv0_14 : List Nat := [48966425,44279550,47404550,44279550,47404550,44279550,47404550,285323381,172448400,280057462,280057462,44607556,44279550,44278925,44278925,285323381,47732556,44279550,44278925,44279550,44279850,47732556,44278925,44279850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r14 lsv0_14 = true := by decide +kernel
private def lsv0_15 : List Nat := [44279850,44279550,44279550,44278925,47403925,172448400,172448400,45841425,47404550,47404550,44686106,47404550,47403925,172448400,172448400,47404550,47404550,48966425,45841425,47403925,47403925,47403925,48966425,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r15 lsv0_15 = true := by decide +kernel
private def lsv0_16 : List Nat := [45841425,47732556,45841425,45841425,47404550,47403925,48966425,47404550,42713300,44279550,47404550,42710175,42713300,42713300,47729431,44279550,44279850,44279550,49293806,172448400,47404550,173229650,42713300,42710175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r16 lsv0_16 = true := by decide +kernel
private def lsv0_17 : List Nat := [42710175,49293806,45061100,47729431,42713300,42713300,173232775,42710175,47404550,173232775,48963300,44279850,44279850,44279225,47401425,47401425,172448400,172448400,48966425,47400800,45835175,48960175,172447775,48966425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r17 lsv0_17 = true := by decide +kernel
private def lsv0_18 : List Nat := [47401425,47400800,48963300,45835175,47401425,173232775,48966425,44279850,172448400,47401425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) r18 lsv0_18 = true := by decide +kernel
private def lsg0 : List (List Nat) := [lsv0_0,lsv0_1,lsv0_2,lsv0_3,lsv0_4,lsv0_5,lsv0_6,lsv0_7,lsv0_8,lsv0_9,lsv0_10,lsv0_11,lsv0_12,lsv0_13,lsv0_14,lsv0_15,lsv0_16,lsv0_17,lsv0_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg0ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,13,22]) b codes) rB lsg0 = true := by
  simp only [rB,lsg0,zipOK,lsv0_0ok,lsv0_1ok,lsv0_2ok,lsv0_3ok,lsv0_4ok,lsv0_5ok,lsv0_6ok,lsv0_7ok,lsv0_8ok,lsv0_9ok,lsv0_10ok,lsv0_11ok,lsv0_12ok,lsv0_13ok,lsv0_14ok,lsv0_15ok,lsv0_16ok,lsv0_17ok,lsv0_18ok,Bool.true_and]
private def lsv1_0 : List Nat := [266198400,41167050,269326525,47417050,44295175,47420175,182201506,182201506,185326506,182201506,47713806,179073381,179073381,179073381,186091387,179072131,41542456,41463806,182200256,185323381,47716931,44592356,44591931,185326506]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r0 lsv1_0 = true := by decide +kernel
private def lsv1_1 : List Nat := [47716931,47713806,269326525,269326525,272451525,266198400,266198400,273497537,266198400,266197775,41167450,41167050,269326525,47417050,269325900,272448400,44217350,44295175,47420175,272451525,47420175,47417050,266197775,41166425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r1 lsv1_1 = true := by decide +kernel
private def lsv1_2 : List Nat := [269325900,47416425,44294550,47419550,45857050,47419550,42728925,42725800,47416425,45850800,44295175,44295175,47420175,41167050,41167050,47716931,41167450,266198400,41167050,41167050,47417050,44217350,269326525,47420175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r2 lsv1_2 = true := by decide +kernel
private def lsv1_3 : List Nat := [47417050,47420175,44295175,47420175,44295175,47420175,266198400,41167050,269326525,270107775,47417050,47420175,266979650,39600800,44295175,47420175,47420175,39600800,266198400,266197775,41167050,41167050,269326525,47417050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r3 lsv1_3 = true := by decide +kernel
private def lsv1_4 : List Nat := [269325900,45850800,44295175,47420175,44295175,42725800,266198400,41167050,269326525,47417050,44295175,47420175,182201506,182201506,185326506,269326525,269326525,272451525,44295175,44295175,47420175,40698190,40776840,40775815]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r4 lsv1_4 = true := by decide +kernel
private def lsv1_5 : List Nat := [44217350,0,44592356,45857050,45857050,48982050,48982050,183122987,45857050,45857050,48982050,43810696,41167050,43811121,41463806,273497537,41167050,186091387,41166425,273497537,183122987,41463806,41167050,41166425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r5 lsv1_5 = true := by decide +kernel
private def lsv1_6 : List Nat := [182200256,41166425,266198400,0,44591931,47716931,266198400,266198400,44592356,44591931,266198400,266198400,185326506,47716931,266198400,47713806,41167050,41167050,266198400,266198400,41166425,266197775,41167050,41166425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r6 lsv1_6 = true := by decide +kernel
private def lsv1_7 : List Nat := [41167050,266198400,41167050,266198400,41167050,41167450,273494412,47713806,0,266197775,41167450,41167050,266198400,41167050,266198400,41167050,266198400,266198400,41167450,44592356,41167450,41166825,266198400,266198400]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r7 lsv1_7 = true := by decide +kernel
private def lsv1_8 : List Nat := [266198400,266198400,41166425,41166425,49278181,266197775,41166825,266197775,49278181,41167050,41167050,41167050,41167450,47713806,41166425,41167450,41167450,41167050,41167050,41166425,41167050,41167450,41167050,49278181]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r8 lsv1_8 = true := by decide +kernel
private def lsv1_9 : List Nat := [41167450,41167450,41166825,41167450,269325900,47416425,179073381,43809446,44295175,269326525,44295175,44217350,44295175,269326525,44295175,47420175,272451525,47420175,269326525,44295175,269326525,44295175,42728925,270107775]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r9 lsv1_9 = true := by decide +kernel
private def lsv1_10 : List Nat := [272451525,42728925,47420175,269326525,47417050,269326525,47417050,179073381,47417050,41542456,186088262,179072131,41542456,41463806,269326525,269326525,269326525,269326525,269326525,269326525,44217350,41542456,44217350,44216725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r10 lsv1_10 = true := by decide +kernel
private def lsv1_11 : List Nat := [269326525,269326525,269326525,269326525,47417050,0,47416425,48978925,270107775,48982050,41541206,270107775,48982050,47417050,47417050,47417050,41542456,47417050,47416425,272451525,272451525,47417050,47417050,48978925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r11 lsv1_11 = true := by decide +kernel
private def lsv1_12 : List Nat := [47417050,272451525,47417050,273232775,272451525,272451525,48982050,272451525,44294550,44294550,44294550,44294550,45857050,47419550,48982050,45857050,47419550,42728925,42728925,49278181,266979650,42728925,42725800,48978925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r12 lsv1_12 = true := by decide +kernel
private def lsv1_13 : List Nat := [269325900,48982050,47416425,45850800,48978925,273494412,269325900,44216725,269325900,49278181,266979650,44591106,266979650,48982050,48982050,47416425,47416425,48978925,45850800,45850800,49278181,45779225,48975800,272450900]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r13 lsv1_13 = true := by decide +kernel
private def lsv1_14 : List Nat := [48982050,44295175,47420175,44295175,47420175,44295175,47420175,185323381,272448400,267557462,267557462,44591931,44295175,44294550,44294550,185323381,47716931,44295175,44294550,44295175,44217350,47716931,44294550,44217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r14 lsv1_14 = true := by decide +kernel
private def lsv1_15 : List Nat := [44217350,44295175,44295175,44294550,47419550,272448400,272448400,45857050,47420175,47420175,44592356,47420175,47419550,272448400,272448400,47420175,47420175,48982050,45857050,47419550,47419550,47419550,48982050,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r15 lsv1_15 = true := by decide +kernel
private def lsv1_16 : List Nat := [45857050,47716931,45857050,45857050,47420175,47419550,48982050,47420175,42728925,44295175,47420175,42725800,42728925,42728925,47713806,44295175,44217350,44295175,49278181,272448400,47420175,273229650,42728925,42725800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r16 lsv1_16 = true := by decide +kernel
private def lsv1_17 : List Nat := [42725800,49278181,44998600,47713806,42728925,42728925,273232775,42725800,47420175,273232775,48978925,44217350,44217350,44216725,47417050,47417050,272448400,272448400,48982050,47416425,45850800,48975800,272447775,48982050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r17 lsv1_17 = true := by decide +kernel
private def lsv1_18 : List Nat := [47417050,47416425,48978925,45850800,47417050,273232775,48982050,44217350,272448400,47417050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) r18 lsv1_18 = true := by decide +kernel
private def lsg1 : List (List Nat) := [lsv1_0,lsv1_1,lsv1_2,lsv1_3,lsv1_4,lsv1_5,lsv1_6,lsv1_7,lsv1_8,lsv1_9,lsv1_10,lsv1_11,lsv1_12,lsv1_13,lsv1_14,lsv1_15,lsv1_16,lsv1_17,lsv1_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg1ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [3,14,21]) b codes) rB lsg1 = true := by
  simp only [rB,lsg1,zipOK,lsv1_0ok,lsv1_1ok,lsv1_2ok,lsv1_3ok,lsv1_4ok,lsv1_5ok,lsv1_6ok,lsv1_7ok,lsv1_8ok,lsv1_9ok,lsv1_10ok,lsv1_11ok,lsv1_12ok,lsv1_13ok,lsv1_14ok,lsv1_15ok,lsv1_16ok,lsv1_17ok,lsv1_18ok,Bool.true_and]
private def lsv2_0 : List Nat := [66229650,141135800,69357775,147385800,144263925,147388925,282248381,282248381,285373381,282248381,147729431,279120256,279120256,279120256,286028887,279119006,279276831,141479431,282247131,285370256,147732556,144842356,144607556,285373381]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r0 lsv2_0 = true := by decide +kernel
private def lsv2_1 : List Nat := [147732556,147729431,69357775,69357775,72482775,66229650,66229650,73513162,66229650,66229025,66073700,141135800,69357775,147385800,69357150,72479650,69357975,144263925,147388925,72482775,147388925,147385800,66229025,141135175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r1 lsv2_1 = true := by decide +kernel
private def lsv2_2 : List Nat := [69357150,147385175,144263300,147388300,145825800,147388300,142697675,142694550,147385175,145819550,144263925,144263925,147388925,141135800,141135800,147732556,66073700,66229650,141135800,141135800,147385800,69357975,69357775,147388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r2 lsv2_2 = true := by decide +kernel
private def lsv2_3 : List Nat := [147385800,147388925,144263925,147388925,144263925,147388925,66229650,141135800,69357775,70139025,147385800,147388925,67010900,139569550,144263925,147388925,147388925,139569550,66229650,66229025,141135800,141135800,69357775,147385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r3 lsv2_3 = true := by decide +kernel
private def lsv2_4 : List Nat := [69357150,145819550,144263925,147388925,144263925,142694550,66229650,141135800,69357775,147385800,144263925,147388925,282248381,282248381,285373381,69357775,69357775,72482775,144263925,144263925,147388925,140698191,0,65698092]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r4 lsv2_4 = true := by decide +kernel
private def lsv2_5 : List Nat := [69357975,140696941,144842356,145825800,145825800,148950800,148950800,70544862,145825800,145825800,148950800,68810670,141135800,68967170,141479431,73513162,141135800,286028887,141135175,73513162,70544862,141479431,141135800,141135175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r5 lsv2_5 = true := by decide +kernel
private def lsv2_6 : List Nat := [282247131,141135175,66229650,68966745,144607556,147732556,66229650,66229650,144842356,144607556,66229650,66229650,285373381,147732556,66229650,147729431,141135800,141135800,66229650,66229650,141135175,66229025,141135800,141135175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r6 lsv2_6 = true := by decide +kernel
private def lsv2_7 : List Nat := [141135800,66229650,141135800,66229650,141135800,66073700,73510037,147729431,0,66229025,66073700,141135800,66229650,141135800,66229650,141135800,66229650,66229650,66073700,144842356,66073700,66073075,66229650,66229650]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r7 lsv2_7 = true := by decide +kernel
private def lsv2_8 : List Nat := [66229650,66229650,141135175,141135175,149293806,66229025,66073075,66229025,149293806,141135800,141135800,141135800,66073700,147729431,141135175,66073700,66073700,141135800,141135800,141135175,141135800,66073700,141135800,149293806]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r8 lsv2_8 = true := by decide +kernel
private def lsv2_9 : List Nat := [66073700,66073700,66073075,66073700,69357150,147385175,279120256,0,144263925,69357775,144263925,69357975,144263925,69357775,144263925,147388925,72482775,147388925,69357775,144263925,69357775,144263925,142697675,70139025]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r9 lsv2_9 = true := by decide +kernel
private def lsv2_10 : List Nat := [72482775,142697675,147388925,69357775,147385800,69357775,147385800,279120256,147385800,279276831,286025762,279119006,279276831,141479431,69357775,69357775,69357775,69357775,69357775,69357775,69357975,279276831,69357975,69357350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r10 lsv2_10 = true := by decide +kernel
private def lsv2_11 : List Nat := [69357775,69357775,69357775,69357775,147385800,0,147385175,148947675,70139025,148950800,279275581,70139025,148950800,147385800,147385800,147385800,279276831,147385800,147385175,72482775,72482775,147385800,147385800,148947675]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r11 lsv2_11 = true := by decide +kernel
private def lsv2_12 : List Nat := [147385800,72482775,147385800,73264025,72482775,72482775,148950800,72482775,144263300,144263300,144263300,144263300,145825800,147388300,148950800,145825800,147388300,142697675,142697675,149293806,67010900,142697675,142694550,148947675]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r12 lsv2_12 = true := by decide +kernel
private def lsv2_13 : List Nat := [69357150,148950800,147385175,145819550,148947675,73510037,69357150,69357350,69357150,149293806,67010900,144841106,67010900,148950800,148950800,147385175,147385175,148947675,145819550,145819550,149293806,70919850,148944550,72482150]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r13 lsv2_13 = true := by decide +kernel
private def lsv2_14 : List Nat := [148950800,144263925,147388925,144263925,147388925,144263925,147388925,285370256,72479650,67260587,67260587,144607556,144263925,144263300,144263300,285370256,147732556,144263925,144263300,144263925,69357975,147732556,144263300,69357975]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r14 lsv2_14 = true := by decide +kernel
private def lsv2_15 : List Nat := [69357975,144263925,144263925,144263300,147388300,72479650,72479650,145825800,147388925,147388925,144842356,147388925,147388300,72479650,72479650,147388925,147388925,148950800,145825800,147388300,147388300,147388300,148950800,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r15 lsv2_15 = true := by decide +kernel
private def lsv2_16 : List Nat := [145825800,147732556,145825800,145825800,147388925,147388300,148950800,147388925,142697675,144263925,147388925,142694550,142697675,142697675,147729431,144263925,69357975,144263925,149293806,72479650,147388925,73260900,142697675,142694550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r16 lsv2_16 = true := by decide +kernel
private def lsv2_17 : List Nat := [142694550,149293806,70139225,147729431,142697675,142697675,73264025,142694550,147388925,73264025,148947675,69357975,69357975,69357350,147385800,147385800,72479650,72479650,148950800,147385175,145819550,148944550,72479025,148950800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r17 lsv2_17 = true := by decide +kernel
private def lsv2_18 : List Nat := [147385800,147385175,148947675,145819550,147385800,73264025,148950800,69357975,72479650,147385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) r18 lsv2_18 = true := by decide +kernel
private def lsg2 : List (List Nat) := [lsv2_0,lsv2_1,lsv2_2,lsv2_3,lsv2_4,lsv2_5,lsv2_6,lsv2_7,lsv2_8,lsv2_9,lsv2_10,lsv2_11,lsv2_12,lsv2_13,lsv2_14,lsv2_15,lsv2_16,lsv2_17,lsv2_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg2ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,11,22]) b codes) rB lsg2 = true := by
  simp only [rB,lsg2,zipOK,lsv2_0ok,lsv2_1ok,lsv2_2ok,lsv2_3ok,lsv2_4ok,lsv2_5ok,lsv2_6ok,lsv2_7ok,lsv2_8ok,lsv2_9ok,lsv2_10ok,lsv2_11ok,lsv2_12ok,lsv2_13ok,lsv2_14ok,lsv2_15ok,lsv2_16ok,lsv2_17ok,lsv2_18ok,Bool.true_and]
private def lsv3_0 : List Nat := [66245275,241135800,69373400,247385800,244263925,247388925,182264006,182264006,185389006,182264006,247713806,179135881,179135881,179135881,186028887,179134631,241776831,241463806,182262756,185385881,247716931,182342356,244591931,185389006]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r0 lsv3_0 = true := by decide +kernel
private def lsv3_1 : List Nat := [247716931,247713806,69373400,69373400,72498400,66245275,66245275,73497537,66245275,66244650,66245575,241135800,69373400,247385800,69372775,72495275,69217350,244263925,247388925,72498400,247388925,247385800,66244650,241135175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r1 lsv3_1 = true := by decide +kernel
private def lsv3_2 : List Nat := [69372775,247385175,244263300,247388300,245825800,247388300,242697675,242694550,247385175,245819550,244263925,244263925,247388925,241135800,241135800,247716931,66245575,66245275,241135800,241135800,247385800,69217350,69373400,247388925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r2 lsv3_2 = true := by decide +kernel
private def lsv3_3 : List Nat := [247385800,247388925,244263925,247388925,244263925,247388925,66245275,241135800,69373400,70154650,247385800,247388925,67026525,239569550,244263925,247388925,247388925,239569550,66245275,66244650,241135800,241135800,69373400,247385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r3 lsv3_3 = true := by decide +kernel
private def lsv3_4 : List Nat := [69372775,245819550,244263925,247388925,244263925,242694550,66245275,241135800,69373400,247385800,244263925,247388925,182264006,182264006,185389006,69373400,69373400,72498400,244263925,244263925,247388925,65698165,65854665,65854340]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r4 lsv3_4 = true := by decide +kernel
private def lsv3_5 : List Nat := [69217350,0,182342356,245825800,245825800,248950800,248950800,70372987,245825800,245825800,248950800,243810696,241135800,0,241463806,73497537,241135800,186028887,241135175,73497537,70372987,241463806,241135800,241135175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r5 lsv3_5 = true := by decide +kernel
private def lsv3_6 : List Nat := [182262756,241135175,66245275,68810497,244591931,247716931,66245275,66245275,182342356,244591931,66245275,66245275,185389006,247716931,66245275,247713806,241135800,241135800,66245275,66245275,241135175,66244650,241135800,241135175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r6 lsv3_6 = true := by decide +kernel
private def lsv3_7 : List Nat := [241135800,66245275,241135800,66245275,241135800,66245575,73494412,247713806,0,66244650,66245575,241135800,66245275,241135800,66245275,241135800,66245275,66245275,66245575,182342356,66245575,66244950,66245275,66245275]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r7 lsv3_7 = true := by decide +kernel
private def lsv3_8 : List Nat := [66245275,66245275,241135175,241135175,249278181,66244650,66244950,66244650,249278181,241135800,241135800,241135800,66245575,247713806,241135175,66245575,66245575,241135800,241135800,241135175,241135800,66245575,241135800,249278181]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r8 lsv3_8 = true := by decide +kernel
private def lsv3_9 : List Nat := [66245575,66245575,66244950,66245575,69372775,247385175,179135881,243809446,244263925,69373400,244263925,69217350,244263925,69373400,244263925,247388925,72498400,247388925,69373400,244263925,69373400,244263925,242697675,70154650]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r9 lsv3_9 = true := by decide +kernel
private def lsv3_10 : List Nat := [72498400,242697675,247388925,69373400,247385800,69373400,247385800,179135881,247385800,241776831,186025762,179134631,241776831,241463806,69373400,69373400,69373400,69373400,69373400,69373400,69217350,241776831,69217350,69216725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r10 lsv3_10 = true := by decide +kernel
private def lsv3_11 : List Nat := [69373400,69373400,69373400,69373400,247385800,0,247385175,248947675,70154650,248950800,241775581,70154650,248950800,247385800,247385800,247385800,241776831,247385800,247385175,72498400,72498400,247385800,247385800,248947675]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r11 lsv3_11 = true := by decide +kernel
private def lsv3_12 : List Nat := [247385800,72498400,247385800,73279650,72498400,72498400,248950800,72498400,244263300,244263300,244263300,244263300,245825800,247388300,248950800,245825800,247388300,242697675,242697675,249278181,67026525,242697675,242694550,248947675]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r12 lsv3_12 = true := by decide +kernel
private def lsv3_13 : List Nat := [69372775,248950800,247385175,245819550,248947675,73494412,69372775,69216725,69372775,249278181,67026525,182341106,67026525,248950800,248950800,247385175,247385175,248947675,245819550,245819550,249278181,70779225,248944550,72497775]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r13 lsv3_13 = true := by decide +kernel
private def lsv3_14 : List Nat := [248950800,244263925,247388925,244263925,247388925,244263925,247388925,185385881,72495275,67401212,67401212,244591931,244263925,244263300,244263300,185385881,247716931,244263925,244263300,244263925,69217350,247716931,244263300,69217350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r14 lsv3_14 = true := by decide +kernel
private def lsv3_15 : List Nat := [69217350,244263925,244263925,244263300,247388300,72495275,72495275,245825800,247388925,247388925,182342356,247388925,247388300,72495275,72495275,247388925,247388925,248950800,245825800,247388300,247388300,247388300,248950800,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r15 lsv3_15 = true := by decide +kernel
private def lsv3_16 : List Nat := [245825800,247716931,245825800,245825800,247388925,247388300,248950800,247388925,242697675,244263925,247388925,242694550,242697675,242697675,247713806,244263925,69217350,244263925,249278181,72495275,247388925,73276525,242697675,242694550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r16 lsv3_16 = true := by decide +kernel
private def lsv3_17 : List Nat := [242694550,249278181,69998600,247713806,242697675,242697675,73279650,242694550,247388925,73279650,248947675,69217350,69217350,69216725,247385800,247385800,72495275,72495275,248950800,247385175,245819550,248944550,72494650,248950800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r17 lsv3_17 = true := by decide +kernel
private def lsv3_18 : List Nat := [247385800,247385175,248947675,245819550,247385800,73279650,248950800,69217350,72495275,247385800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) r18 lsv3_18 = true := by decide +kernel
private def lsg3 : List (List Nat) := [lsv3_0,lsv3_1,lsv3_2,lsv3_3,lsv3_4,lsv3_5,lsv3_6,lsv3_7,lsv3_8,lsv3_9,lsv3_10,lsv3_11,lsv3_12,lsv3_13,lsv3_14,lsv3_15,lsv3_16,lsv3_17,lsv3_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg3ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [5,14,19]) b codes) rB lsg3 = true := by
  simp only [rB,lsg3,zipOK,lsv3_0ok,lsv3_1ok,lsv3_2ok,lsv3_3ok,lsv3_4ok,lsv3_5ok,lsv3_6ok,lsv3_7ok,lsv3_8ok,lsv3_9ok,lsv3_10ok,lsv3_11ok,lsv3_12ok,lsv3_13ok,lsv3_14ok,lsv3_15ok,lsv3_16ok,lsv3_17ok,lsv3_18ok,Bool.true_and]
private def lsv4_0 : List Nat := [266229650,141167050,269357775,147417050,144295175,147420175,82248381,82248381,85373381,82248381,147698181,79120256,79120256,79120256,86091387,79119006,79042456,141448181,82247131,85370256,147701306,82248606,144576306,85373381]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r0 lsv4_0 = true := by decide +kernel
private def lsv4_1 : List Nat := [147701306,147698181,269357775,269357775,272482775,266229650,266229650,273466287,266229650,266229025,266386200,141167050,269357775,147417050,269357150,272479650,144451725,144295175,147420175,272482775,147420175,147417050,266229025,141166425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r1 lsv4_1 = true := by decide +kernel
private def lsv4_2 : List Nat := [269357150,147416425,144294550,147419550,145857050,147419550,142728925,142725800,147416425,145850800,144295175,144295175,147420175,141167050,141167050,147701306,266386200,266229650,141167050,141167050,147417050,144451725,269357775,147420175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r2 lsv4_2 = true := by decide +kernel
private def lsv4_3 : List Nat := [147417050,147420175,144295175,147420175,144295175,147420175,266229650,141167050,269357775,270139025,147417050,147420175,267010900,139600800,144295175,147420175,147420175,139600800,266229650,266229025,141167050,141167050,269357775,147417050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r3 lsv4_3 = true := by decide +kernel
private def lsv4_4 : List Nat := [269357150,145850800,144295175,147420175,144295175,142725800,266229650,141167050,269357775,147417050,144295175,147420175,82248381,82248381,85373381,269357775,269357775,272482775,144295175,144295175,147420175,140698190,0,140775815]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r4 lsv4_4 = true := by decide +kernel
private def lsv4_5 : List Nat := [144451725,78275592,82248606,145857050,145857050,148982050,148982050,83044862,145857050,145857050,148982050,268810670,141167050,268967170,141448181,273466287,141167050,86091387,141166425,273466287,83044862,141448181,141167050,141166425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r5 lsv4_5 = true := by decide +kernel
private def lsv4_6 : List Nat := [82247131,141166425,266229650,0,144576306,147701306,266229650,266229650,82248606,144576306,266229650,266229650,85373381,147701306,266229650,147698181,141167050,141167050,266229650,266229650,141166425,266229025,141167050,141166425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r6 lsv4_6 = true := by decide +kernel
private def lsv4_7 : List Nat := [141167050,266229650,141167050,266229650,141167050,266386200,273463162,147698181,0,266229025,266386200,141167050,266229650,141167050,266229650,141167050,266229650,266229650,266386200,82248606,266386200,266385575,266229650,266229650]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r7 lsv4_7 = true := by decide +kernel
private def lsv4_8 : List Nat := [266229650,266229650,141166425,141166425,149262556,266229025,266385575,266229025,149262556,141167050,141167050,141167050,266386200,147698181,141166425,266386200,266386200,141167050,141167050,141166425,141167050,266386200,141167050,149262556]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r8 lsv4_8 = true := by decide +kernel
private def lsv4_9 : List Nat := [266386200,266386200,266385575,266386200,269357150,147416425,79120256,81466121,144295175,269357775,144295175,144451725,144295175,269357775,144295175,147420175,272482775,147420175,269357775,144295175,269357775,144295175,142728925,270139025]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r9 lsv4_9 = true := by decide +kernel
private def lsv4_10 : List Nat := [272482775,142728925,147420175,269357775,147417050,269357775,147417050,79120256,147417050,79042456,86088262,79119006,79042456,141448181,269357775,269357775,269357775,269357775,269357775,269357775,144451725,79042456,144451725,144451100]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r10 lsv4_10 = true := by decide +kernel
private def lsv4_11 : List Nat := [269357775,269357775,269357775,269357775,147417050,0,147416425,148978925,270139025,148982050,79041206,270139025,148982050,147417050,147417050,147417050,79042456,147417050,147416425,272482775,272482775,147417050,147417050,148978925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r11 lsv4_11 = true := by decide +kernel
private def lsv4_12 : List Nat := [147417050,272482775,147417050,273264025,272482775,272482775,148982050,272482775,144294550,144294550,144294550,144294550,145857050,147419550,148982050,145857050,147419550,142728925,142728925,149262556,267010900,142728925,142725800,148978925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r12 lsv4_12 = true := by decide +kernel
private def lsv4_13 : List Nat := [269357150,148982050,147416425,145850800,148978925,273463162,269357150,144451100,269357150,149262556,267010900,82247356,267010900,148982050,148982050,147416425,147416425,148978925,145850800,145850800,149262556,146013600,148975800,272482150]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r13 lsv4_13 = true := by decide +kernel
private def lsv4_14 : List Nat := [148982050,144295175,147420175,144295175,147420175,144295175,147420175,85370256,272479650,79838712,79838712,144576306,144295175,144294550,144294550,85370256,147701306,144295175,144294550,144295175,144451725,147701306,144294550,144451725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r14 lsv4_14 = true := by decide +kernel
private def lsv4_15 : List Nat := [144451725,144295175,144295175,144294550,147419550,272479650,272479650,145857050,147420175,147420175,82248606,147420175,147419550,272479650,272479650,147420175,147420175,148982050,145857050,147419550,147419550,147419550,148982050,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r15 lsv4_15 = true := by decide +kernel
private def lsv4_16 : List Nat := [145857050,147701306,145857050,145857050,147420175,147419550,148982050,147420175,142728925,144295175,147420175,142725800,142728925,142728925,147698181,144295175,144451725,144295175,149262556,272479650,147420175,273260900,142728925,142725800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r16 lsv4_16 = true := by decide +kernel
private def lsv4_17 : List Nat := [142725800,149262556,145232975,147698181,142728925,142728925,273264025,142725800,147420175,273264025,148978925,144451725,144451725,144451100,147417050,147417050,272479650,272479650,148982050,147416425,145850800,148975800,272479025,148982050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r17 lsv4_17 = true := by decide +kernel
private def lsv4_18 : List Nat := [147417050,147416425,148978925,145850800,147417050,273264025,148982050,144451725,272479650,147417050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) r18 lsv4_18 = true := by decide +kernel
private def lsg4 : List (List Nat) := [lsv4_0,lsv4_1,lsv4_2,lsv4_3,lsv4_4,lsv4_5,lsv4_6,lsv4_7,lsv4_8,lsv4_9,lsv4_10,lsv4_11,lsv4_12,lsv4_13,lsv4_14,lsv4_15,lsv4_16,lsv4_17,lsv4_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg4ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,11,21]) b codes) rB lsg4 = true := by
  simp only [rB,lsg4,zipOK,lsv4_0ok,lsv4_1ok,lsv4_2ok,lsv4_3ok,lsv4_4ok,lsv4_5ok,lsv4_6ok,lsv4_7ok,lsv4_8ok,lsv4_9ok,lsv4_10ok,lsv4_11ok,lsv4_12ok,lsv4_13ok,lsv4_14ok,lsv4_15ok,lsv4_16ok,lsv4_17ok,lsv4_18ok,Bool.true_and]
private def lsv5_0 : List Nat := [166245275,241151425,169373400,247401425,244279550,247404550,82264006,82264006,85389006,82264006,247698181,79135881,79135881,79135881,86075762,79134631,79136206,241448181,82262756,85385881,247701306,82186106,244576306,85389006]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_0ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r0 lsv5_0 = true := by decide +kernel
private def lsv5_1 : List Nat := [247701306,247698181,169373400,169373400,172498400,166245275,166245275,173466287,166245275,166244650,241386200,241151425,169373400,247401425,169372775,172495275,169451725,244279550,247404550,172498400,247404550,247401425,166244650,241150800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_1ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r1 lsv5_1 = true := by decide +kernel
private def lsv5_2 : List Nat := [169372775,247400800,244278925,247403925,245841425,247403925,242713300,242710175,247400800,245835175,244279550,244279550,247404550,241151425,241151425,247701306,241386200,166245275,241151425,241151425,247401425,169451725,169373400,247404550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_2ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r2 lsv5_2 = true := by decide +kernel
private def lsv5_3 : List Nat := [247401425,247404550,244279550,247404550,244279550,247404550,166245275,241151425,169373400,170154650,247401425,247404550,167026525,239585175,244279550,247404550,247404550,239585175,166245275,166244650,241151425,241151425,169373400,247401425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_3ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r3 lsv5_3 = true := by decide +kernel
private def lsv5_4 : List Nat := [169372775,245835175,244279550,247404550,244279550,242710175,166245275,241151425,169373400,247401425,244279550,247404550,82264006,82264006,85389006,169373400,169373400,172498400,244279550,244279550,247404550,165698165,165854665,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_4ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r4 lsv5_4 = true := by decide +kernel
private def lsv5_5 : List Nat := [169451725,78353716,82186106,245841425,245841425,248966425,248966425,82951112,245841425,245841425,248966425,243810695,241151425,0,241448181,173466287,241151425,86075762,241150800,173466287,82951112,241448181,241151425,241150800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_5ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r5 lsv5_5 = true := by decide +kernel
private def lsv5_6 : List Nat := [82262756,241150800,166245275,243888320,244576306,247701306,166245275,166245275,82186106,244576306,166245275,166245275,85389006,247701306,166245275,247698181,241151425,241151425,166245275,166245275,241150800,166244650,241151425,241150800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_6ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r6 lsv5_6 = true := by decide +kernel
private def lsv5_7 : List Nat := [241151425,166245275,241151425,166245275,241151425,241386200,173463162,247698181,0,166244650,241386200,241151425,166245275,241151425,166245275,241151425,166245275,166245275,241386200,82186106,241386200,241385575,166245275,166245275]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_7ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r7 lsv5_7 = true := by decide +kernel
private def lsv5_8 : List Nat := [166245275,166245275,241150800,241150800,249262556,166244650,241385575,166244650,249262556,241151425,241151425,241151425,241386200,247698181,241150800,241386200,241386200,241151425,241151425,241150800,241151425,241386200,241151425,249262556]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_8ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r8 lsv5_8 = true := by decide +kernel
private def lsv5_9 : List Nat := [241386200,241386200,241385575,241386200,169372775,247400800,79135881,81387997,244279550,169373400,244279550,169451725,244279550,169373400,244279550,247404550,172498400,247404550,169373400,244279550,169373400,244279550,242713300,170154650]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_9ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r9 lsv5_9 = true := by decide +kernel
private def lsv5_10 : List Nat := [172498400,242713300,247404550,169373400,247401425,169373400,247401425,79135881,247401425,79136206,86072637,79134631,79136206,241448181,169373400,169373400,169373400,169373400,169373400,169373400,169451725,79136206,169451725,169451100]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_10ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r10 lsv5_10 = true := by decide +kernel
private def lsv5_11 : List Nat := [169373400,169373400,169373400,169373400,247401425,0,247400800,248963300,170154650,248966425,79134956,170154650,248966425,247401425,247401425,247401425,79136206,247401425,247400800,172498400,172498400,247401425,247401425,248963300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_11ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r11 lsv5_11 = true := by decide +kernel
private def lsv5_12 : List Nat := [247401425,172498400,247401425,173279650,172498400,172498400,248966425,172498400,244278925,244278925,244278925,244278925,245841425,247403925,248966425,245841425,247403925,242713300,242713300,249262556,167026525,242713300,242710175,248963300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_12ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r12 lsv5_12 = true := by decide +kernel
private def lsv5_13 : List Nat := [169372775,248966425,247400800,245835175,248963300,173463162,169372775,169451100,169372775,249262556,167026525,82184856,167026525,248966425,248966425,247400800,247400800,248963300,245835175,245835175,249262556,171013600,248960175,172497775]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_13ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r13 lsv5_13 = true := by decide +kernel
private def lsv5_14 : List Nat := [248966425,244279550,247404550,244279550,247404550,244279550,247404550,85385881,172495275,79901212,79901212,244576306,244279550,244278925,244278925,85385881,247701306,244279550,244278925,244279550,169451725,247701306,244278925,169451725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_14ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r14 lsv5_14 = true := by decide +kernel
private def lsv5_15 : List Nat := [169451725,244279550,244279550,244278925,247403925,172495275,172495275,245841425,247404550,247404550,82186106,247404550,247403925,172495275,172495275,247404550,247404550,248966425,245841425,247403925,247403925,247403925,248966425,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_15ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r15 lsv5_15 = true := by decide +kernel
private def lsv5_16 : List Nat := [245841425,247701306,245841425,245841425,247404550,247403925,248966425,247404550,242713300,244279550,247404550,242710175,242713300,242713300,247698181,244279550,169451725,244279550,249262556,172495275,247404550,173276525,242713300,242710175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_16ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r16 lsv5_16 = true := by decide +kernel
private def lsv5_17 : List Nat := [242710175,249262556,170232975,247698181,242713300,242713300,173279650,242710175,247404550,173279650,248963300,169451725,169451725,169451100,247401425,247401425,172495275,172495275,248966425,247400800,245835175,248960175,172494650,248966425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_17ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r17 lsv5_17 = true := by decide +kernel
private def lsv5_18 : List Nat := [247401425,247400800,248963300,245835175,247401425,173279650,248966425,169451725,172495275,247401425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_18ok : zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) r18 lsv5_18 = true := by decide +kernel
private def lsg5 : List (List Nat) := [lsv5_0,lsv5_1,lsv5_2,lsv5_3,lsv5_4,lsv5_5,lsv5_6,lsv5_7,lsv5_8,lsv5_9,lsv5_10,lsv5_11,lsv5_12,lsv5_13,lsv5_14,lsv5_15,lsv5_16,lsv5_17,lsv5_18]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg5ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) [6,13,19]) b codes) rB lsg5 = true := by
  simp only [rB,lsg5,zipOK,lsv5_0ok,lsv5_1ok,lsv5_2ok,lsv5_3ok,lsv5_4ok,lsv5_5ok,lsv5_6ok,lsv5_7ok,lsv5_8ok,lsv5_9ok,lsv5_10ok,lsv5_11ok,lsv5_12ok,lsv5_13ok,lsv5_14ok,lsv5_15ok,lsv5_16ok,lsv5_17ok,lsv5_18ok,Bool.true_and]
private def lsg : List (List (List Nat)) := [lsg0,lsg1,lsg2,lsg3,lsg4,lsg5]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsgrid : zipOK (fun a g => zipOK (fun b codes => zipOK ((fun a b x => verifyPair 24612929 targD tabCode b a x) a) b codes) rB g) cS lsg = true := by
  simp only [cS,lsg,zipOK,lsg0ok,lsg1ok,lsg2ok,lsg3ok,lsg4ok,lsg5ok,Bool.true_and]
private theorem all_ok : ∀ r ∈ rA, ∀ c ∈ cA, ∃ x, verifyPair 24612929 targD tabCode r c x = true := by
  intro r hr c hc
  rcases List.mem_append.mp hr with hr|hr <;> rcases List.mem_append.mp hc with hc|hc
  · exact check_layers ssgrid r hr c (by simpa [cSS] using hc)
  · exact check_layers slgrid r hr c hc
  · exact check_layers lsgrid c hc r hr
  · have r4 := of_decide_eq_true (List.all_eq_true.mp rfour r hr)
    have c4 := of_decide_eq_true (List.all_eq_true.mp cfour c hc)
    exact ⟨0, by simp [verifyPair,r4,c4]⟩
end PEqualNP.Outside.L_meta_61241_aux

open PEqualNP.Outside.L_meta_61241_aux

theorem PEqualNP.Outside.L_meta_61241 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 24612929 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,h⟩
  apply finish_six 24612929 targD tabCode rA cA dsmall domain_ok well f_spec rmin cmin rscan cscan _ _ all_ok gs len h
  · exact fun v hv => of_decide_eq_true (List.all_eq_true.mp rnodup v hv)
  · exact fun v hv => of_decide_eq_true (List.all_eq_true.mp cnodup v hv)
