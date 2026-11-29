import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61539_aux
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

private def cols : List (List M) :=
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
[11,12,18,21],
[11,14,18,21]]

private def grid : List (List Nat) :=
[[233576076,45778976,38818675,45778951,38803050,45778951,38818675,38818675,45763351,113943675,214021800,239021800,239021800,239021800,239021800,314021800,339021800,138943675,138943675,138943675,138943675,246076076,138787425,283576076,313943675,338943675,238787425,246076076,339021800,113974925,83435226,138974925,138818675,83419601,83435201,238803050,83435201,113943675,113943675,95778951,214021800,214021800,314021800,95935201,313943675,113974925,113974925,214037425,239037425,239037425,138974925,138974925,138974925],
[135075976,47341476,38818675,47341451,38803050,47341451,38818675,38818675,47325851,113943675,214021800,239021800,239021800,239021800,239021800,314021800,339021800,138943675,138943675,138943675,138943675,147575976,138787425,147575976,313943675,338943675,238787425,185075976,339021800,113974925,84997726,138974925,138818675,84982101,84997701,238803050,84997701,113943675,113943675,97341451,214021800,214021800,314021800,97497701,313943675,113974925,113974925,214037425,239037425,239037425,138974925,138974925,138974925],
[130385551,42650851,38818050,251377757,38802425,276377757,38818050,38818050,42635226,113943050,214021175,239021175,239021175,239021175,239021175,314021175,339021175,138943050,138943050,138943050,138943050,142885551,138786800,72887857,313943050,338943050,238786800,72712607,339021175,113974300,80307101,138974300,138818050,80291476,330354301,238802425,85290732,113943050,113943050,92807101,214021175,214021175,314021175,92650851,313943050,113974300,113974300,214036800,239036800,239036800,138974300,138974300,138974300],
[130385551,151396507,38818050,42647701,38802425,42647701,38818050,38818050,176396507,113943050,214021175,239021175,239021175,239021175,239021175,314021175,339021175,138943050,138943050,138943050,138943050,142885551,138786800,71162582,313943050,338943050,238786800,71309832,339021175,113974300,330432426,138974300,138818050,83740707,80303951,238802425,80303951,113943050,113943050,92647701,214021175,214021175,314021175,92803951,313943050,113974300,113974300,214036800,239036800,239036800,138974300,138974300,138974300],
[135075976,47338351,47338351,47419726,47419726,47419726,47322726,47322726,47322726,184919726,135075976,135075976,135075976,135075976,135075976,135075976,135075976,147419726,230838069,147575976,147575976,147575976,147575976,147575976,185075976,185075976,185075976,185075976,185075976,84994601,84994601,84978976,84978976,84978976,84919726,84919726,84919726,97419726,97494601,97494601,97478976,97478976,97478976,97338351,97338351,184994601,184994601,134919726,134919726,134919726,147338351,147338351,230791194],
[233576076,45857326,45772701,45772701,45772701,45772701,45757076,45841701,45841701,233576076,283341701,245841701,130775563,246076076,246076076,283576076,283576076,233576076,233576076,233576076,233576076,246076076,283576076,283576076,233576076,233576076,246076076,246076076,283576076,83428951,83357326,83413326,83341701,83341701,83428951,83428951,83428951,95928951,95928951,95772701,95841701,95913326,95757076,95928951,95928951,233341701,245757076,283413326,245757076,130713063,283413326,233341701,233341701],
[14518275,45076600,45076600,45060975,45060975,45060975,39602950,39602950,39602950,64658900,64674525,64518275,64674525,64518275,64674525,64674525,64674525,64502650,64658900,64502650,64658900,239819826,64658900,64658900,64674525,64674525,64674525,64674525,64674525,114518275,264658900,214502650,264658900,264658900,164674525,164674525,164674525,114487025,114487025,114487025,214487025,214487025,314487025,214487025,314487025,264658900,114518275,164674525,164518275,164674525,214502650,264502650,264658900],
[14524525,47342100,39524575,39508950,39508950,39508950,39524575,47342100,47342100,64665150,64680775,64524525,64680775,64524525,64680775,64680775,64680775,64508900,64665150,64508900,64665150,71280455,64665150,64665150,64680775,64680775,64680775,64680775,64680775,114524525,264665150,214508900,264665150,264665150,164680775,164680775,164680775,114493275,114493275,114493275,214493275,214493275,314493275,214493275,314493275,264665150,114524525,164680775,164524525,164680775,214508900,264508900,264665150],
[14517650,41948475,41948475,41932850,41932850,41932850,39602325,39602325,39602325,64658275,64673900,64517650,64673900,64517650,64673900,64673900,64673900,64502025,64658275,64502025,64658275,239819826,64658275,64658275,64673900,64673900,64673900,64673900,64673900,114517650,264658275,214502025,264658275,264658275,164673900,164673900,164673900,114486400,114486400,114486400,214486400,214486400,314486400,214486400,314486400,264658275,114517650,164673900,164517650,164673900,214502025,264502025,264658275],
[14523900,46164430,39523950,39508325,39508325,39508325,39523950,39602425,46164430,64664525,64680150,64523900,64680150,64523900,64680150,64680150,64680150,64508275,64664525,64508275,64664525,139757426,64664525,64664525,64680150,64680150,64680150,64680150,64680150,114523900,264664525,214508275,264664525,264664525,164680150,164680150,164680150,114492650,114492650,114492650,214492650,214492650,314492650,214492650,314492650,264664525,114523900,164680150,164523900,164680150,214508275,264508275,264664525],
[14524525,47342100,39524575,39508950,39508950,39508950,39524575,47342100,47342100,64665150,64680775,64524525,64680775,64524525,64680775,64680775,64680775,64508900,64665150,64508900,64665150,69717955,64665150,64665150,64680775,64680775,64680775,64680775,64680775,114524525,264665150,214508900,264665150,264665150,164680775,164680775,164680775,114493275,114493275,114493275,214493275,214493275,314493275,214493275,314493275,264665150,114524525,164680775,164524525,164680775,214508900,264508900,264665150],
[14524525,39602950,39524575,39508950,39508950,39508950,39524575,39602950,39602950,64665150,64680775,64524525,64680775,64524525,64680775,64680775,64680775,64508900,64665150,64508900,64665150,239819826,64665150,64665150,64680775,64680775,64680775,64680775,64680775,114524525,264665150,214508900,264665150,264665150,164680775,164680775,164680775,114493275,114493275,114493275,214493275,214493275,314493275,214493275,314493275,264665150,114524525,164680775,164524525,164680775,214508900,264508900,264665150],
[16080775,41168475,41168475,41152850,41152850,41152850,45077325,45077325,45077325,66221400,66237025,66080775,66237025,66080775,66237025,66237025,66237025,66065150,66221400,66065150,66221400,141322851,66221400,66221400,66237025,66237025,66237025,66237025,66237025,116080775,266221400,216065150,266221400,266221400,166237025,166237025,166237025,116049525,116049525,116049525,216049525,216049525,316049525,216049525,316049525,266221400,116080775,166237025,166080775,166237025,216065150,266065150,266221400],
[16090150,41090225,45780200,45764575,45764575,45764575,45780200,41090225,41090225,66230775,66246400,66090150,66246400,66090150,66246400,66246400,66246400,66074525,66230775,66074525,66230775,72842230,66230775,66230775,66246400,66246400,66246400,66246400,66246400,116090150,266230775,216074525,266230775,266230775,166246400,166246400,166246400,116058900,116058900,116058900,216058900,216058900,316058900,216058900,316058900,266230775,116090150,166246400,166090150,166246400,216074525,266074525,266230775],
[19205150,41949725,41949725,41934100,41934100,41934100,44296075,44296075,44296075,69345775,69361400,69205150,69361400,69205150,69361400,69361400,69361400,69189525,69345775,69189525,69345775,144450976,69345775,69345775,69361400,69361400,69361400,69361400,69361400,119205150,269345775,219189525,269345775,269345775,169361400,169361400,169361400,119173900,119173900,119173900,219173900,219173900,319173900,219173900,319173900,269345775,119205150,169361400,169205150,169361400,219189525,269189525,269345775],
[20773900,45858575,45773950,45758325,45758325,45758325,45773950,45858575,45858575,70914525,70930150,70773900,70930150,70773900,70930150,70930150,70930150,70758275,70914525,70758275,70914525,246076076,70914525,70914525,70930150,70930150,70930150,70930150,70930150,120773900,270914525,220758275,270914525,270914525,170930150,170930150,170930150,120742650,120742650,120742650,220742650,220742650,320742650,220742650,320742650,270914525,120773900,170930150,170773900,170930150,220758275,270758275,270914525],
[17652650,42652725,42649575,42633950,42633950,42633950,42649575,42652725,42652725,67793275,67808900,67652650,67808900,67652650,67808900,67808900,67808900,67637025,67793275,67637025,67793275,72839105,67793275,67793275,67808900,67808900,67808900,67808900,67808900,117652650,267793275,217637025,267793275,267793275,167808900,167808900,167808900,117621400,117621400,117621400,217621400,217621400,317621400,217621400,317621400,267793275,117652650,167808900,167652650,167808900,217637025,267637025,267793275],
[17649525,45077325,42649575,42633950,42633950,42633950,42649575,45077325,45077325,67790150,67805775,67649525,67805775,67649525,67805775,67805775,67805775,67633900,67790150,67633900,67790150,142885551,67790150,67790150,67805775,67805775,67805775,67805775,67805775,117649525,267790150,217633900,267790150,267790150,167805775,167805775,167805775,117618275,117618275,117618275,217618275,217618275,317618275,217618275,317618275,267790150,117649525,167805775,167649525,167805775,217633900,267633900,267790150],
[16079525,41167225,41167225,41151600,41151600,41151600,40383575,40383575,40383575,66220150,66235775,66079525,66235775,66079525,66235775,66235775,66235775,66063900,66220150,66063900,66220150,141322851,66220150,66220150,66235775,66235775,66235775,66235775,66235775,116079525,266220150,216063900,266220150,266220150,166235775,166235775,166235775,116048275,116048275,116048275,216048275,216048275,316048275,216048275,316048275,266220150,116079525,166235775,166079525,166235775,216063900,266063900,266220150],
[16088900,41088975,41088975,47713805,40368050,47713805,41088975,41088975,41088975,66229525,66245150,66088900,66245150,66088900,66245150,66245150,66245150,66073275,66229525,66073275,66229525,141323051,66229525,66229525,66245150,66245150,66245150,66245150,66245150,116088900,266229525,216073275,266229525,266229525,166245150,166245150,166245150,116057650,116057650,116057650,216057650,216057650,316057650,216057650,316057650,266229525,116088900,166245150,166088900,166245150,216073275,266073275,266229525],
[19204525,44295350,44295350,44279725,44279725,44279725,40384200,40384200,40384200,69345150,69360775,69204525,69360775,69204525,69360775,69360775,69360775,69188900,69345150,69188900,69345150,144450976,69345150,69345150,69360775,69360775,69360775,69360775,69360775,119204525,269345150,219188900,269345150,269345150,169360775,169360775,169360775,119173275,119173275,119173275,219173275,219173275,319173275,219173275,319173275,269345150,119204525,169360775,169204525,169360775,219188900,269188900,269345150],
[22338900,47338975,47338975,47404725,47404725,47404725,47338975,47338975,47338975,72479525,72495150,72338900,72495150,72338900,72495150,72495150,72495150,72323275,72479525,72323275,72479525,147575976,72479525,72479525,72495150,72495150,72495150,72495150,72495150,122338900,272479525,222323275,272479525,272479525,172495150,172495150,172495150,122307650,122307650,122307650,222307650,222307650,322307650,222307650,322307650,272479525,122338900,172495150,172338900,172495150,222323275,272323275,272479525],
[19217025,44217100,44217075,44201450,44201450,44201450,44217075,44217100,44217100,69357650,69373275,69217025,69373275,69217025,69373275,69373275,69373275,69201400,69357650,69201400,69357650,244513576,69357650,69357650,69373275,69373275,69373275,69373275,69373275,119217025,269357650,219201400,269357650,269357650,169373275,169373275,169373275,119185775,119185775,119185775,219185775,219185775,319185775,219185775,319185775,269357650,119217025,169373275,169217025,169373275,219201400,269201400,269357650],
[22342025,47342100,47342075,47326450,47326450,47326450,47342075,47342100,47342100,72482650,72498275,72342025,72498275,72342025,72498275,72498275,72498275,72326400,72482650,72326400,72482650,147572851,72482650,72482650,72498275,72498275,72498275,72498275,72498275,122342025,272482650,222326400,272482650,272482650,172498275,172498275,172498275,122310775,122310775,122310775,222310775,222310775,322310775,222310775,322310775,272482650,122342025,172498275,172342025,172498275,222326400,272326400,272482650],
[16090150,41090225,45780200,45764575,45764575,45764575,45780200,41090225,41090225,66230775,66246400,66090150,66246400,66090150,66246400,66246400,66246400,66074525,66230775,66074525,66230775,69717855,66230775,66230775,66246400,66246400,66246400,66246400,66246400,116090150,266230775,216074525,266230775,266230775,166246400,166246400,166246400,116058900,116058900,116058900,216058900,216058900,316058900,216058900,316058900,266230775,116090150,166246400,166090150,166246400,216074525,266074525,266230775],
[16090150,41090225,41090225,41152850,41152850,41152850,41090225,41090225,41090225,66230775,66246400,66090150,66246400,66090150,66246400,66246400,66246400,66074525,66230775,66074525,66230775,141322851,66230775,66230775,66246400,66246400,66246400,66246400,66246400,116090150,266230775,216074525,266230775,266230775,166246400,166246400,166246400,116058900,116058900,116058900,216058900,216058900,316058900,216058900,316058900,266230775,116090150,166246400,166090150,166246400,216074525,266074525,266230775],
[17652650,42652725,42649575,42633950,42633950,42633950,42649575,42652725,42652725,67793275,67808900,67652650,67808900,67652650,67808900,67808900,67808900,67637025,67793275,67637025,67793275,66590355,67793275,67793275,67808900,67808900,67808900,67808900,67808900,117652650,267793275,217637025,267793275,267793275,167808900,167808900,167808900,117621400,117621400,117621400,217621400,217621400,317621400,217621400,317621400,267793275,117652650,167808900,167652650,167808900,217637025,267637025,267793275],
[17652650,42652725,42652725,45061600,45061600,45061600,42652725,42652725,42652725,67793275,67808900,67652650,67808900,67652650,67808900,67808900,67808900,67637025,67793275,67637025,67793275,142882426,67793275,67793275,67808900,67808900,67808900,67808900,67808900,117652650,267793275,217637025,267793275,267793275,167808900,167808900,167808900,117621400,117621400,117621400,217621400,217621400,317621400,217621400,317621400,267793275,117652650,167808900,167652650,167808900,217637025,267637025,267793275],
[19217650,44217725,44217700,44202075,44202075,44202075,44217700,44217725,44217725,69358275,69373900,69217650,69373900,69217650,69373900,69373900,69373900,69202025,69358275,69202025,69358275,144450976,69358275,69358275,69373900,69373900,69373900,69373900,69373900,119217650,269358275,219202025,269358275,269358275,169373900,169373900,169373900,119186400,119186400,119186400,219186400,219186400,319186400,219186400,319186400,269358275,119217650,169373900,169217650,169373900,219202025,269202025,269358275],
[20780150,45780225,45780200,45764575,45764575,45764575,45780200,45780225,45780225,70920775,70936400,70780150,70936400,70780150,70936400,70936400,70936400,70764525,70920775,70764525,70920775,246069826,70920775,70920775,70936400,70936400,70936400,70936400,70936400,120780150,270920775,220764525,270920775,270920775,170936400,170936400,170936400,120748900,120748900,120748900,220748900,220748900,320748900,220748900,320748900,270920775,120780150,170936400,170780150,170936400,220764525,270764525,270920775]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fr : allFour rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fc : allFour cols = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sr : scan (clauses 27998371 false) rows 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sc : scan (clauses 27998371 true) cols 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem ok : gridOK 27998371 rows cols grid = true := by decide +kernel

end PEqualNP.Outside.L_meta_61539_aux

open PEqualNP.Outside.L_meta_61539_aux

theorem PEqualNP.Outside.L_meta_61539 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 27998371 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,h⟩
  exact exclude 27998371 rows cols grid sr sc fr fc ok gs len h
