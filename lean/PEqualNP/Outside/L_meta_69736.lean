import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69736_aux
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

inductive AxisTree where
  | nil
  | leaf (x : Nat)
  | fork (op : Bool) (a b : AxisTree)
def axisShapes : Nat → List Nat → List AxisTree
  | 0,l => .nil :: l.map AxisTree.leaf
  | d+1,l => .nil :: l.map AxisTree.leaf ++ (parts l).flatMap (fun (a,b) =>
      if a.isEmpty || b.isEmpty then [] else (axisShapes d a).flatMap fun s =>
        (axisShapes d b).flatMap fun t => [AxisTree.fork false s t, AxisTree.fork true s t])
private lemma nil_shape (d : Nat) (l : List Nat) : AxisTree.nil ∈ axisShapes d l := by
  cases d <;> simp [axisShapes]
private lemma leaf_shape (d : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) :
    AxisTree.leaf x ∈ axisShapes d l := by
  cases d <;> simp [axisShapes,h]
def combineMask (op : Bool) (x y : Nat) : Nat := if op then x &&& y else x ||| y
def menu : AxisTree → List Nat
  | .nil => [0,31]
  | .leaf x => [0,31,(Fin.ofNat 32 x).val]
  | .fork op s t => 0 :: 31 :: ((menu s).flatMap fun x => (menu t).map (combineMask op x)).eraseDups
private lemma menu_consts (s : AxisTree) : 0 ∈ menu s ∧ 31 ∈ menu s := by cases s <;> simp [menu]
private lemma fullbit : ∀ i : Fin 5, (31:Nat).testBit i.val = true := by decide +kernel
def realizesAxis (axis : Bool) (t : Tr) (s : AxisTree) := ∀ j : Fin 5,
  ∃ x ∈ menu s, ∀ i : Fin 5, atCell axis i j ∈ tv t ↔ x.testBit i.val = true
def axisCovers (axis : Bool) (l : List Nat) (t : Tr) := ∀ u ∈ leaves t,
  (∃ x ∈ l, u = den axis (Fin.ofNat 32 x)) ∨ (∃ m, u = den (!axis) m)
private lemma one_axis {axis : Bool} {u : Tab} {m : M} (e : u = den (!axis) m) :
    realizesAxis axis (.leaf u) .nil := by
  subst u
  intro j
  cases h : bit m j
  · refine ⟨0,by simp [menu],?_⟩
    intro i; cases axis <;> simp [tv,den,atCell,h]
  · refine ⟨31,by simp [menu],?_⟩
    intro i; cases axis <;> simp [tv,den,atCell,h,fullbit]
private lemma tvUnion (a b : Tr) (p : Cell) : p ∈ tv (.node false a b) ↔ p ∈ tv a ∨ p ∈ tv b := Iff.rfl
private lemma tvInter (a b : Tr) (p : Cell) : p ∈ tv (.node true a b) ↔ p ∈ tv a ∧ p ∈ tv b := Iff.rfl
private lemma merge_menu {axis op : Bool} {t u : Tr} {s z : AxisTree}
    (a : realizesAxis axis t s) (b : realizesAxis axis u z) :
    realizesAxis axis (.node op t u) (.fork op s z) := by
  intro j
  obtain ⟨x,hx,e⟩ := a j
  obtain ⟨y,hy,f⟩ := b j
  refine ⟨combineMask op x y,?_,?_⟩
  · apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
    apply List.mem_eraseDups.mpr
    exact List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩
  · intro i
    cases op <;> simp [tvUnion,tvInter,combineMask,Nat.testBit_or,Nat.testBit_and,e i,f i]
private lemma collapse_left {axis op : Bool} {t u : Tr} {s : AxisTree}
    (a : realizesAxis axis t .nil) (b : realizesAxis axis u s) :
    realizesAxis axis (.node op t u) s := by
  intro j
  obtain ⟨x,hx,e⟩ := a j
  obtain ⟨y,hy,f⟩ := b j
  have h : x=0 ∨ x=31 := by simpa [menu] using hx
  rcases h with rfl|rfl <;> cases op
  · exact ⟨y,hy,fun i => by simp [tvUnion,tvInter,e i,f i]⟩
  · exact ⟨0,(menu_consts s).1,fun i => by simp [tvUnion,tvInter,e i]⟩
  · exact ⟨31,(menu_consts s).2,fun i => by simp [tvUnion,tvInter,e i,fullbit]⟩
  · exact ⟨y,hy,fun i => by simp [tvUnion,tvInter,e i,f i,fullbit]⟩
private lemma collapse_right {axis op : Bool} {t u : Tr} {s : AxisTree}
    (a : realizesAxis axis t s) (b : realizesAxis axis u .nil) :
    realizesAxis axis (.node op t u) s := by
  intro j
  obtain ⟨x,hx,f⟩ := collapse_left (op:=op) b a j
  exact ⟨x,hx,fun i => by
    rw [← f i]; cases op <;> simp [tv,or_comm,and_comm]⟩
private lemma no_axis {axis : Bool} (t : Tr) (h : axisCovers axis [] t) : realizesAxis axis t .nil := by
  induction t with
  | leaf u =>
    rcases h u (by simp [leaves]) with ⟨_,hm,_⟩ | ⟨m,e⟩
    · simp at hm
    · exact one_axis e
  | node op a b ia ib =>
    exact collapse_left (ia (fun u hu => h u (List.mem_append_left _ hu)))
      (ib (fun u hu => h u (List.mem_append_right _ hu)))
private lemma part_sizes {a b l : List Nat} (e : (a,b) ∈ parts l) :
    a.length+b.length=l.length ∧ (a=[] → b=l) ∧ (b=[] → a=l) := by
  induction l generalizing a b with
  | nil => simp [parts] at e; obtain ⟨rfl,rfl⟩ := e; simp
  | cons x xs ih =>
    obtain ⟨⟨r,s⟩,h,mem⟩ := List.mem_flatMap.mp e
    obtain ⟨hsize,hleft,hright⟩ := ih h
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with ⟨av,bv⟩|⟨av,bv⟩
    · subst a; subst b
      exact ⟨by simp; omega,by simp,fun z => by rw [hright z]⟩
    · subst a; subst b
      exact ⟨by simp; omega,fun z => by rw [hleft z],by simp⟩
private lemma axis_split {axis op : Bool} {l : List Nat} {t u : Tr}
    (h : axisCovers axis l (.node op t u)) (nd : (leaves (.node op t u)).Nodup) :
    ∃ a b, (a,b) ∈ parts l ∧ axisCovers axis a t ∧ axisCovers axis b u := by
  classical
  let p := fun x => decide (den axis (Fin.ofNat 32 x) ∈ leaves t)
  refine ⟨l.filter p,l.filter (fun x => !(p x)),parts_filter l p,?_,?_⟩
  · intro v hv
    rcases h v (List.mem_append_left _ hv) with ⟨x,hx,rfl⟩|hh
    · exact Or.inl ⟨x,List.mem_filter.mpr ⟨hx,by simpa [p] using hv⟩,rfl⟩
    · exact Or.inr hh
  · intro v hv
    rcases h v (List.mem_append_right _ hv) with ⟨x,hx,rfl⟩|hh
    · have no : den axis (Fin.ofNat 32 x) ∉ leaves t := fun hh => (List.nodup_append'.mp nd).2.2 hh hv
      exact Or.inl ⟨x,List.mem_filter.mpr ⟨hx,by simpa only [p,Bool.not_eq_true',decide_eq_false_iff_not] using no⟩,rfl⟩
    · exact Or.inr hh
private theorem axis_project (axis : Bool) (t : Tr) (l : List Nat) (d : Nat)
    (size : l.length ≤ d) (c : axisCovers axis l t) (nd : (leaves t).Nodup) :
    ∃ s ∈ axisShapes d l, realizesAxis axis t s := by
  induction t generalizing l d with
  | leaf v =>
    rcases c v (by simp [leaves]) with ⟨x,hx,rfl⟩|⟨m,e⟩
    · refine ⟨.leaf x,leaf_shape d l x hx,?_⟩
      intro j
      refine ⟨(Fin.ofNat 32 x).val,by simp [menu],?_⟩
      intro i; cases axis <;> rfl
    · exact ⟨.nil,nil_shape d l,one_axis e⟩
  | node op t u it iu =>
    obtain ⟨a,b,ab,ha,hb⟩ := axis_split c nd
    obtain ⟨da,db,_⟩ := List.nodup_append'.mp nd
    obtain ⟨lens,emptyA,emptyB⟩ := part_sizes ab
    by_cases ea : a=[]
    · have el := emptyA ea
      subst a; subst b
      obtain ⟨s,hs,ok⟩ := iu _ _ size hb db
      exact ⟨s,hs,collapse_left (no_axis t ha) ok⟩
    by_cases eb : b=[]
    · have el := emptyB eb
      subst b; subst a
      obtain ⟨s,hs,ok⟩ := it _ _ size ha da
      exact ⟨s,hs,collapse_right ok (no_axis u hb)⟩
    have za : 0<a.length := List.length_pos_iff.mpr ea
    have zb : 0<b.length := List.length_pos_iff.mpr eb
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨s,hs,st⟩ := it a d (by omega) ha da
      obtain ⟨z,hz,zt⟩ := iu b d (by omega) hb db
      refine ⟨.fork op s z,?_,merge_menu st zt⟩
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨(a,b),ab,?_⟩
      simp only [List.isEmpty_iff, Bool.or_eq_true,ea,eb,false_or,if_false]
      apply List.mem_flatMap.mpr
      refine ⟨s,hs,List.mem_flatMap.mpr ⟨z,hz,?_⟩⟩
      cases op <;> simp


def maskCode : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| maskCode xs
private lemma memMask (l : List Nat) (x : Nat) : (maskCode l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [maskCode]
  | cons a l ih => simp only [maskCode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]; tauto
def included (v w : Nat) := (v &&& w) == v
private lemma bit_included {v w x : Nat} (h : included v w = true) (hx : v.testBit x = true) :
    w.testBit x = true := by
  have eq : v &&& w = v := beq_iff_eq.mp h
  have z := congrArg (fun k : Nat => k.testBit x) eq
  simpa only [Nat.testBit_and,hx,Bool.true_and] using z
abbrev Pool := List (List Nat)
def poolHas (w : Pool) (need : Nat) := w.any fun v => included need (maskCode v)
def unionVals (op : Bool) (x y : List Nat) := 0 :: 31 :: (x.flatMap (fun u => y.map (combineMask op u)))
def poolStep (f : List Nat → Pool) (l : List Nat) :=
  (poolHas (f l) (maskCode [0,31]) && (l.all (fun x => poolHas (f l) (maskCode [0,31,(Fin.ofNat 32 x).val])))) &&
    (parts l).all fun (a,b) => (a.isEmpty || b.isEmpty) ||
      (f a).all fun x => (f b).all fun y =>
        poolHas (f l) (maskCode (unionVals false x y)) && poolHas (f l) (maskCode (unionVals true x y))
private lemma pool_witness {v : Pool} {l : List Nat} (h : poolHas v (maskCode l) = true) :
    ∃ c ∈ v, ∀ x ∈ l, x ∈ c := by
  obtain ⟨c,hc,e⟩ := List.any_eq_true.mp h
  exact ⟨c,hc,fun x hx => (memMask c x).mp (bit_included e ((memMask l x).mpr hx))⟩
private lemma subParts {a b l : List Nat} (e : (a,b) ∈ parts l) : a.Sublist l ∧ b.Sublist l := by
  induction l generalizing a b with
  | nil => simp [parts] at e; obtain ⟨rfl,rfl⟩ := e; simp
  | cons x xs ih =>
    obtain ⟨⟨r,s⟩,h,mem⟩ := List.mem_flatMap.mp e
    obtain ⟨one,two⟩ := ih h
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with ⟨av,bv⟩|⟨av,bv⟩
    · subst a; subst b; exact ⟨one.cons_cons x,two.cons x⟩
    · subst a; subst b; exact ⟨one.cons x,two.cons_cons x⟩
private theorem pool_bound {f : List Nat → Pool} {base : List Nat}
    (ok : ∀ v, v.Sublist base → poolStep f v = true)
    (d : Nat) {l : List Nat} (sub : l.Sublist base) {s : AxisTree} (hs : s ∈ axisShapes d l) :
    ∃ w ∈ f l, ∀ x ∈ menu s, x ∈ w := by
  induction d generalizing l s with
  | zero =>
    obtain ⟨start,steps⟩ := Bool.and_eq_true_iff.mp (ok l sub)
    obtain ⟨empty,atoms⟩ := Bool.and_eq_true_iff.mp start
    have onLeaf (x : Nat) (h : x ∈ l) := pool_witness (List.all_eq_true.mp atoms x h)
    simp only [axisShapes,List.mem_cons,List.mem_map] at hs
    rcases hs with rfl|⟨x,hx,rfl⟩
    · exact pool_witness empty
    · exact onLeaf x hx
  | succ d ih =>
    obtain ⟨start,steps⟩ := Bool.and_eq_true_iff.mp (ok l sub)
    obtain ⟨empty,atoms⟩ := Bool.and_eq_true_iff.mp start
    have onLeaf (x : Nat) (h : x ∈ l) := pool_witness (List.all_eq_true.mp atoms x h)
    simp only [axisShapes,List.mem_cons,List.mem_append,List.mem_map] at hs
    rcases hs with (rfl|⟨x,hx,rfl⟩)|h
    · exact pool_witness empty
    · exact onLeaf x hx
    obtain ⟨⟨a,b⟩,hp,h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    · simp at h
    next proper =>
      obtain ⟨s₁,h₁,h⟩ := List.mem_flatMap.mp h
      obtain ⟨s₂,h₂,h⟩ := List.mem_flatMap.mp h
      obtain ⟨sa,sb⟩ := subParts hp
      obtain ⟨v,hv,vv⟩ := ih (sa.trans sub) h₁
      obtain ⟨w,hw,ww⟩ := ih (sb.trans sub) h₂
      have st := List.all_eq_true.mp steps (a,b) hp
      dsimp only at st
      have both := (Bool.or_eq_true_iff.mp st).resolve_left proper
      have comb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp both v hv) w hw)
      have join (op : Bool) (cert : poolHas (f l) (maskCode (unionVals op v w)) = true) :
          ∃ c ∈ f l, ∀ x ∈ menu (.fork op s₁ s₂), x ∈ c := by
        obtain ⟨c,hc,cv⟩ := pool_witness cert
        refine ⟨c,hc,fun x hx => cv x ?_⟩
        simp only [menu,List.mem_cons,List.mem_eraseDups,List.mem_flatMap,List.mem_map] at hx
        rcases hx with rfl|rfl|⟨u,hu,y,hy,rfl⟩
        · simp [unionVals]
        · simp [unionVals]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨u,vv u hu,List.mem_map.mpr ⟨y,ww y hy,rfl⟩⟩))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact join false comb.1
      · exact join true comb.2


def axisFits (n : Nat) (axis : Bool) (w : List Nat) := (List.finRange 5).all fun j =>
  w.any fun x => (List.finRange 5).all fun i => x.testBit i.val == table n (atCell axis i j)
private theorem axis_impossible (n : Nat) (axis : Bool) (base : List Nat) (f : List Nat → Pool)
    (steps : base.sublists.all (poolStep f) = true)
    (reject : (f base).all (fun w => !(axisFits n axis w)) = true)
    {t : Tr} (v : tv t = {p | table n p = true}) (c : axisCovers axis base t)
    (nd : (leaves t).Nodup) : False := by
  obtain ⟨s,hs,cert⟩ := axis_project axis t base base.length (by omega) c nd
  have step (w : List Nat) (ww : w.Sublist base) : poolStep f w = true :=
    List.all_eq_true.mp steps w (List.mem_sublists.mpr ww)
  obtain ⟨w,hw,cv⟩ := pool_bound step base.length (List.Sublist.refl base) hs
  have no := List.all_eq_true.mp reject w hw
  have fits : axisFits n axis w = true := by
    apply List.all_eq_true.mpr
    intro j _
    obtain ⟨x,hx,sem⟩ := cert j
    apply List.any_eq_true.mpr
    refine ⟨x,cv x hx,List.all_eq_true.mpr ?_⟩
    intro i _
    apply beq_iff_eq.mpr
    have eq := sem i
    rw [v] at eq
    change (table n (atCell axis i j) = true ↔ x.testBit i.val = true) at eq
    exact Bool.eq_iff_iff.mpr eq.symm
  simp [fits] at no
def excludesAxis (n : Nat) (axis : Bool) (r : List M) : Prop := ∀ t : Tr,
    tv t = {p | table n p = true} → axisCovers axis (r.map Fin.val) t → (leaves t).Nodup → False
private lemma axis_from_cover {r c : List M} {t : Tr} (h : covers (leaves t).toFinset r.toFinset c.toFinset)
    (ax : Bool) : axisCovers ax ((if ax then c else r).map Fin.val) t := by
  intro u hu
  have H := h u (List.mem_toFinset.mpr hu)
  cases ax <;> rcases H with ⟨m,hm,e⟩|⟨m,hm,e⟩
  · exact Or.inl ⟨m.val,List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩,by simpa using e⟩
  · exact Or.inr ⟨m,e⟩
  · exact Or.inr ⟨m,e⟩
  · exact Or.inl ⟨m.val,List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩,by simpa using e⟩


def deniesQuartets (n : Nat) (r c : List M) : Prop := ∀ P : Finset Tab,
    Route (decode n) 8 P → covers P r.toFinset c.toFinset → r.toFinset.card+c.toFinset.card ≤ P.card → False
private theorem route_program {R : Tab} {s : Nat} {P : Finset Tab} (rt : Route R s P)
    (A : Set Tab) (src : ∀ u ∈ P, u ∈ A) : ∃ gs : List G, gs.length ≤ s ∧ R ∈ gs.foldl step A := by
  classical
  induction rt generalizing A with
  | goal => exact ⟨[],by simp,src R (Finset.mem_singleton_self R)⟩
  | skip h ih =>
    obtain ⟨gs,b,ok⟩ := ih A src
    exact ⟨gs,by omega,ok⟩
  | gate g use fresh h ih =>
    rename_i s w
    have post (u : Tab) (hu : u ∈ w) : u ∈ step A g := by
      by_cases ex : u=value g
      · exact Or.inr ⟨src _ (Finset.mem_insert_self ..),
          src _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)),ex⟩
      · exact Or.inl (src _ (by simp [before,hu,ex]))
    obtain ⟨gs,b,ok⟩ := ih _ post
    exact ⟨g::gs,by simp; omega,ok⟩
private theorem close_eight (n : Nat) (rows cols : List (List M))
    (rs : scan (clauses n false) rows 4 [] = true) (cs : scan (clauses n true) cols 4 [] = true)
    (rf : allFour rows = true) (cf : allFour cols = true)
    (rowNo : ∀ r ∈ rows, excludesAxis n false r)
    (colNo : ∀ c ∈ cols, excludesAxis n true c)
    (denied : ∀ r ∈ rows, ∀ c ∈ cols, deniesQuartets n r c)
    (gs : List G) (len : gs.length ≤ 8) (h : decode n ∈ gs.foldl step free) : False := by
  classical
  obtain ⟨P,fre,route⟩ := recover gs free h
  have rt : Route (decode n) 8 P := by simpa only [Nat.add_sub_of_le len] using route_pad route (8-gs.length)
  obtain ⟨A,B,hc,cov⟩ := get_families P fre
  have hitA := forces_hits cov (route_sep rt) false
  have hitB := forces_hits cov (route_sep rt) true
  change hits A (clauses n false) at hitA
  change hits B (clauses n true) at hitB
  have aa := min_four hitA rs rf
  have bb := min_four hitB cs cf
  have sz := route_size rt
  by_cases small : P.card ≤ 8
  · obtain ⟨r,hr,er,_⟩ := pick_small hitA rs rf (by omega)
    obtain ⟨c,hm,ec,_⟩ := pick_small hitB cs cf (by omega)
    apply denied r hr c hm P rt <;> simpa only [er,ec] using ‹_›
  · obtain ⟨t,vt,leaf,nd⟩ := tight_tree rt (by omega)
    rw [← leaf] at cov
    by_cases low : A.card ≤ 4
    · obtain ⟨r,hr,er,_⟩ := pick_small hitA rs rf low
      have cv : covers (leaves t).toFinset r.toFinset B.toList.toFinset := by simpa [er] using cov
      exact rowNo r hr t vt (axis_from_cover cv false) nd
    · obtain ⟨c,hm,ec,_⟩ := pick_small hitB cs cf (by omega)
      have cv : covers (leaves t).toFinset A.toList.toFinset c.toFinset := by simpa [ec] using cov
      exact colNo c hm t vt (axis_from_cover cv true) nd


def moveAxis (ax : Bool) (p : Fin 5 → Fin 5) (z : Cell) : Cell :=
  if ax then (z.1,p z.2) else (p z.1,z.2)
def reindexed (h : Cell → Cell) (A : Tab) : Tab := {z | h z ∈ A}
noncomputable def pullAxis (h : Cell → Cell) : Tr → Tr
  | .leaf A => .leaf (reindexed h A)
  | .node op a b => .node op (pullAxis h a) (pullAxis h b)
private lemma pull_leaves (h : Cell → Cell) (t : Tr) :
    leaves (pullAxis h t) = (leaves t).map (reindexed h) := by
  induction t with
  | leaf A => rfl
  | node op a b ia ib =>
    change leaves (pullAxis h a) ++ leaves (pullAxis h b) = (leaves a ++ leaves b).map _
    rw [List.map_append,ia,ib]
private lemma pull_value (h : Cell → Cell) (t : Tr) (z : Cell) : z ∈ tv (pullAxis h t) ↔ h z ∈ tv t := by
  induction t with
  | leaf A => rfl
  | node op a b ia ib =>
    cases op <;> simp only [pullAxis,tvUnion,tvInter,ia,ib]
private lemma move_surj (ax : Bool) {p : Fin 5 → Fin 5} (surj : Function.Surjective p) :
    Function.Surjective (moveAxis ax p) := by
  rintro ⟨i,j⟩
  cases ax
  · obtain ⟨k,h⟩ := surj i; exact ⟨(k,j),by simp [moveAxis,h]⟩
  · obtain ⟨k,h⟩ := surj j; exact ⟨(i,k),by simp [moveAxis,h]⟩
private lemma idx_inj {h : Cell → Cell} (surj : Function.Surjective h) : Function.Injective (reindexed h) := by
  intro a b eq
  ext z
  obtain ⟨w,rfl⟩ := surj z
  exact show w ∈ reindexed h a ↔ w ∈ reindexed h b from eq ▸ Iff.rfl
def bankChange (p : Fin 5 → Fin 5) (a b : List M) := a.all fun x => b.any fun y =>
  (List.finRange 5).all fun i => bit x (p i) == bit y i
private lemma transferred {n m : Nat} {ax : Bool} {a b : List M} (p : Fin 5 → Fin 5)
    (surj : Function.Surjective p) (banks : bankChange p a b = true)
    (tables : ∀ z : Cell, table n (moveAxis ax p z) = table m z)
    {t : Tr} (v : tv t = {z | table n z = true}) (cover : axisCovers ax (a.map Fin.val) t) (nd : (leaves t).Nodup) :
    tv (pullAxis (moveAxis ax p) t) = {z | table m z = true} ∧
    axisCovers ax (b.map Fin.val) (pullAxis (moveAxis ax p) t) ∧ (leaves (pullAxis (moveAxis ax p) t)).Nodup := by
  let f := moveAxis ax p
  constructor
  · ext z; rw [pull_value,v]; change table n (moveAxis ax p z) = true ↔ table m z = true; rw [tables z]
  constructor
  · intro u hu; rw [pull_leaves] at hu
    obtain ⟨src,hs,rfl⟩ := List.mem_map.mp hu
    rcases cover src hs with ⟨x,hx,rfl⟩|⟨mask,rfl⟩
    · obtain ⟨mask,hin,eq⟩ := List.mem_map.mp hx
      subst x
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp banks mask hin)
      have sem i := beq_iff_eq.mp (List.all_eq_true.mp e i (List.mem_finRange i))
      refine Or.inl ⟨y.val,List.mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
      ext z; cases ax <;> simp [reindexed,moveAxis,den,sem]
    · refine Or.inr ⟨mask,?_⟩
      cases ax <;> rfl
  · rw [pull_leaves]
    exact nd.map (idx_inj (move_surj ax surj))
private lemma reindexAxis {n m : Nat} {ax : Bool} {a b : List M} (p : Fin 5 → Fin 5)
    (surj : Function.Surjective p) (banks : bankChange p a b = true)
    (tables : ∀ z : Cell, table n (moveAxis ax p z) = table m z) (no : excludesAxis m ax b) : excludesAxis n ax a := by
  intro t v c nd
  obtain ⟨v',c',nd'⟩ := transferred p surj banks tables v c nd
  exact no _ v' c' nd'
private def bankIndex : Nat → Pool
  | 0 => [[0,31]]
  | 2 => [[0,1,31]]
  | 6 => [[0,1,2,3,31]]
  | 4102 => [[0,1,2,3,12,13,14,15,31]]
  | 1052678 => [[0,1,2,3,4,5,6,7,12,13,14,15,20,21,22,23,31],[0,1,2,3,12,13,14,15,20,21,22,23,28,29,30,31]]
  | 1048582 => [[0,1,2,3,20,21,22,23,31]]
  | 4098 => [[0,1,12,13,31]]
  | 1052674 => [[0,1,4,5,12,13,20,21,31],[0,1,12,13,20,21,28,29,31]]
  | 1048578 => [[0,1,20,21,31]]
  | 4 => [[0,2,31]]
  | 4100 => [[0,2,12,14,31]]
  | 1052676 => [[0,2,4,6,12,14,20,22,31],[0,2,12,14,20,22,28,30,31]]
  | 1048580 => [[0,2,20,22,31]]
  | 8 => [[0,3,31]]
  | 40 => [[0,1,3,5,31],[0,3,5,7,31]]
  | 16424 => [[0,1,2,3,4,5,14,31],[0,1,2,3,5,14,15,31],[0,1,3,4,5,14,15,31],[0,2,3,4,5,6,7,14,31],[0,2,3,5,7,14,15,31],[0,3,4,5,7,14,15,31]]
  | 16793640 => [[0,1,2,3,4,5,8,10,12,14,24,25,27,29,31],[0,1,2,3,4,5,14,24,25,26,27,28,29,30,31],[0,1,2,3,5,8,10,11,14,15,24,27,31],[0,1,2,3,5,8,13,14,15,24,29,31],[0,1,2,3,5,14,15,24,25,26,27,29,30,31],[0,1,3,4,5,8,11,14,15,24,27,31],[0,1,3,4,5,8,12,13,14,15,24,29,31],[0,1,3,4,5,14,15,24,25,27,28,29,30,31],[0,1,3,5,8,9,11,13,14,15,24,25,27,29,31],[0,2,3,4,5,6,7,8,10,12,14,24,27,29,31],[0,2,3,4,5,6,7,14,24,26,27,28,29,30,31],[0,2,3,5,7,8,10,13,14,15,24,27,29,31],[0,2,3,5,7,14,15,24,26,27,29,30,31],[0,3,4,5,7,8,11,12,14,15,24,27,29,31],[0,3,4,5,7,14,15,24,27,28,29,30,31],[0,3,5,7,8,11,13,14,15,24,27,29,31]]
  | 16777256 => [[0,1,3,5,24,25,27,29,31],[0,3,5,7,24,27,29,31]]
  | 4104 => [[0,3,12,15,31]]
  | 2101256 => [[0,1,3,4,5,12,15,21,31],[0,1,3,12,13,15,21,29,31],[0,3,4,7,12,15,21,23,31],[0,3,12,15,21,23,29,31]]
  | 6295560 => [[0,1,2,3,4,5,6,7,12,15,21,22,23,31],[0,1,2,3,4,5,6,12,15,20,21,22,31],[0,1,2,3,4,5,12,14,15,20,21,22,30,31],[0,1,2,3,4,6,12,13,15,20,21,22,29,31],[0,1,2,3,4,12,21,22,23,29,31],[0,1,2,3,4,12,21,22,23,30,31],[0,1,2,3,12,13,14,15,20,21,22,28,29,30,31],[0,1,2,3,12,13,14,15,21,22,23,29,30,31],[0,1,3,4,5,7,12,13,15,21,22,23,29,31],[0,1,3,4,5,7,12,15,20,21,22,23,31],[0,1,3,4,5,12,15,20,21,22,23,30,31],[0,1,3,4,12,20,21,22,23,29,31],[0,1,3,12,13,15,20,21,22,23,28,29,30,31],[0,2,3,4,6,7,12,14,15,21,22,23,30,31],[0,2,3,4,6,7,12,15,20,21,22,23,31],[0,2,3,4,6,12,15,20,21,22,23,29,31],[0,2,3,4,12,20,21,22,23,30,31],[0,2,3,12,14,15,20,21,22,23,28,29,30,31],[0,3,4,7,12,15,20,21,22,23,29,31],[0,3,4,7,12,15,20,21,22,23,30,31]]
  | 69210120 => [[0,1,2,3,4,5,8,10,12,15,16,21,26,31],[0,1,2,3,4,5,12,14,15,16,20,21,26,30,31],[0,1,2,3,8,10,12,13,15,16,21,24,26,29,31],[0,1,2,3,12,13,14,15,16,21,26,28,29,30,31],[0,1,3,4,5,8,11,12,15,16,17,21,26,27,31],[0,1,3,4,5,12,15,16,17,20,21,26,27,30,31],[0,1,3,8,9,11,12,13,15,21,26,27,29,31],[0,1,3,8,12,16,17,21,24,25,26,27,29,31],[0,1,3,12,13,15,16,17,21,26,27,28,29,30,31],[0,2,3,4,6,7,12,14,15,21,23,26,30,31],[0,2,3,4,7,8,10,12,15,16,18,21,23,26,31],[0,2,3,4,12,16,18,20,21,22,23,26,30,31],[0,2,3,8,10,12,15,16,18,21,23,24,26,29,31],[0,2,3,12,14,15,16,18,21,23,26,28,29,30,31],[0,3,4,7,8,11,12,15,16,19,21,23,26,27,31],[0,3,4,7,12,15,16,19,20,21,23,26,27,30,31],[0,3,8,11,12,15,16,19,21,23,24,26,27,29,31],[0,3,12,15,16,19,21,23,26,27,28,29,30,31]]
  | 136318984 => [[0,1,3,4,5,8,11,12,15,17,21,27,31],[0,1,3,8,9,11,12,13,15,17,21,25,27,29,31],[0,3,4,7,8,11,12,15,17,19,21,23,27,31],[0,3,8,11,12,15,17,19,21,23,25,27,29,31]]
  | 4198408 => [[0,2,3,4,6,12,15,22,31],[0,2,3,12,14,15,22,30,31],[0,3,4,7,12,15,22,23,31],[0,3,12,15,22,23,30,31]]
  | 67112968 => [[0,2,3,8,10,12,15,26,31],[0,2,3,12,14,15,26,30,31],[0,3,8,11,12,15,26,27,31],[0,3,12,15,26,27,30,31]]
  | 134221832 => [[0,3,8,11,12,15,27,31]]
  | 8200 => [[0,1,3,13,31],[0,3,13,15,31]]
  | 2105352 => [[0,1,3,5,13,15,21,31],[0,1,3,5,13,21,23,31],[0,1,3,13,15,21,29,31],[0,1,3,13,21,23,29,31],[0,3,5,7,13,15,21,23,31],[0,3,13,15,21,23,29,31]]
  | 69214216 => [[0,1,2,3,5,8,10,13,15,16,21,26,31],[0,1,2,3,5,8,13,16,18,21,23,26,31],[0,1,2,3,8,10,13,15,16,21,24,26,29,31],[0,1,2,3,8,13,16,18,21,23,24,26,29,31],[0,1,3,5,8,9,13,16,17,21,26,27,31],[0,1,3,5,8,9,13,16,19,21,23,26,27,31],[0,1,3,5,8,11,13,15,16,17,21,26,27,31],[0,1,3,8,9,11,13,15,21,26,27,29,31],[0,1,3,8,9,13,16,17,21,24,25,26,27,29,31],[0,1,3,8,9,13,21,23,26,27,29,31],[0,1,3,13,15,16,17,21,26,27,29,31],[0,1,3,13,16,17,19,21,23,26,27,29,31],[0,2,3,5,7,8,10,13,15,16,18,21,23,26,31],[0,2,3,8,10,13,15,16,18,21,23,24,26,29,31],[0,3,5,7,8,11,13,15,16,19,21,23,26,27,31],[0,3,8,11,13,15,16,19,21,23,24,26,27,29,31]]
  | 1075847176 => [[0,1,2,3,4,5,12,13,14,15,20,21,30,31],[0,1,2,3,4,5,12,13,20,21,22,23,30,31],[0,1,2,3,12,13,14,15,20,21,28,29,30,31],[0,1,2,3,12,13,20,21,22,23,28,29,30,31],[0,2,3,4,5,6,7,12,13,14,15,20,21,22,23,30,31],[0,2,3,12,13,14,15,20,21,22,23,28,29,30,31]]
  | 4202504 => [[0,1,2,3,4,13,22,31],[0,1,3,4,5,13,22,23,31],[0,2,3,4,6,13,15,22,31],[0,3,4,7,13,15,22,23,31]]
  | 272637960 => [[0,1,2,3,4,12,13,20,22,28,31],[0,1,2,3,4,12,13,22,28,30,31],[0,1,2,3,4,13,20,22,28,29,31],[0,1,2,3,4,13,22,28,29,30,31],[0,1,3,4,5,12,13,20,22,23,28,31],[0,1,3,4,5,12,13,22,23,28,30,31],[0,1,3,4,5,13,20,21,22,23,28,29,31],[0,1,3,4,5,13,22,23,28,29,30,31],[0,2,3,4,6,12,13,14,15,22,28,30,31],[0,2,3,4,6,12,13,15,20,22,28,31],[0,2,3,4,6,13,15,20,22,28,29,31],[0,2,3,4,6,13,15,22,28,29,30,31],[0,3,4,7,12,13,15,20,22,23,28,31],[0,3,4,7,12,13,15,22,23,28,30,31],[0,3,4,7,13,15,20,22,23,28,29,31],[0,3,4,7,13,15,22,23,28,29,30,31]]
  | 67117064 => [[0,1,2,3,8,13,26,31],[0,1,3,8,9,13,26,27,31],[0,2,3,8,10,13,15,26,31],[0,3,8,11,13,15,26,27,31]]
  | 268443656 => [[0,1,3,12,13,28,31],[0,1,3,13,28,29,31],[0,3,12,13,15,28,31],[0,3,13,15,28,29,31]]
  | 1073750024 => [[0,1,2,3,12,13,30,31],[0,2,3,12,13,14,15,30,31]]
  | 16392 => [[0,2,3,14,31],[0,3,14,15,31]]
  | 16793608 => [[0,2,3,8,10,14,24,27,31],[0,2,3,14,24,26,27,30,31],[0,3,8,11,14,15,24,27,31],[0,3,14,15,24,27,30,31]]
  | 2097160 => [[0,1,3,21,31],[0,3,21,23,31]]
  | 6291464 => [[0,1,2,3,20,21,22,31],[0,1,2,3,21,22,23,31],[0,1,3,20,21,22,23,31],[0,2,3,20,21,22,23,31]]
  | 69206024 => [[0,1,2,3,16,21,26,31],[0,1,3,16,17,21,26,27,31],[0,2,3,16,18,21,23,26,31],[0,3,16,19,21,23,26,27,31]]
  | 136314888 => [[0,1,3,17,21,27,31],[0,3,17,19,21,23,27,31]]
  | 1075838984 => [[0,1,2,3,20,21,30,31],[0,2,3,20,21,22,23,30,31]]
  | 4194312 => [[0,2,3,22,31],[0,3,22,23,31]]
  | 272629768 => [[0,2,3,20,22,28,31],[0,2,3,22,28,30,31],[0,3,20,22,23,28,31],[0,3,22,23,28,30,31]]
  | 16777224 => [[0,3,24,27,31]]
  | 67108872 => [[0,2,3,26,31],[0,3,26,27,31]]
  | 134217736 => [[0,3,27,31]]
  | 268435464 => [[0,3,28,31]]
  | 1073741832 => [[0,2,3,30,31]]
  | 32 => [[0,5,31]]
  | 16416 => [[0,4,5,14,31],[0,5,14,15,31]]
  | 16793632 => [[0,4,5,8,12,14,24,29,31],[0,4,5,14,24,28,29,30,31],[0,5,8,13,14,15,24,29,31],[0,5,14,15,24,29,30,31]]
  | 16777248 => [[0,5,24,29,31]]
  | 4096 => [[0,12,31]]
  | 1052672 => [[0,4,12,20,31],[0,12,20,28,31]]
  | 2101248 => [[0,4,12,21,31],[0,12,21,29,31]]
  | 6295552 => [[0,4,12,20,21,22,29,31],[0,4,12,20,21,22,30,31],[0,4,12,21,22,23,29,31],[0,4,12,21,22,23,30,31],[0,12,20,21,22,28,29,30,31],[0,12,21,22,23,29,30,31]]
  | 69210112 => [[0,4,8,12,16,21,26,31],[0,4,12,16,20,21,26,30,31],[0,8,12,16,21,24,26,29,31],[0,12,16,21,26,28,29,30,31]]
  | 136318976 => [[0,4,8,12,17,21,27,31],[0,8,12,17,21,25,27,29,31]]
  | 4198400 => [[0,4,12,22,31],[0,12,22,30,31]]
  | 67112960 => [[0,8,12,26,31],[0,12,26,30,31]]
  | 134221824 => [[0,8,12,27,31]]
  | 8192 => [[0,13,31]]
  | 2105344 => [[0,5,13,21,31],[0,13,21,29,31]]
  | 69214208 => [[0,5,8,13,16,21,26,31],[0,8,13,16,21,24,26,29,31]]
  | 1075847168 => [[0,4,5,12,13,20,21,30,31],[0,12,13,20,21,28,29,30,31]]
  | 4202496 => [[0,4,13,22,31]]
  | 272637952 => [[0,4,12,13,20,22,28,31],[0,4,12,13,22,28,30,31],[0,4,13,20,22,28,29,31],[0,4,13,22,28,29,30,31]]
  | 67117056 => [[0,8,13,26,31]]
  | 268443648 => [[0,12,13,28,31],[0,13,28,29,31]]
  | 1073750016 => [[0,12,13,30,31]]
  | 16384 => [[0,14,31]]
  | 16793600 => [[0,8,14,24,31],[0,14,24,30,31]]
  | 1048576 => [[0,20,31]]
  | 2097152 => [[0,21,31]]
  | 6291456 => [[0,20,21,22,31],[0,21,22,23,31]]
  | 69206016 => [[0,16,21,26,31]]
  | 136314880 => [[0,17,21,27,31]]
  | 1075838976 => [[0,20,21,30,31]]
  | 4194304 => [[0,22,31]]
  | 272629760 => [[0,20,22,28,31],[0,22,28,30,31]]
  | 16777216 => [[0,24,31]]
  | 67108864 => [[0,26,31]]
  | 134217728 => [[0,27,31]]
  | 268435456 => [[0,28,31]]
  | 1073741824 => [[0,30,31]]
  | _ => []
private def bankPool (l : List Nat) := bankIndex (maskCode l)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep0 : poolStep bankPool [] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2 : poolStep bankPool [1] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep6 : poolStep bankPool [1,2] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4102 : poolStep bankPool [1,2,12] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1052678 : poolStep bankPool [1,2,12,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1048582 : poolStep bankPool [1,2,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4098 : poolStep bankPool [1,12] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1052674 : poolStep bankPool [1,12,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1048578 : poolStep bankPool [1,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4 : poolStep bankPool [2] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4100 : poolStep bankPool [2,12] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1052676 : poolStep bankPool [2,12,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1048580 : poolStep bankPool [2,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep8 : poolStep bankPool [3] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep40 : poolStep bankPool [3,5] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16424 : poolStep bankPool [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16793640 : poolStep bankPool [3,5,14,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777256 : poolStep bankPool [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4104 : poolStep bankPool [3,12] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2101256 : poolStep bankPool [3,12,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep6295560 : poolStep bankPool [3,12,21,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69210120 : poolStep bankPool [3,12,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep136318984 : poolStep bankPool [3,12,21,27] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4198408 : poolStep bankPool [3,12,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67112968 : poolStep bankPool [3,12,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep134221832 : poolStep bankPool [3,12,27] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep8200 : poolStep bankPool [3,13] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2105352 : poolStep bankPool [3,13,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69214216 : poolStep bankPool [3,13,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1075847176 : poolStep bankPool [3,13,21,30] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4202504 : poolStep bankPool [3,13,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep272637960 : poolStep bankPool [3,13,22,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67117064 : poolStep bankPool [3,13,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268443656 : poolStep bankPool [3,13,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1073750024 : poolStep bankPool [3,13,30] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16392 : poolStep bankPool [3,14] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16793608 : poolStep bankPool [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2097160 : poolStep bankPool [3,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep6291464 : poolStep bankPool [3,21,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69206024 : poolStep bankPool [3,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep136314888 : poolStep bankPool [3,21,27] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1075838984 : poolStep bankPool [3,21,30] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4194312 : poolStep bankPool [3,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep272629768 : poolStep bankPool [3,22,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777224 : poolStep bankPool [3,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67108872 : poolStep bankPool [3,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep134217736 : poolStep bankPool [3,27] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268435464 : poolStep bankPool [3,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1073741832 : poolStep bankPool [3,30] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep32 : poolStep bankPool [5] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16416 : poolStep bankPool [5,14] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16793632 : poolStep bankPool [5,14,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777248 : poolStep bankPool [5,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4096 : poolStep bankPool [12] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1052672 : poolStep bankPool [12,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2101248 : poolStep bankPool [12,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep6295552 : poolStep bankPool [12,21,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69210112 : poolStep bankPool [12,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep136318976 : poolStep bankPool [12,21,27] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4198400 : poolStep bankPool [12,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67112960 : poolStep bankPool [12,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep134221824 : poolStep bankPool [12,27] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep8192 : poolStep bankPool [13] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2105344 : poolStep bankPool [13,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69214208 : poolStep bankPool [13,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1075847168 : poolStep bankPool [13,21,30] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4202496 : poolStep bankPool [13,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep272637952 : poolStep bankPool [13,22,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67117056 : poolStep bankPool [13,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268443648 : poolStep bankPool [13,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1073750016 : poolStep bankPool [13,30] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16384 : poolStep bankPool [14] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16793600 : poolStep bankPool [14,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1048576 : poolStep bankPool [20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2097152 : poolStep bankPool [21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep6291456 : poolStep bankPool [21,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69206016 : poolStep bankPool [21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep136314880 : poolStep bankPool [21,27] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1075838976 : poolStep bankPool [21,30] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4194304 : poolStep bankPool [22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep272629760 : poolStep bankPool [22,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777216 : poolStep bankPool [24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67108864 : poolStep bankPool [26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep134217728 : poolStep bankPool [27] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268435456 : poolStep bankPool [28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1073741824 : poolStep bankPool [30] = true := by decide +kernel
private theorem canonicalSteps1052678 : ([1,2,12,20] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[1],[2],[1,2],[12],[1,12],[2,12],[1,2,12],[20],[1,20],[2,20],[1,2,20],[12,20],[1,12,20],[2,12,20],[1,2,12,20]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep2,bankStep4,bankStep6,bankStep4096,bankStep4098,bankStep4100,bankStep4102,bankStep1048576,bankStep1048578,bankStep1048580,bankStep1048582,bankStep1052672,bankStep1052674,bankStep1052676,bankStep1052678,Bool.true_and]
private theorem canonicalSteps16793640 : ([3,5,14,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep32,bankStep40,bankStep16384,bankStep16392,bankStep16416,bankStep16424,bankStep16777216,bankStep16777224,bankStep16777248,bankStep16777256,bankStep16793600,bankStep16793608,bankStep16793632,bankStep16793640,Bool.true_and]
private theorem canonicalSteps6295560 : ([3,12,21,22] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[22],[3,22],[12,22],[3,12,22],[21,22],[3,21,22],[12,21,22],[3,12,21,22]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep4096,bankStep4104,bankStep2097152,bankStep2097160,bankStep2101248,bankStep2101256,bankStep4194304,bankStep4194312,bankStep4198400,bankStep4198408,bankStep6291456,bankStep6291464,bankStep6295552,bankStep6295560,Bool.true_and]
private theorem canonicalSteps69210120 : ([3,12,21,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[26],[3,26],[12,26],[3,12,26],[21,26],[3,21,26],[12,21,26],[3,12,21,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep4096,bankStep4104,bankStep2097152,bankStep2097160,bankStep2101248,bankStep2101256,bankStep67108864,bankStep67108872,bankStep67112960,bankStep67112968,bankStep69206016,bankStep69206024,bankStep69210112,bankStep69210120,Bool.true_and]
private theorem canonicalSteps136318984 : ([3,12,21,27] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[27],[3,27],[12,27],[3,12,27],[21,27],[3,21,27],[12,21,27],[3,12,21,27]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep4096,bankStep4104,bankStep2097152,bankStep2097160,bankStep2101248,bankStep2101256,bankStep134217728,bankStep134217736,bankStep134221824,bankStep134221832,bankStep136314880,bankStep136314888,bankStep136318976,bankStep136318984,Bool.true_and]
private theorem canonicalSteps69214216 : ([3,13,21,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[13],[3,13],[21],[3,21],[13,21],[3,13,21],[26],[3,26],[13,26],[3,13,26],[21,26],[3,21,26],[13,21,26],[3,13,21,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep8192,bankStep8200,bankStep2097152,bankStep2097160,bankStep2105344,bankStep2105352,bankStep67108864,bankStep67108872,bankStep67117056,bankStep67117064,bankStep69206016,bankStep69206024,bankStep69214208,bankStep69214216,Bool.true_and]
private theorem canonicalSteps1075847176 : ([3,13,21,30] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[13],[3,13],[21],[3,21],[13,21],[3,13,21],[30],[3,30],[13,30],[3,13,30],[21,30],[3,21,30],[13,21,30],[3,13,21,30]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep8192,bankStep8200,bankStep2097152,bankStep2097160,bankStep2105344,bankStep2105352,bankStep1073741824,bankStep1073741832,bankStep1073750016,bankStep1073750024,bankStep1075838976,bankStep1075838984,bankStep1075847168,bankStep1075847176,Bool.true_and]
private theorem canonicalSteps272637960 : ([3,13,22,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[13],[3,13],[22],[3,22],[13,22],[3,13,22],[28],[3,28],[13,28],[3,13,28],[22,28],[3,22,28],[13,22,28],[3,13,22,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep8192,bankStep8200,bankStep4194304,bankStep4194312,bankStep4202496,bankStep4202504,bankStep268435456,bankStep268435464,bankStep268443648,bankStep268443656,bankStep272629760,bankStep272629768,bankStep272637952,bankStep272637960,Bool.true_and]
private def perm01234 (i : Fin 5) : Fin 5 := ([0,1,2,3,4] : List (Fin 5))[i.val]!
private theorem perm01234Surj : Function.Surjective perm01234 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01234 i = j
  decide +kernel
private theorem rowAxis0Canonical : excludesAxis 27998371 false [3,12,21,26] := fun t v c nd => axis_impossible 27998371 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis0 : excludesAxis 27998371 false [3,12,21,26] :=
  reindexAxis perm01234 perm01234Surj (by decide +kernel) (by decide +kernel) rowAxis0Canonical
private def perm01324 (i : Fin 5) : Fin 5 := ([0,1,3,2,4] : List (Fin 5))[i.val]!
private theorem perm01324Surj : Function.Surjective perm01324 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01324 i = j
  decide +kernel
private theorem rowAxis1Canonical : excludesAxis 27744419 false [3,12,21,26] := fun t v c nd => axis_impossible 27744419 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis1 : excludesAxis 27998371 false [3,12,22,25] :=
  reindexAxis perm01324 perm01324Surj (by decide +kernel) (by decide +kernel) rowAxis1Canonical
private def perm01243 (i : Fin 5) : Fin 5 := ([0,1,2,4,3] : List (Fin 5))[i.val]!
private theorem perm01243Surj : Function.Surjective perm01243 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01243 i = j
  decide +kernel
private theorem rowAxis2Canonical : excludesAxis 23935139 false [3,12,21,26] := fun t v c nd => axis_impossible 23935139 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis2 : excludesAxis 27998371 false [3,13,20,26] :=
  reindexAxis perm01243 perm01243Surj (by decide +kernel) (by decide +kernel) rowAxis2Canonical
private def perm01342 (i : Fin 5) : Fin 5 := ([0,1,3,4,2] : List (Fin 5))[i.val]!
private theorem perm01342Surj : Function.Surjective perm01342 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01342 i = j
  decide +kernel
private theorem rowAxis3Canonical : excludesAxis 15554723 false [3,12,21,26] := fun t v c nd => axis_impossible 15554723 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis3 : excludesAxis 27998371 false [3,13,22,24] :=
  reindexAxis perm01342 perm01342Surj (by decide +kernel) (by decide +kernel) rowAxis3Canonical
private def perm01423 (i : Fin 5) : Fin 5 := ([0,1,4,2,3] : List (Fin 5))[i.val]!
private theorem perm01423Surj : Function.Surjective perm01423 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01423 i = j
  decide +kernel
private theorem rowAxis4Canonical : excludesAxis 23554211 false [3,12,21,26] := fun t v c nd => axis_impossible 23554211 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis4 : excludesAxis 27998371 false [3,14,20,25] :=
  reindexAxis perm01423 perm01423Surj (by decide +kernel) (by decide +kernel) rowAxis4Canonical
private def perm01432 (i : Fin 5) : Fin 5 := ([0,1,4,3,2] : List (Fin 5))[i.val]!
private theorem perm01432Surj : Function.Surjective perm01432 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01432 i = j
  decide +kernel
private theorem rowAxis5Canonical : excludesAxis 15427747 false [3,12,21,26] := fun t v c nd => axis_impossible 15427747 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis5 : excludesAxis 27998371 false [3,14,21,24] :=
  reindexAxis perm01432 perm01432Surj (by decide +kernel) (by decide +kernel) rowAxis5Canonical
private def perm02134 (i : Fin 5) : Fin 5 := ([0,2,1,3,4] : List (Fin 5))[i.val]!
private theorem perm02134Surj : Function.Surjective perm02134 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02134 i = j
  decide +kernel
private theorem rowAxis6Canonical : excludesAxis 27989443 false [3,12,21,26] := fun t v c nd => axis_impossible 27989443 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis6 : excludesAxis 27998371 false [5,10,19,28] :=
  reindexAxis perm02134 perm02134Surj (by decide +kernel) (by decide +kernel) rowAxis6Canonical
private def perm02314 (i : Fin 5) : Fin 5 := ([0,2,3,1,4] : List (Fin 5))[i.val]!
private theorem perm02314Surj : Function.Surjective perm02314 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02314 i = j
  decide +kernel
private theorem rowAxis7Canonical : excludesAxis 27449795 false [3,12,21,26] := fun t v c nd => axis_impossible 27449795 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis7 : excludesAxis 27998371 false [5,10,22,25] :=
  reindexAxis perm02314 perm02314Surj (by decide +kernel) (by decide +kernel) rowAxis7Canonical
private def perm02143 (i : Fin 5) : Fin 5 := ([0,2,1,4,3] : List (Fin 5))[i.val]!
private theorem perm02143Surj : Function.Surjective perm02143 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02143 i = j
  decide +kernel
private theorem rowAxis8Canonical : excludesAxis 23926211 false [3,12,21,26] := fun t v c nd => axis_impossible 23926211 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis8 : excludesAxis 27998371 false [5,11,18,28] :=
  reindexAxis perm02143 perm02143Surj (by decide +kernel) (by decide +kernel) rowAxis8Canonical
private def perm02341 (i : Fin 5) : Fin 5 := ([0,2,3,4,1] : List (Fin 5))[i.val]!
private theorem perm02341Surj : Function.Surjective perm02341 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02341 i = j
  decide +kernel
private theorem rowAxis9Canonical : excludesAxis 6117827 false [3,12,21,26] := fun t v c nd => axis_impossible 6117827 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis9 : excludesAxis 27998371 false [5,11,22,24] :=
  reindexAxis perm02341 perm02341Surj (by decide +kernel) (by decide +kernel) rowAxis9Canonical
private def perm02413 (i : Fin 5) : Fin 5 := ([0,2,4,1,3] : List (Fin 5))[i.val]!
private theorem perm02413Surj : Function.Surjective perm02413 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02413 i = j
  decide +kernel
private theorem rowAxis10Canonical : excludesAxis 23259587 false [3,12,21,26] := fun t v c nd => axis_impossible 23259587 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis10 : excludesAxis 27998371 false [5,14,18,25] :=
  reindexAxis perm02413 perm02413Surj (by decide +kernel) (by decide +kernel) rowAxis10Canonical
private def perm02431 (i : Fin 5) : Fin 5 := ([0,2,4,3,1] : List (Fin 5))[i.val]!
private theorem perm02431Surj : Function.Surjective perm02431 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02431 i = j
  decide +kernel
private theorem rowAxis11Canonical : excludesAxis 5990851 false [3,12,21,26] := fun t v c nd => axis_impossible 5990851 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis11 : excludesAxis 27998371 false [5,14,19,24] :=
  reindexAxis perm02431 perm02431Surj (by decide +kernel) (by decide +kernel) rowAxis11Canonical
private def perm03124 (i : Fin 5) : Fin 5 := ([0,3,1,2,4] : List (Fin 5))[i.val]!
private theorem perm03124Surj : Function.Surjective perm03124 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03124 i = j
  decide +kernel
private theorem rowAxis12Canonical : excludesAxis 27727555 false [3,12,21,26] := fun t v c nd => axis_impossible 27727555 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis12 : excludesAxis 27998371 false [6,9,19,28] :=
  reindexAxis perm03124 perm03124Surj (by decide +kernel) (by decide +kernel) rowAxis12Canonical
private def perm03214 (i : Fin 5) : Fin 5 := ([0,3,2,1,4] : List (Fin 5))[i.val]!
private theorem perm03214Surj : Function.Surjective perm03214 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03214 i = j
  decide +kernel
private theorem rowAxis13Canonical : excludesAxis 27441859 false [3,12,21,26] := fun t v c nd => axis_impossible 27441859 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis13 : excludesAxis 27998371 false [6,9,21,26] :=
  reindexAxis perm03214 perm03214Surj (by decide +kernel) (by decide +kernel) rowAxis13Canonical
private def perm04123 (i : Fin 5) : Fin 5 := ([0,4,1,2,3] : List (Fin 5))[i.val]!
private theorem perm04123Surj : Function.Surjective perm04123 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04123 i = j
  decide +kernel
private theorem rowAxis14Canonical : excludesAxis 23533379 false [3,12,21,26] := fun t v c nd => axis_impossible 23533379 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis14 : excludesAxis 27998371 false [6,11,17,28] :=
  reindexAxis perm04123 perm04123Surj (by decide +kernel) (by decide +kernel) rowAxis14Canonical
private def perm12340 (i : Fin 5) : Fin 5 := ([1,2,3,4,0] : List (Fin 5))[i.val]!
private theorem perm12340Surj : Function.Surjective perm12340 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm12340 i = j
  decide +kernel
private theorem rowAxis15Canonical : excludesAxis 4020677 false [3,12,21,26] := fun t v c nd => axis_impossible 4020677 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis15 : excludesAxis 27998371 false [6,11,21,24] :=
  reindexAxis perm12340 perm12340Surj (by decide +kernel) (by decide +kernel) rowAxis15Canonical
private def perm04213 (i : Fin 5) : Fin 5 := ([0,4,2,1,3] : List (Fin 5))[i.val]!
private theorem perm04213Surj : Function.Surjective perm04213 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04213 i = j
  decide +kernel
private theorem rowAxis16Canonical : excludesAxis 23247683 false [3,12,21,26] := fun t v c nd => axis_impossible 23247683 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis16 : excludesAxis 27998371 false [6,13,17,26] :=
  reindexAxis perm04213 perm04213Surj (by decide +kernel) (by decide +kernel) rowAxis16Canonical
private def perm12430 (i : Fin 5) : Fin 5 := ([1,2,4,3,0] : List (Fin 5))[i.val]!
private theorem perm12430Surj : Function.Surjective perm12430 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm12430 i = j
  decide +kernel
private theorem rowAxis17Canonical : excludesAxis 3893701 false [3,12,21,26] := fun t v c nd => axis_impossible 3893701 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis17 : excludesAxis 27998371 false [6,13,19,24] :=
  reindexAxis perm12430 perm12430Surj (by decide +kernel) (by decide +kernel) rowAxis17Canonical
private def perm03142 (i : Fin 5) : Fin 5 := ([0,3,1,4,2] : List (Fin 5))[i.val]!
private theorem perm03142Surj : Function.Surjective perm03142 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03142 i = j
  decide +kernel
private theorem rowAxis18Canonical : excludesAxis 15537859 false [3,12,21,26] := fun t v c nd => axis_impossible 15537859 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis18 : excludesAxis 27998371 false [7,9,18,28] :=
  reindexAxis perm03142 perm03142Surj (by decide +kernel) (by decide +kernel) rowAxis18Canonical
private def perm03241 (i : Fin 5) : Fin 5 := ([0,3,2,4,1] : List (Fin 5))[i.val]!
private theorem perm03241Surj : Function.Surjective perm03241 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03241 i = j
  decide +kernel
private theorem rowAxis19Canonical : excludesAxis 6109891 false [3,12,21,26] := fun t v c nd => axis_impossible 6109891 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis19 : excludesAxis 27998371 false [7,9,20,26] :=
  reindexAxis perm03241 perm03241Surj (by decide +kernel) (by decide +kernel) rowAxis19Canonical
private def perm04132 (i : Fin 5) : Fin 5 := ([0,4,1,3,2] : List (Fin 5))[i.val]!
private theorem perm04132Surj : Function.Surjective perm04132 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04132 i = j
  decide +kernel
private theorem rowAxis20Canonical : excludesAxis 15406915 false [3,12,21,26] := fun t v c nd => axis_impossible 15406915 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis20 : excludesAxis 27998371 false [7,10,17,28] :=
  reindexAxis perm04132 perm04132Surj (by decide +kernel) (by decide +kernel) rowAxis20Canonical
private def perm13240 (i : Fin 5) : Fin 5 := ([1,3,2,4,0] : List (Fin 5))[i.val]!
private theorem perm13240Surj : Function.Surjective perm13240 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm13240 i = j
  decide +kernel
private theorem rowAxis21Canonical : excludesAxis 4012741 false [3,12,21,26] := fun t v c nd => axis_impossible 4012741 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis21 : excludesAxis 27998371 false [7,10,20,25] :=
  reindexAxis perm13240 perm13240Surj (by decide +kernel) (by decide +kernel) rowAxis21Canonical
private def perm04231 (i : Fin 5) : Fin 5 := ([0,4,2,3,1] : List (Fin 5))[i.val]!
private theorem perm04231Surj : Function.Surjective perm04231 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04231 i = j
  decide +kernel
private theorem rowAxis22Canonical : excludesAxis 5978947 false [3,12,21,26] := fun t v c nd => axis_impossible 5978947 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis22 : excludesAxis 27998371 false [7,12,17,26] :=
  reindexAxis perm04231 perm04231Surj (by decide +kernel) (by decide +kernel) rowAxis22Canonical
private def perm14230 (i : Fin 5) : Fin 5 := ([1,4,2,3,0] : List (Fin 5))[i.val]!
private theorem perm14230Surj : Function.Surjective perm14230 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm14230 i = j
  decide +kernel
private theorem rowAxis23Canonical : excludesAxis 3881797 false [3,12,21,26] := fun t v c nd => axis_impossible 3881797 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis23 : excludesAxis 27998371 false [7,12,18,25] :=
  reindexAxis perm14230 perm14230Surj (by decide +kernel) (by decide +kernel) rowAxis23Canonical
private def perm03412 (i : Fin 5) : Fin 5 := ([0,3,4,1,2] : List (Fin 5))[i.val]!
private theorem perm03412Surj : Function.Surjective perm03412 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03412 i = j
  decide +kernel
private theorem rowAxis24Canonical : excludesAxis 14871235 false [3,12,21,26] := fun t v c nd => axis_impossible 14871235 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis24 : excludesAxis 27998371 false [9,14,18,21] :=
  reindexAxis perm03412 perm03412Surj (by decide +kernel) (by decide +kernel) rowAxis24Canonical
private def perm03421 (i : Fin 5) : Fin 5 := ([0,3,4,2,1] : List (Fin 5))[i.val]!
private theorem perm03421Surj : Function.Surjective perm03421 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03421 i = j
  decide +kernel
private theorem rowAxis25Canonical : excludesAxis 5728963 false [3,12,21,26] := fun t v c nd => axis_impossible 5728963 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis25 : excludesAxis 27998371 false [9,14,19,20] :=
  reindexAxis perm03421 perm03421Surj (by decide +kernel) (by decide +kernel) rowAxis25Canonical
private def perm04312 (i : Fin 5) : Fin 5 := ([0,4,3,1,2] : List (Fin 5))[i.val]!
private theorem perm04312Surj : Function.Surjective perm04312 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04312 i = j
  decide +kernel
private theorem rowAxis26Canonical : excludesAxis 14867267 false [3,12,21,26] := fun t v c nd => axis_impossible 14867267 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis26 : excludesAxis 27998371 false [10,13,17,22] :=
  reindexAxis perm04312 perm04312Surj (by decide +kernel) (by decide +kernel) rowAxis26Canonical
private def perm13420 (i : Fin 5) : Fin 5 := ([1,3,4,2,0] : List (Fin 5))[i.val]!
private theorem perm13420Surj : Function.Surjective perm13420 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm13420 i = j
  decide +kernel
private theorem rowAxis27Canonical : excludesAxis 3631813 false [3,12,21,26] := fun t v c nd => axis_impossible 3631813 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis27 : excludesAxis 27998371 false [10,13,19,20] :=
  reindexAxis perm13420 perm13420Surj (by decide +kernel) (by decide +kernel) rowAxis27Canonical
private def perm04321 (i : Fin 5) : Fin 5 := ([0,4,3,2,1] : List (Fin 5))[i.val]!
private theorem perm04321Surj : Function.Surjective perm04321 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04321 i = j
  decide +kernel
private theorem rowAxis28Canonical : excludesAxis 5724995 false [3,12,21,26] := fun t v c nd => axis_impossible 5724995 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis28 : excludesAxis 27998371 false [11,12,17,22] :=
  reindexAxis perm04321 perm04321Surj (by decide +kernel) (by decide +kernel) rowAxis28Canonical
private def perm14320 (i : Fin 5) : Fin 5 := ([1,4,3,2,0] : List (Fin 5))[i.val]!
private theorem perm14320Surj : Function.Surjective perm14320 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm14320 i = j
  decide +kernel
private theorem rowAxis29Canonical : excludesAxis 3627845 false [3,12,21,26] := fun t v c nd => axis_impossible 3627845 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis29 : excludesAxis 27998371 false [11,12,18,21] :=
  reindexAxis perm14320 perm14320Surj (by decide +kernel) (by decide +kernel) rowAxis29Canonical
private theorem colAxis0Canonical : excludesAxis 30095461 true [1,2,12,20] := fun t v c nd => axis_impossible 30095461 true [1,2,12,20] bankPool canonicalSteps1052678 (by decide +kernel) v c nd
private theorem colAxis0 : excludesAxis 27998371 true [1,4,10,18] :=
  reindexAxis perm02134 perm02134Surj (by decide +kernel) (by decide +kernel) colAxis0Canonical
private theorem colAxis1Canonical : excludesAxis 27998371 true [3,12,21,26] := fun t v c nd => axis_impossible 27998371 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis1 : excludesAxis 27998371 true [3,12,21,26] :=
  reindexAxis perm01234 perm01234Surj (by decide +kernel) (by decide +kernel) colAxis1Canonical
private theorem colAxis2Canonical : excludesAxis 23935267 true [3,12,21,26] := fun t v c nd => axis_impossible 23935267 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis2 : excludesAxis 27998371 true [3,12,22,25] :=
  reindexAxis perm01324 perm01324Surj (by decide +kernel) (by decide +kernel) colAxis2Canonical
private theorem colAxis3Canonical : excludesAxis 27744419 true [3,12,21,26] := fun t v c nd => axis_impossible 27744419 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis3 : excludesAxis 27998371 true [3,13,20,26] :=
  reindexAxis perm01243 perm01243Surj (by decide +kernel) (by decide +kernel) colAxis3Canonical
private theorem colAxis4Canonical : excludesAxis 15555107 true [3,12,21,26] := fun t v c nd => axis_impossible 15555107 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis4 : excludesAxis 27998371 true [3,13,22,24] :=
  reindexAxis perm01342 perm01342Surj (by decide +kernel) (by decide +kernel) colAxis4Canonical
private def perm10423 (i : Fin 5) : Fin 5 := ([1,0,4,2,3] : List (Fin 5))[i.val]!
private theorem perm10423Surj : Function.Surjective perm10423 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm10423 i = j
  decide +kernel
private theorem colAxis5Canonical : excludesAxis 22472003 true [3,13,21,26] := fun t v c nd => axis_impossible 22472003 true [3,13,21,26] bankPool canonicalSteps69214216 (by decide +kernel) v c nd
private theorem colAxis5 : excludesAxis 27998371 true [3,13,22,26] :=
  reindexAxis perm10423 perm10423Surj (by decide +kernel) (by decide +kernel) colAxis5Canonical
private theorem colAxis6Canonical : excludesAxis 23554339 true [3,12,21,26] := fun t v c nd => axis_impossible 23554339 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis6 : excludesAxis 27998371 true [3,14,20,25] :=
  reindexAxis perm01423 perm01423Surj (by decide +kernel) (by decide +kernel) colAxis6Canonical
private theorem colAxis7Canonical : excludesAxis 15428131 true [3,12,21,26] := fun t v c nd => axis_impossible 15428131 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis7 : excludesAxis 27998371 true [3,14,21,24] :=
  reindexAxis perm01432 perm01432Surj (by decide +kernel) (by decide +kernel) colAxis7Canonical
private def perm10324 (i : Fin 5) : Fin 5 := ([1,0,3,2,4] : List (Fin 5))[i.val]!
private theorem perm10324Surj : Function.Surjective perm10324 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm10324 i = j
  decide +kernel
private theorem colAxis8Canonical : excludesAxis 22852931 true [3,13,21,26] := fun t v c nd => axis_impossible 22852931 true [3,13,21,26] bankPool canonicalSteps69214216 (by decide +kernel) v c nd
private theorem colAxis8 : excludesAxis 27998371 true [3,14,21,26] :=
  reindexAxis perm10324 perm10324Surj (by decide +kernel) (by decide +kernel) colAxis8Canonical
private theorem colAxis9Canonical : excludesAxis 30226537 true [3,5,14,24] := fun t v c nd => axis_impossible 30226537 true [3,5,14,24] bankPool canonicalSteps16793640 (by decide +kernel) v c nd
private theorem colAxis9 : excludesAxis 27998371 true [5,9,14,18] :=
  reindexAxis perm02314 perm02314Surj (by decide +kernel) (by decide +kernel) colAxis9Canonical
private theorem colAxis10Canonical : excludesAxis 29845609 true [3,5,14,24] := fun t v c nd => axis_impossible 29845609 true [3,5,14,24] bankPool canonicalSteps16793640 (by decide +kernel) v c nd
private theorem colAxis10 : excludesAxis 27998371 true [5,10,17,22] :=
  reindexAxis perm02413 perm02413Surj (by decide +kernel) (by decide +kernel) colAxis10Canonical
private def perm20413 (i : Fin 5) : Fin 5 := ([2,0,4,1,3] : List (Fin 5))[i.val]!
private theorem perm20413Surj : Function.Surjective perm20413 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm20413 i = j
  decide +kernel
private theorem colAxis11Canonical : excludesAxis 29811818 true [3,5,14,24] := fun t v c nd => axis_impossible 29811818 true [3,5,14,24] bankPool canonicalSteps16793640 (by decide +kernel) v c nd
private theorem colAxis11 : excludesAxis 27998371 true [5,10,19,20] :=
  reindexAxis perm20413 perm20413Surj (by decide +kernel) (by decide +kernel) colAxis11Canonical
private theorem colAxis12Canonical : excludesAxis 30095461 true [3,12,21,22] := fun t v c nd => axis_impossible 30095461 true [3,12,21,22] bankPool canonicalSteps6295560 (by decide +kernel) v c nd
private theorem colAxis12 : excludesAxis 27998371 true [5,10,19,22] :=
  reindexAxis perm02134 perm02134Surj (by decide +kernel) (by decide +kernel) colAxis12Canonical
private theorem colAxis13Canonical : excludesAxis 30095461 true [3,12,21,26] := fun t v c nd => axis_impossible 30095461 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis13 : excludesAxis 27998371 true [5,10,19,28] :=
  reindexAxis perm02134 perm02134Surj (by decide +kernel) (by decide +kernel) colAxis13Canonical
private def perm13024 (i : Fin 5) : Fin 5 := ([1,3,0,2,4] : List (Fin 5))[i.val]!
private theorem perm13024Surj : Function.Surjective perm13024 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm13024 i = j
  decide +kernel
private theorem colAxis14Canonical : excludesAxis 20753797 true [3,12,21,27] := fun t v c nd => axis_impossible 20753797 true [3,12,21,27] bankPool canonicalSteps136318984 (by decide +kernel) v c nd
private theorem colAxis14 : excludesAxis 27998371 true [5,10,19,30] :=
  reindexAxis perm13024 perm13024Surj (by decide +kernel) (by decide +kernel) colAxis14Canonical
private theorem colAxis15Canonical : excludesAxis 30226537 true [3,12,21,26] := fun t v c nd => axis_impossible 30226537 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis15 : excludesAxis 27998371 true [5,10,22,25] :=
  reindexAxis perm02314 perm02314Surj (by decide +kernel) (by decide +kernel) colAxis15Canonical
private def perm13204 (i : Fin 5) : Fin 5 := ([1,3,2,0,4] : List (Fin 5))[i.val]!
private theorem perm13204Surj : Function.Surjective perm13204 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm13204 i = j
  decide +kernel
private theorem colAxis16Canonical : excludesAxis 20618633 true [3,12,21,27] := fun t v c nd => axis_impossible 20618633 true [3,12,21,27] bankPool canonicalSteps136318984 (by decide +kernel) v c nd
private theorem colAxis16 : excludesAxis 27998371 true [5,10,22,27] :=
  reindexAxis perm13204 perm13204Surj (by decide +kernel) (by decide +kernel) colAxis16Canonical
private def perm20314 (i : Fin 5) : Fin 5 := ([2,0,3,1,4] : List (Fin 5))[i.val]!
private theorem perm20314Surj : Function.Surjective perm20314 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm20314 i = j
  decide +kernel
private theorem colAxis17Canonical : excludesAxis 30192746 true [3,5,14,24] := fun t v c nd => axis_impossible 30192746 true [3,5,14,24] bankPool canonicalSteps16793640 (by decide +kernel) v c nd
private theorem colAxis17 : excludesAxis 27998371 true [5,11,12,18] :=
  reindexAxis perm20314 perm20314Surj (by decide +kernel) (by decide +kernel) colAxis17Canonical
private theorem colAxis18Canonical : excludesAxis 29841509 true [3,12,21,22] := fun t v c nd => axis_impossible 29841509 true [3,12,21,22] bankPool canonicalSteps6295560 (by decide +kernel) v c nd
private theorem colAxis18 : excludesAxis 27998371 true [5,11,14,18] :=
  reindexAxis perm02143 perm02143Surj (by decide +kernel) (by decide +kernel) colAxis18Canonical
private theorem colAxis19Canonical : excludesAxis 29841509 true [3,12,21,26] := fun t v c nd => axis_impossible 29841509 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis19 : excludesAxis 27998371 true [5,11,18,28] :=
  reindexAxis perm02143 perm02143Surj (by decide +kernel) (by decide +kernel) colAxis19Canonical
private def perm14023 (i : Fin 5) : Fin 5 := ([1,4,0,2,3] : List (Fin 5))[i.val]!
private theorem perm14023Surj : Function.Surjective perm14023 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm14023 i = j
  decide +kernel
private theorem colAxis20Canonical : excludesAxis 20309381 true [3,12,21,27] := fun t v c nd => axis_impossible 20309381 true [3,12,21,27] bankPool canonicalSteps136318984 (by decide +kernel) v c nd
private theorem colAxis20 : excludesAxis 27998371 true [5,11,18,30] :=
  reindexAxis perm14023 perm14023Surj (by decide +kernel) (by decide +kernel) colAxis20Canonical
private theorem colAxis21Canonical : excludesAxis 30095461 true [3,13,21,30] := fun t v c nd => axis_impossible 30095461 true [3,13,21,30] bankPool canonicalSteps1075847176 (by decide +kernel) v c nd
private theorem colAxis21 : excludesAxis 27998371 true [5,11,19,30] :=
  reindexAxis perm02134 perm02134Surj (by decide +kernel) (by decide +kernel) colAxis21Canonical
private theorem colAxis22Canonical : excludesAxis 30234737 true [3,12,21,26] := fun t v c nd => axis_impossible 30234737 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis22 : excludesAxis 27998371 true [5,11,22,24] :=
  reindexAxis perm02341 perm02341Surj (by decide +kernel) (by decide +kernel) colAxis22Canonical
private theorem colAxis23Canonical : excludesAxis 30095461 true [3,13,22,28] := fun t v c nd => axis_impossible 30095461 true [3,13,22,28] bankPool canonicalSteps272637960 (by decide +kernel) v c nd
private theorem colAxis23 : excludesAxis 27998371 true [5,11,22,26] :=
  reindexAxis perm02134 perm02134Surj (by decide +kernel) (by decide +kernel) colAxis23Canonical
private theorem colAxis24Canonical : excludesAxis 29845609 true [3,12,21,26] := fun t v c nd => axis_impossible 29845609 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis24 : excludesAxis 27998371 true [5,14,18,25] :=
  reindexAxis perm02413 perm02413Surj (by decide +kernel) (by decide +kernel) colAxis24Canonical
private def perm14203 (i : Fin 5) : Fin 5 := ([1,4,2,0,3] : List (Fin 5))[i.val]!
private theorem perm14203Surj : Function.Surjective perm14203 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm14203 i = j
  decide +kernel
private theorem colAxis25Canonical : excludesAxis 20174217 true [3,12,21,27] := fun t v c nd => axis_impossible 20174217 true [3,12,21,27] bankPool canonicalSteps136318984 (by decide +kernel) v c nd
private theorem colAxis25 : excludesAxis 27998371 true [5,14,18,27] :=
  reindexAxis perm14203 perm14203Surj (by decide +kernel) (by decide +kernel) colAxis25Canonical
private theorem colAxis26Canonical : excludesAxis 30107761 true [3,12,21,26] := fun t v c nd => axis_impossible 30107761 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis26 : excludesAxis 27998371 true [5,14,19,24] :=
  reindexAxis perm02431 perm02431Surj (by decide +kernel) (by decide +kernel) colAxis26Canonical
private theorem colAxis27Canonical : excludesAxis 29841509 true [3,13,22,28] := fun t v c nd => axis_impossible 29841509 true [3,13,22,28] bankPool canonicalSteps272637960 (by decide +kernel) v c nd
private theorem colAxis27 : excludesAxis 27998371 true [5,14,19,26] :=
  reindexAxis perm02143 perm02143Surj (by decide +kernel) (by decide +kernel) colAxis27Canonical
private def perm20134 (i : Fin 5) : Fin 5 := ([2,0,1,3,4] : List (Fin 5))[i.val]!
private theorem perm20134Surj : Function.Surjective perm20134 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm20134 i = j
  decide +kernel
private theorem colAxis28Canonical : excludesAxis 30061670 true [3,13,21,30] := fun t v c nd => axis_impossible 30061670 true [3,13,21,30] bankPool canonicalSteps1075847176 (by decide +kernel) v c nd
private theorem colAxis28 : excludesAxis 27998371 true [5,14,22,27] :=
  reindexAxis perm20134 perm20134Surj (by decide +kernel) (by decide +kernel) colAxis28Canonical
private theorem colAxis29Canonical : excludesAxis 24000805 true [3,12,21,26] := fun t v c nd => axis_impossible 24000805 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis29 : excludesAxis 27998371 true [6,9,19,28] :=
  reindexAxis perm03124 perm03124Surj (by decide +kernel) (by decide +kernel) colAxis29Canonical
private theorem colAxis30Canonical : excludesAxis 28194985 true [3,12,21,26] := fun t v c nd => axis_impossible 28194985 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis30 : excludesAxis 27998371 true [6,9,21,26] :=
  reindexAxis perm03214 perm03214Surj (by decide +kernel) (by decide +kernel) colAxis30Canonical
private theorem colAxis31Canonical : excludesAxis 23556389 true [3,12,21,26] := fun t v c nd => axis_impossible 23556389 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis31 : excludesAxis 27998371 true [6,11,17,28] :=
  reindexAxis perm04123 perm04123Surj (by decide +kernel) (by decide +kernel) colAxis31Canonical
private theorem colAxis32Canonical : excludesAxis 13999697 true [3,12,21,26] := fun t v c nd => axis_impossible 13999697 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis32 : excludesAxis 27998371 true [6,11,21,24] :=
  reindexAxis perm12340 perm12340Surj (by decide +kernel) (by decide +kernel) colAxis32Canonical
private def perm12304 (i : Fin 5) : Fin 5 := ([1,2,3,0,4] : List (Fin 5))[i.val]!
private theorem perm12304Surj : Function.Surjective perm12304 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm12304 i = j
  decide +kernel
private theorem colAxis33Canonical : excludesAxis 22650185 true [3,13,21,26] := fun t v c nd => axis_impossible 22650185 true [3,13,21,26] bankPool canonicalSteps69214216 (by decide +kernel) v c nd
private theorem colAxis33 : excludesAxis 27998371 true [6,11,21,26] :=
  reindexAxis perm12304 perm12304Surj (by decide +kernel) (by decide +kernel) colAxis33Canonical
private theorem colAxis34Canonical : excludesAxis 27750569 true [3,12,21,26] := fun t v c nd => axis_impossible 27750569 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis34 : excludesAxis 27998371 true [6,13,17,26] :=
  reindexAxis perm04213 perm04213Surj (by decide +kernel) (by decide +kernel) colAxis34Canonical
private theorem colAxis35Canonical : excludesAxis 13872721 true [3,12,21,26] := fun t v c nd => axis_impossible 13872721 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis35 : excludesAxis 27998371 true [6,13,19,24] :=
  reindexAxis perm12430 perm12430Surj (by decide +kernel) (by decide +kernel) colAxis35Canonical
private def perm12403 (i : Fin 5) : Fin 5 := ([1,2,4,0,3] : List (Fin 5))[i.val]!
private theorem perm12403Surj : Function.Surjective perm12403 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm12403 i = j
  decide +kernel
private theorem colAxis36Canonical : excludesAxis 22269257 true [3,13,21,26] := fun t v c nd => axis_impossible 22269257 true [3,13,21,26] bankPool canonicalSteps69214216 (by decide +kernel) v c nd
private theorem colAxis36 : excludesAxis 27998371 true [6,13,19,26] :=
  reindexAxis perm12403 perm12403Surj (by decide +kernel) (by decide +kernel) colAxis36Canonical
private def perm30214 (i : Fin 5) : Fin 5 := ([3,0,2,1,4] : List (Fin 5))[i.val]!
private theorem perm30214Surj : Function.Surjective perm30214 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm30214 i = j
  decide +kernel
private theorem colAxis37Canonical : excludesAxis 27145418 true [3,5,14,24] := fun t v c nd => axis_impossible 27145418 true [3,5,14,24] bankPool canonicalSteps16793640 (by decide +kernel) v c nd
private theorem colAxis37 : excludesAxis 27998371 true [7,9,12,18] :=
  reindexAxis perm30214 perm30214Surj (by decide +kernel) (by decide +kernel) colAxis37Canonical
private theorem colAxis38Canonical : excludesAxis 15620645 true [3,12,21,26] := fun t v c nd => axis_impossible 15620645 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis38 : excludesAxis 27998371 true [7,9,18,28] :=
  reindexAxis perm03142 perm03142Surj (by decide +kernel) (by decide +kernel) colAxis38Canonical
private theorem colAxis39Canonical : excludesAxis 28203185 true [3,12,21,26] := fun t v c nd => axis_impossible 28203185 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis39 : excludesAxis 27998371 true [7,9,20,26] :=
  reindexAxis perm03241 perm03241Surj (by decide +kernel) (by decide +kernel) colAxis39Canonical
private def perm40213 (i : Fin 5) : Fin 5 := ([4,0,2,1,3] : List (Fin 5))[i.val]!
private theorem perm40213Surj : Function.Surjective perm40213 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm40213 i = j
  decide +kernel
private theorem colAxis40Canonical : excludesAxis 26669258 true [3,5,14,24] := fun t v c nd => axis_impossible 26669258 true [3,5,14,24] bankPool canonicalSteps16793640 (by decide +kernel) v c nd
private theorem colAxis40 : excludesAxis 27998371 true [7,10,17,20] :=
  reindexAxis perm40213 perm40213Surj (by decide +kernel) (by decide +kernel) colAxis40Canonical
private theorem colAxis41Canonical : excludesAxis 15430181 true [3,12,21,26] := fun t v c nd => axis_impossible 15430181 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis41 : excludesAxis 27998371 true [7,10,17,28] :=
  reindexAxis perm04132 perm04132Surj (by decide +kernel) (by decide +kernel) colAxis41Canonical
private theorem colAxis42Canonical : excludesAxis 11968145 true [3,12,21,26] := fun t v c nd => axis_impossible 11968145 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis42 : excludesAxis 27998371 true [7,10,20,25] :=
  reindexAxis perm13240 perm13240Surj (by decide +kernel) (by decide +kernel) colAxis42Canonical
private theorem colAxis43Canonical : excludesAxis 28012721 true [3,12,21,26] := fun t v c nd => axis_impossible 28012721 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis43 : excludesAxis 27998371 true [7,12,17,26] :=
  reindexAxis perm04231 perm04231Surj (by decide +kernel) (by decide +kernel) colAxis43Canonical
private theorem colAxis44Canonical : excludesAxis 11777681 true [3,12,21,26] := fun t v c nd => axis_impossible 11777681 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis44 : excludesAxis 27998371 true [7,12,18,25] :=
  reindexAxis perm14230 perm14230Surj (by decide +kernel) (by decide +kernel) colAxis44Canonical
private theorem colAxis45Canonical : excludesAxis 15624745 true [3,12,21,26] := fun t v c nd => axis_impossible 15624745 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis45 : excludesAxis 27998371 true [9,14,18,21] :=
  reindexAxis perm03412 perm03412Surj (by decide +kernel) (by decide +kernel) colAxis45Canonical
private theorem colAxis46Canonical : excludesAxis 24013105 true [3,12,21,26] := fun t v c nd => axis_impossible 24013105 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis46 : excludesAxis 27998371 true [9,14,19,20] :=
  reindexAxis perm03421 perm03421Surj (by decide +kernel) (by decide +kernel) colAxis46Canonical
private theorem colAxis47Canonical : excludesAxis 15561257 true [3,12,21,26] := fun t v c nd => axis_impossible 15561257 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis47 : excludesAxis 27998371 true [10,13,17,22] :=
  reindexAxis perm04312 perm04312Surj (by decide +kernel) (by decide +kernel) colAxis47Canonical
private theorem colAxis48Canonical : excludesAxis 7778065 true [3,12,21,26] := fun t v c nd => axis_impossible 7778065 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis48 : excludesAxis 27998371 true [10,13,19,20] :=
  reindexAxis perm13420 perm13420Surj (by decide +kernel) (by decide +kernel) colAxis48Canonical
private def perm13402 (i : Fin 5) : Fin 5 := ([1,3,4,0,2] : List (Fin 5))[i.val]!
private theorem perm13402Surj : Function.Surjective perm13402 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm13402 i = j
  decide +kernel
private theorem colAxis49Canonical : excludesAxis 8048393 true [3,13,21,26] := fun t v c nd => axis_impossible 8048393 true [3,13,21,26] bankPool canonicalSteps69214216 (by decide +kernel) v c nd
private theorem colAxis49 : excludesAxis 27998371 true [10,13,19,22] :=
  reindexAxis perm13402 perm13402Surj (by decide +kernel) (by decide +kernel) colAxis49Canonical
private theorem colAxis50Canonical : excludesAxis 23949617 true [3,12,21,26] := fun t v c nd => axis_impossible 23949617 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis50 : excludesAxis 27998371 true [11,12,17,22] :=
  reindexAxis perm04321 perm04321Surj (by decide +kernel) (by decide +kernel) colAxis50Canonical
private theorem colAxis51Canonical : excludesAxis 7714577 true [3,12,21,26] := fun t v c nd => axis_impossible 7714577 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis51 : excludesAxis 27998371 true [11,12,18,21] :=
  reindexAxis perm14320 perm14320Surj (by decide +kernel) (by decide +kernel) colAxis51Canonical
private def perm14302 (i : Fin 5) : Fin 5 := ([1,4,3,0,2] : List (Fin 5))[i.val]!
private theorem perm14302Surj : Function.Surjective perm14302 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm14302 i = j
  decide +kernel
private theorem colAxis52Canonical : excludesAxis 7984905 true [3,13,21,26] := fun t v c nd => axis_impossible 7984905 true [3,13,21,26] bankPool canonicalSteps69214216 (by decide +kernel) v c nd
private theorem colAxis52 : excludesAxis 27998371 true [11,14,18,21] :=
  reindexAxis perm14302 perm14302Surj (by decide +kernel) (by decide +kernel) colAxis52Canonical
private theorem bankCons {P : List M → Prop} {v : List M} {t : List (List M)}
    (h : P v) (r : ∀ z ∈ t, P z) : ∀ z ∈ v::t, P z := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hz; exact h; exact r z hz
private theorem bankScanFirst {cs can : List (List M)} {cl : List M}
    (h : missing cs [] = some cl) (s : cl.all (fun m => scan cs can 3 [m]) = true) :
    scan cs can 4 [] = true := by simpa [scan,h] using s
private def rowBanks : List (List M) := [[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,19,28],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[11,12,17,22],[11,12,18,21]]
private theorem rowAll : ∀ v ∈ rowBanks, excludesAxis 27998371 false v := (bankCons rowAxis0 (bankCons rowAxis1 (bankCons rowAxis2 (bankCons rowAxis3 (bankCons rowAxis4 (bankCons rowAxis5 (bankCons rowAxis6 (bankCons rowAxis7 (bankCons rowAxis8 (bankCons rowAxis9 (bankCons rowAxis10 (bankCons rowAxis11 (bankCons rowAxis12 (bankCons rowAxis13 (bankCons rowAxis14 (bankCons rowAxis15 (bankCons rowAxis16 (bankCons rowAxis17 (bankCons rowAxis18 (bankCons rowAxis19 (bankCons rowAxis20 (bankCons rowAxis21 (bankCons rowAxis22 (bankCons rowAxis23 (bankCons rowAxis24 (bankCons rowAxis25 (bankCons rowAxis26 (bankCons rowAxis27 (bankCons rowAxis28 (bankCons rowAxis29 (by simp : ∀ z ∈ ([] : List (List M)), excludesAxis 27998371 false z)))))))))))))))))))))))))))))))
private theorem rowFour : allFour rowBanks = true := by decide +kernel
private theorem rowFirst : missing (clauses 27998371 false) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS1 : scan (clauses 27998371 false) rowBanks 3 [1] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS5 : scan (clauses 27998371 false) rowBanks 3 [5] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS9 : scan (clauses 27998371 false) rowBanks 3 [9] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS13 : scan (clauses 27998371 false) rowBanks 3 [13] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS17 : scan (clauses 27998371 false) rowBanks 3 [17] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS21 : scan (clauses 27998371 false) rowBanks 3 [21] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS25 : scan (clauses 27998371 false) rowBanks 3 [25] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS29 : scan (clauses 27998371 false) rowBanks 3 [29] = true := by decide +kernel
private theorem rowScan : scan (clauses 27998371 false) rowBanks 4 [] = true := by
  apply bankScanFirst rowFirst
  simp only [List.all_cons,List.all_nil,rowS1,rowS5,rowS9,rowS13,rowS17,rowS21,rowS25,rowS29,Bool.true_and]
private def colBanks : List (List M) := [[1,4,10,18],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,13,22,26],[3,14,20,25],[3,14,21,24],[3,14,21,26],[5,9,14,18],[5,10,17,22],[5,10,19,20],[5,10,19,22],[5,10,19,28],[5,10,19,30],[5,10,22,25],[5,10,22,27],[5,11,12,18],[5,11,14,18],[5,11,18,28],[5,11,18,30],[5,11,19,30],[5,11,22,24],[5,11,22,26],[5,14,18,25],[5,14,18,27],[5,14,19,24],[5,14,19,26],[5,14,22,27],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,11,21,26],[6,13,17,26],[6,13,19,24],[6,13,19,26],[7,9,12,18],[7,9,18,28],[7,9,20,26],[7,10,17,20],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,19,22],[11,12,17,22],[11,12,18,21],[11,14,18,21]]
private theorem colAll : ∀ v ∈ colBanks, excludesAxis 27998371 true v := (bankCons colAxis0 (bankCons colAxis1 (bankCons colAxis2 (bankCons colAxis3 (bankCons colAxis4 (bankCons colAxis5 (bankCons colAxis6 (bankCons colAxis7 (bankCons colAxis8 (bankCons colAxis9 (bankCons colAxis10 (bankCons colAxis11 (bankCons colAxis12 (bankCons colAxis13 (bankCons colAxis14 (bankCons colAxis15 (bankCons colAxis16 (bankCons colAxis17 (bankCons colAxis18 (bankCons colAxis19 (bankCons colAxis20 (bankCons colAxis21 (bankCons colAxis22 (bankCons colAxis23 (bankCons colAxis24 (bankCons colAxis25 (bankCons colAxis26 (bankCons colAxis27 (bankCons colAxis28 (bankCons colAxis29 (bankCons colAxis30 (bankCons colAxis31 (bankCons colAxis32 (bankCons colAxis33 (bankCons colAxis34 (bankCons colAxis35 (bankCons colAxis36 (bankCons colAxis37 (bankCons colAxis38 (bankCons colAxis39 (bankCons colAxis40 (bankCons colAxis41 (bankCons colAxis42 (bankCons colAxis43 (bankCons colAxis44 (bankCons colAxis45 (bankCons colAxis46 (bankCons colAxis47 (bankCons colAxis48 (bankCons colAxis49 (bankCons colAxis50 (bankCons colAxis51 (bankCons colAxis52 (by simp : ∀ z ∈ ([] : List (List M)), excludesAxis 27998371 true z))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem colFour : allFour colBanks = true := by decide +kernel
private theorem colFirst : missing (clauses 27998371 true) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS1 : scan (clauses 27998371 true) colBanks 3 [1] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS5 : scan (clauses 27998371 true) colBanks 3 [5] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS9 : scan (clauses 27998371 true) colBanks 3 [9] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS13 : scan (clauses 27998371 true) colBanks 3 [13] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS17 : scan (clauses 27998371 true) colBanks 3 [17] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS21 : scan (clauses 27998371 true) colBanks 3 [21] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS25 : scan (clauses 27998371 true) colBanks 3 [25] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS29 : scan (clauses 27998371 true) colBanks 3 [29] = true := by decide +kernel
private theorem colScan : scan (clauses 27998371 true) colBanks 4 [] = true := by
  apply bankScanFirst colFirst
  simp only [List.all_cons,List.all_nil,colS1,colS5,colS9,colS13,colS17,colS21,colS25,colS29,Bool.true_and]
private theorem applyEight (slack : ∀ r ∈ rowBanks, ∀ c ∈ colBanks, deniesQuartets 27998371 r c)
    (gs : List G) (len : gs.length ≤ 8) (out : decode 27998371 ∈ gs.foldl step free) : False :=
  close_eight 27998371 rowBanks colBanks rowScan colScan rowFour colFour rowAll colAll slack gs len out

namespace SlackWork
def mask256:Nat:=2 ^ 256 - 1
def negD (d w:Nat):Nat:=(w^^^mask256)&&&d
def andD (d a b:Nat):Nat:=(a&&&b)&&&d
def orD (d a b:Nat):Nat:=(a|||b)&&&d
def opD (d:Nat) (op:Nat) (a b:Nat):Nat :=
  if op==0 then andD d a b
  else if op==1 then orD d a b
  else if op==2 then andD d a (negD d b)
  else andD d (negD d a) b
def allowedB (u:Bool) (op:Nat):Bool :=
  decide (op < 2)||(u&&decide (op < 4))
def flipOp (op:Nat):Nat :=
  if op==2 then 3 else if op==3 then 2 else op
def nrmD (u:Bool) (d w:Nat):Nat :=
  if u&&w.testBit 0 then negD d w else w&&&d
def kept {α : Type} (b:Bool) (x : α) (xs:List α):List α :=
  if b then x :: xs else xs
def RunD (u:Bool) (d y:Nat) (t : ℕ) (ws:List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop,P 0 [y] →
    (∀ {s xs zs},List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a b r} (op:Nat) (ka kb:Bool),
      allowedB u op = true →
      opD d op a b ≠ 0 →
      opD d op a b ≠ d →
      opD d op a b ∉ (a :: b :: r) →
      P s (opD d op a b :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section
variable {u:Bool} {d y:Nat}
theorem Run.done : RunD u d y 0 [y]:=fun _ dn _ _=>dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD u d y s xs) :
    RunD u d y s zs:=fun P dn q b=>q p (h P dn q b)
theorem Run.two {s a b r} (op:Nat) (ka kb:Bool)
    (hop : allowedB u op = true)
    (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
    (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))) :
    RunD u d y (s + 1) (a :: b :: r):=fun P dn q v=>v op ka kb hop h0 hd hm (h P dn q v)
theorem Run.fold {P : ∀ t ws,RunD u d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD u d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (two : ∀ {s a b r} (op:Nat) (ka kb:Bool)
      (hop : allowedB u op = true)
      (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
      (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two op ka kb hop h0 hd hm h))
    {t ws} (h : RunD u d y t ws) : P t ws h:=by
  have hex:=h (fun s xs=>∃ h' : RunD u d y s xs,P s xs h')
    ⟨Run.done,done⟩
    (fun hp ⟨h',ih⟩=>⟨Run.perm hp h',perm hp h' ih⟩)
    (fun op ka kb hop h0 hd hm ⟨h',ih⟩=>⟨Run.two op ka kb hop h0 hd hm h',two op ka kb hop h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp=>hp
end
theorem allowed_cases {u:Bool} {op:Nat} (h : allowedB u op = true) :
    op = 0 ∨ op = 1 ∨ (u = true ∧ op = 2) ∨ (u = true ∧ op = 3):=by
  simp only [allowedB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨hu,h⟩
  · omega
  · have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hu,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu,rfl⟩))
theorem opD_comm {u:Bool} (d:Nat) {op:Nat} (hop : allowedB u op = true) (a b:Nat) :
    opD d op a b = opD d (flipOp op) b a:=by
  rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [opD,flipOp,andD,orD,Nat.and_comm,Nat.or_comm]
theorem flipOp_allowed {u:Bool} {op:Nat} (hop : allowedB u op = true) :
    allowedB u (flipOp op) = true:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [allowedB,flipOp]
theorem kept_map {α β : Type} (e : α → β) (b:Bool) (x : α) (xs:List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e):=by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b:Bool) (x a : α) (xs:List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs:=by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b:Bool) (x : α) (xs:List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup:=by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem keep_perm {α : Type} {xs ys:List α} (p : xs.Perm ys) (b:Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys):=by cases b <;> simpa [kept] using p
theorem run_len {u d y s xs} (h : RunD u d y s xs) :
    xs.length ≤ s + 1:=by
  induction h using Run.fold with
  | done=>simp
  | perm hp _ ih=>rwa [← hp.length_eq]
  | two _ ka kb _ _ _ _ _ ih=>cases ka <;> cases kb <;> simp_all [kept] <;> omega
theorem zero_done {u d y t ws} (h : RunD u d y t ws) :
    t = 0 → ws = [y]:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | two=>simp
def IsConst (d w:Nat) : Prop:=(w&&&d) = 0 ∨ (w&&&d) = d
def isConstB (d w:Nat):Bool:=(w&&&d==0)||(w&&&d==d)
theorem isConstB_iff (d w:Nat) : isConstB d w = true ↔ IsConst d w:=by
  simp [isConstB,IsConst]
def Avail (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) : Prop :=
  IsConst d w ∨ (∃ v ∈ bank,(v&&&d) = (w&&&d)) ∨ (u = true ∧ ∃ v ∈ bank,(v&&&d) = negD d w)
def availB (u:Bool) (d:Nat) (bank:List Nat) (w:Nat):Bool :=
  let m:=w&&&d
  m==0||m==d||bank.any (fun v=>(v&&&d)==m) ||
    (u&&bank.any (fun v=>(v&&&d)==negD d w))
theorem availB_iff (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) :
    availB u d bank w = true ↔ Avail u d bank w:=by
  simp [availB,Avail,IsConst,or_assoc]
def NatReach (u:Bool) (d:Nat) (roots:List Nat):Nat → List Nat → Prop
  | 0,bank=>bank = roots
  | p + 1,bank =>
    ∃ b a c op,allowedB u op = true ∧ bank = opD d op a c :: b ∧
      NatReach u d roots p b ∧ Avail u d b a ∧ Avail u d b c
def Lower (u:Bool) (d:Nat) (roots:List Nat) (T:Nat) (L:Nat) : Prop :=
  ∀ p bank,NatReach u d roots p bank → Avail u d bank T → L ≤ p
theorem mask256_bit (i:Nat) : mask256.testBit i = decide (i < 256):=by
  rw [mask256,Nat.testBit_two_pow_sub_one]
theorem opD_and_sub {d d1:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d) (op a b:Nat) :
    opD d1 op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  have h2:=congrArg (fun v=>v.testBit i) hsub
  unfold opD
  split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at * <;>
    cases hi : d.testBit i <;> simp_all
theorem negD_invol {d:Nat} (hd : d&&&mask256 = d) (a:Nat) :
    negD d (negD d a) = a&&&d:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  simp only [negD,Nat.testBit_and,Nat.testBit_xor] at *
  cases hi : d.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem negD_mask (d a:Nat) : negD d (a&&&d) = negD d a:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD,Nat.testBit_and,Nat.testBit_xor]
  cases d.testBit i <;> simp
theorem andD_mask (d a b:Nat) : andD d (a&&&d) (b&&&d) = andD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD,Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b:Nat) : orD d (a&&&d) (b&&&d) = orD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD,Nat.testBit_and,Nat.testBit_or]
  cases d.testBit i <;> simp
theorem opD_mask_self (d op a b:Nat) : opD d op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  unfold opD; split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] <;>
    cases d.testBit i <;> simp
theorem negD_const {d:Nat} (hd : d&&&mask256 = d) {a:Nat} (hc : IsConst d a) :
    IsConst d (negD d a):=by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i:=congrArg (fun v=>v.testBit i) h0
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i:=congrArg (fun v=>v.testBit i) h1
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem avail_cons {u:Bool} {d:Nat} {bank:List Nat} (z w:Nat) (h : Avail u d bank w) :
    Avail u d (z :: bank) w:=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨hu,v,hv,he⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨v,List.mem_cons_of_mem _ hv,he⟩)
  · exact Or.inr (Or.inr ⟨hu,v,List.mem_cons_of_mem _ hv,he⟩)
theorem avail_of_eq {u:Bool} {d:Nat} {bank:List Nat} {v w:Nat}
    (he : v&&&d = w&&&d) (h : Avail u d bank v) : Avail u d bank w:=by
  rcases h with (h0 | h1) | ⟨x,hx,hxe⟩ | ⟨hu,x,hx,hxe⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr (Or.inl ⟨x,hx,hxe.trans he⟩)
  · exact Or.inr (Or.inr ⟨hu,x,hx,hxe.trans (by rw [← negD_mask,he,negD_mask])⟩)
theorem avail_neg {d:Nat} (hd : d&&&mask256 = d) {bank:List Nat} {w:Nat}
    (h : Avail true d bank w) : Avail true d bank (negD d w):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨_,v,hv,he⟩
  · exact Or.inl (negD_const hd hc)
  · refine Or.inr (Or.inr ⟨rfl,v,hv,?_⟩)
    rw [negD_invol hd,he]
  · refine Or.inr (Or.inl ⟨v,hv,?_⟩)
    rw [he]; simp [negD,Nat.and_assoc,Nat.and_self]
theorem opD_const_left {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {op:Nat}
    (hop : allowedB u op = true) {a b:Nat} (hc : IsConst d a) :
    (opD d op a b&&&d = 0) ∨ (opD d op a b&&&d = d) ∨
      (opD d op a b&&&d = b&&&d) ∨ (u = true ∧ opD d op a b&&&d = negD d b):=by
  rcases allowed_cases hop with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,Nat.testBit_and,Nat.zero_testBit,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,andD,Nat.testBit_and,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; right; refine ⟨hu,?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
theorem countP_kept_ge {α : Type} (p : α → Bool) (b:Bool) (a : α) (xs:List α) :
    xs.countP p ≤ (kept b a xs).countP p:=by
  cases b
  · simp [kept]
  · simp [kept,List.countP_cons]
theorem contraction {u:Bool} {d d1 T:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD u d1 T s ws) {roots p bank}
    (hp:NatReach u d roots p bank) (hs : ∀ w ∈ ws,Avail u d bank w) :
    ∃ q next,NatReach u d roots q next ∧ Avail u d next T ∧
      q + ws.countP (isConstB d) ≤ p + s:=by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false:=by
      cases hc : isConstB d T with
      | false=>rfl
      | true=>exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p,bank,hp,hs T (by simp),by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q,next,hq,ht,hle⟩:=ih hp (fun w hw=>hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q,next,hq,ht,hle⟩
  | @two s a b r op ka kb hop _ _ _ _ ih =>
    have ha:=hs a List.mem_cons_self
    have hb:=hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1:=opD d1 op a b
    set z0:=opD d op a b
    have hz_eq : z1&&&d = z0&&&d:=by
      rw [opD_and_sub hd hsub,opD_mask_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail u d bank z1:=by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd hb)
        · dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd ha)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d bank w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0):=by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true:=(isConstB_iff _ _).2 hca
          rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1,hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b:=by simp only [isConstB,hz_eq.trans he]
            simp [ha1,hzb]
          · have hzb : isConstB d z1 = isConstB d b:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d b&&&d = negD d b:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hnb : IsConst d (negD d b):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq.symm.trans h1)))
                have h2:=negD_const hd hnb
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro hb'; have hnb:=negD_const hd hb'
                rcases hnb with h0 | h1
                · exact Or.inl (hz_eq.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq.trans (hn.trans (hnm.symm.trans h1)))
            simp [ha1,hzb]
        · have hb1 : isConstB d b = true:=(isConstB_iff _ _).2 hcb
          have hz_eq' : z1&&&d = opD d (flipOp op) b a&&&d:=by rw [hz_eq]; dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1,hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a:=by simp only [isConstB,hz_eq'.trans he]
            simp [hb1,hza]
          · have hza : isConstB d z1 = isConstB d a:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d a&&&d = negD d a:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hna : IsConst d (negD d a):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h1)))
                have h2:=negD_const hd hna
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro ha'; have hna:=negD_const hd ha'
                rcases hna with h0 | h1
                · exact Or.inl (hz_eq'.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq'.trans (hn.trans (hnm.symm.trans h1)))
            simp [hb1,hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
    · have hna : isConstB d a = false:=by
        cases h : isConstB d a with | false=>rfl | true=>exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false:=by
        cases h : isConstB d b with | false=>rfl | true=>exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach':NatReach u d roots (p + 1) (z0 :: bank):=⟨bank,a,b,op,hop,rfl,hp,ha,hb⟩
      have hz_av : Avail u d (z0 :: bank) z1:=Or.inr (Or.inl ⟨z0,List.mem_cons_self,hz_eq.symm⟩)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d (z0 :: bank) w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons,hna,hnb,Bool.false_eq_true,ite_false] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
theorem nrmD_mask (u:Bool) (d w:Nat) : nrmD u d w&&&d = nrmD u d w:=by
  unfold nrmD; split <;> simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_of_bit0_false (u:Bool) (d w:Nat) (hw : w.testBit 0 = false) :
    nrmD u d w = w&&&d:=by
  simp [nrmD,hw]
theorem nrmD_and_d {d:Nat} (hd0 : d.testBit 0 = true) (u:Bool) (w:Nat) :
    nrmD u d (w&&&d) = nrmD u d w:=by
  unfold nrmD
  rw [Nat.testBit_and,hd0,Bool.and_true,negD_mask,Nat.and_assoc,Nat.and_self]
theorem nrmD_neg {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true) (w:Nat) :
    nrmD true d (negD d w) = nrmD true d w:=by
  have hm0 : mask256.testBit 0 = true:=by decide
  unfold nrmD
  have hnb : (negD d w).testBit 0 = !w.testBit 0:=by
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,hd0,hm0,Bool.and_true,Bool.xor_true]
  rw [hnb]
  cases hw : w.testBit 0
  · simp [negD_invol hd]
  · simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_const_iff {d:Nat} (hd : d&&&mask256 = d) (u:Bool) (w:Nat) :
    (nrmD u d w ≠ 0 ∧ nrmD u d w ≠ d) ↔ ¬ IsConst d w:=by
  unfold nrmD
  have hnm : negD d w&&&d = negD d w:=by simp [negD,Nat.and_assoc,Nat.and_self]
  split
  · constructor
    · rintro ⟨h0,h1⟩ hc
      rcases negD_const hd hc with hn0 | hn1
      · exact h0 (hnm.symm.trans hn0)
      · exact h1 (hnm.symm.trans hn1)
    · intro hnc; refine ⟨fun h0=>?_,fun h1=>?_⟩
      · have:=negD_const hd (a:=negD d w) (Or.inl (hnm.trans h0))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
      · have:=negD_const hd (a:=negD d w) (Or.inr (hnm.trans h1))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
  · simp [IsConst,not_or]
theorem opD_bit {d:Nat} (hd : d&&&mask256 = d) (op a b i:Nat) (hdi : d.testBit i = true) :
    (opD d op a b).testBit i =
      if op==0 then a.testBit i&&b.testBit i
      else if op==1 then a.testBit i||b.testBit i
      else if op==2 then a.testBit i&&!(b.testBit i)
      else !(a.testBit i)&&b.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold opD; split_ifs <;>
    simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_bit {d:Nat} (hd : d&&&mask256 = d) (w i:Nat) (hdi : d.testBit i = true) :
    (nrmD true d w).testBit i = if w.testBit 0 then !(w.testBit i) else w.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold nrmD
  cases hw0 : w.testBit 0 <;>
    simp only [hw0,Bool.true_and,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,
      negD,Nat.testBit_and,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_opD {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (u:Bool) (op:Nat) (hop : allowedB u op = true) (a b:Nat) :
    ∃ op',allowedB u op' = true ∧
      nrmD u d (opD d op a b) = opD d op' (nrmD u d a) (nrmD u d b):=by
  cases u with
  | false =>
    rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨0,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,andD,Bool.false_and,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,Nat.testBit_and]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,orD,Bool.false_and,Bool.false_eq_true,ite_false]
        simp only [show (1==0) = false from rfl,show (1==1) = true from rfl,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · contradiction
    · contradiction
  | true =>
    have h4 : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by
      rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    have hbit : ∀ (e:Nat),
        (∀ i,d.testBit i = true →
          (nrmD true d (opD d op a b)).testBit i =
          (opD d e (nrmD true d a) (nrmD true d b)).testBit i) →
        nrmD true d (opD d op a b) = opD d e (nrmD true d a) (nrmD true d b):=by
      intro e h; apply Nat.eq_of_testBit_eq; intro i
      by_cases hdi : d.testBit i = true
      · exact h i hdi
      · have hf : d.testBit i = false:=Bool.eq_false_iff.2 hdi
        have h1:=congrArg (fun v=>v.testBit i) (nrmD_mask true d (opD d op a b))
        have h2:=congrArg (fun v=>v.testBit i) (opD_mask_self d e (nrmD true d a) (nrmD true d b))
        simp only [Nat.testBit_and,hf,Bool.and_false] at h1 h2; exact h1.symm.trans h2
    rcases h4 with rfl | rfl | rfl | rfl <;>
      cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
theorem avail_nrm_mem {u:Bool} {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    {b:List Nat} {w:Nat} (h : Avail u d b w) (hnc : ¬ IsConst d w) :
    nrmD u d w ∈ b.map (nrmD u d):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact absurd hc hnc
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_and_d hd0]
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_neg hd hd0]
theorem perm_erase_two {α : Type} [DecidableEq α] {rest:List α} {a' c' : α}
    (hnd : rest.Nodup) (hne : a' ≠ c') :
    rest.Perm (kept (decide (a' ∈ rest)) a' (kept (decide (c' ∈ rest)) c' ((rest.erase a').erase c'))):=by
  refine (List.perm_ext_iff_of_nodup hnd (nodup_kept _ a' _ (nodup_kept _ c' _ ((hnd.erase a').erase c')
    ((hnd.erase a').not_mem_erase)) (by
      rw [mem_kept]; rintro (⟨_,h⟩ | h)
      · exact hne h
      · exact hnd.not_mem_erase (List.mem_of_mem_erase h)))).2 ?_
  intro x
  rw [mem_kept,mem_kept,(hnd.erase a').mem_erase_iff,hnd.mem_erase_iff]
  by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;> simp_all
theorem pull_two {u:Bool} {d Y k ws} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hnd : ws.Nodup) (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD u d Y k ws)
    {b:List Nat} {a c:Nat} (op:Nat) (hop : allowedB u op = true)
    (ha : Avail u d b a) (hc : Avail u d b c)
    (hsub : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  set z:=nrmD u d (opD d op a c)
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (nrmD u d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      obtain ⟨op',hop',hez⟩:=nrmD_opD hd hd0 u op hop a c
      have ha_nc : ¬ IsConst d a:=by
        intro hca
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        rcases opD_const_left hd hop hca with e0 | e1 | ec | ⟨rfl,en⟩
        · exact hznc (Or.inl e0)
        · exact hznc (Or.inr e1)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by rcases hcc with e | e <;> [exact Or.inl (ec.trans e); exact Or.inr (ec.trans e)])
          have hz_eq : z = nrmD u d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),ec,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by
            rcases negD_const hd hcc with e | e
            · exact Or.inl (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e))
            · exact Or.inr (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e)))
          have hz_eq : z = nrmD true d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
      have hc_nc : ¬ IsConst d c:=by
        intro hcc
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        have hcm : opD d op a c = opD d (flipOp op) c a:=opD_comm d hop a c
        rcases opD_const_left hd (flipOp_allowed hop) hcc with e0 | e1 | ea | ⟨rfl,en⟩
        · exact hznc (Or.inl (hcm.symm ▸ e0))
        · exact hznc (Or.inr (hcm.symm ▸ e1))
        · have hz_eq : z = nrmD u d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),hcm,ea,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
        · have hz_eq : z = nrmD true d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),hcm,en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
      set a':=nrmD u d a
      set c':=nrmD u d c
      have ha'_mem : a' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 ha ha_nc
      have hc'_mem : c' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 hc hc_nc
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=(nrmD_const_iff hd u a).2 ha_nc
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d:=(nrmD_const_iff hd u c).2 hc_nc
      have hne_ac : a' ≠ c':=by
        intro heq
        have hz_eq : opD d op' a' a' = a' ∨ opD d op' a' a' = 0:=by
          rcases allowed_cases hop' with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,andD,Nat.testBit_and] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,orD,Nat.testBit_and,Nat.testBit_or] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
        have hez' : z = opD d op' a' a':=by
          have : z = opD d op' a' c':=hez
          rw [← heq] at this; exact this
        rcases hz_eq with e | e
        · exact hzb ((hez'.trans e).symm ▸ ha'_mem)
        · exact hzp.1 (hez'.trans e)
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (nrmD u d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have h1 : RunD u d Y k (opD d op' a' c' :: rest):=by
        rw [← hez]; exact Run.perm hp1 h
      set ka:=decide (a' ∈ rest)
      set kb:=decide (c' ∈ rest)
      set tail:=(rest.erase a').erase c'
      have htail_nd : tail.Nodup:=(hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail:=by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail:=(hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail:=by
        rw [mem_kept]; rintro (⟨_,h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) :=
        perm_erase_two hrest_nd hne_ac
      have h2:=Run.perm (hrest_perm.cons _) h1
      have hne0 : opD d op' a' c' ≠ 0:=fun h0=>hzp.1 (hez.trans h0)
      have hned : opD d op' a' c' ≠ d:=fun h1=>hzp.2 (hez.trans h1)
      have hnm : opD d op' a' c' ∉ (a' :: c' :: tail):=by
        rw [← hez,List.mem_cons,List.mem_cons]; rintro (e | e | hm)
        · exact hzb (by simpa [z,e] using ha'_mem)
        · exact hzb (by simpa [z,e] using hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD u d Y (k + 1) (a' :: c' :: tail):=Run.two op' ka kb hop' hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac,hna_tail],List.nodup_cons.2 ⟨hnc_tail,htail_nd⟩⟩
      refine ⟨k + 1,a' :: c' :: tail,le_rfl,hnd3,?_,?_,h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm,h⟩
theorem reach_to_run_aux {u:Bool} {d:Nat} {roots:List Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hr:NatReach u d roots p bank) :
    ∀ {Y k ws},ws.Nodup → (∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws,w ∈ bank.map (nrmD u d)) → RunD u d Y k ws →
      ∃ k' ws',k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws',w ∈ roots.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k,ws,by omega,hnd,hprop,hsub,hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    have hsub' : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d):=by
      intro w hw; simpa [List.map_cons] using hsub w hw
    obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_two hd hd0 hnd hprop hrun op hop ha hc hsub'
    obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
    exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
theorem reach_to_run {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : ¬ IsConst d T) (hr:NatReach u d roots p bank) (ha : Avail u d bank T) :
    ∃ s ws,s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws,w ∈ roots.map (·&&&d)) ∧ RunD u d (T&&&d) s ws:=by
  have hTmem : T&&&d ∈ bank.map (nrmD u d):=by
    have:=avail_nrm_mem hd hd0 ha hnc
    rwa [nrmD_of_bit0_false u d T hT0] at this
  have hprop : ∀ w ∈ [T&&&d],w ≠ 0 ∧ w ≠ d:=by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e=>hnc (Or.inl e),fun e=>hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T&&&d],w ∈ bank.map (nrmD u d):=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact hTmem
  obtain ⟨s,ws,hs,hnd,_,hsub',hrun⟩:=reach_to_run_aux hd hd0 hr (List.nodup_singleton _) hprop hsub Run.done
  have hrmap : roots.map (nrmD u d) = roots.map (·&&&d):=by
    apply List.map_congr_left
    intro r hr_m
    have h0:=List.all_eq_true.1 hR0 r hr_m
    simp only [Bool.not_eq_true'] at h0
    exact nrmD_of_bit0_false u d r h0
  rw [hrmap] at hsub'
  exact ⟨s,ws,by omega,hnd,hsub',hrun⟩
theorem runD_bits {u d y s ws} (hd : d&&&mask256 = d) (h : RunD u d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i = w.testBit j) : y.testBit i = y.testBit j:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hi] at this; exact this
  have hmj : mask256.testBit j = true:=by
    have:=congrArg (fun v=>v.testBit j) hd; simp [Nat.testBit_and,hj] at this; exact this
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp [opD,andD,orD,negD,ha,hb,hi,hj,hmi,hmj]
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem runD_bits_le_mono {d y s ws} (h : RunD false d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j:=by
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [opD,andD,beq_self_eq_true,ite_true,Nat.testBit_and,hi,hj,Bool.and_true]; grind
      · simp only [opD,orD,beq_self_eq_true,ite_true,ite_false,Nat.testBit_and,Nat.testBit_or,hi,hj,Bool.and_true]; grind
      · contradiction
      · contradiction
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs:List α) (acc i:Nat) :
    (xs.foldl (fun a x=>a|||g x) acc).testBit i = (acc.testBit i||xs.any (fun x=>(g x).testBit i)):=by
  induction xs generalizing acc with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def opsOf (u:Bool):List Nat:=if u then [0,1,2,3] else [0,1]
theorem mem_opsOf {u:Bool} {op:Nat} (hop : allowedB u op = true) : op ∈ opsOf u:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> decide
  · cases u <;> decide
  · decide
  · decide
def nextD (u:Bool) (dm:Nat) (slack:Nat) (ws:List Nat) (f : (Nat × Nat × Nat) → List Nat → Bool):Bool :=
  ws.any fun a =>
    let ra:=ws.erase a
    ra.any fun b =>
      a ≤ b&&(let r:=ra.erase b
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(ws.contains w) &&
            (f g (w :: r)||(slack ≥ 1&&(f g (w :: a :: r)||f g (w :: b :: r))) ||
              (slack ≥ 2&&f g (w :: a :: b :: r))))
theorem nextD_two_sorted {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  have ha:=p.mem_iff.1 List.mem_cons_self
  have pp:=(p.trans (List.perm_cons_erase ha)).cons_inv
  have hb:=pp.mem_iff.1 List.mem_cons_self
  have pr:=(pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh:=run_len h; have hl:=p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (opD dm op a b) = false:=by
    cases h : ws.contains (opD dm op a b) with
    | false=>rfl
    | true=>exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (opD dm op a b != 0) = true:=bne_iff_ne.2 h0
  have hdb : (opD dm op a b != dm) = true:=bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  apply List.any_eq_true.2 ⟨b,hb,?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab,?_⟩
  apply List.any_eq_true.2 ⟨op,mem_opsOf hop,?_⟩
  simp only [h0b,hdb,hnc,Bool.not_false,Bool.true_and]
  have ht:=hf (op,a,b) _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht,Bool.true_or,Bool.or_true,Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])
theorem nextD_two {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hop hab p h0 hd hnm h f hf
  · have he : opD dm op a b = opD dm (flipOp op) b a:=opD_comm dm hop a b
    have hnm' : opD dm (flipOp op) b a ∉ (b :: a :: rest):=by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (op:=flipOp op) (ka:=kb) (kb:=ka) (flipOp_allowed hop) hba
      ((List.Perm.swap _ _ _).trans p) (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _
theorem nextD_complete {u:Bool} {dm y t ws} (h : RunD u dm y t ws) :
    ∀ s,t = s + 1 → ∀ zs,ws.Perm zs → ∀ f : (Nat × Nat × Nat) → List Nat → Bool,
      (∀ g ys,RunD u dm y s ys → f g ys = true) →
      nextD u dm (s + 2 - zs.length) zs f = true:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro s he zs q; exact ih s he zs (p.trans q)
  | two op ka kb hop h0 hd hnm h _=>intro s he zs p f hf; cases he; exact nextD_two hop p h0 hd hnm h f hf

-- The target word has one positive and one negative occurrence for each contrast.
-- Bit zero is the common all-zero anchor. The two halves contain cell samples.
def domain (q : Nat) := 2^(2*q+1)-1
def ones (q : Nat) := 2^q-1
def targetWord (q : Nat) := ones q <<< (q+1)
def footprint (q w : Nat) := ((w >>> (q+1)) &&& ((w >>> 1) ^^^ ones q)) &&& ones q
def supportsTarget (q : Nat) (ws : List Nat) :=
  (ws.foldl (fun n w => n ||| footprint q w) 0 == ones q)

private theorem support_of_subset {q s : Nat} {ws : List Nat}
    (h : RunD false (domain q) (targetWord q) s ws)
    {pool : List Nat} (sub : ∀ w ∈ ws, w ∈ pool) : supportsTarget q pool = true := by
  simp only [supportsTarget, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or]
  by_cases hi : i < q
  · have nd : (domain q).testBit (i+1) = true := by simp [domain, Nat.testBit_two_pow_sub_one]; omega
    have pd : (domain q).testBit (q+1+i) = true := by simp [domain, Nat.testBit_two_pow_sub_one]; omega
    have ng : (targetWord q).testBit (i+1) = false := by
      simp [targetWord,Nat.testBit_shiftLeft,show ¬q+1 ≤ i+1 by omega]
    have pg : (targetWord q).testBit (q+1+i) = true := by
      simp [targetWord,ones,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,hi]
    have sep : ∃ w ∈ ws, w.testBit (q+1+i) = true ∧ w.testBit (i+1) = false := by
      by_contra! z
      have hh := runD_bits_le_mono h (q+1+i) (i+1) pd nd (by
        intro w hw
        cases hp : w.testBit (q+1+i) <;> cases hn : w.testBit (i+1) <;> simp_all)
      rw [pg,ng] at hh
      exact (by decide : ¬ (true ≤ false)) hh
    obtain ⟨w,hw,hp,hn⟩ := sep
    rw [show (ones q).testBit i = true by simpa [ones,Nat.testBit_two_pow_sub_one] using hi]
    apply List.any_eq_true.mpr
    exact ⟨w, sub w hw, by simp [footprint,ones,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one,hi,Nat.add_comm i (q+1),Nat.add_comm 1 i,hp,hn]⟩
  · rw [show (ones q).testBit i = false by simpa [ones,Nat.testBit_two_pow_sub_one] using hi]
    apply List.any_eq_false.mpr
    intro w hw
    simp [footprint,ones,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi]

def coversP (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  if !u then
    pairs.all (fun p=>ws.any (fun w=>!w.testBit p.1&&w.testBit p.2))
  else
    pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem coversP_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : coversP u pairs ws = true:=by
  cases u with
  | false =>
    simp only [coversP,Bool.not_false,ite_true,List.all_eq_true,List.any_eq_true]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have hle:=runD_bits_le_mono h v1 u1 hp.1.1.2 hp.1.1.1 (fun w hw=>by
      have hbad:=hall w hw
      cases hu : w.testBit u1 <;> cases hv : w.testBit v1 <;> simp_all)
    rw [hp.1.2,hp.2] at hle; contradiction
  | true =>
    simp only [coversP,Bool.not_true,Bool.false_eq_true,ite_false,List.all_eq_true,List.any_eq_true,bne_iff_ne]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2,hp.2] at heq; contradiction
def maskP (m:Nat):Nat:=2 ^ m - 1
def projBit (rs:List Nat) (w:Nat):Nat :=
  rs.foldr (fun r acc=>(acc <<< 1)|||(if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs:List Nat) (w:Nat) (i:Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false:=by
  induction rs generalizing i with
  | nil=>simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false:=by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1,Bool.or_false]; exact ih i
def opP (mp op:Nat) (pa pb:Nat):Nat :=
  if op==0 then pa&&&pb
  else if op==1 then pa|||pb
  else if op==2 then pa&&&(pb^^^mp)
  else (pa^^^mp)&&&pb
theorem projBit_opD {dm:Nat} (hd : dm&&&mask256 = dm) {rs:List Nat}
    (hrs : ∀ r ∈ rs,dm.testBit r = true) (op a b:Nat) :
    projBit rs (opD dm op a b) = opP (maskP rs.length) op (projBit rs a) (projBit rs b):=by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < rs.length
  · have hdr:=hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true:=by
      have:=congrArg (fun v=>v.testBit rs[i]) hd; simp [Nat.testBit_and,hdr] at this; exact this
    unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_true,andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_true,hdr,hmr,Bool.and_true,Bool.xor_true] <;>
      (cases a.testBit rs[i] <;> cases b.testBit rs[i] <;> rfl)
  · unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_false,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_false,Bool.false_and,Bool.and_false,Bool.false_or,Bool.xor_false]
def colB (mp:Nat) (oriented:Bool) (p:Nat × Nat):Nat :=
  if oriented then (p.1^^^mp)&&&p.2 else p.1^^^p.2
def coversD (u:Bool) (mp:Nat) (dws:List (Nat × Nat × Nat)):Bool :=
  dws.foldl (fun acc d=>acc|||colB mp (!u) d.2) 0==mp
theorem coversD_eq (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat) :
    coversD u (maskP pairs.length) (ws.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) =
      coversP u pairs ws:=by
  set r1s:=pairs.map Prod.fst
  set r2s:=pairs.map Prod.snd
  set mp:=maskP pairs.length
  have hr1 : r1s.length = pairs.length:=List.length_map _
  have hr2 : r2s.length = pairs.length:=List.length_map _
  unfold coversD coversP
  cases u with
  | false =>
    simp only [Bool.not_false,colB,ite_true]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
        Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
            Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true,r1s,r2s,List.getElem_map]
          exact hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Nat.testBit_two_pow_sub_one,decide_false,Bool.xor_false,Bool.and_false,not_false_eq_true,Bool.false_eq_true]
  | true =>
    simp only [Bool.not_true,colB,Bool.false_eq_true,ite_false]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s,bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,r1s,r2s,List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Bool.xor_false,Bool.false_eq_true,not_false_eq_true]
theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs:List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x==f a) = false:=beq_false_of_ne (fun e=>h (hinj e))
      have hx : (x==a) = false:=beq_false_of_ne h
      simp [hf,hx,ih]
def nextD_decor (u:Bool) (dm mp:Nat) (slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  dws.any fun da =>
    let a:=da.1
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b&&(let r:=ra.erase db
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
            let dw:=(w,opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
            (f g (dw :: r)||(slack ≥ 1&&(f g (dw :: da :: r)||f g (dw :: db :: r))) ||
              (slack ≥ 2&&f g (dw :: da :: db :: r))))
theorem nextD_decor_gen (u:Bool) (dm mp:Nat) (dec:Nat → Nat × Nat × Nat)
    (hfst : ∀ w,(dec w).1 = w)
    (hop : ∀ op a b,(opD dm op a b,opP mp op (dec a).2.1 (dec b).2.1,opP mp op (dec a).2.2 (dec b).2.2) = dec (opD dm op a b))
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_decor u dm mp slack (ws.map dec) g = nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  have hinj : Function.Injective dec:=fun x y h=>by rw [← hfst x,← hfst y,h]
  have herase : ∀ (l:List Nat) x,(l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x=>erase_map_inj dec hinj l x
  have hcont : ∀ (l:List Nat) w,(l.map dec).any (fun x=>x.1==w) = l.contains w:=by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map,Function.comp_def,hfst,herase,hcont,hop,List.map_cons]
theorem nextD_decor_eq (u:Bool) {dm:Nat} (hd : dm&&&mask256 = dm)
    (pairs:List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true)
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    let dec:=fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w)
    nextD_decor u dm (maskP pairs.length) slack (ws.map dec) g =
      nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro op a b
    simp only [dec,projBit_opD hd hr1,projBit_opD hd hr2,List.length_map]
def addC (x:Nat) (c:Nat × Nat × Nat):Nat × Nat × Nat :=
  (c.1|||x,c.2.1|||(c.1&&&x),c.2.2|||(c.2.1&&&x))
def cov3 (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)):Nat × Nat × Nat :=
  dws.foldl (fun c dw=>addC (colB mp d dw.2) c) (0,0,0)
def takeOne (c:Nat × Nat × Nat) (x:Nat):Nat:=(c.1^^^x)|||c.2.1
def takeTwo (c:Nat × Nat × Nat) (x y:Nat):Nat :=
  (c.1^^^(x|||y))|||(c.2.1&&&(x^^^y))|||c.2.2
theorem cov3_bit (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)) (i:Nat) :
    let k:=dws.countP (fun dw=>(colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k):=by
  have hgen : ∀ (xs:List (Nat × Nat × Nat)) (c:Nat × Nat × Nat) (k0:Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k:=k0 + xs.countP (fun dw=>(colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k):=by
    intro xs
    induction xs with
    | nil=>intro c k0 ⟨h1,h2,h3⟩; simp [h1,h2,h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1,h2,h3⟩
      simp only [List.foldl_cons,List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)):=by
        simp only [addC,Nat.testBit_or,Nat.testBit_and,h1,h2,h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb,Nat.le_add_left]
      have ih':=ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb,↓reduceIte,Bool.false_eq_true,Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc,Nat.add_comm 1] using ih'
  simpa only [cov3,Nat.zero_testBit,Nat.zero_add] using hgen dws (0,0,0) 0 (by simp)
theorem cov3_perm (mp:Nat) (d:Bool) {xs ys:List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys:=by
  have heq : ∀ i,(cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i:=by
    intro i
    obtain ⟨a1,a2,a3⟩:=cov3_bit mp d xs i
    obtain ⟨b1,b2,b3⟩:=cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm,a2.trans b2.symm,a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i=>(heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.2)
theorem takeOne_eq (mp:Nat) (d:Bool) (a:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,_⟩:=cov3_bit mp d (a :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeOne,Nat.testBit_or,Nat.testBit_xor,h1,h2,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,decide_true,Bool.xor_false,Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 1 ≤ k + 3 by omega,
      decide_true,Bool.xor_true,Bool.or_true,Bool.or_false]
theorem takeTwo_eq (mp:Nat) (d:Bool) (a b:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,h3⟩:=cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeTwo,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h1,h2,h3,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha,hb,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega,show 2 ≤ k + 3 + 1 + 1 by omega,show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true,Bool.xor_true,Bool.xor_false,Bool.or_true,Bool.or_false,Bool.and_true,Bool.and_false])
theorem cov3_coversD (u:Bool) (mp:Nat) (dw:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2==mp) = coversD u mp (dw :: rest):=by
  have e : ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2) =
      (dw :: rest).foldl (fun acc x=>acc|||colB mp (!u) x.2) 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1,_,_⟩:=cov3_bit mp (!u) rest i
    rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,Nat.testBit_or,h1,List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw=>(colB mp (!u) dw.2).testBit i)) =
        rest.any (fun x=>(colB mp (!u) x.2).testBit i):=by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Nat.succ_le_iff,List.countP_pos_iff,List.any_eq_true]
    rw [hp,Bool.or_comm]
  unfold coversD; exact congrArg (·==mp) e
def nextD_cov (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  let ori:=!u
  let cov:=cov3 mp ori dws
  dws.any fun da =>
    let a:=da.1
    let ca:=colB mp ori da.2
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b &&
        (let cb:=colB mp ori db.2
         let base0:=takeTwo cov ca cb
         let base1a:=takeOne cov cb
         let base1b:=takeOne cov ca
         let r:=ra.erase db
         (opsOf u).any fun op =>
           let pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
           let cz:=colB mp ori pz
           let ok0:=(base0|||cz)==mp
           let ok1a:=slack ≥ 1&&((base1a|||cz)==mp)
           let ok1b:=slack ≥ 1&&((base1b|||cz)==mp)
           let ok2:=slack ≥ 2&&((cov.1|||cz)==mp)
           (ok0||ok1a||ok1b||ok2) &&
           (let w:=opD dm op a b
            let g:=(op,a,b)
            w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
              let dw:=(w,pz)
              ((ok0&&f g (dw :: r))||(ok1a&&f g (dw :: da :: r)) ||
               (ok1b&&f g (dw :: db :: r))||(ok2&&f g (dw :: da :: db :: r)))))
theorem nextD_cov_eq (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_cov u dm mp slack dws g =
      nextD_decor u dm mp slack dws (fun opab dzs=>coversD u mp dzs&&g opab dzs):=by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨da,hda,db,hdb,hab,op,hop,_,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with ((⟨hu0,hf0⟩ | ⟨⟨hsl1,hu1a⟩,hf1a⟩) | ⟨⟨hsl1,hu1b⟩,hf1b⟩) | ⟨⟨hsl2,hu2⟩,hf2⟩
    · left; left; exact ⟨hcov0 ▸ hu0,hf0⟩
    · left; right; exact ⟨hsl1,Or.inl ⟨hcov1a ▸ hu1a,hf1a⟩⟩
    · left; right; exact ⟨hsl1,Or.inr ⟨hcov1b ▸ hu1b,hf1b⟩⟩
    · right; exact ⟨hsl2,hcov2 ▸ hu2,hf2⟩
  · rintro ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with (⟨hc0,hg0⟩ | ⟨hsl1,⟨hc1a,hg1a⟩ | ⟨hc1b,hg1b⟩⟩) | ⟨hsl2,hc2',hg2⟩
    · have u0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov0.symm ▸ hc0
      exact ⟨Or.inl (Or.inl (Or.inl u0)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inl ⟨u0,hg0⟩))⟩
    · have u1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov1a.symm ▸ hc1a
      exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1,u1a⟩)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inr ⟨⟨hsl1,u1a⟩,hg1a⟩))⟩
    · have u1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) = true:=hcov1b.symm ▸ hc1b
      exact ⟨Or.inl (Or.inr ⟨hsl1,u1b⟩),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inr ⟨⟨hsl1,u1b⟩,hg1b⟩)⟩
    · have u2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) = true:=hcov2.symm ▸ hc2'
      exact ⟨Or.inr ⟨hsl2,u2⟩,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inr ⟨⟨hsl2,u2⟩,hg2⟩⟩
def span (f:Nat → Bool):Nat → Nat → Bool
  | 0,_=>true
  | n + 1,i=>f i&&span f n (i + 1)
theorem span_ok {f n o} (h : span f n o = true) : ∀ i,o ≤ i → i < o + n → f i = true:=by
  induction n generalizing o with
  | zero=>omega
  | succ n ih =>
    simp only [span,Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
theorem range_split {P:Nat → Prop} {lo mid hi:Nat}
    (h1 : ∀ i,lo ≤ i → i < mid → P i) (h2 : ∀ i,mid ≤ i → i < hi → P i) :
    ∀ i,lo ≤ i → i < hi → P i:=fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
-- Check separation before constructing the next list of live wires.
private def probes (q : Nat) : List (Nat × Nat) :=
  (List.range q).map fun i => (i+1,q+1+i)

private def project (pairs : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w)

private def splitWord (q w : Nat) : Nat × Nat × Nat :=
  (w,(w >>> 1) &&& ones q,(w >>> (q+1)) &&& ones q)

private theorem project_probes (q w : Nat) : project (probes q) w = splitWord q w := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    by_cases h : i < q <;>
    simp [project,splitWord,probes,projBit_testBit,ones,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,h,Nat.add_comm]

private def packedSearch (d T mp : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0,ws => ws.map Prod.fst == [T]
  | s+1,ws => decide (ws.length ≤ s+2) &&
      nextD_cov false d mp (s+2-ws.length) ws (fun _ ys => packedSearch d T mp s ys)

private theorem packedSearch_yes {d T s : Nat} (pairs : List (Nat × Nat))
    (hd : d &&& mask256 = d) (ht : T &&& d = T)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !T.testBit p.1 && T.testBit p.2) = true)
    {ws : List Nat} (run : RunD false d T s ws) :
    packedSearch d T (maskP pairs.length) s (ws.map (project pairs)) = true := by
  have p1 : ∀ i ∈ pairs.map Prod.fst, d.testBit i = true := by
    intro i hi
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hi
    have good := List.all_eq_true.mp hp p hm
    simp only [Bool.and_eq_true] at good
    exact good.1.1.1
  have p2 : ∀ i ∈ pairs.map Prod.snd, d.testBit i = true := by
    intro i hi
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hi
    have good := List.all_eq_true.mp hp p hm
    simp only [Bool.and_eq_true] at good
    exact good.1.1.2
  induction s generalizing ws with
  | zero => simp [packedSearch,zero_done run rfl,project]
  | succ s ih =>
    simp only [packedSearch,List.length_map,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by have := run_len run; omega,?_⟩
    unfold project
    rw [nextD_cov_eq, nextD_decor_eq false hd pairs p1 p2]
    apply nextD_complete run s rfl ws (.refl _)
    intro g ys h
    rw [Bool.and_eq_true]
    refine ⟨?_,ih h⟩
    rw [coversD_eq]
    apply coversP_ok (T:=T) hd pairs <;> simpa only [ht]

private def essentialCheck (q k : Nat) (xs : List Nat) : Bool :=
  decide xs.Nodup && xs.all (fun x => !supportsTarget q (xs.erase x)) &&
    (List.range (k+1)).all fun s => decide (s+1 < xs.length) ||
      !(packedSearch (domain q) (targetWord q) (ones q) s (xs.map (splitWord q)))

private theorem essential_sound {q k s : Nat} {xs ws : List Nat}
    (hd : domain q &&& mask256 = domain q)
    (ok : essentialCheck q k xs = true)
    (run : RunD false (domain q) (targetWord q) s ws)
    (nd : ws.Nodup) (sub : ∀ w ∈ ws, w ∈ xs) (bound : s ≤ k) : False := by
  simp only [essentialCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq : ws.Perm xs := by
    apply (List.perm_ext_iff_of_nodup nd ok.1.1).2
    intro x
    refine ⟨sub x,?_⟩
    intro hx
    by_contra h
    have sup := support_of_subset run (pool:=xs.erase x) (by
      intro w hw
      exact (List.mem_erase_of_ne (show w ≠ x from fun he => h (he ▸ hw))).mpr (sub w hw))
    have fail := List.all_eq_true.mp ok.1.2 x hx
    simp [sup] at fail
  have h := Run.perm eq run
  have ht : targetWord q &&& domain q = targetWord q := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 2*q+1
    · simp [domain,Nat.testBit_two_pow_sub_one,hi]
    · have lb : q+1 ≤ i := by omega
      have outside : ¬ i-(q+1) < q := by omega
      simp [targetWord,ones,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,lb,outside]
  have hp : (probes q).all (fun p => (domain q).testBit p.1 && (domain q).testBit p.2 &&
      !(targetWord q).testBit p.1 && (targetWord q).testBit p.2) = true := by
    apply List.all_eq_true.mpr
    intro p hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have lt := List.mem_range.mp hi
    have lo : ¬ q+1 ≤ i+1 := by omega
    simp [domain,targetWord,ones,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,lo,lt] <;> omega
  have yes := packedSearch_yes (probes q) hd ht hp h
  have de : project (probes q) = splitWord q := funext (project_probes q)
  rw [de] at yes
  have length_probes : (probes q).length = q := by simp [probes]
  rw [length_probes] at yes
  change packedSearch (domain q) (targetWord q) (ones q) s (List.map (splitWord q) xs) = true at yes
  have fail := List.all_eq_true.mp ok.2 s (List.mem_range.mpr (by omega))
  have len := run_len h
  simp [show ¬ s+1 < xs.length by omega,yes] at fail

def Fits (cells : List Cell) (d : Nat) (t : Tab) (w : Nat) : Prop :=
  w &&& d = w ∧ w.testBit 0 = false ∧
    ∀ i : Fin cells.length, w.testBit (i.val+1) = true ↔ cells[i] ∈ t

private lemma fits_gate (q : Nat) {cells : List Cell} (hc : cells.length = 2*q)
    (g : G) {a b : Nat} (ha : Fits cells (domain q) g.1 a) (hb : Fits cells (domain q) g.2.1 b) :
    Fits cells (domain q) (value g) (opD (domain q) (if g.2.2 then 0 else 1) a b) := by
  obtain ⟨hm,ha0,ha⟩ := ha
  obtain ⟨hn,hb0,hb⟩ := hb
  rcases g with ⟨x,y,op⟩
  cases op <;> simp only [Fits,opD,andD,orD,value,ite_true,ite_false,decide_true,
    Bool.false_eq_true,Bool.true_eq_false,reduceCtorEq,beq_iff_eq,Nat.and_assoc,Nat.and_self]
  all_goals
    refine ⟨?_,?_,?_⟩
    · simp [Nat.and_assoc,Nat.and_self]
    · simp only [Nat.testBit_and,Nat.testBit_or,ha0,hb0,Bool.false_or,Bool.false_and]
    · intro i
      have hd : (domain q).testBit (i.val+1) = true := by
        simp [domain,Nat.testBit_two_pow_sub_one]; omega
      simp [Nat.testBit_and,Nat.testBit_or,hd,ha i,hb i]

private lemma simulate (q : Nat) {cells : List Cell} (hc : cells.length = 2*q)
    (roots : List Nat) (gs : List G) (A : Set Tab) (p : Nat) (bank : List Nat)
    (reach : NatReach false (domain q) roots p bank)
    (av : ∀ u ∈ A, ∃ w ∈ bank, Fits cells (domain q) u w) :
    ∃ p' bank', p' ≤ p+gs.length ∧ NatReach false (domain q) roots p' bank' ∧
      ∀ u ∈ gs.foldl step A, ∃ w ∈ bank', Fits cells (domain q) u w := by
  classical
  induction gs generalizing A p bank with
  | nil => exact ⟨p,bank,by simp,reach,av⟩
  | cons g gs ih =>
    by_cases hg : g.1 ∈ A ∧ g.2.1 ∈ A
    · obtain ⟨a,ha,fa⟩ := av _ hg.1
      obtain ⟨b,hb,fb⟩ := av _ hg.2
      let o : Nat := if g.2.2 then 0 else 1
      let v := opD (domain q) o a b
      have newReach : NatReach false (domain q) roots (p+1) (v::bank) :=
        ⟨bank,a,b,o,by cases h : g.2.2 <;> simp [o,h,allowedB],rfl,reach,
         Or.inr (Or.inl ⟨a,ha,rfl⟩),Or.inr (Or.inl ⟨b,hb,rfl⟩)⟩
      have next : ∀ u ∈ step A g, ∃ w ∈ v::bank, Fits cells (domain q) u w := by
        intro u hu
        rcases hu with h | ⟨_,_,rfl⟩
        · obtain ⟨w,hw,fw⟩ := av _ h
          exact ⟨w,List.mem_cons_of_mem _ hw,fw⟩
        · exact ⟨v,List.mem_cons_self, fits_gate q hc g fa fb⟩
      obtain ⟨p',b',sz,r,f⟩ := ih _ _ _ newReach next
      exact ⟨p',b',by simp only [List.length_cons]; omega,r,f⟩
    · have next : ∀ u ∈ step A g, ∃ w ∈ bank, Fits cells (domain q) u w := by
        intro u hu
        rcases hu with h | ⟨a,b,_⟩
        · exact av _ h
        · exact (hg ⟨a,b⟩).elim
      obtain ⟨p',b',sz,r,f⟩ := ih _ _ _ reach next
      exact ⟨p',b',by simp only [List.length_cons]; omega,r,f⟩

private lemma fits_unique {q : Nat} {cells : List Cell} (hc : cells.length = 2*q)
    {t : Tab} {a b : Nat} (fa : Fits cells (domain q) t a) (fb : Fits cells (domain q) t b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => rw [fa.2.1, fb.2.1]
  | succ i =>
    by_cases hi : i < cells.length
    · exact Bool.eq_iff_iff.mpr ((fa.2.2 ⟨i,hi⟩).trans (fb.2.2 ⟨i,hi⟩).symm)
    · have hd : (domain q).testBit (i+1) = false := by simp [domain,Nat.testBit_two_pow_sub_one]; omega
      have ha := congrArg (fun w : Nat => w.testBit (i+1)) fa.1
      have hb := congrArg (fun w : Nat => w.testBit (i+1)) fb.1
      simp only [Nat.testBit_and,hd,Bool.and_false] at ha hb
      exact ha.symm.trans hb

private lemma denyBank {q k : Nat} {cs : List Cell} (hlen : cs.length = 2*q)
    {roots : List Nat} {t : Tab} {P : Finset Tab} {gs : List G}
    (ft : Fits cs (domain q) t (targetWord q))
    (hd : domain q &&& mask256 = domain q) (hd0 : (domain q).testBit 0 = true)
    (hnc : ¬ IsConst (domain q) (targetWord q))
    (hz : roots.all (fun w => !w.testBit 0) = true)
    (avail : ∀ a ∈ P, ∃ w ∈ roots, Fits cs (domain q) a w)
    (ok : essentialCheck q k (roots.map (· &&& domain q)) = true)
    (hm : t ∈ gs.foldl step (↑P)) (hk : gs.length ≤ k) : False := by
  obtain ⟨p,b,hs,hr,ha⟩ := simulate q hlen roots gs (↑P) 0 roots rfl avail
  obtain ⟨w,hw,fw⟩ := ha _ hm
  obtain rfl := fits_unique hlen ft fw
  have hav : Avail false (domain q) b (targetWord q) := Or.inr (Or.inl ⟨_,hw,rfl⟩)
  obtain ⟨s,ws,hl,nd,sub,h⟩ := reach_to_run hd hd0 ft.2.1 hz hnc hr hav
  rw [ft.1] at h
  exact essential_sound hd ok h nd sub (by omega)

-- A preimage preserves unions and intersections. Replaying a backwards
-- derivation therefore needs only coverage of the pulled-back starting wires.
private theorem pull_route (phi : Cell → Cell) {T : Tab} {k : Nat} {P : Finset Tab}
    (rt : Route T k P) (A : Set Tab) (initial : ∀ u ∈ P, phi ⁻¹' u ∈ A) :
    ∃ gs : List G, gs.length ≤ k ∧ phi ⁻¹' T ∈ gs.foldl step A := by
  classical
  induction rt generalizing A with
  | goal => exact ⟨[],by simp,initial _ (by simp)⟩
  | skip rt ih =>
    obtain ⟨gs,l,h⟩ := ih A initial
    exact ⟨gs,by omega,h⟩
  | gate g use fresh rt ih =>
    let h : G := (phi ⁻¹' g.1,phi ⁻¹' g.2.1,g.2.2)
    have eg : value h = phi ⁻¹' value g := by
      cases e : g.2.2 <;> simp [h,value,e]
    have ga := initial g.1 (Finset.mem_insert_self ..)
    have gb := initial g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    obtain ⟨gs,len,out⟩ := ih (step A h) (by
      intro u hu
      by_cases same : u = value g
      · exact Or.inr ⟨ga,gb,by rw [same,eg]⟩
      · exact Or.inl (initial u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨same,hu⟩)))))
    exact ⟨h::gs,by simp only [List.length_cons];omega,out⟩

abbrev WireLabel := Bool × M
def rootLabels (r c : List M) : List WireLabel := r.map (false,·) ++ c.map (true,·)
def labelSet (t : WireLabel) := den t.1 t.2
noncomputable def sourceSet (l : List WireLabel) : Finset Tab := (l.map labelSet).toFinset
def labelWire (rw cw : M → Nat) (t : WireLabel) := if t.1 then cw t.2 else rw t.2

private theorem deny_relabel {n q symCount repCount : Nat} [NeZero symCount] [NeZero repCount]
    (coord : Fin symCount → Cell → Cell) (act : Fin symCount → WireLabel → WireLabel)
    (invar : ∀ s, coord s ⁻¹' decode n = decode n)
    (source : ∀ s t, coord s ⁻¹' labelSet t = labelSet (act s t))
    (rep : Fin repCount → List WireLabel) (rw cw : M → Nat)
    (cells : List Cell) (hlen : cells.length = 2*q)
    (rfit : ∀ m, Fits cells (domain q) (den false m) (rw m))
    (cfit : ∀ m, Fits cells (domain q) (den true m) (cw m))
    (ft : Fits cells (domain q) (decode n) (targetWord q))
    (hd : domain q &&& mask256 = domain q) (hd0 : (domain q).testBit 0 = true)
    (nc : ¬IsConst (domain q) (targetWord q))
    (approved : ∀ j, essentialCheck q 8 (((rep j).map (labelWire rw cw)).map (· &&& domain q)) = true)
    {r c : List M} {P : Finset Tab} (rt : Route (decode n) 8 P) (cov : covers P r.toFinset c.toFinset)
    (s : Fin symCount) (j : Fin repCount)
    (mapped : (rootLabels r c).all (fun t => (rep j).contains (act s t)) = true) : False := by
  classical
  let xs := rep j
  have av : ∀ t ∈ rootLabels r c, act s t ∈ xs :=
    fun t ht => List.contains_iff_mem.mp (List.all_eq_true.mp mapped t ht)
  obtain ⟨gs,hk,hh⟩ := pull_route (coord s) rt (↑(sourceSet xs)) (by
    intro u hu
    obtain ⟨t,ht,rfl⟩ : ∃ t ∈ rootLabels r c, labelSet t = u := by
      rcases cov u hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · exact ⟨(false,m),List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_toFinset.mp hm,rfl⟩),rfl⟩
      · exact ⟨(true,m),List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_toFinset.mp hm,rfl⟩),rfl⟩
    rw [source]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,av t ht,rfl⟩))
  rw [invar] at hh
  have fit (t : WireLabel) : Fits cells (domain q) (labelSet t) (labelWire rw cw t) := by
    obtain ⟨b,m⟩ := t
    cases b <;> first | exact rfit m | exact cfit m
  have bit0 : (xs.map (labelWire rw cw)).all (fun w => !w.testBit 0) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hw
    simp [(fit t).2.1]
  apply denyBank hlen ft hd hd0 nc bit0 _ (approved j) hh hk
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  exact ⟨_,List.mem_map.mpr ⟨_,ht,rfl⟩,fit t⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def sampleCells : List Cell := [(1,4),(2,0),(0,2),(3,3),(4,2),(1,3),(0,2),(0,3),(4,2),(0,4),(3,0),(2,0),(1,3),(3,3),(2,4),(1,3),(1,4),(4,0),(4,2),(0,2),(1,1),(3,0),(4,2),(2,4),(3,0),(1,4),(0,3),(1,1),(0,2),(2,4),(3,3),(1,4),(1,1),(4,0),(0,2),(0,4),(1,3),(2,0),(4,0),(1,1),(4,0),(1,1),(2,4),(2,0),(0,4),(0,3),(3,3),(0,4),(2,4),(4,0),(4,2),(3,3),(0,3),(3,0),(1,1),(2,0),(4,2),(3,0),(0,2),(1,1),(0,3),(0,4),(2,4),(4,2),(1,3),(3,3),(1,3),(0,4),(2,4),(3,0),(4,0),(0,4),(3,0),(1,4),(3,3),(1,1),(1,4),(0,2),(4,2),(3,0),(3,3),(1,1),(1,3),(3,0),(0,3),(0,4),(0,2),(1,3),(1,4),(2,0),(4,0),(4,2),(1,4),(1,1),(0,2),(0,3),(4,0),(3,3),(4,2),(2,0),(0,4),(0,2),(4,0),(1,1),(2,0),(1,3),(1,4),(0,3),(3,0),(0,2),(2,0),(4,0),(4,2),(1,4),(0,3),(2,4),(1,1),(0,3),(1,4),(2,4),(3,0),(2,0),(3,3),(0,3),(0,4),(4,2),(0,2),(4,4),(2,1),(3,2),(4,3),(2,2),(1,0),(0,1),(2,3),(4,1),(0,0),(1,0),(2,3),(4,3),(3,1),(2,1),(1,2),(3,4),(4,4),(4,3),(2,2),(0,1),(3,1),(1,2),(2,3),(0,0),(1,0),(0,1),(4,1),(1,2),(4,4),(2,3),(1,2),(1,0),(4,1),(0,0),(4,4),(2,3),(2,2),(1,0),(1,2),(4,3),(3,1),(3,4),(1,0),(0,1),(4,3),(3,2),(3,4),(2,2),(0,0),(4,4),(3,4),(0,0),(3,2),(2,1),(0,0),(3,2),(3,4),(4,4),(2,3),(2,1),(4,3),(3,1),(3,4),(2,2),(1,0),(4,1),(1,2),(0,0),(2,2),(2,3),(3,1),(4,1),(3,2),(1,2),(4,4),(0,1),(3,4),(1,0),(4,3),(0,0),(3,2),(3,1),(1,2),(4,4),(2,1),(4,1),(0,0),(2,2),(4,4),(3,2),(3,1),(4,1),(3,4),(1,0),(3,2),(0,1),(2,1),(0,0),(3,2),(2,3),(4,3),(3,4),(2,2),(0,1),(2,1),(4,3),(3,4),(2,1),(3,1),(3,4),(2,2),(2,1),(3,1),(2,2),(3,2),(4,3),(4,1),(0,0),(0,1),(2,3),(4,1),(4,4),(1,0),(3,2),(2,3),(2,1)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def rw (m : M) : Nat := (#[0x0,0xc00105008110100092100405100240b048506180e041106821601828100588,0x80000004008440a000008c19240842000a40d00630c340a1080052314232042,0x8c001054089541a009218c597508660b0ec5d61e3ec751a78a1653b3c3325ca,0x6105929201200061184100304088489205108210040000208102184041009004,0x61c5939701a1107118d3103445984ad2b558d27184e04130e92378586910958c,0x690592924128446b184108f1d2c8ccb205b48f10670c342a91821d635523b046,0x69c5939741a9547b18d318f5d7d8cef2b5fcdf71e7ec753af9a37d7b7d33b5ce,0x100a6848ac062280c328c600002120040a00200400130a440450800082404810,0x10ca694dac873290c3bad60405312244ba48706580f34b546c71e018aa504d98,0x180a6848ec0e668ac328cec19261a4240aa42d04631f3e4e14d0852396636852,0x18ca694dec8f769ac3badec59771a664baec7d65e3ff7f5e7cf1e53bbe736dda,0x710ffadaad2622e1db69c63040a968960f10a21404130a6485529840c340d814,0x71cffbdfada732f1dbfbd63445b96ad6bf58f27584f34b74ed73f858eb50dd9c,0x790ffadaed2e66ebdb69cef1d2e9ecb60fb4af14671f3e6e95d29d63d763f856,0x79cffbdfedaf76fbdbfbdef5d7f9eef6bffcff75e7ff7f7efdf3fd7bff73fdde,0x6300420125089042404210a280611094003008a18008081020c0284008c0220,0x6f0052512d199142496310e2d161349f04b50eb98e0c1916a2d629c289c07a8,0xe3004205258cd0e240429cbba46952940a70d8a7b0cb48b128c07a714af2262,0xef0052552d9dd1e249639cfbf569769f0ef5debfbecf59b7aad67bf3cbf27ea,0x673596b2137089653c45213a688e599b4513829a1c0080a1830e1ac4418c9224,0x67f597b713f199753cd7313e6d9e5bdbf55bd2fb9ce0c1b1eb2f7adc699c97ac,0x6f3596b25378cd6f3c4529fbfaceddbb45b78f9a7f0cb4ab938e1fe755afb266,0x6ff597b753f9dd7f3cd739ffffdedffbf5ffdffbffecf5bbfbaf7fff7dbfb7ee,0x163a6c68be56ab84e72ce70a2827310d4a03208e18138ac5065c828482cc4a30,0x16fa6d6dbed7bb94e7bef70e2d37334dfa4b70ef98f3cbd56e7de29caadc4fb8,0x1e3a6c68fe5eef8ee72cefcbba67b52d4aa72d8e7b1fbecf16dc87a796ef6a72,0x1efa6d6dfedfff9ee7beffcfbf77b76dfaef7deffbffffdf7efde7bfbeff6ffa,0x773ffefabf76abe5ff6de73a68af799f4f13a29e1c138ae5875e9ac4c3ccda34,0x77ffffffbff7bbf5fffff73e6dbf7bdfff5bf2ff9cf3cbf5ef7ffadcebdcdfbc,0x7f3ffefaff7eefefff6deffbfaeffdbf4fb7af9e7f1fbeef97de9fe7d7effa76,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe] : Array Nat)[m.val]!
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def cw (m : M) : Nat := (#[0x0,0x84000044081401200920845030006200601a2920c1102c0054412c402441804,0x42a3330318641184504012020c30614200200100400410001080050210200000,0x4ae3330758e5519650d21a470f3067620621a3924c1512c015c417c612641804,0x100c8088850a0629012140a090488014c00240489080c0010a080008209802a8,0x184c808cc58b463b01b348e593488634c603e2da9c91c2c10f4c12cc22dc1aac,0x52afb38b9d6e17ad516152a29c78e156c0224148d084d0011a88050a30b802a8,0x5aefb38fddef57bf51f35ae79f78e776c623e3dadc95d2c11fcc17ce32fc1aac,0x2110043000008040280021104084188818481405012a080e2030c02088016150,0x295004344081c0522892295543841ea81e49b6970d3b0ace2574d2e48a457954,0x63b33733186491c4784033124cb479ca18681505412e180e30b0c52298216150,0x6bf3373758e5d1d678d23b574fb47fea1e69b7974d3f1ace35f4d7e69a657954,0x311c84b8850a8669292161b0d0cc989cd84a544d91aac80f2a38c028a89963f8,0x395c84bcc58bc67b29b369f5d3cc9ebcde4bf6df9dbbcacf2f7cd2ecaadd7bfc,0x73bfb7bb9d6e97ed796173b2dcfcf9ded86a554dd1aed80f3ab8c52ab8b963f8,0x7bffb7bfddefd7ff79f37bf7dffcfffede6bf7dfddbfdacf3ffcd7eebafd7bfc,0x400484022102800860c8408200300012194082022402530c003281145028402,0xc40484462916812869e8c4d230306212795aab22e5127f0c5473ad547469c06,0x46a37b433a743984d64c960a2c33614321b4092062443530d0832d1355228402,0x4ee37b477af57996d6de9e4f2f33676327b5abb26e5537f0d5c73fd757669c06,0x140cc8c8a71a2e29872dc4a8b04b8015e1964868b2c0e531ca0b2819659a86aa,0x1c4cc8cce79b6e3b87bfccedb34b8635e797eafabed1e7f1cf4f3add67de9eae,0x56affbcbbf7e3fadd76dd6aabc7be157e1b64968f2c4f531da8b2d1b75ba86aa,0x5eeffbcfffff7fbfd7ffdeefbf7be777e7b7ebfafed5f7f1dfcf3fdf77fe9eae,0x25104c702210a840ae0ca5186087188939dc1c25236a2d3ee033e831cd03e552,0x2d504c746291e852ae9ead5d63871ea93fddbeb72f7b2ffee577faf5cf47fd56,0x67b37f733a74b9c4fe4cb71a6cb779cb39fc1d25636e3d3ef0b3ed33dd23e552,0x6ff37f777af5f9d6fedebf5f6fb77feb3ffdbfb76f7f3ffef5f7fff7df67fd56,0x351cccf8a71aae69af2de5b8f0cf989df9de5c6db3eaed3fea3be839ed9be7fa,0x3d5cccfce79bee7bafbfedfdf3cf9ebdffdffeffbffbefffef7ffafdefdffffe,0x77bffffbbf7ebfedff6df7bafcfff9dff9fe5d6df3eefd3ffabbed3bfdbbe7fa,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe] : Array Nat)[m.val]!
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sampleLen : sampleCells.length = 2*127 := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fitR : ∀ m, Fits sampleCells (domain 127) (den false m) (rw m) := by
  unfold Fits den
  simp only [Set.mem_setOf_eq]
  decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fitC : ∀ m, Fits sampleCells (domain 127) (den true m) (cw m) := by
  unfold Fits den
  simp only [Set.mem_setOf_eq]
  decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fitT : Fits sampleCells (domain 127) (decode 27998371) (targetWord 127) := by
  unfold Fits decode
  simp only [Set.mem_setOf_eq]
  decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def turns : Array Bool := #[false,false]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perR : Array (Array (Fin 5)) := #[#[0,1,2,3,4],#[0,1,3,2,4]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perRM : Array (Array M) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],#[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perC : Array (Array (Fin 5)) := #[#[0,1,2,3,4],#[0,1,2,4,3]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perCM : Array (Array M) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],#[0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def pointMove (s : Fin 2) (p : Cell) : Cell :=
  let t := turns[s.val]!
  ((perR[s.val]!)[(if t then p.2 else p.1).val]!,(perC[s.val]!)[(if t then p.1 else p.2).val]!)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def labelMove (s : Fin 2) (t : WireLabel) : WireLabel :=
  ((if turns[s.val]! then !t.1 else t.1),
    if t.1 then (perCM[s.val]!)[t.2.val]! else (perRM[s.val]!)[t.2.val]!)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def labelBit (t : WireLabel) (p : Cell) := bit t.2 (if t.1 then p.2 else p.1)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem tableNum : ∀ (s : Fin 2) (p : Cell), table 27998371 (pointMove s p) = table 27998371 p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum0 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 0 p) = labelBit (labelMove 0 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum1 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 1 p) = labelBit (labelMove 1 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem srcNum : ∀ (s : Fin 2) (t : WireLabel) (p : Cell), labelBit t (pointMove s p) = labelBit (labelMove s t) p := by
  intro s
  fin_cases s
  · exact sourceNum0
  · exact sourceNum1
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem inv (s : Fin 2) : pointMove s ⁻¹' decode 27998371 = decode 27998371 := by
  ext p
  change (table 27998371 (pointMove s p) = true) ↔ (table 27998371 p = true)
  rw [tableNum]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem labelInv (s : Fin 2) (t : WireLabel) : pointMove s ⁻¹' labelSet t = labelSet (labelMove s t) := by
  ext p
  change (labelBit t (pointMove s p) = true) ↔ (labelBit (labelMove s t) p = true)
  rw [srcNum]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def bankReps : Array (List WireLabel) := #[rootLabels [3,12,21,26] [1,4,10,18],rootLabels [3,12,21,26] [3,12,21,26],rootLabels [3,12,21,26] [3,12,22,25],rootLabels [3,12,21,26] [3,13,20,26],rootLabels [3,12,21,26] [3,13,22,24],rootLabels [3,12,21,26] [3,13,22,26],rootLabels [3,12,21,26] [3,14,20,25],rootLabels [3,12,21,26] [3,14,21,24],rootLabels [3,12,21,26] [3,14,21,26],rootLabels [3,12,21,26] [5,9,14,18],rootLabels [3,12,21,26] [5,10,17,22],rootLabels [3,12,21,26] [5,10,19,20],rootLabels [3,12,21,26] [5,10,19,22],rootLabels [3,12,21,26] [5,10,19,28],rootLabels [3,12,21,26] [5,10,19,30],rootLabels [3,12,21,26] [5,10,22,25],rootLabels [3,12,21,26] [5,10,22,27],rootLabels [3,12,21,26] [5,11,12,18],rootLabels [3,12,21,26] [5,11,14,18],rootLabels [3,12,21,26] [5,11,18,28],rootLabels [3,12,21,26] [5,11,18,30],rootLabels [3,12,21,26] [5,11,19,30],rootLabels [3,12,21,26] [5,11,22,24],rootLabels [3,12,21,26] [5,11,22,26],rootLabels [3,12,21,26] [5,14,18,25],rootLabels [3,12,21,26] [5,14,18,27],rootLabels [3,12,21,26] [5,14,19,24],rootLabels [3,12,21,26] [5,14,19,26],rootLabels [3,12,21,26] [5,14,22,27],rootLabels [3,12,21,26] [6,9,19,28],rootLabels [3,12,21,26] [6,9,21,26],rootLabels [3,12,21,26] [6,11,17,28],rootLabels [3,12,21,26] [6,11,21,24],rootLabels [3,12,21,26] [6,11,21,26],rootLabels [3,12,21,26] [6,13,17,26],rootLabels [3,12,21,26] [6,13,19,24],rootLabels [3,12,21,26] [6,13,19,26],rootLabels [3,12,21,26] [7,9,12,18],rootLabels [3,12,21,26] [7,9,18,28],rootLabels [3,12,21,26] [7,9,20,26],rootLabels [3,12,21,26] [7,10,17,20],rootLabels [3,12,21,26] [7,10,17,28],rootLabels [3,12,21,26] [7,10,20,25],rootLabels [3,12,21,26] [7,12,17,26],rootLabels [3,12,21,26] [7,12,18,25],rootLabels [3,12,21,26] [9,14,18,21],rootLabels [3,12,21,26] [9,14,19,20],rootLabels [3,12,21,26] [10,13,17,22],rootLabels [3,12,21,26] [10,13,19,20],rootLabels [3,12,21,26] [10,13,19,22],rootLabels [3,12,21,26] [11,12,17,22],rootLabels [3,12,21,26] [11,12,18,21],rootLabels [3,12,21,26] [11,14,18,21],rootLabels [3,13,20,26] [1,4,10,18],rootLabels [3,13,20,26] [3,12,21,26],rootLabels [3,13,20,26] [3,12,22,25],rootLabels [3,13,20,26] [3,13,20,26],rootLabels [3,13,20,26] [3,13,22,24],rootLabels [3,13,20,26] [3,13,22,26],rootLabels [3,13,20,26] [3,14,20,25],rootLabels [3,13,20,26] [3,14,21,24],rootLabels [3,13,20,26] [3,14,21,26],rootLabels [3,13,20,26] [5,9,14,18],rootLabels [3,13,20,26] [5,10,17,22],rootLabels [3,13,20,26] [5,10,19,20],rootLabels [3,13,20,26] [5,10,19,22],rootLabels [3,13,20,26] [5,10,19,28],rootLabels [3,13,20,26] [5,10,19,30],rootLabels [3,13,20,26] [5,10,22,25],rootLabels [3,13,20,26] [5,10,22,27],rootLabels [3,13,20,26] [5,11,12,18],rootLabels [3,13,20,26] [5,11,14,18],rootLabels [3,13,20,26] [5,11,18,28],rootLabels [3,13,20,26] [5,11,18,30],rootLabels [3,13,20,26] [5,11,19,30],rootLabels [3,13,20,26] [5,11,22,24],rootLabels [3,13,20,26] [5,11,22,26],rootLabels [3,13,20,26] [5,14,18,25],rootLabels [3,13,20,26] [5,14,18,27],rootLabels [3,13,20,26] [5,14,19,24],rootLabels [3,13,20,26] [5,14,19,26],rootLabels [3,13,20,26] [5,14,22,27],rootLabels [3,13,20,26] [6,9,19,28],rootLabels [3,13,20,26] [6,9,21,26],rootLabels [3,13,20,26] [6,11,17,28],rootLabels [3,13,20,26] [6,11,21,24],rootLabels [3,13,20,26] [6,11,21,26],rootLabels [3,13,20,26] [6,13,17,26],rootLabels [3,13,20,26] [6,13,19,24],rootLabels [3,13,20,26] [6,13,19,26],rootLabels [3,13,20,26] [7,9,12,18],rootLabels [3,13,20,26] [7,9,18,28],rootLabels [3,13,20,26] [7,9,20,26],rootLabels [3,13,20,26] [7,10,17,20],rootLabels [3,13,20,26] [7,10,17,28],rootLabels [3,13,20,26] [7,10,20,25],rootLabels [3,13,20,26] [7,12,17,26],rootLabels [3,13,20,26] [7,12,18,25],rootLabels [3,13,20,26] [9,14,18,21],rootLabels [3,13,20,26] [9,14,19,20],rootLabels [3,13,20,26] [10,13,17,22],rootLabels [3,13,20,26] [10,13,19,20],rootLabels [3,13,20,26] [10,13,19,22],rootLabels [3,13,20,26] [11,12,17,22],rootLabels [3,13,20,26] [11,12,18,21],rootLabels [3,13,20,26] [11,14,18,21],rootLabels [3,14,20,25] [1,4,10,18],rootLabels [3,14,20,25] [3,12,21,26],rootLabels [3,14,20,25] [3,12,22,25],rootLabels [3,14,20,25] [3,13,20,26],rootLabels [3,14,20,25] [3,13,22,24],rootLabels [3,14,20,25] [3,13,22,26],rootLabels [3,14,20,25] [3,14,20,25],rootLabels [3,14,20,25] [3,14,21,24],rootLabels [3,14,20,25] [3,14,21,26],rootLabels [3,14,20,25] [5,9,14,18],rootLabels [3,14,20,25] [5,10,17,22],rootLabels [3,14,20,25] [5,10,19,20],rootLabels [3,14,20,25] [5,10,19,22],rootLabels [3,14,20,25] [5,10,19,28],rootLabels [3,14,20,25] [5,10,19,30],rootLabels [3,14,20,25] [5,10,22,25],rootLabels [3,14,20,25] [5,10,22,27],rootLabels [3,14,20,25] [5,11,12,18],rootLabels [3,14,20,25] [5,11,14,18],rootLabels [3,14,20,25] [5,11,18,28],rootLabels [3,14,20,25] [5,11,18,30],rootLabels [3,14,20,25] [5,11,19,30],rootLabels [3,14,20,25] [5,11,22,24],rootLabels [3,14,20,25] [5,11,22,26],rootLabels [3,14,20,25] [5,14,18,25],rootLabels [3,14,20,25] [5,14,18,27],rootLabels [3,14,20,25] [5,14,19,24],rootLabels [3,14,20,25] [5,14,19,26],rootLabels [3,14,20,25] [5,14,22,27],rootLabels [3,14,20,25] [6,9,19,28],rootLabels [3,14,20,25] [6,9,21,26],rootLabels [3,14,20,25] [6,11,17,28],rootLabels [3,14,20,25] [6,11,21,24],rootLabels [3,14,20,25] [6,11,21,26],rootLabels [3,14,20,25] [6,13,17,26],rootLabels [3,14,20,25] [6,13,19,24],rootLabels [3,14,20,25] [6,13,19,26],rootLabels [3,14,20,25] [7,9,12,18],rootLabels [3,14,20,25] [7,9,18,28],rootLabels [3,14,20,25] [7,9,20,26],rootLabels [3,14,20,25] [7,10,17,20],rootLabels [3,14,20,25] [7,10,17,28],rootLabels [3,14,20,25] [7,10,20,25],rootLabels [3,14,20,25] [7,12,17,26],rootLabels [3,14,20,25] [7,12,18,25],rootLabels [3,14,20,25] [9,14,18,21],rootLabels [3,14,20,25] [9,14,19,20],rootLabels [3,14,20,25] [10,13,17,22],rootLabels [3,14,20,25] [10,13,19,20],rootLabels [3,14,20,25] [10,13,19,22],rootLabels [3,14,20,25] [11,12,17,22],rootLabels [3,14,20,25] [11,12,18,21],rootLabels [3,14,20,25] [11,14,18,21],rootLabels [5,10,19,28] [1,4,10,18],rootLabels [5,10,19,28] [3,12,21,26],rootLabels [5,10,19,28] [3,12,22,25],rootLabels [5,10,19,28] [3,13,20,26],rootLabels [5,10,19,28] [3,13,22,24],rootLabels [5,10,19,28] [3,13,22,26],rootLabels [5,10,19,28] [3,14,20,25],rootLabels [5,10,19,28] [3,14,21,24],rootLabels [5,10,19,28] [3,14,21,26],rootLabels [5,10,19,28] [5,9,14,18],rootLabels [5,10,19,28] [5,10,17,22],rootLabels [5,10,19,28] [5,10,19,20],rootLabels [5,10,19,28] [5,10,19,22],rootLabels [5,10,19,28] [5,10,19,28],rootLabels [5,10,19,28] [5,10,19,30],rootLabels [5,10,19,28] [5,10,22,25],rootLabels [5,10,19,28] [5,10,22,27],rootLabels [5,10,19,28] [5,11,12,18],rootLabels [5,10,19,28] [5,11,14,18],rootLabels [5,10,19,28] [5,11,18,28],rootLabels [5,10,19,28] [5,11,18,30],rootLabels [5,10,19,28] [5,11,19,30],rootLabels [5,10,19,28] [5,11,22,24],rootLabels [5,10,19,28] [5,11,22,26],rootLabels [5,10,19,28] [5,14,18,25],rootLabels [5,10,19,28] [5,14,18,27],rootLabels [5,10,19,28] [5,14,19,24],rootLabels [5,10,19,28] [5,14,19,26],rootLabels [5,10,19,28] [5,14,22,27],rootLabels [5,10,19,28] [6,9,19,28],rootLabels [5,10,19,28] [6,9,21,26],rootLabels [5,10,19,28] [6,11,17,28],rootLabels [5,10,19,28] [6,11,21,24],rootLabels [5,10,19,28] [6,11,21,26],rootLabels [5,10,19,28] [6,13,17,26],rootLabels [5,10,19,28] [6,13,19,24],rootLabels [5,10,19,28] [6,13,19,26],rootLabels [5,10,19,28] [7,9,12,18],rootLabels [5,10,19,28] [7,9,18,28],rootLabels [5,10,19,28] [7,9,20,26],rootLabels [5,10,19,28] [7,10,17,20],rootLabels [5,10,19,28] [7,10,17,28],rootLabels [5,10,19,28] [7,10,20,25],rootLabels [5,10,19,28] [7,12,17,26],rootLabels [5,10,19,28] [7,12,18,25],rootLabels [5,10,19,28] [9,14,18,21],rootLabels [5,10,19,28] [9,14,19,20],rootLabels [5,10,19,28] [10,13,17,22],rootLabels [5,10,19,28] [10,13,19,20],rootLabels [5,10,19,28] [10,13,19,22],rootLabels [5,10,19,28] [11,12,17,22],rootLabels [5,10,19,28] [11,12,18,21],rootLabels [5,10,19,28] [11,14,18,21],rootLabels [5,10,22,25] [1,4,10,18],rootLabels [5,10,22,25] [3,12,21,26],rootLabels [5,10,22,25] [3,12,22,25],rootLabels [5,10,22,25] [3,13,20,26],rootLabels [5,10,22,25] [3,13,22,24],rootLabels [5,10,22,25] [3,13,22,26],rootLabels [5,10,22,25] [3,14,20,25],rootLabels [5,10,22,25] [3,14,21,24],rootLabels [5,10,22,25] [3,14,21,26],rootLabels [5,10,22,25] [5,9,14,18],rootLabels [5,10,22,25] [5,10,17,22],rootLabels [5,10,22,25] [5,10,19,20],rootLabels [5,10,22,25] [5,10,19,22],rootLabels [5,10,22,25] [5,10,19,28],rootLabels [5,10,22,25] [5,10,19,30],rootLabels [5,10,22,25] [5,10,22,25],rootLabels [5,10,22,25] [5,10,22,27],rootLabels [5,10,22,25] [5,11,12,18],rootLabels [5,10,22,25] [5,11,14,18],rootLabels [5,10,22,25] [5,11,18,28],rootLabels [5,10,22,25] [5,11,18,30],rootLabels [5,10,22,25] [5,11,19,30],rootLabels [5,10,22,25] [5,11,22,24],rootLabels [5,10,22,25] [5,11,22,26],rootLabels [5,10,22,25] [5,14,18,25],rootLabels [5,10,22,25] [5,14,18,27],rootLabels [5,10,22,25] [5,14,19,24],rootLabels [5,10,22,25] [5,14,19,26],rootLabels [5,10,22,25] [5,14,22,27],rootLabels [5,10,22,25] [6,9,19,28],rootLabels [5,10,22,25] [6,9,21,26],rootLabels [5,10,22,25] [6,11,17,28],rootLabels [5,10,22,25] [6,11,21,24],rootLabels [5,10,22,25] [6,11,21,26],rootLabels [5,10,22,25] [6,13,17,26],rootLabels [5,10,22,25] [6,13,19,24],rootLabels [5,10,22,25] [6,13,19,26],rootLabels [5,10,22,25] [7,9,12,18],rootLabels [5,10,22,25] [7,9,18,28],rootLabels [5,10,22,25] [7,9,20,26],rootLabels [5,10,22,25] [7,10,17,20],rootLabels [5,10,22,25] [7,10,17,28],rootLabels [5,10,22,25] [7,10,20,25],rootLabels [5,10,22,25] [7,12,17,26],rootLabels [5,10,22,25] [7,12,18,25],rootLabels [5,10,22,25] [9,14,18,21],rootLabels [5,10,22,25] [9,14,19,20],rootLabels [5,10,22,25] [10,13,17,22],rootLabels [5,10,22,25] [10,13,19,20],rootLabels [5,10,22,25] [10,13,19,22],rootLabels [5,10,22,25] [11,12,17,22],rootLabels [5,10,22,25] [11,12,18,21],rootLabels [5,10,22,25] [11,14,18,21],rootLabels [5,11,18,28] [1,4,10,18],rootLabels [5,11,18,28] [3,12,21,26],rootLabels [5,11,18,28] [3,12,22,25],rootLabels [5,11,18,28] [3,13,20,26],rootLabels [5,11,18,28] [3,13,22,24],rootLabels [5,11,18,28] [3,13,22,26],rootLabels [5,11,18,28] [3,14,20,25],rootLabels [5,11,18,28] [3,14,21,24],rootLabels [5,11,18,28] [3,14,21,26],rootLabels [5,11,18,28] [5,9,14,18],rootLabels [5,11,18,28] [5,10,17,22],rootLabels [5,11,18,28] [5,10,19,20],rootLabels [5,11,18,28] [5,10,19,22],rootLabels [5,11,18,28] [5,10,19,28],rootLabels [5,11,18,28] [5,10,19,30],rootLabels [5,11,18,28] [5,10,22,25],rootLabels [5,11,18,28] [5,10,22,27],rootLabels [5,11,18,28] [5,11,12,18],rootLabels [5,11,18,28] [5,11,14,18],rootLabels [5,11,18,28] [5,11,18,28],rootLabels [5,11,18,28] [5,11,18,30],rootLabels [5,11,18,28] [5,11,19,30],rootLabels [5,11,18,28] [5,11,22,24],rootLabels [5,11,18,28] [5,11,22,26],rootLabels [5,11,18,28] [5,14,18,25],rootLabels [5,11,18,28] [5,14,18,27],rootLabels [5,11,18,28] [5,14,19,24],rootLabels [5,11,18,28] [5,14,19,26],rootLabels [5,11,18,28] [5,14,22,27],rootLabels [5,11,18,28] [6,9,19,28],rootLabels [5,11,18,28] [6,9,21,26],rootLabels [5,11,18,28] [6,11,17,28],rootLabels [5,11,18,28] [6,11,21,24],rootLabels [5,11,18,28] [6,11,21,26],rootLabels [5,11,18,28] [6,13,17,26],rootLabels [5,11,18,28] [6,13,19,24],rootLabels [5,11,18,28] [6,13,19,26],rootLabels [5,11,18,28] [7,9,12,18],rootLabels [5,11,18,28] [7,9,18,28],rootLabels [5,11,18,28] [7,9,20,26],rootLabels [5,11,18,28] [7,10,17,20],rootLabels [5,11,18,28] [7,10,17,28],rootLabels [5,11,18,28] [7,10,20,25],rootLabels [5,11,18,28] [7,12,17,26],rootLabels [5,11,18,28] [7,12,18,25],rootLabels [5,11,18,28] [9,14,18,21],rootLabels [5,11,18,28] [9,14,19,20],rootLabels [5,11,18,28] [10,13,17,22],rootLabels [5,11,18,28] [10,13,19,20],rootLabels [5,11,18,28] [10,13,19,22],rootLabels [5,11,18,28] [11,12,17,22],rootLabels [5,11,18,28] [11,12,18,21],rootLabels [5,11,18,28] [11,14,18,21],rootLabels [5,11,22,24] [1,4,10,18],rootLabels [5,11,22,24] [3,12,21,26],rootLabels [5,11,22,24] [3,12,22,25],rootLabels [5,11,22,24] [3,13,20,26],rootLabels [5,11,22,24] [3,13,22,24],rootLabels [5,11,22,24] [3,13,22,26],rootLabels [5,11,22,24] [3,14,20,25],rootLabels [5,11,22,24] [3,14,21,24],rootLabels [5,11,22,24] [3,14,21,26],rootLabels [5,11,22,24] [5,9,14,18],rootLabels [5,11,22,24] [5,10,17,22],rootLabels [5,11,22,24] [5,10,19,20],rootLabels [5,11,22,24] [5,10,19,22],rootLabels [5,11,22,24] [5,10,19,28],rootLabels [5,11,22,24] [5,10,19,30],rootLabels [5,11,22,24] [5,10,22,25],rootLabels [5,11,22,24] [5,10,22,27],rootLabels [5,11,22,24] [5,11,12,18],rootLabels [5,11,22,24] [5,11,14,18],rootLabels [5,11,22,24] [5,11,18,28],rootLabels [5,11,22,24] [5,11,18,30],rootLabels [5,11,22,24] [5,11,19,30],rootLabels [5,11,22,24] [5,11,22,24],rootLabels [5,11,22,24] [5,11,22,26],rootLabels [5,11,22,24] [5,14,18,25],rootLabels [5,11,22,24] [5,14,18,27],rootLabels [5,11,22,24] [5,14,19,24],rootLabels [5,11,22,24] [5,14,19,26],rootLabels [5,11,22,24] [5,14,22,27],rootLabels [5,11,22,24] [6,9,19,28],rootLabels [5,11,22,24] [6,9,21,26],rootLabels [5,11,22,24] [6,11,17,28],rootLabels [5,11,22,24] [6,11,21,24],rootLabels [5,11,22,24] [6,11,21,26],rootLabels [5,11,22,24] [6,13,17,26],rootLabels [5,11,22,24] [6,13,19,24],rootLabels [5,11,22,24] [6,13,19,26],rootLabels [5,11,22,24] [7,9,12,18],rootLabels [5,11,22,24] [7,9,18,28],rootLabels [5,11,22,24] [7,9,20,26],rootLabels [5,11,22,24] [7,10,17,20],rootLabels [5,11,22,24] [7,10,17,28],rootLabels [5,11,22,24] [7,10,20,25],rootLabels [5,11,22,24] [7,12,17,26],rootLabels [5,11,22,24] [7,12,18,25],rootLabels [5,11,22,24] [9,14,18,21],rootLabels [5,11,22,24] [9,14,19,20],rootLabels [5,11,22,24] [10,13,17,22],rootLabels [5,11,22,24] [10,13,19,20],rootLabels [5,11,22,24] [10,13,19,22],rootLabels [5,11,22,24] [11,12,17,22],rootLabels [5,11,22,24] [11,12,18,21],rootLabels [5,11,22,24] [11,14,18,21],rootLabels [5,14,18,25] [1,4,10,18],rootLabels [5,14,18,25] [3,12,21,26],rootLabels [5,14,18,25] [3,12,22,25],rootLabels [5,14,18,25] [3,13,20,26],rootLabels [5,14,18,25] [3,13,22,24],rootLabels [5,14,18,25] [3,13,22,26],rootLabels [5,14,18,25] [3,14,20,25],rootLabels [5,14,18,25] [3,14,21,24],rootLabels [5,14,18,25] [3,14,21,26],rootLabels [5,14,18,25] [5,9,14,18],rootLabels [5,14,18,25] [5,10,17,22],rootLabels [5,14,18,25] [5,10,19,20],rootLabels [5,14,18,25] [5,10,19,22],rootLabels [5,14,18,25] [5,10,19,28],rootLabels [5,14,18,25] [5,10,19,30],rootLabels [5,14,18,25] [5,10,22,25],rootLabels [5,14,18,25] [5,10,22,27],rootLabels [5,14,18,25] [5,11,12,18],rootLabels [5,14,18,25] [5,11,14,18],rootLabels [5,14,18,25] [5,11,18,28],rootLabels [5,14,18,25] [5,11,18,30],rootLabels [5,14,18,25] [5,11,19,30],rootLabels [5,14,18,25] [5,11,22,24],rootLabels [5,14,18,25] [5,11,22,26],rootLabels [5,14,18,25] [5,14,18,25],rootLabels [5,14,18,25] [5,14,18,27],rootLabels [5,14,18,25] [5,14,19,24],rootLabels [5,14,18,25] [5,14,19,26],rootLabels [5,14,18,25] [5,14,22,27],rootLabels [5,14,18,25] [6,9,19,28],rootLabels [5,14,18,25] [6,9,21,26],rootLabels [5,14,18,25] [6,11,17,28],rootLabels [5,14,18,25] [6,11,21,24],rootLabels [5,14,18,25] [6,11,21,26],rootLabels [5,14,18,25] [6,13,17,26],rootLabels [5,14,18,25] [6,13,19,24],rootLabels [5,14,18,25] [6,13,19,26],rootLabels [5,14,18,25] [7,9,12,18],rootLabels [5,14,18,25] [7,9,18,28],rootLabels [5,14,18,25] [7,9,20,26],rootLabels [5,14,18,25] [7,10,17,20],rootLabels [5,14,18,25] [7,10,17,28],rootLabels [5,14,18,25] [7,10,20,25],rootLabels [5,14,18,25] [7,12,17,26],rootLabels [5,14,18,25] [7,12,18,25],rootLabels [5,14,18,25] [9,14,18,21],rootLabels [5,14,18,25] [9,14,19,20],rootLabels [5,14,18,25] [10,13,17,22],rootLabels [5,14,18,25] [10,13,19,20],rootLabels [5,14,18,25] [10,13,19,22],rootLabels [5,14,18,25] [11,12,17,22],rootLabels [5,14,18,25] [11,12,18,21],rootLabels [5,14,18,25] [11,14,18,21],rootLabels [5,14,19,24] [1,4,10,18],rootLabels [5,14,19,24] [3,12,21,26],rootLabels [5,14,19,24] [3,12,22,25],rootLabels [5,14,19,24] [3,13,20,26],rootLabels [5,14,19,24] [3,13,22,24],rootLabels [5,14,19,24] [3,13,22,26],rootLabels [5,14,19,24] [3,14,20,25],rootLabels [5,14,19,24] [3,14,21,24],rootLabels [5,14,19,24] [3,14,21,26],rootLabels [5,14,19,24] [5,9,14,18],rootLabels [5,14,19,24] [5,10,17,22],rootLabels [5,14,19,24] [5,10,19,20],rootLabels [5,14,19,24] [5,10,19,22],rootLabels [5,14,19,24] [5,10,19,28],rootLabels [5,14,19,24] [5,10,19,30],rootLabels [5,14,19,24] [5,10,22,25],rootLabels [5,14,19,24] [5,10,22,27],rootLabels [5,14,19,24] [5,11,12,18],rootLabels [5,14,19,24] [5,11,14,18],rootLabels [5,14,19,24] [5,11,18,28],rootLabels [5,14,19,24] [5,11,18,30],rootLabels [5,14,19,24] [5,11,19,30],rootLabels [5,14,19,24] [5,11,22,24],rootLabels [5,14,19,24] [5,11,22,26],rootLabels [5,14,19,24] [5,14,18,25],rootLabels [5,14,19,24] [5,14,18,27],rootLabels [5,14,19,24] [5,14,19,24],rootLabels [5,14,19,24] [5,14,19,26],rootLabels [5,14,19,24] [5,14,22,27],rootLabels [5,14,19,24] [6,9,19,28],rootLabels [5,14,19,24] [6,9,21,26],rootLabels [5,14,19,24] [6,11,17,28],rootLabels [5,14,19,24] [6,11,21,24],rootLabels [5,14,19,24] [6,11,21,26],rootLabels [5,14,19,24] [6,13,17,26],rootLabels [5,14,19,24] [6,13,19,24],rootLabels [5,14,19,24] [6,13,19,26],rootLabels [5,14,19,24] [7,9,12,18],rootLabels [5,14,19,24] [7,9,18,28],rootLabels [5,14,19,24] [7,9,20,26],rootLabels [5,14,19,24] [7,10,17,20],rootLabels [5,14,19,24] [7,10,17,28],rootLabels [5,14,19,24] [7,10,20,25],rootLabels [5,14,19,24] [7,12,17,26],rootLabels [5,14,19,24] [7,12,18,25],rootLabels [5,14,19,24] [9,14,18,21],rootLabels [5,14,19,24] [9,14,19,20],rootLabels [5,14,19,24] [10,13,17,22],rootLabels [5,14,19,24] [10,13,19,20],rootLabels [5,14,19,24] [10,13,19,22],rootLabels [5,14,19,24] [11,12,17,22],rootLabels [5,14,19,24] [11,12,18,21],rootLabels [5,14,19,24] [11,14,18,21],rootLabels [6,11,17,28] [1,4,10,18],rootLabels [6,11,17,28] [3,12,21,26],rootLabels [6,11,17,28] [3,12,22,25],rootLabels [6,11,17,28] [3,13,20,26],rootLabels [6,11,17,28] [3,13,22,24],rootLabels [6,11,17,28] [3,13,22,26],rootLabels [6,11,17,28] [3,14,20,25],rootLabels [6,11,17,28] [3,14,21,24],rootLabels [6,11,17,28] [3,14,21,26],rootLabels [6,11,17,28] [5,9,14,18],rootLabels [6,11,17,28] [5,10,17,22],rootLabels [6,11,17,28] [5,10,19,20],rootLabels [6,11,17,28] [5,10,19,22],rootLabels [6,11,17,28] [5,10,19,28],rootLabels [6,11,17,28] [5,10,19,30],rootLabels [6,11,17,28] [5,10,22,25],rootLabels [6,11,17,28] [5,10,22,27],rootLabels [6,11,17,28] [5,11,12,18],rootLabels [6,11,17,28] [5,11,14,18],rootLabels [6,11,17,28] [5,11,18,28],rootLabels [6,11,17,28] [5,11,18,30],rootLabels [6,11,17,28] [5,11,19,30],rootLabels [6,11,17,28] [5,11,22,24],rootLabels [6,11,17,28] [5,11,22,26],rootLabels [6,11,17,28] [5,14,18,25],rootLabels [6,11,17,28] [5,14,18,27],rootLabels [6,11,17,28] [5,14,19,24],rootLabels [6,11,17,28] [5,14,19,26],rootLabels [6,11,17,28] [5,14,22,27],rootLabels [6,11,17,28] [6,9,19,28],rootLabels [6,11,17,28] [6,9,21,26],rootLabels [6,11,17,28] [6,11,17,28],rootLabels [6,11,17,28] [6,11,21,24],rootLabels [6,11,17,28] [6,11,21,26],rootLabels [6,11,17,28] [6,13,17,26],rootLabels [6,11,17,28] [6,13,19,24],rootLabels [6,11,17,28] [6,13,19,26],rootLabels [6,11,17,28] [7,9,12,18],rootLabels [6,11,17,28] [7,9,18,28],rootLabels [6,11,17,28] [7,9,20,26],rootLabels [6,11,17,28] [7,10,17,20],rootLabels [6,11,17,28] [7,10,17,28],rootLabels [6,11,17,28] [7,10,20,25],rootLabels [6,11,17,28] [7,12,17,26],rootLabels [6,11,17,28] [7,12,18,25],rootLabels [6,11,17,28] [9,14,18,21],rootLabels [6,11,17,28] [9,14,19,20],rootLabels [6,11,17,28] [10,13,17,22],rootLabels [6,11,17,28] [10,13,19,20],rootLabels [6,11,17,28] [10,13,19,22],rootLabels [6,11,17,28] [11,12,17,22],rootLabels [6,11,17,28] [11,12,18,21],rootLabels [6,11,17,28] [11,14,18,21],rootLabels [6,11,21,24] [1,4,10,18],rootLabels [6,11,21,24] [3,12,21,26],rootLabels [6,11,21,24] [3,12,22,25],rootLabels [6,11,21,24] [3,13,20,26],rootLabels [6,11,21,24] [3,13,22,24],rootLabels [6,11,21,24] [3,13,22,26],rootLabels [6,11,21,24] [3,14,20,25],rootLabels [6,11,21,24] [3,14,21,24],rootLabels [6,11,21,24] [3,14,21,26],rootLabels [6,11,21,24] [5,9,14,18],rootLabels [6,11,21,24] [5,10,17,22],rootLabels [6,11,21,24] [5,10,19,20],rootLabels [6,11,21,24] [5,10,19,22],rootLabels [6,11,21,24] [5,10,19,28],rootLabels [6,11,21,24] [5,10,19,30],rootLabels [6,11,21,24] [5,10,22,25],rootLabels [6,11,21,24] [5,10,22,27],rootLabels [6,11,21,24] [5,11,12,18],rootLabels [6,11,21,24] [5,11,14,18],rootLabels [6,11,21,24] [5,11,18,28],rootLabels [6,11,21,24] [5,11,18,30],rootLabels [6,11,21,24] [5,11,19,30],rootLabels [6,11,21,24] [5,11,22,24],rootLabels [6,11,21,24] [5,11,22,26],rootLabels [6,11,21,24] [5,14,18,25],rootLabels [6,11,21,24] [5,14,18,27],rootLabels [6,11,21,24] [5,14,19,24],rootLabels [6,11,21,24] [5,14,19,26],rootLabels [6,11,21,24] [5,14,22,27],rootLabels [6,11,21,24] [6,9,19,28],rootLabels [6,11,21,24] [6,9,21,26],rootLabels [6,11,21,24] [6,11,17,28],rootLabels [6,11,21,24] [6,11,21,24],rootLabels [6,11,21,24] [6,11,21,26],rootLabels [6,11,21,24] [6,13,17,26],rootLabels [6,11,21,24] [6,13,19,24],rootLabels [6,11,21,24] [6,13,19,26],rootLabels [6,11,21,24] [7,9,12,18],rootLabels [6,11,21,24] [7,9,18,28],rootLabels [6,11,21,24] [7,9,20,26],rootLabels [6,11,21,24] [7,10,17,20],rootLabels [6,11,21,24] [7,10,17,28],rootLabels [6,11,21,24] [7,10,20,25],rootLabels [6,11,21,24] [7,12,17,26],rootLabels [6,11,21,24] [7,12,18,25],rootLabels [6,11,21,24] [9,14,18,21],rootLabels [6,11,21,24] [9,14,19,20],rootLabels [6,11,21,24] [10,13,17,22],rootLabels [6,11,21,24] [10,13,19,20],rootLabels [6,11,21,24] [10,13,19,22],rootLabels [6,11,21,24] [11,12,17,22],rootLabels [6,11,21,24] [11,12,18,21],rootLabels [6,11,21,24] [11,14,18,21],rootLabels [6,13,17,26] [1,4,10,18],rootLabels [6,13,17,26] [3,12,21,26],rootLabels [6,13,17,26] [3,12,22,25],rootLabels [6,13,17,26] [3,13,20,26],rootLabels [6,13,17,26] [3,13,22,24],rootLabels [6,13,17,26] [3,13,22,26],rootLabels [6,13,17,26] [3,14,20,25],rootLabels [6,13,17,26] [3,14,21,24],rootLabels [6,13,17,26] [3,14,21,26],rootLabels [6,13,17,26] [5,9,14,18],rootLabels [6,13,17,26] [5,10,17,22],rootLabels [6,13,17,26] [5,10,19,20],rootLabels [6,13,17,26] [5,10,19,22],rootLabels [6,13,17,26] [5,10,19,28],rootLabels [6,13,17,26] [5,10,19,30],rootLabels [6,13,17,26] [5,10,22,25],rootLabels [6,13,17,26] [5,10,22,27],rootLabels [6,13,17,26] [5,11,12,18],rootLabels [6,13,17,26] [5,11,14,18],rootLabels [6,13,17,26] [5,11,18,28],rootLabels [6,13,17,26] [5,11,18,30],rootLabels [6,13,17,26] [5,11,19,30],rootLabels [6,13,17,26] [5,11,22,24],rootLabels [6,13,17,26] [5,11,22,26],rootLabels [6,13,17,26] [5,14,18,25],rootLabels [6,13,17,26] [5,14,18,27],rootLabels [6,13,17,26] [5,14,19,24],rootLabels [6,13,17,26] [5,14,19,26],rootLabels [6,13,17,26] [5,14,22,27],rootLabels [6,13,17,26] [6,9,19,28],rootLabels [6,13,17,26] [6,9,21,26],rootLabels [6,13,17,26] [6,11,17,28],rootLabels [6,13,17,26] [6,11,21,24],rootLabels [6,13,17,26] [6,11,21,26],rootLabels [6,13,17,26] [6,13,17,26],rootLabels [6,13,17,26] [6,13,19,24],rootLabels [6,13,17,26] [6,13,19,26],rootLabels [6,13,17,26] [7,9,12,18],rootLabels [6,13,17,26] [7,9,18,28],rootLabels [6,13,17,26] [7,9,20,26],rootLabels [6,13,17,26] [7,10,17,20],rootLabels [6,13,17,26] [7,10,17,28],rootLabels [6,13,17,26] [7,10,20,25],rootLabels [6,13,17,26] [7,12,17,26],rootLabels [6,13,17,26] [7,12,18,25],rootLabels [6,13,17,26] [9,14,18,21],rootLabels [6,13,17,26] [9,14,19,20],rootLabels [6,13,17,26] [10,13,17,22],rootLabels [6,13,17,26] [10,13,19,20],rootLabels [6,13,17,26] [10,13,19,22],rootLabels [6,13,17,26] [11,12,17,22],rootLabels [6,13,17,26] [11,12,18,21],rootLabels [6,13,17,26] [11,14,18,21],rootLabels [6,13,19,24] [1,4,10,18],rootLabels [6,13,19,24] [3,12,21,26],rootLabels [6,13,19,24] [3,12,22,25],rootLabels [6,13,19,24] [3,13,20,26],rootLabels [6,13,19,24] [3,13,22,24],rootLabels [6,13,19,24] [3,13,22,26],rootLabels [6,13,19,24] [3,14,20,25],rootLabels [6,13,19,24] [3,14,21,24],rootLabels [6,13,19,24] [3,14,21,26],rootLabels [6,13,19,24] [5,9,14,18],rootLabels [6,13,19,24] [5,10,17,22],rootLabels [6,13,19,24] [5,10,19,20],rootLabels [6,13,19,24] [5,10,19,22],rootLabels [6,13,19,24] [5,10,19,28],rootLabels [6,13,19,24] [5,10,19,30],rootLabels [6,13,19,24] [5,10,22,25],rootLabels [6,13,19,24] [5,10,22,27],rootLabels [6,13,19,24] [5,11,12,18],rootLabels [6,13,19,24] [5,11,14,18],rootLabels [6,13,19,24] [5,11,18,28],rootLabels [6,13,19,24] [5,11,18,30],rootLabels [6,13,19,24] [5,11,19,30],rootLabels [6,13,19,24] [5,11,22,24],rootLabels [6,13,19,24] [5,11,22,26],rootLabels [6,13,19,24] [5,14,18,25],rootLabels [6,13,19,24] [5,14,18,27],rootLabels [6,13,19,24] [5,14,19,24],rootLabels [6,13,19,24] [5,14,19,26],rootLabels [6,13,19,24] [5,14,22,27],rootLabels [6,13,19,24] [6,9,19,28],rootLabels [6,13,19,24] [6,9,21,26],rootLabels [6,13,19,24] [6,11,17,28],rootLabels [6,13,19,24] [6,11,21,24],rootLabels [6,13,19,24] [6,11,21,26],rootLabels [6,13,19,24] [6,13,17,26],rootLabels [6,13,19,24] [6,13,19,24],rootLabels [6,13,19,24] [6,13,19,26],rootLabels [6,13,19,24] [7,9,12,18],rootLabels [6,13,19,24] [7,9,18,28],rootLabels [6,13,19,24] [7,9,20,26],rootLabels [6,13,19,24] [7,10,17,20],rootLabels [6,13,19,24] [7,10,17,28],rootLabels [6,13,19,24] [7,10,20,25],rootLabels [6,13,19,24] [7,12,17,26],rootLabels [6,13,19,24] [7,12,18,25],rootLabels [6,13,19,24] [9,14,18,21],rootLabels [6,13,19,24] [9,14,19,20],rootLabels [6,13,19,24] [10,13,17,22],rootLabels [6,13,19,24] [10,13,19,20],rootLabels [6,13,19,24] [10,13,19,22],rootLabels [6,13,19,24] [11,12,17,22],rootLabels [6,13,19,24] [11,12,18,21],rootLabels [6,13,19,24] [11,14,18,21],rootLabels [7,12,17,26] [1,4,10,18],rootLabels [7,12,17,26] [3,12,21,26],rootLabels [7,12,17,26] [3,12,22,25],rootLabels [7,12,17,26] [3,13,20,26],rootLabels [7,12,17,26] [3,13,22,24],rootLabels [7,12,17,26] [3,13,22,26],rootLabels [7,12,17,26] [3,14,20,25],rootLabels [7,12,17,26] [3,14,21,24],rootLabels [7,12,17,26] [3,14,21,26],rootLabels [7,12,17,26] [5,9,14,18],rootLabels [7,12,17,26] [5,10,17,22],rootLabels [7,12,17,26] [5,10,19,20],rootLabels [7,12,17,26] [5,10,19,22],rootLabels [7,12,17,26] [5,10,19,28],rootLabels [7,12,17,26] [5,10,19,30],rootLabels [7,12,17,26] [5,10,22,25],rootLabels [7,12,17,26] [5,10,22,27],rootLabels [7,12,17,26] [5,11,12,18],rootLabels [7,12,17,26] [5,11,14,18],rootLabels [7,12,17,26] [5,11,18,28],rootLabels [7,12,17,26] [5,11,18,30],rootLabels [7,12,17,26] [5,11,19,30],rootLabels [7,12,17,26] [5,11,22,24],rootLabels [7,12,17,26] [5,11,22,26],rootLabels [7,12,17,26] [5,14,18,25],rootLabels [7,12,17,26] [5,14,18,27],rootLabels [7,12,17,26] [5,14,19,24],rootLabels [7,12,17,26] [5,14,19,26],rootLabels [7,12,17,26] [5,14,22,27],rootLabels [7,12,17,26] [6,9,19,28],rootLabels [7,12,17,26] [6,9,21,26],rootLabels [7,12,17,26] [6,11,17,28],rootLabels [7,12,17,26] [6,11,21,24],rootLabels [7,12,17,26] [6,11,21,26],rootLabels [7,12,17,26] [6,13,17,26],rootLabels [7,12,17,26] [6,13,19,24],rootLabels [7,12,17,26] [6,13,19,26],rootLabels [7,12,17,26] [7,9,12,18],rootLabels [7,12,17,26] [7,9,18,28],rootLabels [7,12,17,26] [7,9,20,26],rootLabels [7,12,17,26] [7,10,17,20],rootLabels [7,12,17,26] [7,10,17,28],rootLabels [7,12,17,26] [7,10,20,25],rootLabels [7,12,17,26] [7,12,17,26],rootLabels [7,12,17,26] [7,12,18,25],rootLabels [7,12,17,26] [9,14,18,21],rootLabels [7,12,17,26] [9,14,19,20],rootLabels [7,12,17,26] [10,13,17,22],rootLabels [7,12,17,26] [10,13,19,20],rootLabels [7,12,17,26] [10,13,19,22],rootLabels [7,12,17,26] [11,12,17,22],rootLabels [7,12,17,26] [11,12,18,21],rootLabels [7,12,17,26] [11,14,18,21],rootLabels [7,12,18,25] [1,4,10,18],rootLabels [7,12,18,25] [3,12,21,26],rootLabels [7,12,18,25] [3,12,22,25],rootLabels [7,12,18,25] [3,13,20,26],rootLabels [7,12,18,25] [3,13,22,24],rootLabels [7,12,18,25] [3,13,22,26],rootLabels [7,12,18,25] [3,14,20,25],rootLabels [7,12,18,25] [3,14,21,24],rootLabels [7,12,18,25] [3,14,21,26],rootLabels [7,12,18,25] [5,9,14,18],rootLabels [7,12,18,25] [5,10,17,22],rootLabels [7,12,18,25] [5,10,19,20],rootLabels [7,12,18,25] [5,10,19,22],rootLabels [7,12,18,25] [5,10,19,28],rootLabels [7,12,18,25] [5,10,19,30],rootLabels [7,12,18,25] [5,10,22,25],rootLabels [7,12,18,25] [5,10,22,27],rootLabels [7,12,18,25] [5,11,12,18],rootLabels [7,12,18,25] [5,11,14,18],rootLabels [7,12,18,25] [5,11,18,28],rootLabels [7,12,18,25] [5,11,18,30],rootLabels [7,12,18,25] [5,11,19,30],rootLabels [7,12,18,25] [5,11,22,24],rootLabels [7,12,18,25] [5,11,22,26],rootLabels [7,12,18,25] [5,14,18,25],rootLabels [7,12,18,25] [5,14,18,27],rootLabels [7,12,18,25] [5,14,19,24],rootLabels [7,12,18,25] [5,14,19,26],rootLabels [7,12,18,25] [5,14,22,27],rootLabels [7,12,18,25] [6,9,19,28],rootLabels [7,12,18,25] [6,9,21,26],rootLabels [7,12,18,25] [6,11,17,28],rootLabels [7,12,18,25] [6,11,21,24],rootLabels [7,12,18,25] [6,11,21,26],rootLabels [7,12,18,25] [6,13,17,26],rootLabels [7,12,18,25] [6,13,19,24],rootLabels [7,12,18,25] [6,13,19,26],rootLabels [7,12,18,25] [7,9,12,18],rootLabels [7,12,18,25] [7,9,18,28],rootLabels [7,12,18,25] [7,9,20,26],rootLabels [7,12,18,25] [7,10,17,20],rootLabels [7,12,18,25] [7,10,17,28],rootLabels [7,12,18,25] [7,10,20,25],rootLabels [7,12,18,25] [7,12,17,26],rootLabels [7,12,18,25] [7,12,18,25],rootLabels [7,12,18,25] [9,14,18,21],rootLabels [7,12,18,25] [9,14,19,20],rootLabels [7,12,18,25] [10,13,17,22],rootLabels [7,12,18,25] [10,13,19,20],rootLabels [7,12,18,25] [10,13,19,22],rootLabels [7,12,18,25] [11,12,17,22],rootLabels [7,12,18,25] [11,12,18,21],rootLabels [7,12,18,25] [11,14,18,21]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def rep (j : Fin 795) := bankReps[j.val]!
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def approveAt (j : Nat) := essentialCheck 127 8 (((bankReps[j]!).map (labelWire rw cw)).map (· &&& domain 127))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_6 : ∀ i, 0 ≤ i → i < 6 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 0 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region6_12 : ∀ i, 6 ≤ i → i < 12 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 6 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_12 : ∀ i, 0 ≤ i → i < 12 → approveAt i = true := range_split region0_6 region6_12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region12_18 : ∀ i, 12 ≤ i → i < 18 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 12 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region18_24 : ∀ i, 18 ≤ i → i < 24 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 18 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region12_24 : ∀ i, 12 ≤ i → i < 24 → approveAt i = true := range_split region12_18 region18_24
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_24 : ∀ i, 0 ≤ i → i < 24 → approveAt i = true := range_split region0_12 region12_24
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region24_30 : ∀ i, 24 ≤ i → i < 30 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 24 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region30_36 : ∀ i, 30 ≤ i → i < 36 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 30 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region24_36 : ∀ i, 24 ≤ i → i < 36 → approveAt i = true := range_split region24_30 region30_36
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region36_42 : ∀ i, 36 ≤ i → i < 42 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 36 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region42_49 : ∀ i, 42 ≤ i → i < 49 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 42 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region36_49 : ∀ i, 36 ≤ i → i < 49 → approveAt i = true := range_split region36_42 region42_49
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region24_49 : ∀ i, 24 ≤ i → i < 49 → approveAt i = true := range_split region24_36 region36_49
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_49 : ∀ i, 0 ≤ i → i < 49 → approveAt i = true := range_split region0_24 region24_49
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region49_55 : ∀ i, 49 ≤ i → i < 55 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 49 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region55_61 : ∀ i, 55 ≤ i → i < 61 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 55 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region49_61 : ∀ i, 49 ≤ i → i < 61 → approveAt i = true := range_split region49_55 region55_61
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region61_67 : ∀ i, 61 ≤ i → i < 67 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 61 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region67_74 : ∀ i, 67 ≤ i → i < 74 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 67 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region61_74 : ∀ i, 61 ≤ i → i < 74 → approveAt i = true := range_split region61_67 region67_74
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region49_74 : ∀ i, 49 ≤ i → i < 74 → approveAt i = true := range_split region49_61 region61_74
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region74_80 : ∀ i, 74 ≤ i → i < 80 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 74 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region80_86 : ∀ i, 80 ≤ i → i < 86 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 80 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region74_86 : ∀ i, 74 ≤ i → i < 86 → approveAt i = true := range_split region74_80 region80_86
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region86_92 : ∀ i, 86 ≤ i → i < 92 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 86 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region92_99 : ∀ i, 92 ≤ i → i < 99 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 92 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region86_99 : ∀ i, 86 ≤ i → i < 99 → approveAt i = true := range_split region86_92 region92_99
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region74_99 : ∀ i, 74 ≤ i → i < 99 → approveAt i = true := range_split region74_86 region86_99
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region49_99 : ∀ i, 49 ≤ i → i < 99 → approveAt i = true := range_split region49_74 region74_99
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_99 : ∀ i, 0 ≤ i → i < 99 → approveAt i = true := range_split region0_49 region49_99
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region99_105 : ∀ i, 99 ≤ i → i < 105 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 99 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region105_111 : ∀ i, 105 ≤ i → i < 111 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 105 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region99_111 : ∀ i, 99 ≤ i → i < 111 → approveAt i = true := range_split region99_105 region105_111
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region111_117 : ∀ i, 111 ≤ i → i < 117 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 111 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region117_123 : ∀ i, 117 ≤ i → i < 123 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 117 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region111_123 : ∀ i, 111 ≤ i → i < 123 → approveAt i = true := range_split region111_117 region117_123
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region99_123 : ∀ i, 99 ≤ i → i < 123 → approveAt i = true := range_split region99_111 region111_123
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region123_129 : ∀ i, 123 ≤ i → i < 129 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 123 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region129_135 : ∀ i, 129 ≤ i → i < 135 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 129 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region123_135 : ∀ i, 123 ≤ i → i < 135 → approveAt i = true := range_split region123_129 region129_135
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region135_141 : ∀ i, 135 ≤ i → i < 141 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 135 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region141_148 : ∀ i, 141 ≤ i → i < 148 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 141 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region135_148 : ∀ i, 135 ≤ i → i < 148 → approveAt i = true := range_split region135_141 region141_148
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region123_148 : ∀ i, 123 ≤ i → i < 148 → approveAt i = true := range_split region123_135 region135_148
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region99_148 : ∀ i, 99 ≤ i → i < 148 → approveAt i = true := range_split region99_123 region123_148
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region148_154 : ∀ i, 148 ≤ i → i < 154 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 148 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region154_160 : ∀ i, 154 ≤ i → i < 160 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 154 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region148_160 : ∀ i, 148 ≤ i → i < 160 → approveAt i = true := range_split region148_154 region154_160
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region160_166 : ∀ i, 160 ≤ i → i < 166 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 160 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region166_173 : ∀ i, 166 ≤ i → i < 173 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 166 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region160_173 : ∀ i, 160 ≤ i → i < 173 → approveAt i = true := range_split region160_166 region166_173
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region148_173 : ∀ i, 148 ≤ i → i < 173 → approveAt i = true := range_split region148_160 region160_173
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region173_179 : ∀ i, 173 ≤ i → i < 179 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 173 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region179_185 : ∀ i, 179 ≤ i → i < 185 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 179 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region173_185 : ∀ i, 173 ≤ i → i < 185 → approveAt i = true := range_split region173_179 region179_185
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region185_191 : ∀ i, 185 ≤ i → i < 191 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 185 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region191_198 : ∀ i, 191 ≤ i → i < 198 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 191 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region185_198 : ∀ i, 185 ≤ i → i < 198 → approveAt i = true := range_split region185_191 region191_198
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region173_198 : ∀ i, 173 ≤ i → i < 198 → approveAt i = true := range_split region173_185 region185_198
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region148_198 : ∀ i, 148 ≤ i → i < 198 → approveAt i = true := range_split region148_173 region173_198
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region99_198 : ∀ i, 99 ≤ i → i < 198 → approveAt i = true := range_split region99_148 region148_198
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_198 : ∀ i, 0 ≤ i → i < 198 → approveAt i = true := range_split region0_99 region99_198
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region198_204 : ∀ i, 198 ≤ i → i < 204 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 198 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region204_210 : ∀ i, 204 ≤ i → i < 210 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 204 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region198_210 : ∀ i, 198 ≤ i → i < 210 → approveAt i = true := range_split region198_204 region204_210
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region210_216 : ∀ i, 210 ≤ i → i < 216 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 210 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region216_222 : ∀ i, 216 ≤ i → i < 222 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 216 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region210_222 : ∀ i, 210 ≤ i → i < 222 → approveAt i = true := range_split region210_216 region216_222
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region198_222 : ∀ i, 198 ≤ i → i < 222 → approveAt i = true := range_split region198_210 region210_222
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region222_228 : ∀ i, 222 ≤ i → i < 228 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 222 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region228_234 : ∀ i, 228 ≤ i → i < 234 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 228 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region222_234 : ∀ i, 222 ≤ i → i < 234 → approveAt i = true := range_split region222_228 region228_234
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region234_240 : ∀ i, 234 ≤ i → i < 240 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 234 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region240_247 : ∀ i, 240 ≤ i → i < 247 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 240 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region234_247 : ∀ i, 234 ≤ i → i < 247 → approveAt i = true := range_split region234_240 region240_247
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region222_247 : ∀ i, 222 ≤ i → i < 247 → approveAt i = true := range_split region222_234 region234_247
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region198_247 : ∀ i, 198 ≤ i → i < 247 → approveAt i = true := range_split region198_222 region222_247
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region247_253 : ∀ i, 247 ≤ i → i < 253 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 247 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region253_259 : ∀ i, 253 ≤ i → i < 259 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 253 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region247_259 : ∀ i, 247 ≤ i → i < 259 → approveAt i = true := range_split region247_253 region253_259
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region259_265 : ∀ i, 259 ≤ i → i < 265 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 259 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region265_272 : ∀ i, 265 ≤ i → i < 272 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 265 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region259_272 : ∀ i, 259 ≤ i → i < 272 → approveAt i = true := range_split region259_265 region265_272
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region247_272 : ∀ i, 247 ≤ i → i < 272 → approveAt i = true := range_split region247_259 region259_272
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region272_278 : ∀ i, 272 ≤ i → i < 278 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 272 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region278_284 : ∀ i, 278 ≤ i → i < 284 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 278 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region272_284 : ∀ i, 272 ≤ i → i < 284 → approveAt i = true := range_split region272_278 region278_284
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region284_290 : ∀ i, 284 ≤ i → i < 290 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 284 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region290_297 : ∀ i, 290 ≤ i → i < 297 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 290 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region284_297 : ∀ i, 284 ≤ i → i < 297 → approveAt i = true := range_split region284_290 region290_297
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region272_297 : ∀ i, 272 ≤ i → i < 297 → approveAt i = true := range_split region272_284 region284_297
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region247_297 : ∀ i, 247 ≤ i → i < 297 → approveAt i = true := range_split region247_272 region272_297
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region198_297 : ∀ i, 198 ≤ i → i < 297 → approveAt i = true := range_split region198_247 region247_297
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region297_303 : ∀ i, 297 ≤ i → i < 303 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 297 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region303_309 : ∀ i, 303 ≤ i → i < 309 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 303 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region297_309 : ∀ i, 297 ≤ i → i < 309 → approveAt i = true := range_split region297_303 region303_309
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region309_315 : ∀ i, 309 ≤ i → i < 315 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 309 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region315_322 : ∀ i, 315 ≤ i → i < 322 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 315 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region309_322 : ∀ i, 309 ≤ i → i < 322 → approveAt i = true := range_split region309_315 region315_322
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region297_322 : ∀ i, 297 ≤ i → i < 322 → approveAt i = true := range_split region297_309 region309_322
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region322_328 : ∀ i, 322 ≤ i → i < 328 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 322 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region328_334 : ∀ i, 328 ≤ i → i < 334 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 328 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region322_334 : ∀ i, 322 ≤ i → i < 334 → approveAt i = true := range_split region322_328 region328_334
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region334_340 : ∀ i, 334 ≤ i → i < 340 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 334 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region340_347 : ∀ i, 340 ≤ i → i < 347 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 340 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region334_347 : ∀ i, 334 ≤ i → i < 347 → approveAt i = true := range_split region334_340 region340_347
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region322_347 : ∀ i, 322 ≤ i → i < 347 → approveAt i = true := range_split region322_334 region334_347
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region297_347 : ∀ i, 297 ≤ i → i < 347 → approveAt i = true := range_split region297_322 region322_347
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region347_353 : ∀ i, 347 ≤ i → i < 353 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 347 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region353_359 : ∀ i, 353 ≤ i → i < 359 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 353 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region347_359 : ∀ i, 347 ≤ i → i < 359 → approveAt i = true := range_split region347_353 region353_359
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region359_365 : ∀ i, 359 ≤ i → i < 365 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 359 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region365_372 : ∀ i, 365 ≤ i → i < 372 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 365 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region359_372 : ∀ i, 359 ≤ i → i < 372 → approveAt i = true := range_split region359_365 region365_372
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region347_372 : ∀ i, 347 ≤ i → i < 372 → approveAt i = true := range_split region347_359 region359_372
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region372_378 : ∀ i, 372 ≤ i → i < 378 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 372 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region378_384 : ∀ i, 378 ≤ i → i < 384 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 378 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region372_384 : ∀ i, 372 ≤ i → i < 384 → approveAt i = true := range_split region372_378 region378_384
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region384_390 : ∀ i, 384 ≤ i → i < 390 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 384 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region390_397 : ∀ i, 390 ≤ i → i < 397 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 390 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region384_397 : ∀ i, 384 ≤ i → i < 397 → approveAt i = true := range_split region384_390 region390_397
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region372_397 : ∀ i, 372 ≤ i → i < 397 → approveAt i = true := range_split region372_384 region384_397
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region347_397 : ∀ i, 347 ≤ i → i < 397 → approveAt i = true := range_split region347_372 region372_397
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region297_397 : ∀ i, 297 ≤ i → i < 397 → approveAt i = true := range_split region297_347 region347_397
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region198_397 : ∀ i, 198 ≤ i → i < 397 → approveAt i = true := range_split region198_297 region297_397
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_397 : ∀ i, 0 ≤ i → i < 397 → approveAt i = true := range_split region0_198 region198_397
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region397_403 : ∀ i, 397 ≤ i → i < 403 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 397 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region403_409 : ∀ i, 403 ≤ i → i < 409 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 403 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region397_409 : ∀ i, 397 ≤ i → i < 409 → approveAt i = true := range_split region397_403 region403_409
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region409_415 : ∀ i, 409 ≤ i → i < 415 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 409 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region415_421 : ∀ i, 415 ≤ i → i < 421 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 415 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region409_421 : ∀ i, 409 ≤ i → i < 421 → approveAt i = true := range_split region409_415 region415_421
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region397_421 : ∀ i, 397 ≤ i → i < 421 → approveAt i = true := range_split region397_409 region409_421
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region421_427 : ∀ i, 421 ≤ i → i < 427 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 421 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region427_433 : ∀ i, 427 ≤ i → i < 433 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 427 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region421_433 : ∀ i, 421 ≤ i → i < 433 → approveAt i = true := range_split region421_427 region427_433
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region433_439 : ∀ i, 433 ≤ i → i < 439 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 433 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region439_446 : ∀ i, 439 ≤ i → i < 446 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 439 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region433_446 : ∀ i, 433 ≤ i → i < 446 → approveAt i = true := range_split region433_439 region439_446
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region421_446 : ∀ i, 421 ≤ i → i < 446 → approveAt i = true := range_split region421_433 region433_446
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region397_446 : ∀ i, 397 ≤ i → i < 446 → approveAt i = true := range_split region397_421 region421_446
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region446_452 : ∀ i, 446 ≤ i → i < 452 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 446 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region452_458 : ∀ i, 452 ≤ i → i < 458 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 452 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region446_458 : ∀ i, 446 ≤ i → i < 458 → approveAt i = true := range_split region446_452 region452_458
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region458_464 : ∀ i, 458 ≤ i → i < 464 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 458 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region464_471 : ∀ i, 464 ≤ i → i < 471 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 464 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region458_471 : ∀ i, 458 ≤ i → i < 471 → approveAt i = true := range_split region458_464 region464_471
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region446_471 : ∀ i, 446 ≤ i → i < 471 → approveAt i = true := range_split region446_458 region458_471
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region471_477 : ∀ i, 471 ≤ i → i < 477 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 471 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region477_483 : ∀ i, 477 ≤ i → i < 483 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 477 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region471_483 : ∀ i, 471 ≤ i → i < 483 → approveAt i = true := range_split region471_477 region477_483
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region483_489 : ∀ i, 483 ≤ i → i < 489 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 483 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region489_496 : ∀ i, 489 ≤ i → i < 496 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 489 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region483_496 : ∀ i, 483 ≤ i → i < 496 → approveAt i = true := range_split region483_489 region489_496
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region471_496 : ∀ i, 471 ≤ i → i < 496 → approveAt i = true := range_split region471_483 region483_496
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region446_496 : ∀ i, 446 ≤ i → i < 496 → approveAt i = true := range_split region446_471 region471_496
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region397_496 : ∀ i, 397 ≤ i → i < 496 → approveAt i = true := range_split region397_446 region446_496
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region496_502 : ∀ i, 496 ≤ i → i < 502 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 496 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region502_508 : ∀ i, 502 ≤ i → i < 508 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 502 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region496_508 : ∀ i, 496 ≤ i → i < 508 → approveAt i = true := range_split region496_502 region502_508
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region508_514 : ∀ i, 508 ≤ i → i < 514 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 508 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region514_521 : ∀ i, 514 ≤ i → i < 521 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 514 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region508_521 : ∀ i, 508 ≤ i → i < 521 → approveAt i = true := range_split region508_514 region514_521
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region496_521 : ∀ i, 496 ≤ i → i < 521 → approveAt i = true := range_split region496_508 region508_521
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region521_527 : ∀ i, 521 ≤ i → i < 527 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 521 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region527_533 : ∀ i, 527 ≤ i → i < 533 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 527 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region521_533 : ∀ i, 521 ≤ i → i < 533 → approveAt i = true := range_split region521_527 region527_533
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region533_539 : ∀ i, 533 ≤ i → i < 539 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 533 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region539_546 : ∀ i, 539 ≤ i → i < 546 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 539 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region533_546 : ∀ i, 533 ≤ i → i < 546 → approveAt i = true := range_split region533_539 region539_546
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region521_546 : ∀ i, 521 ≤ i → i < 546 → approveAt i = true := range_split region521_533 region533_546
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region496_546 : ∀ i, 496 ≤ i → i < 546 → approveAt i = true := range_split region496_521 region521_546
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region546_552 : ∀ i, 546 ≤ i → i < 552 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 546 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region552_558 : ∀ i, 552 ≤ i → i < 558 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 552 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region546_558 : ∀ i, 546 ≤ i → i < 558 → approveAt i = true := range_split region546_552 region552_558
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region558_564 : ∀ i, 558 ≤ i → i < 564 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 558 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region564_571 : ∀ i, 564 ≤ i → i < 571 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 564 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region558_571 : ∀ i, 558 ≤ i → i < 571 → approveAt i = true := range_split region558_564 region564_571
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region546_571 : ∀ i, 546 ≤ i → i < 571 → approveAt i = true := range_split region546_558 region558_571
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region571_577 : ∀ i, 571 ≤ i → i < 577 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 571 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region577_583 : ∀ i, 577 ≤ i → i < 583 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 577 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region571_583 : ∀ i, 571 ≤ i → i < 583 → approveAt i = true := range_split region571_577 region577_583
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region583_589 : ∀ i, 583 ≤ i → i < 589 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 583 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region589_596 : ∀ i, 589 ≤ i → i < 596 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 589 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region583_596 : ∀ i, 583 ≤ i → i < 596 → approveAt i = true := range_split region583_589 region589_596
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region571_596 : ∀ i, 571 ≤ i → i < 596 → approveAt i = true := range_split region571_583 region583_596
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region546_596 : ∀ i, 546 ≤ i → i < 596 → approveAt i = true := range_split region546_571 region571_596
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region496_596 : ∀ i, 496 ≤ i → i < 596 → approveAt i = true := range_split region496_546 region546_596
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region397_596 : ∀ i, 397 ≤ i → i < 596 → approveAt i = true := range_split region397_496 region496_596
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region596_602 : ∀ i, 596 ≤ i → i < 602 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 596 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region602_608 : ∀ i, 602 ≤ i → i < 608 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 602 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region596_608 : ∀ i, 596 ≤ i → i < 608 → approveAt i = true := range_split region596_602 region602_608
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region608_614 : ∀ i, 608 ≤ i → i < 614 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 608 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region614_620 : ∀ i, 614 ≤ i → i < 620 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 614 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region608_620 : ∀ i, 608 ≤ i → i < 620 → approveAt i = true := range_split region608_614 region614_620
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region596_620 : ∀ i, 596 ≤ i → i < 620 → approveAt i = true := range_split region596_608 region608_620
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region620_626 : ∀ i, 620 ≤ i → i < 626 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 620 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region626_632 : ∀ i, 626 ≤ i → i < 632 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 626 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region620_632 : ∀ i, 620 ≤ i → i < 632 → approveAt i = true := range_split region620_626 region626_632
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region632_638 : ∀ i, 632 ≤ i → i < 638 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 632 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region638_645 : ∀ i, 638 ≤ i → i < 645 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 638 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region632_645 : ∀ i, 632 ≤ i → i < 645 → approveAt i = true := range_split region632_638 region638_645
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region620_645 : ∀ i, 620 ≤ i → i < 645 → approveAt i = true := range_split region620_632 region632_645
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region596_645 : ∀ i, 596 ≤ i → i < 645 → approveAt i = true := range_split region596_620 region620_645
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region645_651 : ∀ i, 645 ≤ i → i < 651 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 645 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region651_657 : ∀ i, 651 ≤ i → i < 657 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 651 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region645_657 : ∀ i, 645 ≤ i → i < 657 → approveAt i = true := range_split region645_651 region651_657
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region657_663 : ∀ i, 657 ≤ i → i < 663 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 657 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region663_670 : ∀ i, 663 ≤ i → i < 670 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 663 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region657_670 : ∀ i, 657 ≤ i → i < 670 → approveAt i = true := range_split region657_663 region663_670
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region645_670 : ∀ i, 645 ≤ i → i < 670 → approveAt i = true := range_split region645_657 region657_670
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region670_676 : ∀ i, 670 ≤ i → i < 676 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 670 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region676_682 : ∀ i, 676 ≤ i → i < 682 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 676 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region670_682 : ∀ i, 670 ≤ i → i < 682 → approveAt i = true := range_split region670_676 region676_682
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region682_688 : ∀ i, 682 ≤ i → i < 688 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 682 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region688_695 : ∀ i, 688 ≤ i → i < 695 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 688 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region682_695 : ∀ i, 682 ≤ i → i < 695 → approveAt i = true := range_split region682_688 region688_695
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region670_695 : ∀ i, 670 ≤ i → i < 695 → approveAt i = true := range_split region670_682 region682_695
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region645_695 : ∀ i, 645 ≤ i → i < 695 → approveAt i = true := range_split region645_670 region670_695
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region596_695 : ∀ i, 596 ≤ i → i < 695 → approveAt i = true := range_split region596_645 region645_695
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region695_701 : ∀ i, 695 ≤ i → i < 701 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 695 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region701_707 : ∀ i, 701 ≤ i → i < 707 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 701 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region695_707 : ∀ i, 695 ≤ i → i < 707 → approveAt i = true := range_split region695_701 region701_707
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region707_713 : ∀ i, 707 ≤ i → i < 713 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 707 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region713_720 : ∀ i, 713 ≤ i → i < 720 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 713 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region707_720 : ∀ i, 707 ≤ i → i < 720 → approveAt i = true := range_split region707_713 region713_720
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region695_720 : ∀ i, 695 ≤ i → i < 720 → approveAt i = true := range_split region695_707 region707_720
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region720_726 : ∀ i, 720 ≤ i → i < 726 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 720 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region726_732 : ∀ i, 726 ≤ i → i < 732 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 726 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region720_732 : ∀ i, 720 ≤ i → i < 732 → approveAt i = true := range_split region720_726 region726_732
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region732_738 : ∀ i, 732 ≤ i → i < 738 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 732 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region738_745 : ∀ i, 738 ≤ i → i < 745 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 738 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region732_745 : ∀ i, 732 ≤ i → i < 745 → approveAt i = true := range_split region732_738 region738_745
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region720_745 : ∀ i, 720 ≤ i → i < 745 → approveAt i = true := range_split region720_732 region732_745
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region695_745 : ∀ i, 695 ≤ i → i < 745 → approveAt i = true := range_split region695_720 region720_745
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region745_751 : ∀ i, 745 ≤ i → i < 751 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 745 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region751_757 : ∀ i, 751 ≤ i → i < 757 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 751 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region745_757 : ∀ i, 745 ≤ i → i < 757 → approveAt i = true := range_split region745_751 region751_757
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region757_763 : ∀ i, 757 ≤ i → i < 763 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 757 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region763_770 : ∀ i, 763 ≤ i → i < 770 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 763 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region757_770 : ∀ i, 757 ≤ i → i < 770 → approveAt i = true := range_split region757_763 region763_770
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region745_770 : ∀ i, 745 ≤ i → i < 770 → approveAt i = true := range_split region745_757 region757_770
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region770_776 : ∀ i, 770 ≤ i → i < 776 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 770 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region776_782 : ∀ i, 776 ≤ i → i < 782 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 776 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region770_782 : ∀ i, 770 ≤ i → i < 782 → approveAt i = true := range_split region770_776 region776_782
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region782_788 : ∀ i, 782 ≤ i → i < 788 → approveAt i = true := span_ok (by decide +kernel : span approveAt 6 782 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region788_795 : ∀ i, 788 ≤ i → i < 795 → approveAt i = true := span_ok (by decide +kernel : span approveAt 7 788 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region782_795 : ∀ i, 782 ≤ i → i < 795 → approveAt i = true := range_split region782_788 region788_795
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region770_795 : ∀ i, 770 ≤ i → i < 795 → approveAt i = true := range_split region770_782 region782_795
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region745_795 : ∀ i, 745 ≤ i → i < 795 → approveAt i = true := range_split region745_770 region770_795
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region695_795 : ∀ i, 695 ≤ i → i < 795 → approveAt i = true := range_split region695_745 region745_795
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region596_795 : ∀ i, 596 ≤ i → i < 795 → approveAt i = true := range_split region596_695 region695_795
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region397_795 : ∀ i, 397 ≤ i → i < 795 → approveAt i = true := range_split region397_596 region596_795
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_795 : ∀ i, 0 ≤ i → i < 795 → approveAt i = true := range_split region0_397 region397_795
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem approved (j : Fin 795) : essentialCheck 127 8 (((rep j).map (labelWire rw cw)).map (· &&& domain 127)) = true := region0_795 j.val (Nat.zero_le _) j.isLt

def rowBanks : List (List M) := [[3,12,21,26],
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
def colBanks : List (List M) := [[1,4,10,18],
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
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def mappedOK (r c : List M) (v : Nat) := (rootLabels r c).all (fun t => (rep (Fin.ofNat 795 (v/2))).contains (labelMove (Fin.ofNat 2 v) t))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map0 : List Nat := [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK0 : zipOK (mappedOK [3,12,21,26]) colBanks map0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map1 : List Nat := [1,7,13,3,15,17,5,9,11,21,19,35,37,39,41,49,51,23,25,27,29,43,53,55,31,33,45,47,57,63,69,59,71,73,61,65,67,81,83,87,75,77,89,79,85,95,101,91,103,105,93,97,99]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK1 : zipOK (mappedOK [3,12,22,25]) colBanks map1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map2 : List Nat := [106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK2 : zipOK (mappedOK [3,13,20,26]) colBanks map2 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map3 : List Nat := [107,113,119,109,121,123,111,115,117,127,125,141,143,145,147,155,157,129,131,133,135,149,159,161,137,139,151,153,163,169,175,165,177,179,167,171,173,187,189,193,181,183,195,185,191,201,207,197,209,211,199,203,205]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK3 : zipOK (mappedOK [3,13,22,24]) colBanks map3 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map4 : List Nat := [212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288,290,292,294,296,298,300,302,304,306,308,310,312,314,316]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK4 : zipOK (mappedOK [3,14,20,25]) colBanks map4 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map5 : List Nat := [213,219,225,215,227,229,217,221,223,233,231,247,249,251,253,261,263,235,237,239,241,255,265,267,243,245,257,259,269,275,281,271,283,285,273,277,279,293,295,299,287,289,301,291,297,307,313,303,315,317,305,309,311]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK5 : zipOK (mappedOK [3,14,21,24]) colBanks map5 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map6 : List Nat := [318,320,322,324,326,328,330,332,334,336,338,340,342,344,346,348,350,352,354,356,358,360,362,364,366,368,370,372,374,376,378,380,382,384,386,388,390,392,394,396,398,400,402,404,406,408,410,412,414,416,418,420,422]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK6 : zipOK (mappedOK [5,10,19,28]) colBanks map6 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map7 : List Nat := [424,426,428,430,432,434,436,438,440,442,444,446,448,450,452,454,456,458,460,462,464,466,468,470,472,474,476,478,480,482,484,486,488,490,492,494,496,498,500,502,504,506,508,510,512,514,516,518,520,522,524,526,528]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK7 : zipOK (mappedOK [5,10,22,25]) colBanks map7 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map8 : List Nat := [530,532,534,536,538,540,542,544,546,548,550,552,554,556,558,560,562,564,566,568,570,572,574,576,578,580,582,584,586,588,590,592,594,596,598,600,602,604,606,608,610,612,614,616,618,620,622,624,626,628,630,632,634]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK8 : zipOK (mappedOK [5,11,18,28]) colBanks map8 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map9 : List Nat := [636,638,640,642,644,646,648,650,652,654,656,658,660,662,664,666,668,670,672,674,676,678,680,682,684,686,688,690,692,694,696,698,700,702,704,706,708,710,712,714,716,718,720,722,724,726,728,730,732,734,736,738,740]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK9 : zipOK (mappedOK [5,11,22,24]) colBanks map9 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map10 : List Nat := [742,744,746,748,750,752,754,756,758,760,762,764,766,768,770,772,774,776,778,780,782,784,786,788,790,792,794,796,798,800,802,804,806,808,810,812,814,816,818,820,822,824,826,828,830,832,834,836,838,840,842,844,846]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK10 : zipOK (mappedOK [5,14,18,25]) colBanks map10 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map11 : List Nat := [848,850,852,854,856,858,860,862,864,866,868,870,872,874,876,878,880,882,884,886,888,890,892,894,896,898,900,902,904,906,908,910,912,914,916,918,920,922,924,926,928,930,932,934,936,938,940,942,944,946,948,950,952]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK11 : zipOK (mappedOK [5,14,19,24]) colBanks map11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map12 : List Nat := [319,325,331,321,333,335,323,327,329,339,337,353,355,357,359,367,369,341,343,345,347,361,371,373,349,351,363,365,375,381,387,377,389,391,379,383,385,399,401,405,393,395,407,397,403,413,419,409,421,423,411,415,417]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK12 : zipOK (mappedOK [6,9,19,28]) colBanks map12 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map13 : List Nat := [425,431,437,427,439,441,429,433,435,445,443,459,461,463,465,473,475,447,449,451,453,467,477,479,455,457,469,471,481,487,493,483,495,497,485,489,491,505,507,511,499,501,513,503,509,519,525,515,527,529,517,521,523]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK13 : zipOK (mappedOK [6,9,21,26]) colBanks map13 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map14 : List Nat := [954,956,958,960,962,964,966,968,970,972,974,976,978,980,982,984,986,988,990,992,994,996,998,1000,1002,1004,1006,1008,1010,1012,1014,1016,1018,1020,1022,1024,1026,1028,1030,1032,1034,1036,1038,1040,1042,1044,1046,1048,1050,1052,1054,1056,1058]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK14 : zipOK (mappedOK [6,11,17,28]) colBanks map14 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map15 : List Nat := [1060,1062,1064,1066,1068,1070,1072,1074,1076,1078,1080,1082,1084,1086,1088,1090,1092,1094,1096,1098,1100,1102,1104,1106,1108,1110,1112,1114,1116,1118,1120,1122,1124,1126,1128,1130,1132,1134,1136,1138,1140,1142,1144,1146,1148,1150,1152,1154,1156,1158,1160,1162,1164]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK15 : zipOK (mappedOK [6,11,21,24]) colBanks map15 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map16 : List Nat := [1166,1168,1170,1172,1174,1176,1178,1180,1182,1184,1186,1188,1190,1192,1194,1196,1198,1200,1202,1204,1206,1208,1210,1212,1214,1216,1218,1220,1222,1224,1226,1228,1230,1232,1234,1236,1238,1240,1242,1244,1246,1248,1250,1252,1254,1256,1258,1260,1262,1264,1266,1268,1270]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK16 : zipOK (mappedOK [6,13,17,26]) colBanks map16 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map17 : List Nat := [1272,1274,1276,1278,1280,1282,1284,1286,1288,1290,1292,1294,1296,1298,1300,1302,1304,1306,1308,1310,1312,1314,1316,1318,1320,1322,1324,1326,1328,1330,1332,1334,1336,1338,1340,1342,1344,1346,1348,1350,1352,1354,1356,1358,1360,1362,1364,1366,1368,1370,1372,1374,1376]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK17 : zipOK (mappedOK [6,13,19,24]) colBanks map17 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map18 : List Nat := [531,537,543,533,545,547,535,539,541,551,549,565,567,569,571,579,581,553,555,557,559,573,583,585,561,563,575,577,587,593,599,589,601,603,591,595,597,611,613,617,605,607,619,609,615,625,631,621,633,635,623,627,629]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK18 : zipOK (mappedOK [7,9,18,28]) colBanks map18 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map19 : List Nat := [637,643,649,639,651,653,641,645,647,657,655,671,673,675,677,685,687,659,661,663,665,679,689,691,667,669,681,683,693,699,705,695,707,709,697,701,703,717,719,723,711,713,725,715,721,731,737,727,739,741,729,733,735]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK19 : zipOK (mappedOK [7,9,20,26]) colBanks map19 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map20 : List Nat := [955,961,967,957,969,971,959,963,965,975,973,989,991,993,995,1003,1005,977,979,981,983,997,1007,1009,985,987,999,1001,1011,1017,1023,1013,1025,1027,1015,1019,1021,1035,1037,1041,1029,1031,1043,1033,1039,1049,1055,1045,1057,1059,1047,1051,1053]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK20 : zipOK (mappedOK [7,10,17,28]) colBanks map20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map21 : List Nat := [1061,1067,1073,1063,1075,1077,1065,1069,1071,1081,1079,1095,1097,1099,1101,1109,1111,1083,1085,1087,1089,1103,1113,1115,1091,1093,1105,1107,1117,1123,1129,1119,1131,1133,1121,1125,1127,1141,1143,1147,1135,1137,1149,1139,1145,1155,1161,1151,1163,1165,1153,1157,1159]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK21 : zipOK (mappedOK [7,10,20,25]) colBanks map21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map22 : List Nat := [1378,1380,1382,1384,1386,1388,1390,1392,1394,1396,1398,1400,1402,1404,1406,1408,1410,1412,1414,1416,1418,1420,1422,1424,1426,1428,1430,1432,1434,1436,1438,1440,1442,1444,1446,1448,1450,1452,1454,1456,1458,1460,1462,1464,1466,1468,1470,1472,1474,1476,1478,1480,1482]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK22 : zipOK (mappedOK [7,12,17,26]) colBanks map22 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map23 : List Nat := [1484,1486,1488,1490,1492,1494,1496,1498,1500,1502,1504,1506,1508,1510,1512,1514,1516,1518,1520,1522,1524,1526,1528,1530,1532,1534,1536,1538,1540,1542,1544,1546,1548,1550,1552,1554,1556,1558,1560,1562,1564,1566,1568,1570,1572,1574,1576,1578,1580,1582,1584,1586,1588]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK23 : zipOK (mappedOK [7,12,18,25]) colBanks map23 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map24 : List Nat := [743,749,755,745,757,759,747,751,753,763,761,777,779,781,783,791,793,765,767,769,771,785,795,797,773,775,787,789,799,805,811,801,813,815,803,807,809,823,825,829,817,819,831,821,827,837,843,833,845,847,835,839,841]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK24 : zipOK (mappedOK [9,14,18,21]) colBanks map24 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map25 : List Nat := [849,855,861,851,863,865,853,857,859,869,867,883,885,887,889,897,899,871,873,875,877,891,901,903,879,881,893,895,905,911,917,907,919,921,909,913,915,929,931,935,923,925,937,927,933,943,949,939,951,953,941,945,947]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK25 : zipOK (mappedOK [9,14,19,20]) colBanks map25 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map26 : List Nat := [1167,1173,1179,1169,1181,1183,1171,1175,1177,1187,1185,1201,1203,1205,1207,1215,1217,1189,1191,1193,1195,1209,1219,1221,1197,1199,1211,1213,1223,1229,1235,1225,1237,1239,1227,1231,1233,1247,1249,1253,1241,1243,1255,1245,1251,1261,1267,1257,1269,1271,1259,1263,1265]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK26 : zipOK (mappedOK [10,13,17,22]) colBanks map26 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map27 : List Nat := [1273,1279,1285,1275,1287,1289,1277,1281,1283,1293,1291,1307,1309,1311,1313,1321,1323,1295,1297,1299,1301,1315,1325,1327,1303,1305,1317,1319,1329,1335,1341,1331,1343,1345,1333,1337,1339,1353,1355,1359,1347,1349,1361,1351,1357,1367,1373,1363,1375,1377,1365,1369,1371]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK27 : zipOK (mappedOK [10,13,19,20]) colBanks map27 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map28 : List Nat := [1379,1385,1391,1381,1393,1395,1383,1387,1389,1399,1397,1413,1415,1417,1419,1427,1429,1401,1403,1405,1407,1421,1431,1433,1409,1411,1423,1425,1435,1441,1447,1437,1449,1451,1439,1443,1445,1459,1461,1465,1453,1455,1467,1457,1463,1473,1479,1469,1481,1483,1471,1475,1477]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK28 : zipOK (mappedOK [11,12,17,22]) colBanks map28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map29 : List Nat := [1485,1491,1497,1487,1499,1501,1489,1493,1495,1505,1503,1519,1521,1523,1525,1533,1535,1507,1509,1511,1513,1527,1537,1539,1515,1517,1529,1531,1541,1547,1553,1543,1555,1557,1545,1549,1551,1565,1567,1571,1559,1561,1573,1563,1569,1579,1585,1575,1587,1589,1577,1581,1583]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK29 : zipOK (mappedOK [11,12,18,21]) colBanks map29 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def allMaps := [map0,map1,map2,map3,map4,map5,map6,map7,map8,map9,map10,map11,map12,map13,map14,map15,map16,map17,map18,map19,map20,map21,map22,map23,map24,map25,map26,map27,map28,map29]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK : zipOK (fun r v => zipOK (mappedOK r) colBanks v) rowBanks allMaps = true := by
  simp only [rowBanks,allMaps,zipOK,mapsOK0,mapsOK1,mapsOK2,mapsOK3,mapsOK4,mapsOK5,mapsOK6,mapsOK7,mapsOK8,mapsOK9,mapsOK10,mapsOK11,mapsOK12,mapsOK13,mapsOK14,mapsOK15,mapsOK16,mapsOK17,mapsOK18,mapsOK19,mapsOK20,mapsOK21,mapsOK22,mapsOK23,mapsOK24,mapsOK25,mapsOK26,mapsOK27,mapsOK28,mapsOK29,Bool.true_and]
theorem slackEight (r : List M) (hr : r ∈ rowBanks) (c : List M) (hc : c ∈ colBanks)
    (P : Finset Tab) (rt : Route (decode 27998371) 8 P) (cov : covers P r.toFinset c.toFinset) : False := by
  obtain ⟨v,_,hv⟩ := zip_sound mapsOK r hr
  obtain ⟨code,_,ok⟩ := zip_sound hv c hc
  exact deny_relabel pointMove labelMove inv labelInv rep rw cw sampleCells sampleLen fitR fitC fitT
    (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) approved rt cov
    (Fin.ofNat 2 code) (Fin.ofNat 795 (code/2)) ok

end SlackWork

private theorem slackEight : ∀ r ∈ rowBanks, ∀ c ∈ colBanks, deniesQuartets 27998371 r c := by
  intro r hr c hc P rt cov _
  exact SlackWork.slackEight r hr c hc P rt cov

end PEqualNP.Outside.L_meta_69736_aux

open PEqualNP.Outside.L_meta_69736_aux

namespace PEqualNP.Outside.L_meta_69736_aux
private theorem transportBase :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 27998371 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs, len, out⟩
  exact applyEight slackEight gs len out

private def moveBoard (sw : Bool) (r c : Fin 5 → Fin 5) (p : Cell) : Cell :=
  if sw then (r p.2,c p.1) else (r p.1,c p.2)
private def pullTable (neg : Bool) (phi : Cell → Cell) (u : Tab) : Tab :=
  if neg then (phi ⁻¹' u)ᶜ else phi ⁻¹' u
private def pullGate (neg : Bool) (phi : Cell → Cell) (g : G) : G :=
  (pullTable neg phi g.1,pullTable neg phi g.2.1,if neg then !g.2.2 else g.2.2)
private theorem value_pull (neg : Bool) (phi : Cell → Cell) (g : G) :
    value (pullGate neg phi g) = pullTable neg phi (value g) := by
  rcases g with ⟨a,b,op⟩
  cases neg <;> cases op <;> ext p <;> simp [value,pullGate,pullTable] <;> tauto
private theorem keeps_free (neg sw : Bool) (r c : Fin 5 → Fin 5) (u : Tab) (h : u ∈ free) :
    pullTable neg (moveBoard sw r c) u ∈ free := by
  rcases h with ⟨a,rfl⟩|⟨a,rfl⟩
  all_goals
    cases neg <;> cases sw <;>
      first | exact Or.inl ⟨r ⁻¹' a,rfl⟩ | exact Or.inr ⟨r ⁻¹' a,rfl⟩
            | exact Or.inl ⟨c ⁻¹' a,rfl⟩ | exact Or.inr ⟨c ⁻¹' a,rfl⟩
            | exact Or.inl ⟨(r ⁻¹' a)ᶜ,rfl⟩ | exact Or.inr ⟨(r ⁻¹' a)ᶜ,rfl⟩
            | exact Or.inl ⟨(c ⁻¹' a)ᶜ,rfl⟩ | exact Or.inr ⟨(c ⁻¹' a)ᶜ,rfl⟩
private theorem pulls_fold (neg : Bool) (phi : Cell → Cell) (gs : List G) (A B : Set Tab)
    (available : ∀ u ∈ A, pullTable neg phi u ∈ B) :
    ∀ u ∈ gs.foldl step A, pullTable neg phi u ∈ (gs.map (pullGate neg phi)).foldl step B := by
  induction gs generalizing A B with
  | nil => exact available
  | cons g gs ih =>
    apply ih (step A g) (step B (pullGate neg phi g))
    intro u hu
    rcases hu with old|⟨ha,hb,rfl⟩
    · exact Or.inl (available _ old)
    · exact Or.inr ⟨available _ ha,available _ hb,(value_pull neg phi g).symm⟩

private def rowMove (i : Fin 5) : Fin 5 := (#[4,0,1,2,3] : Array (Fin 5))[i.val]!

private def colMove (i : Fin 5) : Fin 5 := (#[1,0,4,3,2] : Array (Fin 5))[i.val]!

private theorem tableBits : ∀ p : Cell, (!(table 29994177 (moveBoard true rowMove colMove p))) = table 27998371 p := by decide +kernel
private theorem tablePull : pullTable true (moveBoard true rowMove colMove) (decode 29994177) = decode 27998371 := by
  ext p
  have e := tableBits p
  change ¬ ((table 29994177 (moveBoard true rowMove colMove p)) = true) ↔ table 27998371 p = true
  cases h : table 29994177 (moveBoard true rowMove colMove p) <;> simp_all
end PEqualNP.Outside.L_meta_69736_aux
open PEqualNP.Outside.L_meta_69736_aux
theorem PEqualNP.Outside.L_meta_69736 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29994177 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,result⟩
  apply transportBase
  refine ⟨gs.map (pullGate true (moveBoard true rowMove colMove)),by simpa using len,?_⟩
  change decode 27998371 ∈ (gs.map _).foldl step free
  rw [← tablePull]
  exact pulls_fold true (moveBoard true rowMove colMove) gs free free
    (keeps_free true true rowMove colMove) (decode 29994177) result
