import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61429_aux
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
[5,6,8,16],
[5,10,18,28],
[5,10,19,28],
[5,10,22,24],
[5,10,22,25],
[5,11,18,28],
[5,11,22,24],
[5,14,18,24],
[5,14,18,25],
[5,14,19,24],
[5,14,22,24],
[5,14,22,25],
[5,14,23,24],
[5,15,22,24],
[6,9,17,28],
[6,9,19,28],
[6,9,21,24],
[6,9,21,26],
[6,11,17,28],
[6,11,21,24],
[6,13,17,24],
[6,13,17,26],
[6,13,19,24],
[6,13,21,24],
[6,13,21,26],
[6,13,23,24],
[6,15,21,24],
[7,9,18,28],
[7,9,20,26],
[7,10,17,28],
[7,10,20,25],
[7,12,17,26],
[7,12,18,25],
[7,12,21,26],
[7,12,22,25],
[7,13,20,26],
[7,13,22,24],
[7,14,20,25],
[7,14,21,24],
[9,14,18,21],
[9,14,19,20],
[10,13,17,22],
[10,13,19,20],
[11,12,17,22],
[11,12,18,21],
[13,14,23,24],
[15,21,22,24]]

private def cols : List (List M) :=
[[1,2,12,20],
[3,9,14,20],
[3,10,13,20],
[3,12,17,22],
[3,12,18,21],
[3,12,21,22],
[3,12,21,26],
[3,12,21,30],
[3,12,22,25],
[3,12,22,29],
[3,13,14,20],
[3,13,20,26],
[3,13,20,30],
[3,13,21,30],
[3,13,22,24],
[3,13,22,28],
[3,14,20,25],
[3,14,20,29],
[3,14,21,24],
[3,14,21,28],
[3,14,22,29],
[5,10,19,28],
[5,10,22,25],
[5,11,18,28],
[5,11,22,24],
[5,11,22,28],
[5,14,18,25],
[5,14,19,24],
[5,14,19,28],
[6,9,19,28],
[6,9,21,26],
[6,11,17,28],
[6,11,21,24],
[6,11,21,28],
[6,13,17,26],
[6,13,19,24],
[6,13,19,28],
[7,9,10,20],
[7,9,18,28],
[7,9,20,26],
[7,10,17,28],
[7,10,20,25],
[7,12,17,18],
[7,12,17,26],
[7,12,18,25],
[9,14,18,21],
[9,14,19,20],
[10,13,17,22],
[10,13,19,20],
[11,12,17,22],
[11,12,18,21],
[11,12,21,22],
[13,14,19,20]]

private def grid : List (List Nat) :=
[[35306581,45841425,163927900,45857050,45857100,45857050,45857100,45857050,45857050,45857050,45841425,45841475,45841425,45825800,45841425,45841425,45857050,45857050,45857050,45857050,45857050,70935475,63896650,145825850,145825800,145825800,63896650,245825800,245825800,245841425,113974775,145857050,145857050,145857050,163974775,245841425,245841425,113943525,95841475,95841475,95935475,313943525,95857100,95857100,95857100,113974775,245841425,163974775,163974775,145857050,145857100,145857050,245841425],
[22338450,47403925,47400950,47419550,47419600,47419550,47419600,47419550,47419550,47419550,47403925,47403975,47403925,47388300,47403925,47403925,47419550,47419550,47419550,47419550,47419550,72494700,72338450,147388350,147388300,147388300,72494700,247388300,247388300,247403925,272322825,147419550,147419550,147419550,222322825,247403925,247403925,97400950,97403975,97403975,97494700,97416575,97419600,97419600,97419600,272479075,247403925,222322825,247400950,147419550,147419600,147419550,247403925],
[35306581,42713300,42713325,42728925,264005525,42728925,42728950,42728925,42728925,42728925,42713300,42713325,42713300,42697675,42713300,42713300,42728925,42728925,42728925,42728925,42728925,242697700,63896025,67791825,142697675,142697675,63896025,242697675,242697675,242713300,113974150,142728925,142728925,142728925,163974150,242713300,242713300,92713325,92791825,92713325,92728950,92728950,214021150,92728950,314021150,113974150,242713300,163974150,242713325,142728925,264036775,142728925,242713300],
[21164410,42710175,46146931,42725800,264005525,42725800,264005525,42725800,42725800,42725800,42710175,46162556,42710175,42694550,42710175,42710175,42725800,42725800,42725800,42725800,42725800,67807450,63896150,67791825,142694550,142694550,63896150,242694550,242694550,242710175,264036775,142725800,142725800,142725800,163896150,242710175,242710175,126440381,92791825,326440381,92807450,126440381,214021150,214021150,314021150,264036775,242710175,163896150,246146931,142725800,264036775,142725800,242710175],
[22338450,47400800,47400825,47416425,272447825,47416425,47416450,47416425,47416425,47416425,47400800,47400825,47400800,47385175,47400800,47400800,47416425,47416425,47416425,47416425,47416425,247385200,72338450,72479075,147385175,147385175,72494700,247385175,247385175,247400800,272322825,147416425,147416425,147416425,222322825,247400800,247400800,97400825,97479075,97400825,97416450,97416450,97494700,97416450,97494700,272479075,247400800,222322825,247400825,147416425,272479075,147416425,247400800],
[18040035,45835175,163927900,45850800,43037556,45850800,43037556,45850800,45850800,45850800,45835175,163927900,45835175,45819550,45835175,45835175,45850800,45850800,45850800,45850800,45850800,70935475,63896650,70919850,145819550,145819550,63896650,245819550,245819550,245835175,113974775,145850800,145850800,145850800,163974775,245835175,245835175,113943525,95919850,113943525,95935475,313943525,226518006,326518006,226518006,113974775,245835175,163974775,163974775,145850800,143037556,145850800,245835175],
[152251012,39587050,39899431,39602675,39915056,39602675,39915056,39602675,39602675,39602675,39587050,39915056,39587050,39571425,39587050,39587050,39602675,39602675,39602675,39602675,39602675,239899431,65066037,139915056,139571425,139571425,65050412,239571425,239571425,239587050,77172887,139602675,139602675,139602675,77157262,239587050,239587050,90697592,90697592,90697592,90775842,90697592,93810122,93810122,93810122,177251012,239587050,277157262,239899431,139602675,139915056,139602675,239587050],
[29059081,114712275,164712275,214790525,264790525,264790525,264790525,264790525,314790525,364790525,164712275,164712275,164712275,41559081,164634150,41480956,314712275,364712275,264634150,41543456,364712275,241543456,64681025,229043456,64665400,279043456,64681025,64681025,241543456,79137206,114759150,79121581,264665400,79043456,164759150,164681025,79137206,114727900,91637206,114727900,91621581,314727900,214806150,214806150,314806150,114759150,114759150,164759150,164759150,214821775,264821775,264821775,164759150],
[29059081,114712275,164712275,214790525,264790525,264790525,264790525,264790525,314790525,364790525,164712275,164712275,164712275,41559081,164634150,41480956,314712275,364712275,264634150,41543456,364712275,241543456,64681025,229043456,64665400,279043456,64681025,64681025,241543456,79137206,114759150,79121581,264665400,79043456,164759150,164681025,79137206,114727900,91637206,114727900,91621581,314727900,214806150,214806150,314806150,114759150,114759150,164759150,164759150,214821775,264821775,264821775,164759150],
[27102636,39587050,46148806,39602675,264790525,39602675,264790525,39602675,39602675,39602675,39587050,46164431,39587050,39571425,39587050,39587050,39602675,39602675,39602675,39602675,39602675,246148806,64681150,146164431,139571425,139571425,64681150,239571425,239571425,239587050,264821775,139602675,139602675,139602675,164681150,239587050,239587050,96311731,96327356,96327356,96311731,96311731,214806150,214806150,314806150,264821775,239587050,164681150,246148806,139602675,264821775,139602675,239587050],
[27102636,39587050,41465056,39602675,264790525,39602675,264790525,39602675,39602675,39602675,39587050,41480681,39587050,39571425,39587050,39587050,39602675,39602675,39602675,39602675,39602675,241465056,64681150,141480681,139571425,139571425,64681150,239571425,239571425,239587050,264821775,139602675,139602675,139602675,164681150,239587050,239587050,91465081,91480706,91480706,96155106,91465081,214806150,214806150,314806150,264821775,239587050,164681150,241465056,139602675,264821775,139602675,239587050],
[29449706,114711650,164711650,214789900,264789900,264789900,264789900,264789900,314789900,364789900,164711650,164711650,164711650,41949706,164633525,41871581,314711650,364711650,264633525,41934081,364711650,241934081,64680400,229434081,64664775,279434081,64680400,64680400,241934081,79527831,114758525,79512206,264664775,79434081,164758525,164680400,79527831,114727275,92027831,114727275,92012206,314727275,214805525,214805525,314805525,114758525,114758525,164758525,164758525,214821150,264821150,264821150,164758525],
[27102636,39586425,46148806,39602050,264789900,39602050,264789900,39602050,39602050,39602050,39586425,46164431,39586425,39570800,39586425,39586425,39602050,39602050,39602050,39602050,39602050,246148806,64680525,146164431,139570800,139570800,64680525,239570800,239570800,239586425,264821150,139602050,139602050,139602050,164680525,239586425,239586425,96311731,96327356,96327356,96311731,96311731,214805525,214805525,314805525,264821150,239586425,164680525,246148806,139602050,264821150,139602050,239586425],
[27102011,39587050,164712275,39602675,43040056,39602675,43040056,39602675,39602675,39602675,39587050,164712275,39587050,39571425,39587050,39587050,39602675,39602675,39602675,39602675,39602675,243024431,64681025,143040056,139571425,139571425,64681025,239571425,239571425,239587050,114759150,139602675,139602675,139602675,164759150,239587050,239587050,114727900,94764856,114727900,94749231,314727900,93199956,93199956,93199956,114759150,239587050,164759150,164759150,139602675,143040056,139602675,239587050],
[27102011,39587050,164712275,39602675,43043181,39602675,43043181,39602675,39602675,39602675,39587050,164712275,39587050,39571425,39587050,39587050,39602675,39602675,39602675,39602675,39602675,243027556,64681025,143043181,139571425,139571425,64681025,239571425,239571425,239587050,114759150,139602675,139602675,139602675,164759150,239587050,239587050,114727900,93043206,114727900,94592606,314727900,94608231,94608231,93043206,114759150,239587050,164759150,164759150,139602675,143043181,139602675,239587050],
[27102011,39587050,164712275,39602675,43040056,39602675,43040056,39602675,39602675,39602675,39587050,164712275,39587050,39571425,39587050,39587050,39602675,39602675,39602675,39602675,39602675,243024431,64681025,143040056,139571425,139571425,64681025,239571425,239571425,239587050,114759150,139602675,139602675,139602675,164759150,239587050,239587050,114727900,95155481,114727900,95139856,314727900,93199956,93199956,93199956,114759150,239587050,164759150,164759150,139602675,143040056,139602675,239587050],
[152251012,39587050,252157262,39602675,152251012,39602675,152172887,39602675,39602675,39602675,39587050,252157262,39587050,39571425,39587050,39587050,39602675,39602675,39602675,39602675,39602675,133905481,133905481,146405481,139571425,139571425,183905481,239571425,239571425,239587050,83827356,139602675,139602675,139602675,80699956,239587050,239587050,96311731,96327356,96327356,96311731,96311731,93199956,93199956,93199956,183827356,239587050,280684331,252157262,139602675,152251012,139602675,239587050],
[152251012,39587050,43027556,39602675,43043181,39602675,43043181,39602675,39602675,39602675,39587050,43043181,39587050,39571425,39587050,39587050,39602675,39602675,39602675,39602675,39602675,243027556,133905481,143043181,139571425,139571425,183905481,239571425,239571425,239587050,83827356,139602675,139602675,139602675,80699956,239587050,239587050,93027581,93043206,93043206,96155106,93027581,96170731,96170731,93043206,183827356,239587050,280684331,243027556,139602675,143043181,139602675,239587050],
[252313637,39587050,43024431,39602675,43040056,39602675,43040056,39602675,39602675,39602675,39587050,43040056,39587050,39571425,39587050,39587050,39602675,39602675,39602675,39602675,39602675,243024431,134296106,143040056,139571425,139571425,184296106,239571425,239571425,239587050,84217981,139602675,139602675,139602675,80699956,239587050,239587050,96702356,96717981,96717981,96702356,96702356,93199956,93199956,93199956,184217981,239587050,280684331,243024431,139602675,143040056,139602675,239587050],
[152251012,39586425,46148806,39602050,46164431,39602050,46164431,39602050,39602050,39602050,39586425,46164431,39586425,39570800,39586425,39586425,39602050,39602050,39602050,39602050,39602050,246148806,133905481,146164431,139570800,139570800,183905481,239570800,239570800,239586425,83827356,139602050,139602050,139602050,81090581,239586425,239586425,96311731,96327356,96327356,96311731,96311731,93590581,93590581,93590581,183827356,239586425,281074956,246148806,139602050,146164431,139602050,239586425],
[16090325,41152825,41152825,44295975,266199700,44295975,41168450,41168450,41090325,41090325,41152825,41152825,41152825,41137200,41074700,41074700,41168450,41168450,41168450,41168450,41090325,66246575,66090325,66230950,66074700,66074700,66246575,66246575,66246575,241074700,266074700,216074700,266074700,266074700,216074700,241074700,241074700,91152825,91230950,91152825,91246575,91168450,91246575,91246575,91246575,266230950,241152825,216074700,241152825,216074700,266230950,266074700,241152825],
[16090325,41152825,41152825,45077225,266199700,45077225,41168450,41168450,41090325,41090325,41152825,41152825,41152825,41137200,41074700,41074700,41168450,41168450,41168450,41168450,41090325,66246575,66090325,66230950,66074700,66074700,66246575,66246575,66246575,241074700,266074700,216074700,266074700,266074700,216074700,241074700,241074700,91152825,91230950,91152825,91246575,91168450,91246575,91246575,91246575,266230950,241152825,216074700,241152825,216074700,266230950,266074700,241152825],
[14915035,45836425,170889850,45852050,266199950,45852050,266356200,45852050,45852050,45852050,45836425,170967975,45836425,45820800,45836425,45836425,45852050,45852050,45852050,45852050,45852050,70936725,70936725,70921100,145820800,145820800,66246825,245820800,245820800,245836425,121014850,145852050,145852050,145852050,171014850,245836425,245836425,95921100,95921100,95921100,95936725,95936725,91246825,91246825,91246825,266231200,245836425,170936725,170936725,145852050,266231200,145852050,245836425],
[14915035,41152675,41152700,41168300,45858350,41168300,41168325,41168300,41168300,41168300,41152675,41152700,41152675,41137050,41152675,41152675,41168300,41168300,41168300,41168300,41168300,241137075,70936725,145827100,141137050,141137050,66246825,241137050,241137050,241152675,121014850,141168300,141168300,141168300,171014850,241152675,241152675,91152700,95842725,91152700,91168325,91168325,95858350,91168325,95858350,266231200,241152675,170936725,241152700,141168300,145858350,141168300,241152675],
[16871575,41934075,41934075,44295975,266980950,44295975,41949700,41949700,41871575,41871575,41934075,41934075,41934075,41918450,41855950,41855950,41949700,41949700,41949700,41949700,41871575,67027825,66871575,67012200,66855950,66855950,67027825,67027825,67027825,241855950,266855950,216855950,266855950,266855950,216855950,241855950,241855950,91934075,92012200,91934075,92027825,91949700,92027825,92027825,92027825,267012200,241934075,216855950,241934075,216855950,267012200,266855950,241934075],
[14915035,45836425,170889850,45852050,266981200,45852050,267137450,45852050,45852050,45852050,45836425,170967975,45836425,45820800,45836425,45836425,45852050,45852050,45852050,45852050,45852050,70936725,70936725,70921100,145820800,145820800,67028075,245820800,245820800,245836425,121014850,145852050,145852050,145852050,171014850,245836425,245836425,95921100,95921100,95921100,95936725,95936725,92028075,92028075,92028075,267012450,245836425,170936725,170936725,145852050,267012450,145852050,245836425],
[14914410,42712050,169327350,42727675,267762450,42727675,267918700,42727675,42727675,42727675,42712050,169405475,42712050,42696425,42712050,42712050,42727675,42727675,42727675,42727675,42727675,69374225,69374225,69358600,142696425,142696425,67809325,242696425,242696425,242712050,119452350,142727675,142727675,142727675,169452350,242712050,242712050,94358600,94358600,94358600,94374225,94374225,92809325,92809325,92809325,267793700,242712050,169374225,169374225,142727675,267793700,142727675,242712050],
[14914410,42715175,42715200,42730800,44295850,42730800,42730825,42730800,42730800,42730800,42715175,42715200,42715175,42699550,42715175,42715175,42730800,42730800,42730800,42730800,42730800,242699575,69374225,144264600,142699550,142699550,67809325,242699550,242699550,242715175,119452350,142730800,142730800,142730800,169452350,242715175,242715175,92715200,94280225,92715200,92730825,92730825,94295850,92730825,94295850,267793700,242715175,169374225,242715200,142730800,144295850,142730800,242715175],
[14914410,42712050,170108600,42727675,267762450,42727675,267918700,42727675,42727675,42727675,42712050,170186725,42712050,42696425,42712050,42712050,42727675,42727675,42727675,42727675,42727675,70155475,70155475,70139850,142696425,142696425,67809325,242696425,242696425,242712050,120233600,142727675,142727675,142727675,170233600,242712050,242712050,95139850,95139850,95139850,95155475,95155475,92809325,92809325,92809325,267793700,242712050,170155475,170155475,142727675,267793700,142727675,242712050],
[152644162,252550412,170889850,152644162,267762450,39915056,267918700,267918700,152566037,39915056,39899431,170967975,170967975,39915056,170967975,170967975,252550412,39899431,267918700,267918700,39883806,70936725,70936725,70921100,70921100,70921100,67809325,67809325,67809325,121014850,121014850,146014850,146014850,146014850,171014850,171014850,171014850,95921100,95921100,95921100,95936725,95936725,92809325,92809325,92809325,267793700,252550412,170936725,170936725,152644162,267793700,139915056,239899431],
[152644162,42715175,42715200,42730800,45858350,42730800,42730825,42730800,42730800,42730800,42715175,42715200,42715175,42699550,42715175,42715175,42730800,42730800,42730800,42730800,42730800,242699575,70936725,145827100,142699550,142699550,67809325,242699550,242699550,242715175,121014850,142730800,142730800,142730800,171014850,242715175,242715175,92715200,95842725,92715200,92730825,92730825,95858350,92730825,95858350,267793700,242715175,170936725,242715200,142730800,145858350,142730800,242715175],
[255438637,42712050,171671100,42727675,267762450,42727675,267918700,42727675,42727675,42727675,42712050,171749225,42712050,42696425,42712050,42712050,42727675,42727675,42727675,42727675,42727675,71717975,71717975,71702350,142696425,142696425,67809325,242696425,242696425,242712050,121796100,142727675,142727675,142727675,171796100,242712050,242712050,96702350,96702350,96702350,96717975,96717975,92809325,92809325,92809325,267793700,242712050,171717975,171717975,142727675,267793700,142727675,242712050],
[158501012,45836425,170889850,45852050,268543700,45852050,268699950,45852050,45852050,45852050,45836425,170967975,45836425,45820800,45836425,45836425,45852050,45852050,45852050,45852050,45852050,70936725,70936725,70921100,145820800,145820800,68590575,245820800,245820800,245836425,121014850,145852050,145852050,145852050,171014850,245836425,245836425,95921100,95921100,95921100,95936725,95936725,93590575,93590575,93590575,268574950,245836425,170936725,170936725,145852050,268574950,145852050,245836425],
[16088450,41150950,41150950,215571150,266197825,265571150,41166575,41166575,41088450,41088450,41150950,41150950,41150950,41135325,41072825,41072825,41166575,41166575,41166575,41166575,41088450,66244700,66088450,66229075,66072825,66072825,66244700,66244700,66244700,241072825,266072825,216072825,266072825,266072825,216072825,241072825,241072825,91150950,91229075,91150950,91244700,91166575,91244700,91244700,91244700,266229075,241150950,216072825,241150950,216072825,266229075,266072825,241150950],
[35309731,41150800,41150825,41166425,265571150,41166425,41166450,41166425,41166425,41166425,41150800,41150825,41150800,41135175,41150800,41150800,41166425,41166425,41166425,41166425,41166425,241135200,65458525,66229325,141135175,141135175,65458525,241135175,241135175,241150800,115536650,141166425,141166425,141166425,165536650,241150800,241150800,91150825,91229325,91150825,91166450,91166450,215586775,91166450,315586775,115536650,241150800,165536650,241150825,141166425,265602400,141166425,241150800],
[19216600,115493525,169325975,44294725,44294725,44294725,44294725,44294725,44294725,44294725,165493525,44279100,44279100,44263475,44279100,44279100,44216600,44216600,44216600,44216600,44216600,69372850,69372850,69357225,69357225,69357225,69216600,69216600,69216600,119216600,119216600,144216600,144216600,144216600,169216600,169216600,169216600,94357225,94357225,94357225,94372850,94372850,94294725,94294725,94294725,119216600,119216600,169372850,169372850,144294725,144294725,144294725,169216600],
[22341600,47400800,47400825,47416425,47419725,47416425,47416450,47416425,47416425,47416425,47400800,47400825,47400800,47385175,47400800,47400800,47416425,47416425,47416425,47416425,47416425,247385200,72497850,72482225,147385175,147385175,72341600,247385175,247385175,247400800,122341600,147416425,147416425,147416425,172341600,247400800,247400800,97400825,97482225,97400825,97416450,97416450,97419725,97416450,97419725,122341600,247400800,172497850,247400825,147416425,147419725,147416425,247400800],
[35306581,44278925,165493525,44294550,44294600,44294550,44294600,44294550,44294550,44294550,44278925,44278975,44278925,44263300,44278925,44278925,44294550,44294550,44294550,44294550,44294550,69372975,65462275,144263350,144263300,144263300,65462275,244263300,244263300,244278925,115540400,144294550,144294550,144294550,165540400,244278925,244278925,115509150,94278975,94278975,94372975,315509150,94294600,94294600,94294600,115540400,244278925,165540400,165540400,144294550,144294600,144294550,244278925],
[22338450,47403925,47400950,47419550,47419600,47419550,47419600,47419550,47419550,47419550,47403925,47403975,47403925,47388300,47403925,47403925,47419550,47419550,47419550,47419550,47419550,72494700,72338450,147388350,147388300,147388300,72494700,247388300,247388300,247403925,272322825,147419550,147419550,147419550,222322825,247403925,247403925,97400950,97403975,97403975,97494700,97416575,97419600,97419600,97419600,272479075,247403925,222322825,247400950,147419550,147419600,147419550,247403925],
[35306581,45841425,165490400,45857050,45857100,45857050,45857100,45857050,45857050,45857050,45841425,45841475,45841425,45825800,45841425,45841425,45857050,45857050,45857050,45857050,45857050,70935475,65459150,145825850,145825800,145825800,65459150,245825800,245825800,245841425,115537275,145857050,145857050,145857050,165537275,245841425,245841425,115506025,95841475,95841475,95935475,315506025,95857100,95857100,95857100,115537275,245841425,165537275,165537275,145857050,145857100,145857050,245841425],
[22338450,47403925,47400950,47419550,47419600,47419550,47419600,47419550,47419550,47419550,47403925,47403975,47403925,47388300,47403925,47403925,47419550,47419550,47419550,47419550,47419550,72494700,72338450,147388350,147388300,147388300,72494700,247388300,247388300,247403925,272322825,147419550,147419550,147419550,222322825,247403925,247403925,97400950,97403975,97403975,97494700,97416575,97419600,97419600,97419600,272479075,247403925,222322825,247400950,147419550,147419600,147419550,247403925],
[35306581,42713300,42713325,42728925,265568025,42728925,42728950,42728925,42728925,42728925,42713300,42713325,42713300,42697675,42713300,42713300,42728925,42728925,42728925,42728925,42728925,242697700,65458525,67791825,142697675,142697675,65458525,242697675,242697675,242713300,115536650,142728925,142728925,142728925,165536650,242713300,242713300,92713325,92791825,92713325,92728950,92728950,215583650,92728950,315583650,115536650,242713300,165536650,242713325,142728925,265599275,142728925,242713300],
[158903612,42710175,46146931,42725800,265568025,42725800,265568025,42725800,42725800,42725800,42710175,46162556,42710175,42694550,42710175,42710175,42725800,42725800,42725800,42725800,42725800,67807450,65458650,67791825,142694550,142694550,65458650,242694550,242694550,242710175,265599275,142725800,142725800,142725800,165458650,242710175,242710175,128002881,92791825,328002881,92807450,128002881,215583650,215583650,315583650,265599275,242710175,165458650,246146931,142725800,265599275,142725800,242710175],
[22338450,47400800,47400825,47416425,272447825,47416425,47416450,47416425,47416425,47416425,47400800,47400825,47400800,47385175,47400800,47400800,47416425,47416425,47416425,47416425,47416425,247385200,72338450,72479075,147385175,147385175,72494700,247385175,247385175,247400800,272322825,147416425,147416425,147416425,222322825,247400800,247400800,97400825,97479075,97400825,97416450,97416450,97494700,97416450,97494700,272479075,247400800,222322825,247400825,147416425,272479075,147416425,247400800],
[158513612,45835175,165490400,45850800,43037556,45850800,43037556,45850800,45850800,45850800,45835175,165490400,45835175,45819550,45835175,45835175,45850800,45850800,45850800,45850800,45850800,70935475,65459150,70919850,145819550,145819550,65459150,245819550,245819550,245835175,115537275,145850800,145850800,145850800,165537275,245835175,245835175,115506025,95919850,115506025,95935475,315506025,228080506,328080506,228080506,115537275,245835175,165537275,165537275,145850800,143037556,145850800,245835175],
[16090325,41152675,41152700,41168300,45858350,41168300,41168325,41168300,41168300,41168300,41152675,41152700,41152675,41137050,41152675,41152675,41168300,41168300,41168300,41168300,41168300,241137075,66090325,145827100,141137050,141137050,66246575,241137050,241137050,241152675,266074700,141168300,141168300,141168300,216074700,241152675,241152675,91152700,95842725,91152700,91168325,91168325,95858350,91168325,95858350,266230950,241152675,216074700,241152700,141168300,145858350,141168300,241152675],
[16090325,41152675,41152700,41168300,266199700,41168300,41168325,41168300,41168300,41168300,41152675,41152700,41152675,41137050,41152675,41152675,41168300,41168300,41168300,41168300,41168300,241137075,66090325,66230950,141137050,141137050,66246575,241137050,241137050,241152675,266074700,141168300,141168300,141168300,216074700,241152675,241152675,91152700,91230950,91152700,91168325,91168325,91246575,91168325,91246575,266230950,241152675,216074700,241152700,141168300,266230950,141168300,241152675],
[19217850,42715175,42715200,42730800,44295850,42730800,42730825,42730800,42730800,42730800,42715175,42715200,42715175,42699550,42715175,42715175,42730800,42730800,42730800,42730800,42730800,242699575,69374100,144264600,142699550,142699550,69217850,242699550,242699550,242715175,119217850,142730800,142730800,142730800,169217850,242715175,242715175,92715200,94280225,92715200,92730825,92730825,94295850,92730825,94295850,119217850,242715175,169374100,242715200,142730800,144295850,142730800,242715175],
[19999100,42715175,42715200,42730800,45077225,42730800,42730825,42730800,42730800,42730800,42715175,42715200,42715175,42699550,42715175,42715175,42730800,42730800,42730800,42730800,42730800,242699575,70155350,70139725,142699550,142699550,69999100,242699550,242699550,242715175,119999100,142730800,142730800,142730800,169999100,242715175,242715175,92715200,95139725,92715200,92730825,92730825,95077225,92730825,95077225,119999100,242715175,170155350,242715200,142730800,145077225,142730800,242715175],
[16871575,44280175,41934075,44295800,44295850,44295800,44295850,44295800,44295800,44295800,44280175,44280225,44280175,44264550,44280175,44280175,44295800,44295800,44295800,44295800,44295800,67027825,66871575,144264600,144264550,144264550,67027825,244264550,244264550,244280175,266855950,144295800,144295800,144295800,216855950,244280175,244280175,91934075,94280225,94280225,92027825,91949700,94295850,94295850,94295850,267012200,244280175,216855950,241934075,144295800,144295850,144295800,244280175],
[16871575,45842675,41934075,45858300,45858350,45858300,45858350,45858300,45858300,45858300,45842675,45842725,45842675,45827050,45842675,45842675,45858300,45858300,45858300,45858300,45858300,67027825,66871575,145827100,145827050,145827050,67027825,245827050,245827050,245842675,266855950,145858300,145858300,145858300,216855950,245842675,245842675,91934075,95842725,95842725,92027825,91949700,95858350,95858350,95858350,267012200,245842675,216855950,241934075,145858300,145858350,145858300,245842675],
[255438637,42712050,171742900,42727675,43040056,42727675,43040056,42727675,42727675,42727675,42712050,171742900,42712050,42696425,42712050,42712050,42727675,42727675,42727675,42727675,42727675,71717975,71711650,71702350,142696425,142696425,71711650,242696425,242696425,242712050,121789775,142727675,142727675,142727675,171789775,242712050,242712050,121758525,96702350,121758525,96717975,321758525,96935122,96935122,96935122,121789775,242712050,171789775,171789775,142727675,143040056,142727675,242712050],
[158501012,45836425,46148806,45852050,268696775,45852050,268696775,45852050,45852050,45852050,45836425,46164431,45836425,45820800,45836425,45836425,45852050,45852050,45852050,45852050,45852050,68590575,68587400,68574950,145820800,145820800,68587400,245820800,245820800,245836425,268728025,145852050,145852050,145852050,168587400,245836425,245836425,96947592,93574950,96947592,93590575,96947592,218712400,218712400,318712400,268728025,245836425,168587400,246148806,145852050,268728025,145852050,245836425]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fr : allFour rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fc : allFour cols = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sr : scan (clauses 21371969 false) rows 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sc : scan (clauses 21371969 true) cols 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem ok : gridOK 21371969 rows cols grid = true := by decide +kernel

end PEqualNP.Outside.L_meta_61429_aux

open PEqualNP.Outside.L_meta_61429_aux

theorem PEqualNP.Outside.L_meta_61429 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 21371969 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,h⟩
  exact exclude 21371969 rows cols grid sr sc fr fc ok gs len h
