import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61423_aux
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


private theorem scan_first {cs can : List (List M)} {cl : List M} (e : missing cs [] = some cl)
    (h : cl.all (fun x => scan cs can 3 [x]) = true) : scan cs can 4 [] = true := by
  change (missing cs []).elim (accepted can []) (fun v => v.all (fun x => scan cs can 3 [x])) = true
  rw [e]
  exact h
def cellOK (n : Nat) (r c : List M) (x : Nat) := if x=0 then
  !(mayFit 4 (tags r c) (positivePts n) (negativePts n)) else valid n r c x
def matrixOK (n : Nat) (rows cols : List (List M)) (grid : List (List Nat)) :=
  zipOK (fun r g => zipOK (cellOK n r) cols g) rows grid
private theorem exclude (n : Nat) (rows cols : List (List M)) (grid : List (List Nat))
    (sr : scan (clauses n false) rows 4 [] = true) (sc : scan (clauses n true) cols 4 [] = true)
    (fr : allFour rows = true) (fc : allFour cols = true) (ok : matrixOK n rows cols grid = true)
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
  change cellOK n r c x = true at hx
  by_cases z : x = 0
  · have no : mayFit 4 (tags r c) (positivePts n) (negativePts n) = false := by simpa [cellOK,z] using hx
    have yes := may_sound 4 (coversTags h) (fit_table v) nd
    exact Bool.noConfusion (no.symm.trans yes)
  · have hv : valid n r c x = true := by simpa [cellOK,z] using hx
    exact impossible_at v nd h hv


private def cols : List (List M) := [[3,5,14,24],
[3,6,13,24],
[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,14,20,25],
[3,14,21,24],
[5,6,11,24],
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
[7,9,26,28],
[7,10,17,28],
[7,10,20,25],
[7,10,25,28],
[7,12,17,26],
[7,12,18,25],
[7,12,25,26],
[9,14,18,21],
[9,14,19,20],
[10,13,17,22],
[10,13,19,20],
[11,12,17,22],
[11,12,18,21]]
private def r0 : List M := [1,10,12,16]
private def g0 : List Nat := [179074631,79074631,42256940,279074706,166473168,279074631,179840137,179074631,79121506,66473165,279121506,142256943,279121506,179137131,179137131,79137206,79137131,79121581,79121506,79137131,79137131,91637206,92340212,91637206,91621581,92340212,91621581,91637206,91637206,91637206,179137131,179840137,279121506,166473165,279121581,142256940]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh0 : zipOK (cellOK 25661505 r0) cols g0 = true := by decide +kernel
private def r1 : List M := [2,9,12,16]
private def g1 : List Nat := [66199650,166199650,266199700,42259466,167261912,166199650,178657643,266199650,66230900,66246575,66246525,66230950,66230900,66246525,66246525,78657641,266230900,142334568,266230900,166246525,166246525,91230950,92261962,91230950,91246575,92261962,91246575,91246575,91246575,91246575,266230900,178657641,166246525,167261912,142334566,266230950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh1 : zipOK (cellOK 25661505 r1) cols g1 = true := by decide +kernel
private def r2 : List M := [3,12,17,26]
private def g2 : List Nat := [44263325,169404225,44294575,44294600,44278950,44278975,44294575,44294575,144419850,244263325,69372975,144263350,144263350,69216725,244263325,119451100,119451100,144451100,144451100,169451100,169451100,94278975,94278950,94278950,94294575,94294575,94294575,94294575,94294600,94294575,119216725,244278950,169372975,244278950,144294600,144294600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh2 : zipOK (cellOK 25661505 r2) cols g2 = true := by decide +kernel
private def r3 : List M := [3,12,18,25]
private def g3 : List Nat := [47388325,172447775,47419575,47419600,47403950,47403975,47419575,47419575,72479025,247388325,72494650,147388350,147388350,72494650,247388325,244575081,272479025,144575106,272479025,172494650,172494650,97403975,97403950,97403950,97419575,97419575,97419575,97419575,97419600,97419575,272479025,247403950,172494650,247403950,147419600,147419600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh3 : zipOK (cellOK 25661505 r3) cols g3 = true := by decide +kernel
private def r4 : List M := [3,12,21,26]
private def g4 : List Nat := [45825825,170966725,45857075,45857100,45841450,45841475,45857075,45857075,145982350,245825825,70935475,145825850,145825850,70779225,245825825,121013600,121013600,146013600,146013600,171013600,171013600,95841475,95841450,95841450,95857075,95857075,95857075,95857075,95857100,95857075,120779225,245841450,170935475,245841450,145857100,145857100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh4 : zipOK (cellOK 25661505 r4) cols g4 = true := by decide +kernel
private def r5 : List M := [3,12,22,25]
private def g5 : List Nat := [47388325,163849650,47419575,47419600,47403950,47403975,47419575,47419575,63880900,247388325,63896525,147388350,147388350,63896525,247388325,246137581,263880900,146137606,263880900,163896525,163896525,97403975,97403950,97403950,97419575,97419575,97419575,97419575,97419600,97419575,263880900,247403950,163896525,247403950,147419600,147419600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh5 : zipOK (cellOK 25661505 r5) cols g5 = true := by decide +kernel
private def r6 : List M := [3,13,20,26]
private def g6 : List Nat := [42697675,42713300,42728950,42728925,42713325,42713300,42728925,42728925,142697675,242697700,314020525,142854300,142697675,314020525,242697675,242713300,113973650,142728925,142728925,163973650,242713300,117854300,92713325,92713325,92728950,92728950,92728950,92728950,314020525,92728950,113973650,242713300,163973650,242713325,142728925,264036150]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh6 : zipOK (cellOK 25661505 r6) cols g6 = true := by decide +kernel
private def r7 : List M := [3,13,22,24]
private def g7 : List Nat := [42694550,42710175,264004900,42725800,163926775,42710175,42725800,42725800,142694550,242932425,63895275,142854300,142694550,63895275,242694550,242710175,263879650,142725800,142725800,163895275,242710175,117854300,113942400,96325481,217932425,313942400,317932425,214020525,314020525,314020525,263879650,242710175,163895275,163973650,142725800,264036150]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh7 : zipOK (cellOK 25661505 r7) cols g7 = true := by decide +kernel
private def r8 : List M := [3,14,20,25]
private def g8 : List Nat := [47385175,47400800,47416450,47416425,47400825,47400800,47416425,47416425,147385175,247385200,63896525,72482200,147385175,63896525,247385175,247400800,263880900,147416425,147416425,163896525,247400800,97482200,97400825,97400825,97416450,97416450,97416450,97416450,97497825,97416450,263880900,247400800,163896525,247400825,147416425,272482200]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh8 : zipOK (cellOK 25661505 r8) cols g8 = true := by decide +kernel
private def r9 : List M := [3,14,21,24]
private def g9 : List Nat := [45819550,45835175,45857350,45850800,45841725,45835175,45850800,45850800,145819550,70935475,63896525,70919850,145819550,63896525,245819550,245835175,263880900,145850800,145850800,163896525,245835175,95919850,95919850,95919850,95935475,95935475,95935475,95857350,95857350,95857350,263880900,245835175,163896525,170935475,145850800,145857350]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh9 : zipOK (cellOK 25661505 r9) cols g9 = true := by decide +kernel
private def r10 : List M := [4,9,10,16]
private def g10 : List Nat := [41137050,41152675,41168325,41168300,41152700,41152675,41168300,41168300,141137050,241137075,66478217,141480681,141137050,178735268,241137050,241152675,78666467,141168300,141168300,166628418,241152675,91480706,91152700,91152700,91168325,91168325,91168325,91168325,91480706,91168325,178735267,241152675,166628417,241152700,141168300,141480681]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh10 : zipOK (cellOK 25661505 r10) cols g10 = true := by decide +kernel
private def r11 : List M := [5,10,17,28]
private def g11 : List Nat := [69326575,169404850,269326575,44295475,169326600,169326600,44217350,269326575,144420475,69373450,69373475,69357825,69357850,69373450,69373450,119451725,119451725,144451725,144451725,169451725,169451725,94357825,94357850,94357825,94373450,94373475,94373450,94373450,94373450,94373450,269357825,119217350,169373475,169373475,144295475,269357825]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh11 : zipOK (cellOK 25661505 r11) cols g11 = true := by decide +kernel
private def r12 : List M := [5,10,19,28]
private def g12 : List Nat := [70107825,170186100,270107825,45076725,170107850,170107850,44998600,270107825,145201725,70154700,70154725,70139075,70139100,70154700,70154700,120232975,120232975,145232975,145232975,170232975,170232975,95139075,95139100,95139075,95154700,95154725,95154700,95154700,95154700,95154700,270139075,119998600,170154725,170154725,145076725,270139075]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh12 : zipOK (cellOK 25661505 r12) cols g12 = true := by decide +kernel
private def r13 : List M := [5,10,20,25]
private def g13 : List Nat := [47385800,47401425,47417075,47417050,47401450,47401425,47417050,47417050,147385800,247385825,72498475,72482825,147385800,72498450,247385800,247401425,329262381,147417050,147417050,329262381,247401425,97482825,97401450,97401450,97417075,97417075,97417075,97417075,97498450,97417075,272482825,247401425,172498475,247401450,147417050,272482825]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh13 : zipOK (cellOK 25661505 r13) cols g13 = true := by decide +kernel
private def r14 : List M := [5,10,22,25]
private def g14 : List Nat := [39571425,39587050,47420200,39602675,47404575,39587050,39602675,39602675,139571425,247388950,72498475,147388975,139571425,72498450,239571425,239587050,329262381,139602675,139602675,329262381,239587050,97404600,97404575,97404575,97420200,97420200,97420200,97420200,97420225,97420200,272482825,239587050,172498475,247404575,139602675,147420225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh14 : zipOK (cellOK 25661505 r14) cols g14 = true := by decide +kernel
private def r15 : List M := [5,11,18,28]
private def g15 : List Nat := [66979650,166979650,266979700,317136150,167058025,166979650,317058025,266979650,67010900,67026575,67026525,67010950,67010900,67026525,67026525,114757425,267010900,139757425,267010900,167026525,167026525,92010950,117073650,92010950,92026575,317073650,92026575,92026575,92026575,92026575,267010900,117104900,167026525,167104900,217167400,267010950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh15 : zipOK (cellOK 25661505 r15) cols g15 = true := by decide +kernel
private def r16 : List M := [5,11,22,24]
private def g16 : List Nat := [39569550,39585175,267136150,39600800,167058025,39585175,39600800,39600800,139569550,239804300,67020275,139726175,139569550,67020275,239569550,239585175,267004650,139600800,139600800,167020275,239585175,114726175,117073650,96325481,214804300,317073650,314804300,217151775,317151775,317151775,267004650,239585175,167020275,167104900,139600800,267167400]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh16 : zipOK (cellOK 25661505 r16) cols g16 = true := by decide +kernel
private def r17 : List M := [5,14,18,25]
private def g17 : List Nat := [39571425,39587050,47420200,39602675,47404575,39587050,39602675,39602675,139571425,247388950,72495275,147388975,139571425,72495275,239571425,239587050,272479650,139602675,139602675,172495275,239587050,97404600,97404575,97404575,97420200,97420200,97420200,97420200,97420225,97420200,272479650,239587050,172495275,247404575,139602675,147420225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh17 : zipOK (cellOK 25661505 r17) cols g17 = true := by decide +kernel
private def r18 : List M := [5,14,19,24]
private def g18 : List Nat := [39571425,39587050,45076725,39602675,45061100,39587050,39602675,39602675,139571425,70154850,70145275,70139225,139571425,70145275,239571425,239587050,270129650,139602675,139602675,170145275,239587050,95139225,95139225,95139225,95154850,95154850,95154850,95076725,95076725,95076725,270129650,239587050,170145275,170154850,139602675,145076725]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh18 : zipOK (cellOK 25661505 r18) cols g18 = true := by decide +kernel
private def r19 : List M := [6,9,18,28]
private def g19 : List Nat := [66199650,166199650,266199700,316356150,166278025,166199650,316278025,266199650,66230900,66246575,66246525,66230950,66230900,66246525,66246525,116324925,266230900,141324925,266230900,166246525,166246525,91230950,116293650,91230950,91246575,316293650,91246575,91246575,91246575,91246575,266230900,116324900,166246525,166324900,216387400,266230950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh19 : zipOK (cellOK 25661505 r19) cols g19 = true := by decide +kernel
private def r20 : List M := [6,9,19,28]
private def g20 : List Nat := [66199650,166199650,266199700,316356150,166278025,166199650,316278025,266199650,66230900,66246575,66246525,66230950,66230900,66246525,66246525,116324925,266230900,141324925,266230900,166246525,166246525,91230950,116293650,91230950,91246575,316293650,91246575,91246575,91246575,91246575,266230900,116324900,166246525,166324900,216387400,266230950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh20 : zipOK (cellOK 25661505 r20) cols g20 = true := by decide +kernel
private def r21 : List M := [6,9,20,26]
private def g21 : List Nat := [41137050,41152675,41168325,41168300,41152700,41152675,41168300,41168300,141137050,241137075,316371775,141293675,141137050,316371775,241137050,241152675,116324900,141168300,141168300,166324900,241152675,116293675,91152700,91152700,91168325,91168325,91168325,91168325,316371775,91168325,116324900,241152675,166324900,241152700,141168300,266387400]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh21 : zipOK (cellOK 25661505 r21) cols g21 = true := by decide +kernel
private def r22 : List M := [6,9,21,26]
private def g22 : List Nat := [41137050,41152675,41168325,41168300,41152700,41152675,41168300,41168300,141137050,241137075,316371775,141293675,141137050,316371775,241137050,241152675,116324900,141168300,141168300,166324900,241152675,116293675,91152700,91152700,91168325,91168325,91168325,91168325,316371775,91168325,116324900,241152675,166324900,241152700,141168300,266387400]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh22 : zipOK (cellOK 25661505 r22) cols g22 = true := by decide +kernel
private def r23 : List M := [6,11,17,28]
private def g23 : List Nat := [66980900,166980900,266980950,44294850,169325975,166980900,44216725,266980900,67012150,67027825,67027775,67012200,67012150,67027775,67027775,119451100,267012150,144451100,267012150,167027775,167027775,92012200,94357225,92012200,92027825,94372850,92027825,92027825,92027825,92027825,267012150,119216725,167027775,169372850,144294850,267012200]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh23 : zipOK (cellOK 25661505 r23) cols g23 = true := by decide +kernel
private def r24 : List M := [6,11,21,24]
private def g24 : List Nat := [45819550,45835175,45857350,45850800,45841725,45835175,45850800,45850800,145819550,70935475,67021525,70919850,145819550,67021525,245819550,245835175,267005900,145850800,145850800,167021525,245835175,95919850,95919850,95919850,95935475,95935475,95935475,95857350,95857350,95857350,267005900,245835175,167021525,170935475,145850800,145857350]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh24 : zipOK (cellOK 25661505 r24) cols g24 = true := by decide +kernel
private def r25 : List M := [6,13,17,26]
private def g25 : List Nat := [42699550,42715175,42730825,42730800,42715200,42715175,42730800,42730800,142699550,242699575,69373600,144263975,142699550,69217350,242699550,242715175,119451725,142730800,142730800,169451725,242715175,94279600,92715200,92715200,92730825,92730825,92730825,92730825,94295225,92730825,119217350,242715175,169373600,242715200,142730800,144295225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh25 : zipOK (cellOK 25661505 r25) cols g25 = true := by decide +kernel
private def r26 : List M := [6,13,19,24]
private def g26 : List Nat := [42696425,42712050,45076725,42727675,45061100,42712050,42727675,42727675,142696425,70154850,70145275,70139225,142696425,70145275,242696425,242712050,270129650,142727675,142727675,170145275,242712050,95139225,95139225,95139225,95154850,95154850,95154850,95076725,95076725,95076725,270129650,242712050,170145275,170154850,142727675,145076725]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh26 : zipOK (cellOK 25661505 r26) cols g26 = true := by decide +kernel
private def r27 : List M := [7,9,18,28]
private def g27 : List Nat := [66198400,166198400,266198450,316354900,166276775,166198400,316276775,266198400,66229650,66245325,66245275,66229700,66229650,66245275,66245275,116323675,266229650,141323675,266229650,166245275,166245275,91229700,116292400,91229700,91245325,316292400,91245325,91245325,91245325,91245325,266229650,116323650,166245275,166323650,216386150,266229700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh27 : zipOK (cellOK 25661505 r27) cols g27 = true := by decide +kernel
private def r28 : List M := [7,9,20,26]
private def g28 : List Nat := [41135800,41151425,41167075,41167050,41151450,41151425,41167050,41167050,141135800,241135825,316370525,141292425,141135800,316370525,241135800,241151425,116323650,141167050,141167050,166323650,241151425,116292425,91151450,91151450,91167075,91167075,91167075,91167075,316370525,91167075,116323650,241151425,166323650,241151450,141167050,266386150]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh28 : zipOK (cellOK 25661505 r28) cols g28 = true := by decide +kernel
private def r29 : List M := [7,10,17,28]
private def g29 : List Nat := [69326575,169404850,269326575,44295475,169326600,169326600,44217350,269326575,144420475,69373450,69373475,69357825,69357850,69373450,69373450,119451725,119451725,144451725,144451725,169451725,169451725,94357825,94357850,94357825,94373450,94373475,94373450,94373450,94373450,94373450,269357825,119217350,169373475,169373475,144295475,269357825]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh29 : zipOK (cellOK 25661505 r29) cols g29 = true := by decide +kernel
private def r30 : List M := [7,10,20,25]
private def g30 : List Nat := [47385800,47401425,47417075,47417050,47401450,47401425,47417050,47417050,147385800,247385825,72498475,72482825,147385800,72498450,247385800,247401425,329261131,147417050,147417050,329261131,247401425,97482825,97401450,97401450,97417075,97417075,97417075,97417075,97498450,97417075,272482825,247401425,172498475,247401450,147417050,272482825]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh30 : zipOK (cellOK 25661505 r30) cols g30 = true := by decide +kernel
private def r31 : List M := [7,12,17,26]
private def g31 : List Nat := [44263950,169404850,44295200,44295225,44279575,44279600,44295200,44295200,144420475,244263950,69373600,144263975,144263975,69217350,244263950,119451725,119451725,144451725,144451725,169451725,169451725,94279600,94279575,94279575,94295200,94295200,94295200,94295200,94295225,94295200,119217350,244279575,169373600,244279575,144295225,144295225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh31 : zipOK (cellOK 25661505 r31) cols g31 = true := by decide +kernel
private def r32 : List M := [7,12,18,25]
private def g32 : List Nat := [47388950,172448400,47420200,47420225,47404575,47404600,47420200,47420200,72479650,247388950,72495275,147388975,147388975,72495275,247388950,244576331,272479650,144576356,272479650,172495275,172495275,97404600,97404575,97404575,97420200,97420200,97420200,97420200,97420225,97420200,272479650,247404575,172495275,247404575,147420225,147420225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh32 : zipOK (cellOK 25661505 r32) cols g32 = true := by decide +kernel
private def r33 : List M := [9,10,12,16]
private def g33 : List Nat := [0,0,156435998,156420373,168935998,0,181420373,0,0,131373373,131342123,143873373,0,181342123,0,118795123,118779498,143795123,0,168779498,0,119029873,119014248,0,131529873,131498623,0,156514248,156498623,0,118795123,118795123,168779498,168779498,143795123,143795123]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh33 : zipOK (cellOK 25661505 r33) cols g33 = true := by decide +kernel
private def r34 : List M := [9,14,18,20]
private def g34 : List Nat := [41137050,41152675,41168325,41168300,41152700,41152675,41168300,41168300,141137050,241137075,66246525,66230950,141137050,66246525,241137050,241152675,266230900,141168300,141168300,166246525,241152675,91230950,91152700,91152700,91168325,91168325,91168325,91168325,91246575,91168325,266230900,241152675,166246525,241152700,141168300,266230950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh34 : zipOK (cellOK 25661505 r34) cols g34 = true := by decide +kernel
private def r35 : List M := [9,14,18,21]
private def g35 : List Nat := [41137050,41152675,41168325,41168300,41152700,41152675,41168300,41168300,141137050,241137075,66246525,66230950,141137050,66246525,241137050,241152675,266230900,141168300,141168300,166246525,241152675,91230950,91152700,91152700,91168325,91168325,91168325,91168325,91246575,91168325,266230900,241152675,166246525,241152700,141168300,266230950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh35 : zipOK (cellOK 25661505 r35) cols g35 = true := by decide +kernel
private def r36 : List M := [9,14,18,28]
private def g36 : List Nat := [66199650,166199650,266199700,282201581,44686106,166199650,182201606,266199650,66230900,66246575,66246525,66230950,66230900,66246525,66246525,82264081,266230900,82248456,266230900,166246525,166246525,91230950,94764106,91230950,91246575,94748481,91246575,91246575,91246575,91246575,266230900,182264106,166246525,132186106,282248456,266230950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh36 : zipOK (cellOK 25661505 r36) cols g36 = true := by decide +kernel
private def r37 : List M := [9,14,18,29]
private def g37 : List Nat := [66199650,166199650,266199700,43043206,43043181,166199650,43027581,266199650,66230900,66246575,66246525,66230950,66230900,66246525,66246525,243011956,266230900,144576356,266230900,166246525,166246525,91230950,93043206,91230950,91246575,93027581,91246575,91246575,91246575,91246575,266230900,243027581,166246525,243027556,144607606,266230950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh37 : zipOK (cellOK 25661505 r37) cols g37 = true := by decide +kernel
private def r38 : List M := [9,14,19,20]
private def g38 : List Nat := [41137050,41152675,41168325,41168300,41152700,41152675,41168300,41168300,141137050,241137075,66246525,66230950,141137050,66246525,241137050,241152675,266230900,141168300,141168300,166246525,241152675,91230950,91152700,91152700,91168325,91168325,91168325,91168325,91246575,91168325,266230900,241152675,166246525,241152700,141168300,266230950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh38 : zipOK (cellOK 25661505 r38) cols g38 = true := by decide +kernel
private def r39 : List M := [9,14,19,28]
private def g39 : List Nat := [66199650,166199650,266199700,282592206,45076731,166199650,182592231,266199650,66230900,66246575,66246525,66230950,66230900,66246525,66246525,82654706,266230900,82639081,266230900,166246525,166246525,91230950,95154731,91230950,91246575,95139106,91246575,91246575,91246575,91246575,266230900,182654731,166246525,132576731,282639081,266230950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh39 : zipOK (cellOK 25661505 r39) cols g39 = true := by decide +kernel
private def r40 : List M := [9,14,20,26]
private def g40 : List Nat := [41137050,41152675,41168325,41168300,41152700,41152675,41168300,41168300,141137050,241137075,282903962,143274931,141137050,182903987,241137050,241152675,85389106,141168300,141168300,85389081,241152675,97889081,91152700,91152700,91168325,91168325,91168325,91168325,97889081,91168325,185389106,241152675,285373456,241152700,141168300,143274931]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh40 : zipOK (cellOK 25661505 r40) cols g40 = true := by decide +kernel
private def r41 : List M := [9,14,20,27]
private def g41 : List Nat := [41137050,41152675,41168325,41168300,41152700,41152675,41168300,41168300,141137050,241137075,68043212,143043181,141137050,68027587,241137050,241152675,85779731,141168300,141168300,85779706,241152675,93043206,91152700,91152700,91168325,91168325,91168325,91168325,93043206,91168325,185779731,241152675,285764081,241152700,141168300,143043181]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh41 : zipOK (cellOK 25661505 r41) cols g41 = true := by decide +kernel
private def r42 : List M := [9,14,21,26]
private def g42 : List Nat := [41137050,41152675,41168325,41168300,41152700,41152675,41168300,41168300,141137050,241137075,283294587,143040056,141137050,183294612,241137050,241152675,85389106,141168300,141168300,85389081,241152675,97732581,91152700,91152700,91168325,91168325,91168325,91168325,97732581,91168325,185389106,241152675,285373456,241152700,141168300,143040056]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh42 : zipOK (cellOK 25661505 r42) cols g42 = true := by decide +kernel
private def r43 : List M := [9,15,18,28]
private def g43 : List Nat := [66198400,166198400,266198450,282201581,44686106,166198400,182201606,266198400,66229650,66245325,66245275,66229700,66229650,66245275,66245275,82264081,266229650,82248456,266229650,166245275,166245275,91229700,94764106,91229700,91245325,94748481,91245325,91245325,91245325,91245325,266229650,182264106,166245275,132186106,282248456,266229700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh43 : zipOK (cellOK 25661505 r43) cols g43 = true := by decide +kernel
private def r44 : List M := [9,15,20,26]
private def g44 : List Nat := [41135800,41151425,41167075,41167050,41151450,41151425,41167050,41167050,141135800,241135825,282903962,147729431,141135800,182903987,241135800,241151425,85389106,141167050,141167050,85389081,241151425,97729456,91151450,91151450,91167075,91167075,91167075,91167075,97729456,91167075,185389106,241151425,285373456,241151450,141167050,147729431]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh44 : zipOK (cellOK 25661505 r44) cols g44 = true := by decide +kernel
private def r45 : List M := [10,13,17,20]
private def g45 : List Nat := [42699550,42715175,42730825,42730800,42715200,42715175,42730800,42730800,142699550,242699575,69373475,69357825,142699550,69373450,242699550,242715175,79137131,142730800,142730800,79137131,242715175,94357825,92715200,92715200,92730825,92730825,92730825,92730825,94373450,92730825,269357825,242715175,169373475,242715200,142730800,269357825]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh45 : zipOK (cellOK 25661505 r45) cols g45 = true := by decide +kernel
private def r46 : List M := [10,13,17,22]
private def g46 : List Nat := [42699550,42715175,42730825,42730800,42715200,42715175,42730800,42730800,142699550,242699575,69373475,144263975,142699550,69373450,242699550,242715175,79137131,142730800,142730800,79137131,242715175,94279600,92715200,92715200,92730825,92730825,92730825,92730825,94295225,92730825,269357825,242715175,169373475,242715200,142730800,144295225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh46 : zipOK (cellOK 25661505 r46) cols g46 = true := by decide +kernel
private def r47 : List M := [10,13,17,28]
private def g47 : List Nat := [69326575,169404850,269326575,44295475,169326600,169326600,44217350,269326575,144420475,69373450,69373475,69357825,69357850,69373450,69373450,119451725,119451725,144451725,144451725,169451725,169451725,94357825,94357850,94357825,94373450,94373475,94373450,94373450,94373450,94373450,269357825,119217350,169373475,169373475,144295475,269357825]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh47 : zipOK (cellOK 25661505 r47) cols g47 = true := by decide +kernel
private def r48 : List M := [10,13,17,30]
private def g48 : List Nat := [42699550,42715175,42730825,42730800,42715200,42715175,42730800,42730800,142699550,242699575,69373475,144263975,142699550,69373450,242699550,242715175,119451725,142730800,142730800,169451725,242715175,94279600,92715200,92715200,92730825,92730825,92730825,92730825,94295225,92730825,269357825,242715175,169373475,242715200,142730800,144295225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh48 : zipOK (cellOK 25661505 r48) cols g48 = true := by decide +kernel
private def r49 : List M := [10,13,19,20]
private def g49 : List Nat := [42699550,42715175,42730825,42730800,42715200,42715175,42730800,42730800,142699550,242699575,70154725,70139075,142699550,70154700,242699550,242715175,79137131,142730800,142730800,79137131,242715175,95139075,92715200,92715200,92730825,92730825,92730825,92730825,95154700,92730825,270139075,242715175,170154725,242715200,142730800,270139075]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh49 : zipOK (cellOK 25661505 r49) cols g49 = true := by decide +kernel
private def r50 : List M := [10,13,19,28]
private def g50 : List Nat := [70107825,170186100,270107825,45076725,170107850,170107850,44998600,270107825,145201725,70154700,70154725,70139075,70139100,70154700,70154700,120232975,120232975,145232975,145232975,170232975,170232975,95139075,95139100,95139075,95154700,95154725,95154700,95154700,95154700,95154700,270139075,119998600,170154725,170154725,145076725,270139075]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh50 : zipOK (cellOK 25661505 r50) cols g50 = true := by decide +kernel
private def r51 : List M := [10,13,20,25]
private def g51 : List Nat := [72451575,41449431,272451575,317915550,172451600,172451600,317915550,272451575,141449431,72498450,72498475,72482825,72482850,72498450,72498450,117884300,270340712,142884300,141449431,170340737,241449431,97482825,97482850,97482825,97498450,97498475,97498450,97498450,97498450,97498450,272482825,117884300,172498475,172498475,142884300,272482825]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh51 : zipOK (cellOK 25661505 r51) cols g51 = true := by decide +kernel
private def r52 : List M := [10,13,20,27]
private def g52 : List Nat := [42699550,42715175,42730825,42730800,42715200,42715175,42730800,42730800,142699550,242699575,73279725,73264075,142699550,73279700,242699550,242715175,270340712,142730800,142730800,170340737,242715175,98264075,92715200,92715200,92730825,92730825,92730825,92730825,98279700,92730825,273264075,242715175,173279725,242715200,142730800,273264075]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh52 : zipOK (cellOK 25661505 r52) cols g52 = true := by decide +kernel
private def r53 : List M := [10,13,22,25]
private def g53 : List Nat := [42696425,42712050,47420200,42727675,47404575,42712050,42727675,42727675,142696425,247388950,72498475,147388975,142696425,72498450,242696425,242712050,271121962,142727675,142727675,171121987,242712050,97404600,97404575,97404575,97420200,97420200,97420200,97420200,97420225,97420200,272482825,242712050,172498475,247404575,142727675,147420225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh53 : zipOK (cellOK 25661505 r53) cols g53 = true := by decide +kernel
private def r54 : List M := [10,15,17,28]
private def g54 : List Nat := [69326575,169404850,269326575,44295475,169326600,169326600,44217350,269326575,144420475,69373450,69373475,69357825,69357850,69373450,69373450,119451725,119451725,144451725,144451725,169451725,169451725,94357825,94357850,94357825,94373450,94373475,94373450,94373450,94373450,94373450,269357825,119217350,169373475,169373475,144295475,269357825]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh54 : zipOK (cellOK 25661505 r54) cols g54 = true := by decide +kernel
private def r55 : List M := [10,15,20,25]
private def g55 : List Nat := [47385800,47401425,47417075,47417050,47401450,47401425,47417050,47417050,147385800,247385825,72498475,72482825,147385800,72498450,247385800,247401425,270341337,147417050,147417050,170341362,247401425,97482825,97401450,97401450,97417075,97417075,97417075,97417075,97498450,97417075,272482825,247401425,172498475,247401450,147417050,272482825]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh55 : zipOK (cellOK 25661505 r55) cols g55 = true := by decide +kernel
private def r56 : List M := [11,12,17,18]
private def g56 : List Nat := [44263325,166980900,44294575,44294600,44278950,44278975,44294575,44294575,67012150,244263325,67027775,144263350,144263350,67027775,244263325,244575081,267012150,144575106,267012150,167027775,167027775,94278975,94278950,94278950,94294575,94294575,94294575,94294575,94294600,94294575,267012150,244278950,167027775,244278950,144294600,144294600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh56 : zipOK (cellOK 25661505 r56) cols g56 = true := by decide +kernel
private def r57 : List M := [11,12,17,22]
private def g57 : List Nat := [44263325,166980900,44294575,44294600,44278950,44278975,44294575,44294575,67012150,244263325,67027775,144263350,144263350,67027775,244263325,246137581,267012150,146137606,267012150,167027775,167027775,94278975,94278950,94278950,94294575,94294575,94294575,94294575,94294600,94294575,267012150,244278950,167027775,244278950,144294600,144294600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh57 : zipOK (cellOK 25661505 r57) cols g57 = true := by decide +kernel
private def r58 : List M := [11,12,17,26]
private def g58 : List Nat := [44263325,169404225,44294575,44294600,44278950,44278975,44294575,44294575,144419850,244263325,69372975,144263350,144263350,69216725,244263325,119451100,119451100,144451100,144451100,169451100,169451100,94278975,94278950,94278950,94294575,94294575,94294575,94294575,94294600,94294575,119216725,244278950,169372975,244278950,144294600,144294600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh58 : zipOK (cellOK 25661505 r58) cols g58 = true := by decide +kernel
private def r59 : List M := [11,12,17,30]
private def g59 : List Nat := [44263325,166980900,44294575,44294600,44278950,44278975,44294575,44294575,67012150,244263325,67027775,144263350,144263350,67027775,244263325,119451100,267012150,144451100,267012150,167027775,167027775,94278975,94278950,94278950,94294575,94294575,94294575,94294575,94294600,94294575,267012150,244278950,167027775,244278950,144294600,144294600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh59 : zipOK (cellOK 25661505 r59) cols g59 = true := by decide +kernel
private def r60 : List M := [11,12,18,21]
private def g60 : List Nat := [45825825,166980900,45857075,45857100,45841450,45841475,45857075,45857075,67012150,245825825,67027775,145825850,145825850,67027775,245825825,244575081,267012150,144575106,267012150,167027775,167027775,95841475,95841450,95841450,95857075,95857075,95857075,95857075,95857100,95857075,267012150,245841450,167027775,245841450,145857100,145857100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh60 : zipOK (cellOK 25661505 r60) cols g60 = true := by decide +kernel
private def r61 : List M := [11,12,18,25]
private def g61 : List Nat := [47388325,44575081,47419575,47419600,47403950,47403975,47419575,47419575,144809856,247388325,317146775,147388350,147388350,317146775,247388325,244575081,117099900,144575106,144575106,167099900,244575081,97403975,97403950,97403950,97419575,97419575,97419575,97419575,97419600,97419575,117099900,247403950,167099900,247403950,147419600,147419600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh61 : zipOK (cellOK 25661505 r61) cols g61 = true := by decide +kernel
private def r62 : List M := [11,12,18,29]
private def g62 : List Nat := [48950825,166980900,48982075,48982100,48966450,48966475,48982075,48982075,67012150,248950825,67027775,148950850,148950850,67027775,248950825,244575081,267012150,144575106,267012150,167027775,167027775,98966475,98966450,98966450,98982075,98982075,98982075,98982075,98982100,98982075,267012150,248966450,167027775,248966450,148982100,148982100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh62 : zipOK (cellOK 25661505 r62) cols g62 = true := by decide +kernel
private def r63 : List M := [11,12,21,26]
private def g63 : List Nat := [45825825,170966725,45857075,45857100,45841450,45841475,45857075,45857075,145982350,245825825,70935475,145825850,145825850,70779225,245825825,121013600,121013600,146013600,146013600,171013600,171013600,95841475,95841450,95841450,95857075,95857075,95857075,95857075,95857100,95857075,120779225,245841450,170935475,245841450,145857100,145857100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh63 : zipOK (cellOK 25661505 r63) cols g63 = true := by decide +kernel
private def r64 : List M := [11,12,22,25]
private def g64 : List Nat := [47388325,166974650,47419575,47419600,47403950,47403975,47419575,47419575,67005900,247388325,67021525,147388350,147388350,67021525,247388325,246137581,267005900,146137606,267005900,167021525,167021525,97403975,97403950,97403950,97419575,97419575,97419575,97419575,97419600,97419575,267005900,247403950,167021525,247403950,147419600,147419600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh64 : zipOK (cellOK 25661505 r64) cols g64 = true := by decide +kernel
private def r65 : List M := [11,13,14,16]
private def g65 : List Nat := [42697675,42713300,42728950,42728925,42713325,42713300,42728925,42728925,142697675,242697700,67026525,67010950,142697675,67026525,242697675,242713300,267010900,142728925,142728925,167026525,242713300,92010950,92713325,92713325,92728950,92728950,92728950,92728950,92026575,92728950,267010900,242713300,167026525,242713325,142728925,267010950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh65 : zipOK (cellOK 25661505 r65) cols g65 = true := by decide +kernel
private def r66 : List M := [11,13,16,30]
private def g66 : List Nat := [42697675,42713300,42728950,42728925,42713325,42713300,42728925,42728925,142697675,242697700,67026525,67010950,142697675,67026525,242697675,242713300,267010900,142728925,142728925,167026525,242713300,92010950,92713325,92713325,92728950,92728950,92728950,92728950,92026575,92728950,267010900,242713300,167026525,242713325,142728925,267010950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh66 : zipOK (cellOK 25661505 r66) cols g66 = true := by decide +kernel
private def r67 : List M := [11,13,17,30]
private def g67 : List Nat := [49275056,49259431,49290681,49293831,49290681,49290681,49278206,49275056,149259431,249275056,279512131,149290681,149290681,179527756,249275056,249262581,79527756,149262606,149259431,79527756,249259431,99293831,99293831,99293831,99278231,99278206,99278206,99293856,99293831,99293831,179527756,249278206,279512131,249275056,149293856,149290681]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh67 : zipOK (cellOK 25661505 r67) cols g67 = true := by decide +kernel
private def r68 : List M := [11,13,18,28]
private def g68 : List Nat := [66979650,166979650,266979700,317129900,167051775,166979650,317051775,266979650,67010900,67026575,67026525,67010950,67010900,67026525,67026525,117882425,267010900,142882425,267010900,167026525,167026525,92010950,117067400,92010950,92026575,317067400,92026575,92026575,92026575,92026575,267010900,117098650,167026525,167098650,217161150,267010950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh68 : zipOK (cellOK 25661505 r68) cols g68 = true := by decide +kernel
private def r69 : List M := [11,13,20,26]
private def g69 : List Nat := [42697675,42713300,42728950,42728925,42713325,42713300,42728925,42728925,142697675,242697700,317145525,142851175,142697675,317145525,242697675,242713300,117098650,142728925,142728925,167098650,242713300,117851175,92713325,92713325,92728950,92728950,92728950,92728950,317145525,92728950,117098650,242713300,167098650,242713325,142728925,267161150]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh69 : zipOK (cellOK 25661505 r69) cols g69 = true := by decide +kernel
private def r70 : List M := [11,13,22,24]
private def g70 : List Nat := [42694550,42710175,267129900,42725800,167051775,42710175,42725800,42725800,142694550,242929300,67020275,142851175,142694550,67020275,242694550,242710175,267004650,142725800,142725800,167020275,242710175,117851175,117067400,96325481,217929300,317067400,317929300,217145525,317145525,317145525,267004650,242710175,167020275,167098650,142725800,267161150]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh70 : zipOK (cellOK 25661505 r70) cols g70 = true := by decide +kernel
private def r71 : List M := [11,14,16,29]
private def g71 : List Nat := [48947675,48963300,48978950,48978925,48963325,48963300,48978925,48978925,148947675,248947700,67027775,67012200,148947675,67027775,248947675,248963300,267012150,148978925,148978925,167027775,248963300,92012200,98963325,98963325,98978950,98978950,98978950,98978950,92027825,98978950,267012150,248963300,167027775,248963325,148978925,267012200]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh71 : zipOK (cellOK 25661505 r71) cols g71 = true := by decide +kernel
private def r72 : List M := [11,14,17,28]
private def g72 : List Nat := [66980900,166980900,266980950,44294850,169325975,166980900,44216725,266980900,67012150,67027825,67027775,67012200,67012150,67027775,67027775,119451100,267012150,144451100,267012150,167027775,167027775,92012200,94357225,92012200,92027825,94372850,92027825,92027825,92027825,92027825,267012150,119216725,167027775,169372850,144294850,267012200]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh72 : zipOK (cellOK 25661505 r72) cols g72 = true := by decide +kernel
private def r73 : List M := [11,14,18,29]
private def g73 : List Nat := [48947675,48963300,48982075,48978925,48966450,48963300,48978925,48978925,148947675,248950825,67027775,148950850,148947675,67027775,248947675,248963300,267012150,148978925,148978925,167027775,248963300,98966475,98966450,98966450,98982075,98982075,98982075,98982075,98982100,98982075,267012150,248963300,167027775,248966450,148978925,148982100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh73 : zipOK (cellOK 25661505 r73) cols g73 = true := by decide +kernel
private def r74 : List M := [11,14,20,25]
private def g74 : List Nat := [47385175,47400800,47416450,47416425,47400825,47400800,47416425,47416425,147385175,247385200,67021525,72482200,147385175,67021525,247385175,247400800,267005900,147416425,147416425,167021525,247400800,97482200,97400825,97400825,97416450,97416450,97416450,97416450,97497825,97416450,267005900,247400800,167021525,247400825,147416425,272482200]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh74 : zipOK (cellOK 25661505 r74) cols g74 = true := by decide +kernel
private def r75 : List M := [11,14,21,24]
private def g75 : List Nat := [45819550,45835175,45857350,45850800,45841725,45835175,45850800,45850800,145819550,70935475,67021525,70919850,145819550,67021525,245819550,245835175,267005900,145850800,145850800,167021525,245835175,95919850,95919850,95919850,95935475,95935475,95935475,95857350,95857350,95857350,267005900,245835175,167021525,170935475,145850800,145857350]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh75 : zipOK (cellOK 25661505 r75) cols g75 = true := by decide +kernel
private def r76 : List M := [12,15,17,26]
private def g76 : List Nat := [44263950,169404850,44295200,44295225,44279575,44279600,44295200,44295200,144420475,244263950,69373600,144263975,144263975,69217350,244263950,119451725,119451725,144451725,144451725,169451725,169451725,94279600,94279575,94279575,94295200,94295200,94295200,94295200,94295225,94295200,119217350,244279575,169373600,244279575,144295225,144295225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh76 : zipOK (cellOK 25661505 r76) cols g76 = true := by decide +kernel
private def r77 : List M := [12,15,18,25]
private def g77 : List Nat := [47388950,172448400,47420200,47420225,47404575,47404600,47420200,47420200,72479650,247388950,72495275,147388975,147388975,72495275,247388950,244576331,272479650,144576356,272479650,172495275,172495275,97404600,97404575,97404575,97420200,97420200,97420200,97420200,97420225,97420200,272479650,247404575,172495275,247404575,147420225,147420225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh77 : zipOK (cellOK 25661505 r77) cols g77 = true := by decide +kernel
private def r78 : List M := [13,14,16,27]
private def g78 : List Nat := [42699550,42715175,42730825,42730800,42715200,42715175,42730800,42730800,142699550,242699575,73276525,73260950,142699550,73276525,242699550,242715175,273260900,142730800,142730800,173276525,242715175,98260950,92715200,92715200,92730825,92730825,92730825,92730825,98276575,92730825,273260900,242715175,173276525,242715200,142730800,273260950]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh78 : zipOK (cellOK 25661505 r78) cols g78 = true := by decide +kernel
private def r79 : List M := [13,14,17,26]
private def g79 : List Nat := [42699550,42715175,42730825,42730800,42715200,42715175,42730800,42730800,142699550,242699575,69373600,144263975,142699550,69217350,242699550,242715175,119451725,142730800,142730800,169451725,242715175,94279600,92715200,92715200,92730825,92730825,92730825,92730825,94295225,92730825,119217350,242715175,169373600,242715200,142730800,144295225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh79 : zipOK (cellOK 25661505 r79) cols g79 = true := by decide +kernel
private def r80 : List M := [13,14,18,25]
private def g80 : List Nat := [42696425,42712050,47420200,42727675,47404575,42712050,42727675,42727675,142696425,247388950,72495275,147388975,142696425,72495275,242696425,242712050,272479650,142727675,142727675,172495275,242712050,97404600,97404575,97404575,97420200,97420200,97420200,97420200,97420225,97420200,272479650,242712050,172495275,247404575,142727675,147420225]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh80 : zipOK (cellOK 25661505 r80) cols g80 = true := by decide +kernel
private def r81 : List M := [13,14,19,24]
private def g81 : List Nat := [42696425,42712050,45076725,42727675,45061100,42712050,42727675,42727675,142696425,70154850,70145275,70139225,142696425,70145275,242696425,242712050,270129650,142727675,142727675,170145275,242712050,95139225,95139225,95139225,95154850,95154850,95154850,95076725,95076725,95076725,270129650,242712050,170145275,170154850,142727675,145076725]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh81 : zipOK (cellOK 25661505 r81) cols g81 = true := by decide +kernel
private def r82 : List M := [13,14,20,27]
private def g82 : List Nat := [42699550,42715175,42730825,42730800,42715200,42715175,42730800,42730800,142699550,242699575,73276525,73264075,142699550,73276525,242699550,242715175,273260900,142730800,142730800,173276525,242715175,98264075,92715200,92715200,92730825,92730825,92730825,92730825,98279700,92730825,273260900,242715175,173276525,242715200,142730800,273264075]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh82 : zipOK (cellOK 25661505 r82) cols g82 = true := by decide +kernel
private def r83 : List M := [15,17,26,28]
private def g83 : List Nat := [185323381,169404850,44295475,44295475,44279850,44279850,44217350,44217350,144420475,69373600,69373600,69357975,69357975,69217350,69217350,119451725,119451725,144451725,144451725,169451725,169451725,94357975,94357975,94357975,94373600,94373600,94373600,94295475,94295475,94295475,119217350,119217350,169373600,169373600,144295475,144295475]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh83 : zipOK (cellOK 25661505 r83) cols g83 = true := by decide +kernel
private def r84 : List M := [15,18,25,28]
private def g84 : List Nat := [72448400,172448400,272448450,318699900,168621775,172448400,318621775,272448400,72479650,72495325,72495275,72479700,72479650,72495275,72495275,118668675,272479650,143668675,272479650,172495275,172495275,97479700,118637400,97479700,97495325,318637400,97495325,97495325,97495325,97495325,272479650,118668650,172495275,168668650,218731150,272479700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh84 : zipOK (cellOK 25661505 r84) cols g84 = true := by decide +kernel
private def r85 : List M := [15,20,25,26]
private def g85 : List Nat := [47385800,47401425,47417075,47417050,47401450,47401425,47417050,47417050,147385800,247385825,318715525,143637425,147385800,318715525,247385800,247401425,118668650,147417050,147417050,168668650,247401425,118637425,97401450,97401450,97417075,97417075,97417075,97417075,318715525,97417075,118668650,247401425,168668650,247401450,147417050,268731150]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh85 : zipOK (cellOK 25661505 r85) cols g85 = true := by decide +kernel

private def rows : List (List M) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85]
private def grid : List (List Nat) := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fr : allFour rows = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fc : allFour cols = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem srfirst : missing (clauses 25661505 false) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr1 : scan (clauses 25661505 false) rows 3 [1] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr5 : scan (clauses 25661505 false) rows 3 [5] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr9 : scan (clauses 25661505 false) rows 3 [9] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr13 : scan (clauses 25661505 false) rows 3 [13] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr17 : scan (clauses 25661505 false) rows 3 [17] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr21 : scan (clauses 25661505 false) rows 3 [21] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr25 : scan (clauses 25661505 false) rows 3 [25] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr29 : scan (clauses 25661505 false) rows 3 [29] = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem sr : scan (clauses 25661505 false) rows 4 [] = true := by
  apply scan_first srfirst
  simp only [List.all_cons,List.all_nil,sr1,sr5,sr9,sr13,sr17,sr21,sr25,sr29,Bool.true_and]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem scfirst : missing (clauses 25661505 true) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc1 : scan (clauses 25661505 true) cols 3 [1] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc5 : scan (clauses 25661505 true) cols 3 [5] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc9 : scan (clauses 25661505 true) cols 3 [9] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc13 : scan (clauses 25661505 true) cols 3 [13] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc17 : scan (clauses 25661505 true) cols 3 [17] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc21 : scan (clauses 25661505 true) cols 3 [21] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc25 : scan (clauses 25661505 true) cols 3 [25] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc29 : scan (clauses 25661505 true) cols 3 [29] = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem sc : scan (clauses 25661505 true) cols 4 [] = true := by
  apply scan_first scfirst
  simp only [List.all_cons,List.all_nil,sc1,sc5,sc9,sc13,sc17,sc21,sc25,sc29,Bool.true_and]

set_option maxRecDepth 120000 in
private theorem ok : matrixOK 25661505 rows cols grid = true := by
  simp only [matrixOK,rows,grid,zipOK,hh0,hh1,hh2,hh3,hh4,hh5,hh6,hh7,hh8,hh9,hh10,hh11,hh12,hh13,hh14,hh15,hh16,hh17,hh18,hh19,hh20,hh21,hh22,hh23,hh24,hh25,hh26,hh27,hh28,hh29,hh30,hh31,hh32,hh33,hh34,hh35,hh36,hh37,hh38,hh39,hh40,hh41,hh42,hh43,hh44,hh45,hh46,hh47,hh48,hh49,hh50,hh51,hh52,hh53,hh54,hh55,hh56,hh57,hh58,hh59,hh60,hh61,hh62,hh63,hh64,hh65,hh66,hh67,hh68,hh69,hh70,hh71,hh72,hh73,hh74,hh75,hh76,hh77,hh78,hh79,hh80,hh81,hh82,hh83,hh84,hh85,Bool.true_and]

end PEqualNP.Outside.L_meta_61423_aux

open PEqualNP.Outside.L_meta_61423_aux

theorem PEqualNP.Outside.L_meta_61423 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 25661505 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,h⟩
  exact exclude 25661505 rows cols grid sr sc fr fc ok gs len h
