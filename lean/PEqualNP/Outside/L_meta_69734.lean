import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69734_aux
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


private def bankIndex : Nat → Pool
  | 0 => [[0,31]]
  | 8 => [[0,3,31]]
  | 4104 => [[0,3,12,15,31]]
  | 2101256 => [[0,1,3,4,5,12,15,21,31],[0,1,3,12,13,15,21,29,31],[0,3,4,7,12,15,21,23,31],[0,3,12,15,21,23,29,31]]
  | 69210120 => [[0,1,2,3,4,5,8,10,12,15,16,21,26,31],[0,1,2,3,4,5,12,14,15,16,20,21,26,30,31],[0,1,2,3,8,10,12,13,15,16,21,24,26,29,31],[0,1,2,3,12,13,14,15,16,21,26,28,29,30,31],[0,1,3,4,5,8,11,12,15,16,17,21,26,27,31],[0,1,3,4,5,12,15,16,17,20,21,26,27,30,31],[0,1,3,8,9,11,12,13,15,21,26,27,29,31],[0,1,3,8,12,16,17,21,24,25,26,27,29,31],[0,1,3,12,13,15,16,17,21,26,27,28,29,30,31],[0,2,3,4,6,7,12,14,15,21,23,26,30,31],[0,2,3,4,7,8,10,12,15,16,18,21,23,26,31],[0,2,3,4,12,16,18,20,21,22,23,26,30,31],[0,2,3,8,10,12,15,16,18,21,23,24,26,29,31],[0,2,3,12,14,15,16,18,21,23,26,28,29,30,31],[0,3,4,7,8,11,12,15,16,19,21,23,26,27,31],[0,3,4,7,12,15,16,19,20,21,23,26,27,30,31],[0,3,8,11,12,15,16,19,21,23,24,26,27,29,31],[0,3,12,15,16,19,21,23,26,27,28,29,30,31]]
  | 4198408 => [[0,2,3,4,6,12,15,22,31],[0,2,3,12,14,15,22,30,31],[0,3,4,7,12,15,22,23,31],[0,3,12,15,22,23,30,31]]
  | 37752840 => [[0,1,2,3,4,6,8,9,12,15,16,22,25,31],[0,1,2,3,4,6,12,13,15,16,20,22,25,29,31],[0,1,2,3,8,9,12,14,15,16,22,24,25,30,31],[0,1,2,3,12,13,14,15,16,22,25,28,29,30,31],[0,1,3,4,5,7,12,13,15,22,23,25,29,31],[0,1,3,4,7,8,9,12,15,16,17,22,23,25,31],[0,1,3,4,12,16,17,20,21,22,23,25,29,31],[0,1,3,8,9,12,15,16,17,22,23,24,25,30,31],[0,1,3,12,13,15,16,17,22,23,25,28,29,30,31],[0,2,3,4,6,8,11,12,15,16,18,22,25,27,31],[0,2,3,4,6,12,15,16,18,20,22,25,27,29,31],[0,2,3,8,10,11,12,14,15,22,25,27,30,31],[0,2,3,8,12,16,18,22,24,25,26,27,30,31],[0,2,3,12,14,15,16,18,22,25,27,28,29,30,31],[0,3,4,7,8,11,12,15,16,19,22,23,25,27,31],[0,3,4,7,12,15,16,19,20,22,23,25,27,29,31],[0,3,8,11,12,15,16,19,22,23,24,25,27,30,31],[0,3,12,15,16,19,22,23,25,27,28,29,30,31]]
  | 33558536 => [[0,1,3,8,9,12,15,25,31],[0,1,3,12,13,15,25,29,31],[0,3,8,11,12,15,25,27,31],[0,3,12,15,25,27,29,31]]
  | 67112968 => [[0,2,3,8,10,12,15,26,31],[0,2,3,12,14,15,26,30,31],[0,3,8,11,12,15,26,27,31],[0,3,12,15,26,27,30,31]]
  | 8200 => [[0,1,3,13,31],[0,3,13,15,31]]
  | 1056776 => [[0,1,3,4,5,13,20,23,31],[0,1,3,13,20,21,23,29,31],[0,3,4,7,13,15,20,23,31],[0,3,13,15,20,23,29,31]]
  | 68165640 => [[0,1,2,3,4,5,8,12,13,20,22,23,26,30,31],[0,1,2,3,4,5,8,13,16,18,20,23,26,31],[0,1,2,3,8,13,16,18,20,21,23,24,26,29,31],[0,1,2,3,8,13,20,21,22,23,26,28,29,30,31],[0,1,3,4,5,8,9,12,13,20,23,26,27,30,31],[0,1,3,4,5,8,9,13,16,19,20,23,26,27,31],[0,1,3,8,9,13,16,20,24,25,26,27,29,31],[0,1,3,8,9,13,20,21,23,26,27,28,29,30,31],[0,1,3,13,16,17,19,20,21,23,26,27,29,31],[0,2,3,4,6,7,13,15,20,22,23,26,30,31],[0,2,3,4,7,8,10,13,15,16,18,20,23,26,31],[0,2,3,4,8,10,12,13,14,15,20,26,30,31],[0,2,3,8,10,13,15,16,18,20,23,24,26,29,31],[0,2,3,8,10,13,15,20,22,23,26,28,29,30,31],[0,3,4,7,8,11,12,13,15,20,23,26,27,30,31],[0,3,4,7,8,11,13,15,16,19,20,23,26,27,31],[0,3,8,11,13,15,16,19,20,23,24,26,27,29,31],[0,3,8,11,13,15,20,23,26,27,28,29,30,31]]
  | 4202504 => [[0,1,2,3,4,13,22,31],[0,1,3,4,5,13,22,23,31],[0,2,3,4,6,13,15,22,31],[0,3,4,7,13,15,22,23,31]]
  | 20979720 => [[0,1,2,3,4,8,9,12,13,22,24,26,27,30,31],[0,1,2,3,4,8,9,13,16,18,22,24,27,31],[0,1,2,3,4,13,16,18,20,22,24,25,27,29,31],[0,1,2,3,4,13,22,24,25,26,27,28,29,30,31],[0,1,3,4,5,8,9,12,13,22,23,24,27,30,31],[0,1,3,4,5,8,9,13,16,19,22,23,24,27,31],[0,1,3,4,5,13,16,20,21,22,23,24,29,31],[0,1,3,4,5,13,22,23,24,25,27,28,29,30,31],[0,1,3,13,16,17,19,22,23,24,25,27,29,31],[0,2,3,4,6,8,11,13,15,16,18,22,24,27,31],[0,2,3,4,6,8,12,13,14,15,22,24,30,31],[0,2,3,4,6,13,15,16,18,20,22,24,27,29,31],[0,2,3,4,6,13,15,22,24,26,27,28,29,30,31],[0,2,3,8,10,11,13,15,22,24,26,27,30,31],[0,3,4,7,8,11,12,13,15,22,23,24,27,30,31],[0,3,4,7,8,11,13,15,16,19,22,23,24,27,31],[0,3,4,7,13,15,16,19,20,22,23,24,27,29,31],[0,3,4,7,13,15,22,23,24,27,28,29,30,31]]
  | 16785416 => [[0,1,3,8,9,13,24,27,31],[0,1,3,13,24,25,27,29,31],[0,3,8,11,13,15,24,27,31],[0,3,13,15,24,27,29,31]]
  | 67117064 => [[0,1,2,3,8,13,26,31],[0,1,3,8,9,13,26,27,31],[0,2,3,8,10,13,15,26,31],[0,3,8,11,13,15,26,27,31]]
  | 16392 => [[0,2,3,14,31],[0,3,14,15,31]]
  | 1064968 => [[0,2,3,4,6,14,20,23,31],[0,2,3,14,20,22,23,30,31],[0,3,4,7,14,15,20,23,31],[0,3,14,15,20,23,30,31]]
  | 34619400 => [[0,1,2,3,4,6,8,12,14,20,21,23,25,29,31],[0,1,2,3,4,6,8,14,16,17,20,23,25,31],[0,1,2,3,8,14,16,17,20,22,23,24,25,30,31],[0,1,2,3,8,14,20,21,22,23,25,28,29,30,31],[0,1,3,4,5,7,14,15,20,21,23,25,29,31],[0,1,3,4,7,8,9,14,15,16,17,20,23,25,31],[0,1,3,4,8,9,12,13,14,15,20,25,29,31],[0,1,3,8,9,14,15,16,17,20,23,24,25,30,31],[0,1,3,8,9,14,15,20,21,23,25,28,29,30,31],[0,2,3,4,6,8,10,12,14,20,23,25,27,29,31],[0,2,3,4,6,8,10,14,16,19,20,23,25,27,31],[0,2,3,8,10,14,16,20,24,25,26,27,30,31],[0,2,3,8,10,14,20,22,23,25,27,28,29,30,31],[0,2,3,14,16,18,19,20,22,23,25,27,30,31],[0,3,4,7,8,11,12,14,15,20,23,25,27,29,31],[0,3,4,7,8,11,14,15,16,19,20,23,25,27,31],[0,3,8,11,14,15,16,19,20,23,24,25,27,30,31],[0,3,8,11,14,15,20,23,25,27,28,29,30,31]]
  | 2113544 => [[0,1,2,3,4,14,21,31],[0,1,3,4,5,14,15,21,31],[0,2,3,4,6,14,21,23,31],[0,3,4,7,14,15,21,23,31]]
  | 18890760 => [[0,1,2,3,4,8,10,12,14,21,24,25,27,29,31],[0,1,2,3,4,8,10,14,16,17,21,24,27,31],[0,1,2,3,4,14,16,17,20,21,24,26,27,30,31],[0,1,2,3,4,14,21,24,25,26,27,28,29,30,31],[0,1,3,4,5,8,11,14,15,16,17,21,24,27,31],[0,1,3,4,5,8,12,13,14,15,21,24,29,31],[0,1,3,4,5,14,15,16,17,20,21,24,27,30,31],[0,1,3,4,5,14,15,21,24,25,27,28,29,30,31],[0,1,3,8,9,11,14,15,21,24,25,27,29,31],[0,2,3,4,6,8,10,12,14,21,23,24,27,29,31],[0,2,3,4,6,8,10,14,16,19,21,23,24,27,31],[0,2,3,4,6,14,16,20,21,22,23,24,30,31],[0,2,3,4,6,14,21,23,24,26,27,28,29,30,31],[0,2,3,14,16,18,19,21,23,24,26,27,30,31],[0,3,4,7,8,11,12,14,15,21,23,24,27,29,31],[0,3,4,7,8,11,14,15,16,19,21,23,24,27,31],[0,3,4,7,14,15,16,19,20,21,23,24,27,30,31],[0,3,4,7,14,15,21,23,24,27,28,29,30,31]]
  | 16793608 => [[0,2,3,8,10,14,24,27,31],[0,2,3,14,24,26,27,30,31],[0,3,8,11,14,15,24,27,31],[0,3,14,15,24,27,30,31]]
  | 33570824 => [[0,1,2,3,8,14,25,31],[0,1,3,8,9,14,15,25,31],[0,2,3,8,10,14,25,27,31],[0,3,8,11,14,15,25,27,31]]
  | 1048584 => [[0,3,20,23,31]]
  | 34603016 => [[0,1,3,16,17,20,23,25,31],[0,1,3,20,21,23,25,29,31],[0,3,16,19,20,23,25,27,31],[0,3,20,23,25,27,29,31]]
  | 68157448 => [[0,2,3,16,18,20,23,26,31],[0,2,3,20,22,23,26,30,31],[0,3,16,19,20,23,26,27,31],[0,3,20,23,26,27,30,31]]
  | 2097160 => [[0,1,3,21,31],[0,3,21,23,31]]
  | 18874376 => [[0,1,3,16,17,21,24,27,31],[0,1,3,21,24,25,27,29,31],[0,3,16,19,21,23,24,27,31],[0,3,21,23,24,27,29,31]]
  | 69206024 => [[0,1,2,3,16,21,26,31],[0,1,3,16,17,21,26,27,31],[0,2,3,16,18,21,23,26,31],[0,3,16,19,21,23,26,27,31]]
  | 4194312 => [[0,2,3,22,31],[0,3,22,23,31]]
  | 20971528 => [[0,2,3,16,18,22,24,27,31],[0,2,3,22,24,26,27,30,31],[0,3,16,19,22,23,24,27,31],[0,3,22,23,24,27,30,31]]
  | 37748744 => [[0,1,2,3,16,22,25,31],[0,1,3,16,17,22,23,25,31],[0,2,3,16,18,22,25,27,31],[0,3,16,19,22,23,25,27,31]]
  | 16777224 => [[0,3,24,27,31]]
  | 33554440 => [[0,1,3,25,31],[0,3,25,27,31]]
  | 67108872 => [[0,2,3,26,31],[0,3,26,27,31]]
  | 32 => [[0,5,31]]
  | 1056 => [[0,5,10,15,31]]
  | 525344 => [[0,1,2,3,5,10,15,19,31],[0,1,5,10,11,15,19,27,31],[0,2,5,7,10,15,19,23,31],[0,5,10,15,19,23,27,31]]
  | 268960800 => [[0,1,2,3,4,5,8,10,12,15,16,19,28,31],[0,1,2,3,4,5,10,14,15,16,18,19,28,30,31],[0,1,2,3,5,8,10,13,15,16,17,19,28,29,31],[0,1,2,3,5,10,15,16,17,18,19,28,29,30,31],[0,1,4,5,8,10,11,12,15,16,19,24,27,28,31],[0,1,4,5,10,11,14,15,16,19,26,27,28,30,31],[0,1,5,8,9,10,11,13,15,19,27,28,29,31],[0,1,5,8,10,16,17,19,24,25,27,28,29,31],[0,1,5,10,11,15,16,17,19,26,27,28,29,30,31],[0,2,4,5,6,7,10,14,15,19,23,28,30,31],[0,2,4,5,7,8,10,12,15,16,19,20,23,28,31],[0,2,4,5,10,16,18,19,20,22,23,28,30,31],[0,2,5,7,8,10,13,15,16,19,21,23,28,29,31],[0,2,5,7,10,15,16,18,19,21,23,28,29,30,31],[0,4,5,8,10,12,15,16,19,20,23,24,27,28,31],[0,4,5,10,14,15,16,19,20,23,26,27,28,30,31],[0,5,8,10,13,15,16,19,21,23,24,27,28,29,31],[0,5,10,15,16,19,21,23,26,27,28,29,30,31]]
  | 4195360 => [[0,2,4,5,6,10,15,22,31],[0,2,5,7,10,15,22,23,31],[0,4,5,10,14,15,22,30,31],[0,5,10,15,22,23,30,31]]
  | 37749792 => [[0,1,2,3,5,7,10,11,15,22,23,25,27,31],[0,1,2,4,5,6,8,9,10,15,16,22,25,31],[0,1,2,4,5,6,10,11,15,16,18,22,25,27,31],[0,1,2,5,7,8,9,10,15,16,17,22,23,25,31],[0,1,2,5,10,16,17,18,19,22,23,25,27,31],[0,1,4,5,8,9,10,14,15,16,22,24,25,30,31],[0,1,4,5,10,11,14,15,16,22,25,26,27,30,31],[0,1,5,8,9,10,15,16,17,22,23,24,25,30,31],[0,1,5,10,11,15,16,17,22,23,25,26,27,30,31],[0,2,4,5,6,8,10,13,15,16,20,22,25,29,31],[0,2,4,5,6,10,15,16,18,20,22,25,27,29,31],[0,2,5,7,8,10,13,15,16,21,22,23,25,29,31],[0,2,5,7,10,15,16,18,21,22,23,25,27,29,31],[0,4,5,8,10,12,13,14,15,22,25,29,30,31],[0,4,5,8,10,16,20,22,24,25,28,29,30,31],[0,4,5,10,14,15,16,20,22,25,26,27,29,30,31],[0,5,8,10,13,15,16,21,22,23,24,25,29,30,31],[0,5,10,15,16,21,22,23,25,26,27,29,30,31]]
  | 33555488 => [[0,1,5,8,9,10,15,25,31],[0,1,5,10,11,15,25,27,31],[0,5,8,10,13,15,25,29,31],[0,5,10,15,25,27,29,31]]
  | 268436512 => [[0,4,5,8,10,12,15,28,31],[0,4,5,10,14,15,28,30,31],[0,5,8,10,13,15,28,29,31],[0,5,10,15,28,29,30,31]]
  | 2080 => [[0,1,5,11,31],[0,5,11,15,31]]
  | 264224 => [[0,1,2,3,5,11,18,23,31],[0,1,5,11,18,19,23,27,31],[0,2,5,7,11,15,18,23,31],[0,5,11,15,18,23,27,31]]
  | 268699680 => [[0,1,2,3,4,5,8,10,11,18,22,23,28,30,31],[0,1,2,3,4,5,8,11,16,18,20,23,28,31],[0,1,2,3,5,8,9,10,11,18,23,28,29,30,31],[0,1,2,3,5,8,9,11,16,18,21,23,28,29,31],[0,1,4,5,8,11,16,18,19,20,23,24,27,28,31],[0,1,4,5,8,11,18,19,22,23,26,27,28,30,31],[0,1,5,8,9,11,16,18,24,25,27,28,29,31],[0,1,5,8,9,11,18,19,23,26,27,28,29,30,31],[0,1,5,11,16,17,18,19,21,23,27,28,29,31],[0,2,4,5,6,7,11,15,18,22,23,28,30,31],[0,2,4,5,7,8,11,12,15,16,18,20,23,28,31],[0,2,4,5,8,10,11,12,14,15,18,28,30,31],[0,2,5,7,8,10,11,13,15,18,23,28,29,30,31],[0,2,5,7,8,11,13,15,16,18,21,23,28,29,31],[0,4,5,8,11,12,15,16,18,20,23,24,27,28,31],[0,4,5,8,11,12,15,18,22,23,26,27,28,30,31],[0,5,8,11,13,15,16,18,21,23,24,27,28,29,31],[0,5,8,11,13,15,18,23,26,27,28,29,30,31]]
  | 4196384 => [[0,1,2,3,5,11,22,23,31],[0,1,2,4,5,11,22,31],[0,2,4,5,6,11,15,22,31],[0,2,5,7,11,15,22,23,31]]
  | 20973600 => [[0,1,2,3,5,8,9,10,11,22,23,24,29,30,31],[0,1,2,3,5,8,9,11,16,21,22,23,24,29,31],[0,1,2,3,5,11,16,18,19,22,23,24,27,31],[0,1,2,3,5,11,22,23,24,25,26,27,29,30,31],[0,1,2,4,5,8,9,10,11,22,24,28,29,30,31],[0,1,2,4,5,8,9,11,16,20,22,24,29,31],[0,1,2,4,5,11,16,18,20,22,24,25,27,29,31],[0,1,2,4,5,11,22,24,25,26,27,28,29,30,31],[0,1,5,11,16,17,21,22,23,24,25,27,29,31],[0,2,4,5,6,8,10,11,14,15,22,24,30,31],[0,2,4,5,6,8,11,13,15,16,20,22,24,29,31],[0,2,4,5,6,11,15,16,18,20,22,24,27,29,31],[0,2,4,5,6,11,15,22,24,26,27,28,29,30,31],[0,2,5,7,8,10,11,13,15,22,23,24,29,30,31],[0,2,5,7,8,11,13,15,16,21,22,23,24,29,31],[0,2,5,7,11,15,16,18,21,22,23,24,27,29,31],[0,2,5,7,11,15,22,23,24,26,27,29,30,31],[0,4,5,8,11,12,13,15,22,24,28,29,30,31]]
  | 16779296 => [[0,1,5,8,9,11,24,29,31],[0,1,5,11,24,25,27,29,31],[0,5,8,11,13,15,24,29,31],[0,5,11,15,24,27,29,31]]
  | 268437536 => [[0,1,4,5,8,11,28,31],[0,1,5,8,9,11,28,29,31],[0,4,5,8,11,12,15,28,31],[0,5,8,11,13,15,28,29,31]]
  | 16416 => [[0,4,5,14,31],[0,5,14,15,31]]
  | 278560 => [[0,2,4,5,6,14,18,23,31],[0,2,5,7,14,15,18,23,31],[0,4,5,14,18,22,23,30,31],[0,5,14,15,18,23,30,31]]
  | 33832992 => [[0,1,2,3,5,7,14,15,18,19,23,25,27,31],[0,1,2,4,5,6,8,10,14,18,19,23,25,27,31],[0,1,2,4,5,6,8,14,16,17,18,23,25,31],[0,1,2,5,7,8,9,14,15,16,17,18,23,25,31],[0,1,2,5,8,9,10,11,14,15,18,25,27,31],[0,1,4,5,8,14,16,17,18,22,23,24,25,30,31],[0,1,4,5,8,14,18,19,22,23,25,26,27,30,31],[0,1,5,8,9,14,15,16,17,18,23,24,25,30,31],[0,1,5,8,9,14,15,18,19,23,25,26,27,30,31],[0,2,4,5,6,8,10,12,14,18,23,25,27,29,31],[0,2,4,5,6,8,12,14,16,18,21,23,25,29,31],[0,2,5,7,8,10,13,14,15,18,23,25,27,29,31],[0,2,5,7,8,13,14,15,16,18,21,23,25,29,31],[0,4,5,8,12,14,16,18,24,25,28,29,30,31],[0,4,5,8,12,14,18,22,23,25,26,27,29,30,31],[0,4,5,14,16,18,20,21,22,23,25,29,30,31],[0,5,8,13,14,15,16,18,21,23,24,25,29,30,31],[0,5,8,13,14,15,18,23,25,26,27,29,30,31]]
  | 540704 => [[0,1,2,3,5,14,15,19,31],[0,1,2,4,5,14,19,31],[0,2,4,5,6,14,19,23,31],[0,2,5,7,14,15,19,23,31]]
  | 17317920 => [[0,1,2,3,5,8,10,11,14,15,19,24,27,31],[0,1,2,3,5,8,13,14,15,16,17,19,24,29,31],[0,1,2,3,5,14,15,16,17,18,19,24,29,30,31],[0,1,2,3,5,14,15,19,24,25,26,27,29,30,31],[0,1,2,4,5,8,10,12,14,19,24,25,27,29,31],[0,1,2,4,5,8,12,14,16,17,19,24,29,31],[0,1,2,4,5,14,16,17,18,19,24,28,29,30,31],[0,1,2,4,5,14,19,24,25,26,27,28,29,30,31],[0,1,5,8,9,13,14,15,19,24,25,27,29,31],[0,2,4,5,6,8,10,12,14,19,23,24,27,29,31],[0,2,4,5,6,8,12,14,16,19,21,23,24,29,31],[0,2,4,5,6,14,16,18,19,22,23,24,30,31],[0,2,4,5,6,14,19,23,24,26,27,28,29,30,31],[0,2,5,7,8,10,13,14,15,19,23,24,27,29,31],[0,2,5,7,8,13,14,15,16,19,21,23,24,29,31],[0,2,5,7,14,15,16,18,19,21,23,24,29,30,31],[0,2,5,7,14,15,19,23,24,26,27,29,30,31],[0,4,5,14,16,19,20,21,23,24,28,29,30,31]]
  | 16793632 => [[0,4,5,8,12,14,24,29,31],[0,4,5,14,24,28,29,30,31],[0,5,8,13,14,15,24,29,31],[0,5,14,15,24,29,30,31]]
  | 33570848 => [[0,1,4,5,8,14,25,31],[0,1,5,8,9,14,15,25,31],[0,4,5,8,12,14,25,29,31],[0,5,8,13,14,15,25,29,31]]
  | 262176 => [[0,5,18,23,31]]
  | 33816608 => [[0,1,5,16,17,18,23,25,31],[0,1,5,18,19,23,25,27,31],[0,5,16,18,21,23,25,29,31],[0,5,18,23,25,27,29,31]]
  | 268697632 => [[0,4,5,16,18,20,23,28,31],[0,4,5,18,22,23,28,30,31],[0,5,16,18,21,23,28,29,31],[0,5,18,23,28,29,30,31]]
  | 524320 => [[0,1,5,19,31],[0,5,19,23,31]]
  | 17301536 => [[0,1,5,16,17,19,24,29,31],[0,1,5,19,24,25,27,29,31],[0,5,16,19,21,23,24,29,31],[0,5,19,23,24,27,29,31]]
  | 268959776 => [[0,1,4,5,16,19,28,31],[0,1,5,16,17,19,28,29,31],[0,4,5,16,19,20,23,28,31],[0,5,16,19,21,23,28,29,31]]
  | 4194336 => [[0,4,5,22,31],[0,5,22,23,31]]
  | 20971552 => [[0,4,5,16,20,22,24,29,31],[0,4,5,22,24,28,29,30,31],[0,5,16,21,22,23,24,29,31],[0,5,22,23,24,29,30,31]]
  | 37748768 => [[0,1,4,5,16,22,25,31],[0,1,5,16,17,22,23,25,31],[0,4,5,16,20,22,25,29,31],[0,5,16,21,22,23,25,29,31]]
  | 16777248 => [[0,5,24,29,31]]
  | 33554464 => [[0,1,5,25,31],[0,5,25,29,31]]
  | 268435488 => [[0,4,5,28,31],[0,5,28,29,31]]
  | 64 => [[0,6,31]]
  | 576 => [[0,6,9,15,31]]
  | 524864 => [[0,1,2,3,6,9,15,19,31],[0,1,6,7,9,15,19,23,31],[0,2,6,9,11,15,19,27,31],[0,6,9,15,19,23,27,31]]
  | 268960320 => [[0,1,2,3,4,6,8,9,12,15,16,19,28,31],[0,1,2,3,4,6,9,13,15,16,17,19,28,29,31],[0,1,2,3,6,8,9,14,15,16,18,19,28,30,31],[0,1,2,3,6,9,15,16,17,18,19,28,29,30,31],[0,1,4,5,6,7,9,13,15,19,23,28,29,31],[0,1,4,6,7,8,9,12,15,16,19,20,23,28,31],[0,1,4,6,9,16,17,19,20,21,23,28,29,31],[0,1,6,7,8,9,14,15,16,19,22,23,28,30,31],[0,1,6,7,9,15,16,17,19,22,23,28,29,30,31],[0,2,4,6,8,9,11,12,15,16,19,24,27,28,31],[0,2,4,6,9,11,13,15,16,19,25,27,28,29,31],[0,2,6,8,9,10,11,14,15,19,27,28,30,31],[0,2,6,8,9,16,18,19,24,26,27,28,30,31],[0,2,6,9,11,15,16,18,19,25,27,28,29,30,31],[0,4,6,8,9,12,15,16,19,20,23,24,27,28,31],[0,4,6,9,13,15,16,19,20,23,25,27,28,29,31],[0,6,8,9,14,15,16,19,22,23,24,27,28,30,31],[0,6,9,15,16,19,22,23,25,27,28,29,30,31]]
  | 2097728 => [[0,1,4,5,6,9,15,21,31],[0,1,6,7,9,15,21,23,31],[0,4,6,9,13,15,21,29,31],[0,6,9,15,21,23,29,31]]
  | 69206592 => [[0,1,2,3,6,7,9,11,15,21,23,26,27,31],[0,1,2,4,5,6,8,9,10,15,16,21,26,31],[0,1,2,4,5,6,9,11,15,16,17,21,26,27,31],[0,1,2,6,7,8,9,10,15,16,18,21,23,26,31],[0,1,2,6,9,16,17,18,19,21,23,26,27,31],[0,1,4,5,6,8,9,14,15,16,20,21,26,30,31],[0,1,4,5,6,9,15,16,17,20,21,26,27,30,31],[0,1,6,7,8,9,14,15,16,21,22,23,26,30,31],[0,1,6,7,9,15,16,17,21,22,23,26,27,30,31],[0,2,4,6,8,9,10,13,15,16,21,24,26,29,31],[0,2,4,6,9,11,13,15,16,21,25,26,27,29,31],[0,2,6,8,9,10,15,16,18,21,23,24,26,29,31],[0,2,6,9,11,15,16,18,21,23,25,26,27,29,31],[0,4,6,8,9,12,13,14,15,21,26,29,30,31],[0,4,6,8,9,16,20,21,24,26,28,29,30,31],[0,4,6,9,13,15,16,20,21,25,26,27,29,30,31],[0,6,8,9,14,15,16,21,22,23,24,26,29,30,31],[0,6,9,15,16,21,22,23,25,26,27,29,30,31]]
  | 67109440 => [[0,2,6,8,9,10,15,26,31],[0,2,6,9,11,15,26,27,31],[0,6,8,9,14,15,26,30,31],[0,6,9,15,26,27,30,31]]
  | 268436032 => [[0,4,6,8,9,12,15,28,31],[0,4,6,9,13,15,28,29,31],[0,6,8,9,14,15,28,30,31],[0,6,9,15,28,29,30,31]]
  | 2112 => [[0,2,6,11,31],[0,6,11,15,31]]
  | 133184 => [[0,1,2,3,6,11,17,23,31],[0,1,6,7,11,15,17,23,31],[0,2,6,11,17,19,23,27,31],[0,6,11,15,17,23,27,31]]
  | 268568640 => [[0,1,2,3,4,6,8,9,11,17,21,23,28,29,31],[0,1,2,3,4,6,8,11,16,17,20,23,28,31],[0,1,2,3,6,8,9,10,11,17,23,28,29,30,31],[0,1,2,3,6,8,10,11,16,17,22,23,28,30,31],[0,1,4,5,6,7,11,15,17,21,23,28,29,31],[0,1,4,6,7,8,11,12,15,16,17,20,23,28,31],[0,1,4,6,8,9,11,12,13,15,17,28,29,31],[0,1,6,7,8,9,11,14,15,17,23,28,29,30,31],[0,1,6,7,8,11,14,15,16,17,22,23,28,30,31],[0,2,4,6,8,11,16,17,19,20,23,24,27,28,31],[0,2,4,6,8,11,17,19,21,23,25,27,28,29,31],[0,2,6,8,10,11,16,17,24,26,27,28,30,31],[0,2,6,8,10,11,17,19,23,25,27,28,29,30,31],[0,2,6,11,16,17,18,19,22,23,27,28,30,31],[0,4,6,8,11,12,15,16,17,20,23,24,27,28,31],[0,4,6,8,11,12,15,17,21,23,25,27,28,29,31],[0,6,8,11,14,15,16,17,22,23,24,27,28,30,31],[0,6,8,11,14,15,17,23,25,27,28,29,30,31]]
  | 2099264 => [[0,1,2,3,6,11,21,23,31],[0,1,2,4,6,11,21,31],[0,1,4,5,6,11,15,21,31],[0,1,6,7,11,15,21,23,31]]
  | 18876480 => [[0,1,2,3,6,8,9,10,11,21,23,24,29,30,31],[0,1,2,3,6,8,10,11,16,21,22,23,24,30,31],[0,1,2,3,6,11,16,17,19,21,23,24,27,31],[0,1,2,3,6,11,21,23,24,25,26,27,29,30,31],[0,1,2,4,6,8,9,10,11,21,24,28,29,30,31],[0,1,2,4,6,8,10,11,16,20,21,24,30,31],[0,1,2,4,6,11,16,17,20,21,24,26,27,30,31],[0,1,2,4,6,11,21,24,25,26,27,28,29,30,31],[0,1,4,5,6,8,9,11,13,15,21,24,29,31],[0,1,4,5,6,8,11,14,15,16,20,21,24,30,31],[0,1,4,5,6,11,15,16,17,20,21,24,27,30,31],[0,1,4,5,6,11,15,21,24,25,27,28,29,30,31],[0,1,6,7,8,9,11,14,15,21,23,24,29,30,31],[0,1,6,7,8,11,14,15,16,21,22,23,24,30,31],[0,1,6,7,11,15,16,17,21,22,23,24,27,30,31],[0,1,6,7,11,15,21,23,24,25,27,29,30,31],[0,2,6,11,16,18,21,22,23,24,26,27,30,31],[0,4,6,8,11,12,14,15,21,24,28,29,30,31]]
  | 16779328 => [[0,2,6,8,10,11,24,30,31],[0,2,6,11,24,26,27,30,31],[0,6,8,11,14,15,24,30,31],[0,6,11,15,24,27,30,31]]
  | 268437568 => [[0,2,4,6,8,11,28,31],[0,2,6,8,10,11,28,30,31],[0,4,6,8,11,12,15,28,31],[0,6,8,11,14,15,28,30,31]]
  | 8256 => [[0,4,6,13,31],[0,6,13,15,31]]
  | 139328 => [[0,1,4,5,6,13,17,23,31],[0,1,6,7,13,15,17,23,31],[0,4,6,13,17,21,23,29,31],[0,6,13,15,17,23,29,31]]
  | 67248192 => [[0,1,2,3,6,7,13,15,17,19,23,26,27,31],[0,1,2,4,5,6,8,9,13,17,19,23,26,27,31],[0,1,2,4,5,6,8,13,16,17,18,23,26,31],[0,1,2,6,7,8,10,13,15,16,17,18,23,26,31],[0,1,2,6,8,9,10,11,13,15,17,26,27,31],[0,1,4,5,6,8,9,12,13,17,23,26,27,30,31],[0,1,4,5,6,8,12,13,16,17,22,23,26,30,31],[0,1,6,7,8,9,13,14,15,17,23,26,27,30,31],[0,1,6,7,8,13,14,15,16,17,22,23,26,30,31],[0,2,4,6,8,13,16,17,18,21,23,24,26,29,31],[0,2,4,6,8,13,17,19,21,23,25,26,27,29,31],[0,2,6,8,10,13,15,16,17,18,23,24,26,29,31],[0,2,6,8,10,13,15,17,19,23,25,26,27,29,31],[0,4,6,8,12,13,16,17,24,26,28,29,30,31],[0,4,6,8,12,13,17,21,23,25,26,27,29,30,31],[0,4,6,13,16,17,20,21,22,23,26,29,30,31],[0,6,8,13,14,15,16,17,22,23,24,26,29,30,31],[0,6,8,13,14,15,17,23,25,26,27,29,30,31]]
  | 532544 => [[0,1,2,3,6,13,15,19,31],[0,1,2,4,6,13,19,31],[0,1,4,5,6,13,19,23,31],[0,1,6,7,13,15,19,23,31]]
  | 17309760 => [[0,1,2,3,6,8,9,11,13,15,19,24,27,31],[0,1,2,3,6,8,13,14,15,16,18,19,24,30,31],[0,1,2,3,6,13,15,16,17,18,19,24,29,30,31],[0,1,2,3,6,13,15,19,24,25,26,27,29,30,31],[0,1,2,4,6,8,9,12,13,19,24,26,27,30,31],[0,1,2,4,6,8,12,13,16,18,19,24,30,31],[0,1,2,4,6,13,16,17,18,19,24,28,29,30,31],[0,1,2,4,6,13,19,24,25,26,27,28,29,30,31],[0,1,4,5,6,8,9,12,13,19,23,24,27,30,31],[0,1,4,5,6,8,12,13,16,19,22,23,24,30,31],[0,1,4,5,6,13,16,17,19,21,23,24,29,31],[0,1,4,5,6,13,19,23,24,25,27,28,29,30,31],[0,1,6,7,8,9,13,14,15,19,23,24,27,30,31],[0,1,6,7,8,13,14,15,16,19,22,23,24,30,31],[0,1,6,7,13,15,16,17,19,22,23,24,29,30,31],[0,1,6,7,13,15,19,23,24,25,27,29,30,31],[0,2,6,8,10,13,14,15,19,24,26,27,30,31],[0,4,6,13,16,19,20,22,23,24,28,29,30,31]]
  | 16785472 => [[0,4,6,8,12,13,24,30,31],[0,4,6,13,24,28,29,30,31],[0,6,8,13,14,15,24,30,31],[0,6,13,15,24,29,30,31]]
  | 67117120 => [[0,2,4,6,8,13,26,31],[0,2,6,8,10,13,15,26,31],[0,4,6,8,12,13,26,30,31],[0,6,8,13,14,15,26,30,31]]
  | 131136 => [[0,6,17,23,31]]
  | 67240000 => [[0,2,6,16,17,18,23,26,31],[0,2,6,17,19,23,26,27,31],[0,6,16,17,22,23,26,30,31],[0,6,17,23,26,27,30,31]]
  | 268566592 => [[0,4,6,16,17,20,23,28,31],[0,4,6,17,21,23,28,29,31],[0,6,16,17,22,23,28,30,31],[0,6,17,23,28,29,30,31]]
  | 524352 => [[0,2,6,19,31],[0,6,19,23,31]]
  | 17301568 => [[0,2,6,16,18,19,24,30,31],[0,2,6,19,24,26,27,30,31],[0,6,16,19,22,23,24,30,31],[0,6,19,23,24,27,30,31]]
  | 268959808 => [[0,2,4,6,16,19,28,31],[0,2,6,16,18,19,28,30,31],[0,4,6,16,19,20,23,28,31],[0,6,16,19,22,23,28,30,31]]
  | 2097216 => [[0,4,6,21,31],[0,6,21,23,31]]
  | 18874432 => [[0,4,6,16,20,21,24,30,31],[0,4,6,21,24,28,29,30,31],[0,6,16,21,22,23,24,30,31],[0,6,21,23,24,29,30,31]]
  | 69206080 => [[0,2,4,6,16,21,26,31],[0,2,6,16,18,21,23,26,31],[0,4,6,16,20,21,26,30,31],[0,6,16,21,22,23,26,30,31]]
  | 16777280 => [[0,6,24,30,31]]
  | 67108928 => [[0,2,6,26,31],[0,6,26,30,31]]
  | 268435520 => [[0,4,6,28,31],[0,6,28,30,31]]
  | 128 => [[0,7,31]]
  | 640 => [[0,1,7,9,31],[0,7,9,15,31]]
  | 262784 => [[0,1,2,3,7,9,18,27,31],[0,1,7,9,18,19,23,27,31],[0,2,7,9,11,15,18,27,31],[0,7,9,15,18,23,27,31]]
  | 268698240 => [[0,1,2,3,4,5,6,7,9,18,27,28,29,30,31],[0,1,2,3,4,5,7,9,16,18,25,27,28,29,31],[0,1,2,3,4,6,7,8,9,18,26,27,28,30,31],[0,1,2,3,4,7,8,9,16,18,24,27,28,31],[0,1,4,5,7,9,16,18,20,21,23,28,29,31],[0,1,4,5,7,9,18,19,22,23,27,28,29,30,31],[0,1,4,7,8,9,16,18,19,20,23,24,27,28,31],[0,1,4,7,8,9,18,19,22,23,26,27,28,30,31],[0,1,7,9,16,17,18,19,23,25,27,28,29,31],[0,2,4,6,7,8,9,12,14,15,18,28,30,31],[0,2,4,6,7,9,11,13,15,18,27,28,29,30,31],[0,2,4,7,8,9,11,12,15,16,18,24,27,28,31],[0,2,4,7,9,11,13,15,16,18,25,27,28,29,31],[0,2,7,8,9,10,11,15,18,26,27,28,30,31],[0,4,7,8,9,12,15,16,18,20,23,24,27,28,31],[0,4,7,8,9,12,15,18,22,23,26,27,28,30,31],[0,4,7,9,13,15,16,18,20,23,25,27,28,29,31],[0,4,7,9,13,15,18,22,23,27,28,29,30,31]]
  | 1049216 => [[0,1,4,5,7,9,20,29,31],[0,1,7,9,20,21,23,29,31],[0,4,7,9,13,15,20,29,31],[0,7,9,15,20,23,29,31]]
  | 68158080 => [[0,1,2,3,4,5,6,7,9,20,26,27,29,30,31],[0,1,2,3,4,5,7,9,16,20,25,26,27,29,31],[0,1,2,3,7,9,16,18,19,20,23,26,27,31],[0,1,2,3,7,9,20,21,22,23,26,27,29,30,31],[0,1,2,4,5,6,7,8,9,20,26,28,29,30,31],[0,1,2,4,5,7,8,9,16,20,24,26,29,31],[0,1,2,7,8,9,16,18,20,21,23,24,26,29,31],[0,1,2,7,8,9,20,21,22,23,26,28,29,30,31],[0,1,7,9,16,17,20,21,23,25,26,27,29,31],[0,2,4,6,7,8,9,10,14,15,20,26,30,31],[0,2,4,6,7,9,11,13,15,20,26,27,29,30,31],[0,2,4,7,8,9,10,13,15,16,20,24,26,29,31],[0,2,4,7,9,11,13,15,16,20,25,26,27,29,31],[0,2,7,8,9,10,15,16,18,20,23,24,26,29,31],[0,2,7,8,9,10,15,20,22,23,26,28,29,30,31],[0,2,7,9,11,15,16,18,20,23,25,26,27,29,31],[0,2,7,9,11,15,20,22,23,26,27,29,30,31],[0,4,7,8,9,12,13,15,20,26,28,29,30,31]]
  | 67109504 => [[0,1,2,3,7,9,26,27,31],[0,1,2,7,8,9,26,31],[0,2,7,8,9,10,15,26,31],[0,2,7,9,11,15,26,27,31]]
  | 268436096 => [[0,1,4,5,7,9,28,29,31],[0,1,4,7,8,9,28,31],[0,4,7,8,9,12,15,28,31],[0,4,7,9,13,15,28,29,31]]
  | 1152 => [[0,2,7,10,31],[0,7,10,15,31]]
  | 132224 => [[0,1,2,3,7,10,17,27,31],[0,1,7,10,11,15,17,27,31],[0,2,7,10,17,19,23,27,31],[0,7,10,15,17,23,27,31]]
  | 268567680 => [[0,1,2,3,4,5,6,7,10,17,27,28,29,30,31],[0,1,2,3,4,5,7,8,10,17,25,27,28,29,31],[0,1,2,3,4,6,7,10,16,17,26,27,28,30,31],[0,1,2,3,4,7,8,10,16,17,24,27,28,31],[0,1,4,5,7,8,10,12,13,15,17,28,29,31],[0,1,4,5,7,10,11,14,15,17,27,28,29,30,31],[0,1,4,7,8,10,11,12,15,16,17,24,27,28,31],[0,1,4,7,10,11,14,15,16,17,26,27,28,30,31],[0,1,7,8,9,10,11,15,17,25,27,28,29,31],[0,2,4,6,7,10,16,17,20,22,23,28,30,31],[0,2,4,6,7,10,17,19,21,23,27,28,29,30,31],[0,2,4,7,8,10,16,17,19,20,23,24,27,28,31],[0,2,4,7,8,10,17,19,21,23,25,27,28,29,31],[0,2,7,10,16,17,18,19,23,26,27,28,30,31],[0,4,7,8,10,12,15,16,17,20,23,24,27,28,31],[0,4,7,8,10,12,15,17,21,23,25,27,28,29,31],[0,4,7,10,14,15,16,17,20,23,26,27,28,30,31],[0,4,7,10,14,15,17,21,23,27,28,29,30,31]]
  | 1049728 => [[0,2,4,6,7,10,20,30,31],[0,2,7,10,20,22,23,30,31],[0,4,7,10,14,15,20,30,31],[0,7,10,15,20,23,30,31]]
  | 34604160 => [[0,1,2,3,4,5,6,7,10,20,25,27,29,30,31],[0,1,2,3,4,6,7,10,16,20,25,26,27,30,31],[0,1,2,3,7,10,16,17,19,20,23,25,27,31],[0,1,2,3,7,10,20,21,22,23,25,27,29,30,31],[0,1,2,4,5,6,7,8,10,20,25,28,29,30,31],[0,1,2,4,6,7,8,10,16,20,24,25,30,31],[0,1,2,7,8,10,16,17,20,22,23,24,25,30,31],[0,1,2,7,8,10,20,21,22,23,25,28,29,30,31],[0,1,4,5,7,8,9,10,13,15,20,25,29,31],[0,1,4,5,7,10,11,14,15,20,25,27,29,30,31],[0,1,4,7,8,9,10,14,15,16,20,24,25,30,31],[0,1,4,7,10,11,14,15,16,20,25,26,27,30,31],[0,1,7,8,9,10,15,16,17,20,23,24,25,30,31],[0,1,7,8,9,10,15,20,21,23,25,28,29,30,31],[0,1,7,10,11,15,16,17,20,23,25,26,27,30,31],[0,1,7,10,11,15,20,21,23,25,27,29,30,31],[0,2,7,10,16,18,20,22,23,25,26,27,30,31],[0,4,7,8,10,12,14,15,20,25,28,29,30,31]]
  | 33555584 => [[0,1,2,3,7,10,25,27,31],[0,1,2,7,8,10,25,31],[0,1,7,8,9,10,15,25,31],[0,1,7,10,11,15,25,27,31]]
  | 268436608 => [[0,2,4,6,7,10,28,30,31],[0,2,4,7,8,10,28,31],[0,4,7,8,10,12,15,28,31],[0,4,7,10,14,15,28,30,31]]
  | 4224 => [[0,4,7,12,31],[0,7,12,15,31]]
  | 135296 => [[0,1,4,5,7,12,17,29,31],[0,1,7,12,13,15,17,29,31],[0,4,7,12,17,21,23,29,31],[0,7,12,15,17,23,29,31]]
  | 67244160 => [[0,1,2,3,4,5,6,7,12,17,26,27,29,30,31],[0,1,2,3,4,5,7,8,12,17,25,26,27,29,31],[0,1,2,3,7,8,10,11,12,15,17,26,27,31],[0,1,2,3,7,12,13,14,15,17,26,27,29,30,31],[0,1,2,4,5,6,7,12,16,17,26,28,29,30,31],[0,1,2,4,5,7,8,12,16,17,24,26,29,31],[0,1,2,7,8,10,12,13,15,16,17,24,26,29,31],[0,1,2,7,12,13,14,15,16,17,26,28,29,30,31],[0,1,7,8,9,12,13,15,17,25,26,27,29,31],[0,2,4,6,7,12,16,17,18,22,23,26,30,31],[0,2,4,6,7,12,17,19,21,23,26,27,29,30,31],[0,2,4,7,8,12,16,17,18,21,23,24,26,29,31],[0,2,4,7,8,12,17,19,21,23,25,26,27,29,31],[0,2,7,8,10,12,15,16,17,18,23,24,26,29,31],[0,2,7,8,10,12,15,17,19,23,25,26,27,29,31],[0,2,7,12,14,15,16,17,18,23,26,28,29,30,31],[0,2,7,12,14,15,17,19,23,26,27,29,30,31],[0,4,7,12,16,17,20,21,23,26,28,29,30,31]]
  | 266368 => [[0,2,4,6,7,12,18,30,31],[0,2,7,12,14,15,18,30,31],[0,4,7,12,18,22,23,30,31],[0,7,12,15,18,23,30,31]]
  | 33820800 => [[0,1,2,3,4,5,6,7,12,18,25,27,29,30,31],[0,1,2,3,4,6,7,8,12,18,25,26,27,30,31],[0,1,2,3,7,8,9,11,12,15,18,25,27,31],[0,1,2,3,7,12,13,14,15,18,25,27,29,30,31],[0,1,2,4,5,6,7,12,16,18,25,28,29,30,31],[0,1,2,4,6,7,8,12,16,18,24,25,30,31],[0,1,2,7,8,9,12,14,15,16,18,24,25,30,31],[0,1,2,7,12,13,14,15,16,18,25,28,29,30,31],[0,1,4,5,7,12,16,17,18,21,23,25,29,31],[0,1,4,5,7,12,18,19,22,23,25,27,29,30,31],[0,1,4,7,8,12,16,17,18,22,23,24,25,30,31],[0,1,4,7,8,12,18,19,22,23,25,26,27,30,31],[0,1,7,8,9,12,15,16,17,18,23,24,25,30,31],[0,1,7,8,9,12,15,18,19,23,25,26,27,30,31],[0,1,7,12,13,15,16,17,18,23,25,28,29,30,31],[0,1,7,12,13,15,18,19,23,25,27,29,30,31],[0,2,7,8,10,12,14,15,18,25,26,27,30,31],[0,4,7,12,16,18,20,22,23,25,28,29,30,31]]
  | 33558656 => [[0,1,4,5,7,12,25,29,31],[0,1,4,7,8,12,25,31],[0,1,7,8,9,12,15,25,31],[0,1,7,12,13,15,25,29,31]]
  | 67113088 => [[0,2,4,6,7,12,26,30,31],[0,2,4,7,8,12,26,31],[0,2,7,8,10,12,15,26,31],[0,2,7,12,14,15,26,30,31]]
  | 131200 => [[0,1,7,17,31],[0,7,17,23,31]]
  | 67240064 => [[0,1,2,3,7,17,26,27,31],[0,1,2,7,16,17,26,31],[0,2,7,16,17,18,23,26,31],[0,2,7,17,19,23,26,27,31]]
  | 268566656 => [[0,1,4,5,7,17,28,29,31],[0,1,4,7,16,17,28,31],[0,4,7,16,17,20,23,28,31],[0,4,7,17,21,23,28,29,31]]
  | 262272 => [[0,2,7,18,31],[0,7,18,23,31]]
  | 33816704 => [[0,1,2,3,7,18,25,27,31],[0,1,2,7,16,18,25,31],[0,1,7,16,17,18,23,25,31],[0,1,7,18,19,23,25,27,31]]
  | 268697728 => [[0,2,4,6,7,18,28,30,31],[0,2,4,7,16,18,28,31],[0,4,7,16,18,20,23,28,31],[0,4,7,18,22,23,28,30,31]]
  | 1048704 => [[0,4,7,20,31],[0,7,20,23,31]]
  | 34603136 => [[0,1,4,5,7,20,25,29,31],[0,1,4,7,16,20,25,31],[0,1,7,16,17,20,23,25,31],[0,1,7,20,21,23,25,29,31]]
  | 68157568 => [[0,2,4,6,7,20,26,30,31],[0,2,4,7,16,20,26,31],[0,2,7,16,18,20,23,26,31],[0,2,7,20,22,23,26,30,31]]
  | 33554560 => [[0,1,7,25,31]]
  | 67108992 => [[0,2,7,26,31]]
  | 268435584 => [[0,4,7,28,31]]
  | 512 => [[0,9,31]]
  | 16896 => [[0,8,9,14,31],[0,9,14,15,31]]
  | 279040 => [[0,2,8,9,10,14,18,27,31],[0,2,9,11,14,15,18,27,31],[0,8,9,14,18,26,27,30,31],[0,9,14,15,18,27,30,31]]
  | 2376192 => [[0,1,2,3,9,11,14,15,18,19,21,23,27,31],[0,1,2,4,5,6,7,9,14,15,18,21,23,31],[0,1,2,4,5,9,11,14,15,16,17,18,21,27,31],[0,1,2,4,6,8,9,10,14,18,19,21,23,27,31],[0,1,2,4,8,9,10,14,16,17,18,21,27,31],[0,1,4,5,9,14,15,16,17,18,20,21,27,30,31],[0,1,4,5,9,14,15,18,19,21,22,23,27,30,31],[0,1,4,8,9,14,16,17,18,20,21,26,27,30,31],[0,1,4,8,9,14,18,19,21,22,23,26,27,30,31],[0,2,4,6,8,9,10,12,14,18,21,23,27,29,31],[0,2,4,6,9,11,13,14,15,18,21,23,27,29,31],[0,2,4,8,9,10,12,14,16,18,21,25,27,29,31],[0,2,4,9,11,13,14,15,16,18,21,25,27,29,31],[0,4,8,9,12,14,16,18,20,21,28,29,30,31],[0,4,8,9,12,14,18,21,22,23,26,27,29,30,31],[0,4,9,13,14,15,16,18,20,21,25,27,29,30,31],[0,4,9,13,14,15,18,21,22,23,27,29,30,31],[0,8,9,14,16,18,21,24,25,26,27,29,30,31]]
  | 541184 => [[0,1,2,3,9,14,15,19,31],[0,1,2,8,9,14,19,31],[0,2,8,9,10,14,19,27,31],[0,2,9,11,14,15,19,27,31]]
  | 1589760 => [[0,1,2,3,4,6,7,9,14,15,19,20,23,31],[0,1,2,3,4,9,13,14,15,16,17,19,20,29,31],[0,1,2,3,9,14,15,16,17,18,19,20,29,30,31],[0,1,2,3,9,14,15,19,20,21,22,23,29,30,31],[0,1,2,4,6,8,9,12,14,19,20,21,23,29,31],[0,1,2,4,8,9,12,14,16,17,19,20,29,31],[0,1,2,8,9,14,16,17,18,19,20,28,29,30,31],[0,1,2,8,9,14,19,20,21,22,23,28,29,30,31],[0,1,4,5,9,13,14,15,19,20,21,23,29,31],[0,2,4,6,8,9,10,12,14,19,20,23,27,29,31],[0,2,4,6,9,11,13,14,15,19,20,23,27,29,31],[0,2,4,8,9,10,12,14,16,19,20,25,27,29,31],[0,2,4,9,11,13,14,15,16,19,20,25,27,29,31],[0,2,8,9,10,14,16,18,19,20,26,27,30,31],[0,2,8,9,10,14,19,20,22,23,27,28,29,30,31],[0,2,9,11,14,15,16,18,19,20,25,27,29,30,31],[0,2,9,11,14,15,19,20,22,23,27,29,30,31],[0,8,9,14,16,19,20,24,25,27,28,29,30,31]]
  | 1065472 => [[0,4,8,9,12,14,20,29,31],[0,4,9,13,14,15,20,29,31],[0,8,9,14,20,28,29,30,31],[0,9,14,15,20,29,30,31]]
  | 2114048 => [[0,1,4,5,9,14,15,21,31],[0,1,4,8,9,14,21,31],[0,4,8,9,12,14,21,29,31],[0,4,9,13,14,15,21,29,31]]
  | 262656 => [[0,9,18,27,31]]
  | 2359808 => [[0,1,9,16,17,18,21,27,31],[0,1,9,18,19,21,23,27,31],[0,9,16,18,21,25,27,29,31],[0,9,18,21,23,27,29,31]]
  | 268698112 => [[0,8,9,16,18,24,27,28,31],[0,8,9,18,26,27,28,30,31],[0,9,16,18,25,27,28,29,31],[0,9,18,27,28,29,30,31]]
  | 524800 => [[0,1,9,19,31],[0,9,19,27,31]]
  | 1573376 => [[0,1,9,16,17,19,20,29,31],[0,1,9,19,20,21,23,29,31],[0,9,16,19,20,25,27,29,31],[0,9,19,20,23,27,29,31]]
  | 268960256 => [[0,1,8,9,16,19,28,31],[0,1,9,16,17,19,28,29,31],[0,8,9,16,19,24,27,28,31],[0,9,16,19,25,27,28,29,31]]
  | 1049088 => [[0,9,20,29,31]]
  | 68157952 => [[0,8,9,16,20,24,26,29,31],[0,8,9,20,26,28,29,30,31],[0,9,16,20,25,26,27,29,31],[0,9,20,26,27,29,30,31]]
  | 2097664 => [[0,1,9,21,31],[0,9,21,29,31]]
  | 69206528 => [[0,1,8,9,16,21,26,31],[0,1,9,16,17,21,26,27,31],[0,8,9,16,21,24,26,29,31],[0,9,16,21,25,26,27,29,31]]
  | 67109376 => [[0,8,9,26,31],[0,9,26,27,31]]
  | 268435968 => [[0,8,9,28,31],[0,9,28,29,31]]
  | 1024 => [[0,10,31]]
  | 9216 => [[0,8,10,13,31],[0,10,13,15,31]]
  | 140288 => [[0,1,8,9,10,13,17,27,31],[0,1,10,11,13,15,17,27,31],[0,8,10,13,17,25,27,29,31],[0,10,13,15,17,27,29,31]]
  | 4334592 => [[0,1,2,3,10,11,13,15,17,19,22,23,27,31],[0,1,2,4,5,6,7,10,13,15,17,22,23,31],[0,1,2,4,5,8,9,10,13,17,19,22,23,27,31],[0,1,2,4,6,10,11,13,15,16,17,18,22,27,31],[0,1,2,4,8,9,10,13,16,17,18,22,27,31],[0,1,4,5,8,9,10,12,13,17,22,23,27,30,31],[0,1,4,5,10,11,13,14,15,17,22,23,27,30,31],[0,1,4,8,9,10,12,13,16,17,22,26,27,30,31],[0,1,4,10,11,13,14,15,16,17,22,26,27,30,31],[0,2,4,6,10,13,15,16,17,18,20,22,27,29,31],[0,2,4,6,10,13,15,17,19,21,22,23,27,29,31],[0,2,4,8,10,13,16,17,18,20,22,25,27,29,31],[0,2,4,8,10,13,17,19,21,22,23,25,27,29,31],[0,4,8,10,12,13,16,17,20,22,28,29,30,31],[0,4,8,10,12,13,17,21,22,23,25,27,29,30,31],[0,4,10,13,14,15,16,17,20,22,26,27,29,30,31],[0,4,10,13,14,15,17,21,22,23,27,29,30,31],[0,8,10,13,16,17,22,24,25,26,27,29,30,31]]
  | 533504 => [[0,1,2,3,10,13,15,19,31],[0,1,2,8,10,13,19,31],[0,1,8,9,10,13,19,27,31],[0,1,10,11,13,15,19,27,31]]
  | 1582080 => [[0,1,2,3,4,5,7,10,13,15,19,20,23,31],[0,1,2,3,4,10,13,14,15,16,18,19,20,30,31],[0,1,2,3,10,13,15,16,17,18,19,20,29,30,31],[0,1,2,3,10,13,15,19,20,21,22,23,29,30,31],[0,1,2,4,5,8,10,12,13,19,20,22,23,30,31],[0,1,2,4,8,10,12,13,16,18,19,20,30,31],[0,1,2,8,10,13,16,17,18,19,20,28,29,30,31],[0,1,2,8,10,13,19,20,21,22,23,28,29,30,31],[0,1,4,5,8,9,10,12,13,19,20,23,27,30,31],[0,1,4,5,10,11,13,14,15,19,20,23,27,30,31],[0,1,4,8,9,10,12,13,16,19,20,26,27,30,31],[0,1,4,10,11,13,14,15,16,19,20,26,27,30,31],[0,1,8,9,10,13,16,17,19,20,25,27,29,31],[0,1,8,9,10,13,19,20,21,23,27,28,29,30,31],[0,1,10,11,13,15,16,17,19,20,26,27,29,30,31],[0,1,10,11,13,15,19,20,21,23,27,29,30,31],[0,2,4,6,10,13,14,15,19,20,22,23,30,31],[0,8,10,13,16,19,20,24,26,27,28,29,30,31]]
  | 1057792 => [[0,4,8,10,12,13,20,30,31],[0,4,10,13,14,15,20,30,31],[0,8,10,13,20,28,29,30,31],[0,10,13,15,20,29,30,31]]
  | 4203520 => [[0,2,4,6,10,13,15,22,31],[0,2,4,8,10,13,22,31],[0,4,8,10,12,13,22,30,31],[0,4,10,13,14,15,22,30,31]]
  | 132096 => [[0,10,17,27,31]]
  | 4326400 => [[0,2,10,16,17,18,22,27,31],[0,2,10,17,19,22,23,27,31],[0,10,16,17,22,26,27,30,31],[0,10,17,22,23,27,30,31]]
  | 268567552 => [[0,8,10,16,17,24,27,28,31],[0,8,10,17,25,27,28,29,31],[0,10,16,17,26,27,28,30,31],[0,10,17,27,28,29,30,31]]
  | 525312 => [[0,2,10,19,31],[0,10,19,27,31]]
  | 1573888 => [[0,2,10,16,18,19,20,30,31],[0,2,10,19,20,22,23,30,31],[0,10,16,19,20,26,27,30,31],[0,10,19,20,23,27,30,31]]
  | 268960768 => [[0,2,8,10,16,19,28,31],[0,2,10,16,18,19,28,30,31],[0,8,10,16,19,24,27,28,31],[0,10,16,19,26,27,28,30,31]]
  | 1049600 => [[0,10,20,30,31]]
  | 34604032 => [[0,8,10,16,20,24,25,30,31],[0,8,10,20,25,28,29,30,31],[0,10,16,20,25,26,27,30,31],[0,10,20,25,27,29,30,31]]
  | 4195328 => [[0,2,10,22,31],[0,10,22,30,31]]
  | 37749760 => [[0,2,8,10,16,22,25,31],[0,2,10,16,18,22,25,27,31],[0,8,10,16,22,24,25,30,31],[0,10,16,22,25,26,27,30,31]]
  | 33555456 => [[0,8,10,25,31],[0,10,25,27,31]]
  | 268436480 => [[0,8,10,28,31],[0,10,28,30,31]]
  | 2048 => [[0,11,31]]
  | 6144 => [[0,8,11,12,31],[0,11,12,15,31]]
  | 137216 => [[0,1,8,9,11,12,17,29,31],[0,1,11,12,13,15,17,29,31],[0,8,11,12,17,25,27,29,31],[0,11,12,15,17,27,29,31]]
  | 4331520 => [[0,1,2,3,4,6,7,11,12,15,17,22,23,31],[0,1,2,3,4,8,9,11,12,17,21,22,23,29,31],[0,1,2,3,8,9,10,11,12,17,22,23,29,30,31],[0,1,2,3,11,12,13,14,15,17,22,23,29,30,31],[0,1,2,4,6,11,12,13,15,16,17,20,22,29,31],[0,1,2,4,8,9,11,12,16,17,20,22,29,31],[0,1,2,8,9,10,11,12,16,17,22,28,29,30,31],[0,1,2,11,12,13,14,15,16,17,22,28,29,30,31],[0,1,4,5,11,12,13,15,17,21,22,23,29,31],[0,2,4,6,11,12,15,16,17,18,20,22,27,29,31],[0,2,4,6,11,12,15,17,19,21,22,23,27,29,31],[0,2,4,8,11,12,16,17,18,20,22,25,27,29,31],[0,2,4,8,11,12,17,19,21,22,23,25,27,29,31],[0,2,8,10,11,12,16,17,18,22,26,27,30,31],[0,2,8,10,11,12,17,19,22,23,25,27,29,30,31],[0,2,11,12,14,15,16,17,18,22,27,28,29,30,31],[0,2,11,12,14,15,17,19,22,23,27,29,30,31],[0,8,11,12,16,17,22,24,25,27,28,29,30,31]]
  | 268288 => [[0,2,8,10,11,12,18,30,31],[0,2,11,12,14,15,18,30,31],[0,8,11,12,18,26,27,30,31],[0,11,12,15,18,27,30,31]]
  | 2365440 => [[0,1,2,3,4,5,7,11,12,15,18,21,23,31],[0,1,2,3,4,8,10,11,12,18,21,22,23,30,31],[0,1,2,3,8,9,10,11,12,18,21,23,29,30,31],[0,1,2,3,11,12,13,14,15,18,21,23,29,30,31],[0,1,2,4,5,11,12,14,15,16,18,20,21,30,31],[0,1,2,4,8,10,11,12,16,18,20,21,30,31],[0,1,2,8,9,10,11,12,16,18,21,28,29,30,31],[0,1,2,11,12,13,14,15,16,18,21,28,29,30,31],[0,1,4,5,11,12,15,16,17,18,20,21,27,30,31],[0,1,4,5,11,12,15,18,19,21,22,23,27,30,31],[0,1,4,8,11,12,16,17,18,20,21,26,27,30,31],[0,1,4,8,11,12,18,19,21,22,23,26,27,30,31],[0,1,8,9,11,12,16,17,18,21,25,27,29,31],[0,1,8,9,11,12,18,19,21,23,26,27,29,30,31],[0,1,11,12,13,15,16,17,18,21,27,28,29,30,31],[0,1,11,12,13,15,18,19,21,23,27,29,30,31],[0,2,4,6,11,12,14,15,18,21,22,23,30,31],[0,8,11,12,16,18,21,24,26,27,28,29,30,31]]
  | 2103296 => [[0,1,4,5,11,12,15,21,31],[0,1,4,8,11,12,21,31],[0,1,8,9,11,12,21,29,31],[0,1,11,12,13,15,21,29,31]]
  | 4200448 => [[0,2,4,6,11,12,15,22,31],[0,2,4,8,11,12,22,31],[0,2,8,10,11,12,22,30,31],[0,2,11,12,14,15,22,30,31]]
  | 133120 => [[0,1,11,17,31],[0,11,17,27,31]]
  | 4327424 => [[0,1,2,3,11,17,22,23,31],[0,1,2,11,16,17,22,31],[0,2,11,16,17,18,22,27,31],[0,2,11,17,19,22,23,27,31]]
  | 268568576 => [[0,1,8,9,11,17,28,29,31],[0,1,8,11,16,17,28,31],[0,8,11,16,17,24,27,28,31],[0,8,11,17,25,27,28,29,31]]
  | 264192 => [[0,2,11,18,31],[0,11,18,27,31]]
  | 2361344 => [[0,1,2,3,11,18,21,23,31],[0,1,2,11,16,18,21,31],[0,1,11,16,17,18,21,27,31],[0,1,11,18,19,21,23,27,31]]
  | 268699648 => [[0,2,8,10,11,18,28,30,31],[0,2,8,11,16,18,28,31],[0,8,11,16,18,24,27,28,31],[0,8,11,18,26,27,28,30,31]]
  | 2099200 => [[0,1,11,21,31]]
  | 18876416 => [[0,1,8,9,11,21,24,29,31],[0,1,8,11,16,21,24,31],[0,1,11,16,17,21,24,27,31],[0,1,11,21,24,25,27,29,31]]
  | 4196352 => [[0,2,11,22,31]]
  | 20973568 => [[0,2,8,10,11,22,24,30,31],[0,2,8,11,16,22,24,31],[0,2,11,16,18,22,24,27,31],[0,2,11,22,24,26,27,30,31]]
  | 16779264 => [[0,8,11,24,31],[0,11,24,27,31]]
  | 268437504 => [[0,8,11,28,31]]
  | 4096 => [[0,12,31]]
  | 135168 => [[0,12,17,29,31]]
  | 4329472 => [[0,4,12,16,17,20,22,29,31],[0,4,12,17,21,22,23,29,31],[0,12,16,17,22,28,29,30,31],[0,12,17,22,23,29,30,31]]
  | 67244032 => [[0,8,12,16,17,24,26,29,31],[0,8,12,17,25,26,27,29,31],[0,12,16,17,26,28,29,30,31],[0,12,17,26,27,29,30,31]]
  | 266240 => [[0,12,18,30,31]]
  | 2363392 => [[0,4,12,16,18,20,21,30,31],[0,4,12,18,21,22,23,30,31],[0,12,16,18,21,28,29,30,31],[0,12,18,21,23,29,30,31]]
  | 33820672 => [[0,8,12,16,18,24,25,30,31],[0,8,12,18,25,26,27,30,31],[0,12,16,18,25,28,29,30,31],[0,12,18,25,27,29,30,31]]
  | 2101248 => [[0,4,12,21,31],[0,12,21,29,31]]
  | 69210112 => [[0,4,8,12,16,21,26,31],[0,4,12,16,20,21,26,30,31],[0,8,12,16,21,24,26,29,31],[0,12,16,21,26,28,29,30,31]]
  | 4198400 => [[0,4,12,22,31],[0,12,22,30,31]]
  | 37752832 => [[0,4,8,12,16,22,25,31],[0,4,12,16,20,22,25,29,31],[0,8,12,16,22,24,25,30,31],[0,12,16,22,25,28,29,30,31]]
  | 33558528 => [[0,8,12,25,31],[0,12,25,29,31]]
  | 67112960 => [[0,8,12,26,31],[0,12,26,30,31]]
  | 8192 => [[0,13,31]]
  | 139264 => [[0,1,13,17,31],[0,13,17,29,31]]
  | 4333568 => [[0,1,4,5,13,17,22,23,31],[0,1,4,13,16,17,22,31],[0,4,13,16,17,20,22,29,31],[0,4,13,17,21,22,23,29,31]]
  | 67248128 => [[0,1,8,9,13,17,26,27,31],[0,1,8,13,16,17,26,31],[0,8,13,16,17,24,26,29,31],[0,8,13,17,25,26,27,29,31]]
  | 532480 => [[0,1,13,19,31]]
  | 1581056 => [[0,1,4,5,13,19,20,23,31],[0,1,4,13,16,19,20,31],[0,1,13,16,17,19,20,29,31],[0,1,13,19,20,21,23,29,31]]
  | 17309696 => [[0,1,8,9,13,19,24,27,31],[0,1,8,13,16,19,24,31],[0,1,13,16,17,19,24,29,31],[0,1,13,19,24,25,27,29,31]]
  | 1056768 => [[0,4,13,20,31],[0,13,20,29,31]]
  | 68165632 => [[0,4,8,12,13,20,26,30,31],[0,4,8,13,16,20,26,31],[0,8,13,16,20,24,26,29,31],[0,8,13,20,26,28,29,30,31]]
  | 4202496 => [[0,4,13,22,31]]
  | 20979712 => [[0,4,8,12,13,22,24,30,31],[0,4,8,13,16,22,24,31],[0,4,13,16,20,22,24,29,31],[0,4,13,22,24,28,29,30,31]]
  | 16785408 => [[0,8,13,24,31],[0,13,24,29,31]]
  | 67117056 => [[0,8,13,26,31]]
  | 16384 => [[0,14,31]]
  | 278528 => [[0,2,14,18,31],[0,14,18,30,31]]
  | 2375680 => [[0,2,4,6,14,18,21,23,31],[0,2,4,14,16,18,21,31],[0,4,14,16,18,20,21,30,31],[0,4,14,18,21,22,23,30,31]]
  | 33832960 => [[0,2,8,10,14,18,25,27,31],[0,2,8,14,16,18,25,31],[0,8,14,16,18,24,25,30,31],[0,8,14,18,25,26,27,30,31]]
  | 540672 => [[0,2,14,19,31]]
  | 1589248 => [[0,2,4,6,14,19,20,23,31],[0,2,4,14,16,19,20,31],[0,2,14,16,18,19,20,30,31],[0,2,14,19,20,22,23,30,31]]
  | 17317888 => [[0,2,8,10,14,19,24,27,31],[0,2,8,14,16,19,24,31],[0,2,14,16,18,19,24,30,31],[0,2,14,19,24,26,27,30,31]]
  | 1064960 => [[0,4,14,20,31],[0,14,20,30,31]]
  | 34619392 => [[0,4,8,12,14,20,25,29,31],[0,4,8,14,16,20,25,31],[0,8,14,16,20,24,25,30,31],[0,8,14,20,25,28,29,30,31]]
  | 2113536 => [[0,4,14,21,31]]
  | 18890752 => [[0,4,8,12,14,21,24,29,31],[0,4,8,14,16,21,24,31],[0,4,14,16,20,21,24,30,31],[0,4,14,21,24,28,29,30,31]]
  | 16793600 => [[0,8,14,24,31],[0,14,24,30,31]]
  | 33570816 => [[0,8,14,25,31]]
  | 131072 => [[0,17,31]]
  | 4325376 => [[0,16,17,22,31],[0,17,22,23,31]]
  | 67239936 => [[0,16,17,26,31],[0,17,26,27,31]]
  | 268566528 => [[0,16,17,28,31],[0,17,28,29,31]]
  | 262144 => [[0,18,31]]
  | 2359296 => [[0,16,18,21,31],[0,18,21,23,31]]
  | 33816576 => [[0,16,18,25,31],[0,18,25,27,31]]
  | 268697600 => [[0,16,18,28,31],[0,18,28,30,31]]
  | 524288 => [[0,19,31]]
  | 1572864 => [[0,16,19,20,31],[0,19,20,23,31]]
  | 17301504 => [[0,16,19,24,31],[0,19,24,27,31]]
  | 268959744 => [[0,16,19,28,31]]
  | 1048576 => [[0,20,31]]
  | 34603008 => [[0,16,20,25,31],[0,20,25,29,31]]
  | 68157440 => [[0,16,20,26,31],[0,20,26,30,31]]
  | 2097152 => [[0,21,31]]
  | 18874368 => [[0,16,21,24,31],[0,21,24,29,31]]
  | 69206016 => [[0,16,21,26,31]]
  | 4194304 => [[0,22,31]]
  | 20971520 => [[0,16,22,24,31],[0,22,24,30,31]]
  | 37748736 => [[0,16,22,25,31]]
  | 16777216 => [[0,24,31]]
  | 33554432 => [[0,25,31]]
  | 67108864 => [[0,26,31]]
  | 268435456 => [[0,28,31]]
  | _ => []
private def bankPool (l : List Nat) := bankIndex (maskCode l)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep0 : poolStep bankPool [] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep8 : poolStep bankPool [3] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4104 : poolStep bankPool [3,12] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2101256 : poolStep bankPool [3,12,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69210120 : poolStep bankPool [3,12,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4198408 : poolStep bankPool [3,12,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep37752840 : poolStep bankPool [3,12,22,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33558536 : poolStep bankPool [3,12,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67112968 : poolStep bankPool [3,12,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep8200 : poolStep bankPool [3,13] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1056776 : poolStep bankPool [3,13,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep68165640 : poolStep bankPool [3,13,20,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4202504 : poolStep bankPool [3,13,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep20979720 : poolStep bankPool [3,13,22,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16785416 : poolStep bankPool [3,13,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67117064 : poolStep bankPool [3,13,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16392 : poolStep bankPool [3,14] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1064968 : poolStep bankPool [3,14,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep34619400 : poolStep bankPool [3,14,20,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2113544 : poolStep bankPool [3,14,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep18890760 : poolStep bankPool [3,14,21,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16793608 : poolStep bankPool [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33570824 : poolStep bankPool [3,14,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1048584 : poolStep bankPool [3,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep34603016 : poolStep bankPool [3,20,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep68157448 : poolStep bankPool [3,20,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2097160 : poolStep bankPool [3,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep18874376 : poolStep bankPool [3,21,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69206024 : poolStep bankPool [3,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4194312 : poolStep bankPool [3,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep20971528 : poolStep bankPool [3,22,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep37748744 : poolStep bankPool [3,22,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777224 : poolStep bankPool [3,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33554440 : poolStep bankPool [3,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67108872 : poolStep bankPool [3,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep32 : poolStep bankPool [5] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1056 : poolStep bankPool [5,10] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep525344 : poolStep bankPool [5,10,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268960800 : poolStep bankPool [5,10,19,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4195360 : poolStep bankPool [5,10,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep37749792 : poolStep bankPool [5,10,22,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33555488 : poolStep bankPool [5,10,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268436512 : poolStep bankPool [5,10,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2080 : poolStep bankPool [5,11] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep264224 : poolStep bankPool [5,11,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268699680 : poolStep bankPool [5,11,18,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4196384 : poolStep bankPool [5,11,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep20973600 : poolStep bankPool [5,11,22,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16779296 : poolStep bankPool [5,11,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268437536 : poolStep bankPool [5,11,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16416 : poolStep bankPool [5,14] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep278560 : poolStep bankPool [5,14,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33832992 : poolStep bankPool [5,14,18,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep540704 : poolStep bankPool [5,14,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep17317920 : poolStep bankPool [5,14,19,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16793632 : poolStep bankPool [5,14,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33570848 : poolStep bankPool [5,14,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep262176 : poolStep bankPool [5,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33816608 : poolStep bankPool [5,18,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268697632 : poolStep bankPool [5,18,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep524320 : poolStep bankPool [5,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep17301536 : poolStep bankPool [5,19,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268959776 : poolStep bankPool [5,19,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4194336 : poolStep bankPool [5,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep20971552 : poolStep bankPool [5,22,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep37748768 : poolStep bankPool [5,22,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777248 : poolStep bankPool [5,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33554464 : poolStep bankPool [5,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268435488 : poolStep bankPool [5,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep64 : poolStep bankPool [6] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep576 : poolStep bankPool [6,9] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep524864 : poolStep bankPool [6,9,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268960320 : poolStep bankPool [6,9,19,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2097728 : poolStep bankPool [6,9,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69206592 : poolStep bankPool [6,9,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67109440 : poolStep bankPool [6,9,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268436032 : poolStep bankPool [6,9,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2112 : poolStep bankPool [6,11] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep133184 : poolStep bankPool [6,11,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268568640 : poolStep bankPool [6,11,17,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2099264 : poolStep bankPool [6,11,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep18876480 : poolStep bankPool [6,11,21,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16779328 : poolStep bankPool [6,11,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268437568 : poolStep bankPool [6,11,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep8256 : poolStep bankPool [6,13] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep139328 : poolStep bankPool [6,13,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67248192 : poolStep bankPool [6,13,17,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep532544 : poolStep bankPool [6,13,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep17309760 : poolStep bankPool [6,13,19,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16785472 : poolStep bankPool [6,13,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67117120 : poolStep bankPool [6,13,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep131136 : poolStep bankPool [6,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67240000 : poolStep bankPool [6,17,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268566592 : poolStep bankPool [6,17,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep524352 : poolStep bankPool [6,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep17301568 : poolStep bankPool [6,19,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268959808 : poolStep bankPool [6,19,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2097216 : poolStep bankPool [6,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep18874432 : poolStep bankPool [6,21,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69206080 : poolStep bankPool [6,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777280 : poolStep bankPool [6,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67108928 : poolStep bankPool [6,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268435520 : poolStep bankPool [6,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep128 : poolStep bankPool [7] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep640 : poolStep bankPool [7,9] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep262784 : poolStep bankPool [7,9,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268698240 : poolStep bankPool [7,9,18,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1049216 : poolStep bankPool [7,9,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep68158080 : poolStep bankPool [7,9,20,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67109504 : poolStep bankPool [7,9,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268436096 : poolStep bankPool [7,9,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1152 : poolStep bankPool [7,10] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep132224 : poolStep bankPool [7,10,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268567680 : poolStep bankPool [7,10,17,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1049728 : poolStep bankPool [7,10,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep34604160 : poolStep bankPool [7,10,20,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33555584 : poolStep bankPool [7,10,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268436608 : poolStep bankPool [7,10,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4224 : poolStep bankPool [7,12] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep135296 : poolStep bankPool [7,12,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67244160 : poolStep bankPool [7,12,17,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep266368 : poolStep bankPool [7,12,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33820800 : poolStep bankPool [7,12,18,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33558656 : poolStep bankPool [7,12,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67113088 : poolStep bankPool [7,12,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep131200 : poolStep bankPool [7,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67240064 : poolStep bankPool [7,17,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268566656 : poolStep bankPool [7,17,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep262272 : poolStep bankPool [7,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33816704 : poolStep bankPool [7,18,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268697728 : poolStep bankPool [7,18,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1048704 : poolStep bankPool [7,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep34603136 : poolStep bankPool [7,20,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep68157568 : poolStep bankPool [7,20,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33554560 : poolStep bankPool [7,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67108992 : poolStep bankPool [7,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268435584 : poolStep bankPool [7,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep512 : poolStep bankPool [9] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16896 : poolStep bankPool [9,14] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep279040 : poolStep bankPool [9,14,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2376192 : poolStep bankPool [9,14,18,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep541184 : poolStep bankPool [9,14,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1589760 : poolStep bankPool [9,14,19,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1065472 : poolStep bankPool [9,14,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2114048 : poolStep bankPool [9,14,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep262656 : poolStep bankPool [9,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2359808 : poolStep bankPool [9,18,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268698112 : poolStep bankPool [9,18,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep524800 : poolStep bankPool [9,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1573376 : poolStep bankPool [9,19,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268960256 : poolStep bankPool [9,19,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1049088 : poolStep bankPool [9,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep68157952 : poolStep bankPool [9,20,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2097664 : poolStep bankPool [9,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69206528 : poolStep bankPool [9,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67109376 : poolStep bankPool [9,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268435968 : poolStep bankPool [9,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1024 : poolStep bankPool [10] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep9216 : poolStep bankPool [10,13] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep140288 : poolStep bankPool [10,13,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4334592 : poolStep bankPool [10,13,17,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep533504 : poolStep bankPool [10,13,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1582080 : poolStep bankPool [10,13,19,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1057792 : poolStep bankPool [10,13,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4203520 : poolStep bankPool [10,13,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep132096 : poolStep bankPool [10,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4326400 : poolStep bankPool [10,17,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268567552 : poolStep bankPool [10,17,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep525312 : poolStep bankPool [10,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1573888 : poolStep bankPool [10,19,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268960768 : poolStep bankPool [10,19,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1049600 : poolStep bankPool [10,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep34604032 : poolStep bankPool [10,20,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4195328 : poolStep bankPool [10,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep37749760 : poolStep bankPool [10,22,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33555456 : poolStep bankPool [10,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268436480 : poolStep bankPool [10,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2048 : poolStep bankPool [11] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep6144 : poolStep bankPool [11,12] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep137216 : poolStep bankPool [11,12,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4331520 : poolStep bankPool [11,12,17,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268288 : poolStep bankPool [11,12,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2365440 : poolStep bankPool [11,12,18,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2103296 : poolStep bankPool [11,12,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4200448 : poolStep bankPool [11,12,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep133120 : poolStep bankPool [11,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4327424 : poolStep bankPool [11,17,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268568576 : poolStep bankPool [11,17,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep264192 : poolStep bankPool [11,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2361344 : poolStep bankPool [11,18,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268699648 : poolStep bankPool [11,18,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2099200 : poolStep bankPool [11,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep18876416 : poolStep bankPool [11,21,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4196352 : poolStep bankPool [11,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep20973568 : poolStep bankPool [11,22,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16779264 : poolStep bankPool [11,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268437504 : poolStep bankPool [11,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4096 : poolStep bankPool [12] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep135168 : poolStep bankPool [12,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4329472 : poolStep bankPool [12,17,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67244032 : poolStep bankPool [12,17,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep266240 : poolStep bankPool [12,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2363392 : poolStep bankPool [12,18,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33820672 : poolStep bankPool [12,18,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2101248 : poolStep bankPool [12,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69210112 : poolStep bankPool [12,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4198400 : poolStep bankPool [12,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep37752832 : poolStep bankPool [12,22,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33558528 : poolStep bankPool [12,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67112960 : poolStep bankPool [12,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep8192 : poolStep bankPool [13] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep139264 : poolStep bankPool [13,17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4333568 : poolStep bankPool [13,17,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67248128 : poolStep bankPool [13,17,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep532480 : poolStep bankPool [13,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1581056 : poolStep bankPool [13,19,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep17309696 : poolStep bankPool [13,19,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1056768 : poolStep bankPool [13,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep68165632 : poolStep bankPool [13,20,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4202496 : poolStep bankPool [13,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep20979712 : poolStep bankPool [13,22,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16785408 : poolStep bankPool [13,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67117056 : poolStep bankPool [13,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16384 : poolStep bankPool [14] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep278528 : poolStep bankPool [14,18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2375680 : poolStep bankPool [14,18,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33832960 : poolStep bankPool [14,18,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep540672 : poolStep bankPool [14,19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1589248 : poolStep bankPool [14,19,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep17317888 : poolStep bankPool [14,19,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1064960 : poolStep bankPool [14,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep34619392 : poolStep bankPool [14,20,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2113536 : poolStep bankPool [14,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep18890752 : poolStep bankPool [14,21,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16793600 : poolStep bankPool [14,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33570816 : poolStep bankPool [14,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep131072 : poolStep bankPool [17] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4325376 : poolStep bankPool [17,22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67239936 : poolStep bankPool [17,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268566528 : poolStep bankPool [17,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep262144 : poolStep bankPool [18] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2359296 : poolStep bankPool [18,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33816576 : poolStep bankPool [18,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268697600 : poolStep bankPool [18,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep524288 : poolStep bankPool [19] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1572864 : poolStep bankPool [19,20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep17301504 : poolStep bankPool [19,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268959744 : poolStep bankPool [19,28] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep1048576 : poolStep bankPool [20] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep34603008 : poolStep bankPool [20,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep68157440 : poolStep bankPool [20,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2097152 : poolStep bankPool [21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep18874368 : poolStep bankPool [21,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69206016 : poolStep bankPool [21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep4194304 : poolStep bankPool [22] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep20971520 : poolStep bankPool [22,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep37748736 : poolStep bankPool [22,25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777216 : poolStep bankPool [24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep33554432 : poolStep bankPool [25] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67108864 : poolStep bankPool [26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep268435456 : poolStep bankPool [28] = true := by decide +kernel
private theorem rowAxis0Steps : ([3,12,21,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[26],[3,26],[12,26],[3,12,26],[21,26],[3,21,26],[12,21,26],[3,12,21,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep4096,bankStep2097152,bankStep67108864,bankStep4104,bankStep2097160,bankStep67108872,bankStep2101248,bankStep67112960,bankStep69206016,bankStep2101256,bankStep67112968,bankStep69206024,bankStep69210112,bankStep69210120,Bool.true_and]
private theorem rowAxis0Reject : (bankPool [3,12,21,26]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis0 : excludesAxis 29960385 false [3,12,21,26] :=
  fun t v c nd => axis_impossible 29960385 false [3,12,21,26] bankPool rowAxis0Steps rowAxis0Reject v c nd
private theorem rowAxis1Steps : ([3,12,22,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[12],[3,12],[22],[3,22],[12,22],[3,12,22],[25],[3,25],[12,25],[3,12,25],[22,25],[3,22,25],[12,22,25],[3,12,22,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep4096,bankStep4194304,bankStep33554432,bankStep4104,bankStep4194312,bankStep33554440,bankStep4198400,bankStep33558528,bankStep37748736,bankStep4198408,bankStep33558536,bankStep37748744,bankStep37752832,bankStep37752840,Bool.true_and]
private theorem rowAxis1Reject : (bankPool [3,12,22,25]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis1 : excludesAxis 29960385 false [3,12,22,25] :=
  fun t v c nd => axis_impossible 29960385 false [3,12,22,25] bankPool rowAxis1Steps rowAxis1Reject v c nd
private theorem rowAxis2Steps : ([3,13,20,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[13],[3,13],[20],[3,20],[13,20],[3,13,20],[26],[3,26],[13,26],[3,13,26],[20,26],[3,20,26],[13,20,26],[3,13,20,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep8192,bankStep1048576,bankStep67108864,bankStep8200,bankStep1048584,bankStep67108872,bankStep1056768,bankStep67117056,bankStep68157440,bankStep1056776,bankStep67117064,bankStep68157448,bankStep68165632,bankStep68165640,Bool.true_and]
private theorem rowAxis2Reject : (bankPool [3,13,20,26]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis2 : excludesAxis 29960385 false [3,13,20,26] :=
  fun t v c nd => axis_impossible 29960385 false [3,13,20,26] bankPool rowAxis2Steps rowAxis2Reject v c nd
private theorem rowAxis3Steps : ([3,13,22,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[13],[3,13],[22],[3,22],[13,22],[3,13,22],[24],[3,24],[13,24],[3,13,24],[22,24],[3,22,24],[13,22,24],[3,13,22,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep8192,bankStep4194304,bankStep16777216,bankStep8200,bankStep4194312,bankStep16777224,bankStep4202496,bankStep16785408,bankStep20971520,bankStep4202504,bankStep16785416,bankStep20971528,bankStep20979712,bankStep20979720,Bool.true_and]
private theorem rowAxis3Reject : (bankPool [3,13,22,24]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis3 : excludesAxis 29960385 false [3,13,22,24] :=
  fun t v c nd => axis_impossible 29960385 false [3,13,22,24] bankPool rowAxis3Steps rowAxis3Reject v c nd
private theorem rowAxis4Steps : ([3,14,20,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[14],[3,14],[20],[3,20],[14,20],[3,14,20],[25],[3,25],[14,25],[3,14,25],[20,25],[3,20,25],[14,20,25],[3,14,20,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep16384,bankStep1048576,bankStep33554432,bankStep16392,bankStep1048584,bankStep33554440,bankStep1064960,bankStep33570816,bankStep34603008,bankStep1064968,bankStep33570824,bankStep34603016,bankStep34619392,bankStep34619400,Bool.true_and]
private theorem rowAxis4Reject : (bankPool [3,14,20,25]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis4 : excludesAxis 29960385 false [3,14,20,25] :=
  fun t v c nd => axis_impossible 29960385 false [3,14,20,25] bankPool rowAxis4Steps rowAxis4Reject v c nd
private theorem rowAxis5Steps : ([3,14,21,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[14],[3,14],[21],[3,21],[14,21],[3,14,21],[24],[3,24],[14,24],[3,14,24],[21,24],[3,21,24],[14,21,24],[3,14,21,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep16384,bankStep2097152,bankStep16777216,bankStep16392,bankStep2097160,bankStep16777224,bankStep2113536,bankStep16793600,bankStep18874368,bankStep2113544,bankStep16793608,bankStep18874376,bankStep18890752,bankStep18890760,Bool.true_and]
private theorem rowAxis5Reject : (bankPool [3,14,21,24]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis5 : excludesAxis 29960385 false [3,14,21,24] :=
  fun t v c nd => axis_impossible 29960385 false [3,14,21,24] bankPool rowAxis5Steps rowAxis5Reject v c nd
private theorem rowAxis6Steps : ([5,10,19,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[10],[5,10],[19],[5,19],[10,19],[5,10,19],[28],[5,28],[10,28],[5,10,28],[19,28],[5,19,28],[10,19,28],[5,10,19,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep1024,bankStep524288,bankStep268435456,bankStep1056,bankStep524320,bankStep268435488,bankStep525312,bankStep268436480,bankStep268959744,bankStep525344,bankStep268436512,bankStep268959776,bankStep268960768,bankStep268960800,Bool.true_and]
private theorem rowAxis6Reject : (bankPool [5,10,19,28]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis6 : excludesAxis 29960385 false [5,10,19,28] :=
  fun t v c nd => axis_impossible 29960385 false [5,10,19,28] bankPool rowAxis6Steps rowAxis6Reject v c nd
private theorem rowAxis7Steps : ([5,10,22,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[10],[5,10],[22],[5,22],[10,22],[5,10,22],[25],[5,25],[10,25],[5,10,25],[22,25],[5,22,25],[10,22,25],[5,10,22,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep1024,bankStep4194304,bankStep33554432,bankStep1056,bankStep4194336,bankStep33554464,bankStep4195328,bankStep33555456,bankStep37748736,bankStep4195360,bankStep33555488,bankStep37748768,bankStep37749760,bankStep37749792,Bool.true_and]
private theorem rowAxis7Reject : (bankPool [5,10,22,25]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis7 : excludesAxis 29960385 false [5,10,22,25] :=
  fun t v c nd => axis_impossible 29960385 false [5,10,22,25] bankPool rowAxis7Steps rowAxis7Reject v c nd
private theorem rowAxis8Steps : ([5,11,18,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[11],[5,11],[18],[5,18],[11,18],[5,11,18],[28],[5,28],[11,28],[5,11,28],[18,28],[5,18,28],[11,18,28],[5,11,18,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep2048,bankStep262144,bankStep268435456,bankStep2080,bankStep262176,bankStep268435488,bankStep264192,bankStep268437504,bankStep268697600,bankStep264224,bankStep268437536,bankStep268697632,bankStep268699648,bankStep268699680,Bool.true_and]
private theorem rowAxis8Reject : (bankPool [5,11,18,28]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis8 : excludesAxis 29960385 false [5,11,18,28] :=
  fun t v c nd => axis_impossible 29960385 false [5,11,18,28] bankPool rowAxis8Steps rowAxis8Reject v c nd
private theorem rowAxis9Steps : ([5,11,22,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[11],[5,11],[22],[5,22],[11,22],[5,11,22],[24],[5,24],[11,24],[5,11,24],[22,24],[5,22,24],[11,22,24],[5,11,22,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep2048,bankStep4194304,bankStep16777216,bankStep2080,bankStep4194336,bankStep16777248,bankStep4196352,bankStep16779264,bankStep20971520,bankStep4196384,bankStep16779296,bankStep20971552,bankStep20973568,bankStep20973600,Bool.true_and]
private theorem rowAxis9Reject : (bankPool [5,11,22,24]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis9 : excludesAxis 29960385 false [5,11,22,24] :=
  fun t v c nd => axis_impossible 29960385 false [5,11,22,24] bankPool rowAxis9Steps rowAxis9Reject v c nd
private theorem rowAxis10Steps : ([5,14,18,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[14],[5,14],[18],[5,18],[14,18],[5,14,18],[25],[5,25],[14,25],[5,14,25],[18,25],[5,18,25],[14,18,25],[5,14,18,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep16384,bankStep262144,bankStep33554432,bankStep16416,bankStep262176,bankStep33554464,bankStep278528,bankStep33570816,bankStep33816576,bankStep278560,bankStep33570848,bankStep33816608,bankStep33832960,bankStep33832992,Bool.true_and]
private theorem rowAxis10Reject : (bankPool [5,14,18,25]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis10 : excludesAxis 29960385 false [5,14,18,25] :=
  fun t v c nd => axis_impossible 29960385 false [5,14,18,25] bankPool rowAxis10Steps rowAxis10Reject v c nd
private theorem rowAxis11Steps : ([5,14,19,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[14],[5,14],[19],[5,19],[14,19],[5,14,19],[24],[5,24],[14,24],[5,14,24],[19,24],[5,19,24],[14,19,24],[5,14,19,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep16384,bankStep524288,bankStep16777216,bankStep16416,bankStep524320,bankStep16777248,bankStep540672,bankStep16793600,bankStep17301504,bankStep540704,bankStep16793632,bankStep17301536,bankStep17317888,bankStep17317920,Bool.true_and]
private theorem rowAxis11Reject : (bankPool [5,14,19,24]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis11 : excludesAxis 29960385 false [5,14,19,24] :=
  fun t v c nd => axis_impossible 29960385 false [5,14,19,24] bankPool rowAxis11Steps rowAxis11Reject v c nd
private theorem rowAxis12Steps : ([6,9,19,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[9],[6,9],[19],[6,19],[9,19],[6,9,19],[28],[6,28],[9,28],[6,9,28],[19,28],[6,19,28],[9,19,28],[6,9,19,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep512,bankStep524288,bankStep268435456,bankStep576,bankStep524352,bankStep268435520,bankStep524800,bankStep268435968,bankStep268959744,bankStep524864,bankStep268436032,bankStep268959808,bankStep268960256,bankStep268960320,Bool.true_and]
private theorem rowAxis12Reject : (bankPool [6,9,19,28]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis12 : excludesAxis 29960385 false [6,9,19,28] :=
  fun t v c nd => axis_impossible 29960385 false [6,9,19,28] bankPool rowAxis12Steps rowAxis12Reject v c nd
private theorem rowAxis13Steps : ([6,9,21,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[9],[6,9],[21],[6,21],[9,21],[6,9,21],[26],[6,26],[9,26],[6,9,26],[21,26],[6,21,26],[9,21,26],[6,9,21,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep512,bankStep2097152,bankStep67108864,bankStep576,bankStep2097216,bankStep67108928,bankStep2097664,bankStep67109376,bankStep69206016,bankStep2097728,bankStep67109440,bankStep69206080,bankStep69206528,bankStep69206592,Bool.true_and]
private theorem rowAxis13Reject : (bankPool [6,9,21,26]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis13 : excludesAxis 29960385 false [6,9,21,26] :=
  fun t v c nd => axis_impossible 29960385 false [6,9,21,26] bankPool rowAxis13Steps rowAxis13Reject v c nd
private theorem rowAxis14Steps : ([6,11,17,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[11],[6,11],[17],[6,17],[11,17],[6,11,17],[28],[6,28],[11,28],[6,11,28],[17,28],[6,17,28],[11,17,28],[6,11,17,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep2048,bankStep131072,bankStep268435456,bankStep2112,bankStep131136,bankStep268435520,bankStep133120,bankStep268437504,bankStep268566528,bankStep133184,bankStep268437568,bankStep268566592,bankStep268568576,bankStep268568640,Bool.true_and]
private theorem rowAxis14Reject : (bankPool [6,11,17,28]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis14 : excludesAxis 29960385 false [6,11,17,28] :=
  fun t v c nd => axis_impossible 29960385 false [6,11,17,28] bankPool rowAxis14Steps rowAxis14Reject v c nd
private theorem rowAxis15Steps : ([6,11,21,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[11],[6,11],[21],[6,21],[11,21],[6,11,21],[24],[6,24],[11,24],[6,11,24],[21,24],[6,21,24],[11,21,24],[6,11,21,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep2048,bankStep2097152,bankStep16777216,bankStep2112,bankStep2097216,bankStep16777280,bankStep2099200,bankStep16779264,bankStep18874368,bankStep2099264,bankStep16779328,bankStep18874432,bankStep18876416,bankStep18876480,Bool.true_and]
private theorem rowAxis15Reject : (bankPool [6,11,21,24]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis15 : excludesAxis 29960385 false [6,11,21,24] :=
  fun t v c nd => axis_impossible 29960385 false [6,11,21,24] bankPool rowAxis15Steps rowAxis15Reject v c nd
private theorem rowAxis16Steps : ([6,13,17,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[13],[6,13],[17],[6,17],[13,17],[6,13,17],[26],[6,26],[13,26],[6,13,26],[17,26],[6,17,26],[13,17,26],[6,13,17,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep8192,bankStep131072,bankStep67108864,bankStep8256,bankStep131136,bankStep67108928,bankStep139264,bankStep67117056,bankStep67239936,bankStep139328,bankStep67117120,bankStep67240000,bankStep67248128,bankStep67248192,Bool.true_and]
private theorem rowAxis16Reject : (bankPool [6,13,17,26]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis16 : excludesAxis 29960385 false [6,13,17,26] :=
  fun t v c nd => axis_impossible 29960385 false [6,13,17,26] bankPool rowAxis16Steps rowAxis16Reject v c nd
private theorem rowAxis17Steps : ([6,13,19,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[13],[6,13],[19],[6,19],[13,19],[6,13,19],[24],[6,24],[13,24],[6,13,24],[19,24],[6,19,24],[13,19,24],[6,13,19,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep8192,bankStep524288,bankStep16777216,bankStep8256,bankStep524352,bankStep16777280,bankStep532480,bankStep16785408,bankStep17301504,bankStep532544,bankStep16785472,bankStep17301568,bankStep17309696,bankStep17309760,Bool.true_and]
private theorem rowAxis17Reject : (bankPool [6,13,19,24]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis17 : excludesAxis 29960385 false [6,13,19,24] :=
  fun t v c nd => axis_impossible 29960385 false [6,13,19,24] bankPool rowAxis17Steps rowAxis17Reject v c nd
private theorem rowAxis18Steps : ([7,9,18,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[9],[7,9],[18],[7,18],[9,18],[7,9,18],[28],[7,28],[9,28],[7,9,28],[18,28],[7,18,28],[9,18,28],[7,9,18,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep512,bankStep262144,bankStep268435456,bankStep640,bankStep262272,bankStep268435584,bankStep262656,bankStep268435968,bankStep268697600,bankStep262784,bankStep268436096,bankStep268697728,bankStep268698112,bankStep268698240,Bool.true_and]
private theorem rowAxis18Reject : (bankPool [7,9,18,28]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis18 : excludesAxis 29960385 false [7,9,18,28] :=
  fun t v c nd => axis_impossible 29960385 false [7,9,18,28] bankPool rowAxis18Steps rowAxis18Reject v c nd
private theorem rowAxis19Steps : ([7,9,20,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[9],[7,9],[20],[7,20],[9,20],[7,9,20],[26],[7,26],[9,26],[7,9,26],[20,26],[7,20,26],[9,20,26],[7,9,20,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep512,bankStep1048576,bankStep67108864,bankStep640,bankStep1048704,bankStep67108992,bankStep1049088,bankStep67109376,bankStep68157440,bankStep1049216,bankStep67109504,bankStep68157568,bankStep68157952,bankStep68158080,Bool.true_and]
private theorem rowAxis19Reject : (bankPool [7,9,20,26]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis19 : excludesAxis 29960385 false [7,9,20,26] :=
  fun t v c nd => axis_impossible 29960385 false [7,9,20,26] bankPool rowAxis19Steps rowAxis19Reject v c nd
private theorem rowAxis20Steps : ([7,10,17,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[10],[7,10],[17],[7,17],[10,17],[7,10,17],[28],[7,28],[10,28],[7,10,28],[17,28],[7,17,28],[10,17,28],[7,10,17,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep1024,bankStep131072,bankStep268435456,bankStep1152,bankStep131200,bankStep268435584,bankStep132096,bankStep268436480,bankStep268566528,bankStep132224,bankStep268436608,bankStep268566656,bankStep268567552,bankStep268567680,Bool.true_and]
private theorem rowAxis20Reject : (bankPool [7,10,17,28]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis20 : excludesAxis 29960385 false [7,10,17,28] :=
  fun t v c nd => axis_impossible 29960385 false [7,10,17,28] bankPool rowAxis20Steps rowAxis20Reject v c nd
private theorem rowAxis21Steps : ([7,10,20,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[10],[7,10],[20],[7,20],[10,20],[7,10,20],[25],[7,25],[10,25],[7,10,25],[20,25],[7,20,25],[10,20,25],[7,10,20,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep1024,bankStep1048576,bankStep33554432,bankStep1152,bankStep1048704,bankStep33554560,bankStep1049600,bankStep33555456,bankStep34603008,bankStep1049728,bankStep33555584,bankStep34603136,bankStep34604032,bankStep34604160,Bool.true_and]
private theorem rowAxis21Reject : (bankPool [7,10,20,25]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis21 : excludesAxis 29960385 false [7,10,20,25] :=
  fun t v c nd => axis_impossible 29960385 false [7,10,20,25] bankPool rowAxis21Steps rowAxis21Reject v c nd
private theorem rowAxis22Steps : ([7,12,17,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[12],[7,12],[17],[7,17],[12,17],[7,12,17],[26],[7,26],[12,26],[7,12,26],[17,26],[7,17,26],[12,17,26],[7,12,17,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep4096,bankStep131072,bankStep67108864,bankStep4224,bankStep131200,bankStep67108992,bankStep135168,bankStep67112960,bankStep67239936,bankStep135296,bankStep67113088,bankStep67240064,bankStep67244032,bankStep67244160,Bool.true_and]
private theorem rowAxis22Reject : (bankPool [7,12,17,26]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis22 : excludesAxis 29960385 false [7,12,17,26] :=
  fun t v c nd => axis_impossible 29960385 false [7,12,17,26] bankPool rowAxis22Steps rowAxis22Reject v c nd
private theorem rowAxis23Steps : ([7,12,18,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[12],[7,12],[18],[7,18],[12,18],[7,12,18],[25],[7,25],[12,25],[7,12,25],[18,25],[7,18,25],[12,18,25],[7,12,18,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep4096,bankStep262144,bankStep33554432,bankStep4224,bankStep262272,bankStep33554560,bankStep266240,bankStep33558528,bankStep33816576,bankStep266368,bankStep33558656,bankStep33816704,bankStep33820672,bankStep33820800,Bool.true_and]
private theorem rowAxis23Reject : (bankPool [7,12,18,25]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis23 : excludesAxis 29960385 false [7,12,18,25] :=
  fun t v c nd => axis_impossible 29960385 false [7,12,18,25] bankPool rowAxis23Steps rowAxis23Reject v c nd
private theorem rowAxis24Steps : ([9,14,18,21] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[9],[14],[9,14],[18],[9,18],[14,18],[9,14,18],[21],[9,21],[14,21],[9,14,21],[18,21],[9,18,21],[14,18,21],[9,14,18,21]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep512,bankStep16384,bankStep262144,bankStep2097152,bankStep16896,bankStep262656,bankStep2097664,bankStep278528,bankStep2113536,bankStep2359296,bankStep279040,bankStep2114048,bankStep2359808,bankStep2375680,bankStep2376192,Bool.true_and]
private theorem rowAxis24Reject : (bankPool [9,14,18,21]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis24 : excludesAxis 29960385 false [9,14,18,21] :=
  fun t v c nd => axis_impossible 29960385 false [9,14,18,21] bankPool rowAxis24Steps rowAxis24Reject v c nd
private theorem rowAxis25Steps : ([9,14,19,20] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[9],[14],[9,14],[19],[9,19],[14,19],[9,14,19],[20],[9,20],[14,20],[9,14,20],[19,20],[9,19,20],[14,19,20],[9,14,19,20]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep512,bankStep16384,bankStep524288,bankStep1048576,bankStep16896,bankStep524800,bankStep1049088,bankStep540672,bankStep1064960,bankStep1572864,bankStep541184,bankStep1065472,bankStep1573376,bankStep1589248,bankStep1589760,Bool.true_and]
private theorem rowAxis25Reject : (bankPool [9,14,19,20]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis25 : excludesAxis 29960385 false [9,14,19,20] :=
  fun t v c nd => axis_impossible 29960385 false [9,14,19,20] bankPool rowAxis25Steps rowAxis25Reject v c nd
private theorem rowAxis26Steps : ([10,13,17,22] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[10],[13],[10,13],[17],[10,17],[13,17],[10,13,17],[22],[10,22],[13,22],[10,13,22],[17,22],[10,17,22],[13,17,22],[10,13,17,22]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep1024,bankStep8192,bankStep131072,bankStep4194304,bankStep9216,bankStep132096,bankStep4195328,bankStep139264,bankStep4202496,bankStep4325376,bankStep140288,bankStep4203520,bankStep4326400,bankStep4333568,bankStep4334592,Bool.true_and]
private theorem rowAxis26Reject : (bankPool [10,13,17,22]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis26 : excludesAxis 29960385 false [10,13,17,22] :=
  fun t v c nd => axis_impossible 29960385 false [10,13,17,22] bankPool rowAxis26Steps rowAxis26Reject v c nd
private theorem rowAxis27Steps : ([10,13,19,20] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[10],[13],[10,13],[19],[10,19],[13,19],[10,13,19],[20],[10,20],[13,20],[10,13,20],[19,20],[10,19,20],[13,19,20],[10,13,19,20]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep1024,bankStep8192,bankStep524288,bankStep1048576,bankStep9216,bankStep525312,bankStep1049600,bankStep532480,bankStep1056768,bankStep1572864,bankStep533504,bankStep1057792,bankStep1573888,bankStep1581056,bankStep1582080,Bool.true_and]
private theorem rowAxis27Reject : (bankPool [10,13,19,20]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis27 : excludesAxis 29960385 false [10,13,19,20] :=
  fun t v c nd => axis_impossible 29960385 false [10,13,19,20] bankPool rowAxis27Steps rowAxis27Reject v c nd
private theorem rowAxis28Steps : ([11,12,17,22] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[11],[12],[11,12],[17],[11,17],[12,17],[11,12,17],[22],[11,22],[12,22],[11,12,22],[17,22],[11,17,22],[12,17,22],[11,12,17,22]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep2048,bankStep4096,bankStep131072,bankStep4194304,bankStep6144,bankStep133120,bankStep4196352,bankStep135168,bankStep4198400,bankStep4325376,bankStep137216,bankStep4200448,bankStep4327424,bankStep4329472,bankStep4331520,Bool.true_and]
private theorem rowAxis28Reject : (bankPool [11,12,17,22]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis28 : excludesAxis 29960385 false [11,12,17,22] :=
  fun t v c nd => axis_impossible 29960385 false [11,12,17,22] bankPool rowAxis28Steps rowAxis28Reject v c nd
private theorem rowAxis29Steps : ([11,12,18,21] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[11],[12],[11,12],[18],[11,18],[12,18],[11,12,18],[21],[11,21],[12,21],[11,12,21],[18,21],[11,18,21],[12,18,21],[11,12,18,21]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep2048,bankStep4096,bankStep262144,bankStep2097152,bankStep6144,bankStep264192,bankStep2099200,bankStep266240,bankStep2101248,bankStep2359296,bankStep268288,bankStep2103296,bankStep2361344,bankStep2363392,bankStep2365440,Bool.true_and]
private theorem rowAxis29Reject : (bankPool [11,12,18,21]).all (fun w => !(axisFits 29960385 false w)) = true := by decide +kernel
private theorem rowAxis29 : excludesAxis 29960385 false [11,12,18,21] :=
  fun t v c nd => axis_impossible 29960385 false [11,12,18,21] bankPool rowAxis29Steps rowAxis29Reject v c nd
private theorem colAxis0Steps : ([3,12,21,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[26],[3,26],[12,26],[3,12,26],[21,26],[3,21,26],[12,21,26],[3,12,21,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep4096,bankStep2097152,bankStep67108864,bankStep4104,bankStep2097160,bankStep67108872,bankStep2101248,bankStep67112960,bankStep69206016,bankStep2101256,bankStep67112968,bankStep69206024,bankStep69210112,bankStep69210120,Bool.true_and]
private theorem colAxis0Reject : (bankPool [3,12,21,26]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis0 : excludesAxis 29960385 true [3,12,21,26] :=
  fun t v c nd => axis_impossible 29960385 true [3,12,21,26] bankPool colAxis0Steps colAxis0Reject v c nd
private theorem colAxis1Steps : ([3,12,22,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[12],[3,12],[22],[3,22],[12,22],[3,12,22],[25],[3,25],[12,25],[3,12,25],[22,25],[3,22,25],[12,22,25],[3,12,22,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep4096,bankStep4194304,bankStep33554432,bankStep4104,bankStep4194312,bankStep33554440,bankStep4198400,bankStep33558528,bankStep37748736,bankStep4198408,bankStep33558536,bankStep37748744,bankStep37752832,bankStep37752840,Bool.true_and]
private theorem colAxis1Reject : (bankPool [3,12,22,25]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis1 : excludesAxis 29960385 true [3,12,22,25] :=
  fun t v c nd => axis_impossible 29960385 true [3,12,22,25] bankPool colAxis1Steps colAxis1Reject v c nd
private theorem colAxis2Steps : ([3,13,20,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[13],[3,13],[20],[3,20],[13,20],[3,13,20],[26],[3,26],[13,26],[3,13,26],[20,26],[3,20,26],[13,20,26],[3,13,20,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep8192,bankStep1048576,bankStep67108864,bankStep8200,bankStep1048584,bankStep67108872,bankStep1056768,bankStep67117056,bankStep68157440,bankStep1056776,bankStep67117064,bankStep68157448,bankStep68165632,bankStep68165640,Bool.true_and]
private theorem colAxis2Reject : (bankPool [3,13,20,26]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis2 : excludesAxis 29960385 true [3,13,20,26] :=
  fun t v c nd => axis_impossible 29960385 true [3,13,20,26] bankPool colAxis2Steps colAxis2Reject v c nd
private theorem colAxis3Steps : ([3,13,22,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[13],[3,13],[22],[3,22],[13,22],[3,13,22],[24],[3,24],[13,24],[3,13,24],[22,24],[3,22,24],[13,22,24],[3,13,22,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep8192,bankStep4194304,bankStep16777216,bankStep8200,bankStep4194312,bankStep16777224,bankStep4202496,bankStep16785408,bankStep20971520,bankStep4202504,bankStep16785416,bankStep20971528,bankStep20979712,bankStep20979720,Bool.true_and]
private theorem colAxis3Reject : (bankPool [3,13,22,24]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis3 : excludesAxis 29960385 true [3,13,22,24] :=
  fun t v c nd => axis_impossible 29960385 true [3,13,22,24] bankPool colAxis3Steps colAxis3Reject v c nd
private theorem colAxis4Steps : ([3,14,20,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[14],[3,14],[20],[3,20],[14,20],[3,14,20],[25],[3,25],[14,25],[3,14,25],[20,25],[3,20,25],[14,20,25],[3,14,20,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep16384,bankStep1048576,bankStep33554432,bankStep16392,bankStep1048584,bankStep33554440,bankStep1064960,bankStep33570816,bankStep34603008,bankStep1064968,bankStep33570824,bankStep34603016,bankStep34619392,bankStep34619400,Bool.true_and]
private theorem colAxis4Reject : (bankPool [3,14,20,25]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis4 : excludesAxis 29960385 true [3,14,20,25] :=
  fun t v c nd => axis_impossible 29960385 true [3,14,20,25] bankPool colAxis4Steps colAxis4Reject v c nd
private theorem colAxis5Steps : ([3,14,21,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[14],[3,14],[21],[3,21],[14,21],[3,14,21],[24],[3,24],[14,24],[3,14,24],[21,24],[3,21,24],[14,21,24],[3,14,21,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep16384,bankStep2097152,bankStep16777216,bankStep16392,bankStep2097160,bankStep16777224,bankStep2113536,bankStep16793600,bankStep18874368,bankStep2113544,bankStep16793608,bankStep18874376,bankStep18890752,bankStep18890760,Bool.true_and]
private theorem colAxis5Reject : (bankPool [3,14,21,24]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis5 : excludesAxis 29960385 true [3,14,21,24] :=
  fun t v c nd => axis_impossible 29960385 true [3,14,21,24] bankPool colAxis5Steps colAxis5Reject v c nd
private theorem colAxis6Steps : ([5,10,19,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[10],[5,10],[19],[5,19],[10,19],[5,10,19],[28],[5,28],[10,28],[5,10,28],[19,28],[5,19,28],[10,19,28],[5,10,19,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep1024,bankStep524288,bankStep268435456,bankStep1056,bankStep524320,bankStep268435488,bankStep525312,bankStep268436480,bankStep268959744,bankStep525344,bankStep268436512,bankStep268959776,bankStep268960768,bankStep268960800,Bool.true_and]
private theorem colAxis6Reject : (bankPool [5,10,19,28]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis6 : excludesAxis 29960385 true [5,10,19,28] :=
  fun t v c nd => axis_impossible 29960385 true [5,10,19,28] bankPool colAxis6Steps colAxis6Reject v c nd
private theorem colAxis7Steps : ([5,10,22,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[10],[5,10],[22],[5,22],[10,22],[5,10,22],[25],[5,25],[10,25],[5,10,25],[22,25],[5,22,25],[10,22,25],[5,10,22,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep1024,bankStep4194304,bankStep33554432,bankStep1056,bankStep4194336,bankStep33554464,bankStep4195328,bankStep33555456,bankStep37748736,bankStep4195360,bankStep33555488,bankStep37748768,bankStep37749760,bankStep37749792,Bool.true_and]
private theorem colAxis7Reject : (bankPool [5,10,22,25]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis7 : excludesAxis 29960385 true [5,10,22,25] :=
  fun t v c nd => axis_impossible 29960385 true [5,10,22,25] bankPool colAxis7Steps colAxis7Reject v c nd
private theorem colAxis8Steps : ([5,11,18,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[11],[5,11],[18],[5,18],[11,18],[5,11,18],[28],[5,28],[11,28],[5,11,28],[18,28],[5,18,28],[11,18,28],[5,11,18,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep2048,bankStep262144,bankStep268435456,bankStep2080,bankStep262176,bankStep268435488,bankStep264192,bankStep268437504,bankStep268697600,bankStep264224,bankStep268437536,bankStep268697632,bankStep268699648,bankStep268699680,Bool.true_and]
private theorem colAxis8Reject : (bankPool [5,11,18,28]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis8 : excludesAxis 29960385 true [5,11,18,28] :=
  fun t v c nd => axis_impossible 29960385 true [5,11,18,28] bankPool colAxis8Steps colAxis8Reject v c nd
private theorem colAxis9Steps : ([5,11,22,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[11],[5,11],[22],[5,22],[11,22],[5,11,22],[24],[5,24],[11,24],[5,11,24],[22,24],[5,22,24],[11,22,24],[5,11,22,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep2048,bankStep4194304,bankStep16777216,bankStep2080,bankStep4194336,bankStep16777248,bankStep4196352,bankStep16779264,bankStep20971520,bankStep4196384,bankStep16779296,bankStep20971552,bankStep20973568,bankStep20973600,Bool.true_and]
private theorem colAxis9Reject : (bankPool [5,11,22,24]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis9 : excludesAxis 29960385 true [5,11,22,24] :=
  fun t v c nd => axis_impossible 29960385 true [5,11,22,24] bankPool colAxis9Steps colAxis9Reject v c nd
private theorem colAxis10Steps : ([5,14,18,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[14],[5,14],[18],[5,18],[14,18],[5,14,18],[25],[5,25],[14,25],[5,14,25],[18,25],[5,18,25],[14,18,25],[5,14,18,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep16384,bankStep262144,bankStep33554432,bankStep16416,bankStep262176,bankStep33554464,bankStep278528,bankStep33570816,bankStep33816576,bankStep278560,bankStep33570848,bankStep33816608,bankStep33832960,bankStep33832992,Bool.true_and]
private theorem colAxis10Reject : (bankPool [5,14,18,25]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis10 : excludesAxis 29960385 true [5,14,18,25] :=
  fun t v c nd => axis_impossible 29960385 true [5,14,18,25] bankPool colAxis10Steps colAxis10Reject v c nd
private theorem colAxis11Steps : ([5,14,19,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[5],[14],[5,14],[19],[5,19],[14,19],[5,14,19],[24],[5,24],[14,24],[5,14,24],[19,24],[5,19,24],[14,19,24],[5,14,19,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep32,bankStep16384,bankStep524288,bankStep16777216,bankStep16416,bankStep524320,bankStep16777248,bankStep540672,bankStep16793600,bankStep17301504,bankStep540704,bankStep16793632,bankStep17301536,bankStep17317888,bankStep17317920,Bool.true_and]
private theorem colAxis11Reject : (bankPool [5,14,19,24]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis11 : excludesAxis 29960385 true [5,14,19,24] :=
  fun t v c nd => axis_impossible 29960385 true [5,14,19,24] bankPool colAxis11Steps colAxis11Reject v c nd
private theorem colAxis12Steps : ([6,9,19,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[9],[6,9],[19],[6,19],[9,19],[6,9,19],[28],[6,28],[9,28],[6,9,28],[19,28],[6,19,28],[9,19,28],[6,9,19,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep512,bankStep524288,bankStep268435456,bankStep576,bankStep524352,bankStep268435520,bankStep524800,bankStep268435968,bankStep268959744,bankStep524864,bankStep268436032,bankStep268959808,bankStep268960256,bankStep268960320,Bool.true_and]
private theorem colAxis12Reject : (bankPool [6,9,19,28]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis12 : excludesAxis 29960385 true [6,9,19,28] :=
  fun t v c nd => axis_impossible 29960385 true [6,9,19,28] bankPool colAxis12Steps colAxis12Reject v c nd
private theorem colAxis13Steps : ([6,9,21,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[9],[6,9],[21],[6,21],[9,21],[6,9,21],[26],[6,26],[9,26],[6,9,26],[21,26],[6,21,26],[9,21,26],[6,9,21,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep512,bankStep2097152,bankStep67108864,bankStep576,bankStep2097216,bankStep67108928,bankStep2097664,bankStep67109376,bankStep69206016,bankStep2097728,bankStep67109440,bankStep69206080,bankStep69206528,bankStep69206592,Bool.true_and]
private theorem colAxis13Reject : (bankPool [6,9,21,26]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis13 : excludesAxis 29960385 true [6,9,21,26] :=
  fun t v c nd => axis_impossible 29960385 true [6,9,21,26] bankPool colAxis13Steps colAxis13Reject v c nd
private theorem colAxis14Steps : ([6,11,17,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[11],[6,11],[17],[6,17],[11,17],[6,11,17],[28],[6,28],[11,28],[6,11,28],[17,28],[6,17,28],[11,17,28],[6,11,17,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep2048,bankStep131072,bankStep268435456,bankStep2112,bankStep131136,bankStep268435520,bankStep133120,bankStep268437504,bankStep268566528,bankStep133184,bankStep268437568,bankStep268566592,bankStep268568576,bankStep268568640,Bool.true_and]
private theorem colAxis14Reject : (bankPool [6,11,17,28]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis14 : excludesAxis 29960385 true [6,11,17,28] :=
  fun t v c nd => axis_impossible 29960385 true [6,11,17,28] bankPool colAxis14Steps colAxis14Reject v c nd
private theorem colAxis15Steps : ([6,11,21,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[11],[6,11],[21],[6,21],[11,21],[6,11,21],[24],[6,24],[11,24],[6,11,24],[21,24],[6,21,24],[11,21,24],[6,11,21,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep2048,bankStep2097152,bankStep16777216,bankStep2112,bankStep2097216,bankStep16777280,bankStep2099200,bankStep16779264,bankStep18874368,bankStep2099264,bankStep16779328,bankStep18874432,bankStep18876416,bankStep18876480,Bool.true_and]
private theorem colAxis15Reject : (bankPool [6,11,21,24]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis15 : excludesAxis 29960385 true [6,11,21,24] :=
  fun t v c nd => axis_impossible 29960385 true [6,11,21,24] bankPool colAxis15Steps colAxis15Reject v c nd
private theorem colAxis16Steps : ([6,13,17,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[13],[6,13],[17],[6,17],[13,17],[6,13,17],[26],[6,26],[13,26],[6,13,26],[17,26],[6,17,26],[13,17,26],[6,13,17,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep8192,bankStep131072,bankStep67108864,bankStep8256,bankStep131136,bankStep67108928,bankStep139264,bankStep67117056,bankStep67239936,bankStep139328,bankStep67117120,bankStep67240000,bankStep67248128,bankStep67248192,Bool.true_and]
private theorem colAxis16Reject : (bankPool [6,13,17,26]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis16 : excludesAxis 29960385 true [6,13,17,26] :=
  fun t v c nd => axis_impossible 29960385 true [6,13,17,26] bankPool colAxis16Steps colAxis16Reject v c nd
private theorem colAxis17Steps : ([6,13,19,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[6],[13],[6,13],[19],[6,19],[13,19],[6,13,19],[24],[6,24],[13,24],[6,13,24],[19,24],[6,19,24],[13,19,24],[6,13,19,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep64,bankStep8192,bankStep524288,bankStep16777216,bankStep8256,bankStep524352,bankStep16777280,bankStep532480,bankStep16785408,bankStep17301504,bankStep532544,bankStep16785472,bankStep17301568,bankStep17309696,bankStep17309760,Bool.true_and]
private theorem colAxis17Reject : (bankPool [6,13,19,24]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis17 : excludesAxis 29960385 true [6,13,19,24] :=
  fun t v c nd => axis_impossible 29960385 true [6,13,19,24] bankPool colAxis17Steps colAxis17Reject v c nd
private theorem colAxis18Steps : ([7,9,18,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[9],[7,9],[18],[7,18],[9,18],[7,9,18],[28],[7,28],[9,28],[7,9,28],[18,28],[7,18,28],[9,18,28],[7,9,18,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep512,bankStep262144,bankStep268435456,bankStep640,bankStep262272,bankStep268435584,bankStep262656,bankStep268435968,bankStep268697600,bankStep262784,bankStep268436096,bankStep268697728,bankStep268698112,bankStep268698240,Bool.true_and]
private theorem colAxis18Reject : (bankPool [7,9,18,28]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis18 : excludesAxis 29960385 true [7,9,18,28] :=
  fun t v c nd => axis_impossible 29960385 true [7,9,18,28] bankPool colAxis18Steps colAxis18Reject v c nd
private theorem colAxis19Steps : ([7,9,20,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[9],[7,9],[20],[7,20],[9,20],[7,9,20],[26],[7,26],[9,26],[7,9,26],[20,26],[7,20,26],[9,20,26],[7,9,20,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep512,bankStep1048576,bankStep67108864,bankStep640,bankStep1048704,bankStep67108992,bankStep1049088,bankStep67109376,bankStep68157440,bankStep1049216,bankStep67109504,bankStep68157568,bankStep68157952,bankStep68158080,Bool.true_and]
private theorem colAxis19Reject : (bankPool [7,9,20,26]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis19 : excludesAxis 29960385 true [7,9,20,26] :=
  fun t v c nd => axis_impossible 29960385 true [7,9,20,26] bankPool colAxis19Steps colAxis19Reject v c nd
private theorem colAxis20Steps : ([7,10,17,28] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[10],[7,10],[17],[7,17],[10,17],[7,10,17],[28],[7,28],[10,28],[7,10,28],[17,28],[7,17,28],[10,17,28],[7,10,17,28]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep1024,bankStep131072,bankStep268435456,bankStep1152,bankStep131200,bankStep268435584,bankStep132096,bankStep268436480,bankStep268566528,bankStep132224,bankStep268436608,bankStep268566656,bankStep268567552,bankStep268567680,Bool.true_and]
private theorem colAxis20Reject : (bankPool [7,10,17,28]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis20 : excludesAxis 29960385 true [7,10,17,28] :=
  fun t v c nd => axis_impossible 29960385 true [7,10,17,28] bankPool colAxis20Steps colAxis20Reject v c nd
private theorem colAxis21Steps : ([7,10,20,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[10],[7,10],[20],[7,20],[10,20],[7,10,20],[25],[7,25],[10,25],[7,10,25],[20,25],[7,20,25],[10,20,25],[7,10,20,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep1024,bankStep1048576,bankStep33554432,bankStep1152,bankStep1048704,bankStep33554560,bankStep1049600,bankStep33555456,bankStep34603008,bankStep1049728,bankStep33555584,bankStep34603136,bankStep34604032,bankStep34604160,Bool.true_and]
private theorem colAxis21Reject : (bankPool [7,10,20,25]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis21 : excludesAxis 29960385 true [7,10,20,25] :=
  fun t v c nd => axis_impossible 29960385 true [7,10,20,25] bankPool colAxis21Steps colAxis21Reject v c nd
private theorem colAxis22Steps : ([7,12,17,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[12],[7,12],[17],[7,17],[12,17],[7,12,17],[26],[7,26],[12,26],[7,12,26],[17,26],[7,17,26],[12,17,26],[7,12,17,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep4096,bankStep131072,bankStep67108864,bankStep4224,bankStep131200,bankStep67108992,bankStep135168,bankStep67112960,bankStep67239936,bankStep135296,bankStep67113088,bankStep67240064,bankStep67244032,bankStep67244160,Bool.true_and]
private theorem colAxis22Reject : (bankPool [7,12,17,26]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis22 : excludesAxis 29960385 true [7,12,17,26] :=
  fun t v c nd => axis_impossible 29960385 true [7,12,17,26] bankPool colAxis22Steps colAxis22Reject v c nd
private theorem colAxis23Steps : ([7,12,18,25] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[7],[12],[7,12],[18],[7,18],[12,18],[7,12,18],[25],[7,25],[12,25],[7,12,25],[18,25],[7,18,25],[12,18,25],[7,12,18,25]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep128,bankStep4096,bankStep262144,bankStep33554432,bankStep4224,bankStep262272,bankStep33554560,bankStep266240,bankStep33558528,bankStep33816576,bankStep266368,bankStep33558656,bankStep33816704,bankStep33820672,bankStep33820800,Bool.true_and]
private theorem colAxis23Reject : (bankPool [7,12,18,25]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis23 : excludesAxis 29960385 true [7,12,18,25] :=
  fun t v c nd => axis_impossible 29960385 true [7,12,18,25] bankPool colAxis23Steps colAxis23Reject v c nd
private theorem colAxis24Steps : ([9,14,18,21] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[9],[14],[9,14],[18],[9,18],[14,18],[9,14,18],[21],[9,21],[14,21],[9,14,21],[18,21],[9,18,21],[14,18,21],[9,14,18,21]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep512,bankStep16384,bankStep262144,bankStep2097152,bankStep16896,bankStep262656,bankStep2097664,bankStep278528,bankStep2113536,bankStep2359296,bankStep279040,bankStep2114048,bankStep2359808,bankStep2375680,bankStep2376192,Bool.true_and]
private theorem colAxis24Reject : (bankPool [9,14,18,21]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis24 : excludesAxis 29960385 true [9,14,18,21] :=
  fun t v c nd => axis_impossible 29960385 true [9,14,18,21] bankPool colAxis24Steps colAxis24Reject v c nd
private theorem colAxis25Steps : ([9,14,19,20] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[9],[14],[9,14],[19],[9,19],[14,19],[9,14,19],[20],[9,20],[14,20],[9,14,20],[19,20],[9,19,20],[14,19,20],[9,14,19,20]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep512,bankStep16384,bankStep524288,bankStep1048576,bankStep16896,bankStep524800,bankStep1049088,bankStep540672,bankStep1064960,bankStep1572864,bankStep541184,bankStep1065472,bankStep1573376,bankStep1589248,bankStep1589760,Bool.true_and]
private theorem colAxis25Reject : (bankPool [9,14,19,20]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis25 : excludesAxis 29960385 true [9,14,19,20] :=
  fun t v c nd => axis_impossible 29960385 true [9,14,19,20] bankPool colAxis25Steps colAxis25Reject v c nd
private theorem colAxis26Steps : ([10,13,17,22] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[10],[13],[10,13],[17],[10,17],[13,17],[10,13,17],[22],[10,22],[13,22],[10,13,22],[17,22],[10,17,22],[13,17,22],[10,13,17,22]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep1024,bankStep8192,bankStep131072,bankStep4194304,bankStep9216,bankStep132096,bankStep4195328,bankStep139264,bankStep4202496,bankStep4325376,bankStep140288,bankStep4203520,bankStep4326400,bankStep4333568,bankStep4334592,Bool.true_and]
private theorem colAxis26Reject : (bankPool [10,13,17,22]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis26 : excludesAxis 29960385 true [10,13,17,22] :=
  fun t v c nd => axis_impossible 29960385 true [10,13,17,22] bankPool colAxis26Steps colAxis26Reject v c nd
private theorem colAxis27Steps : ([10,13,19,20] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[10],[13],[10,13],[19],[10,19],[13,19],[10,13,19],[20],[10,20],[13,20],[10,13,20],[19,20],[10,19,20],[13,19,20],[10,13,19,20]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep1024,bankStep8192,bankStep524288,bankStep1048576,bankStep9216,bankStep525312,bankStep1049600,bankStep532480,bankStep1056768,bankStep1572864,bankStep533504,bankStep1057792,bankStep1573888,bankStep1581056,bankStep1582080,Bool.true_and]
private theorem colAxis27Reject : (bankPool [10,13,19,20]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis27 : excludesAxis 29960385 true [10,13,19,20] :=
  fun t v c nd => axis_impossible 29960385 true [10,13,19,20] bankPool colAxis27Steps colAxis27Reject v c nd
private theorem colAxis28Steps : ([11,12,17,22] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[11],[12],[11,12],[17],[11,17],[12,17],[11,12,17],[22],[11,22],[12,22],[11,12,22],[17,22],[11,17,22],[12,17,22],[11,12,17,22]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep2048,bankStep4096,bankStep131072,bankStep4194304,bankStep6144,bankStep133120,bankStep4196352,bankStep135168,bankStep4198400,bankStep4325376,bankStep137216,bankStep4200448,bankStep4327424,bankStep4329472,bankStep4331520,Bool.true_and]
private theorem colAxis28Reject : (bankPool [11,12,17,22]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis28 : excludesAxis 29960385 true [11,12,17,22] :=
  fun t v c nd => axis_impossible 29960385 true [11,12,17,22] bankPool colAxis28Steps colAxis28Reject v c nd
private theorem colAxis29Steps : ([11,12,18,21] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[11],[12],[11,12],[18],[11,18],[12,18],[11,12,18],[21],[11,21],[12,21],[11,12,21],[18,21],[11,18,21],[12,18,21],[11,12,18,21]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep2048,bankStep4096,bankStep262144,bankStep2097152,bankStep6144,bankStep264192,bankStep2099200,bankStep266240,bankStep2101248,bankStep2359296,bankStep268288,bankStep2103296,bankStep2361344,bankStep2363392,bankStep2365440,Bool.true_and]
private theorem colAxis29Reject : (bankPool [11,12,18,21]).all (fun w => !(axisFits 29960385 true w)) = true := by decide +kernel
private theorem colAxis29 : excludesAxis 29960385 true [11,12,18,21] :=
  fun t v c nd => axis_impossible 29960385 true [11,12,18,21] bankPool colAxis29Steps colAxis29Reject v c nd
private theorem bankCons {P : List M → Prop} {v : List M} {t : List (List M)}
    (h : P v) (r : ∀ z ∈ t, P z) : ∀ z ∈ v::t, P z := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hz; exact h; exact r z hz
private theorem bankScanFirst {cs can : List (List M)} {cl : List M}
    (h : missing cs [] = some cl) (s : cl.all (fun m => scan cs can 3 [m]) = true) :
    scan cs can 4 [] = true := by simpa [scan,h] using s
private def rowBanks : List (List M) := [[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,19,28],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[11,12,17,22],[11,12,18,21]]
private theorem rowAll : ∀ v ∈ rowBanks, excludesAxis 29960385 false v := (bankCons rowAxis0 (bankCons rowAxis1 (bankCons rowAxis2 (bankCons rowAxis3 (bankCons rowAxis4 (bankCons rowAxis5 (bankCons rowAxis6 (bankCons rowAxis7 (bankCons rowAxis8 (bankCons rowAxis9 (bankCons rowAxis10 (bankCons rowAxis11 (bankCons rowAxis12 (bankCons rowAxis13 (bankCons rowAxis14 (bankCons rowAxis15 (bankCons rowAxis16 (bankCons rowAxis17 (bankCons rowAxis18 (bankCons rowAxis19 (bankCons rowAxis20 (bankCons rowAxis21 (bankCons rowAxis22 (bankCons rowAxis23 (bankCons rowAxis24 (bankCons rowAxis25 (bankCons rowAxis26 (bankCons rowAxis27 (bankCons rowAxis28 (bankCons rowAxis29 (by simp : ∀ z ∈ ([] : List (List M)), excludesAxis 29960385 false z)))))))))))))))))))))))))))))))
private theorem rowFour : allFour rowBanks = true := by decide +kernel
private theorem rowFirst : missing (clauses 29960385 false) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS1 : scan (clauses 29960385 false) rowBanks 3 [1] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS5 : scan (clauses 29960385 false) rowBanks 3 [5] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS9 : scan (clauses 29960385 false) rowBanks 3 [9] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS13 : scan (clauses 29960385 false) rowBanks 3 [13] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS17 : scan (clauses 29960385 false) rowBanks 3 [17] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS21 : scan (clauses 29960385 false) rowBanks 3 [21] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS25 : scan (clauses 29960385 false) rowBanks 3 [25] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS29 : scan (clauses 29960385 false) rowBanks 3 [29] = true := by decide +kernel
private theorem rowScan : scan (clauses 29960385 false) rowBanks 4 [] = true := by
  apply bankScanFirst rowFirst
  simp only [List.all_cons,List.all_nil,rowS1,rowS5,rowS9,rowS13,rowS17,rowS21,rowS25,rowS29,Bool.true_and]
private def colBanks : List (List M) := [[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,19,28],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[11,12,17,22],[11,12,18,21]]
private theorem colAll : ∀ v ∈ colBanks, excludesAxis 29960385 true v := (bankCons colAxis0 (bankCons colAxis1 (bankCons colAxis2 (bankCons colAxis3 (bankCons colAxis4 (bankCons colAxis5 (bankCons colAxis6 (bankCons colAxis7 (bankCons colAxis8 (bankCons colAxis9 (bankCons colAxis10 (bankCons colAxis11 (bankCons colAxis12 (bankCons colAxis13 (bankCons colAxis14 (bankCons colAxis15 (bankCons colAxis16 (bankCons colAxis17 (bankCons colAxis18 (bankCons colAxis19 (bankCons colAxis20 (bankCons colAxis21 (bankCons colAxis22 (bankCons colAxis23 (bankCons colAxis24 (bankCons colAxis25 (bankCons colAxis26 (bankCons colAxis27 (bankCons colAxis28 (bankCons colAxis29 (by simp : ∀ z ∈ ([] : List (List M)), excludesAxis 29960385 true z)))))))))))))))))))))))))))))))
private theorem colFour : allFour colBanks = true := by decide +kernel
private theorem colFirst : missing (clauses 29960385 true) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS1 : scan (clauses 29960385 true) colBanks 3 [1] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS5 : scan (clauses 29960385 true) colBanks 3 [5] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS9 : scan (clauses 29960385 true) colBanks 3 [9] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS13 : scan (clauses 29960385 true) colBanks 3 [13] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS17 : scan (clauses 29960385 true) colBanks 3 [17] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS21 : scan (clauses 29960385 true) colBanks 3 [21] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS25 : scan (clauses 29960385 true) colBanks 3 [25] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS29 : scan (clauses 29960385 true) colBanks 3 [29] = true := by decide +kernel
private theorem colScan : scan (clauses 29960385 true) colBanks 4 [] = true := by
  apply bankScanFirst colFirst
  simp only [List.all_cons,List.all_nil,colS1,colS5,colS9,colS13,colS17,colS21,colS25,colS29,Bool.true_and]
private theorem applyEight (slack : ∀ r ∈ rowBanks, ∀ c ∈ colBanks, deniesQuartets 29960385 r c)
    (gs : List G) (len : gs.length ≤ 8) (out : decode 29960385 ∈ gs.foldl step free) : False :=
  close_eight 29960385 rowBanks colBanks rowScan colScan rowFour colFour rowAll colAll slack gs len out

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

private theorem support_of_run {q s : Nat} {ws : List Nat}
    (h : RunD false (domain q) (targetWord q) s ws) : supportsTarget q ws = true := by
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
    exact ⟨w, hw, by simp [footprint,ones,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one,hi,Nat.add_comm i (q+1),Nat.add_comm 1 i,hp,hn]⟩
  · rw [show (ones q).testBit i = false by simpa [ones,Nat.testBit_two_pow_sub_one] using hi]
    apply List.any_eq_false.mpr
    intro w hw
    simp [footprint,ones,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi]

def possible (q : Nat) : Nat → List Nat → Bool
  | 0,ws => ws == [targetWord q]
  | s+1,ws => decide (ws.length ≤ s+2) && supportsTarget q ws &&
      nextD false (domain q) (s+2-ws.length) ws (fun _ ys => possible q s ys)

private theorem possible_of_run {q s : Nat} {ws : List Nat}
    (h : RunD false (domain q) (targetWord q) s ws) : possible q s ws = true := by
  induction s generalizing ws with
  | zero => simp [possible,zero_done h rfl]
  | succ s ih =>
    have hlen := run_len h
    simp only [possible,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨by omega,support_of_run h⟩,nextD_complete h s rfl ws (List.Perm.refl _) _ (fun _ _ hh => ih hh)⟩

def ruled (q k : Nat) (xs : List Nat) : Bool :=
  xs.sublists.all fun ws => !(supportsTarget q ws) ||
    (List.range (k+1)).all fun s => decide (s+1 < ws.length) || !(possible q s ws)

private theorem ruled_sound {q k : Nat} {xs ws : List Nat} {s : Nat}
    (ok : ruled q k xs = true) (hr : RunD false (domain q) (targetWord q) s ws)
    (hn : ws.Nodup) (hsub : ∀ w ∈ ws, w ∈ xs) (hs : s ≤ k) : False := by
  let zs := xs.dedup.filter (· ∈ ws)
  have hz : zs.Sublist xs := (List.filter_sublist ..).trans (List.dedup_sublist _)
  have hp : ws.Perm zs := by
    apply (List.perm_ext_iff_of_nodup hn (List.Nodup.filter _ (List.nodup_dedup _))).2
    intro w
    simp only [zs,List.mem_filter,List.mem_dedup,decide_eq_true_eq]
    exact ⟨fun h => ⟨hsub _ h,h⟩,And.right⟩
  have h := Run.perm hp hr
  have chk := List.all_eq_true.mp ok zs (List.mem_sublists.mpr hz)
  have cov := support_of_run h
  simp only [cov,Bool.not_true,Bool.false_or] at chk
  have chk' := List.all_eq_true.mp chk s (List.mem_range.mpr (by omega))
  have hlen := run_len h
  simp [possible_of_run h,show ¬s+1<zs.length by omega] at chk'

-- A representation records exactly the bits read by each cell of the sample list.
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
    (ok : ruled q k (roots.map (· &&& domain q)) = true)
    (hm : t ∈ gs.foldl step (↑P)) (hk : gs.length ≤ k) : False := by
  obtain ⟨p,b,hs,hr,ha⟩ := simulate q hlen roots gs (↑P) 0 roots rfl avail
  obtain ⟨w,hw,fw⟩ := ha _ hm
  obtain rfl := fits_unique hlen ft fw
  have hav : Avail false (domain q) b (targetWord q) := Or.inr (Or.inl ⟨_,hw,rfl⟩)
  obtain ⟨s,ws,hl,nd,sub,h⟩ := reach_to_run hd hd0 ft.2.1 hz hnc hr hav
  rw [ft.1] at h
  exact ruled_sound ok h nd sub (by omega)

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
    (approved : ∀ j, ruled q 8 (((rep j).map (labelWire rw cw)).map (· &&& domain q)) = true)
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
private def sampleCells : List Cell := [(1,4),(2,0),(4,1),(3,3),(4,0),(0,3),(0,4),(2,0),(1,3),(3,3),(2,4),(0,1),(1,3),(1,4),(4,0),(3,2),(4,1),(0,1),(3,0),(2,4),(1,0),(3,0),(2,2),(4,1),(0,1),(1,0),(4,1),(0,2),(2,4),(3,3),(1,4),(4,1),(3,2),(0,2),(0,4),(1,3),(0,1),(2,2),(1,3),(4,0),(2,4),(0,3),(2,2),(0,4),(2,2),(1,0),(4,0),(3,2),(3,3),(0,3),(0,2),(3,2),(2,0),(1,4),(4,1),(3,0),(0,2),(0,3),(0,4),(2,4),(4,1),(0,4),(1,0),(2,4),(4,0),(3,2),(0,4),(2,2),(4,1),(0,1),(3,3),(0,3),(4,0),(0,1),(0,2),(2,0),(3,2),(0,3),(3,0),(3,3),(2,0),(1,3),(3,0),(0,3),(3,2),(0,4),(1,0),(1,3),(2,0),(2,2),(3,2),(2,4),(4,1),(3,3),(1,0),(0,4),(2,4),(0,2),(2,2),(4,0),(0,4),(1,3),(1,4),(0,3),(2,2),(0,4),(3,0),(0,2),(2,0),(3,3),(0,1),(1,4),(0,1),(3,3),(1,0),(1,4),(1,3),(3,0),(3,3),(3,0),(0,1),(1,0),(3,0),(0,2),(4,0),(4,1),(1,3),(4,4),(2,1),(3,1),(4,3),(4,2),(2,3),(0,0),(2,3),(4,3),(3,1),(2,1),(3,1),(1,2),(3,4),(4,4),(4,2),(2,1),(0,0),(3,1),(2,3),(1,2),(0,0),(1,2),(4,2),(2,1),(0,0),(1,1),(1,2),(4,4),(2,3),(1,2),(4,4),(3,4),(0,0),(4,4),(2,3),(1,1),(2,1),(1,1),(4,3),(3,4),(4,3),(2,3),(3,4),(4,2),(1,1),(0,0),(1,2),(3,4),(0,0),(4,2),(3,1),(0,0),(1,1),(4,3),(3,4),(4,4),(2,1),(4,3),(3,1),(1,2),(1,2),(3,4),(0,0),(2,3),(2,1),(3,1),(3,4),(0,0),(4,3),(1,2),(4,2),(1,1),(1,2),(3,4),(4,2),(2,3),(1,1),(4,3),(0,0),(1,1),(3,1),(1,2),(4,4),(1,1),(2,1),(4,3),(0,0),(4,4),(4,3),(4,4),(4,2),(2,3),(2,1),(3,1),(2,3),(1,1),(4,3),(3,1),(3,4),(4,2),(2,1),(4,3),(3,4),(0,0),(1,1),(2,1),(3,1),(3,4),(4,2),(2,3),(3,1),(4,2),(1,1),(2,1),(0,0),(4,2),(2,3),(4,4),(4,2),(4,4),(2,3),(1,1),(2,1),(1,2),(3,4),(4,4)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def rw (m : M) : Nat := (#[0x0,0x801000080801080124002022200401202952500504d484e0c142c120410c0,0x14020201001523403020a0504c501000843900c0818400008040409084206202,0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0xa244420b020100302000428210904a20000220a1602101110202a4020900904,0xa2c4520b0a090138212442a232b04e21202b72f16525d595e2c3e6c329419c4,0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x1e2e4721b0b5b353b232e47a6f7b14e2963bb7ef97d65d59de6c7efcb6b47bc6,0x2000988c4002040c4889090100042a0409c448004829a0840113000240490410,0x2008998c4082841cc89b490302262a441bc6dd254879edcc4f1f142e524d14d0,0x34029a8d4017274c78a9a9514c543a048dfd48c0c9ada08481534092c4696612,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x3e2edfadf0b7b75ffabbed7b6f7f3ee69fffffefdffffddddf7f7efef6fd7fd6,0x41d120520f4848a0054412849080c11960000010200002222080810109028028,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x55d322530f5d6be03564b2d4dcd0d119e43900d0a1840222a0c0c1918d22e22a,0x55db23530fddebf0b576f2d6def2d159f63b95f5a1d44f6aeeccd5bd9f26f2ea,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x5ff76673bf7d7be33764b6fcfdd9d5bbe43922dab7861233b0e0ebd1adb2eb2e,0x5fff6773bffdfbf3b776f6fefffbd5fbf63bb7ffb7d65f7bfeecfffdbfb6fbee,0x61d1b8de4f4a4cac4dcd1b859084eb1d69c448106829a2a621938103494b8438,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x75dbbbdf4fdfeffcfdfffbd7def6fb5dffffddf5e9fdefeeefdfd5bfdf6ff6fa,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0x6bfdfdfeffeadcbfcfdf5fafb3afefff7bc6ff3f7e7bffff7fbfbf6f7bdf9dfc,0x7ff7feffff7f7fef7fedbffdfdddffbfedfd6adaffafb2b7b1f3ebd3edfbef3e,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe] : Array Nat)[m.val]!
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def cw (m : M) : Nat := (#[0x0,0x801000080801080124002022200402d482810828a92028120c10004688124,0xc068e25603321060a28207005050e064202800020000460208000210b061008,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x1091201008040ac03004900048d090101000120c0c2028140219284610810000,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x22040429240502104400688200801a880a44140411541800406049040002650,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x1ebfef77faf7fbf7be7ef6fa6fff9ffeffeefb5cefbffff6a7bfedf75fefb77c,0x61401088050804084181090590006001001104a31040000958401208a0104882,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x7ddfbfbd6dbfafdefbbff977dff7fe577f5bbebfbeeabe7ffbf9fb6fbfffd9ae,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda,0x6f6edfeff7fbf53fcffb6fffb72f6fefefffedf3f3dfd7ebfde6d7b9ef7efffe,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2,0x73f971da9fccdef9f5d7df8ffafaf1f9bdfd7fffdffffb9fdf7fffdef4f9eff6,0x7ff7feffff7f7fef7fedbffdfdddffbfd2b7d7ef7d756dfd7edf3efffb977eda,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe] : Array Nat)[m.val]!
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
private theorem fitT : Fits sampleCells (domain 127) (decode 29960385) (targetWord 127) := by
  unfold Fits decode
  simp only [Set.mem_setOf_eq]
  decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def turns : Array Bool := #[false,false,false,false,false,false,true,true,true,true,true,true]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perR : Array (Array (Fin 5)) := #[#[0,1,2,3,4],#[0,1,3,2,4],#[0,2,1,3,4],#[0,2,3,1,4],#[0,3,1,2,4],#[0,3,2,1,4],#[0,4,1,2,3],#[0,4,1,3,2],#[0,4,2,1,3],#[0,4,2,3,1],#[0,4,3,1,2],#[0,4,3,2,1]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perRM : Array (Array M) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],#[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31],#[0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31],#[0,1,8,9,2,3,10,11,4,5,12,13,6,7,14,15,16,17,24,25,18,19,26,27,20,21,28,29,22,23,30,31],#[0,1,4,5,8,9,12,13,2,3,6,7,10,11,14,15,16,17,20,21,24,25,28,29,18,19,22,23,26,27,30,31],#[0,1,8,9,4,5,12,13,2,3,10,11,6,7,14,15,16,17,24,25,20,21,28,29,18,19,26,27,22,23,30,31],#[0,1,4,5,8,9,12,13,16,17,20,21,24,25,28,29,2,3,6,7,10,11,14,15,18,19,22,23,26,27,30,31],#[0,1,4,5,16,17,20,21,8,9,12,13,24,25,28,29,2,3,6,7,18,19,22,23,10,11,14,15,26,27,30,31],#[0,1,8,9,4,5,12,13,16,17,24,25,20,21,28,29,2,3,10,11,6,7,14,15,18,19,26,27,22,23,30,31],#[0,1,16,17,4,5,20,21,8,9,24,25,12,13,28,29,2,3,18,19,6,7,22,23,10,11,26,27,14,15,30,31],#[0,1,8,9,16,17,24,25,4,5,12,13,20,21,28,29,2,3,10,11,18,19,26,27,6,7,14,15,22,23,30,31],#[0,1,16,17,8,9,24,25,4,5,20,21,12,13,28,29,2,3,18,19,10,11,26,27,6,7,22,23,14,15,30,31]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perC : Array (Array (Fin 5)) := #[#[0,1,2,3,4],#[0,1,2,4,3],#[0,1,3,2,4],#[0,1,3,4,2],#[0,1,4,2,3],#[0,1,4,3,2],#[0,2,3,4,1],#[0,2,4,3,1],#[0,3,2,4,1],#[0,3,4,2,1],#[0,4,2,3,1],#[0,4,3,2,1]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perCM : Array (Array M) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],#[0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31],#[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31],#[0,1,2,3,16,17,18,19,4,5,6,7,20,21,22,23,8,9,10,11,24,25,26,27,12,13,14,15,28,29,30,31],#[0,1,2,3,8,9,10,11,16,17,18,19,24,25,26,27,4,5,6,7,12,13,14,15,20,21,22,23,28,29,30,31],#[0,1,2,3,16,17,18,19,8,9,10,11,24,25,26,27,4,5,6,7,20,21,22,23,12,13,14,15,28,29,30,31],#[0,1,16,17,2,3,18,19,4,5,20,21,6,7,22,23,8,9,24,25,10,11,26,27,12,13,28,29,14,15,30,31],#[0,1,16,17,2,3,18,19,8,9,24,25,10,11,26,27,4,5,20,21,6,7,22,23,12,13,28,29,14,15,30,31],#[0,1,16,17,4,5,20,21,2,3,18,19,6,7,22,23,8,9,24,25,12,13,28,29,10,11,26,27,14,15,30,31],#[0,1,16,17,8,9,24,25,2,3,18,19,10,11,26,27,4,5,20,21,12,13,28,29,6,7,22,23,14,15,30,31],#[0,1,16,17,4,5,20,21,8,9,24,25,12,13,28,29,2,3,18,19,6,7,22,23,10,11,26,27,14,15,30,31],#[0,1,16,17,8,9,24,25,4,5,20,21,12,13,28,29,2,3,18,19,10,11,26,27,6,7,22,23,14,15,30,31]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def pointMove (s : Fin 12) (p : Cell) : Cell :=
  let t := turns[s.val]!
  ((perR[s.val]!)[(if t then p.2 else p.1).val]!,(perC[s.val]!)[(if t then p.1 else p.2).val]!)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def labelMove (s : Fin 12) (t : WireLabel) : WireLabel :=
  ((if turns[s.val]! then !t.1 else t.1),
    if t.1 then (perCM[s.val]!)[t.2.val]! else (perRM[s.val]!)[t.2.val]!)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def labelBit (t : WireLabel) (p : Cell) := bit t.2 (if t.1 then p.2 else p.1)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem tableNum : ∀ (s : Fin 12) (p : Cell), table 29960385 (pointMove s p) = table 29960385 p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum0 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 0 p) = labelBit (labelMove 0 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum1 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 1 p) = labelBit (labelMove 1 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum2 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 2 p) = labelBit (labelMove 2 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum3 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 3 p) = labelBit (labelMove 3 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum4 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 4 p) = labelBit (labelMove 4 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum5 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 5 p) = labelBit (labelMove 5 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum6 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 6 p) = labelBit (labelMove 6 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum7 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 7 p) = labelBit (labelMove 7 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum8 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 8 p) = labelBit (labelMove 8 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum9 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 9 p) = labelBit (labelMove 9 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum10 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 10 p) = labelBit (labelMove 10 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum11 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 11 p) = labelBit (labelMove 11 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem srcNum : ∀ (s : Fin 12) (t : WireLabel) (p : Cell), labelBit t (pointMove s p) = labelBit (labelMove s t) p := by
  intro s
  fin_cases s
  · exact sourceNum0
  · exact sourceNum1
  · exact sourceNum2
  · exact sourceNum3
  · exact sourceNum4
  · exact sourceNum5
  · exact sourceNum6
  · exact sourceNum7
  · exact sourceNum8
  · exact sourceNum9
  · exact sourceNum10
  · exact sourceNum11
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem inv (s : Fin 12) : pointMove s ⁻¹' decode 29960385 = decode 29960385 := by
  ext p
  change (table 29960385 (pointMove s p) = true) ↔ (table 29960385 p = true)
  rw [tableNum]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem labelInv (s : Fin 12) (t : WireLabel) : pointMove s ⁻¹' labelSet t = labelSet (labelMove s t) := by
  ext p
  change (labelBit t (pointMove s p) = true) ↔ (labelBit (labelMove s t) p = true)
  rw [srcNum]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def bankReps : Array (List WireLabel) := #[rootLabels [3,12,21,26] [3,12,21,26],rootLabels [3,12,21,26] [3,12,22,25],rootLabels [3,12,21,26] [3,13,20,26],rootLabels [3,12,21,26] [3,13,22,24],rootLabels [3,12,21,26] [3,14,20,25],rootLabels [3,12,21,26] [3,14,21,24],rootLabels [3,12,21,26] [5,10,19,28],rootLabels [3,12,21,26] [5,10,22,25],rootLabels [3,12,21,26] [5,11,18,28],rootLabels [3,12,21,26] [5,11,22,24],rootLabels [3,12,21,26] [5,14,18,25],rootLabels [3,12,21,26] [5,14,19,24],rootLabels [3,12,21,26] [6,9,19,28],rootLabels [3,12,21,26] [6,9,21,26],rootLabels [3,12,21,26] [6,11,17,28],rootLabels [3,12,21,26] [6,11,21,24],rootLabels [3,12,21,26] [6,13,17,26],rootLabels [3,12,21,26] [6,13,19,24],rootLabels [3,12,21,26] [7,9,18,28],rootLabels [3,12,21,26] [7,9,20,26],rootLabels [3,12,21,26] [7,10,17,28],rootLabels [3,12,21,26] [7,10,20,25],rootLabels [3,12,21,26] [7,12,17,26],rootLabels [3,12,21,26] [7,12,18,25],rootLabels [3,12,21,26] [9,14,18,21],rootLabels [3,12,21,26] [10,13,17,22],rootLabels [3,12,21,26] [10,13,19,20],rootLabels [3,12,21,26] [11,12,17,22],rootLabels [3,12,21,26] [11,12,18,21],rootLabels [3,13,20,26] [3,12,21,26],rootLabels [3,13,20,26] [3,12,22,25],rootLabels [3,13,20,26] [3,13,20,26],rootLabels [3,13,20,26] [3,13,22,24],rootLabels [3,13,20,26] [3,14,20,25],rootLabels [3,13,20,26] [3,14,21,24],rootLabels [3,13,20,26] [5,10,19,28],rootLabels [3,13,20,26] [5,10,22,25],rootLabels [3,13,20,26] [5,11,18,28],rootLabels [3,13,20,26] [5,14,18,25],rootLabels [3,13,20,26] [6,9,19,28],rootLabels [3,13,20,26] [6,9,21,26],rootLabels [3,13,20,26] [6,11,17,28],rootLabels [3,13,20,26] [6,11,21,24],rootLabels [3,13,20,26] [6,13,17,26],rootLabels [3,13,20,26] [6,13,19,24],rootLabels [3,13,20,26] [7,9,18,28],rootLabels [3,13,20,26] [7,10,17,28],rootLabels [3,13,20,26] [7,10,20,25],rootLabels [3,13,20,26] [7,12,18,25],rootLabels [3,13,20,26] [10,13,17,22],rootLabels [3,13,20,26] [10,13,19,20],rootLabels [3,13,20,26] [11,12,18,21],rootLabels [3,14,20,25] [3,12,21,26],rootLabels [3,14,20,25] [3,12,22,25],rootLabels [3,14,20,25] [3,13,20,26],rootLabels [3,14,20,25] [3,13,22,24],rootLabels [3,14,20,25] [3,14,20,25],rootLabels [3,14,20,25] [3,14,21,24],rootLabels [3,14,20,25] [5,10,19,28],rootLabels [3,14,20,25] [5,11,18,28],rootLabels [3,14,20,25] [6,9,19,28],rootLabels [3,14,20,25] [6,11,17,28],rootLabels [3,14,20,25] [6,11,21,24],rootLabels [3,14,20,25] [6,13,19,24],rootLabels [3,14,20,25] [7,10,17,28],rootLabels [3,14,20,25] [7,10,20,25],rootLabels [3,14,20,25] [7,12,18,25],rootLabels [3,14,20,25] [10,13,19,20],rootLabels [3,14,20,25] [11,12,18,21],rootLabels [6,11,17,28] [3,12,21,26],rootLabels [6,11,17,28] [3,12,22,25],rootLabels [6,11,17,28] [3,13,20,26],rootLabels [6,11,17,28] [3,13,22,24],rootLabels [6,11,17,28] [3,14,21,24],rootLabels [6,11,17,28] [6,11,21,24],rootLabels [6,11,17,28] [6,13,19,24],rootLabels [6,11,17,28] [7,10,20,25],rootLabels [6,11,17,28] [7,12,18,25],rootLabels [6,11,17,28] [10,13,19,20],rootLabels [6,11,17,28] [11,12,18,21],rootLabels [6,11,21,24] [6,11,21,24],rootLabels [6,11,21,24] [6,13,19,24],rootLabels [6,11,21,24] [7,12,18,25],rootLabels [6,11,21,24] [10,13,19,20],rootLabels [6,11,21,24] [11,12,18,21]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def rep (j : Fin 85) := bankReps[j.val]!
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked0 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked1 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked2 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked3 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked4 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked5 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked6 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked7 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked8 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked9 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked10 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked11 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked12 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked13 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked14 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked15 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked16 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked17 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked18 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked19 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked20 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked21 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked22 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked23 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked24 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked25 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked26 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked27 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked28 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a24dcacf022140f4a890d29210d2ea609c46a0a5e2bb09511332a4260d90d14,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked29 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked30 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked31 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked32 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked33 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked34 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked35 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked36 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked37 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked38 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked39 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked40 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked41 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked42 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked43 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked44 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked45 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked46 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked47 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked48 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked49 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked50 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked51 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x2a2cddacf0a2941fca9b4d2b232f2ee61bc6ff2f5e7bfddd5f3f3e6e72dd1dd4,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x75d3badf4f5f6fec7dedbbd5dcd4fb1dedfd48d0e9ada2a6a1d3c193cd6be63a,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked52 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked53 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked54 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked55 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked56 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked57 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked58 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked59 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x1099211008848ad0b016d0024af290503d483a1c8eaaba168339e94614e98124,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked60 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x228414292c0d0318452468a222a01e8adec6950c39fd3828526c5904468a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked61 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked62 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked63 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked64 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x6148118805888418c1934907922260412d592cb392ca920bd960d308a478c9a6,0x73f170da9f4c5ee975c59f8df8d8f1b990b557ef5d75699d5e5f3edef0916ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked65 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked66 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked67 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked68 : ruled 127 8 [0x140a03010095a350b032e0524e721040963b95e581d44d48ce4c54bc962472c2,0x3e26deadf037374f7aa9ad796d5d3ea68dfd6acadfafb09591736ad2e4f96f16,0x4bf56472bf6858a3074416acb189c5bb6000221a3602123330a0ab412992892c,0x61d9b9de4fcaccbccddf5b8792a6eb5d7bc6dd356879efee6f9f952f5b4f94f8,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked69 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked70 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked71 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x6f66deeff77b752f4fe92ffdb50d6fafc2b7c5e3715545e97cc616b9eb167eda] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked72 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x7dd7bebd6d3f2fce7badb975ddd5fe17521396af3c602c7d7ad93a6fbb97588a,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked73 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0xc0e8f2560b3a1168a3a607207270e466f4aa810a28a9662a1a0c1210f6e912c,0x1eb7ee77fa777be73e6cb6f86ddd9fbed2a6d34c6d356df4269f2cf75b873658,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked74 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked75 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked76 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked77 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked78 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked79 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x41d921520fc8c8b08556528692a2c1597202953520504f6a6e8c952d1b0690e8,0x6bf5fcfeff6a5caf4fcd1fadb18defbf69c46a1a7e2bb2b731b3ab4369db8d3c,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked80 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x61d1b8de4f4a4cac4dcd1b859084eb1d69c448106829a2a621938103494b8438,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked81 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x61d1b8de4f4a4cac4dcd1b859084eb1d69c448106829a2a621938103494b8438,0x1c97ae3568372bc63a2cb0704dd59e165202920c2c202c74229928671b871008,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x636050ca9748542945c10f8db00861a980b545e3515541895c461698e0106ed2] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked82 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x61d1b8de4f4a4cac4dcd1b859084eb1d69c448106829a2a621938103494b8438,0x1c9faf3568b7abd6ba3ef0724ff79e567f4aba1caeaabe76a3b9e9671fef912c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x636851ca97c8d439c5d34f8fb22a61e9adfd6df3d3dfd38bdd66d798e478eff6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked83 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x61d1b8de4f4a4cac4dcd1b859084eb1d69c448106829a2a621938103494b8438,0xe26ce67f27371270e6826f8250d0faec2a6c140611545e0248604b14b063658,0x12b961529ac4daf1b456d68a6afa91f8bdec7b5ccfbffb96873fedd654e9a774,0x6d4e9fad65bba51ecbbb697797276e476f5bacb3b2ca966bf9e0d329af7ed9ae,0x71d130980d0c0ec871859905d8d0f011101116af1c60281d5a593a4eb0914882] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem checked84 : ruled 127 8 [0x1e264621b03533433220a4786d5914a2843922ca9786101190606ad0a4b06b06,0x340a9b8d4097a75cf8bbe9534e763a449fffdde5c9fdedcccf5f54bed66d76d2,0x4bfd6572bfe8d8b3875656aeb3abc5fb7202b73f36525f7b7eacbf6d3b9699ec,0x61d1b8de4f4a4cac4dcd1b859084eb1d69c448106829a2a621938103494b8438,0xe2ecf67f2f3f1378e7a66fa272f0feeefeee950e39fd7e2a5a6c5b14f6eb77c,0x12b160529a445ae13444968868d891b890a4534c4d356994061f2cd650812650,0x6d469ead653b250e4ba9297595056e07421384a33040046978c01229ab16588a,0x71d931980d8c8ed8f197d907daf2f0513d593ebf9eeaba1fdb79fb4eb4f9c9a6] = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem approved : ∀ j : Fin 85, ruled 127 8 (((rep j).map (labelWire rw cw)).map (· &&& domain 127)) = true := by
  intro j
  fin_cases j
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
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
def colBanks : List (List M) := [[3,12,21,26],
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
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def mappedOK (r c : List M) (v : Nat) := (rootLabels r c).all (fun t => (rep (Fin.ofNat 85 (v/12))).contains (labelMove (Fin.ofNat 12 v) t))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map0 : List Nat := [0,12,24,36,48,60,72,84,96,108,120,132,144,156,168,180,192,204,216,228,240,252,264,276,288,273,300,312,324,336]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK0 : zipOK (mappedOK [3,12,21,26]) colBanks map0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map1 : List Nat := [25,49,1,61,13,37,97,121,73,133,85,109,169,193,145,205,157,181,241,265,217,277,229,253,301,325,289,337,275,313]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK1 : zipOK (mappedOK [3,12,22,25]) colBanks map1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map2 : List Nat := [348,360,372,384,396,408,420,432,444,90,456,127,468,480,492,504,516,528,540,164,552,564,298,576,525,201,588,600,311,612]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK2 : zipOK (mappedOK [3,13,20,26]) colBanks map2 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map3 : List Nat := [373,397,349,409,361,385,445,457,421,126,433,91,493,517,469,529,481,505,553,296,541,577,166,565,589,309,527,613,203,601]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK3 : zipOK (mappedOK [3,13,22,24]) colBanks map3 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map4 : List Nat := [624,636,648,660,672,684,696,426,708,78,451,103,720,476,732,744,550,756,741,152,768,780,226,792,501,177,563,804,251,816]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK4 : zipOK (mappedOK [3,14,20,25]) colBanks map4 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map5 : List Nat := [649,673,625,685,637,661,709,450,697,102,427,79,733,548,721,757,478,745,769,224,743,793,154,781,561,249,503,817,179,805]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK5 : zipOK (mappedOK [3,14,21,24]) colBanks map5 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map6 : List Nat := [14,2,38,26,62,50,146,158,218,230,290,271,74,86,242,254,302,314,98,110,170,182,326,338,122,134,194,206,266,278]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK6 : zipOK (mappedOK [5,10,19,28]) colBanks map6 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map7 : List Nat := [51,27,63,3,39,15,171,195,243,267,303,327,99,123,219,279,291,339,75,135,147,207,274,315,87,111,159,183,231,255]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK7 : zipOK (mappedOK [5,10,22,25]) colBanks map7 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map8 : List Nat := [362,350,386,374,410,398,470,482,542,162,523,199,422,434,554,566,590,602,446,92,494,506,310,614,458,129,518,530,299,578]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK8 : zipOK (mappedOK [5,11,18,28]) colBanks map8 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map9 : List Nat := [399,375,411,351,387,363,495,519,555,294,591,307,447,459,543,579,526,615,423,128,471,531,202,603,435,93,483,507,167,567]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK9 : zipOK (mappedOK [5,11,22,24]) colBanks map9 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map10 : List Nat := [638,626,662,650,686,674,722,474,739,150,499,175,698,428,770,782,562,806,710,80,734,746,250,818,453,105,551,758,227,794]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK10 : zipOK (mappedOK [5,14,18,25]) colBanks map10 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map11 : List Nat := [675,651,687,627,663,639,735,546,771,222,559,247,711,452,742,795,502,819,699,104,723,759,178,807,429,81,479,747,155,783]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK11 : zipOK (mappedOK [5,14,19,24]) colBanks map11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map12 : List Nat := [40,64,16,52,4,28,220,292,148,270,160,232,244,304,76,316,88,256,172,328,100,340,112,184,196,268,124,280,136,208]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK12 : zipOK (mappedOK [6,9,19,28]) colBanks map12 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map13 : List Nat := [65,41,53,17,29,5,245,305,173,329,197,269,221,293,101,341,125,281,149,272,77,317,137,209,161,233,89,257,113,185]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK13 : zipOK (mappedOK [6,9,21,26]) colBanks map13 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map14 : List Nat := [828,840,852,864,874,876,630,354,655,6,379,31,644,368,670,888,394,900,681,20,695,912,46,924,405,57,419,936,71,948]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK14 : zipOK (mappedOK [6,11,17,28]) colBanks map14 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map15 : List Nat := [954,932,943,921,910,899,822,618,811,342,607,319,800,584,766,960,538,972,789,284,755,982,214,984,573,261,515,996,191,1008]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK15 : zipOK (mappedOK [6,11,21,24]) colBanks map15 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map16 : List Nat := [842,830,866,854,878,875,642,366,679,18,403,55,632,356,694,914,418,938,657,8,671,890,70,950,381,33,395,902,47,926]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK16 : zipOK (mappedOK [6,13,17,26]) colBanks map16 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map17 : List Nat := [930,956,919,945,898,911,798,582,787,282,571,259,824,620,754,983,514,998,813,344,767,962,190,1010,609,321,539,974,215,986]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK17 : zipOK (mappedOK [6,13,19,24]) colBanks map17 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map18 : List Nat := [388,412,364,400,352,376,544,522,472,198,484,163,556,592,424,604,436,568,496,308,448,616,94,508,520,297,460,580,131,532]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK18 : zipOK (mappedOK [7,9,18,28]) colBanks map18 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map19 : List Nat := [413,389,401,365,377,353,557,593,497,306,521,295,545,524,449,617,461,581,473,200,425,605,130,533,485,165,437,569,95,509]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK19 : zipOK (mappedOK [7,9,20,26]) colBanks map19 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map20 : List Nat := [853,872,829,877,841,865,654,378,631,30,355,7,668,392,646,901,370,889,693,44,683,925,22,913,417,69,407,949,59,937]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK20 : zipOK (mappedOK [7,10,17,28]) colBanks map20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map21 : List Nat := [942,908,955,897,934,923,810,606,823,318,619,343,764,536,802,973,586,961,753,212,791,985,286,980,513,189,575,1009,263,997]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK21 : zipOK (mappedOK [7,10,20,25]) colBanks map21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map22 : List Nat := [870,855,879,831,867,843,666,390,691,42,415,67,656,380,682,927,406,951,633,32,647,903,58,939,357,9,371,891,23,915]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK22 : zipOK (mappedOK [7,12,17,26]) colBanks map22 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map23 : List Nat := [906,944,895,957,922,935,762,534,751,210,511,187,812,608,790,987,574,1011,825,320,803,975,262,999,621,345,587,963,287,978]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK23 : zipOK (mappedOK [7,12,18,25]) colBanks map23 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map24 : List Nat := [664,688,640,676,628,652,738,498,724,174,475,151,772,560,700,808,430,784,736,248,712,820,82,748,549,225,455,796,107,760]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK24 : zipOK (mappedOK [9,14,18,21]) colBanks map24 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map25 : List Nat := [689,665,677,641,653,629,773,558,737,246,547,223,740,500,713,821,454,797,725,176,701,809,106,761,477,153,431,785,83,749]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK25 : zipOK (mappedOK [9,14,19,20]) colBanks map25 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map26 : List Nat := [868,880,844,873,832,856,678,402,643,54,367,19,692,416,634,940,358,916,669,68,659,952,10,892,393,45,383,928,35,904]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK26 : zipOK (mappedOK [10,13,17,22]) colBanks map26 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map27 : List Nat := [918,896,931,909,958,947,786,570,799,258,583,283,752,512,826,1000,622,981,765,188,815,1012,346,964,537,213,611,988,323,976]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK27 : zipOK (mappedOK [10,13,19,20]) colBanks map27 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map28 : List Nat := [881,869,871,845,857,833,690,414,667,66,391,43,680,404,658,953,382,929,645,56,635,941,34,905,369,21,359,917,11,893]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK28 : zipOK (mappedOK [11,12,17,22]) colBanks map28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map29 : List Nat := [894,920,907,933,946,959,750,510,763,186,535,211,788,572,814,1013,610,989,801,260,827,1001,322,977,585,285,623,979,347,965]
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
    (P : Finset Tab) (rt : Route (decode 29960385) 8 P) (cov : covers P r.toFinset c.toFinset) : False := by
  obtain ⟨v,_,hv⟩ := zip_sound mapsOK r hr
  obtain ⟨code,_,ok⟩ := zip_sound hv c hc
  exact deny_relabel pointMove labelMove inv labelInv rep rw cw sampleCells sampleLen fitR fitC fitT
    (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) approved rt cov
    (Fin.ofNat 12 code) (Fin.ofNat 85 (code/12)) ok

end SlackWork

private theorem bankRowSub : rowBanks ⊆ SlackWork.rowBanks := by decide
private theorem bankColSub : colBanks ⊆ SlackWork.colBanks := by decide
theorem slackEight : ∀ r ∈ rowBanks, ∀ c ∈ colBanks, deniesQuartets 29960385 r c := by
  intro r hr c hc P rt cov _
  exact SlackWork.slackEight r (bankRowSub hr) c (bankColSub hc) P rt cov

end PEqualNP.Outside.L_meta_69734_aux

open PEqualNP.Outside.L_meta_69734_aux

theorem PEqualNP.Outside.L_meta_69734 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29960385 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs, len, out⟩
  exact applyEight slackEight gs len out
