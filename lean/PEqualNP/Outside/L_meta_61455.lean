import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61455_aux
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


private def cols : List (List M) := [[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,14,20,25],
[3,14,21,24],
[3,14,21,25],
[5,10,19,28],
[5,10,22,25],
[5,11,18,28],
[5,11,22,24],
[5,14,18,25],
[5,14,19,24],
[5,14,19,25],
[6,9,19,28],
[6,9,21,26],
[6,10,13,17],
[6,11,12,17],
[6,11,17,28],
[6,11,21,24],
[6,13,17,26],
[6,13,19,24],
[7,9,18,28],
[7,9,20,26],
[7,10,12,17],
[7,10,17,28],
[7,10,20,25],
[7,12,17,26],
[7,12,18,25],
[9,14,18,21],
[9,14,19,20],
[9,14,19,21],
[10,13,17,22],
[10,13,19,20],
[11,12,17,22],
[11,12,18,21]]
private def r0 : List M := [2,12,20,25]
private def g0 : List Nat := [47420350,47417175,47404725,47401550,47417175,47417175,47417175,238333806,125927806,147542175,147385925,322542175,247385925,238412181,122573425,122576600,129965561,147573425,147573425,147417175,172576600,247401550,122542175,97404725,126021556,126021556,125865306,97420350,322542175,122573425,122573425,122573425,126084056,238333806,147573425,147573425]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh0 : zipOK (cellOK 26912961 r0) cols g0 = true := by decide +kernel
private def r1 : List M := [2,12,22,25]
private def g1 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,122573425,122576600,129965561,147573425,147573425,147417175,172576600,247401550,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,122573425,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh1 : zipOK (cellOK 26912961 r1) cols g1 = true := by decide +kernel
private def r2 : List M := [2,14,20,25]
private def g2 : List Nat := [47417100,47417100,47401475,47401475,47417175,47417175,47417175,72495225,72495225,72479600,72479600,322542175,247385925,238411556,122573425,122576600,130746811,147573425,147573425,147417175,172576600,247401550,97479600,97479600,126020931,97495225,97495225,97417100,97417100,122573425,122573425,122573425,172495225,172495225,147417100,147417100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh2 : zipOK (cellOK 26912961 r2) cols g2 = true := by decide +kernel
private def r3 : List M := [3,12,21,26]
private def g3 : List Nat := [45857075,45857100,45841450,45841475,45857075,45857075,45857075,70935200,70935225,70919575,70919600,70935200,70935200,70935200,113739150,264036025,163895400,214036025,213723525,263879775,163895400,163895400,95919575,95841450,95935200,95935200,95857075,95935200,95935200,270919575,245841450,113973650,170935225,245841450,145857100,270919575]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh3 : zipOK (cellOK 26912961 r3) cols g3 = true := by decide +kernel
private def r4 : List M := [3,12,22,25]
private def g4 : List Nat := [47419575,47419600,47403950,47403975,47419575,47419575,47419575,72497700,72497725,72482075,72482100,72497700,72497700,72497700,122572800,122575975,83809831,147572800,147572800,147416550,172575975,247400925,97482075,97403950,97497700,97497700,97419575,97497700,97497700,272482075,247403950,122572800,172497725,247403950,147419600,272482075]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh4 : zipOK (cellOK 26912961 r4) cols g4 = true := by decide +kernel
private def r5 : List M := [3,13,20,26]
private def g5 : List Nat := [42728975,42728975,42713350,42713350,313692275,263848525,47712606,67807100,67807100,67791475,67791475,63895400,63895400,63895400,113739150,264036025,163895400,214036025,213723525,263879775,163895400,163895400,92791475,92791475,214020400,92807100,92807100,92728975,92728975,264036025,113739150,113973650,167807100,167807100,142728975,142728975]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh5 : zipOK (cellOK 26912961 r5) cols g5 = true := by decide +kernel
private def r6 : List M := [3,13,22,24]
private def g6 : List Nat := [42725825,38817175,42710200,38801550,42725825,42725825,42725825,67803950,314020525,67788325,138785925,67803950,67803950,67803950,113973425,113973650,163973650,138973425,138973425,138817175,163973650,238801550,92788325,92710200,92803950,92803950,92725825,92803950,92803950,267788325,242710200,113973425,163973650,242710200,138973425,267788325]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh6 : zipOK (cellOK 26912961 r6) cols g6 = true := by decide +kernel
private def r7 : List M := [3,14,20,25]
private def g7 : List Nat := [47416475,47416475,47400850,47400850,47416550,47416550,47416550,72494600,72494600,72478975,72478975,322541550,247385300,238802181,122572800,122575975,130746811,147572800,147572800,147416550,172575975,247400925,97478975,97478975,93025106,97494600,97494600,97416475,97416475,122572800,122572800,122572800,172494600,172494600,147416475,147416475]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh7 : zipOK (cellOK 26912961 r7) cols g7 = true := by decide +kernel
private def r8 : List M := [3,14,21,24]
private def g8 : List Nat := [45850825,38817175,45835200,38801550,45850825,45850825,45850825,70928950,63895400,70913325,138785925,70928950,70928950,70928950,113973425,264036025,163895400,138973425,138973425,138817175,163895400,238801550,95913325,95835200,95928950,95928950,95850825,95928950,95928950,270913325,245835200,113973425,163895400,245835200,138973425,270913325]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh8 : zipOK (cellOK 26912961 r8) cols g8 = true := by decide +kernel
private def r9 : List M := [4,10,18,25]
private def g9 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,82264831,76712086,82249206,82249206,82249206,76649586,82264831,82264831,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,241778056,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh9 : zipOK (cellOK 26912961 r9) cols g9 = true := by decide +kernel
private def r10 : List M := [4,10,22,25]
private def g10 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,122576600,122576600,83811706,83811706,147576600,147576600,172576600,172576600,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,241537181,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh10 : zipOK (cellOK 26912961 r10) cols g10 = true := by decide +kernel
private def r11 : List M := [4,14,18,25]
private def g11 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,122573425,122573475,82249206,147573425,147573425,147417175,172573475,247401550,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,122573425,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh11 : zipOK (cellOK 26912961 r11) cols g11 = true := by decide +kernel
private def r12 : List M := [5,10,19,28]
private def g12 : List Nat := [45076600,45076600,45060975,45060975,314476025,264632275,179152756,64522900,64679150,145201600,145201600,64679150,64679150,64679150,120232850,120232850,164679150,214819775,145232850,145232850,170232850,170232850,95060975,95060975,214804150,214491650,314491650,95076600,95076600,264819775,114522900,114757400,164679150,164522900,145076600,145076600]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh12 : zipOK (cellOK 26912961 r12) cols g12 = true := by decide +kernel
private def r13 : List M := [5,10,22,25]
private def g13 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,122576600,122576600,83811706,83811706,147576600,147576600,172576600,172576600,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,241537181,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh13 : zipOK (cellOK 26912961 r13) cols g13 = true := by decide +kernel
private def r14 : List M := [5,11,18,28]
private def g14 : List Nat := [41948475,41948425,41932850,41932800,41948425,41948425,41948425,64522900,64679150,142073425,141917175,317073425,241917175,64679150,117104675,117104725,164679150,142104675,142104675,141948425,167104725,241932800,117073425,91932850,214804150,214491650,314491650,91948475,317073425,117104675,117104675,117104675,164679150,164522900,142104675,142104675]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh14 : zipOK (cellOK 26912961 r14) cols g14 = true := by decide +kernel
private def r15 : List M := [5,11,22,24]
private def g15 : List Nat := [39600825,41942175,39585200,41926550,39600825,39600825,39600825,64678950,314804275,64663325,141910925,64678950,64678950,64678950,117098425,114757400,164757400,142098425,142098425,141942175,164757400,241926550,89663325,89585200,89678950,89678950,89600825,89678950,89678950,264663325,239585200,117098425,164757400,239585200,142098425,264663325]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh15 : zipOK (cellOK 26912961 r15) cols g15 = true := by decide +kernel
private def r16 : List M := [5,14,18,25]
private def g16 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,122573425,122573475,82249206,147573425,147573425,147417175,172573475,247401550,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,122573425,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh16 : zipOK (cellOK 26912961 r16) cols g16 = true := by decide +kernel
private def r17 : List M := [5,14,19,24]
private def g17 : List Nat := [39600825,45067175,39585200,45051550,39600825,39600825,39600825,64678950,64679150,64663325,145035925,64678950,64678950,64678950,120223425,264819775,164679150,145223425,145223425,145067175,164679150,245051550,89663325,89585200,89678950,89678950,89600825,89678950,89678950,264663325,239585200,120223425,164679150,239585200,145223425,264663325]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh17 : zipOK (cellOK 26912961 r17) cols g17 = true := by decide +kernel
private def r18 : List M := [6,9,18,28]
private def g18 : List Nat := [41167225,41167175,41151600,41151550,41167175,41167175,41167175,241370550,316370550,141292175,141135925,316292175,241135925,240212331,116323425,116323475,216386175,141323425,141323425,141167175,166323475,241151550,116292175,91151600,216370550,216370550,316370550,91167225,316292175,116323425,116323425,116323425,216386175,241386175,141323425,141323425]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh18 : zipOK (cellOK 26912961 r18) cols g18 = true := by decide +kernel
private def r19 : List M := [6,9,19,28]
private def g19 : List Nat := [41166600,41166550,41150975,41150925,41166550,41166550,41166550,241369925,316369925,141291550,141135300,316291550,241135300,240212331,116322800,116322850,216385550,141322800,141322800,141166550,166322850,241150925,116291550,91150975,216369925,216369925,316369925,91166600,316291550,116322800,116322800,116322800,216385550,241385550,141322800,141322800]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh19 : zipOK (cellOK 26912961 r19) cols g19 = true := by decide +kernel
private def r20 : List M := [6,9,20,26]
private def g20 : List Nat := [41167100,41167100,41151475,41151475,316354925,41089300,185467132,66245225,66245225,66229600,66229600,316292425,241058050,72713857,116323675,116089300,216386175,141323675,141323675,141089300,216073675,241073675,91229600,91229600,216370550,91245225,91245225,91167100,91167100,116323675,116323675,116323675,166245225,166245225,141167100,141167100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh20 : zipOK (cellOK 26912961 r20) cols g20 = true := by decide +kernel
private def r21 : List M := [6,9,21,26]
private def g21 : List Nat := [41167100,41167100,41151475,41151475,316354925,41089300,185467132,66245225,66245225,66229600,66229600,316292425,241058050,72716982,116323675,116089300,216386175,141323675,141323675,141089300,216073675,241073675,91229600,91229600,216370550,91245225,91245225,91167100,91167100,116323675,116323675,116323675,166245225,166245225,141167100,141167100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh21 : zipOK (cellOK 26912961 r21) cols g21 = true := by decide +kernel
private def r22 : List M := [6,10,17,28]
private def g22 : List Nat := [44295350,44295350,44279725,44279725,44217325,269482950,179214007,69373575,69217325,144420350,144420350,69373575,69373575,69373575,119451600,119451600,219514200,219514200,144451600,144451600,169451600,169451600,94279725,94279725,94373575,94373575,94217325,94295350,94295350,269357950,244201700,179214007,219201700,244201700,144295350,144295350]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh22 : zipOK (cellOK 26912961 r22) cols g22 = true := by decide +kernel
private def r23 : List M := [6,10,20,25]
private def g23 : List Nat := [47417100,47417100,47401475,47401475,0,0,0,72495225,72495225,72479600,72479600,66463857,66463857,66463857,122576600,122576600,166433867,145356988,147576600,147576600,172576600,172576600,97479600,97479600,91463857,97495225,97495225,97417100,97417100,120356988,120356988,120356988,172495225,172495225,147417100,147417100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh23 : zipOK (cellOK 26912961 r23) cols g23 = true := by decide +kernel
private def r24 : List M := [6,11,17,28]
private def g24 : List Nat := [44294725,44294725,44279100,44279100,44216700,269482325,179604632,69372950,69216700,144419725,144419725,69372950,69372950,69372950,119450975,119450975,219513575,219513575,144450975,144450975,169450975,169450975,94279100,94279100,94372950,94372950,94216700,94294725,94294725,269357325,244201075,179604632,219201075,244201075,144294725,144294725]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh24 : zipOK (cellOK 26912961 r24) cols g24 = true := by decide +kernel
private def r25 : List M := [6,11,21,24]
private def g25 : List Nat := [45850825,41942175,45835200,41926550,45850825,45850825,45850825,70928950,70779200,70913325,141910925,70928950,70928950,70928950,117098425,271076075,221076075,142098425,142098425,141942175,221076075,241926550,95913325,95835200,95928950,95928950,95850825,95928950,95928950,270913325,245835200,117098425,220763575,245835200,142098425,270913325]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh25 : zipOK (cellOK 26912961 r25) cols g25 = true := by decide +kernel
private def r26 : List M := [6,12,17,26]
private def g26 : List Nat := [44295200,44295225,44279575,44279600,44295200,44295200,44295200,69373325,69373350,69357700,69357725,69373325,69373325,69373325,244514200,269514200,219514200,219514200,219514200,269514200,219514200,244514200,94357700,94279575,94373325,94373325,94295200,94373325,94373325,269357700,244279575,240209306,169373350,244279575,144295225,269357700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh26 : zipOK (cellOK 26912961 r26) cols g26 = true := by decide +kernel
private def r27 : List M := [6,12,18,25]
private def g27 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,122573425,122573475,77556081,147573425,147573425,147417175,172573475,247401550,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,122573425,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh27 : zipOK (cellOK 26912961 r27) cols g27 = true := by decide +kernel
private def r28 : List M := [6,13,17,26]
private def g28 : List Nat := [44295200,44295225,44279575,44279600,44295200,44295200,44295200,69373325,69373350,69357700,69357725,69373325,69373325,69373325,244514200,269514200,219514200,219514200,219514200,269514200,219514200,244514200,94357700,94279575,94373325,94373325,94295200,94373325,94373325,269357700,244279575,240209306,169373350,244279575,144295225,269357700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh28 : zipOK (cellOK 26912961 r28) cols g28 = true := by decide +kernel
private def r29 : List M := [6,13,19,24]
private def g29 : List Nat := [42725825,45067175,42710200,45051550,42725825,42725825,42725825,67803950,69998575,67788325,145035925,67803950,67803950,67803950,120223425,270295450,220295450,145223425,145223425,145067175,220295450,245051550,92788325,92710200,92803950,92803950,92725825,92803950,92803950,267788325,242710200,120223425,219982950,242710200,145223425,267788325]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh29 : zipOK (cellOK 26912961 r29) cols g29 = true := by decide +kernel
private def r30 : List M := [7,9,18,28]
private def g30 : List Nat := [41167225,41167175,41151600,41151550,41167175,41167175,41167175,241370550,316370550,141292175,141135925,316292175,241135925,182340881,116323425,116323475,216386175,141323425,141323425,141167175,166323475,241151550,116292175,91151600,216370550,216370550,316370550,91167225,316292175,116323425,116323425,116323425,216386175,241386175,141323425,141323425]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh30 : zipOK (cellOK 26912961 r30) cols g30 = true := by decide +kernel
private def r31 : List M := [7,9,20,26]
private def g31 : List Nat := [41167100,41167100,41151475,41151475,316354925,41089300,47712606,66245225,66245225,66229600,66229600,316292425,241058050,185465881,116323675,116089300,216386175,141323675,141323675,141089300,216073675,241073675,91229600,91229600,216370550,91245225,91245225,91167100,91167100,116323675,116323675,116323675,166245225,166245225,141167100,141167100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh31 : zipOK (cellOK 26912961 r31) cols g31 = true := by decide +kernel
private def r32 : List M := [7,10,17,28]
private def g32 : List Nat := [44295350,44295350,44279725,44279725,44217325,269482950,179150256,69373575,69217325,144420350,144420350,69373575,69373575,69373575,119451600,119451600,219514200,219514200,144451600,144451600,169451600,169451600,94279725,94279725,94373575,94373575,94217325,94295350,94295350,269357950,244201700,179212756,219201700,244201700,144295350,144295350]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh32 : zipOK (cellOK 26912961 r32) cols g32 = true := by decide +kernel
private def r33 : List M := [7,10,20,25]
private def g33 : List Nat := [47417100,47417100,47401475,47401475,41462606,41462556,41462606,72495225,72495225,72479600,72479600,229034681,241462556,241534681,122576600,122576600,166433867,145356361,147576600,147576600,172576600,172576600,97479600,97479600,91462606,97495225,97495225,97417100,97417100,229034681,241534681,241534681,172495225,172495225,147417100,147417100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh33 : zipOK (cellOK 26912961 r33) cols g33 = true := by decide +kernel
private def r34 : List M := [7,12,17,26]
private def g34 : List Nat := [44295200,44295225,44279575,44279600,44295200,44295200,44295200,69373325,69373350,69357700,69357725,69373325,69373325,69373325,244514200,269514200,219514200,219514200,219514200,269514200,219514200,244514200,94357700,94279575,94373325,94373325,94295200,94373325,94373325,269357700,244279575,185462756,169373350,244279575,144295225,269357700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh34 : zipOK (cellOK 26912961 r34) cols g34 = true := by decide +kernel
private def r35 : List M := [7,12,18,25]
private def g35 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,122573425,122573475,77946706,147573425,147573425,147417175,172573475,247401550,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,122573425,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh35 : zipOK (cellOK 26912961 r35) cols g35 = true := by decide +kernel
private def r36 : List M := [9,14,18,20]
private def g36 : List Nat := [41167100,41167100,41151475,41151475,41167175,41167175,41167175,66245225,66245225,66229600,66229600,316292175,241135925,182342756,116323425,116323475,130740561,141323425,141323425,141167175,166323475,241151550,91229600,91229600,93027606,91245225,91245225,91167100,91167100,116323425,116323425,116323425,166245225,166245225,141167100,141167100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh36 : zipOK (cellOK 26912961 r36) cols g36 = true := by decide +kernel
private def r37 : List M := [9,14,18,21]
private def g37 : List Nat := [41167100,41167100,41151475,41151475,41167175,41167175,41167175,66245225,66245225,66229600,66229600,316292175,241135925,182342756,116323425,116323475,130740561,141323425,141323425,141167175,166323475,241151550,91229600,91229600,93027606,91245225,91245225,91167100,91167100,116323425,116323425,116323425,166245225,166245225,141167100,141167100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh37 : zipOK (cellOK 26912961 r37) cols g37 = true := by decide +kernel
private def r38 : List M := [9,14,19,20]
private def g38 : List Nat := [41166475,41166475,41150850,41150850,41166550,41166550,41166550,66244600,66244600,66228975,66228975,316291550,241135300,182733381,116322800,116322850,130740561,141322800,141322800,141166550,166322850,241150925,91228975,91228975,93027606,91244600,91244600,91166475,91166475,116322800,116322800,116322800,166244600,166244600,141166475,141166475]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh38 : zipOK (cellOK 26912961 r38) cols g38 = true := by decide +kernel
private def r39 : List M := [10,12,17,22]
private def g39 : List Nat := [44295200,44295225,44279575,44279600,44295200,44295200,44295200,69373325,69373350,69357700,69357725,69373325,69373325,69373325,119451600,119451600,83805456,79043381,144451600,144451600,169451600,169451600,94357700,94279575,94373325,94373325,94295200,94373325,94373325,269357700,244279575,179215256,169373350,244279575,144295225,269357700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh39 : zipOK (cellOK 26912961 r39) cols g39 = true := by decide +kernel
private def r40 : List M := [10,12,22,25]
private def g40 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,122576600,122576600,83811706,83811706,147576600,147576600,172576600,172576600,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,241537181,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh40 : zipOK (cellOK 26912961 r40) cols g40 = true := by decide +kernel
private def r41 : List M := [10,13,17,22]
private def g41 : List Nat := [44295200,44295225,44279575,44279600,44295200,44295200,44295200,69373325,69373350,69357700,69357725,69373325,69373325,69373325,119451600,119451600,83805456,79043381,144451600,144451600,169451600,169451600,94357700,94279575,94373325,94373325,94295200,94373325,94373325,269357700,244279575,179215256,169373350,244279575,144295225,269357700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh41 : zipOK (cellOK 26912961 r41) cols g41 = true := by decide +kernel
private def r42 : List M := [10,13,19,20]
private def g42 : List Nat := [42728975,42728975,42713350,42713350,319942275,270098525,41465106,67807100,67807100,67791475,67791475,70145400,70145400,70145400,120232850,120232850,170145400,220286025,145232850,145232850,170232850,170232850,92791475,92791475,220270400,92807100,92807100,92728975,92728975,270286025,119989150,117882400,167807100,167807100,142728975,142728975]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh42 : zipOK (cellOK 26912961 r42) cols g42 = true := by decide +kernel
private def r43 : List M := [10,13,22,25]
private def g43 : List Nat := [47420200,47420225,47404575,47404600,47420200,47420200,47420200,72498325,72498350,72482700,72482725,72498325,72498325,72498325,122576600,122576600,83811706,83811706,147576600,147576600,172576600,172576600,97482700,97404575,97498325,97498325,97420200,97498325,97498325,272482700,247404575,241537181,172498350,247404575,147420225,272482700]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh43 : zipOK (cellOK 26912961 r43) cols g43 = true := by decide +kernel
private def r44 : List M := [11,12,17,22]
private def g44 : List Nat := [44294575,44294600,44278950,44278975,44294575,44294575,44294575,69372700,69372725,69357075,69357100,69372700,69372700,69372700,119450975,119450975,83805456,79434006,144450975,144450975,169450975,169450975,94357075,94278950,94372700,94372700,94294575,94372700,94372700,269357075,244278950,179605881,169372725,244278950,144294600,269357075]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh44 : zipOK (cellOK 26912961 r44) cols g44 = true := by decide +kernel
private def r45 : List M := [11,12,18,21]
private def g45 : List Nat := [45857075,45857100,45841450,45841475,45857075,45857075,45857075,70935200,70935225,70919575,70919600,70935200,70935200,70935200,117104675,117104725,170929150,142104675,142104675,141948425,167104725,241932800,95919575,95841450,95935200,95935200,95857075,95935200,95935200,270919575,245841450,117104675,170935225,245841450,145857100,270919575]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh45 : zipOK (cellOK 26912961 r45) cols g45 = true := by decide +kernel
private def r46 : List M := [11,12,22,25]
private def g46 : List Nat := [47419575,47419600,47403950,47403975,47419575,47419575,47419575,72497700,72497725,72482075,72482100,72497700,72497700,72497700,122575975,122575975,83811706,83811706,147575975,147575975,172575975,172575975,97482075,97403950,97497700,97497700,97419575,97497700,97497700,272482075,247403950,241927806,172497725,247403950,147419600,272482075]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh46 : zipOK (cellOK 26912961 r46) cols g46 = true := by decide +kernel
private def r47 : List M := [11,13,22,24]
private def g47 : List Nat := [42725825,41942175,42710200,41926550,42725825,42725825,42725825,67803950,317145525,67788325,141910925,67803950,67803950,67803950,117098425,117098650,167098650,142098425,142098425,141942175,167098650,241926550,92788325,92710200,92803950,92803950,92725825,92803950,92803950,267788325,242710200,117098425,167098650,242710200,142098425,267788325]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh47 : zipOK (cellOK 26912961 r47) cols g47 = true := by decide +kernel
private def r48 : List M := [14,18,20,25]
private def g48 : List Nat := [47417100,47417100,47401475,47401475,47417175,47417175,47417175,72495225,72495225,72479600,72479600,322542175,247385925,244661556,122573425,122573475,130746811,147573425,147573425,147417175,172573475,247401550,97479600,97479600,93027606,97495225,97495225,97417100,97417100,122573425,122573425,122573425,172495225,172495225,147417100,147417100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh48 : zipOK (cellOK 26912961 r48) cols g48 = true := by decide +kernel
private def r49 : List M := [14,18,21,25]
private def g49 : List Nat := [47417100,47417100,47401475,47401475,47417175,47417175,47417175,72495225,72495225,72479600,72479600,322542175,247385925,244661556,122573425,122573475,130746811,147573425,147573425,147417175,172573475,247401550,97479600,97479600,93027606,97495225,97495225,97417100,97417100,122573425,122573425,122573425,172495225,172495225,147417100,147417100]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh49 : zipOK (cellOK 26912961 r49) cols g49 = true := by decide +kernel
private def r50 : List M := [14,19,20,25]
private def g50 : List Nat := [47416475,47416475,47400850,47400850,47416550,47416550,47416550,72494600,72494600,72478975,72478975,322541550,247385300,245052181,122572800,122572850,130746811,147572800,147572800,147416550,172572850,247400925,97478975,97478975,93027606,97494600,97494600,97416475,97416475,122572800,122572800,122572800,172494600,172494600,147416475,147416475]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh50 : zipOK (cellOK 26912961 r50) cols g50 = true := by decide +kernel
private def r51 : List M := [14,19,21,24]
private def g51 : List Nat := [45850825,45067175,45835200,45051550,45850825,45850825,45850825,70928950,70145400,70913325,145035925,70928950,70928950,70928950,120223425,270286025,170145400,145223425,145223425,145067175,170145400,245051550,95913325,95835200,95928950,95928950,95850825,95928950,95928950,270913325,245835200,120223425,170145400,245835200,145223425,270913325]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh51 : zipOK (cellOK 26912961 r51) cols g51 = true := by decide +kernel
private def r52 : List M := [14,22,27,29]
private def g52 : List Nat := [48982075,48982100,48966450,48966475,48982075,48982075,48982075,74060200,74060225,74044575,74044600,74060200,74060200,74060200,123354675,123357850,83811706,148354675,148354675,148198425,173357850,248182800,99044575,98966450,99060200,99060200,98982075,99060200,99060200,274044575,248966450,123354675,174060225,248966450,148982100,274044575]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem hh52 : zipOK (cellOK 26912961 r52) cols g52 = true := by decide +kernel

private def rows : List (List M) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52]
private def grid : List (List Nat) := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fr : allFour rows = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fc : allFour cols = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem srfirst : missing (clauses 26912961 false) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr1 : scan (clauses 26912961 false) rows 3 [1] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr5 : scan (clauses 26912961 false) rows 3 [5] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr9 : scan (clauses 26912961 false) rows 3 [9] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr13 : scan (clauses 26912961 false) rows 3 [13] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr17 : scan (clauses 26912961 false) rows 3 [17] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr21 : scan (clauses 26912961 false) rows 3 [21] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr25 : scan (clauses 26912961 false) rows 3 [25] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sr29 : scan (clauses 26912961 false) rows 3 [29] = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem sr : scan (clauses 26912961 false) rows 4 [] = true := by
  apply scan_first srfirst
  simp only [List.all_cons,List.all_nil,sr1,sr5,sr9,sr13,sr17,sr21,sr25,sr29,Bool.true_and]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem scfirst : missing (clauses 26912961 true) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc1 : scan (clauses 26912961 true) cols 3 [1] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc5 : scan (clauses 26912961 true) cols 3 [5] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc9 : scan (clauses 26912961 true) cols 3 [9] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc13 : scan (clauses 26912961 true) cols 3 [13] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc17 : scan (clauses 26912961 true) cols 3 [17] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc21 : scan (clauses 26912961 true) cols 3 [21] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc25 : scan (clauses 26912961 true) cols 3 [25] = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sc29 : scan (clauses 26912961 true) cols 3 [29] = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem sc : scan (clauses 26912961 true) cols 4 [] = true := by
  apply scan_first scfirst
  simp only [List.all_cons,List.all_nil,sc1,sc5,sc9,sc13,sc17,sc21,sc25,sc29,Bool.true_and]

set_option maxRecDepth 120000 in
private theorem ok : matrixOK 26912961 rows cols grid = true := by
  simp only [matrixOK,rows,grid,zipOK,hh0,hh1,hh2,hh3,hh4,hh5,hh6,hh7,hh8,hh9,hh10,hh11,hh12,hh13,hh14,hh15,hh16,hh17,hh18,hh19,hh20,hh21,hh22,hh23,hh24,hh25,hh26,hh27,hh28,hh29,hh30,hh31,hh32,hh33,hh34,hh35,hh36,hh37,hh38,hh39,hh40,hh41,hh42,hh43,hh44,hh45,hh46,hh47,hh48,hh49,hh50,hh51,hh52,Bool.true_and]

end PEqualNP.Outside.L_meta_61455_aux

open PEqualNP.Outside.L_meta_61455_aux

theorem PEqualNP.Outside.L_meta_61455 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 26912961 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,h⟩
  exact exclude 26912961 rows cols grid sr sc fr fc ok gs len h
