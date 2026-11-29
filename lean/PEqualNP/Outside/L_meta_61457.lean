import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61457_aux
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
[4,10,17,24],
[4,10,17,28],
[5,10,17,28],
[5,10,19,28],
[5,10,20,25],
[5,10,22,25],
[5,11,18,28],
[5,11,22,24],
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
[9,14,18,21],
[9,14,19,20],
[9,14,21,26],
[10,12,17,20],
[10,12,17,22],
[10,13,17,20],
[10,13,17,22],
[10,13,19,20],
[11,12,17,22],
[11,12,18,21],
[11,12,21,26],
[11,14,21,24],
[14,18,21,25],
[14,19,20,25],
[14,19,21,24],
[14,21,24,27],
[14,21,25,26],
[14,21,27,28]]

private def cols : List (List M) :=
[[3,9,14,20],
[3,10,13,20],
[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,14,20,25],
[3,14,21,24],
[5,10,19,28],
[5,10,22,25],
[5,11,18,28],
[5,11,22,24],
[5,11,22,28],
[5,14,18,25],
[5,14,19,24],
[6,9,19,28],
[6,9,21,26],
[6,11,17,28],
[6,11,21,24],
[6,11,21,28],
[6,13,17,26],
[6,13,19,24],
[7,9,10,20],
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
[11,12,18,21],
[11,12,21,22]]

private def grid : List (List Nat) :=
[[45841450,45841450,45857075,45857100,45841450,45841475,45857075,45857075,70935200,70935225,70919575,70919600,70919600,70935200,70935200,246076075,271076075,221076075,271076075,271076075,221076075,246076075,95841450,95919575,95841450,95935200,95857075,95935200,95935200,270919575,245841450,170935225,245841450,145857100,270919575,145857100],
[47403950,47403950,47419575,47419600,47403950,47403975,47419575,47419575,72497700,72497725,72482075,72482100,72482100,72497700,72497700,113974050,122575975,138974050,138817800,138974050,172575975,238802175,97403950,97482075,97403950,97497700,97419575,97497700,97497700,272482075,247403950,172497725,247403950,147419600,272482075,147419600],
[113927400,167760225,42728975,42728975,42713350,42713350,313927400,263849275,67807100,67807100,67791475,67791475,67791475,63896150,63896150,113739900,113974275,213724275,263880525,263724275,163974275,163896150,92791475,92791475,92791475,92807100,92807100,92728975,92728975,113974275,113974275,167807100,167807100,142728975,142728975,142728975],
[42710200,42710200,42725825,38817800,42710200,38802175,42725825,42725825,67803950,63896150,67788325,138786550,138942800,67803950,67803950,113974050,113974275,138974050,138817800,138974050,163974275,238802175,92710200,92788325,92710200,92803950,92725825,92803950,92803950,267788325,242710200,163974275,242710200,138974050,267788325,138974050],
[38802175,172447725,47416475,47416475,47400850,47400850,38817800,38817800,72494600,72494600,72478975,72478975,72478975,313942800,238786550,113974050,122575975,138974050,138817800,138974050,172575975,238802175,97478975,97478975,97478975,97494600,97494600,97416475,97416475,113974050,113974050,172494600,172494600,147416475,147416475,147416475],
[45835200,45835200,45850825,38817175,45835200,38801550,45850825,45850825,70928950,68037582,70913325,138785925,138942175,70928950,70928950,113973425,271076075,138973425,138817175,138973425,221076075,238801550,95835200,95913325,95835200,95928950,95850825,95928950,95928950,270913325,245835200,168275532,245835200,138973425,270913325,138973425],
[44280450,44280450,44296075,41552806,44280450,41474431,44296075,44296075,69374200,129052806,69358575,141474431,141474431,69374200,69374200,244514825,269514825,219514825,269514825,269514825,219514825,244514825,94280450,94358575,94280450,94374200,94296075,94374200,94374200,269358575,244280450,129209056,244280450,141709056,269358575,141474431],
[44280300,44280450,44295975,44295925,44280350,44280300,44295925,44295925,69374200,129059056,144420925,144264675,144420925,319420925,244264675,119452175,119452225,144452175,144295925,144452175,169452225,244280300,94280450,119420925,94280350,94374200,94296075,94295975,319420925,119452175,119452175,129215306,244280450,144452175,144452175,144452175],
[44279675,44279825,44295350,44295300,44279725,44279675,44295300,44295300,69373575,129059056,144420300,144264050,144420300,319420300,244264050,119451550,119451600,144451550,144295300,144451550,169451600,244279675,94279825,119420300,94279725,94373575,94295450,94295350,319420300,119451550,119451550,129215306,244279825,144451550,144451550,144451550],
[45060925,39585450,45076600,45076550,45060975,45060925,45076550,45076550,64679200,64679275,145201550,145045300,145201550,320201550,245045300,120232800,120232850,145232800,145076550,145232800,170232850,245060925,89585450,120201550,95060975,89679200,89601075,95076600,320201550,120232800,120232800,164757400,239585450,145232800,145232800,145232800],
[47404675,172448350,47417100,47417100,47401475,47401475,47420300,47420300,72495225,72495225,72479600,72479600,72479600,322545300,247389050,122576550,122576600,147576550,147420300,147576550,172576600,247404675,97479600,97479600,97479600,97495225,97495225,97417100,97417100,122576550,122576550,172495225,172495225,147417100,147417100,147417100],
[39586450,39586450,39602075,47420225,39586450,47404600,39602075,39602075,64680200,72498350,64664575,72482725,72482725,64680200,64680200,122576550,122576600,147576550,147420300,147576550,172576600,247404675,89586450,89664575,89586450,89680200,89602075,89680200,89680200,264664575,239586450,172498350,239586450,147420225,264664575,147420225],
[41932800,39586700,41948475,41948425,41932850,41932800,41948425,41948425,64680450,64680525,142073425,141917175,142073425,317073425,241917175,117104675,117104725,142104675,141948425,142104675,167104725,241932800,89586700,117073425,91932850,89680450,89602325,91948475,317073425,117104675,117104675,164758650,239586700,142104675,142104675,142104675],
[39586450,39586450,39602075,41942175,39586450,41926550,39602075,39602075,64680200,64680525,64664575,141910925,142067175,64680200,64680200,117098425,114758650,142098425,141942175,142098425,164758650,241926550,89586450,89664575,89586450,89680200,89602075,89680200,89680200,264664575,239586450,164758650,239586450,142098425,264664575,142098425],
[39586450,39586450,39602075,47420225,39586450,47404600,39602075,39602075,64680200,72498350,64664575,72482725,72482725,64680200,64680200,122573425,122573475,147573425,147417175,147573425,172573475,247401550,89586450,89664575,89586450,89680200,89602075,89680200,89680200,264664575,239586450,172498350,239586450,147420225,264664575,147420225],
[39585200,39585200,39600825,45067175,39585200,45051550,39600825,39600825,64678950,68037582,64663325,145035925,145192175,64678950,64678950,120223425,264819825,145223425,145067175,145223425,214819825,245051550,89585200,89663325,89585200,89678950,89600825,89678950,89678950,264663325,239585200,282795382,239585200,145223425,264663325,145223425],
[41150925,45061700,41166600,41166550,41150975,41150925,41166550,41166550,70155450,66244900,141291550,141135300,141291550,316291550,241135300,116322800,116322850,141322800,141166550,141322800,166322850,241150925,95061700,116291550,91150975,95155450,95077325,91166600,316291550,116322800,116322800,166323025,245061700,141322800,141322800,141322800],
[45842700,45842700,45858325,41167100,45842700,41151475,45858325,45858325,70936450,66245225,70920825,66229600,66229600,70936450,70936450,246077325,271077325,221077325,271077325,271077325,221077325,246077325,95842700,95920825,95842700,95936450,95858325,95936450,95936450,270920825,245842700,166245225,245842700,141167100,270920825,141167100],
[44280300,44280450,44295975,44295925,44280350,44280300,44295925,44295925,69374200,66636157,144420925,144264675,144420925,319420925,244264675,119452175,119452225,144452175,144295925,144452175,169452225,244280300,94280450,119420925,94280350,94374200,94296075,94295975,319420925,119452175,119452175,166714282,244280450,144452175,144452175,144452175],
[44280300,44280450,44295975,44295925,44280350,44280300,44295925,44295925,69374200,277709831,144420925,144264675,144420925,319420925,244264675,119452175,119452225,144452175,144295925,144452175,169452225,244280300,94280450,119420925,94280350,94374200,94296075,94295975,319420925,119452175,119452175,277553581,244280450,144452175,144452175,144452175],
[45836450,45836450,45852075,41942175,45836450,41926550,45852075,45852075,70930200,67026775,70914575,141910925,142067175,70930200,70930200,117098425,271077325,142098425,141942175,142098425,221077325,241926550,95836450,95914575,95836450,95930200,95852075,95930200,95930200,270914575,245836450,167104900,245836450,142098425,270914575,142098425],
[44280200,44280200,44295825,44295850,44280200,44280225,44295825,44295825,69373950,69373975,69358325,69358350,69358350,69373950,69373950,244514825,269514825,219514825,269514825,269514825,219514825,244514825,94280200,94358325,94280200,94373950,94295825,94373950,94373950,269358325,244280200,169373975,244280200,144295850,269358325,144295850],
[44280200,44280200,44295825,44295850,44280200,44280225,44295825,44295825,69373950,69373975,69358325,69358350,69358350,69373950,69373950,244514825,269514825,219514825,269514825,269514825,219514825,244514825,94280200,94358325,94280200,94373950,94295825,94373950,94373950,269358325,244280200,169373975,244280200,144295850,269358325,144295850],
[42710200,42710200,42725825,45067800,42710200,45052175,42725825,42725825,67803950,67807400,67788325,145036550,145192800,67803950,67803950,120224050,270296075,145224050,145067800,145224050,220296075,245052175,92710200,92788325,92710200,92803950,92725825,92803950,92803950,267788325,242710200,167885525,242710200,145224050,267788325,145224050],
[41151550,40367950,41167225,41167175,41151600,41151550,41167175,41167175,65461700,65461775,141292175,141135925,141292175,316292175,241135925,116323425,116323475,141323425,141167175,141323425,166323475,241151550,90367950,116292175,91151600,90461700,90383575,91167225,316292175,116323425,116323425,165539900,240367950,141323425,141323425,141323425],
[115493025,166198350,41167100,41167100,41151475,41151475,315493025,265414900,66245225,66245225,66229600,66229600,66229600,65461775,65461775,115305525,115539900,215289900,265446150,265289900,165539900,165461775,91229600,91229600,91229600,91245225,91245225,91167100,91167100,115539900,115539900,166245225,166245225,141167100,141167100,141167100],
[44279675,44279825,44295350,44295300,44279725,44279675,44295300,44295300,69373575,129056556,144420300,144264050,144420300,319420300,244264050,119451550,119451600,144451550,144295300,144451550,169451600,244279675,94279825,119420300,94279725,94373575,94295450,94295350,319420300,119451550,119451550,129212806,244279825,144451550,144451550,144451550],
[47404675,172448350,47417100,47417100,47401475,47401475,47420300,47420300,72495225,72495225,72479600,72479600,72479600,322545300,247389050,122576550,122576600,147576550,147420300,147576550,172576600,247404675,97479600,97479600,97479600,97495225,97495225,97417100,97417100,122576550,122576550,172495225,172495225,147417100,147417100,147417100],
[44279575,44279575,44295200,44295225,44279575,44279600,44295200,44295200,69373325,69373350,69357700,69357725,69357725,69373325,69373325,244514200,269514200,219514200,269514200,269514200,219514200,244514200,94279575,94357700,94279575,94373325,94295200,94373325,94373325,269357700,244279575,169373350,244279575,144295225,269357700,144295225],
[47404575,47404575,47420200,47420225,47404575,47404600,47420200,47420200,72498325,72498350,72482700,72482725,72482725,72498325,72498325,122573425,122573475,147573425,147417175,147573425,172573475,247401550,97404575,97482700,97404575,97498325,97420200,97498325,97498325,272482700,247404575,172498350,247404575,147420225,272482700,147420225],
[45842700,45842700,45858325,41167100,45842700,41151475,45858325,45858325,70936450,66245225,70920825,66229600,66229600,70936450,70936450,116323425,116323475,141323425,141167175,141323425,166323475,241151550,95842700,95920825,95842700,95936450,95858325,95936450,95936450,270920825,245842700,166245225,245842700,141167100,270920825,141167100],
[41150925,166197725,41166475,41166475,41150850,41150850,41166550,41166550,66244600,66244600,66228975,66228975,66228975,316291550,241135300,116322800,116322850,141322800,141166550,141322800,166322850,241150925,91228975,91228975,91228975,91244600,91244600,91166475,91166475,116322800,116322800,166244600,166244600,141166475,141166475,141166475],
[45842700,45842700,45858325,41167100,45842700,41151475,45858325,45858325,70936450,66245225,70920825,66229600,66229600,70936450,70936450,246077325,271077325,221077325,271077325,271077325,221077325,246077325,95842700,95920825,95842700,95936450,95858325,95936450,95936450,270920825,245842700,166245225,245842700,141167100,270920825,141167100],
[44280300,41458806,44295975,44295925,44280350,44280300,44295925,44295925,241458806,129059056,144420925,144264675,144420925,319420925,244264675,119452175,119452225,144452175,144295925,144452175,169452225,244280300,128996556,119420925,94280350,129152806,128996556,94295975,319420925,119452175,119452175,129215306,241458806,144452175,144452175,144452175],
[44280200,44280200,44295825,44295850,44280200,44280225,44295825,44295825,69373950,69373975,69358325,69358350,69358350,69373950,69373950,119452175,119452225,144452175,144295925,144452175,169452225,244280300,94280200,94358325,94280200,94373950,94295825,94373950,94373950,269358325,244280200,169373975,244280200,144295850,269358325,144295850],
[44280300,41465056,44295975,44295925,44280350,44280300,44295925,44295925,241465056,129059056,144420925,144264675,144420925,319420925,244264675,119452175,119452225,144452175,144295925,144452175,169452225,244280300,128996556,119420925,94280350,91465106,91465106,94295975,319420925,119452175,119452175,129215306,241465056,144452175,144452175,144452175],
[44280200,44280200,44295825,44295850,44280200,44280225,44295825,44295825,69373950,69373975,69358325,69358350,69358350,69373950,69373950,119452175,119452225,144452175,144295925,144452175,169452225,244280300,94280200,94358325,94280200,94373950,94295825,94373950,94373950,269358325,244280200,169373975,244280200,144295850,269358325,144295850],
[45061550,167760225,42728975,42728975,42713350,42713350,45077175,45077175,67807100,67807100,67791475,67791475,67791475,320202175,245045925,120233425,120233475,145233425,145077175,145233425,170233475,245061550,92791475,92791475,92791475,92807100,92807100,92728975,92728975,120233425,120233425,167807100,167807100,142728975,142728975,142728975],
[44280200,44280200,44295825,44295850,44280200,44280225,44295825,44295825,69373950,69373975,69358325,69358350,69358350,69373950,69373950,119452175,119452225,144452175,144295925,144452175,169452225,244280300,94280200,94358325,94280200,94373950,94295825,94373950,94373950,269358325,244280200,169373975,244280200,144295850,269358325,144295850],
[45842700,45842700,45858325,45858350,45842700,45842725,45858325,45858325,70936450,70936475,70920825,70920850,70920850,70936450,70936450,117104675,117104725,142104675,141948425,142104675,167104725,241932800,95842700,95920825,95842700,95936450,95858325,95936450,95936450,270920825,245842700,170936475,245842700,145858350,270920825,145858350],
[45842700,45842700,45858325,45858350,45842700,45842725,45858325,45858325,70936450,70936475,70920825,70920850,70920850,70936450,70936450,246077325,271077325,221077325,271077325,271077325,221077325,246077325,95842700,95920825,95842700,95936450,95858325,95936450,95936450,270920825,245842700,170936475,245842700,145858350,270920825,145858350],
[45836450,45836450,45852075,41942175,45836450,41926550,45852075,45852075,70930200,68037582,70914575,141910925,142067175,70930200,70930200,117098425,271077325,142098425,141942175,142098425,221077325,241926550,95836450,95914575,95836450,95930200,95852075,95930200,95930200,270914575,245836450,168272407,245836450,142098425,270914575,142098425],
[45836450,45836450,45852075,47417100,45836450,47401475,45852075,45852075,70930200,72495225,70914575,72479600,72479600,70930200,70930200,122573425,122573475,147573425,147417175,147573425,172573475,247401550,95836450,95914575,95836450,95930200,95852075,95930200,95930200,270914575,245836450,172495225,245836450,147417100,270914575,147417100],
[45052175,172447725,47416475,47416475,47400850,47400850,45067800,45067800,72494600,72494600,72478975,72478975,72478975,320192800,245036550,120224050,122572850,145224050,145067800,145224050,172572850,245052175,97478975,97478975,97478975,97494600,97494600,97416475,97416475,120224050,120224050,172494600,172494600,147416475,147416475,147416475],
[45835200,45835200,45850825,45067175,45835200,45051550,45850825,45850825,70928950,68037582,70913325,145035925,145192175,70928950,70928950,120223425,271069825,145223425,145067175,145223425,221069825,245051550,95835200,95913325,95835200,95928950,95850825,95928950,95928950,270913325,245835200,168275532,245835200,145223425,270913325,145223425],
[45836450,45836450,45852075,48192175,45836450,48176550,45852075,45852075,70930200,68037582,70914575,148160925,148317175,70930200,70930200,123348425,271077325,148348425,148192175,148348425,221077325,248176550,95836450,95914575,95836450,95930200,95852075,95930200,95930200,270914575,245836450,168275532,245836450,148348425,270914575,148348425],
[45836450,45836450,45852075,47417100,45836450,47401475,45852075,45852075,70930200,72495225,70914575,72479600,72479600,70930200,70930200,246077325,271077325,221077325,271077325,271077325,221077325,246077325,95836450,95914575,95836450,95930200,95852075,95930200,95930200,270914575,245836450,172495225,245836450,147417100,270914575,147417100],
[48185925,45842950,48201600,48201550,48185975,48185925,48201550,48201550,70936700,68197407,148326550,148170300,148326550,323326550,248170300,123357800,123357850,148357800,148201550,148357800,173357850,248185925,95842950,123326550,98185975,95936700,95858575,98201600,323326550,123357800,123357800,168275532,245842950,148357800,148357800,148357800]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fr : allFour rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fc : allFour cols = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sr : scan (clauses 31140033 false) rows 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sc : scan (clauses 31140033 true) cols 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem ok : gridOK 31140033 rows cols grid = true := by decide +kernel

end PEqualNP.Outside.L_meta_61457_aux

open PEqualNP.Outside.L_meta_61457_aux

theorem PEqualNP.Outside.L_meta_61457 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31140033 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,h⟩
  exact exclude 31140033 rows cols grid sr sc fr fc ok gs len h
