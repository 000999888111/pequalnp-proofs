import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61265_aux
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
private def targD : Nat := 0x4863be2431df000000090c77c4863be0000001218ef890c77c4863be2431df00000000000004863be2431df1218ef80000000000000000001218ef800000000000000000000000000000004863be

private def tabCode (b : Bool) (m : M) := code (if b then 32+m.val else m.val)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem dsmall : targD < 2^625 := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem domain_ok : ∀ p q : PtI, targD.testBit (25*p.val+q.val) = true → pt p.val ∈ decode 28810305 ∧ pt q.val ∉ decode 28810305 := by
  change ∀ p q : PtI, _ → (Nat.testBit 28810305 (5*(pt p.val).1.val+(pt p.val).2.val) = true) ∧ ¬(Nat.testBit 28810305 (5*(pt q.val).1.val+(pt q.val).2.val) = true)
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
private def rS : List (List M) := [[12,17,26],[12,18,25],[12,21,26],[12,22,25],[13,20,26],[13,22,24],[14,20,25],[14,21,24]]
private def rSS : List (List (List M)) := [rS]
private def r0 : List (List M) := [[0,12,17,26],[0,12,18,25],[0,12,21,26],[0,12,22,25],[0,13,20,26],[0,13,22,24],[0,14,20,25],[0,14,21,24],[1,10,12,16],[1,12,16,26],[1,12,17,26],[1,12,18,24],[1,12,18,25],[1,12,20,26],[1,12,21,26],[1,12,22,24],[1,12,22,25],[1,13,20,26],[1,13,22,24],[1,14,20,24],[1,14,20,25],[1,14,21,24],[2,9,12,16],[2,12,16,25]]
private def r1 : List (List M) := [[2,12,17,24],[2,12,17,26],[2,12,18,25],[2,12,20,25],[2,12,21,24],[2,12,21,26],[2,12,22,25],[2,13,20,24],[2,13,20,26],[2,13,22,24],[2,14,20,25],[2,14,21,24],[3,12,17,26],[3,12,18,25],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[4,8,17,18],[4,8,17,22],[4,8,17,26],[4,8,17,30]]
private def r2 : List (List M) := [[4,8,18,21],[4,8,18,25],[4,8,18,29],[4,8,21,26],[4,8,22,25],[4,9,10,16],[4,9,14,16],[4,9,16,26],[4,9,16,30],[4,9,17,26],[4,9,17,30],[4,9,18,24],[4,9,18,28],[4,9,20,26],[4,9,21,26],[4,9,22,24],[4,10,13,16],[4,10,16,25],[4,10,16,29],[4,10,17,24],[4,10,17,28],[4,10,18,25],[4,10,18,29],[4,10,20,25]]
private def r3 : List (List M) := [[4,10,21,24],[4,10,22,25],[4,12,17,26],[4,12,18,25],[4,12,21,26],[4,12,22,25],[4,13,16,26],[4,13,17,26],[4,13,18,24],[4,13,20,26],[4,13,21,26],[4,13,22,24],[4,14,16,25],[4,14,17,24],[4,14,18,25],[4,14,20,25],[4,14,21,24],[4,14,22,25],[5,6,8,16],[5,8,14,16],[5,8,16,22],[5,8,16,30],[5,8,17,22],[5,8,17,30]]
private def r4 : List (List M) := [[5,8,18,20],[5,8,18,28],[5,8,20,26],[5,8,22,24],[5,8,22,25],[5,9,14,16],[5,9,16,30],[5,9,17,30],[5,9,18,28],[5,9,20,26],[5,9,22,24],[5,10,12,16],[5,10,16,28],[5,10,17,28],[5,10,18,28],[5,10,19,28],[5,10,20,24],[5,10,20,25],[5,10,22,24],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,12,16,26],[5,12,17,26]]
private def r5 : List (List M) := [[5,12,18,24],[5,12,18,25],[5,12,20,26],[5,12,21,26],[5,12,22,24],[5,12,22,25],[5,13,20,26],[5,13,22,24],[5,14,16,24],[5,14,16,25],[5,14,17,24],[5,14,18,24],[5,14,18,25],[5,14,19,24],[5,14,20,24],[5,14,20,25],[5,14,21,24],[5,14,22,24],[5,14,22,25],[5,14,23,24],[5,15,22,24],[6,8,13,16],[6,8,16,21],[6,8,16,29]]
private def r6 : List (List M) := [[6,8,17,20],[6,8,17,28],[6,8,18,21],[6,8,18,29],[6,8,20,25],[6,8,21,24],[6,8,21,26],[6,9,12,16],[6,9,16,28],[6,9,17,28],[6,9,18,28],[6,9,19,28],[6,9,20,24],[6,9,20,26],[6,9,21,24],[6,9,21,26],[6,10,13,16],[6,10,16,29],[6,10,17,28],[6,10,18,29],[6,10,20,25],[6,10,21,24],[6,11,17,28],[6,11,21,24]]
private def r7 : List (List M) := [[6,12,16,25],[6,12,17,24],[6,12,17,26],[6,12,18,25],[6,12,20,25],[6,12,21,24],[6,12,21,26],[6,12,22,25],[6,13,16,24],[6,13,16,26],[6,13,17,24],[6,13,17,26],[6,13,18,24],[6,13,19,24],[6,13,20,24],[6,13,20,26],[6,13,21,24],[6,13,21,26],[6,13,22,24],[6,13,23,24],[6,14,20,25],[6,14,21,24],[6,15,21,24],[7,9,18,28]]
private def r8 : List (List M) := [[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,12,22,25],[7,13,20,26],[7,13,22,24],[7,14,20,25],[7,14,21,24],[8,12,17,18],[8,12,17,22],[8,12,17,26],[8,12,17,30],[8,12,18,21],[8,12,18,25],[8,12,18,29],[8,12,21,26],[8,12,22,25],[8,13,14,16],[8,13,16,22],[8,13,16,30],[8,13,17,22]]
private def r9 : List (List M) := [[8,13,17,30],[8,13,18,20],[8,13,18,28],[8,13,20,26],[8,13,22,24],[8,13,22,25],[8,14,16,21],[8,14,16,29],[8,14,17,20],[8,14,17,28],[8,14,18,21],[8,14,18,29],[8,14,20,25],[8,14,21,24],[8,14,21,26],[9,10,12,16],[9,12,14,16],[9,12,16,18],[9,12,16,22],[9,12,16,26],[9,12,16,30],[9,12,17,18],[9,12,17,22],[9,12,17,26]]
private def r10 : List (List M) := [[9,12,17,30],[9,12,18,20],[9,12,18,21],[9,12,18,24],[9,12,18,25],[9,12,18,28],[9,12,18,29],[9,12,20,26],[9,12,21,26],[9,12,22,24],[9,12,22,25],[9,13,14,16],[9,13,16,30],[9,13,17,30],[9,13,18,28],[9,13,20,26],[9,13,22,24],[9,14,16,20],[9,14,16,21],[9,14,16,28],[9,14,16,29],[9,14,17,20],[9,14,17,28],[9,14,18,20]]
private def r11 : List (List M) := [[9,14,18,21],[9,14,18,28],[9,14,18,29],[9,14,19,20],[9,14,19,28],[9,14,20,24],[9,14,20,25],[9,14,20,26],[9,14,20,27],[9,14,21,24],[9,14,21,26],[9,15,18,28],[9,15,20,26],[10,12,13,16],[10,12,16,17],[10,12,16,21],[10,12,16,25],[10,12,16,29],[10,12,17,18],[10,12,17,20],[10,12,17,22],[10,12,17,24],[10,12,17,26],[10,12,17,28]]
private def r12 : List (List M) := [[10,12,17,30],[10,12,18,21],[10,12,18,25],[10,12,18,29],[10,12,20,25],[10,12,21,24],[10,12,21,26],[10,12,22,25],[10,13,14,16],[10,13,16,20],[10,13,16,22],[10,13,16,28],[10,13,16,30],[10,13,17,20],[10,13,17,22],[10,13,17,28],[10,13,17,30],[10,13,18,20],[10,13,18,28],[10,13,19,20],[10,13,19,28],[10,13,20,24],[10,13,20,25],[10,13,20,26]]
private def r13 : List (List M) := [[10,13,20,27],[10,13,22,24],[10,13,22,25],[10,14,16,29],[10,14,17,28],[10,14,18,29],[10,14,20,25],[10,14,21,24],[10,15,17,28],[10,15,20,25],[11,12,17,18],[11,12,17,22],[11,12,17,26],[11,12,17,30],[11,12,18,21],[11,12,18,25],[11,12,18,29],[11,12,21,26],[11,12,22,25],[11,13,14,16],[11,13,16,30],[11,13,17,30],[11,13,18,28],[11,13,20,26]]
private def r14 : List (List M) := [[11,13,22,24],[11,14,16,29],[11,14,17,28],[11,14,18,29],[11,14,20,25],[11,14,21,24],[12,13,16,26],[12,13,17,26],[12,13,18,24],[12,13,18,25],[12,13,20,26],[12,13,21,26],[12,13,22,24],[12,13,22,25],[12,14,16,25],[12,14,17,24],[12,14,17,26],[12,14,18,25],[12,14,20,25],[12,14,21,24],[12,14,21,26],[12,14,22,25],[12,15,17,26],[12,15,18,25]]
private def r15 : List (List M) := [[12,15,21,26],[12,15,22,25],[12,16,17,26],[12,16,18,25],[12,16,21,26],[12,16,22,25],[12,16,25,26],[12,16,25,30],[12,16,26,29],[12,17,18,24],[12,17,18,25],[12,17,18,26],[12,17,18,27],[12,17,19,26],[12,17,20,26],[12,17,21,26],[12,17,22,24],[12,17,22,25],[12,17,22,26],[12,17,22,27],[12,17,23,26],[12,17,24,26],[12,17,24,30],[12,17,25,26]]
private def r16 : List (List M) := [[12,17,25,30],[12,17,26,27],[12,17,26,28],[12,17,26,29],[12,17,26,30],[12,17,26,31],[12,17,27,30],[12,18,19,25],[12,18,20,25],[12,18,21,24],[12,18,21,25],[12,18,21,26],[12,18,21,27],[12,18,22,25],[12,18,23,25],[12,18,24,25],[12,18,24,29],[12,18,25,26],[12,18,25,27],[12,18,25,28],[12,18,25,29],[12,18,25,30],[12,18,25,31],[12,18,26,29]]
private def r17 : List (List M) := [[12,18,27,29],[12,19,21,26],[12,19,22,25],[12,19,25,26],[12,19,25,30],[12,19,26,29],[12,20,21,26],[12,20,22,25],[12,20,25,26],[12,20,25,30],[12,20,26,29],[12,21,22,24],[12,21,22,25],[12,21,22,26],[12,21,22,27],[12,21,23,26],[12,21,24,26],[12,21,24,30],[12,21,25,26],[12,21,25,30],[12,21,26,27],[12,21,26,28],[12,21,26,29],[12,21,26,30]]
private def r18 : List (List M) := [[12,21,26,31],[12,21,27,30],[12,22,23,25],[12,22,24,25],[12,22,24,29],[12,22,25,26],[12,22,25,27],[12,22,25,28],[12,22,25,29],[12,22,25,30],[12,22,25,31],[12,22,26,29],[12,22,27,29],[12,23,25,26],[12,23,25,30],[12,23,26,29],[13,14,16,24],[13,14,16,25],[13,14,16,26],[13,14,16,27],[13,14,17,24],[13,14,17,26],[13,14,18,24],[13,14,18,25]]
private def r19 : List (List M) := [[13,14,19,24],[13,14,20,24],[13,14,20,25],[13,14,20,26],[13,14,20,27],[13,14,21,24],[13,14,21,26],[13,14,22,24],[13,14,22,25],[13,14,23,24],[13,15,20,26],[13,15,22,24],[13,16,20,26],[13,16,22,24],[13,16,22,26],[13,16,24,30],[13,16,25,30],[13,16,26,28],[13,16,26,30],[13,16,27,30],[13,17,20,26],[13,17,22,24],[13,17,22,26],[13,17,24,30]]
private def r20 : List (List M) := [[13,17,25,30],[13,17,26,28],[13,17,26,30],[13,17,27,30],[13,18,20,24],[13,18,20,26],[13,18,22,24],[13,18,24,28],[13,18,24,30],[13,18,25,28],[13,18,25,30],[13,18,26,28],[13,18,27,28],[13,19,20,26],[13,19,22,24],[13,19,24,30],[13,19,25,30],[13,19,26,28],[13,20,21,26],[13,20,22,24],[13,20,22,26],[13,20,23,26],[13,20,24,26],[13,20,24,30]]
private def r21 : List (List M) := [[13,20,25,26],[13,20,25,30],[13,20,26,27],[13,20,26,28],[13,20,26,29],[13,20,26,30],[13,20,26,31],[13,20,27,30],[13,21,22,24],[13,21,22,26],[13,21,24,30],[13,21,25,30],[13,21,26,28],[13,21,26,30],[13,21,27,30],[13,22,23,24],[13,22,24,25],[13,22,24,26],[13,22,24,27],[13,22,24,28],[13,22,24,29],[13,22,24,30],[13,22,24,31],[13,22,25,26]]
private def r22 : List (List M) := [[13,22,25,28],[13,22,25,30],[13,22,26,28],[13,22,26,29],[13,22,27,28],[13,23,24,30],[13,23,25,30],[13,23,26,28],[14,15,20,25],[14,15,21,24],[14,16,20,25],[14,16,21,24],[14,16,21,25],[14,16,24,29],[14,16,25,28],[14,16,25,29],[14,16,26,29],[14,16,27,29],[14,17,20,24],[14,17,20,25],[14,17,21,24],[14,17,24,28],[14,17,24,29],[14,17,25,28]]
private def r23 : List (List M) := [[14,17,26,28],[14,17,26,29],[14,17,27,28],[14,18,20,25],[14,18,21,24],[14,18,21,25],[14,18,24,29],[14,18,25,28],[14,18,25,29],[14,18,26,29],[14,18,27,29],[14,19,20,25],[14,19,21,24],[14,19,24,29],[14,19,25,28],[14,19,26,29],[14,20,21,24],[14,20,21,25],[14,20,22,25],[14,20,23,25],[14,20,24,25],[14,20,24,29],[14,20,25,26],[14,20,25,27]]
private def r24 : List (List M) := [[14,20,25,28],[14,20,25,29],[14,20,25,30],[14,20,25,31],[14,20,26,29],[14,20,27,29],[14,21,22,24],[14,21,22,25],[14,21,23,24],[14,21,24,25],[14,21,24,26],[14,21,24,27],[14,21,24,28],[14,21,24,29],[14,21,24,30],[14,21,24,31],[14,21,25,26],[14,21,25,28],[14,21,25,30],[14,21,26,28],[14,21,26,29],[14,21,27,28],[14,22,24,29],[14,22,25,28]]
private def r25 : List (List M) := [[14,22,25,29],[14,22,26,29],[14,22,27,29],[14,23,24,29],[14,23,25,28],[14,23,26,29],[15,17,26,28],[15,18,25,28],[15,20,25,26],[15,20,25,30],[15,20,26,29],[15,21,22,24],[15,21,24,30],[15,21,25,30],[15,21,26,28],[15,22,24,29],[15,22,25,28],[15,22,26,29]]
private def rB : List (List (List M)) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25]
private def rA : List (List M) := rS ++ rB.flatten
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rmin : scan (clauses 28810305 false) [] 2 [] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rnodup : rA.all (fun a => decide a.Nodup) = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rfour : rB.flatten.all (fun a => decide (a.length=4)) = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rfirst : missing (clauses 28810305 false) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan1 : exactScan (clauses 28810305 false) (rA.map maskKey) 3 [1] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan5 : exactScan (clauses 28810305 false) (rA.map maskKey) 3 [5] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan9 : exactScan (clauses 28810305 false) (rA.map maskKey) 3 [9] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan13 : exactScan (clauses 28810305 false) (rA.map maskKey) 3 [13] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan17 : exactScan (clauses 28810305 false) (rA.map maskKey) 3 [17] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan21 : exactScan (clauses 28810305 false) (rA.map maskKey) 3 [21] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan25 : exactScan (clauses 28810305 false) (rA.map maskKey) 3 [25] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan29 : exactScan (clauses 28810305 false) (rA.map maskKey) 3 [29] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem rscan : exactScan (clauses 28810305 false) (rA.map maskKey) 4 [] = true := by
  apply exact_first rfirst
  simp only [List.all_cons,List.all_nil,rscan1,rscan5,rscan9,rscan13,rscan17,rscan21,rscan25,rscan29,Bool.true_and]
private def cS : List (List M) := [[5,10,19],[5,11,18],[6,9,19],[6,11,17],[7,9,18],[7,9,26],[7,10,17],[7,10,25]]
private def cSS : List (List (List M)) := [cS]
private def c0 : List (List M) := [[0,5,10,19],[0,5,11,18],[0,6,9,19],[0,6,11,17],[0,7,9,18],[0,7,9,26],[0,7,10,17],[0,7,10,25],[1,4,10,18],[1,4,10,19],[1,4,11,18],[1,5,10,18],[1,5,10,19],[1,5,11,18],[1,6,8,18],[1,6,8,19],[1,6,8,26],[1,6,8,27],[1,6,9,18],[1,6,9,19],[1,6,9,26],[1,6,9,27],[1,6,10,16],[1,6,10,17]]
private def c1 : List (List M) := [[1,6,10,18],[1,6,10,19],[1,6,10,24],[1,6,10,25],[1,6,10,26],[1,6,10,27],[1,6,11,16],[1,6,11,17],[1,6,11,18],[1,6,11,19],[1,6,11,24],[1,6,11,25],[1,6,11,26],[1,6,11,27],[1,6,12,26],[1,6,12,27],[1,6,13,26],[1,6,13,27],[1,6,14,26],[1,6,14,27],[1,6,15,26],[1,6,15,27],[1,7,8,18],[1,7,8,26]]
private def c2 : List (List M) := [[1,7,9,18],[1,7,9,26],[1,7,10,16],[1,7,10,17],[1,7,10,18],[1,7,10,19],[1,7,10,24],[1,7,10,25],[1,7,10,26],[1,7,10,27],[1,7,11,18],[1,7,11,26],[1,7,12,26],[1,7,13,26],[1,7,14,26],[1,7,14,27],[1,7,15,26],[1,14,22,26],[1,14,22,27],[1,14,23,26],[1,14,23,27],[1,15,22,26],[1,15,22,27],[1,15,23,26]]
private def c3 : List (List M) := [[2,4,9,17],[2,4,9,19],[2,4,11,17],[2,5,8,17],[2,5,8,19],[2,5,8,25],[2,5,8,27],[2,5,9,16],[2,5,9,17],[2,5,9,18],[2,5,9,19],[2,5,9,24],[2,5,9,25],[2,5,9,26],[2,5,9,27],[2,5,10,17],[2,5,10,19],[2,5,10,25],[2,5,10,27],[2,5,11,16],[2,5,11,17],[2,5,11,18],[2,5,11,19],[2,5,11,24]]
private def c4 : List (List M) := [[2,5,11,25],[2,5,11,26],[2,5,11,27],[2,5,12,25],[2,5,12,27],[2,5,13,25],[2,5,13,27],[2,5,14,25],[2,5,14,27],[2,5,15,25],[2,5,15,27],[2,6,9,17],[2,6,9,19],[2,6,11,17],[2,7,8,17],[2,7,8,25],[2,7,9,16],[2,7,9,17],[2,7,9,18],[2,7,9,19],[2,7,9,24],[2,7,9,25],[2,7,9,26],[2,7,9,27]]
private def c5 : List (List M) := [[2,7,10,17],[2,7,10,25],[2,7,11,17],[2,7,11,25],[2,7,12,25],[2,7,13,25],[2,7,13,27],[2,7,14,25],[2,7,15,25],[2,13,21,25],[2,13,21,27],[2,13,23,25],[2,13,23,27],[2,15,21,25],[2,15,21,27],[2,15,23,25],[3,4,9,18],[3,4,9,26],[3,4,10,17],[3,4,10,25],[3,4,13,26],[3,4,14,25],[3,5,8,18],[3,5,8,26]]
private def c6 : List (List M) := [[3,5,9,18],[3,5,9,26],[3,5,10,16],[3,5,10,17],[3,5,10,18],[3,5,10,19],[3,5,10,24],[3,5,10,25],[3,5,10,26],[3,5,10,27],[3,5,11,18],[3,5,11,26],[3,5,12,26],[3,5,13,26],[3,5,14,24],[3,5,14,25],[3,5,14,26],[3,5,14,27],[3,5,15,26],[3,6,8,17],[3,6,8,25],[3,6,9,16],[3,6,9,17],[3,6,9,18]]
private def c7 : List (List M) := [[3,6,9,19],[3,6,9,24],[3,6,9,25],[3,6,9,26],[3,6,9,27],[3,6,10,17],[3,6,10,25],[3,6,11,17],[3,6,11,25],[3,6,12,25],[3,6,13,24],[3,6,13,25],[3,6,13,26],[3,6,13,27],[3,6,14,25],[3,6,15,25],[3,7,9,18],[3,7,9,26],[3,7,10,17],[3,7,10,25],[3,7,13,26],[3,7,14,25],[3,12,21,26],[3,12,22,25]]
private def c8 : List (List M) := [[3,13,20,26],[3,13,21,26],[3,13,22,24],[3,13,22,25],[3,13,22,26],[3,13,22,27],[3,13,23,26],[3,14,20,25],[3,14,21,24],[3,14,21,25],[3,14,21,26],[3,14,21,27],[3,14,22,25],[3,14,23,25],[3,15,21,26],[3,15,22,25],[4,5,10,19],[4,5,11,18],[4,6,9,19],[4,6,11,17],[4,7,9,18],[4,7,9,26],[4,7,10,17],[4,7,10,25]]
private def c9 : List (List M) := [[4,9,10,19],[4,9,14,19],[4,10,13,19],[4,11,17,18],[4,11,17,22],[4,11,18,21],[5,6,8,19],[5,6,8,27],[5,6,9,18],[5,6,9,19],[5,6,9,26],[5,6,9,27],[5,6,10,17],[5,6,10,19],[5,6,10,25],[5,6,10,27],[5,6,11,16],[5,6,11,17],[5,6,11,18],[5,6,11,19],[5,6,11,24],[5,6,11,25],[5,6,11,26],[5,6,11,27]]
private def c10 : List (List M) := [[5,6,12,27],[5,6,13,27],[5,6,14,27],[5,6,15,27],[5,7,9,18],[5,7,9,26],[5,7,10,17],[5,7,10,19],[5,7,10,25],[5,7,10,27],[5,7,11,18],[5,7,11,26],[5,7,14,27],[5,8,10,19],[5,8,11,18],[5,8,14,19],[5,9,10,18],[5,9,10,19],[5,9,11,18],[5,9,14,18],[5,9,14,19],[5,9,15,18],[5,10,11,18],[5,10,11,19]]
private def c11 : List (List M) := [[5,10,12,19],[5,10,13,19],[5,10,14,19],[5,10,15,19],[5,10,16,19],[5,10,17,18],[5,10,17,19],[5,10,17,22],[5,10,17,23],[5,10,18,19],[5,10,18,25],[5,10,18,27],[5,10,19,20],[5,10,19,21],[5,10,19,22],[5,10,19,23],[5,10,19,24],[5,10,19,25],[5,10,19,26],[5,10,19,27],[5,10,19,28],[5,10,19,29],[5,10,19,30],[5,10,19,31]]
private def c12 : List (List M) := [[5,10,22,25],[5,10,22,27],[5,10,23,25],[5,10,23,27],[5,11,12,18],[5,11,13,18],[5,11,14,18],[5,11,14,19],[5,11,15,18],[5,11,16,18],[5,11,16,22],[5,11,17,18],[5,11,17,22],[5,11,18,19],[5,11,18,20],[5,11,18,21],[5,11,18,22],[5,11,18,23],[5,11,18,24],[5,11,18,25],[5,11,18,26],[5,11,18,27],[5,11,18,28],[5,11,18,29]]
private def c13 : List (List M) := [[5,11,18,30],[5,11,18,31],[5,11,19,22],[5,11,19,26],[5,11,19,30],[5,11,22,24],[5,11,22,25],[5,11,22,26],[5,11,22,27],[5,11,23,26],[5,14,18,25],[5,14,18,27],[5,14,19,24],[5,14,19,25],[5,14,19,26],[5,14,19,27],[5,14,22,27],[5,14,23,27],[5,15,18,25],[5,15,18,27],[5,15,19,26],[5,15,22,27],[6,7,9,18],[6,7,9,19]]
private def c14 : List (List M) := [[6,7,9,26],[6,7,9,27],[6,7,10,17],[6,7,10,25],[6,7,11,17],[6,7,11,25],[6,7,13,27],[6,8,9,19],[6,8,11,17],[6,8,13,19],[6,9,10,17],[6,9,10,19],[6,9,11,17],[6,9,11,19],[6,9,12,19],[6,9,13,19],[6,9,14,19],[6,9,15,19],[6,9,16,19],[6,9,17,18],[6,9,17,19],[6,9,17,26],[6,9,17,27],[6,9,18,19]]
private def c15 : List (List M) := [[6,9,18,21],[6,9,18,23],[6,9,19,20],[6,9,19,21],[6,9,19,22],[6,9,19,23],[6,9,19,24],[6,9,19,25],[6,9,19,26],[6,9,19,27],[6,9,19,28],[6,9,19,29],[6,9,19,30],[6,9,19,31],[6,9,21,26],[6,9,21,27],[6,9,23,26],[6,9,23,27],[6,10,11,17],[6,10,13,17],[6,10,13,19],[6,10,15,17],[6,11,12,17],[6,11,13,17]]
private def c16 : List (List M) := [[6,11,13,19],[6,11,14,17],[6,11,15,17],[6,11,16,17],[6,11,16,21],[6,11,17,18],[6,11,17,19],[6,11,17,20],[6,11,17,21],[6,11,17,22],[6,11,17,23],[6,11,17,24],[6,11,17,25],[6,11,17,26],[6,11,17,27],[6,11,17,28],[6,11,17,29],[6,11,17,30],[6,11,17,31],[6,11,18,21],[6,11,19,21],[6,11,19,25],[6,11,19,29],[6,11,21,24]]
private def c17 : List (List M) := [[6,11,21,25],[6,11,21,26],[6,11,21,27],[6,11,23,25],[6,13,17,26],[6,13,17,27],[6,13,19,24],[6,13,19,25],[6,13,19,26],[6,13,19,27],[6,13,21,27],[6,13,23,27],[6,15,17,26],[6,15,17,27],[6,15,19,25],[6,15,21,27],[7,8,9,18],[7,8,9,26],[7,8,10,17],[7,8,10,25],[7,8,17,18],[7,8,17,26],[7,8,18,25],[7,8,25,26]]
private def c18 : List (List M) := [[7,9,10,16],[7,9,10,17],[7,9,10,18],[7,9,10,19],[7,9,10,24],[7,9,10,25],[7,9,10,26],[7,9,10,27],[7,9,11,18],[7,9,11,26],[7,9,12,18],[7,9,12,26],[7,9,13,18],[7,9,13,26],[7,9,14,18],[7,9,14,19],[7,9,14,26],[7,9,14,27],[7,9,15,18],[7,9,15,26],[7,9,16,18],[7,9,16,26],[7,9,17,18],[7,9,17,26]]
private def c19 : List (List M) := [[7,9,18,19],[7,9,18,20],[7,9,18,21],[7,9,18,22],[7,9,18,23],[7,9,18,24],[7,9,18,25],[7,9,18,26],[7,9,18,27],[7,9,18,28],[7,9,18,29],[7,9,18,30],[7,9,18,31],[7,9,19,22],[7,9,19,26],[7,9,19,30],[7,9,20,26],[7,9,21,26],[7,9,22,26],[7,9,22,27],[7,9,23,26],[7,9,24,26],[7,9,25,26],[7,9,26,27]]
private def c20 : List (List M) := [[7,9,26,28],[7,9,26,29],[7,9,26,30],[7,9,26,31],[7,9,27,30],[7,10,11,17],[7,10,11,25],[7,10,12,17],[7,10,12,25],[7,10,13,17],[7,10,13,19],[7,10,13,25],[7,10,13,27],[7,10,14,17],[7,10,14,25],[7,10,15,17],[7,10,15,25],[7,10,16,17],[7,10,16,25],[7,10,17,18],[7,10,17,19],[7,10,17,20],[7,10,17,21],[7,10,17,22]]
private def c21 : List (List M) := [[7,10,17,23],[7,10,17,24],[7,10,17,25],[7,10,17,26],[7,10,17,27],[7,10,17,28],[7,10,17,29],[7,10,17,30],[7,10,17,31],[7,10,18,25],[7,10,19,21],[7,10,19,25],[7,10,19,29],[7,10,20,25],[7,10,21,25],[7,10,21,27],[7,10,22,25],[7,10,23,25],[7,10,24,25],[7,10,25,26],[7,10,25,27],[7,10,25,28],[7,10,25,29],[7,10,25,30]]
private def c22 : List (List M) := [[7,10,25,31],[7,10,27,29],[7,11,13,18],[7,11,13,26],[7,11,14,17],[7,11,14,25],[7,11,17,18],[7,11,17,22],[7,11,17,26],[7,11,17,30],[7,11,18,21],[7,11,18,25],[7,11,18,29],[7,11,21,26],[7,11,22,25],[7,11,25,26],[7,11,25,30],[7,11,26,29],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,14,27],[7,13,17,26],[7,13,18,25]]
private def c23 : List (List M) := [[7,13,18,27],[7,13,19,26],[7,13,22,27],[7,13,25,26],[7,13,26,27],[7,13,27,30],[7,14,17,26],[7,14,17,27],[7,14,18,25],[7,14,19,25],[7,14,21,27],[7,14,25,26],[7,14,25,27],[7,14,27,29],[7,15,17,26],[7,15,18,25],[7,15,25,26],[9,14,18,21],[9,14,18,23],[9,14,19,20],[9,14,19,21],[9,14,19,22],[9,14,19,23],[9,14,23,26]]
private def c24 : List (List M) := [[9,14,23,27],[9,15,18,21],[9,15,18,23],[9,15,19,22],[9,15,23,26],[10,13,17,22],[10,13,17,23],[10,13,19,20],[10,13,19,21],[10,13,19,22],[10,13,19,23],[10,13,23,25],[10,13,23,27],[10,15,17,22],[10,15,17,23],[10,15,19,21],[10,15,23,25],[11,12,17,22],[11,12,18,21],[11,13,17,22],[11,13,18,21],[11,13,18,23],[11,13,19,22],[11,13,23,26]]
private def c25 : List (List M) := [[11,14,17,22],[11,14,17,23],[11,14,18,21],[11,14,19,21],[11,14,23,25],[11,15,17,22],[11,15,18,21],[13,14,23,27],[15,17,22,26],[15,17,22,27],[15,17,23,26],[15,18,21,25],[15,18,21,27],[15,18,23,25],[15,19,21,26],[15,19,22,25],[15,21,22,27],[15,23,25,26]]
private def cB : List (List (List M)) := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25]
private def cA : List (List M) := cS ++ cB.flatten
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cmin : scan (clauses 28810305 true) [] 2 [] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cnodup : cA.all (fun a => decide a.Nodup) = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cfour : cB.flatten.all (fun a => decide (a.length=4)) = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cfirst : missing (clauses 28810305 true) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan1 : exactScan (clauses 28810305 true) (cA.map maskKey) 3 [1] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan5 : exactScan (clauses 28810305 true) (cA.map maskKey) 3 [5] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan9 : exactScan (clauses 28810305 true) (cA.map maskKey) 3 [9] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan13 : exactScan (clauses 28810305 true) (cA.map maskKey) 3 [13] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan17 : exactScan (clauses 28810305 true) (cA.map maskKey) 3 [17] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan21 : exactScan (clauses 28810305 true) (cA.map maskKey) 3 [21] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan25 : exactScan (clauses 28810305 true) (cA.map maskKey) 3 [25] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan29 : exactScan (clauses 28810305 true) (cA.map maskKey) 3 [29] = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem cscan : exactScan (clauses 28810305 true) (cA.map maskKey) 4 [] = true := by
  apply exact_first cfirst
  simp only [List.all_cons,List.all_nil,cscan1,cscan5,cscan9,cscan13,cscan17,cscan21,cscan25,cscan29,Bool.true_and]
private def ssv0_0 : List Nat := [0,0,0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv0_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) cS ssv0_0 = true := by decide +kernel
private def ssg0 : List (List Nat) := [ssv0_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg0ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) b codes) cSS ssg0 = true := by
  simp only [cSS,ssg0,zipOK,ssv0_0ok,Bool.true_and]
private def ssv1_0 : List Nat := [0,0,0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv1_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) cS ssv1_0 = true := by decide +kernel
private def ssg1 : List (List Nat) := [ssv1_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg1ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) b codes) cSS ssg1 = true := by
  simp only [cSS,ssg1,zipOK,ssv1_0ok,Bool.true_and]
private def ssv2_0 : List Nat := [0,0,0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv2_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) cS ssv2_0 = true := by decide +kernel
private def ssg2 : List (List Nat) := [ssv2_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg2ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) b codes) cSS ssg2 = true := by
  simp only [cSS,ssg2,zipOK,ssv2_0ok,Bool.true_and]
private def ssv3_0 : List Nat := [0,0,0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv3_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) cS ssv3_0 = true := by decide +kernel
private def ssg3 : List (List Nat) := [ssv3_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg3ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) b codes) cSS ssg3 = true := by
  simp only [cSS,ssg3,zipOK,ssv3_0ok,Bool.true_and]
private def ssv4_0 : List Nat := [0,0,0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv4_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) cS ssv4_0 = true := by decide +kernel
private def ssg4 : List (List Nat) := [ssv4_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg4ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) b codes) cSS ssg4 = true := by
  simp only [cSS,ssg4,zipOK,ssv4_0ok,Bool.true_and]
private def ssv5_0 : List Nat := [0,0,0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv5_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) cS ssv5_0 = true := by decide +kernel
private def ssg5 : List (List Nat) := [ssv5_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg5ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) b codes) cSS ssg5 = true := by
  simp only [cSS,ssg5,zipOK,ssv5_0ok,Bool.true_and]
private def ssv6_0 : List Nat := [0,0,0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv6_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) cS ssv6_0 = true := by decide +kernel
private def ssg6 : List (List Nat) := [ssv6_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg6ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) b codes) cSS ssg6 = true := by
  simp only [cSS,ssg6,zipOK,ssv6_0ok,Bool.true_and]
private def ssv7_0 : List Nat := [0,0,0,0,0,0,0,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssv7_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) cS ssv7_0 = true := by decide +kernel
private def ssg7 : List (List Nat) := [ssv7_0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssg7ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) b codes) cSS ssg7 = true := by
  simp only [cSS,ssg7,zipOK,ssv7_0ok,Bool.true_and]
private def ssg : List (List (List Nat)) := [ssg0,ssg1,ssg2,ssg3,ssg4,ssg5,ssg6,ssg7]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem ssgrid : zipOK (fun a g => zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) a) b codes) cSS g) rS ssg = true := by
  simp only [rS,ssg,zipOK,ssg0ok,ssg1ok,ssg2ok,ssg3ok,ssg4ok,ssg5ok,ssg6ok,ssg7ok,Bool.true_and]
private def slv0_0 : List Nat := [244263325,144263350,119451100,144451100,94278975,94278950,94294575,94294575,19216725,19216725,235290956,235290956,247790956,235290956,19216725,19216725,19216725,19216725,85384706,85384706,85384706,85384706,19216725,19216725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c0 slv0_0 = true := by decide +kernel
private def slv0_1 : List Nat := [19216725,19216725,19216725,19216725,19216725,19216725,85369081,85369081,17241285,85322206,85369081,85369081,85369081,85369081,19216725,19216725,85384706,85384706,19216725,19216725,85369081,85369081,97884706,97884706]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c1 slv0_1 = true := by decide +kernel
private def slv0_2 : List Nat := [97884706,97884706,97869081,97869081,129994943,129838268,97869081,97869081,97869081,97869081,142494943,97869081,97884706,97884706,97869081,97869081,97869081,19216725,19216725,19216725,19216725,285369081,285369081,297869081]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c2 slv0_2 = true := by decide +kernel
private def slv0_3 : List Nat := [119451100,119451100,144451100,69372975,69372975,69372975,69372975,69357350,35306581,69357350,29837636,69357350,69357350,69357350,69357350,69372975,69372975,69372975,69372975,69357350,35290956,69357350,69326100,69357350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c3 slv0_3 = true := by decide +kernel
private def slv0_4 : List Nat := [69357350,69357350,69357350,69216725,69216725,35306581,35306581,69216725,69216725,35290956,35290956,119451100,119451100,144451100,94372975,94372975,94357350,117494943,94357350,119404225,94357350,94357350,94357350,94357350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c4 slv0_4 = true := by decide +kernel
private def slv0_5 : List Nat := [94372975,94372975,142494943,94357350,94216725,0,169404225,94216725,322700048,169451100,169451100,169451100,169451100,194451100,194451100,194451100,44278975,44278950,44294575,44294575,44278950,44294575,44263350,44263325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c5 slv0_5 = true := by decide +kernel
private def slv0_6 : List Nat := [117494943,47806581,44263325,47790956,69326100,69326100,44263325,47790956,44263325,69326100,69326100,69326100,44263325,44263325,44263325,47790956,44263325,47790956,44263325,44216725,44216725,119404225,85322206,119404225]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c6 slv0_6 = true := by decide +kernel
private def slv0_7 : List Nat := [119404225,119404225,47700081,119404225,119404225,44216725,44216725,85322206,85322206,44216725,169404225,47700081,169404225,169404225,44216725,47700081,119404225,119404225,129838268,129838268,169404225,179838268,44294575,44294600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c7 slv0_7 = true := by decide +kernel
private def slv0_8 : List Nat := [44278950,44263325,44278975,44278975,44278975,44278975,44263350,44294575,44294575,44294575,44294575,44294575,44216725,44216725,44263325,47700081,244263325,144263350,119451100,144451100,94278975,94278950,94294575,94294575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c8 slv0_8 = true := by decide +kernel
private def slv0_9 : List Nat := [244278950,244278950,244278950,144294600,144294600,144294600,69216725,69216725,119419850,79837636,119419850,85306581,69216725,69216725,69216725,69216725,144419850,85290956,144419850,142494943,144419850,85290956,144419850,85290956]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c9 slv0_9 = true := by decide +kernel
private def slv0_10 : List Nat := [69216725,85306581,69216725,85290956,119419850,119419850,97790956,129838268,97790956,97790956,144419850,144419850,97790956,244263325,144263350,244263325,69357350,247790956,69357350,235290956,247790956,235290956,69357350,69326100]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c10 slv0_10 = true := by decide +kernel
private def slv0_11 : List Nat := [244263325,244263325,244263325,244263325,244263325,69372975,69372975,69372975,69372975,69372975,69372975,69372975,244263325,244263325,69372975,69372975,244263325,69372975,244263325,69372975,244263325,244263325,244263325,244263325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c11 slv0_11 = true := by decide +kernel
private def slv0_12 : List Nat := [69372975,69372975,69372975,69372975,144263350,144263350,235290956,247790956,235290956,144263350,144263350,235290956,285290956,69326100,144263350,144263350,144263350,144263350,144263350,69357350,144263350,69357350,144263350,144263350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c12 slv0_12 = true := by decide +kernel
private def slv0_13 : List Nat := [144263350,144263350,69326100,69326100,69326100,144263350,69357350,144263350,69357350,144263350,69216725,69216725,244263325,69216725,244263325,69216725,69216725,69216725,235290956,235290956,244263325,285290956,119419850,119404225]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c13 slv0_13 = true := by decide +kernel
private def slv0_14 : List Nat := [119419850,119404225,94216725,94216725,142338318,142338318,169404225,119216725,144216725,169216725,119216725,119216725,85369081,85322206,119216725,247700081,119216725,247700081,119451100,119451100,119451100,119451100,119451100,119451100]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c14 slv0_14 = true := by decide +kernel
private def slv0_15 : List Nat := [119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,119451100,144216725,169216725,169216725,194216725,144216725,85369081]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c15 slv0_15 = true := by decide +kernel
private def slv0_16 : List Nat := [85322206,144216725,85369081,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100,144451100]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c16 slv0_16 = true := by decide +kernel
private def slv0_17 : List Nat := [144451100,144451100,144451100,144451100,169451100,169451100,169451100,169451100,169451100,169451100,169451100,169451100,194451100,194451100,194451100,194451100,94278975,94278950,94294575,94294575,94294600,94294575,94294600,94294575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c17 slv0_17 = true := by decide +kernel
private def slv0_18 : List Nat := [94278950,97869081,94357350,0,94278950,94278950,94278950,94278950,94357350,94278950,94278975,94278950,94278975,94278950,122700048,122700048,94278950,94278950,122700048,94278950,94278975,94278950,97884706,97884706]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c18 slv0_18 = true := by decide +kernel
private def slv0_19 : List Nat := [119404225,94278975,119419850,94278975,119419850,94278975,94278975,94278975,94278975,94278975,94278975,94278975,94278975,119404225,119404225,119404225,94278950,119419850,94278975,94278975,119419850,94278950,94278950,94278950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c19 slv0_19 = true := by decide +kernel
private def slv0_20 : List Nat := [94278950,94278950,94278950,94278950,94278950,97869081,94278950,94294575,94294575,97869081,131763273,94278950,94278950,94294575,94294575,97869081,94278950,94294575,94294575,94372975,94372975,94294575,94294575,94372975]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c20 slv0_20 = true := by decide +kernel
private def slv0_21 : List Nat := [94372975,94294575,94294575,94294575,94294575,94294575,94294575,94294575,94294575,94372975,94372975,94372975,94372975,94294575,94294575,94294575,94372975,94372975,94294575,94294575,94294575,94294575,94294575,94294575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c21 slv0_21 = true := by decide +kernel
private def slv0_22 : List Nat := [94294575,94294575,231764524,94278950,97869081,94278950,142494943,142338318,97869081,97869081,144419850,94357350,94357350,144419850,94357350,94278950,94278950,94278950,94294575,94294600,94294575,94278950,97884706,94278975]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c22 slv0_22 = true := by decide +kernel
private def slv0_23 : List Nat := [94278975,169404225,94278975,94278950,94278950,94278950,94294575,94294575,94216725,94216725,94294575,94294575,94294575,94294575,97869081,322700048,94278950,119216725,119216725,244278950,119216725,119216725,119216725,294278950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c23 slv0_23 = true := by decide +kernel
private def slv0_24 : List Nat := [294278950,235290956,122700048,247700081,294278950,169372975,169372975,244278950,244263325,169372975,169372975,294278950,294278950,194372975,194372975,244263325,294278950,144294600,144294600,285369081,144263350,144263350,169326100,294278950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c24 slv0_24 = true := by decide +kernel
private def slv0_25 : List Nat := [144216725,144216725,144216725,144216725,294278950,285369081,235290956,294278950,194294600,194294600,194294600,194294600,194294600,194294600,244263325,194294600,194294600,294278950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv0_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) c25 slv0_25 = true := by decide +kernel
private def slg0 : List (List Nat) := [slv0_0,slv0_1,slv0_2,slv0_3,slv0_4,slv0_5,slv0_6,slv0_7,slv0_8,slv0_9,slv0_10,slv0_11,slv0_12,slv0_13,slv0_14,slv0_15,slv0_16,slv0_17,slv0_18,slv0_19,slv0_20,slv0_21,slv0_22,slv0_23,slv0_24,slv0_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg0ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,17,26]) b codes) cB slg0 = true := by
  simp only [cB,slg0,zipOK,slv0_0ok,slv0_1ok,slv0_2ok,slv0_3ok,slv0_4ok,slv0_5ok,slv0_6ok,slv0_7ok,slv0_8ok,slv0_9ok,slv0_10ok,slv0_11ok,slv0_12ok,slv0_13ok,slv0_14ok,slv0_15ok,slv0_16ok,slv0_17ok,slv0_18ok,slv0_19ok,slv0_20ok,slv0_21ok,slv0_22ok,slv0_23ok,slv0_24ok,slv0_25ok,Bool.true_and]
private def slv1_0 : List Nat := [247388325,147388350,247322825,222322825,97403975,97403950,97419575,97419575,22338450,132341106,22322825,132341106,132341106,144841106,22338450,82262981,22338450,22338450,22322825,82262981,22322825,22322825,22338450,82247356]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c0 slv1_0 = true := by decide +kernel
private def slv1_1 : List Nat := [22338450,17260035,22338450,22338450,22338450,22338450,22322825,82247356,22322825,82200481,22322825,22322825,22322825,22322825,22338450,22338450,22322825,22322825,22338450,22338450,22322825,22322825,94762981,94762981]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c1 slv1_1 = true := by decide +kernel
private def slv1_2 : List Nat := [94762981,94762981,94747356,94747356,129994318,132278606,94747356,94747356,94747356,94747356,142494318,94747356,94684856,94684856,0,182278606,334888273,22338450,22338450,182341106,182341106,22322825,22322825,194841106]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c2 slv1_2 = true := by decide +kernel
private def slv1_3 : List Nat := [222322825,247322825,222322825,72494700,72494700,72494700,72494700,72479075,32184856,72479075,32184856,72479075,72479075,72479075,72479075,72494700,72494700,72494700,72494700,72479075,29818886,72479075,72447825,72479075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c3 slv1_3 = true := by decide +kernel
private def slv1_4 : List Nat := [72479075,72479075,72479075,72494700,72494700,72479075,72479075,72494700,72494700,72479075,72479075,222322825,247322825,222322825,97494700,97494700,97479075,117494318,97479075,117259418,97479075,97479075,97479075,97479075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c4 slv1_4 = true := by decide +kernel
private def slv1_5 : List Nat := [97494700,97494700,142494318,97479075,97494700,97479075,97479075,97494700,97479075,272479075,272479075,297479075,297479075,272479075,272479075,297479075,47403975,47403950,47419575,47419575,47403950,47419575,47388350,47388325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c5 slv1_5 = true := by decide +kernel
private def slv1_6 : List Nat := [44684856,44684856,47388325,132278606,72447825,72447825,47388325,132278606,47388325,72447825,72447825,72447825,47388325,47388325,47388325,182278606,47388325,72447825,47388325,44575106,47338450,47322825,82200481,47322825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c6 slv1_6 = true := by decide +kernel
private def slv1_7 : List Nat := [82200481,47322825,47322825,47322825,47322825,129994318,47338450,82200481,47322825,47338450,47322825,47322825,47322825,47322825,47338450,47322825,117259418,117259418,132278606,132278606,167259418,182278606,47419575,47419600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c7 slv1_7 = true := by decide +kernel
private def slv1_8 : List Nat := [47403950,47388325,47403975,47403975,47403975,47403975,47388350,47419575,47419575,47419575,47419575,47419575,47338450,44575106,47388325,47322825,247388325,147388350,247322825,222322825,97403975,97403950,97419575,97419575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c8 slv1_8 = true := by decide +kernel
private def slv1_9 : List Nat := [247403950,247403950,247403950,147419600,147419600,147419600,82184856,72338450,72322825,82184856,72322825,72322825,132309856,67260035,72338450,72338450,72322825,144809856,72322825,142494318,72322825,72322825,72322825,72322825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c9 slv1_9 = true := by decide +kernel
private def slv1_10 : List Nat := [72338450,72322825,72338450,72322825,94684856,94684856,132309856,132278606,132309856,132278606,142259443,142259443,182278606,247388325,147388350,247388325,72479075,132184856,72479075,72479075,182184856,72479075,72479075,72447825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c10 slv1_10 = true := by decide +kernel
private def slv1_11 : List Nat := [247388325,247388325,247388325,247388325,247388325,72494700,72494700,132341106,132341106,72494700,72494700,72494700,247388325,247388325,132341106,132341106,247388325,72494700,247388325,72494700,247388325,247388325,247388325,247388325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c11 slv1_11 = true := by decide +kernel
private def slv1_12 : List Nat := [72338450,72338450,132341106,132341106,147388350,147388350,72479075,72447825,72479075,147388350,147388350,144841106,144841106,72447825,147388350,147388350,147388350,147388350,147388350,72479075,147388350,72479075,147388350,147388350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c12 slv1_12 = true := by decide +kernel
private def slv1_13 : List Nat := [147388350,147388350,144841106,72447825,72447825,147388350,72322825,147388350,72322825,147388350,72494700,72494700,247388325,72494700,247388325,72494700,72338450,182341106,72479075,72479075,247388325,72322825,97322825,117259418]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c13 slv1_13 = true := by decide +kernel
private def slv1_14 : List Nat := [97322825,97322825,132309856,97338450,144809856,97322825,97322825,247322825,222322825,247322825,222322825,247322825,222322825,247322825,247322825,247322825,247322825,247322825,247322825,222322825,82262981,222322825,222322825,247322825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c14 slv1_14 = true := by decide +kernel
private def slv1_15 : List Nat := [272322825,297322825,247322825,82262981,247322825,82262981,247322825,247322825,247322825,247322825,247322825,247322825,247322825,247322825,272322825,272322825,297322825,297322825,222322825,222322825,247322825,222322825,222322825,222322825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c15 slv1_15 = true := by decide +kernel
private def slv1_16 : List Nat := [247322825,222322825,222322825,222322825,272322825,222322825,82200481,222322825,144575106,222322825,144575106,222322825,222322825,222322825,222322825,222322825,222322825,222322825,222322825,272322825,82200481,247322825,247322825,272322825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c16 slv1_16 = true := by decide +kernel
private def slv1_17 : List Nat := [272322825,272322825,272322825,297322825,222322825,222322825,247322825,247322825,247322825,247322825,272322825,297322825,222322825,222322825,247322825,272322825,97403975,97403950,97419575,97419575,97419600,97419575,97419600,97419575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c17 slv1_17 = true := by decide +kernel
private def slv1_18 : List Nat := [97403950,94747356,97479075,0,97403950,97403950,97403950,97403950,97479075,97403950,97403975,97403950,97403975,97403950,97479075,119575048,97403950,97403950,97479075,97403950,97403975,97403950,94762981,94762981]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c18 slv1_18 = true := by decide +kernel
private def slv1_19 : List Nat := [94762981,97403975,94762981,97403975,94762981,97403975,97403975,97403975,97403975,97403975,97403975,97403975,97403975,94762981,94762981,94762981,97403950,94762981,97403975,97403975,94762981,97403950,97403950,97403950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c19 slv1_19 = true := by decide +kernel
private def slv1_20 : List Nat := [97403950,97403950,97403950,97403950,97403950,94747356,97403950,97419575,97419575,134888273,134888273,97403950,97403950,97419575,97419575,134888273,97403950,97419575,97419575,97494700,97494700,97419575,97419575,132309856]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c20 slv1_20 = true := by decide +kernel
private def slv1_21 : List Nat := [132309856,97419575,97419575,97419575,97419575,97419575,97419575,97419575,97419575,97494700,132278606,97494700,97494700,97419575,97419575,97419575,97338450,132309856,97419575,97419575,97419575,97419575,97419575,97419575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c21 slv1_21 = true := by decide +kernel
private def slv1_22 : List Nat := [97419575,97419575,97479075,97403950,219576924,97403950,142494318,144809856,94747356,94747356,142259443,97479075,97479075,94747356,97322825,97403950,97403950,97403950,97419575,97419600,97419575,97403950,94684856,97403975]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c22 slv1_22 = true := by decide +kernel
private def slv1_23 : List Nat := [97403975,94684856,97403975,97403950,97403950,97403950,97419575,97419575,97494700,97494700,97419575,97419575,97419575,97419575,334888273,97479075,97403950,272479075,297479075,247403950,182262981,247322825,182262981,297403950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c23 slv1_23 = true := by decide +kernel
private def slv1_24 : List Nat := [297403950,272479075,297479075,247322825,297403950,222322825,132184856,247403950,247388325,247322825,132184856,297403950,297403950,222322825,134888273,247388325,297403950,147419600,147419600,222322825,147388350,147388350,247322825,297403950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c24 slv1_24 = true := by decide +kernel
private def slv1_25 : List Nat := [222322825,144575106,272479075,272447825,297403950,222322825,272479075,297403950,197419600,197419600,197419600,197419600,197419600,197419600,247388325,197419600,197419600,297403950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv1_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) c25 slv1_25 = true := by decide +kernel
private def slg1 : List (List Nat) := [slv1_0,slv1_1,slv1_2,slv1_3,slv1_4,slv1_5,slv1_6,slv1_7,slv1_8,slv1_9,slv1_10,slv1_11,slv1_12,slv1_13,slv1_14,slv1_15,slv1_16,slv1_17,slv1_18,slv1_19,slv1_20,slv1_21,slv1_22,slv1_23,slv1_24,slv1_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg1ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,18,25]) b codes) cB slg1 = true := by
  simp only [cB,slg1,zipOK,slv1_0ok,slv1_1ok,slv1_2ok,slv1_3ok,slv1_4ok,slv1_5ok,slv1_6ok,slv1_7ok,slv1_8ok,slv1_9ok,slv1_10ok,slv1_11ok,slv1_12ok,slv1_13ok,slv1_14ok,slv1_15ok,slv1_16ok,slv1_17ok,slv1_18ok,slv1_19ok,slv1_20ok,slv1_21ok,slv1_22ok,slv1_23ok,slv1_24ok,slv1_25ok,Bool.true_and]
private def slv2_0 : List Nat := [245825825,145825850,121013600,146013600,95841475,95841450,95857075,95857075,20779225,20779225,235294081,235294081,247794081,235294081,20779225,20779225,20779225,20779225,85387831,85387831,85387831,85387831,20779225,20779225]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c0 slv2_0 = true := by decide +kernel
private def slv2_1 : List Nat := [20779225,20779225,20779225,20779225,20779225,20779225,85372206,85372206,142494943,85325331,85372206,85372206,85372206,85372206,20779225,20779225,85387831,85387831,20779225,20779225,85372206,85372206,97887831,97887831]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c1 slv2_1 = true := by decide +kernel
private def slv2_2 : List Nat := [97887831,97887831,97872206,97872206,129994943,129838268,97872206,97872206,97872206,97872206,142494943,97872206,97887831,97887831,97872206,97872206,97872206,20779225,20779225,20779225,20779225,285372206,285372206,297872206]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c2 slv2_2 = true := by decide +kernel
private def slv2_3 : List Nat := [121013600,121013600,146013600,70935475,70935475,70935475,70935475,70919850,35309706,70919850,35309731,70919850,70919850,70919850,70919850,70935475,70935475,70935475,70935475,70919850,35294081,70919850,70888600,70919850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c3 slv2_3 = true := by decide +kernel
private def slv2_4 : List Nat := [70919850,70919850,70919850,70779225,70779225,35309706,35309706,70779225,70779225,35294081,35294081,121013600,121013600,146013600,95935475,95935475,95919850,117494943,95919850,120966725,95919850,95919850,95919850,95919850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c4 slv2_4 = true := by decide +kernel
private def slv2_5 : List Nat := [95935475,95935475,142494943,95919850,95779225,0,170966725,95779225,322701298,171013600,171013600,171013600,171013600,196013600,196013600,196013600,45841475,45841450,45857075,45857075,45841450,45857075,45825850,45825825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c5 slv2_5 = true := by decide +kernel
private def slv2_6 : List Nat := [47809731,47809706,45825825,47794081,70888600,70888600,45825825,47794081,45825825,70888600,70888600,70888600,45825825,45825825,45825825,47794081,45825825,47794081,45825825,45779225,45779225,120966725,85325331,120966725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c6 slv2_6 = true := by decide +kernel
private def slv2_7 : List Nat := [120966725,120966725,47700081,120966725,120966725,45779225,45779225,85325331,85325331,45779225,170966725,47700081,170966725,170966725,45779225,47700081,120966725,120966725,129838268,129838268,170966725,179838268,45857075,45857100]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c7 slv2_7 = true := by decide +kernel
private def slv2_8 : List Nat := [45841450,45825825,45841475,45841475,45841475,45841475,45825850,45857075,45857075,45857075,45857075,45857075,45779225,45779225,45825825,47700081,245825825,145825850,121013600,146013600,95841475,95841450,95857075,95857075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c8 slv2_8 = true := by decide +kernel
private def slv2_9 : List Nat := [245841450,245841450,245841450,145857100,145857100,145857100,70779225,70779225,120982350,85309731,120982350,85309706,70779225,70779225,70779225,70779225,145982350,85294081,145982350,142494943,145982350,85294081,145982350,85294081]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c9 slv2_9 = true := by decide +kernel
private def slv2_10 : List Nat := [70779225,85309706,70779225,85294081,120982350,120982350,97794081,129838268,97794081,97794081,145982350,145982350,97794081,245825825,145825850,245825825,70919850,247794081,70919850,235294081,247794081,235294081,70919850,70888600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c10 slv2_10 = true := by decide +kernel
private def slv2_11 : List Nat := [245825825,245825825,245825825,245825825,245825825,70935475,70935475,70935475,70935475,70935475,70935475,70935475,245825825,245825825,70935475,70935475,245825825,70935475,245825825,70935475,245825825,245825825,245825825,245825825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c11 slv2_11 = true := by decide +kernel
private def slv2_12 : List Nat := [70935475,70935475,70935475,70935475,145825850,145825850,235294081,247794081,235294081,145825850,145825850,235294081,285294081,70888600,145825850,145825850,145825850,145825850,145825850,70919850,145825850,70919850,145825850,145825850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c12 slv2_12 = true := by decide +kernel
private def slv2_13 : List Nat := [145825850,145825850,70888600,70888600,70888600,145825850,70919850,145825850,70919850,145825850,70779225,70779225,245825825,70779225,245825825,70779225,70779225,70779225,235294081,235294081,245825825,285294081,120982350,120966725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c13 slv2_13 = true := by decide +kernel
private def slv2_14 : List Nat := [120982350,120966725,95779225,95779225,142338318,142338318,170966725,120779225,145779225,170779225,120779225,120779225,85372206,85325331,120779225,247700081,120779225,247700081,121013600,121013600,121013600,121013600,121013600,121013600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c14 slv2_14 = true := by decide +kernel
private def slv2_15 : List Nat := [121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,121013600,145779225,170779225,170779225,195779225,145779225,85372206]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c15 slv2_15 = true := by decide +kernel
private def slv2_16 : List Nat := [85325331,145779225,85372206,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600,146013600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c16 slv2_16 = true := by decide +kernel
private def slv2_17 : List Nat := [146013600,146013600,146013600,146013600,171013600,171013600,171013600,171013600,171013600,171013600,171013600,171013600,196013600,196013600,196013600,196013600,95841475,95841450,95857075,95857075,95857100,95857075,95857100,95857075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c17 slv2_17 = true := by decide +kernel
private def slv2_18 : List Nat := [95841450,97872206,95919850,0,95841450,95841450,95841450,95841450,95919850,95841450,95841475,95841450,95841475,95841450,122701298,122701298,95841450,95841450,122701298,95841450,95841475,95841450,97887831,97887831]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c18 slv2_18 = true := by decide +kernel
private def slv2_19 : List Nat := [120966725,95841475,120982350,95841475,120982350,95841475,95841475,95841475,95841475,95841475,95841475,95841475,95841475,120966725,120966725,120966725,95841450,120982350,95841475,95841475,120982350,95841450,95841450,95841450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c19 slv2_19 = true := by decide +kernel
private def slv2_20 : List Nat := [95841450,95841450,95841450,95841450,95841450,97872206,95841450,95857075,95857075,97872206,133325773,95841450,95841450,95857075,95857075,97872206,95841450,95857075,95857075,95935475,95935475,95857075,95857075,95935475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c20 slv2_20 = true := by decide +kernel
private def slv2_21 : List Nat := [95935475,95857075,95857075,95857075,95857075,95857075,95857075,95857075,95857075,95935475,95935475,95935475,95935475,95857075,95857075,95857075,95935475,95935475,95857075,95857075,95857075,95857075,95857075,95857075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c21 slv2_21 = true := by decide +kernel
private def slv2_22 : List Nat := [95857075,95857075,233327024,95841450,97872206,95841450,142494943,142338318,97872206,97872206,145982350,95919850,95919850,145982350,95919850,95841450,95841450,95841450,95857075,95857100,95857075,95841450,97887831,95841475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c22 slv2_22 = true := by decide +kernel
private def slv2_23 : List Nat := [95841475,170966725,95841475,95841450,95841450,95841450,95857075,95857075,95779225,95779225,95857075,95857075,95857075,95857075,97872206,322701298,95841450,120779225,120779225,245841450,120779225,120779225,120779225,295841450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c23 slv2_23 = true := by decide +kernel
private def slv2_24 : List Nat := [295841450,235294081,197887856,247700081,295841450,170935475,170935475,245841450,245825825,170935475,170935475,295841450,295841450,195935475,195935475,245825825,295841450,145857100,145857100,285372206,145825850,145825850,170888600,295841450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c24 slv2_24 = true := by decide +kernel
private def slv2_25 : List Nat := [145779225,145779225,145779225,145779225,295841450,285372206,235294081,295841450,195857100,195857100,195857100,195857100,195857100,195857100,245825825,195857100,195857100,295841450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv2_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) c25 slv2_25 = true := by decide +kernel
private def slg2 : List (List Nat) := [slv2_0,slv2_1,slv2_2,slv2_3,slv2_4,slv2_5,slv2_6,slv2_7,slv2_8,slv2_9,slv2_10,slv2_11,slv2_12,slv2_13,slv2_14,slv2_15,slv2_16,slv2_17,slv2_18,slv2_19,slv2_20,slv2_21,slv2_22,slv2_23,slv2_24,slv2_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg2ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,21,26]) b codes) cB slg2 = true := by
  simp only [cB,slg2,zipOK,slv2_0ok,slv2_1ok,slv2_2ok,slv2_3ok,slv2_4ok,slv2_5ok,slv2_6ok,slv2_7ok,slv2_8ok,slv2_9ok,slv2_10ok,slv2_11ok,slv2_12ok,slv2_13ok,slv2_14ok,slv2_15ok,slv2_16ok,slv2_17ok,slv2_18ok,slv2_19ok,slv2_20ok,slv2_21ok,slv2_22ok,slv2_23ok,slv2_24ok,slv2_25ok,Bool.true_and]
private def slv3_0 : List Nat := [247388325,147388350,247325950,222325950,97403975,97403950,97419575,97419575,22341575,22341600,22325950,133903606,133903606,146403606,22341575,22341600,22341575,22341575,22325950,83825481,22325950,22325950,22341575,22341600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c0 slv3_0 = true := by decide +kernel
private def slv3_1 : List Nat := [22341575,22341600,22341575,22341575,22341575,22341575,22325950,83809856,22325950,83762981,22325950,22325950,22325950,22325950,22341575,22341575,22325950,22325950,22341575,22341575,22325950,22325950,96325481,96325481]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c1 slv3_1 = true := by decide +kernel
private def slv3_2 : List Nat := [96325481,96325481,96309856,96309856,129994318,133841106,96309856,96309856,96309856,96309856,142494318,96309856,96247356,96247356,0,183841106,334888898,22341575,22341575,22341600,22341600,22325950,22325950,196403606]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c2 slv3_2 = true := by decide +kernel
private def slv3_3 : List Nat := [222325950,247325950,222325950,72497825,72497825,72497825,72497825,72482200,33747356,72482200,33747356,72482200,72482200,72482200,72482200,72497825,72497825,72497825,72497825,72482200,142494318,72482200,72450950,72482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c3 slv3_3 = true := by decide +kernel
private def slv3_4 : List Nat := [72482200,72482200,72482200,72497825,72497825,72482200,72482200,72497825,72497825,72482200,72482200,222325950,247325950,222325950,97497825,97497825,97482200,117494318,97482200,117259418,97482200,97482200,97482200,97482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c4 slv3_4 = true := by decide +kernel
private def slv3_5 : List Nat := [97497825,97497825,142494318,97482200,97497825,97482200,97482200,97497825,97482200,272482200,272482200,297482200,297482200,272482200,272482200,297482200,47403975,47403950,47419575,47419575,47403950,47419575,47388350,47388325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c5 slv3_5 = true := by decide +kernel
private def slv3_6 : List Nat := [46247356,46247356,47388325,133841106,72450950,72450950,47388325,133841106,47388325,72450950,72450950,72450950,47388325,47388325,47388325,183841106,47388325,72450950,47388325,47341600,47341575,47325950,83762981,47325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c6 slv3_6 = true := by decide +kernel
private def slv3_7 : List Nat := [83762981,47325950,47325950,47325950,47325950,47341600,47341575,83762981,47325950,47341575,47325950,47325950,47325950,47325950,47341575,47325950,117259418,117259418,133841106,133841106,167259418,183841106,47419575,47419600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c7 slv3_7 = true := by decide +kernel
private def slv3_8 : List Nat := [47403950,47388325,47403975,47403975,47403975,47403975,47388350,47419575,47419575,47419575,47419575,47419575,47341575,47341600,47388325,47325950,247388325,147388350,247325950,222325950,97403975,97403950,97419575,97419575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c8 slv3_8 = true := by decide +kernel
private def slv3_9 : List Nat := [247403950,247403950,247403950,147419600,147419600,147419600,72341600,72341575,72325950,83747356,72325950,72325950,72341600,72341600,72341575,72341575,72325950,146372356,72325950,142494318,72325950,72325950,72325950,72325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c9 slv3_9 = true := by decide +kernel
private def slv3_10 : List Nat := [72341575,72325950,72341575,72325950,96247356,96247356,133872356,133841106,133872356,133841106,142259443,142259443,183841106,247388325,147388350,247388325,72482200,133747356,72482200,72482200,183747356,72482200,72482200,72450950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c10 slv3_10 = true := by decide +kernel
private def slv3_11 : List Nat := [247388325,247388325,247388325,247388325,247388325,72497825,72497825,72497850,72497850,72497825,72497825,72497825,247388325,247388325,72497850,72497850,247388325,72497825,247388325,72497825,247388325,247388325,247388325,247388325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c11 slv3_11 = true := by decide +kernel
private def slv3_12 : List Nat := [72341575,72341575,72497850,72497850,147388350,147388350,72482200,72450950,72482200,147388350,147388350,146403606,146403606,72450950,147388350,147388350,147388350,147388350,147388350,72482200,147388350,72482200,147388350,147388350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c12 slv3_12 = true := by decide +kernel
private def slv3_13 : List Nat := [147388350,147388350,72450975,72450950,72450950,147388350,72325950,147388350,72325950,147388350,72497825,72497825,247388325,72497825,247388325,72497825,72341575,72341600,72482200,72482200,247388325,72325950,97325950,117259418]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c13 slv3_13 = true := by decide +kernel
private def slv3_14 : List Nat := [97325950,97325950,97341600,97341575,146372356,97325950,97325950,247325950,222325950,247325950,222325950,247325950,222325950,247325950,247325950,247325950,247325950,247325950,247325950,222325950,122341600,222325950,222325950,247325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c14 slv3_14 = true := by decide +kernel
private def slv3_15 : List Nat := [272325950,297325950,247325950,122341600,247325950,122341600,247325950,247325950,247325950,247325950,247325950,247325950,247325950,247325950,272325950,272325950,297325950,297325950,222325950,222325950,247325950,222325950,222325950,222325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c15 slv3_15 = true := by decide +kernel
private def slv3_16 : List Nat := [247325950,222325950,222325950,222325950,272325950,222325950,147341600,222325950,147341600,222325950,147341600,222325950,222325950,222325950,222325950,222325950,222325950,222325950,222325950,272325950,147341600,247325950,247325950,272325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c16 slv3_16 = true := by decide +kernel
private def slv3_17 : List Nat := [272325950,272325950,272325950,297325950,222325950,222325950,247325950,247325950,247325950,247325950,272325950,297325950,222325950,222325950,247325950,272325950,97403975,97403950,97419575,97419575,97419600,97419575,97419600,97419575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c17 slv3_17 = true := by decide +kernel
private def slv3_18 : List Nat := [97403950,96309856,97482200,0,97403950,97403950,97403950,97403950,97482200,97403950,97403975,97403950,97403975,97403950,97482200,121137548,97403950,97403950,97482200,97403950,97403975,97403950,96325481,96325481]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c18 slv3_18 = true := by decide +kernel
private def slv3_19 : List Nat := [96325481,97403975,96325481,97403975,96325481,97403975,97403975,97403975,97403975,97403975,97403975,97403975,97403975,96325481,96325481,96325481,97403950,96325481,97403975,97403975,96325481,97403950,97403950,97403950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c19 slv3_19 = true := by decide +kernel
private def slv3_20 : List Nat := [97403950,97403950,97403950,97403950,97403950,96309856,97403950,97419575,97419575,134888898,134888898,97403950,97403950,97419575,97419575,134888898,97403950,97419575,97419575,97497825,97497825,97419575,97419575,97497850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c20 slv3_20 = true := by decide +kernel
private def slv3_21 : List Nat := [97497850,97419575,97419575,97419575,97419575,97419575,97419575,97419575,97419575,97497825,97497850,97497825,97497825,97419575,97419575,97419575,97341575,97497850,97419575,97419575,97419575,97419575,97419575,97419575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c21 slv3_21 = true := by decide +kernel
private def slv3_22 : List Nat := [97419575,97419575,97482200,97403950,221139424,97403950,142494318,146372356,96309856,96309856,142259443,97482200,97482200,96309856,97325950,97403950,97403950,97403950,97419575,97419600,97419575,97403950,96247356,97403975]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c22 slv3_22 = true := by decide +kernel
private def slv3_23 : List Nat := [97403975,96247356,97403975,97403950,97403950,97403950,97419575,97419575,97497825,97497825,97419575,97419575,97419575,97419575,334888898,97482200,97403950,272482200,297482200,247403950,122341600,247325950,122341600,297403950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c23 slv3_23 = true := by decide +kernel
private def slv3_24 : List Nat := [297403950,272482200,297482200,247325950,297403950,222325950,172497850,247403950,247388325,247325950,172497850,297403950,297403950,222325950,197497850,247388325,297403950,147419600,147419600,222325950,147388350,147388350,247325950,297403950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c24 slv3_24 = true := by decide +kernel
private def slv3_25 : List Nat := [222325950,147341600,272482200,272450950,297403950,222325950,272482200,297403950,197419600,197419600,197419600,197419600,197419600,197419600,247388325,197419600,197419600,297403950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv3_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) c25 slv3_25 = true := by decide +kernel
private def slg3 : List (List Nat) := [slv3_0,slv3_1,slv3_2,slv3_3,slv3_4,slv3_5,slv3_6,slv3_7,slv3_8,slv3_9,slv3_10,slv3_11,slv3_12,slv3_13,slv3_14,slv3_15,slv3_16,slv3_17,slv3_18,slv3_19,slv3_20,slv3_21,slv3_22,slv3_23,slv3_24,slv3_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg3ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [12,22,25]) b codes) cB slg3 = true := by
  simp only [cB,slg3,zipOK,slv3_0ok,slv3_1ok,slv3_2ok,slv3_3ok,slv3_4ok,slv3_5ok,slv3_6ok,slv3_7ok,slv3_8ok,slv3_9ok,slv3_10ok,slv3_11ok,slv3_12ok,slv3_13ok,slv3_14ok,slv3_15ok,slv3_16ok,slv3_17ok,slv3_18ok,slv3_19ok,slv3_20ok,slv3_21ok,slv3_22ok,slv3_23ok,slv3_24ok,slv3_25ok,Bool.true_and]
private def slv4_0 : List Nat := [242697700,142854300,242713300,142728925,117854300,92713325,92728950,92728950,17651175,247794081,235294081,17619925,247794081,235294081,17651175,85387831,17651175,85387831,85387831,85387831,85387831,85387831,17651175,85372206]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c0 slv4_0 = true := by decide +kernel
private def slv4_1 : List Nat := [17651175,83044237,17651175,85372206,17651175,85372206,85372206,85372206,83044237,85325331,85372206,85372206,85372206,85372206,17651175,85387831,17635550,85387831,17651175,85372206,17635550,85372206,17619925,17619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c1 slv4_1 = true := by decide +kernel
private def slv4_2 : List Nat := [97887831,97887831,17619925,97872206,17619925,95544237,17619925,97872206,17619925,97872206,95544237,97872206,17619925,17619925,17619925,97872206,17619925,17651175,285372206,17651175,297872206,17635550,285372206,17619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c2 slv4_2 = true := by decide +kernel
private def slv4_3 : List Nat := [117885550,117885550,142885550,217932425,242932425,317932425,342932425,117854300,35309706,117854300,35309731,117619925,35309706,117619925,35309706,217932425,242932425,317932425,342932425,142854300,35294081,142854300,70381287,142619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c3 slv4_3 = true := by decide +kernel
private def slv4_4 : List Nat := [35294081,142619925,35294081,317932425,342932425,317932425,342932425,317932425,342932425,317932425,342932425,117885550,117885550,142885550,217932425,317932425,117854300,95544237,117854300,117838675,117619925,95544237,117619925,95544237]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c4 slv4_4 = true := by decide +kernel
private def slv4_5 : List Nat := [217932425,317932425,217916800,317916800,317932425,317932425,342932425,317932425,317932425,317932425,342932425,317932425,342932425,317932425,342932425,317932425,117838675,42713325,42728950,42728950,42713325,42728925,42619925,42697700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c5 slv4_5 = true := by decide +kernel
private def slv4_6 : List Nat := [47809731,47809706,42697700,47794081,42619925,70381287,42697700,47794081,42697700,47794081,70381287,47794081,42697700,42697700,42697675,47794081,42697700,47794081,42697700,42728925,42728925,42713300,85325331,117838675]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c6 slv4_6 = true := by decide +kernel
private def slv4_7 : List Nat := [117838675,42713300,42713300,83044237,85325331,217916800,317916800,217916800,317916800,42728925,42713300,42713300,42635550,85325331,42728925,42713300,117838675,95544237,217916800,317916800,42619925,317916800,42728950,42728925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c7 slv4_7 = true := by decide +kernel
private def slv4_8 : List Nat := [42713325,42697700,42713300,42713300,42635550,47728206,42619925,42728925,42728925,42728925,42728950,42728950,42728925,42728925,42697700,42713300,242697700,142854300,242713300,142728925,117854300,92713325,92728950,92728950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c8 slv4_8 = true := by decide +kernel
private def slv4_9 : List Nat := [242713325,242713300,242713325,142885550,142728925,142885550,242697675,342697675,117854300,85309731,117619925,85309706,217932425,242932425,317932425,342932425,142697675,85294081,142854300,142885568,142697675,85294081,142619925,85294081]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c9 slv4_9 = true := by decide +kernel
private def slv4_10 : List Nat := [342697675,342697675,342697675,342697675,117854300,117619925,217932425,242932425,317932425,342932425,142854300,142619925,342697675,242697700,142619925,242697675,117619925,247794081,235294081,117854300,247794081,117854300,142619925,247794081]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c10 slv4_10 = true := by decide +kernel
private def slv4_11 : List Nat := [242697700,242697700,242697700,242697700,242697700,217619925,247794081,217932425,217932425,242619925,317619925,342619925,242697700,242697700,242932425,242932425,242697700,247794081,242697700,247794081,242697700,242697700,242697700,242697700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c11 slv4_11 = true := by decide +kernel
private def slv4_12 : List Nat := [317932425,342932425,317932425,342932425,142854300,142854300,142854300,247794081,142854300,142854300,142697675,235294081,285294081,147809731,142854300,142854300,142854300,142854300,142619925,235294081,142619925,235294081,142854300,142854300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c12 slv4_12 = true := by decide +kernel
private def slv4_13 : List Nat := [142854300,142854300,147809731,247794081,247794081,142697675,285294081,142619925,285294081,142619925,317854300,342854300,242697675,247794081,242697700,247794081,342697675,342697675,317854300,342854300,242697700,342697675,117854300,117838675]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c13 slv4_13 = true := by decide +kernel
private def slv4_14 : List Nat := [117619925,122729418,217932425,317932425,217916800,317916800,342697675,242713300,142728925,242713300,217948050,242948050,217948050,242948050,242713300,242713300,242713300,242713300,242713300,117885550,117885550,85387831,85387831,117885550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c14 slv4_14 = true := by decide +kernel
private def slv4_15 : List Nat := [117885550,117885550,242713300,117885550,242713300,117885550,242713300,242713300,85387831,85387831,242713300,242713300,242713300,242713300,117651175,85309706,117651175,85387856,217948050,217948050,242948050,217948050,142728925,217948050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c15 slv4_15 = true := by decide +kernel
private def slv4_16 : List Nat := [242948050,142728925,217948050,142728925,142728925,142885550,142885550,142728925,142728925,142728925,142728925,142728925,142728925,85372206,85372206,142728925,142728925,142728925,142728925,142885550,142885550,85325331,142885550,142728925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c16 slv4_16 = true := by decide +kernel
private def slv4_17 : List Nat := [142728925,142651175,85294081,142728925,217635550,85387831,242713300,242713300,242635550,85387831,342697675,342697675,217635550,85372206,242713300,342697675,117619925,92713325,92728950,92728950,217619925,92728950,317619925,92728950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c17 slv4_17 = true := by decide +kernel
private def slv4_18 : List Nat := [92713325,97872206,117619925,95544237,92713325,92713325,92713325,92713325,95544237,92713325,117854300,92713325,117854300,92713325,117854300,117838675,92713325,92713325,117854300,92713325,117854300,92713325,97887831,97887831]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c18 slv4_18 = true := by decide +kernel
private def slv4_19 : List Nat := [117838675,117854300,117854300,117854300,117854300,117619925,97728206,117619925,97728206,117854300,117854300,117854300,117854300,117838675,97887831,117838675,92713325,117619925,117619925,97728206,117619925,92713325,92713325,92713325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c19 slv4_19 = true := by decide +kernel
private def slv4_20 : List Nat := [92713325,92713325,92713325,92713325,92713325,217916800,92713325,92728950,92728950,217932425,242932425,92713325,92713325,92728950,92728950,217932425,92713325,92728950,92728950,217619925,95544237,92728950,92728950,217932425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c20 slv4_20 = true := by decide +kernel
private def slv4_21 : List Nat := [217932425,92728950,92728950,92728950,92728950,92728950,92728950,92728950,92728950,317619925,242932425,95544237,242932425,92728950,92728950,92728950,317932425,317932425,92728950,92728950,92728950,92728950,92728950,92728950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c21 slv4_21 = true := by decide +kernel
private def slv4_22 : List Nat := [92728950,92728950,142854300,92713325,217916800,92713325,95544237,217916800,97872206,217916800,142854300,95544237,142854300,142619925,317916800,92713325,92713325,92713325,92728950,317854300,92728950,342697675,217619925,317854300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c22 slv4_22 = true := by decide +kernel
private def slv4_23 : List Nat := [342854300,242619925,342697675,92713325,92713325,342697675,92728950,92728950,317854300,317838675,342697675,92728950,92728950,342697675,217619925,317854300,92713325,117885550,117885550,242713300,117885550,242713300,117885550,292713325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c23 slv4_23 = true := by decide +kernel
private def slv4_24 : List Nat := [292713325,117854300,117854300,242713300,292713325,217948050,217932425,242713325,242697700,242948050,242932425,292713325,292713325,217948050,217932425,242697700,292713325,142728925,142885550,217948050,142854300,142854300,242948050,292713325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c24 slv4_24 = true := by decide +kernel
private def slv4_25 : List Nat := [142728925,142728925,142885550,142885550,142728925,217948050,142854300,342697675,217635550,285372206,217619925,317854300,342854300,317854300,242697700,242713300,342697675,292713325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv4_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) c25 slv4_25 = true := by decide +kernel
private def slg4 : List (List Nat) := [slv4_0,slv4_1,slv4_2,slv4_3,slv4_4,slv4_5,slv4_6,slv4_7,slv4_8,slv4_9,slv4_10,slv4_11,slv4_12,slv4_13,slv4_14,slv4_15,slv4_16,slv4_17,slv4_18,slv4_19,slv4_20,slv4_21,slv4_22,slv4_23,slv4_24,slv4_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg4ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,20,26]) b codes) cB slg4 = true := by
  simp only [cB,slg4,zipOK,slv4_0ok,slv4_1ok,slv4_2ok,slv4_3ok,slv4_4ok,slv4_5ok,slv4_6ok,slv4_7ok,slv4_8ok,slv4_9ok,slv4_10ok,slv4_11ok,slv4_12ok,slv4_13ok,slv4_14ok,slv4_15ok,slv4_16ok,slv4_17ok,slv4_18ok,slv4_19ok,slv4_20ok,slv4_21ok,slv4_22ok,slv4_23ok,slv4_24ok,slv4_25ok,Bool.true_and]
private def slv5_0 : List Nat := [242932425,142854300,242710175,142725800,117854300,117619925,217932425,317932425,17651175,133903606,146403606,17619925,133903606,146403606,17651175,83825481,17651175,83825481,83825481,83825481,83825481,83825481,17651175,83809856]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c0 slv5_0 = true := by decide +kernel
private def slv5_1 : List Nat := [17651175,83825487,17651175,83809856,17651175,83809856,83809856,83809856,83825487,83762981,83809856,83809856,83809856,83809856,17651175,83747356,17635550,83747356,17651175,0,17635550,80212012,17619925,17619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c1 slv5_1 = true := by decide +kernel
private def slv5_2 : List Nat := [96325481,96325481,17619925,96309856,17619925,133841106,17619925,96309856,17619925,96309856,96325487,96309856,17619925,17619925,17619925,183841106,17619925,17651175,183903606,17651175,183903606,17635550,196403606,17619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c2 slv5_2 = true := by decide +kernel
private def slv5_3 : List Nat := [117885550,117885550,142885550,217932425,242932425,317932425,342932425,117854300,33747356,117854300,33747356,117619925,33747356,117619925,33747356,217932425,242932425,317932425,342932425,142854300,71325487,142854300,71162537,142619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c3 slv5_3 = true := by decide +kernel
private def slv5_4 : List Nat := [71325487,142619925,71162537,317932425,342932425,317932425,342932425,317932425,342932425,317932425,342932425,117885550,117885550,142885550,217932425,317932425,117854300,96325487,117854300,117838675,117619925,96325487,117619925,96325487]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c4 slv5_4 = true := by decide +kernel
private def slv5_5 : List Nat := [217932425,317932425,217916800,317916800,317932425,317932425,342932425,317932425,317932425,317932425,342932425,317932425,342932425,317932425,342932425,317932425,117838675,46247356,217916800,317916800,42635550,42725800,42619925,42619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c5 slv5_5 = true := by decide +kernel
private def slv5_6 : List Nat := [46247356,46247356,42619925,133841106,42619925,133841106,42619925,133841106,42619925,133841106,71162537,71162537,42619925,42619925,42694550,183841106,42619925,183841106,42619925,42725800,42725800,42710175,83762981,117838675]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c6 slv5_6 = true := by decide +kernel
private def slv5_7 : List Nat := [117838675,42710175,42710175,83825487,83762981,217916800,317916800,217916800,317916800,42725800,42710175,42710175,42635550,80212012,42725800,42710175,117838675,96325487,217916800,317916800,42619925,317916800,42651175,42725800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c7 slv5_7 = true := by decide +kernel
private def slv5_8 : List Nat := [42635550,42619925,42710175,42710175,42635550,46247356,42619925,42725800,42725800,42725800,42651175,46153606,42725800,42725800,42619925,42710175,242932425,142854300,242710175,142725800,117854300,117619925,217932425,317932425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c8 slv5_8 = true := by decide +kernel
private def slv5_9 : List Nat := [242948050,242710175,242948050,142885550,142725800,142885550,242694550,342694550,117854300,83747356,117619925,83747356,217932425,242932425,317932425,342932425,142694550,146372356,142854300,0,142694550,146372356,142619925,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c9 slv5_9 = true := by decide +kernel
private def slv5_10 : List Nat := [342694550,342694550,342694550,342694550,117854300,117619925,217932425,242932425,317932425,342932425,142854300,142619925,342694550,242932425,142619925,242694550,117619925,133747356,146247356,117854300,183747356,117854300,142619925,71162537]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c10 slv5_10 = true := by decide +kernel
private def slv5_11 : List Nat := [242932425,242932425,242932425,242932425,242619925,217619925,133903606,217932425,217932425,242619925,317619925,342619925,242932425,242932425,242932425,242932425,242619925,133903606,242619925,133903606,242932425,242932425,242932425,242932425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c11 slv5_11 = true := by decide +kernel
private def slv5_12 : List Nat := [317932425,342932425,317932425,342932425,142854300,142854300,142854300,71146912,142854300,142854300,142694550,146403606,146403606,146403606,142854300,142854300,142854300,142854300,142619925,146403606,142619925,146403606,142854300,142854300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c12 slv5_12 = true := by decide +kernel
private def slv5_13 : List Nat := [142854300,142854300,146403606,146403606,146403606,142694550,146403606,142619925,146403606,142619925,317854300,342854300,242694550,183903606,242619925,183903606,342694550,342694550,317854300,342854300,242619925,342694550,117854300,117838675]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c13 slv5_13 = true := by decide +kernel
private def slv5_14 : List Nat := [117619925,121948168,217932425,317932425,217916800,317916800,342694550,242710175,142725800,242710175,217948050,242948050,217948050,242948050,242710175,242710175,242710175,242710175,242710175,117885550,117885550,83825481,83825481,117885550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c14 slv5_14 = true := by decide +kernel
private def slv5_15 : List Nat := [117885550,117885550,242710175,117885550,242710175,117885550,242710175,242710175,83825481,83825481,242710175,242710175,242710175,242710175,117651175,83825481,117651175,83825481,217948050,217948050,242948050,217948050,142725800,217948050]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c15 slv5_15 = true := by decide +kernel
private def slv5_16 : List Nat := [242948050,142725800,217948050,142725800,142725800,142885550,142885550,142725800,142725800,142725800,142725800,142725800,142725800,83809856,83809856,142725800,142725800,142725800,142725800,142885550,142885550,83762981,142885550,142725800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c16 slv5_16 = true := by decide +kernel
private def slv5_17 : List Nat := [142725800,142651175,83809856,142725800,217635550,83747356,242710175,242710175,242635550,83747356,342694550,342694550,217635550,80212012,242710175,342694550,117619925,117619925,217932425,317932425,217619925,217619925,317619925,317619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c17 slv5_17 = true := by decide +kernel
private def slv5_18 : List Nat := [117619925,96309856,117619925,96325487,117619925,96309856,117619925,96309856,96325487,96309856,117854300,117619925,117854300,117619925,117854300,117838675,117619925,0,117854300,117619925,117854300,117619925,96325481,96325481]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c18 slv5_18 = true := by decide +kernel
private def slv5_19 : List Nat := [117838675,117854300,117854300,117854300,117854300,117619925,96325481,117619925,96325481,117854300,117854300,117854300,117854300,117838675,96325481,117838675,117619925,117619925,117619925,96325481,117619925,117619925,96325481,96325481]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c19 slv5_19 = true := by decide +kernel
private def slv5_20 : List Nat := [117619925,117619925,117619925,117619925,96325481,217916800,317916800,217932425,317932425,217932425,242932425,317932425,342932425,217932425,317932425,217932425,317932425,217619925,317619925,217619925,133841106,217932425,217932425,217932425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c20 slv5_20 = true := by decide +kernel
private def slv5_21 : List Nat := [217932425,217619925,96309856,217619925,96309856,217932425,217932425,217932425,217932425,317619925,242932425,133841106,242932425,317932425,317932425,342932425,317932425,317932425,317619925,317619925,96309856,317932425,317932425,317932425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c21 slv5_21 = true := by decide +kernel
private def slv5_22 : List Nat := [317932425,342932425,142854300,142619925,217916800,317916800,96325487,217916800,96309856,217916800,142854300,96325487,142854300,142619925,317916800,96309856,317916800,142619925,217619925,317854300,317619925,342694550,217619925,317854300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c22 slv5_22 = true := by decide +kernel
private def slv5_23 : List Nat := [342854300,242619925,342694550,317619925,342619925,342694550,217619925,96153606,317854300,317838675,342694550,317619925,96153606,342694550,217619925,317854300,317619925,117885550,117885550,242710175,117885550,242710175,117885550,117651175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c23 slv5_23 = true := by decide +kernel
private def slv5_24 : List Nat := [183825481,117854300,117854300,242710175,117619925,217948050,217932425,242948050,242932425,242948050,242932425,317932425,342932425,217948050,217932425,242932425,317932425,142725800,142885550,217948050,142854300,142854300,242948050,142619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c24 slv5_24 = true := by decide +kernel
private def slv5_25 : List Nat := [142725800,142725800,142885550,142885550,142725800,217948050,142854300,342694550,217635550,196403606,217619925,317854300,342854300,317854300,242619925,242710175,342694550,317619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv5_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) c25 slv5_25 = true := by decide +kernel
private def slg5 : List (List Nat) := [slv5_0,slv5_1,slv5_2,slv5_3,slv5_4,slv5_5,slv5_6,slv5_7,slv5_8,slv5_9,slv5_10,slv5_11,slv5_12,slv5_13,slv5_14,slv5_15,slv5_16,slv5_17,slv5_18,slv5_19,slv5_20,slv5_21,slv5_22,slv5_23,slv5_24,slv5_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg5ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [13,22,24]) b codes) cB slg5 = true := by
  simp only [cB,slg5,zipOK,slv5_0ok,slv5_1ok,slv5_2ok,slv5_3ok,slv5_4ok,slv5_5ok,slv5_6ok,slv5_7ok,slv5_8ok,slv5_9ok,slv5_10ok,slv5_11ok,slv5_12ok,slv5_13ok,slv5_14ok,slv5_15ok,slv5_16ok,slv5_17ok,slv5_18ok,slv5_19ok,slv5_20ok,slv5_21ok,slv5_22ok,slv5_23ok,slv5_24ok,slv5_25ok,Bool.true_and]
private def slv6_0 : List Nat := [247385200,72482200,247400800,147416425,97482200,97400825,97416450,97416450,22341575,22341600,22325950,130775556,130775556,143275556,22341575,22341600,22341575,22341575,22325950,243322431,22325950,22325950,22341575,22341600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c0 slv6_0 = true := by decide +kernel
private def slv6_1 : List Nat := [22341575,22341600,22341575,22341575,22341575,22341575,22325950,143244306,22325950,82960137,22325950,22325950,22325950,22325950,22341575,22341575,22325950,22325950,22341575,22341575,22325950,22325950,230822431,330822431]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c1 slv6_1 = true := by decide +kernel
private def slv6_2 : List Nat := [230822431,330822431,130744306,130744306,95544862,130713056,130588056,130588056,95544862,95544862,230791181,330791181,330822431,330822431,330822431,343322431,330822431,22341575,22341575,22341600,22341600,22325950,22325950,330822431]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c2 slv6_2 = true := by decide +kernel
private def slv6_3 : List Nat := [222325950,247325950,222325950,72497825,72497825,72497825,72497825,72482200,30619306,72482200,70544862,72482200,72482200,72482200,72482200,72497825,72497825,72497825,72497825,72482200,70544862,72482200,72450950,72482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c3 slv6_3 = true := by decide +kernel
private def slv6_4 : List Nat := [72482200,72482200,72482200,72497825,72497825,72482200,72482200,72497825,72497825,72482200,72482200,222325950,247325950,222325950,97497825,97497825,97482200,30588056,97482200,95544862,97482200,97482200,97482200,97482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c4 slv6_4 = true := by decide +kernel
private def slv6_5 : List Nat := [97497825,97497825,95544862,97482200,97497825,97482200,97482200,97497825,97482200,272482200,272482200,297482200,297482200,272482200,272482200,297482200,47325950,47400825,47416450,47416450,47400825,47416425,72450950,47385200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c5 slv6_5 = true := by decide +kernel
private def slv6_6 : List Nat := [230791181,330791181,47385200,130713056,72450950,72450950,47385200,70544862,47385200,72450950,72450950,72450950,47385200,47385200,47385175,43103681,47385200,72450950,47385200,47416425,47416425,47400800,43088056,47325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c6 slv6_6 = true := by decide +kernel
private def slv6_7 : List Nat := [82960137,47400800,47400800,47325950,47325950,47341600,47341575,82960137,47325950,47416425,47400800,47400800,47325950,47325950,47416425,47400800,230791181,330791181,130713056,95544862,330791181,43088056,47416450,47416425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c7 slv6_7 = true := by decide +kernel
private def slv6_8 : List Nat := [47400825,47385200,47400800,47400800,47325950,47325950,47388475,47416425,47416425,47416425,47416450,47416450,47416425,47416425,47385200,47400800,247385200,72325950,247400800,147416425,97325950,97400825,97416450,97416450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c8 slv6_8 = true := by decide +kernel
private def slv6_9 : List Nat := [247400825,247400800,247400825,222325950,147416425,272325950,247385175,347385175,72325950,243322431,72325950,72325950,72341600,72341600,72341575,72341575,147385175,143244306,72325950,143275568,147385175,72325950,72325950,72325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c9 slv6_9 = true := by decide +kernel
private def slv6_10 : List Nat := [347385175,347385175,347385175,347385175,230822431,330822431,130744306,130713056,130588056,134917018,230791181,330791181,347385175,247385200,72482200,247385175,72482200,243338056,72482200,72482200,243338056,72482200,72482200,72450950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c10 slv6_10 = true := by decide +kernel
private def slv6_11 : List Nat := [247385200,247385200,247385200,247385200,247385200,72497825,72497825,72497850,72497850,72497825,72497825,72497825,247385200,247385200,72497850,72497850,247385200,72497825,247385200,72497825,247385200,247385200,247385200,247385200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c11 slv6_11 = true := by decide +kernel
private def slv6_12 : List Nat := [72341575,72341575,72497850,72497850,72482200,72482200,72482200,72450950,72482200,72482200,147385175,143275556,143275556,72450950,72325950,147388475,72325950,72450975,72482200,72482200,72482200,72482200,72482200,72482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c12 slv6_12 = true := by decide +kernel
private def slv6_13 : List Nat := [72482200,72482200,72450975,72450950,72450950,147385175,72325950,72325950,72325950,72450975,72497825,72497825,247385175,72497825,247385200,72497825,347385175,347385175,72482200,72482200,247385200,347385175,97325950,243322431]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c13 slv6_13 = true := by decide +kernel
private def slv6_14 : List Nat := [97325950,97325950,97341600,97341575,143244306,97325950,347385175,247400800,147416425,247400800,222325950,247325950,222325950,247325950,247400800,247400800,247400800,247400800,247400800,222325950,122341600,222325950,222325950,247325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c14 slv6_14 = true := by decide +kernel
private def slv6_15 : List Nat := [272325950,297325950,247400800,122341600,247400800,122341600,247400800,247400800,247325950,247325950,247400800,247400800,247400800,247400800,272325950,272325950,297325950,297325950,222325950,222325950,247325950,222325950,147416425,222325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c15 slv6_15 = true := by decide +kernel
private def slv6_16 : List Nat := [247325950,147416425,222325950,147416425,147416425,222325950,147341600,147416425,147416425,147416425,147416425,147416425,147416425,222325950,222325950,147416425,147416425,147416425,147416425,272325950,147341600,247325950,247325950,147416425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c16 slv6_16 = true := by decide +kernel
private def slv6_17 : List Nat := [147416425,272325950,272325950,147416425,222325950,222325950,247400800,247400800,247325950,247325950,347385175,347385175,222325950,222325950,247400800,347385175,97482200,97400825,97416450,97416450,97497825,97416450,97497825,97416450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c17 slv6_17 = true := by decide +kernel
private def slv6_18 : List Nat := [97400825,130588056,97482200,95544862,97400825,97400825,97400825,97400825,97482200,97400825,97482200,97400825,97482200,97400825,97482200,243322431,97400825,97400825,97482200,97400825,97482200,97400825,230588056,330588056]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c18 slv6_18 = true := by decide +kernel
private def slv6_19 : List Nat := [95544862,97325950,230822431,97325950,230822431,97482200,97482200,97482200,97482200,97482200,97482200,97482200,97482200,243322431,95544862,243322431,97400825,330822431,97325950,97325950,330822431,97400825,97400825,97400825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c19 slv6_19 = true := by decide +kernel
private def slv6_20 : List Nat := [97400825,97400825,97400825,97400825,97400825,95544862,97400825,97416450,97416450,130744306,130713056,97400825,97400825,97416450,97416450,130744306,97400825,97416450,97416450,97497825,97497825,97416450,97416450,97497850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c20 slv6_20 = true := by decide +kernel
private def slv6_21 : List Nat := [97497850,97416450,97416450,97416450,97416450,97416450,97416450,97416450,97416450,97497825,97497850,97497825,97497825,97416450,97416450,97416450,97341575,97497850,97416450,97416450,97416450,97416450,97416450,97416450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c21 slv6_21 = true := by decide +kernel
private def slv6_22 : List Nat := [97416450,97416450,97482200,97400825,143244306,97400825,95544862,143244306,95544862,143244306,230791181,97482200,97482200,330791181,97325950,97400825,97400825,97400825,97416450,97497825,97416450,347385175,330744306,97482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c22 slv6_22 = true := by decide +kernel
private def slv6_23 : List Nat := [97482200,330713056,347385175,97400825,97400825,347385175,97416450,97416450,97497825,97497825,347385175,97416450,97416450,347385175,330744306,97482200,97400825,272482200,297482200,247400800,122341600,247400800,122341600,297400825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c23 slv6_23 = true := by decide +kernel
private def slv6_24 : List Nat := [297400825,272482200,297482200,247400800,297400825,222325950,172497850,247400825,247385200,247325950,172497850,297400825,297400825,222325950,197497850,247385200,297400825,147416425,272482200,222325950,272482200,297482200,247325950,297400825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c24 slv6_24 = true := by decide +kernel
private def slv6_25 : List Nat := [147416425,147416425,272482200,272450950,147416425,222325950,272482200,347385175,222325950,222325950,197497850,272482200,272482200,297482200,247385200,247400800,347385175,297400825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv6_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) c25 slv6_25 = true := by decide +kernel
private def slg6 : List (List Nat) := [slv6_0,slv6_1,slv6_2,slv6_3,slv6_4,slv6_5,slv6_6,slv6_7,slv6_8,slv6_9,slv6_10,slv6_11,slv6_12,slv6_13,slv6_14,slv6_15,slv6_16,slv6_17,slv6_18,slv6_19,slv6_20,slv6_21,slv6_22,slv6_23,slv6_24,slv6_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg6ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,20,25]) b codes) cB slg6 = true := by
  simp only [cB,slg6,zipOK,slv6_0ok,slv6_1ok,slv6_2ok,slv6_3ok,slv6_4ok,slv6_5ok,slv6_6ok,slv6_7ok,slv6_8ok,slv6_9ok,slv6_10ok,slv6_11ok,slv6_12ok,slv6_13ok,slv6_14ok,slv6_15ok,slv6_16ok,slv6_17ok,slv6_18ok,slv6_19ok,slv6_20ok,slv6_21ok,slv6_22ok,slv6_23ok,slv6_24ok,slv6_25ok,Bool.true_and]
private def slv7_0 : List Nat := [70935475,70919850,245835175,145850800,95919850,95919850,95935475,95935475,20779225,20779225,143275556,130775556,130775556,143275556,20779225,20779225,20779225,20779225,230822431,243322431,330822431,343322431,20779225,20779225]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c0 slv7_0 = true := by decide +kernel
private def slv7_1 : List Nat := [20779225,20779225,20779225,20779225,20779225,20779225,143244306,143244306,83435487,83350762,143088056,143088056,83435487,83350762,20779225,20779225,330822431,343322431,20779225,20779225,330822431,343322431,230822431,330822431]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c1 slv7_1 = true := by decide +kernel
private def slv7_2 : List Nat := [230822431,330822431,130744306,130744306,95935487,130713056,130588056,130588056,95935487,95935487,230791181,330791181,330822431,330822431,330822431,343322431,330822431,20779225,20779225,20779225,20779225,330822431,343322431,330822431]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c2 slv7_2 = true := by decide +kernel
private def slv7_3 : List Nat := [121013600,121013600,146013600,70935475,70935475,70935475,70935475,70919850,30619306,70919850,70935487,70919850,70919850,70919850,70919850,70935475,70935475,70935475,70935475,70919850,70935487,70919850,70888600,70919850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c3 slv7_3 = true := by decide +kernel
private def slv7_4 : List Nat := [70919850,70919850,70919850,70779225,70779225,30619306,0,70779225,70779225,30603681,68024412,121013600,121013600,146013600,95935475,95935475,95919850,30588056,95919850,120966725,95919850,95919850,95919850,95919850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c4 slv7_4 = true := by decide +kernel
private def slv7_5 : List Nat := [95935475,95935475,95935487,95919850,95779225,30588056,170966725,95779225,30588056,171013600,171013600,171013600,171013600,196013600,196013600,196013600,45841725,45841725,45779225,45779225,45841725,45850800,45826100,45826100]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c5 slv7_5 = true := by decide +kernel
private def slv7_6 : List Nat := [230791181,330791181,70888600,130713056,70888600,70888600,70888600,70935487,70888600,70888600,70888600,70888600,45826100,45826100,45819550,43103681,43021931,68024412,43021931,45850800,45850800,45835175,43088056,120966725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c6 slv7_6 = true := by decide +kernel
private def slv7_7 : List Nat := [120966725,45835175,45835175,120966725,120966725,45779225,45779225,83350762,83350762,45850800,45835175,45835175,170966725,170966725,45850800,45835175,120966725,120966725,130713056,95935487,170966725,43088056,45857350,45850800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c7 slv7_7 = true := by decide +kernel
private def slv7_8 : List Nat := [45841725,45826100,45835175,45835175,45841725,45841725,45826100,45850800,45850800,45850800,45779225,45779225,45850800,45850800,43021931,45835175,70779225,145982350,245835175,145850800,95841725,95841725,95779225,95779225]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c8 slv7_8 = true := by decide +kernel
private def slv7_9 : List Nat := [120779225,245835175,170779225,146013600,145850800,146013600,245819550,345819550,120982350,243322431,120982350,343322431,70779225,70779225,70779225,70779225,145819550,143244306,145982350,0,145819550,143088056,145982350,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c9 slv7_9 = true := by decide +kernel
private def slv7_10 : List Nat := [345819550,345819550,345819550,345819550,120982350,120982350,130744306,130713056,130588056,134526393,145982350,145982350,345819550,70935475,70919850,245819550,70919850,243338056,70919850,230838056,243338056,230838056,70919850,70888600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c10 slv7_10 = true := by decide +kernel
private def slv7_11 : List Nat := [70779225,243021931,70779225,243021931,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475,70935475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c11 slv7_11 = true := by decide +kernel
private def slv7_12 : List Nat := [70935475,70935475,70935475,70935475,145826100,145826100,230838056,243338056,230838056,70919850,145819550,143275556,143275556,70888600,70919850,145982350,70919850,70888600,70919850,70919850,70919850,70919850,70919850,70919850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c12 slv7_12 = true := by decide +kernel
private def slv7_13 : List Nat := [70919850,70919850,70888600,70888600,70888600,145819550,70919850,70919850,70919850,70888600,70779225,70779225,245819550,70779225,70779225,70779225,345819550,345819550,230603681,68024412,243021931,345819550,120982350,120966725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c13 slv7_13 = true := by decide +kernel
private def slv7_14 : List Nat := [120982350,120966725,95779225,95779225,143244306,143088056,345819550,245835175,145850800,245835175,120779225,120779225,143088056,83350762,245835175,245835175,245835175,245835175,245835175,121013600,121013600,121013600,121013600,121013600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c14 slv7_14 = true := by decide +kernel
private def slv7_15 : List Nat := [121013600,121013600,245835175,121013600,245835175,121013600,245835175,245835175,121013600,121013600,245835175,245835175,245835175,245835175,121013600,121013600,121013600,121013600,145779225,170779225,170779225,195779225,145850800,143244306]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c15 slv7_15 = true := by decide +kernel
private def slv7_16 : List Nat := [83335137,145850800,143244306,145850800,145850800,146013600,146013600,145850800,145850800,145850800,145850800,145850800,145850800,146013600,146013600,145850800,145850800,145850800,145850800,146013600,146013600,146013600,146013600,145850800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c16 slv7_16 = true := by decide +kernel
private def slv7_17 : List Nat := [145850800,146013600,146013600,145850800,171013600,171013600,245835175,245835175,171013600,171013600,345819550,345819550,196013600,196013600,245835175,345819550,95919850,95919850,95935475,95935475,95935475,95935475,95935475,95935475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c17 slv7_17 = true := by decide +kernel
private def slv7_18 : List Nat := [95919850,130588056,95919850,95935487,95919850,95919850,95919850,95919850,95919850,95919850,95841725,95841725,95841725,95841725,230822431,243322431,330822431,343322431,230822431,330822431,95919850,95919850,230588056,330588056]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c18 slv7_18 = true := by decide +kernel
private def slv7_19 : List Nat := [120966725,95919850,120982350,95919850,120982350,95919850,95919850,95919850,95919850,95919850,95919850,95919850,95919850,120966725,120966725,120966725,95919850,120982350,95919850,95919850,120982350,95919850,95919850,95919850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c19 slv7_19 = true := by decide +kernel
private def slv7_20 : List Nat := [95919850,95919850,95919850,95919850,95919850,95935487,95919850,95779225,95779225,130744306,130713056,130588056,0,95779225,95779225,130744306,130588056,95935475,95935475,95935475,95935475,95935475,95935475,95935475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c20 slv7_20 = true := by decide +kernel
private def slv7_21 : List Nat := [95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475,95935475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c21 slv7_21 = true := by decide +kernel
private def slv7_22 : List Nat := [95935475,95935475,230791181,330791181,143244306,143088056,95935487,143244306,95935487,143244306,145982350,95919850,95919850,145982350,95919850,95919850,95919850,95919850,95857350,95857350,95857350,345819550,330744306,95841725]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c22 slv7_22 = true := by decide +kernel
private def slv7_23 : List Nat := [95841725,170966725,345819550,95841725,95841725,345819550,95779225,95779225,95779225,95779225,345819550,95779225,95779225,345819550,330744306,230588056,330588056,120779225,120779225,245835175,120779225,245835175,120779225,120779225]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c23 slv7_23 = true := by decide +kernel
private def slv7_24 : List Nat := [120779225,230838056,230822431,245835175,330822431,170935475,170935475,170935475,170935475,170935475,170935475,170935475,170935475,195935475,195935475,195935475,195935475,145850800,145857350,143275556,145826100,145826100,170888600,145826100]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c24 slv7_24 = true := by decide +kernel
private def slv7_25 : List Nat := [145850800,145850800,145779225,145779225,145850800,143244306,230838056,345819550,196013600,196013600,196013600,196013600,196013600,196013600,196013600,245835175,345819550,196013600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slv7_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) c25 slv7_25 = true := by decide +kernel
private def slg7 : List (List Nat) := [slv7_0,slv7_1,slv7_2,slv7_3,slv7_4,slv7_5,slv7_6,slv7_7,slv7_8,slv7_9,slv7_10,slv7_11,slv7_12,slv7_13,slv7_14,slv7_15,slv7_16,slv7_17,slv7_18,slv7_19,slv7_20,slv7_21,slv7_22,slv7_23,slv7_24,slv7_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slg7ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) [14,21,24]) b codes) cB slg7 = true := by
  simp only [cB,slg7,zipOK,slv7_0ok,slv7_1ok,slv7_2ok,slv7_3ok,slv7_4ok,slv7_5ok,slv7_6ok,slv7_7ok,slv7_8ok,slv7_9ok,slv7_10ok,slv7_11ok,slv7_12ok,slv7_13ok,slv7_14ok,slv7_15ok,slv7_16ok,slv7_17ok,slv7_18ok,slv7_19ok,slv7_20ok,slv7_21ok,slv7_22ok,slv7_23ok,slv7_24ok,slv7_25ok,Bool.true_and]
private def slg : List (List (List Nat)) := [slg0,slg1,slg2,slg3,slg4,slg5,slg6,slg7]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem slgrid : zipOK (fun a g => zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode a b x) a) b codes) cB g) rS slg = true := by
  simp only [rS,slg,zipOK,slg0ok,slg1ok,slg2ok,slg3ok,slg4ok,slg5ok,slg6ok,slg7ok,Bool.true_and]
private def lsv0_0 : List Nat := [244263325,247388325,245825825,247388325,242697700,242932425,247385200,70935475,241540956,247790956,247790956,132341106,132341106,247794081,247794081,133903606,133903606,247712556,246146931,130775556,243025056,243021931,66244700,72494700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r0 lsv0_0 = true := by decide +kernel
private def lsv0_1 : List Nat := [69372975,244263325,247388325,72497825,70935475,245825825,247388325,242932425,242697700,242932425,247385200,70935475,244263325,247388325,245825825,247388325,242697700,242932425,247385200,70935475,244263325,244263325,244263325,244263325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r1 lsv0_1 = true := by decide +kernel
private def lsv0_2 : List Nat := [245825825,247388325,248950825,245825825,247388325,241135200,241135200,241135200,241135200,247712556,249275056,241369925,66244700,241135200,247712556,241369925,242697700,247385200,248947700,69372975,69372825,247388325,248950825,247385200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r2 lsv0_2 = true := by decide +kernel
private def lsv0_3 : List Nat := [70935475,247388325,244263325,247388325,245825825,247388325,242697700,247712556,242932425,242697700,247712556,242932425,247385200,69372975,247388325,247385200,70935475,247388325,239896931,243021931,239804300,239804300,246146931,249271931]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r3 lsv0_3 = true := by decide +kernel
private def lsv0_4 : List Nat := [239804300,239804300,239804300,239804300,246146931,243025056,249275056,249275056,244669081,247712556,246146931,241540956,239804300,241540956,239804300,239804300,239804300,241462556,239804300,246146936,239804300,239804300,247790956,247790956]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r4 lsv0_4 = true := by decide +kernel
private def lsv0_5 : List Nat := [132341106,132341106,247794081,247794081,133903606,133903606,247712556,246146931,243021931,243025056,243021931,243021936,243025061,243021931,130775556,243025056,243021931,72107215,72497840,243021931,246146931,239896931,239896931,239896931]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r5 lsv0_5 = true := by decide +kernel
private def lsv0_6 : List Nat := [69372825,69372825,245825825,248950825,72497825,70935475,245825825,66244700,66244700,127647431,66244700,66244700,241369925,241135200,239896931,70935485,242697700,248947700,69372825,248950825,247385200,70935475,69372825,70935475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r6 lsv0_6 = true := by decide +kernel
private def lsv0_7 : List Nat := [72494700,69372975,244263325,247388325,72497825,70935475,245825825,247388325,242932425,242697700,239896931,239896936,242932425,242932425,242932425,242697700,239896931,239896936,242932425,242932425,247385200,70935475,70935475,66244700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r7 lsv0_7 = true := by decide +kernel
private def lsv0_8 : List Nat := [241135200,69372825,247385200,244263325,247388325,245825825,247388325,242697700,242932425,247385200,70935475,244263325,244263325,244263325,244263325,245825825,247388325,248950825,245825825,247388325,243021931,242929300,242929300,246146931]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r8 lsv0_8 = true := by decide +kernel
private def lsv0_9 : List Nat := [249271931,242929300,242929300,242929300,242929300,246146931,243021931,243021931,69372825,69372825,245825825,248950825,72497825,70935475,245825825,67256910,66244700,66244700,66244700,67256910,66244700,67260035,67260035,67256910]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r9 lsv0_9 = true := by decide +kernel
private def lsv0_10 : List Nat := [244263345,66244700,244669081,132341106,132341106,66244700,244669081,247794081,247794081,133903606,133903606,243025056,249275056,249275056,244669081,247712556,246146931,241135200,243025056,66244700,243025056,243025056,130772431,241135200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r10 lsv0_10 = true := by decide +kernel
private def lsv0_11 : List Nat := [243025061,66244700,243025061,241135200,66244700,130772431,243025056,241135200,241135200,243021931,70935485,66244700,241135200,241540956,241540956,241540956,67256910,241540956,244263325,69372825,244263325,69372975,244263325,69372825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r11 lsv0_11 = true := by decide +kernel
private def lsv0_12 : List Nat := [244263325,245825825,247388325,248950825,72497825,70935475,245825825,247388325,242697700,242697700,242697700,242929300,242697700,241462556,246146936,241540956,249271936,242697700,242929300,242697700,242929300,242929300,241462556,242697700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r12 lsv0_12 = true := by decide +kernel
private def lsv0_13 : List Nat := [242697700,242929300,246146936,248947700,69372825,248950825,247385200,70935475,69372825,247385200,244263325,244263325,244263325,244263325,245825825,247388325,248950825,245825825,247388325,242697700,242697700,249275056,242929300,242697700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r13 lsv0_13 = true := by decide +kernel
private def lsv0_14 : List Nat := [242929300,248947700,69372825,248950825,247385200,70935475,247790956,247790956,132341106,132341106,247794081,247794081,133903606,133903606,72494700,69372975,244263325,247388325,72497825,70935475,245825825,247388325,244263325,247388325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r14 lsv0_14 = true := by decide +kernel
private def lsv0_15 : List Nat := [245825825,247388325,247790956,72494700,247790956,72494700,67256910,72494700,247790956,67256910,67260035,244263325,244263325,244263325,247790956,247790956,0,67260035,244263325,244263325,244263325,69372975,69372975,67256910]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r15 lsv0_15 = true := by decide +kernel
private def lsv0_16 : List Nat := [0,244263325,69372975,247790956,244263325,244263325,244263325,247388325,72494700,242240686,242243811,245825825,245825825,247388325,247388325,132341106,132341106,247388325,247388325,72494700,132341106,247388325,247388325,248950825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r16 lsv0_16 = true := by decide +kernel
private def lsv0_17 : List Nat := [248950825,245825825,247388325,247388325,247388325,248950825,247794081,72497825,0,72497825,247794081,134529743,67261912,245825825,245825825,245825825,70935475,70935475,242240686,134920368,245825825,70935475,247794081,245825825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r17 lsv0_17 = true := by decide +kernel
private def lsv0_18 : List Nat := [245825825,245825825,247388325,133903606,133903606,247388325,247388325,72497825,133903606,247388325,247388325,248950825,248950825,247388325,247388325,248950825,243021931,243025056,242697700,242697700,243021931,243021936,243021936,243025061]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r18 lsv0_18 = true := by decide +kernel
private def lsv0_19 : List Nat := [243021931,134529743,243025056,242697700,242697700,243021931,243021936,134529518,68040667,243021931,242697700,246146931,242697700,242932425,242697700,242932425,249275056,242932425,242697700,242697700,247712556,246146931,246146936,249271931]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r19 lsv0_19 = true := by decide +kernel
private def lsv0_20 : List Nat := [249275056,247790956,249271936,249275056,242932425,242697700,242932425,242932425,242932425,132341106,249275061,242932425,242932425,242697700,242932425,242932425,249275056,242932425,247712556,242932425,242697700,242697700,242932425,242932425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r20 lsv0_20 = true := by decide +kernel
private def lsv0_21 : List Nat := [247712556,249275056,242697700,242932425,247712556,242697700,242697700,242697700,246146931,246146936,249271931,249275056,247794081,249271936,249275056,242932425,246146931,242932425,242932425,242932425,246146931,242932425,242932425,246146936]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r21 lsv0_21 = true := by decide +kernel
private def lsv0_22 : List Nat := [133903606,74290667,242932425,246146936,242932425,242932425,249275056,242932425,247385200,70935475,247385200,243021931,243025056,243021931,72494700,243025056,248947700,248947700,130775556,243025056,243021931,69372975,243021931,130775556]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r22 lsv0_22 = true := by decide +kernel
private def lsv0_23 : List Nat := [69372975,243021936,69372975,247385200,243021936,243025061,243021936,72494700,243025061,248950825,248950825,247385200,243021931,243021931,72494700,248950825,130775556,243025056,247385200,247385200,130775556,130775556,247385200,247385200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r23 lsv0_23 = true := by decide +kernel
private def lsv0_24 : List Nat := [72497825,243025056,247385200,247385200,248947700,248947700,72107215,68043162,243021931,243021931,70935475,70935475,70935475,243021931,70935475,70935475,70935485,130775556,70935485,70935475,243021936,70935475,134529743,72497825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r24 lsv0_24 = true := by decide +kernel
private def lsv0_25 : List Nat := [68043162,248950825,248950825,243021931,72497825,248950825,69372975,72494700,247385200,247385200,248947700,246146931,70935475,249275056,70935475,246146931,72497825,248950825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv0_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) r25 lsv0_25 = true := by decide +kernel
private def lsg0 : List (List Nat) := [lsv0_0,lsv0_1,lsv0_2,lsv0_3,lsv0_4,lsv0_5,lsv0_6,lsv0_7,lsv0_8,lsv0_9,lsv0_10,lsv0_11,lsv0_12,lsv0_13,lsv0_14,lsv0_15,lsv0_16,lsv0_17,lsv0_18,lsv0_19,lsv0_20,lsv0_21,lsv0_22,lsv0_23,lsv0_24,lsv0_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg0ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,10,19]) b codes) rB lsg0 = true := by
  simp only [rB,lsg0,zipOK,lsv0_0ok,lsv0_1ok,lsv0_2ok,lsv0_3ok,lsv0_4ok,lsv0_5ok,lsv0_6ok,lsv0_7ok,lsv0_8ok,lsv0_9ok,lsv0_10ok,lsv0_11ok,lsv0_12ok,lsv0_13ok,lsv0_14ok,lsv0_15ok,lsv0_16ok,lsv0_17ok,lsv0_18ok,lsv0_19ok,lsv0_20ok,lsv0_21ok,lsv0_22ok,lsv0_23ok,lsv0_24ok,lsv0_25ok,Bool.true_and]
private def lsv1_0 : List Nat := [144263350,147388350,145825850,147388350,142854300,142854300,72482200,70919850,229040956,235290956,235290956,144841106,144841106,235294081,235294081,146403606,146403606,147728181,146162556,143275556,143040681,143037556,66229075,72479075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r0 lsv1_0 = true := by decide +kernel
private def lsv1_1 : List Nat := [69357350,144263350,147388350,72482200,70919850,145825850,147388350,142854300,142854300,142854300,72482200,70919850,144263350,147388350,145825850,147388350,142854300,142854300,72482200,70919850,144263350,144263350,144263350,144263350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r1 lsv1_1 = true := by decide +kernel
private def lsv1_2 : List Nat := [145825850,147388350,148950850,145825850,147388350,141478181,66229075,141291800,66229075,147728181,149290681,141291800,66229075,141291800,147728181,141291800,141478181,141478181,141478181,69357350,69357200,147388350,148950850,72482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r2 lsv1_2 = true := by decide +kernel
private def lsv1_3 : List Nat := [70919850,147388350,144263350,147388350,145825850,147388350,142854300,147728181,142854300,142854300,147728181,142854300,72479075,69357350,147388350,72482200,70919850,147388350,139912556,143037556,139726175,139726175,146162556,149287556]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r3 lsv1_3 = true := by decide +kernel
private def lsv1_4 : List Nat := [139726175,139726175,139726175,139726175,146162556,143040681,149290681,149290681,232169081,147728181,146162556,229040956,139726175,229040956,139726175,139726175,139726175,141478181,139726175,146162561,139726175,139726175,235290956,235290956]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r4 lsv1_4 = true := by decide +kernel
private def lsv1_5 : List Nat := [144841106,144841106,235294081,235294081,146403606,146403606,147728181,146162556,143037556,143040681,143037556,143037561,143040686,143037556,143275556,143040681,143037556,72107217,143040691,143037556,146162556,139912556,139912556,139912556]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r5 lsv1_5 = true := by decide +kernel
private def lsv1_6 : List Nat := [69357200,69357200,145825850,148950850,72482200,70919850,145825850,66229075,66229075,140147431,66229075,66229075,141291800,141291800,139912556,70919860,139912561,139912561,69357200,148950850,72482200,70919850,69357200,70919850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r6 lsv1_6 = true := by decide +kernel
private def lsv1_7 : List Nat := [72479075,69357350,144263350,147388350,72482200,70919850,145825850,147388350,142854300,142854300,139912556,139912561,142854300,142854300,142854300,142854300,139912556,139912561,142854300,142854300,72482200,70919850,70919850,66229075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r7 lsv1_7 = true := by decide +kernel
private def lsv1_8 : List Nat := [141291800,69357200,72482200,144263350,147388350,145825850,147388350,142854300,142854300,72482200,70919850,144263350,144263350,144263350,144263350,145825850,147388350,148950850,145825850,147388350,143037556,142851175,142851175,146162556]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r8 lsv1_8 = true := by decide +kernel
private def lsv1_9 : List Nat := [149287556,142851175,142851175,142851175,142851175,146162556,143037556,143037556,69357200,69357200,145825850,148950850,72482200,70919850,145825850,67241285,66229075,66229075,66229075,67241285,66229075,67244410,67244410,67241285]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r9 lsv1_9 = true := by decide +kernel
private def lsv1_10 : List Nat := [144263370,66229075,232169081,144841106,144841106,66229075,232169081,235294081,235294081,146403606,146403606,143040681,149290681,149290681,232169081,147728181,146162556,66229075,143040681,66229075,143040681,143040681,143272431,66229075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r10 lsv1_10 = true := by decide +kernel
private def lsv1_11 : List Nat := [143040686,66229075,143040686,66229075,66229075,143272431,143040681,70529235,143040681,143037556,70919860,66229075,147728181,229040956,229040956,229040956,67241285,229040956,144263350,69357200,144263350,69357350,144263350,69357200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r11 lsv1_11 = true := by decide +kernel
private def lsv1_12 : List Nat := [144263350,145825850,147388350,148950850,72482200,70919850,145825850,147388350,143037561,142851175,142851175,142851175,142851175,141478181,146162561,229040956,149287561,142851175,142851175,142851175,142851175,142851175,141478181,142851175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r12 lsv1_12 = true := by decide +kernel
private def lsv1_13 : List Nat := [142851175,142851175,146162561,143037561,69357200,148950850,72482200,70919850,69357200,72482200,144263350,144263350,144263350,144263350,145825850,147388350,148950850,145825850,147388350,143040681,142851175,149290681,142851175,142851175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r13 lsv1_13 = true := by decide +kernel
private def lsv1_14 : List Nat := [142851175,143040681,69357200,148950850,72482200,70919850,235290956,235290956,144841106,144841106,235294081,235294081,146403606,146403606,72479075,69357350,144263350,147388350,72482200,70919850,145825850,147388350,144263350,147388350]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r14 lsv1_14 = true := by decide +kernel
private def lsv1_15 : List Nat := [145825850,147388350,235290956,72479075,235290956,72479075,67241285,72479075,235290956,67241285,67244410,144263350,144263350,144263350,235290956,235290956,0,67244410,144263350,144263350,144263350,69357350,69357350,67241285]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r15 lsv1_15 = true := by decide +kernel
private def lsv1_16 : List Nat := [0,144263350,69357350,235290956,144263350,144263350,144263350,147388350,72479075,142256311,142259436,145825850,145825850,147388350,147388350,144841106,144841106,147388350,147388350,72479075,144841106,147388350,147388350,148950850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r16 lsv1_16 = true := by decide +kernel
private def lsv1_17 : List Nat := [148950850,145825850,147388350,147388350,147388350,148950850,235294081,72482200,0,72482200,235294081,147029743,67261912,145825850,145825850,145825850,70919850,70919850,142256311,147420368,145825850,70919850,235294081,145825850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r17 lsv1_17 = true := by decide +kernel
private def lsv1_18 : List Nat := [145825850,145825850,147388350,146403606,146403606,147388350,147388350,72482200,146403606,147388350,147388350,148950850,148950850,147388350,147388350,148950850,143037556,143040681,143037561,143040681,143037556,143037561,143037561,143040686]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r18 lsv1_18 = true := by decide +kernel
private def lsv1_19 : List Nat := [143037556,147029743,143040681,147810993,143040681,143037556,143037561,147029618,143040691,143037556,147728181,146162556,142854300,142854300,142854300,142854300,149290681,142854300,142854300,142854300,147728181,146162556,146162561,149287556]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r19 lsv1_19 = true := by decide +kernel
private def lsv1_20 : List Nat := [149290681,235290956,149287561,149290681,142854300,142854300,142854300,142854300,142854300,144841106,149290686,142854300,142854300,142854300,142854300,142854300,149290681,142854300,147728181,142854300,142854300,142854300,142854300,142854300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r20 lsv1_20 = true := by decide +kernel
private def lsv1_21 : List Nat := [147728181,149290681,142854300,142854300,147728181,142854300,142854300,142854300,146162556,146162561,149287556,149290681,235294081,149287561,149290681,142854300,146162556,142854300,142854300,142854300,146162556,142854300,142854300,146162561]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r21 lsv1_21 = true := by decide +kernel
private def lsv1_22 : List Nat := [146403606,149290691,142854300,146162561,142854300,142854300,149290681,142854300,72482200,70919850,72479075,143037556,143040681,143037556,72479075,143040681,143037561,143040681,143275556,143040681,143037556,69357350,143037556,143275556]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r22 lsv1_22 = true := by decide +kernel
private def lsv1_23 : List Nat := [69357350,143037561,69357350,72479075,143037561,143040686,143037561,72479075,143040686,148950850,148950850,72479075,143037556,143037556,72479075,148950850,143275556,143040681,72482200,72482200,143275556,143275556,70529235,143040681]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r23 lsv1_23 = true := by decide +kernel
private def lsv1_24 : List Nat := [72482200,143040681,72482200,72482200,147810993,143040681,72107217,68043162,143037556,143037556,70919850,70919850,70919850,143037556,70919850,70919850,70919860,143275556,70919860,70919850,143037561,70919850,147029743,72482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r24 lsv1_24 = true := by decide +kernel
private def lsv1_25 : List Nat := [68043162,148950850,148950850,143037556,72482200,148950850,69357350,72479075,147728181,72482200,147728181,146162556,70919850,149290681,70919850,146162556,72482200,148950850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv1_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) r25 lsv1_25 = true := by decide +kernel
private def lsg1 : List (List Nat) := [lsv1_0,lsv1_1,lsv1_2,lsv1_3,lsv1_4,lsv1_5,lsv1_6,lsv1_7,lsv1_8,lsv1_9,lsv1_10,lsv1_11,lsv1_12,lsv1_13,lsv1_14,lsv1_15,lsv1_16,lsv1_17,lsv1_18,lsv1_19,lsv1_20,lsv1_21,lsv1_22,lsv1_23,lsv1_24,lsv1_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg1ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [5,11,18]) b codes) rB lsg1 = true := by
  simp only [rB,lsg1,zipOK,lsv1_0ok,lsv1_1ok,lsv1_2ok,lsv1_3ok,lsv1_4ok,lsv1_5ok,lsv1_6ok,lsv1_7ok,lsv1_8ok,lsv1_9ok,lsv1_10ok,lsv1_11ok,lsv1_12ok,lsv1_13ok,lsv1_14ok,lsv1_15ok,lsv1_16ok,lsv1_17ok,lsv1_18ok,lsv1_19ok,lsv1_20ok,lsv1_21ok,lsv1_22ok,lsv1_23ok,lsv1_24ok,lsv1_25ok,Bool.true_and]
private def lsv2_0 : List Nat := [119451100,247322825,121013600,247325950,242713300,242710175,247400800,245835175,79134706,85384706,247700081,82262981,244575081,85387831,247700081,83825481,246137581,247696956,83825481,243322431,243009456,243322431,241072825,247322825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r0 lsv2_0 = true := by decide +kernel
private def lsv2_1 : List Nat := [119451100,119451100,247322825,247325950,121013600,121013600,247325950,117885550,242713300,242710175,247400800,245835175,119451100,247322825,121013600,247325950,242713300,242710175,247400800,245835175,244575081,244200950,119451100,244200950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r1 lsv2_1 = true := by decide +kernel
private def lsv2_2 : List Nat := [244575081,244575081,244575081,121013600,247325950,241150800,241150800,241150800,241150800,247700081,249262581,116323050,241072825,241150800,247700081,116323050,242713300,247400800,248963300,119451100,244200950,247400800,248963300,247400800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r2 lsv2_2 = true := by decide +kernel
private def lsv2_3 : List Nat := [121013600,247400800,119451100,247322825,121013600,247325950,242713300,247700081,117885550,242713300,247700081,117885550,247400800,119451100,247400800,247400800,121013600,247400800,239585175,239585175,239585175,239585175,246137581,249262581]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r3 lsv2_3 = true := by decide +kernel
private def lsv2_4 : List Nat := [114757425,114757425,114757425,239585175,246137581,243009456,249259456,249262581,82262831,247696956,83825481,79134706,114757425,79134706,114757425,114757425,114757425,241446956,239585175,239585185,114757425,239585175,85384706,247700081]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r4 lsv2_4 = true := by decide +kernel
private def lsv2_5 : List Nat := [82262981,244575081,85387831,247700081,83825481,246137581,247696956,83825481,239585175,243009456,243322431,239585175,239585185,239585175,243322431,243009456,243322431,239585175,239585185,239585175,239585175,242710175,245835175,248960175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r5 lsv2_5 = true := by decide +kernel
private def lsv2_6 : List Nat := [244200950,244200950,245835175,248960175,247325950,245835175,245835175,241072825,241072825,240194306,241072825,241072825,116323050,241150800,240194306,245835185,242713300,248963300,244200950,248963300,247400800,245835175,244200950,245835175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r6 lsv2_6 = true := by decide +kernel
private def lsv2_7 : List Nat := [247322825,119451100,119451100,247322825,247325950,121013600,121013600,247325950,242710175,242713300,242710185,242713310,242710175,242710175,117885550,242713300,84606591,117885565,242710175,242710175,247400800,245835175,245835175,241072825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r7 lsv2_7 = true := by decide +kernel
private def lsv2_8 : List Nat := [241150800,244200950,247400800,119451100,247322825,121013600,247325950,242713300,242710175,247400800,245835175,244575081,244200950,119451100,244200950,244575081,244575081,244575081,121013600,247325950,242710175,242710175,242710175,246137581]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r8 lsv2_8 = true := by decide +kernel
private def lsv2_9 : List Nat := [249262581,117882425,117882425,117882425,242710175,246137581,245835175,248960175,244200950,244200950,245835175,248960175,247325950,245835175,245835175,117256910,241072825,241072825,241072825,117256910,241072825,244575081,246137581,247700081]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r9 lsv2_9 = true := by decide +kernel
private def lsv2_10 : List Nat := [249262581,241072825,244575081,82262981,244575081,241072825,244575081,85387831,247700081,83825481,246137581,243009456,249259456,249262581,82262831,247696956,83825481,241150800,243009456,241072825,243009456,243009456,243319306,241150800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r10 lsv2_10 = true := by decide +kernel
private def lsv2_11 : List Nat := [245835185,241072825,248960185,241150800,241072825,243319306,243009456,241150800,241150800,243319306,245835185,241072825,241150800,79134706,79134706,79134706,117256910,79134706,117256910,244200950,244200950,119451100,119451100,244200950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r11 lsv2_11 = true := by decide +kernel
private def lsv2_12 : List Nat := [244200950,79837636,117256910,244575096,247325950,121013600,121013600,247325950,242713300,242713300,242713300,117882425,242713300,241446956,242713310,79134706,242713310,242713300,117882425,242713300,117882425,117882425,241446956,242713300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r12 lsv2_12 = true := by decide +kernel
private def lsv2_13 : List Nat := [242713300,242710175,242710185,248963300,244200950,248963300,247400800,245835175,244200950,247400800,244575081,244200950,119451100,244200950,244575081,244575081,244575081,121013600,247325950,242713300,242713300,249262581,117882425,242713300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r13 lsv2_13 = true := by decide +kernel
private def lsv2_14 : List Nat := [242710175,248963300,244200950,248963300,247400800,245835175,85384706,247700081,82262981,244575081,85387831,247700081,83825481,246137581,247322825,119451100,119451100,247322825,247325950,121013600,121013600,247325950,119451100,247322825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r14 lsv2_14 = true := by decide +kernel
private def lsv2_15 : List Nat := [121013600,247325950,85384706,247322825,85384706,247322825,117256910,247322825,85384706,117256910,244575081,117256910,244575081,247700081,85384706,247700081,242319560,246137581,242322685,246137581,247700081,119451100,119451100,247700081]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r15 lsv2_15 = true := by decide +kernel
private def lsv2_16 : List Nat := [249262581,119451100,119451100,247700081,119451100,119451100,119451100,247322825,247322825,0,244575081,79837636,244575081,247322825,247322825,82262981,82262981,117256910,244575081,247322825,244575081,247322825,247322825,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r16 lsv2_16 = true := by decide +kernel
private def lsv2_17 : List Nat := [244575081,247700081,247322825,247700081,247322825,247700081,85387831,247325950,0,247325950,85387831,121951618,246137581,79840137,246137581,247700081,121013600,121013600,247700081,249262581,121013600,121013600,247700081,121013600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r17 lsv2_17 = true := by decide +kernel
private def lsv2_18 : List Nat := [121013600,121013600,247325950,83825481,83825481,242319560,246137581,247325950,246137581,247325950,247325950,122732868,246137581,247700081,247325950,247700081,242710175,243009456,242713300,242713300,242710185,242713310,242710175,242710185]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r18 lsv2_18 = true := by decide +kernel
private def lsv2_19 : List Nat := [242710175,121951618,243009456,242713300,242713300,121951293,80228892,242710175,242710185,242710175,242713300,242710175,242713300,242710175,242713300,242710175,249259456,117885550,242713300,242713300,247696956,242710185,242713310,242710185]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r19 lsv2_19 = true := by decide +kernel
private def lsv2_20 : List Nat := [249262581,85384706,242713310,249262581,117885550,242713300,242710175,117885550,242710175,82262981,242710185,117885550,117885550,242713300,242710175,242710175,249262581,117885550,247696956,117885550,242713300,242713300,117885550,117885550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r20 lsv2_20 = true := by decide +kernel
private def lsv2_21 : List Nat := [247696956,249259456,242713300,117885550,247696956,242713300,242713300,242713300,84606591,80230762,121951618,249262581,85387831,80230762,249262581,242710175,83825481,242710175,242710175,117885550,83825481,242710175,242710175,242710185]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r21 lsv2_21 = true := by decide +kernel
private def lsv2_22 : List Nat := [83825481,242710185,117885550,83825486,117885550,242710175,249262581,117885550,247400800,245835175,247400800,245835175,243009456,248960175,247322825,243009456,248963300,248963300,243322431,243009456,243322431,119451100,243322431,243322431]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r22 lsv2_22 = true := by decide +kernel
private def lsv2_23 : List Nat := [119451100,248963310,119451100,247400800,245835175,245835185,248960175,247322825,248960185,248963300,248963300,247400800,245835175,248960175,247322825,248963300,243322431,243009456,247400800,247400800,243322431,243322431,247400800,247400800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r23 lsv2_23 = true := by decide +kernel
private def lsv2_24 : List Nat := [247325950,243009456,247400800,247400800,248963300,248963300,245835175,245835185,245835175,243322431,245835175,245835175,121013600,243322431,245835175,245835175,245835185,243322431,245835185,121013600,86478892,121013600,248960175,247325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r24 lsv2_24 = true := by decide +kernel
private def lsv2_25 : List Nat := [248960185,248963300,248963300,248960175,247325950,248963300,119451100,247322825,247400800,247400800,248963300,245835175,245835175,249262581,121013600,248960175,247325950,248963300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv2_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) r25 lsv2_25 = true := by decide +kernel
private def lsg2 : List (List Nat) := [lsv2_0,lsv2_1,lsv2_2,lsv2_3,lsv2_4,lsv2_5,lsv2_6,lsv2_7,lsv2_8,lsv2_9,lsv2_10,lsv2_11,lsv2_12,lsv2_13,lsv2_14,lsv2_15,lsv2_16,lsv2_17,lsv2_18,lsv2_19,lsv2_20,lsv2_21,lsv2_22,lsv2_23,lsv2_24,lsv2_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg2ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,9,19]) b codes) rB lsg2 = true := by
  simp only [rB,lsg2,zipOK,lsv2_0ok,lsv2_1ok,lsv2_2ok,lsv2_3ok,lsv2_4ok,lsv2_5ok,lsv2_6ok,lsv2_7ok,lsv2_8ok,lsv2_9ok,lsv2_10ok,lsv2_11ok,lsv2_12ok,lsv2_13ok,lsv2_14ok,lsv2_15ok,lsv2_16ok,lsv2_17ok,lsv2_18ok,lsv2_19ok,lsv2_20ok,lsv2_21ok,lsv2_22ok,lsv2_23ok,lsv2_24ok,lsv2_25ok,Bool.true_and]
private def lsv3_0 : List Nat := [144451100,222322825,146013600,222325950,142728925,142725800,147416425,145850800,79119081,85369081,147700106,82247356,144575106,85372206,147700106,83809856,146137606,85372206,83809856,143244306,143244306,143244306,216072825,222322825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r0 lsv3_0 = true := by decide +kernel
private def lsv3_1 : List Nat := [144451100,144451100,222322825,222325950,146013600,146013600,222325950,142885550,142728925,142725800,147416425,145850800,144451100,222322825,146013600,222325950,142728925,142725800,147416425,145850800,144575106,219200950,144451100,219200950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r1 lsv3_1 = true := by decide +kernel
private def lsv3_2 : List Nat := [144575106,144575106,144575106,146013600,222325950,141166425,141166425,141166425,141166425,147700106,149262606,141323050,216072825,141166425,147700106,141323050,142728925,147416425,148978925,144451100,219200950,147416425,148978925,147416425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r2 lsv3_2 = true := by decide +kernel
private def lsv3_3 : List Nat := [146013600,147416425,144451100,222322825,146013600,222325950,142728925,147700106,142885550,142728925,147700106,142885550,147416425,144451100,147416425,147416425,146013600,147416425,139600800,139600800,139600800,139600800,146137606,149262606]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r3 lsv3_3 = true := by decide +kernel
private def lsv3_4 : List Nat := [139757425,139757425,139757425,139600800,146137606,139600810,139600810,149262606,82247206,85372206,83809856,79119081,139757425,79119081,139757425,139757425,139757425,141681806,139600800,139600810,139757425,139600800,85369081,147700106]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r4 lsv3_4 = true := by decide +kernel
private def lsv3_5 : List Nat := [82247356,144575106,85372206,147700106,83809856,146137606,85372206,83809856,139600800,143244306,143244306,139600800,139600810,139600800,143244306,143244306,143244306,139600800,139600810,139600800,139600800,142725800,145850800,148975800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r5 lsv3_5 = true := by decide +kernel
private def lsv3_6 : List Nat := [219200950,219200950,145850800,148975800,222325950,145850800,145850800,216072825,216072825,140116181,216072825,216072825,141323050,141166425,140116181,145850810,142728925,148978925,219200950,148978925,147416425,145850800,219200950,145850800]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r6 lsv3_6 = true := by decide +kernel
private def lsv3_7 : List Nat := [222322825,144451100,144451100,222322825,222325950,146013600,146013600,222325950,142725800,142728925,142725810,142728935,142725800,142725800,142885550,142728925,84606592,142728940,142725800,142725800,147416425,145850800,145850800,216072825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r7 lsv3_7 = true := by decide +kernel
private def lsv3_8 : List Nat := [141166425,219200950,147416425,144451100,222322825,146013600,222325950,142728925,142725800,147416425,145850800,144575106,219200950,144451100,219200950,144575106,144575106,144575106,146013600,222325950,142725800,142725800,142725800,146137606]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r8 lsv3_8 = true := by decide +kernel
private def lsv3_9 : List Nat := [149262606,142882425,142882425,142882425,142725800,146137606,145850800,148975800,219200950,219200950,145850800,148975800,222325950,145850800,145850800,217241285,216072825,216072825,216072825,217241285,216072825,144575106,146137606,147700106]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r9 lsv3_9 = true := by decide +kernel
private def lsv3_10 : List Nat := [149262606,216072825,144575106,82247356,144575106,216072825,144575106,85372206,147700106,83809856,146137606,142725810,142725810,149262606,82247206,85372206,83809856,141166425,143241181,216072825,143241181,143241181,143241181,141166425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r10 lsv3_10 = true := by decide +kernel
private def lsv3_11 : List Nat := [145850810,216072825,148975810,141166425,216072825,143241181,143241181,141166425,141166425,143241181,145850810,216072825,141166425,79119081,79119081,79119081,217241285,79119081,217241285,219200950,219200950,144451100,144451100,219200950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r11 lsv3_11 = true := by decide +kernel
private def lsv3_12 : List Nat := [219200950,79822011,217241285,144575121,222325950,146013600,146013600,222325950,142728925,142728925,142728925,142882425,142728925,79119081,142728935,79119081,142728935,142728925,142882425,142728925,142882425,142882425,83028611,142728925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r12 lsv3_12 = true := by decide +kernel
private def lsv3_13 : List Nat := [142728925,142725800,142725810,148978925,219200950,148978925,147416425,145850800,219200950,147416425,144575106,219200950,144451100,219200950,144575106,144575106,144575106,146013600,222325950,142728925,142728925,149262606,142882425,142728925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r13 lsv3_13 = true := by decide +kernel
private def lsv3_14 : List Nat := [142725800,148978925,219200950,148978925,147416425,145850800,85369081,147700106,82247356,144575106,85372206,147700106,83809856,146137606,222322825,144451100,144451100,222322825,222325950,146013600,146013600,222325950,144451100,222322825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r14 lsv3_14 = true := by decide +kernel
private def lsv3_15 : List Nat := [146013600,222325950,85369081,222322825,85369081,222322825,217241285,222322825,85369081,217241285,144575106,217241285,144575106,147700106,85369081,147700106,142335185,146137606,142338310,146137606,147700106,144451100,144451100,147700106]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r15 lsv3_15 = true := by decide +kernel
private def lsv3_16 : List Nat := [149262606,144451100,144451100,147700106,144451100,144451100,144451100,222322825,222322825,0,144575106,79822011,144575106,222322825,222322825,82247356,82247356,217241285,144575106,222322825,144575106,222322825,222322825,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r16 lsv3_16 = true := by decide +kernel
private def lsv3_17 : List Nat := [144575106,147700106,222322825,147700106,222322825,147700106,85372206,222325950,0,222325950,85372206,146951618,146137606,79840137,146137606,147700106,146013600,146013600,147700106,149262606,146013600,146013600,147700106,146013600]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r17 lsv3_17 = true := by decide +kernel
private def lsv3_18 : List Nat := [146013600,146013600,222325950,83809856,83809856,142335185,146137606,222325950,146137606,222325950,222325950,147732868,146137606,147700106,222325950,147700106,142725800,142725810,142728925,142728925,142725810,142728935,142725800,142725810]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r18 lsv3_18 = true := by decide +kernel
private def lsv3_19 : List Nat := [142725800,146951618,147342243,142728925,142728925,146951368,142728940,142725800,142725810,142725800,142728925,142725800,142728925,142725800,142728925,142725800,142725810,142885550,142728925,142728925,85369081,142725810,142728935,142725810]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r19 lsv3_19 = true := by decide +kernel
private def lsv3_20 : List Nat := [149262606,85369081,142728935,149262606,142885550,142728925,142725800,142885550,142725800,82247356,142725810,142885550,142885550,142728925,142725800,142725800,149262606,142885550,85372206,142885550,142728925,142728925,142885550,142885550]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r20 lsv3_20 = true := by decide +kernel
private def lsv3_21 : List Nat := [83028611,147342243,142728925,142885550,85372206,142728925,142728925,142728925,84606592,80230762,146951618,149262606,85372206,80230762,149262606,142725800,83809856,142725800,142725800,142885550,83809856,142725800,142725800,142725810]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r21 lsv3_21 = true := by decide +kernel
private def lsv3_22 : List Nat := [83809856,142725810,142885550,83809861,142885550,142725800,149262606,142885550,147416425,145850800,147416425,145850800,143244306,148975800,222322825,143244306,148978925,148978925,143244306,143244306,143244306,144451100,143244306,143244306]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r22 lsv3_22 = true := by decide +kernel
private def lsv3_23 : List Nat := [144451100,148978935,144451100,147416425,145850800,145850810,148975800,222322825,148975810,148978925,148978925,147416425,145850800,148975800,222322825,148978925,143244306,143244306,147416425,147416425,143244306,143244306,147416425,147416425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r23 lsv3_23 = true := by decide +kernel
private def lsv3_24 : List Nat := [222325950,143244306,147416425,147416425,148978925,148978925,145850800,145850810,145850800,143244306,145850800,145850800,146013600,143244306,145850800,145850800,145850810,143244306,145850810,146013600,148978940,146013600,148975800,222325950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r24 lsv3_24 = true := by decide +kernel
private def lsv3_25 : List Nat := [148975810,148978925,148978925,148975800,222325950,148978925,144451100,222322825,147416425,147416425,148978925,145850800,145850800,149262606,146013600,148975800,222325950,148978925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv3_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) r25 lsv3_25 = true := by decide +kernel
private def lsg3 : List (List Nat) := [lsv3_0,lsv3_1,lsv3_2,lsv3_3,lsv3_4,lsv3_5,lsv3_6,lsv3_7,lsv3_8,lsv3_9,lsv3_10,lsv3_11,lsv3_12,lsv3_13,lsv3_14,lsv3_15,lsv3_16,lsv3_17,lsv3_18,lsv3_19,lsv3_20,lsv3_21,lsv3_22,lsv3_23,lsv3_24,lsv3_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg3ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [6,11,17]) b codes) rB lsg3 = true := by
  simp only [rB,lsg3,zipOK,lsv3_0ok,lsv3_1ok,lsv3_2ok,lsv3_3ok,lsv3_4ok,lsv3_5ok,lsv3_6ok,lsv3_7ok,lsv3_8ok,lsv3_9ok,lsv3_10ok,lsv3_11ok,lsv3_12ok,lsv3_13ok,lsv3_14ok,lsv3_15ok,lsv3_16ok,lsv3_17ok,lsv3_18ok,lsv3_19ok,lsv3_20ok,lsv3_21ok,lsv3_22ok,lsv3_23ok,lsv3_24ok,lsv3_25ok,Bool.true_and]
private def lsv4_0 : List Nat := [94278975,97403975,95841475,97403975,117854300,117854300,97482200,95919850,91634706,97884706,97731331,94762981,94606331,97887831,97731331,96325481,96168831,97728206,96325481,230822431,93040706,230822431,91229075,97479075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r0 lsv4_0 = true := by decide +kernel
private def lsv4_1 : List Nat := [94357350,94278975,97403975,97482200,95919850,95841475,97403975,117854300,117854300,117854300,97482200,95919850,94278975,97403975,95841475,97403975,117854300,117854300,97482200,95919850,94278975,94278975,94278975,94278975]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r1 lsv4_1 = true := by decide +kernel
private def lsv4_2 : List Nat := [95841475,97403975,98966475,95841475,97403975,91478206,91229075,116291800,91229075,97731331,99293831,116291800,91229075,116291800,97731331,116291800,91478206,91478206,91478206,94357350,94357200,97403975,98966475,97482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r2 lsv4_2 = true := by decide +kernel
private def lsv4_3 : List Nat := [95919850,97403975,94278975,97403975,95841475,97403975,117854300,97731331,117854300,117854300,97731331,117854300,97479075,94357350,97403975,97482200,95919850,97403975,90696966,90854092,114726175,114726175,96168831,99293831]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r3 lsv4_3 = true := by decide +kernel
private def lsv4_4 : List Nat := [114726175,114726175,114726175,114726175,96168831,93040706,99290706,99293831,94762831,97728206,96325481,91634706,114726175,91634706,114726175,114726175,114726175,91478206,114726175,96168836,114726175,114726175,97884706,97731331]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r4 lsv4_4 = true := by decide +kernel
private def lsv4_5 : List Nat := [94762981,94606331,97887831,97731331,96325481,96168831,97728206,96325481,230822431,93040706,230822431,97028992,93040711,230822431,230822431,93040706,230822431,97028992,93040716,230822431,96325481,90696966,227694306,227694306]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r5 lsv4_5 = true := by decide +kernel
private def lsv4_6 : List Nat := [94357200,94357200,95841475,98966475,97482200,95919850,95841475,91229075,91229075,227694306,91229075,91229075,116291800,116291800,227694306,95841485,91478216,91478216,94357200,98966475,97482200,95919850,94357200,95919850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r6 lsv4_6 = true := by decide +kernel
private def lsv4_7 : List Nat := [97479075,94357350,94278975,97403975,97482200,95919850,95841475,97403975,117854300,117854300,96950091,97731341,117854300,117854300,117854300,117854300,96950091,97731341,117854300,117854300,97482200,95919850,95919850,91229075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r7 lsv4_7 = true := by decide +kernel
private def lsv4_8 : List Nat := [116291800,94357200,97482200,94278975,97403975,95841475,97403975,117854300,117854300,97482200,95919850,94278975,94278975,94278975,94278975,95841475,97403975,98966475,95841475,97403975,118794420,117851175,117851175,96168831]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r8 lsv4_8 = true := by decide +kernel
private def lsv4_9 : List Nat := [99293831,117851175,117851175,117851175,117851175,96168831,230819306,230819306,94357200,94357200,95841475,98966475,97482200,95919850,95841475,118794420,91229075,91229075,91229075,119029245,91229075,94606331,96168831,97731331]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r9 lsv4_9 = true := by decide +kernel
private def lsv4_10 : List Nat := [99293831,91229075,94606331,94762981,94606331,91229075,94606331,97887831,97731331,96325481,96168831,93040706,99290706,99293831,94762831,97728206,96325481,91229075,93040706,91229075,93040706,93040706,230819306,91229075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r10 lsv4_10 = true := by decide +kernel
private def lsv4_11 : List Nat := [95841485,91229075,98966485,91229075,91229075,230819306,93040706,95450860,93040706,230819306,95841485,91229075,97728206,91634706,91634706,91634706,118793798,91634706,94278975,94357200,94278975,94357350,94278975,94357200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r11 lsv4_11 = true := by decide +kernel
private def lsv4_12 : List Nat := [94278975,95841475,97403975,98966475,97482200,95919850,95841475,97403975,118794420,117851175,117851175,117851175,117851175,91478206,96168836,91634706,99293836,117851175,117851175,117851175,117851175,117851175,91478206,117851175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r12 lsv4_12 = true := by decide +kernel
private def lsv4_13 : List Nat := [117851175,117851175,96168836,118795048,94357200,98966475,97482200,95919850,94357200,97482200,94278975,94278975,94278975,94278975,95841475,97403975,98966475,95841475,97403975,93040706,117851175,99293831,117851175,117851175]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r13 lsv4_13 = true := by decide +kernel
private def lsv4_14 : List Nat := [117851175,93040706,94357200,98966475,97482200,95919850,97884706,97731331,94762981,94606331,97887831,97731331,96325481,96168831,97479075,94357350,94278975,97403975,97482200,95919850,95841475,97403975,94278975,97403975]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r14 lsv4_14 = true := by decide +kernel
private def lsv4_15 : List Nat := [95841475,97403975,97884706,97479075,97884706,97479075,0,97479075,97884706,0,94606331,94278975,94278975,94278975,97884706,97731331,0,96168831,94278975,94278975,94278975,94357350,94357350,97731331]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r15 lsv4_15 = true := by decide +kernel
private def lsv4_16 : List Nat := [99293831,94278975,94357350,97731331,94278975,94278975,94278975,97403975,97479075,0,94606331,95841475,95841475,97403975,97403975,94762981,94762981,97403975,97403975,97479075,94606331,97403975,97403975,98966475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r16 lsv4_16 = true := by decide +kernel
private def lsv4_17 : List Nat := [98966475,95841475,97403975,97403975,97403975,98966475,97887831,97482200,0,97482200,97887831,0,96168831,95841475,95841475,95841475,95919850,95919850,97731331,99293831,95841475,95919850,97731331,95841475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r17 lsv4_17 = true := by decide +kernel
private def lsv4_18 : List Nat := [95841475,95841475,97403975,96325481,96325481,97403975,97403975,97482200,96168831,97403975,97403975,98966475,98966475,97403975,97403975,98966475,0,93040706,119029245,93040706,121951293,122732543,234497649,93040711]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r18 lsv4_18 = true := by decide +kernel
private def lsv4_19 : List Nat := [121951293,0,93040706,120591745,93040706,121951293,122732543,234498274,93040716,121951293,97728206,96325481,117854300,117854300,117854300,117854300,99290706,117854300,117854300,117854300,97728206,96946966,97728216,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r19 lsv4_19 = true := by decide +kernel
private def lsv4_20 : List Nat := [99293831,97884706,117885568,99293831,117854300,117854300,117854300,117854300,117854300,94762981,99290711,117854300,117854300,117854300,117854300,117854300,99293831,117854300,97728206,117854300,117854300,117854300,117854300,117854300]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r20 lsv4_20 = true := by decide +kernel
private def lsv4_21 : List Nat := [97728206,99290706,117854300,117854300,97728206,117854300,117854300,117854300,96946966,97728216,0,99293831,97887831,117885568,99293831,117854300,96325481,117854300,117854300,117854300,96325481,117854300,117854300,96325486]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r21 lsv4_21 = true := by decide +kernel
private def lsv4_22 : List Nat := [96325481,99290716,117854300,96325486,117854300,117854300,99293831,117854300,97482200,95919850,97479075,230822431,93040706,230822431,97479075,93040706,0,93040706,230822431,93040706,230822431,94357350,230822431,230822431]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r22 lsv4_22 = true := by decide +kernel
private def lsv4_23 : List Nat := [94357350,122732543,94357350,97479075,97104092,93040711,0,97479075,93040711,98966475,98966475,97479075,230822431,230822431,97479075,98966475,230822431,93040706,97482200,97482200,230822431,230822431,95529235,93040706]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r23 lsv4_23 = true := by decide +kernel
private def lsv4_24 : List Nat := [97482200,93040706,97482200,97482200,0,93040706,97107217,93043212,230822431,230822431,95919850,95919850,95919850,230822431,95919850,95919850,95919860,230822431,95919860,95919850,122732543,95919850,0,97482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r24 lsv4_24 = true := by decide +kernel
private def lsv4_25 : List Nat := [93043212,98966475,98966475,230822431,97482200,98966475,94357350,97479075,97728206,97482200,97728206,96946966,95919850,99293831,95919850,96325481,97482200,98966475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv4_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) r25 lsv4_25 = true := by decide +kernel
private def lsg4 : List (List Nat) := [lsv4_0,lsv4_1,lsv4_2,lsv4_3,lsv4_4,lsv4_5,lsv4_6,lsv4_7,lsv4_8,lsv4_9,lsv4_10,lsv4_11,lsv4_12,lsv4_13,lsv4_14,lsv4_15,lsv4_16,lsv4_17,lsv4_18,lsv4_19,lsv4_20,lsv4_21,lsv4_22,lsv4_23,lsv4_24,lsv4_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg4ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,18]) b codes) rB lsg4 = true := by
  simp only [rB,lsg4,zipOK,lsv4_0ok,lsv4_1ok,lsv4_2ok,lsv4_3ok,lsv4_4ok,lsv4_5ok,lsv4_6ok,lsv4_7ok,lsv4_8ok,lsv4_9ok,lsv4_10ok,lsv4_11ok,lsv4_12ok,lsv4_13ok,lsv4_14ok,lsv4_15ok,lsv4_16ok,lsv4_17ok,lsv4_18ok,lsv4_19ok,lsv4_20ok,lsv4_21ok,lsv4_22ok,lsv4_23ok,lsv4_24ok,lsv4_25ok,Bool.true_and]
private def lsv5_0 : List Nat := [94278950,97403950,95841450,97403950,92713325,117619925,97400825,95919850,91634706,97884706,97731331,94762981,94606331,97887831,97731331,96325481,96168831,97728206,96325481,330822431,93040706,330822431,91229075,97479075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r0 lsv5_0 = true := by decide +kernel
private def lsv5_1 : List Nat := [94357350,94278950,97403950,97482200,95919850,95841450,97403950,117619925,92713325,117619925,97400825,95919850,94278950,97403950,95841450,97403950,92713325,117619925,97400825,95919850,94278950,94278950,94278950,94278950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r1 lsv5_1 = true := by decide +kernel
private def lsv5_2 : List Nat := [95841450,97403950,98966450,95841450,97403950,91150825,91150825,91150825,91150825,97731331,99293831,116057425,91229075,91150825,97731331,116057425,92713325,97400825,98963325,94357350,94357200,97403950,98966450,97400825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r2 lsv5_2 = true := by decide +kernel
private def lsv5_3 : List Nat := [95919850,97403950,94278950,97403950,95841450,97403950,92713325,97731331,117619925,92713325,97731331,117619925,97400825,94357350,97403950,97400825,95919850,97403950,90696966,90775842,114491800,114491800,96168831,99293831]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r3 lsv5_3 = true := by decide +kernel
private def lsv5_4 : List Nat := [114491800,114491800,114491800,114491800,96168831,93040706,99290706,99293831,94762831,97728206,96325481,91634706,114491800,91634706,114491800,114491800,114491800,91478206,114491800,96168836,114491800,114491800,97884706,97731331]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r4 lsv5_4 = true := by decide +kernel
private def lsv5_5 : List Nat := [94762981,94606331,97887831,97731331,96325481,96168831,97728206,96325481,330822431,93040706,330822431,97028967,93040711,330822431,330822431,93040706,330822431,97028967,93040716,330822431,96325481,90696966,327694306,327694306]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r5 lsv5_5 = true := by decide +kernel
private def lsv5_6 : List Nat := [94357200,94357200,95841450,98966450,97482200,95919850,95841450,91229075,91229075,327694306,91229075,91229075,116057425,91150825,327694306,95841460,92713325,98963325,94357200,98966450,97400825,95919850,94357200,95919850]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r6 lsv5_6 = true := by decide +kernel
private def lsv5_7 : List Nat := [97479075,94357350,94278950,97403950,97482200,95919850,95841450,97403950,117619925,92713325,96950091,92713335,117619925,117619925,117619925,92713325,96950091,97731341,117619925,117619925,97400825,95919850,95919850,91229075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r7 lsv5_7 = true := by decide +kernel
private def lsv5_8 : List Nat := [91150825,94357200,97400825,94278950,97403950,95841450,97403950,92713325,117619925,97400825,95919850,94278950,94278950,94278950,94278950,95841450,97403950,98966450,95841450,97403950,118794420,117616800,117616800,96168831]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r8 lsv5_8 = true := by decide +kernel
private def lsv5_9 : List Nat := [99293831,117616800,117616800,117616800,117616800,96168831,330819306,330819306,94357200,94357200,95841450,98966450,97482200,95919850,95841450,118794420,91229075,91229075,91229075,119029245,91229075,94606331,96168831,97731331]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r9 lsv5_9 = true := by decide +kernel
private def lsv5_10 : List Nat := [99293831,91229075,94606331,94762981,94606331,91229075,94606331,97887831,97731331,96325481,96168831,93040706,99290706,99293831,94762831,97728206,96325481,91150825,93040706,91229075,93040706,93040706,330819306,91150825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r10 lsv5_10 = true := by decide +kernel
private def lsv5_11 : List Nat := [95841460,91229075,98966460,91150825,91229075,330819306,93040706,91150825,91150825,330819306,95841460,91229075,91150825,91634706,91634706,91634706,0,91634706,94278950,94357200,94278950,94357350,94278950,94357200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r11 lsv5_11 = true := by decide +kernel
private def lsv5_12 : List Nat := [94278950,95841450,97403950,98966450,97482200,95919850,95841450,97403950,92713325,92713325,92713325,117616800,92713325,91478206,92713335,91634706,92713335,92713325,117616800,92713325,117616800,117616800,91478206,92713325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r12 lsv5_12 = true := by decide +kernel
private def lsv5_13 : List Nat := [92713325,117616800,96168836,98963325,94357200,98966450,97400825,95919850,94357200,97400825,94278950,94278950,94278950,94278950,95841450,97403950,98966450,95841450,97403950,92713325,92713325,99293831,117616800,92713325]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r13 lsv5_13 = true := by decide +kernel
private def lsv5_14 : List Nat := [117616800,98963325,94357200,98966450,97400825,95919850,97884706,97731331,94762981,94606331,97887831,97731331,96325481,96168831,97479075,94357350,94278950,97403950,97482200,95919850,95841450,97403950,94278950,97403950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r14 lsv5_14 = true := by decide +kernel
private def lsv5_15 : List Nat := [95841450,97403950,97884706,97479075,97884706,97479075,0,97479075,97884706,0,94606331,94278950,94278950,94278950,97884706,97731331,0,96168831,94278950,94278950,94278950,94357350,94357350,97731331]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r15 lsv5_15 = true := by decide +kernel
private def lsv5_16 : List Nat := [99293831,94278950,94357350,97731331,94278950,94278950,94278950,97403950,97479075,0,94606331,95841450,95841450,97403950,97403950,94762981,94762981,97403950,97403950,97479075,94606331,97403950,97403950,98966450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r16 lsv5_16 = true := by decide +kernel
private def lsv5_17 : List Nat := [98966450,95841450,97403950,97403950,97403950,98966450,97887831,97482200,0,97482200,97887831,0,96168831,95841450,95841450,95841450,95919850,95919850,97731331,99293831,95841450,95919850,97731331,95841450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r17 lsv5_17 = true := by decide +kernel
private def lsv5_18 : List Nat := [95841450,95841450,97403950,96325481,96325481,97403950,97403950,97482200,96168831,97403950,97403950,98966450,98966450,97403950,97403950,98966450,0,93040706,92713325,92713325,121951293,92713335,334497649,93040711]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r18 lsv5_18 = true := by decide +kernel
private def lsv5_19 : List Nat := [121951293,0,93040706,92713325,92713325,121951293,92728967,334498274,93040716,121951293,92713325,96325481,92713325,117619925,92713325,117619925,99290706,117619925,92713325,92713325,97728206,96946966,92713335,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r19 lsv5_19 = true := by decide +kernel
private def lsv5_20 : List Nat := [99293831,97884706,92713335,99293831,117619925,92713325,117619925,117619925,117619925,94762981,99290711,117619925,117619925,92713325,117619925,117619925,99293831,117619925,97728206,117619925,92713325,92713325,117619925,117619925]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r20 lsv5_20 = true := by decide +kernel
private def lsv5_21 : List Nat := [97728206,99290706,92713325,117619925,97728206,92713325,92713325,92713325,96946966,92730837,0,99293831,97887831,92730837,99293831,117619925,96325481,117619925,117619925,117619925,96325481,117619925,117619925,96325486]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r21 lsv5_21 = true := by decide +kernel
private def lsv5_22 : List Nat := [96325481,99290716,117619925,96325486,117619925,117619925,99293831,117619925,97400825,95919850,97400825,330822431,93040706,330822431,97479075,93040706,98963325,98963325,330822431,93040706,330822431,94357350,330822431,330822431]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r22 lsv5_22 = true := by decide +kernel
private def lsv5_23 : List Nat := [94357350,98963335,94357350,97400825,97025842,93040711,0,97479075,93040711,98966450,98966450,97400825,330822431,330822431,97479075,98966450,330822431,93040706,97400825,97400825,330822431,330822431,97400825,97400825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r23 lsv5_23 = true := by decide +kernel
private def lsv5_24 : List Nat := [97482200,93040706,97400825,97400825,98963325,98963325,97025842,93043212,330822431,330822431,95919850,95919850,95919850,330822431,95919850,95919850,95919860,330822431,95919860,95919850,98978967,95919850,0,97482200]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r24 lsv5_24 = true := by decide +kernel
private def lsv5_25 : List Nat := [93043212,98966450,98966450,330822431,97482200,98966450,94357350,97479075,97400825,97400825,98963325,96946966,95919850,99293831,95919850,96325481,97482200,98966450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv5_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) r25 lsv5_25 = true := by decide +kernel
private def lsg5 : List (List Nat) := [lsv5_0,lsv5_1,lsv5_2,lsv5_3,lsv5_4,lsv5_5,lsv5_6,lsv5_7,lsv5_8,lsv5_9,lsv5_10,lsv5_11,lsv5_12,lsv5_13,lsv5_14,lsv5_15,lsv5_16,lsv5_17,lsv5_18,lsv5_19,lsv5_20,lsv5_21,lsv5_22,lsv5_23,lsv5_24,lsv5_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg5ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,9,26]) b codes) rB lsg5 = true := by
  simp only [rB,lsg5,zipOK,lsv5_0ok,lsv5_1ok,lsv5_2ok,lsv5_3ok,lsv5_4ok,lsv5_5ok,lsv5_6ok,lsv5_7ok,lsv5_8ok,lsv5_9ok,lsv5_10ok,lsv5_11ok,lsv5_12ok,lsv5_13ok,lsv5_14ok,lsv5_15ok,lsv5_16ok,lsv5_17ok,lsv5_18ok,lsv5_19ok,lsv5_20ok,lsv5_21ok,lsv5_22ok,lsv5_23ok,lsv5_24ok,lsv5_25ok,Bool.true_and]
private def lsv6_0 : List Nat := [94294575,97419575,95857075,97419575,92728950,217932425,97416450,95935475,91619081,97869081,97715731,94747356,94590731,97872206,97715731,96309856,96153231,97872206,96309856,130744306,130744306,130744306,91244700,97494700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r0 lsv6_0 = true := by decide +kernel
private def lsv6_1 : List Nat := [94372975,94294575,97419575,97497825,95935475,95857075,97419575,217932425,92728950,217932425,97416450,95935475,94294575,97419575,95857075,97419575,92728950,217932425,97416450,95935475,94294575,94294575,94294575,94294575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r1 lsv6_1 = true := by decide +kernel
private def lsv6_2 : List Nat := [95857075,97419575,98982075,95857075,97419575,91166450,91166450,91166450,91166450,97715731,99278231,216369925,91244700,91166450,97715731,216369925,92728950,97416450,98978950,94372975,94372825,97419575,98982075,97416450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r2 lsv6_2 = true := by decide +kernel
private def lsv6_3 : List Nat := [95935475,97419575,94294575,97419575,95857075,97419575,92728950,97715731,217932425,92728950,97715731,217932425,97416450,94372975,97419575,97416450,95935475,97419575,90775840,90775840,214804300,214804300,96153231,99278231]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r3 lsv6_3 = true := by decide +kernel
private def lsv6_4 : List Nat := [214804300,214804300,214804300,214804300,96153231,91166465,91166465,99278231,94747206,97872206,96309856,91619081,214804300,91619081,214804300,214804300,214804300,129181806,214804300,96153236,214804300,214804300,97869081,97715731]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r4 lsv6_4 = true := by decide +kernel
private def lsv6_5 : List Nat := [94747356,94590731,97872206,97715731,96309856,96153231,97872206,96309856,130744306,130744306,130744306,97028965,97419590,130744306,130744306,130744306,130744306,97028965,97419590,130744306,96309856,90853467,127616181,127616181]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r5 lsv6_5 = true := by decide +kernel
private def lsv6_6 : List Nat := [94372825,94372825,95857075,98982075,97497825,95935475,95857075,91244700,91244700,127616181,91244700,91244700,216369925,91166450,127616181,95857085,92728950,98978950,94372825,98982075,97416450,95935475,94372825,95935475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r6 lsv6_6 = true := by decide +kernel
private def lsv6_7 : List Nat := [97494700,94372975,94294575,97419575,97497825,95935475,95857075,97419575,217932425,92728950,96950117,92728960,217932425,217932425,217932425,92728950,96950117,92728965,217932425,217932425,97416450,95935475,95935475,91244700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r7 lsv6_7 = true := by decide +kernel
private def lsv6_8 : List Nat := [91166450,94372825,97416450,94294575,97419575,95857075,97419575,92728950,217932425,97416450,95935475,94294575,94294575,94294575,94294575,95857075,97419575,98982075,95857075,97419575,218794420,217929300,217929300,96153231]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r8 lsv6_8 = true := by decide +kernel
private def lsv6_9 : List Nat := [99278231,217929300,217929300,217929300,217929300,96153231,130741181,130741181,94372825,94372825,95857075,98982075,97497825,95935475,95857075,218794420,91244700,91244700,91244700,131372648,91244700,94590731,96153231,97715731]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r9 lsv6_9 = true := by decide +kernel
private def lsv6_10 : List Nat := [99278231,91244700,94590731,94747356,94590731,91244700,94590731,97872206,97715731,96309856,96153231,218794420,131373273,99278231,94747206,97872206,96309856,91166450,130741181,91244700,130741181,130741181,130741181,91166450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r10 lsv6_10 = true := by decide +kernel
private def lsv6_11 : List Nat := [95857085,91244700,98982085,91166450,91244700,130741181,130741181,91166450,91166450,130741181,95857085,91244700,91166450,91619081,91619081,91619081,131528621,91619081,94294575,94372825,94294575,94372975,94294575,94372825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r11 lsv6_11 = true := by decide +kernel
private def lsv6_12 : List Nat := [94294575,95857075,97419575,98982075,97497825,95935475,95857075,97419575,92728950,92728950,92728950,217929300,92728950,91619081,92728960,91619081,92728960,92728950,217929300,92728950,217929300,217929300,95371986,92728950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r12 lsv6_12 = true := by decide +kernel
private def lsv6_13 : List Nat := [92728950,217929300,96153236,98978950,94372825,98982075,97416450,95935475,94372825,97416450,94294575,94294575,94294575,94294575,95857075,97419575,98982075,95857075,97419575,92728950,92728950,99278231,217929300,92728950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r13 lsv6_13 = true := by decide +kernel
private def lsv6_14 : List Nat := [217929300,98978950,94372825,98982075,97416450,95935475,97869081,97715731,94747356,94590731,97872206,97715731,96309856,96153231,97494700,94372975,94294575,97419575,97497825,95935475,95857075,97419575,94294575,97419575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r14 lsv6_14 = true := by decide +kernel
private def lsv6_15 : List Nat := [95857075,97419575,97869081,97494700,97869081,97494700,0,97494700,97869081,0,94590731,94294575,94294575,94294575,97869081,97715731,0,96153231,94294575,94294575,94294575,94372975,94372975,97715731]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r15 lsv6_15 = true := by decide +kernel
private def lsv6_16 : List Nat := [99278231,94294575,94372975,97715731,94294575,94294575,94294575,97419575,97494700,0,94590731,95857075,95857075,97419575,97419575,94747356,94747356,97419575,97419575,97494700,94590731,97419575,97419575,98982075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r16 lsv6_16 = true := by decide +kernel
private def lsv6_17 : List Nat := [98982075,95857075,97419575,97419575,97419575,98982075,97872206,97497825,0,97497825,97872206,0,96153231,95857075,95857075,95857075,95935475,95935475,97715731,99278231,95857075,95935475,97715731,95857075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r17 lsv6_17 = true := by decide +kernel
private def lsv6_18 : List Nat := [95857075,95857075,97419575,96309856,96309856,97419575,97419575,97497825,96153231,97419575,97419575,98982075,98982075,97419575,97419575,98982075,0,131528621,92728950,92728950,221918799,92728960,134529518,134920143]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r18 lsv6_18 = true := by decide +kernel
private def lsv6_19 : List Nat := [134529518,0,133091121,92728950,92728950,221920049,92728965,134529518,134920143,134529518,92728950,96309856,92728950,217932425,92728950,217932425,0,217932425,92728950,92728950,97869081,97103467,92728960,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r19 lsv6_19 = true := by decide +kernel
private def lsv6_20 : List Nat := [99278231,97869081,92728960,99278231,217932425,92728950,217932425,217932425,217932425,94747356,134920143,217932425,217932425,92728950,217932425,217932425,99278231,217932425,97872206,217932425,92728950,92728950,217932425,217932425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r20 lsv6_20 = true := by decide +kernel
private def lsv6_21 : List Nat := [95528611,0,92728950,217932425,97872206,92728950,92728950,92728950,97106592,92730837,0,99278231,97872206,92730837,99278231,217932425,96309856,217932425,217932425,217932425,96309856,217932425,217932425,96309861]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r21 lsv6_21 = true := by decide +kernel
private def lsv6_22 : List Nat := [96309856,134920143,217932425,96309861,217932425,217932425,99278231,217932425,97416450,95935475,97416450,130744306,130744306,130744306,97494700,130744306,98978950,98978950,130744306,130744306,130744306,94372975,130744306,130744306]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r22 lsv6_22 = true := by decide +kernel
private def lsv6_23 : List Nat := [94372975,98978960,94372975,97416450,97025840,97416465,0,97494700,130775568,98982075,98982075,97416450,130744306,130744306,97494700,98982075,130744306,130744306,97416450,97416450,130744306,130744306,97416450,97416450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r23 lsv6_23 = true := by decide +kernel
private def lsv6_24 : List Nat := [97497825,130744306,97416450,97416450,98978950,98978950,97025840,97416465,130744306,130744306,95935475,95935475,95935475,130744306,95935475,95935475,95935485,130744306,95935485,95935475,98978965,95935475,0,97497825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r24 lsv6_24 = true := by decide +kernel
private def lsv6_25 : List Nat := [130775568,98982075,98982075,130744306,97497825,98982075,94372975,97494700,97416450,97416450,98978950,97025840,95935475,99278231,95935475,96309856,97497825,98982075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv6_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) r25 lsv6_25 = true := by decide +kernel
private def lsg6 : List (List Nat) := [lsv6_0,lsv6_1,lsv6_2,lsv6_3,lsv6_4,lsv6_5,lsv6_6,lsv6_7,lsv6_8,lsv6_9,lsv6_10,lsv6_11,lsv6_12,lsv6_13,lsv6_14,lsv6_15,lsv6_16,lsv6_17,lsv6_18,lsv6_19,lsv6_20,lsv6_21,lsv6_22,lsv6_23,lsv6_24,lsv6_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg6ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,17]) b codes) rB lsg6 = true := by
  simp only [rB,lsg6,zipOK,lsv6_0ok,lsv6_1ok,lsv6_2ok,lsv6_3ok,lsv6_4ok,lsv6_5ok,lsv6_6ok,lsv6_7ok,lsv6_8ok,lsv6_9ok,lsv6_10ok,lsv6_11ok,lsv6_12ok,lsv6_13ok,lsv6_14ok,lsv6_15ok,lsv6_16ok,lsv6_17ok,lsv6_18ok,lsv6_19ok,lsv6_20ok,lsv6_21ok,lsv6_22ok,lsv6_23ok,lsv6_24ok,lsv6_25ok,Bool.true_and]
private def lsv7_0 : List Nat := [94294575,97419575,95857075,97419575,92728950,317932425,97416450,95935475,91619081,97869081,97715706,94747356,94590706,97872206,97715706,96309856,96153206,97712581,96309856,130588056,93025081,130588056,91244700,97494700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_0ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r0 lsv7_0 = true := by decide +kernel
private def lsv7_1 : List Nat := [94372975,94294575,97419575,97497825,95935475,95857075,97419575,317932425,92728950,317932425,97416450,95935475,94294575,97419575,95857075,97419575,92728950,317932425,97416450,95935475,94294575,94294575,94294575,94294575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_1ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r1 lsv7_1 = true := by decide +kernel
private def lsv7_2 : List Nat := [95857075,97419575,98982075,95857075,97419575,91166450,91166450,91166450,91166450,97715706,99278206,316369925,91244700,91166450,97715706,316369925,92728950,97416450,98978950,94372975,94372825,97419575,98982075,97416450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_2ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r2 lsv7_2 = true := by decide +kernel
private def lsv7_3 : List Nat := [95935475,97419575,94294575,97419575,95857075,97419575,92728950,97715706,317932425,92728950,97715706,317932425,97416450,94372975,97419575,97416450,95935475,97419575,90697590,90775840,314804300,314804300,96153206,99278206]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_3ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r3 lsv7_3 = true := by decide +kernel
private def lsv7_4 : List Nat := [314804300,314804300,314804300,314804300,96153206,93025081,99275081,99278206,94747206,97712581,96309856,91619081,314804300,91619081,314804300,314804300,314804300,91462581,314804300,96153211,314804300,314804300,97869081,97715706]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_4ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r4 lsv7_4 = true := by decide +kernel
private def lsv7_5 : List Nat := [94747356,94590706,97872206,97715706,96309856,96153206,97712581,96309856,130588056,93025081,130588056,97028965,93025086,130588056,130588056,93025081,130588056,97028965,97419590,130588056,96309856,90696967,127459931,127459931]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_5ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r5 lsv7_5 = true := by decide +kernel
private def lsv7_6 : List Nat := [94372825,94372825,95857075,98982075,97497825,95935475,95857075,91244700,91244700,127459931,91244700,91244700,316369925,91166450,127459931,95857085,92728950,98978950,94372825,98982075,97416450,95935475,94372825,95935475]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_6ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r6 lsv7_6 = true := by decide +kernel
private def lsv7_7 : List Nat := [97494700,94372975,94294575,97419575,97497825,95935475,95857075,97419575,317932425,92728950,96950092,92728960,317932425,317932425,317932425,92728950,96950092,92728965,317932425,317932425,97416450,95935475,95935475,91244700]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_7ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r7 lsv7_7 = true := by decide +kernel
private def lsv7_8 : List Nat := [91166450,94372825,97416450,94294575,97419575,95857075,97419575,92728950,317932425,97416450,95935475,94294575,94294575,94294575,94294575,95857075,97419575,98982075,95857075,97419575,318794420,317929300,317929300,96153206]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_8ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r8 lsv7_8 = true := by decide +kernel
private def lsv7_9 : List Nat := [99278206,317929300,317929300,317929300,317929300,96153206,130584931,130584931,94372825,94372825,95857075,98982075,97497825,95935475,95857075,318794420,91244700,91244700,91244700,0,91244700,94590706,96153206,97715706]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_9ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r9 lsv7_9 = true := by decide +kernel
private def lsv7_10 : List Nat := [99278206,91244700,94590706,94747356,94590706,91244700,94590706,97872206,97715706,96309856,96153206,93025081,99275081,99278206,94747206,97712581,96309856,91166450,93025081,91244700,93025081,93025081,130584931,91166450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_10ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r10 lsv7_10 = true := by decide +kernel
private def lsv7_11 : List Nat := [95857085,91244700,98982085,91166450,91244700,130584931,93025081,91166450,91166450,130584931,95857085,91244700,91166450,91619081,91619081,91619081,131528621,91619081,94294575,94372825,94294575,94372975,94294575,94372825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_11ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r11 lsv7_11 = true := by decide +kernel
private def lsv7_12 : List Nat := [94294575,95857075,97419575,98982075,97497825,95935475,95857075,97419575,92728950,92728950,92728950,317929300,92728950,91462581,92728960,91619081,92728960,92728950,317929300,92728950,317929300,317929300,91462581,92728950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_12ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r12 lsv7_12 = true := by decide +kernel
private def lsv7_13 : List Nat := [92728950,317929300,96153211,98978950,94372825,98982075,97416450,95935475,94372825,97416450,94294575,94294575,94294575,94294575,95857075,97419575,98982075,95857075,97419575,92728950,92728950,99278206,317929300,92728950]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_13ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r13 lsv7_13 = true := by decide +kernel
private def lsv7_14 : List Nat := [317929300,98978950,94372825,98982075,97416450,95935475,97869081,97715706,94747356,94590706,97872206,97715706,96309856,96153206,97494700,94372975,94294575,97419575,97497825,95935475,95857075,97419575,94294575,97419575]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_14ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r14 lsv7_14 = true := by decide +kernel
private def lsv7_15 : List Nat := [95857075,97419575,97869081,97494700,97869081,97494700,0,97494700,97869081,0,94590706,94294575,94294575,94294575,97869081,97715706,0,96153206,94294575,94294575,94294575,94372975,94372975,97715706]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_15ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r15 lsv7_15 = true := by decide +kernel
private def lsv7_16 : List Nat := [99278206,94294575,94372975,97715706,94294575,94294575,94294575,97419575,97494700,0,94590706,95857075,95857075,97419575,97419575,94747356,94747356,97419575,97419575,97494700,94590706,97419575,97419575,98982075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_16ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r16 lsv7_16 = true := by decide +kernel
private def lsv7_17 : List Nat := [98982075,95857075,97419575,97419575,97419575,98982075,97872206,97497825,0,97497825,97872206,0,96153206,95857075,95857075,95857075,95935475,95935475,97715706,99278206,95857075,95935475,97715706,95857075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_17ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r17 lsv7_17 = true := by decide +kernel
private def lsv7_18 : List Nat := [95857075,95857075,97419575,96309856,96309856,97419575,97419575,97497825,96153206,97419575,97419575,98982075,98982075,97419575,97419575,98982075,0,93025081,92728950,92728950,321918799,92728960,134529518,93025086]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_18ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r18 lsv7_18 = true := by decide +kernel
private def lsv7_19 : List Nat := [134529518,0,93025081,92728950,92728950,321920049,92728965,134529518,93040717,134529518,92728950,96309856,92728950,317932425,92728950,317932425,99275081,317932425,92728950,92728950,97712581,96946967,92728960,0]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_19ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r19 lsv7_19 = true := by decide +kernel
private def lsv7_20 : List Nat := [99278206,97869081,92728960,99278206,317932425,92728950,317932425,317932425,317932425,94747356,99275086,317932425,317932425,92728950,317932425,317932425,99278206,317932425,97712581,317932425,92728950,92728950,317932425,317932425]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_20ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r20 lsv7_20 = true := by decide +kernel
private def lsv7_21 : List Nat := [97712581,99275081,92728950,317932425,97712581,92728950,92728950,92728950,96946967,92730837,0,99278206,97872206,92730837,99278206,317932425,96309856,317932425,317932425,317932425,96309856,317932425,317932425,96309861]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_21ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r21 lsv7_21 = true := by decide +kernel
private def lsv7_22 : List Nat := [96309856,99290717,317932425,96309861,317932425,317932425,99278206,317932425,97416450,95935475,97416450,130588056,93025081,130588056,97494700,93025081,98978950,98978950,130588056,93025081,130588056,94372975,130588056,130588056]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_22ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r22 lsv7_22 = true := by decide +kernel
private def lsv7_23 : List Nat := [94372975,98978960,94372975,97416450,97025840,93025086,0,97494700,93025086,98982075,98982075,97416450,130588056,130588056,97494700,98982075,130588056,93025081,97416450,97416450,130588056,130588056,97416450,97416450]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_23ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r23 lsv7_23 = true := by decide +kernel
private def lsv7_24 : List Nat := [97497825,93025081,97416450,97416450,98978950,98978950,97025840,93043212,130588056,130588056,95935475,95935475,95935475,130588056,95935475,95935475,95935485,130588056,95935485,95935475,98978965,95935475,0,97497825]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_24ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r24 lsv7_24 = true := by decide +kernel
private def lsv7_25 : List Nat := [93043212,98982075,98982075,130588056,97497825,98982075,94372975,97494700,97416450,97416450,98978950,96947590,95935475,99278206,95935475,96309856,97497825,98982075]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsv7_25ok : zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) r25 lsv7_25 = true := by decide +kernel
private def lsg7 : List (List Nat) := [lsv7_0,lsv7_1,lsv7_2,lsv7_3,lsv7_4,lsv7_5,lsv7_6,lsv7_7,lsv7_8,lsv7_9,lsv7_10,lsv7_11,lsv7_12,lsv7_13,lsv7_14,lsv7_15,lsv7_16,lsv7_17,lsv7_18,lsv7_19,lsv7_20,lsv7_21,lsv7_22,lsv7_23,lsv7_24,lsv7_25]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsg7ok : zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) [7,10,25]) b codes) rB lsg7 = true := by
  simp only [rB,lsg7,zipOK,lsv7_0ok,lsv7_1ok,lsv7_2ok,lsv7_3ok,lsv7_4ok,lsv7_5ok,lsv7_6ok,lsv7_7ok,lsv7_8ok,lsv7_9ok,lsv7_10ok,lsv7_11ok,lsv7_12ok,lsv7_13ok,lsv7_14ok,lsv7_15ok,lsv7_16ok,lsv7_17ok,lsv7_18ok,lsv7_19ok,lsv7_20ok,lsv7_21ok,lsv7_22ok,lsv7_23ok,lsv7_24ok,lsv7_25ok,Bool.true_and]
private def lsg : List (List (List Nat)) := [lsg0,lsg1,lsg2,lsg3,lsg4,lsg5,lsg6,lsg7]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem lsgrid : zipOK (fun a g => zipOK (fun b codes => zipOK ((fun a b x => verifyPair 28810305 targD tabCode b a x) a) b codes) rB g) cS lsg = true := by
  simp only [cS,lsg,zipOK,lsg0ok,lsg1ok,lsg2ok,lsg3ok,lsg4ok,lsg5ok,lsg6ok,lsg7ok,Bool.true_and]
private theorem all_ok : ∀ r ∈ rA, ∀ c ∈ cA, ∃ x, verifyPair 28810305 targD tabCode r c x = true := by
  intro r hr c hc
  rcases List.mem_append.mp hr with hr|hr <;> rcases List.mem_append.mp hc with hc|hc
  · exact check_layers ssgrid r hr c (by simpa [cSS] using hc)
  · exact check_layers slgrid r hr c hc
  · exact check_layers lsgrid c hc r hr
  · have r4 := of_decide_eq_true (List.all_eq_true.mp rfour r hr)
    have c4 := of_decide_eq_true (List.all_eq_true.mp cfour c hc)
    exact ⟨0, by simp [verifyPair,r4,c4]⟩
end PEqualNP.Outside.L_meta_61265_aux

open PEqualNP.Outside.L_meta_61265_aux

theorem PEqualNP.Outside.L_meta_61265 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 28810305 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,h⟩
  apply finish_six 28810305 targD tabCode rA cA dsmall domain_ok well f_spec rmin cmin rscan cscan _ _ all_ok gs len h
  · exact fun v hv => of_decide_eq_true (List.all_eq_true.mp rnodup v hv)
  · exact fun v hv => of_decide_eq_true (List.all_eq_true.mp cnodup v hv)
