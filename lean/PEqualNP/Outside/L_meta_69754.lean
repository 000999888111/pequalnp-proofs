import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69754_aux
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


def countedVals (op : Bool) (a b : List Nat) :=
  a.flatMap (fun u => b.map (combineMask op u))
def countedStep (f : List Nat → Nat → Pool) (d : Nat) (l : List Nat) :=
  if d=1 then poolHas (f l 1) (maskCode [0,31]) &&
    l.all (fun x => poolHas (f l 1) (maskCode [(Fin.ofNat 32 x).val]))
  else (parts l).all fun (a,b) => (List.range (d-1)).all fun i =>
    (f a (i+1)).all fun v => (f b (d-(i+1))).all fun w =>
      poolHas (f l d) (maskCode (countedVals false v w)) &&
      poolHas (f l d) (maskCode (countedVals true v w))
def sliceIn (ax : Bool) (t : Tr) (w : List Nat) := ∀ j : Fin 5,
  ∃ x ∈ w, ∀ i : Fin 5, atCell ax i j ∈ tv t ↔ x.testBit i.val = true
private theorem counted_bound {ax : Bool} {base : List Nat} {f : List Nat → Nat → Pool}
    (ok : ∀ k, 1 ≤ k → k ≤ 9 → ∀ l, l.Sublist base → countedStep f k l = true)
    (t : Tr) {l : List Nat} (sub : l.Sublist base) (cov : axisCovers ax l t)
    (nd : (leaves t).Nodup) (size : (leaves t).length ≤ 9) :
    ∃ w ∈ f l (leaves t).length, sliceIn ax t w := by
  induction t generalizing l with
  | leaf u =>
    have chk := ok 1 (by omega) (by omega) l sub
    simp only [countedStep,if_true,Bool.and_eq_true] at chk
    rcases cov u (by simp [leaves]) with ⟨x,hx,rfl⟩|⟨m,e⟩
    · obtain ⟨w,hw,mem⟩ := pool_witness (List.all_eq_true.mp chk.2 x hx)
      exact ⟨w,hw,fun j => ⟨_,mem _ (List.mem_singleton_self _),fun i => by cases ax <;> rfl⟩⟩
    · obtain ⟨w,hw,mem⟩ := pool_witness chk.1
      refine ⟨w,hw,fun j => ?_⟩
      obtain ⟨x,hx,sem⟩ := one_axis (axis:=ax) e j
      exact ⟨x,mem x hx,sem⟩
  | node op t u ih₁ ih₂ =>
    obtain ⟨a,b,ab,ha,hb⟩ := axis_split cov nd
    obtain ⟨sa,sb⟩ := subParts ab
    obtain ⟨da,db,_⟩ := List.nodup_append'.mp nd
    have p : 0 < (leaves t).length := List.length_pos_of_mem (leaf_exists t).choose_spec
    have q : 0 < (leaves u).length := List.length_pos_of_mem (leaf_exists u).choose_spec
    have sz : (leaves t).length+(leaves u).length ≤ 9 := by simpa only [leaves,List.length_append] using size
    obtain ⟨v,hv,sv⟩ := ih₁ (sa.trans sub) ha da (by omega)
    obtain ⟨w,hw,sw⟩ := ih₂ (sb.trans sub) hb db (by omega)
    let d := (leaves t).length+(leaves u).length
    have neq : d ≠ 1 := by dsimp [d]; omega
    have ck := ok d (by dsimp [d];omega) sz l sub
    rw [countedStep,if_neg neq] at ck
    have ix : (leaves t).length-1 ∈ List.range (d-1) := List.mem_range.mpr (by dsimp [d];omega)
    have get := List.all_eq_true.mp (List.all_eq_true.mp ck _ ab) _ ix
    have h1 : (leaves t).length-1+1=(leaves t).length := by omega
    have h2 : d-(leaves t).length=(leaves u).length := by dsimp [d];omega
    dsimp only at get
    rw [h1,h2] at get
    have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp get v hv) w hw)
    have ch : poolHas (f l d) (maskCode (countedVals op v w)) = true := by cases op <;> tauto
    obtain ⟨z,hz,member⟩ := pool_witness ch
    refine ⟨z,by change z ∈ f l (leaves t ++ leaves u).length; rw [List.length_append]; exact hz,fun j => ?_⟩
    obtain ⟨x,hx,ex⟩ := sv j
    obtain ⟨y,hy,ey⟩ := sw j
    refine ⟨combineMask op x y,member _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩),?_⟩
    intro i
    cases op <;> simp [tvUnion,tvInter,combineMask,Nat.testBit_or,Nat.testBit_and,ex i,ey i]
def excludesNine (n : Nat) (ax : Bool) (r : List M) : Prop := ∀ t : Tr,
    tv t = {p | table n p = true} → axisCovers ax (r.map Fin.val) t → (leaves t).Nodup →
    (leaves t).length = 9 → False
private lemma liftAxis {n ax r} (h : excludesAxis n ax r) : excludesNine n ax r :=
  fun t v c nd _ => h t v c nd
private theorem counted_impossible (n : Nat) (ax : Bool) (l : List Nat) (f : List Nat → Nat → Pool)
    (steps : (List.range 9).all (fun i => l.sublists.all (countedStep f (i+1))) = true)
    (reject : (f l 9).all (fun w => !(axisFits n ax w)) = true)
    {t : Tr} (v : tv t = {p | table n p = true}) (cov : axisCovers ax l t)
    (nd : (leaves t).Nodup) (nine : (leaves t).length=9) : False := by
  have ok (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 9) (s : List Nat) (h : s.Sublist l) : countedStep f k s = true := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact List.all_eq_true.mp (List.all_eq_true.mp steps i (List.mem_range.mpr (by omega))) s (List.mem_sublists.mpr h)
  obtain ⟨w,hw,sw⟩ := counted_bound ok t (List.Sublist.refl l) cov nd (by omega)
  rw [nine] at hw
  have no := List.all_eq_true.mp reject w hw
  have yes : axisFits n ax w = true := by
    apply List.all_eq_true.mpr
    intro j _
    obtain ⟨x,hx,sem⟩ := sw j
    refine List.any_eq_true.mpr ⟨x,hx,List.all_eq_true.mpr ?_⟩
    intro i _
    have eq := sem i
    rw [v] at eq
    exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr eq.symm)
  simp [yes] at no

def checkedJoin (f : List Nat → Nat → Pool) (d : Nat) (codes : List Nat) (pair : List Nat × List Nat) := 
  (List.range (d-1)).all fun i => (f pair.1 (i+1)).all fun v => (f pair.2 (d-(i+1))).all fun w =>
    codes.any (included (maskCode (countedVals false v w))) &&
    codes.any (included (maskCode (countedVals true v w)))
private lemma checkedParts {f : List Nat → Nat → Pool} {d : Nat} {l : List Nat} {codes : List Nat}
    (n : d ≠ 1) (e : codes = (f l d).map maskCode)
    (g : (parts l).all (checkedJoin f d codes) = true) : countedStep f d l = true := by
  subst codes
  rw [countedStep,if_neg n]
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ h
  simpa only [checkedJoin,List.any_map,Function.comp_def,poolHas] using List.all_eq_true.mp g (a,b) h


private theorem closeEightCounted (n : Nat) (rows cols : List (List M))
    (rs : scan (clauses n false) rows 4 [] = true) (cs : scan (clauses n true) cols 4 [] = true)
    (rf : allFour rows = true) (cf : allFour cols = true)
    (rowNo : ∀ r ∈ rows, excludesNine n false r)
    (colNo : ∀ c ∈ cols, excludesNine n true c)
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
    have nleaf : (leaves t).length=9 := by
      have eq := List.toFinset_card_of_nodup nd
      rw [leaf] at eq
      omega
    rw [← leaf] at cov
    by_cases low : A.card ≤ 4
    · obtain ⟨r,hr,er,_⟩ := pick_small hitA rs rf low
      have cv : covers (leaves t).toFinset r.toFinset B.toList.toFinset := by simpa [er] using cov
      exact rowNo r hr t vt (axis_from_cover cv false) nd nleaf
    · obtain ⟨c,hm,ec,_⟩ := pick_small hitB cs cf (by omega)
      have cv : covers (leaves t).toFinset A.toList.toFinset c.toFinset := by simpa [ec] using cov
      exact colNo c hm t vt (axis_from_cover cv true) nd nleaf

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
private lemma reindexNine {n m : Nat} {ax : Bool} {a b : List M} (p : Fin 5 → Fin 5)
    (surj : Function.Surjective p) (banks : bankChange p a b = true)
    (tables : ∀ z : Cell, table n (moveAxis ax p z) = table m z) (no : excludesNine m ax b) : excludesNine n ax a := by
  intro t v c nd nine
  obtain ⟨v',c',nd'⟩ := transferred p surj banks tables v c nd
  exact no _ v' c' nd' (by rw [pull_leaves,List.length_map,nine])

private def bankIndex : Nat → Pool
  | 0 => [[0,31]]
  | 8 => [[0,3,31]]
  | 40 => [[0,1,3,5,31],[0,3,5,7,31]]
  | 16424 => [[0,1,2,3,4,5,14,31],[0,1,2,3,5,14,15,31],[0,1,3,4,5,14,15,31],[0,2,3,4,5,6,7,14,31],[0,2,3,5,7,14,15,31],[0,3,4,5,7,14,15,31]]
  | 16793640 => [[0,1,2,3,4,5,8,10,12,14,24,25,27,29,31],[0,1,2,3,4,5,14,24,25,26,27,28,29,30,31],[0,1,2,3,5,8,10,11,14,15,24,27,31],[0,1,2,3,5,8,13,14,15,24,29,31],[0,1,2,3,5,14,15,24,25,26,27,29,30,31],[0,1,3,4,5,8,11,14,15,24,27,31],[0,1,3,4,5,8,12,13,14,15,24,29,31],[0,1,3,4,5,14,15,24,25,27,28,29,30,31],[0,1,3,5,8,9,11,13,14,15,24,25,27,29,31],[0,2,3,4,5,6,7,8,10,12,14,24,27,29,31],[0,2,3,4,5,6,7,14,24,26,27,28,29,30,31],[0,2,3,5,7,8,10,13,14,15,24,27,29,31],[0,2,3,5,7,14,15,24,26,27,29,30,31],[0,3,4,5,7,8,11,12,14,15,24,27,29,31],[0,3,4,5,7,14,15,24,27,28,29,30,31],[0,3,5,7,8,11,13,14,15,24,27,29,31]]
  | 16777256 => [[0,1,3,5,24,25,27,29,31],[0,3,5,7,24,27,29,31]]
  | 4104 => [[0,3,12,15,31]]
  | 2101256 => [[0,1,3,4,5,12,15,21,31],[0,1,3,12,13,15,21,29,31],[0,3,4,7,12,15,21,23,31],[0,3,12,15,21,23,29,31]]
  | 69210120 => [[0,1,2,3,4,5,8,10,12,15,16,21,26,31],[0,1,2,3,4,5,12,14,15,16,20,21,26,30,31],[0,1,2,3,8,10,12,13,15,16,21,24,26,29,31],[0,1,2,3,12,13,14,15,16,21,26,28,29,30,31],[0,1,3,4,5,8,11,12,15,16,17,21,26,27,31],[0,1,3,4,5,12,15,16,17,20,21,26,27,30,31],[0,1,3,8,9,11,12,13,15,21,26,27,29,31],[0,1,3,8,12,16,17,21,24,25,26,27,29,31],[0,1,3,12,13,15,16,17,21,26,27,28,29,30,31],[0,2,3,4,6,7,12,14,15,21,23,26,30,31],[0,2,3,4,7,8,10,12,15,16,18,21,23,26,31],[0,2,3,4,12,16,18,20,21,22,23,26,30,31],[0,2,3,8,10,12,15,16,18,21,23,24,26,29,31],[0,2,3,12,14,15,16,18,21,23,26,28,29,30,31],[0,3,4,7,8,11,12,15,16,19,21,23,26,27,31],[0,3,4,7,12,15,16,19,20,21,23,26,27,30,31],[0,3,8,11,12,15,16,19,21,23,24,26,27,29,31],[0,3,12,15,16,19,21,23,26,27,28,29,30,31]]
  | 67112968 => [[0,2,3,8,10,12,15,26,31],[0,2,3,12,14,15,26,30,31],[0,3,8,11,12,15,26,27,31],[0,3,12,15,26,27,30,31]]
  | 8200 => [[0,1,3,13,31],[0,3,13,15,31]]
  | 2105352 => [[0,1,3,5,13,15,21,31],[0,1,3,5,13,21,23,31],[0,1,3,13,15,21,29,31],[0,1,3,13,21,23,29,31],[0,3,5,7,13,15,21,23,31],[0,3,13,15,21,23,29,31]]
  | 69214216 => [[0,1,2,3,5,8,10,13,15,16,21,26,31],[0,1,2,3,5,8,13,16,18,21,23,26,31],[0,1,2,3,8,10,13,15,16,21,24,26,29,31],[0,1,2,3,8,13,16,18,21,23,24,26,29,31],[0,1,3,5,8,9,13,16,17,21,26,27,31],[0,1,3,5,8,9,13,16,19,21,23,26,27,31],[0,1,3,5,8,11,13,15,16,17,21,26,27,31],[0,1,3,8,9,11,13,15,21,26,27,29,31],[0,1,3,8,9,13,16,17,21,24,25,26,27,29,31],[0,1,3,8,9,13,21,23,26,27,29,31],[0,1,3,13,15,16,17,21,26,27,29,31],[0,1,3,13,16,17,19,21,23,26,27,29,31],[0,2,3,5,7,8,10,13,15,16,18,21,23,26,31],[0,2,3,8,10,13,15,16,18,21,23,24,26,29,31],[0,3,5,7,8,11,13,15,16,19,21,23,26,27,31],[0,3,8,11,13,15,16,19,21,23,24,26,27,29,31]]
  | 67117064 => [[0,1,2,3,8,13,26,31],[0,1,3,8,9,13,26,27,31],[0,2,3,8,10,13,15,26,31],[0,3,8,11,13,15,26,27,31]]
  | 16392 => [[0,2,3,14,31],[0,3,14,15,31]]
  | 16793608 => [[0,2,3,8,10,14,24,27,31],[0,2,3,14,24,26,27,30,31],[0,3,8,11,14,15,24,27,31],[0,3,14,15,24,27,30,31]]
  | 2097160 => [[0,1,3,21,31],[0,3,21,23,31]]
  | 69206024 => [[0,1,2,3,16,21,26,31],[0,1,3,16,17,21,26,27,31],[0,2,3,16,18,21,23,26,31],[0,3,16,19,21,23,26,27,31]]
  | 16777224 => [[0,3,24,27,31]]
  | 67108872 => [[0,2,3,26,31],[0,3,26,27,31]]
  | 32 => [[0,5,31]]
  | 16416 => [[0,4,5,14,31],[0,5,14,15,31]]
  | 16793632 => [[0,4,5,8,12,14,24,29,31],[0,4,5,14,24,28,29,30,31],[0,5,8,13,14,15,24,29,31],[0,5,14,15,24,29,30,31]]
  | 16777248 => [[0,5,24,29,31]]
  | 4096 => [[0,12,31]]
  | 2101248 => [[0,4,12,21,31],[0,12,21,29,31]]
  | 69210112 => [[0,4,8,12,16,21,26,31],[0,4,12,16,20,21,26,30,31],[0,8,12,16,21,24,26,29,31],[0,12,16,21,26,28,29,30,31]]
  | 67112960 => [[0,8,12,26,31],[0,12,26,30,31]]
  | 8192 => [[0,13,31]]
  | 2105344 => [[0,5,13,21,31],[0,13,21,29,31]]
  | 69214208 => [[0,5,8,13,16,21,26,31],[0,8,13,16,21,24,26,29,31]]
  | 67117056 => [[0,8,13,26,31]]
  | 16384 => [[0,14,31]]
  | 16793600 => [[0,8,14,24,31],[0,14,24,30,31]]
  | 2097152 => [[0,21,31]]
  | 69206016 => [[0,16,21,26,31]]
  | 16777216 => [[0,24,31]]
  | 67108864 => [[0,26,31]]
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
private theorem bankStep69210120 : poolStep bankPool [3,12,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67112968 : poolStep bankPool [3,12,26] = true := by decide +kernel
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
private theorem bankStep67117064 : poolStep bankPool [3,13,26] = true := by decide +kernel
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
private theorem bankStep69206024 : poolStep bankPool [3,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777224 : poolStep bankPool [3,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67108872 : poolStep bankPool [3,26] = true := by decide +kernel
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
private theorem bankStep2101248 : poolStep bankPool [12,21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69210112 : poolStep bankPool [12,21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67112960 : poolStep bankPool [12,26] = true := by decide +kernel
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
private theorem bankStep67117056 : poolStep bankPool [13,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16384 : poolStep bankPool [14] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16793600 : poolStep bankPool [14,24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep2097152 : poolStep bankPool [21] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep69206016 : poolStep bankPool [21,26] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep16777216 : poolStep bankPool [24] = true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 80000 in
private theorem bankStep67108864 : poolStep bankPool [26] = true := by decide +kernel
private theorem canonicalSteps16793640 : ([3,5,14,24] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep32,bankStep40,bankStep16384,bankStep16392,bankStep16416,bankStep16424,bankStep16777216,bankStep16777224,bankStep16777248,bankStep16777256,bankStep16793600,bankStep16793608,bankStep16793632,bankStep16793640,Bool.true_and]
private theorem canonicalSteps69210120 : ([3,12,21,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[26],[3,26],[12,26],[3,12,26],[21,26],[3,21,26],[12,21,26],[3,12,21,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep4096,bankStep4104,bankStep2097152,bankStep2097160,bankStep2101248,bankStep2101256,bankStep67108864,bankStep67108872,bankStep67112960,bankStep67112968,bankStep69206016,bankStep69206024,bankStep69210112,bankStep69210120,Bool.true_and]
private theorem canonicalSteps69214216 : ([3,13,21,26] : List Nat).sublists.all (poolStep bankPool) = true := by
  change [[],[3],[13],[3,13],[21],[3,21],[13,21],[3,13,21],[26],[3,26],[13,26],[3,13,26],[21,26],[3,21,26],[13,21,26],[3,13,21,26]].all (poolStep bankPool) = true
  simp only [List.all_cons,List.all_nil,bankStep0,bankStep8,bankStep8192,bankStep8200,bankStep2097152,bankStep2097160,bankStep2105344,bankStep2105352,bankStep67108864,bankStep67108872,bankStep67117056,bankStep67117064,bankStep69206016,bankStep69206024,bankStep69214208,bankStep69214216,Bool.true_and]
private def perm01234 (i : Fin 5) : Fin 5 := ([0,1,2,3,4] : List (Fin 5))[i.val]!
private theorem perm01234Surj : Function.Surjective perm01234 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01234 i = j
  decide +kernel
private theorem rowAxis0Canonical : excludesAxis 29993153 false [3,12,21,26] := fun t v c nd => axis_impossible 29993153 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis0 : excludesAxis 29993153 false [3,12,21,26] :=
  reindexAxis perm01234 perm01234Surj (by decide +kernel) (by decide +kernel) rowAxis0Canonical
private def perm01324 (i : Fin 5) : Fin 5 := ([0,1,3,2,4] : List (Fin 5))[i.val]!
private theorem perm01324Surj : Function.Surjective perm01324 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01324 i = j
  decide +kernel
private theorem rowAxis1Canonical : excludesAxis 29707457 false [3,12,21,26] := fun t v c nd => axis_impossible 29707457 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis1 : excludesAxis 29993153 false [3,12,22,25] :=
  reindexAxis perm01324 perm01324Surj (by decide +kernel) (by decide +kernel) rowAxis1Canonical
private def perm01243 (i : Fin 5) : Fin 5 := ([0,1,2,4,3] : List (Fin 5))[i.val]!
private theorem perm01243Surj : Function.Surjective perm01243 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01243 i = j
  decide +kernel
private theorem rowAxis2Canonical : excludesAxis 20850881 false [3,12,21,26] := fun t v c nd => axis_impossible 20850881 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis2 : excludesAxis 29993153 false [3,13,20,26] :=
  reindexAxis perm01243 perm01243Surj (by decide +kernel) (by decide +kernel) rowAxis2Canonical
private def perm01342 (i : Fin 5) : Fin 5 := ([0,1,3,4,2] : List (Fin 5))[i.val]!
private theorem perm01342Surj : Function.Surjective perm01342 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01342 i = j
  decide +kernel
private theorem rowAxis3Canonical : excludesAxis 11422913 false [3,12,21,26] := fun t v c nd => axis_impossible 11422913 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis3 : excludesAxis 29993153 false [3,13,22,24] :=
  reindexAxis perm01342 perm01342Surj (by decide +kernel) (by decide +kernel) rowAxis3Canonical
private def perm01423 (i : Fin 5) : Fin 5 := ([0,1,4,2,3] : List (Fin 5))[i.val]!
private theorem perm01423Surj : Function.Surjective perm01423 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01423 i = j
  decide +kernel
private theorem rowAxis4Canonical : excludesAxis 20279489 false [3,12,21,26] := fun t v c nd => axis_impossible 20279489 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis4 : excludesAxis 29993153 false [3,14,20,25] :=
  reindexAxis perm01423 perm01423Surj (by decide +kernel) (by decide +kernel) rowAxis4Canonical
private def perm01432 (i : Fin 5) : Fin 5 := ([0,1,4,3,2] : List (Fin 5))[i.val]!
private theorem perm01432Surj : Function.Surjective perm01432 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm01432 i = j
  decide +kernel
private theorem rowAxis5Canonical : excludesAxis 11137217 false [3,12,21,26] := fun t v c nd => axis_impossible 11137217 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis5 : excludesAxis 29993153 false [3,14,21,24] :=
  reindexAxis perm01432 perm01432Surj (by decide +kernel) (by decide +kernel) rowAxis5Canonical
private def perm02134 (i : Fin 5) : Fin 5 := ([0,2,1,3,4] : List (Fin 5))[i.val]!
private theorem perm02134Surj : Function.Surjective perm02134 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02134 i = j
  decide +kernel
private theorem rowAxis6Canonical : excludesAxis 29989185 false [3,12,21,26] := fun t v c nd => axis_impossible 29989185 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis6 : excludesAxis 29993153 false [5,10,19,28] :=
  reindexAxis perm02134 perm02134Surj (by decide +kernel) (by decide +kernel) rowAxis6Canonical
private def perm02314 (i : Fin 5) : Fin 5 := ([0,2,3,1,4] : List (Fin 5))[i.val]!
private theorem perm02314Surj : Function.Surjective perm02314 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02314 i = j
  decide +kernel
private theorem rowAxis7Canonical : excludesAxis 29576513 false [3,12,21,26] := fun t v c nd => axis_impossible 29576513 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis7 : excludesAxis 29993153 false [5,10,22,25] :=
  reindexAxis perm02314 perm02314Surj (by decide +kernel) (by decide +kernel) rowAxis7Canonical
private def perm02143 (i : Fin 5) : Fin 5 := ([0,2,1,4,3] : List (Fin 5))[i.val]!
private theorem perm02143Surj : Function.Surjective perm02143 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02143 i = j
  decide +kernel
private theorem rowAxis8Canonical : excludesAxis 20846913 false [3,12,21,26] := fun t v c nd => axis_impossible 20846913 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis8 : excludesAxis 29993153 false [5,11,18,28] :=
  reindexAxis perm02143 perm02143Surj (by decide +kernel) (by decide +kernel) rowAxis8Canonical
private def perm02341 (i : Fin 5) : Fin 5 := ([0,2,3,4,1] : List (Fin 5))[i.val]!
private theorem perm02341Surj : Function.Surjective perm02341 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02341 i = j
  decide +kernel
private theorem rowAxis9Canonical : excludesAxis 7228737 false [3,12,21,26] := fun t v c nd => axis_impossible 7228737 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis9 : excludesAxis 29993153 false [5,11,22,24] :=
  reindexAxis perm02341 perm02341Surj (by decide +kernel) (by decide +kernel) rowAxis9Canonical
private def perm02413 (i : Fin 5) : Fin 5 := ([0,2,4,1,3] : List (Fin 5))[i.val]!
private theorem perm02413Surj : Function.Surjective perm02413 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02413 i = j
  decide +kernel
private theorem rowAxis10Canonical : excludesAxis 20148545 false [3,12,21,26] := fun t v c nd => axis_impossible 20148545 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis10 : excludesAxis 29993153 false [5,14,18,25] :=
  reindexAxis perm02413 perm02413Surj (by decide +kernel) (by decide +kernel) rowAxis10Canonical
private def perm02431 (i : Fin 5) : Fin 5 := ([0,2,4,3,1] : List (Fin 5))[i.val]!
private theorem perm02431Surj : Function.Surjective perm02431 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm02431 i = j
  decide +kernel
private theorem rowAxis11Canonical : excludesAxis 6943041 false [3,12,21,26] := fun t v c nd => axis_impossible 6943041 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis11 : excludesAxis 29993153 false [5,14,19,24] :=
  reindexAxis perm02431 perm02431Surj (by decide +kernel) (by decide +kernel) rowAxis11Canonical
private def perm12430 (i : Fin 5) : Fin 5 := ([1,2,4,3,0] : List (Fin 5))[i.val]!
private theorem perm12430Surj : Function.Surjective perm12430 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm12430 i = j
  decide +kernel
private theorem rowAxis12Canonical : excludesAxis 1700166 false [3,5,14,24] := fun t v c nd => axis_impossible 1700166 false [3,5,14,24] bankPool canonicalSteps16793640 (by decide +kernel) v c nd
private theorem rowAxis12 : excludesAxis 29993153 false [6,9,18,28] :=
  reindexAxis perm12430 perm12430Surj (by decide +kernel) (by decide +kernel) rowAxis12Canonical
private def perm03124 (i : Fin 5) : Fin 5 := ([0,3,1,2,4] : List (Fin 5))[i.val]!
private theorem perm03124Surj : Function.Surjective perm03124 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03124 i = j
  decide +kernel
private theorem rowAxis13Canonical : excludesAxis 29694561 false [3,12,21,26] := fun t v c nd => axis_impossible 29694561 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis13 : excludesAxis 29993153 false [6,9,19,28] :=
  reindexAxis perm03124 perm03124Surj (by decide +kernel) (by decide +kernel) rowAxis13Canonical
private def perm21430 (i : Fin 5) : Fin 5 := ([2,1,4,3,0] : List (Fin 5))[i.val]!
private theorem perm21430Surj : Function.Surjective perm21430 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm21430 i = j
  decide +kernel
private theorem rowAxis14Canonical : excludesAxis 1700042 false [3,5,14,24] := fun t v c nd => axis_impossible 1700042 false [3,5,14,24] bankPool canonicalSteps16793640 (by decide +kernel) v c nd
private theorem rowAxis14 : excludesAxis 29993153 false [6,9,20,26] :=
  reindexAxis perm21430 perm21430Surj (by decide +kernel) (by decide +kernel) rowAxis14Canonical
private def perm03214 (i : Fin 5) : Fin 5 := ([0,3,2,1,4] : List (Fin 5))[i.val]!
private theorem perm03214Surj : Function.Surjective perm03214 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03214 i = j
  decide +kernel
private theorem rowAxis15Canonical : excludesAxis 29567585 false [3,12,21,26] := fun t v c nd => axis_impossible 29567585 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis15 : excludesAxis 29993153 false [6,9,21,26] :=
  reindexAxis perm03214 perm03214Surj (by decide +kernel) (by decide +kernel) rowAxis15Canonical
private def perm04123 (i : Fin 5) : Fin 5 := ([0,4,1,2,3] : List (Fin 5))[i.val]!
private theorem perm04123Surj : Function.Surjective perm04123 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04123 i = j
  decide +kernel
private theorem rowAxis16Canonical : excludesAxis 20257665 false [3,12,21,26] := fun t v c nd => axis_impossible 20257665 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis16 : excludesAxis 29993153 false [6,11,17,28] :=
  reindexAxis perm04123 perm04123Surj (by decide +kernel) (by decide +kernel) rowAxis16Canonical
private def perm12340 (i : Fin 5) : Fin 5 := ([1,2,3,4,0] : List (Fin 5))[i.val]!
private theorem perm12340Surj : Function.Surjective perm12340 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm12340 i = j
  decide +kernel
private theorem rowAxis17Canonical : excludesAxis 1985862 false [3,12,21,26] := fun t v c nd => axis_impossible 1985862 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis17 : excludesAxis 29993153 false [6,11,21,24] :=
  reindexAxis perm12340 perm12340Surj (by decide +kernel) (by decide +kernel) rowAxis17Canonical
private def perm04213 (i : Fin 5) : Fin 5 := ([0,4,2,1,3] : List (Fin 5))[i.val]!
private theorem perm04213Surj : Function.Surjective perm04213 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04213 i = j
  decide +kernel
private theorem rowAxis18Canonical : excludesAxis 20130689 false [3,12,21,26] := fun t v c nd => axis_impossible 20130689 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis18 : excludesAxis 29993153 false [6,13,17,26] :=
  reindexAxis perm04213 perm04213Surj (by decide +kernel) (by decide +kernel) rowAxis18Canonical
private theorem rowAxis19Canonical : excludesAxis 1700166 false [3,12,21,26] := fun t v c nd => axis_impossible 1700166 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis19 : excludesAxis 29993153 false [6,13,19,24] :=
  reindexAxis perm12430 perm12430Surj (by decide +kernel) (by decide +kernel) rowAxis19Canonical
private def perm03142 (i : Fin 5) : Fin 5 := ([0,3,1,4,2] : List (Fin 5))[i.val]!
private theorem perm03142Surj : Function.Surjective perm03142 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03142 i = j
  decide +kernel
private theorem rowAxis20Canonical : excludesAxis 11410017 false [3,12,21,26] := fun t v c nd => axis_impossible 11410017 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis20 : excludesAxis 29993153 false [7,9,18,28] :=
  reindexAxis perm03142 perm03142Surj (by decide +kernel) (by decide +kernel) rowAxis20Canonical
private def perm03241 (i : Fin 5) : Fin 5 := ([0,3,2,4,1] : List (Fin 5))[i.val]!
private theorem perm03241Surj : Function.Surjective perm03241 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03241 i = j
  decide +kernel
private theorem rowAxis21Canonical : excludesAxis 7219809 false [3,12,21,26] := fun t v c nd => axis_impossible 7219809 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis21 : excludesAxis 29993153 false [7,9,20,26] :=
  reindexAxis perm03241 perm03241Surj (by decide +kernel) (by decide +kernel) rowAxis21Canonical
private def perm04132 (i : Fin 5) : Fin 5 := ([0,4,1,3,2] : List (Fin 5))[i.val]!
private theorem perm04132Surj : Function.Surjective perm04132 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04132 i = j
  decide +kernel
private theorem rowAxis22Canonical : excludesAxis 11115393 false [3,12,21,26] := fun t v c nd => axis_impossible 11115393 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis22 : excludesAxis 29993153 false [7,10,17,28] :=
  reindexAxis perm04132 perm04132Surj (by decide +kernel) (by decide +kernel) rowAxis22Canonical
private def perm13240 (i : Fin 5) : Fin 5 := ([1,3,2,4,0] : List (Fin 5))[i.val]!
private theorem perm13240Surj : Function.Surjective perm13240 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm13240 i = j
  decide +kernel
private theorem rowAxis23Canonical : excludesAxis 1976934 false [3,12,21,26] := fun t v c nd => axis_impossible 1976934 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis23 : excludesAxis 29993153 false [7,10,20,25] :=
  reindexAxis perm13240 perm13240Surj (by decide +kernel) (by decide +kernel) rowAxis23Canonical
private def perm04231 (i : Fin 5) : Fin 5 := ([0,4,2,3,1] : List (Fin 5))[i.val]!
private theorem perm04231Surj : Function.Surjective perm04231 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04231 i = j
  decide +kernel
private theorem rowAxis24Canonical : excludesAxis 6925185 false [3,12,21,26] := fun t v c nd => axis_impossible 6925185 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis24 : excludesAxis 29993153 false [7,12,17,26] :=
  reindexAxis perm04231 perm04231Surj (by decide +kernel) (by decide +kernel) rowAxis24Canonical
private def perm14230 (i : Fin 5) : Fin 5 := ([1,4,2,3,0] : List (Fin 5))[i.val]!
private theorem perm14230Surj : Function.Surjective perm14230 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm14230 i = j
  decide +kernel
private theorem rowAxis25Canonical : excludesAxis 1682310 false [3,12,21,26] := fun t v c nd => axis_impossible 1682310 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis25 : excludesAxis 29993153 false [7,12,18,25] :=
  reindexAxis perm14230 perm14230Surj (by decide +kernel) (by decide +kernel) rowAxis25Canonical
private def perm41230 (i : Fin 5) : Fin 5 := ([4,1,2,3,0] : List (Fin 5))[i.val]!
private theorem perm41230Surj : Function.Surjective perm41230 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm41230 i = j
  decide +kernel
private def quota16793640P0 : Nat → Pool
  | 1 => [[0,31]]
  | 2 => [[0,31]]
  | 3 => [[0,31]]
  | 4 => [[0,31]]
  | 5 => [[0,31]]
  | 6 => [[0,31]]
  | 7 => [[0,31]]
  | 8 => [[0,31]]
  | 9 => [[0,31]]
  | _ => []
private def quota16793640P8 : Nat → Pool
  | 1 => [[0,31],[3]]
  | 2 => [[0,3],[0,31],[3,31]]
  | 3 => [[0,3,31]]
  | 4 => [[0,3,31]]
  | 5 => [[0,3,31]]
  | 6 => [[0,3,31]]
  | 7 => [[0,3,31]]
  | 8 => [[0,3,31]]
  | 9 => [[0,3,31]]
  | _ => []
private def quota16793640P32 : Nat → Pool
  | 1 => [[0,31],[5]]
  | 2 => [[0,5],[0,31],[5,31]]
  | 3 => [[0,5,31]]
  | 4 => [[0,5,31]]
  | 5 => [[0,5,31]]
  | 6 => [[0,5,31]]
  | 7 => [[0,5,31]]
  | 8 => [[0,5,31]]
  | 9 => [[0,5,31]]
  | _ => []
private def quota16793640P40 : Nat → Pool
  | 1 => [[0,31],[3],[5]]
  | 2 => [[0,3],[0,5],[0,31],[3,31],[5,31],[1],[7]]
  | 3 => [[0,3,31],[0,5,31],[0,1],[0,7],[1,3],[1,5],[1,31],[3,7],[5,7],[7,31]]
  | 4 => [[0,3,5,7],[1,3,5,31],[0,1,3],[0,1,5],[0,1,31],[0,3,31],[0,5,31],[0,7,31],[3,7,31],[5,7,31]]
  | 5 => [[0,1,3,5,31],[0,3,5,7,31]]
  | 6 => [[0,1,3,5,31],[0,3,5,7,31]]
  | 7 => [[0,1,3,5,31],[0,3,5,7,31]]
  | 8 => [[0,1,3,5,31],[0,3,5,7,31]]
  | 9 => [[0,1,3,5,31],[0,3,5,7,31]]
  | _ => []
private def quota16793640P16384 : Nat → Pool
  | 1 => [[0,31],[14]]
  | 2 => [[0,14],[0,31],[14,31]]
  | 3 => [[0,14,31]]
  | 4 => [[0,14,31]]
  | 5 => [[0,14,31]]
  | 6 => [[0,14,31]]
  | 7 => [[0,14,31]]
  | 8 => [[0,14,31]]
  | 9 => [[0,14,31]]
  | _ => []
private def quota16793640P16392 : Nat → Pool
  | 1 => [[0,31],[3],[14]]
  | 2 => [[0,3],[0,14],[0,31],[3,31],[14,31],[2],[15]]
  | 3 => [[0,3,31],[0,14,31],[0,2],[0,15],[2,3],[2,14],[2,31],[3,15],[14,15],[15,31]]
  | 4 => [[0,3,14,15],[2,3,14,31],[0,2,3],[0,2,14],[0,2,31],[0,3,31],[0,14,31],[0,15,31],[3,15,31],[14,15,31]]
  | 5 => [[0,2,3,14,31],[0,3,14,15,31]]
  | 6 => [[0,2,3,14,31],[0,3,14,15,31]]
  | 7 => [[0,2,3,14,31],[0,3,14,15,31]]
  | 8 => [[0,2,3,14,31],[0,3,14,15,31]]
  | 9 => [[0,2,3,14,31],[0,3,14,15,31]]
  | _ => []
private def quota16793640P16416 : Nat → Pool
  | 1 => [[0,31],[5],[14]]
  | 2 => [[0,5],[0,14],[0,31],[5,31],[14,31],[4],[15]]
  | 3 => [[0,5,31],[0,14,31],[0,4],[0,15],[4,5],[4,14],[4,31],[5,15],[14,15],[15,31]]
  | 4 => [[0,5,14,15],[4,5,14,31],[0,4,5],[0,4,14],[0,4,31],[0,5,31],[0,14,31],[0,15,31],[5,15,31],[14,15,31]]
  | 5 => [[0,4,5,14,31],[0,5,14,15,31]]
  | 6 => [[0,4,5,14,31],[0,5,14,15,31]]
  | 7 => [[0,4,5,14,31],[0,5,14,15,31]]
  | 8 => [[0,4,5,14,31],[0,5,14,15,31]]
  | 9 => [[0,4,5,14,31],[0,5,14,15,31]]
  | _ => []
private def quota16793640P16424 : Nat → Pool
  | 1 => [[0,31],[3],[5],[14]]
  | 2 => [[0,3],[0,5],[0,14],[0,31],[3,31],[5,31],[14,31],[1],[2],[4],[7],[15]]
  | 3 => [[0,3,31],[0,5,31],[0,14,31],[0,1],[0,2],[0,4],[0,7],[0,15],[1,3],[1,5],[1,31],[2,3],[2,14],[2,31],[3,7],[3,15],[4,5],[4,14],[4,31],[5,7],[5,15],[7,31],[14,15],[15,31],[6]]
  | 4 => [[0,3,5,7],[0,3,14,15],[0,5,14,15],[1,3,5,31],[2,3,14,31],[4,5,14,31],[0,1,3],[0,1,5],[0,1,31],[0,2,3],[0,2,14],[0,2,31],[0,3,31],[0,4,5],[0,4,14],[0,4,31],[0,5,31],[0,7,31],[0,14,31],[0,15,31],[3,7,31],[3,15,31],[5,7,31],[5,15,31],[14,15,31],[0,6],[1,15],[2,6],[2,7],[4,6],[4,7],[6,7],[6,14],[6,31],[7,15]]
  | 5 => [[0,1,3,5,31],[0,2,3,14,31],[0,3,5,7,31],[0,3,14,15,31],[0,4,5,14,31],[0,5,14,15,31],[0,1,2,3],[0,1,4,5],[0,1,14,15],[0,1,14,31],[0,2,4,6],[0,2,4,14],[0,2,5,7],[0,2,5,31],[0,3,4,7],[0,3,4,31],[0,7,14,15],[1,3,5,15],[2,3,6,7],[2,3,14,15],[2,7,14,15],[4,5,6,7],[4,5,14,15],[4,7,14,15],[6,7,14,31],[0,6,7],[0,6,14],[0,6,31],[1,15,31],[2,6,14],[2,6,31],[2,7,31],[3,7,15],[4,6,14],[4,6,31],[4,7,31],[5,7,15],[7,15,31]]
  | 6 => [[0,1,2,3,4,5,14,31],[0,1,2,3,5,14,15],[0,1,3,4,5,14,15],[0,2,3,4,5,6,7],[0,2,5,7,14,15],[0,3,4,7,14,15],[0,3,5,7,14,15],[2,3,6,7,14,31],[2,3,7,14,15,31],[4,5,6,7,14,31],[4,5,7,14,15,31],[0,1,14,15,31],[0,2,4,6,14],[0,2,4,6,31],[0,2,5,7,31],[0,3,4,7,31],[0,3,5,7,31],[0,3,14,15,31],[0,5,14,15,31],[0,6,7,14,31],[0,7,14,15,31],[1,3,5,15,31]]
  | 7 => [[0,2,3,4,5,6,7,14,31],[0,1,2,3,4,5,14,31],[0,1,2,3,5,14,15,31],[0,1,3,4,5,14,15,31],[0,2,3,5,7,14,15,31],[0,3,4,5,7,14,15,31]]
  | 8 => [[0,2,3,4,5,6,7,14,31],[0,1,2,3,4,5,14,31],[0,1,2,3,5,14,15,31],[0,1,3,4,5,14,15,31],[0,2,3,5,7,14,15,31],[0,3,4,5,7,14,15,31]]
  | 9 => [[0,2,3,4,5,6,7,14,31],[0,1,2,3,4,5,14,31],[0,1,2,3,5,14,15,31],[0,1,3,4,5,14,15,31],[0,2,3,5,7,14,15,31],[0,3,4,5,7,14,15,31]]
  | _ => []
private def quota16793640P16777216 : Nat → Pool
  | 1 => [[0,31],[24]]
  | 2 => [[0,24],[0,31],[24,31]]
  | 3 => [[0,24,31]]
  | 4 => [[0,24,31]]
  | 5 => [[0,24,31]]
  | 6 => [[0,24,31]]
  | 7 => [[0,24,31]]
  | 8 => [[0,24,31]]
  | 9 => [[0,24,31]]
  | _ => []
private def quota16793640P16777224 : Nat → Pool
  | 1 => [[0,31],[3],[24]]
  | 2 => [[0,3],[0,24],[0,31],[3,31],[24,31],[27]]
  | 3 => [[0,3,31],[0,24,31],[0,27],[3,27],[24,27],[27,31]]
  | 4 => [[0,3,24,27],[0,3,24,31],[0,27,31],[3,27,31],[24,27,31]]
  | 5 => [[0,3,24,27,31]]
  | 6 => [[0,3,24,27,31]]
  | 7 => [[0,3,24,27,31]]
  | 8 => [[0,3,24,27,31]]
  | 9 => [[0,3,24,27,31]]
  | _ => []
private def quota16793640P16777248 : Nat → Pool
  | 1 => [[0,31],[5],[24]]
  | 2 => [[0,5],[0,24],[0,31],[5,31],[24,31],[29]]
  | 3 => [[0,5,31],[0,24,31],[0,29],[5,29],[24,29],[29,31]]
  | 4 => [[0,5,24,29],[0,5,24,31],[0,29,31],[5,29,31],[24,29,31]]
  | 5 => [[0,5,24,29,31]]
  | 6 => [[0,5,24,29,31]]
  | 7 => [[0,5,24,29,31]]
  | 8 => [[0,5,24,29,31]]
  | 9 => [[0,5,24,29,31]]
  | _ => []
private def quota16793640P16777256 : Nat → Pool
  | 1 => [[0,31],[3],[5],[24]]
  | 2 => [[0,3],[0,5],[0,24],[0,31],[3,31],[5,31],[24,31],[1],[7],[27],[29]]
  | 3 => [[0,3,31],[0,5,31],[0,24,31],[0,1],[0,7],[0,27],[0,29],[1,3],[1,5],[1,31],[3,7],[3,27],[5,7],[5,29],[7,31],[24,27],[24,29],[27,31],[29,31],[25]]
  | 4 => [[0,3,5,7],[0,3,24,27],[0,3,24,31],[0,5,24,29],[0,5,24,31],[1,3,5,31],[0,1,3],[0,1,5],[0,1,31],[0,7,31],[0,27,31],[0,29,31],[3,7,31],[3,27,31],[5,7,31],[5,29,31],[24,27,31],[24,29,31],[0,25],[1,25],[1,27],[1,29],[24,25],[25,27],[25,29],[25,31]]
  | 5 => [[0,1,3,5,31],[0,3,5,7,31],[0,3,24,27,31],[0,5,24,29,31],[0,1,24,25],[0,1,24,27],[0,1,24,29],[0,1,24,31],[0,3,29,31],[0,5,27,31],[0,7,24,31],[1,3,25,27],[1,3,29,31],[1,5,25,29],[1,5,27,31],[3,7,27,31],[5,7,29,31],[24,27,29,31],[25,27,29,31],[0,25,27],[0,25,29],[0,25,31],[1,25,31],[24,25,27],[24,25,29],[24,25,31]]
  | 6 => [[0,3,5,7,24,27,29,31],[1,3,5,25,27,29,31],[0,1,3,5,24,31],[0,1,3,24,25,27],[0,1,3,24,29,31],[0,1,5,24,25,29],[0,1,5,24,27,31],[0,1,24,25,31],[0,25,27,29,31],[24,25,27,29,31]]
  | 7 => [[0,1,3,5,24,25,27,29,31],[0,3,5,7,24,27,29,31]]
  | 8 => [[0,1,3,5,24,25,27,29,31],[0,3,5,7,24,27,29,31]]
  | 9 => [[0,1,3,5,24,25,27,29,31],[0,3,5,7,24,27,29,31]]
  | _ => []
private def quota16793640P16793600 : Nat → Pool
  | 1 => [[0,31],[14],[24]]
  | 2 => [[0,14],[0,24],[0,31],[14,31],[24,31],[8],[30]]
  | 3 => [[0,14,31],[0,24,31],[0,8],[0,30],[8,14],[8,24],[8,31],[14,30],[24,30],[30,31]]
  | 4 => [[0,14,24,30],[8,14,24,31],[0,8,14],[0,8,24],[0,8,31],[0,14,31],[0,24,31],[0,30,31],[14,30,31],[24,30,31]]
  | 5 => [[0,8,14,24,31],[0,14,24,30,31]]
  | 6 => [[0,8,14,24,31],[0,14,24,30,31]]
  | 7 => [[0,8,14,24,31],[0,14,24,30,31]]
  | 8 => [[0,8,14,24,31],[0,14,24,30,31]]
  | 9 => [[0,8,14,24,31],[0,14,24,30,31]]
  | _ => []
private def quota16793640P16793608 : Nat → Pool
  | 1 => [[0,31],[3],[14],[24]]
  | 2 => [[0,3],[0,14],[0,24],[0,31],[3,31],[14,31],[24,31],[2],[8],[15],[27],[30]]
  | 3 => [[0,3,31],[0,14,31],[0,24,31],[0,2],[0,8],[0,15],[0,27],[0,30],[2,3],[2,14],[2,31],[3,15],[3,27],[8,14],[8,24],[8,31],[14,15],[14,30],[15,31],[24,27],[24,30],[27,31],[30,31],[10],[11],[26]]
  | 4 => [[0,3,14,15],[0,3,24,27],[0,3,24,31],[0,14,24,30],[2,3,14,31],[8,14,24,31],[0,2,3],[0,2,14],[0,2,31],[0,8,14],[0,8,24],[0,8,31],[0,14,31],[0,15,31],[0,27,31],[0,30,31],[3,15,31],[3,27,31],[14,15,31],[14,30,31],[24,27,31],[24,30,31],[0,10],[0,11],[0,26],[2,10],[2,26],[2,30],[3,11],[8,10],[8,11],[8,15],[10,14],[10,27],[10,31],[11,15],[11,27],[11,31],[24,26],[26,27],[26,30],[26,31]]
  | 5 => [[0,2,3,14,31],[0,3,14,15,31],[0,3,24,27,31],[0,8,14,24,31],[0,14,24,30,31],[0,2,8,10],[0,2,8,14],[0,2,24,26],[0,2,24,30],[0,2,24,31],[0,3,8,11],[0,3,8,15],[0,3,8,31],[0,3,30,31],[0,14,27,31],[0,15,24,31],[2,3,10,27],[2,3,26,27],[2,3,30,31],[2,14,26,30],[3,15,27,31],[8,10,24,27],[8,11,14,15],[8,11,24,27],[8,15,24,31],[10,14,27,31],[11,15,27,31],[14,15,30,31],[24,27,30,31],[26,27,30,31],[0,10,14],[0,10,27],[0,10,31],[0,11,15],[0,11,27],[0,11,31],[0,26,27],[0,26,30],[0,26,31],[2,10,14],[2,10,31],[2,26,31],[3,11,15],[3,11,27],[3,11,31],[8,10,14],[8,10,31],[8,11,31],[24,26,27],[24,26,30],[24,26,31]]
  | 6 => [[0,3,14,15,24,27,30,31],[0,2,3,8,10,24,27],[0,2,3,8,14,24,31],[2,3,14,26,27,30,31],[8,11,14,15,24,27,31],[0,2,3,24,26,27],[0,2,3,24,30,31],[0,2,14,24,26,30],[0,3,8,11,14,15],[0,3,8,11,24,27],[0,3,8,15,24,31],[2,3,10,14,27,31],[8,10,14,24,27,31],[0,2,8,10,14],[0,2,8,10,31],[0,2,24,26,31],[0,3,8,11,31],[0,10,14,27,31],[0,11,15,27,31],[0,26,27,30,31],[3,11,15,27,31],[24,26,27,30,31]]
  | 7 => [[0,2,3,8,10,14,24,27,31],[0,2,3,14,24,26,27,30,31],[0,3,8,11,14,15,24,27,31],[0,3,14,15,24,27,30,31]]
  | 8 => [[0,2,3,8,10,14,24,27,31],[0,2,3,14,24,26,27,30,31],[0,3,8,11,14,15,24,27,31],[0,3,14,15,24,27,30,31]]
  | 9 => [[0,2,3,8,10,14,24,27,31],[0,2,3,14,24,26,27,30,31],[0,3,8,11,14,15,24,27,31],[0,3,14,15,24,27,30,31]]
  | _ => []
private def quota16793640P16793632 : Nat → Pool
  | 1 => [[0,31],[5],[14],[24]]
  | 2 => [[0,5],[0,14],[0,24],[0,31],[5,31],[14,31],[24,31],[4],[8],[15],[29],[30]]
  | 3 => [[0,5,31],[0,14,31],[0,24,31],[0,4],[0,8],[0,15],[0,29],[0,30],[4,5],[4,14],[4,31],[5,15],[5,29],[8,14],[8,24],[8,31],[14,15],[14,30],[15,31],[24,29],[24,30],[29,31],[30,31],[12],[13],[28]]
  | 4 => [[0,5,14,15],[0,5,24,29],[0,5,24,31],[0,14,24,30],[4,5,14,31],[8,14,24,31],[0,4,5],[0,4,14],[0,4,31],[0,8,14],[0,8,24],[0,8,31],[0,14,31],[0,15,31],[0,29,31],[0,30,31],[5,15,31],[5,29,31],[14,15,31],[14,30,31],[24,29,31],[24,30,31],[0,12],[0,13],[0,28],[4,12],[4,28],[4,30],[5,13],[8,12],[8,13],[8,15],[12,14],[12,29],[12,31],[13,15],[13,29],[13,31],[24,28],[28,29],[28,30],[28,31]]
  | 5 => [[0,4,5,14,31],[0,5,14,15,31],[0,5,24,29,31],[0,8,14,24,31],[0,14,24,30,31],[0,4,8,12],[0,4,8,14],[0,4,24,28],[0,4,24,30],[0,4,24,31],[0,5,8,13],[0,5,8,15],[0,5,8,31],[0,5,30,31],[0,14,29,31],[0,15,24,31],[4,5,12,29],[4,5,28,29],[4,5,30,31],[4,14,28,30],[5,15,29,31],[8,12,24,29],[8,13,14,15],[8,13,24,29],[8,15,24,31],[12,14,29,31],[13,15,29,31],[14,15,30,31],[24,29,30,31],[28,29,30,31],[0,12,14],[0,12,29],[0,12,31],[0,13,15],[0,13,29],[0,13,31],[0,28,29],[0,28,30],[0,28,31],[4,12,14],[4,12,31],[4,28,31],[5,13,15],[5,13,29],[5,13,31],[8,12,14],[8,12,31],[8,13,31],[24,28,29],[24,28,30],[24,28,31]]
  | 6 => [[0,5,14,15,24,29,30,31],[0,4,5,8,12,24,29],[0,4,5,8,14,24,31],[4,5,14,28,29,30,31],[8,13,14,15,24,29,31],[0,4,5,24,28,29],[0,4,5,24,30,31],[0,4,14,24,28,30],[0,5,8,13,14,15],[0,5,8,13,24,29],[0,5,8,15,24,31],[4,5,12,14,29,31],[8,12,14,24,29,31],[0,4,8,12,14],[0,4,8,12,31],[0,4,24,28,31],[0,5,8,13,31],[0,12,14,29,31],[0,13,15,29,31],[0,28,29,30,31],[5,13,15,29,31],[24,28,29,30,31]]
  | 7 => [[0,4,5,8,12,14,24,29,31],[0,4,5,14,24,28,29,30,31],[0,5,8,13,14,15,24,29,31],[0,5,14,15,24,29,30,31]]
  | 8 => [[0,4,5,8,12,14,24,29,31],[0,4,5,14,24,28,29,30,31],[0,5,8,13,14,15,24,29,31],[0,5,14,15,24,29,30,31]]
  | 9 => [[0,4,5,8,12,14,24,29,31],[0,4,5,14,24,28,29,30,31],[0,5,8,13,14,15,24,29,31],[0,5,14,15,24,29,30,31]]
  | _ => []
private def quota16793640P16793640 : Nat → Pool
  | 1 => [[0,31],[3],[5],[14],[24]]
  | 2 => [[0,3],[0,5],[0,14],[0,24],[0,31],[3,31],[5,31],[14,31],[24,31],[1],[2],[4],[7],[8],[15],[27],[29],[30]]
  | 3 => [[0,3,31],[0,5,31],[0,14,31],[0,24,31],[0,1],[0,2],[0,4],[0,7],[0,8],[0,15],[0,27],[0,29],[0,30],[1,3],[1,5],[1,31],[2,3],[2,14],[2,31],[3,7],[3,15],[3,27],[4,5],[4,14],[4,31],[5,7],[5,15],[5,29],[7,31],[8,14],[8,24],[8,31],[14,15],[14,30],[15,31],[24,27],[24,29],[24,30],[27,31],[29,31],[30,31],[6],[10],[11],[12],[13],[25],[26],[28]]
  | 4 => [[0,3,5,7],[0,3,14,15],[0,3,24,27],[0,3,24,31],[0,5,14,15],[0,5,24,29],[0,5,24,31],[0,14,24,30],[1,3,5,31],[2,3,14,31],[4,5,14,31],[8,14,24,31],[0,1,3],[0,1,5],[0,1,31],[0,2,3],[0,2,14],[0,2,31],[0,4,5],[0,4,14],[0,4,31],[0,7,31],[0,8,14],[0,8,24],[0,8,31],[0,14,31],[0,15,31],[0,27,31],[0,29,31],[0,30,31],[3,7,31],[3,15,31],[3,27,31],[5,7,31],[5,15,31],[5,29,31],[14,15,31],[14,30,31],[24,27,31],[24,29,31],[24,30,31],[0,6],[0,10],[0,11],[0,12],[0,13],[0,25],[0,26],[0,28],[1,15],[1,25],[1,27],[1,29],[2,6],[2,7],[2,10],[2,26],[2,30],[3,11],[4,6],[4,7],[4,12],[4,28],[4,30],[5,13],[6,7],[6,14],[6,31],[7,15],[8,10],[8,11],[8,12],[8,13],[8,15],[10,14],[10,27],[10,31],[11,15],[11,27],[11,31],[12,14],[12,29],[12,31],[13,15],[13,29],[13,31],[24,25],[24,26],[24,28],[25,27],[25,29],[25,31],[26,27],[26,30],[26,31],[28,29],[28,30],[28,31],[9]]
  | 5 => [[0,1,3,5,31],[0,2,3,14,31],[0,3,5,7,31],[0,3,14,15,31],[0,3,24,27,31],[0,4,5,14,31],[0,5,14,15,31],[0,5,24,29,31],[0,8,14,24,31],[0,14,24,30,31],[0,1,2,3],[0,1,4,5],[0,1,14,15],[0,1,14,31],[0,1,24,25],[0,1,24,27],[0,1,24,29],[0,1,24,31],[0,2,4,6],[0,2,4,14],[0,2,5,7],[0,2,5,31],[0,2,8,10],[0,2,8,14],[0,2,24,26],[0,2,24,30],[0,2,24,31],[0,3,4,7],[0,3,4,31],[0,3,8,11],[0,3,8,15],[0,3,8,31],[0,3,29,31],[0,3,30,31],[0,4,8,12],[0,4,8,14],[0,4,24,28],[0,4,24,30],[0,4,24,31],[0,5,8,13],[0,5,8,15],[0,5,8,31],[0,5,27,31],[0,5,30,31],[0,7,14,15],[0,7,24,31],[0,14,27,31],[0,14,29,31],[0,15,24,31],[1,3,5,15],[1,3,25,27],[1,3,29,31],[1,5,25,29],[1,5,27,31],[2,3,6,7],[2,3,10,27],[2,3,14,15],[2,3,26,27],[2,3,30,31],[2,7,14,15],[2,14,26,30],[3,7,27,31],[3,15,27,31],[4,5,6,7],[4,5,12,29],[4,5,14,15],[4,5,28,29],[4,5,30,31],[4,7,14,15],[4,14,28,30],[5,7,29,31],[5,15,29,31],[6,7,14,31],[8,10,24,27],[8,11,14,15],[8,11,24,27],[8,12,24,29],[8,13,14,15],[8,13,24,29],[8,15,24,31],[10,14,27,31],[11,15,27,31],[12,14,29,31],[13,15,29,31],[14,15,30,31],[24,27,29,31],[24,27,30,31],[24,29,30,31],[25,27,29,31],[26,27,30,31],[28,29,30,31],[0,6,7],[0,6,14],[0,6,31],[0,10,14],[0,10,27],[0,10,31],[0,11,15],[0,11,27],[0,11,31],[0,12,14],[0,12,29],[0,12,31],[0,13,15],[0,13,29],[0,13,31],[0,25,27],[0,25,29],[0,25,31],[0,26,27],[0,26,30],[0,26,31],[0,28,29],[0,28,30],[0,28,31],[1,15,31],[1,25,31],[2,6,14],[2,6,31],[2,7,31],[2,10,14],[2,10,31],[2,26,31],[3,7,15],[3,11,15],[3,11,27],[3,11,31],[4,6,14],[4,6,31],[4,7,31],[4,12,14],[4,12,31],[4,28,31],[5,7,15],[5,13,15],[5,13,29],[5,13,31],[7,15,31],[8,10,14],[8,10,31],[8,11,31],[8,12,14],[8,12,31],[8,13,31],[24,25,27],[24,25,29],[24,25,31],[24,26,27],[24,26,30],[24,26,31],[24,28,29],[24,28,30],[24,28,31],[0,9],[1,9],[1,11],[1,13],[6,30],[8,9],[8,25],[9,11],[9,13],[9,15],[9,25],[9,31],[10,11],[10,15],[12,13],[12,15]]
  | 6 => [[0,1,2,3,4,5,14,31],[0,3,5,7,24,27,29,31],[0,3,14,15,24,27,30,31],[0,5,14,15,24,29,30,31],[0,1,2,3,5,14,15],[0,1,3,4,5,14,15],[0,2,3,4,5,6,7],[0,2,3,8,10,24,27],[0,2,3,8,14,24,31],[0,4,5,8,12,24,29],[0,4,5,8,14,24,31],[1,3,5,25,27,29,31],[2,3,14,26,27,30,31],[4,5,14,28,29,30,31],[8,11,14,15,24,27,31],[8,13,14,15,24,29,31],[0,1,3,5,24,31],[0,1,3,24,25,27],[0,1,3,24,29,31],[0,1,5,24,25,29],[0,1,5,24,27,31],[0,2,3,24,26,27],[0,2,3,24,30,31],[0,2,5,7,14,15],[0,2,14,24,26,30],[0,3,4,7,14,15],[0,3,5,7,14,15],[0,3,8,11,14,15],[0,3,8,11,24,27],[0,3,8,15,24,31],[0,4,5,24,28,29],[0,4,5,24,30,31],[0,4,14,24,28,30],[0,5,8,13,14,15],[0,5,8,13,24,29],[0,5,8,15,24,31],[2,3,6,7,14,31],[2,3,7,14,15,31],[2,3,10,14,27,31],[4,5,6,7,14,31],[4,5,7,14,15,31],[4,5,12,14,29,31],[8,10,14,24,27,31],[8,12,14,24,29,31],[0,1,14,15,31],[0,1,24,25,31],[0,2,4,6,14],[0,2,4,6,31],[0,2,5,7,31],[0,2,8,10,14],[0,2,8,10,31],[0,2,24,26,31],[0,3,4,7,31],[0,3,8,11,31],[0,4,8,12,14],[0,4,8,12,31],[0,4,24,28,31],[0,5,8,13,31],[0,6,7,14,31],[0,7,14,15,31],[0,10,14,27,31],[0,11,15,27,31],[0,12,14,29,31],[0,13,15,29,31],[0,25,27,29,31],[0,26,27,30,31],[0,28,29,30,31],[1,3,5,15,31],[3,11,15,27,31],[5,13,15,29,31],[24,25,27,29,31],[24,26,27,30,31],[24,28,29,30,31],[0,1,8,9],[0,1,8,11],[0,1,8,13],[0,1,8,15],[0,1,8,25],[0,1,8,31],[0,1,10,11],[0,1,10,27],[0,1,12,13],[0,1,12,29],[0,1,26,27],[0,1,28,29],[0,1,30,31],[0,2,4,30],[0,2,12,14],[0,2,28,30],[0,2,29,31],[0,3,12,15],[0,3,12,31],[0,3,13,15],[0,3,28,31],[0,4,10,14],[0,4,26,30],[0,4,27,31],[0,5,10,15],[0,5,10,31],[0,5,11,15],[0,5,26,31],[0,6,8,14],[0,6,24,30],[0,6,24,31],[0,7,8,15],[0,7,8,31],[0,7,30,31],[0,14,25,31],[1,3,9,11],[1,3,13,15],[1,3,13,31],[1,5,9,13],[1,5,11,15],[1,5,11,31],[1,15,25,31],[1,15,27,31],[1,15,29,31],[2,3,10,11],[2,6,10,14],[2,6,26,30],[2,7,10,15],[2,7,26,31],[2,7,30,31],[3,7,11,15],[3,7,11,31],[4,5,12,13],[4,6,12,14],[4,6,28,30],[4,7,12,15],[4,7,28,31],[4,7,30,31],[5,7,13,15],[5,7,13,31],[6,7,30,31],[8,9,14,15],[8,9,24,25],[8,10,12,14],[8,10,13,15],[8,10,25,27],[8,11,12,15],[8,11,13,15],[8,12,25,29],[8,14,25,31],[9,11,13,31],[9,11,25,27],[9,13,25,29],[9,15,25,31],[10,11,14,15],[10,15,27,31],[12,13,14,15],[12,15,29,31],[24,25,26,27],[24,25,28,29],[24,25,30,31],[24,26,28,30],[24,26,29,31],[24,27,28,31],[0,9,11],[0,9,13],[0,9,15],[0,9,25],[0,9,31],[1,9,15],[1,9,25],[1,9,31],[1,11,27],[1,13,29],[6,14,30],[8,9,11],[8,9,13],[8,9,31],[8,10,11],[8,12,13],[9,11,15],[9,13,15],[10,11,27],[10,11,31],[12,13,29],[12,13,31]]
  | 7 => [[0,1,3,5,24,25,27,29,31],[0,2,3,4,5,6,7,14,31],[0,2,3,8,10,14,24,27,31],[0,2,3,14,24,26,27,30,31],[0,3,8,11,14,15,24,27,31],[0,4,5,8,12,14,24,29,31],[0,4,5,14,24,28,29,30,31],[0,5,8,13,14,15,24,29,31],[0,1,2,3,4,5,14,31],[0,1,2,3,4,5,30,31],[0,1,2,3,5,14,15,31],[0,1,2,3,8,10,25,27],[0,1,2,3,8,13,14,15],[0,1,2,3,12,14,29,31],[0,1,2,3,24,25,26,27],[0,1,2,3,24,29,30,31],[0,1,2,3,28,29,30,31],[0,1,3,4,5,14,15,31],[0,1,4,5,8,11,14,15],[0,1,4,5,8,12,25,29],[0,1,4,5,10,14,27,31],[0,1,4,5,24,25,28,29],[0,1,4,5,24,27,30,31],[0,1,4,5,26,27,30,31],[0,1,14,15,24,25,30,31],[0,1,14,15,24,27,30,31],[0,1,14,15,24,29,30,31],[0,2,3,5,7,14,15,31],[0,2,4,6,8,10,12,14],[0,2,4,6,24,26,28,30],[0,2,4,14,24,26,28,30],[0,2,5,7,8,10,13,15],[0,2,5,7,8,13,14,15],[0,2,5,7,24,26,29,31],[0,2,5,7,24,29,30,31],[0,3,4,5,7,14,15,31],[0,3,4,7,8,11,12,15],[0,3,4,7,8,11,14,15],[0,3,4,7,24,27,28,31],[0,3,4,7,24,27,30,31],[0,3,5,7,8,11,13,15],[0,3,5,7,24,27,29,31],[0,3,14,15,24,27,30,31],[0,5,14,15,24,29,30,31],[1,3,5,15,25,27,29,31],[2,3,6,7,10,14,27,31],[2,3,6,7,26,27,30,31],[2,3,14,15,26,27,30,31],[4,5,6,7,12,14,29,31],[4,5,6,7,28,29,30,31],[4,5,14,15,28,29,30,31],[8,10,12,14,24,27,29,31],[8,10,12,14,25,27,29,31],[8,10,13,15,24,27,29,31],[8,11,12,15,24,27,29,31],[8,11,13,15,24,27,29,31],[24,25,26,27,28,29,30,31],[0,1,3,12,13,14,15],[0,1,5,10,11,14,15],[0,3,5,7,8,11,31],[0,3,5,7,8,13,31],[0,6,7,8,14,24,31],[0,7,14,15,24,30,31],[1,3,5,9,11,13,31],[2,3,7,10,15,27,31],[2,7,14,15,26,30,31],[4,5,7,12,15,29,31],[4,7,14,15,28,30,31],[8,9,14,15,24,25,31],[9,11,13,25,27,29,31],[0,1,2,3,10,11],[0,1,3,5,8,15],[0,1,3,5,8,31],[0,1,3,8,9,11],[0,1,3,8,13,31],[0,1,4,5,12,13],[0,1,5,8,9,13],[0,1,5,8,11,31],[0,1,8,9,14,15],[0,1,8,9,24,25],[0,1,8,10,24,27],[0,1,8,11,24,27],[0,1,8,12,24,29],[0,1,8,13,24,29],[0,1,8,14,24,31],[0,1,8,14,25,31],[0,1,8,15,24,31],[0,2,3,8,10,11],[0,3,5,7,30,31],[0,3,12,15,29,31],[0,3,13,15,29,31],[0,3,14,15,29,31],[0,4,5,8,12,13],[0,5,10,15,27,31],[0,5,11,15,27,31],[0,5,14,15,27,31],[0,6,7,24,30,31],[0,7,8,15,24,31],[1,3,9,11,25,27],[1,3,13,15,29,31],[1,5,9,13,25,29],[1,5,11,15,27,31],[2,3,10,11,14,15],[3,7,11,15,27,31],[4,5,12,13,14,15],[5,7,13,15,29,31],[8,9,11,24,25,27],[8,9,13,24,25,29],[9,11,15,25,27,31],[9,13,15,25,29,31],[10,11,14,15,27,31],[12,13,14,15,29,31],[0,1,8,9,31],[0,1,8,10,11],[0,1,8,12,13],[0,1,10,11,27],[0,1,10,11,31],[0,1,12,13,29],[0,1,12,13,31],[0,2,5,10,31],[0,2,6,24,31],[0,3,4,12,31],[0,3,8,12,31],[0,4,6,24,31],[0,5,8,10,31],[0,6,14,24,30],[0,9,11,13,31],[0,9,11,25,27],[0,9,13,25,29],[0,9,15,25,31],[0,14,25,27,31],[0,14,25,29,31],[1,3,5,11,15],[1,3,5,13,15],[1,3,9,11,15],[1,5,9,13,15],[1,9,15,25,31],[2,3,10,11,27],[2,3,10,11,31],[2,6,14,26,30],[2,7,10,14,15],[4,5,12,13,29],[4,5,12,13,31],[4,6,14,28,30],[4,7,12,14,15],[6,7,14,30,31],[8,9,11,13,31],[8,9,11,14,15],[8,9,13,14,15],[8,10,11,14,15],[8,10,11,24,27],[8,10,13,14,15],[8,10,24,25,27],[8,11,12,14,15],[8,11,13,14,15],[8,12,13,14,15],[8,12,13,24,29],[8,12,24,25,29],[9,11,13,15,31],[0,9,11,15],[0,9,13,15],[8,10,11,31],[8,12,13,31]]
  | 8 => [[0,1,2,3,4,5,14,24,25,26,27,28,29,30,31],[0,2,3,4,5,6,7,8,10,12,14,24,27,29,31],[0,1,2,3,4,5,8,10,12,14,25,27,29,31],[0,1,2,3,5,14,15,24,25,26,27,29,30,31],[0,1,3,4,5,14,15,24,25,27,28,29,30,31],[0,2,3,4,5,6,7,24,26,27,28,29,30,31],[0,2,3,5,7,8,10,13,15,24,27,29,31],[0,3,4,5,7,8,11,12,15,24,27,29,31],[0,2,3,5,7,8,13,14,15,24,29,31],[0,3,4,5,7,8,11,14,15,24,27,31],[0,3,5,7,8,11,13,15,24,27,29,31],[0,1,2,3,8,13,14,15,24,29,31],[0,1,4,5,8,11,14,15,24,27,31],[0,2,5,7,14,15,24,26,29,30,31],[0,3,4,7,14,15,24,27,28,30,31],[0,3,5,7,14,15,24,27,29,30,31],[0,1,2,3,4,5,8,14,24,31],[0,1,2,3,8,12,14,24,29,31],[0,1,4,5,8,10,14,24,27,31],[1,3,5,9,11,13,25,27,29,31],[0,1,2,3,5,8,13,14,15],[0,1,2,3,5,10,11,14,15],[0,1,2,3,8,10,24,25,27],[0,1,3,4,5,8,11,14,15],[0,1,3,4,5,12,13,14,15],[0,1,3,5,8,9,11,13,31],[0,1,3,8,9,11,24,25,27],[0,1,3,12,13,14,15,29,31],[0,1,4,5,8,12,24,25,29],[0,1,5,8,9,13,24,25,29],[0,1,5,10,11,14,15,27,31],[0,1,8,9,14,15,24,25,31],[0,2,4,6,14,24,26,28,30],[0,2,5,7,8,10,13,14,15],[0,3,4,7,8,11,12,14,15],[0,3,5,7,8,11,13,14,15],[2,3,6,7,14,26,27,30,31],[2,3,7,14,15,26,27,30,31],[4,5,6,7,14,28,29,30,31],[4,5,7,14,15,28,29,30,31],[8,9,11,13,24,25,27,29,31],[8,9,11,14,15,24,25,27,31],[8,9,13,14,15,24,25,29,31],[8,10,12,14,24,25,27,29,31],[8,10,13,14,15,24,27,29,31],[8,11,12,14,15,24,27,29,31],[8,11,13,14,15,24,27,29,31],[0,1,3,5,8,15,24,31],[0,1,3,8,9,11,14,15],[0,1,3,8,12,13,14,15],[0,1,5,8,9,13,14,15],[0,1,5,8,10,11,14,15],[0,2,3,8,10,11,14,15],[0,2,3,8,10,11,24,27],[0,4,5,8,12,13,14,15],[0,4,5,8,12,13,24,29],[0,9,11,13,25,27,29,31],[1,3,5,9,11,13,15,31],[1,3,9,11,15,25,27,31],[1,5,9,13,15,25,29,31],[2,3,7,10,14,15,27,31],[2,3,10,11,14,15,27,31],[4,5,7,12,14,15,29,31],[4,5,12,13,14,15,29,31],[8,10,11,14,15,24,27,31],[8,12,13,14,15,24,29,31],[9,11,13,15,25,27,29,31],[0,1,2,3,8,10,11],[0,1,2,3,10,11,27],[0,1,2,3,10,11,31],[0,1,4,5,8,12,13],[0,1,4,5,12,13,29],[0,1,4,5,12,13,31],[0,1,8,10,11,24,27],[0,1,8,12,13,24,29],[0,2,3,8,10,11,31],[0,4,5,8,12,13,31],[0,6,7,14,24,30,31],[0,9,11,15,25,27,31],[0,9,13,15,25,29,31],[1,3,5,11,15,27,31],[1,3,5,13,15,29,31],[8,9,11,13,14,15,31],[0,1,8,10,11,31],[0,1,8,12,13,31],[0,9,11,13,15,31]]
  | 9 => [[0,1,2,3,4,5,8,10,12,14,24,25,27,29,31],[0,1,2,3,4,5,14,24,25,26,27,28,29,30,31],[0,2,3,4,5,6,7,8,10,12,14,24,27,29,31],[0,2,3,4,5,6,7,14,24,26,27,28,29,30,31],[0,1,2,3,5,14,15,24,25,26,27,29,30,31],[0,1,3,4,5,14,15,24,25,27,28,29,30,31],[0,2,3,5,7,8,10,13,14,15,24,27,29,31],[0,3,4,5,7,8,11,12,14,15,24,27,29,31],[0,1,3,5,8,9,11,13,24,25,27,29,31],[0,2,3,5,7,14,15,24,26,27,29,30,31],[0,3,4,5,7,14,15,24,27,28,29,30,31],[0,3,5,7,8,11,13,14,15,24,27,29,31],[0,1,2,3,5,8,13,14,15,24,29,31],[0,1,3,4,5,8,11,14,15,24,27,31],[0,1,3,8,9,11,14,15,24,25,27,31],[0,1,5,8,9,13,14,15,24,25,29,31],[0,1,2,3,5,10,11,14,15,27,31],[0,1,3,4,5,12,13,14,15,29,31],[0,1,3,5,8,9,11,13,14,15,31],[0,1,3,8,12,13,14,15,24,29,31],[0,1,5,8,10,11,14,15,24,27,31],[0,2,3,8,10,11,14,15,24,27,31],[0,4,5,8,12,13,14,15,24,29,31],[1,3,5,9,11,13,15,25,27,29,31],[8,9,11,13,14,15,24,25,27,29,31],[0,1,2,3,5,8,10,11,14,15],[0,1,3,4,5,8,12,13,14,15],[0,1,2,3,8,10,11,24,27],[0,1,4,5,8,12,13,24,29],[0,9,11,13,15,25,27,29,31],[0,1,2,3,8,10,11,31],[0,1,4,5,8,12,13,31]]
  | _ => []
private def quota16793640Idx : Nat → Nat → Pool
  | 0 => quota16793640P0
  | 8 => quota16793640P8
  | 32 => quota16793640P32
  | 40 => quota16793640P40
  | 16384 => quota16793640P16384
  | 16392 => quota16793640P16392
  | 16416 => quota16793640P16416
  | 16424 => quota16793640P16424
  | 16777216 => quota16793640P16777216
  | 16777224 => quota16793640P16777224
  | 16777248 => quota16793640P16777248
  | 16777256 => quota16793640P16777256
  | 16793600 => quota16793640P16793600
  | 16793608 => quota16793640P16793608
  | 16793632 => quota16793640P16793632
  | 16793640 => quota16793640P16793640
  | _ => fun _ => []
private def quota16793640F (l : List Nat) := quota16793640Idx (maskCode l)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S0 : countedStep quota16793640F 1 [] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S8 : countedStep quota16793640F 1 [3] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S32 : countedStep quota16793640F 1 [5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S40 : countedStep quota16793640F 1 [3,5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16384 : countedStep quota16793640F 1 [14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16392 : countedStep quota16793640F 1 [3,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16416 : countedStep quota16793640F 1 [5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16424 : countedStep quota16793640F 1 [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16777216 : countedStep quota16793640F 1 [24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16777224 : countedStep quota16793640F 1 [3,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16777248 : countedStep quota16793640F 1 [5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16777256 : countedStep quota16793640F 1 [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16793600 : countedStep quota16793640F 1 [14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16793608 : countedStep quota16793640F 1 [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16793632 : countedStep quota16793640F 1 [5,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D1S16793640 : countedStep quota16793640F 1 [3,5,14,24] = true := by decide +kernel
private theorem quota16793640All1 : ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 1) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (countedStep quota16793640F 1) = true
  simp only [List.all_cons,List.all_nil,quota16793640D1S0,quota16793640D1S8,quota16793640D1S32,quota16793640D1S40,quota16793640D1S16384,quota16793640D1S16392,quota16793640D1S16416,quota16793640D1S16424,quota16793640D1S16777216,quota16793640D1S16777224,quota16793640D1S16777248,quota16793640D1S16777256,quota16793640D1S16793600,quota16793640D1S16793608,quota16793640D1S16793632,quota16793640D1S16793640,Bool.true_and]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S0 : countedStep quota16793640F 2 [] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S8 : countedStep quota16793640F 2 [3] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S32 : countedStep quota16793640F 2 [5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S40 : countedStep quota16793640F 2 [3,5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16384 : countedStep quota16793640F 2 [14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16392 : countedStep quota16793640F 2 [3,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16416 : countedStep quota16793640F 2 [5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16424 : countedStep quota16793640F 2 [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16777216 : countedStep quota16793640F 2 [24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16777224 : countedStep quota16793640F 2 [3,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16777248 : countedStep quota16793640F 2 [5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16777256 : countedStep quota16793640F 2 [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16793600 : countedStep quota16793640F 2 [14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16793608 : countedStep quota16793640F 2 [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16793632 : countedStep quota16793640F 2 [5,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D2S16793640 : countedStep quota16793640F 2 [3,5,14,24] = true := by decide +kernel
private theorem quota16793640All2 : ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 2) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (countedStep quota16793640F 2) = true
  simp only [List.all_cons,List.all_nil,quota16793640D2S0,quota16793640D2S8,quota16793640D2S32,quota16793640D2S40,quota16793640D2S16384,quota16793640D2S16392,quota16793640D2S16416,quota16793640D2S16424,quota16793640D2S16777216,quota16793640D2S16777224,quota16793640D2S16777248,quota16793640D2S16777256,quota16793640D2S16793600,quota16793640D2S16793608,quota16793640D2S16793632,quota16793640D2S16793640,Bool.true_and]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S0 : countedStep quota16793640F 3 [] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S8 : countedStep quota16793640F 3 [3] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S32 : countedStep quota16793640F 3 [5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S40 : countedStep quota16793640F 3 [3,5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16384 : countedStep quota16793640F 3 [14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16392 : countedStep quota16793640F 3 [3,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16416 : countedStep quota16793640F 3 [5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16424 : countedStep quota16793640F 3 [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16777216 : countedStep quota16793640F 3 [24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16777224 : countedStep quota16793640F 3 [3,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16777248 : countedStep quota16793640F 3 [5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16777256 : countedStep quota16793640F 3 [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16793600 : countedStep quota16793640F 3 [14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16793608 : countedStep quota16793640F 3 [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16793632 : countedStep quota16793640F 3 [5,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D3S16793640 : countedStep quota16793640F 3 [3,5,14,24] = true := by decide +kernel
private theorem quota16793640All3 : ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 3) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (countedStep quota16793640F 3) = true
  simp only [List.all_cons,List.all_nil,quota16793640D3S0,quota16793640D3S8,quota16793640D3S32,quota16793640D3S40,quota16793640D3S16384,quota16793640D3S16392,quota16793640D3S16416,quota16793640D3S16424,quota16793640D3S16777216,quota16793640D3S16777224,quota16793640D3S16777248,quota16793640D3S16777256,quota16793640D3S16793600,quota16793640D3S16793608,quota16793640D3S16793632,quota16793640D3S16793640,Bool.true_and]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S0 : countedStep quota16793640F 4 [] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S8 : countedStep quota16793640F 4 [3] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S32 : countedStep quota16793640F 4 [5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S40 : countedStep quota16793640F 4 [3,5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16384 : countedStep quota16793640F 4 [14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16392 : countedStep quota16793640F 4 [3,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16416 : countedStep quota16793640F 4 [5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16424 : countedStep quota16793640F 4 [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16777216 : countedStep quota16793640F 4 [24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16777224 : countedStep quota16793640F 4 [3,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16777248 : countedStep quota16793640F 4 [5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16777256 : countedStep quota16793640F 4 [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793600 : countedStep quota16793640F 4 [14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793608 : countedStep quota16793640F 4 [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793632 : countedStep quota16793640F 4 [5,14,24] = true := by decide +kernel
private def quota16793640D4S16793640Codes : List Nat := [169,49161,150994953,2164260873,49185,553648161,2164260897,1090535425,2147483690,2147500044,2147500080,2164277504,11,35,2147483651,13,16389,2147483653,49,16401,2147483665,2147483777,16641,16777473,2147483905,2147500033,2147516417,2281701377,2684354561,3221225473,2147483784,2147516424,2281701384,2147483808,2147516448,2684354592,2147532800,3221241856,2298478592,2701131776,3238002688,65,1025,2049,4097,8193,33554433,67108865,268435457,32770,33554434,134217730,536870914,68,132,1028,67108868,1073741828,2056,80,144,4112,268435472,1073741840,8224,192,16448,2147483712,32896,1280,2304,4352,8448,33024,17408,134218752,2147484672,34816,134219776,2147485696,20480,536875008,2147487744,40960,536879104,2147491840,50331648,83886080,285212672,167772160,570425344,2181038080,201326592,1140850688,2214592512,805306368,1342177280,2415919104,512]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640CodesOk : quota16793640D4S16793640Codes = (quota16793640F [3,5,14,24] 4).map maskCode := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J0 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([3,5,14,24],[]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J1 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([5,14,24],[3]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J2 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([3,14,24],[5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J3 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([14,24],[3,5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J4 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([3,5,24],[14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J5 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([5,24],[3,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J6 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([3,24],[5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J7 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([24],[3,5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J8 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([3,5,14],[24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J9 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([5,14],[3,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J10 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([3,14],[5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J11 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([14],[3,5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J12 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([3,5],[14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J13 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([5],[3,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J14 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([3],[5,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D4S16793640J15 : checkedJoin quota16793640F 4 quota16793640D4S16793640Codes ([],[3,5,14,24]) = true := by decide +kernel
private theorem quota16793640D4S16793640 : countedStep quota16793640F 4 [3,5,14,24] = true := by
  apply checkedParts (by decide) quota16793640D4S16793640CodesOk
  change [([3,5,14,24],[]),([5,14,24],[3]),([3,14,24],[5]),([14,24],[3,5]),([3,5,24],[14]),([5,24],[3,14]),([3,24],[5,14]),([24],[3,5,14]),([3,5,14],[24]),([5,14],[3,24]),([3,14],[5,24]),([14],[3,5,24]),([3,5],[14,24]),([5],[3,14,24]),([3],[5,14,24]),([],[3,5,14,24])].all (checkedJoin quota16793640F 4 quota16793640D4S16793640Codes) = true
  simp only [List.all_cons,List.all_nil,quota16793640D4S16793640J0,quota16793640D4S16793640J1,quota16793640D4S16793640J2,quota16793640D4S16793640J3,quota16793640D4S16793640J4,quota16793640D4S16793640J5,quota16793640D4S16793640J6,quota16793640D4S16793640J7,quota16793640D4S16793640J8,quota16793640D4S16793640J9,quota16793640D4S16793640J10,quota16793640D4S16793640J11,quota16793640D4S16793640J12,quota16793640D4S16793640J13,quota16793640D4S16793640J14,quota16793640D4S16793640J15,Bool.true_and]
private theorem quota16793640All4 : ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 4) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (countedStep quota16793640F 4) = true
  simp only [List.all_cons,List.all_nil,quota16793640D4S0,quota16793640D4S8,quota16793640D4S32,quota16793640D4S40,quota16793640D4S16384,quota16793640D4S16392,quota16793640D4S16416,quota16793640D4S16424,quota16793640D4S16777216,quota16793640D4S16777224,quota16793640D4S16777248,quota16793640D4S16777256,quota16793640D4S16793600,quota16793640D4S16793608,quota16793640D4S16793632,quota16793640D4S16793640,Bool.true_and]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S0 : countedStep quota16793640F 5 [] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S8 : countedStep quota16793640F 5 [3] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S32 : countedStep quota16793640F 5 [5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S40 : countedStep quota16793640F 5 [3,5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16384 : countedStep quota16793640F 5 [14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16392 : countedStep quota16793640F 5 [3,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16416 : countedStep quota16793640F 5 [5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16424 : countedStep quota16793640F 5 [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16777216 : countedStep quota16793640F 5 [24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16777224 : countedStep quota16793640F 5 [3,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16777248 : countedStep quota16793640F 5 [5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16777256 : countedStep quota16793640F 5 [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793600 : countedStep quota16793640F 5 [14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793608 : countedStep quota16793640F 5 [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793632 : countedStep quota16793640F 5 [5,14,24] = true := by decide +kernel
private def quota16793640D5S16793640Codes : List Nat := [2147483691,2147500045,2147483817,2147532809,2298478601,2147500081,2147532833,2701131809,2164277505,3238019073,15,51,49155,2147500035,50331651,150994947,553648131,2164260867,85,16405,165,2147483685,1285,16645,83886085,1090519045,2164260869,153,2147483673,2313,33033,2147483913,2684354569,3221225481,4369,16657,285212689,1090519057,2164260881,8481,33057,2147483937,2281701409,3221225505,49281,2164260993,2281717761,2684370945,2164293633,32810,167772170,2684354570,570425378,2281701410,204,134218764,49164,201326604,3221225484,49284,1140867076,2281701512,2281734152,240,536875056,49200,805306416,3221225520,49296,1342193680,2684354720,2684387360,2147500224,150996224,51456,150997248,553652480,57600,553656576,2164293888,2281718784,2281736192,2684375040,2684395520,3221274624,2835349504,3372220416,3774873600,2852126720,3422552064,4026531840,193,16449,2147483713,17409,134218753,2147484673,34817,134219777,2147485697,20481,536875009,2147487745,40961,536879105,2147491841,167772161,570425345,2181038081,201326593,1140850689,2214592513,805306369,1342177281,2415919105,2147516418,2181038082,16452,2147483716,2147483780,17412,2147484676,2214592516,32904,34824,134219784,2147485704,16464,2147483728,2147483792,20496,2147487760,2415919120,32928,40992,536879136,2147491872,2147516544,17664,2147484928,2147485952,20736,2147488000,2147492096,184549376,587202560,2197815296,218103808,1157627904,2231369728,822083584,1358954496,2432696320,513,514,2050,8194,1073741888,768,33554688,2560,8704,33280,33554944,2147484160,3072,33792,12288,36864]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640CodesOk : quota16793640D5S16793640Codes = (quota16793640F [3,5,14,24] 5).map maskCode := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J0 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([3,5,14,24],[]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J1 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([5,14,24],[3]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J2 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([3,14,24],[5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J3 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([14,24],[3,5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J4 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([3,5,24],[14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J5 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([5,24],[3,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J6 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([3,24],[5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J7 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([24],[3,5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J8 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([3,5,14],[24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J9 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([5,14],[3,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J10 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([3,14],[5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J11 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([14],[3,5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J12 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([3,5],[14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J13 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([5],[3,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J14 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([3],[5,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D5S16793640J15 : checkedJoin quota16793640F 5 quota16793640D5S16793640Codes ([],[3,5,14,24]) = true := by decide +kernel
private theorem quota16793640D5S16793640 : countedStep quota16793640F 5 [3,5,14,24] = true := by
  apply checkedParts (by decide) quota16793640D5S16793640CodesOk
  change [([3,5,14,24],[]),([5,14,24],[3]),([3,14,24],[5]),([14,24],[3,5]),([3,5,24],[14]),([5,24],[3,14]),([3,24],[5,14]),([24],[3,5,14]),([3,5,14],[24]),([5,14],[3,24]),([3,14],[5,24]),([14],[3,5,24]),([3,5],[14,24]),([5],[3,14,24]),([3],[5,14,24]),([],[3,5,14,24])].all (checkedJoin quota16793640F 5 quota16793640D5S16793640Codes) = true
  simp only [List.all_cons,List.all_nil,quota16793640D5S16793640J0,quota16793640D5S16793640J1,quota16793640D5S16793640J2,quota16793640D5S16793640J3,quota16793640D5S16793640J4,quota16793640D5S16793640J5,quota16793640D5S16793640J6,quota16793640D5S16793640J7,quota16793640D5S16793640J8,quota16793640D5S16793640J9,quota16793640D5S16793640J10,quota16793640D5S16793640J11,quota16793640D5S16793640J12,quota16793640D5S16793640J13,quota16793640D5S16793640J14,quota16793640D5S16793640J15,Bool.true_and]
private theorem quota16793640All5 : ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 5) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (countedStep quota16793640F 5) = true
  simp only [List.all_cons,List.all_nil,quota16793640D5S0,quota16793640D5S8,quota16793640D5S32,quota16793640D5S40,quota16793640D5S16384,quota16793640D5S16392,quota16793640D5S16416,quota16793640D5S16424,quota16793640D5S16777216,quota16793640D5S16777224,quota16793640D5S16777248,quota16793640D5S16777256,quota16793640D5S16793600,quota16793640D5S16793608,quota16793640D5S16793632,quota16793640D5S16793640,Bool.true_and]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S0 : countedStep quota16793640F 6 [] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S8 : countedStep quota16793640F 6 [3] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S32 : countedStep quota16793640F 6 [5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S40 : countedStep quota16793640F 6 [3,5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16384 : countedStep quota16793640F 6 [14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16392 : countedStep quota16793640F 6 [3,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16416 : countedStep quota16793640F 6 [5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16424 : countedStep quota16793640F 6 [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16777216 : countedStep quota16793640F 6 [24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16777224 : countedStep quota16793640F 6 [3,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16777248 : countedStep quota16793640F 6 [5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16777256 : countedStep quota16793640F 6 [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793600 : countedStep quota16793640F 6 [14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793608 : countedStep quota16793640F 6 [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793632 : countedStep quota16793640F 6 [5,14,24] = true := by decide +kernel
private def quota16793640D6S16793640Codes : List Nat := [2147500095,2835349673,3372269577,3774922785,49199,49211,253,150996237,2164277517,553652529,2164277553,2852126762,3422568460,4026548272,2298530048,2701189376,2164260907,184549387,2701131787,587202595,2298478627,218103821,3238002701,49317,1157644293,49305,49321,51465,150997257,2164293897,822083633,3238002737,1358970897,57633,553656609,2164293921,2147500236,2147532940,2281718796,2147500272,2147532976,2684375088,2298496256,2701152512,2147532803,2197815299,16469,2147483733,2147483813,17669,2147484933,2231369733,2147483801,2147485961,20753,2147488017,2432696337,2147492129,2147500225,2147532929,2281718785,2281736193,2684375041,2684395521,2852126721,3422552065,4026531841,2147516458,2281736200,2684395552,2868903936,3439329280,4043309056,771,2307,8451,33027,33554691,2147483907,3075,134218755,12291,536875011,201326595,805306371,3221225475,1073741845,20485,1342177285,2684354565,36873,2147487753,40969,2415919113,17425,1140850705,2281701393,33825,2147484705,34849,2214592545,16705,1090519105,2164260929,33153,2147484033,3221225601,2181054465,2570,40970,2147491850,8738,34850,2147485730,2181070850,2281734146,2684387330,3084,17476,1140850756,33924,2214592644,3221225604,34952,2147485832,12336,20560,1342177360,37008,2415919248,3221225616,41120,2147492000,3221225664,49920,50332416,21760,42240,167773440,39168,43264,570429696,2181054720,2147494400,167774720,570434048,2181071360,52224,2281735168,61440,2684391424,251658240,855638016,3271557120,1426063360,2768240640,2566914048,2561,8705,33281,33554945,2147484161,33282,33554946,2147484162,134219778,536879106,1073758272,2816,8960,2147484416,3328,12544,35328,41472,134220800,2147486720,536883200,2147495936]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640CodesOk : quota16793640D6S16793640Codes = (quota16793640F [3,5,14,24] 6).map maskCode := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J0 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([3,5,14,24],[]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J1 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([5,14,24],[3]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J2 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([3,14,24],[5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J3 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([14,24],[3,5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J4 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([3,5,24],[14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J5 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([5,24],[3,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J6 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([3,24],[5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J7 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([24],[3,5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J8 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([3,5,14],[24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J9 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([5,14],[3,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J10 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([3,14],[5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J11 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([14],[3,5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J12 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([3,5],[14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J13 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([5],[3,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J14 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([3],[5,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D6S16793640J15 : checkedJoin quota16793640F 6 quota16793640D6S16793640Codes ([],[3,5,14,24]) = true := by decide +kernel
private theorem quota16793640D6S16793640 : countedStep quota16793640F 6 [3,5,14,24] = true := by
  apply checkedParts (by decide) quota16793640D6S16793640CodesOk
  change [([3,5,14,24],[]),([5,14,24],[3]),([3,14,24],[5]),([14,24],[3,5]),([3,5,24],[14]),([5,24],[3,14]),([3,24],[5,14]),([24],[3,5,14]),([3,5,14],[24]),([5,14],[3,24]),([3,14],[5,24]),([14],[3,5,24]),([3,5],[14,24]),([5],[3,14,24]),([3],[5,14,24]),([],[3,5,14,24])].all (checkedJoin quota16793640F 6 quota16793640D6S16793640Codes) = true
  simp only [List.all_cons,List.all_nil,quota16793640D6S16793640J0,quota16793640D6S16793640J1,quota16793640D6S16793640J2,quota16793640D6S16793640J3,quota16793640D6S16793640J4,quota16793640D6S16793640J5,quota16793640D6S16793640J6,quota16793640D6S16793640J7,quota16793640D6S16793640J8,quota16793640D6S16793640J9,quota16793640D6S16793640J10,quota16793640D6S16793640J11,quota16793640D6S16793640J12,quota16793640D6S16793640J13,quota16793640D6S16793640J14,quota16793640D6S16793640J15,Bool.true_and]
private theorem quota16793640All6 : ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 6) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (countedStep quota16793640F 6) = true
  simp only [List.all_cons,List.all_nil,quota16793640D6S0,quota16793640D6S8,quota16793640D6S32,quota16793640D6S40,quota16793640D6S16384,quota16793640D6S16392,quota16793640D6S16416,quota16793640D6S16424,quota16793640D6S16777216,quota16793640D6S16777224,quota16793640D6S16777248,quota16793640D6S16777256,quota16793640D6S16793600,quota16793640D6S16793608,quota16793640D6S16793632,quota16793640D6S16793640,Bool.true_and]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S0 : countedStep quota16793640F 7 [] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S8 : countedStep quota16793640F 7 [3] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S32 : countedStep quota16793640F 7 [5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S40 : countedStep quota16793640F 7 [3,5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16384 : countedStep quota16793640F 7 [14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16392 : countedStep quota16793640F 7 [3,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16416 : countedStep quota16793640F 7 [5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16424 : countedStep quota16793640F 7 [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16777216 : countedStep quota16793640F 7 [24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16777224 : countedStep quota16793640F 7 [3,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16777248 : countedStep quota16793640F 7 [5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16777256 : countedStep quota16793640F 7 [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793600 : countedStep quota16793640F 7 [14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793608 : countedStep quota16793640F 7 [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793632 : countedStep quota16793640F 7 [5,14,24] = true := by decide +kernel
private def quota16793640D7S16793640Codes : List Nat := [2868903979,2147500285,2298496269,3439345677,2298530057,2701152561,4043325489,2701189409,2147500095,3221225535,2147532847,167773455,57615,2684375055,251658255,3774873615,4026531855,2147532859,51507,570429747,2281718835,855638067,3372220467,3422552115,3271606275,3372269571,3774922755,2147532973,21845,1426063445,1426079765,42405,57765,2768240805,3774873765,2147532985,39321,51609,2566914201,3372220569,43433,2835349673,3372269577,3774922785,2852159530,2281718988,3422552268,3422601228,2684375280,4026532080,4026581040,2835371264,2852148480,2835391744,2835388672,2835392768,4278190080,61451,52259,2147486121,2147492265,2164277697,3238051969,2147494442,2281735308,3288383620,2684391600,3489710224,2197865216,2852137472,3087,33067,2147483947,2827,2147492107,12339,8995,2147485987,49923,50332419,150996227,150997251,553652483,553656579,2164277507,2181054723,2164293891,3341,3221225641,2684391433,2684395529,2684403721,12593,2281735201,2281736225,2281750561,3238002881,2164294017,167774730,2684395530,570434082,2281736226,52236,2281736328,61488,2684395680,184552192,587211520,2315291136,2717950464,2281753600,2684416000,2147484419,3331,12547,134220803,2147486723,536883203,2147495939,2147484709,2164260933,2147487769,2147488009,2164260945,2147484961,1090535489,2147494401,167774721,570434049,2181071361,2315272193,2717925377,34858,41002,35338,41506,2181071362,134220812,2147486732,1140867140,50308,536883248,2147495984,1342193744,53392,3221242048,2147494656,51968,58112,52480,150998272,58624,184550656,55552,59648,61696,553660672,587206912,2147527168,35329,41473,2147486976,2147496192]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640CodesOk : quota16793640D7S16793640Codes = (quota16793640F [3,5,14,24] 7).map maskCode := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J0 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([3,5,14,24],[]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J1 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([5,14,24],[3]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J2 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([3,14,24],[5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J3 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([14,24],[3,5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J4 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([3,5,24],[14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J5 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([5,24],[3,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J6 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([3,24],[5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J7 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([24],[3,5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J8 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([3,5,14],[24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J9 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([5,14],[3,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J10 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([3,14],[5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J11 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([14],[3,5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J12 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([3,5],[14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J13 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([5],[3,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J14 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([3],[5,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D7S16793640J15 : checkedJoin quota16793640F 7 quota16793640D7S16793640Codes ([],[3,5,14,24]) = true := by decide +kernel
private theorem quota16793640D7S16793640 : countedStep quota16793640F 7 [3,5,14,24] = true := by
  apply checkedParts (by decide) quota16793640D7S16793640CodesOk
  change [([3,5,14,24],[]),([5,14,24],[3]),([3,14,24],[5]),([14,24],[3,5]),([3,5,24],[14]),([5,24],[3,14]),([3,24],[5,14]),([24],[3,5,14]),([3,5,14],[24]),([5,14],[3,24]),([3,14],[5,24]),([14],[3,5,24]),([3,5],[14,24]),([5],[3,14,24]),([3],[5,14,24]),([],[3,5,14,24])].all (checkedJoin quota16793640F 7 quota16793640D7S16793640Codes) = true
  simp only [List.all_cons,List.all_nil,quota16793640D7S16793640J0,quota16793640D7S16793640J1,quota16793640D7S16793640J2,quota16793640D7S16793640J3,quota16793640D7S16793640J4,quota16793640D7S16793640J5,quota16793640D7S16793640J6,quota16793640D7S16793640J7,quota16793640D7S16793640J8,quota16793640D7S16793640J9,quota16793640D7S16793640J10,quota16793640D7S16793640J11,quota16793640D7S16793640J12,quota16793640D7S16793640J13,quota16793640D7S16793640J14,quota16793640D7S16793640J15,Bool.true_and]
private theorem quota16793640All7 : ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 7) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (countedStep quota16793640F 7) = true
  simp only [List.all_cons,List.all_nil,quota16793640D7S0,quota16793640D7S8,quota16793640D7S32,quota16793640D7S40,quota16793640D7S16384,quota16793640D7S16392,quota16793640D7S16416,quota16793640D7S16424,quota16793640D7S16777216,quota16793640D7S16777224,quota16793640D7S16777248,quota16793640D7S16777256,quota16793640D7S16793600,quota16793640D7S16793608,quota16793640D7S16793632,quota16793640D7S16793640,Bool.true_and]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S0 : countedStep quota16793640F 8 [] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S8 : countedStep quota16793640F 8 [3] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S32 : countedStep quota16793640F 8 [5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S40 : countedStep quota16793640F 8 [3,5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16384 : countedStep quota16793640F 8 [14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16392 : countedStep quota16793640F 8 [3,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16416 : countedStep quota16793640F 8 [5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16424 : countedStep quota16793640F 8 [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16777216 : countedStep quota16793640F 8 [24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16777224 : countedStep quota16793640F 8 [3,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16777248 : countedStep quota16793640F 8 [5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16777256 : countedStep quota16793640F 8 [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793600 : countedStep quota16793640F 8 [14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793608 : countedStep quota16793640F 8 [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793632 : countedStep quota16793640F 8 [5,14,24] = true := by decide +kernel
private def quota16793640D8S16793640Codes : List Nat := [4278206527,2835371517,2852148543,4009803823,4211130427,4244635901,2835391917,2835388857,2701189549,2298530233,2835392937,2701189391,2298530099,3842031781,3640705177,3909140649,2164277567,2701152527,2298496307,2852137514,57647,52271,184550671,51515,61499,2147494699,184552203,2684416011,587206963,587211555,2281753635,2197865219,1426079829,58789,55705,59817,3422568652,3422601356,4026548464,4026581168,2868914944,2332084992,2734744320,2868925696,2835408128,2835405056,2835409152,2164293931,51979,61707,58147,52515,52493,150998285,61745,553660721,2852137473,2147527210,2315291146,2717950498,2281751692,2281753612,2684407984,2684416048,2298531072,2701193472,2852170240,3343,134220815,2147486735,12595,536883251,2147495987,150998275,553660675,2147486989,2147496241,3238019265,2315291137,2717950465,2281736234,2684395562,2147543808,2147486979,2147496195,2147527169]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640CodesOk : quota16793640D8S16793640Codes = (quota16793640F [3,5,14,24] 8).map maskCode := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J0 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([3,5,14,24],[]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J1 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([5,14,24],[3]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J2 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([3,14,24],[5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J3 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([14,24],[3,5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J4 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([3,5,24],[14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J5 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([5,24],[3,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J6 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([3,24],[5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J7 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([24],[3,5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J8 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([3,5,14],[24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J9 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([5,14],[3,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J10 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([3,14],[5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J11 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([14],[3,5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J12 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([3,5],[14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J13 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([5],[3,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J14 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([3],[5,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D8S16793640J15 : checkedJoin quota16793640F 8 quota16793640D8S16793640Codes ([],[3,5,14,24]) = true := by decide +kernel
private theorem quota16793640D8S16793640 : countedStep quota16793640F 8 [3,5,14,24] = true := by
  apply checkedParts (by decide) quota16793640D8S16793640CodesOk
  change [([3,5,14,24],[]),([5,14,24],[3]),([3,14,24],[5]),([14,24],[3,5]),([3,5,24],[14]),([5,24],[3,14]),([3,24],[5,14]),([24],[3,5,14]),([3,5,14],[24]),([5,14],[3,24]),([3,14],[5,24]),([14],[3,5,24]),([3,5],[14,24]),([5],[3,14,24]),([3],[5,14,24]),([],[3,5,14,24])].all (checkedJoin quota16793640F 8 quota16793640D8S16793640Codes) = true
  simp only [List.all_cons,List.all_nil,quota16793640D8S16793640J0,quota16793640D8S16793640J1,quota16793640D8S16793640J2,quota16793640D8S16793640J3,quota16793640D8S16793640J4,quota16793640D8S16793640J5,quota16793640D8S16793640J6,quota16793640D8S16793640J7,quota16793640D8S16793640J8,quota16793640D8S16793640J9,quota16793640D8S16793640J10,quota16793640D8S16793640J11,quota16793640D8S16793640J12,quota16793640D8S16793640J13,quota16793640D8S16793640J14,quota16793640D8S16793640J15,Bool.true_and]
private theorem quota16793640All8 : ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 8) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (countedStep quota16793640F 8) = true
  simp only [List.all_cons,List.all_nil,quota16793640D8S0,quota16793640D8S8,quota16793640D8S32,quota16793640D8S40,quota16793640D8S16384,quota16793640D8S16392,quota16793640D8S16416,quota16793640D8S16424,quota16793640D8S16777216,quota16793640D8S16777224,quota16793640D8S16777248,quota16793640D8S16777256,quota16793640D8S16793600,quota16793640D8S16793608,quota16793640D8S16793632,quota16793640D8S16793640,Bool.true_and]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S0 : countedStep quota16793640F 9 [] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S8 : countedStep quota16793640F 9 [3] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S32 : countedStep quota16793640F 9 [5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S40 : countedStep quota16793640F 9 [3,5] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16384 : countedStep quota16793640F 9 [14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16392 : countedStep quota16793640F 9 [3,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16416 : countedStep quota16793640F 9 [5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16424 : countedStep quota16793640F 9 [3,5,14] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16777216 : countedStep quota16793640F 9 [24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16777224 : countedStep quota16793640F 9 [3,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16777248 : countedStep quota16793640F 9 [5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16777256 : countedStep quota16793640F 9 [3,5,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793600 : countedStep quota16793640F 9 [14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793608 : countedStep quota16793640F 9 [3,14,24] = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793632 : countedStep quota16793640F 9 [5,14,24] = true := by decide +kernel
private def quota16793640D9S16793640Codes : List Nat := [2868925759,4278206527,2835371517,4244652285,4009803823,4211130427,2835408301,2835405241,2868914987,3976249517,4177576121,2835409321,2701189423,2298530107,2332085003,2734744355,2281753647,2684416059,2147543851,2701193483,2298531107,2298531085,2701193521,2852170282,2868964096,52527,61755,150998287,553660723,2852170241,2147486991,2147496243]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640CodesOk : quota16793640D9S16793640Codes = (quota16793640F [3,5,14,24] 9).map maskCode := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J0 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([3,5,14,24],[]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J1 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([5,14,24],[3]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J2 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([3,14,24],[5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J3 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([14,24],[3,5]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J4 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([3,5,24],[14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J5 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([5,24],[3,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J6 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([3,24],[5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J7 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([24],[3,5,14]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J8 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([3,5,14],[24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J9 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([5,14],[3,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J10 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([3,14],[5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J11 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([14],[3,5,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J12 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([3,5],[14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J13 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([5],[3,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J14 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([3],[5,14,24]) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 80000 in
private theorem quota16793640D9S16793640J15 : checkedJoin quota16793640F 9 quota16793640D9S16793640Codes ([],[3,5,14,24]) = true := by decide +kernel
private theorem quota16793640D9S16793640 : countedStep quota16793640F 9 [3,5,14,24] = true := by
  apply checkedParts (by decide) quota16793640D9S16793640CodesOk
  change [([3,5,14,24],[]),([5,14,24],[3]),([3,14,24],[5]),([14,24],[3,5]),([3,5,24],[14]),([5,24],[3,14]),([3,24],[5,14]),([24],[3,5,14]),([3,5,14],[24]),([5,14],[3,24]),([3,14],[5,24]),([14],[3,5,24]),([3,5],[14,24]),([5],[3,14,24]),([3],[5,14,24]),([],[3,5,14,24])].all (checkedJoin quota16793640F 9 quota16793640D9S16793640Codes) = true
  simp only [List.all_cons,List.all_nil,quota16793640D9S16793640J0,quota16793640D9S16793640J1,quota16793640D9S16793640J2,quota16793640D9S16793640J3,quota16793640D9S16793640J4,quota16793640D9S16793640J5,quota16793640D9S16793640J6,quota16793640D9S16793640J7,quota16793640D9S16793640J8,quota16793640D9S16793640J9,quota16793640D9S16793640J10,quota16793640D9S16793640J11,quota16793640D9S16793640J12,quota16793640D9S16793640J13,quota16793640D9S16793640J14,quota16793640D9S16793640J15,Bool.true_and]
private theorem quota16793640All9 : ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 9) = true := by
  change [[],[3],[5],[3,5],[14],[3,14],[5,14],[3,5,14],[24],[3,24],[5,24],[3,5,24],[14,24],[3,14,24],[5,14,24],[3,5,14,24]].all (countedStep quota16793640F 9) = true
  simp only [List.all_cons,List.all_nil,quota16793640D9S0,quota16793640D9S8,quota16793640D9S32,quota16793640D9S40,quota16793640D9S16384,quota16793640D9S16392,quota16793640D9S16416,quota16793640D9S16424,quota16793640D9S16777216,quota16793640D9S16777224,quota16793640D9S16777248,quota16793640D9S16777256,quota16793640D9S16793600,quota16793640D9S16793608,quota16793640D9S16793632,quota16793640D9S16793640,Bool.true_and]
private theorem quota16793640All : (List.range 9).all (fun i => ([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F (i+1))) = true := by
  change (([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 1) && (([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 2) && (([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 3) && (([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 4) && (([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 5) && (([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 6) && (([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 7) && (([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 8) && (([3,5,14,24] : List Nat).sublists.all (countedStep quota16793640F 9) && true))))))))) = true
  simp only [quota16793640All1,quota16793640All2,quota16793640All3,quota16793640All4,quota16793640All5,quota16793640All6,quota16793640All7,quota16793640All8,quota16793640All9,Bool.true_and]

private theorem rowAxis26Canonical : excludesNine 1681628 false [3,5,14,24] := fun t v c nd nine => counted_impossible 1681628 false [3,5,14,24] quota16793640F quota16793640All (by decide +kernel) v c nd nine
private theorem rowAxis26 : excludesNine 29993153 false [9,14,18,20] :=
  reindexNine perm41230 perm41230Surj (by decide +kernel) (by decide +kernel) rowAxis26Canonical
private def perm03412 (i : Fin 5) : Fin 5 := ([0,3,4,1,2] : List (Fin 5))[i.val]!
private theorem perm03412Surj : Function.Surjective perm03412 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03412 i = j
  decide +kernel
private theorem rowAxis27Canonical : excludesAxis 10711649 false [3,12,21,26] := fun t v c nd => axis_impossible 10711649 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis27 : excludesAxis 29993153 false [9,14,18,21] :=
  reindexAxis perm03412 perm03412Surj (by decide +kernel) (by decide +kernel) rowAxis27Canonical
private def perm03421 (i : Fin 5) : Fin 5 := ([0,3,4,2,1] : List (Fin 5))[i.val]!
private theorem perm03421Surj : Function.Surjective perm03421 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm03421 i = j
  decide +kernel
private theorem rowAxis28Canonical : excludesAxis 6648417 false [3,12,21,26] := fun t v c nd => axis_impossible 6648417 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis28 : excludesAxis 29993153 false [9,14,19,20] :=
  reindexAxis perm03421 perm03421Surj (by decide +kernel) (by decide +kernel) rowAxis28Canonical
private def perm04312 (i : Fin 5) : Fin 5 := ([0,4,3,1,2] : List (Fin 5))[i.val]!
private theorem perm04312Surj : Function.Surjective perm04312 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04312 i = j
  decide +kernel
private theorem rowAxis29Canonical : excludesAxis 10702721 false [3,12,21,26] := fun t v c nd => axis_impossible 10702721 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis29 : excludesAxis 29993153 false [10,13,17,22] :=
  reindexAxis perm04312 perm04312Surj (by decide +kernel) (by decide +kernel) rowAxis29Canonical
private def perm13420 (i : Fin 5) : Fin 5 := ([1,3,4,2,0] : List (Fin 5))[i.val]!
private theorem perm13420Surj : Function.Surjective perm13420 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm13420 i = j
  decide +kernel
private theorem rowAxis30Canonical : excludesAxis 1405542 false [3,12,21,26] := fun t v c nd => axis_impossible 1405542 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis30 : excludesAxis 29993153 false [10,13,19,20] :=
  reindexAxis perm13420 perm13420Surj (by decide +kernel) (by decide +kernel) rowAxis30Canonical
private def perm31024 (i : Fin 5) : Fin 5 := ([3,1,0,2,4] : List (Fin 5))[i.val]!
private theorem perm31024Surj : Function.Surjective perm31024 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm31024 i = j
  decide +kernel
private theorem rowAxis31Canonical : excludesAxis 29689043 false [3,13,21,26] := fun t v c nd => axis_impossible 29689043 false [3,13,21,26] bankPool canonicalSteps69214216 (by decide +kernel) v c nd
private theorem rowAxis31 : excludesAxis 29993153 false [10,13,22,25] :=
  reindexAxis perm31024 perm31024Surj (by decide +kernel) (by decide +kernel) rowAxis31Canonical
private def perm04321 (i : Fin 5) : Fin 5 := ([0,4,3,2,1] : List (Fin 5))[i.val]!
private theorem perm04321Surj : Function.Surjective perm04321 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm04321 i = j
  decide +kernel
private theorem rowAxis32Canonical : excludesAxis 6639489 false [3,12,21,26] := fun t v c nd => axis_impossible 6639489 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis32 : excludesAxis 29993153 false [11,12,17,22] :=
  reindexAxis perm04321 perm04321Surj (by decide +kernel) (by decide +kernel) rowAxis32Canonical
private def perm14320 (i : Fin 5) : Fin 5 := ([1,4,3,2,0] : List (Fin 5))[i.val]!
private theorem perm14320Surj : Function.Surjective perm14320 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm14320 i = j
  decide +kernel
private theorem rowAxis33Canonical : excludesAxis 1396614 false [3,12,21,26] := fun t v c nd => axis_impossible 1396614 false [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem rowAxis33 : excludesAxis 29993153 false [11,12,18,21] :=
  reindexAxis perm14320 perm14320Surj (by decide +kernel) (by decide +kernel) rowAxis33Canonical
private def perm32014 (i : Fin 5) : Fin 5 := ([3,2,0,1,4] : List (Fin 5))[i.val]!
private theorem perm32014Surj : Function.Surjective perm32014 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm32014 i = j
  decide +kernel
private theorem rowAxis34Canonical : excludesAxis 29558099 false [3,13,21,26] := fun t v c nd => axis_impossible 29558099 false [3,13,21,26] bankPool canonicalSteps69214216 (by decide +kernel) v c nd
private theorem rowAxis34 : excludesAxis 29993153 false [11,12,22,25] :=
  reindexAxis perm32014 perm32014Surj (by decide +kernel) (by decide +kernel) rowAxis34Canonical
private def perm34012 (i : Fin 5) : Fin 5 := ([3,4,0,1,2] : List (Fin 5))[i.val]!
private theorem perm34012Surj : Function.Surjective perm34012 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, perm34012 i = j
  decide +kernel
private theorem rowAxis35Canonical : excludesAxis 10684307 false [3,13,21,26] := fun t v c nd => axis_impossible 10684307 false [3,13,21,26] bankPool canonicalSteps69214216 (by decide +kernel) v c nd
private theorem rowAxis35 : excludesAxis 29993153 false [11,13,22,24] :=
  reindexAxis perm34012 perm34012Surj (by decide +kernel) (by decide +kernel) rowAxis35Canonical
private theorem colAxis0Canonical : excludesAxis 29993153 true [3,12,21,26] := fun t v c nd => axis_impossible 29993153 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis0 : excludesAxis 29993153 true [3,12,21,26] :=
  reindexAxis perm01234 perm01234Surj (by decide +kernel) (by decide +kernel) colAxis0Canonical
private theorem colAxis1Canonical : excludesAxis 29989185 true [3,12,21,26] := fun t v c nd => axis_impossible 29989185 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis1 : excludesAxis 29993153 true [3,12,22,25] :=
  reindexAxis perm01324 perm01324Surj (by decide +kernel) (by decide +kernel) colAxis1Canonical
private theorem colAxis2Canonical : excludesAxis 29739201 true [3,12,21,26] := fun t v c nd => axis_impossible 29739201 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis2 : excludesAxis 29993153 true [3,13,20,26] :=
  reindexAxis perm01243 perm01243Surj (by decide +kernel) (by decide +kernel) colAxis2Canonical
private theorem colAxis3Canonical : excludesAxis 29727297 true [3,12,21,26] := fun t v c nd => axis_impossible 29727297 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis3 : excludesAxis 29993153 true [3,13,22,24] :=
  reindexAxis perm01342 perm01342Surj (by decide +kernel) (by decide +kernel) colAxis3Canonical
private theorem colAxis4Canonical : excludesAxis 29608257 true [3,12,21,26] := fun t v c nd => axis_impossible 29608257 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis4 : excludesAxis 29993153 true [3,14,20,25] :=
  reindexAxis perm01423 perm01423Surj (by decide +kernel) (by decide +kernel) colAxis4Canonical
private theorem colAxis5Canonical : excludesAxis 29600321 true [3,12,21,26] := fun t v c nd => axis_impossible 29600321 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis5 : excludesAxis 29993153 true [3,14,21,24] :=
  reindexAxis perm01432 perm01432Surj (by decide +kernel) (by decide +kernel) colAxis5Canonical
private theorem colAxis6Canonical : excludesAxis 27963585 true [3,12,21,26] := fun t v c nd => axis_impossible 27963585 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis6 : excludesAxis 29993153 true [5,10,19,28] :=
  reindexAxis perm02134 perm02134Surj (by decide +kernel) (by decide +kernel) colAxis6Canonical
private theorem colAxis7Canonical : excludesAxis 23900481 true [3,12,21,26] := fun t v c nd => axis_impossible 23900481 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis7 : excludesAxis 29993153 true [5,10,22,25] :=
  reindexAxis perm02314 perm02314Surj (by decide +kernel) (by decide +kernel) colAxis7Canonical
private theorem colAxis8Canonical : excludesAxis 27709633 true [3,12,21,26] := fun t v c nd => axis_impossible 27709633 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis8 : excludesAxis 29993153 true [5,11,18,28] :=
  reindexAxis perm02143 perm02143Surj (by decide +kernel) (by decide +kernel) colAxis8Canonical
private theorem colAxis9Canonical : excludesAxis 15520321 true [3,12,21,26] := fun t v c nd => axis_impossible 15520321 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis9 : excludesAxis 29993153 true [5,11,22,24] :=
  reindexAxis perm02341 perm02341Surj (by decide +kernel) (by decide +kernel) colAxis9Canonical
private theorem colAxis10Canonical : excludesAxis 23519553 true [3,12,21,26] := fun t v c nd => axis_impossible 23519553 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis10 : excludesAxis 29993153 true [5,14,18,25] :=
  reindexAxis perm02413 perm02413Surj (by decide +kernel) (by decide +kernel) colAxis10Canonical
private theorem colAxis11Canonical : excludesAxis 15393345 true [3,12,21,26] := fun t v c nd => axis_impossible 15393345 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis11 : excludesAxis 29993153 true [5,14,19,24] :=
  reindexAxis perm02431 perm02431Surj (by decide +kernel) (by decide +kernel) colAxis11Canonical
private theorem colAxis12Canonical : excludesAxis 27957633 true [3,12,21,26] := fun t v c nd => axis_impossible 27957633 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis12 : excludesAxis 29993153 true [6,9,19,28] :=
  reindexAxis perm03124 perm03124Surj (by decide +kernel) (by decide +kernel) colAxis12Canonical
private theorem colAxis13Canonical : excludesAxis 23898497 true [3,12,21,26] := fun t v c nd => axis_impossible 23898497 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis13 : excludesAxis 29993153 true [6,9,21,26] :=
  reindexAxis perm03214 perm03214Surj (by decide +kernel) (by decide +kernel) colAxis13Canonical
private theorem colAxis14Canonical : excludesAxis 27513217 true [3,12,21,26] := fun t v c nd => axis_impossible 27513217 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis14 : excludesAxis 29993153 true [6,11,17,28] :=
  reindexAxis perm04123 perm04123Surj (by decide +kernel) (by decide +kernel) colAxis14Canonical
private theorem colAxis15Canonical : excludesAxis 15504496 true [3,12,21,26] := fun t v c nd => axis_impossible 15504496 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis15 : excludesAxis 29993153 true [6,11,21,24] :=
  reindexAxis perm12340 perm12340Surj (by decide +kernel) (by decide +kernel) colAxis15Canonical
private theorem colAxis16Canonical : excludesAxis 23454081 true [3,12,21,26] := fun t v c nd => axis_impossible 23454081 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis16 : excludesAxis 29993153 true [6,13,17,26] :=
  reindexAxis perm04213 perm04213Surj (by decide +kernel) (by decide +kernel) colAxis16Canonical
private theorem colAxis17Canonical : excludesAxis 15377520 true [3,12,21,26] := fun t v c nd => axis_impossible 15377520 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis17 : excludesAxis 29993153 true [6,13,19,24] :=
  reindexAxis perm12430 perm12430Surj (by decide +kernel) (by decide +kernel) colAxis17Canonical
private theorem colAxis18Canonical : excludesAxis 27695745 true [3,12,21,26] := fun t v c nd => axis_impossible 27695745 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis18 : excludesAxis 29993153 true [7,9,18,28] :=
  reindexAxis perm03142 perm03142Surj (by decide +kernel) (by decide +kernel) colAxis18Canonical
private theorem colAxis19Canonical : excludesAxis 15518337 true [3,12,21,26] := fun t v c nd => axis_impossible 15518337 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis19 : excludesAxis 29993153 true [7,9,20,26] :=
  reindexAxis perm03241 perm03241Surj (by decide +kernel) (by decide +kernel) colAxis19Canonical
private theorem colAxis20Canonical : excludesAxis 27505281 true [3,12,21,26] := fun t v c nd => axis_impossible 27505281 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis20 : excludesAxis 29993153 true [7,10,17,28] :=
  reindexAxis perm04132 perm04132Surj (by decide +kernel) (by decide +kernel) colAxis20Canonical
private theorem colAxis21Canonical : excludesAxis 15502512 true [3,12,21,26] := fun t v c nd => axis_impossible 15502512 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis21 : excludesAxis 29993153 true [7,10,20,25] :=
  reindexAxis perm13240 perm13240Surj (by decide +kernel) (by decide +kernel) colAxis21Canonical
private theorem colAxis22Canonical : excludesAxis 15327873 true [3,12,21,26] := fun t v c nd => axis_impossible 15327873 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis22 : excludesAxis 29993153 true [7,12,17,26] :=
  reindexAxis perm04231 perm04231Surj (by decide +kernel) (by decide +kernel) colAxis22Canonical
private theorem colAxis23Canonical : excludesAxis 15312048 true [3,12,21,26] := fun t v c nd => axis_impossible 15312048 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis23 : excludesAxis 29993153 true [7,12,18,25] :=
  reindexAxis perm14230 perm14230Surj (by decide +kernel) (by decide +kernel) colAxis23Canonical
private theorem colAxis24Canonical : excludesAxis 23505665 true [3,12,21,26] := fun t v c nd => axis_impossible 23505665 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis24 : excludesAxis 29993153 true [9,14,18,21] :=
  reindexAxis perm03412 perm03412Surj (by decide +kernel) (by decide +kernel) colAxis24Canonical
private theorem colAxis25Canonical : excludesAxis 15387393 true [3,12,21,26] := fun t v c nd => axis_impossible 15387393 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis25 : excludesAxis 29993153 true [9,14,19,20] :=
  reindexAxis perm03421 perm03421Surj (by decide +kernel) (by decide +kernel) colAxis25Canonical
private theorem colAxis26Canonical : excludesAxis 23442177 true [3,12,21,26] := fun t v c nd => axis_impossible 23442177 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis26 : excludesAxis 29993153 true [10,13,17,22] :=
  reindexAxis perm04312 perm04312Surj (by decide +kernel) (by decide +kernel) colAxis26Canonical
private theorem colAxis27Canonical : excludesAxis 15371568 true [3,12,21,26] := fun t v c nd => axis_impossible 15371568 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis27 : excludesAxis 29993153 true [10,13,19,20] :=
  reindexAxis perm13420 perm13420Surj (by decide +kernel) (by decide +kernel) colAxis27Canonical
private theorem colAxis28Canonical : excludesAxis 15323905 true [3,12,21,26] := fun t v c nd => axis_impossible 15323905 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis28 : excludesAxis 29993153 true [11,12,17,22] :=
  reindexAxis perm04321 perm04321Surj (by decide +kernel) (by decide +kernel) colAxis28Canonical
private theorem colAxis29Canonical : excludesAxis 15308080 true [3,12,21,26] := fun t v c nd => axis_impossible 15308080 true [3,12,21,26] bankPool canonicalSteps69210120 (by decide +kernel) v c nd
private theorem colAxis29 : excludesAxis 29993153 true [11,12,18,21] :=
  reindexAxis perm14320 perm14320Surj (by decide +kernel) (by decide +kernel) colAxis29Canonical
private theorem bankCons {P : List M → Prop} {v : List M} {t : List (List M)}
    (h : P v) (r : ∀ z ∈ t, P z) : ∀ z ∈ v::t, P z := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hz; exact h; exact r z hz
private theorem bankScanFirst {cs can : List (List M)} {cl : List M}
    (h : missing cs [] = some cl) (s : cl.all (fun m => scan cs can 3 [m]) = true) :
    scan cs can 4 [] = true := by simpa [scan,h] using s
private def rowBanks : List (List M) := [[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,19,28],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,18,28],[6,9,19,28],[6,9,20,26],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[9,14,18,20],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[10,13,22,25],[11,12,17,22],[11,12,18,21],[11,12,22,25],[11,13,22,24]]
private theorem rowAll : ∀ v ∈ rowBanks, excludesNine 29993153 false v := (bankCons (liftAxis rowAxis0) (bankCons (liftAxis rowAxis1) (bankCons (liftAxis rowAxis2) (bankCons (liftAxis rowAxis3) (bankCons (liftAxis rowAxis4) (bankCons (liftAxis rowAxis5) (bankCons (liftAxis rowAxis6) (bankCons (liftAxis rowAxis7) (bankCons (liftAxis rowAxis8) (bankCons (liftAxis rowAxis9) (bankCons (liftAxis rowAxis10) (bankCons (liftAxis rowAxis11) (bankCons (liftAxis rowAxis12) (bankCons (liftAxis rowAxis13) (bankCons (liftAxis rowAxis14) (bankCons (liftAxis rowAxis15) (bankCons (liftAxis rowAxis16) (bankCons (liftAxis rowAxis17) (bankCons (liftAxis rowAxis18) (bankCons (liftAxis rowAxis19) (bankCons (liftAxis rowAxis20) (bankCons (liftAxis rowAxis21) (bankCons (liftAxis rowAxis22) (bankCons (liftAxis rowAxis23) (bankCons (liftAxis rowAxis24) (bankCons (liftAxis rowAxis25) (bankCons rowAxis26 (bankCons (liftAxis rowAxis27) (bankCons (liftAxis rowAxis28) (bankCons (liftAxis rowAxis29) (bankCons (liftAxis rowAxis30) (bankCons (liftAxis rowAxis31) (bankCons (liftAxis rowAxis32) (bankCons (liftAxis rowAxis33) (bankCons (liftAxis rowAxis34) (bankCons (liftAxis rowAxis35) (by simp : ∀ z ∈ ([] : List (List M)), excludesNine 29993153 false z)))))))))))))))))))))))))))))))))))))
private theorem rowFour : allFour rowBanks = true := by decide +kernel
private theorem rowFirst : missing (clauses 29993153 false) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS1 : scan (clauses 29993153 false) rowBanks 3 [1] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS5 : scan (clauses 29993153 false) rowBanks 3 [5] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS9 : scan (clauses 29993153 false) rowBanks 3 [9] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS13 : scan (clauses 29993153 false) rowBanks 3 [13] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS17 : scan (clauses 29993153 false) rowBanks 3 [17] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS21 : scan (clauses 29993153 false) rowBanks 3 [21] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS25 : scan (clauses 29993153 false) rowBanks 3 [25] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem rowS29 : scan (clauses 29993153 false) rowBanks 3 [29] = true := by decide +kernel
private theorem rowScan : scan (clauses 29993153 false) rowBanks 4 [] = true := by
  apply bankScanFirst rowFirst
  simp only [List.all_cons,List.all_nil,rowS1,rowS5,rowS9,rowS13,rowS17,rowS21,rowS25,rowS29,Bool.true_and]
private def colBanks : List (List M) := [[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,10,19,28],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[11,12,17,22],[11,12,18,21]]
private theorem colAll : ∀ v ∈ colBanks, excludesNine 29993153 true v := (bankCons (liftAxis colAxis0) (bankCons (liftAxis colAxis1) (bankCons (liftAxis colAxis2) (bankCons (liftAxis colAxis3) (bankCons (liftAxis colAxis4) (bankCons (liftAxis colAxis5) (bankCons (liftAxis colAxis6) (bankCons (liftAxis colAxis7) (bankCons (liftAxis colAxis8) (bankCons (liftAxis colAxis9) (bankCons (liftAxis colAxis10) (bankCons (liftAxis colAxis11) (bankCons (liftAxis colAxis12) (bankCons (liftAxis colAxis13) (bankCons (liftAxis colAxis14) (bankCons (liftAxis colAxis15) (bankCons (liftAxis colAxis16) (bankCons (liftAxis colAxis17) (bankCons (liftAxis colAxis18) (bankCons (liftAxis colAxis19) (bankCons (liftAxis colAxis20) (bankCons (liftAxis colAxis21) (bankCons (liftAxis colAxis22) (bankCons (liftAxis colAxis23) (bankCons (liftAxis colAxis24) (bankCons (liftAxis colAxis25) (bankCons (liftAxis colAxis26) (bankCons (liftAxis colAxis27) (bankCons (liftAxis colAxis28) (bankCons (liftAxis colAxis29) (by simp : ∀ z ∈ ([] : List (List M)), excludesNine 29993153 true z)))))))))))))))))))))))))))))))
private theorem colFour : allFour colBanks = true := by decide +kernel
private theorem colFirst : missing (clauses 29993153 true) [] = some [1,5,9,13,17,21,25,29] := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS1 : scan (clauses 29993153 true) colBanks 3 [1] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS5 : scan (clauses 29993153 true) colBanks 3 [5] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS9 : scan (clauses 29993153 true) colBanks 3 [9] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS13 : scan (clauses 29993153 true) colBanks 3 [13] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS17 : scan (clauses 29993153 true) colBanks 3 [17] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS21 : scan (clauses 29993153 true) colBanks 3 [21] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS25 : scan (clauses 29993153 true) colBanks 3 [25] = true := by decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 80000 in
private theorem colS29 : scan (clauses 29993153 true) colBanks 3 [29] = true := by decide +kernel
private theorem colScan : scan (clauses 29993153 true) colBanks 4 [] = true := by
  apply bankScanFirst colFirst
  simp only [List.all_cons,List.all_nil,colS1,colS5,colS9,colS13,colS17,colS21,colS25,colS29,Bool.true_and]
private theorem applyEight (slack : ∀ r ∈ rowBanks, ∀ c ∈ colBanks, deniesQuartets 29993153 r c)
    (gs : List G) (len : gs.length ≤ 8) (out : decode 29993153 ∈ gs.foldl step free) : False :=
  closeEightCounted 29993153 rowBanks colBanks rowScan colScan rowFour colFour rowAll colAll slack gs len out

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
private def sampleCells : List Cell := [(1,4),(2,0),(4,1),(3,3),(4,0),(0,3),(0,4),(2,0),(1,3),(3,3),(4,0),(2,4),(0,1),(1,3),(1,4),(4,0),(3,2),(4,1),(0,1),(2,0),(3,2),(2,4),(1,0),(2,2),(4,1),(0,1),(1,0),(4,1),(0,2),(2,4),(3,3),(1,4),(4,1),(3,2),(0,2),(0,4),(1,3),(3,3),(0,1),(2,2),(1,3),(4,0),(2,4),(0,3),(2,2),(0,4),(2,2),(1,0),(4,0),(1,0),(3,2),(3,3),(0,3),(0,2),(3,2),(2,0),(1,4),(4,1),(0,2),(1,4),(0,3),(0,4),(2,4),(4,1),(0,4),(1,0),(2,4),(4,0),(3,2),(0,4),(2,2),(4,1),(0,1),(3,3),(0,3),(4,0),(0,1),(0,2),(2,0),(3,2),(0,3),(3,3),(0,3),(2,0),(1,3),(0,3),(3,2),(0,4),(1,0),(1,3),(2,0),(2,2),(3,2),(2,4),(4,1),(3,3),(1,0),(0,4),(2,4),(0,2),(2,2),(4,0),(0,4),(2,4),(1,3),(1,4),(0,3),(2,2),(4,1),(0,4),(0,2),(2,0),(3,3),(0,4),(0,1),(1,4),(0,1),(3,3),(1,0),(1,4),(1,3),(3,3),(0,1),(0,1),(1,3),(1,0),(0,2),(4,4),(2,1),(3,1),(4,3),(4,2),(2,3),(0,0),(2,3),(4,3),(3,1),(3,0),(2,1),(3,1),(1,2),(3,4),(4,4),(4,2),(2,1),(0,0),(3,0),(3,0),(2,3),(1,2),(1,2),(4,2),(2,1),(0,0),(1,1),(1,2),(4,4),(2,3),(1,2),(4,4),(3,4),(0,0),(4,4),(2,3),(3,0),(1,1),(2,1),(1,1),(4,3),(3,4),(4,3),(2,3),(3,4),(4,2),(1,1),(0,0),(3,0),(1,2),(3,4),(0,0),(4,2),(3,1),(0,0),(1,1),(4,3),(4,4),(3,0),(2,1),(4,3),(3,1),(1,2),(1,2),(3,4),(0,0),(2,3),(2,1),(3,1),(3,4),(0,0),(4,3),(1,2),(4,2),(1,1),(1,2),(3,4),(4,2),(2,3),(1,1),(0,0),(3,0),(1,1),(3,1),(4,4),(1,1),(2,1),(4,3),(0,0),(4,4),(4,3),(4,4),(4,2),(2,3),(2,1),(3,1),(2,3),(1,1),(4,3),(3,1),(3,4),(4,2),(3,0),(2,1),(4,3),(3,4),(0,0),(3,0),(1,1),(3,1),(3,4),(4,2),(3,0),(2,3),(3,1),(4,2),(1,1),(2,1),(0,0),(4,2),(4,4),(3,0),(4,4),(3,0),(2,3),(2,1)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def rw (m : M) : Nat := (#[0x0,0x800800020200840091000404040040982cc894014a6a4268605098240820c0,0x20200400491a018104814098c020006390060206200004120502210880c202,0xa02804024b1a85819581449cc42040fbbcce96076a6a467a6552b92c88e2c2,0x60440102c080801810001090422208a200011128581080888100a90041501104,0x60c40902c282809c10911094462608e2982dd9bc595aeacae960f998655831c4,0x60642106c0c99a19910491d0dae228a26391172a5e30808c9305ab2149d0d306,0x60e42906c2cb9a9d919591d4dee628e2fbbddfbe5f7aeacefb65fbb96dd8f3c6,0x140ad4b100142062484a24220018560404420001208504200098004480220410,0x148adcb1021620e648db2426041c56449c6ec89521cf6e6268f850dca42a24d0,0x142af4b5005d3a63c94ea56298d8760467d2060326a50424129d026588a2c612,0x14aafcb5025f3ae7c9dfa5669cdc7644fffece9727ef6e667afd52fdacaae6d2,0x744ed5b3c094a07a584a34b2423a5ea604431129789584a88198a944c1721514,0x74ceddb3c296a0fe58db34b6463e5ee69c6fd9bd79dfeeeae9f8f9dce57a35d4,0x746ef5b7c0ddba7bd94eb5f2dafa7ea667d3172b7eb584ac939dab65c9f2d716,0x74eefdb7c2dfbaffd9dfb5f6defe7ee6ffffdfbf7fffeeeefbfdfbfdedfaf7d6,0xb1102483d20450026204a092101811900002040800011110402040212050828,0xb910a483f22458426b14a0d25058159982ce8d4814a7b536c62549a360d28e8,0xb31224c3d695f01a724cb49b9c1a1196390264286201115160706231a85ca2a,0xbb12a4c3f6b5f85a7b5cb4dbdc5a159fbbceed6876a7b577e6756bb3e8deaea,0x6b55034afda0c51836205a99632389bb00013168d81091998502ad025355192c,0x6bd50b4affa2c59c36b15a9d672789fb982df9fcd95afbdbed62fd9a775d39ec,0x6b75234efde9df19b724dbd9fbe3a9bb6391376ade30919d9707af235bd5db2e,0x6bf52b4effebdf9db7b5dbddffe7a9fbfbbdfffedf7afbdfff67ffbb7fddfbee,0x1f1bd6f93d3465626e6a6e2b2119d71d04422041a0851531049a044692270c38,0x1f9bdef93f3665e66efb6e2f251dd75d9c6ee8d5a1cf7f736cfa54deb62f2cf8,0x1f3bf6fd3d7d7f63ef6eef6bb9d9f71d67d22643a6a51535169f06679aa7ce3a,0x1fbbfefd3f7f7fe7efffef6fbdddf75dfffeeed7a7ef7f777eff56ffbeafeefa,0x7f5fd7fbfdb4e57a7e6a7ebb633bdfbf04433169f89595b9859aad46d3771d3c,0x7fdfdffbffb6e5fe7efb7ebf673fdfff9c6ff9fdf9dffffbedfafddef77f3dfc,0x7f7ff7fffdfdff7bff6efffbfbfbffbf67d3376bfeb595bd979faf67dbf7df3e,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe] : Array Nat)[m.val]!
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def cw (m : M) : Nat := (#[0x0,0x148218800206008408930024041c0440408100420a1090140107040008910924,0x4068611580d90830514081c00a021a06182820008000230104000082160c2008,0x54ea799582df08b459d381e40e1e1e4658a920428a10b315050704821e9d292c,0x1110040200056018024400091c1201080009030308140a008c8a10c21220000,0x159318c02206568588b7402495dd2450c08190723a91d0b409cfa50c29b30924,0x41796155a0d95e31d164c1c09bc33a169828b030b08163a10cc8a18e372e2008,0x55fb79d5a2df5eb5d9f7c1e49fdf3e56d8a9b072ba91f3b50dcfa58e3fbf292c,0x2004020a4900810822001a10402001a826420a01046e0c002030126080004650,0x34861a8a4b06818c2a931a34443c05e866c30a430e7e9c142137166088914f74,0x606c631fc9d9893873409bd04a221bae3e6a2a01846e2f01243012e2960c6658,0x74ee7b9fcbdf89bc7bd39bf44e3e1fee7eeb2a438e7ebf15253716e29e9d6f7c,0x2115024a6900d709a2245a10d1e121b8a6429a3134ef4ca028f8b36ca1224650,0x35971aca6b06d78daab75a34d5fd25f8e6c39a733effdcb429ffb76ca9b34f74,0x617d635fe9d9df39f364dbd0dbe33bbebe6aba31b4ef6fa12cf8b3eeb72e6658,0x75ff7bdfebdfdfbdfbf7dbf4dfff3ffefeebba73beffffb52dffb7eebfbf6f7c,0xa008420142020420408240b2000c0010114458c4100004ad200481140409082,0x1e829ca0162620c60c9b242f241cc441419545ce4b10905ed3074c1148d199a6,0x4a68e53594f928725548a5cb2a02da07193c658cc100234bd6004893564cb08a,0x5eeafdb596ff28f65ddba5ef2e1ede4759bd65cecb10b35fd7074c935eddb9ae,0xb11846034207643842c640bb1c1e0118114d5bc718140eadac8e91d61629082,0x1f939ce0362676c78cbf642fb5dde451c195d5fe7b91d0fedbcfed1d69f399a6,0x4b79e575b4f97e73d56ce5cbbbc3fa17993cf5bcf18163ebdec8e99f776eb08a,0x5ffbfdf5b6ff7ef7ddffe5efbfdffe57d9bdf5fefb91f3ffdfcfed9f7fffb9ae,0x2a04862a5d20a14a26083e1b6020c1a927564f8d456e0c4af2305a71c040d6d2,0x3e869eaa5f26a1ce2e9b3e3f643cc5e967d74fcf4f7e9c5ef3375e71c8d1dff6,0x6a6ce73fddf9a97a7748bfdb6a22dbaf3f7e6f8dc56e2f4bf6305af3d64cf6da,0x7eeeffbfdfffa9fe7fdbbfff6e3edfef7fff6fcfcf7ebf5ff7375ef3deddfffe,0x2b15866a7d20f74ba62c7e1bf1e1e1b9a756dfbd75ef4ceafaf8fb7de162d6d2,0x3f979eea7f26f7cfaebf7e3ff5fde5f9e7d7dfff7fffdcfefbffff7de9f3dff6,0x6b7de77ffdf9ff7bf76cffdbfbe3fbbfbf7effbdf5ef6febfef8fbfff76ef6da,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe] : Array Nat)[m.val]!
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
private theorem fitT : Fits sampleCells (domain 127) (decode 29993153) (targetWord 127) := by
  unfold Fits decode
  simp only [Set.mem_setOf_eq]
  decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def turns : Array Bool := #[false,false]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perR : Array (Array (Fin 5)) := #[#[0,1,2,3,4],#[0,2,1,3,4]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perRM : Array (Array M) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],#[0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perC : Array (Array (Fin 5)) := #[#[0,1,2,3,4],#[0,1,3,2,4]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perCM : Array (Array M) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],#[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31]]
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
private theorem tableNum : ∀ (s : Fin 2) (p : Cell), table 29993153 (pointMove s p) = table 29993153 p := by decide +kernel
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
private theorem inv (s : Fin 2) : pointMove s ⁻¹' decode 29993153 = decode 29993153 := by
  ext p
  change (table 29993153 (pointMove s p) = true) ↔ (table 29993153 p = true)
  rw [tableNum]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem labelInv (s : Fin 2) (t : WireLabel) : pointMove s ⁻¹' labelSet t = labelSet (labelMove s t) := by
  ext p
  change (labelBit t (pointMove s p) = true) ↔ (labelBit (labelMove s t) p = true)
  rw [srcNum]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def bankReps : Array (List WireLabel) := #[rootLabels [3,12,21,26] [3,12,21,26],rootLabels [3,12,21,26] [3,12,22,25],rootLabels [3,12,21,26] [3,13,20,26],rootLabels [3,12,21,26] [3,13,22,24],rootLabels [3,12,21,26] [3,14,20,25],rootLabels [3,12,21,26] [3,14,21,24],rootLabels [3,12,21,26] [5,10,19,28],rootLabels [3,12,21,26] [5,10,22,25],rootLabels [3,12,21,26] [5,11,18,28],rootLabels [3,12,21,26] [5,11,22,24],rootLabels [3,12,21,26] [5,14,18,25],rootLabels [3,12,21,26] [5,14,19,24],rootLabels [3,12,21,26] [6,9,19,28],rootLabels [3,12,21,26] [6,9,21,26],rootLabels [3,12,21,26] [6,11,17,28],rootLabels [3,12,21,26] [6,11,21,24],rootLabels [3,12,21,26] [6,13,17,26],rootLabels [3,12,21,26] [6,13,19,24],rootLabels [3,12,21,26] [7,9,18,28],rootLabels [3,12,21,26] [7,9,20,26],rootLabels [3,12,21,26] [7,10,17,28],rootLabels [3,12,21,26] [7,10,20,25],rootLabels [3,12,21,26] [7,12,17,26],rootLabels [3,12,21,26] [7,12,18,25],rootLabels [3,12,21,26] [9,14,18,21],rootLabels [3,12,21,26] [9,14,19,20],rootLabels [3,12,21,26] [10,13,17,22],rootLabels [3,12,21,26] [10,13,19,20],rootLabels [3,12,21,26] [11,12,17,22],rootLabels [3,12,21,26] [11,12,18,21],rootLabels [3,12,22,25] [3,12,21,26],rootLabels [3,12,22,25] [3,12,22,25],rootLabels [3,12,22,25] [3,13,20,26],rootLabels [3,12,22,25] [3,13,22,24],rootLabels [3,12,22,25] [3,14,20,25],rootLabels [3,12,22,25] [3,14,21,24],rootLabels [3,12,22,25] [5,10,19,28],rootLabels [3,12,22,25] [5,10,22,25],rootLabels [3,12,22,25] [5,11,18,28],rootLabels [3,12,22,25] [5,11,22,24],rootLabels [3,12,22,25] [5,14,18,25],rootLabels [3,12,22,25] [5,14,19,24],rootLabels [3,12,22,25] [6,9,19,28],rootLabels [3,12,22,25] [6,9,21,26],rootLabels [3,12,22,25] [6,11,17,28],rootLabels [3,12,22,25] [6,11,21,24],rootLabels [3,12,22,25] [6,13,17,26],rootLabels [3,12,22,25] [6,13,19,24],rootLabels [3,12,22,25] [7,9,18,28],rootLabels [3,12,22,25] [7,9,20,26],rootLabels [3,12,22,25] [7,10,17,28],rootLabels [3,12,22,25] [7,10,20,25],rootLabels [3,12,22,25] [7,12,17,26],rootLabels [3,12,22,25] [7,12,18,25],rootLabels [3,12,22,25] [9,14,18,21],rootLabels [3,12,22,25] [9,14,19,20],rootLabels [3,12,22,25] [10,13,17,22],rootLabels [3,12,22,25] [10,13,19,20],rootLabels [3,12,22,25] [11,12,17,22],rootLabels [3,12,22,25] [11,12,18,21],rootLabels [3,13,20,26] [3,12,21,26],rootLabels [3,13,20,26] [3,12,22,25],rootLabels [3,13,20,26] [3,13,20,26],rootLabels [3,13,20,26] [3,13,22,24],rootLabels [3,13,20,26] [3,14,20,25],rootLabels [3,13,20,26] [3,14,21,24],rootLabels [3,13,20,26] [5,10,19,28],rootLabels [3,13,20,26] [5,10,22,25],rootLabels [3,13,20,26] [5,11,18,28],rootLabels [3,13,20,26] [5,11,22,24],rootLabels [3,13,20,26] [5,14,18,25],rootLabels [3,13,20,26] [5,14,19,24],rootLabels [3,13,20,26] [6,9,19,28],rootLabels [3,13,20,26] [6,9,21,26],rootLabels [3,13,20,26] [6,11,17,28],rootLabels [3,13,20,26] [6,11,21,24],rootLabels [3,13,20,26] [6,13,17,26],rootLabels [3,13,20,26] [6,13,19,24],rootLabels [3,13,20,26] [7,9,18,28],rootLabels [3,13,20,26] [7,9,20,26],rootLabels [3,13,20,26] [7,10,17,28],rootLabels [3,13,20,26] [7,10,20,25],rootLabels [3,13,20,26] [7,12,17,26],rootLabels [3,13,20,26] [7,12,18,25],rootLabels [3,13,20,26] [9,14,18,21],rootLabels [3,13,20,26] [9,14,19,20],rootLabels [3,13,20,26] [10,13,17,22],rootLabels [3,13,20,26] [10,13,19,20],rootLabels [3,13,20,26] [11,12,17,22],rootLabels [3,13,20,26] [11,12,18,21],rootLabels [3,13,22,24] [3,12,21,26],rootLabels [3,13,22,24] [3,12,22,25],rootLabels [3,13,22,24] [3,13,20,26],rootLabels [3,13,22,24] [3,13,22,24],rootLabels [3,13,22,24] [3,14,20,25],rootLabels [3,13,22,24] [3,14,21,24],rootLabels [3,13,22,24] [5,10,19,28],rootLabels [3,13,22,24] [5,10,22,25],rootLabels [3,13,22,24] [5,11,18,28],rootLabels [3,13,22,24] [5,11,22,24],rootLabels [3,13,22,24] [5,14,18,25],rootLabels [3,13,22,24] [5,14,19,24],rootLabels [3,13,22,24] [6,9,19,28],rootLabels [3,13,22,24] [6,9,21,26],rootLabels [3,13,22,24] [6,11,17,28],rootLabels [3,13,22,24] [6,11,21,24],rootLabels [3,13,22,24] [6,13,17,26],rootLabels [3,13,22,24] [6,13,19,24],rootLabels [3,13,22,24] [7,9,18,28],rootLabels [3,13,22,24] [7,9,20,26],rootLabels [3,13,22,24] [7,10,17,28],rootLabels [3,13,22,24] [7,10,20,25],rootLabels [3,13,22,24] [7,12,17,26],rootLabels [3,13,22,24] [7,12,18,25],rootLabels [3,13,22,24] [9,14,18,21],rootLabels [3,13,22,24] [9,14,19,20],rootLabels [3,13,22,24] [10,13,17,22],rootLabels [3,13,22,24] [10,13,19,20],rootLabels [3,13,22,24] [11,12,17,22],rootLabels [3,13,22,24] [11,12,18,21],rootLabels [3,14,20,25] [3,12,21,26],rootLabels [3,14,20,25] [3,12,22,25],rootLabels [3,14,20,25] [3,13,20,26],rootLabels [3,14,20,25] [3,13,22,24],rootLabels [3,14,20,25] [3,14,20,25],rootLabels [3,14,20,25] [3,14,21,24],rootLabels [3,14,20,25] [5,10,19,28],rootLabels [3,14,20,25] [5,10,22,25],rootLabels [3,14,20,25] [5,11,18,28],rootLabels [3,14,20,25] [5,11,22,24],rootLabels [3,14,20,25] [5,14,18,25],rootLabels [3,14,20,25] [5,14,19,24],rootLabels [3,14,20,25] [6,9,19,28],rootLabels [3,14,20,25] [6,9,21,26],rootLabels [3,14,20,25] [6,11,17,28],rootLabels [3,14,20,25] [6,11,21,24],rootLabels [3,14,20,25] [6,13,17,26],rootLabels [3,14,20,25] [6,13,19,24],rootLabels [3,14,20,25] [7,9,18,28],rootLabels [3,14,20,25] [7,9,20,26],rootLabels [3,14,20,25] [7,10,17,28],rootLabels [3,14,20,25] [7,10,20,25],rootLabels [3,14,20,25] [7,12,17,26],rootLabels [3,14,20,25] [7,12,18,25],rootLabels [3,14,20,25] [9,14,18,21],rootLabels [3,14,20,25] [9,14,19,20],rootLabels [3,14,20,25] [10,13,17,22],rootLabels [3,14,20,25] [10,13,19,20],rootLabels [3,14,20,25] [11,12,17,22],rootLabels [3,14,20,25] [11,12,18,21],rootLabels [3,14,21,24] [3,12,21,26],rootLabels [3,14,21,24] [3,12,22,25],rootLabels [3,14,21,24] [3,13,20,26],rootLabels [3,14,21,24] [3,13,22,24],rootLabels [3,14,21,24] [3,14,20,25],rootLabels [3,14,21,24] [3,14,21,24],rootLabels [3,14,21,24] [5,10,19,28],rootLabels [3,14,21,24] [5,10,22,25],rootLabels [3,14,21,24] [5,11,18,28],rootLabels [3,14,21,24] [5,11,22,24],rootLabels [3,14,21,24] [5,14,18,25],rootLabels [3,14,21,24] [5,14,19,24],rootLabels [3,14,21,24] [6,9,19,28],rootLabels [3,14,21,24] [6,9,21,26],rootLabels [3,14,21,24] [6,11,17,28],rootLabels [3,14,21,24] [6,11,21,24],rootLabels [3,14,21,24] [6,13,17,26],rootLabels [3,14,21,24] [6,13,19,24],rootLabels [3,14,21,24] [7,9,18,28],rootLabels [3,14,21,24] [7,9,20,26],rootLabels [3,14,21,24] [7,10,17,28],rootLabels [3,14,21,24] [7,10,20,25],rootLabels [3,14,21,24] [7,12,17,26],rootLabels [3,14,21,24] [7,12,18,25],rootLabels [3,14,21,24] [9,14,18,21],rootLabels [3,14,21,24] [9,14,19,20],rootLabels [3,14,21,24] [10,13,17,22],rootLabels [3,14,21,24] [10,13,19,20],rootLabels [3,14,21,24] [11,12,17,22],rootLabels [3,14,21,24] [11,12,18,21],rootLabels [6,9,18,28] [3,12,21,26],rootLabels [6,9,18,28] [3,12,22,25],rootLabels [6,9,18,28] [3,13,20,26],rootLabels [6,9,18,28] [3,13,22,24],rootLabels [6,9,18,28] [3,14,20,25],rootLabels [6,9,18,28] [3,14,21,24],rootLabels [6,9,18,28] [5,10,19,28],rootLabels [6,9,18,28] [5,10,22,25],rootLabels [6,9,18,28] [5,11,18,28],rootLabels [6,9,18,28] [5,11,22,24],rootLabels [6,9,18,28] [5,14,18,25],rootLabels [6,9,18,28] [5,14,19,24],rootLabels [6,9,18,28] [6,9,19,28],rootLabels [6,9,18,28] [6,9,21,26],rootLabels [6,9,18,28] [6,11,17,28],rootLabels [6,9,18,28] [6,11,21,24],rootLabels [6,9,18,28] [6,13,17,26],rootLabels [6,9,18,28] [6,13,19,24],rootLabels [6,9,18,28] [7,9,18,28],rootLabels [6,9,18,28] [7,9,20,26],rootLabels [6,9,18,28] [7,10,17,28],rootLabels [6,9,18,28] [7,10,20,25],rootLabels [6,9,18,28] [7,12,17,26],rootLabels [6,9,18,28] [7,12,18,25],rootLabels [6,9,18,28] [9,14,18,21],rootLabels [6,9,18,28] [9,14,19,20],rootLabels [6,9,18,28] [10,13,17,22],rootLabels [6,9,18,28] [10,13,19,20],rootLabels [6,9,18,28] [11,12,17,22],rootLabels [6,9,18,28] [11,12,18,21],rootLabels [6,9,19,28] [3,12,21,26],rootLabels [6,9,19,28] [3,12,22,25],rootLabels [6,9,19,28] [3,13,20,26],rootLabels [6,9,19,28] [3,13,22,24],rootLabels [6,9,19,28] [3,14,20,25],rootLabels [6,9,19,28] [3,14,21,24],rootLabels [6,9,19,28] [5,10,19,28],rootLabels [6,9,19,28] [5,10,22,25],rootLabels [6,9,19,28] [5,11,18,28],rootLabels [6,9,19,28] [5,11,22,24],rootLabels [6,9,19,28] [5,14,18,25],rootLabels [6,9,19,28] [5,14,19,24],rootLabels [6,9,19,28] [6,9,19,28],rootLabels [6,9,19,28] [6,9,21,26],rootLabels [6,9,19,28] [6,11,17,28],rootLabels [6,9,19,28] [6,11,21,24],rootLabels [6,9,19,28] [6,13,17,26],rootLabels [6,9,19,28] [6,13,19,24],rootLabels [6,9,19,28] [7,9,18,28],rootLabels [6,9,19,28] [7,9,20,26],rootLabels [6,9,19,28] [7,10,17,28],rootLabels [6,9,19,28] [7,10,20,25],rootLabels [6,9,19,28] [7,12,17,26],rootLabels [6,9,19,28] [7,12,18,25],rootLabels [6,9,19,28] [9,14,18,21],rootLabels [6,9,19,28] [9,14,19,20],rootLabels [6,9,19,28] [10,13,17,22],rootLabels [6,9,19,28] [10,13,19,20],rootLabels [6,9,19,28] [11,12,17,22],rootLabels [6,9,19,28] [11,12,18,21],rootLabels [6,11,17,28] [3,12,21,26],rootLabels [6,11,17,28] [3,12,22,25],rootLabels [6,11,17,28] [3,13,20,26],rootLabels [6,11,17,28] [3,13,22,24],rootLabels [6,11,17,28] [3,14,20,25],rootLabels [6,11,17,28] [3,14,21,24],rootLabels [6,11,17,28] [5,10,19,28],rootLabels [6,11,17,28] [5,10,22,25],rootLabels [6,11,17,28] [5,11,18,28],rootLabels [6,11,17,28] [5,11,22,24],rootLabels [6,11,17,28] [5,14,18,25],rootLabels [6,11,17,28] [5,14,19,24],rootLabels [6,11,17,28] [6,9,19,28],rootLabels [6,11,17,28] [6,9,21,26],rootLabels [6,11,17,28] [6,11,17,28],rootLabels [6,11,17,28] [6,11,21,24],rootLabels [6,11,17,28] [6,13,17,26],rootLabels [6,11,17,28] [6,13,19,24],rootLabels [6,11,17,28] [7,9,18,28],rootLabels [6,11,17,28] [7,9,20,26],rootLabels [6,11,17,28] [7,10,17,28],rootLabels [6,11,17,28] [7,10,20,25],rootLabels [6,11,17,28] [7,12,17,26],rootLabels [6,11,17,28] [7,12,18,25],rootLabels [6,11,17,28] [9,14,18,21],rootLabels [6,11,17,28] [9,14,19,20],rootLabels [6,11,17,28] [10,13,17,22],rootLabels [6,11,17,28] [10,13,19,20],rootLabels [6,11,17,28] [11,12,17,22],rootLabels [6,11,17,28] [11,12,18,21],rootLabels [6,11,21,24] [3,12,21,26],rootLabels [6,11,21,24] [3,12,22,25],rootLabels [6,11,21,24] [3,13,20,26],rootLabels [6,11,21,24] [3,13,22,24],rootLabels [6,11,21,24] [3,14,20,25],rootLabels [6,11,21,24] [3,14,21,24],rootLabels [6,11,21,24] [5,10,19,28],rootLabels [6,11,21,24] [5,10,22,25],rootLabels [6,11,21,24] [5,11,18,28],rootLabels [6,11,21,24] [5,11,22,24],rootLabels [6,11,21,24] [5,14,18,25],rootLabels [6,11,21,24] [5,14,19,24],rootLabels [6,11,21,24] [6,9,19,28],rootLabels [6,11,21,24] [6,9,21,26],rootLabels [6,11,21,24] [6,11,17,28],rootLabels [6,11,21,24] [6,11,21,24],rootLabels [6,11,21,24] [6,13,17,26],rootLabels [6,11,21,24] [6,13,19,24],rootLabels [6,11,21,24] [7,9,18,28],rootLabels [6,11,21,24] [7,9,20,26],rootLabels [6,11,21,24] [7,10,17,28],rootLabels [6,11,21,24] [7,10,20,25],rootLabels [6,11,21,24] [7,12,17,26],rootLabels [6,11,21,24] [7,12,18,25],rootLabels [6,11,21,24] [9,14,18,21],rootLabels [6,11,21,24] [9,14,19,20],rootLabels [6,11,21,24] [10,13,17,22],rootLabels [6,11,21,24] [10,13,19,20],rootLabels [6,11,21,24] [11,12,17,22],rootLabels [6,11,21,24] [11,12,18,21],rootLabels [7,9,18,28] [3,12,21,26],rootLabels [7,9,18,28] [3,12,22,25],rootLabels [7,9,18,28] [3,13,20,26],rootLabels [7,9,18,28] [3,13,22,24],rootLabels [7,9,18,28] [3,14,20,25],rootLabels [7,9,18,28] [3,14,21,24],rootLabels [7,9,18,28] [5,10,19,28],rootLabels [7,9,18,28] [5,10,22,25],rootLabels [7,9,18,28] [5,11,18,28],rootLabels [7,9,18,28] [5,11,22,24],rootLabels [7,9,18,28] [5,14,18,25],rootLabels [7,9,18,28] [5,14,19,24],rootLabels [7,9,18,28] [6,9,19,28],rootLabels [7,9,18,28] [6,9,21,26],rootLabels [7,9,18,28] [6,11,17,28],rootLabels [7,9,18,28] [6,11,21,24],rootLabels [7,9,18,28] [6,13,17,26],rootLabels [7,9,18,28] [6,13,19,24],rootLabels [7,9,18,28] [7,9,18,28],rootLabels [7,9,18,28] [7,9,20,26],rootLabels [7,9,18,28] [7,10,17,28],rootLabels [7,9,18,28] [7,10,20,25],rootLabels [7,9,18,28] [7,12,17,26],rootLabels [7,9,18,28] [7,12,18,25],rootLabels [7,9,18,28] [9,14,18,21],rootLabels [7,9,18,28] [9,14,19,20],rootLabels [7,9,18,28] [10,13,17,22],rootLabels [7,9,18,28] [10,13,19,20],rootLabels [7,9,18,28] [11,12,17,22],rootLabels [7,9,18,28] [11,12,18,21],rootLabels [7,10,17,28] [3,12,21,26],rootLabels [7,10,17,28] [3,12,22,25],rootLabels [7,10,17,28] [3,13,20,26],rootLabels [7,10,17,28] [3,13,22,24],rootLabels [7,10,17,28] [3,14,20,25],rootLabels [7,10,17,28] [3,14,21,24],rootLabels [7,10,17,28] [5,10,19,28],rootLabels [7,10,17,28] [5,10,22,25],rootLabels [7,10,17,28] [5,11,18,28],rootLabels [7,10,17,28] [5,11,22,24],rootLabels [7,10,17,28] [5,14,18,25],rootLabels [7,10,17,28] [5,14,19,24],rootLabels [7,10,17,28] [6,9,19,28],rootLabels [7,10,17,28] [6,9,21,26],rootLabels [7,10,17,28] [6,11,17,28],rootLabels [7,10,17,28] [6,11,21,24],rootLabels [7,10,17,28] [6,13,17,26],rootLabels [7,10,17,28] [6,13,19,24],rootLabels [7,10,17,28] [7,9,18,28],rootLabels [7,10,17,28] [7,9,20,26],rootLabels [7,10,17,28] [7,10,17,28],rootLabels [7,10,17,28] [7,10,20,25],rootLabels [7,10,17,28] [7,12,17,26],rootLabels [7,10,17,28] [7,12,18,25],rootLabels [7,10,17,28] [9,14,18,21],rootLabels [7,10,17,28] [9,14,19,20],rootLabels [7,10,17,28] [10,13,17,22],rootLabels [7,10,17,28] [10,13,19,20],rootLabels [7,10,17,28] [11,12,17,22],rootLabels [7,10,17,28] [11,12,18,21],rootLabels [7,10,20,25] [3,12,21,26],rootLabels [7,10,20,25] [3,12,22,25],rootLabels [7,10,20,25] [3,13,20,26],rootLabels [7,10,20,25] [3,13,22,24],rootLabels [7,10,20,25] [3,14,20,25],rootLabels [7,10,20,25] [3,14,21,24],rootLabels [7,10,20,25] [5,10,19,28],rootLabels [7,10,20,25] [5,10,22,25],rootLabels [7,10,20,25] [5,11,18,28],rootLabels [7,10,20,25] [5,11,22,24],rootLabels [7,10,20,25] [5,14,18,25],rootLabels [7,10,20,25] [5,14,19,24],rootLabels [7,10,20,25] [6,9,19,28],rootLabels [7,10,20,25] [6,9,21,26],rootLabels [7,10,20,25] [6,11,17,28],rootLabels [7,10,20,25] [6,11,21,24],rootLabels [7,10,20,25] [6,13,17,26],rootLabels [7,10,20,25] [6,13,19,24],rootLabels [7,10,20,25] [7,9,18,28],rootLabels [7,10,20,25] [7,9,20,26],rootLabels [7,10,20,25] [7,10,17,28],rootLabels [7,10,20,25] [7,10,20,25],rootLabels [7,10,20,25] [7,12,17,26],rootLabels [7,10,20,25] [7,12,18,25],rootLabels [7,10,20,25] [9,14,18,21],rootLabels [7,10,20,25] [9,14,19,20],rootLabels [7,10,20,25] [10,13,17,22],rootLabels [7,10,20,25] [10,13,19,20],rootLabels [7,10,20,25] [11,12,17,22],rootLabels [7,10,20,25] [11,12,18,21],rootLabels [9,14,18,20] [3,12,21,26],rootLabels [9,14,18,20] [3,13,20,26],rootLabels [9,14,18,20] [3,14,20,25],rootLabels [9,14,18,20] [5,10,19,28],rootLabels [9,14,18,20] [5,10,22,25],rootLabels [9,14,18,20] [5,11,18,28],rootLabels [9,14,18,20] [5,11,22,24],rootLabels [9,14,18,20] [5,14,18,25],rootLabels [9,14,18,20] [5,14,19,24],rootLabels [9,14,18,20] [6,11,17,28],rootLabels [9,14,18,20] [6,11,21,24],rootLabels [9,14,18,20] [6,13,17,26],rootLabels [9,14,18,20] [6,13,19,24],rootLabels [9,14,18,20] [7,12,17,26],rootLabels [9,14,18,20] [7,12,18,25],rootLabels [9,14,18,21] [3,12,21,26],rootLabels [9,14,18,21] [3,12,22,25],rootLabels [9,14,18,21] [3,13,20,26],rootLabels [9,14,18,21] [3,13,22,24],rootLabels [9,14,18,21] [3,14,20,25],rootLabels [9,14,18,21] [3,14,21,24],rootLabels [9,14,18,21] [5,10,19,28],rootLabels [9,14,18,21] [5,10,22,25],rootLabels [9,14,18,21] [5,11,18,28],rootLabels [9,14,18,21] [5,11,22,24],rootLabels [9,14,18,21] [5,14,18,25],rootLabels [9,14,18,21] [5,14,19,24],rootLabels [9,14,18,21] [6,9,19,28],rootLabels [9,14,18,21] [6,9,21,26],rootLabels [9,14,18,21] [6,11,17,28],rootLabels [9,14,18,21] [6,11,21,24],rootLabels [9,14,18,21] [6,13,17,26],rootLabels [9,14,18,21] [6,13,19,24],rootLabels [9,14,18,21] [7,9,18,28],rootLabels [9,14,18,21] [7,9,20,26],rootLabels [9,14,18,21] [7,10,17,28],rootLabels [9,14,18,21] [7,10,20,25],rootLabels [9,14,18,21] [7,12,17,26],rootLabels [9,14,18,21] [7,12,18,25],rootLabels [9,14,18,21] [9,14,18,21],rootLabels [9,14,18,21] [9,14,19,20],rootLabels [9,14,18,21] [10,13,17,22],rootLabels [9,14,18,21] [10,13,19,20],rootLabels [9,14,18,21] [11,12,17,22],rootLabels [9,14,18,21] [11,12,18,21],rootLabels [10,13,17,22] [3,12,21,26],rootLabels [10,13,17,22] [3,12,22,25],rootLabels [10,13,17,22] [3,13,20,26],rootLabels [10,13,17,22] [3,13,22,24],rootLabels [10,13,17,22] [3,14,20,25],rootLabels [10,13,17,22] [3,14,21,24],rootLabels [10,13,17,22] [5,10,19,28],rootLabels [10,13,17,22] [5,10,22,25],rootLabels [10,13,17,22] [5,11,18,28],rootLabels [10,13,17,22] [5,11,22,24],rootLabels [10,13,17,22] [5,14,18,25],rootLabels [10,13,17,22] [5,14,19,24],rootLabels [10,13,17,22] [6,9,19,28],rootLabels [10,13,17,22] [6,9,21,26],rootLabels [10,13,17,22] [6,11,17,28],rootLabels [10,13,17,22] [6,11,21,24],rootLabels [10,13,17,22] [6,13,17,26],rootLabels [10,13,17,22] [6,13,19,24],rootLabels [10,13,17,22] [7,9,18,28],rootLabels [10,13,17,22] [7,9,20,26],rootLabels [10,13,17,22] [7,10,17,28],rootLabels [10,13,17,22] [7,10,20,25],rootLabels [10,13,17,22] [7,12,17,26],rootLabels [10,13,17,22] [7,12,18,25],rootLabels [10,13,17,22] [9,14,18,21],rootLabels [10,13,17,22] [9,14,19,20],rootLabels [10,13,17,22] [10,13,17,22],rootLabels [10,13,17,22] [10,13,19,20],rootLabels [10,13,17,22] [11,12,17,22],rootLabels [10,13,17,22] [11,12,18,21],rootLabels [10,13,19,20] [3,12,21,26],rootLabels [10,13,19,20] [3,12,22,25],rootLabels [10,13,19,20] [3,13,20,26],rootLabels [10,13,19,20] [3,13,22,24],rootLabels [10,13,19,20] [3,14,20,25],rootLabels [10,13,19,20] [3,14,21,24],rootLabels [10,13,19,20] [5,10,19,28],rootLabels [10,13,19,20] [5,10,22,25],rootLabels [10,13,19,20] [5,11,18,28],rootLabels [10,13,19,20] [5,11,22,24],rootLabels [10,13,19,20] [5,14,18,25],rootLabels [10,13,19,20] [5,14,19,24],rootLabels [10,13,19,20] [6,9,19,28],rootLabels [10,13,19,20] [6,9,21,26],rootLabels [10,13,19,20] [6,11,17,28],rootLabels [10,13,19,20] [6,11,21,24],rootLabels [10,13,19,20] [6,13,17,26],rootLabels [10,13,19,20] [6,13,19,24],rootLabels [10,13,19,20] [7,9,18,28],rootLabels [10,13,19,20] [7,9,20,26],rootLabels [10,13,19,20] [7,10,17,28],rootLabels [10,13,19,20] [7,10,20,25],rootLabels [10,13,19,20] [7,12,17,26],rootLabels [10,13,19,20] [7,12,18,25],rootLabels [10,13,19,20] [9,14,18,21],rootLabels [10,13,19,20] [9,14,19,20],rootLabels [10,13,19,20] [10,13,17,22],rootLabels [10,13,19,20] [10,13,19,20],rootLabels [10,13,19,20] [11,12,17,22],rootLabels [10,13,19,20] [11,12,18,21],rootLabels [10,13,22,25] [3,12,21,26],rootLabels [10,13,22,25] [3,12,22,25],rootLabels [10,13,22,25] [3,13,20,26],rootLabels [10,13,22,25] [3,13,22,24],rootLabels [10,13,22,25] [3,14,20,25],rootLabels [10,13,22,25] [3,14,21,24],rootLabels [10,13,22,25] [5,10,19,28],rootLabels [10,13,22,25] [5,10,22,25],rootLabels [10,13,22,25] [5,11,18,28],rootLabels [10,13,22,25] [5,11,22,24],rootLabels [10,13,22,25] [5,14,18,25],rootLabels [10,13,22,25] [5,14,19,24],rootLabels [10,13,22,25] [6,9,19,28],rootLabels [10,13,22,25] [6,9,21,26],rootLabels [10,13,22,25] [6,11,17,28],rootLabels [10,13,22,25] [6,11,21,24],rootLabels [10,13,22,25] [6,13,17,26],rootLabels [10,13,22,25] [6,13,19,24],rootLabels [10,13,22,25] [7,9,18,28],rootLabels [10,13,22,25] [7,9,20,26],rootLabels [10,13,22,25] [7,10,17,28],rootLabels [10,13,22,25] [7,10,20,25],rootLabels [10,13,22,25] [7,12,17,26],rootLabels [10,13,22,25] [7,12,18,25],rootLabels [10,13,22,25] [9,14,18,21],rootLabels [10,13,22,25] [9,14,19,20],rootLabels [10,13,22,25] [10,13,17,22],rootLabels [10,13,22,25] [10,13,19,20],rootLabels [10,13,22,25] [11,12,17,22],rootLabels [10,13,22,25] [11,12,18,21],rootLabels [11,13,22,24] [3,12,21,26],rootLabels [11,13,22,24] [3,13,20,26],rootLabels [11,13,22,24] [3,14,20,25],rootLabels [11,13,22,24] [5,10,19,28],rootLabels [11,13,22,24] [5,10,22,25],rootLabels [11,13,22,24] [5,11,18,28],rootLabels [11,13,22,24] [5,11,22,24],rootLabels [11,13,22,24] [5,14,18,25],rootLabels [11,13,22,24] [5,14,19,24],rootLabels [11,13,22,24] [6,11,17,28],rootLabels [11,13,22,24] [6,11,21,24],rootLabels [11,13,22,24] [6,13,17,26],rootLabels [11,13,22,24] [6,13,19,24],rootLabels [11,13,22,24] [7,12,17,26],rootLabels [11,13,22,24] [7,12,18,25]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def rep (j : Fin 540) := bankReps[j.val]!
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def approveAt (j : Nat) := essentialCheck 127 8 (((bankReps[j]!).map (labelWire rw cw)).map (· &&& domain 127))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_8 : ∀ i, 0 ≤ i → i < 8 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 0 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region8_16 : ∀ i, 8 ≤ i → i < 16 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 8 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_16 : ∀ i, 0 ≤ i → i < 16 → approveAt i = true := range_split region0_8 region8_16
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region16_24 : ∀ i, 16 ≤ i → i < 24 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 16 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region24_28 : ∀ i, 24 ≤ i → i < 28 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 24 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region28_33 : ∀ i, 28 ≤ i → i < 33 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 28 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region24_33 : ∀ i, 24 ≤ i → i < 33 → approveAt i = true := range_split region24_28 region28_33
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region16_33 : ∀ i, 16 ≤ i → i < 33 → approveAt i = true := range_split region16_24 region24_33
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_33 : ∀ i, 0 ≤ i → i < 33 → approveAt i = true := range_split region0_16 region16_33
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region33_41 : ∀ i, 33 ≤ i → i < 41 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 33 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region41_45 : ∀ i, 41 ≤ i → i < 45 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 41 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region45_50 : ∀ i, 45 ≤ i → i < 50 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 45 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region41_50 : ∀ i, 41 ≤ i → i < 50 → approveAt i = true := range_split region41_45 region45_50
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region33_50 : ∀ i, 33 ≤ i → i < 50 → approveAt i = true := range_split region33_41 region41_50
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region50_58 : ∀ i, 50 ≤ i → i < 58 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 50 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region58_62 : ∀ i, 58 ≤ i → i < 62 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 58 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region62_67 : ∀ i, 62 ≤ i → i < 67 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 62 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region58_67 : ∀ i, 58 ≤ i → i < 67 → approveAt i = true := range_split region58_62 region62_67
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region50_67 : ∀ i, 50 ≤ i → i < 67 → approveAt i = true := range_split region50_58 region58_67
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region33_67 : ∀ i, 33 ≤ i → i < 67 → approveAt i = true := range_split region33_50 region50_67
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_67 : ∀ i, 0 ≤ i → i < 67 → approveAt i = true := range_split region0_33 region33_67
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region67_75 : ∀ i, 67 ≤ i → i < 75 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 67 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region75_79 : ∀ i, 75 ≤ i → i < 79 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 75 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region79_84 : ∀ i, 79 ≤ i → i < 84 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 79 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region75_84 : ∀ i, 75 ≤ i → i < 84 → approveAt i = true := range_split region75_79 region79_84
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region67_84 : ∀ i, 67 ≤ i → i < 84 → approveAt i = true := range_split region67_75 region75_84
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region84_92 : ∀ i, 84 ≤ i → i < 92 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 84 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region92_96 : ∀ i, 92 ≤ i → i < 96 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 92 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region96_101 : ∀ i, 96 ≤ i → i < 101 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 96 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region92_101 : ∀ i, 92 ≤ i → i < 101 → approveAt i = true := range_split region92_96 region96_101
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region84_101 : ∀ i, 84 ≤ i → i < 101 → approveAt i = true := range_split region84_92 region92_101
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region67_101 : ∀ i, 67 ≤ i → i < 101 → approveAt i = true := range_split region67_84 region84_101
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region101_109 : ∀ i, 101 ≤ i → i < 109 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 101 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region109_113 : ∀ i, 109 ≤ i → i < 113 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 109 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region113_118 : ∀ i, 113 ≤ i → i < 118 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 113 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region109_118 : ∀ i, 109 ≤ i → i < 118 → approveAt i = true := range_split region109_113 region113_118
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region101_118 : ∀ i, 101 ≤ i → i < 118 → approveAt i = true := range_split region101_109 region109_118
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region118_126 : ∀ i, 118 ≤ i → i < 126 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 118 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region126_130 : ∀ i, 126 ≤ i → i < 130 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 126 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region130_135 : ∀ i, 130 ≤ i → i < 135 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 130 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region126_135 : ∀ i, 126 ≤ i → i < 135 → approveAt i = true := range_split region126_130 region130_135
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region118_135 : ∀ i, 118 ≤ i → i < 135 → approveAt i = true := range_split region118_126 region126_135
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region101_135 : ∀ i, 101 ≤ i → i < 135 → approveAt i = true := range_split region101_118 region118_135
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region67_135 : ∀ i, 67 ≤ i → i < 135 → approveAt i = true := range_split region67_101 region101_135
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_135 : ∀ i, 0 ≤ i → i < 135 → approveAt i = true := range_split region0_67 region67_135
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region135_143 : ∀ i, 135 ≤ i → i < 143 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 135 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region143_151 : ∀ i, 143 ≤ i → i < 151 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 143 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region135_151 : ∀ i, 135 ≤ i → i < 151 → approveAt i = true := range_split region135_143 region143_151
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region151_159 : ∀ i, 151 ≤ i → i < 159 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 151 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region159_163 : ∀ i, 159 ≤ i → i < 163 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 159 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region163_168 : ∀ i, 163 ≤ i → i < 168 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 163 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region159_168 : ∀ i, 159 ≤ i → i < 168 → approveAt i = true := range_split region159_163 region163_168
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region151_168 : ∀ i, 151 ≤ i → i < 168 → approveAt i = true := range_split region151_159 region159_168
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region135_168 : ∀ i, 135 ≤ i → i < 168 → approveAt i = true := range_split region135_151 region151_168
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region168_176 : ∀ i, 168 ≤ i → i < 176 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 168 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region176_180 : ∀ i, 176 ≤ i → i < 180 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 176 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region180_185 : ∀ i, 180 ≤ i → i < 185 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 180 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region176_185 : ∀ i, 176 ≤ i → i < 185 → approveAt i = true := range_split region176_180 region180_185
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region168_185 : ∀ i, 168 ≤ i → i < 185 → approveAt i = true := range_split region168_176 region176_185
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region185_193 : ∀ i, 185 ≤ i → i < 193 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 185 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region193_197 : ∀ i, 193 ≤ i → i < 197 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 193 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region197_202 : ∀ i, 197 ≤ i → i < 202 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 197 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region193_202 : ∀ i, 193 ≤ i → i < 202 → approveAt i = true := range_split region193_197 region197_202
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region185_202 : ∀ i, 185 ≤ i → i < 202 → approveAt i = true := range_split region185_193 region193_202
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region168_202 : ∀ i, 168 ≤ i → i < 202 → approveAt i = true := range_split region168_185 region185_202
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region135_202 : ∀ i, 135 ≤ i → i < 202 → approveAt i = true := range_split region135_168 region168_202
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region202_210 : ∀ i, 202 ≤ i → i < 210 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 202 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region210_214 : ∀ i, 210 ≤ i → i < 214 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 210 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region214_219 : ∀ i, 214 ≤ i → i < 219 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 214 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region210_219 : ∀ i, 210 ≤ i → i < 219 → approveAt i = true := range_split region210_214 region214_219
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region202_219 : ∀ i, 202 ≤ i → i < 219 → approveAt i = true := range_split region202_210 region210_219
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region219_227 : ∀ i, 219 ≤ i → i < 227 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 219 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region227_231 : ∀ i, 227 ≤ i → i < 231 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 227 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region231_236 : ∀ i, 231 ≤ i → i < 236 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 231 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region227_236 : ∀ i, 227 ≤ i → i < 236 → approveAt i = true := range_split region227_231 region231_236
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region219_236 : ∀ i, 219 ≤ i → i < 236 → approveAt i = true := range_split region219_227 region227_236
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region202_236 : ∀ i, 202 ≤ i → i < 236 → approveAt i = true := range_split region202_219 region219_236
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region236_244 : ∀ i, 236 ≤ i → i < 244 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 236 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region244_248 : ∀ i, 244 ≤ i → i < 248 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 244 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region248_253 : ∀ i, 248 ≤ i → i < 253 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 248 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region244_253 : ∀ i, 244 ≤ i → i < 253 → approveAt i = true := range_split region244_248 region248_253
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region236_253 : ∀ i, 236 ≤ i → i < 253 → approveAt i = true := range_split region236_244 region244_253
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region253_261 : ∀ i, 253 ≤ i → i < 261 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 253 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region261_265 : ∀ i, 261 ≤ i → i < 265 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 261 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region265_270 : ∀ i, 265 ≤ i → i < 270 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 265 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region261_270 : ∀ i, 261 ≤ i → i < 270 → approveAt i = true := range_split region261_265 region265_270
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region253_270 : ∀ i, 253 ≤ i → i < 270 → approveAt i = true := range_split region253_261 region261_270
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region236_270 : ∀ i, 236 ≤ i → i < 270 → approveAt i = true := range_split region236_253 region253_270
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region202_270 : ∀ i, 202 ≤ i → i < 270 → approveAt i = true := range_split region202_236 region236_270
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region135_270 : ∀ i, 135 ≤ i → i < 270 → approveAt i = true := range_split region135_202 region202_270
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_270 : ∀ i, 0 ≤ i → i < 270 → approveAt i = true := range_split region0_135 region135_270
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region270_278 : ∀ i, 270 ≤ i → i < 278 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 270 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region278_286 : ∀ i, 278 ≤ i → i < 286 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 278 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region270_286 : ∀ i, 270 ≤ i → i < 286 → approveAt i = true := range_split region270_278 region278_286
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region286_294 : ∀ i, 286 ≤ i → i < 294 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 286 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region294_298 : ∀ i, 294 ≤ i → i < 298 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 294 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region298_303 : ∀ i, 298 ≤ i → i < 303 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 298 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region294_303 : ∀ i, 294 ≤ i → i < 303 → approveAt i = true := range_split region294_298 region298_303
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region286_303 : ∀ i, 286 ≤ i → i < 303 → approveAt i = true := range_split region286_294 region294_303
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region270_303 : ∀ i, 270 ≤ i → i < 303 → approveAt i = true := range_split region270_286 region286_303
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region303_311 : ∀ i, 303 ≤ i → i < 311 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 303 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region311_315 : ∀ i, 311 ≤ i → i < 315 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 311 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region315_320 : ∀ i, 315 ≤ i → i < 320 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 315 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region311_320 : ∀ i, 311 ≤ i → i < 320 → approveAt i = true := range_split region311_315 region315_320
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region303_320 : ∀ i, 303 ≤ i → i < 320 → approveAt i = true := range_split region303_311 region311_320
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region320_328 : ∀ i, 320 ≤ i → i < 328 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 320 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region328_332 : ∀ i, 328 ≤ i → i < 332 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 328 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region332_337 : ∀ i, 332 ≤ i → i < 337 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 332 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region328_337 : ∀ i, 328 ≤ i → i < 337 → approveAt i = true := range_split region328_332 region332_337
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region320_337 : ∀ i, 320 ≤ i → i < 337 → approveAt i = true := range_split region320_328 region328_337
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region303_337 : ∀ i, 303 ≤ i → i < 337 → approveAt i = true := range_split region303_320 region320_337
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region270_337 : ∀ i, 270 ≤ i → i < 337 → approveAt i = true := range_split region270_303 region303_337
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region337_345 : ∀ i, 337 ≤ i → i < 345 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 337 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region345_349 : ∀ i, 345 ≤ i → i < 349 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 345 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region349_354 : ∀ i, 349 ≤ i → i < 354 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 349 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region345_354 : ∀ i, 345 ≤ i → i < 354 → approveAt i = true := range_split region345_349 region349_354
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region337_354 : ∀ i, 337 ≤ i → i < 354 → approveAt i = true := range_split region337_345 region345_354
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region354_362 : ∀ i, 354 ≤ i → i < 362 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 354 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region362_366 : ∀ i, 362 ≤ i → i < 366 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 362 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region366_371 : ∀ i, 366 ≤ i → i < 371 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 366 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region362_371 : ∀ i, 362 ≤ i → i < 371 → approveAt i = true := range_split region362_366 region366_371
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region354_371 : ∀ i, 354 ≤ i → i < 371 → approveAt i = true := range_split region354_362 region362_371
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region337_371 : ∀ i, 337 ≤ i → i < 371 → approveAt i = true := range_split region337_354 region354_371
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region371_379 : ∀ i, 371 ≤ i → i < 379 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 371 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region379_383 : ∀ i, 379 ≤ i → i < 383 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 379 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region383_388 : ∀ i, 383 ≤ i → i < 388 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 383 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region379_388 : ∀ i, 379 ≤ i → i < 388 → approveAt i = true := range_split region379_383 region383_388
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region371_388 : ∀ i, 371 ≤ i → i < 388 → approveAt i = true := range_split region371_379 region379_388
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region388_396 : ∀ i, 388 ≤ i → i < 396 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 388 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region396_400 : ∀ i, 396 ≤ i → i < 400 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 396 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region400_405 : ∀ i, 400 ≤ i → i < 405 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 400 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region396_405 : ∀ i, 396 ≤ i → i < 405 → approveAt i = true := range_split region396_400 region400_405
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region388_405 : ∀ i, 388 ≤ i → i < 405 → approveAt i = true := range_split region388_396 region396_405
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region371_405 : ∀ i, 371 ≤ i → i < 405 → approveAt i = true := range_split region371_388 region388_405
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region337_405 : ∀ i, 337 ≤ i → i < 405 → approveAt i = true := range_split region337_371 region371_405
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region270_405 : ∀ i, 270 ≤ i → i < 405 → approveAt i = true := range_split region270_337 region337_405
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region405_413 : ∀ i, 405 ≤ i → i < 413 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 405 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region413_421 : ∀ i, 413 ≤ i → i < 421 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 413 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region405_421 : ∀ i, 405 ≤ i → i < 421 → approveAt i = true := range_split region405_413 region413_421
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region421_429 : ∀ i, 421 ≤ i → i < 429 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 421 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region429_433 : ∀ i, 429 ≤ i → i < 433 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 429 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region433_438 : ∀ i, 433 ≤ i → i < 438 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 433 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region429_438 : ∀ i, 429 ≤ i → i < 438 → approveAt i = true := range_split region429_433 region433_438
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region421_438 : ∀ i, 421 ≤ i → i < 438 → approveAt i = true := range_split region421_429 region429_438
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region405_438 : ∀ i, 405 ≤ i → i < 438 → approveAt i = true := range_split region405_421 region421_438
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region438_446 : ∀ i, 438 ≤ i → i < 446 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 438 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region446_450 : ∀ i, 446 ≤ i → i < 450 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 446 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region450_455 : ∀ i, 450 ≤ i → i < 455 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 450 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region446_455 : ∀ i, 446 ≤ i → i < 455 → approveAt i = true := range_split region446_450 region450_455
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region438_455 : ∀ i, 438 ≤ i → i < 455 → approveAt i = true := range_split region438_446 region446_455
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region455_463 : ∀ i, 455 ≤ i → i < 463 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 455 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region463_467 : ∀ i, 463 ≤ i → i < 467 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 463 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region467_472 : ∀ i, 467 ≤ i → i < 472 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 467 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region463_472 : ∀ i, 463 ≤ i → i < 472 → approveAt i = true := range_split region463_467 region467_472
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region455_472 : ∀ i, 455 ≤ i → i < 472 → approveAt i = true := range_split region455_463 region463_472
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region438_472 : ∀ i, 438 ≤ i → i < 472 → approveAt i = true := range_split region438_455 region455_472
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region405_472 : ∀ i, 405 ≤ i → i < 472 → approveAt i = true := range_split region405_438 region438_472
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region472_480 : ∀ i, 472 ≤ i → i < 480 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 472 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region480_484 : ∀ i, 480 ≤ i → i < 484 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 480 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region484_489 : ∀ i, 484 ≤ i → i < 489 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 484 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region480_489 : ∀ i, 480 ≤ i → i < 489 → approveAt i = true := range_split region480_484 region484_489
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region472_489 : ∀ i, 472 ≤ i → i < 489 → approveAt i = true := range_split region472_480 region480_489
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region489_497 : ∀ i, 489 ≤ i → i < 497 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 489 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region497_501 : ∀ i, 497 ≤ i → i < 501 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 497 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region501_506 : ∀ i, 501 ≤ i → i < 506 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 501 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region497_506 : ∀ i, 497 ≤ i → i < 506 → approveAt i = true := range_split region497_501 region501_506
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region489_506 : ∀ i, 489 ≤ i → i < 506 → approveAt i = true := range_split region489_497 region497_506
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region472_506 : ∀ i, 472 ≤ i → i < 506 → approveAt i = true := range_split region472_489 region489_506
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region506_514 : ∀ i, 506 ≤ i → i < 514 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 506 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region514_518 : ∀ i, 514 ≤ i → i < 518 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 514 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region518_523 : ∀ i, 518 ≤ i → i < 523 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 518 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region514_523 : ∀ i, 514 ≤ i → i < 523 → approveAt i = true := range_split region514_518 region518_523
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region506_523 : ∀ i, 506 ≤ i → i < 523 → approveAt i = true := range_split region506_514 region514_523
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region523_531 : ∀ i, 523 ≤ i → i < 531 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 523 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region531_535 : ∀ i, 531 ≤ i → i < 535 → approveAt i = true := span_ok (by decide +kernel : span approveAt 4 531 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region535_540 : ∀ i, 535 ≤ i → i < 540 → approveAt i = true := span_ok (by decide +kernel : span approveAt 5 535 = true)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region531_540 : ∀ i, 531 ≤ i → i < 540 → approveAt i = true := range_split region531_535 region535_540
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region523_540 : ∀ i, 523 ≤ i → i < 540 → approveAt i = true := range_split region523_531 region531_540
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region506_540 : ∀ i, 506 ≤ i → i < 540 → approveAt i = true := range_split region506_523 region523_540
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region472_540 : ∀ i, 472 ≤ i → i < 540 → approveAt i = true := range_split region472_506 region506_540
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region405_540 : ∀ i, 405 ≤ i → i < 540 → approveAt i = true := range_split region405_472 region472_540
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region270_540 : ∀ i, 270 ≤ i → i < 540 → approveAt i = true := range_split region270_405 region405_540
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem region0_540 : ∀ i, 0 ≤ i → i < 540 → approveAt i = true := range_split region0_270 region270_540
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem approved (j : Fin 540) : essentialCheck 127 8 (((rep j).map (labelWire rw cw)).map (· &&& domain 127)) = true := region0_540 j.val (Nat.zero_le _) j.isLt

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
[6,9,18,28],
[6,9,19,28],
[6,9,20,26],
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
[9,14,18,20],
[9,14,18,21],
[9,14,19,20],
[10,13,17,22],
[10,13,19,20],
[10,13,22,25],
[11,12,17,22],
[11,12,18,21],
[11,12,22,25],
[11,13,22,24]]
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
private def mappedOK (r c : List M) (v : Nat) := (rootLabels r c).all (fun t => (rep (Fin.ofNat 540 (v/2))).contains (labelMove (Fin.ofNat 2 v) t))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map0 : List Nat := [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK0 : zipOK (mappedOK [3,12,21,26]) colBanks map0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map1 : List Nat := [60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK1 : zipOK (mappedOK [3,12,22,25]) colBanks map1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map2 : List Nat := [120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK2 : zipOK (mappedOK [3,13,20,26]) colBanks map2 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map3 : List Nat := [180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK3 : zipOK (mappedOK [3,13,22,24]) colBanks map3 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map4 : List Nat := [240,242,244,246,248,250,252,254,256,258,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288,290,292,294,296,298]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK4 : zipOK (mappedOK [3,14,20,25]) colBanks map4 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map5 : List Nat := [300,302,304,306,308,310,312,314,316,318,320,322,324,326,328,330,332,334,336,338,340,342,344,346,348,350,352,354,356,358]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK5 : zipOK (mappedOK [3,14,21,24]) colBanks map5 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map6 : List Nat := [3,1,7,5,11,9,25,27,37,39,49,51,13,15,41,43,53,55,17,19,29,31,57,59,21,23,33,35,45,47]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK6 : zipOK (mappedOK [5,10,19,28]) colBanks map6 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map7 : List Nat := [63,61,67,65,71,69,85,87,97,99,109,111,73,75,101,103,113,115,77,79,89,91,117,119,81,83,93,95,105,107]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK7 : zipOK (mappedOK [5,10,22,25]) colBanks map7 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map8 : List Nat := [123,121,127,125,131,129,145,147,157,159,169,171,133,135,161,163,173,175,137,139,149,151,177,179,141,143,153,155,165,167]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK8 : zipOK (mappedOK [5,11,18,28]) colBanks map8 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map9 : List Nat := [183,181,187,185,191,189,205,207,217,219,229,231,193,195,221,223,233,235,197,199,209,211,237,239,201,203,213,215,225,227]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK9 : zipOK (mappedOK [5,11,22,24]) colBanks map9 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map10 : List Nat := [243,241,247,245,251,249,265,267,277,279,289,291,253,255,281,283,293,295,257,259,269,271,297,299,261,263,273,275,285,287]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK10 : zipOK (mappedOK [5,14,18,25]) colBanks map10 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map11 : List Nat := [303,301,307,305,311,309,325,327,337,339,349,351,313,315,341,343,353,355,317,319,329,331,357,359,321,323,333,335,345,347]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK11 : zipOK (mappedOK [5,14,19,24]) colBanks map11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map12 : List Nat := [360,362,364,366,368,370,372,374,376,378,380,382,384,386,388,390,392,394,396,398,400,402,404,406,408,410,412,414,416,418]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK12 : zipOK (mappedOK [6,9,18,28]) colBanks map12 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map13 : List Nat := [420,422,424,426,428,430,432,434,436,438,440,442,444,446,448,450,452,454,456,458,460,462,464,466,468,470,472,474,476,478]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK13 : zipOK (mappedOK [6,9,19,28]) colBanks map13 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map14 : List Nat := [363,361,367,365,371,369,385,387,397,399,409,411,373,375,401,403,413,415,377,379,389,391,417,419,381,383,393,395,405,407]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK14 : zipOK (mappedOK [6,9,20,26]) colBanks map14 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map15 : List Nat := [423,421,427,425,431,429,445,447,457,459,469,471,433,435,461,463,473,475,437,439,449,451,477,479,441,443,453,455,465,467]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK15 : zipOK (mappedOK [6,9,21,26]) colBanks map15 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map16 : List Nat := [480,482,484,486,488,490,492,494,496,498,500,502,504,506,508,510,512,514,516,518,520,522,524,526,528,530,532,534,536,538]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK16 : zipOK (mappedOK [6,11,17,28]) colBanks map16 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map17 : List Nat := [540,542,544,546,548,550,552,554,556,558,560,562,564,566,568,570,572,574,576,578,580,582,584,586,588,590,592,594,596,598]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK17 : zipOK (mappedOK [6,11,21,24]) colBanks map17 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map18 : List Nat := [483,481,487,485,491,489,505,507,517,519,529,531,493,495,521,523,533,535,497,499,509,511,537,539,501,503,513,515,525,527]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK18 : zipOK (mappedOK [6,13,17,26]) colBanks map18 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map19 : List Nat := [543,541,547,545,551,549,565,567,577,579,589,591,553,555,581,583,593,595,557,559,569,571,597,599,561,563,573,575,585,587]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK19 : zipOK (mappedOK [6,13,19,24]) colBanks map19 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map20 : List Nat := [600,602,604,606,608,610,612,614,616,618,620,622,624,626,628,630,632,634,636,638,640,642,644,646,648,650,652,654,656,658]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK20 : zipOK (mappedOK [7,9,18,28]) colBanks map20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map21 : List Nat := [603,601,607,605,611,609,625,627,637,639,649,651,613,615,641,643,653,655,617,619,629,631,657,659,621,623,633,635,645,647]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK21 : zipOK (mappedOK [7,9,20,26]) colBanks map21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map22 : List Nat := [660,662,664,666,668,670,672,674,676,678,680,682,684,686,688,690,692,694,696,698,700,702,704,706,708,710,712,714,716,718]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK22 : zipOK (mappedOK [7,10,17,28]) colBanks map22 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map23 : List Nat := [720,722,724,726,728,730,732,734,736,738,740,742,744,746,748,750,752,754,756,758,760,762,764,766,768,770,772,774,776,778]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK23 : zipOK (mappedOK [7,10,20,25]) colBanks map23 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map24 : List Nat := [663,661,667,665,671,669,685,687,697,699,709,711,673,675,701,703,713,715,677,679,689,691,717,719,681,683,693,695,705,707]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK24 : zipOK (mappedOK [7,12,17,26]) colBanks map24 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map25 : List Nat := [723,721,727,725,731,729,745,747,757,759,769,771,733,735,761,763,773,775,737,739,749,751,777,779,741,743,753,755,765,767]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK25 : zipOK (mappedOK [7,12,18,25]) colBanks map25 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map26 : List Nat := [780,781,782,783,784,785,786,788,790,792,794,796,787,789,798,800,802,804,791,793,799,801,806,808,795,797,803,805,807,809]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK26 : zipOK (mappedOK [9,14,18,20]) colBanks map26 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map27 : List Nat := [810,812,814,816,818,820,822,824,826,828,830,832,834,836,838,840,842,844,846,848,850,852,854,856,858,860,862,864,866,868]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK27 : zipOK (mappedOK [9,14,18,21]) colBanks map27 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map28 : List Nat := [813,811,817,815,821,819,835,837,847,849,859,861,823,825,851,853,863,865,827,829,839,841,867,869,831,833,843,845,855,857]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK28 : zipOK (mappedOK [9,14,19,20]) colBanks map28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map29 : List Nat := [870,872,874,876,878,880,882,884,886,888,890,892,894,896,898,900,902,904,906,908,910,912,914,916,918,920,922,924,926,928]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK29 : zipOK (mappedOK [10,13,17,22]) colBanks map29 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map30 : List Nat := [930,932,934,936,938,940,942,944,946,948,950,952,954,956,958,960,962,964,966,968,970,972,974,976,978,980,982,984,986,988]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK30 : zipOK (mappedOK [10,13,19,20]) colBanks map30 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map31 : List Nat := [990,992,994,996,998,1000,1002,1004,1006,1008,1010,1012,1014,1016,1018,1020,1022,1024,1026,1028,1030,1032,1034,1036,1038,1040,1042,1044,1046,1048]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK31 : zipOK (mappedOK [10,13,22,25]) colBanks map31 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map32 : List Nat := [873,871,877,875,881,879,895,897,907,909,919,921,883,885,911,913,923,925,887,889,899,901,927,929,891,893,903,905,915,917]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK32 : zipOK (mappedOK [11,12,17,22]) colBanks map32 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map33 : List Nat := [933,931,937,935,941,939,955,957,967,969,979,981,943,945,971,973,983,985,947,949,959,961,987,989,951,953,963,965,975,977]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK33 : zipOK (mappedOK [11,12,18,21]) colBanks map33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map34 : List Nat := [993,991,997,995,1001,999,1015,1017,1027,1029,1039,1041,1003,1005,1031,1033,1043,1045,1007,1009,1019,1021,1047,1049,1011,1013,1023,1025,1035,1037]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK34 : zipOK (mappedOK [11,12,22,25]) colBanks map34 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def map35 : List Nat := [1050,1051,1052,1053,1054,1055,1056,1058,1060,1062,1064,1066,1057,1059,1068,1070,1072,1074,1061,1063,1069,1071,1076,1078,1065,1067,1073,1075,1077,1079]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK35 : zipOK (mappedOK [11,13,22,24]) colBanks map35 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def allMaps := [map0,map1,map2,map3,map4,map5,map6,map7,map8,map9,map10,map11,map12,map13,map14,map15,map16,map17,map18,map19,map20,map21,map22,map23,map24,map25,map26,map27,map28,map29,map30,map31,map32,map33,map34,map35]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem mapsOK : zipOK (fun r v => zipOK (mappedOK r) colBanks v) rowBanks allMaps = true := by
  simp only [rowBanks,allMaps,zipOK,mapsOK0,mapsOK1,mapsOK2,mapsOK3,mapsOK4,mapsOK5,mapsOK6,mapsOK7,mapsOK8,mapsOK9,mapsOK10,mapsOK11,mapsOK12,mapsOK13,mapsOK14,mapsOK15,mapsOK16,mapsOK17,mapsOK18,mapsOK19,mapsOK20,mapsOK21,mapsOK22,mapsOK23,mapsOK24,mapsOK25,mapsOK26,mapsOK27,mapsOK28,mapsOK29,mapsOK30,mapsOK31,mapsOK32,mapsOK33,mapsOK34,mapsOK35,Bool.true_and]
theorem slackEight (r : List M) (hr : r ∈ rowBanks) (c : List M) (hc : c ∈ colBanks)
    (P : Finset Tab) (rt : Route (decode 29993153) 8 P) (cov : covers P r.toFinset c.toFinset) : False := by
  obtain ⟨v,_,hv⟩ := zip_sound mapsOK r hr
  obtain ⟨code,_,ok⟩ := zip_sound hv c hc
  exact deny_relabel pointMove labelMove inv labelInv rep rw cw sampleCells sampleLen fitR fitC fitT
    (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) approved rt cov
    (Fin.ofNat 2 code) (Fin.ofNat 540 (code/2)) ok

end SlackWork

private theorem slackEight : ∀ r ∈ rowBanks, ∀ c ∈ colBanks, deniesQuartets 29993153 r c := by
  intro r hr c hc P rt cov _
  exact SlackWork.slackEight r hr c hc P rt cov

end PEqualNP.Outside.L_meta_69754_aux

open PEqualNP.Outside.L_meta_69754_aux

namespace PEqualNP.Outside.L_meta_69754_aux
private theorem transportBase :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29993153 (5 * p.1.val + p.2.val) = true} ∈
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

private def rowMove (i : Fin 5) : Fin 5 := (#[4,2,3,0,1] : Array (Fin 5))[i.val]!

private def colMove (i : Fin 5) : Fin 5 := (#[2,3,1,0,4] : Array (Fin 5))[i.val]!

private theorem tableBits : ∀ p : Cell, (!(table 29054339 (moveBoard false rowMove colMove p))) = table 29993153 p := by decide +kernel
private theorem tablePull : pullTable true (moveBoard false rowMove colMove) (decode 29054339) = decode 29993153 := by
  ext p
  have e := tableBits p
  change ¬ ((table 29054339 (moveBoard false rowMove colMove p)) = true) ↔ table 29993153 p = true
  cases h : table 29054339 (moveBoard false rowMove colMove p) <;> simp_all
end PEqualNP.Outside.L_meta_69754_aux
open PEqualNP.Outside.L_meta_69754_aux
theorem PEqualNP.Outside.L_meta_69754 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29054339 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,result⟩
  apply transportBase
  refine ⟨gs.map (pullGate true (moveBoard false rowMove colMove)),by simpa using len,?_⟩
  change decode 29993153 ∈ (gs.map _).foldl step free
  rw [← tablePull]
  exact pulls_fold true (moveBoard false rowMove colMove) gs free free
    (keeps_free true false rowMove colMove) (decode 29054339) result
