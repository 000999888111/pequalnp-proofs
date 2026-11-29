import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61483_aux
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
[[2,12,20,25],
[2,12,22,25],
[2,14,20,25],
[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,14,20,25],
[3,14,21,24],
[4,10,18,25],
[4,10,22,25],
[4,14,18,25],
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
[6,10,17,28],
[6,10,20,25],
[6,11,17,28],
[6,11,21,24],
[6,12,17,26],
[6,12,18,25],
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
[10,12,17,22],
[10,12,22,25],
[10,13,17,22],
[10,13,19,20],
[10,13,22,25],
[11,12,17,22],
[11,12,18,21],
[11,12,22,25],
[11,13,22,24],
[14,18,20,25],
[14,18,21,25],
[14,19,20,25],
[14,19,21,24],
[14,22,27,29]]

private def cols : List (List M) :=
[[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,13,22,26],
[3,14,20,25],
[3,14,21,24],
[3,14,21,25],
[4,9,10,19],
[4,9,14,19],
[4,10,13,19],
[5,6,8,19],
[5,8,14,19],
[5,9,14,18],
[5,9,14,19],
[5,10,12,19],
[5,10,19,28],
[5,10,22,25],
[5,11,12,18],
[5,11,18,28],
[5,11,22,24],
[5,14,18,25],
[5,14,19,24],
[5,14,19,25],
[6,8,13,19],
[6,9,12,19],
[6,9,19,28],
[6,9,21,26],
[6,10,13,17],
[6,10,13,19],
[6,11,12,17],
[6,11,17,28],
[6,11,21,24],
[6,13,17,26],
[6,13,19,24],
[6,13,19,26],
[7,9,12,18],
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
[10,13,19,22],
[11,12,17,22],
[11,12,18,21],
[13,14,23,27]]

private def grid : List (List Nat) :=
[[47420350,47420350,47404725,47404725,47404725,38426305,38426305,38426305,122563900,122563900,172563900,72485775,72485775,72470150,185075876,72329525,72329525,72485775,72313900,72313900,72470150,72485775,72485775,72485775,172485775,122329525,122329525,122563900,172563900,172563900,222313900,222313900,272470150,172563900,172485775,172563900,122298275,122298275,122532650,222298275,222298275,322532650,222298275,322298275,122563900,122563900,122563900,172563900,172563900,172563900,222313900,272313900,172563900],
[47342100,47342100,47404725,47404725,47404725,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,185075876,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[47338975,47338975,47404725,47404725,47404725,47338975,47338975,47338975,122573275,122573275,172573275,72495150,72495150,72479525,185075876,72338900,72338900,72495150,72323275,72323275,72479525,72495150,72495150,72495150,172495150,122338900,122338900,122573275,172573275,172573275,222323275,222323275,272479525,172573275,172495150,172573275,122307650,122307650,122542025,222307650,222307650,322542025,222307650,322307650,122573275,122573275,122573275,172573275,172573275,172573275,222323275,272323275,172573275],
[38817325,38739200,38801700,38723575,38723575,38817325,38817325,38817325,239036075,239036075,239036075,239020450,63895450,63879825,246076076,63895450,63895450,63739200,63879825,63879825,63723575,63895450,63895450,63895450,239036075,239036075,239036075,264036075,214036075,239036075,214036075,214036075,264036075,214036075,239036075,239036075,88879825,88879825,88801700,88895450,88895450,88817325,88895450,88895450,263879825,238801700,113973675,213723575,238801700,238723575,213723575,263879825,289036075],
[47341476,47341476,47419726,47419726,47419726,47325851,47325851,47325851,135075876,185075876,135075876,84997751,184997751,185075876,185075876,134919626,135075851,135075851,234904001,147575851,147575851,185075851,185075851,185075851,84997751,84919626,84997726,84997726,84982126,171121982,147310226,84982101,84982101,84997751,84997751,84997751,234888376,97497726,97497726,97325851,97482101,97482101,97341476,97341476,184997726,184997726,184997726,135075876,135075876,135075876,147341476,147341476,185075876],
[38817325,38739200,38801700,38723575,38723575,38817325,38817325,38817325,239036075,239036075,239036075,239020450,63895450,63879825,242948051,63895450,63895450,63739200,63879825,63879825,63723575,63895450,63895450,63895450,239036075,239036075,239036075,264036075,214036075,239036075,214036075,214036075,264036075,214036075,239036075,239036075,88879825,88879825,88801700,88895450,88895450,88817325,88895450,88895450,263879825,238801700,113973675,213723575,238801700,238723575,213723575,263879825,289036075],
[38739300,38817425,38723675,38801800,38723675,38817425,38817425,38817425,239036175,113973675,239036175,239020550,239020550,113942425,242948051,239020550,239020550,314020550,138942425,138942425,138786175,313942425,238786175,242713676,239036175,113973675,113973675,113739300,214036175,239036175,138973675,138973675,138817425,213723675,238801800,238723675,113942425,113942425,113708050,214020550,214020550,314020550,213708050,313942425,113973675,113973675,113973675,214036175,239036175,239036175,138973675,138973675,339020550],
[47338351,47338351,47419726,47419726,47419726,47322726,47322726,47322726,135075876,185075876,135075876,84997751,184997751,185075876,185075876,134919626,135072726,135072726,234904001,147572726,147572726,185072726,185072726,185072726,84997751,84919626,84994601,84994601,84982126,167993857,147307101,84978976,84978976,84997751,84997751,84997751,234888376,97494601,97494601,97322726,97478976,97478976,97338351,97338351,184994601,184994601,184994601,135075876,135075876,135075876,147338351,147338351,185075876],
[38817325,38739200,38801700,38723575,38723575,38817325,38817325,38817325,239036075,239036075,239036075,239020450,63895450,63879825,246076076,63895450,63895450,63739200,63879825,63879825,63723575,63895450,63895450,63895450,239036075,239036075,239036075,264036075,214036075,239036075,214036075,214036075,264036075,214036075,239036075,239036075,88879825,88879825,88801700,88895450,88895450,88817325,88895450,88895450,263879825,238801700,245841701,213723575,238801700,238723575,213723575,263879825,289036075],
[47342100,47342100,39131936,39210061,39131936,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,185063376,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[47342100,47342100,47404725,47404725,47404725,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,185075876,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[47342100,47342100,47401600,47401600,47401600,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,185072751,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[45076600,45076600,45060975,45060975,45060975,45076700,45076700,45076700,245295450,245295450,245295450,245279825,70154825,70139200,239819826,70154825,70154725,70154725,145045350,70139100,70139100,70154825,70154825,70154825,245295450,245295450,120232850,120232850,220295450,245295450,220295450,145232850,145232850,170232850,170232850,170232850,95060975,95139100,95139100,95154825,95154725,95154725,95076600,95076600,270139200,245061075,239585451,170154725,170154725,170154725,145076600,145076600,295295450],
[47342100,47342100,47404725,47404725,47404725,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,183684487,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[41948475,41948475,41932850,41932850,41932850,41948675,41948675,41948675,242167425,117104925,242167425,242151800,242151800,117073675,239819826,242151800,67026600,67026600,141917225,67010975,67010975,317073675,241917425,239819826,242167425,117104925,117104725,117104725,217167425,242167425,142104925,142104725,142104725,167104725,167104725,167104725,91932850,92010975,92010975,217151800,92026600,92026600,91948475,91948475,117104925,117104925,117104925,167026600,167026600,167026600,141948475,141948475,342151800],
[41870550,41948675,41854925,41933050,41854925,41948675,41948675,41948675,242167425,117104925,242167425,242151800,242151800,117073675,239819926,242151800,242151800,317151800,142073675,142073675,141917425,317073675,241917425,239585551,242167425,117104925,117104925,116870550,217167425,242167425,142104925,142104925,141948675,216854925,241933050,241854925,117073675,117073675,116839300,217151800,217151800,317151800,216839300,317073675,117104925,117104925,117104925,217167425,242167425,242167425,142104925,142104925,342151800],
[47342100,47342100,47401600,47401600,47401600,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,180556362,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[45076700,44998575,45061075,44982950,44982950,45076700,45076700,45076700,245295450,245295450,245295450,245279825,70154825,70139200,239819826,70154825,70154825,69998575,70139200,70139200,69982950,70154825,70154825,70154825,245295450,245295450,245295450,270295450,220295450,245295450,220295450,220295450,270295450,220295450,245295450,245295450,95139200,95139200,95061075,95154825,95154825,95076700,95154825,95154825,270139200,245061075,239585451,219982950,245061075,244982950,219982950,270139200,295295450],
[41167225,41167225,41151600,41151600,41151600,41167425,41167425,41167425,116313900,116313900,166313900,66235775,66235775,66220150,178822751,66079525,66079525,66235775,66063900,66063900,66220150,66235775,66235775,66235775,166235775,116079525,116079525,116313900,166313900,166313900,216063900,216063900,266220150,166313900,166235775,166313900,116048275,116048275,116282650,216048275,216048275,316282650,216048275,316048275,116313900,116313900,116313900,166313900,166313900,166313900,216063900,266063900,166313900],
[41166601,41166601,41166601,41166601,41166601,41151176,41151176,41151176,128822751,178822751,128822751,78744626,178744626,178822751,178822751,128666501,128666501,128822751,228650876,228650876,278729001,178822751,178744626,178822751,78744626,78666501,78666501,78744626,78729001,77509212,78650876,78650876,78729001,78744626,78744626,78744626,228635251,228635251,328791501,128635251,128635251,128791501,328635251,228635251,178822751,178822751,178822751,128822751,128822751,128822751,278650876,228650876,178822751],
[41088975,41088975,41073675,41151800,41073675,41088975,41088975,41088975,116323275,116323275,166323275,66245150,66245150,66229525,178813376,66088900,66088900,66245150,66073275,66073275,66229525,66245150,66245150,66245150,166245150,116088900,116088900,116323275,166323275,166323275,216073275,216073275,266229525,166323275,166245150,166323275,116057650,116057650,116292025,216057650,216057650,316292025,216057650,316057650,116323275,116323275,116323275,166323275,166323275,166323275,216073275,266073275,166323275],
[41088975,41088975,41073675,41151800,41073675,41088975,41088975,41088975,116323275,116323275,166323275,66245150,66245150,66229525,65021707,66088900,66088900,66245150,66073275,66073275,66229525,66245150,66245150,66245150,166245150,116088900,116088900,116323275,166323275,166323275,216073275,216073275,266229525,166323275,166245150,166323275,116057650,116057650,116292025,216057650,216057650,316292025,216057650,316057650,116323275,116323275,116323275,166323275,166323275,166323275,216073275,266073275,166323275],
[44295350,44295350,44279725,44279725,44279725,44295450,44295450,44295450,119438900,119438900,169438900,69360775,69360775,69345150,181950876,69204525,69204525,69360775,69188900,69188900,69345150,69360775,69360775,69360775,169360775,119204525,119204525,119438900,169438900,169438900,219188900,219188900,269345150,169438900,169360775,169438900,119173275,119173275,119407650,219173275,219173275,319407650,219173275,319173275,119438900,119438900,119438900,169438900,169438900,169438900,219188900,269188900,169438900],
[47338975,47338975,47404725,47404725,47404725,47338975,47338975,47338975,122573275,122573275,172573275,72495150,72495150,72479525,185075876,72338900,72338900,72495150,72323275,72323275,72479525,72495150,72495150,72495150,172495150,122338900,122338900,122573275,172573275,172573275,222323275,222323275,272479525,172573275,172495150,172573275,122307650,122307650,122542025,222307650,222307650,322542025,222307650,322307650,122573275,122573275,122573275,172573275,172573275,172573275,222323275,272323275,172573275],
[44294726,44294726,44294726,44294726,44294726,44279201,44279201,44279201,131950876,181950876,131950876,81872751,181872751,181950876,181950876,131794626,131794626,131950876,231779001,231779001,281857126,181950876,181872751,181950876,81872751,81794626,81794626,81872751,81857126,77509212,81779001,81779001,81857126,81872751,81872751,81872751,231763376,231763376,331919626,131763376,131763376,131919626,331763376,231763376,181950876,181950876,181950876,131950876,131950876,131950876,281779001,231779001,181950876],
[41870550,41948675,41854925,41933050,41854925,41948675,41948675,41948675,242167425,117104925,242167425,242151800,242151800,117073675,246076076,242151800,242151800,317151800,142073675,142073675,141917425,317073675,241917425,246076076,242167425,117104925,117104925,116870550,217167425,242167425,142104925,142104925,141948675,216854925,241933050,241854925,117073675,117073675,116839300,217151800,217151800,317151800,216839300,317073675,117104925,117104925,117104925,217167425,242167425,242167425,142104925,142104925,342151800],
[44217100,44217100,44279825,44201700,44201700,44217100,44217100,44217100,119451400,119451400,169451400,69373275,69373275,69357650,181938376,69217025,69217025,69373275,69201400,69201400,69357650,69373275,69373275,69373275,169373275,119217025,119217025,119451400,169451400,169451400,219201400,219201400,269357650,169451400,169373275,169451400,119185775,119185775,119420150,219185775,219185775,319420150,219185775,319185775,119451400,119451400,119451400,169451400,169451400,169451400,219201400,269201400,169451400],
[47342100,47342100,47401600,47401600,47401600,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,185072751,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[44217100,44217100,44279825,44201700,44201700,44217100,44217100,44217100,119451400,119451400,169451400,69373275,69373275,69357650,65024832,69217025,69217025,69373275,69201400,69201400,69357650,69373275,69373275,69373275,169373275,119217025,119217025,119451400,169451400,169451400,219201400,219201400,269357650,169451400,169373275,169451400,119185775,119185775,119420150,219185775,219185775,319420150,219185775,319185775,119451400,119451400,119451400,169451400,169451400,169451400,219201400,269201400,169451400],
[45076700,44998575,45061075,44982950,44982950,45076700,45076700,45076700,245295450,245295450,245295450,245279825,70154825,70139200,242948051,70154825,70154825,69998575,70139200,70139200,69982950,70154825,70154825,70154825,245295450,245295450,245295450,270295450,220295450,245295450,220295450,220295450,270295450,220295450,245295450,245295450,95139200,95139200,95061075,95154825,95154825,95076700,95154825,95154825,270139200,245061075,242948051,219982950,245061075,244982950,219982950,270139200,295295450],
[41167225,41167225,41151600,41151600,41151600,41167425,41167425,41167425,116313900,116313900,166313900,66235775,66235775,66220150,178822751,66079525,66079525,66235775,66063900,66063900,66220150,66235775,66235775,66235775,166235775,116079525,116079525,116313900,166313900,166313900,216063900,216063900,266220150,166313900,166235775,166313900,116048275,116048275,116282650,216048275,216048275,316282650,216048275,316048275,116313900,116313900,116313900,166313900,166313900,166313900,216063900,266063900,166313900],
[41088975,41088975,41073675,41151800,41073675,41088975,41088975,41088975,116323275,116323275,166323275,66245150,66245150,66229525,178813376,66088900,66088900,66245150,66073275,66073275,66229525,66245150,66245150,66245150,166245150,116088900,116088900,116323275,166323275,166323275,216073275,216073275,266229525,166323275,166245150,166323275,116057650,116057650,116292025,216057650,216057650,316292025,216057650,316057650,116323275,116323275,116323275,166323275,166323275,166323275,216073275,266073275,166323275],
[44295350,44295350,44279725,44279725,44279725,44295450,44295450,44295450,119438900,119438900,169438900,69360775,69360775,69345150,181950876,69204525,69204525,69360775,69188900,69188900,69345150,69360775,69360775,69360775,169360775,119204525,119204525,119438900,169438900,169438900,219188900,219188900,269345150,169438900,169360775,169438900,119173275,119173275,119407650,219173275,219173275,319407650,219173275,319173275,119438900,119438900,119438900,169438900,169438900,169438900,219188900,269188900,169438900],
[47338975,47338975,47404725,47404725,47404725,47338975,47338975,47338975,122573275,122573275,172573275,72495150,72495150,72479525,185075876,72338900,72338900,72495150,72323275,72323275,72479525,72495150,72495150,72495150,172495150,122338900,122338900,122573275,172573275,172573275,222323275,222323275,272479525,172573275,172495150,172573275,122307650,122307650,122542025,222307650,222307650,322542025,222307650,322307650,122573275,122573275,122573275,172573275,172573275,172573275,222323275,272323275,172573275],
[44217100,44217100,44279825,44201700,44201700,44217100,44217100,44217100,119451400,119451400,169451400,69373275,69373275,69357650,181938376,69217025,69217025,69373275,69201400,69201400,69357650,69373275,69373275,69373275,169373275,119217025,119217025,119451400,169451400,169451400,219201400,219201400,269357650,169451400,169373275,169451400,119185775,119185775,119420150,219185775,219185775,319420150,219185775,319185775,119451400,119451400,119451400,169451400,169451400,169451400,219201400,269201400,169451400],
[47342100,47342100,47401600,47401600,47401600,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,185072751,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[41088975,41088975,41151600,41151600,41151600,41088975,41088975,41088975,116323275,116323275,166323275,66245150,66245150,66229525,178822751,66088900,66088900,66245150,66073275,66073275,66229525,66245150,66245150,66245150,166245150,116088900,116088900,116323275,166323275,166323275,216073275,216073275,266229525,166323275,166245150,166323275,116057650,116057650,116292025,216057650,216057650,316292025,216057650,316057650,116323275,116323275,116323275,166323275,166323275,166323275,216073275,266073275,166323275],
[41088975,41088975,41151600,41151600,41151600,41088975,41088975,41088975,116323275,116323275,166323275,66245150,66245150,66229525,180558862,66088900,66088900,66245150,66073275,66073275,66229525,66245150,66245150,66245150,166245150,116088900,116088900,116323275,166323275,166323275,216073275,216073275,266229525,166323275,166245150,166323275,116057650,116057650,116292025,216057650,216057650,316292025,216057650,316057650,116323275,116323275,116323275,166323275,166323275,166323275,216073275,266073275,166323275],
[41088351,41088351,41166601,41166601,41166601,41072726,41072726,41072726,128822751,178822751,128822751,78744626,178744626,178822751,178822751,128666501,128822726,128822726,228650876,141322726,141322726,178822726,178822726,178822726,78744626,78666501,78744601,78744601,78729001,167996357,141057101,78728976,78728976,78744626,78744626,78744626,228635251,91244601,91244601,91072726,91228976,91228976,91088351,91088351,178744601,178744601,178744601,128822751,128822751,128822751,141088351,141088351,178822751],
[44217100,44217100,44279725,44279725,44279725,44217100,44217100,44217100,119451400,119451400,169451400,69373275,69373275,69357650,181950876,69217025,69217025,69373275,69201400,69201400,69357650,69373275,69373275,69373275,169373275,119217025,119217025,119451400,169451400,169451400,219201400,219201400,269357650,169451400,169373275,169451400,119185775,119185775,119420150,219185775,219185775,319420150,219185775,319185775,119451400,119451400,119451400,169451400,169451400,169451400,219201400,269201400,169451400],
[47342100,47342100,47404725,47404725,47404725,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,185075876,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[44217100,44217100,44279725,44279725,44279725,44217100,44217100,44217100,119451400,119451400,169451400,69373275,69373275,69357650,183684487,69217025,69217025,69373275,69201400,69201400,69357650,69373275,69373275,69373275,169373275,119217025,119217025,119451400,169451400,169451400,219201400,219201400,269357650,169451400,169373275,169451400,119185775,119185775,119420150,219185775,219185775,319420150,219185775,319185775,119451400,119451400,119451400,169451400,169451400,169451400,219201400,269201400,169451400],
[45076600,45076600,45060975,45060975,45060975,45067325,45067325,45067325,245286075,245286075,245286075,245270450,70145450,70129825,242944926,70145450,70154725,70154725,145045350,70139100,70139100,70145450,70145450,70145450,245286075,245286075,120232850,120232850,220286075,245286075,220286075,145232850,145232850,170232850,170232850,170232850,95060975,95139100,95139100,95145450,95154725,95154725,95076600,95076600,270129825,245051700,180307101,170154725,170154725,170154725,145076600,145076600,295286075],
[47342100,47342100,47404725,47404725,47404725,47342100,47342100,47342100,122576400,122576400,172576400,72498275,72498275,72482650,183684487,72342025,72342025,72498275,72326400,72326400,72482650,72498275,72498275,72498275,172498275,122342025,122342025,122576400,172576400,172576400,222326400,222326400,272482650,172576400,172498275,172576400,122310775,122310775,122545150,222310775,222310775,322545150,222310775,322310775,122576400,122576400,122576400,172576400,172576400,172576400,222326400,272326400,172576400],
[44216476,44216476,44294726,44294726,44294726,44200851,44200851,44200851,131950876,181950876,131950876,81872751,181872751,181950876,181950876,131794626,131950851,131950851,231779001,144450851,144450851,181950851,181950851,181950851,81872751,81794626,81872726,81872726,81857126,171121982,144185226,81857101,81857101,81872751,81872751,81872751,231763376,94372726,94372726,94200851,94357101,94357101,94216476,94216476,181872726,181872726,181872726,131950876,131950876,131950876,144216476,144216476,181950876],
[41948475,41948475,41932850,41932850,41932850,41942425,41942425,41942425,242161175,117098675,242161175,242145550,242145550,117067425,246069826,242145550,67026600,67026600,141917225,67010975,67010975,317067425,241911175,183513351,242161175,117098675,117104725,117104725,217161175,242161175,142098675,142104725,142104725,167104725,167104725,167104725,91932850,92010975,92010975,217145550,92026600,92026600,91948475,91948475,117098675,117098675,117098675,167026600,167026600,167026600,141948475,141948475,342145550],
[47341476,47341476,47419726,47419726,47419726,47325851,47325851,47325851,135075876,185075876,135075876,84997751,184997751,185075876,185075876,134919626,135075851,135075851,234904001,147575851,147575851,185075851,185075851,185075851,84997751,84919626,84997726,84997726,84982126,171121982,147310226,84982101,84982101,84997751,84997751,84997751,234888376,97497726,97497726,97325851,97482101,97482101,97341476,97341476,184997726,184997726,184997726,135075876,135075876,135075876,147341476,147341476,185075876],
[41864300,41942425,41848675,41926800,41848675,41942425,41942425,41942425,242161175,117098675,242161175,242145550,242145550,117067425,242944926,242145550,242145550,317145550,142067425,142067425,141911175,317067425,241911175,242710551,242161175,117098675,117098675,116864300,217161175,242161175,142098675,142098675,141942425,216848675,241926800,241848675,117067425,117067425,116833050,217145550,217145550,317145550,216833050,317067425,117098675,117098675,117098675,217161175,242161175,242161175,142098675,142098675,342145550],
[47338975,47338975,47401600,47401600,47401600,47338975,47338975,47338975,122573275,122573275,172573275,72495150,72495150,72479525,185072751,72338900,72338900,72495150,72323275,72323275,72479525,72495150,72495150,72495150,172495150,122338900,122338900,122573275,172573275,172573275,222323275,222323275,272479525,172573275,172495150,172573275,122307650,122307650,122542025,222307650,222307650,322542025,222307650,322307650,122573275,122573275,122573275,172573275,172573275,172573275,222323275,272323275,172573275],
[47338975,47338975,47401600,47401600,47401600,47338975,47338975,47338975,122573275,122573275,172573275,72495150,72495150,72479525,180558862,72338900,72338900,72495150,72323275,72323275,72479525,72495150,72495150,72495150,172495150,122338900,122338900,122573275,172573275,172573275,222323275,222323275,272479525,172573275,172495150,172573275,122307650,122307650,122542025,222307650,222307650,322542025,222307650,322307650,122573275,122573275,122573275,172573275,172573275,172573275,222323275,272323275,172573275],
[47338351,47338351,47416601,47416601,47416601,47322726,47322726,47322726,135072751,185072751,135072751,84994626,184994626,185072751,185072751,134916501,135072726,135072726,234900876,147572726,147572726,185072726,185072726,185072726,84994626,84916501,84994601,84994601,84979001,167996357,147307101,84978976,84978976,84994626,84994626,84994626,234885251,97494601,97494601,97322726,97478976,97478976,97338351,97338351,184994601,184994601,184994601,135072751,135072751,135072751,147338351,147338351,185072751],
[45067325,44989200,45051700,44973575,44973575,45067325,45067325,45067325,245286075,245286075,245286075,245270450,70145450,70129825,246069826,70145450,70145450,69989200,70129825,70129825,69973575,70145450,70145450,70145450,245286075,245286075,245286075,270286075,220286075,245286075,220286075,220286075,270286075,220286075,245286075,245286075,95129825,95129825,95051700,95145450,95145450,95067325,95145450,95145450,270129825,245051700,245835451,219973575,245051700,244973575,219973575,270129825,295286075],
[48201600,48201600,48185975,48185975,48185975,48888351,48888351,48888351,121123858,121123858,171123858,67996357,67996357,180558862,180558862,68027617,73279725,73279725,148170350,73264100,73264100,186638351,186638351,186638351,167996357,80605742,123357850,123357850,167996357,167996357,148872726,148357850,148357850,173357850,173357850,173357850,98185975,98264100,98264100,98888351,98279725,98279725,98201600,98201600,186560226,186560226,186560226,173279725,173279725,173279725,148201600,148201600,167996357]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fr : allFour rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fc : allFour cols = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sr : scan (clauses 29079971 false) rows 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sc : scan (clauses 29079971 true) cols 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem ok : gridOK 29079971 rows cols grid = true := by decide +kernel

end PEqualNP.Outside.L_meta_61483_aux

open PEqualNP.Outside.L_meta_61483_aux

theorem PEqualNP.Outside.L_meta_61483 :
¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29079971 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  intro ⟨gs,len,h⟩
  exact exclude 29079971 rows cols grid sr sc fr fc ok gs len h
