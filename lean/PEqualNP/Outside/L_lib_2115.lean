import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2115_aux

open Relation
open scoped BigOperators Classical
noncomputable section

variable {V B : Type*} [DecidableEq B]
variable {J : V → V → Prop} {T : V → B → Bool → V → Prop}

private def step (J : V → V → Prop) (T : V → B → Bool → V → Prop) (u v : V) :=
  J u v ∨ ∃ c b, T u c b v
private def reach (J : V → V → Prop) (T : V → B → Bool → V → Prop) :=
  ReflTransGen (step J T)
private def past (J : V → V → Prop) (T : V → B → Bool → V → Prop) (v : V) (c : B) (b : Bool) :=
  ∃ u w, T u c b w ∧ reach J T w v
private def future (J : V → V → Prop) (T : V → B → Bool → V → Prop) (v : V) (c : B) :=
  ∃ u w b, reach J T v u ∧ T u c b w
private def compatible (A : B → Bool) (X N : Finset B) :=
  (∀ c ∈ X, A c = true) ∧ (∀ c ∈ N, A c = false)
private def on (X : Finset B) (c : B) : Bool := decide (c ∈ X)
private def tested (J : V → V → Prop) (T : V → B → Bool → V → Prop) (A : B → Bool) (u v : V) :=
  J u v ∨ ∃ c, T u c (A c) v

private inductive Trace (J : V → V → Prop) (T : V → B → Bool → V → Prop) :
    V → V → Finset B → Finset B → Prop
  | nil (u) : Trace J T u u ∅ ∅
  | jump {u v w X N} : Trace J T u v X N → J v w → Trace J T u w X N
  | yes {u v w X N c} : Trace J T u v X N → T v c true w → Trace J T u w (insert c X) N
  | no {u v w X N c} : Trace J T u v X N → T v c false w → Trace J T u w X (insert c N)

private theorem Trace.rel {u v X N} (h : Trace J T u v X N) : reach J T u v := by
  induction h with
  | nil => exact .refl
  | jump _ e ih => exact ih.tail (.inl e)
  | yes _ e ih => exact ih.tail (.inr ⟨_, true, e⟩)
  | no _ e ih => exact ih.tail (.inr ⟨_, false, e⟩)

private theorem Trace.replay {u v X N} (h : Trace J T u v X N) (A : B → Bool)
    (hc : compatible A X N) : ReflTransGen (tested J T A) u v := by
  induction h with
  | nil => exact .refl
  | jump _ e ih => exact (ih hc).tail (.inl e)
  | @yes v w X N c tr e ih =>
    refine (ih ⟨fun d hd => hc.1 d (Finset.mem_insert_of_mem hd), hc.2⟩).tail (.inr ⟨c, ?_⟩)
    rw [hc.1 c (Finset.mem_insert_self _ _)]
    exact e
  | @no v w X N c tr e ih =>
    refine (ih ⟨hc.1, fun d hd => hc.2 d (Finset.mem_insert_of_mem hd)⟩).tail (.inr ⟨c, ?_⟩)
    rw [hc.2 c (Finset.mem_insert_self _ _)]
    exact e

private theorem Trace.ofRel {u v} (A : B → Bool) (h : ReflTransGen (tested J T A) u v) :
    ∃ X N, Trace J T u v X N ∧ compatible A X N := by
  induction h with
  | refl => exact ⟨∅, ∅, .nil _, by simp [compatible]⟩
  | tail _ edge ih =>
    obtain ⟨X, N, tr, hx, hn⟩ := ih
    rcases edge with j | ⟨c, e⟩
    · exact ⟨X, N, tr.jump j, hx, hn⟩
    · cases hc : A c with
      | false =>
        refine ⟨X, insert c N, tr.no (hc ▸ e), hx, ?_⟩
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hc
        · exact hn d hd
      | true =>
        refine ⟨insert c X, N, tr.yes (hc ▸ e), ?_, hn⟩
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hc
        · exact hx d hd

private theorem Trace.pastYes {u v X N} (h : Trace J T u v X N) (c : B) :
    c ∈ X → past J T v c true := by
  induction h with
  | nil => simp
  | jump _ e ih => rintro hc; obtain ⟨a,b,r,hb⟩ := ih hc; exact ⟨a,b,r,hb.tail (.inl e)⟩
  | yes _ e ih =>
    intro hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨_,_,e,.refl⟩
    · obtain ⟨a,b,r,hb⟩ := ih hc
      exact ⟨a,b,r,hb.tail (.inr ⟨_,true,e⟩)⟩
  | no _ e ih =>
    rintro hc; obtain ⟨a,b,r,hb⟩ := ih hc; exact ⟨a,b,r,hb.tail (.inr ⟨_,false,e⟩)⟩

private theorem Trace.pastNo {u v X N} (h : Trace J T u v X N) (c : B) :
    c ∈ N → past J T v c false := by
  induction h with
  | nil => simp
  | jump _ e ih => rintro hc; obtain ⟨a,b,r,hb⟩ := ih hc; exact ⟨a,b,r,hb.tail (.inl e)⟩
  | yes _ e ih =>
    rintro hc; obtain ⟨a,b,r,hb⟩ := ih hc; exact ⟨a,b,r,hb.tail (.inr ⟨_,true,e⟩)⟩
  | no _ e ih =>
    intro hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨_,_,e,.refl⟩
    · obtain ⟨a,b,r,hb⟩ := ih hc
      exact ⟨a,b,r,hb.tail (.inr ⟨_,false,e⟩)⟩

private theorem Trace.futureYes {u v X N} (h : Trace J T u v X N) (c : B) :
    c ∈ X → future J T u c := by
  induction h with
  | nil => simp
  | jump _ _ ih => exact ih
  | yes tr e ih =>
    intro hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨_,_,true,tr.rel,e⟩
    · exact ih hc
  | no _ _ ih => exact ih

private theorem Trace.futureNo {u v X N} (h : Trace J T u v X N) (c : B) :
    c ∈ N → future J T u c := by
  induction h with
  | nil => simp
  | jump _ _ ih => exact ih
  | yes _ _ ih => exact ih
  | no tr e ih =>
    intro hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨_,_,false,tr.rel,e⟩
    · exact ih hc

private structure Cut (J : V → V → Prop) (T : V → B → Bool → V → Prop)
    (u w : V) (F M : Finset B) (j : ℕ) where
  v : V
  X : Finset B
  N : Finset B
  Y : Finset B
  K : Finset B
  pre : Trace J T u v X N
  post : Trace J T v w Y K
  join : X ∪ Y = F
  neg : N ∪ K = M
  size : X.card = j

private def Marked (d : Cut J T u w F M j) (a : B × V) :=
  T d.v a.1 true a.2 ∧ a.1 ∈ d.Y ∧ a.1 ∉ d.X

private theorem Trace.cutBefore {u w X N} (h : Trace J T u w X N) :
    ∀ j < X.card, ∃ (d : Cut J T u w X N j) (a : B × V), Marked d a := by
  induction h with
  | nil => simp
  | jump _ e ih =>
    intro j hj
    obtain ⟨d,a,ha⟩ := ih j hj
    exact ⟨⟨d.v,d.X,d.N,d.Y,d.K,d.pre,d.post.jump e,d.join,d.neg,d.size⟩,a,ha⟩
  | @yes v w X N c tr e ih =>
    intro j hj
    by_cases hh : j < X.card
    · obtain ⟨d,a,ha,hY,hX⟩ := ih j hh
      refine ⟨⟨d.v,d.X,d.N,insert c d.Y,d.K,d.pre,d.post.yes e,?_,d.neg,d.size⟩,a,ha,
        Finset.mem_insert_of_mem hY,hX⟩
      rw [Finset.union_insert,d.join]
    · have hc : c ∉ X := by
        intro hmem
        rw [Finset.insert_eq_of_mem hmem] at hj
        exact hh hj
      have hj' : X.card = j := by rw [Finset.card_insert_of_notMem hc] at hj; omega
      have pt : Trace J T v w ({c} : Finset B) ∅ := by
        simpa using Trace.yes (Trace.nil v) e
      refine ⟨⟨v,X,N,{c},∅,tr,pt,Finset.union_singleton c X,by simp,hj'⟩,(c,w),
        e,by simp,hc⟩
  | @no v w X N c tr e ih =>
    intro j hj
    obtain ⟨d,a,ha⟩ := ih j hj
    refine ⟨⟨d.v,d.X,d.N,d.Y,insert c d.K,d.pre,d.post.no e,d.join,?_,d.size⟩,a,ha⟩
    rw [Finset.union_insert,d.neg]

private theorem Trace.cutAt {u w X N} (h : Trace J T u w X N) (j : ℕ) (hj : j ≤ X.card) :
    Nonempty (Cut J T u w X N j) := by
  rcases Nat.lt_or_eq_of_le hj with hlt | heq
  · obtain ⟨d,_,_⟩ := h.cutBefore j hlt
    exact ⟨d⟩
  · exact ⟨⟨w,X,N,∅,∅,h,Trace.nil w,by simp,by simp,heq.symm⟩⟩

private abbrev Cell (n : ℕ) := Fin n × Fin n
private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
private def graph {n : ℕ} (p : Perm n) : Finset (Cell n) :=
  Finset.univ.image fun i => (i,p i)
private theorem memGraph {n : ℕ} (p : Perm n) (c : Cell n) :
    c ∈ graph p ↔ p c.1 = c.2 := by
  constructor
  · rw [graph,Finset.mem_image]
    rintro ⟨i,_,hi⟩
    exact (congrArg p (congrArg Prod.fst hi)).symm.trans (congrArg Prod.snd hi)
  · intro h
    exact Finset.mem_image.mpr ⟨c.1,Finset.mem_univ _,Prod.ext rfl h⟩
private theorem graphCard {n : ℕ} (p : Perm n) : (graph p).card = n := by
  rw [graph,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp
private theorem graphUnique {n : ℕ} {p : Perm n} {c d : Cell n}
    (hc : c ∈ graph p) (hd : d ∈ graph p) (h : c.1 = d.1 ∨ c.2 = d.2) : c = d := by
  have ec := (memGraph p c).mp hc
  have ed := (memGraph p d).mp hd
  rcases h with h | h
  · exact Prod.ext h (ec.symm.trans ((congrArg p h).trans ed))
  · exact Prod.ext (p.injective (ec.trans (h.trans ed.symm))) h

section GraphPaths
variable {n : ℕ} {u w : V} {J : V → V → Prop} {T : V → Cell n → Bool → V → Prop}
private def Correct (J : V → V → Prop) (T : V → Cell n → Bool → V → Prop) (u w : V) :=
  ∀ W : Finset (Cell n), W.card ≤ n →
    (ReflTransGen (tested J T (on W)) u w ↔ ∃ p : Perm n, graph p ⊆ W)

private structure Run (J : V → V → Prop) (T : V → Cell n → Bool → V → Prop) (u w : V)
    (p : Perm n) where
  negs : Finset (Cell n)
  path : Trace J T u w (graph p) negs
  clean : ∀ c ∈ negs, c ∉ graph p

private theorem existsRun (correct : Correct J T u w) (p : Perm n) :
    Nonempty (Run J T u w p) := by
  have ha := (correct (graph p) (by rw [graphCard])).mpr ⟨p,fun _ hc => hc⟩
  obtain ⟨X,N,htr,hx,hn⟩ := Trace.ofRel (on (graph p)) ha
  have hs : X ⊆ graph p := fun c hc => by
    simpa [on] using hx c hc
  have hc : ∀ c ∈ N, c ∉ graph p := fun c hc => by
    simpa [on] using hn c hc
  have hnew := htr.replay (on X) ⟨fun c h => by simp [on,h], fun c h => by
    have hnot : c ∉ X := fun hh => hc c h (hs hh)
    simp [on,hnot]⟩
  obtain ⟨q,hq⟩ := (correct X (by simpa [graphCard] using Finset.card_le_card hs)).mp hnew
  have he : X = graph p := Finset.eq_of_subset_of_card_le hs (by
    rw [graphCard]
    simpa [graphCard] using Finset.card_le_card hq)
  exact ⟨⟨N,he ▸ htr,hc⟩⟩

private abbrev PCut (r : Run J T u w p) (j : ℕ) := Cut J T u w (graph p) r.negs j

private theorem xSub (r : Run J T u w p) (d : PCut r j) : d.X ⊆ graph p := by
  intro c hc
  rw [← d.join]
  exact Finset.mem_union_left _ hc
private theorem ySub (r : Run J T u w p) (d : PCut r j) : d.Y ⊆ graph p := by
  intro c hc
  rw [← d.join]
  exact Finset.mem_union_right _ hc
private theorem nOff (r : Run J T u w p) (d : PCut r j) : ∀ c ∈ d.N, c ∉ graph p := by
  intro c hc
  apply r.clean
  rw [← d.neg]
  exact Finset.mem_union_left _ hc
private theorem kOff (r : Run J T u w p) (d : PCut r j) : ∀ c ∈ d.K, c ∉ graph p := by
  intro c hc
  apply r.clean
  rw [← d.neg]
  exact Finset.mem_union_right _ hc

private def code (r : Run J T u w p) (d : PCut r j) (c : Cell n) : Fin 3 :=
  if c ∈ d.X ∧ future J T d.v c then 1
  else if c ∈ graph p ∧ c ∉ d.X ∧ past J T d.v c false then 2 else 0

private theorem codeOne (r : Run J T u w p) (d : PCut r j) (c : Cell n) :
    code r d c = 1 ↔ c ∈ d.X ∧ future J T d.v c := by
  by_cases h : c ∈ d.X ∧ future J T d.v c
  · simp [code,h]
  · by_cases k : c ∈ graph p ∧ c ∉ d.X ∧ past J T d.v c false <;> simp [code,h,k]
private theorem codeTwo (r : Run J T u w p) (d : PCut r j) (c : Cell n) :
    code r d c = 2 ↔ c ∈ graph p ∧ c ∉ d.X ∧ past J T d.v c false := by
  by_cases h : c ∈ d.X ∧ future J T d.v c
  · simp [code,h]
  · by_cases k : c ∈ graph p ∧ c ∉ d.X ∧ past J T d.v c false <;> simp [code,h,k]

private def Valid (J : V → V → Prop) (T : V → Cell n → Bool → V → Prop)
    (v : V) (z : Cell n → Fin 3) :=
  (∀ c, z c ≠ 0 → future J T v c ∧ ∃ b, past J T v c b) ∧
  (∀ c, z c = 2 → past J T v c false) ∧
  (∀ c d, z c ≠ 0 → z d ≠ 0 → (c.1 = d.1 ∨ c.2 = d.2) → c = d)

private theorem codeValid (r : Run J T u w p) (d : PCut r j) : Valid J T d.v (code r d) := by
  have props : ∀ c, code r d c ≠ 0 → c ∈ graph p ∧ future J T d.v c ∧ ∃ b, past J T d.v c b := by
    intro c hc
    by_cases h : c ∈ d.X ∧ future J T d.v c
    · exact ⟨xSub r d h.1,h.2,true,d.pre.pastYes c h.1⟩
    · by_cases k : c ∈ graph p ∧ c ∉ d.X ∧ past J T d.v c false
      · have hy : c ∈ d.Y := by
          have hi : c ∈ d.X ∪ d.Y := by rw [d.join]; exact k.1
          exact (Finset.mem_union.mp hi).resolve_left k.2.1
        exact ⟨k.1,d.post.futureYes c hy,false,k.2.2⟩
      · exact False.elim (hc (by simp [code,h,k]))
  refine ⟨fun c hc => (props c hc).2, ?_, ?_⟩
  · exact fun c hc => ((codeTwo r d c).mp hc).2.2
  · exact fun c e hc he h => graphUnique (props c hc).1 (props e he).1 h

private theorem splice (correct : Correct J T u w)
    (r : Run J T u w p) (r' : Run J T u w p')
    (d : PCut r j) (d' : PCut r' k) (hv : d.v = d'.v) (hz : code r d = code r' d') (hj : j ≤ k) :
    ∃ q : Perm n, d.X ∪ (graph p' \ d'.X) = graph q := by
  let W := d.X ∪ (graph p' \ d'.X)
  have wb : W.card ≤ n := by
    have hb := Finset.card_union_le d.X (graph p' \ d'.X)
    rw [Finset.card_sdiff_of_subset (xSub r' d'), graphCard, d.size, d'.size] at hb
    have hk : k ≤ n := by simpa [graphCard,d'.size] using Finset.card_le_card (xSub r' d')
    exact hb.trans (by omega)
  have ys : d'.Y ⊆ W := by
    intro c hc
    by_cases hx : c ∈ d'.X
    · have h1 := (codeOne r' d' c).mpr ⟨hx,d'.post.futureYes c hc⟩
      have h2 : code r d c = 1 := congrFun hz c |>.trans h1
      exact Finset.mem_union_left _ ((codeOne r d c).mp h2).1
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ySub r' d' hc,hx⟩)
  have cpre : compatible (on W) d.X d.N := by
    refine ⟨fun c hc => by simp [on,W,hc], ?_⟩
    intro c hc
    apply (show c ∉ W → on W c = false from fun hh => by simp [on,hh])
    intro hm
    rcases Finset.mem_union.mp hm with hx | hr
    · exact nOff r d c hc (xSub r d hx)
    · obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hr
      have h2 : code r' d' c = 2 := (codeTwo r' d' c).mpr ⟨hp,hn,hv ▸ d.pre.pastNo c hc⟩
      have h1 : code r d c = 2 := (congrFun hz c).trans h2
      exact nOff r d c hc ((codeTwo r d c).mp h1).1
  have cpost : compatible (on W) d'.Y d'.K := by
    refine ⟨fun c hc => by simp [on,ys hc], ?_⟩
    intro c hc
    apply (show c ∉ W → on W c = false from fun hh => by simp [on,hh])
    intro hm
    rcases Finset.mem_union.mp hm with hx | hr
    · have h1 := (codeOne r d c).mpr ⟨hx,hv.symm ▸ d'.post.futureNo c hc⟩
      have h2 : code r' d' c = 1 := (congrFun hz c).symm.trans h1
      exact kOff r' d' c hc (xSub r' d' ((codeOne r' d' c).mp h2).1)
    · exact kOff r' d' c hc (Finset.mem_sdiff.mp hr).1
  have hleft := d.pre.replay (on W) cpre
  have hright := d'.post.replay (on W) cpost
  rw [← hv] at hright
  obtain ⟨q,hq⟩ := (correct W wb).mp (hleft.trans hright)
  exact ⟨q,(Finset.eq_of_subset_of_card_le hq (by rw [graphCard]; exact wb)).symm⟩

private def rows (X : Finset (Cell n)) : Finset (Fin n) := X.image Prod.fst
private def cols (X : Finset (Cell n)) : Finset (Fin n) := X.image Prod.snd
private theorem rowsCard {p : Perm n} {X : Finset (Cell n)} (h : X ⊆ graph p) :
    (rows X).card = X.card := by
  exact Finset.card_image_of_injOn (fun a ha b hb hab => graphUnique (h ha) (h hb) (.inl hab))

private theorem rowUnion {X Y : Finset (Cell n)} {p : Perm n}
    (h : X ∪ Y = graph p) (hd : Disjoint X Y) :
    ∀ i, i ∈ rows X ↔ i ∉ rows Y := by
  intro i
  constructor
  · intro hX hY
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hX
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hY
    have ab : a = b := graphUnique
      (h ▸ Finset.mem_union_left Y ha) (h ▸ Finset.mem_union_right X hb) (.inl (ea.trans eb.symm))
    exact Finset.disjoint_left.mp hd ha (ab ▸ hb)
  · intro hY
    have hi : (i,p i) ∈ X ∪ Y := h.symm ▸ (memGraph p (i,p i)).mpr rfl
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_image.mpr ⟨_,hi,rfl⟩
    · exact False.elim (hY (Finset.mem_image.mpr ⟨_,hi,rfl⟩))

private theorem colUnion {X Y : Finset (Cell n)} {p : Perm n}
    (h : X ∪ Y = graph p) (hd : Disjoint X Y) :
    ∀ i, i ∈ cols X ↔ i ∉ cols Y := by
  intro i
  constructor
  · intro hX hY
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hX
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hY
    have ab : a = b := graphUnique
      (h ▸ Finset.mem_union_left Y ha) (h ▸ Finset.mem_union_right X hb) (.inr (ea.trans eb.symm))
    exact Finset.disjoint_left.mp hd ha (ab ▸ hb)
  · intro hY
    let a : Cell n := (p.symm i,i)
    have ha : a ∈ X ∪ Y := h.symm ▸ (memGraph p a).mpr (p.apply_symm_apply i)
    rcases Finset.mem_union.mp ha with hi | hi
    · exact Finset.mem_image.mpr ⟨a,hi,rfl⟩
    · exact False.elim (hY (Finset.mem_image.mpr ⟨a,hi,rfl⟩))

private theorem orderedSame (correct : Correct J T u w)
    (r : Run J T u w p) (r' : Run J T u w p')
    (d : PCut r j) (d' : PCut r' k) (hv : d.v = d'.v) (hz : code r d = code r' d') (hj : j ≤ k) :
    j = k ∧ rows d.X = rows d'.X ∧ cols d.X = cols d'.X := by
  obtain ⟨q,hq⟩ := splice correct r r' d d' hv hz hj
  let Z := graph p' \ d'.X
  change d.X ∪ Z = graph q at hq
  have hzC : Z.card = n-k := by
    change (graph p' \ d'.X).card = n-k
    rw [Finset.card_sdiff_of_subset (xSub r' d'),graphCard,d'.size]
  have hb := Finset.card_union_le d.X Z
  rw [hq,graphCard,d.size,hzC] at hb
  have hk : k ≤ n := by simpa [graphCard,d'.size] using Finset.card_le_card (xSub r' d')
  have he : j = k := by omega
  have hd : Disjoint d.X Z := Finset.card_union_eq_card_add_card.mp (by
    rw [hq,graphCard,d.size,hzC,he]
    omega)
  have hdis : Disjoint d'.X Z := Finset.sdiff_disjoint.symm
  have hboth : d'.X ∪ Z = graph p' := by
    change d'.X ∪ (graph p' \ d'.X) = graph p'
    rw [Finset.union_comm,Finset.sdiff_union_self_eq_union,Finset.union_eq_left.mpr (xSub r' d')]
  refine ⟨he,Finset.ext fun i => (rowUnion hq hd i).trans (rowUnion hboth hdis i).symm,
    Finset.ext fun i => (colUnion hq hd i).trans (colUnion hboth hdis i).symm⟩

private theorem sameCode (correct : Correct J T u w)
    (r : Run J T u w p) (r' : Run J T u w p')
    (d : PCut r j) (d' : PCut r' k) (hv : d.v = d'.v) (hz : code r d = code r' d') :
    j = k ∧ rows d.X = rows d'.X ∧ cols d.X = cols d'.X := by
  rcases Nat.le_total j k with hj | hk
  · exact orderedSame correct r r' d d' hv hz hj
  · obtain ⟨he,hi,hc⟩ := orderedSame correct r' r d' d hv.symm hz.symm hk
    exact ⟨he.symm,hi.symm,hc.symm⟩

private theorem memCols {p : Perm n} {X : Finset (Cell n)} (h : X ⊆ graph p) (i : Fin n) :
    p i ∈ cols X ↔ i ∈ rows X := by
  constructor
  · intro hi
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
    have e := p.injective (((memGraph p a).mp (h ha)).trans he)
    exact Finset.mem_image.mpr ⟨a,ha,e⟩
  · intro hi
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨a,ha,((memGraph p a).mp (h ha)).symm.trans (congrArg p he)⟩

private theorem freshRow (r : Run J T u w p) (d : PCut r j) {a : Cell n × V}
    (ha : Marked d a) : a.1.1 ∉ rows d.X := by
  intro h
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp h
  have hq : c = a.1 := graphUnique (xSub r d hc) (ySub r d ha.2.1) (.inl he)
  exact ha.2.2 (hq ▸ hc)

end GraphPaths

section Count

variable {n : ℕ}
private def align (R S : Finset (Fin n)) (h : R.card = S.card) : Perm n :=
  let e : {i // i ∈ R} ≃ {i // i ∈ S} := Finset.equivOfCardEq h
  let f : {i // i ∉ R} ≃ {i // i ∉ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,
      Fintype.card_coe,Fintype.card_coe,h])
  (Equiv.sumCompl (fun i => i ∈ R)).symm.trans
    ((Equiv.sumCongr e f).trans (Equiv.sumCompl (fun i => i ∈ S)))

private theorem alignMem (R S : Finset (Fin n)) (h : R.card = S.card) (i : Fin n) :
    align R S h i ∈ S ↔ i ∈ R := by
  by_cases hi : i ∈ R
  · simp [align,Equiv.sumCompl_symm_apply_of_pos hi,hi]
  · simp [align,Equiv.sumCompl_symm_apply_of_neg hi,hi]
    exact (Fintype.equivOfCardEq
      (α := {i : Fin n // i ∉ R}) (β := {i : Fin n // i ∉ S})
      (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,
        Fintype.card_coe,Fintype.card_coe,h]) ⟨i,hi⟩).2

private theorem alignCongr {R S S' : Finset (Fin n)} (hs : S = S')
    (h : R.card = S.card) (h' : R.card = S'.card) : align R S h = align R S' h' := by
  subst S'
  rfl

private def markedAlign (R S : Finset (Fin n)) (h : R.card = S.card) (i k : Fin n) : Perm n :=
  (align R S h).trans (Equiv.swap (align R S h i) k)

private theorem markedAlignAt (R S : Finset (Fin n)) (h : R.card = S.card) (i k : Fin n) :
    markedAlign R S h i k i = k := by
  simp [markedAlign]

private theorem markedAlignMem (R S : Finset (Fin n)) (h : R.card = S.card) (i k t : Fin n)
    (hi : i ∉ R) (hk : k ∉ S) :
    markedAlign R S h i k t ∈ S ↔ t ∈ R := by
  have ha : align R S h i ∉ S := fun hmem => hi ((alignMem R S h i).mp hmem)
  simp only [markedAlign,Equiv.trans_apply,Equiv.swap_apply_def]
  split
  · rename_i heq
    have htn : t ∉ R := fun hm => ha (heq ▸ (alignMem R S h t).mpr hm)
    simp [hk,htn]
  · split
    · rename_i heq
      have htn : t ∉ R := fun hm => hk (heq ▸ (alignMem R S h t).mpr hm)
      simp [ha,htn]
    · exact alignMem R S h t

private theorem markAlignCongr {R S S' : Finset (Fin n)} {i k k' : Fin n}
    (hs : S = S') (hk : k = k') (h : R.card = S.card) (h' : R.card = S'.card) :
    markedAlign R S h i k = markedAlign R S' h' i k' := by
  subst S'
  subst k'
  rfl

private abbrev Tag (J : V → V → Prop) (T : V → Cell n → Bool → V → Prop) :=
  Σ v : V, {z : Cell n → Fin 3 // Valid J T v z}
private abbrev EdgeTag (J : V → V → Prop) (T : V → Cell n → Bool → V → Prop) :=
  Σ v : V, {z : Cell n → Fin 3 // Valid J T v z} × {a : Cell n × V // T v a.1 true a.2}
private def weight (J : V → V → Prop) (T : V → Cell n → Bool → V → Prop) (v : V) : ℕ :=
  ((Finset.univ : Finset (Cell n → Fin 3)).filter (Valid J T v)).card
private def degree [Fintype V] (T : V → Cell n → Bool → V → Prop) (v : V) : ℕ :=
  ((Finset.univ : Finset (Cell n × V)).filter (fun a => T v a.1 true a.2)).card

variable {u w : V} {J : V → V → Prop} {T : V → Cell n → Bool → V → Prop}

private def chooseRun (h : Correct J T u w) (p : Perm n) : Run J T u w p :=
  Classical.choice (existsRun h p)

private def chooseCut (r : Run J T u w p) (j : ℕ) (hj : j ≤ n) : PCut r j :=
  Classical.choice (r.path.cutAt j (by simpa [graphCard] using hj))

private structure PointedCut (r : Run J T u w p) (j : ℕ) where
  d : PCut r j
  a : Cell n × V
  ok : Marked d a

private theorem nonemptyPoint (r : Run J T u w p) (j : ℕ) (hj : j < n) :
    Nonempty (PointedCut r j) := by
  obtain ⟨d,a,ha⟩ := r.path.cutBefore j (by simpa [graphCard] using hj)
  exact ⟨⟨d,a,ha⟩⟩

private def choosePoint (r : Run J T u w p) (j : ℕ) (hj : j < n) : PointedCut r j :=
  Classical.choice (nonemptyPoint r j hj)

private abbrev Domain1 (n : ℕ) := Perm n × Finset (Fin n)
private def cut1 (h : Correct J T u w) (d : Domain1 n) : PCut (chooseRun h d.1) d.2.card :=
  chooseCut (chooseRun h d.1) d.2.card (by simpa using Finset.card_le_univ d.2)
private theorem cutRowsSize (r : Run J T u w p) (d : PCut r j) : j = (rows d.X).card := by
  rw [rowsCard (xSub r d),d.size]

private def align1 (h : Correct J T u w) (a : Domain1 n) : Perm n :=
  align a.2 (rows (cut1 h a).X) (cutRowsSize _ _)
private def encode1 (h : Correct J T u w) (a : Domain1 n) : Tag J T × Perm n :=
  (⟨(cut1 h a).v,⟨code (chooseRun h a.1) (cut1 h a),codeValid _ _⟩⟩,(align1 h a).trans a.1)

private theorem encode1_mem (h : Correct J T u w) (a : Domain1 n) (i : Fin n) :
    (encode1 h a).2 i ∈ cols (cut1 h a).X ↔ i ∈ a.2 := by
  change a.1 (align1 h a i) ∈ cols (cut1 h a).X ↔ i ∈ a.2
  exact (memCols (xSub _ (cut1 h a)) _).trans (alignMem _ _ _ _)

private theorem encode1_inj (h : Correct J T u w) : Function.Injective (encode1 h) := by
  intro a b he
  have hv := congrArg (fun t : Tag J T × Perm n => t.1.1) he
  have hz := congrArg (fun t : Tag J T × Perm n => t.1.2.1) he
  have hp := congrArg Prod.snd he
  obtain ⟨_,hR,hC⟩ := sameCode h (chooseRun h a.1) (chooseRun h b.1) (cut1 h a) (cut1 h b) hv hz
  have hr : a.2 = b.2 := by
    apply Finset.ext
    intro i
    rw [← encode1_mem h a i, ← encode1_mem h b i, hp, hC]
  have hh : align1 h a = align1 h b := by
    have hAux : ∀ (R R' S S' : Finset (Fin n)) (e : R = R') (f : S = S')
        (k : R.card = S.card) (k' : R'.card = S'.card), align R S k = align R' S' k' := by
      intro R R' S S' e f k k'
      subst R'
      exact alignCongr f k k'
    exact hAux _ _ _ _ hr hR _ _
  apply Prod.ext _ hr
  apply Equiv.ext
  intro i
  change (align1 h a).trans a.1 = (align1 h b).trans b.1 at hp
  rw [← hh] at hp
  simpa using congrArg (fun q : Perm n => q ((align1 h a).symm i)) hp

private abbrev Parts (n : ℕ) (i : Fin n) := ↥(((Finset.univ : Finset (Fin n)).erase i).powerset)
private abbrev Domain2 (n : ℕ) := Perm n × (Σ i : Fin n, Parts n i)
private theorem partNot (a : Domain2 n) : a.2.1 ∉ (a.2.2 : Finset (Fin n)) := by
  intro hi
  exact (Finset.mem_erase.mp ((Finset.mem_powerset.mp a.2.2.2) hi)).1 rfl
private theorem partLt (a : Domain2 n) : (a.2.2 : Finset (Fin n)).card < n := by
  have hd := Finset.card_le_card (Finset.mem_powerset.mp a.2.2.2)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at hd
  have hp : 0 < n := Nat.zero_lt_of_lt a.2.1.isLt
  omega

private def cut2 (h : Correct J T u w) (a : Domain2 n) :
    PointedCut (chooseRun h a.1) (a.2.2 : Finset (Fin n)).card :=
  choosePoint (chooseRun h a.1) _ (partLt a)
private def align2 (h : Correct J T u w) (a : Domain2 n) : Perm n :=
  markedAlign a.2.2 (rows (cut2 h a).d.X) (cutRowsSize _ _) a.2.1 (cut2 h a).a.1.1
private def encode2 (h : Correct J T u w) (a : Domain2 n) : EdgeTag J T × Perm n :=
  let d := cut2 h a
  (⟨d.d.v,⟨code (chooseRun h a.1) d.d,codeValid _ _⟩,⟨d.a,d.ok.1⟩⟩,(align2 h a).trans a.1)

private theorem encode2_mem (h : Correct J T u w) (a : Domain2 n) (i : Fin n) :
    (encode2 h a).2 i ∈ cols (cut2 h a).d.X ↔ i ∈ (a.2.2 : Finset (Fin n)) := by
  change a.1 (align2 h a i) ∈ cols (cut2 h a).d.X ↔ _
  exact (memCols (xSub _ (cut2 h a).d) _).trans
    (markedAlignMem _ _ _ _ _ _ (partNot a) (freshRow _ (cut2 h a).d (cut2 h a).ok))

private theorem encode2_mark (h : Correct J T u w) (a : Domain2 n) :
    (encode2 h a).2 a.2.1 = (cut2 h a).a.1.2 := by
  change a.1 (align2 h a a.2.1) = _
  rw [align2,markedAlignAt]
  exact (memGraph a.1 _).mp (ySub _ (cut2 h a).d (cut2 h a).ok.2.1)

private theorem encode2_inj (h : Correct J T u w) : Function.Injective (encode2 h) := by
  intro a b he
  have hv := congrArg (fun t : EdgeTag J T × Perm n => t.1.1) he
  have hz := congrArg (fun t : EdgeTag J T × Perm n => t.1.2.1.1) he
  have ha := congrArg (fun t : EdgeTag J T × Perm n => t.1.2.2.1) he
  have hp := congrArg Prod.snd he
  obtain ⟨_,hR,hC⟩ := sameCode h (chooseRun h a.1) (chooseRun h b.1)
    (cut2 h a).d (cut2 h b).d hv hz
  have hr : (a.2.2 : Finset (Fin n)) = (b.2.2 : Finset (Fin n)) := by
    apply Finset.ext
    intro i
    rw [← encode2_mem h a i, ← encode2_mem h b i, hp, hC]
  have hi : a.2.1 = b.2.1 := (encode2 h a).2.injective (by
    rw [encode2_mark h a, hp, encode2_mark h b]
    exact congrArg (fun x : Cell n × V => x.1.2) ha)
  have hh : align2 h a = align2 h b := by
    have hAux : ∀ (R R' S S' : Finset (Fin n)) (i i' k k' : Fin n),
        R = R' → S = S' → i = i' → k = k' →
        ∀ (e : R.card = S.card) (f : R'.card = S'.card),
        markedAlign R S e i k = markedAlign R' S' f i' k' := by
      intro R R' S S' i i' k k' h1 h2 h3 h4 e f
      subst R'
      subst i'
      exact markAlignCongr h2 h4 e f
    exact hAux _ _ _ _ _ _ _ _ hr hR hi (congrArg (fun x : Cell n × V => x.1.1) ha) _ _
  apply Prod.ext
  · apply Equiv.ext
    intro i
    change (align2 h a).trans a.1 = (align2 h b).trans b.1 at hp
    rw [← hh] at hp
    simpa using congrArg (fun q : Perm n => q ((align2 h a).symm i)) hp
  · rcases a with ⟨p,⟨i,R⟩⟩
    rcases b with ⟨q,⟨k,S⟩⟩
    dsimp only at hi hr ⊢
    subst k
    have hs : R = S := Subtype.ext hr
    cases hs
    rfl

variable [Fintype V]
private theorem cardTag (J : V → V → Prop) (T : V → Cell n → Bool → V → Prop) :
    Fintype.card (Tag J T) = ∑ v, weight J T v := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  exact Fintype.card_subtype _

private theorem cardEdgeTag (J : V → V → Prop) (T : V → Cell n → Bool → V → Prop) :
    Fintype.card (EdgeTag J T) = ∑ v, weight J T v * degree T v := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.card_prod]
  congr 1
  · exact Fintype.card_subtype (Valid J T v)
  · exact Fintype.card_subtype (fun a : Cell n × V => T v a.1 true a.2)

private theorem countBound (h : Correct J T u w) :
    2^n ≤ (∑ v, weight J T v) ∧ n*2^(n-1) ≤ (∑ v, weight J T v * degree T v) := by
  have hcard : 0 < Fintype.card (Perm n) := Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  constructor
  · have hle := Fintype.card_le_of_injective (encode1 h) (encode1_inj h)
    change Fintype.card (Perm n × Finset (Fin n)) ≤ Fintype.card (Tag J T × Perm n) at hle
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,cardTag] at hle
    apply Nat.le_of_mul_le_mul_right _ hcard
    simpa only [Nat.mul_comm (Fintype.card (Perm n)) (2^n)] using hle
  · have hle := Fintype.card_le_of_injective (encode2 h) (encode2_inj h)
    change Fintype.card (Perm n × (Σ i : Fin n, Parts n i)) ≤ Fintype.card (EdgeTag J T × Perm n) at hle
    have hs : Fintype.card (Σ i : Fin n, Parts n i) = n*2^(n-1) := by
      rw [Fintype.card_sigma]
      have ht : ∀ i : Fin n, Fintype.card (Parts n i) = 2^(n-1) := by
        intro i
        rw [Fintype.card_coe,Finset.card_powerset,Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,Fintype.card_fin]
      simp [ht]
    rw [Fintype.card_prod,Fintype.card_prod,hs,cardEdgeTag] at hle
    apply Nat.le_of_mul_le_mul_right _ hcard
    simpa only [Nat.mul_comm (Fintype.card (Perm n)) (n*2^(n-1))] using hle

end Count


private def onCell {n : ℕ} (W : Finset (Cell n)) : Cell n → Bool := on W

private def filtered {α : Type*} [Fintype α] (D : ∀ p : Prop, Decidable p)
    (P : α → Prop) : Finset α :=
  @Finset.filter α P (fun a => D (P a)) Finset.univ

private theorem filterOn {n : ℕ} (D : ∀ p : Prop, Decidable p) (W : Finset (Cell n)) :
    filtered D (fun c => onCell W c = true) = W := by
  apply Finset.ext
  intro c
  unfold filtered
  refine (@Finset.mem_filter (Cell n) (fun q => onCell W q = true)
    (fun q => D (onCell W q = true)) Finset.univ c).trans ?_
  simp [onCell,on]

private theorem correctFrom {n : ℕ} (D : ∀ p : Prop, Decidable p)
    {J : V → V → Prop} {T : V → Cell n → Bool → V → Prop} {u w : V}
    (h : ∀ A : Cell n → Bool, (filtered D (fun c => A c = true)).card ≤ n →
      (ReflTransGen (tested J T A) u w ↔ ∃ p : Perm n, ∀ i, A (i,p i) = true)) :
    Correct J T u w := by
  intro W hW
  have hW' : (filtered D (fun c => onCell W c = true)).card ≤ n := by
    rw [filterOn]
    exact hW
  have ha := h (onCell W) hW'
  constructor
  · intro hh
    obtain ⟨p,hp⟩ := ha.mp hh
    refine ⟨p,?_⟩
    intro c hm
    have he := (memGraph p c).mp hm
    have hi := hp c.1
    change onCell W (c.1,p c.1) = true at hi
    rw [he] at hi
    simpa [onCell,on] using hi
  · rintro ⟨p,hp⟩
    apply ha.mpr
    refine ⟨p,?_⟩
    intro i
    have hm := hp ((memGraph p (i,p i)).mpr rfl)
    simpa [onCell,on] using hm

private theorem filterAllEq {α : Type*} (P : α → Prop) (A B : Finset α)
    (dA dB : DecidablePred P) (hA : ∀ a, a ∈ A) (hB : ∀ a, a ∈ B) :
    @Finset.filter α P dA A = @Finset.filter α P dB B := by
  apply Finset.ext
  intro a
  rw [@Finset.mem_filter α P dA A a, @Finset.mem_filter α P dB B a]
  simp [hA a,hB a]

private theorem memCodeUniv {n : ℕ} (a : Cell n → Fin 3) :
    a ∈ (Finset.univ : Finset (Cell n → Fin 3)) :=
  Finset.mem_univ a

private theorem weightFrom {n : ℕ} (D : ∀ p : Prop, Decidable p)
    (J : V → V → Prop) (T : V → Cell n → Bool → V → Prop) (v : V) :
    weight J T v = (filtered D (Valid J T v)).card := by
  unfold weight filtered
  apply congrArg Finset.card
  apply filterAllEq
  · exact memCodeUniv
  · exact fun a => Finset.mem_univ a

private theorem degreeFrom {n : ℕ} [Fintype V] (D : ∀ p : Prop, Decidable p)
    (T : V → Cell n → Bool → V → Prop) (v : V) :
    degree T v = (filtered D (fun a : Cell n × V => T v a.1 true a.2)).card := by
  unfold degree filtered
  apply congrArg Finset.card
  apply filterAllEq
  · exact fun a => Finset.mem_univ a
  · exact fun a => Finset.mem_univ a

private theorem boundFrom {n : ℕ} [Fintype V] (D : ∀ p : Prop, Decidable p)
    {J : V → V → Prop} {T : V → Cell n → Bool → V → Prop} {u w : V}
    (h : ∀ A : Cell n → Bool, (filtered D (fun c => A c = true)).card ≤ n →
      (ReflTransGen (tested J T A) u w ↔ ∃ p : Perm n, ∀ i, A (i,p i) = true)) :
    2^n ≤ (∑ v, (filtered D (Valid J T v)).card) ∧
      n*2^(n-1) ≤ (∑ v, (filtered D (Valid J T v)).card *
        (filtered D (fun a : Cell n × V => T v a.1 true a.2)).card) := by
  simpa only [weightFrom D J T,degreeFrom D T] using countBound (correctFrom D h)

end
end PEqualNP.Outside.L_lib_2115_aux

open scoped BigOperators in
open PEqualNP.Outside.L_lib_2115_aux in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2115 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 1 ≤ n →
  let B := Fin n × Fin n
  ∀ (s : Nat) (start stop : Fin s) (jump : Fin s → Fin s → Prop)
    (T : Fin s → B → Bool → Fin s → Prop),
    let step := fun u v => jump u v ∨ ∃ c b, T u c b v
    let reach := Relation.ReflTransGen step
    let past := fun v c b => ∃ u w, T u c b w ∧ reach w v
    let future := fun v c => ∃ u w b, reach v u ∧ T u c b w
    let weight := fun v => ((Finset.univ : Finset (B → Fin 3)).filter (fun z =>
      (∀ c, z c ≠ 0 → future v c ∧ ∃ b, past v c b) ∧
      (∀ c, z c = 2 → past v c false) ∧
      (∀ c d : B, z c ≠ 0 → z d ≠ 0 → (c.1 = d.1 ∨ c.2 = d.2) → c = d))).card
    let degree := fun v => ((Finset.univ : Finset (B × Fin s)).filter
      (fun a => T v a.1 true a.2)).card
    (∀ u v : Fin s, step u v → u.val < v.val) →
    (∀ A : B → Bool, ((Finset.univ : Finset B).filter (fun c => A c = true)).card ≤ n →
      (Relation.ReflTransGen (fun u v => jump u v ∨ ∃ c, T u c (A c) v) start stop ↔
        ∃ p : Equiv.Perm (Fin n), ∀ i, A (i,p i) = true)) →
    2^n ≤ (∑ v : Fin s, weight v) ∧
      n*2^(n-1) ≤ (∑ v : Fin s, weight v * degree v) := by
  intro n hn B s start stop jump T sRel reachRel pastRel futureRel wt deg hstep hcorrect
  exact boundFrom (n := n) (V := Fin s) Classical.propDecidable (J := jump) (T := T) (u := start) (w := stop) hcorrect
