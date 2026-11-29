import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace PEqualNP.Outside.L_lib_3050
open Finset

private abbrev vertices (n : Nat) := Finset (Fin n)
private abbrev edges (n : Nat) := Finset (Fin n × Fin n)
private structure Schedule (n : Nat) where
  event : Fin n × Bool ≃ Fin (2*n)
  ordered : ∀ v : Fin n, event (v,false) < event (v,true)
private def start {n : Nat} (s : Schedule n) (v : Fin n) : Nat := (s.event (v,false)).val
private def stop {n : Nat} (s : Schedule n) (v : Fin n) : Nat := (s.event (v,true)).val
private def meets {n : Nat} (s : Schedule n) (x y : Fin n) := start s x < stop s y ∧ start s y < stop s x
private noncomputable def active {n : Nat} (s : Schedule n) (t : Nat) : vertices n := by
  classical exact univ.filter (fun v => start s v < t ∧ t ≤ stop s v)
private noncomputable def graph {n : Nat} (s : Schedule n) : edges n := by
  classical exact univ.filter (fun e => e.1 < e.2 ∧ meets s e.1 e.2)
private def cover {n : Nat} (E : edges n) (C : vertices n) : Prop := ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C
private def dist {n : Nat} (S T : vertices n) := (S \ T).card + (T \ S).card
private def walk {n : Nat} (E : edges n) (L : vertices n) (k : Nat) (P : Nat → vertices n × vertices n) : Prop :=
  P 0 = (L,univ\L) ∧ P k = (univ\L,L) ∧
  (∀ t, t ≤ k → cover E (P t).1 ∧ cover E (P t).2 ∧ (P t).1 ∪ (P t).2 = univ) ∧
  ∀ t, t < k → dist (P t).1 (P (t+1)).1 + dist (P t).2 (P (t+1)).2 = 1
private def intervals {n : Nat} (H : edges n) (S : vertices n) : Prop :=
  ∃ lo hi : Fin n → Nat, (∀ v ∈ S, lo v ≤ hi v) ∧
    ∀ x ∈ S, ∀ y ∈ S, x < y → ((x,y) ∈ H ↔ lo x ≤ hi y ∧ lo y ≤ hi x)

private abbrev atom (n : Nat) := Fin n × Bool
private abbrev state (n : Nat) := vertices n × vertices n
private def slot {n : Nat} (p : state n) (i : atom n) : Prop := if i.2 then i.1 ∈ p.2 else i.1 ∈ p.1
private def flip (a b : Prop) : Prop := ¬(a ↔ b)
private def physical {n : Nat} (L : vertices n) (i : atom n) : atom n :=
  (i.1,if i.1 ∈ L then !i.2 else i.2)
private lemma physical_inv {n : Nat} (L : vertices n) (i : atom n) : physical L (physical L i) = i := by
  rcases i with ⟨v,b⟩
  by_cases hv : v ∈ L <;> simp [physical,hv]
private lemma physical_inj {n : Nat} (L : vertices n) : Function.Injective (physical L) :=
  Function.LeftInverse.injective (physical_inv L)
private def doneAt {n : Nat} (L : vertices n) (p : state n) (i : atom n) : Prop :=
  if i.2 then ¬slot p (physical L i) else slot p (physical L i)
private lemma done_flip {n : Nat} (L : vertices n) (p q : state n) (i : atom n) :
    flip (doneAt L p i) (doneAt L q i) ↔ flip (slot p (physical L i)) (slot q (physical L i)) := by
  cases h : i.2
  · simp [doneAt,h,flip]
  · simp only [doneAt,h,ite_true,flip]
    tauto
private def delta {n : Nat} (a b : vertices n) := (a\b) ∪ (b\a)
private def changes {n : Nat} (p q : state n) : Finset (atom n) :=
  (delta p.1 q.1).product {false} ∪ (delta p.2 q.2).product {true}
private lemma delta_card {n : Nat} (a b : vertices n) : (delta a b).card = dist a b := by
  unfold delta dist
  rw [card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact (mem_sdiff.mp hv).2 (mem_sdiff.mp hw).1
private lemma changes_card {n : Nat} (p q : state n) :
    (changes p q).card = dist p.1 q.1 + dist p.2 q.2 := by
  unfold changes
  rw [card_union_of_disjoint]
  · simp [delta_card]
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have h0 : i.2=false := mem_singleton.mp (mem_product.mp hi).2
    have h1 : i.2=true := mem_singleton.mp (mem_product.mp hj).2
    exact Bool.false_ne_true (h0.symm.trans h1)
private lemma changes_iff {n : Nat} (p q : state n) (i : atom n) :
    i ∈ changes p q ↔ flip (slot p i) (slot q i) := by
  rcases i with ⟨v,b⟩
  cases b <;> simp [changes,delta,flip,slot] <;> tauto

private lemma atom_times {n : Nat} (d : Nat → atom n → Prop)
    (initial : ∀ i, ¬d 0 i) (final : ∀ i, d (2*n) i)
    (single : ∀ t < 2*n, ∀ i j, flip (d t i) (d (t+1) i) → flip (d t j) (d (t+1) j) → i=j) :
    ∃ e : atom n ≃ Fin (2*n), ∀ t, t ≤ 2*n → ∀ i, d t i ↔ (e i).val < t := by
  classical
  have occurs (i : atom n) : ∃ t, d t i := ⟨2*n, final i⟩
  let f (i : atom n) := Nat.find (occurs i)
  have hit (i : atom n) : d (f i) i := Nat.find_spec (occurs i)
  have firstHit (i : atom n) {t} (ht : d t i) : f i ≤ t := Nat.find_min' _ ht
  have pos (i : atom n) : 0 < f i := by
    by_contra h
    have h0 : f i = 0 := by omega
    exact initial i (h0 ▸ hit i)
  have bounded (i : atom n) : f i ≤ 2*n := firstHit i (final i)
  let g (i : atom n) : Fin (2*n) := ⟨f i-1,by have := pos i; have := bounded i; omega⟩
  have change (i : atom n) : flip (d (g i).val i) (d ((g i).val+1) i) := by
    have h0 := pos i
    have hh : (g i).val+1 = f i := by dsimp [g]; omega
    intro eq
    have before := firstHit i (eq.mpr (hh ▸ hit i))
    dsimp [g] at before
    omega
  have inj : Function.Injective g := by
    intro i j eq
    exact single (g i).val (g i).isLt i j (change i) (eq ▸ change j)
  have card : Fintype.card (atom n) = Fintype.card (Fin (2*n)) := by simp [atom,Nat.mul_comm]
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,card⟩)
  refine ⟨e,?_⟩
  intro t
  induction t with
  | zero => exact fun _ i => by simp [initial i]
  | succ t ih =>
    intro ht i
    have old := ih (by omega) i
    by_cases hc : (g i).val = t
    · have hp := pos i
      have hv : t+1 = f i := by dsimp [g] at hc; omega
      have ge : (e i).val = t := hc
      exact ⟨fun _ => by omega,fun _ => hv ▸ hit i⟩
    · have eq : d t i ↔ d (t+1) i := by
        by_contra h
        let j := e.symm ⟨t,by omega⟩
        have hj : g j = ⟨t,by omega⟩ := e.apply_symm_apply _
        have ch := change j
        rw [hj] at ch
        have hsame := single t (by omega) i j h ch
        exact hc (hsame ▸ congrArg Fin.val hj)
      have ge : (e i).val ≠ t := hc
      exact eq.symm.trans (by exact old.trans (by omega))

private noncomputable def picked {n : Nat} (s : Schedule n) (L : vertices n) (t : Nat) : vertices n := by
  classical exact univ.filter (fun v => if v ∈ L then t ≤ stop s v else start s v < t)
private noncomputable def make {n : Nat} (s : Schedule n) (L : vertices n) (t : Nat) : state n :=
  (picked s L t,picked s Lᶜ t)
private lemma mem_picked {n : Nat} (s : Schedule n) (L : vertices n) (t : Nat) (v : Fin n) :
    v ∈ picked s L t ↔ if v ∈ L then t ≤ stop s v else start s v < t := by classical simp [picked]
private lemma start_lt {n} (s : Schedule n) (v : Fin n) : start s v < stop s v := s.ordered v
private lemma event_bound {n} (s : Schedule n) (i : atom n) : (s.event i).val < 2*n := (s.event i).isLt
private lemma done_make {n : Nat} (s : Schedule n) (L : vertices n) (t : Nat) (i : atom n) :
    doneAt L (make s L t) i ↔ (s.event i).val < t := by
  classical
  rcases i with ⟨v,b⟩
  by_cases hv : v ∈ L <;> cases b <;> simp [make,mem_picked,doneAt,slot,physical,hv,start,stop]
private lemma same_done {n : Nat} {p q : state n} (L : vertices n)
    (he : ∀ i, doneAt L p i ↔ doneAt L q i) : p=q := by
  classical
  apply Prod.ext <;> ext v <;> have a := he (v,false) <;> have b := he (v,true) <;>
    by_cases hv : v ∈ L <;> simp [doneAt,physical,slot,hv] at a b <;> tauto
private lemma overlap_make {n} (s : Schedule n) (L : vertices n) (t : Nat) :
    (make s L t).1 ∩ (make s L t).2 = active s t := by
  classical
  ext v
  by_cases hv : v ∈ L <;> simp [make,mem_picked,active,hv,and_comm]
private lemma start_ne_stop {n} (s : Schedule n) (u v : Fin n) : start s u ≠ stop s v := by
  intro he
  have hh := s.event.injective (show s.event (u,false) = s.event (v,true) from Fin.ext he)
  exact Bool.false_ne_true (congrArg Prod.snd hh)
private lemma make_walk {n} {E : edges n} {L : vertices n} (s : Schedule n)
    (cols : ∀ e ∈ E, e.1 ∈ L ↔ e.2 ∉ L) (edgesOK : E ⊆ graph s) : walk E L (2*n) (make s L) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · apply Prod.ext <;> ext v <;> by_cases hv : v ∈ L <;> simp [make,mem_picked,hv]
  · apply Prod.ext <;> ext v <;> have hs : start s v < 2*n := event_bound s (v,false) <;>
      have hr : stop s v < 2*n := event_bound s (v,true) <;>
      by_cases hv : v ∈ L <;> simp [make,mem_picked,hv,hs,Nat.not_le.mpr hr]
  · intro t _
    have ck (K : vertices n) (cc : ∀ e ∈ E, e.1 ∈ K ↔ e.2 ∉ K) : cover E (picked s K t) := by
      intro e he
      have me := (mem_filter.mp (edgesOK he)).2.2
      obtain ⟨ha,hb⟩ := me
      have eq := cc e he
      by_cases h1 : e.1 ∈ K <;> by_cases h2 : e.2 ∈ K <;> simp [mem_picked,h1,h2] at * <;> omega
    refine ⟨ck L cols,ck Lᶜ (fun e he => by simp only [mem_compl,not_not]; have := cols e he; tauto),?_⟩
    ext v
    have hvv := start_lt s v
    by_cases hv : v ∈ L <;> simp [make,mem_picked,hv] <;> omega
  · intro t ht
    let j := s.event.symm ⟨t,ht⟩
    have ch (i : atom n) : physical L i ∈ changes (make s L t) (make s L (t+1)) ↔ i=j := by
      change _ ↔ i = s.event.symm ⟨t,ht⟩
      rw [changes_iff,← done_flip]
      unfold flip
      rw [done_make,done_make]
      have a : i = s.event.symm ⟨t,ht⟩ ↔ (s.event i).val=t := by
        rw [← s.event.apply_eq_iff_eq]
        simp only [Equiv.apply_symm_apply,Fin.ext_iff]
      rw [a]
      omega
    have eq : changes (make s L t) (make s L (t+1)) = {physical L j} := by
      ext z
      have h := ch (physical L z)
      rw [physical_inv] at h
      rw [h,mem_singleton]
      exact ⟨fun e => by rw [← physical_inv L z,e],fun e => by rw [e,physical_inv]⟩
    rw [← changes_card,eq,card_singleton]

private lemma extract_schedule {n} {E : edges n} {L : vertices n} {P : Nat → state n}
    (hw : walk E L (2*n) P) : ∃ s : Schedule n, ∀ t, t ≤ 2*n → P t = make s L t := by
  classical
  obtain ⟨h0,hk,hcover,hone⟩ := hw
  have init (i : atom n) : ¬doneAt L (P 0) i := by
    rcases i with ⟨v,b⟩
    rw [h0]
    by_cases hv : v ∈ L <;> cases b <;> simp [doneAt,physical,slot,hv]
  have fin (i : atom n) : doneAt L (P (2*n)) i := by
    rcases i with ⟨v,b⟩
    rw [hk]
    by_cases hv : v ∈ L <;> cases b <;> simp [doneAt,physical,slot,hv]
  have single (t) (ht : t < 2*n) (i j : atom n)
      (hi : flip (doneAt L (P t) i) (doneAt L (P (t+1)) i))
      (hj : flip (doneAt L (P t) j) (doneAt L (P (t+1)) j)) : i=j := by
    have ix := (changes_iff _ _ _).mpr ((done_flip _ _ _ _).mp hi)
    have jx := (changes_iff _ _ _).mpr ((done_flip _ _ _ _).mp hj)
    have hc := (changes_card (P t) (P (t+1))).trans (hone t ht)
    obtain ⟨k,eq⟩ := card_eq_one.mp hc
    rw [eq,mem_singleton] at ix jx
    exact (physical_inj L) (ix.trans jx.symm)
  obtain ⟨e,time⟩ := atom_times (fun t => doneAt L (P t)) init fin single
  have ord (v : Fin n) : e (v,false) < e (v,true) := by
    let t := (e (v,true)).val+1
    have ht : t ≤ 2*n := by have := (e (v,true)).isLt; dsimp [t]; omega
    have close := (time t ht (v,true)).mpr (show (e (v,true)).val < t by dsimp [t]; omega)
    have both := (hcover t ht).2.2
    have vm : v ∈ (P t).1 ∪ (P t).2 := both ▸ mem_univ v
    have openV : doneAt L (P t) (v,false) := by
      by_cases hv : v ∈ L <;> simp [doneAt,physical,slot,hv] at close ⊢ <;> rcases mem_union.mp vm with h|h <;> tauto
    have pr := (time t ht (v,false)).mp openV
    have neq : e (v,false) ≠ e (v,true) := fun hh => Bool.false_ne_true (congrArg Prod.snd (e.injective hh))
    have nv : (e (v,false)).val ≠ (e (v,true)).val := fun h => neq (Fin.ext h)
    dsimp [t] at pr
    show (e (v,false)).val < (e (v,true)).val
    omega
  let s : Schedule n := ⟨e,ord⟩
  refine ⟨s,fun t ht => same_done L (fun i => (time t ht i).trans (done_make s L t i).symm)⟩

private lemma recover_edges {n} {E : edges n} {L : vertices n} {P : Nat → state n}
    (orient : ∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L))
    (walked : walk E L (2*n) P) (s : Schedule n) (eq : ∀ t, t ≤ 2*n → P t = make s L t) : E ⊆ graph s := by
  classical
  intro e he
  have co := (orient e he).2
  have cov (t) (ht : t ≤ 2*n) :
      (e.1 ∈ picked s L t ∨ e.2 ∈ picked s L t) ∧ (e.1 ∈ picked s Lᶜ t ∨ e.2 ∈ picked s Lᶜ t) := by
    have z := walked.2.2.1 t ht
    rw [eq t ht] at z
    exact ⟨z.1 e he,z.2.1 e he⟩
  have sep (x y : Fin n) (c : x ∈ L ↔ y ∉ L)
      (cv : ∀ t, t ≤ 2*n → (x ∈ picked s L t ∨ y ∈ picked s L t) ∧ (x ∈ picked s Lᶜ t ∨ y ∈ picked s Lᶜ t)) : start s x < stop s y := by
    by_contra h
    have ne := start_ne_stop s x y
    let t := stop s y+1
    have ht : t ≤ 2*n := by have z : stop s y < 2*n := event_bound s (y,true); dsimp [t]; omega
    obtain ⟨ca,cb⟩ := cv t ht
    have h1 : ¬start s x < t := by dsimp [t]; omega
    have h2 : ¬t ≤ stop s y := by dsimp [t]; omega
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;> simp [hx,hy,mem_picked,h1,h2] at *
  apply mem_filter.mpr
  refine ⟨mem_univ _,(orient e he).1,sep _ _ co cov,sep _ _ ?_ ?_⟩
  · tauto
  · intro t ht
    exact ⟨(cov t ht).1.symm,(cov t ht).2.symm⟩

private lemma graph_props {n} (s : Schedule n) :
    (∀ e ∈ graph s, e.1 < e.2) ∧ intervals (graph s) univ := by
  classical
  refine ⟨fun _ he => (mem_filter.mp he).2.1,fun v => start s v + 1,stop s,?_,?_⟩
  · intro v _
    exact start_lt s v
  · intro x _ y _ lt
    constructor
    · intro h
      exact (mem_filter.mp h).2.2
    · intro h
      exact mem_filter.mpr ⟨mem_univ _,lt,h⟩

private lemma clique_width {n w : Nat} (s : Schedule n) :
    (∀ t, t ≤ 2*n → (active s t).card ≤ w) ↔
      ∀ Q : vertices n, (∀ x ∈ Q, ∀ y ∈ Q, x < y → (x,y) ∈ graph s) → Q.card ≤ w := by
  classical
  constructor
  · intro peak Q comp
    rcases Q.eq_empty_or_nonempty with e|hne
    · simp [e]
    obtain ⟨y,hy,maxi⟩ := Q.exists_max_image (start s) hne
    have b : start s y < 2*n := event_bound s (y,false)
    apply le_trans _ (peak (start s y+1) (by omega))
    apply card_le_card
    intro x hx
    have c : start s x ≤ start s y := maxi x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,by omega,?_⟩
    rcases lt_trichotomy x y with h|rfl|h
    · exact (mem_filter.mp (comp x hx y hy h)).2.2.2
    · exact start_lt s x
    · exact (mem_filter.mp (comp y hy x hx h)).2.2.1
  · intro bound t _
    apply bound
    intro x hx y hy lt
    obtain ⟨x1,x2⟩ := (mem_filter.mp hx).2
    obtain ⟨y1,y2⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,lt,lt_of_lt_of_le x1 y2,lt_of_lt_of_le y1 x2⟩

private def over {n} (P : Nat → state n) (t : Nat) := ((P t).1 ∩ (P t).2).card
private def totalArea {n} (k : Nat) (P : Nat → state n) := (range (k+1)).sum (fun t => over P t)

private theorem sort_intervals {n : Nat} {H : edges n} (orient : ∀ e ∈ H, e.1 < e.2)
    (hi : intervals H univ) : ∃ s : Schedule n, graph s = H := by
  classical
  obtain ⟨lo,top,ok,edges_iff⟩ := hi
  let tag (e : Fin n × Bool) := if e.2 then n+e.1.val else e.1.val
  let key (e : Fin n × Bool) := (if e.2 then top e.1 else lo e.1)*(2*n)+tag e
  have modkey (e : Fin n × Bool) : key e % (2*n) = tag e := by
    have h : tag e < 2*n := by have := e.1.isLt; unfold tag; split <;> omega
    unfold key
    rw [Nat.mul_comm (if e.2 then top e.1 else lo e.1) (2*n),Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  have inj : Function.Injective key := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    have eqt := congrArg (· % (2*n)) he
    simp only [modkey] at eqt
    have ha := a.isLt
    have hb := b.isLt
    cases i <;> cases j <;> simp [tag] at eqt ⊢ <;> first | exact Fin.ext eqt | omega
  let vals := Finset.univ.image key
  have length : vals.card = 2*n := by
    rw [show vals.card = (Finset.univ : Finset (Fin n × Bool)).card from Finset.card_image_of_injective _ inj]
    simp [Nat.mul_comm]
  let push : (Fin n × Bool) ≃ ↥vals := Equiv.ofBijective (fun e => (⟨key e,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : ↥vals)) (by
    constructor
    · intro a b eq; exact inj (congrArg Subtype.val eq)
    · intro v
      obtain ⟨e,_,he⟩ := Finset.mem_image.mp v.property
      exact ⟨e,Subtype.ext he⟩)
  let D := (vals.orderIsoOfFin length).symm
  let ev := push.trans D.toEquiv
  have cross (a b : Fin n) : ev (a,false) < ev (b,true) ↔ lo a ≤ top b := by
    change D (push (a,false)) < D (push (b,true)) ↔ _
    rw [D.lt_iff_lt]
    change key (a,false) < key (b,true) ↔ _
    simp only [key,tag,Bool.false_eq_true,ite_false,ite_true]
    have ha := a.isLt
    have hb := b.isLt
    constructor
    · intro he
      by_contra! bad
      have lb := Nat.mul_le_mul_right (2*n) (show top b+1 ≤ lo a by omega)
      rw [Nat.add_mul,one_mul] at lb
      omega
    · intro le
      have h := Nat.mul_le_mul_right (2*n) le
      omega
  let s : Schedule n := ⟨ev,fun v => (cross v v).mpr (ok _ (Finset.mem_univ _))⟩
  refine ⟨s,?_⟩
  ext ⟨a,b⟩
  change (a,b) ∈ Finset.univ.filter _ ↔ (a,b)∈H
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change (a<b ∧ ev (a,false)<ev (b,true) ∧ ev (b,false)<ev (a,true)) ↔ _
  rw [cross,cross]
  constructor
  · rintro ⟨lt,h⟩; exact (edges_iff a (Finset.mem_univ _) b (Finset.mem_univ _) lt).mpr h
  · intro h
    have lt := orient _ h
    exact ⟨lt,(edges_iff a (Finset.mem_univ _) b (Finset.mem_univ _) lt).mp h⟩

private theorem schedule_area {n : Nat} (s : Schedule n) :
    (Finset.range (2*n+1)).sum (fun t => (active s t).card) = n + 2*(graph s).card := by
  classical
  let visit (v : Fin n) (t : Nat) : Nat := if start s v<t ∧ t≤stop s v then 1 else 0
  let hit (x y : Fin n) := visit x (start s y)+visit x (stop s y)
  let diag (x y : Fin n) : Nat := if x=y then 1 else 0
  let edge (x y : Fin n) : Nat := if (x,y)∈graph s then 1 else 0
  have graphMem (x y : Fin n) : (x,y)∈graph s ↔ x<y ∧ meets s x y :=
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have ranges (x : Fin n) : start s x < stop s x := s.ordered x
  have ending : active s (2*n)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have bound := (s.event (v,true)).isLt
    have atEnd := (Finset.mem_filter.mp hv).2.2
    change 2*n≤(s.event (v,true)).val at atEnd
    omega
  have total : (Finset.range (2*n+1)).sum (fun t=>(active s t).card) = ∑ x,∑ y,hit x y := by
    rw [Finset.sum_range_succ,ending,Finset.card_empty,Nat.add_zero,
      ←Fin.sum_univ_eq_sum_range]
    calc
      ∑ t : Fin (2*n),(active s t.val).card = ∑ x : Fin n, ∑ t : Fin (2*n),visit x t.val := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        simp only [active,Finset.card_filter,visit]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        calc
          ∑ t : Fin (2*n), visit x t.val =
              ∑ e : Fin n × Bool, visit x (s.event e).val :=
            (Equiv.sum_comp s.event (fun t => visit x t.val)).symm
          _ = _ := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro y _
            simp [hit,start,stop,Nat.add_comm]
  have eqval {x y : Fin n} {b c : Bool} (h : (s.event (x,b)).val=(s.event (y,c)).val) : x=y :=
    congrArg Prod.fst (s.event.injective (Fin.ext h))
  have pair (x y : Fin n) : hit x y+hit y x =
      diag x y+diag x y+edge x y+edge x y+edge y x+edge y x := by
    by_cases h : x=y
    · subst y; simp [hit,visit,diag,edge,graphMem,ranges]
    · have aa : start s x≠start s y := fun e => h (eqval e)
      have ab : start s x≠stop s y := fun e => h (eqval e)
      have ba : stop s x≠start s y := fun e => h (eqval e)
      have bb : stop s x≠stop s y := fun e => h (eqval e)
      have rx := ranges x
      have ry := ranges y
      rcases lt_or_gt_of_ne h with less|less <;>
        simp [hit,visit,diag,edge,graphMem,meets,h,less,not_lt_of_gt less] <;> split_ifs <;> omega
  have dsum : ∑ x : Fin n,∑ y : Fin n,diag x y=n := by simp [diag]
  have esum : ∑ x : Fin n,∑ y : Fin n,edge x y=(graph s).card := by
    rw [←Fintype.sum_prod_type']
    simp [edge]
  have flip (f : Fin n→Fin n→Nat) : (∑ x,∑ y,f y x)=∑ x,∑ y,f x y := Finset.sum_comm
  have twice := congrArg (fun f : Fin n→Fin n→Nat => ∑ x, ∑ y, f x y)
    (funext fun x => funext (pair x))
  simp only [Finset.sum_add_distrib,flip hit,flip edge,dsum,esum] at twice
  omega

private theorem complete {n : Nat} (E : edges n) (L : vertices n)
    (color : ∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L)) (w A : Nat) :
    (∃ P : Nat → state n, walk E L (2*n) P ∧ totalArea (2*n) P ≤ A ∧
      ∀ t, t ≤ 2*n → over P t ≤ w) ↔
    ∃ H : edges n, E ⊆ H ∧ (∀ e ∈ H, e.1 < e.2) ∧ intervals H univ ∧
      n + 2*H.card ≤ A ∧ ∀ Q : vertices n,
      (∀ x ∈ Q, ∀ y ∈ Q, x < y → (x,y) ∈ H) → Q.card ≤ w := by
  classical
  constructor
  · rintro ⟨P,hw,ha,peak⟩
    obtain ⟨s,eq⟩ := extract_schedule hw
    have op (t) (ht : t ≤ 2*n) : over P t = (active s t).card := by rw [over,eq t ht,overlap_make]
    have ar : totalArea (2*n) P = n+2*(graph s).card := by
      unfold totalArea
      rw [← schedule_area]
      exact sum_congr rfl fun t ht => op t (by have := mem_range.mp ht; omega)
    refine ⟨graph s,recover_edges color hw s eq,(graph_props s).1,(graph_props s).2,by omega,?_⟩
    exact (clique_width s).mp (fun t ht => (op t ht) ▸ peak t ht)
  · rintro ⟨H,sub,ord,hi,ha,cl⟩
    obtain ⟨s,rfl⟩ := sort_intervals ord hi
    refine ⟨make s L,make_walk s (fun e he => (color e he).2) sub,?_,?_⟩
    · calc
        totalArea (2*n) (make s L) = (range (2*n+1)).sum (fun t => (active s t).card) :=
          sum_congr rfl (fun t _ => congrArg Finset.card (overlap_make s L t))
        _ = _ := schedule_area s
        _ ≤ A := ha
    · simpa only [over,overlap_make] using (clique_width s).mpr cl

private theorem normalizeDiff {α : Type*} [d : DecidableEq α] (x y : Finset α) :
    x \ y = (letI : DecidableEq α := fun a b => Classical.propDecidable (a=b); x \ y) := by
  have he : d = (fun a b : α => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst d
  rfl

private theorem normalizeUnion {α : Type*} [d : DecidableEq α] (x y : Finset α) :
    x ∪ y = (letI : DecidableEq α := fun a b => Classical.propDecidable (a=b); x ∪ y) := by
  have he : d = (fun a b : α => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst d
  rfl

private theorem normalizeInter {α : Type*} [d : DecidableEq α] (x y : Finset α) :
    x ∩ y = (letI : DecidableEq α := fun a b => Classical.propDecidable (a=b); x ∩ y) := by
  have he : d = (fun a b : α => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst d
  rfl

end PEqualNP.Outside.L_lib_3050

open PEqualNP.Outside.L_lib_3050 in
theorem PEqualNP.Outside.L_lib_3050 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let V := Fin n
  let U := (Finset.univ : Finset V)
  ∀ (E : Finset (V × V)) (L : Finset V),
    let cover := fun (C : Finset V) => ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C
    let dist := fun (S T : Finset V) => (S \ T).card + (T \ S).card
    let walk := fun (k : Nat) (P : Nat → Finset V × Finset V) =>
      P 0 = (L, U \ L) ∧ P k = (U \ L, L) ∧
      (∀ t : Nat, t ≤ k → cover (P t).1 ∧ cover (P t).2 ∧ (P t).1 ∪ (P t).2 = U) ∧
      ∀ t : Nat, t < k →
        dist (P t).1 (P (t+1)).1 + dist (P t).2 (P (t+1)).2 = 1
    let overlap := fun (P : Nat → Finset V × Finset V) (t : Nat) =>
      ((P t).1 ∩ (P t).2).card
    let area := fun (k : Nat) (P : Nat → Finset V × Finset V) =>
      (Finset.range (k+1)).sum (overlap P)
    let intervals := fun (H : Finset (V × V)) (S : Finset V) =>
      ∃ lo hi : V → Nat, (∀ v ∈ S, lo v ≤ hi v) ∧
        ∀ x ∈ S, ∀ y ∈ S, x < y →
          ((x,y) ∈ H ↔ lo x ≤ hi y ∧ lo y ≤ hi x)
    (∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L)) →
    ∀ w A : Nat,
      ((∃ P : Nat → Finset V × Finset V, walk (2*n) P ∧ area (2*n) P ≤ A ∧
        ∀ t : Nat, t ≤ 2*n → overlap P t ≤ w) ↔
      ∃ H : Finset (V × V), E ⊆ H ∧ (∀ e ∈ H, e.1 < e.2) ∧ intervals H U ∧
        n + 2*H.card ≤ A ∧ ∀ Q : Finset V,
          (∀ x ∈ Q, ∀ y ∈ Q, x < y → (x,y) ∈ H) → Q.card ≤ w) := by
  intro n V U E L coverL distL walkL overlapL areaL intervalsL orient w A
  simpa only [normalizeDiff,normalizeUnion,normalizeInter,V,walkL,coverL,distL,overlapL,areaL,intervalsL,U,walk,cover,dist,totalArea,over,intervals] using complete E L orient w A
