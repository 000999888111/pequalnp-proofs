import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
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

namespace PEqualNP.Outside.L_lib_3051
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
private lemma overlap_make {n} (s : Schedule n) (L : vertices n) (t : Nat) :
    (make s L t).1 ∩ (make s L t).2 = active s t := by
  classical
  ext v
  by_cases hv : v ∈ L <;> simp [make,mem_picked,active,hv,and_comm]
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


private def costs {n : Nat} (E : edges n) (L : vertices n) : Set Nat :=
  {A | ∃ k : Nat, ∃ P : Nat → state n, walk E L k P ∧ A=totalArea k P}
private theorem upperCost {n : Nat} {E H : edges n} {L : vertices n}
    (cols : ∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L)) (sub : E ⊆ H)
    (ord : ∀ e ∈ H, e.1 < e.2) (hi : intervals H univ) : n+2*H.card ∈ costs E L := by
  classical
  obtain ⟨s,rfl⟩ := sort_intervals ord hi
  refine ⟨2*n,make s L,make_walk s (fun e h => (cols e h).2) sub,?_⟩
  calc
    n+2*(graph s).card = _ := (schedule_area s).symm
    _ = totalArea (2*n) (make s L) :=
      sum_congr rfl (fun t _ => (congrArg Finset.card (overlap_make s L t)).symm)

private noncomputable def enters (k : Nat) (p : Nat → Prop) : Finset Nat := by
  classical exact (range k).filter (fun t => ¬p t ∧ p (t+1))
private noncomputable def runs (k : Nat) (p : Nat → Prop) : Nat := (enters k p).card
private structure Trail (n k : Nat) where
  stage : Nat → Fin n → Nat
  atStart : ∀ v, stage 0 v=0
  atEnd : ∀ v, stage k v=2
  value : ∀ t, t≤k → ∀ v, stage t v ≤ 2
  step : ∀ t, t<k → ∃ v, (stage t v + 1 = stage (t+1) v ∨ stage (t+1) v + 1 = stage t v) ∧
    ∀ x, x≠v → stage t x = stage (t+1) x
private noncomputable def awake {n k : Nat} (R : Trail n k) (t : Nat) : vertices n := by
  classical exact univ.filter (fun v => R.stage t v=1)
private noncomputable def coGraph {n k : Nat} (R : Trail n k) : edges n := by
  classical exact univ.filter (fun e => e.1 < e.2 ∧ ∃ t, t≤k ∧ R.stage t e.1=1 ∧ R.stage t e.2=1)
private def compatible {n k : Nat} (R : Trail n k) (E : edges n) :=
  ∀ e ∈ E, ∀ t, t≤k → ¬(R.stage t e.1=0 ∧ R.stage t e.2=2) ∧ ¬(R.stage t e.2=0 ∧ R.stage t e.1=2)
private noncomputable def multi {n k : Nat} (R : Trail n k) : vertices n := by
  classical exact univ.filter (fun v => 2 ≤ runs k (fun t => R.stage t v=1))

private lemma enters_iff (k : Nat) (p : Nat → Prop) (t : Nat) : t ∈ enters k p ↔ t<k ∧ ¬p t ∧ p (t+1) := by
  classical simp [enters]

private def phase {n : Nat} (L : vertices n) (p : state n) (v : Fin n) : Nat :=
  if v ∈ L then (if v ∈ p.2 then (if v ∈ p.1 then 1 else 2) else 0)
  else (if v ∈ p.1 then (if v ∈ p.2 then 1 else 2) else 0)
private lemma phase_eq_one {n} (L : vertices n) (p : state n) (v : Fin n) :
    phase L p v=1 ↔ v∈p.1 ∩ p.2 := by
  by_cases a : v ∈ L <;> by_cases b : v∈p.1 <;> by_cases c : v∈p.2 <;> simp [phase,a,b,c]
private lemma phase_step {n} (L : vertices n) (p q : state n) (z : atom n)
    (up : p.1 ∪ p.2=univ) (uq : q.1 ∪ q.2=univ) (eq : changes p q={z}) :
    (phase L p z.1+1=phase L q z.1 ∨ phase L q z.1+1=phase L p z.1) ∧
    ∀ x, x≠z.1 → phase L p x=phase L q x := by
  classical
  have ht (i : atom n) : flip (slot p i) (slot q i) ↔ i=z := by rw [←changes_iff,eq,mem_singleton]
  have same (i : atom n) (h : i ≠ z) : slot p i ↔ slot q i := by
    by_contra hs
    exact h ((ht i).mp hs)
  have both (v : Fin n) : (v ∈ p.1 ∨ v ∈ p.2) ∧ (v ∈ q.1 ∨ v ∈ q.2) :=
    ⟨mem_union.mp (up ▸ mem_univ v),mem_union.mp (uq ▸ mem_univ v)⟩
  constructor
  · obtain ⟨v,b⟩ := z
    have change := (ht (v,b)).mpr rfl
    have other := same (v,!b) (by cases b <;> simp)
    obtain ⟨w,y⟩ := both v
    cases b <;> by_cases a : v∈L <;> by_cases p1 : v∈p.1 <;> by_cases p2 : v∈p.2 <;>
      by_cases q1 : v∈q.1 <;> by_cases q2 : v∈q.2 <;> simp [phase,flip,slot,a,p1,p2,q1,q2] at *
  · intro x hx
    have h1 := same (x,false) (fun h => hx (congrArg Prod.fst h))
    have h2 := same (x,true) (fun h => hx (congrArg Prod.fst h))
    simp only [slot,Bool.false_eq_true,ite_false,ite_true] at h1 h2
    simp only [phase,h1,h2]

private theorem walk_to_trail {n k : Nat} {E : edges n} {L : vertices n} {P : Nat → state n}
    (col : ∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L)) (hw : walk E L k P) :
    ∃ R : Trail n k, compatible R E ∧ ∀ t, over P t=(awake R t).card := by
  classical
  obtain ⟨h0,hk,covers,ones⟩ := hw
  let R : Trail n k := {
    stage := fun t => phase L (P t)
    atStart := fun v => by rw [h0]; by_cases hv : v∈L <;> simp [phase,hv]
    atEnd := fun v => by rw [hk]; by_cases hv : v∈L <;> simp [phase,hv]
    value := fun t _ v => by unfold phase; split_ifs <;> decide
    step := fun t ht => by
      obtain ⟨z,eq⟩ := card_eq_one.mp ((changes_card _ _).trans (ones t ht))
      exact ⟨z.1,phase_step L _ _ z (covers t (by omega)).2.2 (covers (t+1) (by omega)).2.2 eq⟩ }
  refine ⟨R,?_,?_⟩
  · intro e he t ht
    have fg := (col e he).2
    obtain ⟨h1,h2,_⟩ := covers t ht
    have aa := h1 e he
    have bb := h2 e he
    change ¬(phase L (P t) e.1=0 ∧ phase L (P t) e.2=2) ∧ ¬(phase L (P t) e.2=0 ∧ phase L (P t) e.1=2)
    by_cases a : e.1∈L <;> by_cases b : e.2∈L <;> by_cases c : e.1∈(P t).1 <;> by_cases d : e.1∈(P t).2 <;>
      by_cases f : e.2∈(P t).1 <;> by_cases g : e.2∈(P t).2 <;> simp [phase,a,b,c,d,f,g] at *
  · intro t
    apply congrArg Finset.card
    ext v
    exact (phase_eq_one L (P t) v).symm.trans (by simp [awake,R])

private structure Pulse {n k : Nat} (R : Trail n k) (v : Fin n) where
  lo : Nat
  hi : Nat
  bound : hi ≤ k
  span : lo+1 < hi
  zeroAt : R.stage lo v=0
  twoAt : R.stage hi v=2
  before : ∀ t, t < hi → R.stage t v ≠ 2
  within : ∀ t, lo < t → t < hi → R.stage t v=1
private lemma trail_jump {n k : Nat} (R : Trail n k) (v : Fin n) {t : Nat} (ht : t<k) :
    R.stage t v ≤ R.stage (t+1) v + 1 ∧ R.stage (t+1) v ≤ R.stage t v + 1 := by
  obtain ⟨x,ch,rest⟩ := R.step t ht
  by_cases hv : v=x
  · subst v; omega
  · rw [rest v hv]; omega
private noncomputable def pulse {n k : Nat} (R : Trail n k) (v : Fin n) : Pulse R v := by
  classical
  let h : ∃ t, R.stage t v=2 := ⟨k,R.atEnd v⟩
  let hi := Nat.find h
  have hy : R.stage hi v=2 := Nat.find_spec h
  have byK : hi≤k := Nat.find_min' h (R.atEnd v)
  have first (t : Nat) (lt : t<hi) : R.stage t v ≠ 2 := fun p => (not_le_of_gt lt) (Nat.find_min' h p)
  let lo := Nat.findGreatest (fun t => R.stage t v=0) hi
  have l0 : R.stage lo v=0 := Nat.findGreatest_spec (P:=fun t => R.stage t v=0) (Nat.zero_le hi) (R.atStart v)
  have ll : lo≤hi := Nat.findGreatest_le _
  have lne : lo ≠ hi := fun eq => by rw [eq,hy] at l0; contradiction
  have gap : lo+1 < hi := by
    have z := trail_jump R v (t:=lo) (by omega)
    by_contra hh
    have eq : lo+1=hi := by omega
    rw [eq,hy,l0] at z
    omega
  refine ⟨lo,hi,byK,gap,l0,hy,first,?_⟩
  intro t lt ht
  have v2 := first t ht
  have v0 : R.stage t v ≠ 0 := fun p => (not_le_of_gt lt) (Nat.le_findGreatest (le_of_lt ht) p)
  have val := R.value t (by omega) v
  omega
private lemma find_entry (p : Nat → Prop) {a b : Nat} (ab : a≤b) (aa : ¬p a) (bb : p b) :
    ∃ u, a≤u ∧ u<b ∧ ¬p u ∧ p (u+1) := by
  classical
  induction b, ab using Nat.le_induction with
  | base => exact False.elim (aa bb)
  | succ b hab ih =>
    by_cases h : p b
    · obtain ⟨u,hu,hh,hn,hp⟩ := ih h
      exact ⟨u,hu,by omega,hn,hp⟩
    · exact ⟨b,hab,by omega,h,bb⟩
private lemma pulse_entry {n k : Nat} (R : Trail n k) (v : Fin n) (p : Pulse R v) :
    p.lo ∈ enters k (fun t => R.stage t v=1) := by
  classical
  have gap := p.span
  have bound := p.bound
  exact (enters_iff _ _ _).mpr ⟨by omega,by rw [p.zeroAt]; decide,p.within _ (by omega) gap⟩
private lemma pulse_simple {n k : Nat} (R : Trail n k) (v : Fin n) (p : Pulse R v) (simple : v ∉ multi R) :
    (∀ t, t≤p.lo → R.stage t v=0) ∧ (∀ t, p.hi≤t → t≤k → R.stage t v=2) := by
  classical
  have bound := p.bound
  have span := p.span
  have cnt : (enters k (fun t => R.stage t v=1)).card ≤ 1 := by
    have : ¬2 ≤ runs k (fun t => R.stage t v=1) := fun h => simple (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold runs at this; omega
  have only (u : Nat) (hu : u<k) (h0 : R.stage u v ≠ 1) (h1 : R.stage (u+1) v=1) : u=p.lo :=
    Finset.card_le_one.mp cnt u ((enters_iff _ _ _).mpr ⟨hu,h0,h1⟩) _ (pulse_entry R v p)
  constructor
  · intro t ht
    have hne := p.before t (by omega)
    have val := R.value t (by omega) v
    by_contra h
    have one : R.stage t v=1 := by omega
    obtain ⟨u,_,hu,hn,hp⟩ := find_entry (fun j => R.stage j v=1) (Nat.zero_le t) (by rw [R.atStart]; decide) one
    have eq := only u (by omega) hn hp
    omega
  · intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => p.twoAt
    | succ j hprev ih =>
      intro hj
      have prev := ih (by omega)
      have jump := trail_jump R v (t:=j) (by omega)
      have val := R.value (j+1) hj v
      by_contra hnew
      have one : R.stage (j+1) v=1 := by omega
      have eq := only j (by omega) (by omega) one
      omega

private lemma other_stable {n k : Nat} (R : Trail n k) {t : Nat} (ht : t<k) {x y : Fin n}
    (cx : R.stage t x≠R.stage (t+1) x) (xy : x≠y) : R.stage t y=R.stage (t+1) y := by
  obtain ⟨u,_,rest⟩ := R.step t ht
  have xu : x=u := by by_contra h; exact cx (rest x h)
  exact rest y (by rw [←xu]; exact xy.symm)
private lemma along_edge {n k : Nat} (R : Trail n k) {x y : Fin n} (xy : x≠y)
    (c : ∀ t, t≤k → ¬(R.stage t y=0 ∧ R.stage t x=2))
    (p : Pulse R x) (q : Pulse R y) (earlier : p.hi≤q.hi) :
    ∃ t, t≤k ∧ R.stage t x=1 ∧ R.stage t y=1 := by
  have h1 := p.span
  have hb := p.bound
  let t := p.hi-1
  have step : t+1=p.hi := by dsimp [t]; omega
  have bt : t<p.hi := by omega
  have x1 : R.stage t x=1 := p.within t (by dsimp [t]; omega) bt
  have x2 : R.stage (t+1) x=2 := step ▸ p.twoAt
  have eq := other_stable R (t:=t) (by omega) (x:=x) (y:=y) (by omega) xy
  have bad := c p.hi hb
  have y0 : R.stage p.hi y ≠ 0 := fun h => bad ⟨h,p.twoAt⟩
  have y2 := q.before t (by omega)
  have val := R.value t (by omega) y
  rw [step] at eq
  exact ⟨t,by omega,x1,by omega⟩
private lemma edges_co {n k : Nat} {E : edges n} (R : Trail n k) (cc : compatible R E)
    (orient : ∀ e ∈ E, e.1 < e.2) : E ⊆ coGraph R := by
  classical
  intro e he
  have lt := orient e he
  refine mem_filter.mpr ⟨mem_univ _,lt,?_⟩
  let p := pulse R e.1
  let q := pulse R e.2
  rcases le_total p.hi q.hi with h|h
  · exact along_edge R (ne_of_lt lt) (fun t ht => (cc e he t ht).2) p q h
  · obtain ⟨t,b,a,c⟩ := along_edge R (ne_of_lt lt).symm (fun t ht => (cc e he t ht).1) q p h
    exact ⟨t,b,c,a⟩
private lemma pulses_meet {n k : Nat} (R : Trail n k) {x y : Fin n} (xy : x≠y)
    (cc : ∀ t, t≤k → ¬(R.stage t x=0 ∧ R.stage t y=2))
    (p : Pulse R x) (q : Pulse R y) (one : x∉multi R ∨ y∉multi R) : p.lo+1<q.hi := by
  have yp := q.span
  have xb := p.bound
  have yb := q.bound
  have xp := p.span
  by_contra bad
  by_cases h : q.hi≤p.lo
  · rcases one with h1|h2
    · exact cc q.hi yb ⟨(pulse_simple R x p h1).1 _ h,q.twoAt⟩
    · exact cc p.lo (by omega) ⟨p.zeroAt,(pulse_simple R y q h2).2 _ h (by omega)⟩
  · have key : p.lo+1=q.hi := by omega
    have a := p.zeroAt
    have b := p.within (p.lo+1) (by omega) xp
    have c := q.within p.lo (by omega) (by omega)
    have d : R.stage (p.lo+1) y=2 := key ▸ q.twoAt
    have eq := other_stable R (t:=p.lo) (by omega) (x:=x) (y:=y) (by omega) xy
    omega
private lemma obstruction_witness {n k : Nat} {E : edges n} (R : Trail n k) (cc : compatible R E)
    (S : vertices n) (bad : ¬ intervals E S) :
    (∃ e ∈ coGraph R \ E, e.1∈S ∧ e.2∈S) ∨
    (∃ x ∈ S, x∈multi R ∧ ∃ y ∈ S, y∈multi R ∧ x≠y) := by
  classical
  by_contra hh
  have noE := (not_or.mp hh).1
  have noV := (not_or.mp hh).2
  apply bad
  let p := pulse R
  refine ⟨fun x => (p x).lo+1,fun x => (p x).hi-1,?_,?_⟩
  · intro x _
    change (p x).lo+1 ≤ (p x).hi-1
    have := (p x).span
    omega
  · intro x xs y ys lt
    have xy := ne_of_lt lt
    change (x,y) ∈ E ↔ ((p x).lo+1≤(p y).hi-1 ∧ (p y).lo+1≤(p x).hi-1)
    constructor
    · intro he
      have one : x ∉ multi R ∨ y ∉ multi R := by
        by_contra! hh
        exact noV ⟨x,xs,hh.1,y,ys,hh.2,xy⟩
      have a := pulses_meet R xy (fun t ht => (cc _ he t ht).1) (p x) (p y) one
      have b := pulses_meet R xy.symm (fun t ht => (cc _ he t ht).2) (p y) (p x) one.symm
      omega
    · rintro ⟨h1,h2⟩
      by_contra he
      let z := max ((p x).lo+1) ((p y).lo+1)
      have a := (p x).span
      have b := (p y).span
      have c := (p x).bound
      have co : (x,y) ∈ coGraph R := mem_filter.mpr ⟨mem_univ _,lt,z,by dsimp [z]; omega,
        (p x).within z (by dsimp [z]; omega) (by dsimp [z]; omega),
        (p y).within z (by dsimp [z]; omega) (by dsimp [z]; omega)⟩
      exact noE ⟨(x,y),mem_sdiff.mpr ⟨co,he⟩,xs,ys⟩

private theorem awake_change {n k : Nat} (R : Trail n k) (t : Nat) (ht : t<k) :
    (∃ v, v∉awake R t ∧ awake R (t+1)=insert v (awake R t)) ∨
    (∃ v, v∉awake R (t+1) ∧ awake R t=insert v (awake R (t+1))) := by
  classical
  obtain ⟨v,hv,other⟩ := R.step t ht
  have b0 := R.value t (by omega) v
  have b1 := R.value (t+1) (by omega) v
  have flip : (R.stage t v≠1 ∧ R.stage (t+1) v=1) ∨ (R.stage (t+1) v≠1 ∧ R.stage t v=1) := by omega
  rcases flip with ⟨off,on⟩|⟨off,on⟩
  · left; refine ⟨v,by simp [awake,off],?_⟩
    ext u; by_cases e : u=v <;> simp [awake,e,on,other]
  · right; refine ⟨v,by simp [awake,off],?_⟩
    ext u; by_cases e : u=v <;> simp [awake,e,on,other]

private theorem squareEntries {n k : Nat} (R : Trail n k) :
    (∑ t ∈ range k, (((awake R (t+1)) ×ˢ (awake R (t+1))) \ ((awake R t) ×ˢ (awake R t))).card)
    = ∑ t ∈ range (k+1), (awake R t).card := by
  classical
  let cnt := fun t => (awake R t).card
  let new := fun t => (((awake R (t+1)) ×ˢ (awake R (t+1))) \ ((awake R t) ×ˢ (awake R t))).card
  have zero : cnt 0=0 := by simp [cnt,awake,R.atStart]
  have last : cnt k=0 := by simp [cnt,awake,R.atEnd]
  have step (t : Nat) (ht : t<k) : 2*new t + (cnt t)^2 = cnt (t+1)+(cnt (t+1))^2+cnt t := by
    rcases awake_change R t ht with ⟨v,hv,eq⟩|⟨v,hv,eq⟩
    · have sub : (awake R t) ×ˢ (awake R t) ⊆ (awake R (t+1)) ×ˢ (awake R (t+1)) := by
        rw [eq]; exact Finset.product_subset_product (subset_insert ..) (subset_insert ..)
      have a : cnt (t+1)=cnt t+1 := by simp [cnt,eq,hv]
      have s := Finset.card_sdiff_add_card_eq_card sub
      change new t + _ = _ at s
      simp only [Finset.card_product] at s
      change new t + cnt t * cnt t = cnt (t+1)*cnt (t+1) at s
      rw [a] at *
      nlinarith
    · have sub : (awake R (t+1)) ×ˢ (awake R (t+1)) ⊆ (awake R t) ×ˢ (awake R t) := by
        rw [eq]; exact Finset.product_subset_product (subset_insert ..) (subset_insert ..)
      have a : cnt t=cnt (t+1)+1 := by simp [cnt,eq,hv]
      have z : new t=0 := by simp [new,Finset.sdiff_eq_empty_iff_subset.mpr sub]
      rw [a,z]; ring
  have accum (j : Nat) (hj : j≤k) : 2*(∑ t ∈ range j,new t)+cnt j =
       2*(∑ t ∈ range j,cnt (t+1))+(cnt j)^2 := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      have a := ih (by omega)
      have b := step j (by omega)
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      omega
  have res := accum k le_rfl
  rw [last] at res
  change (∑ t ∈ range k,new t) = ∑ t ∈ range (k+1),cnt t
  rw [Finset.sum_range_succ',zero,Nat.add_zero]
  omega

private theorem firstEntry (k : Nat) (p : Nat → Prop) (init : ¬p 0)
    (existsP : ∃ t, t≤k ∧ p t) : 0<runs k p := by
  classical
  let j := Nat.find existsP
  have hj : j≤k ∧ p j := Nat.find_spec existsP
  have nz : j ≠ 0 := fun h => init (h ▸ hj.2)
  have prev : ¬p (j-1) := fun h => (Nat.find_min existsP (show j-1<j by omega)) ⟨by omega,h⟩
  apply Finset.card_pos.mpr
  exact ⟨j-1,(enters_iff ..).mpr ⟨by omega,prev,by simpa [Nat.sub_add_cancel (by omega : 1≤j)] using hj.2⟩⟩

private theorem trail_area {n k : Nat} (R : Trail n k) :
    n + (multi R).card + 2*(coGraph R).card ≤ ∑ t ∈ range (k+1), (awake R t).card := by
  classical
  let score (e : Fin n × Fin n) := runs k (fun t => R.stage t e.1=1 ∧ R.stage t e.2=1)
  let weight (e : Fin n × Fin n) :=
    (if e.1=e.2 then 1 + (if e.1∈multi R then 1 else 0) else 0)
      + (if e∈coGraph R then 1 else 0) + (if (e.2,e.1)∈coGraph R then 1 else 0)
  have point (e : Fin n × Fin n) : weight e ≤ score e := by
    obtain ⟨a,b⟩ := e
    by_cases eq : a=b
    · subst b
      have no : (a,a)∉coGraph R := by simp [coGraph]
      have ss : score (a,a)=runs k (fun t => R.stage t a=1) := by simp [score]
      have positive : 0<runs k (fun t => R.stage t a=1) := Finset.card_pos.mpr ⟨_,pulse_entry R a (pulse R a)⟩
      by_cases m : a∈multi R
      · have h := (Finset.mem_filter.mp m).2
        simpa [weight,no,m,ss] using h
      · simpa [weight,no,m,ss] using (Nat.succ_le_of_lt positive)
    · have positive {a b : Fin n} (h : (a,b)∈coGraph R) : 0<score (a,b) :=
        firstEntry k _ (by simp [R.atStart]) (Finset.mem_filter.mp h).2.2
      by_cases ab : (a,b)∈coGraph R
      · have ba : (b,a)∉coGraph R := fun e => (lt_asymm (Finset.mem_filter.mp ab).2.1 (Finset.mem_filter.mp e).2.1)
        simpa [weight,eq,ab,ba] using (Nat.succ_le_of_lt (positive ab))
      · by_cases ba : (b,a)∈coGraph R
        · have symm : score (b,a)=score (a,b) := by simp [score,and_comm]
          simpa [weight,eq,ab,ba,symm] using (Nat.succ_le_of_lt (positive ba))
        · simp [weight,eq,ab,ba]
  have total : ∑ e, score e = ∑ t ∈ range (k+1),(awake R t).card := by
    rw [←squareEntries]
    simp only [score,runs,enters,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [←Finset.card_filter]
    congr 1
    ext ⟨a,b⟩
    simp [awake,and_comm,and_left_comm,and_assoc]
  have bound := Finset.sum_le_sum (s:=univ) (fun e _ => point e)
  rw [total] at bound
  have swapped : (∑ e : Fin n × Fin n, if (e.2,e.1)∈coGraph R then 1 else 0) = (coGraph R).card := by
    rw [←Finset.card_filter]
    apply Finset.card_bij (fun e _ => (e.2,e.1))
    · intro e he; exact (Finset.mem_filter.mp he).2
    · intro a _ b _ eq; exact Prod.swap_injective eq
    · intro e he; exact ⟨(e.2,e.1),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have straightforward : (∑ e : Fin n × Fin n, if e∈coGraph R then 1 else 0) = (coGraph R).card := by
    rw [←Finset.card_filter]; congr 1; ext; simp
  have diagonal : (∑ e : Fin n × Fin n, if e.1=e.2 then 1+(if e.1∈multi R then 1 else 0) else 0) = n+(multi R).card := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_add_distrib]
  simp only [weight,Finset.sum_add_distrib,swapped,straightforward,diagonal] at bound
  omega

private lemma pack_charges {n k : Nat} (R : Trail n k) (E : edges n) (D : Finset (vertices n))
    (witness : ∀ S ∈ D, (∃ e ∈ coGraph R \ E, e.1∈S ∧ e.2∈S) ∨
      (∃ x ∈ S, x∈multi R ∧ ∃ y ∈ S, y∈multi R ∧ x≠y))
    (sep : ∀ S ∈ D, ∀ T ∈ D, S ≠ T → Disjoint S T) :
    2*D.card ≤ (multi R).card + 2*(coGraph R \ E).card := by
  classical
  let V (S : vertices n) := S ∩ multi R
  let F (S : vertices n) := (coGraph R \ E).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)
  have charge (S) (hS : S ∈ D) : 2 ≤ (V S).card+2*(F S).card := by
    rcases witness S hS with ⟨e,he,h1,h2⟩|⟨x,hx,hv,y,hy,hw,ne⟩
    · have pos := card_pos.mpr (show (F S).Nonempty from ⟨e,mem_filter.mpr ⟨he,h1,h2⟩⟩)
      omega
    · have a : x ∈ V S := mem_inter.mpr ⟨hx,hv⟩
      have b : y ∈ V S := mem_inter.mpr ⟨hy,hw⟩
      have h : ¬(V S).card≤1 := fun hl => ne (card_le_one.mp hl x a y b)
      omega
  have d1 : (D : Set (vertices n)).PairwiseDisjoint V := by
    intro s hs t ht ne
    exact Finset.disjoint_left.mpr (fun _ hv hw => Finset.disjoint_left.mp (sep s hs t ht ne) (mem_inter.mp hv).1 (mem_inter.mp hw).1)
  have d2 : (D : Set (vertices n)).PairwiseDisjoint F := by
    intro s hs t ht ne
    exact Finset.disjoint_left.mpr (fun _ hv hw => Finset.disjoint_left.mp (sep s hs t ht ne) (mem_filter.mp hv).2.1 (mem_filter.mp hw).2.1)
  have bv : (∑ S ∈ D, (V S).card) ≤ (multi R).card := by
    rw [←card_biUnion d1]
    apply card_le_card
    intro x hx
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp ht).2
  have bf : (∑ S ∈ D, (F S).card) ≤ (coGraph R \ E).card := by
    rw [←card_biUnion d2]
    apply card_le_card
    intro e he
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp he
    exact (mem_filter.mp ht).1
  calc
    2*D.card = ∑ _ ∈ D, (2 : Nat) := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum charge
    _ ≤ _ := by rw [sum_add_distrib,←mul_sum]; omega

private theorem obstruct_lower {n : Nat} {E : edges n} {L : vertices n}
    (cols : ∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L))
    (D : Finset (vertices n)) (bad : ∀ S ∈ D, ¬intervals E S)
    (sep : ∀ S ∈ D, ∀ T ∈ D, S ≠ T → Disjoint S T)
    {A : Nat} (hA : A ∈ costs E L) : n+2*E.card+2*D.card ≤ A := by
  classical
  obtain ⟨k,P,hw,rfl⟩ := hA
  obtain ⟨R,cc,awakeP⟩ := walk_to_trail cols hw
  have portion := pack_charges R E D (fun S h => obstruction_witness R cc S (bad S h)) sep
  have whole := trail_area R
  have contain := edges_co R cc (fun e he => (cols e he).1)
  have excess := card_sdiff_of_subset contain
  have size := card_le_card contain
  have ar : totalArea k P = ∑ t ∈ range (k+1), (awake R t).card := sum_congr rfl (fun t _ => awakeP t)
  omega
private theorem cost_iff_interval {n : Nat} {E : edges n} {L : vertices n}
    (cols : ∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L)) :
    IsLeast (costs E L) (n+2*E.card) ↔ intervals E univ := by
  classical
  constructor
  · intro h
    by_contra bad
    have lower := obstruct_lower cols ({univ} : Finset (vertices n)) (by simpa using bad)
      (by intro S hs T ht ne; exact (ne ((mem_singleton.mp hs).trans (mem_singleton.mp ht).symm)).elim) h.1
    simp only [card_singleton] at lower
    omega
  · intro hi
    refine ⟨upperCost cols (by exact Subset.rfl) (fun e he => (cols e he).1) hi,?_⟩
    intro A ha
    simpa using obstruct_lower cols (∅ : Finset (vertices n)) (by simp) (by simp) ha

private def squareEdges : Finset (Fin 4 × Fin 4) :=
  univ.filter (fun e => e.1<e.2 ∧ e.1.val % 2≠e.2.val % 2)
private def squareFill : Finset (Fin 4 × Fin 4) :=
  insert (1,3) squareEdges

private theorem squares_least {n : Nat} {E : edges n} {L : vertices n}
    (cols : ∀ e ∈ E, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L)) (t : Nat) (ht : 4*t ≤ n)
    (eq : E = univ.filter (fun e => e.1 < e.2 ∧ e.2.val < 4*t ∧ e.1.val/4=e.2.val/4 ∧ e.1.val % 2≠e.2.val % 2)) :
    IsLeast (costs E L) (n+10*t) := by
  classical
  let v (i : Fin t) (a : Fin 4) : Fin n := ⟨4*i.val+a.val,by have := i.isLt; have := a.isLt; omega⟩
  have inj {i j : Fin t} {a b : Fin 4} (e : v i a=v j b) : i=j ∧ a=b := by
    have he := congrArg Fin.val e
    change 4*i.val+a.val=4*j.val+b.val at he
    have := a.isLt; have := b.isLt
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  let lift (F : Finset (Fin 4 × Fin 4)) := ((univ : Finset (Fin t)) ×ˢ F).image
    (fun z => (v z.1 z.2.1,v z.1 z.2.2))
  have count (F : Finset (Fin 4 × Fin 4)) : (lift F).card=t*F.card := by
    have one : Function.Injective (fun z : Fin t × (Fin 4 × Fin 4) => (v z.1 z.2.1,v z.1 z.2.2)) := by
      rintro ⟨i,a,b⟩ ⟨j,c,d⟩ e
      obtain ⟨rfl,rfl⟩ := inj (congrArg Prod.fst e)
      have eqb := (inj (congrArg Prod.snd e)).2
      cases eqb; rfl
    simp [lift,Finset.card_image_of_injective _ one]
  let res (x : Fin n) : Fin 4 := ⟨x.val % 4,by omega⟩
  have liftmem (F : Finset (Fin 4 × Fin 4)) (x y : Fin n) :
      (x,y)∈lift F ↔ y.val<4*t ∧ x.val/4=y.val/4 ∧ (res x,res y)∈F := by
    constructor
    · intro h
      obtain ⟨⟨i,a,b⟩,mem,he⟩ := Finset.mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have hres (z : Fin 4) : res (v i z)=z := by apply Fin.ext; change (4*i.val+z.val)%4=z.val; have := z.isLt; omega
      have hi := i.isLt; have ha := a.isLt; have hb := b.isLt
      refine ⟨by change 4*i.val+b.val<4*t; omega,by change (4*i.val+a.val)/4=(4*i.val+b.val)/4; omega,?_⟩
      simpa only [hres] using (Finset.mem_product.mp mem).2
    · rintro ⟨bound,same,hf⟩
      let i : Fin t := ⟨y.val/4,by omega⟩
      have hx : v i (res x)=x := by apply Fin.ext; change 4*(y.val/4)+x.val % 4=x.val; omega
      have hy : v i (res y)=y := by apply Fin.ext; change 4*(y.val/4)+y.val % 4=y.val; omega
      exact Finset.mem_image.mpr ⟨(i,res x,res y),Finset.mem_product.mpr ⟨mem_univ _,hf⟩,Prod.ext hx hy⟩
  have orig : E=lift squareEdges := by
    ext ⟨x,y⟩
    rw [eq,liftmem]
    simp only [squareEdges,mem_filter,mem_univ,true_and,Fin.lt_def,res]
    omega
  let H := lift squareFill
  have Ec : E.card=4*t := by rw [orig,count,show squareEdges.card=4 by decide,Nat.mul_comm]
  have Hc : H.card=5*t := by rw [show H=lift squareFill from rfl,count,show squareFill.card=5 by decide,Nat.mul_comm]
  have sub : E ⊆ H := by
    rintro ⟨x,y⟩ m
    rw [orig,liftmem] at m
    exact (liftmem _ _ _).mpr ⟨m.1,m.2.1,Finset.mem_insert_of_mem m.2.2⟩
  let lo (x : Fin n) := if x.val<4*t ∧ x.val % 2=1 then 4*(x.val/4) else x.val
  let top (x : Fin n) := if x.val<4*t ∧ x.val % 2=1 then 4*(x.val/4)+2 else x.val
  have rep (x y : Fin n) : (x,y)∈H ↔ x<y ∧ lo x≤top y ∧ lo y≤top x := by
    rw [show H=lift squareFill from rfl,liftmem]
    simp only [squareFill,squareEdges,mem_insert,Prod.mk.injEq,mem_filter,mem_univ,true_and,
      Fin.ext_iff,Fin.lt_def,res,lo,top,Fin.val_one,show (3:Fin 4).val=3 by decide]
    split_ifs <;> omega
  have hi : intervals H univ := by
    refine ⟨lo,top,?_,?_⟩
    · intro x _; dsimp [lo,top]; split <;> omega
    · intro x _ y _ lt; simp only [rep,lt,true_and]
  have attain := upperCost cols sub (fun e h => ((rep _ _).mp h).1) hi
  refine ⟨by simpa [Hc,show 2*(5*t)=10*t by omega] using attain,?_⟩
  intro A hA
  let Q (i : Fin t) := (univ : Finset (Fin 4)).image (v i)
  let D := (univ : Finset (Fin t)).image Q
  have inQ (i : Fin t) (a : Fin 4) : v i a ∈ Q i := mem_image_of_mem _ (mem_univ _)
  have separate {i j : Fin t} {x : Fin n} (hx : x∈Q i) (hy : x∈Q j) : i=j := by
    obtain ⟨a,_,ha⟩ := mem_image.mp hx
    obtain ⟨b,_,hb⟩ := mem_image.mp hy
    exact (inj (ha.trans hb.symm)).1
  have Dcard : D.card=t := by
    have unique : Function.Injective Q := by
      intro i j h
      exact separate (inQ i 0) (h ▸ inQ i 0)
    simp [D,Finset.card_image_of_injective _ unique]
  have bad (i : Fin t) : ¬intervals E (Q i) := by
    rintro ⟨a,b,_,edge⟩
    have p (j k : Fin 4) (lt : j<k) :
        (j.val % 2≠k.val % 2) ↔ (a (v i j) ≤ b (v i k) ∧ a (v i k) ≤ b (v i j)) := by
      have ord : v i j<v i k := by change 4*i.val+j.val<4*i.val+k.val; exact Nat.add_lt_add_left lt _
      have same := edge _ (inQ i j) _ (inQ i k) ord
      rw [eq] at same
      simp only [mem_filter,mem_univ,true_and] at same
      change ((_ < _ ∧ 4*i.val+k.val<4*t ∧ (4*i.val+j.val)/4=(4*i.val+k.val)/4 ∧
         (4*i.val+j.val)%2≠(4*i.val+k.val)%2) ↔ _) at same
      have := i.isLt; have := j.isLt; have := k.isLt
      exact (show (j.val % 2≠k.val % 2) ↔ _ from by omega).trans same
    have a01 := (p 0 1 (by decide)).mp (by decide)
    have a03 := (p 0 3 (by decide)).mp (by decide)
    have a12 := (p 1 2 (by decide)).mp (by decide)
    have a23 := (p 2 3 (by decide)).mp (by decide)
    have a02 := (p 0 2 (by decide)).not.mp (by decide)
    have a13 := (p 1 3 (by decide)).not.mp (by decide)
    omega
  have lb := obstruct_lower cols D
    (by intro S hS; obtain ⟨i,_,rfl⟩ := mem_image.mp hS; exact bad i)
    (by
      intro S hS T hT ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hS
      obtain ⟨j,_,rfl⟩ := mem_image.mp hT
      exact Finset.disjoint_left.mpr (fun _ hx hy => ne (congrArg Q (separate hx hy))))
    hA
  rw [Ec,Dcard] at lb
  omega

private theorem canonicalFilter {α : Type*} (p : α → Prop) [d : DecidablePred p] (s : Finset α) :
    @Finset.filter α p d s = @Finset.filter α p (fun a => Classical.propDecidable (p a)) s := by
  rw [Subsingleton.elim d (fun a => Classical.propDecidable (p a))]

end PEqualNP.Outside.L_lib_3051

open PEqualNP.Outside.L_lib_3051 in
theorem PEqualNP.Outside.L_lib_3051 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
    let costs := {A : Nat | ∃ k : Nat, ∃ P : Nat → Finset V × Finset V,
      walk k P ∧ A = area k P}
    (∀ D : Finset (Finset V), (∀ S ∈ D, ¬ intervals E S) →
      (∀ S ∈ D, ∀ T ∈ D, S ≠ T → Disjoint S T) →
      ∀ A ∈ costs, n + 2*E.card + 2*D.card ≤ A) ∧
    (IsLeast costs (n + 2*E.card) ↔ intervals E U) ∧
    (∀ t : Nat, 4*t ≤ n →
      E = (Finset.univ : Finset (V × V)).filter (fun e =>
        e.1 < e.2 ∧ e.2.val < 4*t ∧ e.1.val/4 = e.2.val/4 ∧
        e.1.val % 2 ≠ e.2.val % 2) → IsLeast costs (n + 10*t)) := by
  intro n V U E L coverL distL walkL overlapL areaL intervalsL orient costsL
  have lc : costsL = costs E L := by
    ext B
    simp only [Set.mem_ofPred,V,costsL,costs,walkL,coverL,distL,overlapL,areaL,U,walk,cover,dist,totalArea,over,normalizeDiff,normalizeUnion,normalizeInter]
  rw [lc]
  refine ⟨?_,cost_iff_interval orient,?_⟩
  · intro D bad sep A ha
    exact obstruct_lower orient D bad sep ha
  · intro t ht he
    apply squares_least orient t ht
    simpa only [canonicalFilter] using he
