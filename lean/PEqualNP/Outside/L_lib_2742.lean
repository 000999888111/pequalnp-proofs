import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2742

open Finset
open scoped BigOperators

variable {V I : Type*} [DecidableEq V]

def Cover (G : Finset (V × V)) (C : Finset V) : Prop :=
  ∀ e∈G, e.1∈C ∨ e.2∈C

def Opt (G : Finset (V × V)) (w : V → ℕ) (C : Finset V) : Prop :=
  Cover G C ∧ ∀ D, Cover G D → C.sum w ≤ D.sum w

def Pin (p : I → V) (X : Finset I) (C : Finset V) : Prop :=
  ∀ j, j∈X ↔ p j∈C

noncomputable def OptFamily [Fintype V] (G : Finset (V × V)) (w : V → ℕ) (on off : Finset V) :
    Finset (Finset V) :=
  by classical exact univ.filter (fun C => Opt G w C ∧ on⊆C ∧ Disjoint C off)

noncomputable def Count [Fintype V] (G : Finset (V × V)) (w : V → ℕ) (p : I → V)
    (on off : Finset V) (X : Finset I) : ℕ :=
  by classical exact ((OptFamily G w on off).filter (Pin p X)).card

def recombine (L C D : Finset V) : Finset V := (C∩L) ∪ (D\L)

theorem mem_recombine_left {L C D : Finset V} {v : V} (hv : v∈L) :
    v∈recombine L C D ↔ v∈C := by simp [recombine,hv]

theorem mem_recombine_right {L C D : Finset V} {v : V} (hv : v∉L) :
    v∈recombine L C D ↔ v∈D := by simp [recombine,hv]

@[simp] theorem recombine_left (L C D : Finset V) : recombine L C D ∩ L = C∩L := by
  ext v
  by_cases hv : v∈L <;> simp [recombine,hv]

@[simp] theorem recombine_right (L C D : Finset V) : recombine L C D \ L = D\L := by
  ext v
  by_cases hv : v∈L <;> simp [recombine,hv]

@[simp] theorem recombine_self (L C : Finset V) : recombine L C C = C := by
  ext v
  simp [recombine]

private theorem optimum_cost (w : V → ℕ) (L C D : Finset V) :
    (recombine L C D).sum w + (recombine L D C).sum w = C.sum w + D.sum w := by
  have sep (A B : Finset V) : Disjoint (A∩L) (B\L) :=
    Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).2)
  have split (A : Finset V) : (A \ L).sum w + (A∩L).sum w = A.sum w := by
    have same : A\(A∩L)=A\L := by
      ext v
      simp only [mem_sdiff,mem_inter]
      tauto
    have h := sum_sdiff (inter_subset_left : A∩L⊆A) (f := w)
    rwa [same] at h
  rw [recombine,sum_union (sep C D),recombine,sum_union (sep D C)]
  change (C∩L).sum w + (D\L).sum w + ((D∩L).sum w + (C\L).sum w) =
    C.sum w + D.sum w
  have c := split C
  have d := split D
  omega

private theorem cover_exchange {G : Finset (V × V)} {S L C D : Finset V}
    (away : Disjoint L S)
    (cut : ∀ e∈G, e.1∉S → e.2∉S → (e.1∈L ↔ e.2∈L))
    (eq : C∩S=D∩S) (c : Cover G C) (d : Cover G D) : Cover G (recombine L C D) := by
  have agree {v : V} (hv : v∈S) : v∈C ↔ v∈D := by
    have h : v∈C∩S ↔ v∈D∩S := by rw [eq]
    simpa only [mem_inter,hv,and_true] using h
  intro e he
  by_cases l : e.1∈L <;> by_cases r : e.2∈L
  · rw [mem_recombine_left l,mem_recombine_left r]
    exact c e he
  · rw [mem_recombine_left l,mem_recombine_right r]
    have hs : e.2∈S := by
      by_contra h
      exact r ((cut e he (Finset.disjoint_left.mp away l) h).mp l)
    exact (c e he).imp_right ((agree hs).mp)
  · rw [mem_recombine_right l,mem_recombine_left r]
    have hs : e.1∈S := by
      by_contra h
      exact l ((cut e he h (Finset.disjoint_left.mp away r)).mpr r)
    exact (c e he).imp_left ((agree hs).mp)
  · rw [mem_recombine_right l,mem_recombine_right r]
    exact d e he

private theorem opt_exchange {G : Finset (V × V)} {w : V → ℕ} {S L C D : Finset V}
    (away : Disjoint L S)
    (cut : ∀ e∈G, e.1∉S → e.2∉S → (e.1∈L ↔ e.2∈L))
    (eq : C∩S=D∩S) (c : Opt G w C) (d : Opt G w D) : Opt G w (recombine L C D) := by
  have cD := cover_exchange away cut eq c.1 d.1
  have dC := cover_exchange away cut eq.symm d.1 c.1
  have oldC := c.2 _ cD
  have oldD := d.2 _ dC
  have eqCost := optimum_cost w L C D
  have mixed : (recombine L C D).sum w = C.sum w := by omega
  exact ⟨cD,fun E h => mixed.le.trans (c.2 E h)⟩

noncomputable def Slice (F : Finset (Finset V)) (S T : Finset V) : Finset (Finset V) :=
  F.filter (fun C => C∩S=T)

theorem slice_exchange [Fintype V] {G : Finset (V × V)} {w : V → ℕ} {S L on off T C D : Finset V}
    (away : Disjoint L S)
    (cut : ∀ e∈G, e.1∉S → e.2∉S → (e.1∈L ↔ e.2∈L))
    (hc : C∈Slice (OptFamily G w on off) S T)
    (hd : D∈Slice (OptFamily G w on off) S T) :
    recombine L C D∈Slice (OptFamily G w on off) S T := by
  classical
  obtain ⟨hc,cS⟩ := mem_filter.mp hc
  obtain ⟨hd,dS⟩ := mem_filter.mp hd
  obtain ⟨_,c,con,coff⟩ := mem_filter.mp hc
  obtain ⟨_,d,don,doff⟩ := mem_filter.mp hd
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,opt_exchange away cut (cS.trans dS.symm) c d,?_,?_⟩,?_⟩
  · intro v hv
    by_cases h : v∈L
    · exact (mem_recombine_left h).mpr (con hv)
    · exact (mem_recombine_right h).mpr (don hv)
  · apply Finset.disjoint_left.mpr
    intro v hv
    by_cases h : v∈L
    · exact Finset.disjoint_left.mp coff ((mem_recombine_left h).mp hv)
    · exact Finset.disjoint_left.mp doff ((mem_recombine_right h).mp hv)
  · rw [←dS]
    ext v
    rw [mem_inter,mem_inter]
    by_cases hv : v∈S
    · have no : v∉L := fun hl => (Finset.disjoint_left.mp away hl) hv
      rw [mem_recombine_right no]
    · simp [hv]

end PEqualNP.Outside.L_lib_2742

namespace PEqualNP.Outside.L_lib_2742

open Finset
open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

noncomputable def leftFamily (F : Finset (Finset V)) (L : Finset V)
    (ok : Finset V → Prop) : Finset (Finset V) :=
  by classical exact (F.image (fun C => C∩L)).filter ok

noncomputable def rightFamily (F : Finset (Finset V)) (L : Finset V)
    (ok : Finset V → Prop) : Finset (Finset V) :=
  by classical exact (F.image (fun C => C\L)).filter ok

noncomputable def splitFamily (F : Finset (Finset V)) (L : Finset V)
    (leftOK rightOK : Finset V → Prop) : Finset (Finset V) :=
  by classical exact F.filter (fun C => leftOK (C∩L) ∧ rightOK (C\L))

omit [Fintype V] in
theorem split_count (F : Finset (Finset V)) (L : Finset V)
    (closed : ∀ C∈F, ∀ D∈F, recombine L C D∈F)
    (leftOK rightOK : Finset V → Prop) :
    (splitFamily F L leftOK rightOK).card =
      (leftFamily F L leftOK).card * (rightFamily F L rightOK).card := by
  classical
  let A := leftFamily F L leftOK
  let B := rightFamily F L rightOK
  let union : Finset V × Finset V → Finset V := fun p => p.1∪p.2
  have hx {a : Finset V} (ha : a∈A) : ∃ C∈F, C∩L=a :=
    mem_image.mp (mem_filter.mp ha).1
  have hy {b : Finset V} (hb : b∈B) : ∃ D∈F, D\L=b :=
    mem_image.mp (mem_filter.mp hb).1
  have as_image : splitFamily F L leftOK rightOK =
      (A ×ˢ B).image union := by
    ext C
    constructor
    · rintro hc
      obtain ⟨hF,ha,hb⟩ := mem_filter.mp hc
      refine mem_image.mpr ⟨(C∩L,C\L),mem_product.mpr ⟨?_,?_⟩,recombine_self L C⟩
      · exact mem_filter.mpr ⟨mem_image_of_mem _ hF,ha⟩
      · exact mem_filter.mpr ⟨mem_image_of_mem _ hF,hb⟩
    · rintro hc
      obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp hc
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      obtain ⟨P,hP,rfl⟩ := hx ha
      obtain ⟨Q,hQ,rfl⟩ := hy hb
      change recombine L P Q ∈ _
      exact mem_filter.mpr ⟨closed P hP Q hQ,
        by simpa only [recombine_left,recombine_right] using
          And.intro (mem_filter.mp ha).2 (mem_filter.mp hb).2⟩
  have unique : Set.InjOn union (↑(A ×ˢ B) : Set _) := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hb eq
    obtain ⟨haL,haR⟩ := mem_product.mp ha
    obtain ⟨hbL,hbR⟩ := mem_product.mp hb
    obtain ⟨P,_,rfl⟩ := hx haL
    obtain ⟨Q,_,rfl⟩ := hy haR
    obtain ⟨R,_,rfl⟩ := hx hbL
    obtain ⟨T,_,rfl⟩ := hy hbR
    change recombine L P Q = recombine L R T at eq
    exact Prod.ext (by simpa only [recombine_left] using congrArg (fun C => C∩L) eq)
      (by simpa only [recombine_right] using congrArg (fun C => C\L) eq)
  rw [as_image,card_image_of_injOn unique,card_product]

def LeftPin (p : I → V) (L : Finset V) (X : Finset I) (U : Finset V) : Prop :=
  ∀ j, p j∈L → (j∈X ↔ p j∈U)

def RightPin (p : I → V) (L : Finset V) (X : Finset I) (U : Finset V) : Prop :=
  ∀ j, p j∉L → (j∈X ↔ p j∈U)

omit [Fintype V] in
theorem pin_split (p : I → V) (L : Finset V) (X Y : Finset I)
    (leftSupport : ∀ j∈X, p j∈L) (rightSupport : ∀ j∈Y, p j∉L)
    (C : Finset V) :
    Pin p (X∪Y) C ↔ LeftPin p L X (C∩L) ∧ RightPin p L Y (C\L) := by
  constructor
  · intro pins
    constructor
    · intro j hl
      have nr : j∉Y := fun h => (rightSupport j h) hl
      simpa only [mem_union,nr,or_false,mem_inter,hl,and_true] using pins j
    · intro j hl
      have nl : j∉X := fun h => hl (leftSupport j h)
      simpa only [mem_union,nl,false_or,mem_sdiff,hl,not_false_eq_true,and_true] using pins j
  · rintro ⟨l,r⟩ j
    by_cases hj : p j∈L
    · have nr : j∉Y := fun h => rightSupport j h hj
      simpa only [mem_union,nr,or_false,mem_inter,hj,and_true] using l j hj
    · have nl : j∉X := fun h => hj (leftSupport j h)
      simpa only [mem_union,nl,false_or,mem_sdiff,hj,not_false_eq_true,and_true] using r j hj

theorem factor_counts {Rows Cols : Type*}
    (G : Finset (V × V)) (w : V → ℕ) (p : I → V) (on off S L : Finset V)
    (away : Disjoint L S) (cut : ∀ e∈G, e.1∉S → e.2∉S → (e.1∈L ↔ e.2∈L))
    (X : Rows → Finset I) (Y : Cols → Finset I)
    (leftSupport : ∀ u j, j∈X u → p j∈L)
    (rightSupport : ∀ v j, j∈Y v → p j∉L) :
    ∃ (a : Rows → ↥(S.powerset) → ℕ) (b : ↥(S.powerset) → Cols → ℕ), ∀ u v,
      Count G w p on off (X u∪Y v)=∑ T, a u T * b T v := by
  classical
  let F := OptFamily G w on off
  let slices := fun T => Slice F S T
  let lc u T := (leftFamily (slices T) L (LeftPin p L (X u))).card
  let rc v T := (rightFamily (slices T) L (RightPin p L (Y v))).card
  refine ⟨fun u T => lc u T.val,fun T v => rc v T.val,fun u v => ?_⟩
  let All := F.filter (Pin p (X u∪Y v))
  change All.card = _
  have sumStages : All.card = ∑ T∈S.powerset, (All.filter (fun C => C∩S=T)).card :=
    card_eq_sum_card_fiberwise (fun C _ => mem_powerset.mpr (inter_subset_right : C∩S⊆S))
  rw [sumStages,← Finset.sum_coe_sort S.powerset (fun T => (All.filter (fun C => C∩S=T)).card)]
  apply sum_congr rfl
  intro T _
  have same : All.filter (fun C => C∩S=T.val) =
      splitFamily (slices T.val) L (LeftPin p L (X u)) (RightPin p L (Y v)) := by
    ext C
    simp only [All,slices,Slice,splitFamily,mem_filter,
      pin_split p L _ _ (leftSupport u) (rightSupport v)]
    tauto
  rw [same]
  exact split_count (slices T.val) L
    (fun _ hc _ hd => slice_exchange away cut hc hd) _ _

end PEqualNP.Outside.L_lib_2742

namespace PEqualNP.Outside.L_lib_2742

open Finset
open scoped BigOperators

variable {n N : ℕ}

def Target (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) : ℕ :=
  2 ^ (E.filter (fun e => e.1∈X ∧ e.2∈X)).card

namespace Matched

def left (side : Fin n → Bool) (e : Fin n × Fin n) : Fin n :=
  if side e.1 = false then e.1 else e.2

def right (side : Fin n → Bool) (e : Fin n × Fin n) : Fin n :=
  if side e.1 = false then e.2 else e.1

theorem left_end (side : Fin n → Bool) (e : Fin n × Fin n) :
    e.1=left side e ∨ e.2=left side e := by
  by_cases h : side e.1=false <;> simp [left,h]

theorem right_end (side : Fin n → Bool) (e : Fin n × Fin n) :
    e.1=right side e ∨ e.2=right side e := by
  by_cases h : side e.1=false <;> simp [right,h]

theorem left_color {side : Fin n → Bool} {e : Fin n × Fin n}
    (cross : side e.1 ≠ side e.2) : side (left side e)=false := by
  cases h : side e.1 <;> cases h' : side e.2 <;> simp_all [left]

theorem right_color {side : Fin n → Bool} {e : Fin n × Fin n}
    (cross : side e.1 ≠ side e.2) : side (right side e)=true := by
  cases h : side e.1 <;> cases h' : side e.2 <;> simp_all [right]

def leftWord (side : Fin n → Bool) {J : Finset (Fin n × Fin n)} (A : Finset ↥J) :
    Finset (Fin n) := A.image (fun e => left side e.val)

def rightWord (side : Fin n → Bool) {J : Finset (Fin n × Fin n)} (B : Finset ↥J) :
    Finset (Fin n) := B.image (fun e => right side e.val)

theorem endpoints_target {E J : Finset (Fin n × Fin n)} (sub : J⊆E)
    (ordered : ∀ e∈E, e.1<e.2)
    (separated : ∀ e∈J, ∀ f∈J, e≠f → ∀ u v, (e.1=u ∨ e.2=u) →
      (f.1=v ∨ f.2=v) → (u,v)∉E)
    (side : Fin n → Bool) (A B : Finset ↥J) :
    Target E (leftWord side A∪rightWord side B) = 2 ^ (A∩B).card := by
  classical
  let emb : ↥J ↪ Fin n × Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let X := leftWord side A∪rightWord side B
  have hit (u : Fin n) (hu : u∈X) :
      ∃ e : ↥J, (e∈A ∧ left side e.val=u) ∨ (e∈B ∧ right side e.val=u) := by
    rcases mem_union.mp hu with h | h
    · obtain ⟨e,he,eq⟩ := mem_image.mp h
      exact ⟨e,Or.inl ⟨he,eq⟩⟩
    · obtain ⟨e,he,eq⟩ := mem_image.mp h
      exact ⟨e,Or.inr ⟨he,eq⟩⟩
  have ends {u : Fin n} {t : ↥J}
      (choose : (t∈A ∧ left side t.val=u) ∨ (t∈B ∧ right side t.val=u)) :
      t.val.1=u ∨ t.val.2=u := by
    rcases choose with ⟨_,h⟩ | ⟨_,h⟩
    · exact h ▸ left_end side t.val
    · exact h ▸ right_end side t.val
  have edgeEq : E.filter (fun e => e.1∈X ∧ e.2∈X) = (A∩B).map emb := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hl,hr⟩ := mem_filter.mp he
      obtain ⟨t,ht⟩ := hit e.1 hl
      obtain ⟨u,hu⟩ := hit e.2 hr
      have same : t=u := by
        by_contra ne
        have nee : t.val≠u.val := fun eq => ne (Subtype.ext eq)
        exact separated t.val t.property u.val u.property nee e.1 e.2 (ends ht) (ends hu) he
      subst u
      have eStrict := ordered e he
      have tStrict := ordered t.val (sub t.property)
      have edge : t.val=e := by
        rcases ends ht with h | h <;> rcases ends hu with h' | h'
        · exact (ne_of_lt eStrict (h.symm.trans h')).elim
        · exact Prod.ext h h'
        · rw [h,h'] at tStrict
          exact (lt_asymm eStrict tStrict).elim
        · exact (ne_of_lt eStrict (h.symm.trans h')).elim
      have choose : t∈A∩B := by
        apply mem_inter.mpr
        rcases ht with ⟨ha,h⟩ | ⟨hb,h⟩ <;> rcases hu with ⟨ha',h'⟩ | ⟨hb',h'⟩
        · exact (ne_of_lt eStrict (h.symm.trans h')).elim
        · exact ⟨ha,hb'⟩
        · exact ⟨ha',hb⟩
        · exact (ne_of_lt eStrict (h.symm.trans h')).elim
      exact mem_map.mpr ⟨t,choose,edge⟩
    · intro he
      obtain ⟨t,ht,rfl⟩ := mem_map.mp he
      obtain ⟨ha,hb⟩ := mem_inter.mp ht
      have l : left side t.val∈X := mem_union.mpr (Or.inl (mem_image_of_mem _ ha))
      have r : right side t.val∈X := mem_union.mpr (Or.inr (mem_image_of_mem _ hb))
      refine mem_filter.mpr ⟨sub t.property,?_⟩
      change t.val.1∈X ∧ t.val.2∈X
      by_cases h : side t.val.1=false
      · exact ⟨by simpa [left,h] using l,by simpa [right,h] using r⟩
      · exact ⟨by simpa [right,h] using r,by simpa [left,h] using l⟩
  change 2^(E.filter (fun e => e.1∈X ∧ e.2∈X)).card=2^(A∩B).card
  rw [edgeEq,card_map]

end Matched

def leftSide (S : Finset (Fin N)) (side : Fin N → Bool) : Finset (Fin N) :=
  univ.filter (fun v => v∉S ∧ side v=false)

theorem mem_leftSide (S : Finset (Fin N)) (side : Fin N → Bool) (v : Fin N) :
    v∈leftSide S side ↔ v∉S ∧ side v=false := by simp [leftSide]

theorem left_away (S : Finset (Fin N)) (side : Fin N → Bool) : Disjoint (leftSide S side) S :=
  Finset.disjoint_left.mpr (fun v hv => ((mem_leftSide S side v).mp hv).1)

theorem left_no_cross {G : Finset (Fin N × Fin N)} {S : Finset (Fin N)} {part : Fin N → ℕ}
    (cut : ∀ e∈G, e.1∉S → e.2∉S → part e.1=part e.2) (color : ℕ → Bool) :
    ∀ e∈G, e.1∉S → e.2∉S →
      (e.1∈leftSide S (color ∘ part) ↔ e.2∈leftSide S (color ∘ part)) := by
  intro e he a b
  simp only [mem_leftSide,a,b,Function.comp_apply,cut e he a b]

end PEqualNP.Outside.L_lib_2742

namespace PEqualNP.Outside.L_lib_2742.InducedMatching

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

abbrev Ends (e : V × V) (v : V) : Prop := e.1=v ∨ e.2=v

def degree (E : Finset (V × V)) (v : V) : ℕ := (E.filter fun e => Ends e v).card

def Adj (E : Finset (V × V)) (a b : V) : Prop := (a,b) ∈ E ∨ (b,a) ∈ E

def Compatible (E : Finset (V × V)) (e f : V × V) : Prop :=
  ∀ x y, Ends e x → Ends f y → x≠y ∧ ¬ Adj E x y

def Separated (E J : Finset (V × V)) : Prop :=
  ∀ e ∈ J, ∀ f ∈ J, e≠f → Compatible E e f

omit [DecidableEq V] in
private theorem compatible_symm {E : Finset (V × V)} {e f : V × V}
    (h : Compatible E e f) : Compatible E f e := by
  intro x y hx hy
  obtain ⟨hne,hadj⟩ := h y x hy hx
  exact ⟨hne.symm,fun hxy => hadj (hxy.elim Or.inr Or.inl)⟩

private def other (a : V) (e : V × V) : V := if e.1=a then e.2 else e.1

private def neighbors (E : Finset (V × V)) (a : V) : Finset V :=
  (E.filter fun e => Ends e a).image (other a)

private theorem neighbors_spec {E : Finset (V × V)} {a b : V} :
    b ∈ neighbors E a ↔ Adj E a b := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hx,eq⟩ := Finset.mem_image.mp h
    obtain ⟨mem,incident⟩ := Finset.mem_filter.mp hx
    rcases incident with heq | heq
    · change x = a at heq
      subst x
      have e : y=b := by simpa [other] using eq
      exact Or.inl (e ▸ mem)
    · change y = a at heq
      subst y
      by_cases e : x=a
      · subst x
        have be : a=b := by simpa [other] using eq
        rw [← be]
        exact Or.inl mem
      · have be : x=b := by simpa [other,e] using eq
        exact Or.inr (be ▸ mem)
  · rintro (ab | ba)
    · exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨ab,Or.inl rfl⟩,by simp [other]⟩
    · refine Finset.mem_image.mpr ⟨(b,a),Finset.mem_filter.mpr ⟨ba,Or.inr rfl⟩,?_⟩
      by_cases e : b=a <;> simp [other,e]

private theorem neighbors_card (E : Finset (V × V)) (a : V) :
    (neighbors E a).card ≤ degree E a :=
  Finset.card_image_le

private def blocked (E : Finset (V × V)) (e : V × V) : Finset (V × V) :=
  (neighbors E e.1 ∪ neighbors E e.2).biUnion fun v => E.filter (fun f => Ends f v)

private theorem blocked_card (E : Finset (V × V)) (D : ℕ) (deg : ∀ a, degree E a ≤ D)
    (e : V × V) : (blocked E e).card ≤ 2*D^2 := by
  let N := neighbors E e.1 ∪ neighbors E e.2
  have cap : N.card ≤ D+D := (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((neighbors_card E e.1).trans (deg e.1))
      ((neighbors_card E e.2).trans (deg e.2)))
  calc
    (blocked E e).card ≤ N.card*D :=
      Finset.card_biUnion_le_card_mul N _ D (fun a _ => deg a)
    _ ≤ (D+D)*D := Nat.mul_le_mul_right D cap
    _ = 2*D^2 := by ring

private theorem ends_in_neighborhood {E : Finset (V × V)} {e : V × V} (he : e ∈ E)
    {x : V} (hx : Ends e x) : x ∈ neighbors E e.1 ∪ neighbors E e.2 := by
  rcases hx with rfl | rfl
  · exact Finset.mem_union_right _ (neighbors_spec.mpr (Or.inr (by simpa using he)))
  · exact Finset.mem_union_left _ (neighbors_spec.mpr (Or.inl (by simpa using he)))

private theorem blocked_self {E : Finset (V × V)} {e : V × V} (he : e ∈ E) :
    e ∈ blocked E e :=
  Finset.mem_biUnion.mpr ⟨e.1,ends_in_neighborhood he (Or.inl rfl),
    Finset.mem_filter.mpr ⟨he,Or.inl rfl⟩⟩

private theorem compatible_of_unblocked {E : Finset (V × V)} {e f : V × V}
    (he : e ∈ E) (hf : f ∈ E) (off : f ∉ blocked E e) : Compatible E e f := by
  intro x y hx hy
  have no : y ∉ neighbors E e.1 ∪ neighbors E e.2 :=
    fun h => off (Finset.mem_biUnion.mpr ⟨y,h,Finset.mem_filter.mpr ⟨hf,hy⟩⟩)
  refine ⟨fun h => no (h ▸ ends_in_neighborhood he hx),?_⟩
  intro adj
  apply no
  rcases hx with rfl | rfl
  · exact Finset.mem_union_left _ (neighbors_spec.mpr adj)
  · exact Finset.mem_union_right _ (neighbors_spec.mpr adj)

theorem greedy (E F : Finset (V × V)) (sub : F ⊆ E) (D : ℕ)
    (deg : ∀ a, degree E a ≤ D) :
    ∃ J ⊆ F, Separated E J ∧ F.card ≤ 2*D^2*J.card := by
  have step (k : ℕ) : ∀ H : Finset (V × V), H.card = k → H ⊆ E →
      ∃ J ⊆ H, Separated E J ∧ H.card ≤ 2*D^2*J.card := by
    induction k using Nat.strong_induction_on with
    | ind k smaller =>
      intro H hsize hs
      by_cases hempty : H = ∅
      · subst H
        refine ⟨∅,Finset.Subset.refl _,?_,by simp⟩
        intro e he
        exact (Finset.notMem_empty e he).elim
      · obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        let rem := H \ blocked E e
        have gone : e ∉ rem := fun h => (Finset.mem_sdiff.mp h).2 (blocked_self (hs he))
        have remSub : rem ⊆ H := Finset.sdiff_subset
        have remNear : rem.card < k := by
          rw [← hsize]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨remSub,fun eq => gone (eq.symm ▸ he)⟩)
        obtain ⟨J,hJ,sep,cap⟩ := smaller rem.card remNear rem rfl (remSub.trans hs)
        have hnot : e ∉ J := fun h => gone (hJ h)
        refine ⟨insert e J,Finset.insert_subset he (hJ.trans remSub),?_,?_⟩
        · intro a ha b hb ne
          rcases Finset.mem_insert.mp ha with ea | inJ
          · subst a
            rcases Finset.mem_insert.mp hb with eb | inJ'
            · exact (ne eb.symm).elim
            · have mem := Finset.mem_sdiff.mp (hJ inJ')
              exact compatible_of_unblocked (hs he) (hs mem.1) mem.2
          · rcases Finset.mem_insert.mp hb with eb | inJ'
            · subst b
              have mem := Finset.mem_sdiff.mp (hJ inJ)
              exact compatible_symm (compatible_of_unblocked (hs he) (hs mem.1) mem.2)
            · exact sep a inJ b inJ' ne
        · rw [Finset.card_insert_of_notMem hnot,Nat.mul_succ]
          have partition := Finset.card_le_card_sdiff_add_card (s := H) (t := blocked E e)
          exact partition.trans (Nat.add_le_add cap (blocked_card E D deg e))
  exact step F.card F rfl sub

private def turn {P : Type*} [DecidableEq P] (atPart : P) (c : P → Bool) (p : P) : Bool :=
  if p=atPart then !(c p) else c p

private theorem turn_twice {P : Type*} [DecidableEq P] (atPart : P) (c : P → Bool) :
    turn atPart (turn atPart c) = c := by
  funext p
  by_cases h : p=atPart <;> simp [turn,h]

private theorem turn_cross {P : Type*} [DecidableEq P] (c : P → Bool) {p q : P} (hne : p≠q) :
    turn p c p ≠ turn p c q ↔ ¬ (c p ≠ c q) := by
  simp only [turn,ite_eq_right hne.symm]
  cases hp : c p <;> cases hq : c q <;> decide

private theorem half_one {P : Type*} [Fintype P] [DecidableEq P] (p q : P) (hne : p≠q) :
    2*((Finset.univ : Finset (P → Bool)).filter (fun c => c p ≠ c q)).card =
      Fintype.card (P → Bool) := by
  classical
  let yes := (Finset.univ : Finset (P → Bool)).filter (fun c => c p ≠ c q)
  let no := (Finset.univ : Finset (P → Bool)).filter (fun c => ¬ (c p ≠ c q))
  let flip : (P → Bool) ↪ (P → Bool) :=
    ⟨turn p,fun a b e => by simpa only [turn_twice] using congrArg (turn p) e⟩
  have cover : yes.map flip = no := by
    ext c
    simp only [yes,no,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨d,hd,rfl⟩
      change ¬ (turn p d p ≠ turn p d q)
      exact mt (turn_cross d hne).mp (not_not_intro hd)
    · intro hc
      exact ⟨turn p c,(turn_cross c hne).mpr hc,turn_twice p c⟩
  have eq : yes.card = no.card := by rw [← cover,Finset.card_map]
  have parted : yes.card+no.card = Fintype.card (P → Bool) := by
    exact Finset.card_filter_add_card_filter_not (fun c : P → Bool => c p ≠ c q)
  change 2*yes.card = _
  omega

private theorem filter_card_sum {A : Type*} (s : Finset A) (p : A → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 :=
  Finset.natCast_card_filter (R := ℕ) p s

omit [DecidableEq V] in
private theorem half_coloring {P : Type*} [Fintype P] (F : Finset (V × V)) (part : V → P)
    (cross : ∀ e∈F, part e.1 ≠ part e.2) :
    ∃ c : P → Bool, F.card ≤ 2*(F.filter (fun e => c (part e.1) ≠ c (part e.2))).card := by
  classical
  let kept (c : P → Bool) := (F.filter (fun e => c (part e.1) ≠ c (part e.2))).card
  have reorder : (∑ c : P → Bool, kept c) =
      ∑ e ∈ F, ((Finset.univ : Finset (P → Bool)).filter (fun c => c (part e.1) ≠ c (part e.2))).card := by
    simp only [kept,filter_card_sum]
    exact Finset.sum_comm
  have average : (∑ c : P → Bool, 2*kept c) = (∑ _ : P → Bool, F.card) := by
    rw [← Finset.mul_sum,reorder,Finset.mul_sum]
    calc
      _ = ∑ _ ∈ F, Fintype.card (P → Bool) :=
        Finset.sum_congr rfl (fun e he => half_one (part e.1) (part e.2) (cross e he))
      _ = _ := by simp [Nat.mul_comm]
  by_contra no
  have less (c : P → Bool) : 2*kept c < F.card := Nat.lt_of_not_ge (fun hc => no ⟨c,hc⟩)
  have strict := Finset.sum_lt_sum_of_nonempty
    (show (Finset.univ : Finset (P → Bool)).Nonempty from ⟨fun _ => false,Finset.mem_univ _⟩)
    (fun c _ => less c)
  exact (Nat.ne_of_lt strict) average

theorem extract {n : ℕ} (E F : Finset (Fin n × Fin n)) (sub : F ⊆ E)
    (part : Fin n → ℕ) (cross : ∀ e∈F, part e.1 ≠ part e.2) (D : ℕ)
    (deg : ∀ v, degree E v ≤ D) :
    ∃ (color : ℕ → Bool) (J : Finset (Fin n × Fin n)),
      J ⊆ F ∧ (∀ e∈J, color (part e.1) ≠ color (part e.2)) ∧
        Separated E J ∧ F.card ≤ 4*D^2*J.card := by
  classical
  let used : Finset ℕ := Finset.univ.image part
  have shown (a : Fin n) : part a ∈ used :=
    Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  let name (a : Fin n) : used := ⟨part a,shown a⟩
  obtain ⟨c,hc⟩ := half_coloring F name (fun e he same => cross e he (congrArg Subtype.val same))
  let color (j : ℕ) : Bool := if h : j ∈ used then c ⟨j,h⟩ else false
  have sameColor (a : Fin n) : color (part a) = c (name a) := by simp [color,name,shown]
  let H := F.filter (fun e => c (name e.1) ≠ c (name e.2))
  have hs : H ⊆ F := Finset.filter_subset _ _
  obtain ⟨J,hJ,sep,lower⟩ := greedy E H (hs.trans sub) D deg
  refine ⟨color,J,hJ.trans hs,?_,sep,?_⟩
  · intro e he
    simpa only [sameColor] using (Finset.mem_filter.mp (hJ he)).2
  · calc
      F.card ≤ 2*H.card := hc
      _ ≤ 2*(2*D^2*J.card) := Nat.mul_le_mul_left 2 lower
      _ = 4*D^2*J.card := by ring

end PEqualNP.Outside.L_lib_2742.InducedMatching

namespace PEqualNP.Outside.L_lib_2742.RankCube

open scoped BigOperators Matrix

variable {U T R : Type*} [Fintype U] [DecidableEq U] [CommRing R]

def flags (U : Type*) [Fintype U] [DecidableEq U] : Finset U ≃ (U → Bool) where
  toFun s := fun i => decide (i∈s)
  invFun f := Finset.univ.filter (fun i => f i = true)
  left_inv := by
    intro s
    ext i
    simp
  right_inv := by
    intro f
    funext i
    cases h : f i <;> simp [h]

def small (a b : Bool) : R := if a && b then 2 else 1

def back (a b : Bool) : R :=
  if a then (if b then 1 else -1) else (if b then -1 else 2)

private theorem small_inverse (a c : Bool) :
    (∑ b : Bool, small (R:=R) a b * back b c) = if a=c then 1 else 0 := by
  cases a <;> cases c <;> simp [small,back] <;> ring

def cube (R U : Type*) [Fintype U] [DecidableEq U] [CommRing R] :
    Matrix (Finset U) (Finset U) R := fun x y => (2:R) ^ (x∩y).card

def inverse (R U : Type*) [Fintype U] [DecidableEq U] [CommRing R] :
    Matrix (Finset U) (Finset U) R :=
  fun x y => ∏ i, back (flags U x i) (flags U y i)

private theorem cube_prod (x y : Finset U) :
    cube R U x y = ∏ i, small (flags U x i) (flags U y i) := by
  classical
  have eq : (∏ i ∈ x∩y, small (R:=R) (flags U x i) (flags U y i)) =
      ∏ i, small (flags U x i) (flags U y i) := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ ni
    have no : ¬ (i∈x ∧ i∈y) := by simpa only [Finset.mem_inter] using ni
    simp [small,flags,no]
  rw [← eq]
  unfold cube
  calc
    _ = ∏ _ ∈ x∩y, (2:R) := by simp
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
      simp [small,flags,a,b]

theorem invertible : cube R U * inverse R U = 1 := by
  classical
  ext x z
  rw [Matrix.mul_apply]
  simp only [inverse]
  simp_rw [cube_prod,← Finset.prod_mul_distrib]
  let g (i : U) (b : Bool) : R := small (flags U x i) b * back b (flags U z i)
  change (∑ y : Finset U, ∏ i, g i (flags U y i)) = _
  rw [show (∑ y : Finset U, ∏ i, g i (flags U y i)) =
    ∑ f : U→Bool, ∏ i, g i (f i) from (flags U).sum_comp (fun f => ∏ i,g i (f i))]
  have multiply := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) g
  simpa only [Fintype.piFinset_univ] using (calc
    (∑ f ∈ Fintype.piFinset (fun _ : U => (Finset.univ : Finset Bool)),∏ i,g i (f i)) =
        ∏ i,∑ b : Bool,g i b := multiply
    _ = ∏ i, (if flags U x i = flags U z i then (1:R) else 0) := by
      apply Finset.prod_congr rfl
      intro i _
      exact small_inverse (flags U x i) (flags U z i)
    _ = (1 : Matrix (Finset U) (Finset U) R) x z := by
      by_cases same : x=z
      · subst z
        simp
      · have different : ¬ ∀ i, flags U x i = flags U z i :=
          fun all => same ((flags U).injective (funext all))
        push Not at different
        obtain ⟨i,hi⟩ := different
        have flat : (∏ i, (if flags U x i = flags U z i then (1:R) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
        simp [same,flat])

theorem width_bound [Fintype T] [Fintype R] [Nontrivial R]
    (A : Matrix (Finset U) T R) (B : Matrix T (Finset U) R)
    (factor : cube R U = A*B) : (2:ℕ)^Fintype.card U ≤ Fintype.card T := by
  classical
  let right := B * inverse R U
  have one : A * right = 1 := by
    change A*(B*inverse R U)=1
    rw [← Matrix.mul_assoc,← factor,invertible]
  let lift : (Finset U → R) → (T → R) := Matrix.mulVec right
  have cancel (x : Finset U → R) : A *ᵥ lift x = x := by
    change A *ᵥ (right *ᵥ x) = x
    rw [Matrix.mulVec_mulVec,one,Matrix.one_mulVec]
  have inj : Function.Injective lift := fun x y h => by
    rw [← cancel x,← cancel y,h]
  have count := Fintype.card_le_of_injective lift inj
  simp only [Fintype.card_fun,Fintype.card_finset] at count
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp count

theorem two_pow_bound [Fintype T] [Fintype R] [Nontrivial R] {s : ℕ}
    (A : Matrix (Finset U) T R) (B : Matrix T (Finset U) R)
    (factor : cube R U = A*B) (width : Fintype.card T ≤ 2^s) :
    Fintype.card U ≤ s :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp ((width_bound A B factor).trans width)

end PEqualNP.Outside.L_lib_2742.RankCube

namespace PEqualNP.Outside.L_lib_2742

open Finset
open scoped BigOperators Matrix

theorem bound_crossings {n D M N : ℕ} (E : Finset (Fin n × Fin n))
    (modulus : 2 ≤ M) (ordered : ∀ e ∈ E, e.1 < e.2)
    (degree : ∀ i, InducedMatching.degree E i ≤ D)
    (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ) (p : Fin n → Fin N)
    (on off : Finset (Fin N))
    (agreement : ∀ X, Count G w p on off X % M = Target E X % M)
    (S : Finset (Fin N)) (part : Fin N → ℕ)
    (cut : ∀ e ∈ G, e.1 ∉ S → e.2 ∉ S → part e.1 = part e.2) :
    (E.filter (fun e => p e.1 ∉ S ∧ p e.2 ∉ S ∧ part (p e.1) ≠ part (p e.2))).card
      ≤ 4 * D ^ 2 * S.card := by
  let F := E.filter (fun e => p e.1 ∉ S ∧ p e.2 ∉ S ∧ part (p e.1) ≠ part (p e.2))
  change F.card ≤ _
  have sub : F ⊆ E := Finset.filter_subset _ _
  have crossing (e : Fin n × Fin n) (he : e ∈ F) : part (p e.1) ≠ part (p e.2) :=
    (Finset.mem_filter.mp he).2.2.2
  obtain ⟨color, J, inF, cross, sep, count⟩ :=
    InducedMatching.extract E F sub (part ∘ p) crossing D degree
  let side := color ∘ part
  let source := side ∘ p
  let L := leftSide S side
  let X : Finset ↥J → Finset (Fin n) := Matched.leftWord source
  let Y : Finset ↥J → Finset (Fin n) := Matched.rightWord source
  have leftSupport (u : Finset ↥J) (j : Fin n) (hj : j ∈ X u) : p j ∈ L := by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hj
    apply (mem_leftSide S side _).mpr
    refine ⟨?_, Matched.left_color (side := source) (cross e.val e.property)⟩
    have safe := (Finset.mem_filter.mp (inF e.property)).2
    rcases Matched.left_end source e.val with h | h
    · rw [← h]
      exact safe.1
    · rw [← h]
      exact safe.2.1
  have rightSupport (v : Finset ↥J) (j : Fin n) (hj : j ∈ Y v) : p j ∉ L := by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hj
    intro inside
    have leftColor := ((mem_leftSide S side _).mp inside).2
    have rightColor := Matched.right_color (side := source) (cross e.val e.property)
    change source (Matched.right source e.val) = false at leftColor
    rw [rightColor] at leftColor
    contradiction
  obtain ⟨a,b,factor⟩ := factor_counts G w p on off S L
    (left_away S side) (left_no_cross cut color) X Y leftSupport rightSupport
  let : NeZero M := ⟨by omega⟩
  let : Fact (1 < M) := ⟨by omega⟩
  let A : Matrix (Finset ↥J) ↥(S.powerset) (ZMod M) := fun u T => a u T
  let B : Matrix ↥(S.powerset) (Finset ↥J) (ZMod M) := fun T v => b T v
  have matrixFactor : RankCube.cube (ZMod M) (↥J) = A * B := by
    ext u v
    have targetEq : Target E (X u ∪ Y v) = 2 ^ (u ∩ v).card :=
      Matched.endpoints_target (inF.trans sub) ordered
        (fun e he f hf ne i j hi hj edge => (sep e he f hf ne i j hi hj).2 (Or.inl edge))
        source u v
    have modEq := (ZMod.natCast_eq_natCast_iff' _ _ M).mpr (agreement (X u ∪ Y v))
    rw [targetEq, factor u v] at modEq
    rw [Matrix.mul_apply]
    simpa only [RankCube.cube, A, B, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      using modEq.symm
  have size : J.card ≤ S.card := by
    have width : Fintype.card ↥(S.powerset) ≤ 2 ^ S.card := by
      rw [Fintype.card_coe, Finset.card_powerset]
    simpa only [Fintype.card_coe] using RankCube.two_pow_bound A B matrixFactor width
  exact count.trans (Nat.mul_le_mul_left _ size)

end PEqualNP.Outside.L_lib_2742

open PEqualNP.Outside in
theorem PEqualNP.Outside.L_lib_2742 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let degree := fun {v : Nat} (E : Finset (Fin v × Fin v)) (i : Fin v) =>
    (E.filter (fun z => z.1 = i ∨ z.2 = i)).card
  let target := fun {n : Nat} (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) =>
    2 ^ (E.filter (fun z => z.1 ∈ X ∧ z.2 ∈ X)).card
  let count := fun {N n : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin n → Fin N) (on off : Finset (Fin N)) (X : Finset (Fin n)) =>
    let cover := fun (C : Finset (Fin N)) => ∀ z ∈ G, z.1 ∈ C ∨ z.2 ∈ C
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun C =>
      cover C ∧ (∀ V, cover V → C.sum w ≤ V.sum w) ∧ on ⊆ C ∧ Disjoint C off ∧
      ∀ j, j ∈ X ↔ p j ∈ C)).card
  ∀ (n D M : Nat) (E : Finset (Fin n × Fin n)), 2 ≤ M →
    (∀ z ∈ E, z.1 < z.2) → (∀ i, degree E i ≤ D) →
    ∀ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin n → Fin N) (on off : Finset (Fin N)), Function.Injective p →
      (∀ X, count G w p on off X % M = target E X % M) →
      ∀ (S : Finset (Fin N)) (part : Fin N → Nat),
        (∀ z ∈ G, z.1 ∉ S → z.2 ∉ S → part z.1 = part z.2) →
        (E.filter (fun z => p z.1 ∉ S ∧ p z.2 ∉ S ∧
          part (p z.1) ≠ part (p z.2))).card ≤ 4*D^2*S.card) := by
  intro postedDegree postedTarget postedCount n D M E modulus ordered degree
    N G w p on off _injective agreement S part cut
  have degreeEq (i : Fin n) : L_lib_2742.InducedMatching.degree E i = postedDegree E i :=
    congrArg Finset.card (Finset.ext fun e => by
      simp only [Finset.mem_filter, L_lib_2742.InducedMatching.Ends])
  have targetEq (X : Finset (Fin n)) : L_lib_2742.Target E X = postedTarget E X :=
    congrArg (fun F : Finset (Fin n × Fin n) => 2 ^ F.card) (Finset.ext fun e => by
      simp only [Finset.mem_filter])
  have countEq (X : Finset (Fin n)) : L_lib_2742.Count G w p on off X =
      postedCount G w p on off X := by
    unfold L_lib_2742.Count postedCount
    apply congrArg Finset.card
    ext C
    simp only [L_lib_2742.OptFamily, Finset.mem_filter, L_lib_2742.Opt, L_lib_2742.Cover,
      L_lib_2742.Pin, and_assoc]
  have bounded := L_lib_2742.bound_crossings E modulus ordered (fun i => by
    rw [degreeEq]
    exact degree i) G w p on off (fun X => by
    rw [countEq, targetEq]
    exact agreement X) S part cut
  convert bounded using 1
  exact congrArg Finset.card (Finset.ext fun e => by simp only [Finset.mem_filter])
