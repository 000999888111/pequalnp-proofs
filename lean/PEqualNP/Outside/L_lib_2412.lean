import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_lib_2412_aux
open Finset
open scoped BigOperators
noncomputable section
open Classical

abbrev Triple := Fin 3 → Nat
abbrev Slot (m : Nat) := Fin 3 × Fin m
variable {n m : Nat}

def ext (n : Nat) (r : Fin m) (_ : Fin 3) := n+r.val
def prior (E : Fin m → Fin 3 → Fin n) (h : Fin 3) (r : Fin m) :=
  univ.filter (fun s => s < r ∧ E s h = E r h)
def prev (E : Fin m → Fin 3 → Fin n) (h : Fin 3) (r : Fin m) :=
  if hp : (prior E h r).Nonempty then n+((prior E h r).max' hp).val else (E r h).val
def tag (n : Nat) (h : Fin 3) (r : Fin m) (i : Fin 3) :=
  n+((h.val+3-i.val)%3)*m+r.val
def link (E : Fin m → Fin 3 → Fin n) (h : Fin 3) (r : Fin m) (b : Bool) (i : Fin 3) :=
  if i=h then (if b then n+r.val else prev E h r) else tag n h r i
def D (n m : Nat) : Finset Triple := univ.image (@ext m n)
def B (E : Fin m → Fin 3 → Fin n) := D n m ∪ univ.biUnion (fun h =>
    univ.biUnion (fun r => {link E h r false,link E h r true}))
def old (E : Fin m → Fin 3 → Fin n) (x : Fin 3 → Finset (Fin n)) (S : Finset (Fin m)) :=
  ∀ i j, (S.filter (fun r => E r i = j)).card ≤ if j ∈ x i then 1 else 0
def active (x : Fin 3 → Finset (Fin n)) (m : Nat) (i : Fin 3) (j : Nat) :=
  (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+3*m)
def pack (E : Fin m → Fin 3 → Fin n) (x : Fin 3 → Finset (Fin n)) (W : Finset Triple) :=
  W ⊆ B E ∧ ∀ i j, (W.filter (fun u => u i = j)).card ≤ if active x m i j then 1 else 0
def sel (W : Finset Triple) (n m : Nat) := univ.filter (fun r : Fin m => ext n r ∈ W)

lemma fiber_cap {α β : Type*} [DecidableEq α] [DecidableEq β] {F : α → β} {ok : β → Prop} [DecidablePred ok]
    (A : Finset α) :
    (∀ j, (A.filter (fun r => F r = j)).card ≤ if ok j then 1 else 0) ↔
    (∀ r ∈ A, ok (F r)) ∧ Set.InjOn F (A : Set α) := by
  classical
  constructor
  · intro h
    constructor
    · intro r hr
      by_contra hn
      have hz := h (F r)
      rw [if_neg hn] at hz
      have : (A.filter (fun s => F s = F r)).Nonempty :=
        ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
      have := card_pos.mpr this
      omega
    · intro r hr s hs he
      apply card_le_one.mp (le_trans (h (F s)) (by split <;> decide)) r
        (mem_filter.mpr ⟨hr,he⟩) s (mem_filter.mpr ⟨hs,rfl⟩)
  · rintro ⟨legal,inj⟩ j
    split_ifs with hj
    · apply card_le_one.mpr
      intro r hr s hs
      obtain ⟨hr,er⟩ := mem_filter.mp hr
      obtain ⟨hs,es⟩ := mem_filter.mp hs
      exact inj hr hs (er.trans es.symm)
    · have hz : A.filter (fun r => F r = j) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        obtain ⟨hr,er⟩ := mem_filter.mp hr
        exact hj (er ▸ legal r hr)
      simp [hz]

lemma old_spec {E : Fin m → Fin 3 → Fin n} {x} {S} :
    old E x S ↔ ∀ i, (∀ r ∈ S, E r i ∈ x i) ∧ Set.InjOn (fun r => E r i) (S : Set _) := by
  exact forall_congr' (fun i => fiber_cap (F := fun r => E r i) (ok := fun j => j ∈ x i) S)
lemma pack_spec {E : Fin m → Fin 3 → Fin n} {x} {W} :
    pack E x W ↔ W ⊆ B E ∧ ∀ i, (∀ u ∈ W, active x m i (u i)) ∧
      Set.InjOn (fun u : Triple => u i) (W : Set _) := by
  exact and_congr_right' (forall_congr' (fun i => fiber_cap (F := fun u : Triple => u i) (ok := active x m i) W))

lemma prior_mem {E : Fin m → Fin 3 → Fin n} {h r s} :
    s ∈ prior E h r ↔ s < r ∧ E s h = E r h := by simp [prior]
lemma prev_lt {E : Fin m → Fin 3 → Fin n} (h) (r : Fin m) : prev E h r < n+r.val := by
  unfold prev
  split_ifs with hp
  · have x := (prior_mem.mp (max'_mem _ hp)).1
    change _ < r.val at x
    omega
  · have := (E r h).isLt
    omega
lemma prev_facts {E : Fin m → Fin 3 → Fin n} {h r} :
    (prev E h r = (E r h).val ∧ (prior E h r) = ∅) ∨
    ∃ s : Fin m, prev E h r = n+s.val ∧ s < r ∧ E s h = E r h ∧
      ∀ t, t < r → E t h = E r h → t ≤ s := by
  unfold prev
  split_ifs with hp
  · right
    exact ⟨_,rfl,(prior_mem.mp (max'_mem _ hp)).1,(prior_mem.mp (max'_mem _ hp)).2,
      fun t ht he => le_max' _ _ (prior_mem.mpr ⟨ht,he⟩)⟩
  · exact Or.inl ⟨rfl,not_nonempty_iff_eq_empty.mp hp⟩

lemma prev_strict {E : Fin m → Fin 3 → Fin n} {i r s} (hrs : r < s) (e : E r i = E s i) :
    n+r.val ≤ prev E i s := by
  have hm : r ∈ prior E i s := prior_mem.mpr ⟨hrs,e⟩
  have hp : (prior E i s).Nonempty := ⟨r,hm⟩
  rw [prev,dif_pos hp]
  exact Nat.add_le_add_left (le_max' _ _ hm) _

lemma prev_inj {E : Fin m → Fin 3 → Fin n} (i) : Function.Injective (prev E i) := by
  intro r s he
  have same : E r i = E s i := by
    rcases (prev_facts (E := E) (h := i) (r := r)) with ⟨er,_⟩ | ⟨p,er,_,ep,_⟩ <;>
      rcases (prev_facts (E := E) (h := i) (r := s)) with ⟨es,_⟩ | ⟨q,es,_,eq,_⟩
    · exact Fin.ext (er.symm.trans (he.trans es))
    · have := (E r i).isLt
      omega
    · have := (E s i).isLt
      omega
    · have epq : p = q := Fin.ext (by omega)
      exact ep.symm.trans (epq ▸ eq)
  rcases lt_trichotomy r s with hr|hr|hr
  · have := prev_strict hr same
    have := prev_lt (E := E) i r
    omega
  · exact hr
  · have := prev_strict hr same.symm
    have := prev_lt (E := E) i s
    omega

lemma tag_range (n : Nat) {h i : Fin 3} (hne : h ≠ i) (r : Fin m) :
    n+m ≤ tag n h r i ∧ tag n h r i < n+3*m := by
  have hr := r.isLt
  fin_cases h <;> fin_cases i <;> simp_all [tag] <;> omega

lemma tag_inj (n : Nat) {h k i : Fin 3} (hh : h ≠ i) (hk : k ≠ i) (r s : Fin m)
    (he : tag n h r i = tag n k s i) : h=k ∧ r=s := by
  have hr := r.isLt
  have hs := s.isLt
  have : h=k ∧ r.val=s.val := by
    fin_cases h <;> fin_cases k <;> fin_cases i <;> simp_all [tag] <;> omega
  exact ⟨this.1,Fin.ext this.2⟩

lemma link_primary_lt {E : Fin m → Fin 3 → Fin n} (h r b) : link E h r b h < n+m := by
  have := prev_lt (E := E) h r
  have := r.isLt
  cases b <;> simp [link] <;> omega
lemma link_ne_ext {E : Fin m → Fin 3 → Fin n} (h r b) (s : Fin m) :
    link E h r b ≠ ext n s := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, h ≠ i := by fin_cases h <;> decide
  intro eq
  have he := congrFun eq i
  have hl := (tag_range n hi r).1
  have hs := s.isLt
  simp [link,Ne.symm hi,ext] at he
  omega
lemma ext_inj (n : Nat) : Function.Injective (@ext m n) := by
  intro r s eq
  have he := congrFun eq 0
  exact Fin.ext (Nat.add_left_cancel he)
lemma link_slot {E : Fin m → Fin 3 → Fin n} {h k r s b c} (eq : link E h r b = link E k s c) :
    h=k ∧ r=s := by
  by_cases he : h=k
  · subst k
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, h ≠ i := by fin_cases h <;> decide
    have e := congrFun eq i
    simp [link,Ne.symm hi] at e
    exact tag_inj n hi hi r s e
  · have e := congrFun eq h
    have lo := link_primary_lt (E := E) h r b
    have hi := (tag_range n (Ne.symm he) s).1
    have : link E k s c h = tag n k s h := by simp [link,he]
    omega
end
end PEqualNP.Outside.L_lib_2412_aux

namespace PEqualNP.Outside.L_lib_2412_aux
open Finset
open scoped BigOperators
noncomputable section
open Classical
variable {n m : Nat} {E : Fin m → Fin 3 → Fin n} {x : Fin 3 → Finset (Fin n)} {S : Finset (Fin m)}
def wants (E : Fin m → Fin 3 → Fin n) (S : Finset (Fin m)) (i : Fin 3) (r : Fin m) :=
  ∃ t ∈ S, E t i = E r i ∧ r ≤ t
def primary (E : Fin m → Fin 3 → Fin n) (S : Finset (Fin m)) (i : Fin 3) (r : Fin m) :=
  if wants E S i r then prev E i r else n+r.val
def chosen (E : Fin m → Fin 3 → Fin n) (S : Finset (Fin m)) (a : Slot m) :=
  link E a.1 a.2 (if wants E S a.1 a.2 then false else true)
def lifted (E : Fin m → Fin 3 → Fin n) (S : Finset (Fin m)) :=
  S.image (ext n) ∪ univ.image (chosen E S)

lemma prev_at {i r s} (he : prev E i r = n+s.val) : s < r ∧ E s i = E r i := by
  rcases prev_facts (E := E) (h := i) (r := r) with ⟨e,_⟩ | ⟨u,e,hu,hc,_⟩
  · have := (E r i).isLt
    omega
  · have : u=s := Fin.ext (by omega)
    simpa [this] using And.intro hu hc

lemma wants_prior {i r s} (hrs : r ≤ s) (he : E r i = E s i) (hs : wants E S i s) : wants E S i r := by
  obtain ⟨u,hu,eu,su⟩ := hs
  exact ⟨u,hu,eu.trans he.symm,hrs.trans su⟩
lemma primary_inj (i : Fin 3) : Function.Injective (primary E S i) := by
  intro r s he
  unfold primary at he
  split_ifs at he with hr hs hs
  · exact prev_inj i he
  · obtain ⟨sr,eq⟩ := prev_at he
    exact False.elim (hs (wants_prior sr.le eq hr))
  · obtain ⟨rs,eq⟩ := prev_at he.symm
    exact False.elim (hr (wants_prior rs.le eq hs))
  · exact Fin.ext (Nat.add_left_cancel he)

lemma primary_avoids (ho : old E x S) {t} (ht : t ∈ S) (i r) : primary E S i r ≠ n+t.val := by
  intro e
  unfold primary at e
  split_ifs at e with hh
  · obtain ⟨tr,et⟩ := prev_at e
    obtain ⟨s,hs,es,rs⟩ := hh
    have eq := ((old_spec.mp ho i).2 ht hs (et.trans es.symm))
    exact (not_le.mpr tr) (eq ▸ rs)
  · have ert : r=t := Fin.ext (Nat.add_left_cancel e)
    exact hh ⟨t,ht,by rw [ert],by rw [ert]⟩

lemma primary_legal (ho : old E x S) (i r) : active x m i (primary E S i r) := by
  unfold primary
  split_ifs with hr
  · obtain ⟨t,ht,he,_⟩ := hr
    rcases (prev_facts (E := E) (h := i) (r := r)) with ⟨e,_⟩ | ⟨s,e,_⟩
    · exact Or.inl ⟨E t i,(old_spec.mp ho i).1 t ht,(congrArg Fin.val he).trans e.symm⟩
    · right
      have := s.isLt
      omega
  · right
    have := r.isLt
    omega

lemma chosen_primary (i r) : chosen E S (i,r) i = primary E S i r := by
  by_cases h : wants E S i r <;> simp [chosen,link,primary,h]
lemma chosen_aux {i h} (he : i ≠ h) (r) : chosen E S (h,r) i = tag n h r i := by
  simp [chosen,link,he]
lemma chosen_lt (h r) : chosen E S (h,r) h < n+m := link_primary_lt _ _ _
lemma chosen_legal (ho : old E x S) (i) (a : Slot m) : active x m i (chosen E S a i) := by
  rcases a with ⟨h,r⟩
  by_cases e : i=h
  · subst h
    rw [chosen_primary]
    exact primary_legal ho _ _
  · rw [chosen_aux e]
    have ht := tag_range n (Ne.symm e) r
    exact Or.inr ⟨by omega,ht.2⟩

lemma chosen_ext_ne (ho : old E x S) {t} (ht : t ∈ S) (i) (a : Slot m) :
    chosen E S a i ≠ ext n t i := by
  rcases a with ⟨h,r⟩
  by_cases e : i=h
  · subst h
    exact chosen_primary i r ▸ primary_avoids ho ht i r
  · rw [chosen_aux e,ext]
    have hh := (tag_range n (Ne.symm e) r).1
    have := t.isLt
    omega

lemma chosen_inj_at (i) : Function.Injective (fun a : Slot m => chosen E S a i) := by
  rintro ⟨h,r⟩ ⟨k,s⟩ e
  change chosen E S (h,r) i = chosen E S (k,s) i at e
  by_cases eh : i=h <;> by_cases ek : i=k
  · subst h
    subst k
    rw [chosen_primary,chosen_primary] at e
    rw [primary_inj i e]
  · subst h
    rw [chosen_aux ek] at e
    have := chosen_lt (E := E) (S := S) i r
    have := (tag_range n (Ne.symm ek) s).1
    omega
  · subst k
    rw [chosen_aux eh] at e
    have := chosen_lt (E := E) (S := S) i s
    have := (tag_range n (Ne.symm eh) r).1
    omega
  · rw [chosen_aux eh,chosen_aux ek] at e
    obtain ⟨rfl,rfl⟩ := tag_inj n (Ne.symm eh) (Ne.symm ek) r s e
    rfl

lemma lifted_pack (ho : old E x S) : pack E x (lifted E S) := by
  rw [pack_spec]
  constructor
  · intro u hu
    rcases mem_union.mp hu with ex|ch
    · obtain ⟨r,_,rfl⟩ := mem_image.mp ex
      exact mem_union_left _ (mem_image.mpr ⟨r,mem_univ _,rfl⟩)
    · obtain ⟨⟨h,r⟩,_,rfl⟩ := mem_image.mp ch
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨h,mem_univ _,mem_biUnion.mpr ⟨r,mem_univ _,?_⟩⟩
      by_cases e : wants E S h r <;> simp [chosen,e]
  · intro i
    constructor
    · intro u hu
      rcases mem_union.mp hu with ex|ch
      · obtain ⟨r,_,rfl⟩ := mem_image.mp ex
        have := r.isLt
        exact Or.inr ⟨by simp [ext],by dsimp [ext]; omega⟩
      · obtain ⟨a,_,rfl⟩ := mem_image.mp ch
        exact chosen_legal ho i a
    · intro u hu v hv eq
      rcases mem_union.mp hu with ex|ch <;> rcases mem_union.mp hv with ey|cy
      · obtain ⟨r,_,rfl⟩ := mem_image.mp ex
        obtain ⟨s,_,rfl⟩ := mem_image.mp ey
        exact congrArg (ext n) (Fin.ext (Nat.add_left_cancel eq))
      · obtain ⟨r,hr,rfl⟩ := mem_image.mp ex
        obtain ⟨b,_,rfl⟩ := mem_image.mp cy
        exact False.elim (chosen_ext_ne ho hr i b eq.symm)
      · obtain ⟨a,_,rfl⟩ := mem_image.mp ch
        obtain ⟨s,hs,rfl⟩ := mem_image.mp ey
        exact False.elim (chosen_ext_ne ho hs i a eq)
      · obtain ⟨a,_,rfl⟩ := mem_image.mp ch
        obtain ⟨b,_,rfl⟩ := mem_image.mp cy
        exact congrArg (chosen E S) (chosen_inj_at i eq)

lemma chosen_out (a : Slot m) : chosen E S a ∉ D n m := by
  intro h
  obtain ⟨s,_,e⟩ := mem_image.mp h
  exact link_ne_ext _ _ _ _ e.symm

lemma lifted_sel : sel (lifted E S) n m = S := by
  ext r
  simp only [sel,mem_filter,mem_univ,true_and,lifted,mem_union,mem_image]
  constructor
  · rintro (⟨s,hs,e⟩ | ⟨a,e⟩)
    · rwa [← ext_inj n e]
    · exact False.elim (link_ne_ext _ _ _ _ e)
  · exact fun hr => Or.inl ⟨_,hr,rfl⟩
lemma lifted_count : ((lifted E S) \ D n m).card = 3*m := by
  have e : (lifted E S) \ D n m = univ.image (chosen E S) := by
    ext u
    constructor
    · intro hu
      rcases mem_sdiff.mp hu with ⟨hh,nd⟩
      rcases mem_union.mp hh with hx | hx
      · obtain ⟨r,_,rfl⟩ := mem_image.mp hx
        exact False.elim (nd (mem_image.mpr ⟨r,mem_univ _,rfl⟩))
      · exact hx
    · intro hu
      obtain ⟨a,_,rfl⟩ := mem_image.mp hu
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩),chosen_out a⟩
  rw [e,card_image_of_injective _ (fun _ _ he => chosen_inj_at 0 (congrFun he 0))]
  simp [Slot]
end
end PEqualNP.Outside.L_lib_2412_aux

namespace PEqualNP.Outside.L_lib_2412_aux
open Finset
open scoped BigOperators
noncomputable section
open Classical
variable {n m : Nat} {E : Fin m → Fin 3 → Fin n} {x : Fin 3 → Finset (Fin n)} {W : Finset Triple}
def used (E : Fin m → Fin 3 → Fin n) (W : Finset Triple) (i : Fin 3) : Finset (Fin m) :=
  univ.filter (fun r => ∃ b, link E i r b ∈ W)
def actual (E : Fin m → Fin 3 → Fin n) (W : Finset Triple) (i : Fin 3) (r : Fin m) :=
  link E i r (if link E i r false ∈ W then false else true)
lemma actual_mem {i r} (hr : r ∈ used E W i) : actual E W i r ∈ W := by
  obtain ⟨_,b,hb⟩ := mem_filter.mp hr
  unfold actual
  split_ifs with hf
  · exact hf
  · cases b
    · exact False.elim (hf hb)
    · exact hb
lemma actual_inj (i) : Function.Injective (actual E W i) := fun _ _ e => (link_slot e).2
lemma actual_eq (hp : pack E x W) {i r b} (hw : link E i r b ∈ W) : actual E W i r = link E i r b := by
  have hu : r ∈ used E W i := mem_filter.mpr ⟨mem_univ _,b,hw⟩
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, k ≠ i := by fin_cases i <;> decide
  apply ((pack_spec.mp hp).2 k).2 (actual_mem hu) hw
  simp [actual,link,hk]

lemma number_links (hp : pack E x W) : (W \ D n m).card ≤ ∑ i, (used E W i).card := by
  let parts := fun i => (used E W i).image (actual E W i)
  have hs : W \ D n m ⊆ univ.biUnion parts := by
    intro u hu
    obtain ⟨hw,nd⟩ := mem_sdiff.mp hu
    rcases mem_union.mp (hp.1 hw) with hd | hl
    · contradiction
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
      obtain ⟨r,_,hr⟩ := mem_biUnion.mp hi
      rcases mem_insert.mp hr with eq|eq
      · subst u
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
          ⟨r,mem_filter.mpr ⟨mem_univ _,false,hw⟩,actual_eq hp hw⟩⟩
      · obtain rfl := mem_singleton.mp eq
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
          ⟨r,mem_filter.mpr ⟨mem_univ _,true,hw⟩,actual_eq hp hw⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))

def group (E : Fin m → Fin 3 → Fin n) (i : Fin 3) (j : Fin n) (A : Finset (Fin m)) :=
  A.filter (fun r => E r i = j)
def capacity (x : Fin 3 → Finset (Fin n)) (i : Fin 3) (j : Fin n) : Nat := if j ∈ x i then 1 else 0

lemma group_total (i : Fin 3) (A : Finset (Fin m)) : ∑ j, (group E i j A).card = A.card := by
  exact (card_eq_sum_card_fiberwise (f := fun r => E r i) (t := univ) (fun _ _ => mem_univ _)).symm

lemma active_below {i} {j : Fin n} (hh : active x m i j.val) : j ∈ x i := by
  rcases hh with ⟨b,hb,eq⟩ | ⟨lo,_⟩
  · exact Fin.ext eq ▸ hb
  · exact False.elim (Nat.not_le_of_gt j.isLt lo)

lemma local_capacity (hp : pack E x W) (i : Fin 3) (j : Fin n) :
    (group E i j (sel W n m)).card + (group E i j (used E W i)).card ≤
      (group E i j univ).card + capacity x i j := by
  let A := group E i j (sel W n m)
  let L := group E i j (used E W i)
  let V := group E i j univ
  let T := A.image (ext n) ∪ L.image (actual E W i)
  let names := V.image (fun r : Fin m => n+r.val)
  let root : Finset Nat := if j ∈ x i then {j.val} else ∅
  have hroot : root.card = capacity x i j := by
    by_cases hh : j ∈ x i <;> simp [root,capacity,hh]
  have hd : Disjoint (A.image (ext n)) (L.image (actual E W i)) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨s,_,rfl⟩ := mem_image.mp hu
    obtain ⟨r,_,he⟩ := mem_image.mp hv
    exact link_ne_ext _ _ _ _ he
  have hT : T.card = A.card+L.card := by
    rw [show T = _ ∪ _ from rfl,card_union_of_disjoint hd,card_image_of_injective _ (ext_inj n),
        card_image_of_injective _ (actual_inj i)]
  have ht : T ⊆ W := by
    intro u hu
    rcases mem_union.mp hu with ha|hl
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp (mem_filter.mp hr).1).2
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
      exact actual_mem (mem_filter.mp hr).1
  have hi : Set.InjOn (fun u : Triple => u i) (T : Set Triple) :=
    (((pack_spec.mp hp).2 i).2).mono ht
  have landed : T.image (fun u => u i) ⊆ names ∪ root := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    rcases mem_union.mp hu with ha|hl
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
      exact mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩,rfl⟩)
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
      obtain ⟨hur,er⟩ := mem_filter.mp hr
      have leg := ((pack_spec.mp hp).2 i).1 _ (actual_mem hur)
      obtain e | e : actual E W i r i = n+r.val ∨ actual E W i r i = prev E i r := by
        by_cases e : link E i r false ∈ W <;> simp [actual,link,e]
      · exact mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,er⟩,e.symm⟩)
      · rcases prev_facts (E := E) (h := i) (r := r) with ⟨e0,_⟩ | ⟨s,es,_,eg,_⟩
        · have ee : actual E W i r i = j.val := e.trans (e0.trans (congrArg Fin.val er))
          have hj := active_below (ee ▸ leg)
          exact mem_union_right _ (by simp [root,hj,ee])
        · exact mem_union_left _ (mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,eg.trans er⟩,
            (e.trans es).symm⟩)
  calc
    _ = (T.image (fun u => u i)).card := by rw [card_image_of_injOn hi,hT]
    _ ≤ (names ∪ root).card := card_le_card landed
    _ ≤ names.card+root.card := card_union_le _ _
    _ ≤ _ := by rw [hroot]; exact Nat.add_le_add_right card_image_le _

end
end PEqualNP.Outside.L_lib_2412_aux

namespace PEqualNP.Outside.L_lib_2412_aux
open Finset
open scoped BigOperators
noncomputable section
open Classical
variable {n m : Nat} {E : Fin m → Fin 3 → Fin n} {x : Fin 3 → Finset (Fin n)} {W : Finset Triple}

def rep (x : Fin 3 → Finset (Fin n)) (i : Fin 3) (j : Fin n) (A : Finset (Fin m)) : Finset (Fin m) :=
  if h : j ∈ x i ∧ A.Nonempty then {A.min' h.2} else ∅
def excess (E : Fin m → Fin 3 → Fin n) (x : Fin 3 → Finset (Fin n)) (W : Finset Triple)
    (i : Fin 3) (j : Fin n) :=
  let A := group E i j (sel W n m)
  A \ rep x i j A
def discarded (E : Fin m → Fin 3 → Fin n) (x : Fin 3 → Finset (Fin n)) (W : Finset Triple) :=
  univ.biUnion (fun i => univ.biUnion (fun j => excess E x W i j))

lemma in_rep {i j A} {r : Fin m} (hr : r ∈ rep x i j A) : j ∈ x i := by
  unfold rep at hr
  split_ifs at hr with h
  · exact h.1
  · simp at hr
lemma same_rep {i j A} {r s : Fin m} (hr : r ∈ rep x i j A) (hs : s ∈ rep x i j A) : r=s := by
  unfold rep at hr hs
  split_ifs at hr hs with h
  · exact (mem_singleton.mp hr).trans (mem_singleton.mp hs).symm
  · simp at hr
lemma retained_rep {r : Fin m} (hr : r ∈ sel W n m \ discarded E x W) (i) :
    r ∈ rep x i (E r i) (group E i (E r i) (sel W n m)) := by
  by_contra hn
  obtain ⟨hsel,hd⟩ := mem_sdiff.mp hr
  apply hd
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨E r i,mem_univ _,
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨hsel,rfl⟩,hn⟩⟩⟩
lemma retained_old : old E x (sel W n m \ discarded E x W) := by
  apply old_spec.mpr
  intro i
  constructor
  · exact fun r hr => in_rep (retained_rep hr i)
  · intro r hr s hs e
    have a := retained_rep hr i
    have b := retained_rep hs i
    change E r i = E s i at e
    rw [e] at a
    exact same_rep a b

lemma excess_bound (hp : pack E x W) (i : Fin 3) (j : Fin n) :
    (excess E x W i j).card + (group E i j (used E W i)).card ≤ (group E i j univ).card := by
  let A := group E i j (sel W n m)
  have hc := local_capacity hp i j
  change A.card + _ ≤ _ + capacity x i j at hc
  change (A \ rep x i j A).card + _ ≤ _
  by_cases ha : A.Nonempty
  · by_cases hj : j ∈ x i
    · have hr : {A.min' ha} ⊆ A := singleton_subset_iff.mpr (min'_mem _ ha)
      rw [rep,dif_pos ⟨hj,ha⟩,card_sdiff_of_subset hr,card_singleton]
      simp [capacity,hj] at hc
      have := card_pos.mpr ha
      omega
    · simpa [rep,hj,capacity] using hc
  · have he : A = ∅ := not_nonempty_iff_eq_empty.mp ha
    rw [he,empty_sdiff,card_empty,zero_add]
    apply card_le_card
    exact fun r hr => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩

lemma deficit_sum (hp : pack E x W) (i : Fin 3) :
    (∑ j, (excess E x W i j).card) + (used E W i).card ≤ m := by
  calc
    _ = ∑ j, ((excess E x W i j).card + (group E i j (used E W i)).card) := by
      rw [sum_add_distrib,group_total]
    _ ≤ ∑ j, (group E i j univ).card := sum_le_sum (fun j _ => excess_bound hp i j)
    _ = m := by rw [group_total]; simp
lemma total_loss (hp : pack E x W) :
    (discarded E x W).card + (W \ D n m).card ≤ 3*m := by
  have hd : (discarded E x W).card ≤ ∑ i, ∑ j, (excess E x W i j).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
  calc
    _ ≤ (∑ i, ∑ j, (excess E x W i j).card) + ∑ i, (used E W i).card :=
      Nat.add_le_add hd (number_links hp)
    _ = ∑ i, ((∑ j, (excess E x W i j).card) + (used E W i).card) :=
      sum_add_distrib.symm
    _ ≤ ∑ _ : Fin 3, m := sum_le_sum (fun i _ => deficit_sum hp i)
    _ = 3*m := by simp

lemma sum_loss (S Z : Finset (Fin m)) (w : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hw : ∀ r, w r ≤ H) : (∑ r ∈ S, w r) ≤ (∑ r ∈ S \ Z, w r) + Z.card*H := by
  let K := S \ Z
  have hk : K ⊆ S := sdiff_subset
  have hsub : S \ K ⊆ Z := by
    intro r hr
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hr
    by_contra hz
    exact hn (mem_sdiff.mpr ⟨hs,hz⟩)
  have hweights : ∑ r ∈ S \ K, w r ≤ (S \ K).card*H := by
    calc
      _ ≤ ∑ _ ∈ S \ K, H := sum_le_sum (fun r _ => hw r)
      _ = _ := by simp
  have hcards : ((S \ K).card : ℝ)*H ≤ Z.card*H :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hH
  calc
    _ = (∑ r ∈ S \ K, w r) + ∑ r ∈ K, w r := (sum_sdiff hk).symm
    _ ≤ _ := by linarith

theorem matching (E : Fin m → Fin 3 → Fin n) (x : Fin 3 → Finset (Fin n)) (H : ℝ)
    (w : Fin m → ℝ) (hH : 0 ≤ H) (hw : ∀ r, 0 ≤ w r ∧ w r ≤ H) (z : ℝ) :
    (∃ S, old E x S ∧ z ≤ ∑ r ∈ S, w r) ↔
      ∃ W, pack E x W ∧ z + 3*m*H ≤ (∑ r ∈ sel W n m, w r) + ((W \ D n m).card : ℝ)*H := by
  constructor
  · rintro ⟨S,hs,hz⟩
    refine ⟨lifted E S,lifted_pack hs,?_⟩
    rw [lifted_sel,lifted_count]
    push_cast
    linarith
  · rintro ⟨W,hp,hz⟩
    refine ⟨sel W n m \ discarded E x W,retained_old,?_⟩
    have h1 := sum_loss (sel W n m) (discarded E x W) w H hH (fun r => (hw r).2)
    have h2 : ((discarded E x W).card : ℝ) + ((W \ D n m).card : ℝ) ≤ 3*m :=
      by exact_mod_cast total_loss hp
    have h3 := mul_le_mul_of_nonneg_right h2 hH
    linarith [h3]
end
end PEqualNP.Outside.L_lib_2412_aux

open PEqualNP.Outside.L_lib_2412_aux in
theorem PEqualNP.Outside.L_lib_2412 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (E : Fin m → Fin 3 → Fin n), Function.Injective E →
  let T := Fin 3 → Nat
  let ext := fun (r : Fin m) (_ : Fin 3) => n+r.val
  let prev := fun (h : Fin 3) (r : Fin m) =>
    let J := Finset.univ.filter (fun s : Fin m => s < r ∧ E s h = E r h)
    if hp : J.Nonempty then n+(J.max' hp).val else (E r h).val
  let link := fun (h : Fin 3) (r : Fin m) (right : Bool) (i : Fin 3) =>
    if i = h then (if right then n+r.val else prev h r)
    else n+((h.val+3-i.val) % 3)*m+r.val
  let D : Finset T := Finset.univ.image ext
  let B := D ∪ Finset.univ.biUnion (fun h =>
    Finset.univ.biUnion (fun r => {link h r false, link h r true}))
  ∀ (x : Fin 3 → Finset (Fin n)) (H : ℝ) (w : Fin m → ℝ),
    0 ≤ H → (∀ r, 0 ≤ w r ∧ w r ≤ H) →
    let old := fun (S : Finset (Fin m)) => ∀ i j,
      (S.filter (fun r => E r i = j)).card ≤ if j ∈ x i then 1 else 0
    let active := fun (i : Fin 3) (j : Nat) =>
      (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+3*m)
    let pack := fun (W : Finset T) => W ⊆ B ∧ ∀ i j,
      (W.filter (fun u => u i = j)).card ≤ if active i j then 1 else 0
    let value := fun (W : Finset T) =>
      (∑ r ∈ Finset.univ.filter (fun s => ext s ∈ W), w r) +
        ((W \ D).card : ℝ)*H
    ∀ z : ℝ, (∃ S : Finset (Fin m), old S ∧ z ≤ ∑ r ∈ S, w r) ↔
      ∃ W : Finset T, pack W ∧ z + (3:ℝ)*m*H ≤ value W) := by
  classical
  refine fun n m E _ x H w hH hw z => ?_
  have hh := matching E x H w hH hw z
  have canonical (p : Fin m → Prop) (d : DecidablePred p) :
      @Finset.filter (Fin m) p d Finset.univ =
      @Finset.filter (Fin m) p (fun r => Classical.propDecidable (p r)) Finset.univ := by congr
  convert! hh using 0
  dsimp only [old, pack, active, sel, B, D, ext, link, prev, prior, tag]
  congr! <;> simp only [link,tag,prev,prior,canonical] <;> split_ifs <;> rfl
