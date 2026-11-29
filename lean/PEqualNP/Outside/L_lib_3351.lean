import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3351_aux
abbrev C := Fin 3
def swap (a : C) : C := if a=0 then 0 else if a=1 then 2 else 1
theorem swap_inj : Function.Injective swap := by unfold Function.Injective;decide +kernel
@[simp] theorem swap_zero : swap 0=0 := rfl
@[simp] theorem swap_swap : ∀ a,swap (swap a)=a := by decide +kernel
theorem swap_fixed : ∀ a : C,swap a=a ↔ a=0 := by decide +kernel
section
variable {V : Type} (f : V → List ℕ)
def ancestor (u v : V) := (f u).IsPrefix (f v)
theorem comparable {a b c : V} (ha : ancestor f a c) (hb : ancestor f b c)
    (sz : (f a).length≤(f b).length) : ancestor f a b := by
  change (f a).IsPrefix (f b)
  unfold ancestor at ha hb
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  conv_rhs => rw [hb,List.take_take,Nat.min_eq_left sz]
  exact ha
noncomputable def readAt (c : V → C) (v : V) (k : ℕ) : C := by
  classical
  exact if ex : ∃ u,ancestor f u v ∧ (f u).length=k+1 then c ex.choose else 0
theorem read_eq (inj : Function.Injective f) {u v : V} (uv : ancestor f u v)
    (pos : 0<(f u).length) (c : V → C) : readAt f c v ((f u).length-1)=c u := by
  classical
  let k := (f u).length-1
  have e : ∃ q,ancestor f q v ∧ (f q).length=k+1 := ⟨u,uv,by dsimp [k];omega⟩
  change (if ex : ∃ q,ancestor f q v ∧ (f q).length=k+1 then _ else _)=_
  rw [dite_eq_left e]
  apply congrArg c;apply inj
  have ⟨ord,len⟩:=e.choose_spec
  have eq : (f e.choose).length=(f u).length := by dsimp [k] at len;omega
  exact (comparable f ord uv eq.le).eq_of_length eq
noncomputable def word (c : V → C) (v : V) := List.ofFn (fun k : Fin (f v).length => readAt f c v k.val)
@[simp] theorem word_len (c : V → C) (v : V) : (word f c v).length=(f v).length := by simp [word]
theorem word_last (inj : Function.Injective f) (c : V → C) (v : V) (pos : 0<(f v).length) :
    (word f c v).getLast?=some (c v) := by
  rw [List.getLast?_eq_getElem?,word_len]
  have bd : (f v).length-1<(word f c v).length := by rw [word_len];omega
  rw [List.getElem?_eq_getElem bd]
  simp only [word,List.getElem_ofFn]
  rw [read_eq f inj (List.prefix_refl _) pos]
theorem common_agree (inj : Function.Injective f) (pos : ∀ u,0<(f u).length)
    {c d : V → C} {v w : V} (pref : (word f c v).IsPrefix (word f d w)) {u : V}
    (uv : ancestor f u v) (uw : ancestor f u w) : c u=d u := by
  let k:=(f u).length-1
  have bd : k<(word f c v).length := by rw [word_len];have := uv.length_le;have := pos u;dsimp [k];omega
  have eq:=pref.getElem bd
  simp only [word,List.getElem_ofFn] at eq
  exact (read_eq f inj uv (pos u) c).symm.trans (eq.trans (read_eq f inj uw (pos u) d))
theorem swapped_word (c : V → C) (v : V) : word f (swap ∘ c) v=(word f c v).map swap := by
  classical
  apply List.ext_getElem
  · simp [word]
  · intro i hi hj
    simp only [word,List.getElem_ofFn,List.getElem_map]
    unfold readAt
    split <;> rfl
end
end PEqualNP.Outside.L_lib_3351_aux


namespace PEqualNP.Outside.L_lib_3351_aux
open Finset
section
variable {V A : Type} [Fintype V] [DecidableEq A]
def proper (G : SimpleGraph V) (c : V → C) := ∀ u v,G.Adj u v → c u≠c v
def accepts (G : SimpleGraph V) (p : A → V) (S : Finset A) := ∃ c,proper G c ∧ ∀ i∈S,c (p i)≠0
def rescues (G : SimpleGraph V) (p : A → V) (T : Finset A) (i : A) (c : V → C) :=
  proper G c ∧ ∀ k∈T,k≠i → c (p k)≠0
theorem critical (G : SimpleGraph V) (p : A → V) (S : Finset A) (bad : ¬ accepts G p S) :
    ∃ T ⊆ S,¬ accepts G p T ∧ ∀ i∈T,∃ c,rescues G p T i c ∧ c (p i)=0 := by
  classical
  let B:=S.powerset.filter (fun T => ¬accepts G p T)
  have sin : S∈B := by simp [B,bad]
  obtain ⟨T,ht,minimal⟩ := B.exists_min_image card ⟨S,sin⟩
  obtain ⟨sub,reject⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp sub,reject,?_⟩
  intro i hi
  have acc : accepts G p (T.erase i) := by
    by_contra small
    have hb : T.erase i∈B := mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i T).trans (mem_powerset.mp sub)),small⟩
    exact (card_erase_lt_of_mem hi).not_ge (minimal _ hb)
  obtain ⟨c,pr,ok⟩:=acc
  have oth : ∀ k∈T,k≠i → c (p k)≠0 := fun k hk ne => ok k (mem_erase.mpr ⟨ne,hk⟩)
  refine ⟨c,⟨pr,oth⟩,?_⟩
  by_contra ne
  apply reject
  exact ⟨c,pr,fun k hk => by by_cases eq:k=i;exact eq ▸ ne;exact oth k hk eq⟩

theorem splice (G : SimpleGraph V) (p : A → V) (f : V → List ℕ)
    (cmp : ∀ v w,G.Adj v w → ancestor f v w ∨ ancestor f w v)
    {T : Finset A} {i j : A} (hi : i∈T) (hj : j∈T) (ij : i≠j)
    {c d : V → C} (hc : rescues G p T i c) (hd : rescues G p T j d)
    (agree : ∀ u,ancestor f u (p i) → ancestor f u (p j) → c u=d u) : accepts G p T := by
  classical
  by_cases ai : ancestor f (p i) (p j)
  · have fixed : c (p i)≠0 := (agree _ (List.prefix_refl _) ai).trans_ne (hd.2 i hi ij)
    refine ⟨c,hc.1,fun k hk => ?_⟩
    by_cases ki:k=i
    · simpa [ki] using fixed
    · exact hc.2 k hk ki
  let D:=univ.filter (fun u => ancestor f u (p i) ∧ ¬ancestor f u (p j))
  have pi : p i ∈ D := mem_filter.mpr ⟨mem_univ _,List.prefix_refl _,ai⟩
  obtain ⟨s,hs,least⟩ := D.exists_min_image (fun u => (f u).length) ⟨_,pi⟩
  obtain ⟨si,sj⟩ := (mem_filter.mp hs).2
  let inside (v : V) := ancestor f s v
  have boundary {v w : V} (vs : inside v) (ws : ¬inside w) (ed : G.Adj v w) : c w=d w := by
    obtain vw|wv := cmp _ _ ed
    · exact (ws (vs.trans vw)).elim
    · have lt : (f w).length<(f s).length := by
        by_contra! le
        exact ws (comparable f vs wv le)
      have before : ancestor f w s := comparable f wv vs lt.le
      have wi : ancestor f w (p i) := before.trans si
      apply agree w wi
      by_contra wj
      have mem : w∈D := mem_filter.mpr ⟨mem_univ _,wi,wj⟩
      exact lt.not_ge (least w mem)
  let mixed (v : V) := if inside v then d v else c v
  refine ⟨mixed,?_,?_⟩
  · intro v w ed
    by_cases a : inside v <;> by_cases b : inside w
    · simpa [mixed,a,b] using hd.1 v w ed
    · simpa [mixed,a,b,boundary a b ed] using hd.1 v w ed
    · simpa [mixed,a,b,boundary b a ed.symm] using hd.1 v w ed
    · simpa [mixed,a,b] using hc.1 v w ed
  · intro k hk
    by_cases ky : inside (p k)
    · have ne : k≠j := by rintro rfl;exact sj ky
      simpa [mixed,ky] using hd.2 k hk ne
    · have ne : k≠i := by rintro rfl;exact ky si
      simpa [mixed,ky] using hc.2 k hk ne
theorem swap_rescues (G : SimpleGraph V) (p : A → V) {T : Finset A} {i : A} {c : V → C}
    (h : rescues G p T i c) : rescues G p T i (swap ∘ c) := by
  refine ⟨fun v w e => swap_inj.ne (h.1 v w e),?_⟩
  intro k hk ne
  exact (swap_inj.ne (h.2 k hk ne)).trans_eq swap_zero
end
end PEqualNP.Outside.L_lib_3351_aux


namespace PEqualNP.Outside.L_lib_3351_aux
open Finset
def key (d : ℕ) (l : List C) (k : Fin d) := l.getD k.val 0
theorem tail_zero {l : List C} {d k : ℕ} (last : l.getLast?=some 0) (len : l.length≤d+1) (kbig : d≤k) :
    l.getD k 0=0 := by
  by_cases h:k<l.length
  · have e : l.length-1=k := by omega
    rw [List.getLast?_eq_getElem?,e] at last
    simp [List.getD_eq_getElem?_getD,last]
  · exact List.getD_eq_default _ _ (by omega)
theorem prefixes_of_key {x y : List C} {d : ℕ} (xlast : x.getLast?=some 0) (ylast : y.getLast?=some 0)
    (xs : x.length≤d+1) (ys : y.length≤d+1) (e : key d x=key d y) : x.IsPrefix y ∨ y.IsPrefix x := by
  have bits (k : ℕ) : x.getD k 0=y.getD k 0 := by
    by_cases h:k<d
    · exact congrFun e ⟨k,h⟩
    · rw [tail_zero xlast xs (by omega),tail_zero ylast ys (by omega)]
  have short {a b : List C} (le : a.length≤b.length) (same : ∀ k,a.getD k 0=b.getD k 0) : a.IsPrefix b := by
    rw [List.prefix_iff_getElem]
    refine ⟨le,?_⟩
    intro k h
    have hb : k<b.length := h.trans_le le
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,List.getElem?_eq_getElem hb] using same k
  rcases le_total x.length y.length with h|h
  · exact Or.inl (short h bits)
  · exact Or.inr (short h (fun k => (bits k).symm))
theorem key_swap (d : ℕ) (l : List C) : key d (l.map swap)=swap ∘ key d l := by
  funext k
  by_cases h:k.val<l.length
  · simp [key,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h]
  · have hn : l[k.val]?=none := List.getElem?_eq_none (by omega)
    simp [key,List.getD_eq_getElem?_getD,List.getElem?_map,hn]
theorem map_twice (l : List C) : (l.map swap).map swap=l := by simp [List.map_map,Function.comp_def]
theorem orbit_bound {A : Type} [Fintype A] (d : ℕ) (w : A → List C)
    (last : ∀ i,(w i).getLast?=some 0) (size : ∀ i,(w i).length≤d+1)
    (incomp : ∀ i j,i≠j → ¬(w i).IsPrefix (w j) ∧ ¬((w i).map swap).IsPrefix (w j)) :
    2*Fintype.card A≤3^d+1 := by
  classical
  let k (i : A) := key d (w i)
  let alt (i : A) := swap ∘ k i
  have kinj : Function.Injective k := by
    intro i j e;by_contra ne
    obtain p|p := prefixes_of_key (last i) (last j) (size i) (size j) e
    · exact (incomp i j ne).1 p
    · exact (incomp j i (Ne.symm ne)).1 p
  have ainj : Function.Injective alt := by
    intro i j e;apply kinj;funext t;exact swap_inj (congrFun e t)
  have meet (i j : A) (eq : alt i=k j) : i=j := by
    by_contra ne
    have em : key d ((w i).map swap)=key d (w j) := (key_swap _ _).trans eq
    have lastm : ((w i).map swap).getLast?=some 0 := by simp [last]
    obtain p|p := prefixes_of_key lastm (last j) (by simpa using size i) (size j) em
    · exact (incomp i j ne).2 p
    · apply (incomp j i (Ne.symm ne)).2
      simpa only [map_twice] using (p.map swap)
  let L:=univ.image k
  let R:=univ.image alt
  have inter : L ∩ R ⊆ {(fun _ : Fin d => (0:C))} := by
    intro a ha
    obtain ⟨u,v⟩ := mem_inter.mp ha
    obtain ⟨j,_,rfl⟩:=mem_image.mp u
    obtain ⟨i,_,e⟩:=mem_image.mp v
    obtain rfl:=meet i j e
    apply mem_singleton.mpr;funext t;exact (swap_fixed _).mp (congrFun e t)
  have sm : (L∩R).card≤1 := (card_le_card inter).trans_eq (card_singleton _)
  have total := card_union_add_card_inter L R
  have bound := card_le_univ (L∪R)
  have left : L.card=Fintype.card A := (card_image_of_injective univ kinj).trans card_univ
  have right : R.card=Fintype.card A := (card_image_of_injective univ ainj).trans card_univ
  rw [left,right] at total
  simp only [Fintype.card_fun,Fintype.card_fin] at bound
  omega
end PEqualNP.Outside.L_lib_3351_aux


namespace PEqualNP.Outside.L_lib_3351_aux
open Finset
theorem profile {n v : ℕ} (G : SimpleGraph (Fin v)) (p : Fin n → Fin v) (f : Fin v → List ℕ)
    (inj : Function.Injective f) (pos : ∀ u,0<(f u).length)
    (cmp : ∀ u w,G.Adj u w → ancestor f u w ∨ ancestor f w u) (S : Finset (Fin n)) (bad : ¬accepts G p S) :
    ∃ T ⊆ S, ¬accepts G p T ∧ ∃ W : Fin n → List C,
    (∀ i∈T,(W i).getLast?=some 0 ∧ (W i).length=(f (p i)).length) ∧
    (∀ i∈T,∀ j∈T,i≠j → ¬(W i).IsPrefix (W j) ∧ ¬((W i).map swap).IsPrefix (W j)) := by
  classical
  obtain ⟨T,sub,no,rescue⟩:=critical G p S bad
  let col (i : Fin n) : Fin v → C := if mem : i∈T then (rescue i mem).choose else fun _ => 0
  have spec (i : Fin n) (mem : i∈T) : rescues G p T i (col i) ∧ col i (p i)=0 := by
    simpa only [col,dite_eq_left mem] using (rescue i mem).choose_spec
  let W (i : Fin n) := word f (col i) (p i)
  refine ⟨T,sub,no,W,?_,?_⟩
  · intro i hi
    exact ⟨(word_last f inj _ _ (pos _)).trans (congrArg some (spec i hi).2),word_len _ _ _⟩
  · intro i hi j hj ne
    constructor
    · intro pref
      exact no (splice G p f cmp hi hj ne (spec i hi).1 (spec j hj).1 (fun _ a b => common_agree f inj pos pref a b))
    · intro pref
      change ((word f (col i) (p i)).map swap).IsPrefix (word f (col j) (p j)) at pref
      rw [←swapped_word] at pref
      exact no (splice G p f cmp hi hj ne (swap_rescues G p (spec i hi).1) (spec j hj).1
        (fun _ a b => common_agree f inj pos pref a b))
end PEqualNP.Outside.L_lib_3351_aux


theorem PEqualNP.Outside.L_lib_3351 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n v : Nat) (G : SimpleGraph (Fin v)) (p : Fin n → Fin v), Function.Injective p →
  ∀ f : Fin v → List Nat, Function.Injective f → (∀ u, 0 < (f u).length) →
    (∀ u w, G.Adj u w → (f u).IsPrefix (f w) ∨ (f w).IsPrefix (f u)) →
    let accepts := fun (S : Finset (Fin n)) =>
      ∃ c : Fin v → Fin 3, (∀ u w, G.Adj u w → c u ≠ c w) ∧ ∀ i ∈ S, c (p i) ≠ 0
    let swap := fun a : Fin 3 => if a = 0 then 0 else if a = 1 then (2 : Fin 3) else 1
    ∀ S : Finset (Fin n), ¬ accepts S → ∃ T : Finset (Fin n), T ⊆ S ∧ ¬ accepts T ∧
      (∃ w : Fin n → List (Fin 3),
        (∀ i ∈ T, (w i).getLast? = some 0 ∧ (w i).length ≤ (f (p i)).length) ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
          ¬ (w i).IsPrefix (w j) ∧ ¬ ((w i).map swap).IsPrefix (w j)) ∧
      ∀ r : Nat, 0 < r →
        2 * (T.filter (fun i => (f (p i)).length ≤ r)).card ≤ 3^(r-1)+1) := by
  classical
  intro n v G p _ f inj pos cmp accepted ex S bad
  obtain ⟨T,sub,no,W,shape,apart⟩ := L_lib_3351_aux.profile G p f inj pos cmp S bad
  have es : ex=L_lib_3351_aux.swap := by
    funext k
    dsimp only [ex,L_lib_3351_aux.swap]
    split_ifs <;> rfl
  rw [es]
  refine ⟨T,sub,no,⟨W,fun i hi => ⟨(shape i hi).1,(shape i hi).2.le⟩,apart⟩,?_⟩
  intro r hr
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  let B:=T.filter (fun i => (f (p i)).length≤d+1)
  have info (i : ↥B) : i.val∈T ∧ (f (p i.val)).length≤d+1 := Finset.mem_filter.mp i.property
  have bound := L_lib_3351_aux.orbit_bound d (fun i : ↥B => W i.val) (fun i => (shape _ (info i).1).1)
    (fun i => (shape _ (info i).1).2.le.trans (info i).2)
    (fun i j ne => apart _ (info i).1 _ (info j).1 (fun e => ne (Subtype.ext e)))
  simp only [Fintype.card_coe] at bound
  apply le_trans ?_ bound
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro i h
  simp only [B,Finset.mem_filter] at h ⊢
  exact h


