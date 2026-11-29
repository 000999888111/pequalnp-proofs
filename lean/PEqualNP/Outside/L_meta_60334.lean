import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60334_aux

open Finset
open scoped Classical

section MatchingValid

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

private lemma wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

private lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

private lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih, List.length_append]
    simp; omega

private lemma wiresFrom_getD_prefix (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (wiresFrom gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons, ih _ (by rw [List.length_append]; simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wiresFrom_snoc_last (gs : List Gate) (g : Gate) (w : List Bool) :
    (wiresFrom (gs ++ [g]) w).getD (w.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wiresFrom gs w).getD i false) := by
  rw [wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
  have hlen : (wiresFrom gs w).length = w.length + gs.length := wiresFrom_length gs w
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private lemma wiresFrom_getD_indep (gs : List Gate) (w : List Bool)
    (hind : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < w.length) (k : ℕ) (hk : k < gs.length) :
    (wiresFrom gs w).getD (w.length + k) false =
      (gs[k]'hk).op.eval ((gs[k]'hk).inputs.map fun i => w.getD i false) := by
  induction gs generalizing w k with
  | nil => simp at hk
  | cons g gs ih =>
    cases k with
    | zero =>
      rw [Nat.add_zero, wiresFrom_cons, wiresFrom_getD_prefix gs _ w.length (by simp)]
      simp only [List.getElem_cons_zero, List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    | succ k' =>
      rw [wiresFrom_cons]
      have hk' : k' < gs.length := by simpa using hk
      have hlen : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length = w.length + 1 := by simp
      have heq : w.length + (k' + 1) = (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length + k' := by omega
      rw [heq, ih _ (fun g' hg' i hi => by have := hind g' (List.mem_cons_of_mem _ hg') i hi; simp; omega) k' hk']
      simp only [List.getElem_cons_succ]
      congr 1
      refine List.map_congr_left (fun i hi => ?_)
      have hlt := hind (gs[k']'hk') (List.mem_cons_of_mem _ (List.getElem_mem hk')) i hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private lemma wiresFrom_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (hle : ∀ k, w1.getD k false ≤ w2.getD k false) :
    ∀ k, (wiresFrom gs w1).getD k false ≤ (wiresFrom gs w2).getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact hle
  | cons g gs ih =>
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or := hmono g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
      fun g' hg' => hmono g' (List.mem_cons_of_mem _ hg')
    have hval : g.op.eval (g.inputs.map fun i => w1.getD i false) ≤
        g.op.eval (g.inputs.map fun i => w2.getD i false) := by
      rcases hg with hop | hop
      · rw [hop]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, Bool.le_iff_imp]
        intro h1 b hb
        rcases hb with ⟨i, hi, rfl⟩
        have hbi : w1.getD i false = true := h1 _ ⟨i, hi, rfl⟩
        have := hle i
        rw [hbi] at this
        exact Bool.le_iff_imp.mp this rfl
      · rw [hop]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, Bool.le_iff_imp]
        rintro ⟨b, ⟨i, hi, rfl⟩, hbi⟩
        have := hle i
        rw [hbi] at this
        exact ⟨w2.getD i false, ⟨i, hi, rfl⟩, Bool.le_iff_imp.mp this rfl⟩
    rw [wiresFrom_cons, wiresFrom_cons]
    refine ih hgs _ _ (by simp [hlen]) (fun k => ?_)
    by_cases hk : k < w1.length
    · have hk2 : k < w2.length := hlen ▸ hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, List.getElem?_append_left hk2]
      exact hle k
    · by_cases heq : k = w1.length
      · subst heq
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, hlen,
          List.getElem?_append_right le_rfl, Nat.sub_self]
        simpa using hval
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega : (w1 ++ [_]).length ≤ k),
          List.getElem?_eq_none (by simp; omega : (w2 ++ [_]).length ≤ k)]
        exact le_rfl

private def appendFold (op : GateOp) (Llen : ℕ) : List Gate → ℕ → List ℕ → List Gate × ℕ
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let idx := Llen + gs.length
    appendFold op Llen (gs ++ [⟨op, [acc, w]⟩]) idx ws

private lemma appendFold_spec (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (Llen : ℕ) (gs : List Gate) (acc : ℕ) (ws : List ℕ)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hrb : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.and, []⟩).inputs, i < Llen + j)
    (hacc : acc < Llen + gs.length)
    (hws : ∀ w ∈ ws, w < Llen + gs.length) :
    let res := appendFold op Llen gs acc ws
    (∃ extra, res.1 = gs ++ extra) ∧
    (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
    (∀ j < res.1.length, ∀ i ∈ (res.1.getD j ⟨GateOp.and, []⟩).inputs, i < Llen + j) ∧
    res.2 < Llen + res.1.length ∧
    ∀ inp : List Bool, inp.length = Llen →
      (wiresFrom res.1 inp).getD res.2 false =
        ws.foldl (fun b w => op.eval [b, (wiresFrom gs inp).getD w false])
          ((wiresFrom gs inp).getD acc false) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨⟨[], by simp [appendFold]⟩, hmono, hrb, hacc, fun inp _ => rfl⟩
  | cons w ws ih =>
    set gnew : Gate := ⟨op, [acc, w]⟩
    set gs' := gs ++ [gnew]
    set idx := Llen + gs.length
    have hmono' : ∀ g ∈ gs', g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact hmono g h1
      · rw [List.mem_singleton.mp h2]
        exact ⟨by rcases hop with rfl | rfl <;> simp [gnew], by simp [gnew]⟩
    have hrb' : ∀ j < gs'.length, ∀ i ∈ (gs'.getD j ⟨GateOp.and, []⟩).inputs, i < Llen + j := by
      intro j hj i hi
      by_cases hjlt : j < gs.length
      · have hget : gs'.getD j ⟨GateOp.and, []⟩ = gs.getD j ⟨GateOp.and, []⟩ := by
          simp only [gs', List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
        rw [hget] at hi
        exact hrb j hjlt i hi
      · have hjeq : j = gs.length := by simp only [gs', List.length_append, List.length_singleton] at hj; omega
        subst hjeq
        have hget : gs'.getD gs.length ⟨GateOp.and, []⟩ = gnew := by
          simp only [gs', List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        rw [hget] at hi
        simp only [gnew, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h <;> rw [h]
        · exact hacc
        · exact hws w (List.mem_cons_self ..)
    have hacc' : idx < Llen + gs'.length := by simp [idx, gs']
    have hws' : ∀ w' ∈ ws, w' < Llen + gs'.length := fun w' hw' => by
      have := hws w' (List.mem_cons_of_mem _ hw')
      simp only [gs', List.length_append, List.length_singleton]; omega
    obtain ⟨⟨extra, hextra⟩, hm, hr, hout, heval⟩ := ih gs' idx hmono' hrb' hacc' hws'
    refine ⟨⟨gnew :: extra, by simpa [appendFold, gs', List.append_assoc] using hextra⟩, hm, hr, hout, ?_⟩
    intro inp hinp
    change (wiresFrom (appendFold op Llen gs' idx ws).1 inp).getD (appendFold op Llen gs' idx ws).2 false = _
    rw [heval inp hinp]
    have hpref : ∀ k < Llen + gs.length, (wiresFrom gs' inp).getD k false = (wiresFrom gs inp).getD k false := by
      intro k hk
      rw [show gs' = gs ++ [gnew] from rfl, wiresFrom_append]
      exact wiresFrom_getD_prefix [gnew] (wiresFrom gs inp) k (by rw [wiresFrom_length, hinp]; exact hk)
    have hidx_val : (wiresFrom gs' inp).getD idx false =
        op.eval [(wiresFrom gs inp).getD acc false, (wiresFrom gs inp).getD w false] := by
      rw [show gs' = gs ++ [gnew] from rfl, show idx = inp.length + gs.length by omega]
      exact wiresFrom_snoc_last gs gnew inp
    rw [hidx_val]
    have hfold_eq : ∀ (l : List ℕ) (b : Bool), (∀ x ∈ l, x < Llen + gs.length) →
        l.foldl (fun b x => op.eval [b, (wiresFrom gs' inp).getD x false]) b =
        l.foldl (fun b x => op.eval [b, (wiresFrom gs inp).getD x false]) b := by
      intro l
      induction l with
      | nil => intro b _; rfl
      | cons x xs ih2 =>
        intro b hxl
        simp only [List.foldl_cons]
        rw [hpref x (hxl x (List.mem_cons_self ..))]
        exact ih2 _ (fun y hy => hxl y (List.mem_cons_of_mem _ hy))
    exact hfold_eq ws _ (fun y hy => hws y (List.mem_cons_of_mem _ hy))

private lemma foldl_and_eq (l : List ℕ) (val : ℕ → Bool) (b : Bool) :
    l.foldl (fun acc w => GateOp.and.eval [acc, val w]) b =
      (b && l.all (fun w => val w)) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    cases b <;> cases val x <;> simp

private abbrev MV (n : ℕ) := Fin n × Bool
private abbrev MX (n : ℕ) := Finset (MV n)

private def mbit {n : ℕ} (v : MV n) (x : MX n) : Bool := decide (v ∈ x)
private def mneg {n : ℕ} (v : MV n) (x : MX n) : Bool := !(mbit v x)
private def msame {n : ℕ} (j : Fin n) (x : MX n) : Bool := mbit (j, false) x == mbit (j, true) x
private def mdiff {n : ℕ} (j : Fin n) (x : MX n) : Bool := !(msame j x)
private def mzz {n : ℕ} (j : Fin n) (x : MX n) : Bool := mneg (j, false) x && mneg (j, true) x
private def mdir {n : ℕ} (j : Fin n) (s : Bool) (x : MX n) : Bool := mbit (j, s) x && mneg (j, !s) x
private def mzo {n : ℕ} (j : Fin n) (x : MX n) : Bool := mneg (j, false) x && mbit (j, true) x

private lemma mdir_true_eq_mzo {n : ℕ} (j : Fin n) : mdir j true = mzo j := by
  funext x
  simp only [mdir, mzo, Bool.not_true, Bool.and_comm]

private noncomputable def mraw (n : ℕ) : Finset (MX n → Bool) :=
  {fun _ => false, fun _ => true} ∪
    Finset.univ.image mbit ∪ Finset.univ.image msame ∪ Finset.univ.image mdiff

private noncomputable def mneed (n : ℕ) : Finset (MX n → Bool) :=
  Finset.univ.image mneg ∪
    Finset.univ.image mzz ∪
    Finset.univ.image (fun j => mdir j false) ∪
    Finset.univ.image mzo

private def mfits {n : ℕ} (A : Finset (MX n)) (S : Finset (MV n)) (g : ℕ) : Prop :=
  let L := (mraw n ∪ S.image mneg).toList
  ∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧
    C.output < L.length + C.size ∧ C.size ≤ g ∧
    ∀ target ∈ mneed n, ∃ t < L.length + C.size,
      ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x

private def mcover {n : ℕ} (S : Finset (MV n)) : Prop :=
  ∀ i : Fin n, (i, false) ∈ S ∨ (i, true) ∈ S

private def mtested {n : ℕ} (A : Finset (MX n)) : Prop :=
  ∀ i : Fin n, ∃ u ∈ A, (i, false) ∉ u ∧ (i, true) ∉ u ∧
    insert (i, false) (insert (i, true) u) ∈ A

private def mseparates {n : ℕ} (A : Finset (MX n)) : Prop :=
  (∀ f ∈ mneed n, ∀ g ∈ mneed n, f ≠ g → ∃ x ∈ A, f x ≠ g x) ∧
  (∀ f ∈ mneed n, ∀ g ∈ mraw n, ∃ x ∈ A, f x ≠ g x)

private lemma mneg_inj {n : ℕ} : Function.Injective (@mneg n) := by
  intro v1 v2 h
  have h1 := congrFun h {v1}
  by_contra hne
  have hne' : v2 ≠ v1 := fun he => hne he.symm
  simp [mneg, mbit, hne'] at h1

private lemma mzz_inj {n : ℕ} : Function.Injective (@mzz n) := by
  intro i j h
  have h1 := congrFun h {(i, false)}
  by_cases hij : j = i
  · exact hij.symm
  · simp [mzz, mneg, mbit, hij] at h1

private lemma mdir_false_inj {n : ℕ} : Function.Injective (fun j : Fin n => mdir j false) := by
  intro i j h
  have h1 := congrFun h {(i, false)}
  by_cases hij : j = i
  · exact hij.symm
  · simp [mdir, mneg, mbit, hij] at h1

private lemma mzo_inj {n : ℕ} : Function.Injective (@mzo n) := by
  intro i j h
  have h1 := congrFun h {(i, true)}
  by_cases hij : j = i
  · exact hij.symm
  · simp [mzo, mneg, mbit, hij] at h1

private lemma mneg_ne_mzz {n : ℕ} (v : MV n) (j : Fin n) : mneg v ≠ mzz j := by
  intro h
  have h1 := congrFun h {v}
  simp only [mneg, mbit, mzz, Finset.mem_singleton, decide_true, Bool.not_true] at h1
  have hvj : j = v.1 := by
    by_contra hne
    have h0 : (j, false) ≠ v := fun he => hne (congrArg Prod.fst he)
    have h2 : (j, true) ≠ v := fun he => hne (congrArg Prod.fst he)
    simp [h0, h2] at h1
  subst hvj
  have h2 := congrFun h {(v.1, !v.2)}
  rcases v with ⟨i, b⟩
  cases b <;> simp [mneg, mbit, mzz] at h2

private lemma mneed_parts_disj {n : ℕ} :
    Disjoint (Finset.univ.image (@mneg n)) (Finset.univ.image (@mzz n)) ∧
    Disjoint (Finset.univ.image (@mneg n) ∪ Finset.univ.image (@mzz n))
      (Finset.univ.image (fun j : Fin n => mdir j false)) ∧
    Disjoint (Finset.univ.image (@mneg n) ∪ Finset.univ.image (@mzz n) ∪
      Finset.univ.image (fun j : Fin n => mdir j false)) (Finset.univ.image (@mzo n)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
    exact mneg_ne_mzz v j heq.symm
  · rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h | h
    · rcases Finset.mem_image.mp h with ⟨v, _, heq⟩
      have := congrFun heq ∅; simp [mneg, mbit, mdir] at this
    · rcases Finset.mem_image.mp h with ⟨k, _, heq⟩
      have := congrFun heq ∅; simp [mzz, mneg, mbit, mdir] at this
  · rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h | h
      · rcases Finset.mem_image.mp h with ⟨v, _, heq⟩
        have := congrFun heq ∅; simp [mneg, mbit, mzo] at this
      · rcases Finset.mem_image.mp h with ⟨k, _, heq⟩
        have := congrFun heq ∅; simp [mzz, mneg, mbit, mzo] at this
    · rcases Finset.mem_image.mp h3 with ⟨k, _, heq⟩
      have := congrFun heq {(k, false)}; simp [mdir, mzo, mneg, mbit] at this

private lemma mneed_card (n : ℕ) : (mneed n).card = 5 * n := by
  obtain ⟨hd1, hd2, hd3⟩ := @mneed_parts_disj n
  change (Finset.univ.image (@mneg n) ∪ Finset.univ.image (@mzz n) ∪
    Finset.univ.image (fun j : Fin n => mdir j false) ∪ Finset.univ.image (@mzo n)).card = 5 * n
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ mneg_inj,
    Finset.card_image_of_injective _ mzz_inj,
    Finset.card_image_of_injective _ mdir_false_inj,
    Finset.card_image_of_injective _ mzo_inj]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

private lemma mneed_ne_mraw {n : ℕ} {f g : MX n → Bool} (hf : f ∈ mneed n) (hg : g ∈ mraw n) :
    f ≠ g := by
  intro heq
  subst heq
  have h1 : (∃ v : MV n, mneg v = f) ∨ (∃ j : Fin n, mzz j = f) ∨
      (∃ j : Fin n, mdir j false = f) ∨ (∃ j : Fin n, mzo j = f) := by
    simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    tauto
  have h2 : (f = fun _ => false) ∨ (f = fun _ => true) ∨ (∃ w : MV n, mbit w = f) ∨
      (∃ k : Fin n, msame k = f) ∨ (∃ k : Fin n, mdiff k = f) := by
    simp only [mraw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hg
    tauto
  rcases h1 with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rcases h2 with h | h | ⟨w, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · have := congrFun h ∅; simp [mneg, mbit] at this
    · have := congrFun h {v}; simp [mneg, mbit] at this
    · have := congrFun h ∅; simp [mneg, mbit] at this
    · have := congrFun h {(v.1, false), (v.1, true)}
      rcases v with ⟨i, b⟩
      cases b <;> by_cases hik : k = i <;> simp [mneg, mbit, msame, hik] at this
    · have := congrFun h ∅; simp [mneg, mbit, mdiff, msame] at this
  · rcases h2 with h | h | ⟨w, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · have := congrFun h ∅; simp [mzz, mneg, mbit] at this
    · have := congrFun h {(j, false)}; simp [mzz, mneg, mbit] at this
    · have := congrFun h ∅; simp [mzz, mneg, mbit] at this
    · have := congrFun h {(j, false), (j, true)}
      by_cases hkj : k = j <;> simp [mzz, mneg, mbit, msame, hkj] at this
    · have := congrFun h ∅; simp [mzz, mneg, mbit, mdiff, msame] at this
  · rcases h2 with h | h | ⟨w, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · have := congrFun h {(j, false)}; simp [mdir, mneg, mbit] at this
    · have := congrFun h ∅; simp [mdir, mneg, mbit] at this
    · have := congrFun h {(w.1, false), (w.1, true)}
      rcases w with ⟨k, b⟩
      cases b <;> by_cases hjk : j = k <;> simp [mdir, mneg, mbit, hjk] at this
    · have := congrFun h ∅; simp [mdir, mneg, mbit, msame] at this
    · have := congrFun h {(k, true)}
      by_cases hjk : j = k <;> simp [mdir, mneg, mbit, mdiff, msame, hjk] at this
  · rcases h2 with h | h | ⟨w, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · have := congrFun h {(j, true)}; simp [mzo, mneg, mbit] at this
    · have := congrFun h ∅; simp [mzo, mneg, mbit] at this
    · have := congrFun h {(w.1, false), (w.1, true)}
      rcases w with ⟨k, b⟩
      cases b <;> by_cases hjk : j = k <;> simp [mzo, mneg, mbit, hjk] at this
    · have := congrFun h ∅; simp [mzo, mneg, mbit, msame] at this
    · have := congrFun h {(k, false)}
      by_cases hjk : j = k <;> simp [mzo, mneg, mbit, mdiff, msame, hjk] at this

private lemma mtested_univ (n : ℕ) : mtested (Finset.univ : Finset (MX n)) := by
  intro i
  exact ⟨∅, Finset.mem_univ _, by simp, by simp, Finset.mem_univ _⟩

private lemma mseparates_univ (n : ℕ) : mseparates (Finset.univ : Finset (MX n)) := by
  constructor
  · intro f _ g _ hne
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    exact ⟨x, Finset.mem_univ x, hx⟩
  · intro f hf g hg
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (mneed_ne_mraw hf hg)
    exact ⟨x, Finset.mem_univ x, hx⟩

private lemma mfits_mono {n : ℕ} {A B : Finset (MX n)} (hAB : A ⊆ B) {S : Finset (MV n)} {g : ℕ}
    (h : mfits B S g) : mfits A S g := by
  rcases h with ⟨C, hm, hr, ho, hs, hcomp⟩
  refine ⟨C, hm, hr, ho, hs, fun f hf => ?_⟩
  rcases hcomp f hf with ⟨t, ht, hv⟩
  exact ⟨t, ht, fun x hx => hv x (hAB hx)⟩

private lemma mfits_of_cover {n : ℕ} (S : Finset (MV n)) (g : ℕ)
    (hcov : mcover S) (hsize : 5 * n - S.card ≤ g) :
    mfits (Finset.univ : Finset (MX n)) S g := by
  set L : List (MX n → Bool) := (mraw n ∪ S.image mneg).toList
  have hmemL : ∀ f : MX n → Bool, f ∈ mraw n ∪ S.image mneg →
      ∃ k < L.length, ∀ x : MX n, (L.map (fun col => col x)).getD k false = f x := by
    intro f hf
    have hfL : f ∈ L := Finset.mem_toList.mpr hf
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hfL
    refine ⟨k, hk, fun x => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hget]
  have hLpos : 0 < L.length := by
    have hmem : (fun _ : MX n => false) ∈ L := Finset.mem_toList.mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
    exact List.length_pos_of_mem hmem
  have hbitL : ∀ v : MV n, mbit v ∈ mraw n ∪ S.image mneg := fun v =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))))
  have hsameL : ∀ i : Fin n, msame i ∈ mraw n ∪ S.image mneg := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hdiffL : ∀ i : Fin n, mdiff i ∈ mraw n ∪ S.image mneg := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hnegL : ∀ v : MV n, v ∈ S → mneg v ∈ mraw n ∪ S.image mneg := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  let edgeCost : Fin n → ℕ := fun i =>
    5 - ((if (i, false) ∈ S then 1 else 0) + (if (i, true) ∈ S then 1 else 0))
  have hbuild_edges : ∀ (es : List (Fin n)) (gs : List Gate),
      (∀ gt ∈ gs, gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gt.inputs.length ≤ 2) →
      (∀ j < gs.length, ∀ w ∈ (gs.getD j ⟨GateOp.and, []⟩).inputs, w < L.length + j) →
      ∃ gs' : List Gate,
        (∃ extra, gs' = gs ++ extra ∧ extra.length = (es.map edgeCost).sum) ∧
        (∀ gt ∈ gs', gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gt.inputs.length ≤ 2) ∧
        (∀ j < gs'.length, ∀ w ∈ (gs'.getD j ⟨GateOp.and, []⟩).inputs, w < L.length + j) ∧
        ∀ i ∈ es,
          (∃ t < L.length + gs'.length, ∀ x, (wiresFrom gs' (L.map (fun col => col x))).getD t false = mneg (i, false) x) ∧
          (∃ t < L.length + gs'.length, ∀ x, (wiresFrom gs' (L.map (fun col => col x))).getD t false = mneg (i, true) x) ∧
          (∃ t < L.length + gs'.length, ∀ x, (wiresFrom gs' (L.map (fun col => col x))).getD t false = mzz i x) ∧
          (∃ t < L.length + gs'.length, ∀ x, (wiresFrom gs' (L.map (fun col => col x))).getD t false = mdir i false x) ∧
          (∃ t < L.length + gs'.length, ∀ x, (wiresFrom gs' (L.map (fun col => col x))).getD t false = mzo i x) := by
    intro es
    induction es with
    | nil =>
      intro gs hm hr
      exact ⟨gs, ⟨[], by simp⟩, hm, hr, by simp⟩
    | cons i rest ih =>
      intro gs hm hr
      obtain ⟨kB0, hkB0, hkB0v⟩ := hmemL _ (hbitL (i, false))
      obtain ⟨kB1, hkB1, hkB1v⟩ := hmemL _ (hbitL (i, true))
      obtain ⟨kS, hkS, hkSv⟩ := hmemL _ (hsameL i)
      obtain ⟨kD, hkD, hkDv⟩ := hmemL _ (hdiffL i)
      have hstep : ∃ ex1 : List Gate,
          ex1.length = edgeCost i ∧
          (∀ gt ∈ gs ++ ex1, gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gt.inputs.length ≤ 2) ∧
          (∀ j < (gs ++ ex1).length, ∀ w ∈ ((gs ++ ex1).getD j ⟨GateOp.and, []⟩).inputs, w < L.length + j) ∧
          (∃ t < L.length + (gs ++ ex1).length, ∀ x, (wiresFrom (gs ++ ex1) (L.map (fun col => col x))).getD t false = mneg (i, false) x) ∧
          (∃ t < L.length + (gs ++ ex1).length, ∀ x, (wiresFrom (gs ++ ex1) (L.map (fun col => col x))).getD t false = mneg (i, true) x) ∧
          (∃ t < L.length + (gs ++ ex1).length, ∀ x, (wiresFrom (gs ++ ex1) (L.map (fun col => col x))).getD t false = mzz i x) ∧
          (∃ t < L.length + (gs ++ ex1).length, ∀ x, (wiresFrom (gs ++ ex1) (L.map (fun col => col x))).getD t false = mdir i false x) ∧
          (∃ t < L.length + (gs ++ ex1).length, ∀ x, (wiresFrom (gs ++ ex1) (L.map (fun col => col x))).getD t false = mzo i x) := by
        have hpref_inp : ∀ (gs0 : List Gate) (k : ℕ) (hk : k < L.length) (x : MX n),
            (wiresFrom gs0 (L.map (fun col => col x))).getD k false = (L.map (fun col => col x)).getD k false :=
          fun gs0 k hk x => wiresFrom_getD_prefix gs0 _ k (by simp [hk])
        by_cases h0 : (i, false) ∈ S
        · by_cases h1 : (i, true) ∈ S
          · obtain ⟨kN0, hkN0, hkN0v⟩ := hmemL _ (hnegL (i, false) h0)
            obtain ⟨kN1, hkN1, hkN1v⟩ := hmemL _ (hnegL (i, true) h1)
            let g0 : Gate := ⟨GateOp.and, [kN0, kN1]⟩
            let g1 : Gate := ⟨GateOp.and, [kB0, kN1]⟩
            let g2 : Gate := ⟨GateOp.and, [kN0, kB1]⟩
            let ex1 : List Gate := [g0, g1, g2]
            refine ⟨ex1, by simp [ex1, edgeCost, h0, h1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro gt hgt
              rcases List.mem_append.mp hgt with h | h
              · exact hm gt h
              · simp only [ex1, List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl | rfl <;> simp [g0, g1, g2]
            · intro j hj w hw
              by_cases hjlt : j < gs.length
              · have : (gs ++ ex1).getD j ⟨GateOp.and, []⟩ = gs.getD j ⟨GateOp.and, []⟩ := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
                rw [this] at hw; exact hr j hjlt w hw
              · have hge : gs.length ≤ j := Nat.le_of_not_lt hjlt
                have hdiff_lt : j - gs.length < 3 := by simp [ex1] at hj; omega
                have hget : (gs ++ ex1).getD j ⟨GateOp.and, []⟩ = ex1.getD (j - gs.length) ⟨GateOp.and, []⟩ := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
                rw [hget] at hw
                rcases (show j - gs.length = 0 ∨ j - gs.length = 1 ∨ j - gs.length = 2 by omega) with h | h | h
                · rw [h] at hw; simp [ex1, g0] at hw; rcases hw with rfl | rfl <;> omega
                · rw [h] at hw; simp [ex1, g1] at hw; rcases hw with rfl | rfl <;> omega
                · rw [h] at hw; simp [ex1, g2] at hw; rcases hw with rfl | rfl <;> omega
            · refine ⟨kN0, by omega, fun x => ?_⟩
              rw [hpref_inp _ _ hkN0 x, hkN0v x]
            · refine ⟨kN1, by omega, fun x => ?_⟩
              rw [hpref_inp _ _ hkN1 x, hkN1v x]
            · refine ⟨L.length + gs.length, by simp only [ex1, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
              rw [show gs ++ ex1 = (gs ++ [g0]) ++ [g1, g2] by simp [ex1], wiresFrom_append,
                wiresFrom_getD_prefix [g1, g2] _ _ (by rw [wiresFrom_length, List.length_map]; simp),
                show L.length + gs.length = (L.map (fun col => col x)).length + gs.length by simp,
                wiresFrom_snoc_last gs g0]
              simp only [g0, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true, hpref_inp gs kN0 hkN0 x, hpref_inp gs kN1 hkN1 x, hkN0v x, hkN1v x]
              rfl
            · refine ⟨L.length + gs.length + 1, by simp only [ex1, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
              rw [show gs ++ ex1 = ((gs ++ [g0]) ++ [g1]) ++ [g2] by simp [ex1], wiresFrom_append,
                wiresFrom_getD_prefix [g2] _ _ (by rw [wiresFrom_length, List.length_map]; simp; omega),
                show L.length + gs.length + 1 = (L.map (fun col => col x)).length + (gs ++ [g0]).length by simp; omega,
                wiresFrom_snoc_last (gs ++ [g0]) g1]
              simp only [g1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true, hpref_inp (gs ++ [g0]) kB0 hkB0 x, hpref_inp (gs ++ [g0]) kN1 hkN1 x,
                hkB0v x, hkN1v x]
              rfl
            · refine ⟨L.length + gs.length + 2, by simp only [ex1, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
              rw [show gs ++ ex1 = (gs ++ [g0, g1]) ++ [g2] by simp [ex1],
                show L.length + gs.length + 2 = (L.map (fun col => col x)).length + (gs ++ [g0, g1]).length by simp; omega,
                wiresFrom_snoc_last (gs ++ [g0, g1]) g2]
              simp only [g2, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true, hpref_inp (gs ++ [g0, g1]) kN0 hkN0 x, hpref_inp (gs ++ [g0, g1]) kB1 hkB1 x,
                hkN0v x, hkB1v x]
              rfl
          · obtain ⟨kN0, hkN0, hkN0v⟩ := hmemL _ (hnegL (i, false) h0)
            let m := L.length + gs.length
            let g0 : Gate := ⟨GateOp.and, [kN0, kS]⟩
            let g1 : Gate := ⟨GateOp.and, [kB0, kD]⟩
            let g2 : Gate := ⟨GateOp.and, [kN0, kD]⟩
            let g3 : Gate := ⟨GateOp.or, [m, m + 1]⟩
            let ex1 : List Gate := [g0, g1, g2, g3]
            have hzz_eq : ∀ x, (mneg (i, false) x && msame i x) = mzz i x := fun x => by
              simp only [mzz, mneg, msame]; cases mbit (i, false) x <;> cases mbit (i, true) x <;> rfl
            have hdir_eq : ∀ x, (mbit (i, false) x && mdiff i x) = mdir i false x := fun x => by
              simp only [mdir, mneg, mdiff, msame, Bool.not_false]; cases mbit (i, false) x <;> cases mbit (i, true) x <;> rfl
            have hzo_eq : ∀ x, (mneg (i, false) x && mdiff i x) = mzo i x := fun x => by
              simp only [mzo, mneg, mdiff, msame]; cases mbit (i, false) x <;> cases mbit (i, true) x <;> rfl
            have hneg1_eq : ∀ x, (mzz i x || mdir i false x) = mneg (i, true) x := fun x => by
              simp only [mzz, mdir, mneg, Bool.not_false]; cases mbit (i, false) x <;> cases mbit (i, true) x <;> rfl
            refine ⟨ex1, by simp [ex1, edgeCost, h0, h1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro gt hgt
              rcases List.mem_append.mp hgt with h | h
              · exact hm gt h
              · simp only [ex1, List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl | rfl | rfl <;> simp [g0, g1, g2, g3]
            · intro j hj w hw
              by_cases hjlt : j < gs.length
              · have : (gs ++ ex1).getD j ⟨GateOp.and, []⟩ = gs.getD j ⟨GateOp.and, []⟩ := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
                rw [this] at hw; exact hr j hjlt w hw
              · have hge : gs.length ≤ j := Nat.le_of_not_lt hjlt
                have hdiff_lt : j - gs.length < 4 := by simp [ex1] at hj; omega
                have hget : (gs ++ ex1).getD j ⟨GateOp.and, []⟩ = ex1.getD (j - gs.length) ⟨GateOp.and, []⟩ := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
                rw [hget] at hw
                rcases (show j - gs.length = 0 ∨ j - gs.length = 1 ∨ j - gs.length = 2 ∨ j - gs.length = 3 by omega) with h | h | h | h
                · rw [h] at hw; simp [ex1, g0] at hw; rcases hw with rfl | rfl <;> omega
                · rw [h] at hw; simp [ex1, g1] at hw; rcases hw with rfl | rfl <;> omega
                · rw [h] at hw; simp [ex1, g2] at hw; rcases hw with rfl | rfl <;> omega
                · rw [h] at hw; simp [ex1, g3, m] at hw; rcases hw with rfl | rfl <;> omega
            · refine ⟨kN0, by omega, fun x => ?_⟩
              rw [hpref_inp _ _ hkN0 x, hkN0v x]
            · refine ⟨m + 3, by simp only [ex1, m, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
              have hv0 : (wiresFrom (gs ++ [g0, g1, g2]) (L.map (fun col => col x))).getD m false = mzz i x := by
                rw [show gs ++ [g0, g1, g2] = (gs ++ [g0]) ++ [g1, g2] by simp, wiresFrom_append,
                  wiresFrom_getD_prefix [g1, g2] _ m (by rw [wiresFrom_length, List.length_map]; simp [m]),
                  show m = (L.map (fun col => col x)).length + gs.length by simp [m],
                  wiresFrom_snoc_last gs g0]
                simp only [g0, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                  id_eq, Bool.and_true, hpref_inp gs kN0 hkN0 x, hpref_inp gs kS hkS x, hkN0v x, hkSv x]
                exact hzz_eq x
              have hv1 : (wiresFrom (gs ++ [g0, g1, g2]) (L.map (fun col => col x))).getD (m + 1) false = mdir i false x := by
                rw [show gs ++ [g0, g1, g2] = ((gs ++ [g0]) ++ [g1]) ++ [g2] by simp, wiresFrom_append,
                  wiresFrom_getD_prefix [g2] _ (m + 1) (by rw [wiresFrom_length, List.length_map]; simp [m]; omega),
                  show m + 1 = (L.map (fun col => col x)).length + (gs ++ [g0]).length by simp [m]; omega,
                  wiresFrom_snoc_last (gs ++ [g0]) g1]
                simp only [g1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                  id_eq, Bool.and_true, hpref_inp (gs ++ [g0]) kB0 hkB0 x, hpref_inp (gs ++ [g0]) kD hkD x,
                  hkB0v x, hkDv x]
                exact hdir_eq x
              rw [show gs ++ ex1 = (gs ++ [g0, g1, g2]) ++ [g3] by simp [ex1],
                show m + 3 = (L.map (fun col => col x)).length + (gs ++ [g0, g1, g2]).length by simp [m]; omega,
                wiresFrom_snoc_last (gs ++ [g0, g1, g2]) g3]
              simp only [g3, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                id_eq, Bool.or_false, hv0, hv1]
              exact hneg1_eq x
            · refine ⟨m, by simp only [ex1, m, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
              rw [show gs ++ ex1 = (gs ++ [g0]) ++ [g1, g2, g3] by simp [ex1], wiresFrom_append,
                wiresFrom_getD_prefix [g1, g2, g3] _ m (by rw [wiresFrom_length, List.length_map]; simp [m]),
                show m = (L.map (fun col => col x)).length + gs.length by simp [m],
                wiresFrom_snoc_last gs g0]
              simp only [g0, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true, hpref_inp gs kN0 hkN0 x, hpref_inp gs kS hkS x, hkN0v x, hkSv x]
              exact hzz_eq x
            · refine ⟨m + 1, by simp only [ex1, m, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
              rw [show gs ++ ex1 = ((gs ++ [g0]) ++ [g1]) ++ [g2, g3] by simp [ex1], wiresFrom_append,
                wiresFrom_getD_prefix [g2, g3] _ (m + 1) (by rw [wiresFrom_length, List.length_map]; simp [m]; omega),
                show m + 1 = (L.map (fun col => col x)).length + (gs ++ [g0]).length by simp [m]; omega,
                wiresFrom_snoc_last (gs ++ [g0]) g1]
              simp only [g1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true, hpref_inp (gs ++ [g0]) kB0 hkB0 x, hpref_inp (gs ++ [g0]) kD hkD x,
                hkB0v x, hkDv x]
              exact hdir_eq x
            · refine ⟨m + 2, by simp only [ex1, m, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
              rw [show gs ++ ex1 = ((gs ++ [g0, g1]) ++ [g2]) ++ [g3] by simp [ex1], wiresFrom_append,
                wiresFrom_getD_prefix [g3] _ (m + 2) (by rw [wiresFrom_length, List.length_map]; simp [m]; omega),
                show m + 2 = (L.map (fun col => col x)).length + (gs ++ [g0, g1]).length by simp [m]; omega,
                wiresFrom_snoc_last (gs ++ [g0, g1]) g2]
              simp only [g2, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true, hpref_inp (gs ++ [g0, g1]) kN0 hkN0 x, hpref_inp (gs ++ [g0, g1]) kD hkD x,
                hkN0v x, hkDv x]
              exact hzo_eq x
        · have h1 : (i, true) ∈ S := (hcov i).resolve_left h0
          obtain ⟨kN1, hkN1, hkN1v⟩ := hmemL _ (hnegL (i, true) h1)
          let m := L.length + gs.length
          let g0 : Gate := ⟨GateOp.and, [kN1, kS]⟩
          let g1 : Gate := ⟨GateOp.and, [kN1, kD]⟩
          let g2 : Gate := ⟨GateOp.and, [kB1, kD]⟩
          let g3 : Gate := ⟨GateOp.or, [m, m + 2]⟩
          let ex1 : List Gate := [g0, g1, g2, g3]
          have hzz_eq : ∀ x, (mneg (i, true) x && msame i x) = mzz i x := fun x => by
            simp only [mzz, mneg, msame]; cases mbit (i, false) x <;> cases mbit (i, true) x <;> rfl
          have hdir_eq : ∀ x, (mneg (i, true) x && mdiff i x) = mdir i false x := fun x => by
            simp only [mdir, mneg, mdiff, msame, Bool.not_false]; cases mbit (i, false) x <;> cases mbit (i, true) x <;> rfl
          have hzo_eq : ∀ x, (mbit (i, true) x && mdiff i x) = mzo i x := fun x => by
            simp only [mzo, mneg, mdiff, msame]; cases mbit (i, false) x <;> cases mbit (i, true) x <;> rfl
          have hneg0_eq : ∀ x, (mzz i x || mzo i x) = mneg (i, false) x := fun x => by
            simp only [mzz, mzo, mneg]; cases mbit (i, false) x <;> cases mbit (i, true) x <;> rfl
          refine ⟨ex1, by simp [ex1, edgeCost, h0, h1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro gt hgt
            rcases List.mem_append.mp hgt with h | h
            · exact hm gt h
            · simp only [ex1, List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl <;> simp [g0, g1, g2, g3]
          · intro j hj w hw
            by_cases hjlt : j < gs.length
            · have : (gs ++ ex1).getD j ⟨GateOp.and, []⟩ = gs.getD j ⟨GateOp.and, []⟩ := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
              rw [this] at hw; exact hr j hjlt w hw
            · have hge : gs.length ≤ j := Nat.le_of_not_lt hjlt
              have hdiff_lt : j - gs.length < 4 := by simp [ex1] at hj; omega
              have hget : (gs ++ ex1).getD j ⟨GateOp.and, []⟩ = ex1.getD (j - gs.length) ⟨GateOp.and, []⟩ := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
              rw [hget] at hw
              rcases (show j - gs.length = 0 ∨ j - gs.length = 1 ∨ j - gs.length = 2 ∨ j - gs.length = 3 by omega) with h | h | h | h
              · rw [h] at hw; simp [ex1, g0] at hw; rcases hw with rfl | rfl <;> omega
              · rw [h] at hw; simp [ex1, g1] at hw; rcases hw with rfl | rfl <;> omega
              · rw [h] at hw; simp [ex1, g2] at hw; rcases hw with rfl | rfl <;> omega
              · rw [h] at hw; simp [ex1, g3, m] at hw; rcases hw with rfl | rfl <;> omega
          · refine ⟨m + 3, by simp only [ex1, m, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
            have hv0 : (wiresFrom (gs ++ [g0, g1, g2]) (L.map (fun col => col x))).getD m false = mzz i x := by
              rw [show gs ++ [g0, g1, g2] = (gs ++ [g0]) ++ [g1, g2] by simp, wiresFrom_append,
                wiresFrom_getD_prefix [g1, g2] _ m (by rw [wiresFrom_length, List.length_map]; simp [m]),
                show m = (L.map (fun col => col x)).length + gs.length by simp [m],
                wiresFrom_snoc_last gs g0]
              simp only [g0, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true, hpref_inp gs kN1 hkN1 x, hpref_inp gs kS hkS x, hkN1v x, hkSv x]
              exact hzz_eq x
            have hv2 : (wiresFrom (gs ++ [g0, g1, g2]) (L.map (fun col => col x))).getD (m + 2) false = mzo i x := by
              rw [show gs ++ [g0, g1, g2] = (gs ++ [g0, g1]) ++ [g2] by simp,
                show m + 2 = (L.map (fun col => col x)).length + (gs ++ [g0, g1]).length by simp [m]; omega,
                wiresFrom_snoc_last (gs ++ [g0, g1]) g2]
              simp only [g2, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true, hpref_inp (gs ++ [g0, g1]) kB1 hkB1 x, hpref_inp (gs ++ [g0, g1]) kD hkD x,
                hkB1v x, hkDv x]
              exact hzo_eq x
            rw [show gs ++ ex1 = (gs ++ [g0, g1, g2]) ++ [g3] by simp [ex1],
              show m + 3 = (L.map (fun col => col x)).length + (gs ++ [g0, g1, g2]).length by simp [m]; omega,
              wiresFrom_snoc_last (gs ++ [g0, g1, g2]) g3]
            simp only [g3, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
              id_eq, Bool.or_false, hv0, hv2]
            exact hneg0_eq x
          · refine ⟨kN1, by omega, fun x => ?_⟩
            rw [hpref_inp _ _ hkN1 x, hkN1v x]
          · refine ⟨m, by simp only [ex1, m, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
            rw [show gs ++ ex1 = (gs ++ [g0]) ++ [g1, g2, g3] by simp [ex1], wiresFrom_append,
              wiresFrom_getD_prefix [g1, g2, g3] _ m (by rw [wiresFrom_length, List.length_map]; simp [m]),
              show m = (L.map (fun col => col x)).length + gs.length by simp [m],
              wiresFrom_snoc_last gs g0]
            simp only [g0, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
              id_eq, Bool.and_true, hpref_inp gs kN1 hkN1 x, hpref_inp gs kS hkS x, hkN1v x, hkSv x]
            exact hzz_eq x
          · refine ⟨m + 1, by simp only [ex1, m, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
            rw [show gs ++ ex1 = ((gs ++ [g0]) ++ [g1]) ++ [g2, g3] by simp [ex1], wiresFrom_append,
              wiresFrom_getD_prefix [g2, g3] _ (m + 1) (by rw [wiresFrom_length, List.length_map]; simp [m]; omega),
              show m + 1 = (L.map (fun col => col x)).length + (gs ++ [g0]).length by simp [m]; omega,
              wiresFrom_snoc_last (gs ++ [g0]) g1]
            simp only [g1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
              id_eq, Bool.and_true, hpref_inp (gs ++ [g0]) kN1 hkN1 x, hpref_inp (gs ++ [g0]) kD hkD x,
              hkN1v x, hkDv x]
            exact hdir_eq x
          · refine ⟨m + 2, by simp only [ex1, m, List.length_append, List.length_cons, List.length_nil]; omega, fun x => ?_⟩
            rw [show gs ++ ex1 = ((gs ++ [g0, g1]) ++ [g2]) ++ [g3] by simp [ex1], wiresFrom_append,
              wiresFrom_getD_prefix [g3] _ (m + 2) (by rw [wiresFrom_length, List.length_map]; simp [m]; omega),
              show m + 2 = (L.map (fun col => col x)).length + (gs ++ [g0, g1]).length by simp [m]; omega,
              wiresFrom_snoc_last (gs ++ [g0, g1]) g2]
            simp only [g2, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
              id_eq, Bool.and_true, hpref_inp (gs ++ [g0, g1]) kB1 hkB1 x, hpref_inp (gs ++ [g0, g1]) kD hkD x,
              hkB1v x, hkDv x]
            exact hzo_eq x
      obtain ⟨ex1, hex1len, hm1, hr1, hwN0, hwN1, hwZZ, hwD0, hwD1⟩ := hstep
      obtain ⟨gs', ⟨ex2, hgs', hex2len⟩, hm2, hr2, hrest⟩ := ih (gs ++ ex1) hm1 hr1
      have hlift : ∀ (f : MX n → Bool),
          (∃ t < L.length + (gs ++ ex1).length, ∀ x, (wiresFrom (gs ++ ex1) (L.map (fun col => col x))).getD t false = f x) →
          ∃ t < L.length + gs'.length, ∀ x, (wiresFrom gs' (L.map (fun col => col x))).getD t false = f x := by
        rintro f ⟨t, ht, hv⟩
        refine ⟨t, by rw [hgs', List.length_append]; omega, fun x => ?_⟩
        rw [hgs', wiresFrom_append, wiresFrom_getD_prefix ex2 _ t (by rw [wiresFrom_length, List.length_map]; exact ht)]
        exact hv x
      refine ⟨gs', ⟨ex1 ++ ex2, by rw [hgs', List.append_assoc], by simp [hex1len, hex2len]⟩, hm2, hr2, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hjr
      · exact ⟨hlift _ hwN0, hlift _ hwN1, hlift _ hwZZ, hlift _ hwD0, hlift _ hwD1⟩
      · exact hrest j hjr
  obtain ⟨gs, ⟨ex, hgs, hexlen⟩, hm, hr, hall⟩ := hbuild_edges (List.finRange n) [] (by simp) (by simp)
  have hlen_gs : gs.length = 5 * n - S.card := by
    rw [hgs, List.nil_append, hexlen]
    have hsum_eq : ((List.finRange n).map edgeCost).sum = ∑ i : Fin n, edgeCost i := by
      rw [← Fin.sum_univ_def]
    rw [hsum_eq]
    have hScard_sum : S.card = ∑ i : Fin n, ((if (i, false) ∈ S then 1 else 0) + (if (i, true) ∈ S then 1 else 0)) := by
      have h1 : S.card = ∑ v : MV n, if v ∈ S then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fintype.sum_bool, add_comm]
    have hle5 : ∀ i : Fin n, (if (i, false) ∈ S then 1 else 0) + (if (i, true) ∈ S then 1 else 0) ≤ 5 := by
      intro i; split_ifs <;> omega
    have hadd : (∑ i : Fin n, edgeCost i) + S.card = 5 * n := by
      rw [hScard_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin n, edgeCost i + ((if (i, false) ∈ S then 1 else 0) + (if (i, true) ∈ S then 1 else 0)) = 5 := by
        intro i; dsimp only [edgeCost]; have := hle5 i; omega
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    omega
  let C : Circuit := ⟨gs, 0⟩
  have hRB : ReadsBack L.length C := by
    intro idx hidx w hw
    have hga : gateAt C idx = gs.getD idx ⟨GateOp.and, []⟩ := by
      simp only [gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [hga] at hw
    exact hr idx hidx w hw
  refine ⟨C, hm, hRB, ?_, ?_, ?_⟩
  · change 0 < L.length + C.size; omega
  · change C.size ≤ g; simp only [C, Circuit.size, hlen_gs]; exact hsize
  intro target htarget
  have hcases : (∃ v : MV n, mneg v = target) ∨ (∃ j : Fin n, mzz j = target) ∨
      (∃ j : Fin n, mdir j false = target) ∨ (∃ j : Fin n, mzo j = target) := by
    simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at htarget
    tauto
  rcases hcases with ⟨⟨i, b⟩, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨hN0, hN1, _, _, _⟩ := hall i (List.mem_finRange i)
    cases b
    · rcases hN0 with ⟨t, ht, hv⟩; exact ⟨t, ht, fun x _ => hv x⟩
    · rcases hN1 with ⟨t, ht, hv⟩; exact ⟨t, ht, fun x _ => hv x⟩
  · obtain ⟨_, _, hZZ, _, _⟩ := hall i (List.mem_finRange i)
    rcases hZZ with ⟨t, ht, hv⟩; exact ⟨t, ht, fun x _ => hv x⟩
  · obtain ⟨_, _, _, hD0, _⟩ := hall i (List.mem_finRange i)
    rcases hD0 with ⟨t, ht, hv⟩; exact ⟨t, ht, fun x _ => hv x⟩
  · obtain ⟨_, _, _, _, hD1⟩ := hall i (List.mem_finRange i)
    rcases hD1 with ⟨t, ht, hv⟩; exact ⟨t, ht, fun x _ => hv x⟩

private lemma mcover_and_size_of_fits {n : ℕ} {A : Finset (MX n)} (ht : mtested A) (hs : mseparates A)
    {S : Finset (MV n)} {g : ℕ} (hf : mfits A S g) :
    mcover S ∧ 5 * n - S.card ≤ g := by
  set L : List (MX n → Bool) := (mraw n ∪ S.image mneg).toList
  rcases hf with ⟨C, hmono, _, _, hCsize, hcomp⟩
  have hcov : mcover S := by
    intro i
    by_contra hno
    push Not at hno
    rcases hno with ⟨h0, h1⟩
    obtain ⟨u, huA, hu0, hu1, hu'A⟩ := ht i
    set u' : MX n := insert (i, false) (insert (i, true) u)
    obtain ⟨t, _, htval⟩ := hcomp (mneg (i, false))
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, false))))))
    have hinp_le : ∀ m, (L.map (fun col => col u)).getD m false ≤
        (L.map (fun col => col u')).getD m false := by
      intro m
      by_cases hm : m < L.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
        have hmem : L[m] ∈ mraw n ∪ S.image mneg := Finset.mem_toList.mp (List.getElem_mem hm)
        have hcases : (L[m] = fun _ => false) ∨ (L[m] = fun _ => true) ∨ (∃ w : MV n, mbit w = L[m]) ∨
            (∃ k : Fin n, msame k = L[m]) ∨ (∃ k : Fin n, mdiff k = L[m]) ∨ (∃ w ∈ S, mneg w = L[m]) := by
          simp only [mraw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and] at hmem
          tauto
        have hsame_eq : ∀ k : Fin n, msame k u' = msame k u := by
          intro k
          by_cases hki : k = i
          · subst hki
            simp only [msame, mbit, u', Finset.mem_insert, true_or, or_true, decide_true,
              decide_eq_false hu0, decide_eq_false hu1]; rfl
          · have hk0 : (k, false) ∈ u' ↔ (k, false) ∈ u := by simp [u', hki]
            have hk1 : (k, true) ∈ u' ↔ (k, true) ∈ u := by simp [u', hki]
            simp only [msame, mbit, hk0, hk1]
        rcases hcases with h | h | ⟨w, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨w, hwS, h⟩
        · rw [h]
        · rw [h]
        · rw [← h]; simp only [mbit, Bool.le_iff_imp, decide_eq_true_eq]
          exact fun hw => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
        · rw [← h, hsame_eq k]
        · rw [← h]; simp only [mdiff, hsame_eq k]; exact le_rfl
        · have hwne : w.1 ≠ i := by
            intro hwi
            rcases w with ⟨j, b⟩; dsimp only at hwi; subst hwi
            cases b
            · exact h0 hwS
            · exact h1 hwS
          have hwm : w ∈ u' ↔ w ∈ u := by
            simp only [u', Finset.mem_insert]
            exact ⟨fun hm => hm.elim (fun h => absurd (congrArg Prod.fst h) hwne)
                (fun hm2 => hm2.elim (fun h => absurd (congrArg Prod.fst h) hwne) id),
              fun hw => Or.inr (Or.inr hw)⟩
          rw [← h]; simp only [mneg, mbit, hwm]; exact le_rfl
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega : (L.map (fun col => col u)).length ≤ m),
          List.getElem?_eq_none (by simp; omega : (L.map (fun col => col u')).length ≤ m)]
        exact le_rfl
    have hmono' : ∀ gt ∈ C.gates, gt.op = GateOp.and ∨ gt.op = GateOp.or := fun gt hgt => by
      simpa using (hmono gt hgt).1
    have hle := wiresFrom_mono C.gates hmono' _ _ (by simp) hinp_le t
    have hv1 : (C.wires (L.map (fun col => col u))).getD t false = true := by
      rw [htval u huA]; simp [mneg, mbit, hu0]
    have hv2 : (C.wires (L.map (fun col => col u'))).getD t false = false := by
      rw [htval u' hu'A]; simp [mneg, mbit, u']
    change (wiresFrom C.gates _).getD t false = true at hv1
    change (wiresFrom C.gates _).getD t false = false at hv2
    rw [hv1, hv2] at hle
    exact absurd (Bool.le_iff_imp.mp hle rfl) (by decide)
  refine ⟨hcov, ?_⟩
  let M : Finset (MX n → Bool) := mneed n \ S.image mneg
  have hsub : S.image mneg ⊆ mneed n := fun f hf => by
    rcases Finset.mem_image.mp hf with ⟨v, _, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
  have hMcard : M.card = 5 * n - S.card := by
    rw [Finset.card_sdiff_of_subset hsub, mneed_card, Finset.card_image_of_injective _ mneg_inj]
  let idx : (MX n → Bool) → ℕ := fun f =>
    if hf : f ∈ mneed n then Classical.choose (hcomp f hf) else 0
  have hidx_spec : ∀ f (hf : f ∈ mneed n), idx f < L.length + C.size ∧
      ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD (idx f) false = f x := fun f hf => by
    simp only [idx, dif_pos hf]
    exact Classical.choose_spec (hcomp f hf)
  have hidx_ge : ∀ f ∈ M, L.length ≤ idx f := by
    intro f hfM
    have hfN : f ∈ mneed n := (Finset.mem_sdiff.mp hfM).1
    have hfNotS : f ∉ S.image mneg := (Finset.mem_sdiff.mp hfM).2
    by_contra hlt
    push Not at hlt
    have hmem : L[idx f] ∈ mraw n ∪ S.image mneg := Finset.mem_toList.mp (List.getElem_mem hlt)
    have hagree : ∀ x ∈ A, L[idx f] x = f x := by
      intro x hxA
      have hv := (hidx_spec f hfN).2 x hxA
      change (wiresFrom C.gates (L.map (fun col => col x))).getD (idx f) false = f x at hv
      rw [wiresFrom_getD_prefix C.gates _ (idx f) (by simp [hlt])] at hv
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at hv
      exact hv
    rcases Finset.mem_union.mp hmem with hraw | hS
    · obtain ⟨x, hxA, hne⟩ := hs.2 f hfN (L[idx f]) hraw
      exact hne (hagree x hxA).symm
    · have hSneed : L[idx f] ∈ mneed n := hsub hS
      have hne : f ≠ L[idx f] := fun he => hfNotS (he ▸ hS)
      obtain ⟨x, hxA, hdiff⟩ := hs.1 f hfN (L[idx f]) hSneed hne
      exact hdiff (hagree x hxA).symm
  have hinj : Set.InjOn (fun f => idx f - L.length) (↑M : Set (MX n → Bool)) := by
    intro f1 hf1 f2 hf2 heq
    have hf1N := (Finset.mem_sdiff.mp hf1).1
    have hf2N := (Finset.mem_sdiff.mp hf2).1
    have hge1 := hidx_ge f1 hf1
    have hge2 := hidx_ge f2 hf2
    dsimp only at heq
    have hidx_eq : idx f1 = idx f2 := by omega
    by_contra hne
    obtain ⟨x, hxA, hdiff⟩ := hs.1 f1 hf1N f2 hf2N hne
    have h1 := (hidx_spec f1 hf1N).2 x hxA
    have h2 := (hidx_spec f2 hf2N).2 x hxA
    rw [hidx_eq] at h1
    exact hdiff (h1.symm.trans h2)
  have hmaps : M.image (fun f => idx f - L.length) ⊆ Finset.range C.size := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨f, hfM, rfl⟩
    have hlt := (hidx_spec f (Finset.mem_sdiff.mp hfM).1).1
    have hge := hidx_ge f hfM
    exact Finset.mem_range.mpr (by omega)
  have hle : M.card ≤ C.size := by
    calc M.card = (M.image (fun f => idx f - L.length)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range C.size).card := Finset.card_le_card hmaps
      _ = C.size := Finset.card_range C.size
  omega

private lemma mfits_univ_iff {n : ℕ} (S : Finset (MV n)) (g : ℕ) :
    mfits (Finset.univ : Finset (MX n)) S g ↔ mcover S ∧ 5 * n - S.card ≤ g :=
  ⟨mcover_and_size_of_fits (mtested_univ n) (mseparates_univ n),
   fun ⟨hc, hs⟩ => mfits_of_cover S g hc hs⟩

private lemma mfits_of_not_tested {n : ℕ} {A : Finset (MX n)} (i : Fin n)
    (hno : ∀ u ∈ A, (i, false) ∉ u → (i, true) ∉ u → insert (i, false) (insert (i, true) u) ∉ A) :
    ∃ g : ℕ, mfits A (Finset.univ.filter (fun v : MV n => v.1 ≠ i)) g := by
  set S : Finset (MV n) := Finset.univ.filter (fun v : MV n => v.1 ≠ i)
  set L : List (MX n → Bool) := (mraw n ∪ S.image mneg).toList
  have hmemL : ∀ f : MX n → Bool, f ∈ mraw n ∪ S.image mneg →
      ∃ k < L.length, ∀ x : MX n, (L.map (fun col => col x)).getD k false = f x := by
    intro f hf
    have hfL : f ∈ L := Finset.mem_toList.mpr hf
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hfL
    refine ⟨k, hk, fun x => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hget]
  have hF_mem : (fun _ : MX n => false) ∈ mraw n ∪ S.image mneg :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
  have hT_mem : (fun _ : MX n => true) ∈ mraw n ∪ S.image mneg :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  obtain ⟨kF, hkF, hkFv⟩ := hmemL _ hF_mem
  obtain ⟨kT, hkT, hkTv⟩ := hmemL _ hT_mem
  have hincomp : ∀ u ∈ A, ∀ z ∈ A, (∀ k : Fin L.length, L[k.val] u = true → L[k.val] z = true) → z = u := by
    intro u huA z hzA hle
    have hcol : ∀ f ∈ mraw n ∪ S.image mneg, f u = true → f z = true := by
      intro f hf hfu
      have hfL : f ∈ L := Finset.mem_toList.mpr hf
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hfL
      have := hle ⟨k, hk⟩ (by simpa [hget] using hfu)
      simpa [hget] using this
    have hother : ∀ (j : Fin n) (b : Bool), j ≠ i → ((j, b) ∈ z ↔ (j, b) ∈ u) := by
      intro j b hji
      constructor
      · intro hjbz
        by_contra hjbu
        have hnegS : mneg (j, b) ∈ mraw n ∪ S.image mneg :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩))
        have hu1 : mneg (j, b) u = true := by simp [mneg, mbit, hjbu]
        have hz1 := hcol _ hnegS hu1
        simp [mneg, mbit, hjbz] at hz1
      · intro hjbu
        have hbitR : mbit (j, b) ∈ mraw n ∪ S.image mneg :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, b))))))
        have hu1 : mbit (j, b) u = true := by simp [mbit, hjbu]
        have hz1 := hcol _ hbitR hu1
        simpa [mbit] using hz1
    have hsame_eq : msame i z = msame i u := by
      have hsameR : msame i ∈ mraw n ∪ S.image mneg :=
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      have hdiffR : mdiff i ∈ mraw n ∪ S.image mneg :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      cases hs : msame i u
      · have hd1 : mdiff i u = true := by simp [mdiff, hs]
        have hdz := hcol _ hdiffR hd1
        simp [mdiff] at hdz
        exact hdz
      · exact hcol _ hsameR hs
    have hi0_imp : (i, false) ∈ u → (i, false) ∈ z := by
      intro h
      have hb : mbit (i, false) ∈ mraw n ∪ S.image mneg :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, false))))))
      have hz1 := hcol _ hb (by simp [mbit, h])
      simpa [mbit] using hz1
    have hi1_imp : (i, true) ∈ u → (i, true) ∈ z := by
      intro h
      have hb : mbit (i, true) ∈ mraw n ∪ S.image mneg :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, true))))))
      have hz1 := hcol _ hb (by simp [mbit, h])
      simpa [mbit] using hz1
    have hi_iff : ∀ b : Bool, (i, b) ∈ z ↔ (i, b) ∈ u := by
      by_cases hu0 : (i, false) ∈ u <;> by_cases hu1 : (i, true) ∈ u
      · intro b; cases b
        · exact ⟨fun _ => hu0, hi0_imp⟩
        · exact ⟨fun _ => hu1, hi1_imp⟩
      · have hz0 : (i, false) ∈ z := hi0_imp hu0
        have hz1 : (i, true) ∉ z := by
          intro hz1
          simp [msame, mbit, hu0, hu1, hz0, hz1] at hsame_eq
        intro b; cases b <;> simp [hu0, hu1, hz0, hz1]
      · have hz1 : (i, true) ∈ z := hi1_imp hu1
        have hz0 : (i, false) ∉ z := by
          intro hz0
          simp [msame, mbit, hu0, hu1, hz0, hz1] at hsame_eq
        intro b; cases b <;> simp [hu0, hu1, hz0, hz1]
      · by_cases hz0 : (i, false) ∈ z
        · have hz1 : (i, true) ∈ z := by
            by_contra hz1
            simp [msame, mbit, hu0, hu1, hz0, hz1] at hsame_eq
          have heq : z = insert (i, false) (insert (i, true) u) := by
            ext ⟨j, b⟩
            by_cases hji : j = i
            · subst hji; cases b <;> simp [hz0, hz1]
            · rw [hother j b hji]
              simp [hji]
          exact False.elim (hno u huA hu0 hu1 (heq ▸ hzA))
        · have hz1 : (i, true) ∉ z := by
            intro hz1
            simp [msame, mbit, hu0, hu1, hz0, hz1] at hsame_eq
          intro b; cases b <;> simp [hu0, hu1, hz0, hz1]
    ext ⟨j, b⟩
    by_cases hji : j = i
    · subst hji; exact hi_iff b
    · exact hother j b hji
  have hbuild_dnf : ∀ (xs : List (MX n)) (gs : List Gate),
      (∀ gt ∈ gs, gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gt.inputs.length ≤ 2) →
      (∀ j < gs.length, ∀ w ∈ (gs.getD j ⟨GateOp.and, []⟩).inputs, w < L.length + j) →
      ∃ (gs' : List Gate) (out : ℕ),
        (∃ extra, gs' = gs ++ extra) ∧
        (∀ gt ∈ gs', gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gt.inputs.length ≤ 2) ∧
        (∀ j < gs'.length, ∀ w ∈ (gs'.getD j ⟨GateOp.and, []⟩).inputs, w < L.length + j) ∧
        out < L.length + gs'.length ∧
        ∀ z : MX n, (wiresFrom gs' (L.map (fun col => col z))).getD out false =
          xs.any (fun u => decide (∀ k : Fin L.length, L[k.val] u = true → L[k.val] z = true)) := by
    intro xs
    induction xs with
    | nil =>
      intro gs hm hr
      refine ⟨gs, kF, ⟨[], by simp⟩, hm, hr, by omega, fun z => ?_⟩
      rw [wiresFrom_getD_prefix gs _ kF (by simp [hkF]), hkFv z]
      rfl
    | cons u rest ih =>
      intro gs hm hr
      let litIdx : List ℕ := ((List.finRange L.length).filter (fun k => L[k.val] u)).map Fin.val
      have hlit_lt : ∀ w ∈ litIdx, w < L.length + gs.length := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨k, _, rfl⟩
        have := k.2; omega
      have hlit_val : ∀ z : MX n,
          litIdx.all (fun w => (wiresFrom gs (L.map (fun col => col z))).getD w false) =
            decide (∀ k : Fin L.length, L[k.val] u = true → L[k.val] z = true) := by
        intro z
        apply Bool.eq_iff_iff.mpr
        simp only [litIdx, List.all_map, List.all_eq_true, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq, Function.comp_def]
        constructor
        · intro hall k hku
          have h1 := hall k hku
          rw [wiresFrom_getD_prefix gs _ k.val (by simp [k.2])] at h1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem k.2, Option.map_some, Option.getD_some] at h1
          exact h1
        · intro hall k hku
          rw [wiresFrom_getD_prefix gs _ k.val (by simp [k.2])]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem k.2, Option.map_some, Option.getD_some]
          exact hall k hku
      obtain ⟨⟨ex1, hex1⟩, hm1, hr1, hout1, hev1⟩ :=
        appendFold_spec GateOp.and (Or.inl rfl) L.length gs kT litIdx hm hr (by omega) hlit_lt
      set gs1 := (appendFold GateOp.and L.length gs kT litIdx).1
      set out1 := (appendFold GateOp.and L.length gs kT litIdx).2
      obtain ⟨gs2, out2, ⟨ex2, hex2⟩, hm2, hr2, hout2, hev2⟩ := ih gs1 hm1 hr1
      have hout1_lt2 : out1 < L.length + gs2.length := by
        rw [hex2, List.length_append]; omega
      obtain ⟨⟨ex3, hex3⟩, hm3, hr3, hout3, hev3⟩ :=
        appendFold_spec GateOp.or (Or.inr rfl) L.length gs2 out1 [out2] hm2 hr2 hout1_lt2
          (fun w hw => by rw [List.mem_singleton.mp hw]; exact hout2)
      refine ⟨(appendFold GateOp.or L.length gs2 out1 [out2]).1,
        (appendFold GateOp.or L.length gs2 out1 [out2]).2,
        ⟨ex1 ++ ex2 ++ ex3, by rw [hex3, hex2, hex1]; simp [List.append_assoc]⟩,
        hm3, hr3, hout3, fun z => ?_⟩
      rw [hev3 (L.map (fun col => col z)) (by simp)]
      simp only [List.foldl_cons, List.foldl_nil, GateOp.eval, List.any_cons, List.any_nil,
        id_eq, Bool.or_false]
      have hv1 : (wiresFrom gs2 (L.map (fun col => col z))).getD out1 false =
          decide (∀ k : Fin L.length, L[k.val] u = true → L[k.val] z = true) := by
        rw [hex2, wiresFrom_append,
          wiresFrom_getD_prefix ex2 _ out1 (by rw [wiresFrom_length, List.length_map]; exact hout1)]
        have h := hev1 (L.map (fun col => col z)) (by simp)
        rw [foldl_and_eq, wiresFrom_getD_prefix gs _ kT (by simp [hkT]), hkTv z,
          Bool.true_and, hlit_val z] at h
        exact h
      rw [hv1, hev2 z]
  have hbuild_all : ∀ (fs : List (MX n → Bool)) (gs : List Gate),
      (∀ gt ∈ gs, gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gt.inputs.length ≤ 2) →
      (∀ j < gs.length, ∀ w ∈ (gs.getD j ⟨GateOp.and, []⟩).inputs, w < L.length + j) →
      ∃ gs' : List Gate,
        (∃ extra, gs' = gs ++ extra) ∧
        (∀ gt ∈ gs', gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gt.inputs.length ≤ 2) ∧
        (∀ j < gs'.length, ∀ w ∈ (gs'.getD j ⟨GateOp.and, []⟩).inputs, w < L.length + j) ∧
        ∀ f ∈ fs, ∃ t < L.length + gs'.length,
          ∀ z ∈ A, (wiresFrom gs' (L.map (fun col => col z))).getD t false = f z := by
    intro fs
    induction fs with
    | nil => intro gs hm hr; exact ⟨gs, ⟨[], by simp⟩, hm, hr, by simp⟩
    | cons f rest ih =>
      intro gs hm hr
      let Af : List (MX n) := (A.filter (fun u => f u = true)).toList
      obtain ⟨gs1, out1, ⟨ex1, hex1⟩, hm1, hr1, hout1, hev1⟩ := hbuild_dnf Af gs hm hr
      obtain ⟨gs2, ⟨ex2, hex2⟩, hm2, hr2, hrest⟩ := ih gs1 hm1 hr1
      refine ⟨gs2, ⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩, hm2, hr2, ?_⟩
      intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | hfr
      · refine ⟨out1, by rw [hex2, List.length_append]; omega, fun z hzA => ?_⟩
        rw [hex2, wiresFrom_append,
          wiresFrom_getD_prefix ex2 _ out1 (by rw [wiresFrom_length, List.length_map]; exact hout1),
          hev1 z]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Af, Finset.mem_toList, Finset.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨u, ⟨huA, hfu⟩, hle⟩
          have hzu := hincomp u huA z hzA hle
          rwa [hzu]
        · intro hfz
          exact ⟨z, ⟨hzA, hfz⟩, fun _ h => h⟩
      · exact hrest f' hfr
  obtain ⟨gs, _, hm, hr, hall⟩ := hbuild_all (mneed n).toList [] (by simp) (by simp)
  let C : Circuit := ⟨gs, 0⟩
  have hRB : ReadsBack L.length C := by
    intro idx hidx w hw
    have hga : gateAt C idx = gs.getD idx ⟨GateOp.and, []⟩ := by
      simp only [gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [hga] at hw
    exact hr idx hidx w hw
  refine ⟨C.size, C, hm, hRB, ?_, le_rfl, ?_⟩
  · change 0 < L.length + C.size; omega
  intro f hf
  exact hall f (Finset.mem_toList.mpr hf)

private lemma mfits_of_neg_dup {n : ℕ} {A : Finset (MX n)} (v0 : MV n)
    (g0 : MX n → Bool) (hg0 : g0 ∈ mraw n ∪ (Finset.univ.erase v0).image mneg)
    (hagree : ∀ x ∈ A, mneg v0 x = g0 x) :
    mfits A (Finset.univ.erase v0) (3 * n) := by
  set S : Finset (MV n) := Finset.univ.erase v0
  set L : List (MX n → Bool) := (mraw n ∪ S.image mneg).toList
  have hmemL : ∀ f : MX n → Bool, f ∈ mraw n ∪ S.image mneg →
      ∃ k < L.length, ∀ x : MX n, (L.map (fun col => col x)).getD k false = f x := by
    intro f hf
    have hfL : f ∈ L := Finset.mem_toList.mpr hf
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hfL
    refine ⟨k, hk, fun x => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hget]
  have hLpos : 0 < L.length := by
    have hmem : (fun _ : MX n => false) ∈ L := Finset.mem_toList.mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
    exact List.length_pos_of_mem hmem
  have hbitL : ∀ v : MV n, ∃ k < L.length, ∀ x : MX n, (L.map (fun col => col x)).getD k false = mbit v x :=
    fun v => hmemL _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))))))
  have hnegA : ∀ v : MV n, ∃ k < L.length, ∀ x ∈ A, (L.map (fun col => col x)).getD k false = mneg v x := by
    intro v
    by_cases hv : v = v0
    · subst hv
      obtain ⟨k, hk, hv⟩ := hmemL g0 hg0
      exact ⟨k, hk, fun x hx => (hv x).trans (hagree x hx).symm⟩
    · obtain ⟨k, hk, hv⟩ := hmemL (mneg v)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)))
      exact ⟨k, hk, fun x _ => hv x⟩
  let kB : MV n → ℕ := fun v => Classical.choose (hbitL v)
  have hkB_lt : ∀ v, kB v < L.length := fun v => (Classical.choose_spec (hbitL v)).1
  have hkB_val : ∀ v x, (L.map (fun col => col x)).getD (kB v) false = mbit v x :=
    fun v => (Classical.choose_spec (hbitL v)).2
  let kN : MV n → ℕ := fun v => Classical.choose (hnegA v)
  have hkN_lt : ∀ v, kN v < L.length := fun v => (Classical.choose_spec (hnegA v)).1
  have hkN_val : ∀ v x, x ∈ A → (L.map (fun col => col x)).getD (kN v) false = mneg v x :=
    fun v => (Classical.choose_spec (hnegA v)).2
  let pairGate : Fin n × Fin 3 → Gate := fun p =>
    match p.2 with
    | ⟨0, _⟩ => ⟨GateOp.and, [kN (p.1, false), kN (p.1, true)]⟩
    | ⟨1, _⟩ => ⟨GateOp.and, [kB (p.1, false), kN (p.1, true)]⟩
    | ⟨2, _⟩ => ⟨GateOp.and, [kN (p.1, false), kB (p.1, true)]⟩
  let ps : List (Fin n × Fin 3) := (Finset.univ : Finset (Fin n × Fin 3)).toList
  let gs : List Gate := ps.map pairGate
  have hgs_len : gs.length = 3 * n := by
    simp only [gs, ps, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    ring
  have hind : ∀ gt ∈ gs, ∀ w ∈ gt.inputs, w < L.length := by
    intro gt hgt w hw
    rcases List.mem_map.mp hgt with ⟨⟨i, ⟨r, hr⟩⟩, _, rfl⟩
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · simp only [pairGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> apply hkN_lt
    · simp only [pairGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · apply hkB_lt
      · apply hkN_lt
    · simp only [pairGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · apply hkN_lt
      · apply hkB_lt
  let C : Circuit := ⟨gs, 0⟩
  have hmono : Monotone2 C := by
    intro gt hgt
    rcases List.mem_map.mp hgt with ⟨⟨i, ⟨r, hr⟩⟩, _, rfl⟩
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp [pairGate]
  have hRB : ReadsBack L.length C := by
    intro j hj w hw
    have hga : gateAt C j = gs[j]'hj := by
      simp only [gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hga] at hw
    have hlt := hind (gs[j]'hj) (List.getElem_mem hj) w hw
    omega
  refine ⟨C, hmono, hRB, ?_, ?_, ?_⟩
  · change 0 < L.length + C.size; omega
  · simp only [C, Circuit.size, hgs_len]; exact le_rfl
  intro target htarget
  have hcases : (∃ v : MV n, mneg v = target) ∨ (∃ j : Fin n, mzz j = target) ∨
      (∃ j : Fin n, mdir j false = target) ∨ (∃ j : Fin n, mzo j = target) := by
    simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at htarget
    tauto
  rcases hcases with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨kN v, ?_, fun x hx => ?_⟩
    · change kN v < L.length + C.size; have := hkN_lt v; omega
    change (wiresFrom gs (L.map (fun col => col x))).getD (kN v) false = mneg v x
    rw [wiresFrom_getD_prefix gs _ (kN v) (by simp [hkN_lt v]), hkN_val v x hx]
  · have hmem : (i, (0 : Fin 3)) ∈ ps := Finset.mem_toList.mpr (Finset.mem_univ _)
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < gs.length := by simpa [gs] using hk
    refine ⟨L.length + k, ?_, fun x hx => ?_⟩
    · change L.length + k < L.length + C.size; simp only [C, Circuit.size]; omega
    change (wiresFrom gs (L.map (fun col => col x))).getD (L.length + k) false = mzz i x
    rw [show L.length + k = (L.map (fun col => col x)).length + k by simp,
      wiresFrom_getD_indep gs _ (fun gt hgt w hw => by simp; exact hind gt hgt w hw) k hk']
    have hgk : gs[k]'hk' = pairGate (i, 0) := by simp [gs, hget]
    rw [hgk]
    simp only [pairGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
      List.all_nil, id_eq, Bool.and_true, hkN_val _ x hx]
    rfl
  · have hmem : (i, (1 : Fin 3)) ∈ ps := Finset.mem_toList.mpr (Finset.mem_univ _)
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < gs.length := by simpa [gs] using hk
    refine ⟨L.length + k, ?_, fun x hx => ?_⟩
    · change L.length + k < L.length + C.size; simp only [C, Circuit.size]; omega
    change (wiresFrom gs (L.map (fun col => col x))).getD (L.length + k) false = mdir i false x
    rw [show L.length + k = (L.map (fun col => col x)).length + k by simp,
      wiresFrom_getD_indep gs _ (fun gt hgt w hw => by simp; exact hind gt hgt w hw) k hk']
    have hgk : gs[k]'hk' = pairGate (i, 1) := by simp [gs, hget]
    rw [hgk]
    simp only [pairGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
      List.all_nil, id_eq, Bool.and_true, hkB_val _ x, hkN_val _ x hx]
    rfl
  · have hmem : (i, (2 : Fin 3)) ∈ ps := Finset.mem_toList.mpr (Finset.mem_univ _)
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < gs.length := by simpa [gs] using hk
    refine ⟨L.length + k, ?_, fun x hx => ?_⟩
    · change L.length + k < L.length + C.size; simp only [C, Circuit.size]; omega
    change (wiresFrom gs (L.map (fun col => col x))).getD (L.length + k) false = mzo i x
    rw [show L.length + k = (L.map (fun col => col x)).length + k by simp,
      wiresFrom_getD_indep gs _ (fun gt hgt w hw => by simp; exact hind gt hgt w hw) k hk']
    have hgk : gs[k]'hk' = pairGate (i, 2) := by simp [gs, hget]
    rw [hgk]
    simp only [pairGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
      List.all_nil, id_eq, Bool.and_true, hkN_val _ x hx, hkB_val _ x]
    rfl

private def edgeTarget {n : ℕ} (p : Fin n × Fin 3) : MX n → Bool :=
  match p.2 with
  | ⟨0, _⟩ => mzz p.1
  | ⟨1, _⟩ => mdir p.1 false
  | ⟨2, _⟩ => mzo p.1

private lemma mfits_of_edge_dup {n : ℕ} {A : Finset (MX n)} (p0 : Fin n × Fin 3)
    (g0 : MX n → Bool) (hg0 : g0 ∈ mraw n ∪ mneed n) (hne : g0 ≠ edgeTarget p0)
    (hagree : ∀ x ∈ A, edgeTarget p0 x = g0 x) :
    mfits A (Finset.univ : Finset (MV n)) (3 * n - 1) := by
  set S : Finset (MV n) := Finset.univ
  set L : List (MX n → Bool) := (mraw n ∪ S.image mneg).toList
  have hmemL : ∀ f : MX n → Bool, f ∈ mraw n ∪ S.image mneg →
      ∃ k < L.length, ∀ x : MX n, (L.map (fun col => col x)).getD k false = f x := by
    intro f hf
    have hfL : f ∈ L := Finset.mem_toList.mpr hf
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hfL
    refine ⟨k, hk, fun x => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hget]
  have hLpos : 0 < L.length := by
    have hmem : (fun _ : MX n => false) ∈ L := Finset.mem_toList.mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
    exact List.length_pos_of_mem hmem
  have hbitL : ∀ v : MV n, ∃ k < L.length, ∀ x : MX n, (L.map (fun col => col x)).getD k false = mbit v x :=
    fun v => hmemL _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))))))
  have hnegL : ∀ v : MV n, ∃ k < L.length, ∀ x : MX n, (L.map (fun col => col x)).getD k false = mneg v x :=
    fun v => hmemL _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
  let kB : MV n → ℕ := fun v => Classical.choose (hbitL v)
  have hkB_lt : ∀ v, kB v < L.length := fun v => (Classical.choose_spec (hbitL v)).1
  have hkB_val : ∀ v x, (L.map (fun col => col x)).getD (kB v) false = mbit v x :=
    fun v => (Classical.choose_spec (hbitL v)).2
  let kN : MV n → ℕ := fun v => Classical.choose (hnegL v)
  have hkN_lt : ∀ v, kN v < L.length := fun v => (Classical.choose_spec (hnegL v)).1
  have hkN_val : ∀ v x, (L.map (fun col => col x)).getD (kN v) false = mneg v x :=
    fun v => (Classical.choose_spec (hnegL v)).2
  let pairGate : Fin n × Fin 3 → Gate := fun p =>
    match p.2 with
    | ⟨0, _⟩ => ⟨GateOp.and, [kN (p.1, false), kN (p.1, true)]⟩
    | ⟨1, _⟩ => ⟨GateOp.and, [kB (p.1, false), kN (p.1, true)]⟩
    | ⟨2, _⟩ => ⟨GateOp.and, [kN (p.1, false), kB (p.1, true)]⟩
  let ps : List (Fin n × Fin 3) := ((Finset.univ : Finset (Fin n × Fin 3)).erase p0).toList
  let gs : List Gate := ps.map pairGate
  have hgs_len : gs.length = 3 * n - 1 := by
    simp only [gs, ps, List.length_map, Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    have : n * 3 = 3 * n := mul_comm n 3
    omega
  have hind : ∀ gt ∈ gs, ∀ w ∈ gt.inputs, w < L.length := by
    intro gt hgt w hw
    rcases List.mem_map.mp hgt with ⟨⟨i, ⟨r, hr⟩⟩, _, rfl⟩
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · simp only [pairGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> apply hkN_lt
    · simp only [pairGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · apply hkB_lt
      · apply hkN_lt
    · simp only [pairGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · apply hkN_lt
      · apply hkB_lt
  let C : Circuit := ⟨gs, 0⟩
  have hmono : Monotone2 C := by
    intro gt hgt
    rcases List.mem_map.mp hgt with ⟨⟨i, ⟨r, hr⟩⟩, _, rfl⟩
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp [pairGate]
  have hRB : ReadsBack L.length C := by
    intro j hj w hw
    have hga : gateAt C j = gs[j]'hj := by
      simp only [gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hga] at hw
    have hlt := hind (gs[j]'hj) (List.getElem_mem hj) w hw
    omega
  have hhas_other : ∀ p : Fin n × Fin 3, p ≠ p0 →
      ∃ t < L.length + C.size, ∀ x : MX n, (C.wires (L.map (fun col => col x))).getD t false = edgeTarget p x := by
    intro p hpne
    have hmem : p ∈ ps := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hpne, Finset.mem_univ p⟩)
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < gs.length := by simpa [gs] using hk
    refine ⟨L.length + k, by simp only [C, Circuit.size]; omega, fun x => ?_⟩
    change (wiresFrom gs (L.map (fun col => col x))).getD (L.length + k) false = edgeTarget p x
    rw [show L.length + k = (L.map (fun col => col x)).length + k by simp,
      wiresFrom_getD_indep gs _ (fun gt hgt w hw => by simp; exact hind gt hgt w hw) k hk']
    have hgk : gs[k]'hk' = pairGate p := by simp [gs, hget]
    rw [hgk]
    rcases p with ⟨i, ⟨r, hr⟩⟩
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · simp only [pairGate, edgeTarget, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, id_eq, Bool.and_true, hkN_val _ x]; rfl
    · simp only [pairGate, edgeTarget, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, id_eq, Bool.and_true, hkB_val _ x, hkN_val _ x]; rfl
    · simp only [pairGate, edgeTarget, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, id_eq, Bool.and_true, hkN_val _ x, hkB_val _ x]; rfl
  have hhas_g0 : ∃ t < L.length + C.size, ∀ x : MX n, (C.wires (L.map (fun col => col x))).getD t false = g0 x := by
    have hcases : g0 ∈ mraw n ∪ S.image mneg ∨ (∃ p : Fin n × Fin 3, edgeTarget p = g0) := by
      rcases Finset.mem_union.mp hg0 with hr | hn
      · exact Or.inl (Finset.mem_union_left _ hr)
      · simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hn
        rcases hn with ((⟨v, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
        · exact Or.inr ⟨(j, 0), rfl⟩
        · exact Or.inr ⟨(j, 1), rfl⟩
        · exact Or.inr ⟨(j, 2), rfl⟩
    rcases hcases with hL | ⟨p, rfl⟩
    · obtain ⟨k, hk, hv⟩ := hmemL g0 hL
      refine ⟨k, by simp only [C, Circuit.size]; omega, fun x => ?_⟩
      change (wiresFrom gs (L.map (fun col => col x))).getD k false = g0 x
      rw [wiresFrom_getD_prefix gs _ k (by simp [hk]), hv x]
    · have hpne : p ≠ p0 := fun he => hne (congrArg edgeTarget he)
      exact hhas_other p hpne
  refine ⟨C, hmono, hRB, ?_, ?_, ?_⟩
  · change 0 < L.length + C.size; omega
  · change C.size ≤ 3 * n - 1; simp only [C, Circuit.size, hgs_len]; exact le_rfl
  intro target htarget
  have hcases : (∃ v : MV n, mneg v = target) ∨ (∃ p : Fin n × Fin 3, edgeTarget p = target) := by
    simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at htarget
    rcases htarget with ((⟨v, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨(j, 0), rfl⟩
    · exact Or.inr ⟨(j, 1), rfl⟩
    · exact Or.inr ⟨(j, 2), rfl⟩
  rcases hcases with ⟨v, rfl⟩ | ⟨p, rfl⟩
  · refine ⟨kN v, ?_, fun x _ => ?_⟩
    · change kN v < L.length + C.size; have := hkN_lt v; omega
    change (wiresFrom gs (L.map (fun col => col x))).getD (kN v) false = mneg v x
    rw [wiresFrom_getD_prefix gs _ (kN v) (by simp [hkN_lt v]), hkN_val v x]
  · by_cases hp : p = p0
    · subst hp
      obtain ⟨t, ht, hv⟩ := hhas_g0
      exact ⟨t, ht, fun x hx => (hv x).trans (hagree x hx).symm⟩
    · obtain ⟨t, ht, hv⟩ := hhas_other p hp
      exact ⟨t, ht, fun x _ => hv x⟩

private lemma mkeeps_iff {n : ℕ} (hn : 0 < n) (A : Finset (MX n)) :
    (∀ (S : Finset (MV n)) (g : ℕ), mfits A S g ↔ mfits (Finset.univ : Finset (MX n)) S g) ↔
      mtested A ∧ mseparates A := by
  constructor
  · intro heq
    have ht : mtested A := by
      intro i
      by_contra hno
      push Not at hno
      obtain ⟨g, hfit⟩ := mfits_of_not_tested i hno
      have huniv := (heq _ g).mp hfit
      have hcov := ((mfits_univ_iff _ g).mp huniv).1 i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false, or_self] at hcov
    have hs : mseparates A := by
      have hcontra_pair : ∀ f ∈ mneed n, ∀ g ∈ mraw n ∪ mneed n, f ≠ g → ∃ x ∈ A, f x ≠ g x := by
        intro f hf g hg hne
        by_contra hall
        push Not at hall
        have hcases : (∃ v0 : MV n, mneg v0 = f) ∨ (∃ p0 : Fin n × Fin 3, edgeTarget p0 = f) := by
          simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
          rcases hf with ((⟨v, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
          · exact Or.inl ⟨v, rfl⟩
          · exact Or.inr ⟨(j, 0), rfl⟩
          · exact Or.inr ⟨(j, 1), rfl⟩
          · exact Or.inr ⟨(j, 2), rfl⟩
        rcases hcases with ⟨v0, rfl⟩ | ⟨p0, rfl⟩
        · have hg_cases : g ∈ mraw n ∪ (Finset.univ.erase v0).image mneg ∨
              ∃ p1 : Fin n × Fin 3, edgeTarget p1 = g := by
            rcases Finset.mem_union.mp hg with hgr | hgn
            · exact Or.inl (Finset.mem_union_left _ hgr)
            · simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hgn
              rcases hgn with ((⟨v1, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
              · have hvne : v1 ≠ v0 := fun he => hne (congrArg mneg he.symm)
                exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                  (Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ v1⟩)))
              · exact Or.inr ⟨(j, 0), rfl⟩
              · exact Or.inr ⟨(j, 1), rfl⟩
              · exact Or.inr ⟨(j, 2), rfl⟩
          rcases hg_cases with hgL | ⟨p1, rfl⟩
          · have hfit := mfits_of_neg_dup v0 g hgL hall
            have huniv := (heq _ (3 * n)).mp hfit
            have hsz := ((mfits_univ_iff _ (3 * n)).mp huniv).2
            have hcard : (Finset.univ.erase v0 : Finset (MV n)).card = 2 * n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ,
                Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
              omega
            rw [hcard] at hsz; omega
          · have hfit := mfits_of_edge_dup p1 (mneg v0)
              (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v0))))))
              hne (fun x hx => (hall x hx).symm)
            have huniv := (heq _ (3 * n - 1)).mp hfit
            have hsz := ((mfits_univ_iff _ (3 * n - 1)).mp huniv).2
            have hcard : (Finset.univ : Finset (MV n)).card = 2 * n := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
            rw [hcard] at hsz; omega
        · have hfit := mfits_of_edge_dup p0 g hg hne.symm hall
          have huniv := (heq _ (3 * n - 1)).mp hfit
          have hsz := ((mfits_univ_iff _ (3 * n - 1)).mp huniv).2
          have hcard : (Finset.univ : Finset (MV n)).card = 2 * n := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
          rw [hcard] at hsz; omega
      exact ⟨fun f hf g hg hne => hcontra_pair f hf g (Finset.mem_union_right _ hg) hne,
        fun f hf g hg => hcontra_pair f hf g (Finset.mem_union_left _ hg) (mneed_ne_mraw hf hg)⟩
    exact ⟨ht, hs⟩
  · rintro ⟨ht, hs⟩ S g
    constructor
    · intro hf
      exact (mfits_univ_iff S g).mpr (mcover_and_size_of_fits ht hs hf)
    · intro hf
      exact mfits_mono (Finset.subset_univ A) hf

private noncomputable def mcount {n : ℕ} (e : MX n → ℕ) (f : MX n → Bool) : ℕ :=
  ((Finset.univ : Finset (MX n)).filter (fun x => f x = true)).sum e

private noncomputable def mdist {n : ℕ} (e : MX n → ℕ) (f g : MX n → Bool) : ℕ :=
  mcount e (fun x => !(f x == g x))

private lemma mvalid_iff {n : ℕ} (hn : 0 < n) (D : ℕ) (w : MX n → ℕ) :
    (∀ loss : MX n → ℕ, (∑ x, loss x) < D → ∀ (seeds : Finset (MV n)) (gates : ℕ),
      mfits (Finset.univ.filter (fun x : MX n => loss x < w x)) seeds gates ↔
        mfits Finset.univ seeds gates) ↔
    (∀ i : Fin n, D ≤ (Finset.univ.filter (fun u : MX n => (i, false) ∉ u ∧ (i, true) ∉ u)).sum
      (fun u => min (w u) (w (insert (i, false) (insert (i, true) u))))) ∧
    (∀ f ∈ mneed n, ∀ g ∈ mneed n, f ≠ g → D ≤ mdist w f g) ∧
    (∀ f ∈ mneed n, ∀ g ∈ mraw n, D ≤ mdist w f g) := by
  have hrew : (∀ loss : MX n → ℕ, (∑ x, loss x) < D → ∀ (seeds : Finset (MV n)) (gates : ℕ),
      mfits (Finset.univ.filter (fun x : MX n => loss x < w x)) seeds gates ↔
        mfits Finset.univ seeds gates) ↔
      (∀ loss : MX n → ℕ, (∑ x, loss x) < D →
        mtested (Finset.univ.filter (fun x : MX n => loss x < w x)) ∧
        mseparates (Finset.univ.filter (fun x : MX n => loss x < w x))) :=
    forall_congr' (fun loss => imp_congr_right (fun _ => mkeeps_iff hn _))
  rw [hrew]
  have hsep_one : ∀ (f g : MX n → Bool),
      (∀ loss : MX n → ℕ, (∑ x, loss x) < D →
        ∃ x ∈ Finset.univ.filter (fun x : MX n => loss x < w x), f x ≠ g x) ↔
      D ≤ mdist w f g := by
    intro f g
    have hneq_iff : ∀ x : MX n, (!(f x == g x) = true) ↔ f x ≠ g x := by
      intro x; cases f x <;> cases g x <;> simp
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      let loss : MX n → ℕ := fun x => if f x ≠ g x then w x else 0
      have hsum : (∑ x : MX n, loss x) = mdist w f g := by
        simp only [loss, mdist, mcount, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases f x <;> cases g x <;> simp
      obtain ⟨x, hx, hne⟩ := h loss (hsum.symm ▸ hlt)
      have hlw : loss x < w x := (Finset.mem_filter.mp hx).2
      simp [loss, hne] at hlw
    · intro hD loss hloss
      by_contra hno
      push Not at hno
      have hge : ∀ x ∈ Finset.univ.filter (fun x : MX n => !(f x == g x) = true), w x ≤ loss x := by
        intro x hx
        have hne : f x ≠ g x := (hneq_iff x).mp (Finset.mem_filter.mp hx).2
        by_contra hlt; push Not at hlt
        exact hne (hno x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩))
      have hle : mdist w f g ≤ ∑ x : MX n, loss x :=
        (Finset.sum_le_sum hge).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      omega
  have hpair_one : ∀ i : Fin n,
      (∀ loss : MX n → ℕ, (∑ x, loss x) < D →
        ∃ u ∈ Finset.univ.filter (fun x : MX n => loss x < w x),
          (i, false) ∉ u ∧ (i, true) ∉ u ∧
          insert (i, false) (insert (i, true) u) ∈ Finset.univ.filter (fun x : MX n => loss x < w x)) ↔
      D ≤ (Finset.univ.filter (fun u : MX n => (i, false) ∉ u ∧ (i, true) ∉ u)).sum
        (fun u => min (w u) (w (insert (i, false) (insert (i, true) u)))) := by
    intro i
    let U0 : Finset (MX n) := Finset.univ.filter (fun u => (i, false) ∉ u ∧ (i, true) ∉ u)
    let U1 : Finset (MX n) := Finset.univ.filter (fun u => (i, false) ∈ u ∧ (i, true) ∈ u)
    let up : MX n → MX n := fun u => insert (i, false) (insert (i, true) u)
    let dn : MX n → MX n := fun u => (u.erase (i, false)).erase (i, true)
    have hdisj : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hdn_up : ∀ u ∈ U0, dn (up u) = u := by
      intro u hu
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hu).2
      have hne : (i, false) ≠ (i, true) := by simp
      have h0' : (i, false) ∉ insert (i, true) u := by simp [h0, hne]
      dsimp only [dn, up]
      rw [Finset.erase_insert h0', Finset.erase_insert h1]
    have hup_dn : ∀ u ∈ U1, up (dn u) = u := by
      intro u hu
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hu).2
      have hne : (i, true) ≠ (i, false) := by simp
      have h1' : (i, true) ∈ u.erase (i, false) := Finset.mem_erase.mpr ⟨hne, h1⟩
      dsimp only [up, dn]
      rw [Finset.insert_erase h1', Finset.insert_erase h0]
    have hU1_eq : U1 = U0.image up := by
      ext x
      simp only [U0, U1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨dn x, ⟨?_, Finset.notMem_erase _ _⟩, hup_dn x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩)⟩
        exact fun h => Finset.notMem_erase (i, false) x (Finset.mem_of_mem_erase h)
      · rintro ⟨u, _, rfl⟩
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hup_inj : Set.InjOn up (↑U0 : Set (MX n)) := by
      intro u1 h1 u2 h2 heq
      have := congrArg dn heq
      rwa [hdn_up u1 h1, hdn_up u2 h2] at this
    have hsum_pair : ∀ f : MX n → ℕ,
        (U0 ∪ U1).sum f = U0.sum (fun u => f u + f (up u)) := by
      intro f
      rw [Finset.sum_union hdisj, hU1_eq, Finset.sum_image hup_inj, Finset.sum_add_distrib]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      let loss : MX n → ℕ := fun x =>
        if x ∈ U0 then (if w x ≤ w (up x) then w x else 0)
        else if x ∈ U1 then (if w (dn x) ≤ w x then 0 else w x)
        else 0
      have hloss_sum : (∑ x : MX n, loss x) = U0.sum (fun u => min (w u) (w (up u))) := by
        have hzero : ∀ x ∈ (Finset.univ \ (U0 ∪ U1)), loss x = 0 := by
          intro x hx
          have hnot : x ∉ U0 ∪ U1 := (Finset.mem_sdiff.mp hx).2
          have h0 : x ∉ U0 := fun h => hnot (Finset.mem_union_left _ h)
          have h1 : x ∉ U1 := fun h => hnot (Finset.mem_union_right _ h)
          simp [loss, h0, h1]
        have hun : (U0 ∪ U1) ∪ (Finset.univ \ (U0 ∪ U1)) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [← hun, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_eq_zero hzero, add_zero, hsum_pair]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hup_not0 : up u ∉ U0 := fun h => (Finset.mem_filter.mp h).2.1 (Finset.mem_insert_self _ _)
        have hup_in1 : up u ∈ U1 := hU1_eq ▸ Finset.mem_image_of_mem up hu
        simp only [loss, if_pos hu, if_neg hup_not0, if_pos hup_in1, hdn_up u hu]
        split_ifs <;> omega
      obtain ⟨u, huL, h0, h1, hupL⟩ := h loss (hloss_sum.symm ▸ hlt)
      have hu0 : u ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩
      have hup_not0 : up u ∉ U0 := fun h => (Finset.mem_filter.mp h).2.1 (Finset.mem_insert_self _ _)
      have hup_in1 : up u ∈ U1 := hU1_eq ▸ Finset.mem_image_of_mem up hu0
      have hlt1 : loss u < w u := (Finset.mem_filter.mp huL).2
      have hlt2 : loss (up u) < w (up u) := (Finset.mem_filter.mp hupL).2
      simp only [loss, if_pos hu0, if_neg hup_not0, if_pos hup_in1, hdn_up u hu0] at hlt1 hlt2
      split_ifs at hlt1 hlt2 <;> omega
    · intro hD loss hloss
      by_contra hno
      push Not at hno
      have hle_u : ∀ u ∈ U0, min (w u) (w (up u)) ≤ loss u + loss (up u) := by
        intro u hu
        obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hu).2
        by_cases h1lt : loss u < w u
        · have hnot : up u ∉ Finset.univ.filter (fun x : MX n => loss x < w x) :=
            hno u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1lt⟩) h0 h1
          have hge : w (up u) ≤ loss (up u) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
          omega
        · omega
      have hle : U0.sum (fun u => min (w u) (w (up u))) ≤ ∑ x : MX n, loss x := by
        calc U0.sum (fun u => min (w u) (w (up u)))
            ≤ U0.sum (fun u => loss u + loss (up u)) := Finset.sum_le_sum hle_u
          _ = (U0 ∪ U1).sum loss := (hsum_pair loss).symm
          _ ≤ ∑ x : MX n, loss x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hD' : D ≤ U0.sum (fun u => min (w u) (w (up u))) := hD
      omega
  constructor
  · intro h
    refine ⟨fun i => (hpair_one i).mp (fun loss hloss => (h loss hloss).1 i),
      fun f hf g hg hne => (hsep_one f g).mp (fun loss hloss => (h loss hloss).2.1 f hf g hg hne),
      fun f hf g hg => (hsep_one f g).mp (fun loss hloss => (h loss hloss).2.2 f hf g hg)⟩
  · rintro ⟨hp, hnn, hnr⟩ loss hloss
    exact ⟨fun i => (hpair_one i).mpr (hp i) loss hloss,
      ⟨fun f hf g hg hne => (hsep_one f g).mpr (hnn f hf g hg hne) loss hloss,
       fun f hf g hg => (hsep_one f g).mpr (hnr f hf g hg) loss hloss⟩⟩

end MatchingValid

private lemma mcount_add {n : ℕ} (e1 e2 : MX n → ℕ) (f : MX n → Bool) :
    mcount (fun x => e1 x + e2 x) f = mcount e1 f + mcount e2 f := by
  simp only [mcount, Finset.sum_add_distrib]

private lemma mcount_mul {n : ℕ} (c : ℕ) (e : MX n → ℕ) (f : MX n → Bool) :
    mcount (fun x => c * e x) f = c * mcount e f := by
  simp only [mcount, ← Finset.mul_sum]

private lemma mdist_add {n : ℕ} (e1 e2 : MX n → ℕ) (f g : MX n → Bool) :
    mdist (fun x => e1 x + e2 x) f g = mdist e1 f g + mdist e2 f g :=
  mcount_add e1 e2 _

private lemma mdist_mul {n : ℕ} (c : ℕ) (e : MX n → ℕ) (f g : MX n → Bool) :
    mdist (fun x => c * e x) f g = c * mdist e f g :=
  mcount_mul c e _

private lemma mcount_le_of_imp {n : ℕ} (e : MX n → ℕ) {f g : MX n → Bool}
    (himp : ∀ x : MX n, f x = true → g x = true) :
    mcount e f ≤ mcount e g := by
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, himp x (Finset.mem_filter.mp hx).2⟩

private lemma mcount_eq_of_supp {n : ℕ} (e : MX n → ℕ) {f g : MX n → Bool}
    (hiff : ∀ x : MX n, 0 < e x → (f x = true ↔ g x = true)) :
    mcount e f = mcount e g := by
  simp only [mcount, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h0 : e x = 0
  · simp [h0]
  · have hpos : 0 < e x := Nat.pos_of_ne_zero h0
    by_cases hf : f x = true
    · rw [if_pos hf, if_pos ((hiff x hpos).mp hf)]
    · rw [if_neg hf, if_neg (fun hg => hf ((hiff x hpos).mpr hg))]

private lemma mcount_disj_add {n : ℕ} (e : MX n → ℕ) {f g h : MX n → Bool}
    (hdisj : ∀ x : MX n, 0 < e x → ¬ (f x = true ∧ g x = true))
    (hun : ∀ x : MX n, 0 < e x → (h x = true ↔ f x = true ∨ g x = true)) :
    mcount e f + mcount e g = mcount e h := by
  simp only [mcount, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h0 : e x = 0
  · simp [h0]
  · have hpos : 0 < e x := Nat.pos_of_ne_zero h0
    by_cases hf : f x = true
    · have hg : g x ≠ true := fun hg => hdisj x hpos ⟨hf, hg⟩
      have hh : h x = true := (hun x hpos).mpr (Or.inl hf)
      simp [hf, hg, hh]
    · by_cases hg : g x = true
      · have hh : h x = true := (hun x hpos).mpr (Or.inr hg)
        simp [hf, hg, hh]
      · have hh : h x ≠ true := fun hh => ((hun x hpos).mp hh).elim hf hg
        simp [hf, hg, hh]

private lemma mcount_true {n : ℕ} (e : MX n → ℕ) :
    mcount e (fun _ => true) = ∑ x : MX n, e x := by
  simp [mcount]

private lemma mdist_false {n : ℕ} (e : MX n → ℕ) (f : MX n → Bool) :
    mdist e f (fun _ => false) = mcount e f := by
  simp only [mdist, mcount]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases f x <;> rfl

private lemma mdir_true_imp_mneg_ne {n : ℕ} (i : Fin n) (b c : Bool) (hbc : b ≠ c) (x : MX n)
    (hx : mdir i true x = true) : (!(mneg (i, b) x == mneg (i, c) x)) = true := by
  simp only [mdir, mneg, Bool.not_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
  cases b <;> cases c
  · exact absurd rfl hbc
  · simp only [mneg, hx.1, hx.2]; rfl
  · simp only [mneg, hx.1, hx.2]; rfl
  · exact absurd rfl hbc

private lemma mdir_imp_mneg_ne_mzz {n : ℕ} (i : Fin n) (b : Bool) (x : MX n)
    (hx : mdir i (!b) x = true) : (!(mneg (i, b) x == mzz i x)) = true := by
  cases b
  · simp only [Bool.not_false, mdir, mneg, Bool.not_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [mneg, mzz, hx.1, hx.2]; rfl
  · simp only [Bool.not_true, mdir, mneg, Bool.not_false, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [mneg, mzz, hx.1, hx.2]; rfl

private lemma mdir_imp_mzz_ne_mneg {n : ℕ} (i : Fin n) (c : Bool) (x : MX n)
    (hx : mdir i (!c) x = true) : (!(mzz i x == mneg (i, c) x)) = true := by
  cases c
  · simp only [Bool.not_false, mdir, mneg, Bool.not_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [mneg, mzz, hx.1, hx.2]; rfl
  · simp only [Bool.not_true, mdir, mneg, Bool.not_false, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [mneg, mzz, hx.1, hx.2]; rfl

private lemma mdir_ne_diff_iff {n : ℕ} (i j : Fin n) (s : Bool) (x : MX n)
    (hdj : mdiff j x = true) (hdi : mdiff i x = true) :
    (!(mdir i s x == mdiff j x) = true) ↔ mdir i (!s) x = true := by
  rw [hdj]
  simp only [mdiff, msame] at hdi
  cases s <;> simp only [mdir, mneg, Bool.not_false, Bool.not_true] <;>
    cases h0 : mbit (i, false) x <;> cases h1 : mbit (i, true) x <;> simp [h0, h1] at hdi ⊢

private lemma mstar_sep_need_need {n : ℕ} (D t : ℕ)
    (W : MX n → ℕ)
    (star : Finset (MX n))
    (hstar_empty : (∅ : MX n) ∈ star)
    (hstar_edge : ∀ i : Fin n, ({(i, false), (i, true)} : MX n) ∈ star)
    (hW_star : ∀ f g : MX n → Bool, (∃ x ∈ star, f x ≠ g x) → t * D ≤ mdist W f g)
    (hW_dir_ge : ∀ (i : Fin n) (s : Bool), t * D ≤ mcount W (mdir i s))
    (hdir_disj : ∀ (i : Fin n) (x : MX n), ¬ (mdir i false x = true ∧ mdir i true x = true))
    (hC3_W : ∀ (i j : Fin n), i ≠ j → ∀ (s z : Bool), t * D ≤ mdist W (mdir i s) (mdir j z)) :
    ∀ f ∈ mneed n, ∀ g ∈ mneed n, f ≠ g → t * D ≤ mdist W f g := by
  intro f hf g hg hne
  have hfc : (∃ v : MV n, mneg v = f) ∨ (∃ i : Fin n, mzz i = f) ∨ (∃ (i : Fin n) (s : Bool), mdir i s = f) := by
    simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, false, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, true, mdir_true_eq_mzo i⟩)
  have hgc : (∃ w : MV n, mneg w = g) ∨ (∃ j : Fin n, mzz j = g) ∨ (∃ (j : Fin n) (z : Bool), mdir j z = g) := by
    simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with ((⟨w, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, false, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, true, mdir_true_eq_mzo j⟩)
  rcases hfc with ⟨⟨i, b⟩, rfl⟩ | ⟨i, rfl⟩ | ⟨i, s, rfl⟩
  · rcases hgc with ⟨⟨j, c⟩, rfl⟩ | ⟨j, rfl⟩ | ⟨j, z, rfl⟩
    · by_cases hij : i = j
      · subst hij
        have hbc : b ≠ c := fun h => hne (by subst h; rfl)
        exact (hW_dir_ge i true).trans (mcount_le_of_imp W (mdir_true_imp_mneg_ne i b c hbc))
      · exact hW_star _ _ ⟨{(i, false), (i, true)}, hstar_edge i, by
          cases b <;> cases c <;> simp [mneg, mbit, Ne.symm hij]⟩
    · by_cases hij : i = j
      · subst hij
        exact (hW_dir_ge i (!b)).trans (mcount_le_of_imp W (mdir_imp_mneg_ne_mzz i b))
      · exact hW_star _ _ ⟨{(i, false), (i, true)}, hstar_edge i, by
          cases b <;> simp [mneg, mzz, mbit, Ne.symm hij]⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mneg, mdir, mbit]⟩
  · rcases hgc with ⟨⟨j, c⟩, rfl⟩ | ⟨j, rfl⟩ | ⟨j, z, rfl⟩
    · by_cases hij : i = j
      · subst hij
        exact (hW_dir_ge i (!c)).trans (mcount_le_of_imp W (mdir_imp_mzz_ne_mneg i c))
      · exact hW_star _ _ ⟨{(i, false), (i, true)}, hstar_edge i, by
          cases c <;> simp [mneg, mzz, mbit, Ne.symm hij]⟩
    · have hij : i ≠ j := fun h => hne (by subst h; rfl)
      exact hW_star _ _ ⟨{(i, false), (i, true)}, hstar_edge i, by simp [mzz, mneg, mbit, hij.symm]⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mzz, mneg, mdir, mbit]⟩
  · rcases hgc with ⟨⟨j, c⟩, rfl⟩ | ⟨j, rfl⟩ | ⟨j, z, rfl⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mneg, mdir, mbit]⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mzz, mneg, mdir, mbit]⟩
    · by_cases hij : i = j
      · subst hij
        have hsz : s ≠ z := fun h => hne (by subst h; rfl)
        refine (hW_dir_ge i s).trans (mcount_le_of_imp W (fun x hx => ?_))
        have hz0 : mdir i z x = false := by
          cases hzv : mdir i z x
          · rfl
          · cases s <;> cases z
            · exact absurd rfl hsz
            · exact False.elim (hdir_disj i x ⟨hx, hzv⟩)
            · exact False.elim (hdir_disj i x ⟨hzv, hx⟩)
            · exact absurd rfl hsz
        simp [hx, hz0]
      · exact hC3_W i j hij s z

private lemma mstar_sep_need_raw {n : ℕ} (D t : ℕ)
    (W : MX n → ℕ)
    (star : Finset (MX n))
    (hstar_empty : (∅ : MX n) ∈ star)
    (hstar_edge : ∀ i : Fin n, ({(i, false), (i, true)} : MX n) ∈ star)
    (hW_star : ∀ f g : MX n → Bool, (∃ x ∈ star, f x ≠ g x) → t * D ≤ mdist W f g)
    (hW_dir_ge : ∀ (i : Fin n) (s : Bool), t * D ≤ mcount W (mdir i s))
    (hC2_W : ∀ (i : Fin n) (s : Bool) (k : Fin n), t * D ≤ mdist W (mdir i s) (mdiff k)) :
    ∀ f ∈ mneed n, ∀ g ∈ mraw n, t * D ≤ mdist W f g := by
  intro f hf g hg
  have hfc : (∃ v : MV n, mneg v = f) ∨ (∃ i : Fin n, mzz i = f) ∨ (∃ (i : Fin n) (s : Bool), mdir i s = f) := by
    simp only [mneed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, false, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, true, mdir_true_eq_mzo i⟩)
  have hgc : (g = fun _ => false) ∨ (g = fun _ => true) ∨ (∃ w : MV n, mbit w = g) ∨
      (∃ k : Fin n, msame k = g) ∨ (∃ k : Fin n, mdiff k = g) := by
    simp only [mraw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hg
    tauto
  rcases hfc with ⟨⟨i, b⟩, rfl⟩ | ⟨i, rfl⟩ | ⟨i, s, rfl⟩
  · rcases hgc with rfl | rfl | ⟨w, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mneg, mbit]⟩
    · exact hW_star _ _ ⟨{(i, false), (i, true)}, hstar_edge i, by cases b <;> simp [mneg, mbit]⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mneg, mbit]⟩
    · exact hW_star _ _ ⟨{(i, false), (i, true)}, hstar_edge i, by
        cases b <;> by_cases hki : k = i <;> simp [mneg, mbit, msame, hki]⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mneg, mbit, mdiff, msame]⟩
  · rcases hgc with rfl | rfl | ⟨w, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mzz, mneg, mbit]⟩
    · exact hW_star _ _ ⟨{(i, false), (i, true)}, hstar_edge i, by simp [mzz, mneg, mbit]⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mzz, mneg, mbit]⟩
    · exact hW_star _ _ ⟨{(i, false), (i, true)}, hstar_edge i, by
        by_cases hki : k = i <;> simp [mzz, mneg, mbit, msame, hki]⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mzz, mneg, mbit, mdiff, msame]⟩
  · rcases hgc with rfl | rfl | ⟨⟨k, c⟩, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [mdist_false]; exact hW_dir_ge i s
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mdir, mbit]⟩
    · exact hW_star _ _ ⟨{(k, false), (k, true)}, hstar_edge k, by
        cases s <;> cases c <;> by_cases hik : i = k <;> simp [mdir, mneg, mbit, hik]⟩
    · exact hW_star _ _ ⟨∅, hstar_empty, by simp [mdir, mbit, msame]⟩
    · exact hC2_W i s k

lemma main_60334 (n h d : ℕ) (hn : 0 < n) (_hh : 0 < h) (_hd : 0 < d) :
    let D := 2 * h + d
    let star : Finset (MX n) := insert ∅ (Finset.univ.image (fun i : Fin n => ({(i, false), (i, true)} : MX n)))
    ∀ u : MX n → ℕ, (∑ x, u x) = 4 * h →
      (∀ x, 0 < u x → ∀ i : Fin n, mdiff i x = true) →
      (∀ i : Fin n, mcount u (mdir i true) = 2 * h) →
      (∀ i j : Fin n, i ≠ j → mcount u (fun x => mdir i true x && mdir j true x) = h) →
      let w := fun x : MX n => u x + (if x ∈ star then D else 0)
      ∀ (t : ℕ), 0 < t → ∀ e : MX n → ℕ,
        (∀ loss : MX n → ℕ, (∑ x, loss x) < t * D → ∀ (seeds : Finset (MV n)) (gates : ℕ),
          mfits (Finset.univ.filter (fun x : MX n => loss x < t * w x + e x)) seeds gates ↔
            mfits Finset.univ seeds gates) ↔
        (∀ i s, t * d ≤ mcount e (mdir i s)) ∧
        (∀ i s j, t * d ≤ mdist e (mdir i s) (mdiff j)) ∧
        (∀ i j : Fin n, i ≠ j → ∀ s z, t * d ≤ mdist e (mdir i s) (mdir j z)) := by
  dsimp only
  set D := 2 * h + d
  set star : Finset (MX n) := insert ∅ (Finset.univ.image (fun i : Fin n => ({(i, false), (i, true)} : MX n)))
  intro u husum hudiff hudir hupair t _ht e
  let w : MX n → ℕ := fun x => u x + (if x ∈ star then D else 0)
  let W : MX n → ℕ := fun x => t * w x + e x
  have hW_decomp : W = fun x => t * u x + (t * (if x ∈ star then D else 0) + e x) := by
    funext x; dsimp only [W, w]; ring
  have hW_star : ∀ f g : MX n → Bool, (∃ x ∈ star, f x ≠ g x) → t * D ≤ mdist W f g := by
    rintro f g ⟨x0, hx0, hne⟩
    have hmem : x0 ∈ (Finset.univ : Finset (MX n)).filter (fun x => !(f x == g x) = true) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x0, ?_⟩
      cases hf : f x0 <;> cases hg : g x0 <;> simp_all
    have hle := Finset.single_le_sum (f := W) (fun _ _ => Nat.zero_le _) hmem
    have hWx0 : t * D ≤ W x0 := by
      dsimp only [W, w]; rw [if_pos hx0]; nlinarith
    exact hWx0.trans hle
  have hstar_empty : (∅ : MX n) ∈ star := Finset.mem_insert_self _ _
  have hstar_edge : ∀ i : Fin n, ({(i, false), (i, true)} : MX n) ∈ star := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hstar_dir_false : ∀ (i : Fin n) (s : Bool) (x : MX n), x ∈ star → mdir i s x = false := by
    intro i s x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · simp [mdir, mbit]
    · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩
      cases s <;> by_cases hik : i = k <;> simp [mdir, mneg, mbit, hik]
  have hstar_diff_false : ∀ (j : Fin n) (x : MX n), x ∈ star → mdiff j x = false := by
    intro j x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · simp [mdiff, msame, mbit]
    · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩
      by_cases hjk : j = k <;> simp [mdiff, msame, mbit, hjk]
  have hcount_star_zero : ∀ f : MX n → Bool, (∀ x ∈ star, f x = false) →
      mcount (fun x => t * (if x ∈ star then D else 0)) f = 0 := by
    intro f hf
    simp only [mcount]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hfx : f x = true := (Finset.mem_filter.mp hx).2
    have hns : x ∉ star := fun hs => by rw [hf x hs] at hfx; exact absurd hfx (by decide)
    simp [hns]
  have hdir_disj : ∀ (i : Fin n) (x : MX n), ¬ (mdir i false x = true ∧ mdir i true x = true) := by
    intro i x ⟨h0, h1⟩
    simp only [mdir, mneg, Bool.not_false, Bool.not_true, Bool.and_eq_true, Bool.not_eq_true'] at h0 h1
    rw [h0.1] at h1; exact absurd h1.2 (by decide)
  have hdir_cover : ∀ (i : Fin n) (x : MX n), 0 < u x →
      (mdir i false x = true ∨ mdir i true x = true) := by
    intro i x hx
    have hd := hudiff x hx i
    simp only [mdiff, msame, mdir, mneg] at hd ⊢
    cases h0 : mbit (i, false) x <;> cases h1 : mbit (i, true) x <;> simp_all
  have hu_dir_all : ∀ (i : Fin n) (s : Bool), mcount u (mdir i s) = 2 * h := by
    intro i s
    cases s
    · have hadd : mcount u (mdir i false) + mcount u (mdir i true) = mcount u (fun _ => true) :=
        mcount_disj_add u (fun x _ => hdir_disj i x) (fun x hx => by simp [hdir_cover i x hx])
      rw [mcount_true, husum, hudir i] at hadd; omega
    · exact hudir i
  have hu_quad : ∀ (i j : Fin n), i ≠ j → ∀ (s z : Bool),
      mcount u (fun x => mdir i s x && mdir j z x) = h := by
    intro i j hij s z
    have hsplit_z : ∀ s' : Bool,
        mcount u (fun x => mdir i s' x && mdir j false x) +
        mcount u (fun x => mdir i s' x && mdir j true x) = mcount u (mdir i s') := by
      intro s'
      refine mcount_disj_add u ?_ ?_
      · intro x _ ⟨h1, h2⟩
        simp only [Bool.and_eq_true] at h1 h2
        exact hdir_disj j x ⟨h1.2, h2.2⟩
      · intro x hx
        have hc := hdir_cover j x hx
        simp only [Bool.and_eq_true]
        constructor
        · intro hi; rcases hc with h0 | h1
          · exact Or.inl ⟨hi, h0⟩
          · exact Or.inr ⟨hi, h1⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hsplit_s : ∀ z' : Bool,
        mcount u (fun x => mdir i false x && mdir j z' x) +
        mcount u (fun x => mdir i true x && mdir j z' x) = mcount u (mdir j z') := by
      intro z'
      refine mcount_disj_add u ?_ ?_
      · intro x _ ⟨h1, h2⟩
        simp only [Bool.and_eq_true] at h1 h2
        exact hdir_disj i x ⟨h1.1, h2.1⟩
      · intro x hx
        have hc := hdir_cover i x hx
        simp only [Bool.and_eq_true]
        constructor
        · intro hj; rcases hc with h0 | h1
          · exact Or.inl ⟨h0, hj⟩
          · exact Or.inr ⟨h1, hj⟩
        · rintro (⟨_, hj⟩ | ⟨_, hj⟩) <;> exact hj
    have htt := hupair i j hij
    have htf := hsplit_z true; rw [hu_dir_all i true, htt] at htf
    have hft := hsplit_s true; rw [hu_dir_all j true, htt] at hft
    have hff := hsplit_z false; rw [hu_dir_all i false] at hff
    cases s <;> cases z <;> omega
  have hcount_W_dir : ∀ (i : Fin n) (s : Bool),
      mcount W (mdir i s) = t * (2 * h) + mcount e (mdir i s) := by
    intro i s
    rw [hW_decomp, mcount_add, mcount_add, mcount_mul, hu_dir_all i s,
      hcount_star_zero _ (fun x hx => hstar_dir_false i s x hx), zero_add]
  have hdist_W_dir_diff : ∀ (i j : Fin n) (s : Bool),
      mdist W (mdir i s) (mdiff j) = t * (2 * h) + mdist e (mdir i s) (mdiff j) := by
    intro i j s
    have hstar0 : ∀ x ∈ star, (!(mdir i s x == mdiff j x)) = false := fun x hx => by
      rw [hstar_dir_false i s x hx, hstar_diff_false j x hx]; rfl
    have hu_eq : mdist u (mdir i s) (mdiff j) = mcount u (mdir i (!s)) := by
      refine mcount_eq_of_supp u (fun x hx => mdir_ne_diff_iff i j s x (hudiff x hx j) (hudiff x hx i))
    rw [hW_decomp, mdist_add, mdist_add, mdist_mul, hu_eq, hu_dir_all i (!s),
      show mdist (fun x => t * if x ∈ star then D else 0) (mdir i s) (mdiff j) = 0 from
        hcount_star_zero _ hstar0, zero_add]
  have hdist_W_dir_dir : ∀ (i j : Fin n), i ≠ j → ∀ (s z : Bool),
      mdist W (mdir i s) (mdir j z) = t * (2 * h) + mdist e (mdir i s) (mdir j z) := by
    intro i j hij s z
    have hstar0 : ∀ x ∈ star, (!(mdir i s x == mdir j z x)) = false := fun x hx => by
      rw [hstar_dir_false i s x hx, hstar_dir_false j z x hx]; rfl
    have hu_eq : mdist u (mdir i s) (mdir j z) = 2 * h := by
      have hadd : mcount u (fun x => mdir i s x && mdir j (!z) x) +
          mcount u (fun x => mdir i (!s) x && mdir j z x) = mdist u (mdir i s) (mdir j z) := by
        refine mcount_disj_add u ?_ ?_
        · intro x _ ⟨h1, h2⟩
          simp only [Bool.and_eq_true] at h1 h2
          cases s
          · exact hdir_disj i x ⟨h1.1, h2.1⟩
          · exact hdir_disj i x ⟨h2.1, h1.1⟩
        · intro x hx
          have hci := hdir_cover i x hx
          have hcj := hdir_cover j x hx
          have hdi := hdir_disj i x
          have hdj := hdir_disj j x
          have hi_iff : mdir i (!s) x = true ↔ mdir i s x = false := by
            cases s <;> cases h0 : mdir i false x <;> cases h1 : mdir i true x <;> simp_all
          have hj_iff : mdir j (!z) x = true ↔ mdir j z x = false := by
            cases z <;> cases h0 : mdir j false x <;> cases h1 : mdir j true x <;> simp_all
          simp only [Bool.and_eq_true, hi_iff, hj_iff]
          cases mdir i s x <;> cases mdir j z x <;> simp
      rw [hu_quad i j hij s (!z), hu_quad i j hij (!s) z] at hadd
      omega
    rw [hW_decomp, mdist_add, mdist_add, mdist_mul, hu_eq,
      show mdist (fun x => t * if x ∈ star then D else 0) (mdir i s) (mdir j z) = 0 from
        hcount_star_zero _ hstar0, zero_add]
  have hmneed_dir : ∀ (i : Fin n) (s : Bool), mdir i s ∈ mneed n := fun i s => by
    cases s
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · rw [mdir_true_eq_mzo]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hmraw_false : (fun _ : MX n => false) ∈ mraw n :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
  have hmraw_diff : ∀ j : Fin n, mdiff j ∈ mraw n := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hpair_ok : ∀ i : Fin n, t * D ≤
      (Finset.univ.filter (fun u : MX n => (i, false) ∉ u ∧ (i, true) ∉ u)).sum
        (fun u => min (W u) (W (insert (i, false) (insert (i, true) u)))) := by
    intro i
    have hmem : (∅ : MX n) ∈ Finset.univ.filter (fun u : MX n => (i, false) ∉ u ∧ (i, true) ∉ u) := by simp
    have hle := Finset.single_le_sum
      (f := fun u : MX n => min (W u) (W (insert (i, false) (insert (i, true) u))))
      (fun _ _ => Nat.zero_le _) hmem
    have hW0 : t * D ≤ W ∅ := by dsimp only [W, w]; rw [if_pos hstar_empty]; nlinarith
    have hW1 : t * D ≤ W (insert (i, false) (insert (i, true) ∅)) := by
      dsimp only [W, w]
      have hmem1 : insert (i, false) (insert (i, true) (∅ : MX n)) ∈ star := hstar_edge i
      rw [if_pos hmem1]; nlinarith
    have hmin : t * D ≤ min (W ∅) (W (insert (i, false) (insert (i, true) ∅))) := le_min hW0 hW1
    exact hmin.trans hle
  rw [mvalid_iff hn (t * D) W]
  have htD : t * D = t * (2 * h) + t * d := by dsimp only [D]; ring
  constructor
  · rintro ⟨_, hnn, hnr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i s
      have h1 := hnr (mdir i s) (hmneed_dir i s) (fun _ => false) hmraw_false
      rw [mdist_false, hcount_W_dir i s] at h1
      omega
    · intro i s j
      have h1 := hnr (mdir i s) (hmneed_dir i s) (mdiff j) (hmraw_diff j)
      rw [hdist_W_dir_diff i j s] at h1
      omega
    · intro i j hij s z
      have hne : mdir i s ≠ mdir j z := by
        intro heq
        have hval := congrFun heq {(i, s)}
        cases s <;> cases z <;> simp [mdir, mneg, mbit] at hval
        · exact hij hval.symm
        · exact hij hval.symm
      have h1 := hnn (mdir i s) (hmneed_dir i s) (mdir j z) (hmneed_dir j z) hne
      rw [hdist_W_dir_dir i j hij s z] at h1
      omega
  · rintro ⟨hC1, hC2, hC3⟩
    have hW_dir_ge : ∀ (i : Fin n) (s : Bool), t * D ≤ mcount W (mdir i s) := fun i s => by
      rw [hcount_W_dir i s]; have := hC1 i s; omega
    refine ⟨hpair_ok,
      mstar_sep_need_need D t W star hstar_empty hstar_edge hW_star hW_dir_ge hdir_disj
        (fun i j hij s z => by rw [hdist_W_dir_dir i j hij s z]; have := hC3 i j hij s z; omega),
      mstar_sep_need_raw D t W star hstar_empty hstar_edge hW_star hW_dir_ge
        (fun i s k => by rw [hdist_W_dir_diff i k s]; have := hC2 i s k; omega)⟩

private lemma filter_eq_any {α : Type*} {s : Finset α} {p q : α → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    @Finset.filter α p dp s = @Finset.filter α q dq s := by
  ext x
  rw [@Finset.mem_filter α p dp s x, @Finset.mem_filter α q dq s x, h x]

lemma bridge_60334 :
∀ (n h d : Nat), 0 < n → 0 < h → 0 < d →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Fin n
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  let D := 2*h+d
  let directed := fun (i : I) (s : Bool) (x : X) => bit (i,s) x && neg (i,!s) x
  let different := fun (i : I) (x : X) => !(same i x)
  let count := fun (e : X → Nat) (f : X → Bool) =>
    ((Finset.univ : Finset X).filter (fun x => f x = true)).sum e
  let dist := fun (e : X → Nat) (f g : X → Bool) => count e (fun x => !(f x == g x))
  let star : Finset X := insert ∅ (Finset.univ.image (fun i : I => ({(i,false),(i,true)} : X)))
  ∀ u : X → Nat, (∑ x, u x) = 4*h →
    (∀ x, 0 < u x → ∀ i : I, different i x = true) →
    (∀ i : I, count u (directed i true) = 2*h) →
    (∀ i j : I, i ≠ j → count u (fun x => directed i true x && directed j true x) = h) →
    let w := fun x : X => u x + (if x ∈ star then D else 0)
    ∀ (t : Nat), 0 < t → ∀ e : X → Nat,
      (valid (t*D) (fun x => t*w x + e x) ↔
        (∀ i s, t*d ≤ count e (directed i s)) ∧
        (∀ i s j, t*d ≤ dist e (directed i s) (different j)) ∧
        (∀ i j : I, i ≠ j → ∀ s z, t*d ≤ dist e (directed i s) (directed j z))) := by
  intro n h d hn hh hd
  dsimp only
  have hm := main_60334 n h d hn hh hd
  dsimp only [mfits, mraw, mneed, mcount, mdist, mdir, mdiff, msame, mzz, mzo, mneg, mbit] at hm
  convert hm
  all_goals
    first
    | (simp only [mbit, mneg, msame, mdiff, mzz, mdir, mzo, Bool.not_false]; congr!)
    | (apply filter_eq_any; intro x; apply iff_of_eq; congr!)

end PEqualNP.Outside.L_meta_60334_aux

open PEqualNP.Outside.L_meta_60334_aux in
theorem PEqualNP.Outside.L_meta_60334 :
∀ (n h d : Nat), 0 < n → 0 < h → 0 < d →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Fin n
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  let D := 2*h+d
  let directed := fun (i : I) (s : Bool) (x : X) => bit (i,s) x && neg (i,!s) x
  let different := fun (i : I) (x : X) => !(same i x)
  let count := fun (e : X → Nat) (f : X → Bool) =>
    ((Finset.univ : Finset X).filter (fun x => f x = true)).sum e
  let dist := fun (e : X → Nat) (f g : X → Bool) => count e (fun x => !(f x == g x))
  let star : Finset X := insert ∅ (Finset.univ.image (fun i : I => ({(i,false),(i,true)} : X)))
  ∀ u : X → Nat, (∑ x, u x) = 4*h →
    (∀ x, 0 < u x → ∀ i : I, different i x = true) →
    (∀ i : I, count u (directed i true) = 2*h) →
    (∀ i j : I, i ≠ j → count u (fun x => directed i true x && directed j true x) = h) →
    let w := fun x : X => u x + (if x ∈ star then D else 0)
    ∀ (t : Nat), 0 < t → ∀ e : X → Nat,
      (valid (t*D) (fun x => t*w x + e x) ↔
        (∀ i s, t*d ≤ count e (directed i s)) ∧
        (∀ i s j, t*d ≤ dist e (directed i s) (different j)) ∧
        (∀ i j : I, i ≠ j → ∀ s z, t*d ≤ dist e (directed i s) (directed j z))) :=
  bridge_60334
