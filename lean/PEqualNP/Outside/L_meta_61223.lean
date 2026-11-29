import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61223_aux

open Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

lemma bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

def wiresFrom (x : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma wiresFrom_nil (x : List Bool) : wiresFrom x [] = x := rfl

lemma wiresFrom_cons (x : List Bool) (g : Gate) (gs : List Gate) :
    wiresFrom x (g :: gs) =
    wiresFrom (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) gs := rfl

lemma wiresFrom_append (x : List Bool) (gs1 gs2 : List Gate) :
    wiresFrom x (gs1 ++ gs2) = wiresFrom (wiresFrom x gs1) gs2 :=
  List.foldl_append

lemma wiresFrom_length (x : List Bool) (gs : List Gate) :
    (wiresFrom x gs).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_snoc_last {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma wiresFrom_prefix (x : List Bool) (gs1 gs2 : List Gate) (w : ℕ)
    (hw : w < x.length + gs1.length) :
    (wiresFrom x (gs1 ++ gs2)).getD w false = (wiresFrom x gs1).getD w false := by
  rw [wiresFrom_append]
  set base := wiresFrom x gs1
  have hlen : w < base.length := by rw [wiresFrom_length]; exact hw
  clear_value base
  induction gs2 generalizing base with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons]
    have hlen' : w < (base ++ [g.op.eval (g.inputs.map fun i => base.getD i false)]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [ih _ hlen', getD_append_left _ _ _ _ hlen]

lemma wiresFrom_snoc_last (x : List Bool) (gs : List Gate) (g : Gate) :
    (wiresFrom x (gs ++ [g])).getD (x.length + gs.length) false =
    g.op.eval (g.inputs.map fun i => (wiresFrom x gs).getD i false) := by
  rw [wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
  have hlen : (wiresFrom x gs).length = x.length + gs.length := wiresFrom_length x gs
  rw [← hlen, getD_snoc_last]

structure CircState (m : ℕ) where
  gs : List Gate
  hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
  hwf : ∀ i : Fin gs.length, ∀ w ∈ (gs.get i).inputs, w < m + i.val

def CircState.empty (m : ℕ) : CircState m where
  gs := []
  hmono := fun _ h => absurd h (List.not_mem_nil)
  hwf := fun i => Fin.elim0 i

def CircState.evalW {m : ℕ} (st : CircState m) (x : List Bool) (w : ℕ) : Bool :=
  (wiresFrom x st.gs).getD w false

def CircState.Extends {m : ℕ} (st1 st2 : CircState m) : Prop :=
  ∃ extra : List Gate, st2.gs = st1.gs ++ extra

lemma CircState.extends_refl {m : ℕ} (st : CircState m) : st.Extends st :=
  ⟨[], by simp⟩

lemma CircState.extends_trans {m : ℕ} {st1 st2 st3 : CircState m}
    (h12 : st1.Extends st2) (h23 : st2.Extends st3) : st1.Extends st3 := by
  rcases h12 with ⟨e1, he1⟩
  rcases h23 with ⟨e2, he2⟩
  exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩

lemma CircState.extends_length {m : ℕ} {st1 st2 : CircState m}
    (h : st1.Extends st2) : st1.gs.length ≤ st2.gs.length := by
  rcases h with ⟨e, he⟩
  rw [he, List.length_append]
  omega

lemma CircState.evalW_of_extends {m : ℕ} {st1 st2 : CircState m}
    (h : st1.Extends st2) (x : List Bool) (hx : x.length = m) (w : ℕ)
    (hw : w < m + st1.gs.length) :
    st2.evalW x w = st1.evalW x w := by
  rcases h with ⟨extra, he⟩
  unfold evalW
  rw [he]
  exact wiresFrom_prefix x st1.gs extra w (by omega)

def CircState.push {m : ℕ} (st : CircState m) (g : Gate)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hw : ∀ w ∈ g.inputs, w < m + st.gs.length) : CircState m := {
  gs := st.gs ++ [g]
  hmono := fun g' hg' => by
    rcases List.mem_append.mp hg' with h1 | h2
    · exact st.hmono g' h1
    · rw [List.mem_singleton.mp h2]; exact hm
  hwf := fun i w hwi => by
    by_cases hlt : i.val < st.gs.length
    · have hget : (st.gs ++ [g]).get i = st.gs.get ⟨i.val, hlt⟩ := by
        simp only [List.get_eq_getElem, List.getElem_append_left hlt]
      rw [hget] at hwi
      exact st.hwf ⟨i.val, hlt⟩ w hwi
    · have heq : i.val = st.gs.length := by
        have hi := i.isLt
        simp only [List.length_append, List.length_singleton] at hi
        omega
      have hget : (st.gs ++ [g]).get i = g := by
        simp only [List.get_eq_getElem, heq]
        rw [List.getElem_append_right le_rfl]
        simp
      rw [hget] at hwi
      rw [heq]
      exact hw w hwi
}

lemma CircState.push_extends {m : ℕ} (st : CircState m) (g : Gate)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hw : ∀ w ∈ g.inputs, w < m + st.gs.length) :
    st.Extends (st.push g hm hw) :=
  ⟨[g], rfl⟩

lemma CircState.push_length {m : ℕ} (st : CircState m) (g : Gate)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hw : ∀ w ∈ g.inputs, w < m + st.gs.length) :
    (st.push g hm hw).gs.length = st.gs.length + 1 := by
  simp [push]

lemma CircState.push_eval_last {m : ℕ} (st : CircState m) (g : Gate)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hw : ∀ w ∈ g.inputs, w < m + st.gs.length)
    (x : List Bool) (hx : x.length = m) :
    (st.push g hm hw).evalW x (m + st.gs.length) =
    g.op.eval (g.inputs.map (st.evalW x)) := by
  subst hx
  exact wiresFrom_snoc_last x st.gs g

def pushConstTrue {m : ℕ} (st : CircState m) : CircState m × ℕ :=
  (st.push ⟨GateOp.and, []⟩ ⟨Or.inl rfl, by simp⟩ (fun _ h => absurd h List.not_mem_nil),
   m + st.gs.length)

def pushConstFalse {m : ℕ} (st : CircState m) : CircState m × ℕ :=
  (st.push ⟨GateOp.or, []⟩ ⟨Or.inr rfl, by simp⟩ (fun _ h => absurd h List.not_mem_nil),
   m + st.gs.length)

lemma pushConstTrue_spec {m : ℕ} (st : CircState m) :
    let res := pushConstTrue st
    st.Extends res.1 ∧ res.1.gs.length = st.gs.length + 1 ∧ res.2 < m + res.1.gs.length ∧
    ∀ x : List Bool, x.length = m → res.1.evalW x res.2 = true := by
  dsimp only [pushConstTrue]
  refine ⟨⟨_, rfl⟩, by simp [CircState.push], by simp [CircState.push], fun x hx => ?_⟩
  rw [CircState.push_eval_last _ _ _ _ x hx]
  rfl

lemma pushConstFalse_spec {m : ℕ} (st : CircState m) :
    let res := pushConstFalse st
    st.Extends res.1 ∧ res.1.gs.length = st.gs.length + 1 ∧ res.2 < m + res.1.gs.length ∧
    ∀ x : List Bool, x.length = m → res.1.evalW x res.2 = false := by
  dsimp only [pushConstFalse]
  refine ⟨⟨_, rfl⟩, by simp [CircState.push], by simp [CircState.push], fun x hx => ?_⟩
  rw [CircState.push_eval_last _ _ _ _ x hx]
  rfl

def pushAnd2 {m : ℕ} (st : CircState m) (w1 w2 : ℕ)
    (h1 : w1 < m + st.gs.length) (h2 : w2 < m + st.gs.length) : CircState m × ℕ :=
  (st.push ⟨GateOp.and, [w1, w2]⟩ ⟨Or.inl rfl, by simp⟩ (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption),
   m + st.gs.length)

def pushOr2 {m : ℕ} (st : CircState m) (w1 w2 : ℕ)
    (h1 : w1 < m + st.gs.length) (h2 : w2 < m + st.gs.length) : CircState m × ℕ :=
  (st.push ⟨GateOp.or, [w1, w2]⟩ ⟨Or.inr rfl, by simp⟩ (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption),
   m + st.gs.length)

lemma pushAnd2_spec {m : ℕ} (st : CircState m) (w1 w2 : ℕ)
    (h1 : w1 < m + st.gs.length) (h2 : w2 < m + st.gs.length) :
    let res := pushAnd2 st w1 w2 h1 h2
    st.Extends res.1 ∧ res.1.gs.length = st.gs.length + 1 ∧ res.2 < m + res.1.gs.length ∧
    ∀ x : List Bool, x.length = m →
      res.1.evalW x res.2 = (st.evalW x w1 && st.evalW x w2) := by
  dsimp only [pushAnd2]
  refine ⟨⟨_, rfl⟩, by simp [CircState.push], by simp [CircState.push], fun x hx => ?_⟩
  rw [CircState.push_eval_last _ _ _ _ x hx]
  simp [GateOp.eval]

lemma pushOr2_spec {m : ℕ} (st : CircState m) (w1 w2 : ℕ)
    (h1 : w1 < m + st.gs.length) (h2 : w2 < m + st.gs.length) :
    let res := pushOr2 st w1 w2 h1 h2
    st.Extends res.1 ∧ res.1.gs.length = st.gs.length + 1 ∧ res.2 < m + res.1.gs.length ∧
    ∀ x : List Bool, x.length = m →
      res.1.evalW x res.2 = (st.evalW x w1 || st.evalW x w2) := by
  dsimp only [pushOr2]
  refine ⟨⟨_, rfl⟩, by simp [CircState.push], by simp [CircState.push], fun x hx => ?_⟩
  rw [CircState.push_eval_last _ _ _ _ x hx]
  simp [GateOp.eval]

def pushAndList {m : ℕ} (st : CircState m) (wTrue : ℕ) (hwT : wTrue < m + st.gs.length) :
    ∀ (ws : List ℕ), (∀ w ∈ ws, w < m + st.gs.length) → CircState m × ℕ
  | [], _ => (st, wTrue)
  | [w], _ => (st, w)
  | w :: w' :: rest, hws =>
    let res := pushAndList st wTrue hwT (w' :: rest) (fun u hu => hws u (List.mem_cons_of_mem w hu))
    let st1 := res.1
    let wTail := res.2
    if h1 : w < m + st1.gs.length then
      if h2 : wTail < m + st1.gs.length then
        pushAnd2 st1 w wTail h1 h2
      else (st1, wTrue)
    else (st1, wTrue)

lemma pushAndList_spec {m : ℕ} (st : CircState m) (wTrue : ℕ) (hwT : wTrue < m + st.gs.length)
    (ws : List ℕ) (hws : ∀ w ∈ ws, w < m + st.gs.length) :
    let res := pushAndList st wTrue hwT ws hws
    st.Extends res.1 ∧ res.1.gs.length ≤ st.gs.length + ws.length ∧ res.2 < m + res.1.gs.length ∧
    ∀ x : List Bool, x.length = m → st.evalW x wTrue = true →
      res.1.evalW x res.2 = ws.all (st.evalW x) := by
  induction ws with
  | nil =>
    refine ⟨CircState.extends_refl st, by simp [pushAndList], hwT, fun x _ hT => ?_⟩
    simpa [pushAndList] using hT
  | cons w rest ih =>
    cases rest with
    | nil =>
      refine ⟨CircState.extends_refl st, by simp [pushAndList], hws w (List.mem_cons_self ..),
        fun x _ _ => ?_⟩
      simp [pushAndList]
    | cons w' rest' =>
      have hsub : ∀ u ∈ w' :: rest', u < m + st.gs.length := fun u hu => hws u (List.mem_cons_of_mem w hu)
      obtain ⟨hext1, hlen1, hwTail, heval1⟩ := ih hsub
      set res1 := pushAndList st wTrue hwT (w' :: rest') hsub
      have hw_lt : w < m + res1.1.gs.length := by
        have := CircState.extends_length hext1
        have := hws w (List.mem_cons_self ..)
        omega
      have hres_eq : pushAndList st wTrue hwT (w :: w' :: rest') hws =
          pushAnd2 res1.1 w res1.2 hw_lt hwTail := by
        unfold pushAndList
        dsimp only
        split_ifs with h1'
        · rfl
        · exact absurd hw_lt h1'
      rw [hres_eq]
      obtain ⟨hext2, hlen2, hwOut, heval2⟩ := pushAnd2_spec res1.1 w res1.2 hw_lt hwTail
      refine ⟨CircState.extends_trans hext1 hext2, ?_, hwOut, fun x hx hT => ?_⟩
      · simp only [List.length_cons] at hlen1 ⊢
        omega
      · rw [heval2 x hx, CircState.evalW_of_extends hext1 x hx w (hws w (List.mem_cons_self ..)),
          heval1 x hx hT]
        simp

def pushOrList {m : ℕ} (st : CircState m) (wFalse : ℕ) (hwF : wFalse < m + st.gs.length) :
    ∀ (ws : List ℕ), (∀ w ∈ ws, w < m + st.gs.length) → CircState m × ℕ
  | [], _ => (st, wFalse)
  | [w], _ => (st, w)
  | w :: w' :: rest, hws =>
    let res := pushOrList st wFalse hwF (w' :: rest) (fun u hu => hws u (List.mem_cons_of_mem w hu))
    let st1 := res.1
    let wTail := res.2
    if h1 : w < m + st1.gs.length then
      if h2 : wTail < m + st1.gs.length then
        pushOr2 st1 w wTail h1 h2
      else (st1, wFalse)
    else (st1, wFalse)

lemma pushOrList_spec {m : ℕ} (st : CircState m) (wFalse : ℕ) (hwF : wFalse < m + st.gs.length)
    (ws : List ℕ) (hws : ∀ w ∈ ws, w < m + st.gs.length) :
    let res := pushOrList st wFalse hwF ws hws
    st.Extends res.1 ∧ res.1.gs.length ≤ st.gs.length + ws.length ∧ res.2 < m + res.1.gs.length ∧
    ∀ x : List Bool, x.length = m → st.evalW x wFalse = false →
      res.1.evalW x res.2 = ws.any (st.evalW x) := by
  induction ws with
  | nil =>
    refine ⟨CircState.extends_refl st, by simp [pushOrList], hwF, fun x _ hF => ?_⟩
    simpa [pushOrList] using hF
  | cons w rest ih =>
    cases rest with
    | nil =>
      refine ⟨CircState.extends_refl st, by simp [pushOrList], hws w (List.mem_cons_self ..),
        fun x _ _ => ?_⟩
      simp [pushOrList]
    | cons w' rest' =>
      have hsub : ∀ u ∈ w' :: rest', u < m + st.gs.length := fun u hu => hws u (List.mem_cons_of_mem w hu)
      obtain ⟨hext1, hlen1, hwTail, heval1⟩ := ih hsub
      set res1 := pushOrList st wFalse hwF (w' :: rest') hsub
      have hw_lt : w < m + res1.1.gs.length := by
        have := CircState.extends_length hext1
        have := hws w (List.mem_cons_self ..)
        omega
      have hres_eq : pushOrList st wFalse hwF (w :: w' :: rest') hws =
          pushOr2 res1.1 w res1.2 hw_lt hwTail := by
        unfold pushOrList
        dsimp only
        split_ifs with h1'
        · rfl
        · exact absurd hw_lt h1'
      rw [hres_eq]
      obtain ⟨hext2, hlen2, hwOut, heval2⟩ := pushOr2_spec res1.1 w res1.2 hw_lt hwTail
      refine ⟨CircState.extends_trans hext1 hext2, ?_, hwOut, fun x hx hF => ?_⟩
      · simp only [List.length_cons] at hlen1 ⊢
        omega
      · rw [heval2 x hx, CircState.evalW_of_extends hext1 x hx w (hws w (List.mem_cons_self ..)),
          heval1 x hx hF]
        simp

lemma fin3_derangement (f : Fin 3 → Fin 3) (hinj : Function.Injective f)
    (hder : ∀ a, f a ≠ a) :
    (∀ a, f a = a + 1) ∨ (∀ a, f a = a + 2) := by
  have hmem3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x; fin_cases x <;> simp
  have h0 := hder 0
  have h1 := hder 1
  have h2 := hder 2
  have h01 : f 0 ≠ f 1 := fun h => absurd (hinj h) (by decide)
  have h02 : f 0 ≠ f 2 := fun h => absurd (hinj h) (by decide)
  have h12 : f 1 ≠ f 2 := fun h => absurd (hinj h) (by decide)
  rcases hmem3 (f 0) with hc0 | hc0 | hc0
  · exact absurd hc0 h0
  · have hc1 : f 1 = 2 := by
      rcases hmem3 (f 1) with h | h | h
      · exfalso
        rcases hmem3 (f 2) with h' | h' | h'
        · exact h12 (h.trans h'.symm)
        · exact h02 (hc0.trans h'.symm)
        · exact h2 h'
      · exact absurd h h1
      · exact h
    have hc2 : f 2 = 0 := by
      rcases hmem3 (f 2) with h | h | h
      · exact h
      · exact absurd (hc0.trans h.symm) h02
      · exact absurd h h2
    left; intro a; fin_cases a <;> simp [hc0, hc1, hc2]
  · have hc1 : f 1 = 0 := by
      rcases hmem3 (f 1) with h | h | h
      · exact h
      · exact absurd h h1
      · exact absurd (hc0.trans h.symm) h01
    have hc2 : f 2 = 1 := by
      rcases hmem3 (f 2) with h | h | h
      · exact absurd (hc1.trans h.symm) h12
      · exact h
      · exact absurd h h2
    right; intro a; fin_cases a <;> simp [hc0, hc1, hc2]

def shiftCol (π : Fin 3 → Fin 3) (τ : Equiv.Perm (Fin 3)) (b : Bool) (a : Fin 3) : Fin 3 :=
  π (τ⁻¹ a + if b then 2 else 1)

lemma shiftCol_inj (π : Fin 3 → Fin 3) (hπ : Function.Injective π) (τ : Equiv.Perm (Fin 3))
    (b : Bool) : Function.Injective (shiftCol π τ b) := by
  intro a1 a2 heq
  unfold shiftCol at heq
  have h1 := hπ heq
  have h2 : τ⁻¹ a1 = τ⁻¹ a2 := by
    cases b <;> exact add_right_cancel h1
  exact τ⁻¹.injective h2

lemma shiftCol_ne (π : Fin 3 → Fin 3) (hπ : Function.Injective π) (τ : Equiv.Perm (Fin 3))
    (b : Bool) (a : Fin 3) : π a ≠ shiftCol π τ b (τ a) := by
  unfold shiftCol
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  intro h
  have h1 := hπ h
  cases b <;> (revert h1; fin_cases a <;> decide)

lemma exists_shiftCol (π ψ : Fin 3 → Fin 3) (hπ : Function.Injective π)
    (hψ : Function.Injective ψ) (τ : Equiv.Perm (Fin 3))
    (hne : ∀ a, π a ≠ ψ (τ a)) :
    ∃ b : Bool, ψ = shiftCol π τ b := by
  let eπ : Equiv.Perm (Fin 3) := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ)
  let f : Fin 3 → Fin 3 := fun a => eπ⁻¹ (ψ (τ a))
  have hf_inj : Function.Injective f := fun a1 a2 h =>
    τ.injective (hψ (eπ⁻¹.injective h))
  have hf_der : ∀ a, f a ≠ a := fun a h => by
    have h1 : π (f a) = π a := congrArg π h
    have h2 : π (f a) = ψ (τ a) := eπ.apply_symm_apply (ψ (τ a))
    exact hne a (h1.symm.trans h2)
  rcases fin3_derangement f hf_inj hf_der with h1 | h2
  · refine ⟨false, funext fun a => ?_⟩
    have hfa := h1 (τ⁻¹ a)
    have hπf : π (f (τ⁻¹ a)) = ψ a := by
      have h0 : π (f (τ⁻¹ a)) = ψ (τ (τ⁻¹ a)) := eπ.apply_symm_apply _
      simpa [Equiv.Perm.inv_def] using h0
    rw [← hπf, hfa]
    rfl
  · refine ⟨true, funext fun a => ?_⟩
    have hfa := h2 (τ⁻¹ a)
    have hπf : π (f (τ⁻¹ a)) = ψ a := by
      have h0 : π (f (τ⁻¹ a)) = ψ (τ (τ⁻¹ a)) := eπ.apply_symm_apply _
      simpa [Equiv.Perm.inv_def] using h0
    rw [← hπf, hfa]
    rfl

def litVar {r : ℕ} (idx : Fin (2 * r)) : Fin r :=
  ⟨idx.val / 2, by omega⟩

def litBit {r : ℕ} (idx : Fin (2 * r)) : Bool :=
  decide (idx.val % 2 = 1)

def mkLit {r : ℕ} (u : Fin r) (b : Bool) : Fin (2 * r) :=
  ⟨2 * u.val + if b then 1 else 0, by
    cases b
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]; omega⟩

def negLit {r : ℕ} (idx : Fin (2 * r)) : Fin (2 * r) :=
  mkLit (litVar idx) !(litBit idx)

lemma litVar_mkLit {r : ℕ} (u : Fin r) (b : Bool) : litVar (mkLit u b) = u := by
  apply Fin.ext
  unfold litVar mkLit
  cases b
  · simp only [Bool.false_eq_true, ite_false]; omega
  · simp only [ite_true]; omega

lemma litBit_mkLit {r : ℕ} (u : Fin r) (b : Bool) : litBit (mkLit u b) = b := by
  unfold litBit mkLit
  cases b <;> simp

lemma mkLit_litVar_litBit {r : ℕ} (idx : Fin (2 * r)) : mkLit (litVar idx) (litBit idx) = idx := by
  apply Fin.ext
  unfold mkLit litVar litBit
  by_cases h : idx.val % 2 = 1 <;> simp [h] <;> omega

lemma negLit_mkLit {r : ℕ} (u : Fin r) (b : Bool) : negLit (mkLit u b) = mkLit u (!b) := by
  unfold negLit
  rw [litVar_mkLit, litBit_mkLit]

lemma negLit_invol {r : ℕ} (idx : Fin (2 * r)) : negLit (negLit idx) = idx := by
  rw [← mkLit_litVar_litBit idx, negLit_mkLit, negLit_mkLit, Bool.not_not]

lemma negLit_ne {r : ℕ} (idx : Fin (2 * r)) : negLit idx ≠ idx := by
  intro h
  have h1 := congrArg litBit h
  unfold negLit at h1
  rw [litBit_mkLit] at h1
  cases litBit idx <;> simp at h1

def evalLit {r : ℕ} (y : Fin r → Bool) (idx : Fin (2 * r)) : Bool :=
  decide (y (litVar idx) = litBit idx)

lemma evalLit_neg {r : ℕ} (y : Fin r → Bool) (idx : Fin (2 * r)) :
    evalLit y (negLit idx) = !(evalLit y idx) := by
  unfold evalLit negLit
  rw [litVar_mkLit, litBit_mkLit]
  cases y (litVar idx) <;> cases litBit idx <;> decide

def ReachUpTo {N : ℕ} (E : Fin N → Fin N → Prop) : ℕ → Fin N → Fin N → Prop
  | 0, p, q => E p q
  | d + 1, p, q =>
    if hd : d < N then
      ReachUpTo E d p q ∨ (ReachUpTo E d p ⟨d, hd⟩ ∧ ReachUpTo E d ⟨d, hd⟩ q)
    else ReachUpTo E d p q

lemma reachUpTo_trans_lt {N : ℕ} (E : Fin N → Fin N → Prop) :
    ∀ d : ℕ, d ≤ N →
      (∀ p q, ReachUpTo E d p q → Relation.TransGen E p q) ∧
      (∀ p q s, ReachUpTo E d p q → ReachUpTo E d q s → q.val < d → ReachUpTo E d p s) := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨fun p q h => Relation.TransGen.single h, fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | succ d ih =>
    intro hd
    have hltN : d < N := by omega
    obtain ⟨hsub, htr⟩ := ih (by omega)
    constructor
    · intro p q h
      simp only [ReachUpTo, hltN, dite_true] at h
      rcases h with h1 | ⟨h1, h2⟩
      · exact hsub p q h1
      · exact Relation.TransGen.trans (hsub p ⟨d, hltN⟩ h1) (hsub ⟨d, hltN⟩ q h2)
    · intro p q s hpq hqs hqlt
      simp only [ReachUpTo, hltN, dite_true] at hpq hqs ⊢
      by_cases hqd : q.val = d
      · have hqeq : q = ⟨d, hltN⟩ := Fin.ext hqd
        subst hqeq
        rcases hpq with h1 | ⟨h1, _⟩
        · rcases hqs with h2 | ⟨_, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        · rcases hqs with h2 | ⟨_, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
      · have hqlt' : q.val < d := by omega
        rcases hpq with h1 | ⟨h1, h1'⟩ <;> rcases hqs with h2 | ⟨h2, h2'⟩
        · exact Or.inl (htr p q s h1 h2 hqlt')
        · exact Or.inr ⟨htr p q ⟨d, hltN⟩ h1 h2 hqlt', h2'⟩
        · exact Or.inr ⟨h1, htr ⟨d, hltN⟩ q s h1' h2 hqlt'⟩
        · exact Or.inr ⟨h1, h2'⟩

lemma reachUpTo_mono {N : ℕ} (E : Fin N → Fin N → Prop) {d : ℕ} {p q : Fin N}
    (h : ReachUpTo E d p q) : ReachUpTo E (d + 1) p q := by
  unfold ReachUpTo
  split_ifs
  · exact Or.inl h
  · exact h

lemma reachUpTo_of_edge {N : ℕ} (E : Fin N → Fin N → Prop) (d : ℕ) {p q : Fin N}
    (h : E p q) : ReachUpTo E d p q := by
  induction d with
  | zero => exact h
  | succ d ih => exact reachUpTo_mono E ih

lemma reachUpTo_N_iff_transGen {N : ℕ} (E : Fin N → Fin N → Prop) (p q : Fin N) :
    ReachUpTo E N p q ↔ Relation.TransGen E p q := by
  obtain ⟨hsub, htr⟩ := reachUpTo_trans_lt E N le_rfl
  constructor
  · exact hsub p q
  · intro h
    induction h with
    | single h1 => exact reachUpTo_of_edge E N h1
    | tail _ hbc ih => exact htr _ _ _ ih (reachUpTo_of_edge E N hbc) (Fin.isLt _)

lemma sat_of_no_both_reach_clean {r : ℕ} (R : Fin (2 * r) → Fin (2 * r) → Prop)
    (hrefl : ∀ p, R p p)
    (htrans : ∀ p q s, R p q → R q s → R p s)
    (hskew : ∀ p q, R p q → R (negLit q) (negLit p))
    (hcons : ∀ u : Fin r, ¬ (R (mkLit u false) (mkLit u true) ∧ R (mkLit u true) (mkLit u false))) :
    ∃ y : Fin r → Bool, ∀ p q, R p q → evalLit y p = true → evalLit y q = true := by
  suffices hgen : ∀ k : ℕ, ∀ R : Fin (2 * r) → Fin (2 * r) → Prop,
      (Finset.univ.filter (fun u : Fin r =>
        ¬ R (mkLit u false) (mkLit u true) ∧ ¬ R (mkLit u true) (mkLit u false))).card = k →
      (∀ p, R p p) →
      (∀ p q s, R p q → R q s → R p s) →
      (∀ p q, R p q → R (negLit q) (negLit p)) →
      (∀ u : Fin r, ¬ (R (mkLit u false) (mkLit u true) ∧ R (mkLit u true) (mkLit u false))) →
      ∃ y : Fin r → Bool, ∀ p q, R p q → evalLit y p = true → evalLit y q = true by
    exact hgen _ R rfl hrefl htrans hskew hcons
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R hk hrefl htrans hskew hcons
    by_cases hk0 : k = 0
    · subst hk0
      have hforced : ∀ u : Fin r, R (mkLit u false) (mkLit u true) ∨ R (mkLit u true) (mkLit u false) := by
        intro u
        by_contra hnot
        push Not at hnot
        have hpos : 0 < (Finset.univ.filter (fun u : Fin r =>
            ¬ R (mkLit u false) (mkLit u true) ∧ ¬ R (mkLit u true) (mkLit u false))).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
        omega
      let y : Fin r → Bool := fun u => decide (R (mkLit u false) (mkLit u true))
      have heval_iff : ∀ p : Fin (2 * r), evalLit y p = true ↔ R (negLit p) p := by
        intro p
        have hp := mkLit_litVar_litBit p
        rw [← hp, negLit_mkLit]
        set u := litVar p
        set b := litBit p
        unfold evalLit
        rw [litVar_mkLit, litBit_mkLit]
        cases b
        · simp only [Bool.not_false, decide_eq_true_eq, y]
          constructor
          · intro h
            have hnf : ¬ R (mkLit u false) (mkLit u true) := by simpa using h
            rcases hforced u with hf | ht
            · exact absurd hf hnf
            · exact ht
          · intro ht
            have hnf : ¬ R (mkLit u false) (mkLit u true) := fun hf => hcons u ⟨hf, ht⟩
            simp [hnf]
        · simp only [Bool.not_true, decide_eq_true_eq, y]
      refine ⟨y, fun p q hpq hp => ?_⟩
      by_contra hnq
      have hnegq : evalLit y (negLit q) = true := by
        rw [evalLit_neg, Bool.eq_false_iff.mpr hnq]; rfl
      have h1 : R (negLit p) p := (heval_iff p).mp hp
      have h2 : R q (negLit q) := by
        have := (heval_iff (negLit q)).mp hnegq
        rwa [negLit_invol] at this
      have h4 : R p (negLit p) :=
        htrans p (negLit q) (negLit p) (htrans p q (negLit q) hpq h2) (hskew p q hpq)
      have hcontra : R (mkLit (litVar p) false) (mkLit (litVar p) true) ∧
          R (mkLit (litVar p) true) (mkLit (litVar p) false) := by
        have hp' := mkLit_litVar_litBit p
        rw [← hp', negLit_mkLit] at h1 h4
        cases hb : litBit p
        · rw [hb] at h1 h4; exact ⟨h4, h1⟩
        · rw [hb] at h1 h4; exact ⟨h1, h4⟩
      exact hcons (litVar p) hcontra
    · have hne : (Finset.univ.filter (fun u : Fin r =>
          ¬ R (mkLit u false) (mkLit u true) ∧ ¬ R (mkLit u true) (mkLit u false))).Nonempty := by
        rw [← Finset.card_pos, hk]; omega
      rcases hne with ⟨u₀, hu₀⟩
      have hu₀_un : ¬ R (mkLit u₀ false) (mkLit u₀ true) ∧ ¬ R (mkLit u₀ true) (mkLit u₀ false) :=
        (Finset.mem_filter.mp hu₀).2
      let pF := mkLit u₀ false
      let pT := mkLit u₀ true
      have hnegF : negLit pF = pT := negLit_mkLit u₀ false
      have hnegT : negLit pT = pF := negLit_mkLit u₀ true
      let R' : Fin (2 * r) → Fin (2 * r) → Prop := fun p q =>
        R p q ∨ (R p pF ∧ R pT q)
      have hrefl' : ∀ p, R' p p := fun p => Or.inl (hrefl p)
      have htrans' : ∀ p q s, R' p q → R' q s → R' p s := by
        intro p q s h1 h2
        rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
        · exact Or.inl (htrans p q s h1 h2)
        · exact Or.inr ⟨htrans p q pF h1 h2a, h2b⟩
        · exact Or.inr ⟨h1a, htrans pT q s h1b h2⟩
        · exact Or.inr ⟨h1a, h2b⟩
      have hskew' : ∀ p q, R' p q → R' (negLit q) (negLit p) := by
        intro p q h
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl (hskew p q h)
        · refine Or.inr ⟨?_, ?_⟩
          · have := hskew pT q h2; rwa [hnegT] at this
          · have := hskew p pF h1; rwa [hnegF] at this
      have hcons' : ∀ u : Fin r,
          ¬ (R' (mkLit u false) (mkLit u true) ∧ R' (mkLit u true) (mkLit u false)) := by
        intro u ⟨h1, h2⟩
        rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
        · exact hcons u ⟨h1, h2⟩
        · exact hu₀_un.2 (htrans pT (mkLit u false) pF h2b (htrans (mkLit u false) (mkLit u true) pF h1 h2a))
        · exact hu₀_un.2 (htrans pT (mkLit u true) pF h1b (htrans (mkLit u true) (mkLit u false) pF h2 h1a))
        · exact hu₀_un.2 (htrans pT (mkLit u false) pF h2b h1a)
      have hR'_u0 : R' pF pT := Or.inr ⟨hrefl pF, hrefl pT⟩
      have hsub_set : Finset.univ.filter (fun u : Fin r =>
          ¬ R' (mkLit u false) (mkLit u true) ∧ ¬ R' (mkLit u true) (mkLit u false)) ⊆
          (Finset.univ.filter (fun u : Fin r =>
            ¬ R (mkLit u false) (mkLit u true) ∧ ¬ R (mkLit u true) (mkLit u false))).erase u₀ := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · intro heq; subst heq; exact hu.1 hR'_u0
        · intro h; exact hu.1 (Or.inl h)
        · intro h; exact hu.2 (Or.inl h)
      have hcard_lt : (Finset.univ.filter (fun u : Fin r =>
          ¬ R' (mkLit u false) (mkLit u true) ∧ ¬ R' (mkLit u true) (mkLit u false))).card < k := by
        have h1 := Finset.card_le_card hsub_set
        rw [Finset.card_erase_of_mem hu₀, hk] at h1
        omega
      obtain ⟨y, hy⟩ := ih _ hcard_lt R' (by convert rfl) hrefl' htrans' hskew' hcons'
      exact ⟨y, fun p q hpq => hy p q (Or.inl hpq)⟩

lemma twoSat_iff {r : ℕ} (E : Fin (2 * r) → Fin (2 * r) → Prop)
    (hskew : ∀ p q, E p q → E (negLit q) (negLit p)) :
    (∃ y : Fin r → Bool, ∀ p q, E p q → evalLit y p = true → evalLit y q = true) ↔
    ∀ u : Fin r, ¬ (Relation.TransGen E (mkLit u false) (mkLit u true) ∧
                    Relation.TransGen E (mkLit u true) (mkLit u false)) := by
  constructor
  · rintro ⟨y, hy⟩ u ⟨hFT, hTF⟩
    have hstep : ∀ p q, Relation.TransGen E p q → evalLit y p = true → evalLit y q = true := by
      intro p q h
      induction h with
      | single h1 => exact hy _ _ h1
      | tail _ hbc ih => intro hp; exact hy _ _ hbc (ih hp)
    cases hyu : y u
    · have hF : evalLit y (mkLit u false) = true := by
        unfold evalLit; rw [litVar_mkLit, litBit_mkLit]; simp [hyu]
      have hT := hstep _ _ hFT hF
      unfold evalLit at hT; rw [litVar_mkLit, litBit_mkLit] at hT; simp [hyu] at hT
    · have hT : evalLit y (mkLit u true) = true := by
        unfold evalLit; rw [litVar_mkLit, litBit_mkLit]; simp [hyu]
      have hF := hstep _ _ hTF hT
      unfold evalLit at hF; rw [litVar_mkLit, litBit_mkLit] at hF; simp [hyu] at hF
  · intro hcons
    let R : Fin (2 * r) → Fin (2 * r) → Prop := fun p q => p = q ∨ Relation.TransGen E p q
    have hrefl : ∀ p, R p p := fun _ => Or.inl rfl
    have htrans : ∀ p q s, R p q → R q s → R p s := by
      intro p q s h1 h2
      rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inr (Relation.TransGen.trans h1 h2)
    have hskewT : ∀ p q, Relation.TransGen E p q → Relation.TransGen E (negLit q) (negLit p) := by
      intro p q h
      induction h with
      | single h1 => exact Relation.TransGen.single (hskew _ _ h1)
      | tail _ hbc ih => exact Relation.TransGen.trans (Relation.TransGen.single (hskew _ _ hbc)) ih
    have hskewR : ∀ p q, R p q → R (negLit q) (negLit p) := by
      intro p q h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (hskewT p q h)
    have hconsR : ∀ u : Fin r,
        ¬ (R (mkLit u false) (mkLit u true) ∧ R (mkLit u true) (mkLit u false)) := by
      intro u ⟨h1, h2⟩
      have hne : mkLit u false ≠ mkLit u true := by
        intro h; have := congrArg litBit h; rw [litBit_mkLit, litBit_mkLit] at this; simp at this
      rcases h1 with h1 | h1
      · exact hne h1
      · rcases h2 with h2 | h2
        · exact hne h2.symm
        · exact hcons u ⟨h1, h2⟩
    obtain ⟨y, hy⟩ := sat_of_no_both_reach_clean R hrefl htrans hskewR hconsR
    exact ⟨y, fun p q hpq => hy p q (Or.inr (Relation.TransGen.single hpq))⟩

def pushFWPairs {m N : ℕ} (t : Fin N) (M0 : Fin N → Fin N → ℕ)
    (st : CircState m) (hM0 : ∀ p q, M0 p q < m + st.gs.length) :
    List (Fin N × Fin N) → CircState m × (Fin N → Fin N → ℕ)
  | [] => (st, M0)
  | (p, q) :: rest =>
    let res1 := pushFWPairs t M0 st hM0 rest
    let st1 := res1.1
    let M1 := res1.2
    if hpt : M0 p t < m + st1.gs.length then
      if htq : M0 t q < m + st1.gs.length then
        let orRes := pushOr2 st1 (M0 p t) (M0 t q) hpt htq
        if hpq : M0 p q < m + orRes.1.gs.length then
          if hor : orRes.2 < m + orRes.1.gs.length then
            let andRes := pushAnd2 orRes.1 (M0 p q) orRes.2 hpq hor
            (andRes.1, fun a b => if a = p ∧ b = q then andRes.2 else M1 a b)
          else (st1, M1)
        else (st1, M1)
      else (st1, M1)
    else (st1, M1)

lemma pushFWPairs_spec {m N : ℕ} (t : Fin N) (M0 : Fin N → Fin N → ℕ)
    (st : CircState m) (hM0 : ∀ p q, M0 p q < m + st.gs.length)
    (l : List (Fin N × Fin N)) :
    let res := pushFWPairs t M0 st hM0 l
    st.Extends res.1 ∧
    res.1.gs.length ≤ st.gs.length + 2 * l.length ∧
    (∀ p q, res.2 p q < m + res.1.gs.length) ∧
    (∀ (x : List Bool), x.length = m → ∀ p q, (p, q) ∈ l →
      res.1.evalW x (res.2 p q) = (st.evalW x (M0 p q) && (st.evalW x (M0 p t) || st.evalW x (M0 t q)))) := by
  induction l with
  | nil =>
    exact ⟨CircState.extends_refl st, by simp [pushFWPairs], hM0,
      fun _ _ _ _ h => absurd h List.not_mem_nil⟩
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    obtain ⟨hext1, hlen1, hM1_lt, heval1⟩ := ih
    set res1 := pushFWPairs t M0 st hM0 rest
    have hpt : M0 p t < m + res1.1.gs.length := by
      have := CircState.extends_length hext1; have := hM0 p t; omega
    have htq : M0 t q < m + res1.1.gs.length := by
      have := CircState.extends_length hext1; have := hM0 t q; omega
    set orRes := pushOr2 res1.1 (M0 p t) (M0 t q) hpt htq
    obtain ⟨hext_or, hlen_or, hor_lt, heval_or⟩ := pushOr2_spec res1.1 (M0 p t) (M0 t q) hpt htq
    have hpq : M0 p q < m + orRes.1.gs.length := by
      have h1 := CircState.extends_length hext1
      have h2 := CircState.extends_length hext_or
      have h3 := hM0 p q
      dsimp only [orRes] at h2 ⊢
      omega
    set andRes := pushAnd2 orRes.1 (M0 p q) orRes.2 hpq hor_lt
    obtain ⟨hext_and, hlen_and, hand_lt, heval_and⟩ := pushAnd2_spec orRes.1 (M0 p q) orRes.2 hpq hor_lt
    have hstep_eq : pushFWPairs t M0 st hM0 ((p, q) :: rest) =
        (andRes.1, fun a b => if a = p ∧ b = q then andRes.2 else res1.2 a b) := by
      unfold pushFWPairs
      dsimp only
      split_ifs with h1'
      · rfl
      · exact absurd hpt h1'
    rw [hstep_eq]
    have hext_tot : st.Extends andRes.1 :=
      CircState.extends_trans hext1 (CircState.extends_trans hext_or hext_and)
    have hext_1a : res1.1.Extends andRes.1 := CircState.extends_trans hext_or hext_and
    refine ⟨hext_tot, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      dsimp only [andRes, orRes, res1] at hlen_and hlen_or hlen1 ⊢
      omega
    · intro a b
      dsimp only
      split_ifs
      · exact hand_lt
      · have := CircState.extends_length hext_1a
        have := hM1_lt a b
        omega
    · intro x hx a b hab
      dsimp only
      by_cases hmatch : a = p ∧ b = q
      · rcases hmatch with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        rw [heval_and x hx,
          CircState.evalW_of_extends (CircState.extends_trans hext1 hext_or) x hx (M0 a b) (hM0 a b),
          heval_or x hx,
          CircState.evalW_of_extends hext1 x hx (M0 a t) (hM0 a t),
          CircState.evalW_of_extends hext1 x hx (M0 t b) (hM0 t b)]
      · simp only [hmatch, ite_false]
        have hrest : (a, b) ∈ rest := by
          rcases List.mem_cons.mp hab with heq | hmem
          · exfalso; exact hmatch (Prod.mk.inj heq)
          · exact hmem
        rw [CircState.evalW_of_extends hext_1a x hx (res1.2 a b) (hM1_lt a b)]
        exact heval1 x hx a b hrest

def allPairs (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun p => (List.finRange N).map fun q => (p, q)

lemma allPairs_length (N : ℕ) : (allPairs N).length = N * N := by
  unfold allPairs
  rw [List.length_flatMap]
  have h1 : ((List.finRange N).map fun p => ((List.finRange N).map fun q => (p, q)).length) =
      List.replicate N N := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [h1, List.sum_replicate, smul_eq_mul]

lemma mem_allPairs {N : ℕ} (p q : Fin N) : (p, q) ∈ allPairs N := by
  unfold allPairs
  rw [List.mem_flatMap]
  exact ⟨p, List.mem_finRange p, List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩⟩

def pushFW {m N : ℕ} (st : CircState m) (M0 : Fin N → Fin N → ℕ)
    (hM0 : ∀ p q, M0 p q < m + st.gs.length) :
    ∀ d : ℕ, d ≤ N → CircState m × (Fin N → Fin N → ℕ)
  | 0, _ => (st, M0)
  | d + 1, hd =>
    let res1 := pushFW st M0 hM0 d (by omega)
    if hlt : ∀ p q, res1.2 p q < m + res1.1.gs.length then
      pushFWPairs ⟨d, hd⟩ res1.2 res1.1 hlt (allPairs N)
    else res1

lemma pushFW_spec {m N : ℕ} (st : CircState m) (M0 : Fin N → Fin N → ℕ)
    (hM0 : ∀ p q, M0 p q < m + st.gs.length)
    (d : ℕ) (hd : d ≤ N) :
    let res := pushFW st M0 hM0 d hd
    st.Extends res.1 ∧
    res.1.gs.length ≤ st.gs.length + 2 * d * N * N ∧
    (∀ p q, res.2 p q < m + res.1.gs.length) ∧
    (∀ (x : List Bool), x.length = m →
      let E : Fin N → Fin N → Prop := fun p q => st.evalW x (M0 p q) = false
      ∀ p q, res.1.evalW x (res.2 p q) = true ↔ ¬ ReachUpTo E d p q) := by
  induction d with
  | zero =>
    refine ⟨CircState.extends_refl st, by simp [pushFW], hM0, fun x _ p q => ?_⟩
    change st.evalW x (M0 p q) = true ↔ ¬ (st.evalW x (M0 p q) = false)
    cases st.evalW x (M0 p q) <;> simp
  | succ d ih =>
    obtain ⟨hext1, hlen1, hM1_lt, heval1⟩ := ih (by omega)
    set res1 := pushFW st M0 hM0 d (by omega)
    have hstep_eq : pushFW st M0 hM0 (d + 1) hd =
        pushFWPairs ⟨d, hd⟩ res1.2 res1.1 hM1_lt (allPairs N) := by
      unfold pushFW
      dsimp only
      split_ifs
      · rfl
      · exact absurd hM1_lt ‹_›
    rw [hstep_eq]
    obtain ⟨hext2, hlen2, hM2_lt, heval2⟩ := pushFWPairs_spec ⟨d, hd⟩ res1.2 res1.1 hM1_lt (allPairs N)
    refine ⟨CircState.extends_trans hext1 hext2, ?_, hM2_lt, fun x hx p q => ?_⟩
    · rw [allPairs_length] at hlen2
      have : 2 * (d + 1) * N * N = 2 * d * N * N + 2 * (N * N) := by ring
      omega
    · rw [heval2 x hx p q (mem_allPairs p q)]
      have hlt : d < N := by omega
      simp only [Bool.and_eq_true, Bool.or_eq_true, ReachUpTo, hlt, dite_true]
      rw [heval1 x hx p q, heval1 x hx p ⟨d, hlt⟩, heval1 x hx ⟨d, hlt⟩ q]
      tauto

def coreColVal {p k : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) : ℕ → Fin 3 → Fin 3
  | 0 => id
  | m + 1 =>
    if hmk : m < k then
      if hmp : m < p then
        let pi := (par ⟨m, hmp⟩).val
        have _ : pi < m + 1 := (hpar ⟨m, hmp⟩).1
        shiftCol (coreColVal par σ hpar α pi) (σ ⟨m, hmp⟩) (α ⟨m, hmk⟩)
      else id
    else id
termination_by m => m

lemma coreColVal_inj {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) :
    ∀ m ≤ k, Function.Injective (coreColVal par σ hpar α m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmk
    cases m with
    | zero =>
      unfold coreColVal
      exact Function.injective_id
    | succ m =>
      have hmk' : m < k := by omega
      have hmp : m < p := by omega
      unfold coreColVal
      simp only [hmk', hmp, dite_true]
      have hpi_lt : (par ⟨m, hmp⟩).val < m + 1 := (hpar ⟨m, hmp⟩).1
      have hpi_le : (par ⟨m, hmp⟩).val ≤ k := (hpar ⟨m, hmp⟩).2
      exact shiftCol_inj _ (ih _ hpi_lt hpi_le) _ _

def leafColVal {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) (u : Fin (p - k)) (b : Bool) : Fin 3 → Fin 3 :=
  let i : Fin p := ⟨k + u.val, by omega⟩
  shiftCol (coreColVal par σ hpar α (par i).val) (σ i) b

lemma leafColVal_inj {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) (u : Fin (p - k)) (b : Bool) :
    Function.Injective (leafColVal hk par σ hpar α u b) := by
  unfold leafColVal
  exact shiftCol_inj _ (coreColVal_inj hk par σ hpar α _ (hpar _).2) _ _

def combineCol {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) (y : Fin (p - k) → Bool) (v : Fin (p + 1)) : Fin 3 → Fin 3 :=
  if hv : v.val ≤ k then
    coreColVal par σ hpar α v.val
  else
    let u : Fin (p - k) := ⟨v.val - k - 1, by omega⟩
    leafColVal hk par σ hpar α u (y u)

def relIdx (n : ℕ) (i j : ℕ) (a b : Fin 3) : ℕ :=
  9 * (i * n + j) + 3 * a.val + b.val

lemma relIdx_lt {n : ℕ} {i j : ℕ} (hi : i < n) (hj : j < n) (a b : Fin 3) :
    relIdx n i j a b < 9 * n * n := by
  unfold relIdx
  have ha := a.isLt
  have hb := b.isLt
  have h1 : i * n + j + 1 ≤ n * n := by
    have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, one_mul] at this
    omega
  nlinarith

def pairWires (n : ℕ) (i j : ℕ) (ci cj : Fin 3 → Fin 3) : List ℕ :=
  ((List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => (a, b)).filterMap
    fun ab => if ci ab.1 = cj ab.2 then some (relIdx n i j ab.1 ab.2) else none

lemma pairWires_length_le (n : ℕ) (i j : ℕ) (ci cj : Fin 3 → Fin 3) :
    (pairWires n i j ci cj).length ≤ 9 := by
  unfold pairWires
  calc
    (((List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => (a, b)).filterMap _).length
      ≤ ((List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => (a, b)).length :=
        List.length_filterMap_le _ _
    _ = 9 := by decide

lemma mem_pairWires_iff (n : ℕ) (i j : ℕ) (ci cj : Fin 3 → Fin 3) (w : ℕ) :
    w ∈ pairWires n i j ci cj ↔ ∃ a b : Fin 3, ci a = cj b ∧ w = relIdx n i j a b := by
  unfold pairWires
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, _, hsome⟩
    split_ifs at hsome with heq
    exact ⟨a, b, heq, (Option.some.inj hsome).symm⟩
  · rintro ⟨a, b, heq, rfl⟩
    refine ⟨(a, b), ?_, by simp [heq]⟩
    rw [List.mem_flatMap]
    exact ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩

def coreCoreWires {p k : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k) (α : Fin k → Bool) : List ℕ :=
  ((List.finRange (k + 1)).flatMap fun i => (List.finRange (k + 1)).map fun j => (i, j)).flatMap
    fun ij =>
      if ij.1 < ij.2 then
        pairWires (p + 1) ij.1.val ij.2.val
          (coreColVal par σ hpar α ij.1.val) (coreColVal par σ hpar α ij.2.val)
      else []

lemma coreCoreWires_length_le {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k) (α : Fin k → Bool) :
    (coreCoreWires par σ hpar α).length ≤ 9 * (p + 1) * (p + 1) := by
  unfold coreCoreWires
  rw [List.length_flatMap]
  have hmap_le : ∀ z ∈ (List.finRange (k + 1)).flatMap (fun i => (List.finRange (k + 1)).map fun j => (i, j)),
      (if z.1 < z.2 then
        pairWires (p + 1) z.1.val z.2.val
          (coreColVal par σ hpar α z.1.val) (coreColVal par σ hpar α z.2.val)
       else []).length ≤ 9 := by
    intro z _
    split_ifs
    · exact pairWires_length_le _ _ _ _ _
    · simp
  have hsum_le : (((List.finRange (k + 1)).flatMap fun i => (List.finRange (k + 1)).map fun j => (i, j)).map
      fun z => (if z.1 < z.2 then
        pairWires (p + 1) z.1.val z.2.val
          (coreColVal par σ hpar α z.1.val) (coreColVal par σ hpar α z.2.val)
       else []).length).sum ≤
      ((List.finRange (k + 1)).flatMap fun i => (List.finRange (k + 1)).map fun j => (i, j)).length * 9 := by
    have h1 := List.sum_le_length_nsmul
      (((List.finRange (k + 1)).flatMap fun i => (List.finRange (k + 1)).map fun j => (i, j)).map
        fun z => (if z.1 < z.2 then
          pairWires (p + 1) z.1.val z.2.val
            (coreColVal par σ hpar α z.1.val) (coreColVal par σ hpar α z.2.val)
         else []).length) 9 (by
        intro a ha
        rcases List.mem_map.mp ha with ⟨z, hz, rfl⟩
        exact hmap_le z hz)
    simpa [smul_eq_mul] using h1
  have hlen_pairs : ((List.finRange (k + 1)).flatMap fun i => (List.finRange (k + 1)).map fun j => (i, j)).length =
      (k + 1) * (k + 1) := allPairs_length (k + 1)
  rw [hlen_pairs] at hsum_le
  have hsq : (k + 1) * (k + 1) ≤ (p + 1) * (p + 1) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

def coreLeafWires {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) (u : Fin (p - k)) (b : Bool) : List ℕ :=
  (List.finRange (k + 1)).flatMap fun i =>
    pairWires (p + 1) i.val (k + 1 + u.val)
      (coreColVal par σ hpar α i.val) (leafColVal hk par σ hpar α u b)

lemma coreLeafWires_length_le {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) (u : Fin (p - k)) (b : Bool) :
    (coreLeafWires hk par σ hpar α u b).length ≤ 9 * (p + 1) := by
  unfold coreLeafWires
  rw [List.length_flatMap]
  have h1 := List.sum_le_length_nsmul
    ((List.finRange (k + 1)).map fun i =>
      (pairWires (p + 1) i.val (k + 1 + u.val)
        (coreColVal par σ hpar α i.val) (leafColVal hk par σ hpar α u b)).length) 9 (by
      intro a ha
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      exact pairWires_length_le _ _ _ _ _)
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at h1
  nlinarith

def edgeWires {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) (idx1 idx2 : Fin (2 * (p - k))) : List ℕ :=
  let u1 := litVar idx1; let b1 := litBit idx1
  let u2 := litVar idx2; let b2 := litBit idx2
  if u1 = u2 then
    if b1 = b2 then []
    else coreLeafWires hk par σ hpar α u1 b1
  else if u1 < u2 then
    pairWires (p + 1) (k + 1 + u1.val) (k + 1 + u2.val)
      (leafColVal hk par σ hpar α u1 b1) (leafColVal hk par σ hpar α u2 (!b2))
  else
    pairWires (p + 1) (k + 1 + u2.val) (k + 1 + u1.val)
      (leafColVal hk par σ hpar α u2 (!b2)) (leafColVal hk par σ hpar α u1 b1)

lemma edgeWires_lt {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) (idx1 idx2 : Fin (2 * (p - k))) :
    ∀ w ∈ edgeWires hk par σ hpar α idx1 idx2, w < 9 * (p + 1) * (p + 1) := by
  intro w hw
  unfold edgeWires at hw
  dsimp only at hw
  split_ifs at hw with h1 h2 h3
  · exact absurd hw List.not_mem_nil
  · unfold coreLeafWires at hw
    rcases List.mem_flatMap.mp hw with ⟨i, _, hpw⟩
    rcases (mem_pairWires_iff ..).mp hpw with ⟨a, b, _, rfl⟩
    exact relIdx_lt (by omega) (by omega) a b
  · rcases (mem_pairWires_iff ..).mp hw with ⟨a, b, _, rfl⟩
    exact relIdx_lt (by omega) (by omega) a b
  · rcases (mem_pairWires_iff ..).mp hw with ⟨a, b, _, rfl⟩
    exact relIdx_lt (by omega) (by omega) a b

lemma edgeWires_length_le {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) (idx1 idx2 : Fin (2 * (p - k))) :
    (edgeWires hk par σ hpar α idx1 idx2).length ≤ 9 * (p + 1) := by
  unfold edgeWires
  dsimp only
  split_ifs
  · simp
  · exact coreLeafWires_length_le hk par σ hpar α _ _
  · exact le_trans (pairWires_length_le ..) (by omega)
  · exact le_trans (pairWires_length_le ..) (by omega)

def pushInitGrid {m N : ℕ} (st : CircState m) (wTrue : ℕ) (hwT : wTrue < m + st.gs.length)
    (wsFn : Fin N → Fin N → List ℕ) (hws : ∀ p q, ∀ w ∈ wsFn p q, w < m) :
    List (Fin N × Fin N) → CircState m × (Fin N → Fin N → ℕ)
  | [] => (st, fun _ _ => wTrue)
  | (p, q) :: rest =>
    let res1 := pushInitGrid st wTrue hwT wsFn hws rest
    let st1 := res1.1
    let M1 := res1.2
    if hwT1 : wTrue < m + st1.gs.length then
      let res2 := pushAndList st1 wTrue hwT1 (wsFn p q) (fun w hw => by
        have := hws p q w hw; omega)
      (res2.1, fun a b => if a = p ∧ b = q then res2.2 else M1 a b)
    else (st1, M1)

lemma pushInitGrid_spec {m N B : ℕ} (st : CircState m) (wTrue : ℕ)
    (hwT : wTrue < m + st.gs.length)
    (wsFn : Fin N → Fin N → List ℕ) (hws : ∀ p q, ∀ w ∈ wsFn p q, w < m)
    (hB : ∀ p q, (wsFn p q).length ≤ B)
    (l : List (Fin N × Fin N)) :
    let res := pushInitGrid st wTrue hwT wsFn hws l
    st.Extends res.1 ∧
    res.1.gs.length ≤ st.gs.length + B * l.length ∧
    (∀ p q, res.2 p q < m + res.1.gs.length) ∧
    (∀ (x : List Bool), x.length = m → st.evalW x wTrue = true →
      ∀ p q, (p, q) ∈ l →
        res.1.evalW x (res.2 p q) = (wsFn p q).all (fun w => x.getD w false)) := by
  induction l with
  | nil =>
    exact ⟨CircState.extends_refl st, by simp [pushInitGrid], fun _ _ => hwT,
      fun _ _ _ _ _ h => absurd h List.not_mem_nil⟩
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    obtain ⟨hext1, hlen1, hM1_lt, heval1⟩ := ih
    set res1 := pushInitGrid st wTrue hwT wsFn hws rest
    have hwT1 : wTrue < m + res1.1.gs.length := by
      have := CircState.extends_length hext1; omega
    set res2 := pushAndList res1.1 wTrue hwT1 (wsFn p q) (fun w hw => by
      have := hws p q w hw; omega)
    obtain ⟨hext2, hlen2, hw2_lt, heval2⟩ := pushAndList_spec res1.1 wTrue hwT1 (wsFn p q) (fun w hw => by
      have := hws p q w hw; omega)
    have hstep_eq : pushInitGrid st wTrue hwT wsFn hws ((p, q) :: rest) =
        (res2.1, fun a b => if a = p ∧ b = q then res2.2 else res1.2 a b) := by
      unfold pushInitGrid
      dsimp only
      split_ifs
      · rfl
      · exact absurd hwT1 ‹_›
    rw [hstep_eq]
    refine ⟨CircState.extends_trans hext1 hext2, ?_, ?_, ?_⟩
    · have hBpq := hB p q
      simp only [List.length_cons]
      have : B * (rest.length + 1) = B * rest.length + B := by ring
      dsimp only [res2, res1] at hlen2 hlen1 ⊢
      omega
    · intro a b
      dsimp only
      split_ifs
      · exact hw2_lt
      · have h1 := CircState.extends_length hext2
        have h2 := hM1_lt a b
        dsimp only [res2, res1] at h1 h2 ⊢
        omega
    · intro x hx hT a b hab
      dsimp only
      by_cases hmatch : a = p ∧ b = q
      · rcases hmatch with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        have hT1 : res1.1.evalW x wTrue = true := by
          rw [CircState.evalW_of_extends hext1 x hx wTrue hwT]; exact hT
        rw [heval2 x hx hT1]
        have hiff : (wsFn a b).all (res1.1.evalW x) = true ↔ (wsFn a b).all (fun w => x.getD w false) = true := by
          simp only [List.all_eq_true]
          constructor <;> intro hall w hw
          · have h1 := hall w hw
            have heq : res1.1.evalW x w = x.getD w false := by
              unfold CircState.evalW
              have h0 := wiresFrom_prefix x [] res1.1.gs w (by rw [hx]; simpa using hws a b w hw)
              simpa [wiresFrom] using h0
            rwa [heq] at h1
          · have h1 := hall w hw
            have heq : res1.1.evalW x w = x.getD w false := by
              unfold CircState.evalW
              have h0 := wiresFrom_prefix x [] res1.1.gs w (by rw [hx]; simpa using hws a b w hw)
              simpa [wiresFrom] using h0
            rwa [heq]
        exact bool_eq_of_iff hiff
      · simp only [hmatch, ite_false]
        have hrest : (a, b) ∈ rest := by
          rcases List.mem_cons.mp hab with heq | hmem
          · exfalso; exact hmatch (Prod.mk.inj heq)
          · exact hmem
        rw [CircState.evalW_of_extends hext2 x hx (res1.2 a b) (hM1_lt a b)]
        exact heval1 x hx hT a b hrest

def pushVarChecks {m r : ℕ} (st : CircState m) (M : Fin (2 * r) → Fin (2 * r) → ℕ)
    (hM : ∀ p q, M p q < m + st.gs.length) :
    List (Fin r) → CircState m × List ℕ
  | [] => (st, [])
  | u :: rest =>
    let res1 := pushVarChecks st M hM rest
    if h1 : M (mkLit u false) (mkLit u true) < m + res1.1.gs.length then
      if h2 : M (mkLit u true) (mkLit u false) < m + res1.1.gs.length then
        let orRes := pushOr2 res1.1 (M (mkLit u false) (mkLit u true))
          (M (mkLit u true) (mkLit u false)) h1 h2
        (orRes.1, orRes.2 :: res1.2)
      else res1
    else res1

lemma pushVarChecks_spec {m r : ℕ} (st : CircState m) (M : Fin (2 * r) → Fin (2 * r) → ℕ)
    (hM : ∀ p q, M p q < m + st.gs.length) (l : List (Fin r)) :
    let res := pushVarChecks st M hM l
    st.Extends res.1 ∧
    res.1.gs.length ≤ st.gs.length + l.length ∧
    res.2.length = l.length ∧
    (∀ w ∈ res.2, w < m + res.1.gs.length) ∧
    (∀ x : List Bool, x.length = m →
      res.2.all (res.1.evalW x) =
      l.all (fun u => st.evalW x (M (mkLit u false) (mkLit u true)) ||
                      st.evalW x (M (mkLit u true) (mkLit u false)))) := by
  induction l with
  | nil =>
    exact ⟨CircState.extends_refl st, by simp [pushVarChecks], rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | cons u rest ih =>
    obtain ⟨hext1, hlen1, hrl1, hlt1, heval1⟩ := ih
    set res1 := pushVarChecks st M hM rest
    have h1 : M (mkLit u false) (mkLit u true) < m + res1.1.gs.length := by
      have := CircState.extends_length hext1; have := hM (mkLit u false) (mkLit u true); omega
    have h2 : M (mkLit u true) (mkLit u false) < m + res1.1.gs.length := by
      have := CircState.extends_length hext1; have := hM (mkLit u true) (mkLit u false); omega
    set orRes := pushOr2 res1.1 (M (mkLit u false) (mkLit u true))
      (M (mkLit u true) (mkLit u false)) h1 h2
    obtain ⟨hext2, hlen2, hor_lt, heval2⟩ := pushOr2_spec res1.1
      (M (mkLit u false) (mkLit u true)) (M (mkLit u true) (mkLit u false)) h1 h2
    have hstep_eq : pushVarChecks st M hM (u :: rest) = (orRes.1, orRes.2 :: res1.2) := by
      unfold pushVarChecks
      dsimp only
      split_ifs with h1'
      · rfl
      · exact absurd h1 h1'
    rw [hstep_eq]
    refine ⟨CircState.extends_trans hext1 hext2, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      dsimp only [orRes, res1] at hlen2 hlen1 ⊢
      omega
    · simp [hrl1]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact hor_lt
      · have h1' := CircState.extends_length hext2
        have h2' := hlt1 w hmem
        dsimp only [orRes, res1] at h1' h2' ⊢
        omega
    · intro x hx
      simp only [List.all_cons]
      rw [heval2 x hx,
        CircState.evalW_of_extends hext1 x hx _ (hM (mkLit u false) (mkLit u true)),
        CircState.evalW_of_extends hext1 x hx _ (hM (mkLit u true) (mkLit u false))]
      have htail : res1.2.all (orRes.1.evalW x) = res1.2.all (res1.1.evalW x) := by
        have hiff : res1.2.all (orRes.1.evalW x) = true ↔ res1.2.all (res1.1.evalW x) = true := by
          simp only [List.all_eq_true]
          constructor <;> intro h w hw
          · rw [← CircState.evalW_of_extends hext2 x hx w (hlt1 w hw)]; exact h w hw
          · rw [CircState.evalW_of_extends hext2 x hx w (hlt1 w hw)]; exact h w hw
        exact bool_eq_of_iff hiff
      rw [htail, heval1 x hx]

def pushBranch {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool)
    (st : CircState (9 * (p + 1) * (p + 1))) (wTrue : ℕ)
    (hwT : wTrue < 9 * (p + 1) * (p + 1) + st.gs.length) :
    CircState (9 * (p + 1) * (p + 1)) × ℕ :=
  let m := 9 * (p + 1) * (p + 1)
  let r := p - k
  let N := 2 * r
  let ccRes := pushAndList st wTrue hwT (coreCoreWires par σ hpar α) (fun w hw => by
    unfold coreCoreWires at hw
    rcases List.mem_flatMap.mp hw with ⟨ij, _, hij⟩
    split_ifs at hij
    · rcases (mem_pairWires_iff ..).mp hij with ⟨a, b, _, rfl⟩
      have := relIdx_lt (n := p + 1) (i := ij.1.val) (j := ij.2.val) (by omega) (by omega) a b
      omega
    · exact absurd hij List.not_mem_nil)
  if hwT1 : wTrue < m + ccRes.1.gs.length then
    let initRes := pushInitGrid ccRes.1 wTrue hwT1
      (edgeWires hk par σ hpar α) (edgeWires_lt hk par σ hpar α) (allPairs N)
    if hM0 : ∀ a b, initRes.2 a b < m + initRes.1.gs.length then
      let fwRes := pushFW initRes.1 initRes.2 hM0 N le_rfl
      if hMN : ∀ a b, fwRes.2 a b < m + fwRes.1.gs.length then
        let vcRes := pushVarChecks fwRes.1 fwRes.2 hMN (List.finRange r)
        if hwT2 : wTrue < m + vcRes.1.gs.length then
          if hvc : ∀ w ∈ vcRes.2, w < m + vcRes.1.gs.length then
            let satRes := pushAndList vcRes.1 wTrue hwT2 vcRes.2 hvc
            if hcc : ccRes.2 < m + satRes.1.gs.length then
              if hsat : satRes.2 < m + satRes.1.gs.length then
                pushAnd2 satRes.1 ccRes.2 satRes.2 hcc hsat
              else (satRes.1, wTrue)
            else (satRes.1, wTrue)
          else (vcRes.1, wTrue)
        else (vcRes.1, wTrue)
      else (fwRes.1, wTrue)
    else (initRes.1, wTrue)
  else (ccRes.1, wTrue)

def goodCore {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (x : Fin (9 * (p + 1) * (p + 1)) → Bool) (α : Fin k → Bool) : Prop :=
  ∃ y : Fin (p - k) → Bool,
    ∀ i j : Fin (p + 1), i < j → ∀ a b : Fin 3,
      combineCol hk par σ hpar α y i a = combineCol hk par σ hpar α y j b →
      (List.ofFn x).getD (relIdx (p + 1) i.val j.val a b) false = true

lemma pushBranch_size_arith (n r N s0 s1 s2 s3 s4 s5 s6 cclen : ℕ)
    (hn : 1 ≤ n) (hr : r ≤ n) (hN : N = 2 * r)
    (hcc : cclen ≤ 9 * n * n)
    (h1 : s1 ≤ s0 + cclen)
    (h2 : s2 ≤ s1 + 9 * n * (N * N))
    (h3 : s3 ≤ s2 + 2 * N * N * N)
    (h4 : s4 ≤ s3 + r)
    (h5 : s5 ≤ s4 + r)
    (h6 : s6 = s5 + 1) :
    s6 ≤ s0 + 100 * n ^ 3 := by
  have hN_le : N ≤ 2 * n := by omega
  have hN2 : N * N ≤ 4 * n * n := by nlinarith
  have hN3 : N * N * N ≤ 8 * n * n * n := by nlinarith
  have ha : 9 * n * (N * N) ≤ 36 * n ^ 3 := by
    have : n * (N * N) ≤ n * (4 * n * n) := Nat.mul_le_mul_left n hN2
    nlinarith
  have hb : 2 * N * N * N ≤ 16 * n ^ 3 := by nlinarith
  have hc : 9 * n * n ≤ 9 * n ^ 3 := by nlinarith
  have hd : 2 * r + 1 ≤ 3 * n ^ 3 := by nlinarith
  omega

lemma branch_2sat_equiv {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool) (x : Fin (9 * (p + 1) * (p + 1)) → Bool)
    (E : Fin (2 * (p - k)) → Fin (2 * (p - k)) → Prop)
    (hE_iff : ∀ a b, E a b ↔
      ∃ w ∈ edgeWires hk par σ hpar α a b, (List.ofFn x).getD w false = false) :
    ((∀ i j : Fin (p + 1), i < j → i.val ≤ k → j.val ≤ k → ∀ a b : Fin 3,
        coreColVal par σ hpar α i.val a = coreColVal par σ hpar α j.val b →
        (List.ofFn x).getD (relIdx (p + 1) i.val j.val a b) false = true) ∧
     (∃ y : Fin (p - k) → Bool,
        ∀ a b : Fin (2 * (p - k)), E a b → evalLit y a = true → evalLit y b = true)) ↔
    goodCore hk par σ hpar x α := by
  set lx := List.ofFn x
  let r := p - k
  constructor
  · rintro ⟨hcc, ⟨y, hy⟩⟩
    refine ⟨y, fun i j hij a b hcol => ?_⟩
    by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
    · simp only [combineCol, hi, hj, dite_true] at hcol
      exact hcc i j hij hi hj a b hcol
    · simp only [combineCol, hi, hj, dite_true, dite_false] at hcol
      let u : Fin r := ⟨j.val - k - 1, by omega⟩
      have hj_eq : j.val = k + 1 + u.val := by dsimp only [u]; omega
      by_contra hne
      have hf : lx.getD (relIdx (p + 1) i.val j.val a b) false = false := Bool.eq_false_iff.mpr hne
      have hE : E (mkLit u (y u)) (mkLit u (!(y u))) := by
        rw [hE_iff]
        refine ⟨relIdx (p + 1) i.val j.val a b, ?_, hf⟩
        unfold edgeWires
        rw [litVar_mkLit, litVar_mkLit, litBit_mkLit, litBit_mkLit]
        have hnb : ¬ y u = !(y u) := by cases y u <;> decide
        simp only [ite_true, hnb, ite_false]
        unfold coreLeafWires
        rw [List.mem_flatMap]
        refine ⟨⟨i.val, by omega⟩, List.mem_finRange _, ?_⟩
        rw [mem_pairWires_iff]
        exact ⟨a, b, hcol, by rw [hj_eq]⟩
      have h1 : evalLit y (mkLit u (y u)) = true := by
        unfold evalLit; rw [litVar_mkLit, litBit_mkLit]; simp
      have h2 := hy _ _ hE h1
      unfold evalLit at h2; rw [litVar_mkLit, litBit_mkLit] at h2
      cases y u <;> simp at h2
    · exfalso; have := hij; omega
    · simp only [combineCol, hi, hj, dite_false] at hcol
      let u1 : Fin r := ⟨i.val - k - 1, by omega⟩
      let u2 : Fin r := ⟨j.val - k - 1, by omega⟩
      have hi_eq : i.val = k + 1 + u1.val := by dsimp only [u1]; omega
      have hj_eq : j.val = k + 1 + u2.val := by dsimp only [u2]; omega
      have hu12 : u1 < u2 := by
        change i.val - k - 1 < j.val - k - 1
        have := hij
        omega
      by_contra hne
      have hf : lx.getD (relIdx (p + 1) i.val j.val a b) false = false := Bool.eq_false_iff.mpr hne
      have hE : E (mkLit u1 (y u1)) (mkLit u2 (!(y u2))) := by
        rw [hE_iff]
        refine ⟨relIdx (p + 1) i.val j.val a b, ?_, hf⟩
        unfold edgeWires
        rw [litVar_mkLit, litVar_mkLit, litBit_mkLit, litBit_mkLit]
        have hne_u : u1 ≠ u2 := ne_of_lt hu12
        simp only [hne_u, ite_false, hu12, ite_true, Bool.not_not]
        rw [mem_pairWires_iff]
        exact ⟨a, b, hcol, by rw [hi_eq, hj_eq]⟩
      have h1 : evalLit y (mkLit u1 (y u1)) = true := by
        unfold evalLit; rw [litVar_mkLit, litBit_mkLit]; simp
      have h2 := hy _ _ hE h1
      unfold evalLit at h2; rw [litVar_mkLit, litBit_mkLit] at h2
      cases y u2 <;> simp at h2
  · rintro ⟨y, hy⟩
    refine ⟨fun i j hij hik hjk a b hcol => ?_, ⟨y, fun idx1 idx2 hE h1 => ?_⟩⟩
    · have hcomb : combineCol hk par σ hpar α y i a = combineCol hk par σ hpar α y j b := by
        simp only [combineCol, hik, hjk, dite_true]; exact hcol
      exact hy i j hij a b hcomb
    · rw [hE_iff] at hE
      rcases hE with ⟨w, hw, hwf⟩
      unfold edgeWires at hw
      dsimp only at hw
      let u1 := litVar idx1; let b1 := litBit idx1
      let u2 := litVar idx2; let b2 := litBit idx2
      have hy1 : y u1 = b1 := by
        unfold evalLit at h1; exact of_decide_eq_true h1
      by_contra h2
      have hy2 : y u2 = !b2 := by
        unfold evalLit at h2
        change ¬ decide (y u2 = b2) = true at h2
        cases hyu : y u2 <;> cases hb2 : b2 <;> simp_all
      split_ifs at hw with hu_eq hb_eq hu_lt
      · exact absurd hw List.not_mem_nil
      · unfold coreLeafWires at hw
        rcases List.mem_flatMap.mp hw with ⟨i, _, hpw⟩
        rcases (mem_pairWires_iff ..).mp hpw with ⟨a, b, hcol, rfl⟩
        let vi : Fin (p + 1) := ⟨i.val, by omega⟩
        let vj : Fin (p + 1) := ⟨k + 1 + u1.val, by omega⟩
        have hvij : vi < vj := by change i.val < k + 1 + u1.val; omega
        have hcomb : combineCol hk par σ hpar α y vi a = combineCol hk par σ hpar α y vj b := by
          have hvi : vi.val ≤ k := by dsimp only [vi]; omega
          have hvj : ¬ vj.val ≤ k := by dsimp only [vj]; omega
          simp only [combineCol, hvi, hvj, dite_true, dite_false]
          have hu_id : (⟨vj.val - k - 1, by omega⟩ : Fin r) = u1 := Fin.ext (by dsimp [vj]; omega)
          rw [hu_id, hy1]
          exact hcol
        have ht := hy vi vj hvij a b hcomb
        rw [hwf] at ht; simp at ht
      · rcases (mem_pairWires_iff ..).mp hw with ⟨a, b, hcol, rfl⟩
        let vi : Fin (p + 1) := ⟨k + 1 + u1.val, by omega⟩
        let vj : Fin (p + 1) := ⟨k + 1 + u2.val, by omega⟩
        have hvij : vi < vj := by change k + 1 + u1.val < k + 1 + u2.val; exact Nat.add_lt_add_left hu_lt _
        have hcomb : combineCol hk par σ hpar α y vi a = combineCol hk par σ hpar α y vj b := by
          have hvi : ¬ vi.val ≤ k := by dsimp only [vi]; omega
          have hvj : ¬ vj.val ≤ k := by dsimp only [vj]; omega
          simp only [combineCol, hvi, hvj, dite_false]
          have hu1_id : (⟨vi.val - k - 1, by omega⟩ : Fin r) = u1 := Fin.ext (by dsimp [vi]; omega)
          have hu2_id : (⟨vj.val - k - 1, by omega⟩ : Fin r) = u2 := Fin.ext (by dsimp [vj]; omega)
          rw [hu1_id, hu2_id, hy1, hy2]
          exact hcol
        have ht := hy vi vj hvij a b hcomb
        rw [hwf] at ht; simp at ht
      · rcases (mem_pairWires_iff ..).mp hw with ⟨a, b, hcol, rfl⟩
        have hu_gt : u2 < u1 := lt_of_le_of_ne (le_of_not_gt hu_lt) (Ne.symm hu_eq)
        let vi : Fin (p + 1) := ⟨k + 1 + u2.val, by omega⟩
        let vj : Fin (p + 1) := ⟨k + 1 + u1.val, by omega⟩
        have hvij : vi < vj := by change k + 1 + u2.val < k + 1 + u1.val; exact Nat.add_lt_add_left hu_gt _
        have hcomb : combineCol hk par σ hpar α y vi a = combineCol hk par σ hpar α y vj b := by
          have hvi : ¬ vi.val ≤ k := by dsimp only [vi]; omega
          have hvj : ¬ vj.val ≤ k := by dsimp only [vj]; omega
          simp only [combineCol, hvi, hvj, dite_false]
          have hu2_id : (⟨vi.val - k - 1, by omega⟩ : Fin r) = u2 := Fin.ext (by dsimp [vi]; omega)
          have hu1_id : (⟨vj.val - k - 1, by omega⟩ : Fin r) = u1 := Fin.ext (by dsimp [vj]; omega)
          rw [hu2_id, hu1_id, hy2, hy1]
          exact hcol
        have ht := hy vi vj hvij a b hcomb
        rw [hwf] at ht; simp at ht

lemma pushBranch_spec {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (α : Fin k → Bool)
    (st : CircState (9 * (p + 1) * (p + 1))) (wTrue : ℕ)
    (hwT : wTrue < 9 * (p + 1) * (p + 1) + st.gs.length) :
    let m := 9 * (p + 1) * (p + 1)
    let n := p + 1
    let res := pushBranch hk par σ hpar α st wTrue hwT
    st.Extends res.1 ∧
    res.1.gs.length ≤ st.gs.length + 100 * n ^ 3 ∧
    res.2 < m + res.1.gs.length ∧
    ∀ x : Fin m → Bool, st.evalW (List.ofFn x) wTrue = true →
      (res.1.evalW (List.ofFn x) res.2 = true ↔ goodCore hk par σ hpar x α) := by
  intro m n
  set r := p - k
  set N := 2 * r
  have hcc_in : ∀ w ∈ coreCoreWires par σ hpar α, w < m + st.gs.length := by
    intro w hw
    unfold coreCoreWires at hw
    rcases List.mem_flatMap.mp hw with ⟨ij, _, hij⟩
    split_ifs at hij
    · rcases (mem_pairWires_iff ..).mp hij with ⟨a, b, _, rfl⟩
      have := relIdx_lt (n := p + 1) (i := ij.1.val) (j := ij.2.val) (by omega) (by omega) a b
      omega
    · exact absurd hij List.not_mem_nil
  set ccRes := pushAndList st wTrue hwT (coreCoreWires par σ hpar α) hcc_in
  obtain ⟨hext_cc, hlen_cc, hcc_lt, heval_cc⟩ := pushAndList_spec st wTrue hwT (coreCoreWires par σ hpar α) hcc_in
  have hwT1 : wTrue < m + ccRes.1.gs.length := by
    have h1 := CircState.extends_length hext_cc
    dsimp only [ccRes] at h1 ⊢
    omega
  set initRes := pushInitGrid ccRes.1 wTrue hwT1
    (edgeWires hk par σ hpar α) (edgeWires_lt hk par σ hpar α) (allPairs N)
  obtain ⟨hext_init, hlen_init, hM0, heval_init⟩ := pushInitGrid_spec (B := 9 * n) ccRes.1 wTrue hwT1
    (edgeWires hk par σ hpar α) (edgeWires_lt hk par σ hpar α) (edgeWires_length_le hk par σ hpar α) (allPairs N)
  set fwRes := pushFW initRes.1 initRes.2 hM0 N le_rfl
  obtain ⟨hext_fw, hlen_fw, hMN, heval_fw⟩ := pushFW_spec initRes.1 initRes.2 hM0 N le_rfl
  set vcRes := pushVarChecks fwRes.1 fwRes.2 hMN (List.finRange r)
  obtain ⟨hext_vc, hlen_vc, hvc_len, hvc_lt, heval_vc⟩ := pushVarChecks_spec fwRes.1 fwRes.2 hMN (List.finRange r)
  have hext_st_vc : st.Extends vcRes.1 :=
    CircState.extends_trans hext_cc (CircState.extends_trans hext_init
      (CircState.extends_trans hext_fw hext_vc))
  have hwT2 : wTrue < m + vcRes.1.gs.length := by
    have h1 := CircState.extends_length hext_st_vc
    dsimp only [vcRes] at h1 ⊢
    omega
  set satRes := pushAndList vcRes.1 wTrue hwT2 vcRes.2 hvc_lt
  obtain ⟨hext_sat, hlen_sat, hsat_lt, heval_sat⟩ := pushAndList_spec vcRes.1 wTrue hwT2 vcRes.2 hvc_lt
  have hext_cc_sat : ccRes.1.Extends satRes.1 :=
    CircState.extends_trans hext_init (CircState.extends_trans hext_fw
      (CircState.extends_trans hext_vc hext_sat))
  have hcc_lt2 : ccRes.2 < m + satRes.1.gs.length := by
    have h1 := CircState.extends_length hext_cc_sat
    dsimp only [satRes, ccRes] at h1 hcc_lt ⊢
    omega
  set finRes := pushAnd2 satRes.1 ccRes.2 satRes.2 hcc_lt2 hsat_lt
  obtain ⟨hext_fin, hlen_fin, hfin_lt, heval_fin⟩ := pushAnd2_spec satRes.1 ccRes.2 satRes.2 hcc_lt2 hsat_lt
  have hbr_eq : pushBranch hk par σ hpar α st wTrue hwT = finRes := by
    unfold pushBranch
    dsimp only
    split_ifs with h1'
    · rfl
    · exact absurd hwT1 h1'
  rw [hbr_eq]
  have hext_all : st.Extends finRes.1 :=
    CircState.extends_trans hext_cc (CircState.extends_trans hext_cc_sat hext_fin)
  refine ⟨hext_all, ?_, hfin_lt, ?_⟩
  · have hcc_len := coreCoreWires_length_le hk par σ hpar α
    rw [allPairs_length] at hlen_init
    simp only [List.length_finRange] at hlen_vc hvc_len
    rw [hvc_len] at hlen_sat
    exact pushBranch_size_arith n r N st.gs.length ccRes.1.gs.length initRes.1.gs.length
      fwRes.1.gs.length vcRes.1.gs.length satRes.1.gs.length finRes.1.gs.length
      (coreCoreWires par σ hpar α).length (by omega) (by omega) rfl hcc_len
      hlen_cc hlen_init hlen_fw hlen_vc hlen_sat hlen_fin
  · intro x hT
    set lx := List.ofFn x
    have hlx : lx.length = m := List.length_ofFn
    rw [heval_fin lx hlx, Bool.and_eq_true,
      CircState.evalW_of_extends hext_cc_sat lx hlx ccRes.2 hcc_lt,
      heval_cc lx hlx hT,
      heval_sat lx hlx (by rw [CircState.evalW_of_extends hext_st_vc lx hlx wTrue hwT]; exact hT),
      heval_vc lx hlx]
    have hcc_iff : (coreCoreWires par σ hpar α).all (st.evalW lx) = true ↔
        ∀ i j : Fin (p + 1), i < j → i.val ≤ k → j.val ≤ k → ∀ a b : Fin 3,
          coreColVal par σ hpar α i.val a = coreColVal par σ hpar α j.val b →
          lx.getD (relIdx (p + 1) i.val j.val a b) false = true := by
      rw [List.all_eq_true]
      have hev_in : ∀ w < m, st.evalW lx w = lx.getD w false := fun w hw => by
        unfold CircState.evalW
        have h0 := wiresFrom_prefix lx [] st.gs w (by rw [hlx]; simpa using hw)
        simpa [wiresFrom] using h0
      constructor
      · intro hall i j hij hik hjk a b hcol
        have hw_mem : relIdx (p + 1) i.val j.val a b ∈ coreCoreWires par σ hpar α := by
          unfold coreCoreWires
          rw [List.mem_flatMap]
          refine ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), ?_, ?_⟩
          · rw [List.mem_flatMap]
            exact ⟨⟨i.val, by omega⟩, List.mem_finRange _, List.mem_map.mpr ⟨⟨j.val, by omega⟩, List.mem_finRange _, rfl⟩⟩
          · have hlt' : (⟨i.val, by omega⟩ : Fin (k + 1)) < ⟨j.val, by omega⟩ := hij
            simp only [hlt', ite_true]
            exact (mem_pairWires_iff ..).mpr ⟨a, b, hcol, rfl⟩
        have h1 := hall _ hw_mem
        rwa [hev_in _ (relIdx_lt i.isLt j.isLt a b)] at h1
      · intro hall w hw
        unfold coreCoreWires at hw
        rcases List.mem_flatMap.mp hw with ⟨⟨i, j⟩, _, hij⟩
        split_ifs at hij with hlt
        · rcases (mem_pairWires_iff ..).mp hij with ⟨a, b, hcol, rfl⟩
          have hi := i.isLt; have hj := j.isLt
          rw [hev_in _ (relIdx_lt (by omega) (by omega) a b)]
          exact hall ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt (by dsimp; omega) (by dsimp; omega) a b hcol
        · exact absurd hij List.not_mem_nil
    let E : Fin N → Fin N → Prop := fun a b =>
      initRes.1.evalW lx (initRes.2 a b) = false
    have hE_iff : ∀ a b : Fin N, E a b ↔
        ∃ w ∈ edgeWires hk par σ hpar α a b, lx.getD w false = false := by
      intro a b
      have hT1 : ccRes.1.evalW lx wTrue = true := by
        rw [CircState.evalW_of_extends hext_cc lx hlx wTrue hwT]; exact hT
      have h1 := heval_init lx hlx hT1 a b (mem_allPairs a b)
      change initRes.1.evalW lx (initRes.2 a b) = false ↔ _
      rw [h1]
      constructor
      · intro h
        by_contra hno
        push Not at hno
        have hall : (edgeWires hk par σ hpar α a b).all (fun w => lx.getD w false) = true := by
          rw [List.all_eq_true]
          intro w hw
          cases hb : lx.getD w false
          · exact absurd hb (hno w hw)
          · rfl
        rw [hall] at h; simp at h
      · rintro ⟨w, hw, hf⟩
        by_contra hne
        have ht : (edgeWires hk par σ hpar α a b).all (fun w => lx.getD w false) = true := by
          cases hval : (edgeWires hk par σ hpar α a b).all (fun w => lx.getD w false)
          · exact absurd hval hne
          · rfl
        have := List.all_eq_true.mp ht w hw
        rw [hf] at this; simp at this
    have hE_skew : ∀ a b : Fin N, E a b → E (negLit b) (negLit a) := by
      intro a b hab
      rw [hE_iff] at hab ⊢
      rcases hab with ⟨w, hw, hwf⟩
      refine ⟨w, ?_, hwf⟩
      unfold edgeWires at hw ⊢
      simp only [negLit, litVar_mkLit, litBit_mkLit, Bool.not_not] at hw ⊢
      by_cases h1 : litVar a = litVar b
      · have h1' : litVar b = litVar a := h1.symm
        simp only [h1, ite_true] at hw
        simp only [h1', ite_true]
        cases ha : litBit a <;> cases hb : litBit b <;> simp_all
      · have h1' : litVar b ≠ litVar a := Ne.symm h1
        simp only [h1, ite_false] at hw
        simp only [h1', ite_false]
        by_cases hlt : litVar a < litVar b
        · have hnot : ¬ litVar b < litVar a := not_lt.mpr (le_of_lt hlt)
          simp only [hlt, ite_true] at hw
          simp only [hnot, ite_false]
          exact hw
        · have hlt' : litVar b < litVar a := lt_of_le_of_ne (le_of_not_gt hlt) h1'
          simp only [hlt, ite_false] at hw
          simp only [hlt', ite_true]
          exact hw
    have hvc_iff : ((List.finRange r).all fun u =>
        fwRes.1.evalW lx (fwRes.2 (mkLit u false) (mkLit u true)) ||
        fwRes.1.evalW lx (fwRes.2 (mkLit u true) (mkLit u false))) = true ↔
        ∃ y : Fin r → Bool, ∀ a b : Fin N, E a b → evalLit y a = true → evalLit y b = true := by
      rw [twoSat_iff E hE_skew, List.all_eq_true]
      constructor
      · intro hall u ⟨hFT, hTF⟩
        have h1 := hall u (List.mem_finRange u)
        rw [Bool.or_eq_true, heval_fw lx hlx, heval_fw lx hlx,
          reachUpTo_N_iff_transGen, reachUpTo_N_iff_transGen] at h1
        rcases h1 with h | h
        · exact h hFT
        · exact h hTF
      · intro hcons u _
        rw [Bool.or_eq_true, heval_fw lx hlx, heval_fw lx hlx,
          reachUpTo_N_iff_transGen, reachUpTo_N_iff_transGen]
        have h1 := hcons u
        tauto
    rw [hcc_iff, hvc_iff]
    exact branch_2sat_equiv hk par σ hpar α x E hE_iff

def allBools : ∀ k : ℕ, List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 =>
    (allBools k).map (fun f => Fin.cons false f) ++
    (allBools k).map (fun f => Fin.cons true f)

lemma allBools_length (k : ℕ) : (allBools k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allBools, List.length_append, List.length_map, ih, pow_succ]
    omega

lemma mem_allBools (k : ℕ) (f : Fin k → Bool) : f ∈ allBools k := by
  induction k with
  | zero =>
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hf]; simp [allBools]
  | succ k ih =>
    have hf : f = Fin.cons (f 0) (fun i => f i.succ) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hf]
    cases f 0
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih _, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih _, rfl⟩)

def pushAllBranches {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (st : CircState (9 * (p + 1) * (p + 1))) (wTrue : ℕ)
    (hwT : wTrue < 9 * (p + 1) * (p + 1) + st.gs.length) :
    List (Fin k → Bool) → CircState (9 * (p + 1) * (p + 1)) × List ℕ
  | [] => (st, [])
  | α :: rest =>
    let res1 := pushAllBranches hk par σ hpar st wTrue hwT rest
    if hwT1 : wTrue < 9 * (p + 1) * (p + 1) + res1.1.gs.length then
      let brRes := pushBranch hk par σ hpar α res1.1 wTrue hwT1
      (brRes.1, brRes.2 :: res1.2)
    else res1

lemma pushAllBranches_spec {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (st : CircState (9 * (p + 1) * (p + 1))) (wTrue : ℕ)
    (hwT : wTrue < 9 * (p + 1) * (p + 1) + st.gs.length)
    (l : List (Fin k → Bool)) :
    let m := 9 * (p + 1) * (p + 1)
    let n := p + 1
    let res := pushAllBranches hk par σ hpar st wTrue hwT l
    st.Extends res.1 ∧
    res.1.gs.length ≤ st.gs.length + 100 * n ^ 3 * l.length ∧
    res.2.length = l.length ∧
    (∀ w ∈ res.2, w < m + res.1.gs.length) ∧
    ∀ x : Fin m → Bool, st.evalW (List.ofFn x) wTrue = true →
      (res.2.any (res.1.evalW (List.ofFn x)) = true ↔ ∃ α ∈ l, goodCore hk par σ hpar x α) := by
  induction l with
  | nil =>
    exact ⟨CircState.extends_refl st, by simp [pushAllBranches], rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ => by simp [pushAllBranches]⟩
  | cons α rest ih =>
    obtain ⟨hext1, hlen1, hrl1, hlt1, heval1⟩ := ih
    set res1 := pushAllBranches hk par σ hpar st wTrue hwT rest
    have hwT1 : wTrue < 9 * (p + 1) * (p + 1) + res1.1.gs.length := by
      have := CircState.extends_length hext1; omega
    set brRes := pushBranch hk par σ hpar α res1.1 wTrue hwT1
    obtain ⟨hext2, hlen2, hbr_lt, heval2⟩ := pushBranch_spec hk par σ hpar α res1.1 wTrue hwT1
    have hstep_eq : pushAllBranches hk par σ hpar st wTrue hwT (α :: rest) =
        (brRes.1, brRes.2 :: res1.2) := by
      unfold pushAllBranches
      dsimp only
      split_ifs
      · rfl
      · exact absurd hwT1 ‹_›
    rw [hstep_eq]
    refine ⟨CircState.extends_trans hext1 hext2, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      have : 100 * (p + 1) ^ 3 * (rest.length + 1) = 100 * (p + 1) ^ 3 * rest.length + 100 * (p + 1) ^ 3 := by ring
      dsimp only [brRes, res1] at hlen2 hlen1 ⊢
      omega
    · simp [hrl1]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact hbr_lt
      · have h1 := CircState.extends_length hext2
        have h2 := hlt1 w hmem
        dsimp only [brRes, res1] at h1 h2 ⊢
        omega
    · intro x hT
      have hlx : (List.ofFn x).length = 9 * (p + 1) * (p + 1) := List.length_ofFn
      have hT1 : res1.1.evalW (List.ofFn x) wTrue = true := by
        rw [CircState.evalW_of_extends hext1 _ hlx wTrue hwT]; exact hT
      simp only [List.any_cons, Bool.or_eq_true]
      have htail : res1.2.any (brRes.1.evalW (List.ofFn x)) = res1.2.any (res1.1.evalW (List.ofFn x)) := by
        have hiff : res1.2.any (brRes.1.evalW (List.ofFn x)) = true ↔ res1.2.any (res1.1.evalW (List.ofFn x)) = true := by
          simp only [List.any_eq_true]
          constructor <;> rintro ⟨w, hw, hwt⟩
          · exact ⟨w, hw, by rwa [← CircState.evalW_of_extends hext2 _ hlx w (hlt1 w hw)]⟩
          · exact ⟨w, hw, by rwa [CircState.evalW_of_extends hext2 _ hlx w (hlt1 w hw)]⟩
        exact bool_eq_of_iff hiff
      rw [htail, heval2 x hT1, heval1 x hT]
      constructor
      · rintro (hα | ⟨β, hβ, hgβ⟩)
        · exact ⟨α, List.mem_cons_self .., hα⟩
        · exact ⟨β, List.mem_cons_of_mem _ hβ, hgβ⟩
      · rintro ⟨β, hβ, hgβ⟩
        rcases List.mem_cons.mp hβ with rfl | hmem
        · exact Or.inl hgβ
        · exact Or.inr ⟨β, hmem, hgβ⟩

lemma good_iff_exists_goodCore {p k : ℕ} (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i : Fin p, par i < i.succ ∧ (par i).val ≤ k)
    (x : Fin (9 * (p + 1) * (p + 1)) → Bool) :
    (∃ c : Fin (p + 1) → Fin 3 → Fin 3,
      (∀ i, Function.Injective (c i)) ∧
      (∀ i a, c (par i) a ≠ c i.succ (σ i a)) ∧
      ∀ i j, i < j → ∀ a b, c i a = c j b →
        (List.ofFn x).getD (relIdx (p + 1) i.val j.val a b) false = true) ↔
    ∃ α : Fin k → Bool, goodCore hk par σ hpar x α := by
  constructor
  · rintro ⟨c, hc_inj, hc_par, hc_rel⟩
    let τ0 : Equiv.Perm (Fin 3) := Equiv.ofBijective (c 0) (Finite.injective_iff_bijective.mp (hc_inj 0))
    let c' : Fin (p + 1) → Fin 3 → Fin 3 := fun i a => τ0⁻¹ (c i a)
    have hc'0 : c' 0 = id := funext fun a => τ0.symm_apply_apply a
    have hc'_inj : ∀ i, Function.Injective (c' i) := fun i a b h => hc_inj i (τ0⁻¹.injective h)
    have hc'_par : ∀ i a, c' (par i) a ≠ c' i.succ (σ i a) := fun i a h =>
      hc_par i a (τ0⁻¹.injective h)
    have hc'_rel : ∀ i j, i < j → ∀ a b, c' i a = c' j b →
        (List.ofFn x).getD (relIdx (p + 1) i.val j.val a b) false = true := fun i j hij a b h =>
      hc_rel i j hij a b (τ0⁻¹.injective h)
    have hbit : ∀ i : Fin p, ∃ b : Bool, c' i.succ = shiftCol (c' (par i)) (σ i) b :=
      fun i => exists_shiftCol (c' (par i)) (c' i.succ) (hc'_inj (par i)) (hc'_inj i.succ) (σ i) (hc'_par i)
    choose bit hbit using hbit
    let α : Fin k → Bool := fun j => bit ⟨j.val, by omega⟩
    let y : Fin (p - k) → Bool := fun u => bit ⟨k + u.val, by omega⟩
    have hcore_eq : ∀ m (hm : m ≤ k), c' ⟨m, by omega⟩ = coreColVal par σ hpar α m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hmk
        cases m with
        | zero => unfold coreColVal; exact hc'0
        | succ m =>
          have hmk' : m < k := by omega
          have hmp : m < p := by omega
          unfold coreColVal
          simp only [hmk', hmp, dite_true]
          have hb := hbit ⟨m, hmp⟩
          have hsucc : (⟨m, hmp⟩ : Fin p).succ = ⟨m + 1, by omega⟩ := rfl
          rw [← hsucc, hb]
          have hpi_lt : (par ⟨m, hmp⟩).val < m + 1 := (hpar ⟨m, hmp⟩).1
          have hpi_le : (par ⟨m, hmp⟩).val ≤ k := (hpar ⟨m, hmp⟩).2
          have hpi_eq := ih (par ⟨m, hmp⟩).val hpi_lt hpi_le
          have hfin : (⟨(par ⟨m, hmp⟩).val, by omega⟩ : Fin (p + 1)) = par ⟨m, hmp⟩ := Fin.ext rfl
          rw [hfin] at hpi_eq
          rw [hpi_eq]
    have hcomb_eq : ∀ v : Fin (p + 1), c' v = combineCol hk par σ hpar α y v := by
      intro v
      unfold combineCol
      by_cases hv : v.val ≤ k
      · simp only [hv, dite_true]
        have h1 := hcore_eq v.val hv
        have hfin : (⟨v.val, by omega⟩ : Fin (p + 1)) = v := Fin.ext rfl
        rwa [hfin] at h1
      · simp only [hv, dite_false]
        set u : Fin (p - k) := ⟨v.val - k - 1, by omega⟩
        let i : Fin p := ⟨k + u.val, by omega⟩
        have hv_eq : i.succ = v := Fin.ext (by dsimp [i, u]; omega)
        rw [← hv_eq, hbit i]
        unfold leafColVal
        have hpi_le : (par i).val ≤ k := (hpar i).2
        have h1 := hcore_eq (par i).val hpi_le
        have hfin : (⟨(par i).val, by omega⟩ : Fin (p + 1)) = par i := Fin.ext rfl
        rw [hfin] at h1
        rw [h1]
    refine ⟨α, y, fun i j hij a b hcol => hc'_rel i j hij a b ?_⟩
    rw [hcomb_eq i, hcomb_eq j]
    exact hcol
  · rintro ⟨α, y, hy⟩
    refine ⟨combineCol hk par σ hpar α y, ?_, ?_, hy⟩
    · intro v
      unfold combineCol
      split_ifs with hv
      · exact coreColVal_inj hk par σ hpar α v.val hv
      · exact leafColVal_inj hk par σ hpar α _ _
    · intro i a
      have hpar_le : (par i).val ≤ k := (hpar i).2
      have h1 : combineCol hk par σ hpar α y (par i) = coreColVal par σ hpar α (par i).val := by
        unfold combineCol; simp [hpar_le]
      rw [h1]
      by_cases hi : i.val + 1 ≤ k
      · have h2 : combineCol hk par σ hpar α y i.succ =
            shiftCol (coreColVal par σ hpar α (par i).val) (σ i) (α ⟨i.val, by omega⟩) := by
          unfold combineCol
          have his : i.succ.val ≤ k := hi
          simp only [his, dite_true]
          change coreColVal par σ hpar α (i.val + 1) = _
          conv_lhs => unfold coreColVal
          have hik : i.val < k := by omega
          have hip : i.val < p := i.isLt
          simp only [hik, hip, dite_true]
        rw [h2]
        exact shiftCol_ne _ (coreColVal_inj hk par σ hpar α _ hpar_le) _ _ a
      · have h2 : combineCol hk par σ hpar α y i.succ =
            shiftCol (coreColVal par σ hpar α (par i).val) (σ i) (y ⟨i.val - k, by omega⟩) := by
          unfold combineCol
          have his : ¬ i.succ.val ≤ k := hi
          simp only [his, dite_false]
          unfold leafColVal
          have hi_eq : (⟨k + (i.succ.val - k - 1), by omega⟩ : Fin p) = i :=
            Fin.ext (by dsimp [Fin.succ]; omega)
          have hu_eq : (⟨i.succ.val - k - 1, by omega⟩ : Fin (p - k)) = ⟨i.val - k, by omega⟩ :=
            Fin.ext (by dsimp [Fin.succ]; omega)
          rw [hi_eq, hu_eq]
        rw [h2]
        exact shiftCol_ne _ (coreColVal_inj hk par σ hpar α _ hpar_le) _ _ a

lemma main_aux (p k : ℕ) (hk : k ≤ p)
    (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ ∧ (par i).val ≤ k) :
    let n := p + 1
    let m := 9 * n * n
    let good := fun (x : Fin m → Bool) (c : Fin (p + 1) → Fin 3 → Fin 3) =>
      (∀ i, Function.Injective (c i)) ∧
      (∀ i a, c (par i) a ≠ c i.succ (σ i a)) ∧
      ∀ i j, i < j → ∀ a b, c i a = c j b →
        (List.ofFn x).getD (9 * (i.val * n + j.val) + 3 * a.val + b.val) false = true
    ∃ C : Circuit,
      Monotone2 C ∧
      (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m + i.val) ∧
      C.size ≤ 256 * n ^ 3 * 2 ^ k ∧
      ∀ x : Fin m → Bool, C.eval (List.ofFn x) = true ↔ ∃ c, good x c := by
  intro n m good
  set st0 := CircState.empty m
  set resT := pushConstTrue st0
  obtain ⟨hextT, hlenT, hwT, hevalT⟩ := pushConstTrue_spec st0
  set resF := pushConstFalse resT.1
  obtain ⟨hextF, hlenF, hwF, hevalF⟩ := pushConstFalse_spec resT.1
  have hwT_F : resT.2 < m + resF.1.gs.length := by
    have h1 := CircState.extends_length hextF
    dsimp only [resF, resT] at h1 hwT ⊢
    omega
  set brs := pushAllBranches hk par σ hpar resF.1 resT.2 hwT_F (allBools k)
  obtain ⟨hextB, hlenB, hrlB, hltB, hevalB⟩ :=
    pushAllBranches_spec hk par σ hpar resF.1 resT.2 hwT_F (allBools k)
  have hwF_B : resF.2 < m + brs.1.gs.length := by
    have h1 := CircState.extends_length hextB
    dsimp only [brs, resF] at h1 hwF ⊢
    omega
  set final := pushOrList brs.1 resF.2 hwF_B brs.2 hltB
  obtain ⟨hextO, hlenO, hwO, hevalO⟩ := pushOrList_spec brs.1 resF.2 hwF_B brs.2 hltB
  let C : Circuit := ⟨final.1.gs, final.2⟩
  refine ⟨C, final.1.hmono, final.1.hwf, ?_, ?_⟩
  · change final.1.gs.length ≤ 256 * n ^ 3 * 2 ^ k
    rw [allBools_length] at hlenB hrlB
    have hlen0 : st0.gs.length = 0 := rfl
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hn1 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    have hsum : 2 + 100 * n ^ 3 * 2 ^ k + 2 ^ k ≤ 256 * n ^ 3 * 2 ^ k := by nlinarith
    have hstep1 : resT.1.gs.length = 1 := by
      dsimp only [resT, st0] at hlenT hlen0 ⊢; omega
    have hstep2 : resF.1.gs.length = 2 := by
      dsimp only [resF] at hlenF ⊢; omega
    have hstep3 : brs.1.gs.length ≤ 2 + 100 * n ^ 3 * 2 ^ k := by
      change brs.1.gs.length ≤ 2 + 100 * (p + 1) ^ 3 * 2 ^ k
      dsimp only [brs] at hlenB ⊢
      omega
    have hstep4 : final.1.gs.length ≤ brs.1.gs.length + 2 ^ k := by
      dsimp only [final, brs] at hlenO hrlB ⊢
      omega
    omega
  · intro x
    have hlx : (List.ofFn x).length = m := List.length_ofFn
    have hT_F : resF.1.evalW (List.ofFn x) resT.2 = true := by
      rw [CircState.evalW_of_extends hextF _ hlx resT.2 hwT]
      exact hevalT _ hlx
    have hF_B : brs.1.evalW (List.ofFn x) resF.2 = false := by
      rw [CircState.evalW_of_extends hextB _ hlx resF.2 hwF]
      exact hevalF _ hlx
    have hgood_eq : (∃ c, good x c) ↔ ∃ α : Fin k → Bool, goodCore hk par σ hpar x α :=
      good_iff_exists_goodCore hk par σ hpar x
    change final.1.evalW (List.ofFn x) final.2 = true ↔ ∃ c, good x c
    rw [hevalO _ hlx hF_B, hevalB x hT_F, hgood_eq]
    constructor
    · rintro ⟨α, _, hα⟩; exact ⟨α, hα⟩
    · rintro ⟨α, hα⟩; exact ⟨α, mem_allBools k α, hα⟩

end PEqualNP.Outside.L_meta_61223_aux

theorem PEqualNP.Outside.L_meta_61223 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p k : Nat), k ≤ p →
  ∀ (par : Fin p → Fin (p+1)) (σ : Fin p → Equiv.Perm (Fin 3)),
  (∀ i, par i < i.succ ∧ (par i).val ≤ k) →
  let n := p+1
  let m := 9*n*n
  let good := fun (x : Fin m → Bool) (c : Fin (p+1) → Fin 3 → Fin 3) =>
    (∀ i, Function.Injective (c i)) ∧
    (∀ i a, c (par i) a ≠ c i.succ (σ i a)) ∧
    ∀ i j, i < j → ∀ a b, c i a = c j b →
      (List.ofFn x).getD (9*(i.val*n+j.val)+3*a.val+b.val) false = true
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m+i.val) ∧
    C.size ≤ 256*n^3*2^k ∧
    ∀ x : Fin m → Bool, C.eval (List.ofFn x) = true ↔ ∃ c, good x c := by
  let _inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro p k hk par σ hpar
  exact PEqualNP.Outside.L_meta_61223_aux.main_aux p k hk par σ hpar
