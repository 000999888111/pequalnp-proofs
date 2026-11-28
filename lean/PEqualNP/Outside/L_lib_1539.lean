import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1539_aux
open PEqualNP.CircuitLowerBounds

theorem fold_snoc {α β : Type} (F : List α → β → α) (xs : List α) (gs : List β) (g : β) :
    (gs ++ [g]).foldl (fun ts g => ts ++ [F ts g]) xs =
      gs.foldl (fun ts g => ts ++ [F ts g]) xs ++
        [F (gs.foldl (fun ts g => ts ++ [F ts g]) xs) g] := by
  simp [List.foldl_append]

theorem fold_length {α β : Type} (F : List α → β → α) (xs : List α) (gs : List β) :
    (gs.foldl (fun ts g => ts ++ [F ts g]) xs).length = xs.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih => rw [fold_snoc]; simp [ih]; omega

def wires (gs : List Gate) (x : List Bool) : List Bool := (Circuit.mk gs 0).wires x

theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wires (gs ++ [g]) x = wires gs x ++ [g.op.eval (g.inputs.map fun i => (wires gs x).getD i false)] := by
  simp [wires, Circuit.wires, List.foldl_append]

theorem wires_length (gs : List Gate) (x : List Bool) : (wires gs x).length = x.length + gs.length := by
  unfold wires Circuit.wires
  exact fold_length (fun w (g : Gate) => g.op.eval (g.inputs.map fun i => w.getD i false)) x gs

theorem wires_prefix (gs gs' : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (wires (gs ++ gs') x).getD j false = (wires gs x).getD j false := by
  induction gs' using List.reverseRecOn with
  | nil => simp
  | append_singleton gs' g ih =>
    rw [← List.append_assoc, wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length]; simp; omega), ih]

theorem wires_input (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (wires gs x).getD j false = x.getD j false := by
  have := wires_prefix [] gs x j (by simpa using hj)
  simpa [wires, Circuit.wires] using this

theorem snoc_val (A : List Gate) (g : Gate) (x : List Bool) :
    (wires (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (wires A x).getD i false) := by
  rw [wires_snoc, List.getD_append_right _ _ _ _ (by rw [wires_length])]
  have e : x.length + A.length - (wires A x).length = 0 := by rw [wires_length]; omega
  rw [e, List.getD_cons_zero]

def Good (n : ℕ) (es : List Gate) : Prop :=
  (∀ g ∈ es, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
  ∀ j < es.length, ∀ i ∈ (es.getD j ⟨GateOp.or, []⟩).inputs, i < n + j

theorem good_nil (n : ℕ) : Good n [] := by
  refine ⟨by simp, by simp⟩

theorem good_snoc (n : ℕ) (es : List Gate) (g : Gate) (h : Good n es)
    (h1 : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (h2 : ∀ i ∈ g.inputs, i < n + es.length) : Good n (es ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h.1 g' hg
    · rw [List.mem_singleton.1 hg]; exact h1
  · intro j hj i hi
    rcases Nat.lt_or_ge j es.length with hlt | hge
    · rw [List.getD_append _ _ _ _ hlt] at hi
      exact h.2 j hlt i hi
    · have hj' : j = es.length := by rw [List.length_append] at hj; simp at hj; omega
      subst hj'
      rw [List.getD_append_right _ _ _ _ (le_refl _)] at hi
      simp at hi
      exact h2 i hi

inductive Fm where
  | w (j : ℕ) : Fm
  | and (a b : Fm) : Fm
  | or (a b : Fm) : Fm

def Fm.ev (ws : List Bool) : Fm → Bool
  | Fm.w j => ws.getD j false
  | Fm.and a b => a.ev ws && b.ev ws
  | Fm.or a b => a.ev ws || b.ev ws

def Fm.sz : Fm → ℕ
  | Fm.w _ => 0
  | Fm.and a b => a.sz + b.sz + 1
  | Fm.or a b => a.sz + b.sz + 1

def Fm.bd (N : ℕ) : Fm → Prop
  | Fm.w j => j < N
  | Fm.and a b => a.bd N ∧ b.bd N
  | Fm.or a b => a.bd N ∧ b.bd N

theorem Fm.bd_mono {N M : ℕ} (h : N ≤ M) : ∀ f : Fm, f.bd N → f.bd M
  | Fm.w j, hf => lt_of_lt_of_le hf h
  | Fm.and a b, hf => ⟨Fm.bd_mono h a hf.1, Fm.bd_mono h b hf.2⟩
  | Fm.or a b, hf => ⟨Fm.bd_mono h a hf.1, Fm.bd_mono h b hf.2⟩

theorem Fm.ev_prefix (gs gs' : List Gate) (x : List Bool) :
    ∀ f : Fm, f.bd (x.length + gs.length) → f.ev (wires (gs ++ gs') x) = f.ev (wires gs x)
  | Fm.w j, hf => wires_prefix gs gs' x j hf
  | Fm.and a b, hf => by
      simp only [Fm.ev]; rw [Fm.ev_prefix gs gs' x a hf.1, Fm.ev_prefix gs gs' x b hf.2]
  | Fm.or a b, hf => by
      simp only [Fm.ev]; rw [Fm.ev_prefix gs gs' x a hf.1, Fm.ev_prefix gs gs' x b hf.2]

theorem compile (n : ℕ) (f : Fm) : ∀ (gs : List Gate), Good n gs → f.bd (n + gs.length) →
    ∃ (new : List Gate) (j : ℕ), Good n (gs ++ new) ∧ new.length = f.sz ∧
      j < n + (gs ++ new).length ∧
      ∀ x : List Bool, x.length = n → (wires (gs ++ new) x).getD j false = f.ev (wires gs x) := by
  induction f with
  | w j =>
    intro gs hG hb
    exact ⟨[], j, by simpa using hG, rfl, by simpa [Fm.bd] using hb, fun x _ => by simp [Fm.ev]⟩
  | and a b iha ihb =>
    intro gs hG hb
    obtain ⟨n1, j1, hG1, hl1, hj1, hv1⟩ := iha gs hG hb.1
    obtain ⟨n2, j2, hG2, hl2, hj2, hv2⟩ := ihb (gs ++ n1) hG1
      (Fm.bd_mono (by simp) b hb.2)
    refine ⟨n1 ++ n2 ++ [⟨GateOp.and, [j1, j2]⟩], n + (gs ++ n1 ++ n2).length, ?_, ?_, ?_, ?_⟩
    · have : gs ++ (n1 ++ n2 ++ [⟨GateOp.and, [j1, j2]⟩]) = (gs ++ n1 ++ n2) ++ [⟨GateOp.and, [j1, j2]⟩] := by
        simp
      rw [this]
      refine good_snoc n _ _ hG2 ⟨Or.inl rfl, by simp⟩ ?_
      intro i hi
      simp at hi
      rcases hi with rfl | rfl
      · simp at hj1 ⊢; omega
      · simpa using hj2
    · simp [Fm.sz, hl1, hl2]; try omega
    · simp
    · intro x hx
      have e : gs ++ (n1 ++ n2 ++ [⟨GateOp.and, [j1, j2]⟩]) = (gs ++ n1 ++ n2) ++ [⟨GateOp.and, [j1, j2]⟩] := by
        simp
      rw [e]
      have := snoc_val (gs ++ n1 ++ n2) ⟨GateOp.and, [j1, j2]⟩ x
      rw [hx] at this
      rw [this]
      have h2 := hv2 x hx
      have h1 := hv1 x hx
      have h1' : (wires (gs ++ n1 ++ n2) x).getD j1 false = (wires (gs ++ n1) x).getD j1 false :=
        wires_prefix (gs ++ n1) n2 x j1 (by rw [hx]; exact hj1)
      have hb2 : b.ev (wires (gs ++ n1) x) = b.ev (wires gs x) :=
        Fm.ev_prefix gs n1 x b (by rw [hx]; exact hb.2)
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        List.any_cons, List.any_nil, id, Bool.and_true, Bool.or_false, Fm.ev]
      rw [h1', h1, h2, hb2]
  | or a b iha ihb =>
    intro gs hG hb
    obtain ⟨n1, j1, hG1, hl1, hj1, hv1⟩ := iha gs hG hb.1
    obtain ⟨n2, j2, hG2, hl2, hj2, hv2⟩ := ihb (gs ++ n1) hG1
      (Fm.bd_mono (by simp) b hb.2)
    refine ⟨n1 ++ n2 ++ [⟨GateOp.or, [j1, j2]⟩], n + (gs ++ n1 ++ n2).length, ?_, ?_, ?_, ?_⟩
    · have : gs ++ (n1 ++ n2 ++ [⟨GateOp.or, [j1, j2]⟩]) = (gs ++ n1 ++ n2) ++ [⟨GateOp.or, [j1, j2]⟩] := by
        simp
      rw [this]
      refine good_snoc n _ _ hG2 ⟨Or.inr rfl, by simp⟩ ?_
      intro i hi
      simp at hi
      rcases hi with rfl | rfl
      · simp at hj1 ⊢; omega
      · simpa using hj2
    · simp [Fm.sz, hl1, hl2]; try omega
    · simp
    · intro x hx
      have e : gs ++ (n1 ++ n2 ++ [⟨GateOp.or, [j1, j2]⟩]) = (gs ++ n1 ++ n2) ++ [⟨GateOp.or, [j1, j2]⟩] := by
        simp
      rw [e]
      have := snoc_val (gs ++ n1 ++ n2) ⟨GateOp.or, [j1, j2]⟩ x
      rw [hx] at this
      rw [this]
      have h2 := hv2 x hx
      have h1 := hv1 x hx
      have h1' : (wires (gs ++ n1 ++ n2) x).getD j1 false = (wires (gs ++ n1) x).getD j1 false :=
        wires_prefix (gs ++ n1) n2 x j1 (by rw [hx]; exact hj1)
      have hb2 : b.ev (wires (gs ++ n1) x) = b.ev (wires gs x) :=
        Fm.ev_prefix gs n1 x b (by rw [hx]; exact hb.2)
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        List.any_cons, List.any_nil, id, Bool.and_true, Bool.or_false, Fm.ev]
      rw [h1', h1, h2, hb2]

open Classical in
theorem tableL {ι : Type} (n : ℕ) (gs : List Gate) (hG : Good n gs) (f : ι → Fm) (l : List ι)
    (hb : ∀ i ∈ l, (f i).bd (n + gs.length)) :
    ∃ (new : List Gate) (idx : ι → ℕ), Good n (gs ++ new) ∧
      new.length = (l.map fun i => (f i).sz).sum ∧
      ∀ i ∈ l, idx i < n + (gs ++ new).length ∧
        ∀ x : List Bool, x.length = n →
          (wires (gs ++ new) x).getD (idx i) false = (f i).ev (wires gs x) := by
  induction l with
  | nil => exact ⟨[], fun _ => 0, by simpa using hG, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨n1, idx1, hG1, hl1, h1⟩ := ih (fun i' hi' => hb i' (List.mem_cons_of_mem _ hi'))
    obtain ⟨n2, j, hG2, hl2, hj, hv⟩ := compile n (f i) (gs ++ n1) hG1
      (Fm.bd_mono (by simp) _ (hb i List.mem_cons_self))
    refine ⟨n1 ++ n2, Function.update idx1 i j, by simpa using hG2, by simp [hl1, hl2]; omega, ?_⟩
    intro i' hi'
    by_cases hii : i' = i
    · subst hii
      rw [Function.update_self]
      refine ⟨by simpa using hj, fun x hx => ?_⟩
      rw [← List.append_assoc, hv x hx]
      exact Fm.ev_prefix gs n1 x _ (by rw [hx]; exact hb i' List.mem_cons_self)
    · rw [Function.update_of_ne hii]
      have hm : i' ∈ l := by
        rcases List.mem_cons.1 hi' with h | h
        · exact absurd h hii
        · exact h
      obtain ⟨hlt, hval⟩ := h1 i' hm
      refine ⟨by simp at hlt ⊢; omega, fun x hx => ?_⟩
      rw [← List.append_assoc, wires_prefix (gs ++ n1) n2 x _ (by rw [hx]; exact hlt)]
      exact hval x hx

theorem table {ι : Type} [Fintype ι] (n : ℕ) (gs : List Gate) (hG : Good n gs) (f : ι → Fm)
    (hb : ∀ i, (f i).bd (n + gs.length)) :
    ∃ (new : List Gate) (idx : ι → ℕ), Good n (gs ++ new) ∧
      new.length = ∑ i, (f i).sz ∧
      ∀ i, idx i < n + (gs ++ new).length ∧
        ∀ x : List Bool, x.length = n →
          (wires (gs ++ new) x).getD (idx i) false = (f i).ev (wires gs x) := by
  obtain ⟨new, idx, h1, h2, h3⟩ := tableL n gs hG f Finset.univ.toList (fun i _ => hb i)
  refine ⟨new, idx, h1, ?_, fun i => h3 i (by simp)⟩
  rw [h2, Finset.sum_map_toList]

def Fm.ors (z : ℕ) (l : List Fm) : Fm := l.foldr Fm.or (Fm.w z)

theorem Fm.ors_ev (z : ℕ) (ws : List Bool) (hz : ws.getD z false = false) (l : List Fm) :
    (Fm.ors z l).ev ws = true ↔ ∃ f ∈ l, f.ev ws = true := by
  induction l with
  | nil => show ws.getD z false = true ↔ _; rw [hz]; simp
  | cons a l ih =>
    have : Fm.ors z (a :: l) = Fm.or a (Fm.ors z l) := rfl
    rw [this]; simp only [Fm.ev, Bool.or_eq_true, ih]; simp

theorem Fm.ors_sz (z : ℕ) (l : List Fm) : (Fm.ors z l).sz = (l.map Fm.sz).sum + l.length := by
  induction l with
  | nil => simp [Fm.ors, Fm.sz]
  | cons a l ih =>
    have : Fm.ors z (a :: l) = Fm.or a (Fm.ors z l) := rfl
    rw [this]; simp [Fm.sz, ih]; omega

theorem Fm.ors_bd (z N : ℕ) (hz : z < N) (l : List Fm) (h : ∀ f ∈ l, f.bd N) : (Fm.ors z l).bd N := by
  induction l with
  | nil => exact hz
  | cons a l ih =>
    exact ⟨h a List.mem_cons_self, ih (fun f hf => h f (List.mem_cons_of_mem _ hf))⟩

def Fm.ands (o : ℕ) (l : List Fm) : Fm := l.foldr Fm.and (Fm.w o)

theorem Fm.ands_ev (o : ℕ) (ws : List Bool) (ho : ws.getD o false = true) (l : List Fm) :
    (Fm.ands o l).ev ws = true ↔ ∀ f ∈ l, f.ev ws = true := by
  induction l with
  | nil => show ws.getD o false = true ↔ _; rw [ho]; simp
  | cons a l ih =>
    have : Fm.ands o (a :: l) = Fm.and a (Fm.ands o l) := rfl
    rw [this]; simp only [Fm.ev, Bool.and_eq_true, ih]; simp

theorem Fm.ands_sz (o : ℕ) (l : List Fm) : (Fm.ands o l).sz = (l.map Fm.sz).sum + l.length := by
  induction l with
  | nil => simp [Fm.ands, Fm.sz]
  | cons a l ih =>
    have : Fm.ands o (a :: l) = Fm.and a (Fm.ands o l) := rfl
    rw [this]; simp [Fm.sz, ih]; omega

theorem Fm.ands_bd (o N : ℕ) (ho : o < N) (l : List Fm) (h : ∀ f ∈ l, f.bd N) : (Fm.ands o l).bd N := by
  induction l with
  | nil => exact ho
  | cons a l ih =>
    exact ⟨h a List.mem_cons_self, ih (fun f hf => h f (List.mem_cons_of_mem _ hf))⟩

def word {k : ℕ} (I O : Finset (Fin k)) : List Bool :=
  List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
  List.ofFn (fun j : Fin k => decide (j ∈ O)) ++ [false, true]

theorem word_length {k : ℕ} (I O : Finset (Fin k)) : (word I O).length = 2 * k + 2 := by
  simp [word]; omega

theorem word_x {k : ℕ} (I O : Finset (Fin k)) (i : Fin k) :
    ((word I O).getD i.val false = true ↔ i ∈ I) := by
  have h : i.val < (List.ofFn (fun j : Fin k => decide (j ∈ I))).length := by simp
  simp only [word, List.append_assoc]
  rw [List.getD_append _ _ _ _ h]
  simp [List.getD_eq_getElem?_getD]

theorem word_z {k : ℕ} (I O : Finset (Fin k)) (i : Fin k) :
    ((word I O).getD (k + i.val) false = true ↔ i ∈ O) := by
  simp only [word, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  have h : k + i.val - (List.ofFn (fun j : Fin k => decide (j ∈ I))).length
      < (List.ofFn (fun j : Fin k => decide (j ∈ O))).length := by simp
  rw [List.getD_append _ _ _ _ h]
  simp [List.getD_eq_getElem?_getD]

theorem word_false {k : ℕ} (I O : Finset (Fin k)) : (word I O).getD (2 * k) false = false := by
  simp only [word, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_ofFn]
  have : 2 * k - k - k = 0 := by omega
  rw [this]; rfl

theorem word_true {k : ℕ} (I O : Finset (Fin k)) : (word I O).getD (2 * k + 1) false = true := by
  simp only [word, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_ofFn]
  have : 2 * k + 1 - k - k = 1 := by omega
  rw [this]; rfl

section Sem
variable {t a k : ℕ}

def cstR (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ) (E : Finset (Fin t))
    (s : Fin t → Fin a) : WithTop ℕ := ∑ i ∈ E, price i (s (par i)) (s i)

def SatR (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool) (I O : Finset (Fin k))
    (V : Finset (Fin t)) (s : Fin t → Fin a) : Prop :=
  ∀ j, atPort j ∈ V → if label j (s (atPort j)) then j ∈ I else j ∈ O

theorem cstR_congr (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (E : Finset (Fin t)) (s s' : Fin t → Fin a)
    (h : ∀ i ∈ E, s i = s' i ∧ s (par i) = s' (par i)) : cstR par price E s = cstR par price E s' := by
  unfold cstR
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [(h i hi).1, (h i hi).2]

theorem cstR_union (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (E F : Finset (Fin t)) (hd : Disjoint E F) (s : Fin t → Fin a) :
    cstR par price (E ∪ F) s = cstR par price E s + cstR par price F s := by
  unfold cstR
  exact Finset.sum_union hd

theorem cstR_insert (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (E : Finset (Fin t)) (c : Fin t) (hc : c ∉ E) (s : Fin t → Fin a) :
    cstR par price (insert c E) s = price c (s (par c)) (s c) + cstR par price E s := by
  unfold cstR
  exact Finset.sum_insert hc

theorem cstR_univ (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (s : Fin t → Fin a) : cstR par price Finset.univ s = ∑ i, price i (s (par i)) (s i) := rfl

theorem SatR_congr (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool) (I O : Finset (Fin k))
    (V : Finset (Fin t)) (s s' : Fin t → Fin a) (h : ∀ i ∈ V, s i = s' i) :
    SatR atPort label I O V s ↔ SatR atPort label I O V s' := by
  unfold SatR
  refine forall_congr' (fun j => ?_)
  refine imp_congr_right (fun hj => ?_)
  rw [h _ hj]

theorem SatR_union (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool) (I O : Finset (Fin k))
    (V W : Finset (Fin t)) (s : Fin t → Fin a) :
    SatR atPort label I O (V ∪ W) s ↔ SatR atPort label I O V s ∧ SatR atPort label I O W s := by
  unfold SatR
  constructor
  · intro h
    exact ⟨fun j hj => h j (Finset.mem_union_left _ hj), fun j hj => h j (Finset.mem_union_right _ hj)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Finset.mem_union.1 hj with h | h
    · exact h1 j h
    · exact h2 j h

theorem SatR_univ (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool) (I O : Finset (Fin k))
    (s : Fin t → Fin a) :
    SatR atPort label I O Finset.univ s ↔ ∀ j, if label j (s (atPort j)) then j ∈ I else j ∈ O := by
  simp [SatR]

def glue (A : Finset (Fin t)) (s1 s2 : Fin t → Fin a) : Fin t → Fin a :=
  fun i => if i ∈ A then s1 i else s2 i

theorem glue_in (A : Finset (Fin t)) (s1 s2 : Fin t → Fin a) (i : Fin t) (h : i ∈ A ∨ s1 i = s2 i) :
    glue A s1 s2 i = s1 i := by
  unfold glue
  rcases h with h | h
  · rw [if_pos h]
  · by_cases hi : i ∈ A
    · rw [if_pos hi]
    · rw [if_neg hi, h]

theorem glue_out (A : Finset (Fin t)) (s1 s2 : Fin t → Fin a) (i : Fin t) (h : i ∉ A ∨ s1 i = s2 i) :
    glue A s1 s2 i = s2 i := by
  unfold glue
  rcases h with h | h
  · rw [if_neg h]
  · by_cases hi : i ∈ A
    · rw [if_pos hi, h]
    · rw [if_neg hi]

def mu (c : (Fin t → Fin a) → WithTop ℕ) (n : Fin t) (x : Fin a) : WithTop ℕ :=
  (Finset.univ.filter (fun s : Fin t → Fin a => s n = x)).inf c

theorem mu_le (c : (Fin t → Fin a) → WithTop ℕ) (n : Fin t) (x : Fin a) (s : Fin t → Fin a)
    (h : s n = x) : mu c n x ≤ c s :=
  Finset.inf_le (by simp [h])

theorem mu_attained (c : (Fin t → Fin a) → WithTop ℕ) (n : Fin t) (x : Fin a) :
    ∃ s : Fin t → Fin a, s n = x ∧ c s = mu c n x := by
  have hne : (Finset.univ.filter (fun s : Fin t → Fin a => s n = x)).Nonempty :=
    ⟨fun _ => x, by simp⟩
  obtain ⟨s, hs, he⟩ := Finset.exists_min_image _ c hne
  exact ⟨s, by simpa using hs, le_antisymm (Finset.le_inf he) (Finset.inf_le hs)⟩

def Ent (c : (Fin t → Fin a) → WithTop ℕ) (P : (Fin t → Fin a) → Prop) (n : Fin t) (x : Fin a)
    (e : ℕ) : Prop :=
  ∃ s : Fin t → Fin a, s n = x ∧ P s ∧ c s < ⊤ ∧ c s ≤ mu c n x + (e : WithTop ℕ)

theorem Ent_mono (c : (Fin t → Fin a) → WithTop ℕ) (P : (Fin t → Fin a) → Prop) (n : Fin t)
    (x : Fin a) (e e' : ℕ) (h : e ≤ e') (he : Ent c P n x e) : Ent c P n x e' := by
  obtain ⟨s, h1, h2, h3, h4⟩ := he
  exact ⟨s, h1, h2, h3, h4.trans (add_le_add le_rfl (by exact_mod_cast h))⟩

theorem natCast_some (m : ℕ) : ((m : ℕ) : WithTop ℕ) = WithTop.some m := rfl

theorem joinB (c1 c2 : (Fin t → Fin a) → WithTop ℕ) (P1 P2 : (Fin t → Fin a) → Prop) (n : Fin t)
    (H : ∀ s1 s2 : Fin t → Fin a, s1 n = s2 n → ∃ g : Fin t → Fin a, g n = s1 n ∧
      c1 g = c1 s1 ∧ c2 g = c2 s2 ∧ (P1 s1 → P1 g) ∧ (P2 s2 → P2 g)) :
    (∀ x, mu (fun s => c1 s + c2 s) n x = mu c1 n x + mu c2 n x) ∧
    ∀ x e, Ent (fun s => c1 s + c2 s) (fun s => P1 s ∧ P2 s) n x e ↔
      ∃ e1 e2 : ℕ, e1 + e2 ≤ e ∧ Ent c1 P1 n x e1 ∧ Ent c2 P2 n x e2 := by
  have hmu : ∀ x, mu (fun s => c1 s + c2 s) n x = mu c1 n x + mu c2 n x := by
    intro x
    apply le_antisymm
    · obtain ⟨s1, h1, e1⟩ := mu_attained c1 n x
      obtain ⟨s2, h2, e2⟩ := mu_attained c2 n x
      obtain ⟨g, hg, g1, g2, -, -⟩ := H s1 s2 (h1.trans h2.symm)
      have := mu_le (fun s => c1 s + c2 s) n x g (hg.trans h1)
      try dsimp only at this
      rw [g1, g2, e1, e2] at this
      exact this
    · unfold mu
      refine Finset.le_inf (fun s hs => ?_)
      have hs' : s n = x := by simpa using hs
      exact add_le_add (mu_le c1 n x s hs') (mu_le c2 n x s hs')
  refine ⟨hmu, fun x e => ?_⟩
  constructor
  · rintro ⟨s, hs, ⟨p1, p2⟩, hfin, hle⟩
    rw [hmu] at hle
    try dsimp only at hfin hle
    have f1 : c1 s ≠ ⊤ := fun h => by simp [h] at hfin
    have f2 : c2 s ≠ ⊤ := fun h => by simp [h] at hfin
    have m1 := mu_le c1 n x s hs
    have m2 := mu_le c2 n x s hs
    have g1 : mu c1 n x ≠ ⊤ := fun h => f1 (top_le_iff.1 (h ▸ m1))
    have g2 : mu c2 n x ≠ ⊤ := fun h => f2 (top_le_iff.1 (h ▸ m2))
    obtain ⟨A, hA⟩ := WithTop.ne_top_iff_exists.1 f1
    obtain ⟨B, hB⟩ := WithTop.ne_top_iff_exists.1 f2
    obtain ⟨M1, hM1⟩ := WithTop.ne_top_iff_exists.1 g1
    obtain ⟨M2, hM2⟩ := WithTop.ne_top_iff_exists.1 g2
    rw [← hA, ← hM1] at m1
    rw [← hB, ← hM2] at m2
    rw [← hA, ← hB, ← hM1, ← hM2] at hle
    have m1' : M1 ≤ A := by exact_mod_cast m1
    have m2' : M2 ≤ B := by exact_mod_cast m2
    rw [natCast_some e, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
    have hle' : A + B ≤ M1 + M2 + e := hle
    refine ⟨A - M1, B - M2, by omega, ⟨s, hs, p1, ?_, ?_⟩, ⟨s, hs, p2, ?_, ?_⟩⟩
    · rw [← hA]; exact WithTop.coe_lt_top _
    · rw [← hA, ← hM1]
      rw [natCast_some, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · rw [← hB]; exact WithTop.coe_lt_top _
    · rw [← hB, ← hM2]
      rw [natCast_some, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
  · rintro ⟨e1, e2, he, ⟨s1, h1, p1, f1, l1⟩, ⟨s2, h2, p2, f2, l2⟩⟩
    obtain ⟨g, hg, g1, g2, q1, q2⟩ := H s1 s2 (h1.trans h2.symm)
    refine ⟨g, hg.trans h1, ⟨q1 p1, q2 p2⟩, ?_, ?_⟩
    · show c1 g + c2 g < ⊤
      rw [g1, g2]
      exact WithTop.add_lt_top.2 ⟨f1, f2⟩
    · show c1 g + c2 g ≤ _
      rw [hmu, g1, g2]
      have h3 : ((e1 : WithTop ℕ)) + (e2 : WithTop ℕ) ≤ (e : WithTop ℕ) := by exact_mod_cast he
      calc c1 s1 + c2 s2 ≤ (mu c1 n x + e1) + (mu c2 n x + e2) := add_le_add l1 l2
        _ = (mu c1 n x + mu c2 n x) + ((e1 : WithTop ℕ) + e2) := add_add_add_comm _ _ _ _
        _ ≤ _ := add_le_add le_rfl h3

theorem crossA (c1 : (Fin t → Fin a) → WithTop ℕ) (P1 : (Fin t → Fin a) → Prop) (p q : Fin t)
    (w : Fin a → Fin a → WithTop ℕ)
    (H : ∀ (s : Fin t → Fin a) (y : Fin a), ∃ g : Fin t → Fin a, g q = y ∧ g p = s p ∧
      c1 g = c1 s ∧ (P1 s → P1 g)) :
    (∀ y, mu (fun s => w (s p) (s q) + c1 s) q y = Finset.univ.inf (fun x => w x y + mu c1 p x)) ∧
    ∀ y e, Ent (fun s => w (s p) (s q) + c1 s) P1 q y e ↔
      ∃ (x : Fin a) (e' : ℕ), w x y + mu c1 p x < ⊤ ∧
        w x y + mu c1 p x + (e' : WithTop ℕ) ≤
          Finset.univ.inf (fun x => w x y + mu c1 p x) + (e : WithTop ℕ) ∧ Ent c1 P1 p x e' := by
  have hmu : ∀ y, mu (fun s => w (s p) (s q) + c1 s) q y =
      Finset.univ.inf (fun x => w x y + mu c1 p x) := by
    intro y
    apply le_antisymm
    · refine Finset.le_inf (fun x _ => ?_)
      obtain ⟨s1, h1, e1⟩ := mu_attained c1 p x
      obtain ⟨g, hq, hp, hc, -⟩ := H s1 y
      have := mu_le (fun s => w (s p) (s q) + c1 s) q y g hq
      try dsimp only at this
      rw [hq, hp, h1, hc, e1] at this
      exact this
    · unfold mu
      refine Finset.le_inf (fun s hs => ?_)
      have hs' : s q = y := by simpa using hs
      refine le_trans (Finset.inf_le (Finset.mem_univ (s p))) ?_
      rw [hs']
      exact add_le_add le_rfl (mu_le c1 p (s p) s rfl)
  refine ⟨hmu, fun y e => ?_⟩
  constructor
  · rintro ⟨s, hs, p1, hfin, hle⟩
    rw [hmu] at hle
    try dsimp only at hfin hle
    rw [hs] at hfin hle
    have f0 : w (s p) y ≠ ⊤ := fun h => by simp [h] at hfin
    have f1 : c1 s ≠ ⊤ := fun h => by simp [h] at hfin
    have m1 := mu_le c1 p (s p) s rfl
    have g1 : mu c1 p (s p) ≠ ⊤ := fun h => f1 (top_le_iff.1 (h ▸ m1))
    obtain ⟨W, hW⟩ := WithTop.ne_top_iff_exists.1 f0
    obtain ⟨A, hA⟩ := WithTop.ne_top_iff_exists.1 f1
    obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.1 g1
    rw [← hA, ← hM] at m1
    have m1' : M ≤ A := WithTop.coe_le_coe.1 m1
    refine ⟨s p, A - M, ?_, ?_, ⟨s, rfl, p1, ?_, ?_⟩⟩
    · rw [← hW, ← hM, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
    · refine le_trans ?_ hle
      rw [← hW, ← hM, ← hA, natCast_some, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_le_coe]
      omega
    · rw [← hA]; exact WithTop.coe_lt_top _
    · rw [← hA, ← hM, natCast_some, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
  · rintro ⟨x, e', hfin, hle, ⟨s1, h1, p1, f1, l1⟩⟩
    obtain ⟨g, hq, hp, hc, hP⟩ := H s1 y
    have f0 : w x y ≠ ⊤ := fun h => by simp [h] at hfin
    refine ⟨g, hq, hP p1, ?_, ?_⟩
    · show w (g p) (g q) + c1 g < ⊤
      rw [hq, hp, h1, hc]
      exact WithTop.add_lt_top.2 ⟨lt_top_iff_ne_top.2 f0, f1⟩
    · show w (g p) (g q) + c1 g ≤ _
      rw [hmu, hq, hp, h1, hc]
      calc w x y + c1 s1 ≤ w x y + (mu c1 p x + (e' : WithTop ℕ)) := add_le_add le_rfl l1
        _ = w x y + mu c1 p x + (e' : WithTop ℕ) := (add_assoc _ _ _).symm
        _ ≤ _ := hle

theorem glueH (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool)
    (E1 V1 E2 V2 A : Finset (Fin t)) (n : Fin t)
    (h1 : ∀ i ∈ E1, (i ∉ A ∨ i = n) ∧ (par i ∉ A ∨ par i = n)) (h1v : ∀ i ∈ V1, i ∉ A ∨ i = n)
    (h2 : ∀ i ∈ E2, (i ∈ A ∨ i = n) ∧ (par i ∈ A ∨ par i = n)) (h2v : ∀ i ∈ V2, i ∈ A ∨ i = n)
    (I O : Finset (Fin k)) (s1 s2 : Fin t → Fin a) (h : s1 n = s2 n) :
    ∃ g : Fin t → Fin a, g n = s1 n ∧ cstR par price E1 g = cstR par price E1 s1 ∧
      cstR par price E2 g = cstR par price E2 s2 ∧
      (SatR atPort label I O V1 s1 → SatR atPort label I O V1 g) ∧
      (SatR atPort label I O V2 s2 → SatR atPort label I O V2 g) := by
  have hn : glue A s2 s1 n = s1 n := glue_out A s2 s1 n (Or.inr h.symm)
  have hout : ∀ i, (i ∉ A ∨ i = n) → glue A s2 s1 i = s1 i := by
    intro i hi
    rcases hi with hp | hp
    · exact glue_out A s2 s1 _ (Or.inl hp)
    · rw [hp]; exact hn
  have hin : ∀ i, (i ∈ A ∨ i = n) → glue A s2 s1 i = s2 i := by
    intro i hi
    rcases hi with hp | hp
    · exact glue_in A s2 s1 _ (Or.inl hp)
    · rw [hp]; exact hn.trans h
  refine ⟨glue A s2 s1, hn, ?_, ?_, ?_, ?_⟩
  · exact cstR_congr par price E1 _ _ (fun i hi => ⟨hout i (h1 i hi).1, hout _ (h1 i hi).2⟩)
  · exact cstR_congr par price E2 _ _ (fun i hi => ⟨hin i (h2 i hi).1, hin _ (h2 i hi).2⟩)
  · intro hs
    exact (SatR_congr atPort label I O V1 _ _ (fun i hi => hout i (h1v i hi))).2 hs
  · intro hs
    exact (SatR_congr atPort label I O V2 _ _ (fun i hi => hin i (h2v i hi))).2 hs

open Classical in

theorem crossH (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool)
    (E V : Finset (Fin t)) (p q : Fin t) (hpq : p ≠ q)
    (h1 : ∀ i ∈ E, i ≠ q ∧ par i ≠ q) (h1v : ∀ i ∈ V, i ≠ q)
    (I O : Finset (Fin k)) (s : Fin t → Fin a) (y : Fin a) :
    ∃ g : Fin t → Fin a, g q = y ∧ g p = s p ∧ cstR par price E g = cstR par price E s ∧
      (SatR atPort label I O V s → SatR atPort label I O V g) := by
  refine ⟨Function.update s q y, Function.update_self _ _ _, Function.update_of_ne hpq _ _, ?_, ?_⟩
  · exact cstR_congr par price E _ _ (fun i hi =>
      ⟨Function.update_of_ne (h1 i hi).1 _ _, Function.update_of_ne (h1 i hi).2 _ _⟩)
  · intro hs
    exact (SatR_congr atPort label I O V _ _ (fun i hi => Function.update_of_ne (h1v i hi) _ _)).2 hs

end Sem

def Tab {t a k : ℕ} (r : ℕ) (gs : List Gate) (c : (Fin t → Fin a) → WithTop ℕ)
    (P : Finset (Fin k) → Finset (Fin k) → (Fin t → Fin a) → Prop) (n : Fin t)
    (T : Fin a → Fin (r+1) → ℕ) : Prop :=
  ∀ x e, T x e < 2*k+2+gs.length ∧ ∀ I O : Finset (Fin k),
    ((wires gs (word I O)).getD (T x e) false = true ↔ Ent c (P I O) n x e.val)

theorem tab_ext {t a k : ℕ} (r : ℕ) (gs new : List Gate) (c : (Fin t → Fin a) → WithTop ℕ)
    (P : Finset (Fin k) → Finset (Fin k) → (Fin t → Fin a) → Prop) (n : Fin t)
    (T : Fin a → Fin (r+1) → ℕ) (h : Tab r gs c P n T) : Tab r (gs ++ new) c P n T := by
  intro x e
  obtain ⟨h1, h2⟩ := h x e
  refine ⟨by simp; omega, fun I O => ?_⟩
  rw [wires_prefix gs new _ _ (by rw [word_length]; exact h1)]
  exact h2 I O

theorem wires_word_false {k : ℕ} (gs : List Gate) (I O : Finset (Fin k)) :
    (wires gs (word I O)).getD (2*k) false = false := by
  rw [wires_input _ _ _ (by rw [word_length]; omega)]; exact word_false I O

theorem wires_word_true {k : ℕ} (gs : List Gate) (I O : Finset (Fin k)) :
    (wires gs (word I O)).getD (2*k+1) false = true := by
  rw [wires_input _ _ _ (by rw [word_length]; omega)]; exact word_true I O

theorem tab_join {t a k : ℕ} (r : ℕ) (gs : List Gate) (hG : Good (2*k+2) gs)
    (c1 c2 : (Fin t → Fin a) → WithTop ℕ)
    (P1 P2 : Finset (Fin k) → Finset (Fin k) → (Fin t → Fin a) → Prop) (n : Fin t)
    (T1 T2 : Fin a → Fin (r+1) → ℕ) (h1 : Tab r gs c1 P1 n T1) (h2 : Tab r gs c2 P2 n T2)
    (H : ∀ (I O : Finset (Fin k)) (s1 s2 : Fin t → Fin a), s1 n = s2 n →
      ∃ g : Fin t → Fin a, g n = s1 n ∧ c1 g = c1 s1 ∧ c2 g = c2 s2 ∧
        (P1 I O s1 → P1 I O g) ∧ (P2 I O s2 → P2 I O g)) :
    ∃ (new : List Gate) (T : Fin a → Fin (r+1) → ℕ), Good (2*k+2) (gs ++ new) ∧
      new.length ≤ 2*a*(r+1)*(r+1) ∧
      Tab r (gs ++ new) (fun s => c1 s + c2 s) (fun I O s => P1 I O s ∧ P2 I O s) n T := by
  let L : Fin (r+1) → List (Fin (r+1)) := fun e =>
    (List.finRange (r+1)).filter (fun e1 => decide (e1.val ≤ e.val))
  let f : Fin a × Fin (r+1) → Fm := fun xe => Fm.ors (2*k)
    ((L xe.2).map (fun e1 => Fm.and (Fm.w (T1 xe.1 e1))
      (Fm.w (T2 xe.1 ⟨xe.2.val - e1.val, by have := xe.2.isLt; omega⟩))))
  have hb : ∀ xe, (f xe).bd (2*k+2+gs.length) := by
    intro xe
    refine Fm.ors_bd _ _ (by omega) _ ?_
    intro g hg
    obtain ⟨e1, -, rfl⟩ := List.mem_map.1 hg
    exact ⟨(h1 _ _).1, (h2 _ _).1⟩
  obtain ⟨new, idx, hG', hlen, hidx⟩ := table (2*k+2) gs hG f hb
  refine ⟨new, fun x e => idx (x, e), hG', ?_, ?_⟩
  · rw [hlen]
    have hsz : ∀ xe, (f xe).sz ≤ 2*(r+1) := by
      intro xe
      show (Fm.ors _ _).sz ≤ _
      rw [Fm.ors_sz, List.map_map, List.length_map]
      have hl : (L xe.2).length ≤ r+1 := by
        have := List.length_filter_le (fun e1 : Fin (r+1) => decide (e1.val ≤ xe.2.val))
          (List.finRange (r+1))
        simpa [L] using this
      have hs : ((L xe.2).map (Fm.sz ∘ fun e1 => Fm.and (Fm.w (T1 xe.1 e1))
          (Fm.w (T2 xe.1 ⟨xe.2.val - e1.val, by have := xe.2.isLt; omega⟩)))).sum
          = (L xe.2).length := by
        have : (Fm.sz ∘ fun e1 : Fin (r+1) => Fm.and (Fm.w (T1 xe.1 e1))
          (Fm.w (T2 xe.1 ⟨xe.2.val - e1.val, by have := xe.2.isLt; omega⟩))) = fun _ => 1 := by
          funext e1; simp [Fm.sz]
        rw [this]; simp
      rw [hs]; omega
    calc ∑ xe, (f xe).sz ≤ ∑ _xe : Fin a × Fin (r+1), 2*(r+1) := Finset.sum_le_sum (fun xe _ => hsz xe)
      _ = 2*a*(r+1)*(r+1) := by simp; ring
  · intro x e
    refine ⟨(hidx (x, e)).1, fun I O => ?_⟩
    rw [(hidx (x, e)).2 (word I O) (word_length I O)]
    show (Fm.ors _ _).ev _ = true ↔ _
    rw [Fm.ors_ev _ _ (wires_word_false gs I O), (joinB c1 c2 (P1 I O) (P2 I O) n (H I O)).2 x e.val]
    constructor
    · rintro ⟨g, hg, hv⟩
      obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 hg
      have he1' : e1.val ≤ e.val := by simpa [L] using he1
      simp only [Fm.ev, Bool.and_eq_true] at hv
      refine ⟨e1.val, e.val - e1.val, by omega, ((h1 x e1).2 I O).1 hv.1, ?_⟩
      exact ((h2 x _).2 I O).1 hv.2
    · rintro ⟨e1, e2, he, q1, q2⟩
      have hlt : e1 < r+1 := by have := e.isLt; omega
      refine ⟨_, List.mem_map.2 ⟨⟨e1, hlt⟩, List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (show e1 ≤ e.val by omega)⟩, rfl⟩, ?_⟩
      simp only [Fm.ev, Bool.and_eq_true]
      refine ⟨((h1 x ⟨e1, hlt⟩).2 I O).2 q1, ((h2 x _).2 I O).2 ?_⟩
      exact Ent_mono c2 (P2 I O) n x e2 _ (by show e2 ≤ e.val - e1; omega) q2

open Classical in

theorem tab_cross {t a k : ℕ} (r : ℕ) (gs : List Gate) (hG : Good (2*k+2) gs)
    (c1 : (Fin t → Fin a) → WithTop ℕ)
    (P1 : Finset (Fin k) → Finset (Fin k) → (Fin t → Fin a) → Prop) (p q : Fin t)
    (w : Fin a → Fin a → WithTop ℕ)
    (T1 : Fin a → Fin (r+1) → ℕ) (h1 : Tab r gs c1 P1 p T1)
    (H : ∀ (I O : Finset (Fin k)) (s : Fin t → Fin a) (y : Fin a), ∃ g : Fin t → Fin a,
      g q = y ∧ g p = s p ∧ c1 g = c1 s ∧ (P1 I O s → P1 I O g)) :
    ∃ (new : List Gate) (T : Fin a → Fin (r+1) → ℕ), Good (2*k+2) (gs ++ new) ∧
      new.length ≤ a*a*(r+1) ∧
      Tab r (gs ++ new) (fun s => w (s p) (s q) + c1 s) P1 q T := by
  let D : Fin a → WithTop ℕ := fun y => Finset.univ.inf (fun x => w x y + mu c1 p x)
  let cond : Fin a → ℕ → Fin a → ℕ → Prop := fun y e x e' =>
    w x y + mu c1 p x < ⊤ ∧ w x y + mu c1 p x + (e' : WithTop ℕ) ≤ D y + (e : WithTop ℕ)
  let S : Fin a → Fin (r+1) → Fin a → Finset (Fin (r+1)) := fun y e x =>
    Finset.univ.filter (fun e' : Fin (r+1) => cond y e.val x e'.val)
  let m : Fin a → Fin (r+1) → Fin a → Fin (r+1) := fun y e x =>
    if h : (S y e x).Nonempty then (S y e x).max' h else 0
  let f : Fin a × Fin (r+1) → Fm := fun ye => Fm.ors (2*k)
    ((Finset.univ.filter (fun x => (S ye.1 ye.2 x).Nonempty)).toList.map
      (fun x => Fm.w (T1 x (m ye.1 ye.2 x))))
  have hb : ∀ ye, (f ye).bd (2*k+2+gs.length) := by
    intro ye
    refine Fm.ors_bd _ _ (by omega) _ ?_
    intro g hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
    exact (h1 _ _).1
  obtain ⟨new, idx, hG', hlen, hidx⟩ := table (2*k+2) gs hG f hb
  refine ⟨new, fun y e => idx (y, e), hG', ?_, ?_⟩
  · rw [hlen]
    have hsz : ∀ ye, (f ye).sz ≤ a := by
      intro ye
      show (Fm.ors _ _).sz ≤ _
      rw [Fm.ors_sz, List.map_map, List.length_map, Finset.length_toList]
      have hs : (Fm.sz ∘ fun x : Fin a => Fm.w (T1 x (m ye.1 ye.2 x))) = fun _ => 0 := by
        funext x; simp [Fm.sz]
      rw [hs]
      have hc : (Finset.univ.filter (fun x => (S ye.1 ye.2 x).Nonempty)).card ≤ a := by
        have := Finset.card_le_univ (Finset.univ.filter (fun x => (S ye.1 ye.2 x).Nonempty))
        simpa using this
      simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]
      exact hc
    calc ∑ ye, (f ye).sz ≤ ∑ _ye : Fin a × Fin (r+1), a := Finset.sum_le_sum (fun ye _ => hsz ye)
      _ = a*a*(r+1) := by simp; ring
  · intro y e
    refine ⟨(hidx (y, e)).1, fun I O => ?_⟩
    rw [(hidx (y, e)).2 (word I O) (word_length I O)]
    show (Fm.ors _ _).ev _ = true ↔ _
    rw [Fm.ors_ev _ _ (wires_word_false gs I O), (crossA c1 (P1 I O) p q w (H I O)).2 y e.val]
    constructor
    · rintro ⟨g, hg, hv⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
      have hne : (S y e x).Nonempty := by simpa using hx
      have hm : m y e x ∈ S y e x := by
        show (if h : (S y e x).Nonempty then (S y e x).max' h else 0) ∈ S y e x
        rw [dif_pos hne]; exact Finset.max'_mem _ _
      have hc : cond y e.val x (m y e x).val := (Finset.mem_filter.1 hm).2
      exact ⟨x, (m y e x).val, hc.1, hc.2, ((h1 x _).2 I O).1 hv⟩
    · rintro ⟨x, e', hfin, hle, hE⟩
      have hD : D y ≤ w x y + mu c1 p x := Finset.inf_le (Finset.mem_univ x)
      obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
      have hle2 : w x y + mu c1 p x + (e' : WithTop ℕ) ≤ w x y + mu c1 p x + (e.val : WithTop ℕ) :=
        le_trans hle (add_le_add hD le_rfl)
      rw [← hN, natCast_some, natCast_some, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_le_coe] at hle2
      have hlt : e' < r+1 := by have := e.isLt; omega
      have hmem : (⟨e', hlt⟩ : Fin (r+1)) ∈ S y e x := Finset.mem_filter.2 ⟨Finset.mem_univ _, hfin, hle⟩
      have hne : (S y e x).Nonempty := ⟨_, hmem⟩
      have hmax : (⟨e', hlt⟩ : Fin (r+1)) ≤ m y e x := by
        show _ ≤ (if h : (S y e x).Nonempty then (S y e x).max' h else 0)
        rw [dif_pos hne]; exact Finset.le_max' _ _ hmem
      refine ⟨_, List.mem_map.2 ⟨x, by simpa using hne, rfl⟩, ?_⟩
      exact ((h1 x _).2 I O).2 (Ent_mono c1 (P1 I O) p x e' _ hmax hE)

theorem tab_ports {t a k : ℕ} (r : ℕ) (gs : List Gate) (hG : Good (2*k+2) gs)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool) (n : Fin t) :
    ∃ (new : List Gate) (T : Fin a → Fin (r+1) → ℕ), Good (2*k+2) (gs ++ new) ∧
      new.length ≤ a * (Finset.univ.filter (fun j => atPort j = n)).card ∧
      Tab r (gs ++ new) (fun _ => (0 : WithTop ℕ))
        (fun I O s => SatR atPort label I O {n} s) n T := by
  let f : Fin a → Fm := fun x => Fm.ands (2*k+1)
    ((Finset.univ.filter (fun j => atPort j = n)).toList.map
      (fun j => Fm.w (if label j x then j.val else k + j.val)))
  have hb : ∀ x, (f x).bd (2*k+2+gs.length) := by
    intro x
    refine Fm.ands_bd _ _ (by omega) _ ?_
    intro g hg
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg
    show (if label j x then j.val else k + j.val) < _
    have := j.isLt
    split_ifs <;> omega
  obtain ⟨new, idx, hG', hlen, hidx⟩ := table (2*k+2) gs hG f hb
  refine ⟨new, fun x _ => idx x, hG', ?_, ?_⟩
  · rw [hlen]
    have hsz : ∀ x, (f x).sz = (Finset.univ.filter (fun j => atPort j = n)).card := by
      intro x
      show (Fm.ands _ _).sz = _
      rw [Fm.ands_sz, List.map_map, List.length_map, Finset.length_toList]
      have hs : (Fm.sz ∘ fun j : Fin k => Fm.w (if label j x then j.val else k + j.val)) = fun _ => 0 := by
        funext j; simp [Fm.sz]
      rw [hs]
      simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]
    rw [Finset.sum_congr rfl (fun x _ => hsz x)]
    simp
  · intro x e
    refine ⟨(hidx x).1, fun I O => ?_⟩
    rw [(hidx x).2 (word I O) (word_length I O)]
    show (Fm.ands _ _).ev _ = true ↔ _
    rw [Fm.ands_ev _ _ (wires_word_true gs I O)]
    have hlit : ∀ j : Fin k, (Fm.w (if label j x then j.val else k + j.val)).ev (wires gs (word I O)) = true ↔
        (if label j x then j ∈ I else j ∈ O) := by
      intro j
      show (wires gs (word I O)).getD _ false = true ↔ _
      by_cases hl : label j x = true
      · rw [if_pos hl, if_pos hl, wires_input _ _ _ (by rw [word_length]; have := j.isLt; omega)]
        exact word_x I O j
      · rw [if_neg hl, if_neg hl, wires_input _ _ _ (by rw [word_length]; have := j.isLt; omega)]
        exact word_z I O j
    constructor
    · intro h
      refine ⟨fun _ => x, rfl, ?_, by simp, bot_le⟩
      intro j hj
      have hj' : atPort j = n := by simpa using hj
      exact (hlit j).1 (h _ (List.mem_map.2 ⟨j, by simpa using hj', rfl⟩))
    · rintro ⟨s, hs, hsat, -, -⟩ g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      have hj' : atPort j = n := by simpa using hj
      have := hsat j (by simp [hj'])
      rw [hj', hs] at this
      exact (hlit j).2 this

open Classical in

theorem tab_ok {t a k : ℕ} (r K : ℕ) (gs : List Gate) (hG : Good (2*k+2) gs)
    (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool) (z : Fin t) (hz : par z = z)
    (hK : ∀ s : Fin t → Fin a, (K : WithTop ℕ) ≤ ∑ i, price i (s (par i)) (s i))
    (T0 : Fin a → Fin (r+1) → ℕ)
    (h0 : Tab r gs (cstR par price (Finset.univ.erase z))
      (fun I O s => SatR atPort label I O Finset.univ s) z T0) :
    ∃ (new : List Gate) (ok : Fin (r+1) → ℕ), Good (2*k+2) (gs ++ new) ∧
      new.length ≤ a*(r+1)*(r+1) ∧ (∀ h, ok h < 2*k+2+(gs ++ new).length) ∧
      ∀ (I O : Finset (Fin k)) (h : Fin (r+1)),
        ((wires (gs ++ new) (word I O)).getD (ok h) false = true ↔
          ∃ s : Fin t → Fin a, ∑ i, price i (s (par i)) (s i) ≤ ((K+h.val : ℕ) : WithTop ℕ) ∧
            ∀ j, if label j (s (atPort j)) then j ∈ I else j ∈ O) := by
  let c : (Fin t → Fin a) → WithTop ℕ := cstR par price (Finset.univ.erase z)
  have hcost : ∀ s : Fin t → Fin a, ∑ i, price i (s (par i)) (s i) = price z (s z) (s z) + c s := by
    intro s
    have := Finset.add_sum_erase Finset.univ (fun i => price i (s (par i)) (s i)) (Finset.mem_univ z)
    rw [← this, hz]; rfl
  let cond : Fin (r+1) → Fin a × Fin (r+1) → Prop := fun h xe =>
    price z xe.1 xe.1 + mu c z xe.1 + (xe.2.val : WithTop ℕ) ≤ ((K+h.val : ℕ) : WithTop ℕ)
  let f : Fin (r+1) → Fm := fun h => Fm.ors (2*k)
    ((Finset.univ.filter (fun xe => cond h xe)).toList.map (fun xe => Fm.w (T0 xe.1 xe.2)))
  have hb : ∀ h, (f h).bd (2*k+2+gs.length) := by
    intro h
    refine Fm.ors_bd _ _ (by omega) _ ?_
    intro g hg
    obtain ⟨xe, -, rfl⟩ := List.mem_map.1 hg
    exact (h0 _ _).1
  obtain ⟨new, idx, hG', hlen, hidx⟩ := table (2*k+2) gs hG f hb
  refine ⟨new, idx, hG', ?_, fun h => (hidx h).1, ?_⟩
  · rw [hlen]
    have hsz : ∀ h, (f h).sz ≤ a*(r+1) := by
      intro h
      show (Fm.ors _ _).sz ≤ _
      rw [Fm.ors_sz, List.map_map, List.length_map, Finset.length_toList]
      have hs : (Fm.sz ∘ fun xe : Fin a × Fin (r+1) => Fm.w (T0 xe.1 xe.2)) = fun _ => 0 := by
        funext x; simp [Fm.sz]
      rw [hs]
      have hc : (Finset.univ.filter (fun xe => cond h xe)).card ≤ a*(r+1) := by
        have := Finset.card_le_univ (Finset.univ.filter (fun xe => cond h xe))
        simpa using this
      simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]
      exact hc
    calc ∑ h, (f h).sz ≤ ∑ _h : Fin (r+1), a*(r+1) := Finset.sum_le_sum (fun h _ => hsz h)
      _ = a*(r+1)*(r+1) := by simp; ring
  · intro I O h
    rw [(hidx h).2 (word I O) (word_length I O)]
    show (Fm.ors _ _).ev _ = true ↔ _
    rw [Fm.ors_ev _ _ (wires_word_false gs I O)]
    constructor
    · rintro ⟨g, hg, hv⟩
      obtain ⟨xe, hxe, rfl⟩ := List.mem_map.1 hg
      have hc : cond h xe := by simpa using hxe
      obtain ⟨s, hs, hsat, hfin, hle⟩ := ((h0 xe.1 xe.2).2 I O).1 hv
      refine ⟨s, ?_, (SatR_univ atPort label I O s).1 hsat⟩
      rw [hcost s, hs]
      calc price z xe.1 xe.1 + c s ≤ price z xe.1 xe.1 + (mu c z xe.1 + (xe.2.val : WithTop ℕ)) := by
            exact add_le_add le_rfl hle
        _ = price z xe.1 xe.1 + mu c z xe.1 + (xe.2.val : WithTop ℕ) := (add_assoc _ _ _).symm
        _ ≤ _ := hc
    · rintro ⟨s, hle, hsat⟩
      rw [hcost s, natCast_some] at hle
      have hne : price z (s z) (s z) + c s ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨f0, f1⟩ := WithTop.add_ne_top.1 hne
      have m1 := mu_le c z (s z) s rfl
      have g1 : mu c z (s z) ≠ ⊤ := fun h => f1 (top_le_iff.1 (h ▸ m1))
      obtain ⟨s', hs', hatt⟩ := mu_attained c z (s z)
      have hK' := hK s'
      rw [hcost s', hs', hatt] at hK'
      obtain ⟨W, hW⟩ := WithTop.ne_top_iff_exists.1 f0
      obtain ⟨A, hA⟩ := WithTop.ne_top_iff_exists.1 f1
      obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.1 g1
      rw [← hA, ← hM] at m1
      rw [← hW, ← hA, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
      rw [← hW, ← hM, natCast_some, ← WithTop.coe_add, WithTop.coe_le_coe] at hK'
      have m1' : M ≤ A := WithTop.coe_le_coe.1 m1
      have hlt : A - M < r+1 := by have := h.isLt; omega
      have hE : Ent c (SatR atPort label I O Finset.univ) z (s z) (A - M) := by
        refine ⟨s, rfl, (SatR_univ atPort label I O s).2 hsat, ?_, ?_⟩
        · rw [← hA]; exact WithTop.coe_lt_top _
        · rw [← hA, ← hM, natCast_some, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
      have hc : cond h (s z, ⟨A - M, hlt⟩) := by
        show price z (s z) (s z) + mu c z (s z) + ((A - M : ℕ) : WithTop ℕ) ≤ _
        rw [← hW, ← hM, natCast_some, natCast_some, ← WithTop.coe_add, ← WithTop.coe_add,
          WithTop.coe_le_coe]
        omega
      refine ⟨_, List.mem_map.2 ⟨(s z, ⟨A - M, hlt⟩), by simpa using hc, rfl⟩, ?_⟩
      exact ((h0 (s z) ⟨A - M, hlt⟩).2 I O).2 hE

theorem up_step {t a k : ℕ} (r : ℕ) (gs : List Gate) (hG : Good (2*k+2) gs)
    (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool)
    (E1 V1 E2 V2 : Finset (Fin t)) (p c : Fin t) (hpc : par c = p)
    (hcV : c ∈ V2) (hpV : p ∉ V2)
    (hE2 : ∀ i ∈ E2, i ∈ V2 ∧ par i ∈ V2 ∧ i ≠ c)
    (hE1 : ∀ i ∈ E1, i ∉ V2 ∧ par i ∉ V2) (hV1 : ∀ i ∈ V1, i ∉ V2)
    (Tp Tc : Fin a → Fin (r+1) → ℕ)
    (hp : Tab r gs (cstR par price E1) (fun I O s => SatR atPort label I O V1 s) p Tp)
    (hc : Tab r gs (cstR par price E2) (fun I O s => SatR atPort label I O V2 s) c Tc) :
    ∃ (new : List Gate) (T : Fin a → Fin (r+1) → ℕ), Good (2*k+2) (gs ++ new) ∧
      new.length ≤ a*a*(r+1) + 2*a*(r+1)*(r+1) ∧
      Tab r (gs ++ new) (cstR par price (E1 ∪ insert c E2))
        (fun I O s => SatR atPort label I O (V1 ∪ V2) s) p T := by
  have hcp : c ≠ p := fun h => hpV (h ▸ hcV)
  obtain ⟨n1, T', hG1, hl1, hT'⟩ := tab_cross r gs hG (cstR par price E2)
    (fun I O s => SatR atPort label I O V2 s) c p (fun y x => price c x y) Tc hc
    (fun I O s y => crossH par price atPort label E2 V2 c p hcp
      (fun i hi => ⟨fun h => hpV (h ▸ (hE2 i hi).1), fun h => hpV (h ▸ (hE2 i hi).2.1)⟩)
      (fun i hi h => hpV (h ▸ hi)) I O s y)
  have hcE : c ∉ E2 := fun h => (hE2 c h).2.2 rfl
  have e1 : (fun s : Fin t → Fin a => (fun y x => price c x y) (s c) (s p) + cstR par price E2 s) =
      cstR par price (insert c E2) := by
    funext s
    rw [cstR_insert par price E2 c hcE s, hpc]
  rw [e1] at hT'
  obtain ⟨n2, T, hG2, hl2, hT⟩ := tab_join r (gs ++ n1) hG1 (cstR par price E1)
    (cstR par price (insert c E2)) (fun I O s => SatR atPort label I O V1 s)
    (fun I O s => SatR atPort label I O V2 s) p Tp T'
    (tab_ext r gs n1 _ _ p Tp hp) hT'
    (fun I O s1 s2 h => glueH par price atPort label E1 V1 (insert c E2) V2 V2 p
      (fun i hi => ⟨Or.inl (hE1 i hi).1, Or.inl (hE1 i hi).2⟩) (fun i hi => Or.inl (hV1 i hi))
      (fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ⟨Or.inl hcV, Or.inr hpc⟩
        · exact ⟨Or.inl (hE2 i hi).1, Or.inl (hE2 i hi).2.1⟩)
      (fun i hi => Or.inl hi) I O s1 s2 h)
  have hd : Disjoint E1 (insert c E2) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rcases Finset.mem_insert.1 hi' with rfl | hi'
    · exact (hE1 _ hi).1 hcV
    · exact (hE1 i hi).1 (hE2 i hi').1
  have e2 : (fun s : Fin t → Fin a => cstR par price E1 s + cstR par price (insert c E2) s) =
      cstR par price (E1 ∪ insert c E2) := by
    funext s; rw [cstR_union par price _ _ hd s]
  have e3 : (fun (I O : Finset (Fin k)) (s : Fin t → Fin a) =>
      SatR atPort label I O V1 s ∧ SatR atPort label I O V2 s) =
      (fun I O s => SatR atPort label I O (V1 ∪ V2) s) := by
    funext I O s; exact propext (SatR_union atPort label I O V1 V2 s).symm
  rw [e2, e3] at hT
  refine ⟨n1 ++ n2, T, by rw [← List.append_assoc]; exact hG2, by simp; omega, ?_⟩
  rw [← List.append_assoc]; exact hT

theorem tab_ports_all {t a k : ℕ} (r : ℕ) (par : Fin t → Fin t)
    (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool) :
    ∃ (gs : List Gate) (T : Fin t → Fin a → Fin (r+1) → ℕ), Good (2*k+2) gs ∧
      gs.length ≤ a * k ∧
      ∀ n, Tab r gs (cstR par price ∅) (fun I O s => SatR atPort label I O {n} s) n (T n) := by
  let f : Fin t × Fin a → Fm := fun nx => Fm.ands (2*k+1)
    ((Finset.univ.filter (fun j => atPort j = nx.1)).toList.map
      (fun j => Fm.w (if label j nx.2 then j.val else k + j.val)))
  have hb : ∀ nx, (f nx).bd (2*k+2+([] : List Gate).length) := by
    intro nx
    refine Fm.ands_bd _ _ (by omega) _ ?_
    intro g hg
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg
    show (if label j nx.2 then j.val else k + j.val) < _
    have := j.isLt
    split_ifs <;> omega
  obtain ⟨new, idx, hG', hlen, hidx⟩ := table (2*k+2) [] (good_nil _) f hb
  rw [List.nil_append] at hG' hidx
  have hfib : ∑ n : Fin t, (Finset.univ.filter (fun j => atPort j = n)).card = k := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin t))) (f := atPort) (fun j _ => Finset.mem_univ _)
    simpa using this.symm
  refine ⟨new, fun n x _ => idx (n, x), hG', ?_, ?_⟩
  · rw [hlen]
    have hsz : ∀ nx : Fin t × Fin a, (f nx).sz = (Finset.univ.filter (fun j => atPort j = nx.1)).card := by
      intro nx
      show (Fm.ands _ _).sz = _
      rw [Fm.ands_sz, List.map_map, List.length_map, Finset.length_toList]
      have hs : (Fm.sz ∘ fun j : Fin k => Fm.w (if label j nx.2 then j.val else k + j.val)) = fun _ => 0 := by
        funext j; simp [Fm.sz]
      rw [hs]
      simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]
    rw [Finset.sum_congr rfl (fun nx _ => hsz nx), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, hfib]
  · intro n x e
    have e0 : cstR par price (∅ : Finset (Fin t)) = fun _ : Fin t → Fin a => (0 : WithTop ℕ) := by
      funext s; simp [cstR]
    rw [e0]
    refine ⟨(hidx (n, x)).1, fun I O => ?_⟩
    have hv := (hidx (n, x)).2 (word I O) (word_length I O)
    rw [hv]
    show (Fm.ands _ _).ev _ = true ↔ _
    rw [Fm.ands_ev _ _ (wires_word_true [] I O)]
    have hlit : ∀ j : Fin k, (Fm.w (if label j x then j.val else k + j.val)).ev (wires [] (word I O)) = true ↔
        (if label j x then j ∈ I else j ∈ O) := by
      intro j
      show (wires [] (word I O)).getD _ false = true ↔ _
      by_cases hl : label j x = true
      · rw [if_pos hl, if_pos hl, wires_input _ _ _ (by rw [word_length]; have := j.isLt; omega)]
        exact word_x I O j
      · rw [if_neg hl, if_neg hl, wires_input _ _ _ (by rw [word_length]; have := j.isLt; omega)]
        exact word_z I O j
    constructor
    · intro h
      refine ⟨fun _ => x, rfl, ?_, by simp, bot_le⟩
      intro j hj
      have hj' : atPort j = n := by simpa using hj
      exact (hlit j).1 (h _ (List.mem_map.2 ⟨j, by simpa using hj', rfl⟩))
    · rintro ⟨s, hs, hsat, -, -⟩ g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      have hj' : atPort j = n := by simpa using hj
      have := hsat j (by simp [hj'])
      rw [hj', hs] at this
      exact (hlit j).2 this

section Tree
variable {t : ℕ}

def VV (par : Fin t → Fin t) : ℕ → Fin t → Finset (Fin t)
  | 0, j => {j}
  | d+1, j => if h : t - d - 1 < t then
      (if j = par ⟨t-d-1, h⟩ then VV par d j ∪ VV par d ⟨t-d-1, h⟩ else VV par d j)
    else VV par d j

theorem VV_succ (par : Fin t → Fin t) (d : ℕ) (c : Fin t) (hc : c.val = t - d - 1) (j : Fin t) :
    VV par (d+1) j = if j = par c then VV par d j ∪ VV par d c else VV par d j := by
  have h : t - d - 1 < t := hc ▸ c.isLt
  have e : c = ⟨t-d-1, h⟩ := Fin.ext hc
  rw [e, VV, dif_pos h]

theorem par_le (par : Fin t → Fin t) (htree : ∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i)
    (c : Fin t) : par c ≤ c := by
  rcases htree c with h | h
  · exact le_of_eq h.2
  · exact le_of_lt h

theorem par_lt (par : Fin t → Fin t) (htree : ∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i)
    (c : Fin t) (h : 0 < c.val) : par c < c := by
  rcases htree c with h' | h'
  · omega
  · exact h'

theorem VV_self (par : Fin t → Fin t) (d : ℕ) (j : Fin t) : j ∈ VV par d j := by
  induction d with
  | zero => simp [VV]
  | succ d ih =>
    rw [VV]; split_ifs
    · exact Finset.mem_union_left _ ih
    · exact ih
    · exact ih

theorem VV_mono (par : Fin t → Fin t) (d : ℕ) (j i : Fin t) (hi : i ∈ VV par d j) :
    i ∈ VV par (d+1) j := by
  rw [VV]; split_ifs
  · exact Finset.mem_union_left _ hi
  · exact hi
  · exact hi

theorem VV_ge (par : Fin t → Fin t) (htree : ∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i) (d : ℕ) :
    ∀ (i j : Fin t), i ∈ VV par d j → j ≤ i := by
  induction d with
  | zero => intro i j h; simp [VV] at h; exact le_of_eq h.symm
  | succ d ih =>
    intro i j h
    rw [VV] at h
    split_ifs at h with h1 h2
    · rcases Finset.mem_union.1 h with h | h
      · exact ih i j h
      · refine le_trans ?_ (ih i _ h)
        rw [h2]; exact par_le par htree _
    · exact ih i j h
    · exact ih i j h

theorem VV_hm (par : Fin t → Fin t) (d : ℕ) :
    ∀ (i j : Fin t), i ∈ VV par d j → i = j ∨ t - d ≤ i.val := by
  induction d with
  | zero => intro i j h; simp [VV] at h; exact Or.inl h
  | succ d ih =>
    intro i j h
    rw [VV] at h
    split_ifs at h with h1 h2
    · rcases Finset.mem_union.1 h with h | h
      · rcases ih i j h with e | e
        · exact Or.inl e
        · exact Or.inr (by omega)
      · rcases ih i _ h with e | e
        · right; rw [e]; show t - (d+1) ≤ t - d - 1; omega
        · exact Or.inr (by omega)
    · rcases ih i j h with e | e
      · exact Or.inl e
      · exact Or.inr (by omega)
    · rcases ih i j h with e | e
      · exact Or.inl e
      · exact Or.inr (by omega)

theorem VV_alive (par : Fin t → Fin t) (d : ℕ) (i j : Fin t) (h : i ∈ VV par d j)
    (hi : i.val < t - d) : i = j := by
  rcases VV_hm par d i j h with e | e
  · exact e
  · omega

theorem VV_par (par : Fin t → Fin t) (d : ℕ) :
    ∀ (i j : Fin t), i ∈ VV par d j → i ≠ j → par i ∈ VV par d j := by
  induction d with
  | zero => intro i j h hne; simp [VV] at h; exact absurd h hne
  | succ d ih =>
    intro i j h hne
    by_cases h1 : t - d - 1 < t
    · rw [VV_succ par d ⟨t-d-1, h1⟩ rfl] at h ⊢
      by_cases h2 : j = par ⟨t-d-1, h1⟩
      · rw [if_pos h2] at h ⊢
        rcases Finset.mem_union.1 h with h | h
        · exact Finset.mem_union_left _ (ih i j h hne)
        · by_cases hic : i = ⟨t-d-1, h1⟩
          · rw [hic, ← h2]; exact Finset.mem_union_left _ (VV_self par d j)
          · exact Finset.mem_union_right _ (ih i _ h hic)
      · rw [if_neg h2] at h ⊢
        exact ih i j h hne
    · rw [VV, dif_neg h1] at h ⊢
      exact ih i j h hne

theorem VV_disj (par : Fin t → Fin t) (d : ℕ) :
    ∀ (j j' : Fin t), j.val < t - d → j'.val < t - d → j ≠ j' →
      Disjoint (VV par d j) (VV par d j') := by
  induction d with
  | zero =>
    intro j j' _ _ hne
    have e1 : VV par 0 j = {j} := by simp [VV]
    have e2 : VV par 0 j' = {j'} := by simp [VV]
    rw [e1, e2]; simpa using hne
  | succ d ih =>
    intro j j' hj hj' hne
    have h : t - d - 1 < t := by omega
    have hcj : (⟨t-d-1, h⟩ : Fin t) ≠ j := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    have hcj' : (⟨t-d-1, h⟩ : Fin t) ≠ j' := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    have hca : (⟨t-d-1, h⟩ : Fin t).val < t - d := by show t - d - 1 < t - d; omega
    rw [VV_succ par d ⟨t-d-1, h⟩ rfl j, VV_succ par d ⟨t-d-1, h⟩ rfl j']
    by_cases h1 : j = par ⟨t-d-1, h⟩
    · by_cases h2 : j' = par ⟨t-d-1, h⟩
      · exact absurd (h1.trans h2.symm) hne
      · rw [if_pos h1, if_neg h2]
        exact Finset.disjoint_union_left.2 ⟨ih j j' (by omega) (by omega) hne,
          ih _ j' hca (by omega) hcj'⟩
    · by_cases h2 : j' = par ⟨t-d-1, h⟩
      · rw [if_neg h1, if_pos h2]
        exact Finset.disjoint_union_right.2 ⟨ih j j' (by omega) (by omega) hne,
          (ih _ j hca (by omega) hcj).symm⟩
      · rw [if_neg h1, if_neg h2]
        exact ih j j' (by omega) (by omega) hne

theorem VV_cover (par : Fin t → Fin t) (htree : ∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i) :
    ∀ d, d < t → ∀ i : Fin t, ∃ j : Fin t, j.val < t - d ∧ i ∈ VV par d j := by
  intro d
  induction d with
  | zero => intro _ i; exact ⟨i, by have := i.isLt; omega, VV_self par 0 i⟩
  | succ d ih =>
    intro hd i
    obtain ⟨j, hj, hi⟩ := ih (by omega) i
    have h : t - d - 1 < t := by omega
    have hpc : (par ⟨t-d-1, h⟩).val < t - d - 1 :=
      par_lt par htree ⟨t-d-1, h⟩ (by show 0 < t - d - 1; omega)
    by_cases hjc : j = ⟨t-d-1, h⟩
    · refine ⟨par ⟨t-d-1, h⟩, by omega, ?_⟩
      rw [VV_succ par d ⟨t-d-1, h⟩ rfl, if_pos rfl]
      rw [hjc] at hi
      exact Finset.mem_union_right _ hi
    · refine ⟨j, ?_, VV_mono par d j i hi⟩
      have : j.val ≠ t - d - 1 := fun e => hjc (Fin.ext e)
      omega

theorem VV_child (par : Fin t → Fin t) (htree : ∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i) :
    ∀ d, d < t → ∀ (i j : Fin t), t - d ≤ i.val → j.val < t - d →
      par i ∈ VV par d j → i ∈ VV par d j := by
  intro d
  induction d with
  | zero => intro _ i j hi; have := i.isLt; omega
  | succ d ih =>
    intro hd i j hi hj hp
    have h : t - d - 1 < t := by omega
    have hpc : (par ⟨t-d-1, h⟩).val < t - d - 1 :=
      par_lt par htree ⟨t-d-1, h⟩ (by show 0 < t - d - 1; omega)
    by_cases hic : i = ⟨t-d-1, h⟩
    · rw [hic] at hp
      have hpj : par ⟨t-d-1, h⟩ = j := VV_alive par (d+1) _ j hp (by omega)
      rw [VV_succ par d ⟨t-d-1, h⟩ rfl, if_pos hpj.symm, hic]
      exact Finset.mem_union_right _ (VV_self par d _)
    · have hi' : t - d ≤ i.val := by
        have : i.val ≠ t - d - 1 := fun e => hic (Fin.ext e)
        omega
      rw [VV_succ par d ⟨t-d-1, h⟩ rfl] at hp ⊢
      by_cases h1 : j = par ⟨t-d-1, h⟩
      · rw [if_pos h1] at hp ⊢
        rcases Finset.mem_union.1 hp with hp | hp
        · exact Finset.mem_union_left _ (ih (by omega) i j hi' (by omega) hp)
        · exact Finset.mem_union_right _
            (ih (by omega) i _ hi' (by show t - d - 1 < t - d; omega) hp)
      · rw [if_neg h1] at hp ⊢
        exact ih (by omega) i j hi' (by omega) hp

end Tree

theorem up_pass {t a k : ℕ} (r : ℕ) (par : Fin t → Fin t)
    (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool)
    (htree : ∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i) :
    ∀ d, d < t → ∃ (gs : List Gate) (TT : ℕ → Fin t → Fin a → Fin (r+1) → ℕ),
      Good (2*k+2) gs ∧
      gs.length ≤ a*k + d*(a*a*(r+1) + 2*a*(r+1)*(r+1)) ∧
      ∀ d', d' ≤ d → ∀ j : Fin t, j.val < t - d' →
        Tab r gs (cstR par price ((VV par d' j).erase j))
          (fun I O s => SatR atPort label I O (VV par d' j) s) j (TT d' j) := by
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨gs, T, hG, hl, hT⟩ := tab_ports_all r par price atPort label
    refine ⟨gs, fun _ => T, hG, by simpa using hl, ?_⟩
    intro d' hd' j _
    have e : d' = 0 := by omega
    subst e
    have e2 : VV par 0 j = {j} := by simp [VV]
    have e1 : ({j} : Finset (Fin t)).erase j = ∅ := by simp
    rw [e2, e1]
    exact hT j
  | succ d ih =>
    intro hd
    obtain ⟨gs, TT, hG, hl, hT⟩ := ih (by omega)
    have h : t - d - 1 < t := by omega
    obtain ⟨c, hc⟩ : ∃ c : Fin t, c = ⟨t-d-1, h⟩ := ⟨_, rfl⟩
    have hcv : c.val = t - d - 1 := by rw [hc]
    have hpc : par c < c := par_lt par htree c (by omega)
    have hpv : (par c).val < c.val := hpc
    have hcV : c ∈ VV par d c := VV_self par d c
    have hpV : par c ∉ VV par d c := fun hm =>
      absurd hpc (not_lt.2 (VV_ge par htree d _ _ hm))
    have hdis : Disjoint (VV par d (par c)) (VV par d c) :=
      VV_disj par d _ _ (by omega) (by omega) (ne_of_lt hpc)
    obtain ⟨new, Tn, hG', hl', hTn⟩ := up_step r gs hG par price atPort label
      ((VV par d (par c)).erase (par c)) (VV par d (par c)) ((VV par d c).erase c) (VV par d c)
      (par c) c rfl hcV hpV
      (fun i hi => ⟨Finset.mem_of_mem_erase hi,
        VV_par par d i c (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi),
        Finset.ne_of_mem_erase hi⟩)
      (fun i hi => ⟨Finset.disjoint_left.1 hdis (Finset.mem_of_mem_erase hi),
        Finset.disjoint_left.1 hdis
          (VV_par par d i _ (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))⟩)
      (fun i hi => Finset.disjoint_left.1 hdis hi)
      (TT d (par c)) (TT d c) (hT d le_rfl (par c) (by omega)) (hT d le_rfl c (by omega))
    have eE : (VV par d (par c)).erase (par c) ∪ insert c ((VV par d c).erase c) =
        (VV par d (par c) ∪ VV par d c).erase (par c) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | h3 | ⟨h1, h2⟩)
        · exact ⟨h1, Or.inl h2⟩
        · rw [h3]; exact ⟨ne_of_gt hpc, Or.inr hcV⟩
        · refine ⟨fun e => ?_, Or.inr h2⟩
          rw [e] at h2; exact hpV h2
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · by_cases hic : i = c
          · exact Or.inr (Or.inl hic)
          · exact Or.inr (Or.inr ⟨hic, h2⟩)
    rw [eE] at hTn
    have eV : VV par (d+1) (par c) = VV par d (par c) ∪ VV par d c := by
      rw [VV_succ par d c hcv, if_pos rfl]
    refine ⟨gs ++ new, Function.update TT (d+1) (Function.update (TT d) (par c) Tn), hG', ?_, ?_⟩
    · rw [List.length_append, show (d+1) * (a*a*(r+1) + 2*a*(r+1)*(r+1)) =
        d * (a*a*(r+1) + 2*a*(r+1)*(r+1)) + (a*a*(r+1) + 2*a*(r+1)*(r+1)) from Nat.succ_mul _ _]
      omega
    · intro d' hd' j hj
      by_cases e : d' = d+1
      · subst e
        rw [Function.update_self]
        by_cases ej : j = par c
        · subst ej
          rw [Function.update_self, eV]; exact hTn
        · rw [Function.update_of_ne ej, VV_succ par d c hcv, if_neg ej]
          exact tab_ext r gs new _ _ j _ (hT d le_rfl j (by omega))
      · rw [Function.update_of_ne e]
        exact tab_ext r gs new _ _ j _ (hT d' (by omega) j hj)

open Classical in
theorem tab_const {t a k : ℕ} (r : ℕ) (gs : List Gate) (c : (Fin t → Fin a) → WithTop ℕ)
    (P : Finset (Fin k) → Finset (Fin k) → (Fin t → Fin a) → Prop) (hP : ∀ I O s, P I O s)
    (n : Fin t) : ∃ T : Fin a → Fin (r+1) → ℕ, Tab r gs c P n T := by
  refine ⟨fun x e => if Ent c (fun _ => True) n x e.val then 2*k+1 else 2*k, ?_⟩
  intro x e
  have hE : ∀ I O, Ent c (P I O) n x e.val ↔ Ent c (fun _ => True) n x e.val := by
    intro I O
    constructor
    · rintro ⟨s, h1, -, h3, h4⟩; exact ⟨s, h1, trivial, h3, h4⟩
    · rintro ⟨s, h1, -, h3, h4⟩; exact ⟨s, h1, hP I O s, h3, h4⟩
  try dsimp only
  by_cases h : Ent c (fun _ => True) n x e.val
  · rw [if_pos h]
    refine ⟨by omega, fun I O => ?_⟩
    rw [wires_word_true]
    exact ⟨fun _ => (hE I O).2 h, fun _ => rfl⟩
  · rw [if_neg h]
    refine ⟨by omega, fun I O => ?_⟩
    rw [wires_word_false]
    exact ⟨fun hh => by simp at hh, fun hh => absurd ((hE I O).1 hh) h⟩

theorem down_step {t a k : ℕ} (r : ℕ) (gs : List Gate) (hG : Good (2*k+2) gs)
    (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool)
    (Vp Vc : Finset (Fin t)) (p c : Fin t) (hpc : par c = p)
    (hcV : c ∈ Vc) (hpV : p ∉ Vc) (hcp : c ∉ Vp) (hdis : Disjoint Vp Vc)
    (hclp : ∀ i ∈ Vp, i ≠ p → par i ∈ Vp) (hclc : ∀ i ∈ Vc, i ≠ c → par i ∈ Vc)
    (hF1 : par p ∉ Vp ∨ par p = p) (hF1' : par p ∉ Vc)
    (hF2 : ∀ i, i ∉ Vp → i ∉ Vc → (par i ∉ Vp ∨ par i = p) ∧ par i ∉ Vc)
    (D Tp Tc : Fin a → Fin (r+1) → ℕ)
    (hD : Tab r gs (cstR par price (insert p (Finset.univ \ (Vp ∪ Vc))))
      (fun I O s => SatR atPort label I O (Finset.univ \ (Vp ∪ Vc)) s) p D)
    (hP : Tab r gs (cstR par price (Vp.erase p)) (fun I O s => SatR atPort label I O Vp s) p Tp)
    (hU : Tab r gs (cstR par price (Vc.erase c)) (fun I O s => SatR atPort label I O Vc s) c Tc) :
    ∃ (new : List Gate) (Oc Dp : Fin a → Fin (r+1) → ℕ), Good (2*k+2) (gs ++ new) ∧
      new.length ≤ 2*(a*a*(r+1)) + 2*(2*a*(r+1)*(r+1)) ∧
      Tab r (gs ++ new) (cstR par price (insert c (Finset.univ \ Vc)))
        (fun I O s => SatR atPort label I O (Finset.univ \ Vc) s) c Oc ∧
      Tab r (gs ++ new) (cstR par price (insert p (Finset.univ \ Vp)))
        (fun I O s => SatR atPort label I O (Finset.univ \ Vp) s) p Dp := by
  have hcne : c ≠ p := fun e => hpV (e ▸ hcV)
  have hd1 : Disjoint (insert p (Finset.univ \ (Vp ∪ Vc))) (Vp.erase p) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase] at h1 h2
    tauto
  have hd2 : Disjoint (insert p (Finset.univ \ (Vp ∪ Vc))) Vc := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at h1
    have hpi : i = p → i ∉ Vc := fun h => h ▸ hpV
    tauto
  have s1 : insert p (Finset.univ \ (Vp ∪ Vc)) ∪ Vp.erase p = Finset.univ \ Vc := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase]
    have hdi : i ∈ Vp → i ∉ Vc := fun h => Finset.disjoint_left.1 hdis h
    have hpi : i = p → i ∉ Vc := fun h => h ▸ hpV
    tauto
  have s2 : (Finset.univ \ (Vp ∪ Vc)) ∪ Vp = Finset.univ \ Vc := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have hdi : i ∈ Vp → i ∉ Vc := fun h => Finset.disjoint_left.1 hdis h
    tauto
  have s3 : insert p (Finset.univ \ (Vp ∪ Vc)) ∪ Vc = insert p (Finset.univ \ Vp) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have hdi : i ∈ Vp → i ∉ Vc := fun h => Finset.disjoint_left.1 hdis h
    tauto
  have s4 : (Finset.univ \ (Vp ∪ Vc)) ∪ Vc = Finset.univ \ Vp := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have hdi : i ∈ Vp → i ∉ Vc := fun h => Finset.disjoint_left.1 hdis h
    tauto
  have hW : ∀ i ∈ Finset.univ \ (Vp ∪ Vc), i ∉ Vp ∧ i ∉ Vc := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    tauto
  obtain ⟨n1, R, hG1, hl1, hR⟩ := tab_join r gs hG
    (cstR par price (insert p (Finset.univ \ (Vp ∪ Vc)))) (cstR par price (Vp.erase p))
    (fun I O s => SatR atPort label I O (Finset.univ \ (Vp ∪ Vc)) s)
    (fun I O s => SatR atPort label I O Vp s) p D Tp hD hP
    (fun I O s1 s2 h => glueH par price atPort label (insert p (Finset.univ \ (Vp ∪ Vc)))
      (Finset.univ \ (Vp ∪ Vc)) (Vp.erase p) Vp Vp p
      (fun i hi => by
        rcases Finset.mem_insert.1 hi with e | hi
        · rw [e]; exact ⟨Or.inr rfl, hF1⟩
        · exact ⟨Or.inl (hW i hi).1, (hF2 i (hW i hi).1 (hW i hi).2).1⟩)
      (fun i hi => Or.inl (hW i hi).1)
      (fun i hi => ⟨Or.inl (Finset.mem_of_mem_erase hi),
        Or.inl (hclp i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))⟩)
      (fun i hi => Or.inl hi) I O s1 s2 h)
  have eR1 : (fun s : Fin t → Fin a => cstR par price (insert p (Finset.univ \ (Vp ∪ Vc))) s +
      cstR par price (Vp.erase p) s) = cstR par price (Finset.univ \ Vc) := by
    funext s; rw [← cstR_union par price _ _ hd1 s, s1]
  have eR2 : (fun (I O : Finset (Fin k)) (s : Fin t → Fin a) =>
      SatR atPort label I O (Finset.univ \ (Vp ∪ Vc)) s ∧ SatR atPort label I O Vp s) =
      (fun I O s => SatR atPort label I O (Finset.univ \ Vc) s) := by
    funext I O s; rw [← SatR_union, s2]
  rw [eR1, eR2] at hR
  have hnc : ∀ i ∈ Finset.univ \ Vc, i ≠ c ∧ par i ≠ c := by
    intro i hi
    have hi' : i ∉ Vc := by simpa using hi
    refine ⟨fun e => hi' (e ▸ hcV), fun e => ?_⟩
    by_cases hip : i ∈ Vp
    · by_cases hpp : i = p
      · rw [hpp] at e; exact hF1' (e ▸ hcV)
      · exact hcp (e ▸ hclp i hip hpp)
    · exact (hF2 i hip hi').2 (e ▸ hcV)
  obtain ⟨n2, Oc, hG2, hl2, hOc⟩ := tab_cross r (gs ++ n1) hG1 (cstR par price (Finset.univ \ Vc))
    (fun I O s => SatR atPort label I O (Finset.univ \ Vc) s) p c (fun x y => price c x y) R hR
    (fun I O s y => crossH par price atPort label (Finset.univ \ Vc) (Finset.univ \ Vc) p c
      (Ne.symm hcne) hnc (fun i hi => (hnc i hi).1) I O s y)
  have eO : (fun s : Fin t → Fin a => (fun x y => price c x y) (s p) (s c) +
      cstR par price (Finset.univ \ Vc) s) = cstR par price (insert c (Finset.univ \ Vc)) := by
    funext s
    rw [cstR_insert par price _ c (by simpa using hcV) s, hpc]
  rw [eO] at hOc
  obtain ⟨n3, Ux, hG3, hl3, hUx⟩ := tab_cross r (gs ++ n1 ++ n2) hG2 (cstR par price (Vc.erase c))
    (fun I O s => SatR atPort label I O Vc s) c p (fun y x => price c x y) Tc
    (tab_ext r (gs ++ n1) n2 _ _ c Tc (tab_ext r gs n1 _ _ c Tc hU))
    (fun I O s y => crossH par price atPort label (Vc.erase c) Vc c p hcne
      (fun i hi => ⟨fun e => hpV (e ▸ Finset.mem_of_mem_erase hi),
        fun e => hpV (e ▸ hclc i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))⟩)
      (fun i hi e => hpV (e ▸ hi)) I O s y)
  have eU : (fun s : Fin t → Fin a => (fun y x => price c x y) (s c) (s p) +
      cstR par price (Vc.erase c) s) = cstR par price Vc := by
    funext s
    have := cstR_insert par price (Vc.erase c) c (by simp) s
    rw [Finset.insert_erase hcV, hpc] at this
    exact this.symm
  rw [eU] at hUx
  obtain ⟨n4, Dp, hG4, hl4, hDp⟩ := tab_join r (gs ++ n1 ++ n2 ++ n3) hG3
    (cstR par price (insert p (Finset.univ \ (Vp ∪ Vc)))) (cstR par price Vc)
    (fun I O s => SatR atPort label I O (Finset.univ \ (Vp ∪ Vc)) s)
    (fun I O s => SatR atPort label I O Vc s) p D Ux
    (tab_ext r (gs ++ n1 ++ n2) n3 _ _ p D (tab_ext r (gs ++ n1) n2 _ _ p D
      (tab_ext r gs n1 _ _ p D hD))) hUx
    (fun I O s1 s2 h => glueH par price atPort label (insert p (Finset.univ \ (Vp ∪ Vc)))
      (Finset.univ \ (Vp ∪ Vc)) Vc Vc Vc p
      (fun i hi => by
        rcases Finset.mem_insert.1 hi with e | hi
        · rw [e]; exact ⟨Or.inl hpV, Or.inl hF1'⟩
        · exact ⟨Or.inl (hW i hi).2, Or.inl (hF2 i (hW i hi).1 (hW i hi).2).2⟩)
      (fun i hi => Or.inl (hW i hi).2)
      (fun i hi => ⟨Or.inl hi, by
        by_cases hic : i = c
        · rw [hic]; exact Or.inr hpc
        · exact Or.inl (hclc i hi hic)⟩)
      (fun i hi => Or.inl hi) I O s1 s2 h)
  have eD1 : (fun s : Fin t → Fin a => cstR par price (insert p (Finset.univ \ (Vp ∪ Vc))) s +
      cstR par price Vc s) = cstR par price (insert p (Finset.univ \ Vp)) := by
    funext s; rw [← cstR_union par price _ _ hd2 s, s3]
  have eD2 : (fun (I O : Finset (Fin k)) (s : Fin t → Fin a) =>
      SatR atPort label I O (Finset.univ \ (Vp ∪ Vc)) s ∧ SatR atPort label I O Vc s) =
      (fun I O s => SatR atPort label I O (Finset.univ \ Vp) s) := by
    funext I O s; rw [← SatR_union, s4]
  rw [eD1, eD2] at hDp
  have eL : gs ++ (n1 ++ n2 ++ n3 ++ n4) = gs ++ n1 ++ n2 ++ n3 ++ n4 := by simp
  refine ⟨n1 ++ n2 ++ n3 ++ n4, Oc, Dp, by rw [eL]; exact hG4, by simp; omega, ?_, ?_⟩
  · rw [eL]
    exact tab_ext r (gs ++ n1 ++ n2 ++ n3) n4 _ _ c Oc (tab_ext r (gs ++ n1 ++ n2) n3 _ _ c Oc hOc)
  · rw [eL]; exact hDp

theorem down_pass {t a k : ℕ} (r : ℕ) (gs0 : List Gate) (hG0 : Good (2*k+2) gs0)
    (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool)
    (htree : ∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i)
    (TT : ℕ → Fin t → Fin a → Fin (r+1) → ℕ)
    (hT : ∀ d', d' ≤ t - 1 → ∀ j : Fin t, j.val < t - d' →
        Tab r gs0 (cstR par price ((VV par d' j).erase j))
          (fun I O s => SatR atPort label I O (VV par d' j) s) j (TT d' j)) :
    ∀ e d, d + e = t - 1 → 0 < t →
      ∃ (new : List Gate) (Dn : Fin t → Fin a → Fin (r+1) → ℕ), Good (2*k+2) (gs0 ++ new) ∧
        new.length ≤ e*(2*(a*a*(r+1)) + 2*(2*a*(r+1)*(r+1))) ∧
        ∀ j : Fin t, j.val < t - d →
          Tab r (gs0 ++ new) (cstR par price (insert j (Finset.univ \ VV par d j)))
            (fun I O s => SatR atPort label I O (Finset.univ \ VV par d j) s) j (Dn j) := by
  intro e
  induction e with
  | zero =>
    intro d hde ht
    have hd : d = t - 1 := by omega
    subst hd
    have hex : ∀ j : Fin t, ∃ T : Fin a → Fin (r+1) → ℕ, j.val < t - (t - 1) →
        Tab r gs0 (cstR par price (insert j (Finset.univ \ VV par (t-1) j)))
          (fun I O s => SatR atPort label I O (Finset.univ \ VV par (t-1) j) s) j T := by
      intro j
      by_cases hj : j.val < t - (t - 1)
      · have hV : VV par (t-1) j = Finset.univ := by
          ext i
          obtain ⟨j', hj', hi⟩ := VV_cover par htree (t-1) (by omega) i
          have : j' = j := Fin.ext (by omega)
          rw [this] at hi
          simp [hi]
        obtain ⟨T, hT'⟩ := tab_const r gs0 (cstR par price (insert j (Finset.univ \ VV par (t-1) j)))
          (fun I O s => SatR atPort label I O (Finset.univ \ VV par (t-1) j) s)
          (fun I O s q hq => by rw [hV] at hq; simp at hq) j
        exact ⟨T, fun _ => hT'⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h hj⟩
    choose Dn hDn using hex
    refine ⟨[], Dn, by simpa using hG0, by simp, fun j hj => ?_⟩
    rw [List.append_nil]; exact hDn j hj
  | succ e ih =>
    intro d hde ht
    obtain ⟨new1, Dn, hG1, hl1, hDn⟩ := ih (d+1) (by omega) ht
    have h : t - d - 1 < t := by omega
    obtain ⟨c, hc⟩ : ∃ c : Fin t, c = ⟨t-d-1, h⟩ := ⟨_, rfl⟩
    have hcv : c.val = t - d - 1 := by rw [hc]
    have hpc : par c < c := par_lt par htree c (by omega)
    have hpv : (par c).val < c.val := hpc
    have hcV : c ∈ VV par d c := VV_self par d c
    have hpV : par c ∉ VV par d c := fun hm =>
      absurd hpc (not_lt.2 (VV_ge par htree d _ _ hm))
    have hdis : Disjoint (VV par d (par c)) (VV par d c) :=
      VV_disj par d _ _ (by omega) (by omega) (ne_of_lt hpc)
    have hF1 : par (par c) ∉ VV par d (par c) ∨ par (par c) = par c := by
      by_cases hpp : par (par c) = par c
      · exact Or.inr hpp
      · exact Or.inl (fun hm => hpp (le_antisymm (par_le par htree _) (VV_ge par htree d _ _ hm)))
    have hF1' : par (par c) ∉ VV par d c := fun hm => by
      have h1 : c ≤ par (par c) := VV_ge par htree d _ _ hm
      have h2 : par (par c) ≤ par c := par_le par htree _
      exact absurd hpc (not_lt.2 (le_trans h1 h2))
    have hF2 : ∀ i, i ∉ VV par d (par c) → i ∉ VV par d c →
        (par i ∉ VV par d (par c) ∨ par i = par c) ∧ par i ∉ VV par d c := by
      intro i hip hic
      obtain ⟨j, hj, hij⟩ := VV_cover par htree d (by omega) i
      have hjp : j ≠ par c := fun e => hip (e ▸ hij)
      have hjc : j ≠ c := fun e => hic (e ▸ hij)
      have hic' : i ≠ c := fun e => hic (e ▸ hcV)
      by_cases hi : i = j
      · have hia : i.val < t - d := by rw [hi]; exact hj
        have hpi : (par i).val ≤ i.val := par_le par htree i
        refine ⟨?_, fun hm => ?_⟩
        · by_cases hm : par i ∈ VV par d (par c)
          · exact Or.inr (VV_alive par d _ _ hm (by omega))
          · exact Or.inl hm
        · have e1 : par i = c := VV_alive par d _ _ hm (by omega)
          have h3 : c.val ≤ i.val := by rw [← e1]; exact hpi
          have h4 : i.val ≠ c.val := fun e => hic' (Fin.ext e)
          omega
      · have hpar := VV_par par d i j hij hi
        exact ⟨Or.inl (fun hm => Finset.disjoint_left.1
            (VV_disj par d _ _ (by omega) hj (Ne.symm hjp)) hm hpar),
          fun hm => Finset.disjoint_left.1
            (VV_disj par d _ _ (by omega) hj (Ne.symm hjc)) hm hpar⟩
    have eV : VV par (d+1) (par c) = VV par d (par c) ∪ VV par d c := by
      rw [VV_succ par d c hcv, if_pos rfl]
    have hD := hDn (par c) (by omega)
    rw [eV] at hD
    obtain ⟨n, Oc, Dp, hG2, hl2, hOc, hDp⟩ := down_step r (gs0 ++ new1) hG1 par price atPort label
      (VV par d (par c)) (VV par d c) (par c) c rfl hcV hpV
      (Finset.disjoint_right.1 hdis hcV) hdis
      (fun i hi hne => VV_par par d i _ hi hne) (fun i hi hne => VV_par par d i _ hi hne)
      hF1 hF1' hF2 (Dn (par c)) (TT d (par c)) (TT d c) hD
      (tab_ext r gs0 new1 _ _ _ _ (hT d (by omega) (par c) (by omega)))
      (tab_ext r gs0 new1 _ _ _ _ (hT d (by omega) c (by omega)))
    refine ⟨new1 ++ n, Function.update (Function.update Dn c Oc) (par c) Dp,
      by rw [← List.append_assoc]; exact hG2, ?_, ?_⟩
    · rw [List.length_append, show (e+1) * (2*(a*a*(r+1)) + 2*(2*a*(r+1)*(r+1))) =
        e * (2*(a*a*(r+1)) + 2*(2*a*(r+1)*(r+1))) + (2*(a*a*(r+1)) + 2*(2*a*(r+1)*(r+1)))
        from Nat.succ_mul _ _]
      omega
    · intro j hj
      rw [← List.append_assoc]
      by_cases ej : j = par c
      · subst ej
        rw [Function.update_self]; exact hDp
      · rw [Function.update_of_ne ej]
        by_cases ec : j = c
        · subst ec
          rw [Function.update_self]; exact hOc
        · rw [Function.update_of_ne ec]
          have hjv : j.val ≠ c.val := fun e => ec (Fin.ext e)
          have := hDn j (by omega)
          rw [VV_succ par d c hcv, if_neg ej] at this
          exact tab_ext r (gs0 ++ new1) n _ _ j _ this

theorem tab_joinF {t a k : ℕ} (r : ℕ) (gs : List Gate) (hG : Good (2*k+2) gs)
    (c1 c2 : Fin t → (Fin t → Fin a) → WithTop ℕ)
    (P1 P2 : Fin t → Finset (Fin k) → Finset (Fin k) → (Fin t → Fin a) → Prop)
    (T1 T2 : Fin t → Fin a → Fin (r+1) → ℕ)
    (h1 : ∀ j, Tab r gs (c1 j) (P1 j) j (T1 j)) (h2 : ∀ j, Tab r gs (c2 j) (P2 j) j (T2 j))
    (H : ∀ (j : Fin t) (I O : Finset (Fin k)) (s1 s2 : Fin t → Fin a), s1 j = s2 j →
      ∃ g : Fin t → Fin a, g j = s1 j ∧ c1 j g = c1 j s1 ∧ c2 j g = c2 j s2 ∧
        (P1 j I O s1 → P1 j I O g) ∧ (P2 j I O s2 → P2 j I O g)) :
    ∃ (new : List Gate) (T : Fin t → Fin a → Fin (r+1) → ℕ), Good (2*k+2) (gs ++ new) ∧
      new.length ≤ t*(2*a*(r+1)*(r+1)) ∧
      ∀ j, Tab r (gs ++ new) (fun s => c1 j s + c2 j s)
        (fun I O s => P1 j I O s ∧ P2 j I O s) j (T j) := by
  let L : Fin (r+1) → List (Fin (r+1)) := fun e =>
    (List.finRange (r+1)).filter (fun e1 => decide (e1.val ≤ e.val))
  let f : Fin t × Fin a × Fin (r+1) → Fm := fun xe => Fm.ors (2*k)
    ((L xe.2.2).map (fun e1 => Fm.and (Fm.w (T1 xe.1 xe.2.1 e1))
      (Fm.w (T2 xe.1 xe.2.1 ⟨xe.2.2.val - e1.val, by have := xe.2.2.isLt; omega⟩))))
  have hb : ∀ xe, (f xe).bd (2*k+2+gs.length) := by
    intro xe
    refine Fm.ors_bd _ _ (by omega) _ ?_
    intro g hg
    obtain ⟨e1, -, rfl⟩ := List.mem_map.1 hg
    exact ⟨(h1 _ _ _).1, (h2 _ _ _).1⟩
  obtain ⟨new, idx, hG', hlen, hidx⟩ := table (2*k+2) gs hG f hb
  refine ⟨new, fun j x e => idx (j, x, e), hG', ?_, ?_⟩
  · rw [hlen]
    have hsz : ∀ xe, (f xe).sz ≤ 2*(r+1) := by
      intro xe
      show (Fm.ors _ _).sz ≤ _
      rw [Fm.ors_sz, List.map_map, List.length_map]
      have hl : (L xe.2.2).length ≤ r+1 := by
        have := List.length_filter_le (fun e1 : Fin (r+1) => decide (e1.val ≤ xe.2.2.val))
          (List.finRange (r+1))
        simpa [L] using this
      have hs : ((L xe.2.2).map (Fm.sz ∘ fun e1 => Fm.and (Fm.w (T1 xe.1 xe.2.1 e1))
          (Fm.w (T2 xe.1 xe.2.1 ⟨xe.2.2.val - e1.val, by have := xe.2.2.isLt; omega⟩)))).sum
          = (L xe.2.2).length := by
        have : (Fm.sz ∘ fun e1 : Fin (r+1) => Fm.and (Fm.w (T1 xe.1 xe.2.1 e1))
          (Fm.w (T2 xe.1 xe.2.1 ⟨xe.2.2.val - e1.val, by have := xe.2.2.isLt; omega⟩))) =
            fun _ => 1 := by
          funext e1; simp [Fm.sz]
        rw [this]; simp
      rw [hs]; omega
    calc ∑ xe, (f xe).sz ≤ ∑ _xe : Fin t × Fin a × Fin (r+1), 2*(r+1) :=
          Finset.sum_le_sum (fun xe _ => hsz xe)
      _ = t*(2*a*(r+1)*(r+1)) := by simp; ring
  · intro j x e
    refine ⟨(hidx (j, x, e)).1, fun I O => ?_⟩
    rw [(hidx (j, x, e)).2 (word I O) (word_length I O)]
    show (Fm.ors _ _).ev _ = true ↔ _
    rw [Fm.ors_ev _ _ (wires_word_false gs I O),
      (joinB (c1 j) (c2 j) (P1 j I O) (P2 j I O) j (H j I O)).2 x e.val]
    constructor
    · rintro ⟨g, hg, hv⟩
      obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 hg
      have he1' : e1.val ≤ e.val := by simpa [L] using he1
      simp only [Fm.ev, Bool.and_eq_true] at hv
      refine ⟨e1.val, e.val - e1.val, by omega, ((h1 j x e1).2 I O).1 hv.1, ?_⟩
      exact ((h2 j x _).2 I O).1 hv.2
    · rintro ⟨e1, e2, he, q1, q2⟩
      have hlt : e1 < r+1 := by have := e.isLt; omega
      refine ⟨_, List.mem_map.2 ⟨⟨e1, hlt⟩, List.mem_filter.2 ⟨List.mem_finRange _,
        decide_eq_true (show e1 ≤ e.val by omega)⟩, rfl⟩, ?_⟩
      simp only [Fm.ev, Bool.and_eq_true]
      refine ⟨((h1 j x ⟨e1, hlt⟩).2 I O).2 q1, ((h2 j x _).2 I O).2 ?_⟩
      exact Ent_mono (c2 j) (P2 j I O) j x e2 _ (by show e2 ≤ e.val - e1; omega) q2

open Classical in
theorem tab_fin {t a k : ℕ} {ι : Type} [Fintype ι] (r K : ℕ) (gs : List Gate)
    (hG : Good (2*k+2) gs)
    (par : Fin t → Fin t) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (atPort : Fin k → Fin t) (label : Fin k → Fin a → Bool)
    (hK : ∀ s : Fin t → Fin a, (K : WithTop ℕ) ≤ ∑ i, price i (s (par i)) (s i))
    (n : ι → Fin t) (Q : ι → Fin a → Prop) (T : ι → Fin a → Fin (r+1) → ℕ)
    (h0 : ∀ u, Tab r gs (cstR par price Finset.univ)
      (fun I O s => SatR atPort label I O Finset.univ s) (n u) (T u)) :
    ∃ (new : List Gate) (o : ι → Fin (r+1) → ℕ), Good (2*k+2) (gs ++ new) ∧
      new.length ≤ Fintype.card ι * (a*(r+1)*(r+1)) ∧
      (∀ u h, o u h < 2*k+2+(gs ++ new).length) ∧
      ∀ (I O : Finset (Fin k)) (u : ι) (h : Fin (r+1)),
        ((wires (gs ++ new) (word I O)).getD (o u h) false = true ↔
          ∃ s : Fin t → Fin a, (∑ i, price i (s (par i)) (s i) ≤ ((K+h.val : ℕ) : WithTop ℕ) ∧
            ∀ j, if label j (s (atPort j)) then j ∈ I else j ∈ O) ∧ Q u (s (n u))) := by
  let c : (Fin t → Fin a) → WithTop ℕ := cstR par price Finset.univ
  have hcost : ∀ s : Fin t → Fin a, ∑ i, price i (s (par i)) (s i) = c s := fun s => rfl
  let cond : ι × Fin (r+1) → Fin a × Fin (r+1) → Prop := fun uh xe =>
    Q uh.1 xe.1 ∧
      mu c (n uh.1) xe.1 + (xe.2.val : WithTop ℕ) ≤ ((K+uh.2.val : ℕ) : WithTop ℕ)
  let f : ι × Fin (r+1) → Fm := fun uh => Fm.ors (2*k)
    ((Finset.univ.filter (fun xe => cond uh xe)).toList.map (fun xe => Fm.w (T uh.1 xe.1 xe.2)))
  have hb : ∀ uh, (f uh).bd (2*k+2+gs.length) := by
    intro uh
    refine Fm.ors_bd _ _ (by omega) _ ?_
    intro g hg
    obtain ⟨xe, -, rfl⟩ := List.mem_map.1 hg
    exact (h0 _ _ _).1
  obtain ⟨new, idx, hG', hlen, hidx⟩ := table (2*k+2) gs hG f hb
  refine ⟨new, fun u h => idx (u, h), hG', ?_, fun u h => (hidx (u, h)).1, ?_⟩
  · rw [hlen]
    have hsz : ∀ uh, (f uh).sz ≤ a*(r+1) := by
      intro uh
      show (Fm.ors _ _).sz ≤ _
      rw [Fm.ors_sz, List.map_map, List.length_map, Finset.length_toList]
      have hs : (Fm.sz ∘ fun xe : Fin a × Fin (r+1) => Fm.w (T uh.1 xe.1 xe.2)) = fun _ => 0 := by
        funext x; simp [Fm.sz]
      rw [hs]
      have hc : (Finset.univ.filter (fun xe => cond uh xe)).card ≤ a*(r+1) := by
        have := Finset.card_le_univ (Finset.univ.filter (fun xe => cond uh xe))
        simpa using this
      simp only [List.map_const', List.sum_replicate, smul_zero, zero_add]
      exact hc
    calc ∑ uh, (f uh).sz ≤ ∑ _uh : ι × Fin (r+1), a*(r+1) :=
          Finset.sum_le_sum (fun uh _ => hsz uh)
      _ = Fintype.card ι * (a*(r+1)*(r+1)) := by simp; ring
  · intro I O u h
    rw [(hidx (u, h)).2 (word I O) (word_length I O)]
    show (Fm.ors _ _).ev _ = true ↔ _
    rw [Fm.ors_ev _ _ (wires_word_false gs I O)]
    constructor
    · rintro ⟨g, hg, hv⟩
      obtain ⟨xe, hxe, rfl⟩ := List.mem_map.1 hg
      have hc : cond (u, h) xe := by simpa using hxe
      obtain ⟨s, hs, hsat, hfin, hle⟩ := ((h0 u xe.1 xe.2).2 I O).1 hv
      refine ⟨s, ⟨?_, (SatR_univ atPort label I O s).1 hsat⟩, ?_⟩
      · rw [hcost s]; exact le_trans hle hc.2
      · rw [hs]; exact hc.1
    · rintro ⟨s, ⟨hle, hsat⟩, hq⟩
      rw [hcost s, natCast_some] at hle
      have f1 : c s ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      have m1 := mu_le c (n u) (s (n u)) s rfl
      have g1 : mu c (n u) (s (n u)) ≠ ⊤ := fun hh => f1 (top_le_iff.1 (hh ▸ m1))
      obtain ⟨s', hs', hatt⟩ := mu_attained c (n u) (s (n u))
      have hK' := hK s'
      rw [hcost s', hatt] at hK'
      obtain ⟨A, hA⟩ := WithTop.ne_top_iff_exists.1 f1
      obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.1 g1
      rw [← hA, ← hM] at m1
      rw [← hA, WithTop.coe_le_coe] at hle
      rw [← hM, natCast_some, WithTop.coe_le_coe] at hK'
      have m1' : M ≤ A := WithTop.coe_le_coe.1 m1
      have hlt : A - M < r+1 := by have := h.isLt; omega
      have hE : Ent c (SatR atPort label I O Finset.univ) (n u) (s (n u)) (A - M) := by
        refine ⟨s, rfl, (SatR_univ atPort label I O s).2 hsat, ?_, ?_⟩
        · rw [← hA]; exact WithTop.coe_lt_top _
        · rw [← hA, ← hM, natCast_some, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
      have hc : cond (u, h) (s (n u), ⟨A - M, hlt⟩) := by
        refine ⟨hq, ?_⟩
        show mu c (n u) (s (n u)) + ((A - M : ℕ) : WithTop ℕ) ≤ _
        rw [← hM, natCast_some, natCast_some, ← WithTop.coe_add, WithTop.coe_le_coe]
        show M + (A - M) ≤ K + h.val
        omega
      refine ⟨_, List.mem_map.2 ⟨(s (n u), ⟨A - M, hlt⟩), by simpa using hc, rfl⟩, ?_⟩
      exact ((h0 u (s (n u)) ⟨A - M, hlt⟩).2 I O).2 hE

theorem core (t a k K r : ℕ) (par : Fin t → Fin t) (atPort : Fin k → Fin t)
    (label : Fin k → Fin a → Bool) (price : Fin t → Fin a → Fin a → WithTop ℕ)
    (ht : 0 < t) (ha : 0 < a) (htree : ∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i)
    (hK : ∀ s : Fin t → Fin a, (K : WithTop ℕ) ≤ ∑ i, price i (s (par i)) (s i)) :
    ∃ (gs : List Gate) (ok : Fin (r+1) → ℕ) (tap : Fin (r+1) → Fin k → Bool → ℕ),
      Good (2*k+2) gs ∧ gs.length ≤ 32*(t+k+1)*a*(r+1)*(a+r+1) ∧
      (∀ h, ok h < 2*k+2+gs.length) ∧ (∀ h j v, tap h j v < 2*k+2+gs.length) ∧
      ∀ (I O : Finset (Fin k)) (h : Fin (r+1)),
        ((wires gs (word I O)).getD (ok h) false = true ↔
          ∃ s : Fin t → Fin a, (∑ i, price i (s (par i)) (s i) ≤ ((K+h.val : ℕ) : WithTop ℕ) ∧
            ∀ j, if label j (s (atPort j)) then j ∈ I else j ∈ O)) ∧
        ∀ j v, (wires gs (word I O)).getD (tap h j v) false = true ↔
          ∃ s : Fin t → Fin a, (∑ i, price i (s (par i)) (s i) ≤ ((K+h.val : ℕ) : WithTop ℕ) ∧
            ∀ j, if label j (s (atPort j)) then j ∈ I else j ∈ O) ∧ label j (s (atPort j)) = v := by
  have eV0 : ∀ j : Fin t, VV par 0 j = {j} := fun j => by simp [VV]
  have eE0 : ∀ j : Fin t, ({j} : Finset (Fin t)).erase j = ∅ := fun j => by simp
  obtain ⟨gs0, TT, hG0, hl0, hT0⟩ := up_pass r par price atPort label htree (t-1) (by omega)
  obtain ⟨n1, Dn, hG1, hl1, hDn⟩ := down_pass r gs0 hG0 par price atPort label htree TT hT0
    (t-1) 0 (by omega) ht
  obtain ⟨n2, F, hG2, hl2, hF⟩ := tab_joinF r (gs0 ++ n1) hG1
    (fun j => cstR par price (insert j (Finset.univ \ {j}))) (fun _ => cstR par price ∅)
    (fun j I O s => SatR atPort label I O (Finset.univ \ {j}) s)
    (fun j I O s => SatR atPort label I O {j} s) Dn (TT 0)
    (fun j => by
      have := hDn j (by have := j.isLt; omega)
      rw [eV0 j] at this; exact this)
    (fun j => by
      have := tab_ext r gs0 n1 _ _ j _ (hT0 0 (by omega) j (by have := j.isLt; omega))
      rw [eV0 j, eE0 j] at this; exact this)
    (fun j I O s1 s2 h => glueH par price atPort label (insert j (Finset.univ \ {j}))
      (Finset.univ \ {j}) ∅ {j} ∅ j
      (fun i _ => ⟨Or.inl (by simp), Or.inl (by simp)⟩) (fun i _ => Or.inl (by simp))
      (fun i hi => by simp at hi) (fun i hi => Or.inr (Finset.mem_singleton.1 hi)) I O s1 s2 h)
  have hF' : ∀ j : Fin t, Tab r (gs0 ++ n1 ++ n2) (cstR par price Finset.univ)
      (fun I O s => SatR atPort label I O Finset.univ s) j (F j) := by
    intro j
    have eI : insert j (Finset.univ \ {j}) = (Finset.univ : Finset (Fin t)) := by
      ext i; simp [em]
    have e1 : (fun s : Fin t → Fin a => cstR par price (insert j (Finset.univ \ {j})) s +
        cstR par price ∅ s) = cstR par price Finset.univ := by
      funext s; rw [eI]; simp [cstR]
    have e2 : (fun (I O : Finset (Fin k)) (s : Fin t → Fin a) =>
        SatR atPort label I O (Finset.univ \ {j}) s ∧ SatR atPort label I O {j} s) =
        (fun I O s => SatR atPort label I O Finset.univ s) := by
      funext I O s
      rw [← SatR_union, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    have := hF j
    rw [e1, e2] at this
    exact this
  obtain ⟨n3, o, hG3, hl3, hob, hsem⟩ := tab_fin (ι := Option (Fin k × Bool)) r K
    (gs0 ++ n1 ++ n2) hG2 par price atPort label hK
    (fun u => u.elim ⟨0, ht⟩ (fun jv => atPort jv.1))
    (fun u x => u.elim True (fun jv => label jv.1 x = jv.2))
    (fun u => F (u.elim ⟨0, ht⟩ (fun jv => atPort jv.1)))
    (fun u => hF' _)
  have hcard : Fintype.card (Option (Fin k × Bool)) = 2*k+1 := by
    simp [Fintype.card_option]; omega
  rw [hcard] at hl3
  refine ⟨gs0 ++ n1 ++ n2 ++ n3, fun h => o none h, fun h j v => o (some (j, v)) h, hG3, ?_,
    fun h => hob none h, fun h j v => hob (some (j, v)) h, ?_⟩
  · have e : 2*a*(r+1)*(r+1) = 2*(a*(r+1)*(r+1)) := by ring
    rw [e] at hl0 hl1 hl2
    have eg : 32*(t+k+1)*a*(r+1)*(a+r+1) = 32*(t+k+1)*(a*a*(r+1) + a*(r+1)*(r+1)) := by ring
    have ha' : a ≤ a*(r+1)*(r+1) :=
      Nat.le_trans (Nat.le_mul_of_pos_right a (Nat.succ_pos r))
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
    rw [eg]
    simp only [List.length_append]
    generalize a*a*(r+1) = A at *
    generalize a*(r+1)*(r+1) = B at *
    have h0' : gs0.length ≤ B*k + t*(A + 2*B) :=
      le_trans hl0 (Nat.add_le_add (Nat.mul_le_mul_right k ha')
        (Nat.mul_le_mul_right _ (Nat.sub_le t 1)))
    have h1' : n1.length ≤ t*(2*A + 2*(2*B)) :=
      le_trans hl1 (Nat.mul_le_mul_right _ (Nat.sub_le t 1))
    have key : B*k + t*(A + 2*B) + t*(2*A + 2*(2*B)) + t*(2*B) + (2*k+1)*B ≤
        32*(t+k+1)*(A+B) := by
      nlinarith [Nat.zero_le (t*A), Nat.zero_le (t*B), Nat.zero_le (k*A), Nat.zero_le (k*B)]
    omega
  · intro I O h
    refine ⟨(hsem I O none h).trans ⟨fun ⟨s, h1, _⟩ => ⟨s, h1⟩, fun ⟨s, h1⟩ => ⟨s, h1, trivial⟩⟩, ?_⟩
    intro j v
    exact hsem I O (some (j, v)) h

end PEqualNP.Outside.L_lib_1539_aux

theorem PEqualNP.Outside.L_lib_1539 :
  (let tree := fun {t : Nat} (p : Fin t → Fin t) =>
  ∀ i, (i.val = 0 ∧ p i = i) ∨ p i < i
∀ (t a k K r : Nat) (par : Fin t → Fin t) (atPort : Fin k → Fin t)
  (label : Fin k → Fin a → Bool) (price : Fin t → Fin a → Fin a → WithTop Nat),
  0 < t → 0 < a → tree par →
  let cost := fun (s : Fin t → Fin a) => ∑ i, price i (s (par i)) (s i)
  (∀ s, (K : WithTop Nat) ≤ cost s) →
  let word := fun (I O : Finset (Fin k)) =>
    List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
    List.ofFn (fun j : Fin k => decide (j ∈ O)) ++ [false,true]
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit)
    (ok : Fin (r+1) → Nat) (tap : Fin (r+1) → Fin k → Bool → Nat),
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) C ∧
    PEqualNP.NotBracket.notCount C = 0 ∧ C.output = ok 0 ∧
    C.size ≤ 32*(t+k+1)*a*(r+1)*(a+r+1) ∧
    (∀ h, ok h < 2*k+2+C.size) ∧ (∀ h j v, tap h j v < 2*k+2+C.size) ∧
    ∀ (I O : Finset (Fin k)) (h : Fin (r+1)),
      let ws := C.wires (word I O)
      let fits := fun (s : Fin t → Fin a) =>
        cost s ≤ ((K+h.val : Nat) : WithTop Nat) ∧
        ∀ j, if label j (s (atPort j)) then j ∈ I else j ∈ O
      (ws.getD (ok h) false = true ↔ ∃ s, fits s) ∧
      ∀ j v, ws.getD (tap h j v) false = true ↔
        ∃ s, fits s ∧ label j (s (atPort j)) = v) := by
  intro tree t a k K r par atPort label price ht ha htree cost hK word
  obtain ⟨gs, ok, tap, hG, hsz, hok, htap, hsem⟩ :=
    PEqualNP.Outside.L_lib_1539_aux.core t a k K r par atPort label price ht ha htree hK
  refine ⟨⟨gs, ok 0⟩, ok, tap, ?_, ?_, ?_, rfl, hsz, hok, htap, ?_⟩
  · intro g hg
    refine ⟨?_, (hG.1 g hg).2⟩
    rcases (hG.1 g hg).1 with h | h <;> simp [h]
  · exact hG.2
  · unfold PEqualNP.NotBracket.notCount
    refine List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 ?_)
    intro g hg
    rcases (hG.1 g hg).1 with h | h <;> simp [h]
  · intro I O h
    exact hsem I O h
