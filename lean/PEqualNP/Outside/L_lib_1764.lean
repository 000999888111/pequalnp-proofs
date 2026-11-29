import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1764_aux

open PEqualNP.CircuitLowerBounds

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

private lemma wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [hstep, ht]; simp

private lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD, List.getElem?_append_right h]

private lemma getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) (h : i < n) :
    (List.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [List.getD, h]

private lemma getD_eq_of_lt {α : Type*} (l : List α) (i : ℕ) (d1 d2 : α) (h : i < l.length) :
    l.getD i d1 = l.getD i d2 := by
  simp [List.getD, List.getElem?_eq_getElem h]

private lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, getD_append_left _ _ _ _ h]

private lemma getD_wiresFrom_single (g : Gate) (w : List Bool) :
    (wiresFrom [g] w).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  have h : wiresFrom [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl
  rw [h, getD_append_right _ _ _ _ (le_refl _)]
  simp

private lemma any_congr_mem {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

private def MGoodGate (bound : ℕ) (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
  g.inputs.length ≤ 2 ∧
  ∀ i ∈ g.inputs, i < bound

private lemma mgoodGate_mono {b1 b2 : ℕ} {g : Gate} (h : b1 ≤ b2) (hg : MGoodGate b1 g) :
    MGoodGate b2 g :=
  ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) h⟩

private def MGoodGates (m : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, MGoodGate (m + j) (gs.getD j ⟨GateOp.or, []⟩)

private lemma mgoodGates_nil (m : ℕ) : MGoodGates m [] := by
  intro j hj; simp at hj

private lemma mgoodGates_single {m : ℕ} {g : Gate} (hg : MGoodGate m g) : MGoodGates m [g] := by
  intro j hj
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0; simpa using hg

private lemma mgoodGates_append {m : ℕ} {gs1 gs2 : List Gate}
    (h1 : MGoodGates m gs1) (h2 : MGoodGates (m + gs1.length) gs2) :
    MGoodGates m (gs1 ++ gs2) := by
  intro j hj
  by_cases hj1 : j < gs1.length
  · rw [getD_append_left gs1 gs2 j _ hj1]; exact h1 j hj1
  · have hge : gs1.length ≤ j := Nat.le_of_not_lt hj1
    have hj2 : j - gs1.length < gs2.length := by simp at hj; omega
    rw [getD_append_right gs1 gs2 j _ hge]
    have hadd : m + gs1.length + (j - gs1.length) = m + j := by omega
    rw [← hadd]
    exact h2 (j - gs1.length) hj2

private lemma monotone2_of_mgoodGates {m : ℕ} {C : Circuit} (h : MGoodGates m C.gates) :
    PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  have hgj := h j hj
  have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
    simp [List.getD, List.getElem?_eq_getElem hj]
  rw [hget] at hgj
  exact ⟨hgj.1, hgj.2.1⟩

private lemma readsBack_of_mgoodGates {n : ℕ} {C : Circuit} (h : MGoodGates n C.gates) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C := by
  intro j hj i hi
  exact (h j hj).2.2 i hi

private lemma flatten_const_len {α : Type*} (k : ℕ) :
    ∀ (ls : List (List α)), (∀ l ∈ ls, l.length = k) → ls.flatten.length = ls.length * k
  | [], _ => by simp
  | l :: ls, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h l (List.mem_cons_self ..), flatten_const_len k ls (fun l' hl' => h l' (List.mem_cons_of_mem l hl'))]
    ring

private lemma getD_flatten_const {α : Type*} (k : ℕ) (d : α) :
    ∀ (ls : List (List α)), (∀ l ∈ ls, l.length = k) →
      ∀ j < ls.length, ∀ c < k,
        ls.flatten.getD (j * k + c) d = (ls.getD j []).getD c d
  | [], _, j, hj, _, _ => by simp at hj
  | l :: ls, h, 0, _, c, hc => by
    have hl : l.length = k := h l (List.mem_cons_self ..)
    simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
    rw [getD_append_left l ls.flatten c d (by omega)]
  | l :: ls, h, j + 1, hj, c, hc => by
    have hl : l.length = k := h l (List.mem_cons_self ..)
    have hls : ∀ l' ∈ ls, l'.length = k := fun l' hl' => h l' (List.mem_cons_of_mem l hl')
    simp only [List.flatten_cons, List.getD_cons_succ]
    have hge : l.length ≤ (j + 1) * k + c := by rw [hl]; nlinarith
    rw [getD_append_right l ls.flatten ((j + 1) * k + c) d hge]
    have hsub : (j + 1) * k + c - l.length = j * k + c := by rw [hl, Nat.add_mul, Nat.one_mul]; omega
    rw [hsub]
    exact getD_flatten_const k d ls hls j (by simp at hj; omega) c hc

private def orListAux : ℕ → List ℕ → ℕ → (List Gate × ℕ)
  | acc, [], _ => ([], acc)
  | acc, u :: us, m =>
      let res := orListAux m us (m + 1)
      (⟨GateOp.or, [acc, u]⟩ :: res.1, res.2)

private lemma orListAux_len :
    ∀ (us : List ℕ) (acc m : ℕ), (orListAux acc us m).1.length = us.length
  | [], _, _ => rfl
  | _ :: us, _, m => by simp [orListAux, orListAux_len us m (m + 1)]

private lemma orListAux_out_lt :
    ∀ (us : List ℕ) (acc m : ℕ), acc < m →
      (orListAux acc us m).2 < m + (orListAux acc us m).1.length
  | [], acc, m, hacc => by simpa [orListAux] using hacc
  | u :: us, acc, m, _ => by
    simp only [orListAux, List.length_cons]
    have hih := orListAux_out_lt us m (m + 1) (Nat.lt_succ_self m)
    omega

private lemma orListAux_good :
    ∀ (us : List ℕ) (acc m : ℕ), acc < m → (∀ u ∈ us, u < m) →
      MGoodGates m (orListAux acc us m).1
  | [], _, m, _, _ => mgoodGates_nil m
  | u :: us, acc, m, hacc, hus => by
    simp only [orListAux]
    have hg0 : MGoodGate m ⟨GateOp.or, [acc, u]⟩ := by
      refine ⟨by simp, by simp, ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> rw [hi]
      · exact hacc
      · exact hus u (List.mem_cons_self ..)
    have hrest : MGoodGates (m + 1) (orListAux m us (m + 1)).1 :=
      orListAux_good us m (m + 1) (Nat.lt_succ_self m)
        (fun v hv => lt_trans (hus v (List.mem_cons_of_mem u hv)) (Nat.lt_succ_self m))
    have hcons : ⟨GateOp.or, [acc, u]⟩ :: (orListAux m us (m + 1)).1 =
        [⟨GateOp.or, [acc, u]⟩] ++ (orListAux m us (m + 1)).1 := rfl
    rw [hcons]
    exact mgoodGates_append (mgoodGates_single hg0) (by simpa using hrest)

private lemma orListAux_eval :
    ∀ (us : List ℕ) (acc m : ℕ) (w : List Bool),
      w.length = m → acc < m → (∀ u ∈ us, u < m) →
      (wiresFrom (orListAux acc us m).1 w).getD (orListAux acc us m).2 false =
        (w.getD acc false || us.any (fun u => w.getD u false))
  | [], acc, _, w, _, _, _ => by simp [orListAux, wiresFrom]
  | u :: us, acc, m, w, hw, hacc, hus => by
    have hstep : wiresFrom (orListAux acc (u :: us) m).1 w =
        wiresFrom (orListAux m us (m + 1)).1 (wiresFrom [⟨GateOp.or, [acc, u]⟩] w) := rfl
    have hout : (orListAux acc (u :: us) m).2 = (orListAux m us (m + 1)).2 := rfl
    rw [hstep, hout]
    set w1 := wiresFrom [⟨GateOp.or, [acc, u]⟩] w
    have hw1_len : w1.length = m + 1 := by rw [length_wiresFrom, hw]; simp
    have hus1 : ∀ v ∈ us, v < m + 1 := fun v hv =>
      lt_trans (hus v (List.mem_cons_of_mem u hv)) (Nat.lt_succ_self m)
    rw [orListAux_eval us m (m + 1) w1 hw1_len (Nat.lt_succ_self m) hus1]
    have hm_val : w1.getD m false = (w.getD acc false || w.getD u false) := by
      rw [← hw, getD_wiresFrom_single]; simp [GateOp.eval]
    have hany : us.any (fun v => w1.getD v false) = us.any (fun v => w.getD v false) := by
      refine any_congr_mem us _ _ (fun v hv => ?_)
      exact getD_wiresFrom_lt [⟨GateOp.or, [acc, u]⟩] w v (by rw [hw]; exact hus v (List.mem_cons_of_mem u hv))
    rw [hm_val, hany]
    simp [Bool.or_assoc]

private def orList (wireF : ℕ) (ws : List ℕ) (m : ℕ) : (List Gate × ℕ) :=
  match ws with
  | [] => ([], wireF)
  | u :: us => orListAux u us m

private lemma orList_len (wireF : ℕ) (ws : List ℕ) (m : ℕ) :
    (orList wireF ws m).1.length = ws.length - 1 := by
  cases ws with
  | nil => rfl
  | cons u us => simp [orList, orListAux_len]

private lemma orList_out_lt (wireF : ℕ) (ws : List ℕ) (m : ℕ)
    (hF : wireF < m) (hws : ∀ u ∈ ws, u < m) :
    (orList wireF ws m).2 < m + (orList wireF ws m).1.length := by
  cases ws with
  | nil => simpa [orList] using hF
  | cons u us => exact orListAux_out_lt us u m (hws u (List.mem_cons_self ..))

private lemma orList_good (wireF : ℕ) (ws : List ℕ) (m : ℕ) (hws : ∀ u ∈ ws, u < m) :
    MGoodGates m (orList wireF ws m).1 := by
  cases ws with
  | nil => exact mgoodGates_nil m
  | cons u us =>
    exact orListAux_good us u m (hws u (List.mem_cons_self ..))
      (fun v hv => hws v (List.mem_cons_of_mem u hv))

private lemma orList_eval (wireF : ℕ) (ws : List ℕ) (m : ℕ) (w : List Bool)
    (hw : w.length = m) (hws : ∀ u ∈ ws, u < m) (hFval : w.getD wireF false = false) :
    (wiresFrom (orList wireF ws m).1 w).getD (orList wireF ws m).2 false =
      ws.any (fun u => w.getD u false) := by
  cases ws with
  | nil => simp only [orList, wiresFrom, List.foldl_nil, List.any_nil]; exact hFval
  | cons u us =>
    simpa [orList] using orListAux_eval us u m w hw (hws u (List.mem_cons_self ..))
      (fun v hv => hws v (List.mem_cons_of_mem u hv))

private def step3 (a b : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1 else -1

private lemma step3_abs (a b : Fin 3) : step3 a b = 1 ∨ step3 a b = -1 := by
  unfold step3; split_ifs <;> simp

private lemma step3_mod3 {a b : Fin 3} (hne : a ≠ b) :
    ((a.val : ℤ) + step3 a b) % 3 = (b.val : ℤ) := by
  have ha := a.isLt
  have hb := b.isLt
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  unfold step3
  split_ifs with h <;> omega

private lemma step3_square {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    step3 a b + step3 b c + step3 c d + step3 d a = 0 := by
  have h1 := step3_mod3 hab
  have h2 := step3_mod3 hbc
  have h3 := step3_mod3 hcd
  have h4 := step3_mod3 hda
  have s1 := step3_abs a b
  have s2 := step3_abs b c
  have s3 := step3_abs c d
  have s4 := step3_abs d a
  rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2 <;>
    rcases s3 with s3 | s3 <;> rcases s4 with s4 | s4 <;> omega

private lemma step3_symm {a b : Fin 3} (hne : a ≠ b) :
    step3 a b + step3 b a = 0 := by
  have ha := a.isLt; have hb := b.isLt
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  unfold step3
  split_ifs <;> omega

private def botColor (h : ℕ) (c : Fin 3) (d : Fin (h + 1)) : Fin 3 :=
  ⟨(c.val + 2 * d.val + 2 * h) % 3, Nat.mod_lt _ (by decide)⟩

private def topOfBot (h : ℕ) (b : Fin 3) (d : Fin (h + 1)) : Fin 3 :=
  ⟨(b.val + d.val + h) % 3, Nat.mod_lt _ (by decide)⟩

private lemma botColor_topOfBot (h : ℕ) (b : Fin 3) (d : Fin (h + 1)) :
    botColor h (topOfBot h b d) d = b := by
  apply Fin.ext
  have hb := b.isLt
  simp only [botColor, topOfBot]
  omega

private lemma topOfBot_botColor (h : ℕ) (c : Fin 3) (d : Fin (h + 1)) :
    topOfBot h (botColor h c d) d = c := by
  apply Fin.ext
  have hc := c.isLt
  simp only [botColor, topOfBot]
  omega

private lemma botColor_mod3 (h : ℕ) (c : Fin 3) (d : Fin (h + 1)) :
    ((c.val : ℤ) + (2 * (d.val : ℤ) - (h : ℤ))) % 3 = ((botColor h c d).val : ℤ) := by
  simp only [botColor]
  omega

private def State (h : ℕ) := Fin 3 × Fin (h + 1)

private def sIdx (h : ℕ) (st : Fin 3 × Fin (h + 1)) : ℕ :=
  st.1.val * (h + 1) + st.2.val

private lemma sIdx_lt (h : ℕ) (st : Fin 3 × Fin (h + 1)) : sIdx h st < 3 * (h + 1) := by
  have h1 := st.1.isLt; have h2 := st.2.isLt
  dsimp only [sIdx]
  nlinarith

private def allStates (h : ℕ) : List (Fin 3 × Fin (h + 1)) :=
  (List.finRange 3).flatMap (fun c => (List.finRange (h + 1)).map (fun d => (c, d)))

private lemma allStates_len (h : ℕ) : (allStates h).length = 3 * (h + 1) := by
  simp [allStates, List.length_flatMap]; omega

private lemma allStates_getD (h : ℕ) (c : Fin 3) (d : Fin (h + 1)) :
    (allStates h).getD (sIdx h (c, d)) (⟨0, by decide⟩, ⟨0, Nat.succ_pos h⟩) = (c, d) := by
  unfold allStates
  have hflat : (List.finRange 3).flatMap (fun c => (List.finRange (h + 1)).map (fun d => (c, d))) =
      ((List.finRange 3).map (fun c => (List.finRange (h + 1)).map (fun d => (c, d)))).flatten := by
    simp [List.finRange]
  rw [hflat, sIdx]
  rw [getD_flatten_const (h + 1) _ _ (by intro l hl; simp only [List.mem_map] at hl; obtain ⟨x, _, rfl⟩ := hl; simp)
    c.val (by simp) d.val d.isLt]
  have h1 : ((List.finRange 3).map (fun x => (List.finRange (h + 1)).map (fun y => (x, y)))).getD c.val [] =
      (List.finRange (h + 1)).map (fun y => (c, y)) := by
    simp [List.getD, c.isLt]
  rw [h1]
  simp [List.getD, d.isLt]

private def stepRel (h : ℕ) (p q : Fin 3 × Fin (h + 1)) : Prop :=
  ∃ st sb : ℤ, (st = 1 ∨ st = -1) ∧ (sb = 1 ∨ sb = -1) ∧
    ((p.1.val : ℤ) + st) % 3 = (q.1.val : ℤ) ∧
    2 * (q.2.val : ℤ) - 2 * (p.2.val : ℤ) = sb - st

private lemma stepRel_symm {h : ℕ} {p q : Fin 3 × Fin (h + 1)} :
    stepRel h p q → stepRel h q p := by
  rintro ⟨st, sb, hst, hsb, hc, hd⟩
  have hp1 := p.1.isLt; have hq1 := q.1.isLt
  refine ⟨-st, -sb, ?_, ?_, ?_, by omega⟩
  · rcases hst with rfl | rfl <;> simp
  · rcases hsb with rfl | rfl <;> simp
  · rcases hst with rfl | rfl <;> omega

private def neighStates (h : ℕ) (q : Fin 3 × Fin (h + 1)) : List (Fin 3 × Fin (h + 1)) :=
  let cPrev : Fin 3 := ⟨(q.1.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  let cNext : Fin 3 := ⟨(q.1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let l1 : List (Fin 3 × Fin (h + 1)) :=
    if hd : q.2.val + 1 ≤ h then [(cPrev, q.2), (cPrev, ⟨q.2.val + 1, Nat.succ_lt_succ hd⟩)]
    else [(cPrev, q.2)]
  let l2 : List (Fin 3 × Fin (h + 1)) :=
    if hd : 0 < q.2.val then [(cNext, q.2), (cNext, ⟨q.2.val - 1, by omega⟩)]
    else [(cNext, q.2)]
  l1 ++ l2

private lemma neighStates_len_le (h : ℕ) (q : Fin 3 × Fin (h + 1)) :
    (neighStates h q).length ≤ 4 := by
  unfold neighStates
  dsimp only
  split_ifs <;> simp

private lemma neighStates_nonempty (h : ℕ) (q : Fin 3 × Fin (h + 1)) :
    1 ≤ (neighStates h q).length := by
  unfold neighStates
  dsimp only
  split_ifs <;> simp

private lemma mem_neighStates_iff (h : ℕ) (p q : Fin 3 × Fin (h + 1)) :
    p ∈ neighStates h q ↔ stepRel h p q := by
  have hp1 := p.1.isLt; have hq1 := q.1.isLt
  have hp2 := p.2.isLt; have hq2 := q.2.isLt
  constructor
  · intro hp
    unfold neighStates at hp
    dsimp only at hp
    rw [List.mem_append] at hp
    rcases hp with h1 | h2
    · split_ifs at h1 with hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp; omega, by simp⟩
        · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by simp; omega, by simp; omega⟩
      · simp only [List.mem_singleton] at h1
        subst h1
        exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp; omega, by simp⟩
    · split_ifs at h2 with hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by simp; omega, by simp⟩
        · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simp; omega, by simp; omega⟩
      · simp only [List.mem_singleton] at h2
        subst h2
        exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by simp; omega, by simp⟩
  · rintro ⟨st, sb, hst, hsb, hc, hd⟩
    unfold neighStates
    dsimp only
    rw [List.mem_append]
    rcases hst with rfl | rfl <;> rcases hsb with rfl | rfl
    · left
      have hp1_eq : p.1 = ⟨(q.1.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp only; omega)
      have hp2_eq : p.2 = q.2 := Fin.ext (by omega)
      have hpeq : p = (⟨(q.1.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, q.2) := Prod.ext hp1_eq hp2_eq
      rw [hpeq]; split_ifs <;> simp
    · left
      have hlt : q.2.val + 1 ≤ h := by omega
      have hp1_eq : p.1 = ⟨(q.1.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp only; omega)
      have hp2_eq : p.2 = ⟨q.2.val + 1, Nat.succ_lt_succ hlt⟩ := Fin.ext (by dsimp only; omega)
      have hpeq : p = (⟨(q.1.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, ⟨q.2.val + 1, Nat.succ_lt_succ hlt⟩) :=
        Prod.ext hp1_eq hp2_eq
      rw [hpeq, dif_pos hlt]; simp
    · right
      have hpos : 0 < q.2.val := by omega
      have hp1_eq : p.1 = ⟨(q.1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp only; omega)
      have hp2_eq : p.2 = ⟨q.2.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hpeq : p = (⟨(q.1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, ⟨q.2.val - 1, by omega⟩) :=
        Prod.ext hp1_eq hp2_eq
      rw [hpeq, dif_pos hpos]; simp
    · right
      have hp1_eq : p.1 = ⟨(q.1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp only; omega)
      have hp2_eq : p.2 = q.2 := Fin.ext (by omega)
      have hpeq : p = (⟨(q.1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, q.2) := Prod.ext hp1_eq hp2_eq
      rw [hpeq]; split_ifs <;> simp

private lemma coloring_to_state_path (h l : ℕ)
    (A B : Fin (l + 1) → Fin 3 → Bool)
    (f : Fin (h + 1) × Fin (l + 1) → Fin 3)
    (hprop : ∀ a b : Fin (h + 1) × Fin (l + 1),
      ((a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
       (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))) → f a ≠ f b)
    (hAB : ∀ j : Fin (l + 1), A j (f (0, j)) = true ∧ B j (f (Fin.last h, j)) = true) :
    ∃ p : Fin (l + 1) → Fin 3 × Fin (h + 1),
      (∀ j, (p j).1 = f (0, j) ∧ botColor h (p j).1 (p j).2 = f (Fin.last h, j)) ∧
      (∀ j, A j (p j).1 = true ∧ B j (botColor h (p j).1 (p j).2) = true) ∧
      (∀ j : ℕ, (hj : j + 1 ≤ l) → stepRel h (p ⟨j, by omega⟩) (p ⟨j + 1, Nat.succ_lt_succ hj⟩)) := by
  let topH : ∀ j : ℕ, j ≤ l → ℤ := fun j =>
    Nat.recOn j
      (fun _ => (f (0, ⟨0, Nat.succ_pos l⟩)).val)
      (fun r ih hr => ih (by omega) + step3 (f (0, ⟨r, by omega⟩)) (f (0, ⟨r + 1, Nat.succ_lt_succ hr⟩)))
  let colDelta : ∀ i : ℕ, i ≤ h → Fin (l + 1) → ℤ := fun i =>
    Nat.recOn i
      (fun _ _ => 0)
      (fun r ih hr j => ih (by omega) j + step3 (f (⟨r, by omega⟩, j)) (f (⟨r + 1, Nat.succ_lt_succ hr⟩, j)))
  have hcolDelta_bound : ∀ (i : ℕ) (hi : i ≤ h) (j : Fin (l + 1)),
      -(i : ℤ) ≤ colDelta i hi j ∧ colDelta i hi j ≤ (i : ℤ) ∧
      (colDelta i hi j + (i : ℤ)) % 2 = 0 ∧
      ((f (0, j)).val + colDelta i hi j) % 3 = (f (⟨i, Nat.lt_succ_of_le hi⟩, j)).val := by
    intro i
    induction i with
    | zero =>
      intro _ j
      have hf0 := (f (0, j)).isLt
      change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 ∧ (0 + 0 : ℤ) % 2 = 0 ∧ ((f (0, j)).val + (0 : ℤ)) % 3 = (f (0, j)).val
      omega
    | succ r ih =>
      intro hr j
      have hprev := ih (by omega) j
      have hne : f (⟨r, by omega⟩, j) ≠ f (⟨r + 1, Nat.succ_lt_succ hr⟩, j) :=
        hprop _ _ (Or.inr ⟨rfl, Or.inl rfl⟩)
      have hst := step3_abs (f (⟨r, by omega⟩, j)) (f (⟨r + 1, Nat.succ_lt_succ hr⟩, j))
      have hmod := step3_mod3 hne
      have hdef : colDelta (r + 1) hr j =
          colDelta r (by omega) j + step3 (f (⟨r, by omega⟩, j)) (f (⟨r + 1, Nat.succ_lt_succ hr⟩, j)) := rfl
      rw [hdef]
      rcases hst with hs | hs <;> rw [hs] at hmod ⊢ <;> omega
  have hcolDelta_diff : ∀ (i : ℕ) (hi : i ≤ h) (j : ℕ) (hj : j + 1 ≤ l),
      colDelta i hi ⟨j + 1, Nat.succ_lt_succ hj⟩ - colDelta i hi ⟨j, by omega⟩ =
        step3 (f (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, by omega⟩)) (f (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j + 1, Nat.succ_lt_succ hj⟩)) -
        step3 (f (0, ⟨j, by omega⟩)) (f (0, ⟨j + 1, Nat.succ_lt_succ hj⟩)) := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le h)⟩ : Fin (h + 1)) = 0 := rfl
      rw [h0]
      change (0 : ℤ) - 0 = _
      simp
    | succ r ih =>
      intro hr j hj
      have hprev := ih (by omega) j hj
      have hsq := step3_square
        (a := f (⟨r, by omega⟩, ⟨j, by omega⟩))
        (b := f (⟨r, by omega⟩, ⟨j + 1, Nat.succ_lt_succ hj⟩))
        (c := f (⟨r + 1, Nat.succ_lt_succ hr⟩, ⟨j + 1, Nat.succ_lt_succ hj⟩))
        (d := f (⟨r + 1, Nat.succ_lt_succ hr⟩, ⟨j, by omega⟩))
        (hprop _ _ (Or.inl ⟨rfl, Or.inl rfl⟩))
        (hprop _ _ (Or.inr ⟨rfl, Or.inl rfl⟩))
        (hprop _ _ (Or.inl ⟨rfl, Or.inr rfl⟩))
        (hprop _ _ (Or.inr ⟨rfl, Or.inr rfl⟩))
      have hsym1 := step3_symm (hprop (⟨r + 1, Nat.succ_lt_succ hr⟩, ⟨j + 1, Nat.succ_lt_succ hj⟩)
        (⟨r + 1, Nat.succ_lt_succ hr⟩, ⟨j, by omega⟩) (Or.inl ⟨rfl, Or.inr rfl⟩))
      have hsym2 := step3_symm (hprop (⟨r + 1, Nat.succ_lt_succ hr⟩, ⟨j, by omega⟩)
        (⟨r, by omega⟩, ⟨j, by omega⟩) (Or.inr ⟨rfl, Or.inr rfl⟩))
      have hdef1 : colDelta (r + 1) hr ⟨j + 1, Nat.succ_lt_succ hj⟩ =
          colDelta r (by omega) ⟨j + 1, Nat.succ_lt_succ hj⟩ +
            step3 (f (⟨r, by omega⟩, ⟨j + 1, Nat.succ_lt_succ hj⟩)) (f (⟨r + 1, Nat.succ_lt_succ hr⟩, ⟨j + 1, Nat.succ_lt_succ hj⟩)) := rfl
      have hdef0 : colDelta (r + 1) hr ⟨j, by omega⟩ =
          colDelta r (by omega) ⟨j, by omega⟩ +
            step3 (f (⟨r, by omega⟩, ⟨j, by omega⟩)) (f (⟨r + 1, Nat.succ_lt_succ hr⟩, ⟨j, by omega⟩)) := rfl
      rw [hdef1, hdef0]
      omega
  let dOf : Fin (l + 1) → Fin (h + 1) := fun j =>
    ⟨((colDelta h (le_refl h) j + (h : ℤ)) / 2).toNat, by
      have hb := hcolDelta_bound h (le_refl h) j
      omega⟩
  let p : Fin (l + 1) → Fin 3 × Fin (h + 1) := fun j => (f (0, j), dOf j)
  have hdOf_eq : ∀ j, 2 * ((dOf j).val : ℤ) - (h : ℤ) = colDelta h (le_refl h) j := by
    intro j
    have hb := hcolDelta_bound h (le_refl h) j
    dsimp only [dOf]
    omega
  have hp_bot : ∀ j, botColor h (p j).1 (p j).2 = f (Fin.last h, j) := by
    intro j
    have hmod1 := botColor_mod3 h (p j).1 (p j).2
    have hmod2 := (hcolDelta_bound h (le_refl h) j).2.2.2
    rw [hdOf_eq j] at hmod1
    have hlast : (⟨h, Nat.lt_succ_of_le (le_refl h)⟩ : Fin (h + 1)) = Fin.last h := rfl
    rw [hlast] at hmod2
    have hval : (botColor h (p j).1 (p j).2).val = (f (Fin.last h, j)).val := by
      have h1 := (botColor h (p j).1 (p j).2).isLt
      have h2 := (f (Fin.last h, j)).isLt
      dsimp only [p] at hmod1 ⊢
      omega
    exact Fin.ext hval
  refine ⟨p, fun j => ⟨rfl, hp_bot j⟩, fun j => ?_, fun j hj => ?_⟩
  · rw [hp_bot j]; exact hAB j
  · have hne_t : f (0, ⟨j, by omega⟩) ≠ f (0, ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
      hprop _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hne_b : f (Fin.last h, ⟨j, by omega⟩) ≠ f (Fin.last h, ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
      hprop _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)
    refine ⟨step3 (f (0, ⟨j, by omega⟩)) (f (0, ⟨j + 1, Nat.succ_lt_succ hj⟩)),
      step3 (f (Fin.last h, ⟨j, by omega⟩)) (f (Fin.last h, ⟨j + 1, Nat.succ_lt_succ hj⟩)),
      step3_abs _ _, step3_abs _ _, step3_mod3 hne_t, ?_⟩
    have h1 := hdOf_eq ⟨j + 1, Nat.succ_lt_succ hj⟩
    have h0 := hdOf_eq ⟨j, by omega⟩
    have hdiff := hcolDelta_diff h (le_refl h) j hj
    have hlast : (⟨h, Nat.lt_succ_of_le (le_refl h)⟩ : Fin (h + 1)) = Fin.last h := rfl
    rw [hlast] at hdiff
    dsimp only [p]
    omega

private lemma state_path_to_coloring (h l : ℕ)
    (A B : Fin (l + 1) → Fin 3 → Bool)
    (p : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (hperm : ∀ j, A j (p j).1 = true ∧ B j (botColor h (p j).1 (p j).2) = true)
    (hstep : ∀ j : ℕ, (hj : j + 1 ≤ l) → stepRel h (p ⟨j, by omega⟩) (p ⟨j + 1, Nat.succ_lt_succ hj⟩)) :
    ∃ f : Fin (h + 1) × Fin (l + 1) → Fin 3,
      (∀ a b : Fin (h + 1) × Fin (l + 1),
        ((a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
         (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))) → f a ≠ f b) ∧
      (∀ j, A j (f (0, j)) = true ∧ B j (f (Fin.last h, j)) = true) ∧
      (∀ j, f (0, j) = (p j).1 ∧ f (Fin.last h, j) = botColor h (p j).1 (p j).2) := by
  have htop_ne : ∀ (j : ℕ) (hj : j + 1 ≤ l), (p ⟨j, by omega⟩).1 ≠ (p ⟨j + 1, Nat.succ_lt_succ hj⟩).1 := by
    intro j hj heq
    obtain ⟨st, _, hst, _, hc, _⟩ := hstep j hj
    rw [heq] at hc
    have hlt := (p ⟨j + 1, Nat.succ_lt_succ hj⟩).1.isLt
    rcases hst with rfl | rfl <;> omega
  let Tnat : ∀ j : ℕ, j ≤ l → ℤ := fun j =>
    Nat.recOn j
      (fun _ => ((p ⟨0, Nat.succ_pos l⟩).1.val : ℤ))
      (fun r ih hr => ih (by omega) + step3 (p ⟨r, by omega⟩).1 (p ⟨r + 1, Nat.succ_lt_succ hr⟩).1)
  let T : Fin (l + 1) → ℤ := fun j => Tnat j.val (Nat.lt_succ_iff.mp j.isLt)
  let Bh : Fin (l + 1) → ℤ := fun j => T j + (2 * ((p j).2.val : ℤ) - (h : ℤ))
  have hT_step : ∀ (j : ℕ) (hj : j + 1 ≤ l),
      T ⟨j + 1, Nat.succ_lt_succ hj⟩ =
        T ⟨j, by omega⟩ + step3 (p ⟨j, by omega⟩).1 (p ⟨j + 1, Nat.succ_lt_succ hj⟩).1 := fun _ _ => rfl
  have hT_mod3 : ∀ j : Fin (l + 1), T j % 3 = ((p j).1.val : ℤ) := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      have hlt := (p ⟨0, hj⟩).1.isLt
      change ((p ⟨0, Nat.succ_pos l⟩).1.val : ℤ) % 3 = _
      omega
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := hT_step r (Nat.lt_succ_iff.mp hj)
      have h3 := step3_mod3 (htop_ne r (Nat.lt_succ_iff.mp hj))
      rw [h2]
      have hlt := (p ⟨r + 1, hj⟩).1.isLt
      have hst := step3_abs (p ⟨r, by omega⟩).1 (p ⟨r + 1, hj⟩).1
      rcases hst with hs | hs <;> rw [hs] at h3 ⊢ <;> omega
  have hBh_mod3 : ∀ j : Fin (l + 1), Bh j % 3 = ((botColor h (p j).1 (p j).2).val : ℤ) := by
    intro j
    have h1 := hT_mod3 j
    have h2 := botColor_mod3 h (p j).1 (p j).2
    dsimp only [Bh]
    omega
  have hT_par : ∀ j : Fin (l + 1), T j % 2 = (T ⟨0, Nat.succ_pos l⟩ + (j.val : ℤ)) % 2 := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simp
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := hT_step r (Nat.lt_succ_iff.mp hj)
      have hst := step3_abs (p ⟨r, by omega⟩).1 (p ⟨r + 1, hj⟩).1
      rw [h2]
      dsimp only at h1 ⊢
      rcases hst with hs | hs <;> rw [hs] <;> omega
  have hT_lip : ∀ a b : Fin (l + 1), T b - T a ≤ |((b.val : ℤ) - (a.val : ℤ))| := by
    have hle : ∀ (a b : ℕ) (ha : a ≤ l) (hb : b ≤ l), a ≤ b →
        T ⟨b, Nat.lt_succ_of_le hb⟩ - T ⟨a, Nat.lt_succ_of_le ha⟩ ≤ (b : ℤ) - (a : ℤ) ∧
        T ⟨a, Nat.lt_succ_of_le ha⟩ - T ⟨b, Nat.lt_succ_of_le hb⟩ ≤ (b : ℤ) - (a : ℤ) := by
      intro a b ha hb hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ r ih =>
        by_cases har : a ≤ r
        · have h1 := ih (by omega) har
          have h2 := hT_step r hb
          have hst := step3_abs (p ⟨r, by omega⟩).1 (p ⟨r + 1, Nat.lt_succ_of_le hb⟩).1
          rw [h2]
          rcases hst with hs | hs <;> rw [hs] <;> omega
        · have heq : a = r + 1 := by omega
          subst heq; simp
    intro a b
    by_cases hab : a.val ≤ b.val
    · have h1 := (hle a.val b.val (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) hab).1
      rw [abs_of_nonneg (by omega)]; exact h1
    · have h1 := (hle b.val a.val (Nat.lt_succ_iff.mp b.isLt) (Nat.lt_succ_iff.mp a.isLt) (by omega)).2
      simp only [Fin.eta] at h1
      rw [abs_of_neg (by omega)]; omega
  have hBh_step : ∀ (j : ℕ) (hj : j + 1 ≤ l),
      Bh ⟨j + 1, Nat.succ_lt_succ hj⟩ - Bh ⟨j, by omega⟩ = 1 ∨
      Bh ⟨j + 1, Nat.succ_lt_succ hj⟩ - Bh ⟨j, by omega⟩ = -1 := by
    intro j hj
    obtain ⟨st, sb, hst, hsb, hc, hd⟩ := hstep j hj
    have hts := hT_step j hj
    have hst_eq : step3 (p ⟨j, by omega⟩).1 (p ⟨j + 1, Nat.succ_lt_succ hj⟩).1 = st := by
      have hm := step3_mod3 (htop_ne j hj)
      have hs := step3_abs (p ⟨j, by omega⟩).1 (p ⟨j + 1, Nat.succ_lt_succ hj⟩).1
      rcases hs with h1 | h1 <;> rcases hst with h2 | h2 <;> rw [h1] at hm <;> rw [h2] at hc <;> omega
    dsimp only [Bh]
    rw [hts, hst_eq]
    rcases hsb with rfl | rfl <;> omega
  have hBh_lip : ∀ a b : Fin (l + 1), Bh b - Bh a ≤ |((b.val : ℤ) - (a.val : ℤ))| := by
    have hle : ∀ (a b : ℕ) (ha : a ≤ l) (hb : b ≤ l), a ≤ b →
        Bh ⟨b, Nat.lt_succ_of_le hb⟩ - Bh ⟨a, Nat.lt_succ_of_le ha⟩ ≤ (b : ℤ) - (a : ℤ) ∧
        Bh ⟨a, Nat.lt_succ_of_le ha⟩ - Bh ⟨b, Nat.lt_succ_of_le hb⟩ ≤ (b : ℤ) - (a : ℤ) := by
      intro a b ha hb hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ r ih =>
        by_cases har : a ≤ r
        · have h1 := ih (by omega) har
          have h2 := hBh_step r hb
          rcases h2 with hs | hs <;> omega
        · have heq : a = r + 1 := by omega
          subst heq; simp
    intro a b
    by_cases hab : a.val ≤ b.val
    · have h1 := (hle a.val b.val (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) hab).1
      rw [abs_of_nonneg (by omega)]; exact h1
    · have h1 := (hle b.val a.val (Nat.lt_succ_iff.mp b.isLt) (Nat.lt_succ_iff.mp a.isLt) (by omega)).2
      simp only [Fin.eta] at h1
      rw [abs_of_neg (by omega)]; omega
  let cand : Fin (h + 1) × Fin (l + 1) → Bool × Fin (l + 1) → ℤ := fun u q =>
    if q.1 then Bh q.2 + ((h : ℤ) - (u.1.val : ℤ)) + |((u.2.val : ℤ) - (q.2.val : ℤ))|
    else T q.2 + (u.1.val : ℤ) + |((u.2.val : ℤ) - (q.2.val : ℤ))|
  have hU_ne : (Finset.univ : Finset (Bool × Fin (l + 1))).Nonempty :=
    ⟨(false, ⟨0, Nat.succ_pos l⟩), Finset.mem_univ _⟩
  let H : Fin (h + 1) × Fin (l + 1) → ℤ := fun u => Finset.univ.inf' hU_ne (cand u)
  have hH_le : ∀ u q, H u ≤ cand u q := fun u q => Finset.inf'_le (cand u) (Finset.mem_univ q)
  have hH_mem : ∀ u, ∃ q : Bool × Fin (l + 1), H u = cand u q := by
    intro u
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_inf' hU_ne (cand u)
    exact ⟨q, hq⟩
  have hH_par : ∀ u : Fin (h + 1) × Fin (l + 1),
      H u % 2 = (T ⟨0, Nat.succ_pos l⟩ + (u.1.val : ℤ) + (u.2.val : ℤ)) % 2 := by
    intro u
    obtain ⟨q, hq⟩ := hH_mem u
    rw [hq]
    have hTp := hT_par q.2
    have habs : |((u.2.val : ℤ) - (q.2.val : ℤ))| % 2 = ((u.2.val : ℤ) - (q.2.val : ℤ)) % 2 := by
      rcases abs_cases ((u.2.val : ℤ) - (q.2.val : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    dsimp only [cand]
    cases q.1
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true, Bh]; omega
  have hH_lip : ∀ u v : Fin (h + 1) × Fin (l + 1),
      ((u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
       (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))) →
      H u ≤ H v + 1 ∧ H v ≤ H u + 1 := by
    have hone : ∀ u v : Fin (h + 1) × Fin (l + 1),
        ((u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
         (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))) →
        H u ≤ H v + 1 := by
      intro u v hadj
      obtain ⟨⟨qb, qj⟩, hq⟩ := hH_mem v
      have h1 := hH_le u (qb, qj)
      rw [hq]
      dsimp only [cand] at h1 ⊢
      rcases hadj with ⟨h1e, h2e⟩ | ⟨h2e, h1e⟩
      · rw [h1e] at h1
        have habs : |((u.2.val : ℤ) - (qj.val : ℤ))| ≤ |((v.2.val : ℤ) - (qj.val : ℤ))| + 1 := by
          rcases abs_cases ((u.2.val : ℤ) - (qj.val : ℤ)) with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
          rcases abs_cases ((v.2.val : ℤ) - (qj.val : ℤ)) with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
          rcases h2e with h2e | h2e <;> omega
        cases qb <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h1 ⊢ <;> omega
      · rw [h2e] at h1
        cases qb <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h1 ⊢ <;>
        rcases h1e with h1e | h1e <;> omega
    intro u v hadj
    refine ⟨hone u v hadj, hone v u ?_⟩
    rcases hadj with ⟨h1e, h2e⟩ | ⟨h2e, h1e⟩
    · exact Or.inl ⟨h1e.symm, h2e.symm⟩
    · exact Or.inr ⟨h2e.symm, h1e.symm⟩
  have hH_top : ∀ j : Fin (l + 1), H (0, j) = T j := by
    intro j
    apply le_antisymm
    · have h1 := hH_le (0, j) (false, j)
      simpa [cand] using h1
    · obtain ⟨q, hq⟩ := hH_mem (0, j)
      rw [hq]
      dsimp only [cand]
      cases q.1
      · simp only [Bool.false_eq_true, ite_false, Fin.val_zero, Nat.cast_zero, add_zero]
        have hlip := hT_lip q.2 j
        omega
      · simp only [ite_true, Fin.val_zero, Nat.cast_zero, sub_zero, Bh]
        have hlip := hT_lip q.2 j
        have hd_ge : (0 : ℤ) ≤ ((p q.2).2.val : ℤ) := Nat.cast_nonneg _
        omega
  have hH_bot : ∀ j : Fin (l + 1), H (Fin.last h, j) = Bh j := by
    intro j
    apply le_antisymm
    · have h1 := hH_le (Fin.last h, j) (true, j)
      simpa [cand] using h1
    · obtain ⟨q, hq⟩ := hH_mem (Fin.last h, j)
      rw [hq]
      dsimp only [cand]
      cases q.1
      · simp only [Bool.false_eq_true, ite_false, Fin.val_last]
        have hlip := hBh_lip q.2 j
        have hd_le : ((p q.2).2.val : ℤ) ≤ (h : ℤ) := by
          have := (p q.2).2.isLt; omega
        dsimp only [Bh] at hlip ⊢
        omega
      · simp only [ite_true, Fin.val_last, sub_self, add_zero]
        have hlip := hBh_lip q.2 j
        omega
  let f : Fin (h + 1) × Fin (l + 1) → Fin 3 := fun u =>
    ⟨(H u % 3).toNat, by omega⟩
  have hf_val : ∀ u, ((f u).val : ℤ) = H u % 3 := fun u => by
    dsimp only [f]; omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro u v hadj heq
    have hfv : H u % 3 = H v % 3 := by
      rw [← hf_val u, ← hf_val v, heq]
    have hlip := hH_lip u v hadj
    have hpu := hH_par u
    have hpv := hH_par v
    rcases hadj with ⟨h1e, h2e⟩ | ⟨h2e, h1e⟩
    · rw [h1e] at hpu; rcases h2e with h2e | h2e <;> omega
    · rw [h2e] at hpu; rcases h1e with h1e | h1e <;> omega
  · intro j
    have h0 : f (0, j) = (p j).1 := Fin.ext (by
      have h1 := hf_val (0, j); rw [hH_top j, hT_mod3 j] at h1; omega)
    have h1 : f (Fin.last h, j) = botColor h (p j).1 (p j).2 := Fin.ext (by
      have h2 := hf_val (Fin.last h, j); rw [hH_bot j, hBh_mod3 j] at h2; omega)
    rw [h0, h1]
    exact hperm j
  · intro j
    constructor
    · exact Fin.ext (by have h1 := hf_val (0, j); rw [hH_top j, hT_mod3 j] at h1; omega)
    · exact Fin.ext (by have h2 := hf_val (Fin.last h, j); rw [hH_bot j, hBh_mod3 j] at h2; omega)

private def buildPermsCol (h l j m : ℕ) : (List Gate × List ℕ) :=
  let gs := (allStates h).map (fun st =>
    Gate.mk GateOp.and [j * 3 + st.1.val, 3 * (l + 1) + j * 3 + (botColor h st.1 st.2).val])
  let ws := (List.range (allStates h).length).map (fun i => m + i)
  (gs, ws)

private def buildPermsCols (h l : ℕ) : ℕ → ℕ → (List Gate × List (List ℕ))
  | 0, _ => ([], [])
  | r + 1, m =>
      let res1 := buildPermsCols h l r m
      let m1 := m + res1.1.length
      let res2 := buildPermsCol h l r m1
      (res1.1 ++ res2.1, res1.2 ++ [res2.2])

private def buildStepStates (wireF h : ℕ) (prevW permW : List ℕ) :
    List (Fin 3 × Fin (h + 1)) → ℕ → (List Gate × List ℕ)
  | [], _ => ([], [])
  | st :: rest, m =>
      let nws := (neighStates h st).map (fun p => prevW.getD (sIdx h p) wireF)
      let resOr := orList wireF nws m
      let m1 := m + resOr.1.length
      let gAnd : Gate := ⟨GateOp.and, [resOr.2, permW.getD (sIdx h st) wireF]⟩
      let resTail := buildStepStates wireF h prevW permW rest (m1 + 1)
      (resOr.1 ++ [gAnd] ++ resTail.1, m1 :: resTail.2)

private def buildStepCol (wireF h : ℕ) (prevW permW : List ℕ) (m : ℕ) : (List Gate × List ℕ) :=
  buildStepStates wireF h prevW permW (allStates h) m

private def buildFwd (wireF h : ℕ) (perms : List (List ℕ)) : ℕ → ℕ → (List Gate × List (List ℕ))
  | 0, _ => ([], [perms.getD 0 []])
  | r + 1, m =>
      let res1 := buildFwd wireF h perms r m
      let m1 := m + res1.1.length
      let prevW := res1.2.getD r []
      let permW := perms.getD (r + 1) []
      let res2 := buildStepCol wireF h prevW permW m1
      (res1.1 ++ res2.1, res1.2 ++ [res2.2])

private def buildBwd (wireF h l : ℕ) (perms : List (List ℕ)) : ℕ → ℕ → (List Gate × List (List ℕ))
  | 0, _ => ([], [perms.getD l []])
  | r + 1, m =>
      let res1 := buildBwd wireF h l perms r m
      let m1 := m + res1.1.length
      let prevW := res1.2.getD r []
      let permW := perms.getD (l - (r + 1)) []
      let res2 := buildStepCol wireF h prevW permW m1
      (res1.1 ++ res2.1, res1.2 ++ [res2.2])

private def buildBothCol (wireF h : ℕ) (fwdW bwdW : List ℕ) (m : ℕ) : (List Gate × List ℕ) :=
  let gs := (allStates h).map (fun st =>
    Gate.mk GateOp.and [fwdW.getD (sIdx h st) wireF, bwdW.getD (sIdx h st) wireF])
  let ws := (List.range (allStates h).length).map (fun i => m + i)
  (gs, ws)

private def buildBothCols (wireF h l : ℕ) (fwds bwds : List (List ℕ)) : ℕ → ℕ → (List Gate × List (List ℕ))
  | 0, _ => ([], [])
  | r + 1, m =>
      let res1 := buildBothCols wireF h l fwds bwds r m
      let m1 := m + res1.1.length
      let res2 := buildBothCol wireF h (fwds.getD r []) (bwds.getD (l - r) []) m1
      (res1.1 ++ res2.1, res1.2 ++ [res2.2])

private def buildTapCol (wireF h : ℕ) (bothW : List ℕ) (isBot : Bool) (m : ℕ) : (List Gate × List ℕ) :=
  let wiresFor (c : Fin 3) : List ℕ :=
    (List.finRange (h + 1)).map (fun d =>
      let st : Fin 3 × Fin (h + 1) := if isBot then (topOfBot h c d, d) else (c, d)
      bothW.getD (sIdx h st) wireF)
  let r0 := orList wireF (wiresFor ⟨0, by decide⟩) m
  let m1 := m + r0.1.length
  let r1 := orList wireF (wiresFor ⟨1, by decide⟩) m1
  let m2 := m1 + r1.1.length
  let r2 := orList wireF (wiresFor ⟨2, by decide⟩) m2
  (r0.1 ++ r1.1 ++ r2.1, [r0.2, r1.2, r2.2])

private def buildTapCols (wireF h : ℕ) (boths : List (List ℕ)) (isBot : Bool) :
    ℕ → ℕ → (List Gate × List (List ℕ))
  | 0, _ => ([], [])
  | r + 1, m =>
      let res1 := buildTapCols wireF h boths isBot r m
      let m1 := m + res1.1.length
      let res2 := buildTapCol wireF h (boths.getD r []) isBot m1
      (res1.1 ++ res2.1, res1.2 ++ [res2.2])

private lemma getD_wiresFrom_parallel (gs : List Gate) :
    ∀ (w : List Bool) (idx : ℕ),
      (∀ g ∈ gs, ∀ i ∈ g.inputs, i < w.length) →
      idx < gs.length →
      (wiresFrom gs w).getD (w.length + idx) false =
        (gs.getD idx ⟨GateOp.or, []⟩).op.eval
          ((gs.getD idx ⟨GateOp.or, []⟩).inputs.map fun i => w.getD i false) := by
  induction gs with
  | nil => intro w idx _ hidx; simp at hidx
  | cons g gs ih =>
    intro w idx hlt hidx
    let v : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)
    let w' : List Bool := w ++ [v]
    have hstep : wiresFrom (g :: gs) w = wiresFrom gs w' := rfl
    rw [hstep]
    cases idx with
    | zero =>
      have hlen : w.length < w'.length := by simp [w']
      rw [Nat.add_zero, getD_wiresFrom_lt gs w' w.length hlen]
      simp [w', v]
    | succ k =>
      have hk : k < gs.length := Nat.lt_of_succ_lt_succ hidx
      have hpos : w.length + (k + 1) = w'.length + k := by simp [w']; omega
      rw [hpos]
      have hlt' : ∀ g' ∈ gs, ∀ i ∈ g'.inputs, i < w'.length := by
        intro g' hg' i hi
        have := hlt g' (List.mem_cons_of_mem g hg') i hi
        simp [w']; omega
      rw [ih w' k hlt' hk]
      have hmem : gs.getD k ⟨GateOp.or, []⟩ ∈ gs := by
        simp [List.getD, List.getElem?_eq_getElem hk]
      have hmap :
          ((gs.getD k ⟨GateOp.or, []⟩).inputs.map fun i => w'.getD i false) =
            ((gs.getD k ⟨GateOp.or, []⟩).inputs.map fun i => w.getD i false) := by
        refine List.map_congr_left (fun i hi => ?_)
        have hiw : i < w.length := hlt _ (List.mem_cons_of_mem g hmem) i hi
        exact getD_append_left w [v] i false hiw
      simpa using congrArg (gs.getD k ⟨GateOp.or, []⟩).op.eval hmap

private lemma mgoodGates_of_all {m : ℕ} {gs : List Gate} (hall : ∀ g ∈ gs, MGoodGate m g) :
    MGoodGates m gs := by
  intro j hj
  have hmem : gs.getD j ⟨GateOp.or, []⟩ ∈ gs := by
    simp [List.getD, List.getElem?_eq_getElem hj]
  exact mgoodGate_mono (Nat.le_add_right m j) (hall _ hmem)

private lemma buildPermsCol_props (h l j m : ℕ) (hj : j ≤ l) (hm : 6 * (l + 1) + 2 ≤ m) :
    (buildPermsCol h l j m).1.length = 3 * (h + 1) ∧
    (buildPermsCol h l j m).2.length = 3 * (h + 1) ∧
    MGoodGates m (buildPermsCol h l j m).1 ∧
    (∀ i < 3 * (h + 1), (buildPermsCol h l j m).2.getD i 0 < m + (buildPermsCol h l j m).1.length) ∧
    ∀ (w : List Bool) (A B : Fin (l + 1) → Fin 3 → Bool),
      w.length = m →
      (∀ (j0 : Fin (l + 1)) (c : Fin 3),
        w.getD (j0.val * 3 + c.val) false = A j0 c ∧
        w.getD (3 * (l + 1) + j0.val * 3 + c.val) false = B j0 c) →
      ∀ (st : Fin 3 × Fin (h + 1)),
        (wiresFrom (buildPermsCol h l j m).1 w).getD
          ((buildPermsCol h l j m).2.getD (sIdx h st) 0) false =
          (A ⟨j, Nat.lt_succ_of_le hj⟩ st.1 && B ⟨j, Nat.lt_succ_of_le hj⟩ (botColor h st.1 st.2)) := by
  have hall : ∀ g ∈ (buildPermsCol h l j m).1, MGoodGate m g := by
    intro g hg
    simp only [buildPermsCol, List.mem_map] at hg
    obtain ⟨st, _, rfl⟩ := hg
    refine ⟨by simp, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have h1 := st.1.isLt; have h2 := (botColor h st.1 st.2).isLt
    rcases hi with hi | hi <;> rw [hi] <;> omega
  refine ⟨by simp [buildPermsCol, allStates_len], by simp [buildPermsCol, allStates_len],
    mgoodGates_of_all hall, ?_, ?_⟩
  · intro i hi
    simp only [buildPermsCol, List.length_map, allStates_len]
    have hget : ((List.range (3 * (h + 1))).map (fun k => m + k)).getD i 0 = m + i := by
      simp [List.getD, List.getElem?_map, List.getElem?_range hi]
    rw [hget]; omega
  · intro w A B hw hAB st
    have hidx_lt : sIdx h st < 3 * (h + 1) := sIdx_lt h st
    have hgetw : (buildPermsCol h l j m).2.getD (sIdx h st) 0 = m + sIdx h st := by
      simp only [buildPermsCol, allStates_len]
      simp [List.getD, List.getElem?_map, List.getElem?_range hidx_lt]
    have hidx_eq : m + sIdx h st = w.length + sIdx h st := by rw [hw]
    rw [hgetw, hidx_eq, getD_wiresFrom_parallel _ w (sIdx h st)
      (fun g hg i hi => by rw [hw]; exact (hall g hg).2.2 i hi)
      (by simp [buildPermsCol, allStates_len, hidx_lt])]
    have hgetg : (buildPermsCol h l j m).1.getD (sIdx h st) ⟨GateOp.or, []⟩ =
        Gate.mk GateOp.and [j * 3 + st.1.val, 3 * (l + 1) + j * 3 + (botColor h st.1 st.2).val] := by
      unfold buildPermsCol
      dsimp only
      have hlen : sIdx h st < (allStates h).length := by rw [allStates_len]; exact hidx_lt
      have hmap : ((allStates h).map (fun x =>
          Gate.mk GateOp.and [j * 3 + x.1.val, 3 * (l + 1) + j * 3 + (botColor h x.1 x.2).val])).getD (sIdx h st) ⟨GateOp.or, []⟩ =
          Gate.mk GateOp.and [j * 3 + ((allStates h).getD (sIdx h st) (⟨0, by decide⟩, ⟨0, Nat.succ_pos h⟩)).1.val,
            3 * (l + 1) + j * 3 + (botColor h ((allStates h).getD (sIdx h st) (⟨0, by decide⟩, ⟨0, Nat.succ_pos h⟩)).1
              ((allStates h).getD (sIdx h st) (⟨0, by decide⟩, ⟨0, Nat.succ_pos h⟩)).2).val] := by
        simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
      rw [hmap, allStates_getD]
    rw [hgetg]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [(hAB ⟨j, Nat.lt_succ_of_le hj⟩ st.1).1, (hAB ⟨j, Nat.lt_succ_of_le hj⟩ (botColor h st.1 st.2)).2]

private lemma buildPermsCols_props (h l : ℕ) :
    ∀ r m, (hr : r ≤ l + 1) → 6 * (l + 1) + 2 ≤ m →
      (buildPermsCols h l r m).1.length = r * (3 * (h + 1)) ∧
      (buildPermsCols h l r m).2.length = r ∧
      MGoodGates m (buildPermsCols h l r m).1 ∧
      (∀ j < r, ∀ i < 3 * (h + 1),
        ((buildPermsCols h l r m).2.getD j []).getD i 0 < m + (buildPermsCols h l r m).1.length) ∧
      ∀ (w : List Bool) (A B : Fin (l + 1) → Fin 3 → Bool),
        w.length = m →
        (∀ (j0 : Fin (l + 1)) (c : Fin 3),
          w.getD (j0.val * 3 + c.val) false = A j0 c ∧
          w.getD (3 * (l + 1) + j0.val * 3 + c.val) false = B j0 c) →
        ∀ (j : ℕ) (hj : j < r) (st : Fin 3 × Fin (h + 1)),
          (wiresFrom (buildPermsCols h l r m).1 w).getD
            (((buildPermsCols h l r m).2.getD j []).getD (sIdx h st) 0) false =
            (A ⟨j, by omega⟩ st.1 && B ⟨j, by omega⟩ (botColor h st.1 st.2))
  | 0, m, _, _ =>
    ⟨by simp [buildPermsCols], rfl, mgoodGates_nil m, fun _ hj => by omega,
      fun _ _ _ _ _ _ hj => by omega⟩
  | r + 1, m, hr, hm => by
    have h1 := buildPermsCols_props h l r m (by omega) hm
    set res1 := buildPermsCols h l r m
    set m1 := m + res1.1.length
    have h2 := buildPermsCol_props h l r m1 (by omega) (by omega)
    set res2 := buildPermsCol h l r m1
    have hgs_eq : (buildPermsCols h l (r + 1) m).1 = res1.1 ++ res2.1 := rfl
    have hws_eq : (buildPermsCols h l (r + 1) m).2 = res1.2 ++ [res2.2] := rfl
    refine ⟨?_, ?_, by rw [hgs_eq]; exact mgoodGates_append h1.2.2.1 h2.2.2.1, ?_, ?_⟩
    · rw [hgs_eq, List.length_append, h1.1, h2.1]; ring
    · rw [hws_eq, List.length_append, h1.2.1]; simp
    · intro j hj i hi
      rw [hgs_eq, hws_eq, List.length_append]
      by_cases hjr : j < r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; exact hjr
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have := h1.2.2.2.1 j hjr i hi; omega
      · have hjeq : j = r := by omega
        have hge_len : res1.2.length ≤ r := by rw [h1.2.1]
        rw [hjeq, getD_append_right res1.2 [res2.2] r [] hge_len]
        have hsub : r - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have := h2.2.2.2.1 i hi; omega
    · intro w A B hw hAB j hj st
      rw [hgs_eq, hws_eq, wiresFrom_append]
      set w1 := wiresFrom res1.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      by_cases hjr : j < r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; exact hjr
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have hlt := h1.2.2.2.1 j hjr (sIdx h st) (sIdx_lt h st)
        rw [getD_wiresFrom_lt res2.1 w1 _ (by omega)]
        exact h1.2.2.2.2 w A B hw hAB j hjr st
      · have hjeq : j = r := by omega
        subst hjeq
        have hge_len : res1.2.length ≤ j := by rw [h1.2.1]
        rw [getD_append_right res1.2 [res2.2] j [] hge_len]
        have hsub : j - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have hAB1 : ∀ (j0 : Fin (l + 1)) (c : Fin 3),
            w1.getD (j0.val * 3 + c.val) false = A j0 c ∧
            w1.getD (3 * (l + 1) + j0.val * 3 + c.val) false = B j0 c := by
          intro j0 c
          have hj0 := j0.isLt; have hc := c.isLt
          exact ⟨by rw [getD_wiresFrom_lt res1.1 w _ (by omega)]; exact (hAB j0 c).1,
            by rw [getD_wiresFrom_lt res1.1 w _ (by omega)]; exact (hAB j0 c).2⟩
        exact h2.2.2.2.2 w1 A B hw1_len hAB1 st

private lemma buildStepStates_props (wireF h : ℕ) (prevW permW : List ℕ) :
    ∀ (sts : List (Fin 3 × Fin (h + 1))) (m : ℕ),
      wireF < m →
      (∀ i < 3 * (h + 1), prevW.getD i wireF < m) →
      (∀ i < 3 * (h + 1), permW.getD i wireF < m) →
      (buildStepStates wireF h prevW permW sts m).1.length ≤ 4 * sts.length ∧
      (buildStepStates wireF h prevW permW sts m).2.length = sts.length ∧
      MGoodGates m (buildStepStates wireF h prevW permW sts m).1 ∧
      (∀ i < sts.length, (buildStepStates wireF h prevW permW sts m).2.getD i 0 <
        m + (buildStepStates wireF h prevW permW sts m).1.length) ∧
      ∀ (w : List Bool) (prevF permF : Fin 3 × Fin (h + 1) → Bool),
        w.length = m → w.getD wireF false = false →
        (∀ st, w.getD (prevW.getD (sIdx h st) wireF) false = prevF st) →
        (∀ st, w.getD (permW.getD (sIdx h st) wireF) false = permF st) →
        ∀ (i : ℕ) (hi : i < sts.length),
          let st := sts.getD i (⟨0, by decide⟩, ⟨0, Nat.succ_pos h⟩)
          (wiresFrom (buildStepStates wireF h prevW permW sts m).1 w).getD
            ((buildStepStates wireF h prevW permW sts m).2.getD i 0) false =
            ((neighStates h st).any prevF && permF st)
  | [], m, _, _, _ =>
    ⟨by simp [buildStepStates], rfl, mgoodGates_nil m, fun _ hi => by simp at hi,
      fun _ _ _ _ _ _ _ _ hi => by simp at hi⟩
  | st :: rest, m, hF, hprev, hperm => by
    set nws := (neighStates h st).map (fun p => prevW.getD (sIdx h p) wireF)
    have hnws_lt : ∀ u ∈ nws, u < m := by
      intro u hu; simp only [nws, List.mem_map] at hu
      obtain ⟨p, _, rfl⟩ := hu; exact hprev _ (sIdx_lt h p)
    set resOr := orList wireF nws m
    set m1 := m + resOr.1.length
    set gAnd : Gate := ⟨GateOp.and, [resOr.2, permW.getD (sIdx h st) wireF]⟩
    have hOr_len : resOr.1.length ≤ 3 := by
      rw [orList_len]; simp only [nws, List.length_map]
      have := neighStates_len_le h st; omega
    have hOr_good : MGoodGates m resOr.1 := orList_good wireF nws m hnws_lt
    have hOr_out : resOr.2 < m1 := orList_out_lt wireF nws m hF hnws_lt
    have hgAnd_good : MGoodGate m1 gAnd := by
      refine ⟨by simp [gAnd], by simp [gAnd], ?_⟩
      intro i hi; simp only [gAnd, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> rw [hi]
      · exact hOr_out
      · have := hperm _ (sIdx_lt h st); omega
    have htail := buildStepStates_props wireF h prevW permW rest (m1 + 1) (by omega)
      (fun i hi => lt_of_lt_of_le (hprev i hi) (by omega))
      (fun i hi => lt_of_lt_of_le (hperm i hi) (by omega))
    set resTail := buildStepStates wireF h prevW permW rest (m1 + 1)
    have hgs_eq : (buildStepStates wireF h prevW permW (st :: rest) m).1 = resOr.1 ++ [gAnd] ++ resTail.1 := rfl
    have hws_eq : (buildStepStates wireF h prevW permW (st :: rest) m).2 = m1 :: resTail.2 := rfl
    have hgood1 : MGoodGates m (resOr.1 ++ [gAnd]) := mgoodGates_append hOr_good (mgoodGates_single hgAnd_good)
    have hgood_all : MGoodGates m (resOr.1 ++ [gAnd] ++ resTail.1) :=
      mgoodGates_append hgood1 (by simpa [m1, List.length_append, Nat.add_assoc] using htail.2.2.1)
    refine ⟨?_, ?_, hgood_all, ?_, ?_⟩
    · rw [hgs_eq, List.length_append, List.length_append, List.length_singleton, List.length_cons]
      have := htail.1; omega
    · rw [hws_eq, List.length_cons, htail.2.1]; rfl
    · intro i hi
      rw [hgs_eq, hws_eq, List.length_append, List.length_append, List.length_singleton]
      cases i with
      | zero => simp only [List.getD_cons_zero]; omega
      | succ k =>
        simp only [List.getD_cons_succ]
        have hk : k < rest.length := by simp at hi; omega
        have := htail.2.2.2.1 k hk; omega
    · intro w prevF permF hw hFval hprevE hpermE i hi
      rw [hgs_eq, hws_eq, wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom resOr.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      set w2 := wiresFrom [gAnd] w1
      have hw2_len : w2.length = m1 + 1 := by rw [length_wiresFrom, hw1_len]; simp
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [getD_wiresFrom_lt resTail.1 w2 m1 (by omega)]
        rw [← hw1_len, getD_wiresFrom_single]
        simp only [gAnd, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          id_eq, Bool.and_true]
        rw [orList_eval wireF nws m w hw hnws_lt hFval,
          getD_wiresFrom_lt resOr.1 w _ (by rw [hw]; exact hperm _ (sIdx_lt h st)), hpermE st]
        congr 1
        simp only [nws, List.any_map]
        exact any_congr_mem (neighStates h st) _ _ (fun p _ => hprevE p)
      | succ k =>
        simp only [List.getD_cons_succ]
        have hk : k < rest.length := by simp at hi; omega
        have hF2 : w2.getD wireF false = false := by
          rw [getD_wiresFrom_lt [gAnd] w1 wireF (by omega), getD_wiresFrom_lt resOr.1 w wireF (by omega)]; exact hFval
        have hprevE2 : ∀ q, w2.getD (prevW.getD (sIdx h q) wireF) false = prevF q := by
          intro q; have hlt := hprev _ (sIdx_lt h q)
          rw [getD_wiresFrom_lt [gAnd] w1 _ (by omega), getD_wiresFrom_lt resOr.1 w _ (by omega)]; exact hprevE q
        have hpermE2 : ∀ q, w2.getD (permW.getD (sIdx h q) wireF) false = permF q := by
          intro q; have hlt := hperm _ (sIdx_lt h q)
          rw [getD_wiresFrom_lt [gAnd] w1 _ (by omega), getD_wiresFrom_lt resOr.1 w _ (by omega)]; exact hpermE q
        exact htail.2.2.2.2 w2 prevF permF hw2_len hF2 hprevE2 hpermE2 k hk

private lemma buildStepCol_props (wireF h : ℕ) (prevW permW : List ℕ) (m : ℕ)
    (hF : wireF < m)
    (hprev : ∀ i < 3 * (h + 1), prevW.getD i wireF < m)
    (hperm : ∀ i < 3 * (h + 1), permW.getD i wireF < m) :
    (buildStepCol wireF h prevW permW m).1.length ≤ 12 * (h + 1) ∧
    (buildStepCol wireF h prevW permW m).2.length = 3 * (h + 1) ∧
    MGoodGates m (buildStepCol wireF h prevW permW m).1 ∧
    (∀ i < 3 * (h + 1), (buildStepCol wireF h prevW permW m).2.getD i wireF <
      m + (buildStepCol wireF h prevW permW m).1.length) ∧
    ∀ (w : List Bool) (prevF permF : Fin 3 × Fin (h + 1) → Bool),
      w.length = m → w.getD wireF false = false →
      (∀ st, w.getD (prevW.getD (sIdx h st) wireF) false = prevF st) →
      (∀ st, w.getD (permW.getD (sIdx h st) wireF) false = permF st) →
      ∀ st, (wiresFrom (buildStepCol wireF h prevW permW m).1 w).getD
        ((buildStepCol wireF h prevW permW m).2.getD (sIdx h st) wireF) false =
        ((neighStates h st).any prevF && permF st) := by
  have hb := buildStepStates_props wireF h prevW permW (allStates h) m hF hprev hperm
  have hlen : (allStates h).length = 3 * (h + 1) := allStates_len h
  refine ⟨by unfold buildStepCol; have := hb.1; rw [hlen] at this; omega, by rw [buildStepCol, hb.2.1, hlen], hb.2.2.1, ?_, ?_⟩
  · intro i hi
    have hlt2 : i < (buildStepCol wireF h prevW permW m).2.length := by rw [buildStepCol, hb.2.1, hlen]; exact hi
    have hdef : (buildStepCol wireF h prevW permW m).2.getD i wireF =
        (buildStepCol wireF h prevW permW m).2.getD i 0 := by
      simp [List.getD, List.getElem?_eq_getElem hlt2]
    rw [hdef]
    exact hb.2.2.2.1 i (by rw [hlen]; exact hi)
  · intro w prevF permF hw hFval hprevE hpermE st
    have hi : sIdx h st < (allStates h).length := by rw [hlen]; exact sIdx_lt h st
    have hlt2 : sIdx h st < (buildStepCol wireF h prevW permW m).2.length := by rw [buildStepCol, hb.2.1]; exact hi
    have hdef : (buildStepCol wireF h prevW permW m).2.getD (sIdx h st) wireF =
        (buildStepCol wireF h prevW permW m).2.getD (sIdx h st) 0 := by
      simp [List.getD, List.getElem?_eq_getElem hlt2]
    rw [hdef]
    have hev := hb.2.2.2.2 w prevF permF hw hFval hprevE hpermE (sIdx h st) hi
    dsimp only at hev
    rw [allStates_getD] at hev
    exact hev

private def fwdReach (h l : ℕ) (permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool) :
    ∀ r : ℕ, r ≤ l → Fin 3 × Fin (h + 1) → Bool
  | 0, _, st => permF ⟨0, Nat.succ_pos l⟩ st
  | r + 1, hr, st =>
      (neighStates h st).any (fwdReach h l permF r (by omega)) &&
        permF ⟨r + 1, Nat.succ_lt_succ hr⟩ st

private def bwdReach (h l : ℕ) (permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool) :
    ∀ r : ℕ, r ≤ l → Fin 3 × Fin (h + 1) → Bool
  | 0, _, st => permF ⟨l, Nat.lt_succ_self l⟩ st
  | r + 1, hr, st =>
      (neighStates h st).any (bwdReach h l permF r (by omega)) &&
        permF ⟨l - (r + 1), by omega⟩ st

private lemma fwdReach_iff_path (h l : ℕ) (permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool) :
    ∀ (r : ℕ) (hr : r ≤ l) (st : Fin 3 × Fin (h + 1)),
      fwdReach h l permF r hr st = true ↔
        ∃ p : Fin (r + 1) → Fin 3 × Fin (h + 1),
          p ⟨r, Nat.lt_succ_self r⟩ = st ∧
          (∀ j : Fin (r + 1), permF ⟨j.val, by omega⟩ (p j) = true) ∧
          (∀ j : ℕ, (hj : j + 1 ≤ r) → stepRel h (p ⟨j, by omega⟩) (p ⟨j + 1, Nat.succ_lt_succ hj⟩))
  | 0, _, st => by
    simp only [fwdReach]
    constructor
    · intro hp
      refine ⟨fun _ => st, rfl, fun j => ?_, fun _ hj => by omega⟩
      have hfin : (⟨j.val, by omega⟩ : Fin (l + 1)) = ⟨0, Nat.succ_pos l⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]; exact hp
    · rintro ⟨p, hp0, hperm, _⟩
      have := hperm ⟨0, Nat.succ_pos 0⟩
      rwa [hp0] at this
  | r + 1, hr, st => by
    simp only [fwdReach, Bool.and_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨⟨st0, hst0_mem, hst0_reach⟩, hpst⟩
      obtain ⟨p0, hp0_end, hp0_perm, hp0_step⟩ := (fwdReach_iff_path h l permF r (by omega) st0).mp hst0_reach
      let p : Fin (r + 2) → Fin 3 × Fin (h + 1) := fun j =>
        if hj : j.val ≤ r then p0 ⟨j.val, Nat.lt_succ_of_le hj⟩ else st
      refine ⟨p, by simp [p], fun j => ?_, fun j hj => ?_⟩
      · dsimp only [p]
        split_ifs with hjr
        · exact hp0_perm ⟨j.val, Nat.lt_succ_of_le hjr⟩
        · have heq : j.val = r + 1 := by omega
          simpa [heq] using hpst
      · by_cases hjr : j + 1 ≤ r
        · have hj1 : j ≤ r := by omega
          simp only [p, dif_pos hj1, dif_pos hjr]
          exact hp0_step j hjr
        · have hjeq : j = r := by omega
          subst hjeq
          have hj1 : j ≤ j := le_refl j
          have hj2 : ¬ (j + 1 ≤ j) := by omega
          simp only [p, dif_pos hj1, dif_neg hj2]
          rw [hp0_end]
          exact (mem_neighStates_iff h st0 st).mp hst0_mem
    · rintro ⟨p, hp_end, hp_perm, hp_step⟩
      let st0 := p ⟨r, by omega⟩
      have hstep0 : stepRel h st0 st := by
        rw [← hp_end]; exact hp_step r (le_refl (r + 1))
      have hreach0 : fwdReach h l permF r (by omega) st0 = true := by
        rw [fwdReach_iff_path]
        refine ⟨fun j => p ⟨j.val, by omega⟩, rfl, fun j => hp_perm ⟨j.val, by omega⟩,
          fun j hj => hp_step j (by omega)⟩
      refine ⟨⟨st0, (mem_neighStates_iff h st0 st).mpr hstep0, hreach0⟩, ?_⟩
      have := hp_perm ⟨r + 1, Nat.lt_succ_self (r + 1)⟩
      rwa [hp_end] at this

private lemma bwdReach_iff_path (h l : ℕ) (permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool) :
    ∀ (r : ℕ) (hr : r ≤ l) (st : Fin 3 × Fin (h + 1)),
      bwdReach h l permF r hr st = true ↔
        ∃ p : Fin (r + 1) → Fin 3 × Fin (h + 1),
          p ⟨0, Nat.succ_pos r⟩ = st ∧
          (∀ j : Fin (r + 1), permF ⟨l - r + j.val, by omega⟩ (p j) = true) ∧
          (∀ j : ℕ, (hj : j + 1 ≤ r) → stepRel h (p ⟨j, by omega⟩) (p ⟨j + 1, Nat.succ_lt_succ hj⟩))
  | 0, _, st => by
    simp only [bwdReach]
    constructor
    · intro hp
      refine ⟨fun _ => st, rfl, fun j => ?_, fun _ hj => by omega⟩
      have hfin : (⟨l - 0 + j.val, by omega⟩ : Fin (l + 1)) = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]; exact hp
    · rintro ⟨p, hp0, hperm, _⟩
      have h1 := hperm ⟨0, Nat.succ_pos 0⟩
      rw [hp0] at h1
      have hfin : (⟨l - 0 + 0, by omega⟩ : Fin (l + 1)) = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext (by dsimp only; omega)
      rwa [hfin] at h1
  | r + 1, hr, st => by
    simp only [bwdReach, Bool.and_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨⟨st1, hst1_mem, hst1_reach⟩, hpst⟩
      obtain ⟨p1, hp1_start, hp1_perm, hp1_step⟩ := (bwdReach_iff_path h l permF r (by omega) st1).mp hst1_reach
      let p : Fin (r + 2) → Fin 3 × Fin (h + 1) := fun j =>
        if hj : j.val = 0 then st else p1 ⟨j.val - 1, by omega⟩
      refine ⟨p, by simp [p], fun j => ?_, fun j hj => ?_⟩
      · dsimp only [p]
        split_ifs with hj0
        · have heq : l - (r + 1) + j.val = l - (r + 1) := by omega
          simpa [heq] using hpst
        · have heq : l - (r + 1) + j.val = l - r + (j.val - 1) := by omega
          simpa [heq] using hp1_perm ⟨j.val - 1, by omega⟩
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [p, dite_true, Nat.add_eq_zero, one_ne_zero, and_false, dite_false,
            Nat.zero_add, Nat.sub_self]
          rw [hp1_start]
          exact stepRel_symm ((mem_neighStates_iff h st1 st).mp hst1_mem)
        · have hj1 : j + 1 ≠ 0 := by omega
          simp only [p, dif_neg hj0, dif_neg hj1]
          have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
          simpa [hsub] using hp1_step (j - 1) (by omega)
    · rintro ⟨p, hp_start, hp_perm, hp_step⟩
      let st1 := p ⟨1, by omega⟩
      have hstep1 : stepRel h st1 st :=
        stepRel_symm (by rw [← hp_start]; exact hp_step 0 (by omega))
      have hreach1 : bwdReach h l permF r (by omega) st1 = true := by
        rw [bwdReach_iff_path]
        refine ⟨fun j => p ⟨j.val + 1, by omega⟩, rfl, fun j => ?_, fun j hj => hp_step (j + 1) (by omega)⟩
        have heq : l - r + j.val = l - (r + 1) + (j.val + 1) := by omega
        simpa [heq] using hp_perm ⟨j.val + 1, by omega⟩
      refine ⟨⟨st1, (mem_neighStates_iff h st1 st).mpr hstep1, hreach1⟩, ?_⟩
      have h1 := hp_perm ⟨0, Nat.succ_pos (r + 1)⟩
      rw [hp_start] at h1
      have hfin : (⟨l - (r + 1) + 0, by omega⟩ : Fin (l + 1)) = ⟨l - (r + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [hfin] at h1

private lemma fwd_and_bwd_iff_full_path (h l : ℕ) (permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool)
    (j : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)) :
    (fwdReach h l permF j.val (Nat.lt_succ_iff.mp j.isLt) st &&
      bwdReach h l permF (l - j.val) (Nat.sub_le l j.val) st) = true ↔
      ∃ p : Fin (l + 1) → Fin 3 × Fin (h + 1),
        p j = st ∧
        (∀ j0 : Fin (l + 1), permF j0 (p j0) = true) ∧
        (∀ j0 : ℕ, (hj0 : j0 + 1 ≤ l) → stepRel h (p ⟨j0, by omega⟩) (p ⟨j0 + 1, Nat.succ_lt_succ hj0⟩)) := by
  rw [Bool.and_eq_true, fwdReach_iff_path, bwdReach_iff_path]
  constructor
  · rintro ⟨⟨pf, hpf_end, hpf_perm, hpf_step⟩, ⟨pb, hpb_start, hpb_perm, hpb_step⟩⟩
    let p : Fin (l + 1) → Fin 3 × Fin (h + 1) := fun i =>
      if hi : i.val ≤ j.val then pf ⟨i.val, Nat.lt_succ_of_le hi⟩
      else pb ⟨i.val - j.val, by omega⟩
    refine ⟨p, ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [p, dif_pos (le_refl j.val)]; exact hpf_end
    · dsimp only [p]
      split_ifs with hij
      · exact hpf_perm ⟨i.val, Nat.lt_succ_of_le hij⟩
      · have heq : l - (l - j.val) + (i.val - j.val) = i.val := by omega
        have h1 := hpb_perm ⟨i.val - j.val, by omega⟩
        have hfin : (⟨l - (l - j.val) + (i.val - j.val), by omega⟩ : Fin (l + 1)) = i := Fin.ext heq
        rwa [hfin] at h1
    · by_cases h1 : i + 1 ≤ j.val
      · simp only [p, dif_pos (show i ≤ j.val by omega), dif_pos h1]
        exact hpf_step i h1
      · by_cases h2 : i = j.val
        · subst h2
          have hle : j.val ≤ j.val := le_refl j.val
          simp only [p, dif_pos hle, dif_neg h1]
          rw [hpf_end, ← hpb_start]
          have hsub : j.val + 1 - j.val = 1 := by omega
          simpa [hsub] using hpb_step 0 (by omega)
        · have h3 : ¬ (i ≤ j.val) := by omega
          simp only [p, dif_neg h3, dif_neg h1]
          have hsub : i + 1 - j.val = (i - j.val) + 1 := by omega
          simpa [hsub] using hpb_step (i - j.val) (by omega)
  · rintro ⟨p, hpj, hp_perm, hp_step⟩
    constructor
    · refine ⟨fun i => p ⟨i.val, by omega⟩, hpj, fun i => hp_perm ⟨i.val, by omega⟩,
        fun i hi => hp_step i (by omega)⟩
    · refine ⟨fun i => p ⟨j.val + i.val, by omega⟩, by simpa using hpj, fun i => ?_,
        fun i hi => ?_⟩
      · have heq : l - (l - j.val) + i.val = j.val + i.val := by omega
        have hfin : (⟨l - (l - j.val) + i.val, by omega⟩ : Fin (l + 1)) = ⟨j.val + i.val, by omega⟩ := Fin.ext heq
        rw [hfin]; exact hp_perm ⟨j.val + i.val, by omega⟩
      · have hadd : j.val + (i + 1) = (j.val + i) + 1 := by omega
        simpa [hadd] using hp_step (j.val + i) (by omega)

private lemma buildFwd_props (wireF h l : ℕ) (perms : List (List ℕ)) :
    ∀ r m, (hr : r ≤ l) → wireF < m →
      (∀ j ≤ l, ∀ i < 3 * (h + 1), (perms.getD j []).getD i wireF < m) →
      (buildFwd wireF h perms r m).1.length ≤ r * (12 * (h + 1)) ∧
      (buildFwd wireF h perms r m).2.length = r + 1 ∧
      MGoodGates m (buildFwd wireF h perms r m).1 ∧
      (∀ j ≤ r, ∀ i < 3 * (h + 1),
        ((buildFwd wireF h perms r m).2.getD j []).getD i wireF <
          m + (buildFwd wireF h perms r m).1.length) ∧
      ∀ (w : List Bool) (permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool),
        w.length = m → w.getD wireF false = false →
        (∀ (j0 : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
          w.getD ((perms.getD j0.val []).getD (sIdx h st) wireF) false = permF j0 st) →
        ∀ (j : ℕ) (hj : j ≤ r) (st : Fin 3 × Fin (h + 1)),
          (wiresFrom (buildFwd wireF h perms r m).1 w).getD
            (((buildFwd wireF h perms r m).2.getD j []).getD (sIdx h st) wireF) false =
            fwdReach h l permF j (by omega) st
  | 0, m, _, _, hperms => by
    refine ⟨by simp [buildFwd], rfl, mgoodGates_nil m, ?_, ?_⟩
    · intro j hj i hi
      have hj0 : j = 0 := by omega
      subst hj0; simpa [buildFwd] using hperms 0 (Nat.zero_le l) i hi
    · intro w permF _ _ hpermE j hj st
      have hj0 : j = 0 := by omega
      subst hj0; simpa [buildFwd, wiresFrom, fwdReach] using hpermE ⟨0, Nat.succ_pos l⟩ st
  | r + 1, m, hr, hF, hperms => by
    have h1 := buildFwd_props wireF h l perms r m (by omega) hF hperms
    set res1 := buildFwd wireF h perms r m
    set m1 := m + res1.1.length
    have h2 := buildStepCol_props wireF h (res1.2.getD r []) (perms.getD (r + 1) []) m1 (by omega)
      (h1.2.2.2.1 r (le_refl r))
      (fun i hi => lt_of_lt_of_le (hperms (r + 1) hr i hi) (Nat.le_add_right ..))
    set res2 := buildStepCol wireF h (res1.2.getD r []) (perms.getD (r + 1) []) m1
    have hgs_eq : (buildFwd wireF h perms (r + 1) m).1 = res1.1 ++ res2.1 := rfl
    have hws_eq : (buildFwd wireF h perms (r + 1) m).2 = res1.2 ++ [res2.2] := rfl
    refine ⟨?_, ?_, by rw [hgs_eq]; exact mgoodGates_append h1.2.2.1 h2.2.2.1, ?_, ?_⟩
    · rw [hgs_eq, List.length_append]
      have ha := h1.1; have hb := h2.1
      have hmul : (r + 1) * (12 * (h + 1)) = r * (12 * (h + 1)) + 12 * (h + 1) := by ring
      omega
    · rw [hws_eq, List.length_append, h1.2.1]; simp
    · intro j hj i hi
      rw [hgs_eq, hws_eq, List.length_append]
      by_cases hjr : j ≤ r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; omega
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have := h1.2.2.2.1 j hjr i hi; omega
      · have hjeq : j = r + 1 := by omega
        have hge_len : res1.2.length ≤ r + 1 := by rw [h1.2.1]
        rw [hjeq, getD_append_right res1.2 [res2.2] (r + 1) [] hge_len]
        have hsub : r + 1 - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have := h2.2.2.2.1 i hi; omega
    · intro w permF hw hFval hpermE j hj st
      rw [hgs_eq, hws_eq, wiresFrom_append]
      set w1 := wiresFrom res1.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      by_cases hjr : j ≤ r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; omega
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have hlt := h1.2.2.2.1 j hjr (sIdx h st) (sIdx_lt h st)
        rw [getD_wiresFrom_lt res2.1 w1 _ (by omega)]
        exact h1.2.2.2.2 w permF hw hFval hpermE j hjr st
      · have hjeq : j = r + 1 := by omega
        subst hjeq
        have hge_len : res1.2.length ≤ r + 1 := by rw [h1.2.1]
        rw [getD_append_right res1.2 [res2.2] (r + 1) [] hge_len]
        have hsub : r + 1 - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have hF1 : w1.getD wireF false = false := by
          rw [getD_wiresFrom_lt res1.1 w wireF (by omega)]; exact hFval
        have hprevE1 : ∀ q, w1.getD ((res1.2.getD r []).getD (sIdx h q) wireF) false =
            fwdReach h l permF r (by omega) q :=
          fun q => h1.2.2.2.2 w permF hw hFval hpermE r (le_refl r) q
        have hpermE1 : ∀ q, w1.getD ((perms.getD (r + 1) []).getD (sIdx h q) wireF) false =
            permF ⟨r + 1, Nat.succ_lt_succ hr⟩ q := by
          intro q
          rw [getD_wiresFrom_lt res1.1 w _ (by rw [hw]; exact hperms (r + 1) hr _ (sIdx_lt h q))]
          exact hpermE ⟨r + 1, Nat.succ_lt_succ hr⟩ q
        exact h2.2.2.2.2 w1 _ _ hw1_len hF1 hprevE1 hpermE1 st

private lemma buildBwd_props (wireF h l : ℕ) (perms : List (List ℕ)) :
    ∀ r m, (hr : r ≤ l) → wireF < m →
      (∀ j ≤ l, ∀ i < 3 * (h + 1), (perms.getD j []).getD i wireF < m) →
      (buildBwd wireF h l perms r m).1.length ≤ r * (12 * (h + 1)) ∧
      (buildBwd wireF h l perms r m).2.length = r + 1 ∧
      MGoodGates m (buildBwd wireF h l perms r m).1 ∧
      (∀ j ≤ r, ∀ i < 3 * (h + 1),
        ((buildBwd wireF h l perms r m).2.getD j []).getD i wireF <
          m + (buildBwd wireF h l perms r m).1.length) ∧
      ∀ (w : List Bool) (permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool),
        w.length = m → w.getD wireF false = false →
        (∀ (j0 : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
          w.getD ((perms.getD j0.val []).getD (sIdx h st) wireF) false = permF j0 st) →
        ∀ (j : ℕ) (hj : j ≤ r) (st : Fin 3 × Fin (h + 1)),
          (wiresFrom (buildBwd wireF h l perms r m).1 w).getD
            (((buildBwd wireF h l perms r m).2.getD j []).getD (sIdx h st) wireF) false =
            bwdReach h l permF j (by omega) st
  | 0, m, _, _, hperms => by
    refine ⟨by simp [buildBwd], rfl, mgoodGates_nil m, ?_, ?_⟩
    · intro j hj i hi
      have hj0 : j = 0 := by omega
      subst hj0; simpa [buildBwd] using hperms l (le_refl l) i hi
    · intro w permF _ _ hpermE j hj st
      have hj0 : j = 0 := by omega
      subst hj0; simpa [buildBwd, wiresFrom, bwdReach] using hpermE ⟨l, Nat.lt_succ_self l⟩ st
  | r + 1, m, hr, hF, hperms => by
    have h1 := buildBwd_props wireF h l perms r m (by omega) hF hperms
    set res1 := buildBwd wireF h l perms r m
    set m1 := m + res1.1.length
    have h2 := buildStepCol_props wireF h (res1.2.getD r []) (perms.getD (l - (r + 1)) []) m1 (by omega)
      (h1.2.2.2.1 r (le_refl r))
      (fun i hi => lt_of_lt_of_le (hperms (l - (r + 1)) (Nat.sub_le l _) i hi) (Nat.le_add_right ..))
    set res2 := buildStepCol wireF h (res1.2.getD r []) (perms.getD (l - (r + 1)) []) m1
    have hgs_eq : (buildBwd wireF h l perms (r + 1) m).1 = res1.1 ++ res2.1 := rfl
    have hws_eq : (buildBwd wireF h l perms (r + 1) m).2 = res1.2 ++ [res2.2] := rfl
    refine ⟨?_, ?_, by rw [hgs_eq]; exact mgoodGates_append h1.2.2.1 h2.2.2.1, ?_, ?_⟩
    · rw [hgs_eq, List.length_append]
      have ha := h1.1; have hb := h2.1
      have hmul : (r + 1) * (12 * (h + 1)) = r * (12 * (h + 1)) + 12 * (h + 1) := by ring
      omega
    · rw [hws_eq, List.length_append, h1.2.1]; simp
    · intro j hj i hi
      rw [hgs_eq, hws_eq, List.length_append]
      by_cases hjr : j ≤ r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; omega
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have := h1.2.2.2.1 j hjr i hi; omega
      · have hjeq : j = r + 1 := by omega
        have hge_len : res1.2.length ≤ r + 1 := by rw [h1.2.1]
        rw [hjeq, getD_append_right res1.2 [res2.2] (r + 1) [] hge_len]
        have hsub : r + 1 - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have := h2.2.2.2.1 i hi; omega
    · intro w permF hw hFval hpermE j hj st
      rw [hgs_eq, hws_eq, wiresFrom_append]
      set w1 := wiresFrom res1.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      by_cases hjr : j ≤ r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; omega
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have hlt := h1.2.2.2.1 j hjr (sIdx h st) (sIdx_lt h st)
        rw [getD_wiresFrom_lt res2.1 w1 _ (by omega)]
        exact h1.2.2.2.2 w permF hw hFval hpermE j hjr st
      · have hjeq : j = r + 1 := by omega
        subst hjeq
        have hge_len : res1.2.length ≤ r + 1 := by rw [h1.2.1]
        rw [getD_append_right res1.2 [res2.2] (r + 1) [] hge_len]
        have hsub : r + 1 - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have hF1 : w1.getD wireF false = false := by
          rw [getD_wiresFrom_lt res1.1 w wireF (by omega)]; exact hFval
        have hprevE1 : ∀ q, w1.getD ((res1.2.getD r []).getD (sIdx h q) wireF) false =
            bwdReach h l permF r (by omega) q :=
          fun q => h1.2.2.2.2 w permF hw hFval hpermE r (le_refl r) q
        have hpermE1 : ∀ q, w1.getD ((perms.getD (l - (r + 1)) []).getD (sIdx h q) wireF) false =
            permF ⟨l - (r + 1), by omega⟩ q := by
          intro q
          rw [getD_wiresFrom_lt res1.1 w _ (by rw [hw]; exact hperms (l - (r + 1)) (Nat.sub_le l _) _ (sIdx_lt h q))]
          exact hpermE ⟨l - (r + 1), by omega⟩ q
        exact h2.2.2.2.2 w1 _ _ hw1_len hF1 hprevE1 hpermE1 st

private lemma buildBothCol_props (wireF h : ℕ) (fwdW bwdW : List ℕ) (m : ℕ)
    (hfwd : ∀ i < 3 * (h + 1), fwdW.getD i wireF < m)
    (hbwd : ∀ i < 3 * (h + 1), bwdW.getD i wireF < m) :
    (buildBothCol wireF h fwdW bwdW m).1.length = 3 * (h + 1) ∧
    (buildBothCol wireF h fwdW bwdW m).2.length = 3 * (h + 1) ∧
    MGoodGates m (buildBothCol wireF h fwdW bwdW m).1 ∧
    (∀ i < 3 * (h + 1), (buildBothCol wireF h fwdW bwdW m).2.getD i wireF <
      m + (buildBothCol wireF h fwdW bwdW m).1.length) ∧
    ∀ (w : List Bool) (fF bF : Fin 3 × Fin (h + 1) → Bool),
      w.length = m →
      (∀ st, w.getD (fwdW.getD (sIdx h st) wireF) false = fF st) →
      (∀ st, w.getD (bwdW.getD (sIdx h st) wireF) false = bF st) →
      ∀ st, (wiresFrom (buildBothCol wireF h fwdW bwdW m).1 w).getD
        ((buildBothCol wireF h fwdW bwdW m).2.getD (sIdx h st) wireF) false = (fF st && bF st) := by
  have hall : ∀ g ∈ (buildBothCol wireF h fwdW bwdW m).1, MGoodGate m g := by
    intro g hg; simp only [buildBothCol, List.mem_map] at hg
    obtain ⟨st, _, rfl⟩ := hg
    refine ⟨by simp, by simp, ?_⟩
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> rw [hi]
    · exact hfwd _ (sIdx_lt h st)
    · exact hbwd _ (sIdx_lt h st)
  refine ⟨by simp [buildBothCol, allStates_len], by simp [buildBothCol, allStates_len],
    mgoodGates_of_all hall, ?_, ?_⟩
  · intro i hi
    simp only [buildBothCol, List.length_map, allStates_len]
    have hget : ((List.range (3 * (h + 1))).map (fun k => m + k)).getD i wireF = m + i := by
      simp [List.getD, List.getElem?_map, List.getElem?_range hi]
    rw [hget]; omega
  · intro w fF bF hw hfE hbE st
    have hidx_lt : sIdx h st < 3 * (h + 1) := sIdx_lt h st
    have hgetw : (buildBothCol wireF h fwdW bwdW m).2.getD (sIdx h st) wireF = m + sIdx h st := by
      simp only [buildBothCol, allStates_len]
      simp [List.getD, List.getElem?_map, List.getElem?_range hidx_lt]
    have hidx_eq : m + sIdx h st = w.length + sIdx h st := by rw [hw]
    rw [hgetw, hidx_eq, getD_wiresFrom_parallel _ w (sIdx h st)
      (fun g hg i hi => by rw [hw]; exact (hall g hg).2.2 i hi)
      (by simp [buildBothCol, allStates_len, hidx_lt])]
    have hgetg : (buildBothCol wireF h fwdW bwdW m).1.getD (sIdx h st) ⟨GateOp.or, []⟩ =
        Gate.mk GateOp.and [fwdW.getD (sIdx h st) wireF, bwdW.getD (sIdx h st) wireF] := by
      unfold buildBothCol; dsimp only
      have hlen : sIdx h st < (allStates h).length := by rw [allStates_len]; exact hidx_lt
      have hmap : ((allStates h).map (fun x =>
          Gate.mk GateOp.and [fwdW.getD (sIdx h x) wireF, bwdW.getD (sIdx h x) wireF])).getD (sIdx h st) ⟨GateOp.or, []⟩ =
          Gate.mk GateOp.and [fwdW.getD (sIdx h ((allStates h).getD (sIdx h st) (⟨0, by decide⟩, ⟨0, Nat.succ_pos h⟩))) wireF,
            bwdW.getD (sIdx h ((allStates h).getD (sIdx h st) (⟨0, by decide⟩, ⟨0, Nat.succ_pos h⟩))) wireF] := by
        simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
      rw [hmap, allStates_getD]
    rw [hgetg]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [hfE st, hbE st]

private lemma buildBothCols_props (wireF h l : ℕ) (fwds bwds : List (List ℕ)) :
    ∀ r m, (hr : r ≤ l + 1) →
      (∀ j ≤ l, ∀ i < 3 * (h + 1), (fwds.getD j []).getD i wireF < m) →
      (∀ j ≤ l, ∀ i < 3 * (h + 1), (bwds.getD j []).getD i wireF < m) →
      (buildBothCols wireF h l fwds bwds r m).1.length = r * (3 * (h + 1)) ∧
      (buildBothCols wireF h l fwds bwds r m).2.length = r ∧
      MGoodGates m (buildBothCols wireF h l fwds bwds r m).1 ∧
      (∀ j < r, ∀ i < 3 * (h + 1),
        ((buildBothCols wireF h l fwds bwds r m).2.getD j []).getD i wireF <
          m + (buildBothCols wireF h l fwds bwds r m).1.length) ∧
      ∀ (w : List Bool) (permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool),
        w.length = m →
        (∀ (j : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
          w.getD ((fwds.getD j.val []).getD (sIdx h st) wireF) false =
            fwdReach h l permF j.val (Nat.lt_succ_iff.mp j.isLt) st) →
        (∀ (j : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
          w.getD ((bwds.getD (l - j.val) []).getD (sIdx h st) wireF) false =
            bwdReach h l permF (l - j.val) (Nat.sub_le l j.val) st) →
        ∀ (j : ℕ) (hj : j < r) (st : Fin 3 × Fin (h + 1)),
          (wiresFrom (buildBothCols wireF h l fwds bwds r m).1 w).getD
            (((buildBothCols wireF h l fwds bwds r m).2.getD j []).getD (sIdx h st) wireF) false =
            (fwdReach h l permF j (by omega) st && bwdReach h l permF (l - j) (Nat.sub_le l j) st)
  | 0, m, _, _, _ =>
    ⟨by simp [buildBothCols], rfl, mgoodGates_nil m, fun _ hj => by omega,
      fun _ _ _ _ _ _ hj => by omega⟩
  | r + 1, m, hr, hfwds, hbwds => by
    have h1 := buildBothCols_props wireF h l fwds bwds r m (by omega) hfwds hbwds
    set res1 := buildBothCols wireF h l fwds bwds r m
    set m1 := m + res1.1.length
    have h2 := buildBothCol_props wireF h (fwds.getD r []) (bwds.getD (l - r) []) m1
      (fun i hi => lt_of_lt_of_le (hfwds r (by omega) i hi) (Nat.le_add_right ..))
      (fun i hi => lt_of_lt_of_le (hbwds (l - r) (Nat.sub_le l r) i hi) (Nat.le_add_right ..))
    set res2 := buildBothCol wireF h (fwds.getD r []) (bwds.getD (l - r) []) m1
    have hgs_eq : (buildBothCols wireF h l fwds bwds (r + 1) m).1 = res1.1 ++ res2.1 := rfl
    have hws_eq : (buildBothCols wireF h l fwds bwds (r + 1) m).2 = res1.2 ++ [res2.2] := rfl
    refine ⟨?_, ?_, by rw [hgs_eq]; exact mgoodGates_append h1.2.2.1 h2.2.2.1, ?_, ?_⟩
    · rw [hgs_eq, List.length_append, h1.1, h2.1]; ring
    · rw [hws_eq, List.length_append, h1.2.1]; simp
    · intro j hj i hi
      rw [hgs_eq, hws_eq, List.length_append]
      by_cases hjr : j < r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; exact hjr
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have := h1.2.2.2.1 j hjr i hi; omega
      · have hjeq : j = r := by omega
        have hge_len : res1.2.length ≤ r := by rw [h1.2.1]
        rw [hjeq, getD_append_right res1.2 [res2.2] r [] hge_len]
        have hsub : r - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have := h2.2.2.2.1 i hi; omega
    · intro w permF hw hfE hbE j hj st
      rw [hgs_eq, hws_eq, wiresFrom_append]
      set w1 := wiresFrom res1.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      by_cases hjr : j < r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; exact hjr
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have hlt := h1.2.2.2.1 j hjr (sIdx h st) (sIdx_lt h st)
        rw [getD_wiresFrom_lt res2.1 w1 _ (by omega)]
        exact h1.2.2.2.2 w permF hw hfE hbE j hjr st
      · have hjeq : j = r := by omega
        subst hjeq
        have hge_len : res1.2.length ≤ j := by rw [h1.2.1]
        rw [getD_append_right res1.2 [res2.2] j [] hge_len]
        have hsub : j - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have hfE1 : ∀ q, w1.getD ((fwds.getD j []).getD (sIdx h q) wireF) false =
            fwdReach h l permF j (by omega) q := by
          intro q
          rw [getD_wiresFrom_lt res1.1 w _ (by rw [hw]; exact hfwds j (by omega) _ (sIdx_lt h q))]
          exact hfE ⟨j, by omega⟩ q
        have hbE1 : ∀ q, w1.getD ((bwds.getD (l - j) []).getD (sIdx h q) wireF) false =
            bwdReach h l permF (l - j) (Nat.sub_le l j) q := by
          intro q
          rw [getD_wiresFrom_lt res1.1 w _ (by rw [hw]; exact hbwds (l - j) (Nat.sub_le l j) _ (sIdx_lt h q))]
          exact hbE ⟨j, by omega⟩ q
        exact h2.2.2.2.2 w1 _ _ hw1_len hfE1 hbE1 st

private lemma buildTapCol_props (wireF h : ℕ) (bothW : List ℕ) (isBot : Bool) (m : ℕ)
    (hF : wireF < m) (hboth : ∀ i < 3 * (h + 1), bothW.getD i wireF < m) :
    (buildTapCol wireF h bothW isBot m).1.length = 3 * h ∧
    (buildTapCol wireF h bothW isBot m).2.length = 3 ∧
    MGoodGates m (buildTapCol wireF h bothW isBot m).1 ∧
    (∀ c : Fin 3, (buildTapCol wireF h bothW isBot m).2.getD c.val wireF <
      m + (buildTapCol wireF h bothW isBot m).1.length) ∧
    ∀ (w : List Bool) (bothF : Fin 3 × Fin (h + 1) → Bool),
      w.length = m → w.getD wireF false = false →
      (∀ st, w.getD (bothW.getD (sIdx h st) wireF) false = bothF st) →
      ∀ c : Fin 3,
        (wiresFrom (buildTapCol wireF h bothW isBot m).1 w).getD
          ((buildTapCol wireF h bothW isBot m).2.getD c.val wireF) false =
          (List.finRange (h + 1)).any (fun d => bothF (if isBot then (topOfBot h c d, d) else (c, d))) := by
  let wiresFor (c : Fin 3) : List ℕ :=
    (List.finRange (h + 1)).map (fun d =>
      let st : Fin 3 × Fin (h + 1) := if isBot then (topOfBot h c d, d) else (c, d)
      bothW.getD (sIdx h st) wireF)
  have hw_len : ∀ c, (wiresFor c).length = h + 1 := fun c => by simp [wiresFor]
  have hw_lt : ∀ c, ∀ u ∈ wiresFor c, u < m := by
    intro c u hu; simp only [wiresFor, List.mem_map] at hu
    obtain ⟨d, _, rfl⟩ := hu; exact hboth _ (sIdx_lt h _)
  set r0 := orList wireF (wiresFor ⟨0, by decide⟩) m
  set m1 := m + r0.1.length
  set r1 := orList wireF (wiresFor ⟨1, by decide⟩) m1
  set m2 := m1 + r1.1.length
  set r2 := orList wireF (wiresFor ⟨2, by decide⟩) m2
  have hl0 : r0.1.length = h := by rw [orList_len, hw_len]; omega
  have hl1 : r1.1.length = h := by rw [orList_len, hw_len]; omega
  have hl2 : r2.1.length = h := by rw [orList_len, hw_len]; omega
  have ho0 : r0.2 < m1 := orList_out_lt wireF _ m hF (hw_lt _)
  have ho1 : r1.2 < m2 := orList_out_lt wireF _ m1 (by omega) (fun u hu => lt_of_lt_of_le (hw_lt _ u hu) (by omega))
  have ho2 : r2.2 < m2 + r2.1.length :=
    orList_out_lt wireF _ m2 (by omega) (fun u hu => lt_of_lt_of_le (hw_lt _ u hu) (by omega))
  have hg0 : MGoodGates m r0.1 := orList_good wireF _ m (hw_lt _)
  have hg1 : MGoodGates m1 r1.1 := orList_good wireF _ m1 (fun u hu => lt_of_lt_of_le (hw_lt _ u hu) (by omega))
  have hg2 : MGoodGates m2 r2.1 := orList_good wireF _ m2 (fun u hu => lt_of_lt_of_le (hw_lt _ u hu) (by omega))
  have hg01 : MGoodGates m (r0.1 ++ r1.1) := mgoodGates_append hg0 hg1
  have hg012 : MGoodGates m (r0.1 ++ r1.1 ++ r2.1) :=
    mgoodGates_append hg01 (by simpa [m2, m1, List.length_append, Nat.add_assoc] using hg2)
  have hgs_eq : (buildTapCol wireF h bothW isBot m).1 = r0.1 ++ r1.1 ++ r2.1 := rfl
  have hws_eq : (buildTapCol wireF h bothW isBot m).2 = [r0.2, r1.2, r2.2] := rfl
  refine ⟨by rw [hgs_eq, List.length_append, List.length_append]; omega,
    by rw [hws_eq]; rfl, by rw [hgs_eq]; exact hg012, ?_, ?_⟩
  · intro c
    rw [hgs_eq, hws_eq, List.length_append, List.length_append]
    fin_cases c <;> simp <;> omega
  · intro w bothF hw hFval hbothE c
    rw [hgs_eq, hws_eq, wiresFrom_append, wiresFrom_append]
    set w1 := wiresFrom r0.1 w
    set w2 := wiresFrom r1.1 w1
    have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
    have hw2_len : w2.length = m2 := by rw [length_wiresFrom, hw1_len]
    have hF1 : w1.getD wireF false = false := by rw [getD_wiresFrom_lt r0.1 w wireF (by omega)]; exact hFval
    have hF2 : w2.getD wireF false = false := by rw [getD_wiresFrom_lt r1.1 w1 wireF (by omega)]; exact hF1
    fin_cases c
    · simp only [Fin.zero_eta, Fin.val_zero, List.getD_cons_zero]
      rw [getD_wiresFrom_lt r2.1 w2 r0.2 (by omega), getD_wiresFrom_lt r1.1 w1 r0.2 (by omega),
        orList_eval wireF _ m w hw (hw_lt _) hFval]
      simp only [wiresFor, List.any_map]
      exact any_congr_mem (List.finRange (h + 1)) _ _ (fun d _ => hbothE _)
    · simp only [Fin.mk_one, Fin.val_one, List.getD_cons_succ, List.getD_cons_zero]
      rw [getD_wiresFrom_lt r2.1 w2 r1.2 (by omega),
        orList_eval wireF _ m1 w1 hw1_len (fun u hu => lt_of_lt_of_le (hw_lt _ u hu) (by omega)) hF1]
      simp only [wiresFor, List.any_map]
      refine any_congr_mem (List.finRange (h + 1)) _ _ (fun d _ => ?_)
      dsimp only [Function.comp_apply]
      rw [getD_wiresFrom_lt r0.1 w _ (by rw [hw]; exact hboth _ (sIdx_lt h _))]
      exact hbothE _
    · simp only [Fin.reduceFinMk, Fin.val_two, List.getD_cons_succ, List.getD_cons_zero]
      rw [orList_eval wireF _ m2 w2 hw2_len (fun u hu => lt_of_lt_of_le (hw_lt _ u hu) (by omega)) hF2]
      simp only [wiresFor, List.any_map]
      refine any_congr_mem (List.finRange (h + 1)) _ _ (fun d _ => ?_)
      dsimp only [Function.comp_apply]
      rw [getD_wiresFrom_lt r1.1 w1 _ (by rw [hw1_len]; exact lt_of_lt_of_le (hboth _ (sIdx_lt h _)) (by omega)),
        getD_wiresFrom_lt r0.1 w _ (by rw [hw]; exact hboth _ (sIdx_lt h _))]
      exact hbothE _

private lemma buildTapCols_props (wireF h l : ℕ) (boths : List (List ℕ)) (isBot : Bool) :
    ∀ r m, (hr : r ≤ l + 1) → wireF < m →
      (∀ j ≤ l, ∀ i < 3 * (h + 1), (boths.getD j []).getD i wireF < m) →
      (buildTapCols wireF h boths isBot r m).1.length = r * (3 * h) ∧
      (buildTapCols wireF h boths isBot r m).2.length = r ∧
      MGoodGates m (buildTapCols wireF h boths isBot r m).1 ∧
      (∀ j < r, ∀ c : Fin 3,
        ((buildTapCols wireF h boths isBot r m).2.getD j []).getD c.val wireF <
          m + (buildTapCols wireF h boths isBot r m).1.length) ∧
      ∀ (w : List Bool) (permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool),
        w.length = m → w.getD wireF false = false →
        (∀ (j : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
          w.getD ((boths.getD j.val []).getD (sIdx h st) wireF) false =
            (fwdReach h l permF j.val (Nat.lt_succ_iff.mp j.isLt) st &&
             bwdReach h l permF (l - j.val) (Nat.sub_le l j.val) st)) →
        ∀ (j : ℕ) (hj : j < r) (c : Fin 3),
          (wiresFrom (buildTapCols wireF h boths isBot r m).1 w).getD
            (((buildTapCols wireF h boths isBot r m).2.getD j []).getD c.val wireF) false =
            (List.finRange (h + 1)).any (fun d =>
              let st := if isBot then (topOfBot h c d, d) else (c, d)
              fwdReach h l permF j (by omega) st && bwdReach h l permF (l - j) (Nat.sub_le l j) st)
  | 0, m, _, _, _ =>
    ⟨by simp [buildTapCols], rfl, mgoodGates_nil m, fun _ hj => by omega,
      fun _ _ _ _ _ _ hj => by omega⟩
  | r + 1, m, hr, hF, hboths => by
    have h1 := buildTapCols_props wireF h l boths isBot r m (by omega) hF hboths
    set res1 := buildTapCols wireF h boths isBot r m
    set m1 := m + res1.1.length
    have h2 := buildTapCol_props wireF h (boths.getD r []) isBot m1 (by omega)
      (fun i hi => lt_of_lt_of_le (hboths r (by omega) i hi) (Nat.le_add_right ..))
    set res2 := buildTapCol wireF h (boths.getD r []) isBot m1
    have hgs_eq : (buildTapCols wireF h boths isBot (r + 1) m).1 = res1.1 ++ res2.1 := rfl
    have hws_eq : (buildTapCols wireF h boths isBot (r + 1) m).2 = res1.2 ++ [res2.2] := rfl
    refine ⟨?_, ?_, by rw [hgs_eq]; exact mgoodGates_append h1.2.2.1 h2.2.2.1, ?_, ?_⟩
    · rw [hgs_eq, List.length_append, h1.1, h2.1]; ring
    · rw [hws_eq, List.length_append, h1.2.1]; simp
    · intro j hj c
      rw [hgs_eq, hws_eq, List.length_append]
      by_cases hjr : j < r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; exact hjr
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have := h1.2.2.2.1 j hjr c; omega
      · have hjeq : j = r := by omega
        have hge_len : res1.2.length ≤ r := by rw [h1.2.1]
        rw [hjeq, getD_append_right res1.2 [res2.2] r [] hge_len]
        have hsub : r - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have := h2.2.2.2.1 c; omega
    · intro w permF hw hFval hbothE j hj c
      rw [hgs_eq, hws_eq, wiresFrom_append]
      set w1 := wiresFrom res1.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      by_cases hjr : j < r
      · have hlt_len : j < res1.2.length := by rw [h1.2.1]; exact hjr
        rw [getD_append_left res1.2 [res2.2] j [] hlt_len]
        have hlt := h1.2.2.2.1 j hjr c
        rw [getD_wiresFrom_lt res2.1 w1 _ (by omega)]
        exact h1.2.2.2.2 w permF hw hFval hbothE j hjr c
      · have hjeq : j = r := by omega
        subst hjeq
        have hge_len : res1.2.length ≤ j := by rw [h1.2.1]
        rw [getD_append_right res1.2 [res2.2] j [] hge_len]
        have hsub : j - res1.2.length = 0 := by rw [h1.2.1]; omega
        rw [hsub]; simp only [List.getD_cons_zero]
        have hF1 : w1.getD wireF false = false := by
          rw [getD_wiresFrom_lt res1.1 w wireF (by omega)]; exact hFval
        have hbothE1 : ∀ st, w1.getD ((boths.getD j []).getD (sIdx h st) wireF) false =
            (fwdReach h l permF j (by omega) st && bwdReach h l permF (l - j) (Nat.sub_le l j) st) := by
          intro st
          rw [getD_wiresFrom_lt res1.1 w _ (by rw [hw]; exact hboths j (by omega) _ (sIdx_lt h st))]
          exact hbothE ⟨j, by omega⟩ st
        exact h2.2.2.2.2 w1 _ hw1_len hF1 hbothE1 c

end PEqualNP.Outside.L_lib_1764_aux

open PEqualNP.Outside.L_lib_1764_aux in
open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_lib_1764 : ∀ (h l : Nat),
  let I := Fin (h+1)
  let J := Fin (l+1)
  let V := I × J
  let N := (h+1)*(l+1)
  let adj := fun (a b : V) =>
    (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
    (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))
  let proper := fun (f : V → Fin 3) => ∀ a b : V, adj a b → f a ≠ f b
  let pos := fun (s : Bool) (j : J) => ((if s then Fin.last h else (0 : I)), j)
  let sideWord := fun (A : J → Fin 3 → Bool) =>
    (List.ofFn (fun j : J => List.ofFn (A j))).flatten
  let inputs := 6*(l+1)+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Bool → J → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ 45*N+2 ∧ C.output < inputs+C.size ∧
    (∀ s j c, tap s j c < inputs+C.size) ∧
    ∀ A B : J → Fin 3 → Bool,
      let ws := C.wires (sideWord A ++ sideWord B ++ [false,true])
      let good := fun (f : V → Fin 3) => proper f ∧ ∀ j : J,
        A j (f (pos false j)) = true ∧ B j (f (pos true j)) = true
      (ws.getD C.output false = true ↔ ∃ f, good f) ∧
      ∀ s j c, (ws.getD (tap s j c) false = true ↔ ∃ f, good f ∧ f (pos s j) = c) := by
  intro h l
  dsimp only
  let I := Fin (h + 1)
  let J := Fin (l + 1)
  let N := (h + 1) * (l + 1)
  let inputs := 6 * (l + 1) + 2
  let wireF := 6 * (l + 1)
  let resP := buildPermsCols h l (l + 1) inputs
  let m1 := inputs + resP.1.length
  let resF := buildFwd wireF h resP.2 l m1
  let m2 := m1 + resF.1.length
  let resB := buildBwd wireF h l resP.2 l m2
  let m3 := m2 + resB.1.length
  let resBo := buildBothCols wireF h l resF.2 resB.2 (l + 1) m3
  let m4 := m3 + resBo.1.length
  let resT0 := buildTapCols wireF h resBo.2 false (l + 1) m4
  let m5 := m4 + resT0.1.length
  let resT1 := buildTapCols wireF h resBo.2 true (l + 1) m5
  let m6 := m5 + resT1.1.length
  let rootList : List ℕ :=
    [(resT0.2.getD 0 []).getD 0 wireF, (resT0.2.getD 0 []).getD 1 wireF, (resT0.2.getD 0 []).getD 2 wireF]
  let resR := orList wireF rootList m6
  let m7 := m6 + resR.1.length
  let gsAll : List Gate := resP.1 ++ resF.1 ++ resB.1 ++ resBo.1 ++ resT0.1 ++ resT1.1 ++ resR.1
  let C : Circuit := ⟨gsAll, resR.2⟩
  let tap : Bool → J → Fin 3 → ℕ := fun s j c =>
    if s then (resT1.2.getD j.val []).getD c.val wireF
    else (resT0.2.getD j.val []).getD c.val wireF
  have hpP := buildPermsCols_props h l (l + 1) inputs (le_refl _) (le_refl _)
  have hP_lt_m1 : ∀ j ≤ l, ∀ i < 3 * (h + 1), (resP.2.getD j []).getD i wireF < m1 := by
    intro j hj i hi
    have hlt := hpP.2.2.2.1 j (Nat.lt_succ_of_le hj) i hi
    have hlen_j : (resP.2.getD j []).length = 3 * (h + 1) := by
      have h1 : ∀ r m, r ≤ l + 1 → 6 * (l + 1) + 2 ≤ m →
          ∀ j < r, ((buildPermsCols h l r m).2.getD j []).length = 3 * (h + 1) := by
        intro r
        induction r with
        | zero => intro _ _ _ _ hj0; omega
        | succ r' ih =>
          intro m' hr' hm' j' hj'
          have hlen1 := (buildPermsCols_props h l r' m' (by omega) hm').2.1
          by_cases hlt' : j' < r'
          · simp only [buildPermsCols]
            rw [getD_append_left _ _ j' [] (by rw [hlen1]; exact hlt')]
            exact ih m' (by omega) hm' j' hlt'
          · have heq' : j' = r' := by omega
            subst heq'
            simp only [buildPermsCols]
            rw [getD_append_right _ _ j' [] (by rw [hlen1])]
            have hsub : j' - (buildPermsCols h l j' m').2.length = 0 := by rw [hlen1]; omega
            rw [hsub]; simp [buildPermsCol, allStates_len]
      exact h1 (l + 1) inputs (le_refl _) (le_refl _) j (Nat.lt_succ_of_le hj)
    have hdef : (resP.2.getD j []).getD i wireF = (resP.2.getD j []).getD i 0 :=
      getD_eq_of_lt (resP.2.getD j []) i wireF 0 (by omega)
    rw [hdef]; exact hlt
  have hpF := buildFwd_props wireF h l resP.2 l m1 (le_refl l) (by omega) hP_lt_m1
  have hpB := buildBwd_props wireF h l resP.2 l m2 (le_refl l) (by omega)
    (fun j hj i hi => lt_of_lt_of_le (hP_lt_m1 j hj i hi) (Nat.le_add_right ..))
  have hpBo := buildBothCols_props wireF h l resF.2 resB.2 (l + 1) m3 (le_refl _)
    (fun j hj i hi => lt_of_lt_of_le (hpF.2.2.2.1 j hj i hi) (Nat.le_add_right ..))
    (fun j hj i hi => hpB.2.2.2.1 j hj i hi)
  have hpT0 := buildTapCols_props wireF h l resBo.2 false (l + 1) m4 (le_refl _) (by omega)
    (fun j hj i hi => hpBo.2.2.2.1 j (Nat.lt_succ_of_le hj) i hi)
  have hpT1 := buildTapCols_props wireF h l resBo.2 true (l + 1) m5 (le_refl _) (by omega)
    (fun j hj i hi => lt_of_lt_of_le (hpBo.2.2.2.1 j (Nat.lt_succ_of_le hj) i hi) (Nat.le_add_right ..))
  have hroot_lt : ∀ u ∈ rootList, u < m6 := by
    intro u hu
    simp only [rootList, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact lt_of_lt_of_le (hpT0.2.2.2.1 0 (Nat.succ_pos l) ⟨0, by decide⟩) (Nat.le_add_right ..)
    · exact lt_of_lt_of_le (hpT0.2.2.2.1 0 (Nat.succ_pos l) ⟨1, by decide⟩) (Nat.le_add_right ..)
    · exact lt_of_lt_of_le (hpT0.2.2.2.1 0 (Nat.succ_pos l) ⟨2, by decide⟩) (Nat.le_add_right ..)
  have hgR : MGoodGates m6 resR.1 := orList_good wireF rootList m6 hroot_lt
  have hR_len : resR.1.length = 2 := by rw [orList_len]; rfl
  have hR_out : resR.2 < m7 := orList_out_lt wireF rootList m6 (by omega) hroot_lt
  have hCsize : C.size =
      resP.1.length + resF.1.length + resB.1.length + resBo.1.length +
      resT0.1.length + resT1.1.length + resR.1.length := by
    simp [Circuit.size, C, gsAll, List.length_append, Nat.add_assoc]
  have hm7_eq : inputs + C.size = m7 := by
    simp only [hCsize, m7, m6, m5, m4, m3, m2, m1]; omega
  have hGoodAll : MGoodGates inputs gsAll := by
    have hgP : MGoodGates inputs resP.1 := hpP.2.2.1
    have hgF : MGoodGates m1 resF.1 := hpF.2.2.1
    have hgB : MGoodGates m2 resB.1 := hpB.2.2.1
    have hgBo : MGoodGates m3 resBo.1 := hpBo.2.2.1
    have hgT0 : MGoodGates m4 resT0.1 := hpT0.2.2.1
    have hgT1 : MGoodGates m5 resT1.1 := hpT1.2.2.1
    have h01 := mgoodGates_append hgP hgF
    have h02 := mgoodGates_append h01 (by simpa [m2, m1, List.length_append, Nat.add_assoc] using hgB)
    have h03 := mgoodGates_append h02 (by simpa [m3, m2, m1, List.length_append, Nat.add_assoc] using hgBo)
    have h04 := mgoodGates_append h03 (by simpa [m4, m3, m2, m1, List.length_append, Nat.add_assoc] using hgT0)
    have h05 := mgoodGates_append h04 (by simpa [m5, m4, m3, m2, m1, List.length_append, Nat.add_assoc] using hgT1)
    exact mgoodGates_append h05 (by simpa [m6, m5, m4, m3, m2, m1, List.length_append, Nat.add_assoc] using hgR)
  have hSizeLe : C.size ≤ 45 * N + 2 := by
    have hN1 : (l + 1) * (3 * (h + 1)) = 3 * N := by dsimp only [N]; ring
    have hN2 : (l + 1) * (12 * (h + 1)) = 12 * N := by dsimp only [N]; ring
    have l0 : resP.1.length = 3 * N := by rw [← hN1]; exact hpP.1
    have l1 : resF.1.length ≤ 12 * N := by
      rw [← hN2]; exact le_trans hpF.1 (Nat.mul_le_mul_right (12 * (h + 1)) (Nat.le_succ l))
    have l2 : resB.1.length ≤ 12 * N := by
      rw [← hN2]; exact le_trans hpB.1 (Nat.mul_le_mul_right (12 * (h + 1)) (Nat.le_succ l))
    have l3 : resBo.1.length = 3 * N := by rw [← hN1]; exact hpBo.1
    have l4 : resT0.1.length ≤ 3 * N := by
      rw [← hN1, hpT0.1]; exact Nat.mul_le_mul_left (l + 1) (by omega)
    have l5 : resT1.1.length ≤ 3 * N := by
      rw [← hN1, hpT1.1]; exact Nat.mul_le_mul_left (l + 1) (by omega)
    rw [hCsize, l0, l3, hR_len]
    omega
  refine ⟨C, tap, monotone2_of_mgoodGates hGoodAll, readsBack_of_mgoodGates hGoodAll,
    hSizeLe, by rw [hm7_eq]; exact hR_out, ?_, ?_⟩
  · intro s j c
    rw [hm7_eq]
    cases s
    · simp only [tap, Bool.false_eq_true, ite_false]
      have h1 := hpT0.2.2.2.1 j.val j.isLt c
      have h57 : m5 ≤ m7 := Nat.le_trans (Nat.le_add_right m5 resT1.1.length) (Nat.le_add_right m6 resR.1.length)
      exact lt_of_lt_of_le h1 h57
    · simp only [tap, ite_true]
      have h1 := hpT1.2.2.2.1 j.val j.isLt c
      exact lt_of_lt_of_le h1 (Nat.le_add_right m6 resR.1.length)
  · intro A B
    let swA : List Bool := (List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten
    let swB : List Bool := (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j))).flatten
    have hswA_len : swA.length = 3 * (l + 1) := by
      have h1 := flatten_const_len 3 (List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j)))
        (fun x hx => by simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; simp)
      simp only [List.length_ofFn] at h1
      dsimp only [swA]; omega
    have hswB_len : swB.length = 3 * (l + 1) := by
      have h1 := flatten_const_len 3 (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j)))
        (fun x hx => by simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; simp)
      simp only [List.length_ofFn] at h1
      dsimp only [swB]; omega
    set raw := swA ++ swB ++ [false, true]
    have hraw_len : raw.length = inputs := by simp [raw, hswA_len, hswB_len, inputs]; omega
    have hraw_F : raw.getD wireF false = false := by
      have hlen1 : (swA ++ swB).length = 6 * (l + 1) := by simp [hswA_len, hswB_len]; omega
      rw [getD_append_right (swA ++ swB) [false, true] wireF false (by omega)]
      simp [wireF, hlen1]
    have hraw_AB : ∀ (j0 : Fin (l + 1)) (c : Fin 3),
        raw.getD (j0.val * 3 + c.val) false = A j0 c ∧
        raw.getD (3 * (l + 1) + j0.val * 3 + c.val) false = B j0 c := by
      intro j0 c
      have hj0 := j0.isLt; have hc := c.isLt
      constructor
      · rw [getD_append_left (swA ++ swB) [false, true] _ false (by simp [hswA_len, hswB_len]; omega),
          getD_append_left swA swB _ false (by omega)]
        dsimp only [swA]
        rw [getD_flatten_const 3 false _
          (fun x hx => by simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; simp)
          j0.val (by simp [hj0]) c.val hc,
          getD_ofFn _ j0.val [] hj0, getD_ofFn _ c.val false hc]
      · rw [getD_append_left (swA ++ swB) [false, true] _ false (by simp [hswA_len, hswB_len]; omega),
          getD_append_right swA swB _ false (by omega)]
        have hsub : 3 * (l + 1) + j0.val * 3 + c.val - swA.length = j0.val * 3 + c.val := by omega
        rw [hsub]
        dsimp only [swB]
        rw [getD_flatten_const 3 false _
          (fun x hx => by simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; simp)
          j0.val (by simp [hj0]) c.val hc,
          getD_ofFn _ j0.val [] hj0, getD_ofFn _ c.val false hc]
    set w1 := wiresFrom resP.1 raw
    set w2 := wiresFrom resF.1 w1
    set w3 := wiresFrom resB.1 w2
    set w4 := wiresFrom resBo.1 w3
    set w5 := wiresFrom resT0.1 w4
    set w6 := wiresFrom resT1.1 w5
    set w7 := wiresFrom resR.1 w6
    have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hraw_len]
    have hw2_len : w2.length = m2 := by rw [length_wiresFrom, hw1_len]
    have hw3_len : w3.length = m3 := by rw [length_wiresFrom, hw2_len]
    have hw4_len : w4.length = m4 := by rw [length_wiresFrom, hw3_len]
    have hw5_len : w5.length = m5 := by rw [length_wiresFrom, hw4_len]
    have hw6_len : w6.length = m6 := by rw [length_wiresFrom, hw5_len]
    have hCwires : C.wires raw = w7 := by
      change wiresFrom gsAll raw = w7
      simp only [gsAll, wiresFrom_append, w1, w2, w3, w4, w5, w6, w7]
    let permF : Fin (l + 1) → Fin 3 × Fin (h + 1) → Bool := fun j st =>
      A j st.1 && B j (botColor h st.1 st.2)
    have hm1_le_m2 : m1 ≤ m2 := Nat.le_add_right m1 resF.1.length
    have hm2_le_m3 : m2 ≤ m3 := Nat.le_add_right m2 resB.1.length
    have hm3_le_m4 : m3 ≤ m4 := Nat.le_add_right m3 resBo.1.length
    have hm4_le_m5 : m4 ≤ m5 := Nat.le_add_right m4 resT0.1.length
    have hm5_le_m6 : m5 ≤ m6 := Nat.le_add_right m5 resT1.1.length
    have hw1_F : w1.getD wireF false = false := by
      rw [getD_wiresFrom_lt resP.1 raw wireF (by omega)]; exact hraw_F
    have hw2_F : w2.getD wireF false = false := by
      rw [getD_wiresFrom_lt resF.1 w1 wireF (by omega)]; exact hw1_F
    have hw3_F : w3.getD wireF false = false := by
      rw [getD_wiresFrom_lt resB.1 w2 wireF (by omega)]; exact hw2_F
    have hw4_F : w4.getD wireF false = false := by
      rw [getD_wiresFrom_lt resBo.1 w3 wireF (by omega)]; exact hw3_F
    have hw5_F : w5.getD wireF false = false := by
      rw [getD_wiresFrom_lt resT0.1 w4 wireF (by omega)]; exact hw4_F
    have hw6_F : w6.getD wireF false = false := by
      rw [getD_wiresFrom_lt resT1.1 w5 wireF (by omega)]; exact hw5_F
    have hw1_P : ∀ (j0 : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
        w1.getD ((resP.2.getD j0.val []).getD (sIdx h st) wireF) false = permF j0 st := by
      intro j0 st
      have hlen_j : (resP.2.getD j0.val []).length = 3 * (h + 1) := by
        have h1 : ∀ r m, r ≤ l + 1 → 6 * (l + 1) + 2 ≤ m →
            ∀ j < r, ((buildPermsCols h l r m).2.getD j []).length = 3 * (h + 1) := by
          intro r
          induction r with
          | zero => intro _ _ _ _ hj0; omega
          | succ r' ih =>
            intro m' hr' hm' j' hj'
            have hlen1 := (buildPermsCols_props h l r' m' (by omega) hm').2.1
            by_cases hlt' : j' < r'
            · simp only [buildPermsCols]
              rw [getD_append_left _ _ j' [] (by rw [hlen1]; exact hlt')]
              exact ih m' (by omega) hm' j' hlt'
            · have heq' : j' = r' := by omega
              subst heq'
              simp only [buildPermsCols]
              rw [getD_append_right _ _ j' [] (by rw [hlen1])]
              have hsub : j' - (buildPermsCols h l j' m').2.length = 0 := by rw [hlen1]; omega
              rw [hsub]; simp [buildPermsCol, allStates_len]
        exact h1 (l + 1) inputs (le_refl _) (le_refl _) j0.val j0.isLt
      have hdef : (resP.2.getD j0.val []).getD (sIdx h st) wireF = (resP.2.getD j0.val []).getD (sIdx h st) 0 :=
        getD_eq_of_lt (resP.2.getD j0.val []) (sIdx h st) wireF 0 (by have := sIdx_lt h st; omega)
      rw [hdef]
      exact hpP.2.2.2.2 raw A B hraw_len hraw_AB j0.val j0.isLt st
    have hw2_P : ∀ (j0 : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
        w2.getD ((resP.2.getD j0.val []).getD (sIdx h st) wireF) false = permF j0 st := by
      intro j0 st
      have hlt := hP_lt_m1 j0.val (Nat.lt_succ_iff.mp j0.isLt) (sIdx h st) (sIdx_lt h st)
      rw [getD_wiresFrom_lt resF.1 w1 _ (by omega)]
      exact hw1_P j0 st
    have hw3_F' : ∀ (j0 : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
        w3.getD ((resF.2.getD j0.val []).getD (sIdx h st) wireF) false =
          fwdReach h l permF j0.val (Nat.lt_succ_iff.mp j0.isLt) st := by
      intro j0 st
      have hlt : (resF.2.getD j0.val []).getD (sIdx h st) wireF < w2.length := by
        rw [hw2_len]; exact hpF.2.2.2.1 j0.val (Nat.lt_succ_iff.mp j0.isLt) (sIdx h st) (sIdx_lt h st)
      rw [getD_wiresFrom_lt resB.1 w2 _ hlt]
      exact hpF.2.2.2.2 w1 permF hw1_len hw1_F hw1_P j0.val (Nat.lt_succ_iff.mp j0.isLt) st
    have hw3_B' : ∀ (j0 : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
        w3.getD ((resB.2.getD (l - j0.val) []).getD (sIdx h st) wireF) false =
          bwdReach h l permF (l - j0.val) (Nat.sub_le l j0.val) st := by
      intro j0 st
      exact hpB.2.2.2.2 w2 permF hw2_len hw2_F hw2_P (l - j0.val) (Nat.sub_le l j0.val) st
    have hw4_Bo : ∀ (j0 : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
        w4.getD ((resBo.2.getD j0.val []).getD (sIdx h st) wireF) false =
          (fwdReach h l permF j0.val (Nat.lt_succ_iff.mp j0.isLt) st &&
           bwdReach h l permF (l - j0.val) (Nat.sub_le l j0.val) st) :=
      fun j0 st => hpBo.2.2.2.2 w3 permF hw3_len hw3_F' hw3_B' j0.val j0.isLt st
    have hw5_Bo : ∀ (j0 : Fin (l + 1)) (st : Fin 3 × Fin (h + 1)),
        w5.getD ((resBo.2.getD j0.val []).getD (sIdx h st) wireF) false =
          (fwdReach h l permF j0.val (Nat.lt_succ_iff.mp j0.isLt) st &&
           bwdReach h l permF (l - j0.val) (Nat.sub_le l j0.val) st) := by
      intro j0 st
      have hlt : (resBo.2.getD j0.val []).getD (sIdx h st) wireF < w4.length := by
        rw [hw4_len]; exact hpBo.2.2.2.1 j0.val j0.isLt (sIdx h st) (sIdx_lt h st)
      rw [getD_wiresFrom_lt resT0.1 w4 _ hlt]
      exact hw4_Bo j0 st
    have hw7_T0 : ∀ (j0 : Fin (l + 1)) (c : Fin 3),
        w7.getD ((resT0.2.getD j0.val []).getD c.val wireF) false =
          (List.finRange (h + 1)).any (fun d =>
            fwdReach h l permF j0.val (Nat.lt_succ_iff.mp j0.isLt) (c, d) &&
            bwdReach h l permF (l - j0.val) (Nat.sub_le l j0.val) (c, d)) := by
      intro j0 c
      have hlt := hpT0.2.2.2.1 j0.val j0.isLt c
      have hlt5 : (resT0.2.getD j0.val []).getD c.val wireF < w5.length := by rw [hw5_len]; exact hlt
      have hlt6 : (resT0.2.getD j0.val []).getD c.val wireF < w6.length := by
        rw [hw6_len]; exact lt_of_lt_of_le hlt hm5_le_m6
      rw [getD_wiresFrom_lt resR.1 w6 _ hlt6, getD_wiresFrom_lt resT1.1 w5 _ hlt5]
      exact hpT0.2.2.2.2 w4 permF hw4_len hw4_F hw4_Bo j0.val j0.isLt c
    have hw7_T1 : ∀ (j0 : Fin (l + 1)) (c : Fin 3),
        w7.getD ((resT1.2.getD j0.val []).getD c.val wireF) false =
          (List.finRange (h + 1)).any (fun d =>
            fwdReach h l permF j0.val (Nat.lt_succ_iff.mp j0.isLt) (topOfBot h c d, d) &&
            bwdReach h l permF (l - j0.val) (Nat.sub_le l j0.val) (topOfBot h c d, d)) := by
      intro j0 c
      have hlt := hpT1.2.2.2.1 j0.val j0.isLt c
      have hlt6 : (resT1.2.getD j0.val []).getD c.val wireF < w6.length := by rw [hw6_len]; exact hlt
      rw [getD_wiresFrom_lt resR.1 w6 _ hlt6]
      exact hpT1.2.2.2.2 w5 permF hw5_len hw5_F hw5_Bo j0.val j0.isLt c
    have htap_iff : ∀ (s : Bool) (j0 : Fin (l + 1)) (c : Fin 3),
        w7.getD (tap s j0 c) false = true ↔
          ∃ f : Fin (h + 1) × Fin (l + 1) → Fin 3,
            ((∀ a b : Fin (h + 1) × Fin (l + 1),
              ((a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
               (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))) → f a ≠ f b) ∧
              ∀ j : Fin (l + 1), A j (f (0, j)) = true ∧ B j (f (Fin.last h, j)) = true) ∧
            f ((if s then Fin.last h else 0), j0) = c := by
      intro s j0 c
      cases s
      · simp only [tap, Bool.false_eq_true, ite_false]
        rw [hw7_T0 j0 c, List.any_eq_true]
        constructor
        · rintro ⟨d, _, hreach⟩
          obtain ⟨p, hpj, hp_perm, hp_step⟩ := (fwd_and_bwd_iff_full_path h l permF j0 (c, d)).mp hreach
          have hABp : ∀ j, A j (p j).1 = true ∧ B j (botColor h (p j).1 (p j).2) = true :=
            fun j => Bool.and_eq_true _ _ |>.mp (hp_perm j)
          obtain ⟨f, hprop, hABf, hf_ends⟩ := state_path_to_coloring h l A B p hABp hp_step
          exact ⟨f, ⟨hprop, hABf⟩, by rw [(hf_ends j0).1, hpj]⟩
        · rintro ⟨f, ⟨hprop, hABf⟩, hfc⟩
          obtain ⟨p, hp_ends, hp_AB, hp_step⟩ := coloring_to_state_path h l A B f hprop hABf
          have hp_perm : ∀ j, permF j (p j) = true :=
            fun j => Bool.and_eq_true _ _ |>.mpr (hp_AB j)
          refine ⟨(p j0).2, List.mem_finRange _, ?_⟩
          rw [fwd_and_bwd_iff_full_path]
          refine ⟨p, Prod.ext ((hp_ends j0).1.trans hfc) rfl, hp_perm, hp_step⟩
      · simp only [tap, ite_true]
        rw [hw7_T1 j0 c, List.any_eq_true]
        constructor
        · rintro ⟨d, _, hreach⟩
          obtain ⟨p, hpj, hp_perm, hp_step⟩ :=
            (fwd_and_bwd_iff_full_path h l permF j0 (topOfBot h c d, d)).mp hreach
          have hABp : ∀ j, A j (p j).1 = true ∧ B j (botColor h (p j).1 (p j).2) = true :=
            fun j => Bool.and_eq_true _ _ |>.mp (hp_perm j)
          obtain ⟨f, hprop, hABf, hf_ends⟩ := state_path_to_coloring h l A B p hABp hp_step
          refine ⟨f, ⟨hprop, hABf⟩, ?_⟩
          rw [(hf_ends j0).2, hpj, botColor_topOfBot]
        · rintro ⟨f, ⟨hprop, hABf⟩, hfc⟩
          obtain ⟨p, hp_ends, hp_AB, hp_step⟩ := coloring_to_state_path h l A B f hprop hABf
          have hp_perm : ∀ j, permF j (p j) = true :=
            fun j => Bool.and_eq_true _ _ |>.mpr (hp_AB j)
          refine ⟨(p j0).2, List.mem_finRange _, ?_⟩
          rw [fwd_and_bwd_iff_full_path]
          have htop_eq : (p j0).1 = topOfBot h c (p j0).2 := by
            rw [← hfc, ← (hp_ends j0).2, topOfBot_botColor]
          refine ⟨p, Prod.ext htop_eq rfl, hp_perm, hp_step⟩
    rw [hCwires]
    refine ⟨?_, htap_iff⟩
    change w7.getD resR.2 false = true ↔ _
    rw [orList_eval wireF rootList m6 w6 hw6_len hroot_lt hw6_F]
    have h67 : ∀ c : Fin 3, w6.getD ((resT0.2.getD 0 []).getD c.val wireF) false =
        w7.getD (tap false ⟨0, Nat.succ_pos l⟩ c) false := by
      intro c
      have hlt := hpT0.2.2.2.1 0 (Nat.succ_pos l) c
      have hlt6 : (resT0.2.getD 0 []).getD c.val wireF < w6.length := by
        rw [hw6_len]; exact lt_of_lt_of_le hlt hm5_le_m6
      simp only [tap, Bool.false_eq_true, ite_false]
      rw [getD_wiresFrom_lt resR.1 w6 _ hlt6]
    simp only [rootList, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    rw [h67 ⟨0, by decide⟩, h67 ⟨1, by decide⟩, h67 ⟨2, by decide⟩,
      htap_iff false ⟨0, Nat.succ_pos l⟩ ⟨0, by decide⟩,
      htap_iff false ⟨0, Nat.succ_pos l⟩ ⟨1, by decide⟩,
      htap_iff false ⟨0, Nat.succ_pos l⟩ ⟨2, by decide⟩]
    constructor
    · rintro (⟨f, hf, _⟩ | ⟨f, hf, _⟩ | ⟨f, hf, _⟩) <;> exact ⟨f, hf⟩
    · rintro ⟨f, hf⟩
      have hval := (f (0, ⟨0, Nat.succ_pos l⟩)).isLt
      match hc : f (0, ⟨0, Nat.succ_pos l⟩) with
      | ⟨0, _⟩ => exact Or.inl ⟨f, hf, hc⟩
      | ⟨1, _⟩ => exact Or.inr (Or.inl ⟨f, hf, hc⟩)
      | ⟨2, _⟩ => exact Or.inr (Or.inr ⟨f, hf, hc⟩)
