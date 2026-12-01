import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73478_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def localValue (w : List Bool) (o : Option Nat) : Bool :=
  (o.map (fun i => w.getD i false)).getD false

private def nextW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private def localReduced (op : GateOp) (refs : List (Option Nat)) : Option Nat ⊕ Gate :=
  if none ∈ refs then
    match op with
    | .and => .inl none
    | _ => .inl (refs.filterMap id).head?
  else .inr ⟨op, refs.filterMap id⟩

private theorem reduce_value (op : GateOp) (refs : List (Option Nat)) (w : List Bool)
    (ho : op ∈ ({GateOp.and, GateOp.or} : Set _)) (hlen : refs.length ≤ 2) :
    (match localReduced op refs with
    | .inl o => localValue w o
    | .inr g => g.op.eval (g.inputs.map (fun i => w.getD i false))) =
    op.eval (refs.map (localValue w)) := by
  rcases ho with rfl | rfl <;>
    cases refs with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => cases a <;> simp [localReduced, localValue, GateOp.eval]
      | cons b tail =>
        cases tail with
        | nil => cases a <;> cases b <;> simp [localReduced, localValue, GateOp.eval]
        | cons c tail => simp at hlen

private structure TwinState where
  code : List Gate
  refs : List (Option Nat)

private def remap (s : TwinState) (g : Gate) :=
  g.inputs.map (fun i => s.refs.getD i none)

private def advance (b : Nat) (s : TwinState) (g : Gate) : TwinState :=
  match localReduced g.op (remap s g) with
  | .inl o => ⟨s.code, s.refs ++ [o]⟩
  | .inr g' => ⟨s.code ++ [g'], s.refs ++ [some (b + s.code.length)]⟩

private def Bounded (b : Nat) (refs : List (Option Nat)) : Prop :=
  ∀ i, some i ∈ refs → i < b

private theorem remap_bound {b : Nat} {s : TwinState} (hb : Bounded b s.refs)
    (g : Gate) : Bounded b (remap s g) := by
  intro i hi
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
  apply hb i
  by_cases hjl : j < s.refs.length
  · have hj' : s.refs[j] = some i := by simpa [List.getD_eq_getElem?_getD, hjl] using hj
    exact hj' ▸ List.getElem_mem hjl
  · simp [List.getD_eq_getElem?_getD, hjl] at hj

private theorem get_map_val (s : List (Option Nat)) (w : List Bool) (i : Nat) :
    (s.map (localValue w)).getD i false = localValue w (s.getD i none) := by
  by_cases hi : i < s.length <;> simp [List.getD_eq_getElem?_getD, hi, localValue]

private theorem val_append {w : List Bool} (v : Bool) {o : Option Nat}
    (ho : ∀ i, o = some i → i < w.length) :
    localValue (w ++ [v]) o = localValue w o := by
  cases o with
  | none => rfl
  | some i =>
    simp [localValue, List.getD_eq_getElem?_getD, List.getElem?_append_left (ho i rfl)]

private theorem back_append (b : Nat) (gs : List Gate) (g : Gate)
    (hprev : ReadsBack b ⟨gs, 0⟩) (hlast : ∀ i ∈ g.inputs, i < b + gs.length) :
    ReadsBack b ⟨gs ++ [g], 0⟩ := by
  intro j hj i hi
  change j < (gs ++ [g]).length at hj
  by_cases hjp : j < gs.length
  · apply hprev j hjp i
    simpa [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hjp] using hi
  · have hj' : j = gs.length := by simp at hj; omega
    subst j
    apply hlast i
    simpa [gateAt, List.getD_eq_getElem?_getD] using hi

private def Safe (b : Nat) (s : TwinState) : Prop :=
  Bounded (b + s.code.length) s.refs ∧
  Monotone2 ⟨s.code, 0⟩ ∧ ReadsBack b ⟨s.code, 0⟩

private theorem safe_step {b : Nat} {s : TwinState} (h : Safe b s) (g : Gate)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2) :
    Safe b (advance b s g) := by
  obtain ⟨hb, hmono, hback⟩ := h
  have hr := remap_bound hb g
  have harg (i : Nat) (hi : i ∈ (remap s g).filterMap id) : i < b + s.code.length := by
    obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hi
    exact hr i (he ▸ ho)
  by_cases hn : none ∈ remap s g
  · have aliasSafe (o : Option Nat) (ho : ∀ i, o = some i → i < b + s.code.length) :
        Safe b ⟨s.code, s.refs ++ [o]⟩ := by
      refine ⟨?_, hmono, hback⟩
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hb _ hi
      · exact ho i (List.mem_singleton.mp hi).symm
    rcases hm.1 with ha | ha
    · change g.op = .and at ha
      simp only [advance, localReduced, hn, ↓reduceIte, ha]
      exact aliasSafe none (by simp)
    · change g.op = .or at ha
      simp only [advance, localReduced, hn, ↓reduceIte, ha]
      apply aliasSafe
      intro i hi
      exact harg i (List.mem_of_mem_head? (Option.mem_def.mpr hi))
  · simp only [advance, localReduced, hn, ↓reduceIte]
    refine ⟨?_, ?_, back_append _ _ _ hback harg⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · have hlt := hb _ hi
        simp; omega
      · simp at hi
        simp [hi]
    · intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hmono k hk
      · obtain rfl := List.mem_singleton.mp hk
        exact ⟨hm.1, (List.length_filterMap_le ..).trans (by simpa [remap] using hm.2)⟩

private theorem length_next (gs : List Gate) (x : List Bool) :
    (gs.foldl nextW x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih, nextW, Nat.add_comm, Nat.add_left_comm]

private theorem step_sem {b : Nat} (x : List Bool) (hx : x.length = b) (s : TwinState)
    (hb : Bounded (b+s.code.length) s.refs) (g : Gate)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2) :
    let u := advance b s g
    u.refs.map (localValue (u.code.foldl nextW x)) =
      nextW (s.refs.map (localValue (s.code.foldl nextW x))) g := by
  let w := s.code.foldl nextW x
  have hw : w.length = b + s.code.length := by simp [w, length_next, hx]
  have hr := reduce_value g.op (remap s g) w hm.1 (by simpa [remap] using hm.2)
  have eqval :
      (g.inputs.map (fun i => (s.refs.map (localValue w)).getD i false)) =
      (remap s g).map (localValue w) := by
    simp only [remap, List.map_map, Function.comp_def]
    exact List.map_congr_left fun i _ => get_map_val _ _ i
  cases he : localReduced g.op (remap s g) with
  | inl o =>
    simp only [he] at hr
    simp only [advance, he, List.map_append, List.map_cons, List.map_nil, nextW]
    change _ = s.refs.map (localValue w) ++ [g.op.eval _]
    rw [eqval, hr]
  | inr g' =>
    simp only [he] at hr
    let v := g'.op.eval (g'.inputs.map (fun i => w.getD i false))
    have eqpre : s.refs.map (localValue (w ++ [v])) = s.refs.map (localValue w) := by
      apply List.map_congr_left
      intro o ho
      exact val_append v (fun i hi => hw ▸ hb i (hi ▸ ho))
    have eqlast : localValue (w ++ [v]) (some (b+s.code.length)) = v := by
      simp [localValue, ← hw, List.getD_eq_getElem?_getD]
    simp only [advance, he, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.map_append, List.map_cons, List.map_nil, nextW]
    change s.refs.map (localValue (w ++ [v])) ++ [localValue (w ++ [v]) (some _)] =
      s.refs.map (localValue w) ++ [g.op.eval _]
    rw [eqpre, eqlast, eqval]
    exact congrArg (fun bit => s.refs.map (localValue w) ++ [bit]) hr

private theorem run_safe (b : Nat) (gs : List Gate) (s : TwinState) (h : Safe b s)
    (hm : Monotone2 ⟨gs, 0⟩) : Safe b (gs.foldl (advance b) s) := by
  induction gs generalizing s with
  | nil => exact h
  | cons g gs ih =>
    exact ih (advance b s g) (safe_step h g (hm g List.mem_cons_self))
      (fun k hk => hm k (List.mem_cons_of_mem _ hk))

private theorem run_sem (b : Nat) (x : List Bool) (hx : x.length = b) (gs : List Gate)
    (s : TwinState) (h : Safe b s) (hm : Monotone2 ⟨gs, 0⟩) :
    let u := gs.foldl (advance b) s
    u.refs.map (localValue (u.code.foldl nextW x)) =
      gs.foldl nextW (s.refs.map (localValue (s.code.foldl nextW x))) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    have hg := hm g List.mem_cons_self
    have ht : Monotone2 ⟨gs, 0⟩ := fun k hk => hm k (List.mem_cons_of_mem _ hk)
    have eh := step_sem x hx s h.1 g hg
    exact (ih (advance b s g) (safe_step h g hg) ht).trans (congrArg (List.foldl nextW · gs) eh)

private theorem advance_count (b : Nat) (s : TwinState) (g : Gate) :
    (advance b s g).code.length ≤ s.code.length + 1 := by
  unfold advance
  cases localReduced g.op (remap s g) <;> simp

private theorem run_count (b : Nat) (gs : List Gate) (s : TwinState) :
    (gs.foldl (advance b) s).code.length ≤ s.code.length + gs.length := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih =>
    have h1 := advance_count b s g
    have h2 := ih (advance b s g)
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem run_save (b k : Nat) (gs : List Gate) (s : TwinState) (hk : k < s.refs.length)
    (hn : s.refs.getD k none = none) (hr : ∃ g ∈ gs, k ∈ g.inputs) :
    (gs.foldl (advance b) s).code.length + 1 ≤ s.code.length + gs.length := by
  induction gs generalizing s with
  | nil => simp at hr
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    by_cases hg : k ∈ g.inputs
    · have hnone : none ∈ remap s g := List.mem_map.mpr ⟨k, hg, hn⟩
      have hc : (advance b s g).code.length = s.code.length := by
        cases ho : g.op <;> simp [advance, localReduced, hnone, ho]
      have hrest := run_count b gs (advance b s g)
      omega
    · obtain ⟨gi, hgi, hread⟩ := hr
      have htail : gi ∈ gs := (List.mem_cons.mp hgi).resolve_left (fun e => hg (e ▸ hread))
      have hpin : k < (advance b s g).refs.length ∧ (advance b s g).refs.getD k none = none := by
        have hkeep (v : Option Nat) : k < (s.refs ++ [v]).length ∧
            (s.refs ++ [v]).getD k none = none := by
          refine ⟨by simp; omega, ?_⟩
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk] using hn
        unfold advance
        cases localReduced g.op (remap s g) <;> apply hkeep
      have hres := ih (advance b s g) hpin.1 hpin.2 ⟨gi, htail, hread⟩
      have hcost := advance_count b s g
      omega

theorem restrict_one (b : ℕ) (σ : List (Option ℕ)) (C : Circuit) (k : ℕ)
    (hm : Monotone2 C) (hσ : ∀ i, some i ∈ σ → i < b) (hk : k < σ.length)
    (hn : σ.getD k none = none) (hr : ∃ g ∈ C.gates, k ∈ g.inputs) :
    ∃ D : Circuit, Monotone2 D ∧ ReadsBack b D ∧ D.size + 1 ≤ C.size ∧
      ∀ x : List Bool, x.length = b →
        D.eval x = C.eval (σ.map (fun o => (o.map (fun i => x.getD i false)).getD false)) := by
  let s : TwinState := ⟨[], σ⟩
  let u := C.gates.foldl (advance b) s
  have hs : Safe b s := ⟨by simpa [s, Bounded] using hσ, by intro g hg; contradiction,
    by intro j hj; contradiction⟩
  have hm' : Monotone2 ⟨C.gates, 0⟩ := hm
  have hu : Safe b u := run_safe b C.gates s hs hm'
  let out := u.refs.getD C.output none
  let D : Circuit := ⟨u.code, out.getD (b+u.code.length)⟩
  refine ⟨D, hu.2.1, hu.2.2, ?_, ?_⟩
  · simpa [D, u, s, Circuit.size] using run_save b k C.gates s hk hn hr
  · intro x hx
    have h := run_sem b x hx C.gates s hs hm'
    change u.refs.map (localValue (u.code.foldl nextW x)) =
      C.gates.foldl nextW (σ.map (localValue x)) at h
    change (u.code.foldl nextW x).getD (out.getD (b+u.code.length)) false =
      (C.gates.foldl nextW (σ.map (localValue x))).getD C.output false
    rw [← h, get_map_val]
    change _ = localValue _ out
    cases he : out with
    | some i => rfl
    | none =>
      have hlen := length_next u.code x
      simp [hx] at hlen
      simp [localValue, List.getD_eq_getElem?_getD, hlen]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private abbrev Except (p : Nat) (x y : List Bool) : Prop :=
  ∀ i, i ≠ p → x.getD i false = true → y.getD i false = true

private theorem gate_mono_off {p : Nat} {x y : List Bool} (h : Except p x y) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or) (hn : p ∉ g.inputs) :
    g.op.eval (g.inputs.map (fun i => x.getD i false)) = true →
      g.op.eval (g.inputs.map (fun i => y.getD i false)) = true := by
  rcases hop with h1|h1
  · simp only [h1, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro hall i hi
    exact h i (by rintro rfl; exact hn hi) (hall i hi)
  · simp only [h1, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i,hi,hx⟩
    exact ⟨i,hi,h i (by rintro rfl; exact hn hi) hx⟩

private theorem append_off {p : Nat} {x y : List Bool} (h : Except p x y) (hlen : x.length = y.length)
    {a b : Bool} (hab : a=true → b=true) : Except p (x++[a]) (y++[b]) := by
  intro i hi
  by_cases hh : i < x.length
  · simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hh,
        List.getElem?_append_left (hlen ▸ hh)] using h i hi
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_gt hh),
        List.getElem?_append_right (hlen ▸ Nat.le_of_not_gt hh), ← hlen]
    cases i-x.length with
    | zero => exact hab
    | succ j => simp

private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem fold_off {p : Nat} (gs : List Gate) (x y : List Bool) (hlen : x.length=y.length)
    (hx : Except p x y) (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ p ∉ g.inputs) :
    Except p (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact hx
  | cons g gs ih =>
    have h₁ := hg g (by simp)
    apply ih (step x g) (step y g) (by simp [step,hlen])
    · exact append_off hx hlen (gate_mono_off hx g h₁.1 h₁.2)
    · intro a ha; exact hg a (List.mem_cons_of_mem _ ha)

theorem pin_read_of_sep {C : Circuit} {p : Nat} {x y : List Bool} (hm : Monotone2 C)
    (ho : C.output ≠ p) (hlen : x.length=y.length)
    (hxy : ∀ i, i ≠ p → x.getD i false = true → y.getD i false = true)
    (hx : C.eval x = true) (hy : C.eval y = false) : ∃ g ∈ C.gates, p ∈ g.inputs := by
  by_contra hn
  have hgs : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ p ∉ g.inputs := by
    intro g hg
    exact ⟨(hm g hg).1, fun h => hn ⟨g,hg,h⟩⟩
  have h := fold_off C.gates x y hlen hxy hgs C.output ho hx
  change C.eval y = true at h
  simp [hy] at h

private theorem fold_raw (gs : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (gs.foldl step x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (gs.foldl step (step x g)).getD i false = _
    rw [ih (step x g) (by simp [step]; omega)]
    simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem eval_raw_eq (C : Circuit) (x : List Bool) (h : C.output < x.length) :
    C.eval x = x.getD C.output false := fold_raw C.gates x C.output h

theorem output_ne_of_mismatch {n m : Nat} {C : Circuit} {A : Fin n → Fin m → Bool}
    (hr : Represents A C) (p : Nat) (hp : p < n+m) (u : Fin n) (v : Fin m)
    (hne : (oneEach u v).getD p false ≠ A u v) : C.output ≠ p := by
  intro ho
  have h := eval_raw_eq C (oneEach u v) (by simpa [oneEach,ho] using hp)
  rw [hr,ho] at h
  exact hne h.symm

theorem oneEach_pin {n m : Nat} (u : Fin n) (v : Fin m) (i : Nat) :
    (oneEach u v).getD i false = true ↔ i = u.val ∨ i = n+v.val := by
  simp only [oneEach, List.getD_eq_getElem?_getD]
  by_cases h : i < n
  · have hne : i ≠ n+v.val := by omega
    rw [List.getElem?_append_left (by simpa using h)]
    simp [h,Fin.ext_iff,hne]
  · have hn : n ≤ i := by omega
    have hne : i ≠ u.val := by have := u.isLt; omega
    rw [List.getElem?_append_right (by simpa using hn)]
    simp only [List.length_ofFn, List.getElem?_ofFn]
    split <;> rename_i hcase
    · simp [Fin.ext_iff, hne]; omega
    · simp [hne]; omega

theorem row_pin_read {n m : Nat} {A : Fin n → Fin m → Bool} {C : Circuit}
    (hm : Monotone2 C) (hr : Represents A C) (u u' : Fin n) (v : Fin m)
    (yes : A u v = true) (no : A u' v = false) (ho : C.output ≠ u.val) :
    ∃ g ∈ C.gates, u.val ∈ g.inputs := by
  apply pin_read_of_sep hm ho (x := oneEach u v) (y := oneEach u' v) (by simp [oneEach])
  · intro i hi hx
    rcases (oneEach_pin _ _ _).mp hx with eq|eq
    · contradiction
    · exact (oneEach_pin _ _ _).mpr (Or.inr eq)
  · rw [hr,yes]
  · rw [hr,no]

theorem column_pin_read {n m : Nat} {A : Fin n → Fin m → Bool} {C : Circuit}
    (hm : Monotone2 C) (hr : Represents A C) (u : Fin n) (v v' : Fin m)
    (yes : A u v = true) (no : A u v' = false) (ho : C.output ≠ n+v.val) :
    ∃ g ∈ C.gates, n+v.val ∈ g.inputs := by
  apply pin_read_of_sep hm ho (x := oneEach u v) (y := oneEach u v') (by simp [oneEach])
  · intro i hi hx
    rcases (oneEach_pin _ _ _).mp hx with eq|eq
    · exact (oneEach_pin _ _ _).mpr (Or.inl eq)
    · contradiction
  · rw [hr,yes]
  · rw [hr,no]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def packed {n m : Nat} (bits : Nat) (u : Fin n) (v : Fin m) : Bool :=
  bits.testBit (m * u.val + v.val)

private theorem reduce_matrix {n m nr nc : Nat} {A : Fin n → Fin m → Bool}
    {B : Fin nr → Fin nc → Bool} {C : Circuit}
    (hm : Monotone2 C) (hr : Represents A C)
    (p : Nat) (σ : List (Option Nat)) (row : Fin nr → Fin n) (col : Fin nc → Fin m)
    (hb : ∀ i, some i ∈ σ → i < nr + nc) (hp : p < σ.length)
    (hd : σ.getD p none = none) (hread : ∃ g ∈ C.gates, p ∈ g.inputs)
    (inputs : ∀ u v, σ.map (fun o => (o.map (fun i => (oneEach u v).getD i false)).getD false)
      = oneEach (row u) (col v))
    (table : ∀ u v, A (row u) (col v) = B u v) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + 1 ≤ C.size ∧ Represents B D := by
  obtain ⟨D, hD, _, hs, he⟩ := restrict_one (nr+nc) σ C p hm hb hp hd hread
  refine ⟨D, hD, hs, ?_⟩
  intro u v
  rw [he (oneEach u v) (by simp [oneEach]), inputs, hr, table]

private theorem bank_reduction_1 {C : Circuit} (hm : Monotone2 C)
    (hr : Represents (@packed 5 5 24618281) C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + 1 ≤ C.size ∧ Represents (@packed 4 5 769321) D := by
  have hneq := output_ne_of_mismatch hr 2 (by decide) 0 0 (by decide)
  have huse := row_pin_read hm hr 2 4 3 (by decide) (by decide) hneq
  apply reduce_matrix hm hr 2 [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6, some 7, some 8]
    (2 : Fin 5).succAbove id _ (by decide) (by decide) huse (by decide) (by decide)
  intro i hi
  simp at hi
  omega

private theorem bank_reduction_2 {C : Circuit} (hm : Monotone2 C)
    (hr : Represents (@packed 4 5 769321) C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + 1 ≤ C.size ∧ Represents (@packed 3 5 24041) D := by
  have hneq := output_ne_of_mismatch hr 1 (by decide) 0 0 (by decide)
  have huse := row_pin_read hm hr 1 3 3 (by decide) (by decide) hneq
  apply reduce_matrix hm hr 1 [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6, some 7]
    (1 : Fin 4).succAbove id _ (by decide) (by decide) huse (by decide) (by decide)
  intro i hi
  simp at hi
  omega

private theorem bank_reduction_3 {C : Circuit} (hm : Monotone2 C)
    (hr : Represents (@packed 3 5 24041) C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + 1 ≤ C.size ∧ Represents (@packed 3 4 2933) D := by
  have hneq := output_ne_of_mismatch hr 5 (by decide) 0 0 (by decide)
  have huse := column_pin_read hm hr 1 2 4 (by decide) (by decide) hneq
  apply reduce_matrix hm hr 5 [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]
    id (2 : Fin 5).succAbove _ (by decide) (by decide) huse (by decide) (by decide)
  intro i hi
  simp at hi
  omega

private theorem bank_reduction_4 {C : Circuit} (hm : Monotone2 C)
    (hr : Represents (@packed 3 4 2933) C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + 1 ≤ C.size ∧ Represents (@packed 3 3 346) D := by
  have hneq := output_ne_of_mismatch hr 3 (by decide) 0 2 (by decide)
  have huse := column_pin_read hm hr 0 0 1 (by decide) (by decide) hneq
  apply reduce_matrix hm hr 3 [some 0, some 1, some 2, none, some 3, some 4, some 5]
    id (0 : Fin 4).succAbove _ (by decide) (by decide) huse (by decide) (by decide)
  intro i hi
  simp at hi
  omega

theorem reduced_core {C : Circuit} (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hr : Represents (@packed 5 5 24618281) C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ 6 ∧ Represents (@packed 3 3 346) D := by
  obtain ⟨D₁, h₁, s₁, r₁⟩ := bank_reduction_1 hm hr
  obtain ⟨D₂, h₂, s₂, r₂⟩ := bank_reduction_2 h₁ r₁
  obtain ⟨D₃, h₃, s₃, r₃⟩ := bank_reduction_3 h₂ r₂
  obtain ⟨D₄, h₄, s₄, r₄⟩ := bank_reduction_4 h₃ r₃
  exact ⟨D₄, h₄, by omega, r₄⟩

namespace Path346

abbrev State := List Nat × Bool
def goal : Nat := 346
def start : State := ([7,56,73,146,292,448],true)
def positives := [1,3,4,6,8]
def negatives := [0,2,5,7]

def separates (ws : List Nat) : Bool :=
  positives.all fun p => negatives.all fun q =>
    ws.any fun w => w.testBit p && !(w.testBit q)

def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map (fun (a,rest) => (a,x::rest))

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x::xs => if a ≤ x then a::x::xs else x::ins a xs

def sort : List Nat → List Nat
  | [] => []
  | x::xs => ins x (sort xs)

def outcomes (spare : Bool) (a b w : Nat) (other : List Nat) : List State :=
  [(sort (w::other), spare)] ++
  (if spare then [(sort (a::w::other),false),(sort (b::w::other),false)] else [])

def rawNext (s : State) : List State :=
  (picks s.1).flatMap (fun (a,rest) =>
    (picks rest).flatMap (fun (b,other) =>
      (outcomes s.2 a b (a &&& b) other) ++ (outcomes s.2 a b (a ||| b) other)))

def next (s : State) : List State := (rawNext s).filter (fun n => separates n.1)
def frontier : Nat → List State
  | 0 => [start]
  | n+1 => ((frontier n).flatMap next).eraseDups

inductive Reach : Nat → State → Prop
  | init : Reach 0 start
  | step {n s t} : Reach n s → t ∈ rawNext s → separates t.1 = true → Reach (n+1) t

theorem frontier_complete {n s} (h : Reach n s) : s ∈ frontier n := by
  induction h with
  | init => simp [frontier]
  | @step n s t _ member live ih =>
    simp only [frontier, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨s,ih,List.mem_filter.mpr ⟨member,live⟩⟩

theorem separates_iff {ws : List Nat} :
    separates ws = true ↔ ∀ p ∈ positives, ∀ q ∈ negatives,
      ∃ w ∈ ws, w.testBit p = true ∧ w.testBit q = false := by
  simp [separates,List.all_eq_true,List.any_eq_true]

private theorem separates_perm {xs ys : List Nat} (h : xs.Perm ys) :
    separates xs = true ↔ separates ys = true := by
  rw [separates_iff,separates_iff]
  constructor <;> intro f p hp q hq <;> obtain ⟨w,hw,pos,neg⟩ := f p hp q hq
  · exact ⟨w,h.mem_iff.mp hw,pos,neg⟩
  · exact ⟨w,h.mem_iff.mpr hw,pos,neg⟩

private theorem ins_perm (a : Nat) (xs : List Nat) : (ins a xs).Perm (a::xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : a≤x
    · simp [ins,h]
    · simpa only [ins,ite_eq_right h] using (ih.cons x).trans (List.Perm.swap a x xs)

private theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (ins_perm x _).trans (ih.cons x)

private theorem pick_erase {a : Nat} {xs : List Nat} (h : a∈xs) : (a,xs.erase a) ∈ picks xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases eq : x=a
    · subst x; simp [picks]
    · have neq : ¬ (x==a)=true := by simpa using eq
      rw [List.erase_cons_tail neq]
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨(a,xs.erase a), ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq)), rfl⟩

def kept (b : Bool) (a : Nat) (xs : List Nat) : List Nat := if b then a::xs else xs

theorem reach_step_perm {n s a b r} (live : Reach n s) (shape : s.1.Perm (a::b::r))
    (isAnd ka kb : Bool) (one : (ka && kb) = false) (free : (ka || kb) = true → s.2=true)
    (sep : separates ((if isAnd then a &&& b else a ||| b) :: kept ka a (kept kb b r)) = true) :
    ∃ ns, Reach (n+1) ns ∧
      ns.1.Perm ((if isAnd then a &&& b else a ||| b) :: kept ka a (kept kb b r)) ∧
      ns.2 = (if ka || kb then false else s.2) := by
  let w := if isAnd then a &&& b else a ||| b
  let rest := s.1.erase a
  let other := rest.erase b
  have ha : a∈s.1 := shape.mem_iff.mpr (by simp)
  have pr : rest.Perm (b::r) := by simpa only [rest,List.erase_cons_head] using shape.erase a
  have hb : b∈rest := pr.mem_iff.mpr (by simp)
  have po : other.Perm r := by simpa only [other,List.erase_cons_head] using pr.erase b
  have build (ns : State) (chosen : ns ∈ outcomes s.2 a b w other)
      (pm : ns.1.Perm (w::kept ka a (kept kb b r)))
      (flag : ns.2 = (if ka || kb then false else s.2)) :
      ∃ ns, Reach (n+1) ns ∧ ns.1.Perm (w::kept ka a (kept kb b r)) ∧
        ns.2 = (if ka || kb then false else s.2) := by
    refine ⟨ns, Reach.step live ?_ ((separates_perm pm).mpr sep), pm, flag⟩
    apply List.mem_flatMap.mpr
    refine ⟨(a,rest),pick_erase ha,List.mem_flatMap.mpr ⟨(b,other),pick_erase hb,?_⟩⟩
    cases isAnd
    · exact List.mem_append_right _ chosen
    · exact List.mem_append_left _ chosen
  change ∃ ns, Reach (n+1) ns ∧ ns.1.Perm (w::kept ka a (kept kb b r)) ∧ _
  cases ka <;> cases kb
  · exact build (sort (w::other),s.2) (by simp [outcomes]) ((sort_perm _).trans (po.cons w)) rfl
  · have fr := free rfl
    refine build (sort (b::w::other),false) (by simp [outcomes,fr]) ?_ rfl
    exact (sort_perm _).trans ((List.Perm.swap w b other).trans ((po.cons b).cons w))
  · have fr := free rfl
    refine build (sort (a::w::other),false) (by simp [outcomes,fr]) ?_ rfl
    exact (sort_perm _).trans ((List.Perm.swap w a other).trans ((po.cons a).cons w))
  · contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem solutions : (List.range 7).all (fun n =>
    (frontier n).all (fun s => !(s.1.contains goal))) = true := by
  decide +kernel

theorem excludes {n s} (h : n ≤ 6) (live : Reach n s) : goal ∉ s.1 := by
  have at_n := List.all_eq_true.mp solutions n (List.mem_range.mpr (by omega))
  have at_s := List.all_eq_true.mp at_n s (frontier_complete live)
  simpa using at_s

end Path346

namespace Path346.Bridge

def bin (andGate : Bool) (a b : Nat) : Nat := if andGate then a &&& b else a ||| b

def keep (k : Bool) (a : Nat) (xs : List Nat) := if k then a :: xs else xs

inductive Gen (target : Nat) : Nat → List Nat → Prop
  | done {pool} (h : target ∈ pool) : Gen target 0 pool
  | step {n pool a b} (andGate : Bool) (ha : a ∈ pool) (hb : b ∈ pool)
      (next : Gen target n (bin andGate a b :: pool)) : Gen target (n+1) pool

inductive Run (target : Nat) : Nat → List Nat → Prop
  | done : Run target 0 [target]
  | perm {n xs ys} (h : xs.Perm ys) (run : Run target n xs) : Run target n ys
  | step {n rest a b} (andGate ka kb : Bool)
      (next : Run target n (bin andGate a b :: keep ka a (keep kb b rest))) :
      Run target (n+1) (a :: b :: rest)

private theorem splitOut (x : Nat) (rs : List Nat) :
    rs.Perm (keep (decide (x ∈ rs)) x (rs.erase x)) := by
  by_cases h : x ∈ rs
  · simpa [keep,h] using List.perm_cons_erase h
  · simp [keep,h,List.erase_of_not_mem h]

private theorem keep_perm (k : Bool) (a : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    (keep k a xs).Perm (keep k a ys) := by
  cases k
  · exact h
  · exact h.cons a

theorem trim {target n pool} (proof : Gen target n pool) :
    ∃ t ≤ n, ∃ xs : List Nat, xs ⊆ pool ∧ xs.Nodup ∧ Run target t xs := by
  induction proof with
  | done h => exact ⟨0, Nat.le_refl _, [_], by simpa, by simp, .done⟩
  | @step n pool a b c ha hb _ ih =>
    obtain ⟨t, ht, xs, sub, unique, run⟩ := ih
    let z := bin c a b
    by_cases needed : z ∈ xs
    · by_cases old : z ∈ pool
      · exact ⟨t,by omega,xs,fun w hw => (List.mem_cons.mp (sub hw)).elim (fun e => e ▸ old) id,unique,run⟩
      have diff : a ≠ b := by
        rintro rfl
        cases c <;> simp [z,bin] at old <;> contradiction
      let tail := xs.erase z
      have unTail : tail.Nodup := unique.erase _
      have subTail : tail ⊆ pool := by
        intro w hw
        obtain ⟨other, mem⟩ := unique.mem_erase_iff.mp hw
        exact (List.mem_cons.mp (sub mem)).resolve_left other
      let tA := tail.erase a
      let rest := tA.erase b
      have unA : tA.Nodup := unTail.erase _
      have unRest : rest.Nodup := unA.erase _
      have noA : a ∉ rest := fun h => (unTail.mem_erase_iff.mp (List.mem_of_mem_erase h)).1 rfl
      have noB : b ∉ rest := fun h => (unA.mem_erase_iff.mp h).1 rfl
      have subRest : rest ⊆ pool := fun _ h => subTail (List.mem_of_mem_erase (List.mem_of_mem_erase h))
      let ka := decide (a ∈ tail)
      let kb := decide (b ∈ tA)
      have split : tail.Perm (keep ka a (keep kb b rest)) :=
        (splitOut a tail).trans (keep_perm ka a (splitOut b tA))
      have post : Run target t (z :: keep ka a (keep kb b rest)) :=
        .perm ((List.perm_cons_erase needed).trans <| split.cons z) run
      refine ⟨t+1,by omega,a::b::rest,?_,?_,.step c ka kb post⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ha
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hb
        · exact subRest hw
      · simpa [List.nodup_cons,diff,noA,noB] using unRest
    · refine ⟨t,by omega,xs,?_,unique,run⟩
      intro w hw
      exact (List.mem_cons.mp (sub hw)).resolve_left (fun h => needed (by simpa only [z, ← h] using hw))

private theorem bin_witness {a b p q : Nat} (op : Bool)
    (hp : (bin op a b).testBit p = true) (hq : (bin op a b).testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨
    (b.testBit p = true ∧ b.testBit q = false) := by
  cases op <;> simp only [bin,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or] at hp hq
  all_goals
    cases ap : a.testBit p <;> cases aq : a.testBit q <;> cases bp : b.testBit p <;>
      cases bq : b.testBit q <;> simp_all

private theorem keep_sub {ka kb : Bool} {a b w : Nat} {r : List Nat}
    (h : w ∈ keep ka a (keep kb b r)) : w ∈ a::b::r := by
  cases ka <;> cases kb <;> simp_all [keep]
  tauto

theorem separating {target n ws} (run : Run target n ws) (p q : Nat)
    (hp : target.testBit p = true) (hq : target.testBit q = false) :
    ∃ w ∈ ws, w.testBit p = true ∧ w.testBit q = false := by
  induction run with
  | done => exact ⟨target,by simp,hp,hq⟩
  | perm h _ ih =>
    obtain ⟨w,mem,hpos,hneg⟩ := ih
    exact ⟨w,h.mem_iff.mp mem,hpos,hneg⟩
  | @step n r a b op ka kb _ ih =>
    obtain ⟨w,mem,hpos,hneg⟩ := ih
    rcases List.mem_cons.mp mem with rfl | mem
    · rcases bin_witness op hpos hneg with ha | hb
      · exact ⟨a,by simp,ha⟩
      · exact ⟨b,by simp,hb⟩
    · exact ⟨w,keep_sub mem,hpos,hneg⟩

private theorem step_separates {n ws} (run : Run goal n ws) : separates ws = true := by
  apply separates_iff.mpr
  intro p hpos q hneg
  have ap : positives.all (goal.testBit ·) = true := by decide
  have aq : negatives.all (fun q => !(goal.testBit q)) = true := by decide
  exact separating run p q (List.all_eq_true.mp ap p hpos) (by simpa using List.all_eq_true.mp aq q hneg)

theorem length_budget {target n ws} (h : Run target n ws) : ws.length ≤ n+1 := by
  induction h with
  | done => simp
  | perm p _ ih => rwa [← p.length_eq]
  | @step n r a b c ka kb _ ih =>
    cases ka <;> cases kb <;> simp [keep] at * <;> omega

private theorem needed_pins {n xs} (sub : xs ⊆ start.1) (run : Run goal n xs) :
    start.1 ⊆ xs := by
  have cert : start.1.all (fun x => positives.any fun p => negatives.any fun q =>
      start.1.all fun w => !(w.testBit p && !(w.testBit q)) || (w == x)) = true := by decide
  intro x hx
  obtain ⟨p,hp,qp⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert x hx)
  obtain ⟨q,hq,wq⟩ := List.any_eq_true.mp qp
  obtain ⟨w,hw,wp,wfalse⟩ := separates_iff.mp (step_separates run) p hp q hq
  have same : w = x := by simpa [wp,wfalse] using List.all_eq_true.mp wq w (sub hw)
  simpa [← same] using hw

theorem simulate {n xs} (run : Run goal n xs) {d s} (live : Reach d s)
    (matchPool : s.1.Perm xs) (space : n+1 ≤ xs.length + s.2.toNat) :
    ∃ u, Reach (d+n) u ∧ goal ∈ u.1 := by
  induction run generalizing d s with
  | done => exact ⟨s,by simpa using live,matchPool.mem_iff.mpr (by simp)⟩
  | perm eq _ ih => exact ih live (matchPool.trans eq.symm) (by simpa [eq.length_eq] using space)
  | @step n r a b op ka kb next ih =>
    have room := length_budget next
    have limits : (ka && kb) = false ∧ ((ka || kb) = true → s.2 = true) := by
      cases flag : s.2 <;> cases ka <;> cases kb <;> simp_all [keep,Bool.toNat] <;> omega
    obtain ⟨ns, hl, same, flag⟩ := reach_step_perm live matchPool op ka kb limits.1 limits.2
      (step_separates next)
    have left : n+1 ≤ (bin op a b :: keep ka a (keep kb b r)).length + ns.2.toNat := by
      rw [flag]
      cases fs : s.2 <;> cases ka <;> cases kb <;> simp_all [keep,Bool.toNat]
    obtain ⟨u,hu,hu2⟩ := ih hl same left
    exact ⟨u,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hu,hu2⟩

theorem exclude_gen {n pool} (hn : n ≤ 6) (inputs : pool ⊆ start.1)
    (h : Gen goal n pool) : False := by
  obtain ⟨t, ht, xs, sub, nodup, run⟩ := trim h
  have forward : xs ⊆ start.1 := fun _ hw => inputs (sub hw)
  have both := needed_pins forward run
  have matchPool : start.1.Perm xs :=
    (List.perm_ext_iff_of_nodup (by decide) nodup).mpr (fun _ => ⟨fun h => both h, fun h => forward h⟩)
  have len : xs.length = 6 := matchPool.length_eq.symm
  have space : t+1 ≤ xs.length + start.2.toNat := by rw [len]; change t+1 ≤ 6+1; omega
  obtain ⟨u,reach,yes⟩ := simulate run Reach.init matchPool space
  exact excludes (by omega) reach yes

end Path346.Bridge

namespace Native346

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev Mask := BitVec 9

def pins : List Mask := [7,56,448,73,146,292]

def gateMask (g : Gate) (w : List Mask) : Mask :=
  match g.op with
  | .and => (g.inputs.map (fun i => w.getD i 0)).foldr (· &&& ·) (-1)
  | _ => (g.inputs.map (fun i => w.getD i 0)).foldr (· ||| ·) 0

def maskStep (w : List Mask) (g : Gate) : List Mask := w ++ [gateMask g w]

private def bit (p : Fin 9) (x : Mask) : Bool := x.getLsbD p.val

private theorem bit_read (p : Fin 9) (w : List Mask) (i : Nat) :
    bit p (w.getD i 0)=(w.map (bit p)).getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? <;> simp [bit]

private theorem fold_and (p : Fin 9) (xs : List Mask) :
    bit p (xs.foldr (· &&& ·) (-1)) = xs.all (bit p) := by
  induction xs with
  | nil => exact (by decide : ∀ i : Fin 9, bit i (-1) = true) p
  | cons a as ih =>
    simpa only [List.foldr_cons,bit,BitVec.getLsbD_and,List.all_cons] using
      congrArg (fun b => bit p a && b) ih

private theorem fold_or (p : Fin 9) (xs : List Mask) :
    bit p (xs.foldr (· ||| ·) 0) = xs.any (bit p) := by
  induction xs with
  | nil => simp [bit]
  | cons a as ih =>
    simpa only [List.foldr_cons,bit,BitVec.getLsbD_or,List.any_cons] using
      congrArg (fun b => bit p a || b) ih

private def boolStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem step_bits (p : Fin 9) (w : List Mask) (g : Gate)
    (ok : g.op=.and ∨ g.op=.or) : (maskStep w g).map (bit p)=boolStep (w.map (bit p)) g := by
  simp only [maskStep,boolStep,List.map_append,List.map_cons,List.map_nil]
  apply congrArg (fun a => w.map (bit p) ++ [a])
  rcases ok with he|he
  · unfold gateMask
    rw [he,fold_and]
    simp only [GateOp.eval,List.all_map,Function.comp_def,id_eq,bit_read]
  · unfold gateMask
    rw [he,fold_or]
    simp only [GateOp.eval,List.any_map,Function.comp_def,id_eq,bit_read]

private theorem fold_bits (gs : List Gate) (p : Fin 9) (w : List Mask)
    (ok : ∀ g ∈ gs, g.op=.and ∨ g.op=.or) :
    (gs.foldl maskStep w).map (bit p)=gs.foldl boolStep (w.map (bit p)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih (maskStep w g) (fun a h => ok a (List.mem_cons_of_mem _ h)),
        step_bits p w g (ok g List.mem_cons_self)]

theorem circuit_output (C : Circuit) (hm : Monotone2 C) (hr : Represents (@packed 3 3 346) C) :
    (C.gates.foldl maskStep pins).getD C.output 0 = (346:Mask) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let p : Fin 9 := ⟨i,hi⟩
  let row (j : Fin 9) := Fin.ofNat 3 (j.val/3)
  let col (j : Fin 9) := Fin.ofNat 3 (j.val % 3)
  have start : ∀ j : Fin 9, pins.map (bit j)=oneEach (row j) (col j) := by decide
  have final : ∀ j : Fin 9, packed 346 (row j) (col j)=bit j (346 : Mask) := by decide
  change bit p _ = bit p _
  rw [bit_read,fold_bits _ p pins (fun g h => (hm g h).1),start]
  change C.eval (oneEach (row p) (col p)) = _
  rw [hr,final]

end Native346

namespace Native346

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Path346.Bridge

@[local simp] private theorem bvAndTop (x : Mask) : x &&& (511#9) = x := BitVec.and_allOnes
@[local simp] private theorem bvTopAnd (x : Mask) : (511#9) &&& x = x := BitVec.allOnes_and
@[local simp] private theorem bvOrTop (x : Mask) : x ||| (511#9) = 511#9 := BitVec.or_allOnes
@[local simp] private theorem bvTopOr (x : Mask) : (511#9) ||| x = 511#9 := BitVec.allOnes_or

private def InPool (pool : List Nat) (x : Mask) : Prop :=
  x = 0 ∨ x = -1 ∨ x.toNat ∈ pool

private theorem avail_append {p : List Nat} {a : Mask} (h : InPool p a) (x : Nat) :
    InPool (x :: p) a :=
  h.imp_right (Or.imp_right (List.mem_cons_of_mem x))

private theorem new_binary (c : Bool) (a b : Mask) {p : List Nat}
    (ha : InPool p a) (hb : InPool p b) :
    let v := if c then a &&& b else a ||| b
    InPool p v ∨ (a.toNat ∈ p ∧ b.toNat ∈ p ∧ v.toNat = bin c a.toNat b.toNat) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> cases c <;>
    simp_all [InPool, bin]

private theorem getpool {p : List Nat} {w : List Mask}
    (hw : ∀ a ∈ w, InPool p a) (i : Nat) : InPool p (w.getD i 0) := by
  by_cases hi : i < w.length
  · simp [List.getD_eq_getElem?_getD, hi, hw _ (List.getElem_mem hi)]
  · simp [List.getD_eq_getElem?_getD, hi, InPool]

private theorem gate_choice (g : Gate) (w : List Mask) (pool : List Nat)
    (hw : ∀ a ∈ w, InPool pool a)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2) :
    InPool pool (gateMask g w) ∨
      ∃ (c : Bool) (a b : Nat), a ∈ pool ∧ b ∈ pool ∧
        (gateMask g w).toNat = bin c a b := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, len⟩ := hg
  rcases hop with (rfl | rfl) <;> cases ins with
  | nil => simp [gateMask, InPool]
  | cons i tail =>
    cases tail with
    | nil =>
      left
      simpa [gateMask] using getpool hw i
    | cons j tail =>
      cases tail with
      | cons k rem => simp at len
      | nil =>
        first
        | have h := new_binary true _ _ (getpool hw i) (getpool hw j)
          rcases h with h | ⟨ha, hb, h⟩
          · left; simpa [gateMask] using h
          · right; exact ⟨true, _, _, ha, hb, by simpa [gateMask] using h⟩
        | have h := new_binary false _ _ (getpool hw i) (getpool hw j)
          rcases h with h | ⟨ha, hb, h⟩
          · left; simpa [gateMask] using h
          · right; exact ⟨false, _, _, ha, hb, by simpa [gateMask] using h⟩

private theorem collect_gen (gs : List Gate) (w : List Mask) (pool : List Nat) (out : Nat)
    (hm : Monotone2 ⟨gs, 0⟩) (hw : ∀ a ∈ w, InPool pool a)
    (hfinal : (gs.foldl maskStep w).getD out 0 = (346 : Mask)) :
    ∃ u ≤ gs.length, Gen 346 u pool := by
  induction gs generalizing w pool with
  | nil =>
    have h := getpool hw out
    change w.getD out 0 = (346 : Mask) at hfinal
    rw [hfinal] at h
    exact ⟨0, by simp, .done ((h.resolve_left (by decide)).resolve_left (by decide))⟩
  | cons g gs ih =>
    have hg := hm g List.mem_cons_self
    have ht : Monotone2 ⟨gs, 0⟩ := fun k hk => hm k (List.mem_cons_of_mem _ hk)
    obtain (known | ⟨c, a, b, ha, hb, hz⟩) := gate_choice g w pool hw hg
    · have hstep : ∀ x ∈ maskStep w g, InPool pool x := by
        intro x hx
        rcases List.mem_append.mp hx with old | new
        · exact hw _ old
        · exact List.mem_singleton.mp new ▸ known
      obtain ⟨u, hu, h⟩ := ih _ _ ht hstep hfinal
      exact ⟨u, by simp; omega, h⟩
    · have hstep : ∀ x ∈ maskStep w g, InPool (bin c a b :: pool) x := by
        intro x hx
        rcases List.mem_append.mp hx with old | new
        · exact avail_append (hw _ old) _
        · obtain rfl := List.mem_singleton.mp new
          exact Or.inr (Or.inr (hz ▸ List.mem_cons_self))
      obtain ⟨u, hu, h⟩ := ih _ _ ht hstep hfinal
      exact ⟨u+1, by simp; omega, .step c ha hb h⟩

theorem gen_of_mask {C : Circuit} (hm : Monotone2 C) (hs : C.size ≤ 6)
    (out : (C.gates.foldl maskStep pins).getD C.output 0 = (346 : Mask)) :
    ∃ u ≤ 6, Gen 346 u [7,56,73,146,292,448] := by
  have hp : ∀ x ∈ pins, InPool [7,56,73,146,292,448] x := by
    intro x h
    simp only [pins, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> right <;> right <;> decide
  obtain ⟨u, hu, h⟩ := collect_gen C.gates pins _ C.output hm hp out
  exact ⟨u, hu.trans hs, h⟩

theorem circuit_gen {C : Circuit} (hm : Monotone2 C) (hs : C.size ≤ 6)
    (hr : Represents (@packed 3 3 346) C) :
    ∃ u ≤ 6, Gen 346 u [7,56,73,146,292,448] :=
  gen_of_mask hm hs (circuit_output C hm hr)

end Native346

end PEqualNP.Outside.L_meta_73478_aux

theorem PEqualNP.Outside.L_meta_73478 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618281 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hm, _, hs, hr⟩
  obtain ⟨D, dm, ds, dr⟩ := PEqualNP.Outside.L_meta_73478_aux.reduced_core hm hs hr
  obtain ⟨n, hn, h⟩ := PEqualNP.Outside.L_meta_73478_aux.Native346.circuit_gen dm ds dr
  exact PEqualNP.Outside.L_meta_73478_aux.Path346.Bridge.exclude_gen hn (fun _ h => h) h
