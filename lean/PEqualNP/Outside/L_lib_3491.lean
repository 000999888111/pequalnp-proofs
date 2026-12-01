import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3491

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive Rep where
  | const (b : Bool)
  | wire (j : ℕ)
  deriving DecidableEq

def Rep.val (w : List Bool) : Rep → Bool
  | .const b => b
  | .wire j => w.getD j false

def wiresOf : List Rep → List ℕ
  | [] => []
  | .const _ :: l => wiresOf l
  | .wire j :: l => j :: wiresOf l

def simpAnd (rs : List Rep) : Rep ⊕ Gate :=
  if Rep.const false ∈ rs then .inl (.const false) else
  match wiresOf rs with
  | [] => .inl (.const true)
  | [a] => .inl (.wire a)
  | l => .inr ⟨GateOp.and, l⟩

def simpOr (rs : List Rep) : Rep ⊕ Gate :=
  if Rep.const true ∈ rs then .inl (.const true) else
  match wiresOf rs with
  | [] => .inl (.const false)
  | [a] => .inl (.wire a)
  | l => .inr ⟨GateOp.or, l⟩

def simpNot : List Rep → Rep ⊕ Gate
  | [] => .inl (.const true)
  | .const b :: _ => .inl (.const (!b))
  | .wire a :: _ => .inr ⟨GateOp.not, [a]⟩

def look (ρ : List Rep) (i : ℕ) : Rep := ρ.getD i (.const false)

def simpGate (ρ : List Rep) (g : Gate) : Rep ⊕ Gate :=
  match g.op with
  | .and => simpAnd (g.inputs.map (look ρ))
  | .or => simpOr (g.inputs.map (look ρ))
  | .not => simpNot (g.inputs.map (look ρ))
  | _ => .inl (.const false)

def step (n' : ℕ) (s : List Rep × List Gate) (g : Gate) : List Rep × List Gate :=
  match simpGate s.1 g with
  | .inl r => (s.1 ++ [r], s.2)
  | .inr g' => (s.1 ++ [.wire (n' + s.2.length)], s.2 ++ [g'])

def run (n' : ℕ) (s : List Rep × List Gate) (gs : List Gate) : List Rep × List Gate :=
  gs.foldl (step n') s

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def wiresL (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stepW x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresL C.gates x := rfl

theorem eval_eq (C : Circuit) (x : List Bool) :
    C.eval x = (wiresL C.gates x).getD C.output false := rfl

def Fan2 (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem fanInTwo_iff (C : Circuit) : FanInTwo C ↔ ∀ g ∈ C.gates, Fan2 g := Iff.rfl

def ResVal (w : List Bool) : Rep ⊕ Gate → Bool
  | .inl r => r.val w
  | .inr g => g.op.eval (g.inputs.map fun i => w.getD i false)

theorem wiresL_length : ∀ (gs : List Gate) (x : List Bool),
    (wiresL gs x).length = x.length + gs.length
  | [], x => by simp [wiresL]
  | g :: gs, x => by
    have := wiresL_length gs (stepW x g)
    simp only [wiresL, List.foldl_cons] at this ⊢
    rw [this]; simp [stepW]; omega

theorem wiresL_append (gs gs' : List Gate) (x : List Bool) :
    wiresL (gs ++ gs') x = wiresL gs' (wiresL gs x) := by
  simp [wiresL, List.foldl_append]

theorem wiresL_getD_lt : ∀ (gs : List Gate) (x : List Bool) (j : ℕ), j < x.length →
    (wiresL gs x).getD j false = x.getD j false
  | [], x, j, _ => rfl
  | g :: gs, x, j, hj => by
    have := wiresL_getD_lt gs (stepW x g) j (by simp [stepW]; omega)
    simp only [wiresL, List.foldl_cons] at this ⊢
    rw [this]; simp only [stepW]; exact List.getD_append _ _ _ _ hj

theorem getD_ofFn {α : Type} {n : ℕ} (F : Fin n → α) (k : Fin n) (d : α) :
    (List.ofFn F).getD k.val d = F k := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

theorem mem_wiresOf {a : ℕ} : ∀ {rs : List Rep}, a ∈ wiresOf rs → Rep.wire a ∈ rs
  | [], h => by simp [wiresOf] at h
  | .const _ :: l, h => by
    simp only [wiresOf] at h; exact List.mem_cons_of_mem _ (mem_wiresOf h)
  | .wire j :: l, h => by
    simp only [wiresOf, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_wiresOf h)

theorem wiresOf_length_le : ∀ rs : List Rep, (wiresOf rs).length ≤ rs.length
  | [] => by simp [wiresOf]
  | .const _ :: l => by have := wiresOf_length_le l; simp [wiresOf]; omega
  | .wire j :: l => by have := wiresOf_length_le l; simpa [wiresOf] using this

theorem wiresOf_length_lt {b : Bool} : ∀ {rs : List Rep}, Rep.const b ∈ rs →
    (wiresOf rs).length < rs.length
  | [], h => by simp at h
  | .const _ :: l, _ => by have := wiresOf_length_le l; simp [wiresOf]; omega
  | .wire j :: l, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · cases h
    · have := wiresOf_length_lt h; simp [wiresOf]; omega

theorem look_wire_mem {ρ : List Rep} {i j : ℕ} (h : look ρ i = .wire j) : Rep.wire j ∈ ρ := by
  unfold look at h
  by_cases hi : i < ρ.length
  · rw [List.getD_eq_getElem _ _ hi] at h; rw [← h]; exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)] at h; cases h

theorem and_false (w : List Bool) : ∀ rs : List Rep, Rep.const false ∈ rs →
    (rs.map (Rep.val w)).all id = false
  | [], h => by simp at h
  | r :: l, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst h; simp [Rep.val]
    · have := and_false w l h; simp only [List.map_cons, List.all_cons, this, Bool.and_false]

theorem and_wires (w : List Bool) : ∀ rs : List Rep, Rep.const false ∉ rs →
    (rs.map (Rep.val w)).all id = ((wiresOf rs).map fun i => w.getD i false).all id
  | [], _ => rfl
  | .const b :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have := and_wires w l h.2
    cases b
    · exact absurd rfl h.1
    · simp only [List.map_cons, List.all_cons, wiresOf, this, Rep.val, id, Bool.true_and]
  | .wire j :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have := and_wires w l h.2
    simp only [List.map_cons, List.all_cons, wiresOf, this, Rep.val]

theorem or_true (w : List Bool) : ∀ rs : List Rep, Rep.const true ∈ rs →
    (rs.map (Rep.val w)).any id = true
  | [], h => by simp at h
  | r :: l, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst h; simp [Rep.val]
    · have := or_true w l h; simp only [List.map_cons, List.any_cons, this, Bool.or_true]

theorem or_wires (w : List Bool) : ∀ rs : List Rep, Rep.const true ∉ rs →
    (rs.map (Rep.val w)).any id = ((wiresOf rs).map fun i => w.getD i false).any id
  | [], _ => rfl
  | .const b :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have := or_wires w l h.2
    cases b
    · simp only [List.map_cons, List.any_cons, wiresOf, this, Rep.val, id, Bool.false_or]
    · exact absurd rfl h.1
  | .wire j :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have := or_wires w l h.2
    simp only [List.map_cons, List.any_cons, wiresOf, this, Rep.val]

theorem simpAnd_val (w : List Bool) (rs : List Rep) :
    ResVal w (simpAnd rs) = (rs.map (Rep.val w)).all id := by
  unfold simpAnd
  split_ifs with h
  · rw [and_false w rs h]; rfl
  · rw [and_wires w rs h]
    rcases hw : wiresOf rs with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [ResVal, Rep.val, GateOp.eval]

theorem simpOr_val (w : List Bool) (rs : List Rep) :
    ResVal w (simpOr rs) = (rs.map (Rep.val w)).any id := by
  unfold simpOr
  split_ifs with h
  · rw [or_true w rs h]; rfl
  · rw [or_wires w rs h]
    rcases hw : wiresOf rs with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [ResVal, Rep.val, GateOp.eval]

theorem simpNot_val (w : List Bool) : ∀ rs : List Rep,
    ResVal w (simpNot rs) = !((rs.map (Rep.val w)).headD false)
  | [] => rfl
  | .const b :: _ => rfl
  | .wire a :: _ => by simp [simpNot, ResVal, Rep.val, GateOp.eval]

theorem map_look (w : List Bool) (ρ : List Rep) (l : List ℕ) :
    (l.map fun i => (ρ.map (Rep.val w)).getD i false) = (l.map (look ρ)).map (Rep.val w) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact List.getD_map ρ (Rep.const false) (Rep.val w)

theorem simpGate_val (w : List Bool) (ρ : List Rep) (g : Gate) (hg : Fan2 g) :
    ResVal w (simpGate ρ g) = g.op.eval (g.inputs.map fun i => (ρ.map (Rep.val w)).getD i false) := by
  rw [map_look]
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, -⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · exact simpAnd_val w _
  · exact simpOr_val w _
  · exact simpNot_val w _

theorem simpGate_fan {ρ : List Rep} {g g' : Gate} (hg : Fan2 g) (h : simpGate ρ g = .inr g') :
    Fan2 g' := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  have hl := wiresOf_length_le (ins.map (look ρ))
  simp only [List.length_map] at hl
  simp only at hlen
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [simpGate, simpAnd] at h
    split_ifs at h
    rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rw [hw] at h <;>
      simp only [reduceCtorEq, Sum.inr.injEq] at h
    subst h; rw [hw] at hl; exact ⟨by simp, by simpa using (by omega : (a :: b :: l).length ≤ 2)⟩
  · simp only [simpGate, simpOr] at h
    split_ifs at h
    rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rw [hw] at h <;>
      simp only [reduceCtorEq, Sum.inr.injEq] at h
    subst h; rw [hw] at hl; exact ⟨by simp, by simpa using (by omega : (a :: b :: l).length ≤ 2)⟩
  · simp only [simpGate] at h
    rcases hr : ins.map (look ρ) with _ | ⟨_ | a, l⟩ <;> rw [hr] at h <;>
      simp only [simpNot, reduceCtorEq, Sum.inr.injEq] at h
    subst h; exact ⟨by simp, by simp⟩

theorem simpGate_wire_mem {ρ : List Rep} {g : Gate} {j : ℕ} (h : simpGate ρ g = .inl (.wire j)) :
    Rep.wire j ∈ ρ := by
  obtain ⟨op, ins⟩ := g
  have key : ∀ a, a ∈ wiresOf (ins.map (look ρ)) → Rep.wire a ∈ ρ := by
    intro a ha
    have := mem_wiresOf ha
    rw [List.mem_map] at this
    obtain ⟨i, -, hi⟩ := this
    exact look_wire_mem hi
  cases op
  · simp only [simpGate, simpAnd] at h
    split_ifs at h with hc
    · simp at h
    · rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rw [hw] at h <;>
        simp only [reduceCtorEq, Sum.inl.injEq, Rep.wire.injEq] at h
      subst h; exact key a (by rw [hw]; simp)
  · simp only [simpGate, simpOr] at h
    split_ifs at h with hc
    · simp at h
    · rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rw [hw] at h <;>
        simp only [reduceCtorEq, Sum.inl.injEq, Rep.wire.injEq] at h
      subst h; exact key a (by rw [hw]; simp)
  · simp only [simpGate] at h
    rcases hr : ins.map (look ρ) with _ | ⟨_ | a, l⟩ <;> rw [hr] at h <;>
      simp [simpNot] at h
  · simp [simpGate] at h
  · simp [simpGate] at h

def Bdd (m : ℕ) (ρ : List Rep) : Prop := ∀ j, Rep.wire j ∈ ρ → j < m

theorem val_append {w : List Bool} {r : Rep} (v : List Bool)
    (h : ∀ j, r = .wire j → j < w.length) : r.val (w ++ v) = r.val w := by
  cases r with
  | const b => rfl
  | wire j => exact List.getD_append _ _ _ _ (h j rfl)

theorem step_inv (n' : ℕ) (y : List Bool) (hy : y.length = n') (s : List Rep × List Gate)
    (g : Gate) (hg : Fan2 g) (hb : Bdd (n' + s.2.length) s.1) :
    Bdd (n' + (step n' s g).2.length) (step n' s g).1 ∧
    stepW (s.1.map (Rep.val (wiresL s.2 y))) g =
      (step n' s g).1.map (Rep.val (wiresL (step n' s g).2 y)) := by
  have hv := simpGate_val (wiresL s.2 y) s.1 g hg
  unfold step
  cases h : simpGate s.1 g with
  | inl r =>
    rw [h] at hv
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | hj
      · exact hb j hj
      · subst hj; exact hb j (simpGate_wire_mem h)
    · simp only [stepW, List.map_append, List.map_cons, List.map_nil]
      rw [← hv]; rfl
  | inr g' =>
    rw [h] at hv
    have hlen : (wiresL s.2 y).length = n' + s.2.length := by rw [wiresL_length, hy]
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [List.mem_append, List.mem_singleton, Rep.wire.injEq] at hj
      simp only [List.length_append, List.length_singleton]
      rcases hj with hj | hj
      · have := hb j hj; omega
      · omega
    · simp only [stepW, List.map_append, List.map_cons, List.map_nil, wiresL_append]
      have e1 : wiresL [g'] (wiresL s.2 y) = wiresL s.2 y ++ [ResVal (wiresL s.2 y) (.inr g')] := rfl
      rw [e1, hv]
      congr 1
      · apply List.map_congr_left
        intro r hr
        symm
        apply val_append
        intro j hj; subst hj; rw [hlen]; exact hb j hr
      · simp only [Rep.val, List.cons.injEq, and_true]
        rw [← hlen, List.getD_append_right _ _ _ _ (le_refl _)]
        simp

theorem run_inv (n' : ℕ) (y : List Bool) (hy : y.length = n') : ∀ (gs : List Gate)
    (s : List Rep × List Gate), (∀ g ∈ gs, Fan2 g) → Bdd (n' + s.2.length) s.1 →
    Bdd (n' + (run n' s gs).2.length) (run n' s gs).1 ∧
    wiresL gs (s.1.map (Rep.val (wiresL s.2 y))) =
      (run n' s gs).1.map (Rep.val (wiresL (run n' s gs).2 y))
  | [], s, _, hb => ⟨hb, rfl⟩
  | g :: gs, s, hg, hb => by
    obtain ⟨hb1, h1⟩ := step_inv n' y hy s g (hg g List.mem_cons_self) hb
    have := run_inv n' y hy gs (step n' s g) (fun g' h' => hg g' (List.mem_cons_of_mem _ h')) hb1
    refine ⟨this.1, ?_⟩
    have e : wiresL (g :: gs) (s.1.map (Rep.val (wiresL s.2 y))) =
        wiresL gs (stepW (s.1.map (Rep.val (wiresL s.2 y))) g) := rfl
    rw [e, h1]
    exact this.2

theorem step_fan (n' : ℕ) (s : List Rep × List Gate) (g : Gate) (hg : Fan2 g)
    (hs : ∀ g' ∈ s.2, Fan2 g') : ∀ g' ∈ (step n' s g).2, Fan2 g' := by
  unfold step
  cases h : simpGate s.1 g with
  | inl r => exact hs
  | inr g1 =>
    intro g' hg'
    simp only [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with h' | h'
    · exact hs g' h'
    · subst h'; exact simpGate_fan hg h

theorem run_fan (n' : ℕ) : ∀ (gs : List Gate) (s : List Rep × List Gate), (∀ g ∈ gs, Fan2 g) →
    (∀ g' ∈ s.2, Fan2 g') → ∀ g' ∈ (run n' s gs).2, Fan2 g'
  | [], _, _, hs => hs
  | g :: gs, s, hg, hs =>
    run_fan n' gs (step n' s g) (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))
      (step_fan n' s g (hg g List.mem_cons_self) hs)

theorem step_len (n' : ℕ) (s : List Rep × List Gate) (g : Gate) :
    (step n' s g).2.length ≤ s.2.length + 1 := by
  unfold step; cases simpGate s.1 g <;> simp

theorem run_len (n' : ℕ) : ∀ (gs : List Gate) (s : List Rep × List Gate),
    (run n' s gs).2.length ≤ s.2.length + gs.length
  | [], _ => by simp [run]
  | g :: gs, s => by
    have h1 := run_len n' gs (step n' s g)
    have h2 := step_len n' s g
    simp only [run, List.foldl_cons, List.length_cons] at h1 ⊢
    omega

theorem run_append (n' : ℕ) (s : List Rep × List Gate) (gs gs' : List Gate) :
    run n' s (gs ++ gs') = run n' (run n' s gs) gs' := by
  simp [run, List.foldl_append]

theorem run_cons (n' : ℕ) (s : List Rep × List Gate) (g : Gate) (gs : List Gate) :
    run n' s (g :: gs) = run n' (step n' s g) gs := rfl

theorem step_prefix (n' : ℕ) (s : List Rep × List Gate) (g : Gate) :
    ∃ r, (step n' s g).1 = s.1 ++ [r] := by
  unfold step; cases simpGate s.1 g <;> exact ⟨_, rfl⟩

theorem run_prefix (n' : ℕ) : ∀ (gs : List Gate) (s : List Rep × List Gate),
    ∃ l, (run n' s gs).1 = s.1 ++ l ∧ l.length = gs.length
  | [], s => ⟨[], by simp [run]⟩
  | g :: gs, s => by
    obtain ⟨r, hr⟩ := step_prefix n' s g
    obtain ⟨l, hl, hll⟩ := run_prefix n' gs (step n' s g)
    refine ⟨r :: l, ?_, by simp [hll]⟩
    rw [run_cons, hl, hr]; simp

theorem run_look_lt (n' : ℕ) (gs : List Gate) (s : List Rep × List Gate) (a : ℕ)
    (ha : a < s.1.length) : look (run n' s gs).1 a = look s.1 a := by
  obtain ⟨l, hl, -⟩ := run_prefix n' gs s
  unfold look; rw [hl]; exact List.getD_append _ _ _ _ ha

theorem run_length (n' : ℕ) (gs : List Gate) (s : List Rep × List Gate) :
    (run n' s gs).1.length = s.1.length + gs.length := by
  obtain ⟨l, hl, hll⟩ := run_prefix n' gs s
  rw [hl, List.length_append, hll]

theorem mono {n : ℕ} {f : (Fin n → Bool) → Bool} {s t : ℕ} (h : HasCircuitSize n f s)
    (hst : s ≤ t) : HasCircuitSize n f t := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, le_trans h2 hst, h3⟩

theorem const_true_size (n : ℕ) : HasCircuitSize n (fun _ => true) 1 := by
  refine ⟨⟨[⟨GateOp.and, []⟩], n⟩, ?_, by simp [Circuit.size], ?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg; exact ⟨by simp, by simp⟩
  · intro x
    have : (⟨[⟨GateOp.and, []⟩], n⟩ : Circuit).eval (List.ofFn x) =
        (List.ofFn x ++ [true]).getD n false := rfl
    rw [this, List.getD_append_right _ _ _ _ (by simp)]; simp

theorem finish (n' : ℕ) (out : List Gate) (hf : ∀ g ∈ out, Fan2 g) (r : Rep)
    (f : (Fin n' → Bool) → Bool)
    (hval : ∀ y : Fin n' → Bool, r.val (wiresL out (List.ofFn y)) = f y)
    (hnt : ∃ y, f y = false) : HasCircuitSize n' f out.length := by
  cases r with
  | const b =>
    obtain ⟨y0, hy0⟩ := hnt
    have hb : b = false := by rw [← hy0, ← hval y0]; rfl
    subst hb
    refine ⟨⟨out, n' + out.length⟩, hf, le_refl _, fun y => ?_⟩
    rw [eval_eq, ← hval y]
    exact List.getD_eq_default _ _ (by rw [wiresL_length]; simp)
  | wire j =>
    exact ⟨⟨out, j⟩, hf, le_refl _, fun y => by rw [eval_eq, ← hval y]; rfl⟩

theorem run_eval (n' : ℕ) (C : Circuit) (hC : FanInTwo C) (ρ0 : List Rep) (out0 : List Gate)
    (hb : Bdd (n' + out0.length) ρ0) (y : Fin n' → Bool) :
    C.eval (ρ0.map (Rep.val (wiresL out0 (List.ofFn y)))) =
      (look (run n' (ρ0, out0) C.gates).1 C.output).val
        (wiresL (run n' (ρ0, out0) C.gates).2 (List.ofFn y)) := by
  obtain ⟨-, h⟩ := run_inv n' (List.ofFn y) (by simp) C.gates (ρ0, out0) hC hb
  rw [eval_eq, h]
  exact List.getD_map _ (Rep.const false) (Rep.val _)

theorem master {n n' : ℕ} (C : Circuit) (hC : FanInTwo C) (ρ0 : List Rep) (out0 : List Gate)
    (h0 : ∀ g ∈ out0, Fan2 g) (hb : Bdd (n' + out0.length) ρ0)
    (f : (Fin n → Bool) → Bool) (hCf : ∀ x, C.eval (List.ofFn x) = f x)
    (f' : (Fin n' → Bool) → Bool) (X : (Fin n' → Bool) → (Fin n → Bool))
    (hX : ∀ y, List.ofFn (X y) = ρ0.map (Rep.val (wiresL out0 (List.ofFn y))))
    (hf' : ∀ y, f' y = f (X y)) (hnt : ∃ y, f' y = false) :
    HasCircuitSize n' f' (run n' (ρ0, out0) C.gates).2.length := by
  apply finish n' _ (run_fan n' C.gates (ρ0, out0) hC h0) (look (run n' (ρ0, out0) C.gates).1 C.output)
    f' _ hnt
  intro y
  rw [← run_eval n' C hC ρ0 out0 hb y, ← hX y, hCf, hf']

def reads (g : Gate) (a : ℕ) : Prop :=
  match g.op with
  | .not => g.inputs.head? = some a
  | _ => a ∈ g.inputs

theorem simpGate_skip {ρ : List Rep} {g : Gate} (hg : Fan2 g) {a : ℕ} {b : Bool}
    (hr : reads g a) (ha : look ρ a = .const b) : ∃ r, simpGate ρ g = .inl r := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only at hlen
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [reads] at hr
    have hm : Rep.const b ∈ ins.map (look ρ) := List.mem_map.2 ⟨a, hr, ha⟩
    have hl := wiresOf_length_lt hm
    simp only [List.length_map] at hl
    simp only [simpGate, simpAnd]
    split_ifs
    · exact ⟨_, rfl⟩
    · rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · rw [hw] at hl; simp at hl; omega
  · simp only [reads] at hr
    have hm : Rep.const b ∈ ins.map (look ρ) := List.mem_map.2 ⟨a, hr, ha⟩
    have hl := wiresOf_length_lt hm
    simp only [List.length_map] at hl
    simp only [simpGate, simpOr]
    split_ifs
    · exact ⟨_, rfl⟩
    · rcases hw : wiresOf (ins.map (look ρ)) with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · rw [hw] at hl; simp at hl; omega
  · simp only [reads] at hr
    cases ins with
    | nil => simp at hr
    | cons a' l =>
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      simp only [simpGate, List.map_cons, ha, simpNot]
      exact ⟨_, rfl⟩

def killer (g : Gate) : Bool :=
  match g.op with
  | .or => true
  | _ => false

theorem simpGate_kill {ρ : List Rep} {g : Gate} (hg : Fan2 g) {a : ℕ}
    (hr : reads g a) (ha : look ρ a = .const (killer g)) : ∃ b, simpGate ρ g = .inl (.const b) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [reads] at hr
    simp only [killer] at ha
    have hm : Rep.const false ∈ ins.map (look ρ) := List.mem_map.2 ⟨a, hr, ha⟩
    exact ⟨false, by simp [simpGate, simpAnd, hm]⟩
  · simp only [reads] at hr
    simp only [killer] at ha
    have hm : Rep.const true ∈ ins.map (look ρ) := List.mem_map.2 ⟨a, hr, ha⟩
    exact ⟨true, by simp [simpGate, simpOr, hm]⟩
  · simp only [reads] at hr
    cases ins with
    | nil => simp at hr
    | cons a' l =>
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      simp only [simpGate, List.map_cons, ha, simpNot]
      exact ⟨_, rfl⟩

theorem step_skip {n' : ℕ} {s : List Rep × List Gate} {g : Gate} {r : Rep}
    (h : simpGate s.1 g = .inl r) : step n' s g = (s.1 ++ [r], s.2) := by
  unfold step; rw [h]

theorem run_skip1 (n' : ℕ) (s : List Rep × List Gate) (A B : List Gate) (g : Gate)
    (h : (step n' (run n' s A) g).2 = (run n' s A).2) :
    (run n' s (A ++ g :: B)).2.length + 1 ≤ s.2.length + (A ++ g :: B).length := by
  rw [run_append, run_cons]
  have h1 := run_len n' B (step n' (run n' s A) g)
  have h2 := run_len n' A s
  rw [h] at h1
  simp only [List.length_append, List.length_cons]
  omega

theorem run_skip2 (n' : ℕ) (s : List Rep × List Gate) (A B D : List Gate) (g1 g2 : Gate)
    (h1 : (step n' (run n' s A) g1).2 = (run n' s A).2)
    (h2 : (step n' (run n' (step n' (run n' s A) g1) B) g2).2 =
      (run n' (step n' (run n' s A) g1) B).2) :
    (run n' s (A ++ g1 :: (B ++ g2 :: D))).2.length + 2 ≤
      s.2.length + (A ++ g1 :: (B ++ g2 :: D)).length := by
  rw [run_append, run_cons]
  have e := run_skip1 n' (step n' (run n' s A) g1) B D g2 h2
  have e2 := run_len n' A s
  rw [h1] at e
  simp only [List.length_append, List.length_cons] at e ⊢
  omega

theorem split_at {α : Type} (l : List α) (p : ℕ) (hp : p < l.length) :
    l = l.take p ++ l[p] :: l.drop (p + 1) := by
  rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]

theorem eval_congr_reads (D : Set ℕ) (g : Gate) (w w' : List Bool)
    (hag : ∀ j, j ∉ D → w.getD j false = w'.getD j false) (hr : ∀ a ∈ D, ¬ reads g a) :
    g.op.eval (g.inputs.map fun i => w.getD i false) =
      g.op.eval (g.inputs.map fun i => w'.getD i false) := by
  obtain ⟨op, ins⟩ := g
  have gen : (∀ a ∈ D, a ∉ ins) →
      (ins.map fun i => w.getD i false) = (ins.map fun i => w'.getD i false) := by
    intro h
    apply List.map_congr_left
    intro i hi
    exact hag i (fun hD => h i hD hi)
  cases op with
  | not =>
    cases ins with
    | nil => rfl
    | cons a l =>
      have : a ∉ D := fun hD => hr a hD (by simp [reads])
      simp only [GateOp.eval, List.map_cons, List.headD_cons, hag a this]
  | and => rw [gen (fun a ha => by simpa [reads] using hr a ha)]
  | or => rw [gen (fun a ha => by simpa [reads] using hr a ha)]
  | mod m => rw [gen (fun a ha => by simpa [reads] using hr a ha)]
  | maj => rw [gen (fun a ha => by simpa [reads] using hr a ha)]

theorem indep (D : Set ℕ) : ∀ (gs : List Gate) (w w' : List Bool), w.length = w'.length →
    (∀ j, j ∉ D → w.getD j false = w'.getD j false) →
    (∀ p (hp : p < gs.length), (∀ a ∈ D, ¬ reads gs[p] a) ∨ w.length + p ∈ D) →
    ∀ j, j ∉ D → (wiresL gs w).getD j false = (wiresL gs w').getD j false
  | [], _, _, _, hag, _ => hag
  | g :: gs, w, w', hlen, hag, hr => by
    have e : ∀ v : List Bool, wiresL (g :: gs) v = wiresL gs (stepW v g) := fun _ => rfl
    rw [e, e]
    apply indep D gs (stepW w g) (stepW w' g)
    · simp [stepW, hlen]
    · intro j hj
      simp only [stepW]
      rcases lt_trichotomy j w.length with h | h | h
      · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (hlen ▸ h)]; exact hag j hj
      · rw [List.getD_append_right _ _ _ _ (le_of_eq h.symm),
          List.getD_append_right _ _ _ _ (le_of_eq (hlen ▸ h.symm))]
        rcases hr 0 (by simp) with h0 | h0
        · have := eval_congr_reads D g w w' hag h0
          simp only [h, ← hlen, Nat.sub_self, List.getD_cons_zero]
          exact this
        · exact absurd (by simpa [h] using h0) hj
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    · intro p hp
      have := hr (p + 1) (by simpa using hp)
      simp only [List.getElem_cons_succ] at this
      have e2 : (stepW w g).length + p = w.length + (p + 1) := by simp [stepW]; omega
      rw [e2]; exact this

def rho0 {n : ℕ} (i : Fin (n + 1)) (c : Bool) : List Rep :=
  List.ofFn (fun j : Fin (n + 1) =>
    (i.insertNth (α := fun _ => Rep) (Rep.const c) (fun k : Fin n => Rep.wire k.val)) j)

theorem rho0_length {n : ℕ} (i : Fin (n + 1)) (c : Bool) : (rho0 i c).length = n + 1 := by
  simp [rho0]

theorem rho0_look {n : ℕ} (i : Fin (n + 1)) (c : Bool) : look (rho0 i c) i.val = .const c := by
  unfold look rho0
  rw [getD_ofFn]; simp

theorem rho0_bdd {n : ℕ} (i : Fin (n + 1)) (c : Bool) : Bdd (n + ([] : List Gate).length) (rho0 i c) := by
  intro j hj
  unfold rho0 at hj
  rw [List.mem_ofFn] at hj
  obtain ⟨j', hj'⟩ := hj
  rcases Fin.eq_self_or_eq_succAbove i j' with h | ⟨k, h⟩
  · subst h; simp at hj'
  · subst h; simp at hj'; simp [← hj']

theorem rho0_map {n : ℕ} (i : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) :
    List.ofFn (i.insertNth (α := fun _ => Bool) c y) =
      (rho0 i c).map (Rep.val (wiresL [] (List.ofFn y))) := by
  unfold rho0
  rw [List.map_ofFn]
  congr 1
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, h⟩
  · subst h; simp [Rep.val]
  · subst h
    simp only [Function.comp, Fin.insertNth_apply_succAbove, Rep.val]
    exact (getD_ofFn y k false).symm

theorem restrict_size {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (c : Bool)
    (C : Circuit) (hC : FanInTwo C) (hCf : ∀ x, C.eval (List.ofFn x) = f x)
    (hnt : ∃ y : Fin n → Bool, f (i.insertNth (α := fun _ => Bool) c y) = false) :
    HasCircuitSize n (fun y => f (i.insertNth (α := fun _ => Bool) c y))
      (run n (rho0 i c, []) C.gates).2.length :=
  master C hC (rho0 i c) [] (by simp) (rho0_bdd i c) f hCf _
    (fun y => i.insertNth (α := fun _ => Bool) c y) (rho0_map i c) (fun _ => rfl) hnt

theorem ofFn_update_getD {n : ℕ} (x : Fin n → Bool) (i : Fin n) (v : Bool) (j : ℕ)
    (hj : j ≠ i.val) :
    (List.ofFn x).getD j false = (List.ofFn (Function.update x i v)).getD j false := by
  by_cases h : j < n
  · have e1 := getD_ofFn x ⟨j, h⟩ false
    have e2 := getD_ofFn (Function.update x i v) ⟨j, h⟩ false
    simp only at e1 e2
    rw [e1, e2, Function.update_of_ne]
    intro hh; exact hj (by rw [← hh])
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem no_read_indep {n : ℕ} (C : Circuit) (i : Fin n)
    (hr : ∀ p (hp : p < C.gates.length), ¬ reads C.gates[p] i.val) (ho : C.output ≠ i.val)
    (x : Fin n → Bool) (v : Bool) :
    C.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x i v)) := by
  rw [eval_eq, eval_eq]
  apply indep {i.val} C.gates _ _ (by simp)
  · intro j hj; exact ofFn_update_getD x i v j hj
  · intro p hp; left; intro a ha
    rw [Set.mem_singleton_iff] at ha; subst ha; exact hr p hp
  · exact ho

theorem output_input {n : ℕ} (C : Circuit) (i : Fin n) (ho : C.output = i.val) (x : Fin n → Bool) :
    C.eval (List.ofFn x) = x i := by
  rw [eval_eq, ho, wiresL_getD_lt _ _ _ (by simp), getD_ofFn]

theorem const_false_size (n t : ℕ) : HasCircuitSize n (fun _ => false) t := by
  refine ⟨⟨[], n⟩, by intro g hg; simp at hg, by simp [Circuit.size], fun x => ?_⟩
  rw [eval_eq]
  exact List.getD_eq_default _ _ (by simp [wiresL])

theorem T1 {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x, f x ≠ f (Function.update x i (!x i)))
    (hnt : ∃ y : Fin n → Bool, f (i.insertNth (α := fun _ => Bool) c y) = false)
    (t : ℕ) (h : HasCircuitSize (n + 1) f t) :
    HasCircuitSize n (fun y => f (i.insertNth (α := fun _ => Bool) c y)) (t - 1) := by
  obtain ⟨C, hC, hsz, hCf⟩ := h
  by_cases hr : ∃ p, ∃ hp : p < C.gates.length, reads C.gates[p] i.val
  · obtain ⟨p, hp, hrp⟩ := hr
    have hsplit := split_at C.gates p hp
    have hlook : look (run n (rho0 i c, []) (C.gates.take p)).1 i.val = .const c := by
      rw [run_look_lt _ _ _ _ (by rw [rho0_length]; exact i.isLt)]; exact rho0_look i c
    obtain ⟨r, hr'⟩ := simpGate_skip (hC _ (List.getElem_mem hp)) hrp hlook
    have hk := run_skip1 n (rho0 i c, []) (C.gates.take p) (C.gates.drop (p + 1)) C.gates[p]
      (by rw [step_skip hr'])
    rw [← hsplit] at hk
    refine mono (restrict_size f i c C hC hCf hnt) ?_
    simp only [List.length_nil, Circuit.size] at hk hsz
    omega
  · simp only [not_exists] at hr
    by_cases ho : C.output = i.val
    · have hfi : ∀ x, f x = x i := fun x => by rw [← hCf, output_input C i ho]
      obtain ⟨y0, hy0⟩ := hnt
      have hc : c = false := by rw [hfi] at hy0; simpa using hy0
      have : (fun y : Fin n → Bool => f (i.insertNth (α := fun _ => Bool) c y)) = fun _ => false := by
        funext y; rw [hfi]; simp [hc]
      rw [this]; exact const_false_size n _
    · exfalso
      obtain ⟨x, hx⟩ := hdep
      apply hx
      rw [← hCf, ← hCf]
      exact no_read_indep C i hr ho x _

theorem T1_lower {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (c : Bool)
    (g : (Fin n → Bool) → Bool)
    (hg : ∀ y : Fin n → Bool, f (i.insertNth (α := fun _ => Bool) c y) = g y)
    (hdep : ∃ x, f x ≠ f (Function.update x i (!x i)))
    (hnt : ∃ y, g y = false) (k : ℕ) (hk : 1 ≤ k)
    (hlow : ∀ t, HasCircuitSize n g t → k ≤ t) :
    ∀ t, HasCircuitSize (n + 1) f t → k + 1 ≤ t := by
  intro t ht
  have hnt' : ∃ y : Fin n → Bool, f (i.insertNth (α := fun _ => Bool) c y) = false := by
    obtain ⟨y, hy⟩ := hnt; exact ⟨y, by rw [hg, hy]⟩
  have h1 := T1 f i c hdep hnt' t ht
  have e : (fun y : Fin n → Bool => f (i.insertNth (α := fun _ => Bool) c y)) = g := funext hg
  rw [e] at h1
  have h2 := hlow _ h1
  omega

def pairOp (orr : Bool) (a b : Bool) : Bool := if orr then a || b else a && b

def pairGate (orr : Bool) (a b : ℕ) : Gate := ⟨if orr then GateOp.or else GateOp.and, [a, b]⟩

def twin {n : ℕ} (orr : Bool) (i : Fin (n + 2)) (j : Fin (n + 1)) (x : Fin (n + 2) → Bool) :
    Fin (n + 1) → Bool :=
  fun k => if k = j then pairOp orr (x i) (x (i.succAbove j)) else x (i.succAbove k)

theorem twin_ins {n : ℕ} (orr : Bool) (i : Fin (n + 2)) (j : Fin (n + 1)) (c : Bool)
    (y : Fin (n + 1) → Bool) :
    twin orr i j (i.insertNth (α := fun _ => Bool) c y) = Function.update y j (pairOp orr c (y j)) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [twin]
  · simp [twin, hk]

theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (c v : Bool) (y : Fin n → Bool) :
    Function.update (i.insertNth (α := fun _ => Bool) c y) i v =
      i.insertNth (α := fun _ => Bool) v y := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with h | ⟨k', h⟩
  · subst h; simp
  · subst h; simp [Fin.succAbove_ne]

theorem T3_upper {n : ℕ} (orr : Bool) (h : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 2))
    (j : Fin (n + 1)) (t : ℕ) (hh : HasCircuitSize (n + 1) h t) :
    HasCircuitSize (n + 2) (fun x => h (twin orr i j x)) (t + 1) := by
  by_cases hnt : ∃ x, h (twin orr i j x) = false
  · obtain ⟨C, hC, hsz, hCf⟩ := hh
    have hm := master (n := n + 1) (n' := n + 2) C hC
      (List.ofFn (fun k : Fin (n + 1) =>
        if k = j then Rep.wire (n + 2) else Rep.wire (i.succAbove k).val))
      [pairGate orr i.val (i.succAbove j).val]
      (by
        intro g hg
        simp only [List.mem_singleton] at hg
        subst hg
        refine ⟨?_, by simp [pairGate]⟩
        cases orr <;> simp [pairGate])
      (by
        intro a ha
        rw [List.mem_ofFn] at ha
        obtain ⟨k, hk⟩ := ha
        have := (i.succAbove k).isLt
        split_ifs at hk <;> simp only [Rep.wire.injEq] at hk <;>
          simp only [List.length_singleton] <;> omega)
      h hCf (fun x => h (twin orr i j x)) (twin orr i j)
      (by
        intro y
        rw [List.map_ofFn]
        congr 1
        funext k
        have e : wiresL [pairGate orr i.val (i.succAbove j).val] (List.ofFn y) =
            List.ofFn y ++ [(pairGate orr i.val (i.succAbove j).val).op.eval
              ([i.val, (i.succAbove j).val].map fun a => (List.ofFn y).getD a false)] := rfl
        simp only [Function.comp, e]
        by_cases hk : k = j
        · subst hk
          simp only [twin, ite_true, Rep.val]
          rw [List.getD_append_right _ _ _ _ (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getD_cons_zero, List.map_cons,
            List.map_nil, getD_ofFn]
          cases orr <;> simp [pairGate, pairOp, GateOp.eval]
        · simp only [twin, hk, ite_false, Rep.val]
          rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact (i.succAbove k).isLt), getD_ofFn])
      (fun _ => rfl) hnt
    refine mono hm ?_
    have := run_len (n + 2) C.gates
      (List.ofFn (fun k : Fin (n + 1) =>
        if k = j then Rep.wire (n + 2) else Rep.wire (i.succAbove k).val),
        [pairGate orr i.val (i.succAbove j).val])
    simp only [List.length_singleton, Circuit.size] at this hsz
    omega
  · simp only [not_exists, Bool.not_eq_false] at hnt
    have : (fun x => h (twin orr i j x)) = fun _ => true := funext hnt
    rw [this]
    exact mono (const_true_size _) (by omega)

theorem T3_lower {n : ℕ} (orr : Bool) (h : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 2))
    (j : Fin (n + 1)) (hdep : ∃ y, h y ≠ h (Function.update y j (!y j))) (t : ℕ)
    (hf : HasCircuitSize (n + 2) (fun x => h (twin orr i j x)) t) :
    HasCircuitSize (n + 1) h (t - 1) := by
  obtain ⟨y, hy⟩ := hdep
  have hne : h (Function.update y j (!orr)) ≠ h (Function.update y j orr) := by
    intro e
    apply hy
    rcases Bool.eq_false_or_eq_true (y j) with hj | hj <;> cases orr <;>
      simp only [hj, Bool.not_true, Bool.not_false] at e ⊢
    · rw [← e]; congr 1; rw [← hj, Function.update_eq_self]
    · rw [e]; congr 1; rw [← hj, Function.update_eq_self]
    · rw [e]; congr 1; rw [← hj, Function.update_eq_self]
    · rw [← e]; congr 1; rw [← hj, Function.update_eq_self]
  have hres : ∀ Y : Fin (n + 1) → Bool,
      h (twin orr i j (i.insertNth (α := fun _ => Bool) (!orr) Y)) = h Y := by
    intro Y
    rw [twin_ins]
    congr 1
    have : pairOp orr (!orr) (Y j) = Y j := by cases orr <;> simp [pairOp]
    rw [this, Function.update_eq_self]
  have h1 := T1 (fun x => h (twin orr i j x)) i (!orr)
    ⟨i.insertNth (α := fun _ => Bool) (!orr) (Function.update y j (!orr)), by
      simp only [Fin.insertNth_apply_same]
      rw [upd_ins, twin_ins, twin_ins]
      simp only [Function.update_self, Function.update_idem, Bool.not_not]
      have e1 : pairOp orr (!orr) (!orr) = !orr := by cases orr <;> rfl
      have e2 : pairOp orr orr (!orr) = orr := by cases orr <;> rfl
      rw [e1, e2]; exact hne⟩
    (by
      rcases Bool.eq_false_or_eq_true (h (Function.update y j (!orr))) with e | e
      · rcases Bool.eq_false_or_eq_true (h (Function.update y j orr)) with e' | e'
        · exact absurd (e.trans e'.symm) hne
        · exact ⟨_, (hres _).trans e'⟩
      · exact ⟨_, (hres _).trans e⟩)
    t hf
  have e : (fun Y : Fin (n + 1) → Bool =>
      (fun x => h (twin orr i j x)) (i.insertNth (α := fun _ => Bool) (!orr) Y)) = h := funext hres
  rw [e] at h1
  exact h1

theorem cast_size {m m' : ℕ} (e : m = m') (F : (Fin m → Bool) → Bool) (t : ℕ) :
    HasCircuitSize m F t ↔ HasCircuitSize m' (fun x => F (fun a => x (Fin.cast e a))) t := by
  subst e; rfl

theorem dep0 {k : ℕ} (h : (Fin (k + 1) → Bool) → Bool)
    (hd : ∃ r : Fin k → Bool, h (Fin.cons false r) ≠ h (Fin.cons true r)) :
    ∃ y, h y ≠ h (Function.update y 0 (!y 0)) := by
  obtain ⟨r, hr⟩ := hd
  refine ⟨Fin.cons false r, ?_⟩
  have e : Function.update (Fin.cons (α := fun _ => Bool) false r) 0
      (!(Fin.cons (α := fun _ => Bool) false r : Fin (k + 1) → Bool) 0) = Fin.cons true r := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · simp
    · simp [Fin.succ_ne_zero]
  rw [e]; exact hr

theorem twin_eq {k : ℕ} (orr : Bool) (x : Fin (k + 2) → Bool) :
    twin orr 0 0 x = Fin.cons (α := fun _ => Bool)
      (pairOp orr (x (Fin.cast (Nat.add_comm 2 k) (Fin.castAdd k 0)))
        (x (Fin.cast (Nat.add_comm 2 k) (Fin.castAdd k 1))))
      (fun j : Fin k => x (Fin.cast (Nat.add_comm 2 k) (Fin.natAdd 2 j))) := by
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · simp only [twin, ite_true, Fin.cons_zero]
    congr 1
  · simp only [twin, Fin.succ_ne_zero, ite_false, Fin.cons_succ]
    congr 1
    ext
    simp [Fin.succAbove]

theorem main (orr : Bool) (k s : ℕ) (h : (Fin (k + 1) → Bool) → Bool)
    (hd : ∃ r : Fin k → Bool, h (Fin.cons false r) ≠ h (Fin.cons true r)) :
    HasCircuitSize (2 + k) (fun x : Fin (2 + k) → Bool =>
      h (Fin.cons (pairOp orr (x (Fin.castAdd k 0)) (x (Fin.castAdd k 1)))
        (fun j : Fin k => x (Fin.natAdd 2 j)))) (s + 1) ↔ HasCircuitSize (k + 1) h s := by
  rw [cast_size (Nat.add_comm 2 k)]
  have e : (fun x : Fin (k + 2) → Bool => h (Fin.cons
      (pairOp orr (x (Fin.cast (Nat.add_comm 2 k) (Fin.castAdd k 0)))
        (x (Fin.cast (Nat.add_comm 2 k) (Fin.castAdd k 1))))
      (fun j : Fin k => x (Fin.cast (Nat.add_comm 2 k) (Fin.natAdd 2 j))))) =
      fun x => h (twin orr 0 0 x) := by
    funext x; rw [twin_eq]
  rw [e]
  constructor
  · intro hh
    have := T3_lower orr h 0 0 (dep0 h hd) (s + 1) hh
    simpa using this
  · intro hh
    exact T3_upper orr h 0 0 s hh

end PEqualNP.Outside.L_lib_3491

theorem PEqualNP.Outside.L_lib_3491 : ∀ (k s : ℕ) (h : (Fin (k + 1) → Bool) → Bool), (∃ r : Fin k → Bool, h (Fin.cons false r) ≠ h (Fin.cons true r)) → ((PEqualNP.MetaComplexity.HasCircuitSize (2 + k) (fun x : Fin (2 + k) → Bool => h (Fin.cons (x (Fin.castAdd k 0) && x (Fin.castAdd k 1)) (fun j : Fin k => x (Fin.natAdd 2 j)))) (s + 1) ↔ PEqualNP.MetaComplexity.HasCircuitSize (k + 1) h s) ∧ (PEqualNP.MetaComplexity.HasCircuitSize (2 + k) (fun x : Fin (2 + k) → Bool => h (Fin.cons (x (Fin.castAdd k 0) || x (Fin.castAdd k 1)) (fun j : Fin k => x (Fin.natAdd 2 j)))) (s + 1) ↔ PEqualNP.MetaComplexity.HasCircuitSize (k + 1) h s)) := by
  intro k s h hd
  exact ⟨PEqualNP.Outside.L_lib_3491.main false k s h hd, PEqualNP.Outside.L_lib_3491.main true k s h hd⟩
