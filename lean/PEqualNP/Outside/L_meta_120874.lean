import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120874_aux

open PEqualNP.CircuitLowerBounds

inductive NTree where
  | leaf (i : ℕ)
  | and (l r : NTree)
  | or (l r : NTree)
  | not (t : NTree)

def NTree.eval (x : List Bool) : NTree → Bool
  | .leaf i => x.getD i false
  | .and l r => l.eval x && r.eval x
  | .or l r => l.eval x || r.eval x
  | .not t => !(t.eval x)

def NTree.leaves : NTree → Finset ℕ
  | .leaf i => {i}
  | .and l r => l.leaves ∪ r.leaves
  | .or l r => l.leaves ∪ r.leaves
  | .not t => t.leaves

def NTree.notCount : NTree → ℕ
  | .leaf _ => 0
  | .and l r => l.notCount + r.notCount
  | .or l r => l.notCount + r.notCount
  | .not t => t.notCount + 1

def NTree.binCount : NTree → ℕ
  | .leaf _ => 0
  | .and l r => l.binCount + r.binCount + 1
  | .or l r => l.binCount + r.binCount + 1
  | .not t => t.binCount

def NTree.ReadOnce : NTree → Prop
  | .leaf _ => True
  | .and l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.leaves r.leaves
  | .or l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.leaves r.leaves
  | .not t => t.ReadOnce

lemma NTree.leaves_nonempty (t : NTree) : t.leaves.Nonempty := by
  induction t with
  | leaf i => exact ⟨i, by simp [NTree.leaves]⟩
  | and l _ ihl _ => obtain ⟨i, hi⟩ := ihl; exact ⟨i, by simp [NTree.leaves, hi]⟩
  | or l _ ihl _ => obtain ⟨i, hi⟩ := ihl; exact ⟨i, by simp [NTree.leaves, hi]⟩
  | not _ ih => exact ih

lemma NTree.binCount_lt_card (t : NTree) (hro : t.ReadOnce) : t.binCount + 1 = t.leaves.card := by
  induction t with
  | leaf i => simp [NTree.binCount, NTree.leaves]
  | and l r ihl ihr =>
    obtain ⟨h1, h2, hd⟩ := hro
    have := Finset.card_union_of_disjoint hd
    simp only [NTree.binCount, NTree.leaves, this]
    have := ihl h1; have := ihr h2; omega
  | or l r ihl ihr =>
    obtain ⟨h1, h2, hd⟩ := hro
    have := Finset.card_union_of_disjoint hd
    simp only [NTree.binCount, NTree.leaves, this]
    have := ihl h1; have := ihr h2; omega
  | not _ ih => simpa [NTree.binCount, NTree.leaves] using ih hro

lemma NTree.eval_congr (t : NTree) {x y : List Bool}
    (h : ∀ i ∈ t.leaves, x.getD i false = y.getD i false) :
    t.eval x = t.eval y := by
  induction t with
  | leaf i => exact h i (by simp [NTree.leaves])
  | and l r ihl ihr =>
    simp only [NTree.eval]
    rw [ihl (fun i hi => h i (by simp [NTree.leaves, hi])),
        ihr (fun i hi => h i (by simp [NTree.leaves, hi]))]
  | or l r ihl ihr =>
    simp only [NTree.eval]
    rw [ihl (fun i hi => h i (by simp [NTree.leaves, hi])),
        ihr (fun i hi => h i (by simp [NTree.leaves, hi]))]
  | not sub ih => simp only [NTree.eval, ih h]

lemma NTree.eval_mono_zeroNot (t : NTree) (h0 : t.notCount = 0) {x y : List Bool}
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    t.eval x = true → t.eval y = true := by
  induction t with
  | leaf i => exact h i
  | and l r ihl ihr =>
    simp only [NTree.notCount] at h0
    simp only [NTree.eval, Bool.and_eq_true]
    exact fun ⟨hl, hr⟩ => ⟨ihl (by omega) hl, ihr (by omega) hr⟩
  | or l r ihl ihr =>
    simp only [NTree.notCount] at h0
    simp only [NTree.eval, Bool.or_eq_true]
    exact fun hlr => hlr.elim (fun hl => Or.inl (ihl (by omega) hl)) (fun hr => Or.inr (ihr (by omega) hr))
  | not _ _ => simp [NTree.notCount] at h0

lemma NTree.anti_mono_of_oneNot (t : NTree) (hro : t.ReadOnce) (h1 : t.notCount = 1) :
    ∃ i ∈ t.leaves, ∀ x y : List Bool,
      (∀ j, j ≠ i → x.getD j false = y.getD j false) →
      x.getD i false = false → y.getD i false = true →
      t.eval y = true → t.eval x = true := by
  induction t with
  | leaf _ => simp [NTree.notCount] at h1
  | not sub _ =>
    have h0 : sub.notCount = 0 := by simp [NTree.notCount] at h1; omega
    obtain ⟨i, hi⟩ := sub.leaves_nonempty
    refine ⟨i, hi, fun x y hxy hxi hyi hy => ?_⟩
    simp only [NTree.eval, Bool.not_eq_true'] at hy ⊢
    cases hx : sub.eval x
    · rfl
    · have hle : ∀ j, x.getD j false = true → y.getD j false = true := by
        intro j hj
        by_cases hji : j = i
        · subst hji; rw [hxi] at hj; exact absurd hj Bool.false_ne_true
        · rwa [← hxy j hji]
      have := sub.eval_mono_zeroNot h0 hle hx
      rw [hy] at this; exact absurd this Bool.false_ne_true
  | and l r ihl ihr =>
    obtain ⟨hrol, hror, hd⟩ := hro
    simp only [NTree.notCount] at h1
    by_cases hl1 : l.notCount = 1
    · obtain ⟨i, hil, hanti⟩ := ihl hrol hl1
      refine ⟨i, by simp [NTree.leaves, hil], fun x y hxy hxi hyi hy => ?_⟩
      have hir : i ∉ r.leaves := Finset.disjoint_left.mp hd hil
      have hr : r.eval x = r.eval y := r.eval_congr (fun j hj => hxy j (fun h => hir (h ▸ hj)))
      simp only [NTree.eval, Bool.and_eq_true] at hy ⊢
      exact ⟨hanti x y hxy hxi hyi hy.1, hr.symm ▸ hy.2⟩
    · have hr1 : r.notCount = 1 := by omega
      obtain ⟨i, hir, hanti⟩ := ihr hror hr1
      refine ⟨i, by simp [NTree.leaves, hir], fun x y hxy hxi hyi hy => ?_⟩
      have hil : i ∉ l.leaves := Finset.disjoint_right.mp hd hir
      have hl : l.eval x = l.eval y := l.eval_congr (fun j hj => hxy j (fun h => hil (h ▸ hj)))
      simp only [NTree.eval, Bool.and_eq_true] at hy ⊢
      exact ⟨hl.symm ▸ hy.1, hanti x y hxy hxi hyi hy.2⟩
  | or l r ihl ihr =>
    obtain ⟨hrol, hror, hd⟩ := hro
    simp only [NTree.notCount] at h1
    by_cases hl1 : l.notCount = 1
    · obtain ⟨i, hil, hanti⟩ := ihl hrol hl1
      refine ⟨i, by simp [NTree.leaves, hil], fun x y hxy hxi hyi hy => ?_⟩
      have hir : i ∉ r.leaves := Finset.disjoint_left.mp hd hil
      have hr : r.eval x = r.eval y := r.eval_congr (fun j hj => hxy j (fun h => hir (h ▸ hj)))
      simp only [NTree.eval, Bool.or_eq_true] at hy ⊢
      exact hy.elim (fun h => Or.inl (hanti x y hxy hxi hyi h)) (fun h => Or.inr (hr.symm ▸ h))
    · have hr1 : r.notCount = 1 := by omega
      obtain ⟨i, hir, hanti⟩ := ihr hror hr1
      refine ⟨i, by simp [NTree.leaves, hir], fun x y hxy hxi hyi hy => ?_⟩
      have hil : i ∉ l.leaves := Finset.disjoint_right.mp hd hir
      have hl : l.eval x = l.eval y := l.eval_congr (fun j hj => hxy j (fun h => hil (h ▸ hj)))
      simp only [NTree.eval, Bool.or_eq_true] at hy ⊢
      exact hy.elim (fun h => Or.inl (hl.symm ▸ h)) (fun h => Or.inr (hanti x y hxy hxi hyi h))

def wiresStep (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma wiresStep_append (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresStep (gs ++ [g]) x =
      wiresStep gs x ++ [g.op.eval (g.inputs.map fun i => (wiresStep gs x).getD i false)] := by
  simp [wiresStep, List.foldl_append]

lemma wiresStep_append_list (gs1 gs2 : List Gate) (x : List Bool) :
    wiresStep (gs1 ++ gs2) x = wiresStep gs2 (wiresStep gs1 x) := by
  simp [wiresStep, List.foldl_append]

lemma wiresStep_len (gs : List Gate) (x : List Bool) :
    (wiresStep gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wiresStep]
  | append_singleton gs g ih =>
    rw [wiresStep_append, List.length_append, ih]; simp; omega

lemma wiresStep_getD_lt (gs : List Gate) (g : Gate) (x : List Bool) {w : ℕ}
    (hw : w < x.length + gs.length) :
    (wiresStep (gs ++ [g]) x).getD w false = (wiresStep gs x).getD w false := by
  rw [wiresStep_append]
  have hlen : w < (wiresStep gs x).length := by rw [wiresStep_len]; exact hw
  simp [List.getD, List.getElem?_append_left hlen]

lemma wiresStep_getD_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (wiresStep (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wiresStep gs x).getD i false) := by
  rw [wiresStep_append]
  have hlen : (wiresStep gs x).length = x.length + gs.length := wiresStep_len gs x
  simp [List.getD, hlen]

lemma wiresStep_prefix_getD (gs1 gs2 : List Gate) (x : List Bool) {w : ℕ}
    (hw : w < x.length + gs1.length) :
    (wiresStep (gs1 ++ gs2) x).getD w false = (wiresStep gs1 x).getD w false := by
  induction gs2 using List.reverseRecOn with
  | nil => simp
  | append_singleton gs2 g ih =>
    rw [← List.append_assoc, wiresStep_getD_lt (gs1 ++ gs2) g x (by simp; omega)]
    exact ih

/-- Compile a zero-NOT `NTree` into a monotone circuit appended after `base` wires. -/
def NTree.compile : ℕ → NTree → List Gate × ℕ
  | _, .leaf i => ([], i)
  | base, .and l r =>
    let (gsl, ol) := l.compile base
    let (gsr, or_) := r.compile (base + gsl.length)
    (gsl ++ gsr ++ [⟨GateOp.and, [ol, or_]⟩], base + gsl.length + gsr.length)
  | base, .or l r =>
    let (gsl, ol) := l.compile base
    let (gsr, or_) := r.compile (base + gsl.length)
    (gsl ++ gsr ++ [⟨GateOp.or, [ol, or_]⟩], base + gsl.length + gsr.length)
  | base, .not t => t.compile base

lemma NTree.compile_spec (t : NTree) (h0 : t.notCount = 0) :
    ∀ (base : ℕ) (w : List Bool), w.length = base →
      (∀ i ∈ t.leaves, i < base) →
      let (gs, o) := t.compile base
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gs.length = t.binCount ∧
      o < base + gs.length ∧
      (wiresStep gs w).getD o false = t.eval w := by
  induction t with
  | leaf i =>
    intro base w hw hlt
    dsimp only [NTree.compile, NTree.binCount, wiresStep, NTree.eval]
    exact ⟨fun _ h => False.elim (List.not_mem_nil h), rfl, by simpa using hlt i (by simp [NTree.leaves]), rfl⟩
  | not _ _ => simp [NTree.notCount] at h0
  | and l r ihl ihr =>
    simp only [NTree.notCount] at h0
    intro base w hw hlt
    have hl := ihl (by omega) base w hw (fun i hi => hlt i (by simp [NTree.leaves, hi]))
    rcases hcl : l.compile base with ⟨gsl, ol⟩
    rw [hcl] at hl
    obtain ⟨hl_op, hl_len, hl_o, hl_ev⟩ := hl
    let w1 := wiresStep gsl w
    have hw1 : w1.length = base + gsl.length := by rw [wiresStep_len, hw]
    have hr := ihr (by omega) (base + gsl.length) w1 hw1 (fun i hi => by have := hlt i (by simp [NTree.leaves, hi]); omega)
    rcases hcr : r.compile (base + gsl.length) with ⟨gsr, or_⟩
    rw [hcr] at hr
    obtain ⟨hr_op, hr_len, hr_o, hr_ev⟩ := hr
    simp only [NTree.compile, hcl, hcr, NTree.binCount]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (h | h) | rfl
      · exact hl_op g h
      · exact hr_op g h
      · simp
    · simp [hl_len, hr_len]; omega
    · simp; omega
    · rw [show base + gsl.length + gsr.length = w.length + (gsl ++ gsr).length by simp [hw]; omega,
          wiresStep_getD_last]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, NTree.eval]
      have h1 : (wiresStep (gsl ++ gsr) w).getD ol false = l.eval w := by
        rw [wiresStep_prefix_getD gsl gsr w (by omega), hl_ev]
      have h2 : (wiresStep (gsl ++ gsr) w).getD or_ false = r.eval w := by
        rw [wiresStep_append_list, hr_ev]
        apply r.eval_congr
        intro i hi
        have hil : i < base := hlt i (by simp [NTree.leaves, hi])
        have hpr := wiresStep_prefix_getD [] gsl w (w := i) (by simp [hw, hil])
        simpa [w1, wiresStep] using hpr
      rw [h1, h2]
  | or l r ihl ihr =>
    simp only [NTree.notCount] at h0
    intro base w hw hlt
    have hl := ihl (by omega) base w hw (fun i hi => hlt i (by simp [NTree.leaves, hi]))
    rcases hcl : l.compile base with ⟨gsl, ol⟩
    rw [hcl] at hl
    obtain ⟨hl_op, hl_len, hl_o, hl_ev⟩ := hl
    let w1 := wiresStep gsl w
    have hw1 : w1.length = base + gsl.length := by rw [wiresStep_len, hw]
    have hr := ihr (by omega) (base + gsl.length) w1 hw1 (fun i hi => by have := hlt i (by simp [NTree.leaves, hi]); omega)
    rcases hcr : r.compile (base + gsl.length) with ⟨gsr, or_⟩
    rw [hcr] at hr
    obtain ⟨hr_op, hr_len, hr_o, hr_ev⟩ := hr
    simp only [NTree.compile, hcl, hcr, NTree.binCount]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (h | h) | rfl
      · exact hl_op g h
      · exact hr_op g h
      · simp
    · simp [hl_len, hr_len]; omega
    · simp; omega
    · rw [show base + gsl.length + gsr.length = w.length + (gsl ++ gsr).length by simp [hw]; omega,
          wiresStep_getD_last]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false, NTree.eval]
      have h1 : (wiresStep (gsl ++ gsr) w).getD ol false = l.eval w := by
        rw [wiresStep_prefix_getD gsl gsr w (by omega), hl_ev]
      have h2 : (wiresStep (gsl ++ gsr) w).getD or_ false = r.eval w := by
        rw [wiresStep_append_list, hr_ev]
        apply r.eval_congr
        intro i hi
        have hil : i < base := hlt i (by simp [NTree.leaves, hi])
        have hpr := wiresStep_prefix_getD [] gsl w (w := i) (by simp [hw, hil])
        simpa [w1, wiresStep] using hpr
      rw [h1, h2]

def effInputs (g : Gate) : List ℕ :=
  match g.op with
  | GateOp.not => match g.inputs with | a :: _ => [a] | [] => []
  | _ => g.inputs

def wireDeps (N : ℕ) (gs : List Gate) : List (Finset ℕ) :=
  gs.foldl (fun ds g =>
    let d : Finset ℕ := ((effInputs g).map fun i => ds.getD i ∅).foldr (· ∪ ·) ∅
    ds ++ [d]) (List.ofFn (fun i : Fin N => ({i.val} : Finset ℕ)))

def isNot : GateOp → Bool
  | GateOp.not => true
  | _ => false

lemma isNot_eq_true (op : GateOp) : isNot op = true ↔ op = GateOp.not := by
  cases op <;> simp [isNot]

def binGates : List Gate → ℕ
  | [] => 0
  | g :: gs => (if isNot g.op then 0 else 1) + binGates gs

def notGates : List Gate → ℕ
  | [] => 0
  | g :: gs => (if isNot g.op then 1 else 0) + notGates gs

lemma binGates_append (gs : List Gate) (g : Gate) :
    binGates (gs ++ [g]) = binGates gs + (if isNot g.op then 0 else 1) := by
  induction gs with
  | nil => simp [binGates]
  | cons a as ih => simp [binGates, ih]; omega

lemma notGates_append (gs : List Gate) (g : Gate) :
    notGates (gs ++ [g]) = notGates gs + (if isNot g.op then 1 else 0) := by
  induction gs with
  | nil => simp [notGates]
  | cons a as ih => simp [notGates, ih]; omega

lemma bin_add_not (gs : List Gate) : binGates gs + notGates gs = gs.length := by
  induction gs with
  | nil => simp [binGates, notGates]
  | cons a as ih =>
    simp only [binGates, notGates, List.length_cons]
    cases isNot a.op <;> simp <;> omega

lemma notGates_eq_zero_of_all_ne (gs : List Gate) (hno : ∀ k : Fin gs.length, (gs.get k).op ≠ GateOp.not) :
    notGates gs = 0 := by
  induction gs with
  | nil => simp [notGates]
  | cons b bs ih =>
    have hb : isNot b.op = false := by
      cases h : isNot b.op
      · rfl
      · exact absurd ((isNot_eq_true b.op).mp h) (hno ⟨0, by simp⟩)
    simp only [notGates, hb, Bool.false_eq_true, ↓reduceIte, zero_add]
    exact ih (fun k => hno k.succ)

lemma notGates_le_one (gs : List Gate)
    (h1 : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j) :
    notGates gs ≤ 1 := by
  induction gs with
  | nil => simp [notGates]
  | cons a as ih =>
    have has : ∀ i j : Fin as.length, (as.get i).op = GateOp.not → (as.get j).op = GateOp.not → i = j := by
      intro i j hi hj
      exact Fin.succ_injective _ (h1 i.succ j.succ hi hj)
    simp only [notGates]
    cases ha : isNot a.op
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih has
    · simp only [↓reduceIte]
      have ha' : a.op = GateOp.not := (isNot_eq_true a.op).mp ha
      have h0 : notGates as = 0 := notGates_eq_zero_of_all_ne as fun k hk => by
        have := h1 ⟨0, by simp⟩ k.succ ha' hk
        simp [Fin.ext_iff] at this
      omega

lemma notGates_pos_of_exists (gs : List Gate) (i : Fin gs.length) (hi : (gs.get i).op = GateOp.not) :
    1 ≤ notGates gs := by
  induction gs with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    cases i using Fin.cases with
    | zero =>
      have ha : isNot a.op = true := (isNot_eq_true a.op).mpr hi
      simp [notGates, ha]
    | succ j =>
      have := ih j hi
      simp only [notGates]
      cases isNot a.op
      · simp [this]
      · simp

lemma wireDeps_append (N : ℕ) (gs : List Gate) (g : Gate) :
    wireDeps N (gs ++ [g]) =
      wireDeps N gs ++ [((effInputs g).map fun i => (wireDeps N gs).getD i ∅).foldr (· ∪ ·) ∅] := by
  simp [wireDeps, List.foldl_append]

lemma wireDeps_len (N : ℕ) (gs : List Gate) :
    (wireDeps N gs).length = N + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wireDeps]
  | append_singleton gs g ih => rw [wireDeps_append, List.length_append, ih]; simp; omega

lemma wireDeps_getD_lt (N : ℕ) (gs : List Gate) (g : Gate) {w : ℕ} (hw : w < N + gs.length) :
    (wireDeps N (gs ++ [g])).getD w ∅ = (wireDeps N gs).getD w ∅ := by
  rw [wireDeps_append]
  have hlen : w < (wireDeps N gs).length := by rw [wireDeps_len]; exact hw
  simp [List.getD, List.getElem?_append_left hlen]

lemma wireDeps_getD_last (N : ℕ) (gs : List Gate) (g : Gate) :
    (wireDeps N (gs ++ [g])).getD (N + gs.length) ∅ =
      ((effInputs g).map fun i => (wireDeps N gs).getD i ∅).foldr (· ∪ ·) ∅ := by
  rw [wireDeps_append]
  have hlen : (wireDeps N gs).length = N + gs.length := wireDeps_len N gs
  simp [List.getD, hlen]

lemma mem_foldr_union_iff {α β : Type} [DecidableEq β] (f : α → Finset β) (l : List α) (x : β) :
    x ∈ (l.map f).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨a, ha, hx⟩)
      · exact ⟨b, Or.inl rfl, h⟩
      · exact ⟨a, Or.inr ha, hx⟩
    · rintro ⟨a, rfl | ha, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨a, ha, hx⟩

lemma wiresStep_congr_deps (N : ℕ) (gs : List Gate)
    (hOp : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    {x y : List Bool} (hx : x.length = N) (hy : y.length = N) :
    ∀ w, (∀ i ∈ (wireDeps N gs).getD w ∅, x.getD i false = y.getD i false) →
      (wiresStep gs x).getD w false = (wiresStep gs y).getD w false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro w h
    by_cases hw : w < N
    · have hmem : w ∈ (wireDeps N []).getD w ∅ := by simp [wireDeps, List.getD, hw]
      simpa [wiresStep] using h w hmem
    · simp [wiresStep, List.getD, List.getElem?_eq_none (by omega : x.length ≤ w),
            List.getElem?_eq_none (by omega : y.length ≤ w)]
  | append_singleton gs g ih =>
    have hOp' : ∀ g' ∈ gs, (g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hOp g' (by simp [hg'])
    have hg := hOp g (by simp)
    intro w h
    by_cases hlt : w < N + gs.length
    · rw [wiresStep_getD_lt gs g x (by omega), wiresStep_getD_lt gs g y (by omega)]
      rw [wireDeps_getD_lt N gs g hlt] at h
      exact ih hOp' w h
    · by_cases heq : w = N + gs.length
      · subst heq
        rw [show N + gs.length = x.length + gs.length by omega, wiresStep_getD_last]
        rw [show x.length + gs.length = y.length + gs.length by omega, wiresStep_getD_last]
        rw [wireDeps_getD_last] at h
        rcases hg.1 with hop | hop | hop
        · rw [hop]
          congr 1
          apply List.map_congr_left
          intro a ha
          apply ih hOp' a
          intro i hi
          exact h i ((mem_foldr_union_iff (fun k => (wireDeps N gs).getD k ∅) (effInputs g) i).mpr ⟨a, by simp [effInputs, hop, ha], hi⟩)
        · rw [hop]
          congr 1
          apply List.map_congr_left
          intro a ha
          apply ih hOp' a
          intro i hi
          exact h i ((mem_foldr_union_iff (fun k => (wireDeps N gs).getD k ∅) (effInputs g) i).mpr ⟨a, by simp [effInputs, hop, ha], hi⟩)
        · rw [hop]
          cases hgi : g.inputs with
          | nil => simp [GateOp.eval]
          | cons a _ =>
            simp only [GateOp.eval, List.map_cons, List.headD_cons]
            congr 1
            apply ih hOp' a
            intro i hi
            exact h i ((mem_foldr_union_iff (fun k => (wireDeps N gs).getD k ∅) (effInputs g) i).mpr ⟨a, by simp [effInputs, hop, hgi], hi⟩)
      · simp [List.getD,
              List.getElem?_eq_none (by rw [wiresStep_len]; simp; omega : (wiresStep (gs ++ [g]) x).length ≤ w),
              List.getElem?_eq_none (by rw [wiresStep_len]; simp; omega : (wiresStep (gs ++ [g]) y).length ≤ w)]

theorem deps_card_and_readOnce_1not (N : ℕ) (gs : List Gate)
    (hOp : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    ∀ S : Finset ℕ,
      (S.biUnion (fun w => (wireDeps N gs).getD w ∅)).card ≤ S.card + binGates gs ∧
      ((S.biUnion (fun w => (wireDeps N gs).getD w ∅)).card = S.card + binGates gs →
        ∃ f : ℕ → NTree,
          (∀ w ∈ S, (f w).ReadOnce ∧ (f w).leaves = (wireDeps N gs).getD w ∅ ∧
            (∀ i ∈ (f w).leaves, i < N) ∧
            ∀ x : List Bool, x.length = N → (f w).eval x = (wiresStep gs x).getD w false) ∧
          (∑ w ∈ S, (f w).notCount) ≤ notGates gs ∧
          (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → Disjoint (f w₁).leaves (f w₂).leaves)) := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro S
    have hbase : ∀ w, ((wireDeps N []).getD w ∅).card ≤ 1 := by
      intro w
      by_cases hw : w < N
      · simp [wireDeps, List.getD, hw]
      · simp [wireDeps, List.getD, List.getElem?_eq_none (by simp; omega : (List.ofFn (fun i : Fin N => ({i.val} : Finset ℕ))).length ≤ w)]
    have hcard : (S.biUnion (fun w => (wireDeps N []).getD w ∅)).card ≤ S.card := by
      calc (S.biUnion (fun w => (wireDeps N []).getD w ∅)).card
          ≤ ∑ w ∈ S, ((wireDeps N []).getD w ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ S, 1 := Finset.sum_le_sum (fun w _ => hbase w)
        _ = S.card := by simp
    refine ⟨by simpa [binGates] using hcard, ?_⟩
    intro heq
    simp only [binGates, add_zero] at heq
    have hall1 : ∀ w ∈ S, w < N := by
      intro w hw
      by_contra hnot
      have h0 : ((wireDeps N []).getD w ∅).card = 0 := by
        simp [wireDeps, List.getD, List.getElem?_eq_none (by simp; omega : (List.ofFn (fun i : Fin N => ({i.val} : Finset ℕ))).length ≤ w)]
      have hlt : (S.biUnion (fun w => (wireDeps N []).getD w ∅)).card < S.card := by
        calc (S.biUnion (fun w => (wireDeps N []).getD w ∅)).card
            ≤ ∑ u ∈ S, ((wireDeps N []).getD u ∅).card := Finset.card_biUnion_le
          _ < ∑ _u ∈ S, 1 := Finset.sum_lt_sum (fun u _ => hbase u) ⟨w, hw, by omega⟩
          _ = S.card := by simp
      omega
    refine ⟨fun w => NTree.leaf w, ?_, by simp [NTree.notCount, notGates], ?_⟩
    · intro w hw
      have hlt := hall1 w hw
      refine ⟨trivial, ?_, ?_, ?_⟩
      · simp [NTree.leaves, wireDeps, List.getD, hlt]
      · intro i hi; simp only [NTree.leaves, Finset.mem_singleton] at hi; omega
      · intro x _; simp [NTree.eval, wiresStep]
    · intro w₁ _ w₂ _ hne; simp [NTree.leaves, hne]
  | append_singleton gs g ih =>
    have hOp' : ∀ g' ∈ gs, (g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hOp g' (by simp [hg'])
    have hg := hOp g (by simp)
    have ih' := ih hOp'
    intro S
    let top := N + gs.length
    by_cases htop : top ∈ S
    · let S0 := S.erase top
      let S' := S0 ∪ (effInputs g).toFinset
      have hU_eq : S.biUnion (fun w => (wireDeps N (gs ++ [g])).getD w ∅) =
                   S'.biUnion (fun w => (wireDeps N gs).getD w ∅) := by
        ext i
        simp only [Finset.mem_biUnion, S', S0, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
        constructor
        · rintro ⟨w, hw, hi⟩
          by_cases hwt : w = top
          · subst hwt
            rw [wireDeps_getD_last] at hi
            obtain ⟨a, ha, hia⟩ := (mem_foldr_union_iff (fun k => (wireDeps N gs).getD k ∅) (effInputs g) i).mp hi
            exact ⟨a, Or.inr ha, hia⟩
          · by_cases hlt : w < top
            · rw [wireDeps_getD_lt N gs g hlt] at hi
              exact ⟨w, Or.inl ⟨hwt, hw⟩, hi⟩
            · have hge : (wireDeps N (gs ++ [g])).length ≤ w := by rw [wireDeps_len]; simp; omega
              simp [List.getD, List.getElem?_eq_none hge] at hi
        · rintro ⟨w, hw | hw, hi⟩
          · by_cases hlt : w < top
            · exact ⟨w, hw.2, by rw [wireDeps_getD_lt N gs g hlt]; exact hi⟩
            · have hge : (wireDeps N gs).length ≤ w := by rw [wireDeps_len]; omega
              simp [List.getD, List.getElem?_eq_none hge] at hi
          · refine ⟨top, htop, ?_⟩
            rw [wireDeps_getD_last]
            exact (mem_foldr_union_iff (fun k => (wireDeps N gs).getD k ∅) (effInputs g) i).mpr ⟨w, hw, hi⟩
      have h1 : S0.card + 1 = S.card := Finset.card_erase_add_one htop
      have h2 : S'.card ≤ S0.card + (effInputs g).toFinset.card := Finset.card_union_le _ _
      have h3 : (effInputs g).toFinset.card ≤ (effInputs g).length := List.toFinset_card_le _
      have ⟨hih_card, hih_eq⟩ := ih' S'
      by_cases hnot : g.op = GateOp.not
      · -- NOT gate: effInputs g has length <= 1, binGates increases by 0, notGates increases by 1!
        have hisnot : isNot g.op = true := (isNot_eq_true g.op).mpr hnot
        have heff_le1 : (effInputs g).length ≤ 1 := by
          simp only [effInputs, hnot]; cases g.inputs <;> simp
        have hS'_card : S'.card ≤ S.card := by omega
        have hmain_card : (S.biUnion (fun w => (wireDeps N (gs ++ [g])).getD w ∅)).card ≤
            S.card + binGates (gs ++ [g]) := by
          rw [hU_eq, binGates_append, hisnot]; simp only [↓reduceIte, add_zero]; omega
        refine ⟨hmain_card, ?_⟩
        intro heq
        rw [hU_eq, binGates_append, hisnot] at heq
        simp only [↓reduceIte, add_zero] at heq
        have hS'_eq : S'.card = S.card := by omega
        have heff_len1 : (effInputs g).length = 1 := by omega
        rcases hgi : g.inputs with _ | ⟨a, rest⟩
        · simp [effInputs, hnot, hgi] at heff_len1
        have heff_eq : effInputs g = [a] := by simp [effInputs, hnot, hgi]
        have ha_not_S0 : a ∉ S0 := by
          intro hmem
          have : S' = S0 := by
            ext x; simp only [S', heff_eq, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union, Finset.mem_singleton]
            exact ⟨fun h => h.elim id (fun e => e ▸ hmem), Or.inl⟩
          have : S'.card = S0.card := congrArg Finset.card this
          omega
        have haS' : a ∈ S' := by simp [S', heff_eq]
        have hih_heq : (S'.biUnion (fun w => (wireDeps N gs).getD w ∅)).card = S'.card + binGates gs := by omega
        obtain ⟨f', hf', hnc', hdisj'⟩ := hih_eq hih_heq
        have hfa := hf' a haS'
        let t_top := NTree.not (f' a)
        have ht_ro : t_top.ReadOnce := hfa.1
        have ht_leaves : t_top.leaves = (wireDeps N (gs ++ [g])).getD top ∅ := by
          rw [wireDeps_getD_last, heff_eq]
          simp [t_top, NTree.leaves, hfa.2.1]
        have ht_lt : ∀ i ∈ t_top.leaves, i < N := hfa.2.2.1
        have ht_eval : ∀ x : List Bool, x.length = N → t_top.eval x = (wiresStep (gs ++ [g]) x).getD top false := by
          intro x hx
          rw [show top = x.length + gs.length by omega, wiresStep_getD_last, hnot, hgi]
          simp [t_top, NTree.eval, GateOp.eval, hfa.2.2.2 x hx]
        refine ⟨fun w => if w = top then t_top else f' w, ?_, ?_, ?_⟩
        · intro w hw
          by_cases hwt : w = top
          · subst hwt; simp only [↓reduceIte]; exact ⟨ht_ro, ht_leaves, ht_lt, ht_eval⟩
          · have hwS0 : w ∈ S0 := Finset.mem_erase.mpr ⟨hwt, hw⟩
            have hwS' : w ∈ S' := Finset.mem_union_left _ hwS0
            have hfw := hf' w hwS'
            have hw_lt : w < top := by
              by_contra hge0
              have hge : (wireDeps N gs).length ≤ w := by rw [wireDeps_len]; omega
              have h0 : (wireDeps N gs).getD w ∅ = ∅ := by simp [List.getD, List.getElem?_eq_none hge]
              have hlt : (S'.biUnion (fun u => (wireDeps N gs).getD u ∅)).card ≤ (S'.erase w).card + binGates gs := by
                have hsub : S'.biUnion (fun u => (wireDeps N gs).getD u ∅) =
                    (S'.erase w).biUnion (fun u => (wireDeps N gs).getD u ∅) := by
                  ext z; simp only [Finset.mem_biUnion, Finset.mem_erase]
                  constructor
                  · rintro ⟨u, hu, hz⟩
                    by_cases huw : u = w
                    · subst huw; rw [h0] at hz; simp at hz
                    · exact ⟨u, ⟨huw, hu⟩, hz⟩
                  · rintro ⟨u, ⟨_, hu⟩, hz⟩; exact ⟨u, hu, hz⟩
                rw [hsub]; exact (ih' (S'.erase w)).1
              have : (S'.erase w).card + 1 = S'.card := Finset.card_erase_add_one hwS'
              omega
            simp only [hwt, ↓reduceIte]
            refine ⟨hfw.1, ?_, hfw.2.2.1, ?_⟩
            · rw [wireDeps_getD_lt N gs g hw_lt]; exact hfw.2.1
            · intro x hx; rw [wiresStep_getD_lt gs g x (by omega)]; exact hfw.2.2.2 x hx
        · -- Sum of notCount <= notGates (gs ++ [g]) = notGates gs + 1
          rw [notGates_append, hisnot]; simp only [↓reduceIte]
          have hS_split : ∑ w ∈ S, (if w = top then t_top else f' w).notCount =
              t_top.notCount + ∑ w ∈ S0, (f' w).notCount := by
            rw [← Finset.add_sum_erase S _ htop]
            simp only [↓reduceIte]
            congr 1
            apply Finset.sum_congr rfl
            intro w hw
            have hwt : w ≠ top := (Finset.mem_erase.mp hw).1
            simp [hwt]
          have hS'_split : ∑ w ∈ S', (f' w).notCount = (f' a).notCount + ∑ w ∈ S0, (f' w).notCount := by
            have hS'_eq_ins : S' = insert a S0 := by
              ext x; simp [S', heff_eq]
            rw [hS'_eq_ins, Finset.sum_insert ha_not_S0]
          rw [hS_split]
          simp only [t_top, NTree.notCount]
          omega
        · intro w₁ hw₁ w₂ hw₂ hne
          by_cases h1t : w₁ = top
          · subst h1t
            have h2t : w₂ ≠ top := hne.symm
            have h2S0 : w₂ ∈ S0 := Finset.mem_erase.mpr ⟨h2t, hw₂⟩
            have h2a : w₂ ≠ a := fun h => ha_not_S0 (h ▸ h2S0)
            simp only [↓reduceIte, h2t, t_top, NTree.leaves]
            exact hdisj' a haS' w₂ (Finset.mem_union_left _ h2S0) h2a.symm
          · by_cases h2t : w₂ = top
            · subst h2t
              have h1S0 : w₁ ∈ S0 := Finset.mem_erase.mpr ⟨h1t, hw₁⟩
              have h1a : w₁ ≠ a := fun h => ha_not_S0 (h ▸ h1S0)
              simp only [h1t, ↓reduceIte, t_top, NTree.leaves]
              exact hdisj' w₁ (Finset.mem_union_left _ h1S0) a haS' h1a
            · simp only [h1t, h2t, ↓reduceIte]
              exact hdisj' w₁ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1t, hw₁⟩))
                w₂ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h2t, hw₂⟩)) hne
      · -- Binary AND/OR gate: exact same as before!
        have hisnot : isNot g.op = false := by
          cases h : isNot g.op
          · rfl
          · exact absurd ((isNot_eq_true g.op).mp h) hnot
        have hop_ao : g.op = GateOp.and ∨ g.op = GateOp.or := by
          rcases hg.1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hnot
        have heff_eq : effInputs g = g.inputs := by
          rcases hop_ao with h | h <;> simp [effInputs, h]
        have heff_len : (effInputs g).length = g.inputs.length := congrArg List.length heff_eq
        have hS'_card : S'.card ≤ S.card + 1 := by
          have hg2 := hg.2; omega
        have hmain_card : (S.biUnion (fun w => (wireDeps N (gs ++ [g])).getD w ∅)).card ≤
            S.card + binGates (gs ++ [g]) := by
          rw [hU_eq, binGates_append, hisnot]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        refine ⟨hmain_card, ?_⟩
        intro heq
        rw [hU_eq, binGates_append, hisnot] at heq
        simp only [Bool.false_eq_true, ↓reduceIte] at heq
        have hS'_eq : S'.card = S.card + 1 := by omega
        have hlen2 : g.inputs.length = 2 := by have hg2 := hg.2; omega
        rcases hgl : g.inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hgl] at hlen2
        have htf : (effInputs g).toFinset = {a, b} := by simp [heff_eq, hgl]
        have htf2 : ({a, b} : Finset ℕ).card = 2 := by
          have htf_c : (effInputs g).toFinset.card = ({a, b} : Finset ℕ).card := congrArg Finset.card htf
          have hg2 := hg.2
          omega
        have hab : a ≠ b := by intro h; subst h; simp at htf2
        have hdisj_S0 : Disjoint S0 ({a, b} : Finset ℕ) := by
          have hS'u : S'.card = (S0 ∪ {a, b}).card := congrArg Finset.card (by simp [S', htf])
          have hcard_u : (S0 ∪ {a, b}).card = S0.card + ({a, b} : Finset ℕ).card := by omega
          exact Finset.disjoint_iff_inter_eq_empty.mpr (by
            have := Finset.card_union_add_card_inter S0 {a, b}
            have : (S0 ∩ {a, b}).card = 0 := by omega
            exact Finset.card_eq_zero.mp this)
        have haS' : a ∈ S' := by simp [S', htf]
        have hbS' : b ∈ S' := by simp [S', htf]
        have hih_heq : (S'.biUnion (fun w => (wireDeps N gs).getD w ∅)).card = S'.card + binGates gs := by omega
        obtain ⟨f', hf', hnc', hdisj'⟩ := hih_eq hih_heq
        have hfa := hf' a haS'
        have hfb := hf' b hbS'
        have hdisj_ab : Disjoint (f' a).leaves (f' b).leaves := hdisj' a haS' b hbS' hab
        let t_top : NTree := match g.op with
          | GateOp.and => NTree.and (f' a) (f' b)
          | _ => NTree.or (f' a) (f' b)
        have ht_ro : t_top.ReadOnce := by
          rcases hop_ao with h | h <;> simp [t_top, h, NTree.ReadOnce, hfa.1, hfb.1, hdisj_ab]
        have ht_leaves : t_top.leaves = (wireDeps N (gs ++ [g])).getD top ∅ := by
          rw [wireDeps_getD_last, heff_eq, hgl]
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
          rcases hop_ao with h | h <;> simp [t_top, h, NTree.leaves, hfa.2.1, hfb.2.1]
        have ht_lt : ∀ i ∈ t_top.leaves, i < N := by
          intro i hi
          rcases hop_ao with h | h <;> simp only [t_top, h, NTree.leaves, Finset.mem_union] at hi <;>
            exact hi.elim (hfa.2.2.1 i) (hfb.2.2.1 i)
        have ht_eval : ∀ x : List Bool, x.length = N → t_top.eval x = (wiresStep (gs ++ [g]) x).getD top false := by
          intro x hx
          rw [show top = x.length + gs.length by omega, wiresStep_getD_last, hgl]
          rcases hop_ao with h | h <;> simp [t_top, h, NTree.eval, GateOp.eval, hfa.2.2.2 x hx, hfb.2.2.2 x hx]
        have ht_nc : t_top.notCount = (f' a).notCount + (f' b).notCount := by
          rcases hop_ao with h | h <;> simp [t_top, h, NTree.notCount]
        refine ⟨fun w => if w = top then t_top else f' w, ?_, ?_, ?_⟩
        · intro w hw
          by_cases hwt : w = top
          · subst hwt; simp only [↓reduceIte]; exact ⟨ht_ro, ht_leaves, ht_lt, ht_eval⟩
          · have hwS0 : w ∈ S0 := Finset.mem_erase.mpr ⟨hwt, hw⟩
            have hwS' : w ∈ S' := Finset.mem_union_left _ hwS0
            have hfw := hf' w hwS'
            have hw_lt : w < top := by
              by_contra hge0
              have hge : (wireDeps N gs).length ≤ w := by rw [wireDeps_len]; omega
              have h0 : (wireDeps N gs).getD w ∅ = ∅ := by simp [List.getD, List.getElem?_eq_none hge]
              have hlt : (S'.biUnion (fun u => (wireDeps N gs).getD u ∅)).card ≤ (S'.erase w).card + binGates gs := by
                have hsub : S'.biUnion (fun u => (wireDeps N gs).getD u ∅) =
                    (S'.erase w).biUnion (fun u => (wireDeps N gs).getD u ∅) := by
                  ext z; simp only [Finset.mem_biUnion, Finset.mem_erase]
                  constructor
                  · rintro ⟨u, hu, hz⟩
                    by_cases huw : u = w
                    · subst huw; rw [h0] at hz; simp at hz
                    · exact ⟨u, ⟨huw, hu⟩, hz⟩
                  · rintro ⟨u, ⟨_, hu⟩, hz⟩; exact ⟨u, hu, hz⟩
                rw [hsub]; exact (ih' (S'.erase w)).1
              have : (S'.erase w).card + 1 = S'.card := Finset.card_erase_add_one hwS'
              omega
            simp only [hwt, ↓reduceIte]
            refine ⟨hfw.1, ?_, hfw.2.2.1, ?_⟩
            · rw [wireDeps_getD_lt N gs g hw_lt]; exact hfw.2.1
            · intro x hx; rw [wiresStep_getD_lt gs g x (by omega)]; exact hfw.2.2.2 x hx
        · rw [notGates_append, hisnot]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have hS_split : ∑ w ∈ S, (if w = top then t_top else f' w).notCount =
              t_top.notCount + ∑ w ∈ S0, (f' w).notCount := by
            rw [← Finset.add_sum_erase S _ htop]; simp only [↓reduceIte]
            congr 1; apply Finset.sum_congr rfl; intro w hw
            simp [(Finset.mem_erase.mp hw).1]
          have ha_not_S0 : a ∉ S0 := fun h => Finset.disjoint_left.mp hdisj_S0 h (by simp)
          have hb_not_S0 : b ∉ S0 := fun h => Finset.disjoint_left.mp hdisj_S0 h (by simp)
          have hS'_split : ∑ w ∈ S', (f' w).notCount = (f' a).notCount + (f' b).notCount + ∑ w ∈ S0, (f' w).notCount := by
            have hS'_eq_ins : S' = insert a (insert b S0) := by
              ext x; simp only [S', htf, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [hS'_eq_ins, Finset.sum_insert (by simp [hab, ha_not_S0]), Finset.sum_insert hb_not_S0, Nat.add_assoc]
          omega
        · intro w₁ hw₁ w₂ hw₂ hne
          by_cases h1t : w₁ = top
          · subst h1t
            have h2t : w₂ ≠ top := hne.symm
            have h2S0 : w₂ ∈ S0 := Finset.mem_erase.mpr ⟨h2t, hw₂⟩
            have h2S' : w₂ ∈ S' := Finset.mem_union_left _ h2S0
            have h2a : w₂ ≠ a := fun h => Finset.disjoint_left.mp hdisj_S0 h2S0 (by simp [h])
            have h2b : w₂ ≠ b := fun h => Finset.disjoint_left.mp hdisj_S0 h2S0 (by simp [h])
            simp only [↓reduceIte, h2t]
            rw [ht_leaves, wireDeps_getD_last, heff_eq, hgl]
            simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
            rw [← hfa.2.1, ← hfb.2.1]
            exact Finset.disjoint_union_left.mpr ⟨hdisj' a haS' w₂ h2S' h2a.symm, hdisj' b hbS' w₂ h2S' h2b.symm⟩
          · by_cases h2t : w₂ = top
            · subst h2t
              have h1S0 : w₁ ∈ S0 := Finset.mem_erase.mpr ⟨h1t, hw₁⟩
              have h1S' : w₁ ∈ S' := Finset.mem_union_left _ h1S0
              have h1a : w₁ ≠ a := fun h => Finset.disjoint_left.mp hdisj_S0 h1S0 (by simp [h])
              have h1b : w₁ ≠ b := fun h => Finset.disjoint_left.mp hdisj_S0 h1S0 (by simp [h])
              simp only [h1t, ↓reduceIte]
              rw [ht_leaves, wireDeps_getD_last, heff_eq, hgl]
              simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
              rw [← hfa.2.1, ← hfb.2.1]
              exact Finset.disjoint_union_right.mpr ⟨hdisj' w₁ h1S' a haS' h1a, hdisj' w₁ h1S' b hbS' h1b⟩
            · simp only [h1t, h2t, ↓reduceIte]
              exact hdisj' w₁ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1t, hw₁⟩))
                w₂ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h2t, hw₂⟩)) hne
    · -- top ∉ S
      have hU_eq : S.biUnion (fun w => (wireDeps N (gs ++ [g])).getD w ∅) =
                   S.biUnion (fun w => (wireDeps N gs).getD w ∅) := by
        ext i; simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨w, hw, hi⟩
          have hwt : w ≠ top := fun h => htop (h ▸ hw)
          by_cases hlt : w < top
          · rw [wireDeps_getD_lt N gs g hlt] at hi; exact ⟨w, hw, hi⟩
          · have hge : (wireDeps N (gs ++ [g])).length ≤ w := by rw [wireDeps_len]; simp; omega
            simp [List.getD, List.getElem?_eq_none hge] at hi
        · rintro ⟨w, hw, hi⟩
          have hwt : w ≠ top := fun h => htop (h ▸ hw)
          by_cases hlt : w < top
          · exact ⟨w, hw, by rw [wireDeps_getD_lt N gs g hlt]; exact hi⟩
          · have hge : (wireDeps N gs).length ≤ w := by rw [wireDeps_len]; omega
            simp [List.getD, List.getElem?_eq_none hge] at hi
      have ⟨hle, hih_eq⟩ := ih' S
      rw [hU_eq, binGates_append]
      cases hnot : isNot g.op
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, fun heq => by omega⟩
      · simp only [↓reduceIte, add_zero]
        refine ⟨hle, fun heq => ?_⟩
        obtain ⟨f', hf', hnc', hdisj'⟩ := hih_eq heq
        refine ⟨f', ?_, ?_, hdisj'⟩
        · intro w hw
          have hfw := hf' w hw
          have hwt : w ≠ top := fun h => htop (h ▸ hw)
          have hw_lt : w < top := by
            by_contra hge0
            have hge : (wireDeps N gs).length ≤ w := by rw [wireDeps_len]; omega
            have h0 : (wireDeps N gs).getD w ∅ = ∅ := by simp [List.getD, List.getElem?_eq_none hge]
            have hlt : (S.biUnion (fun u => (wireDeps N gs).getD u ∅)).card ≤ (S.erase w).card + binGates gs := by
              have hsub : S.biUnion (fun u => (wireDeps N gs).getD u ∅) =
                  (S.erase w).biUnion (fun u => (wireDeps N gs).getD u ∅) := by
                ext z; simp only [Finset.mem_biUnion, Finset.mem_erase]
                constructor
                · rintro ⟨u, hu, hz⟩
                  by_cases huw : u = w
                  · subst huw; rw [h0] at hz; simp at hz
                  · exact ⟨u, ⟨huw, hu⟩, hz⟩
                · rintro ⟨u, ⟨_, hu⟩, hz⟩; exact ⟨u, hu, hz⟩
              rw [hsub]; exact (ih' (S.erase w)).1
            have : (S.erase w).card + 1 = S.card := Finset.card_erase_add_one hw
            omega
          refine ⟨hfw.1, ?_, hfw.2.2.1, ?_⟩
          · rw [wireDeps_getD_lt N gs g hw_lt]; exact hfw.2.1
          · intro x hx; rw [wiresStep_getD_lt gs g x (by omega)]; exact hfw.2.2.2 x hx
        · rw [notGates_append, hnot]; simp only [↓reduceIte]; omega

lemma ofFn_getD_lt {n : ℕ} (x : Fin n → Bool) (j : ℕ) (hj : j < n) :
    (List.ofFn x).getD j false = x ⟨j, hj⟩ := by
  have h1 : (List.ofFn x)[j]? = some (x ⟨j, hj⟩) := by
    rw [List.getElem?_eq_getElem (by simp [hj])]
    simp
  rw [List.getD, h1]; rfl

lemma ofFn_getD_ge {n : ℕ} (x : Fin n → Bool) (j : ℕ) (hj : ¬ j < n) :
    (List.ofFn x).getD j false = false := by
  have h1 : (List.ofFn x)[j]? = none := List.getElem?_eq_none (by simp; omega)
  rw [List.getD, h1]; rfl

def bits8 (m : ℕ) : Fin 8 → Bool := fun i => m.testBit i.val

def b2n (b : Bool) : ℕ := if b then 1 else 0

def maskOf8 (x : Fin 8 → Bool) : ℕ :=
  b2n (x 0) + 2 * (b2n (x 1) + 2 * (b2n (x 2) + 2 * (b2n (x 3) +
  2 * (b2n (x 4) + 2 * (b2n (x 5) + 2 * (b2n (x 6) + 2 * b2n (x 7)))))))

lemma b2n_le1 (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]

lemma maskOf8_lt (x : Fin 8 → Bool) : maskOf8 x < 256 := by
  unfold maskOf8
  have := b2n_le1 (x 0); have := b2n_le1 (x 1); have := b2n_le1 (x 2); have := b2n_le1 (x 3)
  have := b2n_le1 (x 4); have := b2n_le1 (x 5); have := b2n_le1 (x 6); have := b2n_le1 (x 7)
  omega

lemma testBit_step_zero (b : Bool) (n : ℕ) : (b2n b + 2 * n).testBit 0 = b := by
  cases b <;> simp [b2n, Nat.testBit_zero]

lemma testBit_step_succ (b : Bool) (n k : ℕ) : (b2n b + 2 * n).testBit (k + 1) = n.testBit k := by
  have hdiv : (b2n b + 2 * n) / 2 = n := by
    cases b
    · simp [b2n]
    · simp [b2n]; omega
  rw [Nat.testBit_succ, hdiv]

lemma testBit_b2n_zero (b : Bool) : (b2n b).testBit 0 = b := by
  cases b <;> rfl

lemma bits8_maskOf8 (x : Fin 8 → Bool) : bits8 (maskOf8 x) = x := by
  funext i
  unfold bits8 maskOf8
  fin_cases i
  · dsimp only; exact testBit_step_zero (x 0) _
  · dsimp only; exact (testBit_step_succ (x 0) _ 0).trans (testBit_step_zero (x 1) _)
  · dsimp only; exact (testBit_step_succ (x 0) _ 1).trans ((testBit_step_succ (x 1) _ 0).trans (testBit_step_zero (x 2) _))
  · dsimp only; exact (testBit_step_succ (x 0) _ 2).trans ((testBit_step_succ (x 1) _ 1).trans ((testBit_step_succ (x 2) _ 0).trans (testBit_step_zero (x 3) _)))
  · dsimp only; exact (testBit_step_succ (x 0) _ 3).trans ((testBit_step_succ (x 1) _ 2).trans ((testBit_step_succ (x 2) _ 1).trans ((testBit_step_succ (x 3) _ 0).trans (testBit_step_zero (x 4) _))))
  · dsimp only; exact (testBit_step_succ (x 0) _ 4).trans ((testBit_step_succ (x 1) _ 3).trans ((testBit_step_succ (x 2) _ 2).trans ((testBit_step_succ (x 3) _ 1).trans ((testBit_step_succ (x 4) _ 0).trans (testBit_step_zero (x 5) _)))))
  · dsimp only; exact (testBit_step_succ (x 0) _ 5).trans ((testBit_step_succ (x 1) _ 4).trans ((testBit_step_succ (x 2) _ 3).trans ((testBit_step_succ (x 3) _ 2).trans ((testBit_step_succ (x 4) _ 1).trans ((testBit_step_succ (x 5) _ 0).trans (testBit_step_zero (x 6) _))))))
  · dsimp only; exact (testBit_step_succ (x 0) _ 6).trans ((testBit_step_succ (x 1) _ 5).trans ((testBit_step_succ (x 2) _ 4).trans ((testBit_step_succ (x 3) _ 3).trans ((testBit_step_succ (x 4) _ 2).trans ((testBit_step_succ (x 5) _ 1).trans ((testBit_step_succ (x 6) _ 0).trans (testBit_b2n_zero (x 7))))))))

def edgeFn8 (es : List ℕ) (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < es.length / 2,
    (List.ofFn x).getD (es.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2 * i + 1) 0) false = true)

def checkRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k + 1 => P lo && checkRange P (lo + 1) k

lemma checkRange_spec (P : ℕ → Bool) : ∀ k lo m, lo ≤ m → m < lo + k →
    checkRange P lo k = true → P m = true := by
  intro k
  induction k with
  | zero => intro lo m h1 h2; omega
  | succ k ih =>
    intro lo m h1 h2 h
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : m = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) m (by omega) (by omega) h.2

lemma eval_eq_of_all256 (cGates : List Gate) (cOut : ℕ) (es : List ℕ)
    (h0 : checkRange (fun m => Circuit.eval ⟨cGates, cOut⟩ (List.ofFn (bits8 m)) == edgeFn8 es (bits8 m)) 0 64 = true)
    (h1 : checkRange (fun m => Circuit.eval ⟨cGates, cOut⟩ (List.ofFn (bits8 m)) == edgeFn8 es (bits8 m)) 64 64 = true)
    (h2 : checkRange (fun m => Circuit.eval ⟨cGates, cOut⟩ (List.ofFn (bits8 m)) == edgeFn8 es (bits8 m)) 128 64 = true)
    (h3 : checkRange (fun m => Circuit.eval ⟨cGates, cOut⟩ (List.ofFn (bits8 m)) == edgeFn8 es (bits8 m)) 192 64 = true) :
    ∀ x : Fin 8 → Bool, Circuit.eval ⟨cGates, cOut⟩ (List.ofFn x) = edgeFn8 es x := by
  intro x
  let P : ℕ → Bool := fun m => Circuit.eval ⟨cGates, cOut⟩ (List.ofFn (bits8 m)) == edgeFn8 es (bits8 m)
  let m := maskOf8 x
  have hlt : m < 256 := maskOf8_lt x
  have hm : P m = true := by
    by_cases c0 : m < 64
    · exact checkRange_spec P 64 0 m (by omega) (by omega) h0
    · by_cases c1 : m < 128
      · exact checkRange_spec P 64 64 m (by omega) (by omega) h1
      · by_cases c2 : m < 192
        · exact checkRange_spec P 64 128 m (by omega) (by omega) h2
        · exact checkRange_spec P 64 192 m (by omega) (by omega) h3
  have hm' : Circuit.eval ⟨cGates, cOut⟩ (List.ofFn (bits8 (maskOf8 x))) = edgeFn8 es (bits8 (maskOf8 x)) :=
    beq_iff_eq.mp hm
  rw [bits8_maskOf8] at hm'
  exact hm'

lemma edgeEss_of_all8 (es : List ℕ)
    (h1 : (List.range (es.length / 2)).all (fun i => es.getD (2 * i) 0 != es.getD (2 * i + 1) 0) = true)
    (h2 : (List.range 8).all (fun v => (List.range (es.length / 2)).any (fun i =>
      (es.getD (2 * i) 0 == v && es.getD (2 * i + 1) 0 < 8) ||
      (es.getD (2 * i + 1) 0 == v && es.getD (2 * i) 0 < 8))) = true) :
    ∀ i : Fin 8, ∃ x : Fin 8 → Bool,
      edgeFn8 es (Function.update x i false) = false ∧ edgeFn8 es (Function.update x i true) = true := by
  intro i
  have hv := List.all_eq_true.mp h2 i.val (List.mem_range.mpr i.isLt)
  obtain ⟨k, hk, hkv⟩ := List.any_eq_true.mp hv
  have hklt : k < es.length / 2 := List.mem_range.mp hk
  have hne : es.getD (2 * k) 0 ≠ es.getD (2 * k + 1) 0 := by
    have := List.all_eq_true.mp h1 k (List.mem_range.mpr hklt)
    simpa [bne_iff_ne] using this
  -- Pick the neighbor w of i in edge k
  let a := es.getD (2 * k) 0
  let b := es.getD (2 * k + 1) 0
  have hdisj : (a = i.val ∧ b < 8) ∨ (b = i.val ∧ a < 8) := by
    simpa [a, b, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hkv
  let w : ℕ := if a = i.val then b else a
  have hw_lt : w < 8 := by
    rcases hdisj with ⟨h, hlt⟩ | ⟨h, hlt⟩
    · simp [w, h, hlt]
    · simp only [w]; split_ifs <;> omega
  have hw_ne : w ≠ i.val := by
    rcases hdisj with ⟨h, _⟩ | ⟨h, _⟩
    · simp only [w, h, ↓reduceIte]; exact hne.symm ∘ (fun e => e.trans h.symm)
    · by_cases ha : a = i.val
      · exact absurd (ha.trans h.symm) hne
      · simp only [w, ha, ↓reduceIte]; exact ha
  let x : Fin 8 → Bool := fun j => decide (j.val = w)
  refine ⟨x, ?_, ?_⟩
  · -- Only w is true in Function.update x i false -> no edge has both endpoints true!
    unfold edgeFn8
    rw [decide_eq_false_iff_not]
    rintro ⟨j, hj, hj1, hj2⟩
    have hjne : es.getD (2 * j) 0 ≠ es.getD (2 * j + 1) 0 := by
      have := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
      simpa [bne_iff_ne] using this
    have honly : ∀ t : ℕ, (List.ofFn (Function.update x i false)).getD t false = true → t = w := by
      intro t ht
      by_cases ht8 : t < 8
      · rw [ofFn_getD_lt _ t ht8] at ht
        by_cases hti : (⟨t, ht8⟩ : Fin 8) = i
        · rw [hti, Function.update_self] at ht; exact absurd ht Bool.false_ne_true
        · rw [Function.update_of_ne hti] at ht; simpa [x] using ht
      · rw [ofFn_getD_ge _ t ht8] at ht; exact absurd ht Bool.false_ne_true
    exact hjne ((honly _ hj1).trans (honly _ hj2).symm)
  · -- Edge k has endpoints {i, w}, both true in Function.update x i true!
    unfold edgeFn8
    rw [decide_eq_true_eq]
    refine ⟨k, hklt, ?_, ?_⟩
    · by_cases ha : a = i.val
      · change (List.ofFn (Function.update x i true)).getD a false = true
        rw [ofFn_getD_lt _ a (by omega)]
        have : (⟨a, by omega⟩ : Fin 8) = i := Fin.ext ha
        rw [this, Function.update_self]
      · have hw_eq : a = w := by simp [w, ha]
        change (List.ofFn (Function.update x i true)).getD a false = true
        rw [ofFn_getD_lt _ a (by omega)]
        have hne_i : (⟨a, by omega⟩ : Fin 8) ≠ i := fun h => ha (congrArg Fin.val h)
        rw [Function.update_of_ne hne_i]; simp [x, hw_eq]
    · by_cases hb : b = i.val
      · change (List.ofFn (Function.update x i true)).getD b false = true
        rw [ofFn_getD_lt _ b (by omega)]
        have : (⟨b, by omega⟩ : Fin 8) = i := Fin.ext hb
        rw [this, Function.update_self]
      · have ha : a = i.val := by rcases hdisj with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact absurd h hb
        have hw_eq : b = w := by simp [w, ha]
        change (List.ofFn (Function.update x i true)).getD b false = true
        rw [ofFn_getD_lt _ b (by omega)]
        have hne_i : (⟨b, by omega⟩ : Fin 8) ≠ i := fun h => hb (congrArg Fin.val h)
        rw [Function.update_of_ne hne_i]; simp [x, hw_eq]

/-- Universal Master Theorem for 8-input monotone functions with a <= 9-gate monotone witness! -/
theorem one_not_saves_nothing_of_mono9 (f : (Fin 8 → Bool) → Bool)
    (cGates : List Gate) (cOut : ℕ)
    (hcOp : ∀ g ∈ cGates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hcLen : cGates.length ≤ 9)
    (hcEval : ∀ x : Fin 8 → Bool, Circuit.eval ⟨cGates, cOut⟩ (List.ofFn x) = f x)
    (hEss : ∀ i : Fin 8, ∃ x : Fin 8 → Bool, f (Function.update x i false) = false ∧ f (Function.update x i true) = true) :
    ∀ (gates : List Gate) (o : ℕ),
      (∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ i j : Fin gates.length, (gates.get i).op = GateOp.not → (gates.get j).op = GateOp.not → i = j) →
      (∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = f x) →
      ∃ (gates' : List Gate) (o' : ℕ),
        (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        gates'.length ≤ gates.length ∧
        ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = f x := by
  intro gates o hOp hOneNot hEq
  by_cases hhas : ∃ i : Fin gates.length, (gates.get i).op = GateOp.not
  · by_cases h9 : 9 ≤ gates.length
    · exact ⟨cGates, cOut, hcOp, by omega, hcEval⟩
    · obtain ⟨in0, hin0⟩ := hhas
      have hnc_ge : 1 ≤ notGates gates := notGates_pos_of_exists gates in0 hin0
      have hnc_le : notGates gates ≤ 1 := notGates_le_one gates hOneNot
      have hsum : binGates gates + notGates gates = gates.length := bin_add_not gates
      let D := (wireDeps 8 gates).getD o ∅
      have hsub : Finset.range 8 ⊆ D := by
        intro i hi
        have hilt : i < 8 := Finset.mem_range.mp hi
        by_contra hnot
        obtain ⟨x, hf0, hf1⟩ := hEss ⟨i, hilt⟩
        let x0 := List.ofFn (Function.update x ⟨i, hilt⟩ false)
        let x1 := List.ofFn (Function.update x ⟨i, hilt⟩ true)
        have hagree : ∀ j ∈ D, x0.getD j false = x1.getD j false := by
          intro j hj
          have hji : j ≠ i := fun h => hnot (h ▸ hj)
          by_cases hj8 : j < 8
          · rw [ofFn_getD_lt _ j hj8, ofFn_getD_lt _ j hj8]
            have hne : (⟨j, hj8⟩ : Fin 8) ≠ ⟨i, hilt⟩ := fun h => hji (congrArg Fin.val h)
            rw [Function.update_of_ne hne, Function.update_of_ne hne]
          · rw [ofFn_getD_ge _ j hj8, ofFn_getD_ge _ j hj8]
        have heq01 := wiresStep_congr_deps 8 gates hOp (by simp [x0]) (by simp [x1]) o hagree
        have h0 : (wiresStep gates x0).getD o false = false := by
          have := hEq (Function.update x ⟨i, hilt⟩ false)
          simpa [Circuit.eval, Circuit.wires, wiresStep, x0, hf0] using this
        have h1 : (wiresStep gates x1).getD o false = true := by
          have := hEq (Function.update x ⟨i, hilt⟩ true)
          simpa [Circuit.eval, Circuit.wires, wiresStep, x1, hf1] using this
        rw [h0, h1] at heq01; exact Bool.false_ne_true heq01
      have hD_lb : 8 ≤ D.card := by
        have := Finset.card_le_card hsub; simpa using this
      have ⟨hD_ub, hD_eq⟩ := deps_card_and_readOnce_1not 8 gates hOp {o}
      rw [Finset.singleton_biUnion, Finset.card_singleton] at hD_ub hD_eq
      change D.card ≤ 1 + binGates gates at hD_ub
      have heq : D.card = 1 + binGates gates := by omega
      obtain ⟨fT, hfT, hncT, _⟩ := hD_eq heq
      simp only [Finset.sum_singleton] at hncT
      obtain ⟨hro, hleaves, hltN, heval⟩ := hfT o (by simp)
      let t := fT o
      have hte : ∀ x : Fin 8 → Bool, t.eval (List.ofFn x) = f x := fun x => by
        have := heval (List.ofFn x) (by simp)
        have h2 := hEq x
        simpa [Circuit.eval, Circuit.wires, wiresStep] using this.trans h2
      have htleaves_card : t.leaves.card = D.card := congrArg Finset.card hleaves
      have htnc_le : t.notCount ≤ notGates gates := hncT
      by_cases ht0 : t.notCount = 0
      · have hcomp := t.compile_spec ht0 8
        rcases hct : t.compile 8 with ⟨gs', o'⟩
        have hbc : t.binCount + 1 = t.leaves.card := t.binCount_lt_card hro
        have h0 := hcomp (List.ofFn (fun _ : Fin 8 => false)) (by simp) hltN
        rw [hct] at h0
        refine ⟨gs', o', h0.1, by rw [h0.2.1]; omega, fun x => ?_⟩
        have hx := hcomp (List.ofFn x) (by simp) hltN
        rw [hct] at hx
        have hxe : (wiresStep gs' (List.ofFn x)).getD o' false = t.eval (List.ofFn x) := hx.2.2.2
        change (wiresStep gs' (List.ofFn x)).getD o' false = f x
        rw [hxe, hte x]
      · have ht1 : t.notCount = 1 := by omega
        obtain ⟨i, hi, hanti⟩ := t.anti_mono_of_oneNot hro ht1
        have hilt : i < 8 := hltN i hi
        obtain ⟨x, hf0, hf1⟩ := hEss ⟨i, hilt⟩
        let x0 := List.ofFn (Function.update x ⟨i, hilt⟩ false)
        let x1 := List.ofFn (Function.update x ⟨i, hilt⟩ true)
        have hxy : ∀ j, j ≠ i → x0.getD j false = x1.getD j false := by
          intro j hji
          by_cases hj8 : j < 8
          · rw [ofFn_getD_lt _ j hj8, ofFn_getD_lt _ j hj8]
            have hne : (⟨j, hj8⟩ : Fin 8) ≠ ⟨i, hilt⟩ := fun h => hji (congrArg Fin.val h)
            rw [Function.update_of_ne hne, Function.update_of_ne hne]
          · rw [ofFn_getD_ge _ j hj8, ofFn_getD_ge _ j hj8]
        have hx0i : x0.getD i false = false := by rw [ofFn_getD_lt _ i hilt, Function.update_self]
        have hx1i : x1.getD i false = true := by rw [ofFn_getD_lt _ i hilt, Function.update_self]
        have hy : t.eval x1 = true := by simpa [x1, hf1] using hte (Function.update x ⟨i, hilt⟩ true)
        have hx : t.eval x0 = true := hanti x0 x1 hxy hx0i hx1i hy
        have hx' : t.eval x0 = false := by simpa [x0, hf0] using hte (Function.update x ⟨i, hilt⟩ false)
        rw [hx'] at hx; exact absurd hx Bool.false_ne_true
  · refine ⟨gates, o, fun g hg => ?_, le_rfl, hEq⟩
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hg
    have hnot : (gates.get idx).op ≠ GateOp.not := fun h => hhas ⟨idx, h⟩
    have hgi := hOp g hg
    rw [hidx] at hnot
    rcases hgi.1 with h | h | h
    · exact ⟨Or.inl h, hgi.2⟩
    · exact ⟨Or.inr h, hgi.2⟩
    · exact absurd h hnot

end PEqualNP.Outside.L_meta_120874_aux

theorem PEqualNP.Outside.L_meta_120874 :
    ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  exact PEqualNP.Outside.L_meta_120874_aux.one_not_saves_nothing_of_mono9
    (PEqualNP.Outside.L_meta_120874_aux.edgeFn8 [0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7])
    [⟨.or, [0, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 15]⟩]
    16 (by simp) (by decide)
    (PEqualNP.Outside.L_meta_120874_aux.eval_eq_of_all256 _ _ _ (by decide) (by decide) (by decide) (by decide))
    (PEqualNP.Outside.L_meta_120874_aux.edgeEss_of_all8 _ (by decide) (by decide))
