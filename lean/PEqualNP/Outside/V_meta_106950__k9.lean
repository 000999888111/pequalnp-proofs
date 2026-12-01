import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_106950__k9

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

def isNot : GateOp → Bool
  | .not => true
  | _ => false

lemma isNot_true (op : GateOp) : isNot op = true ↔ op = .not := by
  cases op <;> simp [isNot]

def effectiveInputs (g : Gate) : List ℕ :=
  if isNot g.op then g.inputs.take 1 else g.inputs

lemma evalEffective (g : Gate) (f : ℕ → Bool) :
    g.op.eval (g.inputs.map f) = g.op.eval ((effectiveInputs g).map f) := by
  by_cases h : g.op = .not
  · simp only [effectiveInputs, h, isNot, if_true, GateOp.eval]
    cases g.inputs <;> rfl
  · simp [effectiveInputs, isNot_true, h]

def supportBudget (gs : List Gate) : ℕ :=
  (gs.filter fun g => !isNot g.op).length

lemma supportBudget_snoc (gs : List Gate) (g : Gate) :
    supportBudget (gs ++ [g]) = supportBudget gs + (if isNot g.op then 0 else 1) := by
  cases h : isNot g.op <;> simp [supportBudget, h]

lemma effectiveArity (g : Gate) (h : g.inputs.length ≤ 2) :
    (effectiveInputs g).length ≤ 1 + (if isNot g.op then 0 else 1) := by
  cases hn : isNot g.op
  · simpa [effectiveInputs, hn] using h
  · simp [effectiveInputs, hn, List.length_take]

def phaseBit (neg x : Bool) : Bool := if neg then !x else x

def phase (P : Finset Nat) (x : Nat → Bool) (i : Nat) : Bool :=
  phaseBit (decide (i ∈ P)) (x i)

lemma phase_twice (P : Finset Nat) (x : Nat → Bool) : phase P (phase P x) = x := by
  funext i
  by_cases h : i ∈ P <;> simp [phase, phaseBit, h]

def Depends (F : (Nat → Bool) → Bool) (N : Finset Nat) : Prop :=
  ∀ x y : Nat → Bool, (∀ i ∈ N, x i = y i) → F x = F y

lemma phase_depends {F G : (Nat → Bool) → Bool} {N P : Finset Nat}
    (h : Depends F N) (same : ∀ x, F x = G (phase P x)) : Depends G N := by
  intro x y eq
  have agree : ∀ i ∈ N, phase P x i = phase P y i := by
    intro i hi
    simp [phase, eq i hi]
  have hx := same (phase P x)
  have hy := same (phase P y)
  rw [phase_twice] at hx hy
  exact hx.symm.trans ((h _ _ agree).trans hy)

def Fan (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def MonoGate (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def orientedGate (g : Gate) (neg : Bool) : Gate :=
  ⟨(match g.op with
     | .and => if neg then .or else .and
     | .or => if neg then .and else .or
     | _ => .or), effectiveInputs g⟩

def inputPhase (g : Gate) (neg : Bool) : Bool := if isNot g.op then !neg else neg

lemma oriented_mono (g : Gate) (neg : Bool) (h : Fan g) : MonoGate (orientedGate g neg) := by
  have bound := effectiveArity g h.2
  rcases h.1 with h | h | h <;> cases neg <;>
    simp [MonoGate, orientedGate, h, effectiveInputs, isNot, List.length_take] at * <;> omega

lemma oriented_eval (g : Gate) (neg : Bool) (x y : Nat → Bool) (h : Fan g)
    (tight : (effectiveInputs g).length = 1 + (if isNot g.op then 0 else 1))
    (eq : ∀ i ∈ effectiveInputs g, y i = phaseBit (inputPhase g neg) (x i)) :
    (orientedGate g neg).op.eval ((orientedGate g neg).inputs.map y) =
      phaseBit neg (g.op.eval (g.inputs.map x)) := by
  change (orientedGate g neg).op.eval ((effectiveInputs g).map y) = _
  rw [evalEffective g x]
  rcases h.1 with hop | hop | hop
  · have len : (effectiveInputs g).length = 2 := by simpa [hop, isNot] using tight
    obtain ⟨a, b, elems⟩ := List.length_eq_two.mp len
    have ha := eq a (by simp [elems])
    have hb := eq b (by simp [elems])
    cases neg <;> cases ea : x a <;> cases eb : x b <;>
      simp [orientedGate, hop, inputPhase, isNot, phaseBit, elems, GateOp.eval, ha, hb, ea, eb]
  · have len : (effectiveInputs g).length = 2 := by simpa [hop, isNot] using tight
    obtain ⟨a, b, elems⟩ := List.length_eq_two.mp len
    have ha := eq a (by simp [elems])
    have hb := eq b (by simp [elems])
    cases neg <;> cases ea : x a <;> cases eb : x b <;>
      simp [orientedGate, hop, inputPhase, isNot, phaseBit, elems, GateOp.eval, ha, hb, ea, eb]
  · have len : (effectiveInputs g).length = 1 := by simpa [hop, isNot] using tight
    obtain ⟨a, elems⟩ := List.length_eq_one_iff.mp len
    have ha := eq a (by simp [elems])
    cases neg <;> cases ea : x a <;>
      simp [orientedGate, hop, inputPhase, isNot, phaseBit, elems, GateOp.eval, ha, ea]

def phaseRun : List Gate → Nat → (Nat → Bool) → Nat → Bool
  | [], _, x => x
  | g :: gs, t, x =>
    phaseRun gs (t + 1) (Function.update x t (g.op.eval (g.inputs.map x)))

lemma phaseRun_eq (gs : List Gate) : ∀ w : List Bool, ∀ i,
    (wiresFrom gs w).getD i false = phaseRun gs w.length (fun j => w.getD j false) i := by
  induction gs with
  | nil => intro w i; rfl
  | cons g gs ih =>
    intro w i
    have e : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [e, ih, List.length_append, List.length_singleton, phaseRun]
    congr 2
    funext j
    rw [getD_snoc, Function.update_apply]

lemma supportBudget_cons (g : Gate) (gs : List Gate) :
    supportBudget (g :: gs) = supportBudget gs + (if isNot g.op then 0 else 1) := by
  cases h : isNot g.op <;> simp [supportBudget, h]

lemma phaseBack (o : Nat) (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t, ∃ N : Finset Nat, N.card ≤ 1 + supportBudget gs ∧
      Depends (fun x => phaseRun gs t x o) N ∧
      (N.card = 1 + supportBudget gs →
        ∃ (P : Finset Nat) (cs : List Gate), cs.length = gs.length ∧
          (∀ g ∈ cs, MonoGate g) ∧
          ∀ x, phaseRun gs t x o = phaseRun cs t (phase P x) o) := by
  induction gs with
  | nil =>
    intro t
    refine ⟨{o}, by simp [supportBudget], fun x y same => same o (by simp), ?_⟩
    intro _
    refine ⟨∅, [], rfl, by simp, ?_⟩
    intro x
    simp [phaseRun, phase, phaseBit]
  | cons g gs ih =>
    intro t
    have hg := fan g List.mem_cons_self
    obtain ⟨D, bound, dep, realize⟩ := ih
      (fun h hm => fan h (List.mem_cons_of_mem _ hm)) (t + 1)
    by_cases reads : t ∈ D
    · let W := (effectiveInputs g).toFinset
      have union := Finset.card_union_add_card_inter (D.erase t) W
      have erase := Finset.card_erase_of_mem reads
      have argCard : W.card ≤ (effectiveInputs g).length := List.toFinset_card_le _
      have argBound := effectiveArity g hg.2
      have nonempty : 0 < D.card := Finset.card_pos.mpr ⟨t, reads⟩
      refine ⟨D.erase t ∪ W, ?_, ?_, ?_⟩
      · rw [supportBudget_cons]
        omega
      · intro x y agree
        simp only [phaseRun]
        apply dep
        intro i hi
        by_cases e : i = t
        · subst i
          simp only [Function.update_self]
          rw [evalEffective g x, evalEffective g y]
          congr 1
          exact List.map_congr_left (fun a ha => agree a
            (Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))
        · simp only [Function.update_of_ne e]
          exact agree i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hi⟩))
      · intro tight
        rw [supportBudget_cons] at tight
        have tailTight : D.card = 1 + supportBudget gs := by omega
        have fullArity : (effectiveInputs g).length = 1 + (if isNot g.op then 0 else 1) := by omega
        have emptyInter : D.erase t ∩ W = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨P, cs, csLen, csMono, same⟩ := realize tailTight
        have gDep : Depends (fun x => phaseRun cs (t + 1) x o) D := phase_depends dep same
        let neg := decide (t ∈ P)
        let h := orientedGate g neg
        let child := inputPhase g neg
        let P' := (P.filter fun i => i ∉ W) ∪ if child then W else ∅
        have flipInside (i : Nat) (hi : i ∈ W) : decide (i ∈ P') = child := by
          cases e : child <;> simp [P', hi, e]
        have flipOutside (i : Nat) (hi : i ∉ W) : decide (i ∈ P') = decide (i ∈ P) := by
          cases e : child <;> simp [P', hi, e]
        refine ⟨P', h :: cs, by simpa using congrArg Nat.succ csLen, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | rest
          · exact oriented_mono _ _ hg
          · exact csMono b rest
        · intro x
          simp only [phaseRun]
          rw [same]
          apply gDep
          intro i hi
          by_cases ei : i = t
          · subst i
            have rel : ∀ a ∈ effectiveInputs g, phase P' x a = phaseBit child (x a) := by
              intro a ha
              unfold phase
              rw [flipInside a (List.mem_toFinset.mpr ha)]
            simp only [phase, Function.update_self]
            exact (oriented_eval g neg x (phase P' x) hg fullArity rel).symm
          · have notInW : i ∉ W := by
              intro inW
              have both : i ∈ D.erase t ∩ W := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ei, hi⟩, inW⟩
              simpa [emptyInter] using both
            simp only [phase, Function.update_of_ne ei]
            rw [flipOutside i notInW]
    · refine ⟨D, ?_, ?_, ?_⟩
      · rw [supportBudget_cons]
        omega
      · intro x y agree
        simp only [phaseRun]
        apply dep
        intro i hi
        have e : i ≠ t := fun eq => reads (eq ▸ hi)
        simp only [Function.update_of_ne e]
        exact agree i hi
      · intro tight
        rw [supportBudget_cons] at tight
        obtain ⟨P, cs, csLen, csMono, same⟩ := realize (by omega)
        have gDep : Depends (fun x => phaseRun cs (t + 1) x o) D := phase_depends dep same
        let h : Gate := ⟨.or, []⟩
        refine ⟨P, h :: cs, by simpa using congrArg Nat.succ csLen, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | rest
          · simp [h, MonoGate]
          · exact csMono b rest
        · intro x
          simp only [phaseRun]
          rw [same]
          apply gDep
          intro i hi
          have e : i ≠ t := fun eq => reads (eq ▸ hi)
          simp [phase, Function.update_of_ne e]

lemma monoGateEval (g : Gate) (h : MonoGate g) (x y : Nat → Bool)
    (order : ∀ i, x i = true → y i = true)
    (hx : g.op.eval (g.inputs.map x) = true) :
    g.op.eval (g.inputs.map y) = true := by
  rcases h.1 with hOp | hOp <;> rw [hOp] at hx ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at hx ⊢
    exact fun i hi => order i (hx i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at hx ⊢
    obtain ⟨i, hi, ht⟩ := hx
    exact ⟨i, hi, order i ht⟩

lemma monoPhaseRun (gs : List Gate) (mono : ∀ g ∈ gs, MonoGate g) :
    ∀ t (x y : Nat → Bool) o, (∀ i, x i = true → y i = true) →
      phaseRun gs t x o = true → phaseRun gs t y o = true := by
  induction gs with
  | nil =>
    intro t x y o h
    exact h o
  | cons g gs ih =>
    intro t x y o order hx
    simp only [phaseRun] at hx ⊢
    refine ih (fun h hm => mono h (List.mem_cons_of_mem _ hm)) _ _ _ _ ?_ hx
    intro i
    by_cases ei : i = t
    · subst i
      simp only [Function.update_self]
      exact monoGateEval g (mono g List.mem_cons_self) x y order
    · simp only [Function.update_of_ne ei]
      exact order i

def inputValues {n : Nat} (x : Fin n → Bool) (i : Nat) : Bool := (List.ofFn x).getD i false

lemma inputValues_at {n : Nat} (x : Fin n → Bool) (i : Fin n) : inputValues x i.val = x i := by
  simp only [inputValues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]

lemma inputValues_same {n : Nat} (x y : Fin n → Bool) (i : Fin n)
    (same : ∀ j : Fin n, j ≠ i → x j = y j) (j : Nat) (ne : j ≠ i.val) :
    inputValues x j = inputValues y j := by
  by_cases hj : j < n
  · change inputValues x (⟨j, hj⟩ : Fin n).val = inputValues y (⟨j, hj⟩ : Fin n).val
    rw [inputValues_at, inputValues_at]
    exact same _ (fun e => ne (congrArg Fin.val e))
  · have hx : (List.ofFn x).length ≤ j := by simpa using Nat.le_of_not_gt hj
    have hy : (List.ofFn y).length ≤ j := by simpa using Nat.le_of_not_gt hj
    simp only [inputValues, List.getD_eq_getElem?_getD, List.getElem?_eq_none hx, List.getElem?_eq_none hy]

lemma evalInputValues {n : Nat} (gs : List Gate) (o : Nat) (x : Fin n → Bool) :
    (Circuit.mk gs o).eval (List.ofFn x) = phaseRun gs n (inputValues x) o := by
  change (wiresFrom gs (List.ofFn x)).getD o false = _
  rw [phaseRun_eq, List.length_ofFn]
  rfl

lemma monoTightN {n : Nat} (gs : List Gate) (o : Nat) (F : (Fin n → Bool) → Bool)
    (fan : ∀ g ∈ gs, Fan g)
    (budget : supportBudget gs + 1 ≤ n)
    (eval : ∀ x : Fin n → Bool, (Circuit.mk gs o).eval (List.ofFn x) = F x)
    (rises : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ j : Fin n, j ≠ i → x j = y j) ∧
      x i = false ∧ y i = true ∧ F x = false ∧ F y = true) :
    ∃ cs : List Gate, cs.length = gs.length ∧ (∀ g ∈ cs, MonoGate g) ∧
      ∀ x : Fin n → Bool, (Circuit.mk cs o).eval (List.ofFn x) = F x := by
  obtain ⟨N, bound, dep, exactPhase⟩ := phaseBack o gs fan n
  have orig (x : Fin n → Bool) : phaseRun gs n (inputValues x) o = F x :=
    (evalInputValues gs o x).symm.trans (eval x)
  have required : Finset.range n ⊆ N := by
    intro i hi
    let j : Fin n := ⟨i, Finset.mem_range.mp hi⟩
    by_contra absent
    obtain ⟨x, y, same, _, _, fx, fy⟩ := rises j
    have agrees : ∀ k ∈ N, inputValues x k = inputValues y k := by
      intro k hk
      exact inputValues_same x y j same k (fun e => by
        have ei : k = i := e
        exact absent (ei ▸ hk))
    have conflict := dep (inputValues x) (inputValues y) agrees
    change phaseRun gs n (inputValues x) o = phaseRun gs n (inputValues y) o at conflict
    rw [orig x, orig y, fx, fy] at conflict
    contradiction
  have card := Finset.card_le_card required
  simp only [Finset.card_range] at card
  obtain ⟨P, cs, len, mono, same⟩ := exactPhase (by omega)
  have supportEq : Finset.range n = N := Finset.eq_of_subset_of_card_le required (by
    simp only [Finset.card_range]
    omega)
  have forbid (i : Fin n) : i.val ∉ P := by
    intro neg
    obtain ⟨x, y, eq, _, yi, fx, fy⟩ := rises i
    have reverse : ∀ j, phase P (inputValues y) j = true → phase P (inputValues x) j = true := by
      intro j hy
      by_cases e : j = i.val
      · subst j
        simp [phase, phaseBit, neg, inputValues_at, yi] at hy
      · simpa [phase, inputValues_same x y i eq j e] using hy
    have hy : phaseRun cs n (phase P (inputValues y)) o = true := by
      rw [← same, orig, fy]
    have hx := monoPhaseRun cs mono n (phase P (inputValues y)) (phase P (inputValues x)) o reverse hy
    rw [← same, orig, fx] at hx
    contradiction
  have newDep : Depends (fun x => phaseRun cs n x o) N := phase_depends dep same
  refine ⟨cs, len, mono, ?_⟩
  intro x
  rw [evalInputValues]
  have noFlip : ∀ j ∈ N, phase P (inputValues x) j = inputValues x j := by
    intro j hj
    rw [← supportEq] at hj
    have jlt : j < n := Finset.mem_range.mp hj
    have no : j ∉ P := forbid ⟨j, jlt⟩
    simp [phase, phaseBit, no]
  exact (newDep _ _ noFlip).symm.trans ((same (inputValues x)).symm.trans (orig x))

lemma monoTight (gs : List Gate) (o : Nat) (F : (Fin 5 → Bool) → Bool)
    (fan : ∀ g ∈ gs, Fan g)
    (budget : supportBudget gs ≤ 4)
    (eval : ∀ x : Fin 5 → Bool, (Circuit.mk gs o).eval (List.ofFn x) = F x)
    (rises : ∀ i : Fin 5, ∃ x y : Fin 5 → Bool, (∀ j : Fin 5, j ≠ i → x j = y j) ∧
      x i = false ∧ y i = true ∧ F x = false ∧ F y = true) :
    ∃ cs : List Gate, cs.length = gs.length ∧ (∀ g ∈ cs, MonoGate g) ∧
      ∀ x : Fin 5 → Bool, (Circuit.mk cs o).eval (List.ofFn x) = F x :=
  monoTightN gs o F fan (by omega) eval rises

def backStep (g : Gate) (t : Nat) (tail : Finset Nat) : Finset Nat :=
  if t ∈ tail then tail.erase t ∪ (effectiveInputs g).toFinset else tail

def backTrace : List Gate → Nat → Nat → Finset Nat × List Nat
  | [], _, o => ({o}, [])
  | g :: gs, t, o =>
    let (tail, losses) := backTrace gs (t + 1) o
    let result := backStep g t tail
    let gain := if isNot g.op then 0 else 1
    (result, (tail.card + gain - result.card) :: losses)

lemma backStep_bound (g : Gate) (t : Nat) (tail : Finset Nat) (fan : Fan g) :
    (backStep g t tail).card ≤ tail.card + (if isNot g.op then 0 else 1) := by
  by_cases reads : t ∈ tail
  · simp only [backStep, reads, ↓reduceIte]
    have union := Finset.card_union_add_card_inter (tail.erase t) (effectiveInputs g).toFinset
    have erase := Finset.card_erase_of_mem reads
    have arity := effectiveArity g fan.2
    have count := List.toFinset_card_le (effectiveInputs g)
    have pos : 0 < tail.card := Finset.card_pos.mpr ⟨t, reads⟩
    omega
  · simp only [backStep, reads, ↓reduceIte]
    omega

lemma backStep_loss (g : Gate) (t : Nat) (tail : Finset Nat) (fan : Fan g)
    (reads : t ∈ tail) :
    let gain := if isNot g.op then 0 else 1
    let args := effectiveInputs g
    let wires := args.toFinset
    tail.card + gain - (backStep g t tail).card =
      (1 + gain - args.length) + (args.length - wires.card) +
        ((tail.erase t) ∩ wires).card := by
  dsimp only
  simp only [backStep, reads, ↓reduceIte]
  have union := Finset.card_union_add_card_inter (tail.erase t) (effectiveInputs g).toFinset
  have erase := Finset.card_erase_of_mem reads
  have arity := effectiveArity g fan.2
  have count := List.toFinset_card_le (effectiveInputs g)
  have pos : 0 < tail.card := Finset.card_pos.mpr ⟨t, reads⟩
  omega

lemma backTrace_budget (gs : List Gate) (o : Nat) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t, (backTrace gs t o).1.card + (backTrace gs t o).2.sum = 1 + supportBudget gs := by
  induction gs with
  | nil =>
    intro t
    simp [backTrace, supportBudget]
  | cons g gs ih =>
    intro t
    have below := ih (fun h hm => fan h (List.mem_cons_of_mem _ hm)) (t + 1)
    have up := backStep_bound g t (backTrace gs (t + 1) o).1 (fan g List.mem_cons_self)
    simp only [backTrace, List.sum_cons, supportBudget_cons]
    omega

lemma backTrace_depends (gs : List Gate) (o : Nat) :
    ∀ t, Depends (fun x => phaseRun gs t x o) (backTrace gs t o).1 := by
  induction gs with
  | nil =>
    intro t x y agree
    exact agree o (by simp [backTrace])
  | cons g gs ih =>
    intro t x y agree
    simp only [phaseRun]
    apply ih (t + 1)
    intro i hi
    let D := (backTrace gs (t + 1) o).1
    change i ∈ D at hi
    change ∀ w ∈ backStep g t D, x w = y w at agree
    by_cases reads : t ∈ D
    · simp only [backStep, reads, ↓reduceIte] at agree
      by_cases e : i = t
      · subst i
        simp only [Function.update_self]
        rw [evalEffective g x, evalEffective g y]
        congr 1
        exact List.map_congr_left (fun a ha => agree a
          (Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))
      · simp only [Function.update_of_ne e]
        exact agree i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hi⟩))
    · have e : i ≠ t := fun eq => reads (eq ▸ hi)
      simp only [Function.update_of_ne e]
      exact agree i (by simpa [backStep, reads] using hi)

lemma backTrace_atMostOne {n : Nat} (gs : List Gate) (o : Nat) (F : (Fin n → Bool) → Bool)
    (fan : ∀ g ∈ gs, Fan g) (budget : supportBudget gs ≤ n)
    (eval : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = F x)
    (essential : ∀ i : Fin n, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧ F x ≠ F y) :
    (backTrace gs n o).2.sum ≤ 1 := by
  let D := (backTrace gs n o).1
  have sub : Finset.range n ⊆ D := by
    intro i hi
    let j : Fin n := ⟨i, Finset.mem_range.mp hi⟩
    by_contra absent
    obtain ⟨x, y, same, diff⟩ := essential j
    have agreement : ∀ k ∈ D, inputValues x k = inputValues y k := by
      intro k hk
      exact inputValues_same x y j same k (fun e => by
        have ei : k = i := e
        exact absent (ei ▸ hk))
    have eq := backTrace_depends gs o n (inputValues x) (inputValues y) agreement
    change phaseRun gs n (inputValues x) o = phaseRun gs n (inputValues y) o at eq
    exact diff ((eval x).symm.trans (by rw [evalInputValues, eq, ← evalInputValues, eval]))
  have card := Finset.card_le_card sub
  simp only [Finset.card_range] at card
  have sum := backTrace_budget gs o fan n
  change n ≤ (backTrace gs n o).1.card at card
  omega

abbrev WireFormula := BinaryTree (Nat ⊕ GateOp)

lemma effectiveInputs_atMostTwo (g : Gate) (fan : Fan g) : (effectiveInputs g).length ≤ 2 := by
  have bound := effectiveArity g fan.2
  split at bound <;> omega

def formulaVar (i : Nat) : WireFormula := .node (.inl i) .nil .nil

def formulaValue (x : Nat → Bool) : WireFormula → Option Bool
  | .nil => none
  | .node (.inl i) _ _ => some (x i)
  | .node (.inr op) l r => some (op.eval ((formulaValue x l).toList ++ (formulaValue x r).toList))

def formulaWires : WireFormula → List Nat
  | .nil => []
  | .node (.inl i) _ _ => [i]
  | .node (.inr _) l r => formulaWires l ++ formulaWires r

lemma formulaValue_agree (f : WireFormula) (x y : Nat → Bool)
    (agree : ∀ i ∈ formulaWires f, x i = y i) :
    formulaValue x f = formulaValue y f := by
  induction f with
  | nil => rfl
  | node label l r ihL ihR =>
    cases label with
    | inl v => exact congrArg some (agree v (by simp [formulaWires]))
    | inr op =>
      simp only [formulaValue]
      rw [ihL (fun i hi => agree i (List.mem_append_left _ hi)),
        ihR (fun i hi => agree i (List.mem_append_right _ hi))]

lemma formulaValue_splice (l r : WireFormula) (x y : Nat → Bool)
    (apart : Disjoint (formulaWires l).toFinset (formulaWires r).toFinset) :
    let merged := fun i => if i ∈ (formulaWires l).toFinset then x i else y i
    formulaValue merged l = formulaValue x l ∧ formulaValue merged r = formulaValue y r := by
  dsimp only
  constructor
  · apply formulaValue_agree
    intro i hi
    simp [hi]
  · apply formulaValue_agree
    intro i hi
    have notLeft : i ∉ formulaWires l := fun left =>
      Finset.disjoint_left.mp apart (List.mem_toFinset.mpr left) (List.mem_toFinset.mpr hi)
    simp [notLeft]

def PositiveFormula : WireFormula → Prop
  | .nil => True
  | .node (.inl _) _ _ => True
  | .node (.inr op) l r => (op = .and ∨ op = .or) ∧ PositiveFormula l ∧ PositiveFormula r

def formulaBool (fallback : Bool) (x : Nat → Bool) (f : WireFormula) : Bool :=
  (formulaValue x f).getD fallback

lemma formulaBool_and (fallback : Bool) (x : Nat → Bool) (l r : WireFormula) :
    formulaBool fallback x (.node (.inr .and) l r) =
      (formulaBool true x l && formulaBool true x r) := by
  unfold formulaBool
  simp only [formulaValue]
  cases formulaValue x l <;> cases formulaValue x r <;> simp [GateOp.eval]

lemma formulaBool_or (fallback : Bool) (x : Nat → Bool) (l r : WireFormula) :
    formulaBool fallback x (.node (.inr .or) l r) =
      (formulaBool false x l || formulaBool false x r) := by
  unfold formulaBool
  simp only [formulaValue]
  cases formulaValue x l <;> cases formulaValue x r <;> simp [GateOp.eval]

lemma formulaBool_mono (f : WireFormula) (positive : PositiveFormula f) (x y : Nat → Bool)
    (order : ∀ i ∈ formulaWires f, x i = true → y i = true) :
    ∀ fallback, formulaBool fallback x f = true → formulaBool fallback y f = true := by
  induction f with
  | nil => intro _ h; exact h
  | node label l r ihL ihR =>
    cases label with
    | inl v =>
      intro _ h
      exact order v (by simp [formulaWires]) h
    | inr op =>
      have lp := ihL positive.2.1 (fun i hi => order i (List.mem_append_left _ hi))
      have rp := ihR positive.2.2 (fun i hi => order i (List.mem_append_right _ hi))
      rcases positive.1 with rfl | rfl
      · intro fallback hx
        rw [formulaBool_and] at hx ⊢
        simp only [Bool.and_eq_true] at hx ⊢
        exact ⟨lp true hx.1, rp true hx.2⟩
      · intro fallback hx
        rw [formulaBool_or] at hx ⊢
        simp only [Bool.or_eq_true] at hx ⊢
        exact hx.imp (lp false) (rp false)

def formulaGate (g : Gate) : WireFormula :=
  match effectiveInputs g with
  | [] => .node (.inr g.op) .nil .nil
  | [i] => .node (.inr g.op) (formulaVar i) .nil
  | i :: j :: _ => .node (.inr g.op) (formulaVar i) (formulaVar j)

lemma formulaGate_value (g : Gate) (x : Nat → Bool) (fan : Fan g) :
    formulaValue x (formulaGate g) = some (g.op.eval (g.inputs.map x)) := by
  rw [evalEffective g x]
  have bound := effectiveInputs_atMostTwo g fan
  unfold formulaGate
  generalize he : effectiveInputs g = l at *
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at bound

lemma formulaGate_wires (g : Gate) (fan : Fan g) :
    formulaWires (formulaGate g) = effectiveInputs g := by
  have bound := effectiveInputs_atMostTwo g fan
  unfold formulaGate
  generalize he : effectiveInputs g = l at *
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at bound

def formulaReplace (i : Nat) (r : WireFormula) : WireFormula → WireFormula
  | .nil => .nil
  | .node (.inl j) a b => if j = i then r else .node (.inl j) a b
  | .node (.inr op) a b => .node (.inr op) (formulaReplace i r a) (formulaReplace i r b)

lemma formulaValue_replace (i : Nat) (r w : WireFormula) (x : Nat → Bool) (v : Bool)
    (definition : formulaValue x r = some v) :
    formulaValue x (formulaReplace i r w) = formulaValue (Function.update x i v) w := by
  induction w with
  | nil => rfl
  | node label a b ihA ihB =>
    cases label with
    | inl j =>
      by_cases eq : j = i
      · subst j
        simp [formulaReplace, formulaValue, definition]
      · simp [formulaReplace, formulaValue, eq]
    | inr op => simp [formulaReplace, formulaValue, ihA, ihB]

lemma formulaWires_replace (i : Nat) (r w : WireFormula) :
    formulaWires (formulaReplace i r w) =
      (formulaWires w).flatMap (fun j => if j = i then formulaWires r else [j]) := by
  induction w with
  | nil => rfl
  | node label a b ihA ihB =>
    cases label with
    | inl j => by_cases eq : j = i <;> simp [formulaReplace, formulaWires, eq]
    | inr op => simp [formulaReplace, formulaWires, List.flatMap_append, ihA, ihB]

def backwardFormula : List Gate → Nat → Nat → WireFormula
  | [], _, o => formulaVar o
  | g :: gs, t, o => formulaReplace t (formulaGate g) (backwardFormula gs (t + 1) o)

lemma backwardFormula_value (gs : List Gate) (o : Nat) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t x, formulaValue x (backwardFormula gs t o) = some (phaseRun gs t x o) := by
  induction gs with
  | nil => intro t x; rfl
  | cons g gs ih =>
    intro t x
    simp only [backwardFormula, phaseRun]
    rw [formulaValue_replace t _ _ x _ (formulaGate_value g x (fan g List.mem_cons_self))]
    exact ih (fun h hm => fan h (List.mem_cons_of_mem _ hm)) _ _

lemma replacedWires_set (s r : List Nat) (i : Nat) :
    (s.flatMap (fun j => if j = i then r else [j])).toFinset =
      if i ∈ s.toFinset then s.toFinset.erase i ∪ r.toFinset else s.toFinset := by
  ext j
  simp only [List.mem_toFinset, List.mem_flatMap]
  by_cases reads : i ∈ s
  · simp only [reads, ↓reduceIte, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
    constructor
    · rintro ⟨k, hk, hj⟩
      by_cases e : k = i
      · exact Or.inr (by simpa [e] using hj)
      · have same : j = k := by simpa [e] using hj
        exact Or.inl ⟨same ▸ e, same ▸ hk⟩
    · rintro (⟨ne, hj⟩ | hj)
      · exact ⟨j, hj, by simp [ne]⟩
      · exact ⟨i, reads, by simp [hj]⟩
  · simp only [reads, ↓reduceIte, List.mem_toFinset]
    constructor
    · rintro ⟨k, hk, hj⟩
      have ne : k ≠ i := fun e => reads (e ▸ hk)
      have same : j = k := by simpa [ne] using hj
      exact same ▸ hk
    · intro hj
      have ne : j ≠ i := fun e => reads (e ▸ hj)
      exact ⟨j, hj, by simp [ne]⟩

lemma backwardFormula_support (gs : List Gate) (o : Nat) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t, (formulaWires (backwardFormula gs t o)).toFinset = (backTrace gs t o).1 := by
  induction gs with
  | nil => intro t; simp [backwardFormula, formulaWires, formulaVar, backTrace]
  | cons g gs ih =>
    intro t
    simp only [backwardFormula, formulaWires_replace, replacedWires_set]
    rw [formulaGate_wires g (fan g List.mem_cons_self)]
    rw [ih (fun h hm => fan h (List.mem_cons_of_mem _ hm))]
    rfl

lemma replacedWires_absent (s r : List Nat) (i : Nat) (absent : i ∉ s) :
    s.flatMap (fun j => if j = i then r else [j]) = s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have ne : j ≠ i := fun e => absent (by simp [e])
    have rest : i ∉ s := fun h => absent (List.mem_cons_of_mem _ h)
    simp [ne, ih rest]

lemma replacedWires_length (s r : List Nat) (i : Nat) (unique : s.Nodup) (present : i ∈ s) :
    (s.flatMap (fun j => if j = i then r else [j])).length = s.length - 1 + r.length := by
  induction s with
  | nil => simp at present
  | cons j s ih =>
    obtain ⟨absent, tailUnique⟩ := List.nodup_cons.mp unique
    by_cases eq : j = i
    · subst j
      simp [replacedWires_absent s r i absent, Nat.add_comm]
    · have tailPresent : i ∈ s := by simpa [Ne.symm eq] using present
      have positive := List.length_pos_of_mem tailPresent
      simp only [List.flatMap_cons, eq, ↓reduceIte, List.singleton_append, List.length_cons,
        ih tailUnique tailPresent]
      omega

lemma nodup_of_wires_card (s : List Nat) (h : s.toFinset.card = s.length) : s.Nodup := by
  have length_eq : s.dedup.length = s.length := by simpa only [List.card_toFinset] using h
  rw [← (List.dedup_sublist s).eq_of_length length_eq]
  exact List.nodup_dedup s

lemma replacedWires_nodup (s r : List Nat) (i : Nat) (sUnique : s.Nodup) (rUnique : r.Nodup)
    (separate : Disjoint (s.toFinset.erase i) r.toFinset) :
    (s.flatMap (fun j => if j = i then r else [j])).Nodup := by
  by_cases reads : i ∈ s
  · have member := List.mem_toFinset.mpr reads
    apply nodup_of_wires_card
    rw [replacedWires_length s r i sUnique reads, replacedWires_set, ite_eq_left member,
      Finset.card_union_of_disjoint separate, Finset.card_erase_of_mem member,
      List.toFinset_card_of_nodup sUnique, List.toFinset_card_of_nodup rUnique]
  · rw [replacedWires_absent _ _ _ reads]
    exact sUnique

lemma renameFormula_value (r : WireFormula) (x : Nat → Bool) (shared fresh : Nat)
    (equal : x fresh = x shared) :
    formulaValue x (formulaReplace shared (formulaVar fresh) r) = formulaValue x r := by
  rw [formulaValue_replace shared _ _ x (x fresh) (by rfl), equal]
  congr 1
  funext j
  by_cases e : j = shared <;> simp [e]

lemma splitFormula_value (tail replacement : WireFormula) (replace shared fresh : Nat)
    (x : Nat → Bool) (equal : x fresh = x shared) (v : Bool)
    (definition : formulaValue x replacement = some v) :
    formulaValue x
        (formulaReplace replace (formulaReplace shared (formulaVar fresh) replacement) tail) =
      formulaValue x (formulaReplace replace replacement tail) := by
  have renamed := (renameFormula_value replacement x shared fresh equal).trans definition
  rw [formulaValue_replace replace _ _ x v renamed, formulaValue_replace replace _ _ x v definition]

lemma splitFormula_nodup (tail replacement : WireFormula) (replace shared fresh : Nat)
    (tailUnique : (formulaWires tail).Nodup)
    (replacementUnique : (formulaWires replacement).Nodup)
    (occurs : shared ∈ formulaWires replacement)
    (freshTail : fresh ∉ formulaWires tail)
    (freshReplacement : fresh ∉ formulaWires replacement)
    (onlyShared : ∀ i ∈ (formulaWires tail).toFinset.erase replace,
      i ∈ (formulaWires replacement).toFinset → i = shared) :
    (formulaWires
      (formulaReplace replace (formulaReplace shared (formulaVar fresh) replacement) tail)).Nodup := by
  let s := formulaWires tail
  let r := formulaWires replacement
  let renamed := formulaReplace shared (formulaVar fresh) replacement
  have rUnique : (formulaWires renamed).Nodup := by
    have separate : Disjoint (r.toFinset.erase shared) ([fresh] : List Nat).toFinset := by
      apply Finset.disjoint_left.mpr
      intro j hj hFresh
      have eq : j = fresh := by simpa using hFresh
      subst j
      exact freshReplacement (List.mem_toFinset.mp (Finset.mem_erase.mp hj).2)
    change (formulaWires (formulaReplace shared (formulaVar fresh) replacement)).Nodup
    rw [formulaWires_replace]
    exact replacedWires_nodup r [fresh] shared replacementUnique (by simp) separate
  have rSet : (formulaWires renamed).toFinset = r.toFinset.erase shared ∪ {fresh} := by
    change (formulaWires (formulaReplace shared (formulaVar fresh) replacement)).toFinset = _
    rw [formulaWires_replace, replacedWires_set, ite_eq_left (List.mem_toFinset.mpr occurs)]
    simp [formulaWires, formulaVar, r]
  rw [formulaWires_replace]
  apply replacedWires_nodup s (formulaWires renamed) replace tailUnique rUnique
  rw [rSet]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rcases Finset.mem_union.mp hj with old | new
  · obtain ⟨ne, member⟩ := Finset.mem_erase.mp old
    exact ne (onlyShared i hi member)
  · have eq : i = fresh := Finset.mem_singleton.mp new
    subst i
    exact freshTail (List.mem_toFinset.mp (Finset.mem_erase.mp hi).2)

lemma backwardFormula_nodup (gs : List Gate) (o : Nat) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t, (backTrace gs t o).2.sum = 0 → (formulaWires (backwardFormula gs t o)).Nodup := by
  induction gs with
  | nil => intro t zero; simp [backwardFormula, formulaWires, formulaVar]
  | cons g gs ih =>
    intro t zero
    have hg := fan g List.mem_cons_self
    have rest : ∀ g ∈ gs, Fan g := fun h hm => fan h (List.mem_cons_of_mem _ hm)
    let D := (backTrace gs (t + 1) o).1
    let s := formulaWires (backwardFormula gs (t + 1) o)
    let gain := if isNot g.op then 0 else 1
    change (D.card + gain - (backStep g t D).card) + (backTrace gs (t + 1) o).2.sum = 0 at zero
    have tailZero : (backTrace gs (t + 1) o).2.sum = 0 := by omega
    have noLoss : D.card + gain ≤ (backStep g t D).card := by omega
    have sSet : s.toFinset = D := backwardFormula_support gs o rest (t + 1)
    have sUnique : s.Nodup := ih rest (t + 1) tailZero
    rw [backwardFormula, formulaWires_replace, formulaGate_wires g hg]
    change (s.flatMap fun j => if j = t then effectiveInputs g else [j]).Nodup
    by_cases present : t ∈ s
    · have read : t ∈ D := sSet ▸ (List.mem_toFinset.mpr present)
      apply nodup_of_wires_card
      rw [replacedWires_length s _ t sUnique present, replacedWires_set, sSet]
      change (backStep g t D).card = s.length - 1 + (effectiveInputs g).length
      have bound := backStep_bound g t D hg
      have loss := backStep_loss g t D hg read
      have arity := effectiveArity g hg.2
      have length := List.toFinset_card_of_nodup sUnique
      rw [sSet] at length
      change (effectiveInputs g).length ≤ 1 + gain at arity
      change (backStep g t D).card ≤ D.card + gain at bound
      dsimp only at loss
      change D.card + gain - (backStep g t D).card = _ at loss
      have pos : 0 < D.card := Finset.card_pos.mpr ⟨t, read⟩
      omega
    · rw [replacedWires_absent s _ t present]
      exact sUnique

lemma backwardFormula_split_at_overlap (g : Gate) (gs : List Gate) (t o shared fresh : Nat)
    (fan : ∀ h ∈ g :: gs, Fan h)
    (reads : t ∈ (backTrace gs (t + 1) o).1)
    (sharedWire : shared ∈ ((backTrace gs (t + 1) o).1.erase t) ∩ (effectiveInputs g).toFinset)
    (budget : (backTrace (g :: gs) t o).2.sum ≤ 1)
    (freshTail : fresh ∉ (backTrace gs (t + 1) o).1)
    (freshGate : fresh ∉ effectiveInputs g) :
    let tail := backwardFormula gs (t + 1) o
    let formula := formulaReplace t (formulaReplace shared (formulaVar fresh) (formulaGate g)) tail
    (formulaWires formula).Nodup ∧
      ∀ x : Nat → Bool, x fresh = x shared →
        formulaValue x formula = some (phaseRun (g :: gs) t x o) := by
  let D := (backTrace gs (t + 1) o).1
  let W := (effectiveInputs g).toFinset
  let overlap := (D.erase t) ∩ W
  let gain := if isNot g.op then 0 else 1
  let tail := backwardFormula gs (t + 1) o
  have hg := fan g List.mem_cons_self
  have rest : ∀ h ∈ gs, Fan h := fun h hm => fan h (List.mem_cons_of_mem _ hm)
  have loss := backStep_loss g t D hg reads
  change D.card + gain - (backStep g t D).card =
    (1 + gain - (effectiveInputs g).length) + ((effectiveInputs g).length - W.card) + overlap.card at loss
  change (D.card + gain - (backStep g t D).card) + (backTrace gs (t + 1) o).2.sum ≤ 1 at budget
  have nonempty : 0 < overlap.card := Finset.card_pos.mpr ⟨shared, sharedWire⟩
  have tailZero : (backTrace gs (t + 1) o).2.sum = 0 := by omega
  have exactWireCount : W.card = (effectiveInputs g).length := by
    have le := List.toFinset_card_le (effectiveInputs g)
    change W.card ≤ (effectiveInputs g).length at le
    omega
  have overlapEq : ({shared} : Finset Nat) = overlap := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr sharedWire
    · simp only [Finset.card_singleton]
      omega
  have tailWires : (formulaWires tail).toFinset = D := backwardFormula_support gs o rest (t + 1)
  have localWires : formulaWires (formulaGate g) = effectiveInputs g := formulaGate_wires g hg
  dsimp only
  constructor
  · apply splitFormula_nodup
    · exact backwardFormula_nodup gs o rest (t + 1) tailZero
    · rw [localWires]
      exact nodup_of_wires_card _ exactWireCount
    · rw [localWires]
      exact List.mem_toFinset.mp (Finset.mem_inter.mp sharedWire).2
    · intro here
      change fresh ∉ D at freshTail
      exact freshTail (tailWires ▸ List.mem_toFinset.mpr here)
    · simpa only [localWires] using freshGate
    · change ∀ i ∈ (formulaWires tail).toFinset.erase t,
        i ∈ (formulaWires (formulaGate g)).toFinset → i = shared
      rw [tailWires, localWires]
      intro i hi hj
      have inOverlap : i ∈ overlap := Finset.mem_inter.mpr ⟨hi, hj⟩
      rw [← overlapEq] at inOverlap
      exact Finset.mem_singleton.mp inOverlap
  · intro x equal
    rw [splitFormula_value _ _ _ _ _ x equal _ (formulaGate_value g x hg)]
    exact backwardFormula_value (g :: gs) o fan t x

def fixMonoWire (k : Nat) (value : Bool) (g : Gate) : Gate :=
  let keep := g.inputs.filter (· != k)
  match g.op with
  | .and => if k ∈ g.inputs ∧ value = false then ⟨.or, []⟩ else ⟨.and, keep⟩
  | .or => if k ∈ g.inputs ∧ value = true then ⟨.and, []⟩ else ⟨.or, keep⟩
  | _ => g

lemma fixMonoWire_allowed (k : Nat) (value : Bool) (g : Gate) (allowed : MonoGate g) :
    MonoGate (fixMonoWire k value g) := by
  obtain ⟨op, bound⟩ := allowed
  have keep : (g.inputs.filter (· != k)).length ≤ 2 := (List.length_filter_le _ _).trans bound
  rcases op with ha | ho
  · simp only [fixMonoWire, ha]
    split <;> simp [MonoGate, keep]
  · simp only [fixMonoWire, ho]
    split <;> simp [MonoGate, keep]

lemma fixMonoWire_eval (k : Nat) (value : Bool) (g : Gate) (allowed : MonoGate g)
    (x : Nat → Bool) : (fixMonoWire k value g).op.eval ((fixMonoWire k value g).inputs.map x) =
      g.op.eval (g.inputs.map (Function.update x k value)) := by
  obtain ⟨op, bound⟩ := allowed
  rcases g with ⟨gate, args⟩
  change args.length ≤ 2 at bound
  change gate = .and ∨ gate = .or at op
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · rcases op with rfl | rfl <;> simp [fixMonoWire, GateOp.eval]
  · rcases op with rfl | rfl <;> cases value <;> by_cases ha : a = k <;>
      simp [fixMonoWire, GateOp.eval, ha] <;> aesop
  · rcases op with rfl | rfl <;> cases value <;> by_cases ha : a = k <;> by_cases hb : b = k <;>
      simp [fixMonoWire, GateOp.eval, ha, hb] <;> aesop
  · simp at bound

lemma fixMonoWire_run (k : Nat) (value : Bool) (gs : List Gate) (o : Nat) (output : o ≠ k)
    (allowed : ∀ g ∈ gs, MonoGate g) :
    ∀ t x, k < t ∨ t + gs.length ≤ k →
      phaseRun (gs.map (fixMonoWire k value)) t x o =
        phaseRun gs t (Function.update x k value) o := by
  induction gs with
  | nil =>
    intro t x _
    simp [phaseRun, output]
  | cons g gs ih =>
    intro t x outside
    have apart : k ≠ t := by
      simp only [List.length_cons] at outside
      omega
    have next : k < t + 1 ∨ t + 1 + gs.length ≤ k := by
      simp only [List.length_cons] at outside
      omega
    simp only [List.map_cons, phaseRun]
    rw [ih (fun h hm => allowed h (List.mem_cons_of_mem _ hm)) _ _ next,
      fixMonoWire_eval k value g (allowed g List.mem_cons_self)]
    apply congrArg (fun state => phaseRun gs (t + 1) state o)
    funext i
    by_cases atK : i = k
    · subst i
      simp [apart]
    · by_cases atT : i = t
      · subst i
        simp [atK]
      · simp [atK, atT]

def fixInitialWire (k : Nat) (value : Bool) : Nat → List Gate → List Gate
  | _, [] => []
  | t, g :: gs => fixMonoWire k value g :: if k = t then gs else fixInitialWire k value (t + 1) gs

lemma fixInitialWire_length (k : Nat) (value : Bool) (gs : List Gate) :
    ∀ t, (fixInitialWire k value t gs).length = gs.length := by
  induction gs with
  | nil => intro t; rfl
  | cons g gs ih =>
    intro t
    by_cases eq : k = t <;> simp [fixInitialWire, eq, ih]

lemma fixInitialWire_allowed (k : Nat) (value : Bool) (gs : List Gate)
    (allowed : ∀ g ∈ gs, MonoGate g) : ∀ t g, g ∈ fixInitialWire k value t gs → MonoGate g := by
  induction gs with
  | nil => simp [fixInitialWire]
  | cons g gs ih =>
    intro t h member
    simp only [fixInitialWire, List.mem_cons] at member
    rcases member with rfl | rest
    · exact fixMonoWire_allowed k value g (allowed g List.mem_cons_self)
    · have tail : ∀ a ∈ gs, MonoGate a := fun a ha => allowed a (List.mem_cons_of_mem _ ha)
      by_cases eq : k = t
      · exact tail h (by simpa only [eq, ↓reduceIte] using rest)
      · exact ih tail (t + 1) h (by simpa only [eq, ↓reduceIte] using rest)

lemma fixInitialWire_run (k : Nat) (value : Bool) (gs : List Gate) (o : Nat)
    (allowed : ∀ g ∈ gs, MonoGate g) :
    ∀ t x, o ≠ k ∨ (t ≤ k ∧ k < t + gs.length) →
      phaseRun (fixInitialWire k value t gs) t x o =
        phaseRun gs t (Function.update x k value) o := by
  induction gs with
  | nil =>
    intro t x output
    have ne : o ≠ k := by
      rcases output with h | h
      · exact h
      · simp at h
        omega
    simp [fixInitialWire, phaseRun, ne]
  | cons g gs ih =>
    intro t x output
    simp only [fixInitialWire, phaseRun, fixMonoWire_eval k value g (allowed g List.mem_cons_self)]
    by_cases eq : k = t
    · subst k
      simp only [↓reduceIte]
      apply congrArg (fun state => phaseRun gs (t + 1) state o)
      funext i
      by_cases here : i = t <;> simp [here]
    · simp only [eq, ↓reduceIte]
      have next : o ≠ k ∨ t + 1 ≤ k ∧ k < t + 1 + gs.length := by
        rcases output with h | ⟨lo, hi⟩
        · exact Or.inl h
        · simp only [List.length_cons] at hi
          exact Or.inr ⟨by omega, by omega⟩
      rw [ih (fun g hg => allowed g (List.mem_cons_of_mem _ hg)) _ _ next]
      apply congrArg (fun state => phaseRun gs (t + 1) state o)
      funext i
      by_cases atK : i = k
      · subst i
        simp [eq]
      · by_cases atT : i = t
        · subst i
          simp [atK]
        · simp [atK, atT]

def Rises (f : Bool → Bool) : Prop := f false = true → f true = true

lemma rises_replace_neg_and {A B : Bool → Bool} (hb : Rises B)
    (h : Rises (fun z => A z && B (!z))) :
    ∀ z, (A z && B (!z)) = (A z && B false) := by
  intro z
  cases z with
  | true => rfl
  | false =>
    cases ha0 : A false <;> cases ha1 : A true <;>
      cases hb0 : B false <;> cases hb1 : B true <;> simp_all [Rises]

lemma rises_replace_neg_or {A B : Bool → Bool} (hb : Rises B)
    (h : Rises (fun z => A z || B (!z))) :
    ∀ z, (A z || B (!z)) = (A z || B true) := by
  intro z
  cases z with
  | false => rfl
  | true =>
    cases ha0 : A false <;> cases ha1 : A true <;>
      cases hb0 : B false <;> cases hb1 : B true <;> simp_all [Rises]

lemma rises_of_observed {F C : Bool → Bool} (h : Rises (C ∘ F))
    (low : C false = false) (high : C true = true) : Rises F := by
  have eq : C = id := by
    funext x
    cases x
    · exact low
    · exact high
  simpa [eq, Rises] using h

lemma observed_and_drop {α β γ : Type} (A : Bool → α → Bool) (B : Bool → β → Bool)
    (C : Bool → γ → Bool) (observe : ∃ c, C false c = false ∧ C true c = true)
    (hb : ∀ b, Rises (fun z => B z b))
    (h : ∀ a b c, Rises (fun z => C (A z a && B (!z) b) c)) :
    ∀ z a b c, C (A z a && B (!z) b) c = C (A z a && B false b) c := by
  intro z a b c
  obtain ⟨w, low, high⟩ := observe
  have hr := rises_of_observed (C := fun v => C v w) (h a b w) low high
  rw [rises_replace_neg_and (hb b) hr z]

lemma observed_or_drop {α β γ : Type} (A : Bool → α → Bool) (B : Bool → β → Bool)
    (C : Bool → γ → Bool) (observe : ∃ c, C false c = false ∧ C true c = true)
    (hb : ∀ b, Rises (fun z => B z b))
    (h : ∀ a b c, Rises (fun z => C (A z a || B (!z) b) c)) :
    ∀ z a b c, C (A z a || B (!z) b) c = C (A z a || B true b) c := by
  intro z a b c
  obtain ⟨w, low, high⟩ := observe
  have hr := rises_of_observed (C := fun v => C v w) (h a b w) low high
  rw [rises_replace_neg_or (hb b) hr z]

lemma context_constant {γ : Type} (C : Bool → γ → Bool)
    (mono : ∀ c, Rises (fun z => C z c))
    (hidden : ¬ ∃ c, C false c = false ∧ C true c = true) :
    ∀ x y c, C x c = C y c := by
  intro x y c
  have eq : C false c = C true c := by
    have hc := mono c
    cases h0 : C false c <;> cases h1 : C true c <;> simp_all [Rises]
  cases x <;> cases y <;> simp_all

lemma context_and_drop {α β γ : Type} (A : Bool → α → Bool) (B : Bool → β → Bool)
    (C : Bool → γ → Bool) (mono : ∀ c, Rises (fun z => C z c))
    (hb : ∀ b, Rises (fun z => B z b))
    (h : ∀ a b c, Rises (fun z => C (A z a && B (!z) b) c)) :
    ∀ z a b c, C (A z a && B (!z) b) c = C (A z a && B false b) c := by
  by_cases observe : ∃ c, C false c = false ∧ C true c = true
  · exact observed_and_drop A B C observe hb h
  · intro z a b c
    exact context_constant C mono observe _ _ c

lemma context_or_drop {α β γ : Type} (A : Bool → α → Bool) (B : Bool → β → Bool)
    (C : Bool → γ → Bool) (mono : ∀ c, Rises (fun z => C z c))
    (hb : ∀ b, Rises (fun z => B z b))
    (h : ∀ a b c, Rises (fun z => C (A z a || B (!z) b) c)) :
    ∀ z a b c, C (A z a || B (!z) b) c = C (A z a || B true b) c := by
  by_cases observe : ∃ c, C false c = false ∧ C true c = true
  · exact observed_or_drop A B C observe hb h
  · intro z a b c
    exact context_constant C mono observe _ _ c

def slackPhase (s v : Bool) : Bool := if s then !v else v

lemma slackPhase_twice (s v : Bool) : slackPhase s (slackPhase s v) = v := by
  cases s <;> cases v <;> rfl

lemma shared_context_rises {α β : Type} [Preorder α] [OrderBot α]
    (source : α → Bool) (context : Bool → β → Bool)
    (varies : ∃ a, source a ≠ source ⊥)
    (whole : ∀ b, Monotone fun a => context (source a) b) :
    ∀ b, Rises (fun z => context (slackPhase (source ⊥) z) b) := by
  intro b
  obtain ⟨a, diff⟩ := varies
  have ordered := whole b (bot_le : ⊥ ≤ a)
  cases bottom : source ⊥ <;> cases other : source a <;>
    cases low : context false b <;> cases high : context true b <;> simp_all [slackPhase, Rises]
  all_goals exact (by decide : ¬ (true ≤ false)) ordered

lemma shared_source_rises {α β : Type} [Preorder α]
    (source : α → Bool) (context : Bool → β → Bool) (s : Bool)
    (observe : ∃ b, context (slackPhase s false) b = false ∧
      context (slackPhase s true) b = true)
    (whole : ∀ b, Monotone fun a => context (source a) b) :
    Monotone fun a => slackPhase s (source a) := by
  obtain ⟨b, low, high⟩ := observe
  have onSource (v : Bool) : context v b = slackPhase s v := by
    cases hs : s <;> cases v <;> simp_all [slackPhase]
  intro a a' le
  simpa only [onSource] using whole b le

open PEqualNP.CircuitLowerBounds

def gateCofactor (disjoin fixed : Bool) (wire : Nat) : Gate :=
  if fixed = disjoin then ⟨if fixed then .and else .or, []⟩
  else ⟨if disjoin then .or else .and, [wire]⟩

lemma gateCofactor_allowed (disjoin fixed : Bool) (wire : Nat) :
    ((gateCofactor disjoin fixed wire).op = .and ∨
      (gateCofactor disjoin fixed wire).op = .or) ∧
      (gateCofactor disjoin fixed wire).inputs.length ≤ 2 := by
  cases disjoin <;> cases fixed <;> simp [gateCofactor]

lemma gateCofactor_eval (disjoin fixed : Bool) (wire : Nat) (values : Nat → Bool) :
    (gateCofactor disjoin fixed wire).op.eval
        ((gateCofactor disjoin fixed wire).inputs.map values) =
      if disjoin then fixed || values wire else fixed && values wire := by
  cases disjoin <;> cases fixed <;> simp [gateCofactor, GateOp.eval]

def boolJoin (disjoin a b : Bool) : Bool := if disjoin then a || b else a && b

def formulaJoin (disjoin : Bool) (l r : WireFormula) : WireFormula :=
  .node (.inr (if disjoin then .or else .and)) l r

lemma formulaBool_join (disjoin fallback : Bool) (x : Nat → Bool) (l r : WireFormula) :
    formulaBool fallback x (formulaJoin disjoin l r) =
      boolJoin disjoin (formulaBool (!disjoin) x l) (formulaBool (!disjoin) x r) := by
  cases disjoin
  · exact formulaBool_and fallback x l r
  · exact formulaBool_or fallback x l r

lemma formulaBool_update_absent (f : WireFormula) (x : Nat → Bool) (wire : Nat)
    (value fallback : Bool) (absent : wire ∉ formulaWires f) :
    formulaBool fallback (Function.update x wire value) f = formulaBool fallback x f := by
  unfold formulaBool
  rw [formulaValue_agree f (Function.update x wire value) x]
  intro i hi
  have ne : i ≠ wire := fun e => absent (e ▸ hi)
  simp [ne]

lemma formulaBool_wire_rises (f : WireFormula) (positive : PositiveFormula f)
    (x : Nat → Bool) (wire : Nat) (fallback : Bool) :
    Rises (fun z => formulaBool fallback (Function.update x wire z) f) := by
  apply formulaBool_mono f positive
  intro i hi
  by_cases eq : i = wire
  · subst i
    simp
  · simp [eq]

def setFormulaPins (x : Nat → Bool) (p q : Nat) (a b : Bool) : Nat → Bool :=
  Function.update (Function.update x p a) q b

lemma formulaBool_join_pins (disjoin fallback : Bool) (l r : WireFormula)
    (p q : Nat) (pAbsent : p ∉ formulaWires r) (qAbsent : q ∉ formulaWires l)
    (x : Nat → Bool) (a b : Bool) :
    formulaBool fallback (setFormulaPins x p q a b) (formulaJoin disjoin l r) =
      boolJoin disjoin (formulaBool (!disjoin) (Function.update x p a) l)
        (formulaBool (!disjoin) (Function.update x q b) r) := by
  rw [formulaBool_join, setFormulaPins, formulaBool_update_absent _ _ _ _ _ qAbsent]
  congr 1
  unfold formulaBool
  rw [formulaValue_agree]
  intro i hi
  have ip : i ≠ p := fun eq => pAbsent (eq ▸ hi)
  by_cases iq : i = q <;> simp [ip, iq]

lemma formulaBool_drop_root (disjoin fallback : Bool) (l r : WireFormula)
    (p q : Nat) (pAbsent : p ∉ formulaWires r) (qAbsent : q ∉ formulaWires l)
    (positive : PositiveFormula r)
    (whole : ∀ x, Rises (fun z =>
      formulaBool fallback (setFormulaPins x p q z (!z)) (formulaJoin disjoin l r))) :
    ∀ x z, formulaBool fallback (setFormulaPins x p q z (!z)) (formulaJoin disjoin l r) =
      formulaBool fallback (setFormulaPins x p q z disjoin) (formulaJoin disjoin l r) := by
  intro x z
  let A := fun a => formulaBool (!disjoin) (Function.update x p a) l
  let B := fun b => formulaBool (!disjoin) (Function.update x q b) r
  have grow : Rises B := formulaBool_wire_rises r positive x q (!disjoin)
  have coupled : Rises (fun v => boolJoin disjoin (A v) (B (!v))) := by
    have h := whole x
    unfold Rises at h ⊢
    simp only [formulaBool_join_pins disjoin fallback l r p q pAbsent qAbsent] at h
    exact h
  rw [formulaBool_join_pins disjoin fallback l r p q pAbsent qAbsent,
    formulaBool_join_pins disjoin fallback l r p q pAbsent qAbsent]
  change boolJoin disjoin (A z) (B (!z)) = boolJoin disjoin (A z) (B disjoin)
  cases disjoin
  · exact rises_replace_neg_and grow coupled z
  · exact rises_replace_neg_or grow coupled z

def FormulaCoupled (f : WireFormula) (p q : Nat) (fallback : Bool) : Prop :=
  ∀ x, Rises (fun z => formulaBool fallback (setFormulaPins x p q z (!z)) f)

def FormulaDrops (f : WireFormula) (p q : Nat) (fallback : Bool) : Prop :=
  ∃ value, ∀ x z, formulaBool fallback (setFormulaPins x p q z (!z)) f =
    formulaBool fallback (setFormulaPins x p q z value) f

lemma formulaBool_join_comm (disjoin fallback : Bool) (x : Nat → Bool) (l r : WireFormula) :
    formulaBool fallback x (formulaJoin disjoin l r) =
      formulaBool fallback x (formulaJoin disjoin r l) := by
  simp only [formulaBool_join]
  cases disjoin <;> simp [boolJoin, Bool.and_comm, Bool.or_comm]

lemma formulaBool_left_observed (disjoin fallback : Bool) (l r : WireFormula)
    (p q : Nat) (pAbsent : p ∉ formulaWires r) (qAbsent : q ∉ formulaWires r)
    (apart : Disjoint (formulaWires l).toFinset (formulaWires r).toFinset)
    (observe : ∃ y, formulaBool (!disjoin) y r = !disjoin)
    (whole : FormulaCoupled (formulaJoin disjoin l r) p q fallback) :
    FormulaCoupled l p q (!disjoin) := by
  intro x
  obtain ⟨y, identity⟩ := observe
  let merged := fun i => if i ∈ (formulaWires l).toFinset then x i else y i
  have left (z : Bool) :
      formulaBool (!disjoin) (setFormulaPins merged p q z (!z)) l =
        formulaBool (!disjoin) (setFormulaPins x p q z (!z)) l := by
    unfold formulaBool
    rw [formulaValue_agree]
    intro i hi
    simp only [setFormulaPins, Function.update_apply]
    by_cases iq : i = q <;> by_cases ip : i = p <;> simp [iq, ip, merged, hi]
  have right (z : Bool) : formulaBool (!disjoin) (setFormulaPins merged p q z (!z)) r = !disjoin := by
    unfold setFormulaPins
    rw [formulaBool_update_absent _ _ _ _ _ qAbsent, formulaBool_update_absent _ _ _ _ _ pAbsent]
    unfold formulaBool at identity ⊢
    rw [(formulaValue_splice l r x y apart).2]
    exact identity
  have atPin (z : Bool) :
      formulaBool fallback (setFormulaPins merged p q z (!z)) (formulaJoin disjoin l r) =
        formulaBool (!disjoin) (setFormulaPins x p q z (!z)) l := by
    rw [formulaBool_join, left, right]
    cases disjoin <;> simp [boolJoin]
  have rises := whole merged
  unfold Rises at rises ⊢
  simpa only [atPin false, atPin true] using rises

lemma formulaBool_drop_under_left (disjoin fallback : Bool) (l r : WireFormula)
    (p q : Nat) (qAbsent : q ∉ formulaWires r) (drops : FormulaDrops l p q (!disjoin)) :
    FormulaDrops (formulaJoin disjoin l r) p q fallback := by
  obtain ⟨fixed, works⟩ := drops
  refine ⟨fixed, fun x z => ?_⟩
  rw [formulaBool_join, formulaBool_join, works x z]
  unfold setFormulaPins
  rw [formulaBool_update_absent _ _ _ _ _ qAbsent, formulaBool_update_absent _ _ _ _ _ qAbsent]

lemma formulaBool_drop_hidden_left (disjoin fallback : Bool) (l r : WireFormula)
    (p q : Nat) (hidden : ¬ ∃ y, formulaBool (!disjoin) y r = !disjoin) :
    FormulaDrops (formulaJoin disjoin l r) p q fallback := by
  have constant (x : Nat → Bool) : formulaBool (!disjoin) x r = disjoin := by
    have ne : formulaBool (!disjoin) x r ≠ !disjoin := fun eq => hidden ⟨x, eq⟩
    revert ne
    cases disjoin <;> cases formulaBool _ x r <;> decide
  refine ⟨false, fun x z => ?_⟩
  rw [formulaBool_join, formulaBool_join, constant, constant]
  cases disjoin <;> simp [boolJoin]

lemma formulaBool_drop_join (disjoin fallback : Bool) (l r : WireFormula) (p q : Nat)
    (pLeft : p ∈ formulaWires l) (qInside : q ∈ formulaWires l ∨ q ∈ formulaWires r)
    (rightMono : PositiveFormula r)
    (apart : Disjoint (formulaWires l).toFinset (formulaWires r).toFinset)
    (whole : FormulaCoupled (formulaJoin disjoin l r) p q fallback)
    (localDrop : q ∈ formulaWires l →
      FormulaCoupled l p q (!disjoin) → FormulaDrops l p q (!disjoin)) :
    FormulaDrops (formulaJoin disjoin l r) p q fallback := by
  have avoidRight : ∀ i ∈ formulaWires l, i ∉ formulaWires r := by
    intro i il ir
    exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr il) (List.mem_toFinset.mpr ir)
  rcases qInside with qLeft | qRight
  · by_cases observe : ∃ y, formulaBool (!disjoin) y r = !disjoin
    · have rise := formulaBool_left_observed disjoin fallback l r p q
        (avoidRight p pLeft) (avoidRight q qLeft) apart observe whole
      exact formulaBool_drop_under_left disjoin fallback l r p q (avoidRight q qLeft) (localDrop qLeft rise)
    · exact formulaBool_drop_hidden_left disjoin fallback l r p q observe
  · have qAbsent : q ∉ formulaWires l := fun qLeft => avoidRight q qLeft qRight
    exact ⟨disjoin, formulaBool_drop_root disjoin fallback l r p q
      (avoidRight p pLeft) qAbsent rightMono whole⟩

lemma formulaBool_drop_distinct (f : WireFormula) (p q : Nat) (different : p ≠ q)
    (positive : PositiveFormula f) (unique : (formulaWires f).Nodup)
    (hp : p ∈ formulaWires f) (hq : q ∈ formulaWires f) :
    ∀ fallback, FormulaCoupled f p q fallback → FormulaDrops f p q fallback := by
  induction f with
  | nil => simp [formulaWires] at hp
  | node label l r ihL ihR =>
    cases label with
    | inl w =>
      have wp : p = w := by simpa [formulaWires] using hp
      have wq : q = w := by simpa [formulaWires] using hq
      exact (different (wp.trans wq.symm)).elim
    | inr op =>
      obtain ⟨gate, lp, rp⟩ := positive
      change (formulaWires l ++ formulaWires r).Nodup at unique
      obtain ⟨lu, ru, lr⟩ := List.nodup_append'.mp unique
      have apart : Disjoint (formulaWires l).toFinset (formulaWires r).toFinset := by
        apply Finset.disjoint_left.mpr
        intro i il ir
        exact lr (List.mem_toFinset.mp il) (List.mem_toFinset.mp ir)
      have pSide : p ∈ formulaWires l ∨ p ∈ formulaWires r := List.mem_append.mp hp
      have qSide : q ∈ formulaWires l ∨ q ∈ formulaWires r := List.mem_append.mp hq
      have step (disjoin fallback : Bool)
          (whole : FormulaCoupled (formulaJoin disjoin l r) p q fallback) :
          FormulaDrops (formulaJoin disjoin l r) p q fallback := by
        rcases pSide with pl | pr
        · exact formulaBool_drop_join disjoin fallback l r p q pl qSide rp apart whole
            (fun ql => ihL lp lu pl ql (!disjoin))
        · have swap : FormulaCoupled (formulaJoin disjoin r l) p q fallback := by
            intro x
            simpa only [formulaBool_join_comm disjoin fallback _ l r] using whole x
          obtain ⟨fixed, eq⟩ := formulaBool_drop_join disjoin fallback r l p q pr qSide.symm
            lp apart.symm swap (fun qr => ihR rp ru pr qr (!disjoin))
          refine ⟨fixed, fun x z => ?_⟩
          simpa only [formulaBool_join_comm disjoin fallback _ r l] using eq x z
      rcases gate with rfl | rfl
      · exact step false
      · exact step true

def gateFrontier : List Gate → Nat → Finset Nat → Finset Nat
  | [], _, goals => goals
  | g :: gs, t, goals => backStep g t (gateFrontier gs (t + 1) goals)

lemma backStep_mono (g : Gate) (t : Nat) {small large : Finset Nat} (sub : small ⊆ large) :
    backStep g t small ⊆ backStep g t large := by
  intro i hi
  by_cases s : t ∈ small
  · have l := sub s
    simp only [backStep, s, l, ↓reduceIte, Finset.mem_union, Finset.mem_erase] at hi ⊢
    exact hi.imp (fun ⟨ne, hm⟩ => ⟨ne, sub hm⟩) id
  · by_cases l : t ∈ large
    · simp only [backStep, s, l, ↓reduceIte] at hi ⊢
      have ne : i ≠ t := fun eq => s (eq ▸ hi)
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne, sub hi⟩)
    · simp only [backStep, s, l, ↓reduceIte] at hi ⊢
      exact sub hi

lemma gateFrontier_mono (gs : List Gate) :
    ∀ t {small large : Finset Nat}, small ⊆ large → gateFrontier gs t small ⊆ gateFrontier gs t large := by
  induction gs with
  | nil => intro t small large sub; exact sub
  | cons g gs ih =>
    intro t small large sub
    exact backStep_mono g t (ih (t + 1) sub)

lemma gateFrontier_append (pre post : List Gate) (t : Nat) (goals : Finset Nat) :
    gateFrontier (pre ++ post) t goals =
      gateFrontier pre t (gateFrontier post (t + pre.length) goals) := by
  induction pre generalizing t with
  | nil => simp [gateFrontier]
  | cons g pre ih =>
    simp only [List.cons_append, gateFrontier, List.length_cons, ih]
    rw [show t + 1 + pre.length = t + (pre.length + 1) by omega]

lemma gateFrontier_singleton (gs : List Gate) (o : Nat) :
    ∀ t, gateFrontier gs t {o} = (backTrace gs t o).1 := by
  induction gs with
  | nil => intro t; rfl
  | cons g gs ih =>
    intro t
    simp [gateFrontier, backTrace, ih]

lemma gateFrontier_bound (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t goals, (gateFrontier gs t goals).card ≤ goals.card + supportBudget gs := by
  induction gs with
  | nil => intro t goals; simp [gateFrontier, supportBudget]
  | cons g gs ih =>
    intro t goals
    have tail := ih (fun a hm => fan a (List.mem_cons_of_mem _ hm)) (t + 1) goals
    have head := backStep_bound g t (gateFrontier gs (t + 1) goals) (fan g List.mem_cons_self)
    simp only [gateFrontier, supportBudget_cons]
    omega

lemma phaseRun_append (pre post : List Gate) (t : Nat) (x : Nat → Bool) :
    phaseRun (pre ++ post) t x = phaseRun post (t + pre.length) (phaseRun pre t x) := by
  induction pre generalizing t x with
  | nil => simp [phaseRun]
  | cons g pre ih =>
    simp only [List.cons_append, phaseRun, List.length_cons, ih]
    rw [show t + 1 + pre.length = t + (pre.length + 1) by omega]

def AgreeOn (wires : Finset Nat) (x y : Nat → Bool) : Prop :=
  ∀ i ∈ wires, x i = y i

lemma gateFrontier_agree (gs : List Gate) : ∀ t goals x y,
    AgreeOn (gateFrontier gs t goals) x y →
    AgreeOn goals (phaseRun gs t x) (phaseRun gs t y) := by
  induction gs with
  | nil => intro t goals x y h; exact h
  | cons g gs ih =>
    intro t goals x y h
    simp only [phaseRun]
    apply ih (t + 1)
    let D := gateFrontier gs (t + 1) goals
    change AgreeOn (backStep g t D) x y at h
    intro i hi
    by_cases reads : t ∈ D
    · simp only [backStep, reads, ↓reduceIte] at h
      by_cases e : i = t
      · subst i
        simp only [Function.update_self]
        rw [evalEffective g x, evalEffective g y]
        congr 1
        exact List.map_congr_left (fun a ha => h a
          (Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))
      · simp only [Function.update_of_ne e]
        exact h i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hi⟩))
    · have ne : i ≠ t := fun e => reads (e ▸ hi)
      simp only [Function.update_of_ne ne]
      exact h i (by simpa [backStep, reads] using hi)

lemma phase_agree {wires P : Finset Nat} {x y : Nat → Bool} (h : AgreeOn wires x y) :
    AgreeOn wires (phase P x) (phase P y) := by
  intro i hi
  simp [phase, h i hi]

lemma gateFrontier_tight_head (g : Gate) (gs : List Gate) (t : Nat) (goals : Finset Nat)
    (fan : ∀ h ∈ g :: gs, Fan h)
    (tight : (gateFrontier (g :: gs) t goals).card = goals.card + supportBudget (g :: gs)) :
    let D := gateFrontier gs (t + 1) goals
    D.card = goals.card + supportBudget gs ∧
      (backStep g t D).card = D.card + (if isNot g.op then 0 else 1) := by
  have tail := gateFrontier_bound gs (fun h hm => fan h (List.mem_cons_of_mem _ hm)) (t + 1) goals
  have head := backStep_bound g t (gateFrontier gs (t + 1) goals) (fan g List.mem_cons_self)
  simp only [gateFrontier, supportBudget_cons] at tight
  dsimp only
  omega

lemma backStep_full_separated (g : Gate) (t : Nat) (D : Finset Nat) (fan : Fan g)
    (reads : t ∈ D) (tight : (backStep g t D).card = D.card + (if isNot g.op then 0 else 1)) :
    (effectiveInputs g).length = 1 + (if isNot g.op then 0 else 1) ∧
    Disjoint (D.erase t) (effectiveInputs g).toFinset := by
  have loss := backStep_loss g t D fan reads
  have arity := effectiveArity g fan.2
  dsimp only at loss
  rw [tight, Nat.sub_self] at loss
  constructor
  · omega
  · apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    omega

lemma backStep_disjoint (g : Gate) (t : Nat) (D left right : Finset Nat) (fan : Fan g)
    (lSub : left ⊆ D) (rSub : right ⊆ D) (apart : Disjoint left right)
    (tight : (backStep g t D).card = D.card + (if isNot g.op then 0 else 1)) :
    Disjoint (backStep g t left) (backStep g t right) := by
  let W := (effectiveInputs g).toFinset
  by_cases read : t ∈ D
  · obtain ⟨_, separate⟩ := backStep_full_separated g t D fan read tight
    have vanish {a b : Finset Nat} (bSub : b ⊆ D) (h : Disjoint a b)
        (inA : t ∈ a) (notB : t ∉ b) : Disjoint (backStep g t a) (backStep g t b) := by
      simp only [backStep, inA, notB, ↓reduceIte]
      apply Finset.disjoint_left.mpr
      intro i ia ib
      rcases Finset.mem_union.mp ia with old | wire
      · exact Finset.disjoint_left.mp h (Finset.mem_erase.mp old).2 ib
      · have ne : i ≠ t := fun eq => notB (eq ▸ ib)
        exact Finset.disjoint_left.mp separate (Finset.mem_erase.mpr ⟨ne, bSub ib⟩) wire
    by_cases l : t ∈ left
    · exact vanish rSub apart l (Finset.disjoint_left.mp apart l)
    · by_cases r : t ∈ right
      · exact (vanish lSub apart.symm r l).symm
      · simpa only [backStep, l, r, ↓reduceIte] using apart
  · have l : t ∉ left := fun h => read (lSub h)
    have r : t ∉ right := fun h => read (rSub h)
    simpa only [backStep, l, r, ↓reduceIte] using apart

lemma gateFrontier_disjoint (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t goals left right,
      left ⊆ goals → right ⊆ goals → Disjoint left right →
      (gateFrontier gs t goals).card = goals.card + supportBudget gs →
      Disjoint (gateFrontier gs t left) (gateFrontier gs t right) := by
  induction gs with
  | nil => intro t goals left right lSub rSub apart tight; exact apart
  | cons g gs ih =>
    intro t goals left right lSub rSub apart tight
    obtain ⟨tail, head⟩ := gateFrontier_tight_head g gs t goals fan tight
    exact backStep_disjoint g t (gateFrontier gs (t + 1) goals) _ _ (fan g List.mem_cons_self)
      (gateFrontier_mono gs (t + 1) lSub) (gateFrontier_mono gs (t + 1) rSub)
      (ih (fun h hm => fan h (List.mem_cons_of_mem _ hm)) (t + 1) goals left right lSub rSub apart tail)
      head

lemma oriented_effective (g : Gate) (neg : Bool) (fan : Fan g) :
    effectiveInputs (orientedGate g neg) = effectiveInputs g := by
  have ops := (oriented_mono g neg fan).1
  rcases ops with h | h <;> simp only [effectiveInputs, h, isNot, Bool.false_eq_true, ite_false] <;>
    rfl

lemma monoGate_fan (g : Gate) (h : MonoGate g) : Fan g :=
  ⟨h.1.imp id Or.inl, h.2⟩

def orientedRelaxed (g : Gate) (negative : Bool) : Gate :=
  if isNot g.op && (effectiveInputs g).isEmpty then
    ⟨if negative then .or else .and, []⟩
  else orientedGate g negative

lemma orientedRelaxed_mono (g : Gate) (negative : Bool) (fan : Fan g) :
    MonoGate (orientedRelaxed g negative) := by
  unfold orientedRelaxed
  split
  · cases negative <;> simp [MonoGate]
  · exact oriented_mono g negative fan

lemma orientedRelaxed_effective (g : Gate) (negative : Bool) (fan : Fan g) :
    effectiveInputs (orientedRelaxed g negative) = effectiveInputs g := by
  unfold orientedRelaxed
  split
  · rename_i empty
    simp only [Bool.and_eq_true] at empty
    have eq : effectiveInputs g = [] := by simpa using empty.2
    rw [eq]
    cases negative <;> rfl
  · exact oriented_effective g negative fan

lemma orientedRelaxed_eval (g : Gate) (negative : Bool) (x y : Nat → Bool) (fan : Fan g)
    (agree : ∀ i ∈ effectiveInputs g, y i = phaseBit (inputPhase g negative) (x i)) :
    (orientedRelaxed g negative).op.eval ((orientedRelaxed g negative).inputs.map y) =
      phaseBit negative (g.op.eval (g.inputs.map x)) := by
  by_cases full : (effectiveInputs g).length = 1 + (if isNot g.op then 0 else 1)
  · have nonempty : (effectiveInputs g).isEmpty = false := by
      cases e : effectiveInputs g with
      | nil =>
        rw [e] at full
        have : False := by simp only [List.length_nil] at full; omega
        exact this.elim
      | cons _ _ => rfl
    simpa only [orientedRelaxed, nonempty, Bool.and_false, Bool.false_eq_true, ite_false] using
      oriented_eval g negative x y fan full agree
  · have arity := effectiveArity g fan.2
    rw [evalEffective g x]
    rcases fan.1 with ha | ho | hn
    · have small : (effectiveInputs g).length ≤ 1 := by simp [ha, isNot] at arity full; omega
      rcases e : effectiveInputs g with _ | ⟨a, _ | ⟨b, tail⟩⟩
      · cases negative <;> simp [orientedRelaxed, orientedGate, ha, e, isNot, phaseBit, GateOp.eval]
      · have out := agree a (by simp [e])
        cases negative <;> cases v : x a <;>
          simp_all [orientedRelaxed, orientedGate, isNot, phaseBit, GateOp.eval, inputPhase]
      · simp [e] at small
    · have small : (effectiveInputs g).length ≤ 1 := by simp [ho, isNot] at arity full; omega
      rcases e : effectiveInputs g with _ | ⟨a, _ | ⟨b, tail⟩⟩
      · cases negative <;> simp [orientedRelaxed, orientedGate, ho, e, isNot, phaseBit, GateOp.eval]
      · have out := agree a (by simp [e])
        cases negative <;> cases v : x a <;>
          simp_all [orientedRelaxed, orientedGate, isNot, phaseBit, GateOp.eval, inputPhase]
      · simp [e] at small
    · have small : (effectiveInputs g).length = 0 := by simp [hn, isNot] at arity full; omega
      have eq := List.length_eq_zero_iff.mp small
      cases negative <;> simp [orientedRelaxed, hn, eq, isNot, phaseBit, GateOp.eval]

def NoOverlap : List Gate → Nat → Finset Nat → Prop
  | [], _, _ => True
  | g :: gs, t, goals =>
    let D := gateFrontier gs (t + 1) goals
    NoOverlap gs (t + 1) goals ∧
      (t ∈ D → Disjoint (D.erase t) (effectiveInputs g).toFinset)

lemma gateFrontier_tight_noOverlap (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t goals, (gateFrontier gs t goals).card = goals.card + supportBudget gs →
      NoOverlap gs t goals := by
  induction gs with
  | nil => intro t goals _; trivial
  | cons g gs ih =>
    intro t goals exactCard
    obtain ⟨tail, head⟩ := gateFrontier_tight_head g gs t goals fan exactCard
    refine ⟨ih (fun a hm => fan a (List.mem_cons_of_mem _ hm)) (t + 1) goals tail, fun reads => ?_⟩
    exact (backStep_full_separated g t _ (fan g List.mem_cons_self) reads head).2

lemma noOverlap_append (pre post : List Gate) :
    ∀ t goals, NoOverlap pre t (gateFrontier post (t + pre.length) goals) →
      NoOverlap post (t + pre.length) goals → NoOverlap (pre ++ post) t goals := by
  induction pre with
  | nil => intro t goals _ h; simpa using h
  | cons g pre ih =>
    intro t goals left right
    have turn : t + (g :: pre).length = t + 1 + pre.length := by simp; omega
    simp only [List.cons_append, NoOverlap, gateFrontier_append, turn] at left right ⊢
    refine ⟨ih (t + 1) goals left.1 right, left.2⟩

lemma gateFrontier_normalize_disjoint (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) : ∀ t goals P,
    NoOverlap gs t goals →
    ∃ Q cs, cs.length = gs.length ∧ (∀ g ∈ cs, MonoGate g) ∧
      gateFrontier cs t goals = gateFrontier gs t goals ∧
      gateFrontier cs.tail (t + 1) goals = gateFrontier gs.tail (t + 1) goals ∧
      (∀ i ∈ goals, formulaWires (backwardFormula cs t i) = formulaWires (backwardFormula gs t i)) ∧
      ∀ x, AgreeOn goals (phase P (phaseRun gs t x)) (phaseRun cs t (phase Q x)) := by
  induction gs with
  | nil =>
    intro t goals P clean
    exact ⟨P, [], rfl, by simp, rfl, rfl, fun i hi => rfl, fun x i hi => rfl⟩
  | cons g gs ih =>
    intro t goals P clean
    have hg := fan g List.mem_cons_self
    have tailFan : ∀ h ∈ gs, Fan h := fun h hm => fan h (List.mem_cons_of_mem _ hm)
    let D := gateFrontier gs (t + 1) goals
    obtain ⟨tailClean, separateHead⟩ := clean
    obtain ⟨Q, cs, len, mono, frontier, _, wires, sem⟩ := ih tailFan (t + 1) goals P tailClean
    have depend {x y : Nat → Bool} (agree : AgreeOn D x y) :
        AgreeOn goals (phaseRun cs (t + 1) x) (phaseRun cs (t + 1) y) := by
      apply gateFrontier_agree cs (t + 1) goals x y
      rw [frontier]
      exact agree
    by_cases reads : t ∈ D
    · let W := (effectiveInputs g).toFinset
      let neg := decide (t ∈ Q)
      let child := inputPhase g neg
      let a := orientedRelaxed g neg
      let Q' := (Q.filter fun i => i ∉ W) ∪ if child then W else ∅
      have separate := separateHead reads
      have inside (i : Nat) (hi : i ∈ W) : decide (i ∈ Q') = child := by
        cases e : child <;> simp [Q', hi, e]
      have outside (i : Nat) (hi : i ∉ W) : decide (i ∈ Q') = decide (i ∈ Q) := by
        cases e : child <;> simp [Q', hi, e]
      refine ⟨Q', a :: cs, by simpa using congrArg Nat.succ len, ?_, ?_, frontier, ?_, ?_⟩
      · intro h hm
        rcases List.mem_cons.mp hm with rfl | old
        · exact orientedRelaxed_mono g neg hg
        · exact mono h old
      · simp only [gateFrontier, frontier]
        unfold backStep
        rw [orientedRelaxed_effective g neg hg]
      · intro i hi
        simp only [backwardFormula, formulaWires_replace, wires i hi]
        rw [formulaGate_wires a (monoGate_fan a (orientedRelaxed_mono g neg hg)), formulaGate_wires g hg]
        exact congrArg (fun inp => (formulaWires (backwardFormula gs (t + 1) i)).flatMap
          (fun j => if j = t then inp else [j])) (orientedRelaxed_effective g neg hg)
      · intro x i hi
        simp only [phaseRun]
        rw [sem _ i hi]
        apply depend _ i hi
        intro j hj
        by_cases e : j = t
        · subst j
          have arg (k : Nat) (hk : k ∈ effectiveInputs g) :
              phase Q' x k = phaseBit child (x k) := by
            unfold phase
            rw [inside k (List.mem_toFinset.mpr hk)]
          simp only [phase, Function.update_self]
          exact (orientedRelaxed_eval g neg x (phase Q' x) hg arg).symm
        · have free : j ∉ W := fun hw =>
            Finset.disjoint_left.mp separate (Finset.mem_erase.mpr ⟨e, hj⟩) hw
          simp only [phase, Function.update_of_ne e]
          rw [outside j free]
    · let a : Gate := ⟨.or, []⟩
      refine ⟨Q, a :: cs, by simpa using congrArg Nat.succ len, ?_, ?_, frontier, ?_, ?_⟩
      · intro h hm
        rcases List.mem_cons.mp hm with rfl | old
        · simp [a, MonoGate]
        · exact mono h old
      · simp only [gateFrontier, frontier, backStep]
        change (if t ∈ D then _ else D) = (if t ∈ D then _ else D)
        simp [reads]
      · intro i hi
        let s := formulaWires (backwardFormula gs (t + 1) i)
        have absent : t ∉ s := by
          intro h
          apply reads
          have sub : ({i} : Finset Nat) ⊆ goals := Finset.singleton_subset_iff.mpr hi
          apply gateFrontier_mono gs (t + 1) sub
          rw [gateFrontier_singleton, ← backwardFormula_support gs i tailFan (t + 1)]
          exact List.mem_toFinset.mpr h
        simp only [backwardFormula, formulaWires_replace, wires i hi]
        rw [replacedWires_absent s _ _ absent, replacedWires_absent s _ _ absent]
      · intro x i hi
        simp only [phaseRun]
        rw [sem _ i hi]
        apply depend _ i hi
        intro j hj
        have ne : j ≠ t := fun e => reads (e ▸ hj)
        simp [phase, ne]

lemma gateFrontier_normalize (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) : ∀ t goals P,
    (gateFrontier gs t goals).card = goals.card + supportBudget gs →
    ∃ Q cs, cs.length = gs.length ∧ (∀ g ∈ cs, MonoGate g) ∧
      gateFrontier cs t goals = gateFrontier gs t goals ∧
      gateFrontier cs.tail (t + 1) goals = gateFrontier gs.tail (t + 1) goals ∧
      (∀ i ∈ goals, formulaWires (backwardFormula cs t i) = formulaWires (backwardFormula gs t i)) ∧
      ∀ x, AgreeOn goals (phase P (phaseRun gs t x)) (phaseRun cs t (phase Q x)) := by
  intro t goals P tight
  exact gateFrontier_normalize_disjoint gs fan t goals P (gateFrontier_tight_noOverlap gs fan t goals tight)

lemma seedGate (g : Gate) (fan : Fan g) (b : Bool)
    (full : (effectiveInputs g).length = 1 + (if isNot g.op then 0 else 1)) :
    g.op.eval ((effectiveInputs g).map (fun _ => if isNot g.op then !b else b)) = b := by
  rcases fan.1 with ha | ho | hn
  · have len : (effectiveInputs g).length = 2 := by simpa [ha, isNot] using full
    obtain ⟨l, r, eq⟩ := List.length_eq_two.mp len
    cases b <;> simp [eq, ha, GateOp.eval, isNot]
  · have len : (effectiveInputs g).length = 2 := by simpa [ho, isNot] using full
    obtain ⟨l, r, eq⟩ := List.length_eq_two.mp len
    cases b <;> simp [eq, ho, GateOp.eval, isNot]
  · have len : (effectiveInputs g).length = 1 := by simpa [hn, isNot] using full
    obtain ⟨a, eq⟩ := List.length_eq_one_iff.mp len
    cases b <;> simp [eq, hn, GateOp.eval, isNot]

lemma gateFrontier_onto (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t goals, (gateFrontier gs t goals).card = goals.card + supportBudget gs →
      ∀ y : Nat → Bool, ∃ x : Nat → Bool, AgreeOn goals (phaseRun gs t x) y := by
  induction gs with
  | nil => intro t goals _ y; exact ⟨y, fun i hi => rfl⟩
  | cons g gs ih =>
    intro t goals tight y
    let D := gateFrontier gs (t + 1) goals
    have hg := fan g List.mem_cons_self
    have tailFan : ∀ h ∈ gs, Fan h := fun h hm => fan h (List.mem_cons_of_mem _ hm)
    obtain ⟨tail, head⟩ := gateFrontier_tight_head g gs t goals fan tight
    obtain ⟨z, generates⟩ := ih tailFan (t + 1) goals tail y
    have sufficient (x : Nat → Bool)
        (agrees : AgreeOn D (Function.update x t (g.op.eval (g.inputs.map x))) z) :
        AgreeOn goals (phaseRun (g :: gs) t x) y := by
      intro i hi
      exact (gateFrontier_agree gs (t + 1) goals _ _ agrees i hi).trans (generates i hi)
    by_cases read : t ∈ D
    · let W := (effectiveInputs g).toFinset
      obtain ⟨full, separate⟩ := backStep_full_separated g t D hg read head
      let x := fun i => if i ∈ W then (if isNot g.op then !(z t) else z t) else z i
      refine ⟨x, sufficient x ?_⟩
      intro i hi
      by_cases onGate : i = t
      · subst i
        simp only [Function.update_self]
        rw [evalEffective g x, ← seedGate g hg (z t) full]
        congr 1
        apply List.map_congr_left
        intro a ha
        exact ite_eq_left (List.mem_toFinset.mpr ha)
      · have apart : i ∉ W := fun w =>
          Finset.disjoint_left.mp separate (Finset.mem_erase.mpr ⟨onGate, hi⟩) w
        simp [Function.update_of_ne onGate, x, apart]
    · refine ⟨z, sufficient z ?_⟩
      intro i hi
      have ne : i ≠ t := fun e => read (e ▸ hi)
      simp [ne]

lemma gateFrontier_onto_inputs {n : Nat} (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) (goals : Finset Nat)
    (tight : (gateFrontier gs n goals).card = goals.card + supportBudget gs)
    (actual : gateFrontier gs n goals ⊆ Finset.range n) (y : Nat → Bool) :
    ∃ f : Fin n → Bool, AgreeOn goals (phaseRun gs n (inputValues f)) y := by
  obtain ⟨x, witness⟩ := gateFrontier_onto gs fan n goals tight y
  let f := fun i : Fin n => x i.val
  have agree : AgreeOn (gateFrontier gs n goals) (inputValues f) x := by
    intro i hi
    let k : Fin n := ⟨i, Finset.mem_range.mp (actual hi)⟩
    exact inputValues_at f k
  have eq := gateFrontier_agree gs n goals _ _ agree
  exact ⟨f, fun i hi => (eq i hi).trans (witness i hi)⟩

lemma gateFrontier_signal_rises {n : Nat} (gs : List Gate) (fan : ∀ g ∈ gs, Fan g)
    (goals : Finset Nat) (shared : Nat) (member : shared ∈ goals)
    (tight : (gateFrontier gs n goals).card = goals.card + supportBudget gs)
    (actual : gateFrontier gs n goals ⊆ Finset.range n)
    (H : (Nat → Bool) → Bool) (dep : Depends H goals)
    (increasing : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
      H (phaseRun gs n (inputValues x)) = true → H (phaseRun gs n (inputValues y)) = true) :
    let init := phaseRun gs n (inputValues (fun _ : Fin n => false)) shared
    ∀ y, Rises (fun z => H (Function.update y shared (phaseBit init z))) := by
  let inputZero := fun _ : Fin n => false
  let init := phaseRun gs n (inputValues inputZero) shared
  let pin := gateFrontier gs n {shared}
  let rest := gateFrontier gs n (goals.erase shared)
  have apart : Disjoint pin rest := by
    apply gateFrontier_disjoint gs fan n goals {shared} (goals.erase shared)
    · exact Finset.singleton_subset_iff.mpr member
    · exact Finset.erase_subset shared goals
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      have eq : i = shared := Finset.mem_singleton.mp hi
      exact (Finset.mem_erase.mp hj).1 eq
    · exact tight
  change ∀ y : Nat → Bool, Rises (fun z => H (Function.update y shared (phaseBit init z)))
  intro y
  obtain ⟨upper, up⟩ := gateFrontier_onto_inputs gs fan goals tight actual (Function.update y shared (!init))
  let lower (i : Fin n) : Bool := if i.val ∈ pin then false else upper i
  have increasingInputs (i : Fin n) : lower i = true → upper i = true := by
    by_cases hi : i.val ∈ pin <;> simp [lower, hi]
  have atPin : AgreeOn pin (inputValues lower) (inputValues inputZero) := by
    intro i hi
    have sub : ({shared} : Finset Nat) ⊆ goals := Finset.singleton_subset_iff.mpr member
    have inRange := actual (gateFrontier_mono gs n sub hi)
    let j : Fin n := ⟨i, Finset.mem_range.mp inRange⟩
    change inputValues lower j.val = inputValues inputZero j.val
    rw [inputValues_at, inputValues_at]
    change (if i ∈ pin then false else upper j) = false
    simp [hi]
  have atRest : AgreeOn rest (inputValues lower) (inputValues upper) := by
    intro i hi
    have free : i ∉ pin := fun hp => Finset.disjoint_left.mp apart hp hi
    have inRange := actual (gateFrontier_mono gs n (Finset.erase_subset shared goals) hi)
    let j : Fin n := ⟨i, Finset.mem_range.mp inRange⟩
    change inputValues lower j.val = inputValues upper j.val
    rw [inputValues_at, inputValues_at]
    change (if i ∈ pin then false else upper j) = upper j
    simp [free]
  have eqPin := gateFrontier_agree gs n {shared} _ _ atPin
  have eqRest := gateFrontier_agree gs n (goals.erase shared) _ _ atRest
  have low : AgreeOn goals (phaseRun gs n (inputValues lower)) (Function.update y shared init) := by
    intro i hi
    by_cases atShared : i = shared
    · subst i
      simpa using eqPin shared (by simp)
    · rw [eqRest i (Finset.mem_erase.mpr ⟨atShared, hi⟩), up i hi]
      simp [atShared]
  have lowValue := dep _ _ low
  have upValue := dep _ _ up
  have initFalse : phaseBit init false = init := by cases init <;> rfl
  have initTrue : phaseBit init true = !init := by cases init <;> rfl
  change H (Function.update y shared (phaseBit init false)) = true →
    H (Function.update y shared (phaseBit init true)) = true
  rw [initFalse, initTrue, ← lowValue, ← upValue]
  exact increasing lower upper increasingInputs

def wireAlias (source dest : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (fun i => if i = source then dest else i)⟩

lemma wireAlias_fan (source dest : Nat) (g : Gate) (fan : Fan g) : Fan (wireAlias source dest g) := by
  simpa [Fan, wireAlias] using fan

lemma wireAlias_mono (source dest : Nat) (g : Gate) (allowed : MonoGate g) :
    MonoGate (wireAlias source dest g) := by
  simpa [MonoGate, wireAlias] using allowed

lemma wireAlias_effective (source dest : Nat) (g : Gate) :
    effectiveInputs (wireAlias source dest g) =
      (effectiveInputs g).map (fun i => if i = source then dest else i) := by
  unfold effectiveInputs
  change (if isNot g.op then (g.inputs.map _).take 1 else g.inputs.map _) =
    (if isNot g.op then g.inputs.take 1 else g.inputs).map _
  split <;> simp [List.map_take]

lemma wireAlias_eval (source dest : Nat) (g : Gate) (x : Nat → Bool) :
    (wireAlias source dest g).op.eval ((wireAlias source dest g).inputs.map x) =
      g.op.eval (g.inputs.map (Function.update x source (x dest))) := by
  simp only [wireAlias, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  by_cases eq : i = source <;> simp [eq]

lemma wireAlias_inputs (source dest : Nat) (g : Gate) (used : source ∈ effectiveInputs g) :
    (effectiveInputs (wireAlias source dest g)).toFinset =
      insert dest ((effectiveInputs g).toFinset.erase source) := by
  rw [wireAlias_effective]
  ext i
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨a, ha, eq⟩
    by_cases onSource : a = source
    · exact Or.inl (by simpa [onSource] using eq.symm)
    · have same : a = i := by simpa [onSource] using eq
      exact Or.inr ⟨same ▸ onSource, same ▸ ha⟩
  · rintro (rfl | ⟨apart, hi⟩)
    · exact ⟨source, used, by simp⟩
    · exact ⟨i, hi, by simp [apart]⟩

lemma wireAlias_head_run (source dest : Nat) (g : Gate) (gs : List Gate) (t o : Nat)
    (free : source ∉ gateFrontier gs (t + 1) {o}) (x : Nat → Bool) :
    phaseRun (wireAlias source dest g :: gs) t x o =
      phaseRun (g :: gs) t (Function.update x source (x dest)) o := by
  simp only [phaseRun, wireAlias_eval]
  apply gateFrontier_agree gs (t + 1) {o} _ _ _ o (by simp)
  intro i hi
  have absent : i ≠ source := fun eq => free (eq ▸ hi)
  by_cases atGate : i = t
  · subst i
    simp
  · simp [atGate, absent]

lemma wireAlias_split_frontier (g : Gate) (gs : List Gate) (t o shared fresh : Nat)
    (reads : t ∈ gateFrontier gs (t + 1) {o})
    (overlap : shared ∈ (gateFrontier gs (t + 1) {o}).erase t ∩ (effectiveInputs g).toFinset) :
    gateFrontier (wireAlias shared fresh g :: gs) t {o} =
      insert fresh (gateFrontier (g :: gs) t {o}) := by
  let D := gateFrontier gs (t + 1) {o}
  obtain ⟨outside, inside⟩ := Finset.mem_inter.mp overlap
  rw [gateFrontier, gateFrontier]
  change backStep (wireAlias shared fresh g) t D = insert fresh (backStep g t D)
  change t ∈ D at reads
  simp only [backStep, reads, ↓reduceIte]
  rw [wireAlias_inputs shared fresh g (List.mem_toFinset.mp inside)]
  ext i
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (old | new | ⟨_, wire⟩)
    · exact Or.inr (Or.inl old)
    · exact Or.inl new
    · exact Or.inr (Or.inr wire)
  · rintro (rfl | old | wire)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl old
    · by_cases e : i = shared
      · subst i
        exact Or.inl (Finset.mem_erase.mp outside)
      · exact Or.inr (Or.inr ⟨e, wire⟩)

lemma wireAlias_split_tight (g : Gate) (gs : List Gate) (t o shared fresh : Nat)
    (fan : ∀ h ∈ g :: gs, Fan h)
    (reads : t ∈ gateFrontier gs (t + 1) {o})
    (overlap : shared ∈ (gateFrontier gs (t + 1) {o}).erase t ∩ (effectiveInputs g).toFinset)
    (budget : (backTrace (g :: gs) t o).2.sum ≤ 1)
    (unused : fresh ∉ gateFrontier (g :: gs) t {o}) :
    (gateFrontier (wireAlias shared fresh g :: gs) t {o}).card =
      ({o} : Finset Nat).card + supportBudget (wireAlias shared fresh g :: gs) := by
  let D := gateFrontier gs (t + 1) {o}
  have eqTail : D = (backTrace gs (t + 1) o).1 := gateFrontier_singleton gs o (t + 1)
  have loss := backStep_loss g t D (fan g List.mem_cons_self) reads
  dsimp only at loss
  have positive : 0 < (D.erase t ∩ (effectiveInputs g).toFinset).card :=
    Finset.card_pos.mpr ⟨shared, overlap⟩
  have traceLoss : 0 < (backTrace (g :: gs) t o).2.sum := by
    simp only [backTrace, List.sum_cons]
    rw [← eqTail]
    omega
  have account := backTrace_budget (g :: gs) o fan t
  rw [← gateFrontier_singleton] at account
  rw [wireAlias_split_frontier g gs t o shared fresh reads overlap,
    Finset.card_insert_of_notMem unused]
  simp only [supportBudget_cons, Finset.card_singleton]
  change (gateFrontier (g :: gs) t {o}).card + 1 =
    1 + (supportBudget gs + (if isNot g.op then 0 else 1))
  rw [supportBudget_cons] at account
  omega

lemma formulaGate_positive (g : Gate) (h : MonoGate g) : PositiveFormula (formulaGate g) := by
  obtain ⟨op, _⟩ := h
  unfold formulaGate
  split <;> simp [PositiveFormula, formulaVar, op]

lemma formulaReplace_positive (i : Nat) (r f : WireFormula)
    (rp : PositiveFormula r) (fp : PositiveFormula f) :
    PositiveFormula (formulaReplace i r f) := by
  induction f with
  | nil => exact trivial
  | node label l r ihL ihR =>
    cases label with
    | inl v =>
      by_cases e : v = i <;> simp [formulaReplace, e, PositiveFormula, rp]
    | inr op =>
      exact ⟨fp.1, ihL fp.2.1, ihR fp.2.2⟩

lemma backwardFormula_positive (gs : List Gate) (mono : ∀ g ∈ gs, MonoGate g) :
    ∀ t o, PositiveFormula (backwardFormula gs t o) := by
  induction gs with
  | nil => intro t o; exact trivial
  | cons g gs ih =>
    intro t o
    exact formulaReplace_positive t _ _ (formulaGate_positive g (mono g List.mem_cons_self))
      (ih (fun a hm => mono a (List.mem_cons_of_mem _ hm)) (t + 1) o)

lemma backwardFormula_bool (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) (t o : Nat) (x : Nat → Bool) :
    formulaBool false x (backwardFormula gs t o) = phaseRun gs t x o := by
  rw [formulaBool, backwardFormula_value gs o fan t x]
  rfl

lemma phaseRun_drop_distinct (gs : List Gate) (t o p q : Nat)
    (mono : ∀ g ∈ gs, MonoGate g)
    (different : p ≠ q) (present : p ∈ gateFrontier gs t {o} ∧ q ∈ gateFrontier gs t {o})
    (unique : (formulaWires (backwardFormula gs t o)).Nodup)
    (coupled : ∀ x, Rises (fun z => phaseRun gs t (setFormulaPins x p q z (!z)) o)) :
    ∃ fixed, ∀ x z, phaseRun gs t (setFormulaPins x p q z (!z)) o =
      phaseRun gs t (setFormulaPins x p q z fixed) o := by
  let f := backwardFormula gs t o
  have fan : ∀ g ∈ gs, Fan g := fun g hm => monoGate_fan g (mono g hm)
  have same (x : Nat → Bool) : formulaBool false x f = phaseRun gs t x o :=
    backwardFormula_bool gs fan t o x
  have support : (formulaWires f).toFinset = gateFrontier gs t {o} :=
    (backwardFormula_support gs o fan t).trans (gateFrontier_singleton gs o t).symm
  have hp : p ∈ formulaWires f := List.mem_toFinset.mp (support ▸ present.1)
  have hq : q ∈ formulaWires f := List.mem_toFinset.mp (support ▸ present.2)
  have rises : FormulaCoupled f p q false := by
    intro x
    simpa only [same] using coupled x
  obtain ⟨fixed, works⟩ := formulaBool_drop_distinct f p q different
    (backwardFormula_positive gs mono t o) unique hp hq false rises
  exact ⟨fixed, fun x z => by simpa only [same] using works x z⟩

lemma phase_update_wire (Q : Finset Nat) (x : Nat → Bool) (k : Nat) (v : Bool) :
    phase Q (Function.update x k v) =
      Function.update (phase Q x) k (phaseBit (decide (k ∈ Q)) v) := by
  funext i
  by_cases e : i = k
  · subst i
    simp [phase]
  · simp [phase, e]

lemma phase_setFormulaPins (Q : Finset Nat) (x : Nat → Bool) (p q : Nat) (a b : Bool) :
    phase Q (setFormulaPins x p q a b) =
      setFormulaPins (phase Q x) p q (phaseBit (decide (p ∈ Q)) a) (phaseBit (decide (q ∈ Q)) b) := by
  simp only [setFormulaPins, phase_update_wire]

lemma setFormulaPins_swap (x : Nat → Bool) (p q : Nat) (a b : Bool) (different : p ≠ q) :
    setFormulaPins x p q a b = setFormulaPins x q p b a := by
  funext i
  unfold setFormulaPins
  by_cases hp : i = p
  · subst i
    simp [different]
  · by_cases hq : i = q
    · subst i
      simp [hp]
    · simp [hp, hq]

lemma phaseBit_cancel (s z : Bool) : phaseBit s (phaseBit s z) = z := by
  cases s <;> cases z <;> rfl

lemma phaseBit_opposed (s r z : Bool) (ne : s ≠ r) : phaseBit s (phaseBit r z) = !z := by
  cases s <;> cases r <;> cases z <;> simp_all [phaseBit]

lemma phaseRun_untie_opposite (gs : List Gate) (t o p q : Nat) (Q : Finset Nat) (init : Bool)
    (mono : ∀ g ∈ gs, MonoGate g) (different : p ≠ q)
    (present : p ∈ gateFrontier gs t {o} ∧ q ∈ gateFrontier gs t {o})
    (unique : (formulaWires (backwardFormula gs t o)).Nodup)
    (positive : decide (p ∈ Q) = init) (negative : decide (q ∈ Q) ≠ init)
    (increasing : ∀ x, Rises (fun z =>
      phaseRun gs t (phase Q (setFormulaPins x p q (phaseBit init z) (phaseBit init z))) o)) :
    ∃ fixed, ∀ x v, phaseRun gs t (phase Q (setFormulaPins x p q v v)) o =
      phaseRun gs t (setFormulaPins (phase Q x) p q (phaseBit init v) fixed) o := by
  have coupled : ∀ x, Rises (fun z => phaseRun gs t (setFormulaPins x p q z (!z)) o) := by
    intro x
    simpa only [phase_setFormulaPins, phase_twice, positive, phaseBit_cancel, phaseBit_opposed _ _ _ negative]
      using increasing (phase Q x)
  obtain ⟨fixed, drops⟩ := phaseRun_drop_distinct gs t o p q mono different present unique coupled
  refine ⟨fixed, fun x v => ?_⟩
  have identity : phaseBit init (phaseBit init v) = v := phaseBit_cancel init v
  have flip := phaseBit_opposed (decide (q ∈ Q)) init (phaseBit init v) negative
  rw [identity] at flip
  simpa only [phase_setFormulaPins, positive, flip] using
    drops (phase Q x) (phaseBit init v)

lemma monoGate_effective (g : Gate) (h : MonoGate g) : effectiveInputs g = g.inputs := by
  rcases h.1 with op | op <;> simp [effectiveInputs, op, isNot]

lemma fixMonoWire_effective_subset (k : Nat) (value : Bool) (g : Gate) (mono : MonoGate g) :
    (effectiveInputs (fixMonoWire k value g)).toFinset ⊆ (effectiveInputs g).toFinset := by
  rw [monoGate_effective _ (fixMonoWire_allowed k value g mono), monoGate_effective _ mono]
  intro i hi
  rw [List.mem_toFinset] at hi ⊢
  rcases mono.1 with op | op <;> simp only [fixMonoWire, op] at hi <;> split at hi
  all_goals simp_all

lemma backStep_smallerInputs (a b : Gate) (t : Nat) (goals : Finset Nat)
    (subset : (effectiveInputs a).toFinset ⊆ (effectiveInputs b).toFinset) :
    backStep a t goals ⊆ backStep b t goals := by
  by_cases e : t ∈ goals
  · simp only [backStep, e, ↓reduceIte]
    intro i hi
    exact (Finset.mem_union.mp hi).elim (Finset.mem_union_left _) (fun h => Finset.mem_union_right _ (subset h))
  · simp [backStep, e]

lemma fixInitialWire_frontier_subset (k : Nat) (value : Bool) (gs : List Gate) (mono : ∀ g ∈ gs, MonoGate g) :
    ∀ t goals, gateFrontier (fixInitialWire k value t gs) t goals ⊆ gateFrontier gs t goals := by
  induction gs with
  | nil => intro t goals i h; exact h
  | cons g gs ih =>
    intro t goals
    have localSubset := fixMonoWire_effective_subset k value g (mono g List.mem_cons_self)
    have sm := backStep_smallerInputs (fixMonoWire k value g) g t
      (gateFrontier gs (t + 1) goals) localSubset
    by_cases overwrite : k = t
    · simpa only [fixInitialWire, overwrite, ↓reduceIte, gateFrontier] using sm
    · simp only [fixInitialWire, overwrite, ↓reduceIte, gateFrontier]
      apply Finset.Subset.trans _ (backStep_smallerInputs _ _ _ _ localSubset)
      exact backStep_mono (fixMonoWire k value g) t
        (ih (fun a hm => mono a (List.mem_cons_of_mem _ hm)) (t + 1) goals)

lemma gateFrontier_unwritten_output (gs : List Gate) (o : Nat) :
    ∀ t, o < t ∨ t + gs.length ≤ o → gateFrontier gs t {o} = {o} := by
  induction gs with
  | nil => intro t _; rfl
  | cons g gs ih =>
    intro t outside
    simp only [List.length_cons] at outside
    have next : o < t + 1 ∨ t + 1 + gs.length ≤ o := by omega
    have ne : t ≠ o := by omega
    simp [gateFrontier, ih (t + 1) next, backStep, ne]

lemma twoPin_may_fix (gs : List Gate) (t o p q : Nat) (different : p ≠ q)
    (present : p ∈ gateFrontier gs t {o} ∧ q ∈ gateFrontier gs t {o}) :
    o ≠ q ∨ t ≤ q ∧ q < t + gs.length := by
  by_cases eq : o = q
  · by_contra h
    have outside : o < t ∨ t + gs.length ≤ o := by omega
    have pin := present.1
    rw [gateFrontier_unwritten_output gs o t outside] at pin
    exact different ((Finset.mem_singleton.mp pin).trans eq)
  · exact Or.inl eq

def aliasHead (source dest : Nat) : List Gate → List Gate
  | [] => []
  | g :: gs => wireAlias source dest g :: gs

lemma aliasHead_length (source dest : Nat) (gs : List Gate) :
    (aliasHead source dest gs).length = gs.length := by cases gs <;> rfl

lemma aliasHead_mono (source dest : Nat) (gs : List Gate) (mono : ∀ g ∈ gs, MonoGate g) :
    ∀ g ∈ aliasHead source dest gs, MonoGate g := by
  cases gs with
  | nil => simp [aliasHead]
  | cons g gs =>
    intro h hm
    simp only [aliasHead, List.mem_cons] at hm
    rcases hm with rfl | rest
    · exact wireAlias_mono source dest g (mono g List.mem_cons_self)
    · exact mono h (List.mem_cons_of_mem _ rest)

lemma aliasHead_run (source dest : Nat) (gs : List Gate) (t o : Nat) (nonempty : gs ≠ [])
    (unused : source ∉ gateFrontier gs.tail (t + 1) {o}) (x : Nat → Bool) :
    phaseRun (aliasHead source dest gs) t x o =
      phaseRun gs t (Function.update x source (x dest)) o := by
  cases gs with
  | nil => exact (nonempty rfl).elim
  | cons g gs => exact wireAlias_head_run source dest g gs t o unused x

lemma fixInitialWire_tail_subset (k : Nat) (value : Bool) (gs : List Gate)
    (mono : ∀ g ∈ gs, MonoGate g) (t : Nat) (goals : Finset Nat) :
    gateFrontier (fixInitialWire k value t gs).tail (t + 1) goals ⊆
      gateFrontier gs.tail (t + 1) goals := by
  cases gs with
  | nil => intro i hm; exact hm
  | cons g gs =>
    by_cases e : k = t
    · simp [fixInitialWire, e]
    · simpa only [fixInitialWire, e, ↓reduceIte, List.tail_cons] using
        fixInitialWire_frontier_subset k value gs (fun h hm => mono h (List.mem_cons_of_mem _ hm)) (t + 1) goals

def adjustPhase (Q : Finset Nat) (wire : Nat) (sign : Bool) : Finset Nat :=
  if sign then insert wire Q else Q.erase wire

lemma adjustPhase_value (Q : Finset Nat) (wire : Nat) (sign : Bool) (x : Nat → Bool) :
    phase (adjustPhase Q wire sign) x =
      Function.update (phase Q x) wire (phaseBit sign (x wire)) := by
  funext i
  by_cases e : i = wire
  · subst i
    cases sign <;> simp [adjustPhase, phase]
  · cases sign <;> simp [adjustPhase, phase, e]

lemma collapse_tied_circuit (gs : List Gate) (t o shared fresh : Nat) (Q : Finset Nat) (init : Bool)
    (mono : ∀ g ∈ gs, MonoGate g) (different : shared ≠ fresh) (nonempty : gs ≠ [])
    (present : shared ∈ gateFrontier gs t {o} ∧ fresh ∈ gateFrontier gs t {o})
    (unique : (formulaWires (backwardFormula gs t o)).Nodup)
    (unused : fresh ∉ gateFrontier gs.tail (t + 1) {o})
    (increasing : ∀ x, Rises (fun z =>
      phaseRun gs t (phase Q (setFormulaPins x shared fresh (phaseBit init z) (phaseBit init z))) o)) :
    ∃ P ds, ds.length = gs.length ∧ (∀ g ∈ ds, MonoGate g) ∧
      ∀ x, phaseRun gs t (phase Q (setFormulaPins x shared fresh (x shared) (x shared))) o =
        phaseRun ds t (phase P x) o := by
  by_cases same : decide (shared ∈ Q) = decide (fresh ∈ Q)
  · refine ⟨Q, aliasHead fresh shared gs, aliasHead_length _ _ _,
      aliasHead_mono _ _ _ mono, fun x => ?_⟩
    rw [aliasHead_run fresh shared gs t o nonempty unused, phase_setFormulaPins, ← same]
    have unchanged : Function.update (phase Q x) shared (phase Q x shared) = phase Q x := by
      funext i
      by_cases e : i = shared <;> simp [e]
    change phaseRun gs t (Function.update (Function.update (phase Q x) shared (phase Q x shared))
      fresh (phase Q x shared)) o = _
    rw [unchanged]
  · by_cases pos : decide (shared ∈ Q) = init
    · have neg : decide (fresh ∈ Q) ≠ init := fun e => same (pos.trans e.symm)
      obtain ⟨fixed, works⟩ := phaseRun_untie_opposite gs t o shared fresh Q init mono different
        present unique pos neg increasing
      refine ⟨adjustPhase Q shared init, fixInitialWire fresh fixed t gs, fixInitialWire_length _ _ _ _,
        fixInitialWire_allowed _ _ _ mono t, fun x => ?_⟩
      rw [works x (x shared), fixInitialWire_run fresh fixed gs o mono _ _
        (twoPin_may_fix gs t o shared fresh different present), adjustPhase_value]
      rfl
    · have positive : decide (fresh ∈ Q) = init := by
        have ss := pos
        cases s : decide (shared ∈ Q) <;> cases f : decide (fresh ∈ Q) <;> cases init <;> simp_all
      have swapped : ∀ x, Rises (fun z =>
          phaseRun gs t (phase Q (setFormulaPins x fresh shared (phaseBit init z) (phaseBit init z))) o) := by
        intro x
        simpa only [setFormulaPins_swap x shared fresh _ _ different] using increasing x
      obtain ⟨fixed, works⟩ := phaseRun_untie_opposite gs t o fresh shared Q init mono different.symm
        present.symm unique positive pos swapped
      let edited := fixInitialWire shared fixed t gs
      have len : edited.length = gs.length := fixInitialWire_length _ _ _ _
      have remains : edited ≠ [] := by
        intro e
        rw [e, List.length_nil] at len
        exact nonempty (List.length_eq_zero_iff.mp len.symm)
      have safe : fresh ∉ gateFrontier edited.tail (t + 1) {o} := fun h =>
        unused (fixInitialWire_tail_subset shared fixed gs mono t {o} h)
      have allMono : ∀ g ∈ edited, MonoGate g := fixInitialWire_allowed _ _ _ mono t
      refine ⟨adjustPhase Q shared init, aliasHead fresh shared edited, (aliasHead_length _ _ _).trans len,
        aliasHead_mono _ _ _ allMono, fun x => ?_⟩
      rw [setFormulaPins_swap x shared fresh _ _ different, works x (x shared),
        aliasHead_run fresh shared edited t o remains safe]
      unfold edited
      rw [fixInitialWire_run shared fixed gs o mono _ _
        (twoPin_may_fix gs t o fresh shared different.symm present.symm), adjustPhase_value]
      apply congrArg (fun state => phaseRun gs t state o)
      funext i
      simp only [setFormulaPins, Function.update_self]
      by_cases e : i = shared
      · subst i
        simp
      · by_cases f : i = fresh
        · subst i
          simp [e]
        · simp [e, f]

lemma wireAlias_tied_run (g : Gate) (gs : List Gate) (t o shared fresh : Nat)
    (different : shared ≠ fresh) (unused : fresh ∉ gateFrontier gs (t + 1) {o})
    (unusedGate : fresh ∉ effectiveInputs g) (x : Nat → Bool) :
    phaseRun (wireAlias shared fresh g :: gs) t (setFormulaPins x shared fresh (x shared) (x shared)) o =
      phaseRun (g :: gs) t x o := by
  let tied := setFormulaPins x shared fresh (x shared) (x shared)
  have freshVal : tied fresh = x shared := by simp [tied, setFormulaPins]
  have resets : Function.update tied shared (tied fresh) = tied := by
    funext i
    by_cases e : i = shared
    · subst i
      simp [tied, setFormulaPins, different]
    · simp [e]
  have aside (i : Nat) (h : i ≠ fresh) : tied i = x i := by
    by_cases e : i = shared
    · subst i
      simp [tied, setFormulaPins, different]
    · simp [tied, setFormulaPins, h]
  simp only [phaseRun, wireAlias_eval]
  change phaseRun gs (t + 1) (Function.update tied t
    (g.op.eval (g.inputs.map (Function.update tied shared (tied fresh))))) o = _
  rw [resets]
  have gateEq : g.op.eval (g.inputs.map tied) = g.op.eval (g.inputs.map x) := by
    rw [evalEffective g tied, evalEffective g x]
    congr 1
    exact List.map_congr_left (fun i hi => aside i (fun e => unusedGate (e ▸ hi)))
  rw [gateEq]
  apply gateFrontier_agree gs (t + 1) {o} _ _ _ o (by simp)
  intro i hi
  by_cases e : i = t
  · subst i
    simp
  · simp only [Function.update_of_ne e]
    exact aside i (fun eq => unused (eq ▸ hi))

lemma overlap_to_monotone {n : Nat} (pre : List Gate) (g : Gate) (gs : List Gate) (o shared fresh : Nat)
    (preFan : ∀ h ∈ pre, Fan h) (postFan : ∀ h ∈ g :: gs, Fan h)
    (increasing : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
      phaseRun (pre ++ g :: gs) n (inputValues x) o = true →
      phaseRun (pre ++ g :: gs) n (inputValues y) o = true)
    (different : shared ≠ fresh) :
    let t := n + pre.length
    let B := gateFrontier (g :: gs) t {o}
    t ∈ gateFrontier gs (t + 1) {o} →
    shared ∈ (gateFrontier gs (t + 1) {o}).erase t ∩ (effectiveInputs g).toFinset →
    (backTrace (g :: gs) t o).2.sum ≤ 1 →
    fresh ∉ B → fresh ∉ gateFrontier gs (t + 1) {o} → fresh ∉ effectiveInputs g →
    (gateFrontier pre n B).card = B.card + supportBudget pre →
    gateFrontier pre n B ⊆ Finset.range n →
    ∃ R cs, cs.length = (pre ++ g :: gs).length ∧ (∀ h ∈ cs, MonoGate h) ∧
      ∀ x, phaseRun (pre ++ g :: gs) n x o = phaseRun cs n (phase R x) o := by
  dsimp only
  intro reads overlap budget freshB freshTail freshGate preTight actual
  let t := n + pre.length
  let B := gateFrontier (g :: gs) t {o}
  let H := fun x => phaseRun (g :: gs) t x o
  let split := wireAlias shared fresh g :: gs
  have hdep : Depends H B := by
    intro x y h
    exact gateFrontier_agree (g :: gs) t {o} x y h o (by simp)
  have extended := wireAlias_split_frontier g gs t o shared fresh reads overlap
  have tight := wireAlias_split_tight g gs t o shared fresh postFan reads overlap budget freshB
  have splitFan : ∀ h ∈ split, Fan h := by
    intro h hm
    rcases List.mem_cons.mp hm with rfl | tail
    · exact wireAlias_fan shared fresh g (postFan g List.mem_cons_self)
    · exact postFan h (List.mem_cons_of_mem _ tail)
  have uniqueSplit : (formulaWires (backwardFormula split t o)).Nodup := by
    apply backwardFormula_nodup split o splitFan t
    have count := backTrace_budget split o splitFan t
    rw [← gateFrontier_singleton] at count
    have exactCap : (gateFrontier split t {o}).card = 1 + supportBudget split := by
      simpa only [Finset.card_singleton, split] using tight
    omega
  have belongs : shared ∈ B := by
    change shared ∈ backStep g t (gateFrontier gs (t + 1) {o})
    rw [backStep, ite_eq_left reads]
    exact Finset.mem_union_left _ (Finset.mem_inter.mp overlap).1
  obtain ⟨Q, norm, normLen, mono, support, tail, wires, run⟩ :=
    gateFrontier_normalize split splitFan t {o} ∅ tight
  have normValue (x : Nat → Bool) :
      H x = phaseRun norm t (phase Q (setFormulaPins x shared fresh (x shared) (x shared))) o := by
    have eq := run (setFormulaPins x shared fresh (x shared) (x shared)) o (by simp)
    simpa [phase, phaseBit, split, H, wireAlias_tied_run g gs t o shared fresh different freshTail freshGate x]
      using eq
  have otherPins : shared ∈ gateFrontier norm t {o} ∧ fresh ∈ gateFrontier norm t {o} := by
    rw [support, extended]
    exact ⟨Finset.mem_insert_of_mem belongs, Finset.mem_insert_self _ _⟩
  have unique : (formulaWires (backwardFormula norm t o)).Nodup := by
    rw [wires o (by simp)]
    exact uniqueSplit
  have normUnused : fresh ∉ gateFrontier norm.tail (t + 1) {o} := by
    rw [tail]
    exact freshTail
  have nonempty : norm ≠ [] := by
    intro eq
    simp [eq, split] at normLen
  have liftMono : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
      H (phaseRun pre n (inputValues x)) = true → H (phaseRun pre n (inputValues y)) = true := by
    simpa only [phaseRun_append] using increasing
  let init := phaseRun pre n (inputValues (fun _ : Fin n => false)) shared
  have rise := gateFrontier_signal_rises pre preFan B shared belongs preTight actual H hdep liftMono
  have normalized (x : Nat → Bool) (v : Bool) :
      H (Function.update x shared v) = phaseRun norm t (phase Q (setFormulaPins x shared fresh v v)) o := by
    rw [normValue (Function.update x shared v)]
    simp [setFormulaPins, Function.update_idem]
  have normRise : ∀ x, Rises (fun z => phaseRun norm t
      (phase Q (setFormulaPins x shared fresh (phaseBit init z) (phaseBit init z))) o) := by
    intro x
    simpa only [normalized] using rise x
  obtain ⟨P, out, outLen, outMono, outRun⟩ :=
    collapse_tied_circuit norm t o shared fresh Q init mono different nonempty otherPins unique normUnused normRise
  have sem (x : Nat → Bool) : H x = phaseRun out t (phase P x) o :=
    (normValue x).trans (outRun x)
  have outDep : Depends (fun x => phaseRun out t x o) B := phase_depends hdep sem
  obtain ⟨R, front, frontLen, frontMono, _, _, _, frontRun⟩ :=
    gateFrontier_normalize pre preFan n B P preTight
  refine ⟨R, front ++ out, ?_, ?_, ?_⟩
  · simp [frontLen, outLen, normLen, split]
  · intro h hm
    exact (List.mem_append.mp hm).elim (frontMono h) (outMono h)
  · intro x
    rw [phaseRun_append, phaseRun_append, frontLen]
    change H (phaseRun pre n x) = phaseRun out t (phaseRun front n (phase R x)) o
    rw [sem]
    exact outDep _ _ (frontRun x)

lemma supportBudget_append (pre post : List Gate) :
    supportBudget (pre ++ post) = supportBudget pre + supportBudget post := by
  simp [supportBudget, List.filter_append]

lemma firstBackLoss (gs : List Gate) (o : Nat) (fan : ∀ a ∈ gs, Fan a) :
    ∀ start, 0 < (backTrace gs start o).2.sum →
      ∃ pre g post, gs = pre ++ g :: post ∧
        let t := start + pre.length
        let D := gateFrontier post (t + 1) {o}
        let B := gateFrontier (g :: post) t {o}
        (backStep g t D).card < D.card + (if isNot g.op then 0 else 1) ∧
          (gateFrontier pre start B).card = B.card + supportBudget pre := by
  induction gs with
  | nil => intro start loss; simp [backTrace] at loss
  | cons a gs ih =>
    intro start loss
    let D := gateFrontier gs (start + 1) {o}
    let gain := if isNot a.op then 0 else 1
    have ha := fan a List.mem_cons_self
    have rest : ∀ g ∈ gs, Fan g := fun h hm => fan h (List.mem_cons_of_mem _ hm)
    have eq : D = (backTrace gs (start + 1) o).1 := gateFrontier_singleton gs o (start + 1)
    simp only [backTrace, List.sum_cons] at loss
    rw [← eq] at loss
    change 0 < D.card + gain - (backStep a start D).card + (backTrace gs (start + 1) o).2.sum at loss
    by_cases here : (backStep a start D).card < D.card + gain
    · exact ⟨[], a, gs, rfl, by simpa [D, gain, gateFrontier, supportBudget] using here⟩
    · have firstTight : (backStep a start D).card = D.card + gain := by
        have upper := backStep_bound a start D ha
        change (backStep a start D).card ≤ D.card + gain at upper
        omega
      have later : 0 < (backTrace gs (start + 1) o).2.sum := by omega
      obtain ⟨pre, g, post, halves, selected, tight⟩ := ih rest (start + 1) later
      let t := start + 1 + pre.length
      let B := gateFrontier (g :: post) t {o}
      have scope : D = gateFrontier pre (start + 1) B := by
        change gateFrontier gs (start + 1) {o} = _
        rw [halves, gateFrontier_append]
      refine ⟨a :: pre, g, post, by simp [halves], ?_⟩
      dsimp only
      rw [List.length_cons, show start + (pre.length + 1) = t by dsimp [t]; omega]
      refine ⟨selected, ?_⟩
      change (backStep a start (gateFrontier pre (start + 1) B)).card = B.card + supportBudget (a :: pre)
      change (gateFrontier pre (start + 1) B).card = B.card + supportBudget pre at tight
      rw [← scope, firstTight, scope, tight, supportBudget_cons]
      exact Nat.add_assoc _ _ _

lemma gateFrontier_required {n : Nat} (gs : List Gate) (o : Nat)
    (F : (Fin n → Bool) → Bool)
    (eval : ∀ x, phaseRun gs n (inputValues x) o = F x)
    (essential : ∀ i : Fin n, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧ F x ≠ F y) :
    Finset.range n ⊆ gateFrontier gs n {o} := by
  intro i hi
  let D := gateFrontier gs n {o}
  let j : Fin n := ⟨i, Finset.mem_range.mp hi⟩
  change i ∈ D
  by_contra absent
  obtain ⟨x, y, same, diff⟩ := essential j
  have onSupport : AgreeOn D (inputValues x) (inputValues y) := by
    intro k hk
    refine inputValues_same x y j same k (fun e => ?_)
    have eq : k = i := e
    exact absent (eq ▸ hk)
  have eq := gateFrontier_agree gs n {o} _ _ onSupport o (by simp)
  rw [eval x, eval y] at eq
  exact diff eq

lemma firstBackLoss_shape {n : Nat} (gs : List Gate) (o : Nat) (fan : ∀ h ∈ gs, Fan h)
    (budget : supportBudget gs ≤ n) (requires : Finset.range n ⊆ gateFrontier gs n {o})
    (loss : 0 < (backTrace gs n o).2.sum) :
    ∃ pre g post, gs = pre ++ g :: post ∧
      let t := n + pre.length
      let D := gateFrontier post (t + 1) {o}
      let B := gateFrontier (g :: post) t {o}
      (backStep g t D).card < D.card + (if isNot g.op then 0 else 1) ∧
      (gateFrontier pre n B).card = B.card + supportBudget pre ∧
      gateFrontier pre n B = Finset.range n ∧
      (backTrace (g :: post) t o).2.sum = 1 := by
  obtain ⟨pre, g, post, halves, bad, preTight⟩ := firstBackLoss gs o fan n loss
  let t := n + pre.length
  let B := gateFrontier (g :: post) t {o}
  have trace := backTrace_budget gs o fan n
  rw [← gateFrontier_singleton] at trace
  have bound := Finset.card_le_card requires
  rw [Finset.card_range] at bound
  have globalLoss : (backTrace gs n o).2.sum = 1 := by omega
  have initialExact : gateFrontier gs n {o} = Finset.range n :=
    (Finset.eq_of_subset_of_card_le requires (by rw [Finset.card_range]; omega)).symm
  have initial : gateFrontier pre n B = gateFrontier gs n {o} := by
    rw [halves, gateFrontier_append]
  have tails : ∀ a ∈ g :: post, Fan a := fun a ha => fan a (by rw [halves]; exact List.mem_append_right _ ha)
  have last := backTrace_budget (g :: post) o tails t
  rw [← gateFrontier_singleton] at last
  have combined : supportBudget gs = supportBudget pre + supportBudget (g :: post) := by
    rw [halves, supportBudget_append]
  refine ⟨pre, g, post, halves, bad, preTight, initial.trans initialExact, ?_⟩
  change (backTrace (g :: post) t o).2.sum = 1
  have scopedCount : B.card + (backTrace (g :: post) t o).2.sum = 1 + supportBudget (g :: post) := by
    simpa only [Finset.card_singleton] using last
  have total : (B.card + supportBudget pre) + 1 =
      1 + (supportBudget pre + supportBudget (g :: post)) := by
    rw [← preTight, initial, ← combined]
    rw [globalLoss] at trace
    exact trace
  omega

lemma oneBackLoss_noOverlap (pre : List Gate) (g : Gate) (post : List Gate) (n o : Nat)
    (preFan : ∀ a ∈ pre, Fan a) (postFan : ∀ a ∈ post, Fan a) :
    let t := n + pre.length
    let D := gateFrontier post (t + 1) {o}
    let B := gateFrontier (g :: post) t {o}
    (backStep g t D).card < D.card + (if isNot g.op then 0 else 1) →
    (backTrace (g :: post) t o).2.sum = 1 →
    (gateFrontier pre n B).card = B.card + supportBudget pre →
    (t ∈ D → Disjoint (D.erase t) (effectiveInputs g).toFinset) →
    NoOverlap (pre ++ g :: post) n {o} := by
  dsimp only
  intro distinct one exactHead clean
  let t := n + pre.length
  let D := gateFrontier post (t + 1) {o}
  let B := gateFrontier (g :: post) t {o}
  have tailLoss : (backTrace post (t + 1) o).2.sum = 0 := by
    change (backStep g t D).card < D.card + (if isNot g.op then 0 else 1) at distinct
    change (backTrace (g :: post) t o).2.sum = 1 at one
    simp only [backTrace, List.sum_cons] at one
    rw [← gateFrontier_singleton] at one
    change D.card + (if isNot g.op then 0 else 1) - (backStep g t D).card +
      (backTrace post (t + 1) o).2.sum = 1 at one
    omega
  have count := backTrace_budget post o postFan (t + 1)
  rw [← gateFrontier_singleton, tailLoss, Nat.add_zero] at count
  apply noOverlap_append pre (g :: post) n {o}
  · exact gateFrontier_tight_noOverlap pre preFan n B exactHead
  · exact ⟨gateFrontier_tight_noOverlap post postFan (t + 1) {o} count, clean⟩

lemma phaseAdjacent {n : Nat} (gs : List Gate) (o : Nat) (fan : ∀ g ∈ gs, Fan g)
    (budget : supportBudget gs ≤ n)
    (requires : Finset.range n ⊆ gateFrontier gs n {o})
    (increasing : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
      phaseRun gs n (inputValues x) o = true → phaseRun gs n (inputValues y) o = true) :
    ∃ Q cs, cs.length = gs.length ∧ (∀ g ∈ cs, MonoGate g) ∧
      ∀ x, phaseRun gs n x o = phaseRun cs n (phase Q x) o := by
  have direct (clean : NoOverlap gs n {o}) :
      ∃ Q cs, cs.length = gs.length ∧ (∀ g ∈ cs, MonoGate g) ∧
        ∀ x, phaseRun gs n x o = phaseRun cs n (phase Q x) o := by
    obtain ⟨Q, cs, len, mono, _, _, _, run⟩ := gateFrontier_normalize_disjoint gs fan n {o} ∅ clean
    exact ⟨Q, cs, len, mono, fun x => by simpa [phase, phaseBit] using run x o (by simp)⟩
  by_cases exactSupport : (backTrace gs n o).2.sum = 0
  · have account := backTrace_budget gs o fan n
    rw [← gateFrontier_singleton, exactSupport, Nat.add_zero] at account
    exact direct (gateFrontier_tight_noOverlap gs fan n {o} account)
  · obtain ⟨pre, g, post, cut, bad, preTight, preInputs, loss⟩ :=
      firstBackLoss_shape gs o fan budget requires (Nat.pos_of_ne_zero exactSupport)
    let t := n + pre.length
    let D := gateFrontier post (t + 1) {o}
    let B := gateFrontier (g :: post) t {o}
    have preFan : ∀ a ∈ pre, Fan a := fun a ha => fan a (by rw [cut]; exact List.mem_append_left _ ha)
    have postFan : ∀ a ∈ g :: post, Fan a := fun a ha => fan a (by rw [cut]; exact List.mem_append_right _ ha)
    by_cases clean : t ∈ D → Disjoint (D.erase t) (effectiveInputs g).toFinset
    · apply direct
      rw [cut]
      exact oneBackLoss_noOverlap pre g post n o preFan
        (fun a ha => postFan a (List.mem_cons_of_mem _ ha)) bad loss preTight clean
    · have reads : t ∈ D := by
        by_contra absent
        exact clean (fun h => (absent h).elim)
      have overlap : (D.erase t ∩ (effectiveInputs g).toFinset).Nonempty := by
        by_contra empty
        exact clean (fun _ => Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp empty))
      obtain ⟨shared, here⟩ := overlap
      let occupied := (B ∪ D) ∪ (effectiveInputs g).toFinset
      let fresh := occupied.sup id + 1
      have vacant : fresh ∉ occupied := by
        intro hf
        have le : fresh ≤ occupied.sup id := Finset.le_sup (f := id) hf
        dsimp [fresh] at le
        omega
      have different : shared ≠ fresh := fun same => vacant
        (Finset.mem_union_right _ (same ▸ (Finset.mem_inter.mp here).2))
      have unusedB : fresh ∉ B := fun h => vacant
        (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have unusedD : fresh ∉ D := fun h => vacant
        (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have unusedGate : fresh ∉ effectiveInputs g := fun h => vacant
        (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      rw [cut] at increasing ⊢
      exact overlap_to_monotone pre g post o shared fresh preFan postFan increasing different
        reads here (by omega) unusedB unusedD unusedGate preTight (by rw [preInputs])

lemma defaultInput {n : Nat} (x : Fin n → Bool) (k : Nat) (outside : n ≤ k) :
    inputValues x k = false := by
  have bound : (List.ofFn x).length ≤ k := by simpa using outside
  simp [inputValues, List.getD_eq_getElem?_getD, List.getElem?_eq_none bound]

lemma inputValues_increasing {n : Nat} (x y : Fin n → Bool)
    (order : ∀ i, x i = true → y i = true) :
    ∀ k, inputValues x k = true → inputValues y k = true := by
  intro k h
  by_cases inside : k < n
  · let i : Fin n := ⟨k, inside⟩
    change inputValues x i.val = true at h
    change inputValues y i.val = true
    rw [inputValues_at] at h ⊢
    exact order i h
  · simp [defaultInput x k (Nat.le_of_not_gt inside)] at h

lemma monoAdjacentN {n : Nat} (positiveN : 0 < n) (gs : List Gate) (o : Nat) (F : (Fin n → Bool) → Bool)
    (fan : ∀ g ∈ gs, Fan g) (budget : supportBudget gs ≤ n)
    (eval : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = F x)
    (rises : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ j, j ≠ i → x j = y j) ∧
      x i = false ∧ y i = true ∧ F x = false ∧ F y = true)
    (increasing : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → F x = true → F y = true) :
    ∃ cs : List Gate, cs.length = gs.length ∧ (∀ g ∈ cs, MonoGate g) ∧
      ∀ x : Fin n → Bool, (Circuit.mk cs o).eval (List.ofFn x) = F x := by
  let D := gateFrontier gs n {o}
  have orig (x : Fin n → Bool) : phaseRun gs n (inputValues x) o = F x :=
    (evalInputValues gs o x).symm.trans (eval x)
  have required : Finset.range n ⊆ D := by
    apply gateFrontier_required gs o F orig
    intro i
    obtain ⟨x, y, eq, _, _, hx, hy⟩ := rises i
    exact ⟨x, y, eq, by simp [hx, hy]⟩
  have caps : D.card ≤ n + 1 := by
    have bound := gateFrontier_bound gs fan n {o}
    simp only [Finset.card_singleton] at bound
    change D.card ≤ 1 + supportBudget gs at bound
    omega
  have premise : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
      phaseRun gs n (inputValues x) o = true → phaseRun gs n (inputValues y) o = true := by
    simpa only [orig] using increasing
  obtain ⟨Q, cs, len, mono, same⟩ := phaseAdjacent gs o fan budget required premise
  have noNeg (i : Fin n) : i.val ∉ Q := by
    intro neg
    obtain ⟨x, y, eq, _, yi, hx, hy⟩ := rises i
    have reverse : ∀ j, phase Q (inputValues y) j = true → phase Q (inputValues x) j = true := by
      intro j hj
      by_cases e : j = i.val
      · subst j
        simp [phase, phaseBit, neg, inputValues_at, yi] at hj
      · simpa [phase, inputValues_same x y i eq j e] using hj
    have yp : phaseRun cs n (phase Q (inputValues y)) o = true := by
      rw [← same, orig, hy]
    have xp := monoPhaseRun cs mono n (phase Q (inputValues y)) (phase Q (inputValues x)) o reverse yp
    rw [← same, orig, hx] at xp
    contradiction
  have forInput (x : Fin n → Bool) (j : Nat) (inside : j < n) :
      phase Q (inputValues x) j = inputValues x j :=
    by have no := noNeg ⟨j, inside⟩; simp [phase, phaseBit, no]
  have before : Depends (fun x => phaseRun gs n x o) D :=
    fun x y h => gateFrontier_agree gs n {o} x y h o (by simp)
  have after : Depends (fun x => phaseRun cs n x o) D := phase_depends before same
  by_cases outside : (D \ Finset.range n).Nonempty
  · obtain ⟨k, member⟩ := outside
    obtain ⟨inD, beyond⟩ := Finset.mem_sdiff.mp member
    have large : n ≤ k := Nat.le_of_not_gt (fun h => beyond (Finset.mem_range.mpr h))
    have cover : D = insert k (Finset.range n) := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨inD, required⟩
      · simpa [Finset.card_insert_of_notMem beyond] using caps
    let bit := phaseBit (decide (k ∈ Q)) false
    have valid : o ≠ k ∨ n ≤ k ∧ k < n + cs.length := by
      by_cases atK : o = k
      · right
        refine ⟨large, ?_⟩
        by_contra unwritten
        have out : n + gs.length ≤ o := by omega
        have zero : 0 ∈ D := required (Finset.mem_range.mpr positiveN)
        change 0 ∈ gateFrontier gs n {o} at zero
        rw [gateFrontier_unwritten_output gs o n (Or.inr out)] at zero
        have zv := Finset.mem_singleton.mp zero
        omega
      · exact Or.inl atK
    refine ⟨fixInitialWire k bit n cs, (fixInitialWire_length k bit cs n).trans len,
      fixInitialWire_allowed k bit cs mono n, fun x => ?_⟩
    rw [evalInputValues, fixInitialWire_run k bit cs o mono n (inputValues x) valid]
    have agree : AgreeOn D (Function.update (inputValues x) k bit) (phase Q (inputValues x)) := by
      intro j hj
      rw [cover] at hj
      rcases Finset.mem_insert.mp hj with sameWire | hj
      · subst j
        simp [phase, defaultInput x k large, bit]
      · have inside := Finset.mem_range.mp hj
        have ne : j ≠ k := by omega
        rw [Function.update_of_ne ne, forInput x j inside]
    exact (after _ _ agree).trans ((same (inputValues x)).symm.trans (orig x))
  · refine ⟨cs, len, mono, fun x => ?_⟩
    rw [evalInputValues]
    have agree : AgreeOn D (inputValues x) (phase Q (inputValues x)) := by
      intro i hi
      have inside : i ∈ Finset.range n := by
        by_contra no
        exact outside ⟨i, Finset.mem_sdiff.mpr ⟨hi, no⟩⟩
      exact (forInput x i (Finset.mem_range.mp inside)).symm
    exact (after _ _ agree).trans ((same (inputValues x)).symm.trans (orig x))

lemma increasing_of_witness {n : Nat} (F : (Fin n → Bool) → Bool) (C : Circuit)
    (monotone : PEqualNP.MetaComplexity.Monotone2 C)
    (eval : ∀ x, C.eval (List.ofFn x) = F x) :
    ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → F x = true → F y = true := by
  obtain ⟨gs, o⟩ := C
  have mono : ∀ g ∈ gs, MonoGate g := by
    intro g hg
    simpa [MonoGate, Set.mem_insert_iff, Set.mem_singleton_iff] using monotone g hg
  have run (x : Fin n → Bool) : phaseRun gs n (inputValues x) o = F x :=
    (evalInputValues gs o x).symm.trans (eval x)
  intro x y le h
  rw [← run x] at h
  rw [← run y]
  exact monoPhaseRun gs mono n _ _ o (inputValues_increasing x y le) h

def fixInitialWires (t : Nat) : List (Nat × Bool) → List Gate → List Gate
  | [], gs => gs
  | (k, value) :: pins, gs =>
    fixInitialWire k value t (fixInitialWires t pins gs)

lemma fixInitialWires_length (t : Nat) (pins : List (Nat × Bool)) (gs : List Gate) :
    (fixInitialWires t pins gs).length = gs.length := by
  induction pins with
  | nil => rfl
  | cons p pins ih =>
    obtain ⟨k, value⟩ := p
    exact (fixInitialWire_length k value (fixInitialWires t pins gs) t).trans ih

lemma fixInitialWires_allowed (t : Nat) (pins : List (Nat × Bool)) (gs : List Gate)
    (mono : ∀ g ∈ gs, MonoGate g) : ∀ g ∈ fixInitialWires t pins gs, MonoGate g := by
  induction pins with
  | nil => exact mono
  | cons p pins ih =>
    obtain ⟨k, value⟩ := p
    exact fixInitialWire_allowed k value (fixInitialWires t pins gs) ih t

lemma fixInitialWires_run (t o : Nat) (pins : List (Nat × Bool)) (gs : List Gate)
    (mono : ∀ g ∈ gs, MonoGate g)
    (eligible : ∀ p ∈ pins, o ≠ p.1 ∨ t ≤ p.1 ∧ p.1 < t + gs.length) :
    ∀ x, phaseRun (fixInitialWires t pins gs) t x o =
      phaseRun gs t (pins.foldl (fun y p => Function.update y p.1 p.2) x) o := by
  induction pins with
  | nil => intro x; rfl
  | cons p pins ih =>
    intro x
    obtain ⟨k, value⟩ := p
    let rest := fixInitialWires t pins gs
    have ok := eligible (k, value) List.mem_cons_self
    have restMono := fixInitialWires_allowed t pins gs mono
    have updated : o ≠ k ∨ t ≤ k ∧ k < t + rest.length := by
      simpa only [rest, fixInitialWires_length] using ok
    change phaseRun (fixInitialWire k value t rest) t x o = _
    rw [fixInitialWire_run k value rest o restMono t x updated]
    exact ih (fun p hp => eligible p (List.mem_cons_of_mem _ hp)) (Function.update x k value)

def previousGate (t fallback : Nat) (g : Gate) : Gate :=
  ⟨g.op, (effectiveInputs g).map fun i => if i < t then i else fallback⟩

def previousGates (fallback : Nat) : Nat → List Gate → List Gate
  | _, [] => []
  | t, g :: gs => previousGate t fallback g :: previousGates fallback (t + 1) gs

lemma previousGates_length (fallback : Nat) (gs : List Gate) :
    ∀ t, (previousGates fallback t gs).length = gs.length := by
  induction gs with
  | nil => intro t; rfl
  | cons g gs ih => intro t; simp [previousGates, ih]

lemma previousGates_operations (fallback : Nat) (gs : List Gate) :
    ∀ t, (previousGates fallback t gs).map Gate.op = gs.map Gate.op := by
  induction gs with
  | nil => intro t; rfl
  | cons g gs ih => intro t; simp [previousGates, previousGate, ih]

def EarlierOrDefault (fallback : Nat) : Nat → List Gate → Prop
  | _, [] => True
  | t, g :: gs => (∀ i ∈ g.inputs, i < t ∨ i = fallback) ∧ EarlierOrDefault fallback (t + 1) gs

lemma previousGates_wires (fallback : Nat) (gs : List Gate) :
    ∀ t, EarlierOrDefault fallback t (previousGates fallback t gs) := by
  induction gs with
  | nil => intro t; exact trivial
  | cons g gs ih =>
    intro t
    refine ⟨?_, ih (t + 1)⟩
    intro i hi
    change i ∈ (effectiveInputs g).map (fun j => if j < t then j else fallback) at hi
    obtain ⟨j, _, e⟩ := List.mem_map.mp hi
    by_cases before : j < t
    · simp [before] at e
      exact Or.inl (e ▸ before)
    · exact Or.inr (by simpa [before] using e.symm)

lemma previousGates_fan (fallback : Nat) (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t, ∀ g ∈ previousGates fallback t gs, Fan g := by
  induction gs with
  | nil => simp [previousGates]
  | cons g gs ih =>
    intro t h hm
    simp only [previousGates, List.mem_cons] at hm
    rcases hm with rfl | inRest
    · have hg := fan g List.mem_cons_self
      exact ⟨hg.1, by simpa [previousGate] using effectiveInputs_atMostTwo g hg⟩
    · exact ih (fun a ha => fan a (List.mem_cons_of_mem _ ha)) (t + 1) h inRest

lemma previousGate_eval (t fallback : Nat) (g : Gate) (x : Nat → Bool)
    (future : ∀ i, t ≤ i → x i = false) (outside : t ≤ fallback) :
    (previousGate t fallback g).op.eval ((previousGate t fallback g).inputs.map x) =
      g.op.eval (g.inputs.map x) := by
  rw [evalEffective g x]
  simp only [previousGate, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  by_cases usable : i < t
  · simp [usable]
  · simp [usable, future fallback outside, future i (Nat.le_of_not_gt usable)]

lemma previousGates_run (fallback : Nat) (gs : List Gate) :
    ∀ t, t + gs.length ≤ fallback → ∀ x : Nat → Bool, (∀ i, t ≤ i → x i = false) →
      phaseRun (previousGates fallback t gs) t x = phaseRun gs t x := by
  induction gs with
  | nil => intro t away x h; rfl
  | cons g gs ih =>
    intro t away x h
    simp only [previousGates, phaseRun]
    simp only [List.length_cons] at away
    rw [previousGate_eval t fallback g x h (by omega)]
    apply ih (t + 1) (by omega)
    intro i hi
    have apart : i ≠ t := by omega
    rw [Function.update_of_ne apart]
    exact h i (by omega)

lemma previousGates_circuit {n : Nat} (gs : List Gate) (o : Nat) :
    ∀ x : Fin n → Bool,
      (Circuit.mk (previousGates (n + gs.length) n gs) o).eval (List.ofFn x) =
        (Circuit.mk gs o).eval (List.ofFn x) := by
  intro x
  rw [evalInputValues, evalInputValues, previousGates_run _ _ _ le_rfl _ (defaultInput x)]

def closeWireHole (hole i : Nat) : Nat := if hole < i then i - 1 else i

lemma closeWireHole_injective (hole i j : Nat) (hi : i ≠ hole) (hj : j ≠ hole) :
    closeWireHole hole i = closeWireHole hole j ↔ i = j := by
  by_cases a : hole < i <;> by_cases b : hole < j <;> simp [closeWireHole, a, b] <;> omega

def shiftGate (hole : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (closeWireHole hole)⟩

def HoleAgree (hole : Nat) (x y : Nat → Bool) : Prop :=
  ∀ i, i ≠ hole → x i = y (closeWireHole hole i)

lemma closeWireHole_default (hole : Nat) (x : Nat → Bool)
    (future : ∀ i, hole ≤ i → x i = false) : HoleAgree hole x x := by
  intro i ne
  by_cases hi : hole < i
  · simp [closeWireHole, hi, future i (by omega), future (i - 1) (by omega)]
  · simp [closeWireHole, hi]

lemma phaseRun_deleteHole (hole : Nat) (gs : List Gate)
    (omits : ∀ g ∈ gs, hole ∉ g.inputs) :
    ∀ start, hole < start → ∀ x y, HoleAgree hole x y →
      ∀ o, o ≠ hole →
        phaseRun (gs.map (shiftGate hole)) (start - 1) y (closeWireHole hole o) = phaseRun gs start x o := by
  induction gs with
  | nil => intro start after x y agrees o ne; exact (agrees o ne).symm
  | cons g gs ih =>
    intro start after x y agrees o noOutput
    have noRead := omits g List.mem_cons_self
    have onGate : g.op.eval (g.inputs.map x) =
        (shiftGate hole g).op.eval ((shiftGate hole g).inputs.map y) := by
      simp only [shiftGate, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact agrees i (fun e => noRead (e ▸ hi))
    simp only [List.map_cons, phaseRun]
    have timeIndex : start - 1 + 1 = start + 1 - 1 := by omega
    rw [timeIndex]
    apply ih (fun a hm => omits a (List.mem_cons_of_mem _ hm)) (start + 1) (by omega)
    · intro i ne
      by_cases eq : i = start
      · subst i
        simp [closeWireHole, after, onGate]
      · have different : closeWireHole hole i ≠ start - 1 := by
          rw [← show closeWireHole hole start = start - 1 by simp [closeWireHole, after]]
          exact fun h => eq ((closeWireHole_injective hole i start ne (by omega)).mp h)
        rw [Function.update_of_ne eq, Function.update_of_ne different]
        exact agrees i ne
    · exact noOutput

lemma phaseRun_aliasPast (gs : List Gate) (source dest : Nat) :
    ∀ start, source < start → dest < start →
      ∀ x o, phaseRun (gs.map (wireAlias source dest)) start x (if o = source then dest else o) =
        phaseRun gs start (Function.update x source (x dest)) o := by
  induction gs with
  | nil =>
    intro start pastSrc pastDest x o
    by_cases e : o = source <;> simp [phaseRun, Function.update_apply, e]
  | cons g gs ih =>
    intro start pastSrc pastDest x o
    simp only [List.map_cons, phaseRun, wireAlias_eval]
    rw [ih (start + 1) (by omega) (by omega)]
    apply congrArg (fun state => phaseRun gs (start + 1) state o)
    funext i
    have sourceNe : source ≠ start := by omega
    have destNe : dest ≠ start := by omega
    by_cases src : i = source
    · subst i
      simp [destNe, sourceNe]
    · by_cases cur : i = start
      · subst i
        simp [src, destNe]
      · simp [src, cur]

lemma deletedIdentity_suffix (gs : List Gate) (t source : Nat) (x : Nat → Bool)
    (past : source < t) (future : ∀ i, t ≤ i → x i = false) :
    ∀ o, phaseRun ((gs.map (wireAlias t source)).map (shiftGate t)) t x
        (closeWireHole t (if o = t then source else o)) =
      phaseRun gs (t + 1) (Function.update x t (x source)) o := by
  intro o
  let swapped := gs.map (wireAlias t source)
  have omits : ∀ g ∈ swapped, t ∉ g.inputs := by
    intro h member bad
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp member
    change t ∈ g.inputs.map (fun i => if i = t then source else i) at bad
    obtain ⟨i, _, eq⟩ := List.mem_map.mp bad
    by_cases same : i = t
    · simp [same] at eq
      omega
    · exact same (by simpa [same] using eq)
  have output : (if o = t then source else o) ≠ t := by
    by_cases eq : o = t <;> simp [eq] <;> omega
  have reindex := phaseRun_deleteHole t swapped omits (t + 1) (by omega) x x
    (closeWireHole_default t x future) (if o = t then source else o) output
  simpa [swapped, phaseRun_aliasPast gs t source (t + 1) (by omega) (by omega) x o] using reindex

lemma phaseRun_futureFalse (gs : List Gate) : ∀ t (x : Nat → Bool),
    (∀ i, t ≤ i → x i = false) →
    ∀ i, t + gs.length ≤ i → phaseRun gs t x i = false := by
  induction gs with
  | nil => intro t x future i hi; exact future i (by simpa using hi)
  | cons g gs ih =>
    intro t x h i hi
    simp only [phaseRun]
    have notWritten (j : Nat) (hj : t + 1 ≤ j) :
        Function.update x t (g.op.eval (g.inputs.map x)) j = false := by
      have ne : j ≠ t := by omega
      rw [Function.update_of_ne ne]
      exact h j (by omega)
    apply ih (t + 1) _ notWritten i
    simp only [List.length_cons] at hi
    omega

lemma deletedIdentity_circuit {n : Nat} (pre : List Gate) (g : Gate) (gs : List Gate) (o source : Nat)
    (past : source < n + pre.length)
    (identity : ∀ x : Nat → Bool, (∀ i, n + pre.length ≤ i → x i = false) →
      g.op.eval (g.inputs.map x) = x source) :
    let t := n + pre.length
    let after := (gs.map (wireAlias t source)).map (shiftGate t)
    ∀ x : Fin n → Bool,
      (Circuit.mk (pre ++ after) (closeWireHole t (if o = t then source else o))).eval (List.ofFn x) =
        (Circuit.mk (pre ++ g :: gs) o).eval (List.ofFn x) := by
  dsimp only
  intro x
  simp only [evalInputValues, phaseRun_append]
  let start := phaseRun pre n (inputValues x)
  have future : ∀ i, n + pre.length ≤ i → start i = false :=
    phaseRun_futureFalse pre n (inputValues x) (defaultInput x)
  change phaseRun _ (n + pre.length) start _ = phaseRun (g :: gs) (n + pre.length) start o
  simp only [phaseRun, identity start future]
  exact deletedIdentity_suffix gs (n + pre.length) source start past future o

def fixFanWire (k : Nat) (value : Bool) (g : Gate) : Gate :=
  match g.op with
  | .not =>
    match g.inputs with
    | [] => ⟨.not, []⟩
    | a :: _ => if a = k then ⟨if value then .or else .and, []⟩ else ⟨.not, [a]⟩
  | _ => fixMonoWire k value g

lemma fixFanWire_spec (k : Nat) (value : Bool) (g : Gate) (fan : Fan g) :
    Fan (fixFanWire k value g) ∧ k ∉ (fixFanWire k value g).inputs ∧
      ∀ x : Nat → Bool, (fixFanWire k value g).op.eval ((fixFanWire k value g).inputs.map x) =
        g.op.eval (g.inputs.map (Function.update x k value)) := by
  obtain ⟨ops, len⟩ := fan
  rcases ops with ha | ho | hn
  · have mono : MonoGate g := ⟨Or.inl ha, len⟩
    simp only [fixFanWire, ha]
    refine ⟨monoGate_fan _ (fixMonoWire_allowed k value g mono), ?_,
      fun x => by simpa only [ha] using fixMonoWire_eval k value g mono x⟩
    simp only [fixMonoWire, ha]
    split <;> simp
  · have mono : MonoGate g := ⟨Or.inr ho, len⟩
    simp only [fixFanWire, ho]
    refine ⟨monoGate_fan _ (fixMonoWire_allowed k value g mono), ?_,
      fun x => by simpa only [ho] using fixMonoWire_eval k value g mono x⟩
    simp only [fixMonoWire, ho]
    split <;> simp
  · cases args : g.inputs with
    | nil => simp [fixFanWire, hn, args, Fan, GateOp.eval]
    | cons a rest =>
      by_cases read : a = k
      · cases value <;> simp [fixFanWire, hn, args, read, Fan, GateOp.eval]
      · simp [fixFanWire, hn, args, read, Ne.symm read, Fan, GateOp.eval]

lemma phaseRun_fixPastFan (gs : List Gate) (k : Nat) (value : Bool)
    (fan : ∀ g ∈ gs, Fan g) :
    ∀ start, k < start → ∀ x o, o ≠ k →
      phaseRun (gs.map (fixFanWire k value)) start x o =
        phaseRun gs start (Function.update x k value) o := by
  induction gs with
  | nil => intro start past x o ne; simp [phaseRun, ne]
  | cons g gs ih =>
    intro start past x o ne
    have localEval := (fixFanWire_spec k value g (fan g List.mem_cons_self)).2.2 x
    simp only [List.map_cons, phaseRun, localEval]
    rw [ih (fun a hm => fan a (List.mem_cons_of_mem _ hm)) (start + 1) (by omega) _ o ne]
    apply congrArg (fun state => phaseRun gs (start + 1) state o)
    funext i
    by_cases atK : i = k
    · subst i
      simp [show k ≠ start by omega]
    · by_cases atStart : i = start
      · subst i
        simp [atK]
      · simp [atK, atStart]

lemma deletedConstant_suffix (gs : List Gate) (t : Nat) (value : Bool) (x : Nat → Bool)
    (fan : ∀ g ∈ gs, Fan g) (future : ∀ i, t ≤ i → x i = false) :
    ∀ o, o ≠ t → phaseRun ((gs.map (fixFanWire t value)).map (shiftGate t)) t x (closeWireHole t o) =
      phaseRun gs (t + 1) (Function.update x t value) o := by
  intro o ne
  let fixed := gs.map (fixFanWire t value)
  have excludes : ∀ g ∈ fixed, t ∉ g.inputs := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact (fixFanWire_spec t value a (fan a ha)).2.1
  have reindex := phaseRun_deleteHole t fixed excludes (t + 1) (by omega) x x
    (closeWireHole_default t x future) o ne
  simpa [fixed, phaseRun_fixPastFan gs t value fan (t + 1) (by omega) x o ne] using reindex

lemma phaseRun_preservePast (gs : List Gate) : ∀ t (x : Nat → Bool) o,
    o < t → phaseRun gs t x o = x o := by
  induction gs with
  | nil => intro t x o past; rfl
  | cons g gs ih =>
    intro t x o past
    simp only [phaseRun]
    rw [ih (t + 1) _ o (by omega), Function.update_of_ne (by omega : o ≠ t)]

lemma shiftGate_fan (hole : Nat) (g : Gate) (fan : Fan g) : Fan (shiftGate hole g) :=
  ⟨fan.1, by simpa [shiftGate] using fan.2⟩

lemma shortenIdentity {n : Nat} (pre : List Gate) (g : Gate) (gs : List Gate) (o source : Nat)
    (fan : ∀ h ∈ pre ++ g :: gs, Fan h)
    (past : source < n + pre.length)
    (identity : ∀ x : Nat → Bool, (∀ i, n + pre.length ≤ i → x i = false) →
      g.op.eval (g.inputs.map x) = x source) :
    ∃ cs out, cs.length + 1 = (pre ++ g :: gs).length ∧ (∀ h ∈ cs, Fan h) ∧
      ∀ x : Fin n → Bool, (Circuit.mk cs out).eval (List.ofFn x) =
        (Circuit.mk (pre ++ g :: gs) o).eval (List.ofFn x) := by
  let t := n + pre.length
  let rem := (gs.map (wireAlias t source)).map (shiftGate t)
  refine ⟨pre ++ rem, closeWireHole t (if o = t then source else o), ?_, ?_,
    deletedIdentity_circuit pre g gs o source past identity⟩
  · simp [rem, Nat.add_assoc]
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact fan a (List.mem_append_left _ h)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact shiftGate_fan t _ (wireAlias_fan t source c
        (fan c (List.mem_append_right _ (List.mem_cons_of_mem _ hc))))

lemma shortenConstant {n : Nat} (pre : List Gate) (g : Gate) (gs : List Gate) (o : Nat) (value : Bool)
    (fan : ∀ h ∈ pre ++ g :: gs, Fan h) (notOwn : o ≠ n + pre.length)
    (constant : ∀ x : Nat → Bool, (∀ i, n + pre.length ≤ i → x i = false) →
      g.op.eval (g.inputs.map x) = value) :
    ∃ cs out, cs.length + 1 = (pre ++ g :: gs).length ∧ (∀ h ∈ cs, Fan h) ∧
      ∀ x : Fin n → Bool, (Circuit.mk cs out).eval (List.ofFn x) =
        (Circuit.mk (pre ++ g :: gs) o).eval (List.ofFn x) := by
  let t := n + pre.length
  let rem := (gs.map (fixFanWire t value)).map (shiftGate t)
  have tailFan : ∀ h ∈ gs, Fan h := fun h hm => fan h (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  refine ⟨pre ++ rem, closeWireHole t o, ?_, ?_, ?_⟩
  · simp [rem, Nat.add_assoc]
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact fan a (List.mem_append_left _ h)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact shiftGate_fan t _ (fixFanWire_spec t value c (tailFan c hc)).1
  · intro x
    simp only [evalInputValues, phaseRun_append]
    let start := phaseRun pre n (inputValues x)
    have future : ∀ i, t ≤ i → start i = false := phaseRun_futureFalse pre n (inputValues x) (defaultInput x)
    change phaseRun rem t start _ = phaseRun (g :: gs) t start o
    simp only [phaseRun, constant start future]
    exact deletedConstant_suffix gs t value start tailFan future o notOwn

lemma shortenUnused {n : Nat} (pre : List Gate) (g : Gate) (gs : List Gate) (o : Nat)
    (fan : ∀ h ∈ pre ++ g :: gs, Fan h)
    (dead : n + pre.length ∉ gateFrontier gs (n + pre.length + 1) {o}) :
    ∃ cs out, cs.length + 1 = (pre ++ g :: gs).length ∧ (∀ h ∈ cs, Fan h) ∧
      ∀ x : Fin n → Bool, (Circuit.mk cs out).eval (List.ofFn x) =
        (Circuit.mk (pre ++ g :: gs) o).eval (List.ofFn x) := by
  let t := n + pre.length
  let dummy : Gate := ⟨.or, []⟩
  change t ∉ gateFrontier gs (t + 1) {o} at dead
  have notOwn : o ≠ t := by
    intro e
    subst o
    apply dead
    rw [gateFrontier_unwritten_output gs t (t + 1) (Or.inl (by omega))]
    simp
  have replacementFan : ∀ h ∈ pre ++ dummy :: gs, Fan h := by
    intro h hm
    rcases List.mem_append.mp hm with p | tail
    · exact fan h (List.mem_append_left _ p)
    · rcases List.mem_cons.mp tail with rfl | rest
      · simp [dummy, Fan]
      · exact fan h (List.mem_append_right _ (List.mem_cons_of_mem _ rest))
  obtain ⟨cs, out, len, allowed, equal⟩ :=
    shortenConstant (n := n) pre dummy gs o false replacementFan notOwn (by simp [dummy, GateOp.eval])
  refine ⟨cs, out, by simpa using len, allowed, fun x => (equal x).trans ?_⟩
  simp only [evalInputValues, phaseRun_append, phaseRun]
  apply gateFrontier_agree gs (t + 1) {o} _ _ _ o (by simp)
  intro i hi
  have ne : i ≠ t := fun e => dead (e ▸ hi)
  change Function.update _ t _ i = Function.update _ t _ i
  rw [Function.update_of_ne ne, Function.update_of_ne ne]

def RegularGate (t : Nat) (g : Gate) : Prop :=
  ((g.op = .and ∨ g.op = .or) ∧
    ∃ a b, g.inputs = [a, b] ∧ a < t ∧ b < t ∧ a ≠ b) ∨
  (g.op = .not ∧ ∃ a, g.inputs.head? = some a ∧ a < t)

def ConstantGate (t : Nat) (g : Gate) : Prop :=
  ∃ value : Bool, ∀ x : Nat → Bool, (∀ i, t ≤ i → x i = false) →
    g.op.eval (g.inputs.map x) = value

def IdentityGate (t : Nat) (g : Gate) : Prop :=
  ∃ a, a < t ∧ ∀ x : Nat → Bool, (∀ i, t ≤ i → x i = false) →
    g.op.eval (g.inputs.map x) = x a

lemma classifyBinaryGate (t : Nat) (op : GateOp) (inputs : List Nat)
    (allowed : op = .and ∨ op = .or) (arity : inputs.length ≤ 2) :
    RegularGate t ⟨op, inputs⟩ ∨ ConstantGate t ⟨op, inputs⟩ ∨ IdentityGate t ⟨op, inputs⟩ := by
  cases inputs with
  | nil =>
    exact Or.inr (Or.inl ⟨op.eval [], fun _ _ => rfl⟩)
  | cons a tail =>
    cases tail with
    | nil =>
      by_cases past : a < t
      · refine Or.inr (Or.inr ⟨a, past, fun x _ => ?_⟩)
        rcases allowed with rfl | rfl <;> simp [GateOp.eval]
      · refine Or.inr (Or.inl ⟨false, fun x future => ?_⟩)
        have zero := future a (Nat.le_of_not_gt past)
        rcases allowed with rfl | rfl <;> simp [GateOp.eval, zero]
    | cons b extra =>
      have empty : extra = [] := by
        simp only [List.length_cons] at arity
        cases extra with
        | nil => rfl
        | cons i is => simp only [List.length_cons] at arity; omega
      subst extra
      by_cases aa : a < t
      · by_cases bb : b < t
        · by_cases distinct : a = b
          · subst b
            refine Or.inr (Or.inr ⟨a, aa, fun x _ => ?_⟩)
            rcases allowed with rfl | rfl <;> simp [GateOp.eval]
          · exact Or.inl (Or.inl ⟨allowed, a, b, rfl, aa, bb, distinct⟩)
        · rcases allowed with rfl | rfl
          · refine Or.inr (Or.inl ⟨false, fun x future => ?_⟩)
            simp [GateOp.eval, future b (Nat.le_of_not_gt bb)]
          · refine Or.inr (Or.inr ⟨a, aa, fun x future => ?_⟩)
            simp [GateOp.eval, future b (Nat.le_of_not_gt bb)]
      · by_cases bb : b < t
        · rcases allowed with rfl | rfl
          · refine Or.inr (Or.inl ⟨false, fun x future => ?_⟩)
            simp [GateOp.eval, future a (Nat.le_of_not_gt aa)]
          · refine Or.inr (Or.inr ⟨b, bb, fun x future => ?_⟩)
            simp [GateOp.eval, future a (Nat.le_of_not_gt aa)]
        · refine Or.inr (Or.inl ⟨false, fun x future => ?_⟩)
          have za := future a (Nat.le_of_not_gt aa)
          have zb := future b (Nat.le_of_not_gt bb)
          rcases allowed with rfl | rfl <;> simp [GateOp.eval, za, zb]

lemma classifyGate (t : Nat) (g : Gate) (fan : Fan g) :
    RegularGate t g ∨ ConstantGate t g ∨ IdentityGate t g := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨allowed, arity⟩ := fan
  change op = .and ∨ op = .or ∨ op = .not at allowed
  change inputs.length ≤ 2 at arity
  rcases allowed with ha | ho | hn
  · exact classifyBinaryGate t op inputs (Or.inl ha) arity
  · exact classifyBinaryGate t op inputs (Or.inr ho) arity
  · subst op
    cases inputs with
    | nil => exact Or.inr (Or.inl ⟨true, fun _ _ => rfl⟩)
    | cons a tail =>
      by_cases past : a < t
      · exact Or.inl (Or.inr ⟨rfl, a, rfl, past⟩)
      · refine Or.inr (Or.inl ⟨true, fun x future => ?_⟩)
        simp [GateOp.eval, future a (Nat.le_of_not_gt past)]

def RegularGates : Nat → List Gate → Prop
  | _, [] => True
  | t, g :: gs => RegularGate t g ∧ RegularGates (t + 1) gs

lemma irregularGateSplit (gs : List Gate) : ∀ n, ¬ RegularGates n gs →
    ∃ pre g tail, gs = pre ++ g :: tail ∧ ¬ RegularGate (n + pre.length) g := by
  induction gs with
  | nil => intro n h; exact (h trivial).elim
  | cons g gs ih =>
    intro n bad
    by_cases hg : RegularGate n g
    · obtain ⟨pre, h, tail, same, nope⟩ := ih (n + 1) (fun ok => bad ⟨hg, ok⟩)
      refine ⟨g :: pre, h, tail, by simp [same], ?_⟩
      have eq : n + (g :: pre).length = n + 1 + pre.length := by
        simp only [List.length_cons]
        omega
      rw [eq]
      exact nope
    · exact ⟨[], g, gs, rfl, by simpa using hg⟩

def CircuitNonconstant (n : Nat) (gs : List Gate) (o : Nat) : Prop :=
  ∃ x y : Fin n → Bool,
    (Circuit.mk gs o).eval (List.ofFn x) ≠ (Circuit.mk gs o).eval (List.ofFn y)

def CanShorten (n : Nat) (gs : List Gate) (o : Nat) : Prop :=
  ∃ cs out, cs.length + 1 = gs.length ∧ (∀ g ∈ cs, Fan g) ∧
    ∀ x : Fin n → Bool, (Circuit.mk cs out).eval (List.ofFn x) =
      (Circuit.mk gs o).eval (List.ofFn x)

lemma shortenIrregular {n : Nat} (gs : List Gate) (o : Nat)
    (fan : ∀ g ∈ gs, Fan g) (nonconstant : CircuitNonconstant n gs o)
    (irregular : ¬ RegularGates n gs) : CanShorten n gs o := by
  obtain ⟨pre, g, tail, rfl, bad⟩ := irregularGateSplit gs n irregular
  have allowed := fan g (List.mem_append_right _ List.mem_cons_self)
  rcases classifyGate (n + pre.length) g allowed with regular | ⟨value, constant⟩ | ⟨source, past, identity⟩
  · exact (bad regular).elim
  · refine shortenConstant (n := n) pre g tail o value fan ?_ constant
    intro own
    subst o
    obtain ⟨x, y, different⟩ := nonconstant
    apply different
    have run (x : Fin n → Bool) :
        (Circuit.mk (pre ++ g :: tail) (n + pre.length)).eval (List.ofFn x) = value := by
      rw [evalInputValues, phaseRun_append]
      let start := phaseRun pre n (inputValues x)
      let t := n + pre.length
      have future : ∀ i, t ≤ i → start i = false :=
        phaseRun_futureFalse pre n (inputValues x) (defaultInput x)
      change phaseRun (g :: tail) t start t = value
      rw [phaseRun, phaseRun_preservePast tail (t + 1) _ t (by omega),
        Function.update_self, constant start future]
    rw [run x, run y]
  · exact shortenIdentity (n := n) pre g tail o source fan past identity

lemma endWireOrShorter {n : Nat} (pre : List Gate) (g : Gate) (o : Nat)
    (fan : ∀ h ∈ pre ++ [g], Fan h) :
    o = n + pre.length ∨ CanShorten n (pre ++ [g]) o := by
  by_cases last : o = n + pre.length
  · exact Or.inl last
  · exact Or.inr (shortenUnused (n := n) pre g [] o fan (by simpa [gateFrontier] using Ne.symm last))

lemma minimalRegularLast {n : Nat} (pre : List Gate) (g : Gate) (o : Nat)
    (fan : ∀ h ∈ pre ++ [g], Fan h) (nonconstant : CircuitNonconstant n (pre ++ [g]) o)
    (minimal : ¬ CanShorten n (pre ++ [g]) o) :
    RegularGates n (pre ++ [g]) ∧ o = n + pre.length := by
  refine ⟨Classical.byContradiction (fun invalid =>
    minimal (shortenIrregular (pre ++ [g]) o fan nonconstant invalid)), ?_⟩
  exact (endWireOrShorter (n := n) pre g o fan).resolve_right minimal

def gateSigns (g : Gate) (state : Nat → Bool × Bool) : Bool × Bool :=
  if isNot g.op then
    ((g.inputs.head?.map (fun i => state i)).getD (false, false)).swap
  else
    (g.inputs.any (fun i => (state i).1), g.inputs.any (fun i => (state i).2))

def signRun : List Gate → Nat → (Nat → Bool × Bool) → Nat → Bool × Bool
  | [], _, signs => signs
  | g :: gs, t, signs => signRun gs (t + 1) (Function.update signs t (gateSigns g signs))

def RespectsSigns (signs : Bool × Bool) (a b : Bool) : Prop :=
  (signs.2 = false → a = true → b = true) ∧ (signs.1 = false → b = true → a = true)

lemma GateEval_orderOnInputs (g : Gate) (h : MonoGate g) (x y : Nat → Bool)
    (order : ∀ i ∈ g.inputs, x i = true → y i = true)
    (hx : g.op.eval (g.inputs.map x) = true) : g.op.eval (g.inputs.map y) = true := by
  rcases h.1 with hOp | hOp <;> rw [hOp] at hx ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at hx ⊢
    exact fun i hi => order i hi (hx i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at hx ⊢
    obtain ⟨i, hi, ht⟩ := hx
    exact ⟨i, hi, order i hi ht⟩

lemma gateSigns_sound (g : Gate) (fan : Fan g) (state : Nat → Bool × Bool)
    (x y : Nat → Bool) (order : ∀ i, RespectsSigns (state i) (x i) (y i)) :
    RespectsSigns (gateSigns g state) (g.op.eval (g.inputs.map x)) (g.op.eval (g.inputs.map y)) := by
  by_cases h : g.op = .not
  · obtain ⟨op, inputs⟩ := g
    change op = .not at h
    subst op
    cases inputs with
    | nil => simp [gateSigns, isNot, GateOp.eval, RespectsSigns]
    | cons a rest =>
      have normalized : gateSigns ⟨.not, a :: rest⟩ state = ((state a).2, (state a).1) := by
        simp [gateSigns, isNot, Prod.swap]
      rw [normalized]
      change RespectsSigns ((state a).2, (state a).1) (!(x a)) (!(y a))
      constructor
      · intro absent fromX
        cases hy : y a
        · rfl
        · have hx := (order a).2 absent hy
          simp [hx] at fromX
      · intro absent fromY
        cases hx : x a
        · rfl
        · have hy := (order a).1 absent hx
          simp [hy] at fromY
  · have mono : MonoGate g := ⟨fan.1.imp id (fun rest => rest.resolve_right h), fan.2⟩
    have noNot : isNot g.op = false := by
      cases hn : isNot g.op
      · rfl
      · exact (h ((isNot_true _).mp hn)).elim
    simp only [gateSigns, noNot, Bool.false_eq_true, ite_false, RespectsSigns]
    constructor
    · intro absent
      refine GateEval_orderOnInputs g mono x y fun i hi => (order i).1 ?_
      simpa using (List.any_eq_false.mp absent) i hi
    · intro absent
      refine GateEval_orderOnInputs g mono y x fun i hi => (order i).2 ?_
      simpa using (List.any_eq_false.mp absent) i hi

lemma signRun_sound (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t state x y o, (∀ i, RespectsSigns (state i) (x i) (y i)) →
      RespectsSigns (signRun gs t state o) (phaseRun gs t x o) (phaseRun gs t y o) := by
  induction gs with
  | nil => intro t state x y o h; exact h o
  | cons g gs ih =>
    intro t state x y o order
    simp only [signRun, phaseRun]
    apply ih (fun h hm => fan h (List.mem_cons_of_mem _ hm))
    intro i
    by_cases atGate : i = t
    · subst i
      simp only [Function.update_self]
      exact gateSigns_sound g (fan g List.mem_cons_self) state x y order
    · simp only [Function.update_of_ne atGate]
      exact order i

lemma circuit_needs_positive_path {n : Nat} (gs : List Gate) (o : Nat) (j : Fin n)
    (fan : ∀ g ∈ gs, Fan g) (x y : Fin n → Bool)
    (same : ∀ i, i ≠ j → x i = y i) (low : x j = false) (high : y j = true)
    (fLow : (Circuit.mk gs o).eval (List.ofFn x) = false)
    (fHigh : (Circuit.mk gs o).eval (List.ofFn y) = true) :
    (signRun gs n (fun i => (decide (i = j.val), false)) o).1 = true := by
  have ordered (i : Nat) : RespectsSigns (decide (i = j.val), false) (inputValues x i) (inputValues y i) := by
    by_cases eq : i = j.val
    · subst i
      simp [RespectsSigns, inputValues_at, low, high]
    · simp [RespectsSigns, inputValues_same x y j same i eq]
  have paths := signRun_sound gs fan n (fun i => (decide (i = j.val), false))
    (inputValues x) (inputValues y) o ordered
  rw [evalInputValues] at fLow fHigh
  simpa [RespectsSigns, fLow, fHigh] using paths

def forceWire {n : Nat} (pre tail : List Gate) (o : Nat) (value : Bool) (x : Fin n → Bool) : Bool :=
  let t := n + pre.length
  phaseRun tail (t + 1) (Function.update (phaseRun pre n (inputValues x)) t value) o

lemma shortenForced {n : Nat} (pre : List Gate) (g : Gate) (tail : List Gate) (o : Nat)
    (fan : ∀ h ∈ pre ++ g :: tail, Fan h)
    (nonconstant : CircuitNonconstant n (pre ++ g :: tail) o)
    (value : Bool)
    (same : ∀ x : Fin n → Bool, forceWire pre tail o value x =
      (Circuit.mk (pre ++ g :: tail) o).eval (List.ofFn x)) :
    CanShorten n (pre ++ g :: tail) o := by
  let dummy : Gate := ⟨if value then .and else .or, []⟩
  have evaluation (x : Nat → Bool) : dummy.op.eval (dummy.inputs.map x) = value := by
    cases value <;> simp [dummy, GateOp.eval]
  have equal (x : Fin n → Bool) :
      (Circuit.mk (pre ++ dummy :: tail) o).eval (List.ofFn x) = forceWire pre tail o value x := by
    rw [evalInputValues, phaseRun_append, phaseRun, evaluation]
    rfl
  have allowed : ∀ h ∈ pre ++ dummy :: tail, Fan h := by
    intro h hm
    rcases List.mem_append.mp hm with hp | hs
    · exact fan h (List.mem_append_left _ hp)
    · rcases List.mem_cons.mp hs with rfl | ht
      · cases value <;> simp [dummy, Fan]
      · exact fan h (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
  have notOwn : o ≠ n + pre.length := by
    intro e
    subst o
    obtain ⟨x, y, different⟩ := nonconstant
    apply different
    have forced (x : Fin n → Bool) : forceWire pre tail (n + pre.length) value x = value := by
      unfold forceWire
      rw [phaseRun_preservePast tail _ _ _ (by omega), Function.update_self]
    rw [← same x, ← same y, forced x, forced y]
  obtain ⟨cs, out, len, good, works⟩ := shortenConstant (n := n) pre dummy tail o value allowed notOwn
    (fun x _ => evaluation x)
  exact ⟨cs, out, by simpa using len, good, fun x => (works x).trans ((equal x).trans (same x))⟩

lemma cofactorFailures_incomparable {α : Type} (le : α → α → Prop)
    (source : α → Bool) (H : α → Bool → Bool)
    (monotone : ∀ x y, le x y → H x (!(source x)) = true → H y (!(source y)) = true)
    (x y : α) (sx : source x = false) (sy : source y = true)
    (hx : H x true = true) (hy : H y false = false) : ¬ le x y := by
  intro ordered
  have fx : H x (!(source x)) = true := by simpa [sx] using hx
  have fy := monotone x y ordered fx
  simp [sy, hy] at fy

def controlledChain : List Bool → List Bool → Bool → Bool
  | op :: ops, control :: controls, input =>
    let inner := controlledChain ops controls input
    if op then control || inner else control && inner
  | _, _, input => input

lemma controlledChain_identity (ops : List Bool) (input : Bool) :
    controlledChain ops (ops.map (!·)) input = input := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op <;> simp [controlledChain, ih]

lemma controlledChain_allFalse (ops : List Bool) (input : Bool) :
    controlledChain ops (List.replicate ops.length false) input =
      if false ∈ ops then false else input := by
  induction ops with
  | nil => simp [controlledChain]
  | cons op ops ih =>
    cases op <;> simp [controlledChain, List.replicate_succ, ih]

lemma controlledChain_allTrue (ops : List Bool) (input : Bool) :
    controlledChain ops (List.replicate ops.length true) input =
      if true ∈ ops then true else input := by
  induction ops with
  | nil => simp [controlledChain]
  | cons op ops ih =>
    cases op <;> simp [controlledChain, List.replicate_succ, ih]

lemma controlledChain_positive (ops : List Bool) (controls : List Bool) :
    controlledChain ops controls false = true → controlledChain ops controls true = true := by
  induction ops generalizing controls with
  | nil => simp [controlledChain]
  | cons op ops ih =>
    cases controls with
    | nil => simp [controlledChain]
    | cons control controls =>
      specialize ih controls
      cases op <;> cases control <;> simpa [controlledChain, ih]

lemma controlledChain_three (ops : List Bool) (controls : List Bool) :
    (∀ x, controlledChain ops controls x = false) ∨
    (∀ x, controlledChain ops controls x = x) ∨
    (∀ x, controlledChain ops controls x = true) := by
  cases a : controlledChain ops controls false <;> cases b : controlledChain ops controls true
  · exact Or.inl fun x => by cases x <;> assumption
  · exact Or.inr (Or.inl (fun x => by cases x <;> assumption))
  · exact (Bool.false_ne_true (b.symm.trans (controlledChain_positive ops controls a))).elim
  · exact Or.inr (Or.inr (fun x => by cases x <;> assumption))

lemma controlledChain_asMixed (ops controls : List Bool) (input : Bool) :
    controlledChain ops controls input =
      (input && controlledChain ops controls true) || controlledChain ops controls false := by
  cases input
  · simp
  · cases low : controlledChain ops controls false
    · simp
    · have high := controlledChain_positive ops controls low
      simp [high]

def mixedControls (ops : List Bool) (allow pass : Bool) : List Bool :=
  ops.map (fun op => pass || (allow && !op))

lemma mixedControls_realize (ops : List Bool) (hasAnd : false ∈ ops) (hasOr : true ∈ ops)
    (allow pass input : Bool) :
    controlledChain ops (mixedControls ops allow pass) input = (input && allow) || pass := by
  cases allow <;> cases pass <;>
    simp [mixedControls, List.map_const', controlledChain_allFalse, controlledChain_allTrue,
      controlledChain_identity, hasAnd, hasOr]

lemma mixedControls_order (op a b a' b' : Bool)
    (aOrder : a = true → a' = true) (bOrder : b = true → b' = true) :
    (b || (a && !op)) = true → (b' || (a' && !op)) = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rintro (hb | ⟨ha, hn⟩)
  · exact Or.inl (bOrder hb)
  · exact Or.inr ⟨aOrder ha, hn⟩

lemma controlledChain_pureAnd (ops controls : List Bool) (onlyAnd : true ∉ ops) :
    controlledChain ops controls false = false := by
  induction ops generalizing controls with
  | nil => rfl
  | cons op ops ih =>
    have head : op = false := by
      cases op
      · rfl
      · exact (onlyAnd (by simp)).elim
    subst op
    cases controls with
    | nil => rfl
    | cons a controls =>
      simp [controlledChain, ih controls (fun h => onlyAnd (List.mem_cons_of_mem _ h))]

lemma controlledChain_pureOr (ops controls : List Bool) (onlyOr : false ∉ ops) :
    controlledChain ops controls true = true := by
  induction ops generalizing controls with
  | nil => rfl
  | cons op ops ih =>
    have head : op = true := by
      cases op
      · exact (onlyOr (by simp)).elim
      · rfl
    subst op
    cases controls with
    | nil => rfl
    | cons a controls =>
      simp [controlledChain, ih controls (fun h => onlyOr (List.mem_cons_of_mem _ h))]

lemma controlledChain_asAnd (ops controls : List Bool) (onlyAnd : true ∉ ops) (input : Bool) :
    controlledChain ops controls input = (input && controlledChain ops controls true) := by
  cases input <;> simp [controlledChain_pureAnd ops controls onlyAnd]

lemma controlledChain_asOr (ops controls : List Bool) (onlyOr : false ∉ ops) (input : Bool) :
    controlledChain ops controls input = input || controlledChain ops controls false := by
  cases input <;> simp [controlledChain_pureOr ops controls onlyOr]

lemma controlledChain_realizeAnd (ops : List Bool) (hasAnd : false ∈ ops) (onlyAnd : true ∉ ops)
    (setting input : Bool) :
    controlledChain ops (List.replicate ops.length setting) input = (input && setting) := by
  cases setting <;> simp [controlledChain_allFalse, controlledChain_allTrue, hasAnd, onlyAnd]

lemma controlledChain_realizeOr (ops : List Bool) (hasOr : true ∈ ops) (onlyOr : false ∉ ops)
    (setting input : Bool) :
    controlledChain ops (List.replicate ops.length setting) input = input || setting := by
  cases setting <;> simp [controlledChain_allFalse, controlledChain_allTrue, hasOr, onlyOr]

def wireReferences (gs : List Gate) : List Nat := gs.flatMap effectiveInputs

lemma gateFrontier_mem_reference (gs : List Gate) : ∀ t targets i,
    i ∈ gateFrontier gs t targets → i ∈ targets ∨ i ∈ wireReferences gs := by
  induction gs with
  | nil => intro t targets i h; exact Or.inl h
  | cons g gs ih =>
    intro t targets i h
    simp only [gateFrontier, backStep] at h
    split at h
    · rcases Finset.mem_union.mp h with old | found
      · rcases ih (t + 1) targets i (Finset.mem_erase.mp old).2 with target | tail
        · exact Or.inl target
        · exact Or.inr (List.mem_append_right _ tail)
      · exact Or.inr (by simp [wireReferences, List.mem_toFinset.mp found])
    · rcases ih (t + 1) targets i h with target | tail
      · exact Or.inl target
      · exact Or.inr (List.mem_append_right _ tail)

lemma regularEffectiveInputs {t : Nat} {g : Gate} (regular : RegularGate t g) :
    (∀ i ∈ effectiveInputs g, i < t) ∧
      (effectiveInputs g).length = 1 + (if isNot g.op then 0 else 1) := by
  rcases regular with ⟨op, a, b, args, lo, hi, _⟩ | ⟨op, a, head, lo⟩
  · rcases op with andOp | orOp
    · simp [effectiveInputs, andOp, isNot, args, lo, hi]
    · simp [effectiveInputs, orOp, isNot, args, lo, hi]
  · have args : g.inputs.take 1 = [a] := by
      cases hs : g.inputs with
      | nil => simp [hs] at head
      | cons v tail =>
        have eq : v = a := by simpa [hs] using head
        simp [hs, eq]
    simp [effectiveInputs, op, isNot, args, lo]

lemma regularReferences_edges (gs : List Gate) : ∀ t, RegularGates t gs →
    (wireReferences gs).toFinset ⊆ Finset.range (t + gs.length - 1) ∧
    (wireReferences gs).length = gs.length + supportBudget gs := by
  induction gs with
  | nil => intro t reg; simp [wireReferences, supportBudget]
  | cons g gs ih =>
    intro t reg
    obtain ⟨head, tail⟩ := reg
    obtain ⟨scope, arity⟩ := regularEffectiveInputs head
    obtain ⟨restScope, restCount⟩ := ih (t + 1) tail
    constructor
    · intro i hi
      simp only [wireReferences, List.flatMap_cons, List.mem_toFinset, List.mem_append] at hi
      apply Finset.mem_range.mpr
      rcases hi with headRef | restRef
      · have := scope i headRef
        simp only [List.length_cons]
        omega
      · have bound := Finset.mem_range.mp
          (restScope (List.mem_toFinset.mpr restRef : i ∈ (wireReferences gs).toFinset))
        simp only [List.length_cons]
        omega
    · change (effectiveInputs g ++ wireReferences gs).length = _
      rw [List.length_append, arity, restCount, supportBudget_cons, List.length_cons]
      omega

lemma minimalGate_reference {n : Nat} (pre : List Gate) (g : Gate)
    (tail : List Gate) (o : Nat) (fan : ∀ h ∈ pre ++ g :: tail, Fan h)
    (minimal : ¬ CanShorten n (pre ++ g :: tail) o) (different : n + pre.length ≠ o) :
    n + pre.length ∈ wireReferences (pre ++ g :: tail) := by
  have live : n + pre.length ∈ gateFrontier tail (n + pre.length + 1) {o} := by
    by_contra dead
    exact minimal (shortenUnused (n := n) pre g tail o fan dead)
  rcases gateFrontier_mem_reference tail _ {o} _ live with out | use
  · exact (different (Finset.mem_singleton.mp out)).elim
  · unfold wireReferences at use ⊢
    rw [List.flatMap_append, List.flatMap_cons]
    exact List.mem_append_right _ (List.mem_append_right _ use)

lemma splitWireProducer (gs : List Gate) : ∀ j < gs.length,
    ∃ pre g tail, gs = pre ++ g :: tail ∧ pre.length = j := by
  induction gs with
  | nil => intro j hj; simp at hj
  | cons g tail ih =>
    intro j hj
    cases j with
    | zero => exact ⟨[], g, tail, rfl, rfl⟩
    | succ j =>
      have inTail : j < tail.length := by simpa using hj
      obtain ⟨pre, h, rest, same, length⟩ := ih j inTail
      exact ⟨g :: pre, h, rest, by simp [same], by simp [length]⟩

lemma minimalCircuit_references {n : Nat} (gs : List Gate) (o : Nat)
    (fan : ∀ g ∈ gs, Fan g) (regular : RegularGates n gs) (last : o = n + gs.length - 1)
    (minimal : ¬ CanShorten n gs o)
    (essential : ∀ i : Fin n, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧
      (Circuit.mk gs o).eval (List.ofFn x) ≠ (Circuit.mk gs o).eval (List.ofFn y)) :
    (wireReferences gs).toFinset = Finset.range o := by
  apply Finset.Subset.antisymm
  · simpa only [last] using (regularReferences_edges gs n regular).1
  · intro i hi
    have before : i < o := Finset.mem_range.mp hi
    have notOwn : i ≠ o := by omega
    apply List.mem_toFinset.mpr
    by_cases input : i < n
    · have inside : Finset.range n ⊆ gateFrontier gs n {o} :=
        gateFrontier_required gs o (fun x => (Circuit.mk gs o).eval (List.ofFn x))
          (fun x => (evalInputValues gs o x).symm) essential
      have reads := inside (Finset.mem_range.mpr input)
      exact (gateFrontier_mem_reference gs n {o} i reads).resolve_left (by simpa)
    · have idx : i - n < gs.length := by omega
      obtain ⟨pre, g, tail, eq, plen⟩ := splitWireProducer gs (i - n) idx
      have wire : i = n + pre.length := by omega
      rw [eq, wire]
      exact minimalGate_reference (n := n) pre g tail o (eq ▸ fan) (eq ▸ minimal)
        (by simpa only [wire] using notOwn)

lemma minimalCircuit_repeatBudget {n : Nat} (gs : List Gate) (o : Nat)
    (fan : ∀ g ∈ gs, Fan g) (regular : RegularGates n gs) (last : o = n + gs.length - 1)
    (minimal : ¬ CanShorten n gs o)
    (essential : ∀ i : Fin n, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧
      (Circuit.mk gs o).eval (List.ofFn x) ≠ (Circuit.mk gs o).eval (List.ofFn y))
    (oneNot : supportBudget gs + 1 = gs.length) (cap : gs.length ≤ n + 2) :
    (wireReferences gs).length - (wireReferences gs).toFinset.card ≤ 2 := by
  rw [minimalCircuit_references gs o fan regular last minimal essential, Finset.card_range,
    (regularReferences_edges gs n regular).2, last]
  omega

lemma referenceOccurrences_budget (refs : List Nat) (limit : Nat)
    (budget : refs.length - refs.toFinset.card ≤ limit) :
    (refs.toFinset.filter fun i => 1 < refs.count i).card ≤ limit ∧ ∀ i, refs.count i ≤ limit + 1 := by
  let m : Multiset Nat := refs
  have h : m.card - m.toFinset.card ≤ limit := budget
  have excess : (∑ i ∈ m.toFinset, (m.count i - 1)) ≤ limit := by
    rw [Finset.sum_tsub_distrib _ (by simp [Multiset.one_le_count_iff_mem]),
      m.toFinset_sum_count_eq, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
    exact h
  have number : (m.toFinset.filter fun i => 1 < m.count i).card ≤ limit := by
    calc
      (m.toFinset.filter fun i => 1 < m.count i).card =
          ∑ i ∈ m.toFinset.filter (fun i => 1 < m.count i), (1 : Nat) := by simp
      _ ≤ ∑ i ∈ m.toFinset.filter (fun i => 1 < m.count i), (m.count i - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have large := (Finset.mem_filter.mp hi).2
        omega
      _ ≤ ∑ i ∈ m.toFinset, (m.count i - 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ limit := excess
  refine ⟨by simpa [m, Multiset.coe_count] using number, fun i => ?_⟩
  rw [← Multiset.coe_count i refs]
  change m.count i ≤ limit + 1
  by_cases present : i ∈ m.toFinset
  · have single : m.count i - 1 ≤ ∑ w ∈ m.toFinset, (m.count w - 1) :=
      Finset.single_le_sum (fun w _ => Nat.zero_le (m.count w - 1)) present
    omega
  · have none : i ∉ m := fun h => present (Multiset.mem_toFinset.mpr h)
    simp [Multiset.count_eq_zero_of_notMem none]

lemma referenceOccurrences_bound (refs : List Nat) (budget : refs.length - refs.toFinset.card ≤ 2) :
    (refs.toFinset.filter fun i => 1 < refs.count i).card ≤ 2 ∧ ∀ i, refs.count i ≤ 3 :=
  referenceOccurrences_budget refs 2 budget

abbrev LabelGate := Nat × Nat × Option Nat

def wordGate (active : Nat) (x : Nat → Nat) : LabelGate → Nat
  | (a, _, none) => active ^^^ x a
  | (a, b, some label) => (x a &&& x b) ||| (label &&& (x a ||| x b))

def selectLabel (bit : Nat) : LabelGate → Gate
  | (a, _, none) => ⟨.not, [a]⟩
  | (a, b, some label) => ⟨if label.testBit bit then .or else .and, [a, b]⟩

lemma wordGate_testBit (g : LabelGate) (active bit : Nat) (enabled : active.testBit bit = true)
    (x : Nat → Nat) :
    (wordGate active x g).testBit bit =
      (selectLabel bit g).op.eval ((selectLabel bit g).inputs.map (fun i => (x i).testBit bit)) := by
  obtain ⟨a, b, label⟩ := g
  cases label with
  | none =>
    cases z : (x a).testBit bit <;> simp [wordGate, selectLabel, GateOp.eval, enabled, z]
  | some mask =>
    cases lab : mask.testBit bit <;> cases va : (x a).testBit bit <;>
      cases vb : (x b).testBit bit <;> simp [wordGate, selectLabel, GateOp.eval, lab, va, vb]

def wordRun (active : Nat) : List LabelGate → Nat → (Nat → Nat) → Nat → Nat
  | [], _, x => x
  | g :: gs, t, x => wordRun active gs (t + 1) (Function.update x t (wordGate active x g))

lemma wordRun_testBit (active bit : Nat) (enabled : active.testBit bit = true)
    (gs : List LabelGate) : ∀ start x o,
      (wordRun active gs start x o).testBit bit =
        phaseRun (gs.map (selectLabel bit)) start (fun i => (x i).testBit bit) o := by
  induction gs with
  | nil => intro start x o; rfl
  | cons g gs ih =>
    intro start x o
    simp only [wordRun, List.map_cons, phaseRun, ih]
    apply congrArg (fun y => phaseRun (gs.map (selectLabel bit)) (start + 1) y o)
    funext i
    by_cases atGate : i = start
    · subst i
      simp only [Function.update_self]
      exact wordGate_testBit g active bit enabled x
    · simp [atGate]

def foldBits : Nat → Nat → Nat
  | 0, word => word
  | k + 1, word =>
    let half := foldBits k word
    half ||| (half >>> (2 ^ k))

lemma foldBits_testBit (k word pos : Nat) :
    (foldBits k word).testBit pos = true ↔
      ∃ offset < 2 ^ k, word.testBit (pos + offset) = true := by
  induction k generalizing pos with
  | zero =>
    simp [foldBits]
  | succ k ih =>
    simp only [foldBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, ih, Nat.pow_succ]
    constructor
    · rintro (⟨offset, bound, hit⟩ | ⟨offset, bound, hit⟩)
      · exact ⟨offset, by omega, hit⟩
      · refine ⟨2 ^ k + offset, by omega, ?_⟩
        convert hit using 2 <;> omega
    · rintro ⟨offset, bound, hit⟩
      by_cases lo : offset < 2 ^ k
      · exact Or.inl ⟨offset, lo, hit⟩
      · refine Or.inr ⟨offset - 2 ^ k, by omega, ?_⟩
        convert hit using 2 <;> omega

inductive CofactorGate where
  | negate (a : Nat)
  | binary (a b label : Nat)
  | chain (a b c label mix : Nat)
  deriving Inhabited

abbrev CofactorWords := Nat × Nat × Nat

def chooseBinary (label a b : Nat) : Nat :=
  (a &&& b) ||| (label &&& (a ||| b))

def chooseChain (active label mix a b c : Nat) : Nat :=
  (chooseBinary label a b &&& (active ^^^ mix)) |||
    (((a &&& b) ||| c) &&& mix)

def runCofactorGate (active : Nat) (w : Nat → CofactorWords) : CofactorGate → CofactorWords
  | .negate a => (active ^^^ (w a).1, 0, active)
  | .binary a b label =>
    let (x, x₀, x₁) := w a
    let (y, y₀, y₁) := w b
    (chooseBinary label x y, chooseBinary label x₀ y₀, chooseBinary label x₁ y₁)
  | .chain a b c label mix =>
    let (x, x₀, x₁) := w a
    let (y, y₀, y₁) := w b
    let (z, z₀, z₁) := w c
    (chooseChain active label mix x y z, chooseChain active label mix x₀ y₀ z₀,
      chooseChain active label mix x₁ y₁ z₁)

def runCofactors (active : Nat) : List CofactorGate → Nat →
    (Nat → CofactorWords) → Nat → CofactorWords
  | [], _, w => w
  | g :: gs, t, w => runCofactors active gs (t + 1) (Function.update w t (runCofactorGate active w g))

def fallingRows (active result : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (oneRows, shift) :: rest =>
    (((active ^^^ oneRows) &&& result) &&& (active ^^^ (result >>> shift))) |||
      fallingRows active result rest

def cofactorFailures (active anchors : Nat) (inputRows : List (Nat × Nat))
    (values : CofactorWords) : Nat :=
  let (result, zero, one) := values
  anchors &&& foldBits 6 (result ^^^ zero) &&& foldBits 6 (result ^^^ one) &&&
    (active ^^^ foldBits 6 (fallingRows active result inputRows))

lemma cofactorFailures_detect (active anchors start result zero one : Nat)
    (rows : List (Nat × Nat))
    (baseActive : active.testBit start = true) (baseAnchor : anchors.testBit start = true)
    (diffZero : ∃ offset < 64, result.testBit (start + offset) ≠ zero.testBit (start + offset))
    (diffOne : ∃ offset < 64, result.testBit (start + offset) ≠ one.testBit (start + offset))
    (ordered : ∀ offset < 64, (fallingRows active result rows).testBit (start + offset) = false) :
    (cofactorFailures active anchors rows (result, zero, one)).testBit start = true := by
  have differ (w : Nat) (diff : ∃ offset < 64,
      result.testBit (start + offset) ≠ w.testBit (start + offset)) :
      (foldBits 6 (result ^^^ w)).testBit start = true := by
    obtain ⟨offset, bound, ne⟩ := diff
    apply (foldBits_testBit 6 (result ^^^ w) start).mpr
    refine ⟨offset, bound, ?_⟩
    rw [Nat.testBit_xor]
    cases a : result.testBit (start + offset) <;>
      cases b : w.testBit (start + offset) <;> simp [a, b] at ne ⊢
  have noFall : (foldBits 6 (fallingRows active result rows)).testBit start = false := by
    cases state : (foldBits 6 (fallingRows active result rows)).testBit start
    · rfl
    · obtain ⟨offset, bound, hit⟩ := (foldBits_testBit 6 (fallingRows active result rows) start).mp state
      rw [ordered offset bound] at hit
      contradiction
  simp [cofactorFailures, Nat.testBit_and, Nat.testBit_xor, baseActive, baseAnchor,
    differ zero diffZero, differ one diffOne, noFall]

lemma fallingRows_testBit (active result pos : Nat) (rows : List (Nat × Nat)) :
    (fallingRows active result rows).testBit pos = true ↔
      ∃ p ∈ rows, (active.testBit pos ^^ p.1.testBit pos) = true ∧
        result.testBit pos = true ∧ (active.testBit pos ^^ result.testBit (pos + p.2)) = true := by
  induction rows with
  | nil => simp [fallingRows]
  | cons p rest ih =>
    obtain ⟨mask, shift⟩ := p
    rw [fallingRows, Nat.testBit_or, Bool.or_eq_true, ih]
    have head :
        (((active ^^^ mask) &&& result) &&& (active ^^^ (result >>> shift))).testBit pos = true ↔
          (active.testBit pos ^^ mask.testBit pos) = true ∧
            result.testBit pos = true ∧ (active.testBit pos ^^ result.testBit (pos + shift)) = true := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, Bool.and_eq_true, and_assoc,
        Nat.add_comm shift pos]
    rw [head]
    constructor
    · rintro (first | ⟨p, hp, tail⟩)
      · exact ⟨(mask, shift), List.mem_cons_self, first⟩
      · exact ⟨p, List.mem_cons_of_mem _ hp, tail⟩
    · rintro ⟨p, hp, hit⟩
      rcases List.mem_cons.mp hp with eq | inRest
      · subst p
        exact Or.inl hit
      · exact Or.inr ⟨p, inRest, hit⟩

lemma checkedCofactors_agree (active anchors start : Nat) (rows : List (Nat × Nat))
    (result zero one : Nat)
    (safe : cofactorFailures active anchors rows (result, zero, one) = 0)
    (activeStart : active.testBit start = true) (anchorStart : anchors.testBit start = true)
    (ordered : ∀ offset < 64, (fallingRows active result rows).testBit (start + offset) = false) :
    (∀ offset < 64, result.testBit (start + offset) = zero.testBit (start + offset)) ∨
    (∀ offset < 64, result.testBit (start + offset) = one.testBit (start + offset)) := by
  by_contra! broken
  have hit := cofactorFailures_detect active anchors start result zero one rows activeStart anchorStart
    broken.1 broken.2 ordered
  simpa only [safe, Nat.zero_testBit, Bool.false_eq_true] using hit

abbrev CofactorBits := Bool × Bool × Bool

def unpackCofactors (bit : Nat) (w : CofactorWords) : CofactorBits :=
  (w.1.testBit bit, w.2.1.testBit bit, w.2.2.testBit bit)

def selectBinary (label a b : Bool) : Bool :=
  if label then a || b else a && b

def selectChain (label mix a b c : Bool) : Bool :=
  if mix then (a && b) || c else selectBinary label a b

lemma chooseBinary_testBit (label a b bit : Nat) :
    (chooseBinary label a b).testBit bit =
      selectBinary (label.testBit bit) (a.testBit bit) (b.testBit bit) := by
  cases hl : label.testBit bit <;> cases ha : a.testBit bit <;> cases hb : b.testBit bit <;>
    simp [chooseBinary, selectBinary, hl, ha, hb]

lemma chooseChain_testBit (active label mix a b c bit : Nat) (enabled : active.testBit bit = true) :
    (chooseChain active label mix a b c).testBit bit =
      selectChain (label.testBit bit) (mix.testBit bit) (a.testBit bit) (b.testBit bit) (c.testBit bit) := by
  cases hm : mix.testBit bit <;>
    simp [chooseChain, selectChain, chooseBinary_testBit, enabled, hm]

def bitCofactorGate (bit : Nat) (s : Nat → CofactorBits) : CofactorGate → CofactorBits
  | .negate a => (!(s a).1, false, true)
  | .binary a b label =>
    let (x, x₀, x₁) := s a
    let (y, y₀, y₁) := s b
    let alt := label.testBit bit
    (selectBinary alt x y, selectBinary alt x₀ y₀, selectBinary alt x₁ y₁)
  | .chain a b c label mix =>
    let (x, x₀, x₁) := s a
    let (y, y₀, y₁) := s b
    let (z, z₀, z₁) := s c
    let alt := label.testBit bit
    let both := mix.testBit bit
    (selectChain alt both x y z, selectChain alt both x₀ y₀ z₀, selectChain alt both x₁ y₁ z₁)

lemma runCofactorGate_testBit (g : CofactorGate) (active bit : Nat) (enabled : active.testBit bit = true)
    (w : Nat → CofactorWords) :
    unpackCofactors bit (runCofactorGate active w g) = bitCofactorGate bit (unpackCofactors bit ∘ w) g := by
  cases g <;> simp [unpackCofactors, runCofactorGate, bitCofactorGate, enabled,
    chooseBinary_testBit, chooseChain_testBit]

def bitCofactorRun (bit : Nat) : List CofactorGate → Nat →
    (Nat → CofactorBits) → Nat → CofactorBits
  | [], _, w => w
  | g :: gs, t, w => bitCofactorRun bit gs (t + 1) (Function.update w t (bitCofactorGate bit w g))

lemma runCofactors_testBit (active bit : Nat) (enabled : active.testBit bit = true)
    (gs : List CofactorGate) :
    ∀ t w o, unpackCofactors bit (runCofactors active gs t w o) =
      bitCofactorRun bit gs t (unpackCofactors bit ∘ w) o := by
  induction gs with
  | nil => intro t w o; rfl
  | cons g gs ih =>
    intro t w o
    simp only [runCofactors, bitCofactorRun, ih]
    apply congrArg (fun state => bitCofactorRun bit gs (t + 1) state o)
    funext i
    by_cases here : i = t
    · subst i
      simpa only [Function.comp_apply, Function.update_self] using runCofactorGate_testBit g active bit enabled w
    · simp [here]

def sixRowBits (r : Fin 64) (i : Fin 6) : Bool := r.val.testBit i.val

lemma sixRowBits_raise :
    ∀ (r : Fin 64) (i : Fin 6), sixRowBits r i = false →
      ∃ high : Fin 64, high.val = r.val + 2 ^ i.val ∧
        ∀ j : Fin 6, sixRowBits r j = true → sixRowBits high j = true := by
  decide +kernel

lemma fallingRows_of_monotone (active result start : Nat) (rows : List (Nat × Nat))
    (F : (Fin 6 → Bool) → Bool)
    (ordered : ∀ x y, (∀ i, x i = true → y i = true) → F x = true → F y = true)
    (enabled : ∀ r : Fin 64, active.testBit (start + r.val) = true)
    (reads : ∀ r : Fin 64, result.testBit (start + r.val) = F (sixRowBits r))
    (layout : ∀ p ∈ rows, ∃ i : Fin 6, p.2 = 2 ^ i.val ∧
      ∀ r : Fin 64, p.1.testBit (start + r.val) = sixRowBits r i) :
    ∀ offset < 64, (fallingRows active result rows).testBit (start + offset) = false := by
  intro offset range
  let row : Fin 64 := ⟨offset, range⟩
  change (fallingRows active result rows).testBit (start + row.val) = false
  cases falling : (fallingRows active result rows).testBit (start + row.val)
  · rfl
  · obtain ⟨p, member, low, fromTrue, toFalse⟩ := (fallingRows_testBit active result _ rows).mp falling
    obtain ⟨i, shift, mask⟩ := layout p member
    have lowI : sixRowBits row i = false := by
      simpa [enabled row, mask row] using low
    obtain ⟨high, higher, step⟩ := sixRowBits_raise row i lowI
    have source : F (sixRowBits row) = true := (reads row).symm.trans fromTrue
    have target := (reads high).trans (ordered _ _ step source)
    have highIndex : start + high.val = start + row.val + p.2 := by rw [higher, shift, Nat.add_assoc]
    simp [enabled row, ← highIndex, target] at toFalse

lemma sixRowBits_surjective : ∀ x : Fin 6 → Bool, ∃ r : Fin 64, sixRowBits r = x := by
  decide +kernel

lemma checkedLane_cofactor (active anchors start : Nat)
    (rows : List (Nat × Nat)) (result zero one : Nat)
    (safe : cofactorFailures active anchors rows (result, zero, one) = 0)
    (enabled : ∀ r : Fin 64, active.testBit (start + r.val) = true)
    (anchor : anchors.testBit start = true)
    (layout : ∀ p ∈ rows, ∃ i : Fin 6, p.2 = 2 ^ i.val ∧
      ∀ r : Fin 64, p.1.testBit (start + r.val) = sixRowBits r i)
    (F F₀ F₁ : (Fin 6 → Bool) → Bool)
    (monotone : ∀ x y, (∀ i, x i = true → y i = true) → F x = true → F y = true)
    (bits : ∀ r : Fin 64, unpackCofactors (start + r.val) (result, zero, one) =
      (F (sixRowBits r), F₀ (sixRowBits r), F₁ (sixRowBits r))) :
    ∃ constant : Bool, ∀ x, F x = if constant then F₁ x else F₀ x := by
  have actual (r : Fin 64) : result.testBit (start + r.val) = F (sixRowBits r) :=
    congrArg Prod.fst (bits r)
  have startActive : active.testBit start = true := by simpa using enabled ⟨0, by decide⟩
  obtain same | same := checkedCofactors_agree active anchors start rows result zero one safe
    startActive anchor (fallingRows_of_monotone active result start rows F monotone enabled actual layout)
  · refine ⟨false, fun x => ?_⟩
    obtain ⟨r, rfl⟩ := sixRowBits_surjective x
    exact (actual r).symm.trans ((same r.val r.isLt).trans (congrArg (fun w => w.2.1) (bits r)))
  · refine ⟨true, fun x => ?_⟩
    obtain ⟨r, rfl⟩ := sixRowBits_surjective x
    exact (actual r).symm.trans ((same r.val r.isLt).trans (congrArg (fun w => w.2.2) (bits r)))

structure CutForest where
  definitions : List (Nat × WireFormula)
  output : WireFormula

def CutForest.replace (t : Nat) (sub : WireFormula) (forest : CutForest) : CutForest :=
  ⟨forest.definitions.map fun p => (p.1, formulaReplace t sub p.2),
   formulaReplace t sub forest.output⟩

def cutForest (shared : Finset Nat) : List Gate → Nat → Nat → CutForest
  | [], _, o => ⟨[], formulaVar o⟩
  | g :: gs, t, o =>
    let suffix := cutForest shared gs (t + 1) o
    if t ∈ shared then
      ⟨(t, formulaGate g) :: suffix.definitions, suffix.output⟩
    else
      suffix.replace t (formulaGate g)

lemma cutForest_definition_names (shared : Finset Nat) (gs : List Gate) :
    ∀ t o, ((cutForest shared gs t o).definitions.map Prod.fst) =
      (List.range' t gs.length).filter (fun i => decide (i ∈ shared)) := by
  induction gs with
  | nil => simp [cutForest]
  | cons g rest ih =>
    intro t o
    by_cases cut : t ∈ shared <;>
      simp [cutForest, CutForest.replace, cut, ih, List.range'_succ, List.map_map, Function.comp_def]

lemma cutForest_definition_names_ordered (shared : Finset Nat) (gs : List Gate) (t o : Nat) :
    ((cutForest shared gs t o).definitions.map Prod.fst).Pairwise (· < ·) := by
  rw [cutForest_definition_names]
  apply List.pairwise_filter.mpr
  exact (List.pairwise_lt_range' 1).imp (fun order _ _ => order)

lemma cutForest_definition_name_mem (shared : Finset Nat) (gs : List Gate) (t o i : Nat) :
    i ∈ (cutForest shared gs t o).definitions.map Prod.fst ↔
      t ≤ i ∧ i < t + gs.length ∧ i ∈ shared := by
  rw [cutForest_definition_names]
  simp only [List.mem_filter, List.mem_range', Nat.one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, within, rfl⟩, member⟩
    exact ⟨by omega, by omega, member⟩
  · rintro ⟨lower, upper, member⟩
    exact ⟨⟨i - t, by omega, by omega⟩, member⟩

def evaluateDefinitions : List (Nat × WireFormula) → (Nat → Bool) → Nat → Bool
  | [], x => x
  | (i, body) :: rest, x =>
    evaluateDefinitions rest (Function.update x i (formulaBool false x body))

def CutForest.evaluate (f : CutForest) (x : Nat → Bool) : Option Bool :=
  formulaValue (evaluateDefinitions f.definitions x) f.output

lemma cutForest_definitions_after (shared : Finset Nat) (gs : List Gate) :
    ∀ t o, ∀ p ∈ (cutForest shared gs t o).definitions, t ≤ p.1 := by
  intro t o p present
  exact ((cutForest_definition_name_mem shared gs t o p.1).mp
    (List.mem_map.mpr ⟨p, present, rfl⟩)).1

lemma evaluateDefinitions_keepBefore (ds : List (Nat × WireFormula)) (t : Nat)
    (after : ∀ p ∈ ds, t ≤ p.1) (i : Nat) (early : i < t) :
    ∀ x, evaluateDefinitions ds x i = x i := by
  induction ds with
  | nil => intro x; rfl
  | cons p ds ih =>
    intro x
    obtain ⟨w, f⟩ := p
    have hw := after (w, f) List.mem_cons_self
    rw [evaluateDefinitions, ih (fun p hp => after p (List.mem_cons_of_mem _ hp))]
    exact Function.update_of_ne (by change t ≤ w at hw; omega : i ≠ w) _ _

lemma evaluateDefinitions_replace (ds : List (Nat × WireFormula)) (t : Nat)
    (after : ∀ p ∈ ds, t < p.1) (sub : WireFormula)
    (early : ∀ i ∈ formulaWires sub, i < t) (v : Bool) :
    ∀ x, formulaValue x sub = some v →
      evaluateDefinitions ds (Function.update x t v) =
      Function.update
        (evaluateDefinitions (ds.map (fun p => (p.1, formulaReplace t sub p.2))) x) t v := by
  induction ds with
  | nil => intro x value; rfl
  | cons p ds ih =>
    intro x value
    obtain ⟨w, f⟩ := p
    have hw : t < w := after (w, f) List.mem_cons_self
    have order : ∀ p ∈ ds, t < p.1 := fun p hp => after p (List.mem_cons_of_mem _ hp)
    let y := formulaBool false x (formulaReplace t sub f)
    have equal : y = formulaBool false (Function.update x t v) f :=
      congrArg (fun b => b.getD false) (formulaValue_replace t sub f x v value)
    have subUnchanged : formulaValue (Function.update x w y) sub = some v := by
      refine (formulaValue_agree sub _ _ ?_).trans value
      intro i hi
      have h := early i hi
      exact Function.update_of_ne (by omega : i ≠ w) _ _
    simp only [List.map_cons, evaluateDefinitions]
    rw [← equal]
    rw [Function.update_comm (by omega : t ≠ w)]
    exact ih order _ subUnchanged

lemma CutForest.evaluate_replace (forest : CutForest) (t : Nat) (sub : WireFormula) (x : Nat → Bool)
    (after : ∀ p ∈ forest.definitions, t < p.1)
    (early : ∀ i ∈ formulaWires sub, i < t)
    (v : Bool) (value : formulaValue x sub = some v) :
    (forest.replace t sub).evaluate x = forest.evaluate (Function.update x t v) := by
  simp only [CutForest.replace, CutForest.evaluate]
  rw [evaluateDefinitions_replace forest.definitions t after sub early v x value]
  apply formulaValue_replace
  refine (formulaValue_agree sub _ _ ?_).trans value
  intro i hi
  apply evaluateDefinitions_keepBefore _ t _ i (early i hi)
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Nat.le_of_lt (after q hq)

def IndexedInputs : Nat → List Gate → Prop
  | _, [] => True
  | t, g :: gs => (∀ i ∈ effectiveInputs g, i < t) ∧ IndexedInputs (t + 1) gs

lemma RegularGates.indexed {gs : List Gate} : ∀ {t}, RegularGates t gs → IndexedInputs t gs := by
  induction gs with
  | nil => intro t h; trivial
  | cons g gs ih =>
    intro t h
    exact ⟨(regularEffectiveInputs h.1).1, ih h.2⟩

lemma cutForest_evaluate_indexed (shared : Finset Nat) (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t o x, IndexedInputs t gs →
      (cutForest shared gs t o).evaluate x = some (phaseRun gs t x o) := by
  induction gs with
  | nil => intro t o x reg; rfl
  | cons g gs ih =>
    intro t o x reg
    obtain ⟨head, tail⟩ := reg
    have hg := fan g List.mem_cons_self
    have hgs : ∀ h ∈ gs, Fan h := fun h hm => fan h (List.mem_cons_of_mem _ hm)
    let suffix := cutForest shared gs (t + 1) o
    let v := g.op.eval (g.inputs.map x)
    have value : formulaValue x (formulaGate g) = some v := formulaGate_value g x hg
    have next := ih hgs (t + 1) o (Function.update x t v) tail
    by_cases cut : t ∈ shared
    · simpa [cutForest, cut, CutForest.evaluate, evaluateDefinitions, formulaBool, value, v, phaseRun]
        using next
    · have order : ∀ p ∈ suffix.definitions, t < p.1 :=
        cutForest_definitions_after shared gs (t + 1) o
      have early : ∀ i ∈ formulaWires (formulaGate g), i < t := by
        rw [formulaGate_wires g hg]
        exact head
      change (if t ∈ shared then _ else suffix.replace t (formulaGate g)).evaluate x = _
      rw [if_neg cut, CutForest.evaluate_replace suffix t _ x order early v value]
      exact next

lemma cutForest_evaluate (shared : Finset Nat) (gs : List Gate) (fan : ∀ g ∈ gs, Fan g)
    (t o : Nat) (x : Nat → Bool) (regular : RegularGates t gs) :
    (cutForest shared gs t o).evaluate x = some (phaseRun gs t x o) :=
  cutForest_evaluate_indexed shared gs fan t o x regular.indexed

def CutForest.wires (forest : CutForest) : List Nat :=
  formulaWires forest.output ++ forest.definitions.flatMap (fun p => formulaWires p.2)

lemma CutForest.wires_replace (forest : CutForest) (t : Nat) (sub : WireFormula) :
    (forest.replace t sub).wires =
      forest.wires.flatMap (fun i => if i = t then formulaWires sub else [i]) := by
  have go (ds : List (Nat × WireFormula)) :
      (ds.map (fun p => (p.1, formulaReplace t sub p.2))).flatMap (fun p => formulaWires p.2) =
        (ds.flatMap (fun p => formulaWires p.2)).flatMap (fun i => if i = t then formulaWires sub else [i]) := by
    induction ds with
    | nil => rfl
    | cons p ds ih =>
      simp [List.flatMap_cons, List.flatMap_append, formulaWires_replace, ih]
  simp only [CutForest.wires, CutForest.replace, formulaWires_replace, List.flatMap_append, go]

lemma replaceWire_count_other (xs args : List Nat) {i t : Nat} (different : i ≠ t) :
    (xs.flatMap (fun wire => if wire = t then args else [wire])).count i =
      xs.count i + xs.count t * args.count i := by
  induction xs with
  | nil => simp
  | cons wire xs ih =>
    by_cases cut : wire = t
    · subst wire
      simp [List.flatMap_cons, List.count_append, List.count_cons, different, Ne.symm different,
        ih, Nat.add_mul, Nat.succ_mul]
      omega
    · by_cases same : wire = i
      · subst wire
        simp [List.flatMap_cons, List.count_cons, cut, Ne.symm cut, ih]
        omega
      · simp [List.flatMap_cons, List.count_cons, cut, Ne.symm cut, same, Ne.symm same, ih]

def rawWireUses (gs : List Gate) (o : Nat) (i : Nat) : Nat :=
  (wireReferences gs).count i + if i = o then 1 else 0

def ExpandOnce (shared : Finset Nat) : List Gate → Nat → Nat → Prop
  | [], _, _ => True
  | _ :: gs, t, o =>
    (t ∉ shared → rawWireUses gs o t = 1) ∧ ExpandOnce shared gs (t + 1) o

lemma cutForest_countRetained (shared : Finset Nat) (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t o, ExpandOnce shared gs t o → ∀ i, i < t ∨ i ∈ shared →
      (cutForest shared gs t o).wires.count i = rawWireUses gs o i := by
  induction gs with
  | nil =>
    intro t o expand i early
    by_cases same : i = o
    · subst i
      simp [cutForest, CutForest.wires, rawWireUses, wireReferences, formulaVar, formulaWires]
    · simp [cutForest, CutForest.wires, rawWireUses, wireReferences, formulaVar, formulaWires,
        List.count_cons, same, Ne.symm same]
  | cons g gs ih =>
    intro t o expand i early
    obtain ⟨once, later⟩ := expand
    have hg := fan g List.mem_cons_self
    have hgs : ∀ h ∈ gs, Fan h := fun h hm => fan h (List.mem_cons_of_mem _ hm)
    have tail := ih hgs (t + 1) o later i (early.imp (fun lt => by omega) id)
    have countStep :
        rawWireUses (g :: gs) o i = rawWireUses gs o i + (effectiveInputs g).count i := by
      change ((effectiveInputs g ++ wireReferences gs).count i + _) = _
      simp only [rawWireUses, List.count_append]
      omega
    by_cases cut : t ∈ shared
    · simp only [cutForest, cut, ↓reduceIte, CutForest.wires, List.flatMap_cons, List.count_append,
        formulaGate_wires g hg, countStep]
      simp only [CutForest.wires, List.count_append] at tail
      omega
    · have countWire := ih hgs (t + 1) o later t (Or.inl (by omega))
      rw [once cut] at countWire
      have different : i ≠ t := by
        intro e
        subst i
        exact early.elim (by omega) cut
      simp only [cutForest, cut, ↓reduceIte, CutForest.wires_replace,
        replaceWire_count_other _ _ different, tail, countWire, Nat.one_mul,
        formulaGate_wires g hg, countStep]

def sharedReferences (gs : List Gate) : Finset Nat :=
  (wireReferences gs).toFinset.filter fun i => 1 < (wireReferences gs).count i

lemma expandOnce_of_splits (shared : Finset Nat) (gs : List Gate) :
    ∀ t o, (∀ pre g tail, gs = pre ++ g :: tail → t + pre.length ∉ shared →
      rawWireUses tail o (t + pre.length) = 1) → ExpandOnce shared gs t o := by
  induction gs with
  | nil => intro t o h; trivial
  | cons g gs ih =>
    intro t o h
    refine ⟨fun no => ?_, ih (t + 1) o ?_⟩
    · simpa using h [] g gs rfl (by simpa using no)
    · intro pre a tail same no
      have step : t + (g :: pre).length = t + 1 + pre.length := by
        simp only [List.length_cons]
        omega
      rw [← step] at no ⊢
      exact h (g :: pre) a tail (by simp [same]) no

lemma minimalForest_expandOnce {n : Nat} (gs : List Gate) (o : Nat)
    (fan : ∀ g ∈ gs, Fan g) (regular : RegularGates n gs) (last : o = n + gs.length - 1)
    (minimal : ¬ CanShorten n gs o) : ExpandOnce (sharedReferences gs) gs n o := by
  apply expandOnce_of_splits
  intro pre g tail split notShared
  let t := n + pre.length
  change t ∉ sharedReferences gs at notShared
  have suffixSmall : (wireReferences tail).count t ≤ (wireReferences gs).count t := by
    rw [split]
    simp only [wireReferences, List.flatMap_append, List.flatMap_cons, List.count_append]
    omega
  have one : (wireReferences gs).count t ≤ 1 := by
    by_contra! over
    have member := List.count_pos_iff.mp (show 0 < (wireReferences gs).count t by omega)
    exact notShared (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr member, over⟩)
  by_cases output : t = o
  · have absent : t ∉ wireReferences gs := by
      intro h
      have inside := Finset.mem_range.mp
        ((regularReferences_edges gs n regular).1 (List.mem_toFinset.mpr h))
      omega
    have zero := List.count_eq_zero_of_not_mem absent
    have count : (wireReferences tail).count t = 0 := by omega
    change rawWireUses tail o t = 1
    rw [rawWireUses, count, if_pos output]
  · have live : t ∈ gateFrontier tail (t + 1) {o} := by
      by_contra dead
      apply minimal
      rw [split]
      exact shortenUnused (n := n) pre g tail o (split ▸ fan) dead
    have member : t ∈ wireReferences tail :=
      (gateFrontier_mem_reference tail (t + 1) {o} t live).resolve_left (by simpa)
    have positive := List.count_pos_iff.mpr member
    have count : (wireReferences tail).count t = 1 := by omega
    change rawWireUses tail o t = 1
    simp [rawWireUses, count, output]

def formulaWeight (cost : GateOp → Nat) : WireFormula → Nat
  | .nil => 0
  | .node (.inl _) _ _ => 0
  | .node (.inr op) a b => cost op + formulaWeight cost a + formulaWeight cost b

lemma formulaWeight_gate (cost : GateOp → Nat) (g : Gate) :
    formulaWeight cost (formulaGate g) = cost g.op := by
  unfold formulaGate
  split <;> simp [formulaWeight, formulaVar]

lemma formulaWeight_replace (cost : GateOp → Nat) (t : Nat) (sub f : WireFormula) :
    formulaWeight cost (formulaReplace t sub f) =
      formulaWeight cost f + (formulaWires f).count t * formulaWeight cost sub := by
  induction f with
  | nil => simp [formulaReplace, formulaWeight, formulaWires]
  | node label a b ihA ihB =>
    cases label with
    | inl i =>
      by_cases equal : i = t <;> simp [formulaReplace, formulaWeight, formulaWires, List.count_cons, equal]
    | inr op =>
      simp only [formulaReplace, formulaWeight, formulaWires, List.count_append, Nat.add_mul, ihA, ihB]
      omega

def CutForest.weight (cost : GateOp → Nat) (f : CutForest) : Nat :=
  formulaWeight cost f.output + (f.definitions.map (fun p => formulaWeight cost p.2)).sum

lemma CutForest.weight_replace (cost : GateOp → Nat) (t : Nat) (sub : WireFormula) (f : CutForest) :
    (f.replace t sub).weight cost = f.weight cost + f.wires.count t * formulaWeight cost sub := by
  have pieceWeight (ds : List (Nat × WireFormula)) :
      ((ds.map (fun p => (p.1, formulaReplace t sub p.2))).map (fun p => formulaWeight cost p.2)).sum =
        (ds.map (fun p => formulaWeight cost p.2)).sum +
        (ds.flatMap (fun p => formulaWires p.2)).count t * formulaWeight cost sub := by
    induction ds with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, formulaWeight_replace, ih, List.flatMap_cons,
        List.count_append, Nat.add_mul]
      omega
  simp only [CutForest.replace, CutForest.weight, CutForest.wires, formulaWeight_replace, pieceWeight,
    List.count_append, Nat.add_mul]
  omega

lemma cutForest_weight (shared : Finset Nat) (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t o, ExpandOnce shared gs t o → ∀ cost : GateOp → Nat,
      (cutForest shared gs t o).weight cost = (gs.map (fun g => cost g.op)).sum := by
  induction gs with
  | nil => intro t o once cost; rfl
  | cons g gs ih =>
    intro t o expand cost
    obtain ⟨once, later⟩ := expand
    have hgs : ∀ h ∈ gs, Fan h := fun h hm => fan h (List.mem_cons_of_mem _ hm)
    have tail := ih hgs (t + 1) o later cost
    by_cases cut : t ∈ shared
    · simp only [cutForest, cut, ↓reduceIte, CutForest.weight, List.map_cons, List.sum_cons,
        formulaWeight_gate] at tail ⊢
      omega
    · have count := cutForest_countRetained shared gs hgs (t + 1) o later t (Or.inl (by omega))
      rw [once cut] at count
      simp only [cutForest, cut, ↓reduceIte, CutForest.weight_replace, formulaWeight_gate, count,
        Nat.one_mul, tail, List.map_cons, List.sum_cons]
      omega

inductive FullFormula : WireFormula → Prop where
  | input (i : Nat) : FullFormula (formulaVar i)
  | negate {a : WireFormula} : FullFormula a → FullFormula (.node (.inr .not) a .nil)
  | band {a b : WireFormula} : FullFormula a → FullFormula b →
      FullFormula (.node (.inr .and) a b)
  | bor {a b : WireFormula} : FullFormula a → FullFormula b →
      FullFormula (.node (.inr .or) a b)

lemma regularGate_full {g : Gate} {t : Nat} (regular : RegularGate t g) :
    FullFormula (formulaGate g) := by
  rcases regular with ⟨op, a, b, args, _, _, _⟩ | ⟨op, a, head, _⟩
  · rcases op with andOp | orOp
    · simpa [formulaGate, effectiveInputs, andOp, args, isNot] using
        FullFormula.band (.input a) (.input b)
    · simpa [formulaGate, effectiveInputs, orOp, args, isNot] using
        FullFormula.bor (.input a) (.input b)
  · have args : g.inputs.take 1 = [a] := by
      cases hs : g.inputs with
      | nil => simp [hs] at head
      | cons v tail =>
        have same : v = a := by simpa [hs] using head
        simp [hs, same]
    simpa [formulaGate, effectiveInputs, op, args, isNot] using
      FullFormula.negate (.input a)

lemma FullFormula.replace {f sub : WireFormula} (full : FullFormula f)
    (fullSub : FullFormula sub) (t : Nat) : FullFormula (formulaReplace t sub f) := by
  induction full with
  | input i =>
    by_cases same : i = t
    · simpa [formulaVar, formulaReplace, same] using fullSub
    · simpa [formulaVar, formulaReplace, same] using FullFormula.input i
  | negate a ih =>
    exact FullFormula.negate ih
  | band a b ihA ihB =>
    exact FullFormula.band ihA ihB
  | bor a b ihA ihB =>
    exact FullFormula.bor ihA ihB

lemma cutForest_full (shared : Finset Nat) (gs : List Gate) :
    ∀ t o, RegularGates t gs →
      FullFormula (cutForest shared gs t o).output ∧
        ∀ p ∈ (cutForest shared gs t o).definitions, FullFormula p.2 := by
  induction gs with
  | nil => intro t o reg; exact ⟨.input o, by simp [cutForest]⟩
  | cons g gs ih =>
    intro t o reg
    obtain ⟨head, tail⟩ := reg
    have fullHead := regularGate_full head
    obtain ⟨fullOut, fullDefs⟩ := ih (t + 1) o tail
    by_cases cut : t ∈ shared
    · simp only [cutForest, cut, ↓reduceIte]
      refine ⟨fullOut, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | rest
      · exact fullHead
      · exact fullDefs p rest
    · simp only [cutForest, cut, ↓reduceIte, CutForest.replace]
      refine ⟨fullOut.replace fullHead t, fun p hp => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (fullDefs q hq).replace fullHead t

lemma FullFormula.noNot_positive {f : WireFormula} (full : FullFormula f)
    (noNot : formulaWeight (fun op => if isNot op then 1 else 0) f = 0) : PositiveFormula f := by
  induction full with
  | input i => trivial
  | negate a ih => simp [formulaWeight, isNot] at noNot
  | band a b ihA ihB =>
    simp only [formulaWeight, isNot, Bool.false_eq_true, ite_false, Nat.zero_add,
      Nat.add_eq_zero_iff] at noNot
    exact ⟨Or.inl rfl, ihA noNot.1, ihB noNot.2⟩
  | bor a b ihA ihB =>
    simp only [formulaWeight, isNot, Bool.false_eq_true, ite_false, Nat.zero_add,
      Nat.add_eq_zero_iff] at noNot
    exact ⟨Or.inr rfl, ihA noNot.1, ihB noNot.2⟩

lemma FullFormula.uniform {f : WireFormula} (full : FullFormula f)
    (positive : PositiveFormula f) (x : Nat → Bool) (bit : Bool)
    (uniform : ∀ i ∈ formulaWires f, x i = bit) : formulaValue x f = some bit := by
  induction full with
  | input i => exact congrArg some (uniform i (by simp [formulaVar, formulaWires]))
  | negate a ih =>
    rcases positive.1 with no | no <;> cases no
  | band a b ihA ihB =>
    have va := ihA positive.2.1 (fun i hi => uniform i (List.mem_append_left _ hi))
    have vb := ihB positive.2.2 (fun i hi => uniform i (List.mem_append_right _ hi))
    simp [formulaValue, GateOp.eval, va, vb]
  | bor a b ihA ihB =>
    have va := ihA positive.2.1 (fun i hi => uniform i (List.mem_append_left _ hi))
    have vb := ihB positive.2.2 (fun i hi => uniform i (List.mem_append_right _ hi))
    simp [formulaValue, GateOp.eval, va, vb]

lemma cutForest_scope (shared : Finset Nat) (gs : List Gate) (fan : ∀ g ∈ gs, Fan g) :
    ∀ t o, RegularGates t gs → o < t + gs.length →
      ∀ i ∈ (cutForest shared gs t o).wires, i < t ∨ i ∈ shared := by
  induction gs with
  | nil =>
    intro t o reg out i used
    have same : i = o := by simpa [cutForest, CutForest.wires, formulaWires, formulaVar] using used
    exact Or.inl (by subst i; simpa using out)
  | cons g gs ih =>
    intro t o reg out i used
    obtain ⟨head, tail⟩ := reg
    have hg := fan g List.mem_cons_self
    have hgs : ∀ h ∈ gs, Fan h := fun h hm => fan h (List.mem_cons_of_mem _ hm)
    let suffix := cutForest shared gs (t + 1) o
    have scope : ∀ i ∈ suffix.wires, i < t + 1 ∨ i ∈ shared := by
      apply ih hgs (t + 1) o tail
      simp only [List.length_cons] at out
      omega
    have gateInputs : ∀ j ∈ formulaWires (formulaGate g), j < t := by
      rw [formulaGate_wires g hg]
      exact (regularEffectiveInputs head).1
    by_cases cut : t ∈ shared
    · simp only [cutForest, cut, ↓reduceIte, CutForest.wires, List.flatMap_cons, List.mem_append] at used
      have lift (old : i ∈ suffix.wires) : i < t ∨ i ∈ shared := by
        rcases scope i old with earlier | kept
        · by_cases eq : i = t
          · exact Or.inr (eq.symm ▸ cut)
          · exact Or.inl (by omega)
        · exact Or.inr kept
      rcases used with outLeaf | gateLeaf | defLeaf
      · exact lift (List.mem_append_left _ outLeaf)
      · exact Or.inl (gateInputs i gateLeaf)
      · exact lift (List.mem_append_right _ defLeaf)
    · simp only [cutForest, cut, ↓reduceIte, CutForest.wires_replace, List.mem_flatMap] at used
      obtain ⟨j, hj, found⟩ := used
      by_cases replace : j = t
      · exact Or.inl (gateInputs i (by simpa only [replace, if_pos] using found))
      · have same : i = j := by simpa [replace] using found
        subst j
        exact (scope i hj).imp (fun lt => by omega) id

lemma cutForest_definition_inputs (shared : Finset Nat) (gs : List Gate)
    (fan : ∀ g ∈ gs, Fan g) :
    ∀ t o, RegularGates t gs → ∀ p ∈ (cutForest shared gs t o).definitions,
      ∀ i ∈ formulaWires p.2, i < p.1 := by
  induction gs with
  | nil => simp [cutForest]
  | cons g gs ih =>
    intro t o reg p hp i used
    obtain ⟨head, tail⟩ := reg
    have hg := fan g List.mem_cons_self
    have hgs : ∀ h ∈ gs, Fan h := fun h hm => fan h (List.mem_cons_of_mem _ hm)
    have gateInputs : ∀ j ∈ formulaWires (formulaGate g), j < t := by
      rw [formulaGate_wires g hg]
      exact (regularEffectiveInputs head).1
    by_cases cut : t ∈ shared
    · simp only [cutForest, cut, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | keep
      · exact gateInputs i used
      · exact ih hgs (t + 1) o tail p keep i used
    · simp only [cutForest, cut, ↓reduceIte, CutForest.replace, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simp only [formulaWires_replace, List.mem_flatMap] at used
      obtain ⟨j, hj, found⟩ := used
      by_cases replace : j = t
      · have early := gateInputs i (by simpa only [replace, if_pos] using found)
        have late := cutForest_definitions_after shared gs (t + 1) o q hq
        change i < q.1
        omega
      · have same : i = j := by simpa [replace] using found
        simpa [same] using ih hgs (t + 1) o tail q hq j hj

lemma minimalForest_single_use {n : Nat} (gs : List Gate) (o : Nat)
    (fan : ∀ g ∈ gs, Fan g) (regular : RegularGates n gs)
    (last : o = n + gs.length - 1) (out : n ≤ o) (nonempty : gs ≠ [])
    (minimal : ¬ CanShorten n gs o) :
    ∀ i, i ∉ sharedReferences gs → ((cutForest (sharedReferences gs) gs n o).wires).count i ≤ 1 := by
  intro i unshared
  by_cases input : i < n
  · rw [cutForest_countRetained _ gs fan n o (minimalForest_expandOnce gs o fan regular last minimal)
      i (Or.inl input)]
    rw [rawWireUses, if_neg (by omega : i ≠ o), Nat.add_zero]
    by_contra! double
    have member := List.count_pos_iff.mp (show 0 < (wireReferences gs).count i by omega)
    exact unshared (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr member, double⟩)
  · have positive : 0 < gs.length := by
      cases gs with
      | nil => exact (nonempty rfl).elim
      | cons g gs => simp
    have before : o < n + gs.length := by omega
    have absent : i ∉ (cutForest (sharedReferences gs) gs n o).wires := by
      intro used
      exact (cutForest_scope _ gs fan n o regular before i used).elim input unshared
    simp [List.count_eq_zero_of_not_mem absent]

def constantGate (bit : Bool) : Gate :=
  ⟨if bit then .and else .or, []⟩

def pinGateNot (bit : Bool) (g : Gate) : Gate :=
  if isNot g.op then constantGate bit else g

def pinFormulaNot (bit : Bool) : WireFormula → WireFormula
  | .nil => .nil
  | .node (.inl i) a b => .node (.inl i) a b
  | .node (.inr op) a b => if isNot op then formulaGate (constantGate bit)
      else .node (.inr op) (pinFormulaNot bit a) (pinFormulaNot bit b)

lemma pinFormulaNot_replace (bit : Bool) (t : Nat) (sub f : WireFormula) :
    pinFormulaNot bit (formulaReplace t sub f) =
      formulaReplace t (pinFormulaNot bit sub) (pinFormulaNot bit f) := by
  induction f with
  | nil => rfl
  | node label a b ihA ihB =>
    cases label with
    | inl i => by_cases eq : i = t <;> simp [formulaReplace, pinFormulaNot, eq]
    | inr op =>
      cases sign : isNot op
      · simp [formulaReplace, pinFormulaNot, sign, ihA, ihB]
      · simp only [formulaReplace, pinFormulaNot, sign, ↓reduceIte]
        cases bit <;> rfl

lemma pinFormulaNot_gate (bit : Bool) (g : Gate) :
    pinFormulaNot bit (formulaGate g) = formulaGate (pinGateNot bit g) := by
  cases sign : isNot g.op
  · have unchanged : pinGateNot bit g = g := by simp [pinGateNot, sign]
    rw [unchanged]
    unfold formulaGate
    split <;> simp [pinFormulaNot, sign, formulaVar]
  · have forced : pinGateNot bit g = constantGate bit := by simp [pinGateNot, sign]
    rw [forced]
    conv_lhs => unfold formulaGate
    split <;> simp [pinFormulaNot, sign]

def CutForest.pinNot (bit : Bool) (f : CutForest) : CutForest :=
  ⟨f.definitions.map fun p => (p.1, pinFormulaNot bit p.2), pinFormulaNot bit f.output⟩

lemma CutForest.pinNot_replace (f : CutForest) (bit : Bool) (t : Nat) (sub : WireFormula) :
    (f.replace t sub).pinNot bit = (f.pinNot bit).replace t (pinFormulaNot bit sub) := by
  cases f
  simp [CutForest.replace, CutForest.pinNot, List.map_map, Function.comp_def, pinFormulaNot_replace]

lemma cutForest_pinNot (shared : Finset Nat) (gs : List Gate) (bit : Bool) :
    ∀ t o, (cutForest shared gs t o).pinNot bit = cutForest shared (gs.map (pinGateNot bit)) t o := by
  induction gs with
  | nil => intro t o; rfl
  | cons g gs ih =>
    intro t o
    by_cases cut : t ∈ shared
    · simp only [cutForest, cut, ↓reduceIte, List.map_cons, ← ih, CutForest.pinNot,
        pinFormulaNot_gate]
    · simp only [cutForest, cut, ↓reduceIte, List.map_cons, CutForest.pinNot_replace, ih,
        pinFormulaNot_gate]

lemma pinGateNot_fan (bit : Bool) (g : Gate) (fan : Fan g) : Fan (pinGateNot bit g) := by
  cases sign : isNot g.op
  · simpa [pinGateNot, sign] using fan
  · cases bit <;> simp [pinGateNot, sign, constantGate, Fan]

lemma pinGateNot_indexed (gs : List Gate) (bit : Bool) : ∀ t, IndexedInputs t gs →
    IndexedInputs t (gs.map (pinGateNot bit)) := by
  induction gs with
  | nil => intro t h; trivial
  | cons g gs ih =>
    intro t idx
    refine ⟨?_, ih (t + 1) idx.2⟩
    cases sign : isNot g.op
    · simpa [pinGateNot, sign] using idx.1
    · have empty : effectiveInputs (constantGate bit) = [] := by cases bit <;> rfl
      simp [pinGateNot, sign, empty]

lemma cutForest_pinNot_value (shared : Finset Nat) (gs : List Gate) (bit : Bool)
    (fan : ∀ g ∈ gs, Fan g) (t o : Nat) (x : Nat → Bool) (regular : RegularGates t gs) :
    ((cutForest shared gs t o).pinNot bit).evaluate x =
      some (phaseRun (gs.map (pinGateNot bit)) t x o) := by
  rw [cutForest_pinNot]
  apply cutForest_evaluate_indexed _ _ _ _ _ _ (pinGateNot_indexed gs bit t regular.indexed)
  intro g hg
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
  exact pinGateNot_fan bit h (fan h hh)

lemma pinGateNot_map_withoutNot (gs : List Gate) (bit : Bool)
    (only : ∀ g ∈ gs, isNot g.op = false) : gs.map (pinGateNot bit) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [pinGateNot, only g List.mem_cons_self, ih (fun h hh => only h (List.mem_cons_of_mem _ hh))]

lemma constantGate_eval (bit : Bool) (x : Nat → Bool) :
    (constantGate bit).op.eval ((constantGate bit).inputs.map x) = bit := by
  cases bit <;> rfl

lemma cutForest_evaluate_forced {n : Nat} (pre tail : List Gate) (g : Gate)
    (shared : Finset Nat) (o : Nat) (bit : Bool) (x : Fin n → Bool)
    (regular : RegularGates n (pre ++ g :: tail)) (fan : ∀ h ∈ pre ++ g :: tail, Fan h)
    (neg : isNot g.op = true)
    (prePositive : ∀ h ∈ pre, isNot h.op = false)
    (tailPositive : ∀ h ∈ tail, isNot h.op = false) :
    ((cutForest shared (pre ++ g :: tail) n o).pinNot bit).evaluate (inputValues x) =
      some (forceWire pre tail o bit x) := by
  rw [cutForest_pinNot_value shared _ bit fan n o _ regular]
  rw [List.map_append, List.map_cons, pinGateNot_map_withoutNot pre bit prePositive,
    pinGateNot_map_withoutNot tail bit tailPositive]
  simp [pinGateNot, neg, phaseRun_append, phaseRun, forceWire, constantGate_eval]

lemma sideLeaves_disjoint (shared : Finset Nat) (all left right : List Nat)
    (uses : List.Sublist (left ++ right) all) (single : ∀ i, i ∉ shared → all.count i ≤ 1)
    (independent : ∀ i ∈ left, i ∉ shared) :
    Disjoint left.toFinset right.toFinset := by
  apply Finset.disjoint_left.mpr
  intro i inLeft inRight
  have hitLeft := List.mem_toFinset.mp inLeft
  have hitRight := List.mem_toFinset.mp inRight
  have ctLeft := List.count_pos_iff.mpr hitLeft
  have ctRight := List.count_pos_iff.mpr hitRight
  have combined := uses.count_le i
  rw [List.count_append] at combined
  have bound := single i (independent i hitLeft)
  omega

def blockAssignment (owner : Nat → Option Nat) (controls baseline : Nat → Bool) (wire : Nat) : Bool :=
  (owner wire).elim (baseline wire) controls

lemma blockAssignment_mono (owner : Nat → Option Nat) (baseline a b : Nat → Bool)
    (inc : ∀ i, a i = true → b i = true) :
    ∀ wire, blockAssignment owner a baseline wire = true →
      blockAssignment owner b baseline wire = true := by
  intro wire
  cases belongs : owner wire with
  | none => simp [blockAssignment, belongs]
  | some k => simpa [blockAssignment, belongs] using inc k

lemma blockAssignment_realizes {f : WireFormula} (full : FullFormula f)
    (positive : PositiveFormula f) (owner : Nat → Option Nat) (controls baseline : Nat → Bool)
    (block : Nat) (belongs : ∀ i ∈ formulaWires f, owner i = some block) :
    formulaValue (blockAssignment owner controls baseline) f = some (controls block) := by
  apply full.uniform positive
  intro i hi
  simp [blockAssignment, belongs i hi]

def markedFormula (shared : Finset Nat) : WireFormula → Bool
  | .nil => false
  | .node (.inl i) _ _ => decide (i ∈ shared)
  | .node (.inr op) a b => isNot op || markedFormula shared a || markedFormula shared b

lemma unmarkedFormula_details (shared : Finset Nat) {f : WireFormula} (full : FullFormula f)
    (quiet : markedFormula shared f = false) :
    PositiveFormula f ∧ (∀ i ∈ formulaWires f, i ∉ shared) ∧
      ∀ bit, pinFormulaNot bit f = f := by
  induction full with
  | input i =>
    refine ⟨trivial, ?_, fun _ => rfl⟩
    intro j hj
    have same : j = i := by simpa [formulaVar, formulaWires] using hj
    subst j
    simpa [markedFormula, formulaVar] using quiet
  | negate a ih =>
    simp [markedFormula, isNot] at quiet
  | @band a b fa fb ihA ihB =>
    have signs : markedFormula shared a = false ∧ markedFormula shared b = false := by
      simpa [markedFormula, isNot] using quiet
    obtain ⟨pa, wa, sa⟩ := ihA signs.1
    obtain ⟨pb, wb, sb⟩ := ihB signs.2
    refine ⟨⟨Or.inl rfl, pa, pb⟩, ?_, fun bit => ?_⟩
    · intro i hi
      exact (List.mem_append.mp hi).elim (wa i) (wb i)
    · simp [pinFormulaNot, isNot, sa bit, sb bit]
  | @bor a b fa fb ihA ihB =>
    have signs : markedFormula shared a = false ∧ markedFormula shared b = false := by
      simpa [markedFormula, isNot] using quiet
    obtain ⟨pa, wa, sa⟩ := ihA signs.1
    obtain ⟨pb, wb, sb⟩ := ihB signs.2
    refine ⟨⟨Or.inr rfl, pa, pb⟩, ?_, fun bit => ?_⟩
    · intro i hi
      exact (List.mem_append.mp hi).elim (wa i) (wb i)
    · simp [pinFormulaNot, isNot, sa bit, sb bit]

inductive ControlTree where
  | side (source : WireFormula)
  | wire (i : Nat)
  | invert (source : ControlTree)
  | join (op : GateOp) (left right : ControlTree)

def splitControls (shared : Finset Nat) (f : WireFormula) : ControlTree :=
  if markedFormula shared f then
    match f with
    | .nil => .side .nil
    | .node (.inl i) _ _ => .wire i
    | .node (.inr op) a b =>
      if isNot op then .invert (splitControls shared a)
      else .join op (splitControls shared a) (splitControls shared b)
  else .side f

def ControlTree.sides : ControlTree → List WireFormula
  | .side f => [f]
  | .wire _ => []
  | .invert c => c.sides
  | .join _ a b => a.sides ++ b.sides

def ControlTree.evaluate (wires : Nat → Bool) (controls : WireFormula → Option Bool)
    (pin : Option Bool) : ControlTree → Option Bool
  | .side f => controls f
  | .wire i => some (wires i)
  | .invert a => some (pin.getD (GateOp.not.eval ((a.evaluate wires controls pin).toList)))
  | .join op a b => some (op.eval
      ((a.evaluate wires controls pin).toList ++ (b.evaluate wires controls pin).toList))

def viewedFormula (pin : Option Bool) (f : WireFormula) : WireFormula :=
  pin.elim f (fun bit => pinFormulaNot bit f)

lemma constantFormula_value (bit : Bool) (x : Nat → Bool) :
    formulaValue x (formulaGate (constantGate bit)) = some bit := by
  cases bit <;> rfl

lemma splitControls_value (shared : Finset Nat) {f : WireFormula} (full : FullFormula f)
    (x : Nat → Bool) :
    ∀ pin, (splitControls shared f).evaluate x (formulaValue x) pin =
      formulaValue x (viewedFormula pin f) := by
  induction full with
  | input i =>
    intro pin
    cases pin <;> by_cases hit : i ∈ shared <;>
      simp [splitControls, formulaVar, markedFormula, hit, ControlTree.evaluate, viewedFormula,
        pinFormulaNot, formulaValue]
  | @negate a fa ih =>
    intro pin
    have shape : splitControls shared (.node (.inr .not) a .nil) =
        .invert (splitControls shared a) := by
      simp [splitControls, markedFormula, isNot]
    rw [shape, ControlTree.evaluate, ih pin]
    cases pin <;> simp [viewedFormula, formulaValue, pinFormulaNot, isNot, constantFormula_value]
  | @band a b fa fb ihA ihB =>
    intro pin
    let f : WireFormula := .node (.inr .and) a b
    change (splitControls shared f).evaluate x (formulaValue x) pin = formulaValue x (viewedFormula pin f)
    by_cases hit : markedFormula shared f = true
    · have shape : splitControls shared f = .join .and (splitControls shared a) (splitControls shared b) := by
        rw [splitControls, if_pos hit]
        rfl
      rw [shape, ControlTree.evaluate, ihA pin, ihB pin]
      cases pin <;> simp [f, viewedFormula, formulaValue, pinFormulaNot, isNot]
    · have quiet : markedFormula shared f = false := Bool.eq_false_iff.mpr hit
      have shape : splitControls shared f = .side f := by rw [splitControls, if_neg hit]
      obtain ⟨_, _, same⟩ := unmarkedFormula_details shared (FullFormula.band fa fb) quiet
      rw [shape, ControlTree.evaluate]
      cases pin with
      | none => rfl
      | some bit =>
        change formulaValue x f = formulaValue x (pinFormulaNot bit f)
        exact congrArg (formulaValue x) (same bit).symm
  | @bor a b fa fb ihA ihB =>
    intro pin
    let f : WireFormula := .node (.inr .or) a b
    change (splitControls shared f).evaluate x (formulaValue x) pin = formulaValue x (viewedFormula pin f)
    by_cases hit : markedFormula shared f = true
    · have shape : splitControls shared f = .join .or (splitControls shared a) (splitControls shared b) := by
        rw [splitControls, if_pos hit]
        rfl
      rw [shape, ControlTree.evaluate, ihA pin, ihB pin]
      cases pin <;> simp [f, viewedFormula, formulaValue, pinFormulaNot, isNot]
    · have quiet : markedFormula shared f = false := Bool.eq_false_iff.mpr hit
      have shape : splitControls shared f = .side f := by rw [splitControls, if_neg hit]
      obtain ⟨_, _, same⟩ := unmarkedFormula_details shared (FullFormula.bor fa fb) quiet
      rw [shape, ControlTree.evaluate]
      cases pin with
      | none => rfl
      | some bit =>
        change formulaValue x f = formulaValue x (pinFormulaNot bit f)
        exact congrArg (formulaValue x) (same bit).symm

lemma ControlTree.evaluate_congr (tree : ControlTree) (x : Nat → Bool) (pin : Option Bool)
    (a b : WireFormula → Option Bool) (agree : ∀ side ∈ tree.sides, a side = b side) :
    tree.evaluate x a pin = tree.evaluate x b pin := by
  induction tree with
  | side f => exact agree f (by simp [ControlTree.sides])
  | wire i => rfl
  | invert c ih =>
    simp only [ControlTree.evaluate, ih agree]
  | join op l r ihL ihR =>
    have left := ihL (fun side hs => agree side (List.mem_append_left _ hs))
    have right := ihR (fun side hs => agree side (List.mem_append_right _ hs))
    simp only [ControlTree.evaluate, left, right]

lemma splitControls_side_valid (shared : Finset Nat) {f : WireFormula} (full : FullFormula f) :
    ∀ p ∈ (splitControls shared f).sides, FullFormula p ∧ markedFormula shared p = false := by
  induction full with
  | input i =>
    intro p hp
    by_cases hit : i ∈ shared
    · simp [splitControls, formulaVar, markedFormula, hit, ControlTree.sides] at hp
    · have eq : p = formulaVar i := by
        simpa [splitControls, formulaVar, markedFormula, hit, ControlTree.sides] using hp
      subst p
      exact ⟨.input i, by simp [formulaVar, markedFormula, hit]⟩
  | @negate a fa ih =>
    intro p hp
    exact ih p (by simpa [splitControls, markedFormula, isNot, ControlTree.sides] using hp)
  | @band a b fa fb ihA ihB =>
    intro p hp
    let f : WireFormula := .node (.inr .and) a b
    change p ∈ (splitControls shared f).sides at hp
    by_cases hit : markedFormula shared f = true
    · have h : p ∈ (splitControls shared a).sides ∨ p ∈ (splitControls shared b).sides := by
        simpa [splitControls, f, hit, isNot, ControlTree.sides] using hp
      exact h.elim (ihA p) (ihB p)
    · rw [splitControls.eq_def, if_neg hit] at hp
      have eq : p = f := by simpa [ControlTree.sides] using hp
      subst p
      exact ⟨.band fa fb, Bool.eq_false_iff.mpr hit⟩
  | @bor a b fa fb ihA ihB =>
    intro p hp
    let f : WireFormula := .node (.inr .or) a b
    change p ∈ (splitControls shared f).sides at hp
    by_cases hit : markedFormula shared f = true
    · have h : p ∈ (splitControls shared a).sides ∨ p ∈ (splitControls shared b).sides := by
        simpa [splitControls, f, hit, isNot, ControlTree.sides] using hp
      exact h.elim (ihA p) (ihB p)
    · rw [splitControls.eq_def, if_neg hit] at hp
      have eq : p = f := by simpa [ControlTree.sides] using hp
      subst p
      exact ⟨.bor fa fb, Bool.eq_false_iff.mpr hit⟩

lemma splitControls_side_sublist (shared : Finset Nat) (f : WireFormula) :
    List.Sublist ((splitControls shared f).sides.flatMap formulaWires) (formulaWires f) := by
  induction f with
  | nil => simp [splitControls, markedFormula, ControlTree.sides, formulaWires]
  | node label a b ihA ihB =>
    let f : WireFormula := .node label a b
    change List.Sublist ((splitControls shared f).sides.flatMap formulaWires) (formulaWires f)
    by_cases hit : markedFormula shared f = true
    · rw [splitControls.eq_def, if_pos hit]
      cases label with
      | inl i => exact List.nil_sublist _
      | inr op =>
        change List.Sublist
          ((if isNot op then ControlTree.invert (splitControls shared a)
            else .join op (splitControls shared a) (splitControls shared b)).sides.flatMap formulaWires)
          (formulaWires a ++ formulaWires b)
        by_cases neg : isNot op = true
        · simpa [neg, ControlTree.sides] using
            ihA.trans (List.sublist_append_left (formulaWires a) (formulaWires b))
        · simpa [neg, ControlTree.sides, List.flatMap_append] using ihA.append ihB
    · rw [splitControls.eq_def, if_neg hit]
      simp [ControlTree.sides]

def CutForest.sides (shared : Finset Nat) (f : CutForest) : List WireFormula :=
  (splitControls shared f.output).sides ++
    f.definitions.flatMap (fun p => (splitControls shared p.2).sides)

lemma CutForest.sides_sublist (shared : Finset Nat) (f : CutForest) :
    List.Sublist ((f.sides shared).flatMap formulaWires) f.wires := by
  have defs (ds : List (Nat × WireFormula)) :
      List.Sublist
        ((ds.flatMap (fun p => (splitControls shared p.2).sides)).flatMap formulaWires)
        (ds.flatMap (fun p => formulaWires p.2)) := by
    induction ds with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.flatMap_cons, List.flatMap_append]
      exact (splitControls_side_sublist shared p.2).append ih
  simp only [CutForest.sides, CutForest.wires, List.flatMap_append]
  exact (splitControls_side_sublist shared f.output).append (defs f.definitions)

lemma CutForest.side_valid (shared : Finset Nat) (f : CutForest)
    (full : FullFormula f.output ∧ ∀ p ∈ f.definitions, FullFormula p.2) :
    ∀ side ∈ f.sides shared, FullFormula side ∧ markedFormula shared side = false := by
  intro side present
  rcases List.mem_append.mp present with main | defs
  · exact splitControls_side_valid shared full.1 side main
  · obtain ⟨p, hp, control⟩ := List.mem_flatMap.mp defs
    exact splitControls_side_valid shared (full.2 p hp) side control

lemma cutForest_side_inputs (shared : Finset Nat) (gs : List Gate) (fan : ∀ g ∈ gs, Fan g)
    (t o : Nat) (regular : RegularGates t gs) (inside : o < t + gs.length) :
    ∀ side ∈ (cutForest shared gs t o).sides shared, ∀ i ∈ formulaWires side, i < t := by
  intro side hm i hi
  let f := cutForest shared gs t o
  have ⟨full, unmarked⟩ := f.side_valid shared (cutForest_full shared gs t o regular) side hm
  have inWires := (f.sides_sublist shared).subset (List.mem_flatMap.mpr ⟨side, hm, hi⟩)
  have notShared := (unmarkedFormula_details shared full unmarked).2.1 i hi
  exact (cutForest_scope shared gs fan t o regular inside i inWires).resolve_right notShared

def evaluateControlDefinitions (shared : Finset Nat) (controls : WireFormula → Option Bool)
    (pin : Option Bool) : List (Nat × WireFormula) → (Nat → Bool) → Nat → Bool
  | [], x => x
  | (i, f) :: rest, x =>
    let value := ((splitControls shared f).evaluate x controls pin).getD false
    evaluateControlDefinitions shared controls pin rest (Function.update x i value)

lemma evaluateControlDefinitions_value (shared : Finset Nat) (pin : Option Bool) (t : Nat)
    (ds : List (Nat × WireFormula))
    (full : ∀ p ∈ ds, FullFormula p.2)
    (after : ∀ p ∈ ds, t ≤ p.1)
    (scope : ∀ p ∈ ds, ∀ side ∈ (splitControls shared p.2).sides, ∀ i ∈ formulaWires side, i < t)
    (inputs : Nat → Bool) :
    ∀ x, (∀ i < t, x i = inputs i) →
      evaluateControlDefinitions shared (formulaValue inputs) pin ds x =
        evaluateDefinitions (ds.map (fun p => (p.1, viewedFormula pin p.2))) x := by
  induction ds with
  | nil => intro x past; rfl
  | cons p ds ih =>
    intro x past
    obtain ⟨wire, body⟩ := p
    have atWire : t ≤ wire := after (wire, body) List.mem_cons_self
    have head : (splitControls shared body).evaluate x (formulaValue inputs) pin =
        formulaValue x (viewedFormula pin body) := by
      rw [← splitControls_value shared (full (wire, body) List.mem_cons_self) x pin]
      apply ControlTree.evaluate_congr
      intro side hs
      apply formulaValue_agree
      intro i hi
      exact (past i (scope (wire, body) List.mem_cons_self side hs i hi)).symm
    simp only [evaluateControlDefinitions, List.map_cons, evaluateDefinitions, head, formulaBool]
    apply ih (fun p hp => full p (List.mem_cons_of_mem _ hp))
      (fun p hp => after p (List.mem_cons_of_mem _ hp))
      (fun p hp => scope p (List.mem_cons_of_mem _ hp))
    intro i early
    rw [Function.update_of_ne (by omega : i ≠ wire)]
    exact past i early

def CutForest.evaluateControls (f : CutForest) (shared : Finset Nat)
    (controls : WireFormula → Option Bool) (pin : Option Bool) (x : Nat → Bool) : Option Bool :=
  (splitControls shared f.output).evaluate
    (evaluateControlDefinitions shared controls pin f.definitions x) controls pin

def CutForest.view (pin : Option Bool) (f : CutForest) : CutForest :=
  ⟨f.definitions.map (fun p => (p.1, viewedFormula pin p.2)), viewedFormula pin f.output⟩

lemma CutForest.evaluateControls_value (f : CutForest) (shared : Finset Nat) (t : Nat)
    (full : FullFormula f.output ∧ ∀ p ∈ f.definitions, FullFormula p.2)
    (after : ∀ p ∈ f.definitions, t ≤ p.1)
    (scope : ∀ side ∈ f.sides shared, ∀ i ∈ formulaWires side, i < t)
    (pin : Option Bool) (x : Nat → Bool) :
    f.evaluateControls shared (formulaValue x) pin x = (f.view pin).evaluate x := by
  have defs : ∀ p ∈ f.definitions, ∀ side ∈ (splitControls shared p.2).sides,
      ∀ i ∈ formulaWires side, i < t := by
    intro p hp side use
    exact scope side (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, use⟩))
  simp only [CutForest.evaluateControls, CutForest.view, CutForest.evaluate]
  rw [evaluateControlDefinitions_value shared pin t f.definitions full.2 after defs x x (by simp)]
  let state := evaluateDefinitions (f.definitions.map fun p => (p.1, viewedFormula pin p.2)) x
  change (splitControls shared f.output).evaluate state (formulaValue x) pin =
    formulaValue state (viewedFormula pin f.output)
  rw [← splitControls_value shared full.1 state pin]
  apply ControlTree.evaluate_congr
  intro side hs
  apply formulaValue_agree
  intro i hi
  have early := scope side (List.mem_append_left _ hs) i hi
  symm
  apply evaluateDefinitions_keepBefore _ t _ i early
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact after q hq

lemma FullFormula.wires_nonempty {f : WireFormula} (full : FullFormula f) :
    formulaWires f ≠ [] := by
  induction full with
  | input i => simp [formulaVar, formulaWires]
  | negate a ih => simpa [formulaWires] using ih
  | band a b ihA ihB => simp [formulaWires, ihA]
  | bor a b ihA ihB => simp [formulaWires, ihA]

lemma cutForest_side_unique {n : Nat} (gs : List Gate) (o : Nat)
    (fan : ∀ g ∈ gs, Fan g) (regular : RegularGates n gs) (last : o = n + gs.length - 1)
    (out : n ≤ o) (nonempty : gs ≠ []) (minimal : ¬ CanShorten n gs o) :
    let shared := sharedReferences gs
    let forest := cutForest shared gs n o
    ((forest.sides shared).flatMap formulaWires).Nodup := by
  intro shared forest
  apply List.nodup_iff_count_le_one.mpr
  intro i
  by_cases member : i ∈ (forest.sides shared).flatMap formulaWires
  · obtain ⟨f, hf, leaf⟩ := List.mem_flatMap.mp member
    have ⟨full, quiet⟩ := forest.side_valid shared (cutForest_full shared gs n o regular) f hf
    have unshared := (unmarkedFormula_details shared full quiet).2.1 i leaf
    exact ((forest.sides_sublist shared).count_le i).trans
      (minimalForest_single_use gs o fan regular last out nonempty minimal i unshared)
  · simp [List.count_eq_zero_of_not_mem member]

def sideOwner : List WireFormula → Nat → Option Nat
  | [], _ => none
  | f :: fs, i =>
    if i ∈ formulaWires f then some 0 else (sideOwner fs i).map Nat.succ

lemma sideOwner_getElem (sides : List WireFormula) (unique : (sides.flatMap formulaWires).Nodup) :
    ∀ j (within : j < sides.length) i, i ∈ formulaWires sides[j] → sideOwner sides i = some j := by
  induction sides with
  | nil => intro j within i hi; simp at within
  | cons f fs ih =>
    intro j within i hi
    cases j with
    | zero =>
      change i ∈ formulaWires f at hi
      simp [sideOwner, hi]
    | succ j =>
      have tailBound : j < fs.length := by simpa using within
      change i ∈ formulaWires fs[j] at hi
      have inTail : i ∈ fs.flatMap formulaWires :=
        List.mem_flatMap.mpr ⟨fs[j], List.getElem_mem tailBound, hi⟩
      have disjoint : i ∉ formulaWires f := by
        intro inHead
        have lc := List.count_pos_iff.mpr inHead
        have rc := List.count_pos_iff.mpr inTail
        have bound := List.nodup_iff_count_le_one.mp unique i
        simp only [List.flatMap_cons, List.count_append] at bound
        omega
      have fsUnique : (fs.flatMap formulaWires).Nodup := by
        apply List.Nodup.sublist (List.sublist_append_right (formulaWires f) _)
        simpa only [List.flatMap_cons] using unique
      simp [sideOwner, disjoint, ih fsUnique j tailBound i hi]

def sideSetting (sides : List WireFormula) (bits : Nat → Bool) (f : WireFormula) : Option Bool := do
  let leaf ← (formulaWires f).head?
  let block ← sideOwner sides leaf
  pure (bits block)

lemma sideSetting_realize (shared : Finset Nat) (forest : CutForest)
    (full : FullFormula forest.output ∧ ∀ p ∈ forest.definitions, FullFormula p.2)
    (unique : ((forest.sides shared).flatMap formulaWires).Nodup) (values baseline : Nat → Bool) :
    ∀ f ∈ forest.sides shared,
      formulaValue (blockAssignment (sideOwner (forest.sides shared)) values baseline) f =
        sideSetting (forest.sides shared) values f := by
  intro f present
  obtain ⟨hf, quiet⟩ := forest.side_valid shared full f present
  obtain ⟨j, within, atIndex⟩ := List.mem_iff_getElem.mp present
  have own (i : Nat) (hi : i ∈ formulaWires f) : sideOwner (forest.sides shared) i = some j :=
    sideOwner_getElem _ unique j within i (atIndex.symm ▸ hi)
  have realized := blockAssignment_realizes hf (unmarkedFormula_details shared hf quiet).1
    (sideOwner (forest.sides shared)) values baseline j own
  rw [realized]
  cases ls : formulaWires f with
  | nil => exact (hf.wires_nonempty ls).elim
  | cons first rest =>
    have known := own first (by simp [ls])
    simp [sideSetting, ls, known]

def ControlTree.wireLeaves : ControlTree → List Nat
  | .side _ => []
  | .wire i => [i]
  | .invert c => c.wireLeaves
  | .join _ a b => a.wireLeaves ++ b.wireLeaves

def ControlTree.inversions : ControlTree → Nat
  | .side _ | .wire _ => 0
  | .invert a => a.inversions + 1
  | .join _ a b => a.inversions + b.inversions

lemma splitControls_inversions (shared : Finset Nat) {f : WireFormula} (full : FullFormula f) :
    (splitControls shared f).inversions = formulaWeight (fun op => if isNot op then 1 else 0) f := by
  have quiet {body : WireFormula} (mark : markedFormula shared body = false) :
      (splitControls shared body).inversions = 0 := by
    cases body with
    | nil => rfl
    | node label left right =>
      cases label <;> simp [splitControls, mark, ControlTree.inversions]
  induction full with
  | input i =>
    by_cases member : i ∈ shared <;>
      simp [splitControls, markedFormula, formulaVar, formulaWeight, ControlTree.inversions, member]
  | @negate a ready ih =>
    have marked : markedFormula shared (.node (.inr .not) a .nil) = true := by
      simp [markedFormula, isNot]
    rw [splitControls, if_pos marked]
    simp [isNot, ControlTree.inversions, formulaWeight, ih, Nat.add_comm]
  | @band a b left right ihA ihB =>
    by_cases marked : markedFormula shared (.node (.inr .and) a b) = true
    · rw [splitControls, if_pos marked]
      simp [isNot, ControlTree.inversions, formulaWeight, ihA, ihB]
    · have unmarked : markedFormula shared a = false ∧ markedFormula shared b = false := by
        simpa [markedFormula, isNot] using Bool.eq_false_of_not_eq_true marked
      rw [quiet (Bool.eq_false_of_not_eq_true marked), formulaWeight, ← ihA, ← ihB]
      simp [isNot, quiet unmarked.1, quiet unmarked.2]
  | @bor a b left right ihA ihB =>
    by_cases marked : markedFormula shared (.node (.inr .or) a b) = true
    · rw [splitControls, if_pos marked]
      simp [isNot, ControlTree.inversions, formulaWeight, ihA, ihB]
    · have unmarked : markedFormula shared a = false ∧ markedFormula shared b = false := by
        simpa [markedFormula, isNot] using Bool.eq_false_of_not_eq_true marked
      rw [quiet (Bool.eq_false_of_not_eq_true marked), formulaWeight, ← ihA, ← ihB]
      simp [isNot, quiet unmarked.1, quiet unmarked.2]

lemma splitControls_wireLeaves (shared : Finset Nat) {f : WireFormula} (full : FullFormula f) :
    (splitControls shared f).wireLeaves = (formulaWires f).filter (fun i => decide (i ∈ shared)) := by
  have quiet {body : WireFormula} (ready : FullFormula body) (mark : markedFormula shared body = false) :
      (formulaWires body).filter (fun i => decide (i ∈ shared)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simpa using (unmarkedFormula_details shared ready mark).2.1 i hi
  induction full with
  | input i =>
    by_cases member : i ∈ shared <;>
      simp [splitControls, markedFormula, formulaVar, ControlTree.wireLeaves, formulaWires, member]
  | @negate a good ih =>
    have marked : markedFormula shared (.node (.inr .not) a .nil) = true := by
      simp [markedFormula, isNot]
    rw [splitControls, if_pos marked]
    simpa [isNot, ControlTree.wireLeaves, formulaWires] using ih
  | @band a b left right ihA ihB =>
    by_cases marked : markedFormula shared (.node (.inr .and) a b) = true
    · rw [splitControls, if_pos marked]
      simp [isNot, ControlTree.wireLeaves, formulaWires, List.filter_append, ihA, ihB]
    · rw [splitControls, if_neg marked, ControlTree.wireLeaves]
      exact (quiet (.band left right) (Bool.eq_false_of_not_eq_true marked)).symm
  | @bor a b left right ihA ihB =>
    by_cases marked : markedFormula shared (.node (.inr .or) a b) = true
    · rw [splitControls, if_pos marked]
      simp [isNot, ControlTree.wireLeaves, formulaWires, List.filter_append, ihA, ihB]
    · rw [splitControls, if_neg marked, ControlTree.wireLeaves]
      exact (quiet (.bor left right) (Bool.eq_false_of_not_eq_true marked)).symm

lemma splitControls_wire_source (shared : Finset Nat) (f : WireFormula) :
    ∀ i ∈ (splitControls shared f).wireLeaves, i ∈ shared ∧ i ∈ formulaWires f := by
  induction f with
  | nil => simp [splitControls, markedFormula, ControlTree.wireLeaves]
  | node lbl a b ihA ihB =>
    intro i used
    cases lbl with
    | inl j =>
      by_cases known : j ∈ shared
      · have eq : i = j := by simpa [splitControls, markedFormula, known, ControlTree.wireLeaves] using used
        subst i
        exact ⟨known, by simp [formulaWires]⟩
      · simp [splitControls, markedFormula, known, ControlTree.wireLeaves] at used
    | inr op =>
      by_cases hit : markedFormula shared (.node (.inr op) a b) = true
      · rw [splitControls, if_pos hit] at used
        by_cases neg : isNot op = true
        · obtain ⟨active, source⟩ := ihA i (by simpa [neg, ControlTree.wireLeaves] using used)
          exact ⟨active, List.mem_append_left _ source⟩
        · simp [neg, ControlTree.wireLeaves] at used
          rcases used with left | right
          · obtain ⟨active, source⟩ := ihA i left
            exact ⟨active, List.mem_append_left _ source⟩
          · obtain ⟨active, source⟩ := ihB i right
            exact ⟨active, List.mem_append_right _ source⟩
      · simp [splitControls, hit, ControlTree.wireLeaves] at used

lemma splitControls_wire_shared (shared : Finset Nat) (f : WireFormula) :
    ∀ i ∈ (splitControls shared f).wireLeaves, i ∈ shared :=
  fun i used => (splitControls_wire_source shared f i used).1

lemma ControlTree.evaluate_wire_agree (tree : ControlTree) (x y : Nat → Bool)
    (controls : WireFormula → Option Bool) (pin : Option Bool)
    (agree : ∀ i ∈ tree.wireLeaves, x i = y i) :
    tree.evaluate x controls pin = tree.evaluate y controls pin := by
  induction tree with
  | side f => rfl
  | wire i => exact congrArg some (agree i (by simp [ControlTree.wireLeaves]))
  | invert c ih => simp only [ControlTree.evaluate, ih agree]
  | join op l r ihL ihR =>
    have left := ihL (fun i hi => agree i (List.mem_append_left _ hi))
    have right := ihR (fun i hi => agree i (List.mem_append_right _ hi))
    simp only [ControlTree.evaluate, left, right]

lemma evaluateControlDefinitions_agree (shared : Finset Nat) (ds : List (Nat × WireFormula))
    (a b : WireFormula → Option Bool) (pin : Option Bool)
    (agreeControls : ∀ p ∈ ds, ∀ f ∈ (splitControls shared p.2).sides, a f = b f) :
    ∀ x y, AgreeOn shared x y →
      AgreeOn shared (evaluateControlDefinitions shared a pin ds x)
        (evaluateControlDefinitions shared b pin ds y) := by
  induction ds with
  | nil => intro x y agree; exact agree
  | cons p rest ih =>
    intro x y agree
    obtain ⟨wire, body⟩ := p
    let tree := splitControls shared body
    have same : tree.evaluate x a pin = tree.evaluate y b pin :=
      (tree.evaluate_wire_agree x y a pin (fun i hi => agree i (splitControls_wire_shared shared body i hi))).trans
        (tree.evaluate_congr y pin a b (agreeControls (wire, body) List.mem_cons_self))
    simp only [evaluateControlDefinitions]
    apply ih (fun p hp => agreeControls p (List.mem_cons_of_mem _ hp))
    intro i member
    by_cases here : i = wire
    · subst i
      simpa only [Function.update_self] using congrArg (fun s => s.getD false) same
    · simpa only [Function.update_of_ne here] using agree i member

lemma CutForest.evaluateControls_agree (forest : CutForest) (shared : Finset Nat)
    (a b : WireFormula → Option Bool) (pin : Option Bool) (x y : Nat → Bool)
    (controls : ∀ f ∈ forest.sides shared, a f = b f) (wires : AgreeOn shared x y) :
    forest.evaluateControls shared a pin x = forest.evaluateControls shared b pin y := by
  let tree := splitControls shared forest.output
  let s := evaluateControlDefinitions shared a pin forest.definitions x
  let t := evaluateControlDefinitions shared b pin forest.definitions y
  have agree : AgreeOn shared s t :=
    evaluateControlDefinitions_agree shared forest.definitions a b pin
      (fun p hp f hf => controls f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hf⟩))) _ _ wires
  exact (tree.evaluate_wire_agree s t a pin
    (fun i hi => agree i (splitControls_wire_shared shared forest.output i hi))).trans
      (tree.evaluate_congr t pin a b (fun f hf => controls f (List.mem_append_left _ hf)))

lemma sideOwner_none_of_absent (sides : List WireFormula) (i : Nat)
    (absent : i ∉ sides.flatMap formulaWires) : sideOwner sides i = none := by
  induction sides with
  | nil => rfl
  | cons f rest ih =>
    have head : i ∉ formulaWires f := fun h => absent (List.mem_append_left _ h)
    have tail : i ∉ rest.flatMap formulaWires := fun h => absent (List.mem_append_right _ h)
    simp [sideOwner, head, ih tail]

lemma CutForest.abstractSides_exact (forest : CutForest) (shared : Finset Nat) (t : Nat)
    (full : FullFormula forest.output ∧ ∀ p ∈ forest.definitions, FullFormula p.2)
    (after : ∀ p ∈ forest.definitions, t ≤ p.1)
    (scope : ∀ side ∈ forest.sides shared, ∀ i ∈ formulaWires side, i < t)
    (unique : ((forest.sides shared).flatMap formulaWires).Nodup)
    (pin : Option Bool) (settings baseline : Nat → Bool) :
    forest.evaluateControls shared (sideSetting (forest.sides shared) settings) pin baseline =
      (forest.view pin).evaluate (blockAssignment (sideOwner (forest.sides shared)) settings baseline) := by
  let original := blockAssignment (sideOwner (forest.sides shared)) settings baseline
  have controls : ∀ f ∈ forest.sides shared,
      sideSetting (forest.sides shared) settings f = formulaValue original f :=
    fun f hf => (sideSetting_realize shared forest full unique settings baseline f hf).symm
  have sharedSame : AgreeOn shared baseline original := by
    intro i hi
    have absent : i ∉ (forest.sides shared).flatMap formulaWires := by
      intro used
      obtain ⟨p, hp, leaf⟩ := List.mem_flatMap.mp used
      have ⟨body, quiet⟩ := forest.side_valid shared full p hp
      exact (unmarkedFormula_details shared body quiet).2.1 i leaf hi
    simp [original, blockAssignment, sideOwner_none_of_absent _ _ absent]
  exact (forest.evaluateControls_agree shared _ _ pin baseline original controls sharedSame).trans
    (forest.evaluateControls_value shared t full after scope pin original)

lemma blockAssignment_both_mono (owner : Nat → Option Nat) (a a' b b' : Nat → Bool)
    (controlOrder : ∀ i, a i = true → a' i = true)
    (inputOrder : ∀ i, b i = true → b' i = true) :
    ∀ i, blockAssignment owner a b i = true → blockAssignment owner a' b' i = true := by
  intro i
  cases belongs : owner i with
  | none => simpa [blockAssignment, belongs] using inputOrder i
  | some k => simpa [blockAssignment, belongs] using controlOrder k

lemma FullFormula.hasValue {f : WireFormula} (full : FullFormula f) (x : Nat → Bool) :
    ∃ value : Bool, formulaValue x f = some value := by
  cases full with
  | input i => exact ⟨x i, rfl⟩
  | negate a => exact ⟨_, rfl⟩
  | band a b => exact ⟨_, rfl⟩
  | bor a b => exact ⟨_, rfl⟩

def recordSideSettings (sides : List WireFormula) (x : Nat → Bool) (block : Nat) : Bool :=
  (sides[block]?.bind (formulaValue x)).getD false

lemma sideSetting_record (sides : List WireFormula) (unique : (sides.flatMap formulaWires).Nodup)
    (x : Nat → Bool) {f : WireFormula} (full : FullFormula f) (present : f ∈ sides) :
    sideSetting sides (recordSideSettings sides x) f = formulaValue x f := by
  obtain ⟨j, inRange, atIndex⟩ := List.mem_iff_getElem.mp present
  obtain ⟨value, result⟩ := full.hasValue x
  cases hs : formulaWires f with
  | nil => exact (full.wires_nonempty hs).elim
  | cons first rest =>
    have member : first ∈ formulaWires sides[j] := by
      rw [atIndex, hs]
      simp
    have owner := sideOwner_getElem sides unique j inRange first member
    have frame : sides[j]? = some f := by
      rw [List.getElem?_eq_getElem inRange, atIndex]
    simp [sideSetting, hs, owner, recordSideSettings, frame, result]

lemma CutForest.evaluate_recorded (forest : CutForest) (shared : Finset Nat) (t : Nat)
    (full : FullFormula forest.output ∧ ∀ p ∈ forest.definitions, FullFormula p.2)
    (after : ∀ p ∈ forest.definitions, t ≤ p.1)
    (scope : ∀ side ∈ forest.sides shared, ∀ i ∈ formulaWires side, i < t)
    (unique : ((forest.sides shared).flatMap formulaWires).Nodup) (pin : Option Bool) (x : Nat → Bool) :
    forest.evaluateControls shared (sideSetting (forest.sides shared)
      (recordSideSettings (forest.sides shared) x)) pin x = (forest.view pin).evaluate x := by
  refine (forest.evaluateControls_agree shared _ (formulaValue x) pin x x ?_ (fun _ _ => rfl)).trans
    (forest.evaluateControls_value shared t full after scope pin x)
  intro f hf
  exact sideSetting_record _ unique x (forest.side_valid shared full f hf).1 hf

lemma inputValues_of_default {n : Nat} (x : Nat → Bool) (outside : ∀ i, n ≤ i → x i = false) :
    inputValues (fun i : Fin n => x i.val) = x := by
  funext i
  by_cases inside : i < n
  · exact inputValues_at (fun j : Fin n => x j.val) ⟨i, inside⟩
  · have large := Nat.le_of_not_gt inside
    rw [defaultInput (fun j : Fin n => x j.val) i large, outside i large]

lemma blockAssignment_default {n : Nat} (sides : List WireFormula) (settings : Nat → Bool) (base : Fin n → Bool)
    (scope : ∀ f ∈ sides, ∀ i ∈ formulaWires f, i < n) :
    ∀ i, n ≤ i → blockAssignment (sideOwner sides) settings (inputValues base) i = false := by
  intro i outside
  have absent : i ∉ sides.flatMap formulaWires := by
    intro member
    obtain ⟨f, hf, hi⟩ := List.mem_flatMap.mp member
    exact (Nat.not_lt_of_ge outside) (scope f hf i hi)
  simp [blockAssignment, sideOwner_none_of_absent _ _ absent, defaultInput base i outside]

lemma CutForest.abstractSides_monotone (forest : CutForest) (shared : Finset Nat) (t : Nat)
    (full : FullFormula forest.output ∧ ∀ p ∈ forest.definitions, FullFormula p.2)
    (after : ∀ p ∈ forest.definitions, t ≤ p.1)
    (scope : ∀ side ∈ forest.sides shared, ∀ i ∈ formulaWires side, i < t)
    (unique : ((forest.sides shared).flatMap formulaWires).Nodup)
    (monotone : ∀ a b : Fin t → Bool, (∀ i, a i = true → b i = true) →
      forest.evaluate (inputValues a) = some true → forest.evaluate (inputValues b) = some true)
    (settings settings' : Nat → Bool) (base base' : Fin t → Bool)
    (sideOrder : ∀ i, settings i = true → settings' i = true)
    (baseOrder : ∀ i, base i = true → base' i = true) :
    forest.evaluateControls shared (sideSetting (forest.sides shared) settings) none (inputValues base) = some true →
      forest.evaluateControls shared (sideSetting (forest.sides shared) settings') none (inputValues base') = some true := by
  let owner := sideOwner (forest.sides shared)
  let a := blockAssignment owner settings (inputValues base)
  let b := blockAssignment owner settings' (inputValues base')
  have aInput := inputValues_of_default a (blockAssignment_default _ settings base scope)
  have bInput := inputValues_of_default b (blockAssignment_default _ settings' base' scope)
  have increasing := blockAssignment_both_mono owner settings settings' (inputValues base)
    (inputValues base') sideOrder (inputValues_increasing base base' baseOrder)
  rw [forest.abstractSides_exact shared t full after scope unique none,
    forest.abstractSides_exact shared t full after scope unique none]
  have noPin : forest.view none = forest := by
    cases forest
    simp [CutForest.view, viewedFormula]
  rw [noPin]
  change forest.evaluate a = some true → forest.evaluate b = some true
  rw [← aInput, ← bInput]
  exact monotone _ _ (fun i => increasing i.val)

lemma sideCount_le_leaves (sides : List WireFormula)
    (full : ∀ f ∈ sides, FullFormula f) : sides.length ≤ (sides.flatMap formulaWires).length := by
  induction sides with
  | nil => simp
  | cons f rest ih =>
    have nonempty := (full f List.mem_cons_self).wires_nonempty
    have positive : 0 < (formulaWires f).length := by
      cases hw : formulaWires f with
      | nil => exact (nonempty hw).elim
      | cons u us => simp
    have tail := ih (fun g hg => full g (List.mem_cons_of_mem _ hg))
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

def HasGateRoot : WireFormula → Prop
  | .node (.inr _) _ _ => True
  | _ => False

lemma formulaGate_hasGateRoot (g : Gate) : HasGateRoot (formulaGate g) := by
  unfold formulaGate
  split <;> trivial

lemma formulaReplace_hasGateRoot (i : Nat) (r f : WireFormula) (root : HasGateRoot f) :
    HasGateRoot (formulaReplace i r f) := by
  cases f with
  | nil => exact root.elim
  | node label left right =>
    cases label with
    | inl wire => exact root.elim
    | inr op => trivial

lemma cutForest_definition_roots (shared : Finset Nat) (gs : List Gate) :
    ∀ t o, ∀ p ∈ (cutForest shared gs t o).definitions, HasGateRoot p.2 := by
  induction gs with
  | nil => simp [cutForest]
  | cons g gs ih =>
    intro t o p member
    by_cases cut : t ∈ shared
    · simp only [cutForest, cut, ↓reduceIte, List.mem_cons] at member
      rcases member with rfl | older
      · exact formulaGate_hasGateRoot g
      · exact ih (t + 1) o p older
    · simp only [cutForest, cut, ↓reduceIte, CutForest.replace] at member
      obtain ⟨q, present, rfl⟩ := List.mem_map.mp member
      exact formulaReplace_hasGateRoot t (formulaGate g) q.2 (ih (t + 1) o q present)

lemma FullFormula.quietGate_has_two_wires (shared : Finset Nat) {f : WireFormula} (full : FullFormula f)
    (quiet : markedFormula shared f = false) (root : HasGateRoot f) : 2 ≤ (formulaWires f).length := by
  cases full with
  | input i => exact root.elim
  | negate a => simp [markedFormula, isNot] at quiet
  | band a b =>
    have left := List.length_pos_iff.mpr a.wires_nonempty
    have right := List.length_pos_iff.mpr b.wires_nonempty
    simp only [formulaWires, List.length_append]
    omega
  | bor a b =>
    have left := List.length_pos_iff.mpr a.wires_nonempty
    have right := List.length_pos_iff.mpr b.wires_nonempty
    simp only [formulaWires, List.length_append]
    omega

def portDefinitionCount (shared : Finset Nat) (definitions : List (Nat × WireFormula)) : Nat :=
  (definitions.filter fun p => !markedFormula shared p.2).length

lemma definitionSides_cost (shared : Finset Nat) (definitions : List (Nat × WireFormula))
    (full : ∀ p ∈ definitions, FullFormula p.2)
    (roots : ∀ p ∈ definitions, HasGateRoot p.2) :
    let sides := definitions.flatMap fun p => (splitControls shared p.2).sides
    sides.length + portDefinitionCount shared definitions ≤ (sides.flatMap formulaWires).length := by
  induction definitions with
  | nil => simp [portDefinitionCount]
  | cons p rest ih =>
    have pFull := full p List.mem_cons_self
    have pRoot := roots p List.mem_cons_self
    have tail := ih (fun q hq => full q (List.mem_cons_of_mem _ hq))
      (fun q hq => roots q (List.mem_cons_of_mem _ hq))
    have basic := sideCount_le_leaves (splitControls shared p.2).sides
      (fun f hf => (splitControls_side_valid shared pFull f hf).1)
    simp only [portDefinitionCount] at tail
    by_cases quiet : markedFormula shared p.2 = false
    · have extra := pFull.quietGate_has_two_wires shared quiet pRoot
      have head : (splitControls shared p.2).sides = [p.2] := by
        cases body : p.2 with
        | nil => rfl
        | node label left right =>
          have noMark : ¬ markedFormula shared (.node label left right) = true := by
            have q : markedFormula shared (.node label left right) = false := by
              simpa only [body] using quiet
            simp [q]
          cases label <;> rw [splitControls, if_neg noMark] <;> rfl
      simp only [portDefinitionCount, List.filter_cons, quiet, Bool.not_false, ↓reduceIte,
        List.length_cons, List.flatMap_cons, List.flatMap_append, List.length_append,
        head, List.flatMap_nil, List.append_nil, List.length_nil]
      omega
    · have marked : markedFormula shared p.2 = true := Bool.eq_true_of_not_eq_false quiet
      simp only [portDefinitionCount, List.filter_cons, marked, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.flatMap_cons, List.flatMap_append, List.length_append]
      omega

lemma CutForest.abstractSideWires_dimension (forest : CutForest) (shared : Finset Nat) (t : Nat)
    (full : FullFormula forest.output ∧ ∀ p ∈ forest.definitions, FullFormula p.2)
    (scope : ∀ side ∈ forest.sides shared, ∀ i ∈ formulaWires side, i < t)
    (unique : ((forest.sides shared).flatMap formulaWires).Nodup) :
    ((forest.sides shared).flatMap formulaWires).length + (shared ∩ Finset.range t).card ≤ t := by
  let sideWires := ((forest.sides shared).flatMap formulaWires).toFinset
  let sharedInputs := shared ∩ Finset.range t
  have within : sideWires ⊆ Finset.range t := by
    intro i hi
    obtain ⟨f, hf, leaf⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (scope f hf i leaf)
  have disjoint : Disjoint sideWires sharedInputs := by
    apply Finset.disjoint_left.mpr
    intro i hi hs
    obtain ⟨f, hf, leaf⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
    have ⟨good, quiet⟩ := forest.side_valid shared full f hf
    exact (unmarkedFormula_details shared good quiet).2.1 i leaf (Finset.mem_inter.mp hs).1
  have inputSubset : sharedInputs ⊆ Finset.range t := fun _ hi => (Finset.mem_inter.mp hi).2
  have cap := Finset.card_le_card (Finset.union_subset within inputSubset)
  change (sideWires ∪ sharedInputs).card ≤ _ at cap
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_range] at cap
  have cardinal : sideWires.card = ((forest.sides shared).flatMap formulaWires).length :=
    List.toFinset_card_of_nodup unique
  change ((forest.sides shared).flatMap formulaWires).length + sharedInputs.card ≤ t
  omega

lemma CutForest.abstractSides_dimension (forest : CutForest) (shared : Finset Nat) (t : Nat)
    (full : FullFormula forest.output ∧ ∀ p ∈ forest.definitions, FullFormula p.2)
    (scope : ∀ side ∈ forest.sides shared, ∀ i ∈ formulaWires side, i < t)
    (unique : ((forest.sides shared).flatMap formulaWires).Nodup) :
    (forest.sides shared).length + (shared ∩ Finset.range t).card ≤ t := by
  have cap := forest.abstractSideWires_dimension shared t full scope unique
  have cost := sideCount_le_leaves (forest.sides shared) (fun f hf => (forest.side_valid shared full f hf).1)
  omega

private lemma CutForest.abstractSides_gate_dimension (forest : CutForest) (shared : Finset Nat) (t : Nat)
    (full : FullFormula forest.output ∧ ∀ p ∈ forest.definitions, FullFormula p.2)
    (roots : ∀ p ∈ forest.definitions, HasGateRoot p.2)
    (scope : ∀ side ∈ forest.sides shared, ∀ i ∈ formulaWires side, i < t)
    (unique : ((forest.sides shared).flatMap formulaWires).Nodup) :
    (forest.sides shared).length + portDefinitionCount shared forest.definitions +
      (shared ∩ Finset.range t).card ≤ t := by
  have cap := forest.abstractSideWires_dimension shared t full scope unique
  have outCost := sideCount_le_leaves (splitControls shared forest.output).sides
    (fun f hf => (splitControls_side_valid shared full.1 f hf).1)
  have defsCost := definitionSides_cost shared forest.definitions full.2 roots
  simp only [CutForest.sides, List.length_append, List.flatMap_append] at cap ⊢
  omega

lemma cutForest_abstractSides_gate_dimension (shared : Finset Nat) (gs : List Gate) (t o : Nat)
    (regular : RegularGates t gs)
    (scope : ∀ side ∈ (cutForest shared gs t o).sides shared, ∀ i ∈ formulaWires side, i < t)
    (unique : (((cutForest shared gs t o).sides shared).flatMap formulaWires).Nodup) :
    let forest := cutForest shared gs t o
    (forest.sides shared).length + portDefinitionCount shared forest.definitions +
      (shared ∩ Finset.range t).card ≤ t :=
  (cutForest shared gs t o).abstractSides_gate_dimension shared t
    (cutForest_full shared gs t o regular) (cutForest_definition_roots shared gs t o) scope unique

def sideIndex (sides : List WireFormula) (f : WireFormula) : Option Nat :=
  (formulaWires f).head?.bind (sideOwner sides)

lemma sideSetting_of_index (sides : List WireFormula) (settings : Nat → Bool) (f : WireFormula) :
    sideSetting sides settings f = (sideIndex sides f).map settings := by
  cases head : (formulaWires f).head? with
  | none => simp [sideSetting, sideIndex, head]
  | some i =>
    cases assigned : sideOwner sides i <;> simp [sideSetting, sideIndex, head, assigned]

inductive IndexedControlTree where
  | port (index : Option Nat)
  | reference (index : Nat)
  | invert (input : IndexedControlTree)
  | join (op : GateOp) (left right : IndexedControlTree)

def ControlTree.index (ports : List WireFormula) (wireName : Nat → Nat) :
    ControlTree → IndexedControlTree
  | .side f => .port (sideIndex ports f)
  | .wire i => .reference (wireName i)
  | .invert source => .invert (source.index ports wireName)
  | .join op a b => .join op (a.index ports wireName) (b.index ports wireName)

def IndexedControlTree.referenceLeaves : IndexedControlTree → List Nat
  | .port _ => []
  | .reference i => [i]
  | .invert a => a.referenceLeaves
  | .join _ a b => a.referenceLeaves ++ b.referenceLeaves

lemma ControlTree.index_referenceLeaves (tree : ControlTree) (ports : List WireFormula)
    (wireName : Nat → Nat) :
    (tree.index ports wireName).referenceLeaves = tree.wireLeaves.map wireName := by
  induction tree <;>
    simp [ControlTree.index, ControlTree.wireLeaves, IndexedControlTree.referenceLeaves, *]

lemma CutForest.index_referenceLeaves (forest : CutForest) (shared : Finset Nat)
    (wireName : Nat → Nat)
    (full : FullFormula forest.output ∧ ∀ p ∈ forest.definitions, FullFormula p.2) :
    let index := fun f => (splitControls shared f).index (forest.sides shared) wireName
    let definitions := forest.definitions.map (fun p => (wireName p.1, index p.2))
    (definitions.flatMap (fun p => p.2.referenceLeaves) ++ (index forest.output).referenceLeaves).Perm
      ((forest.wires.filter (fun i => decide (i ∈ shared))).map wireName) := by
  intro index definitions
  have output : (index forest.output).referenceLeaves =
      ((formulaWires forest.output).filter (fun i => decide (i ∈ shared))).map wireName := by
    simp only [index, ControlTree.index_referenceLeaves, splitControls_wireLeaves shared full.1]
  have bodies : definitions.flatMap (fun p => p.2.referenceLeaves) =
      ((forest.definitions.flatMap (fun p => formulaWires p.2)).filter
        (fun i => decide (i ∈ shared))).map wireName := by
    simp only [definitions, List.flatMap_map, Function.comp_def, List.filter_flatMap, List.map_flatMap]
    apply List.flatMap_congr
    intro p present
    simp only [index, ControlTree.index_referenceLeaves,
      splitControls_wireLeaves shared (full.2 p present)]
  rw [output, bodies, CutForest.wires, List.filter_append, List.map_append]
  exact List.perm_append_comm

def IndexedControlTree.evaluate (wires settings : Nat → Bool)
    (pin : Option Bool) : IndexedControlTree → Option Bool
  | .port i => i.map settings
  | .reference i => some (wires i)
  | .invert a => some (pin.getD (GateOp.not.eval ((a.evaluate wires settings pin).toList)))
  | .join op a b => some (op.eval
      ((a.evaluate wires settings pin).toList ++ (b.evaluate wires settings pin).toList))

lemma ControlTree.index_evaluate (tree : ControlTree) (ports : List WireFormula)
    (wireName : Nat → Nat) (original indexed settings : Nat → Bool) (pin : Option Bool)
    (agrees : ∀ i ∈ tree.wireLeaves, original i = indexed (wireName i)) :
    (tree.index ports wireName).evaluate indexed settings pin =
      tree.evaluate original (sideSetting ports settings) pin := by
  induction tree with
  | side f => exact (sideSetting_of_index ports settings f).symm
  | wire i => exact congrArg some (agrees i (by simp [ControlTree.wireLeaves])).symm
  | invert c ih =>
    simp only [ControlTree.index, ControlTree.evaluate, IndexedControlTree.evaluate, ih agrees]
  | join op a b ihA ihB =>
    have left := ihA (fun i hi => agrees i (List.mem_append_left _ hi))
    have right := ihB (fun i hi => agrees i (List.mem_append_right _ hi))
    simp only [ControlTree.index, ControlTree.evaluate, IndexedControlTree.evaluate, left, right]

lemma sideIndex_valid (sides : List WireFormula) (unique : (sides.flatMap formulaWires).Nodup)
    {f : WireFormula} (full : FullFormula f) (present : f ∈ sides) :
    ∃ (j : Nat) (within : j < sides.length), sideIndex sides f = some j ∧ sides[j] = f := by
  obtain ⟨j, within, atIndex⟩ := List.mem_iff_getElem.mp present
  refine ⟨j, within, ?_, atIndex⟩
  cases ls : formulaWires f with
  | nil => exact (full.wires_nonempty ls).elim
  | cons first rest =>
    have own : sideOwner sides first = some j :=
      sideOwner_getElem sides unique j within first (by rw [atIndex, ls]; simp)
    simp [sideIndex, ls, own]

lemma cutForest_definition_shared (shared : Finset Nat) (gs : List Gate) :
    ∀ t o, ∀ p ∈ (cutForest shared gs t o).definitions, p.1 ∈ shared := by
  intro t o p present
  exact ((cutForest_definition_name_mem shared gs t o p.1).mp
    (List.mem_map.mpr ⟨p, present, rfl⟩)).2.2

lemma cutForest_twoIndexedNames (shared : Finset Nat) (gs : List Gate) (t o : Nat)
    (wireName : Nat → Nat) (bounds : ∀ i ∈ shared, wireName i < 2)
    (ordered : ∀ i ∈ shared, ∀ j ∈ shared, i < j → wireName i < wireName j)
    (count : (cutForest shared gs t o).definitions.length = 2) :
    ((cutForest shared gs t o).definitions.map (fun p => wireName p.1)) = [0, 1] := by
  let names := (cutForest shared gs t o).definitions.map Prod.fst
  have size : names.length = 2 := by simp [names, count]
  have couple (items : List Nat) (h : items.length = 2) : ∃ a b, items = [a, b] := by
    cases items with
    | nil => simp at h
    | cons a rest =>
      cases rest with
      | nil => simp at h
      | cons b tail =>
        cases tail with
        | nil => exact ⟨a, b, rfl⟩
        | cons c rest => simp at h
  obtain ⟨a, b, shape⟩ := couple names size
  have present (i : Nat) (mem : i ∈ names) : i ∈ shared :=
    ((cutForest_definition_name_mem shared gs t o i).mp mem).2.2
  have aShared := present a (by simp [shape])
  have bShared := present b (by simp [shape])
  have asc : a < b := by
    have increasing : names.Pairwise (· < ·) := cutForest_definition_names_ordered shared gs t o
    simpa [shape] using increasing
  have order := ordered a aShared b bShared asc
  have high := bounds b bShared
  have aZero : wireName a = 0 := by omega
  have bOne : wireName b = 1 := by omega
  calc
    _ = names.map wireName := by simp [names, List.map_map, Function.comp_def]
    _ = [0, 1] := by simp [shape, aZero, bOne]

def evaluateIndexedDefinitions (settings : Nat → Bool) (pin : Option Bool) :
    List (Nat × IndexedControlTree) → (Nat → Bool) → Nat → Bool
  | [], x => x
  | (wire, body) :: rest, x =>
    evaluateIndexedDefinitions settings pin rest (Function.update x wire ((body.evaluate x settings pin).getD false))

lemma evaluateIndexedDefinitions_exact (shared : Finset Nat) (ds : List (Nat × WireFormula))
    (named : ∀ p ∈ ds, p.1 ∈ shared) (ports : List WireFormula)
    (wireName : Nat → Nat)
    (distinct : ∀ i ∈ shared, ∀ j ∈ shared, wireName i = wireName j → i = j)
    (settings : Nat → Bool) (pin : Option Bool) :
    ∀ original indexed, (∀ i ∈ shared, original i = indexed (wireName i)) →
      ∀ i ∈ shared,
        evaluateControlDefinitions shared (sideSetting ports settings) pin ds original i =
          evaluateIndexedDefinitions settings pin
            (ds.map (fun p => (wireName p.1, (splitControls shared p.2).index ports wireName))) indexed (wireName i) := by
  induction ds with
  | nil => intro original indexed equal i hi; exact equal i hi
  | cons p rest ih =>
    intro original indexed equal i hi
    obtain ⟨wire, body⟩ := p
    let tree := splitControls shared body
    have value := tree.index_evaluate ports wireName original indexed settings pin
      (fun j hj => equal j (splitControls_wire_shared shared body j hj))
    simp only [evaluateControlDefinitions, List.map_cons, evaluateIndexedDefinitions]
    apply ih (fun p hp => named p (List.mem_cons_of_mem _ hp)) _ _ _ i hi
    intro j hj
    by_cases own : j = wire
    · subst j
      simpa only [Function.update_self] using congrArg (fun b => b.getD false) value.symm
    · have other : wireName j ≠ wireName wire := fun h =>
        own (distinct j hj wire (named (wire, body) List.mem_cons_self) h)
      simpa only [Function.update_of_ne own, Function.update_of_ne other] using equal j hj

lemma CutForest.index_evaluate (forest : CutForest) (shared : Finset Nat)
    (named : ∀ p ∈ forest.definitions, p.1 ∈ shared) (wireName : Nat → Nat)
    (distinct : ∀ i ∈ shared, ∀ j ∈ shared, wireName i = wireName j → i = j)
    (settings : Nat → Bool) (pin : Option Bool) (original indexed : Nat → Bool)
    (equal : ∀ i ∈ shared, original i = indexed (wireName i)) :
    ((splitControls shared forest.output).index (forest.sides shared) wireName).evaluate
      (evaluateIndexedDefinitions settings pin
        (forest.definitions.map (fun p => (wireName p.1,
          (splitControls shared p.2).index (forest.sides shared) wireName))) indexed)
      settings pin =
      forest.evaluateControls shared (sideSetting (forest.sides shared) settings) pin original := by
  apply ControlTree.index_evaluate
  intro i used
  exact evaluateIndexedDefinitions_exact shared forest.definitions named (forest.sides shared)
    wireName distinct settings pin original indexed equal i
    (splitControls_wire_shared shared forest.output i used)

lemma consecutiveWireNames (shared : Finset Nat) :
    ∃ rename : Nat → Nat,
      (∀ i ∈ shared, rename i < shared.card) ∧
      (∀ i ∈ shared, ∀ j ∈ shared, rename i < rename j ↔ i < j) := by
  let order := (shared.orderIsoOfFin (k := shared.card) rfl).symm
  let rename : Nat → Nat := fun i => if member : i ∈ shared then (order ⟨i, member⟩).val else 0
  refine ⟨rename, ?_, ?_⟩
  · intro i hi
    simpa [rename, hi] using (order ⟨i, hi⟩).isLt
  · intro i hi j hj
    simp only [rename, dif_pos hi, dif_pos hj]
    exact order.lt_iff_lt

def AllInputsEssential {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

lemma essential_support_lower {n : Nat} (gs : List Gate) (o : Nat) (f : (Fin n → Bool) → Bool)
    (fan : ∀ g ∈ gs, Fan g)
    (eval : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = f x)
    (essential : AllInputsEssential f) : n ≤ 1 + supportBudget gs := by
  have need := gateFrontier_required gs o f (fun x => (evalInputValues gs o x).symm.trans (eval x)) essential
  have capacity := gateFrontier_bound gs fan n {o}
  have cells := Finset.card_le_card need
  simp only [Finset.card_range, Finset.card_singleton] at cells capacity
  omega

lemma supportBudget_le_gateCount (gs : List Gate) : supportBudget gs ≤ gs.length := by
  exact List.length_filter_le _ _

lemma countNot_eq_gateCount_sub_budget (gs : List Gate) :
    (gs.map (fun g => if isNot g.op then 1 else 0)).sum + supportBudget gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : isNot g.op <;>
      simp only [List.map_cons, List.sum_cons, supportBudget_cons, h, Bool.false_eq_true,
        ite_false, ite_true, List.length_cons] <;> omega

lemma cutForest_empty_definitions (gs : List Gate) :
    ∀ t o, (cutForest ∅ gs t o).definitions = [] := by
  induction gs with
  | nil => intro t o; rfl
  | cons g gs ih => intro t o; simp [cutForest, CutForest.replace, ih]

lemma smallExact_readOnce {n : Nat} (hn : 2 ≤ n) (gs : List Gate) (o : Nat)
    (f : (Fin n → Bool) → Bool) (fan : ∀ g ∈ gs, Fan g)
    (eval : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = f x)
    (essential : AllInputsEssential f) (small : gs.length + 1 ≤ n) :
    ∃ formula : WireFormula, FullFormula formula ∧ PositiveFormula formula ∧
      (formulaWires formula).Nodup ∧ (∀ i ∈ formulaWires formula, i < n) ∧
      0 < formulaWeight (fun _ => 1) formula ∧
      ∀ x, formulaValue (inputValues x) formula = some (f x) := by
  have lower := essential_support_lower gs o f fan eval essential
  have cap := supportBudget_le_gateCount gs
  have tight : supportBudget gs = gs.length := by omega
  have lengthEq : gs.length + 1 = n := by omega
  have nonempty : gs ≠ [] := by
    intro empty
    rw [empty] at lengthEq
    simp at lengthEq
    omega
  have minimal : ¬ CanShorten n gs o := by
    rintro ⟨cs, out, length, allowed, works⟩
    have bound := essential_support_lower cs out f allowed (fun x => (works x).trans (eval x)) essential
    have otherCap := supportBudget_le_gateCount cs
    omega
  have nonconstant : CircuitNonconstant n gs o := by
    obtain ⟨x, y, _, different⟩ := essential ⟨0, by omega⟩
    exact ⟨x, y, by simpa only [eval] using different⟩
  have ⟨regular, last⟩ : RegularGates n gs ∧ o = n + gs.length - 1 := by
    induction gs using List.reverseRecOn with
    | nil => exact (nonempty rfl).elim
    | append_singleton pre g _ =>
      obtain ⟨reg, out⟩ := minimalRegularLast pre g o fan nonconstant minimal
      refine ⟨reg, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega
  have actualEssential : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ j, j ≠ i → x j = y j) ∧
      (Circuit.mk gs o).eval (List.ofFn x) ≠ (Circuit.mk gs o).eval (List.ofFn y) := by
    simpa only [eval, AllInputsEssential] using essential
  have range := minimalCircuit_references gs o fan regular last minimal actualEssential
  have edges := (regularReferences_edges gs n regular).2
  have refs : (wireReferences gs).Nodup := by
    apply nodup_of_wires_card
    rw [range, Finset.card_range, edges]
    omega
  have noShared : sharedReferences gs = ∅ := by
    ext i
    have bound := List.nodup_iff_count_le_one.mp refs i
    simp [sharedReferences, show ¬ 1 < (wireReferences gs).count i by omega]
  let forest := cutForest ∅ gs n o
  have noDefs : forest.definitions = [] := cutForest_empty_definitions gs n o
  have full : FullFormula forest.output := (cutForest_full ∅ gs n o regular).1
  have expand : ExpandOnce ∅ gs n o := by
    rw [← noShared]
    exact minimalForest_expandOnce gs o fan regular last minimal
  have weight := cutForest_weight ∅ gs fan n o expand (fun op => if isNot op then 1 else 0)
  have none := countNot_eq_gateCount_sub_budget gs
  change forest.weight (fun op => if isNot op then 1 else 0) = _ at weight
  simp only [CutForest.weight, noDefs, List.map_nil, List.sum_nil, Nat.add_zero] at weight
  have positive := full.noNot_positive (by omega : formulaWeight (fun op => if isNot op then 1 else 0) forest.output = 0)
  have within : o < n + gs.length := by omega
  have wireScope : ∀ i ∈ formulaWires forest.output, i < n := by
    intro i hi
    have member : i ∈ forest.wires := List.mem_append_left _ hi
    exact (cutForest_scope ∅ gs fan n o regular within i member).resolve_right (by simp)
  have nodup : (formulaWires forest.output).Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro i
    by_cases member : i ∈ formulaWires forest.output
    · have early := wireScope i member
      have count := cutForest_countRetained ∅ gs fan n o expand i (Or.inl early)
      change forest.wires.count i = _ at count
      simp only [CutForest.wires, noDefs, List.flatMap_nil, List.append_nil, rawWireUses,
        if_neg (by omega : i ≠ o), Nat.add_zero] at count
      rw [count]
      exact List.nodup_iff_count_le_one.mp refs i
    · simp [List.count_eq_zero_of_not_mem member]
  have gateCount := cutForest_weight ∅ gs fan n o expand (fun _ => 1)
  change forest.weight (fun _ => 1) = _ at gateCount
  simp [CutForest.weight, noDefs] at gateCount
  refine ⟨forest.output, full, positive, nodup, wireScope, by omega, ?_⟩
  intro x
  have value := cutForest_evaluate ∅ gs fan n o (inputValues x) regular
  change forest.evaluate (inputValues x) = _ at value
  simpa only [CutForest.evaluate, noDefs, evaluateDefinitions, ← evalInputValues, eval] using value

lemma FullFormula.hasInput {formula : WireFormula} (full : FullFormula formula) :
    ∃ i, i ∈ formulaWires formula := by
  induction full with
  | input i => exact ⟨i, by simp [formulaWires, formulaVar]⟩
  | negate a ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, List.mem_append_left _ hi⟩
  | band a b ihA ihB =>
    obtain ⟨i, hi⟩ := ihA
    exact ⟨i, List.mem_append_left _ hi⟩
  | bor a b ihA ihB =>
    obtain ⟨i, hi⟩ := ihA
    exact ⟨i, List.mem_append_left _ hi⟩

lemma FullFormula.positive_root {formula : WireFormula} (full : FullFormula formula)
    (positive : PositiveFormula formula) (gates : 0 < formulaWeight (fun _ => 1) formula) :
    ∃ disjoin l r, formula = formulaJoin disjoin l r ∧ FullFormula l ∧ FullFormula r ∧
      PositiveFormula l ∧ PositiveFormula r := by
  cases full with
  | input i => simp [formulaVar, formulaWeight] at gates
  | negate a => rcases positive.1 with no | no <;> cases no
  | band a b => exact ⟨false, _, _, rfl, a, b, positive.2.1, positive.2.2⟩
  | bor a b => exact ⟨true, _, _, rfl, a, b, positive.2.1, positive.2.2⟩

def fillOutside {n : Nat} (keep : Finset (Fin n)) (fill : Bool) (x : Fin n → Bool) :
    Fin n → Bool :=
  fun i => if i ∈ keep then x i else fill

def HasDisjointRoot {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ keep : Finset (Fin n), keep.Nonempty ∧ (Finset.univ \ keep).Nonempty ∧
    ((∀ x, f x = (f (fillOutside keep true x) && f (fillOutside (Finset.univ \ keep) true x))) ∨
     (∀ x, f x = (f (fillOutside keep false x) || f (fillOutside (Finset.univ \ keep) false x))))

lemma smallExact_root {n : Nat} (hn : 2 ≤ n) (gs : List Gate) (o : Nat)
    (f : (Fin n → Bool) → Bool) (fan : ∀ g ∈ gs, Fan g)
    (eval : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = f x)
    (essential : AllInputsEssential f) (small : gs.length + 1 ≤ n) : HasDisjointRoot f := by
  obtain ⟨formula, full, positive, unique, scope, gates, value⟩ :=
    smallExact_readOnce hn gs o f fan eval essential small
  obtain ⟨disjoin, l, r, rfl, lFull, rFull, lPos, rPos⟩ := full.positive_root positive gates
  have wires : formulaWires (formulaJoin disjoin l r) = formulaWires l ++ formulaWires r := by
    cases disjoin <;> rfl
  rw [wires] at unique scope
  have apart := (List.nodup_append'.mp unique).2.2
  let keep : Finset (Fin n) := Finset.univ.filter (fun i => i.val ∈ formulaWires l)
  let other : Finset (Fin n) := Finset.univ \ keep
  have keepLeft (i : Nat) (hi : i ∈ formulaWires l) :
      ∃ j : Fin n, j.val = i ∧ j ∈ keep ∧ j ∉ other := by
    let j : Fin n := ⟨i, scope i (List.mem_append_left _ hi)⟩
    have hj : j ∈ keep := by simp [keep, j, hi]
    exact ⟨j, rfl, hj, by simp [other, hj]⟩
  have keepRight (i : Nat) (hi : i ∈ formulaWires r) :
      ∃ j : Fin n, j.val = i ∧ j ∈ other ∧ j ∉ keep := by
    let j : Fin n := ⟨i, scope i (List.mem_append_right _ hi)⟩
    have disjoint : i ∉ formulaWires l := fun hl => apart hl hi
    have hj : j ∉ keep := by simp [keep, j, disjoint]
    exact ⟨j, rfl, by simp [other, hj], hj⟩
  obtain ⟨i, hi⟩ := lFull.hasInput
  obtain ⟨j, hj⟩ := rFull.hasInput
  obtain ⟨a, _, aLeft, _⟩ := keepLeft i hi
  obtain ⟨b, _, bRight, _⟩ := keepRight j hj
  refine ⟨keep, ⟨a, aLeft⟩, ⟨b, bRight⟩, ?_⟩
  have whole (x : Fin n → Bool) :
      formulaBool false (inputValues x) (formulaJoin disjoin l r) = f x := by
    simp [formulaBool, value]
  have left (fill : Bool) (x : Fin n → Bool) :
      formulaValue (inputValues (fillOutside keep fill x)) l = formulaValue (inputValues x) l := by
    apply formulaValue_agree
    intro i hi
    obtain ⟨j, rfl, hj, _⟩ := keepLeft i hi
    simp [inputValues_at, fillOutside, hj]
  have right (fill : Bool) (x : Fin n → Bool) :
      formulaValue (inputValues (fillOutside other fill x)) r = formulaValue (inputValues x) r := by
    apply formulaValue_agree
    intro i hi
    obtain ⟨j, rfl, hj, _⟩ := keepRight i hi
    simp [inputValues_at, fillOutside, hj]
  have leftFixed (fill : Bool) (x : Fin n → Bool) :
      formulaValue (inputValues (fillOutside other fill x)) l = some fill := by
    apply lFull.uniform lPos
    intro i hi
    obtain ⟨j, rfl, _, hj⟩ := keepLeft i hi
    simp [inputValues_at, fillOutside, hj]
  have rightFixed (fill : Bool) (x : Fin n → Bool) :
      formulaValue (inputValues (fillOutside keep fill x)) r = some fill := by
    apply rFull.uniform rPos
    intro i hi
    obtain ⟨j, rfl, _, hj⟩ := keepRight i hi
    simp [inputValues_at, fillOutside, hj]
  cases disjoin
  · left
    intro x
    change f x = (f (fillOutside keep true x) && f (fillOutside other true x))
    rw [← whole x, ← whole (fillOutside keep true x), ← whole (fillOutside other true x)]
    simp only [formulaBool_join]
    simp [boolJoin, formulaBool, left, right, leftFixed, rightFixed]
  · right
    intro x
    change f x = (f (fillOutside keep false x) || f (fillOutside other false x))
    rw [← whole x, ← whole (fillOutside keep false x), ← whole (fillOutside other false x)]
    simp only [formulaBool_join]
    simp [boolJoin, formulaBool, left, right, leftFixed, rightFixed]

private lemma notCount_pos (gs : List Gate)
    (present : ∃ g ∈ gs, isNot g.op = true) :
    0 < (gs.map (fun g => if isNot g.op then 1 else 0)).sum := by
  induction gs with
  | nil => simp at present
  | cons g gs ih =>
    obtain ⟨selected, member, inv⟩ := present
    rcases List.mem_cons.mp member with rfl | inTail
    · simp [inv]
    · have tail := ih ⟨selected, inTail, inv⟩
      simp only [List.map_cons, List.sum_cons]
      omega

private lemma endpoint_notCount_pos {n : Nat} (gs : List Gate) (output : Nat)
    (f : (Fin n → Bool) → Bool) (fan : ∀ gate ∈ gs, Fan gate)
    (evaluate : ∀ x, (Circuit.mk gs output).eval (List.ofFn x) = f x)
    (low : f (fun _ => false) = true) (high : f (fun _ => true) = false) :
    0 < (gs.map (fun g => if isNot g.op then 1 else 0)).sum := by
  have inv : ∃ g ∈ gs, isNot g.op = true := by
    by_contra! none
    have mono : ∀ g ∈ gs, MonoGate g := by
      intro g member
      obtain ⟨op, arity⟩ := fan g member
      refine ⟨?_, arity⟩
      rcases op with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have no := none g member
        simp [h, isNot] at no
    have order : ∀ i, inputValues (fun _ : Fin n => false) i = true →
        inputValues (fun _ : Fin n => true) i = true := by
      intro i lowerTrue
      have zero : inputValues (fun _ : Fin n => false) i = false := by
        by_cases bound : i < n
        · exact inputValues_at (fun _ => false) ⟨i, bound⟩
        · simp [inputValues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, bound]
      rw [zero] at lowerTrue
      cases lowerTrue
    have start : phaseRun gs n (inputValues (fun _ : Fin n => false)) output = true := by
      rw [← evalInputValues, evaluate, low]
    have finish := monoPhaseRun gs mono n _ _ output order start
    rw [← evalInputValues, evaluate, high] at finish
    cases finish
  exact notCount_pos gs inv

lemma essential_decreasing_lower {n : Nat} (f : (Fin n → Bool) → Bool)
    (essential : AllInputsEssential f) (low : f (fun _ => false) = true)
    (high : f (fun _ => true) = false) {size : Nat}
    (has : PEqualNP.MetaComplexity.HasCircuitSize n f size) : n ≤ size := by
  obtain ⟨⟨gs, output⟩, allowed, length, evaluate⟩ := has
  have fan : ∀ gate ∈ gs, Fan gate := by
    intro gate member
    simpa [Fan] using allowed gate member
  have support := essential_support_lower gs output f fan evaluate essential
  have positive := endpoint_notCount_pos gs output f fan evaluate low high
  have count := countNot_eq_gateCount_sub_budget gs
  change gs.length ≤ size at length
  omega

lemma hasCircuitSize_complement {n size : Nat} (f : (Fin n → Bool) → Bool)
    (has : PEqualNP.MetaComplexity.HasCircuitSize n f size) :
    PEqualNP.MetaComplexity.HasCircuitSize n (fun x => !(f x)) (size + 1) := by
  obtain ⟨⟨gs, output⟩, allowed, length, evaluate⟩ := has
  let neg : Gate := ⟨.not, [output]⟩
  refine ⟨⟨gs ++ [neg], n + gs.length⟩, ?_, ?_, ?_⟩
  · intro g used
    rcases List.mem_append.mp used with original | appended
    · exact allowed g original
    · have same := List.mem_singleton.mp appended
      subst g
      simp [neg]
  · change (gs ++ [neg]).length ≤ size + 1
    change gs.length ≤ size at length
    simpa using Nat.add_le_add_right length 1
  · intro x
    rw [evalInputValues, phaseRun_append, phaseRun]
    simp [phaseRun, neg, GateOp.eval, ← evalInputValues, evaluate]

private lemma tightSupport_formula {n : Nat} (gs : List Gate) (o : Nat)
    (f : (Fin n → Bool) → Bool) (fan : ∀ g ∈ gs, Fan g)
    (eval : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = f x)
    (essential : AllInputsEssential f) (tight : supportBudget gs + 1 = n)
    (nonempty : gs ≠ []) (minimal : ¬ CanShorten n gs o) :
    ∃ formula : WireFormula, FullFormula formula ∧
      (formulaWires formula).Nodup ∧ (∀ i ∈ formulaWires formula, i < n) ∧
      n ≤ (formulaWires formula).length ∧
      ∀ x, formulaValue (inputValues x) formula = some (f x) := by
  have nonconstant : CircuitNonconstant n gs o := by
    have positive : 0 < n := by omega
    obtain ⟨x, y, _, different⟩ := essential ⟨0, positive⟩
    exact ⟨x, y, by simpa only [eval] using different⟩
  have ⟨regular, last⟩ : RegularGates n gs ∧ o = n + gs.length - 1 := by
    induction gs using List.reverseRecOn with
    | nil => exact (nonempty rfl).elim
    | append_singleton pre g _ =>
      obtain ⟨reg, out⟩ := minimalRegularLast pre g o fan nonconstant minimal
      refine ⟨reg, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega
  have actualEssential : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ j, j ≠ i → x j = y j) ∧
      (Circuit.mk gs o).eval (List.ofFn x) ≠ (Circuit.mk gs o).eval (List.ofFn y) := by
    simpa only [eval, AllInputsEssential] using essential
  have range := minimalCircuit_references gs o fan regular last minimal actualEssential
  have edges := (regularReferences_edges gs n regular).2
  have refs : (wireReferences gs).Nodup := by
    apply nodup_of_wires_card
    rw [range, Finset.card_range, edges]
    omega
  have noShared : sharedReferences gs = ∅ := by
    ext i
    have bound := List.nodup_iff_count_le_one.mp refs i
    simp [sharedReferences, show ¬ 1 < (wireReferences gs).count i by omega]
  let forest := cutForest ∅ gs n o
  have noDefs : forest.definitions = [] := cutForest_empty_definitions gs n o
  have full : FullFormula forest.output := (cutForest_full ∅ gs n o regular).1
  have expand : ExpandOnce ∅ gs n o := by
    rw [← noShared]
    exact minimalForest_expandOnce gs o fan regular last minimal
  have lenPositive := List.length_pos_iff.mpr nonempty
  have within : o < n + gs.length := by omega
  have outWires : forest.wires = formulaWires forest.output := by simp [CutForest.wires, noDefs]
  have wireScope : ∀ i ∈ formulaWires forest.output, i < n := by
    intro i hi
    have used : i ∈ forest.wires := outWires.symm ▸ hi
    exact (cutForest_scope ∅ gs fan n o regular within i used).resolve_right (by simp)
  have nodup : (formulaWires forest.output).Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro i
    by_cases member : i ∈ formulaWires forest.output
    · have early := wireScope i member
      have count := cutForest_countRetained ∅ gs fan n o expand i (Or.inl early)
      change forest.wires.count i = _ at count
      rw [outWires] at count
      simp only [rawWireUses, if_neg (by omega : i ≠ o), Nat.add_zero] at count
      rw [count]
      exact List.nodup_iff_count_le_one.mp refs i
    · simp [List.count_eq_zero_of_not_mem member]
  have value (x : Fin n → Bool) : formulaValue (inputValues x) forest.output = some (f x) := by
    have actual := cutForest_evaluate ∅ gs fan n o (inputValues x) regular
    change forest.evaluate (inputValues x) = _ at actual
    simpa only [CutForest.evaluate, noDefs, evaluateDefinitions, ← evalInputValues, eval] using actual
  have allInputs : Finset.range n ⊆ (formulaWires forest.output).toFinset := by
    intro i hi
    let j : Fin n := ⟨i, Finset.mem_range.mp hi⟩
    by_contra missing
    obtain ⟨x, y, agree, different⟩ := essential j
    have same := formulaValue_agree forest.output (inputValues x) (inputValues y) (by
      intro k used
      apply inputValues_same x y j agree k
      intro equal
      have same : k = i := equal
      subst k
      exact missing (List.mem_toFinset.mpr used))
    exact different (Option.some.inj ((value x).symm.trans (same.trans (value y))))
  have count := Finset.card_le_card allInputs
  rw [Finset.card_range, List.toFinset_card_of_nodup nodup] at count
  exact ⟨forest.output, full, nodup, wireScope, count, value⟩

private lemma signedFormula_agree (invert : Bool) (f : WireFormula) (x y : Nat → Bool)
    (same : ∀ i ∈ formulaWires f, x i = y i) :
    phaseBit invert (formulaBool false x f) = phaseBit invert (formulaBool false y f) := by
  simp only [formulaBool, formulaValue_agree f x y same]

private lemma FullFormula.signedRootForm {formula : WireFormula} (full : FullFormula formula)
    (many : 2 ≤ (formulaWires formula).length) (invert : Bool) :
    ∃ (join phase : Bool) (l r : WireFormula), FullFormula l ∧ FullFormula r ∧
      formulaWires formula = formulaWires l ++ formulaWires r ∧
      ∀ x, phaseBit invert (formulaBool false x formula) = boolJoin join
        (phaseBit phase (formulaBool false x l)) (phaseBit phase (formulaBool false x r)) := by
  induction full generalizing invert with
  | input i => simp [formulaVar, formulaWires] at many
  | negate a ih =>
    obtain ⟨join, phase, l, r, lFull, rFull, wires, evaluates⟩ :=
      ih (by simpa [formulaWires] using many) (!invert)
    refine ⟨join, phase, l, r, lFull, rFull, by simpa [formulaWires] using wires, ?_⟩
    intro x
    obtain ⟨v, value⟩ := a.hasValue x
    rw [← evaluates x]
    cases invert <;> cases v <;> simp [phaseBit, formulaBool, formulaValue, GateOp.eval, value]
  | @band l r lFull rFull _ _ =>
    refine ⟨invert, invert, l, r, lFull, rFull, rfl, ?_⟩
    intro x
    obtain ⟨u, eu⟩ := lFull.hasValue x
    obtain ⟨v, ev⟩ := rFull.hasValue x
    cases invert <;> cases u <;> cases v <;>
      simp [formulaBool, formulaValue, GateOp.eval, phaseBit, boolJoin, eu, ev]
  | @bor l r lFull rFull _ _ =>
    refine ⟨!invert, invert, l, r, lFull, rFull, rfl, ?_⟩
    intro x
    obtain ⟨u, eu⟩ := lFull.hasValue x
    obtain ⟨v, ev⟩ := rFull.hasValue x
    cases invert <;> cases u <;> cases v <;>
      simp [formulaBool, formulaValue, GateOp.eval, phaseBit, boolJoin, eu, ev]

private lemma hasRoot_of_signedFormula {n : Nat} (f : (Fin n → Bool) → Bool)
    (low : f (fun _ => false) = false) (high : f (fun _ => true) = true)
    (formula : WireFormula) (full : FullFormula formula) (many : 2 ≤ (formulaWires formula).length)
    (unique : (formulaWires formula).Nodup) (scope : ∀ i ∈ formulaWires formula, i < n)
    (value : ∀ x, phaseBit true (formulaBool false (inputValues x) formula) = f x) :
    HasDisjointRoot f := by
  obtain ⟨join, phase, l, r, lFull, rFull, wires, evaluate⟩ := full.signedRootForm many true
  let a := fun x => phaseBit phase (formulaBool false x l)
  let b := fun x => phaseBit phase (formulaBool false x r)
  have aAgree := signedFormula_agree phase l
  have bAgree := signedFormula_agree phase r
  rw [wires] at unique scope
  have apart := (List.nodup_append'.mp unique).2.2
  let keep : Finset (Fin n) := Finset.univ.filter (fun i => i.val ∈ formulaWires l)
  let other : Finset (Fin n) := Finset.univ \ keep
  have keepLeft (i : Nat) (hi : i ∈ formulaWires l) :
      ∃ j : Fin n, j.val = i ∧ j ∈ keep ∧ j ∉ other := by
    let j : Fin n := ⟨i, scope i (List.mem_append_left _ hi)⟩
    have hj : j ∈ keep := by simp [keep, j, hi]
    exact ⟨j, rfl, hj, by simp [other, hj]⟩
  have keepRight (i : Nat) (hi : i ∈ formulaWires r) :
      ∃ j : Fin n, j.val = i ∧ j ∈ other ∧ j ∉ keep := by
    let j : Fin n := ⟨i, scope i (List.mem_append_right _ hi)⟩
    have disjoint : i ∉ formulaWires l := fun hl => apart hl hi
    have hj : j ∉ keep := by simp [keep, j, disjoint]
    exact ⟨j, rfl, by simp [other, hj], hj⟩
  obtain ⟨i, hi⟩ := lFull.hasInput
  obtain ⟨j, hj⟩ := rFull.hasInput
  obtain ⟨leftInput, _, inLeft, _⟩ := keepLeft i hi
  obtain ⟨rightInput, _, inRight, _⟩ := keepRight j hj
  refine ⟨keep, ⟨leftInput, inLeft⟩, ⟨rightInput, inRight⟩, ?_⟩
  have whole (x : Fin n → Bool) : f x = boolJoin join (a (inputValues x)) (b (inputValues x)) :=
    (value x).symm.trans (evaluate (inputValues x))
  have left (fill : Bool) (x : Fin n → Bool) :
      a (inputValues (fillOutside keep fill x)) = a (inputValues x) := by
    apply aAgree
    intro i hi
    obtain ⟨j, rfl, member, _⟩ := keepLeft i hi
    simp [inputValues_at, fillOutside, member]
  have right (fill : Bool) (x : Fin n → Bool) :
      b (inputValues (fillOutside other fill x)) = b (inputValues x) := by
    apply bAgree
    intro i hi
    obtain ⟨j, rfl, member, _⟩ := keepRight i hi
    simp [inputValues_at, fillOutside, member]
  have leftFixed (fill : Bool) (x : Fin n → Bool) :
      a (inputValues (fillOutside other fill x)) = a (inputValues (fun _ : Fin n => fill)) := by
    apply aAgree
    intro i hi
    obtain ⟨j, rfl, _, absent⟩ := keepLeft i hi
    simp [inputValues_at, fillOutside, absent]
  have rightFixed (fill : Bool) (x : Fin n → Bool) :
      b (inputValues (fillOutside keep fill x)) = b (inputValues (fun _ : Fin n => fill)) := by
    apply bAgree
    intro i hi
    obtain ⟨j, rfl, _, absent⟩ := keepRight i hi
    simp [inputValues_at, fillOutside, absent]
  cases join
  · left
    have neutral := (whole (fun _ => true)).symm.trans high
    simp [boolJoin, Bool.and_eq_true] at neutral
    intro x
    rw [whole x, whole (fillOutside keep true x), whole (fillOutside other true x),
      left, right, leftFixed, rightFixed, neutral.1, neutral.2]
    simp [boolJoin]
  · right
    have neutral := (whole (fun _ => false)).symm.trans low
    simp [boolJoin, Bool.or_eq_false_iff] at neutral
    intro x
    rw [whole x, whole (fillOutside keep false x), whole (fillOutside other false x),
      left, right, leftFixed, rightFixed, neutral.1, neutral.2]
    simp [boolJoin]

private lemma decreasing_small_formula {n : Nat} (f : (Fin n → Bool) → Bool)
    (essential : AllInputsEssential f) (low : f (fun _ => false) = true)
    (high : f (fun _ => true) = false) {size : Nat} (small : size < n + 1)
    (has : PEqualNP.MetaComplexity.HasCircuitSize n f size) :
    ∃ formula : WireFormula, FullFormula formula ∧
      (formulaWires formula).Nodup ∧ (∀ i ∈ formulaWires formula, i < n) ∧
      n ≤ (formulaWires formula).length ∧
      ∀ x, formulaValue (inputValues x) formula = some (f x) := by
  obtain ⟨⟨gs, output⟩, allowed, length, evaluate⟩ := has
  have fan : ∀ gate ∈ gs, Fan gate := by
    intro gate member
    simpa [Fan] using allowed gate member
  have support := essential_support_lower gs output f fan evaluate essential
  have positive := endpoint_notCount_pos gs output f fan evaluate low high
  have count := countNot_eq_gateCount_sub_budget gs
  change gs.length ≤ size at length
  have tight : supportBudget gs + 1 = n := by omega
  have nonempty : gs ≠ [] := by
    intro empty
    simp [empty] at positive
  have minimal : ¬ CanShorten n gs output := by
    rintro ⟨cs, out, shorter, valid, same⟩
    have family : PEqualNP.MetaComplexity.HasCircuitSize n f cs.length := by
      refine ⟨⟨cs, out⟩, ?_, le_rfl, fun x => (same x).trans (evaluate x)⟩
      intro g hg
      simpa [Fan] using valid g hg
    have bound := essential_decreasing_lower f essential low high family
    omega
  exact tightSupport_formula gs output f fan evaluate essential tight nonempty minimal

lemma essential_decreasing_noRoot_lower {n : Nat} (hn : 2 ≤ n) (f : (Fin n → Bool) → Bool)
    (essential : AllInputsEssential f) (low : f (fun _ => false) = true)
    (high : f (fun _ => true) = false) (noRoot : ¬ HasDisjointRoot (fun x => !(f x))) {size : Nat}
    (has : PEqualNP.MetaComplexity.HasCircuitSize n f size) : n + 1 ≤ size := by
  by_contra! small
  obtain ⟨formula, full, unique, scope, many, value⟩ :=
    decreasing_small_formula f essential low high small has
  apply noRoot
  apply hasRoot_of_signedFormula (fun x => !(f x)) (by simp [low]) (by simp [high]) formula full
    (by omega) unique scope
  intro x
  simp [phaseBit, formulaBool, value]

private abbrev FormulaPart := Bool ⊕ WireFormula

private def FormulaPart.full : FormulaPart → Prop
  | .inl _ => True
  | .inr f => FullFormula f

private def FormulaPart.leaves : FormulaPart → List Nat
  | .inl _ => []
  | .inr f => formulaWires f

private def FormulaPart.eval (x : Nat → Bool) : FormulaPart → Bool
  | .inl bit => bit
  | .inr f => formulaBool false x f

private def FormulaPart.invert : FormulaPart → FormulaPart
  | .inl bit => .inl (!bit)
  | .inr f => .inr (.node (.inr .not) f .nil)

private def FormulaPart.join (disjoin : Bool) : FormulaPart → FormulaPart → FormulaPart
  | .inl bit, b => if bit = disjoin then .inl bit else b
  | a, .inl bit => if bit = disjoin then .inl bit else a
  | .inr a, .inr b => .inr (formulaJoin disjoin a b)

private lemma FullFormula.not_eval {f : WireFormula} (full : FullFormula f) (x : Nat → Bool) :
    formulaBool false x (.node (.inr .not) f .nil) = !(formulaBool false x f) := by
  obtain ⟨v, eq⟩ := full.hasValue x
  simp [formulaBool, formulaValue, GateOp.eval, eq]

private lemma FullFormula.join_eval {l r : WireFormula} (a : FullFormula l) (b : FullFormula r)
    (disjoin : Bool) (x : Nat → Bool) :
    formulaBool false x (formulaJoin disjoin l r) =
      boolJoin disjoin (formulaBool false x l) (formulaBool false x r) := by
  obtain ⟨u, eu⟩ := a.hasValue x
  obtain ⟨v, ev⟩ := b.hasValue x
  rw [formulaBool_join]
  simp [formulaBool, eu, ev]

private lemma FormulaPart.invert_spec (part : FormulaPart) (full : part.full) :
    part.invert.full ∧ part.invert.leaves = part.leaves ∧
      ∀ x, part.invert.eval x = !(part.eval x) := by
  cases part with
  | inl bit => exact ⟨trivial, rfl, fun _ => rfl⟩
  | inr f =>
    exact ⟨FullFormula.negate full, by simp [invert, leaves, formulaWires],
      fun x => FullFormula.not_eval full x⟩

private lemma FormulaPart.join_spec (disjoin : Bool) (a b : FormulaPart) (aFull : a.full) (bFull : b.full) :
    (join disjoin a b).full ∧ List.Sublist (join disjoin a b).leaves (a.leaves ++ b.leaves) ∧
      ∀ x, (join disjoin a b).eval x = boolJoin disjoin (a.eval x) (b.eval x) := by
  cases a with
  | inl u =>
    cases disjoin <;> cases u <;>
      simp [join, leaves, eval, boolJoin, bFull, FormulaPart.full]
    all_goals exact bFull
  | inr l =>
    cases b with
    | inl v =>
      cases disjoin <;> cases v <;>
        simp [join, leaves, eval, boolJoin, aFull, FormulaPart.full]
      all_goals exact aFull
    | inr r =>
      cases disjoin
      · exact ⟨FullFormula.band aFull bFull, List.Sublist.refl _,
          FullFormula.join_eval aFull bFull false⟩
      · exact ⟨FullFormula.bor aFull bFull, List.Sublist.refl _,
          FullFormula.join_eval aFull bFull true⟩

def restrictedRead (rename : Nat → Option Nat) (fixed x : Nat → Bool) (i : Nat) : Bool :=
  ((rename i).map x).getD (fixed i)

private lemma FullFormula.restrict_part {f : WireFormula} (full : FullFormula f)
    (rename : Nat → Option Nat) (fixed : Nat → Bool) :
    ∃ part : FormulaPart, part.full ∧ List.Sublist part.leaves ((formulaWires f).filterMap rename) ∧
      ∀ x, part.eval x = formulaBool false (restrictedRead rename fixed x) f := by
  induction full with
  | input i =>
    cases name : rename i with
    | none =>
      refine ⟨.inl (fixed i), trivial, ?_, ?_⟩
      · simp [FormulaPart.leaves]
      · intro x
        simp [FormulaPart.eval, formulaBool, formulaValue, formulaVar, restrictedRead, name]
    | some j =>
      refine ⟨.inr (formulaVar j), .input j, ?_, ?_⟩
      · simp [FormulaPart.leaves, formulaWires, formulaVar, name]
      · intro x
        simp [FormulaPart.eval, formulaBool, formulaValue, formulaVar, restrictedRead, name]
  | @negate a aFull ih =>
    obtain ⟨part, valid, leaves, eval⟩ := ih
    obtain ⟨invFull, same, invEval⟩ := part.invert_spec valid
    refine ⟨part.invert, invFull, ?_, ?_⟩
    · simpa [same, formulaWires] using leaves
    · intro x
      rw [invEval x, eval x, aFull.not_eval]
  | @band l r lFull rFull ihL ihR =>
    obtain ⟨a, fullA, wiresA, evalA⟩ := ihL
    obtain ⟨b, fullB, wiresB, evalB⟩ := ihR
    obtain ⟨valid, wires, evaluate⟩ := FormulaPart.join_spec false a b fullA fullB
    refine ⟨FormulaPart.join false a b, valid, ?_, ?_⟩
    · simpa [formulaWires, List.filterMap_append] using wires.trans (wiresA.append wiresB)
    · intro x
      rw [evaluate x, evalA x, evalB x]
      exact (lFull.join_eval rFull false _).symm
  | @bor l r lFull rFull ihL ihR =>
    obtain ⟨a, fullA, wiresA, evalA⟩ := ihL
    obtain ⟨b, fullB, wiresB, evalB⟩ := ihR
    obtain ⟨valid, wires, evaluate⟩ := FormulaPart.join_spec true a b fullA fullB
    refine ⟨FormulaPart.join true a b, valid, ?_, ?_⟩
    · simpa [formulaWires, List.filterMap_append] using wires.trans (wiresA.append wiresB)
    · intro x
      rw [evaluate x, evalA x, evalB x]
      exact (lFull.join_eval rFull true _).symm

private lemma restricted_leaves_nodup (rename : Nat → Option Nat)
    (injective : ∀ i j k, rename i = some k → rename j = some k → i = j) {leaves : List Nat}
    (once : ∀ i k, rename i = some k → leaves.count i ≤ 1) :
    (leaves.filterMap rename).Nodup := by
  induction leaves with
  | nil => simp
  | cons i rest ih =>
    have later : ∀ j k, rename j = some k → rest.count j ≤ 1 := by
      intro j k eq
      have bound := once j k eq
      simp only [List.count_cons] at bound
      split at bound <;> omega
    cases name : rename i with
    | none => simpa [name] using ih later
    | some k =>
      simp only [List.filterMap_cons, name, List.nodup_cons]
      refine ⟨?_, ih later⟩
      intro used
      obtain ⟨j, here, same⟩ := List.mem_filterMap.mp used
      have equal := injective i j k name same
      have positive := List.count_pos_iff.mpr (equal ▸ here : i ∈ rest)
      have bound := once i k name
      simp [List.count_cons] at bound
      omega

private lemma essential_formula_length {m : Nat} (g : (Fin m → Bool) → Bool)
    (essential : AllInputsEssential g) (formula : WireFormula)
    (eval : ∀ x, formulaBool false (inputValues x) formula = g x) :
    m ≤ (formulaWires formula).length := by
  have allInputs : Finset.range m ⊆ (formulaWires formula).toFinset := by
    intro i hi
    let index : Fin m := ⟨i, Finset.mem_range.mp hi⟩
    by_contra absent
    obtain ⟨x, y, agrees, differs⟩ := essential index
    have same := signedFormula_agree false formula (inputValues x) (inputValues y) (by
      intro j member
      apply inputValues_same x y index agrees j
      intro marked
      have equal : j = i := marked
      subst j
      exact absent (List.mem_toFinset.mpr member))
    exact differs (by simpa [phaseBit, eval x, eval y] using same)
  have count := Finset.card_le_card allInputs
  rw [Finset.card_range] at count
  exact count.trans (List.toFinset_card_le _)

private lemma restricted_formula_hasRoot {n m : Nat} (hm : 2 ≤ m)
    (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool)
    (gEssential : AllInputsEssential g) (gLow : g (fun _ => false) = true)
    (gHigh : g (fun _ => true) = false)
    (rename : Nat → Option Nat) (fixed : Nat → Bool)
    (within : ∀ i k, rename i = some k → k < m)
    (rel : ∀ x, g x = f (fun i : Fin n => restrictedRead rename fixed (inputValues x) i.val))
    (formula : WireFormula) (full : FullFormula formula)
    (scope : ∀ i ∈ formulaWires formula, i < n)
    (ev : ∀ x, formulaValue (inputValues x) formula = some (f x))
    (filteredUnique : ((formulaWires formula).filterMap rename).Nodup) :
    HasDisjointRoot (fun x => !(g x)) := by
  obtain ⟨part, valid, sublist, semantics⟩ := full.restrict_part rename fixed
  have evaluated (x : Fin m → Bool) : part.eval (inputValues x) = g x := by
    rw [semantics (inputValues x), rel x]
    unfold formulaBool
    let original : Fin n → Bool := fun i => restrictedRead rename fixed (inputValues x) i.val
    rw [formulaValue_agree formula _ (inputValues original) (by
      intro i member
      exact (inputValues_at original ⟨i, scope i member⟩).symm)]
    simp [ev, original]
  cases part with
  | inl bit =>
    have l := (evaluated (fun _ => false)).trans gLow
    have h := (evaluated (fun _ => true)).trans gHigh
    change bit = true at l
    change bit = false at h
    rw [l] at h
    contradiction
  | inr restricted =>
    have fullRestricted : FullFormula restricted := valid
    have uniqueRestricted : (formulaWires restricted).Nodup :=
      filteredUnique.sublist sublist
    have scopeRestricted : ∀ j ∈ formulaWires restricted, j < m := by
      intro j here
      obtain ⟨i, _, h⟩ := List.mem_filterMap.mp (sublist.subset here)
      exact within i j h
    have many := essential_formula_length g gEssential restricted evaluated
    apply hasRoot_of_signedFormula (fun x => !(g x)) (by simp [gLow]) (by simp [gHigh])
      restricted fullRestricted (by omega) uniqueRestricted scopeRestricted
    intro x
    have eq : formulaBool false (inputValues x) restricted = g x := evaluated x
    simp [phaseBit, eq]

lemma essential_decreasing_restricted_lower {n m : Nat} (hm : 2 ≤ m)
    (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool)
    (essential : AllInputsEssential f) (low : f (fun _ => false) = true)
    (high : f (fun _ => true) = false)
    (gEssential : AllInputsEssential g) (gLow : g (fun _ => false) = true)
    (gHigh : g (fun _ => true) = false) (noRoot : ¬ HasDisjointRoot (fun x => !(g x)))
    (rename : Nat → Option Nat) (fixed : Nat → Bool)
    (injective : ∀ i j k, rename i = some k → rename j = some k → i = j)
    (within : ∀ i k, rename i = some k → k < m)
    (rel : ∀ x, g x = f (fun i : Fin n => restrictedRead rename fixed (inputValues x) i.val))
    {size : Nat} (has : PEqualNP.MetaComplexity.HasCircuitSize n f size) : n + 1 ≤ size := by
  by_contra! small
  obtain ⟨formula, full, unique, scope, _, ev⟩ := decreasing_small_formula f essential low high small has
  apply noRoot
  apply restricted_formula_hasRoot hm f g gEssential gLow gHigh rename fixed within rel formula full scope ev
  exact restricted_leaves_nodup rename injective (fun i _ _ => List.nodup_iff_count_le_one.mp unique i)

lemma smallDecreasing_referenceBudget {n : Nat} (gs : List Gate) (o : Nat)
    (f : (Fin n → Bool) → Bool) (fan : ∀ g ∈ gs, Fan g)
    (evaluate : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = f x)
    (essential : AllInputsEssential f) (low : f (fun _ => false) = true)
    (high : f (fun _ => true) = false) (minimal : ¬ CanShorten n gs o)
    (cap : gs.length ≤ n + 1) :
    RegularGates n gs ∧ o = n + gs.length - 1 ∧ gs ≠ [] ∧
      (sharedReferences gs).card ≤ 1 ∧ ∀ i, (wireReferences gs).count i ≤ 2 := by
  have existsNot := endpoint_notCount_pos gs o f fan evaluate low high
  have counts := countNot_eq_gateCount_sub_budget gs
  have nonempty : gs ≠ [] := by
    intro empty
    simp [empty] at existsNot
  have nonconstant : CircuitNonconstant n gs o :=
    ⟨fun _ => false, fun _ => true, by rw [evaluate, evaluate, low, high]; decide⟩
  have ⟨regular, last⟩ : RegularGates n gs ∧ o = n + gs.length - 1 := by
    induction gs using List.reverseRecOn with
    | nil => exact (nonempty rfl).elim
    | append_singleton pre g _ =>
      obtain ⟨reg, out⟩ := minimalRegularLast pre g o fan nonconstant minimal
      refine ⟨reg, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega
  have essentialCircuit : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ j, j ≠ i → x j = y j) ∧
      (Circuit.mk gs o).eval (List.ofFn x) ≠ (Circuit.mk gs o).eval (List.ofFn y) := by
    simpa only [evaluate, AllInputsEssential] using essential
  have repeatBudget : (wireReferences gs).length - (wireReferences gs).toFinset.card ≤ 1 := by
    rw [minimalCircuit_references gs o fan regular last minimal essentialCircuit, Finset.card_range,
      (regularReferences_edges gs n regular).2, last]
    omega
  have bounds := referenceOccurrences_budget (wireReferences gs) 1 repeatBudget
  exact ⟨regular, last, nonempty, bounds⟩

private lemma sharedInputs_formula {n : Nat} (gs : List Gate) (o : Nat)
    (f : (Fin n → Bool) → Bool) (fan : ∀ g ∈ gs, Fan g)
    (evaluate : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = f x)
    (regular : RegularGates n gs) (last : o = n + gs.length - 1) (nonempty : gs ≠ [])
    (minimal : ¬ CanShorten n gs o) (inputs : ∀ i ∈ sharedReferences gs, i < n) :
    ∃ formula : WireFormula, FullFormula formula ∧ (∀ i ∈ formulaWires formula, i < n) ∧
      (∀ i, (formulaWires formula).count i ≤ (wireReferences gs).count i) ∧
      (∀ i ∉ sharedReferences gs, (formulaWires formula).count i ≤ 1) ∧
      ∀ x, formulaValue (inputValues x) formula = some (f x) := by
  let shared := sharedReferences gs
  let forest := cutForest shared gs n o
  have empty : forest.definitions = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p member
    have name := (cutForest_definition_name_mem shared gs n o p.1).mp
      (List.mem_map.mpr ⟨p, member, rfl⟩)
    have early := inputs p.1 name.2.2
    omega
  have len := List.length_pos_iff.mpr nonempty
  have before : o < n + gs.length := by omega
  have after : n ≤ o := by omega
  refine ⟨forest.output, (cutForest_full shared gs n o regular).1, ?_, ?_, ?_, ?_⟩
  · intro i member
    have used : i ∈ forest.wires := List.mem_append_left _ member
    exact ((cutForest_scope shared gs fan n o regular before i used)).elim id (inputs i)
  · intro i
    by_cases occurs : i ∈ formulaWires forest.output
    · have used : i ∈ forest.wires := List.mem_append_left _ occurs
      have early := ((cutForest_scope shared gs fan n o regular before i used)).elim id (inputs i)
      have expanded := minimalForest_expandOnce gs o fan regular last minimal
      change ExpandOnce shared gs n o at expanded
      have count := cutForest_countRetained shared gs fan n o expanded i (Or.inl early)
      change forest.wires.count i = _ at count
      have wires : forest.wires = formulaWires forest.output := by simp [CutForest.wires, empty]
      rw [wires] at count
      simp only [rawWireUses, if_neg (by omega : i ≠ o), Nat.add_zero] at count
      exact count.le
    · simp [List.count_eq_zero_of_not_mem occurs]
  · intro i unshared
    have bound := minimalForest_single_use gs o fan regular last after nonempty minimal i unshared
    change forest.wires.count i ≤ 1 at bound
    simpa only [CutForest.wires, empty, List.flatMap_nil, List.append_nil] using bound
  · intro x
    have result := cutForest_evaluate shared gs fan n o (inputValues x) regular
    change forest.evaluate (inputValues x) = _ at result
    simpa only [CutForest.evaluate, empty, evaluateDefinitions, ← evalInputValues, evaluate] using result

lemma repeatedInput_restriction_hasRoot {n m : Nat} (hm : 2 ≤ m) (gs : List Gate) (o : Nat)
    (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool)
    (fan : ∀ gate ∈ gs, Fan gate)
    (evaluate : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = f x)
    (regular : RegularGates n gs) (last : o = n + gs.length - 1) (nonempty : gs ≠ [])
    (minimal : ¬ CanShorten n gs o) (inputs : ∀ i ∈ sharedReferences gs, i < n)
    (gEssential : AllInputsEssential g) (gLow : g (fun _ => false) = true)
    (gHigh : g (fun _ => true) = false)
    (rename : Nat → Option Nat) (fixed : Nat → Bool)
    (dropsShared : ∀ i ∈ sharedReferences gs, rename i = none)
    (injective : ∀ i j k, rename i = some k → rename j = some k → i = j)
    (within : ∀ i k, rename i = some k → k < m)
    (rel : ∀ x, g x = f (fun i : Fin n => restrictedRead rename fixed (inputValues x) i.val)) :
    HasDisjointRoot (fun x => !(g x)) := by
  obtain ⟨formula, full, scope, _, once, value⟩ :=
    sharedInputs_formula gs o f fan evaluate regular last nonempty minimal inputs
  apply restricted_formula_hasRoot hm f g gEssential gLow gHigh rename fixed within rel formula full scope value
  apply restricted_leaves_nodup rename injective
  intro i k retained
  apply once i
  intro shared
  rw [dropsShared i shared] at retained
  simp at retained

lemma minimalCircuit_sharedGate_factor {n : Nat} (gs : List Gate) (o s : Nat)
    (f : (Fin n → Bool) → Bool) (fan : ∀ g ∈ gs, Fan g)
    (evaluate : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = f x)
    (regular : RegularGates n gs) (last : o = n + gs.length - 1) (nonempty : gs ≠ [])
    (minimal : ¬ CanShorten n gs o) (chosen : sharedReferences gs = {s}) (isGate : n ≤ s) :
    ∃ body outer : WireFormula,
      FullFormula body ∧ FullFormula outer ∧ (formulaWires body).Nodup ∧
      (∀ i ∈ formulaWires body, i < n) ∧
      (∀ i ∈ formulaWires outer, i < n ∨ i = s) ∧
      (∀ i ∈ formulaWires body, i ∉ formulaWires outer) ∧
      (∀ i, i ≠ s → (formulaWires outer).count i ≤ 1) ∧
      (formulaWires outer).count s ≤ (wireReferences gs).count s ∧
      ∀ x, formulaValue
        (Function.update (inputValues x) s (formulaBool false (inputValues x) body)) outer =
        some (f x) := by
  let shared := sharedReferences gs
  let forest := cutForest shared gs n o
  let names := forest.definitions.map Prod.fst
  have out := List.length_pos_iff.mpr nonempty
  have before : o < n + gs.length := by omega
  have after : n ≤ o := by omega
  have member : s ∈ shared := by simp [shared, chosen]
  have gateInRange : s < n + gs.length := by
    have points := (Finset.mem_filter.mp member).1
    have within := (regularReferences_edges gs n regular).1 points
    exact Nat.lt_of_lt_of_le (Finset.mem_range.mp within) (by omega)
  have namesSet : names.toFinset = {s} := by
    ext i
    rw [List.mem_toFinset]
    change i ∈ (cutForest shared gs n o).definitions.map Prod.fst ↔ i ∈ ({s} : Finset Nat)
    rw [cutForest_definition_name_mem]
    constructor
    · exact fun h => chosen ▸ h.2.2
    · intro h
      have same := Finset.mem_singleton.mp h
      subst i
      exact ⟨isGate, gateInRange, member⟩
  have uniqueNames : names.Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    exact (cutForest_definition_names_ordered shared gs n o).imp (fun ht => Nat.ne_of_lt ht)
  have one : names.length = 1 := by
    rw [← List.toFinset_card_of_nodup uniqueNames, namesSet, Finset.card_singleton]
  have oneDefinition : forest.definitions.length = 1 := by simpa [names] using one
  obtain ⟨p, only⟩ := List.length_eq_one_iff.mp oneDefinition
  have nameOf : p.1 = s := by
    have present : p.1 ∈ names.toFinset := by simp [names, only]
    simpa [namesSet] using present
  have defMember : p ∈ forest.definitions := by simp [only]
  have full := cutForest_full shared gs n o regular
  have bodyScope (i : Nat) (inBody : i ∈ formulaWires p.2) : i < n := by
    have early := cutForest_definition_inputs shared gs fan n o regular p defMember i inBody
    have used : i ∈ forest.wires := by simp [CutForest.wires, only, inBody]
    rcases cutForest_scope shared gs fan n o regular before i used with original | sharedInput
    · exact original
    · have eq : i = s := by simpa [shared, chosen] using sharedInput
      omega
  have once (i : Nat) (notS : i ≠ s) :
      (formulaWires forest.output).count i + (formulaWires p.2).count i ≤ 1 := by
    have unshared : i ∉ sharedReferences gs := by simpa [chosen] using notS
    have usage := minimalForest_single_use gs o fan regular last after nonempty minimal i unshared
    change forest.wires.count i ≤ 1 at usage
    simpa [CutForest.wires, only, List.count_append] using usage
  refine ⟨p.2, forest.output, full.2 p defMember, full.1, ?_, bodyScope, ?_, ?_, ?_, ?_, ?_⟩
  · apply List.nodup_iff_count_le_one.mpr
    intro i
    by_cases used : i ∈ formulaWires p.2
    · have early := bodyScope i used
      have bound := once i (by omega)
      omega
    · simp [List.count_eq_zero_of_not_mem used]
  · intro i used
    have within := cutForest_scope shared gs fan n o regular before i (List.mem_append_left _ used)
    exact within.imp id (fun h => by simpa [shared, chosen] using h)
  · intro i inner outer
    have early := bodyScope i inner
    have bound := once i (by omega)
    have leftCount := List.count_pos_iff.mpr outer
    have rightCount := List.count_pos_iff.mpr inner
    omega
  · intro i other
    have bound := once i other
    omega
  · have expanded := minimalForest_expandOnce gs o fan regular last minimal
    change ExpandOnce shared gs n o at expanded
    have count := cutForest_countRetained shared gs fan n o expanded s (Or.inr member)
    change forest.wires.count s = _ at count
    have beforeOut : s < o := by
      have used := (Finset.mem_filter.mp member).1
      exact last.symm ▸ Finset.mem_range.mp ((regularReferences_edges gs n regular).1 used)
    simp only [CutForest.wires, only, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append, rawWireUses, if_neg (Nat.ne_of_lt beforeOut), Nat.add_zero] at count
    omega
  · intro x
    have eval := cutForest_evaluate shared gs fan n o (inputValues x) regular
    change forest.evaluate (inputValues x) = _ at eval
    simpa only [CutForest.evaluate, only, evaluateDefinitions, nameOf, ← evalInputValues, evaluate]
      using eval

def mergeInputs {n : Nat} (inside : Finset (Fin n)) (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ inside then u i else v i

private lemma sharedGate_cofactors {n : Nat} (s : Nat) (f : (Fin n → Bool) → Bool)
    (body outer : WireFormula) (bodyScope : ∀ i ∈ formulaWires body, i < n)
    (outerScope : ∀ i ∈ formulaWires outer, i < n ∨ i = s)
    (apart : ∀ i ∈ formulaWires body, i ∉ formulaWires outer)
    (value : ∀ x, formulaValue
      (Function.update (inputValues x) s (formulaBool false (inputValues x) body)) outer = some (f x))
    (inside : Finset (Fin n)) (membership : ∀ i, i ∈ inside ↔ i.val ∈ formulaWires body) :
    ∃ selector : (Fin n → Bool) → Bool, ∀ a b, selector a = selector b →
      ∀ outside, f (mergeInputs inside a outside) = f (mergeInputs inside b outside) := by
  let selector := fun x : Fin n → Bool => formulaBool false (inputValues x) body
  refine ⟨selector, ?_⟩
  have selectorMerge (u v : Fin n → Bool) : selector (mergeInputs inside u v) = selector u := by
    dsimp [selector, formulaBool]
    rw [formulaValue_agree body _ (inputValues u)]
    intro i member
    let j : Fin n := ⟨i, bodyScope i member⟩
    change inputValues (mergeInputs inside u v) j.val = inputValues u j.val
    have insideJ : j ∈ inside := (membership j).mpr member
    simp [inputValues_at, mergeInputs, insideJ]
  intro a b eq outside
  let x := mergeInputs inside a outside
  let y := mergeInputs inside b outside
  have together : selector x = selector y := by
    simpa only [x, y, selectorMerge] using eq
  have same := formulaValue_agree outer
    (Function.update (inputValues x) s (selector x))
    (Function.update (inputValues y) s (selector y)) (by
      intro i member
      by_cases gate : i = s
      · subst i
        simpa using together
      simp only [Function.update_of_ne gate]
      have early := (outerScope i member).resolve_right gate
      let j : Fin n := ⟨i, early⟩
      change inputValues x j.val = inputValues y j.val
      have absent : j ∉ inside := fun used => apart i ((membership j).mp used) member
      simp [inputValues_at, x, y, mergeInputs, absent])
  change formulaValue (Function.update (inputValues x) s (formulaBool false (inputValues x) body)) outer =
    formulaValue (Function.update (inputValues y) s (formulaBool false (inputValues y) body)) outer at same
  rw [value x, value y] at same
  exact Option.some.inj same

private lemma formulaPart_hasRoot {m : Nat} (hm : 2 ≤ m) (g : (Fin m → Bool) → Bool)
    (essential : AllInputsEssential g) (low : g (fun _ => false) = true)
    (high : g (fun _ => true) = false)
    (part : FormulaPart) (full : part.full) (unique : part.leaves.Nodup)
    (scope : ∀ i ∈ part.leaves, i < m) (evaluate : ∀ x, part.eval (inputValues x) = g x) :
    HasDisjointRoot (fun x => !(g x)) := by
  cases part with
  | inl bit =>
    have l := (evaluate (fun _ => false)).trans low
    have h := (evaluate (fun _ => true)).trans high
    change bit = true at l
    change bit = false at h
    rw [l] at h
    contradiction
  | inr formula =>
    have leaves := essential_formula_length g essential formula evaluate
    exact hasRoot_of_signedFormula (fun x => !(g x)) (by simp [low]) (by simp [high]) formula
      full (by omega) unique scope (fun x => by
        have ev : formulaBool false (inputValues x) formula = g x := evaluate x
        simp [phaseBit, ev])

lemma sharedGate_restriction_hasRoot {n m : Nat} (hm : 2 ≤ m) (s : Nat)
    (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool)
    (body outer : WireFormula)
    (outerFull : FullFormula outer)
    (bodyScope : ∀ i ∈ formulaWires body, i < n)
    (outerScope : ∀ i ∈ formulaWires outer, i < n ∨ i = s)
    (outerOnce : ∀ i, i ≠ s → (formulaWires outer).count i ≤ 1)
    (evaluate : ∀ x, formulaValue
      (Function.update (inputValues x) s (formulaBool false (inputValues x) body)) outer =
      some (f x))
    (essential : AllInputsEssential g) (low : g (fun _ => false) = true)
    (high : g (fun _ => true) = false)
    (rename : Nat → Option Nat) (fixed : Nat → Bool)
    (dropsGate : rename s = none) (dropsBody : ∀ i ∈ formulaWires body, rename i = none)
    (injective : ∀ i j k, rename i = some k → rename j = some k → i = j)
    (within : ∀ i k, rename i = some k → k < m)
    (rel : ∀ x, g x = f (fun i : Fin n => restrictedRead rename fixed (inputValues x) i.val)) :
    HasDisjointRoot (fun x => !(g x)) := by
  let bit := formulaBool false fixed body
  let pinned := Function.update fixed s bit
  obtain ⟨part, full, sublist, evaluates⟩ := outerFull.restrict_part rename pinned
  apply formulaPart_hasRoot hm g essential low high part full
  · apply List.Nodup.sublist sublist
    apply restricted_leaves_nodup rename injective
    intro i k keep
    apply outerOnce
    intro same
    subst i
    rw [dropsGate] at keep
    contradiction
  · intro j member
    obtain ⟨i, _, keep⟩ := List.mem_filterMap.mp (sublist.subset member)
    exact within i j keep
  · intro x
    let original : Fin n → Bool := fun i => restrictedRead rename fixed (inputValues x) i.val
    have fixedBody : formulaBool false (inputValues original) body = bit := by
      unfold bit formulaBool
      rw [formulaValue_agree body _ fixed]
      intro i member
      let j : Fin n := ⟨i, bodyScope i member⟩
      change inputValues original j.val = fixed j.val
      rw [inputValues_at]
      change restrictedRead rename fixed (inputValues x) i = fixed i
      simp [restrictedRead, dropsBody i member]
    have agree : ∀ i ∈ formulaWires outer,
        restrictedRead rename pinned (inputValues x) i = (Function.update (inputValues original) s bit) i := by
      intro i member
      by_cases gate : i = s
      · subst i
        simp [restrictedRead, dropsGate, pinned]
      have early := (outerScope i member).resolve_right gate
      let j : Fin n := ⟨i, early⟩
      change restrictedRead rename pinned (inputValues x) j.val =
        (Function.update (inputValues original) s bit) j.val
      rw [Function.update_of_ne gate]
      change restrictedRead rename pinned (inputValues x) j.val = inputValues original j.val
      rw [inputValues_at]
      change restrictedRead rename pinned (inputValues x) i = restrictedRead rename fixed (inputValues x) i
      simp [restrictedRead, pinned, gate]
    have ev := evaluates (inputValues x)
    rw [ev, rel x]
    unfold formulaBool
    rw [formulaValue_agree outer _ _ agree, ← fixedBody, evaluate]
    rfl

private lemma sharedGate_body_restriction_hasRoot {n m : Nat} (hm : 2 ≤ m) (s : Nat)
    (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool)
    (body outer : WireFormula) (bodyFull : FullFormula body)
    (bodyUnique : (formulaWires body).Nodup)
    (bodyScope : ∀ i ∈ formulaWires body, i < n)
    (outerScope : ∀ i ∈ formulaWires outer, i < n ∨ i = s)
    (evaluate : ∀ x, formulaValue
      (Function.update (inputValues x) s (formulaBool false (inputValues x) body)) outer =
      some (f x))
    (essential : AllInputsEssential g) (low : g (fun _ => false) = true)
    (high : g (fun _ => true) = false)
    (rename : Nat → Option Nat) (fixed : Nat → Bool)
    (dropsOuter : ∀ i ∈ formulaWires outer, i ≠ s → rename i = none)
    (injective : ∀ i j k, rename i = some k → rename j = some k → i = j)
    (within : ∀ i k, rename i = some k → k < m)
    (rel : ∀ x, g x = f (fun i : Fin n => restrictedRead rename fixed (inputValues x) i.val)) :
    HasDisjointRoot (fun x => !(g x)) := by
  let unary (bit : Bool) := formulaBool false (Function.update fixed s bit) outer
  obtain ⟨part, full, sublist, ev⟩ := bodyFull.restrict_part rename fixed
  have unique : part.leaves.Nodup := by
    apply List.Nodup.sublist sublist
    exact restricted_leaves_nodup rename injective
      (fun i _ _ => List.nodup_iff_count_le_one.mp bodyUnique i)
  have scope (i : Nat) (used : i ∈ part.leaves) : i < m := by
    obtain ⟨j, _, retained⟩ := List.mem_filterMap.mp (sublist.subset used)
    exact within j i retained
  have via (x : Fin m → Bool) : unary (part.eval (inputValues x)) = g x := by
    let original : Fin n → Bool := fun i => restrictedRead rename fixed (inputValues x) i.val
    have bodyValue : part.eval (inputValues x) = formulaBool false (inputValues original) body := by
      rw [ev]
      unfold formulaBool
      rw [formulaValue_agree body _ (inputValues original)]
      intro i used
      let j : Fin n := ⟨i, bodyScope i used⟩
      change restrictedRead rename fixed (inputValues x) j.val = inputValues original j.val
      rw [inputValues_at]
    rw [bodyValue, rel x]
    unfold unary
    unfold formulaBool at *
    rw [formulaValue_agree outer _
      (Function.update (inputValues original) s ((formulaValue (inputValues original) body).getD false))]
    · rw [evaluate]
      rfl
    · intro i used
      by_cases gate : i = s
      · subst i
        simp
      rw [Function.update_of_ne gate, Function.update_of_ne gate]
      let j : Fin n := ⟨i, (outerScope i used).resolve_right gate⟩
      change fixed j.val = inputValues original j.val
      rw [inputValues_at]
      change fixed i = restrictedRead rename fixed (inputValues x) i
      simp [restrictedRead, dropsOuter i used gate]
  cases first : unary false <;> cases second : unary true
  · have contra := (via (fun _ => false)).trans low
    cases bit : part.eval (inputValues (fun _ : Fin m => false)) <;>
      simp [bit, first, second] at contra
  · apply formulaPart_hasRoot hm g essential low high part full unique scope
    intro x
    have computes := via x
    cases bit : part.eval (inputValues x) <;> simp [bit, first, second] at computes ⊢ <;> exact computes
  · obtain ⟨flipFull, leaves, flipValue⟩ := part.invert_spec full
    apply formulaPart_hasRoot hm g essential low high part.invert flipFull (leaves.symm ▸ unique)
    · simpa [leaves] using scope
    · intro x
      rw [flipValue]
      have computes := via x
      cases bit : part.eval (inputValues x) <;> simp [bit, first, second] at computes ⊢ <;> exact computes
  · have contra := (via (fun _ => true)).trans high
    cases bit : part.eval (inputValues (fun _ : Fin m => true)) <;>
      simp [bit, first, second] at contra

structure InputMinor {n : Nat} (f : (Fin n → Bool) → Bool) where
  dimension : Nat
  two : 2 ≤ dimension
  table : (Fin dimension → Bool) → Bool
  essential : AllInputsEssential table
  low : table (fun _ => false) = true
  high : table (fun _ => true) = false
  noRoot : ¬ HasDisjointRoot (fun x => !(table x))
  rename : Nat → Option Nat
  fixed : Nat → Bool
  dropsOutside : ∀ i, n ≤ i → rename i = none
  injective : ∀ i j k, rename i = some k → rename j = some k → i = j
  within : ∀ i k, rename i = some k → k < dimension
  rel : ∀ x, table x = f (fun i : Fin n => restrictedRead rename fixed (inputValues x) i.val)

def ThreeCofactors {n : Nat} (f : (Fin n → Bool) → Bool) (inside : Finset (Fin n)) : Prop :=
  ∃ a b c ab bc ac : Fin n → Bool,
    f (mergeInputs inside a ab) ≠ f (mergeInputs inside b ab) ∧
    f (mergeInputs inside b bc) ≠ f (mergeInputs inside c bc) ∧
    f (mergeInputs inside a ac) ≠ f (mergeInputs inside c ac)

def ExcludesSharedGate {n : Nat} (f : (Fin n → Bool) → Bool) (inside : Finset (Fin n)) : Prop :=
  ThreeCofactors f inside ∨ ∃ m : InputMinor f,
    (∀ i : Fin n, i ∈ inside → m.rename i.val = none) ∨
    (∀ i : Fin n, i ∉ inside → m.rename i.val = none)

private lemma threeCofactors_excludesSelector {n : Nat} (f : (Fin n → Bool) → Bool)
    (inside : Finset (Fin n)) (three : ThreeCofactors f inside)
    (selector : (Fin n → Bool) → Bool)
    (group : ∀ a b, selector a = selector b → ∀ outside,
      f (mergeInputs inside a outside) = f (mergeInputs inside b outside)) : False := by
  obtain ⟨a, b, c, ab, bc, ac, hab, hbc, hac⟩ := three
  have neAB : selector a ≠ selector b := fun eq => hab (group a b eq ab)
  have neBC : selector b ≠ selector c := fun eq => hbc (group b c eq bc)
  have neAC : selector a ≠ selector c := fun eq => hac (group a c eq ac)
  cases ha : selector a <;> cases hb : selector b <;> cases hc : selector c <;>
    simp_all

def OutsideFiber {n : Nat} (shared keep : Finset (Fin n)) (neutral : Bool)
    (x : Fin n → Bool) : Fin n → Bool :=
  fillOutside (shared ∪ keep) neutral x

def FiberEndpoints {n : Nat} (f : (Fin n → Bool) → Bool) (shared : Finset (Fin n)) : Prop :=
  (∀ x, f (fillOutside shared false x) = true → f x = true) ∧
  (∀ x, f (fillOutside shared true x) = false → f x = false)

private lemma fiber_split {n : Nat} (f a b : (Fin n → Bool) → Bool)
    (shared keep : Finset (Fin n)) (join : Bool)
    (ends : FiberEndpoints f shared)
    (split : ∀ x, f x = boolJoin join (a x) (b x))
    (aAgree : ∀ x y, (∀ i ∈ shared ∪ keep, x i = y i) → a x = a y)
    (bAgree : ∀ x y, (∀ i ∈ shared ∪ (Finset.univ \ keep), x i = y i) → b x = b y) :
    ∀ x, f x = boolJoin join
      (f (OutsideFiber shared keep (!join) x))
      (f (OutsideFiber shared (Finset.univ \ keep) (!join) x)) := by
  intro x
  let other := Finset.univ \ keep
  let neutral := !join
  let left := OutsideFiber shared keep neutral x
  let right := OutsideFiber shared other neutral x
  let anchor := fillOutside shared neutral x
  have aLeft : a left = a x := by
    apply aAgree
    intro i member
    simp [left, OutsideFiber, fillOutside, member]
  have bRight : b right = b x := by
    apply bAgree
    intro i member
    simp [right, OutsideFiber, fillOutside, other, member]
  have aRight : a right = a anchor := by
    apply aAgree
    intro i member
    by_cases hs : i ∈ shared
    · simp [right, OutsideFiber, fillOutside, anchor, hs]
    have hk : i ∈ keep := (Finset.mem_union.mp member).resolve_left hs
    simp [right, OutsideFiber, fillOutside, anchor, hs, other, hk]
  have bLeft : b left = b anchor := by
    apply bAgree
    intro i member
    by_cases hs : i ∈ shared
    · simp [left, OutsideFiber, fillOutside, anchor, hs]
    have ho : i ∈ other := (Finset.mem_union.mp member).resolve_left hs
    have hk : i ∉ keep := (Finset.mem_sdiff.mp ho).2
    simp [left, OutsideFiber, fillOutside, anchor, hs, hk]
  change f x = boolJoin join (f left) (f right)
  cases join
  · change f x = (f left && f right)
    by_cases top : f anchor = false
    · have all (y : Fin n → Bool) (same : fillOutside shared true y = anchor) : f y = false :=
        ends.2 y (same.symm ▸ top)
      have l := all left (by
        funext i
        by_cases hs : i ∈ shared <;> simp [left, OutsideFiber, fillOutside, anchor, neutral, hs])
      have r := all right (by
        funext i
        by_cases hs : i ∈ shared <;> simp [right, OutsideFiber, fillOutside, anchor, neutral, hs])
      rw [all x rfl, l, r]
      rfl
    · have top' : f anchor = true := by cases e : f anchor <;> simp_all
      rw [split] at top'
      have sides : a anchor = true ∧ b anchor = true := by
        simpa [boolJoin, Bool.and_eq_true] using top'
      rw [split x, split left, split right, aLeft, bRight, aRight, bLeft, sides.1, sides.2]
      simp [boolJoin]

  · change f x = (f left || f right)
    by_cases bottom : f anchor = true
    · have all (y : Fin n → Bool) (same : fillOutside shared false y = anchor) : f y = true :=
        ends.1 y (same.symm ▸ bottom)
      have l := all left (by
        funext i
        by_cases hs : i ∈ shared <;> simp [left, OutsideFiber, fillOutside, anchor, neutral, hs])
      have r := all right (by
        funext i
        by_cases hs : i ∈ shared <;> simp [right, OutsideFiber, fillOutside, anchor, neutral, hs])
      rw [all x rfl, l, r]
      rfl
    · have bottom' : f anchor = false := by cases e : f anchor <;> simp_all
      rw [split] at bottom'
      have sides : a anchor = false ∧ b anchor = false := by
        simpa [boolJoin, Bool.or_eq_false_iff] using bottom'
      rw [split x, split left, split right, aLeft, bRight, aRight, bLeft, sides.1, sides.2]
      simp [boolJoin]

def FiberSplit {n : Nat} (f : (Fin n → Bool) → Bool)
    (shared keep : Finset (Fin n)) : Prop :=
  ∃ join : Bool, ∀ x, f x = boolJoin join
    (f (OutsideFiber shared keep (!join) x))
    (f (OutsideFiber shared (Finset.univ \ keep) (!join) x))

private def splitAssignment {n : Nat} (rows : Array (Nat × Nat)) (keep : Finset (Fin n))
    (join : Bool) (i : Fin n) : Bool :=
  let pair := rows[PEqualNP.MetaComplexity.tableIndex (fun j => decide (j ∈ keep))]?.getD (0, 0)
  (if join then pair.2 else pair.1).testBit i.val

private def SplitConflicts {n : Nat} (f : (Fin n → Bool) → Bool) (shared keep : Finset (Fin n))
    (rows : Array (Nat × Nat)) : Prop :=
  ∀ join : Bool,
    let x := splitAssignment rows keep join
    f x ≠ boolJoin join (f (OutsideFiber shared keep (!join) x))
      (f (OutsideFiber shared (Finset.univ \ keep) (!join) x))

private lemma splitConflicts_noFiberSplit {n : Nat} {f : (Fin n → Bool) → Bool}
    {shared keep : Finset (Fin n)} {rows : Array (Nat × Nat)}
    (conflict : SplitConflicts f shared keep rows) : ¬ FiberSplit f shared keep := by
  rintro ⟨join, value⟩
  exact conflict join (value (splitAssignment rows keep join))

private lemma splitConflicts_noDisjointRoot {n : Nat} {f : (Fin n → Bool) → Bool}
    {rows : Array (Nat × Nat)}
    (conflict : ∀ keep, keep.Nonempty → (Finset.univ \ keep).Nonempty →
      SplitConflicts f ∅ keep rows) : ¬ HasDisjointRoot f := by
  rintro ⟨keep, left, right, root⟩
  apply splitConflicts_noFiberSplit (conflict keep left right)
  rcases root with andRoot | orRoot
  · exact ⟨false, by simpa [OutsideFiber, boolJoin] using andRoot⟩
  · exact ⟨true, by simpa [OutsideFiber, boolJoin] using orRoot⟩

private lemma FullFormula.oneLeaf_phase {formula : WireFormula}
    (full : FullFormula formula) (wire : Nat) (leaves : formulaWires formula = [wire]) :
    ∃ phase : Bool, ∀ x, formulaBool false x formula = phaseBit phase (x wire) := by
  induction full with
  | input i =>
    have same : i = wire := by simpa [formulaWires, formulaVar] using leaves
    subst i
    exact ⟨false, fun x => rfl⟩
  | negate a ih =>
    have single := ih (by simpa [formulaWires] using leaves)
    obtain ⟨phase, eval⟩ := single
    refine ⟨!phase, ?_⟩
    intro x
    rw [a.not_eval, eval]
    cases phase <;> cases x wire <;> decide
  | @band l r lFull rFull _ _ =>
    obtain ⟨a, al⟩ := lFull.hasInput
    obtain ⟨b, br⟩ := rFull.hasInput
    have ll : 0 < (formulaWires l).length := List.length_pos_iff.mpr (fun none => by simp [none] at al)
    have rl : 0 < (formulaWires r).length := List.length_pos_iff.mpr (fun none => by simp [none] at br)
    have len := congrArg List.length leaves
    change (formulaWires l ++ formulaWires r).length = 1 at len
    rw [List.length_append] at len
    omega
  | @bor l r lFull rFull _ _ =>
    obtain ⟨a, al⟩ := lFull.hasInput
    obtain ⟨b, br⟩ := rFull.hasInput
    have ll : 0 < (formulaWires l).length := List.length_pos_iff.mpr (fun none => by simp [none] at al)
    have rl : 0 < (formulaWires r).length := List.length_pos_iff.mpr (fun none => by simp [none] at br)
    have len := congrArg List.length leaves
    change (formulaWires l ++ formulaWires r).length = 1 at len
    rw [List.length_append] at len
    omega

def HasReadOnceFormula {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ formula : WireFormula, FullFormula formula ∧ (formulaWires formula).Nodup ∧
    (∀ i ∈ formulaWires formula, i < n) ∧
    ∃ phase : Bool, ∀ x, phaseBit phase (formulaBool false (inputValues x) formula) = f x

private lemma inputMinor_excludesReadOnce {n : Nat} {f : (Fin n → Bool) → Bool}
    (m : InputMinor f) : ¬ HasReadOnceFormula (fun x => !(f x)) := by
  rintro ⟨formula, full, unique, scope, phase, value⟩
  have run (x : Fin n → Bool) : ∃ bit,
      formulaValue (inputValues x) formula = some bit ∧ phaseBit phase bit = !(f x) := by
    obtain ⟨bit, eq⟩ := full.hasValue (inputValues x)
    exact ⟨bit, eq, by simpa [formulaBool, eq] using value x⟩
  have filtered := restricted_leaves_nodup m.rename m.injective (fun i _ _ => List.nodup_iff_count_le_one.mp unique i)
  apply m.noRoot
  cases phase
  · apply restricted_formula_hasRoot m.two f m.table m.essential
      m.low m.high m.rename m.fixed m.within m.rel
      (.node (.inr .not) formula .nil) full.negate
    · simpa [formulaWires] using scope
    · intro x
      obtain ⟨bit, eq, h⟩ := run x
      change bit = !(f x) at h
      subst bit
      simp [formulaValue, GateOp.eval, eq]
    · simpa [formulaWires] using filtered
  · apply restricted_formula_hasRoot m.two f m.table m.essential
      m.low m.high m.rename m.fixed m.within m.rel formula full scope _ filtered
    intro x
    obtain ⟨bit, eq, h⟩ := run x
    have hb : bit = f x := by
      cases bit <;> cases e : f x <;> simp_all [phaseBit]
    simpa [hb] using eq

private lemma activeFiber_projection {n : Nat} (f a b : (Fin n → Bool) → Bool)
    (shared keep : Finset (Fin n)) (join : Bool)
    (split : ∀ x, f x = boolJoin join (a x) (b x))
    (aAgree : ∀ x y, (∀ i ∈ shared ∪ keep, x i = y i) → a x = a y)
    (bAgree : ∀ x y, (∀ i ∈ shared ∪ (Finset.univ \ keep), x i = y i) → b x = b y)
    (active : ∀ x, f (fillOutside shared (!join) x) = !join) :
    (∀ x, f (OutsideFiber shared keep (!join) x) = a x) ∧
    (∀ x, f (OutsideFiber shared (Finset.univ \ keep) (!join) x) = b x) := by
  let other := Finset.univ \ keep
  have factors (x : Fin n → Bool) :
      a (fillOutside shared (!join) x) = !join ∧ b (fillOutside shared (!join) x) = !join := by
    have both := (split (fillOutside shared (!join) x)).symm.trans (active x)
    cases join <;> simpa [boolJoin] using both
  constructor
  · intro x
    let left := OutsideFiber shared keep (!join) x
    have aEq : a left = a x := by
      apply aAgree
      intro i member
      simp [left, OutsideFiber, fillOutside, member]
    have bEq : b left = b (fillOutside shared (!join) x) := by
      apply bAgree
      intro i member
      by_cases hs : i ∈ shared
      · simp [left, OutsideFiber, fillOutside, hs]
      have hk : i ∉ keep := (Finset.mem_sdiff.mp ((Finset.mem_union.mp member).resolve_left hs)).2
      simp [left, OutsideFiber, fillOutside, hs, hk]
    rw [show f (OutsideFiber shared keep (!join) x) = f left from rfl, split left, aEq, bEq, (factors x).2]
    cases join <;> simp [boolJoin]
  · intro x
    let right := OutsideFiber shared other (!join) x
    have bEq : b right = b x := by
      apply bAgree
      intro i member
      simp [right, OutsideFiber, fillOutside, other, member]
    have aEq : a right = a (fillOutside shared (!join) x) := by
      apply aAgree
      intro i member
      by_cases hs : i ∈ shared
      · simp [right, OutsideFiber, fillOutside, hs]
      have hk : i ∈ keep := (Finset.mem_union.mp member).resolve_left hs
      simp [right, OutsideFiber, fillOutside, hs, other, hk]
    rw [show f (OutsideFiber shared (Finset.univ \ keep) (!join) x) = f right from rfl,
      split right, bEq, aEq, (factors x).1]
    cases join <;> simp [boolJoin]

private lemma inputMinor_excludesProjection {n : Nat} {f : (Fin n → Bool) → Bool}
    (shared keep : Finset (Fin n)) (join : Bool) (m : InputMinor f)
    (pinned : ∀ i : Fin n, i ∉ shared ∪ keep → m.rename i.val = none ∧ m.fixed i.val = !join) :
    ¬ HasReadOnceFormula (fun x => !(f (OutsideFiber shared keep (!join) x))) := by
  apply inputMinor_excludesReadOnce
  refine ⟨m.dimension, m.two, m.table, m.essential, m.low, m.high, m.noRoot, m.rename, m.fixed,
    m.dropsOutside, m.injective, m.within, ?_⟩
  intro x
  rw [m.rel x]
  congr 2
  funext i
  by_cases inside : i ∈ shared ∪ keep
  · simp [OutsideFiber, fillOutside, inside]
  · obtain ⟨renamed, fixed⟩ := pinned i inside
    simp [OutsideFiber, fillOutside, restrictedRead, inside, renamed, fixed]

def RefinedFiberSplit {n : Nat} (f : (Fin n → Bool) → Bool)
    (shared keep : Finset (Fin n)) : Prop :=
  ∃ join : Bool,
    (∀ x, f x = boolJoin join
      (f (OutsideFiber shared keep (!join) x))
      (f (OutsideFiber shared (Finset.univ \ keep) (!join) x))) ∧
    ((∀ x, f (fillOutside shared (!join) x) = !join) →
      HasReadOnceFormula (fun x => f (OutsideFiber shared keep (!join) x)) ∧
      HasReadOnceFormula (fun x => f (OutsideFiber shared (Finset.univ \ keep) (!join) x)))

instance {n : Nat} {f : (Fin n → Bool) → Bool} {shared keep : Finset (Fin n)} :
    Coe (RefinedFiberSplit f shared keep) (FiberSplit f shared keep) where
  coe := fun ⟨join, equation, _⟩ => ⟨join, equation⟩

private lemma signedParts_fiberSplit {n : Nat} (f : (Fin n → Bool) → Bool)
    (l r : WireFormula) (join phase : Bool) (shared : Finset (Fin n))
    (scopeL : ∀ i ∈ formulaWires l, i < n) (scopeR : ∀ i ∈ formulaWires r, i < n)
    (ends : FiberEndpoints f shared) (leftFull : FullFormula l) (rightFull : FullFormula r)
    (overlap : ∀ i : Fin n, i.val ∈ formulaWires l → i.val ∈ formulaWires r → i ∈ shared)
    (computes : ∀ x, f x = boolJoin join (phaseBit phase (formulaBool false (inputValues x) l))
      (phaseBit phase (formulaBool false (inputValues x) r))) :
    let keep := Finset.univ.filter (fun i : Fin n => i.val ∈ formulaWires l)
    (∀ x, f x = boolJoin join
      (f (OutsideFiber shared keep (!join) x))
      (f (OutsideFiber shared (Finset.univ \ keep) (!join) x))) ∧
    (((formulaWires l).Nodup ∧ (formulaWires r).Nodup) →
      (∀ x, f (fillOutside shared (!join) x) = !join) →
        HasReadOnceFormula (fun x => f (OutsideFiber shared keep (!join) x)) ∧
        HasReadOnceFormula (fun x => f (OutsideFiber shared (Finset.univ \ keep) (!join) x))) := by
  let a := fun x => phaseBit phase (formulaBool false x l)
  let b := fun x => phaseBit phase (formulaBool false x r)
  let keep := Finset.univ.filter (fun i : Fin n => i.val ∈ formulaWires l)
  have aAgree (x y : Fin n → Bool) (same : ∀ i ∈ shared ∪ keep, x i = y i) :
      a (inputValues x) = a (inputValues y) := by
    apply signedFormula_agree phase l
    intro i member
    let j : Fin n := ⟨i, scopeL i member⟩
    change inputValues x j.val = inputValues y j.val
    rw [inputValues_at, inputValues_at]
    exact same j (Finset.mem_union_right _ (by simp [keep, j, member]))
  have bAgree (x y : Fin n → Bool) (same : ∀ i ∈ shared ∪ (Finset.univ \ keep), x i = y i) :
      b (inputValues x) = b (inputValues y) := by
    apply signedFormula_agree phase r
    intro i member
    let j : Fin n := ⟨i, scopeR i member⟩
    change inputValues x j.val = inputValues y j.val
    rw [inputValues_at, inputValues_at]
    apply same
    by_cases first : i ∈ formulaWires l
    · exact Finset.mem_union_left _ (overlap j first member)
    · apply Finset.mem_union_right
      simp [keep, j, first]
  refine ⟨fiber_split f _ _ shared keep join ends computes aAgree bAgree, ?_⟩
  intro unique active
  obtain ⟨left, right⟩ := activeFiber_projection f _ _ shared keep join computes aAgree bAgree active
  exact ⟨⟨l, leftFull, unique.1, scopeL, phase, fun x => (left x).symm⟩,
    ⟨r, rightFull, unique.2, scopeR, phase, fun x => (right x).symm⟩⟩

def ConstantInputFiber {n : Nat} (f : (Fin n → Bool) → Bool) (r : Fin n) : Prop :=
  ∃ bit value, ∀ x, x r = bit → f x = value

def HasSharedInputRoot {n : Nat} (f : (Fin n → Bool) → Bool) (r : Fin n) : Prop :=
  ∃ keep : Finset (Fin n), (keep.erase r).Nonempty ∧
    (Finset.univ \ insert r keep).Nonempty ∧ RefinedFiberSplit f {r} keep

private lemma wires_singleton (xs : List Nat) (r : Nat) (present : r ∈ xs)
    (one : xs.count r ≤ 1) (all : ∀ i ∈ xs, i = r) : xs = [r] := by
  cases xs with
  | nil => simp at present
  | cons x rest =>
    have eq := all x (by simp)
    subst x
    congr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i used
    have same := all i (List.mem_cons_of_mem _ used)
    subst i
    have pos := List.count_pos_iff.mpr used
    simp only [List.count_cons, beq_self_eq_true, ite_true] at one
    omega

private lemma singletonFactor_fiber {n : Nat} (f b : (Fin n → Bool) → Bool)
    (i : Fin n) (a : WireFormula) (join phase : Bool) (full : FullFormula a)
    (leaves : formulaWires a = [i.val])
    (split : ∀ x, f x = boolJoin join (phaseBit phase (formulaBool false (inputValues x) a)) (b x)) :
    ConstantInputFiber f i := by
  obtain ⟨inside, eval⟩ := full.oneLeaf_phase i.val leaves
  refine ⟨phaseBit inside (phaseBit phase join), join, ?_⟩
  intro x pinned
  rw [split x, eval, inputValues_at, pinned]
  cases join <;> cases phase <;> cases inside <;> cases b x <;> rfl

private lemma oneRepeated_formula_root {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (formula : WireFormula) (full : FullFormula formula)
    (many : 2 ≤ (formulaWires formula).length) (scope : ∀ j ∈ formulaWires formula, j < n)
    (computes : ∀ x, phaseBit true (formulaBool false (inputValues x) formula) = f x)
    (emptyEnds : FiberEndpoints f ∅) (fixedEnds : FiberEndpoints f {i})
    (two : (formulaWires formula).count i.val ≤ 2)
    (unique : ∀ j : Nat, j ≠ i.val → (formulaWires formula).count j ≤ 1) :
    HasDisjointRoot f ∨ ConstantInputFiber f i ∨ HasSharedInputRoot f i := by
  obtain ⟨join, phase, l, r, lFull, rFull, wires, eval⟩ := full.signedRootForm many true
  have scopeL (j : Nat) (used : j ∈ formulaWires l) : j < n :=
    scope j (wires.symm ▸ List.mem_append_left _ used)
  have scopeR (j : Nat) (used : j ∈ formulaWires r) : j < n :=
    scope j (wires.symm ▸ List.mem_append_right _ used)
  have both (j : Nat) (hl : j ∈ formulaWires l) (hr : j ∈ formulaWires r) : j = i.val := by
    by_contra different
    have h := unique j different
    rw [wires, List.count_append] at h
    have a := List.count_pos_iff.mpr hl
    have b := List.count_pos_iff.mpr hr
    omega
  have divided (x : Fin n → Bool) : f x = boolJoin join
      (phaseBit phase (formulaBool false (inputValues x) l))
      (phaseBit phase (formulaBool false (inputValues x) r)) :=
    (computes x).symm.trans (eval (inputValues x))
  let keep := Finset.univ.filter (fun j : Fin n => j.val ∈ formulaWires l)
  by_cases shared : i.val ∈ formulaWires l ∧ i.val ∈ formulaWires r
  · have rPos := List.count_pos_iff.mpr shared.2
    have lPos := List.count_pos_iff.mpr shared.1
    rw [wires, List.count_append] at two
    by_cases onlyL : ∀ j ∈ formulaWires l, j = i.val
    · exact Or.inr (Or.inl (singletonFactor_fiber f
        (fun x => phaseBit phase (formulaBool false (inputValues x) r)) i l join phase lFull
        (wires_singleton _ _ shared.1 (by omega) onlyL) divided))
    by_cases onlyR : ∀ j ∈ formulaWires r, j = i.val
    · refine Or.inr (Or.inl (singletonFactor_fiber f
        (fun x => phaseBit phase (formulaBool false (inputValues x) l)) i r join phase rFull
        (wires_singleton _ _ shared.2 (by omega) onlyR) ?_))
      intro x
      rw [divided x]
      cases join <;> simp [boolJoin, Bool.and_comm, Bool.or_comm]
    push_neg at onlyL onlyR
    obtain ⟨a, aUsed, aDiff⟩ := onlyL
    obtain ⟨b, bUsed, bDiff⟩ := onlyR
    let j : Fin n := ⟨a, scopeL a aUsed⟩
    let k : Fin n := ⟨b, scopeR b bUsed⟩
    have jNe : j ≠ i := fun eq => aDiff (congrArg Fin.val eq)
    have kNe : k ≠ i := fun eq => bDiff (congrArg Fin.val eq)
    have kAway : b ∉ formulaWires l := fun member => bDiff (both b member bUsed)
    refine Or.inr (Or.inr ⟨keep, ⟨j, by simp [keep, jNe, j, aUsed]⟩,
      ⟨k, by simp [keep, kNe, k, kAway]⟩, ?_⟩)
    have projection := signedParts_fiberSplit f l r join phase {i} scopeL scopeR fixedEnds
      lFull rFull (fun j hl hr => Finset.mem_singleton.mpr (Fin.ext (both j.val hl hr))) divided
    refine ⟨join, projection.1, projection.2 ⟨?_, ?_⟩⟩
    · apply List.nodup_iff_count_le_one.mpr
      intro j
      by_cases same : j = i.val
      · subst j
        omega
      · have h := unique j same
        rw [wires, List.count_append] at h
        omega
    · apply List.nodup_iff_count_le_one.mpr
      intro j
      by_cases same : j = i.val
      · subst j
        omega
      · have h := unique j same
        rw [wires, List.count_append] at h
        omega
  · have apart (j : Nat) (hl : j ∈ formulaWires l) : j ∉ formulaWires r := by
      intro hr
      have eq := both j hl hr
      rw [eq] at hl hr
      exact shared ⟨hl, hr⟩
    obtain ⟨a, aUsed⟩ := lFull.hasInput
    obtain ⟨b, bUsed⟩ := rFull.hasInput
    let j : Fin n := ⟨a, scopeL a aUsed⟩
    let k : Fin n := ⟨b, scopeR b bUsed⟩
    have kAway : b ∉ formulaWires l := fun member => apart b member bUsed
    apply Or.inl
    refine ⟨keep, ⟨j, by simp [j, keep, aUsed]⟩, ⟨k, by simp [k, keep, kAway]⟩, ?_⟩
    have projection := signedParts_fiberSplit f l r join phase ∅ scopeL scopeR
      emptyEnds lFull rFull (fun j hl hr => (apart j.val hl hr).elim) divided
    have factors := projection.1
    cases join
    · left
      simpa [OutsideFiber, boolJoin] using factors
    · right
      simpa [OutsideFiber, boolJoin] using factors

private def OneRepeatFormula {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∃ formula : WireFormula, FullFormula formula ∧
    (∀ j ∈ formulaWires formula, j < n) ∧
    (∀ x, formulaBool false (inputValues x) formula = f x) ∧
    (formulaWires formula).count i.val ≤ 2 ∧
    (∀ j : Nat, j ≠ i.val → (formulaWires formula).count j ≤ 1)

private lemma OneRepeatFormula.root {n : Nat} {f : (Fin n → Bool) → Bool} {i : Fin n}
    (source : OneRepeatFormula f i) (hn : 2 ≤ n) (essential : AllInputsEssential f)
    (emptyEnds : FiberEndpoints (fun x => !(f x)) ∅)
    (fixedEnds : FiberEndpoints (fun x => !(f x)) {i}) :
    HasDisjointRoot (fun x => !(f x)) ∨ ConstantInputFiber (fun x => !(f x)) i ∨
      HasSharedInputRoot (fun x => !(f x)) i := by
  obtain ⟨formula, full, scope, value, two, once⟩ := source
  have many := essential_formula_length f essential formula value
  exact oneRepeated_formula_root (fun x => !(f x)) i formula full (by omega) scope
    (fun x => by simp [phaseBit, value x]) emptyEnds fixedEnds two once

private lemma count_filterMap_injective (rename : Nat → Option Nat)
    (injective : ∀ i j k, rename i = some k → rename j = some k → i = j)
    (xs : List Nat) (a b : Nat) (image : rename a = some b) :
    (xs.filterMap rename).count b = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases same : x = a
    · subst x
      simp [image, List.count_cons, ih]
    · cases found : rename x with
      | none => simp [found, List.count_cons, same, Ne.symm same, ih]
      | some y =>
        have ne : y ≠ b := fun equal => same (injective x a b (equal ▸ found) image)
        simp [found, List.count_cons, same, Ne.symm same, ne, Ne.symm ne, ih]

private lemma OneRepeatFormula.restrict {n : Nat} {f : (Fin n → Bool) → Bool} {i : Fin n}
    (source : OneRepeatFormula f i) (m : InputMinor f) (j : Fin m.dimension)
    (selects : m.rename i.val = some j.val) : OneRepeatFormula m.table j := by
  obtain ⟨formula, full, scope, value, two, once⟩ := source
  obtain ⟨part, valid, sublist, semantics⟩ := full.restrict_part m.rename m.fixed
  have evaluated (x : Fin m.dimension → Bool) : part.eval (inputValues x) = m.table x := by
    rw [semantics (inputValues x), m.rel x]
    unfold formulaBool
    let original : Fin n → Bool := fun i => restrictedRead m.rename m.fixed (inputValues x) i.val
    rw [formulaValue_agree formula _ (inputValues original) (by
      intro i member
      exact (inputValues_at original ⟨i, scope i member⟩).symm)]
    exact value original
  cases part with
  | inl bit =>
    have l := (evaluated (fun _ => false)).trans m.low
    have h := (evaluated (fun _ => true)).trans m.high
    change bit = true at l
    change bit = false at h
    rw [l] at h
    contradiction
  | inr restricted =>
    refine ⟨restricted, valid, ?_, evaluated, ?_, ?_⟩
    · intro k present
      obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp (sublist.subset present)
      exact m.within w k hw
    · refine (sublist.count_le j.val).trans ?_
      rw [count_filterMap_injective m.rename m.injective _ i.val j.val selects]
      exact two
    · intro k ne
      by_cases present : k ∈ formulaWires restricted
      · obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp (sublist.subset present)
        have wNe : w ≠ i.val := by
          rintro rfl
          exact ne (Option.some.inj (hw.symm.trans selects))
        refine (sublist.count_le k).trans ?_
        rw [count_filterMap_injective m.rename m.injective _ w k hw]
        exact once w wNe
      · simp [List.count_eq_zero_of_not_mem present]

private lemma sharedPrimary_formula {n : Nat} (gs : List Gate) (o : Nat)
    (i : Fin n) (f : (Fin n → Bool) → Bool) (fan : ∀ gate ∈ gs, Fan gate)
    (evaluate : ∀ x, (Circuit.mk gs o).eval (List.ofFn x) = f x)
    (regular : RegularGates n gs) (last : o = n + gs.length - 1) (nonempty : gs ≠ [])
    (minimal : ¬ CanShorten n gs o) (chosen : sharedReferences gs = {i.val})
    (two : (wireReferences gs).count i.val ≤ 2) : OneRepeatFormula f i := by
  have inputs (j : Nat) (used : j ∈ sharedReferences gs) : j < n := by
    have equal : j = i.val := by simpa [chosen] using used
    exact equal ▸ i.isLt
  obtain ⟨formula, full, scope, count, once, eval⟩ :=
    sharedInputs_formula gs o f fan evaluate regular last nonempty minimal inputs
  have exactEval (x : Fin n → Bool) : formulaBool false (inputValues x) formula = f x := by
    simp [formulaBool, eval x]
  refine ⟨formula, full, scope, exactEval, (count i.val).trans two, ?_⟩
  intro j ne
  exact once j (by simpa [chosen] using ne)

private def plugFormula (s : Nat) (body : WireFormula) : WireFormula → WireFormula
  | .nil => .nil
  | .node (.inl i) _ _ => if i = s then body else formulaVar i
  | .node (.inr op) l r => .node (.inr op) (plugFormula s body l) (plugFormula s body r)

private lemma plugFormula_leaves (s : Nat) (body outer : WireFormula) :
    formulaWires (plugFormula s body outer) =
      (formulaWires outer).flatMap (fun i => if i = s then formulaWires body else [i]) := by
  induction outer with
  | nil => rfl
  | node label l r lh rh =>
    cases label with
    | inl i => by_cases eq : i = s <;> simp [plugFormula, formulaWires, formulaVar, eq]
    | inr op => simp [plugFormula, formulaWires, lh, rh]

private lemma FullFormula.plug {outer : WireFormula} (full : FullFormula outer)
    (s : Nat) {body : WireFormula} (bodyFull : FullFormula body) :
    FullFormula (plugFormula s body outer) := by
  induction full with
  | input i =>
    by_cases eq : i = s
    · simpa [plugFormula, formulaVar, eq] using bodyFull
    · simpa [plugFormula, formulaVar, eq] using FullFormula.input i
  | negate _ ih => exact FullFormula.negate ih
  | band _ _ ihL ihR => exact FullFormula.band ihL ihR
  | bor _ _ ihL ihR => exact FullFormula.bor ihL ihR

private lemma plugFormula_eval (s : Nat) (body outer : WireFormula) (bodyFull : FullFormula body)
    (env : Nat → Bool) :
    formulaValue env (plugFormula s body outer) =
      formulaValue (Function.update env s (formulaBool false env body)) outer := by
  induction outer with
  | nil => rfl
  | node label l r lh rh =>
    cases label with
    | inl i =>
      by_cases eq : i = s
      · subst i
        obtain ⟨bit, eval⟩ := bodyFull.hasValue env
        simp [plugFormula, formulaValue, formulaBool, eval]
      · simp [plugFormula, formulaValue, formulaVar, Function.update_of_ne eq, eq]
    | inr op => simp [plugFormula, formulaValue, lh, rh]

private lemma replacedWire_count (xs : List Nat) (s i j : Nat)
    (absent : i ∉ xs) (jNe : j ≠ s) :
    (xs.map (fun x => if x = s then i else x)).count j =
      xs.count (if j = i then s else j) := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    have kNe : k ≠ i := fun eq => absent (by simp [eq])
    have tail : i ∉ rest := fun used => absent (List.mem_cons_of_mem _ used)
    by_cases eq : k = s <;> by_cases select : j = i
    all_goals
      simp [eq, select, kNe, jNe, Ne.symm kNe, Ne.symm jNe, List.count_cons, ih tail]
    · subst k j
      simp [List.count_cons, ih tail]
    · subst k
      simp [List.count_cons, select, Ne.symm select, jNe, Ne.symm jNe, ih tail]
    · simpa [select] using ih tail

private lemma sharedGate_singleton_formula {n : Nat} (s : Nat) (i : Fin n)
    (f : (Fin n → Bool) → Bool) (body outer : WireFormula)
    (isGate : n ≤ s) (bodyFull : FullFormula body) (outerFull : FullFormula outer)
    (single : formulaWires body = [i.val]) (apart : i.val ∉ formulaWires outer)
    (outerScope : ∀ j ∈ formulaWires outer, j < n ∨ j = s)
    (outerOnce : ∀ j, j ≠ s → (formulaWires outer).count j ≤ 1)
    (outerTwice : (formulaWires outer).count s ≤ 2)
    (evaluate : ∀ x, formulaValue
      (Function.update (inputValues x) s (formulaBool false (inputValues x) body)) outer = some (f x)) :
    OneRepeatFormula f i := by
  let result := plugFormula s body outer
  have leaves : formulaWires result =
      (formulaWires outer).map (fun j => if j = s then i.val else j) := by
    rw [show result = plugFormula s body outer by rfl, plugFormula_leaves, single]
    have h (j : Nat) : (if j = s then [i.val] else [j]) = [if j = s then i.val else j] := by
      split <;> rfl
    simp only [h]
    induction (formulaWires outer) with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have scope (j : Nat) (used : j ∈ formulaWires result) : j < n := by
    rw [leaves] at used
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp used
    by_cases same : k = s
    · have jEq : j = i.val := by simpa [same] using eq.symm
      exact jEq ▸ i.isLt
    · have jEq : j = k := by simpa [same] using eq.symm
      exact jEq ▸ (outerScope k hk).resolve_right same
  have eval (x : Fin n → Bool) : formulaBool false (inputValues x) result = f x := by
    unfold result formulaBool
    rw [plugFormula_eval s body outer bodyFull, evaluate]
    rfl
  have iNe : i.val ≠ s := by have hi := i.isLt; omega
  refine ⟨result, outerFull.plug s bodyFull, scope, eval, ?_, ?_⟩
  · rw [leaves, replacedWire_count _ s i.val i.val apart iNe]
    simpa using outerTwice
  · intro j ne
    by_cases h : j = s
    · subst j
      have no : s ∉ formulaWires result := fun used => (Nat.not_lt_of_ge isGate) (scope s used)
      simp [List.count_eq_zero_of_not_mem no]
    · rw [leaves, replacedWire_count _ s i.val j apart h, if_neg ne]
      exact outerOnce j h

def JointSplitExclusion {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  FiberEndpoints f ∅ ∧ FiberEndpoints f {i} ∧ ¬ HasDisjointRoot f ∧
    ¬ ConstantInputFiber f i ∧ ¬ HasSharedInputRoot f i

structure RetainedRepeatMinor {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n) where
  minor : InputMinor f
  repeated : Fin minor.dimension
  selects : minor.rename i.val = some repeated.val
  excludes : JointSplitExclusion (fun x => !(minor.table x)) repeated

def RetainedRepeatExclusion {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  JointSplitExclusion (fun x => !(f x)) i ∨ Nonempty (RetainedRepeatMinor f i)

def InputRepeatExclusionWithMinor {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  (∃ m : InputMinor f, m.rename i.val = none) ∨ RetainedRepeatExclusion f i

def InputRepeatExclusion {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  (∃ m : InputMinor f, m.rename i.val = none) ∨ JointSplitExclusion (fun x => !(f x)) i

private lemma jointSplit_contradiction {n : Nat} {f : (Fin n → Bool) → Bool} {i : Fin n}
    (exclude : JointSplitExclusion f i)
    (root : HasDisjointRoot f ∨ ConstantInputFiber f i ∨ HasSharedInputRoot f i) : False := by
  rcases root with disjoint | constant | shared
  · exact exclude.2.2.1 disjoint
  · exact exclude.2.2.2.1 constant
  · exact exclude.2.2.2.2 shared

private lemma retainedRepeat_contradiction {n : Nat}
    {f : (Fin n → Bool) → Bool} {i : Fin n} (exclude : RetainedRepeatExclusion f i)
    (source : OneRepeatFormula f i) (hn : 2 ≤ n) (essential : AllInputsEssential f) : False := by
  rcases exclude with joint | evidence
  · exact jointSplit_contradiction joint (source.root hn essential joint.1 joint.2.1)
  · obtain ⟨r⟩ := evidence
    have restricted := source.restrict r.minor r.repeated r.selects
    exact jointSplit_contradiction r.excludes
      (restricted.root r.minor.two r.minor.essential r.excludes.1 r.excludes.2.1)

lemma essential_decreasing_repeat_minor_lower {n : Nat} (hn : 2 ≤ n)
    (f : (Fin n → Bool) → Bool) (essential : AllInputsEssential f)
    (low : f (fun _ => false) = true) (high : f (fun _ => true) = false)
    (baseline : InputMinor f) (repeatEvidence : ∀ j, InputRepeatExclusionWithMinor f j)
    (partitions : ∀ inside : Finset (Fin n), 2 ≤ inside.card → inside.card < n → ExcludesSharedGate f inside)
    {size : Nat} (has : PEqualNP.MetaComplexity.HasCircuitSize n f size) : n + 2 ≤ size := by
  classical
  by_contra! small
  let ExistsSize := fun k => PEqualNP.MetaComplexity.HasCircuitSize n f k
  have someSize : ∃ k, ExistsSize k := ⟨size, has⟩
  have smallest := Nat.find_min' someSize has
  obtain ⟨⟨gs, o⟩, allowed, len, evaluate⟩ := Nat.find_spec someSize
  have fan : ∀ gate ∈ gs, Fan gate := by
    intro gate member
    simpa [Fan] using allowed gate member
  change gs.length ≤ Nat.find someSize at len
  have minimal : ¬ CanShorten n gs o := by
    rintro ⟨cs, out, shorter, valid, same⟩
    have family : ExistsSize cs.length := by
      refine ⟨⟨cs, out⟩, ?_, le_rfl, fun x => (same x).trans (evaluate x)⟩
      intro g hg
      simpa [Fan] using valid g hg
    have lower := Nat.find_min' someSize family
    omega
  obtain ⟨regular, last, nonempty, single, twice⟩ :=
    smallDecreasing_referenceBudget gs o f fan evaluate essential low high minimal (by omega)
  by_cases empty : sharedReferences gs = ∅
  · exact baseline.noRoot (repeatedInput_restriction_hasRoot baseline.two gs o f baseline.table fan
      evaluate regular last nonempty minimal (by simp [empty]) baseline.essential baseline.low
      baseline.high baseline.rename baseline.fixed (by simp [empty]) baseline.injective baseline.within baseline.rel)
  have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  obtain ⟨s, chosen⟩ := Finset.card_eq_one.mp (show (sharedReferences gs).card = 1 by omega)
  by_cases isInput : s < n
  · let j : Fin n := ⟨s, isInput⟩
    have chosenJ : sharedReferences gs = {j.val} := chosen
    rcases repeatEvidence j with ⟨m, dropsIndex⟩ | joint
    · have inputs (i : Nat) (used : i ∈ sharedReferences gs) : i < n := by
        have eq : i = s := by simpa [chosen] using used
        omega
      have dropped (i : Nat) (used : i ∈ sharedReferences gs) : m.rename i = none := by
        have eq : i = s := by simpa [chosen] using used
        exact eq.symm ▸ dropsIndex
      exact m.noRoot (repeatedInput_restriction_hasRoot m.two gs o f m.table fan evaluate regular last
        nonempty minimal inputs m.essential m.low m.high m.rename m.fixed dropped m.injective m.within m.rel)
    · exact retainedRepeat_contradiction joint
        (sharedPrimary_formula gs o j f fan evaluate regular last nonempty minimal chosenJ
          (twice s)) hn essential
  have isGate : n ≤ s := by omega
  obtain ⟨body, outer, bodyFull, outerFull, unique, bodyScope, outerScope, apart, outerOnce, outerCount, value⟩ :=
    minimalCircuit_sharedGate_factor gs o s f fan evaluate regular last nonempty minimal chosen isGate
  let inside : Finset (Fin n) := Finset.univ.filter (fun i => i.val ∈ formulaWires body)
  have membership (i : Fin n) : i ∈ inside ↔ i.val ∈ formulaWires body := by simp [inside]
  obtain ⟨i, inBody⟩ := bodyFull.hasInput
  have insidePositive : 0 < inside.card := by
    let j : Fin n := ⟨i, bodyScope i inBody⟩
    exact Finset.card_pos.mpr ⟨j, (membership j).mpr inBody⟩
  by_cases one : inside.card = 1
  · obtain ⟨j, eq⟩ := Finset.card_eq_one.mp one
    have inSingleton (i : Nat) (used : i ∈ formulaWires body) : i = j.val := by
      let k : Fin n := ⟨i, bodyScope i used⟩
      have member := (membership k).mpr used
      rw [eq] at member
      exact congrArg Fin.val (Finset.mem_singleton.mp member)
    rcases repeatEvidence j with ⟨m, dropsIndex⟩ | joint
    · have dropsBody (i : Nat) (used : i ∈ formulaWires body) : m.rename i = none :=
        (inSingleton i used).symm ▸ dropsIndex
      exact m.noRoot (sharedGate_restriction_hasRoot m.two s f m.table body outer outerFull bodyScope
        outerScope outerOnce value m.essential m.low m.high m.rename m.fixed
        (m.dropsOutside s isGate) dropsBody m.injective m.within m.rel)
    · have inBody : j.val ∈ formulaWires body := (membership j).mp (by simp [eq])
      have single := wires_singleton _ j.val inBody
        (List.nodup_iff_count_le_one.mp unique j.val) inSingleton
      exact retainedRepeat_contradiction joint
        (sharedGate_singleton_formula s j f body outer isGate bodyFull outerFull single
          (apart j.val inBody) outerScope outerOnce (outerCount.trans (twice s)) value) hn essential
  by_cases every : inside = Finset.univ
  · let m := baseline
    apply m.noRoot
    apply sharedGate_body_restriction_hasRoot m.two s f m.table body outer bodyFull unique
      bodyScope outerScope value m.essential m.low m.high m.rename m.fixed _ m.injective m.within m.rel
    intro i used ne
    let j : Fin n := ⟨i, (outerScope i used).resolve_right ne⟩
    exact (apart i ((membership j).mp (by simp [every])) used).elim
  have proper : inside.card < n := by
    have subset : inside ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, every⟩
    simpa using Finset.card_lt_card subset
  rcases partitions inside (by omega) proper with three | ⟨m, fixedSide⟩
  · obtain ⟨selector, group⟩ :=
      sharedGate_cofactors s f body outer bodyScope outerScope apart value inside membership
    exact threeCofactors_excludesSelector f inside three selector group
  rcases fixedSide with fixedInside | fixedOutside
  · apply m.noRoot
    apply sharedGate_restriction_hasRoot m.two s f m.table body outer outerFull bodyScope
      outerScope outerOnce value m.essential m.low m.high m.rename m.fixed
      (m.dropsOutside s isGate) _ m.injective m.within m.rel
    intro i used
    let j : Fin n := ⟨i, bodyScope i used⟩
    exact fixedInside j ((membership j).mpr used)
  · apply m.noRoot
    apply sharedGate_body_restriction_hasRoot m.two s f m.table body outer bodyFull unique
      bodyScope outerScope value m.essential m.low m.high m.rename m.fixed _ m.injective m.within m.rel
    intro i used ne
    let j : Fin n := ⟨i, (outerScope i used).resolve_right ne⟩
    exact fixedOutside j (fun member => apart i ((membership j).mp member) used)

lemma essential_decreasing_repeat_split_lower {n : Nat} (hn : 2 ≤ n)
    (f : (Fin n → Bool) → Bool) (essential : AllInputsEssential f)
    (low : f (fun _ => false) = true) (high : f (fun _ => true) = false)
    (baseline : InputMinor f) (repeatEvidence : ∀ j, InputRepeatExclusion f j)
    (partitions : ∀ inside : Finset (Fin n), 2 ≤ inside.card → inside.card < n → ExcludesSharedGate f inside)
    {size : Nat} (has : PEqualNP.MetaComplexity.HasCircuitSize n f size) : n + 2 ≤ size := by
  apply essential_decreasing_repeat_minor_lower hn f essential low high baseline _ partitions has
  intro i
  rcases repeatEvidence i with removed | joint
  · exact Or.inl removed
  · exact Or.inr (Or.inl joint)

lemma essential_decreasing_one_reuse_lower {n : Nat} (hn : 2 ≤ n)
    (f : (Fin n → Bool) → Bool) (essential : AllInputsEssential f)
    (low : f (fun _ => false) = true) (high : f (fun _ => true) = false)
    (minor : Fin n → InputMinor f) (dropsIndex : ∀ j, (minor j).rename j.val = none)
    (partitions : ∀ inside : Finset (Fin n), 2 ≤ inside.card → inside.card < n → ExcludesSharedGate f inside)
    {size : Nat} (has : PEqualNP.MetaComplexity.HasCircuitSize n f size) : n + 2 ≤ size :=
  essential_decreasing_repeat_split_lower hn f essential low high (minor ⟨0, by omega⟩)
    (fun j => Or.inl ⟨minor j, dropsIndex j⟩) partitions has

namespace FixedZero

open PEqualNP.MetaComplexity

def actualTarget (x : Fin 6 → Bool) : Bool := Nat.testBit 18446709855403114496 (tableIndex x)

def target (x : Fin 6 → Bool) : Bool := !(actualTarget x)

namespace Minor0

def restrictedTarget (x : Fin 3 → Bool) : Bool := Nat.testBit 23 (tableIndex x)

def renameInput (i : Nat) : Option Nat := if i = 1 then some 0 else if i = 4 then some 1 else if i = 5 then some 2 else none

def fixedInput (i : Nat) : Bool := Nat.testBit 12 i

lemma renameInput_injective (i j k : Nat) (a : renameInput i = some k)
    (b : renameInput j = some k) : i = j := by
  unfold renameInput at a b
  split_ifs at a b <;> simp_all <;> omega

lemma renameInput_bound (i k : Nat) (a : renameInput i = some k) : k < 3 := by
  unfold renameInput at a
  split_ifs at a <;> simp_all <;> omega

private lemma restrictedEssential : AllInputsEssential restrictedTarget := by
  intro i
  fin_cases i
  · exact ⟨![false, true, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, false, true], by decide, by decide⟩

lemma restrictionTruth (x : Fin 3 → Bool) :
    restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by
  have checked : ∀ x : Fin 3 → Bool, restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by decide +kernel
  exact checked x

set_option maxHeartbeats 0 in
private lemma noRoot : ¬ HasDisjointRoot (fun x => !(restrictedTarget x)) := by
  unfold HasDisjointRoot
  decide +kernel

private def data : InputMinor target :=
  ⟨3, by decide, restrictedTarget, restrictedEssential,
    by decide, by decide, noRoot, renameInput, fixedInput,
    (fun i hi => by unfold renameInput; split_ifs <;> first | rfl | omega),
    renameInput_injective, renameInput_bound, restrictionTruth⟩
end Minor0

namespace Minor1

def restrictedTarget (x : Fin 3 → Bool) : Bool := Nat.testBit 23 (tableIndex x)

def renameInput (i : Nat) : Option Nat := if i = 0 then some 0 else if i = 4 then some 1 else if i = 5 then some 2 else none

def fixedInput (i : Nat) : Bool := Nat.testBit 12 i

lemma renameInput_injective (i j k : Nat) (a : renameInput i = some k)
    (b : renameInput j = some k) : i = j := by
  unfold renameInput at a b
  split_ifs at a b <;> simp_all <;> omega

lemma renameInput_bound (i k : Nat) (a : renameInput i = some k) : k < 3 := by
  unfold renameInput at a
  split_ifs at a <;> simp_all <;> omega

private lemma restrictedEssential : AllInputsEssential restrictedTarget := by
  intro i
  fin_cases i
  · exact ⟨![false, true, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, false, true], by decide, by decide⟩

lemma restrictionTruth (x : Fin 3 → Bool) :
    restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by
  have checked : ∀ x : Fin 3 → Bool, restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by decide +kernel
  exact checked x

set_option maxHeartbeats 0 in
private lemma noRoot : ¬ HasDisjointRoot (fun x => !(restrictedTarget x)) := by
  unfold HasDisjointRoot
  decide +kernel

private def data : InputMinor target :=
  ⟨3, by decide, restrictedTarget, restrictedEssential,
    by decide, by decide, noRoot, renameInput, fixedInput,
    (fun i hi => by unfold renameInput; split_ifs <;> first | rfl | omega),
    renameInput_injective, renameInput_bound, restrictionTruth⟩
end Minor1

namespace Minor2

def restrictedTarget (x : Fin 4 → Bool) : Bool := Nat.testBit 1343 (tableIndex x)

def renameInput (i : Nat) : Option Nat := if i = 2 then some 0 else if i = 3 then some 1 else if i = 4 then some 2 else if i = 5 then some 3 else none

def fixedInput (i : Nat) : Bool := Nat.testBit 1 i

lemma renameInput_injective (i j k : Nat) (a : renameInput i = some k)
    (b : renameInput j = some k) : i = j := by
  unfold renameInput at a b
  split_ifs at a b <;> simp_all <;> omega

lemma renameInput_bound (i k : Nat) (a : renameInput i = some k) : k < 4 := by
  unfold renameInput at a
  split_ifs at a <;> simp_all <;> omega

private lemma restrictedEssential : AllInputsEssential restrictedTarget := by
  intro i
  fin_cases i
  · exact ⟨![false, false, false, true], ![true, false, false, true], by decide, by decide⟩
  · exact ⟨![false, false, true, false], ![false, true, true, false], by decide, by decide⟩
  · exact ⟨![false, true, false, false], ![false, true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false, false], ![true, false, false, true], by decide, by decide⟩

lemma restrictionTruth (x : Fin 4 → Bool) :
    restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by
  have checked : ∀ x : Fin 4 → Bool, restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by decide +kernel
  exact checked x

set_option maxHeartbeats 0 in
private lemma noRoot : ¬ HasDisjointRoot (fun x => !(restrictedTarget x)) := by
  unfold HasDisjointRoot
  decide +kernel

private def data : InputMinor target :=
  ⟨4, by decide, restrictedTarget, restrictedEssential,
    by decide, by decide, noRoot, renameInput, fixedInput,
    (fun i hi => by unfold renameInput; split_ifs <;> first | rfl | omega),
    renameInput_injective, renameInput_bound, restrictionTruth⟩
end Minor2

private def jointRows : Array (Nat × Nat) := #[
  (0, 0), (24, 25), (24, 26), (24, 25), (33, 37), (24, 25), (24, 26), (24, 25),
  (17, 25), (16, 25), (16, 25), (16, 25), (17, 25), (16, 25), (16, 25), (16, 25),
  (9, 25), (8, 25), (8, 25), (9, 25), (13, 25), (12, 25), (12, 25), (13, 25),
  (1, 25), (0, 26), (0, 25), (1, 37), (5, 25), (4, 26), (4, 25), (5, 37),
  (5, 37), (4, 25), (4, 26), (5, 25), (1, 37), (0, 25), (0, 26), (1, 25),
  (13, 25), (12, 25), (12, 25), (13, 25), (9, 25), (8, 25), (8, 25), (9, 25),
  (16, 25), (16, 25), (16, 25), (17, 25), (16, 25), (16, 25), (16, 25), (17, 25),
  (24, 25), (24, 26), (24, 25), (33, 37), (24, 25), (24, 26), (24, 25), (0, 0)]

set_option maxHeartbeats 0 in
private lemma jointNoRoot : ¬ HasDisjointRoot (fun x => !(target x)) := by
  apply splitConflicts_noDisjointRoot (rows := jointRows)
  unfold SplitConflicts
  decide +kernel

private lemma jointEndpoints : FiberEndpoints (fun x => !(target x)) ∅ := by
  unfold FiberEndpoints
  decide +kernel

private def projectedRows4 : Array (Nat × Nat) := #[(0, 0), (24, 25), (24, 26), (24, 25), (0, 37), (24, 25), (24, 26), (24, 25), (17, 25), (16, 26), (16, 25), (16, 37), (17, 25), (16, 26), (16, 25), (16, 37), (0, 0), (24, 25), (24, 26), (24, 25), (0, 37), (24, 25), (24, 26), (24, 25), (17, 25), (16, 26), (16, 25), (16, 37), (17, 25), (16, 26), (16, 25), (16, 37), (16, 37), (16, 25), (16, 26), (17, 25), (16, 37), (16, 25), (16, 26), (17, 25), (24, 25), (24, 26), (24, 25), (0, 37), (24, 25), (24, 26), (24, 25), (0, 0), (16, 37), (16, 25), (16, 26), (17, 25), (16, 37), (16, 25), (16, 26), (17, 25), (24, 25), (24, 26), (24, 25), (0, 37), (24, 25), (24, 26), (24, 25), (0, 0)]

private lemma projectionActive4False :
    ∀ x, (!(target (fillOutside {(4 : Fin 6)} (!false) x))) = !false := by
  decide +kernel

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 0 in
private lemma projectedCheck4 (keep : Finset (Fin 6))
    (left : (keep.erase (4 : Fin 6)).Nonempty)
    (right : (Finset.univ \ insert (4 : Fin 6) keep).Nonempty) (join : Bool) :
    (let x := splitAssignment projectedRows4 keep join
     (!(target x)) ≠ boolJoin join
       (!(target (OutsideFiber {(4 : Fin 6)} keep (!join) x)))
       (!(target (OutsideFiber {(4 : Fin 6)} (Finset.univ \ keep) (!join) x)))) ∨
    (join = false ∧
      (∀ i : Fin 6, i ∉ {(4 : Fin 6)} ∪ (Finset.univ \ keep) →
        Minor1.renameInput i.val = none ∧ Minor1.fixedInput i.val = !join)) ∨
    (join = false ∧
      (∀ i : Fin 6, i ∉ {(4 : Fin 6)} ∪ keep →
        Minor1.renameInput i.val = none ∧ Minor1.fixedInput i.val = !join)) := by
  revert keep join
  decide +kernel

set_option maxHeartbeats 0 in
private lemma excludes4 : JointSplitExclusion (fun x => !(target x)) (4 : Fin 6) := by
  refine ⟨jointEndpoints, ?_, jointNoRoot, ?_, ?_⟩
  · unfold FiberEndpoints
    decide +kernel
  · unfold ConstantInputFiber
    decide +kernel
  · rintro ⟨keep, left, right, join, equation, readOnce⟩
    have screened := projectedCheck4 keep left right join
    rcases screened with conflict | blocked | blocked
    · exact conflict (equation (splitAssignment projectedRows4 keep join))
    · have active : ∀ x, (!(target (fillOutside {(4 : Fin 6)} (!join) x))) = !join := by
        rw [blocked.1]
        exact projectionActive4False
      exact inputMinor_excludesProjection {(4 : Fin 6)} (Finset.univ \ keep) join Minor1.data blocked.2
        ((readOnce active).2)
    · have active : ∀ x, (!(target (fillOutside {(4 : Fin 6)} (!join) x))) = !join := by
        rw [blocked.1]
        exact projectionActive4False
      exact inputMinor_excludesProjection {(4 : Fin 6)} keep join Minor1.data blocked.2
        ((readOnce active).1)

private def projectedRows5 : Array (Nat × Nat) := #[(0, 0), (24, 25), (24, 26), (36, 25), (33, 37), (24, 25), (24, 26), (32, 25), (0, 25), (24, 25), (24, 25), (36, 25), (33, 25), (24, 25), (24, 25), (32, 25), (32, 25), (24, 25), (24, 25), (33, 25), (36, 25), (24, 25), (24, 25), (0, 25), (32, 25), (24, 26), (24, 25), (33, 37), (36, 25), (24, 26), (24, 25), (0, 0), (0, 0), (24, 25), (24, 26), (36, 25), (33, 37), (24, 25), (24, 26), (32, 25), (0, 25), (24, 25), (24, 25), (36, 25), (33, 25), (24, 25), (24, 25), (32, 25), (32, 25), (24, 25), (24, 25), (33, 25), (36, 25), (24, 25), (24, 25), (0, 25), (32, 25), (24, 26), (24, 25), (33, 37), (36, 25), (24, 26), (24, 25), (0, 0)]

private lemma projectionActive5False :
    ∀ x, (!(target (fillOutside {(5 : Fin 6)} (!false) x))) = !false := by
  decide +kernel

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 0 in
private lemma projectedCheck5 (keep : Finset (Fin 6))
    (left : (keep.erase (5 : Fin 6)).Nonempty)
    (right : (Finset.univ \ insert (5 : Fin 6) keep).Nonempty) (join : Bool) :
    (let x := splitAssignment projectedRows5 keep join
     (!(target x)) ≠ boolJoin join
       (!(target (OutsideFiber {(5 : Fin 6)} keep (!join) x)))
       (!(target (OutsideFiber {(5 : Fin 6)} (Finset.univ \ keep) (!join) x)))) ∨
    (join = false ∧
      (∀ i : Fin 6, i ∉ {(5 : Fin 6)} ∪ (Finset.univ \ keep) →
        Minor1.renameInput i.val = none ∧ Minor1.fixedInput i.val = !join)) ∨
    (join = false ∧
      (∀ i : Fin 6, i ∉ {(5 : Fin 6)} ∪ keep →
        Minor1.renameInput i.val = none ∧ Minor1.fixedInput i.val = !join)) := by
  revert keep join
  decide +kernel

set_option maxHeartbeats 0 in
private lemma excludes5 : JointSplitExclusion (fun x => !(target x)) (5 : Fin 6) := by
  refine ⟨jointEndpoints, ?_, jointNoRoot, ?_, ?_⟩
  · unfold FiberEndpoints
    decide +kernel
  · unfold ConstantInputFiber
    decide +kernel
  · rintro ⟨keep, left, right, join, equation, readOnce⟩
    have screened := projectedCheck5 keep left right join
    rcases screened with conflict | blocked | blocked
    · exact conflict (equation (splitAssignment projectedRows5 keep join))
    · have active : ∀ x, (!(target (fillOutside {(5 : Fin 6)} (!join) x))) = !join := by
        rw [blocked.1]
        exact projectionActive5False
      exact inputMinor_excludesProjection {(5 : Fin 6)} (Finset.univ \ keep) join Minor1.data blocked.2
        ((readOnce active).2)
    · have active : ∀ x, (!(target (fillOutside {(5 : Fin 6)} (!join) x))) = !join := by
        rw [blocked.1]
        exact projectionActive5False
      exact inputMinor_excludesProjection {(5 : Fin 6)} keep join Minor1.data blocked.2
        ((readOnce active).1)

private lemma repeatEvidence (j : Fin 6) : InputRepeatExclusion target j := by
  fin_cases j
  · exact Or.inl ⟨Minor0.data, by decide⟩
  · exact Or.inl ⟨Minor1.data, by decide⟩
  · exact Or.inl ⟨Minor1.data, by decide⟩
  · exact Or.inl ⟨Minor1.data, by decide⟩
  · exact Or.inr excludes4
  · exact Or.inr excludes5

private structure CofactorRow where
  a : Nat
  b : Nat
  c : Nat
  ab : Nat
  bc : Nat
  ac : Nat

private def cofactorRows : Array CofactorRow := #[
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 4, 24, 24, 34⟩,
  ⟨0, 2, 4, 24, 24, 33⟩,
  ⟨0, 1, 5, 24, 32, 24⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 8, 36, 18, 18⟩,
  ⟨0, 2, 8, 36, 17, 17⟩,
  ⟨0, 1, 9, 36, 16, 16⟩,
  ⟨0, 4, 8, 33, 17, 17⟩,
  ⟨0, 4, 5, 34, 32, 32⟩,
  ⟨0, 4, 6, 33, 32, 32⟩,
  ⟨0, 5, 9, 32, 16, 16⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 16, 36, 10, 10⟩,
  ⟨0, 2, 16, 36, 9, 9⟩,
  ⟨0, 1, 16, 36, 32, 32⟩,
  ⟨0, 4, 16, 33, 9, 9⟩,
  ⟨0, 4, 5, 34, 32, 32⟩,
  ⟨0, 4, 6, 33, 32, 32⟩,
  ⟨0, 5, 17, 32, 8, 8⟩,
  ⟨0, 16, 24, 32, 1, 1⟩,
  ⟨0, 1, 16, 36, 32, 32⟩,
  ⟨0, 2, 16, 36, 32, 32⟩,
  ⟨0, 1, 16, 36, 32, 32⟩,
  ⟨0, 4, 16, 33, 32, 32⟩,
  ⟨0, 4, 5, 34, 32, 32⟩,
  ⟨0, 4, 6, 33, 32, 32⟩,
  ⟨0, 5, 25, 32, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 32, 24, 6, 6⟩,
  ⟨0, 2, 32, 24, 5, 5⟩,
  ⟨0, 1, 32, 24, 16, 16⟩,
  ⟨0, 32, 36, 16, 1, 1⟩,
  ⟨0, 1, 32, 24, 16, 16⟩,
  ⟨0, 2, 32, 24, 16, 16⟩,
  ⟨0, 1, 32, 24, 16, 16⟩,
  ⟨0, 8, 32, 17, 5, 5⟩,
  ⟨0, 8, 9, 18, 16, 16⟩,
  ⟨0, 8, 10, 17, 16, 16⟩,
  ⟨0, 9, 33, 16, 4, 4⟩,
  ⟨0, 8, 32, 17, 16, 16⟩,
  ⟨0, 8, 9, 18, 16, 16⟩,
  ⟨0, 8, 10, 17, 16, 16⟩,
  ⟨0, 9, 37, 16, 0, 0⟩,
  ⟨0, 16, 32, 9, 5, 5⟩,
  ⟨0, 16, 17, 10, 8, 8⟩,
  ⟨0, 16, 18, 9, 8, 8⟩,
  ⟨0, 17, 33, 8, 4, 4⟩,
  ⟨0, 16, 36, 9, 1, 1⟩,
  ⟨0, 16, 17, 10, 8, 8⟩,
  ⟨0, 16, 18, 9, 8, 8⟩,
  ⟨0, 17, 37, 8, 0, 0⟩,
  ⟨0, 24, 32, 1, 1, 5⟩,
  ⟨0, 24, 25, 2, 0, 0⟩,
  ⟨0, 24, 26, 1, 0, 0⟩,
  ⟨0, 25, 33, 0, 0, 4⟩,
  ⟨0, 24, 48, 1, 0, 0⟩,
  ⟨0, 24, 25, 2, 0, 0⟩,
  ⟨0, 24, 26, 1, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩]

private def cofactorRow (inside : Finset (Fin 6)) : CofactorRow :=
  cofactorRows[tableIndex (fun i => decide (i ∈ inside))]?.getD ⟨0, 0, 0, 0, 0, 0⟩

private def bits (mask : Nat) (i : Fin 6) : Bool := mask.testBit i.val

set_option maxHeartbeats 0 in
private lemma cofactorChecked : ∀ inside : Finset (Fin 6), 2 ≤ inside.card → inside.card < 6 →
    (let w := cofactorRow inside
    target (mergeInputs inside (bits w.a) (bits w.ab)) ≠ target (mergeInputs inside (bits w.b) (bits w.ab)) ∧
    target (mergeInputs inside (bits w.b) (bits w.bc)) ≠ target (mergeInputs inside (bits w.c) (bits w.bc)) ∧
    target (mergeInputs inside (bits w.a) (bits w.ac)) ≠ target (mergeInputs inside (bits w.c) (bits w.ac))) ∨
  (∀ i : Fin 6, i ∈ inside → Minor2.renameInput i.val = none) := by
  decide +kernel

private lemma cofactorCertificate (inside : Finset (Fin 6)) (two : 2 ≤ inside.card)
    (proper : inside.card < 6) : ExcludesSharedGate target inside := by
  let w := cofactorRow inside
  rcases (cofactorChecked inside two proper) with hits | side
  · exact Or.inl ⟨bits w.a, bits w.b, bits w.c, bits w.ab, bits w.bc, bits w.ac, hits⟩
  · exact Or.inr ⟨Minor2.data, Or.inl side⟩

private lemma essential : AllInputsEssential target := by
  intro i
  fin_cases i
  · exact ⟨![false, false, false, true, true, false], ![true, false, false, true, true, false], by decide, by decide⟩
  · exact ⟨![false, false, false, true, true, false], ![false, true, false, true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false, false, false, true], ![true, false, true, false, false, true], by decide, by decide⟩
  · exact ⟨![true, false, false, false, true, false], ![true, false, false, true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false, true, false, false], ![true, false, false, true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, true, false, false, false], ![true, false, true, false, false, true], by decide, by decide⟩

lemma minimum (size : Nat) (has : HasCircuitSize 6 actualTarget size) : 7 ≤ size := by
  have has : HasCircuitSize 6 target (size + 1) := hasCircuitSize_complement actualTarget has
  have bound : 8 ≤ size + 1 := essential_decreasing_repeat_split_lower (by decide) target essential (by decide) (by decide) Minor0.data repeatEvidence cofactorCertificate has
  omega

end FixedZero

namespace FixedOne

open PEqualNP.MetaComplexity

def actualTarget (x : Fin 6 → Bool) : Bool := Nat.testBit 18446725248565903360 (tableIndex x)

def target (x : Fin 6 → Bool) : Bool := !(actualTarget x)

namespace Minor0

def restrictedTarget (x : Fin 3 → Bool) : Bool := Nat.testBit 23 (tableIndex x)

def renameInput (i : Nat) : Option Nat := if i = 1 then some 0 else if i = 4 then some 1 else if i = 5 then some 2 else none

def fixedInput (i : Nat) : Bool := Nat.testBit 8 i

lemma renameInput_injective (i j k : Nat) (a : renameInput i = some k)
    (b : renameInput j = some k) : i = j := by
  unfold renameInput at a b
  split_ifs at a b <;> simp_all <;> omega

lemma renameInput_bound (i k : Nat) (a : renameInput i = some k) : k < 3 := by
  unfold renameInput at a
  split_ifs at a <;> simp_all <;> omega

private lemma restrictedEssential : AllInputsEssential restrictedTarget := by
  intro i
  fin_cases i
  · exact ⟨![false, true, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, false, true], by decide, by decide⟩

lemma restrictionTruth (x : Fin 3 → Bool) :
    restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by
  have checked : ∀ x : Fin 3 → Bool, restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by decide +kernel
  exact checked x

set_option maxHeartbeats 0 in
private lemma noRoot : ¬ HasDisjointRoot (fun x => !(restrictedTarget x)) := by
  unfold HasDisjointRoot
  decide +kernel

private def data : InputMinor target :=
  ⟨3, by decide, restrictedTarget, restrictedEssential,
    by decide, by decide, noRoot, renameInput, fixedInput,
    (fun i hi => by unfold renameInput; split_ifs <;> first | rfl | omega),
    renameInput_injective, renameInput_bound, restrictionTruth⟩
end Minor0

namespace Minor1

def restrictedTarget (x : Fin 3 → Bool) : Bool := Nat.testBit 23 (tableIndex x)

def renameInput (i : Nat) : Option Nat := if i = 0 then some 0 else if i = 4 then some 1 else if i = 5 then some 2 else none

def fixedInput (i : Nat) : Bool := Nat.testBit 8 i

lemma renameInput_injective (i j k : Nat) (a : renameInput i = some k)
    (b : renameInput j = some k) : i = j := by
  unfold renameInput at a b
  split_ifs at a b <;> simp_all <;> omega

lemma renameInput_bound (i k : Nat) (a : renameInput i = some k) : k < 3 := by
  unfold renameInput at a
  split_ifs at a <;> simp_all <;> omega

private lemma restrictedEssential : AllInputsEssential restrictedTarget := by
  intro i
  fin_cases i
  · exact ⟨![false, true, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, false, true], by decide, by decide⟩

lemma restrictionTruth (x : Fin 3 → Bool) :
    restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by
  have checked : ∀ x : Fin 3 → Bool, restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by decide +kernel
  exact checked x

set_option maxHeartbeats 0 in
private lemma noRoot : ¬ HasDisjointRoot (fun x => !(restrictedTarget x)) := by
  unfold HasDisjointRoot
  decide +kernel

private def data : InputMinor target :=
  ⟨3, by decide, restrictedTarget, restrictedEssential,
    by decide, by decide, noRoot, renameInput, fixedInput,
    (fun i hi => by unfold renameInput; split_ifs <;> first | rfl | omega),
    renameInput_injective, renameInput_bound, restrictionTruth⟩
end Minor1

namespace Minor2

def restrictedTarget (x : Fin 3 → Bool) : Bool := Nat.testBit 23 (tableIndex x)

def renameInput (i : Nat) : Option Nat := if i = 3 then some 0 else if i = 4 then some 1 else if i = 5 then some 2 else none

def fixedInput (i : Nat) : Bool := Nat.testBit 1 i

lemma renameInput_injective (i j k : Nat) (a : renameInput i = some k)
    (b : renameInput j = some k) : i = j := by
  unfold renameInput at a b
  split_ifs at a b <;> simp_all <;> omega

lemma renameInput_bound (i k : Nat) (a : renameInput i = some k) : k < 3 := by
  unfold renameInput at a
  split_ifs at a <;> simp_all <;> omega

private lemma restrictedEssential : AllInputsEssential restrictedTarget := by
  intro i
  fin_cases i
  · exact ⟨![false, true, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false], ![true, false, true], by decide, by decide⟩

lemma restrictionTruth (x : Fin 3 → Bool) :
    restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by
  have checked : ∀ x : Fin 3 → Bool, restrictedTarget x = target (fun i : Fin 6 =>
      restrictedRead renameInput fixedInput (inputValues x) i.val) := by decide +kernel
  exact checked x

set_option maxHeartbeats 0 in
private lemma noRoot : ¬ HasDisjointRoot (fun x => !(restrictedTarget x)) := by
  unfold HasDisjointRoot
  decide +kernel

private def data : InputMinor target :=
  ⟨3, by decide, restrictedTarget, restrictedEssential,
    by decide, by decide, noRoot, renameInput, fixedInput,
    (fun i hi => by unfold renameInput; split_ifs <;> first | rfl | omega),
    renameInput_injective, renameInput_bound, restrictionTruth⟩
end Minor2

private def jointRows : Array (Nat × Nat) := #[
  (0, 0), (24, 25), (24, 26), (24, 25), (33, 37), (24, 25), (24, 26), (24, 25),
  (17, 25), (16, 25), (16, 25), (16, 25), (17, 25), (16, 25), (16, 25), (16, 25),
  (9, 25), (8, 25), (8, 25), (9, 25), (9, 25), (8, 25), (8, 25), (9, 25),
  (1, 25), (0, 26), (0, 25), (1, 37), (5, 25), (4, 26), (4, 25), (5, 37),
  (5, 37), (4, 25), (4, 26), (5, 25), (1, 37), (0, 25), (0, 26), (1, 25),
  (9, 25), (8, 25), (8, 25), (9, 25), (9, 25), (8, 25), (8, 25), (9, 25),
  (16, 25), (16, 25), (16, 25), (17, 25), (16, 25), (16, 25), (16, 25), (17, 25),
  (24, 25), (24, 26), (24, 25), (33, 37), (24, 25), (24, 26), (24, 25), (0, 0)]

set_option maxHeartbeats 0 in
private lemma jointNoRoot : ¬ HasDisjointRoot (fun x => !(target x)) := by
  apply splitConflicts_noDisjointRoot (rows := jointRows)
  unfold SplitConflicts
  decide +kernel

private lemma jointEndpoints : FiberEndpoints (fun x => !(target x)) ∅ := by
  unfold FiberEndpoints
  decide +kernel

private def jointRows4 : Array (Nat × Nat) := #[
  (0, 0), (24, 25), (24, 26), (24, 25), (33, 37), (24, 25), (24, 26), (24, 25),
  (17, 25), (16, 26), (16, 25), (16, 37), (17, 25), (16, 26), (16, 25), (16, 37),
  (0, 0), (24, 25), (24, 26), (24, 25), (33, 37), (24, 25), (24, 26), (24, 25),
  (17, 25), (16, 26), (16, 25), (16, 37), (17, 25), (16, 26), (16, 25), (16, 37),
  (16, 37), (16, 25), (16, 26), (17, 25), (16, 37), (16, 25), (16, 26), (17, 25),
  (24, 25), (24, 26), (24, 25), (33, 37), (24, 25), (24, 26), (24, 25), (0, 0),
  (16, 37), (16, 25), (16, 26), (17, 25), (16, 37), (16, 25), (16, 26), (17, 25),
  (24, 25), (24, 26), (24, 25), (33, 37), (24, 25), (24, 26), (24, 25), (0, 0)]

set_option maxHeartbeats 0 in
private lemma conflicts4 : ∀ keep : Finset (Fin 6),
    (keep.erase (4 : Fin 6)).Nonempty →
    (Finset.univ \ insert (4 : Fin 6) keep).Nonempty →
    SplitConflicts (fun x => !(target x)) {4} keep jointRows4 := by
  unfold SplitConflicts
  decide +kernel

set_option maxHeartbeats 0 in
private lemma excludes4 : JointSplitExclusion (fun x => !(target x)) (4 : Fin 6) := by
  refine ⟨jointEndpoints, ?_, jointNoRoot, ?_, ?_⟩
  · unfold FiberEndpoints
    decide +kernel
  · unfold ConstantInputFiber
    decide +kernel
  · rintro ⟨keep, left, right, join, equation, _⟩
    exact splitConflicts_noFiberSplit (conflicts4 keep left right) ⟨join, equation⟩

private def jointRows5 : Array (Nat × Nat) := #[
  (0, 0), (24, 25), (24, 26), (36, 25), (33, 37), (24, 25), (24, 26), (32, 25),
  (33, 25), (24, 25), (24, 25), (32, 25), (33, 25), (24, 25), (24, 25), (32, 25),
  (32, 25), (24, 25), (24, 25), (33, 25), (32, 25), (24, 25), (24, 25), (33, 25),
  (32, 25), (24, 26), (24, 25), (33, 37), (36, 25), (24, 26), (24, 25), (0, 0),
  (0, 0), (24, 25), (24, 26), (36, 25), (33, 37), (24, 25), (24, 26), (32, 25),
  (33, 25), (24, 25), (24, 25), (32, 25), (33, 25), (24, 25), (24, 25), (32, 25),
  (32, 25), (24, 25), (24, 25), (33, 25), (32, 25), (24, 25), (24, 25), (33, 25),
  (32, 25), (24, 26), (24, 25), (33, 37), (36, 25), (24, 26), (24, 25), (0, 0)]

set_option maxHeartbeats 0 in
private lemma conflicts5 : ∀ keep : Finset (Fin 6),
    (keep.erase (5 : Fin 6)).Nonempty →
    (Finset.univ \ insert (5 : Fin 6) keep).Nonempty →
    SplitConflicts (fun x => !(target x)) {5} keep jointRows5 := by
  unfold SplitConflicts
  decide +kernel

set_option maxHeartbeats 0 in
private lemma excludes5 : JointSplitExclusion (fun x => !(target x)) (5 : Fin 6) := by
  refine ⟨jointEndpoints, ?_, jointNoRoot, ?_, ?_⟩
  · unfold FiberEndpoints
    decide +kernel
  · unfold ConstantInputFiber
    decide +kernel
  · rintro ⟨keep, left, right, join, equation, _⟩
    exact splitConflicts_noFiberSplit (conflicts5 keep left right) ⟨join, equation⟩

private lemma repeatEvidence (j : Fin 6) : InputRepeatExclusion target j := by
  fin_cases j
  · exact Or.inl ⟨Minor0.data, by decide⟩
  · exact Or.inl ⟨Minor1.data, by decide⟩
  · exact Or.inl ⟨Minor1.data, by decide⟩
  · exact Or.inl ⟨Minor1.data, by decide⟩
  · exact Or.inr excludes4
  · exact Or.inr excludes5

private structure CofactorRow where
  a : Nat
  b : Nat
  c : Nat
  ab : Nat
  bc : Nat
  ac : Nat

private def cofactorRows : Array CofactorRow := #[
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 4, 24, 24, 34⟩,
  ⟨0, 2, 4, 24, 24, 33⟩,
  ⟨0, 1, 5, 24, 32, 24⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 8, 36, 18, 18⟩,
  ⟨0, 2, 8, 36, 17, 17⟩,
  ⟨0, 1, 9, 36, 16, 16⟩,
  ⟨0, 4, 8, 33, 17, 17⟩,
  ⟨0, 4, 5, 34, 32, 32⟩,
  ⟨0, 4, 6, 33, 32, 32⟩,
  ⟨0, 5, 9, 32, 16, 16⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 16, 36, 10, 10⟩,
  ⟨0, 2, 16, 36, 9, 9⟩,
  ⟨0, 1, 16, 36, 32, 32⟩,
  ⟨0, 4, 16, 33, 9, 9⟩,
  ⟨0, 1, 4, 40, 34, 34⟩,
  ⟨0, 2, 4, 40, 33, 33⟩,
  ⟨0, 1, 5, 40, 32, 32⟩,
  ⟨0, 8, 16, 33, 32, 32⟩,
  ⟨0, 1, 8, 36, 34, 34⟩,
  ⟨0, 2, 8, 36, 33, 33⟩,
  ⟨0, 1, 9, 36, 32, 32⟩,
  ⟨0, 4, 16, 33, 32, 32⟩,
  ⟨0, 4, 5, 34, 32, 32⟩,
  ⟨0, 4, 6, 33, 32, 32⟩,
  ⟨0, 5, 25, 32, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 32, 24, 6, 6⟩,
  ⟨0, 2, 32, 24, 5, 5⟩,
  ⟨0, 1, 32, 24, 16, 16⟩,
  ⟨0, 32, 36, 9, 1, 1⟩,
  ⟨0, 1, 32, 24, 10, 10⟩,
  ⟨0, 2, 32, 24, 9, 9⟩,
  ⟨0, 1, 32, 24, 16, 16⟩,
  ⟨0, 8, 32, 17, 5, 5⟩,
  ⟨0, 8, 9, 18, 16, 16⟩,
  ⟨0, 8, 10, 17, 16, 16⟩,
  ⟨0, 9, 33, 16, 4, 4⟩,
  ⟨0, 8, 32, 17, 16, 16⟩,
  ⟨0, 8, 9, 18, 16, 16⟩,
  ⟨0, 8, 10, 17, 16, 16⟩,
  ⟨0, 9, 37, 16, 0, 0⟩,
  ⟨0, 16, 32, 9, 5, 5⟩,
  ⟨0, 16, 17, 10, 8, 8⟩,
  ⟨0, 16, 18, 9, 8, 8⟩,
  ⟨0, 17, 33, 8, 4, 4⟩,
  ⟨0, 16, 36, 9, 1, 1⟩,
  ⟨0, 16, 17, 10, 8, 8⟩,
  ⟨0, 16, 18, 9, 8, 8⟩,
  ⟨0, 17, 37, 8, 0, 0⟩,
  ⟨0, 24, 32, 1, 1, 5⟩,
  ⟨0, 24, 25, 2, 0, 0⟩,
  ⟨0, 24, 26, 1, 0, 0⟩,
  ⟨0, 25, 33, 0, 0, 4⟩,
  ⟨0, 24, 48, 1, 0, 0⟩,
  ⟨0, 24, 25, 2, 0, 0⟩,
  ⟨0, 24, 26, 1, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0⟩]

private def cofactorRow (inside : Finset (Fin 6)) : CofactorRow :=
  cofactorRows[tableIndex (fun i => decide (i ∈ inside))]?.getD ⟨0, 0, 0, 0, 0, 0⟩

private def bits (mask : Nat) (i : Fin 6) : Bool := mask.testBit i.val

set_option maxHeartbeats 0 in
private lemma cofactorChecked : ∀ inside : Finset (Fin 6), 2 ≤ inside.card → inside.card < 6 →
    (let w := cofactorRow inside
    target (mergeInputs inside (bits w.a) (bits w.ab)) ≠ target (mergeInputs inside (bits w.b) (bits w.ab)) ∧
    target (mergeInputs inside (bits w.b) (bits w.bc)) ≠ target (mergeInputs inside (bits w.c) (bits w.bc)) ∧
    target (mergeInputs inside (bits w.a) (bits w.ac)) ≠ target (mergeInputs inside (bits w.c) (bits w.ac))) ∨
  (∀ i : Fin 6, i ∈ inside → Minor2.renameInput i.val = none) := by
  decide +kernel

private lemma cofactorCertificate (inside : Finset (Fin 6)) (two : 2 ≤ inside.card)
    (proper : inside.card < 6) : ExcludesSharedGate target inside := by
  let w := cofactorRow inside
  rcases (cofactorChecked inside two proper) with hits | side
  · exact Or.inl ⟨bits w.a, bits w.b, bits w.c, bits w.ab, bits w.bc, bits w.ac, hits⟩
  · exact Or.inr ⟨Minor2.data, Or.inl side⟩

private lemma essential : AllInputsEssential target := by
  intro i
  fin_cases i
  · exact ⟨![false, false, false, true, true, false], ![true, false, false, true, true, false], by decide, by decide⟩
  · exact ⟨![false, false, false, true, true, false], ![false, true, false, true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false, false, false, true], ![true, false, true, false, false, true], by decide, by decide⟩
  · exact ⟨![true, false, false, false, true, false], ![true, false, false, true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, false, true, false, false], ![true, false, false, true, true, false], by decide, by decide⟩
  · exact ⟨![true, false, true, false, false, false], ![true, false, true, false, false, true], by decide, by decide⟩

lemma minimum (size : Nat) (has : HasCircuitSize 6 actualTarget size) : 7 ≤ size := by
  have has : HasCircuitSize 6 target (size + 1) := hasCircuitSize_complement actualTarget has
  have bound : 8 ≤ size + 1 := essential_decreasing_repeat_split_lower (by decide) target essential (by decide) (by decide) Minor0.data repeatEvidence cofactorCertificate has
  omega

end FixedOne

namespace GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

end GateElimination

def fullTarget (x : Fin 7 → Bool) : Bool := Nat.testBit 340282366919904813016367613400502501376 (tableIndex x)

private def pinLast : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
private def reordered (x : Fin 7 → Bool) : Bool := fullTarget (x ∘ pinLast)

private lemma dependsOnLast :
    ∃ x : Fin 7 → Bool, reordered (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ reordered x := by
  decide +kernel

private lemma bothNonconstant :
    ∀ b : Bool, ∃ x y : Fin 6 → Bool, reordered (Fin.snoc x b) ≠ reordered (Fin.snoc y b) := by
  decide +kernel

private lemma pinnedZero : (fun x : Fin 6 → Bool => reordered (Fin.snoc x false)) = FixedZero.actualTarget := by
  have same : ∀ x : Fin 6 → Bool, reordered (Fin.snoc x false) = FixedZero.actualTarget x := by
    decide +kernel
  exact funext same

private lemma pinnedOne : (fun x : Fin 6 → Bool => reordered (Fin.snoc x true)) = FixedOne.actualTarget := by
  have same : ∀ x : Fin 6 → Bool, reordered (Fin.snoc x true) = FixedOne.actualTarget x := by
    decide +kernel
  exact funext same

def circuit : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [6, 9]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [10, 14]⟩], 15⟩

lemma upper : HasCircuitSize 7 fullTarget 9 := by
  refine ⟨circuit, ?_, by decide, by decide +kernel⟩
  simp [circuit, FanInTwo]

lemma minimum (size : Nat) (has : HasCircuitSize 7 fullTarget size) : 9 ≤ size := by
  by_contra! smaller
  obtain ⟨C, valid, bound, computes⟩ := has
  have capped : HasCircuitSize 7 fullTarget 8 := ⟨C, valid, by omega, computes⟩
  have permuted : HasCircuitSize 7 reordered 8 :=
    GateElimination.relabel_size pinLast fullTarget 8 capped
  obtain ⟨bit, reduced, saved, small⟩ :=
    GateElimination.gate_elim_two 6 reordered 8 dependsOnLast bothNonconstant permuted
  cases bit
  · rw [pinnedZero] at small
    have lower := FixedZero.minimum reduced small
    omega
  · rw [pinnedOne] at small
    have lower := FixedOne.minimum reduced small
    omega

lemma smaller (size : Nat) (below : size < 9) : ¬ HasCircuitSize 7 fullTarget size :=
  fun has => (Nat.not_le_of_gt below) (minimum size has)

end PEqualNP.Outside.V_meta_106950__k9

theorem PEqualNP.Outside.V_meta_106950__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919904813016367613400502501376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919904813016367613400502501376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  first
  | exact ⟨PEqualNP.Outside.V_meta_106950__k9.upper, PEqualNP.Outside.V_meta_106950__k9.smaller⟩
  | exact ⟨PEqualNP.Outside.V_meta_106950__k9.upper, PEqualNP.Outside.V_meta_106950__k9.smaller _ (by decide)⟩
  | exact ⟨PEqualNP.Outside.V_meta_106950__k9.upper, PEqualNP.Outside.V_meta_106950__k9.minimum⟩
