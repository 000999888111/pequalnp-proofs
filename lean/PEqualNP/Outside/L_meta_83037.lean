import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83037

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

def f (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4276809450 * 2 ^ 32 + 4008373994) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

lemma rises (i : Fin 6) :
    ∃ x y : Fin 6 → Bool, (∀ j : Fin 6, j ≠ i → x j = y j) ∧
      x i = false ∧ y i = true ∧ f x = false ∧ f y = true := by
  fin_cases i
  · exact ⟨![false, false, false, false, false, false], ![true, false, false, false, false, false], by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨![false, false, true, false, false, false], ![false, true, true, false, false, false], by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨![false, true, false, false, false, false], ![false, true, true, false, false, false], by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨![false, true, false, false, false, false], ![false, true, false, true, false, false], by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨![false, false, true, true, false, true], ![false, false, true, true, true, true], by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨![false, false, true, true, true, false], ![false, false, true, true, true, true], by decide, by decide, by decide, by decide, by decide⟩

def solution : Circuit := ⟨[⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [0, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_83037

open PEqualNP.Outside.L_meta_83037 in
theorem PEqualNP.Outside.L_meta_83037 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276809450 * 2 ^ 32 + 4008373994) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276809450 * 2 ^ 32 + 4008373994) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  classical
  intro s h
  obtain ⟨⟨gates, o⟩, fan, cap, eval⟩ := h
  change gates.length ≤ s at cap
  have allowed : ∀ g ∈ gates, Fan g := by
    intro g hg
    simpa [Fan, Set.mem_insert_iff, Set.mem_singleton_iff] using fan g hg
  by_cases ample : 7 ≤ s
  · exact ⟨solution, by simp [PEqualNP.MetaComplexity.Monotone2, solution],
      by change 7 ≤ s; omega, by decide +kernel⟩
  by_cases clean : ∀ g ∈ gates, g.op ≠ .not
  · refine ⟨⟨gates, o⟩, ?_, cap, eval⟩
    intro g hg
    obtain ⟨ops, len⟩ := allowed g hg
    have mono : g.op = .and ∨ g.op = .or := by
      rcases ops with ha | ho | hn
      · exact Or.inl ha
      · exact Or.inr ho
      · exact (clean g hg hn).elim
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using And.intro mono len
  · push_neg at clean
    obtain ⟨g, hg, hn⟩ := clean
    have strict : supportBudget gates < gates.length := by
      unfold supportBudget
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨g, hg, by simp [hn, isNot]⟩
    have small : supportBudget gates + 1 ≤ 6 := by omega
    obtain ⟨cs, len, mono, run⟩ := monoTightN gates o f allowed small eval rises
    refine ⟨⟨cs, o⟩, ?_, by change cs.length ≤ s; omega, run⟩
    intro g hg
    simpa [MonoGate, Set.mem_insert_iff, Set.mem_singleton_iff] using mono g hg
