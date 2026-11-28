import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_1522_aux.Source

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.NotBracket (notCount)

private abbrev Allowed (g : Gate) : Prop :=
  g.op = .and ∨ g.op = .or ∨ g.op = .not

private def bitOrder (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false ≤ y.getD i false

private theorem bool_order (a b : Bool) : a ≤ b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private theorem bool_digit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

private theorem digit_order {a b : Bool} (ab : a ≤ b) : a.toNat ≤ b.toNat := by
  cases a <;> cases b <;> simp_all [bool_order]

private theorem digit_inj {a b : Bool} (eq : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem order_append {x y : List Bool} (ordered : bitOrder x y) {a b : Bool} (ab : a ≤ b) :
    bitOrder (x ++ [a]) (y ++ [b]) := by
  refine ⟨by simp [ordered.1],?_⟩
  intro i
  rcases lt_trichotomy i x.length with lt | eq | gt
  · have ly : i < y.length := ordered.1 ▸ lt
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,
      List.getElem?_append_left ly] using ordered.2 i
  · subst i
    simpa [List.getD_eq_getElem?_getD,ordered.1] using ab
  · have noneX : (x ++ [a]).length ≤ i := by simp; omega
    have noneY : (y ++ [b]).length ≤ i := by simp [← ordered.1]; omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none noneX,List.getElem?_eq_none noneY]

private def incoming (g : Gate) (w : List Bool) : List Bool :=
  g.inputs.map (fun i => w.getD i false)

private def outputBit (g : Gate) (w : List Bool) : Bool := g.op.eval (incoming g w)

private def firstBit (g : Gate) (w : List Bool) : Bool := (incoming g w).headD false

private theorem first_order (g : Gate) {x y : List Bool} (ordered : bitOrder x y) :
    firstBit g x ≤ firstBit g y := by
  unfold firstBit incoming
  cases h : g.inputs with
  | nil => simp
  | cons i rest => exact ordered.2 i

private theorem and_order {g : Gate} (op : g.op = .and) {x y : List Bool} (ordered : bitOrder x y) :
    outputBit g x ≤ outputBit g y := by
  apply (bool_order _ _).mpr
  intro on
  simp only [outputBit,op,GateOp.eval,List.all_eq_true] at on ⊢
  intro v hm
  obtain ⟨i,here,rfl⟩ := List.mem_map.mp hm
  exact (bool_order _ _).mp (ordered.2 i) (on _ (List.mem_map.mpr ⟨i,here,rfl⟩))

private theorem or_order {g : Gate} (op : g.op = .or) {x y : List Bool} (ordered : bitOrder x y) :
    outputBit g x ≤ outputBit g y := by
  apply (bool_order _ _).mpr
  intro on
  simp only [outputBit,op,GateOp.eval,List.any_eq_true] at on ⊢
  obtain ⟨v,hm,active⟩ := on
  obtain ⟨i,here,rfl⟩ := List.mem_map.mp hm
  exact ⟨_,List.mem_map.mpr ⟨i,here,rfl⟩,(bool_order _ _).mp (ordered.2 i) active⟩

private def inverting (g : Gate) : Bool :=
  match g.op with | .not => true | _ => false

private def advance (s : List Bool × ℕ) (g : Gate) : List Bool × ℕ :=
  (s.1 ++ [outputBit g s.1],if inverting g then 2*s.2+(firstBit g s.1).toNat else s.2)

private def consistent (s t : List Bool × ℕ) : Prop :=
  s.2 ≤ t.2 ∧ (s.2 = t.2 → bitOrder s.1 t.1)

private theorem advance_consistent {s t : List Bool × ℕ} {g : Gate} (allowed : Allowed g)
    (before : consistent s t) : consistent (advance s g) (advance t g) := by
  by_cases strict : s.2 < t.2
  · have increase : (advance s g).2 < (advance t g).2 := by
      by_cases neg : inverting g = true
      · simp only [advance,neg,ite_true]
        have bit := bool_digit (firstBit g s.1)
        omega
      · simpa [advance,neg] using strict
    exact ⟨increase.le,fun eq => (increase.ne eq).elim⟩
  have eq : s.2 = t.2 := Nat.le_antisymm before.1 (Nat.le_of_not_gt strict)
  have ordered := before.2 eq
  rcases allowed with op | op | op
  · simp only [consistent,advance,inverting,op,Bool.false_eq_true,ite_false]
    exact ⟨before.1,fun _ => order_append ordered (and_order op ordered)⟩
  · simp only [consistent,advance,inverting,op,Bool.false_eq_true,ite_false]
    exact ⟨before.1,fun _ => order_append ordered (or_order op ordered)⟩
  · simp only [consistent,advance,inverting,op,ite_true]
    have order := digit_order (first_order g ordered)
    refine ⟨by omega,?_⟩
    intro next
    have sameDigit : (firstBit g s.1).toNat = (firstBit g t.1).toNat := by omega
    have sameBit := digit_inj sameDigit
    apply order_append ordered
    simp only [outputBit,op,GateOp.eval]
    change (!firstBit g s.1) ≤ (!firstBit g t.1)
    rw [sameBit]

private def negCount (gates : List Gate) : ℕ := (gates.filter inverting).length

private theorem negCount_spec (C : Circuit) : negCount C.gates = notCount C := by
  classical
  unfold negCount notCount
  congr 2
  funext g
  cases h : g.op <;> simp [inverting,h]

private theorem run_consistent (gates : List Gate) (allowed : ∀ g ∈ gates, Allowed g)
    {s t : List Bool × ℕ} (before : consistent s t) :
    consistent (gates.foldl advance s) (gates.foldl advance t) := by
  induction gates generalizing s t with
  | nil => exact before
  | cons g rest ih =>
    exact ih (fun k hm => allowed k (List.mem_cons_of_mem _ hm))
      (advance_consistent (allowed g (List.mem_cons_self ..)) before)

private theorem run_bounded (gates : List Gate) (s : List Bool × ℕ) (d : ℕ) (bound : s.2 < 2^d) :
    (gates.foldl advance s).2 < 2^(d+negCount gates) := by
  induction gates generalizing s d with
  | nil => simpa [negCount] using bound
  | cons g rest ih =>
    by_cases neg : inverting g = true
    · have raises : (advance s g).2 < 2^(d+1) := by
        simp only [advance,neg,ite_true,Nat.pow_succ]
        have digit := bool_digit (firstBit g s.1)
        omega
      have next := ih (advance s g) (d+1) raises
      simpa [negCount,neg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next
    · have same : (advance s g).2 < 2^d := by simpa [advance,neg] using bound
      simpa [negCount,neg] using ih (advance s g) d same

private theorem run_wires (gates : List Gate) (s : List Bool × ℕ) :
    (gates.foldl advance s).1 =
      gates.foldl (fun w g => w ++ [outputBit g w]) s.1 := by
  induction gates generalizing s with
  | nil => rfl
  | cons g rest ih => exact ih (advance s g)

private theorem inputs_order {n : ℕ} {x y : Fin n → Bool} (xy : x ≤ y) :
    bitOrder (List.ofFn x ++ [false,true]) (List.ofFn y ++ [false,true]) := by
  have first : bitOrder (List.ofFn x) (List.ofFn y) := by
    refine ⟨by simp,?_⟩
    intro i
    by_cases inside : i < n
    · simpa [List.getD_eq_getElem?_getD,List.getElem?_ofFn,inside] using xy ⟨i,inside⟩
    · simp [List.getD_eq_getElem?_getD,List.getElem?_ofFn,inside]
  simpa only [List.append_assoc,List.singleton_append] using
    order_append (order_append first (a := false) (b := false) le_rfl)
      (a := true) (b := true) le_rfl

def grade {n : ℕ} (C : Circuit) (x : Fin n → Bool) : ℕ :=
  (C.gates.foldl advance (List.ofFn x ++ [false,true],0)).2

theorem grade_bound {n : ℕ} (C : Circuit) (x : Fin n → Bool) : grade C x < 2^(notCount C) := by
  simpa [grade,negCount_spec] using
    run_bounded C.gates (List.ofFn x ++ [false,true],0) 0 (by change 0 < 1; decide)

theorem grade_order {n : ℕ} {C : Circuit} (basis : FanInTwo C) {x y : Fin n → Bool} (xy : x ≤ y) :
    grade C x ≤ grade C y ∧ (grade C x = grade C y → ∀ i,
      (C.wires (List.ofFn x ++ [false,true])).getD i false ≤
        (C.wires (List.ofFn y ++ [false,true])).getD i false) := by
  have allowed (g) (mem : g ∈ C.gates) : Allowed g := by
    simpa [Allowed] using (basis g mem).1
  have initial : consistent (List.ofFn x ++ [false,true],0) (List.ofFn y ++ [false,true],0) :=
    ⟨le_rfl,fun _ => inputs_order xy⟩
  have result := run_consistent C.gates allowed initial
  refine ⟨result.1,?_⟩
  intro eq
  have order := (result.2 eq).2
  rw [run_wires,run_wires] at order
  exact order

theorem grade_fall {n : ℕ} {C : Circuit} (basis : FanInTwo C) {x y : Fin n → Bool}
    (xy : x ≤ y) (i : ℕ)
    (before : (C.wires (List.ofFn x ++ [false,true])).getD i false = true)
    (after : (C.wires (List.ofFn y ++ [false,true])).getD i false = false) :
    grade C x < grade C y := by
  obtain ⟨order,read⟩ := grade_order basis xy
  refine lt_of_le_of_ne order ?_
  intro eq
  have impossible := read eq i
  rw [before,after] at impossible
  exact (by decide : ¬ (true ≤ false)) impossible

abbrev Reach {n m : ℕ} (P N : (Fin n → Bool) → Fin m → Prop) :
    ℕ → (Fin n → Bool) → Prop :=
  Nat.rec (motive := fun _ => (Fin n → Bool) → Prop) (fun _ => True)
    (fun _ prev x => ∃ u v j, prev u ∧ u ≤ v ∧ v ≤ x ∧ P u j ∧ N v j)

theorem no_packing_of_taps {n m r : ℕ} {P N : (Fin n → Bool) → Fin m → Prop}
    {C : Circuit} (tap : Fin m → ℕ) (basis : FanInTwo C) (budget : notCount C ≤ r)
    (fits : ∀ x j,
      let w := (C.wires (List.ofFn x ++ [false,true])).getD (tap j) false
      (P x j → w = true) ∧ (N x j → w = false)) :
    ∀ x, ¬ Reach P N (2^r) x := by
  have lower : ∀ k x, Reach P N k x → k ≤ grade C x := by
    intro k
    induction k with
    | zero => intro x _; exact Nat.zero_le _
    | succ k ih =>
      intro x reached
      obtain ⟨u,v,j,history,uv,vx,positive,negative⟩ := reached
      have old := ih u history
      have middle := grade_fall basis uv (tap j) ((fits u j).1 positive) ((fits v j).2 negative)
      have last := (grade_order basis vx).1
      omega
  intro x found
  have high := lower _ x found
  have low := (grade_bound C x).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) budget)
  omega

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.NotBracket (notCount)

def value (C : Circuit) (x : List Bool) (i : Nat) : Bool := (C.wires x).getD i false

def nextWire (n : Nat) (C : Circuit) : Nat := n + C.size

def emptyCircuit : Circuit := ⟨[], 0⟩

def appendGate (C : Circuit) (g : Gate) : Circuit := ⟨C.gates ++ [g], C.output⟩

def appendAnd (C : Circuit) (a b : Nat) : Circuit := appendGate C ⟨.and, [a,b]⟩

def appendOr (C : Circuit) (a b : Nat) : Circuit := appendGate C ⟨.or, [a,b]⟩

def appendNot (C : Circuit) (a : Nat) : Circuit := appendGate C ⟨.not, [a]⟩

def withOutput (C : Circuit) (o : Nat) : Circuit := ⟨C.gates, o⟩

private def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem wires_eq (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl gateStep x := rfl

private theorem fold_length (gates : List Gate) (x : List Bool) :
    (gates.foldl gateStep x).length = x.length + gates.length := by
  induction gates generalizing x with
  | nil => simp
  | cons g rest ih =>
    rw [List.foldl_cons,ih]
    simp [gateStep] <;> omega

private theorem fold_value (gates : List Gate) (x : List Bool) {i : Nat} (valid : i < x.length) :
    (gates.foldl gateStep x).getD i false = x.getD i false := by
  induction gates generalizing x with
  | nil => rfl
  | cons g rest ih =>
    have available : i < (gateStep x g).length := by simp [gateStep]; omega
    rw [List.foldl_cons,ih _ available]
    exact List.getD_append _ _ _ _ valid

@[local simp] theorem emptyCircuit_size : emptyCircuit.size = 0 := rfl

@[local simp] theorem emptyCircuit_notCount : notCount emptyCircuit = 0 := rfl

theorem emptyCircuit_fanInTwo : FanInTwo emptyCircuit := by
  simp [FanInTwo,emptyCircuit]

theorem emptyCircuit_readsBack (n : Nat) : ReadsBack n emptyCircuit := by
  simp [ReadsBack,emptyCircuit]

@[local simp] theorem withOutput_size (C : Circuit) (o : Nat) : (withOutput C o).size = C.size := rfl

@[local simp] theorem withOutput_output (C : Circuit) (o : Nat) : (withOutput C o).output = o := rfl

@[local simp] theorem withOutput_notCount (C : Circuit) (o : Nat) :
    notCount (withOutput C o) = notCount C := rfl

@[local simp] theorem withOutput_fanInTwo (C : Circuit) (o : Nat) :
    FanInTwo (withOutput C o) ↔ FanInTwo C := Iff.rfl

@[local simp] theorem withOutput_readsBack (n : Nat) (C : Circuit) (o : Nat) :
    ReadsBack n (withOutput C o) ↔ ReadsBack n C := Iff.rfl

@[local simp] theorem withOutput_value (C : Circuit) (o : Nat) (x : List Bool) (i : Nat) :
    value (withOutput C o) x i = value C x i := rfl

@[local simp] theorem withOutput_eval (C : Circuit) (o : Nat) (x : List Bool) :
    (withOutput C o).eval x = value C x o := rfl

theorem withOutput_valid {n : Nat} {C : Circuit} {o : Nat} (valid : o < nextWire n C) :
    (withOutput C o).output < n + (withOutput C o).size := valid

@[local simp] theorem appendGate_size (C : Circuit) (g : Gate) :
    (appendGate C g).size = C.size + 1 := by
  simp [appendGate,Circuit.size]

@[local simp] theorem appendGate_output (C : Circuit) (g : Gate) :
    (appendGate C g).output = C.output := rfl

theorem appendGate_prefix (C : Circuit) (g : Gate) : C.gates <+: (appendGate C g).gates :=
  ⟨[g],rfl⟩

@[local simp] theorem appendGate_notCount (C : Circuit) (g : Gate) :
    notCount (appendGate C g) = notCount C + (@ite ℕ (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op .not) 1 0) := by
  by_cases inv : g.op = .not <;> simp [notCount,appendGate,inv]

@[local simp] theorem nextWire_appendGate (n : Nat) (C : Circuit) (g : Gate) :
    nextWire n (appendGate C g) = nextWire n C + 1 := by
  simp [nextWire,Nat.add_assoc]

theorem appendGate_fanInTwo {C : Circuit} {g : Gate} (basis : FanInTwo C)
    (op : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) : FanInTwo (appendGate C g) := by
  intro k hk
  rcases List.mem_append.mp hk with old | new
  · exact basis k old
  · have same : k = g := List.mem_singleton.mp new
    subst k
    exact ⟨op,arity⟩

theorem appendGate_readsBack {n : Nat} {C : Circuit} {g : Gate} (valid : ReadsBack n C)
    (inputs : ∀ i ∈ g.inputs, i < nextWire n C) : ReadsBack n (appendGate C g) := by
  intro j hj i hi
  change i ∈ ((C.gates ++ [g]).getD j ⟨.or, []⟩).inputs at hi
  by_cases old : j < C.gates.length
  · rw [List.getD_append _ _ _ _ old] at hi
    exact valid j old i hi
  · change j < (C.gates ++ [g]).length at hj
    have same : j = C.gates.length := by simp at hj; omega
    subst j
    rw [List.getD_append_right _ _ _ _ (le_refl _)] at hi
    exact inputs i (by simpa using hi)

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = nextWire x.length C := by
  rw [wires_eq]
  exact fold_length C.gates x

theorem value_input (C : Circuit) (x : List Bool) {i : Nat} (valid : i < x.length) :
    value C x i = x.getD i false := by
  rw [value,wires_eq]
  exact fold_value C.gates x valid

theorem nextWire_le_of_prefix {n : Nat} {C D : Circuit} (extension : C.gates <+: D.gates) :
    nextWire n C ≤ nextWire n D := Nat.add_le_add_left extension.length_le n

theorem value_of_prefix {C D : Circuit} (extension : C.gates <+: D.gates) {x : List Bool}
    {i : Nat} (valid : i < nextWire x.length C) : value D x i = value C x i := by
  obtain ⟨rest,appended⟩ := extension
  simp only [value,wires_eq,← appended,List.foldl_append]
  apply fold_value
  rw [fold_length]
  exact valid

theorem appendGate_wires (C : Circuit) (g : Gate) (x : List Bool) :
    (appendGate C g).wires x = C.wires x ++ [g.op.eval (g.inputs.map fun i => value C x i)] := by
  simp [appendGate,wires_eq,gateStep,value]

theorem appendGate_old {C : Circuit} {g : Gate} {x : List Bool} {i : Nat}
    (valid : i < nextWire x.length C) : value (appendGate C g) x i = value C x i :=
  value_of_prefix (appendGate_prefix C g) valid

theorem appendGate_new (C : Circuit) (g : Gate) (x : List Bool) :
    value (appendGate C g) x (nextWire x.length C) =
      g.op.eval (g.inputs.map fun i => value C x i) := by
  rw [value,appendGate_wires,← wires_length]
  simp [List.getD_eq_getElem?_getD]

@[local simp] theorem appendAnd_size (C : Circuit) (a b : Nat) :
    (appendAnd C a b).size = C.size + 1 := appendGate_size _ _

@[local simp] theorem appendOr_size (C : Circuit) (a b : Nat) :
    (appendOr C a b).size = C.size + 1 := appendGate_size _ _

@[local simp] theorem appendNot_size (C : Circuit) (a : Nat) :
    (appendNot C a).size = C.size + 1 := appendGate_size _ _

@[local simp] theorem appendAnd_notCount (C : Circuit) (a b : Nat) :
    notCount (appendAnd C a b) = notCount C := by simp [appendAnd]

@[local simp] theorem appendOr_notCount (C : Circuit) (a b : Nat) :
    notCount (appendOr C a b) = notCount C := by simp [appendOr]

@[local simp] theorem appendNot_notCount (C : Circuit) (a : Nat) :
    notCount (appendNot C a) = notCount C + 1 := by simp [appendNot]

theorem appendAnd_fanInTwo {C : Circuit} {a b : Nat} (basis : FanInTwo C) :
    FanInTwo (appendAnd C a b) := appendGate_fanInTwo (g := ⟨.and,[a,b]⟩) basis (by simp) (by simp)

theorem appendOr_fanInTwo {C : Circuit} {a b : Nat} (basis : FanInTwo C) :
    FanInTwo (appendOr C a b) := appendGate_fanInTwo (g := ⟨.or,[a,b]⟩) basis (by simp) (by simp)

theorem appendNot_fanInTwo {C : Circuit} {a : Nat} (basis : FanInTwo C) :
    FanInTwo (appendNot C a) := appendGate_fanInTwo (g := ⟨.not,[a]⟩) basis (by simp) (by simp)

theorem appendAnd_readsBack {n : Nat} {C : Circuit} {a b : Nat} (valid : ReadsBack n C)
    (left : a < nextWire n C) (right : b < nextWire n C) : ReadsBack n (appendAnd C a b) := by
  apply appendGate_readsBack (g := ⟨.and,[a,b]⟩) valid
  intro i member
  change i ∈ [a,b] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact left
  · exact right

theorem appendOr_readsBack {n : Nat} {C : Circuit} {a b : Nat} (valid : ReadsBack n C)
    (left : a < nextWire n C) (right : b < nextWire n C) : ReadsBack n (appendOr C a b) := by
  apply appendGate_readsBack (g := ⟨.or,[a,b]⟩) valid
  intro i member
  change i ∈ [a,b] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact left
  · exact right

theorem appendNot_readsBack {n : Nat} {C : Circuit} {a : Nat} (valid : ReadsBack n C)
    (input : a < nextWire n C) : ReadsBack n (appendNot C a) := by
  apply appendGate_readsBack (g := ⟨.not,[a]⟩) valid
  intro i member
  have same : i = a := List.mem_singleton.mp member
  subst i
  exact input

theorem appendAnd_new (C : Circuit) (x : List Bool) (a b : Nat) :
    value (appendAnd C a b) x (nextWire x.length C) = (value C x a && value C x b) := by
  simpa [appendAnd,GateOp.eval] using appendGate_new C ⟨.and,[a,b]⟩ x

theorem appendOr_new (C : Circuit) (x : List Bool) (a b : Nat) :
    value (appendOr C a b) x (nextWire x.length C) = (value C x a || value C x b) := by
  simpa [appendOr,GateOp.eval] using appendGate_new C ⟨.or,[a,b]⟩ x

theorem appendNot_new (C : Circuit) (x : List Bool) (a : Nat) :
    value (appendNot C a) x (nextWire x.length C) = !value C x a := by
  exact appendGate_new C ⟨.not,[a]⟩ x

abbrev Input (n : ℕ) := Fin n → Bool

variable {n m : ℕ} (P N : Input n → Fin m → Prop)

theorem reach_zero (x : Input n) : Reach P N 0 x := trivial

theorem reach_succ (k : ℕ) (x : Input n) : Reach P N (k+1) x ↔
    ∃ u v j, Reach P N k u ∧ u ≤ v ∧ v ≤ x ∧ P u j ∧ N v j := Iff.rfl

theorem reach_mono (k : ℕ) : Monotone (Reach P N k) := by
  intro x y xy active
  cases k with
  | zero => exact reach_zero P N y
  | succ k =>
    obtain ⟨u,v,j,prior,uv,vx,pu,nv⟩ := (reach_succ P N k x).mp active
    exact (reach_succ P N k y).mpr ⟨u,v,j,prior,uv,vx.trans xy,pu,nv⟩

theorem reach_pred {k : ℕ} {x : Input n} (active : Reach P N (k+1) x) : Reach P N k x := by
  obtain ⟨u,v,j,prior,uv,vx,pu,nv⟩ := (reach_succ P N k x).mp active
  exact reach_mono P N k (uv.trans vx) prior

theorem reach_of_le {k l : ℕ} {x : Input n} (bound : k ≤ l) (active : Reach P N l x) :
    Reach P N k x := by
  induction bound with
  | refl => exact active
  | step _ ih => exact ih (reach_pred P N active)

noncomputable def support : Finset (Input n) := by
  classical
  exact Finset.univ.filter (fun x => ∃ j, P x j ∨ N x j)

theorem mem_support (x : Input n) : x ∈ support P N ↔ ∃ j, P x j ∨ N x j := by
  classical
  simp [support]

theorem cone_iff (u x : Input n) : u ≤ x ↔ ∀ i, u i = true → x i = true := by
  constructor
  · intro below i active
    exact Bool.le_iff_imp.mp (below i) active
  · intro on i
    exact Bool.le_iff_imp.mpr (on i)

theorem reach_support {k : ℕ} (positive : 0 < k) (x : Input n) : Reach P N k x ↔
    ∃ v ∈ support P N, v ≤ x ∧ Reach P N k v := by
  constructor
  · intro active
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨u,v,j,prior,uv,vx,pu,nv⟩ := (reach_succ P N k x).mp active
      refine ⟨v,(mem_support P N v).mpr ⟨j,Or.inr nv⟩,vx,?_⟩
      exact (reach_succ P N k v).mpr ⟨u,v,j,prior,uv,le_rfl,pu,nv⟩
  · rintro ⟨v,_,vx,active⟩
    exact reach_mono P N k vx active

private noncomputable def levels (d : ℕ) (x : Input n) : Finset ℕ := by
  classical
  exact (Finset.range (d+1)).filter (fun k => Reach P N k x)

private theorem mem_levels (d : ℕ) (x : Input n) (k : ℕ) :
    k ∈ levels P N d x ↔ k ≤ d ∧ Reach P N k x := by
  classical
  simp [levels,Nat.lt_succ_iff]

private theorem levels_nonempty (d : ℕ) (x : Input n) : (levels P N d x).Nonempty :=
  ⟨0,(mem_levels P N d x 0).mpr ⟨Nat.zero_le _,reach_zero P N x⟩⟩

noncomputable def rank (d : ℕ) (x : Input n) : ℕ :=
  (levels P N d x).max' (levels_nonempty P N d x)

theorem rank_bound (d : ℕ) (x : Input n) : rank P N d x ≤ d :=
  ((mem_levels P N d x _).mp (Finset.max'_mem _ (levels_nonempty P N d x))).1

theorem rank_reaches (d : ℕ) (x : Input n) : Reach P N (rank P N d x) x :=
  ((mem_levels P N d x _).mp (Finset.max'_mem _ (levels_nonempty P N d x))).2

theorem level_le_rank {d k : ℕ} {x : Input n} (small : k ≤ d) (active : Reach P N k x) :
    k ≤ rank P N d x :=
  Finset.le_max' (levels P N d x) k ((mem_levels P N d x k).mpr ⟨small,active⟩)

theorem rank_mono (d : ℕ) : Monotone (rank P N d) := by
  intro x y xy
  exact level_le_rank P N (rank_bound P N d x) (reach_mono P N _ xy (rank_reaches P N d x))

theorem rank_threshold_iff {d k : ℕ} {x : Input n} (small : k ≤ d) :
    k ≤ rank P N d x ↔ Reach P N k x :=
  ⟨fun below => reach_of_le P N below (rank_reaches P N d x), level_le_rank P N small⟩

theorem rank_grows {d : ℕ} (bounded : ∀ x, ¬ Reach P N (d+1) x)
    {u v : Input n} {j : Fin m} (uv : u ≤ v) (pu : P u j) (nv : N v j) :
    rank P N d u < rank P N d v := by
  have next : Reach P N (rank P N d u + 1) v :=
    (reach_succ P N _ v).mpr ⟨u,v,j,rank_reaches P N d u,uv,le_rfl,pu,nv⟩
  have room : rank P N d u + 1 ≤ d := by
    by_contra notRoom
    exact bounded v (reach_of_le P N (by omega : d+1 ≤ rank P N d u+1) next)
  exact Nat.lt_of_succ_le (level_le_rank P N room next)

theorem threshold_support (d : ℕ) {k : ℕ} (positive : 0 < k) (x : Input n) :
    k ≤ rank P N d x ↔ ∃ v ∈ support P N, v ≤ x ∧ k ≤ rank P N d v := by
  constructor
  · intro high
    have small : k ≤ d := high.trans (rank_bound P N d x)
    obtain ⟨v,mem,vx,active⟩ := (reach_support P N positive x).mp
      ((rank_threshold_iff P N small).mp high)
    exact ⟨v,mem,vx,level_le_rank P N small active⟩
  · rintro ⟨v,_,vx,high⟩
    exact high.trans (rank_mono P N d vx)

noncomputable def rankBucket (d k : ℕ) : Finset (Input n) := by
  classical
  exact (support P N).filter (fun x => rank P N d x = k)

theorem mem_rankBucket (d k : ℕ) (x : Input n) :
    x ∈ rankBucket P N d k ↔ x ∈ support P N ∧ rank P N d x = k := by
  classical
  simp [rankBucket]

theorem rank_bucket_count (d : ℕ) :
    (∑ k ∈ Finset.range (d+1), (rankBucket P N d k).card) = (support P N).card := by
  classical
  exact (Finset.card_eq_sum_card_fiberwise (s := support P N) (t := Finset.range (d+1))
    (f := rank P N d) (by
      intro x _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (rank_bound P N d x)))).symm

theorem threshold_buckets (d : ℕ) {k : ℕ} (positive : 0 < k) (x : Input n) :
    k ≤ rank P N d x ↔ ∃ l, k ≤ l ∧ l ≤ d ∧ ∃ v ∈ rankBucket P N d l, v ≤ x := by
  constructor
  · intro on
    obtain ⟨v,mem,vx,below⟩ := (threshold_support P N d positive x).mp on
    exact ⟨rank P N d v,below,rank_bound P N d v,v,(mem_rankBucket P N d _ _).mpr ⟨mem,rfl⟩,vx⟩
  · rintro ⟨l,kl,_,v,mem,vx⟩
    obtain ⟨supportV,level⟩ := (mem_rankBucket P N d l v).mp mem
    exact (threshold_support P N d positive x).mpr ⟨v,supportV,vx,level.symm ▸ kl⟩

noncomputable def positiveInputs (j : Fin m) : Finset (Input n) := by
  classical
  exact Finset.univ.filter (fun x => P x j)

noncomputable def positivePairs : Finset (Input n × Fin m) := by
  classical
  exact Finset.univ.filter (fun z => P z.1 z.2)

theorem mem_positiveInputs (j : Fin m) (x : Input n) : x ∈ positiveInputs P j ↔ P x j := by
  classical
  simp [positiveInputs]

theorem mem_positivePairs (z : Input n × Fin m) : z ∈ positivePairs P ↔ P z.1 z.2 := by
  classical
  simp [positivePairs]

theorem positive_input_support {j : Fin m} {x : Input n} (positive : x ∈ positiveInputs P j) :
    x ∈ support P N :=
  (mem_support P N x).mpr ⟨j,Or.inl ((mem_positiveInputs P j x).mp positive)⟩

theorem positive_incidence_count :
    (∑ j : Fin m, (positiveInputs P j).card) = (positivePairs P).card := by
  classical
  calc
    _ = ∑ j : Fin m, ((positivePairs P).filter (fun z => z.2 = j)).card := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.card_nbij' (fun x : Input n => (x,j)) Prod.fst
      · intro x present
        exact Finset.mem_filter.mpr ⟨(mem_positivePairs P _).mpr ((mem_positiveInputs P _ _).mp present),rfl⟩
      · intro z present
        obtain ⟨member,eq⟩ := Finset.mem_filter.mp present
        exact (mem_positiveInputs P _ _).mpr (eq ▸ (mem_positivePairs P z).mp member)
      · intro x _
        rfl
      · intro z present
        exact Prod.ext rfl (Finset.mem_filter.mp present).2.symm
    _ = _ := (Finset.card_eq_sum_card_fiberwise (s := positivePairs P) (t := Finset.univ)
      (f := Prod.snd) (by
        intro j _
        exact Finset.mem_univ _)).symm

def guardedCone (d : ℕ) (u x : Input n) : Prop :=
  u ≤ x ∧ ¬ rank P N d u + 1 ≤ rank P N d x

def tapAccepts (d : ℕ) (x : Input n) (j : Fin m) : Prop :=
  ∃ u ∈ positiveInputs P j, guardedCone P N d u x

theorem tap_accepts_positive (d : ℕ) {x : Input n} {j : Fin m} (positive : P x j) :
    tapAccepts P N d x j := by
  refine ⟨x,(mem_positiveInputs P j x).mpr positive,le_rfl,?_⟩
  omega

theorem tap_rejects_negative {d : ℕ} (bounded : ∀ x, ¬ Reach P N (d+1) x)
    {x : Input n} {j : Fin m} (negative : N x j) : ¬ tapAccepts P N d x j := by
  rintro ⟨u,mem,ux,below⟩
  have grows := rank_grows P N bounded ux ((mem_positiveInputs P j u).mp mem) negative
  exact below (Nat.succ_le_of_lt grows)

namespace Thermometer

abbrev Word (d : ℕ) := Fin d → Bool

def half (d : ℕ) : ℕ := d / 2

def middle (d : ℕ) : ℕ := (d - 1) / 2

theorem half_le (d : ℕ) : half d ≤ d := by
  unfold half
  omega

theorem middle_le_half (d : ℕ) : middle d ≤ half d := by
  unfold middle half
  omega

theorem split_length {d : ℕ} (positive : 0 < d) :
    middle d + 1 + half d = d := by
  unfold middle half
  omega

theorem half_lt_pow {r d : ℕ} (bound : d < 2^(r+1)) : half d < 2^r := by
  rw [Nat.pow_succ] at bound
  unfold half
  omega

def pivot {d : ℕ} (positive : 0 < d) : Fin d :=
  ⟨middle d,by have eq := split_length positive; omega⟩

def lowerSource {d : ℕ} (i : Fin (half d)) : Fin d :=
  ⟨i.val,i.isLt.trans_le (half_le d)⟩

def upperSource {d : ℕ} (positive : 0 < d) (i : Fin (half d)) : Fin d :=
  ⟨middle d + 1 + i.val,by
    have eq := split_length positive
    have h := i.isLt
    omega⟩

def lowerSlot {d : ℕ} (i : Fin d) (before : i.val < middle d) : Fin (half d) :=
  ⟨i.val,before.trans_le (middle_le_half d)⟩

def upperSlot {d : ℕ} (positive : 0 < d) (i : Fin d) (after : middle d < i.val) : Fin (half d) :=
  ⟨i.val - (middle d + 1),by
    have eq := split_length positive
    have h := i.isLt
    omega⟩

def lowerWord {d : ℕ} (w : Word d) : Word (half d) :=
  fun i => if i.val < middle d then w (lowerSource i) else false

def upperWord {d : ℕ} (positive : 0 < d) (w : Word d) : Word (half d) :=
  fun i => w (upperSource positive i)

def folded {d : ℕ} (positive : 0 < d) (w : Word d) : Word (half d) :=
  fun i => (!w (pivot positive) && lowerWord w i) || upperWord positive w i

private theorem lower_antitone {d : ℕ} {w : Word d} (ordered : Antitone w) :
    Antitone (lowerWord w) := by
  intro i j compare
  by_cases before : j.val < middle d
  · have earlier : i.val < middle d := lt_of_le_of_lt compare before
    simp only [lowerWord,ite_eq_left before,ite_eq_left earlier]
    exact ordered (show lowerSource i ≤ lowerSource j from compare)
  · simp only [lowerWord,ite_eq_right before]
    exact Bool.false_le _

private theorem upper_antitone {d : ℕ} (positive : 0 < d) {w : Word d} (ordered : Antitone w) :
    Antitone (upperWord positive w) := by
  intro i j compare
  apply ordered
  change middle d + 1 + i.val ≤ middle d + 1 + j.val
  exact Nat.add_le_add_left compare _

theorem folded_eq_lower {d : ℕ} (positive : 0 < d) {w : Word d} (ordered : Antitone w)
    (off : w (pivot positive) = false) (i : Fin (half d)) :
    folded positive w i = lowerWord w i := by
  have after : pivot positive ≤ upperSource positive i := by
    change middle d ≤ middle d + 1 + i.val
    omega
  have upperOff : upperWord positive w i = false :=
    Bool.eq_false_of_le_false (by simpa only [off,upperWord] using ordered after)
  simp [folded,off,upperOff]

theorem folded_eq_upper {d : ℕ} (positive : 0 < d) {w : Word d}
    (on : w (pivot positive) = true) (i : Fin (half d)) :
    folded positive w i = upperWord positive w i := by
  simp [folded,on]

theorem folded_antitone {d : ℕ} (positive : 0 < d) {w : Word d}
    (ordered : Antitone w) : Antitone (folded positive w) := by
  cases bit : w (pivot positive)
  · rw [funext (folded_eq_lower positive ordered bit)]
    exact lower_antitone ordered
  · rw [funext (folded_eq_upper positive bit)]
    exact upper_antitone positive ordered

def decoded {d : ℕ} (positive : 0 < d) (notPivot : Bool)
    (notHalf : Word (half d)) (i : Fin d) : Bool :=
  if before : i.val < middle d then notPivot && notHalf (lowerSlot i before)
  else if atPivot : i.val = middle d then notPivot
  else notPivot || notHalf (upperSlot positive i (by omega))

theorem decoded_lower {d : ℕ} (positive : 0 < d) (b : Bool) (z : Word (half d))
    (i : Fin d) (before : i.val < middle d) :
    decoded positive b z i = (b && z (lowerSlot i before)) := by
  simp only [decoded,dite_eq_left before]

theorem decoded_pivot {d : ℕ} (positive : 0 < d) (b : Bool) (z : Word (half d))
    (i : Fin d) (atPivot : i.val = middle d) : decoded positive b z i = b := by
  have notBefore : ¬ i.val < middle d := by omega
  simp only [decoded,dite_eq_right notBefore,dite_eq_left atPivot]

theorem decoded_upper {d : ℕ} (positive : 0 < d) (b : Bool) (z : Word (half d))
    (i : Fin d) (after : middle d < i.val) :
    decoded positive b z i = (b || z (upperSlot positive i after)) := by
  have notBefore : ¬ i.val < middle d := by omega
  have notPivot : i.val ≠ middle d := by omega
  simp only [decoded,dite_eq_right notBefore,dite_eq_right notPivot]

private theorem lower_at_slot {d : ℕ} (w : Word d) (i : Fin d)
    (before : i.val < middle d) : lowerWord w (lowerSlot i before) = w i := by
  have same : lowerSource (lowerSlot i before) = i := Fin.ext rfl
  change (if i.val < middle d then w (lowerSource (lowerSlot i before)) else false) = w i
  rw [ite_eq_left before,same]

private theorem upper_at_slot {d : ℕ} (positive : 0 < d) (w : Word d) (i : Fin d)
    (after : middle d < i.val) : upperWord positive w (upperSlot positive i after) = w i := by
  apply congrArg w
  apply Fin.ext
  change middle d + 1 + (i.val - (middle d + 1)) = i.val
  omega

theorem decoded_correct {d : ℕ} (positive : 0 < d) {w : Word d} (ordered : Antitone w)
    {z : Word (half d)} (tail : ∀ j, z j = !(folded positive w j)) (i : Fin d) :
    decoded positive (!w (pivot positive)) z i = !w i := by
  rcases lt_trichotomy i.val (middle d) with before | atPivot | after
  · rw [decoded_lower positive _ _ _ before]
    cases bit : w (pivot positive)
    · simp [bit,tail,folded_eq_lower positive ordered bit,lower_at_slot w i before]
    · have earlier : i ≤ pivot positive := by
        change i.val ≤ middle d
        omega
      have on : w i = true := Bool.eq_true_of_true_le (by simpa only [bit] using ordered earlier)
      simp [bit,on]
  · have same : pivot positive = i := Fin.ext atPivot.symm
    rw [decoded_pivot positive _ _ _ atPivot,same]
  · rw [decoded_upper positive _ _ _ after]
    cases bit : w (pivot positive)
    · have later : pivot positive ≤ i := by
        change middle d ≤ i.val
        omega
      have off : w i = false := Bool.eq_false_of_le_false (by simpa only [bit] using ordered later)
      simp [bit,off]
    · simp [bit,tail,folded_eq_upper positive bit,upper_at_slot positive w i after]

def inverted : (r d : ℕ) → Word d → Word d
  | 0, _, w => w
  | r+1, d, w =>
    if positive : 0 < d then
      decoded positive (!w (pivot positive)) (inverted r (half d) (folded positive w))
    else w

theorem inverted_correct {r d : ℕ} (bound : d < 2^r) (w : Word d) (ordered : Antitone w) :
    inverted r d w = fun i => !w i := by
  induction r generalizing d with
  | zero =>
    funext i
    have existsIndex := i.isLt
    simp at bound
    omega
  | succ r ih =>
    by_cases positive : 0 < d
    · rw [inverted,dite_eq_left positive]
      funext i
      have complement := ih (half_lt_pow bound) (folded positive w)
        (folded_antitone positive ordered)
      exact decoded_correct positive ordered (congrFun complement) i
    · funext i
      have existsIndex := i.isLt
      omega

def stepBinary (d : ℕ) : ℕ := 2 * half d + (d - 1)

theorem step_binary_bound (d : ℕ) : stepBinary d + 4 * half d ≤ 4*d := by
  unfold stepBinary half
  omega

def inversionBinary : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, d => if 0 < d then stepBinary d + inversionBinary r (half d) else 0

def inversionNot : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, d => if 0 < d then 1 + inversionNot r (half d) else 0

theorem inversion_binary_bound (r d : ℕ) : inversionBinary r d ≤ 4*d := by
  induction r generalizing d with
  | zero => simp [inversionBinary]
  | succ r ih =>
    by_cases positive : 0 < d
    · rw [inversionBinary,ite_eq_left positive]
      exact Nat.le_trans (Nat.add_le_add_left (ih (half d)) _) (step_binary_bound d)
    · simp [inversionBinary,positive]

theorem inversion_not_bound (r d : ℕ) : inversionNot r d ≤ r := by
  induction r generalizing d with
  | zero => simp [inversionNot]
  | succ r ih =>
    by_cases positive : 0 < d
    · rw [inversionNot,ite_eq_left positive]
      have count := ih (half d)
      omega
    · simp [inversionNot,positive]

end Thermometer

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

def binaryValue (conjunction x y : Bool) : Bool := if conjunction then x && y else x || y

def appendBinary (conjunction : Bool) (C : Circuit) (left right : ℕ) : Circuit :=
  if conjunction then appendAnd C left right else appendOr C left right

def foldBinary (n : ℕ) (conjunction : Bool) (C : Circuit) (base : ℕ) :
    List ℕ → Circuit × ℕ
  | [] => (C,base)
  | i :: rest => foldBinary n conjunction (appendBinary conjunction C base i) (nextWire n C) rest

private theorem fold_values (conjunction : Bool) (indices : List ℕ) (a b : ℕ → Bool)
    (same : ∀ i ∈ indices, a i = b i) (base : Bool) :
    indices.foldl (fun acc i => binaryValue conjunction acc (a i)) base =
      indices.foldl (fun acc i => binaryValue conjunction acc (b i)) base := by
  induction indices generalizing base with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons,same i (List.mem_cons_self ..)]
    exact ih (fun j hj => same j (List.mem_cons_of_mem _ hj)) _

theorem foldBinary_spec (n : ℕ) (conjunction : Bool) (C : Circuit) (base : ℕ)
    (indices : List ℕ) (basis : FanInTwo C) (reads : ReadsBack n C)
    (baseValid : base < nextWire n C) (valid : ∀ i ∈ indices, i < nextWire n C) :
    let result := foldBinary n conjunction C base indices
    FanInTwo result.1 ∧ ReadsBack n result.1 ∧ result.2 < nextWire n result.1 ∧
      result.1.size = C.size + indices.length ∧ notCount result.1 = notCount C ∧
      ∀ (x : List Bool), x.length = n →
        (∀ i < nextWire n C, value result.1 x i = value C x i) ∧
        value result.1 x result.2 =
          indices.foldl (fun acc i => binaryValue conjunction acc (value C x i)) (value C x base) := by
  induction indices generalizing C base with
  | nil => exact ⟨basis,reads,baseValid,by simp [foldBinary],rfl,fun _ _ => ⟨fun _ _ => rfl,rfl⟩⟩
  | cons i rest ih =>
    let D := appendBinary conjunction C base i
    have iValid := valid i (List.mem_cons_self ..)
    have size : D.size = C.size+1 := by cases conjunction <;> simp [D,appendBinary]
    have nots : notCount D = notCount C := by cases conjunction <;> simp [D,appendBinary]
    have growth : nextWire n D = nextWire n C+1 := by simp [nextWire,size,Nat.add_assoc]
    have forms : FanInTwo D := by
      cases conjunction
      · exact appendOr_fanInTwo basis
      · exact appendAnd_fanInTwo basis
    have previous : ReadsBack n D := by
      cases conjunction
      · exact appendOr_readsBack reads baseValid iValid
      · exact appendAnd_readsBack reads baseValid iValid
    have persist (x : List Bool) (length : x.length = n) (j : ℕ) (earlier : j < nextWire n C) :
        value D x j = value C x j := by
      rw [← length] at earlier
      cases conjunction
      · exact appendGate_old (g := ⟨.or,[base,i]⟩) earlier
      · exact appendGate_old (g := ⟨.and,[base,i]⟩) earlier
    have evaluated (x : List Bool) (length : x.length = n) :
        value D x (nextWire n C) = binaryValue conjunction (value C x base) (value C x i) := by
      rw [← length]
      cases conjunction
      · exact appendOr_new C x base i
      · exact appendAnd_new C x base i
    obtain ⟨hasBasis,hasReads,output,finalSize,finalNot,wires⟩ :=
      ih D (nextWire n C) forms previous (by rw [growth]; omega)
        (fun j hj => (valid j (List.mem_cons_of_mem _ hj)).trans (by rw [growth]; omega))
    refine ⟨hasBasis,hasReads,output,?_,finalNot.trans nots,?_⟩
    · change (foldBinary n conjunction D (nextWire n C) rest).1.size = C.size + (i :: rest).length
      rw [finalSize,size,List.length_cons]
      omega
    · intro x length
      obtain ⟨old,current⟩ := wires x length
      refine ⟨fun j hj => (old j (hj.trans (by rw [growth]; omega))).trans (persist x length j hj),?_⟩
      change value (foldBinary n conjunction D (nextWire n C) rest).1 x
        (foldBinary n conjunction D (nextWire n C) rest).2 =
        (i :: rest).foldl (fun acc j => binaryValue conjunction acc (value C x j)) (value C x base)
      rw [List.foldl_cons,current,evaluated x length]
      exact fold_values conjunction rest (value D x) (value C x)
        (fun j hj => persist x length j (valid j (List.mem_cons_of_mem _ hj))) _

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

def withConstants {n : ℕ} (x : Input n) : List Bool := List.ofFn x ++ [false,true]

@[local simp] theorem withConstants_length {n : ℕ} (x : Input n) :
    (withConstants x).length = n+2 := by simp [withConstants]

theorem input_value {n : ℕ} (C : Circuit) (x : Input n) (i : Fin n) :
    value C (withConstants x) i.val = x i := by
  rw [value_input C (withConstants x) (by rw [withConstants_length]; omega)]
  have inside : i.val < (List.ofFn x).length := by simpa using i.isLt
  simp only [withConstants,List.getD_eq_getElem?_getD,List.getElem?_append_left inside]
  simp [List.getElem?_ofFn,i.isLt]

theorem false_value {n : ℕ} (C : Circuit) (x : Input n) :
    value C (withConstants x) n = false := by
  rw [value_input C (withConstants x) (by rw [withConstants_length]; omega)]
  simp [withConstants,List.getD_eq_getElem?_getD]

theorem true_value {n : ℕ} (C : Circuit) (x : Input n) :
    value C (withConstants x) (n+1) = true := by
  rw [value_input C (withConstants x) (by rw [withConstants_length]; omega)]
  have outside : (List.ofFn x).length ≤ n+1 := by simp
  simp [withConstants,List.getD_eq_getElem?_getD,List.getElem?_append_right outside]

def coneIndices {n : ℕ} (u : Input n) : List ℕ :=
  ((List.finRange n).filter u).map (fun i => i.val)

theorem coneIndices_length {n : ℕ} (u : Input n) : (coneIndices u).length ≤ n := by
  simpa [coneIndices] using List.length_filter_le (p := u) (l := List.finRange n)

private theorem fold_and_true (inputs : List ℕ) (bits : ℕ → Bool) (base : Bool) :
    inputs.foldl (fun b i => b && bits i) base = true ↔
      base = true ∧ ∀ i ∈ inputs, bits i = true := by
  induction inputs generalizing base with
  | nil => simp
  | cons i rest ih =>
    simp only [List.foldl_cons,ih,Bool.and_eq_true,List.mem_cons,forall_eq_or_imp,and_assoc]

def emitCone {n : ℕ} (C : Circuit) (u : Input n) : Circuit × ℕ :=
  foldBinary (n+2) true C (n+1) (coneIndices u)

theorem emitCone_spec {n : ℕ} (C : Circuit) (u : Input n)
    (basis : FanInTwo C) (reads : ReadsBack (n+2) C) :
    let result := emitCone C u
    FanInTwo result.1 ∧ ReadsBack (n+2) result.1 ∧ result.2 < nextWire (n+2) result.1 ∧
      C.size ≤ result.1.size ∧ result.1.size ≤ C.size+n ∧ notCount result.1 = notCount C ∧
      (∀ x : Input n, ∀ i < nextWire (n+2) C,
        value result.1 (withConstants x) i = value C (withConstants x) i) ∧
      ∀ x : Input n, value result.1 (withConstants x) result.2 = true ↔ u ≤ x := by
  have validBase : n+1 < nextWire (n+2) C := by unfold nextWire; omega
  have valid : ∀ i ∈ coneIndices u, i < nextWire (n+2) C := by
    intro i hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    unfold nextWire
    omega
  obtain ⟨newBasis,newReads,output,size,neg,sem⟩ :=
    foldBinary_spec (n+2) true C (n+1) (coneIndices u) basis reads validBase valid
  refine ⟨newBasis,newReads,output,(Nat.le_add_right _ _).trans size.ge,size.le.trans
    (Nat.add_le_add_left (coneIndices_length u) _),neg,?_,?_⟩
  · intro x i hi
    exact (sem (withConstants x) (withConstants_length x)).1 i hi
  · intro x
    have evaluated := (sem (withConstants x) (withConstants_length x)).2
    change value (foldBinary (n+2) true C (n+1) (coneIndices u)).1 (withConstants x)
        (foldBinary (n+2) true C (n+1) (coneIndices u)).2 = true ↔ u ≤ x
    rw [evaluated,true_value]
    simp only [binaryValue,ite_true,fold_and_true,true_and]
    rw [cone_iff]
    constructor
    · intro every i active
      have mem : i.val ∈ coneIndices u := List.mem_map.mpr
        ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,active⟩,rfl⟩
      exact (input_value C x i).symm.trans (every i.val mem)
    · intro above i mem
      obtain ⟨j,selected,rfl⟩ := List.mem_map.mp mem
      exact (input_value C x j).trans (above j (List.mem_filter.mp selected).2)

def emitCones {n : ℕ} (C : Circuit) : List (Input n) → Circuit × List ℕ
  | [] => (C,[])
  | u :: rest =>
    let first := emitCone C u
    let later := emitCones first.1 rest
    (later.1,first.2 :: later.2)

theorem emitCones_spec {n : ℕ} (C : Circuit) (words : List (Input n))
    (basis : FanInTwo C) (reads : ReadsBack (n+2) C) :
    let result := emitCones C words
    FanInTwo result.1 ∧ ReadsBack (n+2) result.1 ∧ C.size ≤ result.1.size ∧
      result.1.size ≤ C.size+n*words.length ∧ notCount result.1 = notCount C ∧
      (∀ x : Input n, ∀ i < nextWire (n+2) C,
        value result.1 (withConstants x) i = value C (withConstants x) i) ∧
      List.Forall₂ (fun u i => i < nextWire (n+2) result.1 ∧
        ∀ x : Input n, value result.1 (withConstants x) i = true ↔ u ≤ x) words result.2 := by
  induction words generalizing C with
  | nil => exact ⟨basis,reads,le_rfl,by simp [emitCones],rfl,fun _ _ _ => rfl,.nil⟩
  | cons u rest ih =>
    let first := emitCone C u
    let later := emitCones first.1 rest
    obtain ⟨headBasis,headReads,headWire,growth,headCost,headNot,headOld,headValue⟩ :=
      emitCone_spec C u basis reads
    obtain ⟨tailBasis,tailReads,tailGrowth,tailCost,tailNot,tailOld,tailValues⟩ :=
      ih first.1 headBasis headReads
    have headValid : first.2 < nextWire (n+2) later.1 := by
      exact headWire.trans_le (Nat.add_le_add_left tailGrowth (n+2))
    refine ⟨tailBasis,tailReads,growth.trans tailGrowth,?_,tailNot.trans headNot,?_,?_⟩
    · change later.1.size ≤ C.size + n * (u :: rest).length
      rw [List.length_cons,Nat.mul_succ]
      change later.1.size ≤ first.1.size + n*rest.length at tailCost
      change first.1.size ≤ C.size+n at headCost
      omega
    · intro x i hi
      have through : i < nextWire (n+2) first.1 :=
        hi.trans_le (Nat.add_le_add_left growth (n+2))
      exact (tailOld x i through).trans (headOld x i hi)
    · refine .cons ⟨headValid,?_⟩ tailValues
      intro x
      change value later.1 (withConstants x) first.2 = true ↔ u ≤ x
      rw [tailOld x first.2 headWire]
      exact headValue x

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

def appendGates (C : Circuit) (gates : List Gate) : Circuit := ⟨C.gates ++ gates, C.output⟩

def appendFamily {k : Nat} (C : Circuit) (gate : Fin k → Gate) : Circuit :=
  appendGates C (List.ofFn gate)

private theorem appendGates_cons (C : Circuit) (g : Gate) (rest : List Gate) :
    appendGates C (g :: rest) = appendGates (appendGate C g) rest := by
  simp [appendGates,appendGate,List.append_assoc]

theorem appendGates_prefix (C : Circuit) (gates : List Gate) : C.gates <+: (appendGates C gates).gates :=
  ⟨gates,rfl⟩

@[local simp] theorem appendGates_size (C : Circuit) (gates : List Gate) :
    (appendGates C gates).size = C.size + gates.length := by
  simp [appendGates,Circuit.size]

@[local simp] theorem appendGates_nextWire (n : Nat) (C : Circuit) (gates : List Gate) :
    nextWire n (appendGates C gates) = nextWire n C + gates.length := by
  simp [nextWire,Nat.add_assoc]

@[local simp] theorem appendGates_output (C : Circuit) (gates : List Gate) :
    (appendGates C gates).output = C.output := rfl

theorem appendGates_notCount (C : Circuit) (gates : List Gate) :
    notCount (appendGates C gates) =
      notCount C + (gates.filter fun g => @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op .not)).length := by
  simp [notCount,appendGates]

theorem appendGates_notCount_eq {C : Circuit} {gates : List Gate}
    (noNot : ∀ g ∈ gates, g.op ≠ .not) : notCount (appendGates C gates) = notCount C := by
  have empty : (gates.filter fun g => @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op .not)) = [] :=
    List.filter_eq_nil_iff.mpr fun g member => by simp [noNot g member]
  simp [appendGates_notCount,empty]

private abbrev GateShape (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem appendGates_fanInTwo {C : Circuit} {gates : List Gate} (basis : FanInTwo C)
    (shape : ∀ g ∈ gates, GateShape g) : FanInTwo (appendGates C gates) := by
  intro g member
  rcases List.mem_append.mp member with old | added
  · exact basis g old
  · exact shape g added

theorem appendGates_readsBack {n : Nat} {C : Circuit} {gates : List Gate} (valid : ReadsBack n C)
    (reads : ∀ g ∈ gates, ∀ i ∈ g.inputs, i < nextWire n C) : ReadsBack n (appendGates C gates) := by
  induction gates generalizing C with
  | nil => simpa [appendGates] using valid
  | cons g rest ih =>
    rw [appendGates_cons]
    have fits : ∀ i ∈ g.inputs, i < nextWire n C := reads g (List.mem_cons_self ..)
    apply ih (appendGate_readsBack valid fits)
    intro h member i input
    exact Nat.lt_of_lt_of_le (reads h (List.mem_cons_of_mem _ member) i input)
      (nextWire_le_of_prefix (appendGate_prefix C g))

theorem appendGates_old {C : Circuit} {gates : List Gate} {x : List Bool} {i : Nat}
    (valid : i < nextWire x.length C) : value (appendGates C gates) x i = value C x i :=
  value_of_prefix (appendGates_prefix C gates) valid

private def readGate (C : Circuit) (x : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map (value C x))

private theorem appendGates_wires {C : Circuit} {gates : List Gate} {x : List Bool}
    (reads : ∀ g ∈ gates, ∀ i ∈ g.inputs, i < nextWire x.length C) :
    (appendGates C gates).wires x = C.wires x ++ gates.map (readGate C x) := by
  induction gates generalizing C with
  | nil => simp [appendGates]
  | cons g rest ih =>
    have restReads : ∀ h ∈ rest, ∀ i ∈ h.inputs, i < nextWire x.length (appendGate C g) :=
      fun h member i input => Nat.lt_of_lt_of_le (reads h (List.mem_cons_of_mem _ member) i input)
        (nextWire_le_of_prefix (appendGate_prefix C g))
    have tail : rest.map (readGate (appendGate C g) x) = rest.map (readGate C x) := by
      apply List.map_congr_left
      intro h member
      unfold readGate
      apply congrArg h.op.eval
      apply List.map_congr_left
      intro i input
      exact appendGate_old (g := g) (reads h (List.mem_cons_of_mem _ member) i input)
    rw [appendGates_cons,ih restReads,tail,appendGate_wires]
    simp [List.append_assoc,readGate]

theorem appendGates_new {C : Circuit} {gates : List Gate} {x : List Bool}
    (reads : ∀ g ∈ gates, ∀ i ∈ g.inputs, i < nextWire x.length C) (j : Fin gates.length) :
    value (appendGates C gates) x (nextWire x.length C + j.val) =
      gates[j].op.eval (gates[j].inputs.map (value C x)) := by
  change ((appendGates C gates).wires x).getD (nextWire x.length C + j.val) false = _
  rw [appendGates_wires (x := x) reads]
  have within : (C.wires x).length ≤ nextWire x.length C + j.val := by rw [wires_length]; omega
  have index : nextWire x.length C + j.val - nextWire x.length C = j.val := by omega
  rw [List.getD_append_right _ _ _ _ within,wires_length,index]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j.isLt,readGate]

theorem appendFamily_prefix {k : Nat} (C : Circuit) (gate : Fin k → Gate) :
    C.gates <+: (appendFamily C gate).gates := appendGates_prefix C _

@[local simp] theorem appendFamily_size {k : Nat} (C : Circuit) (gate : Fin k → Gate) :
    (appendFamily C gate).size = C.size + k := by simp [appendFamily]

@[local simp] theorem appendFamily_nextWire {k : Nat} (n : Nat) (C : Circuit) (gate : Fin k → Gate) :
    nextWire n (appendFamily C gate) = nextWire n C + k := by simp [appendFamily]

@[local simp] theorem appendFamily_output {k : Nat} (C : Circuit) (gate : Fin k → Gate) :
    (appendFamily C gate).output = C.output := rfl

theorem appendFamily_notCount {k : Nat} (C : Circuit) (gate : Fin k → Gate) :
    notCount (appendFamily C gate) = notCount C +
      ((List.ofFn gate).filter fun g => @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op .not)).length :=
  appendGates_notCount C _

theorem appendFamily_notCount_eq {k : Nat} {C : Circuit} {gate : Fin k → Gate}
    (noNot : ∀ j, (gate j).op ≠ .not) : notCount (appendFamily C gate) = notCount C := by
  apply appendGates_notCount_eq
  intro g member
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
  exact noNot j

theorem appendFamily_fanInTwo {k : Nat} {C : Circuit} {gate : Fin k → Gate} (basis : FanInTwo C)
    (shape : ∀ j, GateShape (gate j)) : FanInTwo (appendFamily C gate) := by
  apply appendGates_fanInTwo basis
  intro g member
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
  exact shape j

theorem appendFamily_readsBack {k n : Nat} {C : Circuit} {gate : Fin k → Gate}
    (valid : ReadsBack n C) (reads : ∀ j i, i ∈ (gate j).inputs → i < nextWire n C) :
    ReadsBack n (appendFamily C gate) := by
  apply appendGates_readsBack valid
  intro g member
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
  exact reads j

theorem appendFamily_old {k : Nat} {C : Circuit} {gate : Fin k → Gate} {x : List Bool} {i : Nat}
    (valid : i < nextWire x.length C) : value (appendFamily C gate) x i = value C x i :=
  appendGates_old valid

theorem appendFamily_new {k : Nat} {C : Circuit} {gate : Fin k → Gate} {x : List Bool}
    (reads : ∀ j i, i ∈ (gate j).inputs → i < nextWire x.length C) (j : Fin k) :
    value (appendFamily C gate) x (nextWire x.length C + j.val) =
      (gate j).op.eval ((gate j).inputs.map (value C x)) := by
  have readsList : ∀ g ∈ List.ofFn gate, ∀ i ∈ g.inputs, i < nextWire x.length C := by
    intro g member
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp member
    exact reads t
  let t : Fin (List.ofFn gate).length := ⟨j.val,by simpa using j.isLt⟩
  simpa [appendFamily,t] using appendGates_new readsList t

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

private theorem appendBinary_prefix (conjunction : Bool) (C : Circuit) (a b : ℕ) :
    C.gates <+: (appendBinary conjunction C a b).gates := by
  cases conjunction
  · exact appendGate_prefix C ⟨.or,[a,b]⟩
  · exact appendGate_prefix C ⟨.and,[a,b]⟩

theorem foldBinary_prefix (n : ℕ) (conjunction : Bool) (C : Circuit) (base : ℕ) (indices : List ℕ) :
    C.gates <+: (foldBinary n conjunction C base indices).1.gates := by
  induction indices generalizing C base with
  | nil => exact List.prefix_refl _
  | cons i rest ih =>
    exact (appendBinary_prefix conjunction C base i).trans (ih _ _)

theorem foldBinary_size_exact (n : ℕ) (conjunction : Bool) (C : Circuit) (base : ℕ)
    (indices : List ℕ) : (foldBinary n conjunction C base indices).1.size = C.size + indices.length := by
  induction indices generalizing C base with
  | nil => simp [foldBinary]
  | cons i rest ih =>
    have step : (appendBinary conjunction C base i).size = C.size + 1 := by
      cases conjunction <;> simp [appendBinary]
    rw [foldBinary,ih,step,List.length_cons]
    omega

theorem emitCone_prefix {n : ℕ} (C : Circuit) (u : Input n) :
    C.gates <+: (emitCone C u).1.gates := foldBinary_prefix _ _ _ _ _

theorem emitCone_size_exact {n : ℕ} (C : Circuit) (u : Input n) :
    (emitCone C u).1.size = C.size + (coneIndices u).length := foldBinary_size_exact _ _ _ _ _

theorem emitCones_prefix {n : ℕ} (C : Circuit) (words : List (Input n)) :
    C.gates <+: (emitCones C words).1.gates := by
  induction words generalizing C with
  | nil => exact List.prefix_refl _
  | cons u rest ih => exact (emitCone_prefix C u).trans (ih (emitCone C u).1)

theorem emitCones_size_exact {n : ℕ} (C : Circuit) (words : List (Input n)) :
    (emitCones C words).1.size = C.size + (words.map (fun u => (coneIndices u).length)).sum := by
  induction words generalizing C with
  | nil => simp [emitCones]
  | cons u rest ih =>
    change (emitCones (emitCone C u).1 rest).1.size = C.size + _
    rw [ih,emitCone_size_exact,List.map_cons,List.sum_cons]
    omega

theorem supportConeTable {n m : ℕ} (P N : Input n → Fin m → Prop) (C : Circuit)
    (basis : FanInTwo C) (reads : ReadsBack (n+2) C) :
    ∃ (D : Circuit) (wire : {u : Input n // u ∈ support P N} → ℕ),
      C.gates <+: D.gates ∧ FanInTwo D ∧ ReadsBack (n+2) D ∧
      D.size ≤ C.size + n*(support P N).card ∧ notCount D = notCount C ∧
      ∀ u, wire u < nextWire (n+2) D ∧
        ∀ x : Input n, value D (withConstants x) (wire u) = true ↔ u.val ≤ x := by
  classical
  let words := (support P N).toList
  let result := emitCones C words
  obtain ⟨newBasis,newReads,_,cost,neg,_,paired⟩ := emitCones_spec C words basis reads
  have available (u : {u : Input n // u ∈ support P N}) :
      ∃ i, i < nextWire (n+2) result.1 ∧
        ∀ x : Input n, value result.1 (withConstants x) i = true ↔ u.val ≤ x := by
    have member : u.val ∈ words := Finset.mem_toList.mpr u.property
    obtain ⟨j,point⟩ := List.mem_iff_get.mp member
    let k : Fin result.2.length := ⟨j.val,by rw [← paired.length_eq]; exact j.isLt⟩
    refine ⟨result.2.get k,?_⟩
    have atIndex := paired.get j.isLt k.isLt
    change result.2.get k < nextWire (n+2) result.1 ∧
      (∀ x : Input n, value result.1 (withConstants x) (result.2.get k) = true ↔ words.get j ≤ x) at atIndex
    simpa only [point] using atIndex
  refine ⟨result.1,fun u => (available u).choose,emitCones_prefix C words,newBasis,newReads,?_,neg,?_⟩
  · simpa only [words,Finset.length_toList] using cost
  · intro u
    exact (available u).choose_spec

theorem supportConeTable_total {n m : ℕ} (P N : Input n → Fin m → Prop) (C : Circuit)
    (basis : FanInTwo C) (reads : ReadsBack (n+2) C) :
    ∃ (D : Circuit) (wire : Input n → ℕ), C.gates <+: D.gates ∧ FanInTwo D ∧ ReadsBack (n+2) D ∧
      D.size ≤ C.size + n*(support P N).card ∧ notCount D = notCount C ∧
      (∀ u ∈ support P N, wire u < nextWire (n+2) D ∧
        ∀ x : Input n, value D (withConstants x) (wire u) = true ↔ u ≤ x) ∧
      ∀ u ∉ support P N, wire u = n := by
  classical
  obtain ⟨D,w,extension,newBasis,newReads,cost,neg,semantic⟩ := supportConeTable P N C basis reads
  let wire (u : Input n) : ℕ := if h : u ∈ support P N then w ⟨u,h⟩ else n
  refine ⟨D,wire,extension,newBasis,newReads,cost,neg,?_,?_⟩
  · intro u member
    simpa [wire,member] using semantic ⟨u,member⟩
  · intro u absent
    simp [wire,absent]

theorem supportConeTable_empty {n m : ℕ} (P N : Input n → Fin m → Prop) :
    ∃ (D : Circuit) (wire : Input n → ℕ), FanInTwo D ∧ ReadsBack (n+2) D ∧
      D.size ≤ n*(support P N).card ∧ notCount D = 0 ∧
      (∀ u ∈ support P N, wire u < nextWire (n+2) D ∧
        ∀ x : Input n, value D (withConstants x) (wire u) = true ↔ u ≤ x) ∧
      ∀ u ∉ support P N, wire u = n := by
  obtain ⟨D,w,_,basis,reads,cost,neg,semantic,defaultWire⟩ :=
    supportConeTable_total P N emptyCircuit emptyCircuit_fanInTwo (emptyCircuit_readsBack (n+2))
  exact ⟨D,w,basis,reads,by simpa using cost,by simpa using neg,semantic,defaultWire⟩

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

private theorem fold_or_true (indices : List ℕ) (bits : ℕ → Bool) (base : Bool) :
    indices.foldl (fun b i => b || bits i) base = true ↔
      base = true ∨ ∃ i ∈ indices, bits i = true := by
  induction indices generalizing base with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons,ih,Bool.or_eq_true_iff]
    constructor
    · rintro ((on | on) | ⟨j,mem,on⟩)
      · exact Or.inl on
      · exact Or.inr ⟨i,List.mem_cons_self ..,on⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem _ mem,on⟩
    · rintro (on | ⟨j,mem,on⟩)
      · exact Or.inl (Or.inl on)
      · rcases List.mem_cons.mp mem with rfl | restMem
        · exact Or.inl (Or.inr on)
        · exact Or.inr ⟨j,restMem,on⟩

theorem append_or_rows {n k : ℕ} (C : Circuit) (rows : Fin k → List ℕ)
    (basis : FanInTwo C) (reads : ReadsBack (n+2) C)
    (rowValid : ∀ i a, a ∈ rows i → a < nextWire (n+2) C) :
    ∃ (D : Circuit) (out : Fin k → ℕ), FanInTwo D ∧ ReadsBack (n+2) D ∧ C.gates <+: D.gates ∧
      notCount D = notCount C ∧ D.size = C.size + (∑ i : Fin k, (rows i).length) ∧
      (∀ i, out i < nextWire (n+2) D) ∧
      ∀ (x : Input n) i, value D (withConstants x) (out i) = true ↔
        ∃ a ∈ rows i, value C (withConstants x) a = true := by
  induction k generalizing C with
  | zero =>
    exact ⟨C,Fin.elim0,basis,reads,List.prefix_rfl,rfl,by simp,fun i => Fin.elim0 i,
      fun _ i => Fin.elim0 i⟩
  | succ k ih =>
    let first := foldBinary (n+2) false C n (rows 0)
    have zeroLive : n < nextWire (n+2) C := by unfold nextWire; omega
    obtain ⟨hBasis,hReads,hLive,hSize,hNot,hEval⟩ :=
      foldBinary_spec (n+2) false C n (rows 0) basis reads zeroLive (rowValid 0)
    have firstPrefix : C.gates <+: first.1.gates := by
      unfold first
      apply foldBinary_prefix
    have tailValid (i : Fin k) (a : ℕ) (ha : a ∈ rows i.succ) :
        a < nextWire (n+2) first.1 :=
      (rowValid i.succ a ha).trans_le (nextWire_le_of_prefix firstPrefix)
    obtain ⟨D,tail,dBasis,dReads,dPrefix,dNot,dSize,dLive,dEval⟩ :=
      ih first.1 (fun i => rows i.succ) hBasis hReads tailValid
    let out : Fin (k+1) → ℕ := Fin.cases first.2 tail
    refine ⟨D,out,dBasis,dReads,firstPrefix.trans dPrefix,dNot.trans hNot,?_,?_,?_⟩
    · rw [dSize,Fin.sum_univ_succ]
      change first.1.size = C.size + (rows 0).length at hSize
      rw [hSize,Nat.add_assoc]
    · intro i
      refine Fin.cases ?_ (fun j => dLive j) i
      exact hLive.trans_le (nextWire_le_of_prefix dPrefix)
    · intro x i
      refine Fin.cases ?_ (fun j => ?_) i
      · change value D (withConstants x) first.2 = true ↔ _
        have live : first.2 < nextWire (withConstants x).length first.1 := by
          simpa only [withConstants_length] using hLive
        rw [value_of_prefix dPrefix live]
        change value (foldBinary (n+2) false C n (rows 0)).1 (withConstants x)
          (foldBinary (n+2) false C n (rows 0)).2 = true ↔ _
        rw [(hEval (withConstants x) (withConstants_length x)).2,false_value]
        simp only [binaryValue,Bool.false_eq_true,ite_false,fold_or_true,false_or]
      · change value D (withConstants x) (tail j) = true ↔ _
        rw [dEval x j]
        constructor <;> rintro ⟨a,mem,on⟩
        · exact ⟨a,mem,((hEval (withConstants x) (withConstants_length x)).1 a
            (rowValid j.succ a mem)).symm.trans on⟩
        · exact ⟨a,mem,((hEval (withConstants x) (withConstants_length x)).1 a
            (rowValid j.succ a mem)).trans on⟩

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

private theorem value_prefix_input {n : ℕ} {C D : Circuit}
    (extension : C.gates <+: D.gates) (x : Input n) {i : ℕ} (live : i < nextWire (n+2) C) :
    value D (withConstants x) i = value C (withConstants x) i :=
  value_of_prefix extension (by simpa only [withConstants_length] using live)

theorem append_suffix_or {n k : ℕ} (C : Circuit) (bucket : Fin k → ℕ)
    (basis : FanInTwo C) (reads : ReadsBack (n+2) C) (live : ∀ i, bucket i < nextWire (n+2) C) :
    ∃ (D : Circuit) (out : Fin k → ℕ), FanInTwo D ∧ ReadsBack (n+2) D ∧ C.gates <+: D.gates ∧
      notCount D = notCount C ∧ D.size = C.size+k ∧ (∀ i, out i < nextWire (n+2) D) ∧
      ∀ (x : Input n) i, value D (withConstants x) (out i) = true ↔
        ∃ j : Fin k, i ≤ j ∧ value C (withConstants x) (bucket j) = true := by
  induction k generalizing C with
  | zero => exact ⟨C,Fin.elim0,basis,reads,List.prefix_rfl,rfl,by simp,fun i => Fin.elim0 i,
      fun _ i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨B,tail,bBasis,bReads,bPrefix,bNot,bSize,bLive,bEval⟩ :=
      ih C (fun j => bucket j.succ) basis reads (fun j => live j.succ)
    let lower := if reaches : 0 < k then tail ⟨0,reaches⟩ else n
    have lowerLive : lower < nextWire (n+2) B := by
      unfold lower
      split
      · exact bLive _
      · unfold nextWire
        omega
    have lowerEval (x : Input n) : value B (withConstants x) lower = true ↔
        ∃ j : Fin k, value C (withConstants x) (bucket j.succ) = true := by
      unfold lower
      split
      · rename_i positive
        rw [bEval x ⟨0,positive⟩]
        constructor
        · rintro ⟨j,_,on⟩
          exact ⟨j,on⟩
        · rintro ⟨j,on⟩
          exact ⟨j,show (0 : ℕ) ≤ j.val from Nat.zero_le _,on⟩
      · rename_i empty
        rw [false_value]
        constructor
        · intro impossible
          contradiction
        · rintro ⟨j,_⟩
          exact (empty (Nat.zero_lt_of_lt j.isLt)).elim
    let D := appendOr B (bucket 0) lower
    let out : Fin (k+1) → ℕ := Fin.cases (nextWire (n+2) B) tail
    have headLive := (live 0).trans_le (nextWire_le_of_prefix bPrefix)
    have lastPrefix : B.gates <+: D.gates := appendGate_prefix _ _
    have wireGrowth : nextWire (n+2) D = nextWire (n+2) B + 1 := nextWire_appendGate _ _ _
    refine ⟨D,out,appendOr_fanInTwo bBasis,appendOr_readsBack bReads headLive lowerLive,
      bPrefix.trans lastPrefix,(appendOr_notCount _ _ _).trans bNot,?_,?_,?_⟩
    · change (appendOr B (bucket 0) lower).size = C.size + (k+1)
      rw [appendOr_size,bSize,Nat.add_assoc]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change nextWire (n+2) B < nextWire (n+2) D
        omega
      · exact (bLive j).trans_le (nextWire_le_of_prefix lastPrefix)
    · intro x i
      refine Fin.cases ?_ (fun j => ?_) i
      · change value D (withConstants x) (nextWire (n+2) B) = true ↔
          ∃ j : Fin (k+1), 0 ≤ j ∧ value C (withConstants x) (bucket j) = true
        have evaluated := appendOr_new B (withConstants x) (bucket 0) lower
        simp only [withConstants_length] at evaluated
        rw [show value D (withConstants x) (nextWire (n+2) B) = _ from evaluated,
          Bool.or_eq_true_iff,value_prefix_input bPrefix x (live 0),lowerEval x]
        constructor
        · rintro (head | ⟨j,tailOn⟩)
          · exact ⟨0,le_rfl,head⟩
          · exact ⟨j.succ,show (0 : ℕ) ≤ j.succ.val from Nat.zero_le _,tailOn⟩
        · rintro ⟨j,_,on⟩
          refine Fin.cases ?_ (fun q => ?_) j on
          · exact Or.inl
          · intro tailOn
            exact Or.inr ⟨q,tailOn⟩
      · change value D (withConstants x) (tail j) = true ↔ _
        rw [value_prefix_input lastPrefix x (bLive j),bEval x j]
        constructor
        · rintro ⟨i,order,on⟩
          exact ⟨i.succ,Fin.succ_le_succ_iff.mpr order,on⟩
        · rintro ⟨i,order,on⟩
          refine Fin.cases ?_ (fun q => ?_) i order on
          · intro incompatible _
            change j.val+1 ≤ 0 at incompatible
            omega
          · intro comparable active
            exact ⟨q,Fin.succ_le_succ_iff.mp comparable,active⟩

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

private noncomputable def bucketRows {n m : ℕ} (P N : Input n → Fin m → Prop) (d : ℕ)
    (cone : Input n → ℕ) (i : Fin d) : List ℕ :=
  (rankBucket P N d (i.val+1)).toList.map cone

private theorem positive_bucket_cost {n m : ℕ} (P N : Input n → Fin m → Prop) (d : ℕ)
    (cone : Input n → ℕ) :
    (∑ i : Fin d, (bucketRows P N d cone i).length) ≤ (support P N).card := by
  have total : (∑ i : Fin (d+1), (rankBucket P N d i.val).card) = (support P N).card :=
    (Fin.sum_univ_eq_sum_range (fun k => (rankBucket P N d k).card) (d+1)).trans (rank_bucket_count P N d)
  rw [Fin.sum_univ_succ] at total
  have bound : (∑ i : Fin d, (rankBucket P N d (i.val+1)).card) ≤ (support P N).card :=
    (Nat.le_add_left _ _).trans total.le
  simpa [bucketRows] using bound

theorem append_thresholds {n m : ℕ} (P N : Input n → Fin m → Prop) (d : ℕ) (C : Circuit)
    (cone : Input n → ℕ) (basis : FanInTwo C) (reads : ReadsBack (n+2) C)
    (coneLive : ∀ u ∈ support P N, cone u < nextWire (n+2) C)
    (coneValue : ∀ u ∈ support P N, ∀ x : Input n,
      value C (withConstants x) (cone u) = true ↔ u ≤ x) :
    ∃ (D : Circuit) (out : Fin d → ℕ), FanInTwo D ∧ ReadsBack (n+2) D ∧ C.gates <+: D.gates ∧
      notCount D = notCount C ∧ D.size ≤ C.size+(support P N).card+d ∧
      (∀ i, out i < nextWire (n+2) D) ∧
      ∀ (x : Input n) i, value D (withConstants x) (out i) = true ↔ i.val+1 ≤ rank P N d x := by
  let rows := bucketRows P N d cone
  have liveRows (i : Fin d) (a : ℕ) (hm : a ∈ rows i) : a < nextWire (n+2) C := by
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hm
    exact coneLive u ((mem_rankBucket P N d (i.val+1) u).mp (Finset.mem_toList.mp mem)).1
  obtain ⟨B,bucket,bBasis,bReads,bPrefix,bNot,bSize,bLive,bEval⟩ :=
    append_or_rows C rows basis reads liveRows
  have bucketEval (x : Input n) (i : Fin d) :
      value B (withConstants x) (bucket i) = true ↔ ∃ u ∈ rankBucket P N d (i.val+1), u ≤ x := by
    rw [bEval x i]
    constructor
    · rintro ⟨a,found,on⟩
      obtain ⟨u,mem,rfl⟩ := List.mem_map.mp found
      have occurrence := Finset.mem_toList.mp mem
      have original := ((mem_rankBucket P N d (i.val+1) u).mp occurrence).1
      exact ⟨u,occurrence,(coneValue u original x).mp on⟩
    · rintro ⟨u,mem,ux⟩
      have original := ((mem_rankBucket P N d (i.val+1) u).mp mem).1
      exact ⟨cone u,List.mem_map.mpr ⟨u,Finset.mem_toList.mpr mem,rfl⟩,
        (coneValue u original x).mpr ux⟩
  obtain ⟨D,out,dBasis,dReads,dPrefix,dNot,dSize,dLive,dEval⟩ :=
    append_suffix_or B bucket bBasis bReads bLive
  refine ⟨D,out,dBasis,dReads,bPrefix.trans dPrefix,dNot.trans bNot,?_,dLive,?_⟩
  · have budget : (∑ i : Fin d, (rows i).length) ≤ (support P N).card :=
      positive_bucket_cost P N d cone
    rw [dSize,bSize]
    omega
  · intro x i
    rw [dEval x i,threshold_buckets P N d (by omega : 0 < i.val+1) x]
    constructor
    · rintro ⟨j,ij,on⟩
      have below : i.val ≤ j.val := ij
      obtain ⟨u,mem,ux⟩ := (bucketEval x j).mp on
      exact ⟨j.val+1,by omega,by omega,u,mem,ux⟩
    · rintro ⟨k,ik,kd,u,mem,ux⟩
      let j : Fin d := ⟨k-1,by omega⟩
      have level : j.val+1 = k := by dsimp [j]; omega
      refine ⟨j,show i.val ≤ j.val from by omega,(bucketEval x j).mpr ?_⟩
      rw [level]
      exact ⟨u,mem,ux⟩

theorem threshold_antitone {n m d : ℕ} {P N : Input n → Fin m → Prop} {D : Circuit}
    {out : Fin d → ℕ}
    (sem : ∀ (x : Input n) i, value D (withConstants x) (out i) = true ↔ i.val+1 ≤ rank P N d x)
    (x : Input n) : Antitone (fun i => value D (withConstants x) (out i)) := by
  intro i j ij
  change value D (withConstants x) (out j) ≤ value D (withConstants x) (out i)
  have below : i.val ≤ j.val := ij
  cases high : value D (withConstants x) (out j)
  · simp
  · have low : value D (withConstants x) (out i) = true :=
      (sem x i).mpr (by have reach := (sem x j).mp high; omega)
    rw [low]

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)
open Thermometer (half middle pivot lowerSource upperSource lowerSlot upperSlot
  lowerWord upperWord folded folded_antitone decoded decoded_lower decoded_pivot decoded_upper
  decoded_correct half_lt_pow)

private theorem old_value {n : ℕ} {C D : Circuit} (ext : C.gates <+: D.gates)
    {x : List Bool} (length : x.length = n) {w : ℕ} (live : w < nextWire n C) :
    value D x w = value C x w :=
  value_of_prefix ext (by simpa only [length] using live)

private theorem pair_reads {n : ℕ} {C : Circuit} {a b : ℕ}
    (la : a < nextWire n C) (lb : b < nextWire n C) :
    ∀ i ∈ [a,b], i < nextWire n C := by
  intro i member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact la
  · exact lb

private theorem family_value {k n : ℕ} {C : Circuit} {gate : Fin k → Gate}
    (reads : ∀ j i, i ∈ (gate j).inputs → i < nextWire n C)
    (x : List Bool) (length : x.length = n) (j : Fin k) :
    value (appendFamily C gate) x (nextWire n C + j.val) =
      (gate j).op.eval ((gate j).inputs.map (value C x)) := by
  have valid : ∀ a b, b ∈ (gate a).inputs → b < nextWire x.length C := by
    rw [length]
    exact reads
  simpa only [length] using appendFamily_new (C := C) (gate := gate) (x := x) valid j

set_option maxHeartbeats 1700000 in
private theorem fold_taps {X : Type*} (input : X → List Bool) {n d : ℕ}
    (length : ∀ x, (input x).length = n) (positive : 0 < d) {C : Circuit}
    (fan : FanInTwo C) (back : ReadsBack n C)
    (falseWire : ℕ) (falseLive : falseWire < nextWire n C)
    (falseValue : ∀ x, value C (input x) falseWire = false)
    (taps : Fin d → ℕ) (live : ∀ i, taps i < nextWire n C) :
    ∃ (D : Circuit) (pivotWire : ℕ) (wires : Fin (half d) → ℕ),
      C.gates <+: D.gates ∧ FanInTwo D ∧ ReadsBack n D ∧
      pivotWire < nextWire n D ∧ (∀ i, wires i < nextWire n D) ∧
      (∀ x, value D (input x) pivotWire = !value C (input x) (taps (pivot positive))) ∧
      (∀ x i, value D (input x) (wires i) =
        folded positive (fun j => value C (input x) (taps j)) i) ∧
      D.size = C.size + 1 + 2 * half d ∧ notCount D = notCount C + 1 := by
  let C0 := appendNot C (taps (pivot positive))
  let b := nextWire n C
  let low (i : Fin (half d)) := if i.val < middle d then taps (lowerSource i) else falseWire
  let ands (i : Fin (half d)) : Gate := ⟨.and,[b,low i]⟩
  let C1 := appendFamily C0 ands
  let mask (i : Fin (half d)) := nextWire n C0 + i.val
  let ors (i : Fin (half d)) : Gate := ⟨.or,[mask i,taps (upperSource positive i)]⟩
  let C2 := appendFamily C1 ors
  let output (i : Fin (half d)) := nextWire n C1 + i.val
  have e0 : C.gates <+: C0.gates := appendGate_prefix C _
  have e1 : C0.gates <+: C1.gates := appendFamily_prefix C0 ands
  have e2 : C1.gates <+: C2.gates := appendFamily_prefix C1 ors
  have e01 := e0.trans e1
  have e012 := e01.trans e2
  have bLive : b < nextWire n C0 := by
    simp [b,C0,appendNot]
  have lowLive (i : Fin (half d)) : low i < nextWire n C0 := by
    apply Nat.lt_of_lt_of_le _ (nextWire_le_of_prefix e0)
    unfold low
    split
    · exact live _
    · exact falseLive
  have andReads : ∀ j i, i ∈ (ands j).inputs → i < nextWire n C0 :=
    fun j => pair_reads bLive (lowLive j)
  have maskLive (i : Fin (half d)) : mask i < nextWire n C1 := by
    simpa only [mask,C1,appendFamily_nextWire,Nat.add_lt_add_iff_left] using i.isLt
  have orReads : ∀ j i, i ∈ (ors j).inputs → i < nextWire n C1 :=
    fun j => pair_reads (maskLive j) ((live _).trans_le (nextWire_le_of_prefix e01))
  have f0 : FanInTwo C0 := appendNot_fanInTwo fan
  have f1 : FanInTwo C1 := appendFamily_fanInTwo (gate := ands) f0 (by
    intro j
    change GateOp.and ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧
      ([b,low j] : List ℕ).length ≤ 2
    simp)
  have f2 : FanInTwo C2 := appendFamily_fanInTwo (gate := ors) f1 (by
    intro j
    change GateOp.or ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧
      ([mask j,taps (upperSource positive j)] : List ℕ).length ≤ 2
    simp)
  have r0 : ReadsBack n C0 := appendNot_readsBack back (live (pivot positive))
  have r1 : ReadsBack n C1 := appendFamily_readsBack r0 andReads
  have r2 : ReadsBack n C2 := appendFamily_readsBack r1 orReads
  have atPivot (x : X) : value C0 (input x) b = !value C (input x) (taps (pivot positive)) := by
    simpa only [C0,b,length x] using appendNot_new C (input x) (taps (pivot positive))
  have foldOn (x : X) (i : Fin (half d)) : value C2 (input x) (output i) =
      folded positive (fun j => value C (input x) (taps j)) i := by
    let w : Fin d → Bool := fun j => value C (input x) (taps j)
    have lowOn : value C0 (input x) (low i) = lowerWord w i := by
      by_cases before : i.val < middle d
      · simp only [low,lowerWord,ite_eq_left before]
        exact old_value e0 (length x) (live (lowerSource i))
      · simp only [low,lowerWord,ite_eq_right before]
        exact (old_value e0 (length x) falseLive).trans (falseValue x)
    have maskOn : value C1 (input x) (mask i) = (!w (pivot positive) && lowerWord w i) := by
      have eq := family_value (gate := ands) andReads (input x) (length x) i
      simpa [C1,mask,ands,GateOp.eval,atPivot x,lowOn,w] using eq
    have upperOn : value C1 (input x) (taps (upperSource positive i)) = upperWord positive w i :=
      old_value e01 (length x) (live (upperSource positive i))
    have eq := family_value (gate := ors) orReads (input x) (length x) i
    simpa [C2,output,ors,GateOp.eval,maskOn,upperOn,folded,w] using eq
  refine ⟨C2,b,output,e012,f2,r2,bLive.trans_le (nextWire_le_of_prefix (e1.trans e2)),
    ?_,?_,foldOn,?_,?_⟩
  · intro i
    simpa only [output,C2,appendFamily_nextWire,Nat.add_lt_add_iff_left] using i.isLt
  · intro x
    exact (old_value (e1.trans e2) (length x) bLive).trans (atPivot x)
  · dsimp only [C2,C1,C0]
    simp only [appendFamily_size,appendNot_size]
    omega
  · rw [show C2 = appendFamily C1 ors from rfl,
      appendFamily_notCount_eq (gate := ors) (by intro j; simp [ors]),
      show C1 = appendFamily C0 ands from rfl,
      appendFamily_notCount_eq (gate := ands) (by intro j; simp [ands])]
    simp [C0]

private def decoderGates {d : ℕ} (positive : 0 < d) (b falseWire : ℕ)
    (tail : Fin (half d) → ℕ) (i : Fin d) : Gate :=
  if before : i.val < middle d then ⟨.and,[b,tail (lowerSlot i before)]⟩
  else if eq : i.val = middle d then ⟨.or,[b,falseWire]⟩
  else ⟨.or,[b,tail (upperSlot positive i (by omega))]⟩

private theorem decoder_reads {n d : ℕ} (positive : 0 < d) {C : Circuit} {b f : ℕ}
    {tail : Fin (half d) → ℕ} (liveB : b < nextWire n C) (liveF : f < nextWire n C)
    (liveTail : ∀ j, tail j < nextWire n C) :
    ∀ j i, i ∈ (decoderGates positive b f tail j).inputs → i < nextWire n C := by
  intro j i member
  unfold decoderGates at member
  split at member
  · exact pair_reads liveB (liveTail _) i member
  · split at member
    · exact pair_reads liveB liveF i member
    · exact pair_reads liveB (liveTail _) i member

private theorem decoder_value {d : ℕ} (positive : 0 < d) (C : Circuit) (x : List Bool)
    (b f : ℕ) (tail : Fin (half d) → ℕ) (off : value C x f = false) (i : Fin d) :
    let g := decoderGates positive b f tail i
    g.op.eval (g.inputs.map (value C x)) =
      decoded positive (value C x b) (fun j => value C x (tail j)) i := by
  rcases lt_trichotomy i.val (middle d) with before | eq | after
  · rw [decoded_lower positive _ _ _ before]
    simp [decoderGates,before,GateOp.eval]
  · rw [decoded_pivot positive _ _ _ eq]
    simp [decoderGates,eq,off,GateOp.eval]
  · have lower : ¬ i.val < middle d := by omega
    have other : i.val ≠ middle d := by omega
    rw [decoded_upper positive _ _ _ after]
    simp [decoderGates,lower,other,GateOp.eval]

def InversionResult {X : Type*} (input : X → List Bool) (n r : ℕ)
    (C : Circuit) {d : ℕ} (taps : Fin d → ℕ) :=
  {data : Circuit × (Fin d → ℕ) × ℕ × ℕ //
    let D := data.1
    let output := data.2.1
    let binary := data.2.2.1
    let inversions := data.2.2.2
    (C.gates <+: D.gates ∧ FanInTwo D ∧ ReadsBack n D) ∧
    (∀ i, output i < nextWire n D) ∧
    (binary ≤ 4*d ∧ inversions ≤ r) ∧
    (D.size = C.size + binary + inversions ∧ notCount D = notCount C + inversions) ∧
    ∀ x i, value D (input x) (output i) = !value C (input x) (taps i)}

namespace InversionResult

variable {X : Type*} {input : X → List Bool} {n r d : ℕ}
  {C : Circuit} {taps : Fin d → ℕ}

abbrev circuit (R : InversionResult input n r C taps) : Circuit := R.val.1

abbrev wires (R : InversionResult input n r C taps) : Fin d → ℕ := R.val.2.1

abbrev binary (R : InversionResult input n r C taps) : ℕ := R.val.2.2.1

abbrev inversions (R : InversionResult input n r C taps) : ℕ := R.val.2.2.2

theorem extension (R : InversionResult input n r C taps) : C.gates <+: R.circuit.gates :=
  R.property.1.1

theorem fanInTwo (R : InversionResult input n r C taps) : FanInTwo R.circuit :=
  R.property.1.2.1

theorem readsBack (R : InversionResult input n r C taps) : ReadsBack n R.circuit :=
  R.property.1.2.2

theorem valid (R : InversionResult input n r C taps) : ∀ i, R.wires i < nextWire n R.circuit :=
  R.property.2.1

theorem binaryBound (R : InversionResult input n r C taps) : R.binary ≤ 4*d :=
  R.property.2.2.1.1

theorem inversionsBound (R : InversionResult input n r C taps) : R.inversions ≤ r :=
  R.property.2.2.1.2

theorem size_eq (R : InversionResult input n r C taps) :
    R.circuit.size = C.size + R.binary + R.inversions := R.property.2.2.2.1.1

theorem count_eq (R : InversionResult input n r C taps) :
    notCount R.circuit = notCount C + R.inversions := R.property.2.2.2.1.2

theorem computes (R : InversionResult input n r C taps) :
    ∀ x i, value R.circuit (input x) (R.wires i) = !value C (input x) (taps i) :=
  R.property.2.2.2.2

end InversionResult

theorem InversionResult.nonnot_eq {X : Type*} {input : X → List Bool} {n r d : ℕ}
    {C : Circuit} {taps : Fin d → ℕ} (R : InversionResult input n r C taps) :
    R.circuit.size - notCount R.circuit = C.size - notCount C + R.binary := by
  have fits : notCount C ≤ C.size := List.length_filter_le _ _
  rw [R.size_eq,R.count_eq]
  omega

private theorem empty_inversion {X : Type*} (input : X → List Bool) {n r : ℕ}
    {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C) (taps : Fin 0 → ℕ) :
    Nonempty (InversionResult input n r C taps) := by
  exact ⟨⟨⟨C,taps,0,0⟩,⟨⟨List.prefix_rfl,fan,back⟩,fun i => Fin.elim0 i,
    ⟨by simp,by simp⟩,⟨rfl,rfl⟩,fun _ i => Fin.elim0 i⟩⟩⟩

set_option maxHeartbeats 2000000 in

theorem invert_taps {X : Type*} (input : X → List Bool) {n : ℕ}
    (length : ∀ x, (input x).length = n) {r d : ℕ} (bound : d < 2^r)
    {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (falseWire : ℕ) (falseLive : falseWire < nextWire n C)
    (falseValue : ∀ x, value C (input x) falseWire = false)
    (taps : Fin d → ℕ) (live : ∀ i, taps i < nextWire n C)
    (ordered : ∀ x, Antitone (fun i => value C (input x) (taps i))) :
    Nonempty (InversionResult input n r C taps) := by
  induction r generalizing d C with
  | zero =>
    have empty : d = 0 := by simpa using bound
    subst d
    exact empty_inversion input fan back taps
  | succ r ih =>
    by_cases positive : 0 < d
    · obtain ⟨F,pivotWire,foldWires,fExt,fFan,fBack,pivotValid,fValid,pivotValue,foldValue,fSize,fCount⟩ :=
        fold_taps input length positive fan back falseWire falseLive falseValue taps live
      have falseF := falseLive.trans_le (nextWire_le_of_prefix (n := n) fExt)
      have offF (x : X) : value F (input x) falseWire = false :=
        (old_value fExt (length x) falseLive).trans (falseValue x)
      have foldOrdered (x : X) : Antitone (fun i => value F (input x) (foldWires i)) := by
        rw [funext (foldValue x)]
        exact folded_antitone positive (ordered x)
      obtain ⟨R⟩ := ih (half_lt_pow bound) fFan fBack falseF offF foldWires fValid foldOrdered
      let gates := decoderGates positive pivotWire falseWire R.wires
      let D := appendFamily R.circuit gates
      let output (i : Fin d) := nextWire n R.circuit + i.val
      have step := appendFamily_prefix R.circuit gates
      have preserve := nextWire_le_of_prefix (n := n) R.extension
      have reads := decoder_reads positive (pivotValid.trans_le preserve)
        (falseF.trans_le preserve) R.valid
      have noNot : ∀ j, (gates j).op ≠ .not := by
        intro j
        change (decoderGates positive pivotWire falseWire R.wires j).op ≠ .not
        unfold decoderGates
        split
        · simp
        · split <;> simp
      have basis : FanInTwo D := appendFamily_fanInTwo (gate := gates) R.fanInTwo (by
        intro j
        change (decoderGates positive pivotWire falseWire R.wires j).op ∈
          ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧
          (decoderGates positive pivotWire falseWire R.wires j).inputs.length ≤ 2
        unfold decoderGates
        split
        · simp
        · split <;> simp)
      refine ⟨⟨⟨D,output,2*half d+R.binary+d,1+R.inversions⟩,
        ⟨⟨fExt.trans (R.extension.trans step),basis,appendFamily_readsBack R.readsBack reads⟩,
          ?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩⟩⟩
      · intro i
        simpa only [D,output,appendFamily_nextWire,Nat.add_lt_add_iff_left] using i.isLt
      · change 2*half d + R.binary + d ≤ 4*d
        have rhs := R.binaryBound
        have halfBound : 2*half d ≤ d := by unfold half; omega
        omega
      · change 1 + R.inversions ≤ r + 1
        have rhs := R.inversionsBound
        omega
      · change D.size = C.size + (2*half d + R.binary + d) + (1 + R.inversions)
        rw [show D.size = R.circuit.size + d from appendFamily_size _ _, R.size_eq,fSize]
        omega
      · change notCount D = notCount C + (1 + R.inversions)
        rw [show notCount D = notCount R.circuit from appendFamily_notCount_eq noNot,R.count_eq,fCount]
        omega
      · intro x i
        have pivotOn : value R.circuit (input x) pivotWire =
            !value C (input x) (taps (pivot positive)) :=
          (old_value R.extension (length x) pivotValid).trans (pivotValue x)
        have off : value R.circuit (input x) falseWire = false :=
          (old_value R.extension (length x) falseF).trans (offF x)
        have tailOn (j : Fin (half d)) : value R.circuit (input x) (R.wires j) =
            !(folded positive (fun k => value C (input x) (taps k)) j) := by
          rw [R.computes,foldValue]
        have bits := family_value (gate := gates) reads (input x) (length x) i
        change value D (input x) (output i) = _ at bits
        rw [bits,decoder_value positive _ _ _ _ _ off,pivotOn]
        exact decoded_correct positive (ordered x) tailOn i
    · have empty : d = 0 := by omega
      subst d
      exact empty_inversion input fan back taps

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

private noncomputable def ceilingWire {n m d : ℕ} (P N : Input n → Fin m → Prop)
    (complement : Fin d → ℕ) (u : Input n) : ℕ :=
  if below : rank P N d u < d then complement ⟨rank P N d u,below⟩ else n+1

private theorem ceilingWire_valid {n m d : ℕ} (P N : Input n → Fin m → Prop)
    (C : Circuit) (complement : Fin d → ℕ) (u : Input n)
    (valid : ∀ i, complement i < nextWire (n+2) C) :
    ceilingWire P N complement u < nextWire (n+2) C := by
  unfold ceilingWire
  split
  · exact valid _
  · unfold nextWire
    omega

private theorem ceilingWire_value {n m d : ℕ} (P N : Input n → Fin m → Prop)
    (C : Circuit) (complement : Fin d → ℕ)
    (sem : ∀ (i : Fin d) (x : Input n), value C (withConstants x) (complement i) = true ↔
      ¬ i.val+1 ≤ rank P N d x) (u x : Input n) :
    value C (withConstants x) (ceilingWire P N complement u) = true ↔
      ¬ rank P N d u+1 ≤ rank P N d x := by
  unfold ceilingWire
  split
  · exact sem _ x
  · rename_i notBelow
    have atTop : rank P N d u = d := by
      have cap := rank_bound P N d u
      omega
    have noHigher : ¬ rank P N d u+1 ≤ rank P N d x := by
      rw [atTop]
      have cap := rank_bound P N d x
      omega
    exact ⟨fun _ => noHigher,fun _ => true_value C x⟩

set_option maxHeartbeats 1400000 in

theorem append_taps {n m d : ℕ} (P N : Input n → Fin m → Prop) (C : Circuit)
    (cone : Input n → ℕ) (complement : Fin d → ℕ)
    (basis : FanInTwo C) (reads : ReadsBack (n+2) C)
    (coneValid : ∀ u ∈ support P N, cone u < nextWire (n+2) C)
    (coneValue : ∀ u ∈ support P N, ∀ x : Input n, value C (withConstants x) (cone u) = true ↔ u ≤ x)
    (complementValid : ∀ i, complement i < nextWire (n+2) C)
    (complementValue : ∀ (i : Fin d) (x : Input n),
      value C (withConstants x) (complement i) = true ↔ ¬ i.val+1 ≤ rank P N d x)
    (bounded : ∀ x, ¬ Reach P N (d+1) x) :
    ∃ (D : Circuit) (tap : Fin m → Fin (n+2+D.size)),
      FanInTwo D ∧ ReadsBack (n+2) D ∧ D.output < n+2+D.size ∧ C.gates <+: D.gates ∧
      notCount D = notCount C ∧ D.size ≤ C.size+(support P N).card+(positivePairs P).card ∧
      ∀ (x : Input n) (j : Fin m),
        (P x j → value D (withConstants x) (tap j).val = true) ∧
        (N x j → value D (withConstants x) (tap j).val = false) := by
  classical
  let words := (support P N).toList
  let gate (i : Fin words.length) : Gate := ⟨.and,[cone words[i],ceilingWire P N complement words[i]]⟩
  let guarded := appendFamily C gate
  let term (u : Input n) : ℕ := nextWire (n+2) C + words.idxOf u
  have gateReads (i : Fin words.length) (wire : ℕ) (used : wire ∈ (gate i).inputs) :
      wire < nextWire (n+2) C := by
    have present : words[i] ∈ support P N := Finset.mem_toList.mp (List.getElem_mem i.isLt)
    change wire ∈ [cone words[i],ceilingWire P N complement words[i]] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact coneValid _ present
    · exact ceilingWire_valid P N C complement _ complementValid
  have guardedBasis : FanInTwo guarded := by
    apply appendFamily_fanInTwo basis
    intro i
    change GateOp.and ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ (2 : ℕ) ≤ 2
    simp
  have guardedReads : ReadsBack (n+2) guarded := appendFamily_readsBack (gate := gate) reads gateReads
  have guardedCost : guarded.size = C.size+(support P N).card := by simp [guarded,words]
  have guardedNot : notCount guarded = notCount C := by
    apply appendFamily_notCount_eq
    intro i
    simp [gate]
  have termValid (u : Input n) (present : u ∈ support P N) : term u < nextWire (n+2) guarded := by
    have found : words.idxOf u < words.length := List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr present)
    change nextWire (n+2) C + words.idxOf u < nextWire (n+2) (appendFamily C gate)
    rw [appendFamily_nextWire]
    exact Nat.add_lt_add_left found _
  have termValue (u : Input n) (present : u ∈ support P N) (x : Input n) :
      value guarded (withConstants x) (term u) = true ↔ guardedCone P N d u x := by
    let i : Fin words.length := ⟨words.idxOf u,List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr present)⟩
    have point : words[i] = u := List.getElem_idxOf i.isLt
    have evaluated := appendFamily_new (C := C) (gate := gate) (x := withConstants x)
      (by simpa only [withConstants_length] using gateReads) i
    rw [withConstants_length] at evaluated
    have equation : value guarded (withConstants x) (term u) =
      (value C (withConstants x) (cone words[i]) &&
        value C (withConstants x) (ceilingWire P N complement words[i])) := by
      simpa [guarded,term,i,gate,GateOp.eval] using evaluated
    rw [point] at equation
    change value guarded (withConstants x) (term u) = true ↔
      u ≤ x ∧ ¬ rank P N d u+1 ≤ rank P N d x
    rw [equation,Bool.and_eq_true,coneValue u present x,
      ceilingWire_value P N C complement complementValue u x]
  let rows (j : Fin m) : List ℕ := (positiveInputs P j).toList.map term
  have validRows : ∀ (j : Fin m) a, a ∈ rows j → a < nextWire (n+2) guarded := by
    intro j a member
    obtain ⟨u,present,rfl⟩ := List.mem_map.mp member
    exact termValid u (positive_input_support P N (Finset.mem_toList.mp present))
  obtain ⟨D,out,finalBasis,finalReads,finalPrefix,finalNot,finalSize,outValid,outValue⟩ :=
    append_or_rows guarded rows guardedBasis guardedReads validRows
  have rowCost : (∑ j : Fin m, (rows j).length) = (positivePairs P).card := by
    simpa [rows] using positive_incidence_count P
  have realized (x : Input n) (j : Fin m) :
      value D (withConstants x) (out j) = true ↔ tapAccepts P N d x j := by
    rw [outValue]
    constructor
    · rintro ⟨a,member,active⟩
      obtain ⟨u,present,rfl⟩ := List.mem_map.mp member
      have positive := Finset.mem_toList.mp present
      exact ⟨u,positive,(termValue u (positive_input_support P N positive) x).mp active⟩
    · rintro ⟨u,positive,active⟩
      exact ⟨term u,List.mem_map.mpr ⟨u,Finset.mem_toList.mpr positive,rfl⟩,
        (termValue u (positive_input_support P N positive) x).mpr active⟩
  let taps (j : Fin m) : Fin (n+2+(withOutput D 0).size) := ⟨out j,outValid j⟩
  refine ⟨withOutput D 0,taps,finalBasis,finalReads,?_,
    (appendFamily_prefix C gate).trans finalPrefix,finalNot.trans guardedNot,?_,?_⟩
  · simp only [withOutput_output,withOutput_size]
    omega
  · rw [withOutput_size,finalSize,guardedCost,rowCost]
  · intro x j
    change (P x j → value D (withConstants x) (out j) = true) ∧
      (N x j → value D (withConstants x) (out j) = false)
    refine ⟨fun positive => (realized x j).mpr (tap_accepts_positive P N d positive),?_⟩
    intro negative
    exact Bool.eq_false_iff.mpr fun active =>
      tap_rejects_negative P N bounded negative ((realized x j).mp active)

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

def Fits {n m : ℕ} (P N : Input n → Fin m → Prop) (r : ℕ) (cost : ℕ → Prop) : Prop :=
  ∃ (C : Circuit) (tap : Fin m → Fin (n+2+C.size)),
    FanInTwo C ∧ ReadsBack (n+2) C ∧ C.output < n+2+C.size ∧ notCount C ≤ r ∧
    cost (C.size-notCount C) ∧ ∀ (x : Input n) (j : Fin m),
      (P x j → value C (withConstants x) (tap j).val = true) ∧
      (N x j → value C (withConstants x) (tap j).val = false)

theorem upper_fits {n m r d : ℕ} (P N : Input n → Fin m → Prop)
    (bound : d < 2^r) (bounded : ∀ x, ¬ Reach P N (d+1) x) :
    Fits P N r (fun b => b ≤ (n+2)*(support P N).card+(positivePairs P).card+5*d) := by
  obtain ⟨A,cone,aBasis,aReads,aSize,aNot,aSem,_⟩ := supportConeTable_empty P N
  obtain ⟨B,thresholds,bBasis,bReads,bExtends,bNot,bSize,bLive,bSem⟩ :=
    append_thresholds P N d A cone aBasis aReads
      (fun u hu => (aSem u hu).1) (fun u hu => (aSem u hu).2)
  have falseLive : n < nextWire (n+2) B := by unfold nextWire; omega
  obtain ⟨I⟩ := invert_taps (withConstants (n := n)) withConstants_length bound
    bBasis bReads n falseLive (false_value B) thresholds bLive (threshold_antitone bSem)
  have extension : A.gates <+: I.circuit.gates := bExtends.trans I.extension
  have coneLive (u : Input n) (hu : u ∈ support P N) :
      cone u < nextWire (n+2) I.circuit :=
    (aSem u hu).1.trans_le (nextWire_le_of_prefix extension)
  have coneValue (u : Input n) (hu : u ∈ support P N) (x : Input n) :
      value I.circuit (withConstants x) (cone u) = true ↔ u ≤ x := by
    have live : cone u < nextWire (withConstants x).length A := by
      rw [withConstants_length]
      exact (aSem u hu).1
    rw [value_of_prefix extension live]
    exact (aSem u hu).2 x
  have complementValue (i : Fin d) (x : Input n) :
      value I.circuit (withConstants x) (I.wires i) = true ↔ ¬ i.val+1 ≤ rank P N d x := by
    rw [I.computes, ← bSem x i]
    cases value B (withConstants x) (thresholds i) <;> decide
  obtain ⟨C,tap,cBasis,cReads,cOut,_,cNot,cSize,labels⟩ :=
    append_taps P N I.circuit cone I.wires I.fanInTwo I.readsBack
      coneLive coneValue I.valid complementValue bounded
  have bZero : notCount B = 0 := bNot.trans aNot
  have cInversions : notCount C = I.inversions := by
    rw [cNot,I.count_eq,bZero,Nat.zero_add]
  have cBinary : C.size-notCount C ≤ (n+2)*(support P N).card+(positivePairs P).card+5*d := by
    have inversionSize := I.size_eq
    have binaryBudget := I.binaryBound
    rw [cInversions,Nat.add_mul]
    omega
  exact ⟨C,tap,cBasis,cReads,cOut,cInversions.le.trans I.inversionsBound,cBinary,labels⟩

theorem solve_fall_1228 (n m r : ℕ) (P N : Input n → Fin m → Prop) :
    (Fits P N r (fun _ => True) ↔ ∀ x, ¬ Reach P N (2^r) x) ∧
    ∀ d : ℕ, d < 2^r → (∀ x, ¬ Reach P N (d+1) x) →
      Fits P N r (fun b => b ≤ (n+2)*(support P N).card+(positivePairs P).card+5*d) := by
  constructor
  · constructor
    · rintro ⟨C,tap,basis,_,_,budget,_,labels⟩
      exact no_packing_of_taps (fun j => (tap j).val) basis budget labels
    · intro bounded
      have positive : 0 < (2:ℕ)^r := Nat.pow_pos (by decide)
      have below : (2:ℕ)^r-1 < 2^r := by omega
      have successor : (2:ℕ)^r-1+1 = 2^r := by omega
      have bounded' : ∀ x, ¬ Reach P N ((2:ℕ)^r-1+1) x := by simpa only [successor] using bounded
      obtain ⟨C,tap,basis,reads,output,budget,_,labels⟩ := upper_fits P N below bounded'
      exact ⟨C,tap,basis,reads,output,budget,True.intro,labels⟩
  · intro d bound bounded
    exact upper_fits P N bound bounded

theorem crit1228 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n m r : Nat) (P N : (Fin n → Bool) → Fin m → Prop),
  let X := Fin n → Bool
  let reach := Nat.rec (motive := fun _ => X → Prop) (fun _ => True)
    (fun _ prev x => ∃ u v j, prev u ∧ u ≤ v ∧ v ≤ x ∧ P u j ∧ N v j)
  let S := (Finset.univ.filter (fun x : X => ∃ j, P x j ∨ N x j)).card
  let L := (Finset.univ.filter (fun z : X × Fin m => P z.1 z.2)).card
  let fits := fun (cost : Nat → Prop) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin m → Fin (n+2+C.size)),
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C ∧
      C.output < n+2+C.size ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
      cost (C.size-PEqualNP.NotBracket.notCount C) ∧ ∀ (x : X) (j : Fin m),
        let w := (C.wires (List.ofFn x ++ [false,true])).getD (tap j).val false
        (P x j → w=true) ∧ (N x j → w=false)
  (fits (fun _ => True) ↔ ∀ x, ¬ reach (2^r) x) ∧
    ∀ d : Nat, d < 2^r → (∀ x, ¬ reach (d+1) x) →
      fits (fun b => b ≤ (n+2)*S + L + 5*d)) := by
  intro n m r P N
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have support_eq : (Finset.univ.filter (fun x : Fin n → Bool => ∃ j, P x j ∨ N x j)) =
      PEqualNP.Outside.L_lib_1522_aux.Source.support P N := by
    ext x
    simp [PEqualNP.Outside.L_lib_1522_aux.Source.mem_support]
  have pairs_eq : (Finset.univ.filter (fun z : (Fin n → Bool) × Fin m => P z.1 z.2)) =
      PEqualNP.Outside.L_lib_1522_aux.Source.positivePairs P := by
    ext z
    simp [PEqualNP.Outside.L_lib_1522_aux.Source.mem_positivePairs]
  dsimp only
  rw [support_eq, pairs_eq]
  exact PEqualNP.Outside.L_lib_1522_aux.Source.solve_fall_1228 n m r P N

end PEqualNP.Outside.L_lib_1522_aux.Source

namespace PEqualNP.Outside.L_lib_1522_aux.Source

def R94 {d t : Nat} (P N : (Fin d → Bool) → Fin t → Prop) : Nat → (Fin d → Bool) → Prop :=
  Nat.rec (motive := fun _ => (Fin d → Bool) → Prop) (fun _ => True)
    (fun _ prev x => ∃ u v j, prev u ∧ u ≤ v ∧ v ≤ x ∧ P u j ∧ N v j)

theorem r94_succ {d t : Nat} (P N : (Fin d → Bool) → Fin t → Prop) (k : Nat) (x : Fin d → Bool) :
    R94 P N (k+1) x ↔ ∃ u v j, R94 P N k u ∧ u ≤ v ∧ v ≤ x ∧ P u j ∧ N v j := Iff.rfl

theorem r94_zero {d t : Nat} (P N : (Fin d → Bool) → Fin t → Prop) (x : Fin d → Bool) :
    R94 P N 0 x := trivial

theorem r94_mono {d t : Nat} (P N : (Fin d → Bool) → Fin t → Prop) :
    ∀ k (x y : Fin d → Bool), R94 P N k x → x ≤ y → R94 P N k y
  | 0, _, y, _, _ => r94_zero P N y
  | k+1, x, y, h, hxy => by
    obtain ⟨u, v, j, h1, h2, h3, h4, h5⟩ := (r94_succ P N k x).1 h
    exact (r94_succ P N k y).2 ⟨u, v, j, h1, h2, le_trans h3 hxy, h4, h5⟩

theorem chain_reach {A : Type} {d t : Nat} (xs : A → Fin d → Bool) (ys : A → Fin t → Bool) (K : Nat)
    (a b : Fin K → A)
    (h1 : ∀ i, xs (a i) ≤ xs (b i) ∧ ∃ j, ys (a i) j=true ∧ ys (b i) j=false)
    (h2 : ∀ i j : Fin K, i.val+1=j.val → xs (b i) ≤ xs (a j)) :
    ∀ k (hk : k < K), R94 (fun u j => ∃ i, xs i = u ∧ ys i j = true)
      (fun u j => ∃ i, xs i = u ∧ ys i j = false) (k+1) (xs (b ⟨k,hk⟩))
  | 0, hk => by
    obtain ⟨hle, j, hj1, hj2⟩ := h1 ⟨0,hk⟩
    exact (r94_succ _ _ 0 _).2 ⟨xs (a ⟨0,hk⟩), xs (b ⟨0,hk⟩), j, r94_zero _ _ _, hle, le_refl _,
      ⟨_, rfl, hj1⟩, ⟨_, rfl, hj2⟩⟩
  | k+1, hk => by
    have ih := chain_reach xs ys K a b h1 h2 k (by omega)
    obtain ⟨hle, j, hj1, hj2⟩ := h1 ⟨k+1,hk⟩
    exact (r94_succ _ _ (k+1) _).2 ⟨xs (a ⟨k+1,hk⟩), xs (b ⟨k+1,hk⟩), j,
      r94_mono _ _ _ _ _ ih (h2 ⟨k, by omega⟩ ⟨k+1,hk⟩ rfl), hle, le_refl _,
      ⟨_, rfl, hj1⟩, ⟨_, rfl, hj2⟩⟩

theorem reach_chain {A : Type} {d t : Nat} (xs : A → Fin d → Bool) (ys : A → Fin t → Bool) :
    ∀ k x, R94 (fun u j => ∃ i, xs i = u ∧ ys i j = true)
      (fun u j => ∃ i, xs i = u ∧ ys i j = false) k x →
    ∃ a b : Fin k → A, (∀ i, xs (a i) ≤ xs (b i) ∧ ∃ j, ys (a i) j=true ∧ ys (b i) j=false) ∧
      (∀ i j : Fin k, i.val+1=j.val → xs (b i) ≤ xs (a j)) ∧ ∀ i, xs (b i) ≤ x
  | 0, x, _ => ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k+1, x, h => by
    obtain ⟨u, v, j, hr, huv, hvx, ⟨i1, hi1, hj1⟩, ⟨i2, hi2, hj2⟩⟩ := (r94_succ _ _ k x).1 h
    obtain ⟨a, b, ha, hab, hb⟩ := reach_chain xs ys k u hr
    subst hi1; subst hi2
    refine ⟨fun i => if hi : i.val < k then a ⟨i, hi⟩ else i1,
      fun i => if hi : i.val < k then b ⟨i, hi⟩ else i2, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < k
      · simp only [dif_pos hi]; exact ha _
      · simp only [dif_neg hi]; exact ⟨huv, j, hj1, hj2⟩
    · intro i i' hii'
      have := i'.isLt
      have hi : i.val < k := by omega
      by_cases hi' : i'.val < k
      · simp only [dif_pos hi, dif_pos hi']; exact hab _ _ hii'
      · simp only [dif_pos hi, dif_neg hi']; exact hb _
    · intro i
      by_cases hi : i.val < k
      · simp only [dif_pos hi]; exact le_trans (hb _) (le_trans huv hvx)
      · simp only [dif_neg hi]; exact hvx

theorem fits_iff {A : Type} {d t : Nat} (xs : A → Fin d → Bool) (ys : A → Fin t → Bool) (r : Nat) :
    (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p : Fin t → Fin (d+2+C.size)),
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (d+2) C ∧
      C.output < d+2+C.size ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
      ∀ i j, (C.wires (List.ofFn (xs i) ++ [false,true])).getD (p j).val false=ys i j) ↔
    ¬ ∃ a b : Fin (2^r) → A, (∀ i, xs (a i) ≤ xs (b i) ∧
      ∃ j, ys (a i) j=true ∧ ys (b i) j=false) ∧
      ∀ i j : Fin (2^r), i.val+1=j.val → xs (b i) ≤ xs (a j) := by
  have H := (crit1228 d t r (fun u j => ∃ i, xs i = u ∧ ys i j = true)
      (fun u j => ∃ i, xs i = u ∧ ys i j = false)).1
  constructor
  · intro hf hp
    obtain ⟨C, p, h1, h2, h3, h4, h5⟩ := hf
    have hn := H.1 ⟨C, p, h1, h2, h3, h4, trivial, fun x j =>
      ⟨fun ⟨i, hi, hj⟩ => by subst hi; rw [h5, hj], fun ⟨i, hi, hj⟩ => by subst hi; rw [h5, hj]⟩⟩
    obtain ⟨a, b, ha, hab⟩ := hp
    have hpos : 0 < 2^r := Nat.two_pow_pos r
    have hh := chain_reach xs ys _ a b ha hab (2^r-1) (by omega)
    have e : 2^r-1+1 = 2^r := by omega
    rw [e] at hh
    exact hn _ hh
  · intro hnp
    have hnr : ∀ x, ¬ R94 (fun u j => ∃ i, xs i = u ∧ ys i j = true)
        (fun u j => ∃ i, xs i = u ∧ ys i j = false) (2^r) x := by
      intro x hx
      obtain ⟨a, b, ha, hab, -⟩ := reach_chain xs ys _ x hx
      exact hnp ⟨a, b, ha, hab⟩
    obtain ⟨C, p, h1, h2, h3, h4, -, h5⟩ := H.2 hnr
    refine ⟨C, p, h1, h2, h3, h4, fun i j => ?_⟩
    cases hy : ys i j
    · exact (h5 (xs i) j).2 ⟨i, rfl, hy⟩
    · exact (h5 (xs i) j).1 ⟨i, rfl, hy⟩

theorem ble {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  revert h ha; cases a <;> cases b <;> decide
theorem ble2 {a b : Bool} (h : a = true → b = true) : a ≤ b := by
  revert h; cases a <;> cases b <;> decide

end PEqualNP.Outside.L_lib_1522_aux.Source


namespace PEqualNP.Outside.L_lib_1522_aux
namespace Lib1522Model

abbrev V (d m : Nat) := Fin d × Option (Fin m × Bool)

def Cover {d m : Nat} (X : Finset (V d m)) : Prop :=
  ∀ (i : Fin d) (j : Fin m),
    ((i, none) ∈ X ∨ (i, some (j, false)) ∈ X) ∧
    ((i, none) ∈ X ∨ (i, some (j, true)) ∈ X) ∧
    ((i, some (j, false)) ∈ X ∨ (i, some (j, true)) ∈ X)

def Cost {d m : Nat} (X : Finset (V d m)) : Nat :=
  X.sum (fun v => if v.2.isNone then m else 1)

def Optimum {d m : Nat} (X : Finset (V d m)) : Prop :=
  Cover X ∧ ∀ Y : Finset (V d m), Cover Y → Cost X ≤ Cost Y

def Local {d m : Nat} (X : Finset (V d m)) (i : Fin d) : Prop :=
  ((i, none) ∉ X ∧ ∀ j, (i, some (j, false)) ∈ X ∧ (i, some (j, true)) ∈ X) ∨
  ((i, none) ∈ X ∧ ∀ j, ((i, some (j, false)) ∈ X ↔ (i, some (j, true)) ∉ X))

end Lib1522Model

namespace Lib1522Model

open scoped BigOperators

noncomputable def pairCost {d m : Nat} (X : Finset (V d m)) (i : Fin d) (j : Fin m) : Nat :=
  (if (i, some (j, false)) ∈ X then 1 else 0) +
  (if (i, some (j, true)) ∈ X then 1 else 0)

noncomputable def localCost {d m : Nat} (X : Finset (V d m)) (i : Fin d) : Nat :=
  (if (i, none) ∈ X then m else 0) + ∑ j, pairCost X i j

lemma cost_sum {d m : Nat} (X : Finset (V d m)) :
    Cost X = ∑ i, localCost X i := by
  classical
  have hfilter : (Finset.univ.filter (fun v : V d m => v ∈ X)) = X := by ext v; simp
  calc
    Cost X = ∑ v ∈ Finset.univ.filter (fun v : V d m => v ∈ X),
        (if v.2.isNone then m else 1) := by rw [hfilter]; rfl
    _ = ∑ v : V d m, if v ∈ X then (if v.2.isNone then m else 1) else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ i, localCost X i := by
      simp only [V, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
        Option.isNone_none, Option.isNone_some, Bool.false_eq_true,
        if_true, if_false, localCost, pairCost]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      omega

lemma pairCost_ge {d m : Nat} (X : Finset (V d m)) (hc : Cover X)
    (i : Fin d) (j : Fin m) : 1 ≤ pairCost X i j := by
  classical
  have h := (hc i j).2.2
  rcases h with h | h <;> simp [pairCost, h]

lemma pairCost_eq_one {d m : Nat} (X : Finset (V d m)) (i : Fin d) (j : Fin m) :
    pairCost X i j = 1 ↔ ((i, some (j, false)) ∈ X ↔ (i, some (j, true)) ∉ X) := by
  classical
  by_cases hl : (i, some (j, false)) ∈ X <;>
    by_cases hr : (i, some (j, true)) ∈ X <;> simp [pairCost, hl, hr]

lemma localCost_ge {d m : Nat} (X : Finset (V d m)) (hc : Cover X)
    (i : Fin d) : 2 * m ≤ localCost X i := by
  classical
  by_cases h : (i, none) ∈ X
  · have hs : m ≤ ∑ j, pairCost X i j := by
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin m => 1) (g := fun j => pairCost X i j)
        (fun j _ => pairCost_ge X hc i j))
    simp only [localCost, h, if_true]
    omega
  · have hp : ∀ j, pairCost X i j = 2 := by
      intro j
      have hl := (hc i j).1.resolve_left h
      have hr := (hc i j).2.1.resolve_left h
      simp [pairCost, hl, hr]
    simp [localCost, h, hp, Nat.mul_comm]

lemma localCost_eq_iff {d m : Nat} (X : Finset (V d m)) (hc : Cover X)
    (i : Fin d) : localCost X i = 2 * m ↔ Local X i := by
  classical
  by_cases h : (i, none) ∈ X
  · have hsum : (∑ j, pairCost X i j) = m ↔ ∀ j, pairCost X i j = 1 := by
      have hh := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin m)))
        (f := fun _ => (1 : Nat)) (g := fun j => pairCost X i j)
        (fun j _ => pairCost_ge X hc i j)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.mul_one, Finset.mem_univ, forall_const, eq_comm] using hh
    simp only [localCost, h, if_true, Local, not_true_eq_false, false_and, false_or,
      true_and]
    constructor
    · intro he
      have hs : (∑ j, pairCost X i j) = m := by omega
      exact fun j => (pairCost_eq_one X i j).mp ((hsum.mp hs) j)
    · intro he
      have hs := hsum.mpr (fun j => (pairCost_eq_one X i j).mpr (he j))
      omega
  · have hh : ∀ j, (i, some (j, false)) ∈ X ∧ (i, some (j, true)) ∈ X := by
      intro j
      exact ⟨(hc i j).1.resolve_left h, (hc i j).2.1.resolve_left h⟩
    have hp : ∀ j, pairCost X i j = 2 := fun j => by simp [pairCost, (hh j).1, (hh j).2]
    simp [Local, h, hh, localCost, hp, Nat.mul_comm]

lemma cover_of_local {d m : Nat} (X : Finset (V d m))
    (h : ∀ i, Local X i) : Cover X := by
  intro i j
  rcases h i with ⟨hc, hh⟩ | ⟨hc, hh⟩
  · exact ⟨Or.inr (hh j).1, Or.inr (hh j).2, Or.inl (hh j).1⟩
  · refine ⟨Or.inl hc, Or.inl hc, ?_⟩
    by_cases hl : (i, some (j, false)) ∈ X
    · exact Or.inl hl
    · exact Or.inr (by by_contra hr; exact hl ((hh j).mpr hr))

lemma cost_ge {d m : Nat} (X : Finset (V d m)) (hc : Cover X) :
    d * (2 * m) ≤ Cost X := by
  rw [cost_sum]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ : Fin d => 2 * m) (g := localCost X)
    (fun i _ => localCost_ge X hc i))

lemma cost_eq_iff {d m : Nat} (X : Finset (V d m)) (hc : Cover X) :
    Cost X = d * (2 * m) ↔ ∀ i, Local X i := by
  classical
  rw [cost_sum]
  have hh := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin d)))
    (f := fun _ => 2 * m) (g := localCost X) (fun i _ => localCost_ge X hc i)
  have hs : (∑ i, localCost X i) = d * (2 * m) ↔ ∀ i, localCost X i = 2 * m := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.mem_univ, forall_const, eq_comm] using hh
  rw [hs]
  exact forall_congr' (fun i => localCost_eq_iff X hc i)

lemma optimum_iff {d m : Nat} (X : Finset (V d m)) :
    Optimum X ↔ ∀ i, Local X i := by
  classical
  let base : Finset (V d m) := Finset.univ.filter (fun v => v.2.isSome)
  have hb : ∀ i, Local base i := by
    intro i
    left
    constructor
    · simp [base]
    · intro j; simp [base]
  have hbc := cover_of_local base hb
  have hcost := (cost_eq_iff base hbc).mpr hb
  constructor
  · rintro ⟨hc, hmin⟩
    apply (cost_eq_iff X hc).mp
    exact Nat.le_antisymm (by simpa only [hcost] using hmin base hbc) (cost_ge X hc)
  · intro hx
    have hc := cover_of_local X hx
    exact ⟨hc, fun Y hy => by
      simpa only [(cost_eq_iff X hc).mpr hx] using cost_ge Y hy⟩

end Lib1522Model


namespace Lib1522Permissions

abbrev Port (m : Nat) := Option (Fin m × Bool)
abbrev State (m : Nat) := Option (Fin m → Bool)

def bit {m : Nat} : State m → Port m → Bool
  | none, none => false
  | none, some _ => true
  | some _, none => true
  | some f, some (j,b) => decide (f j = b)

def Allowed {m : Nat} (I O : Port m → Prop) (s : State m) : Prop :=
  ∀ v, (bit s v = true → I v) ∧ (bit s v = false → O v)

def A {m : Nat} (I O : Port m → Prop) : Prop :=
  O none ∧ ∀ j, I (some (j,false)) ∧ I (some (j,true))

def Orient {m : Nat} (I O : Port m → Prop) (j : Fin m) (b : Bool) : Prop :=
  I (some (j,b)) ∧ O (some (j,!b))

def H {m : Nat} (I O : Port m → Prop) (j : Fin m) : Prop :=
  Orient I O j false ∨ Orient I O j true

def B {m : Nat} (I O : Port m → Prop) : Prop :=
  I none ∧ ∀ j, H I O j

def Rest {m : Nat} (I O : Port m → Prop) (j : Fin m) : Prop :=
  I none ∧ ∀ l, l ≠ j → H I O l

theorem allowed_none {m : Nat} (I O : Port m → Prop) :
    Allowed I O none ↔ A I O := by
  constructor
  · intro h
    refine ⟨(h none).2 rfl,fun j => ?_⟩
    exact ⟨(h (some (j,false))).1 rfl,(h (some (j,true))).1 rfl⟩
  · rintro ⟨hc,hj⟩ v
    cases v with
    | none => simp [bit,hc]
    | some p => rcases p with ⟨j,b⟩; cases b <;> simp [bit,hj]

theorem allowed_some {m : Nat} (I O : Port m → Prop) (f : Fin m → Bool) :
    Allowed I O (some f) ↔ I none ∧ ∀ j, Orient I O j (f j) := by
  constructor
  · intro h
    refine ⟨(h none).1 rfl,fun j => ⟨?_,?_⟩⟩
    · apply (h (some (j,f j))).1
      simp [bit]
    · apply (h (some (j,!(f j)))).2
      cases hf : f j <;> simp [bit,hf]
  · rintro ⟨hc,hj⟩ v
    cases v with
    | none => simp [bit,hc]
    | some p =>
      rcases p with ⟨j,b⟩
      have hh := hj j
      cases hf : f j <;> cases b <;> simp_all [bit,Orient]

theorem exists_some {m : Nat} (I O : Port m → Prop) :
    (∃ f, Allowed I O (some f)) ↔ B I O := by
  classical
  simp only [allowed_some]
  constructor
  · rintro ⟨f,hc,hf⟩
    refine ⟨hc,fun j => ?_⟩
    have hh := hf j
    cases he : f j
    · exact Or.inl (he ▸ hh)
    · exact Or.inr (he ▸ hh)
  · rintro ⟨hc,hj⟩
    have hex : ∀ j, ∃ b, Orient I O j b := by
      intro j
      rcases hj j with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    choose f hf using hex
    exact ⟨f,hc,hf⟩

theorem exists_allowed {m : Nat} (I O : Port m → Prop) :
    (∃ s, Allowed I O s) ↔ A I O ∨ B I O := by
  constructor
  · rintro ⟨s,hs⟩
    cases s with
    | none => exact Or.inl ((allowed_none I O).mp hs)
    | some f => exact Or.inr ((exists_some I O).mp ⟨f,hs⟩)
  · rintro (ha | hb)
    · exact ⟨none,(allowed_none I O).mpr ha⟩
    · obtain ⟨f,hf⟩ := (exists_some I O).mpr hb
      exact ⟨some f,hf⟩

theorem some_forced {m : Nat} (I O : Port m → Prop) (j : Fin m) (b : Bool) :
    (∃ f, Allowed I O (some f) ∧ f j = b) ↔ Rest I O j ∧ Orient I O j b := by
  classical
  constructor
  · rintro ⟨f,hf,hb⟩
    obtain ⟨hc,hh⟩ := (allowed_some I O f).mp hf
    refine ⟨⟨hc,fun l _ => ?_⟩,hb ▸ hh j⟩
    have hl := hh l
    cases he : f l
    · exact Or.inl (he ▸ hl)
    · exact Or.inr (he ▸ hl)
  · rintro ⟨⟨hc,hr⟩,hb⟩
    have hex : ∀ l, ∃ c, Orient I O l c := by
      intro l
      by_cases h : l = j
      · subst l; exact ⟨b,hb⟩
      · rcases hr l h with h | h
        · exact ⟨false,h⟩
        · exact ⟨true,h⟩
    choose f hf using hex
    let g := Function.update f j b
    refine ⟨g,(allowed_some I O g).mpr ⟨hc,?_⟩,by simp [g]⟩
    intro l
    by_cases h : l = j
    · subst l; simpa [g] using hb
    · simpa [g,h] using hf l

theorem center_forced {m : Nat} (I O : Port m → Prop) (b : Bool) :
    (∃ s, Allowed I O s ∧ bit s none = b) ↔ if b then B I O else A I O := by
  cases b
  · constructor
    · rintro ⟨s,hs,hb⟩
      cases s with
      | none => exact (allowed_none I O).mp hs
      | some f => cases hb
    · intro h; exact ⟨none,(allowed_none I O).mpr h,rfl⟩
  · constructor
    · rintro ⟨s,hs,hb⟩
      cases s with
      | none => cases hb
      | some f => exact (exists_some I O).mp ⟨f,hs⟩
    · intro h
      obtain ⟨f,hf⟩ := (exists_some I O).mpr h
      exact ⟨some f,hf,rfl⟩

theorem leaf_forced {m : Nat} (I O : Port m → Prop) (j : Fin m) (b c : Bool) :
    (∃ s, Allowed I O s ∧ bit s (some (j,b)) = c) ↔
      if c then A I O ∨ (Rest I O j ∧ Orient I O j b)
      else Rest I O j ∧ Orient I O j (!b) := by
  cases c
  · constructor
    · rintro ⟨s,hs,hc⟩
      cases s with
      | none => cases hc
      | some f =>
        apply (some_forced I O j (!b)).mp
        refine ⟨f,hs,?_⟩
        cases hf : f j <;> cases b <;> simp_all [bit]
    · intro h
      obtain ⟨f,hf,hb⟩ := (some_forced I O j (!b)).mpr h
      refine ⟨some f,hf,?_⟩
      cases b <;> simp [bit,hb]
  · constructor
    · rintro ⟨s,hs,hc⟩
      cases s with
      | none => exact Or.inl ((allowed_none I O).mp hs)
      | some f =>
        apply Or.inr
        apply (some_forced I O j b).mp
        exact ⟨f,hs,by simpa [bit] using hc⟩
    · rintro (ha | hb)
      · exact ⟨none,(allowed_none I O).mpr ha,rfl⟩
      · obtain ⟨f,hf,hb⟩ := (some_forced I O j b).mpr hb
        exact ⟨some f,hf,by simp [bit,hb]⟩

theorem product_exists {ι : Type} {σ : ι → Type} (P : ∀ i, σ i → Prop) :
    (∃ s : ∀ i, σ i, ∀ i, P i (s i)) ↔ ∀ i, ∃ s, P i s := by
  classical
  exact ⟨fun ⟨s,hs⟩ i => ⟨s i,hs i⟩,fun h => ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩⟩

theorem product_forced {ι σ : Type} (P : ι → σ → Prop) (i : ι) (Q : σ → Prop) :
    (∃ s : ι → σ, (∀ j, P j (s j)) ∧ Q (s i)) ↔
      (∃ s, P i s ∧ Q s) ∧ ∀ j, j ≠ i → ∃ s, P j s := by
  classical
  constructor
  · rintro ⟨s,hp,hq⟩
    exact ⟨⟨s i,hp i,hq⟩,fun j _ => ⟨s j,hp j⟩⟩
  · rintro ⟨⟨v,hv,hq⟩,ho⟩
    have hex : ∀ j, ∃ s, P j s := by
      intro j
      by_cases h : j = i
      · subst j; exact ⟨v,hv⟩
      · exact ho j h
    choose s hs using hex
    refine ⟨Function.update s i v,?_,by simpa using hq⟩
    intro j
    by_cases h : j = i
    · subst j; simpa using hv
    · simpa [Function.update,h] using hs j

end Lib1522Permissions

namespace Lib1522Permissions
open Lib1522Model

def HasState {d m : Nat} (X : Finset (V d m)) (i : Fin d) (s : State m) : Prop :=
  ∀ v, decide ((i,v) ∈ X) = bit s v

theorem local_iff_state {d m : Nat} (X : Finset (V d m)) (i : Fin d) :
    Local X i ↔ ∃ s, HasState X i s := by
  classical
  constructor
  · rintro (⟨hc,hl⟩ | ⟨hc,hl⟩)
    · refine ⟨none,?_⟩
      intro v
      cases v with
      | none => simp [bit,hc]
      | some p => rcases p with ⟨j,b⟩; cases b <;> simp [bit,(hl j).1,(hl j).2]
    · let f : Fin m → Bool := fun j => decide ((i,some (j,true)) ∈ X)
      refine ⟨some f,?_⟩
      intro v
      cases v with
      | none => simp [bit,hc]
      | some p =>
        rcases p with ⟨j,b⟩
        have hh := hl j
        cases b <;> by_cases ht : (i,some (j,true)) ∈ X <;>
          simp_all [bit,f]
  · rintro ⟨s,hs⟩
    have hc := hs none
    cases s with
    | none =>
      refine Or.inl ⟨?_,fun j => ?_⟩
      · simpa [bit] using hc
      · exact ⟨by simpa [bit] using hs (some (j,false)),
          by simpa [bit] using hs (some (j,true))⟩
    | some f =>
      refine Or.inr ⟨by simpa [bit] using hc,fun j => ?_⟩
      have h0 := hs (some (j,false))
      have h1 := hs (some (j,true))
      cases hf : f j <;> simp_all [bit]

noncomputable def realize {d m : Nat} (s : Fin d → State m) : Finset (V d m) :=
  Finset.univ.filter (fun v => bit (s v.1) v.2 = true)

theorem realize_bit {d m : Nat} (s : Fin d → State m) (i : Fin d) (v : Port m) :
    decide ((i,v) ∈ realize s) = bit (s i) v := by
  classical
  simp only [realize,Finset.mem_filter,Finset.mem_univ,true_and]
  cases bit (s i) v <;> rfl

theorem realize_local {d m : Nat} (s : Fin d → State m) :
    ∀ i, Local (realize s) i := by
  intro i
  exact (local_iff_state _ _).mpr ⟨s i,realize_bit s i⟩

def Fits {d m : Nat} (X I O : Finset (V d m)) : Prop :=
  Optimum X ∧ X ⊆ I ∧ Finset.univ \ X ⊆ O

def Perm {d m : Nat} (I : Finset (V d m)) (i : Fin d) (v : Port m) : Prop :=
  (i,v) ∈ I

theorem permission_iff {d m : Nat} (X I O : Finset (V d m))
    (s : Fin d → State m) (hs : ∀ i, HasState X i (s i)) :
    (X ⊆ I ∧ Finset.univ \ X ⊆ O) ↔ ∀ i, Allowed (Perm I i) (Perm O i) (s i) := by
  classical
  constructor
  · rintro ⟨hI,hO⟩ i v
    refine ⟨fun h => hI ?_,fun h => hO ?_⟩
    · have hh : decide ((i,v) ∈ X) = true := (hs i v).trans h
      exact of_decide_eq_true hh
    · apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hh : decide ((i,v) ∈ X) = false := (hs i v).trans h
      simpa only [decide_eq_false_iff_not] using hh
  · intro h
    constructor
    · rintro ⟨i,v⟩ hx
      apply (h i v).1
      rw [←hs i v]
      simp [hx]
    · rintro ⟨i,v⟩ hx
      apply (h i v).2
      rw [←hs i v]
      simp [(Finset.mem_sdiff.mp hx).2]

theorem fits_states {d m : Nat}
    (hopt : ∀ X : Finset (V d m), Optimum X ↔ ∀ i, Local X i)
    (I O : Finset (V d m)) :
    (∃ X, Fits X I O) ↔ ∃ s : Fin d → State m,
      ∀ i, Allowed (Perm I i) (Perm O i) (s i) := by
  classical
  constructor
  · rintro ⟨X,hX,hI,hO⟩
    have hex : ∀ i, ∃ s, HasState X i s := fun i =>
      (local_iff_state X i).mp ((hopt X).mp hX i)
    choose s hs using hex
    exact ⟨s,(permission_iff X I O s hs).mp ⟨hI,hO⟩⟩
  · rintro ⟨s,hs⟩
    refine ⟨realize s,(hopt _).mpr (realize_local s),?_⟩
    exact (permission_iff _ I O s (realize_bit s)).mpr hs

theorem fits_forced_states {d m : Nat}
    (hopt : ∀ X : Finset (V d m), Optimum X ↔ ∀ i, Local X i)
    (I O : Finset (V d m)) (i : Fin d) (v : Port m) (b : Bool) :
    (∃ X, Fits X I O ∧ decide ((i,v) ∈ X) = b) ↔
    ∃ s : Fin d → State m, (∀ j, Allowed (Perm I j) (Perm O j) (s j)) ∧ bit (s i) v = b := by
  classical
  constructor
  · rintro ⟨X,⟨hX,hI,hO⟩,hb⟩
    have hex : ∀ i, ∃ s, HasState X i s := fun i =>
      (local_iff_state X i).mp ((hopt X).mp hX i)
    choose s hs using hex
    exact ⟨s,(permission_iff X I O s hs).mp ⟨hI,hO⟩,(hs i v).symm.trans hb⟩
  · rintro ⟨s,hs,hb⟩
    refine ⟨realize s,⟨(hopt _).mpr (realize_local s),?_⟩,(realize_bit s i v).trans hb⟩
    exact (permission_iff _ I O s (realize_bit s)).mpr hs

end Lib1522Permissions

namespace Lib1522Circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket PEqualNP.Outside.L_lib_1522_aux.Source
open Lib1522Model Lib1522Permissions

abbrev width (d m : Nat) := Fintype.card (V d m)
noncomputable def one {d m : Nat} (v : V d m) : Fin (width d m + width d m) :=
  (Fintype.equivFin (V d m) v).castAdd (width d m)
noncomputable def zero {d m : Nat} (v : V d m) : Fin (width d m + width d m) :=
  Fin.natAdd (width d m) (Fintype.equivFin (V d m) v)

def I {d m : Nat} (x : Input (width d m + width d m)) (i : Fin d) (v : Port m) : Prop :=
  x (one (i,v)) = true
def O {d m : Nat} (x : Input (width d m + width d m)) (i : Fin d) (v : Port m) : Prop :=
  x (zero (i,v)) = true

theorem width_eq (d m : Nat) : width d m = d*(2*m+1) := by
  simp [width,V,Fintype.card_prod,Fintype.card_option]
  omega

end Lib1522Circuit

namespace Lib1436Compile
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket PEqualNP.Outside.L_lib_1522_aux.Source

theorem fold_and_true (inputs : List Nat) (bits : Nat → Bool) (base : Bool) :
    inputs.foldl (fun b i => b && bits i) base = true ↔
      base = true ∧ ∀ i ∈ inputs,bits i = true := by
  induction inputs generalizing base with
  | nil => simp
  | cons i rest ih =>
    simp only [List.foldl_cons,ih,Bool.and_eq_true,List.mem_cons,forall_eq_or_imp,and_assoc]

theorem append_and_rows {n k : ℕ} (C : Circuit) (rows : Fin k → List ℕ)
    (basis : FanInTwo C) (reads : ReadsBack (n+2) C)
    (rowValid : ∀ i a, a ∈ rows i → a < nextWire (n+2) C) :
    ∃ (D : Circuit) (out : Fin k → ℕ), FanInTwo D ∧ ReadsBack (n+2) D ∧ C.gates <+: D.gates ∧
      notCount D = notCount C ∧ D.size = C.size + (∑ i : Fin k, (rows i).length) ∧
      (∀ i, out i < nextWire (n+2) D) ∧
      ∀ (x : Input n) i, value D (withConstants x) (out i) = true ↔
        ∀ a ∈ rows i, value C (withConstants x) a = true := by
  induction k generalizing C with
  | zero =>
    exact ⟨C,Fin.elim0,basis,reads,List.prefix_rfl,rfl,by simp,fun i => Fin.elim0 i,
      fun _ i => Fin.elim0 i⟩
  | succ k ih =>
    let first := foldBinary (n+2) true C (n+1) (rows 0)
    have zeroLive : n+1 < nextWire (n+2) C := by unfold nextWire; omega
    obtain ⟨hBasis,hReads,hLive,hSize,hNot,hEval⟩ :=
      foldBinary_spec (n+2) true C (n+1) (rows 0) basis reads zeroLive (rowValid 0)
    have firstPrefix : C.gates <+: first.1.gates := by
      unfold first
      apply foldBinary_prefix
    have tailValid (i : Fin k) (a : ℕ) (ha : a ∈ rows i.succ) :
        a < nextWire (n+2) first.1 :=
      (rowValid i.succ a ha).trans_le (nextWire_le_of_prefix firstPrefix)
    obtain ⟨D,tail,dBasis,dReads,dPrefix,dNot,dSize,dLive,dEval⟩ :=
      ih first.1 (fun i => rows i.succ) hBasis hReads tailValid
    let out : Fin (k+1) → ℕ := Fin.cases first.2 tail
    refine ⟨D,out,dBasis,dReads,firstPrefix.trans dPrefix,dNot.trans hNot,?_,?_,?_⟩
    · rw [dSize,Fin.sum_univ_succ]
      change first.1.size = C.size + (rows 0).length at hSize
      rw [hSize,Nat.add_assoc]
    · intro i
      refine Fin.cases ?_ (fun j => dLive j) i
      exact hLive.trans_le (nextWire_le_of_prefix dPrefix)
    · intro x i
      refine Fin.cases ?_ (fun j => ?_) i
      · change value D (withConstants x) first.2 = true ↔ _
        have live : first.2 < nextWire (withConstants x).length first.1 := by
          simpa only [withConstants_length] using hLive
        rw [value_of_prefix dPrefix live]
        change value (foldBinary (n+2) true C (n+1) (rows 0)).1 (withConstants x)
          (foldBinary (n+2) true C (n+1) (rows 0)).2 = true ↔ _
        rw [(hEval (withConstants x) (withConstants_length x)).2,true_value]
        simp only [binaryValue,ite_true,fold_and_true,true_and]
      · change value D (withConstants x) (tail j) = true ↔ _
        rw [dEval x j]
        constructor
        · intro H a mem
          exact ((hEval (withConstants x) (withConstants_length x)).1 a
            (rowValid j.succ a mem)).symm.trans (H a mem)
        · intro H a mem
          exact ((hEval (withConstants x) (withConstants_length x)).1 a
            (rowValid j.succ a mem)).trans (H a mem)

end Lib1436Compile

namespace Lib1518Compile
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket PEqualNP.Outside.L_lib_1522_aux.Source

theorem pair_bank {n : Nat} {α : Type} [Fintype α] (C : Circuit) (conj : Bool)
    (a b : α → Nat) (hf : FanInTwo C) (hr : ReadsBack (n+2) C)
    (ha : ∀ i,a i < nextWire (n+2) C) (hb : ∀ i,b i < nextWire (n+2) C) :
    ∃ (D : Circuit) (tap : α → Nat),FanInTwo D ∧ ReadsBack (n+2) D ∧
      C.gates <+: D.gates ∧ notCount D = notCount C ∧ D.size = C.size+Fintype.card α ∧
      (∀ i,tap i < nextWire (n+2) D) ∧
      ∀ (x : Input n) i,value D (withConstants x) (tap i) =
        if conj then value C (withConstants x) (a i) && value C (withConstants x) (b i)
        else value C (withConstants x) (a i) || value C (withConstants x) (b i) := by
  classical
  let e := Fintype.equivFin α
  let gates (j : Fin (Fintype.card α)) : Gate :=
    ⟨if conj then .and else .or,[a (e.symm j),b (e.symm j)]⟩
  let D := appendFamily C gates
  have gp : ∀ j i,i ∈ (gates j).inputs → i < nextWire (n+2) C := by
    intro j i hi
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact ha _
    · exact hb _
  refine ⟨D,fun i=>nextWire (n+2) C+(e i).val,?_,appendFamily_readsBack hr gp,
    appendFamily_prefix C gates,?_,appendFamily_size C gates,?_,?_⟩
  · apply appendFamily_fanInTwo hf
    intro j
    cases conj <;> simp [gates,GateShape]
  · apply appendFamily_notCount_eq
    intro j
    cases conj <;> simp [gates]
  · intro i
    have hi := (e i).isLt
    have hs : D.size = C.size+Fintype.card α := appendFamily_size C gates
    change nextWire (n+2) C+(e i).val < nextWire (n+2) D
    unfold nextWire
    omega
  · intro x i
    have hv := appendFamily_new (C := C) (gate := gates) (x := withConstants x)
      (by simpa only [withConstants_length] using gp) (e i)
    cases conj <;>
      simpa [D,withConstants_length,gates,GateOp.eval] using hv

theorem or_rows {n : Nat} {α : Type} [Fintype α] (C : Circuit) (rows : α → List Nat)
    (hf : FanInTwo C) (hr : ReadsBack (n+2) C)
    (hl : ∀ i a,a ∈ rows i → a < nextWire (n+2) C) :
    ∃ (D : Circuit) (tap : α → Nat),FanInTwo D ∧ ReadsBack (n+2) D ∧
      C.gates <+: D.gates ∧ notCount D = notCount C ∧
      D.size = C.size+∑ i,(rows i).length ∧
      (∀ i,tap i < nextWire (n+2) D) ∧
      ∀ (x : Input n) i,value D (withConstants x) (tap i) = true ↔
        ∃ a ∈ rows i,value C (withConstants x) a = true := by
  classical
  let e := Fintype.equivFin α
  obtain ⟨D,t,df,dr,dp,dn,ds,dl,dv⟩ := append_or_rows C (fun i=>rows (e.symm i)) hf hr
    (fun i=>hl (e.symm i))
  refine ⟨D,fun i=>t (e i),df,dr,dp,dn,?_,fun i=>dl (e i),?_⟩
  · rw [ds]
    congr 1
    exact e.symm.sum_comp (fun i=>(rows i).length)
  · intro x i
    simpa using dv x (e i)


end Lib1518Compile

namespace Lib1522Products
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket PEqualNP.Outside.L_lib_1522_aux.Source

theorem prefix_bank {n s : Nat} (C : Circuit) (a : Fin s → Nat)
    (hf : FanInTwo C) (hr : ReadsBack (n+2) C)
    (ha : ∀ i, a i < nextWire (n+2) C) :
    ∃ (D : Circuit) (p : Nat → Nat),
      FanInTwo D ∧ ReadsBack (n+2) D ∧ C.gates <+: D.gates ∧
      notCount D = notCount C ∧ D.size = C.size+s ∧
      (∀ j, j ≤ s → p j < nextWire (n+2) D) ∧
      ∀ (x : Input n) j, j ≤ s →
        (value D (withConstants x) (p j) = true ↔
          ∀ i : Fin s, i.val < j → value C (withConstants x) (a i) = true) := by
  have build : ∀ k, k ≤ s →
      ∃ (D : Circuit) (p : Nat → Nat),
        FanInTwo D ∧ ReadsBack (n+2) D ∧ C.gates <+: D.gates ∧
        notCount D = notCount C ∧ D.size = C.size+k ∧
        (∀ j, j ≤ k → p j < nextWire (n+2) D) ∧
        ∀ (x : Input n) j, j ≤ k →
          (value D (withConstants x) (p j) = true ↔
            ∀ i : Fin s, i.val < j → value C (withConstants x) (a i) = true) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨C, fun _ => n+1, hf, hr, (by exact ⟨[], by simp⟩), rfl, by omega, ?_, ?_⟩
      · intro j hj
        change n+1 < n+2+C.size
        omega
      · intro x j hj
        have hj0 : j = 0 := by omega
        subst j
        change value C (withConstants x) (n+1) = true ↔ _
        rw [true_value]
        simp
    | succ k ih =>
      intro hks
      have hk : k < s := by omega
      obtain ⟨D,p,df,dr,dp,dn,ds,dl,dv⟩ := ih (by omega)
      have al : a ⟨k,hk⟩ < nextWire (n+2) D :=
        (ha _).trans_le (nextWire_le_of_prefix dp)
      let E := appendAnd D (p k) (a ⟨k,hk⟩)
      let q (j : Nat) := if j = k+1 then nextWire (n+2) D else p j
      have ep : D.gates <+: E.gates := appendGate_prefix D _
      have es : E.size = D.size+1 := appendGate_size D _
      have en : notCount E = notCount C := by
        change notCount (appendAnd D (p k) (a ⟨k,hk⟩)) = _
        rw [appendAnd_notCount]
        exact dn
      refine ⟨E,q,appendAnd_fanInTwo df,appendAnd_readsBack dr (dl k le_rfl) al,
        dp.trans ep,en,by omega,?_,?_⟩
      · intro j hj
        by_cases he : j = k+1
        · simp only [q,if_pos he]
          unfold nextWire
          omega
        · simp only [q,if_neg he]
          exact (dl j (by omega)).trans_le (nextWire_le_of_prefix ep)
      · intro x j hj
        by_cases he : j = k+1
        · subst j
          simp only [q,if_pos rfl]
          have ev : value E (withConstants x) (nextWire (n+2) D) =
              (value D (withConstants x) (p k) && value D (withConstants x) (a ⟨k,hk⟩)) := by
            simpa only [withConstants_length] using
              appendAnd_new D (withConstants x) (p k) (a ⟨k,hk⟩)
          rw [ev,Bool.and_eq_true,dv x k le_rfl]
          rw [value_of_prefix dp (by simpa only [withConstants_length] using ha ⟨k,hk⟩)]
          constructor
          · rintro ⟨hp,hkval⟩ i hi
            by_cases hik : i.val < k
            · exact hp i hik
            · have hi' : i = ⟨k,hk⟩ := by
                apply Fin.ext
                change i.val = k
                omega
              simpa only [hi'] using hkval
          · intro h
            exact ⟨fun i hi => h i (by omega),h ⟨k,hk⟩ (by simp)⟩
        · simp only [q,if_neg he]
          rw [value_of_prefix ep (by simpa only [withConstants_length] using dl j (by omega))]
          exact dv x j (by omega)
  exact build s le_rfl

end Lib1522Products

namespace Lib1522Products
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket PEqualNP.Outside.L_lib_1522_aux.Source

def reverse {s : Nat} (i : Fin s) : Fin s := ⟨s-1-i.val, by have := i.isLt; omega⟩

theorem reverse_reverse {s : Nat} (i : Fin s) : reverse (reverse i) = i := by
  apply Fin.ext
  have := i.isLt
  dsimp [reverse]
  omega

theorem allExceptAND {n s : Nat} (C : Circuit) (a : Fin s → Nat)
    (hf : FanInTwo C) (hr : ReadsBack (n+2) C)
    (ha : ∀ i, a i < nextWire (n+2) C) :
    ∃ (D : Circuit) (full : Nat) (omitTap : Fin s → Nat),
      FanInTwo D ∧ ReadsBack (n+2) D ∧ C.gates <+: D.gates ∧
      notCount D = notCount C ∧ D.size ≤ C.size+3*s ∧
      full < nextWire (n+2) D ∧ (∀ i, omitTap i < nextWire (n+2) D) ∧
      (∀ x : Input n, value D (withConstants x) full = true ↔
        ∀ i, value C (withConstants x) (a i) = true) ∧
      ∀ (x : Input n) i, value D (withConstants x) (omitTap i) = true ↔
        ∀ j, j ≠ i → value C (withConstants x) (a j) = true := by
  obtain ⟨A,p,af,ar,ap,an,asz,pl,pv⟩ := prefix_bank C a hf hr ha
  have al : ∀ i, a i < nextWire (n+2) A :=
    fun i => (ha i).trans_le (nextWire_le_of_prefix ap)
  obtain ⟨B,q,bf,br,bp,bn,bsz,ql,qv⟩ := prefix_bank A (fun i => a (reverse i)) af ar
    (fun i => al (reverse i))
  have lp (i : Fin s) : p i.val < nextWire (n+2) B :=
    (pl i.val (Nat.le_of_lt i.isLt)).trans_le (nextWire_le_of_prefix bp)
  have lq (i : Fin s) : q (s-1-i.val) < nextWire (n+2) B := ql _ (by omega)
  obtain ⟨D,omitTap,df,dr,dp,dn,dsz,dl,dv⟩ := Lib1518Compile.pair_bank B true
    (fun i : Fin s => p i.val) (fun i => q (s-1-i.val)) bf br lp lq
  have prefix_sem (x : Input n) (i : Fin s) :
      value B (withConstants x) (p i.val) = true ↔
        ∀ j : Fin s, j.val < i.val → value C (withConstants x) (a j) = true := by
    rw [value_of_prefix bp (by simpa only [withConstants_length] using pl i.val (Nat.le_of_lt i.isLt))]
    exact pv x i.val (Nat.le_of_lt i.isLt)
  have suffix_sem (x : Input n) (i : Fin s) :
      value B (withConstants x) (q (s-1-i.val)) = true ↔
        ∀ j : Fin s, i.val < j.val → value C (withConstants x) (a j) = true := by
    rw [qv x (s-1-i.val) (by omega)]
    constructor
    · intro h j hij
      have hj : (reverse j).val < s-1-i.val := by
        have := j.isLt
        dsimp [reverse]
        omega
      have hv := h (reverse j) hj
      rw [reverse_reverse] at hv
      rw [value_of_prefix ap (by simpa only [withConstants_length] using ha j)] at hv
      exact hv
    · intro h j hj
      have hj' : i.val < (reverse j).val := by
        dsimp [reverse]
        omega
      rw [value_of_prefix ap (by simpa only [withConstants_length] using ha (reverse j))]
      exact h (reverse j) hj'
  refine ⟨D,p s,omitTap,df,dr,ap.trans (bp.trans dp),dn.trans (bn.trans an),?_,?_,dl,?_,?_⟩
  · have hs : D.size = B.size+s := by simpa using dsz
    omega
  · exact (pl s le_rfl).trans_le (nextWire_le_of_prefix (bp.trans dp))
  · intro x
    rw [value_of_prefix (bp.trans dp) (by simpa only [withConstants_length] using pl s le_rfl)]
    rw [pv x s le_rfl]
    constructor
    · intro h i
      exact h i i.isLt
    · intro h i hi
      exact h i
  · intro x i
    rw [dv]
    simp only [ite_true,Bool.and_eq_true]
    rw [prefix_sem,suffix_sem]
    constructor
    · rintro ⟨hlo,hhi⟩ j hji
      by_cases hj : j.val < i.val
      · exact hlo j hj
      · have hne : j.val ≠ i.val := fun he => hji (Fin.ext he)
        exact hhi j (by omega)
    · intro h
      constructor
      · intro j hj
        exact h j (by intro he; subst j; omega)
      · intro j hj
        exact h j (by intro he; subst j; omega)

end Lib1522Products

namespace Lib1522Products
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket PEqualNP.Outside.L_lib_1522_aux.Source

theorem products_family {n d m : Nat} (C : Circuit) (a : Fin d → Fin m → Nat)
    (hf : FanInTwo C) (hr : ReadsBack (n+2) C)
    (ha : ∀ i j, a i j < nextWire (n+2) C) :
    ∃ (D : Circuit) (full : Fin d → Nat) (omitTap : Fin d → Fin m → Nat),
      FanInTwo D ∧ ReadsBack (n+2) D ∧ C.gates <+: D.gates ∧
      notCount D = notCount C ∧ D.size ≤ C.size+3*d*m ∧
      (∀ i, full i < nextWire (n+2) D) ∧ (∀ i j, omitTap i j < nextWire (n+2) D) ∧
      (∀ (x : Input n) i, value D (withConstants x) (full i) = true ↔
        ∀ j, value C (withConstants x) (a i j) = true) ∧
      ∀ (x : Input n) i j, value D (withConstants x) (omitTap i j) = true ↔
        ∀ l, l ≠ j → value C (withConstants x) (a i l) = true := by
  induction d generalizing C with
  | zero =>
    refine ⟨C,Fin.elim0,fun i => Fin.elim0 i,hf,hr,(by exact ⟨[], by simp⟩),rfl,by simp,?_,?_,?_,?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i j
      exact Fin.elim0 i
    · intro x i
      exact Fin.elim0 i
    · intro x i j
      exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨A,f,o,af,ar,ap,an,asz,fl,ol,fv,ov⟩ :=
      ih C (fun i : Fin d => a i.succ) hf hr (fun i j => ha i.succ j)
    have al : ∀ j, a 0 j < nextWire (n+2) A :=
      fun j => (ha 0 j).trans_le (nextWire_le_of_prefix ap)
    obtain ⟨D,h,e,df,dr,dp,dn,dsz,hl,el,hv,ev⟩ := allExceptAND A (a 0) af ar al
    let full : Fin (d+1) → Nat := Fin.cases h f
    let omitTap : Fin (d+1) → Fin m → Nat := Fin.cases e o
    refine ⟨D,full,omitTap,df,dr,ap.trans dp,dn.trans an,?_,?_,?_,?_,?_⟩
    · nlinarith
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hl
      · exact (fl j).trans_le (nextWire_le_of_prefix dp)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact el
      · intro l
        exact (ol j l).trans_le (nextWire_le_of_prefix dp)
    · intro x i
      refine Fin.cases ?_ (fun j => ?_) i
      · change value D (withConstants x) h = true ↔ _
        rw [hv x]
        apply forall_congr'
        intro l
        rw [value_of_prefix ap (by simpa only [withConstants_length] using ha 0 l)]
      · change value D (withConstants x) (f j) = true ↔ _
        rw [value_of_prefix dp (by simpa only [withConstants_length] using fl j)]
        exact fv x j
    · intro x i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro l
        change value D (withConstants x) (e l) = true ↔ _
        rw [ev x l]
        apply forall_congr'
        intro z
        rw [value_of_prefix ap (by simpa only [withConstants_length] using ha 0 z)]
      · intro l
        change value D (withConstants x) (o j l) = true ↔ _
        rw [value_of_prefix dp (by simpa only [withConstants_length] using ol j l)]
        exact ov x j l

end Lib1522Products

namespace Lib1522Circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket PEqualNP.Outside.L_lib_1522_aux.Source
open Lib1522Model Lib1522Permissions

lemma keep {n : Nat} {C D : Circuit} (hp : C.gates <+: D.gates)
    {w : Nat} (hw : w < nextWire (n+2) C) (x : Input n) :
    value D (withConstants x) w = value C (withConstants x) w :=
  value_of_prefix hp (by simpa only [withConstants_length] using hw)

lemma raw_live {n : Nat} (C : Circuit) (i : Fin n) : i.val < nextWire (n+2) C := by
  have := i.isLt
  unfold nextWire
  omega

theorem local_bank (d m : Nat) :
    ∃ (C : Circuit) (a b f : Fin d → Nat)
      (u : Fin d → Fin m → Bool → Nat) (ex : Fin d → Fin m → Nat),
      FanInTwo C ∧ ReadsBack (width d m+width d m+2) C ∧ notCount C = 0 ∧
      C.size ≤ 8*d*m+3*d ∧
      (∀ i,a i < nextWire (width d m+width d m+2) C) ∧
      (∀ i,b i < nextWire (width d m+width d m+2) C) ∧
      (∀ i,f i < nextWire (width d m+width d m+2) C) ∧
      (∀ i j c,u i j c < nextWire (width d m+width d m+2) C) ∧
      (∀ i j,ex i j < nextWire (width d m+width d m+2) C) ∧
      (∀ (x : Input (width d m+width d m)) i,
        value C (withConstants x) (a i) = true ↔ A (I (d := d) (m := m) x i) (O (d := d) (m := m) x i)) ∧
      (∀ (x : Input (width d m+width d m)) i,
        value C (withConstants x) (b i) = true ↔ B (I (d := d) (m := m) x i) (O (d := d) (m := m) x i)) ∧
      (∀ (x : Input (width d m+width d m)) i,
        value C (withConstants x) (f i) = true ↔ A (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) ∨ B (I (d := d) (m := m) x i) (O (d := d) (m := m) x i)) ∧
      (∀ (x : Input (width d m+width d m)) i j c,
        value C (withConstants x) (u i j c) = true ↔ Orient (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) j c) ∧
      ∀ (x : Input (width d m+width d m)) i j,
        value C (withConstants x) (ex i j) = true ↔ ∀ l,l ≠ j → H (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) l := by
  classical
  let n := width d m+width d m
  obtain ⟨C1,u,cf1,cr1,cp1,cn1,cs1,ul,uv⟩ := Lib1518Compile.pair_bank (n := n)
    emptyCircuit true
    (fun z : Fin d × (Fin m × Bool) => (one (z.1,some z.2)).val)
    (fun z : Fin d × (Fin m × Bool) => (zero (z.1,some (z.2.1,!z.2.2))).val)
    emptyCircuit_fanInTwo (emptyCircuit_readsBack _)
    (fun z=>raw_live _ _) (fun z=>raw_live _ _)
  have uval (x : Input n) (i : Fin d) (j : Fin m) (c : Bool) :
      value C1 (withConstants x) (u (i,j,c)) = true ↔ Orient (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) j c := by
    rw [uv]
    simp only [ite_true,Bool.and_eq_true,input_value,Orient,I,O]
  obtain ⟨C2,h,cf2,cr2,cp2,cn2,cs2,hl,hv⟩ := Lib1518Compile.pair_bank C1 false
    (fun z : Fin d × Fin m => u (z.1,z.2,false))
    (fun z : Fin d × Fin m => u (z.1,z.2,true)) cf1 cr1 (fun z=>ul _) (fun z=>ul _)
  have hval (x : Input n) (i : Fin d) (j : Fin m) :
      value C2 (withConstants x) (h (i,j)) = true ↔ H (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) j := by
    rw [hv]
    simp only [Bool.false_eq_true,ite_false,Bool.or_eq_true,uval,H]
  obtain ⟨C3,allH,ex,cf3,cr3,cp3,cn3,cs3,allHL,exL,allHV,exV⟩ :=
    Lib1522Products.products_family C2 (fun i j=>h (i,j)) cf2 cr2 (fun i j=>hl _)
  have allHval (x : Input n) (i : Fin d) :
      value C3 (withConstants x) (allH i) = true ↔ ∀ j,H (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) j := by
    rw [allHV]
    exact forall_congr' (fun j=>hval x i j)
  have exval (x : Input n) (i : Fin d) (j : Fin m) :
      value C3 (withConstants x) (ex i j) = true ↔ ∀ l,l ≠ j → H (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) l := by
    rw [exV]
    exact forall_congr' (fun l=>imp_congr_right (fun _=>hval x i l))
  let rows (i : Fin d) : List Nat := (zero (d := d) (m := m) (i,none)).val ::
    (List.ofFn (fun j : Fin m => (one (i,some (j,false))).val) ++
     List.ofFn (fun j : Fin m => (one (i,some (j,true))).val))
  have rl : ∀ i w,w ∈ rows i → w < nextWire (n+2) C3 := by
    intro i w hw
    simp only [rows,List.mem_cons,List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · exact raw_live _ _
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw;exact raw_live _ _
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw;exact raw_live _ _
  obtain ⟨C4,a,cf4,cr4,cp4,cn4,cs4,al,av⟩ :=
    Lib1436Compile.append_and_rows C3 rows cf3 cr3 rl
  have aval (x : Input n) (i : Fin d) :
      value C4 (withConstants x) (a i) = true ↔ A (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) := by
    rw [av]
    constructor
    · intro hh
      refine ⟨?_,fun j=>⟨?_,?_⟩⟩
      · have hz := hh (zero (d := d) (m := m) (i,none)).val (by simp [rows])
        simpa only [input_value,O] using hz
      · have hm : (one (i,some (j,false))).val ∈ rows i := by
          simp only [rows,List.mem_cons,List.mem_append]
          exact Or.inr (Or.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))
        simpa only [input_value,I] using hh _ hm
      · have hm : (one (i,some (j,true))).val ∈ rows i := by
          simp only [rows,List.mem_cons,List.mem_append]
          exact Or.inr (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))
        simpa only [input_value,I] using hh _ hm
    · rintro ⟨hc,hj⟩ w hw
      simp only [rows,List.mem_cons,List.mem_append] at hw
      rcases hw with rfl | hw | hw
      · simpa only [input_value,O] using hc
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
        simpa only [input_value,I] using (hj j).1
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
        simpa only [input_value,I] using (hj j).2
  obtain ⟨C5,b,cf5,cr5,cp5,cn5,cs5,bl,bv⟩ := Lib1518Compile.pair_bank C4 true
    (fun i : Fin d => (one (d := d) (m := m) (i,none)).val) allH cf4 cr4
    (fun i=>raw_live _ _) (fun i=>(allHL i).trans_le (nextWire_le_of_prefix cp4))
  have bval (x : Input n) (i : Fin d) :
      value C5 (withConstants x) (b i) = true ↔ B (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) := by
    rw [bv]
    simp only [ite_true,Bool.and_eq_true,input_value]
    rw [keep cp4 (allHL i) x,allHval]
    rfl
  obtain ⟨C6,f,cf6,cr6,cp6,cn6,cs6,fl,fv⟩ := Lib1518Compile.pair_bank C5 false
    a b cf5 cr5 (fun i=>(al i).trans_le (nextWire_le_of_prefix cp5)) bl
  have p46 := cp5.trans cp6
  have p36 := cp4.trans p46
  have p16 := cp2.trans (cp3.trans p36)
  refine ⟨C6,a,b,f,(fun i j c=>u (i,j,c)),ex,cf6,cr6,?_,?_,
    (fun i=>(al i).trans_le (nextWire_le_of_prefix p46)),
    (fun i=>(bl i).trans_le (nextWire_le_of_prefix cp6)),fl,
    (fun i j c=>(ul (i,j,c)).trans_le (nextWire_le_of_prefix p16)),
    (fun i j=>(exL i j).trans_le (nextWire_le_of_prefix p36)),?_,?_,?_,?_,?_⟩
  · exact cn6.trans (cn5.trans (cn4.trans (cn3.trans (cn2.trans (cn1.trans rfl)))))
  · have s1 : C1.size = 2*d*m := by simpa [emptyCircuit,Circuit.size,Fintype.card_prod,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using cs1
    have s2 : C2.size = C1.size+d*m := by simpa using cs2
    have hlen : ∀ i,(rows i).length = 2*m+1 := by
      intro i
      simp only [rows,List.length_cons,List.length_append,List.length_ofFn]
      omega
    have s4 : C4.size = C3.size+d*(2*m+1) := by simpa only [hlen,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using cs4
    have s5 : C5.size = C4.size+d := by simpa using cs5
    have s6 : C6.size = C5.size+d := by simpa using cs6
    nlinarith
  · intro x i
    rw [keep p46 (al i) x]
    exact aval x i
  · intro x i
    rw [keep cp6 (bl i) x]
    exact bval x i
  · intro x i
    rw [fv]
    simp only [Bool.false_eq_true,ite_false,Bool.or_eq_true]
    rw [keep cp5 (al i) x,aval,bval]
  · intro x i j c
    rw [keep p16 (ul (i,j,c)) x]
    exact uval x i j c
  · intro x i j
    rw [keep p36 (exL i j) x]
    exact exval x i j

end Lib1522Circuit

namespace Lib1522Circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket PEqualNP.Outside.L_lib_1522_aux.Source
open Lib1522Model Lib1522Permissions

def Other {d m : Nat} (x : Input (width d m + width d m)) (i : Fin d) : Prop :=
  ∀ j, j ≠ i → A (I (d := d) (m := m) x j) (O (d := d) (m := m) x j) ∨ B (I (d := d) (m := m) x j) (O (d := d) (m := m) x j)

def Answer {d m : Nat} (x : Input (width d m + width d m))
    (v : V d m) (c : Bool) : Prop :=
  Other x v.1 ∧ match v.2 with
    | none => if c then B (I (d := d) (m := m) x v.1) (O (d := d) (m := m) x v.1) else A (I (d := d) (m := m) x v.1) (O (d := d) (m := m) x v.1)
    | some (j,b) => if c then A (I (d := d) (m := m) x v.1) (O (d := d) (m := m) x v.1) ∨
        (Rest (I (d := d) (m := m) x v.1) (O (d := d) (m := m) x v.1) j ∧ Orient (I (d := d) (m := m) x v.1) (O (d := d) (m := m) x v.1) j b)
      else Rest (I (d := d) (m := m) x v.1) (O (d := d) (m := m) x v.1) j ∧ Orient (I (d := d) (m := m) x v.1) (O (d := d) (m := m) x v.1) j (!b)

theorem postprocess {d m : Nat} (C : Circuit)
    (a b f : Fin d → Nat) (u : Fin d → Fin m → Bool → Nat) (ex : Fin d → Fin m → Nat)
    (hf : FanInTwo C) (hr : ReadsBack (width d m + width d m+2) C)
    (hn : notCount C = 0)
    (ha : ∀ i, a i < nextWire (width d m + width d m+2) C)
    (hb : ∀ i, b i < nextWire (width d m + width d m+2) C)
    (hl : ∀ i, f i < nextWire (width d m + width d m+2) C)
    (hu : ∀ i j c, u i j c < nextWire (width d m + width d m+2) C)
    (he : ∀ i j, ex i j < nextWire (width d m + width d m+2) C)
    (av : ∀ (x : Input (width d m + width d m)) (i : Fin d), value C (withConstants x) (a i) = true ↔ A (I (d := d) (m := m) x i) (O (d := d) (m := m) x i))
    (bv : ∀ (x : Input (width d m + width d m)) (i : Fin d), value C (withConstants x) (b i) = true ↔ B (I (d := d) (m := m) x i) (O (d := d) (m := m) x i))
    (fv : ∀ (x : Input (width d m + width d m)) (i : Fin d), value C (withConstants x) (f i) = true ↔ A (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) ∨ B (I (d := d) (m := m) x i) (O (d := d) (m := m) x i))
    (uv : ∀ (x : Input (width d m + width d m)) (i : Fin d) (j : Fin m) (c : Bool), value C (withConstants x) (u i j c) = true ↔ Orient (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) j c)
    (ev : ∀ (x : Input (width d m + width d m)) (i : Fin d) (j : Fin m), value C (withConstants x) (ex i j) = true ↔ ∀ l, l ≠ j → H (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) l) :
    ∃ (D : Circuit) (tap : V d m → Bool → Nat),
      FanInTwo D ∧ ReadsBack (width d m + width d m+2) D ∧ notCount D = 0 ∧
      D.output < nextWire (width d m + width d m+2) D ∧
      D.size ≤ C.size+5*d*m+6*d ∧
      (∀ v c, tap v c < nextWire (width d m + width d m+2) D) ∧
      (∀ (x : Input (width d m + width d m)), value D (withConstants x) D.output = true ↔ ∀ i : Fin d, A (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) ∨ B (I (d := d) (m := m) x i) (O (d := d) (m := m) x i)) ∧
      ∀ (x : Input (width d m + width d m)) (v : V d m) (c : Bool), value D (withConstants x) (tap v c) = true ↔ Answer x v c := by
  classical
  let n := width d m + width d m
  obtain ⟨C1,full,other,h1f,h1r,p1,h1n,h1s,hfull,hother,vfull,vother⟩ :=
    Lib1522Products.allExceptAND C f hf hr hl
  have live1 {w : Nat} (hw : w < nextWire (n+2) C) : w < nextWire (n+2) C1 :=
    hw.trans_le (nextWire_le_of_prefix p1)
  obtain ⟨C2,ca,h2f,h2r,p2,h2n,h2s,hca,vca⟩ :=
    Lib1518Compile.pair_bank C1 true other a h1f h1r hother (fun i => live1 (ha i))
  have p12 := p1.trans p2
  have live2 {w : Nat} (hw : w < nextWire (n+2) C) : w < nextWire (n+2) C2 :=
    hw.trans_le (nextWire_le_of_prefix p12)
  obtain ⟨C3,cb,h3f,h3r,p3,h3n,h3s,hcb,vcb⟩ :=
    Lib1518Compile.pair_bank C2 true other b h2f h2r
      (fun i => (hother i).trans_le (nextWire_le_of_prefix p2)) (fun i => live2 (hb i))
  have p123 := p12.trans p3
  have p23 := p2.trans p3
  obtain ⟨C4,ce,h4f,h4r,p4,h4n,h4s,hce,vce⟩ :=
    Lib1518Compile.pair_bank C3 true other (fun i => (one (m := m) (i,none)).val) h3f h3r
      (fun i => (hother i).trans_le (nextWire_le_of_prefix p23))
      (fun i => by have hi := (one (m := m) (i,none)).isLt; unfold nextWire; omega)
  have p1234 := p123.trans p4
  have p234 := p23.trans p4
  obtain ⟨C5,ep,h5f,h5r,p5,h5n,h5s,hep,vep⟩ :=
    Lib1518Compile.pair_bank C4 true (fun z : Fin d × Fin m => ce z.1)
      (fun z => ex z.1 z.2) h4f h4r (fun z => hce z.1)
      (fun z => (he z.1 z.2).trans_le (nextWire_le_of_prefix p1234))
  have p12345 := p1234.trans p5
  obtain ⟨C6,g,h6f,h6r,p6,h6n,h6s,hg,vg⟩ :=
    Lib1518Compile.pair_bank C5 true (fun z : (Fin d × Fin m) × Bool => ep z.1)
      (fun z => u z.1.1 z.1.2 z.2) h5f h5r (fun z => hep z.1)
      (fun z => (hu z.1.1 z.1.2 z.2).trans_le (nextWire_le_of_prefix p12345))
  have p3456 := p3.trans (p4.trans (p5.trans p6))
  obtain ⟨C7,l,h7f,h7r,p7,h7n,h7s,hlast,vl⟩ :=
    Lib1518Compile.pair_bank C6 false (fun z : (Fin d × Fin m) × Bool => ca z.1.1) g h6f h6r
      (fun z => (hca z.1.1).trans_le (nextWire_le_of_prefix p3456)) hg
  have p27 := p3456.trans p7
  have p37 := p4.trans (p5.trans (p6.trans p7))
  have p17 := p2.trans p27
  have hfull7 := hfull.trans_le (nextWire_le_of_prefix p17)
  have hca7 i := (hca i).trans_le (nextWire_le_of_prefix p27)
  have hcb7 i := (hcb i).trans_le (nextWire_le_of_prefix p37)
  have hg7 z := (hg z).trans_le (nextWire_le_of_prefix p7)
  let tap (v : V d m) (c : Bool) : Nat := match v.2 with
    | none => if c then cb v.1 else ca v.1
    | some (j,b) => if c then l ((v.1,j),b) else g ((v.1,j),!b)
  refine ⟨withOutput C7 full,tap,?_,?_,?_,hfull7,?_,?_,?_,?_⟩
  · exact h7f
  · exact h7r
  · exact h7n.trans (h6n.trans (h5n.trans (h4n.trans (h3n.trans (h2n.trans (h1n.trans hn))))))
  · change C7.size ≤ C.size+5*d*m+6*d
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h2s h3s h4s h5s h6s h7s
    nlinarith
  · rintro ⟨i,v⟩ c
    change tap (i,v) c < nextWire (n+2) C7
    cases v with
    | none =>
      cases c
      · exact hca7 i
      · exact hcb7 i
    | some p =>
      rcases p with ⟨j,b⟩
      cases c
      · exact hg7 _
      · exact hlast _
  · intro x
    change value C7 (withConstants x) full = true ↔ _
    rw [keep p17 hfull x,vfull]
    exact forall_congr' (fun i => fv x i)
  · intro x v c
    have vo i : value C1 (withConstants x) (other i) = true ↔ Other x i := by
      rw [vother]
      exact forall_congr' (fun j => imp_congr_right (fun _ => fv x j))
    have va i : value C7 (withConstants x) (ca i) = true ↔ Other x i ∧ A (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) := by
      rw [keep p27 (hca i) x,vca]
      simp only [ite_true,Bool.and_eq_true]
      rw [keep p1 (ha i) x,vo,av]
    have vb i : value C7 (withConstants x) (cb i) = true ↔ Other x i ∧ B (I (d := d) (m := m) x i) (O (d := d) (m := m) x i) := by
      rw [keep p37 (hcb i) x,vcb]
      simp only [ite_true,Bool.and_eq_true]
      rw [keep p2 (hother i) x,keep p12 (hb i) x,vo,bv]
    have ve z : value C5 (withConstants x) (ep z) = true ↔
        Other x z.1 ∧ Rest (I (d := d) (m := m) x z.1) (O (d := d) (m := m) x z.1) z.2 := by
      rw [vep]
      simp only [ite_true,Bool.and_eq_true]
      rw [vce]
      simp only [ite_true,Bool.and_eq_true]
      rw [keep p23 (hother z.1) x,keep p1234 (he z.1 z.2) x,vo,ev]
      rw [input_value]
      simp only [Rest,I,and_assoc]
    have vv z : value C7 (withConstants x) (g z) = true ↔
        Other x z.1.1 ∧ Rest (I (d := d) (m := m) x z.1.1) (O (d := d) (m := m) x z.1.1) z.1.2 ∧
          Orient (I (d := d) (m := m) x z.1.1) (O (d := d) (m := m) x z.1.1) z.1.2 z.2 := by
      rw [keep p7 (hg z) x,vg]
      simp only [ite_true,Bool.and_eq_true]
      rw [ve,keep p12345 (hu z.1.1 z.1.2 z.2) x,uv]
      tauto
    have vw z : value C7 (withConstants x) (l z) = true ↔
        Other x z.1.1 ∧ (A (I (d := d) (m := m) x z.1.1) (O (d := d) (m := m) x z.1.1) ∨
          (Rest (I (d := d) (m := m) x z.1.1) (O (d := d) (m := m) x z.1.1) z.1.2 ∧ Orient (I (d := d) (m := m) x z.1.1) (O (d := d) (m := m) x z.1.1) z.1.2 z.2)) := by
      rw [vl]
      simp only [Bool.false_eq_true,ite_false,Bool.or_eq_true]
      rw [←keep p7 ((hca z.1.1).trans_le (nextWire_le_of_prefix p3456)) x,←keep p7 (hg z) x,va,vv]
      tauto
    change value C7 (withConstants x) (tap v c) = true ↔ Answer x v c
    rcases v with ⟨i,v⟩
    cases v with
    | none =>
      cases c
      · exact va i
      · exact vb i
    | some p =>
      rcases p with ⟨j,b⟩
      cases c
      · exact vv ((i,j),!b)
      · exact vw ((i,j),b)

end Lib1522Circuit

namespace Lib1522Circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket PEqualNP.Outside.L_lib_1522_aux.Source
open Lib1522Model Lib1522Permissions

noncomputable def inputIO {d m : Nat} (P Q : Finset (V d m)) : Input (width d m + width d m) :=
  Fin.addCases (fun j => decide ((Fintype.equivFin (V d m)).symm j ∈ P))
    (fun j => decide ((Fintype.equivFin (V d m)).symm j ∈ Q))

theorem input_I {d m : Nat} (P Q : Finset (V d m)) : I (inputIO P Q) = Perm P := by
  classical
  funext i v
  apply propext
  change (Fin.addCases _ _ ((Fintype.equivFin (V d m) (i,v)).castAdd (width d m)) = true) ↔ _
  rw [Fin.addCases_left]
  simp [Perm]

theorem input_O {d m : Nat} (P Q : Finset (V d m)) : O (inputIO P Q) = Perm Q := by
  classical
  funext i v
  apply propext
  change (Fin.addCases _ _ (Fin.natAdd (width d m) (Fintype.equivFin (V d m) (i,v))) = true) ↔ _
  rw [Fin.addCases_right]
  simp [Perm]

theorem input_list {d m : Nat} (P Q : Finset (V d m)) :
    withConstants (inputIO P Q) =
      List.ofFn (fun h : Fin (width d m) => decide ((Fintype.equivFin (V d m)).symm h ∈ P)) ++
      List.ofFn (fun h : Fin (width d m) => decide ((Fintype.equivFin (V d m)).symm h ∈ Q)) ++ [false,true] := by
  classical
  change List.ofFn (Fin.append _ _) ++ [false,true] = _
  rw [List.ofFn_fin_append,List.append_assoc]

theorem answer_states {d m : Nat} (x : Input (width d m + width d m)) (v : V d m) (b : Bool) :
    Answer x v b ↔ ∃ s : Fin d → State m,
      (∀ i, Allowed (I x i) (O x i) (s i)) ∧ bit (s v.1) v.2 = b := by
  rw [product_forced (fun i s => Allowed (I x i) (O x i) s) v.1 (fun s => bit s v.2 = b)]
  have ho : (∀ j, j ≠ v.1 → ∃ s, Allowed (I x j) (O x j) s) ↔ Other x v.1 := by
    exact forall_congr' (fun j => imp_congr_right (fun _ => exists_allowed _ _))
  rw [ho]
  rcases v with ⟨i,v⟩
  cases v with
  | none => rw [center_forced]; exact and_comm
  | some p => rcases p with ⟨j,c⟩; rw [leaf_forced]; exact and_comm

theorem compile (d m : Nat) :
    ∃ (C : Circuit) (tap : V d m → Bool → Nat),
      FanInTwo C ∧ ReadsBack (2*width d m+2) C ∧ notCount C = 0 ∧
      C.output < 2*width d m+2+C.size ∧ C.size ≤ 16*(width d m+1) ∧
      (∀ v b, tap v b < 2*width d m+2+C.size) ∧
      ∀ P Q : Finset (V d m),
        (value C (withConstants (inputIO P Q)) C.output = true ↔ ∃ X, Fits X P Q) ∧
        ∀ v b, value C (withConstants (inputIO P Q)) (tap v b) = true ↔
          ∃ X, Fits X P Q ∧ decide (v ∈ X) = b := by
  classical
  obtain ⟨C,a,b,f,u,ex,hf,hr,hn,hs,ha,hb,hl,hu,he,av,bv,fv,uv,ev⟩ := local_bank d m
  obtain ⟨D,tap,df,dr,dn,dl,ds,tl,dv,tv⟩ :=
    postprocess C a b f u ex hf hr hn ha hb hl hu he av bv fv uv ev
  refine ⟨D,tap,df,?_,dn,?_,?_,?_,?_⟩
  · simpa only [Nat.two_mul] using dr
  · simpa only [Nat.two_mul,nextWire] using dl
  · rw [width_eq]
    nlinarith [Nat.zero_le (d*m)]
  · simpa only [Nat.two_mul,nextWire] using tl
  · intro P Q
    constructor
    · rw [dv,fits_states (fun X => optimum_iff X)]
      rw [product_exists]
      simp only [exists_allowed,input_I,input_O]
    · intro v b
      rw [tv,answer_states]
      rcases v with ⟨i,v⟩
      rw [fits_forced_states (fun X => optimum_iff X)]
      simp only [input_I,input_O]

end Lib1522Circuit

end PEqualNP.Outside.L_lib_1522_aux

open PEqualNP.Outside.L_lib_1522_aux PEqualNP.Outside.L_lib_1522_aux.Source

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_1522 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (d m : Nat),
  let V := Fin d × Option (Fin m × Bool)
  let k := Fintype.card V
  let cover := fun (X : Finset V) => ∀ (i : Fin d) (j : Fin m),
    ((i,none) ∈ X ∨ (i,some (j,false)) ∈ X) ∧
    ((i,none) ∈ X ∨ (i,some (j,true)) ∈ X) ∧
    ((i,some (j,false)) ∈ X ∨ (i,some (j,true)) ∈ X)
  let cost := fun (X : Finset V) => X.sum (fun v => if v.2.isNone then m else 1)
  let optimum := fun (X : Finset V) => cover X ∧ ∀ Y, cover Y → cost X ≤ cost Y
  let word := fun (I O : Finset V) =>
    List.ofFn (fun h : Fin k => decide ((Fintype.equivFin V).symm h ∈ I)) ++
    List.ofFn (fun h : Fin k => decide ((Fintype.equivFin V).symm h ∈ O)) ++ [false,true]
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : V → Bool → Nat),
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) C ∧
    PEqualNP.NotBracket.notCount C=0 ∧ C.output < 2*k+2+C.size ∧ C.size ≤ 16*(k+1) ∧
    (∀ v b, tap v b < 2*k+2+C.size) ∧ ∀ I O : Finset V,
      let ws := C.wires (word I O)
      let fits := fun (X : Finset V) => optimum X ∧ X ⊆ I ∧ Finset.univ \ X ⊆ O
      (ws.getD C.output false=true ↔ ∃ X, fits X) ∧
      ∀ v b, ws.getD (tap v b) false=true ↔ ∃ X, fits X ∧ decide (v ∈ X)=b := by
  classical
  intro d m
  dsimp only
  have hall := Lib1522Circuit.compile d m
  unfold Lib1522Circuit.width Lib1522Model.V at hall
  simp only [Lib1522Circuit.input_list] at hall
  unfold Lib1522Permissions.Fits Lib1522Model.Optimum Lib1522Model.Cover Lib1522Model.Cost
    PEqualNP.Outside.L_lib_1522_aux.Source.value at hall
  convert hall using 1 <;> congr! <;> simp only [decide_eq_decide]
