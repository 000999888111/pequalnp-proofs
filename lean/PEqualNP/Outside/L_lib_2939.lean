import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2939

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def pin {k a : Nat} (h : 3*a ≤ k) (b : Fin 3) (i : Fin a) : Fin k :=
  ⟨b.val*a+i.val, by have hb := b.isLt; have hi := i.isLt; interval_cases b.val <;> omega⟩

theorem pin_inj {k a : Nat} (h : 3*a ≤ k) (b b' : Fin 3) (i i' : Fin a) :
    pin h b i = pin h b' i' ↔ b = b' ∧ i = i' := by
  constructor
  · intro he
    have he' := congrArg Fin.val he
    change b.val*a+i.val = b'.val*a+i'.val at he'
    have hi := i.isLt
    have hi' := i'.isLt
    fin_cases b <;> fin_cases b' <;> simp_all <;> omega
  · rintro ⟨rfl,rfl⟩
    rfl

def triple {k a : Nat} (h : 3*a ≤ k) (i j l : Fin a) : Finset (Fin k) :=
  {pin h 0 i, pin h 1 j, pin h 2 l}

theorem triple_card {k a : Nat} (h : 3*a ≤ k) (i j l : Fin a) :
    (triple h i j l).card = 3 := by
  have h01 : pin h 0 i ≠ pin h 1 j := by simp [pin_inj]
  have h02 : pin h 0 i ≠ pin h 2 l := by simp [pin_inj]
  have h12 : pin h 1 j ≠ pin h 2 l := by simp [pin_inj]
  simp [triple, Finset.card_insert_of_notMem, h01, h02, h12]

def rainbow {k : Nat} (N : Finset (Fin k)) (hole : Fin k → Option (Fin 3))
    (x : Fin k → Fin 3) : Prop :=
  ∀ c : Fin 3, ∃ i ∈ N, hole i ≠ some (x i) ∧ x i = c

def getColor {k : Nat} (N : Finset (Fin k)) (hole : Fin k → Option (Fin 3))
    (x : Fin k → Fin 3) (c : Fin 3) : Prop :=
  ∃ i ∈ N, hole i ≠ some (x i) ∧ x i = c

theorem rainbow_colors {k : Nat} (N : Finset (Fin k)) (hole : Fin k → Option (Fin 3))
    (x : Fin k → Fin 3) :
    rainbow N hole x ↔ getColor N hole x 0 ∧ getColor N hole x 1 ∧ getColor N hole x 2 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ c
    fin_cases c
    · exact h0
    · exact h1
    · exact h2

theorem getColor_triple {k a : Nat} (h : 3*a ≤ k) (i j l : Fin a)
    (hole : Fin k → Option (Fin 3)) (x : Fin k → Fin 3) (c : Fin 3) :
    getColor (triple h i j l) hole x c ↔
      (hole (pin h 0 i) ≠ some (x (pin h 0 i)) ∧ x (pin h 0 i) = c) ∨
      (hole (pin h 1 j) ≠ some (x (pin h 1 j)) ∧ x (pin h 1 j) = c) ∨
      (hole (pin h 2 l) ≠ some (x (pin h 2 l)) ∧ x (pin h 2 l) = c) := by
  simp only [getColor, triple, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp]
  aesop

abbrev Ordinary (a : Nat) := Fin a → Equiv.Perm (Fin a)

def ordinaryAnswer {k a : Nat} (h : 3*a ≤ k) (π : Ordinary a)
    (x : Fin k → Fin 3) : Prop :=
  ∃ i j : Fin a, rainbow (triple h i j (π i j)) (fun _ => none) x

noncomputable def ordinaryQuery {k a : Nat} (h : 3*a ≤ k) (i j l : Fin a) :
    Fin k → Fin 3 := fun v =>
  if v = pin h 0 i then 0 else if v = pin h 1 j ∨ v = pin h 2 l then 2 else 1

@[simp] theorem ordinaryQuery_anchor {k a : Nat} (h : 3*a ≤ k) (i j l i' : Fin a) :
    ordinaryQuery h i j l (pin h 0 i') = if i' = i then 0 else 1 := by
  simp [ordinaryQuery, pin_inj]

@[simp] theorem ordinaryQuery_left {k a : Nat} (h : 3*a ≤ k) (i j l j' : Fin a) :
    ordinaryQuery h i j l (pin h 1 j') = if j' = j then 2 else 1 := by
  simp [ordinaryQuery, pin_inj]

@[simp] theorem ordinaryQuery_right {k a : Nat} (h : 3*a ≤ k) (i j l l' : Fin a) :
    ordinaryQuery h i j l (pin h 2 l') = if l' = l then 2 else 1 := by
  simp [ordinaryQuery, pin_inj]

theorem ordinary_rainbow_query {k a : Nat} (h : 3*a ≤ k)
    (i j l i' j' l' : Fin a) :
    rainbow (triple h i' j' l') (fun _ => none) (ordinaryQuery h i j l) ↔
      i' = i ∧ ((j' = j ∧ l' ≠ l) ∨ (j' ≠ j ∧ l' = l)) := by
  rw [rainbow_colors]
  simp only [getColor_triple, ordinaryQuery_anchor, ordinaryQuery_left, ordinaryQuery_right]
  by_cases h0 : i'=i <;> by_cases h1 : j'=j <;> by_cases h2 : l'=l <;>
    simp [h0,h1,h2]

theorem ordinary_test {k a : Nat} (h : 3*a ≤ k) (π : Ordinary a) (i j l : Fin a) :
    ordinaryAnswer h π (ordinaryQuery h i j l) ↔ π i j ≠ l := by
  constructor
  · rintro ⟨i',j',hr⟩ hn
    obtain ⟨hi,hj⟩ := (ordinary_rainbow_query h i j l i' j' (π i' j')).mp hr
    subst i'
    rcases hj with ⟨rfl,hn'⟩ | ⟨hj,hl⟩
    · contradiction
    · exact hj ((π i).injective (hl.trans hn.symm))
  · intro hn
    exact ⟨i,j,(ordinary_rainbow_query h i j l i j (π i j)).mpr ⟨rfl, Or.inl ⟨rfl,hn⟩⟩⟩

theorem ordinary_injective {k a : Nat} (h : 3*a ≤ k) :
    Function.Injective (ordinaryAnswer h) := by
  intro π π' he
  funext i
  apply Equiv.ext
  intro j
  by_contra hn
  have hr := (ordinary_test h π i j (π' i j)).mpr hn
  rw [he] at hr
  exact (ordinary_test h π' i j (π' i j)).mp hr rfl

abbrev Pattern (a b : Nat) := Fin b × Fin a × Fin a → Bool

def releaseHole {k a : Nat} (h : 3*a ≤ k) (i : Fin a) (v : Fin k) : Option (Fin 3) :=
  if v = pin h 0 i then some 1 else none

def releaseAnswer {k a b : Nat} (h : 3*a ≤ k) (hb : b ≤ a) (χ : Pattern a b)
    (x : Fin k → Fin 3) : Prop :=
  ∃ (i : Fin b) (j l : Fin a), χ (i,j,l) = true ∧
    rainbow (triple h (Fin.castLE hb i) j l) (releaseHole h (Fin.castLE hb i)) x

def releaseQuery {k a : Nat} (h : 3*a ≤ k) (i j l : Fin a) :
    Fin k → Fin 3 := fun v =>
  if v = pin h 0 i then 0 else if v.val < a ∨ v = pin h 1 j then 1
  else if v = pin h 2 l then 2 else 0

@[simp] theorem releaseQuery_anchor {k a : Nat} (h : 3*a ≤ k) (i j l i' : Fin a) :
    releaseQuery h i j l (pin h 0 i') = if i' = i then 0 else 1 := by
  have hi : (pin h 0 i').val < a := by simp [pin]
  simp [releaseQuery, hi, pin_inj]

theorem left_val_ge {k a : Nat} (h : 3*a ≤ k) (j : Fin a) : a ≤ (pin h 1 j).val := by
  simp [pin]

theorem right_val_ge {k a : Nat} (h : 3*a ≤ k) (l : Fin a) : a ≤ (pin h 2 l).val := by
  change a ≤ 2*a + l.val
  omega

@[simp] theorem releaseQuery_left {k a : Nat} (h : 3*a ≤ k) (i j l j' : Fin a) :
    releaseQuery h i j l (pin h 1 j') = if j' = j then 1 else 0 := by
  simp [releaseQuery, pin_inj, not_lt.mpr (left_val_ge h j')]

@[simp] theorem releaseQuery_right {k a : Nat} (h : 3*a ≤ k) (i j l l' : Fin a) :
    releaseQuery h i j l (pin h 2 l') = if l' = l then 2 else 0 := by
  simp [releaseQuery, pin_inj, not_lt.mpr (right_val_ge h l')]

theorem release_rainbow_query {k a : Nat} (h : 3*a ≤ k) (i j l i' j' l' : Fin a) :
    rainbow (triple h i' j' l') (releaseHole h i') (releaseQuery h i j l) ↔
      i' = i ∧ j' = j ∧ l' = l := by
  rw [rainbow_colors]
  simp only [getColor_triple, releaseQuery_anchor, releaseQuery_left, releaseQuery_right]
  by_cases h0 : i'=i <;> by_cases h1 : j'=j <;> by_cases h2 : l'=l <;>
    simp [releaseHole, pin_inj, h0,h1,h2]

theorem release_test {k a b : Nat} (h : 3*a ≤ k) (hb : b ≤ a) (χ : Pattern a b)
    (i : Fin b) (j l : Fin a) :
    releaseAnswer h hb χ (releaseQuery h (Fin.castLE hb i) j l) ↔ χ (i,j,l) = true := by
  constructor
  · rintro ⟨i',j',l',hc,hr⟩
    obtain ⟨hi,rfl,rfl⟩ := (release_rainbow_query h _ _ _ _ _ _).mp hr
    simpa [Fin.castLE_injective _ hi] using hc
  · intro hc
    exact ⟨i,j,l,hc,(release_rainbow_query h _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩

theorem release_injective {k a b : Nat} (h : 3*a ≤ k) (hb : b ≤ a) :
    Function.Injective (releaseAnswer h hb) := by
  intro χ χ' he
  funext il
  obtain ⟨i,j,l⟩ := il
  have ht : χ (i,j,l) = true ↔ χ' (i,j,l) = true := by
    rw [← release_test h hb χ, ← release_test h hb χ', he]
  cases h1 : χ (i,j,l) <;> cases h2 : χ' (i,j,l) <;> simp_all

def Realized (k t : Nat) (f : (Fin k → Fin 3) → Prop) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (m : Nat) (X : Finset (Fin k)) (N : Fin m → Finset (Fin k))
    (hole : Fin m → Fin k → Option (Fin 3)),
    m ≤ k^3 ∧ X.card ≤ t ∧ (∀ j, (N j).card = 3) ∧
    (∀ j, ∀ i ∈ N j, hole j i ≠ none → i ∈ X ∧ hole j i = some 1) ∧
    (∀ j, ((N j).filter (fun i => hole j i ≠ none)).card ≤ 1) ∧
    ∀ x, f x ↔ ∃ j : Fin m, rainbow (N j) (hole j) x

theorem ordinary_realized {k a : Nat} (h : 3*a ≤ k) (π : Ordinary a) (t : Nat)
    (hk : 1 ≤ k) : Realized k t (ordinaryAnswer h π) := by
  classical
  let e : Fin (a*a) ≃ Fin a × Fin a := finProdFinEquiv.symm
  let N := fun j => triple h (e j).1 (e j).2 (π (e j).1 (e j).2)
  have hak : a ≤ k := by omega
  have hcount : a*a ≤ k^3 := calc
    a*a ≤ k*k := Nat.mul_le_mul hak hak
    _ ≤ (k*k)*k := by
      simpa using Nat.mul_le_mul_left (k*k) hk
    _ = k^3 := by ring
  refine ⟨a*a, ∅, N, (fun _ _ => none), hcount, by simp,
    (fun j => triple_card ..), by simp, ?_, ?_⟩
  · intro j
    apply le_trans ?_ (by omega : 0 ≤ 1)
    rw [← Finset.card_empty (α := Fin k)]
    apply Finset.card_le_card
    intro v hv
    have hmem := (@Finset.mem_filter (Fin k) (fun _ => (none : Option (Fin 3)) ≠ none)
      (fun _ => Classical.propDecidable _) (N j) v).mp hv
    exact (hmem.2 rfl).elim
  · intro x
    constructor
    · rintro ⟨i,j,hij⟩
      have he : e (e.symm (i,j)) = (i,j) := e.apply_symm_apply _
      refine ⟨e.symm (i,j), ?_⟩
      simpa [N, he] using hij
    · rintro ⟨u, hu⟩
      exact ⟨(e u).1,(e u).2,hu⟩

theorem release_realized {k a b t : Nat} (h : 3*a ≤ k) (hb : b ≤ a) (ht : b ≤ t)
    (χ : Pattern a b) : Realized k t (releaseAnswer h hb χ) := by
  classical
  let D := Fin b × Fin a × Fin a
  let W : Finset D := Finset.univ.filter (fun y => χ y = true)
  let e : Fin W.card ≃ W := W.equivFin.symm
  let X : Finset (Fin k) := Finset.univ.image (fun i : Fin b => pin h 0 (Fin.castLE hb i))
  let N := fun j => triple h (Fin.castLE hb (e j).val.1) (e j).val.2.1 (e j).val.2.2
  let hole := fun j => releaseHole h (Fin.castLE hb (e j).val.1)
  have hak : a ≤ k := by omega
  have hcount : W.card ≤ k^3 := calc
    W.card ≤ Fintype.card D := Finset.card_le_univ W
    _ = b*(a*a) := by simp [D]
    _ ≤ k*(k*k) := Nat.mul_le_mul (hb.trans hak) (Nat.mul_le_mul hak hak)
    _ = k^3 := by ring
  have hX : X.card ≤ t := calc
    X.card ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
    _ = b := by simp
    _ ≤ t := ht
  refine ⟨W.card, X, N, hole, hcount, hX, (fun j => triple_card ..), ?_, ?_, ?_⟩
  · intro j v _ hv
    have heq : v = pin h 0 (Fin.castLE hb (e j).val.1) := by
      by_contra hne
      exact hv (by simp [hole, releaseHole, hne])
    subst v
    exact ⟨Finset.mem_image.mpr ⟨(e j).val.1, Finset.mem_univ _, rfl⟩,
      by simp [hole, releaseHole]⟩
  · intro j
    let anchor := pin h 0 (Fin.castLE hb (e j).val.1)
    have hsub : ((N j).filter (fun i => hole j i ≠ none)) ⊆ {anchor} := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      by_contra hbad
      have hn : v ≠ anchor := by simpa using hbad
      change v ≠ pin h 0 (Fin.castLE hb (e j).val.1) at hn
      exact hv' (by simp [hole, releaseHole, hn])
    simpa using Finset.card_le_card hsub
  · intro x
    constructor
    · rintro ⟨i,j,l,hχ,hr⟩
      let mem : W := ⟨(i,j,l), by simp [W, hχ]⟩
      have he : e (e.symm mem) = mem := e.apply_symm_apply _
      refine ⟨e.symm mem, ?_⟩
      simpa [N, hole, he, mem] using hr
    · rintro ⟨j, hj⟩
      have hχ : χ (e j).val = true := (Finset.mem_filter.mp (e j).property).2
      exact ⟨(e j).val.1,(e j).val.2.1,(e j).val.2.2,hχ,hj⟩



noncomputable def inputs {k : Nat} (x : Fin k → Fin 3) : List Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (List.ofFn fun i : Fin k => List.ofFn fun c : Fin 3 => decide (x i = c)).flatten

theorem inputs_length {k : Nat} (x : Fin k → Fin 3) : (inputs x).length = 3*k := by
  rw [inputs, List.length_flatten, List.map_ofFn]
  change (List.ofFn (fun _ : Fin k => 3)).sum = 3*k
  simp [List.ofFn_const, Nat.mul_comm]

def clamp (B i : Nat) : Fin (B+1) := ⟨min i B, by omega⟩

theorem clamp_getD {B : Nat} (w : List Bool) (hw : w.length ≤ B) (i : Nat) :
    w.getD (clamp B i).val false = w.getD i false := by
  by_cases hi : i ≤ B
  · simp [clamp, Nat.min_eq_left hi]
  · have h1 : w.length ≤ i := by omega
    simp [clamp, Nat.min_eq_right (by omega : B ≤ i), hw, h1]

def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def clampedGate (B : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (fun i => (clamp B i).val)⟩

theorem gateStep_clamp {B : Nat} (w : List Bool) (hw : w.length ≤ B) (g : Gate) :
    gateStep w (clampedGate B g) = gateStep w g := by
  have heq : ((fun i => w.getD i false) ∘ fun i => (clamp B i).val) =
      (fun i => w.getD i false) := funext (clamp_getD w hw)
  simp only [gateStep, clampedGate, List.map_map, heq]

@[simp] theorem gateStep_length (w : List Bool) (g : Gate) :
    (gateStep w g).length = w.length+1 := by
  simp [gateStep]

theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl gateStep w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih, Nat.add_right_comm, Nat.add_assoc]

theorem fold_clamp {B : Nat} (gs : List Gate) (w : List Bool)
    (h : w.length+gs.length ≤ B) :
    (gs.map (clampedGate B)).foldl gateStep w = gs.foldl gateStep w := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [gateStep_clamp w (by simp at h; omega)]
    exact ih _ (by simp at h ⊢; omega)

abbrev GateCode (B : Nat) := Fin 3 × Fin 3 × Fin (B+1) × Fin (B+1)

def opCode : GateOp → Fin 3
  | .and => 0
  | .or => 1
  | .not => 2
  | .mod _ => 0
  | .maj => 0

def opDecoded (f : Fin 3) : GateOp :=
  if f=0 then .and else if f=1 then .or else .not

theorem opCode_roundtrip (op : GateOp)
    (h : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    opDecoded (opCode op) = op := by
  cases op <;> simp_all [opCode, opDecoded]

def encodeGate (B : Nat) (g : Gate) : GateCode B :=
  (opCode g.op, ⟨min g.inputs.length 2, by omega⟩,
    clamp B (g.inputs.getD 0 0), clamp B (g.inputs.getD 1 0))

def decodeGate {B : Nat} (c : GateCode B) : Gate :=
  ⟨opDecoded c.1, [c.2.2.1.val, c.2.2.2.val].take c.2.1.val⟩

theorem inputCode_roundtrip (B : Nat) (l : List Nat) (h : l.length ≤ 2) :
    [(clamp B (l.getD 0 0)).val, (clamp B (l.getD 1 0)).val].take (min l.length 2)
      = l.map (fun i => (clamp B i).val) := by
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨u,l⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at h

theorem encodeGate_roundtrip (B : Nat) (g : Gate)
    (h1 : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h2 : g.inputs.length ≤ 2) :
    decodeGate (encodeGate B g) = clampedGate B g := by
  simp only [decodeGate, encodeGate, clampedGate]
  rw [show opDecoded (opCode g.op) = g.op from opCode_roundtrip g.op h1]
  rw [inputCode_roundtrip B g.inputs h2]

abbrev CircuitCode (n s : Nat) :=
  Fin (s+1) × Fin (n+s+1) × (Fin s → GateCode (n+s))

def encodeCircuit {s : Nat} (n : Nat) (C : Circuit) (h : C.size ≤ s) :
    CircuitCode n s :=
  (⟨C.size, by omega⟩, clamp (n+s) C.output,
    fun j => encodeGate (n+s) (C.gates.getD j.val ⟨.or,[]⟩))

def decodeCircuit {n s : Nat} (code : CircuitCode n s) : Circuit :=
  ⟨List.ofFn fun j : Fin code.1.val =>
    decodeGate (code.2.2 ⟨j.val, by have h1 := j.isLt; have h2 := code.1.isLt; omega⟩),
    code.2.1.val⟩

theorem encodeCircuit_gates {n s : Nat} (C : Circuit) (h : C.size ≤ s) (ha : FanInTwo C) :
    (decodeCircuit (encodeCircuit n C h)).gates = C.gates.map (clampedGate (n+s)) := by
  apply List.ext_getElem
  · simp [decodeCircuit, encodeCircuit, Circuit.size]
  · intro i hi1 hi2
    simp only [List.length_map] at hi2
    have hm := ha _ (List.getElem_mem hi2)
    simp only [decodeCircuit, encodeCircuit, List.getElem_ofFn, List.getElem_map, Fin.val_mk,
      List.getD_eq_getElem _ _ hi2]
    exact encodeGate_roundtrip _ _ hm.1 hm.2

theorem encodeCircuit_eval {n s : Nat} (C : Circuit) (h : C.size ≤ s) (ha : FanInTwo C)
    (w : List Bool) (hw : w.length = n) :
    (decodeCircuit (encodeCircuit n C h)).eval w = C.eval w := by
  have hsize : w.length+C.gates.length ≤ n+s := by simpa [hw, Circuit.size] using h
  change (((decodeCircuit (encodeCircuit n C h)).gates).foldl gateStep w).getD
      (clamp (n+s) C.output).val false = (C.gates.foldl gateStep w).getD C.output false
  rw [encodeCircuit_gates C h ha, fold_clamp _ _ hsize, clamp_getD _ (by rwa [fold_length])]

theorem family_count {α : Type} [Fintype α] {k s : Nat}
    (f : α → (Fin k → Fin 3) → Prop) (hf : Function.Injective f)
    (h : ∀ a : α, ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
      ∀ x, C.eval (inputs x) = true ↔ f a x) :
    Fintype.card α ≤ Fintype.card (CircuitCode (3*k) s) := by
  classical
  choose circuit hc using h
  let enc := fun a => encodeCircuit (3*k) (circuit a) (hc a).2.1
  apply Fintype.card_le_of_injective enc
  intro a b he
  apply hf
  funext x
  apply propext
  rw [← (hc a).2.2 x, ← (hc b).2.2 x,
    ← encodeCircuit_eval (circuit a) (hc a).2.1 (hc a).1 (inputs x) (inputs_length x),
    ← encodeCircuit_eval (circuit b) (hc b).2.1 (hc b).1 (inputs x) (inputs_length x)]
  change (decodeCircuit (enc a)).eval (inputs x) = true ↔
    (decodeCircuit (enc b)).eval (inputs x) = true
  rw [he]

theorem log_large {k : Nat} (hk : 256 ≤ k) : 8 ≤ (k+2).log2 :=
  (Nat.le_log2 (by omega)).2 (by norm_num; omega)

theorem log_at_most {k : Nat} (hk : 256 ≤ k) : (k+2).log2 ≤ k := by
  have hp := Nat.lt_two_pow_self (n := k)
  have hpow : k+2 < 2^(k+1) := by rw [pow_succ]; omega
  have hd := (Nat.log2_lt (by omega : k+2 ≠ 0)).2 hpow
  omega

theorem code_card_bound {k s : Nat} (hk : 256 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k^3) :
    Fintype.card (CircuitCode (3*k) s) ≤ 2^(30*(k+2).log2*s) := by
  let R := 3*k+s+1
  let d := (k+2).log2
  have hd := log_large hk
  change 8 ≤ d at hd
  have hR : R ≤ (k+2)^3 := by
    dsimp [R]
    nlinarith
  have hLog : k+2 < 2^(d+1) :=
    (Nat.log2_lt (by omega : k+2 ≠ 0)).1 (by change d < d+1; omega)
  have hRpow : R ≤ 2^(6*d) := calc
    R ≤ (k+2)^3 := hR
    _ ≤ (2^(d+1))^3 := Nat.pow_le_pow_left hLog.le _
    _ = 2^((d+1)*3) := by rw [pow_mul]
    _ ≤ 2^(6*d) := Nat.pow_le_pow_right (by omega) (by omega)
  have hR9 : 9 ≤ R := by dsimp [R]; omega
  have hRs : s+1 ≤ R := by dsimp [R]; omega
  calc
    Fintype.card (CircuitCode (3*k) s) = (s+1)*(R*((9*(R*R))^s)) := by
      simp [CircuitCode, GateCode, R]
      congr 1
      ring
    _ ≤ R*(R*((R*(R*R))^s)) :=
      Nat.mul_le_mul hRs (Nat.mul_le_mul_left R
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right (R*R) hR9) _))
    _ = R^(3*s+2) := by
      rw [show R*(R*R) = R^3 by ring, ← pow_mul, pow_add]
      ring
    _ ≤ R^(5*s) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2^(6*d))^(5*s) := Nat.pow_le_pow_left hRpow _
    _ = 2^(30*(k+2).log2*s) := by rw [← pow_mul]; congr 1; dsimp [d]; ring

theorem ordinary_size {k : Nat} (hk : 256 ≤ k) :
    let a := k/3
    let d := (k+2).log2
    let p := a*(a/2*(d-4))
    2^p ≤ Fintype.card (Ordinary a) ∧ k*k*d ≤ 64*p := by
  dsimp only
  let a := k/3
  let d := (k+2).log2
  let r := d-4
  change 2^(a*(a/2*r)) ≤ Fintype.card (Ordinary a) ∧ k*k*d ≤ 64*(a*(a/2*r))
  have ha : 1 ≤ a/2 := by dsimp [a]; omega
  have hdk := log_large hk
  change 8 ≤ d at hdk
  have hrSum : d = r+4 := by dsimp [r]; omega
  have hp : 2^d ≤ k+2 := Nat.log2_self_le (by omega)
  have hq : 2^r*16 ≤ k+2 := by simpa [hrSum, pow_add] using hp
  have hba : k+2 ≤ 16*(a/2) := by dsimp [a]; omega
  have hsmall : 2^r ≤ a/2 := by omega
  have hfactor : 2^(a/2*r) ≤ a.factorial := calc
    2^(a/2*r) = (2^r)^(a/2) := by rw [← pow_mul, mul_comm (a/2) r]
    _ ≤ (a/2)^(a/2) := Nat.pow_le_pow_left hsmall _
    _ ≤ (a/2)^(a-a/2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (a/2).factorial*((a/2)^(a-a/2)) := by
      simpa using Nat.mul_le_mul_right ((a/2)^(a-a/2)) (Nat.factorial_pos (a/2))
    _ ≤ a.factorial := Nat.factorial_mul_pow_sub_le_factorial (by omega)
  constructor
  · calc
      2^(a*(a/2*r)) = (2^(a/2*r))^a := by rw [← pow_mul, mul_comm a]
      _ ≤ a.factorial^a := Nat.pow_le_pow_left hfactor _
      _ = Fintype.card (Ordinary a) := by simp [Ordinary, Fintype.card_perm]
  · have hka : k ≤ 4*a := by dsimp [a]; omega
    have hk2 : k ≤ 8*(a/2) := by dsimp [a]; omega
    have hkd : d ≤ 2*r := by omega
    calc
      k*k*d ≤ (4*a)*(8*(a/2))*(2*r) := Nat.mul_le_mul (Nat.mul_le_mul hka hk2) hkd
      _ = 64*(a*(a/2*r)) := by ring

theorem release_size {k t : Nat} (hk : 256 ≤ k) (ht : t ≤ k) :
    let a := k/3
    let b := min t a
    let p := b*(a*a)
    2^p = Fintype.card (Pattern a b) ∧ k*k*t ≤ 64*p := by
  dsimp only
  let a := k/3
  let b := min t a
  change 2^(b*(a*a)) = Fintype.card (Pattern a b) ∧ k*k*t ≤ 64*(b*(a*a))
  have hka : k ≤ 4*a := by dsimp [a]; omega
  have hkb : t ≤ 4*b := by dsimp [b]; omega
  constructor
  · simp [Pattern]
  · calc
      k*k*t ≤ (4*a)*(4*a)*(4*b) := Nat.mul_le_mul (Nat.mul_le_mul hka hka) hkb
      _ = 64*(b*(a*a)) := by ring

theorem main {k t : Nat} (hk : 256 ≤ k) (ht : t ≤ k) :
    ∃ f, Realized k t f ∧ ∀ C : Circuit, FanInTwo C →
      (∀ x, C.eval (inputs x) = true ↔ f x) →
      k^2*((k+2).log2+t) ≤ 8192*C.size*(k+2).log2 := by
  classical
  let a := k/3
  let b := min t a
  let d := (k+2).log2
  let target := k*k*(d+t)
  let s := target/(8192*d)+1
  let p := a*(a/2*(d-4))
  let q := b*(a*a)
  have hka : 3*a ≤ k := by dsimp [a]; omega
  have hb : b ≤ a := Nat.min_le_right _ _
  have hd := log_large hk
  change 8 ≤ d at hd
  have hdk := log_at_most hk
  change d ≤ k at hdk
  have hs : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le _)
  have hden : 0 < 8192*d := by omega
  have hmax : target ≤ 2*k^3 := calc
    target ≤ (k*k)*(2*k) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*k^3 := by ring
  have hsk : s ≤ k^3 := by
    have hkp : 0 < k^3 := by positivity
    have hmul : 2*k^3 < k^3*(8192*d) := by
      calc
        2*k^3 < 3*k^3 := by omega
        _ ≤ (8192*d)*k^3 := Nat.mul_le_mul_right (k^3) (by omega)
        _ = k^3*(8192*d) := Nat.mul_comm _ _
    have hdiv := (Nat.div_lt_iff_lt_mul hden).2 (hmax.trans_lt hmul)
    dsimp [s]
    omega
  have hp : 2^p ≤ Fintype.card (Ordinary a) ∧ k*k*d ≤ 64*p := ordinary_size hk
  have hq : 2^q = Fintype.card (Pattern a b) ∧ k*k*t ≤ 64*q := release_size hk ht
  have hbudget : (8192*d)*s ≤ target+8192*d := by
    dsimp only [s]
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le target (8192*d)) _
  have hlarge : 65536*d ≤ target := calc
    65536*d = (256*256)*d := by norm_num
    _ ≤ (k*k)*(d+t) := Nat.mul_le_mul (Nat.mul_le_mul hk hk) (by omega)
  have hstrict : 128*(30*d*s) < target := by
    have hbudget' : 8192*(d*s) ≤ target+8192*d := by simpa [Nat.mul_assoc] using hbudget
    rw [show 128*(30*d*s) = 3840*(d*s) by ring]
    omega
  have hcode : Fintype.card (CircuitCode (3*k) s) ≤ 2^(30*d*s) :=
    code_card_bound hk hs hsk
  by_contra bad
  have small (f : (Fin k → Fin 3) → Prop) (hf : Realized k t f) :
      ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧
        ∀ x, C.eval (inputs x) = true ↔ f x := by
    by_contra noneSmall
    apply bad
    refine ⟨f,hf,?_⟩
    intro C hC hfun
    by_contra weak
    have hweak : C.size*(8192*d) ≤ target := by
      calc
        C.size*(8192*d) = 8192*C.size*(k+2).log2 := by dsimp [d]; ring
        _ ≤ target := by
          change ¬ k^2*(d+t) ≤ 8192*C.size*d at weak
          exact (Nat.lt_of_not_ge weak).le.trans (by dsimp [target]; ring_nf; omega)
    have hdiv : C.size ≤ target/(8192*d) := (Nat.le_div_iff_mul_le hden).2 hweak
    exact noneSmall ⟨C,hC,by dsimp [s]; omega,hfun⟩
  have hord : Fintype.card (Ordinary a) ≤ Fintype.card (CircuitCode (3*k) s) :=
    family_count (ordinaryAnswer hka) (ordinary_injective hka)
      (fun π => small _ (ordinary_realized hka π t (by omega)))
  have hrel : Fintype.card (Pattern a b) ≤ Fintype.card (CircuitCode (3*k) s) :=
    family_count (releaseAnswer hka hb) (release_injective hka hb)
      (fun χ => small _ (release_realized hka hb (Nat.min_le_left _ _) χ))
  have hPL : p ≤ 30*d*s := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : Nat))).mp
    (hp.1.trans (hord.trans hcode))
  have hQL : q ≤ 30*d*s := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : Nat))).mp
    (hq.1.le.trans (hrel.trans hcode))
  have htarg : target ≤ 128*(30*d*s) := by
    dsimp only [target]
    rw [Nat.mul_add]
    omega
  omega

end PEqualNP.Outside.L_lib_2939

theorem PEqualNP.Outside.L_lib_2939 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K k₀ : Nat, 0 < K ∧ ∀ k t : Nat, k₀ ≤ k → t ≤ k →
  let I := Fin k
  let C := Fin 3
  let d := Nat.log2 (k+2)
  ∃ (m : Nat) (X : Finset I) (N : Fin m → Finset I)
    (hole : Fin m → I → Option C),
    m ≤ k^3 ∧ X.card ≤ t ∧ (∀ j, (N j).card = 3) ∧
    (∀ j, ∀ i ∈ N j, hole j i ≠ none → i ∈ X ∧ hole j i = some 1) ∧
    (∀ j, ((N j).filter (fun i => hole j i ≠ none)).card ≤ 1) ∧
    ∀ A : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo A →
      (∀ x : I → C,
        let wires := (List.ofFn fun i : I => List.ofFn fun c : C => decide (x i = c)).flatten
        A.eval wires = true ↔ ∃ j : Fin m, ∀ c : C, ∃ i ∈ N j,
          hole j i ≠ some (x i) ∧ x i = c) →
      k^2*(d+t) ≤ K*A.size*d) := by
  refine ⟨8192, 256, by decide, ?_⟩
  intro k t hk ht
  obtain ⟨f, ⟨m,X,N,hole,hm,hX,hN,holeX,hone,hans⟩, hcost⟩ :=
    PEqualNP.Outside.L_lib_2939.main hk ht
  refine ⟨m,X,N,hole,hm,hX,hN,holeX,hone,?_⟩
  intro A hA heq
  exact hcost A hA (fun x => (heq x).trans (hans x).symm)
