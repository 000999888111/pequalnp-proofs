import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1524

open PEqualNP.CircuitLowerBounds

abbrev Block := Finset (Fin 3)
abbrev Word (m : Nat) := Fin m → Block

def parity (A : Block) : Bool := decide (A.card % 2 = 1)

def bit (A : Block) (j : Fin 3) : Bool := decide (j ∈ A)

lemma parity_irrel (A : Block) [d : Decidable (A.card % 2 = 1)] :
    decide (A.card % 2 = 1) = parity A :=
  congrArg (@decide (A.card % 2 = 1)) (Subsingleton.elim d _)

lemma bit_irrel (A : Block) (j : Fin 3) [d : Decidable (j ∈ A)] :
    decide (j ∈ A) = bit A j :=
  congrArg (@decide (j ∈ A)) (Subsingleton.elim d _)

def meet (P A B : Block) := ((A ∩ B) \ P) ∪ ((A ∪ B) ∩ P)
def join (P A B : Block) := ((A ∪ B) \ P) ∪ ((A ∩ B) ∩ P)

lemma meet_irrel (P A B : Block) [DecidableEq (Fin 3)] :
    ((A ∩ B) \ P) ∪ ((A ∪ B) ∩ P) = meet P A B := by
  ext i
  simp [meet]

lemma join_irrel (P A B : Block) [DecidableEq (Fin 3)] :
    ((A ∪ B) \ P) ∪ ((A ∩ B) ∩ P) = join P A B := by
  ext i
  simp [join]

def missing (A : Block) := Finset.univ \ A

lemma missing_irrel (A : Block) [DecidableEq (Fin 3)] :
    Finset.univ \ A = missing A := by
  ext i
  simp [missing]

def flip (P A : Block) := (A \ P) ∪ (P \ A)

def representative (P : Block) (b : Bool) (j : Fin 3) : Block :=
  flip P (if b != parity P then {j} else Finset.univ \ {j})

def bucket (P : Block) (b : Bool) (A : Block) : Fin 3 :=
  if A = representative P b 1 then 1 else if A = representative P b 2 then 2 else 0

lemma rep_legal : ∀ (P : Block) (b : Bool) (j : Fin 3), parity (representative P b j) = b := by
  decide +kernel

lemma rep_separate : ∀ (P : Block) (b : Bool) (j k : Fin 3), j ≠ k →
    ¬ (parity (meet P (representative P b j) (representative P b k)) = b ∧
      parity (join P (representative P b j) (representative P b k)) = b) := by
  decide +kernel

lemma bucket_closed : ∀ (P : Block) (b : Bool) (A B : Block),
    parity A = b → parity B = b → bucket P b A = bucket P b B →
    (parity (meet P A B) = b ∧ bucket P b (meet P A B) = bucket P b A) ∧
    (parity (join P A B) = b ∧ bucket P b (join P A B) = bucket P b A) := by
  decide +kernel

def legal {m : Nat} (s : Fin m → Bool) (X : Word m) : Prop :=
  ∀ i, parity (X i) = s i

def closed {m : Nat} (phase : Word m) (F : Finset (Word m)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F,
    (fun i => meet (phase i) (X i) (Y i)) ∈ F ∧
    (fun i => join (phase i) (X i) (Y i)) ∈ F

lemma tag_card (m : Nat) : Fintype.card (Fin m → Fin 3) = 3^m := by
  simp [Fintype.card_fun]

lemma cover {m : Nat} (s : Fin m → Bool) (phase : Word m) (r : Nat) (separate : Bool) :
    (∃ pieces : Fin r → Finset (Word m),
      (∀ j, closed phase (pieces j)) ∧ (∀ X, legal s X ↔ ∃ j, X ∈ pieces j) ∧
      (separate = true → ∀ j k, j ≠ k → Disjoint (pieces j) (pieces k))) ↔ 3^m ≤ r := by
  classical
  constructor
  · rintro ⟨pieces, hclosed, hcover, _⟩
    let rep (f : Fin m → Fin 3) : Word m := fun i => representative (phase i) (s i) (f i)
    have hw (f : Fin m → Fin 3) : ∃ j, rep f ∈ pieces j :=
      (hcover (rep f)).mp (fun i => rep_legal _ _ _)
    choose idx hidx using hw
    have hi : Function.Injective idx := by
      intro f g heq
      have hg : rep g ∈ pieces (idx f) := heq ▸ hidx g
      have h := hclosed _ _ (hidx f) _ hg
      have hm := (hcover _).mpr ⟨idx f, h.1⟩
      have hj := (hcover _).mpr ⟨idx f, h.2⟩
      funext i
      by_contra hne
      exact rep_separate (phase i) (s i) (f i) (g i) hne ⟨hm i, hj i⟩
    simpa only [tag_card, Fintype.card_fin] using Fintype.card_le_of_injective idx hi
  · intro hr
    let e : (Fin m → Fin 3) ≃ Fin (3^m) := (Fintype.equivFin _).trans (finCongr (tag_card m))
    let tag (X : Word m) : Fin m → Fin 3 := fun i => bucket (phase i) (s i) (X i)
    let pieces (j : Fin r) : Finset (Word m) :=
      Finset.univ.filter fun X => legal s X ∧ (e (tag X)).val = j.val
    have mem (j : Fin r) (X : Word m) :
        X ∈ pieces j ↔ legal s X ∧ (e (tag X)).val = j.val := by
      simp [pieces]
    refine ⟨pieces, ?_, ?_, ?_⟩
    · intro j X hX Y hY
      obtain ⟨hx, heX⟩ := (mem j X).mp hX
      obtain ⟨hy, heY⟩ := (mem j Y).mp hY
      have ht : tag X = tag Y := e.injective (Fin.ext (heX.trans heY.symm))
      have hl i := bucket_closed (phase i) (s i) (X i) (Y i) (hx i) (hy i) (congrFun ht i)
      constructor
      · apply (mem _ _).mpr
        refine ⟨fun i => (hl i).1.1, ?_⟩
        have hm : tag (fun i => meet (phase i) (X i) (Y i)) = tag X :=
          funext fun i => (hl i).1.2
        rw [hm, heX]
      · apply (mem _ _).mpr
        refine ⟨fun i => (hl i).2.1, ?_⟩
        have hj : tag (fun i => join (phase i) (X i) (Y i)) = tag X :=
          funext fun i => (hl i).2.2
        rw [hj, heX]
    · intro X
      constructor
      · intro hx
        refine ⟨⟨(e (tag X)).val, lt_of_lt_of_le (e (tag X)).isLt hr⟩, ?_⟩
        exact (mem _ _).mpr ⟨hx, rfl⟩
      · rintro ⟨j, hj⟩
        exact ((mem j X).mp hj).1
    · intro _ j k hjk
      apply Finset.disjoint_left.mpr
      intro X hX hY
      exact hjk (Fin.ext (((mem j X).mp hX).2.symm.trans ((mem k X).mp hY).2))


def gateDefault : Gate := ⟨.or, []⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

lemma run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    rw [ih]
    simp [step]
    omega

lemma run_old (gs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step w g)).getD i false = _
    rw [ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hi

lemma run_gate (gs : List Gate) (w : List Bool) (k : Nat) (hk : k < gs.length)
    (hb : ∀ i ∈ (gs.getD k gateDefault).inputs, i < w.length + k) :
    let out := run gs w
    let g := gs.getD k gateDefault
    out.getD (w.length + k) false = g.op.eval (g.inputs.map fun i => out.getD i false) := by
  dsimp only
  induction gs generalizing w k with
  | nil => simp at hk
  | cons g gs ih =>
    change (run gs (step w g)).getD (w.length + k) false = _
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero] at hb ⊢
      rw [run_old _ _ _ (by simp [step])]
      rw [show (step w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) by
        unfold step
        rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
        simp]
      congr 1
      apply List.map_congr_left
      intro i hi
      symm
      change (run (g :: gs) w).getD i false = _
      exact run_old _ _ _ (hb i hi)
    | succ k =>
      simp only [List.getD_cons_succ] at hb ⊢
      have he : (step w g).length + k = w.length + (k + 1) := by simp [step]; omega
      rw [← he]
      exact ih (step w g) k (by simp at hk; omega) (by rw [he]; exact hb)

lemma circuit_gate (C : Circuit) (w : List Bool) (k : Nat) (hk : k < C.gates.length)
    (hb : ∀ i ∈ (C.gates.getD k gateDefault).inputs, i < w.length + k) :
    let out := C.wires w
    let g := C.gates.getD k gateDefault
    out.getD (w.length + k) false = g.op.eval (g.inputs.map fun i => out.getD i false) :=
  run_gate C.gates w k hk hb

def both (u v : Nat) : Gate := ⟨.and, [u,v]⟩
def either (u v : Nat) : Gate := ⟨.or, [u,v]⟩

def raw (s : Bool) : List Gate :=
  let p := if s then 2 else 5
  let q := if s then 5 else 2
  let a := either 7 13
  let b := either 9 11
  [both 3 4, both 6 p, both 3 1, both 8 q, both 0 4, both 10 q, both 0 1, both 12 p,
    either 7 9, either 11 13, either 14 15,
    either 7 9, either 11 13, either 7 11, either 9 13,
    if s then b else a, if s then a else b]

def rawAt (s : Bool) (k : Nat) : Gate := (raw s).getD k gateDefault

lemma raw_length (s : Bool) : (raw s).length = 17 := rfl

def positive (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def isPositive : GateOp → Bool
  | .and | .or => true
  | _ => false

lemma positive_op (g : GateOp) : isPositive g = true → g = .and ∨ g = .or := by
  cases g <;> simp [isPositive]

lemma raw_good : ∀ (s : Bool) (k : Fin 17),
    isPositive (rawAt s k).op = true ∧
    (rawAt s k).inputs.length ≤ 2 ∧
    (rawAt s k).inputs.all (fun t => decide (t < 6 + (k : Nat))) = true := by
  decide +kernel

lemma raw_back (s : Bool) (k : Nat) (hk : k < 17) (t : Nat) (ht : t ∈ (rawAt s k).inputs) :
    t < 6 + k :=
  of_decide_eq_true ((List.all_eq_true.mp (raw_good s ⟨k,hk⟩).2.2) t ht)

def localInputs (A B : Block) : List Bool :=
  List.ofFn (bit A) ++ List.ofFn (bit B)

lemma local_length (A B : Block) : (localInputs A B).length = 6 := by
  simp [localInputs]

def Good (s : Bool) (A B X : Block) : Prop :=
  parity X = s ∧ X ⊆ A ∧ Finset.univ \ X ⊆ B

def localVal (s : Bool) (A B : Block) (t : Nat) : Bool :=
  (run (raw s) (localInputs A B)).getD t false

def support (j : Fin 3) (b : Bool) : Nat := 2 * (j : Nat) + b.toNat

lemma support_lt (j : Fin 3) (b : Bool) : support j b < 6 := by
  have := j.isLt
  cases b <;> simp [support, Bool.toNat] <;> omega

lemma local_ok : ∀ (s : Bool) (A B : Block),
    (localVal s A B 16 = true ↔ ∃ X : Block, parity X = s ∧ X ⊆ A ∧ Finset.univ \ X ⊆ B) := by
  decide +kernel

lemma local_support : ∀ (s : Bool) (A B : Block) (j : Fin 3) (b : Bool),
    (localVal s A B (17 + support j b) = true ↔
      ∃ X : Block, (parity X = s ∧ X ⊆ A ∧ Finset.univ \ X ⊆ B) ∧ bit X j = b) := by
  decide +kernel

def flattenBits {m : Nat} (X : Word m) : List Bool :=
  (List.ofFn (fun i => List.ofFn (bit (X i)))).flatten

def inputs {m : Nat} (A B : Word m) : List Bool :=
  flattenBits A ++ flattenBits B ++ [false,true]

lemma getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (h : k < n) :
    (List.ofFn f).getD k d = f ⟨k,h⟩ := by
  rw [List.getD_eq_getElem (l := List.ofFn f) (d := d) (n := k) (by simpa using h),
    List.getElem_ofFn]

def flatBit {m : Nat} (X : Word m) (k : Fin (3*m)) : Bool :=
  bit (X ⟨k.val / 3, by have := k.isLt; omega⟩) ⟨k.val % 3, by omega⟩

lemma flattenBits_eq {m : Nat} (X : Word m) : flattenBits X = List.ofFn (flatBit X) := by
  rw [List.ofFn_mul']
  unfold flattenBits
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  unfold flatBit
  have hj := j.isLt
  have hi : (3 * (i : Nat) + (j : Nat)) / 3 = i := by omega
  have hj' : (3 * (i : Nat) + (j : Nat)) % 3 = j := by omega
  congr 1
  · exact congrArg X (Fin.ext hi.symm)
  · exact Fin.ext hj'.symm

lemma flattenBits_length {m : Nat} (X : Word m) : (flattenBits X).length = 3*m := by
  rw [flattenBits_eq, List.length_ofFn]

lemma flattenBits_get {m : Nat} (X : Word m) (i : Fin m) (j : Fin 3) :
    (flattenBits X).getD (3*i.val + j.val) false = bit (X i) j := by
  have := i.isLt
  have := j.isLt
  rw [flattenBits_eq, getD_ofFn _ _ _ (by omega)]
  unfold flatBit
  congr 1
  · apply congrArg X
    apply Fin.ext
    change (3*i.val+j.val)/3 = i.val
    omega
  · apply Fin.ext
    change (3*i.val+j.val)%3 = j.val
    omega

def nIn (m : Nat) : Nat := 6*m+2

lemma inputs_length {m : Nat} (A B : Word m) : (inputs A B).length = nIn m := by
  simp [inputs, flattenBits_length, nIn]
  omega

lemma inputs_one {m : Nat} (A B : Word m) (i : Fin m) (j : Fin 3) :
    (inputs A B).getD (3*i.val+j.val) false = bit (A i) j := by
  unfold inputs
  have hi := i.isLt
  have hj := j.isLt
  rw [List.getD_append _ _ _ _ (by simp [flattenBits_length]; omega),
    List.getD_append _ _ _ _ (by simp [flattenBits_length]; omega), flattenBits_get]

lemma inputs_zero {m : Nat} (A B : Word m) (i : Fin m) (j : Fin 3) :
    (inputs A B).getD (3*m+3*i.val+j.val) false = bit (B i) j := by
  unfold inputs
  have hi := i.isLt
  have hj := j.isLt
  rw [List.getD_append _ _ _ _ (by simp [flattenBits_length]; omega),
    List.getD_append_right _ _ _ _ (by simp [flattenBits_length]; omega)]
  rw [flattenBits_length, show 3*m+3*i.val+j.val - 3*m = 3*i.val+j.val by omega,
    flattenBits_get]

lemma inputs_true {m : Nat} (A B : Word m) : (inputs A B).getD (6*m+1) false = true := by
  unfold inputs
  rw [List.getD_append_right _ _ _ _ (by simp [flattenBits_length]; omega)]
  simp [flattenBits_length, show 6*m+1 - (3*m+3*m) = 1 by omega]


def location (m i t : Nat) : Nat :=
  if t < 3 then 3*i+t
  else if t < 6 then 3*m+3*i+(t-3)
  else nIn m+17*i+(t-6)

def relocate (m i : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (location m i)⟩

def prefixWire (m k : Nat) : Nat :=
  if k = 0 then 6*m+1 else nIn m+17*m+k-1

def gateFn {m : Nat} (s : Fin m → Bool) (k : Fin (24*m)) : Gate :=
  if h : k.val < 17*m then
    relocate m (k.val / 17) (rawAt (s ⟨k.val / 17, by omega⟩) (k.val % 17))
  else if k.val < 18*m then
    both (prefixWire m (k.val-17*m)) (location m (k.val-17*m) 16)
  else
    both (prefixWire m m) (location m ((k.val-18*m)/6) (17+(k.val-18*m)%6))

def circuit {m : Nat} (s : Fin m → Bool) : Circuit :=
  ⟨List.ofFn (gateFn s), prefixWire m m⟩

def tapWire (m : Nat) (i : Fin m) (j : Fin 3) (b : Bool) : Nat :=
  nIn m + 18*m + 6*i.val + support j b

lemma gates_length {m : Nat} (s : Fin m → Bool) : (circuit s).gates.length = 24*m := by
  simp [circuit]

lemma get_gate {m : Nat} (s : Fin m → Bool) (k : Nat) (hk : k < 24*m) :
    ((circuit s).gates.getD k gateDefault) = gateFn s ⟨k,hk⟩ :=
  getD_ofFn _ _ _ hk

lemma location_back {m i k t : Nat} (hi : i < m) (ht : t < 6+k) :
    location m i t < nIn m + 17*i + k := by
  unfold location nIn
  split
  · omega
  · split <;> omega

lemma prefix_back {m k : Nat} (hk : k ≤ m) : prefixWire m k < nIn m+17*m+k := by
  unfold prefixWire nIn
  split <;> omega

lemma gate_positive {m : Nat} (s : Fin m → Bool) (k : Fin (24*m)) :
    positive (gateFn s k) := by
  unfold gateFn
  split
  · rename_i h
    obtain ⟨ho, hl, _⟩ := raw_good (s ⟨k.val/17, by omega⟩) ⟨k.val % 17,by omega⟩
    exact ⟨positive_op _ ho, by simpa [relocate] using hl⟩
  · split <;> exact ⟨Or.inl rfl, Nat.le_refl 2⟩

lemma gate_back {m : Nat} (s : Fin m → Bool) (k : Fin (24*m)) (t : Nat)
    (ht : t ∈ (gateFn s k).inputs) : t < nIn m+k.val := by
  have hk := k.isLt
  unfold gateFn at ht
  split at ht
  · rename_i h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have h := location_back (m := m) (i := k.val / 17) (k := k.val % 17)
      (by omega) (raw_back _ _ (Nat.mod_lt _ (by decide)) _ hu)
    convert h using 1 <;> omega
  · rename_i ha
    split at ht
    · rename_i hb
      change t ∈ [_,_] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · have := prefix_back (m := m) (k := k.val-17*m) (by omega)
        omega
      · have := location_back (m := m) (i := k.val-17*m) (k := 11) (t := 16)
          (by omega) (by decide)
        omega
    · rename_i hb
      change t ∈ [_,_] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · have := prefix_back (m := m) (k := m) (Nat.le_refl _)
        omega
      · have h := location_back (m := m) (i := (k.val-18*m)/6) (k := 17)
          (t := 17+(k.val-18*m)%6) (by omega) (by omega)
        omega

lemma circuit_positive {m : Nat} (s : Fin m → Bool) (g : Gate)
    (hg : g ∈ (circuit s).gates) : positive g := by
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hg
  exact gate_positive s k

lemma circuit_fanin {m : Nat} (s : Fin m → Bool) :
    PEqualNP.MetaComplexity.FanInTwo (circuit s) := by
  intro g hg
  obtain ⟨hop, hlen⟩ := circuit_positive s g hg
  exact ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, hlen⟩

lemma circuit_back {m : Nat} (s : Fin m → Bool) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (nIn m) (circuit s) := by
  intro k hk t ht
  have hk' : k < 24*m := by simpa only [gates_length] using hk
  change t ∈ ((circuit s).gates.getD k gateDefault).inputs at ht
  rw [get_gate s k hk'] at ht
  exact gate_back s ⟨k,hk'⟩ t ht

lemma circuit_not {m : Nat} (s : Fin m → Bool) : PEqualNP.NotBracket.notCount (circuit s) = 0 := by
  classical
  unfold PEqualNP.NotBracket.notCount
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro g hg
  rcases (circuit_positive s g hg).1 with h | h <;> simp [h]

def val {m : Nat} (s : Fin m → Bool) (A B : Word m) (t : Nat) : Bool :=
  ((circuit s).wires (inputs A B)).getD t false

lemma val_input {m : Nat} (s : Fin m → Bool) (A B : Word m) (t : Nat) (h : t < nIn m) :
    val s A B t = (inputs A B).getD t false := by
  apply run_old
  rwa [inputs_length]

lemma val_gate {m : Nat} (s : Fin m → Bool) (A B : Word m) (k : Nat) (hk : k < 24*m) :
    let g := gateFn s ⟨k,hk⟩
    val s A B (nIn m+k) = g.op.eval (g.inputs.map (val s A B)) := by
  have h := circuit_gate (circuit s) (inputs A B) k (by rwa [gates_length])
    (by rw [inputs_length, get_gate s k hk]; exact gate_back s ⟨k,hk⟩)
  dsimp only at h ⊢
  rw [inputs_length, get_gate s k hk] at h
  exact h

lemma local_gateFn {m : Nat} (s : Fin m → Bool) (i : Fin m) (k : Nat) (hk : k < 17) :
    gateFn s ⟨17*i.val+k, by have := i.isLt; omega⟩ =
      relocate m i.val (rawAt (s i) k) := by
  have hi := i.isLt
  unfold gateFn
  rw [dif_pos (by omega : 17*i.val+k < 17*m)]
  have e : (17*i.val+k)/17 = i.val := by omega
  have f : (17*i.val+k)%17 = k := by omega
  have ef : (⟨(17*i.val+k)/17, by omega⟩ : Fin m) = i := Fin.ext e
  change relocate m ((17*i.val+k)/17) (rawAt (s ⟨(17*i.val+k)/17,_⟩)
    ((17*i.val+k)%17)) = _
  rw [ef, f]
  exact congrArg (fun v => relocate m v (rawAt (s i) k)) e

lemma local_input {m : Nat} (s : Fin m → Bool) (A B : Word m) (i : Fin m)
    (t : Nat) (ht : t < 6) :
    val s A B (location m i.val t) = localVal (s i) (A i) (B i) t := by
  have hi := i.isLt
  unfold localVal
  rw [run_old _ _ _ (by rwa [local_length])]
  by_cases h : t < 3
  · rw [location, if_pos h, val_input _ _ _ _ (by unfold nIn; omega)]
    rw [inputs_one A B i ⟨t,h⟩]
    unfold localInputs
    rw [List.getD_append _ _ _ _ (by simpa using h), getD_ofFn _ _ _ h]
  · rw [location, if_neg h, if_pos ht, val_input _ _ _ _ (by unfold nIn; omega)]
    rw [inputs_zero A B i ⟨t-3,by omega⟩]
    unfold localInputs
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn,
      getD_ofFn _ _ _ (by omega)]

lemma local_correct {m : Nat} (s : Fin m → Bool) (A B : Word m) (i : Fin m) (t : Nat)
    (ht : t < 23) : val s A B (location m i.val t) = localVal (s i) (A i) (B i) t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t < 6
    · exact local_input s A B i t h
    let k := t-6
    have hk : k < 17 := by dsimp [k]; omega
    have hi := i.isLt
    have he : t = 6+k := by dsimp [k]; omega
    have hg := val_gate s A B (17*i.val+k) (by omega)
    dsimp only at hg
    rw [local_gateFn s i k hk] at hg
    have hr := run_gate (raw (s i)) (localInputs (A i) (B i)) k
      (by rwa [raw_length]) (by
        rw [local_length]
        exact raw_back (s i) k hk)
    dsimp only at hr
    rw [local_length, ← he] at hr
    unfold location at ⊢
    rw [if_neg (by omega : ¬t < 3), if_neg h]
    change val s A B (nIn m+17*i.val+k) = _
    rw [Nat.add_assoc, hg]
    unfold localVal
    rw [hr]
    change (rawAt (s i) k).op.eval
        (((rawAt (s i) k).inputs.map (location m i.val)).map (val s A B)) =
      (rawAt (s i) k).op.eval ((rawAt (s i) k).inputs.map
        (localVal (s i) (A i) (B i)))
    rw [List.map_map]
    apply congrArg (rawAt (s i) k).op.eval
    apply List.map_congr_left
    intro u hu
    have hu' := raw_back (s i) k hk u hu
    exact ih u (by omega) (by omega)


lemma prefix_step {m : Nat} (s : Fin m → Bool) (A B : Word m) (k : Nat) (hk : k < m) :
    val s A B (prefixWire m (k+1)) =
      (val s A B (prefixWire m k) && localVal (s ⟨k,hk⟩) (A ⟨k,hk⟩) (B ⟨k,hk⟩) 16) := by
  have hp : prefixWire m (k+1) = nIn m+(17*m+k) := by
    unfold prefixWire
    rw [if_neg (by omega)]
    omega
  rw [hp]
  have h := val_gate s A B (17*m+k) (by omega)
  dsimp only at h
  have hg : gateFn s ⟨17*m+k, by omega⟩ = both (prefixWire m k) (location m k 16) := by
    unfold gateFn
    rw [dif_neg (by omega : ¬17*m+k < 17*m), if_pos (by omega : 17*m+k < 18*m)]
    rw [show 17*m+k-17*m = k by omega]
  rw [hg] at h
  simp only [both, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
    id_eq, Bool.and_true] at h
  rw [h, local_correct s A B ⟨k,hk⟩ 16 (by decide)]

lemma prefix_correct {m : Nat} (s : Fin m → Bool) (A B : Word m) (k : Nat) (hk : k ≤ m) :
    val s A B (prefixWire m k) = true ↔
      ∀ i : Fin m, i.val < k → ∃ X : Block, Good (s i) (A i) (B i) X := by
  induction k with
  | zero =>
    rw [show prefixWire m 0 = 6*m+1 by simp [prefixWire],
      val_input _ _ _ _ (by unfold nIn; omega), inputs_true]
    simp
  | succ k ih =>
    have hkm : k < m := by omega
    rw [prefix_step s A B k hkm, Bool.and_eq_true, ih (by omega), local_ok]
    constructor
    · rintro ⟨hh, hx⟩ i hi
      by_cases h : i.val < k
      · exact hh i h
      · have e : i = ⟨k,hkm⟩ := Fin.ext (show i.val = k by omega)
        exact e.symm ▸ hx
    · intro h
      exact ⟨fun i hi => h i (by omega), h ⟨k,hkm⟩ (by simp)⟩

lemma output_correct {m : Nat} (s : Fin m → Bool) (A B : Word m) :
    val s A B (prefixWire m m) = true ↔ ∀ i : Fin m, ∃ X : Block, Good (s i) (A i) (B i) X := by
  rw [prefix_correct s A B m (Nat.le_refl _)]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

lemma tap_step {m : Nat} (s : Fin m → Bool) (A B : Word m) (i : Fin m) (j : Fin 3) (b : Bool) :
    val s A B (tapWire m i j b) =
      (val s A B (prefixWire m m) && localVal (s i) (A i) (B i) (17+support j b)) := by
  have hi := i.isLt
  have hq := support_lt j b
  let k := 18*m + 6*i.val + support j b
  have hk : k < 24*m := by dsimp [k]; omega
  have hs : k-18*m = 6*i.val+support j b := by dsimp [k]; omega
  have hg : gateFn s ⟨k,hk⟩ =
      both (prefixWire m m) (location m i.val (17+support j b)) := by
    unfold gateFn
    simp only [dif_neg (show ¬k < 17*m by dsimp [k]; omega),
      if_neg (show ¬k < 18*m by dsimp [k]; omega), hs]
    rw [show (6*i.val+support j b)/6 = i.val by omega,
      show (6*i.val+support j b)%6 = support j b by omega]
  have h := val_gate s A B k hk
  dsimp only at h
  rw [hg] at h
  simp only [both, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
    id_eq, Bool.and_true] at h
  have hw : tapWire m i j b = nIn m+k := by simp [tapWire, k, Nat.add_assoc]
  rw [hw, h, local_correct s A B i _ (by omega)]

def fits {m : Nat} (A B X : Word m) : Prop :=
  ∀ i, X i ⊆ A i ∧ Finset.univ \ X i ⊆ B i

lemma all_good {m : Nat} (s : Fin m → Bool) (A B X : Word m) :
    (∀ i, Good (s i) (A i) (B i) (X i)) ↔ legal s X ∧ fits A B X :=
  ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

lemma output_witness {m : Nat} (s : Fin m → Bool) (A B : Word m) :
    val s A B (prefixWire m m) = true ↔ ∃ X, legal s X ∧ fits A B X := by
  classical
  rw [output_correct]
  constructor
  · intro h
    choose X hX using h
    exact ⟨X, (all_good s A B X).mp hX⟩
  · rintro ⟨X,hX⟩ i
    exact ⟨X i, (all_good s A B X).mpr hX i⟩

lemma tap_witness {m : Nat} (s : Fin m → Bool) (A B : Word m) (i : Fin m) (j : Fin 3) (b : Bool) :
    val s A B (tapWire m i j b) = true ↔
      ∃ X, legal s X ∧ fits A B X ∧ bit (X i) j = b := by
  classical
  rw [tap_step, Bool.and_eq_true, output_witness, local_support]
  constructor
  · rintro ⟨⟨Y, hY⟩, Z, hZ, hbit⟩
    let X := Function.update Y i Z
    have hX : ∀ k, Good (s k) (A k) (B k) (X k) := by
      intro k
      by_cases h : k = i
      · subst k
        change Good (s i) (A i) (B i) Z at hZ
        simpa only [X, Function.update_self] using hZ
      · simpa [X, Function.update_of_ne h] using (all_good s A B Y).mpr hY k
    obtain ⟨hl,hf⟩ := (all_good s A B X).mp hX
    exact ⟨X, hl, hf, by simpa [X] using hbit⟩
  · rintro ⟨X, hl, hf, hb⟩
    exact ⟨⟨X, hl, hf⟩, X i, (all_good s A B X).mpr ⟨hl,hf⟩ i, hb⟩

lemma circuit_spec {m : Nat} (s : Fin m → Bool) :
    ∃ (E : Circuit) (tap : Fin m → Fin 3 → Bool → Nat),
      PEqualNP.MetaComplexity.FanInTwo E ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (nIn m) E ∧
      PEqualNP.NotBracket.notCount E = 0 ∧ E.size ≤ 24*m ∧ E.output < nIn m+E.size ∧
      (∀ i j b, tap i j b < nIn m+E.size) ∧
      ∀ A B : Word m, let ws := E.wires (inputs A B)
      (ws.getD E.output false = true ↔ ∃ X, legal s X ∧ fits A B X) ∧
      ∀ i j b, (ws.getD (tap i j b) false = true ↔
        ∃ X, legal s X ∧ fits A B X ∧ bit (X i) j = b) := by
  have hsize : (circuit s).size = 24*m := gates_length s
  refine ⟨circuit s, tapWire m, circuit_fanin s, circuit_back s, circuit_not s,
    hsize.le, ?_, ?_, ?_⟩
  · rw [hsize]
    change prefixWire m m < nIn m+24*m
    have := prefix_back (m := m) (k := m) (Nat.le_refl _)
    omega
  · rw [hsize]
    intro i j b
    have := i.isLt
    have := support_lt j b
    unfold tapWire
    omega
  · intro A B
    exact ⟨output_witness s A B, tap_witness s A B⟩

end PEqualNP.Outside.L_lib_1524

theorem PEqualNP.Outside.L_lib_1524 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (m : Nat) (syndrome : Fin m → Bool),
let Block := Finset (Fin 3)
let Word := Fin m → Block
let legal := fun (X : Word) => ∀ i, decide ((X i).card % 2 = 1) = syndrome i
let meet := fun (P A B : Block) => ((A ∩ B) \ P) ∪ ((A ∪ B) ∩ P)
let join := fun (P A B : Block) => ((A ∪ B) \ P) ∪ ((A ∩ B) ∩ P)
let closed := fun (phase : Word) (F : Finset Word) => ∀ X ∈ F, ∀ Y ∈ F,
  (fun i => meet (phase i) (X i) (Y i)) ∈ F ∧ (fun i => join (phase i) (X i) (Y i)) ∈ F
let permissions := fun (ones zeros : Word) =>
  (List.ofFn (fun i => List.ofFn (fun j : Fin 3 => decide (j ∈ ones i)))).flatten ++
  (List.ofFn (fun i => List.ofFn (fun j : Fin 3 => decide (j ∈ zeros i)))).flatten ++ [false,true]
let fits := fun (ones zeros X : Word) => ∀ i, X i ⊆ ones i ∧ Finset.univ \ X i ⊆ zeros i
(∀ (phase : Word) (r : Nat) (separate : Bool),
  (∃ pieces : Fin r → Finset Word,
    (∀ j, closed phase (pieces j)) ∧ (∀ X, legal X ↔ ∃ j, X ∈ pieces j) ∧
    (separate = true → ∀ j k, j ≠ k → Disjoint (pieces j) (pieces k))) ↔ 3^m ≤ r) ∧
∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin m → Fin 3 → Bool → Nat),
  PEqualNP.MetaComplexity.FanInTwo E ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (6*m+2) E ∧
  PEqualNP.NotBracket.notCount E = 0 ∧ E.size ≤ 24*m ∧ E.output < 6*m+2+E.size ∧
  (∀ i j b, tap i j b < 6*m+2+E.size) ∧
  ∀ ones zeros : Word, let ws := E.wires (permissions ones zeros)
  (ws.getD E.output false = true ↔ ∃ X, legal X ∧ fits ones zeros X) ∧
  ∀ i j b, (ws.getD (tap i j b) false = true ↔
    ∃ X, legal X ∧ fits ones zeros X ∧ decide (j ∈ X i) = b) := by
  intro m syndrome
  dsimp only
  simp only [PEqualNP.Outside.L_lib_1524.parity_irrel, PEqualNP.Outside.L_lib_1524.bit_irrel,
    PEqualNP.Outside.L_lib_1524.meet_irrel, PEqualNP.Outside.L_lib_1524.join_irrel,
    PEqualNP.Outside.L_lib_1524.missing_irrel]
  exact ⟨PEqualNP.Outside.L_lib_1524.cover syndrome, PEqualNP.Outside.L_lib_1524.circuit_spec syndrome⟩
