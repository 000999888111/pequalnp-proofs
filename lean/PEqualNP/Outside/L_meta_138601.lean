import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138601_aux

open PEqualNP.AndCount

def M : Nat := 8
def P : Nat := 37
def allM : Nat := 255
def adjMask : Nat := 8555951850338224390

def pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | 14 => 16384
  | 15 => 32768
  | k => 2 ^ k

theorem pow2_eq (i : Nat) : pow2 i = 2 ^ i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | k + 16 => rfl

def bitAt (x i : Nat) : Bool := (x / pow2 i) % 2 == 1

theorem bitAt_eq_testBit (x i : Nat) : bitAt x i = x.testBit i := by
  rw [bitAt, pow2_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ i % 2 = 1 <;> simp [h]

def or0 (a b : Nat) : Nat := if a == 0 then b else if b == 0 then a else a ||| b

theorem testBit_or0 (a b i : Nat) : (or0 a b).testBit i = (a.testBit i || b.testBit i) := by
  unfold or0
  split_ifs with ha hb
  · simp [beq_iff_eq.1 ha]
  · simp [beq_iff_eq.1 hb]
  · exact Nat.testBit_lor a b i

def adjB (a b : Fin 8) : Bool := bitAt adjMask (8 * a.val + b.val)

def misArr : List Nat := [22, 25, 28, 33, 38, 65, 66, 137]
def pairArr : List Nat := [23, 30, 54, 86, 150, 27, 29, 57, 89, 153, 60, 92, 156, 35, 37, 41, 49, 97, 161, 39, 46, 102, 166, 67, 69, 73, 81, 193, 70, 74, 82, 98, 194, 139, 141, 169, 201]
def pairMisIdx : List Nat := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7]
def pairU : List Nat := [0, 3, 5, 6, 7, 1, 2, 5, 6, 7, 5, 6, 7, 1, 2, 3, 4, 6, 7, 0, 3, 6, 7, 1, 2, 3, 4, 7, 2, 3, 4, 5, 7, 1, 2, 5, 6]

def notMisAt : Nat → Nat
  | 0 => 233
  | 1 => 230
  | 2 => 227
  | 3 => 222
  | 4 => 217
  | 5 => 190
  | 6 => 189
  | 7 => 118
  | _ => 255

def pairAt : Nat → Nat
  | 0 => 23
  | 1 => 30
  | 2 => 54
  | 3 => 86
  | 4 => 150
  | 5 => 27
  | 6 => 29
  | 7 => 57
  | 8 => 89
  | 9 => 153
  | 10 => 60
  | 11 => 92
  | 12 => 156
  | 13 => 35
  | 14 => 37
  | 15 => 41
  | 16 => 49
  | 17 => 97
  | 18 => 161
  | 19 => 39
  | 20 => 46
  | 21 => 102
  | 22 => 166
  | 23 => 67
  | 24 => 69
  | 25 => 73
  | 26 => 81
  | 27 => 193
  | 28 => 70
  | 29 => 74
  | 30 => 82
  | 31 => 98
  | 32 => 194
  | 33 => 139
  | 34 => 141
  | 35 => 169
  | 36 => 201
  | _ => 0

theorem pairAt_eq (p : Nat) (hp : p < P) : pairAt p = pairArr.getD p 0 := by
  have : ∀ q : Fin P, pairAt q.val = pairArr.getD q.val 0 := by decide +kernel
  exact this ⟨p, hp⟩

theorem notMisAt_bit (i : Nat) (hi : i < M) (v : Fin 8) :
    (notMisAt i).testBit v.val = !((misArr.getD i 0).testBit v.val) := by
  have : ∀ (q : Fin M) (w : Fin 8), (notMisAt q.val).testBit w.val = !((misArr.getD q.val 0).testBit w.val) := by
    decide +kernel
  exact this ⟨i, hi⟩ v

def ormNib0 : Nat → Nat
  | 0 => 0
  | 1 => 22
  | 2 => 25
  | 3 => 31
  | 4 => 28
  | 5 => 30
  | 6 => 29
  | 7 => 31
  | 8 => 33
  | 9 => 55
  | 10 => 57
  | 11 => 63
  | 12 => 61
  | 13 => 63
  | 14 => 61
  | 15 => 63
  | _ => 0

def ormNib1 : Nat → Nat
  | 0 => 0
  | 1 => 38
  | 2 => 65
  | 3 => 103
  | 4 => 66
  | 5 => 102
  | 6 => 67
  | 7 => 103
  | 8 => 137
  | 9 => 175
  | 10 => 201
  | 11 => 239
  | 12 => 203
  | 13 => 239
  | 14 => 203
  | 15 => 239
  | _ => 0

def ormNib2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | _ => 0

def ormNib3 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | _ => 0

def bareLo : Nat → Nat
  | 0 => 0
  | 1 => 170
  | 2 => 81
  | 3 => 251
  | 4 => 21
  | 5 => 191
  | 6 => 85
  | 7 => 255
  | 8 => 134
  | 9 => 174
  | 10 => 215
  | 11 => 255
  | 12 => 151
  | 13 => 191
  | 14 => 215
  | 15 => 255
  | _ => 0

def bareHi : Nat → Nat
  | 0 => 0
  | 1 => 7
  | 2 => 24
  | 3 => 31
  | 4 => 96
  | 5 => 103
  | 6 => 120
  | 7 => 127
  | 8 => 128
  | 9 => 135
  | 10 => 152
  | 11 => 159
  | 12 => 224
  | 13 => 231
  | 14 => 248
  | 15 => 255
  | _ => 0

def ormFn (mf : Nat) : Nat :=
  or0 (or0 (ormNib0 (mf % 16)) (ormNib1 ((mf / 16) % 16)))
      (or0 (ormNib2 ((mf / 256) % 16)) (ormNib3 ((mf / 4096) % 16)))

def bareMisFn (B : Nat) : Nat :=
  or0 (bareLo (B % 16)) (bareHi ((B / 16) % 16))

def ctzFn (g : Nat) : Nat := if bitAt g 0 then 0 else if bitAt g 1 then 1 else if bitAt g 2 then 2 else if bitAt g 3 then 3 else if bitAt g 4 then 4 else if bitAt g 5 then 5 else if bitAt g 6 then 6 else if bitAt g 7 then 7 else 0

def maskToSet (m : Nat) : Finset (Fin 8) :=
  Finset.univ.filter (fun v : Fin 8 => m.testBit v.val)

theorem mem_maskToSet (m : Nat) (v : Fin 8) : v ∈ maskToSet m ↔ m.testBit v.val = true := by
  simp [maskToSet]

def setToMask (S : Finset (Fin 8)) : Nat :=
  (List.finRange 8).foldl (fun acc v => if v ∈ S then acc ||| (1 <<< v.val) else acc) 0

theorem testBit_one_shift (w v : Nat) :
    (1 <<< w).testBit v = decide (v = w) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : w ≤ v
  · simp only [decide_eq_true h, Bool.true_and]
    by_cases heq : v = w
    · subst heq; simp
    · have hdiv : 1 / 2 ^ (v - w) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp [Nat.testBit_eq_decide_div_mod_eq, hdiv, heq]
  · have hne : v ≠ w := by omega
    simp [h, hne]

theorem testBit_setToMask_aux (S : Finset (Fin 8)) :
    ∀ (l : List (Fin 8)) (acc : Nat) (v : Fin 8),
      (l.foldl (fun a w => if w ∈ S then a ||| (1 <<< w.val) else a) acc).testBit v.val =
        (acc.testBit v.val || decide (v ∈ l ∧ v ∈ S)) := by
  intro l
  induction l with
  | nil => intro acc v; simp
  | cons w ws ih =>
    intro acc v
    rw [List.foldl_cons, ih]
    by_cases hw : w ∈ S
    · simp only [hw, ↓reduceIte, Nat.testBit_lor, testBit_one_shift]
      by_cases hvw : v = w
      · subst hvw; simp [hw]
      · have hne : v.val ≠ w.val := fun h => hvw (Fin.ext h)
        simp [hvw, hne]
    · simp only [hw, ↓reduceIte]
      by_cases hvw : v = w
      · subst hvw; simp [hw]
      · simp [hvw]

theorem testBit_setToMask (S : Finset (Fin 8)) (v : Fin 8) :
    (setToMask S).testBit v.val = decide (v ∈ S) := by
  unfold setToMask
  rw [testBit_setToMask_aux]
  simp [List.mem_finRange]

def gateSetToMask {k : Nat} (G : Finset (Fin k)) : Nat :=
  (List.finRange k).foldl (fun acc j => if j ∈ G then acc ||| (1 <<< j.val) else acc) 0

theorem testBit_gateSetToMask_aux {k : Nat} (G : Finset (Fin k)) :
    ∀ (l : List (Fin k)) (acc : Nat) (j : Fin k),
      (l.foldl (fun a w => if w ∈ G then a ||| (1 <<< w.val) else a) acc).testBit j.val =
        (acc.testBit j.val || decide (j ∈ l ∧ j ∈ G)) := by
  intro l
  induction l with
  | nil => intro acc j; simp
  | cons w ws ih =>
    intro acc j
    rw [List.foldl_cons, ih]
    by_cases hw : w ∈ G
    · simp only [hw, ↓reduceIte, Nat.testBit_lor, testBit_one_shift]
      by_cases hjw : j = w
      · subst hjw; simp [hw]
      · have hne : j.val ≠ w.val := fun h => hjw (Fin.ext h)
        simp [hjw, hne]
    · simp only [hw, ↓reduceIte]
      by_cases hjw : j = w
      · subst hjw; simp [hw]
      · simp [hjw]

theorem testBit_gateSetToMask {k : Nat} (G : Finset (Fin k)) (j : Fin k) :
    (gateSetToMask G).testBit j.val = decide (j ∈ G) := by
  unfold gateSetToMask
  rw [testBit_gateSetToMask_aux]
  simp [List.mem_finRange]

structure Circ3 where
  lv0 : Nat
  lv1 : Nat
  lv2 : Nat
  rv0 : Nat
  rv1 : Nat
  rv2 : Nat
  lg1 : Nat
  lg2 : Nat
  rg1 : Nat
  rg2 : Nat
  out : Nat

def Circ3.evalSide0 (lv : Nat) (m : Nat) : Bool := (lv &&& m) != 0

def Circ3.evalG0 (c : Circ3) (m : Nat) : Bool :=
  Circ3.evalSide0 c.lv0 m && Circ3.evalSide0 c.rv0 m

def Circ3.evalSide1 (v g : Nat) (g0 : Bool) (m : Nat) : Bool :=
  ((v &&& m) != 0) || (g.testBit 0 && g0)

def Circ3.evalG1 (c : Circ3) (m : Nat) : Bool :=
  let g0 := c.evalG0 m
  Circ3.evalSide1 c.lv1 c.lg1 g0 m && Circ3.evalSide1 c.rv1 c.rg1 g0 m

def Circ3.evalSide2 (v g : Nat) (g0 g1 : Bool) (m : Nat) : Bool :=
  ((v &&& m) != 0) || (g.testBit 0 && g0) || (g.testBit 1 && g1)

def Circ3.evalG2 (c : Circ3) (m : Nat) : Bool :=
  let g0 := c.evalG0 m
  let g1 := c.evalG1 m
  Circ3.evalSide2 c.lv2 c.lg2 g0 g1 m && Circ3.evalSide2 c.rv2 c.rg2 g0 g1 m

def Circ3.evalOut (c : Circ3) (m : Nat) : Bool :=
  (c.out.testBit 0 && c.evalG0 m) ||
  (c.out.testBit 1 && c.evalG1 m) ||
  (c.out.testBit 2 && c.evalG2 m)

def Circ3.swap0 (c : Circ3) : Circ3 := { c with lv0 := c.rv0, rv0 := c.lv0 }
def Circ3.swap1 (c : Circ3) : Circ3 := { c with lv1 := c.rv1, rv1 := c.lv1, lg1 := c.rg1, rg1 := c.lg1 }
def Circ3.swap2 (c : Circ3) : Circ3 := { c with lv2 := c.rv2, rv2 := c.lv2, lg2 := c.rg2, rg2 := c.lg2 }

theorem swap0_evalG0 (c : Circ3) (m : Nat) : c.swap0.evalG0 m = c.evalG0 m := by
  simp [Circ3.swap0, Circ3.evalG0, Bool.and_comm]
theorem swap0_evalG1 (c : Circ3) (m : Nat) : c.swap0.evalG1 m = c.evalG1 m := by
  simp [Circ3.swap0, Circ3.evalG1, Circ3.evalG0, Bool.and_comm]
theorem swap0_evalG2 (c : Circ3) (m : Nat) : c.swap0.evalG2 m = c.evalG2 m := by
  simp [Circ3.swap0, Circ3.evalG2, Circ3.evalG1, Circ3.evalG0, Bool.and_comm]
theorem swap0_evalOut (c : Circ3) (m : Nat) : c.swap0.evalOut m = c.evalOut m := by
  unfold Circ3.evalOut; rw [swap0_evalG0, swap0_evalG1, swap0_evalG2]; rfl

theorem swap1_evalG0 (c : Circ3) (m : Nat) : c.swap1.evalG0 m = c.evalG0 m := rfl
theorem swap1_evalG1 (c : Circ3) (m : Nat) : c.swap1.evalG1 m = c.evalG1 m := by
  simp [Circ3.swap1, Circ3.evalG1, Circ3.evalG0, Bool.and_comm]
theorem swap1_evalG2 (c : Circ3) (m : Nat) : c.swap1.evalG2 m = c.evalG2 m := by
  simp [Circ3.swap1, Circ3.evalG2, Circ3.evalG1, Circ3.evalG0, Bool.and_comm]
theorem swap1_evalOut (c : Circ3) (m : Nat) : c.swap1.evalOut m = c.evalOut m := by
  unfold Circ3.evalOut; rw [swap1_evalG0, swap1_evalG1, swap1_evalG2]; rfl

theorem swap2_evalG0 (c : Circ3) (m : Nat) : c.swap2.evalG0 m = c.evalG0 m := rfl
theorem swap2_evalG1 (c : Circ3) (m : Nat) : c.swap2.evalG1 m = c.evalG1 m := rfl
theorem swap2_evalG2 (c : Circ3) (m : Nat) : c.swap2.evalG2 m = c.evalG2 m := by
  simp [Circ3.swap2, Circ3.evalG2, Circ3.evalG1, Circ3.evalG0, Bool.and_comm]
theorem swap2_evalOut (c : Circ3) (m : Nat) : c.swap2.evalOut m = c.evalOut m := by
  unfold Circ3.evalOut; rw [swap2_evalG0, swap2_evalG1, swap2_evalG2]; rfl

theorem land_ne_zero_of_bit (a b k : Nat)
    (ha : a.testBit k = true) (hb : b.testBit k = true) : ((a &&& b) != 0) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h0
  have := congrArg (fun x => x.testBit k) h0
  rw [Nat.testBit_land, ha, hb, Nat.zero_testBit] at this
  exact Bool.noConfusion this

theorem land_ne_zero_iff (a b : Nat) (ha : a < 256) :
    ((a &&& b) != 0) = true ↔ ∃ v : Fin 8, a.testBit v.val = true ∧ b.testBit v.val = true := by
  constructor
  · intro h
    simp only [bne_iff_ne, ne_eq] at h
    by_contra hno
    push Not at hno
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.zero_testBit]
    by_cases hi : i < 8
    · cases ha1 : a.testBit i
      · simp
      · have := hno ⟨i, hi⟩ ha1
        simp [this]
    · have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have : a < 2 ^ i := lt_of_lt_of_le ha hpow
      rw [Nat.testBit_lt_two_pow this]
      simp
  · rintro ⟨v, hv1, hv2⟩
    exact land_ne_zero_of_bit a b v.val hv1 hv2

theorem setToMask_lt (S : Finset (Fin 8)) : setToMask S < 256 := by
  suffices ∀ (l : List (Fin 8)) (acc : Nat), acc < 2 ^ 8 →
      l.foldl (fun a w => if w ∈ S then a ||| (1 <<< w.val) else a) acc < 2 ^ 8 from
    this (List.finRange 8) 0 (by decide)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons w ws ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    split_ifs
    · have h1 : 1 <<< w.val < 2 ^ 8 := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) w.isLt
      exact Nat.or_lt_two_pow h h1
    · exact h

theorem mask_meet_iff (B : Finset (Fin 8)) (m : Nat) :
    ((setToMask B &&& m) != 0) = true ↔ ∃ v ∈ B, v ∈ maskToSet m := by
  rw [land_ne_zero_iff _ _ (setToMask_lt B)]
  constructor
  · rintro ⟨v, h1, h2⟩
    rw [testBit_setToMask, decide_eq_true_eq] at h1
    exact ⟨v, h1, (mem_maskToSet m v).2 h2⟩
  · rintro ⟨v, h1, h2⟩
    exact ⟨v, by rw [testBit_setToMask, decide_eq_true_eq]; exact h1, (mem_maskToSet m v).1 h2⟩

theorem gateValFuel_stable (C : AndCountCircuit 8) (U : Finset (Fin 8)) :
    ∀ (k : Nat) (d : Nat) (i : Fin C.size), i.val ≤ k → k + 1 ≤ d →
      C.gateValFuel U d i = C.gateValFuel U (k + 1) i := by
  intro k
  induction k with
  | zero =>
    intro d i hi hd
    cases d with
    | zero => omega
    | succ d' =>
      simp only [AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue]
      have h0 : ∀ j : Fin C.size, ¬ (j < i) := by
        intro j hlt; have : j.val < i.val := hlt; omega
      simp [h0]
  | succ k ih =>
    intro d i hi hd
    cases d with
    | zero => omega
    | succ d' =>
      rw [AndCountCircuit.gateValFuel, AndCountCircuit.gateValFuel]
      simp only [AndCountCircuit.sideTrue]
      have hsub : ∀ j : Fin C.size, j < i →
          C.gateValFuel U d' j = C.gateValFuel U (k + 1) j := by
        intro j hlt
        exact ih d' j (by have : j.val < i.val := hlt; omega) (by omega)
      have hside : ∀ (B : Finset (Fin 8)) (F : Finset (Fin C.size)),
          decide ((∃ v ∈ B, v ∈ U) ∨ ∃ j ∈ F, j < i ∧ C.gateValFuel U d' j = true) =
          decide ((∃ v ∈ B, v ∈ U) ∨ ∃ j ∈ F, j < i ∧ C.gateValFuel U (k + 1) j = true) := by
        intro B F
        rw [decide_eq_decide]
        exact or_congr_right (exists_congr fun j =>
          and_congr_right fun _ => and_congr_right fun hlt => by rw [hsub j hlt])
      rw [hside, hside]

def toCirc3 (C : AndCountCircuit 8) : Circ3 where
  lv0 := if h : 0 < C.size then setToMask (C.leftVars ⟨0, h⟩) else 0
  rv0 := if h : 0 < C.size then setToMask (C.rightVars ⟨0, h⟩) else 0
  lv1 := if h : 1 < C.size then setToMask (C.leftVars ⟨1, h⟩) else 0
  rv1 := if h : 1 < C.size then setToMask (C.rightVars ⟨1, h⟩) else 0
  lg1 := if h : 1 < C.size then gateSetToMask (C.leftGates ⟨1, h⟩) else 0
  rg1 := if h : 1 < C.size then gateSetToMask (C.rightGates ⟨1, h⟩) else 0
  lv2 := if h : 2 < C.size then setToMask (C.leftVars ⟨2, h⟩) else 0
  rv2 := if h : 2 < C.size then setToMask (C.rightVars ⟨2, h⟩) else 0
  lg2 := if h : 2 < C.size then gateSetToMask (C.leftGates ⟨2, h⟩) else 0
  rg2 := if h : 2 < C.size then gateSetToMask (C.rightGates ⟨2, h⟩) else 0
  out := gateSetToMask C.outGates

theorem toCirc3_g0 (C : AndCountCircuit 8) (h : 0 < C.size) (m : Nat) :
    (toCirc3 C).evalG0 m = C.gateVal (maskToSet m) ⟨0, h⟩ := by
  unfold AndCountCircuit.gateVal
  rw [gateValFuel_stable C (maskToSet m) 0 C.size ⟨0, h⟩ (Nat.le_refl 0) h]
  simp only [toCirc3, h, ↓reduceDIte, Circ3.evalG0, Circ3.evalSide0,
    AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue]
  have hno : ∀ j : Fin C.size, ¬ (j < ⟨0, h⟩) := fun j hlt => Nat.not_lt_zero j.val hlt
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, mask_meet_iff, hno, false_and, and_false,
    exists_false, or_false]

theorem toCirc3_g1 (C : AndCountCircuit 8) (h : 1 < C.size) (m : Nat) :
    (toCirc3 C).evalG1 m = C.gateVal (maskToSet m) ⟨1, h⟩ := by
  have h0 : 0 < C.size := by omega
  have hg0 : (toCirc3 C).evalG0 m = C.gateValFuel (maskToSet m) 1 ⟨0, h0⟩ := by
    rw [toCirc3_g0 C h0 m, AndCountCircuit.gateVal,
      gateValFuel_stable C (maskToSet m) 0 C.size ⟨0, h0⟩ (Nat.le_refl 0) h0]
  unfold AndCountCircuit.gateVal
  rw [gateValFuel_stable C (maskToSet m) 1 C.size ⟨1, h⟩ (Nat.le_refl 1) h]
  rw [AndCountCircuit.gateValFuel]
  simp only [Circ3.evalG1, Circ3.evalSide1, AndCountCircuit.sideTrue]
  rw [hg0]
  simp only [toCirc3, h, ↓reduceDIte]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, mask_meet_iff]
  have side_eq : ∀ (G : Finset (Fin C.size)),
      ((gateSetToMask G).testBit 0 = true ∧ C.gateValFuel (maskToSet m) 1 ⟨0, h0⟩ = true) ↔
        ∃ j ∈ G, j < ⟨1, h⟩ ∧ C.gateValFuel (maskToSet m) 1 j = true := by
    intro G
    have ht := testBit_gateSetToMask G ⟨0, h0⟩
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨0, h0⟩, of_decide_eq_true (ht ▸ h1), show (0 : Nat) < 1 from by omega, h2⟩
    · rintro ⟨j, hjG, hjlt, hjv⟩
      have hjv0 : j.val = 0 := by have : j.val < 1 := hjlt; omega
      have hj0 : j = ⟨0, h0⟩ := Fin.ext hjv0
      subst hj0
      exact ⟨by rw [ht]; exact decide_eq_true hjG, hjv⟩
  simp only [side_eq]

theorem toCirc3_g2 (C : AndCountCircuit 8) (h : 2 < C.size) (m : Nat) :
    (toCirc3 C).evalG2 m = C.gateVal (maskToSet m) ⟨2, h⟩ := by
  have h0 : 0 < C.size := by omega
  have h1 : 1 < C.size := by omega
  have hg0 : (toCirc3 C).evalG0 m = C.gateValFuel (maskToSet m) 2 ⟨0, h0⟩ := by
    rw [toCirc3_g0 C h0 m, AndCountCircuit.gateVal,
      gateValFuel_stable C (maskToSet m) 0 C.size ⟨0, h0⟩ (Nat.le_refl 0) h0,
      gateValFuel_stable C (maskToSet m) 0 2 ⟨0, h0⟩ (Nat.le_refl 0) (by omega)]
  have hg1 : (toCirc3 C).evalG1 m = C.gateValFuel (maskToSet m) 2 ⟨1, h1⟩ := by
    rw [toCirc3_g1 C h1 m, AndCountCircuit.gateVal,
      gateValFuel_stable C (maskToSet m) 1 C.size ⟨1, h1⟩ (Nat.le_refl 1) h1]
  unfold AndCountCircuit.gateVal
  rw [gateValFuel_stable C (maskToSet m) 2 C.size ⟨2, h⟩ (Nat.le_refl 2) h]
  rw [AndCountCircuit.gateValFuel]
  simp only [Circ3.evalG2, Circ3.evalSide2, AndCountCircuit.sideTrue]
  rw [hg0, hg1]
  simp only [toCirc3, h, ↓reduceDIte]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, mask_meet_iff]
  have side_eq : ∀ (G : Finset (Fin C.size)),
      (((gateSetToMask G).testBit 0 = true ∧ C.gateValFuel (maskToSet m) 2 ⟨0, h0⟩ = true) ∨
       ((gateSetToMask G).testBit 1 = true ∧ C.gateValFuel (maskToSet m) 2 ⟨1, h1⟩ = true)) ↔
        ∃ j ∈ G, j < ⟨2, h⟩ ∧ C.gateValFuel (maskToSet m) 2 j = true := by
    intro G
    have ht0 := testBit_gateSetToMask G ⟨0, h0⟩
    have ht1 := testBit_gateSetToMask G ⟨1, h1⟩
    constructor
    · rintro (⟨hA, hB⟩ | ⟨hA, hB⟩)
      · exact ⟨⟨0, h0⟩, of_decide_eq_true (ht0 ▸ hA), show (0 : Nat) < 2 from by omega, hB⟩
      · exact ⟨⟨1, h1⟩, of_decide_eq_true (ht1 ▸ hA), show (1 : Nat) < 2 from by omega, hB⟩
    · rintro ⟨j, hjG, hjlt, hjv⟩
      have hcases : j.val = 0 ∨ j.val = 1 := by have : j.val < 2 := hjlt; omega
      rcases hcases with hj0 | hj1
      · have : j = ⟨0, h0⟩ := Fin.ext hj0; subst this
        exact Or.inl ⟨by rw [ht0]; exact decide_eq_true hjG, hjv⟩
      · have : j = ⟨1, h1⟩ := Fin.ext hj1; subst this
        exact Or.inr ⟨by rw [ht1]; exact decide_eq_true hjG, hjv⟩
  simp only [or_assoc, side_eq]

theorem gateSetToMask_lt {k : Nat} (G : Finset (Fin k)) : gateSetToMask G < 2 ^ k := by
  suffices ∀ (l : List (Fin k)) (acc : Nat), acc < 2 ^ k →
      l.foldl (fun a w => if w ∈ G then a ||| (1 <<< w.val) else a) acc < 2 ^ k from
    this (List.finRange k) 0 (Nat.two_pow_pos _)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons w ws ih =>
    intro acc h; rw [List.foldl_cons]; apply ih
    split_ifs
    · apply Nat.or_lt_two_pow h
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by omega) w.isLt
    · exact h

theorem toCirc3_evalOut (C : AndCountCircuit 8) (hsz : C.size ≤ 3) (hno : C.outVars = ∅) (m : Nat) :
    (toCirc3 C).evalOut m = C.eval (maskToSet m) := by
  rw [Bool.eq_iff_iff]
  have hout_eq : (toCirc3 C).out = gateSetToMask C.outGates := rfl
  simp only [Circ3.evalOut, hout_eq, AndCountCircuit.eval, hno, Finset.notMem_empty, false_and,
    exists_false, false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hbit : ∀ (k : Nat), (gateSetToMask C.outGates).testBit k = true ↔
      ∃ hk : k < C.size, ⟨k, hk⟩ ∈ C.outGates := by
    intro k
    by_cases hk : k < C.size
    · rw [testBit_gateSetToMask C.outGates ⟨k, hk⟩, decide_eq_true_eq]
      exact ⟨fun h => ⟨hk, h⟩, fun ⟨_, h⟩ => h⟩
    · have hge : 2 ^ C.size ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (gateSetToMask_lt C.outGates) hge)]
      simp [hk]
  constructor
  · rintro ((⟨h0, hv⟩ | ⟨h1, hv⟩) | ⟨h2, hv⟩)
    · obtain ⟨hk, hmem⟩ := (hbit 0).1 h0
      exact ⟨⟨0, hk⟩, hmem, by rw [← toCirc3_g0 C hk m]; exact hv⟩
    · obtain ⟨hk, hmem⟩ := (hbit 1).1 h1
      exact ⟨⟨1, hk⟩, hmem, by rw [← toCirc3_g1 C hk m]; exact hv⟩
    · obtain ⟨hk, hmem⟩ := (hbit 2).1 h2
      exact ⟨⟨2, hk⟩, hmem, by rw [← toCirc3_g2 C hk m]; exact hv⟩
  · rintro ⟨j, hj, hv⟩
    have hjlt : j.val < 3 := by omega
    have hcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hk : 0 < C.size := by omega
      have heq : j = ⟨0, hk⟩ := Fin.ext h0; subst heq
      exact Or.inl (Or.inl ⟨(hbit 0).2 ⟨hk, hj⟩, by rw [toCirc3_g0 C hk m]; exact hv⟩)
    · have hk : 1 < C.size := by omega
      have heq : j = ⟨1, hk⟩ := Fin.ext h1; subst heq
      exact Or.inl (Or.inr ⟨(hbit 1).2 ⟨hk, hj⟩, by rw [toCirc3_g1 C hk m]; exact hv⟩)
    · have hk : 2 < C.size := by omega
      have heq : j = ⟨2, hk⟩ := Fin.ext h2; subst heq
      exact Or.inr ⟨(hbit 2).2 ⟨hk, hj⟩, by rw [toCirc3_g2 C hk m]; exact hv⟩

structure State where
  om : Nat
  mf0 : Nat
  mf1 : Nat
  mf2 : Nat
  mf3 : Nat
  mf4 : Nat
  mf5 : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat
  gmf0 : Nat
  gmf1 : Nat
  gmf2 : Nat
  al2 : Nat
  al3 : Nat
  al4 : Nat
  al5 : Nat
  mu2 : Nat
  mu3 : Nat
  mu4 : Nat
  mu5 : Nat

def initState (om : Nat) : State :=
  ⟨om, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 0, 0, 0, 1, 1, 3, 3, 0, 0, 0, 0⟩

def evalPair (pm : Nat) (st : State) : Bool :=
  let g0 := ((st.b0 &&& pm) != 0) && ((st.b1 &&& pm) != 0)
  let g1 := (((st.b2 &&& pm) != 0) || (bitAt st.al2 0 && g0)) &&
            (((st.b3 &&& pm) != 0) || (bitAt st.al3 0 && g0))
  let g2 := (((st.b4 &&& pm) != 0) || (bitAt st.al4 0 && g0) || (bitAt st.al4 1 && g1)) &&
            (((st.b5 &&& pm) != 0) || (bitAt st.al5 0 && g0) || (bitAt st.al5 1 && g1))
  (bitAt st.om 0 && g0) || (bitAt st.om 1 && g1) || (bitAt st.om 2 && g2)

def updSide (mf mv : Nat) : Nat × Nat :=
  let mf' := mf ||| (allM ^^^ (mv &&& allM))
  (mf', mv &&& (allM ^^^ (mf' &&& allM)))

def updGate (gmf smL smR : Nat) : Nat × Nat :=
  let gm := smL &&& smR &&& (allM ^^^ (gmf &&& allM))
  (gmf ||| (allM ^^^ (gm &&& allM)), gm)

def stepProp (st : State) : State :=
  let gmf0 := if bitAt st.om 0 then allM else st.gmf0
  let gmf1 := if bitAt st.om 1 then allM else st.gmf1
  let gmf2 := if bitAt st.om 2 then allM else st.gmf2
  let gmf1 := if bitAt st.mu5 1 then or0 gmf1 st.mf5 else gmf1
  let gmf0 := if bitAt st.mu5 0 then or0 gmf0 st.mf5 else gmf0
  let gmf1 := if bitAt st.mu4 1 then or0 gmf1 st.mf4 else gmf1
  let gmf0 := if bitAt st.mu4 0 then or0 gmf0 st.mf4 else gmf0
  let gmf0 := if bitAt st.mu3 0 then or0 gmf0 st.mf3 else gmf0
  let gmf0 := if bitAt st.mu2 0 then or0 gmf0 st.mf2 else gmf0
  let p0 := updSide st.mf0 (bareMisFn st.b0)
  let p1 := updSide st.mf1 (bareMisFn st.b1)
  let q0 := updGate gmf0 p0.2 p1.2
  let p2 := updSide st.mf2 (or0 (bareMisFn st.b2) (if bitAt st.al2 0 then q0.2 else 0))
  let p3 := updSide st.mf3 (or0 (bareMisFn st.b3) (if bitAt st.al3 0 then q0.2 else 0))
  let q1 := updGate gmf1 p2.2 p3.2
  let p4 := updSide st.mf4 (or0 (or0 (bareMisFn st.b4) (if bitAt st.al4 0 then q0.2 else 0)) (if bitAt st.al4 1 then q1.2 else 0))
  let p5 := updSide st.mf5 (or0 (or0 (bareMisFn st.b5) (if bitAt st.al5 0 then q0.2 else 0)) (if bitAt st.al5 1 then q1.2 else 0))
  let q2 := updGate gmf2 p4.2 p5.2
  let b0' := if p0.1 == st.mf0 then st.b0 else 255 ^^^ ormFn p0.1
  let b1' := if p1.1 == st.mf1 then st.b1 else 255 ^^^ ormFn p1.1
  let b2' := if p2.1 == st.mf2 then st.b2 else 255 ^^^ ormFn p2.1
  let b3' := if p3.1 == st.mf3 then st.b3 else 255 ^^^ ormFn p3.1
  let b4' := if p4.1 == st.mf4 then st.b4 else 255 ^^^ ormFn p4.1
  let b5' := if p5.1 == st.mf5 then st.b5 else 255 ^^^ ormFn p5.1
  { st with mf0 := p0.1, mf1 := p1.1, mf2 := p2.1, mf3 := p3.1, mf4 := p4.1, mf5 := p5.1,
             b0 := b0', b1 := b1', b2 := b2', b3 := b3', b4 := b4', b5 := b5',
             gmf0 := q0.1, gmf1 := q1.1, gmf2 := q2.1 }

def setBitFast (x i : Nat) : Nat := if bitAt x i then x else x + pow2 i

theorem add_two_pow_eq_or : ∀ (i x : Nat), x.testBit i = false → x + 2 ^ i = x ||| 2 ^ i
  | 0, x, hx => by
    have h0 : x % 2 = 0 := by simp [Nat.testBit_zero] at hx; omega
    have h1 : (x + 1) % 2 = 1 := by omega
    have hd : (x + 1) / 2 = x / 2 := by omega
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_lor]
    cases k with
    | zero => simp [Nat.testBit_zero, h0, h1]
    | succ k => simp [Nat.testBit_succ, hd]
  | i + 1, x, hx => by
    have hih := add_two_pow_eq_or i (x / 2) (by simpa [Nat.testBit_succ] using hx)
    have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_lor]
    cases k with
    | zero => simp [Nat.testBit_zero, h2]
    | succ k =>
      have hd : (x + 2 ^ (i + 1)) / 2 = x / 2 + 2 ^ i := by rw [h2, Nat.add_mul_div_left _ _ (by omega)]
      rw [Nat.testBit_succ, hd, hih, Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_succ, h2, Nat.mul_div_right _ (by omega)]

theorem setBitFast_testBit (x i j : Nat) :
    (setBitFast x i).testBit j = (x.testBit j || decide (j = i)) := by
  have h1 : setBitFast x i = x ||| (1 <<< i) := by
    unfold setBitFast
    rw [bitAt_eq_testBit, pow2_eq]
    by_cases h : x.testBit i = true
    · simp only [h, ↓reduceIte]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_lor, testBit_one_shift]
      by_cases hk : k = i
      · subst hk; simp [h]
      · simp [hk]
    · have hf : x.testBit i = false := by cases hx : x.testBit i <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [add_two_pow_eq_or i x hf, Nat.shiftLeft_eq, one_mul]
  rw [h1, Nat.testBit_lor, testBit_one_shift]

def checkCert : Nat → State → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, st, stream =>
    let op := stream % 128
    let rest := stream / 128
    if op < 64 then
      if op < P && !evalPair (pairAt op) st then some rest else none
    else if op < 112 then
      let k := (op - 64) / 16
      let i := (op - 64) % 16
      if i < M then
        let nm := notMisAt i
        if k == 0 then
          if bitAt st.gmf0 i then
            match checkCert fuel { st with mf0 := setBitFast st.mf0 i, b0 := st.b0 &&& nm } rest with
            | none => none
            | some r1 => checkCert fuel { st with mf1 := setBitFast st.mf1 i, b1 := st.b1 &&& nm } r1
          else none
        else if k == 1 then
          if bitAt st.gmf1 i then
            match checkCert fuel { st with mf2 := setBitFast st.mf2 i, b2 := st.b2 &&& nm } rest with
            | none => none
            | some r1 => checkCert fuel { st with mf3 := setBitFast st.mf3 i, b3 := st.b3 &&& nm } r1
          else none
        else if k == 2 then
          if bitAt st.gmf2 i then
            match checkCert fuel { st with mf4 := setBitFast st.mf4 i, b4 := st.b4 &&& nm } rest with
            | none => none
            | some r1 => checkCert fuel { st with mf5 := setBitFast st.mf5 i, b5 := st.b5 &&& nm } r1
          else none
        else none
      else none
    else if op < 118 then
      let u := op - 112
      if u == 0 then
        match checkCert fuel { st with al2 := st.al2 &&& 2 } rest with
        | none => none
        | some r1 => checkCert fuel { st with mu2 := st.mu2 ||| 1 } r1
      else if u == 1 then
        match checkCert fuel { st with al3 := st.al3 &&& 2 } rest with
        | none => none
        | some r1 => checkCert fuel { st with mu3 := st.mu3 ||| 1 } r1
      else if u == 2 then
        match checkCert fuel { st with al4 := st.al4 &&& 2 } rest with
        | none => none
        | some r1 => checkCert fuel { st with mu4 := st.mu4 ||| 1 } r1
      else if u == 3 then
        match checkCert fuel { st with al4 := st.al4 &&& 1 } rest with
        | none => none
        | some r1 => checkCert fuel { st with mu4 := st.mu4 ||| 2 } r1
      else if u == 4 then
        match checkCert fuel { st with al5 := st.al5 &&& 2 } rest with
        | none => none
        | some r1 => checkCert fuel { st with mu5 := st.mu5 ||| 1 } r1
      else
        match checkCert fuel { st with al5 := st.al5 &&& 1 } rest with
        | none => none
        | some r1 => checkCert fuel { st with mu5 := st.mu5 ||| 2 } r1
    else if op == 118 then
      if st.mf0 == 0 && st.mf1 == 0 && st.b0 == 255 && st.b1 == 255 && st.gmf0 != 0 then
        let i := ctzFn st.gmf0
        if i < M && bitAt st.gmf0 i then
          checkCert fuel { st with mf0 := pow2 i, b0 := notMisAt i } rest
        else none
      else none
    else if op == 119 then
      if st.mf2 == 0 && st.mf3 == 0 && st.b2 == 255 && st.b3 == 255 && st.al2 == st.al3 && st.mu2 == st.mu3 && st.gmf1 != 0 then
        let i := ctzFn st.gmf1
        if i < M && bitAt st.gmf1 i then
          checkCert fuel { st with mf2 := pow2 i, b2 := notMisAt i } rest
        else none
      else none
    else if op == 120 then
      if st.mf4 == 0 && st.mf5 == 0 && st.b4 == 255 && st.b5 == 255 && st.al4 == st.al5 && st.mu4 == st.mu5 && st.gmf2 != 0 then
        let i := ctzFn st.gmf2
        if i < M && bitAt st.gmf2 i then
          checkCert fuel { st with mf4 := pow2 i, b4 := notMisAt i } rest
        else none
      else none
    else if op == 121 then
      checkCert fuel (stepProp st) rest
    else none

structure Sat (c : Circ3) (st : State) : Prop where
  hout : ∀ k < 3, c.out.testBit k = st.om.testBit k
  hmis : ∀ i < M, c.evalOut (misArr.getD i 0) = false
  hpair : ∀ p < P, c.evalOut (pairArr.getD p 0) = true
  hmf0 : ∀ i < M, st.mf0.testBit i = true → Circ3.evalSide0 c.lv0 (misArr.getD i 0) = false
  hmf1 : ∀ i < M, st.mf1.testBit i = true → Circ3.evalSide0 c.rv0 (misArr.getD i 0) = false
  hmf2 : ∀ i < M, st.mf2.testBit i = true → Circ3.evalSide1 c.lv1 c.lg1 (c.evalG0 (misArr.getD i 0)) (misArr.getD i 0) = false
  hmf3 : ∀ i < M, st.mf3.testBit i = true → Circ3.evalSide1 c.rv1 c.rg1 (c.evalG0 (misArr.getD i 0)) (misArr.getD i 0) = false
  hmf4 : ∀ i < M, st.mf4.testBit i = true → Circ3.evalSide2 c.lv2 c.lg2 (c.evalG0 (misArr.getD i 0)) (c.evalG1 (misArr.getD i 0)) (misArr.getD i 0) = false
  hmf5 : ∀ i < M, st.mf5.testBit i = true → Circ3.evalSide2 c.rv2 c.rg2 (c.evalG0 (misArr.getD i 0)) (c.evalG1 (misArr.getD i 0)) (misArr.getD i 0) = false
  hb0 : ∀ v : Fin 8, c.lv0.testBit v.val = true → st.b0.testBit v.val = true
  hb1 : ∀ v : Fin 8, c.rv0.testBit v.val = true → st.b1.testBit v.val = true
  hb2 : ∀ v : Fin 8, c.lv1.testBit v.val = true → st.b2.testBit v.val = true
  hb3 : ∀ v : Fin 8, c.rv1.testBit v.val = true → st.b3.testBit v.val = true
  hb4 : ∀ v : Fin 8, c.lv2.testBit v.val = true → st.b4.testBit v.val = true
  hb5 : ∀ v : Fin 8, c.rv2.testBit v.val = true → st.b5.testBit v.val = true
  hgmf0 : ∀ i < M, st.gmf0.testBit i = true → c.evalG0 (misArr.getD i 0) = false
  hgmf1 : ∀ i < M, st.gmf1.testBit i = true → c.evalG1 (misArr.getD i 0) = false
  hgmf2 : ∀ i < M, st.gmf2.testBit i = true → c.evalG2 (misArr.getD i 0) = false
  hal2 : c.lg1.testBit 0 = true → st.al2.testBit 0 = true
  hal3 : c.rg1.testBit 0 = true → st.al3.testBit 0 = true
  hal40 : c.lg2.testBit 0 = true → st.al4.testBit 0 = true
  hal41 : c.lg2.testBit 1 = true → st.al4.testBit 1 = true
  hal50 : c.rg2.testBit 0 = true → st.al5.testBit 0 = true
  hal51 : c.rg2.testBit 1 = true → st.al5.testBit 1 = true
  hmu2 : st.mu2.testBit 0 = true → c.lg1.testBit 0 = true
  hmu3 : st.mu3.testBit 0 = true → c.rg1.testBit 0 = true
  hmu40 : st.mu4.testBit 0 = true → c.lg2.testBit 0 = true
  hmu41 : st.mu4.testBit 1 = true → c.lg2.testBit 1 = true
  hmu50 : st.mu5.testBit 0 = true → c.rg2.testBit 0 = true
  hmu51 : st.mu5.testBit 1 = true → c.rg2.testBit 1 = true
  hlv0 : c.lv0 < 256
  hrv0 : c.rv0 < 256
  hlv1 : c.lv1 < 256
  hrv1 : c.rv1 < 256
  hlv2 : c.lv2 < 256
  hrv2 : c.rv2 < 256

theorem allM_bit (i : Nat) (hi : i < M) : allM.testBit i = true := by
  have : ∀ j : Fin M, allM.testBit j.val = true := by decide +kernel
  exact this ⟨i, hi⟩

theorem testBit_255_xor (x : Nat) (v : Fin 8) :
    (255 ^^^ x).testBit v.val = !(x.testBit v.val) := by
  rw [Nat.testBit_xor]
  have h255 : (255 : Nat).testBit v.val = true := by fin_cases v <;> decide
  rw [h255]; simp

theorem testBit_allM_xor (x : Nat) (i : Nat) (hi : i < M) :
    (allM ^^^ (x &&& allM)).testBit i = !(x.testBit i) := by
  rw [Nat.testBit_xor, Nat.testBit_land, allM_bit i hi]
  simp

theorem testBit_div_mod16 (x s k : Nat) (hk : k < 4) :
    ((x / 2 ^ s) % 16).testBit k = x.testBit (s + k) := by
  have h16 : (16 : Nat) = 2 ^ 4 := by decide
  rw [h16, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

theorem ormNib0_ex : ∀ x : Fin 16, ∀ v : Fin 8, (ormNib0 x.val).testBit v.val = true →
    ∃ k : Fin 4, k.val < M ∧ x.val.testBit k.val = true ∧ (misArr.getD k.val 0).testBit v.val = true := by
  decide +kernel

theorem ormNib1_ex : ∀ x : Fin 16, ∀ v : Fin 8, (ormNib1 x.val).testBit v.val = true →
    ∃ k : Fin 4, 4 + k.val < M ∧ x.val.testBit k.val = true ∧ (misArr.getD (4 + k.val) 0).testBit v.val = true := by
  decide +kernel

theorem ormNib2_ex : ∀ x : Fin 16, ∀ v : Fin 8, (ormNib2 x.val).testBit v.val = true →
    ∃ k : Fin 4, 8 + k.val < M ∧ x.val.testBit k.val = true ∧ (misArr.getD (8 + k.val) 0).testBit v.val = true := by
  decide +kernel

theorem ormNib3_ex : ∀ x : Fin 16, ∀ v : Fin 8, (ormNib3 x.val).testBit v.val = true →
    ∃ k : Fin 4, 12 + k.val < M ∧ x.val.testBit k.val = true ∧ (misArr.getD (12 + k.val) 0).testBit v.val = true := by
  decide +kernel

theorem orm_ex (mf : Nat) (v : Fin 8) (h : (ormFn mf).testBit v.val = true) :
    ∃ j < M, mf.testBit j = true ∧ (misArr.getD j 0).testBit v.val = true := by
  unfold ormFn at h
  simp only [testBit_or0, Bool.or_eq_true] at h
  rcases h with (h0 | h1) | (h2 | h3)
  · obtain ⟨k, hlt, hx, hm⟩ := ormNib0_ex ⟨mf % 16, Nat.mod_lt _ (by omega)⟩ v h0
    have htb := testBit_div_mod16 mf 0 k.val k.isLt
    simp only [pow_zero, Nat.div_one, Nat.zero_add] at htb
    exact ⟨k.val, hlt, htb ▸ hx, hm⟩
  · obtain ⟨k, hlt, hx, hm⟩ := ormNib1_ex ⟨(mf / 16) % 16, Nat.mod_lt _ (by omega)⟩ v h1
    have htb := testBit_div_mod16 mf 4 k.val k.isLt
    exact ⟨4 + k.val, hlt, htb ▸ hx, hm⟩
  · obtain ⟨k, hlt, hx, hm⟩ := ormNib2_ex ⟨(mf / 256) % 16, Nat.mod_lt _ (by omega)⟩ v h2
    have htb := testBit_div_mod16 mf 8 k.val k.isLt
    exact ⟨8 + k.val, hlt, htb ▸ hx, hm⟩
  · obtain ⟨k, hlt, hx, hm⟩ := ormNib3_ex ⟨(mf / 4096) % 16, Nat.mod_lt _ (by omega)⟩ v h3
    have htb := testBit_div_mod16 mf 12 k.val k.isLt
    exact ⟨12 + k.val, hlt, htb ▸ hx, hm⟩

theorem bareLo_bit : ∀ x : Fin 16, ∀ v : Fin 4, ∀ i : Fin M,
    x.val.testBit v.val = true → (misArr.getD i.val 0).testBit v.val = true →
    (bareLo x.val).testBit i.val = true := by decide +kernel

theorem bareHi_bit : ∀ x : Fin 16, ∀ v : Fin 4, ∀ i : Fin M,
    x.val.testBit v.val = true → (misArr.getD i.val 0).testBit (4 + v.val) = true →
    (bareHi x.val).testBit i.val = true := by decide +kernel

theorem bareMis_bit (B : Nat) (v : Fin 8) (i : Nat) (hi : i < M)
    (hB : B.testBit v.val = true) (hm : (misArr.getD i 0).testBit v.val = true) :
    (bareMisFn B).testBit i = true := by
  unfold bareMisFn
  rw [testBit_or0, Bool.or_eq_true]
  by_cases hv : v.val < 4
  · left
    have htb := testBit_div_mod16 B 0 v.val hv
    simp only [pow_zero, Nat.div_one, Nat.zero_add] at htb
    exact bareLo_bit ⟨B % 16, Nat.mod_lt _ (by omega)⟩ ⟨v.val, hv⟩ ⟨i, hi⟩ (htb.symm ▸ hB) hm
  · right
    have hv' : v.val - 4 < 4 := by omega
    have htb := testBit_div_mod16 B 4 (v.val - 4) hv'
    have h4 : 4 + (v.val - 4) = v.val := by omega
    rw [h4] at htb
    exact bareHi_bit ⟨(B / 16) % 16, Nat.mod_lt _ (by omega)⟩ ⟨v.val - 4, hv'⟩ ⟨i, hi⟩ (htb.symm ▸ hB) (h4.symm ▸ hm)

theorem bare_ub_bit (vMask mf : Nat) (hv : vMask < 256)
    (hfalse : ∀ j < M, mf.testBit j = true → ((vMask &&& misArr.getD j 0) != 0) = false)
    (v : Fin 8) (hv1 : vMask.testBit v.val = true) :
    (255 ^^^ ormFn mf).testBit v.val = true := by
  rw [testBit_255_xor]
  cases h : (ormFn mf).testBit v.val
  · rfl
  · exfalso
    obtain ⟨j, hj, hmj, hvj⟩ := orm_ex mf v h
    have htrue : ((vMask &&& misArr.getD j 0) != 0) = true :=
      land_ne_zero_of_bit vMask _ v.val hv1 hvj
    rw [hfalse j hj hmj] at htrue
    exact Bool.noConfusion htrue

theorem b_upd_notMis (vMask b i : Nat) (hi : i < M)
    (hb : ∀ v : Fin 8, vMask.testBit v.val = true → b.testBit v.val = true)
    (hf : ((vMask &&& misArr.getD i 0) != 0) = false) :
    ∀ v : Fin 8, vMask.testBit v.val = true → (b &&& notMisAt i).testBit v.val = true := by
  intro v hv1
  rw [Nat.testBit_land, hb v hv1, notMisAt_bit i hi v, Bool.true_and]
  cases hm : (misArr.getD i 0).testBit v.val
  · rfl
  · have ht := land_ne_zero_of_bit vMask (misArr.getD i 0) v.val hv1 hm
    rw [hf] at ht; exact Bool.noConfusion ht

theorem bare_ub_mis_b (vMask b : Nat) (hv : vMask < 256)
    (hb : ∀ v : Fin 8, vMask.testBit v.val = true → b.testBit v.val = true)
    (i : Nat) (hi : i < M) (htrue : ((vMask &&& misArr.getD i 0) != 0) = true) :
    (bareMisFn b).testBit i = true := by
  obtain ⟨v, hv1, hv2⟩ := (land_ne_zero_iff vMask _ hv).1 htrue
  exact bareMis_bit b v i hi (hb v hv1) hv2

theorem sideHas_ub (vMask b pm : Nat) (hv : vMask < 256)
    (hb : ∀ v : Fin 8, vMask.testBit v.val = true → b.testBit v.val = true)
    (htrue : ((vMask &&& pm) != 0) = true) :
    ((b &&& pm) != 0) = true := by
  obtain ⟨v, hv1, hv2⟩ := (land_ne_zero_iff vMask pm hv).1 htrue
  exact land_ne_zero_of_bit b pm v.val (hb v hv1) hv2

theorem evalPair_sound (c : Circ3) (st : State) (h : Sat c st) (p : Nat) (hp : p < P) :
    evalPair (pairAt p) st = true := by
  rw [pairAt_eq p hp]
  set pm := pairArr.getD p 0
  have hg0 : c.evalG0 pm = true → (((st.b0 &&& pm) != 0) && ((st.b1 &&& pm) != 0)) = true := by
    intro ht; simp only [Circ3.evalG0, Circ3.evalSide0, Bool.and_eq_true] at ht ⊢
    exact ⟨sideHas_ub _ _ _ h.hlv0 h.hb0 ht.1, sideHas_ub _ _ _ h.hrv0 h.hb1 ht.2⟩
  set g0u := ((st.b0 &&& pm) != 0) && ((st.b1 &&& pm) != 0)
  have hg1 : c.evalG1 pm = true → ((((st.b2 &&& pm) != 0) || (bitAt st.al2 0 && g0u)) &&
      (((st.b3 &&& pm) != 0) || (bitAt st.al3 0 && g0u))) = true := by
    intro ht
    simp only [Circ3.evalG1, Circ3.evalSide1, bitAt_eq_testBit, Bool.and_eq_true, Bool.or_eq_true] at ht ⊢
    constructor
    · rcases ht.1 with h1 | ⟨h1, h2⟩
      · exact Or.inl (sideHas_ub _ _ _ h.hlv1 h.hb2 h1)
      · exact Or.inr ⟨h.hal2 h1, hg0 h2⟩
    · rcases ht.2 with h1 | ⟨h1, h2⟩
      · exact Or.inl (sideHas_ub _ _ _ h.hrv1 h.hb3 h1)
      · exact Or.inr ⟨h.hal3 h1, hg0 h2⟩
  set g1u := (((st.b2 &&& pm) != 0) || (bitAt st.al2 0 && g0u)) &&
             (((st.b3 &&& pm) != 0) || (bitAt st.al3 0 && g0u))
  have hg2 : c.evalG2 pm = true →
      ((((st.b4 &&& pm) != 0) || (bitAt st.al4 0 && g0u) || (bitAt st.al4 1 && g1u)) &&
       (((st.b5 &&& pm) != 0) || (bitAt st.al5 0 && g0u) || (bitAt st.al5 1 && g1u))) = true := by
    intro ht
    simp only [Circ3.evalG2, Circ3.evalSide2, bitAt_eq_testBit, Bool.and_eq_true, Bool.or_eq_true] at ht ⊢
    constructor
    · rcases ht.1 with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact Or.inl (Or.inl (sideHas_ub _ _ _ h.hlv2 h.hb4 h1))
      · exact Or.inl (Or.inr ⟨h.hal40 h1, hg0 h2⟩)
      · exact Or.inr ⟨h.hal41 h1, hg1 h2⟩
    · rcases ht.2 with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact Or.inl (Or.inl (sideHas_ub _ _ _ h.hrv2 h.hb5 h1))
      · exact Or.inl (Or.inr ⟨h.hal50 h1, hg0 h2⟩)
      · exact Or.inr ⟨h.hal51 h1, hg1 h2⟩
  have hcp := h.hpair p hp
  unfold Circ3.evalOut at hcp
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hcp
  unfold evalPair
  dsimp only
  rcases hcp with (⟨h0, hv⟩ | ⟨h1, hv⟩) | ⟨h2, hv⟩
  · have h0' : bitAt st.om 0 = true := by rw [bitAt_eq_testBit, ← h.hout 0 (by omega)]; exact h0
    have hv' := hg0 hv
    dsimp only [g0u] at hv'
    rw [h0', hv']; simp
  · have h1' : bitAt st.om 1 = true := by rw [bitAt_eq_testBit, ← h.hout 1 (by omega)]; exact h1
    have hv' := hg1 hv
    dsimp only [g1u, g0u] at hv'
    rw [h1', hv']; simp
  · have h2' : bitAt st.om 2 = true := by rw [bitAt_eq_testBit, ← h.hout 2 (by omega)]; exact h2
    have hv' := hg2 hv
    dsimp only [g1u, g0u] at hv'
    rw [h2', hv']; simp

theorem updSide_sound (f : Nat → Bool) (mf mv : Nat)
    (hmf : ∀ i < M, mf.testBit i = true → f i = false)
    (hmv : ∀ i < M, f i = true → mv.testBit i = true) :
    (∀ i < M, (updSide mf mv).1.testBit i = true → f i = false) ∧
    (∀ i < M, f i = true → (updSide mf mv).2.testBit i = true) := by
  have h1 : ∀ i < M, (mf ||| (allM ^^^ (mv &&& allM))).testBit i = true → f i = false := by
    intro i hi hb
    rw [Nat.testBit_lor, testBit_allM_xor _ i hi, Bool.or_eq_true] at hb
    rcases hb with ha | hb
    · exact hmf i hi ha
    · cases hf : f i
      · rfl
      · rw [hmv i hi hf] at hb; exact Bool.noConfusion hb
  refine ⟨h1, ?_⟩
  intro i hi hf
  dsimp only [updSide]
  rw [Nat.testBit_land, testBit_allM_xor _ i hi, hmv i hi hf, Bool.true_and]
  cases hb : (mf ||| (allM ^^^ (mv &&& allM))).testBit i
  · rfl
  · rw [h1 i hi hb] at hf; exact Bool.noConfusion hf

theorem updGate_sound (fL fR : Nat → Bool) (gmf smL smR : Nat)
    (hgmf : ∀ i < M, gmf.testBit i = true → (fL i && fR i) = false)
    (hL : ∀ i < M, fL i = true → smL.testBit i = true)
    (hR : ∀ i < M, fR i = true → smR.testBit i = true) :
    (∀ i < M, (updGate gmf smL smR).1.testBit i = true → (fL i && fR i) = false) ∧
    (∀ i < M, (fL i && fR i) = true → (updGate gmf smL smR).2.testBit i = true) := by
  have hgm : ∀ i < M, (fL i && fR i) = true → (smL &&& smR &&& (allM ^^^ (gmf &&& allM))).testBit i = true := by
    intro i hi ht
    have ht' := Bool.and_eq_true_iff.1 ht
    rw [Nat.testBit_land, Nat.testBit_land, testBit_allM_xor _ i hi, hL i hi ht'.1, hR i hi ht'.2]
    cases hb : gmf.testBit i
    · rfl
    · rw [hgmf i hi hb] at ht; exact Bool.noConfusion ht
  refine ⟨?_, hgm⟩
  intro i hi hb
  dsimp only [updGate] at hb
  rw [Nat.testBit_lor, testBit_allM_xor _ i hi, Bool.or_eq_true] at hb
  rcases hb with h1 | h2
  · exact hgmf i hi h1
  · cases hf : (fL i && fR i)
    · rfl
    · rw [hgm i hi hf] at h2; exact Bool.noConfusion h2

theorem stepProp_sound (c : Circ3) (st : State) (h : Sat c st) : Sat c (stepProp st) := by
  have hG0_om : ∀ i < M, (if bitAt st.om 0 then allM else st.gmf0).testBit i = true → c.evalG0 (misArr.getD i 0) = false := by
    intro i hi hb; rw [bitAt_eq_testBit] at hb; split_ifs at hb with hom
    · have ho := h.hmis i hi; unfold Circ3.evalOut at ho; rw [h.hout 0 (by omega), hom] at ho; simp at ho; exact ho.1.1
    · exact h.hgmf0 i hi hb
  have hG1_om : ∀ i < M, (if bitAt st.om 1 then allM else st.gmf1).testBit i = true → c.evalG1 (misArr.getD i 0) = false := by
    intro i hi hb; rw [bitAt_eq_testBit] at hb; split_ifs at hb with hom
    · have ho := h.hmis i hi; unfold Circ3.evalOut at ho; rw [h.hout 1 (by omega), hom] at ho; simp at ho; exact ho.1.2
    · exact h.hgmf1 i hi hb
  have hG2_om : ∀ i < M, (if bitAt st.om 2 then allM else st.gmf2).testBit i = true → c.evalG2 (misArr.getD i 0) = false := by
    intro i hi hb; rw [bitAt_eq_testBit] at hb; split_ifs at hb with hom
    · have ho := h.hmis i hi; unfold Circ3.evalOut at ho; rw [h.hout 2 (by omega), hom] at ho; simp at ho; exact ho.2
    · exact h.hgmf2 i hi hb
  let gmf0_0 := if bitAt st.om 0 then allM else st.gmf0
  let gmf1_0 := if bitAt st.om 1 then allM else st.gmf1
  let gmf2_0 := if bitAt st.om 2 then allM else st.gmf2
  let gmf1_1 := if bitAt st.mu5 1 then or0 gmf1_0 st.mf5 else gmf1_0
  let gmf0_1 := if bitAt st.mu5 0 then or0 gmf0_0 st.mf5 else gmf0_0
  let gmf1_2 := if bitAt st.mu4 1 then or0 gmf1_1 st.mf4 else gmf1_1
  let gmf0_2 := if bitAt st.mu4 0 then or0 gmf0_1 st.mf4 else gmf0_1
  let gmf0_3 := if bitAt st.mu3 0 then or0 gmf0_2 st.mf3 else gmf0_2
  let gmf0_4 := if bitAt st.mu2 0 then or0 gmf0_3 st.mf2 else gmf0_3
  have hG1_1 : ∀ i < M, gmf1_1.testBit i = true → c.evalG1 (misArr.getD i 0) = false := by
    intro i hi hb; dsimp only [gmf1_1] at hb; rw [bitAt_eq_testBit] at hb; split_ifs at hb with hmu
    · rw [testBit_or0, Bool.or_eq_true] at hb; rcases hb with h1 | h2
      · exact hG1_om i hi h1
      · have hs := h.hmf5 i hi h2; unfold Circ3.evalSide2 at hs; rw [h.hmu51 hmu] at hs; simp at hs; exact hs.2
    · exact hG1_om i hi hb
  have hG0_1 : ∀ i < M, gmf0_1.testBit i = true → c.evalG0 (misArr.getD i 0) = false := by
    intro i hi hb; dsimp only [gmf0_1] at hb; rw [bitAt_eq_testBit] at hb; split_ifs at hb with hmu
    · rw [testBit_or0, Bool.or_eq_true] at hb; rcases hb with h1 | h2
      · exact hG0_om i hi h1
      · have hs := h.hmf5 i hi h2; unfold Circ3.evalSide2 at hs; rw [h.hmu50 hmu] at hs; simp at hs; exact hs.1.2
    · exact hG0_om i hi hb
  have hG1_2 : ∀ i < M, gmf1_2.testBit i = true → c.evalG1 (misArr.getD i 0) = false := by
    intro i hi hb; dsimp only [gmf1_2] at hb; rw [bitAt_eq_testBit] at hb; split_ifs at hb with hmu
    · rw [testBit_or0, Bool.or_eq_true] at hb; rcases hb with h1 | h2
      · exact hG1_1 i hi h1
      · have hs := h.hmf4 i hi h2; unfold Circ3.evalSide2 at hs; rw [h.hmu41 hmu] at hs; simp at hs; exact hs.2
    · exact hG1_1 i hi hb
  have hG0_2 : ∀ i < M, gmf0_2.testBit i = true → c.evalG0 (misArr.getD i 0) = false := by
    intro i hi hb; dsimp only [gmf0_2] at hb; rw [bitAt_eq_testBit] at hb; split_ifs at hb with hmu
    · rw [testBit_or0, Bool.or_eq_true] at hb; rcases hb with h1 | h2
      · exact hG0_1 i hi h1
      · have hs := h.hmf4 i hi h2; unfold Circ3.evalSide2 at hs; rw [h.hmu40 hmu] at hs; simp at hs; exact hs.1.2
    · exact hG0_1 i hi hb
  have hG0_3 : ∀ i < M, gmf0_3.testBit i = true → c.evalG0 (misArr.getD i 0) = false := by
    intro i hi hb; dsimp only [gmf0_3] at hb; rw [bitAt_eq_testBit] at hb; split_ifs at hb with hmu
    · rw [testBit_or0, Bool.or_eq_true] at hb; rcases hb with h1 | h2
      · exact hG0_2 i hi h1
      · have hs := h.hmf3 i hi h2; unfold Circ3.evalSide1 at hs; rw [h.hmu3 hmu] at hs; simp at hs; exact hs.2
    · exact hG0_2 i hi hb
  have hG0_4 : ∀ i < M, gmf0_4.testBit i = true → c.evalG0 (misArr.getD i 0) = false := by
    intro i hi hb; dsimp only [gmf0_4] at hb; rw [bitAt_eq_testBit] at hb; split_ifs at hb with hmu
    · rw [testBit_or0, Bool.or_eq_true] at hb; rcases hb with h1 | h2
      · exact hG0_3 i hi h1
      · have hs := h.hmf2 i hi h2; unfold Circ3.evalSide1 at hs; rw [h.hmu2 hmu] at hs; simp at hs; exact hs.2
    · exact hG0_3 i hi hb
  let p0 := updSide st.mf0 (bareMisFn st.b0)
  let p1 := updSide st.mf1 (bareMisFn st.b1)
  let q0 := updGate gmf0_4 p0.2 p1.2
  let mv2 := or0 (bareMisFn st.b2) (if bitAt st.al2 0 then q0.2 else 0)
  let mv3 := or0 (bareMisFn st.b3) (if bitAt st.al3 0 then q0.2 else 0)
  let p2 := updSide st.mf2 mv2
  let p3 := updSide st.mf3 mv3
  let q1 := updGate gmf1_2 p2.2 p3.2
  let mv4 := or0 (or0 (bareMisFn st.b4) (if bitAt st.al4 0 then q0.2 else 0)) (if bitAt st.al4 1 then q1.2 else 0)
  let mv5 := or0 (or0 (bareMisFn st.b5) (if bitAt st.al5 0 then q0.2 else 0)) (if bitAt st.al5 1 then q1.2 else 0)
  let p4 := updSide st.mf4 mv4
  let p5 := updSide st.mf5 mv5
  let q2 := updGate gmf2_0 p4.2 p5.2
  have hp0 := updSide_sound (fun i => Circ3.evalSide0 c.lv0 (misArr.getD i 0)) st.mf0 (bareMisFn st.b0) h.hmf0
    (fun i hi ht => bare_ub_mis_b c.lv0 st.b0 h.hlv0 h.hb0 i hi ht)
  have hp1 := updSide_sound (fun i => Circ3.evalSide0 c.rv0 (misArr.getD i 0)) st.mf1 (bareMisFn st.b1) h.hmf1
    (fun i hi ht => bare_ub_mis_b c.rv0 st.b1 h.hrv0 h.hb1 i hi ht)
  have hq0 := updGate_sound (fun i => Circ3.evalSide0 c.lv0 (misArr.getD i 0))
    (fun i => Circ3.evalSide0 c.rv0 (misArr.getD i 0)) gmf0_4 p0.2 p1.2 hG0_4 hp0.2 hp1.2
  have hp2 := updSide_sound (fun i => Circ3.evalSide1 c.lv1 c.lg1 (c.evalG0 (misArr.getD i 0)) (misArr.getD i 0)) st.mf2 mv2 h.hmf2 (by
    intro i hi ht; simp only [Circ3.evalSide1, Bool.or_eq_true, Bool.and_eq_true] at ht
    dsimp only [mv2]; rw [testBit_or0, Bool.or_eq_true]; rcases ht with h1 | ⟨h1, h2⟩
    · exact Or.inl (bare_ub_mis_b c.lv1 st.b2 h.hlv1 h.hb2 i hi h1)
    · exact Or.inr (by simp only [bitAt_eq_testBit, h.hal2 h1, ↓reduceIte]; exact hq0.2 i hi h2))
  have hp3 := updSide_sound (fun i => Circ3.evalSide1 c.rv1 c.rg1 (c.evalG0 (misArr.getD i 0)) (misArr.getD i 0)) st.mf3 mv3 h.hmf3 (by
    intro i hi ht; simp only [Circ3.evalSide1, Bool.or_eq_true, Bool.and_eq_true] at ht
    dsimp only [mv3]; rw [testBit_or0, Bool.or_eq_true]; rcases ht with h1 | ⟨h1, h2⟩
    · exact Or.inl (bare_ub_mis_b c.rv1 st.b3 h.hrv1 h.hb3 i hi h1)
    · exact Or.inr (by simp only [bitAt_eq_testBit, h.hal3 h1, ↓reduceIte]; exact hq0.2 i hi h2))
  have hq1 := updGate_sound (fun i => Circ3.evalSide1 c.lv1 c.lg1 (c.evalG0 (misArr.getD i 0)) (misArr.getD i 0))
    (fun i => Circ3.evalSide1 c.rv1 c.rg1 (c.evalG0 (misArr.getD i 0)) (misArr.getD i 0)) gmf1_2 p2.2 p3.2 hG1_2 hp2.2 hp3.2
  have hp4 := updSide_sound (fun i => Circ3.evalSide2 c.lv2 c.lg2 (c.evalG0 (misArr.getD i 0)) (c.evalG1 (misArr.getD i 0)) (misArr.getD i 0)) st.mf4 mv4 h.hmf4 (by
    intro i hi ht; simp only [Circ3.evalSide2, Bool.or_eq_true, Bool.and_eq_true] at ht
    dsimp only [mv4]; rw [testBit_or0, testBit_or0, Bool.or_eq_true, Bool.or_eq_true]
    rcases ht with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (bare_ub_mis_b c.lv2 st.b4 h.hlv2 h.hb4 i hi h1))
    · exact Or.inl (Or.inr (by simp only [bitAt_eq_testBit, h.hal40 h1, ↓reduceIte]; exact hq0.2 i hi h2))
    · exact Or.inr (by simp only [bitAt_eq_testBit, h.hal41 h1, ↓reduceIte]; exact hq1.2 i hi h2))
  have hp5 := updSide_sound (fun i => Circ3.evalSide2 c.rv2 c.rg2 (c.evalG0 (misArr.getD i 0)) (c.evalG1 (misArr.getD i 0)) (misArr.getD i 0)) st.mf5 mv5 h.hmf5 (by
    intro i hi ht; simp only [Circ3.evalSide2, Bool.or_eq_true, Bool.and_eq_true] at ht
    dsimp only [mv5]; rw [testBit_or0, testBit_or0, Bool.or_eq_true, Bool.or_eq_true]
    rcases ht with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (bare_ub_mis_b c.rv2 st.b5 h.hrv2 h.hb5 i hi h1))
    · exact Or.inl (Or.inr (by simp only [bitAt_eq_testBit, h.hal50 h1, ↓reduceIte]; exact hq0.2 i hi h2))
    · exact Or.inr (by simp only [bitAt_eq_testBit, h.hal51 h1, ↓reduceIte]; exact hq1.2 i hi h2))
  have hq2 := updGate_sound (fun i => Circ3.evalSide2 c.lv2 c.lg2 (c.evalG0 (misArr.getD i 0)) (c.evalG1 (misArr.getD i 0)) (misArr.getD i 0))
    (fun i => Circ3.evalSide2 c.rv2 c.rg2 (c.evalG0 (misArr.getD i 0)) (c.evalG1 (misArr.getD i 0)) (misArr.getD i 0)) gmf2_0 p4.2 p5.2 hG2_om hp4.2 hp5.2
  have hb0' : ∀ v : Fin 8, c.lv0.testBit v.val = true → (if p0.1 == st.mf0 then st.b0 else 255 ^^^ ormFn p0.1).testBit v.val = true := by
    intro v hv1; split_ifs; exact h.hb0 v hv1; exact bare_ub_bit c.lv0 p0.1 h.hlv0 hp0.1 v hv1
  have hb1' : ∀ v : Fin 8, c.rv0.testBit v.val = true → (if p1.1 == st.mf1 then st.b1 else 255 ^^^ ormFn p1.1).testBit v.val = true := by
    intro v hv1; split_ifs; exact h.hb1 v hv1; exact bare_ub_bit c.rv0 p1.1 h.hrv0 hp1.1 v hv1
  have hb2' : ∀ v : Fin 8, c.lv1.testBit v.val = true → (if p2.1 == st.mf2 then st.b2 else 255 ^^^ ormFn p2.1).testBit v.val = true := by
    intro v hv1; split_ifs; exact h.hb2 v hv1
    exact bare_ub_bit c.lv1 p2.1 h.hlv1 (fun j hj hb => by have hs := hp2.1 j hj hb; unfold Circ3.evalSide1 at hs; exact (Bool.or_eq_false_iff.1 hs).1) v hv1
  have hb3' : ∀ v : Fin 8, c.rv1.testBit v.val = true → (if p3.1 == st.mf3 then st.b3 else 255 ^^^ ormFn p3.1).testBit v.val = true := by
    intro v hv1; split_ifs; exact h.hb3 v hv1
    exact bare_ub_bit c.rv1 p3.1 h.hrv1 (fun j hj hb => by have hs := hp3.1 j hj hb; unfold Circ3.evalSide1 at hs; exact (Bool.or_eq_false_iff.1 hs).1) v hv1
  have hb4' : ∀ v : Fin 8, c.lv2.testBit v.val = true → (if p4.1 == st.mf4 then st.b4 else 255 ^^^ ormFn p4.1).testBit v.val = true := by
    intro v hv1; split_ifs; exact h.hb4 v hv1
    exact bare_ub_bit c.lv2 p4.1 h.hlv2 (fun j hj hb => by have hs := hp4.1 j hj hb; unfold Circ3.evalSide2 at hs; exact (Bool.or_eq_false_iff.1 (Bool.or_eq_false_iff.1 hs).1).1) v hv1
  have hb5' : ∀ v : Fin 8, c.rv2.testBit v.val = true → (if p5.1 == st.mf5 then st.b5 else 255 ^^^ ormFn p5.1).testBit v.val = true := by
    intro v hv1; split_ifs; exact h.hb5 v hv1
    exact bare_ub_bit c.rv2 p5.1 h.hrv2 (fun j hj hb => by have hs := hp5.1 j hj hb; unfold Circ3.evalSide2 at hs; exact (Bool.or_eq_false_iff.1 (Bool.or_eq_false_iff.1 hs).1).1) v hv1
  exact ⟨h.hout, h.hmis, h.hpair, hp0.1, hp1.1, hp2.1, hp3.1, hp4.1, hp5.1,
    hb0', hb1', hb2', hb3', hb4', hb5',
    hq0.1, hq1.1, hq2.1, h.hal2, h.hal3, h.hal40, h.hal41, h.hal50, h.hal51,
    h.hmu2, h.hmu3, h.hmu40, h.hmu41, h.hmu50, h.hmu51,
    h.hlv0, h.hrv0, h.hlv1, h.hrv1, h.hlv2, h.hrv2⟩

theorem testBit_pow2 (i j : Nat) : (pow2 i).testBit j = decide (j = i) := by
  rw [pow2_eq]
  have : 2 ^ i = 1 <<< i := by rw [Nat.shiftLeft_eq, one_mul]
  rw [this, testBit_one_shift]

theorem checkCert_sound : ∀ (fuel : Nat) (st : State) (stream rem : Nat),
    checkCert fuel st stream = some rem → ∀ c : Circ3, ¬ Sat c st := by
  intro fuel
  induction fuel with
  | zero => intro st stream rem h; simp [checkCert] at h
  | succ fuel ih =>
    intro st stream rem h c hsat
    unfold checkCert at h
    set op := stream % 128
    set rest := stream / 128
    by_cases h64 : op < 64
    · simp only [h64, ↓reduceIte] at h
      by_cases hok : (decide (op < P) && !evalPair (pairAt op) st) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
        have htrue := evalPair_sound c st hsat op hok.1
        rw [hok.2] at htrue; exact Bool.noConfusion htrue
      · simp only [hok] at h; simp at h
    · simp only [h64, ↓reduceIte] at h
      by_cases h112 : op < 112
      · simp only [h112, ↓reduceIte] at h
        set k := (op - 64) / 16
        set i := (op - 64) % 16
        by_cases hi : i < M
        · simp only [hi, ↓reduceIte] at h
          by_cases hk0 : (k == 0) = true
          · simp only [hk0, ↓reduceIte] at h
            by_cases hg : bitAt st.gmf0 i = true
            · simp only [hg, ↓reduceIte] at h
              rw [bitAt_eq_testBit] at hg
              cases hm : checkCert fuel { st with mf0 := setBitFast st.mf0 i, b0 := st.b0 &&& notMisAt i } rest with
              | none => rw [hm] at h; simp at h
              | some r1 =>
                rw [hm] at h
                have hgf := hsat.hgmf0 i hi hg
                unfold Circ3.evalG0 at hgf; rw [Bool.and_eq_false_iff] at hgf
                rcases hgf with hl | hr
                · refine ih _ _ _ hm c { hsat with hmf0 := ?_, hb0 := b_upd_notMis c.lv0 st.b0 i hi hsat.hb0 hl }
                  intro j hj hb; rw [setBitFast_testBit, Bool.or_eq_true] at hb
                  rcases hb with hb1 | hb2; exact hsat.hmf0 j hj hb1
                  rw [decide_eq_true_eq] at hb2; subst hb2; exact hl
                · refine ih _ _ _ h c { hsat with hmf1 := ?_, hb1 := b_upd_notMis c.rv0 st.b1 i hi hsat.hb1 hr }
                  intro j hj hb; rw [setBitFast_testBit, Bool.or_eq_true] at hb
                  rcases hb with hb1 | hb2; exact hsat.hmf1 j hj hb1
                  rw [decide_eq_true_eq] at hb2; subst hb2; exact hr
            · simp only [hg] at h; simp at h
          · simp only [hk0] at h
            by_cases hk1 : (k == 1) = true
            · simp only [hk1, ↓reduceIte] at h
              by_cases hg : bitAt st.gmf1 i = true
              · simp only [hg, ↓reduceIte] at h
                rw [bitAt_eq_testBit] at hg
                cases hm : checkCert fuel { st with mf2 := setBitFast st.mf2 i, b2 := st.b2 &&& notMisAt i } rest with
                | none => rw [hm] at h; simp at h
                | some r1 =>
                  rw [hm] at h
                  have hgf := hsat.hgmf1 i hi hg
                  unfold Circ3.evalG1 at hgf; rw [Bool.and_eq_false_iff] at hgf
                  rcases hgf with hl | hr
                  · have hbl : ((c.lv1 &&& misArr.getD i 0) != 0) = false := by
                      unfold Circ3.evalSide1 at hl; exact (Bool.or_eq_false_iff.1 hl).1
                    refine ih _ _ _ hm c { hsat with hmf2 := ?_, hb2 := b_upd_notMis c.lv1 st.b2 i hi hsat.hb2 hbl }
                    intro j hj hb; rw [setBitFast_testBit, Bool.or_eq_true] at hb
                    rcases hb with hb1 | hb2; exact hsat.hmf2 j hj hb1
                    rw [decide_eq_true_eq] at hb2; subst hb2; exact hl
                  · have hbr : ((c.rv1 &&& misArr.getD i 0) != 0) = false := by
                      unfold Circ3.evalSide1 at hr; exact (Bool.or_eq_false_iff.1 hr).1
                    refine ih _ _ _ h c { hsat with hmf3 := ?_, hb3 := b_upd_notMis c.rv1 st.b3 i hi hsat.hb3 hbr }
                    intro j hj hb; rw [setBitFast_testBit, Bool.or_eq_true] at hb
                    rcases hb with hb1 | hb2; exact hsat.hmf3 j hj hb1
                    rw [decide_eq_true_eq] at hb2; subst hb2; exact hr
              · simp only [hg] at h; simp at h
            · simp only [hk1] at h
              by_cases hk2 : (k == 2) = true
              · simp only [hk2, ↓reduceIte] at h
                by_cases hg : bitAt st.gmf2 i = true
                · simp only [hg, ↓reduceIte] at h
                  rw [bitAt_eq_testBit] at hg
                  cases hm : checkCert fuel { st with mf4 := setBitFast st.mf4 i, b4 := st.b4 &&& notMisAt i } rest with
                  | none => rw [hm] at h; simp at h
                  | some r1 =>
                    rw [hm] at h
                    have hgf := hsat.hgmf2 i hi hg
                    unfold Circ3.evalG2 at hgf; rw [Bool.and_eq_false_iff] at hgf
                    rcases hgf with hl | hr
                    · have hbl : ((c.lv2 &&& misArr.getD i 0) != 0) = false := by
                        unfold Circ3.evalSide2 at hl; exact (Bool.or_eq_false_iff.1 (Bool.or_eq_false_iff.1 hl).1).1
                      refine ih _ _ _ hm c { hsat with hmf4 := ?_, hb4 := b_upd_notMis c.lv2 st.b4 i hi hsat.hb4 hbl }
                      intro j hj hb; rw [setBitFast_testBit, Bool.or_eq_true] at hb
                      rcases hb with hb1 | hb2; exact hsat.hmf4 j hj hb1
                      rw [decide_eq_true_eq] at hb2; subst hb2; exact hl
                    · have hbr : ((c.rv2 &&& misArr.getD i 0) != 0) = false := by
                        unfold Circ3.evalSide2 at hr; exact (Bool.or_eq_false_iff.1 (Bool.or_eq_false_iff.1 hr).1).1
                      refine ih _ _ _ h c { hsat with hmf5 := ?_, hb5 := b_upd_notMis c.rv2 st.b5 i hi hsat.hb5 hbr }
                      intro j hj hb; rw [setBitFast_testBit, Bool.or_eq_true] at hb
                      rcases hb with hb1 | hb2; exact hsat.hmf5 j hj hb1
                      rw [decide_eq_true_eq] at hb2; subst hb2; exact hr
                · simp only [hg] at h; simp at h
              · simp only [hk2] at h; simp at h
        · simp only [hi, ↓reduceIte] at h; simp at h
      · simp only [h112, ↓reduceIte] at h
        by_cases h118 : op < 118
        · simp only [h118, ↓reduceIte] at h
          set u := op - 112
          by_cases hu0 : (u == 0) = true
          · simp only [hu0, ↓reduceIte] at h
            cases hm : checkCert fuel { st with al2 := st.al2 &&& 2 } rest with
            | none => rw [hm] at h; simp at h
            | some r1 =>
              rw [hm] at h
              cases hb : c.lg1.testBit 0
              · exact ih _ _ _ hm c { hsat with hal2 := fun ht => by rw [hb] at ht; exact Bool.noConfusion ht }
              · exact ih _ _ _ h c { hsat with hmu2 := fun _ => hb }
          · simp only [hu0] at h
            by_cases hu1 : (u == 1) = true
            · simp only [hu1, ↓reduceIte] at h
              cases hm : checkCert fuel { st with al3 := st.al3 &&& 2 } rest with
              | none => rw [hm] at h; simp at h
              | some r1 =>
                rw [hm] at h
                cases hb : c.rg1.testBit 0
                · exact ih _ _ _ hm c { hsat with hal3 := fun ht => by rw [hb] at ht; exact Bool.noConfusion ht }
                · exact ih _ _ _ h c { hsat with hmu3 := fun _ => hb }
            · simp only [hu1] at h
              by_cases hu2 : (u == 2) = true
              · simp only [hu2, ↓reduceIte] at h
                cases hm : checkCert fuel { st with al4 := st.al4 &&& 2 } rest with
                | none => rw [hm] at h; simp at h
                | some r1 =>
                  rw [hm] at h
                  cases hb : c.lg2.testBit 0
                  · refine ih _ _ _ hm c { hsat with hal40 := fun ht => by rw [hb] at ht; exact Bool.noConfusion ht, hal41 := ?_ }
                    intro ht; rw [Nat.testBit_land, hsat.hal41 ht]; decide
                  · refine ih _ _ _ h c { hsat with hmu40 := fun _ => hb, hmu41 := ?_ }
                    intro ht; rw [Nat.testBit_lor, show (1 : Nat).testBit 1 = false by decide, Bool.or_false] at ht; exact hsat.hmu41 ht
              · simp only [hu2] at h
                by_cases hu3 : (u == 3) = true
                · simp only [hu3, ↓reduceIte] at h
                  cases hm : checkCert fuel { st with al4 := st.al4 &&& 1 } rest with
                  | none => rw [hm] at h; simp at h
                  | some r1 =>
                    rw [hm] at h
                    cases hb : c.lg2.testBit 1
                    · refine ih _ _ _ hm c { hsat with hal40 := ?_, hal41 := fun ht => by rw [hb] at ht; exact Bool.noConfusion ht }
                      intro ht; rw [Nat.testBit_land, hsat.hal40 ht]; decide
                    · refine ih _ _ _ h c { hsat with hmu40 := ?_, hmu41 := fun _ => hb }
                      intro ht; rw [Nat.testBit_lor, show (2 : Nat).testBit 0 = false by decide, Bool.or_false] at ht; exact hsat.hmu40 ht
                · simp only [hu3] at h
                  by_cases hu4 : (u == 4) = true
                  · simp only [hu4, ↓reduceIte] at h
                    cases hm : checkCert fuel { st with al5 := st.al5 &&& 2 } rest with
                    | none => rw [hm] at h; simp at h
                    | some r1 =>
                      rw [hm] at h
                      cases hb : c.rg2.testBit 0
                      · refine ih _ _ _ hm c { hsat with hal50 := fun ht => by rw [hb] at ht; exact Bool.noConfusion ht, hal51 := ?_ }
                        intro ht; rw [Nat.testBit_land, hsat.hal51 ht]; decide
                      · refine ih _ _ _ h c { hsat with hmu50 := fun _ => hb, hmu51 := ?_ }
                        intro ht; rw [Nat.testBit_lor, show (1 : Nat).testBit 1 = false by decide, Bool.or_false] at ht; exact hsat.hmu51 ht
                  · simp only [hu4] at h
                    cases hm : checkCert fuel { st with al5 := st.al5 &&& 1 } rest with
                    | none => rw [hm] at h; simp at h
                    | some r1 =>
                      rw [hm] at h
                      cases hb : c.rg2.testBit 1
                      · refine ih _ _ _ hm c { hsat with hal50 := ?_, hal51 := fun ht => by rw [hb] at ht; exact Bool.noConfusion ht }
                        intro ht; rw [Nat.testBit_land, hsat.hal50 ht]; decide
                      · refine ih _ _ _ h c { hsat with hmu50 := ?_, hmu51 := fun _ => hb }
                        intro ht; rw [Nat.testBit_lor, show (2 : Nat).testBit 0 = false by decide, Bool.or_false] at ht; exact hsat.hmu50 ht
        · simp only [h118, ↓reduceIte] at h
          by_cases h118e : (op == 118) = true
          · simp only [h118e, ↓reduceIte] at h
            by_cases hcnd : (st.mf0 == 0 && st.mf1 == 0 && st.b0 == 255 && st.b1 == 255 && st.gmf0 != 0) = true
            · simp only [hcnd, ↓reduceIte] at h
              set i := ctzFn st.gmf0
              by_cases hig : (decide (i < M) && bitAt st.gmf0 i) = true
              · simp only [hig, ↓reduceIte] at h
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bitAt_eq_testBit] at hcnd hig
                rcases hcnd with ⟨⟨⟨⟨_, hmf1z⟩, _⟩, hb1eq⟩, _⟩
                have hgf := hsat.hgmf0 i hig.1 hig.2
                unfold Circ3.evalG0 at hgf; rw [Bool.and_eq_false_iff] at hgf
                have hnotMis : ∀ (vm : Nat), ((vm &&& misArr.getD i 0) != 0) = false →
                    ∀ v : Fin 8, vm.testBit v.val = true → (notMisAt i).testBit v.val = true := by
                  intro vm hfm v hv1; rw [notMisAt_bit i hig.1 v]
                  cases hm : (misArr.getD i 0).testBit v.val
                  · rfl
                  · have ht := land_ne_zero_of_bit vm (misArr.getD i 0) v.val hv1 hm
                    rw [hfm] at ht; exact Bool.noConfusion ht
                rcases hgf with hl | hr
                · refine ih _ _ _ h c { hsat with hmf0 := ?_, hb0 := hnotMis c.lv0 hl }
                  intro j hj hb; rw [testBit_pow2, decide_eq_true_eq] at hb; subst hb; exact hl
                · refine ih _ _ _ h c.swap0 ⟨hsat.hout, fun j hj => by rw [swap0_evalOut]; exact hsat.hmis j hj,
                    fun p hp => by rw [swap0_evalOut]; exact hsat.hpair p hp,
                    fun j hj hb => by rw [testBit_pow2, decide_eq_true_eq] at hb; subst hb; exact hr,
                    fun j hj hb => by rw [hmf1z] at hb; simp at hb,
                    fun j hj hb => by rw [swap0_evalG0]; exact hsat.hmf2 j hj hb,
                    fun j hj hb => by rw [swap0_evalG0]; exact hsat.hmf3 j hj hb,
                    fun j hj hb => by rw [swap0_evalG0, swap0_evalG1]; exact hsat.hmf4 j hj hb,
                    fun j hj hb => by rw [swap0_evalG0, swap0_evalG1]; exact hsat.hmf5 j hj hb,
                    hnotMis c.rv0 hr,
                    fun v _ => by rw [hb1eq]; fin_cases v <;> decide,
                    hsat.hb2, hsat.hb3, hsat.hb4, hsat.hb5,
                    fun j hj hb => by rw [swap0_evalG0]; exact hsat.hgmf0 j hj hb,
                    fun j hj hb => by rw [swap0_evalG1]; exact hsat.hgmf1 j hj hb,
                    fun j hj hb => by rw [swap0_evalG2]; exact hsat.hgmf2 j hj hb,
                    hsat.hal2, hsat.hal3, hsat.hal40, hsat.hal41, hsat.hal50, hsat.hal51,
                    hsat.hmu2, hsat.hmu3, hsat.hmu40, hsat.hmu41, hsat.hmu50, hsat.hmu51,
                    hsat.hrv0, hsat.hlv0, hsat.hlv1, hsat.hrv1, hsat.hlv2, hsat.hrv2⟩
              · simp only [hig] at h; simp at h
            · simp only [hcnd] at h; simp at h
          · simp only [h118e] at h
            by_cases h119e : (op == 119) = true
            · simp only [h119e, ↓reduceIte] at h
              by_cases hcnd : (st.mf2 == 0 && st.mf3 == 0 && st.b2 == 255 && st.b3 == 255 && st.al2 == st.al3 && st.mu2 == st.mu3 && st.gmf1 != 0) = true
              · simp only [hcnd, ↓reduceIte] at h
                set i := ctzFn st.gmf1
                by_cases hig : (decide (i < M) && bitAt st.gmf1 i) = true
                · simp only [hig, ↓reduceIte] at h
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bitAt_eq_testBit] at hcnd hig
                  rcases hcnd with ⟨⟨⟨⟨⟨⟨_, hmf3z⟩, _⟩, hb3eq⟩, haleq⟩, hmueq⟩, _⟩
                  have hgf := hsat.hgmf1 i hig.1 hig.2
                  unfold Circ3.evalG1 at hgf; rw [Bool.and_eq_false_iff] at hgf
                  have hnotMis : ∀ (vm : Nat), ((vm &&& misArr.getD i 0) != 0) = false →
                      ∀ v : Fin 8, vm.testBit v.val = true → (notMisAt i).testBit v.val = true := by
                    intro vm hfm v hv1; rw [notMisAt_bit i hig.1 v]
                    cases hm : (misArr.getD i 0).testBit v.val
                    · rfl
                    · have ht := land_ne_zero_of_bit vm (misArr.getD i 0) v.val hv1 hm
                      rw [hfm] at ht; exact Bool.noConfusion ht
                  rcases hgf with hl | hr
                  · have hbl : ((c.lv1 &&& misArr.getD i 0) != 0) = false := by
                      unfold Circ3.evalSide1 at hl; exact (Bool.or_eq_false_iff.1 hl).1
                    refine ih _ _ _ h c { hsat with hmf2 := ?_, hb2 := hnotMis c.lv1 hbl }
                    intro j hj hb; rw [testBit_pow2, decide_eq_true_eq] at hb; subst hb; exact hl
                  · have hbr : ((c.rv1 &&& misArr.getD i 0) != 0) = false := by
                      unfold Circ3.evalSide1 at hr; exact (Bool.or_eq_false_iff.1 hr).1
                    refine ih _ _ _ h c.swap1 ⟨hsat.hout, fun j hj => by rw [swap1_evalOut]; exact hsat.hmis j hj,
                      fun p hp => by rw [swap1_evalOut]; exact hsat.hpair p hp,
                      hsat.hmf0, hsat.hmf1,
                      fun j hj hb => by rw [testBit_pow2, decide_eq_true_eq] at hb; subst hb; exact hr,
                      fun j hj hb => by rw [hmf3z] at hb; simp at hb,
                      fun j hj hb => by rw [swap1_evalG0, swap1_evalG1]; exact hsat.hmf4 j hj hb,
                      fun j hj hb => by rw [swap1_evalG0, swap1_evalG1]; exact hsat.hmf5 j hj hb,
                      hsat.hb0, hsat.hb1,
                      hnotMis c.rv1 hbr,
                      fun v _ => by rw [hb3eq]; fin_cases v <;> decide,
                      hsat.hb4, hsat.hb5,
                      fun j hj hb => by rw [swap1_evalG0]; exact hsat.hgmf0 j hj hb,
                      fun j hj hb => by rw [swap1_evalG1]; exact hsat.hgmf1 j hj hb,
                      fun j hj hb => by rw [swap1_evalG2]; exact hsat.hgmf2 j hj hb,
                      fun ht => by rw [haleq]; exact hsat.hal3 ht,
                      fun ht => by rw [← haleq]; exact hsat.hal2 ht,
                      hsat.hal40, hsat.hal41, hsat.hal50, hsat.hal51,
                      fun ht => by rw [hmueq] at ht; exact hsat.hmu3 ht,
                      fun ht => by rw [← hmueq] at ht; exact hsat.hmu2 ht,
                      hsat.hmu40, hsat.hmu41, hsat.hmu50, hsat.hmu51,
                      hsat.hlv0, hsat.hrv0, hsat.hrv1, hsat.hlv1, hsat.hlv2, hsat.hrv2⟩
                · simp only [hig] at h; simp at h
              · simp only [hcnd] at h; simp at h
            · simp only [h119e] at h
              by_cases h120e : (op == 120) = true
              · simp only [h120e, ↓reduceIte] at h
                by_cases hcnd : (st.mf4 == 0 && st.mf5 == 0 && st.b4 == 255 && st.b5 == 255 && st.al4 == st.al5 && st.mu4 == st.mu5 && st.gmf2 != 0) = true
                · simp only [hcnd, ↓reduceIte] at h
                  set i := ctzFn st.gmf2
                  by_cases hig : (decide (i < M) && bitAt st.gmf2 i) = true
                  · simp only [hig, ↓reduceIte] at h
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bitAt_eq_testBit] at hcnd hig
                    rcases hcnd with ⟨⟨⟨⟨⟨⟨_, hmf5z⟩, _⟩, hb5eq⟩, haleq⟩, hmueq⟩, _⟩
                    have hgf := hsat.hgmf2 i hig.1 hig.2
                    unfold Circ3.evalG2 at hgf; rw [Bool.and_eq_false_iff] at hgf
                    have hnotMis : ∀ (vm : Nat), ((vm &&& misArr.getD i 0) != 0) = false →
                        ∀ v : Fin 8, vm.testBit v.val = true → (notMisAt i).testBit v.val = true := by
                      intro vm hfm v hv1; rw [notMisAt_bit i hig.1 v]
                      cases hm : (misArr.getD i 0).testBit v.val
                      · rfl
                      · have ht := land_ne_zero_of_bit vm (misArr.getD i 0) v.val hv1 hm
                        rw [hfm] at ht; exact Bool.noConfusion ht
                    rcases hgf with hl | hr
                    · have hbl : ((c.lv2 &&& misArr.getD i 0) != 0) = false := by
                        unfold Circ3.evalSide2 at hl; exact (Bool.or_eq_false_iff.1 (Bool.or_eq_false_iff.1 hl).1).1
                      refine ih _ _ _ h c { hsat with hmf4 := ?_, hb4 := hnotMis c.lv2 hbl }
                      intro j hj hb; rw [testBit_pow2, decide_eq_true_eq] at hb; subst hb; exact hl
                    · have hbr : ((c.rv2 &&& misArr.getD i 0) != 0) = false := by
                        unfold Circ3.evalSide2 at hr; exact (Bool.or_eq_false_iff.1 (Bool.or_eq_false_iff.1 hr).1).1
                      refine ih _ _ _ h c.swap2 ⟨hsat.hout, fun j hj => by rw [swap2_evalOut]; exact hsat.hmis j hj,
                        fun p hp => by rw [swap2_evalOut]; exact hsat.hpair p hp,
                        hsat.hmf0, hsat.hmf1, hsat.hmf2, hsat.hmf3,
                        fun j hj hb => by rw [testBit_pow2, decide_eq_true_eq] at hb; subst hb; exact hr,
                        fun j hj hb => by rw [hmf5z] at hb; simp at hb,
                        hsat.hb0, hsat.hb1, hsat.hb2, hsat.hb3,
                        hnotMis c.rv2 hbr,
                        fun v _ => by rw [hb5eq]; fin_cases v <;> decide,
                        fun j hj hb => by rw [swap2_evalG0]; exact hsat.hgmf0 j hj hb,
                        fun j hj hb => by rw [swap2_evalG1]; exact hsat.hgmf1 j hj hb,
                        fun j hj hb => by rw [swap2_evalG2]; exact hsat.hgmf2 j hj hb,
                        hsat.hal2, hsat.hal3,
                        fun ht => by rw [haleq]; exact hsat.hal50 ht,
                        fun ht => by rw [haleq]; exact hsat.hal51 ht,
                        fun ht => by rw [← haleq]; exact hsat.hal40 ht,
                        fun ht => by rw [← haleq]; exact hsat.hal41 ht,
                        hsat.hmu2, hsat.hmu3,
                        fun ht => by rw [hmueq] at ht; exact hsat.hmu50 ht,
                        fun ht => by rw [hmueq] at ht; exact hsat.hmu51 ht,
                        fun ht => by rw [← hmueq] at ht; exact hsat.hmu40 ht,
                        fun ht => by rw [← hmueq] at ht; exact hsat.hmu41 ht,
                        hsat.hlv0, hsat.hrv0, hsat.hlv1, hsat.hrv1, hsat.hrv2, hsat.hlv2⟩
                  · simp only [hig] at h; simp at h
                · simp only [hcnd] at h; simp at h
              · simp only [h120e] at h
                by_cases h121e : (op == 121) = true
                · simp only [h121e, ↓reduceIte] at h
                  exact ih _ _ _ h c (stepProp_sound c st hsat)
                · simp only [h121e] at h; simp at h

def cert1 : Nat := 0x180c20107b79

def cert2 : Nat := 0xa279040a279a8180d2f307c860e18043f34c0c2f34b886030bc860e021f9a7c430185e690083e68f6f2183c3f20298685dbc86e206900a3c3bf9

def cert3 : Nat := 0x1e86b8da7e4695075630d860aa02a710301a4028f98fdfb79

def cert4 : Nat := 0x550051f20830185e430185e7151055227904180e2f344154f2083011e1a1f91a541d68c021f9c626b868fe40e7f39a1791e340910757cc6f39a189ae063f90d9fc86ca0a9f90d8c0c2f38a882a913ce400180d2f2180d2f388053050fc86034bc86034bce2014c143f38c144a9e4301c5e4301325f2f92b5bc9e075bcc6f39a9791e340910717cd6f39bc80cb4fc86c606979c5e44c70c07179afe4301a5e4301a5e7179131c057f39c144a9e7206038bcd1f307c800513c860206979c40aa790c2808d2a0eb46f3981530d0fce385e4107210fc8e1b0c153f38c0c2a5e7102a913ce40c0008502541c6ade73028953ce4034bce2f307af9000a279040a27905c2a06034bcc1f218386010fcd3030bc81e14b886030bc860e021f9a7c430185e697912180c2f3484d7011fce70107c80e147c870107c820c06979820a27905c2a790c1c353f20617903c29710e180c2f3483d30107c80e144800a6028f987e71f90c0610083e4106034bcc10513c82e153c860004144f207854030a9710c0610083e4070f347ce2f208154f2180e2f2180992f97c95ade4f03ade6379cd4bc8f1a048838d5bce6f2032d3f21b181a5e7179131fc86038bcd7f2180d2f2180d2f38bc898e02bf9cf53cc1f21808185e71790c08089441a3f9afe40e7f39a1791404695071ab79cc1a98287e71f0a5e41071044d45f357c8dca0a1f921c29f91c3698287e7181a50bce2a9c4301c5e4301c5e60f90c040c2f38bcf0a2081060264be5f224347f35cf56f2541d68de40e7f39a179a5e4789031fcd71a04883abe6379cd0fc91106a2f9abc7c86cfe4365054fc86c606179c4180e2f307c860a04a83ad1bce6030bce2f3c2882a913ce4f218380101448602881548948357f20470da7e4144a8069420c02981a5e63f9cfe7379cbe7279c7e7175e8180d2f20815489e4301a5e4102a913ce4f2180d2f20815489e4301a5e4102a913ce4f38fc871d0fc87214c800a7e61f9c7d7c800513c80e3e410289e4170a9e4301a5e4102a913ce4f21c85320029f987e71f90c043010c1c053f20815489e73f9cde72f9c9e71f5e8180861e24357031fce7a913c87c8000918de44662314055f220d450157ce5a9e4864f30c353f23830aa9e720d000aa79c9e61f5f2187890d5c0c7f39ea790f9000d02463792bc2b7911988c5f202af9106a280abe72d4f24327987e47890d5c0c7f39f886a7e4681040aa44f393af40e42186a7e71d20c04789035c347f39c091ade44662354045f220d550117ce5a7522790e429f9c9e4789035c347f39fa8687e408f1206b868fe73d4f21f20687e47061513ce4e2040011a56379ade468b0756379cde441aaa022f9cb13cd4f24320087e46800513ce4f3c29f91a18082a913ce4ebd0390a61a1f9c606942f38830185e430185e4307010fc80e14f886030bc80e14bc8004180c2f21b852010fc8ee20aa02a713ce4f21c30185e40800c444550117ce50552279c9c2907a6021f9c7e43010018888aa022f9ca0aa44f3903d3010fce3ebd030185e71510c069790c040062222280abe72d40f13ce40f0c053f38fa86034bce20147cc1f387bf91218787a61a1f920021f9c70a9791e1e98d0153c82c8429f987e4365f21b18185e7109ae18352f207109afe63f912023f9ce183111116af901943c3a7e40630d4bc81c5e60f7f200144f208144f390301c5e60f5f22430f0d0fc870d0fcd3f240043f38e179a5e478d0153c82c9e61f90e421f9a7e4365f21b18185e71060d4bc81c5e63f90c187870d0fcd3f240043f38e179a5e4787210fcd3f21b18185e717112263f9afe44808fe73860c44445f357c80ca1e1f9a7e40630d4bc81c5e60f90c3c343f21e9f90202a791a0a279c8021f9c708347f226bf90c0238185e73f90c1e9f90202a791a0a279c8021f9c7c4352f238054f22b2791a02a790593cc3f234054f204144f393887a7e430087e718185e7170efe43070c021f9c606179c5d7a06030bc86030bc8022022f90d57c880117ce589e40d4f21f20087e4681a9e400289e72710d4fc87010fce3e1dfc860e021f9c7d7a06030bce20107ce1e7dbc800550051f20830185e4106030bcd2f38a882a913c890c0430f0d0fc911154045f244045f268045f357ce5010fc82a7e71c4f254f038de6b79e208144f353ce685e448f1a648c5f2201c5f35bce6f30fc94e3e438287e6a790d97c86c606179a5e7151135c486038bcd1135fcc7f22430185e4486030bcd2f38a8890147cc7f2246800513cd4a3c44808fe6bf9cfe72000c069790c06979c40a254f2180e2f2180992f97c9e8de4f712a0e379ade7352f23c681220e2f9ade737901969f90d8c0d2f38bc898e180e2f35fc86034bc86034bce2f2263f913c4057f39c144f353ce40c07179a3e60f9000a2790c040d2f38bc8614046958de46838de6b79cc1a1f9054fce385e4107210fc8e1b0fc82a7e718185e6979c513c860254f038de6b79cd0bc810e421f91a1a9f9c606179a5e7171040a279a9e720600042812a0e379ade730289e6a79c806979c5e60f5f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f39fc800513c820513cd40c0697983e43070c021f9a606179a5c430185e4307010fcd3e2180c2f348041f347c800513c820513cd40c0697983e43070c021f9a606179a5c430185e4307010fcd3e2180c2f348041f347ce7f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f39fce6f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f39bce5f38bc800513c820513cd40c0697983e43070c021f9a606179a5c430185e4307010fcd3e2180c2f348041f347c800513c820513cd40c0697983e43070c021f9a606179a5c430185e4307010fcd3e2180c2f348041f347ce7f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f38bce3f208144f208144f350301c5e4301325f2f93d1bc95071bcd6f39a9791e34091071bcd6f39bc80cb4fc86c606979c5e44c7f2180e2f35c144f353cc1f2084a2298bc898fe6b8289e6a710c0717904180992f97c958de4f038de6b79cd0bcd2f20878d32462f9100e2f9abe737901961f9054fc86c606179a5e7106038bcc7f2244c7f35e279445317912263f9afc410289e6a06038bcc1f347c800513c820513cd40c0697983e43070c021f9a606179a5c430185e4307010fcd3e2180c2f348041f347c800513c820513cd40c0697983e43070c021f9a606179a5c430185e4307010fcd3e2180c2f348041f347ce5f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f397ce6f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f397c800513c820513cd40c0697983e43070c021f9a606179a5c430185e4307010fcd3e2180c2f348041f347c800513c820513cd40c0697983e43070c021f9a606179a5c430185e4307010fcd3e2180c2f348041f347ce5f39bce3f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f200144f208144f350301a5e60f90c1c30087e698185e69710c061790c1c043f34f886030bcd20107cd1f38fce2f39fce4f218380101448105100c2f208095071bcd6840a279a9e43011a0a279a8021f9a7c470aa9e4682a9e61f91a04144f353886010fcd3030bcd2f39fce6f397ce4f38fce2ebd0301a5e4102a913c86030bc820513cd4f393c86034bc8205522790c06179040a279a9e7279c7e400289e410289e6a79000a279040a279a9e400289e410289e6a79cbe400289e410289e6a79cde7279000a279040a279a9e400289e410289e6a79cde400289e410289e6a79000a279040a279a9e7379000a279040a279a9e73f9cbe400289e410289e6a79c9e71f4f21c743f204144f2180c2f208144f353ce4f38fc860218086000a279040a279a9e73f9cde72f9c9e71f4ea183011e24347f206bf9ce048d6f223311aa022f91a2c1d58de408d071bcd6f39bce5a7522790e429f9c9e47890d1fc81afe73f50d0fc810c3c4868fe40d7f39c343f2046958de6b7902341c6f35bce6f2046838de6b7902341c6f35bce6f394043f34e279a9e40820513cd4f393c8d0208144f353ce4ebd038687e480087e69f9c70bc810c3c4818fe4357f39ea44f21f200024637911988c50157c883517c80abe72d4f243279861a9f91c18554f3906800553ce4f30faf90c04789031fc86afe73c4f353c87c800681231bcd6f2233118be4055f220d45f202af9cb53c90c9e61f90d4fc8d0c04144f353ce4ebd039087e4353f38c0c2f34bce20c069790c0400622222f90157ce50513cd4f3903c3f2029f9c7d4301a5e717983e4300020a279a9e40010513cd4f3900c2f34bc8105100c2f2001010a541c6f35bce6840a279a9e72790c1c0801a0a279a9e720087e69f9c7d3a8602007890d5fce7a913c87c81a9f900048c6f2233792314055f220055f396a790f90053f30fc8e002aa79c9e46800553ce4f30faf900047890c023f9afe7386010fcd389e6a790e18043f34fce4f2340010513cd4f393af40e18043f34fce3030bcd2f38b886030bc86030bc860e021f9a7c430185e69790c061790c1c043f34f886030bcd2f2180c2f21838087e69f10c06179a5e72f90c061790c1c043f34f886030bcd2f2180c2f21838087e69f10c06179a5e72f9cde72790c061790c1c043f34f886030bcd2f2180c2f21838087e69f10c06179a5e73790c061790c1c043f34f886030bcd2f2180c2f21838087e69f10c06179a5e73790c061790c1c043f34f886030bcd2f2180c2f21838087e69f10c06179a5e7379cfe72f90c061790c1c043f34f886030bcd2f2180c2f21838087e69f10c06179a5e73790c061790c1c043f34f886030bcd2f2180c2f21838087e69f10c06179a5e73f90c061790c1c043f34f886030bcd2f2180c2f21838087e69f10c06179a5e73f9cde72f9c9e71f90c043010c00789011fcd789e43d4010fc8d000a279a9c438087e69f9cfe7379cbe7279c7d7a06030bc86003c309011fcd7f39e2790f929f91e184808fe6bf9cfd4043f2180801e184808fe6bf9cf13cd4f21f20087e69f91a0400289e6a79c9d7a060e021f9a7e71f10c06179a5e710083e68f9c3dbc890c3c3c30d4fc8f0c0aa79c8421f921c4053f38e942f22430f0f0fc82a9e72790d8e1791e1e18d0113c82c8421f9a7e4365f21b1f1034bce2131c30685e40e2131fcd7f224301a50bc860d0bc81a5e71098fe44f1015fce70c18888ab17c80ca1e9c3f20318685e40e2f347c860f0fc860e04a8d8de41d6f39bc8689e4154f3921f902022791a0aa79c9c4053f38c342f2040440d0bc811a540c6f20eb79cc1e1f90c029f9c7080c4f20aa79c9e468089e4082a9e720787e4300a7e71f1034bce2ebdbc8d0f0fc80a7e468787e4053f38c044f20aa794453179131fc89afe46898fe4057f39c144f20aa79c9dbc800553c820553ce4e2180e2f347c860e0068189e4154f390343ede4371014fce3034bce2ebd030787e4053f2183c3f2029f9c61a179034bc860f0c342f21c3111117c80abe72c20f0fc80a7e71f90c0468089e4154f3903c3f2029f9c7d3a86023c3098fe4057f39ea790d13c87c8029f91e184c7f202bf9cfd61f90c3c3098fe4057f39fc87c90fc80a7e46810113c82a9e7275e8183c3f2029f9c61a179034bce2ede4301a5e468189e4002a9e720687e4380a7e71f6f218380a7e71f4ea180d2f38b880a3e70f0efe4a97ac36a7910188c3f206a790d0a908ab14307a61a97989dfc860f0c342ebdbc860f0c342f21c3111117cd50313c86a9083c3f34fc860234044f3503c3f34f8862a36379035bc8689e43d487e46810113cd4e2183c3f34c342f34bb791a062790150343ede43710f4c352e1dfc80ebd0067079806505900630388061e7cbc79

def cert5 : Nat := 0x2a9e4102a9e7206038bcd1f218386014fce3034bce2ea180d2f218380a7e71f50c06979c4028f9c3e400f014fc8f014fce3a9e4301c5e4301325f2f92b5bce6a5e47992357c80cb4fc86c606979c4180e2f35fc86034bc86034bce2015fce7a9e7206038bcd1f218786014fce3034bce2ea180d2f218780a7e71f50c06979c4028f9c3e60f9000aa79040aa79c8180e2f347c860e18053f38c0d2f38ba86034bc860e029f9c7d4301a5e7100a3e70f9003c053f23c053f38ea790c071790c04f03ade7352f23c41aabe4065a7e4363034bce20c07179afe4301a5e4301a5e7100afe73d4f390301c5e68f90c3c300a7e7181a5e71750c069790c3c053f38fa86034bce20147ce1f307cc5f200154f208154f390301c5e68f90c1c300a7e7181a5e71750c069790c1c053f38fa86034bce20147ce1f204154f208154f3900813e7ab79cc0aa79c807179a3e43811a0aa79c80a9f9c7d4390a7e4382a7e7181a5e4387054fce3ea04789035fce7a9e43e41a0b279a7e46810553ce4ea1c153f38c0d2f3880d1f3861020553c820553ce40c18888abe43650553ce40f4fc86c78bcd1f2183860438154f392902a7e71f9c5d43070d4fc87054fce3a5e4307054fce3ea1830f121abf9cf53c87c81a9f91c08154f393a87054fce3a5e7106a3e70810553c820553ce40204a83ade7302a9e7201c5e68f90e044110757ce50553ce4054fce3ea1c853f21c153f38c0d2f21c382a7e71f5023c481afe73d4f21f201235bc88cc46af9100eaf9ca0b279a7e48880757ce5ea1c153f38c0d2f3880d1f386146000aa79040aa79c8180e2f347c862018053f38c0d2f38ba86034bc8620029f9c7d4301a5e7100a3e70f9000aa79040aa79c8180e2f347c860e18053f38c0d2f38ba86034bc860e029f9c7d4301a5e7100a3e70f98400154f208154f3903002222af90194154f390853f2031e2f347c86201800d0553ce4a4029f9c7e71750c40053f240053f38e9790c40053f38fa860044055f220055f396a792190053f234002a9e727520029f9c74bce20147ce1000aa79040aa79c8180e2f347c860e18053f38c0d2f38ba86034bc860e029f9c7d4301a5e7100a3e70f985e6343000aa79040aa79c8180e2f347c860e18053f38c0d2f38ba86034bc860e029f9c7d4301a5e7100a3e70800553c820553ce40c07179a3e43070c029f9c606979c5d4301a5e4307014fce3ea180d2f388051f387cc6f304002a9e4102a9e72060044d55f203282a9e7210a7e4063c5e68f90c403001a0aa79c948053f38fce2ea18800a7e4800a7e71d2f218800a7e71f50c00880abe4d00abe72d4f243200a7e46800553ce4ea40053f38e979c4028f9c3e4002a9e4102a9e7206038bcd1f218386014fce3034bce2ea180d2f218380a7e71f50c06979c4028f9c3e61798b10006034bc86034bce2014fc86034bc86034bce2014fce3a9e4301c5e4489afe4480afe73d4f390301c5e68f90c000850256b79cd53ce4034bce2ea180d2f2180800c44055f396a79c8029f9c7d4301a5e7100a3e70f9000aa79040aa79c8180e2f347c860e18053f38c0d2f38ba86034bc860e029f9c7d4301a5e7100a3e70800553c820553ce40c07179a3e43070c029f9c606979c5d4301a5e4307014fce3ea180d2f388051f387cc6f310006034bc86034bce2014fc86034bc86034bce2014fce3a9e4301c5e4489afe4480afe73d4f390301c5e68f90c000880c02af9cb53ce4034bce2ea180d2f2180800c20055f396a79c8029f9c7d4301a5e7100a3e70800553c820553ce40c07179a3e43070c029f9c606979c5d4301a5e4307014fce3ea180d2f388051f387cc4000aa79040aa79c8180e2f347c860e18053f38c0d2f38ba86034bc860e029f9c7d4301a5e7100a3e70f987e62f98fdfc992357c97cbe44860d4bc81c5e608fa3e4061f3147d7efe47f5439c6e3f2647d7235468d335ea8da90fc89cfe4d65001e8f901846d4f304010a3e40611b53cc5efe4695079630d87d4164058e2060c44445abe40650f103c3a7e40630d4bbf90dd40e20187cc7e7e3b79

def cert6 : Nat := 0xc07100c3e41020c061791e180c2f2180c2f34b38087e4786030bc86030bcd2f2180c2f2180c2f34bce5ce021f91e180c2f2180c2f34b38087e69f4e58b082c80b1c4f238081c3486d30590163f208119119489aca029f98be489aca0228087e6a89ce180d2f31fc86030bcd7f2187992317c80ab0fc86a7480992f57c958de6b01a50bc883554d00abe62f9ca27386034bcc7f2180c2f35fa7932232913594053f317c913594045010fcd5139c301a5e63f91e273808e021f9afe4301325eaf92b1bcd685e47992317c80ab0fc86a606179a427386034bcc7f2180c2f2180c2f3484e7011fcd7f21809e071bcd685e47883517c80ab0fc86a606179a427386034bcc7f2180c2f2180c2f3484e7011fcd7f397a72c584164058e279a8180e20187c860218791351a9f9131c3670d94144c81b1f9ad8836102047913517ce3131c0e7cc0a2028793c86abe435303880e1a5e4301c4030f9afe6a7983e400289e410289e4172c8180e2f307c860e18043f38c0c2f207962e8180c2f21838087e71f40c06179c4020f901cb089139c301c5e60f90c1c363f20617903cb17412180c2f3884e70107c80e584301c4030f98fe6bf910160f93c180e2f3041c6f20f966f218386c7e40c2f207962e82030185e7108ca020f901cb09a0194061f314c9a0107c86e8671653227388ca020f901cb09a0194061f314301c4030f98fe6bf92e5ce66f20a27905cb217ca70b83cde4144f20b964079631a0194061f314ca1ce5f2f93864d451b87c8289e4172c80f2c60c07100c3e63f9afe6b79abe4701030bc81e5881020c06179c4020f901cb082c910800c3e61f90e00682c910041f203961e834144010fc80e5e718f439c6e3f208789ce020f901cb08d87e46f4059016388180e20187cc7f35fc8e020617903cb10dc608106030bce20107c80e584164058e210018c061f30c7a1ce371f9043c4e70107c80e5846c3059016388180e20187cc7f35fcd3f2041640387c8f12063f90bcbce7f2361f91bd0164058e201027cf46f27b9660513201c4070c21e8738dc7e4701038610d87e46f4059016388180e20187cc7f35c38ec61b0f902386e30513201c4070c22003180c3e61f9a7e69792a70f821c069421b5c6d51b4fc8287e4301030bcd2f3cb1e22b9b21cca0811c0797c9f3d94343f21a081ae06942f2701e5f23868087e69f90d040d7034a174f21808185e6972c584164058e21c3c0c106034bcc1f21808185e6979e58b083cc0a2640796379ade6a710c040861e34a83ab1b18687e4c97cbe4ac6f2781c6f357882a60aa44f23c3d30d0fc8022022f934022f9ab13c90a8021f91a00144f353890010fcd3f38f966c826bc2f21808f1a04883abe6379cde406587e415489e72790d8c4d70d840c2f23c7890d840c2f34ab8fa64000d32462f9100e2f9ad9bc80cb904d7030bcd221508530187cc3f2180c2f21b8f90c06179a46430185e6919aa022f90c061790c1c043f34f886030bcd2f396bf9c7cb106038bcc7f2180c2f21838087e69f10c06179a5e4d06030bcd23554045f2180c2f21838087e69f10c06179a5e7965f218106027cf55f2541d58c1a1f94424347f35f8f9cd0bcd2055015389e430185e4307010fcd3e2180c2f34bc86030bc8620021f9a7c430185e6963f21838687e438287e69c2f21838287e69f10c187890d1fcd789e43d40d0fc8e040a279a9c438287e69c2f348310010fc90010fcd385e4310010fcd3e2180110117c880117cd5011fc89011fcd789e4854010fc8d000a279a9c480087e69c2f34bce3cc1880087e480087e69c2f21880087e69f10c008808be4d008be6a808fe44808fe6bc4f242a0087e46800513cd4e240043f34e179a5e72f2c9e43011e240c7f35c681220eaf98de7343f24441a8be6af10d94154054e279c81b186c2061790c061790c1c043f34f886030bcd2f2180c2f21878087e69f10c06179a587c87210fc87050fcd3030bc870e0a1f9a7c408f12063f9af13c87a8340918de44562317c880717cd5cc0aa7987e48883517cd5e21c143f34c0c2f34830185e4307010fcd3e2180c2f34830185e4307010fcd3e2180c2f34bce6f387206030bc861e021f9a7c430185e6906030bc860e021f9a7c430185e6979c9e7286030bc860e021f9a7c430185e69790c061790c1c043f34f886030bcd2f39bce3e58ba090c06179a426b808fe4006030bc86030bcd20c061790c06179a40b279a713c810c06179a5c400538180c2f34a37900180c2f34b891ac46a808be430185e43080117cd5e2180c2f34bce50592279a8021f90c061790c0400622022f9ab13cd4010fcd3e2180c2f34830185e4307010fcd3e2180c2f34bce4f2180c2f2180800c20045f356279a8021f9a7c430185e6906030bc860e021f9a7c430185e6979c9e73740a180c2f2180c2f34830185e430185e6903cde6ac6f20430185e69710a180c2f21838087e69f10c06179a40f346f358045f2180c2f21838087e69f10c06179a4180c2f21838087e69f10c06179a5e73740c061790c1c043f34f886030bcd2f397ce3f3cbce70c07100c3e60f9a3dbc99439cbe5f2448632f04bc52f0cf663d963090b9c2e1f31fc8f439c6e3f244d651b046c51b0c164058e2060388061f31fc871d8c361f244d65218c30f0d8f106c304403ca1b0f98b08702c80b1f986243670d87cc7f244d65218c7992397181c4070f98268e0fc9841e5f31481032232910797cc5139c164030bce20307082c7e6189039c0e1f31e954ade4897ca371f93864780c7147e1c8732c60c07100c3e638e0244065f31bc8185e710f8e03180c3e61f93287397cbe4c911f8fce11e47199c3e728f018c0618a400630187cc38c180e20187cc7f353c8f439c6e3223cce1f398c91ca3f0f9c63c0630187cc588180e20187cc71a640651f1c1c5f3980630187cc3f23cc91cb8c888ca1f18083e708f018c061f314800c6030f986180e20187cc7f353cd6f347c99439cbe5f27010b038a1790513ce407963060388061f31fc99439cbe5f264c86030bce20107ce10c0400289e7200830bc86e867119c3e728f210fc87e803180c3163060388061f31fcd2f2243670d87c99139cd653203280c304400ca030f98b08480ce030f98fe4c89ce6b2860388061f304d00ca030f98a180e20187cc7f34bc9934020f90dd0ce2ca2030185e7108ca020f9c2680650187cc50c07100c3e63f9a3e6b79a7e47a1ce371f91e2738d8236182c80b1c40c07100c3e63f91e8738dc63c786030bce20107ce10c046838de7300830bc86e83f10fc3e71c40c07100c3e638e0020d45f223a00cb93c8185e710f8e03180c3e61f9a3e4486ce1b0f91e27390c63c0630186087018c061f30e109019c061f31fc8f139c8630c07100c3e6090018c061f30c301c4030f98fe69791e40041f21ba0fc58c386030bce20f8c041f384800c6030f986180e20187cc7f347cd4f2243670d87c890044045f268045f3962792190043f23400289e727420021f9c7e7089ce180113517c80ca0a279c8421f921d0063c4030c184240670187cc7f224486030bce2c2273860388061f304301c4030f98fe6979000a279040a279c8180e2f307c860e1b1f9030bce2e8180c2f21838087e71f40c06179c4020f9c2180e20187cc7f347cd3f357c800513c820513ce40c0717983e43070c021f9c606179c5d030185e4307010fce3e8180c2f388041f387c801e021f91e021f9c713c86038bc860264be5f256379cd0bc8f32462f901961f90d8c0c2f388301c5e63f90c061790c06179c4023f9cf13ce40c0717983e430f0c021f9c606179c5d030185e430f010fce3e8180c2f388041f387cd1f200144f208144f390301c5e60f90c1c30087e718185e71740c061790c1c043f38fa06030bce20107ce1f20078087e478087e71c4f2180e2f21809e071bce685e47883517c80cb0fc86c606179c4180e2f31fc86030bc86030bce2011fce789e7206038bcc1f218786010fce3030bce2e8180c2f21878087e71f40c06179c4020f9c3e68f9abe400289e410289e7206038bcc1f218386010fce3030bce2e8180c2f21838087e71f40c06179c4020f9c3e408289e410289e7201027cf46f398144f3900e2f307c870234144f390143f38fa07210fc87050fce3030bc870e0a1f9c7d008f12063f9cf13c87c834164f30fc8d020a279c9d038287e718185e710183e70d2040a279040a279c8183111117c86ca0a279c81e1f90d8f17983e43070c0870289e7242050fce3f38ba060e1a1f90e0a1f9c70bc860e0a1f9c7d03061e24347f39e2790f90343f23810289e72740e0a1f9c70bce20d07ce1020a279040a279c804095071bce60513ce4038bcc1f21c088220e2f9ca0a279c80a1f9c7d039087e438287e718185e4387050fce3e804789031fce789e43e4024637911988c5f2201c5f394164f30fc91100e2f9cbd038287e718185e710183e70d2ac00144f208144f390301c5e60f90c4030087e718185e71740c061790c40043f38fa06030bce20107ce1f200144f208144f390301c5e60f90c1c30087e718185e71740c061790c1c043f38fa06030bce20107ce1f34800289e410289e72060044445f20328289e721087e4063c5e60f90c403001a0a279c908043f38fce2e81880087e480087e71c2f21880087e71f40c008808be44008be72c4f24320087e46800513ce4e840043f38e179c4020f9c200144f208144f390301c5e60f90c1c30087e718185e71740c061790c1c043f38fa06030bce20107ce1f34bcd6a600144f208144f390301c5e60f90c1c30087e718185e71740c061790c1c043f38fa06030bce20107ce1000a279040a279c8180e2f307c860e18043f38c0c2f38ba06030bc860e021f9c7d030185e710083e70f9ade68800513c820513ce40c0089a8be40650513ce4210fc80c78bcc1f2188060034144f39210087e71f9c5d0310010fc90010fce385e4310010fce3e8180110117c9a0117ce589e4864010fc8d000a279c9d080087e71c2f388041f387c800513c820513ce40c0717983e43070c021f9c606179c5d030185e4307010fce3e8180c2f388041f387cd2f356a71225f28dc7e4e173844363f206179c510bc5399b21ccb1870122032f98c06179c403180c3e61f9225f28dc64488d0513ce4c6341020c06179c4020f9c313c8de847211c7e72c62003180c3e61870c0717982421f90fd00630187cc5f353c9704180e2f307c87e83718dc3e4144f390be51a08106030bce20107ce189e46f4f208301c5e60f90fd06e31b87c8289e72060200144f3921790c06179c4020f90c180c2f38ba06030bc860e021f9c7d030185e710083e70f9cb18386038bcc1210fc87e803180c3e62f9a7e469c0717ce61b8c88d3f901c6f39869e06180c2f388041f3863792fd08e62397ce33403280c3e62c41a3808185e71038c0e2f9cc03180c3e61f90e020f92e573790513ce4f218386c7e40c2f38ba1111943e30107ce13403280c3e6290018c061f30fcd4f220d650c0717983e43070d8fc8185e717410180c2f3884650107ce13403280c3e62f9a7e6b7900180c2f2180c2f388043f2180c2f2180c2f388043f38e2790c0717912263f912023f9cf13ce40c0717983e430002140958de7344f3900c2f38ba06030bc8602003110117ce589e720087e71f40c06179c4020f9c3e400289e410289e7206038bcc1f218386010fce3030bce2e8180c2f21838087e71f40c06179c4020f9c200144f208144f390301c5e60f90c1c30087e718185e71740c061790c1c043f38fa06030bce20107ce1f35bcd4e23808185e710dc6180c2f2180c2f38bc89131fc89011fce7c8180e2f307c86101b2f9030bce2e8180c2f21ba790c06179c4020f9c21808d071bce685e430185e710083e4306030bce2e8180c2f2184008be72f40c06179c4020f9c3e71c41c0041a8be4474019720185e7100c6030f987e438083e4106038bcc10513ce4f218386c7e40c2f38ba070c06179c41f18083e7090018c061f30fcd4f20030185e430185e710087e430185e430185e710087e71c4f2180e2f2244c7f224047f39e279c8180e2f307c8600044060117ce589e720185e71740c061790c0400610022f9cb13ce4010fce3e8180c2f388041f38400289e410289e7206038bcc1f218386010fce3030bce2e8180c2f21838087e71f40c06179c4020f9c3e6a71000a279040a279c8180e2f307c860e18043f38c0c2f38ba06030bc860e021f9c7d030185e710083e70f9a7e6af9afdbc8f0c1a179034bce7218c4860d0bc81a5e7089cf04c860d0bc81a5e47e4f39cd651e27390c704417ca170f9225f28dc71bc99223f1f9ce0f2d6226b290c7062c3f218780c70c342f21ba01c4030f9a3e4699019628d89e4164f243a00c6030f9a7e4b9735160978de41e6f26ba00ca03180c3e6af6f2648c5f25f2f91218342f207179a23e0f90187cd51f1fb791fd10e71b8fc991f1c8c51a34cc78a36253f2273f9359400783e40611b13cd100420f901846c4f357b791a541e5ac369f40590163a9c43062222ac5f203287a81e9c3f20318685dbc86e807100c3e6bf2e1e3bf9

def cert7 : Nat := 0xf439c6e3f234a83cb586d30590163a8180e20187cd7f23d0e71b8fc8f1b8c2e132180d2f39ce65ac6406501869860388061f344b9ccc030f9ab50301c4030f9afe60f91e8738dc7e4789ce3688da60b202c750301c4030f9afe469ccc371f932180d2f39cd650c07100c3e68d40c07100c3e6b9a0194061f357cc1f317c8f439c6e3f234a83cb586d30590163a8180e20187cd7f2650e72f97c91218cbd12f54bd33d98f65ac240e70387cd78444c651d8fc9135947531d44164058ea1a30183520d47ce4f3841e5f3548820247379038bcd1f38ce65f2080950796b79034bce10590163a868e07054c0d1f393ce10797cd5851869ccc371f91a701e5ac3698da20b202c750d00ca030f9aa180e20187cd7f2650e72f97c99139cbd12f54f663d96b060388061f35fcc2225f28dc7e489aca3698dae36882c80b1d43403280c3e6a912f946e3f244d651b4c6d10590163a8680650187cd5f30bcc6863c301a5e7390c6180e20187cd12003180c3e69912f946e3f244d651b4c6d10590163a8680650187cd5f31bcc1225f28dc7e489aca3698da20b202c750d00ca030f9abe4897ca371f9226b28da636882c80b1d43403280c3e6af985e62c412180d2f3844e70c07100c3e68860388061f35fc8f439c6e3f23c4e71b446d30590163a8180e20187cd71e8738dc7e46950796b0da60b202c750301c4030f9afe63798834e661b8fc99139cd650c07100c3e68d43403280c3e6a860388061f35c7a1ce371f91a541e5ac36982c80b1d40c07100c3e6bf9883d0e71b8fc8d2a0f2d61b4c164058ea060388061f35fcc3f317cc7f1dfb79

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert1_ok : (checkCert 8 (initState 1) cert1).isSome = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert2_ok : (checkCert 69 (initState 2) cert2).isSome = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert3_ok : (checkCert 29 (initState 3) cert3).isSome = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert4_ok : (checkCert 5214 (initState 4) cert4).isSome = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert5_ok : (checkCert 1687 (initState 5) cert5).isSome = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert6_ok : (checkCert 5381 (initState 6) cert6).isSome = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert7_ok : (checkCert 678 (initState 7) cert7).isSome = true := by decide +kernel

theorem mis_indep : ∀ i : Fin M, ∀ a b : Fin 8,
    (misArr.getD i.val 0).testBit a.val = true → (misArr.getD i.val 0).testBit b.val = true →
    adjB a b = false := by decide +kernel

theorem mis_max : ∀ i : Fin M, ∀ u : Fin 8,
    (misArr.getD i.val 0).testBit u.val = false →
    ∃ a : Fin 8, (misArr.getD i.val 0).testBit a.val = true ∧ adjB u a = true := by decide +kernel

theorem verts_covered : ∀ v : Fin 8, ∃ i : Fin M, (misArr.getD i.val 0).testBit v.val = true := by
  decide +kernel

theorem pair_spec : ∀ p : Fin P,
    pairMisIdx.getD p.val 0 < M ∧
    pairU.getD p.val 0 < 8 ∧
    (misArr.getD (pairMisIdx.getD p.val 0) 0).testBit (pairU.getD p.val 0) = false ∧
    ∀ v : Fin 8, (pairArr.getD p.val 0).testBit v.val =
      (decide (v.val = pairU.getD p.val 0) || (misArr.getD (pairMisIdx.getD p.val 0) 0).testBit v.val) := by
  decide +kernel

theorem main_refute (adj : Fin 8 → Fin 8 → Prop) (hadj : ∀ a b, adj a b ↔ adjB a b = true)
    (C : AndCountCircuit 8) (_hwf : C.WellFormed) (hsz : C.size ≤ 3)
    (hC : ∀ I : Finset (Fin 8),
      ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) →
      C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) : False := by
  have hmis_C : ∀ i : Fin M, C.eval (maskToSet (misArr.getD i.val 0)) = false ∧
      ∀ u : Fin 8, u ∉ maskToSet (misArr.getD i.val 0) →
        C.eval (insert u (maskToSet (misArr.getD i.val 0))) = true := by
    intro i
    apply hC
    constructor
    · intro a ha b hb hab
      rw [mem_maskToSet] at ha hb
      rw [hadj] at hab
      have := mis_indep i a b ha hb
      rw [this] at hab; exact Bool.noConfusion hab
    · intro u hu
      rw [mem_maskToSet] at hu
      cases htu : (misArr.getD i.val 0).testBit u.val
      · obtain ⟨a, ha, had⟩ := mis_max i u htu
        exact ⟨a, (mem_maskToSet _ a).2 ha, (hadj u a).2 had⟩
      · exact (hu htu).elim
  have hno : C.outVars = ∅ := by
    ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    obtain ⟨i, hi⟩ := verts_covered v
    have h0 := (hmis_C i).1
    have ht : C.eval (maskToSet (misArr.getD i.val 0)) = true := by
      unfold AndCountCircuit.eval
      rw [decide_eq_true_eq]
      exact Or.inl ⟨v, hv, (mem_maskToSet _ v).2 hi⟩
    rw [h0] at ht; exact Bool.noConfusion ht
  set c := toCirc3 C
  have hcmis : ∀ i < M, c.evalOut (misArr.getD i 0) = false := by
    intro i hi
    rw [toCirc3_evalOut C hsz hno]
    exact (hmis_C ⟨i, hi⟩).1
  have hcpair : ∀ p < P, c.evalOut (pairArr.getD p 0) = true := by
    intro p hp
    rw [toCirc3_evalOut C hsz hno]
    obtain ⟨hmi, hu8, hnot, hbits⟩ := pair_spec ⟨p, hp⟩
    have hset : maskToSet (pairArr.getD p 0) =
        insert ⟨pairU.getD p 0, hu8⟩ (maskToSet (misArr.getD (pairMisIdx.getD p 0) 0)) := by
      ext v
      simp only [mem_maskToSet, Finset.mem_insert, hbits v, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (heq | hm)
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr hm
      · rintro (rfl | hm)
        · exact Or.inl rfl
        · exact Or.inr hm
    rw [hset]
    exact (hmis_C ⟨pairMisIdx.getD p 0, hmi⟩).2 ⟨pairU.getD p 0, hu8⟩
      (by
        rw [mem_maskToSet]
        intro hmem
        change (misArr.getD (pairMisIdx.getD p 0) 0).testBit (pairU.getD p 0) = false at hnot
        rw [hnot] at hmem; exact Bool.noConfusion hmem)
  have hout_lt : c.out < 8 := by
    have : c.out < 2 ^ C.size := gateSetToMask_lt C.outGates
    have : 2 ^ C.size ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hsz
    omega
  have hsat_om : Sat c (initState c.out) := by
    refine ⟨fun _ _ => rfl, hcmis, hcpair,
      fun _ _ hb => by simp [initState] at hb,
      fun _ _ hb => by simp [initState] at hb,
      fun _ _ hb => by simp [initState] at hb,
      fun _ _ hb => by simp [initState] at hb,
      fun _ _ hb => by simp [initState] at hb,
      fun _ _ hb => by simp [initState] at hb,
      fun v _ => by dsimp only [initState]; fin_cases v <;> decide,
      fun v _ => by dsimp only [initState]; fin_cases v <;> decide,
      fun v _ => by dsimp only [initState]; fin_cases v <;> decide,
      fun v _ => by dsimp only [initState]; fin_cases v <;> decide,
      fun v _ => by dsimp only [initState]; fin_cases v <;> decide,
      fun v _ => by dsimp only [initState]; fin_cases v <;> decide,
      fun _ _ hb => by simp [initState] at hb,
      fun _ _ hb => by simp [initState] at hb,
      fun _ _ hb => by simp [initState] at hb,
      fun _ => by dsimp only [initState]; decide, fun _ => by dsimp only [initState]; decide,
      fun _ => by dsimp only [initState]; decide, fun _ => by dsimp only [initState]; decide,
      fun _ => by dsimp only [initState]; decide, fun _ => by dsimp only [initState]; decide,
      fun hb => by simp [initState] at hb,
      fun hb => by simp [initState] at hb,
      fun hb => by simp [initState] at hb,
      fun hb => by simp [initState] at hb,
      fun hb => by simp [initState] at hb,
      fun hb => by simp [initState] at hb,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (dsimp only [c, toCirc3]; split_ifs; exact setToMask_lt _; omega)
  have hcases : c.out = 0 ∨ c.out = 1 ∨ c.out = 2 ∨ c.out = 3 ∨
      c.out = 4 ∨ c.out = 5 ∨ c.out = 6 ∨ c.out = 7 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hp0 := hcpair 0 (by decide)
    unfold Circ3.evalOut at hp0
    rw [h0] at hp0; simp at hp0
  · rw [h1] at hsat_om
    obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.1 cert1_ok
    exact checkCert_sound _ _ _ rem hrem c hsat_om
  · rw [h2] at hsat_om
    obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.1 cert2_ok
    exact checkCert_sound _ _ _ rem hrem c hsat_om
  · rw [h3] at hsat_om
    obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.1 cert3_ok
    exact checkCert_sound _ _ _ rem hrem c hsat_om
  · rw [h4] at hsat_om
    obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.1 cert4_ok
    exact checkCert_sound _ _ _ rem hrem c hsat_om
  · rw [h5] at hsat_om
    obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.1 cert5_ok
    exact checkCert_sound _ _ _ rem hrem c hsat_om
  · rw [h6] at hsat_om
    obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.1 cert6_ok
    exact checkCert_sound _ _ _ rem hrem c hsat_om
  · rw [h7] at hsat_om
    obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.1 cert7_ok
    exact checkCert_sound _ _ _ rem hrem c hsat_om

end PEqualNP.Outside.L_meta_138601_aux

theorem PEqualNP.Outside.L_meta_138601 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  rintro ⟨C, hwf, hsz, hC⟩
  exact PEqualNP.Outside.L_meta_138601_aux.main_refute _ (fun a b => by fin_cases a <;> fin_cases b <;> decide) C hwf hsz hC
