import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93716

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [2, 5]⟩,
  ⟨.or, [10, 7]⟩,
  ⟨.and, [2, 5]⟩,
  ⟨.or, [0, 12]⟩,
  ⟨.and, [2, 7]⟩,
  ⟨.or, [1, 14]⟩,
  ⟨.and, [5, 7]⟩,
  ⟨.or, [4, 16]⟩,
  ⟨.or, [15, 17]⟩,
  ⟨.and, [13, 18]⟩,
  ⟨.and, [15, 17]⟩,
  ⟨.or, [19, 20]⟩,
  ⟨.and, [11, 21]⟩,
  ⟨.or, [3, 6]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [23, 24]⟩,
  ⟨.and, [3, 6]⟩,
  ⟨.or, [0, 26]⟩,
  ⟨.and, [3, 8]⟩,
  ⟨.or, [1, 28]⟩,
  ⟨.and, [3, 9]⟩,
  ⟨.or, [2, 30]⟩,
  ⟨.and, [6, 8]⟩,
  ⟨.or, [4, 32]⟩,
  ⟨.and, [6, 9]⟩,
  ⟨.or, [5, 34]⟩,
  ⟨.and, [8, 9]⟩,
  ⟨.or, [7, 36]⟩,
  ⟨.or, [31, 35]⟩,
  ⟨.or, [38, 37]⟩,
  ⟨.and, [31, 35]⟩,
  ⟨.or, [27, 40]⟩,
  ⟨.and, [31, 37]⟩,
  ⟨.or, [29, 42]⟩,
  ⟨.and, [35, 37]⟩,
  ⟨.or, [33, 44]⟩,
  ⟨.or, [43, 45]⟩,
  ⟨.and, [41, 46]⟩,
  ⟨.and, [43, 45]⟩,
  ⟨.or, [47, 48]⟩,
  ⟨.and, [39, 49]⟩,
  ⟨.and, [25, 50]⟩
], 51⟩

def outI : ℕ := 51

def outJ : ℕ := 22

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem stp_and_eq (w : List Bool) (a b : ℕ) (va vb r : Bool)
    (ha : w.getD a false = va) (hb : w.getD b false = vb) (hr : (va && vb) = r) :
    stp w ⟨.and, [a, b]⟩ = w ++ [r] := by
  simp only [List.getD_eq_getElem?_getD] at ha hb
  simp [stp, GateOp.eval, ha, hb, hr]

theorem stp_or_eq (w : List Bool) (a b : ℕ) (va vb r : Bool)
    (ha : w.getD a false = va) (hb : w.getD b false = vb) (hr : (va || vb) = r) :
    stp w ⟨.or, [a, b]⟩ = w ++ [r] := by
  simp only [List.getD_eq_getElem?_getD] at ha hb
  simp [stp, GateOp.eval, ha, hb, hr]

def fastPair (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : Bool) : Bool × Bool :=
  let w10 := w2 || w5
  let w11 := w10 || w7
  let w12 := w2 && w5
  let w13 := w0 || w12
  let w14 := w2 && w7
  let w15 := w1 || w14
  let w16 := w5 && w7
  let w17 := w4 || w16
  let w18 := w15 || w17
  let w19 := w13 && w18
  let w20 := w15 && w17
  let w21 := w19 || w20
  let w22 := w11 && w21
  let w23 := w3 || w6
  let w24 := w8 || w9
  let w25 := w23 || w24
  let w26 := w3 && w6
  let w27 := w0 || w26
  let w28 := w3 && w8
  let w29 := w1 || w28
  let w30 := w3 && w9
  let w31 := w2 || w30
  let w32 := w6 && w8
  let w33 := w4 || w32
  let w34 := w6 && w9
  let w35 := w5 || w34
  let w36 := w8 && w9
  let w37 := w7 || w36
  let w38 := w31 || w35
  let w39 := w38 || w37
  let w40 := w31 && w35
  let w41 := w27 || w40
  let w42 := w31 && w37
  let w43 := w29 || w42
  let w44 := w35 && w37
  let w45 := w33 || w44
  let w46 := w43 || w45
  let w47 := w41 && w46
  let w48 := w43 && w45
  let w49 := w47 || w48
  let w50 := w39 && w49
  let w51 := w25 && w50
  (w51, w22)

theorem wires_eq_aux (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 : Bool)
    (hw10 : (w2 || w5) = w10) (hw11 : (w10 || w7) = w11) (hw12 : (w2 && w5) = w12) (hw13 : (w0 || w12) = w13) (hw14 : (w2 && w7) = w14) (hw15 : (w1 || w14) = w15) (hw16 : (w5 && w7) = w16) (hw17 : (w4 || w16) = w17) (hw18 : (w15 || w17) = w18) (hw19 : (w13 && w18) = w19) (hw20 : (w15 && w17) = w20) (hw21 : (w19 || w20) = w21) (hw22 : (w11 && w21) = w22) (hw23 : (w3 || w6) = w23) (hw24 : (w8 || w9) = w24) (hw25 : (w23 || w24) = w25) (hw26 : (w3 && w6) = w26) (hw27 : (w0 || w26) = w27) (hw28 : (w3 && w8) = w28) (hw29 : (w1 || w28) = w29) (hw30 : (w3 && w9) = w30) (hw31 : (w2 || w30) = w31) (hw32 : (w6 && w8) = w32) (hw33 : (w4 || w32) = w33) (hw34 : (w6 && w9) = w34) (hw35 : (w5 || w34) = w35) (hw36 : (w8 && w9) = w36) (hw37 : (w7 || w36) = w37) (hw38 : (w31 || w35) = w38) (hw39 : (w38 || w37) = w39) (hw40 : (w31 && w35) = w40) (hw41 : (w27 || w40) = w41) (hw42 : (w31 && w37) = w42) (hw43 : (w29 || w42) = w43) (hw44 : (w35 && w37) = w44) (hw45 : (w33 || w44) = w45) (hw46 : (w43 || w45) = w46) (hw47 : (w41 && w46) = w47) (hw48 : (w43 && w45) = w48) (hw49 : (w47 || w48) = w49) (hw50 : (w39 && w49) = w50) (hw51 : (w25 && w50) = w51) :
    witness.wires [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51] := by
  change witness.gates.foldl stp [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51]
  unfold witness
  rw [List.foldl_cons, stp_or_eq _ 2 5 w2 w5 w10 rfl rfl hw10]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 10 7 w10 w7 w11 rfl rfl hw11]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 2 5 w2 w5 w12 rfl rfl hw12]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 0 12 w0 w12 w13 rfl rfl hw13]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 2 7 w2 w7 w14 rfl rfl hw14]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 1 14 w1 w14 w15 rfl rfl hw15]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 5 7 w5 w7 w16 rfl rfl hw16]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 4 16 w4 w16 w17 rfl rfl hw17]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 15 17 w15 w17 w18 rfl rfl hw18]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 13 18 w13 w18 w19 rfl rfl hw19]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 15 17 w15 w17 w20 rfl rfl hw20]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 19 20 w19 w20 w21 rfl rfl hw21]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 11 21 w11 w21 w22 rfl rfl hw22]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 3 6 w3 w6 w23 rfl rfl hw23]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 8 9 w8 w9 w24 rfl rfl hw24]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 23 24 w23 w24 w25 rfl rfl hw25]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 3 6 w3 w6 w26 rfl rfl hw26]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 0 26 w0 w26 w27 rfl rfl hw27]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 3 8 w3 w8 w28 rfl rfl hw28]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 1 28 w1 w28 w29 rfl rfl hw29]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 3 9 w3 w9 w30 rfl rfl hw30]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 2 30 w2 w30 w31 rfl rfl hw31]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 6 8 w6 w8 w32 rfl rfl hw32]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 4 32 w4 w32 w33 rfl rfl hw33]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 6 9 w6 w9 w34 rfl rfl hw34]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 5 34 w5 w34 w35 rfl rfl hw35]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 8 9 w8 w9 w36 rfl rfl hw36]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 7 36 w7 w36 w37 rfl rfl hw37]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 31 35 w31 w35 w38 rfl rfl hw38]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 38 37 w38 w37 w39 rfl rfl hw39]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 31 35 w31 w35 w40 rfl rfl hw40]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 27 40 w27 w40 w41 rfl rfl hw41]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 31 37 w31 w37 w42 rfl rfl hw42]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 29 42 w29 w42 w43 rfl rfl hw43]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 35 37 w35 w37 w44 rfl rfl hw44]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 33 44 w33 w44 w45 rfl rfl hw45]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 43 45 w43 w45 w46 rfl rfl hw46]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 41 46 w41 w46 w47 rfl rfl hw47]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 43 45 w43 w45 w48 rfl rfl hw48]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_or_eq _ 47 48 w47 w48 w49 rfl rfl hw49]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 39 49 w39 w49 w50 rfl rfl hw50]
  dsimp only [List.cons_append, List.nil_append]
  rw [List.foldl_cons, stp_and_eq _ 25 50 w25 w50 w51 rfl rfl hw51]
  dsimp only [List.cons_append, List.nil_append]
  rfl

theorem wires_eq_pair (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : Bool) :
    ((witness.wires [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9]).getD outI false,
     (witness.wires [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9]).getD outJ false) =
      fastPair w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 := by
  unfold fastPair
  dsimp only
  set w10 := w2 || w5
  set w11 := w10 || w7
  set w12 := w2 && w5
  set w13 := w0 || w12
  set w14 := w2 && w7
  set w15 := w1 || w14
  set w16 := w5 && w7
  set w17 := w4 || w16
  set w18 := w15 || w17
  set w19 := w13 && w18
  set w20 := w15 && w17
  set w21 := w19 || w20
  set w22 := w11 && w21
  set w23 := w3 || w6
  set w24 := w8 || w9
  set w25 := w23 || w24
  set w26 := w3 && w6
  set w27 := w0 || w26
  set w28 := w3 && w8
  set w29 := w1 || w28
  set w30 := w3 && w9
  set w31 := w2 || w30
  set w32 := w6 && w8
  set w33 := w4 || w32
  set w34 := w6 && w9
  set w35 := w5 || w34
  set w36 := w8 && w9
  set w37 := w7 || w36
  set w38 := w31 || w35
  set w39 := w38 || w37
  set w40 := w31 && w35
  set w41 := w27 || w40
  set w42 := w31 && w37
  set w43 := w29 || w42
  set w44 := w35 && w37
  set w45 := w33 || w44
  set w46 := w43 || w45
  set w47 := w41 && w46
  set w48 := w43 && w45
  set w49 := w47 || w48
  set w50 := w39 && w49
  set w51 := w25 && w50
  have h := wires_eq_aux w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [h]
  rfl

def rhsI (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool) : Bool :=
  ((x0 || x1 || x2 || x3) && (x1 || x2 || x3 || x4 || x5 || x6) && (x0 || x2 || x3 || x4 || x7 || x8) && (x2 || x3 || x5 || x6 || x7 || x8) && (x0 || x1 || x3 || x5 || x7 || x9) && (x1 || x3 || x4 || x6 || x7 || x9) && (x0 || x3 || x4 || x8 || x5 || x9) && (x3 || x6 || x8 || x9) && (x0 || x1 || x2 || x6 || x8 || x9) && (x1 || x2 || x4 || x5 || x8 || x9) && (x0 || x2 || x4 || x7 || x6 || x9) && (x2 || x5 || x7 || x9) && (x0 || x1 || x5 || x7 || x6 || x8) && (x1 || x4 || x7 || x8) && (x0 || x4 || x5 || x6))

def rhsJ (x0 x1 x2 x4 x5 x7 : Bool) : Bool :=
  ((x0 || x1 || x2) && (x1 || x2 || x4 || x5) && (x0 || x2 || x4 || x7) && (x2 || x5 || x7) && (x0 || x1 || x5 || x7) && (x1 || x4 || x7) && (x0 || x4 || x5))

theorem fastPair_eq_rhsI (b0 b1 b2 : Bool) :
    ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
      (fastPair b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).1 = rhsI b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide +kernel

theorem fastPair_eq_rhsJ (b0 b1 b2 : Bool) :
    ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
      (fastPair b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).2 = rhsJ b0 b1 b2 b4 b5 b7 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide +kernel

theorem witness_fanIn : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem witness_bounds (k : ℕ) (g : Gate) (hk : witness.gates[k]? = some g) :
    ∀ a ∈ g.inputs, a < 10 + k := by
  have hk_lt : k < 42 := by
    by_contra h
    have hn : witness.gates.length ≤ k := by simpa [witness] using h
    rw [List.getElem?_eq_none hn] at hk
    cases hk
  interval_cases k <;> simp [witness] at hk <;> subst hk <;> decide +kernel

end PEqualNP.Outside.L_meta_93716

open PEqualNP.Outside.L_meta_93716 in
theorem PEqualNP.Outside.L_meta_93716 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 43 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 10 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 || x 1 || x 2 || x 3) && (x 1 || x 2 || x 3 || x 4 || x 5 || x 6) && (x 0 || x 2 || x 3 || x 4 || x 7 || x 8) && (x 2 || x 3 || x 5 || x 6 || x 7 || x 8) && (x 0 || x 1 || x 3 || x 5 || x 7 || x 9) && (x 1 || x 3 || x 4 || x 6 || x 7 || x 9) && (x 0 || x 3 || x 4 || x 8 || x 5 || x 9) && (x 3 || x 6 || x 8 || x 9) && (x 0 || x 1 || x 2 || x 6 || x 8 || x 9) && (x 1 || x 2 || x 4 || x 5 || x 8 || x 9) && (x 0 || x 2 || x 4 || x 7 || x 6 || x 9) && (x 2 || x 5 || x 7 || x 9) && (x 0 || x 1 || x 5 || x 7 || x 6 || x 8) && (x 1 || x 4 || x 7 || x 8) && (x 0 || x 4 || x 5 || x 6))) ∧ (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 || x 1 || x 2) && (x 1 || x 2 || x 4 || x 5) && (x 0 || x 2 || x 4 || x 7) && (x 2 || x 5 || x 7) && (x 0 || x 1 || x 5 || x 7) && (x 1 || x 4 || x 7) && (x 0 || x 4 || x 5))) := by
  refine ⟨witness, witness_fanIn, by decide +kernel, witness_bounds, outI, outJ, ?_, ?_⟩
  · intro x
    have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9] := by
      simp [List.ofFn_succ]
    rw [hof]
    have hp := congrArg Prod.fst (wires_eq_pair (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9))
    dsimp only at hp
    rw [hp, fastPair_eq_rhsI]
    rfl
  · intro x
    have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9] := by
      simp [List.ofFn_succ]
    rw [hof]
    have hp := congrArg Prod.snd (wires_eq_pair (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9))
    dsimp only at hp
    rw [hp, fastPair_eq_rhsJ]
    rfl
