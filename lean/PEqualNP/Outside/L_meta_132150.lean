import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132150
open PEqualNP.CircuitLowerBounds

def tick (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl tick w

def mark (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g :: gs, w =>
    let a := tick w g
    match g.op with
    | .not => g.op.eval (g.inputs.map fun i => w.getD i false) :: code gs a
    | _ => code gs a

theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code, h, mark, List.filter_cons, ih]

def ordered (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a = true → b = true) : ordered (x ++ [a]) (y ++ [b]) := by
  refine ⟨by simp [w.1], ?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before, List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by rw [← w.1]; omega), ← w.1]
    cases i - x.length with
    | zero => simpa using ab
    | succ _ => simp

def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2 ^ bs.length) + driverNumber bs

theorem driver_bound (bs : List Bool) : driverNumber bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [driverNumber]
  | cons b bs ih =>
    cases b <;> simp [driverNumber, Nat.pow_succ] <;> omega

theorem driver_injective {a b : List Bool} (len : a.length = b.length)
    (eq : driverNumber a = driverNumber b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at len
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using len
      have bx := driver_bound xs
      have by_ := driver_bound ys
      rw [hl] at bx
      cases x <;> cases y <;> simp [driverNumber, hl] at eq
      · exact congrArg (List.cons false) (ih hl eq)
      · omega
      · omega
      · exact congrArg (List.cons true) (ih hl eq)

theorem output_order {gs : List Gate}
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x = code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a ∈ gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    rcases ops g (List.mem_cons_self ..) with h | h | h
    · apply ih rest (extend_order w ?_) (by simpa only [code, tick, h] using same)
      simp only [h, GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index, and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code, tick, h] using same)
      simp only [h, GateOp.eval, List.any_eq_true, List.mem_map]
      rintro ⟨z, ⟨i, hi, rfl⟩, yes⟩
      exact ⟨_, ⟨i, hi, rfl⟩, w.2 i yes⟩
    · simp only [code, h, List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

theorem driver_mono (gs : List Gate)
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have tailops (x) (hx : x ∈ gs) := ops x (List.mem_cons_of_mem _ hx)
    rcases ops g (List.mem_cons_self ..) with eq | eq | eq
    · simp only [code, eq]
      apply ih tailops (extend_order ab ?_)
      simp only [eq, GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index, and_imp]
      intro all z i hi ei
      subst z
      exact ab.2 i (all _ _ hi rfl)
    · simp only [code, eq]
      apply ih tailops (extend_order ab ?_)
      simp only [eq, GateOp.eval, List.any_eq_true, List.mem_map]
      rintro ⟨z, ⟨i, hi, rfl⟩, yes⟩
      exact ⟨_, ⟨i, hi, rfl⟩, ab.2 i yes⟩
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b = true → out a = true := by
        cases inp : g.inputs with
        | nil => simp [out, eq, inp, GateOp.eval]
        | cons i more =>
          simp only [out, eq, inp, GateOp.eval, List.map_cons, List.headD_cons, Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length = (code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g :: gs) a) ≤ driverNumber (code (g :: gs) b)
      simp only [code, eq]
      rw [← eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a = out b
      · have next : ordered (tick a g) (tick b g) :=
          extend_order ab (by change out a = true → out b = true; rw [same]; exact id)
        simpa only [driverNumber, same, len, Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2 ^ (code gs (tick b g)).length)
      · have zero : out b = false := by cases hb : out b <;> simp_all
        have one : out a = true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber, one, zero, Bool.false_eq_true, if_false, if_true, Nat.zero_add]
        omega

theorem input_order {n : Nat} {x y : Fin n → Bool}
    (xy : ∀ i, x i = true → y i = true) :
    ordered (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases h : i < n
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, h] using xy ⟨i, h⟩
  · have hge : n ≤ i := Nat.le_of_not_gt h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none, hge]

theorem rank_step {n : Nat} (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C)
    {x y : Fin n → Bool} (xy : ∀ i, x i = true → y i = true)
    (hx : C.eval (List.ofFn x) = true) (hy : C.eval (List.ofFn y) = false) :
    driverNumber (code C.gates (List.ofFn x)) < driverNumber (code C.gates (List.ofFn y)) := by
  have ops (g : Gate) (mem : g ∈ C.gates) := (fan g mem).1
  have hle := driver_mono C.gates ops (input_order xy)
  by_cases heq : driverNumber (code C.gates (List.ofFn x)) = driverNumber (code C.gates (List.ofFn y))
  · have hcode := driver_injective (by simp [code_len]) heq
    have hout := output_order ops (input_order xy) hcode
    have ht : C.eval (List.ofFn y) = true := hout.2 C.output hx
    rw [hy] at ht
    cases ht
  · omega

def vec (m : Nat) : Fin 6 → Bool :=
  fun i => m.testBit i.val

theorem main_proof :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (12948468104055160814 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C hfan heval
  have ops (g : PEqualNP.CircuitLowerBounds.Gate) (mem : g ∈ C.gates) := (hfan g mem).1
  have hord0 : ∀ j : Fin 6, vec 18 j = true → vec 22 j = true := by decide
  have hord1 : ∀ j : Fin 6, vec 22 j = true → vec 30 j = true := by decide
  have hord2 : ∀ j : Fin 6, vec 30 j = true → vec 62 j = true := by decide
  have hf0 : C.eval (List.ofFn (vec 18)) = true := by rw [heval]; decide
  have hf1 : C.eval (List.ofFn (vec 22)) = false := by rw [heval]; decide
  have hf2 : C.eval (List.ofFn (vec 30)) = true := by rw [heval]; decide
  have hf3 : C.eval (List.ofFn (vec 62)) = false := by rw [heval]; decide
  have hs0 := rank_step C hfan hord0 hf0 hf1
  have hs1 := driver_mono C.gates ops (input_order hord1)
  have hs2 := rank_step C hfan hord2 hf2 hf3
  have hb := driver_bound (code C.gates (List.ofFn (vec 62)))
  have hlen : (code C.gates (List.ofFn (vec 62))).length = PEqualNP.NotBracket.notCount C := by
    rw [code_len]
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases h : g.op <;> simp [mark, h]
  rw [hlen] at hb
  by_contra hlt
  have hle : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hpow : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    have h1 : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    omega
  omega

end PEqualNP.Outside.L_meta_132150

theorem PEqualNP.Outside.L_meta_132150 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (12948468104055160814 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C :=
  PEqualNP.Outside.L_meta_132150.main_proof
