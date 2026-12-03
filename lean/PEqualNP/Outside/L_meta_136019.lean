import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136019_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def run (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g :: gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => cases h : g.op <;> simp [code, h, mark, List.filter_cons, ih]

private def ordered (x y : List Bool) :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a = true → b = true) : ordered (x ++ [a]) (y ++ [b]) := by
  refine ⟨by simp [w.1], ?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before, List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by rw [← w.1]; omega), ← w.1]
    cases i - x.length <;> simpa using ab <;> simp

private theorem output_order {gs : List Gate}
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
      intro all z i hi ei; subst z; exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code, tick, h] using same)
      simp only [h, GateOp.eval, List.any_eq_true, List.mem_map]
      rintro ⟨z, ⟨i, hi, rfl⟩, yes⟩; exact ⟨_, ⟨i, hi, rfl⟩, w.2 i yes⟩
    · simp only [code, h, List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]; exact fun e => same.1.symm.trans e

private theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i = true → y i = true) :
    ordered (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases h : i < n
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, h] using xy ⟨i, h⟩
  · simp [List.getD_eq_getElem?_getD, h]

private def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2 ^ bs.length) + driverNumber bs

private theorem driver_bound (l : List Bool) : driverNumber l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber, pow_succ] <;> omega

private theorem driver_injective {a b : List Bool} (len : a.length = b.length)
    (num : driverNumber a = driverNumber b) : a = b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length = ys.length := by simpa using len
      have h₁ := driver_bound xs; have h₂ := driver_bound ys; rw [sz] at h₁
      cases x <;> cases y <;> simp [driverNumber, sz] at num ⊢ <;> first | exact ih sz num | omega

private theorem driver_mono (gs : List Gate) (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    have tailops := fun h (hh : h ∈ gs) => ops h (by simp [hh])
    have oneops : ∀ u ∈ [g], u.op = .and ∨ u.op = .or ∨ u.op = .not := by simpa using ops g (by simp)
    have growth (same : code [g] a = code [g] b) : ordered (tick a g) (tick b g) :=
      output_order oneops ab same
    rcases ops g (by simp) with eq | eq | eq
    · simp only [code, eq]; exact ih tailops (growth (by simp [code, eq]))
    · simp only [code, eq]; exact ih tailops (growth (by simp [code, eq]))
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b = true → out a = true := by
        cases inp : g.inputs with
        | nil => simp [out, eq, inp, GateOp.eval]
        | cons i more =>
          simp only [out, eq, inp, GateOp.eval, List.map_cons, List.headD_cons, Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az; simp_all
      have len : (code gs (tick a g)).length = (code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g :: gs) a) ≤ driverNumber (code (g :: gs) b)
      simp only [code, eq]; rw [← eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a = out b
      · have next : ordered (tick a g) (tick b g) :=
          extend_order ab (by change out a = true → out b = true; rw [same]; exact id)
        simpa only [driverNumber, same, len, Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2 ^ (code gs (tick b g)).length)
      · have zero : out b = false := by cases hb : out b <;> simp_all
        have one : out a = true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g)); rw [len] at bound
        simp only [driverNumber, one, zero, Bool.false_eq_true, if_false, if_true, Nat.zero_add]
        omega

theorem circuit_rank (C : Circuit) (fan : FanInTwo C) :
    ∃ h : (Fin 6 → Bool) → Nat, Monotone h ∧ (∀ x, h x < 2 ^ PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x ≤ y → h x = h y →
        C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  let h (x : Fin 6 → Bool) := driverNumber (code C.gates (List.ofFn x))
  have ops (g : Gate) (mem : g ∈ C.gates) := (fan g mem).1
  have order {x y : Fin 6 → Bool} (xy : x ≤ y) : ordered (List.ofFn x) (List.ofFn y) := by
    apply input_order
    intro i hi
    have v := xy i; rw [hi] at v
    exact le_antisymm (by cases y i <;> decide) v
  have size : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases eq : g.op <;> simp [mark, eq]
  refine ⟨h, fun x y xy => driver_mono _ ops (order xy), ?_, ?_⟩
  · intro x; simpa only [h, code_len, size] using driver_bound (code C.gates (List.ofFn x))
  · intro x y xy eq
    have same : code C.gates (List.ofFn x) = code C.gates (List.ofFn y) :=
      driver_injective (by simp [code_len]) eq
    exact (output_order ops (order xy) same).2 C.output

theorem two_not_floor (C : Circuit) (fan : FanInTwo C) (x0 x1 x2 x3 : Fin 6 → Bool)
    (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (v0 : C.eval (List.ofFn x0) = true) (v1 : C.eval (List.ofFn x1) = false)
    (v2 : C.eval (List.ofFn x2) = true) (v3 : C.eval (List.ofFn x3) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hbound, hrank⟩ := circuit_rank C fan
  have r01 : h x0 < h x1 := by
    by_contra hn
    have h2 := hrank x0 x1 h01 (le_antisymm (hmono h01) (not_lt.mp hn)) v0
    rw [v1] at h2; exact Bool.false_ne_true h2
  have r23 : h x2 < h x3 := by
    by_contra hn
    have h2 := hrank x2 x3 h23 (le_antisymm (hmono h23) (not_lt.mp hn)) v2
    rw [v3] at h2; exact Bool.false_ne_true h2
  have m12 := hmono h12
  have b3 := hbound x3
  by_contra hk
  have hk1 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
  omega

end PEqualNP.Outside.L_meta_136019_aux

theorem PEqualNP.Outside.L_meta_136019 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (12268062946628792560 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan hf
  have e0 := hf (fun j => Nat.testBit 4 j.val)
  have e1 := hf (fun j => Nat.testBit 36 j.val)
  have e2 := hf (fun j => Nat.testBit 38 j.val)
  have e3 := hf (fun j => Nat.testBit 39 j.val)
  have t0 : (12268062946628792560 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fun j : Fin 6 => Nat.testBit 4 j.val)) = true := by decide +kernel
  have t1 : (12268062946628792560 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fun j : Fin 6 => Nat.testBit 36 j.val)) = false := by decide +kernel
  have t2 : (12268062946628792560 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fun j : Fin 6 => Nat.testBit 38 j.val)) = true := by decide +kernel
  have t3 : (12268062946628792560 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fun j : Fin 6 => Nat.testBit 39 j.val)) = false := by decide +kernel
  exact PEqualNP.Outside.L_meta_136019_aux.two_not_floor C fan _ _ _ _ (by decide) (by decide) (by decide) (e0.trans t0) (e1.trans t1) (e2.trans t2) (e3.trans t3)
