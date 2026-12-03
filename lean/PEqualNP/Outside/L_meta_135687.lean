import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135687_aux

open PEqualNP.CircuitLowerBounds

lemma bool_true_le_eq {b : Bool} (h : true ≤ b) : b = true := by
  cases b
  · exact absurd h (by decide)
  · rfl

def evalWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def notCountL (gs : List Gate) : ℕ :=
  (gs.filter fun g => isNotOp g.op).length

lemma notCountL_eq_notCount (C : Circuit) :
    notCountL C.gates = PEqualNP.NotBracket.notCount C := by
  unfold notCountL PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases g.op <;> simp [isNotOp]

def notCode : List Gate → List Bool → ℕ
  | [], _ => 0
  | g :: gs, w =>
    let val := g.op.eval (g.inputs.map fun i => w.getD i false)
    let rest := notCode gs (w ++ [val])
    if isNotOp g.op then
      (if val then 1 else 0) * 2 ^ (notCountL gs) + rest
    else
      rest

lemma notCountL_cons_not (g : Gate) (gs : List Gate) (h : isNotOp g.op = true) :
    notCountL (g :: gs) = notCountL gs + 1 := by
  simp [notCountL, h]

lemma notCountL_cons_ne (g : Gate) (gs : List Gate) (h : isNotOp g.op = false) :
    notCountL (g :: gs) = notCountL gs := by
  simp [notCountL, h]

lemma notCode_lt : ∀ (gs : List Gate) (w : List Bool), notCode gs w < 2 ^ notCountL gs
  | [], _ => by simp [notCode, notCountL]
  | g :: gs, w => by
    have ih := notCode_lt gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    dsimp only [notCode]
    cases h : isNotOp g.op
    · simp only [Bool.false_eq_true, ↓reduceIte, notCountL_cons_ne g gs h]
      exact ih
    · simp only [↓reduceIte, notCountL_cons_not g gs h, pow_succ]
      generalize g.op.eval (g.inputs.map fun i => w.getD i false) = v at ih ⊢
      cases v <;> simp <;> omega

lemma getD_append_singleton {α : Type*} (w : List α) (a d : α) (i : ℕ) :
    (w ++ [a]).getD i d = if i < w.length then w.getD i d else if i = w.length then a else d := by
  by_cases h1 : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, h1]
  · have hge : w.length ≤ i := Nat.le_of_not_lt h1
    by_cases h2 : i = w.length
    · subst h2; simp [List.getD_eq_getElem?_getD]
    · have hnone : ([a] : List α)[i - w.length]? = none := List.getElem?_eq_none (by simp; omega)
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, h2, hnone]

lemma getD_append_le {wa wb : List Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false ≤ wb.getD i false) {va vb : Bool} (hv : va ≤ vb) :
    ∀ i, (wa ++ [va]).getD i false ≤ (wb ++ [vb]).getD i false := by
  intro i
  rw [getD_append_singleton, getD_append_singleton, hlen]
  by_cases h1 : i < wb.length
  · simp only [h1, ↓reduceIte]; exact hle i
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = wb.length
    · simp only [h2, ↓reduceIte]; exact hv
    · simp only [h2, ↓reduceIte]; exact le_rfl

lemma eval_and_mono (l : List ℕ) (wa wb : List Bool)
    (hle : ∀ i, wa.getD i false ≤ wb.getD i false) :
    GateOp.and.eval (l.map fun i => wa.getD i false) ≤
    GateOp.and.eval (l.map fun i => wb.getD i false) := by
  dsimp only [GateOp.eval]
  cases ha : (l.map fun i => wa.getD i false).all id
  · exact Bool.false_le _
  · have hb : (l.map fun i => wb.getD i false).all id = true := by
      rw [List.all_eq_true] at ha ⊢
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have h1 : wa.getD i false = true := ha (wa.getD i false) (List.mem_map.mpr ⟨i, hi, rfl⟩)
      exact bool_true_le_eq (h1 ▸ hle i)
    rw [hb]

lemma eval_or_mono (l : List ℕ) (wa wb : List Bool)
    (hle : ∀ i, wa.getD i false ≤ wb.getD i false) :
    GateOp.or.eval (l.map fun i => wa.getD i false) ≤
    GateOp.or.eval (l.map fun i => wb.getD i false) := by
  dsimp only [GateOp.eval]
  cases ha : (l.map fun i => wa.getD i false).any id
  · exact Bool.false_le _
  · have hb : (l.map fun i => wb.getD i false).any id = true := by
      rw [List.any_eq_true] at ha ⊢
      rcases ha with ⟨x, hx, hxt⟩
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      refine ⟨wb.getD i false, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
      exact bool_true_le_eq (hxt ▸ hle i)
    rw [hb]

lemma eval_not_anti (l : List ℕ) (wa wb : List Bool)
    (hle : ∀ i, wa.getD i false ≤ wb.getD i false) :
    GateOp.not.eval (l.map fun i => wb.getD i false) ≤
    GateOp.not.eval (l.map fun i => wa.getD i false) := by
  cases l with
  | nil => simp [GateOp.eval]
  | cons i _ =>
    simp only [GateOp.eval, List.map_cons, List.headD_cons]
    have h := hle i
    generalize wa.getD i false = a at h ⊢
    generalize wb.getD i false = b at h ⊢
    revert h
    cases a <;> cases b <;> decide

lemma notCode_step : ∀ (gs : List Gate),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    ∀ (wa wb : List Bool), wa.length = wb.length →
    (∀ i, wa.getD i false ≤ wb.getD i false) →
    (notCode gs wb < notCode gs wa) ∨
    (notCode gs wb = notCode gs wa ∧
      ∀ i, (evalWires gs wa).getD i false ≤ (evalWires gs wb).getD i false)
  | [], _, wa, wb, _, hle => Or.inr ⟨rfl, hle⟩
  | g :: gs, hfit, wa, wb, hlen, hle => by
    have hg := hfit g (List.mem_cons_self ..)
    have hfit' : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not :=
      fun g' hg' => hfit g' (List.mem_cons_of_mem g hg')
    set va := g.op.eval (g.inputs.map fun i => wa.getD i false)
    set vb := g.op.eval (g.inputs.map fun i => wb.getD i false)
    have hlen' : (wa ++ [va]).length = (wb ++ [vb]).length := by simp [hlen]
    rcases hg with hand | hor | hnot
    · have hv : va ≤ vb := by
        dsimp only [va, vb]; rw [hand]; exact eval_and_mono g.inputs wa wb hle
      have hle' := getD_append_le hlen hle hv
      have hne : isNotOp g.op = false := by rw [hand]; rfl
      have ih := notCode_step gs hfit' (wa ++ [va]) (wb ++ [vb]) hlen' hle'
      simpa [notCode, evalWires, hne, va, vb] using ih
    · have hv : va ≤ vb := by
        dsimp only [va, vb]; rw [hor]; exact eval_or_mono g.inputs wa wb hle
      have hle' := getD_append_le hlen hle hv
      have hne : isNotOp g.op = false := by rw [hor]; rfl
      have ih := notCode_step gs hfit' (wa ++ [va]) (wb ++ [vb]) hlen' hle'
      simpa [notCode, evalWires, hne, va, vb] using ih
    · have hv_anti : vb ≤ va := by
        dsimp only [va, vb]; rw [hnot]; exact eval_not_anti g.inputs wa wb hle
      have hyes : isNotOp g.op = true := by rw [hnot]; rfl
      by_cases heq : va = vb
      · have hle' := getD_append_le hlen hle (le_of_eq heq)
        have ih := notCode_step gs hfit' (wa ++ [va]) (wb ++ [vb]) hlen' hle'
        dsimp only [notCode]
        rw [hyes]
        change (if vb then 1 else 0) * 2 ^ notCountL gs + notCode gs (wb ++ [vb]) <
            (if va then 1 else 0) * 2 ^ notCountL gs + notCode gs (wa ++ [va]) ∨
            ((if vb then 1 else 0) * 2 ^ notCountL gs + notCode gs (wb ++ [vb]) =
              (if va then 1 else 0) * 2 ^ notCountL gs + notCode gs (wa ++ [va]) ∧
              ∀ i, (evalWires gs (wa ++ [va])).getD i false ≤ (evalWires gs (wb ++ [vb])).getD i false)
        rw [heq] at ih ⊢
        rcases ih with hlt | ⟨heq', hw⟩
        · exact Or.inl (Nat.add_lt_add_left hlt _)
        · exact Or.inr ⟨by rw [heq'], hw⟩
      · have hva : va = true := by
          revert hv_anti heq; cases va <;> cases vb <;> decide
        have hvb : vb = false := by
          revert hv_anti heq; cases va <;> cases vb <;> decide
        left
        dsimp only [notCode]
        rw [hyes]
        change (if vb then 1 else 0) * 2 ^ notCountL gs + notCode gs (wb ++ [vb]) <
            (if va then 1 else 0) * 2 ^ notCountL gs + notCode gs (wa ++ [va])
        rw [hva, hvb]
        have hltb := notCode_lt gs (wb ++ [false])
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul]
        omega

lemma ofFn_getD_le {x y : Fin 6 → Bool} (hxy : ∀ i : Fin 6, x i ≤ y i) :
    ∀ i, (List.ofFn x).getD i false ≤ (List.ofFn y).getD i false := by
  intro i
  by_cases hi : i < 6
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ (by simp [hi])]
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hxy ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem two_not_floor (C : Circuit) (hfit : PEqualNP.MetaComplexity.FanInTwo C)
    (x0 x1 x2 x3 : Fin 6 → Bool)
    (h01 : ∀ i, x0 i ≤ x1 i) (h12 : ∀ i, x1 i ≤ x2 i) (h23 : ∀ i, x2 i ≤ x3 i)
    (v0 : C.eval (List.ofFn x0) = true) (v1 : C.eval (List.ofFn x1) = false)
    (v2 : C.eval (List.ofFn x2) = true) (v3 : C.eval (List.ofFn x3) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  have hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have hm := (hfit g hg).1
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  have s01 := notCode_step C.gates hops (List.ofFn x0) (List.ofFn x1) (by simp) (ofFn_getD_le h01)
  have s12 := notCode_step C.gates hops (List.ofFn x1) (List.ofFn x2) (by simp) (ofFn_getD_le h12)
  have s23 := notCode_step C.gates hops (List.ofFn x2) (List.ofFn x3) (by simp) (ofFn_getD_le h23)
  have c01 : notCode C.gates (List.ofFn x1) < notCode C.gates (List.ofFn x0) := by
    rcases s01 with h | ⟨_, hw⟩
    · exact h
    · have := hw C.output
      change C.eval (List.ofFn x0) ≤ C.eval (List.ofFn x1) at this
      rw [v0, v1] at this; exact absurd this (by decide)
  have c12 : notCode C.gates (List.ofFn x2) ≤ notCode C.gates (List.ofFn x1) := by
    rcases s12 with h | ⟨h, _⟩ <;> omega
  have c23 : notCode C.gates (List.ofFn x3) < notCode C.gates (List.ofFn x2) := by
    rcases s23 with h | ⟨_, hw⟩
    · exact h
    · have := hw C.output
      change C.eval (List.ofFn x2) ≤ C.eval (List.ofFn x3) at this
      rw [v2, v3] at this; exact absurd this (by decide)
  have hlt := notCode_lt C.gates (List.ofFn x0)
  rw [notCountL_eq_notCount C] at hlt
  have h2 : 2 < 2 ^ PEqualNP.NotBracket.notCount C := by omega
  by_contra hlt2
  have hle1 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hp : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
  omega

end PEqualNP.Outside.L_meta_135687_aux

theorem PEqualNP.Outside.L_meta_135687 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (7359707156854066176 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C hfan hev
  exact PEqualNP.Outside.L_meta_135687_aux.two_not_floor C hfan
    (fun i : Fin 6 => Nat.testBit 16 i.val) (fun i : Fin 6 => Nat.testBit 20 i.val) (fun i : Fin 6 => Nat.testBit 21 i.val) (fun i : Fin 6 => Nat.testBit 23 i.val)
    (by decide) (by decide) (by decide)
    ((hev _).trans (by decide)) ((hev _).trans (by decide))
    ((hev _).trans (by decide)) ((hev _).trans (by decide))
