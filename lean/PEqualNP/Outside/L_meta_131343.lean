import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131343_aux

open PEqualNP.CircuitLowerBounds

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Below (w v : List Bool) : Prop :=
  w.length = v.length ∧ ∀ i, w.getD i false = true → v.getD i false = true

def plain (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

theorem below_snoc {w v : List Bool} (h : Below w v) {c e : Bool} (hc : c = true → e = true) :
    Below (w ++ [c]) (v ++ [e]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_trichotomy i w.length with lt | eq | gt
  · rw [List.getD_append _ _ _ _ lt] at hi
    rw [List.getD_append _ _ _ _ (h.1 ▸ lt)]
    exact h.2 i hi
  · subst eq
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)] at hi
    rw [h.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getD_cons_zero] at hi ⊢
    exact hc hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem below_step {w v : List Bool} (h : Below w v) (g : Gate) (hg : plain g) :
    Below (step w g) (step v g) := by
  apply below_snoc h
  rcases hg with e | e
  · rw [e]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro all x ⟨j, hj, rfl⟩
    exact h.2 j (all _ ⟨j, hj, rfl⟩)
  · rw [e]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h.2 j hx⟩

theorem below_fold (gs : List Gate) (hg : ∀ g ∈ gs, plain g) :
    ∀ {w v : List Bool}, Below w v → Below (gs.foldl step w) (gs.foldl step v) := by
  induction gs with
  | nil => intro w v h; exact h
  | cons g gs ih =>
    intro w v h
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) (below_step h g (hg g List.mem_cons_self))

theorem below_inputs {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, dite_true, Option.getD_some] at hi ⊢
    exact hxy _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem eval_fold (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (gs.foldl step x).getD o false := rfl

theorem no_not {n : ℕ} (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, plain g)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨gs, o⟩ (List.ofFn x) = true) : Circuit.eval ⟨gs, o⟩ (List.ofFn y) = true := by
  rw [eval_fold] at hx ⊢
  exact (below_fold gs hg (below_inputs x y hxy)).2 o hx

def reads (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

theorem reads_below (g : Gate) {w v : List Bool} (h : Below w v) (hr : reads g w = true) :
    reads g v = true := by
  unfold reads at hr ⊢
  cases hi : g.inputs with
  | nil => rw [hi] at hr; simp at hr
  | cons a rest =>
    rw [hi] at hr
    simp only [List.map_cons, List.headD_cons] at hr ⊢
    exact h.2 a hr

theorem one_drop {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) = true)
    (hy : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn y) = false) :
    reads g (pre.foldl step (List.ofFn x)) = false ∧ reads g (pre.foldl step (List.ofFn y)) = true := by
  have early := below_fold pre hpre (below_inputs x y hxy)
  rw [eval_fold, List.foldl_append, List.foldl_cons] at hx hy
  have shape (w : List Bool) : step w g = w ++ [!reads g w] := by
    simp only [step, hg, GateOp.eval, reads]
  rw [shape] at hx hy
  cases rx : reads g (pre.foldl step (List.ofFn x)) <;>
    cases ry : reads g (pre.foldl step (List.ofFn y))
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !false) (e := !false) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)
  · exact ⟨rfl, rfl⟩
  · rw [reads_below g early rx] at ry
    exact absurd ry (by simp)
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !true) (e := !true) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)

theorem two_drops {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x1 x2 x3 x4 : Fin n → Bool)
    (h12 : ∀ j, x1 j = true → x2 j = true) (h23 : ∀ j, x2 j = true → x3 j = true)
    (h34 : ∀ j, x3 j = true → x4 j = true)
    (e1 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x1) = true)
    (e2 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x2) = false)
    (e3 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x3) = true)
    (e4 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x4) = false) : False := by
  have a := (one_drop pre post g o hg hpre hpost x1 x2 h12 e1 e2).2
  have b := (one_drop pre post g o hg hpre hpost x3 x4 h34 e3 e4).1
  rw [reads_below g (below_fold pre hpre (below_inputs x2 x3 h23)) a] at b
  exact absurd b (by simp)

def target (x : Fin 6 → Bool) : Bool :=
  (4537972947447463152 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def p1 : Fin 6 → Bool := fun j => Nat.testBit 7 j.val
def p2 : Fin 6 → Bool := fun j => Nat.testBit 39 j.val
def p3 : Fin 6 → Bool := fun j => Nat.testBit 55 j.val
def p4 : Fin 6 → Bool := fun j => Nat.testBit 63 j.val

theorem value1 : target p1 = true := by decide +kernel
theorem value2 : target p2 = false := by decide +kernel
theorem value3 : target p3 = true := by decide +kernel
theorem value4 : target p4 = false := by decide +kernel
theorem le12 : ∀ j, p1 j = true → p2 j = true := by decide +kernel
theorem le23 : ∀ j, p2 j = true → p3 j = true := by decide +kernel
theorem le34 : ∀ j, p3 j = true → p4 j = true := by decide +kernel

private def markNot (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

private def nots (gs : List Gate) : Nat := (gs.filter markNot).length

private theorem count_eq (C : Circuit) : nots C.gates = PEqualNP.NotBracket.notCount C := by
  unfold nots PEqualNP.NotBracket.notCount
  congr 2
  funext g
  cases h : g.op <;> simp [markNot,h]

private theorem plain_of_zero {gs : List Gate} (hzero : nots gs = 0)
    (ops : ∀ g ∈ gs, plain g ∨ g.op = GateOp.not) : ∀ g ∈ gs, plain g := by
  intro g hg
  apply (ops g hg).resolve_right
  intro hn
  have hit : g ∈ gs.filter markNot :=
    List.mem_filter.mpr ⟨hg, by simp [markNot,hn]⟩
  have empty : gs.filter markNot = [] := by
    simpa [nots] using hzero
  simp [empty] at hit

theorem lower (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  rw [← count_eq C]
  obtain ⟨gs,o⟩ := C
  change 2 ≤ nots gs
  by_contra hb
  have hc : nots gs < 2 := by omega
  have ops : ∀ g ∈ gs, plain g ∨ g.op = GateOp.not := by
    intro g hg
    have h := (fan g hg).1
    change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at h
    rcases h with a | b | c
    · exact .inl (.inl a)
    · exact .inl (.inr b)
    · exact .inr c
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · obtain ⟨g,hg,hop⟩ := hn
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem hg
    have parts : nots (pre ++ g :: post) = nots pre + nots post + 1 := by
      simp [nots, List.filter_append, markNot, hop] <;> omega
    rw [parts] at hc
    have hp : ∀ a ∈ pre, plain a :=
      plain_of_zero (by omega : nots pre = 0)
        (fun a ha => ops a (List.mem_append_left _ ha))
    have hs : ∀ a ∈ post, plain a :=
      plain_of_zero (by omega : nots post = 0)
        (fun a ha => ops a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
    exact two_drops pre post g o hop hp hs p1 p2 p3 p4 le12 le23 le34
      ((correct p1).trans value1) ((correct p2).trans value2)
      ((correct p3).trans value3) ((correct p4).trans value4)
  · have hmono : ∀ g ∈ gs, plain g :=
      fun g hg => (ops g hg).resolve_right (fun h => hn ⟨g,hg,h⟩)
    have rise := no_not gs o hmono p1 p2 le12 ((correct p1).trans value1)
    rw [(correct p2).trans value2] at rise
    exact Bool.false_ne_true rise

end PEqualNP.Outside.L_meta_131343_aux

theorem PEqualNP.Outside.L_meta_131343 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (4537972947447463152 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
    2 ≤ PEqualNP.NotBracket.notCount C :=
  PEqualNP.Outside.L_meta_131343_aux.lower
