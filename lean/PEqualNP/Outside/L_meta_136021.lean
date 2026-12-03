import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136021_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def ListLe (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true

lemma getD_append_single (w : List Bool) (v : Bool) (i : Nat) :
    (w ++ [v]).getD i false = if i < w.length then w.getD i false else if i = w.length then v else false := by
  by_cases h1 : i < w.length
  · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · by_cases h2 : i = w.length
    · subst h2
      simp [List.getD_eq_getElem?_getD]
    · have h3 : w.length + 1 ≤ i := by omega
      simp [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (w ++ [v]).length ≤ i by simp; omega)]

lemma listLe_append_single {a b : List Bool} {va vb : Bool}
    (hab : ListLe a b) (hv : va = true → vb = true) :
    ListLe (a ++ [va]) (b ++ [vb]) := by
  refine ⟨by simp [hab.1], fun i hi => ?_⟩
  rw [getD_append_single] at hi ⊢
  rw [← hab.1]
  by_cases h1 : i < a.length
  · simp only [h1, ↓reduceIte] at hi ⊢
    exact hab.2 i hi
  · by_cases h2 : i = a.length
    · simp [h1, h2] at hi ⊢
      exact hv hi
    · simp [h1, h2] at hi

lemma step_mono {a b : List Bool} (hab : ListLe a b) (g : Gate)
    (hmono : g.op = GateOp.and ∨ g.op = GateOp.or) :
    ListLe (step a g) (step b g) := by
  unfold step
  apply listLe_append_single hab
  intro hv
  rcases hmono with hop | hop <;> rw [hop] at hv ⊢
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hv ⊢
    rintro _ ⟨i, hi, rfl⟩
    exact hab.2 i (hv _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hv ⊢
    rcases hv with ⟨_, ⟨i, hi, rfl⟩, htrue⟩
    exact ⟨_, ⟨i, hi, rfl⟩, hab.2 i htrue⟩

lemma foldl_mono (gs : List Gate) (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    {a b : List Bool} (hab : ListLe a b) :
    ListLe (gs.foldl step a) (gs.foldl step b) := by
  induction gs generalizing a b with
  | nil => exact hab
  | cons g rest ih =>
    exact ih (fun x hx => hmono x (List.mem_cons_of_mem g hx))
      (step_mono hab g (hmono g List.mem_cons_self))

lemma fan_mono_of_ne_not {g : Gate}
    (hf : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hne : g.op ≠ GateOp.not) :
    g.op = GateOp.and ∨ g.op = GateOp.or := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hne

lemma notCount_cons_not (g : Gate) (rest : List Gate) (h : g.op = GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨g :: rest, 0⟩ = PEqualNP.NotBracket.notCount ⟨rest, 0⟩ + 1 := by
  simp [PEqualNP.NotBracket.notCount, h]

lemma notCount_cons_ne (g : Gate) (rest : List Gate) (h : g.op ≠ GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨g :: rest, 0⟩ = PEqualNP.NotBracket.notCount ⟨rest, 0⟩ := by
  simp [PEqualNP.NotBracket.notCount, h]

lemma notCount_pos_of_mem (gs : List Gate) {x : Gate} (hx : x ∈ gs) (hnot : x.op = GateOp.not) :
    0 < PEqualNP.NotBracket.notCount ⟨gs, 0⟩ := by
  unfold PEqualNP.NotBracket.notCount
  exact List.length_pos_of_mem (List.mem_filter.2 ⟨hx, by simp [hnot]⟩)

private theorem neg_chain_eq :
    ∀ a b c d : Bool, (a = true → b = true) → (b = true → c = true) →
      (c = true → d = true) → ((!a) = (!b) ∨ (!c) = (!d)) := by decide +kernel

lemma foldl_le1_not (gs : List Gate)
    (hf : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnc : PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ 1)
    {w0 w1 w2 w3 : List Bool}
    (h01 : ListLe w0 w1) (h12 : ListLe w1 w2) (h23 : ListLe w2 w3) :
    ListLe (gs.foldl step w0) (gs.foldl step w1) ∨
    ListLe (gs.foldl step w2) (gs.foldl step w3) := by
  induction gs generalizing w0 w1 w2 w3 with
  | nil => exact Or.inl h01
  | cons g rest ih =>
    have hf_g := hf g List.mem_cons_self
    have hf_rest : ∀ x ∈ rest, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun x hx => hf x (List.mem_cons_of_mem g hx)
    by_cases hnot : g.op = GateOp.not
    · have hrest0 : PEqualNP.NotBracket.notCount ⟨rest, 0⟩ = 0 := by
        rw [notCount_cons_not g rest hnot] at hnc
        omega
      have hmono_rest : ∀ x ∈ rest, x.op = GateOp.and ∨ x.op = GateOp.or := by
        intro x hx
        apply fan_mono_of_ne_not (hf_rest x hx)
        intro hxn
        have hpos := notCount_pos_of_mem rest hx hxn
        omega
      have hstep_eq : (g.op.eval (g.inputs.map fun i => w0.getD i false) =
                       g.op.eval (g.inputs.map fun i => w1.getD i false)) ∨
                      (g.op.eval (g.inputs.map fun i => w2.getD i false) =
                       g.op.eval (g.inputs.map fun i => w3.getD i false)) := by
        rw [hnot]
        cases hin : g.inputs with
        | nil => exact Or.inl rfl
        | cons idx _ =>
          simp only [GateOp.eval, List.map_cons, List.headD_cons]
          exact neg_chain_eq _ _ _ _ (h01.2 idx) (h12.2 idx) (h23.2 idx)
      rcases hstep_eq with heq01 | heq23
      · exact Or.inl (foldl_mono rest hmono_rest (listLe_append_single h01 (by rw [heq01]; exact id)))
      · exact Or.inr (foldl_mono rest hmono_rest (listLe_append_single h23 (by rw [heq23]; exact id)))
    · have hmg := fan_mono_of_ne_not hf_g hnot
      have hnc_rest : PEqualNP.NotBracket.notCount ⟨rest, 0⟩ ≤ 1 := by
        rw [notCount_cons_ne g rest hnot] at hnc
        exact hnc
      exact ih hf_rest hnc_rest (step_mono h01 g hmg) (step_mono h12 g hmg) (step_mono h23 g hmg)

def mkPt (n : Nat) : Fin 6 → Bool := fun i => n.testBit i.1

lemma listLe_ofFn {a b : Fin 6 → Bool} (h : ∀ i : Fin 6, a i = true → b i = true) :
    ListLe (List.ofFn a) (List.ofFn b) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases hlt : i < 6
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some] at hi ⊢
    exact h ⟨i, hlt⟩ hi
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none] at hi
    exact absurd hi (by decide)

end PEqualNP.Outside.L_meta_136021_aux

theorem PEqualNP.Outside.L_meta_136021 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18172007658693894304 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C hf hev
  by_contra hlt2
  have hnc : PEqualNP.NotBracket.notCount ⟨C.gates, 0⟩ ≤ 1 := by
    change PEqualNP.NotBracket.notCount C ≤ 1
    omega
  let x0 := PEqualNP.Outside.L_meta_136021_aux.mkPt 32
  let x1 := PEqualNP.Outside.L_meta_136021_aux.mkPt 36
  let x2 := PEqualNP.Outside.L_meta_136021_aux.mkPt 37
  let x3 := PEqualNP.Outside.L_meta_136021_aux.mkPt 55
  have h01 : PEqualNP.Outside.L_meta_136021_aux.ListLe (List.ofFn x0) (List.ofFn x1) :=
    PEqualNP.Outside.L_meta_136021_aux.listLe_ofFn (by decide)
  have h12 : PEqualNP.Outside.L_meta_136021_aux.ListLe (List.ofFn x1) (List.ofFn x2) :=
    PEqualNP.Outside.L_meta_136021_aux.listLe_ofFn (by decide)
  have h23 : PEqualNP.Outside.L_meta_136021_aux.ListLe (List.ofFn x2) (List.ofFn x3) :=
    PEqualNP.Outside.L_meta_136021_aux.listLe_ofFn (by decide)
  have hres := PEqualNP.Outside.L_meta_136021_aux.foldl_le1_not C.gates
    (fun g hg => (hf g hg).1) hnc h01 h12 h23
  rcases hres with hw01 | hw23
  · have htrue : C.eval (List.ofFn x1) = true :=
      hw01.2 C.output (by change C.eval (List.ofFn x0) = true; rw [hev]; decide)
    rw [hev] at htrue
    exact absurd htrue (by decide)
  · have htrue : C.eval (List.ofFn x3) = true :=
      hw23.2 C.output (by change C.eval (List.ofFn x2) = true; rw [hev]; decide)
    rw [hev] at htrue
    exact absurd htrue (by decide)
