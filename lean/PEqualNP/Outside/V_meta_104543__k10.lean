import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104543__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282366901364443304553641316288823296 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446612685291257856 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4289232896 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 6 → Bool) : Bool := (18446612686096564224 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 5 → Bool) : Bool := (4289249280 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 7 f_0 10 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop2 W words (loadF F fk .nil) 0 false 0 0

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop2_good a False) W words _ _ false 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

def F_3 : List (List Nat) := LinkN.enc2 4 5 (LinkN.rowFun 4 f_3) (List.range (2 ^ 4))

def c_Kw_3 : List Nat := [
0x1001478000000000000000000000000000000000000000000000051d000a006234e0da0028e15b1b8000000000000000000000000000000000f040034d19b1705c8001b60002f800780000d491d77e1b0b88480b06a0000005ca158a30635c818923a7f48c000e400026e1e57189906716da621e000001710b85c2179703be2262dd3f000000ef47cb4b11f46c000f8a342d80000077871d22b4aa32000758008b4000005181867b8452dfa2e0009b104000001dda44486d268b0000003a800000000d20661701ee875a3b4668a38c000002de3089aade38c568e29a7316d113ea1c16a699dd3b9770edc000000014540000000000000000000000000000000028a000000ed80034328a9f0d28d113e00000000a2600000512000000002dd00086cd24591a09ec41511684000f69a33d840c67b41a2143d6e0e23140c96dada5b2b622c0002684480e9442b2626873b58ae3d9211c431070d0d000001434f5d0ca164cc000e98ac00285509433421da3b376400283d064f515682d041b447000000a074093cbb18a89e000453000d00f51e9430b5dd80a8a029dd6b1433449053b2d55a8000e1452a013fe7f451000000000000000000000000000000000000000004fd67e9027e10216800000000000000000008a0ebc002751b2eb823cfb5a6cf8e08e11b061e27bad4e81759eb3c5a5138e044d0a8eb1d5ad1000b419da3f2dc684a10009f4ce9d511100029e7c80089912cf44f8672002254498913dc8808e0013da7acf40006819c00059ecdd0bc479e6226792ce88c9cdd4ba83ce79a22c44886e9c000009e200000000000000004f0884cd99aa1633e002778000013b8002cd2dae9860ced42a5b0a09325988fa20c4074b3b165ba4746b2a75a14744cd0dfcea000b2674a139d139d644e67433961fac74e4618004e40008f61f4e337cccdd01019c5385cfb9e87b0f0f283e09c1186b91b01a038098f526201802007,
0x1155211298005f8001ef0006ae1f2a99cfaa4a3d7d800000154e70c55f421241d51aa0000af04d7ba1c0833dc90553ea70754a43ee40bdb35c7ee400001f4f69470000015340054c000f663f8008fc002a58000000006a35651b1f4000008f9528003557b1526a4000a8f518000001ded5128c7b8f51e6a2d4400063cc71fa8f09417caf85eea309caf67aef59eabd4000000000000000000000000000000000000002a1bd322d508002f57a40000000000000000000000bd077000516001e8bd05142ed279ad3f3506a00912e6194000000000007687b1751de3b53f0001e8ae80039a938000001a71d4002f30011d00053e000f3e9e80000000091bce000001794730011c800471000f34000002451c0000000011bc001cca78d4d26a4c44a00178b526a34ec0053a00000000000000000000000011ba36af000000000000a720000046c7991ac000004484e090800000191e5aef000000481f83ee0000024b5dd1a800000512f2800000000f269c537000001a84698d00000053600119c00000790f1e33535000bb632bc68c800144000a681323185369e34800000000000001f60014ce99000a620000000000000000000000000000000014c000000000000000000007d40052f0734b8170000d000000000000000000000014b40000000000000000000000001ac00118813461034bb0498000000011180031a0023001e0000d40006100088910d2c000000fa04b8be0b4760dd22af1400000000000c6000a560c5250182b826cf98000000000000050e0962f01624019e9552950ca1694000000bac1e80009e0005480000000000000000001422eaa4e1bc00283000001e2000000000002490780001a000106ba400000000000000005d0a0a931050006ac00000000f0c00000000b9c375250320004d281a4948e913c2000000f90748ba0a9730603e27c0f79cb394000d552122847cb911e3929211021f0014800051f,
0x161c2f47230d0cd298000002782c1b6a5a000fb484a04129296521b254f28d863ecb16c2d854a2942fac004a0407629530006d8fa800589b1161c003e993edadf4586000000d8c9e6d4da5b449d0000024e3e7001616c21d42c2a964dd833a6002c1581000051523670000000049a4b200000580afe8b8004990000008412925049c00000afc000000000000000057d000000000000015f0000000000000000000000000000000001b300040400000000000000000000000000000000000000000000000000000000000057b9315e8a580000000000000000002bc800af0f9a4b9260015dc005760015d6ba000000a8eb98f16ca00000000ae525800000000002b8b0954464800000ae0002b7b646c6d8800495adc5280056d000d8400000ad95ac0000092800184000000000000000000000000000124c0000000000000000000002b50000000024900054200000000000002b4d6800000000491000000000000000000000000159c000006c0001af80000000000000acc00000565000d7ab230745b242b1be5ac4c1982b046060007805b7c8749f1b02540d75ae22c00000000000000000000000000000000000158400000000000000000000000029f092000928004560000048f00000000000000000000000000000000000096020d6020e0014f00053a0008b8003a20d9f10deabea72af1773235740001b5362ad4d190ab8526add5a000000b00213a01f5ad97627723a46c8c0002152b8bcab26c2ac48b602805f08000ec000920005320000035a000d64001af7c08a800000000001800000000003bc8a2ea0014c0000000000055700095a44a9700000000000000bfc000000b2954a400091155800000000bf80008b27451d002967be7fcff1fd4520014a9744a8a517ea2844ea4c000000000000000000000000000000000000000000000000000121c634862be7f242a266b1554000000015514929100000000290,
0x1374000003886432ec0000000077c0000056b0560a00000032800000420c811c16725c3025d000000000005b90000000000000000000000000002dc000826000000a38248dedb85708000000000000000000000000018f8000002765cb87b6c0ec119b900000064b1e8230401d0150007780040f0560703c2663ba322da80007ec7507ab408a1100020e0016d01c02711b6ce070004ca0000008105e2cc0040d000c70000002cc1f959cb870c0018ddb2000288288bfb62e140040c000000ee0885656c1c25af4c8002058800b83a1319db0002b40019a1421a8c02362a81291a97fb5cac47010e2ca98800000b5a000005ac0000000000000000000000000000005ab333028000ffb556a5c190d0e400000000b5000000000000000bf40996e3d2d3b825604604b97d7030205900041b01c7386996c430be20c06e10c6b3804683fa034051ccabd05a0a0400a5bf953331010358961e6c69bf0008072d4001971385ee5a000000c6400402802c6000000801699beaae966548589519640000037c000ffdff3fdb4a00258b7b25b691fe1b8216542583fb46631ced3fa2586ded1aad1aa53dfca32000fe0cb1b67ee00000000000000000000000000000000000000000000000000004c2c5c001d90012be5717a12a0000000000000000000000000dab7ab44590005a195a6542913d6f2de118da07ec650438fd41237c7e1d8084394a759f4602310437745f2b1bb1790b42b13012b6ea81c670711e4fd6cf374558fd00017814058eced9c62cfcdb9800956dc8003f24bedc5f8aabb3675c431b4b356658ad98000001b82aa0000018a25e3acc4c0036f29a58acbd9655207c8525d7e1656553122981410325c000002ca4a90000000000000000000000b2600000000000000000000000000000040aaa2c9311951644000000ff640000000000000058f0000012db6e000fbec7000b1a0005f193620fbac630f3ab29c951b3,
0x10000000000000000053000000000000000010c66a39a8618c0000009a78bc0062ec5a000001e385f8b00010f378500c193f2340000042ec56e64c11572ac5540062a4daafdcc32f65cafb1480085a6ecf119d3c2001cb9e03385ac8c800c5000000627c4caf48016a0000000000000000000000000af15de25c4988f11621c4187f0f61d0018730de1ac338630be16c2b85309e12c2384307800c1d83706000c178280060900000000000000000000000010b215c2ac1134a68e0772d0a703605c0980e68602c03802ffdfebfb7f2fddfabf37e2fbdf6bea0000000000000000000260cb667cce99b33265c28995326640af3025a5965f498f7cd95aba65400000000000000000aebe531af8df04d89ad3523a652ca262b2784ee54000000000000039484d0961239364d08dc93918457bdc838f0197b811421060040cd8a513c2900b8244242481600f1977b66200b0117b2f5dea000002f4de8bcf79800000bca0a00100abc978cb401100201661c200e6048018090004f897de200178400000000000005e000000000000000002ef8000000000000000177800000000000000000017740000000000000000bb80000000000000000000bb600000000000000005da00000000000001766ec000000000005d7bac00000000000000004c2001754005d4000002e9800000000005d2ba3740005cf000000005ce00000000000b9b73000000000002e5dca00000000000b92ae400000b9000000000b8f71a0f80000000000000001716e2000000002e18000000000000083c0000041d000000004c18380000000000000000000001709348000013000000000106d1cab8000001c7000000001c6a11000adc00000718ad9928000009a0000008340000000064899c005c10000025fcbeb8000000000b7f6f8005bd8332f400000000e2c00000830e2ade000000001918000016ee0bcbc000000003890000020b322b7400000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138b3258ce75ce000000000000000000000043b9c00000000000000000000000000000000000000000000000000000000000000000000021d4399bf37800000000000000000000026e800c92000000000019200000000000000000000000000000000000000000000000000000560cf1bd0000000000000000000000000003238000000000000000000000000000000000000000000000000000000000000000002c54e00000000000000000000001918004dcc8a0000000000000000000000000000000000000000000000000000000000000004de000000000000000000000136c004389b53666c000c880000000000000000643000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026bc370000000000000000000000000000000000000000000000000000000000000000000000000039b86d35a1a8000000000000000000198ac4478000000000000000000000000000000000000000000000021a1853080000000000000000000c8400320e4000000000000000000000000000000000000000000000476b0c00000000000000000018fc0063e0010cc000000000031e8000000031e00000000000000000cc000000000000000000013571dc32584b071d00000000000639000000006380000031b8000000000000000000000000000000000000000000000000000000000000000000004dc00000000000000000000000000000000000000000000000000000018db1aac0000000000000000031a000c678c80000000000000000000000000003c826000000000000000000000031880000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_Sw_3 : List Nat := [
0x10f45bd2b45cc00072f3cf43b2280e04ff4295225640000aa6f91f54fe00c42c1ba1e119c1e00001be2f62f82fa2fc1bc2fe0754fd00d4ff4fe4fd45000018618456657300d00005c20814519b16a11800300431135204d57334a56e1ed5690ca16f3f756601043b2281fc1fd1fe00e11313411a4c35640a30161c824721f21e0000aa5b56f95b75bb5bf5c55d28df57411037300d00026a16a11800300431124c00091418440540f03a2c02c22c557310f37000d00026932711800300431124b00091418440540b03a2c02c356e25d08800d0002394c442600300431122400091418440540703a2c156904d3d63d53d43d30002ca2c86aa5661e452142b42a5221fe1fd1fc2280000aa6f93341f556442b5221e45210a40a311a4c309d0160070000aa1e81ea1ec1ee32c32e33033291543b11a4c319a09d01600700a1591c41a618a15313038f31f43b0004710aa48e94b52b1e452100f0a40a300700a29f35c35b22b00094b71643b43b5ca2ba62462362262162061f6496255220003705235e752200033b5215e65220001f74c35e55220000a938f0d65c838f00b02102f5231b95c91561551540f45bd38b4955d132356e43b5ca5ee38e5ed42000700a4c352152b5b15d00009815220d65c838f61b61561060d6495221b95c915552b1545b10f45bd4175695ce38c5745d20009813675210d65c838f61a61460f60c60a6495211b95c91545b10f45bd4155665cb38c5735d200098136552b2b752b0d65c838f61961360e60b6096086495d20f45bd3875645c941a5785d30009813635b15e05b10004c45d85df5b10004c25d75de5b10004c05d65dd5b10004be5d55dc5b10004bc5d45db5b10004ba5d35da5b10004b85d25d95b10004b75d15d75b10004b45d05d55b10004b34c14c15b10004b15cf5d25b10004af5ce5d05b10004ad5cd5cd5b10004ab5cb5cb5b10004a95c95c95b10004a75cc5eb6490003735ca5ea64900022f5c85e96490000df5bd5e16490007aa5b15c85d84c15bd5e85cf5b15e45d44b41675ce2aa0725d33ea12e00700a4c35ec5d65d15cc5ca0009b7649,
0x144c0740721bb00914946401223d30d2e31dc2c84a151a40c27136a2de3841001d321c5da5e01c515313038f5e100047147747b47e48148248448c5b70aa00614e6561f14630452ec4643c54630002926575e40122ca36c16c27136a0c036d43c2590115e00020008de3d13cf3d53e23dc5b84f038620e4105b800047e48248448c1f10a75e103d02732c4ce4cd4cc4cb53900159200043b45894a0740723005d903d0274ca4274c94c84c700094a0743001bb59200c2402752d42d30d40050df51d00043b4580740721be1bc1ba53900c3b93b83b73b60001be1bc1ba59c51d0450113934e000242542442358c01651d45b3be2e20005c85c25c65d01f14f05925390453923254f00061083a30125d91315ca2590115b14e00020008de3ea3e23e03dc14c58c04501146b58c3a51f72030062591083a23910008de3e23dc00828a1495d90452234a61f71f62032c901216b1400061d40003e03dc00614e29200814c28a5255ca0122ca36c16b14030f0c036d0003e23e03dc14e0094e00452ec5d95ca4635da0003dc0062923cf51200843c0124e039e39d43c00014e5135e000d2723a83a71e614b00323119557300057800091442240503e5df42b4622b85d80212e51de5cc62b0eb2b65d10000e12295de0d65c82bb64952303002905f4131f22665d02212202105d22222385d30f45bd2b45cc00072f3cf4054480e056456457800042291440503e41542b1e452142b42a5220000aa32c32e3303323341f54fe11a4c34fe2351341591c41a618a1530004044710aa1f00a55dd1531c51f11de5cc5db3be0003ce3e10e122d1f15dc41018c2b75d21301e238f0000e15c70a422d5db0063662580000080066565123cf5da01239e39d43c00014e14c5134990063ec1f74994640003cf0060083dc28f5d90063ec1f64993c50003cf0060083dc28d5ca0120024223904210008de14c00828b5b104d0100ad5f14c55f05ef00091403e18557800d27214b33c33b2d122f00323119557300000091440541542203e1845640d65c82bb64952307305f4131f22665d02212202105d22222385d3,
0x124438528338a5ce19f3142423832e73885cb08825d16f1da2e61b95c942b1131660ef4251a15a52794895b02483225cd2bc00a2ba6492872b85d85dd14511a4c351a1e22e30e11591531f124627e2451dc1f32b65d10d65c84645de1f01ef1ee1ca1c91de5cc0000e19143ce1bb59d3dd3e63d558658e5950a53ec00d0002ce05c2081e731524438528338a5ce19f3142423832e73885cb08825d16f1da42b1131660ef42537a1e91d22542622e61b95c92bc00a2ba6492872b85d85dd1451dc1f32b65d111a4c351a1591c41a618a1531f11301e238f4fe1a13ec3105dc1d40d65c84645de1f01ef1ee1ca1c91de5cc21858818930c0000e19143ce65e66566666b66d66e51551a52252552a52d1bb59d0055244250ef31f2872b85d840914429e4111f441d5d52bc00a2ba64946451a1e20000e191422d1bb57e59d3dd3e61f058658e0a74fe4fe6064d04d16074295220000aa1f551a13038f41129e2622540004734880aa45343c33942400d00033e31627f2361f441d5d505320713620e0e00d73781a804637934c3861ab2685d35df29410d59213419913038f11a4c31705db2351390d42bc2e41f11de5cc24627e24542446400a2ba64918b2675d01f32b65d118c2b75d21e223300517e0df0000e191422d1bb57e59d3dd3e61f058658e4580744254fe48b48c48d55d31d35a31c2bc29a40e13038f1dc00022a94a36e47e4814820aa3dd44a5c44240065934a80000080066755313ec4230450113934254244230000088de14d51404539342542442358c5145ab53241e5d721a3811ec20c13320a0050d41a15da5e65241b95c95253885cb52638a5ce52a2675d045e2b65d145f2b75d24612685d30085e40115e000202b53900112f5d945c1de5cc5332b85d842e00900b0000e122b46400538121a36d0c03fa1e81d310001200202b5e551a4644b600043d43f44344844b44c44e0741bb0095e600540420a13336c2ca23318930d23d00044844b0741bb00914d5e500520c1ec30f16b3ff21836b2c700044344c0740721bb00914b51a00520c1ec30f1404b027836723c00043f,
0x102a2ff1652fe1db2fd07f13038f01400044c47047247447847c4804834890aa5c63be00d05c0e41e737119f2a908814c53800600852a5140135e000201601e5400005325330f605d3be2dd1472962290aa0dd1461e45214cf5221482ff2fe2fd0004890aa5c60a75c070b5b46f85b66fa6fc7007083389141f155d00d2723a83a71e600018618454954004d01026b1ac1f808623900d0000e00d70fc5365320030040004890a79141f133741714c0032c803a03e53807e19e01226d0970a501606c0a21240940b30004890a71f133714c0032c818403917d5365783960009142c818553244501e00d1df24e19b1cc16a24d15c1185400030fb5320000860ba0009143d03da3e03ce40440640840c4144172c953300d33d05c0e40e00d723008814c0001863e040640840c41441769e03b5320123a13333eb1001d20003d03da14e14c00552a1300ac1a638f0870e90140570004704744831eb5260053fc2770680ce00c19d2c45242ad04951d00139c4de00094a43e44044d44f4591f41eb3385250050b011b09608100007244044f0741b352400c3b23b10001be1ba1b61b81bc58747226b04d0100791cc0cd3cc36f4721d600d00057816d07001519f2a910408d0850330d65c80663eb3a10122711851b04fe00000514e91414c22c03b5ee5f05f622422022221e03e22a51226b04d0101221cc0cd3cc36f4721d600d00057816d07001519f2a910408d0850330d65c808200091422c03b5ee5f05f622422022221e03e22a3d54fe11a4c345a34b0001f21f41e81ee1f05c24ef3ae1b400d1df19b16a1180001864193e32c02c42c62c203f4ed04d1383d63d53d43d30002ca3ed6aa3ec00c0ce3800814080001be1ba44c44e1b81bc1b60753c55e118b2675d018c2b75d21ab2685d31f541e5d74fe1a11301e20d65c84645de1f01ef1ee1ca1c91de5cc38f3ec2032c907e49d46718521849e18913b51258e4ed0065240075da3c55e05361f62ee46a5382ef1003a03a413119e4ef0b44230083503a601251432539102b0000e100814e28d1bb42500d0004493701ed38405c2081e7315,
0x121b23413e01c4051020ce3800814080001be44844e44c45842200907536220c1ec53900112f0052ac18d5d917e00094a44c43b4584043e10743615b84202801b95c95ab2e83225cd2eb2685d30d65c85de18115636315536215436156f59300022a73c3680e122c5e75b802f2801b95c95ab2e83225cd2eb2685d315b2670d65c81e25de1811563631553621543610f45bd2b435d0ac5235cc3235d000022a73c3685b40ab5e60053f92ac00007257e6c207443b2bc62951a2bc00022a94a33836e5b00d65c85de1f01de5cc18115636315536215436100022a73c36822c3ce0e15ab0d65c803406038d5d23c42b55d13c33895ce3c23215cb3c13205c900022a41622c7403e00dd5a50d65c85de39818115636315536215436100022a73c36822c36a0e15930d65c803438d5d20a84185cf3c42b55d13c33895ce3c23215cb3c13205c900022a41622c7403d90dd58252403b4165cd0254bf5d30f44645bd0000720da1b374207422b53439204501106306546649b53458201200251423c3e61001d20008de3d23d03de00800558e01216b1b221519e07e00014e3e114c3e700353c00d00005c0e41e737119f2a908814c53c58c3cc11c3be4944be4c12430874904155cb0c106935d2b45cc0cb05b35f3875c91c607d4924175ce05501b2a238b5d10c30a204836541c0380710d05d513038f0390351e45213954285223e538d0f44645bd21001d0680ce5d25230001bc1b522b06f0aa91433233032e32c1f34455da1190085e40115e00020ca44501e0ad0009144042c918558c30803e02007841903001f04c0ab05318400d0e00d70fc0b30940c30a204836541c0380710d05d500301e5400000c106935d2b45cc0045d00f44645bd21001d0680ce5d25230001bc1b522b06f9141f34173390a703a18453c26b04d1ac1f80863d117900d0e00d70fc0b309400301e5400005320fb58801000091441740840440640c41441d2c83cc04d06404153c4aa3cc36f46e36e0002ca40840640c4142c803b5881e452139542852211a4c351a55d0260690a005b0350c843b1700ea07d5261a7148,
0x15cb2102205d20000e02213a30f45bd3203c15c92382225d30000e021f3a20d65c82bb64952304a02c3245d11f22665d02212202105d22222385d30f45bd0002264150dc44b73f0e02c90123a33a22c900014e14c5206090123a323c3e64712c910800625913b6075140135e00021cb00e1720003dc68c69069d2c960801244043f3a400014e14c52360726609a5d00f43985bd0003dc36a0dc2276060430981302be38f0003dc33447f0a61f15f10033711e70fc0e000003c40c03e4171815f000314c0880940b300003c41d40603e17d4ce07a22e0031090ab04d01026b01e54026a26923900d0005933ab3aa2d00009144134043dc5564cc00c0015ef00a11101c0e53b33170d90b000501f5242ad4cc3db04c0003d09143dc43a43c44244444045344f4493014124cd00d23f4ae3b53ab3aa2d037500337614b5400005781822d50c600c4551e812c27b1981e13b23b13180003d091443a43c4424534122fa0754cc05b0f628035f4ba5c95230000db2270a71f15ed4cb03d02712f32c4ce4cd4cc4cb00094a0741bd5ef11a4c310e2be3971fe0470572bd13038f0a00001f247032c5c73340a40756f95ee2622e61b95c95db0d65c84645de3981811561551540005c76fa36236436636836a0e15ed40635659200540720c00094a1bb59141744c0745ec0123a22c90af00014e3e13dd14a14c0095eb1921310120020970a55b15e92bf00003f1848de2c83e117d5ea04501162f62e62c11801226d0970a50008de14c28a03f1842c817d5e900d1df0b90ec19b1ac16a1f82891183d02f30001863e33e13dd03f1842c95e85730000721091b556f5930004226ab4044081a12bc18d53900112f5d917e00094a43b4044583ce0743c53c51a501c40521b2340cf4080001be44c45844844e4223ec0755ab58c5320070ca00040418559300301e54019557300007223100040442203818456f00301e5401951b556600e5730ca00042240403c1862ca8df3624e021a38136113320a0052ac18d53912f5d936200117e5da0085e40115e000200094a44844e44c43b4584224043cf8de36300c,
0x13c646549a39f3900008de3d10051496104d359304d0101211611ac1f808611c00310914c0880cb11a4c306101b2a23240dc0650635d15230470570e239401e1e60070450113cb3ee0c00922385d32ef31019e06741b5d54211d310002f00040417d0052273d10db1f01f40a75c75b614760f5b802f2801f02e83225cd2eb2685d315b2675d00d65c82e61b95c91ef1ee1ca1c91de5cc00022822a4720e160e03d02718016800094a2f62fc3002fe1b960d01216b1401b21be3090003db3e114e14c00358a16e0ac11a4c32be17032e13038f0c80141a700047043a4831ea70a3303341f25c65891300ac13438f0c811c03900047040441648370a1f34c51a00f11cc00d0004c532800091417c03e0394101822c55010453923250124670f50950244bd4c160c0112790b003b4165cd1ea09b03c4185cf08f0931110e500600858e5013fc2813215cb1e910a06d3205c90e104204a2b55d15b15140135e000202b1421b600500901f04c59200b5a30734145cc60a0780001bb3391f322b0a70dd41249d2ed58a3330450113913900008de3da0080032901494670453c958921246749d1850002923d43d828a00329014760c5da13e0085e40115e000202b1a10c60001bb43a0755a35921675a30fd02804c01f0001bb43c4124493d106f60b30803e0204190305d052300033922b0a70dd5c244860a04d01012116108824e1931862f21620a62f11b308d3940009143d140640a40e03e03941617d5810d70fc00300d00057805c5f04ce3720de00091441441741d41f40640c03a5585800450113c73c64655815b11bd1d35800008de3d10035862a207701a32404a5d152300033922b0db0a55c544b4de11a4c34394384de4dd00094a1bb1f03381f21f43e608408c0b71e452139552211a4c351a1b803204304705705e02249741a5d313a0443083235d01761900393e538c5d25230000db1f032c5c744741147c3340a53c40122c758623c3e61001d20003d63d23d014e14c0053c30f45bd2b53c45d12661f25d00000e02253c20f45bd3893c35ce2102215d20000e02233c10f45bd3213c2,
0x15230007404833e53e55230004827412a22a252300073e48156357252300048073f52157052300073c47f30830852300047e73d49449452300073a47d4c356d52300047c73b49349352300073847b49249252300073647949149152300073447749049052300073247535f35f52300073047335d35d52300072e47138f56352300047072f1e41e452100033232e32c3303343383360d60d65c800021e22422022c22822222a22611a11a4c30001f41ea1ec1f01ee1e81f20f40f45bd0000e00da0dc13013038f0000a60aa0a461b0f45bd38b2a20770615d13233080430325235d00007090e00a51ef61a0f45bd38735f0e75c94c036503f5235d50006fb0e05b75cc0a561911a4c310e13f2bd00007532c0091ea1ec1ee1f20ab6150d65c82bb6495230734145cc02c2b55d10f45bd3c23c13a33a200043b4152260da0e06140d65c82bb26764952301d0171f22665d02212202105d22222385d300041244c2260db5902ee30c60700204501146d46c4a75b13352a75900008de3df3e600554b12c33f5ef4c454b3d925035347b3554841fb10c0c500094a3d140640a40e41443c44044444a41c4531ba30161300c03104213209b0d90b00a710a0054fd00117b00094a43c44044444a1ba2f62fe2f82fa2fc06e1bc4c400d0005932394c442607210900040417c2c160f00d05c14d1101620d210f1b312200301e54000000700e5930fb0410900004043d13d53d93df40640a40e41417c2c94fa00d05c14d0900e00d70fc00301e54000000759310936e1213c70c20504914bb0821b01855cd0f802e4934bc0a82022125cf05511c0cb11a4c306101b2a23240dc0650630453cb3ee0c00922385d32ef31019e06741b5d55b15d15230470570e260f0125140133665e40115e000246561002f0004042273d10050db1f00a75b61f45c749a00d05c0e411009f10f08500301e5400000725930fb3c600040440640a40e41417c4172c83c704d3cf26b13c1ac1f808623907210900d4fa5930e00d70fc00040417c4172c80393c60450113c73c649a3323254220008de3d100514b4650450113c7,
0x16055220003331f35d46045220003311f35d360352200032f1f35d260252200032d1f34cf4cf5220000aa1f13355d16015220003331f15d06005220003311f15cf5ff52200032f1f15ce5fe52200032d1f15cd5fd5220000aa3331ef5cc5fc5220003311ef5cb5fb52200032f1ef5c95fa52200032d1ef5c85f95220000aa3311ed5c75f852200032f1ed5c65f752200032d1ed5c55f65220000aa1eb32f5c45f552200032d1eb5c35f45220000aa32d1e92b82b85d80006090e15c25c75d80000dd74c6085c15c65d800074c0db5c05c55d80006080db41e41e5d70006070e15bf5c45d700074a0db5be5c35d70006060db5bd5c25d60000dd74860441d41d5d50006030e141c41c5d50007460dd6024c04c05d50007460db41b41b5d50006020db5bc5c15d40006000db2682685d30005ff0e14bf4bf5d30000dd7425fe41a41a5d30007420db2382385d30005fe0db2b72b75d20005fd0e138d38d5d20000dd7405fc38c38c5d20007400db2102105d20005fc0db2b62b65d10005fa0e138b38b5d10000dd73f2b52b55d10000dd5fb3243245d100073f0db5fb2672675d00005f90e14194195d00000dd73c5f83233235d000073c0db2662665d00005f80db4c15c04c10005f60e14be4be4c10000dd73b4bd4bd4c10000dd5f75bb5bf4c10005f70db73b5ba5be5cf0005f40e15b95bc5cf0000dd7394184185cf0000dd5f54bc4bc5cf0005f57390db38a38a5ce0005f20e14174175ce0000dd7373893895ce0000dd5f357f5bb5ce0005f30db7373223225cd0005f00e157d5ba5cd0000dd7354164165cd0000dd5f14bb4bb5cd0005f17350db3883885cb0005ee0e14154155cb0000dd7333213215cb0000dd5ef57b5b95cb0005ef0db7331b91b95c90005ec0e13873875c90000dd7313203205c90000dd5ed4ba4ba5c90005ed7310db1de1de5cc0005ea0e12b42b45cc0000dd72f4144145cc0000dd5eb4134135cc0005eb72f0db57a57f52300048e74d57757d52300048c74b57257b52300048a74936536552300048874757057a52300074248549749752300048474356d577,
0x13e13e73d014a14800826b04d01026b23900091403e2c22c42c81834b00124434423a600014e14c5303ff2141920602b61304136090af5da5e01f00000e03dd00614e6562275eb3fa5b802f2803871f02e857d2eb4bf15b41911a1c91ef1ca2834b73df3ff4720014b015f01f2d63fa25426260e01c5ef00f0fd0284175de1ee2b400006f3390a522a4490e15654ef13604c59251a2451dc3464631f124857d2ea5b91f338b18c38d1ab4bf1f55bf5ae1da60e0080025e401102b2b318b11a1c91ef1ca5de1ee2b415b11141900094a0a522a7076d158d0740e11bb4b00125e529a2651f338b2c736b21823c3672784b04885af2e74151001d31e85da0085e40115e000202b1a10d41392351f12b44720012d62175ef00f37a3fa2542623ff3df4b72834175e756535d60e5de13026649404402000006f3390a522a0dc4485fc1304644c10305fc0004483390a522b5f303d0275f34c600c00160d5ff00094a1ba2fe1bc3001b21b40742fc5f200c00132b5f200094a1ba1bc1b21b42f75ff00c1ba1e10001be1ba1bc2fa2fc1b21b40755fe00c01c02813217a0001be4444491ba1bc1b21b46cd06f5fd4940440203230300000a53390dd22b4485fc11a3a23c23a32ba06e57f3c10384c013041b00040d0e02264527465fb00d21644600018618417c17e54b5fa61b07f35d1de05657041b1304ba0000e00aa7106fb5ed5f911a3a23c23a32ba5d73c15f41690003348de1f00e01841ba2fe2c82265f82361f441c11a1c91ef1ca1ee1f02b461b1da60e5de4640003ce5b60aa5cd0e15235da0085e40114990025140163de2be0f410e32d32e3972bd26c00007532e33033233632c0086f90ab2bb2bb6495230000e022d2ba2ba64900036f22d5f761e6490000e022b36f5f661d64900036d22b5f561c64900036b22b5f46186490000e036d2295d861764900036b2295d76166490003692295d66126490000e022736b52261164900036922742a42a5220003371f54294295220003351f54d14d15220003311f54d04d052200032f1f53953955220000aa1f33374284285220003351f35d5,
0x12260001be1ba0751b21bc2fc6e056c00c1331c314315820915d20705300d16d1a05e95e80002cf25f5df40829410d0ff56c4291c721937d2e10050df6050015ef16717e10e4ef6033ec0100070c95775c027d3bd2be0c749426661b0264c30003db4110db73a2288de3dd3e13e33ed14c28a45832e3303340a45c160d0b451d0003ed1be1bc59c60500325c14b00003c68c03e54840553b04d53b35224c24b2240002ca3ce68d6045df4081131bb0009146ab0ab5d21f360311a3a23c22842ba4be0152850660000db3db41122a5f65eb5eb1120003db4111f41e81ea1ee5c056a0ae5f200c0010f51871c256a00a3b41fa1ad0740fa06a0051521970004463db9148de3d03e13e741106e58a60226b0970a543103d02732900d4364341832c232f5af00200094a9148de3d03e13e71bc0742f82fa3002fe1b356a0f552808410501f00c0015ef0fd01c0280200444942661020ce0680350392a221008109604003a56d23856a00094a3db4110a547c70433906f56b03a04052403b4bb13056d53400900c0015ef0f501c1871c252810501f0fd0285f311a3a23c22842ba4be01528506660136049308400094a3db4110a547c70433906f0da56a5f25925ef2192b903d0270740fa1ad1fa0f200094a3db41106f4460742fc58b5280f45c35c55cd4cf0005c71f41ee1e832d5270f40570475d05d40005c71f41ee1e833339811a52752815556a2865de15656b49345d3981305bb00047c36a0da4465f760113042d5bb0245b008414900094a73a7040da4475e50d613a04419011603a1760391af0840bb08c5eb0320570470142a221005e02256d23851a0c70434942664c35ba5e50003db4114470a50db6000f405d0b70003db4111ee1ea1ec1e81f45c05eb11a3a23c22842ba4be0152850240660003db4114470db5f65e501233533420439f16013119200014e3d03e13e70095af0062a652a53c0025140008de3d03e13e73da0085ae26b0a55eb0020972bf00d0002cf4b000712a24d1cc0790cd16d1a00700008de3dd3e13e73d003b3db4104b71d21000120062a453c0025140008de,
0x15bc0181de35d05b0e256a0b602601e5400000215930003db4110db47c2291f43d13e24041ee0a76025b008414900073a22a94a70444758b00336e1211940ed00041903c3d13e203e4062c94d000c3432dc17d0403421980481c36116122191520845b022d5c000517e0df10d0003db4110db22a41994a1f43e76e159d0a77045c070d7114584a227c6050004231be3ed59c42203d2942532fc2272262920004233023ed6e03ee1be4a224a3250602b60922b70675bc0125144656100060135e005f3fa41909a4c10025e401100858602f3ee0003db4110db47c0aa2273cb0124656103ee3cb0d141e5b11be4a224a3250920675bc00658a0605140135e005f3fa4196063605bb0080025e401102f11a2222b71f24c12202864c35eb2212b60003db4110db73a22a22839560d1a93954d04d14ef6033ec0100070c95775c027d3bd2e20430c749426620d4c30003db4110db73a2288de3dd3e13e33e73ed14c28a0ab3cb26756339149426656a51a3920b602661b3cb0dc0650633250922b70062a458a5145af0020602b60675bc02f0003db4110db47c2273d00aa3ee5df40827c3ec0101826050d141e00104905a12d5775c00051970956020602b60675bc60056b00a00702f0d613a04419011603a56d2381760391af0bb08c56a51a3920570142a22100320434942660003db4110db47c2273d00aa0a53cb02205e56d23861b6160000db2270aa1e939261b01b06104303200047f4800aa1ef3910450113cb3ee0c02ef31019e01239061700600853c0025b15140008de3e13e33e70082903250450113923254220008de00829014b39013758b1400450113913900008de3e100800529014961726b2c82020a838a49202e0b52711b008238849005010300600858a5ae5145af00202f0991de35d05b0e20602b60675bc0000db2270a71e96160f40b611205d03203e0200fd15849426605e09c04017d27a56d2380b70003db4110db3395c01f40a70751b56120f40b611205d03203e0200fd1434942660db0a20481981a457041b0b70003db4110db3395c01f40a70751b76115fe22719c,
0x15444af29210d0003024583ed40643d59d06f28015c3f456f5935664080004224112ca3da4041f05391391991345ab4b600121b1a53ec0104085df2800001f000a0003394714460a74584481f344c44e9144224124184113db2e800d2cf05320716d1a025f0463790004124184111863db03f28000c0015ef3602343b93b83b73b600094a4464584113db59c1f05b802f2803871f02b42e857d2eb4bf15b4190000e122754b52b1f12b41e22875c25b05f700022a0e133822d54331f2875c261b1e20007170a40e122d5205eb5ba0003db41122a73b0db4a20450112f03513504230083ff0020b44a25b151402b13e36000022a73a3db41194a4463391bb3cb0051970955284270f50003db41194a4461bb07436004501124a30a1f71f62030060081086090021330fd02003e0320f451a0b611205d54b3cb0181de35d07f05812c1e85430b702649426661b2bb20030029f0bb25622b08a5a312d05a0495775c06014c33600156025b151402b13e00022a73a3db41194a4463391bb59d0754a200d05c0e411009f10f0850031940ed21a17d0403c703338849005010304e38a49202e0b52c95bb01556302a01a10b18961102b13e4a252021e2531a542c09c0a20db57041b61b0c721d4942665de0342b60192b74ce31202d5bc01e54000002159302957a38f5ee0b722b05a0491a71af02205e56d23808a5a300022a3db41194a2290db3397041bb59d0752265c04061e954b13b60700251400659154b0008de0083e63df61111a3a23c22842ba4be2850666014c336039500022a73a3db41144622860217d21a60202957a38f0a004009c05e0f451a0b611205d03203e0200fd13310860900251400600858602b4942660b702656d23861b2bb20030029f0bb25622b13e08a5a312d05a0495775c06014c35d701500073a3db4114463391bb07559d3d12295430ae12c03d0270740fa1ad1fa06a5431b700c3433b40f51871c20950a710a00094a4463db59d43c41107160d4b02f11d62f217700d11009f04e38a49202e0b510f0850333884900501030033c60342b64d00192b74ce10902d,
0x11c41c515918a0001f43ce1f25b52eb00d05c2081451dc11037334a40c10f3701ed38411856916f1da61b1f025c01e5400000000aa47347747b47e4814844881849146ab68c03f1f325400d05320713620e0d837934c3861010b331627f23600047e48448818418603f1f30a71f04ef16f25d2ce40a51a1a71705ed56120e18b41961b26225437a1e95ae33d5dc2cd2a85931f018c38d0f51192e61f441c1825780070ca1c218737e2802eb11a15412618110715512715612854b60e5de4641305c041438f0003390aa74c47144745818533e0f451a1a61c415918a15327f31633e57800702b5b661b41129e4091440003390aa4714881850751bb1f03e633d0f451a1a61c41c51422325a315918a1531a837833d57800702b40f61b31d1d03801a20003390aa4714821850751bb3e01f00a737a1f000c00100f0003390aa4734880751bc1b41b61b81ba2e639a18e24f1ba2765932400070ca0001850751b928009e40942400c45221712c0003390aa4734880751bc1b41b61ba43c1f040a25428016f25d2ce5ae33d3781a833e31627f2361f441c4ef51a1a71705db5e118c38d1ab4bf1f55bf20e18b4192e638761b2351395390015ef2412cf25f25103d0272534230082e83ff0025141193da22722610d47f3195780070ca37d00517e0df1f000f0003390aa4710e122d4474581850742eb0110452f035135053a0ca0001856742e80450112f03514230083ff60542500200c0015ef2343b93b83b73b65b15141195780070ca00094a0e145818559c1f05ef2346050012eb52b4513f825440a16f25d2ce5ae12e2a633d33e31627f2361f441c11900d0000532070e00d73781a80463795df1f00102e80840ef15f31c1d031d2574b843b34b45a22b20030029f52011323713634c3862e05b34ef51a1a71705db5e118c38d1ab4bf1f55bf20e18b41960e61b5b22864be11a1543021813051553035de15630446454b1305c057741438f0003390aa48e4717044b600c34321b2411c31020ce3802191520054070df28002700094a44645844c4223da3ed40643d59d2eb03d353253479478,
0x13142423832e741508825d16f5df43b3e01fc1fd48a4b61135dd0f451a1a61c446318c38d1ab4bf1f55bf0080025e40115742351da60e38424857d40c2ea5b91dc1f338b16615918a15318b41911a1543021813051553035de15630442d57e54b1305c057741438f61b31f0ef33d0003390aa48e4711f40054041f400094a06e9141854134480742e600c00159239a15d2ae5ef14315818820a00094a9141854130740714481f460c0115b10120025143904670008de0083da3d43d80032901f03c536352b15f31c2574b81d031d1391991343625df1f01f441c4ef51a1a71705db5e120e61b0000100722313162e624857d2ea5b92864be18b4191f338b18c38d1ab4bf1f55bf11a1543021813051553035de15630446454b1305c041438f22b29f05a33e5772564b63780003390aa48e47145833d00d05c2081451e731524438528341719f3142423832e74155e749457c57211856916f0f451a1955730005df43b24527e2461dc3bd40d55955a2652942b00052542b55635d95dd4631da60e5de4640080025e401102b53913923517e0015ef00f0003390aa4710e147747b47d47e48148248448c32c3324581840740a52e65655fc4640003390dc0e10a506f2545e401146324857d2ea5b918c38d1ab4bf1f55bf1da0080020160f451a1a61c415918a1532e03b440d2864be31621b2e660e1f441c1c218737e25418b4191f338b11a1543021813051553035de15630442e54b1305c041438f33d33e5772564b62340003390aa48e4714580753785e118b41918c38d1ab4bf1f55bf11a1c91ef1ca5de1ee2b446454b0f451a21f2471c821e11323761b0000aa48e0e14230a431661b31c15f40501c26529a4b50310003390aa47e4810751b925461b23711340815313453b00425460e24857d2ea5b918b4191f338b1ab4bf1f441c3ec1a560401054000000702b31611a1543021813051553035de15630442e54b1305c057741438f1422325a30000aa48e47118407559d1bb33d4ef1a71705db5e118c38d1ab4bf1f55bf20e18b41961b1532eb51a0000aa4710e122d3ce1f23160f41a6,
0x103a15509308f1f00824bb0a84bc08a17f0c15e500f08c0b70f434434521c34605e02256d41a0920bd16c01221519e07e00600852a0994ba0665bb0025144c34bd0003391f40da4700dd8de4050080740a54495b722741140b4153e725400c1871c20001be1bc1b21ba1b858a1f503104200517b02800c0015ef14315800094a07444944a1b21ba58c1f112b18e5920051d902811100094a4050744493dc43a1bb15500c1e812c0586190e20db2801431581880fd18c61b23721e25439149432309a09308f1f00665bb0824bb0a84bc0063c328257f1aa57b0994ba11a3a23c23a32ba0295934133c104b0496054230082e83ff00251411900100f1825780070ca5c15632b51301da1261271281071f45c05770003390aa48e18507515411a1541811551f12b45de15646454b0003623643663684700e11da60e62a48f42d3061e41da34413032135f2b125537b2785845350e90f41ab2cd2a81ae3182183e83c80450111f71f62035b11f517515f5860de27313b6070060081086090025141191330c159317f08a5a300c00100f1825780070ca2801431581880fd1f31075c057761b18b51a1f40003390aa48e1850751ee1e825438913052334551b4912b20ea0000aa0da3ce0a57011ed1ab60e5de4641da21c1ab4945f10000da3340a60a543b3dc3d04151f11f509a3231306140000da43b3dc41573c0e01ab1ab21f2472370001f448e4701851ee1e80a718b08f0931f00665bb0824bb0a84bc0060083c328257f1aa57b0994ba11a3a23c23a32ba01708b1bf18c5933231303c118b4940440205f30025141195780070ca0003393680da4701854480a51f33ff0025144231195780070080ca2e81712370f40c15930690001f448e4701851ee1e81ea1ec0a71ab11a3a23c23a32ba0294133c109a32313018b5f34940440200003393680da4704054483dc0a518c1f12b45e700036847022a73c0e118b6054513f80011820492e652b25415f2b313620744c09308f1f02cf25f2e040d2864be4493701ed4f937334a00658e4f52ce3ac11900d00005c2081451e731524438528341719f,
0x108b04c01f1f31075c05771f400515400900f2e63b34352765932755780070ca0003390aa48e1850a51b72e70c117f08a12b18e2ce0f421f1ab5c05772cd2a85931ae3171714230082e83ff0025141195780070ca1c81660ef0df51d4555ef00f28651a1f41540e22cf0003390aa48e1850a55870712e600c39a4354d54340070ca0001be1851bc1ba3002ce0f421f2471711c81660ef0df6054230082e83ff00251411957800702b0015ef0c117f08a12b18e59359200500928300f1f31075c05770003391f448e4701850740a51e81bb28608b1bf11102804c01f59257800702b00094a1850744491bb06f28300500912b18e16417314e1c15922ce00f13a15f2fd0e735d3202fe48828157b2ff3df2e957f0f43443451714230082e83ff00251411934621e1660ef08b1bf28606d4ba0245bb03c4bc04a3240735780070ca04b5c111a3a23c23a32ba0295934133c128351a1301da1261271281541f31075c05771f40003390aa48e1850a55b72cf00c01c02843544543404c01f00517b2540015ef09d00094a0aa18507444933232c43c22b44644a32e3301f34121ba2ce5700560485fb3f244b3e83c825d2ab3392a52880450111f71f62035b10062591086090025141195780070ca0051d92540015ef15500f5930003390e01850740a544943c22644644444a43a3dc28600c0310421871c20950a710a0001be1bc43c44644a1ba07125400c0015ef03104201a0770555632b53b33171ae2b21c63f244b28257f4913892773fc2552b12435974f435f3210a710a0580e735d32000500925d0480560750b20f82ab33949241815500f09308f1f00a84bc00600858e1aa57b08a17f0c10f434434521c0994ba3460db03f5704c00672545930135e000205f41312a33a0665bb3f04480824bb0de2730dc32457800702f0003391f40da4700dd1850740a54495b72272830f95fd0015f206f5ef09e0d007110501f00094a07444940f3dc4534441ba06f25d5f206f0740f20ce0680350392a238c0605ae10501f0050951f50015ef01c1f101a0770555632b55240090760be0c2490416040,
0x104a3245d45d35d24cf5240090760be0c23f044749041602541a56d0220cc1b427429f00104b18b2ba3a23a33c13c20525c15e500f08c0b712a23e4c34bd2a201411c13c1c04c057003f0c326023f00d33c33b2d10032311951b53ec01009d57344e15461b2861301da1261271281071f45c05770003390aa48e1f34223ed5592e85f21a32525ef00094a0741b21b45936d73002fc3e22e759218e12b2540015ef00094a40543a43c44644a0740712e600517b2540015ef25d15500094a40543a40f43c44444644944a4530743dc2cf6051820490001be3ed03f45907529f3ff4e21bd16004f0003ed3d00092375af0025ae02f0994ba5a506711a6024bd00022c21e2202222240dd42222841141644674060322a18b4081133ec01043b22b35b35c29f0c10f421f24717118b51a2ba3a23a33c13c206905b35d32005049041602e49241808735f3210264c34bd01b5632b504b0ef31f5c11301da1261271281071f45c05771c821e2370003390aa48e0a72862f04a83ff5141f005d08908e00658e3480f60620135e000212e25b2dd0f40b61120610b511305211a0d10001f422c21e2202222246095d25b45b65ba5be5b85c05c422a3ec18b18b51a1f41c821e23761b3020003390aa48e1851540f41350be0761500d33f04480824bb11b4904160f70b207517a0f92ab3390a84bc0e800c01c0282e72ea49241809804339149432309a1bf08b04c01f1f35632b50cb1d53360994ba11a3a23c23a32ba0294133c104b16417314e1c10050092e64230082e83ff00251411951d18e5932ce0015ef00f28651a1540e25c11301da1261271281071f45c05775780070ca2cf0003390aa48e1850a53025ae0994ba06038c2a20390350680ce0674c05700560480710d00665bb0135e000202f05f4130003390dd1850a506f2271b52ea0f421f2471711c81660ef0df0c117f08a12b0003391f448e4704053ed59d0a51e86c30712e601216b1401b20600c00bd09241a56d03a0400960cf11a3a23c23a32ba0294133c101d38c1301da1261271282a20390350681020060081086090025141191bf,
0x100f5d500009d2e80003390e047c1840a51f01f33ec22636a44644945943c44444a43a03f3033605a330356b00f25600033947c1840a51f03342268de36a44645943c44a43a4112c83db31600d19b3d516a3d41183d32f52f012e25b31600094a1841f03341863ec22636a44644945943c44a43a03f18230500d6356342bf0001841868de18214d2c82f006f01f30316912e25b1551d310036a1854a12120122f030530401e5400af6091e52052e800094a1841f03341863ec22636a44644945943c44a43a03f18214c31600d19b2f216a2f13cd11847347400018418603f1823d03d43d82c915500d19b24c16a24b1182241cb01339d15508b30216039f2e800094a1841f03341863ec22636a44644945943c44a03f1821ba14930500d19b24c16a24b1182241cb01339e15508b3021603322e800094a1841f03341863ec22636a44644945943c44a03f1821ba14b2f030312e25b2f000094a1841f03343ec22636a44644945943c44a4121ba3d12c81551555a300094a44943a4053dc1bb30400504951d17b25400132c16900094a1841f03342268de36a44645943c44a2c806e1ba30316912e25b29316460b0001841f03343ec22636a44945943c4123d12c806f2f00450112f03513504233ff0025b151412e25b0003ec0082e808f09309a32349404307808b30205c2e80032311951b53ec01057300009d15461b2861f00665bb0824bb0a84bc0062a305f41358e02f1aa57b0dc3242370994ba11a3a23c23a32ba0525c11305c03c11da1261271281075771f43030003390aa48e1f34223ed2ea5c11304645c057704b2ea0003390aa48e1f34223ed22b30300d3ab3aa2d000018418618255630203a04052403b4bb56d53400c59217316401c0285f310206818b4455ef0050092e640807341306d4ba0245bb04a3241304645c05775d45d35d24cf29f00100b0032311951b53ec01057300009d15461b2860003390aa48e1f34223ed45922b2ea2a203903538c01d0003390dd0a522b44c18b59207b0e600c01c0285f310206801d38c4455ef0052e608a17f0c14080586190cb1d55fa,
0x12a203903517c1eb0674c057005604819827b0665bb0003390dd0a52270080751b918c0675ae5a52a20390350e607b13c1c04c057005604810c0c526023f30208b04c01f18c42a5c057712d05a38f41440809308f1f00665bb0824bb0a84bc00600858e02f1aa57b0dc3242370994ba0030041951b53ec0105730003ee03d0272532fc22722629210d00517e0df6050015ef00a00033922c0dd1840a545822a9142273ed07425b2ea61b24700100721f00900f0135e00020162e807341304b11a3a23c23a32ba3441542865d13c10d117125b5c11301da1261271281071f45c05770003390aa48e1e81ee5d23454945f10af6092f04b03230170590b904d33d0155bb04e4bc33e0334bb31f00358801010457b0184ba06e57f02c3243030040135e00020162e805201e5400000210294130000dd6091840a61f13343ec22934408d1b32f100d00026932732600018491440a03e0392c333e0a61622f250126a00091441040e03e0392c533d39460f00091440403e2c131f04d35224c24b2240002ca2c868d3160033ef1cb3f62f50003ec03c3cf42340403e2c930303a04052403b4bb56d53400900c0015ef01c0285f31020ce06818b2cf00b0245bb06d4ba04a3240003390da0dd0a51ba07422b2ea5df27c2d50c618251d0490001be91443a4591ba0752470055a31b61422611a50000723ec3cf43a4591bb21f0055a30091b61420135e01e52052e82611a530500f2e957f18b5df09d3034c34bd1545f40245bb5f361b28606d4ba03c4bc04a32407341304b11a3a23c23a32ba0523c10d12ea1130f451a21f2475c11301da1261271281071f45c05770003390aa48e1e81ee5d21f025b00c0012d52402752d42d30c62cf25b00094a4223ec44644945943c44a43a44244d4041ba3052540015ef00517b00094a44643c44a1ba06e0742cf32917c03d02717329316410501f28e2fa0e600c00121b26101c0281020ce06800094a4223ec44945944d1ba06f25b51d0011823040492cf01e5402ab3a95fb3f244a57003f0c326023f0af6091e52052131b131612e25b12a23e2f53d61df305,
0x10ba08651404f3840022f53f600e1151790032a90334bb5f04ce00414e5730003cc10457b0294130184ba06e57f02c3240003391f40da0dd1840a51e81ee45891422942341741d3850124444434423a600014e5303843ff00262704f3250008de3ed3e13e73e329038337b50210457b00c00100f45817d04003a2552b10e90f40da0b802256d41a0191940ed35f3210003391f40da0dd0a51e81ee2291f22c90390751b21b41b61ba3e238000d05c0e410f08500018418641440a18017c03b2a900d05c0e402c32419f2a910457b0033785f006e57f18c3514ce25b0184ba0000dd1840a503c18622903e1f337a1f00af4a408f0930008de3dd3d43da3d800337900d0530ab0d70fc00018418641718017c4130393784940430783230170000dd0a52291f341235157003f0c34c002d0000dd0a52291f341c25b2a201411c38c0340000dd0a52291f341618c0b905904d33d0b708c5e55c057712d1522414c34bd33e0035883633510c303f5704c00675ae3465142230cb0e705812c1e835d3200c20be07637c4544904160f80b207540250b4924182432b125537b27835f3211c62b21ae31821828257f49138905507701a10b18900c00100a45707804318c1431581880fd02004425b04b0ef5632b531f53b00460401005f41354014e57300011e3505f13e249432309a09308f1f00665bb0824bb0a84bc00600858e02f1aa57b0dc3242370d10994ba0003391f447022c0dd6091840a60a51e81ee5d371691422737000359f28905907a00003c3dc41303e3e14162c93632a919f00d0000534cc5f04ce0030fb05907a3cc0001849143dc41303e40440640840c41441d4173510120020970a53c753358602f0665bb05f41311c0142a238c0601314a60000dd1840a591422714c0036691f340440640a40e40840c4143e03460f452635f3210470142a238c0603460001f44700dd0a51e81ee2270081f01f235056d0220da0f415a03f5704c00675ae41a0920bd0c001216b1401b200600852a0994ba0665bb00251402f0001f40dd0a51e81ee2270081f01f23e13465ae02f0994ba06038c,
0x100201600033947247c0a54104061f107514c0051bd38500600852a0f60e705812c33f0025143790165f10890be07637c50505d08c08415245608e0b207540250c00c00100f1431580fd02004400033947247647a47c0a60a541040640a40e1f13340080751b21b81ba47f38004d28924e0002ca2c03e12c42c269e2f541a56d0220da0f411d0190510463c62f504f38400238038737a15a03f5704c002d3853f605200338602c3240184ba0334bb5f000406e57f01e54000002941311a3a23c23a33c104b0ef37051a2ba5c11301da1261271281071f45c057715416634561b2860003390aa48e1e81ee91441738b0190510463c602941300e41a56d0220da0f40160001f40dd0a51e81ee2291f24171ea0398df38708814c2a900018418641440640a18003b3861d413132506c43004d01031f14b5400060080bd0c00120025140970a50b80f415a03f5704c002d0da02256d41a01905104625b11a3a23c23a33c104b0ef37051a2ba5c11301da1261271281071f45c057716634561b2860940b300d0001544b013c1f81ac0863870e00d70fc0003390aa48e1e81ee9144170088de03938000c2db02c3243422d92d810b01a0770620650633800184ba0d700600853c00251406c0f415a03f3860e01a427b1980480565704c002d3850ba08637a00411a3a23c23a33c104b37051a2ba5c113c0fc5632b51301da1261271281071f45c05770050090df10d3ee0274221b513857300015400100a2e80ef16634561b2860003390aa48e1e81ee9144170088de0392c93870200fd13310860900658a2411525e508c1124c34bd51400c00100f50906e57f3b23b13181ae1ab5da0085e40115e000204449432301737815404605101941a1305de5c057756d0220da61b2860003390aa48e1862294171800080751b61b88de0393e11ed38612126b39061700600853c00251416108800d23f4ad3d200018418640618041c0088de03917e2c93e12903e738038338037a1881581431331086090fd02004449432301737800517e2b010d3ee02742200100a06306509014d05c00d0d70fc00600853c,
0x161a00e05237101502c01810403306e57f04e01731f01e54000002115402941311a3a23c23a32ba3c104b0ef1661c83634ba57b4bb4bc5bb3245c13231301da1261271281071f45c057749404303261b2860003390aa48e1ef3800b905904d33d33e0033f358801000018491441041440640840a40c40e41303e2c02c837138c2a203903517c1ec30e2230450113ca2ee30c5b10345f006e57f00d0530ab10109400351200600813b6070025142ba57b4bb5bb1f22493a33c13a25de04b4624ce00402d4c057005604819834261118900c2db02c3243712da2d92d810b00517e0df10d3ee02742200100f2e80184ba01e5400000070294130003390dd1840a544a4582294234138de00837b00338602c3240334bb3780005f006e57f03438c2a203903517c1eb4ce00402102d4c057005604819827b0184ba0003390dd1840a522941303e0751b937158e1aa0dc0062370d109900837902f09a0820660a80005ec5ee5f05f45f65fa6095f922736304b0ef16634561b2865c11305c011a3a23c23a32ba0213c11da1261271281075771f402f0073630003390aa48e1e81ee3701e737106e57f38602c32400300437b5632b510457b31f01e54000002941301732349438035d3204904164924184c34bd0155bb0184ba0334bb04e4bc5d104f3840020163401eb1ec06b17c0350390050092b010d3ee02742205200100a11d0f452635f3210470142a238c03418c38b11a3a23c23a33c104b0ef37051a2ba5c11301da1261271281071f45c057715416634561b2860003390aa48e1e81ee91436304501108f09336337713712012900600839d1861932f50530ab04d0100b905933d33e5b151401600033947247447c4801840a591441040640840a40e03e2c04161f13e10080751b21b81ba41303937b58e3482b125537b4530f60e705812c2d606207701a10b2da00c00100a38d38551400e00033947247447c4801840a59144104064081f10080751b21b81ba17c1822c900539d00d00023a4323d754519c00018491440807517c1822c91bc1b538d52a0f60e705812c33f05d08c084152456,
0x15b15140000088de0053e728e29023700d16d1a00f107930b2ed0a61620d249f3c900018418600540c40e4102c903918228f1f41f40c20f80cb01e5400000c10f40e90f734849b46604546d46c4a70b500094a1f41841ee3ed44645943c44044a44845344f5b45b65ba5be5b89143dd29228a68c0053e621e1f46040102585e007e12700251439008f0930c20f80cb01e5400000c10f40b61121da0b500094a1f41841ee3ed00844645943c44044a44845344f5b45b65ba5be5c09143dd8de00312800338b0540d50311660a91174ce0c55f215e10c0ae00c5ef0cf0960d00712cf1285244040494224083ec01053b31254000000100094a1843ed44645943c44044a44845344f9143dd68c3e640a40e40603e1f437908905d08e0005ba5be5c03dd8de0031f11da4b02f428a19411517900d0000d80511010940001849143e603e41941d17c03916600520a1330711440000724484533dd3e60741bb12801221519e00014e14c14a52b12707a05900300438b3710b70550cb2430c21c60f807831f01e5400000c10f40b61120980b50001f41841ee5b45b65ba5be5b85bc5c05c45c39143dc12601216c0bd09221507e00658e1aa0dc1315ca5ae09906706615b0080020115b151402f0005ec5fa5f85ee5f66035ff00822710701200251416c21507e0670c00bd0920062a305f41358e02f1aa57b0dc3242370d10994ba11a3a23c23a32ba3861540586190e241a56d02205e4c057003f0db3c104b0ef16621e37038061b2865c11301da1261271281071f45c05770003390aa48e33f00600810860951404f38400213358600e1e800c33f2172d63af12c1880fd02004449432301738500517e2b010d3ee02742200100f37b0524b033e33d0155bb00d0d805101910109400338b02c3240334bb04e4bc4ce00402d0184ba01e5400000210294130003390dd6091840a543c4585ff60322938611009f38600018441440640a40e18603b38b00d0530ab0d805110109400018441941d18617c4130393855e000200e0133032e800042340403c03e2c93ec37b30304f3841090135e000237b01a,
0x10141811305de41e0520002293ec4224831f41ee1f20a51e200d0005785f03720d70fc00091403e17c18203940c4171ca2ef0530ab0881611211601bd0f10791b12136090af07a0590004104061861840392c914e0094131c90900bc6070023622cc25a0ed1942e83ec14d05c00d0d805101941a56d02205e1010944ce23102d4c057003f0db2f10000155bb0184ba02c32456f5935660100214080294130000dd2294220a51e918111a1c91ef1ca24849057d5de1ee2b454b00022a7340e115633f5431e22875c211a1c91815681ca2b45de15656754b13041600022a0da7352855ba0241304640000dc73b44722b28403338813041611a3a23c22842ba4be28500022640b73522a5f639e4b026926a0002c891403e18339d04d0100b905933d24d0f10033f30700002c891441341003e2c040e5552f200d2164464f21d514112a00018418641040603f2f14b02f11d62f217700e2ef57800008814c0700032aa21e0008df91441041340640e40a03e38d31f14b54000004d01000e0b905933d33e5780008df91441041340e40a03e03921e11a3a23c22842ba01732328560a1304be60142008403726649403e02007802f0008df1f30a747c33944841212837021e5b16040105da5e40115e00cb01e5400000c10f40b61123800025140060081281260b500094a1f41841ee3ed00844645943c44044a44845344f5b45b65ba5be5b85bc5c05c45c39148de38652a0f605d0005b65c014e14c0051f138031006506330e2232371f43710b72431c631f14b5400530ab07800331238b0550c20f80000001840085ba5be5b85bc5c05c45c39148de0053e740603e1f33700a61620d22022c82ef0f10795ae4653700000081868de0053e740640440a40e4104142c90391821843df3e13102711b01221b308d26b1211610883105140001840081868de0053e740640440a40e4104142c90391823df3e114a3704fa1b018520221201261052a0790f12ef0020001841868de14c00540640440a40e4104142c90391823df14a17c31000d16d1a000018418618217c5542ef2ef310127002390045011,
0x14c600f3aa1e000022903e2c90aa3390a70db0751ba1bc3002fe2fc2f62d60032a902c26756302a01a10b2da0333884900a107637c5033780ad0000342b663f4fd4ce00402102d5bc0185f95de0481981a405812c2d600c00100f1ba19c1e00174c100022903e2c90aa3390a70db0751ba1bc3002fe2fc2f62f83aa1305c05770c96033ec01002141438f0ac1343aa2315de0002293ed3ce4040ab3a61305c05770c91c841438f0ac1590000e00ab1ef23116e23127d20d4c34bd2eb0ac38f4141305de2102a21b83a60002293ed3ce4040ab1f21ee3aa00510e1d90df10d3ee0274224083ec01000100a0211a90c95775c013041438f0ac16e2311a739f5de0002293ed3ce4040ab1f21ee5c63a61712e80135e000212e2a30c95775c04ef1a70c749426613041438f0ac2eb0000e03ce0ab1f21ee5c61f439f00c1a12402752d42d30001be3ce1bc57f36c2d52485a30c60001be40443a0753615770c91714ef0c74945e60732e55d65c01305de41438f0ac2eb10e2b400a0210002293ed3ce4040ab1f21ee1e843b2312bc0092480015ef23128702700094a3ce40443b0742b403d18d47724f2f82f72f60003023ce4046c328700c2402752d42d30001be1bc1ba57f24818d2bc0091a159200094a3ce40407443b1bb23101221316b14030f36100a3bf1b82a238c03416e0ac38f4141a90c95775c110e4ef1ed0334bb45931b49138951631a49041613f0c74943230171ef0ec1783021c91ca06e57f1be1b10790f12ef0155bb1305de41e05230304f3843120135e000200e14b5400000ad02100022903e2c917c1820394060091ee21f0093055e500a0210374c34bd02003e07805a20f11e5775c105205807f35d32001a02a08a0a01ae16549138961b18c0354c538f4140d65d45d24cf5d35d54281ee2a238c0343914943235632b51305de4c10170002291844043ec3cf4224123dc4160aa1ef0f452638f41435f3210f70620bc60700212e2592ca36c2e801b5632b50b502e4924181305de41e05261b1e251a0002291843ec3cf4223dc4830aa1ee1f21ee11d0bf5775c10f4057047,
0x138400200809308f38302f0d141e0602b60675bc0922b709a4c139211e20f5775c061b0392a22100000db22771670a4220aa2bb41e05214e5730002803b41305de2bb04951d0c62481521c300c00100a0211e129029119c2251e03571fb0000751ba1bc2fd2293ab01715d1053ab3b15400005784c11305de2bb04951d0c62481521c300c00100a0211e129029119c2251e03571fb0000751ba1bc2fd22903e3b453b00422431f00091454803e2c13b112d05a33f61b0374c33af5de3e048a55801558b1fc1fd08a5b00245bb1494bd00007594a45843b4472290dd2bb6152bb32d32e39726c0000750e032c3323366f932e3300ab3af6152bb1fe22832d1fc32e1fd08a0c62482315de26c3e10342b661b3af03903517c1eb00c1e129029119c2251fb3b15785b004b41e22d04951d00100a0215c02a22100000751ba1bc2fd22903e3002c00db3ab2ef00039d4ce00402d5bc0181de35d07f05812c2172f23ab1b80c803517c1eb2a22100174c10155ba4c30370841521c304e38a49208007540250a00c1e129029119c2251fb3b15785b004b41e22d04951d00100a0215c00000751ba1bc2fd22903e3002c00db0a73af5ae2504791ce55115e1fb0fa3da0135e00020911f924f3af0001be0751ba1bc1b41b22ff3b304d0103aa6386376361e000d4361832c232f0009141840751ba1bc2c03001b33b104f38400209129356c3b15fe0001be0751ba1bc1b42ff2fc1b23af04d01043263c63b19c32600d4d64d518423a4ce00402102d5bc0181de35d07f05812c3af00022903e0db0751bc3390a72c03001b53b23903c83e847d54a12700251407e15e48400600858e0915485462504780c44820002ff0082fb3b10702ef23b0155ba4c30370841521c30033850ad0192b70004ce00402102d5bc0185f95de04819827b05812c21700c00100f1e129029119c2251e03571fb0174c100022903e2c90aa3390a70db0751ba1bc3002fd3ab00d0001832c232f6395ff2b900a0009141842c91ba1bc3002f73aa35d1de0184ce00402d5bc00d0000ad18423a43202107f05812c3af00c0011ba,
0x11f30a73010391561562854640000da0e122211a3a23c23a32ba0193c10251170a941a56d22022213029100006f3391f30a73010392260e035702001f04c03e0783782902a22101991392ac18d13414b5400005780231b40d804605122056d23849426600006f3391f30a73010390db2910350e607b4c500006f3391f330148340447041629011a3a23c23a32ba0343c101d38c2a24c50c106938f4140350e607b3785780231b444f0d804605122100006f3391f30a73010394192260e00dd22232349403e02001711a3a23c23a32ba3c160a07801f04c00006f3391f30a73012260e00dd4122210401170a909c0cc00048533906f3010a71f34182201f50310420950001be1bc1ba1b244644a0711f20050951c20680ce00007244644d0741b517e03d02707b0e60c40d500517b0420310ae18016832b00094a3df44d44a0744161ba1b21b41b912c0460510cc09c04017d21a56d2383780e00fc11c07803e0200fd13312c2d82d92da2db05510b01a02a0052b010d3ee0274224083ec0010f405704706201b3914942665632670dc06506300609308f3920034b73955ba0665ae27b53b00460401005f3fa09a0082ec38309254000057800751a61b1b82a221012d05a5b016717e22d5775c00600675bc04f38400202f0d111a2222b71f22202ba4194c12212b604b41e0002280db03e4585c728000604f3840020d141e00849a4cb05b35d1de09958602f0000db2274041f40a75c73d127b1ba32e00c0002280db1be0751b21b41b61bc1ba12c0665ae0995f904819827b05812c21704f3845ba4c30370841521c361b3af2281fe1ff53b00460401005f3fa09a0080022ec3830d10600675bc0923b405a57354000000702f2801fc1fd08a0c624803903517c1eb00c1e129019c2251e03571fb5b05e322d5c02a221011a2222b71f22202ba4194c12212b604b04951d62855429141e0000752280db1ba1bc2fd32e1710d141e0c95775c00f410e32d35b32e35c23154b2bd55c1bb2bb14e0000750db22771670a56703f3b406201b0f451a0570470c83914942665632670dc06506300604f,
0x10080da38d46708f09301200251416c0c00bd3570000088de3d43e33dd3da38611a3a23c23a32ba0173c160a09a32313026649403e0200e51110780001f34120a73391bb0716d00e03dc34a00600852a1e910a0025143791260321220f50950052ad2cf00f3bd16f2421ed24434a2e014513638d0d237157809d4730001f303e5b400859d6e140640840a40c40e4104141f40a733943c44644a07444069269641848545341334301c0283860322e810d00700c3435ef59200f2200cf09604009c0cc0d009e0710001f31845b400859d6e15b65b85ba5bc5be5c05c41f40a733943c44644a0744404184854535c38de06f3bd0460513850192b702d5bc0174c10001861840392290db3b92e81c111957314e00018642303f3b800d0005780de05c0e416d07010f08d08500091441040a41403b3b70500c249039e0001f322622a0a75f640b3b64c35ba0150260b70001f30db2290a74113b401246561052a0025141851b00065850008de3da0023d400835701246561052a5141851b000604f38400237b19557337400800e3570531221d60794b024d1cc0cd00d1a002c26756301b0552a959300002316d07008d08513000006f94a1f30a73010dc0e00aa44040a40403e03b4103115fd0304c11ea17a03c38a49202e0f85242ad0252b74455ef3610012ac18d11a3a23c23a32ba3c106707e12739008f0935bc1305d45d35d24cf0f91770d237931102357113b6075140135e00021cb3ef00e00006f94a1f30a73010dc0e00aa44040403b5562c93d43da73f22800335701f04c4cc0304c113011a3a23c23a32ba3c160600006f9143010dc0e040455622836a3dc3110032f10b70264c34bd00438b5930c106938f41405501b5632b50cb05b35d3200c20504904160f802e49241800009d0001f30a70380dd29101f04c13602003e12651a26459331160401006106938f41405b35d32005049041602e49241808735f32107d4913890264c34bd01b5632b50233790820660a800600858e1aa0990dc4943233634ba57b4bb4bc5bb32434e2e80135e000202f05f41313035722229100006f339,
0x151a3a104f38436d0000091f506f14e0db3d305229410d51d1a90c95775c041e11a2ba3c13a22223a30301c70c74942664c105f0135e01e52052e857a13037c41438f0ac16e0d42480015ef19a10e51a0001f506f3ec3011ba3a13474af47a1d31000122f00973d303d0272fc22722629210d51d1a90c95775c026335d1de0184ce02d5bc2ef39d3030520700155ba00301e54056438f0ac16e0d42480135e00043b900000713d2ce0015ef59219a10e11a2ba3c13a22223a30301c70c74942664c10d104f38441e13037c4bd4c320d2e13d451a0000091f506f14e30036d27a2af48336d0c00123d30033b93c031e56d23800c1c31a43824852a71272f039d30304f38400405241e11a2ba3c13a22223a30304c105f57a01e54000000713d2ce5640135e01c70c74942663a14a348003d54d3da22722610d51d1a90c95775c047f31951c41257041b13037c41438f0ac16e0d424850d5ef59219a37e51a21937d0000091f506f14e3004473d45ba0150702ef39d3b800000705241e0a54c320d2e13194804a33330000ab0091f50db06f2291842c82ff03b8de1493d341413037c5c05770c96033ec2e838f0ac13453b6040105da0085e401149900251454000057809d1bb00003c8de1f30ab0083c23c237c0002253c13c137c0002233a33a337c0002213a23a237c00021f2ba2ba37c00022d2224c14192220000e137c4b247c03d0274274c94c84c737c45459200094a1bb3d40713003c80af60900202b43e3e734a0d65d45d24cf5d35d538d3c80001f34120a71bb3d40710e06d03c35b403e07c0784280001f34120a733738d49238a03c08007509b1ea37935702b0f50950243c511a3a23c23a32ba0174c13c13c334a0d65d45d24cf5d35d507c03e07849426638d0001f34120a71bb3d40710e06d00083c803708445d4c35ba0000a70db33922b5f73c50370840950f54c35ba06638602f0922b70000a71bb3d40710080db3393dd2273c31ea37934a35702b0f50955e500a09d0374c34bd09b0750800d65d45d24cf5d35d542826402e4924181300001f34120a71bb3d40710e06d0,
0x10db2c703d0272c12c000d0003672c232f5f236b1052c73aa5781bb5660106030c95775c05ef00b0000719140740ab0db1f344d22b1ba2fe30036d28e0b10ce03d02732a00007194a07444d2fe3002f62fc1b536b5f21831845ef00a0009140741ba2fe3002fc18336700c00101c0e50304c143318418300d33c33b2d122f1451dd56326704a03608303d02700b3db48154e0030041955730005781bb1130c95775c00000719141bc0ab0db1f322b1ba2fe3006d02c759215d5903bf1b82a22100d104f3843a141e2ae1c70c749426651d0015ef0df1a90c95775c03d400510e51a00919a36d0000091f523c01223d30d18920b1cd6142e41dd5632b52c736b21840147e06e57f3bb31b49138923c3672783fe3d710457b3ba40b35f3211001d31e83fb3530184ba11a2ba3c13a22223a30731b614205f0135e03a141359234726335d32013037c00510e51a00919a36d3d30000091f50da3d40122f039d2c736b47d4015073bb31b49138923c3675473fe3b03ba40b35f3211001d347a3fb21700c14315818820a1c70c749432301737161410457b0334bb06e57f04e3b154030304f3840040525c15770c91a90df51d2f159300000713d0155bb0184ba34726335d32000536d03d02718d02911a2ba3c13a22223a303c3bc2644924184bc05f0135e03a141324f2f82f72f62bc0092480015ef19a10e16e0ac38f41413037c51a0000091f50da1ba3d318d02941311a2ba3c13a22223a303c3bc2644924184bc02f03d02709124f2f82f72f62bc24802b00216e0ac38f41413037c5c05770c91a90df6052051e50015ef00510e00919a36d51a0000091f514f3a10523ee02710d6052051e51a90c95775c041e11a2ba3c13a22223a30301c70c74942664c113037c41438f0ac16e0d42480015ef19a10e02b51a02f0023a10000091f506f36d1cd61416e0ac38f41405f0135e041337f2e41dd5632b513037c3d351a36d0000091f506f14e3a121a4e01ec5ec19a0342b610e13320915d5903bf1b82a22102af28f0192b711a2ba3c13a22223a30301c70c74942664c10d141e3c031e56d238,
0x10190510463c704e4bc0033b70334bb0f415a0db03f5704c002d3cc10457b02941306e57f37a0fb2f15320000155bb0184ba0001f49140dd4142290a51f01ee2c84171e21273321602a75af12116108800d05c14d0900bc6072141925f006e57f0d70fc0ba08603438c2a21e230304f3840135e023c37a0032f158c0294130000184ba0fb3b70210155bb0334bb00000914e0dd4142290a51ee2c91811273321602a75af12116108800d05c14d0900bc6072141925f006e57f0d70fc0ba08603438c2a21e230323c61a37c37a0032f10000184ba0043b70070155bb0334bb02c16913d3e44142951391f912b11d04f3840bf33f61b02a01a5b01671d90f05632b527f1421b659302911a2ba3c13a22223a304a18132405f0135e041300000907114e0740dd43a34c3234943915632b50f423c1350be0760b011b4904160f70b207509b0e81f24924180e20e737a0171c90032f10000184ba0043b70070155bb0334bb02c32416913d3e441429513911d04f3840bf33f61b07f0585b035e25434c1f912b35d32027f59302911a2ba3c13a22223a32c70015ef16717b1421b605f0135e041300000907114e0740dd43a44a1814943915632b50f451a0b611208c18130337a3230171c90032f10000184ba0043b70070155bb0334bb02c32416913d3e441429513911d04f3840bf33f5b014961b03758b1671d94c34bd59302911a2ba3c13a22223a305f0135e041300000914e0aa0dd43a1ba2fe22a44734c25406d4ba0245bb04a3240000711be1bc0dd1ba22b2c72e600a61414506d4ba0245bb04a32411a2ba3c13a22220291340ac38f4140f45192644924182461dd5632b523127d20d4c34bd3a305f41313037c2c723c00713d0135e004f38413f00000907114e0740ab27f00c0015ef01c0e504c0304c10cf0d00fe0c527f41257041b0385bc0810f30a934c31e56d23836d59013621f00900a04b1f912b4ff38f4c55df1130c95775c01bb0dd1a81b82a221026c0252b711a2ba3c13a222253051e4b95725be4ef21d23137c0c74942665bd3a30d141e0001f40719143cf3ec0740ab1f0,
0x100a0f00420e12942a221056d23805f2e55775c05d761b3cc49038803308508d49238a04e09f0a639149426656326702c04106404d01028a1630460192b72f41d80b33bf23c27f0bc6070af6092f013d39d30304f3840135e005241e02d5bc3b100301e5401093b900002159336d00000907114e0742294043d30f41350f706201b0b502e0c20500001f43df40b47647a4801ee0a73cc01a0360c41690770550d613a04419003911629c03a30112d4280f40570140da11d0bf39105e0220001f40718de3ec0aa47f48348522648f36a1842c83df4154801ba0a529461b02a18f0441752b005f5d75631421b61f912b29400a2e55ba0150702ef0534cc0174c126702c0410643a10342b63030033b805241e1093b90000215934942660001f40718de3cf3ec0740aa0db2294043df3dc17c3bf01b0625f11690008de47f22636a1842c83df3dc4801ba2fe3342b00f40570470142a22105f13010ef53900939149426605e02256d23805507761b02a01a5b00f00360c403d02718d24f2f82f72f63f92480015ef3320735630001f40713ec94a0740aa0db4234045ea3df3dc41173a41573e43b2943c45f10af60900202b23d30d2e84942663e00142a22103010ef2b02945b00f00420e161b03758b06a0745924c30000713ec94a0740aa0db4233df41173a41573e22a1bb33204d01032832700d39d3323b154000053200091441703e03b2c817c2c63a11ac2300d704d01032642600091441703e03b2c82c617f33237110457b06e57f04e4bc3b15401c90032f15930290000184ba0043b700713d0155bb0334bb6140173234943915632b527f33211a2ba3c13a22223a307334c05f0135e041313037c00000907114e0740da36d00d39d0d805101941a56d02205e10109402d4c057003f0db0f452635f3210470142a238c03437a18619324e04d01033d04e4bc33e3b15401e223c2dd17f18161b0a008a5b000a30638f41427f0032f15930290000184ba0043b700713d0155bb0334bb11a2ba3c13a22223a307361434c05f0135e041313037c00000907114e0740da1ee3320da02256d41a,
0x136d00000907114e07422930d2940350392a221004003a56d23804805657041b1f93aa3040200445ef18e12b08a17f08303601a07705561b0690c10d65d45d24cf5d35d542830d23c04f38400a36a0342b60192b70bc60705322e07a31601053b5400174c10030043b95783b800002105241e36f0135e027f49426638f57a0293d336d0af6093da00000907114e0742294803320f40570470142a221039149426605e02256d23861b3320001f40713ec18694a0740aa0db22918403b4154803df1821f01f230d01223d30d3342041151d80b302d5bc3a525a0ed1630462ef0700192b71be1b10790cd3bf52106101b02a31601053b00402108b3020174c15403d31e52052e80001f40713ec18694a0740aa0db22918403b4154803df1821f01f20a733203d0270c408303601a1ad1fa3aa31601053b0045405783b80000213d31e52052e833205241e3c55ef07406a0840d61482002b80f40b61120263000374c35ba01518f0aa0001f40713ec94a0740aa0db22941573e1ee3df1f01f20a77084113bf0692dd5f15d10003cf0aa47f4703dc1f136f61b02656a0bf11d04f4443d523c3914942664c35ba01552638f57a02935f1b910436f47149c4e32a22103bf5ef00a36a0342b61922140cd0791b12130033b93d627f56d23835d1de0184d00192b71601bd25a2cc31601053b0045405783b800002105241e3d35775c036d00000907114e07422948014d3da61b05b0e202205e0000aa4854721e93d60140470f461b02656a0001f40aa4831ee3db41147c1ea1f21f01e83d50f42462e32450001f41ee3de1ea1f25c53d42540010580e70cb35d1de01801a0770550d65d45d24cf5d35d54280f509560061b3b400007194a1bc0aa0db2294154803db3e04074111f33bf00d0000720fb05c0e40e00d72300ba1922140461630ed25a2cc6070bc09004100000914e41741918403b2c941436a03d0272fb0f30812250fe09e5f25ef36b00007194a07444d44f4531ba2fe3002f62fc2940581b70ee3c836a1850120970a50e70cb0f405704701409804305e02235d1de0184ce5b00731b6142,
0x15a501d1d031d38c1a84103e522236100100f0c106908a0a038f41413037c2100003391f40a71f374032f00d4362c232f0009141841bc30017c1821b33f215600540720c1ec59200f0003390a744c1f30393e10741bb3f05e04e94a058201305f41311a2ba3c13a22220341a80f43e838c3a30001f41ec0dd5b41e81ea1ee7405c622a0092dd5e00020160132dd0005b40091f13e813037c2102a20c804738949107d0ea0000a770a1ed3df00c0013e61bc0001f494a1bc1f21f01e91b21b41b633833c0f40570470c829b1922145d105e09c29d25a2cc6070bc18f3e02a221057041b3914942661480aa01a02a56d23805501b56326704a61b3df23c27f11a2ba3c13a222230d3a30d104f38441e36d33c00000907114e0744153e40d65ce5cd5cf3e80000aa4834854891ee0a71f23323361f43383343e00f45c35c52b80d63e03e40001f40aa4834854891ee0a71f23323363383341f03e80f40570c81765c705e09c29c0001f40aa4834851ee0a71f21f03313e40db0a248e0f45c45c60001f40aa4891ee0a71f21f032f3e04de0d613a04419011603a17603930112d4280550f40570470142a221011d0bf5775c039149426656326704a05e02256d2380001f43ec0aa0db22b41544b0a53df0ff1d111e0009141bc22836c3005d37174223da0ff0aa02a05501b0009141bc22836c4154803000a72da00c2da2d92d80001be1bc1ba1b858f3d500d19b24c16a24b1182241cb0135e02f06070bc0030041d73bf0c433b01d2b60252b70385bc11a2ba3c13a222230d3a30d104f38441e36d08322f2940002ce00133200713d50e03104259216717b05403600000907114e07441544a33c3d52d10001861841825592943292943d300094a07444d44f4531ba2fc0713002fe33b00d33c33b00018618418217c5593d52b92945f25925ef00007194a07444d44f4532fc3001b22fe3d32f00004c253f13d6070bc17200000914e18418269d3de3bf00100c43318418300a0009141bc1b83001ba18333236a0342b60192b70033b931601053b0045405783b800002105241e3d302c267563332,
0x102c3240184ba10457b06e57f24e04d01033d04e4bc33e0334bb3b10071e612a1410155bb1d31001921310120020970a500003918417d0dd22a0092298de14c2c831d1e223c61b3e83915632b50ac38f4140004149140dd0092292c841747f0a65b425b0ac13438f41461b25b00040441c0dd2290a61f32dd2dd5924cd05807f1ae1650750760a10480a20c35704c002d0940b304009c0cc56d41a01905104602003e12605b35d32005049041608735f32107d49138949432301700500934c36100100a02102941308a32f0d614802a2000373583590802950135e00a038d2160881a81931860f423c0b60264c34bd0f73e806938f41406101b5632b50b502e49241800003918417d0dd22a00922914e3dc41269f3d03e00a72d103e02001f06f0af60916907849432301737159d14122f2d10cb05b35d3203133370c205049041625e3380f802e49241811a2ba3c13a22223a30dc3bf31d5d50cc05104606b5754301d41310122bf0970a526d12e3ed06404d3cf0ba1ac1f83b109d1e613c18611c3240003390a71f31ba18403906f74118217d0dd5c769f22a3e02dd09c0401172520bd0c016956d41a01911a2ba3c13a22223a32dd01142112e0060003390a73341ba18406f4185c80dd22a0061f036a2c814c14729000400831d1f002f6263091be0824bb0a84bc0000dd29214729028a0032272dd1275140975335ae0994ba0cb05b35d32031333725e33822f29407e0673570665bb0824bb0135e000202f05f41311a2ba3c13a222202d4c013037c41b5700a20480710d00c30940b300d4d618423a0d70fc4c50c10692a232f51a0350680ce3a344509d5d45d35d24cf0003390aa0a71f31bc30018403906f4701b51a703d0271ad0f21f501c02832a2b95f206f3f25ef1561861c01932f50103b154033d0f833e0c22f10000b70cb10501f02003e12659305b05049041602e49241808735f32107d49138901b09d37958235702f0660824943233634ba57b4bb4bc5bb32434e2e82dd3df1a70b602617011a2ba3c13a20343a32cf5e50374c34bd05807f35d32001a02a5632b53f0291,
0x123137c1b83c031e0008de48344f4850083ce0ab38d11a2ba3c13a22223a345c34241300022843a5eb34c3fa60652237c0080025e401102f0000dc5eb22734213037c41e05241302900042240522931d0460513780005f000337200091418440c41941341703a03e31c54000057853b0041822480c63610001be91443a1ba68c0752dd0fe0c55920051ef00900f0711440000aa3393e641c4534701bb2d10f451a15a0f702e49241806c06101b5632b50db0c30a261b0560000dd4893e641c0aa71025b05a0496052e813e00132c00f42c12d33f61b0a008a5a30001bb4700aa3390751ef0f451a0e908735f3210ea07d49138906c39131c5632b50e205b35d3200c30a261b0565704c013037c5bc1ef3425a84865a929e00022a0aa3391bb70730107171021e11a2ba3c13a222202d3a306700022a3e641c6031ef00c0015ef01c02810206817e17b09e0712cf00094a43c44644a44907445344d1ba1c404d01000743039942f01226d0970a50000398de14c1842c017d2912c81a65e000202f01305f41311a2ba3c13a22221a63a300003918417d0dd22a0091285f209152400904009c0cc1a75ef6130760a14904160750804924180480a20c35704c002d0940b310501f1282cf5e50374c34bd3b900005801a02b36100100a08a0a00d614802a2fe1db2fd07f2ff1650a338d0f40e908735f3210ea07d4913893915632b53d60ac38f41456d41a01905104635d32025b02c32400e5812a412e0184ba49432301721e02104e4bc0334bb12a1410155bb1d302941323c0161ef00003918417d0dd22a0092291a60f41a61c415918a1340004041f41f05b51d31211601bd1610880184ba2bf1d300003918417d0dd22a0092298de1ef4ef1ed31a49041623c45931b49138923137c13f0c74943230171ef30304f3ff00401349902941312a1411c90155bb0000070af6090860ba5af1211610880184ba2a71270022c63e71221b308d0334bb31d00003918417d0dd22a0092298de14c1d313f36f01349938f4140f423c1a61c415918a25b1931864943230172dd0294130940b32d10af609371,
0x11e312707e2d14050b90534cc1a60450111f71f62036095b151401307a05904821e15f2ae15d40211123513961b3c30043f928702700f1a12585e000202b3b101e14b5400000230003010391bb07118422a0030a63393dc40732826004d0102f43d117900d0001010940009140391842c62c818217c41d4051074ba32457b5bb4c057003f0db41a56d02205e0000080aa0a50dd2275f81e940411a2ba3c13a22220173a309a32313037c2664940440200e504c00030107122a3393dc58c0a54124024ef3c216e0ac38f41427d20d4c34bd2312de0824bb31a4902854c10c749432360652237c09a11a2ba3c13a22223a62e80135e00023a300003c8de40422a3ce43a3dc0ab3c30d614802a2000373583590805d10f40b60f70b53c337c60a07c03e12651a26406106938f41405b35d32005049041602e49241808735f32107d4913890264c34bd01b5632b50234943230300e504c1110003011841bb0714123d43dc22b0dd0a73fc2131b16070bc00014e3da3de0093fa2ef05c0e408814c07000018641040641418403b31201216c1401b21a20b107b3c61151790c00bd1a30f30a91664ce3120c50fe1441c414b5400005780230062a452a00251402b0001bb30144d44f4530713da3d040603e0080393f83c609712707e0062a452a0025140ba08607b0b11a25ae02b0001bb30144d0713da3d01840084040393e71c40460513850a911704c01f0030041c42830c510c07b0e63b80000071731640540d50e106506300604f38400200809308f38302b1a52611a20681440711a309611102859200094a1bb44a07443c44944d44f45345906f3f61e926b0970a502b14f0ee4ce0fb3a10230900640410001bb30143c06f18441d3e73e141703e0083df41403b1c41641735921c40304c10385bc01d2b60050092e607357a38f0690c140839f0243c53c013037c2911b53ec0103f829f00100b05a20f61b0bf11e3b800033f0d65d45d24cf5d35d542800091422b3ed0aa1f303f3f056326704a02a01a00022b3390a70db44b3c035d1de06d07f05800022b3390a70db43d39f3c200400739f,
0x123813032035d06c6192624100f641151404f38400201637c0001bb3390a51f13ed0710054153b95780033b800005241e0040074b710860906b0142a221006c03f57041b60011a2ba3c13a22223a32840665ba13037c4bd4c308c0840950f552a38021c0020160001bb3390a51f114c0710053d041105810a1e90e70f60001bb3390a54720711f13d141001a0420e10770620001bb3390a54800711f13df40d26756307701a0dc11a2ba3c13a22220174c13a34de0620420e10650633830b800600853c06b51404f38400202b06c03f57041b00500901f04c59200f0490b411d0f40570470142a221003204305e02256d2380200444942660001bb1f43390a55d34591f24120db40c2741b430208b00018641918441303f40a00d39d53d4aa5f00041a00700150a609f04e31c06e0190343b80000520009145fd5ff6093d75f25f45f618441322940901715d20911a2ba3c13a22223a303000030106f5f958d22644831702002811103e0980001bb47f33906f0a71f13dc2d14c35ba06602605d5ae0994cb0602b60675bc13037c0135e000205f3420008de0dc6640a71f12272211ab3e806938f41408905049041605d0264c34bd08e02e4924180008de0a71f12900dd1f01f03570000082903d48de3da3d81ab00500900f3171ae1652210f451a0e908735f3210ea34907d4913893915632b50e205b35d32061b1ab01e14b54000002304c5da0085e401149900251449432301711a2ba3c13a22223a328257f13037c2d12e80000aa8de3013390740391843e74120082903d758758958b58e6d222a3f900500900f3f937a13037c00400001f0200440000aa91433907418403e6d03ce3d758758958b58e6d20da22947f0a51ab0f451a0b608c0840954c34bd1ab3492b21ae3174913890320430b50b207509b49241813037c0000aa3393ce3d758758958b58e6d20da47f0a51f20713f93250602b60922b711a2ba3c13a22223b90000073a304f3840020008de0391843e73ed29022a0db2d140539d1151792600b30942d10000aa4709141bb3390391842c64533e628704d01063263100d,
0x122644b4152225a52220003e00dd22a7404162ba4fe2223c13a23a32ba0009145f65ee03e5f022a3d503b3354ff37c0002283cf72f43b3345f637c00022b36f30f5d837c00036d22930552237c00022736b11a11a2ba3c13a22223a300022a22622813013037c0000da0dc2b20d104f38441e36d11a2ba3c13a222230d3a300014e22a0740710092b104d01007a0b90591ac08633e0032aa38b3b15400005780009143dc41341703e40640e41440a1593710bb08c05d1b11be4c34bd0aa0770620bc6075632b50ee14f0a72962b134849c43d35f3210d315011b03b4bb2292b23493e93a001233414030f4913890f917a0e803c4bc04c03d02706f10501f28e2fa0e632900c27023c01c0281020682cf17e3610013b13030043050245bb03006d4ba04a3242e957f01d38c2a201406b3a53665e401149921f00900a1c507341304b11a2ba3c13a22223445c15773a309a32301e54000000759314617f38f41413037c2664945f10af6090d65d05ce5cd5cf5d13450bf61b13f18a1593e811d04f3ff0020163352040001f13e70090a64112043355140008de3e714d4101922145140164100000aa0a61f10040dd3e73e13a53710740f21f50aa0770620bc6075632b53545a427728157b0d31500d92292b23493e94e54913891230b208e4a04e849241804c3b14d00a903d02706f10501f2fb32a00c27051a01c1f10303234945f10af6090cf09652403b4bb3dd11702541a56d0220b82cf0245bb06d04a32421f00901349904b36100100a07341311a2ba3c13a22223445c15773a30994ba00425a3a501233420413119201e54000000759314617f38f4141470e70f65af35d3200d65d05ce5cd5cf5d13450bf61b0db34d1593e811d04f3ff00600853c0020160000aa0a61f10040dd3e73e114c41053c06b0142a221006c03f57041b00014e0a51f114c0030db2622c938b0180333884900be0760b02790891b018504e38a4920b207509b1ea08e2022120030043b95783b800000705241e11a2ba3c13a22223a306d10a1e90991de0420e156340d0650633251d41310124656100b802256d,
0x12915ea5ec5f05f45f65fa2292c21f20013c83682c612700241007e06c2c207406a5ef58b00a0374c35ba0150702ef01a02a56326702c0410643a10033b90d65d05ce5cd5cf5d122916549132206e5f00040342b600d39d40a0000192b753200701601713009a4c161b41257041b0430984942660001f122a0740715cd0032c817c17e3dc0db41700d0ad05322e07a09308f3902040174c10e00d72300461630ed0bd16c12707e0192b70033b800005241e0040070860ba03413006053c00241000e2b64170001f122a0740713e70032c93ff38b0540360ee1b70d31510760a14902850f91960750804924180033b80004083ec5423d22e80041c43c82540015ef0824bb3be58c20407e2e608a0585e500a0374c34bd01a55d23634d2df0665bb0c81c505f4130a038f41407f1db35f32116549138902a5632b561b26321c58635d32001406b2a238c2b206053c0024101303ff00700e0001f122a0740713e70032c90da4171c43c82540015ef0585e500a03701a55d2df0c81c52585e00a007f1db16502a3682c63be38f41435f3214913894c34bd5632b523634d61b0142a22ba0860ba26321c35d32006b53c30a24a39012700241058600e20407e0032f158c0294130000184ba0043b70210155bb0334bb02c3242b20001f122a0740713e70032c90da2293ff12700251416c0bd0ed1630460192b707e00600837c0900791151d80b300d05c0e416d1a007002d5bc04d01006404102c1cc24d0cd0150030043b93b15405783b800000705241e13034a0008de22a5f60085fa0db3c12372ed30b0630650008de0083de3da3e700537c0650633250922b70dc00600853c0020602b65140675bc0008de0085fa0db22734a34a37c0006d04120711bb3dc0a73391f331131137c0000dc94a4400a706f3010aa40403e4101f303b40a3af3af37c00033632c3323300ab32e0756f923123137c0000ab1ef3a35f937c0000aa5ed6fb7103a25f837c0001f03341848de2fe2261ba2c834961a37c0000a57091ef34861937c0000a55b75cc6fb34561437c0000da22641543b2c92c937c0000dc73f,
0x10ff00729918f5d51695f40623be5f52a221056326704a0360835f200b28c0d315111b0d92795060b000022b4141842282260db8de2c841640b0aa0743df3d54400713c80dd03961b01b0ff07237714500036c4142284834160aa1bc3004805c53be0033a10342b63b900053202100003e03c0db2c817c2c622934d33b01d2b60252b70385bc2b22b55b03645920830c403600007494a3df07173f33830044a32704d4d33990120020970a50002ca1842c08de2c814c2c200529117d3260120020970a542f00d3273260de2940005322690070008de41414c2912c82c33280d61391ff00032c32e33033233440443a6f92c233b01d2b60252b70385bc13002c0e10420830540c40362220dc2672b22b50003df94a73f0740714152be4142b25c05770c91712e838f0ac2eb4d15da13f0085e40115e00025d52be0008de1f10ab2360120022f00970a542f38302f0d141e0602b60675bc0922b700d05c21c32604d0100642360900413b15400000233ac0de0e40001f10710db2273df0a541433930103b2541510d32a93280de0e43993830922b70124656105ae0602b60675bc0060080760be08949038808235760006a0740cd1cc2622f000026a02304f38400202f0d141e0001f10710db2270a541433930103b2c81842c523604d01032832700091403e2c62c82c018121c33b00a00701603504004840d0830540c403601a0d65d019011629c0aa0770620001f10740713df4803340a571170b70d4152045bb2b234a06637c0dc0008de0083e70052275fa1c45880103543fd2550ee1b73d84001ae05403600301e5400000041c43c82540015ef3be2e608a0585e500a0374c34bd01a55d2362df30a24a0c806b2a238c06053c1c52585e00a038f41421c58607f35d3201db35f32116549138902a5632b55f15d131a2de3682c649028549432309a1302c24134ba4bb4bc5bb3242b241734d0971e35323ff09308f39020401244141021519e07e0070160001f122a0740713e700341263304d01033d04e33e0030043b703302c60f02900d39d2f10000150181e30975320210008de2c814b,
0x12f41d80b334d40a0000192b75320174c100402102d5bc0000db2292c003b2c82c62c93b70210155bb0334bb02c32400022918403b0dd26a01a10b2db3481812c913005f0135e00023621090002e83ec61b0a038f4142311ff2281fe1fd1fc56601021140827c27623251d04905a26a08a2f500100f4132b200022a1ba3390750da37760401005f1300293612dd2112480c600022a1ba1be0755ea43a2f52eb10e05f1300294131bb5df0a43e31ff2312281fe1fd1fc0ac2690a038f41400022a3390750dd7166f926a12d33f61b0003397160a60aa2692b25c022d41430600043b45836f23938628c1510760be1034902850ed19401941a56d3d635d3200f451a52638f41435f32104706b0142a238c03439118c06f0e501c02004449432301761b02a01a5633a62e85b00f02b52b23b90005783812b45da2a65e401149900251414b27204203120c1eb41c0ab0532f501023926a2691930033773f51c000500933039d00c0014ca00a4331841830009141bc3008de41600803e2ff1833da07434634639a61b02a5633c315b3634ba57b52934e2e85143572231ab0824bb0a84bc0ff57638c29901a5b000a0f02b553b60405f34c27259521659844759b3a93134f325e44a59e1720dc3242b22b606013039d2f501023926a2691930033773f51c00009141bc3008de41600803e1833da43a1b944b44d22a22838161b3c00d65d45d24cf5d35d54280430784195f503445f20c1eb39156326704a0420314172a221038145856d2384942662b22c700159200b0009141bc3008de4164123e00741b907122b41c06b0c861b0390f419d1571bc1d00dd0ff51a00a0009141bc3004163e01b944d36c2284830aa1ee1f24190810963c80001be1bc44f44944d1ba06f38d5da0085e40115e038d27f0020008de07407148344f4850ab41761b0370bb0390dd00041641148347c0aa33740d00c01c0281020ce0680001be1bc1ba1b244944d06f3c859207b0e600c0015ef00b01c0280304c11020ce06801d2b60053c85242ad0252b700022b4141842282260db8de2c841640b0aa0743df3d54403ff,
0x105a2692280001f40aa1ed73e0a694a43a1ba07534d21f1d904f38400202b01320505a26943851a0000090aa1ed0a694a43a1bb32d38d0015ef2cf00094a44643c44a44d44f4490741ba3222b22664940c72b55631dd0005c35c40ab23107a0af6094e74e63e94092b62b732249107d0ea22e0530174c139d2ef0a609f04e38a49202e0f70700155ba4c302611261b0140470f451a2a22100030043b95783b800002105241e2b22310000091ee1f21e81f01ea2290aa2e50021811e238703438c2a201404761b07d0ea0f451a4913890032f15930294130000184ba0043b70210155bb0334bb02c3240000091ee1f21e81f01ea2290aa0dd2314e15e00005132055b004a3242b241e2050f010b3d50012c51570001f41ed94a73e0751ba3382285b004b04951d0f010b3d50012c515700094a6091f473e0753381ba1ed2050f427e2460001f41ee1f21e81f05c51fe4ef1362451dd3a32360c70008de41347f1f44800ab1fd4ef1360174c123c2bd2283971fe2360c72f513e2762321392e54942662a221056d2385775c038f57a04f38456326702c36a5da0085e40115e000200e0342b60192b70030043b90ad3b800031d0212b24130291fc1fd0002262290753cf3391e558932d35b35c2950135e01e520526c1461b823123c05a24703517c34104017d2dc24800100f13e0c608a00091407533940547f41748341948548f4700093ec4806f82e50f40570c83df3e82e839105e09c0c106926900033940547f48348548f4701f43ec48071670a70c0aa23108a36100100f34d2e50002262290753cf3394041fd53b0043160103b831d5400005320210002292c84051fc5da3bf0620085e40114990022f00160f451a0570c82a22103df03517c3410342b639149426605e09c04017d2dc0192b756d23805501b26905a04927c05241e2f556326702c0410642c931f2311ff2281fe1fd1fc39d1cb3ef00301e5401093b90000215930291303770731422321390000753cf3396f92265ea34d02a01a10b3d51ba3ab26905a04951d00100f0000753391ba2290aa4801bc2f504d01028a163046,
0x134256326702c04101b0623bf39d0642c93b15400033b957830300401320502957a38f0693e83b80000070521300d141e61b13f0bf11d04f3840020165775c00000091f122a0db31807a0af6094e443e3e73351b938822e0530174c139d2ef08d0850700150032aa39e5ba4c30260b63b95783b800002105241e13034d01320532135f0870e928549005013561b31805738723134b27e3420000091ee1f21e81f038100218100e1e223c02102c32403438c13005f0132054132b22102a20140000091ee1f05c622a0a531809e0710052c700c17e0093184720013e62c419d39c38107341306d4ba0245bb04a32401d38c2a252638f41435f3210384c057003f15a61b0260b64c34bd51a00b2e957f3220000091f21f00aa1eb22b38738400202b04f21f17b0132052ea2b224761b35b00100f05a2690000090aa22b43a43c44644a0a644d45333938138f57a0730a008a2472844c30260b639f3c052500b2811b935f0870e903b38849005013501d2b60252b704b41e51a61b0140572a22102b20000090aa1eb22b0dc3220051d91b61420132053f632235b00100b0304c101d2b60252b70385bc04b41e00000922b0db44643c44a43a2472112480c62475a30000091be45943a07535b38f3340a008a0003cf0a733922843b2e50a008a2c538f33424721151d00100b04904b41e13e35c13034d01320538949107d0ea61b0140472a221035b0f42e52314ef1fe23c0000091ee1f21e81f01ea3423fa00202b0f50950e10420050093f60385bc04b41e32200b28439f3c034223c4c302611238949107d0ea38a49202e0f701d2b60252b70304c10000091ed0db0a722b07435c32d4380090012c515700b0001f41ed5f95fd5ff73b0dc5f422b07433834205f3420003cf0dc22734d1f50e809b03c09528400538d02503001d0005f95fd5ff73b0dc5f40741ba0721be1bc1b822b32d00c0015ef1572ea1020682cf06d4ba04a32417e0245bb01d38c2a20140475341d956d0220da61b34d51a2b532d02e0f749241800b07313005f0132054132b20000090aa1ed2280da35b2472112480010c6,
0x103906f1ba22b2c83011c90bb08c05d1b12134c34bd1473450f61601bd06c4110693e82f05930000723180530ab6090af36f00201607c0d613a0445ce5cd5cf5d13813914943230303015632b524539a34438f4142ac23c00b2ea2b227501320527200000903906f1ba22b0a53a61d323c13f0ac0000094044700ab39a2d403b4bb03c4bc0245bb17329316404b5c15773a62ac51a00b2ea2b227527230304f38400200e31801e4a91cb01320534439a00000903906f1ba22b4490a50aa3010d65cc5c95c85cb38124511d0bf3011d112d0000091e80a53380aa3ec42248f3a66090022f009139d01e5400000723185933440af06f2d403b4bb03c4bc0245bb3a62ac51a00b01f2ea2b227501320527200000903906f1ba22b4490a50aa2c839a0d65d05ce5cd5cf5d138139a24534c0863970b905904c00000903906f0dd22b1e86d10a53380aa2c83013a639d01e5402f05933440000723186070020a30bc18f3480d65cc5c95c85cb0000090390a53380aa2c83361ef39a3b800040856631f4c234404d3cf1ac1f80000392c82c669f39738c2a20390dd01d0e607b00006f0dd22b0a530133741634c04d1cc24d0002ca2c82c02c66983291fe23c3a314513f1dd0000094144801e80ab2d503d02710501f54c17a0e847b15011b3292d300094a06f0741ba4404444463002fe4492d403d0271ad0f21f500101c02832a2b95f25ef10501f00094a06f0741ba4463002fe4491b22d30d65d45d24cf5d35d54280003380aa1f324500c0015ef1bc26f26e2ea61b02e0b549241853400956d3d623121d24535d3202b20001f494a0741ba0da22b1e92ac38d0015ef00a2720252b70304c101d2b613005f34c3723b90000723185933440003cf03906f1ba0db2755925e227218d2ac00c5002d53442402752d42d30d400003906f43b3722320d436100100a07231834400003906f0752725780723182a800d4f12723a83a71e614b0000394053444f825e37241f00400003903d3185c15770bf11d61b3445930290693e838f4145d113f04f38400201613005f0132054132b23180000091f122a,
0x140406e1ba0dd22b0d10f423c52635f3210ea07d49138906101b5632b50e205b35d32061b39a18c3422905b01250e607b59200a2722a238c03438f4143c61282b23b930305213004b21f1d90132053720d104f38400202b1c927501e54000007231859334400000903906f1ee1562450f40e908735f3210ea07d4913893e806906101b5632b50e205b35d32061b1ee23c21f1d904f38400202b0132053725775c139a34438f4142b241e59200a0723182721c900000903906f6082753e611d0bf24505a12d0001f494a1bb3ec45848f0aa0a51ee5f23301831a723b3325ef00a2721561ee01e5400000723181812a232f2450f423c0e908735f3210ea07d49138906101b5632b50e205b35d32061b39a38f41418c3421285933440184ba13034505f4132b227501320500000903906f1ba1c903e0203c80013f25ef00f27215639d0354c538f4143c607849432301737102c32410457b0334bb06e57f04e4bc2f153200009d0155bb0184ba60f1fc00003906f1ba0dd17c2290a71f33394832c81813234943915632b539a38f41418102c3240171c90155bb0184ba00002159334400200e3010000090390dd1f017c2290a518c10109402d4c057003f0db00d39d0d805101941a56d3d635d3200f423c52635f3210470142a238c03439149432301737102c32410457b0334bb06e57f04e4bc2f15930000210155bb0184ba60f5632b539a38f41418c3c61fc0000090390dd1f017c2290a52c830129316405a20f11e30304f38401e4a91cb2862d403b4bb03c4bc0245bb15660a2450781c90b70264c34bd0cb05b35d32000007231859300200e3010f40e908735f3210ea07d4913893e806906101b5632b561b39a34438f4142b23a62ac23c00b27227501320500000903906f1ba22b3456090022f00910af06f01f2d403b4bb03c4bc0245bb15660a2450783710b70264c34bd22f29439d0cb05b35d3202430c20504904161c60f802e49241831f01e5400000723185930f40e908735f3210ea07d4913893e806906101b5632b561b39a34438f4142b23a62ac23c00b272275013205000009,
0x12382b21c92470000090391ba18c21f03e0985632b04942665f40bc6070af6090022f001639d1f912b33438f0693e800504951d00127004b41e0093031711d120f1285775c00d65d05ce5cd5cf5d11d921451a00a1ee18c13034d0132053b961b11d2b21c901e5400000723185933440000090391ba0aa24706d10a0a700c1bc26f26e00504951d00139b04b41e0091de35d3d656d2380001f494a06e1ba0db22b0aa3381e92142470243c539f3c02e50132050000090db22822b0a733918c00c5115a755358f4ee52c2680d009e0fe15e41033b01d2b60252b708303618c03104204a26760900200e0af19221f5c85c95cb5cc03e03249426656301b06161b11d0385bc13034d01320500504951d00133151a2803b92b21c901e54000059334417038124500900a0723181ee0000090391ba0aa1f01e83381d907c05907a0d617500003933832c32e3303327072c93dc19200c1020ce0b107b0860ba19221401d2b60810f30a91940ed25a2cc0252b700504951d00104b41e13034d0132053b900058c3442b21c900900a0231ee0000090391ba1bc1b82c930114d18c0122cb2f009133b0830360530ab44043f3a40bc32718c01d2b60252b70385bc03104200504951d00104b41e00900a1ee07c0d61d904a26713034d0132053b90000723185933442b22b50000090391ba33832c32e3303321bc70773f2c821f39d01e5402f05933440000076090020a30af1750000090397072c83351d90460513855320a90f30810c50fe09e00c00100a1020ce0b107b0863970b90590000230000391ba44d44f4531bc0711b82c830141318c0460513855933440cc0c303f57041b0000723180780f423c0570470142a22101280bf5775c003204349426605e02256d2380000090390db0a511d38400201604f11d0000095d31f11282cf5e50374c34bd05807f01a02a3772450f423c0e908735f3210ea07d49138906101b5632b50e205b35d32061b39a38f41418c3421283b90005931300d100a0723183441ee05f0132054130000090391ba0dd1c92cf0245bb06d4ba04a32436100107341300094a,
0x133822b06f0a51cb5ef0fd02838d00100b0252b70304c101d2b60001ba22b06f0db1b10f43872282b533139b51a24800100b0c60734132b21b12450000091ba0aa33822b06f0a51f00da11d2a82cd01320559357811d03b4bb03c4bc0245bb1cb5c85c95cb5cc3480303234943915632b52b23812452ac51a00b0000091ba0aa33822b06f0a51f00da0741b11f52d75ef0a714f2501601bd0f20fa1b121360900200e0af06f2d424706d4ba01f01c0280041d900011d00b03b4bb03c4bc0245bb0000091ba3381f222b06f0a51f00dd07432c32e3303327084491841cb00d1df35219b24c16a24b1182241cb01320500321f1051c90000091ba33894a06f43c44607432c32e3303327086d11b803c1861842c930124714f0ee36e1211601bd6070bc0a71f500112f5280cd0793fa00200e1ee0000091ba33894a06f43c44607432c32e3303327081b82fc2c930103b21f0aa0410900d618f00033832c32e3303327082c903b3df1ee37b56f01e00003803c1845482c93ec40418c2d40230910070001ba94a06f44044444607444991511d0a714f0ee1d521633206d4ba1f52d75ef01c02852800b1b121312a23e39d41f2f013d11d5f405f01320541318c0245bb10501f0000091ba33822b06f0a51f00dd07432c32e3303327084491842c81861d916913d18f0bc60706f0af6090000091ba36a1f02267086d11842c814e14c11d1c013c30208b04c53b00431601011d1c906d4ba01c02810501f41f5401b14ea34c2d400b03b4bb03c4bc0245bb0910aa0d60a30020000091ba33822b06f0a50dd07432c32e3303327084491842c818614f18c14f0ee14c0883a10a71f500112f5280cd32901031f06404100301e1090000381ba94a06f43c4460741b82fc2c89145483db30141741440411d0f432241307335c2b13e806938f3344394dd23c2452e561b11d36d30d1b614201320527f00500900a0723181ee00202b13e18c0000090391c93621130c95775c04ef23c21d3a313f0c749426601041700536100133438f39a00900a1ee2a22100252b713034d0132053b900007231859334456d,
0x10aa33822b1601de06d60d2844c302605d51d00127023c00b0cd0793fa35d05b0f61601bd60700200e0bc1ee5cd5ce5cf1482b20000091ba33822b0a71f10dc07170818403b2c918c0d65cc5c95c85cb38121451a2b21cb11d17124500b0a30070a418c0000091ba0aa33822b1f01191195782240001ba0aa33822b0091f091418c33b0230910070001ba94a44d44f4530740712fc91513d0d65cc5c95c85cb2951460a038f33412b18e13d0132055f501d2b60252b70385bc08303604a26756339149426638121451a30d18c1c900454000004f38400200e24b00504951d00104b41e2b21cb17124500900a11d61b2130000091ba0aa33822b1f018491422433438f0a01460ff12b1f933b0003cf1ba1f294a36c0a71bc44d44f4530740712fc91422840530013d3a206d1b70ee1d52164871601bd22a4100d61d933203104212a23e39d2f000013d24734d01320503604a2672245c85c95cb5cc00504951d00104b41e00903e03261b21356339149426638121451a2b21cb11d17124500a0000091ba0aa33822b1f01849142c824b3491750af60913d0c40bc6070000091ba1f02267076d21842c814e14c24730223e12a08b07c21f1c95400002be1d932700a0bc2cb04a2672b20d60a300200000933822b0a70dc07432c32e33033207170773f1849142c814f2240640413290103b10cd0033740000389145482c841441003e21f2844c30370bb06a07400022b0a70dc0713013374111d95c05770bf1282b21cb11d27051a00b1d90000091ba0aa33822b0a521304303238121451a4942662b21cb11d17124500b0000091ba0aa33822b0a51f01d90c62480010734132cf00b0245bb06d4ba04a3240001ba22b06e1bc0dd1cb0f439c2c533139b23c0000093381f294a1f01bd17138106101b5632b52450b502e4924183e806938f4142b21b161b1cb0000091ba0aa33822b06f11d04106421c31f00d1e309701221519e2a74110690aa0770620bc6070022f039d18c1711285632b500301e54000059314617f3e838f4142b20d65d05ce5cd5cf5d100400701611d1b11c90000091ba0aa,
0x141e2b20040211c961b09100230d1bd00100f05a26916011d13034d0132051191280000091ba0aa07121300d0ca39d11009f04e38a49202e0b510f0850333884900501034ce0181de35d3d656d23838139149426605501b5632be0bc2cb00f04106418c0342b60192b702d5bc00e00230d1e511d0030041c93423b800002105241e2b213034d0132051191280000091ba0aa0710a716038106101b5632b52911c92ac51a3e806938f41461b2ea2b21b11601bd00100b1f911d0000091ba0aa22b1280f451a3870f712820f33f06101b5632b50b502e49241829126905a1c92b241e04b0000090aa33922b4581f956f27623235b27c1c957821118251d0490000091ba1be0754591bd1bd00500943b1162570252b71901761d001d2b613a15f0304c10f451a3220470142a22101280bf33f03204349426605e02256d23861b0af11d2b21cb5ef00b0000091ba0aa22b06e07416033b00a01d2b60252b70385bc0830540364de0550910023e404106418c0c303f57041b16011c0142a22100cc02256d2385780033b800011e0041c90000091ba33922b0740710db0a55d39141f31bd04d01028a1630462f41d80b33943a100091441741941d03e03b2c82c618c3e436a00200e00000907407141741918403b2c91602cf00b0243c539f3c01b10001ba33922b0740db0a70af0af38d14a23819126612521004951d00117124534222d5c02b25b000a02113034d0132051191600000091ba0aa33811d2f15930000184ba0031090293b70210155bb0334bb02c32413005f0132054131c900000922a0dd11933b12521014a23820141b0830540360f02be0bc2cb0410642c93b154057800e0033b800005241e2b20041c95b009100230d00500900a02113034d0132050000091ba33822a06e0740dc0af2675632b049426634d5f40bc6070af6092f005c0e404a03608333b01d2b60252b70385bc1d921f54018c2995780030041c93e40023b80000070161d120f1285775c00d65d05ce5cd5cf5d11f901320512b0050c624800107357a38f0693e861b2132b21cb27051a11900900b11d0000091ba,
0x12103e817f08a38f33403204349426605e02256d23836d61b2e530d1b61420132053b80000071735ad1a504f3841f92b100202b59200f11d13e1fd0000090aa0711280d65d05ce5cd5cf5d14df59213e3e600a00702b24551a1fd0000090aa07133811d3e321b2341cb2b241e04b26c3813a32bd22b05a1bd00100b11d12819517113f2250000091ba1fd14f0ee16f26335d3200a72130245bb04a3242e05ef2241bd00100b29304f38400200e31601025c5400005780030041c916404b5c15770c911342b09d39a38f4141bb2d51fe23c3a327d20d4c34bd13f1dd5632b506d4ba2b21b11712250000091ba06f19523b36731601053b0043b81955735401d32360ac38f4143325ef3020003751fd4943230302d400a03b4bb03c4bc0245bb5632b52b21b10001f41ba0ab22b06f91418403b8de0742fe3002240310d50541f50f20740001ba1be06f44644a4154111bc1b23012134ef1360174c113034d01320523c21d3a33420c74942662b21190000090ab22a17111321b2340c95775c117113f2251cb2b241e04b1bd00100b11d0000091ba33806e22b1285df09d56f1130c95775c01c90ca00227f0050091bb4ef23c21d3a313f0c74942662b21cb5ef00b2250000091ba06e07422b11d38d5ef04003a56d2385fc0350392a22102b211912861b0051bd00105a26922400900f11d2130000091ba0aa2252c303d0270540d503101a02a0ae2fb22510c3dd11739d00c0015ef0cf0d00710480a20db57041b08109604009c05e0051e500900f11d21300d57811009f04e38a49202e0b510f0850333884900501030031c94ce00402d5bc0181de35d3d656d23838139149426605501b56326702c1603423b800002105241e2b213034d0132051191280000091ba0aa0a722400236a57800e18c0342b60192b702d5bc0640410033b800007205241e2b213034d0132051190fb1c900000922a41416033b03503904003a04805657041b08305403601a0770550f451a0570470142a221034203204349426605e02256d2385632be0bc2cb04106418c0342b60192b702d5bc00e0033b8000052,
0x10f30a90510460001ba1be0711bc44f4531b830103917d13f35753c0020ba08607b0b104f01d2b65140a31151790c50fe0d00385bc2970a149038803b0b00d900c1320e809b03c38a49208029814203104213f2b22c700112f00b0bc0001ba22b0740710a744a3011842c90393dd33516007b0860ba12912004501134f4683695b15140060bc3ea11d0b104f52400903b3884900a12971280a30252b701d2b62b22c700112f00b0001ba22b0740710a71b83012c90393dd3353da3d81420120025140bc2c83333eb2122020008de3da3d800511d12700251416c0bd0ed19407e0060bc00813e0a329808049238a32d4c12b617b0310421151790c50fe09e0385bc09014d05c00d00002316d1a00f107911d0460510a90f30811f22844c30371af0252b72b22c700112f00b0540360001ba22b0740710a744a3011842c90393353db13f2370bc3c949f0630650008de3d83e73de00513e4c328406a0740371af15c3f400022b0710dc0a73012c903933541111d38803b1510d34900a11743b71d90d613e2b200033822b0710dc32c32e3303320a77079143014142c903b1192844c30371af06a0740cd0791280a317511911d2b200022b0710dc0a77073012c903b33513e3573790bc0008de3dd3d43d83da12803c1960f91770d238a49208029800022b0710db0a73012c903b3353d911d03b1510d31d61223884900a129700022b0710db0a73012c903b3353d511900c1020ce0001ba1be1bc1b81b259104f2e80bc0003ec01318e39a38f4145a21420132050734132b241e04b2611a504f38400500927f00202b59200b17113f13e1fd0000090bc1444106070bc0e10d505459201a02a0710480a20db38139149426605501b56326702c16013034d01320534257041b2b21191f926905a2611a504f38400202b00513e00900f11d1281fd0000090aa13f38f4142b241e04b2611a504f3840020050091283420693e861b43a0d65d05ce5cd5cf5d159213e3e600a00702b24551a1fd0000090aa33811d0640413e418c11c0cc0c303f57041b0031c93030040c10f451a3224130730470142a2,
0x10bc00022b0710db0a71861841822ff3de2c90393dd3373e141017c1bd0450630651f446930b0001861841823de29228a2c90394103da40e40c0051b604501134f36912813712012900611d5b15140bc0008de0063dd3e13da3d81a512700251416c0bd2520f30810252b707e0060bc0e313e00e0d21620a63f212308049238a03c09b0e815e0fe09e0385bc00022b0711bc0db0a79143001841822ff3de2c90393371b319513c2d230e2230450113ca2ee30c5b100600813b60700251407b0b104f03104209e0fe0c52604fc6110ca0bc2730de0540360385bc01d2b62b22c700112f00b5780231950001ba33822b07407132c32e3303320a770744a3011600810f30a91b427404f0b107b13c1c02940de1a505403654000017f0252b70385bc03104202316001d2b62b22c700112f00b0001ba33822b07407132c32e3303320a770744a3011841951280a32970a149038803b1510d308508d29808049238a03c1960f909f0a63a107b0b104f19517501d2b60640410030fb2b21af0374c328406a0740d61d92c700112f00a21f0001ba33822b07407132c32e3303320a77071b89143014145482c803803e1a51280a32970a149038803b0b011b29808049238a03c09b0e800022b0740710db0a73353dd3da1b319500d39d01e5400000d80510a90f30811010940c50fe09e04f0b107b3c634413f0001ba1be0711bc44d44f4531b89143011842c803917f6080ec0b96040105da0bc0085e401100e2054700641df2940000de0030041192c700112f00b02305403617f0001ba33822b07407132c32e3303320a770744a3011842c91600e00fc37807b0b104f17100002301d2b613f0252b70385bc2b22c700112f00b03104207c0d61601920001ba33822b07407132c32e3303320a770744a3011842c903917f3850a90f30810c50fe09e00007144f45318630118403941317c1b317104f09e0fe0c517911507e1270022c63680b107b0860ba12912004501134f4683691285b15140060bc3ea11d00e0001ba1be0711bc44d4531b83012c90393dd3da3d814200c0cf0d00fe0c50940b3081,
0x10324942660252b72b22c70015ef00b0000aa1ba33822b0740711ef03e22b0370bb0702ef0004c32842c71f23f22ce00100a3320310420001ba22b0711bc0a744a91430003b33717c22406404102c2c90000db5fa2c02c803b22921b0450111a613712012900622422f29431333725e3381240940b31852120120020970a52ef0f132901040d0863970b905907c2a22104c32841f221b0252b739d31f3441ce1fd01d2b60385bc0310420e30ff5f53b90005782b22c700100a5b15140910bc0000aa1ba1f222b0711bc0a770744a9143002ff3de03e2c80392253711473a206d1b72501f90911740a149038803b15128c1b012308049238a03c19628d2023b15400000000aa22b0710db0a79141842ff3de03e2c83e141433741341040840c71051951d0052243252520f308115e0fe09e1a65140bc0913f20000711bc44f4539143001841822ff2c02c83e10391b321b1d41310120a555200607e1270025140bc09712e3f253233215e0fe09e04f0b10001ba1be0711bc44d4531b89143002ff0062c86d41fd09b13200c0d90b003b3884900a11743b71d717229403c38a49208012309f0a62ef0000700bb1bd2455f500e0e31ce0b104f01d2b60374c32841f21950ad3320310420030041fd2b22c700100a0000aa1ba33822b0711bc32c32e3303320a770744a9143002ff3de03e2c91c938a04e1770d20ff4920802981a51751af0d60003381f236c1bc0db32c32e3303320a77079143008de0062c903b3e17043361bd3f263a0001bc9143001841822ff2c903b1b319504501108f0931371201290060e31f91c90881240940b31bd1921ce0b104f01d2b60bb0374c32841f21953320310420ff5f53b900058c3442b22c700100a2455b151400e0bc0000aa1ba33822b0711bc32c32e3303320a770744a9143002ff3de2c90391fd0120025143906170bc0630651001d20003de8de3e13d00051f93a206d1b72501471611210000aa22b0712ff2c903933754b7103d11c90452882a51371201290061b601125e4f700d1101620d212308049238a03c19628d1a50e30790f12ef5b151400e,
0x111939008f09319212700251400e07e0060bc0e323c1d958c0530ab22557041b0033b80004081380131422b20fb1195cd5ce5cf5d01cf02300033822b0710dc1f13370a73014143de4132c92470f91620d20a62ef0000230f107937c0bc19603c38a49202e08e13e00e00022b0710db1f10a73014101843de2c90391823e700523c1241791150a206c0004891f13370a72c90393e62250450110630652ed46930b5b15140bc0008de3de3da00516017f01d2b60252b70385bc03104221f5405932251cf09803e1605cd5ce5cf5d04942660540361d93b80004083ec0100230131422b22c700112f00b0001ba33822b0740711f13370a730144a2340033764ab0ec2340001ba22b0711bc1f10a730103e44a4123dd2c922557a07312b18e38f0a014600022b0710db3370a730140514200600837c53c0020ba08607b0b104f5140bc00e1151790c50fe0d000c13209b03c38a49202e08e14201d2b603104205d0264c32841f22252d020709014d05c3025933440000231780ec0540360385bc2b22c700100b0001ba22b0711bc1f10a730144a4123dd2c903923412700251416c0bd0ed19407e0060bc0e313e00e08e02e49238a03c09b0e81665933440230a90f30810252b70c50fe09e0385bc00022b0710db1f10a73012c903917c03e3de1b32250f40570470142a22102b261b22551a2450000aa1ba33822b0740dc4591e81ee1f022b32d4c12b62b74c302611238a49202e0f70090015ef15700b0f413d2b20001f41ba3381f222b0740dc4591e81ee1f00a722552500b2811b935f0870e903b38849005013501d2b60252b70001f433822b0db4590a71eb13d07c08b3022ce3320310420ff5f51605c85c95cb5cc03e61b0430320523b800013d01d2b60252b70385bc08303604a26756339149426622b41e2b22c70012455ef00b0000aa1ba33822b0740711ef22400c03104213209b03c38a49208012309f0a60d90b052400903b3884900a117408508d2240ff5f521b3b15400002ce0030042251c913d33b01d2b60385bc0830363271605c85c95cb5cc03e04a26756339124561b043,
0x11d94942662b22c70015ef00b0000aa1ba33822b0740711f10a72c903e19e6080ec0b947006400068c2c92c712f2300ba0e04191a506f0e501c0304c128d19603c38a49208012309f1105f223a0ae19e0252b70385bc3f200d0001010b31d81151240a206c1f156d2380ad0060bc00816006201b1c905c0e457041b01d2b65f50eb0aa02a56326704a12f1190d613a5ce5cd5cf5d12a22102b22c70015ef00b22424500300400700e1d90000aa1ba33822b0740711f10a72c970703e2155f22f920b3d564000c00123a5ef0001ba94a07407144d44f4539143002c944b3de1b21811b819e0461630ed10609c0b80bd16c01221519e00d0000a40e00d72300ba0dd0c806b53c44107e5140bc00e0004834851f13370a71842c903b1820033e71f13f243100c0ae03d0270fa1ad1fa06a3aa00700e2ce1871c20952842c70015ef00b4c302605d0001ba22b0740711f10a73002c91823db1c938a03c19628d5f218423b49202e08e13e06201b56326704a1f10304c118301c3321193025933440000723181780ec1cf0060bc00814200e22557041b0d65d05ce5cd5cf5d109803e1c94942662b22c70015ef00b0000aa1ba33822b0740711f10a72c90391d903d0270fa06a2840ae18016832d4c12b62b74c302605d37c38a49202e08e13e06201b56326704a12f3b80004081380130060bc00814200e22557041b1922b22c70090013aa0723185933445ef00b1190d613a5ce5cd5cf5d10000aa1ba33822b0740711f10a72c90397071c93900bc08f09312700241007e0008de3e73dd0031420c41c933b01d2b60252b70385bc2b22c70015ef00a0830360000aa1ba33822b07407132c32e3303329140a73002c903e70744a12f32506b5891991ff2eb2b45da0085e40112052a221013d4290df6050dd0863975cf5d12452360b809c10605104656d23806c0a21240940b357041b1a65140bc0162ef39d0f132931f0b905921f5405931d93b80004083ec01002301314224706201b04c0e501c3d520b1cd0aa02a56326704a2340304c12b22c700112f00b0001ba33822b0740711f13370a7301,
0x13003e63e244a13d10618c1240a206c07e12757041b09c0b80bd0c00120025140bc0970a53a10dd5891991ff1c52b425820525c3160105400005782a221013d4290af0df6050135cf5d142823601606b0640410aa02a56326704a19e01d2b60252b70385bc3ed0a456d2382b22c70015ef00b0001ba22b0740711f13370a73002c800303e03b3e01f11ce1fd0015ef03104233b0830360001ba94a07407144d44f4530069143002c83e044a19e3f20a553201200223d4a53900bc1311d419e33200700c0015ef0ae33b0252b70385bc0fa06a18709517e00900b2844c302605d16001d2b62b21f00160630650001ba22b0740711f10a73002c83de0051c904501108f09309803e07c49426613712012906b5891991ff2eb2b42582052a221013d4290af0df6050130dd53857041b2b22c70015ef00b37530239d0590b91f101e5400000a45933445cf5d14282360060e31c95b15140160bc0001ba22b0740711f13370a73002c83de0392150dd1ca0a501200223d4a53900bc1311d439d01e5400000a45933443f13ce1f10c806b19e2a22102b21f00160630650001ba22b0740711f13370a73002c83de0390051c900619e1c957041b59306b5891991ff2eb2b45da0bc0e35e40112053442a221013d4290af2b22c70df6050130015ef00b0dd0863975cf5d14282360160001ba22b0740711f13370a73002c83de0392c61f104a32700b26756301b06200033822b0740710db1f10a73003df1cc12440539d01e5400000a43445360a206c53c4ec1b25140bc0160004891f13370a71842c80392c63e10031c90ae33b0252b70385bc0fa06a00c0015ef18709517e00900b2844c302605d16001d2b60a710a06d1de35d05b0f61f92b21f00160630650001ba22b0740711f10a73003e13de00519e46f5860061602be5632da31d4083b85f50de29446e11800d0000072ce0015ef00b19b1cc16a24d15c1c91190d65d05ce5cd5cf5d11df12f60428b1380135da0bc0085e401100e20519e0000aa1ba33822b0740711f10a72c91d903e0980ec4ab1cf2150d65d05ce5cd5cf5d100300400700e,
0x169d4141b80392140360540eb0f02673c12140bc00022a36f0718de0db30122921506a07411f1495ba00036f0710db3012295f721402a18f11456326734a0bc0008de0db0a73352271bd00d05c0e42223640e00d72300ba1bd24530503e03249426607406a1490080342b614120615c1af0d65cc5c95c85cb0bb0374c35ba11f3c10030043b90ad3b800005241e00713034a00e0bc26756301b0612b20000aa33822a1bc36f0712c90dc0a71ef1cc04b0496050130011cc41e2b21cb1fd51a24500b0000aa1ba33806e22b1ff0f439c2c527033139b0001f43381f294a1bd1fd40842227623251d04904b41e2b24130732dd00100b00760428b1380135da0bc0085e401100e2050001ba22b0752c91f10490df00007507159d1d95632be20404106418c0dd0391c906206506332506b0142a22100b802206c03f0060082620025140bc00300411907c04449426610603a56d23812405657041b5783b80000070161d112d5775c061b1ff0d65d05ce5cd5cf5d122b0df60501300121451a2b21cb5ef22400500900b0000aa1ba33806e22b0741cc5632be0410900771ee00033894a07407132c32e3303320a53df5c503b2c91c904605138500018641341941d18403911908b30253200000723f2601240a206c53c00257041b07c03e09809308f0450111371201291f15b15144942661fd2150060bc0080161c91d91cc2b22c70015ef00b1190d65d05ce5cd5cf5d10000aa1ba33822b0740711f10a71ff0de2941c013c0dd0c806b2a22102da1fc01e5400003965f556326704a19e01d2b60252b70385bc2b22c70015ef00b3ed0a40001ba22b0740711f13370a73002c803f3e01f106f09308f0e501c0304c15f217e0090ae1f53f239904d0100640413283b10450111371201295b139d0952844c30370bb21f5400005780aa02a56326704a13d01d2b60252b70385bc2b22c70015ef00b53c0bd0c00120025140bc01616b1401b21f10030040a40001ba22b0740711f13370a73002c803800303e1fd00c0015ef0310420cf0f32520d009e0fe15e33b0830360001ba94a07407144d44f453,
0x126700600813b6070025141141cc3250602b60922b70675bc1302150bc0001f422a36f0710db2c80a78de30103833703e22b21b31f1fc00340a0fb2223641190000a407c03e0324942660d65cc5c95c85cb0a30192b702d5bc0ca13002f1cc26756301b0612b20000aa33822a36f0dc2c80a71ef22521b31f00301e5401fc0043b900053200713034a0bc00022a0db2c85fa8de1cc2cf1494bd35e3200f02b50001ba06e07494a36f0dd1c90030041c906206506332506b0b806c03f0060082620025140bc11907c10612405657041b0ad3b80001d112d5775c00d613a04419011603a1760395d10f451a0570470142a221003204349426605e02256d2382b261b22524500700e0000aa1ba33822a07494a0712c90dc1712e31ee5cd5ce5cf00340a0192b70174c10043b90000072ce13040e29922222400e3e02a221056d23857041b5d05d15210f022b51a2452321710012b21cc5ef5b00000aa1ba33822a07494a0712c90dc0a72250c417222533b12521014a23820141b0830360001ba22a07494a1bc36f0712c90db30044a2326423e041714a2a256d23857041b0bb11f03755b40e3d409004152103d02719505c0e422200340a0192b70174c10043b90001302241ad1fa06a3aa0072ce00133c5ef0f40b61120264c317e0091252101870951495ba3c100e0bc2670f02b25b00001f41ba3381f222a07494a0712c90dc0a71ee3001f044b22b5ba3c10bc0eb1d72941491f219533203104233b12521014a23820141b08303600340a0192b70174c10043b90000072ce00113022400e0001ba22a07494a1bc36f0712c90db30069c44a22533b12521014a23820141b0830c41140360f026734a0bc0001ba07494a36f0718de0db3002272240dd13c2d25e80922b70602b62bb1d13b800300404121400002312514a2010ec09a4c10901140540360310420f03e02a221056d23857041b24514802a56326734a0bc51a1bd13021500e0000aa1ba33822a1be1bc36f0712c90db0a71ee3011710e00fc37807b0b104f17113f17830259334405c14d0001ba1be1bc07118644d44f45330169b,
0x141303922537c0790f12ef0000230b30940740f21f509e0710060bc0e314200e1151790c510c0001ba06f1be1bc4462c91b81843de3010393dd1824532241223860bc00e0ed1940790f12ef0740f21f51b310f00d0000230d80460510a91170d31500d900c0cf0965242720001ba06f0721be1bc4404462c91b81843010393dd18244f1c92d403b4bb03c4bc0245bb04c05907a06f01f03032349403e1920032f158c1460a038f41400014707f35d3200043b70070bb1740a10aa0d65d135820003735908014802a09812800e08905049041608e05d0f40b60264c34bd0f702e49241806101b5632b52b22ac51a00b1f11b11ff2450000aa1ba33822b2c90a71bd2390c62480496050130011fd51a2451bd5b000a1711ff0000aa1ba33806e19e13002f00702100022a91517106404120406506332506b0b80060bc00814206c03f0985632671cc01618c0dd00340a00411900007c10612405657041b0d65d10f451a24553243b05e02205704701403204311603a56d2381901760392a221013a0444942662b261b19e1710050091c95b01ff0000aa1ba33806e07494a1bd33b12521014a23820141b0830540eb0360f026721b31f00340a1091fc1190000210174c10192b702d5bc0ca13002f09122b2b22255b01710000aa1ba33822a07494a0710dc0a719e0c00bd13d53c01200251416b1401b20060bc1bd53219e0083320070310420c433b12514a2010830360f03e02a221056d23857041b2451480aa0eb1302242320015ef5b002a5632671cc51a0000aa1ba33822a07494a0710db2c80a71ee8de22b2ef4ce02d5bc0181de35d07f4871f90704a24c30371af16000340a0192b70174c10043b900002100022a0db0a78de1843e11822293de3350051bd0dd13c1c02940de0540362bb1d114e57300022b17f12514a2010310420f05320233e02a221056d23857041b24514802a5632671cc51a1bd1302150000aa1ba33822a1be1bc36f0710db2c80a71ee8de30123226b27b25c3160c80dd3a12a22101e363004d00d39d21c0640410030043260103b15400005780a43280540360f0,
0x148500d3324fb4ad3d222a0565704c052d03823927a2af4833ad4ac2f329d03a56d41a46002523401c0282d400b1f103b4bb03c4bc0245bb00301e54000002941300426a0ff00700e5f522503018f0d62b21b10001ba3381f206f22b1bc2c90a532c32e3303327085f918433623c4ce00402d52e0184ba2b21b100d00033264102100c00100b09e0710001ba06f22b1bc2c91b81843002ff22903e17e1b445323900d0003320d863e02100c00100b0cf0810960460510194610001ba06f22b1bc2c91b81843002ff22903944f2343020000231df06417208b04c01f23c0001ba06f22b1bc2c90a54491843353de3012250d213e00614222a0565704c00381770f917a0e800c1a43824864ae23f23927a2af28f5a02742344cc25c6040105da0bc0e35e40110a32055400532940001d717223200100b06d4ba03b4bb0245bb03c4bc2b21b100300402322501c02804c01f0001ba06f22b1bc2c90a54491843353de30103e23c1a50080a329b0392a238c01d3c80790cd2130245bb2333d501c0280d21770f95fd00100b03c4bc2b21b109e0710001ba06f22b1bc2c90a544933530141503b3dd1b445323953c00229b0392a238c01d06804f51422a0565704c00380710d000c0cf0060bc0e31600a30790cd2130245bb2b21b12333d500100b0810960001ba06f22b1bc2c90a51b83353de30141503b3dd44f23412f6040105da0bc0085e401100e2051df30200008b04c01f0030fb2320230001ba06f1be1bc43c4404444462c944918430103841422b38b0ee14f0a70d315011b0f917a0e822b01c0281a422405c0e40000001ba06f1be1bc43c44044444691444918430141403b2323b70740f21f50d31500d900c0001ba06f1be1bc4404469141b830141403b1b61b222b0702ef0a609f0f95fd0d00740f21f509e01c0280001ba06f1be1bc44444618644918430103b18259722401d0e607b0860ba38c2a203929b32529d03a56d41a0251c900903b4bb0630650060bc0e31420a322a0565704c003822400100b0245bb2b21b10530ab07a0590001ba06f22b1bc2c90a51b81843353de301,
0x12c93017073350d70d703a0da0220000aa1f247647c1e88de0a51ee3353dd48523d0140470f44db00c0cf2ac17d2a238c2b21b101d06804f0011fd00b0810960001f41ba3381f206f22b0a51ee3013351f01b844f23c0d65d05ce0f42c400c0d009e0710384c05701af11629c0d72454904164c34bd2ac51a00e1ee03a0da02256d41a0251c90090015ef00b1f103b4bb0245bb2b21b101c02807a0590530ab04c01f1ff61b1bd0000aa1ba33822b2c91843010393364492345d00d648e0560f415a03f0001f43381f21e80a51ee3361ec32c3303344891af3860bc2970be13529d1af08c0b60f44d15d10000aa1f247647c1e88de0a51ee3dd70d1ec3350d72130245bb04a3240de27318f3480d65cc5c95c85cb1d112d5775c104b16417314e1c101312a33a30a24a0450111f71f62035b10a714f0ee1d53365860060081086090025140bc1bf08b04c01f03032349404303261b1bd0ad00700e06d4ba2b21b11ff2ce0010d75ef00b1f10000aa1ba33822b2c91ef1ee1011d81151240565704c003810c15e14200d0d80461630ed0bd0c001200251439046708f0930060bc0081601ee0fa0f21f519510603a56d41a0030de29400033200423d0070ec02523900900100e01c02806f01f2d403b4bb03c4bc0245bb2340aa23c2455ef00b1f15c85c95cb5cc3480303232b21b11ff49404303261b1bd0000aa1ba33822b2c91ef1840d75f200a33018318427223b39d01e5403443323020001780d70000aa1ba06f22b1bc9140a51ef18433730069b5fe03923d28c3860bc2521170fa0f21f51500d900c0cf0810960001ba06f0721be1bc4404468de1b82ff3dd44f23938c2a23be5f50aa4603780000d826534806101d3c800100a3f204605110603a56d41a0530ab0303232b22b74940430320000aa1ba06f22b1bc9140a51ef1843373000394135fe0d703a10605104600d0000230e00d70fc34c56d41a0251c900901c0281921cf0530ab04c01f22b00100b06d4ba03b4bb03c4bc0245bb2b21b10001ba33806f22b1bc2c90a532c32e3303324491843374143012344d400c0011a4382,
0x100007c2340040a40f423f1fd27a2af28f10603a0da02256d41a2b20252252ac00b1f11b10001f41ba3381f206f22b2c90a51ee1843010383371b824c1424cc05300d00011009f10f0850d315011b4ce1091240560ee14f01e5940060bc00813e0160d21770f917a0e806c03f5704c003807109e0620770aa2324520a706d4ba03b4bb03c4bc37d2190a420915d07c2341885632b52b21b10001ba33806f22b1bc2c90a518430133732c40403b1f11b324707109e00c0012c400b0384c057003f15a2b21b10001f41ba33806f22b1bc0a51b81b41eb23f5ae58635700e1221d60d31500d903b4bb06b06c03f5704c00380710d00f464500c0cf0470142a238c01d06804f2ac1f10790cd0740f21f50011fd00b0810960245bb00340a0000a911707c2342b21b10040a40bc0001f41ba3381f206f22b2c90a51ee1843010383371b844f2250f419d1570d71ee1bc51a00b2252450000aa1ba33822b2c930133433623c07109e00c0015ef2c464423f0f40d70384c05701af2ac00b1f10da02211629c03a56d41a02523c51a2451ee61b1bd2b21b11ff0000aa1ba33822b2c93013343361b82250d65d05ce5cd5cf0003383343361f10d72251fd4d15d500b0303232b21b11ff49404461b1bd13b6070060081086090025140bc0a335a0d70000aa1ba33822b2c91843013350fc41a56d03a1060251170a90510463780000230e00fc34c07c2342b21b161b1bd2471ff0000aa1ba33822b2c918430103924b03001f04c1cf32349404400006f22b0dd0a53013377062340d65ce5cd5cf0f419d15723c02541a56d23f13a1ee2ac51a00b1f12450d70444943232b21b11ff03023461b1bd0000aa1ba33822b2c91843010393362470f451a5c40da0225ce0d611629c03a2450000aa3381e80a51ee33633233448523f1af0475270142ac17d1760392a238c01d06804f5704c02b21b10380710d000c0011fd00b0cf0810960001f41ba3381f206f22b0a51ee3363341b844f23c0f419d15723c02541a56d23d4904164c34bd2b20a361b1bd1755d11ee2ac4d100b1f11b11ff5d50000aa1ba33822b,
0x12460001ba33806f22b1bc2c90a51f13371843003dd1b823f06f01f2d400b03b4bb03c4bc0245bb0303232b21b14945f10001ba06f22b0740a61f13343003dc19b00d19b28a3ad1b410603a1183d02f30b802256d41a02523900900101606f01f2d400b1f103b4bb03c4bc0245bb0303232b21b149404407c0033763753020003320a42460001ba06f22b1bc2c90a51f13371843001b841222838c2a20390dd3780d822827230200001d06804f00100b3f204605110603a56d41a2b21b102523f3320a40001ba06f22b1bc2c90a53371843001b80392460940b300d23a63d03d02723900903b4bb0245bb00e07a0592283020003322fb11732a2723aa0a41240565704c02b21b10380710d000c00100b0cf0810960001ba06f22b1bc2c90a53371843001b803944f23f2a20390dd37844d0d838c01d3c83f20a404605110603a56d41a0252390090012d400b27203b4bb03c4bc0245bb2b21b10530ab0001ba06f22b1bc8de0a53371843001b80394133dd44923c06f0ec17801f2d400b03b4bb03c4bc0245bb0303232b21b149404407c0001ba06f22b0742c90a533730055703941222806804f00115753400956d0220da22800b5211dc24601d38c2b21b12a20140470001f41ba33806f22b1bc0a51ed0fc19d00b0fc0001f41ba33806f22b1bc0a51eb1df01d0680ce23f38c2b21b12a20140570001f41ba33806f22b1bc0a51b81eb0fc3020001df12f6040105da0bc0085e401100e20508b07c00300402324d13a2341901763e134c2990540d503104a3245f14943232b203002801c0f419d15724c61b1bd23c0fc1ee2ac51a00b1f11b11ff24524b0000aa1ba33822b2c91843012581231770d20b208e1280162474904162254c34bd4924180003380dd2c90a533733232e3301f17083dd03b24d1741d61220be0890004762c90a53371f103b3d52470bb0cd07908c05d00047c2c90a53371f103b3db22506b1a54cc05322420915d1431a40790cd0740f21f50245bb0d21770f917a13200c03c4bc0142a238c01d06804f00124711653b6040105da0bc0085e401100e20554000340a,
0x118203b41517c1d11f50a714f0ee1d52160f207412a23e39d0001ba06f1be1bc43c4462c89141b83011831bd57005622a07e1271e300d44d21c31f08b0060e31086090025140bc0a31bd4c003810c0c54050235933440530ab1d129b0392a238c2b21b101d0e607b0863970b90590001ba06f22b1bc2c80a53353de1b830141303922832529d03a56d41a0251170a905104622a0565704c003810c0c50940b31a65140bc0a359331f02301e1e634400006f22b0dd2c80a53353010393e117d1d10630650060e307e1270025141e300d21c01e5403250a329b0392a238c01d0e607b3c629d03a56d5340091f500100b0f20740f132901060f2ef0000245bb27222a0565704c02b21b103810c0c54050235933440bc0001ba06f22b1bc2c80a53353de1b83010392c61823dd17c1bd2d403b4bb03c4bc0245bb04c06f01f03032349403e07c3710bb0aa14707f2961db1740a122916512331f01e5400001460a00d65d11265321bd06938f41405b35d32008735f32107d49138943b35820003735908014802a12801608905049041608e05d0f40b60264c34bd0f702e49241806101b5632b52b22ac0c60d42480011fd51a00b1b11ff2450000aa1ba33822b0a712d57712d1d10d65d05ce5cd5cf5d10f41df0fc1ee2ac51a24561b1bd5c12b21b104b16417314e1c10130ad00700e2ce00124c5ef00b1f11ff0000aa1ba33822b2c92252ef24722800308b30200033007c04449432303002801c0042254c34bd1600c40d503104a3240060bc00814224b2b203d0270ae18016823f0d65d05ce5cd5cf3aa00700e19b5d10f41df0fc5ef61b1bd1ee2ac51a00b1f11b11ff2452580000aa1ba33822b2c918424c4c057003f06c03810c15e00006f22b0dd0a51f12ff3e624b1231620d20a60b208e13e0060bc0e314209115e10c0384c05700561240940b349241800006f22b0dd2c90a51f13373dd2ff3de03917d2470bb0f107908c05d00047c2c90a51f13370395553db22817213b6070025143570162254c34bd2474904160bc1d729429924d2b21b15d05ce5cf00308b3020003322280040a4,
0x108d4904160b212309f0a63a106404100300449241808c0bb21f5400540d503108b30253200023202334c4c34bd5f149432303002801c22406d4ba03b4bb03c4bc0245bb04a32407c23418f2b22251c82280160f41df0fc61b12d22a2ac0c60d42480011fd51a00b1b11ff2450000aa1ba33822b3011c013c1c039d0002c891441718323200c14315818820915d23f00308b3025320001bd0040230001ba06f1be1bc43c44044444644a2c83014130381b822400c01c0281a42240d91500d308508d0a714f0ee14c0881d10002320230001ba06f1be1bc43c44044444644a30118418203b44923f00308b3020001bd4dc07c23400423200133151a00b06d4ba03b4bb03c4bc0245bb0303234940430325320230aa34818f2b21b11ff1ee61b12d0d65cc5c95c85cb2280000aa1ba33822b3011ef22a0d65cc5c95c85cb0f451a0d72450000aa3381e81ea1ec3343361c80b905907c23439708634c00006f22b0dd2c80a530103933718f14714c0883f233200300455525014f0a71f501c0285285570bb21f23f5405320aa3b80003da1c83e201310501f06d2d403b03c0240ff5f522a18f34803022f4ba57b4bb57f4bc5bb3242250070a33234943915632b52b20f41df0fc61b12d5d12ac0c60d42480011b11ff1fd4d15d500b0000aa1ba33822b33522801e5400005321fc22802c0005ec5ee5f05f25f45f65fa2c89145f922922f07c23c0a301c02835a06f01f2d403b03c0240ff5f522a18f3480302284ba57b4bb57f4bc5bb3234943915632b52b20f41df0fc61b12d5d12ac2721b11ff22f29439d22501e5400000723185933441fd4d15d500b0000aa1ba33822b33503923f37157801501810403306e04e01731f1fc0005ec5ee5f05f25f45f62c89145f941403e22922800c1a42240d91500d308508d0a714f0ee14c0881d12333d523203b4bb03c4bc00308b3025320001bd00100b0245bb00402322801c02804c01f06d4ba2b21b10001ba06f22b1bc2c80a53353de44930122a00d11009f0f917a0e810f0850d315011b2130702ef0001ba06f1be1bc44044444644a186184301,
0x106b0140060081600620770aa0410643a140d2a238c01d06804f00100b3f25632b505d08c0bb0702ef57800039d0a44c34bd2b21b15b15140160bc0000aa1ba06f22b1bc2c80a53373001b81f13dd03e03b17c12415e07e12700600862d0450113284d204d01028a1630463b15405b10bc01226d2f00970a510c0384c057005612418c3f51861da06122f4ba57b57f32410603a56d41a02523900909106f01f0640410030de2940005323320aa3480040a42d40c60d424800100b03b4bb03c4bc0245bb0303232b21b14940430320000aa1ba06f22b1bc2c80a53373000381b81ef22a2a240d3a10de0e40640410702ef0004c34bd0ff5f514538c2b21b101d3c800100a3f25320000aa1ba06f22b1bc2c83009141825c541444922803b17c1da0120025143900a54d204d0100b905933d2370630652ef39d2f222507c0440bb08c05d1604c34bd31f01e5400000723185933441230b208e13e0c40d503104a3240060bc00814209124b03d0271c00ae27218016832b5f10f439149432303002801c5632b52454924182b21b11ff61b12d1c81bc19d15751a00b2342280000aa1ba33822b03918f0b905907c0444943230301da19b0f418f3972250860dd0392a238c2b201d06804f00122a5933443320723181c01c82ac2721b11df0fc1ff1fd51a24500b61b12d2280000aa1ba33822b0391b823403a1060510463f20a456d53400900b00022b0da1bc0740a53373001840391821b322a38c2a20390dd1ca01e5403f13ce04d01024647647553e17830200023c01d3c83f20a459334404605110603a56d41a0252390090010162d400b27203b4bb03c4bc0245bb2b21b10001ba06f22b1bc0a53373000391821b81f13dd4491da38c2a23be5f50aa22f4ba57b57f3241ca3f13ce04d01047647517830223c31f01e54000026534806101d3c83f259334404605110603a56d41a02523900900109106f01f2d400b27203b4bb03c4bc0245bb3320a40303232b21b14940430320000aa1ba06f22b1bc2c80a53373000391b81ef18f0060083800e714714c08835d3200025140bc1da0be174085,
0x14940430325b019b00a0230000aa1ba3383010a51ef1ff33c1fd43726e26f00a0231ff4d15d519e2285d11da0000aa1ba3383010a53351df00c15764627a2af28f01941a57956d0220da34040635603438c4962a20140470f41df1303502353de5da0085e40110a32052b212d0011fd0bc5b000a0230001f41ba3381f206f22a3010a53351f01ee1e81ff35603438c2b240634000c19d2c44db4962a201405761b1245d530f5d112d00123134b27e0001f41ba33806f94a1bc36f3013352291eb1df00c6481431581883171c03232b22a149404303261b1245d112d19e0011fd4d15d55b022800a0230000aa1ba3383013351ef1da3634ba57b4bb4bc5bb32434e0130000dd5f92271c013009a01705907a32349403e1920032f158c1460a000014707f35d3200043b71710bb0371740a10aa02a5632b50d65d15cd5ce5cf5d009812800e08905049028508e02e49241805d0264c34bd2b212451a2450000aa33822a4700da2c90a718f38d14a2381912661252100001ba06f1be1bc36f0db12d0f41350f702e49241806101b5632b52b21030504902850001f41f222a0a71f00da1243020003a92ab08b0fc2250a42ce00118f07c0440bb08c05d1604c34bd1230b208e13e0c40d503104a3240060bc00814209124b5f21fd1c00a72172773b00ae0c60d42405f10f439149432303002801c5632b52454924182b21b11ff61b12d1c81bc19d15751a00b1242280000aa1ba33822b19b2ef00039d0a609f0700033f30002c891418403841341040e03e0fc06b5ae0f60e71472f125f2ef35d32024b0fa0f21f52d30245bb03032349404407c08b3020142a238c2b201d06804f3f25e95b12f00000160bc1da19b2ce3320a40f422a2251c81df0fc61b12d2281c018f2ac10b2333d50011fd51a00b1b11ff2450000aa1ba33822b1b81243091be1280890be17408508d49041608e0b212309f0a64924180060081d21000120025140bc0970a55780160f60e714714c0881240030040a435d3202b21b10000aa1ba06f22b1bc2c80a53373000381b81f13dd03e1da0450112882a51a5137120129,
0x10230000aa1ba3383011e918813009a22f4ba57b4bb57f4bc5bb32432349403e07c3710bb0370aa02a14707f2961db1740a122916512308031f01e5400001460a00d65d05ce5cd5cf5d112653206106905b35d32008735f32107d49138901b5632b502312801608905049028508e02e49241805d0264c34bd2b212451a2450000aa33806f22a4700da3012c80a715861b05010349028512d19e5b02254da0d64d94d72b84d843700c0011fd2451bc26f26e51a00a0231580000aa1ba3383012c91571920032f158c0294130000184ba0043b70155bb0334bb0540d50310f02b55cd5ce5cf5d02e22b31cf0171301c03232b21c830819102801c0f419d1571da1df1ff61b18f38f22c0d424812d19e0011fd51a5b022500a0232450000aa1ba3383012c91e81581285f14942a13501532eb5da0085e401100e2050bc0824bb0a84bc0665bb1301c94133242a028535e3203074181494bd1582b212d5b00a40011fd00a0231880001f41ba3381f206f22a3012c90a60a53341ee1e81b81da58c02102922b02c0001ba06f1be1bc5ea5fa44043c4444463012c94490382291c92280d714338f22c3721582b212d5b00a40011fd00a0230001f41ba3381f206f22a3012c90a60a53341ee1e81b80391883171c032319100006f36f0dd30158d44815819101f04c32301731c06e57f01941a56d0220da03438c2a20140471da26a01e5400000235933441303500bc0001f41f206f22a36f4700dd3010a51ee1e80391f014300c1431581880001ba1be1bc1b858c0a41280160824bb0a84bc0665bb13001921749741a14a1c90092a02851494bd2b212d00138e58c0a43445f14942a10530ab04c01f0001ba06f22a1bc36f3012c90a60a53341b80391f133744922845b0ed1945b555f0002c90a50391f133748441921719101f04c3230173785f006e57f03438c2a252635f3214ce31802d4c057003f15a0f40184ba01e5400000235933441303500bc0001f41f206f22a36f4700dd3010a51ee1e80391ec1f01da00c0011fd2454dc51a0d65cc5c95c85cb1da14315818831719e1c03232b22662a1,
0x122a0dd1840a533403e1ef1573e103438c40f3e50000dd0a55c73372297400a34943915632b535038f22c0d42480bc3231c01301880042b25400002ce1da1571c861b12412d19e0011fd4d15d55b022500a0070a35d10000aa1ba3382c93351c901e02941300326a00003c0dd18454803822918803d0276431432c12c03f23321bc33c26e26f3aa2ce0011fd00a0001f41ba3381f29143000a52c93351f01e915733201c0281c81571911c94ef13035038f22c3722b261b12412d19e0011fd4d11880bc5d15d55b022500a0723180000aa1ba3382c93350391e81da07a35a2b33080590173230000dd0a52c93350395c322973c1c91253c83f21c804605138c03431c06e57f01941a56d23d4902854c34bd0a31780ec1750444942a130226a5933b800040813801334413035038f22c3722b261b12412d2d702819e1fd4d11880bc5d15d55b022500a0723180000aa1ba3382c93350391e818244915703d0276470ae2721582a107a0590530ab01706828e2fa0e61251571701301c03232b249404303261b1245d112d0015b01ee19e3aa5933441fd4d15d500a0723181c80000aa1ba3382c93350391ef18803d02700a3dc2090a414300c1020ce3aa2ce5100001ba06f9141bc3002c94483dd1825912f82fa1b81580ba55e40f3e508603438c0000dd0a52c93350395c72297401573f24310009141bc3001842c91822fd1b314307c3710bb0370aa02a14707f2961db1740a122916512308031f01e5400001460a003e12606106905b35d32008735f32107d49138901b5632b517112801608905049028508e02e49241805d0264c34bd49432319d2b218f0d65d05ce5cd5cf5d112451a2450000aa33822a4700da1840a70f009815b13024904314361b15838f22c0d424839149456318822435e3202a02853074181494bd0f02b504c01f01c02819132319d2b212d0011fd51a2451575b019b00a02319e0000aa1ba3383011c822f4ba57b4bb57f4bc5bb3241711301c000022a0dd2c85f919d61b05010349028512d19e5b019b4da0d64d94d72b84d843700c0011fd2451bc26f26e51a00a,
0x13d02f31ac0b91f82890030040412140015ef0000070ec5f149426609020426529a5d129e1d025703104233b0385bc0830c40364de06206506332506b0142a22100b802256d23806c03f57041b00600826200261b0af2255140bc0160252b701d2b60051f100900b1b10000aa1ba22b2c90db1f10a31253c83f238c0341ca01e02941304605101941a14a23900909133201c02818800454000053206e57f13015b06f01f2d40c60d42482a02853074181494bd1c819132319d2b212d19e0011fd51a2450a35b000a17119b0000aa1ba3380d73914943235632b535040461b1c00bc10618f38f22c0d42481c91301880042b212d19e5b02255400002ce0011fd51a00a00700e1c81df2450000aa1ba3382c90a33081910a300e07a0592b31cf21d1bc2a02850dd0d71301061da1c81572b25931c93b800040813801334461b18f38f22c37212d19e0011fd51a2455b022500a0723180000aa1ba3382c90391df49404407c3230170000dd0a53372294120dd2e207a0590dd0001f41ba3381f206f91436f4403000a52c93340391ee1f12291e84131bc5f115b4943231c00000dd0a63341f122710603d0274d41432c12c03f23321bc33c26e26f1063aa5933441fd00a1710001f41ba3381f206f22a3000a52c93340391ee1f01da1780ec06f01f2d42723074181494bd30259300033201c0281913230170dd2a02854ef1303501531d33442b212d0011fd5b000a1710bc0001f41ba3381f206f22a3000a52c93340391ee1f01e81060da02256d41a01931c26a1af5704c002d4ce3180184ba1ca08b0530ab06e57f03438c2b23b900058c3442a20143980d648c48b48d1cf2b33081910a31fd38e00e07a0590001f41ba3381f206f91436f4403000a52c93340391ee1e85c32294130dd1253c83f204605105338c03431c06e57f01941a14a2392ad00101c0282d438e2723074181494bd26a2b23b900059334408b0ab0001ba06f9141bc36f4403008de0392294133dd4490a356d03a10641a01931c17106e57f0170dd0392a20a31700d65cc5c95c85cb26a1301c03234940430320000aa338,
0x14c34bd0cb05b35d32005501b5632b50d100b3442910001ba33922b8de0740dd0a71f303e4831844133dd44918f1780ec06f01f2d403b4bb03c4bc0245bb30200033209d5ef1f101c02860a0781560d100b3442910001ba33922b2c90dd0a71f318441214f0a714f0ee1d53362130de27306201b5632b512a33a0ad0071570010f605b35d32007a5ef2d403b4bb03c4bc06f01f2cf00b0245bb06d4ba04a3241f160a09812801608905049041608e02e49241805d0264c34bd0001ba33922b2c90dd0a71f10a305c20822b1550000030040230a305904c01f0001ba1be2c91bc06f43c44044444644a3d43d03d869a44930118415722e05323f04c01f0001ba1be1bc06f43c44044444644a69a44930118403b0a36000cd07906a0fa3860bc0ed1630461ac2c34f659a3cd1910554de04203128c15118f50406f0e501c0304c103d0270ae1801681573aa5ef1490030041190000780cc0c303f57041b0ad3f00130f451a0570470142a22100a303204349426605e02256d23800700e00500900b1b161b0af2251f12b20000aa1ba22b2c90dc1bc06a0fa6003571421151d810100d0bc0702ef0000070910002c90db0710a541d18403b2ff3dd1823d418017c1ac06a0fa6003860bc0910ed1630d800d00005c0e410f08d0853b70722aa0002c90db0710a541918403b2ff3dd4143d440a1911d612247c4b20c212d00033922b2c90db0710a51f303b5842ff44118f49238a03c0b207509b13200c0d90b052412d0c208508d0252b70f809f0a60dd0015ef4cf5d514909d0051f100900b1b12b20001ba33922b2c90dc0a51f01f318403b1b815749038803b0be07600033922b0db0a55bb44112d4c32843c40142a22102b20951f53f20702ef0003320001ba1be22b9141bc0dc0710a532c1f033418403b3001b817c0dd49038803b0be0761510d30c23b712d4cf5d50dd2b200033922b9140dc0710a51f01f303b3011493c40142a22102b24c328406a07400022b0dc0710a532c1f033430141112d4de05503605400033922b0db0710a51f33014150dd0b107b13c2d25e804f0810f30a94ed,
0x103f57041b0f451a19457843b05e02256d2380570470142a221003204349426661b0af19100100b04b41e1162570252b71901761d001d2b613a15f0304c12b219b0000aa1ba22b0dc03e1ac12d0893ff21b34a45e3a12a921c0640413260103b132800300435760006a07421f17f5ef0310425400005780071a420426529a5d129e1d025733b01d2b60252b70385bc0830c40364de06206506332506b0142a22100b802256d23806c03f57041b0060080050091b126200261b0af19b19100100b04b41e5140160bc0000aa1ba22b0db03e1f119414f29f21151d4220130490001ba1be4590751914083ec0100135df00003e91442214f0060081f91211610880cb05b35d32058a1281221b308d0c20504904160d21620a60f802e4924180ba08619418618f1c60b70264c34bd2a232f07a0590530ab14f0c40d503103d0270ae1801681913f001344514829a04a3243002002560245bb55648903b4bb3aa58c0070c106938f4141562910f40e908735f3210ea07d4913890a306101b5632b52ac51a61b2ea2251b11cb5ef00b1f11bc0025140bc00e0000aa1ba22b2c91a40e61ce2891930354c50003392c906f4701f30394044832ff55b4161940450112882a51a51371201291ce0e60354c51ca0060e31600790f12ef59300009d5b15140910bc0003392c906f4701f303903e40440c4104833dd1822ff3de17c18f3860bc00e1221b310f00d0d80ed1940790f12ef44f0460510002c903940a4101843dd18241915856d3bd0bc6053ee1b513857300001305b35d32008735f32103b4bb31c1c607d4913894c50c106938f4140350683b70b70c20504904160553821fb03d0273dc3aa1a413641a0250960cf00c3401583321564813db2090a40015ef18f2a232f07a05914f0ad00700e2910f40b60264c34bd0f702e4924180a306101b5632b52ac0af2cf00b0245bb06d4ba04a3241f10001f41ba33922b2c90dd0a703e1b41b81913c83f20460510530ab0354c538f41431c1c607d4913890cc09c04056d41a0252390090015ef01c0282d403b4bb03c4bc0245bb15631200009d0b7026,
0x10db8de1bc0a703e1843010741ef0dd3880333554b14900a10760003390db0a730122906f4410d103260a2d40c624800107341303b4bb03c4bc0230913cc51a0e32aa4904164924185632b561b56b00b2a612e0073740724c34bd2560245bb19b1cb2110d10dd0000aa1ba22b0ef22403b4bb03c4bc04c01f0ff5f51461390294085ef1b53ec5733b800001c02860a12653206938f41405b35d32012801608905049041608e02e49241805d0264c34bd0f40e908735f3210ea07d49138906101b5632b561b2ea19b2ac51a1b13f001312d2cf0245bb06d4ba04a3242dd00100a0734130dd3160101a40000aa1ba22b9140d10353c83f24c538f4141ca0460510cc09c04056d41a0252390095ef09101c02806f01f2d403b4bb03c4bc0245bb15660a0783710b70264c34bd0550cb05b35d3202430c20504904160f802e4924183b139d2911c62a232f0f40e908735f3210ea07d4913890ef06101b5632b561b2ea2ac51a2dd0010734131b10d100a53b0043160101a45400005780dd19b0000aa1ba22b91403e12d57025b07e1270021e300d21c3570484c003810c0c54050b905904c1a600323f5ef06d4ba04a32439d5143b11f02d403b4bb03c4bc0245bb06f01f60a12651a0611c55da0bc0085e401120505b35d32008735f32107d49138901b5632b512801608905049041608e02e49241805d0264c34bd61b2ea19b1942dd0010734130d100a53b0043160101a45400005780dd0000aa1ba22b91403e1f10ef0810f30a91b427404f0310420b107b2322943961a40de0540364de06206506332506b0b80060bc00814201606c03f57041b0980f451a3f03da5ef0525f50bf33f0ef3b800043b05e02256d2380570470142a221003204349426661b0af1162570252b71901761d013a15f0304c119b01d2b600529f0010131ac04b41e00900b1b12b20000aa1ba22b0dc0dd2520bd0c00060bc0081b018501226d2f039d0970a509128c1510f30cf00c0d90b052412d0c208508d0dd5ef5d503104233b0385bc0830364de05504106418c11c1a41490050091b10030041190000780cc0c3,
0x12670003390db0a730122906f58f5fb1500331d61222de3884900500000db2c90a71f122903b5bb0f25ba0152513194c30370840003390db0a730122906f4470e00ba5ae58606c0a204807109e57041b2300e02a90d315011b1f500100f0f20740d114120615c30a24a0450111f71f62035b111f3c10eb1d717213b6070060081086090025140bc29405322e07a1a40051971870160174c10342b60030043b90000ad0210001ba33922a0db2c91bc0a703e3010741f12291b85ba44619b38a04e1770d249202e08e1280790cd01519b0160890001ba3390db2c91bc0a73010741f122903b06f1b85ba4463dd1a409c0405241970d11f500100f0f20740b83860bc56a11f51a2361031352de0322e20264c35ba56d2380001ba3390db8de1bc0a73010741f122906f1b83d44463dd5f719b3250602b60922b70675bc2b20bc08f2210000dc8de0a71f122719402a01a0d505403100c0010cf0960d00710480a20db57041b5240d104009c05e56326702c38b0181de35d3d656d23803338849005010304e38a49202e0b519451a00500900a1871c80030043b90000231300ef13a0dd0000aa1ba0db8de1bc0a703e1841f23010741f019004038d0353df09c0da0f419020915d0174c10a400100f0310d50540eb13001a02a5632673c15ba4c302612d0bc56d2380001f41ba33922a0db8de1bc0a71f23011ee1f022606f1e819409e0710480a215a57041b3c82d70280350c80572a22100001ba3390db1bc0a706f4491eb19058b00f0374c35ba06a07411f3c10bc18500033922a0db8de0a730122907118701a0360540eb02a5632670003390db0a73012290715fb1850f41350504903880823570f702e49238a0a811d0665ba4c302612d51a00600853c0020602b65140bc0675bc6160000aa0db8de0a71f21ee1f022713a0f40b61120001f41f21ee1f01e85c012d08007517a0f90e849238a04e09f1102a902c08d0850d315011b00c00101c02802003e0324942661871c20f20d11c800500906a07411f58b00a0374c35ba3c10030043b90000231300ef34a0bc26756301b0610000aa1ba,
0x11f21f022603b1821e81ee1ac00c00100f0cf0d00710480a20db57041b08109604009c05e56d2380001ba3390db1bc0a706f1b81e91a049238a04e09f0a63cc1721d72940eb49039e08508d00d00017116d1a00705632673c100e11f1300bc0001f422a0db2c90a718422603b1821ee41019519c0000192b702d5bc00600816009004102c14120615c5281f500111f3c100e1b10bc26756301b06106f2d31120271671973aa33202110501f02003e0324942660d70000aa1ba0db2c91bc0a718430007422903b06f1b84461ef15903d1952c12c03f20003029142c91bc1843002f603b1822fc1b31121590174c10342b63b83f71380130181de35d3d656d23804e38a49202e0b50333884900501030f451a0b611202603203e0200e506f19c0000192b702d5bc2c300600816009004122214120615c0fa06a58b0374c35ba11f3c10bc26756302a01a04203103d0270ae18016800f3aa00701c19b0d74942661300ef0dd2b200e0000aa1ba0dc2c91bc0a71841f23000741f003b0711a41630ed0bd0c00124eb2ca4a43904670bc08f0930d800d1011d811514200e0001862c918441941d03b1823da00317c3dd19c49238a04e09f0a63cc51a1721d72940eb49039e08508d2ef0003320700151303914942665632673c10ef5ba4c303708413a00102700f00700e0d70bc0000aa1ba0db2c91bc0a718430022603b0711b819b03d1951433321f50951ad1fa06a3aa0001ba1be3029142c91bc18430003b0711b844613a56326734a0bc39149426613a0000aa0db8de0a71f21f02270dd1940dd00e1911300ef17000100a0232b21a40000aa1ba0dc2c91bc0a703e1f230119000c1ba3ab1e128e19c2fa3560342b61e03dd28f0192b70001ba1be0db1bc30107522917013a1702801300000aa22a0db8de0a703e1f24581f02280dd38a04e1770d249202e08e12809803e02002801c49426608956a11f51a1031350dd0264c35ba3c10bc15003119b0f20030043b90000e000500900a1871c81300ef19419000e0ad0232b20000aa1ba0dc2c91bc0a703e1f23010741a401a0d50540eb02a563,
0x10602b60675bc0665ba4c30370840c62a221000500900f15600304109011405501b56326734a02f0bc0001f41ba33903c1860db2c91bc0a703e1844041f330107422719031000600853c0025140675bc59646f0991de35d07f0582cf5993cd0823884900a10760b011b59c4740a838a49208007509b0e81f200100f01a02a56326707406a00519705c14d09011434a02f0bc0602b60001ba3391860db2c91bc0a718440430107422741403906e4460c62d63b33b22b23b11e03ab0ff56253b00460428b1380135da0bc0085e401120554000038f0a008a0c62483e314f05a19100100f19b0d73aa0ad00700e1900000aa1ba0dc2c91bc0a703e1f215914120615c19c0192b702d5bc35756a1031350264c35ba01519551a2c303d0270ae1801683aa0320890f20bc09803e02002801c15900500900f1a41900030043b90000ad0071300ef19400e0d74942662b21c20000aa1ba0dc2c91bc0a703e1f207419b5632673c10bc39149426619551a3320070160155ba4c30370841bc0d71300ef0000aa1ba0db2c91bc0a71843000741f122603b1b815906f01f2d316702003e09819c0000192b702d5bc3570890bc4942663f214120615c56a1a00d71350f20264c35ba01519551a1591300ef00519719b3320070160000aa1ba0db2c91bc0a71843000741f122603b1b84461bc0200e506f01c03e09819c0000192b702d5bc2c303d0270ae18016800f3aa0073570890f214120615c05d0264c35ba11f3c10160bc26756302a01a04203119b1300ef4942660d70000aa1ba0db2c91bc0a71843000741f122603b0711a400d11009f04e38a49202e0b510f0850333884900501034ce02d5bc0181de35d3d656d2381ac51a2c303d0270ae1801683aa03203e02002801c1bc00500900f1a41900030043b90000ad0070d74942661300ef0dd2b200e0000aa1ba0dc2c91bc0a703e1f20741f01c25ba3c10bc2675633914942664c30370841591301ac51a1b10dd33200700e1a00d70000aa1ba0db2c91bc0a71841f23000741f003b06f1b81bc5ba0151951304c302612d0001f422a0db2c90a7184,
0x103a56d2380200440350392a22100d756326734a0bc03204349426661b1593922b20ad00702f0000aa1ba0dc2c91bc03e2271a433b0830c40001ba94a44d44f4530740713df3006d21a001a0360540770550410030041190000230780cc0c30f451a1900320db1c80000aa1ba1bc0a55c35c95cd70b70d7111ea1ec07407103e1843df69b69d48030119b21400100a00003504004803104201a0770621c80030040230412045d10000aa1ba1bc0a570b70d71107407103e3df69b69d4803011f119000c01c0e504c02003e07808b1bf4942661020ce0b107b0350c811c13c2d22a22100810f30a904009c0cc0054fd2922262272fc25301317300922056d2382ce00100f0d70dd1941b43ae5e80922b70602b609a4c11300ef0523b800000700e41e2b21900000aa1ba0dc2c91bc0a715901a10b3d500100f1ba32e1a002a56326734a0bc1301700ef2b200e1590d70000aa1ba0dc2c91bc0a703e19001b0550eb5632673c111f3b40bc00022a0db8de0a71f32291700c40d50315f20ae00c0010cf1a71992c24cf5d25d35d45d52b41d319408109604009c0cc0510462ef05c14d0f107939556d23800500919b0273aa19001a02a58b00f0d70374c35ba06617051a53b60428b13801334d5400000ad09a4c139149426600300400704109011405501b56326734a00e0bc1591300ef2b20000aa1ba0dc2c91bc0a703e0742281a00c60830c403606a0003023002f63df44a44607119b4fa0cb05b35d1de0993cc1144903880823860922b70f802e49238a0a81a52a605501b56326734a1861932891a827b5ae02f0602b60675bc0bc0001f41860db2c90a71844041f32273dd1ee0393da17003d1ad1fa0003023002f62fc2fe6ce0c602a01a10b3d51ba32e1c856326734a00e0bc1300ef17000100a0232b20c60000aa1ba0dc2c91bc0a703e3011903af0d100500900a1870033b93b611f3b41300ef19051a1c82b253b0046040105da0bc0085e401100e2055400000ad0231590000aa1ba0dc2c91bc0a703e3010740c604f00103104201a02a2194032513f415c0b107b1a80350c827b5ae,
0x151a0570c82a22103df03517c3410342b603203e0200fd4570174c149426605e09c04017d2dc0192b756d2381701300ef10200e26905a1910015ef00f19b0d72b20000aa1ba0dc2c913c10b2db05501b0dd19401a02a56326734a0bc2b25ef00f0000aa3390dc8de1bd0a722710200c01c0e504c08b1bf1020ce0b107b13c2d20810f30a91b43ae5e80922b70602b609a4c11300ef3da05241e4985c00bf33f3b800000700e00529f0131c605a26900938d00100f04003a56d2380200444942660350392a22102b261b1590d70000aa1ba0dc2c91bc19b1d71721a004805657041b03629433203104201a0770551900eb1c51c25d50f451a05704701419b00519105a26900938d00100f04003a0200440350392a22100d703204349426605e02256d23861b1590030043b90000ad00700e1300ef1a42b20000aa1ba0dc2c91bc03e1c619c0000192b702d5bc05c0e400600816009004102c14120615c0fa06f0e501c0c63aa0ae13a00102702106a3c411603a56d2380142a221011f4c35ba3c100e0bc0001ba94a22a0db2c91bc0a544907407118422903b3001f03345fa1c55632be2045d105603903a04109006506332506b0142a22100b802256d23806c03f57041b0060082620025140bc0160000aa94a0db2c90a507407103b1f119b01a0360540770550eb3c100e0ef1bc00500938d00100a04003a0200440350395d50bc1900f451a0570470142a221019b0030043b90000ad02303204349426605e02256d2381c80000aa1ba0db2c91bc0a507403e2293011c211603a56d2383c40142a221006a07411f4c35ba0000db0a50712293011f03345f71bc02c1451dc2675630000db0a52291f34811905632be04119005600500938d00100a02304003a0200440350391c80ec09804349426609006506332506b0142a22100b802256d23806c03f57041b0060082620025140bc0160000aa1ba0db2c91bc0a507403e03b3011f119b0030040410551190000780cc0c30f451a06207701a0361a004819b02203f05657041b0570470140ec60611a09011400519105a26900938d00100f040,
0x10030043b90005780232b20c11c80000aa1ba0dc1bc07403e0a73010dd38a04e3d94b34920800750003390db2290a730106f4450ce1a004805611405403601a07705504106418c11c0140030041190000780430cc0220c303f57041b57809d0dd5632671cc13c02f1300ef00500938d00100f04003a56d2380200444942660350392a22102b261b17b0d70000aa1ba0dc1bc07403e2280c112c0ce04f0010680354c53a10640410031a411401a02a2a22100050090c13f219b1992c24cf5d25d35d45d52b400f0d71d353b00431651a1943260103b154032805501b5632671cc2f05780000060bc2a334d14209a4c138302f0130602b60675bc0922b72b21300ef39d13c09d0dd0000aa1ba0dc1bc07403e2280a717b04f00112c16717b1a75930680354c53c613c2a22102b22450000aa1ba0dc1bc0744043df1f30a747044a17c3001b206f0391a427b0c803536b2b95f20c41140830362a22105ae0602b60675bc0665ba4c30370841f200100f01a02a56326734a02f0bc0001f41ba3390db1bc0744042270a73001b20710c13a12902a221032601057831f3285143250602b60922b70675bc06404105501b56326734a02f0bc00300415600500900a1a40c10690001f41ba3399140db2c81bc07403e2270051f30a747030119b0b107b1a804f0310420350c827b5ae0602b60675bc0665ba4c30370841f200100f19b01a02a56326734a02f0bc2a22100001f41ba3390db1bc4042270051f30a73010711a40120025140bc02f2c82020a838a49208007509b0e82711b00823884900a10760b011b1001d20991de35d07f05810a0a70003390db2270050a70711b319b0030042542045d117f0310421a004805657041b03601a0770621140f451a0570470140320433925632671cc02f00500938d00100f04003a56d2380200444942660350392a22102b261b1591300d75781710ef13c0000aa1ba0dc1bc07403e2281f20dd0dd2b219402f0000aa0dc2271f20a71594a20cd0794c302605d35753c00206b51406c0a20481983b502d5bc57041b0890f20030043b90000ad1820070bc0f4,
0x11841bc18222903b0a507144a3001f033417c0dd06506332506b0b80620060bc00801641206c0f415a0da0db0550001f422a0744151ee5c75c95cd0715c40af15912c51a0ef3914942660d139d0af0d70dd0550eb01b56326721b31f0031091190000210174c10192b702d5bc2b25931fc13c0c10000aa1ba0dc1bc07403e0a70b60b60160003399140db2c81bc07403e2290a71ba3001f10af02025d0480a206c07e12757041b07508003e1263912eb51a2365da5e401120517051558343d51849e3a02df37908905049038803308508d3091be08e02e49238a04e09f0a60060081d21000120025140bc0970a50f605b35d1de0184ce02d5bc19b0030043b900006201b00500900a18557839d01a02a5632671cc0af4942660001ba3399140db2c81bc07403e2290a73001f18de0b65f21ce0e617e0090ae04f0010680355891992c25cd5ce5d02eb51a2b45da5e40112051fc13c26a2a22100b65cf5d123617006b17b3f258b1b100a0370060bc00816005d0264c35ba0150702ef0000001ba3399140db1841bc07418222903b0a73001f13de06f8de17c19b0202d300f15e10c0480a206c53c00257041b03e09809308f0450111371201295b15140bc4942660001ba3390db0740a73001f106f8de1b24460033e117b00c00100a03104213209b07508049238a04e09f0a60d90b00760a149038803308508d0a710a05807f35d1de0184ce02d5bc17b0030043b90000001ba3399140db1841bc03e1822290a744a3000711854c35ba0150702ef0000370841f200100a3f20001ba3399140db1841bc18222903b0a744a30007117c17b13505049039e08508d2ef39d0700f40f702e49238a04e0fc0174c10155ba4c302612d0550eb01b56326721b31f1fc0030043b90005780210001f422a0db2c803e2291ee0a72261e81f012c00d11009f04e38a49202e0b510f0850333884900501030033b90004ce00402d5bc0181de35d05b0e20000aa9140db18403e1822290a71e90d135d1de0184ce02d5bc1d139d0eb07f0582240010d10ce0e02330174c103115000500900a18521b31f1fc13c,
0x14bd05807f35d32001a02a5632b53770d70c10ef0dc3240a84bc35702f0665bb0824bb0dd0bc0000aa1ba1bc0a72271570e817a0f92ab3392130de27312a33a5782ce0001ba1be9141bc44444644a06f3de3d83da18512e2d415700107a06f01f2cf00a02003e1260610001f41ba3399141bc0a75b45b65b85ba5bc5be5c05c443c44044444644a0743d03d43d83dc47f2c918410200e19d4c13c15bb0bc32400022a0dd0db0c10650633250b809c04017d2dc0192b756d23806201b56326721b3b15400030043b90060bc53c00206b0c803517c3410342b62a22102f000039d18206c0a20481983b502d5bc57041b2b216912e2a31e55d71300ef3e201332c0c126905a1910015ef00f0d753221117b13c0000aa1ba0dc0dd10202f0000aa3390dc1bd0a72270c121b2675632f531f00301e5401fc0043b900053217113c0dd0ef2b226905a19100100f0c10d70000aa1ba0dc1bc17b02a01a10b3d500100f1ba32e56326734a02f0bc1300001ba33922a0db1bc0750a72280dd0810f30a91b427404f03104201a0770620b107b2322940de2041145d10f451a0570470143915632671cc39211e05657041b3da4985c00bf33f26900500938d00100f04003a56d2380200444942660350392a221061b0b65ea39602f13c0602b61300523b80001710ef17b41e2b20d70000aa1ba0dc1bc0740c15ae0991de35d05b0cb1d55fa16a3285143830135e80922b709a4c10602b60675bc4a24c30260b712a23e2940de05501b56326734a02f1591300523b800017141e2b20bc0000aa22a0dc18403f17c0a70b600c03104213209b0750b20f849238a04e09f0a60d90b00760be0c249038803308508d0a710a0580e70cb35d1de0184ce0dd39d2e35d53d41a004805605403601a0775632670570af51a0ef0eb21b31f0031091190000210174c10192b702d5bc5931fc13c03204301402203f57041b0c100500938d00100f04003a56d2380200444942660350392a22102b261b0b60d70000aa1ba0dc1bc07403e17b4c35ba0153c411603a56d2380142a22101f23f20702ef0000001ba1be9140db,
0x14784800da0a75ba5be5c006f0393dd30112e2d400a04c06f01f02003e1260610001f41ba3399140a75b45b65b85ba5bc5be5c05c444044444607406f18441247f3dc12a1a715658c0294132912cf5e500f0374c34bd05807f35d32001a02a5632b538f41412a12412e51a00700e3770d71301570c10ef13c0000aa1ba1bc0a72c910201713620e3234941020001ba3399140dd1bc0a70742292c91f41f31b412a1780ec1086093020a33aa15613637000600813b60700251461100e0bc16938f41416f24210457b1ed0334bb24402e49241802614502c3242cf00a0840374c34bd05807f35d32001a02a5632b506e57f17b2f158c3440000155bb0184ba2910001f41ba3399140dd1bc0a70742292c91f31b447f10234312a1410bc6050013ee1b513845002700a0130155bb56d41a0190510460480a20c35704c002d0940b31780ec1021d312e16f2423133371ed24425e33802e02614502c32405807f35d3200760a14904160750804924180840374c34bd01a02a5632b51211610880184ba1221b308d0334bb0d21620a604e4bc58c14b1e62d02910001f41ba3399140dd1bc0a70742292c91f347f17d17b18f12606113403e0203c85f21a73c231800e0bc0ae04f0013f20680354c51ca0a300a3aa5931562a232f0001f41ba3399144701bc0a75b65b85ba5bc5be5c05c407406f40440c41003e0392c91f347f3de17c1695f233018318423b3320001ba94a9141bc07406f2c93002f61830a301705907a0032f10000184ba0043b70155bb0334bb02c32432349410206938f41408735f32107d49138901b05807f0760a10750805e500a0370c10a301a02a5632b50f605b35d32012801608905049041608e02e49241805d0264c34bd58c0294130001f41ba3399140dd1bc0a70742292c91f112e57025b04810c0c54054c006707e1270021e300d21c0b90591a62245143b154008b3020001bd01c02804c2d406f01f02003e1260611ab10251a06938f41405b08735f32105007d49138902e02601b0760a14904160994ba15b4943231c012e0010070750804924182cf5e500f0374c3,
0x109b0e81f20010051970e20e70582cf00f0001f41ba33947247647a0741bc0a51f206e1f01ee1b844a4460de4ce02d4c057003f15a0184ba1ca06e57f03438c2a252638f41435f3210f451a0da0223d656d41a0191581885400334bb0155bb35d32037a0040de29400002102c32413c0000aa1ba0a52c91842291f01ee3dd1820b31630ed0d800d1010b31d81150c303f5704c00675ae0994ba0cc02256d41a0920bd0c001200251416b1401b206038c2a20390353c800109f00500900f1574904164924184c34bd3770c10dc3240200440534cc53b60428b13801305f4135403570033b800011e0bf33f0d700400705907a07835051a38f4144043915632b50bc09812800e0824bb0a84bc0665bb0434943231c013c1300ef61b14b0000aa1ba1bc2c91842281071074ba3241c057b5bb4c057005604807109e41a0dd56d03a0400960810d70bc1300ef0000aa1ba0a518422806f1b309f09b13200c0d90b00760be0c23b714303d2f948255020b3d512e0750b20f809f0a62ef0700b708c5e54930c10ef13c3c200400e0bc13a00102711200a3aa12a1d71722940000001ba33991447647a47c0741bc0a52c91843de3dc4491f303b18207115706f0e501c03d0270ae18016800094a0743dc4490713002f61b911209b13200c0d90b00760be0c23b71123aa0830360750b20f809f0a62ef0000700b708c58b4930ef3c20fb00e0bc13a00102700a12a0310420001ba33991447647a47c1bc0a52c91841f303b18241407144a12e08406a07408c0b73b710200033991447647c0a51f303b41407130112a0761510d30be0c20003394760a51f307130140b10209c04023900900109101c0282d412e02003e0780cc56d41a0190510461812a232f12414512a51a06938f41405b08735f32105007d49138902e02601b0760a14904160750804924182cf5e500f0374c34bd05807f35d32001a02a5632b53770d724949432319d0c11880040dd5400005321711021300ef1570000aa1ba1bc0a714b12801608908e05d0005ba5be5c03dd1f114512801608908e05d1241560001f433922a472474,
0x12fc3002f65903de17c09e0060bc00813e0d21620a604e4bc1885400c414200e15e0fe09e0480565704c002d4ce0042f10000155bb0184ba03d02700a0832c12c03f20003399140dd1bc0a52c91842290713dd1826d23002f61b30f357005604813f4c002d4ce5a10184ba1ca06e57f0de04f00100a0810f30a904003a56d41a0190001ba3399140dd1bc0a522903903e0711824181b83010f70390350b107b2a238c0340003390dd0a52290713015904160de00c00113209b0750b20b50d90b00760be1030a710a0580e70e212d08c5e512e51a49041649241837a0042f10000155bb0184ba1071120200443aa00713b6070060081086090025140bc00e12a3915632b50f74c34bd35d32061b14b0053770c10ef13c00900f19e0000aa1ba1bc2c918406e1f047f0c60c60273aa1433321f50952f920b3d500100a0de06a0051970001f41ba33991447247647a0741bc0a52c91841f206e1f01ee3001b83de44612e0060bc00813e28d1960750b20b549241814216601941a56d3d635d32002d4c057003f0db12d51a37a08c5e506a0fa0ed2f10155bb0184ba09014d05c02c3245f200f1831843770d70c10ef23b3324c34bd0882160b361b14b18800413c54000000700e1070000aa1ba1bc2c91840711f01ee3003dd12a04501108f0931371201290ba0863460062a61605b15140910bc0009140741bc2c903903e3003dd1832ff3de3da0ed00c13209b0750b20b50d90b00760be10312d08c5e54c34bd2194032510155bb0de51a35d32049041649241837a01e0294133915632b520b1cd02c3243d500101c40261b14b05907a0ed18800454000010700537719e0c10ef13c00900a0230000aa1ba1bc2c918406e1f047f3010f74c40580e70e20760be1030750b20b512d08c5e50de51a35d32049041637a01e0294134c34bd49241820b3d500101c0e502004400537719e0c10ef00900a5493550334bb3dc04c0ab0530b361b14b3915632b51880045400000231fa1ad2510155bb0831cd02c32413c1070000aa1ba1bc2c918406e1f047f3013dd0ed0f41350be0760b011b0f70b2075,
0x10160bc0001ba33991447c0741bc0a52c918440641003903e0711f13e13dd3003de0ad5e549308c05d3b90001072360160ad06a0fa0ed5f200a18318423b3320001ba33991447c0741bc0a52c903903e0711f13dd3002f63de1830f13234945f101705907a0000dd0a62c92290391f13343dc0b100d1101620d21a500804e4bc3ad4ac2f308d1b31223860bc0160b802256d41a0190a606207701a0420310f72f10184ba1580155bb0b15632b50334bb1880045400000001ba3399140dd1bc0a52c91842290711f13e13013dd0c60881611210fe00e2ef0f10790001862c91844064100393e11823de3db0a60450112882a51a513712012900600816005d08c5e53b944e1bf0951f500100f0a635d32049041649241809014d05c02c32401c0e504c0200444943230170ab0534c34bd5b15140160bc0001ba3390dd1bc0a52c92290390711f13e13013dd1830b12df0fe0f60e705810a0a71450be0760b011b0b207509b0e800033947247647a0a58de0711f13e13dd3de1b30a62ba2a201406b0860ba00022a0dd0a52c90391f13e008322330e31002941302c3242376111f400600813b6070025140bc10308304f0010f30363aa0f72f10184ba1580334bb03104201a3480b361b14b07a0590053770c10ef00900f19e06e57f04e4bc0155bb0530ab0173234940c618800413c54000000700e1070000aa1ba1bc2c918406e1f009e1ce0b13d300f0350392a22ba0860ba0fe12116108812800e1221b308d0334bb0d21620a604e4bc04003a56d41a0190510461885400480565704c002d4ce0042f10000155bb0184ba09e02100033922a0dd0740a52c91842290713dd1822fc3002f61b25903de10358a0025140060bc2a41f90008de3de3d03db3e10fe13d04003a56d41a0191580334bb0480565704c002d1791151420bd0c001200239046708f0930060e31b60115b151400e0bc0790f12ef04e4bc20b2f903d02728e2fa0b10350392a238c0341ca2f10155bb0184ba18800454000006e57f3d55ef5921d942240813802941300100a0131eb0003399140dd0a52c91842290713dd182,
0x10665bb0824bb0bc00022a0dd0a51842c82271f303e0390812ef00039d08d08507000300408110206f00033991447647c0a51842c80718de2911f341303e3010865011a63930bc39d04d0100b905933e31f3440009141842c88de29141303e40a41003908108406a07408c0b700033947c0a50711f330141106f35051a4043914943231c05630bc1061751280824bb0a84bc0665bb15f1f34952b50c138f4141300ef0295934130dd11e14e1c10135780070ca0bf1540d761b0000aa1ba0a618503103d0272c12c03f20312f10155bb0184ba0a300f3770c10ef01c02810506f01f0200444943230173aa0830d761b14b0ed05907a0a618800413c54000000700e1070000aa1ba1bc2c918404f2774530b15f200a0001ba3399140dd0741bc0a522903903e06f3001821b82fc2fe1b20310862e72773b004f0c40d50310ad03d0270ae2fb1171680b12f10184ba0810cf09604003a56d41a0191580334bb0155bb0a300f3770c10ef3aa09e0d761b14b18800413c54000000700e1070ed0000aa1ba1bc2c91843dd0a601200251416b1401b20c00bd0060bc0e316000e0a60001862c91844064100393dd1823e33e13de0862a20390350e61ce2ba0860ba00033922a0dd0a52c903906f2ff3e004f58002c32403438c2a203903506804f02d4c05700560480710d052f41d3655b75605aa51300c00100a0184ba06e57f26a2940005780001ba3399140dd1bc0a522903903e06f1821b21b61b80b12f90620775632b50b334861b14b01a0a300700e54f5f21cd02c32413c10737f2d82d90ae4b500f0d73d550f2330ed0000aa1ba1bc2c91843dd44b0ad03a0401170a956d41a0191580334bb0155bb0530ab0830003390dd0a52c918422903906f3dd30109e04402001f04c4943230170003390dd0a522906f30141208305c14d0903103a56110bc0294130334bb04e4bc02c3240ad4c34bd2f10155bb0184ba0c60053770c100900f19e0b15d10830ef61b14b18800413c54000000700e10709e0000aa1ba1bc2c918406e0ed0450112882a51a51371201290060e31600a60000f13aa5b1514,
0x10a71d41310120a53250b802256d41a0190510461a618831f0060bc00807e12726d2bf09701606c03f5704c002d4ce0040210184ba01e1e61fc00022a0dd0740a51842c80712291f117d08806c07e1270025141e33570890be0760b00d90bc03f5704c002d09410100d23a00c13209b0750b208e1a500801606b0142a238c0343c703304e02c05d08c5e50c10951f54c34bd08835d32049041649241860f02941339d2f101501808120a0a400100f0d724922f4ba57b4bb57f4bc5bb32404f1880040dd54000017103161b14b0861300ef0a30000aa1ba1bc0713dd1b817c0a60060081d21000f60e705810a0a760c0110890be0760b011b08e0b207509b0e85b11a60120025140bc0970a50163f200033991447247647a1bc0a51842c80710392c01823001f11b308810109402d4c057003f0db00d39d0d805101941a56d3d635d3200f452638f41435f3210470142a238c03437a18619324e04d01033d04e33e03331f0294132f10150181e251a02c61b39149432322f4ba57b4bb57f4bc5bb3245632b504f1880040dd54000002103114b0000aa1ba1bc2291f008657005604817f00100a20c0de1ca06e57f5a628f4c002d09410100d0d80460510f739d2f10155bb0184ba01c0e504c1883765400000001ba3399140dd1bc0a51842c844907122941230108132b11200f3770c10200440884924180a635d32039d0864904164c34bd1ab0824bb0665bb0a84bc0780030040810ef04f0313b800000702f11e0bf33f0d735051a38f4144043915632b50bc09815b0434943231c00dd61b14b0000aa1ba1bc0712270a30840951f500100a08c0b70a30001ba33991447647a47c1bc0a51842c80711f341303e0381b21b80880cb14c0883f20e705810a0a70003399144721bc0a51840711f318230003b1b30a60b00d900c00100a1320e809b0750b20f80fc0760be0c208508d2ef00039d0700033740001ba33991447647a1bc0a51842c80711f341303e0381b84100a34c057003f0c34050b90590780434943231c039d06753c0022ba2a201411c3c61a631f09d3441ab0a84bc51435702f,
0x137107c2f100000091433832c32e33033233740640840a40c40e3dc4104141842c07070315b00300fd1330984c13065a359243a1af05e02203204349426604701411603a56d2381760392a22105d157041b2b23e600a0071e41532eb51a5da0bc0085e401102b0dd20524561b0310000aa3380dc01c1cd02c26737f36456301b0620650633251a309614a23800600853c0021a20681252105140bc14407120141b3e651a00500921502b1301592455920490b401322d5c05b000a17101c2b20dd0000aa3380dc0a703118c07b0e60900640410540d50e104a26756301b0620650633251a309600600853c0021a206801d2b65140bc14407100340a00411900000702b04c01f0a91170252b70c510c0385bc2830304c10050094df3e02a221056d23857041b4395d05d15920490b401304b41e3e600b24551a00c0000aa3380db0a722b01c3775ef00f0d701c0c10ef0dd0000aa1ba00c1d41310120a53250b802256d41a0190510461a618854031f02941300600807e1270025140bc09701606c03f5704c002d4ce0042f100001501800c0200444943230830053770c10ef00900f0d708124922f4ba57b4bb57f4bc5bb3240dd04f03102161b14b08608c0000aa1ba1bc01c0390353c82d73f233201c0282a238c0343c71fc0184ba0334bb04e4bc02c3240001ba3399140dd1bc0a51842c844906f22930017c00c0960cf00c01c0280d00710480565704c006753c04003a56d41a0920bd0c001200251416b1401b206038c2a20390353c800109f0310200444943231c035702f0665bb0824bb0bc13061b14b0053770c10ef0dd00900f0d70810000aa1ba1bc22808c4945f108c5d108632322f4ba57b4bb57f4bc5bb3240dd04f03114b1711300ef0a30000aa1ba1bc07108107519628d0b208e1a500801606b0142a238c0343c702941301803304e02c0a74c34bd03d02708102004449432324922f4ba57b4bb57f4bc5bb3241710ae18016832b00f0a60883770c104f0310861300ef0a34924180dd61b14b0d70000aa1ba1bc0713dd08c08406a0fa08c05d00033947c0a50711f12ff3db,
0x151a1700d105322e07a00340a0192b70174c10043b900000700e03203e02002811108613002300500904659200f00c0314942660000aa0a70db0741841f02262c907c0400961a30bd0c001200251439046708f09309c0da0f415a0a20480711441420060bc0081600790cd0155ba4c302612d51a57041b39149426656326708100340a0192b70174c10043b90000e115007c0e000500904659200a02100c17002300e56d2380310000aa0a70db0741841f02292c93dd0860060bc0e313e0d217704e38a49202e0b514200e1440710480a20db57041b03100c0000aa0a70db06f22903b2c93dd3de1e908100600816009004119c02d5bc05c0e414120615c36016719711f3c100e0bc00340a0192b70174c10fb02c3b90000210001bb0db22a0741842294462c93dd5fa07c5e95b10b602307c2a221032500600853c0025140675bc04f00760611a1140602b60922b715600500904659200f0310dd05501b56326734a02f0bc2b21590000aa0a70dc0741841f022707e2901991390d41a13662ec2051d353b31651a3a13260103b15403282f000002b00c39d09d0640410030fb1560310000aa0a748330106f1841f01f32910054142c803e07c0035e80000fb0410900009141843dd3df3e13e30384142c904f01a0420e111402a56326734a0bc13018702302b00c0310000aa0a70db3010710461d533657800702b01c0ee1b707406a0540365921e910a0f50950243c50050093f600b3c00490b401339f0310304c101d2b60252b70385bc04b41e00c0000aa0a70db22b0233f80bc0032f10fb3120000230001bb44d44f4533010714064104143d03da18401c5b00734133065a359243a61b0460d65d05ce5cd5cf5d13e600a00702b24551a00c41401c0000aa3380310050093fc59215224105d5e51cf0890281110303230f026649403e0312961740a12291230800aa31f2f10000bb03714709814505049041602e4924180264c34bd5931460a038f4140d614802a5632b52fe1db35f3212fd07f35d3202ff16549138901c5d13e600a00702b00c24551a0000aa3380a70461920030fb3b7,
0x141e2b257802104607e0000aa0a70dc01210b18906201b07c01a02a5632671cc0232b207902b0dd0310120000aa0a70dc18407e5632673c15ba4c303708415224102a01a10b18913b60700251435707e0230890f200340a0192b70174c10043b900000700e0462b207c0bc13c0120310000aa0a70dc1842c907912c51a3914942665632671cc15917002302b0dd0d140a0000192b70174c12320790210342b62b20460000aa0a70dc1841f007c04501146b2ed30b46a58d07c4cc02957a38f1ef05319551a15917039149426601500600813b60700218910b01a02a5632673c15ba4c303708415224107e02300340a0192b70174c10043b90000070462b203101213c5b151400e0bc0000aa0a70dc1841f02c90793cb4a20cd07900a17137e0f503100c0000aa0db22a07503b2c93db07e3860bc3351b935f0870e93884900501350f40da0790cd0155ba4c302612d51a17002303203e0200fd13349426605e09c04017d21a13c01203156d23800340a0192b70174c10043b900000700e0462b20000aa0a70dc1841f02c93dd3e307c2803b800017111e20f05a2861590490b40130c803517c1ec0602b61300230dd0120312a22102b20000aa0a70dc22804611e20f05a16417300500904659200f0dd28603115913005214e1c101357817102308c41e2b20000aa0a70dc07401246734f36938601200251416c0c00bd0060bc0081600e115021b3b154007c0ce39d0862d14942660e00030043b907e56d23800500904659200f03140a0001710192b70174c11300232b219402b0dd0810000aa0a70dc07418408c0060082022121ea17a0f90fc5923091be0120025140bc0970a52ef0000703601674b400300400702b0001bb07406f18441303844644403e2c81823db07c3860bc00e0890f207c0001bb0a70db0741f13dd22944603b3e32c90860961a300c04009c0b80310000aa0a748506f1f13e207e3600cd0791671970001bb07444603b2c93db07c12c51a3914942665632671cc02b0dd0d140a0000192b70174c123207c1710342b61300232b207e0000aa0a70dc0741841f00811ac,
0x10174130120000aa0a700a04c37107406a0540360ee1b73543fd2551db35f3210d31510760a13d84001ae1654913890f919607508001e5400001712e608a0a005807f35d3205e503701a02a5632b53d154100a0e511102003e0980050092d149432319d01b14505049041602e4924180264c34bd12451a03c03b04659200f1ef38f41401203100c0000aa0a718401705907a01718800454000000713009a14505049041602e4924180264c34bd12451a03c03b04632301249400a12f60428b1380135da0bc0085e401100e2050000aa0a71842c901b00301e5400002e608a0a005807f0043b707406a5e50370d31510760a105403601a02a28704821e03e12639106905b35d32008735f32107d49138901b5632b51715924120051ef38f41400900f2d103114502e49241835702b00c05d0264c34bd08905049041601212451a03c03b0460bc0000aa0a71842c647f00a31104c13612651a06113434405b35d32005002e08735f32107d49138902601b5632b512802b2790b00760a14904161ea09b0750804924180f50955e50374c34bd04600500915659200a09d1ef38f41429101200c0310000aa0a71841f303c09814505049041602e4924180264c34bd60a0312830050092e600b06d4ba0245bb04a3245a300c0734130f451a0e908735f3210ea07d49138906101b5632b50e205b35d32029134459307c0120000aa0a722b03b05907a3710ee1b706d4ba3543fd28157b3d84002e957f0f919603c4bc31f3fc08900301e5400003040043b707406a0245bb0d315103b4bb05403604a32400500902811160a03112606938f41400702b14505049041602e4924180264c34bd0f451a0e908735f3210ea07d49138906101b5632b50e205b35d32007959200b5a307341301200c0000aa0a722b18407c12802b12651a03213434405b35d32005049041602e49241808735f32107d4913890264c34bd01b5632b513649d09d2790b003b4bb1ea09b03c4bc0f50950245bb00500915603159200b5a307341329101200c0000aa0a722b1841f30790c10230120000aa0a70db04614e1c1013052,
0x149426605e02256d2385632671cc0172b201202b61b00a0310dd0000aa0dc1841f03dd01b34a26756313001719007701a0d50545920e105504f06506332500600853c0025140bc1440710480561a20680350391a309604003a0050490b401305a26900900f03101b13c11900000700e0780cc0c303f57041b0f451a0570470142a221003204349426605e02256d2382b261b00a0000aa0dc1841f03dd2c901201a0360540770af0eb3c100e1bc59200f1d90b401313c5d50bc03f57041b1901300170120f451a0570470142a221003204349426605e02256d2382b261b00a0310000aa0dc1841f03dd2c907101b0af51a0171c015b1d90b401304f0602b60922b711900009d0780cc0c30320434942660142a221002256d23803f57041b07701a0420e111400c03156326734a02f0bc61b00a0000aa0db1841f33dd2c907122701200600841503100500928300b0490b404b41e0304c12620020f451a0570470142a221003204349426605e02256d23861b00a3f00135780070125140bc02b0dd2b20000aa0dc22b01718c07b0e601d2b604f5f15d14942660640410540d50e14de06206506332506b0142a22100b802256d23806c03f57041b00340a00411900000704c01f0304c10a91170252b70c510c0385bc00500941503100600826200261b00a0175140bc02b59200b0490b401304b41e2b20dd0000aa0dc22b18401206506332504f1110280304c11a30960252b718c11c06404101200600853c0021a206801d2b65140bc1440710385bc0050091490310033f000411900000702b0780cc0c303f57041b0f451a0570470142a221003204349426605e02256d23861b00a59200b0490b401304b41e2b20dd0000aa0dc22b1841f00170e10650633251a30960252b700600853c0021a206801d2b65140bc02b1440710385bc0d505459200b0490b401304b41e4de03161b0230551b10000aa0db22b1f306f4150122d14943231c00050092e608a0a005807f35d3205e500f0374c34bd01a02a5632b51ef38f41403112451a29134404612802b00c0824bb0a84bc0665bb13003b029593,
0x132319d01b5632b51881091fc0125400000210000aa1842292c81f000b30e2230450113ca2ee30c6070025b15143100184ba0294130334bb04e4bc0155bb05c14d09018900b1cd02c32459200f0490b401305a26900a0060bc00814228738f41400c03118800454000000700e13001b0170120b90ec0000aa1843dd4532c901a1c015b0000dd3dd2270173f959200f0490b401305a26900a0ab0531f400006e57f04e4bc0155bb1301c43245085875372370630651ea13e0f51600e10060bc00814200e28738f4140120723180310b90ec00c01b0000aa1843dd4532c96d258e03900b01c0ee1b707406a0540365921e910a0f50950245bb0050093f600b04a3240490b401306d4ba5f318b01261b01701a05a26900a03100c0000aa18422b01b57005604803161b00a4c00120380000aa22b45201a56d03a04003161b00a41a0120250000aa22b44e0171bf0980f40570470142a221003204349426605e02256d23808b40c0dd51a05a26911e14e1c10130bf33f03161b00a2b257817101701a0000aa0dc01206404118c07b0e603503900340a00404f5f15d106506332506c03f06b0142a22100b802211900017101704c01f0200444942660a911704003a56d2380c510c04805657041b00500941500600826200261b5140bc02b2b259200f0490b401305a26900a0310dd01b0120000aa0dc18401a0dc26722256307701a0620d50545920e106506332506b0142a22100b802256d23806c03f57041b0050490b405a26900900f4150dd03101300600826200261b00a5140bc0162b20000aa0dc1f141501b01a0360540770af0eb3c102b1bc5921750bc03f57041b0050490b401305a26900900f0281110dd02004419013001709a01b4c10f451a0570470142a221003204349426605e02256d2382b261b00a0310000aa0dc1841f00120650633251a309604003a0e10d500600853c0021a20680350395140bc14407104805600500903605459200f0490b401305a26901a07705504106418c11c0033b811e0bf33f0041190001710780cc0c303f57041b0f451a0570470142a2210032043,
0x10060005f501938900600073701857f0060005f30154bb0060005f101432100600073301357b0060005ef01232000600073100f4ba0060005ed00c41400600072f00b4130060005eb00a2b200b0000dc00600d1103733d94b33bc26449238a0a811d0062a334d0c116a56e3554b151731a4903880823570665ba4c320d2e13192511420675bc5694082f125f2ef05c3f73ec0105e95b15145e80000922b70602b609a4c13ac1142081cd37f2e41dd56326734a02f0bc13005241e03d2532fc22722629214f1715315bd3ee02710d0055ac51f0df6050130015ef19a10e1a94ef00a0c95775c021d0034f031e56d2381b82a22104b95725be0c74942660020000db00b14f1bb00209d1130005d21f300a3a30020001ef0033914943235632b535051a38f4144041c01063de5da0bc0085e401120508a13007312b18e00500916417359200f0490b405a26902959341301211e14e1c101357800702b00c0030bf33f03161b00a0000aa00205907a19d08359218800454000017113001b09a3230124940440200281110020050490b401300c05a26900900f00b03161b00a0000aa18400337102c32410457b0334bb06e57f04e4bc08331f0294132f10155bb0184ba09e61b18800454000017113001b01701200500900b59200f0490b401305a26900a03100c0000aa1843dd00200d0534cc53b60401043c01120516d07006f4c34bd10f08d0851024904160033b811e0bf33f35051a38f41440439149432309a5632b510617515f2ae15d40211161b13018801254000000417140759200f1d90b401301b0062591086090025140bc02b00c00a0310140000aa18407100b04501108f0931371201291a20de1ca08839d2f10155bb0184ba18800454000017106e57f00600841561b00a00b13001701201a04821e01b15f20a13359200f1d90b40310135b151402b00c0bc0000aa1840713dd01410109402d4c057003f0db00d39d0d805101941a56d3d635d3200f45265dd35f3210470142a238c03435124918619324e04d01033d0155bb04e4bc33e0334bb31f01e1e251a02c32461b00a391494,
0x10006d00020c70050020005c300020700000400041200649400800047e00500501601800700007000144c00900100055700032300600000073c0080d400801a00006f0070170060070003dd0091c00060070005f900036c00900002000057f0080ff02200a00e00801f02000030000b1300210080002260072cd0070010003cf00048f00000b00036d00a02900000a0002290082a800000400054900757802200100003e00459300100040400000d05c2081cd20b1890dc01b0131e731547e40121828201501e19f3143d73fe2781aa01201d1185690223533fb1e809900c13002102900a01c0050180d436c00902059225c53b0236040005400042b40075da0bc0085e401102b00f20501a0160001840015e40115da0bc00809120547703d00101024f2f82f72f62bc01824800902001601a0001841ba00f2ef5e95b151402f0bc15505320715d2ae09900c0820140a801925f2514031c30a420a1c70c74943231c000600200300f0050d453b02360400005f13002102900a54000418d2bc01824800902001601a0001841ba3010100100220002cb00000002200018700400402200003d02317102100091502207301a00a00022b0215ef0070160001bd02026c00e0020001f301f0270070003030010010070001bf0090090070000730182e401800300044a0132e101300300044600f3bb00f00300044201e3ba01e00300043e01d34701d00300043c01c16e01c00300043a01a10e00300200007501642900300033700e19a00300094b0070ca02001f00400e0001f40030161fe00309d01a0180070001f491500e53b31601000e1bb1fe00301a0180025400001d301601f00401c0001f41849140201fe0033c20bc01a2360020180001f403c8de01f18a01c0001e901a1dd01a0020005c401820d0180020005c001331b0130020005bc00f40b00f0020005b801e26301e0020005b601d0ac01d0020005b401c56301c00048101a4c301a00047d01849101800047901335f01300047500f35d00f00047301e38f00b00047101d2b500600073f01c3240060005fb01b4bd00600073b01a4bc,
0x11c70040000030000002ae00200100044800415d00600b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 12 c_Sw_3 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨0, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 4 5 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (7 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (15 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 4 f_6 t → 6 ≤ t := lower_3
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (7 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_6_eq]; exact lower_6)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (14 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (28 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (30 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (28 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_104543__k10.Helpers

theorem PEqualNP.Outside.V_meta_104543__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366901364443304553641316288823296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366901364443304553641316288823296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104543__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_104543__k10.Helpers.lower_0⟩
