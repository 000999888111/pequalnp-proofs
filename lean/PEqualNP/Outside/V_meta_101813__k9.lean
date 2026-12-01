import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101813__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282346698105328679094003384155373568 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18442460929519044608 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4243120352 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (59616 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (64736 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [14, 12]⟩], 15⟩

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

theorem upperHalf : HasCircuitSize 7 f_0 9 :=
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


def F_3 : List (List Nat) := enc2 4 4 (rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x159c3800000000000000000000b340020600000166000000000002cb0000003e00000000000000000000000000005500b0001be0000000040a0000000014200000000000000000000000000005600066c00000000000000000000004780040800000000594b25642c700000000000000000000000000000000058c08000114000b1400000000b10002c3030b08a9800000b04002c00000000e2bf2a40000000057caf55e2bb0000a000151000000000000000000000004eae95c8000000015c2b756cad40003d40644c00000000ad159ab25620004719a2a0ac15780000000000000000ab8cc800000ab5562ab5540000014f000aa4000000000000000000000000000000000000005500015380000000000000000a981a2021bc00089000000000cc000000000cb8000000000005f54a658002a40000000000032aa8c000004020000000000000000000000000000000000015103c542650c9800000a8000000092000580af000304000000908014f9ff00064800000000178001110000000029e00000088000322000000003fc0000005d0000014e8005380014d80021e7f54d00032063cc71fc000a640029852ea594a800000a50002930000000000000000000000000001492915207ec00000000a3c600000aa00000000000000870000000000014e51c2fc00000000000001fa29aa34000000000000000000000000000000434570000004300014c0a82f8fc94b3f000085a8c0002f4000000002b4fb800000374a50005167d80000031a0000010a3ea0000000021200145149290630fa000000a254428750c0000028500000000284000000000002107cc0000000062c1da83000000a38005040000008d00000000000314001408000000014027f0000006e27e000000000bc3125193e80028a1ed3e0000000013d8a04f4000f9000310000002794f00013ba7620e510a1987000618001f10627c13a80000000000000000000001ef00050800000000000000000009d000000000000000000000000000020c0001d0000000000000000041400141032000342733dc9c9388000000006d80013e00000000000000000004e00e40002d4de7b53726d3d8000001853d6000a00004d8000000000007a8000000000000000000000000000208000000174d61e8000000007a4000da0007a00800004c79c001e60000000013f04a9a84f26900079400000000000000240000b000000000000000000004f84626830899c000003c80000000020614d331024ca000000004c8000001831582ecf18381162284e89c00098c000d9000789312614c0000000000004f52f800000784000000000000025e4ba00000000000000f00001b01e4000000000000013c17440411a5c4b600000000000000ef800156000000000006080013b0000006b8000000012d1de172000000000000000025900000000000000000000004b03586aa57274170002560004006a0892721e09c000000954550ff26e0aceea5400000000077000000000330ec000000004a64d8000000ea000000000006049a800000770548004a4600ed8880e826c4d0990005fc002514a093d270000009352624b0005f80000000000000000000000000004945f400000000768001d908e5f0ec000000000eb8001a600000000492348eb24810e000000003aa00123800000000000000000000000048c0007f0002f60dc002454883f4bd05b1f800000243000148bc800000000ea1d33a40d8338000009080000010c000000002f00000024108c000002401f63e87c8b8000000e89d039e000000000005dc000000008fc00000000738000000004d0bb1cd47c000000003980000023d0000002d0003960000023c000000000004760000023a394144002392ea5d0688000001cc001c9000000000f80a00000000039071c002380008dc681c638a5cc998cf38806c0a0150440340401200802401806,
0x1000000b89c30000000000000000000000000001b0800000000000000000000000000000000000000000001700000000000000000000000000001b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006be8d80000000000000000000000000000000000000000000000000000001af1c20000000000000000000000000000000006bad70000000000000000019c0000000000000000000000001adb5a0000011ab596b0001ab8000005bce09c04686fd19800000335191be2603dc66000000000000000000000000037a5b87b16d000000de16c2d6d5822b55000000000000000000000009e8c5aa3536a4d45a823069e00000000000000000000000000034e69ad300034b694001a480000000000000000000001bb45ed21a3b4668a214b50cb2d2d11a192f45cd089722d6824b5a033f00000000000000000dd12c2564a8949b92506e0938a81944984c0c91ea00000000000000dba2c4568a99f22936c5a11403067a59d9e0116760799d00024a210641b56724900533866ecd80000066acd199b320000019881300401c001233680140080e66089c05b2f000cb800000000001968000000000000065800000000000cac000000000000000065400000000000ca4000000000000032800000000000000c9c000000000000032600000000000000c94000000000000032464600000000644001908000000019031f00000000000000c7800000000c758e0000000018da26634c658c3171e800000000000000000c7366000000002cc000000003648958b00000000000000000000000000000000012212e3cc00000106000000320000000004e18c00000000000594538f2000000003150000004102a16e00000000362000000c53605900000044800000000000000000000003c4000000e40000000009a1c440800000130000000001100d000242000000210cc3c000000000000000001000bc380000000009000000010c4b0ef000000000ee0000002586f1da0000000001ec500007f12ac4c0000035e000000006246b9889ad00000000000620001878002c647c000000000000022300000000000000000000000b2888000003580000006e61c3118686d0ca000000000008847616200000000000000000360b61d6c3000000000000001ab1d4c2c0022000000000000000c280000000087c0000023cc24d530806a1acb0b07000474000e90002502c30660a000d48640843a18211c000000000000fc1045a800000c0d810000002d0531a800069d80b00000bfc5291b2c0000afafe34cbf4000e75f8000af04a03a000000005f68797d000000874000005f200000000000870000000000000000000000000000000000002f8436868000001cc000001a5000bdd7b0400d400000000000bd4ae95c0000017a219430000ad8932340010b80000000179a1642a000000000000000000000000000000000568000003480000000012418c8c800000394001a35e41a43e800428001788910c4bc000213000848000003440b85980000000177800000bb8522ed000000001a1000000ac8614220000000007e8408c2ec000000000a3000000000001c8000ac00000000000000000bac00000000680000000000017500000000174800000000001175d0b9c0000022cb980000041e0017283e41c0000000000067c0020d00000000000000000cf0c31840000020c0000017219d000000000000000000000000000171800000b8970800000001702df1c6180aba0b000b796ea0a4123896e2db0006716d0a21200016cad80000016b8005ac2c858ad5000b5104000000b4d6900000000103ad100000000156000b400000003e0301480000000070857000b3c8a8002aa0000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132000000000000000000000000000000000000000000000000000000000000000000000000000002625c9b1800000000000000000000000000000000000000d88000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x161c42d1400500655c0481e86073e0993200e034028e3a68a1509804001c798732c21273c028032ae0240f43039d04c6700701a01471d3450a84c02000e3cc399610739c044859d021273c839ce86255c0100500a839968d864a4ee4c9ad92230c360080d6124869b68f67280496aa58628bb00c2ea8b9c690498a208b9a1f2e282dc19039763c0b79dd7023665c8802f26e93caac4eeaad3aaaa4e6aa6ce9fb72a616668f370c6125f1b06fc4fa5b1206f44f65911f6f040a580ed0e25b85204e00e03487800a68a15098040de598bdab056470fddafc75ac65d7b1a766c71ddb20790c4dda31d76cc79e03230006bdbbf1e4225a80406d1861ac24c902011ec3986f2cc001bb8707185d5170080da3a0358499084e23d89a0de598003770e0e00b9a1f0101b4d486b0932189cc7b1321bcb30006ee1c1c1171416020368e80d6126421378f626037966000ddc383802de7740d27d3749ed1727f56be1c918000e09c93a2764f05e4dd0112165c88493220e33a0902821a6d8020050125a8018e061c21c0380d21e0028b9060006bf8f2118f65dce50080d687c368e8916776420ff63e82d8c20a84472a0ea382180448396a2125ac859bb0e25b9c08d9972201c318497c6c05204e4169da8ca7841a61e8d9f141e1ea8f9440de599ddb2056470fddafc768c74001af21c844bb8092d4044869ca20e5a88496b2166ee11a0b010014018e0a2e4190801441ea2106a87416a18028e3a68a15968d863c7758b0fe6244d58813461c21cbb00c2f2afd0980421e0000380de3eaf13c98f4ee6393a98d4e67ecba8732e6268b88992de2624cb1091487e4111b8fc69a3e15eafc5763d0490d402036b112f6ac037966000ddc383796f6dfdc3b94b3a7ec0890b0e441cb51092d706d6d00800a00c7010d45745ca180701a43c00000e3cc3d8b80441483107a88022424e39072d505d6980800a00c7010d45442d1451728401c0690f0000038f30f6260110520d50e81a0a0cf0100148301100638086a292166d484a27a2e6180380d21e0000071e61ec440220b50c05108a8841ea1d06a86416a1400212a68a140d27d3749ed172733f69d4c6a7731c9e4c7a7f56be1c918000e15fcbcabf3749f00d1780189ec92177107e1c91a7f56a5ed580000e05b8b81722e89c93a2764f1c7d5e1c35628c157b5355ad4955b51552d4153b4f35cd555ab18f76bf3c3923000ac8e1b33f0e48c0027f56accbc39230005ed58331f0e48c0006f2cc084d488a34e4bcd28f634632e5700e14800c508c413e10ee12c9b7ab01561c3556af154ab554eac157b3a35607558b3b35a0438f009566cf0d7966ea448cd8b1775689451b16776c81da31d56ac6000787246084d388934a3d8d18cb95c0385200313e13450820352d36e4a04b74af0d796635a040d581de3c027a912354eac154ab5362c5dd5a25146c59e0323766c73ddafc001e1d55abc0426944e1a31972b8070a400627c218a10846a5a61a76956f55fdb656a6bcb31ad0206ac0ef1e013d4891aa75606c58bbab44a28d8b3b463aebd8d7bb5f8003c3aa956a03a5789b14800cd102113e1305084a352d2cd3b4934ad22dfac3b68ac0d796635a040d581de3c027a912375689451b16362c5ddb31e75ac67ddafc001e1d53ab065b8a189800790c4d96628626001e33266578a189800788c9595628626001e1b246538a189800780c8d94628626001dfb2264f8a18980077ac8593628626001ddb2064b8a189800770c7d92628626001db31e6458a189800768c7590628626001d9b1c63d8a189800762c6d8ee28626001d7b1a6378a18980075ac6512e28626001d5a2566feed7e00056ac619b7bb5f8000d8b1766beed7e000146c59977bb5f80031431362f8898b30e0178958c006014d0907e27633c780483a366dd97e62944bd489186e660ea989f866702899a61b6358758e61f63f88590e2b646003ddafc,
0x13c86bc271b162eed98f3b463a28d8b3bd643eed7e2b2386000d61aa148790109a73da694f2cc418b2e00c89e006284f19a93d868cf59af09c6c58bbc0646ed18e8a362cac8e1fbb5f8000d61aa149300f202134e790d29e396e196598953467acd49ec362c5dd9b1c75ec68001ac3546ba600a13c6020358340da291c101f6f20f2df071b6a12ac583b14000da79a313e1c2ab90c9761e58d85f83e14083278b001713e04435a0e05280e9829ba578372f26e8869b6e3e31c3796656470ddb31e75ac6451b167568940075248f1495803968ad25aab0e0e000c043203569b914a1136c0038f00821a6d8a32100294ad0620d2cf098e590802242cbaa0f0750a106d2c07ac9033cc40637240ab8d4f0c8c4f38002f30c535bc0962800189f0332e412b194fe82cda90f00084c020a501d2bc1bbc0646ac8e1bbf644ed18e8a362cead12800ea5c7958345692d5587070006020d59ac20c4313c228214045088bb2125ce900e1838b6c87800001c798700320c4318ca7f4f0e242ab7d04ede41e5c51036e43fdb50942800189f0332e412ab2386ef590bb1636eb58c8a362ced18e800ea4ac1a2b496aa1c0d58a4358e35c0b184f0030bc97f2ee21cba8732e6268b88992de260bdab0000d098747b4fc030b98222ee34cba93a2e20c8b78a89201924205791a3aa408b48fa57c350080da292c805eb08176c005c4f8110bc9ba2f6ac037966001d4958345692d54d63186f0df1c438171a1c13c0072761149f8462823f09e85a8921822e1a48a0390a19b90700081ea3f4867e81b83f48a2f9208dc47e422aa853ac6a42b08bfabaa36a89f6a9a7d12326b6b0379a61526a680da595168a449a194f076018a2801ea60240071e62842587326620c818c5b2b696eae15bd41ec92e4ab14ec8fca100788c0f8a09bc27e5b49e8f52765b00014461cd091f2404889081ea3f1f450003c4607c4fcb693d1ea0f00113b19a0e50a8370d050c95d5a2995545ea4402690d35a414c68fd2c03b00c51400a49025d4c04800e3c42507b42694d49a6b5948c9ac7c93e00f1181f13d1ea0f00113b19a0dc1f83912050c9514124f5842a5521780ec03145003d4c04800e3c425a134a6b2919202434d601c9d8cd27ad6ca19292826dc9f8c928a007a9809001c7884a0f48c905318cd27401ca19282824989f92527a320a2801ea60240071e2129191fa5802691d4c24552e90d4b24152a8fd4a000490cb6b425702242c3910d4784247b90709f06c47c251850645880021cc519031600a8f0109a94d669cf21a53c668d319ab3c52fcd7cb70cb2cc4acb10dd2bc4a1b162eeed903b3638ebd8d3ad632ead1280061e6b8d60a14a86e93cb474eed193ab454e6d13c39230001c0bc9ba045240321720181a8041794a81b42097526c5c4ee16f4a65ed5806f2cc0003817671adf9a54834a6ab95723161c0dcd502135a8e0d488a34e224d289c34626e5700e362c5dd5a250006bad90a547453d580cc6842ea5700e756894005b214a6b51c0080da3a035849702365bb1820e25ba5c88095c0385204e0de599da31d756897ddafc56470c0047a90a6bd138112166d484a2721e0000071e20c431059b502883d4420b50c84c02000e3c84187b1162e8300222b510014143161fcc3843c822371e82486a0101b5155244ff45ca1a0e02883515a0b05e025034204750706841319c01c06a130081bcb30006ee1c1bcb7b6fee01c13842efc7908107454a1c028286244d5870878fc69a3d0490d402036a2aa489fa8b94200e03437966000ddc3837b700e10bbf1e8250761080841483515805006b8802a0963a9618c8ff912c26428e8000e01c217700d07610808a4a1b5150080d6578369a98fa4d2432576228198d2e082833e0f8500de598000706f2e08bb9070128180a20f4568351520b45284c02000e3c84086a2967a8380a00903c8351420b36b04cb92130080038f210,
0x118d330d95c809b6f8265bc0872e00c9aa3c82780197b560ac8e1bc8626f0191bb663ced18e8a362c000389ac140290fc9486845fd87a548f4694d784e6ee2345280eb661fa5789407a8cfddafc56470dd5a250001c4bc9ac1427b4039414a04fd2793d49c4ed2680028850a321e802691ca424528e90cc5a413e75288b8380040dc5123f1e911c5b93a00e504fc93f3da4f4f403b00c51400a4902450cdcf53013c7c050070160018703c686520faa47372003a903c2866e48bd4b2900e0012460260dc5124537090c93a4136e8fc934471f40ec03249025d4c04f1f01401c0580061c0f1a19413f204d2394848a51ea51170700081b8a248629d208c947e496238f907601924812ea60278f80a00e02c0030e078d0c9f9ed02691ca424528e90cc5d4a22e0e0010371449044ba3f19111c7c03b00c92409753013c7c050070160018703c6864f4f401348a6e12192728001d20a6347e9609d9f72867d4a280149204ba9809e3e0280380b000c388310941e0f09e13e48c798010393440dc514502f311c7c800074d31a183c27e7942427c089620fc179374ac4a95bc096ed18e800ea4d30d6318970284381d004269cf69a33d06b4079ab04a6a4f31a53cb31062cba0e12e00c9b162ef0191bb663ced18e800630d30d709f39e020369ad0d6125caace6ec666e8954b648e1580cc6c27c0d61dd3560de668f395c038869cbe3e0280380b0de599591c3790c4dd5a25000c3a3d4990e0294d69d02140461895721273c8780021a72e9a2854260138f80a00e02c0030e20c00d961570185dc699710645bc3a9751ae5cc3c484239204204930b01b00406b126e000bb8f0f6df413dbc09772c90db90fe5e4dd17b5601bcb32b2386ed18ebc3648ec58d800631620384b81427e00890b3824246690f000434e59433ebd4c04f1f01401c0580061c4192313b3ee04d2292b4864a92092947e4a124812001d49231433ea5dca1007890680a09bc27e5b49e8f52765b01e0020727c52294c4826301b8684867e11f9f7ac22fead9f9a9e7d6aa853076018a2801001d498c310624c799234d6b2d11a435448e7c40393f08c50d219411a24f41a93b08b170d24501c91644944d05b12430000288c61a6b59688d21aa554ac00e4f880727e144a08d127a0d49d84589e1862c89289a0b6248602866e41c00207a8fd2294c4826301b8684867e11f9f7ab67e6a79f5aaa14d2326b6b00cda6048b281b6c411c9222e6428d32ec031aa85e6a6651a5847692175a285c686438b88322de1d4ba8d72e61e2c886bb1e6aac3863b0a1f6c08a4afe39a408409261601d80628a007a98092f6ac00071e61cc6084b766f0c49be37e63ce19c438e70283d9238d2f09f4369ec02883cc42111188344fd214114a460d1d16082c1780200a0240f4240b30706841809f04c6700701a84c02000e3cc6187314640010839eb03c020db4133880038f30e21a72c0a20f310844c520d5054850452d5c882c1780200a0240f42847b0706841319c01c06a130080038f31861c0119210737601401ae60126ee151cd2140448496b41e1ea97107a3e511081eb00e03487800001c798732264c0118d10c20c5ac02803418024b5c263974a8a320d30f46cf880000cc88022112125ad3ea0e02948d6f20d2ce0080280903d078e4c132644200890b45001c0690f00084c0220b36a0038f30e008c68861064207acd6c981b01b00432c39e1ac249080231ec439074545d80610b4505d5171714165cd0f96f3ba844b539530ae34823853d2e0c81b811b2df89f37a27ade0813763046b8109a911469c449a513868c4dccd1e7314414bd4472ec784b91012d8904b223f2c076cae01c290f210f001c7c050070165e4dd06f2cc5ed581b162ef2189bc0646ee18fbb663ced18ebb3638ebd8d3ad632ead1280061c430381ac354774109a33d06a4f34ba0e12e00c89e006284149a74da695364c0,
0x12f6ac0379660e23800009f6f85d9bf38e2dc6ec061730445d4441710ef240324840aee000bdbc086e300adc809a5e49917b560ac8e1bc0646ed18e80013e5d8b706b3748d09d0074806b8a09a547e6dc9e9ab28a004a19b9ea60240071e69ad3c1e03941e41c9f2464846e00393b6b050493145003d4c04800e3c5090790727c9189e23f36e68e29836aae2b49d00748804ca09a528a005248122866e40075269e0f01c93e48c9089e24047c6b85ea440275507224112e8fc644510b492409000ea4d341e03948c9089e9ab026914dc24136e92409000ea40f12124647c504d283c6f057eda8ecb001725805256470dd6b1900027cd6c7d4fa1ada29882c0d541c349046d14294c116d2d437cb11d97102adb804f6d01e38816adf020378234ef590bb1636eb58cab2386000a209f35a5081cc7d903235a506d30c020358e70da105bf81bb763bec304796c090379660e2381591c3766c700009f35b20d3eb4b2fe01c9f8462760d8a08fc27a16a2e0698a418a2807c000511a6b4f6b25081b97200e4fc289411a24f41a93b08b13c30c5912513416c490c0000a2142694d11a4354072581425335d48380a32b33e8445da0d28a82c17c2f2ed480709064fec60a1213008434e580903d04c6710f001c7c050070160018700500650941d315d28400a3295d0834b3c2d47c420a1a0f31082d3e41d4134856e213008434e580903d04c6710f001c7c0500701600187005006c60a11ba0e2380001792643624c9ae65838dca114008582e80c613c00c528e0a68a1509804e3e20cbb1422f25c85093256470de4313146c58000711c0521a10ba07a7025700e3583818797f7568940007114a380ab907376cb46c325276c647fc9935d244d5c852c0e508a38c02ae000bdd018d72026dbc086c3cbf80200a024df00701bc7c419762845e4b92b2386f2189bc0646ed18e8000e20104f96000a014140030ac024df00701b04c6710f00145c83213009c7c419762845e4b90000e2c3cbfafd8f4945bb1996842ead923895c0385200313e5c8d60e01424c9591c375689451b160001c4bc9722c12112ab8002ed3007dbc0872e00c9ac1c0ac8e1bb463a0003897913e5c80890b2e841c6800021c4308441c286030ba8882e60a8b88742de2a242306906c163fb028fac01c0ac26fcaf9bd2b96f080ade952b74546db2b8b68449a69e76949a5a3267688995580cc9722025b12096447e580ed14800c4f942358380509322f6ac1591c3768c75d9b1c75ec69d6b19146c58000712ec5e0a100c2ea400b89392e64e0b79379226ae43a1e90a581c601570407dc0017b90136df04cb7810cbdab056470de032376cc79da31d0001c4bb17813e5086710d3880008741319c0510890641e50d0694241661800212a2e4180a21120c83ca1a0d28482cc351605104c670042dc434db21300843c003161fcc489ab10268024df71f1065d80630e4fc5e4bf9750e65cc4d1711325bc4c4826091f980c7c5ff1e8d2b7f036dec13379078ddc46b431576ec105b70856d4255b30fd2bc4a1ac1c05ed582b2386ecd8e3af634eb58cbab44a000388a1264044859722124c8838ce0004388641319c5128f2d84208ac0100541aa1d05a8600e0340030fe3c02188b1362e010b700c2ee21cba8732e6268b88992de2623d1a56ee234bc9edb661f987a541407e4d784e14a383ddafc756895591c32f6ac000071358380832104574587020d50e82d4300200a01471d3450a84c0200701acb4f7b164d0c49333104c8c381b80937fc7c0e9aa0426a4451a71126944e1a31366bcb74cd1e72d8904b223f2c076cae01c6c58bbc8626ecd8e3af634eb58cbab44a000389ac14a3817c836005190f40395f450cdcb614c40f5199780195a12b9752005c49c9771fe5cc9c16f26e924091450020ec0349935d244d5c8743d214b0753012e508a32c4e8e300ab8203ee000bb1804bc7c0edd0,
0x10566b455cc10532d4174af128280019af09cef590bb1636ead128a362deed7e2b2386001a1b1513c290d2167418050840114166d50980421a72c0481e82633887800001c798720e420428831673a650803c4c422504de13f2da4f47a93b2d80f0010393480dc48b5e29cd6019b4e076d5ccbb490ba9f00d5932c36145a275259238554800645c0062772229ecc9a793249cd4f9751a85bc2d9771725cc1159a2c56503658a069218354900c81a80406d392e300adc80628fc843921bee080fb8f0f6e2c503890aae1c4737f036df413b7b04cde41e37711b5845fcc50cf534fa5ce2cb6f838dcb24371cb25c510370c625bb0416e43fdb70856d4255b30fcc941eb155a8c45678a00074b41d51d4f54653bd572192ec3ca4352427d1220e028c6c2fd6752732ca0a11176834a2a0b05f07c2824517a904a532b407480709064ff550a5a130080ec03145003d4c0490d36c024df8a501d2bc1bb0f0ad04c6710f0009fd5af872461c4701792645ed5806f2ccac8e1bc0646f19933b663cf0d923bf644ef590bbb640ecd8e3b1636ebd8d3ad632ead128a362c0038f24735600d8c96d00e504eb13d06a4fc231434984ecbec5b2b913416c5c3491897c000288caab3560690d59acb5f072690b01433720e00103d47e0dc48b4b08ed142e34321cd381db550bcd242ed8a23a9f00d4871aa9ec421760189e5002773229d4fea735345cc3c1711545bc6b17517164435d8f35561c31d850fb60c59d811495fc734930b123c75c8d16b22c7483b00c51400a7f56be1c918711c05e49917b560003a930e4809118d242aacdd9bc37a6f8df9c3388714e39c1a3e0da7240890d266424e490b2e841c6842922b07d70c1d2acc9033b1a0f2c6012cc418b2e8384b8032278018a11292b8f10a537ec380f41319cf0191bb663ced18e8a362cead1280021c6ac049bf0288344fa0b4f284483a0f3e54756ad2f22c0010931464c0150217685c67c8327f21a72c0071e632cad870034066513e044b1ec2958a0370e23ae18c414000c529826ee124350080da7e63d8739142e0bc93256470dddb20146c58379660e2380007522ea6b1a98068254584f1993046b91d4ae01d6ccccbab44aac8e18006ec294c11bf010014d502100a0a00185635e410d488a34e4bcd28f634632d871ad98a20a5700e14800c508c454eb3155a04552b2ae108eb9cb36e4153b98815c30e9724c39c60c372088a3d8739142e2481009289764b25e930784d8b170e2381e032375689451b16776c81591c30005d403412a2c6b04f06d3f21753e044b0a1f5589506fa09edc86f9680acd51e40d8020528800d66ea5c0192f24c9591c3762c6c379660e2381da31d001d48b7176358d258a89f3da01c9e8d227621a2d95c8b2249ab8da6aa0e2618f19822dae30a0b88155c50eb7102d6471de9184e8ba00c2e20ca408406fa09edc86f96808da402d2827489f9d1898710b982a906104a28012de619dfb2277ac85591c32f24c8bdab0762c6c007522846b4bb09f0721b5bf1c43ad16cae14000ed5c6d13f0a330c78c4f0c37185034b08ee2875a7c37d238551700185d4e213d06a4ec331450025bcc35870c65cc15483082efd912b23865e49917b560003a914235a5d84f8390dadfa261c400e4fcbe1413a917d0d457428d6c82b533d531c794bf2c77283ddc211ce382c3861d32486bc8a1704ec3313d06af0d923bb640ac8e1800288508d689f0721b62617538801ca097127e5c0a28012761989e8352f24c8007522851313e17137c7089f0074fa11ca08d127a0d49d845b0e18e2c89289a0b6248606fe06daa83869208da2852b763be608b696a1be588ec96c092e2055b7009eda03c694619c40b56f8101bc11a91835a400758f82a0a28012f24c9591c3766c71deb21762c6dd6b19001d48a11ad13e0e43696f30c030b88322ea35cb982a90210249858906104360080d66e8bc932,
0x10784198c03735455db02466a85c0061771945d49717325a9d80d16f2de9f42427b15e9e457275181620fc0a00072e40789f39ed343e4510b5d4c04943250abda71ac3ba434e5f1f01401c059af09c5e49917b561e1c918711c09cc95a7f56a28d8b2b2387eed7e00061cc601b9aa1484f4c500c2ee328ba92e2e64b53b01a2e26f8b79c24fa1213d8af4f22b93a8c0b107e25c80f69a1a2aa85348c04d22a8fac6865ad90598e2585000313e316628186b21a5218a74823251f9258bc5f22e84689a74524812ea60278f80a00e02ca192814a03a578ba686520bc9322f6ac3c39230e23813992b4fead5e1b24146c59e03237568940030e078c601b9ad27e5f82bc850ee1a8041700181b43196f6be5dc6517525c5cc96d863229d80d37f036e000ba7d0909ec57a7915c9d4605bb0416f025d883f028001cb901e27c3834d0d12ec0b5550a6d3c312463ef14c1b753013c7c050070161bcb30711c05e49917b561e1c91a732569fd5aab2386ecd8e3b463a28d8b3b663c001871066300dcd68a427655c061776865d5a09736805c59f96f67c5e49917b561e1c918711c00013992b2ae6b0eeb4207c6ac94b61038434e5c643d050c94145003d4c04f1f01401c05c472541c47000061c00c8331407a4a4039411f44fc7c93d1f04ec5b945003d4c04f1f01401c059432500018744725401ca09d827a5ee2e8e56b00ceca06c0d4020369ec4f811158a76718056e403198a19d9283da5a0e88401141c59c85a2842236e910e227e5e49d8fb6345adc00178a2461c787b64e0e59189e7121559082c70e2398f93f6fe06dbe82762660dbc83c622405bb88db7812da61d0b964866389698629ae28819820a6e18c497e6bedd820b721fe59895b6a12a5886eb661f85000313e064d683014a03a5c8259987be5783721e001960e300a5098ca7f21a72db081c8c87a0a192828a007a9809e3e0280380b0de598388e02f24c9591c3780c8dda31d786c91dfb2277ac85ddb20766c71d8b1b75ec69d6b1975689451b16000c38019066280f4d59294f0d510c344341165241073d7124bbb21058c4480ab129f30414cb10dd6cc3f0a000627c0ccb904ac64b680200a014c5348423134e9b15378294074af06e6a8ee9ad2aed840e4642fcd091fa463ea0f0dca4525690c952412528fc9410d39651400f530120240f41319c43c0071f01401c05b2c1c61c4703bd642eb58cbab44a28d8b3b463a001871432500448384f216628848f78322c48780062a6f05280e95e0dcd51dd21a72cd69576848fd2292b4864a92092947e4a0a28016c20723217e65838c1e1b9ea60278f80a00e02c388e07568940030e286014c500c2e6088b88aa2de358bba592ea2e24806d91e3ae468b59163a436008b2a0cdc58a0712155c388e0d60d1ac8e5b8e3c6e28b6b8658ec583b8b87666109e9800b25f13f69e5659220e6446799019d63c67229245a5862a95146a5023293189634b7d0822883c8e5c101fb7c131c6015b901353e044562552e80c613c00c5089698c0e59320462a6f10980414a03a57837354774869cb35a55db081c8c85f9960e36848fd2292b4864a92092947e4a0a28010786e7a9809e3e0280380b2f24c8bdab00de598388e056470ddfb2277ac85ddb20790c4dd5a25146c59e1b24780c8ddb31e000c38a1805216628061751105dc3b1710645bc3a9730452108e4810812403686c0101acd65950676242459d330d6472b4d2309f02245c3b31412237d04eac4aa394228e300ab240cee000bb1804b6e437dd018d72026cc418b6f021cb8032278018a105d2d01583c3725e49917b5601bcb30711c0ac8e1bb1636f2189bc0646ed18e8a362c003a91436c06b0d58a462a6f0d909e0062844a4cd060294e04ae156f21898a362cead1280007ad0db01ad2ae0140195700a38c839cea68a150980401207a098ce21e0038f80a00e02c0030e65838cf19ab,
0x1025d4c04f1f01401c059432500018703c06e91adfdc9562724b0345224d2ca8b55334d24a82b00889f4c51ad37851400f53013c7c0500701650c945b50956e43fdc5102dfc0ddbb0405e4992b2386ecd8e3bd642ec58dbad6320018703c20c2841c98a408c9c1cb150566a8ee9ad3780100280331531c4b4b505c84c0210d3960240f41319c43c0071f01401c058711c0f0d923b16360018703c20c0e53eb7e142628b0355070d142934b048d2411945003d4c04f1f01401c059432512c4374b505d2dc32cc1052ef590bb3638ec58dbad632001870391426b4de1606aa0e1a285269208cd61dd3565ada59bc21a72ca2801ea60278f80a00e02ca19289621ba5a82e9820a4388e077ac85d8b1b75ac640030e0784181ca7d6fc2840198a074838b390b4514b01ea111b6c9033d221c531018b1a2d77240ab27072c8c4f38d314434e5f1f01401c05cc314d31c4b005284f0191ab2386f0d923bf6440018703c20c9f5bf0a10066acb583aa580f5071672168a19206742236e62031a4438ae48156345adc698a64e0e59189e35478cd682498e25a618a69820a65b86514000cd784e14a609bb95d0d402036863b0c11c02942afe7f1a194813e6f01c00206e55c1d806ea60258ca7f21a72f8f80a00e02de032356470de1b2477ec89deb21766c7051b16f76bf0379660e23800030e07800c8327d6fcd2cde03cb6a3b1bc0a496014ac005c6881822404527401ca08fc27a16a280e4aaa14d231af27e145218bc89e186a98900d8021a599169873c358d3358774d784e718054d582514a202e404d970064869cb28a007a9809e3e0280380b2864a1591c375ac64379660e2383ddafc768c75e0323000c381e1066300e53eb7e13e6f0d2a3f24c5000393d3564ecfb945003d4c04f1f01401c059432500018703c20c0e5a6a4227c918d780c2de16cbb8d32ea220b88772e608a4306a90815e4806470005ede04370407edf04c2f24c8bdab056470ddb31e768c740031871a27c358d30185bc2d9771a65d4441710ef218354840aee080fb8002e5cc115be0996f021c900c82780186a0102843286d0c72d81258608e5e49917b560ac8e1bb663ced18e8a362c1bcb30711c0ecd8e0006309f5bf38d35a291a599114e90809a4517c4f8f313d06a9046e23f211574ad2473e313416d51343534ac3550bcd242eb450b964475585169604afc8c1ad2003ac7c1505b8061730445dc699751105c43bb58067240324840af6503606a0101b4f632507b4b41d108022838b390b4508446dd221c4c68b5b8002ed302438f0f6c9c1cb2313ce242ab8711cc7c9fb7d04ec4cc1b79078c4480b7711b6f025d883f172c90cc712d30c535c510370c624bf35f6e43fcb312b6d4254b10dd6cc3f0a000627c0c8a501d2e412caf06e43c00249024014a13194fe434e58380040dcab83b00dd4c04f1f01401c059792645ed5806f2cc1c4702b2386ed18ebc3648efd913bd642eed903b1636ebd8d3ad632ead128a362c0018703c0064193eb7e71a6acc50a748404c9f1e647e9612385348a2f52094a27a16aaa0688a01f1a60484f80693b97e718056e403198a19d9283da5a0e88401141c59c85a2842236e910e26345ad3d8af4f22b93a8c064e0e59189e6fe06ec41f898e25a618a6b760805000313e0645280e9720965783735455c8780049204ba980900a5098ca7f21a72f8f80a00e02d3992b4fead5591c3780c8c388e0786c91dfb22766c7051b16768c75d5a25000c381e00320c0dcab8080d61b036863b2a446c31910de598388e0000df9c6a772fc030bb8ca2ea4b8b99304ec068b89be2ded893e8484f62bd3c8ae4ea302c41f814000e5c80f13e73da687c8a23f2269d228001c9e98a27e5f89d95735e1385280e95e2e8d61dd21a72ca2801ea60278f80a00e02ca1928686520bc9322f6ac3c39234e64ad3fab50e238051b16f76bf1591c37568940030e,
0x10886b4c48a362ced98f3bd6425e499000ea4291a727c6aa6240189f16c284148a362cef5908001497166099c0062841489f0e13001c4bb02c28d8b3bd642ed98f000148d39aa9ad31201401a0300a8f19513c62e2a4bb00c2e60a8b88742ea350b785b9061063f8a592cc3e4311d0d80218a8ac0d60d2a88b272437dc101f6fe06da48236f609ae7165b7c1c6dd82096a0badb84214000c4f8709967ba5d8163586258c053aa87359094d48c4fd228be01207a098ce21e0038f80a00e02e26066b160eda78628a60dacd94e6be86e3197d2f24c8bdab00de598388e056470de332676cc79d9b1c762c6dd7b1a146c580030e63c9f45213b47c0dd2155c27e2a6418412ec7b5bf81b6902c8b785bb763bea80ac90c4765b09d6282c43600862c2860c0f70d60d28f07a210045c101f41c59c85a28b7c130838594226244f00384a30a9399c142748020050065b4d51dd426013a980921a72c0481e82633887800e3e0280380b56470dd9b1c0de598388e076cc7851b16000c398f0a489a0dec5247640c64d61893c66b4079ab04b30414cb83f028001d8909027ce7b4d0d0c64a59af09cef5908711c028d8b2b2387eed7e0004fa2901ba47aa87340a2116b483d1a20d6ae82c17a40026418fb94325084c02249025d4c0480903d04c6710f001c7c050070160018713b47c0dd2124448c4fc0393f3aa504ec13d2f64ecebc584311747294325051400f53013c7c05007016001873596a80f46b967216735079f220e16508989856b9e9791684a30a9399c64e0e59082c63e4fe638f29822da5f963b941eee2055b84239c70587102d5c30e992435e4613a9142e04f00314274909804e3e0280380b14a03a57837786c91deb21776c81591c375689451b160001b5871ab00a5d41b80c2e22a8b78d691e3ae468b5716281c4855b8e3c6e28b698427a6002c2ee77cba8d76446799019d92616295146a50231c787b4208a2e58f2214046630392123dc8384f64c8120c8b121e000869cb13c00c509d24260138f80a00e02c5280e95e0dcbc9322f6ac1591c377ec89deb21786c91d5a25146c580006d61c6ac0297262851902327072c5415cc712d2d4173c3648ec58d8004246ac028a13a4056e403171a7426286764a0f69683a41c0510888c41a27e948c1a3a2c10582f8481660c04f20c5ac1e83e68643abf8e66420b1bf81b62a0adbd8266f20f1bb88db2a0ce60829b760825a82eb6e10ada84ab661f9ac94214000c4f9d188e4a90980401207a098ce21e0005280e95e0dcd51dd21a72f8f80a00e02d591c3780c8ddeb21766c71d8b1b75ec69d6b1975689451b160e2380001ac4fa1b58700328480d95141630096652249700678f80a00e02de3326768c740030e35600c4f9d112e4f003a400265047e93b06c91456a3f21714831556122d381dd8a23ae080fdbe0e321c6acbb0f24fc232430a891cb6b1b0bf17034d6007ec60f5c1f0a00d8011062d60e4b01760180f41f3550bcd2c23973054d242e9710e85bc543450b8d0c875910d761c31c830836143ec7f14b1f48d5811495fc733890aac841637f036df413b15056dec13379078ddc46dc510330414dbb0416e43fcb505d6dc215b50956cc3f1753f22800183b00c51400a49025d4d9c94325111c9541319c43c0051720c84c020a501d2bc1b9aa3ba434e5f1f01401c05805284ac8e1bb663c5e49917b560ef590bb3638ec58dbaf634eb58cbab44a28d8b0711c0000d627d0dac3801b5913c508061710e85bc541771725cc111753f31fc52c7d2352403686c0101ac3641319c43c0051720c84c0271f0145e49917b5601bcb30711c0000031ac13cde1bd32471b650e80080da88035834b2465ec583b6ac56da7891abc436ab8ad0de598388e0000e281bb834fb16d229ce12e4f003a400264fc232430a85047e93b06c91456a3f21717034d6007f14831556122d606f34e22651400a49,
0x11c0ac8e1bb463aebd8d0a362cf01918004f85c7a903ce3c4ee628bd09c27c263553136fc89b4f0c40d8010391eeac0221aa3c80ec0345306ced98f1792640013e171ea40f09d8a43583dc0d27b5389dd4da7915cc4480d805fd6208e4b11d81b00409e0061acaf38002e284253784056f160db4224d30d13440c11f4edc850ee9d49644808b1407da732569fd5abad6321bcb30711c028d8b2b2387e1c918004f85c49d8a4356ac41c8f70101b42006b0aedf413b8002f6e437dbc086278018a10dd2d011cb00a4d2016b440c00e00103717b200194850ee0ec0344c37c50c98c4808b14c1b45810c8fc7a0a51041bcb30711c0ac8e1bb1636ed18e8a362ceb58cbc06465e4990004f85c7a903c277c7a62cb935a2f51410a0224247ba1111841c2cc191634a4cec25184c3c1400400a434db009392c54563112135445954d420d2411b450a400ca8cb505d2c43732129ac60298a00069180989f0e15748ca430a92ec0b3553129145ea412955801fb4f0c555034249025130df14326201c06c1319c43c0051720c84c022b145e2944134c01ed600c3b1636eb58c8a362ced98f3c0647eed7e1792640013e171ea51262945947dc7a62cb935a0dc5e94321a8dc84a3683a55a0a2d00004398cb100127240393d1f04ec5b8002885089f14088e6f00393d1f04ec5bc4607c0f001037334d600c4c40620e4b044c37c504b893f2e0924091450037240a83b41ed3007b49046d1429355070d2c12753020e34bf3433486b0f2276034c516b1ab03a9ec9224718e50cda0060152c4374b505d2dc32cc1052dfc0ddbb0409d49627932d64cb0c8e154e2c505c72c92e025dbd02ee042b86a0101b452c7e0e8dec135b70852143b8a0006f0191979264ac8e1a732569fd5abb463a28d8b0711c01bcb33af634efd91787246ecd8e3bd642ec58dbad6320013e0a413c5c78f9b302690c2a24517a9046e23f2935801fd540d15445900048cd21a6a4889ad641b99a0ad04ce2b0e01643913006015c78a88002e22865cab04f9314019512a282c17c1809e418ab8360040f41f039378d0c559ac0880240f447255130df30f0ac50c98a490240ec0341319dd4c04a1300843c004af1285e4993ab44a0013e1711432e5584c5007c78a894f6aa668000a4b882855894f02883c1d2111768344fd2c07b48070d1d160c905fb180a6c545624602690c2a24517a9046e23f2935801fd540d1544590360040f41f039378d600c34c01ed2411b431572bc4a4b505d11c953b1636ead128001432e6628034240e92430e89b065051ad2a21aa4385b0d4020b700c0da2ccbb9682ea8b4b9a2c2e24b2c11fd0de598388e02f24c8bdab0f0e48c0037a7069d4a109727801d2001327e119218548b81a6b003f6b00ceca1d02823f49d83648a2b51f90b71805629062aac246e403169c0ee62867b140d19283d70407e9683ab7c1c5070144222325d87941a27d2396da523058d85fa3a2c0350086307ad0582f8481660f85083013c3694220c55c1e83e004014049bf68628802a3c4260108780088e4a8a192800e02d9082c62e2758a82be3e07587a544f8110d51e435e13a5a82e96e196608296f20f2da84a6f609adb84228a00524812ea66cc1da1756253c5000356470de032376cc78379660e2380bc932146c59d7b1a75ac65deb21766c71d8b1bf76bf0000a413cd501b9ac09c19e6203164a0f6e49c9a5a0eadf07141c0510888c9761e50689f48e5b6948c163617e8e8b06307ad0582f8481660f85083013c8315706c008010050126fc1e83e07258002a3c4260108780088e4a8a192800e02d9082c62e2758a82be3e07587a54354791a495068a449a595135a8bda194f35e13ad987eb6a12a5a82eb721fe5b865b760826082928a007a99b307685de032376cc7bddafc77ac85d9b1c762c6dd6b19756895591c300029050b5456253c0189f09828440dbf227710cd2b0,
0x134a3d9871ad98a20a5700e14800c5084a55aacd55ab2552ac6e4153b680f1c60c335e89dbc11a93097e4825a9084de3e0a88f6260d8b170e2381e032375689451b1675ac65591c30002783696f150b2daea73560330d60213564b0d38893526f4d28f634632d871ad992c565700e14800c5082055aaf554abb54eaeae6205b7406dc822235e89dbf0419309864a25c9084e24102a8f6268d8b170e2381e232575689451b16766c71591c300027836973188379580cc6b2500d60213564b0d7904352228d28f634e4bcd18cb61c6b66288295c0385200314231155ac8552b1d53ac6b9054ee108e71830dc30e9930786481009142e23d873362c5c388e0780c8dd5a25146c59ddb2056470c0009e0da5d45c0de560331ac940358084d592c35e40cd289c3526f4d392f34632d871ad98a20a5d8f095c0385200314210956ab7556ad953ab4b9054edb02671830dc11a96f42964c26092096e431398fc1d23d899362c5c388e0780c8ddb31e75689451b1675ec69591c30002783697114a0693b92d4ea8b13992b4fead7c39230e2380002784f89e8b992d0349dc9727545a9cc95a7f56be1c918004f09f13d17525c04d22b6148629c9f0074f0068a09304ee4b4b900c48e2b1208dc47e5249e8352761993d9104eaa74bb8762e20c8b7875aa26862682db0a1f640840692541be827b721be5a02b628448ba8370d80201c00207a070359310080141b9728c87a0019d12864a18792c0126fc8780000e0378f81d354791b01546b0379a711369854852880ba031ae404db7c132de0439700641d80628a00524812560110bc9324e64ad3fab5f0e48c388e02f6ac1591c3762c6c37966768c75e4313780c8ddb31e0009f3a91ac13e5184227a0345d8dd2772229e4572751805bc2dd940d962049c860d4e000bdbc086e080fdbe098e300adc809be1c918711c09cc95a7f56aac8e1bc0646ed98f3b463a0013e09f0d64c43ddcb1e4e382c4c60732483c3264085c889213008010028033a2c3c9600937e43c0000701bc7c0eab2386f0d9200013e6ac36b14224014028280061580380d826338049bf21e0028b9064260138f81d0006ad8792c00a014a30033a201c0680937e43c0071f03a0004f9ab2e41b58a30e22453ee288177ac84000a45622847b84bb7a05e5c80f70215da687c0d40201b0020da2941c8a36f6099a388bb6e10a5989514000c4f8f78fc1d242877768c75591c30de598388e075ec6851b160005c41d03c897140521ad0ee3badb02696422dbd0a568c28c360080700083585706e1f1c001769803ede0439700663f07490a1ddd7b1a56470c379660e2381da31d0005c41d03c897140d689f1ee08e5a86f6900b6dc027070009be04006e1883600869c058359ba9741c04f1b32ee20cd60f7e3c2f45288298844a298369000c8b78a88fa76c1d8068986f8a1931762c6d591c30de598388e076cc79e03232f24c80027c2e3d481e13b17ab118da6a55c8c6df2c5354085c120b34e225bb1829763c25700e35e8c0520f7560110d69123529c8d2a713469c1591c3362c5c388e076cc79d5a25f76bf0bc9320009f0b8f520784ee6211200a00c2f80516202503c1f0a106027c1738c4180890919a42ce090d46a91d47313320c906eb1a326c548827a0349e4cb5940d96281a5932c36145a58334e1a8042772fc1b452b8203ee300ab8b140dfc0db7d04edec1310f00001c06dbe0e372018dc72c96ec105b90ff6dc2171f366280018a501d2ec0b4af1755857ab4f0c4d0c510360040e57b3592811f83a480065238552752580ec03447378504b893f2e050c9894500314c1b45c3ae27c62a732569fd5a86f2cc1c4702b2386ed98f3c0646efd913b3638ec58dbaf63428d8b3ab44a5e4997872460013e171ea40f09dcc435a4480406b0ae1b452b8002edec135bc0976dc210a000627c0ccb917a6b07b8a51051f83a4850ee1bcb3071,
0x1386ed18ebc06461c4701792645ed58787246ebd8d3bf644ef590bb3638ec58d80035a0dc50a7c0d6e0c1e0a80ef1442d44a10a4f00393b17a504b893f2e02945d03b00c51400943373d4c08179264000d6a7c0785c45e81121a4cc849cc2165d0838d08524560e95601001402a0462a2b12301348a436af95baa22c92089747e3222d0d28980d49e0072762e18c0afb1024dc0017b7812e5c80f27e1192185469a2a22e069ac00fdac0189880c593aa6b92056cba2171a94ca09309241e24102a28a0052481269208e5a82e6960925b8656fe06edd8206aa0e2608296ae36a618a671e1eee59212866e7a98102ee211920dd00e0350980400630e098ce21e0038f92463464d3d01a4ee4453c9924ea509bd826b6e10ac503456470dda31d780c8c388e02f24c93fab54e64add7b1af0e48de1b2477ec89deb21766c71d8b1b0006b41b8a14f81adc183cb2a5cc5905083c17c8315761e15800037078c6e0900318604d228be48e52d208dcaba466aaaf1aa22c91f8f48b021a280fb89819924812001d481bb486a80f1a62426324ec5c064922089c60a82e4032ca2012ee2113d0b5b34589c90dfb9c594049c921e002659ee62a2b188909642535920bf63014f8f8c76be86eae91948c66aa88b2a9a840b88bd8c65f62c08689819a2404527401ca08fc27a16aaa0688a01f1bf81bb76081a28529621b9a482396a0b9aa8389820a4a28014920493e8a54ea509bd826b6e108b785b2ea3524306aac00fc9f8462866e41e8e58b81a7a98102f24c8bdab0f0e48c388e056470de332675ec69deb21762c6dd6b19766c700006b1426b41ba78706d65a68a81945d8062760345cc96f872465e49917b5609cc95a7f56a0013e2784e85b8ba1704f42d501b0f0ac00802805478c5d4f5871cf20815172018ca9541772769e80d4916189dc8880701b04c6710f0005e49917b5609cc95a7f56a00035b7e4f89e13a16e2e85c38f31964ac818a008b36e32ca8a803ee0c1a5be0e362c1dcbb02cd3cb91433720f48c3581051403e34c0fc51400f53020ac8e1bb663c000358a135a0dd3e8a502ae34365c806365419cc5030ac8e1bc0646000358a135a9f5ac08202f6f025b811272e407d89090ac8e1bb463a000358a135a9f5a607e12e9000993c00e91456a3f2165047e93b06d55848c520c4d381dd8a23ae086593f08c91c5fa430a917034d6007ed6019d940dae3061c91172c941ed2d0748380a21111921c6aa0d13f4a460b1b0bf4745820b05f0902cc1f0a1060279062ae6b02700200a0d8010054780e4b003d07c0240f44725450c943550bcc84c0b17152d2c23b490bac543b3450b8d0c8730f3b564435c8d16b20c20d870c76143ec810816045257f1cd1ed7db890aadfc0db7d04ede41e37711b71440dbb0416e43fdb50956cc3f0a0006294412490245140083b00d04c6727c035d4c04a1300843c0000701a9ec422792d29dc652752d1c7c419760185bc541731885d45c17114a5ed581792641c4707872469fd5aa7325628d8b3ab44aeb58cbb1636ecd8e3bd642ac8e180013c1b42501669ea865d071b16c22df81f76cc79591c30001b53e8a135ae08658186b2a9662031b2ac36e4815780c8d591c30001b53e8a135ae30618112165d484973850b960e20a64a4ed8c8ff21a8a6488c320e81a428e84225a9c690470640dc08d96f0408d702135a2e80400500a0a0018563564b1870878f432cd488a34e224d289c34626dbb18298a20a5d8f0972202580ed95c0380380dea6026098ce21e0028b9064260138f8830e2380d8b17780c8ddb31e768c75d6b197568940006d2ee294411bc2823ea230a206c0081ca1d8c87a09f9e52866e5b09f069a79da10ba07a7001d80628a0065700e972202668f3790c4dda31d7568940075214a6b45d0d89326b5960e361e768388e00005dc52c7a196379580cc6b2500d60213564b0d189b34e4bcd49bd,
0x1146c58001ad27a1680a20f0748445da0d28a82c17d2c07b480709064fec3c2b00217e434db00915cc5c85553120d2c123241bb2dc77d940db6e80dc91044df8e2172018c54883133205dc4227a16a5d4ef27932d23c75d934416143ea7528560c59b8b140df413b7b04d71c78db90df6dc7741319cc6029cc21b52d011cb211684c0210f001550723562b8d2016b46147c7c638380045c43ba4614c50cdc83d2b20dc3e06c010e300ab8203ed380b34c01e1ac98dc809b6f8264ba0e12e00c8a51740ec0344a10b1301ac510b5148bd45a1a45bcb7a7d105d4c083b3638ac8e19792645ed587872461c4703bf644ec58dbaf6341bcb33c0646ed98f3b463a000d693d13e1689990c15d0a48a80021cc659280915c5fda51ff90446ec33036fc2c8bb1ba2de16e4306a0d4020368b36f609adb8eeb0443e5908b68c28c1c00248c2981e95906e1f1c601570407da701669803ee404db7c1325d0709700644f08207601ba98108942162885a8a45e8379660e2381591c375ec69e032376cc79da31d0006b49ea7d1040081c8a307a395a388b06e295ac0829662543500814000c3684a14a2e81d806ea6042250858b85edd7b1a0de598388e0146c58001ad27a9f44f0822664305742922a0205f803170ca89e3150ecc4d293241732588f4811691fcd3c900c81a8043180a61b459d541c8df413b7b04ce486fb4c01f6e437db71dd738d8cb8032278018a112ac5c855840bb2d011d8221f2c845d53120d2016b461460e0010370fc0f509b4b1642945d03b00dd4c0844a10b1301ac4f2f11442d10f001c7c4186f2cc1c4702b2386ec58dbaf634f19933b463a28d8b00035a4f53e9776fc91dc68b202242c3910709e424e3c1b11f06458c175a20100290d36c01c0690f0000038f316624c500100817e80d8785682633887800001c798cb2b0062e1785535160e0013171520f47ac832fe904a509e007550a58a10cac60c88374252d8120a51740ec0375302113cbc0a362cecd8e00035a4f53e9776fc91dc6b4b16480d87856004014048ae82633802a0421ad790980421e0000380d64e77d8a8766544f1920b9e3eaf0bb1ba2de16cba888926886408b492c47a4806490c1aa420570d4020b982a0da2cd3ca00630646cb2a79065fec205db0443ec7aa24f82993b97e71e1edbf81bb963cadd8ef98c4165b0246b4bdda9af2694242b11faab6a32a90bc4846aca19b98ae918b88778a2169a600f970065c0017b7810dc6015b90135c90dfb9c6c5be827b721be5a0236900b6260354ea509c101fb7c131bd826b6e3b84f003142254528ba96422da30a30700081b87e07601ba98108942153992b0e23803796656470de1b24766c71d7b1a146c59db31e762c6de3326780c8dda31d0006b41e13d48c298e61082870a48ac1d2ac0018cb2521c430048ae0349ec422792d25d8dd96f2de9dcbf38c02b72026a732569fd5af872461c470179264ac8e1bc0646003a913d13edf13a37e71c9f053054ac00fd210136b00612390c9880c58daa0b92056c5b0771a94e432569040a8b900c2ee212ab0914f42d5a70164f22b93a8c02ea2212290d9741c6c409390815eaf95bb7e07dc00172de5bdab8da6fe06dc18a8b7812d3e87e98629add8200d4020500030da1284f81997203da687c6968492481289e5e22d0d247e321208972e21de2885a14a2e81d806ea604225085780c8d591c30e2380bc9322f6ac3c392376cc79da31d77ec89d9b1c0de59851b160006b41e13d06e1f886a4402757cada4112e8fc6445a1a44f00393b170c6057d88126e000bdbc0972e40793f08c91c5fa430a8d345445c0d35801fb5803131018dc902ac9500b8d4a765459141261208151720185dc4227a16a5c45e94337251400a49025d4c083490472d41734b0492dc32b7f0376ec1035507130414b571b530c53275284dec135b70845bc2d9751a9218352793256281a2b2,
0x10105dc5486d0c720cbfd8608ee483ddce196dfc0ddbb12d2d81209e0a6000d6b176969f47401442251106a7ba3cb650582f41e6e20d9c820c6bd2390a4862f01c00206e5c9ac018988311a600f970065a70169741c01d80607a072321e82864a18782882633887800a2e4190980428a007a98106c00c2660d013c14c001ad00a0238f31727d54872a6e0e238000752640ac1a4b558a40e5871ab01091da28031c08a8388e0000dddbcb7b6fe5dc83a10705c79c03841c87ec388e0001675bcb7b6fedddc3b941c6af0388e04e64ac002762e09e0ba2742dc5cb8f8df2605e499000ea49f0b99411bc110bc932001d495827c358110420711c1e1c918002ee9ec42169f0e48c002792ee370657872460013b9771945a3c39230009d4bb8da1e6f218980099a2946c0c6790c4c005d013e318d93c86260026609f1a0595e3326000286655ce1986c5e33260017384f8cb1e4f0d9200013f31ee58c5062f01918001437226203109af0191800b9027c268c5780c8c004c413e310b23bf64400050dc71803c5dfb2200027e61dc717ec51deb21001300528b6102ef5908001437144082977ac84000a19820a45b3bd6420004fdc59822d4d83bb6400025f0a516458dddb2000027ee1cbf15088ddc31f0012f4528a61e0ed98f0009762945287176cc78000a19756f83884c76cc78005be13e130383b663c0025d09f0e0201da31d0012e452880096ed18e8001432e2de04b086ed18e800b7827c21819768c74004b813e064903b36380025b0a5140081d9b1c000286dd8201deecd8e00013f6ee5b8960feec58d8001436e43f82e762c6c000a196a0b837bb16360004fcb5b721bc8fbaf634002590a512a109d7b1a000286db8421dcebd8d00013f2cedb8941daeb58c800960294470ec75ac640009fb6b2c44680e756894004ae14a039893ab44a0004fcafb662088a2b2386001ca5d10f837d591c3000e4ae787b0f6ac8e1800b94e3c3701556470c0038cb92054502b2386002e338b0d0155591c3001711c485511cac8e1800b84e1c3281f56470c00382b7e07c0bab2386001c05bd02e06d591c30016e9bf81b04eac8e1800b70df41382656470c005b66f60981e2b2386002da379078235591c30016c9bb8570349fd5aa732560013b27a4f89d13c01a0426c58b8003486a0d71a234c6a8d60210185ed58179264000b916e2e05d0bb00c00628d8b000148278500030101c47006f2cc0003606a0100a28b9068263380216e4260108780062c909892416205dc04a32e3e6d0a11bc61c4a8a08fa27e3e627213894bba241a088c0f81e053696091a388b68a149a18ab96e196598959621ba5789414000c528ba28a007a9810766c71d7b1a75ac65d5a25146c58001ad13c14c29d540d0c645734c01e02002cb80960143f32132b6f40bd911d4e042bc8c27521444174018c906e9771089e83e17304400c61a772fd650364900c904c6738c02a43c005c806201ccdb1a219c7c63b275233140c31721491809d63432d6434d535de5bce124314e90464c5e2f91742344e0a24f803a4515a8fc859411fa4ec1b5561231483134e02d2e838dbf03e5c45eb831509f4528360040e4b01433720ec031450029240913d0b41a80406d094d14294b10dcd2411cb505cd2c124b70cadfc0ddbb040d541c4c1052e242adc5102d6c82cc712c280018a5175d4c083b463aac8e19792645ed587872461c4703c0646ed98f3c364828d8b3bd642ecd8e3b1636eb58c86f2cc000d689e07814c2c9062cf0946121120e42c3920f0f54bc8b41b11f47c50b0f05104c6710f00145c832130080018b326e3cc800287e0349e4b4a752d05d8061750ee9cc95a7f56be1c919792645ed580004f85c0b72762e49e83e12e4f2d0bc39230e23800027c4f45d43b80206e1f81c8a307a0f9a388b6862ae5989595e2505000313e16a2508588e3e0528ba07601ba981075ec69d5a25,
0x12123351f8f427401ca086348ea26a5aeb6862ae57882b6415dbb0e6afca653d0774862f09f851aa6242278616960925b896b7406dbf1c42ee0693e85227a1698701e826338878000700081b9726b0062620c469803e5c01969c05a5d0700760181e81c8c87a0a2801ea6041b00309983404f0530006b404f1e2841b40f1a547e49800752078909231410c606dbf063b7625ac304796c091a506189c1449f0520700081b9726b0062620c469803e5c01969c05a5d0700760181e81c8c87a0a2801ea6041b00309983404f0530006b4a106d4fa1481430e03d45c8341319c0204221300843c0071f016000d68050160a28ba758267158700b424cbc8722600c02800005e3e02c23a7c03561c319763881b00406b148dfc0ddbb12d2d81234a10842c3920f0f506c47d1f142c5c728380040f40e0372e5190f4143250c3c1451720d04c6710d36c84c0210f0000ec03145003d4c0834c01f2e00cb4e02d2e838358031310623600613306809e0a6000d6805011c78420557103aae299cb2017a600386a856aae0be48804d218a74823249f0072822912390947e4209d845a9a5622486068a622461818f8601900c26205561205982833c830652ec2d58c0d34f84c4528ba4920489e85a718056e404d0700081b9726b0062620c469803e5c01969c05a5d0700760181e81c8c87a0a192861e0a2098ce21e0028b906426010a2801ea6041b00309983404f0530006b402f1e2188388506b14869521927001d481e23e48c504521a528001d2390947e4209d845a9a5622486068a6223e1806205560a0cf20c1958c0d30d4020368522ec32ac39ff4f8211218bc27e146a989089e1849e85a718056e404d0700081b9726b0062620c469803e5c01969c05a5d0700760181e81c8c87a0a192861e0a2098ce21e0028b906426010a2801ea6041b00309983404f05341e1ea8f8a12161ca0d88f0006b402f1e218c59a50845bb4845dc1d2e6840b3908022c3c1441319c43c0051720c84c0200000bc788620e214c64830650cae18d55c3151638ca4be3d4d490a4563a85000393b08b124303450a44f42d0380040dcb93580313106234c01f2e00cb4e02d2e83803b00c0f40e4643d051400f53020d80184cc1a02782980035a5089f27d0da1481e3781496d446d800b92c02909e0a6000d6a7d0dad142903c6f0292da88db00172580526881822404527401ca0a498be869ad90598e316e506e71c162490782e4030ba9362e2772411a86fc710b79860d8020358b527a1681c00206e5c9ac018988311a600f970065a70169741c01d80607a072321e828a007a98106c00c2660d013c14c001ad2844f93ed862ec328f049623c5b8dd3920f77386580013e5d8358b5478c84cab1522164435d850fae242ab7d04f714ce5b90df3001c4b4046d504934805b1604344c0cc4e8039411bc5c80617526d208d45873fc9e83bb7e3885dc0d16f30c1b00406b2625c45e8a51744f42d0380040dcb93580313106234c01f2e00cb4e02d2e83803b00c0f40e4643d051400f53020d80184cc1a02782980035a0148714262c4f93e0840713045ab541257102ac5810ce203593a00f641519411bc9e0969720185d43b93d0b45c45e96f30c1b00406b2620e0010372e4d600c4c4188d3007cb8032d380b4ba0e00ec0303d039190f4145002d80184cc1a027829f530205dc0d00035a5089f27c4f41dc0d27b1089e46e2771949d46d0004f85dc0d0e527e146a989089e185a58e80700081b9726b0062620c469803e5c01969c05a5d0700760181e81c8c87a0a192861e0a2098ce21e0028b906426010a2801ea6041b00309983404f0530006b402808e3cc5c728a9906104bb1c40d8020359314fa3a1bf81bb7625a5b0240700081b9726b0062620c469803e5c01969c05a5d0700760181e81c8c87a0a2801ea6041b00309983404f0530006b4a13176963a0f049623c5b8dd06a,
0x19700644f04a35a0280006d016536ae91948c18e2c0d1486152b003f06c0081c80f0760181e8d76aa17ac886b712156e299c9800b19007e64e0e6638c5b941b9c70589241e18b89d96e25add01b6fc1064102a6b00ceca06d922088b900c2ea0dc020050126fc878000067440380d61e4b0b88322de1d4bb876902101be827b721be5a02b628449c6015b901353e146ea60278f81d354790528809700644f04a35a0280006d28205809a47514914e754f5d89044ba3f1911686944a10ae080fdbe0989240938b0d171c5fcc213cc88cf52a502d1c87d83166dec135b71292c8c1b125a5468c3a0c02882c179060ca42c3941b11ec601290d39683c3d51f14284483d2f22c84c022430a95801f8360040e40783b00c0f46bb550bd64435b890ab714ce4c0058c803f32707331c62dca0dce382c4920f0c5c4ecb712d6e80db7e0832081535806765036c910445c80617506e0100280937e43c000033a201c06b0f2585c41916f0ea5dc3b481080df413db90df2d015b14224e300adc809a9f0a3753013c7c0e9aa3c8294404b8032278251ad0140003693d02001ca08d127a0d49d8668b224a2682d2864a0a2801692176c287d6aa17ac886b712156e299c9800b19007e64e0e6638c5b941b9c70589241e18b89d96e25add01b6fc1064102a2e4030ba837008014049bf21e000019d100e0358792c2e20c8b78752ee1da408406fa09edc86f9680ad8a1124f851ba9809e3e074d51e414a2025c01913c1289f80b35a0280006d07203c09a4517c91c5655d2b5544d08380040dc34a4314e90464a3f24b1742303b00c924093490bb6143e83d1aed542f5910d6e242adc5339300163200fcc9c1ccc718b7283738e0b12483c31713b2dc4b5ba036df820c82054d6019d940db244111720185d41b80400a024df90f00000ce880701ac3c961710645bc3a9770ed2042037d04f6e437cb4056c508938c02b72026a7c28dd4c04f1f03a6a8f20a51012e00c89e0946b4050000da4fc0586189c1441c00207a071a58e827c1dd3e85206e5ca321e862c66d3d9242866d00300ae3c02c360080d6209b00306b0061a701669803e660d09883125d0709700644f05328a0041d806ea6040001ad01438a918db6344310816748c7dc839eb6426558a910b221aec287d712155be827b8a672dc86f9800e25a0232165d50783a6a824aab1a36900b61420da580f62c0868a60da260666483749d007b281b4a08de922088b900c2ea2224211cb122bd8c8834f41dc9f85189e185a582496e25add01b6fc710b79862ee068b88bd0700081e81c4fa1481b9728c87a0a192861e15a098ce0040148780000e034528ba076018a2801ea60409e85a69803e5c01970005ede04369c05a5d0706b0062620c4718056e404d6c00c2660d013c14c0280b012078360080d6208001ade3c02c114900da5c8065951ba5d49b32507b208d452d07561cff20e028c5d6ba11176834a2a0b05f06ce45201c24193fb8c02b72026a13008434db17117a5bcc327a0ee4fc28c4f0c2d2c124b712d6e80db7e3885dc0d0380040dcb93580313106234c01f2e00cb4e02d2e83803b00c0f40e4643d051400f53020d80184cc1a027829a7d0a41b00406b10450c9430f0ac0080280701a0140580903d04c6710f000000d6f1e63220c0280701a00c5c71f106ca89e17616b2588f3181a6e300adc809ae483ddce196278298050160240f00035a1ac41000e3e20c870822ec2d4350080da0784f0530006b40481e0c313828b4b1d04f83bb163369ec920060149f42971e03c0e0010372e4d600c4c4188d3007cb8032d380b4ba0e00ec0303d039190f414310851400f53020d80184cc1a02782980035a0243681e4640f0dc800ea4024a1884172c945717616b240323181a6e300adc809a0004f80921c1ac411c620c044859c182c81d89990b062cc86a356f609adb89496422da32eda9c631201ae,
0x1e3e068002130080038f81a00043c0000de3e0680000701a4b0d5010000c3c0e81d3540400071f034790d680a14a038001aa020a1d0622b4166d58b0fe6244d58813421a8a4838e490446e3f1a68f8579089ca70a7a5c1903702365bf13e6f44f5bc10200a0a0d7021a2e41a098ce3564b10980421e00187087e3e37cbb00c4f263d3b98e4ea634ba8732e6268b88992de262bf15d8f4124d488a34e224d289c34626dbb18297a29a5d8a59722025b0a09642565808e95c0383500835a028000a501c9bcd7021712c2cd592cb22a91870874f8068bb00c2ea1ccb989a2e2264b78988f4124d488a34e224d289c34626dbb1829802da5700e148041aaaf347c5b1a69186840f81e00b8b021a280fb88e2dfa99228c87a0d680a0d40200013e2845109d80b028835ab20f36e845aca0b05e418fba473ecc54d209f0876f40b80937ee0449a1300843c00589090c3c9671f03a9f00c1aa3c84f52044808b540a486a0106b40500027c50ba913b686d311f8a4020091bf82362c09cbb0b513c00c50830b001713e0183547905280be3e31d2301e688181aa0926900b5b021d0700081b81007601a2404589819a298368b02183500835a0280013eea51949d83c016380010056420b0029d25623de6082900e0350980461e4b0049bf35479087800e3e31cd680a001d4a29039692d55a2a471482841803c6f057eda88d8f8602581016205560a0cf20c1948587241e1ea0d88fa3e28402005630094019d19700640380d0126fc8780021a72d8792c0d40200071e357604bbb1613e09c23d871ced28484821535488506a0100001ca474fa5ddbf31704825a5b09d13c00d8b0fe1420824111bb7406cd51e40d4020d680a000290bbb7f04638dca98570c611bf13e6f44f5bc102b38ab4d70214f8068d592c2ec031871482ea1ccb989a2e2264b789868402e3d049352228d388934a270d189b6ec60a668d897c2ca5b0a09642565808e95c038d680a0d402000752078d845280b026914a3a43316904f9d4a22ed0805b763042900f24902511c5ba3f1e80e0010370200ec0300027dd489d83c48c0782fb1a0f200802cba0e2014e90a000627c265bf03ee0c0b27c03107c2800937e418fba1300843c0000701ac3c9671f03a6a8f234805b1303334c3440e0010370200ec034501f66b40500027dd489d83c48c2900f0031423dc4f9315601103500835a028007521489f00c0b46fa09e40076b721bcbb0b59680ac4f0036282c4509d200801401816b08175a703b00e035098040126fc87800e3e074d51e483013ec503490c1a83500835a0280013e0780e5a4b4d48c29083b834fa05823b4a12161c73d52179208152423705c80620e028844461710648344fd291832045a51d160c841637f036df413b1505730414dbb0416e43fcb505c5dc6a8a0006c6c2f89f3a2c3c9621300906027c1f0a10902ca0b05e024df90f001c7c0e9aa3c85bc2d9751a81a8041ad0140009f03c072d35230a420f21d3eb4fb0a00c0b03b4f8112c503456244dc101fb7c03c529826ee02da786268628a238b78a60d8d680a0d4020007522760f01b810186c683c80200b2e8388053a42800189f09801c06a1300904c6700937e43c0071f03a6a8f21ad0140001e0371496f8078444fa7f158aafafc576d905735a02835008001d49a13770160203680b0001a80413faba4651f8f48b02189d0072820589e810486152b003f06c0081c80f27e02c1e8d763eb8daa85ea4ea02c886b418051c48554160be11a3bb8a670830659800b1089072161c90787a6401fa9791683623e8f8a164e0e58b89d98e3165b896b941b9ac033b7406dc7058b281b5bf0419241e2488229040a8b900c2ee1d8b88322de1d4ba837902100020056fa09d3e14628a0041d8060126fedc86f006744869cb2864a3a98094260108780000e0365a02b6284498c02561e4b38f81d354791c601514a202e404d,
0x22e38f81a0040058c002654000000002826a8084ca0000019500004a6a8084b80040018c00200a01c0680906001401800004004665cf0002800080099400025dbd00428000800970008e92130086a8080a0002000028030062940709f0020005000118d7440080013e0043db93000002e780002ee0401000b7a0083e395002002e88012c41a80459b000001c98001261a804589004001c08023581a80459d002001ca80129c9f00935f000002cd8000909f00934d004002c48023309f009361002002ce8014391880f03c000001af8002311400483c000001a68020391900a03c000001b08012dac60f580200ac8416315056418c50053a530414cb505c2800189f0220e00124602691400a4314e6a80871f034c3c0e80906001c06a130082940727c0240dc0503b00c8fc1124104892405f5300e4f8000000780000ab8d0d972026d95066278273590d2d550b06a0109f0091ad0142940745d0311640b00006e0281a58b076e080fb4f1236f8078360040e400d5715a1a80427c0242940703b00c0001e2450021a9c101f90e356df0712ec0325d8792e22a8b78d62e60a98d85f91e586468ea90639e0f850004015c5868712155bf81b20c628029d2b8e302e2881b76080ba99914000c4f819b2465ec805eb0c11dab2f46a8569a9215694186ad14cab82faaf10d0d4020d50100120c00380d61e07509804a2e0ca0982835a02ba980714a0393e01289c0040003c48a0e4008557103aae299c9186066002c64030a1205920c1948587241e1ea0d88fa3e2858b8a990639c020056fe08d8c025006744bb0b59700643500814a038d501021a0878f81a0120c00380d61e07400587b2227c0c8c9ea601c9f00000090412125ea601c9f0000008fc1124a27c0000046203c1189f0000011740c1d527c0000045902c5e49f0000011400485127c0000044e002000a28012860240013e0007a0a180928a004004640280605280eea601c0027c02404ba980700092405806ea601c0003b00c4a18781d00050c04801ea601c001450020278f81a001d4c0380727a000a083648e0441c00206e5c9ac03369c0eda6048b281b2c5034b1024dc601570407dc0017b90136df04cb7810c4f01407a0793e01827602c1d806ea64883500814a0380013e2845100015582833d8890920c196a69582161c90787a68a1720d88fa3e286c082762e0918c025970065bf8232ec2d40200500674486821e3e068d501000e0340483061e0745280e0d40200027d13e0e5238116b883832908022908d590702c42daeb1804b2e00c80400a00ce8b4805b1301a8380040dcb934c09162049b8002f6f021b580676503638c02b72026b4e0776281a38203f6f82609e0289f00c03b00dd4c9103d03dc7c0d10d04243c000a501c1a80400701a0241830f03a6a80800027c508a213d48c0002735542c0d80103914716523c4a10a4f00394106cd1c87d8334f1f83a1700185cc114900c8e300adc8063314339771aa5d46a16f0b6c941ec860d54b41d38203e8380a5be0e2844464bb0f28344fa472db4a460b1b0bf474583183d682c17c240b307c2841809e418b580200ac841637f036c5415b7b04c014e94c10536ec104b505d6dc210a00060ec0313b0169f00c7532440f40f1ad0142940706a0106a808213009c7c0d30f03a0241800701a0009f1422882780a06348649c00752078918a083600e5052593d2f518d0e4532b2d78a734e077668b158a068e483db8203f738665be0e332ca0cbb0f2caccfb1b0bf0bcbb41f0a04189480200a014e93153482800189f18d7443e395359674cc361038d081f4643d04ec05a7c031d4c9106a0106a80830f03a0241800701a84c020a501d11c0f00027c508a203d03c4190980400145c191bf35404087800000024180ce21e0000041305072f8f81a61e0740010d0424a98781d00111c0f004]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

def F_4 : List (List Nat) := enc2 4 4 (rowFun 4 f_4) (List.range 16)

def c_Kw_4 : List Nat := [
0x10000000000000000000000000000000000000000000000000000000000000f581f0005d800000000000000000000003300000000000000000000000002ea08800125000000002ca000000000b3592b20000000000000000000000041ac758cb140000058800000000000000000000000000000000000000000000078002c300000000000000b080017402a00067000582b00002bf0000000e9ea2e600000000000af8000000002095eabc000000000000000000000004c7a49200000000000000576000000653d079c0000000000000000574000231722e20015cab83ccadcf2ab60000004b800000790f19702de000000000000000000000000000000000000000000000000000056a158f11e1568780ef800000000ef0000000015980056400000081562ac0b716d2d8000000cd000abc002ae00000000000246000000003ba000000000000000000000000000000000000ee032000488edaad558aac001da0323ec908fa2d63e4ec80007248040000000330000000005a800169000aa954800000000322a854e001532a53b0a900016823e00000000000000b38002cca8ceb80000000000000000a88002a1540a7d4f0000000000000000000000000000000000000000014e8b2538a6cb28000000000000000000000000534a640011e00075800164000754000003a8000b1a982c400000000000000000000000000000052e58458800000a58000f80e81cce9855000000228003a42580000000074400295000a5000000526000e800052400000000522a400000051ea38e79ce51aa3145a8a000a254428750c00000000000000000000000000000050aa10b0000000001418000000014115f000a040015e000000ae800196000000000000014027f0000006527e39a9f40007f0009f0000002b8254000000009ec0015b4f40013c8004f00000015a1ee7313b8004ec564ac2750009d0001cb2ae558e5000000000000000000000000000000000000000000000000000013980000000000000000000000004e40e08e81c0000000000000000000000392000e400000000000000238001388372360c4001c70000000000000015138072000000000000000000026f1ec9b87a80038c000000000009b40000000000000000000000000001e8000000250001c400000000714000b00007100d91a028555361544d6000001c30a64640800000054c00000000000000af4d41040000000000134800000708381520c600000000382000000002303cca88940009a133a66380000000c908845c098f20600bc170290003c400093000995321bf4c60000000000000000000000000000000000000000000000000000000000000624c40007815000000000000000000570000000000000022c3bca78ad4c2538000000003b8000ed00000130000000000761be0de000000000000000025f000000000000000000000037a2b055800378148001bb0003203082d29a0b08a8000006e8201b94bc248dc25d0000012e0eb000000001b74b6000000002986d80000022800000000000968a58000000007500036a528da0e9366524d91b100044c002593606bd2c0000000000000000000000000000000002570000012b0002906b83f0e8000000001ad0009552a000000000d61470004480000000094c0000022200000252356001288000000000000000000000000354941279a93501f4000e734e0fc730241ca000d324e34a1f0a300000000126800498440d200000092d252491220000024848e918d194518e000000c648a688d090f00000122243484000000000000000000000000000000000904480c5000000d00000000012010e28823c0023f0000007200033e0000023e0000000000047a0000014321a4300019e2163105500033a1b88519c0000011e08e11a0000023b0860000000033623036800474668a10a93320840b81202c0340580800601c05005,
0x146e8d80000000000000000000d5c00000000000000000000000000000000000000000000000000005040000000000000000000001ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa94000000000000000000000000000000000000000000000000000000003302a00000000000000000000d5000000000001a9b52000000000000000005380000000000000000000002356a28d1198006a08c80034f462000000a632e38c52a301480000005132c8bd1713f27c001a70e2186308608c0000000000002128b40034d6988b0cab4b45665000000000000000000000005fa2a694d25a434768c001a28000000000000000000000000000d11a1b42000d05a000067e00000000000000000000008a470a2844e8991282b0a013c2704d44888d1133e326cf59e33b674ce400000000000000004428810fa1e1c08750e19243637cc888b27a6409e000000000000004348650c33866e85d0b06031e2299b13b66a2f99a0040004e81f07b1bcccd9910800ccc59832f0000019732d658cac000006540800780e00000194809002008000000beca0003270000000000000000000000000001930000000000000064a000000000000000032400000000000000c8c000000000000032200000000000000c84000000000000032000000000000000c7c000000000000031e63a000000006380018d8000000018d31900000000000000c6000000000c5d8b0000000018aa15628c4d8931120e000000000000000004227200000000000000000000000000000000000000000000001882140000001e800000000518280000000018e000000000a261e4e00000017a000000000541780030e000001098891ba00000000424000000bc31a4180000061a0000000000000000000000414000001420000000006c2203d0000001b00000000008c0c000318000000870220d400000000c30000006161ac43000000000c58000001e435078000000000dc0000003484c42200000000034c280005d04e628000000b8000000000006240010400000000000000000000000000000000000000000000000000000006120005d800610000500770000000000000000000188174c1d8300026ec149b00013e2e5820000000006d89e420000000000000000013509683c0020e00000000000000c0c00000000c080000013ac05068000ec0f09a18700016c8189c0001281a20c6000000005a0b22e00020b5febf8000002663697e800000bf0000000001609920a5f68257d2f9000001041315f0bdd03a061b2bd97a9025e8000000492020000000040a000c300000000000000000000000000000000000000000000000000001799855e40006c2f15e00009809b25e00000000000000000000006100000030600000000408400000000000006b92e5de000000005dc001768d64060000000000000000000000000000000003fd0100025a001760001fc3f4241820001d4000005d615c1d9811aa0017503310a60174ae8000b9c002e65ca4b100800000000958005c88004d0005c6b88ff9fe000b840012a000001700000d0b7cfeade0000016eadc0000016d8001a8000bf80000000000000000000000000000000000000000000000000000002da5b2000fe1fb0000016c08400000000000000000002d73f4b58fc8005aab50bf0003f026400000000000698d2000000001f75a6000000d10000000000000000000000000001690000005f4fb0003eab44be0002f6b40681f42f44a4001280002dd679f319e7c8f88b613000000000000000002ce59a11cf80000007bc0000000000033800000000f72cc2f23f0001270005e1658000182d45a000000000f69260007b01d0002ee0000000000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6dad000000000000000000000035900000000000000000000000000000000000000000000000001ac23947000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_4 : List Nat := unpack 11 c_Kw_4

def c_P_4 : List Nat := [
0x11369f01006c00c9ec152730989d426a7709c9e427c7e2966bd0c48418e1ac240a10b96c8229b1620ecd8abb1628ebd89bab42828d84bb462cac8cc27f5741bc9d78720e000bbb1363320e40c7a6ee1c12f0cd560141a69c3358054d4a2e34a4f8520023564644f81734e9acd1a6a552791569e5142170d8b10146c25da3167568500031935d6cedecb84780183689b0d6121c08af6ec320388a59721e6570191482f83793a768c59d5a14f76b79591980011ea429af43001c85a1521263887800001c788310c416854f6005166c58dc30e1d12090547a0901a80306d4314913fd172b083808a0d4bc82c448094190811e41c15304c5400700284c0406f274001bb8706f2dedbfb80704e10bbf1e42041cf628600a2cd891b561c3a23f2088f4120350060da8629227ea2e55c038010de4e8003770e0dedc03842efc7a0941d8420210520d4bc01001ad100a49d8ea5e63231e44b0290a26c003807085dc0341d8420229286d43001835a060da8323e94a90c6f1889ed6347d60a06c83e42c3793a0001c1bcb822ee41c04a0c02283d0c20d42e82d9ba130100038f21021a85d9b20e02202405a0d42c82d0ac1333284c04000e3c8418710b42c0100197e01202e182428265040380100a34e9a2854260200071e61ccb084a4200800cbf0090170c120c1315001c008051a74d142a130100038f30e65841d208060da4d43584891c53a3d9b20de4e8003770e0e28baa7700c1b44d86b091210a647b2901bc9d0006ee1c1c01734ec01836a0c0d6122431bb8f66c43793a000ddc383822e29b80306d1361ac244842291ecd806f274001bb8707005bd158204fa8a13d8e04feaebc39070001c1392744ec9e0bca2800c1ad0686d13722cdec8418ec7cfb3183e7088cf41d33a430039073284251590b6961c452b8115f2e43cb864dd2f9088a417c82d3b5192b28353bd1b4f083c4a51f2b61bc9d3bb632ac8cc7bb5bced18b00035e439089770126500390b0da41cca10945706cf900800800cf610d43145cac00700243c00000e3cc3d8b804414831079ec00e4242110732905cf700800800cf610d42e42d0b5172ae01c0090f0000038f30f6260110520d50c04508a8841ea1d06a86416a1400212a68a151427c0405e00627b07a5dc3d78720e9fd5d17b5720003816e2e05c8ba2724e89d93c71f57a66158a2955ed2556b48556d1d54b4654ed14d734a56ac47ddadef0e41c002b2330cb3c39070009fd5d32bf0e41c0017b572cabc39070001bc9d0153520bcd3a2d34a4f8d193d95c064520021422ec4f822b84b0edeabf55866155abd552ae953ab955ecccd5803562cd0d68bde3c01559b3535e4eba9107362c41d5a14146c25ddb19768c595ab11001e1c8381534e0b8d293e3464f6570191480084f829142218d4b43b8eb26dd2bd35e4e8d68bd35600f8f005ea441d53ab9552ae8d8b1075685051b0977cc6dd9b15f76b7800787556af40a9a505a68c9ecae0322900109f0442843c1a968469da05bd57d6d95d1af2746b45e9ab007c7802f5220ea9d5c9b1620ead0a0a3612ed18b3af627eed6f000f0eaa55d01995e0a0520023440544f8351421a0d4b4134ecfcd2b3eb7eb06da2b935e4e8d68bd35600f8f005ea441dd5a14146c24d8b1076cc5dd6b12f76b780078754eae5936285ea001e42f564b8a17a800788c79926285ea001e131d6478a17a800780c71916285ea001df31b6438a17a80077ac69906285ea001ddb1963f8a17a800770c618f6285ea001db3176398a17a800768c598d6285ea001d9b156318a17a800762c518be285ea001d7b1362b8a17a80075ac490a6285ea001d5a14661eed6f00056ac4597fbb5bc000d8b1065deed6f000146c2593fbb5bc003142f56238898830e169895890060bcd096f627627c780283a650dd97ae29429d488386e652ea984f8666228996e1b6298758b61f6338858de2b63a003ddade,
0x12769e09fa6b2820f89e8238a09a81ea5e6aa331a58386c0259ab08069c0c5a6018b2283ec38b7b3840ec909eb141d6c40494f8080350064f60a83684a0e216e4103f9183b6450eb9302493c84f4ee1393a84d4e61301d80d28a0392481f4feae83793af0e41c0075265ac7d90b17632e05c1b8b72adf9c33882ee9e40483925a0dc7e45822114c3e000074d3daa03c2769e0048371fe0e44245b28d1383d800074d5da503c27e9ac0b23f3a691c2224312a914392410a95746b5530655503a0380120dc1d03b01a9240f800ea4c5da6b4a6a80f22826a46250c7313f1ca4ec7246520114423800288c65a6b6107a9783f2100234809420d0bf0746190800ec6009cb802e278010a10d52d0203144ba83c4a10b0db47c5ac1b12e43c0021301082d0a90d42fc7c01bb462c28d84bb1628000d58a420c02002b1643285d08a19001c780410d42e8650801121801d0695a4169e48488da3ab320c84621e001098082161b60d89741e2528f8b5001c788300800ac598a25d00800d6700901707461c132820018c80661c01084a5800800d6780901707c85c131500018d80661c01083a330145052c13d35c000a213a27c50a3223100c1b48086b2075f8b2d9d12c9f1151793ca1bc9d000687d49b03765606b1ca87046086924a8d0009191f54b43405922a8c486a2d20a8a0009191f248a96868061754ee5c5371734ec5bd159793cae2c8db831e6e045787114add8641ae02a6a4179a705c694169a30506b4cb4c326f2ec824b90f32b80c8a44d4c385a1770f40182f71e4186ad2f34d08ed083383c2771407244721c4e8051431be5050d13f1144f4c794501c5ed5c9b1620ef98dbb662eed18b3ab428003a924647e830061754ee5dd061714dc5cd3b16f4565e4f2b8b236e0c79b8115ede08b87114add8641ae02a6a4179a705c694169a30506b4cb4c326f2ec824b90f32c06dcae0322913530e01602044a0a02283d18a0d46084519c131504180390d27e42c539094ba84c0410f000d0833c4721cd3423c501c86ad2f17b5726c5883be636ed98bbb462ceb5893ab4280012323f2844ec1ef1e418054d39c6346710d495434a54e6105d97421e5c01713c00850a2d35a10e57a6835e2f8d8b1077cc6ddb317768c5851b09f76b7959198000d0da61aa61e291350179720684f002358054508263520bcd382e34a0b4d182835e2f9da316146c24d8b1075685159198f76b780034c35429257a6800427c0b8a104d2e409cae024c6467b0e0162947100811282808a0f4628351821146707054c131504180390d27e42c539094ba84c0410f001c7c018a3612ed18b3ab4280012323f2844ecd5a5e14c4e8051431be5050d13f1144f4c794501dd4c02800e3c4252323f4ba05923aa148aa8121a9f482a791fa9d00092196d684b8018358760da4c24994f8f83a43793a000de1c78702de8f80390b0da4351f10911a41c4641b12f09468c1908c00087314640c5802a2e02a6a4e29a72a4694e01a337e6ac094bf3192dc084b30d32c425caf04c6c5883bb632ecd8abaf626eb5893ab428001879ae35828516a284f289d3ba264ea89539a24f0e41c000702f279456c901725c80606a00c5e4dc86d0b05d52e97136e5bd2e17b5721bc9d0000e05d9c6b7e69520cf22b855c655870f1354054d693e3520bcd382e34a0b4d182895c064d8b10756850001aeb642949f170560141a111695c065d5a140016c8529ad27c48d5805068c544d6015356654d4a2e34e8b4d293e3464f65918a1480084f841b6e7a2e88396f6bedca85b0e09785085c55eadd569e5556ad9549e454ead6d90458fc52cd7a1890831e3d8e8362c41d7b13146c25e42f5564661d5a140005dd89b0e63326641c816ee4f40a9a72a468d341ab0c46b421cb70692d442cb30ef2bcc489e0042943c9a92a8694a9cb8478d09515b604b6e040dba0396f0b9d7e5e8de898b7c1b2df82c380,
0x1025304444b70212d4355b50d12bc1300700304c5410f001c7c01c7c1d2f018e2b2330f098e86f274ef58d3b362aec58a3ad624ead0a0003561c0b7d94142790048395ca0dd743484b6d28dc9780185dc491754c85cd3197137c5bd314805fb2097fc990b65ed5c800074cb5cab7e6f91301e550aa41c4dc80c2e2300bb8e12ea308b98c12de2fcbc8a40e0018368594ee77d39ab10d62793dab04f25b53a96bb0c0e2cb855b2a776c98804f87155892435a0d9a50d46b6611ac92e6ae60c1e21c488059209918bc51e2e1ac8b46ae279a449207dc50212f6ae43793a5646600075298771d91a3e484919bf1413be01c86a3f2124308590a20e2a613ad583e5f20e8cf0004398cb1b646024e300721254c8780098c09eb425c6587266613849207fa980521665c86b54e3e00de42f5784c74001ab14827ca124627a020831ae1e05e0064990b65d4611731825c46016f17e5dc70a733b09dcb517b572002c42786c2e553a27a0e2664781780192642d9751845cc609711805bc5f9771c21c00306d0ae9d4ef2793b41ac24a7b0fe9dc65a732cd60831d96569628edd8903161c8fd8123c9f0e29ad230ac491b4d0e8d2d74b4e5d6d184cb455c0d81020380120dc4d35a2a755c585550e554ce8d4f39f53547a4402c0f48437b04adfc0e394072e3032b8203ae000a31802690da92416a36dc3bdbb06974020dca14572050dbe06b6f0114b802e8380889e004844ad8a10212c83151e3e12d807b120ccc590c80400800c41b2603601c00a130100ec06a4903e82d0a90d42f0582141b2130ac47a0d0be8fd0675300b124a244a12113ca2c51047148d3c5f0fa5ed5c86f274ac8cc3af626ecd8abc85eaf098ebc0638ed98bbb462c28d84800e3c02083109ad25092313d3562926395338a9f4ccb4f1fad1d7136030ad341d34b5ced156f836012ac4ba9ad06e0e4a983b01bd4c02c4928913ca2c51047190d738e03cac8cc000e3d5a49ecc764ec5ee5b19702e0dc6b956fc0f2a75566b454d1407169a9e513a7744c9d512a734485e11578720e000d67525609f0e28060da160388e19040fcbb1994ea75d399660d627d3d9e14f2acd3b9dfb160c6c4818b06a9ec091eb2e1543793a000c9d8bb81706e35c7b956fcd69a234a698d85a334e4fa664781780192642d9751845cc609711805bc5f8702825ed5c800702e0dc6b956fcd29b0d88b149d93c06a4e49d0bb1990185bc289750585c4159731232184e4840b520cf206c00c5e4f297b5721bc9d000702e0dc6b7e695622c506a2ec1c0a08a821a8e48599900043a098a800e424a09071500008710a21904c5425800a8648400720e7000380121e0038f80314a1e58c013768c58001ab972c9c8510c636c59870083880450695f41e251088c9a5c7ee8f8b5a447d1058890088ce158c483e42c038014260200071e64ec6d8b30e01041ce000400620c0480b856312098a820c01c84a5800a8b99087162e03d8a84061e8b66088896e0425a86a00e00487800e3e00d8c01335e2f85287977ac69d9b15762c5159198f76b79da3160006ae5cb27358428860a137e0289da1e27a4f0a099127e640a280e286877a9805001c798c83c48c904aa00a2768789e93c4800591fa0c07abc4a1a5528251c9f9ad48ea7122a9b486a6a2faefac6bc0a280e49207fa9805001c798cb276b40e4a9815352714d395234a700d19bf97e6325b8109661a65884b1400084f95335e2f8d8b10776c65d9b1575ec4dd6b12146c2559198f76b78000a43586a8a901534e718d19c4352550d29539841765d08797005cd8b1077cc6ddb317768c58001ae3586a84f95300800c5b00569d4853da0c02282c4480919e83da7a116a10705490600e4349f90914c42c53a1301043c000070020018c94248c9049df1e43c05923a2048a87d21a1e4828751f8df49207c0003cea450d0e81648e88122a1f48687920a1d47e37ca100a,
0x10661a80306d0b25e4f297b5721bc9d00062ee05c7b7e0e05c8b85874a40241cae306eb840003a8940f2a73474920084f88714209a5d87095c0498d97c61c02e098a821e0038f803146c25db317756850000a435707c049f00185d46116f17e5cc609711805e4521773961c00306d0ae9e552a735461ac3aa775589d555d820c762c18a7c38a6b421b4f1fcd0833c5235111cd093e014504efb111f6ac491b7b04adfc0e38203b4647b5b70ef6ec1a5c60536f81aa0e022278012112b6284084c22352c83151e3e12d807caf1e2c88beb120ccc590cb0f166cb0698040088342f80700304c5410f0014d142d172ae84c044151170582141b213098a1a0b31cd189544b4904ec5314501dd4c02f1f0065ed5c86f274ac8cc3af626ecd8abbe636ed98b8a3612000a10a43564188480248c0f49e0082b677d21a1b47e8300075248cc8e61dc76fc504ef80a2829249fa48000508a213c27512d2423906c02520954076037a980500050b8f31947c9189e13a69a0e01e245014504ef93f0f690c4ac4f10954c1914501c000a175247d30ee3b236fc9189e13a6940e51f8de4840589f00a48a1c8a083eaa815a2803a28a0392481f00050ba923e48c4f09d34d0789001ba3900c1ac1986d26321415c7e2261bc9d000702de838171454018358b80da162478ac9042443793a000e2dbf0702e68a50b10a00e8443f10911e41c6252016d0a84190d42e02405c1315043c0071f0bc01c5a00061cc9d8c8034501f908216a402d8851bf63004d9301b354548d6a2898c0f25c06bb9607ade81471e1d9c08330d4018369319263be4282b8fc44c86a1701202d879258262a087800e3e1780397814a066578266f6096db878784c75da3165646603793a75ec4dd5a14000c4001870142918a117137e3792101627c029228722820f920964aa815a2803aac44bc1b00907289c9da2627a8941e9446b40dda601a6aa14da585268e1bda184368a3c81d80d28a0392481f47e87ba9805e3e1780397895e09a5884b9661a65b810982221deb1a766c55d7b1375ac49d5a14000c41870a148c50a5ccc735a8a00513f0f65052944f10916496800288509a53542784e81ca270120dc4d03925317c73c4818c0001d3446b60f09da260120dc1d03913314411c4a1200001d34669a0f09ea2500427c208a10d17441cdb40c8e542db785f12604947d29428d84bc85eaeb5892b23300018832d1481c4bb9cb39683112d182eec3c92800623048019770042842e09f0836c822dd1072dd86c3950b71ec74498124c3c59b2c1a704c5410f0014d142d172ae84c040a3612ead0a3c85eaac8cc000149c783897700a56008a114ea83cac20d2ae82d3a00042545cab8060da128388e19143acbb1930d627d3d9e10de4e80071e354ab8a124670ce3d8fb27b2c78444a0a02241803a112b283c7b10b33442445d182ef051652130104350b80901704c5410f001c7c2f00716800188b0e41800d1280400ab4001977a447328c9cb01202e098a821e0038f85e00e2d00031161cc6906a2401450c6294148a4fcd113d28911833c483fa4ed1014501c003a934461cd081e9440872bd341ac2a42946dcb13b66ad0fb1b52cc3ce731043c9190655752b52d44b4e402d3423b453fcd0833a3e45914c3e4501c91206344721ceb58900007bd489da2000c1b58006b5ed628edd8123c9f0e2b831e6de08b87114aac5149ae02a68c144bb2092b80c8a42a46b4a81a94ce69d331a54ca1bc9d7bb5bc6c5883b662eead0a000ea4d11a79aa96276c0109f10e2940c8a10972ec384af1e32c0498a3612ed98bbab428eb589000622c398d1ab43ea412320ca98a38007526208fd0f00a2826b09ea5427694c0014427c50a2e1ac33f0a0fc90a00ec90e390911e41c624c431b0a841dc90cac980db8d30f3181e0020081a8035cb03c4350b80545c1b49838f47c02405b210e2c5c07b15080de43230f,
0x120c4949ec801d52081fc981245d8a0b76460003a931965ac38d6360686c4d8ab17694e055838371ae55bf06ab1162838125022834afa0f2bd4b8fdd2a5a8c980db2206131813cc20ba278010a10d4294834b4081330aa9aa32c84464d223e8c6892b4d08f1407331824ec502331024c82c44c2b18909c4741f21707054c181190503632c1a6c3c598091460f10ef5300b04c5410f00001c00d172ae84c043c263aef98d8a3612ec58a3c85ea0038f14300a41c8580c2ea9dcb8a6e2ee7b0b9a762de8acbc9e571646dc2a6c7063cdc08af6fc709bd1c16f045c388a56ec320d70153520bcd382e34a0b4d182835a65a6193797ac325d9049721e65b18b96462a580db95c0645217e68419e238c561e2cc048a38262a08780000e0068b9574260201e21dea6014bdab9362c41df31b770c61db317768c59d9b1575ec4dd6b127568500071e28641da621035465821caf4d06b0a9000686d30d50a42fc10e57a68358548528db96276da720135687e29a4f68419e238c568a7fa24247078875d6b12001d48a1b0e622d318d1250080145980324a00004006825459878b300e42d21907482425214312fcc3c92802008014698070024350bc1315043c0053450a84c04000e3c021960d349050c7344a2551442383c4584ecefb1408d0604690800e42d0b21119549c6831f1e92fc82dc2104d3818b4c030e182558a1396202d48a0dd21c554850585d0063492d2d1c3197707f614995830af20c2c06c00c1ace8b94072e3032b22060c6009dd008331813dc81433082ecb802e278010a10212d80783b01a514071793cb718ba34b0708fd0f1070d84350b8095970549330f16745caba1301104c5410f001c7c2f0072f0eed8cab23305ed5c86f274f217abc263af018e3be636ed18b0a3612ecd8a80000bd485237e4fac5c9e0702e45c1c0b8b6f8de8b7383b0cc40d59780f64f8adc4f2fe0d8048395c9548225503a09192994343a0ec0694501cd2c1c000ea4df93eb172781c1c0dc770761b8f4c3632c8dc6b4869ad3d8a93a0788b0048371f80e49583d45914c3e44c3460001d23e690d3c9d9df14e4280393a47e424a9a4708954c190380120dcad93f4d650d0e83d4bcd804b356100d3818b4c03167081d9213d6283ad880920ec0694501d718ba10f000c88182b2330003a937e4fac5c9e381716e0da523ee3c418861ab98731d8cb950d67453d51c59a8410b419476c3c59d172ae84c0441315043c00000e3c0158a90b39e29c9d00a21401c9e9ae28277c8495348e112a98320700241b95b27e9adab12469cb09a60cd560714d691821e0001d80d28a038a1a1dea601486a17e3e00ede022b7c0d6e302998c09d910309841744f0021420425b00f77cc6c51b09766c55e131d76cc5dda3160006ac830a4078021bf27c62ed28dc80a2761f0a083e27a08e290fc8a00e800144284d35a793e06e56d35b56248d2cb92b038a9f529d874a46b4a8b474925c5151734521c4dcd533a35454a54f39e9100b2431bd1352593e014504efa412a80f4adc4b4904f4a993b14c8fd0603b01a514075684b8cb069d3450a84c0424903fd4c02cc2234c88bec26286c6009cb802ee000a5bc044e080edbe06ae2810dc6052e3032dc8142e380f5ca144e501cdd0082dfc0e5bb068dec12db70ef2c8313120cd0582137d1036e44289e004284084b601ec590ccb4080c5023004008024f841e218295098031070ac47b2603601c00f1f00706046ab2330f098ebb162828d84bb362aebd89bc85eaf018e3be636ed98bbb462c000a14c735641884a462a61624103f0d8018bb141b160c43589e69e3f6c4818b262001b00969a915aba6b0728fda5838076035c5021aae2c1220164863789f00a28277ca280e4825511fa0c49207fa98050de4e95919800050b8f31764730ee3b19702e0dc6b7e48c4e89e03c0e16193ea530185dc1f96f29e5d41648316f2483b484,
0x135b14072802008015173210e3304443150812d43531701f2dc08009016c3c094af04d04c5410f00001c00f1f006f098ebb462cac8cc3ab428ecd8abb1628ef58d00007a6ac50a7d0d64fc8901141a17d088c921001d05a15a445e883a336341c25d0a0b7e075c1875b160c5a78fe8a469c9e00a28242c8599f41ea0a141f9a58b59921c7988636e486571a61eca9dd6b24ba2e1ac426020a280e276883a980521a85c0100400a8b9908719822218a84096a1a98b80f96e0400480b61e04a578268262a08780000e0078f80376cc5d59198780c71d5a14766c55d8b1477ac680003d3562853e86b2844f88580721223c8388e85420e1309864c06d9103098c0f2610bcb9607ae382171e27dc589eb2e156c98806b6611ab9838bc51e2d1ab21a85c0100400a8b9908719822218a84096a1a98b80f96e0400480b61e04a578268262a08780000e0078f803784c75df31b564661d5a14766c55d8b1477ac680003d3562853e86b2145048580a286314a0a4427e6849e9a00005109d30e88e314a23451e4d0c21cb10972bc130a000427c6f94501c4ed103ad624ead0a0a36120005275207acb5871ad2008c4a191227e396329008a211db015669806a6613897005de42f5768c580014407a4e9969ad13e37cbb802008c40e58052b05d86017914801c00c1315043c0032c1a60001ef1e148020388c20185d4a71713765bc8a48f60d21d80c85266e2810b8203ae000a5c60536f81adbc044278010a10b96c822b761b11ec609731805ed5cab2330ef98dbb662eed18b0a3612ead0a0001481c4bc176180030ba9b22e26c4b79b02f6ae4001782e45da3d8c100427c110a10b96f40a5b208ae0499b761b1210a647b29028d84bb462cead0a2b2330000520712e63005fa752de9ccb72795529dd5407028362c18d890316744b5842d2d3c7f1774f21ace8a7c38ad2173452352e1c4137f038e2459394072e3032b8a042e080eab119ae000a44d498c68bdb111f770c82dbb0697146e5d008372050dc60536f81adbc044c54e7c1e285054cd09e004428038a1020d2cc04c62393088d4c00e32f87a1091872d807c4e34ac98fd3225a6c806931e1a1070943164320100200316d4b94252a5034a0aed261954843f5192b284008a0f4fa834e652324a82d0a907180d84801ad035190894b8232cb06990d42ec60d30091468fc6f80700243c00213011d4c02f1f0064f411c50302ac8cc3bb632ecd8abbd634f217abc0638ef98dbb662eed18b0a36120001e9ab698290a18bf0185d4551770c25c477c860772483b16f47c1a8031734525e4f287117e1b480a793c69dcf12752de9ccb757e2cb6744b27c38ae080eb7f038de4322b12e0ddc22b8a042e380f5be1416ec435b50d16cc2e5c61797281e0a000530c184c703627c43b23130c9d144bb0e0c450f802008c6d1980521709c4775300ad8480464224cb069b420cf11c62b0f16602451c1315043c0000700345caba13011c7c0197b5721bc9d2b2330ed98bbb362aeb5893ab428ef98dbc263a28d8480007a6ac521436326b0838c00185c4601751845cc6096f17e5e4521773965ed5c80007a29196b104e49d13b2780e22fc061711805d4611731825bc5f9791485dce587024a9e4f1a773c49d4b7a732dd62c18d890316744b06b3a29f0e2b7f038e501cb8c0cae2810b8203aac466b800296ec1a5d008372050dc60536f81adbc0453188e09e004d2cc03263f4c447db4f1fc28434cb601f138d2d2e5074647b4c2235148d4cb20c4c590ca0e022c88beb1a2f6c50233120cc0112c20d0bf098a1c1e21906046c160850544590800e4f411a3f1bfd4c0290d42e6b40d4b8232c60d3450302d8480464224cb069b420cf11c62a0b4f842d0b211192c3c5980914704c5410f00001c00d172ae84c0471f0065ed5cab2330ecd8abc85eaf018e3be636ed98bbb462c28d84baf6260001e9ab698290a1d23,
0x114a4f9c183b35e86243851908450bc9e5b665c5bb84877ac69db317146c25591980001c13e5948f41ac4f16f2862ea4994f0d8018b700c0d6124baa212e2ceacb9deb123e1c0014b78089c701eb94288bc9e50de4e8bdab9f0e41d59198784c75da31600027cbb0702e49d4a080c2e20acb785190816a4309c0d8018358492ea88ec59dab123e5c0014b78089c101db7c0d4bc9e52f6ae43793af0e41d5919876cc5dda31600027cbb0702e49e49e80c2eacf4b8b392dece0bc9e52f6ae7c39070005d8381724e64941c27c04161d2927b0545cc560710b72604948e22adfc0e394072cb0e4b8e03cc88183800296ec1a5d00833309c5ca1453082edbc0442780117136e2840848207f2d807b162349e427a7709c9d426a730989fd5d78720eac8cc3b362af217abc263aef98dbb462c28d84800356291a59772348a19301b63004e6302797005c4f00214221add01c6fc166c30384f80813d82a0e216dca1880040124c0920d8448028e661e2cd960d3012464038018262a087800a2e55d09808e3e00d3984c4ea1353b84e4f213de131d768c5851b09766c55591984feaebc39070006ac5234b2eec588d0072165088699c2124248399b83e7c20d0ce21e0038f8030006ac523160124647300400800c89007003c7c01800356290bbb160d8020891278382a58c91920c8665c8e6000290d5b160100147306bb7a050500027020cc4f81790a1825c8136328a1930fe0d4018389cb6225dd960d361e2ce098a821e00003801a2e55d09808e3e00dda31656466051b090de4e8001ab1485dc360080064481e5cb03c2800138f0ec27c13c930c331c0dbc263aac8cc0a3612000d58a42ee1ad930fe04e278014c703628425b273892c049b1a43ec409310b0db0503641b12e4190c90d42ec3c59c1315043c0000700345caba13011c7c01bc263a28d84bad624000d58a497202002b161cc666c48180e094da6a4548e111b0185aa65fd3c96d4ea5ad3d87f06c026c9880b0e47c1c8846ae9ad3e1b9076036b425c65834d2481fb8c0a5c0014b78089c101db7c0d591030984175c6065b90285ca039ba0105bf81cb760d04f0021420425b00f2868741e8bf89c1ee321af47e22ba9805e3e00c9d8c689268959198766c5451b09790bd5e031c77cc6ddb317768c58001ab148c640431720c4f09fb4a1840fe418582ec50436006b160c4359d1b12061a78fe6966013e1c547e22a291a889c1ed588cd27c029a68472820f89e8238a0398d69000e23089da202862fca280eea601486a1765834d878b38262a08780000e0068b9574260238f80398417663027700052de022704076df035714086e3029718196e40a17280e6e80416fe072dd83413c0085081096c03c3793a564661d9b15146c25e42f5780c71df31b76cc5dda316784c74001ab148c640431720c0f45f8060da16435903b0c0e2ce8964f871558976694351b0a5e89e399a618127e394a280e7280e49da200de4e959198001d498cdd16fc0f4a10703591407300a2826909e9450005109d14227d13c7301363239a5c0178a211c4f0026982fc5090b14a41a6615565834c048a3e3e00dda316146c25e42f50000f4d594317e182420332ec031c00142ea1b8b98912e244cb78e9b781ae45a0e9062de3fa098fabde5c813b1c48ac3038b0418ec0167632399a92ed694351a312a6887f6288478ae94627a4d89692a24a466982fca110b27e448350060da406bf1654f87155897068419e238c52f2794d69000e2309960d301202dc388263e3d1bf81c62e03dbd825626189bc86462224dbb84561e04ae18bb97e632dd88696e042db8789661a6da86896212ed985c95e09a098a821e000a280e276883a9805e3e00cbdab9564661da3160de4e9ddb19766c55d7b1375ac49d5a140002901e9ab14242d14326036c6009cc60792e035dcb03d6f40a38f13ee0424d970ab6240c35b308d3423c5e,
0x1564661da316766c55d8b1475ec4fc39070009ec04247b124f41e1760d6014509ad2b00241b89a072265ad03768e1bcd615235606e6303c9661a45000213e28ae581e71e27ecb9e0076037a9805e3e0f5e131d75ec4c51b095646600027b8971781e0a40d6c98a7977004011881cb00a560bb0c02f2380038018262a08780065834f8f83df0e41c0027b01029038947038df82cdbb0696183fcb601ec587300400800d143260366a8a91ad2873181389e004284a2b802045dc1506c00c5e47000700202405c1315043c0071f07b6207d2b2330ecd8abc263a28d84f8720e1bc9d0004f6c3923b1927a29035070286030ba86e2e6244b78e991612a418582e28aa3e93070e209bf81c6f6095bc864b862eedd886b6e1e2da8682f6ae559198776c65d9b1575ec4dd6b120005e03806d2ece04509450655482234b0a4c592ecb706841c465ba0390642337e452c54b4172019614991752865bca0004008df440a7d0c600d145b910a5c5155830aec9858cb415cdec12d621aed2095db70ee0e004cb20de0dc1d34644ad681bb8a042d300d4c604f71814cb802e5e4700070020ec06f5300a02405c1315043c0071f07b13087c5104717c3e83d2109042a5541ee5dc153802056207d3b362aac8cc17b572ec58a3af626f098ebbe636ed18b78720e0013db0e48ec649e8a40e01b4d689f2860241caec06e26aada976a4b11ad17563e3d1581c5354548d69439823725f90513c008508bbb947aae20b2b84209c7307710275c304a924986460ec9141b81d80dea60178f83d8ae9422f87d07a42120854aa83dddeb1a776c6451b095646600027b61c91d8c93d1481b53e17528601c85a1620e38d088ca21210a128d1a4e3420b866626a9802004b0615c01a286f6095930b164258d8f962b6e1deb10d7aba35aad8d59641bc1c00968c8941b89a698069aa8536a63d5ad03700e0041d80dea601486a1701202e098a821e0038f83d8be1f41e908482152aa0f797005e63027564661d7b13784c75da3160009ed872476324f43689f97d300d69434ad1817913c48a0d80483927c8fd0603b01bd4c02f1f07ad300d4b802ed71394c861ef118f3b462c00036a7b61c5084fb196366b5a903c2749189f08c20c9760c8460084958a968b0a4c9be88162e1fedc885b0e1665a0ae6fe071a412bb760d08599789843e5b052278029a503227e37aa9095484059229612826aaad8d58ae8080380128a0392481f21a85c0480b8262a08780047e833a98054825538f83d564661d8b14766c540006d4f6c38a109f632c6cd6b520784e92303927c01c83a332129600030e00c438863196364280212543491ce6a3f3a7528fe55d1ac0e0048375b711c6293b4f00f48034e048d088b3550a6cb0699ac2a4024059ab1e2c3ceb57f202ddc22db331304c5410f0000ec0694501dd4c02f1f07b2e843ab2330ead0a3b662e0013d8a40da27e604af2004f8d78c8b665c657019564661d5a14000295bb0c824a5cd9df8720e000bb0704e6464641ae27d2b80c8a417d72c0f5bd028e3c3b38145524c779700185bca189f05372432dc70436ccb8b7b5f4e34c3b8b13cddc2406a00d1ec6086d0b25d511173325655595932d961865d835485e4f2bab428ac8cc17b572ef98d86f275e1c838002ec1c1bf27c4ee2f80200545c0248c90f00000d14007168c6009b26036c8438b1701ec542071f006c3d169aa2a46b4a2cc431b2e035cc6079304444b70212d4354b30d32c4258a00046bc5f3c0638ed18b3c263aef58d3b362aec58a3af626eb5890a3613eed6f2b2330000bc27cb90278b8dbcb942905f00a27a8949da2607a4ba2e1ac2828e09fa36286d68a280e076035a601a68e1bda28f26b40ddac1c8ea62f4001784f85c6584b298f2e6629ad28a9e01ea20274028a1b5927e8d49e9402828dca280e076035aa85369c093a98bd358548d59e49822225d0a014000adf81d,
0x161123581c815fcc5c1fb180c0c3cd9f1f0f4e3cf5388590df15e17601972cbadc458f6e15d979368d6d38b544ded2134b4222cac0281731585bca69750585c4159ac02b20d05c8e60b210c347b40a6bc52870090df88bb8b2086ac57b810f20246d9a905e69c171a505a68c1437619131d09cc061b2d185cae032ac8cc17b5726c5883c263aef58d3b1628ead0a00014a05459d172af04c5430e1d084c0410f00001c00c7a091c7c3d06a00c5d860b761900246d86d1241bc9d00014a1c0240d365a24b8fabd2ec304ba94e2e29813c96d4ea5ad3b96a4e6760389862e6530b791493262247935b26c12c490290a26c048db7021e5c59043562bdca8cd000294368922ecd84e52b00a06b00a9af4e7740f5ccd20c68c141a505a69c171a905f2b80c9ab15e6c5882b2330ead0a3c85ea00052b9519a388b88f30d8018358488f6305c08792f2794baa77716410d58af6ec3203793a0002943817618234d96955e3e00e6690601236de42f5000294d58af32aabd603194786a8669af15f6f0b9cb90f36c822b76190ac8cc3b462c00052b810f2030b9a762de8acbc9e52f6ae4003770e05d0bb1707003880306d1e61ac241700191ec609771b65d53bb8b2085cd3b16f4565e4f28711d2e04669ab1c4dd86406f2745ed5c80014a0246d8060da4d435a0691c4563e94a6447e1889ed84e23a0a06c20c46c859080e23a5c59046f036dbf1173563883793a000294049771b65c9a5118560140d601535e70add9e996c62cd182834a0b4d382e3520be57019362c4159198756851d9b15000294d537e22e799a2150560140d601535e45eda9e796036cd182834a0b4d382e3520be57019362c4159198756851d6b12000294d53781b601c8699d21230e0e1f363231e4289b0d80183591b702334d58e20e23a487800e3e1e83793a000294049772144188dac5b86b19a926d560141c3a0d358056459bd35e6518f9f6420d321119e21801c8484282e7b9891b58fc8225f2113460a0d282d34e0b8d482f95c065bd11b35638887800e3e1e959198362c41d5a14776c64000a50125dc851060d646c91b462a2ac0281ac02a6bce0db73d12c8c51a3050694169a705c6a417cae0326c5882b2330ead0a3af626000529aa6f446c0390d338424849073360008710a8364240306d26a1ad0548e22b20cdc3223f0c5cf942721b0683686f27400004870714dfcbb90b210491aba70560140d601535e46ee31749864dcd182834a0b4d382e3520be57019362c4159198756851df31b000294d538b208030b98912de3a641a0b8fabe5bf1e96f079edd172b68798bc9b4694461a2150684459580502ea0b0b882b358056421862ee8be3da0535e296580db96c62dbb0c83460a0d282d34e0b8d482f95c065c08cd356388bdab9564660d8b10756851d9b1575ac48000a50121c4749766c272958050358056e81eb35e3cdca1887049ba4c1be976412669066ec320d182834a0b4d382e3520be57019362c4159198756851e42f576cc5c000a50e01b4d51711e6335a69c3560140d601535e2bede1739721e4d182834a0b4d382e3520be57019362c4159198756851da316000294d538119a304b99480005e0bb47b182030b98ac2de144ba82c2e20ae470b890c0ee42033714085c101d700052e3029b7c0d6de02213c0085095800801001a2864c53c351432ee0a8389472f23800380101202e098a821e0038f83db103ea250908be1f41e908482152aa0f72f6ae55919877cc6ddb317768c5851b09f0e41c0027b61c91d8c93d14838007b161cc6a8a91ad2b12dc081770541c4a3bb362be1c838004f602123d8927a0f05206b00a284ac0b7b0c1fe4109162c974b900c20e230ba82c83211a4203362a741c0014aa2800b8b562de502de06b06c0253e8189720681c89969a895a48ae68e1bcbc8e0076037a9805e3e0f62509089843e5986996a1a9bf81cb76218bdab9,
0x12f20a0001ab2ec1b4388232785e22803a6fa205bd82506c025888fbb72216db8770720ca8c8f696810259062aa4111070116281198906648c54d0685f8302360b04282a22ca1a1d21001c1e8bf216858838e3416571088ca84a346948d2a4e3419087163e3d2608dc97e416e20b2b84209a6018710275c304ab1016a460ec9141ba4282c2e803109808076037a980521a85dc101db7c0d53e0204f61fd3b8cb6960b93a9414f24f4b9a29714086e30294e6466c38596fe072dd83496c03d8b0e600801001a2864c06e6302763004e5c01700e0040480b61e04a5782d8262a087800e3e00cb787913c00850945700052de05b0e206452815564661d8b1475ec4ddeb1a776c64bc8282f6ae451b09768c59e131d766c55df31b4feae9db3170006acbb06d2e01e50b10a00e844ae90911a41c365291a50642341524cc8438b15080c4449cc11b92d442cb1421710595b81036d03238813adf06cb7847d2312fc804b44350bb8e03d7285100400800d1432603731813b180272e00b809016c3c094af05b04c5410f00001c00f1f006ef58d3b1628eb5892b23301c40cbb462cf098e8003561b44f96f0f2030ba86e2e244e4584a8fe4c4360060d6140b9a29714086e30bc70407661830b7c281918982de8fa5d87084e239c701e63649483007b940f085a1698e06d0887e64e8a2900b600401084a5800a3998c01370e209bf81c62e03dbd8256f21925c06bb862eedd88696e042db878b6a1a05000213e0880380121a85c0480b61e04a5782d8262a087800e3e00cbc8282f6ae43793a0e20655919877cc6ddb317784c7452815768c59ddb19766c55d7b1375ac4851b090006acbb5bc0b6030ba8aa2e23be4303b9241d8bc8282f6ae40017671e5b9c19720d6140102793b89d4eba7b1f49f4eca772d563c9a5830af6248127f574001bd386700c65a6a720da1200390b21a42447c2613041ce042a106c881831a0e0c980dcc21792e8504c607971c10dbf03b72c0f38b170e0c1db8f47d23ca6c870a24350bb790c96d4340020080147331701f2dc08009016c3c094af05b04c5410f00001c00f1f006ef98dbb662ef098eab23301c40c8a502aecd8abad624000d58a10d65bc178204fa0e13d87f4ee32d3faba000c5da5a724f09d2c302e38cc881831a0e0c6009cc20bb2e843cb802e0205989e004c38788a104c01c00c1315043c005172ae84c0471f006ef98dbb662eed18b0a36122940abab428000d5caf05a794388190005e4141c66440c18c0139841765c01713c0098d1f514209a0f9f095c048d501961c02e098a80100b487800e3e0a1df31b768c5851b0914a055d5a140001c40c822b7a0504f0027024cc508269086ea570436985f8d61526845263d0d86ee116d982e2f0300bb819768c5959198146c2452815756850000713540640d34d3746b0a94852666ac093800292bcc4dbc0452e00b89e0042842e1781805dc0cb0e01704c5410f00002016f1f0502940aab2330ead0a3b462c28d848000e36cc170d88f6525bb84568610ed985c95e0985000213e106e883972a16e4c0f06c00a2b425c358549962da35600c0305e49207fa99392f0300bb819564661d5a14146c2452815790bd400071e3e0a0048393f80dd6e44705d52c16a3f43cc44499aa2a46b421b422931e86c37708b2c425db30b92bc130a000427c20dd1072e542dc981e0d801430f1675a12e5172af04c5432c1a684c0410f00001c0083d1480ec0694501c9240ff532725e0601770322940aab2330eb5893ab42828d84bc85ea00038808e3c0b46293b21c000a230e88e0b90d24739a0018723ea960b40483730a0e50203d1480ec06f532725e060177033190140a502a00038d696c00a11893f35e4ed2b94501c50d0e83d149d4c9c9781805dc0c8a502a00038c6405051d3d0e10128bc528150001c4bb81900800d1400545cc9830b211dac547510f00001c00c92,
0x1626ecd8abc263aef98dbb662eed18b27f575e1c838003564244f8460b56240c380028d342b5bc0d755439c850c12e409b194b01b0890050cc0d804b1701ec4c3103d2172dc084b30d201c0083b01bd4c02809016c3c094af05b04c5410f001c7c01a7c0409ec1527509a9dc272730989e42797605f058210390b6ac8cc3b462c2940abb362aebd89a7f575e1c83871032000d590948e2843c818b10169a6a397000509e87d482592de06b8bc26ab112f90a1825c8136b41558ca58b2c2e80286671c0781b00962618836006b940f01e90b9661a4358fe9261845000264e4704f82798e54c9d8a647e83003801076037a9805e3e00d8781295e0b53e0204f60a93a84d4ee1393984c4f213cbb02f82c1088386c82a22c1c85b564661da3160de4e838819784c745281575ec4c51b094feaebc39070006ac8494248c1c41389e00531ca98a102091c224b601ec582d94343a0f46a44f10954c1975300bc7c01b4b2345d8179070d905445bc263a28d848a502aecd8a8003564241c85b44e4ed1335a0aad54663452cf6585d5911b560503b8e03ce24593790c97281e5c54256d4340a000427c0bc930c331c0dcb9026c9c41b194b00080206c224014730070020ec0694501c02405b0f0252bc16c1315043c0027c0409ec1527509a9dc272730989e427c2b11e50d0e83d1a913c4234b2345d817f5300bc7c0193d0b6ac8cc3c263aef58d3ad62428d848a502aed18b27f575e1c83871032000d5909072c582d8021421e04f817b6c0965c8136f415d8ca580d8448028e662e1112305bb0418da30998942400380101202d8781295e0b6098a821e0013e0204f60a93a84d4ee1393984c4f213ea98322868741e8d489e211a591a2ec0bfa9805e3e00c51b0914a055d7b13768c59591984feaebc39070e2064001ab2120e49e85b0ae1b00337b04a1ac7f5b70f0c9c8e0a000531ca989f35c02405b0f0252bc16c1315043c0071f0065d8179070d90544586f2741c40cab23302940abaf62628d84800356424a113db069182d81648e1cd22872aa81d12093c8a208c9e00a28226c9d89227e1ed2189589e212a98320700241b87969c0c6c5075704075ad055b7c282cb09f9761c1c701e698061a58386365eae503c4f8082918c998e06d3d920420045938836329610685f85623c8400741e57905a802164348388ea547de13098004012c38b700a3991fa1e6440c0a1a1d6fe0718b80f62224e610bc07a42edd88696e0425884b1400084f829b8e085c58b84ee64a478ac904244b900c2de0bcba82c2e20ad3c8f94ea3e242033b10124350060da1c5c0014b7816d3991900e00509808076034a280e49207fa980521a85c0480b61e04a5782d8262a087800e3e00d5919876cc5de131d4feae85281577cc6dd9b1575ac4851b09f0e41c388192f20a0bdab90de4e8001ab2ec0bc39a4602d5503a245438904c8c5107c9240f800ea40f11f31869a0e5211411362c6b10d748c29a2f8e7001c78a110964cd6c1c93b1248e5238734826409d87c27a08eaa05627c56e290fc8a00e8a280e286874007520788f98c34d69e0dc3c835b7e0744f0027060ec5082f90e145db31756466051b0914a054001ab0d65bc1780906e2681c92d8be39e2c1102740289f8c22820f89e8238a09a9aa8ccb22369c48b2b8a3726007164034a9415d2868750821607a2fc8500720e2308484283211a0b86662a1018986296a216598776b4155a6018b70206db025b2c2eac405a6f8365bd22a9263be4282b9006d8b80796960b93e0204ea5053c93d4f61fd3b8cb2e68a6c38596fe072dd83496c03d8b0e600801001a2871c0799301b7140858c013b9428a63027b8c0a65c01713c0085094500e0041d80d28a03ba980521a85c0480b61e04a5782d8262a087800e3e00d39919700052de05b14a0555919877ac69d8b1475ec4c388194feae9d9b15784c75df31b768c5851b09,
0x1f0e41c002752ee1342678720e0013997709888c38819f0e41c002792ea2911178720e0013b975144887c39070009d4ba8a13241c40cf8720e0013b973140cf3c39070009d4b989b082f217a800ba027c20938790bd4004cc13e2681e3c263a00050cc6b940f0513c263a002e509f12609de131d0013184f827142f018e000b9027c4930e780c70004c413e23c5e3be63600050dc698423414bbe636002e309f052175df31b0013084f85d424ef58d0001437144588877ac68000a19822206e3bd6340004fdc598221c5dbbb63200050dc310c415ddb1900027ee1cbf10a281db3170002865d5be1060d5db3170016f84f83510eed98b80097427c4106b768c58000a19716f035822768c58005bc13e0880bbb462c0025c09f02e219d9b15000286dd881020ecd8a8001432dc08034766c540009f96f6ec1a30a762c50000a1b721e4353b162800050cb50d4215d8b1400027e5adb90f01e1d7b13000286db8770d2ebd898001432cc3487775ec4c0009f9676dc3886875ac48000a1b6a1a025bad62400050cb1096841d6b1200027e58db50e0171d5a14000286d985c04cead0a0001432bc1303956466000394ba20e40f2b2330001c75cb03c19559198000e32e4865042ac8cc00071571c108b2564660005c47121b0412b2330002e13870c807559198000e0adf81d028ac8cc0007016f40a01c564660005ba6fe07040ab2330002dc37d0c4095591980016d9bd8250c8ac8cc000b68de423045564660005b26ee1141027f5740013c2724ec9d13d27c040030bdab92f20a0001722e05d8ba16e01800852815146c240009e140008030710321bc9d0000d81a803016482a4522961486256a79ffab6356a98320700241b8400760352481f6964681e90b47e8798889396212fa98056a648ac793470e20ae18bb68e18ec18570d84498b80f96e0400480b61e04a5782d8262a087800e3e00dbd825b6e1e13e0204f60a93a84d4ee1393984c4f213cbb02f4feaebc39070e20655919875ec4c52815766c55ddb1975ac48001ab1429182015a4180468e9ef41e8c908a344162260c08c20c01c858a74840589d23948a1c920854aa81589ea25698062c405a700052de06b90a1825c81363216d098080760352481f21a85c8484662a1025a86a2868741e90b47e8798889396212fa9805004010028e600e005a3863b0615c3611262e03e5b81001202d8781295e0b6098a821e0038f8036f6096db8784f80813d82a4ea1353b84e4e61313c84f2ec0bd59198768c593fabaf0e41c3881975ec4c52815766c55d6b12762c50001ab1429181b8400144fd3594149cd58404521f96489b34e062e281093d0fb6284e5c61784ed1345e134e080ec8f1dd30c1835a0ab6f8503231316585d4871572ec3842711ce380f31b24a41803dca07842d0b4930c331c0da110fcc9d1452016c0ec0694501c4350bb4b2344242314343a0f485f5300a008020051cc01c00b452cf6050386c224c5c07cb702002405b0f0252bc16c1315043c0071f006de4325b50d09f01027b0549d426a7709c9cc2627909e5d817ab2330ef98dbb662ef098ea7f575e1c83871032eb5890a502aecd8a8003562841bb190b61c4a1a1d48e1e41e90b1400084f846ea60178f80314a05451b090006ac84846030d341d5880931441186a00c4f0bc06d0b0c447db7d102dec12b7f0394647b5b910b6dc3b8360136ec1a20e0232d0204b20c40f45fc8207f2d8079731585bc28a110fc5c415b1408cc48333163892388ac863794809448418e0112c326036e2810b22060e080eb1a0e0e000a31802731813dc60533082edbe06b2e843dbc0452e00b80700284c0403b01bd4c0290d42f61c8fa7c0409ec1527509a9dc272730989e427b4b2345d817c1811b07461a0b31c8342f809016c3c094af05b04c5410f001c7c019070d90544590b475058210390b61bc9d0710322940aab2330ec58a3af,
0x1974209ab036984175ad03798c09ca1a1d47e8312481328a0381d80dea603cd600500027c1c83c48cd281781648a1c92085447e83124813ea603c002464855541681c6fc166dd834b0c0e25b0523580140009f4fa1b5a581f5f8df4314801d56e43c3144bb610b4cb415c41ce0348256c5c6c44c21edfc0e13c0156ec1a13b2236181c4b60a5168c134a0645050d93f1bd57c8ed5212a9080b2450e55500d80400800d1430f166024e32412a8c9830b221dcc685597315ac60301710572483b48e1712181dc9017321019b800296f01138203b6f81ab5606d3082eb8a04371814b8c0cb7204938e03d7284994343a8fd0600700304c5410f00145caba13011c7c3d1ac00a5140775301e9240980013e0e41e2464fa5dc3581b0be8300890800e83c4a10b42d47c5a9071c682cae211194c5c6c4251a34a4695271a0dfc0e3211dac7c75dbb06923507c8b41d6181c4b60a4e24363870c8d2935dc510f70c4293e015640664c00a7638914be1ea4ec3e3541acd486ac52259570ea55a2c355c5814107c4f411a4402d1403a2433a4d300d4b802ed38124ba104d581b4c20ba50d0ea3f4185c41597315b2405cb8c0cb720492412a84350b80400800d1430f16704c545172ae84c043260c32483b38e03d7284980938cc887748e170e2810dc6052c6030484066e000a5bc044c6855c86076e080edbe06a43c00007003c7c3d1ac00a0ec0694501c92409f5301e0004f8390789193e9770d75500d81fea603c0024902603ba980f0005140700dea603c0003b01a294d6005000abc090bd3580140075301e31cd58030006b0028db2761f09e8238a44b228074aae2c2aa8724880592095447e83123844486256a98320700241b95b2868749fa6b07a979ab08069c0c5b0096698062c909eb141d6ce103b10124350060da161bf81cb760d24103f96c03d8b0e100801001a287280e59301b718195c50216440c1c101d7000518c013ba010663027b9024ae3029984176df035b7808a5c01713c00850840b0e47d3e0206963993d82a4f213d3b84e4ea1353984c2ec0bc0480b61e04a5782d49207ca280e076036098a8ea60148780000e0078f8030006ac0185ab12061c001469a15ade06baaa1ce4286097204d8c85b06c0241c88448c100360e262e03c1e8dc96e0401d80dea60140480b61e04a5782d8262a087800e3e00d3e0204f60a93a84d4ee1393984c4f213cbb02f0006ac508400144f44813b220504d513f0f712c4cc5925b15d0144f1085140734b1cc50d0e83d1b9d4c02b5324563c9a3870c970c433551996446d3890d971445b470c760c2b86c1c4c5c07cb702002405b0f0252bc16c1315043c0071f006dec12db70ee9f01027b0549d426a7709c9cc2627909e5d8178003562841c8841c02940a8004f6c398ca4727a054a78a502a0013db260d60f225c5e050514bc8280e20640006d2ec285c08192002940a80013e1b657a7b9803c08c871032000bb2731de2f8388190005d9bf27c4ee2f8a08710320004f9762e49d47493d0e20640009f2ec5c93c8e82342940a8003565dda58e62242940a800356020bbb160d8388730a502a000d580800ac587090b14a054001ab1420f46e2530e206400586e3cc5d91cc3b8ec65c0a46274df81e27d278509c1b8d1b694838819000e05c79706fc5c98bd871b08a838819000de9c09711a88a438819000df9c597319a6fc38819000c4050a4628400cb88c82a42940a8003546b063a3e0e20640037871e5bc62b582f20a00027cea45d53d83948e504613572f20a000173ea49f0a08c14705e4140002e3d493e1411808dcbc8280005bfa927c2822fd1b179050000b8f524f84fc5e2352f20a00016fea49f09f8bb2805e4140002dfd489ea7c164d54bc8280009f01cf5248e5bd3d93b15ed13ddade000abcd68a50541c40cf8720e0013d97705413fc39070009e4bb84f09de1c838004ee5dc2704d,
0x10460e53b84e2ec08c0003907827d3e06d0462b4b90309202e5c6065b902480009f4f81ac13a4021442615ad98343380404164c2c58c073ac435eaa0748be1f62882364258c9e00a63e58aae8d62769e2ad8d56aa14da98f598221e5f885b881b2e1064710369c3134b20ab6c71dc4f00813d82f62e1109fa6baa60c9a585296e0d2dd01cb244d8a08c16fc3353b8a04ea26e478ac2e40b9a601a97005da7024974209ab036984175c5021b8c0a5ad03798c09ca1a1d21e0038f8dd48c06d398ef28a0381d80d358017a980f00027c1c83c4f85d83682321907cbd90800ec6c261071c642c36c251a306c4b80400800d1430f1664350b80700304c5410f00145caba130100038f31663cc818cb2701010408a0d2be83caf2111934b96bd2a3ef488bd20b42a00802107380c3c5990d42e0242000545cc54b432155d614995911b4df4313890d96e43c5c510ec9858b1a2c12d0574c00a75886bd56258d20efb544f117c73c530f84e80513d05e8fcead5e532c8957b4c0352e00bb4e0492e84135a06f3181394343a01c00c1315043c005172ae84c0471f1ba9180d9ac00a0ec0694501dd4c0780013e0e41e06d28164c9f3164f60bc8490b2850686741f2f8000873166360242010921642a0d0ce83a33c040b361c0558c073aa81d22882300e006098a821e0028b9574260238f8dd000d341ca4762c9ec9e82f31e4f00523e0805046013f1785c00617505c4ec2096f05e9d474a791d0e2810dc605250d0ea460369cc77f5301e5140700013e0e41e27c2ec1b4b902e00800c4c00512f09c86c1a0da4282631705d61c2cb22530dfc0e55e3056ec1a45b28d2d82913e014d291393d02a02405b0f39cc84b1d4b5bac7cb155d1acd0c21d5b1aad5429caf1e0d4c7acc110f2fc42b1a242504615c40d9708323182409e81038813ae182558a1396202d2771452307648a0dd21c55485058e000a5bc044e080edbe06ad581b4c20ba50d0e80700304c5410f001c7c6ea460366b00294501dd4c0780013e0e41e27c4e41b53c2742745d41705f21001d0601120e38d0595c4223290789484a346948d2a4e3428f8b50084940380142602086a1701202e098a821e0000071e632c6d8f32061cc588504c13b230763890d85d0065c510e5c4204c00a68fc9db544f0d38124ba1046b002f5301e0ec0680013e0f13e1760da5c8b713b0820813d8af4ee5b09d00ab244d89f8bb2822fc9e8b291e537a980f28a0380038b07250923a7c4e41b53c2742de0bc7934444d2c43813a0156d02313f1765045f93d164de06296e0185d420971080c5c1727a0409d474a791d09cc779770729dc65d870b21b00306b0609f40d97319adfc0e5bb0692d82934a05e8fd0638a04371814b5a06f31813b8e03d7284994343a6b00283b01a5140775301e0004f8390789180d90921642a0d0ce83a33c040b361c4f89da786aa14da98f598221e5f885b881b2e10646344858c120710275c304ab14272c405a9183b24506e90e2aa4282c700052de02269c0925d082704076df035286874039f18262a087800a2e55d09808e3e0f4d6005076037a980f00027c1e2460da9ed8b1750820289d9df27a895a48ae68e1be5a8789661c6dc062b6c095be0d92823009f8bc6f4352401b669806a5c017700052de02269c0925d082286874a280e076034d6005ea603c0009f0788f93e06d2e21001027b0549e427a7509a9cc260004f89d8bb8390545d80627a0409dcb62735545bc289750585c415a791f29d47c59213d6283ac8607721019d88092e000a5bc044e080edbe06ae2810dc60520004f9724f81ac180502de144bb81b90c0ec350060da07dc101db7c0d5c701eb9424cb98cd6fe072dd83496c149a502f714086e30293580140009f0720f12327d0360592096448a2c2b10d7aac4b22f8e78a61f09d00a2820f89e8238a01d2aa82d4862549fa6baa60c9a601a97005da7024,
0x16ae4f5203270109180283705e4288510983a33e0d0ce000c64873160120b80513f1764f45914501dd4c078002849f0a013a2de0480616f17e5cc60f5301e000b81764f85d0a080b0409dc5f27b2409f40c2791f29d47c5880921a80306d0329cc77977016e000a5bc0d72e40d34d0066b0028a0004dfc0e000078c600185a0d801ac48180d60cd3e03990a1813b84e700052de06b97206850002358014003186985dc0583a8a20f81b0092800b81ca2727600c9ea252868741d80d696041aa82b28a039a3823ea603c0003c630d34018394ee138bb0304fa156cb1e164cb618f2d285631211a3d61c02c8300721a4fc0402f2e6335c5021b8c234848a621629d210169860d92387348a1c92085471c079c101d6ae3feaa056b940f2df08306c026638379760901c92947e4edada2669e9e22d911890318a1a1d8262a087800e3e1780397970e0a55781235600dbf81c140009248133580141d80d68a07fa980f6aa0ac0003c630d349d8032021b00357e3ac1ac2827a3265bc62b770366ac01aaf024de411000285c79c1b8f48c5c9879760602703600690e2aac59210d6140ba00c4f464cbb82f6287bcb88c86228928e15a6368cc010044180440292741e8c908a344162260e0a98302308300761e2cc86a178262a087800a2e55d098082de314858a721229b8f85e00e5e4b98cd714086e308d9860d9ab8ff8b6444d580355e048500026fe070d60056f2088001426304ec1bb8371e9192180805e018368d90d60ee400ea90e2adbe827000e0d8d3152ee0bc39a464735502b2413208fc450360124f80503944e50d0e93d44bd4c0783b01a5140734b020d5415b470460001e31869a5009d02e0d9714178007120b4299ac00b304170006aa0ac325c305a001c38290396ec158006fe070291ac00b2dc08000696040315b9052001be82715c6b002cb504e001a482604b6dc130006f6094379ac00b2cc1180068e08c235b5044001bc8221e46b002cb103e001a281f08b6cc0d8006ee06c219ac00b2bc0b80068605c458a0004002e282f110280010009820b8430a0004002e182d10228001000b760ac080a00040025b8100f228001000b720a4350a00040025a8270ee28001000b6e098348a0004002598230d028001000b6a088258a00040025881f0b828001000b6606c130a00040025781700427c0b800140008a313e2b71687f83601250d0e83d03e0e40db5606cd381234c0353082ecba1052e00b94501c0ec06f5301e6b00280013e05c69809147c7c2f14235801cbc93f1cacb46fb194bd1749745108e4ed1034c0352e00bb5839131047b602ad3304d14501c6b002f5301e0004f83d03e4752102d48e1ceaf182aa81d18ca5e8b660e2884707806da601a97005dab036984175b0156998268a280e3580140009f07206c3690a00f06c4b907380c5c1190908505c3331304e01002003450c3c5990d42e024e33260c2c887731a156c60301760185bc2897315a5d4161710572483b48e1712181dc901732101986a00c1b40fd172af04c5421301043c00007003c7c6ea46036e000a5bc044e080edbe06ae2810dc6052e3032dc8124e380f5ca1260004f83907806c0e37e16f6ec1a5860712d82934a0655482248207e9180da7c0465d8061750585c415c84066e000a5bc0445bc28c86076e080edbe06a5cc56c901721a80306d03ee3032dc81246b00280013e0e41e317046095bd209b6e1c6c10639641bda31ffa9ca4a3f14b48c06d3e0232ec030ba82c2e20ae42033700052de0222de1464303b704076df0352e62b6480b90d40183681f718196e40923580140009f0720f18982704ade82bdb70e360831cb20ded191293c44e4ed3c35504ed2c0fb4c0352e00bb4e0492e84114343a9f0119ac00a0ec0694501dd4c0780013e0e41e06d03e1b1c40dab8a21ec80cc98014cd600500027d3e86d6aa09c1186c00c1ac1380013e0e41e27c,
0x10245dc141711796f841a7d0292ec1234f1fb55cb031b008c980197319ae2810dc611b30c1b246472d5d35a3f1144f80513b02a9042a14107d5502b4500740d8048390264f512b4c01650d0eb87053d4c078a00046b002b7f038d2c0803b01a514073470460001e0020c25d80cc92174e002406c00c1ac4fa732cd65c2ad8123c9f003b8e03d7281e4c706ed6c97d63162c6001a464728fc4513e0145041f4500744f512a410a95502b34c0160d8048390264ec0a94343a28001387052dec12b4503e6b002f5301e0ec06b4704651407000078c980189fb2e780350064f40803684a4f22913a8a19141b93b8be4e63bcba00c2ee0a0b88bc2e6335c5021b8c236618366ae9acb78c571c07ae503c98e0ddad92fac62c52323947e2289f00a2820fa2803a27a89520854aa8159a600b276054a1a1d06c0241c81370e0a5bf81cea603dbc822140008d6005076035a382328a039a58100000f19327c00e1f908011a404a10685f83a30c8400741e2508586da3e2d60d8974168540200420e70001a2821a85d878b30120b98c0038262a08780000e7c58b844aa65fe2707ba2e55d09808e3e3752323947e2289f00a2820fa2803a27a89520854aa8159a600b06c0241c813276054a1a1dea603c1d80d68e08ca280e6960400003c636c9c02041012101908ed21e0024689de3e1e99306163e3ad8b83f9242ea4584a906160360060d61d58d014b2e156c58314f80a0bb01571c079c101db940f2df08398e0de5d8246b6899a7a7863000da600b7120b5c38296fe07050002358015a281f076035aa82b0000f09d815090e040c86c00c1ac282731dec6001b4c016e080edbe1072ec1234f4f05bc62b8e03d7281e4c706ed6d1317319ae2810dc611b30c1b3571ff16c888360120e409b87052dec128a0004dfc0e1ac00a0ec06b79044d140fb550560001e13b2ec0540c977156e00814860541b00306b0eb62c18d883b2e080edbe1072ec120a00046b00280069ad398d27d0283189d2278924a4a1a1d27a895a600b696041aa82b28a039a281f076035a3823ea603c0003c07204c4813c44f12c4c8380120dc0593b02a50d0eb4b020d541594501cd1c1183b01bd4c07800078d30058164825512191d48e581228b0abc80eab0fd47e87988a598fa4c1a702a90e2ad8d84c63e3ae4584a6ac0b2478ee6462621388e20c01c85a164221fa900b621296086a1700401002a2e6423b64689d62a3aa408d90120b887800e3e1e98b83f9061618c00300e2d1879b38f6bccbb0190d801835849b120613e0264f602dc0014b781ae5c81a49204c50002358015bb81b6fe071be8277120b5c3829ea603dbc8220000f1a6037016085c5936b8c236c98809860d8500023580140027d0db239ab02c03ae0c4e5be10762c18cbb048280011ac00a0013e86d90cd38150490d401ac48260da064bb828140008003814f49f0130394ee1380027c2ee0a01027717c9cc77a751f09e47cb7f0380013d27cb125d81302c9080ccba00b0d40193e8180da066c40fa2ee0a98c0032e2351c0014b781ae5c81a276054500026f6094d60050000f1a627b016059229d448e3dd219d2482a4eaeaeeaaabaaa8a0006c0241c92947e4ee2c1108a0392261a38903198c00349204daa82b6920981d80d68a07fa980f0000f1a613b02a0241c89906e0bc020040068a12381561e2cc0482e64c0a12093c8be1f6250902780289fa6b6ac0da6108d62e1fee3821b0e2ddc58cd904244b900c2de048a1a1d63000c038018262a087800a2e55d09808e3e0f4a080b076035a3823ea603ca280e696040d6005140009bf81c0000f0b81760d69f0ba27b27402c08a116a68342f90800e82d0a907380c6890d8a0eae080edbe1072ec1234f1fb55c5824402c90c8ea3f3ab5790190d42ec3c59c1315043c0000700345caba1301042ccbf1f07a83c4a51f16a280011ac00a924098002841ad3db16,
0x8b361c0140380101200a09800a2e00c000002ae84c01800a2e00c5410f00000209800011c7c0200042600c0071f00800087800003c7c0200000e0045183c00450801800012009991420060038f8044904ec0194501d1280313d008000a10033411180200027a010953470460f001000894018a275301ed0c0bb4503e0f00100061c01433b4302e0f00100088c0111075301e0f00100027600c0306d0941ac1dc8a0dd21c55174018e080e96f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW_sound F_4 c_K_4 11 c_P_4 (by decide +kernel)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_4 (List.range 16) (by decide) unsat_4

theorem eq_2_3_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨3, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_2_3_1 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_1_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨1, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_1_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨1, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨3, by omega⟩
    ⟨(fun k : Fin 4 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [eq_2_3_0]; intro t ht; have := lower_3 t ht; omega)
    (by rw [eq_2_3_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_1_1_1]; exact lower_2)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 6 => (11 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (11 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [eq_0_1_1]; exact lower_1)

end PEqualNP.Outside.V_meta_101813__k9.Helpers

theorem PEqualNP.Outside.V_meta_101813__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346698105328679094003384155373568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346698105328679094003384155373568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101813__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_101813__k9.Helpers.lower_0⟩
