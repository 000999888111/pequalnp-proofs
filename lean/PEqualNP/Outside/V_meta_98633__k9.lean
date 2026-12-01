import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98633__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282366918753367841727714637601832960 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446722774698336256 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4288724992 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4293705920 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (65160 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [12, 14]⟩], 15⟩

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
0x100000000000000000000000000000000059a00000000000000000000000000001c000b300000000000165aca000000698000000000000000000000000424050002c90000016421158e8400010600000000000000000000000000001680058c0000000058a0000000000083c0700020a000002c40000000000006283906800000000002c300000000046000b0800000000000000000000001a00000000000000000b04000000000a96020c00000000000000000000000c068c00000416000000004140000008057eaf8002bd000000000005780003fa0941000000000576ae95cab80000004f0d2000688d09a033e00000000000000000000000000000056e000000000000000000040e1f8000d1000000cf0000000010300056c000000000000010286c56aad159904564674002b100000000000000001580000beabd0200029eab956aac000538141031a02745690219e0003599c2020000019b29a0000007d0003380000055600101800138000000000006680000000017800199000000002aa0000004d800404000002a9550a9c000cd54c0000000000000100800298000002003fe7f8fe9fc000a94002a4546a8950800000000000000000000000000000000000000000fd87c0007e8a59f90000015000000000000000000660001970007e000000000000000003ee000661f6196a7d4f29d000a70a509a000000000002920000014828e00000100536a687fa99000000fa80000000000000000328cb00053065400000328a5c0000052c0000000052a000000005280000000000000000000000a4d49291520000000000000000000000000000000000000c980000000000000000000fa0fe0007cc000fd0000000000009ca3d4728d0000f0f928c000001459f100000000000158000000005143240000000000144946000001441f03de00000145324a1ca2000286508c8a860006400018f0660007e000000000000000000000000000000000000000000000000000000000000000000000000001428003dc0b00001b000000f680000000000000508000130000000000000031c000a081d31a060001ec0007ac00000000500000c8000000000000000000013f0767a8182833d2000000000004f80018c03e0000698b000000000000000000ca820ba00000000000000000005020880003a000000000000000000018a0f60004c8000007a0000000000014001e1f60913f800000000000000006243d0000b879c000003cc0000000031061d3f0393ca000000003c80000027d04e6183527c30a610c19820004f40013c0009ed3d2794f0000000000000000000000000000000000000000000009dc000003c6000f10c70009d82d898000000000001f4000c0800000000000001f23186285a3c2310000000009d40013b0000013a0000007809d1390d200000273000600000971560bcefa723bc000000001f00000004d154000000000005fd389dd1ee0007b000000000ee1380003d400000000001380f44de000000961860000026e26e5f800000152000000000004d8ed8000000004a8000005f4000a81e64d4790f10004d00026d2669b1358000000000000000000000000000000000004d4000be0000005ec4a0c20009a4000004d0001338004cc994ed0790004c80000000099000000262764001d81824c09797a0005e4000c00d04b8bc00000098d310f02ee98400000000000539d717e1e0002601260e0000000000000017617c1642c0000000012f9d617a978000002ea000eaa5d2e80000017314c970ea12d000000961d3256000000000000000000000000000000000000951d200096c000000000012d1294b21dc00000000000940003a29612ba56000740779270ec000000ee0ae000001cf24c7385e0000003b52a80000095129867176001290000980000000039a2941b800398494760ba3961040b82008a0541080801e01802809,
0x1000000e49720000000000000000000000000000000000000000000000000000000000000000000000000024b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000698d2c0000000000000000000000000000000000000000000000000000000e434a000000000000000000000000000000000692d20000000000000000024800000000000000000000000000000000000000000000000000000003ace3a4a2e27184900000048ce2a492e04887500068e2e4908e938870c0000049091d2316f0000012296e122d19a2a4400000000000000000000000acd11a1b42682d019f80048600000000000000000000000000033e67acf00033b6740019c80000000000000000000001c2148ce19ba4266c28c7412023e479209c1380900b6a3f66a8f99a1bf00000000000000000df23d37a8f11d875120198329bc3765b0dd11d372000000000000008e1b84745ad1c9b71ce23c4711b6665a99902b66201cdb0000961d08d05566046401b2f65ccb400000658cad9532900000194013004010000544700300080b00000073327000c9800000000000000000000000000064a000000000000019200000000000000000c8c000000000000032200000000000000c8400000000000003200000000000063ec7800000000c758e00000000000000636000000000000018d0000000018cb1800000000000000c5c00000000c598a8000000018a237626c4988b101ca000000000000000004411a00000000000000000000000000000000000000000000c3c0030e0000011b0000000000d01600000000000000000000e404a2880000046a000000000240280000000000186a3423000000000170000001171181000000006c0000016900000000010022001860000006d51983f0000000030b0000018516809400000000368000001b31c610c000000006c800000464458170000000008a80000059cb3073000000000e20000008a08b1c200000000142c240008a1c00000000011200000000610c1d830df000000000000000000000000000000000000c140000000000000231000000898006080003903e000000001b1000000000002242dd818002ca000b20000c80d40000000000181111602000000002c600000071110588001b010e000000de0002d800029064c00000000002d42487000000000230000000430dd1b80017f800000000000db2c26bc001605fcbf4000001b42d0378005f8bed7d0000002cc8810f0006b97c800000000af90e2bc0011780010abe00015d0000017b884046000000002b820c8680000000000000000000000000000017b000000000000000000000015b000000ad0000000005015945c000002f5000000000000008b57a0004580017980035a18c000000000011590c000000000001b2001790d82b0bc4002f0084bbd772ed00055c000b221600115000000bb0310b1000bac00229000000ab0822aaba800000450000002e9358ba0000005ce5500015344e1b86ba265cc00112800000b94d5a240000000010a00000000223000000002e40da88800000000000001aa5c60000000013e00058000000000000000000000000000000000000000000000000000000000044200110000000001710d65c20000000000000000000000000d49a834e87d700002a42bc00000000000d32df43c0000021d5bc0010e0535ba00000000102b710d8000006956d83d5b4000000000000002921a5b20016c2d7000000848ae432000002d6000000001082a2000002d55a8b4c000004301210bad2000b450b000000000308005a00010aa140003556785100084cd20000a0b386a0000000008384f000000238002a00000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009452824f49c0000000000000000000000000000000000000000000000000000000000000000000000000049a72926000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x109e834db20b1cd04c922130160038f21061c42d220080062bc0484f86074a098eb00e0280289ea68a3d0980b001c798732c2127480400315e02427c3025504c5c8070140144f53451e84c05800e3cc39961073a001c8592b2127488392a8622bc0100800a8799693b6463e24cb0691e58c360050d620c8691b8f6418049d0a547ccbb0142ea871c598d986284b99fe2e27f4b79fc70a4f65e8352f27053c9a14ee6813a99f4e667ace9fb72a63e668e470c4fa5f0b76fc6265b1b36f4622591146f061e580e10e23a85205500e02887800a68a3d0980b0de5a4bdabb56472bddacd75ac45d7b12766c51ddb18790bdddc31777cc68001af6efc790890600a1b4b186b1072386247b1e41bcb48006ee1c1c5175438014368b50d620e441de8f64d037969000ddc383842e67f80286d16a1ac41c884e31ec7886f2d2001bb8707085c4fe8050da2d4358839107763d8f00de5a4003770e0e10b79fc0809f4e0a7b1469fd60787230000382724e89d93c17938201c859242123ac838b982434c8691b008020049d0006419870a700e02887800a2e508001afe3c8463d97720c014359af0da2d6459389102598fa1c638b6e111d084273c8600720e2408496d216910388ea70a4f65e83570c4fa5f0b714815505943a32511069eea36a1d078c8a3ea2437969776c61591caf76b35dc3170006bc872112ee024e800721a740838902125b485a448468700400800641a8b94242007d07a9141aa4105a8500a27a9a28f65a4ed8f13862c4dd8917d620769870a72ec050bcac442602c8780000e02b8fac34f27f93b9fd4ea7f1399fb2ea3c8b99342e23c4b78f0932c16451af90457e3f1ad8f88babf2f68f420c350050dac1cbdabb0de5a4003770e0de5bdb7f70ee52ce9fb00e42c76107120424b6c1b5aa0200400320c434dbd1728201c0510f0000038f30f62e0110520c41ea440390909641c484175a00200400320c4351c90b36d45cc800701443c00000e3cc3d89804414835482148280d80400820c01c0190621a5a8858e62122368ba8500e02887800001c7987b1100882d4281f422a4907a9141aa4105a8f00084a9a28f0809f4e0a7b1469ccfda753f89dcfea793fc9fd607872300003857f2f2b10e0a7c0805e00a27b0945dc39f872309fd6017b5760003816e2e05c8ba2724e89d93c71f58672958b4355ed0956b41556d0154b3f54ecf8d734556ac43ddacdf0e460002b2394cabc39180009fd60329f0e4600017b576ca3c39180001bcb4844352610d396f34a484d18e995c2805200e1424584f80fb84b12e0ac355872955ac0552b2953abb55ecc0d5806562cc4d682ae3c00959b3235e5a7a9118362c3dd5a36146c21ddb18770c5d5ab10001e1c8c04434e60cd29213463a6570a01480384f8111426c8d4b3db8e842dd2c035e5a4d682a35601b8f002ea446153abb552b28d8b0f7568d851b0877cc69d9b14f76b3400787556b00221a530468c74cae1402900709f032284b31a967869d9d5cb5956d9049af2d26b4151ab00dc7801752230a9d5d9b161eead1b0a3610f098e3af625eed66800f0eaa5650a095e6045200e3441104f81114244cd4b3b34ece4d2b38b8e83eda2bb35e5a4d682a35601b8f002ea4461d5a36146c20d8b0f77cc69d6b11f76b340078754eaed92e285ee001e42f76498a17b800788c7591e285ee001e131c6458a17b800780c6d90e285ee001df31a6418a17b80077ac658fe285ee001ddb1863b8a17b800770c5d8de285ee001dbb166358a17b80076ac558ce285ee001d9b1462f8a17b800762c4d8b6285ee001d7b126298a17b80075ac451b6285ee001d5a3665deed6680056ac4196fbb59a000d8b0f659eed66800146c21937bb59a003142f762188987b0e59b895888061cad0910e27625c780103a46edd97be2946dd488c06e64eea98478665e28995e1b6278758ae1f6318858e62b63c003ddacd,
0x107882ca1d25077464a200701443c00000e3cc75928044226cc9f107120020040035c34bcc920c03e82cd680701443c002130160038f31d646c9593b0e008839081af09f04c5c808010418038032a242446d2b3e401c0510f0004351c90b4880038f32361c0110820b35a07d078ab41a5150594342213690908a3a85e8cacea4e1480031e424c418a31800a6840a1731d05c4e196f3849dd56a755589cd5597b576000bb1780e25d2c79a00285c42d1730b25bc6197505d2481ec8e0692201897b576001c2b8b71e5e0bb06b33e0809f9bb2866f3a9853000500a203c2784e92199e02c904bea3f2c691cfd2433f358ccf2451320f42094117f56058c54214924097530040038f005212c9d07b46694d45a40372fa0809eb4827648d2101648e67ca197b27e5ea2f99e4825291f9f828a00524812ea60098906082c12d8a0478301998b107a3c3200071e00a42593a0f68cd29a40372800f12256333c0809d85727a2f2268d689688ea80c9a9c64c00144626c55a334806e5009f14248e67c1b93e04113d7394337b548fa24602c90ccf13d1264ec609450029240923f3f0904a5000ea4c5da50372800f1225638be6781013f37650cde1450024ec6093d126003a914007917d2199e01c2851909f02b2e82e4c7034c690cb271ab0782b42b25228d843b762cf098e000356426918a400663c0286d2c01c4744821e81bcb48004ecdf83517331a0143690f0e270e3f0a80de5a4002746f41a8b898900a1b4598713852006106f2d20013937c0d45bcc40b30d8016400f30e22e0379690009e98ab7c0d45dcc382027648c9eb472868eca086527e6e8a2801ea60080071e21283d232412fa48c9d0202868e8a086427e5ac9e91c28a007a9802001c7884a4647e58c0b24754891551a4354490550a3f5400012432dad057c0390d4b442c7710924d0a5704211000008731d64a4180493e05ec789c4bf07f228d7dc2058eed8c2b2394000bb86b35627dc393d130c589bcb7085208afdba066ecd8a2b2394000bb86b35627dbf9370b6c48becb30e51f8d6db60beebd892b2394000bb86b35627dbd9063829e59ba7766c9d520a7366be1c8c0000e05e45aac3e3c20cbaa1c2e67f8b89fd2de7f13c9a14ee6813a99f4e667ace9fb72a63dc598d70c4f9c293d6fc625bd1886f061c388ea99a392618a197c2de5e83596c6ce59114960385bb27c148155e42f777cc69ddb18770c5dd9b1475ec49d6b11f76b35591ca0012bcd788300a1ad7f06d2c72153848e1f0c656bb223500211c20e03e834db20b1cd09c9441c24a4280390910641ced10d4728448321301643c0037c4ff2d0d8b805012e18538f50931d869760285d50e38b31b30c509733fc5c4fe96f3f8e149ecbd06a5e4e0a793429dcd027533e9cccf59d3f6e54c7ccd1c8e189f4be16edf8c4cb6366de8c44b2228de0c3cb01c21c4750a40aa1bcb497b576ac8e57bb59aeb588baf624ecd8a3bb630f217bbb862eef98d3c2638ed58abb1626000d7b77e3c20c0286b5f61b581c814dd248f0b155a6c99100081070ac94c180cc1bcb48006ee1c1beb7f708e38bbf1e42042441a9100a34d8b13761c29e4115f8f420c350050da2d644096638852921f1a2e5050701f41a2380380a42602e098eb8404990588d0de5a4003770e0dfdc2177e3c84084808106a44028d362c4dd870a790457e3d0830d4014368b59102598e214a487c68b94141c07d06a2e416468049da8401d6098b900e0290980b0de5a4003770e0de5bdb7f708e28bbf1e42041ced29000a34d8917d61c29e3f1ad8f420c350050da2d6440966388529228ba2e6400380a0de5a4003770e0dedc2177e3d04a1080841483517008006b68029a400001a10808a4ac710a0050d68b8369638fa76a470f8622851911a88280da138760de5a4000706f2e28bb9070127680fa0f36e8351ca0b2d484c05800e3c84086a394708380f809,
0x102e43c004c602b30804b0e4f6c700671f00c278071aa0882846f9a7306694c11a33026a4c51af0aa2941abc2638ef98d0a36106c587bab46cac8e57bb59aee18b8003592f65794103e844a120f282834c85161a682cb500401000c2700701484c05800e3cc3d9180882434c0fa11284834c920f1fb45869d2e43f4a8d300401000c2720b2350ace8c270ed04c5c80701484c05800e3cc3d91b2701041d1707520c5b610880000280d5b1d0125b4101410ca4fcdd145002003a91422744f120a1e0405043213f2d651400800ea45089d13c47e84c0b24547890cde2414768fd1d249024003a92462866f00390b4ae41d2ac2243749cfc10d4b24252c2113e709d6fd2b43c43c00213017c7c7280734e0018fb2200a7ccfc20b51800109210a4e7e04a16e3e31f486b87058de43fdc322d6d4898a001c27d0b9af0aa2950a1ab4265cc262ab58521c245bf41aaa504db73445c45447f21e1b002aa7592ac565ab2394eed8c3ad62228d847bb59a1bcb48000d41c1bd35ab96c558fb82412110d682b34a7b0d39eb3467a8d498a98c05661009978040d8b0f784c71df31a770c5c0035a3546b84fa170886bc419a930869cb79a524268c749ad2452b8501b161eead1b000550a99582aa3542950a20a624799571c49644505200e13e84c5088b96808e5f02fb6e688b88a88fe43c3600575ec4851b08776c60379695647280006a0e0de98ab1f2e46ad098c29022ccb71f16fa0a5c382cb720b6e183f0d8015591ca762c4dddb180de5a40006a0e05c18f97297f2d44fa1316a5e0cf87116c5dc9bc8e068e1006dc001ee2809dc6022e380ddca032ac8e53c2638ef98d3b862e000d589f6fe1ac9b8c391c590b72120d8014389e22ee61cb89894f6ad13cab24eaac6c9a1371404ee301171c06ee501970e0b2e183f6fa0a6dc82d96808c4f00e14a2866118c14222e5f02f0de5a5591ca776c6051b0877cc69d8b13784c700031f6466ad8ab7a704d6c351e20285bd391793c45cd3a975241228b14934605ed5d80071ee19ada782e05d8389e20285e4f11771f05d4621713c05cc7449346123c5b0704245bcc42772069ccce38a02771808b8e0377280cb8705970c1f89e01c29450cc231828445cbe05e5ed5dab2394eed8c0a3610ef98d3c26380018fb23356de9be3826b61aac9a133e25cc2617115121c2447f21e1b00286f2d20018fb866f4e083516e0e08488d90c00e0250990706d0542810f0000038f00521442108b103f607d07a8e41aa340021242082a939f82368400f90c00e83c5590b24a834a29090cc0250990706c82cb552121107456d1d42f06423c150a043c002130160038f318646c418a0053e4050bb9392ea1a2458870d8014bc8b52f6aec37969000e198f86a2e05c8b70703e26f4a102007ab8ca08a527e96c9e9d32764b2231a928a007a9802e3e4640024706ed0cf70443527a0d39e734a794d69863560e0d19e397e22e5b8e29665965888a140038d7855362c3dddb18766c51d7b1275ac4451b08f76b35591ca000c45a289e148768020372a80f52345014c0001d555484d301c13f382050ba93a2e63d8b88952ee4d4b789491a442428dc9022ce3e90d2f6aec003116f0df1c03882f01b4db87620c01e131a621a5a8858e6212236959f221e0000071e00ac8d0596a5c40208d430254cb0e810600ec3d4290d2d442c7310911a828a190f001c7c03000356c44021432da41c4800801000d0951936c01c05213017c7c030a11152c01c20f286eb588800356c440220a28607d0894441aa180021241c82a8c9b627cc9012b1c019310124bc020278070a549243c0071f00cf018dbb862e28d84000356280830092da2018e00c8403ba5e01021401c4f00e2125b48389014a9240400841a7b801a1241650c869b7a367be8c99100e02887800e3e0185088a9600e1dc317146c21d6b110006ad8880441e50c9f10712002004003,
0x122b23c62871170294509764872d00ecc2280abd211ac0886acb780935109c3b42424f0501b10600e43c0010d69442da4909247c7c72a4732e9ed5980734e1bcb4ab2394ec589bbe63428d847bb59a0009d942b26d5da4b45abf61591181088694f61a33d53180acc2012278070a130669cc11a93026bc2a8a51066c587bc2638ef98d0a3611eed66ab2394000d51ac088110d29e534678e59965962228d7855352604d398214a20cd8b0f75ec49d6b1156472bddacd0006a8d60a13060384f80914238a619eb96c79c51b0877cc69d9b14000290d398201c2844589f0212f8f44bd31428d843bb630ee18b8001486a4c08fca5287508121004021908c76320e58a82361e1a4028509828ce5c96796a456578df6227685000e14a20cd694013e0266181700e69ddeb1976ac55d8b137568d851b0877cc680035768ac8a0ac250106acb780406e1881c9ab8b61e2270370000e81e34a6ae4fca18142ea0b8bb8c59100c6470342f6aec00385644e2cbc1722e05b83592903e83c55a0d28b4850c51d42c82c8d41c1770605d10600e4248a10b48884c0590d23602427c1317243c0071f00c000521ab61cc518c003420484f820e03f48cc7a0d11c82c46a13017c7c030001486ac040034204248a0072124a4839d10004388610a8563a80a17714e5d4791732685c47896f1e05ed5d80061c5e23d8e13e6010a1b23318c79413103c86a8221af1066a4c21a7306694c11a330330c50cbe16f2c070cae1406c587bbe634eed8c3ad622ead1b00035829441a0a624799571c4354110d69dd35e3a8d4a4834e5bcd29213463a65911414803850889556ae553ab7b72afedb9a2b641f9beafd6f6be9bb0849002563f0a88f63c4b801413e04556ac7552b18b78c3b8e04e4730271672ddf31a2f6aed591ca7568d851b0875ec48d8b0f0001c4bb1782e45d074a0b560489a40fa9686c5d8b130016e0529ad3baaf5a227d560850d604435672cd78ea352920d396f34a484d18e99603845200e13e03c5088955aae954ab8b82036daabeb641f9c28866f2be1bb0849107763e0948f63c0b70142e278155a1054e83e478b6b8c844d8b0f75ac4451b08770c5dd5a36564728bdabb0005e0389762e45d1c59cb578c40f22ae3892c070bad622002da0a535672cf89710b45cc2cc92225238b25970fb64c35b5b2b4d5d1645e2f7169329420404fc9793d25c4ecbcc561b05bd39b530bd2348858f0e01b00286f2d2000a232363ec9dc5b8f70ce201e9404fa1a8381c30285d4621731d05c4e196f3845dc5c48f16c5ed5d8007169c93a2764f45e0389c24728448d800011c788691b0285d4621731d05e4b848f16c1c104b5b3c4c782952609a840d016f3105c4c497730ee0c1837d052dec2fdbf07d6e416db70e52e82e4b40472c82db1a0a2c5023b120c0010040031aa8344742b2530782b4180cd05825807015c7c035ca032c880bcc2012e2809dc6022c980d4c602a1ac1438401b70007a7319c9d480a771585ed5dab2394edd8b3b1626ebd893b862ef098e3be634000a203d280020d589f4fb6313d109340310ba1a02f25c2478b6b1c178381242e6635a90d88ae6409d96e47e3adbf833b7610a5b09862c41d888d4a3c3228c99163e86d0701fa4e7e10980b71404ee30114ee2b20a8a48469590588de3e018b89896f617edb87296416d8906082c12d3a9012de621398ce6fa0a6dc82d96808d8a04783019835828708036e000f564729d9b14770c5dd8b1375ec49df31a0005101e94035627d3ed8c21283002976420680101433ae4fc9793d25c000a214063c4ea2b9902845e1a2000359d495827c2c62d438b460009f0bc94205d2206e9740281b00297916a1ac1417b5761bcb480070b630b71722ec5c038124528918b1d4c5260038f1096208fc7580721a72c859242123ac838b900043a098b900e434e590b24842475c121a641d170092dac980d322,
0x12f6aec001430a82123d8e16ee1f987869b66226578df354110d68c40e02893d0404e64753a91e4ee47d3c8e72ec050b9a4f2de934baa502e2938bc942ea600b8f8544fa245591ca7568d8bdabbf0e4613fac000050c508e1342c7c17b19072c5411b110712fc45cb92cf2d48acb11142800709f2540100400325201c052130160244883c307d4c0171f0a8294419aa0886b4623bb630ed58abb1626eb5888a3610000a1a7d1220cdbf160b7610a411db96c2618b1508343b0bb01421401cb99802ea0b8b885a2de25c849a09206c2440dd92444acb87db2a816c68270d8015ad95a6b28b5a88410d637a2f17b8b89a22a178728119c701b64c069c60d2648095c200d638032e8043b9406663015b9038e62024b8003e5e01021e000a280128291d22a3c21a46cd50442f22d4388b64f6346ce89d6c208a32133658278020080064a40489100e02a9a28f42602c5288335a3101e183ea600b8f85420e4a9591ca766c50bdabb0de5a5e42f7784c71e031b770c5c001434fa27c950050da6dc35828712415c08456fa0a5bc87f708036e2917b7a126dc82db6a382e000fb1a09c4f00e6a21045088a98031e2a1789700e65a0239600e1902de6386918c0ad62811d8805084849e100758382ee0c0ba8280d8d50442f22d4388b64f6346ce89d6c208a32133658278020080064a40489100e02a9a28f42602c5288335a3101e183ea600b8f8540de5a5591ca77ac65dab15762c4dd6b11770c5c51b0800050d3e9072540e18817496222a24109140039a296f13e025ab2f398605e2da646462ba1387684849e0a03620c4a40489107860fa9802e3e15052883354110d68c475ac4451b0877cc68001434fa00c949292e22a4b98592de2524386f91c0d23e95d0d40143695c71404dc18306f21fdbb87e708036c506ab8c8d2df9b4b6a44ed9889b805a1a722914003a5e80c8a69884f80963a0f18dad898605e9283ba46a29918ae420912139282144aac00cc6884262497462268e0a98a354110bc8b50e22d93d9ffafc52da106c88e5c98784e8262e48780014a20cd68c407860fa9802e3e15037969564729df31a76ec59d6b117568d9dc317146c20001434fa00c831290285cc7a1710b45dc5517505c5bc4a48335d2481ec880631f4ae86a00a1b4ae38401ae380db7f066de43fb770fd700b45861377291adbb3656d489db31132f40634a44e2800731d07913d2f89f02b4941db175a931c0d21022906d2a3271aa42003c2b1d44348d8091226a82217916a1c45b27b3ff5f8a5b420d911cb930f09d04c5c90f000294419ad18960066344213124ba311347054c503c307d4c0171f0a85ed5d86f2d2ac8e53b862ef098e3b3628eb588bab46c28d840002869f4019062144a80390b256424e943115ec3c270020100144f107254cb499c65044d80194cc118278070a1188294e300701504c5c90f0014d147a130164348d8091220f0c1f53005c7c2a3c85ee28d840002866b462007216730848a421e0008691b0122441e183ea600b8f85400050c83415314020018af00a6921812a8401d40380aa68a3d0980b0122458e9788aa105a801e978041969338ca089b00329982304f00e142310529c607860fa9802e3e151e42f7146c21dc31700050cd69072542a8bb19f9100c400385716e3d8e1780d6610040053e600c273231a6c78ebb0e2e51586c4460d8d4c1d34304d2fc45caf1be01c0541317243c000091220f0c1f53005c7c2a3bb630ead1b0002866b4508c401c27c088a111371c09db20fce2c5b3761092386247b1e45d0749732685dc5c1792e028d843be634ead1b2b23940001e8a44f41c45b00e13e03c50889b82036d907e70a219bb08491077a3d934146c21dc3177568d9591ca000290389732686f1239bd001d481e1433065f8bb19f90a36c0058970ae2dc7b802f0c643598200a1b46c86b068df414b8a0276e416dc6022278070a1,
0x112c5d490499111224431732681c0b9279139630a7b8920b7148bcc018ec80d2d281f8840689091490506a38108b6f424cb8072c60a137d0536e416cb4046c502390b4a506099b790ff6d4704b00702941ab8401b70007b9408d7402190d236c3c69c1317243c0051928882cb5004252c980d4c602ac9012cc4048c70064bc020c880bcc201284c0583d044d806246412251400f53005c7c032b2394ef58cbb562aec589bad622ef98d3b862ef018dbc2638f217b80035627c0414062253c020370c40e51145b263120b993a2ded343e35a0fad5835b45198d242ea7c081604aed850dc9ec5147c26b20079a7533a9dc81a73339624c117633f65838d920c61a88497916a0ec01b8401b70007b8a02771808b8e0377280ca7f581e1c8c2b2394f098e3be634ee18b800ea427ca003c622de18ab7c632e01c42780e05c81013f14c4f42c451103134368380080dcad83b006514009430a8003a9140078d21abb5b6984e8b782027a24c9f8788bc5622d06228615000144280d5dad93a06e56c848712541ac1427b2049dc562752029cc6738401b70007ab2394ee18b80013ec75b0b116f0df1c0388b1853cdb20f3220010920aa325106a415149464db10800e83c559071774848441d15a43c002130160038f10c00a8298890a6305086a519289054e62101a2428039090cc41c5d10f0000038f32364e431870056230609993c2f070a4c88871404ee301172811ae8043564729e42f777cc680009f6c29c93a2764f41c4951b70d8014bc8b50de5a4003116f01a9c437c7001c0848fd41c07e951a641a64a13876a5c87c830078563a885a4421e0010980b4165a80071e646c9c8630e00a421080d12485c53b173301251824903616655b59540b63413b5d5ead6516b5108318134c5c4cd150bb93a0404fcea4482125dc9a96f128d146647d21b604af3790ff6d4704b0070c409513d1881b00287116c1ac6f27b1a36744e83c0089f0b1837218ac4a79ad0640e4ad83b007190489450022941acbc020e1006dc001ee30695c81c6e41665cc61ce50235d00875a0afb2c1f733046249025d4c0171f00c50c2a2b2394eb58886f2d2f217bbc463af018dbb862e000d589f010501b00c40cf1542093e040d401393b2dd630d023f1d64209503c0080dc864641225140083b0060e4add682be9240927b1a36744ea7c2c6ac4a7dd0087d4c0171f00c6b41932c1f73304613d18850c2a3c85ee000d589f010501b031025445ee210598031dc41c3640695c382ca503f2e183f4209125f02f21401d8f0e171404ee301171c06ee501921a46d878d38262e4878000d6379ca0460e22d93d8d1b3a2753e16356253ee804335a0c8528350780101b90c8c8244a280107600c1c95bad057d960fb99823124812ea60088383682a1400212964c06a630156480966202464405e610096380325e010e3e019deb19564729ddb18770c5ddf31a780c6de131c790bdc001ab13e020a0360620420950fd41c6be951514226cc0100800e029878d38262e487800001c798eb2364ac9c040042529108500742213483836a4e14a0a85021e0000071e218c388431063c01470850008021888388280d8018d5962380830078563aada07f21671c849a06f0579239fab1a09ec00ccac6529a8841688425202458a84b624a5c00e0288780064c06a6301521a46c360050d6379ca0460e22d93d8d1b3a2753e16356253ee804335a0c8528359780401e00406e4323209128a0041d80307256eb415f6583ee6608c49204ba9802e3e019d6b11564728a1854790bdddc3170de5a5e131c0006ac4f808280d809e8c40405053613f2644f53593b4d450c2a00028919048886910259c200d638032e000f9780404f00e142384380a24f41013c8e74ee47d3a91e4e6474bb0142e693cb8a4e2de934baa502f25093e8913541105288335a313a9802e3e151591ca770c5c51b08f0e4613fac0,
0x1b8c046e000fb0426ac205db141a8bc8b58262e487800e3e1cc37969564729d8b1376ec59d7b12784c71e031b77cc69dc3170005013ed5a27ad1da4b4f0e05dc4f8f80ea4189f4211000008731d64a0248307520c4fa108800104a4028f864c0699202564405d8e00c21e0038f8739780426100998809263015784c71e031b77cc69dc3170005013ed5a27b60c3817713e6ac7c2dd846b700418a63e3e0358e12f22d4001404fb5689ed830e05dc4f9ab00a3e0e3a47196428fdb1e1c28408431129ec3c6990d2360250a90909705c3031326d1fc8737b20d04c5c90f001c7c39b2202f308049430a8ef98d0002809f6ad13db065e0bb89f356014358e12624e8adc5a0c4000a23576b65001b95b0404fc7793d0b04ec2bc530c3134369430a8000a214069cd201c97d0080e4ab8372151586045517e0001d351078d48a09370e89100b1402de90c7f247192904ca13b0af554aad5144d13436b4d0f80e0025893040dcbeb8108ad2c4db490bb6f424d8735d614374b8073208edb7d052d1c4d318210c5883db905b60c87520157478644801e72d011c7e26c8fc75a0e03ec5023b120c0c446a20d11d06033416097054521081a20ec01a490244348db0f1a704c5c90f001464a220b2d401094b260353180ab2404b3101231c0192f00832202f30804a13016dfc9bb7b20cd5835d920c6e2809dc6022d683ed960e2e380ddca032d4013d8c050e1006dc001e0f41136013b6706f39408d74021c6412251400f53005c7c032b2394ed58abb1626f217bbb862ef098e3be634f018d80035627cbc1774fa02035a102100a6dc82d6f861e5a02362811e0c0662103450884da4e1498f8f84f62888691b61e34e098b921e0000212964c06a630156480966202464405e610096380325e010e3e019591ca762c4ddc31777cc69e031b784c73c39180006ac4f8702ee0203518a05970c1fb863e32f81796f1865cc2cc8e1f0c880bcc20125c42d4923c2c980d4c602aac8e53bb630f098e3be634000d589f0e05dc3531f1f001c848562163b20f8518365418d85c62e2625d83e96e10adf030b740cdc10486fc6353b96c90c130b90142ea60cb897b2de5e0360050d667c8780071404ee301171c06ee501921a46c8383682a1418894f0084a59301a98c05592025988091910179840278f8062f22d4389724f2271b00c472811ae8043708036e000f63803052835978041dbb16766c51591caf0e460bdabb0de5a5dc317790bdddf31a780c6de131c0006ac4f808281634bb1720404fc5313d0b04ec2bc51103134368380080dcbeb4b136d242eb47134d343e35004f62442d871b49f02038108adfc19a7b4036f424dbb0856146cd831652e01ccb6130df414b7b0bec608431620f6e416db70e548055d1e1912d011cb20b68380fb1408ec483021109a834474180cd05825d270a442070b1f05f2fc1fdc2058e1843a773809d4dfa7347f228342130160ec0190d236c3c69c1317243c0020b2d401094b260353180ab2404b3101231c0192f00832202f3080483d044d806246412251400f53005c7c0331129e9e44e1430a89fd602b2394ed58abb3628ec589baf624eed8c787230ef98d3b862ef018dbc2638000d589f010502c686d2ea60c0390b1da42425c1f0a305c3031b0b8c4c2dcbb07d2cc395be0616d82fb82090de8c4a7547b2185490f0004348d804252c980d4c602ac9012cc4048c880bcc2012c70064bc021c7c0306c00aedd8b3af624ac8e57872301bcb4bb862eef98d3c0636f098e00035627c041060e01a8b897b3e4c641cb150472e424cb505b6f022db8052e006e37c3109ccdf4841ebc7c0332202f3080486c00aed58abb1626ac8e57872301bcb4bbe634000d589f00ac403806a2de5e00a1754f45cd3c9714f05bd3b97b576000bc1769305d0749792785dc4b1752412644448910c5cc9a000148c75c2b956c29e0389721d25e49e177,
0x1762c4d591ca2f6aec37969770c5ddf31a784c70001ad0725d83809f2e45d05993e4e66fba982a0d8017c39180de5a4001ad0721c04f86a2805bc9f0142e2724b7a4b2f6aec007522ec5e0b91744f8504c902cb860fdc307097c0eac705e4f8931a91372800809e9762762fa298618a22049f94369e061a68216961ea5d83e9721265b842b7c0c2de045b740cdc1048700371bf18d4ee5b24304c9083d81d80307a089b00828c8244a2801ea60a8bc8b50d8015591ca776c60a185476ec59dab15766c53c39180de5a4001ad6aed441c87013e1a8b999105970c1fb860e12f81d58e0bcd48c60380080dca083d044d801935a056d580e35003c6b099cbc02130804cc602b3304606c00a1accfb8e0377280c97916ae2809dc6022e1006dc001e0ec01c6412251400f5336aac8e53bb6301bcb4bb862eef98d3c2638f217b8002ec1c04f9744fa5c8c60bf28056e2a10a000511a8b576b60dca08959022ccb80146fa0a4b7894b720b63e90d96808dbc87f62811eda8e08304ce5803862063c8691b0084a40490621e0018786964c0699202564405d8e00ce3e01a579413541125e0109840266202498c054360050d667dc701bb94064bc8b571404ee3011708036e000f2f6aed591ca762c4dd6b110de5a5dc31777cc69e131c780c6c001760e027cba1723584ccbd90706c5c00a4150a05bcbc06b33ee380ddca0325e45ab8a02771808b8401b70007804252c980d4c602a0248332404b3101210f000c880bcc2012c70064bc021c7c0317b576ee18bbbe634f018dbc2638ac8e50002ec1c04f9742e46ad8818f2f65c00a10706c5bcbc4150a0c44a78042520248310f000c980d32404ac880bb1c019c7c031aa0886b4c614118115cabcbc02130804cc40493180a86c00a1accfb8e0377280c97916ae2809dc6022e1006dc001e5ed5d86f2d2ac8e53b862eef98d3c2638f018d8002ec1c04f9744fad48b90393185f5a78186920765d83e96a0b6df030b700a5c10486f82ce430a9900254b80142de4f93999cb24811ab01c9840243599f71c06ee501971404ee3011708036e000f28a007a99b576ec59d8b13564728bdabb770c5ddf31a784c70001762f027c369744fa5c81c94035a6302b93a2df13436b4d042d240ecb90932d416dbc08b6e014b801b8df0c44841ea0f41136010519048945002d580e4c2012d6815cc602aed58abb1626ac8e53c2638ef98d00013e1a836f52072500d6a722de4f8070a122c29441dc20586b49f3862c427c9548b3be9ec51a754825e0749752405cc740703189dd5427354d630a6d8a0d56102ed82134d40ab34e0c2d2036b4635515096c522ed1302c44a178d804146412251400f5336a9e4a758f55c28d843bb630ac8e5787230000a027d072d48bb13d1d05b58e00c0105c8d504435a1e65987214259adb05f6f42c8360050d667dc701b71404dc200db94066e3011b8003e5e01013c630bc8b575ec49591ca0de5a5e131c77cc69dc317000501a917668f60ec2d8bb1a1c0c600d70a0c6e01689120ba5e80c2e80518e83c2e6130b78c22e22a29283b90e1be4086e8fe439081210d40140100800a684368b201213e098b963e0bdc18306320e5be82962a08dbd85f6220e18786942602c8780000e02a5f88bb7e6d25c967b728c65a915b6e59a5888a95e37f8f806140038d504414a20cd693e2f22d5591ca770c5cbdabb0de5a5ddb1876ec59dab15762c4dd7b1275ac45d5a36146c20003522ecd1ec1d85b161c04f18c01c284b28a516f2c83ccbf3d228d843af624eed8c0006a4d1c4f1ad27c7ed080d16224cc858ed21212e0c84783e1460b8600084a5878d321a46c0490662a3cd8d8f76264d9920f964c319910c59021ba4386f8fe43a481119240f647034638610350050da2c9be8297060c1bd85fb720b6df83eb6e1ca5a01d97406259079358111c701b718349c5013708034d58f8b94066e40e3,
0x1032dfc19dbb0852d83d34a286e0422dbd0932e010b4c103140533830616fc1f4ba030d38308380080dc3135603930804c5b0f00ec01f530a65143bc4e06e0f420c540cf1487797916a1c4cf35003d2f00827f581e1c8c06f2d2ee18bab2394edd8b3be634ed58abb3628f098e00013e4fcd6a7a2ec480310360080f4ad3560380e49f35a42e6b0221ab019308049af0aa2941acbc02116c3c45e2f40ec01f530a65143bc4e06eac8e57bb59aee18bbbe6340004f93f6384e0a183d2b4d2c3d356038d690b9ac0886acb900920d2dc2132456b6e819d94360df8b04913012087a1722405d499d8c20530804b8c1a5720719af0aa2941acbc021178bd1411240ec01f530a65143bc4e06e43c0071f0941b00286b33ee380ddca032e2809dc6022e1006dc001e1c4444982e85e451b9408d74021bb3628ac8e53c85efe1c8c06f2d2ee18bbbe634f098e7bb59af018d80013e2809f9764f6c749996d01060cd504435a4ce5f83fb840b1c30879141a0a089289c0dec6102776c61591ca00027c5013f4f61b58e97526635ead1420700101b86207a105a983a6ac071a801e978042610098a819e2d8782765ce249d427a2f2259d52822481d80347e5afa985328a1de2703777cc69dc31700027c9fa7b0dac765f1ad2660101b86207a1041c8b36ac071a801e3584ce5e0109840262a0678b61e01d803ea614ca287789c0dddf31a770c5c0009f27e5d8381722e848007dc101a2780738510c28453c8812c5d8749732685d49071f0945e451a79139630813b862eac8e50a3611e1c8c000148c753d87112c020029f3006139918d363c4e1870a791458a3d08470e0b1bb87eb8645ad988900e02a098b921e000049c5564729ddb187568d80071e0e25dc508a700e42c959093a441ce843115ec3c270020100144f10d236cb49d80938a5d8ba4991101c0ce1713905bcb897331a9f4a6a771581acc258d19e5e451a7a27d4d147c1317284c0590f001c7c72807434d40ab4540cfd4c299450eee1006dc001ee2809dc6022e380ddca032e50235d0086dfc19dbb084278070a11c4294724cc31cd80414642652d83d34a3571381bf87230ac8e53b3628f217b8a3610f098e3be634ee18b8000724fcd6b1c27c490bb8e7b1a2713c0404ea53139a024fa26d3b9992e22a6c58b4b12216c38da90e120b793e2e6644360050d6610bc8b50e2678a08926a055a2a067708036e000f6ac0726100971404ee301171c06ee50196fe0cedd842702116de849970085a60818a0299c1830b7e0f84f00e14238a5b07a6946ae2703714a3926618e6c020a32132974061a70618a43bfc39184feb0037969564729dbb16790bdc51b08766c51dab15784c71df31a770c5c0003927e6b58e27a27c5d0bc97f2ee2e24c888912219c200db8003dca046ba010d591ca790bdddc317000d444fa7a0e267892177145e1c8c00070a9eec61722dc5c03819c11c8300f90800e83c7e9070ed4a8a8c2615c82cd690b48800804211366014a13151935451334903b2d4ce31919b62442b0f1a64348db8108a024835bd092c914fb2232f2e010d605e957915b4c102c7c65c5d4cf16c3c45014d1345ea4602c9050f13e04090ccf2490240f41136010519048b5603930804b585073101224519401c0521301704c5c90f001c7c2531b20162c5a3830616fc1f4ba030d3830c522ec51400f53054ac8e53b562a50c2a3b762cf018dbbe634000d683913e1b4a055a2748f93db1d278508a110b1dac40d0c1f0a282cb52130160038f31a63cc8c86318628014a1198628656c28d9aa0549be8296903eadc82d564729d8b130006b41c89f0da9ed23c4c96a6701013f1de4f4bb1430a8000a2140275148bb17d69e061a481d9760fa5a82db7c0c2dc029704121be0b390c2a6400952e0050b793e2826493e98c28a007a982a0d80143599f71c06ee50192f22d5c5013b8c045c200db8003ddbb16,
0x13180f09b9750d0d4c2f48b10f63c3838705970c1fcbe05ec782952609a84021037214d4013a7c0809e44e58c0a01b00286b33e5e45ab8e0377280cb8a02771808b8401b7000790d23601094b260353180ab2404b3101231c0192f00803b007d4c0130f1a704c5c90f001c7c0332202f30804c5517f168ec94006cac8e53bb6309fd603be634ee18bbc0636f098e06f2d20004fa7a2ec1c0041ab4ec9c93a0423e954d7424602cd2c4d8380089143a5871b40f51237f066d1c4d5bb08560c594b6130dec2fb1620f6dc3951e1912c82da0e03ec483020d11d058259081a284c0590d2360ec01a4902482cb5004252c980d4c602ac9012cc4048c70064bc020c3c69c1317243c0032202f30804c4b4bc8fc322410ca90c47f53005c7c032b2394ecd8a3af624ef98d3b862ef018dbc26380004f86d0106aca0a7d06c84021030704122df83e90c1325d05c2e463d8d0516223520f05682a290840d14221369385263e140ba82e910374360050d667cbc8b571c06ee501971404ee3011708036e000f64c06a63015a325110596a64405e6100942602f8f806564729dbb1677cc69e131c0de5a5dc31700027d3d1760e06ac8600561c9d8a0a724e9630280cbab6bc12301606c0112287407255c1eaee6a6179a894d4f81013c94eb1e1c1c382cb860fe5f02f07600d248128aa2fe2b0c047e1912086548623fa9802e3e0193fac0564729ddb1800027d3d06d3569d8a0a724e96318f85000e4242b10b1d907c28c1b2a0c6c2e3171312ec1f4b70856f8185ba066e082437e31b2182617231e5d41710706d2206ec150a1634b931129e1b00286b33e5e45ab8e0377280cb8a02771808b8401b7000790f0004348d804252c980d4c602ac9012cc4048c880bcc2012c70064bc021c7c033b762cecd8a2b2394ee18bbbe634f018dbc26381bcb480013e5d8380083569d8a003600e4242b10b1d907c28c1b2a0c6c2e3171312ec1f4b70856f8185ba066e082437e31b218261722485bcbc1712f61b0028712541ac142771589d480a7319d634b91770ee9ec7790706d0542831129ed806210d2360109480920c43c00326034c9012b2202fc7c031aa0886b453141124c709c44e06f30804cc40493180ab8401b70007bb762cecd8a2b23941bcb4bb862ef098e3c0636ef98d00013e4fc1b81648e32d228caab635da985eb1e586451390700118f05206e18a9304d6ac1ad0810870e4f6c90632f22d53e0400d4628388b84f239d3b91f4ea4793991d71404ee30118b61e01d8034920491f96b4826e80212964c06a6301564405e610094866ec1e8226c031004906648096620246384e087800e3e018a0892354110d68a68c84cba985328a1de270374f63bd3fac0f0e461e031b77cc69e131c5647280009f27e5dc3b8a22ec5c838896b1840852835978040a089289c0dc04906648096620246384e087800e3e018d504435a29bc3918780c6ddc31700027c9fa7b1de288388962ec4cd3d0a614238a5b07a69450c1e8416ac071a801e984024528359780422a0676384e01d803ea614ca287789c0dfc3918766c51dc31777cc680009f27e6b45300720e2ec858ed21215a0e8ad83e1448691b0084a40490664c319920f96443158d8f763260a4903d9204464703490e1bc350050da36ac506ab101f2c309b4f8100878004f239d3b91f4ea4793991de3e1ccbb1202f22d43899e708036e000f71404ee301171834ae40e371c06ee50196384e1bf833b7610a5b07a69450dc0845b7a1265c021698206280a67060c2df83e974061a70610700101b8626ac072610098b61e01d803ea614ca287789c0dc1e8416a007a5e0108a819e290ef0de5a53fac0f0e461591ca76ec59dc31777cc69dab15766c51e131c780c6c0009f27e6b53d0a60809e5202752989cd0127d1369dccc97424162c5a58910b61c6d1733221b00286b33ee1006dc001ee2809dc6022e380ddca,
0x198827c120a177cc68004c314a2851a3be63400050cc2b8c4cc08bbe634002e309f022025df31a0013084f809618ef58c8001437149923377ac64000a19824a88bbbd6320004fcc1b8a45c5bbbb6300025f0a516e459ddb18000286e1916116eed8c0001432fc4583f776c600009f97f70c1f835770c5c004bd14a0d4b43b862e00050dc097849007bb862e002e009f01e041dc3170012f04f810368edd8b0001436fc9023276ec58000a19764541f3b762c0004fcbbb7e0f984bb562a00050dbd22659ddab150002865c907092ed58a80013f2e6de849364ecd8a0001436ec828e2766c50000a196e388d8bb16260025a0a52048c5d8b13000286dc8ef22aec5898001432d47682d762c4c0009f96b6e41696675ec48000a1b6e3b0b2baf62400050cb31d21c9d7b1200027edbcb30e444dd6b11000286da8e6114eb5888001432c4450e075ac440009f9636d4700a07568d8004ae14a28044bab46c00050db311237dd5a36000286578df08cac8e50007297442301b5647280038eb9606c692b2394001c65c91a4845591ca001719c58d4026ac8e500071571c09905564728005c4712320162b2394002e1387058839591ca001701c28c401aac8e500070970406830564728005be7060c022ab2394002de38108a0cd591ca0016e9bf833052ac8e5000b70df41485f564728005b66f617c3fab2394002da3790fe1f9591ca0016c9bb87e410ac8e50006ed6cc558404feb00002784e49d13b27a4f81000a17b576000b71782ec5d0b8172028080a1854000510a013e2744f01000e146c200009e148280070050de5a4000700d41b00287584220083007010020858e60062990509000a2b4869ce2127360e0ab00e02887800001c7993b18634c744805183c1580200821001c018a621a46c04ad6216494838bb00e02887800001c7993b18634c760e0ab00e42c771071210844000801000c5300515a434e710939a01c0510f0000038f327630c750541d1209110883b2143aa9203c8543558784e8262e487800001c7993b1d21800c531fe70a839bb208b82412d92076a262da118556048a5e83595c281591ca770c5dd5a360001c0b99ad14a2610634e5036fd06ab02446b041cba616e0d7f8a4269218261721d2edd8b2b2394000bb1780e25d03c155aa83f9a682148405a5c84948e1eede045ac4565c00854826e62f893b103349e0206308611f9f62764c1228caa402aeaea2a8b242ca0937ab635d0701f6aa4fda983a4220ee6091797e0fe9203cb88416e102c63833dc411070c21ec619c9184ea450682e2168b78972e82ce491122e6644360050e22224c17442602d248122f228ecb8d027e0ddc200db8003dc701bb94065ca046ba010c1c00407a089b00329982323209107600c1b9416ac0726100928a007a98026a007a5e01076ac55591ca286151deb19776c6037969770c5ddf31a790bdde131cf0e4600071e4f600d9341d4148304f9ad6b61a8bb05000e41c5d10b1da4242b41908f07c2880021c4318d31400a1083c1402e45d4e01732d96305627606dd4c0171f00de1c8c00013e5d8380083560d8282740845001b2730efd4c0127b130c3c69c1317243c00004252c980d4c602ac9012cc4048c880bcc2012c70064bc0204348df1f00c1b00286b33e5e45ab8e0377280cb8a02771808b8401b7000786f2d2ac8e53b862eef98d3c2638f018d80013e5d8380083569d81b02c70c1c2e183fb1c80e5f02f63c14a9304d4203448484b82e18189898e3e019910179840259301a98c055591ca776c61e131c77cc680009f0da6ac8600561c9ec4c05f6f42cadb872b048065905b564729d7b1200027c369ab4f6c4c4c1924fa630bc8b500027cbb070ea4504b91740f0050baa3f2e6cd0b8b332de6f8bc8b52f6aefc39180005d8382730ee6313e1922ea6fcb9a3e2f22d7c391800027cbb070ea45053a8502c964c35c8f0b2d5d16172,
0x10d4014368941400384f85014a260bb8a22f228c001ad0709ec381722e82a01013f2e24f52514132451400800ea45e0bb1722e85bc9d27c21a3501c97d282434a2801ea600b8f84a6920765a8ed69e0625d9150009ecd68a10d65c46a00d70a0a2e0124b1a09e5e81e6a24dc1e86c4f8726238a52f228c1d803ea600b8f84a68609a578df6a60ea5f88b0009ecd68a10d65c4a090d0404fc9793d25d1586c03c1a851400b530752fc4593b188d6815cc627172c0db8f07b24c2d34304d2bc6f83b007d4c0171f0940013d9ad1421acb883828035035d920c69f0e438a0264f8105c62664f449cc3039178ac3572de0d80217914651400b4903b2d476b4d0432e48393b188d6815cc627172c0db8f07b24c2d34304d2bc6f83b007d4c0171f0940013d9ad1421acb88382800f06a00406e5601e86c8be3062392c0000e9a135b0704ec620d88ae5e41e0042740801c97d27e5c49ea4a2826481b9414fa535a801e978492e080d70a0a1ad02b6ac072c68cf98c4e26113363a242e581bb8e04d8c8cd71e0f5c5834b1236e4989791e30e420f52f228c1d80328a007a9802e3e129a481d96a3b5c0845b7a44da7818976455a983a97e22c0027b634c9cbb1ad1421acb91742de2a00a1750d05cc7a1711505bc4a48b10f20cb047f21f1f486b790ff6d47337b0bf6dc7637f0676ec82b8705970c8b0002f05d85086d1281a0ba01491621cb998d2de620b89890d80153a94c4ee669bd85fb6e3b1be829b723bdbf833b76415c382cb8645800178b149c8381761421a85d849970086de045698555c0085aa83fec40cd6302419307b48c1418d900b162d1c1830b7e0fab11599740622f89369c1849e0208a45d91f9f62764c1228caaba8aa2c90bab635ca09376aa4fda983a98245e5f83fb88322e102c710441c30879184ea4506863833cba0b3b185a4b99910700103600507a0883599f06e505b003271c06dad02b71404dab01c708035a801e27e0de6608cb9406663015b8c04661009b8003e5e0102f228c1d8038c8244a2801ea600b8f84a2ee2880027b0e06b44f85028a8302851d42c82c8d41c1770605d10600e42455a110774901e00201002510327120c6466d8910ae0422dbd0932e010b4c2ab5507f42b1d40142124202c42cb310d2ce01c0510f0009240906b33ee380ddca032e1006dc001ee2809dc60225e451a41372c54cc5851b2df414db905b2d00eb480db1302c0380080f411360065330464641220ec01837282d6815cc602a51400f53005c7c2535603930804b5003d2f0080004f65d8d689f0dac752223e27ac69230503e08380fd234328344720b11b0782b2130160038f31a01000d081091562acb98980005e03817635a2944c0142ea870b89fd2de7f1c58d470a311bb0abb8eb22e0904b6481dab9406a262da118556048a618a197a0d6570a00005e0381762e46b4528ab05c5d059c881ba0e00206c00a0f4110372821ac14360064d6815b56038e1006b5003d330464c602b30804dc001f2f00803b00719048945002003a958c0e05d8b91ad13e5a4c09430a8001915936aed25a2d8527757c2a213286150007522744f11f96869650c2a00027bc792310d2ce71ca18540004f78f246216598919430a800084f1e27691891a432861500071e55c6a8bb27a48c5942aab2395eed668001486bc2aa42f76b34002af35a46051f872300013d97914628bc39180009ec3817714439fc39180009e4bb8e723fe1c8c0004ee5dc8f91ef0e460002752ee4788ef872300013997723a903c39180001c13c9752b4703c39180009dcba95037fe1c8c0004ea5d4a796cf0e460000704ee5cca223ef0e460002752e65091ef87230000382752e24f8723c85ee002668a51c810de42f70017404f843118f217b80099827c46235784c70000a198d7289c019784c70005ca13e0640abc26380026309f02a38de031b0017204f8e3048f018d800,
0x10f2d08be3484ded48efb464da0f4b81780f05d4ee48a2c52017e47e5f31e84217714f21117cb31d32d476cb920f2ec8acbf116294504af1beddc3f5b3112dec2fdb71d8df414db91dee0422dbd226e1c165c322c01c0541317243c00249025d4c01000143c78388780404fc3393d25a4ecbbc552ac0e0020375df15c6c03b00651400800ea40f1a9b502803606c1412eb15978c4c2a40e00255132b56cfa8373dc0ec01945002003a903c6a6d25a1b1e62891c590782f25f0ba9dc8f4210bb8a79088bc380ac708036e01240d63aa5e8feb1a09da88bfab25252301648a1d01e86c6ee1fad9889702116de91388e2952481247e1912086548623fa985328a7622b0c0e3e39403a1a000284a0a7d638d08298b24f6670360052f22d4b79884e6339be829b723bcb89894ea405bd85fb6e3b0b998d4ee2b1bf833b76414000a1ea4c72c606a70a1c05600406e4281caec8aa2fc1d803ea614ca29d88ac30000141079561a88bf01b700923850512f47f58d04e0018e06b4fa285a80ea2fa0e062145002d3410cb920ed3c0c4bb22a003a934814330e639ad2803107510b2510a86ac2615c0080410d21a02427805342c980d32202ec641cb15046c4c2db11070c3c34b1f05e84c05c1317243c0071f1cb2bc6fcb11152cc74cb51db2e483cbf116000030a198731cd58d52de4ec6203d1b4d6815b56038d3c0c34304c0ec019450032bc6fcbb22a003a934814330e63940070d30d68c40886ac061ad03c0018e35097a3f86116e0292043717127c5cca15845525e45a8006f81c0359742ec9d46e8202769809e9d627e2f6292298a08a226153000510a0348698d381e8da1fc0e4be94121ed4013b490bad3c35347134d4c2f34d0f8d0ca5d8c1ba9f0204891549e4a72773329d553a734005d84a58f0e162c5a58910b61c6d5851b360c595812bd5fcae03b00651400b770fd6cc44b790ff6d47337b0bf6dc7637d0536e477b7f0676ec82b8108b6f489b830616fc9038705970c8b000ea4c7050b854f45e0368b20080f411037282d8019356038d690bccc1193080489e01c28483cb8042d307f1ab018d400f03b007190489450026bc2a8a52052d47d000ea4c70d6838280d21a334e97a4681013d3ac4fcea93b4bb1411444a4480f066945002003a931c070501a434669cd45a60fe0404fc9793d25c4ecbc8002885022b8d82d04f48e23e02c90ca3a4128d55c584522ec4ec51a472929144cd581620d80203b00651400a49024003a931c070501a434e6a2d301e0cd02c90c7f241329554aa5511ac8fcdc45017d1302ba49024003a93486980f01ba4448c4ec5197d070360a090f006299a801e9784918fa03b82036c796170a0c6450689120b8ba0142e63da428dbb103358c09007600ca2801ea60ab8f84a68609a578df68e1e6598e96920765a8ed69a0865c907702116de91369e0625d9156a60ea5f88b70e0b2e19162e2350b78979240f5930d0b2c1c4350050da2505000e13e140528982ee288bc8a30006b53d87071ec698e89802c91c7fa431fc904ca245133554aa5511ad56058a3f3700d80203d0d91405f44c0af11c9613a1b09240914121e0ec01800ea5c79a1346690d31a7352634c758cb1e6a20081c0d80d80f09bc4714a0001d3426a4d44a090f1fe9180b5553828fcb413e0404f487a4513290ca3a4128d56058d571600d80203d1b115cc84522ec0ec0194500292409000ea5c79a3348698d39a931a63ac658f3510040e09d1401b001c858ee212498838758422000400800a1088690d62a3258999348c05aa88d6a9e88d1f91c898162250bc4920480380a21e00000752e3cd19a431a63a0081ba404849109e90f42a0208dc174a20038f31221a434e7c205b243053000e3cc9d8e80314c2a1930d0636402cb206b1666d3e10d276311ad02b98c4e2e581b71e0f6498972dc0501d803ea60a9a182695e37da7818976454b88d4,
0x13580ec0194500292409000ea4d29a71400780dd2231b6ae1889c4c718972c0dcc2266e3c4c5c7026c6c8038b06962c37c8f0b3218263830616fc9034903b2d4769410a6d0c134af1be003a90a10e06b435a7b63a5cc4c13898e312e581b9844cdc7898b8e04d8d9007160d2c586f91e1664304c2e40518e0cf2ea0bac60289100c5c200db804925e8902de30a4086e2e2352c21984f42efa98026fa0a6dc8ef7060c2df9206920765a8ed28214da182695e37c350050da250bb8e72f22d438878001c78509ad4f8c544816827a4711f01648651d20946aae2c22917627628d2389048a266ac0b1638469a801e492049a38799663a41b0040725f41d80307a369a7818976455a682197241da481d96a3b4a085368609a578df0e21e0a2801ea60080071e1426b58aa7b97a24015b5b13f3189c5630f772c0db27120e3c4c3191fec6ca455538355c5813e041148bb13d0b04ec2bc4d1ac90d4bd501920d8020392fa0ec0183d1b4d3c0c4bb22ad3410cb920ed240ecb51da50429b4304d2bc6f8710f051400f530040038f0a135ac553db1d48e240202792b49d4a79740285cc2ca772072381a5920c6e2809dc626730c0e3572865c4e416f2e24f81013d0b04ec2bc4d1ad54064a462caabc8c34b0f52dc710360080e4be83b0060f46d34f0312ec8ab4d0432e483b4903a50429b4304d2bc6f945003d4c012730ee1a80286d1285dc7397916a1c43c1ab0472d476800e3c284d6a7c62a9e85d87171c06ecb87db944e1ad9ed98e2e8000a135a503a927d0d62e831b8a02764c35dc6266d5cadcc3188d68158360080e4be83b0060f46d34f0312ec8ab4d0432e483b4903b2d476945002003a90a135a5013e86b98e2e8039090cc41c5d00021c430854180cc1d88300784c2b8848ab6443158d8f791c592438480d80143586371404cbb165b8c4cd2387b4f6342c986b986312b109fb2c819ab95b98c7b5ad0bb2169110883ba480f1938a661e138a28017060c2df9208262e48780055e461a481d3581125a8ed21a46c007521421c0a031d4fbc78d503701000c240c6924448bb0bb0d80143587171c06ee5138b2e1f66382b2f22d6c599b69e0625d9154e6802c0aa568a61a5888a0002843827d35ac99ad0bb0774901e2102420080400534202427b19072c5411b11070c3c34b1f05f2bc6fcb11152d476cb920f2fc4580701484c05c1317243c000001482858ef1e3563001dd2407884090802010014d080909ec7029b19072c5411b11070c3c34b1f05e9f0b19aa088ac5629ad07504c5cb5218084c0590f00001c0571f2329180b2450e80f43624311e90432a3f0c911c528a51409240975346e0ed10caf1bf2c4454b51db2e483cbf11770c8b000684284381410a606dc7912b944e2cb87d98e0adad89f92631ab187b64e2418d8f76325fa4384890a370bb0bb0d8014358284e63398e053b1666ec68274f8405c200db804925e81e358395c1830702116df920b7a44c500a714a281a7aea6866a41b00407255da893707600cbc8b588e29629a618ac3012301648a1d11f8644821952188f49204ba9802001c783803c282d48600319120b8350052e8050368942ee39cb9a4c2de92cb89c92f22d4007520e050450b854f84042027b1449e473a7723e9d48f27323a0003827c2ee39c825c0248ac0b1cbd1fc9f429b1d0794941da10242008040050844348680909ec6c2e319072c5411b130b6c3c349aa08801c0575300504c5c90f000294504af1bf2cc74cb51db2e483cbb22a0038f1416a0d08509ac1ca0a03518a2ec0dac68270125b53e163354111589047080358e0fe35a07ae000f9780404f00e001d48383501482805398535820e570a0000d08528a002c9143a24311e90432a3f0c85006c247164d44bfc8910ce1006dc02492f40631d0794941da10242008040050844348680909ec6c2e319072c5411b130b6c3c34b1f05e6a8221ad,
0x10240e00203d04519048b600653304603b0060dca0b5603930804945003d4c1535a42ed400f1ac0892f00817916a000d709f3541c0bb81a0bede8875b70e56084d4b20f2d197254e3271f89b3120c1058259081a284426d270a4c3c6990d2360109480920cc98633241f2c886249207b2408886a00a1b43838705970c1fb1f196c70a4d8e0bd2f81d24602d5605fb5226e90c47a410ca8fc321400344ec12245194e30695c81c6e380ddca032924090380080f411464122d80194cc1180ec01837282d580e4c201251400f53054d690bb5003c6b0224bc0205e45aa7c1cf04c5c90f001c7c3980035c27cd50702ef5680d0156380325e01013c038000a01486ac0a9a10084a40490662a3cd889356483e58c9829021ba3e95d638612481110d40159307b63e32c3695e48c059c08456fa0a5bc87f6441512199648252ade849b720b6da8e0abc8aec9204ac45665c021968076581866ac071ad21735811261009708036e000f71404ee301171834ae40e371c06ee50192f22d48780042602d2481248a32a2d9318be3051f9b807a089b00828c8244a2801ea600b8f873b00331a22228905cec205d6901b626057b101f1a60818a02f93e0e70006b84f8702ee0e6ad13b3540907c3480dad18d544c0b11285e34e0c24f0104522ec4fc1ba7c1ce0004f9440721c0bb940ab44e80d09a68c6aac18e18942f09e0202764c22c90b6aaac2c8b00ab635ca0937712321a985eb8a45ec79619189d2600c79144e41c0046406958f05207a0881b941a503f29304d6c0275ad07d6ac1ad08108b3837acb071b2418dc393d0d46293e0e72ec0d9a80a72f22d438862ad057e32091492048a280107600c02129ea60080496d6583ed9202564405d9301ae3e01a61009988092630159982309f83771404ee301171c06ee501972811ae804313c038000a0148c74d58150080dc86039104d849e1782e85dc5c03d16d2644427b12c0005239563a0ea32d690e21888a1aa088294419ad0f49054ad5132b53d4b3232a2c5568b1359f4ac7ed1d51146cf78a10c5558a420e03ec6855a3f1d68441dd630f6c44d1d24078c9c53213017d4c012451335614dc1514882c46a0d11c0038f24763a0208480303e6793d8960e0315c48c8b8a45dc382c9804fee183f6a842da72eb97c0e81c0046a44dc1b89f6a0079ad2179780404f00e356450d785514a40a5a8fa6922ec1ea478b098e269752801e81d8034220ee9203c001d498ea4401042401d6247d55c50314645541201ad0f410139aaf4f25393e86a4ee6693a94cb22c06c7870b162d0360050d63113d8502f22d5c1830b7e0fa5d018000c88d689f69ee19c407018a314bb19f91c0d1c200db8003dc5013b8c045c701bb940640032213e5e0358c40080e4a903744a0001d5508980f1a48bb0404f52293f48c4ecb703c0080e45d9ab4fc0dd12cb403ad203d03b00651400a433f2003a90080075890810947cc52a82401406b4a007a0404f44993b183178acb5a42e278071af0aa2947213f17b330c744c2a4d8041464122000a2562aa0280d69406926a81c8bb0404f42c13b0af134368380080f41103713ed801935a42e4fc1bccc118278071ab2286bc2a8a52052d47d03b00719048945002003a9008007589081091406b4a03480f4568ba0144f0100b98594ee40cb885a2de25d3d8d04ea67647034b2418e4903db2c1c5c501371c06c35005b8c4cee51380da251398779860726382b2ee39dab8626b627d3e84806c0101e8da0725f4a085369e061a68216961e9a481d686098d60442f22d4d585c0e21e25d91597241e5b8e296a3b6578df07600ca2801ea6009938a6001c798ea4401000eb131b142188b413d2388f80b24328e904a3557161148bb13b146924090360080e4be83b0060f46d145002003a9348698d38a024448c28c0b247290904dcd571604f0104522ec4ec98a4332c8fcfbc5a0c44fca1d5e,
0x14f807ac6028708036e012497a0318e8c0e3e018d504435a070350050da2503883f2f210c5000914a038001762800e1a73486980906683d1b40e4beb50208d3560b4f418d2505941202ac0b1945003d4c0138401b700924bd018c746071f00c6a8225bd0656fc1b5b90482800487107e294070003589f00f0142e22a4b78f590e1be428db2e6512c519ab10aa93b0404f60793a8dd4f2270ba82eb180a244031708036e012497a0713e8ba28214da1826ea60a9398770d4014368942f210dc18307020cc3883f6fa0a45000995e03c0017635a0704c172150c70678392fad3c0c1410a6d0c1334903a51400f530541c41f8a00132d4114af01f2ec1a8000d66b6c69744f60789c4c705772c0db5b13ee3c38d630f765c6832714c0080427a0380141d90d2360240fb1512043c00007015c7c8ca461469144cd58162c708d35003cd1c3ca7d1741a80286d1280d8020392fa0ec0183d1b4d3c0c34d042d240e9410a6d0c13145003d4c150a00121c41fcaf01f2d4114b905b2ec1a9790872cc0c8002ec6b65e81c2a91405f5541fe4e8bb31815b14c5841c24b558a410a0ccc682141908e0d8020392fa0ec0183d1b4d3c0c34d042d240e9410a6d0c13145003d4c1510f001c7c8c87107e28004caf01f2d4114b905b2ec1a80035a91d8a10c00a0ec0390d4a642c7710924c41c3ac185a50844000063a4398a00903e568ba0144f0100b98594ee40e47034b2418dc5013b8c4ce6181c6ae6b0b885a2de25d3a99dabe65e4903db2c1c5918ae71c06e13876b944e08300798e0ac85a446b627d0883bac61ec8481fa480f1938a661e1380100821a46d398774fa2e8350050da2518e11a68e1e40380a8262e487800e3e465230a348a266ac0b16a00781b0040725f41d80307a368a280128214da182669e061a6821692077a982a0e20fcbc8431400265a8229720b65d83595e03e598190005d8d6cbd4f40100401c16a1c41f8002f210cbe34304c5e00a1ac0885d4791711e25bc781ab00c5dc39c7a109c783c1732692bc07b77020280048a501c0003883f1917141f8007120e8165c3074001c382c0616fc1b0007060c022dbd064001c08330676ec128006fe09414db9048001be8290bf6dc0d0006f60683fdb502a001bc8150fd6cc080006ee040990a0012002e283f254280048009820f88b0a0012002e183a1162800480097e0dc900a0012002df83622a280048009760d4898a0012002de83220e280048009720b4828a0012002dd8251de28004800b72090768a00120025a8221d828004800b6e068748a0012002598191cc28004800b6a054450a00120025881111228004800b660406f8a00120025780f01229407000140024020395e40dcd4c5a3b311c529401b00ed76f53054d5ca03523d2d44c5b421400f4e31ac10730c50cbe16f2f41a80014a0380390b25641ce81093a50c457b0f09c0080400513d4d147c131724348da1301643c00007014cb49d80938bc7c251762e85e4bfa7a33d2644448910c1c004b5003c6b0221ab02ae502338401b74021dc001f2f00809e01c6bc2a800140290048202764c09e8e88b242ca09376aa4fda983a98245e5f83fb88322e102c4f8101c411070c21d3b9504ea53e4613a9141a13c89c2e82cec61692e6644360050d667d398772ee0693d8502f22d49f837708036e000f71404ee301171c06ee50190700101e8228c8245b00329982301d80306e505ab01c984024a2801ea60a9ad2176a0078d6044978040001ae13e6a838009060e0837dbf07d628354ba030d3830c861ef148bb31a0a24ec91c1e0ac420689410e884426a4402d49c2930f1a64348da473ea0109480920cc7c9cb2618cc907cc8b2c2c70c23221892481ec902221a80286d0e0e1c165c307f6382f4be074d486ba4353c9054ea3f5395680d41317243c0027c1cfc7c39b8401b70007b8a02771808b8c1a572071b8e0377280ca49,
0x10000809e9d32764b09f8bd88c1b22615368603ca28012820400034807a0040134d0080e4beb4f006c7400145002504080006900f0000086a2337a9802282040003480780e1a731c69800806b851597009258d04e1ac754bd1fc9f0098a0013d4c0107107e0018e350010035c2831b804903500597a03036885354112c407c35a086448aa1400243883f7020cd3e0139720b4bb006000c71a680401ae1418dc02481a802cbd0181b45a1aa089628351ad031224550a00121c41fb830609f009cbb06a5d803000638d3c0180800a684018486325f80481f90a3701b0046224258fa1262a61cb79880d80141c97d0d62e9a7818358110d58c000e0290980be3e01d3e0132820403883f140027a98022ec018878007020cc1d8037120e9bc8156fa0a5c382c6f6069c18304f60493981128a0065d83514a03800348078c74000530e20fc5000968603c00141020035c2831b80492448aa97a0303500563a3003695c354112bf14b35a098500092ec0183883fe3e01c5280e6ee0413e01395e03c0034301e007a980200051400803ea60080003b00600b8f807001d4c0100be3e01c002130160038f80700043c0000ae3e01c0000701439c3883f2ec0180027c0262883883f2ec0180027b024474bb0060009cc088732ec0180071f00e02803007e3e018d504435a0700017600c52523016ab02fd2287407a54da481148623d2086547e1922697528001d24812ea6009a80274f807ac6028708036e012497a0318e8c0e3e018d504435a070350050da2503883f2f210c5000914a0380017600c01c0b2471649143a35226e0f513b4b13761cd74821e85c80a17112b204375840bac5411b1f05e0ec01a490245d417488062d4013a7c03d6301438401b700924bd018c746006a00a1b44a16f02313c4923f0c890432a4311fd4c0171f00c6a8221ad038d082994000edfc12979086df41487107e280048a501d2fc1bcb5044000bb006692044bb13b17d14c30c511020e003b4802ed3c3534d0f962c37d891b7218264841ec5c80a17102651400f530045d417488062e1006dc02492f40631d181c7c031aa0881a80286d1289f00f1ad0385bc08b83060e04199790861c41f8a0012294070002ec018a00072fa0e012145003d4c0171f00c6a8221ad038000bb140698d39a40170540e4beb4f0d4d242ed8b0df614374861532004a86a00a1b44a145003d4c0171f00c6a82227c03c6b40e383060df41487107e5e4218a0012000bb0062805c4098d598c4e261133b9606ee381371e0f5c583492625e478c30d401436894354110d681c1400243883f2f210c0017600c5bc0882027e19c9e8582765ba2a84189ab981e00406e0adad07d47e3aecb07121001dc701b2164a2e513884c2ba638d564405e61133b8e04dc583491e164b90142e2254b78c29021bac205d6220e01d80328a007a98022ea0ba440316a009d3e01eb180a1c200db804925e80c63a300350050da2508392784a876940fc4204858c8390040200484f8262e58786900a1098d85c62a08c8690d62616c87800e3e019908c7354110d681c140024bc8436fa0a66083e9660665a8229760d65780f14a03a5c82d0e20fe588110005d803140070d240382027a24c9d8c127e2f62f158898b9400144280d25ad8370560592199647e7dd23a9a48aa6520a98abc6b2aa2e906c0101e82a6ac1aec906371404ee313398635663138b9606dc783d926168b80142e63d8b78f590a36ec407c6980918c83907600d24812ea6008ba82e9100c5c200db804925e80c63a3038f806354110350050da2513e01e35a070500092f210dc08330e20fc5280e9720b40017600c5001c34e6900a81013d25a4ecbb93f17b15420c4c2a651400f53004d4013a7c03d6301438401b700924bd018c746071f00c6a8221ad0381a80286d1281c41f979086280048a501c000bb1406900f4150da078334a2801ea6009a8027,
0x406b85001700008000000c6448020d4000003850004905000997a004005c00022a8bb00663a008004890040143883f0da0000006a0000318e802354004004bd0023005280ee3e01c500093540040031d004365be829b080000006d000110d68010006a80085d4f804da40000016100001d96a089a40000006b40080107800000348]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

def F_5 : List (List Nat) := enc2 4 4 (rowFun 4 f_5) (List.range 16)

def c_Kw_5 : List Nat := [
0x10000000000000000000000000000000000000000000000000000000000001270170005d8002f95f0bdc8190200000000000000000000000000000000049a054001ca000000ba8005ecbd4002f4042000e4800000bcc002f25e2000099742020000000039000000000000bc0480005de000000000000000000019e5cce3800000000002ee5da0000008f2e471800000000001760005d60003924c5d40000000000092c000000007140b000200000002e95d09297380006c710b88005cc000000005ca0000003149292000000000b9123ae348c000100ce1fe9147f13611c2344608b0009100000000070ce11c138000000000000000000000000000000000000000000000000000000001fc000fd37e6f8b80000000000000000000000000000000000355c490c0016f5c2908002e00ae000b70002da5b0000000940009a80026800000000000000b5800482b7c000000000007e0002d4b78000fb266b74001bd000000000004800000000047e000002dc000000000000008f838adb2d26f16d2d95b00005d0002d0000000005aeb58001670006ed6a800000b50dd0000808f4000a30ac1542a066000b4c002d25a2b4167800000000000000000000000000000000000000000000b92ccb38b2a3c000000000000000000000059a228dc9b85986dc0023b112b2c669644740003f1320ca00000000000000db239000000000002628e000237000000002360000011a800000001650005926d4000000000005c0b71f400000000368b20002c73660000023458c8cd628001f2001191b22608c5181b1000b1161ac2582000000000000000000000000000000000b0097a2f00000000000000000002bf0000000022e16c2880000014200000000000280002be0000000022d57a00000000458000000005788ac000000002d4b1abb0000015d000360000002b9000000d780035c6b4d622a0006ac001aa452ae15b8000000000000000000000000000000000000000000000000000000000000000000000000015b0002c40900001f0000000000000000000000000000000000000000000056a000d48280002d0000000004b8001610003301389f07e0000012d0000000022806089c1480044c000000000005800012c2564a8598000000000000000000029a2544800000000000000000000004a5118f80000000000056800000222566ac81f000000884000000004a0002200340001e8f71ec0000000000087c291a805e0000000034e0000000043c0d10e82e00000000000438000001a607249c7a9a524c3d0928f3000ac55807055e6910da1a432000000000000000000000000000000000000000000000000000043000000064000ab83786300000000000000000000000000010b80055a2790b0cb00012400215000850591a31101200000055800026a1308eaac002aa0008480000034457caf000000001088003420015489d248aa000210000680000002ba0010780054e0007920e54c83552aa4000570001231623c4ad9222b40000000010e67c000000fa000002a30002c0cf2a2000000780002428307786e1dc3b4650c9000a84002a0416829048000000000000000000000000000000000000000000029f33a6703e06d000000000000000000000053c0010415953a5600029c00066c640462ae0000020710c818cd19900000000205408a6c00000000001018ec138a68000000000009000023e0000029900080800000000a60000851085588f00052ea580000015e0000000052a000002010c4000001982aa550cb953000a51001ff2a40000000000000000000000000000003fc544638eb00000000000000000000c632c0cc001fd136184fe0002a0001498ea000000ca800524000a79fb29c47400000000000748000007e800291000534a611c1d0001481f9296a3c000000000004d00051c650c991b3f008c0d81c0120340780e0140180400b,
0x10007d80000000000000000000000000000000000000000000000000000000000000000000000000039800000000000000000000000036a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f500000000000000001b48006d00000000000000000000000000000003244680000000000000000000d9db30000000000000000000000000000000a50000000000000000000145b65322000003643e80014536300000000099512a20c806050e000000ae15a2604186c0d6001b11491ca39071919000001431f331e5200000050a7c8c736108a7c400000000000000000000002fb606bed794235d6b8d6cf80006b4000000c5000d6400000000a0dac357000d59aa8006a800000000000000000000007bc710c4186308608c01c23806f8de28ed4d411ee000000003526a251800000000000000003da634c618b3141ec8c117312a04a29ec158510c40000000000000030ea013fa7e6a09f53e11630c131a798569c060f59150000008a02b3d4d35a6143006d2da5349000001a434768cd1400000688064028070000008981200805000000002d0c0034200000000000000000000000000000000000000000000682000000000000000000000000000000000d00000000000000000067e000000000000019f0000000000000067a00000000000cf0000000000000033b00000000000000ce8000000000019cb380000000033766ccd400000000cd1998000000019927b662cc197b2e22400000000000000001e93d0000000000000000000000000000000000000000000000000027a000000150000000004105100000000000000000000000009e40000012e0000000007817888800000140000000001e8130003080000001d09611000000220000000dd000000001e74f00013b80000043c5f9e6000000002760000013a98317c000000003ca00000079070cb4000001560000004f0000000002d06e000a10000001741110e000000001e40000001d82521a000000000d4cb00001e0b878c000003c4000000006563713a00000000000000000000000000000000000000000000000000000001e16540004b0000000003482c000000000000000000000000078194800282001943270b610cc10000002a8001df000254272734e40000005a0841a000271280000001de000c98001dd302601928000002a45e9dc000000bf8000000009f8db0000000032400000191b221b4c84002701b29bc0010c6403600007815076c0000000035c2c9da0007658fa6e0000006b06763c0013690b020c74ec0943aec70bf0773ac000000004d8c6d35800000000000000000000000000000000000000000000000000000026a000000851d54d2000ea0760000000000000000000000000c680000012674ce900027c105340000002f18c97d4ce354408001a80018c03a2125f0bd80062e00000316000998001d162a0018a0004ca4203a80000000000000000001320bb4c600000000626000003124c40000000027a000000d3000740000920b0001888000005e883a6100000000310000980e787461e000000000225e48330e0000000007361a0000000020a0009e00000000000000000000000000000000000000000000000000000001784be9792eb0c0000009d8a7000000000000000000000000073985800614000000000000c92e309000c218380060c2984025b274c14000a54b40000030439a00000000000001818a400000069000000c08bbb0100000000000000001801395fe00000259000000002fe000000002fd1a2960002fc00095d7d8912089592a8000009512980000000129000000001288d0000000000000180089c0005f40009b9cc000940e580049e0000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146800000000000000000000036b00000000000000000000000000000000000000000000000001461f71ce00000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_5 : List Nat := unpack 11 c_Kw_5

def c_P_5 : List Nat := [
0x121a9eda7a0e03602405a0d4f882d3dc1332684c08800e3c8418710b44e0280193b01202e181fe8266480381300a4129a2c04260440071e61ccb0849fe01400c9d8090170c0a8c1323401c098052094d1602130220038f30e65841cc680d2167fc849fe20e5461893b00402802b0665a1bd90a1393236e469de0d80143587621a61a3d9360126369422d2ec030baa70712582609102e6969c295f97a43cb8a122de7c5be92796a2a8bc9ee4f27093b9c14ea701399bfb3ab05ca9aa99a445c322797c60dbf22196c791bd21e964505bc21d96078c388981481780381321e00e9a2c0426044379842f6b91591f7f76c71d6b3075ecc5d9b33776cdde432b760cc9dc336778ce0001af6efc790893600a1b4ef06b0ed230d147b1da1bcc20006ee1c1c41754e001436b250d61da4415d8f63b037984000ddc383842e69680286d1ae1ac3b4802431ec6486f308001bb8706f85c5090050da35c358769005663d8c80de610003770e0df0b79f10449f4f727b1c29fd73f87284000382724e89d93c1793dc034859932126488391a8244dc869860080280498d0064d98706d00e04c87803a2e6b4001afe3c8463d97726c01435a700da35e45a129004898fa5a62895e1114f8325308600d20e634849f1216a10388986fa49e5a8aa70c89e5f183148179059aea32ae1069afa36ae507a2aa3eaec37984776cdd591f7f76c71d83320006bc872112ee024c680d21a53c8398d2127c485a848469680400a0064da8b9ad42006d07ac341ab0905ac100a4129a2c065a1bd8f21262c8358919e6206758706d2ec030bcaf14260448780300e04f8fae84f21553b8544ea14d398652ea3b4b98ec2e2324b78c89329ce452709049be3f1d88f89b2bf17d8f41d8350050daca8bdae40de610003770e0de5bdb7f70ee52ceac101a42cfc90731a424f8c1b4b00200500326c4353fd1735801c0990f0060038f30f62e0110520c41eb0c0690929441cc6c174aa0200500326c4353f10b4f945cd580702643c01800e3cc3d89804414835612518282640400a20c0340193621a9f485a7b2126168ba2900e04c87803001c7987b1100882d6081b422b0d07ac241ab0505ac000084a9a2c00449f4f727b1c29cc32a750a69dc2a2790aa9fd73f872840003857f2f2bc4f727c0445e00627b2265dc157872849fd7397b5c80003816e2e05c8ba2724e89d93c71f5d07dd58b5f55ed7956b5d556a0d54b5c54ed6cd736056acbfddb1cf0e508002b23eed1bc39420009fd73b45f0e5080017b5c8d13c39420001bcc2008352494d388234a1acd186a95c1a4520091420704f82cb8471edcae85587dd55ae7552b9153af455e7a8d5914562d34d6817e3c00959b4e35e613a9142362cb9d5a7a146cb5ddb37760cc95ab2f001e1ca100834e3ccd286b3461aa570691480245087813e0b0d4a82b7492adcae735e610d68173564538f002ea450953af4552b90d8b2e7569e851b2d766ccdd8332f76c7000787556b9c041a524868c354ae0d22900489f0f22842e1a96ae69daadc55e36d9721af3086b40b9ab229c7801752284a9d7a1b165cead3d0a365aef19c3af663eed8e000f0eaa57206995e3c8520093440204f83b1420e8d4b5634ed50d2b53b8ebd2da24535e610d68173564538f002ea4509d5a7a146cb4d8b2e77cce5d6b30f76c700078754ebd1a0e28656001e432b6818a195800784ce99fe28656001df33967d8a195800778ce19ee28656001ddb376798a195800770cd99de28656001dbb356758a19580076acd19ce28656001d9b3366f8a195800760cc99a628656001d7b316658a19580075acc13d628656001d5a7a695eed8e00056acbda4fbb638000d8b2e691eed8e000146cb5a17bb6380031432b65d88996b0e00389597806000d08bc627661c780103a224dd98e6294f5d48a106e686ea995f86696289a3e1b66387599e1f66b8859b62b670003ddb1c,
0x15c4aad232ad5c66c5973ab4f4001a1376b6aab852a6c3dc9e461a771849d460a73181e1ca10000e05e52780c2f282cbb86d2ea3b4b98ec2e2324b78c82f6b900034261d1ed2723c4f62893c8554ee1513a853000c39a157f4780893ea3c4e61953fae7000d093a27a4ec9e2bfa3c52e5080744d2785054293f3e44f4c713b28e000a23156928f9212444800f51481a48eb4922ad1486b4120acf47eb380024865b5a0ff8b4a38bed0822783252f8f80000e0040030e62a014859fe01a434a610918c42c6290706506081c2a14d0981880021cc5591b27006769272b015ad84d49ac0106bcd51ab1586a44b9a7104694359a30d533488dd049e6c5973c8656ac8fb80054caa1552ac55ce545298d3876d8b837b3b4ac056b4634edf4e21ac0116e5149ab1586a44b9a7104694359a30d46bc4c4b22822900489f3d1744e53953c326037b2c208abc9ab0f1dc1ac3b47b2140242faa7114aa445aab118ab4468a103b6c80ff1f054ac8fb9b165cebd988a365af2195bab4f4001bb9770e24ec0690d52642cffc31276008051093fc41cc680520801c0990f0074d1602130220038f00861ccb0821ab35e2615388a55222d5588c55a234005b30e2abadc8a54520348694c212318858c520e0ca0c10385429a1303100402993063644274029da924ca64732872a93dc7a4d716931c31737045c9c0171ba293ae5975b8e726e1100b7c71ade1c55602b5b09a96b6585ab9a86a4899a7224698888d60083562b0d489734e208d286b3461a8d789899a44663a799869e25f1839749da5c2751480258a0b013e0b24026eb720555388a55222d5588c55a2345081d00e04c87803e3e0a80485f5647dcd8b2e790cade133a77cce5ddb3776ecd5dab34146cb5d83327569e8005b32ee1c4352ae6f6df0ed00d21a53c838e82167e88494a8469660e93883e5da0ba5263e1318c99f636681898869169ca4297e90e5fe3f9da0e0014368db9301bd9610421e00e9a2c042604437984001c79bdb81706e1dca1770d4014ed1ee4f27093b9c14ea701399bf2f0032ceac12ea9c0b9a5a2e2848b79f10e26b4bdae4000d0dbe3776f2dedbfb81706e11c3b887285d8d680c2ea3c0b7a0e2e6270b887c2f24824026e90a5fa4397f8fe76a3d90a2f6b90003436f8dddbdb817065d8389ad2e0ac056b4634e6b0041ab1586a44b9a7104694359a30d52c8a08a401227cf45b7387744e537b3b4e54f0870359210cfc802451f84347b0db26037aa7114aa445aab118ab4468a103aabc9adb203e6c5973af66228d96bc8656ac8fbbab4f400196b0e626c558c9ae6ee5dcd6008346accd48f634e3d4d582e34a698d68389722f65a036966436579e213c024529abb7823adc1c4b6c0d5a123c700369be0d76f4162bf1d74f8088360054f62fd5388a55222d5588c55a2345081db6407d398dd4ea3793b8df4f23823f0860d61d8d8b2e76acd1d833275ecc5d5a7a146cb5591f74feb9c37984f0e5080031335cddd571778f5206428703583fd580ad69287cd60083562b0d489734e208d286b3461aa5a8aa362cb9d83320006b9532a8554ab1575b914a6acd5a1135a0010951732603486a8d21664c849920004188741332406d079ac41a6ad05a2900084908517356014358760da36e3d86d9301bd879376584100200a0069f28b9ac41c06d06a6c41612c04a5183039e0991a00e04e9a2c042604437984000ddc383796f6df1c53942efc79081074a2014358760da36e3d86d9301bd879cb6584ee0991a86054437984000ddc383942ef4d4838034f8b08029376246798706d8fc7623d0760d4014368d79004898a26ca38aea8b9ab00e04c37984000ddc3837b6f85df8f4128320210520d4d802801afa00a958000068320228eb144d801435a6c0dac9e3e99d91cab188a51644c2a0a09984e0c8379840001c1bcb8a2ee41c04a5103683d3fa0d4fc82d3ea130220038f210,
0x170ce3d8827b33a030ba8462e6830b886e2de18a45841906366490950d8014bb8bf2f2384358682f6b9037984f0e5080037e70ce3d3dd960e0a10048a104227c284b20a331c11b4620cd6c84c4a15d17c3d8a365aebd98bc2674002b11ad1484f41ca7f01a41c2590930a43c0190b296434a6000e3c0220ca0b29806d05a2e41a285088b441e58a9713aa502968e09000402804a2a00a6b98f87d64c2e19008862eb2588a3348c06922864ab60e5a982f97e10ee10126285a1c3041b0842e450469023c0ba00c2e6271899672e21f2438bcb0635a3f858706339bd835b7e796db90d97414a59051ac4426ae0bb69c1d1a31062de395208ab8be1ee2c8458a426e250ae278038a0a7f2867b11f8f8276186a69ce8921cdbe015b700b1aa026980095ad02398c140a2804492063a98174fa9f40381321e00d09811e3e44d219b4776cdd591f72f6b91dbb3575ecc5e133a778ce1d833200027cbc06d35a0e53d97627d5481e3444a00348491b21aa3c859f820ea3a0c8d082c9500010e624c5404a2a03683d1520b35c834d7a1114147d7ed194a146d29d2714800109312620c598f00535cda8ba00c48c068b9a8b2e27d8b78e648a1e920916492060bdae40005e3a90394f89ecbb03c4848f8a0a7f03491cf6245318904c5249030003a903c4848f8a19ec3d89180d14201c90cda13f40354d88c4f4c28fc7c34b5084ec30d4d39d12439b454fe4f4572413640f46994110a9143244b20d53cbcc5721156c1cb474fad4d3e1450089240c75302e0004f86d35a0e53ea7d0e2df990dbb6596191f4b6564ac8fbbb36660004f86d35a9f5a5a84060de06adb5219600b34b0066ac8fbbad6600004f86d35a9f5a2a7f01c4fcac13b2ae000a214027850a2da7e06ade86b5b721b6085ccb20a2ac8fbbaf6620004fa7d0da6b5a3a7d024e182cdc308763824cbe05eac8fbbbb66e0004fa7d0da6b5a9a7c06ade82c5b721b1f8434b205cac8fbbaf6620004f9770da6ad89a6e01c4f42293f2b04ecab94110b1604045a08115cbd83600e0e41cb5305ed5813b5404c6b0041ab0512fc21dc2024e1820c8a0995683e9a71ea6a47b1a5259300129a325b3082e9af0bc294554b406c0ec0314500850cf6753005c7c151b165ceed9bab23efeed8e3b0664ef99cbbc6700004f9770da0f123b1f4d85e5a38b907001d3e02206e6493b96eb245013994591e120b700c4eab58b887c4f64d13c933b0635a3f858b1e164360050d69641d806ea600b8f80000e005c5014b8c0ecbca4f0e203e3da4ea9c6cdbd8354feb9fc39422f6b90379845647dddf339000c3923b1f13ee19bb342078c4edb1762e85c8c900c2de120b884791c10a4604d710082e2079714052e303b2f6b91591f777cce5de33800027cbc1762e85c835a5932e508074460205054293f3e44f4c713b28e51402753005c7c000070020018723e4809092234207a8382cb8702563824dc3086d48bdcbe0515683eb1e29e010050033b4c647bb1105ac501e1aa0106b40cb490af15842c4d10850007326170c884493f2b04ecabd623a75789ec5a080d683f3560696584ad92280e380b38a02868c969a52586a47b1a71eb2e45ecb121972840dc60773082ecc004b2d01b09e0126bc2f0a54d850d4b13d15d12d303471729f01127b2cf60c6b2af5cadec1a945009d4c8903b2f002405c1323443c01f1f00001c00c8f09124c3127328a1c407c7b49d6f0473801b5211070a10756d0183780cd1f077ab23eeeed9b9b165ced59a3ad660f099d3be672ef19c3b066428d96fbb6389fd73f872840001bb426ecc3836b132de9e13b274a9e91edb19232441c8d00021d04c8d11541806c8400d41e8ad059ae20e2648694f4222800480ba42bfe8ca5082a33e11a59a4e290859fe826be4878034260478f80000e0040030e62ac418c31e00a53c041ad24c6bcd29a31e46ac561a912e69c411a50d72b834aa9,
0x154e4055490255a5d04f83b556935591f777cce400356b3b5fa4cdcb64571835a4601069c799a30d469435cae0d2290e59af5066b5ac9ab6b06a5412a7202aa48109f0766c5973ab4f5eed8e3be672002e5b22b8caad26808356690d79a53461a8d489734e208d286b95c1a4521cb35a6f9539015524095697413e0ecd8b2e7569e9df339000d5ae5b22b8cdd9cab0e5549180286b0b41b4a006f3080003859291ce2d1d93b6ec03c001778f41c49d8083562ccd4a2534e880d29a634686e6109697e12a5b83796608658824140024d785e362cb9df339776cddd9b3375ecc5d6b30146cb7ddb1c5647dc00322b8c278d60a43960245089614a6366182755e7bd5390155240851b2d77cce7ddb1c000d59565cb72b7195509e35a6f80d2412888fcf593e01c504dea452ca90d66d6335e4ec8c93d32251402249031d4c01000e3cd0885a11698509231af0349048b23f3109240c000ea4919212442826f43d2440340f40824322f11caa14001c4fcd7a412c88fd1d9450089240c7530044f4c893b2320038f342216845a614248d58cd7b6806c01d2201a0722e81e810486d9e2811f88e54c1d806492063a980247e8ed20964001c79a110b422d30a1246ac64fcd7a7d0d80143582b4f80883894892618d3c8e04ee37d3a8de4e6374bb1f04f66bd9183162ebf00100a00a6b23da4e70e04987937b8610c04a5e97c0be158ea84e0ca0da906a40e5a190520c036ad064a964bc869f421646484949488069238b835607887803492063a9802e3e001579ef88e5492096471c05ae50816f20c2da90c9600cda2073890185c088eb7a2f65c1286982ea2811e0de6113fae7f0e509591f7776cdddab3475acc1e133af76c700014200c6b4d74c72768f81cd6313e909931ac0185ccae17554a5c55216f5472146d4826441b002b7e5085dc5f87135e9d57006b0d09e4df27737b61d6dd9348565c7e1791c25ed7206f309e1ca100071ee01933868f4c599127b35e030b7aa92ee4ecb88e22ea390b98e39149c5bb00f2f6b90003868f45e13b2784e81c4d780c2ee6b0b88e22ea390b98e36ec03cb79180e001539ad50da3553aad30d61a13c9be4ee6f6c1167b006eacb8fc2f23853d1cb62494e8d1af41806d07abf422a298a2566304e297b0b62033d098118282660c0e78383a10584b65841004a5e8563a88300d212524869f4216464878032f6b9037984f0e50800142e3cab8d713b71ede1931aa48c9158747a00a6b00286d0cc1ac15c7c15e1c4a44930c65d8f806f308000a171e55ce3dbc32635491988a7a3960389d91d2826709f99b89a4f22fa690005109e35b284d241e9933ce27804ccd4502842db613ab2b81c464540d090732c208c3c9b80950c0f0f624531890cc5a413148fcc4f53005c7c003c865628d96bab4f4000031ad14850cac00a00672c0293782646887803a2e64d09811e3e00000006010c3c9b80a00672c0293761c65c04a86284038a095427e54c9e99627654a2301007801c1b9576860fc1ca7d4f8089ad0236ac09da40194ee5b8d6008b24500d581e714050d192d34a4b0d48f634e3d663050b8c0ee6105d9800965a03613c024d785e14a6345083a5569193c933b680c13a96f72836ec7859afe24dbc066b2c2543600555ebe15490254e4043582bb949360991a21e00e8b9934260441d80628a013a9802e3e00003a5d8f83be4784892618a4c2184e6515569c7b865cd3fae7362cb9591f7784ce9df339778ce1d8332146cb7ddb1c75acc037984f0e508003264f41c0b7b866ece3cab80e282210a1a9e27a1ec9f95827655e260578bc1d62d04028a013a9802e3e00003a5d000c99a4b576b60dcab80c2f282cba8ed2e63b0b88c92de320bb9488f403cbdae4000d09bb27a0e282c0617733a5c464c7c4da5d4721731c65bc8c47a01e1c1422733729e4df27737b6056a5971f85e47097b5c9e1ca100064cdd9bc37e,
0x15cd71c0a5bf2e56e40ab8b3bee0cbfb7d1b12390b486421200adb563a2d383a34845d1694e4521360f4c7ab11fcabc7edb319addc8547a2401c0f72771849d460a791869cc601b165cead3d0a365beed8e2b23eeec1997872840001d1796860e58793d2e8020d68383563d25785b140024d49f434e6f8d29a6346408d785e14a54d56af713e79954aec54eba955a4ab9605ae088fb7e5cade971b7692dc79e070a4fdc197f7025f9bfb2392485e4421190c8424220f904a99ad2686a0995a70746982e9a52618bc66e2a2038a43ae2811f89c805588fe55e3f6d98cd6ee42a3d1200e07b93b8c24ea3053c8c34e6300d8b2e7569e851b2df76c71591f7770cdbc39420005e5a183961e4fcbf00835a0e0d58f495e16c500093527d0d39be34a698d190235e1785295355abc955aeb13e0b154a4954e916e2820b7a5c6dc815b6a921c49817025f9be8d86f2c7a4621490883e4015b8f8a89aa17c6982e9a41cf6881ce2c1568a047a2611d890185588fe55e3f6d98cd6ee42a3d1200e07b93b8c24ea3053c8c34e6300d8b2e7569e851b2df76c71591f7760ccbc39420005e5a183961e4ecaa00835225cd58ac35a2b4d186a34e208d286b35e260d8b2e0001c5582ae54caa1552ac14a54c071412a84fca993d32c4eca900028850a2395207ed0905a7c0441c0f72791869dc612751829cc601780185dc379753465cd0d1714325bd0c49937f5fd2337703f6cc0ea7f5cfe1ca117b5c8ac8fbbab4f4003a930e65ac9850dcb4f4c89c5b7d70a6b1ab1c00185d4231710f85dc4e97319522c20c7f0b12391d86c00a5bcab97955e1c50586b0b4d8521b4307f64c1a27c0449e4e12773829d4e027337f6750db7703f6cc0eb7b06b6dc2e38702570c0e38e02c5ed7206f3089fd73ab23eeeed9bbaf662ead3d000ea4c39930a1b969e99138b358d5abf49937e01c1c9d106e1ca2d20788e550a02252867b09ea2e69256c1e98f6a2844bc00c9124fcbb9482ea390b98e32e2388b7918902360380050d616ac98344f8088368936848f13c8554ee1513a8534e61941d8062f6b90379844feb9c0075261cdd93d38b6fae15ab57f48c7b12198b47e6240075207850cf600707273c1b872898556239960000e9a183c6904f51700e27e54c9d95288c1c81b0070728941d80628a01000752686d401e3482805089e22501c4fd0193b23b15532c4d39e000a2350690500a113c0728953da1130c0038f00821a618c321003643006a0b45c41c7552e2750a85310f00684c08a0d14283c5ad2814a4243010b1350903f800e3c02001b2164e881b0a7d07e5e0061770dad09271751da5cc761711925bc6447a01e1c10db7703f6cc0e97b5c8ac8fbbab4f4002e5b8b359d4850b0e644d5a4cd9dafc86c0617508c5c43e48b0831fc2c1731945bc2406c00b2391d86b0b564c1a27c0885dc8097949edec1adb70b8e1c095c3038ac4e4dc64985ed7206f308ac8fbbbb66eebd98800b96e2cd6752142c89ab499b3b5f83821b0122842509f06d2f912cb51ec28d96bbb66eec1990001486a4fa0091420dc4f83696c8825a8f5146cb5d9b33760cc8000a434e6f80489f04a28410cc12592c8d30a365aef19c3af662000521a534c0244f85d1420926192d96086c51b2d77cce5d6b30000290d19020106ad5b9af56a68c351a912e69c411a50d733488cc74f2290e59ad37ce506d86c00a1ad232ab49a27c1daad2e971c0a38b47764c1a27c0449ec5fb2c55d23c4ea791c09dc6fa751bc9cc6eaa7202aa48138e02c6c5973c8656f099d06f308ef99cab23ee9fd73f87284001ab322b97266ced7e0e05dc8081b41a4b907b63a5c9710584b00802804b0c0060c508b64860546158ea84e0c88300d484068869f42164648494948eb300381321e00d09811492063a980248a6e00071e2844ed1f55e480c9d96b232a2635578fd14872d8724635a6fad98cd7289cdbb97d,
0x10e0dedc41772123f49b80702602543b0e349c7c8a4ae0d2ead3d00014a6ac668fd55c2b1871a4354020d692d35e696d98cd3463c8d292434e3ccd492595c1a4d8b2e5647ddd5a7a000295bb0ac1fcac056b4224d2b834bab4f400052db235a4b4a987000a290412af26aac5222ad11aaac462a9116a9c4506d3ae1acbedb203e5e43547b49c1bcc22b23ee001a157e61cddc9604a1400265f02814a2b1ddb37146cb40031f13cab8d58f611ce009f5bd17a1b002cb81ee1ac4a1aa0106bc2f1a325ae20101ad04c694960a51546a47b1a71eb3082edc40f330012cb406cac8fbbb56681bcc21b165deed8e3b0664ef99cbbc670002c4b54b20c643809f1ea01c1c90806e15e2b08589a2100003a078d25a91412b62ac9e00e48006921a3427e47d1f8f82761852387d48a192aaa638a22eaa69ce8921cead83907001c1b92028a01124818ea64480003a2840f1abb5b63ed49a234c280448d04873b65d92c86a00a1b45406f308000bc07013e5d0b931b70562caa07b2789fa2f0758b410000144284501abb5b06e4800286b14e1b44bc812b4df00adb80581bcc22b23eeec19900061c6ac3809f2e625d0703c3d8914c6243316904c523f313d4c8903b2f0001a130e286384038390e80dc204521d716d3f13e01c514027532240001d35769c500a103c2744f0618050da104358a791411a408f00de610000706fae18ba8c216a8380dd2860e8348aa0b30b0943010801a41c60a13022434c300901704c8d10f007c7c0000700200187321646c9c0290a4203040da0d25c83d5f52e4b94a984a0b0970ac7542706484c0880901704c8d10f007c7c000070020018732364e0150810718212c8300d41406c8494d41e8b106abc83e5da91b014260448698601202e0991a21e00f8f80000e0040030e00a4290831a1800348494d20e3a20f97683a4e18da236323de5d9e59722f6df0ceb78239c10bc70036a4309c908570869862167f80200a006769910b39841759301e98c1400480b82646887803e3e000038016280f25a03676ecd5dab345647ddd8332784ce9df339000c38d589f0da5cc4b80c2ea688b995d2e2484b795991a6064493f902361c402070823dbe0152ee4eee2079b8079adc02c0e00144f0090da75c3597d142075bb0cd2f6b91591f7778ce1dc336760cc837984146cb5d5a7a0005e23d57e1496cc4100e282a7c9fa0a27a8249da088ca9a81b0070729adb0ab0932786b41ff728729962b6ba07a2661e73540204f0093527d0d39be34a698d190235e1785295355e4d58786a35a1ad58a441420755688d5562315488b54e22ad901f2867b1bb20b07a63c381ee4f63853c8c34ee3093a8c14e6300a2804492063a99120765e1591f7790cacd8b2e146cb7ddb1c7569ebc3942000d08bc86a1b1200adb7c02ad200cdb80592d01b09e012294568703dc9dc612751829e461a73180ac8fbbb066428d96f87284000bc8a05606b43593700e04c04a87e3e7a8d500855c54cd48973461a8d388234a1acd78981484815388a55222d5588c55a234d8b2e0001c6d9ab061e6b0350f495e788d500813c024d49f434e6f8d29a6346408d785e142075d5a7a362cb851b2df76c71591f70016cd879ac148480041ad0706ac7a4af0b6280049a93e869cdf1a534c68c811af0bc294a9aab5ecaa57a89f0f2a9d782ad38f72c0b5c7029714105c32e6e3cf038b3bee24c0b874e52490bc8e42d2310a48a556d69343563a2d50be352211178ce45a40f160cd45610a5000713d2e84fcbf13b2a8abc7eb0e3629180d24525e90d1824145e8fcd854a20a0e0038370e4ac47f5b319addc8547a2400ec0324903111ca91433d80f4c78703dc9dc612751829e461a73180514021b165cead3d0a365beed8e2b23eeef19c787284003a9179686428041ad0706ac7a4af0b6280049a93e869cdf1a534c68c811af0bc294a9aad2e8aad7689f058aa524aa7,
0x175acc1d5a7a000c3a604bc2ee1b40713b0c24fc7593d15d12439c530e912c83000288d19a73442845001c8cd4fc4f45745a12512c831412b60e003b56068d20380373a16491db8a02961085d5f113564dac8f13b718e5c81160918d7b23062c5481a1044f09c62c192960ec0335309363c2cb4717360c6b34d3796249f38111d6f53a37c1300080500535cc5c78c831b2dfc38dbb0f0c4457c7d0ccde4185b5074c7c2648b082e1c095c3038c4c4347f0b0dec1adb70b884c0880901704c8d10f0060f4084472a450c70945009d4c0171f00001c00b4307f5fc49b7703f6cc0e8a00129f0112731ba9e4702771be9ec5f8712771ec36a751bcac8fb8a50d29fd73f87284ead3d0a365aebd98bbb66eeb5983b3666ed59a00061c278bb86d358c71a890b15a06d08a2d41aaf507a2ba52c1692b02a42bf90584b8487ee102918383a10981101202e0991a21e00f8f80000e0040030e63000d9031c20e2b02590601a8280d90b1344243020f16a83450a1113f0903fd2814b49051b20162c70d0c8c153220eed910ad634b5355196d449590d30ce20105c409e0080500535cc5c78c831b2dfc38dbb0f0c4457c7d0ccde4185b5074c7c2648b082e1c095c3038c4c4347f0b01b00286b11a9f0112731ba9e4702771be9ec5fa751bce1047dc01b81c49dc7b0dadec1adb70b82800489f04a84c0880901704c8d10f007c7c00007002ac8fbbaf662294348a365aef19c06f308ee19b27f5cfe1ca13bb66eeb5983b3666001874c09785dcd68aa0106ac1e1ad032c549134947b2046bd8563f2d0275b902a68c3b1af0bc694451a911869c459b165cec1992b23ee000509774fa1b5be0980106b4959ab252d40b531c343630ee48830068c3b1af0bc694451a911869c459b165c0025e3852ee9f43588d3e829434800352230df0a50d2000d388b34c2943480034a228810a50d2000d18760bcac8fbfbb6382943480035e1783903600f11ca90394d650cf63613520f54434224c6b0041af0ed5a0ffb2c20802405a490305140203b00d04c8d30f1fbd4c0110f007c7c569a924a69c799a524868c791ab19b33488cae0d26c5973c8656ead3d00014a1a40286d1b61ac3b4980df1ec369760185cd2d1754e05c50916f3e25e527b892c0e14afb7d24e1c44c4b51552f487cc1220e54c6aaf26aaac462ad11aaa445aa71156c80fb76158cb08200901704c8d10f006c3c7ef1f15a1bcc217b5c8ac8fbbbc670ee19b3b0664000529af0ec030b9a5a2ea9c0b8a122de7c4bca4f712581c295f6fa49c3889835c2b4bb82a96a2aa5e90f982441bb0ac2f6b91de338770cd9d83320002978f8ad35ae1577b862e6df925b802e2de1243822e4de8e1b895e7705775c22016e974dbc38b6d123dbe38d6d8b85c5390df4e2355196d391234a562d18d3b44438d4495b4c444d49132b015ad08935b93566b0044b03c72c8a0cb63c92e13acba4ed2f487cbe307304881ab19a68c791a524869c799a924b2b834977054e54c6aaf3d4aac462ad11aaa445aa71156c80fb76158ac8fb9b165cead3d3bc670eed9bbb866cedd9abb5668ecd99baf662eb59800014bc7cd70ad2f80e003c583340dc3914044b11ca913d45c50cf6355196d4495b4943e0f54434224c6b0041af1fa5140203b00c0209bf5300401c09cb51552f487cc12206ac669a31e4694921a71e66a492cae0d26c5973ab4f4ef19c3b866cec19900014ac3f8f0fd00a1ad3786d1af20d06c80244c5d2c3144af068fcc19296428069091fa41d289760185d5381734b45c50916f3e25e52790d4f6e2d5a3892c0e14afb7e442de90f37843ae54d537d24e1c44c21126d2c0f1cb22832d4554b63c92f487cc122130d3c4cd222dd85610f0061bcc217b5c8f2195bbe672ef19c3b866cecd99bb0664ebd98bad66000052f1e0126bc7e8050da778359d891884e3f99e640c2189a5584a1820b14a0de61000009,
0x1488c8c9e8f303490455a471128fcdb13c4fd5789ec5a080d5813b235c33084b59364d71c0a2490300d80383919ad3c294bb17cd1419cb1048d1c28cb30425140203b00cef99cab23eeebd98bad660edd9a800ea4284a103c35a1ae47a7b2809112138a1e409dab8409842581b007b8e0522da7e072335c584227a394a08e691e1201d80628a011a78529762f9a2833962091a3851966085df3395647ddd7b3175acc1dbb35001d48509782840f13e1ad0d65bc5600706e1001c8cd6ac09da385168a0cda7852358020d59299842598e240b8e0522da7e4f4089c584227a394a08e64e6516478482dc0313b96c4ea5acb98872e211d3cade2ea57ac8094918136c61dc9106001e8100d4016239520e203c368ad2863863da4e2f21a9a18d74fa2b0bb86d70823ee00dc076018a2804ea600b8f80000e006588249660865d8be6ee07ed981d710082e204f1400244f8253461d8d785e34a228d488c34e22cd8b2e77cce5591f74feb9fc39422f6b9037984770cd9de33814a1a451b2d7569e9dbb3575ecc5d6b30000c3a604bc0da110d68385623f8bc90a95e16ed981d7569e8007521429f1a18d70185cc719751c89e42aa770a85c47116f2301c00286b1589d429a730ca1b456d7e07e5e4853421afd4c0171f00001c008a001227c129770da5ed7206f308294348a365aef19c00061d3025e27d158030b98e32ea3913c9bb4eeb64bdae40005d8bc0712dc5c2c28db18c42006c2a14c42c62b2603d09818cc6052c88e5dcb02d71c0a38f056e2c214930c523c2416e0185cc4397108e5d4af48c09b220c010d30ce20105c409ee1047dc01b85dc36979215d4c011071580080500535cc5c1ecb706ec4416cb1048c7c144bf094c4c174b304284c0880901704c8d10f007c7c00007002c844f31d252c647b9aa0106b41c4af0b72e4c10a001227c12bc267429434ab23ee5ed723b566828d96bbc6706c5971a71166a4461a51146bc2f1a30ecead3d3af662eed9bbad660ecd99bb866c001874c0978d0c358ac18c42006c2a14c42c62b2603d0981890715931814b22396008055cb02d71c0a00535ce3c15b8b084c5c1eb1305cc7494b191eec4416b2113cc7c144930c523c241aa0105b8061ad2565cc4397108ed40b51752bd23026d8c3b9220c006a00a1b45687101f1ed271790d484c0890d30c02405c1323443c01f1f00001c00cb10492cc10cb706f2e4c14bf094ddc0fdb303ae20105c409ee1047dc01b82800489f04a5dc36bc267429434ab23ee68c3b1af0bc694451a911869c459b165c5ed7206f308ee19b0a365aef19c3ab4f4eed9bbb5668ecd99baf662eb59800061d3025e27d68435c0616f1de5cc4e1710f85d42347d0cd21c5e47f0b122c20b790616d41d37b06b6dc2e38319d6fc8738702570c0e17b5c8ac8fbbbb66eedd9abaf662eb5980001425d8bc06d15a034849492164648698601202e0991a21e00f8f80000e0040030e2844ec832461540389f88327a1ec9d86c89815e2f07506c01c1c8cd28256da4070b0842dad07e9022c2cb09562a241c7016a3a2d2e502942006e4986398e07907a2c64e29a91b0041a4550598585631a0f14d210034858ad20e2b1a816ab18776449a163a4a59089e354020d68aa07a0400100a6f82622395200a6b8a18e163267d8b8f16222bda2966636681a78fb626219a38b96a61258f84c6860fe428da9063663e866b02356438bcb162a23f858b0635ac7859916106bf8930d80143588d4f80893d8bf0e24ee3d86d4f23813b8df4ea379398dd4260441d80628a013a980221a6180480b82646887803e3e000038016ee07ed981d6f20c2da83a6f60d6db85c6fe1c6dd87870223adea7470633adf90e70e04ae181c70823ee00dc1400244f8255647dde133a3461d8d785e34a228d488c34e22cd8b2e0de6113fae7f0e509dc33614a1a451b2d778ce1ddb3776ecd5dab34766ccdd7b31,
0x13eeef19c0a50d228d96800ea53025e83c4fa5dc368372824088445610a5006b35309363c2cb8702570c0e2b23eeeed9b800288284a127d0da0e46b00835a32cd589e6a8159900b1b202524604d710082e204f1400244f8253461d8d785e34a228d488c34e22cd8b2e5647ddde33814a1a451b2d0013013e9770d63f866b452ccd3c7db471736046ad8b15160c6b3790616d41d37b06b6dc2e38319d6fc872b23eeedd9abaf662eb598000288284a127d072500368d64fc4f422c5a1251605dd5f113574442461fa90c792450c850442c5721156c1c83800e0dc7035637ed683f38a029658345c6396e380b32306372814c2706531c0f10601ac9c9d10922b4bc9720c03682ca620f2c506081d1c120c501e4b409cd4c24db902b63c33b7d185260d1c8a08c5d00616f1be42d13a1113f49051802014014d727b2dac5c1eb1305cc4416b2113cc7c1431c1646a8041ad196d502b17310e5c423d901292302686a00a1b456a130220ec0310d30c02405c1323443c01cb10492cc10cb706f2fc2538702570c0e38804171027cbc0da5e43557f4781c407c7b49cddc0fdb303a2800489f04a0f4084472a450c70945009d4c0171f00001c00a7c1bcac8fb8a50d2f099d3b06645ed721a30ec6bc2f1a51146a4461a71166c59706f308ead3d0a365aef19c3bb66eecd99baf662eb59800061d301a11761c0069208ab47e50c9e0f3492060007522840f1adb570725012224248c3f43613a01d1788493f28958cb22400348fcdb55e12516d3f1450089240c000ea4509adb570725012224248c4f079a7e27a1162d0928b02eeaf9b7aba33000144284d55ab83928090c791bd48a1e923888486330a0120ab8350a2804001d48a103c6aac81adb5706e3806310801b0a853107064c980f42606331814b2239772c0b5c7028e3c15b8b08524c3148f090434c3002014014d731707b2dc1bb1105b2c41231f0512fc2531305c6a8044b304228004a1302202405c1323443c01f1f00001c00bc267429434ab23eeebd988a365a6c5971a71166a4461a51146bc2f1a30eceed9bbad660ecd9980061c278359ac2145bc6f81e64e76a6302964472ee5816b8e0518a03c71e0adc584296813a4986291e122dc8152dc031be8772ea51ac29bb4f0089398dd004028029ae4f65b53b96c4ea5acb98872e211d8b83d6260b98882d6422798f828b202524604d3540203500535a3c8368ad2ee2fd0981101202e0991a21e00f8f80000e006588249660865b83797e129c4020b8813cbc86a0e203e3da4e6ee07ed981d1400244f825784ce8528695647ddd83322f6b93c39424feb9cd187635e178d288a352230d388b362cb8379847569e851b2d778ce1ddb37766ccdd7b3175acc00030e980d093e0de0185d4f696f28a5ed72787284000bc0702ec5c0b92731ba0893d8bf4f23813b8df4ea379398dd4feb9fc39420001c13e17717e06d0899041e7cd06a8941612d2001a20c2a923a3aaba9991f9878b05589d00e27a3cd91242b24169c50f24863e522a3827e20ea8091ab07422605706c01c1c8cd28256da40199681399016d63e4d2dc8154f408ac78676fa3093c9464e67b647215914118ba00c2de2b13b96c4ea5acb98872e211ec8094918134350050da2b5098110760192481801202e0991a21e00dc3812b86071c4020b8813cbc86a0e203e3da4e6ee07ed981d07a04223952286384a2804ea600b8f80000e005a78529762f9a812a9781b5a2833962091a3851966085aa8cb6a60be5f84a1400244f825760cc9591f74feb9fc39422f6b9037984776cdc52869146cb5de33875ecc5d6b3076ecd5d5a7a000c3a603424f86b4bb0f214149c5221018242cff00401400d103261f96583438e02d72814b1416f31c11a46034d6c3aa411568fca1c5f0f69240c75300402405c1323443c01f1f00001c00a431f2ac8fbbc2674001870a10786b435a7b63cc841bd51,
0x10080dc39447196d502b590128d4c24d8f0cf2282335a0fd6583438e02d72814cc703cc9c9d52f25cd581a5920b4e280a5c6396c8c18c270644180690922a8300da0b29906081a0f2c5470483140792d0275b902adf4611740185bc6f9771fc5c42397310f23026b8804171027b8702570c0e10d30c42d13a1113f49051b1c1652f036802014014d731707b2dc1bb1105b2c41231f0512fc2531305c6a8044b304284c0880901704c8d10f0066b41c4af0b61a8028711bc9ec512790aa9dc2a2750a69cc329792141b449d7e07eddc0fdb303a9f06bb421302800489f04bd4c0171f00001c008a50d228d96bbc670ac8fbbab4f41bcc23af6626c5971a71166a4461a51146bc2f1a30eceed9bbad660ecd99bb06645ed723c2674001874c0284501230e325e91079d4a20a4f472243198904b1d5c1c6d581a5920b4e280a5c6396c8c18c270644180690922a434c335a0fd6583438e02d72814cc703cc9c9d52f25c8300da0b29906081a0f2c5470483140792d0275b902adf46135309363c33c8a08c5d00616f1be42d13a1113f49051802014014d731707b2dc1bb1105b2c41231f0512fc2531305d2cc10a1302202405c1323443c01b1c1646a8041ad0712bc2dcbc0da5dc7f17108e5cc43c8c09ae1c095c3038d502b5901281a8028711bc9ec512790aa9dc2a2750a69cc329792141b449d7e07eddc0fdb303ae20105c409e9f06b8a001227c128370e511c65f53005c7c00007002d084c0a50d228d96bbc670ac8fbbab4f41bcc23bb66e5ed721b165c69c459a9118694451af0bc68c3b3af662eb5983b3666f099d3b0664001874c0284501230391e6416a592f07001d2201a07a6391f94307601924818ea600b8f80000e0041b87288e32c0030e6869192024227a390038391760f469c5908b15ccc93c1c64fc702455948fd1c83b00c003a90366aad49adb572845012355c1c63cd218f207001c1e9472740381d80628a0100075206cd55adb572845012323e4884f89e0e300e0e45d83d1a716463c5740a0001d0366aad4aae13f1c0030bb9482e2388b98e32ea390b79182f6b90001784e49d13b2784f41c46f15228665ca2804ea600b8f80000e0040030e88e32c0713b3204f455a400348fd1cd5d22090c7c93f10754048c4c0aed203858421691cdac81160c7451b151214944fd1d1688400da0b0964180690b1344243020f16a83450c240ff4a052b2016323054a454716442b5583a0d5465b502546b0879412040080503600e014d70391acc5c78b1115ec4c4331f098df04c4831b31f43347f0b122c2086c00a1ac7f1761c09f06f03d02111ca907101e50c70c7b49c84c0883b00c51402249031d4c0110d30c02405c1323443c01f1f00001c00b7703f6cc0eb790616d41d37b06b6dc2e37f0e36ec3c38702570c0e388041710278a001227c12cbc0da1bcc22b23eeef19c0a50d228d96bbb66eecd99baf662eb5983ab4f4001874c06842600713d2864ecab23e035165332412c651402249030003a914206e501aa24448c4f92155d220501c501491e276e31cb6460c613832b260d0830aa6ae1009d00e8b69f92388827e31c9e845ab83522c0806a815ac80a991a2c59089e354021c4020b8813c0100a00a6b98b8f1906365bf871b761e1888af8fa199bc830b6a0e98f84c916105c3812b86071898868fe161bd835b6e1710981101202e0991a21e00ca090206c01c1c8d6076018360050d63f83880f8f6939bb81fb660745000913e094bb0e04f83781e81088e548a18e128a0125e06dea600b8f80000e005591f714a1a4d187635e178d288a352230d388b362cb9d5a7a146cb5de3380de611d7b31776cddd6b30766ccc0030e980d08d610f0acd546a5901535744448d162c844f1aa0106b495246034d458a2450f490c8ba4122c8fcc44554089240c388041710278a001227c129a30ec6bc2f1a51146a4461a71166c5972b2,
0x1790cade133a760cc851b2d14a1a5d5a7a000511a183d2846b44980c2e6568b886e2ee234ba8c290029cb78df9240adc208f6f8055c70160d4016e00dcb7013ae50290e237a5e8b296a0f26381e4f62893c8554ee1513a8534e619436893354022bf03f70e049bb81f35a0e13e0d7b86072d981d95e16c5000913e2518e8a362a2429289fa3a2d10801b63ec0d0584b8463a48300d2162688486041e2d5068a18481fe940a564e8810981121a6180480b826468878032f242ba9802e3e000038012861b4bdae45647dc37984770cd9d8332784ce8d187635e178d288a352230d388b362cb9ddb377569e851b2d14a1a40030e6860f401b2111aa689e1938aac59ad023690065a812a358020d588798c1425e2779680d8a2804ea600b8f80000e004d187635e178d288a352230d388b362cb9e133a770cd9d8332000c381e94263c27c4a0d74fa251c7016b940a66381e64e881a5312004029a3310688c3e27a9800a6ba25a95892a51c38126fe1c58b83d6f60d58982e6f20c18882d6ee07ee181cb761e25b837b6e17259821b6a0ea58824b660745000913e21da90d38ae8198f86d6400f8d500835a56109811ea60080480b82646887803e3e0000380198013d591f7784ce9ddb37766ccdd7b3175acc1d5a7a146cb4528693461d8d785e34a228d488c34e22cd8b2e000c39a183d2861b415c930c65d8061734185c43e16f1df20d9047f3b31f58e97508d6191f582173600b348b0ce1a80286d1261c46f27b1449e42aa770a89d429a730cb63824d7e07e5e485753005c7c000070025ed7206f308001873436a6dd9bc37a6fce19a2b47696c99c7a7d128282938a4420304859fe00802801a2064c079910b36280f2630509841765a03601202e0991a21e00f8f80000e0059003e98013de133a77cce5d8332000c38d5b1e13e21c0617108e5dc2648c15322c2096f0905d46117312e1b002c8e4761c46f5930689e42aa770a89ed6d06b0ee9d56c2735aed5d8cd910ad5f81fd850e11694ea7c088d2514b8a028c8859ab1390e201037c02ac501e3870257181dcc20bb7103cdb80592d01b5c30862787b4be050514021792148fcc4a4131490cc5a45319d4c0171f000abc623554cf1614db2007c6a8041ad2b001c00cc009e5ed7206f308ac8fbbbe672ef19c3b0664eed9b9b165c69c459a9118694451af0bc68c3b0a50d3eed8e00061cd0c1e94363e1b46983c3d915d0314213c50471b5309363c33c8a08c5d0063540ac5cc4397108e5bc6f9771fd6404a48c09a1a8028711bc0dc3910b44e8444fd241460080500535c1b449a7b1449e42aa770a89d429a730cac5c1eb1305cc4416b1f050c705957e07e6a80427c1ae6b41c179214d084c4bc0dae2010387024ddc0fdc409f70c0e4bf0952dc1bcb30432c4125b303b2bc2d8a001227c12a130220ec0375300402405c1323443c01f1f00001c00c471965ed7206f30868c3b1af0bc694451a911869c459b165cac8fbbbc670eed9bbb3666ebd98bad660ead3d0a365a2943480061d3002780707a99c1c9088b066a2b0850000e81b3556a45047180e27a6389d94707801c9f8e047e3e1209b2072416ae888a9ab16a7ac7a966c5230e3076018a28046422781b87288e32daa056b20251a9849b1e19e450462e8030b78df21689d0889fa4828c0100a00a6b98b83d96e0dd8882d9620918f82897e1298982e9660850981101202e0991a21e00d8e0b2354020d683895e16e5e06d2ee3f8b88472e621e4604d710082e204f70e04ae181c0d4014388de4f62893c8554ee1513a8534e6194bc90a0da24ebf03f6ee07ed981d4f835da10981400244f825ea600b8f80000e00452869146cb5de3385647ddd5a7a0de611ddb372f6b90d8b2e34e22cd488c34a228d785e3461d9d7b3175acc1d9b33000c3a601422802780713b3304fcf94561a60f0038391e64f472243198904b1d5c1c60ec03145,
0x12845ed7206f308ac8fbbc2674ef99cbbb66e28d968a50d20018703748ec7c3904c916104bb0ad70e04ae181c5647ddddb370005e18f8a10da214048a109427c1b4be05f2d40cb522f6d242bc5610b134420a365a29434bbb66eec19900006e6b6ad9410e40d2c905a6ae4803500528223436a6e4f82fcbb192b6e4365902e62494a0b14a210034838726b41b6cb0652ea308859fe70e0480200ab8610c01a20ab41f65f02864c079c50146f80558a03c2e625d8f087b9420663050b8c0eedc02c9680d84f0556400f8d500828a013a980221a6180480b82646887803e3e0000380198013ca18e107a042238cb0e203e3da4e6ee4b2bfa3c6861503798475ecc5591f7776cdde133a77cce5d83323461d8d785e34a228d488c34e22cd8b2e000c381ba473581549f5883781b002b4c4c41ac2d45023f64c1a13e01cd5c9014111a9f0222b10e4e04475bd17b6d48655446b2e07bcb005ac609c31019f07074414132514027530045e4351431c2e280a5c60775683e80401400d1032603d3182832007d3002780901704c8d10f007c7c000070024ec3613d0f71783ab5a0db65832975184e1c095c30872f81437c02b6e01617312e1c407c7b49cddc9657f478d0c2a31e10e6a8045ca1022782a86f308ac8fbbb5668eb5983c26746c5971a71166a4461a51146bc2f1a30ecec1993bb66eef99c80061c0dd239ac20e1c80286d0b21ac3bd8e093614383522f6d242bc5610b1344206f308000380376fb56dc327d282234ad940224d58e4b481fed4c8034d38ad152383b00dd4c0171f00001c009431c20f4083430a911c6580061d6e6e3b1fb84d6eda5bc5621c82227d0fcac4baf53005c7c000070025e4353430a8001871acb9765dad06d0185c43716f0c52484a9774d81b00286b0d05e43503d02111c6587101f1ed273772595fd1e3430a8e380b5ca1025ed7206f308ac8fbbc26740018724713ec7cb9174b2c1943797615b264df86c00ad5c9eb8a0281ac3455f113718e5d970fcc8c18a7c0889eccec27064ac4bab8e02c41806b5b3a77281490b1344243056317131c0f4240fec9d10002014014d7387024dfc38b1707ac4c17379060c4416dc30396ec3c4b706f2cc10db50752c41231f1ec28004a13023d4c0110d30ccb08200901704c8d10f007c7c000070025e43507101f1ed273772595fd1e3430a8abc6232007c6a8044c009e1bcc22b23ee29434bc2674eed9bbb3666ebd98bad66028d969b165c69c459a9118694451af0bc68c3b7bb6380018703748e6b04f05500e0e48283d0a80dc3903b00dd4c0171f00001c00c4719752c2a80061cd0c2a01a48e6c52292f4868c120a2f47e6c124818ea600b8f80000e0040030ea96154d731707ac4c1731105b2dc1bcb30432c41231f1ec2800489f0a80100500311ac801f2af1886a8041ad12650c36a130225140275300402405c1323443c01f1f00001c00cc009eecd99baf662eb5980a365a29434fbb63868c3b1af0bc694451a911869c459b165c0018734307a1500713d3324eccc4561a6d4c24d8f0b21b0028711bc1ac3ba7b1449e42aa770a89d429a730cb6143857e07e9f0222b11fed244c1413384fccdc5f4d2d684a38702570c21cbe050df00ab1e10f6e0161792146a8041ad12650c36945009d4c0171f00001c0086f308ac8fbbbb66eec1991b165c69c459a9118694451af0bc68c3b00061cd0c1e89f0a85549e19389a4f00014407a509adb49130030b886e2de188bb84c924256458412ea308360052e625c388de0d61a13d8a24f21553b8544ea14d39865b2e1fabf03f4f8111589752f242ba9802e3e000038016f8056dc02c71c05ae508170e04ae184397c0a18f087354020bdae40de611591f7776cdcd8b2e34e22cd488c34a228d785e3461d9e133a760cc80030e6866b04fb5a128826329d527864db02286b408da401999879e630509680d84f00914216e57038,
0x1036c8c18a7b33a82c25c27064e380b10601b7281490b1344243020f16a83450cc703d0903fd2814ac9d10002014014d731707ac4c1731105ac7c7b32007cabc621aa01084c08945008434c332c20802405c1323443c01cc009e5e4351431c21c407c7b49cddc9657f4785043d753005c7c000070020f4083430a911c65b491235445b4b10492cc10cb706ede4185b5074dfc38dbb0f0e1c095c30382800489f0e41bcc22b23eeee19b3b066429434bc2675eed8e1a30ec6bc2f1a51146a4461a71166c5973bb66e28d96bb3666eb5983af6620018703748a6b03f00c2e21b8b7862924256cb87e6b61c8bb84c2ea30a4584170e04836005b8610c3587797c0a2c28702e625d8f0874f8110d500871c059c5014710081588ff6f8054d6819b94206e303bb881e6dc02c9680d8bc86a0e203e3da4e6ee4b2bfa3c2821eba9802e3e0000380107a041a185488e32da4891aa22d8bdae45647dc37984776cdcd187635e178d288a352230d388b362cb9e133a77cce5de338760cc80030e06e9144f87215323423d910ac5c0063551005bc2445918f2391d93e01d64c1a13d0f64ec363572411783a945009d4c0171f00001c009790d450c7087101f1ed273772595fd1e3430a85ed7200061c0dca03897169f4b906d2e85d9ad872240504adb5a046d5813b48033318284c20bb2d01b09e012284433532f556c98b1f0e46b02a83b00c51402753005c7c0000700250c7083d020d0c2a447196f099d3be672ec1990a365a2943480061c0dd2385502ce3c4adca05365c3f4c7046d6ce9c930c758c5c3274400080500535cc5c78b1310cc4457a7c17f20c6cc7f0b11f43317615a1b00286b11adfc38b7b06ade4185bb0f16dc2e5b507484c0880901704c8d10f007c7c000070025e43507101f1ed273772595fd1e3430a8c804455c1a8d50131ac0ab30027b1f0e4ac8fbbc26741bcc23b3666ebd98bad6600018703748e2844301471616ae3096b260d2618276ae1022da7e28256da40984f82fcbb08d076018a2804ea600b8f80000e004a18e107a042238cb0e203e3da4e6ee4b2bfa3c6861509e8458b0201aa0263581566004f6a65eaad93163e1c9591f777cce40030e06e91c5086b11a055be877b7013ac287096a065591f7760cc8001ad1421ad3eb48130030b89f62de3993e8702e656ac207790029dbe015b7013a5a81969256ca009407601ba9802e3e000038012f21a81e810686152238cb358155a997aab64c58f8722ea234bdae45647ddd8332000c381ba471421acbb08d0185c4371731945bc244920572382138e02ce280a5ca0537184b4c704730c13b5b0ead5c2045f0d916d3f13a01c51402753005c7c000070025e4351431c2d0c2a13d08a4fc63c58100d50134c009e5ed722b23eef099d3be6720018703735a284359742ec5004a0224f66753e83464e882c905a71c0580100a714052e502900a53ee309698e08d8ca356228ce618276b61d6aaa62a9ac39ab8408be1b22811e8901858a0b78b69f89d00eaa0244a095b6900665a04eb72055be8c24f25193bb524eaa05399ed076018a2804ea60080480b82646887803e3e000038012863841e81088e32c3880f8f6939bb92cafe8f1a185427a1149f8c78b020190088ab8351aa02698013da997aab64c58f87268a0ce588246f20c2da83a6fe1c6dd87869a4a25c982358155c3812b860713fae75647dde133a77cce5d8332f0e509ddb3776acd1d9b3375acc00030e06e91c5086b2ea2349a27a04563c33a7928d228231740185dc5fa7d0689dcb71731949d4b7a734825c43716f0c5658345920b5238214920561a80286d10ae380b38a028e1c095ca0537184b5c30382800489f0bb31c11cc304ed6c3ab5708117c3645b4fc4e8071410e55683e945009d4c0171f00001c009790d450c7087101f1ed273772595fd1e3430a84f42293f18f1604035404c6b02acc009e9fd73f87,
0x1aba332ab236a9ab11210714821550981128a0108698601202e0991a21e00e6004f2f21a8a18e10e203e3da4e6ee4b2bfa3c07001c1b84107601ba9802e3e0000380107a041a185488e32d591f7760cc8bdae4784ce837984776cdddbb35766ccdd7b3175acc051b2d14a1a7ddb1c3461d8d785e34a228d488c34e22cd8b2e000c39222460aa034838e8212d960e9384203058c8f500802ac41bcb2215801a204f81119301e6442cd589c898c1426105db881e48698601202e0991a21e00cbc86a0e203e3da4e6ee4b2bfa3c69898eaa234216644a18e16400f8d500835a099aa8bb8b2116ae8cc07001c1b84107601ba9802e3e0000380107a041a185488e32e6004f784ce9df339778ce0d8b2e34e22cd488c34a228d785e3461d80030e48c90c9e89f0ac5459301e6442ccd500835a09e630509841744f0726ae2489d00e8b69f8a28046584100480b826468878032863841c00706e1041d806ea600b8f80000e0041e810686152238cb3461d8d785e34a228d488c34e22cd8b2e784ce9df339000c392055e2804f91f34f2781c8294bb17c6b0378a0012edd9a8a365a2943480061cd3dab09e0e41c51f01a2826f524818ea600b8f80000e00520855000c39222464841c40489f0a028410cc70472c8289ac0106ac1f32114a008050056c54a450a0c03682c25a0f3e6844c8106154d6c7e93a01cd58e93462f290d6313d1565048b13f28957965d4e36484c0894500802405c1323443c01cc009e50c7083800e0dc2083b00dd4c0171f00001c0083d020d0c2a44719628d968a50d2f099d3af66268c3b1af0bc694451a911869c459b165c0018724448c9042a81b41aa250584b41e7cd0899020c2a89d00e27a2ac9f9444800691f8712826f52184148a1c923855426044a2804492063a980201202e0991a21e00f8f80000e004a18e107a041a185488e32c0030e06e1040713b30e4fcf593d28651402753005c7c0000700250c7083d020d0c2a4471960018714047e1c40617108e5dc2648c15322c2096f0901b0029751852391d86b0eee1c095910ad64c1a5850e170c21a7c0892f81438a028e20102b11fedf00a97312ec7843dc60777103cdb8058278379aa0106b41335727ad546a34912357cdbd5d1995447cf53005c7c00007003300279790d41c407c7b49cddc9657f478d0c2a17b5c81bcc22b23eeeed9bbbe672ef19c3b066468c3b1af0bc694451a911869c459b165c00187037486104061770de5d4d19734345c50cc9937ee280a5c63965bcabb230629eccec27064e380b10601b7281490b134424304c703d0903fb274400080500535ce1c0937f0e2c5c1eb1305cde41831105b70c0e5bb0f12dc1bcb30436d41d4b1048c7c7b0a001284c08f53004434c332c20802405c1323443c01f1f00001c009790d41c407c7b49cddc9657f478d0c2a2af188c801f1aa0113002797b5c8ac8fb8a50d2f099d3bb66eecd99baf662eb5980a365a6c5971a71166a4461a51146bc2f1a30edeed8e00061cd58d609e0de2fcbb0944fa260350050da21ae502998e08e13832828265b026a6b61d4830aa8c88222f86c6ae100ba8c227403a2da7e6f80549f8c727a116dc04e8b02025a8196a8098d607e70e04ae181c1400244f872692244a087aaa22d8a2804ad07fd9610401202e0991a21e00d24818ea600b8f80000e0066004f2863841e81088e32c3880f8f6939bb92cafe8f1a185448e15437984784ce9591f7760cc9ddb37146cb452869000c381ba450e40c40100a644404028cfb3890d888af4f82fe4c06f8fa198bb0ad6584100480b82646887803e3e000038012f21a83880f8f6939bb92cafe8f1a18546f20c2da83a5647ddd6b30000c3850b566c3056135cb0da2183197615b2484a86c00b65c3f06b0eed6c905850e0d58e027c088e1047ab11fedf00adc01b96e0274bd1652d41e31d146c544838a0294944fd1d169718e5a10,
0x10852481586a00a1b53e80901704c8d10f0065e43507101f1ed273772595fd1e03800e0dc2083b00dd4c0171f00001c0083d020d0c2a447196df00adb8058e20105c40f2e280a5c6076e380b5ca1022780d86f308ac8fbbc2674ef99cbbc670ec19900061c91cd6a7d0e0281080c1a4e290859fe008028018566402c59109d64c18cbb04b918136470429240ac3500563e1b436a7c4f81bcba8c270e04ae18436282de5f02faa0349a90e389a2100480b826468878032f21a83880f8f6939bb92cafe8f01c00706e1041d806ea600b8f80000e0041e810686152238cb6f8056dc02c710082e2079714052e303b71c05ae50816a809a6004f6900665a03613c06c379845647ddddb37760cc9e133a77cce5de338000c39239ad2821bc061713ec5cd4596f1cc5dc5ff53005c7c000070025e43507101f1ed273772595fd1e3430a85ed7200061c504ba27c0de2660a8cf20c035888652125353e86d70e04ae184397c0bda9039ab41f58f0a4a4c281080c02167ea0f97600802801856702239bc830b7a2f6da90c64c2e25c1289600ceb11096982e9a20736442262f86c8a047a24061abc2489d00e8b69f8a280421a6180480b82646887803286385ab027984175ad02398c1404f01b27a26c9f8eb8a61d18d930aae41c1c00706e1041d806ea600b8f80000e0041e810686152238cb5647ddddb3776acd1d6b30784ce9df339000c39239ad69c5003284c2ec12e458670d4016c70490da9f0bc86a0e203e3da4e6ee4b2bfa3c686151c3812b8610e5f02f0de611591f7776cdc0030e13e6b58fb534fa1b4b7a7404565832a792665ccae27747e9ecdd27337363c2cc851b56249f5811aa1b00286b0965dc5f9790d45d46137c02b6e01609e0361c407c7b49cddc9657f478d0c2a27f5ce1bcc22b23eeec19900061c91dbc38063ee1988a7c0ca034848c62163148383285429a1303121a6180480b82646887803e3e00003801000c3991b27006158061751e05cc651710dc5bc3148014f23821492056df00adb8058e280a5c6076e380b5ca1025ed722b23eef099d3be672ec1990002f027cbb06b096334a08e368a0cda785268e145a982f6a8098d601b97e12a5d8be96608658824140024a280498013ca18e107001c1b84107601ba9802e3e0000380107a041a185488e32dddb3776ecd5d7b3175acc051b2d14a1a40030e48e2780d8770d4016c28700da3593e044562401a48d26a438e268842809f89e89b8a61d1a78566f8056dc04eaa22de5a83c62a2422d092a3a2d2af88942006d9183141612e13832b940a48300d98e07ab18b82162688486041e2d5068a164e8821207fa502940100a6a8c62aba3700a6baae23a63688d8b83d6260b98882d63e3d99003e55e311ab06f3540210981128a0108698601202e0991a21e00e6004f2f21a8a18e10e203e3da4e6ee4b2bfa3c07001c1b84107601ba9802e3e0000380107a041a185488e32e588249660865b8379762fae181c140024379845647ddd8332784cebddb1c14a1a4d187635e178d288a352230d388b362cb9ddb37146cb5dbb35766ccdd7b3175acc00030e48e278d601b0db6583435b2121a802c5f0f61b46b13c4fc9f022141404ac4e34524c8514021790d450c7087101f1ed273772595fd1e03800e0dc2083b00dd4c0171f00001c0083d020d0c2a4471976fc8738e02c1bcc22b23eeedd9a80061c284d6556ac572e2db4f0ac056dc04e6fa30a5a83c2e80318a8902ee18e8e8b49240ad0801b71c0590584bb940a48300d2e6270b887c98e0788486041e2d5068a190e76e3f9d92de37d93a208481fe940a50d40140100a0da35ac50fbb042e4029ae4f8111c38127063398b83d5625c1bd8356260b98882db86072df90e96e0dedb85c9660865882463e3d85000913e1599003e55e310d500835a099aa8bb68c418859918b2116250ae2781c9a710747e3e09fa8028245eaf9b7,
0x10113002780061c6b13e81109922c339760961a80286d0b2e1c095c30872f81409e1ec5e43507101f1ed273772595fd1e3430a8abc5100061c6aec7b1f098132458672ec12c350050da166c70494f8111c3812562402e18436a40e65f028ab41f58f087354020d686513c06cbc86a0e203e3da4e6ee4b2bfa3c07001c1b84107601ba9802e3e0000380107a041a185488e32c0030e48e06c5eb142d0c6cb4a7a045610858040149e450c811e000d103201105d0063261715705d96f1cb58857c5908a4f04131f0e29cc6e9731385c491a771f49d49948717962c5406c00a1ac2597717e9f4383830ed6fc46cba0a4d38329410ded501300901704c8d10f007300279790d41c407c7b49cddc9657f4780e0038370820ec03753005c7c000070020f4083430a911c65b7c02b6e01609e0360018724735a194069090c042c629070650903fc260620080500517ac6cb4a7a0449e450b1416ec80441740195406955c1c05bcfac4d1064f8073221135784945b4fc5140210d30c02405c1323443c019431c2d50134c009ed200ccb406cd5813cc20bad4d8bc5710556c98b1f0e29cc6e9712465cc4e4871789dc7d27526562c543830ed6fc46cba0a4d38329410de1b00286b0965dc5f9790d41c407c7b49cddc9657f4789f43809e0360e0038370820ec03753005c7c000070020f4083430a911c6593b1720018724735a4f0410c0422280859fea4e2900030e63cc558d00517a030b7b692ea2853c0224f65a58d237aac99229a9907001c1b84107601ba9802e3e0000380107a042238cb4ea4c93b8fab162a1398dd2e248cb989c90e2f0360050d612dc1876b7e2365d05269c194a086f13c06cbb8bf4fa1c03880f8f6939bb92cafe8f0bc86a6861500030e48e6b49d8b901c4fd0293d3324eccc145009d4c0171f00001c009431c2d0c2a00061c5022b882104294348002f11eabf5b30d272c528690006b04f322b8c2d4d61af0bc000a100613e4ed1f2420726b663d6364c178ac0a50d2000031ad2862d13f8a50d2000d683927b58857b5a14a1a7ddb1c0006b5588a53dfeed8e00055e6b4518c414a1a7ddb1c0006ad578a228de1ca10000e09e4ba8a1503e1ca10004ea5d44fb51f0e508000704ea5c44f350f0e508002732e225c14bc267400050cc6b940a440bc2674002e509f102141e133a0013184f85012cef99c80014330ae3096076ef99c800b8c27c1d85d77cce4004c213e1743cbbc670002e209f0f2095de3380013004f825038eed9b80014370c0e04a776cdc000a197e12821bbb66e0004fcbfb8610cf33b866c002e009f1289dddc3360012f04f89021cedd9a8001436fc478be76ecd4000a1976238f2bb766a0004fcbbb7e234c13b566800050cb91182f5dab3400027e5cdbd1160ddd9b330002865b83709cec1990001432d2dc04e058ec199000b7027c16036760cc8004b413e0d82e3af66200050db70b8085d7b310002865982121aebd9880013f2cedb88a074eb5980001436d41d02475acc0000a1962090863ad6600004fcb1b6a2180ebab4f400050db303a16dd5a7a0002865785b3c4ead3d00095e27ed987e02cac8fb80071d72c0b0145647dc0038ab8e050102b23ee001c45c5040049591f7001709c381211eac8fb8007097043c0ce5647dc005be7061d8472b23ee002de3810e4055591f7000df2dc81506aac8fb800b6cdec1a8305647dc005b46f20c00fab23ee002d937703e0893fae70009c93e2764e89e93c0220106c5971a71166a4461a51146bc2f1a30ec000d51ac010030bdae40005e0b91702ec5d0b700c012294348a365a0004f0a0012014379840001c03506c00a0893d9344f24cec785970e04ae184397c0bda9039ab41f53fae75647ddddb370000e52389f35a9f036a744ec9c98f871072d4c36d5a0fac78525261408406090b3fc010050030acc8058b14160c884eb260c65d825c8c09b20053c8e,
0x19803f81e8100d4015a18380da2165785b1400244f81e0721d22c8458a426e2615507601a239522862d0a2804ea605cbca4f4f82fc3885f63c4e6118e969e06d8d0d183e4700413700e04f8f82a61c004001ad2ee41c9e82800e0dc4003d278d501334803330012cb406c0ec0375302e000d6c4d8b00e04f81e0ece08aa5bf11a278048a111d6287dcba0a45cc761751db1e87717949e9f05f8710be0209b807027c7c1530e002000d6977636d3c0d81969234a5a036aa22d84f0094880685088c486a025c12807a755a60ba6c0c681c0114825111f9eb8c882a2811f89a20c9f00e27602e2da7e28a01124818ea605ca18b463c4e6118e90104dc03813e3e0a9870010006b4bb90748c5009e00b00e0f4c98370aed6811b48033318284b406c278048a10220ec03145009d4c0b94316801c09f1f054000d697763e4f22603802215c1b0076902601e8100d4015a18380da2165785b07601a239522862d0a2804ea605cbca4f4f82fc3885f0104dc03813e3e0a9870010006b4bbb1f8980e050811034904b1a4516c90c7cd5c1a954048b5404c0d803a3f30ed204c4c01fc0f40806a00ad0c1c06d10b2bc2d8a001227c050390051308ec480c20ec0324903111ca91431685140275302e5e527a7c17e1c42fb1e27308c74c81160c54684181ce0209b807027c7c1530e002000d697720e91a2d13b01601c1b84007a4f1ab0276900666105d9680d81d806ea605c001ad8b51341c09f01429c350056f805436a7db700b04f009142092580336881cd3e0bf0e217c0413700e04f8f82a61c004001ad2ef20224839004281080c12167fa938a400802801a206282c193063644275900b190029e4902b91c10a4604d0d40158f86d0da9f53e0bf2ec079c7016714051c40206f8056e5081b8c0eee2079b700b04f00914212a5f02f358045a9039ab41912205548e06c1c00706e1043880f6ee4b01e8108f693abfa3c686152238cb01202c1d80682646ba980221e00f8f80000e0040030e002028028cf006299889ba8563aa0a099b023559305e20c2a9bc83027403ada88627a8025803389097da22504f47c0360050d612ca280401202e0991a21e00cbc86a2863843880f8f6939bb92cafe8f0a087a47e3e2a6a324866d2a9ac855e28e631616b4752b116527e20e260d26900665a03613c0245084a97c0bda9039ab4190d6011aa22d92205548e06c1c00706e1041d806ea600b8f80000e0041e810686152238cb3560780030e2ec07867b1105b0504ccb143841806b454be425b34494004f00713b0508406090b3fc010050030acc501e32603cc8859b2007c5140210d30c02405c1323443c01cc009e50c70d4d4645043d4c2350d58e955e371318b0b5a3a9588b293f107130693480332d01b09e012284254be05ed481cd5a0c86b008d5116c9102aa470360e0038370820ec03753005c7c000070020f4083430a911c6580061c6ac0f28a20c2a8a18e1420304859fe6280f25a03613c0245084a97c0bda9039ab41900200a0061580480b8264688780364c07a631616b4752b11656442ce611a8358045ab1d2abc6e12205548e06c1c00706e1041d806ea600b8f80000e0041e810686152238cb6400fa6004f000c38d593b0500a25f84363c21c4f009142072e11005601113e811354020bc86a6a40e6ad0644881552381b07001c1b84107601ba9802e3e0000380107a041a185488e32c0030e3580442148f194e280a1720197185a9770c65c43732306324815c27064e380b16f1be41806dca05242c4d1090c131c0f4240fec9d1017508c0080548b0ce014d706a00ae1c0931707ac4c1731105a1b46b5c30392dc1bcb30432c4120a001227c43b1f09963824a130225140210d30c02405c1323443c019790d450c7087101f1ed273772595fd1e352073568322440aa91c0d83800e0dc2083b00dd4c0171f00001c0083d020d0c2a447196c801f1aa,
0x19680d84f0091422b43601d4f80281d806ea605cbb80207a040a18280006b4bc16f0143341c01e28256dad0236ac09e6302998425ae5816b8e051c782b716109a40980d40143880f6a60bda385168a0cdbb81f97e12a59821962092d981d1400244f811076018a2804ea605cbb80269e02c1e8102860a23d8c8900566478489261893e00a0006b4bc16f0d807409806169c7da600035a50c1412006c01ca19ec076018a2804001d49abb5b2800e01e01e01e1c002b7703e1ac565b303a2800489f0221b40544c23b1203083d0204e80745b4fc50d4613f3ea4f4729411cc5140275302e5dc0147b1911f077c802b2000d69782de9f0050d80e0015be0150d612edc02c0005d8bc4810d827c088336881ce5888607002ada03013c025bc0661422b4bb8020006b4bc47d8b51262686d01464c1e01e286a309e8e52dc030ba81b4e6374b989c2e248ec58a890e2f0360050e20453e80b7061d9ad0236a8099c20786f8055a40190d612edf88d98c14260025b80252dc02c9680d8bc86b13c0245088e974149588a528a013a98172ee008001ad69e02c89f1e0269e8110060369e450a752649dc7d0006fae153e0700db629391750360cda207396221a2406107001eda0302740381b9206f01989f9f527a394a08e68f83bc1d80628a011ab027984175ad02398c1413e80b6a809a600256900665a0360d8014388117061dadf88d7081e2e00946f8056dc02c0d612c4f0092ee008bc86b14223a5d052562294a19ecea605c001ad69e0f0b781e01a434a710b3284248d9071cf07868c213990646831b2d2c71203142d09e81158c3bb61085a79143224af4811e09d4992771f40209b90f007c7c0030e002001beb854f81c036d8a4e4018ba81b0185ccae9712425d55416f54f2249fc811b1219920002ec5e1beb857041c4088db2e2388b79180e00153a96b0da2a139adcb20b7ec223db143ec0017669e5e0353496aae093e80b01a42ca810932b0acbbc2739ac9831b2213b24815c8e0841a80286d150e0c3b38e02ce280a5bf11b72840dc6076434a709e013078688a111cc6c0dd8a1f72e82934e0040f4081070169f05f8710be50c5a00826e43c01807027c7c1530e002000d697700424da101088e548a2804ea605c001ad2840f4080050da758358fe6ee07e60826b66075aa8801400241b00713e0781c8748b21162909b8985549e0022820441d806ea605e3d0ee4f82fc3885f0104dc03813e3e0a9870010006b4bbb4e0780084c06a00ad24ad86d3acd4c17b7703f2fc255b303a2800489f0220ec0375302f1e87727c17e1c42f80826e01c09f1f054c380080035a5dc1e1410220a035005684c3436a7c07001da915b06e15da40199680d81d8064f82fc3885f0104dc03813e3e0aa26884a948c52301a48a1e92191747e62120916492063a981761c004001ad2ee0f0a089f022034869fd2165421597764c1788491b4863c91f987ac4425ad02398c1404f009832340508246282c258033900009aa17c6881ce2f86c8b055a2406107001c9d0c306e1022da7e076018a2804ea605c878030104dca18b400e04f8f82a20e02dab01161c004001ad2eed381e13c2800098db7703f6cc3f57e07f2b81c47a1dc9f05f8710be0209b807027c7c1530e002000d697713e1ada182800a1ac2d06d3ace280a37703f7184b5b303a2800489f0bb64c1a4c304f1e87727c17e1c42f80826e01c09f1f054c380080035a5ddab01100a1ac4c06d10ad24488a00120d80389f0140f4a3c5b4fc4e8071411084fc41c4c0220e483a3f3615589855116f52918a460164f41434f036c789cb1a1a2c54684231d307c8e4181ce0ec03145009d4c0b9431685e527a7c17e1c42f80826e01c09f1f054c380080035a5dc8380b0f4910de83d62690c8bc5340450005f5302ed3c0db1a1a307c8e00826e01c09f1f0544f41430e002000d697720e918058806a80981b007,
0x1001c7c0100835a000001aa000429a106a2f0003a98170006b40002aabc2488400d27403a2da7e216540869fc20e7ec9f8eb27a26e1597784a96e2987464c3f19016d07007acb095b202a5c70166b408dab02771008036011b9420663050984176e207913c02450805282075a401996801c0413721e00c03813e3e44d3d0000e20324986e91a11e401218fc1f0b800a28a013a98172ee009a780b07a040a182861c004001ad2f000014dcb02d31c11b8f056d6c0306a00ad1c28b450661b456cb30432c4124930dcd200ccb400e9e8000710191f83e1700145dc0100035a5e050805454c50b43132cf6103bd833b2df00a86a00adec1adb809c1b456db70b82800489f06c43c0180826e01c09f1f226c38008002ec5e23f8704f72d003877b0a6edbe0154f008adc04e4fa2625a819692019ad02398c0a53b8fab9605ac59db71e0ac350057061d9a385168a0cc368adb7e23e598219620905000913e000bb80290c48e4986e4e625d3a89e0e2030b800a0006b4bc27a0000389e87b2761b09f8838bc1d62605706c01c1c8cd2820741d80628a013a981769e02c1e8102860a0001ad688d19adb4900c04c03000e3e7a5230fd48a192ad8396a60be5f843b84049c3059abc24aa7979b1c4ce2da7e68e1453c02227a26e5988a4863c93ea7daae41e298744ee5b2db035070078a081db202a5bd0586b408dab027710081aa0266900643601198c1426105db881e6600259680d8a2804ea605cbb80269e02c1e8102860a23f07c900486468474e625d3a89e0e2030b800a0006b4bc27a13e00034d7f0a76c80fa741c4dd807c7b192000bc1710e2030061755425cd5547c4db22938870030df00ab87024de4185b809c1b456dc30396d41d0a001227c1b4b5032d240a1770045bc0500035a5e0b800a2b45c80648014e5d46106a00a000bb1782dc5c0363866fa1c00c00d2167e08499521a5388391c82c952139cd83c345899b36442258d9300104dc87803e3e0018700100157c0354eaac91c001370128a88780300e04d8a0b76266cf8f9e948c06aa7a604822ae250ae47e6d89e27eabc4f62d0406ac051228b64863e6a809106c01c1c8cd68e145a2833966086588241400244f85098e08dad81b2820741d80628a01124818ea605da780b07a040a182861c004001ad2f05c1a48140185cd5697542b24cf048f3be1c01638a0297184b4c304e5dc0116f014e380b5ca0522800489f0a0000d69782e1319ab01401a425491071d2434fe90b2a10889cc2b2ee0209b90f00601d823261f9c7c89b1f2689e81158f0ce9e450c8a08c5d0062752de9f41a2772dc9cd20973195658345920b52382106a00a1b456b8702570c0e38e02d728148a001227c2830e002000bb1782dc5c2633567161c01600e27a1ec9d86c27e20e2f07589815c1b00707206c1d80628a013a981707a040a1828282074001ad2f05c1a4b5b036192ad8394883f5a982f48e4c25f843634b76e10124f408ac501b70c3093c8a14ea27cba00c4ee8fd399b94fa9f4b995cb124fac08d590a368360050e20b5c08726f20c1ab0277081e1be015b7a22eda8860d612e6105db80252dc02c13c024508249704a2580336982e9a20738a047a2406127403921a3627e3ac9e89baae41e2987428a013a98172ee009a780b07a040a18282de028001ad2f05c0a035b07206c061732ba5d4d148927f234c0b840f17004a3880417103c8002ec5e0b717013e1c4168896467352314984c6578f8000104dd870010005089dd5f00c424151cc8406518e1b5214036ac31521246c8694e20e471a812a8323420f0d1978240041376282dd8d93013c0248780300e04ea80d2aae41c5084ae3e7a41c00797c0bd2301a06e15da915b48a1e9219174824591f9888aa8122688407601924818ea605da780b07a040a182861c004001ad6925040e95b280079ad0236ac09da40196a69f01ca7d98c1426105d,
0x40690f00442c0210d00041c00909006000001fc84a0000010d0006521080400042c0211b83200c0010900639e0c80300041c00a5b01000590000001094001cc0100058e005001084020d00100058a0040010640183e35400260003000c80000b23540025e005000c700283c3540025a004000c500202513c00c004c00062404f0030012f00283613c00c004b4008024508030002780193761c004038050000200085b95c010000a100600f8f80200043c01013e3e0080000700a3d187001354000004ae008450d5000]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW_sound F_5 c_K_5 11 c_P_5 (by decide +kernel)

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_5 (List.range 16) (by decide) unsat_5

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 6 => (13 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (13 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_98633__k9.Helpers

theorem PEqualNP.Outside.V_meta_98633__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918753367841727714637601832960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918753367841727714637601832960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98633__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_98633__k9.Helpers.lower_0⟩
