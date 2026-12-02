import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126102__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (18442505390949389267 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (4241267165 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (59999 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (231 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4241267097 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (64665 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 3 → Bool) : Bool := (201 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 3 → Bool) : Bool := (249 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [7, 14]⟩], 15⟩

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

theorem upperHalf : HasCircuitSize 6 f_0 10 :=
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

def F_3 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x175ca12800086a19002b7002b6000000000075a18002b5001d50032d000001dcbbcb07685c9f3f8ea458005a9d49825f859d3cac008572aad00097b2900000852b30000084f28c9c002788b8499c66e11c9800504ae66a5d970fd66400ac800ac400ac32500000abc00ab800ab72400000228ba748fc2749c96c0045723ab322c8400aadd13ec0000000aaa105a400000005008966114000002b51396a0f96400aa6587432000000c7f1e5a31d0031c4fe0e1809b2e400c6f1ac640059c0000000c600000000c5dcf73800c5a0d83000aa2a70000095c000000065d9682c003e8005982fa9875002a500000000004f800a90f9000e90016500000000003a0007345fc54ac001cc00314000000031315d3d079cb655ca39f12a8c00003110b8e60519412e0a5909a2640058c007244795840a89c8c40e5c3c005880064c6a9543fa86540000044800c38004f02494c3b22161948872180071c001393b3913aa829fa7800260004e69da72090030d9440038c004e1c68229b81e50c3000818973305e1f0e20e4b82580071456254cb215921ec2d17400328007120593e4e64604934004df0b5820380a9a57e01250003e1112115e24e4c1d0691191032699385c3709c18000092c0092a495764870000c28006fe474d990c25ff7fb0843cc81ccb731f076f9355710e154c62480091b067f705914f7c1000a63037f302910004d30163d8e2adfb56d8d6300062c007e95a56400a5c007e5f8560006f400628f6c029690d0d20c4a2aa95909571a03e0f58990400900726f000a50007ddf619e93172ff380c52a6fe8fe3e8f4006eefd62000559f58f2fc37dba5540061cb631000a48f5a46fbbe80030c004cd0c4ca9003421038490a4a8020070401329c0200c25,
0x1db800000000036ddb36bdab6900000da000000004b22ed9c000012b000000022d6d2e200000540000000053d4e0010600000198367b4000000014f66000520d62c00000364000014d000000012a531290000060000000006cdb224000000c0000000007f2945b00000a0dec4a17f414b514400001b1002e1b82dfa0845000008af658ab64a05b07ac2b00280140313c127168ef0ab637a83207cbf360591e800001af9fe29d8ade49848d84005fa7e6bb608a17d194640002c5f1257a52404834d7d7b0027d412276b5ac6af5ed775c52d7ab74006a9a9d6f5ad65e889a7cb717979ca41b88f35ca35e14a5dd492d0be40d232f5a82cd025db5800000b6d759eeda89574d5c00002d979ad89ea24359229e4791f9e59e0ee09c4100173002d718da7d58009dc0000223486229db559d572000009d171b5ad5d5170698442c88e69520791e31e1483551f7890113d006911e51c00d4ed4d491db4de168cd4d4750b48007834f5be21d3826070224734d000a20c273b446d001df9ca710000068a20000005b80000000b416db3ece0034cb3400002cc51a70515ded2ecb000002c4d3684d2000003466f00000512ca9b800b26c8002c7b196cd2b490000087c009b4000000b1b1a0000000026c46c00d2143d1ec5d1a1e000009ae6a9a400d147d002c4b0c0000000b0b4400000d0c8d001dd0034200000d0400d0000161dc4680046668cfc008773ecf400130ff76c00461da87000cf16b50800cec8cb073a00339000000026700000b00ed002bf001d90000000000998002f0b0af99faf4d086d9e996bcaec003b0cf99263ae80000000000009899d00338002b900000cdc00cd9d80033500334ccf32000001886b33a6145f313af30cbc001843c2beb83372e,
0x1000000000000000000000000000000000000000000000000000000000000ea7a800000000000000000000000000000000000000000000000000000000000000000003a700000000000000000000003a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028fa3a3b000000000000000a36f90000000000000000000000000000007d186000000000000000e96f80000000000000000000000000000006e400000000000000000e9000e8c0000000e8800e840000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ea39000000000000000000000000000000000007cc00000000000000000000000000000000000f4209f28e0286e185a3131a2c00000de5510b6dd303cc00000a62063700000000007c6367c2f7003a00039f00000002358d39ebd8dd6d800000000000000000000c2bd50abd39de739be692fbcf99e63970039600395e5000bcaf1bc000e4f920039100000000000000000000068190601705815bbeeee42edbb38fe3b8de338be2b89baf88ba8000000000000000dc1358460e3310c711c0f242553a29efe1f86000000000000232a2688a1d825495142107604000000000385ba6e88c5ee8c384a1ae703e850cee6244c108e2f4b8380dcf1150db108804b783b940c04782e078000000dff7edf77c00000dec2000406002843680a01009001b50743a0146f002e406f7a00379000000000000378000000000000000ddc000000000000dd8000037500000b8f74dcc00dc80000000dc400000000000000000dc00000000000000036f,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b2ec7b0ebc00000000000000000003aeeb4000000000000000000000000000000000000000000eb3abea80000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x12a47b8138225c44a445879192b6992019018d880c01702c0540a3736e4db4001513fa13591a5219e54c47b6b00132c4c9736147606986657ed8185279646370f898001a025d13a174001801a3a30a6e0038000de548f7033356049b28650ae0a84b149420b88959420b4719bbb726e22940c80c6c40600b81602a051b9982016000a8a023fb83825b783fe8980097a4f8748038003041bca91ee04e0640636203005c0b015028dcc110002a27f57037700e001190f1512e19c2800c64140fdb5942479c00b591640800f8fc330003192dc5b214101200910dd8038001b64342a10215a2d86308e002014a488a000ad15b632520b656d850406dd453ae40aa0a45298414ca15410b453ea794e8005f802582cb444cb61ee37401e0106f2ca16a30c6831a2c0128ca090000fcdfc3fa2e29ac0780430c6811a2330489accb048072c658c06e000a2d48292bd40118d00f008ba0dca6f466c601226b32a00145a92bd4018021b56329bcaa00f008b9cf68244d68280028b5257a803004366c602431a632c60001b8890da8143691ba54c851b625e3c80024c494921232444845d84cb100a4c41b70c1764dc8002fc2eea3d47b6a5e842579b9c736e69d939d6e6001273726fadcc0022b6c4df1b98002a6b91bdb730001cd428286d2a140703212058c2936e25e3c8093650ca8717107e4c8a3db53835cca1172810016b91b93626d60032bb73050da542b97728bc1c93b21c8361b68f26c4049b28512d4db83f2bb6d60032ba456e4415510286d2a15cb3935dee45c83b25c4049b2851282db83f2ba6d60032ba436c4de1b1000650dc5bbb62000c99b83766c40019236f6ead88003235c4b89b1000642db9b8362000c79b6b6f6c40018e36c6dad880031a6d6e05d90004a2da9c03b20005e5b4b7f7640004bb656f2ec8005206c4dc46881a020da5b72e26cadf9b9b626f4dc85e8d96e82c40e00b5c8e09b636b6d40033dbb2,
0x109c0f13a15700c00da19b800e3d8ba0c90f222ca603f68c04c1a01d06ab881f33e15653c460441c4dd9b7b1c00042038183064db47412a0f81404b94a4ba004028b24b61541484b0a2db9b9370024ca1b2ae504007d9235904409c0c80c6c40600b81602a051b98002a28090017367e008698660101381e1a237601801b4367e0015a2b6c1cac4822b368c35033b083ec0015a2b6c1cac481b43086125841f5000ad15b60e562acc80b3f00ea351d0002588089312825583882b1c46203404997348c7168a582000180188223e0f42700201088033000568adb072b17100b1840026a07d42703d0260d0b78f500c00d469f3064c200e8355c4d3d2a03f29822c3c8c92e83d8038003061c0841333ca4d8238ec2fedb00082700a0885925b0aa0a4258516dc0640636203005c0b015028dcdb936d024ca1b2ae5000545011ff2e6ae5fa33e00410c549df0cc688dd80056c0a9582b31fec20e51186204650e3430f81404b94a4bacfc460441c40a1b490a646415710f339879d092e16de76cf52051ac6680082700a08984019018d880c01702c0540a3736e458c2936e1c8361b6911250db0001513fe265940286d2e55d91c967c001fd9762d45b0b71749a49259199d10e23db590a050da4798e516496d850bb0c64407689c032031b101802e0580a8146e6dc8b18526dc3906c36d2224a1b60002a27fc4c84b61001c001830e042123adc4ba25c2807c458dc18427b00209c028223ce84871044118539b7b72032031b101802e0580a8146e6000a89ff126b9588346508b94083784d49a53428f1dc710d38fc12201c001820de548f70126ca1942b82a12c5250800104e014113235c44aca105a38cddc0c80c6c40600b81602a051b9b726e2000a8a023fac90ce88711edac850286d2a3c6eac06142ec319100f026cc59b65821f028097294ca097a661e45047f0ee3884887e0126ca1942b82a12c239080c600e000c106f,
0x109c0f41085f01a0257b906188009cf008368620388a5098089a1b72032031b101802e0580a8146e6000a8a02202494131d85820486c2556dad941a0136dc2901d36b000acd5aaae2e6b001a0131b8295b7012620b008ba1b224b043e05012e5e523a662823f9478ee3882f062b6525222c3c8c92e83d8009ef648015d200d012964d1b50004c202602268641c2184920c07058819018d880c01702c0540a3736e4db4001514043f88210124aad99f80d012bdccb9a420e10c8f9060382c4002024024a88092556c0a5840286d24290d0fb0f058c9796a3b23c9329d8024d941a2e825c66c470b612c0a82ba670027bd92005044098c61100c62edb9109764db83f0cf1b8cfda190620e974c4071610070fa8ff2de3d4010430924782703d14a0640636203005c0b015028dcc9a0c56d6000a8a021fc4108092556cad1a80286d2824b192f2d43c8a08126ca0d17428f096dc9b70002e45d049293521341a78286d2650730355c40482936e6ca2644c0002e45d0492932ecfe17400f0084c8859310147443e8f70c82bc5f83a6d6ba06d2ad5b04d8238ec2fe0f9b619b11c2b12b80d0120c8e79e007e530458791925d07b00104e0141117616c258150570cab880c80c6c40600b81602a051b9b726da048291936dcd94a68ab6de000a8a013ac494ec2b455cac013c645705cd9f82443c30962a9001e011942e71a2002f528c526a41478085d0090680b51606e400006526a40040dd5ce1201cb845d0b9c005ea01037d940430929741e806006c719f0002101c12d80819e2fd35b6b2301948b8dc02024014369182ec81685505212c28b721cc0d5710991300d1b7012650d9572b3f14a60c1001f648d6411027032031b101802e0580a8146e6000a8a02400d0c039f330a0009620224c4a09560e206cf8178c400c19c0104e0000a88310455ead07f02c71a974010431521381e02f150000152af56cad07fa5b00434c33008,
0x100001947295010374fa81220a7283b8495c4d941a0136dc5345596f1ea008041f51884182a10728e0f54215a0e45700380008409c0c80c6c40600b81602a051b9b083701301134336862038ac16de000a8a021fc41080ac000209c028220fa7450680d0120c82f8215803dc320af0fcdac8085505212d158121b09548e36d6ca0d009b6e6e40640636203005c0b015028dcc00151402e19c59d6760ad4ec1730527d41085f01a024442112ee2348390618833c5d8632200980082700a289029ea3b6461b90020101dc249f528e0f59d85122e370da1880e22940c80c6c40600b81602a051b984c044d0db70002a280880baa766edd5a972508004138050445e44b8500f8b09109f729266c9f80d01265cd2002162bdc83906508258150574cedc80c80c6c40600b81602a051b98002a280480bb70585c925a46128ad8fa90a646415710286d2424973b236c3906c36d1e4994ec2203ea049b287e19e0bc6236b000404b924b48c252690275ee034048ac4b84087f8fa4ea7dd6107c0a025cbc95c0041381e9070861248c1db3d4814510720020148085505212cecb721b8bdc2a13500e000210276106e052819018d880c01702c0540a373098089a1906038478001514043f882101568b040082700a02d128e2088230a78ab2de3d40136f2021541484b0a2049b28a407497401843092b048f04e0a464db703d6d6dc80c80c6c40600b81602a051b98002a38387f104202ec1daab42e6bdc742763ee0083b849366dc00936506a0757100005440414173130add608123e2d941a81d5c452c1f9465ee51c1e8402b241cda1880e2b043b84967edb4001514043f88210124ac210da090a4db8ec90a050da48492e7646d93512f4d23c9340126ca1948c2e22568746e01c2e42940c80c6c40600b81602a051b984c044d0db88002a28095bab45785c97b8013dec90029033807182d14268a188ac826318440318bb19e3716011c,
0x16e40640636203005c0b015028dcc001514025c8ba1762e2a4d6c0923b099c849412d4bc50db4f25cec8e48126ca7612e0a80cc0f08b8000543fcb924b1285c6682654b633c3f36b2307b1710000543fd25bfb56824cec04e22e8ad358a46dc008699d8364db0178cf0fcdac091055c4d940002a70ce25c6a4b1285c5fd25c00ea3946a3a0004b10112825583882a20006018db2c0020369a18002a28087f10440a01c0004c084150810b618c238cd99412c0a82b86500209c02822164970250286d23981aae21322601a05505212c28b6e6e40640636203005c0b015028dcc001514025c8ba17612a7cc14369094970810540aa0a4259d923a0d1b725110c2145f8124ce4b884bb24ca761101f64ccce0d121c3b67a9028a20e48687d8782b4440318bb6e400402a8c01a024c09512a0d943f0cf05e37cfa807000108139f330ab091f8673127e46e1b452a209608a5032031b101802e0580a8146e6130113436d6000a8a022066d8143692146d8978f20005c8ba1764849112324813299c8532320ab89339a5050da48492e7646d93512f4d23c9340126ca1448b8d46dc4ad0e8406e2001c538c71ee45ca9724960b5612f800402006809302544a80101b40010120125440c938260587d421027032031b101802e0580a8146e601c002f8004020fa80d012605569512a07ccc284c044d0c190002a280881973582048f8b6506804c6a0676dc53455971312dbc001032e60b55680f0084c8859310147443e8f70c82bc5fa841b4ab56c13608e3b0bf83e4407d9b62b05b43243c88b2980fcd123f6da741aa0e82541f0280972f2571b820f6a62aca788c0883891293500201546007000108139f330a13011343032031b101802e0580a8146e6dc9b78120a464c8e8676dcd945203a6d60340498104a0bc6f9512a00c80015140440cb98273ea0910f0c259e61c078046507d536800bd4a314729752a0214202458e3d1659f4,
0x143c30858154000a4c0328a51836d0285012e5e4ae00104e014808540aa0a4258510f84a8742742ae0082181d06ab882703c0260d1b7370024994040661528154704c044d0c1926a4b8d9546b72032031b101802e0580a8146e6000a8a02560154808540028d57280544a4d471044118539b78290967cc040a807823c5236b1a619902a8e098089a18324d40f8d8b6c4b8dc80c80c6c40600b81602a051b98002a280849a8d00413809a2b05e0e85236b024d9428b6e0000a9c338d2e6260164d13e603c021322164c4051d10fa3dc320af17e0e92db6b4d2368cd88e158034049672dc0f8bf8ec08e4d9330c90f222ca603f3446edb680100a5d93409605415c32b726d88387f80209c0f0098346dc6002181d06ab880926501019854b653e68151000008409c0c80c6c40600b81602a051b984c044d0c1925c000545011264d4090680c316055007804650b9c68800bd4a4d480084d201c5b0c60004b09412a24cecd340071ec5d0999e50004b09412a24cb596a04d4cc008f89df4a84a1b607739441571000054e25c71731329953d2b04aeb4cdd83f2963d803ba31921e4459296da0040294a566741111571d06cc068090be268108020100bc5403a148dacc00d30cc0f8d8b6c40a8800004204e130110324b8d0c4b8500f88b1b8372032031b101802e0580a8146e6000a8a0224c24cf98286d2218428a46d6048eca663b0d94f992e212ec86e0101b42940c80c6c40600b81602a051b984c044d0c001514045c92e0286d23906c36d2224a1b60002e45d0bb1702dc264ec8120a458db7365296c3db68001285bcec00d0124fccb9a42307b17109a042008178cf0fcdacec1c94b82a0331c41dc3f9b918028e0f0eca650107cc9710976437052a0544000021027032031b101802e0580a8146e613011343020240001514045c8b8a662203b47d80104e2f491199412ba0318bb33a21c47b6b4cebbd782f1764049b29f3,
0x16e40640636203005c0b015028dcd468e606ab884c898068db80015112aa488210156e8940780426442c0526a03472ca788c088389129356de994a204a10e9acb212a0f81404b9792b8004138050445d1b80286d2304293b205a1541484b0a2dc80c80c6c40600b81602a051b9a8d1cc0d5710991300d1b70002a2255491274da090680b55967d007804650000035ea520a546d0084d4090051311a030d679870000194828a52e36d328065fc37c620a80004194538743c434250286d2304293b205aa34730351322601a26800036c138225601508085505212c28b6e2ec258150570cab89b9019018d880c01702c0540a3730005444a84b2e80910f0c22e82c0aa25c0349b532a8a2180180183255a1245484303a0d57126a0005444a97351a794fda6800036c2a10211c2284b02a0ae1949b0471d85fc1f0d35260180183255a1245484303a0d57126a6d8004138050442c856813068ac02a829096145b7372032031b101802e0580a8146e6000a88952e6a34ba1743f89a0000db0a84084708a12c0a82b8651921e44594c07e519200060060c95684915210c0e8355c49a9b680104e014110b215a04c1a2b00aa0a4258516dcdc80c80c6c40600b81602a051b98002a2254b9a8f4ca78c9f8c74d00006d8542042384500100a2c85680d012604a89500040208f88200c00c192416ea04c1a0220aa0a4258516dc258150570cadc813819018d880c01702c0540a3735600f41e26503a0d5710002a2254b982c4d403c021322160292e1fc2e83243c88b2980fcf01cf6da8146386e0822a8f20f70c82bc5f83a14217db59fb3ca4d8238ec2fe0f8b716701a0245637541c9607f8020100c82736c4d00006d8542042384501d06a258150570cab880082700a088590ad0260d15805505212c28b6e6e40640636203005c0b015028dcc0015112a5cc1638d4ca09136ac71e82c0dc80f008ca000293bd4a386d0084b809005131,
0x10900e4cb19533e090a211a2628bcb58c20017a945a8d52436c4b048072658ca99f0481b88d13145e5ac610960017a945a8d51ea5d4997401e0106f1455f86842a800bd4a2d46a975263684b19f32c1201ca303da0903711a21603c023280017a945a8d1b40202aa0569021c47b6b540970e49055c424150a37050da479819018d880c01702c0540a3730aa5d0ec0e41b0db4889286d8049b28960005444911000209c02822244500e20ee1fc45cc98526dc3b45cabc2a6ac088063176c29b9019018d880c01702c0540a3730005444c9732e818c880bb33c4ec47b6b1badc80c80c6c40600b81602a051b98002a2264ba8550fa22412a1e00621d1880d012a2143a861e06d9742b01ee190578bf4d60a1b48c10a4ec81685505212c28a8d1cc0d5710991300d1b736b6e400413819018d880c01702c0540a37300a088ba0002a22484a8960a025ca52142403e8068092266003e12a2c89942500f0088e0f908811a00812a1e10e2243e8f70c82bc5fa6b6d60203b8a9034510030031e0a391288a11c7dd3689605415c3280104e014111745600a1b48c10a4ec81685505212c28a8d1cc0d5710991300d1b73706e40640636203005c0b015028dcc0015112aa48821b601e0109910b0149a80d1cb29e230220e23ce84d6a9896de994a204a10e9acb212a0f81404b94a428884fc0020107884400d012604d28822a25407808a11c7dd3689605415c329b600209c028222e8dc014369182149d902d0aa0a4258516e40640636203005c0b015028dcd468e606ab884c898068db80015112aa4881a8e04e36c112b000e7f8638b618c0640636203005c0b015028dcc00151524499d99f74d472ca788c088388f3a132e05a00680920e419b780a21603c022391102340d265288128b212a0f81404b94a428884fb80204a3104487d1ee190578bf6d602078077092ac00082700a088ba37010e9ac14369182149d902d0aa0a425851,
0x11c00800f8700de3c5100001ee02c0060e53241570a022160800f84c30660919000c64808958f704007c261833048c9100001b8364368c90864300812c000a29492d355e0b482ada1c4108518c704007c3806f1e2003192925b4808948dc00e7e8ad18c31609800897000c950809c1f62241380b1e01b46b09d000a2969aaf05aadd6d20319201cf82353debd80012c3f47f0ff2002541444b8db5160031902d4064ac1382003e130c198246402c6e000c1c5c92514e44c80811007000a2cf80fb46a848f789b112bd99300100a02c782db564001452af05aae16e84c4060640e8432180195687128c198698355c404847b6b6ca8b43a01507c0fc010080428780183214205c1d371000a294ca927e6fd5fb9730300358da0d0be2685c00051517c0b80d1588392c0003bc76948c6402c018c52ad2b25602000020ca64b9ab1566af41681514eb90f38830c82bc3f36b1c6168a112b6e28182208c29cdbd018791164a5b689308e3b0d936c6e40014caaf1261d40a02443e61d24adc4283a0d98970a01f1163700dcb311d9be4e0da81cae35f43091e10b1c0898b487445a7182d142256dc4038001b64d53da1315653471044118539b78f64f4ac41f9335aeab81f1b126c11c761b26d8004138050441f44483a050da46088f764118648791164a4a5b6d36c94443085148ac07b86415e1f9b59106e40640636203005c0b015028dcc001513ce8f53802459a6f8ef36a072381131690e88b4e305a2844adb880f650028e20040822a93b80700036c9aa7b4262aca68e2088230a736f1ec9e95883f266b5d5703e3624d8238ec364db00082700a0883e8890740a1b48c111eec8230c90f222c9494b6da6d92888610a291580f70c82bc3f36b220dc80c80c6c40600b81602a051b98002a23688580f26442c000e01b4d8ce200f008554b61cb29adbc7a1430aa258ba0902c0291b5a53362db0e394b6da590d9b7000024cb89b6,
0x115a668450da0020143c0b94f41801886109e0993d8001801045d02b000bdcba2b45f8ad97f2aebd6f391487131601cc695a31862c0012c55c4a1d5a7b04007c6d09c1361e00086d04c761ac8e60001047b800c657ad69ad85b48093d1c631600096128254eacec0541669a0518002584a16c2da254144730351ccb88ec0002de9b409365068265b714d626dbc000982da99c09365068261b714b61cdb4000982d696014369182ec9b9032120040730355c42644c0346dc9600017413183d320286d2305d9372064240081d810c2145236b024d940017413183c4a2585ea6785d1e700132cba63294eb48cea253220a5190005f8a40a70752c621ccea67574aed320286d2c3447b6b6142edb91630a4db8720d86da4449436c000bdcba0994a221ccea672825a87f26411edacecb0a4282ec3186851e760093650ca15c150b75c44a445879406dc9b68000eabf0a4a3210e675339412d43f9a008f6d67658521417618c22a8f1dc760093650ca15c1509514eb90f387a5c453846044426dc9b780029c1d5ea94c2908949d99e1ba23db5800996264baa1414eb90f3a06616000a614e290f61099362ba001452ae79e848063621741d44f0fd1d24540028a5a4aba539c400ec00fd15a31862c0028a254eac989c426200070363420718c58260027bc000dc1ee1b400632524b4d6eada098808fb9353509a051800258b756d128254144f78072b46300012c2504a8913ab38c018c497138a6bc4614e6de1c4a320424a22c94b6d0cc34d0117c1d86c9b63720004181690429e24c378e214ca14180cb1684e82018a26c6082190c0282bc3f36b0ae7b0a112b6e2049b28350ac38971372000a294ca921305d569aaf05a414c180c6c41846689e1d413c7491505629942811000a295badb0e8bdd7f3ce30429d721e74961cc34045000a28a73cf26c031b106013c3f4158a013e0c453285022001450745ee8996cafc79c44021033,
0x15acb656dae02509c02a1014d05d80012c5b2b6c9512809636c6d8f70018c82812b4ba03c0232847a8f1380240d8779b50390017a94c00846201801a093f2564ac1a60045c96b000c1cad4162bc8da86c06809462a2143a860018381610541229942b6466435ceb0005fa1d180223392971508d86da814e49055c41b84808711edad501286d88dc000992e24290da090a4db8850286d2a3d2e8fe6e49b4720d86da4449436c0005d04cafc5b0764190900209b5320002ec5d307ad71207641926d4c80380800b0005db19acf17c17053ae43cebb1c4aea6e6299428311400017e14c0e8885658a650a0c4502276580017e2f90e8885650a75c879d75b8870eba5b98002981d10fac732645ca98526dc002681731329740300355a124219414b60201903a17edac0e8355c404c1a36e001328b990412a5a80111f1040bc6f80607a97401a5b16200307104568ad95782c28203404a31514a2143a860018380490525c394ed31025cbc9cc3b22d45054784b6e4149b70126ca2fc1187e6d6002682d29945d56100c6c4bb976b731fa3a48a8000e929d1414f58229d721e72ba0ad3d0380600b02e01e14ca1491800bd4a2d572fc5fcbdc3a4a6580610c6000012ad17e07557626c3c1d80004385102003e844cd0d60021b558b590018c8952025b414149aae5a6ae82102003e2704d8ed6b2760000260018c8952020a0b4c25ab112e000cc0fc15a6690888a002014768b90018c95a2ae56cb4d4992a09880d580db146c1c7b800c64ad96d12b55c03d1a20c46682c000e001237a2028e01e0106f2ca16a30c6831a0017a945a90524a342403932c6550519f4200118d08403c1ec18000bd4bf17f28b29a1c53d0a75c879cae8360e61a022a7a000bdcba2b45f8ad97f2aebd662c063623161d4158371d413c5009f062298c603650a044002f72e8ad17e2b65fcabaf5bce4f4894650294640015a2fc2981d4c613416625ccc0fc,
0x12a4a2405800c1c40ceea8b5a41410112760e9ec981210004b1570095a41458002003e1083806f4e0d64006325b68096a2d65c0b64282fe00c7e4ac9580004188239420e560d332100c00d04907001838162bc04e408ecafc14ca14920830b2174112f80040850f0030382c450817000b497b2db514ad8b924a0e8bfd132af5f425c0025a1366687d8270163c000a780fa224a488a000b496daaf56c0b5452035f00d42b2e2024375b28005b6249261755ee894528291008c8002fc44c8903aaf04a28517880c6c43307e8a013e0c5782cf51e7108802903c1d4158af6e4848002910e2bf15729256ca2a65af6050da54383a148dacdb0126ca1942b84f0c2dc97126d4ce960000712ecab914adb130bc4638a31cc00436aef00009898aae000a471929256ca2969ad85b4bc0ad8bc5b40014892c5b0b689504d5de32814963000ad17e2900eab9c6e0b90f0b68000015421801880504c4c55706109e2e815800c64a49453ce56cab97e2fe5eea41148715ca01801aad09210ca0a5b16200307173568ad8822af5b801c390a218a2445e0002584a96d1285b01356d0432188240060e524ad882ac500e7f8868541662d8630a3000a416c2da25414550ac654e1201ca303da090680b501eca15024d0dc0290800406c248420a75c879cc802c498000a73ce7a8f4d480241a030d62a90000a414780601036d5022a3aea69352651a2820d819c0f84a84614f0bc6a1849702d0034048884d20290800406c2355736f024d94d98f83549287300001ca1c40b706e4003070295661c4a6a8a5208a56c051250e38eb1d85765d5441ec0ae13c30b72024d941a8565c400038a292ea2616da8714c1e4e1a8503c2500895d000acd5aaae5eebed7e14f302034049812a25400060e05877081a864704f80521001e0105a8c31a48c4001041ff1794c291bd48980090344c000270505c1245dca6638240d330012f436c0025d0018c8282d4,
0x10013384994b296db4003f61264a09436c000fd44c97f2fedb0004cc12afd0d91b26d8002660933626c5b60007e824c4788f6d6001f989917e2fdb5800994fc84a87e0fcdac004ca1262905236b000fc849b1168edc8004d860a508a1372000c126cb10688dc8004d66061f03e372000c0a6bae4684dc8004d460223046372000c026a8570aedc8004d25fe76cedb72000bfa6984b096dc8004d05fa3f87f372000bf268abf674dc8004ce5f622c45b72000bea67a8557edc8004cc5f23b076372000be2668bb176dc8004ca5ee2bc57b72000bda6580c018d880022243c881132244500a0143694da000bb1722d45b0ba17014e29d721e7000518a7148294530090126ca00049098128298532850001d03806e46a01cff18e1543551a8010da5dc5b0c6000a2f192af5a722cff2da098ecd8726b17e0d1b70355c40a1b4a8f5843f9b916a024d943f36b4da99d2c307000bf265291208b48fb8a75c879c4a27a0700c01605c03c002f52fe516ad57e0713366386a8974b426c4e0893360040297713a7dceba8061c3388230d0001805f0940c23bc65ac114eb90f39391681cd279af08a0440063255ea495baf7602c157f29156abf14a29894eb4c3a06f61e708d59d80007f4130011461b40063256ea6169ae15b4131d930e3fa28977800258add48ad85b413586af06568585328551448c002af524bdd45ab55f929985a8d0345109b08414eb90f389403c1cc340450560017e2f794ca495a8715148c49601551441c018400042c58480905ea8800173c1cabd58ab357aad949b0a01a4fccb9a41342e01080055e779c32b65260a584a0969a019490df1882a00060e55ee1d510286d208c5236b36c049b28355c49b588aa20005d9690982e4fed842c21fcdc90a2d8000bf16909960e299429e90b0002563d40e8bf54602003e1083806f67c00183a5d6b202c0060e20677545ad20a0808e88014f01f4e8a8c4ba0800f908,
0x11667657902c03c0e0181db06a8d5780fe06898d4c35e06e41067310256299710814ba300170360005d495deb452b81a79b55dccac0934468ad1da41f00989750481004e3dc070002ea5c0959dcbd48a186aae61abbc000005238c96c2da09ad3453a8f2d49613384a456298522d8000bf148cca2085d1368a61ba8ac168001249316c9753b22a86a8e60022f4ec800000a2f192915a6b689504c912b60e31c62b6244d38260004b148ad32552256c04b3b2765368002e05d8b90992e879dd89e700053719228256d21d81e700052f19228256d1dd79e70008a319149256d15d71e70008a319147256d11d69e70008a31904d40653494a27686eb0f38004518c90192929a895a13ab3ce000a5e322528a1a03aa3ce00094e324505259fba93ce00094e3245051d9dba83ce00093e324505259d3a73ce00093e3245051d9c3a63ce0011463228e495993a53ce0011463240651c91a255eabd4f38002e98c926228182305d9372000260bbaf45e8ec80024d2ee42484bb200092cbbaf35e6ec8002492eecb1ccbb2000260baa4d5e4bc9d90004925d5772ee6e60003a14f44ebb576b73000894a7b2b71edcc0022329ebb176373000884a7aeb5d6dcc0021f29ec99c73730001d0a6a2564ae35b98004465359238c6e60011094d646e2db980043e53590b8a6e60003a223296ba9753730001d1109495d2ba5b98000e887ca3b1b6d0dc400401132c4db3b71000256004d82564adb88009b024d16a2d6e2002000935c4d99b80007fe2649512a6e00004acd67fc8b116370001358499b3366dc0003fe126b8570b6f000ff44c94f29edbc000959a8ff0a714e6de0026a09329a535b78007f824c829055c4001fd0990ca1957100012b34c1a8355c40004abfb3d87b1710007f624e698520a4db8003f813214428b6e00025668834068db8000957f28ad15b6e00024dfccd11b0361b68007ee264a614c6da002670957ec4a494b6d,
0x11ee002f52bc5a6b8545ada5b04a9d83491fc360168310c0000499750e28a56cb1e21ca35a68a25b40006c8011662f4005ea516b68953b0094b607b8285d827d652ed6560482e02c03cd1da40601664d018a3557621c010271ee02029a972e6914baa5d0018c96aaf95ae024eeafc0501b895af90241149d0680e6044060a42722d18822d00024d5e2980dea900329425c071a906723a1c5692a8592a443334e63cd257c80f0081fc5a8c31a4448d180001277413ab0564ad443a6b10e8acf6000516254b8a1c14e1d1520002ecaf14c1742d45b200a0d0428350f00310e5740880c0fc9acf600204e3dc041a322412853a8f0268ac5322d620d4c198c84ba1805f0944b099d6c2636a88708caae0164b5af235050bb1932eb5dacac0012b3ba1d15aafc9a41c0a7b6014ea3c09a2b4b099d5211443609c7b80b25a4ac532d85ee8b5880b4274000959dd56abf12306f29eb6d262bc6a80183391d0922a43b8020101888380341214c138f7180d500012b3baad57e0700de8a55bb5e42408506a1e00621c010271ee020299e2110ba00880c0fc9acf60a751e04d15a584ce29916b106a60cc6414837a974602d84c6000959dd56abf03806f452add5eb545da168268285d8c9975b2b024d11a2b47690d4d8812b69eab97b8fe06876c1a8a62682ccecae205c0cc642f210297407000256af4ee9754c6330b18a5076bc131a35208338002bd5c0b617e3050e08a5a9806006824339e10922a4468880f6008138f759ea3c04053346448420120b832c1601e0700c00012b3baadd7e2fe56a1c5a7a355e098c6603b33676c1a934166765790fe0684106730d5f8c40958a65c420417033190d40298271ee974070005225d495a8b2e0771902ed0b41358812b14cb884082e050bb1932eb024d11a2b4706c0dda7833190974070002ea4ad5edeb5f803404aab5f8a19901a60045c8311070068240060e0587715e3500241704a134,
0x12544a269a8b9965d57500f008618d00cc1e850d5a9ae320a14a58c22d6750be95e024c945d9b1050bb17505c058158290a606a76d4597452e0a40f09f1400c51881a0d80015e29860a26038a285f8bb40333e13ac04570d60e4288009ef0bc41436b4e000d4805210008d01a380b0e25195b1ae320a14a58661a6ad0be95e1766c4011720c441c0192e4620683602f5448b83a82b0e60489ca824c403052000578a61828714512b0a3148126b68a72275d404975324000518a407429c88d760285d8bb5958004501d10f22029ea5c140ea09e27c500315da0a5958120b80b00f0380609e8052100088c40d06c000a6038a285f8bf9458876a00098206220e00c9701c2e4a5cb986911e914ba8462504d059a5d180a2c052100088c40d06c63c298002bc5305d44c071452251608230ec5ec5787e14c290000714525d44c4ca41a29c7cb132a6874a11112fe390a62376924b80e17246206836000578a61829742e8ab83084f6a867567860062b0560301020074f60120b80b00f0380609e8ed83546aaec09a2b1fc0d0ba3102568340616a14ebd12c26743802908004462299a90002e8af0825ea530261a481208a4e8340730224e45a000578a6182af70de5d0550d51cc000008bd178d243084f2e8300080ce6e81d43b13a0241701601e0700c13d00a420010002bc2097a8048985f8bf982ab456cab96992a5b08a438b545e82fd0688510cc45710002e8af14c0936a42a86a8236227bc2f1050022f45e0f750ed380000e14c144728000e2a2ef52295b0af04a12a2eaa2d2ea8b0018c81692b608018248a90004188210271e96c030030ce3502484328296c58800c1cad15b10455ec042010700674cd61411723b5588d504c00095632c1c12d5a2b6208b856997401e010aa96c48c5e02f1051e850c2a8962e8c051186911ec1112046250920d48f85c2760130236220009512c2eaa2ef504b126d38e99ac5623645e8b3,
0x19a45d49781212acac5baea000894a63d71e484d862e0452000a714c600c08388553b87306e9e721439ca78551188a50323546c3c82c07a3204bc00225296ba89d8ba17e944bd8001328a438ca756a4ed838bf5b00004cafc32003c021863403d0a1ab565a308b59d42fa5785d9b14d2a341b89e0561cc060a414c0d4ed8300708d51b0f262c330c800044a52c4c12f0b6278978730f4a881d31168c04c6c01d0a476c180380200dc1f08f07e4a053af44b099d8f03b5d46d8530341fc0c51aa363acc58002252962625699004c760fb8011cc001a034707633002b4d59e0b42b26d0b01e8970100481b80c11a4200101bb305e896133b144567b03f1b21765f0af12950a494c81161de0e0ed83514c290060110e60011294b1301bd8b048072c59a519541467d080040017a94928b00a060008e6000d0002b4d05a1581313168eb3c3b09e04629c0c231014840020372c00011294b2ec5a8b62917f0fe9f9bf57eea494533014c52d429ae3200d4ed830070000a5caa1301c5968011cc0156d0000acd0016826262d1d6787613cb095f8580f429d7a0184620290800451a0dc8b0ef07076c1a9b21765f0af12950a494c82584ce9ac3f22b3d82985200c0221cc002252962614806f62803015a350b0290530341fc001e73d40e92984c2fd25e0290800442c3f5348376603a8661d6000895118f23b87306e8a71ce53c2a88c4528187933c25ecf4853620e6579aa32d68ed000581006e76c1803846a8d8eb0004513451294b0dd2b57534162853ca98009aa264b98556140401d31107c23c1f9280e8b880e85214ebd12c2675d46d84b05506e2781580c148750be8bb3622981a8009a28954887179cf40951289a60204c36268c04c6c01d0a40f84792e0200fc940a75e8961339b614c945750af2f6858052100080dc1a80045134512a910e24a8944d3012d50008e600ad34168d80ac149a700001c2990a035001346f5291,
0x101ca1d1a81108a030522f75e43c986012656c0d753253d40011297559a004b99330d223d7bb0c5e43c8028bc12201d9c332024cad81aea59a098ec00001cb319282342c7a8002252ea4a11409601e554b633345493c2b94d468c641206e0304690800412c0dc4f02b3a85f5000bb362458279db0a41591a9ea0221a0060a45eec31790f2000894ba9496068740702342cb356623664a7a98180044a5d56d30c13ca341b8cc076b348b06a0ec08d0b1ea000894baada452c0d1a81e058044340122a63f86c32b5d4c94f500c1482987922b05a001129755b2b3409344656d14058535d40011294c4504ad66012676cad9f80b0201057500044a5311412946c004730bd5b4098ec0000018c969ada5b04a89421d46a078160110d0048a98fe068cad753250181f8533111e4001128747e48591a81e0b8044228000e8bf17b9472a63e0d49bf00e90d118693642ec23a0140a2483200c584098ec18f2f0004f780000a8b1720505365b4b3048072a996422f0481b8581544b89383ca8525211888b4d5eed200705e29c15c2220725e54c1d9d95e4330b182e256c402d0e34620dcc20e105476c1aa256560a5190fe068298720f2000894ba8753d40800fb420840cc700700de3c4058100820011294d450a65709292a601d2218f2f0c0d120013de00036800c64b616d04c254b756b928222d2d8b8480728c0f68241606e40780465044566800bd402149a9425e0916623b16055000006010a4d4a0db2228c41b8e30b4c411698402424c238bb362cad0187950a52d7500044a1d4498e44282bd2886326ca341b8840f67a9030120b80b0771905d4cac7200044a26479055656230ee1cc29e1f161aa325437497a350b23c992a060008944c8741c8875529422a629c7c9eb5728c4052100080dd0b17b4a2c4c8897f1c85308500044a2643897425e460e515314ec48329112fe390a612f096428000995fc8188c93c0ca37400099,
0x144a24cc28ac51a458279db0a4074bc9000263600100805ea18200745c40181e83c12c41c0185b13c0ad1a8e40221a0060a45440401b83a14ebd07908510cc45669b61fc61400225126524cba3503c0b00886802454d95aea64a390060a400089449afc30a8d40f02c0221a0091531fc36009b4658ac280e0b10740f8478745c40fc940a75e83c842886622b34db32b5d4c947200c1480011289356c5e4b18fe06812995a164d67b053af41e465c4c099456b34002252502546616e2ce0587f83c00c6144508e4d03d4b783e3642ec23a013a8754f293300e571239794c2ae14d8505c88b07419a1565382b84440e4bc1babb0020146d83b1981a88b0e105476c1aa5d2429ec0000b0ec278da00204a878018920c8030b518c0107a8049631fc0d195a16074c041919e0268ac0e9ec000894940952e665c0b197348400001de568ad9488293d44fcf188250c018018f52de55d3a000c1cad882293058ae55d8273349a02a1020763304700112e6607e19a3329a4970ad00a52445220000c10602090d4459628102586d000225250ad15b10533c100c5074256c402d0e346261053af44b099c2522b4127dccf1631fccad0e91906a7681a0a61c8c94790c159ad20f980b0200dc002252508a0da0013de770a68051ac2759f33a00c0f41e09620e00c8c85203ad18098d81fc0781603e11e16c4f02b46a39008868018a881d31107e4a053af44b099cdb0263b0000cf0a414c3c8f52cc0246d195aea182b340581006e00112928450530f98d42ac3305f23503c0b009a090200dcb519e43ab988c8353b429c84898132b3535a164643f81a22b3d80011292849a4a8a48953d49ad0b22b3d829d7a16a14c2900615344acac2e2001263f84b1071500f003003474614dc2f500e0016633866402c080374b099c792cd0008949422829851cda0400e8b88f9808368a5053af44b099d669b614c0d07900044ae55c338d9a22599d896,
0x134801801a0960802c1908223e074f603d07813809a2b0004ac148952e667853af4074214431600005d15728a130fcccbaf417e29c1d08510cc44db00055c5d04998550c14cd28883c40194a90c0922a43b800256a495b8273080800f9402443ec4e09b0f00045e8266b20031928a56ab61d52d30a0550079b92a8000700de6d64180300320c6000060e2080b0811d72f20180181c23c0f41e0ff41c0015a10404e0b0811d92de0180181c1629084111f07a0f027000568ad94982926801c980541663d8ba9332e6000960095b04a96aad70a23c8599344ba003192b45b04ac722ed6208b58f235576a907f0d805a00004a98578260baab4126b64660281fa4547487522c2e89dac0014840021db06a0303f2bb1fc0d053311000abaf50091305d55a3f213c03d1ea3c0003806f37012cd25aab220fe000820273ba260ba29806e5bc7a806006258660920c803136a091565382b84440e4bcc20e105476c1aa250528c80109e0107a80481006e04c0e9ec14ebd12c26759a129159631fc0d0531851e4cac7200044a458010082002b0099e327e384151db06a89414a3250c0401b89e104074f60a75e896133acd09458c7f034656391158a630a3c8002252062585d8474028147082a3b60d43580f650029080043e42b104a250528c8d903e2dc59c0b0091fe0084f0080200dc2701314ebd12c26759a128b18fe12c5605403c656391158a630a3c8002255143fc660ab2e26f12d803020ab42181d3d85382b84440e4bc1b9841c20a8ed83544a0a5190a75e896133acd09458c7f034656391158a630a3c80022505a278858ce5728c4972f80ec2783511658a8d9928cc41216d513010200dc0981d07429d7a2584ceb3535a164567b0531851e4001128741c803cdd1a15706c1282e43668d18ca336300903701822c13ced85203a5e453af41e42144331159a6d88d2100080dc4f02b46a0442281265665d753251c803052000,
0x112aab8379713ee29d7a05103a2604ca2b328610f6000256254ba09204eadcf98a74b099d3186220e00d0480d01217c4d0b843805c10802608b3d7a00805ea88298002562604a97255e794800ac51a1ec098d81fc9e83f80d01217c4d0b802e08409045196ab8180680e60ad1a9231746d0060a414ebd10308510c08c6a98e4bac44db0026083643680805ea882999e0004ac3a2fe5b424cea2f90d223c5d9b108c4a11887f394a908a1a600406c31107006825a80536083201982e5c4974071850004ac3a2da126ab8cf1145828d46b83b436390168d86a014d820c80660b97118514c818cf1b40683f92e8d90da00095ada55c1d17e9ca52eb1d75812688d15a3b4801614c0012b0e88a0da11458286c7231e6a014d820c80660b97118514cad51a9260d41d89098d4ba3000012b5b4ab83a0945fe8a4cf284402d7ceab566045b8b3a4e6c2865abb053c073c0696f2f2825431b4004c10589ea0126f4a403b1ae644b69660900e4e71cd3ba090370b020cca0978e1014840020361247a0090950ba2dc2c87a0b08d55a8762429ec0019e320819288f32c25fcb114c1f2c4cf804c4ba3040585321279c851ca0ca00095974132ad8dc806006824411e327e0f41e0ff1580098200b0a64789a000256ad9572b4526a44ee9b40aa20c492fa1aa6395e00c4c0185571241ce53c9e92a3ce428408a645ac401a9db46a35c1d94837a5050485360897460000256bf57faf656c5c83a2f85f4c1114aaf33c644f50093fa79835126024254651bd2900ec6b8b70b28183d0583208d431a1227c46d5a876182af49098d01894440a5d01614cda0002560a4eeaae32e1815b9105ce3f8609da1c87848904a14e961338674b6234442e833c8ad571a42426352eacf5e80450900c0fc65c9f11b068298c2a630c441c01a090a6095a60002560a4eeaae1306d1780fe0681d43b11646abc57a0c12320d4531850018c8ba2ae5a6260372db,
0x1072738e69dd0482c0833281766c81f16e2cea149483f3c073c068092de5e54318b4129a4052100080683580204a87801832268048a982c03c0e03d95d03a7b0181db06a8d44c0134563f81a0114242640607e074298c2818036001571742e664d421fb2e685cbea023f85d50c1ae408002f50080e28a494a950a2a5d582b25f2beca793f00c00c190823c64fc1e83c1fe2b00002a2e6ad15b104526a44139dd3160a07504f13e2801887505645972acf51e848062f6000aba65afc56cbf945071524574401163180015a2fc0ea2604c18b0181f81d013456074f61db06a7187f03414c6140c01b000ab8ba17351626443a310fe4510db50004188838034120c8f8aa5626950bfa5529864c288000545cc4c81806e0080d934132100838036924b81927212c010c31a04d20611aa7a33ab3d47828648c859187558062ced835018200ae87e07404d1581d3d8298c299022c001571742e6a2d49afc38cac05110e5743545521d0c00c4140fd58eb2c3a91655c690c819d59ea3c15a3502265ca998c01800157174516a4d7e4cb568ad8a615d02457434073000ab8a614679e65c0780430c6807a14349a4954292907e780e78c22d6a64be0bb3640f8b716701a024b7979412a18011344d20604c051036074f60134568d53d19d0160c814324642c8c3aac006c3f81a1db06a0303f03a1004580009555c5d0b9a8b058770a689904007d5801d3d8664e334d0e01bc78a1d0c23bc3d9db06a390600134561805f0841fc0d00009555c5cd45a9329a1bd69a29522060032864728e01b80208041c01b493d402546a7247cb140828e0484690800462a1201cb196305100c0001300a8ba2b65697a945a92130a343fa121082f8300e40261ec091535e09808b0fe068574340110185a853af4130264fba090703bc308c123276c1a9a42426352e851456ab8f9985004c100585303665c0012b12aab8ba1dd40203008a120fc5810e000,
0x1254b6428818224784338ca0b0a18b781807635c351261d65f91a92709a18883803412008c201c2dc8c40521000806868800054bf4b82ff4901d1803026088a54502c52062d32a486ba9856f9382403e9352466b4cd5b19372e05a0068092265e4038000e47986289129062d188e1196264600884d22352d803412029080040343440060e2e092180302452a281629029e0a55b86f5b2b6d701022de998bd25f36a458e080700031c5b0c62de003191704917a882299520a48a62d95b6b80951dc0a062c038001c01c8e01ff206004bd1760018c94cadb5c04a8283b22de96c01a090ce474650580ee1742ca352de003072fd5fe1d1803026080b14c94f04e6108a1a620e00d04b5009a49c0060e600c098202c53253c138712de38c9385546a574002fd5fe1d180302608a654814e2dc0484a8b70b21e8c8858000bf57fa9029c1bcaea3524e1342c85d000bfc3a30456caf4a78184b68243391d0ee174151db06a0080d95d04a87801ad730226031a1250a4a4e39640148400209043858c2522b46a060fb8a630a29d479934b099cc800055c5d17e16758ca9c240394607b4120d016a03c02328540344005ea52002147964110650f608d4b6174151db06a034048fa240c7da89793f08849c0505c88b0b22654d41b82522b3965382b84426eb549f8034121c48e00a4200104821c0018384a9710581d4a7829564574031895fe00083104200e409f9e63fa9740063256eb6c958995c86c0ce1aa4944807d00d01244c46a5b2f2821161644ca1ac07b28014840021f212001904a864021c48e2452ea860d728525271d27290024170160380503a84f8a00624580102543c00c0d9845421288800100ab3c6b09d3040a40f0ed1720896b8cf1960c06684f3880ad0900c2ba1f9359ec3b60d50e2e8456298c28a751e64d2c267320001571745f81c40c13f0503f48a8e922c87497aba560ab9a69100ea690059c40565b4b3048,
0x121a40400a7c36a068689164bc00027170490a608214c5b2771482e00a1244b904d24e15400300604c115e94c0e20ddbaafe0d49fc2e9d54fa8653f1622983acf59740767a4651a3224155800000ec5ed1a9961fe690b3a064a23ccb097f1ce53c9e92a0088c40d06c0781dcd11bb18202c849e721464c1b85b39e008311586a0070b902515062c002ae2e8e387fabc33e8d4920920b0644002fd5ec1d145a9029a3fc2c8e128a378078b51863491a92412467c438ff1580017eaff5ec1d17c300604a2c7000971a77413ab6564a44d215f35a1551a996000bf57f8745f0c01812b6562530cf81212a1745b8590f4160002fd5fead8a606f32c0186f8c41500008310470e2580300325837c620a804ad403f89640c3ccb097f2c45307394f1f2c4c6080b03806c849e712064c531850683f8b38361a2068ca9cf000ab8ba299316174e30eb3481a89301212a2dc2c87a0b08d4e5800c64bf57f8745f0be980304452a64a629157a2591f0964e40903719f3160e48d21000800145a99bd46542419632a828001b887662cdc9a638c62d9613d2543acd206a24c8191a863424944e59612fe588a60e729e3e58998404a87801a310148400201a0d63040581c036424f390a326298c28341fc59c002ae2e8a28e781253a1354f29f1c649c002f85f4c018229957a1c4e59a6132003192fd0e8be17d304452a6548abd5c0add6d9c6024254268b70b21e82c0e32fc8d4f58005fabfc3a304532af65a9a42285bda801c0000a8162995786101001f2d297d0a9d2308d640c000076690006325fa1d17c2fa6088a54ca915b64a9702bd34c048499ad09a80d1407a51838c93a351ae0017e8745f0be98229957b2b0d20e04cc36c008180005e93e000c64a6548adb254b8248ad930841c01a09038698012d60000a81646d5785bc819c100e2d8630012f436cff000c64b6c952e05b2141d99282dc01cad8723cc314489480004b148adb,
0x10d862c6080b03806c849e721464c531850683f8b380055c5d05aa1f30e03cfa2ce552b505aaaa4ea4e1702350b0328618d206e0017eaff0e8c01810e0012531c8b933ba09d5a0de1c28d42a95d000bf57f874600c08a629029c30d1aa2926e160650005fa1d1802b457253c5a80f16a30c000e01bcda01b80f1c22d4618d22e40150d00c27c46c1b8062e85280003b1ae264351261d65f82686220e008128960ee96c0192e32c0484a8b70b21e82c18040c944e78041f2c4d1a8f31fe3040581c036424f390a326298c28341fc59d1881a0d862c002ae2e84088d1c0206004bd0db00e0003916e0840800f80b42a749951b82d2003071015b2b6c9505057ab82480376ea6903180407a018ba2fe0d49fc2e8774b6818eaa7d4329f8759eb0767a4650876a0008128960c441c0192e06e3e58995f35a584bf9c3450588a605512473c920e729e4f4953000008c40d06c3161d8bda5118202c0e01b21279c8519314c6141a0fe2ce001571742041c47f9c35a4aa164a910e28a0b114c0aa39ca793d2548d4cb0774b6008128962364f91cae300c00c9701c0365d0c02064a23ccf3a37326298c28341fc59d7d8de0481b138a3e316468991cf000ab8ba1021be384a28de01e2d4618d21fe3842ca35248248002fd5febd83a28b1c0024a69801bc5147085940c8d49209201e0105a8c31a43fd288a630a0d07f167100458e7a3106c688c580055c5d0810ff2e8984ba21f30e03c022383e45a4b900543403128a260b63acbf04d2940011881a0d862c1d8d71321a8932df2704807d00d0124f8e791b226234c000204a2a03b9960242545b85940c1e82c2351e60dc7394f27a4a87cb1333e2a46080b03806c849e721464c531850683f8b380055c5d0810ff298688039300e479862891290000960095b2b6c95051294004a52b31b60002102003e854e91726b8d64006322e09214c104298b656d92a3b8a41702975bc80828174,
0x125c0700d88c55c76c1a8a61c822cda0e60000389803a5ee1f17908116a001570090e814461b5e46ad3cda0000e8bf095ab75fcad4ee88c5486100db041900cc172e246aa1cda19e1e40000703a17ec443488f08c4a0c280055c0243a0511261f0c202512c00c9701c036330de8c80660b971007000b3d7a13026a6a02f1053b2bc85a8c5122520002ae01226028ad90742986c02d1022d41d07c1ae8d4618341fc001570090e8bf4458283ac45474875246030520a60a23945a916076001570940df2b56c07c1bc5146397606e34886901002014f20aa0148400204157a850eca7001c648bf9c82984f0329656262986c02d0682d4002ae013344282d9074029080040829c0070813245fce414c1ca1449e0652cac4c4912415e8502a88b118770e614f0f8b0d5192a1ba2d41d00055c0243a2fd0e230c3da8d2b60c0ed8520ac0499db3f680a1c7b8413b04c43c0bc002014768b91fe22c7900059ebd06186911e118940236220b46c0a60683f85a80055c0243a2fd0e22601d1db0a41587b8300f6a340d0d126c384910bc002ac46c8bd046614cb8450561d41101c0360e9888cf018290002ae0e253849ad8254141010ff2100800f9991f8660038002b631448800c644a828202910ec1488e150e6d05a9ca000ab83a2fd0e2260958c3002014911401947a41d8ed1720800f8421e40003488f08c4a03806f1e28740592d63c72943a9764cbac11b1114c30c1a0fe16a001570090e8bf43894f1162c8568876a0008128960361888380325c1349394258857cd68ec57c70d1408b6723757f00100a7905500a42001020a700164b4409922fe720a60e50a24f0329656264ec5f8b5000ab80487129e264619e41549c0eaa7d2c25fd0ca7e2c45303527f0ba3acf58f9626004028b215a745800000ec5ec1d9e91941551a9963c4220a28de1c239ca793d254624fc11d0ce0088d93e50c0946f91a300819288f339e0111881a,
0x105c4ad8805a09a188ac8f721a3481ba3910e02d7bb0d438029080040ee46c1d8ae0ea11894a853024700102518806c3c9880e24b80805d05476c1a98c1004586188c14a278531d90f8bc90a0af16a001570095eeb76f5101198b68001110018c96c2da5ba4a96b92810e8400207f0144f8000098bc7743b86723a96c3b80020c4115aab704e1e40106220e00c970876a00700d9b709a1698822d2be11c5d9b13861e54294b118294c60c317ec444011613c001570095ee24c3e00f0081fc6f145110788fa2ce552b509f84926e1102b94d30e87d552753f096c3b85d05476c290560f83c8000e459ebd04a0ee0d223c2312805a36011b1116a4e0282e4366008311070064b9a801c0366dc2685a6208b4530341fc2305289e000ab8048985fa30c7702c4640003a94914a298a685708884c1a0fe052894401160001d44c14e2902302b8444262005282c1dc534530341fcbc08b0000ea261130750503f48a8e90ea458002ae45129c45878172761a1aba0ac148eda7a51a21011b11002015a725d1860000713606c65c15875050bb0a982c03ca5c4f8315942ecd891663c03052235118764ed2bf11633c5a80055c0243a09e4f40d89b02b0ea0a1761160182900905c52ea1c4f8a00620b00f03806076c290565ee1f06189e5e4640458b546a330002ae0121d16c0cf4f40d8ed83514cc4583a1232e1700f02b17433c1180c584afc458b5000ab8048740e2b484f0360240e0181db06a2998889e3202d4570285d81701601e52e27c50031116458002ae0121d038bf245033c140fd22a3a43a923018b088b03a57e1f061af7118bc8c808b16a001570090e8b60378cc32a8489c8b46208b41b1972a6044060a4000ab83a2fc0de24c460bc1ee02908004082004768b904007c210700de8752eb591b21b4002ae0121416c2d35b41f006123174b08001759a01bd14ad2074d4d8812b05c0cc6419b014840022fc6a00944b003,
0x114c29040833186000072632de0950f00303806cca9144621fc3b8b51fe0304b00055cbd8a61462228757b9d95e43741187e14c291899654cc0147e81f2de06c12a1e0060408a359186000989954621dc3fa5d01c2d4002ae994774280ff0405a52fa153a40010229957a7ea480fd00e380e09c03fe00096299254ee061a0903806dcf8c3000ab97b14c28c7704b0e04621043ba6600a5a5a802512c00c0e01b5fc9c0070813245fce414c1ca1449e0652cac4c530a40183f45a80055cbd8a61463b84106181252eb1d658fe0f8cfda000e1eed40128960060700d8331c0374fd1954621dc208c305ab081a05616a9ac3f00c4567b0002ae5ec530a31dc2082547ea0d198145158002eb3295e8955c08a47b8b90f00040282604007c210700de3c4070b5000ab9699297541406eb106a60b5158fe0684ac170002eaaf44aa290e0b80662fc6a00700db0436abb85a9160988746c86d000ab8a61dc208b6169ada2e04a061a050dc655189fb4b831cfe0000117a9d63ae7664a44f21d1b21b57e0b5082001572bd5b0b4d6d5eb12065c4011608a18c002ae5ec1d43e197100458228630f8278002ae0121dc8d87750c070010251be06c8e86719863061a1415e2d44011613c001570095ee1f04e9770e40800f8da21001cc797837e6a47c22c5c81409c1201f4c9d6d85e29c15c221372e05a0068092262352d9790046dc3c80303806c9618c1862008b05d05476c1a8a61182944f00100ad35ac8e6000038209d95ee1f17921415ec80688b50d60684807f1ba001570095ee408661ac4bc6d5770015420156d00001633d7b82e256c402d04d0c441d86a1c0762b83aa2600c3302f14e0ae1109b9702d0034048772262352d979236008128960361e40192e0206306188022c174151db06a298460a513c654052100087643e2f24282bc5a80055c0257b902bd4374d59c232a3dc868005b0b6970dea5164a94812919e6ace1195,
0x10068240e01b04a2584c05d05476c1a8a662208c1315a2ce230c80a5000ab8950505f81d4259271ee018fa82003e274bb8722105483891c3021f14292908c891220663be57c238bb3641a511a4300e43c540c5122445ac8f7002015a6acf51e7657baf22ce0083c8034120704c05d05476c1a8a645ac402d04d30806c128961fa1dc4619014a0015712a0a0bf03aa912280199f0540e2470c087c50a4a4232d955e198ef95f08e2ecd90694f2ab01001f506500cc8fc34e765790020f200d0481c0360944b0980ba0a8ed83514cc44118263b0c18b388c320294002ae2547e97e07552212c943b1222500d395b04007c210700de3c4006320a0ad56c2910964a47b84d0b4c409588c46acfc058101986100d82512c3dced8350ae5382f1a837c4bd7222c1f06a92496d2cc1201c9ce39a7741206e1604180232818e28c7310f190045091951fa1dc622a13b2bdd790fe0682997102e1022d4198a8000ab8a312abd41447f99a412070e2a2a3aea70d819c1160ac6200204a2580d93412832c0902c03c0e01800055c519e72fc5fca4d6e3015bcc0ca60711ee8d44011603c2100006e522bf0a68c85c8b799b99a4120719a2800ae5382f1a837c4bc0113415c2f8668ef0f676c1a828648c859191646a078422a11fc0d1160f8354924b69660900e4e71cd3ba090370b020c01194036222450638a31cc43cecaf75e46d03e0f714c290408331fe030541840360944b0fd0ee2d4002ae5ec310641840360944b0c30000385a8fd0ee001573b81506550f0fd0ee4b0032921be3105400055ce1c4b0ff0182587e877000ab97b147772af48a01a0d88c4000085303f4fd1951203750e8230fc2997b9d9148bc9899654cc0147e81f6b262d2ea8321e001574ca772af4282991fe3999da8321e7657baf23681f07b8a6148030408b5066001572f628eee55e85112c0494bac75963f81a07c67ed00038541667645b0c6146bdd790f7,
0x1c1cb694501b10e0398f2871160ad1a8471262ecd88110bc414231281ba08d8893132a3f43b89808a110280331500b9710a64282bc6201b16a00157025054254ed8352a63f81a0c4088140002ae12a06d042650dc03c023283e40183891c5105e48988d4b66c0ce2e44583e0d524a2403e83e269190045091ca100a180101b0f200c721d955cbdd790cc14cb881721415e3118683336abb88b2632c06547e8775f8a605413b2426345a9f009897405a090a60944b00055c4ac280e621e104ecaf75c40b8198a85e4850578c416a260cb8360a000157146254110481840360944b06c0c00c45d2871160ad1a9141fc110ec10f1501046881a022850578c416a0015712abd6f38280981c22e43c1221780b46c00100a038130236222990a0af1880d05a80055c4a948baa0a13442202003e2e47d89c1361e00080504c4c4ca8fd0ee08d888a64282bc620341fc1105ab590160407f80055c518955ea0a087567a8f50e59cc806006222c6e9c40568d47b811424310989951fa1dc002ae2557a8282fc088a11362560900e50620b4dc090370d006e011941644906a47c22c5c81409c1201f4918bc05e29c15c221372e05a0008052445006e2cf51ebdcecaf22ce37c3e2692340083c8034120404c05d05476c1a8a645ac402d04d30806c128961fa230c80a52281dc002ae2557a8282fc0ea3dc888023469644c0f700201567a8f5b443c542f73b28b58805a09a5bc0d82512caac460a55e4640b380055c4a8282fc0ea76c940df50c0700d8251be448f0867000ab95a82952040c8d00d0122208988d4b600cbca0903806c12896000ab95b8295247688107c00e63cbc05e29c15c221372e05a0df9a91f08b053311046098ec10f150b90281382403e84621415e1f0528b5000ab8950750524a0259263b6444031f504007c4e9770e4bdd791082a4a2567a8f0e2470c087c50a4a423224488198ef95f08e2ecd906944690c01079,
0x108eced0e82305ab3d7a06a0ac1dc479285c46d84288617ec446c0fe2a611c498bb362030520523b61303706d00051c498500a09900987407c0fc0e8a75e8001fabf78025c0b516c130fe1fd1740ee0ac5d0d531c0952eb4401614c2280c1488d4238931766c42c895098000a38932561b4309d43681b827a35022114060a405425400147126bf8260c31fa3c8002cf5e80b4348460660b83688f250b88db08510c2fd88b1b0566c1282e43668d4088451b03f8a98471262ecd880c148130001471272b89506e004054018fd26002010817154354ce80700002cae1aa3382d8630a30c20a0750e919a1400987407c0fc53af422c0bd5126404a00265bf57ef004b816a2d82610f4a7966fe25712a0a25d0368610ee675678281d4c6c7482b46a044228cd0a0990098745c40f84783f25029d7a0bf10a2198882d0dc3607f15308e24c5d9b1018290db11600051c49cae2541402600d0122210882003e2704d8786b217c1091311a96c0111e05ea881297908041c01b1c67c2746b072144004368263b000026000c644a8282d9c1cb4cb9ab457aadd6d07758ac2812b46001838b9ab457aac559ab60a0b14870a26022746b0010da2c85682003e1083806f1e2094006320a0b6707173568b689484c6340580485f0424000104020e00c3a2e20100bc8730e1ac2756e0131b03f8a98a75e8214431b60b6a881282003e1083806f6b2779b503932a06d320bf6221050e861098674280d917a0ad1a8471262ecd881108a0305200028e24e5712a0a0b603704110e1788284625011143a3508e24c5d9b1022114060a409803811b110a2394001471264a8282d82ea140008bd17824403b38664098ec000676000a3e322541416c2d3450131778cf05cb890e8010dad380001b01c08d8881000024c950505b05d6f52da088559778000021b4130d4602550988c900402010aa214205c1001f0841c037a1d6b2094006322541416c2d3,
0x10b84c411b1106630c003040160b9711820182909b05150e0c0ed8520ac8d40a0fd0148400201a0d6bdd7904b0a000c01008042a885081704a000baadbc1ca2832a9764cbac0007445053c288403143f405210008068358e22742d18822d26c044060a45eebc8258002eab6c8328a05a1bc281c52e26f0979af0ae5349b0110182911a8500283f86c0070a8408569474829a40d06b1ca2d86308e1146952118304a42c008331860007e92e05cb8802826262c1005a090a208d888a60968ac001755b7839453f90b804822a9713e2801882c68003943990108078001755b61d17e2912521c42803115cc04c11db0a4158880e546a0442800300402010aa214205d650fe1b02ecd88141fa029080040341ac1280c14829825a2b0005d56de0e514fe48205146aa1d4b9b764c3889b2f75e412c001755b64194502d440411e785000c00d210c72ec208d288a2920f41e14715a2c80100804205c552770020143e8892762fd3802f5443c17f00e278194c917f390530b2b131ca144408250005d44c84b35a24c762be3245fd1a8ee0b86417905912a12c8caf70dc1404280028e114d68932c25fcf390a4a40945fa350c61152885912a8183e00028e5d042848072598b6a964ec3a1162e4502941532c80482c08332845e9716281d4805181f92950a4952623503c1700100804205c17aa22d429d7a2584ce9ac3f00c2a62304182508a800498fe0688acf60a60148400201a0d61b42826400051cba0980f8b7009a2b03a7b053af44b099d0e0a60b6a88128001245d30728b1301b58810419c4ac1704c08c4a5429254981b51a81e0b8ced0e9d95e411c072c201854c4608304a115000931fc0d0530500ca4f0001475b45d4370bb44e85cd90690005d44a86f452b50368d531c0952e800c64b4c95847356708ca80169a33c0d8470201050e8d917a0016d2d85a6b5d70ad52541304f1300825ccba8a3000b696c2d75aa4a894851,
0x100a09898b5906630c0001e1766c48800c1483f86c02d26c1440a0fd0148400201a0d60958f04c0ca1189402e5c41a44784701c08d8887c0005d438a8a0ac6a0df0754400000c85b5445c4de12f4121b9a6a69258b14970651c8038ecaf260214c4a0cb0241141601e1fc0d01c0303b60d45304b0ac094001750e22483e02003e1083806f1e20031904c5ba808948500ea5c4de12f2584b9629c545475c288290ae5382f20960214c4a0cb0241141601e1fc0d01c0303b60d45304b0ac094001750e22496e06e6022b818ac50f60c06684f050c9190b2322c2e815a4b018b080daa11080798200e0040201081705ea88ecaf20a61953d0361fc0d0ed83514c12c128002ea1c44914d0ac0482292d0580787f0340700c0ed83514c14025836020000ba871c1e14c1001f1b42704d8783b000402ab11e008d88b593de0000705e20a194208100a6000bae0f1261402800e610bd01902e5c4a1c2783806076c290560b8bdd7906b25a1d425a2e0d80680807c0005d56d86500c2088f8f54e683cb615538a6bc2b94d2ae888e81a13740dc020d251ac24658ef0c2144ed8520ac3f4ca87f01a0242f89a1700854e2815c86cc010e200616d1a8641061703280c148bdd7904b0dc02017aa204a000baadbc1c1f0ca939168c41168360241143981146a2301500c1480004c0935161c0a705c46a29408868000bdc3814905401d9fb3a0241142885c244314488bc0023c87e82d1b03f94586911e1189400569c11c0001a0d8140058236220b97106550e13c1c02a06076c290565eebc8258002eab6f070710dc501808cd050c9190b2322c16d510251c2a343d800c644ab0728b450f5a575ea0a1221d814d0b80800f88a19a0a0752c75d2458472686740482285106c3684e09b0f0004028263b0104cab5906630c001b40018c96dad35c2a2d144ae2941d14c85067401cad9561a8314488bc0020141301208a0e03d90c086c04aa02d,
0x146a0449b0810f00a80607e14cc44118263b00000084400a038258290005d42612a2500e84eb09012c68420be15c3f8ef36a0725dc3905634e5003e1db06a0082010700616ce980805ea89170285d84547492322c0e81a0250ca0800fa5e3580b895b100dc6541b01208a1cc08a351180a80607e0462982f0533b21701487804c760002f2096d64070440005d495128096a2c4087b6340580485f042a88801de6d40e4ca8361de334a0a0945c0946a04e000bf83794d44ea2c14ab40f84202200e102000ba92a25012d459ff0bc3e0d49bf00e0000718f2f0178a705735ea683e22c5c8a05041a137403c020f428693492a852521196caaf1845ad4c97c1766c834a795583f4ca8360241143981146a2301500c0fc08c5305c0f03b44e04b052000ba92a25012d459263fe204078042aa3d0a1a3b2d83f4ca800516a3d4adea0f88d43208304a0a41d0340ea0303f0a662208c258002eab48a78780c820c12851000bdd1414f0ea048228730224e45a23511812c150290005d57ba9860a5383700718a2440012c2544a0933b00ac244d38fc00e000a91ee0018c8951280a012d6c1fd0a64142f1ef3b2bc8258e6000038328002ea4a8940510884c0f785e20a1947e80100a1d5a7047046c440000e0ac0683606e0f8000ba8710524398d0ac2000340485f1342e010a715a03f59f00013ac046b07200c0f41e04e15c0a1760450581441481e13e28018916004100838030b615976b1045a12d8f0fe1b00b42207c4ba038518a20341b0370650100bd5105304a000ba87109a1d45730113a3581001f1b42704d878002014131d86b27bc0005b54414c188285d81141601e0a2b1c1b2ca1fc360168bb3620501291663c21c3285e20a11c070236221189407c0826542b0002ea1c54c86e56834d49a054b843021a4028cad8d729050a52cbe95e024114160842ac351808ae06232401008042a88298a102e0800f8fb13826c3c001,
0x14eca58b69660900e4e71cd3ba09058106650cc54005729c2acb89bc25eb140e96a4c44118812b0e8100298031fa029080040341ac01008042a88780a102e09453af44b099c0a26b0fc030089364567b08b1db06a0004c14e12aa290186f03601c870720004b095293248489d900e0fa224128dc03628c0828d082bbc870a25b4000070653b20a97904b08407c0017502814c018fd25c1009d0b46208b504b461282f8300751fc3601684c046c442312805cb883488f13a3583284203e110282022f82ecd8a0424aa14a5a350c820c1280c1480a40a0002ea24c1523504c0a8089360b812c1480c148000ba89329c0503f80d01217c4d0b832a05c108021c400c8582e5c48d40a0290100bd5112d04a0e800175126808a784421cc68052105fa2b08000d01217c4d0b8042068362715a0cf80000e0e42882100607a0f02709417c1803a8fe1b00b4260650f01189402e5c41a44781f0043880192e1fa8d4320830182901480805ea88968250005d449a0229ea601d08304a19046000130bdca407504c2998882308e7942581d55c0389e06504a000ba92b03e188838030b61342d08c4643f81a0020408d4148266204ac5334e00012c171ab384004980fd32a07c0280e0100bd510100820e8128002ea130950422722d0220002ea4a54c2e060a1bc1308c36e2940009805a1d41008c0966dc52a350521101305601c3801d0400a600c7e80a42001001008042a880801a0d62840b8250005d42612a51407ce99ac0020141001f0840cc3806f1e20031904c252ee55e2e10ac018c51f92b256000106532e502981208a1442d0b467ed00070ce208c40958a65c412c170002ea4a4a606f5c0110c50404c4008040215442840bb0115c2f8422a11fc0d0668ef0f631c519db06a0a192321646338823102560b8198e01fa02908004036038ecaf20461f8530a40180452584b0200d832a35100458148250005d4951295145341308c,
0x16140941f08f07e4a03a2e201c29d7a2584ce6d836a640280540009851603c2901d3b6c3c8f88200c3d539a0f156414aba223a0684dd00d01217c4d0b80423a17080208041c0185b0100bd5105729ac411696c2aa0dc020d251a3f4ceacf6168d41300c1481a04182503c2500a8fe1b004c08b5232a068a203e11e0fc940a75e8961339b60da9900a000130a2d4900e00c2088f8f54e683cb6155156414aba223a0684dd1060089bd8481d0a476ccd8fe1b004c0885c1fa6543f80d01217c4d0b80423a17080208041c0185b01e0f84783f2501d1710a75e8961339b614c0380402f5449900a025000260a70151fa029080040341ac0a80300402010aa214205c12800c1c5cd5eab1566a280780f008618d00f428695d69a3f1845ad8ead13ec0181e83c09c9a54687f01a2685c01601217c10900004100838030b647817aa204a003072bd562acd5a28b0221dc479285c41b53221c02296133a2b3d80500009829c2540702255a018248a922e2b98090c0f60482282c03c0e0181db06a10c188fe0688d41001b26c100298031fa029080040341ac010b101c085512640282840b8250320004c14e12aa28088ce208c4060acf58842d3216a2561d053af44b099c0a26b0fc03008a2b3d80004c09579ca655e2020de06c089360181f935a352c63f81a04a45629d7a2584ce13c668224c80500e9ec230064ed835000260a7095514adc0702b174324308281d427c5003119a13c8b00c0fc9ad158a75e8075809561080482282c03c3f81a03806076c1a8d401c4d84b8004b426c4e0fb11209c059ec4b099c0a235040008040215443c05081704a06c0009829c255452030326754500c0fc9acca1ec14e961338142a8b3d7a0600503a8279db06a27c500ae0623f81a11626279409a2b04a0004c095514f382807156a038090380f63bc308a201c0001380b31ed61591bf6b6ca4ce0193ae0a17604549e6bc31b365bcb91160e8,
0x10001c40181208a4b45b8590321e82c01606c0401180056a4115b86f00401c551e4382700ff9031d65f82686220e03c0094a00a018000d206e378a288811a96c3382007635c4c86a24c1d8f40830241145b8590f4160c00160320780201a1820500581d1fa6540b87f01a0242f89a17008551025004044040790060015a90456e1bf0702321a4046d800258b656d92a52012c030aa4ee36c00a780fa224e8817042a881281800002c8900d012964f09512a00180183d0780015a904c1cb656d92a052b49c602000c208d283d07851c002b5208adc8302d0227240b01e03e0011180c1f20440600060a03c9e80f0180018180e1ce0380600060207c7980c0260003a81e2120300024d03abcc06000496054f381503604c0a0002ec03129025018000b981b4a2050098005ee06903013000bf80cad802804c002fc02c428098002e2055898130010040892a026001ff80f29e04c003fd01c2fc098007e603113a172e64cc0380021a150598f62ea8616ea8525271cb21540c02f8989e533ab3c9180c0fc580288bb36494d362560900e50620b4dc09068037650029080040341ac2522b46a08001008042a89320a102e03c1281e1280440a8fe068298db0a75e80392c2670280004c01340434c3300600619c389464084954292938e590be0bb36494d362560900e50620b4dc09068037650029080040341ad1a82006032d809560948ac6a00223c0855126414205c078253b60d4531b614ebd0072584ce0500a800130ad0089ac3a642c00833186001820ce504015a69561a8b7009a2b03a7b0058600623f81a06109e76c1aa351684e98812b14cb883a0400a600c7e80a4200100d06b0a20800100804205c0782f5440c812815000260b980e0981847786017c250ceacf2468616ea852963388231045a85d138bb3628d43ab6001a0242f89a1700840104020e00c2d80805ea881300c1481a0418fe1b004c0883019676c2901d,
0x89900c00004005000000dc80502804c002b60003ac818c32fc38c7e80a016248f40760fa0000089701a0100600e0240080481a02003c038030004a802a1000a001b180b16404405800096024cc80902200100812138000001ff01c3f0088003fa030cc0110007ec020040180007080500a0180004f0042b40100e0012240888904a038004820000000300025a0341b0100017ac0606a01a00c002da0100ec04003000b60058c0006003198060440300d8150160180020201c0482280b0220380014c0205740b01901601c0029001207004800c1e0301400c02e078031160008a0018ca00400c0014f016478010000560255b8020100011380621640c618fd25c2243e8012424c42daa20ec7a0418252ba0580c81a00e014030000760203500d1820500eb04016904a3a090204b00f80056a008759031865f8718fd014840020361247a03b07d11209400818000644019b902804c1d80800a300a488a0440705881b02a1740486a0346580b01901e0a00601703c9800100701a458002b520807d9780d0008840f32e01a0010f81716e024001490221e8018002960389301900e0025700d0b2064038007ac0246b81600e002560080b0058038007a800d1a81e00600037007014840020361243f47192701e154418252480680f80e]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_6 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_6) (List.range (2 ^ 3))

def c_Kw_6 : List Nat := [
0x100000000000000018dc662c0000000000000000031400006240000006212187c3000000084e170800c1e080181002e8000034e02fe0000002fd7d00000577c00000010883c18000082800000000000017b00410000000000000000000000d000000000005e80000005e5720000002f17700000002200000000000002ec00000580000000000000005d400680c40d70000023cce8e000e20400ba235188b000000000000000000005cc0000000000000002dd150100402e57100000000000000000000224cd70b7bfd6d6e005b56a00003f800fd001946eb4322210e63005b000fc59bec016bb55a400000000001680000000fa7c802ce000059801657c3dc00b2b23d800000058ec561b00000000afac56000003d6bd5d002bc015c0056eb400000000000000000000003d00159003ceb0000055ead55002180154202b90a00000000084003c9e200a9800000000002a43f0000000000000000003106c0036000a80000000000151a83c15a0000000000030885deee00000522000001064976a080025120a000ac00204c000558d468330053c005f763ac00ea0053800aa00201d200000000000a6d30000000001d14b73b98bc5d0052a9348000028f4600001cb453fd1152a80000090e42e1f94ee30050dc47d3e385c0df0029800a53d96c000000378014200000000000374014100168b2a400500013f6e36c000000160f457004f9464723368013d9e11544a1004ee74d900001b139004e00000004de6c000000001350035e68560000266d6992813ed56a07c1844008080e15018183412,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b7d800000000000f58000000000000000007a80000000000000007a401e8000000000194c0f2784e4bc00002af9c863e1e800009b1e1dca8000000000000079a5cd3f294c0000000000000000001431f278fc5e10000001e0ef80001deee803b9db007680000000000000004b7b21e0e87076763a9d3b12ceb80000000000000000026a572a949cce471694a24e00000000126eb757a925e9f49a3d129740a2231814032d09273e463ae773798000072f95c9e400001c7070245e00007182e04028000099e280388000000001c3000000000e100000000000245c1007000000df8000000006f80000000037a00de00001bbdd0000000dcee36fb62100000700000000cf4c13c00000000000006733401b500002423900000000037ed0000f0448000006600001b30000000cb6500022000009c291f00000000b00000261000000002e00000dc00000005a266480000008f47590c78e46c0000000012e000000000000000365b1000036000276bf5c966300234c5626b400000000000000000186000025584008cb04002c006b356c0002fd29185f000da6c8bea89a4c8b0000000d4ea12600000000000d3e9b4ba4000000000d180001a2d080001a08a802299f5ee78019d00000000089c48019ccde68d711ccc421f98cbaf32c92cac380000ca64d230d86001760000000004b35003240085928820000647200000428018f000031c00,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f98000000000000000000000000000000000000000000000000000f97c7e000000000000004c7dfee00000000000000000000000009e4e8000000000000000000000000000000000000000000]

noncomputable def c_K_6 : List Nat := unpack 9 c_Kw_6

def c_Sw_6 : List Nat := [
0x115c2a4009222f422c4608a2661fc4b08309c6e8540e9238214209bb00a0c4680c0172180081b70127ccbb0004884765415b18804469803008424570a92103cc3f0012445e84588c1144cca18e812c20c271ba00a0c468093188208051b60127ccbb0a70009108eca82b6bcc5c81424a4c8c085530a3cc3f0111a600c020b91e416c009222f40c4049f32ec22c4608a2661f4530a70009108eca82b6bcd788c400a26c681160f81a04f8c41cc6309b01425a564ad0d22b62b83086e372024f99760009108e8b22b63dc048d302800c9b98d2986bca89b42424b4690110082e4790432b05703f0c00c0040db90a2580586985e0b624c009222f45c47e8be104028db1702323a86385d0b83103086e372014188d023a214209bb0127ccbb00023ae9c9993330e050019d51a45700880417255c004a8406814021592b060c6a81400675092011008420ac00095080d028042ae570218f42ba5700015c6c44b00f174258760ba800098670cf19a1f25e89617503c5d0278012440600004c1e43d0ce19e1e066a548d3002488178180723a86385d0b83103086e372014188d023a34c42841376024f99760004766597903c5d01104f0722304588a00132dd30d31a66cc181e33c4784f01f33c85d4001c62ec724ba80034a5d0e41750003ec911c72ea000258d0048028db00035c3402885007a0f00119401c5e4dc8ca2ec34cd99d13a073c1c9222e8628dc0009da5d41180a36c000d70d03be774ed9f30786280119404c5d4db82c0cc6d4004ed37e5d00801f0006b8681de3b8768ec9f336e008ca0122e86d86697a374002769bd31470cc50004e86ece118a0009c8dd1c1314001389212426280026f3726f8c50004d86e0de98a0009acdb9bc314001349b63726280026636a734f98003926cce61f300047cd71cb3e6000369943887cc0040a3146fcc50980726d4dd121366728e01ae38c6ecca1c5244738dc1b736c002879f3,
0x12500bc000f91aa39c0580d1f00d4038f42261607384d018038dc96021a1142382b02a048db1760320b8708d10ee5e80e01d0365d49382f0003e4358d11c802c068f806a01c7a0f5330158720c2042098db96622628c7384d018038dc9760320b8709260ee5e80e01d0365d4178001f21ac678d300c020528f30f41684908c01a0bc4209729c320150ce376008658ef1a66e0ca0ea1e85d8bd01c03a06cba8001f20947084808e0ac0a8122f40700e81b2ea000d70091e47ccbb02900e6e41401336e09c079b61c20007c9181e845ca10dd02e0b0da8021e4650bb17a0380740d9750003e48c06a1c219c5e8e116e200169b50a8000d70312f40700e81b2ea0901180a36c07c081b72ec0007c9180de3c8088783121242012c02c2280185015a104dd8023283a8648ac3700007c82540c464698d30100bc2382b02a0484080f36c3906102104c6dcbb17a0380740d9750003e4129190d63a8011e62ee5e0d61483344f8ca0c91583a87908d0cc2385b86717a3842504402405415847120118bd01c03a06cba97636c6e0000f904a34c7980035c0c42a04207a0f06e80009a888de1be380710351181e4000d70093e65d82f8340660c8129b5004650002220d4460370dd29a68cb515219802c06872216128220710e00bc6e91a208334dd0021963bcdc19402405415847120118db1762f40700e81b2ea0007c8251a681c8c8ea0e402c069651ee3d8890060104fc6d8da2220026522805481c138d800c2882b8451201585d8001ac8950122704a34c009222f43806f8de0d80146804c000668ce19e7309147b04c1a41b03d80513434026000400681cc2451ee31c0104e1e26906e9ba32801c0d0bc0b26e4000d32361a0138b90225f8be80000caa9aa0084022b80596b1f62c87d00030083dc208c07e0dc6386f0545d8dd8005fa68c2386b236948458142744e46c000164ae04501424a35cc70d80803d02f0111a600c02109,
0x1018038bb0f933a1640d007372008ca0250be128221b513a2700d8009941b86997f04a6888d88509a3981d175000685262081ee20c6912b2ea0ec00922036000780f233c66922b981ec1dc0f1740e81ccba80124406c270003443c07919e3400bc1783b000688cf1a01ea138009220ea5d4f689d13806c004ca1a65fcd119f082078ba1d7256758ba800344680260f505e2b0380711482ec2b8410320b8178009940a837831086058620ab05a6d4ac15c0b66ac009220fe2584184e3741742e1ad1126702c0610dc6e4028311a02f85a0822c61244500319e02c7a99611803449037266148181f30006b80e02404607c081b71d8240228060ac2ec560470ee2640401d0146d80d81905c0bc004ca0541bc690410287946209e0d01f08b0ab05a6d49c18f1520049107f1d02584184e3743a48e0850826ec028311a0460328600221242012c02c228018983222300689206e4cc290303e6000d701c04808c051b603e3b8081b70360026506f04a5e0bd2db44c2b00307a0b40006b0d41a4b684c8371242c82d006010074689330a40c0f980035c0701202303e040db8ec32457c0c82e05e028db01b0013281506f1a45ec3b80601007493926001328150d22f211c0580d1324a894928001328150d503a2640580d1f62c87d1a800c0205207a0b469c1b9330a40c0f980035c070120230146d80f81036e0740d8009940a83782705e2640580d2d06947884e3743dc7b11200c0205c82505a6d46d8da222540659b80013281506f04e46c0e8110f001024840258058450030a02b4209bb0001bc8c81c0221e0020490804b00b08a00614056841376008ca0ea08e3d0000f9036360a48c3170328bb0ac1926e07a0190ee5e80e01d0365d41702f1c20007c86908e5844080f1e843423047056054091b62ec064170e1016034390772f40700e81b2ea1c4380060100bc738e41a60007c86b1d42643b97a0380740d97501603495129,
0x10dc2a8001ae1560b4da8540380901180a36c07c081b7000914e206f1320049101b0f818c2811707621c3b0860a6188002457321344c06911400c7591b054338dd89e0f60100c0bb09605c161b52ec014680000d2e642404c1040049101b1340ec4387610c14c31000732680268500d22280188412e6ec4f0aa04a6d4020500001a48c8490221a0428490804b00b08a006260bf8821122944c8080ae1a88a83f1921444401a07c0018fb99346c618d02473846c620dc3423100401d032688004ca0488991522c054324030591781e4870001ac899150d419c09c6200124406c700df1bc0007b2ef1760049101b0742585989e00813cba8e518a030071b91503041082636e3885f8150246d8bb000342804358491720049101b1361f45302b0a6188003990129182689615852862803030258a20c11c62fc0289a1a027800246490930032013401187b8b70ee14c3b0d20003d92299e338e60cd0b20fa0ac0a81236c0049101b0ec2d47f0531f83f4028d012a3fc0600e3725d80006b1ec118cf89f1520584c0ae10a0010080800c2780a13113e2786a0005562140a09f13c2b8548161580d4039b90061404b0851da04cdb98210203cdb00035c024f99760680cc1906d004650161b50001b9dd11a15a0506b08f26a62c002044102c85600915810cab1552a8000ae35515204447855300354be0d40008050220200c2b44b006142280000d61a83496689200c4f0860360ae1a8440581464505b000402359ccb9c7400acd18820006b84100a36c0702103d03e040db800380918df11a0de240001ae0127ccbb0aa0680cc1906d004650161b5000ee88d2000dc2140e90c00c020508a0094002650d204a88c17805076340358b315419c9800124420c178410180381a807372000d70093e65d81a0330641b4011940582dc250440a4214da89d13806c004ca0dc34cbf8253442300283b1a06c0a59032404849800124420c17841,
0x13280dc1786b0c2000d1b990d00f04c8300127ccbb00048a474178060102884080035c0a40382802609c0784608a244b61aa02a048db0560d43243002206c2204a02104c6dc5b095018038dc97236240c901210040bc201942ec184001a37321a08d11c06e000d701c0842381e866078234003bb2344703782f0006b8181f31322001b02d36a1e02108e07a1981e08d0ce1504106911400c4f07b0080605d84b0940a8630050a02986817606e0bc001a37321203080035c024f997607e210379bb05201cdc8280266dc1380f36c2a80006841cf211806e0a8194100c40704843002206c000d71331081bcdd82900e6e41401336e09c079b6004264bd90105446c7586911400c4f07b0080605d84b09401468176328208280a600068dcc84874e0bc328200266dc6215320201cdc8382420082a1940c00882013305e0b0da9a900a140530d02040d80b97600068dcc848488128538040d02143e08a0064b00b0180bc22c0b97618c1f41b80034612034047488bb8e23a605e1102502f001329118250c0000d701c04808c051b603e040db8ad000ee88e11a0800180413d0b624c2c99f1124643086e3721e4cc865230180081b70006b80e04207a0f0828d932a2d05f09020e418151760620885684000068c340477747107bafd4a422c0105432822c001a30d011ce22fd4a446c2001121410000006010ae5b1a0e14e0e84d9750fa4080b8cb1560d81b9730d22280189e0c60102797600068dcc9a114c1bc1f9bb0041506910520c41c150c600a2f45d8d03280b00b97636a001d3230090910e20f60fa29c600600206dc001ae0381081e83c0024880d87d14c24c480ad000ee87b0473786f8e011a1a42ec1d1750960144c0d0000e64d084848a32c001ae0607cc4c88005a6d43c09e00813c2108e07a1981e08d0ce1acbb0aa17218c0039944668518049156000d70093e65d81f8973761241a033064094da8023280011806a,
0x10ea1d039975018038bb02900e6e41401336e09c079b60001ac7b8081a4044a3988268044021840aa050019ec0445002c0c31706c8a799b2c802c068b10fc3081082632e1e4688c90720601001a07c0e09089108a120001ae012028f98351060300702900e6e41401336e09c079b63705d81d01e2e81003a8740e65d40006b1ee020bc0d106c10c0b1ea3a6490004a8010350128d12fc5f45782218e2dc0a8120420980201809820c0600e06a000d70093e60a4039b905004cdb82701e6d82206407a05c568310440f01b176094000d18400024880d83b13e1d85a8400b81340600e372110320051a01b01e84b17605c568310440f01b17600068c7b04a092008ca0dd0008883506e0881dc2985d09a030070fe2da268b70ed0006b8049f305201cdc82802609c079b600a3404a02104c6dc2603d02e2b4188220780d8bb000346e74358400082789d92e246018040220882845010b0c80f4001a30560f01885125e008ca0130400f0db8250be1901e9b500068c8d83616e0540902104c0100c0c706c0300704c16405c369761fe2240d0073722d4328fc168120079b6004040771b73280942f86407a6d4001a32368981e083200001263a01ee6841b0060b028c000d61a43516a82f0182545b11f0342f02c8421e0330dd01906e0201f897376440200600440d8001ae05e1ac308490680cc1902536a6e41e17600068dcc83d13c5781e98616243c0580d1602bc5d0920100740c9100c011c004ca4468bc152261a41081011e0422504417636e000d702f0d6184248340660c8129b5078000d1b9944e100c80d702800c678d60aa23c5890f2d2698a08060f2438000d645e350138d22fe0251303d14e0109708a0064b00b12314a0185207a0b4454000d64620ac1b8a21c60049101b1ca3140600e150304108261c42fc0a8122ec0180404608a2442400f36c158350c90c00881001336e068039b907c0e09080205a2001b1b5,
0x137203c000d273200c54803000d540c92c006001b1016114010002b8024058090002ba00c018120002cc0200402400003818016020678b015e2e84901501a024050470220380c00002e0025481203a0000b8001aa0340c817024034000260140dc0a80a0000ac0b8600000240002501a034000003020200400000035c0a82e000000148121e00480a00045c01c2881400132c0000035c01c0a82203e0700011a0280a80a176000948099040265d8002500202e0081760009280301700c5d8002440040d00100022e088198020004540f8320040008981c09203c0011902a338dd80f000f200a0cd37403c003c6026330dd00f000c70090ca37003c003c00200b0da80f000ee80302536a03c003100040080719400c0003400f154018070004600282200601c00111009012038f99760004740380035c5e4288070380901180a36c07c081b70001bc070303e61482001b0006b8978310380901180a36c07c081b70001be6500701c0e84b09e00805409175028080099b703401cdc83e0704845680a01e6d80b8cb17218cbb03909e078ba04010e218310260001ac0300e00c0501001336e068039b907c0e09085115a028079b602e088bb0000d6e60130012447c4f81ef08006c178080ae1a88a0c90c00007b22344c8a9164ca01c0049101b07627c2e85c09a030071b92ec0146806c176018260000d6e612282215a0b42f86d36a00035a22774050f701905c23027041016034390710e00049109d1381000d8000dc3da6502a1a60440580d1183241001a07c0e0908721221182400035c024051f306a20c0600e2ec0a4039b905004cdb82701e6d8388700720600886810a2cc0f1740801d43a0732ea00035b981ee018219e83ce02c06967340370e90143d67a4b105b056054091931b2120648200340f81c12100c0741b04706e7c80d83907e1bc150c80bc29c0208a0064b00b0180746ec001ae012028f9835106078ba040,
0x10bc00001004000000538180020480b00041c000640130000017e802136010000000120041d1750060100004c000078ba0400040040000034000c3a975008000cf8020e85d40200033a00439975008000cd8000024880d87f234040a3145186018028d00d800c0880e00005c258bb0040007b00423e0304a9000346787c8ac0081544796f1280848f02008401cdb976104260010ae0302140c86303c5d02008710c188058081602bc5d09202a0340484700005c05014]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW2_sound F_6 c_K_6 11 c_Sw_6 (by decide +kernel)
def F_7 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_7) (List.range (2 ^ 3))

def c_Kw_7 : List Nat := [
0x1000000000000000000003af26000000001394ae4b2200001640138003a898bc0000176009bba66c4b9acd00133004c9d0001820a62000000000810000094000000000000000000005d000000000000000000001720000000000000000000073800000000003218f000003000000000000000000009002e00000000031c000001400e60000000000063400800a2dd6c00984be5d2d006331600960000000000000000c50000000000000000c48000000000000000000000000004af1000950000000000f0d2b5c3ca6512700124fe940061801260024c5f253f2496868002cc012491c880000000030a0000000000000000000000610000000394018390c800091c1000fb8100163017fbf1f000b2722c6fb7c005eef579005e2ee00000000000bb00000000047c0000bac7801740038e3a0000472371a00388007b70b8120000000000df00002e772b880000000037800000000000000000000b0000000000b80000000002bc00005700232480000000002b85dba8f0000076dc00000741056a3801186d8e400ac005bc3d6e33959b4d900000007a55db6d96b005a800d8005a555680000001170045aced7005980115001e40000002a4008d8a358cca800001ab132ac494e1300594708c2a0483b1100442c85353148ca640043c000000000000000002c76200000000000000000000584000000350010e86c30000052d8116510042e1463311e0015faf42610d3aed720ea40056da4d1ad0020d058256401580055da077ab228c247519405c60001d91288120a82c290e0082a0f0080c5007,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ed0000000000000000000000001ec00000eacef5d5145ea00000e9e9f479ea6002fa1d0ca1810000000000000000000004fe6668000000000000000168986e4622913cbe4f1d4aa2000078bc3e0eff7801dd00000000000000005e27b31409f65b2992c8ee76fb400ec80000000000000c780c01fe85ec75fadd5000000000005429f4e7f3f5f9d47dd346dd32188df49e10be4e7d2a610ba3d0e780001cee6f33960000728320e4200000c60d81035c94e8d79000e380000000071800000000001c5000000000007100000000000000e180000000070800000000297c1e06fc01bede8000000de6ef75b91600001b800000005d393140000a50000000a4801f0000000000000031000c3000036e00000018400608000025000000071db0004400000281a5c000000011da8000c0820800007000000800000000400c7b80001b4d9d2365477b3d40000d8801e80000001e600006c000f20000000f10000000006000000001a00000f00051a8a00a20003e00d7938df43779b8000bd76b4663fa12fcb6eed60007d4176d007a2b9f8000000368000000000000000006af5400006a400000000000000000000000000001a8d380000007669800004e4f801a5d268d373dd11357da1d020e786c4d67c6499cf675319c2d66d2e960000000bd358033400000c4d4000066677980065f2c0000657293a,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ab03678000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_7 : List Nat := unpack 9 c_Kw_7

def c_Sw_7 : List Nat := [
0x11305e81a87203a0fc078073760580614a000538da01f374001dd11b95253c1389a0a02f06901401a188bc94f278002650d4446891130262f44205e0270d60500694f1321dc004ca1a888d1202659c5e41386b0c22f08380005088d120261a253c0a00d0e418830897158040dd8501043701094a04e3344186c29a0601a8f80f40ace00002372a43794e02a48c91121000600bf38429a0a00d14f29c5344e00e0002b85600816437c1401a29e56c0f9ba29c5340700308437cbc800774464b88001885c4ca8d137e6d00608e1741800315b032108bd08829407cdd000774464578df1be1a46d01a1b600c2102b380000da03f0cc2000f9ba000ee88caaa0065e80002b1be1a46d01a146700da03f0cc200438062b6064211780be07cdd0007744645697905637c180db144700001b400e234991bb0001a08caad00a5e00700308413c1684a11a01cdd8460962380614a0007a8da0000d04640495b01c56c830a30002c95c0db0505e8bc978000571b10da0366e06d01037636c1094a0006d01f91731a07cdd0007744708d11831c06cdc0d91b00008b11c234461889170000408b9bb3680fc2a81f374001dd11731a730c780034a630e598f0003eca59ca31e000258fa02045cdd9df3da08cdc9d3298748c61ad0366e07d035084104a598e31a0027698f0000406d1bb3680301d14a016364dd0009da454c700004236ca51b400e0e0dd80b1b06e8004ed2266346d01037606cdc0fa2a2784ef1ed2a46b4001b4012634a50c131e6f4004ed37e630108db0366e07d1503c0774ee1ed294000da0053186ec6098e37a002769bd35a718d68004e8700e29ad0009c8df9c435a001381be3866b40026e37a708d68004d86f0e09ad0009aca514a35a001349bb3786b400266374740f68003926e4e79ed00047cdc1ce3da000369b438e7b40040a35a6f89a0340826e0de94a368734e01ad3926fc4c8c5296744dd9ba372002879ed,
0x105a0180c94f10038c63007376000398b612a3fc440a320c180ca90236807cdd18e2e2001dd11c04e1e80002b0f41b0590303806d0060160982405d0c62940003411b572abc138051460001587a0d82c8180a33806d00380f06215c9905f20021c230c619c638b89bb03e6e8003ba2382b48104c12012c0301929e200718c602c030a50000e62d84a8ff36807cdd00077446d552ae04e0108007a0d82c8348da03436c0180605e2c40c94f18c0ace00003680fc0e8961fc0346683520407cdd00077446d55027008dd87f81421041c690001ac351668fe1080543e04c0f60c40a00d19a408450bd02c030a507713003c039bb0000ac3d06c29a0601a9c03680003411b04e5f863015030318800ff1fc0026502a1aa3343589801e01cdd80019a6d00006823609c1590200252ca98860fa214488a0166404338021f4500491463146003f95e336124db8e027c438180a300c5e40c89c14417c74046148268630150304007f8fe2f40d40e83f01e01cdd816018528e000029c638b89b403e6e81318f000ee88e0ad04c338d58a5194004a59542043382718f0526306e17e2fa001224ca1aa800d118000252c641da2043384f98f0013286a9a233a5f867001296278639d93b063c004ca1aa688cd97d00252c649542043386598f0013286a9a233e370630150305f8be99c30067c0a00d0c41844b8ac0206ec280821b8084a502719a20c1a8002360983794e0280343106112e140410dc042528138cd1065380c02f0ea2d83987a056700001b400e03cc684a09e12c4480e2f20d46f80329e6ec0f9ba000ee88d8ae1586545889529a1b0001804028891802729c260a717a06a0741f816018528000101586ecda01f374001dd11b4068146a22431a0540c0c63d24007f8fe001328048d52f22103581503015c3e04c0f60c40a00d1142f4bc90a0ee0026520340a89111a2659c5384206b02a0607c07c0981ec1881401a2285e877,
0x10ac084a502c0466e41283608a110219ed0d40c0ae00000b328130d457268c7c11d08e07c0a10d34a4a8a208c0b01d8570c0378228d10681dc1581094a0ee4ec0f8131561bcdd02c0466e41283608a110219ed0b23f8000051ac3515c9a323a11c7b82b15a25c0a0620c225c2808204e1647f00d3340026502644a89d110d4164054591232444840018041ee107f80626a14c2d0390206ec0c8e808c0380182009e0b47f8540da1581094a05808cdc82506c114220433da28c001a377411c7b8040fe2102c8fe02a060588951244fc2902f0ea1fc9011f136050069790444308593d254510461912ac038018601d215036856042528030190402b8601bc20017c738530b40e4081bb05808cdc82506c114220433da28c001a377411c7b8045583fc0094b0401040881c0b40e4081bb0241b42b0212940083a0fa19c3e43d07305808cdc83608a110218253da28c7f800774098020ac0044000a0620c225c5b0501041a0770270b23f8069791244fc2902f0ea038018601d215003019040004a58110381681c810376048368560425283f8021f43382e87405808cdc82506c114220433da28cc7883044001dd0260082b0011a31fe038018200ea0bc290ec0fe4149c9161e23747b9be00c3a88a0012961e05f8af1846f4328a728a2b8601bc05808cdc82506c114220433da28c003ba0082b0010f8092338070030401d4178521d81fc8293922c0187511400252c2e98f0f02fc578c237a2a4798de1886fc6b0f11ba3dcdf0020e83e85f07e0f41cc62899072040dd82c0466e41283608a110219ed146001dd004158009120b6052630270cb13e278c79e5000468e24ca3441e85f07e072040dd8020e80b07d1401241fc119b916c0d8228440867b451800774891119a303e0180c9331c40a00d0fd2f23f0a78e705a654811090d6334bd03503a0fc078073760580614a000538da01f374638b887a000ee88e0a301e0c42b84a,
0x101e06cdc15b08e0901d00c2940e0039bb0006d0380172866f01d9420043e837000994025029c72381b8262f35e868d11a482201b8041101b04d0010fa0780b800201164808e3a450dc131799a34444641411b2344640015c6aa4581401a13846c8d119260018401080d436c4787138025c0e80b374000da0092940008e06e40401859201444efc880df11021c000b2010aac8402e2281481e80038e9143704948c3dcd1aee12445c2a8d802c16c3300b374000da0090101341d9061780884583e0900c8010860fa3e8150a500252c8290822042433892294000e3a450dc80111a463464500305820e34c758ad36a6f071803068204bc8bc1482686682220c120190160b625c6c0660166e8001b4012020370a60040280e0fa054190a500038e91437200446918d18f3220008808fa07c440150630009152319a1e2424241091b0354190020140447d02a0a2000e3a450dc80111a463463d4841170aa0582d8660166e8001b40120202683b2105280011c0dc801119a35e871c24a2421206cdc0ad11a11c1203a0185281c007376000da07002e3bcc38eb1a61608380610238c018722f22f05209a19a088831bc00071c8e06e40088cd1af4092891131081be33c3b000164021581070505d08e91c2625cc9b00016402101a0500638c0a8181c62c04b0fe01a1f02607b0625e86293c00080111a2444c350830ed21e174c780048a88cd18f920a004a596314a1441e8a60dc4401f00040091523248444e60249021be1805d05f2f056c018420001a08ca0400a4009796d0de6e8f401b370364f392e3cc4b4a912c000eec8e06f1dc5b85a8730de6e8003bb0de46c6c86f1566e8161ed00071d2291d1b0004a58cb3b663c000f00983c87b19f0d61ac848cd001329012241aa2f00d9b80aa3646c0002384608d31112e3889982d0a60a00d0fd1f82706f89700252c0881c0b4048368271062f07f00d1641f85f0390206ec340ee,
0x118e63c001a20983dc6c0280345dcbb1961ae018718541f637cf60570a602850801296178b40a91e80480f003068000030d419ede123248344944268a512614c430012960dc0880a14049c3410924a1f8010fa2040f0170004008891224548c899241a3124334208720b2574002004443542a8060320c0348da03436c01880044380389c020c0b81e80f0802884b8660166e8001b400a010490ee1b00087d02a026294458200aa3a4dd8001eeeecd184c18c0202683b0b6058a500038e68c2486923689c5113e21c334004ca46283c6a88000c06498116034200840030012a00420111615c188c62f45e41102e078120a08160366e0ad84704805ca191312833c070030402882f9350043e81f08b232010029bc074030a503800e6ec000ee1b004c749b42200007bbbb3461300485502a0602b8311605f0bd8961fc034bd1120080f8459190761348d9790441bc0e9170aa3600988f0e202cdd0021f43d45506a1b600c100490b8700748001eeeecd184c0121a4881170aa074468400166e8001b400a0101f08b2320087d03c05c484819581dc360258890263a4dd8001eeeecd184c0122c451076128440070a209e0b4250001eeeecd184c0128088c9170aa03c2008f0e2700059ba0003b86c0131d26d0029bb000eed0722577a4488c82f10e448908ee1b004c7484b08c0385104f05a128000f777668c26206404024880233720941b1ed04c63c9712d258001dd9c61d25042411a0765084584a09e038300e90ec25089910052630650c919031cc780400a6ec001b40b81247a8aa3800087d06e22446c350db2f2104100a10002c8049c72381b87ba2340a484020320901000791a0a86b8340160b60a4c60ca1923206398f0043e87a8aa0921708b85511e1c4e000b3746ec001b4012020a50009948386a1c72381b87b84c4469248d815030240580961fc0343e04c0f60c4bd00099435111a2640a8908d090098318bd179,
0x19942c9118094488981011a0440b81e83b09a2ec1a048064008108721f0080020050100240b82408e06cdc03a0185281c0073766f0001b401625cdd0fa05404cc704204c63c0f82b000468d1aee9520d84215302a0609011f1360500690c2164f4540b20440dc050d420a004a591103c19453833000914d18d42fc3d923248496134108012963e410011038028020053760480f008012528001b401625c211ba0043e81e82313a104150210f404c5182631e07c15800234710d1025052630488b30ce000d11a073208c0094b1f2080208510c818c004cb5de084119b90580941b04508810cf68000dc4740f8293181744e8cb13e278c781f072040dd8740ac084a50a3104080c91753904e0818ea2085644e0191320008d06f056004a58110381680906d0043e86700077491c262491ec010010ac1f007c9d90a0a62606681f0d83fc0c0300fe004a58110381680906d3161dc1c8103761581094a1c20ace00db0060087d06f0ba1d0c787a04a7b4518820820d00011a0de0184c8d027435c798de1886fc030ce0601a46d01a1b600c1a07928e384159c000252c3c0bf15e308de86514e514570c037828c410000de0187c0490de3409d0d700c204290ec1561bcdd0b60601a46d01a1b600c1007928e384159c000252c2e98f0f02fc578c237a2a4798de1886fc6b0f11ba3dcdf0020e83e85f07e0f4094f68c51320e4081bb1462080011a0de8904c0ab0263a4379ba1dc00037bbb1040c03c87f00252c2e98f2d85acb51b10043e8d9000572ee92384c492948d1ba70ee01c078c83760001f9b4016074dd0004008886791b0e6094f68731463640011b0de0fc1498c0fa2445986718e2944085533a2480983f00801441050010024a50b92925c8d416104e164690991301dcdf80036802c0e9ba0466e4f20101586ecf19e22a2540f68004008886791b448320010fa2040f00020044491523248098e6063829318328648c8,
0x199470a540d409a0a913827010ac95b3564080a00094b06e1b0069310c04e0ca011038028020053760480f008012528001c799470a5406b1a8134152271ec09d592b66ac810018210503888e0002b8559ab8103d60540c18334e610d50280344789b91804805c109bc00c65c8008e0183ec0a00d2c0698b28f01cc6d8b79bd2c46a4b48f4172524b81bf1be1402f0ed02628c160103da56c1c80f06e01c6604e31e004a5811038028020053760480f0080125280180038f328e14a80d63502682a1ec09d0420c2fc180120170424609b91e1981383600d1ce0b4030ba0d02c81103700252c0904303c0700880a23a0a00d0fd05e2207e04c032554300c7010024a502e0aa450098a308a010029bb04c63c0f9bc0000acda03906c0008d1a3384bb8578500281883099e2fe140d09810003586a22744a09d022022fe1b04d8e40b041c0313604204c5185e1500cc0b82408e06cdc08e0740301c007378004a584c03200c0881c014010029bb02407804009294000da03904c63c0f82b000468e14a81a8134138086b08143400e0ea22043800164aac3305820e018c80e30060025420540c80c040560662302c10700c38c5085403c0200481704811c0d9b811a14c0500400a0e80614a07001cdd9bc04c63c0f82b000468030b20d61347b84c1681503408600252c6a01200068c26af31e43d11304300252c1b811014280010fa07a0b8100030904249284424e1a02182a02628c020050100242917904405c120470366e0ad88b074030a503800e6ecde0003680e41b02631e07c1580023468d7720108a004a58d410a6145001203c0087d032000119232481ec898ce39b0882c8110951620841b80a20a004a5885250194198021f413484926076001229a308c919242011ec35125a270861a86d80311e1c4e008b0cc25c0f82b0166e80011a9501a41c84a05a038448460964682b8150302c04b0fe01a1f02607b0625e8bc800,
0x10008011301500252cb203e1b01443206307a0087d03c04c00112a46344e602601401e050039bb050001002260d60180302f0cc0c0348da03436c018343320010020e026004a585e0a80ac0881c0140480f0c701a24809826008014dd8080125280f8004008991206b0281f411800400689cc80d06215c0a80d10875ceb01904e084d190d028228128591fc0882a8730262b4120170662302b05305e19801834102004a58370220700500400a6ec0901e010024a501f3780a00020044c89035a0509a0ac0a80d120680c11a404e0845e9d53a80640a0222be001130d419c0a902a295a20941988c0880200494a02e090568eb1a61581a081148268bc8cd0506f0010fa06424c5e03c0fa0a4c60dc2fc5f40c90622806c0200537607c130004008991206b44604c0982503e00122026146060003ba04a098c78180007180f81f0360008e8180300640018101a0340c8001ae088418190000a41083f0500003781b06a0a0004cb0321300c8030043e8190440781f409804010098c78931780a4c60dc2fc5f4209060422d45181f1ca014dd8b70125280002b3680e4110250360008d028234530390b531c2dc0494a1760d072805376000da00b12e07c158423740940d8002352a4110200062d45181f116394029bb16e024a50000566d01c87a08206c0011a4032a01092f08a28c1081003e0ac0011a34606c0094b0ba31876813146098c78510c818c0011c346bbc080a81363902c10700c3a0230cc09c0cc0b82408e06cdc08e0501647f00d1640881b8430aa55c680100343ec6f85005e1981d00c07001cde0012961300c8030220700501203c31c040092940b88a01314611402005376000da03906c098c781f0560008d1a3384bb8108a81363902c1071986181d82516e0cc0b82408e06cdc1780be038ad0d100c0841d00c07001cde0012961305d8030220700500400a6ec0901e010024a50003680e41318f03e0ac0011a,
0x101e08c0600f0006800909101e000cf8110ce03c0019b00e0a4c606b13e278c7801296360060510c818c1e80200e490030fa0780980039801e0000d9b400a0100501137630c5c0f222a004a585e0182180980d03e6f8001a009a01c0094b0bc218920060f03c0730c137a04c068140081000001b36801cdd81f0180480782800089408001296138c78a110a244500b30043e8081462561a86d803116274030230181242e1c02120980204000006cda00737607c33800626e6409001296138c78d80140f86a8ef2522503b0170e06f0b31af31064c8200e00613c1684a1260c84589d00c08c060b81866f8848260081000001b36801cdd81f0ce00189b990920402000407c0680781c14407c141bb00006cda01205c0f4010151f40a80801804c000d180c0380580614a01e01cdd82800088c358120900700e80b3742880f828064048010151f40a80801804c000d1af00d20685d91a0321c81a01a00088d132240380800c8031160180022344c8925401a0fc03c2000403e6ec141ac0040547d05a00068d7806948e0480001b3680140200a0226ec618b81e44540094b0241480301003004c0681f37c000d184d02a0000d9b400a0100501c3765205c8f415207cdf80009a3cc0980a06e03c0380400a6ec0001b36802c0e90504c0a0dd01f00068c268f90240000d9b40120200f01229430c5c0f21ac07cdf00009a3c40680129643c0e80b3741e4098f6092170e0085250194198170e06f0809260760087d0a203e0000d9b4018058a502802a0a8080180340980020000c0a4c604e0d627c4f18f00252c6c0510c818c1e80200c3e81e00d04c001001a2034004a585e0f204c7b0490b87008886506605c381bc0240780405b00006cda00c02c0541414a03e001001a209a0180094b0bc1e47b0490b81e0780e61826f4328a706605c381bc0280348a0260081000790603a02cdd080032380389c00260a0dd8000366d00301f,
0x2004a581400601402002000000288000003d402864000000798040c6000000f10040a813005000bb8000020003e80200008c0146c00c0000007b80300252c0a0a10062140881301a00026800096224070cf0ec250948ef1aa0180b8703782d0268080b60581001902a074059ba0200a0a50000366d00381f02400c000490080380a84f05a12849832008014dd8460962d0268080125280f8120060002486b00e004a58141b00300503e14c1b8040092944241300400a6ec0001b3680600f8070001247a0063303440708908c12c5a04d3126c0b38012960505500f3660182485c380298370080b60581001902a074059ba0200a0a50b92906fc0f812006000248f40d20609580f024001d38060d40180180041e03c6d815000ae00308b01e0180000800600c078001660542718f0240007c81413a048004a9]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_7 : ¬ FormulaSat F_7 :=
  checkW2_sound F_7 c_K_7 11 c_Sw_7 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨1, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 3 → Bool => f_5 (insertBit ⟨2, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_7_eq : (fun x : Fin 3 → Bool => f_5 (insertBit ⟨2, by omega⟩ true x)) = f_7 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨2, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 3 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 3 f_6 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_6 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_6
theorem lower_7 : ∀ t : ℕ, HasCircuitSize 3 f_7 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_7 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_7
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_5 ⟨2, by omega⟩
    ⟨(fun k : Fin 3 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_6_eq]; intro t ht; have := lower_6 t ht; omega)
    (by rw [f_7_eq]; intro t ht; have := lower_7 t ht; omega)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_126102__k10.Helpers

theorem PEqualNP.Outside.V_meta_126102__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505390949389267 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505390949389267 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126102__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_126102__k10.Helpers.lower_0⟩
