import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104121__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282365574059696016956907150099087360 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446744009234238464 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4294765728 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (65184 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (65260 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [14, 13]⟩], 15⟩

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
0x10000000000000000000000000000000000000000000000000000000000001128710004f000000000001680000000016780000000000000000000000004480e0de10a0000011193b444384002ce082000b7000000001668000000000b2cc27400000000376b2d652c9000b211080058e000000000000000000021200000000000000000000000000016d042b189c80058ab10002c30000000d8004400000000043eb0960ac00001f40000000000000000000000000000f80015f8000000010f2be3740000007037231c00000000af50ea1c3700003d9b757886d5d800574ae55c21a000adcdb0000008650c21742c000000000000000000000000000000000000000000000000000056c318002150000015a8000000000000000000000000000000b60374282b1099380004dc001361340009a8002d600000000052ad0daab31c00015900000000000000000000000000000015880000000000000000000002b00f4000840df0006d00000018a6ccd92af000378000000005a800212000000002ae00000108aad000000000002d200000099268311082ac2d083c558002ce0000020e41a83105a0a000aac002aa552aa15380054c00000000000a9400000000000000000000000013300000152000000000000000000000000000026151966544000002a1186a80991b10000002029f262000000000000000000000000000000360000000000000000029e1841e40013000000037a9d000594000000006bd4e0000008240000000000000000000000000dd2c8000000000000014d80053400000000000a654c29752c000000000000000000000000000000000000d70000000014a800000000002080000000029435a000000001b800000000000a4d49291000000000003580000010752081d478001824bc000000000000028e00000146800518000001ab0000010300025c6a902a8b0004b400204406000830000000000000000000000000000a280000000000000000000000000000000000000000000000000000094000db00000000000000000000005120014400000000000000258001438180000800000000016000105000a180b8000740002b80000000000163028a14122840aca0d412810002a800280000000b100000000000000000000b0800352000000000000000008a0006a00692b05a1b901055402000001040665801f9a74fe1b53f27d000000000544f81e0000000000000000000040c81000000000000000d8000000001800a1000973fe000000000d60000012a1b4698ff1290d41a4298890009ec001010009e8fe9fc4f200000000000000000000000000000000000000000000000000004f00013b9284ec49c801fb0009d40000000000000000000000d28003f41a0d206717e148001a30002f87f8d90a257cfc8000009d0330a912c688001a10009cc00272000000001a0000000000000000000015e33e0000019e4e21945407712a1905e8000000007f0d83f018d3826f000000001260000000015d3ee0000026e000674fb0001780000026d3ea5706b8d61fa6704400000056cfa0871762505d0fc0009b00026b3e69a8f9000000000000000000000000000000000000000000000004d29a05c862000000000004ce998000003e2000928862b40e4002650003eccd8fa1f20000026406c98d3119a000000000004c29812f8000009780025d4b80000025b3320b0920762460000025a244140f8198000000000000009646a80000000000000242000000003de350901590c2000001971265607c157000000cb1953dc0000000000000000000000000000000007b4f6194000000000000000012c1564ae2e0001931ee47c8f00023a000001eb000000001924ac000002552aa000001911ec2dcaa2542a62483015200094c001ea3200012900031e000001e931c544190000005407a8f43d009c0782b0180280300500e02001809,
0x13187940000000000000000000001ac80000000000000000000000000000000000000000000000000d600000000000000000000001ab800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d59aa98b00000000000000000003540000000000000000000000000000000006a65380000000000000000000d492735100000000000000000000000000005b00000000000000000000000000000000035000000000000000000000853147908e0d369e0000011b49a29c5a8a6108000f194d3c4294a611a0000012634e69ad3000000496784c4b4b046d2800000000000000000000000f9e0692d21a3b4668a001a20000000000000000000000000000d0da1341000d019f80067c000000000000000000000077c5233d678ced9d04f2963cca511931092924b3930e778eeb3866e0000000000000000000490770ed9da3b21d448890146460a49d848e9199b000000000000003ae91522243290618a39853ac2d19a9846680f99982202260c0f0d2166cc998946016cc197b2e00000196b2c656ca800000652038010040009082701a00204000328026c9c003260000000000064a000000000000000000000000000000648000000000000000032300000000000000c88000000000000000064200000000000001900000000000000063e00000000000c78000000000000031d638000000006360018d0000000018cb1800000000000000c5c00000000c598a8000000018a241626c4988b1022e000000000000000030f4800000000000000000000000c3800000000000000000000000000000000047800000000ea9820000000030d00000000000618458000000e8000000001e4134788000002c8000000002c42f8001600000002a0623440000015e0000030b0000000030a47e00000000000750e99d20000001e8000001300000000012c0e80011c0000003002a3c000000000c24000001de1208a8000000008a0000001cc25308000000000d00000004183c3a200000000024c1c000820bc0000000019e0000000047c605831d000000000000000000000000000000000000000000000000000001130000007730547a000e791260800000000000000000000002051e0000e4c0d1d8001000982eb02000288001800005142e0001420018082f0b63398017f474000000000007380000000000000000000bfc768000000001aafe0002800009f0001fc1700011a0017e89e08e5f80017d000000000002222757e0000000011c8000005f0762fb0007357d01c0008e02308c46ebe51b23508abe11a17b4660017b85a1d6000000000005117b0000000000000000000000000000000000000000000000000000000000000000880005ea0000004900000000000000bd0000005e65e80000021ebc8e600019a064bc8000002b8000ea5e23a41d8001d0000000440b25e0001cb00000000000000bc000000000001778000008c9772ed000000bba310002b4001ca0003301a00021c8c17608b0fc5d80022f5d60000000045c5d4e480000000000000000000a180000000000142000000a094045a72000000196ba974ae8000000000e70000000000021a0008600000000000000000000000000000000000000000000000000000002e7000b98e38005ca000000ca00000000000000000002e40008b1718005c4000000005c2270ba2e0000b7d6f1c60008ac7322a38a10c000e5388000002dd386000000000000016e2db000000000000007089f8000000009f1c1380b696c9bf0005cc721722e2b607197019200000229000b5c000005ac5bc000000008a00000000000000000000001139be1908996a842000000000002166f4710000000009e89b000b5169ad25a20000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002514a079d27800000000000000000000000000000000000000000000000000000000000000000000000000a79e631a0000000000000000000000d680000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x13da01085995212650839ed86242c0100800ab75969006422f64c98091a5fc360070d6164869d68f64f004988a50a4cbb0092ea831c49049823c0b9a0b2e2829c28a997a2b8b79e07022265c83c2f27793ca184ee85d3aa164e6856cea0972a4b26691670c58a5f0af6fc40e5b08d6f440a591136f02fe580cf0e22105201e00e03c87800a68a55098190de60cbdac156479fddae975ac45d7b12766c51ddb18790bddda315770c5dde3190006bdbbf1e4226200386d2fe1ac2cc8c1b11ec5d06f306001bb8707105d5060070da278358599082523d8930de60c003770e0e00b9a0b00e1b4e686b0b3220cfc7b1721bcc18006ee1c1c217141401c3689e0d6166420bc8f63ec37983000ddc383802de7801327d3bc9ec51a7f585e1ca28000e09c93a2764f05e4ef00421653c848f420e3ce090e121a758020080126200193c61c2180380f21e0028b92d0006bf8f2118f65dc9e0070d65f83689e9162a24206463e8a58c1c08444720e9902180108398821278085a4a0e2211c08899720f1c316297c2bc5201e4168168c9aa41aa2e8da8c41e4ba8f8c00de60dddb1856479fddae9768c54001af21c844bb8093100108691c20e620849e021692a11a290100200193ca2e4b50802a41ea5d06a96416a280290ca68a559690063c2a18b0d7624671880d661c218bb0092f2c410981921e0000380fe3eb313ca0c4ee82d3aa0a4e6824ba8ba2e624cb88b92de3ee4cb059145fa4117c8fc7323e235afcbda3d0590d401c36a3d2f6b0437983000ddc383796f6dfdc3b94b3a8240210b12241cc41093c106cb880801000c9e10d48945cd480701e43c00000e3cc3d8b80441483107a97008424c710731105d1380801000c9e10d48642cc2d1740801c0790f0000038f30f6260110520d52c89a0a031010020830040064f086a42216518849d5a2ea280380f21e0000071e61ec440220b5140a908a9841ea5d06a96416a5400212a68a541327d3bc9ec51a734129d5052774169e50627f585e1ca28000e15fcbcb103bc9f0131780129ec0e9771a3e1ca2a7f5845ed608000e05b8b81722e89c93a2764f1c7d660092ea2e8b98932e22e4b78fb8f4164350070da8f6ce2c32ee344bc982e3c028bdac10de60c003770e0e53a9ac304c9e50c27742e9d50b27342a9f40827b03bc780527f584003a9d9c58679d589df55ed2156b47556d1954b4554ed10d734a56ac43ddae9f0e514002b23cecafc39450009fd6132af0e5140017b582ca7c39450001bcc180b3521a4d38b434a294d188395c044520061420a44f84ab846eadeac355879d55ac1552b0953b1e55ecc8d5821562cccd683de3c02959b3435e60fa9145362c3dd5a40146c19ddb18768c555ab10001e1ca280b34e1a0d28a534620e570111480184f8b01420bcd4b42b8ab32dd2c135e60cd683d3560878f00aea451553b1e552b08d8b0f75690051b06778c65d9b14f76ba400787556b04059a50a468c41cae0222900309f094284391a968269d9fdbd5856d8dc9af3066b41e9ab043c780575228aa9d8f1b161eead200a360ced18abaf625eed74800f0eaa56101195e2205200634402c4f8f1142208d4b4034ecf8d2b3db8e382da1b735e60cd683d3560878f00aea4515d5a40146c18d8b0f77cc69d6b11f76ba40078754ec7992e285ee001e42f76498a17b80078cc7591e285ee001e131c6458a17b800780c6d90e285ee001df31a6418a17b800778c658fe285ee001ddb1863d8a17b800770c5d8ee285ee001dbb166378a17b800768c558ce285ee001d9b1462f8a17b800762c4d8b6285ee001d7b126298a17b80075ac45206285ee001d5a4065feed7480056ac41977bb5d2000d8b0f65beed74800146c19937bb5d2003142f762188987b0e37989588806024d0974e27625c780503a09add97be29481d48a286e650ea9837866602899661b6278758ae1f6318858d62b638003ddae9,
0x16ec1123d95a69a0cda18e68a20ae23892362c3ddf31a778c65da315146c1bddae956479dd5a400006a83897906e504ad00b35a468d48a634e2d0d28a534620cd7884362c3c001aa0e2a99542aa558ac052990588c64952ae4992e41e0a400c27d3c8a11036f0b65b20f4e017eb760892153847b2b49180734d066d0c732450e890c4824111e8fc514581f514415c47124500c803d23692406f53304ed18a8a360cead202b23ce000018712f20dcd5982344d517848d0b957150388080c801cdc41613002f2b23ceef18c8000e25e41b9ab8b291c4fa79136c880fc2716f308261060082794990b42cc3c4d41329e8448310d321480b941c1c6c614b10f001c7c109094f2ef98d0000061c4bc837356500c800421653c838f30004388410c82653c0210b29e41c79c12134c394990d3210713d09f0392e41610f001c7c109094f2ed18a8000061c4bc8373565018c29600a50ccb13f2ae4f47b93b2ad118733422b51e8223770f56cc408a000c29408caf25051400f53304ac8f3bab48028d830000e25e41b9ab280279872933ac4300200938042c7a9072a643c00000e3c4218c41c4f485d089d6001c780410d3ac014a19962822489f95727a3dc9d95688c399a115a8f4111bb87ab662045000613e070528119720b25792863238d8789a83a2da098f428a007a998256479dd5a40146c19da31500000c3897906e6ac84a790125e53d1772005d53c9733f85c4fd96f4f05ed6080065ad864c2780100156c8031c60000341c0114818ca9112450002c461944fda693d6980f00113b16a0e42183719650cedd5a2615543c24401c90d482415188fd4583b00651400a4901bd4c05000e3c42508b42694d49a6b556c2919481f28ca3a89f0050780089d8b506e3a01c88a27a934a19da282242ae931aa45901d80328a007a980a001c7884a11694d55b0a46486a400293b16a4f5a81433b25044793f29051400f530140038f10942291920a8c16a4e8029433b05045113f3ae4f522945003d4c05000e3c4252323f51603923aaa48aaa521aa8482a9d1faa600092196d6851401c3685a0d60b64509590a1d837983000e19c08702ea9c40386b05a1b475c850c71f85d86f306001bd3810e05c52a8070d616c3684691a142410620de60c0037e7121c0b9a4a00e1ac8886d11724cfd47c10e1bcc18006f0e3c3816f4880108691c216244849e920e63e119c38363220c96e0004398a31663c0152180b352154d386c34a1acd186a3567f65f83096e052598499620ee5785d362c3dddb18766c51d7b1275ac45d5a40000c3cd71ac142908ef2796789dd9da756749cd9cf8728a000381793bcae95724c61c4a0d500b35a8d4d486934e1a0d285234622257011362c3dd5a400006bad90a547aaed5811a68469657011756900005b214a6b51a8070da27835859702225bb1290e22125c83c95c0445201e0de60dda315756903ddae956479c0047a90a6bd14804216518849d521e0000071e20c43105a261e8420024121c242ca3d1735243c00000e3c4188600861e015079a952e01470b161aec38434822f91e82c86a00e1b51352452345cd4a0e0548350220b1660250c4204ab070a9c131e601c07a130321bcc18006ee1c1bcb7b6fee01c238a2efc7908107408a58028e1624671870868fc7323d0590d401c36a26a48a428ba0400e03c37983000ddc3837b700e10bbf1e8250761080841483502008006b6c029be63a9c58c8649127364289e000e01c217700d07610808a4a1b5130070d68d436a3a8fa35a471f9622899912e28280c6138b70de60c000706f2e28bb9070128601520f48883521a0b48484c0c800e3c84086a1728e83815009214834c2a0b28d04ca7a130320038f21061c42d0b00800642c0490a860652098f400e03c0290ca68a5509819001c798732c21285404003216024854303db04c7980701e0148653452a84c0c800e3cc3996107,
0x1778c65dc317768c55d9b1475ec49d6b11756903ddae956479c0000935e6380103d5d40dc7344c1a911cab0000740e1a1b492767c80210b1ec4245b4245bf070e032117ac643248d2ff2144f107430e2c95cc322ade05fcb019e43c0010d42e844c471f1a25d80496f3c05d50638920930478173416e0444cb90785c5053851532f4573762532b8089793bc1c4420a403c5ed60ab23cfeed74bab480ee18bbb462aef18cbad622ef98d0000126bc369c000a5053513f3e44f53493b3e2000a21428c87c4ef1780125c5051734165bcf01754181c442177412e549637817ee1454b862c4de881381112e248237e206dd8949ae0166a4349a70d0694291a31106acf1ccd22d304784be15f2f4574b90792d846cb22272c067cae0222914c1ad52ed80a1b5b21f190f8c5f0c24e80293d0ead0973c5015958c9954a53555460a4652c0e00103751ec9d7331927b0a8f641c1eac388510a00904ca790f4a6434a91090be41ca8f1f025068b80075ae0f4f79433aa51400f5309a0ed1793f5165ed609b161ef217bbbc632eed8c3b862eed18abb3628ebd893ad622ead20000012d29a694062c82504d9c56c9f01327b09c1c4692792949dc792752929cc8c27f585e1ca2800012d85bbb7f6f6e1dbcb942ee824059a30ae69c2b1ab0586a4369a50a9308264c00bd2e00e09e00c285211af03c6c587bbe634ef18cbb462a28d837bb5d2ac8f380061ec60d60a45300184f9811421745288d98e092570d996e57c51b06784c71d5a40766c500034a686d68d6a9700a4eca693d6a4000a214227c5038f10b48ca58a693a00a91c6093d0eb55065c50066000a214269a4f8a071e216c601ba8f00842c7a90d2a44242f9072a30749ec1a2e043c00318182c5c3771f164918072450f154cbad541960d8010390fa90c8ba412908fcebc4e09e9240683d3de50cea945003d4c2683b45e00004b4a69a4fd4597506c00aa906e0721f52335589c13c9f005276a3ca082b27a1d62828b628b5a0ca5207600c1e9ef286754a2801ea60280071e012c5cd6b4a69a4352900614211c4f84c96814e61817690721ab81806c0081c88aaa06baa906e48c62a2d8388983501d803ea60285288d96e57c51b06762c4ddf31a766c500071e284c5cd6b4a0784358a93b51e014a08a227ad511f00e48a1e12092f48e1b921964aa82b2a988a0700081b83327e48c9d92207600d2480d07a7bca2801ea60280071e284c5da534d21b1414580527e48ca092127a7bc9d9978a25da2710d000510a134a69a0f4f786e48c03aa988a48a1d01c00207a4352189048223d1f8a289e484a025107600d2480dea60280071e212c5ca134d6940d92880527e48c9e9ef27665e2897689c4341e25128a007a980a001c7884b17284d35a50362809443c24401d5505624148d1443a93c00a4ec5aa3f51691c372432c84fc27d5311513c3e8380040ec0194500292406f530140038f10962e509a6b4a06c5001e25148e9180703d69c914eda433b4904eca3f3b092406800ea4024a19d525a8401520f35345870a0d3080100400701e84c0ca0b3aa41c18c152a043528c1631c0038f30f005048848083524b50802aa2c385069848263d08427a41ea3d05a8e83a6fa90ad84260640071e010c3c02b1851c53c8485f82426a0d228000c5d8790e21800d498020725081e8ca894482238f7000d09a303a06c4f53c8052761809f84f8924fe2787d0700081e9762866609e875000d11a503a288d358c036281145380052760e09f99a286660a082b27a1d62d0188b00ea28033000511a6b556aec601ba4c018d34ce9ac0172141a1af03c68c2b9a70ace00100a50786a4369a50a9308264c00bd6f0254b80386c587fbb5d2ac8f3bb462aef98d3bc632000d50712f227cc800b34615cd385635a030d486d34a1526104c98017a5c01c13c018d781e14a64158a1a14220556ab9556ae154ab754e866d907a,
0x13ceecd8a00035b1392383913e1acbba7d69669c1327b09c9dc792752929cc8c2791be5d804d8f05c5d538b8702ae00105c31a16f02517329c2780327d44e284184be026d482c0380040f50c0a50780dc19cb834ed30d283b007d4c1ec510571581a9793bc5bcfb17139a9fd6178728a5ed60ab23ceeed8c3b462a28d8300035a5043806d34a0184f85e1420526081696c0c9aa978694436279218b03e851b06778c65d9b140006b4a08a407a8601bb8b0e371839d9306d30c0bb5719923c33d5f12ec8c4dc2716e4190b90916d07071802010024f931814f2104fd890f201521a7c04cc5492b1f0cac5c7ea7b09c5d804a791be0d8011730c49dc6ea752d09cc5548b0b563c171754e20e42c48308d61c4ec8113960cbdd8108ae001038702ad4c09b7f034df43e37b0f6de437dbc09770c14cbf0616ec17db91dd6dc395b5104280030a51cc43c0000701fc7c5924601c9143a09f0380f5184b90180ec01a4901b14415c5606a8fc5124111e90c4875307a5e4ef16f3ec5c4e6ab23ceef98d27f585e1ca297b582ed18abbb630ecd8a3b1626ebd893ad62228d8300035a5043806d698694010391d20dc7335550ad08d2cc11e12b80883b007d4c1ec471251607d3bc632ead2000035a5041e0a51ccb19a8a7f56046a5e8ae1480184f81c972031a6a2714274edf108b80b1dc10ec708734360070d68613e1e591067e4319eea60f4bc9de770c5c51b06768c55dbb1656479c379830006b4a08702e27340ab8605d70c6858e0512f809b520b00e00103d2f0d500b4c00bc278030a50780dc19cb834e0ec01f5307b14415c5606b1607d2b23ceeed8c3bc63228d833b462a000d69414fa1b45034d44e0081b8330721601e8ca698031a98136863665c04b97e0c25785d1400184f9d414a8d6de820b961c2d99b67020b5c79116ee1641d803ea60f6238928a20ae2b0358f62e6428639263fdda315776c61d5a40146c19e131c56479c001ad2825c435a18040e043f5bc0976243ccb9018d34198360040e42c03d194d4c09b431b32fc184af0ba2800309f1e22951edc706f6ccdb38b04addc2c86a00e1b4fb1af4529f0c648f0a32105e47b1f60ec01f5307b11c494510571581a9793bcac8f3bb462aeed8c3ab48028d833be6341bcc180035a5043816f3ec4e1a69a756046a5c83c1480184f8f1b8e0ddc5a181423badc07cb785b1be09c70027a401f69082f1da315146c19df31a56479dd8b130006b4a08702de1b4fb015b86341c321897c04da90580700081b8336980325c01c13c0185291507a5e6612866ac0dac907107600e2882b8ac0d62d12491e1453e18cea60f4bc9de1423badc07c6f8272401f656479dddb18768c5451b0677cc69d8b130006b4a08702de1b5c5a1805c1b003d8e0501ac12a7c31923c289793bc1bcc1800ea4505a9b8b70c1c0b7a182e5484830020108401500519083ca3a0d30b0684890a00882d1300701e84c0c90d3ac024f910f0000038f3166324208321700842c7a90d2a44242f9072a30749ec1a2e000087316632024f900206e0cc1c9748a21d6262580000e9a683c6904f4e600206e0601c93f8b60e2240600000e9ab83c6884ece00092ea7dcb8a6f2de9b8bdac10005d8bc1729066700293f10a4eccb9410564f43ac5a03113917450066001a5b4d6ae510a103732e014a089227e55c9e8f788c3989d9f206c0081c9438c87c4a19d528a0041d8036c280da427b6846941e989ea60f4d600b34e1a0d59e399a45a5a30895c044d798e3469f0d2a7d3529f8d8b0f790bddd8b137569000000996e294c70042126388589182e89e0d9716246718b0d78fc7324117c0d401c369c021a85d0898821e00083a18e3e344bb0092ea830b8a0a2e682cb79e07164adc490470a2a5c08896fc40dbd1026f02fdbb1292f277a619159823c25e8ae9720f25b08d96444e580cf95c04438884148078379832f6b05df31a,
0x123cc880fc241cb30839b2007371c1bcc0162e2c12dc50801a803b894941b42307108923c334820c51ec49b770f56cc40b7f0356ec17bbe634ac8f3bbc6321bcc1bb3628ead2000021c6ac5090c0065ccf180800aa3801a9321a7598712801278e570111480198b1a614205087800e3e048039bf13e0725c82c75690051b06766c51da315000c60d5cb725002002a8e006a4c869d621e0018b1a661c4a38f81235402c039bf012638d486934e1a0d28523462218ca2f96c236570111480184fa3514255cd7a299082523d893362c3dd9b1475690051b06000500b983d3588d40293f23e4f4ac9434c84ec7c44828316cbcc592f0d144c35606cd504ca7c04c9e46fd8f05ce1c0aa7b18770c6858108b2f811b790dec78725b53a14986dcb012c8401531008282c59c140624190ba0d356424aa52338307c9f20f25cc6cd451f2df2ece880444e024f95be210c5c1f145002e08765920e364050cb71dfd4c0521303243c0000701e1b003dba0349dcc332203ec801cb18059c7c1086b0b6df9250710686a805b8a06e68c2bb8808069c2b3800406a4369a50a971878cc2099710584c00bd6f0254b8039218aec8d0a123c332733b89d4ee9af4532104a47b1269fd612b23ceeed8c3ad622edd8b3b36281bcc1f8728a6c587bbe634ef18cbb462a000a017307a6b04fa353ded303cb4b18850caba7c04c9ec83a791bd6203f3800416f025cb9058c6513b2203f30839dc706e5140080548761cbeb8b04bd4c0510f000c7c11b1707cc543b86a00e9dcc371f0246a80586d08c1c4220073786a42ab7f03469c361a50d668c353770f4c3d214bf0616ec17cb70292d423cb30932c41ddb31032083148f0cc9ccee2753ba6bd14c841291ec49a7f584ac8f3bb462aef98d06f307e1ca29b161eeed8c3b3628ec589baf624eb588bab480000b983d358284ab80800689c049f221e0038f8120000198b004646c651380b3564a8d486934e1a0d28523462225c83c95c044d8b0f768c55d5a40000c64d71ac14a8bc86b4b18913d2cd872fac5c1f06a00e6a80586d08c6a42ab7f03469c361a50d668c354bf0616ec17cb70292cc24cb1077208311af4532104a47b1261bcc19b161eac8f3bbb630ecd8a3af624eb5888002e60f4d627d2861c05095700a4fcab93d1ee4ecab446194d0c6ccaf0ba2800309f47f335013611d5190f88a531251400f5307aead200a360cf217b8002800f4d69422ac3e62c03a2780141b0022767001d80328a004007522800e1a23552844f9ab83c34e1e53e14eb101f8b90090d401cbaa710da694b89cd2de7d8bc9de0e2569c002070e055bf81ab7812ee1829b760bc500063564a84f81c972031a683306c0081c99f14a3981ea4b8a20ac1d8032f6b043798356479dda315776c61d9b14146c1800176ea4c65221ad282568ce173129208461792b52141a0002ec5041b9aa6fce043895a0125d46c17133e5dc3217933a5cc4a16f1792342e4894732141a07034ec6060d54158e2020384440e001034c019710585c06136f0254b8038278030a10612f809b520b114415c5606a918072450e80f50c24111e90c4823f14492406f5307a5ed60ab23ceef18cbb862eed18a8a360ceed8c00035a5045203933e1f2dc9146f8bee5a053b085a5a422daa06ba4012562890c0200800689c049f262e1baa988a69669d8f865916336c70284f8099910674f6138bb0094e64d93b96a2e61413c8de4ea6cec907f91c096c814491816ec407e0d401cbaa710da694b89cd2de7d8bc9de89e4840380f21e0038f8b2700082de04a710102e20b07140dee30f170e056e18d097c04da90588ac0d58c0c1aa82b1a600c9700722882b56479dd8b134feb0bc39452f6b0437983768c55ddb1877cc69de3190006b4a0a4707227c381a742e41c5b90916d0984dc1c1c60038f319646c5801a272fb2087eb7f034c594e5bb1df618625525d72d8192b2,
0x12845d0b814027c4f12b00527e9889ea61276664001442845022ba522ac5050c00035a290a103d3de39e2ba630787600075263cd48a195303116c42b5606c4f89ea7c2a60d8010394824f4e603d3de0ec01945003d4c0571f03ad1413cb1076d2429cb508ed2c194b7028d30064b80961a9028714569dc9bd924265e451b812d8ac8f3f8728aed18abb3628ec589bad6220013db1e6466b450dbc2844f40293f09e4ec3044f0fb1249f94133e29408caf0bad1413cb1076d2c194b7028ecd8a3ad622ead200002886b4509422780e52099c2ee2a0b98a4904232450a06fe06add82f70e056e182956479dddb18766c500017863c9d850871456024b78bc2e2678b98622ea2564289e90e3b241846916168360072ee138bc8a36fe06add82f706422df9d370e056e18292f6b0437983f0e515591e7776c61dbb16766c500027b142e003507040a54da600c68a09cd600b3566d887800e3e0758f9b44f409ac78cd4f261d3aa48914254d781e96a11e5c04b3461aa5883b34a1ae5984934e1b25b8143521565f83070e056e18291400184f84a2f2778d8b0f4feb0bc394556479dddb18768c5451b06766c51d7b1275ac45d8b13f76ba4001440716f0521426461ac382724ec9f0ba9e948601113b1707cc543bb1805801c210009692da5cb2363c438d59b616682815106008834d59092a88446da0f25c42c48d2338307c9f5271c947cb7c1b1900107ab170dcc6060b1b35e434eb24601d55d765532ea02545a4322f1492e44e09e4f89ea450f090497d541960d80123f3ae0f4f7b4f2c0d2c191ac044ac56283b00692406f534832dc0a4bb3a401c2110f00084c0cf1f03aedd8b3b3628000a2038b78284a13230d65e13e27b63cd11a695301000c4d80938909c5bc233d44180210d3144245aa4718242d47b191ea014d7326429658e738e0e1728474c7048d6c245513915351645f0c31306a4480c04e802a4901a01c2110f001c7c0ea3f3ae4f4e603d3ded2c194b7028d2429cb508e0ec01f5348250415c5006690497a450f155065ab23cef098e3b1626ecd8a000288284a13230d69ed8f34469a6b41b93e27a01084a562163d48395321a94a13a2b83a4f40415162c89c87800000c8f8f00669a6b5a50046323d4a3a0e0544280220d51a424f4a0b40a41c18d1d5ab064b75195a905420b1535cc446e24636c024e210d2388446dc2338749c7210f00084c0c8004905098f71e47c9012213ba995419380535c6b50602aa5c71907b4f4162ce1599320c0112100e2122d48594d21e00109819000920a171e47c9012213b64e0150810c010918db12935c8f657011b666d9d5a4056479c0037614a4a40497709c9e81327726e9cc9b16f0a36483fc8e04a5e4ef17b583e1ca2a7f5840013e1720e01acb82744f05d1c5a470125c4319754e3210169793bc5ed608002e41c03596e70c5d9c0a450125c47f96f0a25dc32c921db23838c8b0b41b00386b0ff65c62d9306cd6c243570305e4ef45b07117c3097b5821bcc1800716e3d8fb860e05d09da7d2e40dd1400206ebd41c9430000e81e465ad2d80eda9627ed4ca0874488039209db486768a2801492034a19d847e75fa980a001c780290b4220f1231da52c5044793f29051400f530140038f10b284919209db52c4fc8b941120514009433b1d4c05000e3c42c1e246486768953182512e41e4b611aed18abb3628000d58a525001086a57212644858f520e54e13a2b84270a0e93d0105458b22764407d8e1616300b26104c9788fa5c01c00e03c87800e3e085df31a770c5dda3150006ac0209f3b20108595521217c8395184c26e0d228004020869d600e03c87800001c780232362e020a8805276cd4a08a227e75c9ea4528a004a19d8001d481e23f3ae03923a4748a76d219da4827651f9d84920340075207850cec25d2847be292ee0005118d34d694d381ea5316e4180242613642c7b109,
0x134e15a631819841326005e13c018d781e14a0f0d486d34a15109819e3e04803842362c3de131c77cc69de319146c1bddae956479dda3150006b18f0a0972470d620e0554a16f20d3090948f10800842ca3a0b44c43c002130320038f0056428408600820c6141520f28e834c2a130320038f210010828859470166ac1f1a30ae69c2b1a50a92dc77cc20993002f4b8038278033161ae28417c825f96e80d06c00edf8d306b39b6243cd873649f0132792949dc792752929cc8c10f001c7c591a90aa6bc0f0a515e6c587bb3628ef98d3bc632ed18a8a360cac8f386f3069fd6178728beed74bbb630000d607006ed29a624763c9ea5f17734c0184f81c14a29a5c86d35002cd7962356a0c5083034ea08d2a81346a01569bab86b2c51b06768c54d8b0f776c61591e70006b18f38697e5883e37c1396e48a48024b2d0db314486c880f8043b32dcd31aa01668c2b9a70ac6942a4c20993002f4b8038278030a13ecc5c7ec8308c1b00386b39a6bc0f0a515e6a42a90f001c7c592b23ceec5899b161eef98d3bc632ed18a8a360c1bcc1fbb5d2eed8c0003581c01ba4763c5dd3ed886fd2f8d309f700082428a7b7812d8ca279726d9911f600a90d8a87735402cd386c34a1acd186a96e0525a8479661265883b00e03c87800e3e2c9591e7768c54d8b0f766c51d8b1375ec49d6b110006b01ba4763c5dd3ed883506b836b161427d838b8a06f64c1b5c60e6d5c664c303f23c33d5f12eac8f3bbe6340001ba472ee9f4368a1356c88fb037b8c1cdc582598607e478676466d8d500b34e1b0d286b3461aa5c04b96e0525a8479661265883b1400184f84ab7a081c087e352154d781e14a2bd591e777cc68d8b0f768c55d9b14762c4dd7b1275ac4451b06f76ba5ddb180006b08731e2ef6225f06b39a0993b8f24e6460bb0092e65393e8794f23793a9b3b101f8351a52ea9c4b89cd2de7d8bc9de0e28ad3da13700081c38156a604dbf81ab7812ee182997e0c2dd82f9720312300e140485a683348a1d01b15a07a7bc528e607600d2480d8a20ad1f8a248223d21890ea602b8f81200e1093fac2f0e514bdac156479dda315776c61d9b14000c78a114135a484ce1794e65ccd09772992084648a140001bf35270c9e838a2b3385dc541733432084648a1401c0d286b0fee281bdc60e730c0bb5719964c55d5f12ec8c9e979146dfc0d5bb05ee1c0adc305228090ab23ceef98d78728aeed8c3b36280018f14135a0dd23a7b42601c369a50de60c0014135a1a8381a51cc0f4c48002826b4528e60040e4cf83d3de0001d1422826b41b0a42b40184f81c14a2365c80c96e57da68336968ba279218a20ac51b06768c55d9b14000504d68a006e48483d880fcc64ad06a00e9143a06d34a5012b13f4b00d8010394824f52b83d3de5c52a9754e2e00105bc27a50ca997709c1c515b8702ad4c09b7b0f629408dc30532fc185b70e52bc2e9791460ec01945003d4c0571f03a9dc9bd924261bcc1ab23cfe1ca2bab480eed8c3af6240013db1e6466b45093d4945c804b880805bcf25c41629f41b4c102cd5c0c35507516c42c593345e451f53015c7c0eb7f0356ec1797709c5ed60ab23ceef18cf8728aecd8a0004f764cd68a10e05d0b803727e9600496f4885cd2538e0e0e20205ca11d71058cc70493040b35b090d541d0364f317c5c4591f25e45183b007d4c0571f03ad0c6ccaf0bade437db5104d1c80cb3092dfc0d5bb05e5dc2717b582ac8f3bc2638ef18cf8728aecd8a3af624eb588bab4800013d9ad1421c0ba17027a95c0386b04a1b42348f0cd208311720125bd2238e0e0e281bdca11d71839cc704930c0bb5b090d5ce045f0c20d80113a00a0e5209791460ec01945003d4c0571f03ad1413cb1076de437db5104dfc0d5bb05e5dc2703d3de29408caf0ba1bcc197b582ac8f3bc2638ef98d3ab481e1ca2bb3628eb5888004f66b450870,
0x11545bc43c8b0b563c1748308d61c4ed832f71fc75d8108b1f4459af03ce1c0a9a90aadfc0d1a70d8dec3d9a50d6de4379a30d429408dc30532fc185bb05f2dc0a5b70e52cc24db51052c41dcaf0ba51400f53015c7c090075ca5e4ef3c2638ac8f39b161e9fd6178728a5ed60fbb5d2ead203bb630ecd8a3af624eb58880064c5012314227c1c0368a12f623a63824b961c0d600b71e3b4d596692649d938c98565eacb8c56b61222f8b8216a589e00527e48c9d92228a004d186a9620ecd286b966124d386c96e050d485597e0c0d781e14a0465785d00402002a4362a4964089c6fa1f2dc8ee00e03c869d60124298b8fd906119bf81ab760bd879f38f68c9bb87ab662048780006c5c0a19536a60a2c782e63e1964585a70e056e1829ea6029e131c56479cd8b0f776c61d5a40766c51d8b13f76ba5d7b1275ac440071e0da284bba7d28091a28184008424f59073260008710c2150acbd07071e3b6e508e92649e638da56479de131c0001b450977b2c6ad9316601c91cd32450e8d341983d1946b4d2a4312090447a3f14514415c4712492406cbf060d0cb357f2f4ddc3d5b3102d2c620362e050ca9b53050c7c32a7c04c9ec271760125bc43c7d1165e4ef17512b22c2d1730c520c231711771fc75a7315560422b790df6d4412771bb61c4eb7f0356ec17a791bf63c1738702b70c14a752d160cbdb7b0f76dc3906c00e9fd6106f306ac8f3baf624eed8c3b3628eb588f8728a5ed60bab480000387520d4284a08920040e42c03d1951581ac47124500b803b006d4c1458f05ce1c0adc3052d0cb357f2f4ddc3d5b3102ac8f3bab480eed8c000ea42853e86d2840d8b80e70780081c9708ae9481d80328a005a9828b1e0b9c3815b860a5591e7776c60007521429f436836280508b80052761809f84f27a9e62493f89e1f5a3a1068a261a1966696312c197bb02116bf97ab0e2741d80328a005bb87ab66205bc86fb6a209bd87bb6e1c9bf81ab760bd591e7766c51d7b1275ac45d5a40001d4850a7d06c500a10390da5c13814106b140564570b00e0010371d155460d5d184919483603b7190f883d4a650ca9b54132d3d58345130d0cb334b188d303cb5305164050d8b5fd60422d7f2f561c4ed8813f63c1727c04c1b003a7b09c1ac2d87114121453c8d1fd22c542792949dc792752929cc8c1762e0e11105c06152f4b0b88080c756d5c4163495494c107284015568514c8472a0d308cb10ac2523ce38381080097284738004083d0390b2ab31c6d5bc0974a970426136c9c79cb936cc6513a130320ec0194500292406f5301482d131733c60080400701e434eb10f001c7c10cb508ec3cfecaf0baddc3d5b3102de437db5104dec3ddb70e4c5c1f4b7028dfc0d5bb05ec6cd44bb3a4e0c845bf3a6c7c11cbf060e1c0adc30522800309f3b22949427f5841bcc1f8728aac8f3bb862eef18cbc2638ed18abbb63028d833b762cecd8a3af624eb588bab480ec58980035641804004646304029411f44fd3013d4be4ed2f4591d31557783800450cec3514e4d54d10373040f48d9783392342e489473208460702a40ec01945003d4c0571f042000d58032e4de1bd37e70ce05c7b8970a5d8b80092de910b8a552ea9c4bc9de2f6b04001726f0de9c338171e5d83815229e434a91090bf0488541a2e00008730e62c024850042127ac859558543261309b004020869d621e0038f81200001802327646418040f301000c4d80921509c5bc131e60000330e008c8c838b70125d5061734165bcf01714145e4ef389208e0444b851521c4421ae0166a4349a50a4dd8949ab251304784bd15d2b8088a400c27c0e1a740268d004b92385ed609b161eef18cbb862eead200a360ced18a800358c78bb0a03860a9069ad41e81e971c6a54b85058b385664e138b720c614049c421a471088db84670e938e464c3699101f6400e4021d935402cd1857,
0x18b02b6ad8430700092092f06e3a122a9faa8a76ae8c2a9a58d2320763041ec409f6a604dad0246ac05daa016700081a600c97e342631819841326005eb7812a5c01c13c01852984358089588f71420a6e5224b8c88ee22cdb84056da9b871c8f1c523a7105fdc305a6f28de4927591c68e460d8914256428768fa354bc8a300e03c1d803492036c0a0f8c87c62ba5228a0051f9d7ea602b8f81d56479dd9b14762c4dddb18784c71df31a778c65da315146c1bc39450001b53db204f8c40a014227c0f0ba8a301c90c98a450f090497d5c1d1550658360040e4fd83b00692406a3f3ae003a91402840f1a6b556aed6da924640e4c122193ab610c007522805081e3556aed6da92460727ec0309f0942951edbd2716cd0d34d158d0d745550f152d4ca4432691c6155c15b1647cc510eb11c7b93c00a0e0d393b380d146335a276d50b6b562126bcef83b006514008a360ced18afbb5d2003a93202805089f03cb69716e3dcb140ac47b80b35e2fcd285235a610d48a63564a0d38b434620e580cf95c0445200613e2c2e2840712286c89346424b41ea031421c956a1d556af6e82d3b6c1ee2ba528c87c5ca1806f43aca19e627e62ca09e59307ee4695e8fc2ed539b7b6a6e0bc9de0e206e3e88b62230ec084507600ca2801ea602b8f81d362c3dd6b1175690051b06778c65591e775ec480006d4f8de13d97125a0108391d21a7a08598d212542129738286f40412d21e0038f81d0001b53db102e25009f142078c849680e48693522b512780149d8b5482a3084004216a59238e14206148383182a104020080064b4869d600e03c8780028a0052480d8f62e450872b6c1edbd0eb8fc2ed1f9d7ea602b8f81d75ec49591e70001b53db102e25009f142078c840412d5a0ac0113611d46b4ab4643e2514008004f85e3a91402857441ea030e0e3c76dca3a965d0a09e00cc9c648a52530acbd37746642c7b57f41b09072b0f1351ec5cc931fe284395b60f6de875c7e17704c7a10f001c7c0eab23cef098e0a360cebd890000da9ecb8b2121800c969c768869c1b00207210da98136ac05daa01635802cd582334615cd38563521b4d285497e3426104c98017a5c01c13c018d781e14a4a5bba33afe835878e1b840568b92d70c0b908185ab40fec71b420e0c58f1f682a1041d803ea602a098f421a75887800e3e076a6963362c3dddb1877cc69de319768c5451b06f76ba5591e70001b53db108f45009f142140c84042470780147095e2e0026460a12ee3c8baa492e661ac896a2de21cbc9de0e206e3e88b2f6b07c39450001b5bc3894ee7f47990716e00003008646c9d870041e66148383142236e0a841a4e390869d6001c798831e010c84029f60624190bb1851d054209093520100400313401c07c131e8434eb10f0000038f31062c0218794f29e4247a00021c432098f404c9ed07a795569fd610004f8c41392744ed604f58092ee358ba8d52f6b04001782dcc40b81728fa74c3e37c2216e48a5842d32d029b483984f00293b380d14e69433b00f48693f09f13c3eb4b3880ec01945003d4c1eb4c0192e00e35602f308262b23ceec589bbe634ed18a80035a0e44f9400da9f48686f6f0116da9d0b002625802756479dd6b110006b44f86d4fad14e681a6fc276dd8efb0c3125b03256479dd9b140006b44f86d4fad2ce200e48645d2094827c0149e9a627664ca28014920351f9d7001d49aab576b6500a103c072911231932629080755c15a905234591f292406a3f3ae003a93550780e52224627a6980724154690cb2d6221f5788745f0c316c1c000490d5dada3e0729112313b3260081c94306e729b0a036a4a126691697c2bde42f7776c600003a8cb158d683c14a610474c704972c381ac016e3c769ab2cd65c62b5b09117c3093a00a4f43a8362e1140c227c04d24c93a7b09c5d80497512a9e46f9730c49dc6ea752d05c45da73,
0x10805c47fa7556971058c92223658e74c1072e38383214557284752935931c6d27b1569dc9ba7326c838153271936483fa0b1670acbd38a06e4190b90b42d7183990916c8448320d40d30c0fc1c1c7480b932336cc60164b80976f41038148a5bc7d9793bce1c0adc305284c0ca4901bd4c051733c6434eb00201001521b150ef2d423809214c5c1f4b702843c0071f02401c2127f585e1ca297b582ac8f3bbc632f098e3be634ed18abb3628ec589bbb63000035976142c79871ab0e02881c13a1f31680c4580740d8010393f60f473c574a40ec01945002003a93526aed6daa94248c500bf0612743e62f10f8b02b41c00207a39e2ba522824f01b8cc48a4c2ae8c2ac64caaf897ab6a781d80328a004a1953ea602b8f81200e1080031e644c99903526aed6daaa472c40081c85807a92e2b0350000e9a924406c5049e0f364407d930da9841ce6308eb8e0dee5870716095c7a4491e145bc86fb6a2080490a62e0fa5b81421e0038f81277cc69e131c56479dd9b1475ac440006b142c38031ab0081c0b78fb0125d45d1711725bc7d97b582000bb1722f11ec5c9de2f002438a342ea2e8b98932e22e4b78fb8f4164bdac10001acbb3770b251c8500441689883a042126a40189a8263d1bd102702225c592b70a2a5bc0bf6fc40c38a344224f18708621a758d700b8f41640498e3521a4d386834a148d18886ec4a4d59289864565e8ae9720f25b08d96444e580cf95c0445212a63c2bc87800e3e344d8b0f77cc69dc317768c55d9b1475ec49d6b117569000006b358278bb8af0166ac119a90aa69c361a50d668c354bf0612dc0a4b30932c41d8a000c6bc0f1b161eeed8c3b3628ebd893ad62228d837bb5d2ac8f38003582798f8a425412ede8209720b1c082d35402e428a734e1b0d286b3461a98c92a96e052598499620ec5000635e078528af3521565f96270e5fa458a8768c55591e7362c3dd9b1475ec49d6b11146c1bddae9776c600006b358278bbb1e15e0149f99a27a3e4001442845009d4591f2102e20b171251260816b22265591e7778c640006b4fa6b450b542fe0149f92327648800144278508a04502460dee30737160966181f91e19d919b69704a8d500b34e1b0d286b3461aa5b81496a11e598499620ec87800e3e344d485535e078528af97e589c397e9162a1591e777cc68d8b0f766c51d8b1375ec49d6b11f76ba5ddb180005dc35b1e358c645092a0125dc5416f3405c4cd9731f85ed608002f05d18f47d9164bc049713365dc321731285bdab47c0372141a27a2fe1c0979753421b47bb800416f02537d0f96e48a4b40a6d20ba44c1a85ed60ab23ceec589bb462a000a07522840f0d6f1e48e0e58f34d6404f89d89f646de18c9784f8e1c7b8070d60b43881b90a1da3e8d50de60c003816f01b0ba9a11785b8049713365cc4a1772991f00dc850681c097b800416f02517b582ac8f3bb462a0004fb782f09f1c386c4f45d0bfa472e6140b88634f23793aab191816e4202db101fac72ff0d401dc0020b78129c4040b882c1c5037b8c3c43798356479ddf31a778c65da31500027d3e3870d85d03812f2a84200210b12307c9f10d32441c8ec1b190c6cd7c2538ac5c375574620107ad53114d3cb034b0652ece8cb71df6f8845ba034e087637e495218ae9720125dca517530e9e01327b1ee9d5569712b89cc550710365bc43d852212044e58108b1f445a773fa01c0790f000e20205c4160edd8b3b3628ac8f397b583e1ca2a7f584ef18c8002805081e1ade3c91c1cb1e69ac809f09f646de1be3192f09f1c386d1ee024b99a12ea28e453002ee139888c3b1eac8bdac1f0e514001402840f18f32027c5e13e3870db600b70702e09ec7b81ab763bdbf09d96c0cac31b16943d58b22700a6baa8a9b62a846c29106fa1f2dc91464c4c99109796814eb110fabc439a41748be1862d8388983509d00527a3e58f83f,
0x1b8ce2c7303756479c0038ab8e0dc202b23ce001c45c5080055591e7001709c3815210ac8f3800b7ce0c7196c56479c005bc7022a0102b23ce001c05bd040069591e70016e9bf81a0f8ac8f3800b70df43e07b56479c005b66f61ec37ab23ce002da3790de6e1591e7000de2da87a0f4ac8f3800b64ddc360264feb08002744f49d9392784f8098059b161e000d11a63546a0d61a435c02c0497b582000ba1702f05c8bb16e01201851b060002905009e00c01c379830001b03507000e6122ba528c87c4a19d82823981e98907600ca2801001d48d68a50d66521890b2100100100821651c0290c4168999690020e8124c9800d801d089886f4409c088972a4b1c592b70a2a5bc0bf6fc40c3888421a758d700b012638d486934a148d3a01346801bb12999a45a6191597a2ba5b08d96444e580cf95c0465c91c2ec70c52006142154d58a80d61644f8a221e0029a2954260678f81200e10837983362c3de42f777cc69dc317766c51d7b1275ac45d5a40146c180027d63c6b03500b35e078d485534e1b0d286b3461a85281197e0c25b8149661265883b95e174d8b0ff76ba5591e7756901ddb18766c51d7b1275ac44001ac3542842a8b720c305910a800a90c0490a62e0f98a87761e90a5b81496a11c5000635e0785292821e0038f81200e1083585913e289d9b14762c4c51b06f76ba5591e70009f58f1ac3562a04293e00b1680c13d3984ece035606cd303c83d1cf64838d8813f15d290362e123c33c8514e50ca9976012d4c143492d2d144c16f10f63c1758522160422c7d1165d5389714aa5044906c00e5e4ef0711c6e00105bc0972e416319150e281bdc60e730c0f83b00651400f53020de437db5104dec3ddb70e4df43e5b91dce1c0adc30525ccf190d3ac00804005486c543bcb508e0248531707d2dc0a10f001c7c090070845ed6086f306ac8f3bb462aef98d3b3628ec589bbb630ebd893ad6220013eb1e0d46ac50b0e6442a0919412484f4acc5139316ce583800450cec3573480dcc103d236d34ce97825e5d46ac8506923c4047c0372285003b00651400800ea4c78d5b7870c00dc5b810e238c0293d4ca4ec7c1414d04fd33c5d5e716474c5f5e80e0011433b0d6d3bb594e8d54d10373040f48d97825e5d46ac9322524581c8d0b91f00dc8a1401c057977150e3167388081721865c416331543cc1072e38383255c6c85155ca11d4b54a52935931c6d20e054c9c64a0b1670acbd10642e42d0b10916c8448320d40d07071d202e40ec01945003d4c08213032de437db5104df43e5b91dce1c0adc30525ccf190d3ac00804005486c543bcb508e0248531707d2dc0a10f001c7c09007084ac8f3bc0636ef18cbc2638ecd8a3b1626eed8c3ad6220013eb1e0d46ac50b0e644c64540092ea254b895c91616a4089c2de910360072f2778bdac10de60c0006a6f0df1c317271e5d8380af2fc91cb11432a6d581b354132d6862b5305164838d90143658b358f05c5044906c00e1c45048b15123c33c8d1fdd4c0838702b70c14b8a06f71839cc303ee20205c41633041c86f306ac8f3bbc632ef98d3bb6300013eb1e0d46ac50b2264cc80bb8a803ec8cdb1aa0172dc0a4b508e6bc0f1a30ae69c2b0a02382941e1a90da6942a4c20993002f4b803843c0071f02401c211b161eecd8a3b1627eed74ab23ceed18abbe634ef18c80063c6b04f8a2420d1936a7c3c560d7d1781731f91c47a0881c0511733c6434eb00201002485005486c5c1f3150ee43c001aa017c7c091a90aa69c3637b0f6694359a30d401c2130f4852fc184b70292d423db70e52cc24cb1076c7c950a000c6bc0f0a5252ddc2c97715feed748a360ceb588baf624ec589bb3628eed8c2b23ce6c5878000d66b04f0590e89100703d2f090c4824111e8fc514581f4500bf2472c450ca9b54132d6862b5606cd4c1427c04d63c66a7930f2284ad902885d004b88,
0x1b7812aa69400da4344f0060700085081406e65e5b0324ee4dda5164b245adab1962825681e9ef286329a617d3562593d8c39627fec093307600ca2801ea60400027d1486b588b44188024b98622ea254b895c2ee56cb788790611a4585a9022723e88b0d801cbc9de0d61fc38a2b7140ddc38156a604dbf81a6fa1f1bc86fb8c1cee182997e0c2dd82fb723bada8821400184f84c98605ec98360009f4521ad6229e9ab1960660d8ad4510560001d0a435ad34a11412b46561890b21401001008212854839ed00a43196a6b8ca3a9b02029986084f006142176570d968432a2399661e6b69a29521a7590981921e0000380f6325d81e1d80127578fb31001d48521ad69a50c6500800aa380189a00e03e098f421a75887800001c780431861e6b4049730c45dcad96f10f20c2347d1161b0039793bc1ac3f1714aa5d538871456e001038702ad4c09b7f034dec3db790df6f025dc30532fc185bb05f6dc395b51042800309f0392e4065890f20013e8a435ac453d34c2fa0622d88506c0089f0050729049e9cc69214e5a8471400184f85e982059aa96428a0049d9c007a7bc1d803001d48521ad622d11a5357280509a69642ed1412d03c3b0003a934d63250cbb0ac8a21d6aa8782780152200e4826c1238dc27e13d21964ab82b6a694089e1f6a988a0700081b83a8b23e49d9c047e75c1e9ef07600ca280149203400752148d35aab576226b5a234a280508b22366f21bec0098b6a421a21ff0009f44f86b8fa6b65895f054834d6a0b1674b8e310630b0acbd2111b6434eb20f25c42c48d271c8024f951f2df06c6400444ec5c7eb2624ec8833b201fcc60539760125bc289750ec5c431c832fb24888c8e04b2302dc8405a5cd2506a00e5e4ef07135cdfc0d06d389618625bb1ded28af90f00084c0cf1f02401c213800416f0253880817105838a06f71878b8e0e1728bc5922d6d580bcc20989dcb559026ad500b4c00bc6b0350004fac78d509f96e31055a7a298c8cfc97633923c404821185cc52179320e281bdc61e2000d509fb269d9bf07135c079591e7f76ba4000a435e078effbb5d2001589af358d0fddae9000abcd694509de1ca28000e05dd3d84e295e1ca28004f25dca50f2f0e514002772ee3c8a4f8728a0013a977292463c39450009ccbb91830fe1ca28000e05d53c987493e1ca28004ee5d4d1248f0e514002752ea6759c78728a0013997533661bc39450001c0b9a7730c777c39450009d4b999a3b9e1ca28004e65ccca337f0e514000704ea5c4c4b36f0e514002732e26108b3c85ee002668a522cc39e42f70017404f98347ef217b80099827cc130d78cc74004ca13e604473c263800050dca98c238ea3c2638002e509f2f0605e131c0013184f972616f018d80098827cb811577cc68004c314a45439bbe63400050dc69841cc78bbe634002e309f1e2131df31a0013084f84c1e0ef18c800982294780b1778c64000a1981710588b0778c64005c413e2c02f3bc6320026009f0bc0a5ddb18000286e1829060eed8c0001432fc180d0776c600009fb872fc680ae770c5c004bd14a2b91f3b862e0025e09f2d8749dbb160002865d9663a2edd8b00013f6fe5d962078ed18a8009722941e04b768c54000a1b792e02584a768c54005bc13e1280e3b462a0025c09f038235d9b140012d85288d05eecd8a0001436ec17814766c50000a196e05077bb36280004fcb7b763bc773b162600050db91dc11dd8b130002865a847228ec58980013f2d6dc914226ebd890009642948987275ec48000a1b6e1c824baf62400050cb3092c1dd7b1200027e59db724633dd6b110012c0528cf104eb5888001436d44103b75ac44000a19620ece83ad6220004fcb1b6a42008bab480002570a5022205d5a40000286d98810baead200001432bc2ead256479c00394ba23ed122b23ce002e538f1f41c1591e7000e3ae5870446ac8f3800,
0x171228660816b22265aa83a8b23e436007282694a28012867601b05d07a4dda28279620ec3881b8fa359888c46f21beda8821400184f90d14a1afa981091a3f9908a70009f4d69772741a86c8070d65fc3697b6aa0e92389727e2162c8f9abc3322d018276701ab0b62824864786763eb71918b78467a9938c920c0121597a2163d88491e8483958789a004020028a78263d0869d60125a81d80328a00487800e3e048038c72867601b05d07a4dda28279620ec3881b8fa359888c46f21beda8821400184f90d14a1afa98100009f4d697764229c38b8a06e1b003dc60e61ac9acc302f64c1b0a000c27c868a50d7d4c080004fa6b43848e6ac2d92093d4f20e00103b00651400b431b32bc2eb472032cc249433b0003a91ad1420f01b05d0040e5208374984f4e634c0192e025dbd040e0416c8514ec6548c1d16c4200210b26cd589ab542fe1a803d2120c1b42d21030b22832907062c78fb4150820ec0194500243c003490a72d423b530272fc1838702b70c149433b00f49bb4504f2c41d8710371f46b3790df6d4410a000c27c8690d3ac024b571f02401c63b1118829435f530200013e9ad2eec84028a73dd120a09422ac5050c00035a2918834407a4dc1a9401f315cbbc580740d8010390875681f93b380918ed1433b00ec01945002003a971e688d4802b1f422d55ab90b0784d81bdc60e6e2c3fcc302f64c1b0a000c27c868a50d7d4c080004fa6b435b5626a3e49d8388b00ea2d01806c0081c9640085440496a62c531910676403f98c0a791c0964605b9080b4350070e24dcbb1360da434a095a07a7bec8135286329c50376ac05dc40406a8059c0020698032e30f1984132e20b098017ade04a9700701d80328a0078f81200e31d888c414a1afa98100009f4d689f21a0108391d21a7a08598d212542129738286f487800e3e048038c7000c41908092d4055c30cdb86342c702897c04da9043ab40fd231da2140108485f83438a8f8c09141950818563c7d8869d60126f48383182a10487800e3e048038c707a7bca18ca6980325c01c62c5319106791c095c5037b8c3c5900fe91816d8c0a79080b4350070e24dec81356a805a6005e710102e20b0700082de04a2ec4d83690d6223105286bea60400027d35a27c1c8052c8a469090683a2d908185210010838312162460a841836320869d600889c049f221e0038f81200e31c00310632c8591b162984d1908bd4f45324685c000e26c89770e24dd3345c5e44f8d3836004d14e683921ad500b4c00bcd580bcc2098d61444c42e00f4f79412b450c6534c0192e00e0a50d60ec01f530200013e9ad13e1b486af86f057c35007b024cda28279624dd888c414a1afa9810700082de04a710102e20b071c1c2e51780e259139936b245ad3b96ab204d5aa0169801793c8de4ea6cec42af6980325c01c7140dee30f16ac05e6104c0009f4d689f2ec1b09b0092f2690ba9e12e252cb791991e200b98a4000d5dc5a744f09d9391760e2590e99793205c4a596f2325cc5247c0361c0afb790df6d4841ab3fce00105bc094e20205c4160e38385ca2f00018809f4e89d9391760d92c49b8092f2690b894b2de466478802e62903815f4e64d8ba9a1b245adbc86f2ee4ddc70707140ddab017710101c0020b6a420369cdb945e2e30f1984132e20b0b781284f0064ee59d3aa0e1420eec009896009da20c40002913e9ad622310049730a05c431c8c0b72101696f4881a8039793bc5d4d08000d8e05c4b8f2ecde03815f0b92305e87009cc809a27a26ee20205c41616409ab5402d3002f0004fa6b588cb113e1b0bb9372be1a803c7c2b61c4a60004fa6b588cb113e1b13d17726e194bb009916334b78512ea1d8b886370e056470259080b6e18d02e6928350072f277ac702897c04c389ae6a47edbf81a6b4091c5037710101aa016700081238dc63c312dd8ef98c5cae30f1b882c26005e,
0x19841326005e970070001ac35427c0f0340e001e420640da169c00206300b1c3815b7812a5c01cb863404f12a97c08c529280d60ce4506563c1a8d68490009f4bb9ab0b41bdbc236b6a4223e15b96025988079b00261a20332ec024bc9de2de144b98500e20d0ba8762e218cd500b91c0964605b9080b4d781e7140dcd1857710100d38567000805283c3521b4d2854b8c3c66104cb882c26005eb7812a5c01c13c164d68490009f4358330040e42183738f5681fd4d2c6918ed10a0084242fc1a1c547c6021030a434eb107062024b53162990542083b006010ecb20072c880f90f001c7c1083d1d5190f89432ecd303cd880fcc6016145003d4c0836036b670e7b941f7740c1b5305163c66b8702b70c684be0466a8059af03c2941e1a50a86a436cb803869c2b4c00bc68c2bcc2099228329760125cc2848c0b6e20205c41605d43b1793bc1c41a16f0a323812b8a06f718789710c721016b800416f02509e0b2c78351ad092d10198004fa1ad8807940e91c6e14106b534a04570b00e001037056c405393b3800ec01b54133640a235606d6483fb5a18b658e738e0e1728bc03d1d5190f89432ecd303cd880fcc6016145003d4c0836036b670e7b941f7740c1b5305163c66b8702b70c684be0466a8059af03c2941e1a50a86a436cb803869c2b4c00bc68c2bcc2099228329760125cc2848c0b6e20205c41605d43b1793bc1c41a16f0a323812b8a06f718789710c721016b800416f02509e0b2c78351ad0920013e86b6880cc7c9410571601d450066000a234d6aa5089d0370568960a950a326a8840044206148780021a7580071e00ac85888082144185b05f2100120d0e22164da8f8c0420614869d620e0c40496a62c5320a8416a8266c81446ac0dac907f0087659003964407c87800e3e0841e8ea8c87c4a19766981e6c407e6300b0a2801ea6041b01b5b3873dca0fbba060da9828b1e335c3815b863425f02335402cd781e14a0f0d28543521b65c01c34e15a6005e34615e6104c914194bb0092e61424605b710102e20b02ea1d8bc9de0e20d0b785191c095c5037b8c3c4b88639080b5c0020b781284f05963c1a8d68490009f435b4462029c1fa4601d56cbba450e8c7890c5606a904d81401f357074458074d50bf86a12a1c46ca432cb5786613b380d585b17714e0d82ea3f3ae50cec03d26e9e46fa771ba9d4b427315563d59d8736560d56581266e1c0ab53026dfc0d34b064dec3db47202de437b4504f70c14cbf0616ec17cb70296dc394b30936d4414b10762800309f21ac44620a50d60ec0194500292406f530200013e9ad0927d0bc0098f806cba9e12e252cb79192e6290003446f09c93a2764f05d8388d90125d44a9730c45c45d96f10f22c2d48308d1fc75c7d1161b0039793bc001bc37a6fce18bb06a0e02541235b56b3184759760972c3806c00ee3c6b0711012385b38a06f7183986b26b30c0bb790df6d44137d0f96e47738702b70c148a000c27c868a50d7d4c0817714e0013e9ad6ac2d8fa1780131f00d96f2325cc5207016c5d4d197117cde437db51049cc55581266d1413cb10769dc6ed87364d2c194b70282800309f21a29435f530205dc538004fa6b5ab48e16c2bc388802e6198003786f8e18bb06a716e3e478d61dae383849324f728473271e731c1259718a01521809214d6c2431f0cac5c7eb1524ac3cf9c5f0c322c2d48308d2044e47b464c883393a1b21b003c8e16c1ac9ab5714e1c40dc7d1ac43c0071f02401c63b770d96cc40b790df6d44137d0f96e47737f0356ec17b8702b70c148360ba0f49bb4504f2c41db111882800309f21a29435f530200013e9ad2ee29c072450e891c612413605007cd5c1d11601d3542fe1a86ca432cb5786613b3800ec01945002924069433b08fceb8360ba0f49bb4504f2c41db111882800309f21a29435f53020c84538004fa6b4bbb5714e102e20b1,
0x14862412088f8ac0d51f9d76a60a2c782e0d801c388ce9309e1b01db8c87c4a19d828a006b428a4920341e85a07600fa9810658416661827283eee81830d60cdc3815b863425f02313c4a8529283541598f06a35a1240027d282194072432629149824141091c6e55c15b56c21d5145b534a00380040dc1d3450ae8fcebb5305163c173492d36148835413364050c8d0a05c857b7d0f96e48a4b40eec50b741831e418328043b25dc2a38e0e1728bc3790df6d4844b012cc402fb8702b70c684be0461b00387119d2613c3603b7190f89433b051400d685149240683d0b40ec01f53020cb082ccc304e507ddd03061ac19b880817105809e254294941aa0acc78351ad0920013e90a8b017c02109322434c9421385094b980816c43c0071f042010ecb1c2c32f0b63200733002f09e2542949431e0d46b4249aa0acc402f8004fa428830651c506c2fd1f1804200221030a434eb107062024b53162990542090f001c7c108043b2c60164b8038c801ccc00bcc880fcc2098278950a5250c78351ad0926a82b0004fa4298805f1c506c2fb1629947c60108008c445b21030a434eb0090da41c3290b0b443c0071f042010ecb180592e00e3200733002f32203f3082609e2542949431e0d46b4249aa0ac0013e83d0b40108499121a64a109c284a5cc87800e3e0858e1619785b1900399801784f12a14a4a18f06a35a124d5056216168838650009f41e8090da024ba9a32e22f8bc91b2de466478d60e02bdbe87c6f21bedc914b6a4225a0779602598a16e6201060c18f8280c4358332ee150021d970e056e18d097c08dc5037b8c3c5c7070b945e04f12a14a4a0d505663c1a9398aab024ccb9a3528234e2414168a15cd68490009f41e9070caa92b32a547cd2d23296274014a19ee6228968c9aa42051c0497162c321059468342460a98d28a007a9810e3e084021d9654a266518113c4a85292863c1a8d68493541589e95827e47ca08d3890505a28570009f41e90b0b4948a19f02824922b0e78b65e41e0656ac0dac907191e144b70096a60a0b899eb1e0ba438ec2ea9c4360072e6928bc9de0e2169c18e3b7e58a5d1a86344fa0f2542140108485f834389bf81aa3e302dd8ef420614869d696c0f8838310125a98b14c82a10588896962422da06f6f015d3b967b00260a2801ea6040358332ee15087800e3e084021d970e056e18d097c08d8c02c970071c0020b7812990039980179c4040b882c19101f984131c5037b8c3c44f12a14a4a0d505663c1a8d68490009f5a28570040e42183738f5681fd4d2c6918ed03b007d4c0810a0084242fc1a1c547c6021030a41c18c15082010ec90d3ac024b510f001c7c10b5305163c1706c00e1c42d37f0356ec77cb607cc58a631112d2c4845b40dec801ccc00bcc880fcc2098c60164b8038de02ba772cf6004c1770a81ac19b8702b70c684be046278950a52506a82b31e0d46b4248004fad141e0653385e5364821191f57c973148000bb3454ecde5bf0710b47c6329db2867601e91b2f0025b0a782de6824c8ce914280b894b2e6290ba9a10e001c3684507600ca28010d60ccbb85470e056e18d097c08dc0020b78129ca0fbba060eb428a6584166618213c4a85292863c1a8d68493541592480dea60413aa0e4ee59c0027db02de02b8092ea830b9a0b2de780b8a0a2f2779c4904702225c28a90e2210d700b3521a4d386834a148d18886ec4a6608f097a2ba5c83c95c0445200613e0785085535a124bb8540009f4d505642a4200230f35a42ca3b190c882d1332d2012144f107409264c006c00e844c437a204e0444b95258e2c95b85152de05fb7e2061c44210d3ac6b80580931c6a4349a70d0694291a3110dd894ccd22d30c8acbd15d2e41e4b611b2c889cb019f2b8088a400c27c0f0a10aa6ac2d10f001c7c689ad0921ac198004fa5dc2a01e35c02cd185734e1585283c3521b4d2854,
0x1022290030a107cab5112a944371c1c8360040e4249af358ac01114500250cec75309a9f4081790a20001e13a074278d603918241c5b8054860248510f000c880f807378c5c1f31f047c7c10b150ef30839b0f4846a82acbf0612dc0a4b508e000d61aeb8c2841f17a854324858f664c36a120e598c23990039b964ee600b16b6122e296d8be2e1aa9a7278014a08572e678c0100821a75802a430124288780062e0fb8f82162a1dda28c66222580384261e908d505596e0525a847b6a20a5883b63e4a85000614a1509f8855526e62d018b6e159ab1095564e9538e00d6164d79ac07212558022286760a28012f21453e8100000f09d75213c6b01bdc707206e3e9d30e0248b89e52de631bc86fb6a208bc8514fa040007520d42858817228215c059a90d2694529a716868c419ab2512b8088003586b9532aa5502942a00b3521a4d28a534e2d0d18833564a25701114801850829b844e5a90588ac0d4a000527a4822594268eaf9549b9b6e1589f84f89e1f5a5a1fb761515593a54e382e304935e6b00013a2885084f1ac5620e42480b34a148d38b4352298d18833564a2570111480185087255a875538e05564e80009e3586bae3db70ac02cd38b4352298d28a534620cd59281480185082f55a87954ac054e3815593a000278d61aeb8f6ec2a1e20e07793e8100005e42880b34e1a0d48a634a294d18833564a2570111480185082f54eafedd21f6941f62704f27c014a092427a5662d9cb6ae6ecd79ac55288556a220004e8a2142072278d65c6562124072476b290c8ba7a04c4f802a79424915512415424f4acd9360557d78c5b3961b003b573761ac2cab00446b42314129c9dcc31793bc27c7887147771c1bb8b06c9d4cd27332923c33145002924069433b08fceba7d0200001e13aea40d81c97306c0185085d14a1ac0003cea40d84f1ad08c468d602214801958ad114220ae88fbb681bcbc9e272a339bc01b0e001c4f9780da8f2e587071e0d8358256c050e321f1286760a28018fa3f24786692449a4c1fc4fa0400003c275d481c9737160d8059a914c694529a716868c419ad0d66ac940a400c27c1b35605028417aad43d6f871dbc1516e80d3821d8e004f37e08c504a706c00e5e4ef2a959e1c4895ca1f5208314862bb248931af4532104a47b1261ac12c8f0cca9c702ab2757187327d0200001e13aea40e4b9b8b71e0d81fa4640f56c21b5327370c684be046d689db4c270d50b69aa03cac01131e2386b419cbb2c52dc77dc41612e00e14500250cec0a105e9f4080000784eba9039b965e0a05bbb7b6fdab89f06c0149ea5b27e13e29aed89e1f5a79606960c80013a2885081c94096d2e8d6833098278034c302e2948d1ac044ac484a7d020003a95c72f0281ab02828e024b8b16190844ed20b28d0684890a0bf1647ca4707e4ec3055b0871249f8380040dc1b1410cad4c1458f05c1b00387119d2613c3603b7190f89433b00f42d3450af5a1453941f6cb082b8702a010ecdd0307330c15c31a0278954be0462949471f0426a82b06b066c78351ad092924069450020ec01f530200013e8100e323c3359306c5c9143573804e828b8a06f71878b8e0e1728bc3450ae1b00386b0665d53887119d2613c3603b7190f89433b051400d685149240683d0b40ec01f53020cb082ccc304e507ddd0306e1c0adc31a12f811b800416f02509e254294941aa0acc78351ad0920013e83706c0149e8b827e2162f0488b4061ad0c56ac0dacb0edb241c6499fa91e144b70092e6140b895e918286c88996aa0ea2c8f92ee151c4040b882c1c5037b8c3c5c7070b945e0bc9de0d801c358332ea9c4388ce9309e1b01db8c87c4a19d828a006b428a4920341e85a07600fa9810658416661827283eee818370e056e18d097c08dc0020b781284f12a14a4a0d505663c1a8d68492821940027d06e4e828977ab40fc1b13c48c03922874,
0x135a0e523b2163c9ec36b160104f42d00527e7909eb5728a004bc8514fa0400013aea4508a016f0740993c9874ee6893a99d4e666d3e8100001c13d1750720993db584f23793b8dd278016c409fb0e2749f98b4ea6253998490a18c360072e00243585b2ea360b79f828a004bb84e4fa040bc8510004eba9142702e24a00392e491dbf0709180ccce17717b2084648d0b85e4288007125c990b7e0e20c03131e24290c48140028d4c09cbf0602800303608c294359ac07250cec75309a0001e13a0742780a00c97012da68cbb7a082aa8787020d12200e9081912386e6306b58b0d7012349870862ec2e4b98fc9042323d0448f806c38065e3e0753d05faa65d4b79e42e262d219174825222704f27c175c4040b882c6608166aa0ea2c8f94920351f9d706c119bb86cb66205bc86fb6a209bd87bb6e1c9a58326fe06add82f6a604e5f83070e056e18297140dee305a0720ce5d96696e0505000614a1acd6039286760a2801ea6134bc8514fa0400003c2740e84f1400287a5910abb7a0813b9a24e666ec907f702914ba0090d4254bb84e2e69293e8102f214400144284291bc37a6fce181c38b7125c0b727b0e01941327930e9dcd127533a9cccd9740125dc271734941c515a7d0205e4288006fcd49c33892e05b93d05f3d2c8855a733376483f9740121a90297709c5cd250710ac9dc6ed8755cdfc0d5bb05f6f41027d0205e428800288508520a1070e2dc49702dce018b27b0ac35cbb0b92e62924108c8f4111bb86cb66205bf81ab760bcbc8510002858b2760e2158d68091a4c643230e10c5d85c9731f92141a47a0891f00d8700adc7c0ea7a092ddc365b3102de437db5104dec3ddb70e4dfc0d5bb05ee1c0adc30525e428800142d49c4b8f702124d68091a4c643230e10c5d85c9731f92141a47a0891f00d8700adc7c0ea7a092e38385ca11d31c12380040d6c245bc09717c5c4b90184f002b4d0beddc365b3102de437db5104dec3ddb70e4dfc0d5bb05ed4c09cbf060e1c0adc3052e20205c41633040b3550751647c9433b05140083608c280030a50d66b01cf5309a5e4288000784e81d09e2804f82e83328267c0013a288508d68a496d2e81c83303bc780027a0924382eb8e0e17284738808131c125c4162d6c244c102d17c5c35534e4f0029410c4c782d14500250cec34504f2c41db790df6d44137b0f76dc3937f0356ec17b530272fc1838702b70c14b8b1cc90cb2d5e198e00105bc0972e40634d0be4fc42c5a030d580bcc20e60d8230a000c294359ac073d4c268000784e81d09eb8c0e02d03f48c03aad97748a1d12088f8ac0d52480d47e75c0003cea40dda924263e504311522ee138b9a4a0e2175bc86fb6a209bd87bb6e1c9bf81ab760bdc3815b860a4000a1714e048738f7121740293d398504ad14500250cec3490a72d4238a000c29435f5309a6b01c8000784e81d09e27cd342f8264f61393c94a4ee3c93a9494e64613e8100001c0bb84e00841c8e90b3d8424d4c2538b04c7a42b5c800d498042a2434eb32117ac9d3b30e10cc88338091a4c586b9761725cc7e4821192391dc7a08924c8948d0b91f00db770d96cc40b790df6d44137f0356ec17f1f64e5e428800142e288738f7121c42e92f2ea786450a08f806c380564f284ac98ab6464f53d04971c1c1c0020b94239c4040b7812e63824b882c65c80c6b61226081669a7322f8b86aa69c9e005282484a2801286761a28279620edbc86fb6a209bd87bb6e1c9a485396a11dbf81ab760bda981397e0c1c3815b860a45000614a1ac9f8858b40601b0463580e7a984d2f21440003c2740e84f357070c782d04e2ec548b9a4a6f21beda8826f61eedb8726fe06add82f70e056e1829000285c4b8171e9ec3805604c9e4a52771e49d4a4a732305d8a91734941c515a7d020001bc37a6fcd49c3389702e3d3d04901669c341a31106a4531a514a6ac944ae,
0x117d1e82227a4572141a48c60323c401790a2001a93766fce19c5b887025d0388330881c138c7b174ddc365b3102e1c0adc305200050b812ea0c032a7a0725c45d96f10e1c42247f3eb1f46ac7b1745d01583948250cec13d2b1120303770d96cc40b790df6d44137b0f76dc3937f0356ec17b8702b70c14b8a06f71839cc302ed5c0c03608d16c1c13a00a280030a50d66b010945003d4c0503b0060001e09e48ce24159c584847402008006a4c830040123498708621a628848b52165348780000e03d908302ec0258b056e3e074b99262e22f8b79f88f41113d22b92644a4788091a1703802b072904a19d827a562240606ee1b2d98816f21beda8826f61eedb8726fe06add82f70e056e18297140dee307398605dab8188b60e1c084971c1c2e508e98e091ad8488be1845000614a1ada99ca06c118d60218ae6649d0052f2144a280107600fa980a0000f04f2467125d0158ff924444b80090d4254b9a4a2de910bb84e2f2144003786f4df9c338f7125d03802b01669c341a50a468c441a914c6ac944ae022290030a1042ab4dd5c30286bcd62b0045d4c0527d0205e428800078278d6021380d5884b4518d7181f5b51044e8029af358ac01103b0065e428a7d021d4c050000786b05082100c2942a0a1052aad652a9592a9d641af358ac0111790a29f4087530140004f1acb8605006f530140012480d003d4c0500028a00401f530140001d803586e54960711086b917b762533348b0a400c27c0f0a10aac60df9ab042018091ad07bc7805000ea6028c994106a91c1fa4526115c2c55b0860e0013532720dc15dc31a0d689db56212d50b6b4c2712f811ab00446a80f31e1446b402dca2f171878dc41616f02509e02850cec145003d4c26a7d0205e4288000784e81d0050b81c138c8c1b05d002b8702b70c684be026d4819b800416f0253880817105809e0280001e13a0746b40298b27c014b800927a13cbb85aab82b62c8f92e60d81c00206e0adaa016980178a28012de0e8a095a6980305283c9700704f014286763a984d2f21453e8100000f09d03a35a5d00299586242c8500400402084a1520e7b40290c61e6b4869d665a4018c864a68a54048d293233a428344260648780000e03c3804ee3e345c0020b78129ca0fbba060c0009f2ee1680497117c5dc5ec8f1012342e0700b6c806137b0f6918d35b72469143c4b2203550563462851443ac4a240e00105bc094e20205c4160e281bdc61e2d30064b8038d500b4c00bc5e428800079d484f9ad073574b916e2e84f4278092e22f8bb8bd91e2024685c0e016cba85a6f61eedb923964405a31428944809e00527e13e2787d6960ca5b8efb74069bf03363e0fd900c2ab610d23207700082de04a710102e20b07140dee30f16ac05e6104c6b409263172ab82b62c8f92e60d81c00206e0adaa016980178a28012de0e8a095a6980305283c9700704f014286763a984d2f21440003c2740e8d6b52066024b8a552ee138bc851000e04b916e6f45d03805b0b41b003a7a0721acbe07147120cfbc7f3ea02504b170dd54c451412b4d30061433b1d4c268a50792e00e34b0652dc77dba034dec3ddb72472c880b46285128900000780e84f9ad07291d90b1e6fe4f4ba85a2112c013db40ded10a037808b5306e580186c40a632212f5788745b10a4f80293d0b4024f931820ec5cd8d8813f61c4e86c00e1ac16a7a0732143b1740125c4af48c0665dc27071060e00105bc094e20205c41605cc1b16f074c806155c15b1647cb1f07f56c218380040dc1594500243c0071f16491903b5402d3002f35602f308261412b42941e34c0192e00e35a049318b909e02850cec75309a5e4288000784e81d1ad6a4df81997a2163da150c98483940100800a90d8aa11b0a441be87cb724519313296814eb110f6907322f8b86980325c01c6b40926317200e03c8780021a75b8f8b20000f01d09f,
0x11bf63c173870266b0112b118cd10e035605028417dba03564838d90142df92527533523c3348d0a05c80497102c9cc5558108a9dcfe86c2be5bd225b50f44e8029770b4e00105bc094e20205c4160e281bdc61e2e38385ca2f02780697500e1c40927d021d4c051790a20ec01800078de0001be8389e98c8f72125519081783e4f8020198263d0869d60128248780000e1098d9af64c4c98b86e64425f8f8b263e0fd231fbab610da981397e342e10152867609f91f28234e24060698726281226a83a62c0f8abc43ab110f6b4092631728be186a988a6960ca5b8efaae8c5a7960358089588c6688702da87a97658adf0e37043b24315d0d857dc0020b781281c00206e061ab0281420bedd01a6fc928b90092e2058b7a4471c1c2e51782ea01cbb85a710102e20b00e204ae30f113c0362d838274014bc8514fa043a980a07600c0003c6f0e1c0989a61c3cc01008000c8d93806011048020191668281510630a834d5a0f25c8446dd2338347cb7d271c884c0c90d3ac0018f71e62cc680432100a05c6f27804d6204fa7b25a9d4c4c850c69dcfea731556042286c2be1c409388081710581770b4e00105bc094e38385ca2f027806a7d0200001e3782e20580496f1785cc9317117d2141a49322523c401770b4e00105bc094e281bdc61e2e38385ca2f02780697500e5e4288000781c4090410085440496a8280c5910ab6404d0830044f4d248698a2165352386e212946a988a6960ca5b8efb7406ac9071b20285bf24a91e19a468502e4024b895c0e206cb78879022723e88b286760bb85a710102e20b07140dee30f12ea01c87800e3e048038c755e515a600c970070d59fe96009da21c06fa1f2dc91496814da41740700081b8186ac05e6104c8b60e2260d42740144f00d2f21441d803ea60280003c6f0c40d6b170da0387ab4b06401470b2212f2dc77a462fd6e80d0092d4d4c09b5a048df84eb201466b011586362c4461ab118cc580758108b6d43d37902d578873541d2d30e480701f2fc6831820e0e00171f03b7080ad8813e0dc0c3443809e81cb864e21b003b560501c42e06b05a284182773449d4cea733372306c4850ed1f46ac7b17450cec4502451607c45b0704fc8f9411a71203013a00b71878cc62e4e00105bc094e20205c416027806f530149f4081790a20ec018000785d40381e356258d68276207ae58908b008deda06f4fa0400009f8f89c93a2760dad15bc8162fc91c4bb53026d6812323298c80519ac044c4461ab118d60422db50f450cec13f23e50469c480c1318b9344380c6083d8813e1b00386b05b2143b27a0732fc685c202ae19388710b92306c388081710583541d31607c55e21c0e001037030d58140a1060e00105bc0957187889e01b16c1c13a00bd4c0527d0205e42883b0060001e17562cde0071e96442aede820b241fd3d0397029c53b9a24e666c350952e8038bb84e0e2059888dc48c035c70707140dea6a2cb9423ae307370e055bf81a6f61edbc86f68a09e6382498605c1ca41b860a6dd82fb6e1cada8829620edad8486ae0605000606c1185286b358084a19d88b60e22f86127a562240602740153e81028a007a980a07600c0003c13c034e996f3405cc9317117d1f00dc8a14124c8948f1005e4288006f0e19c5b8f6201c40b0092e23fcb9866924446470250d4254b7a442ee138bc851000de1bd37e70ce2dc79740e00383348e04a5c8a906a12a5dc270710665d4183800416f025cb9018d3465d550f0910072432635707435402d30058dc5080e2415a3f3aed4ce5457332ddc365b3102de437db5104dec3ddb70e4dfc0d5bb05ee1c0adc3052e281bdc60e730c0bb5703116c1c38e0e1728474c7048d6c2445f0c290504551390d2429cb508e280030a50d60d8231ac0431306a13a00a9240683b007d4c050000782792300d35ac64320091a4c3843176013c7c0e96f1785cc28171,
0x20098f000644006da003000000021ad00ac7800000b6800c0f9aa00730800800644004511ad00a2780000063c0000f1ad00a2780000035400c2609e000002610010002940080013c0010caa60076c91e9ad00a6bc0400014a0042bb1112c501291732ae6a82acb107650ca98a000cc7c9506b0b315873b5327370c0a7530145140083c0006b402ab000e0004f0a40006b1580070006bc040222f21453e810ea6028d6805000ac00380514a1afa980a0006b4028207020d2de04b908190500066306604f85a0e013a28230972030bb00969a328baa502e693cb89e62de938a11ef4fa043a980a2f21441e000000290d68052ecc6016142406d309c1aa03d740c1dbc0952e00e09e254294019411a7120a0b4518ca9cdbab0045d4c0503c0005e428a7d020000d631fb68010059a90d269c341a50a468c419ab2512b8089af358ac0111790a29f408753014000d62a614a00c049770b45d52817349e5c4f316f49c278031423de294359ac004284411790a3d4c0527d0200f00000063ec8eda80201668c441a7168694529a914c6ac944ae0222909509f1e371c84b570046bcd62b0044aa50daab438ab55e7530149f4081790a20018fb23b6a6b00100613e60c52854ba280d538e02867c0a0924b8c6ee2d97955286d55a1c142208d79ac5600881e000ea6028bc8514fa04000323b6a6b1ab80207e918fdd5b086d4c9cdc31a12f811b5a276d50749aa03cc78512b00440e0011ad04e0dc0c344380d58144b1210284415b40dede0005ca2f17187889e01a50469c5b0711607c4480c04e8029433b1d4c0527d0205e42883b0060001e0000084248f10b2ab09072c2613641c5b802010c3ca790d3ac014fb31701c024b510f00001c07b1f368c4461b22156c809a71f03a9e813279]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

def F_4 : List (List Nat) := enc2 4 4 (rowFun 4 f_4) (List.range 16)

def c_Kw_4 : List Nat := [
0x1000b5000000000000000000000000000012200000000000000000000000016981943886c002d200000168ad0000000d280000000000000000000000000008680000000000000000000000002190400010c00059e0016700059a0000c000348b3165800594000000000000010b8000000000000000000000000000b24000000000000000000000000216044000d1800000000002150000000fac8428b1d6300000084c00000000848922112b400000000420b14000002b2068ac1a2000b11619a15846800001458240c0020f0000000000041c0000f2c024667d5fabe00055d0699e0000000000000000000000000000002bd00000000000000000001561560015e0000000000000033a0c800087000001060000000000000000000000000000000002bb00000000000000000002ba06a67070000416000000000b4828910001540000000000000000000000000000000000000000000000000000000000002b90a8001049550000000000009266c90a080002400000000081caa00040c00000000000000cd073570815022b756c0000007c40637d5aab4566000000000744808115300000000000000000002b200000000000000000000000000000019900000000000000000a907b000000a8ab1000ac0002af0000000000000000157000000000002020f4ab4cc2ac0000005499717e00000201000aac0000055400000000000000002a90000000019655037953a000000006e99554c404001ff0006500000000000152800326218c9191000a90000532a0a8c002a22000005009f29e538a691f000a855029f53c00000000000000001fe3faa74fe000538000c829b0000000000000000000000000000000001b83fc0000023c0014d00000000000000000000000000000000011d000000000005324714c0000007ec00000000000a61fa000a5c001f931e7e0fb80031c634c61f600046c0029652aa50fa8000000000000000000000000000a4c000000000000018b0007d0a5a9200000000079000001489f3000120000720000002380000000000000000000c5000000000000000000000029000000000000000000001893e4a3c310000b200000071000000001881507c42c28e01e0000000000000000000000001468000000000000000000000000000000000000000000014a518a2c380001fc0000001d0000000011a17c7c02028a000038000000007bd4498730c0007e800000000000001f87b86d846292148f68513d81400000030a0fcf5844510000f51e901a0000028710a19c30a863d03685e8bc000a14000bb000000000000000000000000000000000000a10002830003654100000061000000000000a404f0000001c8ba00079c001e600051d4094628a00140000000000000000009fc0027e0003ec4208f1b01385c8000009f4378fa0ba0000000000079400000000000000000000013e00000000000000000000001e400078ca21e217020c000000009ec3c0d700010c000000009e8000004f29e13b983232000a19e11ac1b8a11181aa29c000003c01144f14128045c178000002dc3688213a2044e08e0009d8000004ea000000004e8000000000000000027300077cef0a64e4000000000009c433060000000002700009bc00000000000000000009b80026d0006086a0653ba000000000d8770c09db000000000004d89ac00000000000000000000000026a0004fc8b0d327c000000003000e09ea690005fc001da3b22944d800000000690f911a1908aa6800099cec17e062000bea664ca5f1320b600075c8a13c1f0000000000000000017b3ac98cbd0004c4755308f70000000000000000000000000000001d41a244c7b0001a074d3013b00000000000000000000000000000025f2f2978e90001ea1ac5a8a4000974000002f0000bb97619e3d0000f31e43c4518004b896d2d1d13a00d02682c0180240380b0100480200a,
0x100000000000000d852bb600000000000000000000000000000000000000000000019c0000000000000000000000d7c0035e6ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b8000ba80000000000000000000000000000000000000000000000000000002561e000000000000000000000000000000000000000000000000000000003bc00000000000000006b60000035a00000000359000001ac000000000771740002d09d1730000009c8000003347689a000000760006ae000000006ac3ac890ea118000003554aa5c9aa3530ee0000000000000000000000108662546a4d45a834f39800000000000000000000000000000069c94da68004a4d31a5b4a00000000000000000000004a272d281ca39293c510cb1662c9a4b4849c935a39c8498d1858b4568800000000000000000e949692924a4848ed0ce3b422e24e09b8b02e05bc00000000000001c638a710e1b4148c5b888a45116d009b24402ecfc2e1354864d06500667ccf488005678ced9d000000ce59c33766c0000033505600c01000266cd00880102a00000021666001990000000000033100000000000000cc0000000000000032f00000000000000001970000000000000065a000000000000000032c00000000000000cac000000000000032a00000000000000ca4000000000000000065000000000000c9d930000000000000064a000000000000019232300000000322642001900000000018fa4263cc758e31b2da00000000000000002414800000000000000000000634c64b60000002640000000000000318000000140000000005790f00000000000000000001c23820000000062e0000000062c000e00000000f800000000228870002d60000002404e6fc00000000000000000000000023f62a0000000000000000000628000df000000130000000001d8350002d4000000230545a40000026400000313000000001311d017c0000007a000000000c60a4001300000000b01321a00000000020c480001c0360000000037a00000000000430000000000000000062200000000000000978000006f00000037642d8830f0000001830e374000570333720000000000000000000000c340000061800000000000000b400000015d1f080000260258002ce0000004106e4b9859b847a0000000000000000000000c28000000000000000000000073b090002240012d000284960002cc0000003c04c6dd841652c80000030760c58c001b660a324b10000fe8f0730002141d4000970008ec2502e1ca584da80006cc111d03b190580da0696060000000000000181000000c040000000000000000000000d9b00000000d923900000063aff470000442375fc000d8856000000000000000011b00000000000000000bf400000000bf0958000002b57d8005f44243f2f946a0011a07412c8cc00000000000000000000011900000000000000000be000000000000632f70006c0002f65ea6bc722f45e6001188ac0aa6b9792302100000000045e38d1700035abc57800045abbc6280020e1a11622b000bb82f05b2be000002ed188bb071106000000950955d6000000001860006100000000000000000000000000000017522a00000114a28000ba4002e8000000d6000000b9d7312900000000000000000000000000000000000000000000000000af227000b940015d00041460ae4250b8d71127208000002e100000000000000000000000000000000000000000000000000d5800000b80002260005716f9aa1280b512926126000002de5bab700000000089000223000888d4800350000928005b6885100c043e8790e8e1000b68d380004ab6449000000000ad87d000b60d30005ae000000005ac0016a800,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b180000000000000000000000000000000000000000000000000964e7a5800000000000000000000006c400000000000000000000000000000000000000000000000001ce39a00000000]

noncomputable def c_K_4 : List Nat := unpack 11 c_Kw_4

def c_P_4 : List Nat := [
0x10001c49da47b686a81ca0d1b2698059a51786b49c1a31326bc76cae01e291469a93cea9d06c7c12cde4099b1622ead20ab239e00038c4a48f6d0d5039560281069422f0020b79182ee356409638fe321890856f848dbd019a9c8b2dc130b6c189a328913c01cb89162e64fcba9402f6945591cf760c75d731c146c0c0007189491e3e9aa0722805228d0166940e1ad08a69c281a309f2e034cb2050278039af0826a4f39b1622ed18fbae63828d81fbb5b0ac8e78001406a9a30a4512044368400d6582c70a9b02acd3c0334ee8e93aa8d4e69393da890de4d53fa52001d489d8396f2c4123b864f81c11d23a8fa458360112e0020359602ded74bc9c92ee2c8baa4d2e671ec0ab20de4d4bda51f0e43c00752276de523a7c0e09dd1d0082ded70bc9c82ee2c4baa4c2e692cb88b02f6947c390f001d489da474f81c13aa8d0105e5271776905d5a317368a5c5a216f687e1c8797b4a20003827349c020ba9402e64fcb89168f88e8360110d6580b7b5e2f2728bb8a1b02ad0bda510de4d7c390f001d489d8396f2c4123a7c0e09ed448062826049f9152865f89e8a427626a2c92a8a2316269070005118ab4969ad541ea8700e27c140a501f2ccf64af3ce28d81bae638ead208001406a4f38334f293d3b9c94f67293a9c84e6938bc352f0e43d3fa520006b3a92b04f8a146132d5260112a329522c7946b16512c4143b0e50b4d14ea130212b807cb025f2d8b4cbe2d5324b5ccd2d8f2175bc464eeed913b363ceb58dbab4820038f0a53569893120c2b482d4f000e3cc3d88b1763eca002254014434679072e24252a10b6a908d7180801200cad51731a84015a0f53e01c0a10f00084c08000e3cc3d8bb1f0088290615a01442c351072e24252a41b352020048032b4434e251731801c0a10f0000038f30f62e0110520c41ea7c051094c441cb8c2c452020048032b4434e190b48b45cc580702843c00000e3cc3c0220a6508353121f8282880400920c0280195a21a7088596d2129128b9f500e05087800001c7987b1100882d4f02b422a8107a9f41aa7905a9d00084a9a29d4a09f0199780109ec99977193e1c87a7f4a45ed288000e05b8b81722e89c93a2764f1c7d611cf56232d57a5355ad4555b50552d3d53b4e35cd4d5ab1af76b63c390f000ac8e7b37f0e43c0027f4a4cdbc390f0005ed28b35f0e43c0006f26a02cd49e734e330d28ec3462665700f14801c5082313e18ae12c9b6eb09561cf55694954a5154eca557b3e35616d58a4335a05b8f004566cfcd7935ea443cd8b1175690451b03776c89d731c56ac680078721e02cd38d934a3b0d189995c03c520071420884f862352d36dd212b6e680d793535a058d585be3c013a910f54eca554a51362c45d5a41146c0dd9b1e75cc73ddad8001e1d55a520166945e1a31332b8078a46546a5291a74a26bc9a9ad02c6ac2df1e009d4887aa76526c588bab483eed6c000f0eaa52880c34402e5881234ad285000735e4d4d681635616f8f004ea443cd3a513529484f875b7a850d8b1175ac6fddad8146c0dda31f001e1d548a465403e578bb14801cd100b13e18850815352d30d3b4b34ad26db99fb68834d793535a058d585be3c013a910f75690451b03362c45d731c75ac6fddad8001e1d53b296638a175800790bad986285d6001e332865f8a175800788c9d976285d6001e132665b8a175800780c95966285d6001df3246578a175800778c8d956285d6001ddb226538a175800770c85946285d6001db32064f8a175800768c7d92e285d6001d9b1e6498a175800760c75916285d6001d731c63f8a17580075ac6d20e285d6001d5a41677eed6c00056ac699d7bb5b0000d8b11673eed6c000146c0d997bb5b0003142eb6378898d30e5b18958e006040d0975e2763bc780203a666dd981e29483d488786e668ea988f866782899c61b63d87d906216438759362b646003ddad8,
0x10142780390d2e842c779091dc2953121302043c00007029c7c2d9aa4f917c2fc4b0c64e80313d15e0ec0094500450d325632a04fc9b94138cec18ebae63828d8180048dd4920871140ac01e27c08ed6c439ac0160e0019a503869c281a309e0dc33cc621d2e034cb2050d194489e00e6bc208a54f46a4f39b1622f09933b463eeb98e0a3607eed6c2b239e0001d5620e22815803c895178d527c01669c6c9a517868c5d9ad2706bc76cae01e6c588bab482000389a85606a852a7a03172813b8f61d31c2349228e69005b2610c6ac21d963389e875b1013a9f1429760106b41f179166d691bb444540f057c5f0cb124be93c00c4ec8a1450044fc9b94138c68c064b102469c06cb70526a4074bf04c6bc208a501f2bc0d47c12cde409db502a5bc469711365cc401751391e81ab7703b6cc0dab239ef09931b16225ed28bab482eb58dfbb5b0eed913b363c003a91424821c450ab04e213122a4a48692520a4847e91d2482a00091ba91434c82bd2004c278018a086b48a2f92190027e0dd1f8ff8ae256ad873aa62ae27854a9a175a98a76962f5a283e358a153e91fafc405870814f43acbb0082f22d9a18e188e8365881296e0a65f8262de234b889b2e6200ba89c8f40d5bb81db6606c9d91428a00aa5a384920a8bda5156473dd5a41776c89d9b1e75ac6c00071142ac12303cea40e4a1263098914a724329a904a623f23c00123248a968e0485cc130e44974c90f1251411a4016d70991ab0c0c384f54a1c20e00183712911d069431d068c061a701b2dc149a901d2fc131af08229407caf0340f459b4216d1e81ab7703b6cc0db4a4f5208b2b7f03d6ec113524f9228b338702f70c119ad07cd10efc7c12cde409db502b2c40903b00251401753484ac8e7bc464e6c588bad636eed913b363cead20fbb5b0000388a12745e523a2900c5053213f2f64f531800274510a144741a4410602b210029089fd41e7f1059fb0128a48697a21675483979a628a216a270089518f19662c6518814fab48cea9230a98bb62b98089e4f22497d278019949982827789f9ddaca6c630a3821e00109810e3e0140013a68ad2da994448e50987b5c0724c83030e13c6a906a46098914a724329a904a654a1c20e001837128d085b1780105dd38a3f2dc9241503b003d4c991452280f546c4806111c5acaf0356d40a96f11a5c44d9731005d44e47a06addc0edb30365ed28ab239eead20bad636000388a15604ec8a02b4226350798c41a62e8b0910080240187c41622a099d020c028869742163bc848ee48e9c4a197c4260408780000e050d584361c20404939e3e3258809d96204a3d0356ee076d981b8f8259bc813b6a056238b556473dd6b1b75690400071142ac09d9774e237ac0a024f43ad8809d4f8a14bb00835a29da2a2b2f22cda923497e09a3e0966f204eda8152de234b889b2e6200ba89c8f40d5bb81db6606e2b9daea64c8a29148900c0bda5156473dd5a4175ac6dddb220001c450ab02760f54689f61c206a591e2ec0211f08b2f22cc1e00306e9c41ca0db6a054b788d2e226cb98802ea2723d0356ee076d981b076007a993228a452240302f6945591cf756905d6b1b0001c4d50a15604ed23a7150a6b41f27d23ed10af57e2035302930e1029e875b1013a5d80417916cd0c4a4b10251f04b3790276d40a96f11a5c44d9731005d44e47a06addc0edb303711c5af532645148a4480605ed28ab239eead20bad636000388a15604ed238374e2aed948d84f43acbb0082f278e4a92e90a399c8090700086e6098b7812e64878972072cc1552de234d200b4f8a163d03535e104d480e34e034d683e346031bb81d14a03e5f82696e0a658812b6606e5781a14083558902688169a62f56b88e2258638a04f630271ea64c8a29148900c0b89162e64fcba9408f8259bc8132f6945591cf788c9dda31f362c47ddad8756905ddb22766c79d6b1b,
0x168ca2452a7a35279d5899e14206ed901d6ec0d63d8b66864a41e8b3356511591cf75cc7051b037569040007107552a2317916613122aad486aa11faa4abebf2abaf7aa28b81c00306e8bc9ea3148e9adb0a846b2799aba7f6aa9f5a89e469e9eda69e36929e64c9bc9226e247b0c91a59e44a3c90ec26428e690258dca1a571869192189714865c401f7088598e28c704b21c00216f848d8a0fc624146e8240b90706621c0b8cc56e2089b808fa5e314b7cc4ede075b704c25a0e79640a120a7c13c01c50946562686db1586f45863f9e068e5141e8b32f05112482a07600452a62ea60138f85b56473de42eb780c95df324778c8ddc32176cc81da31f760c75d731c146c0c000713565102624555890d5355d5f35557a23f2dd160ee45027a4e917a49054003a903c480d31aa36048c4f01ba2f06f13d1a93e00cd2d1794500450d321414d4003a903c480d812313c06e4e91784c48a91921b4247ed052482a001d481e24048c505352b1ad2c052204c47e4da322744864009f006aa66b4a097f28a0092482a28699000752480d812313c06e4e9a544f46a5c12104c27c01922aa547e7f8a097faa4bc62722f28a0092482a286990007520789012313c06e4e9a5a2f0060e4708372520001d03ca95119a192941a4ec5a80028850a239e50060dc948394c6d085b54b47050d3247a06a91d14b7703a4ec8a5b30360ec00a49055d4c0271f0b60f459ab13436d8ac37a2c31fcf0178288d1ca2ab239eead208000e26ac509462520d801b4216c0e531c7a06b52d1c1434c8ddc0ea474536cc0d93b22828003ab12ae27c315b7032dec6447e2842953103b00292415753009c7c2d83d1665e0a22b239eead208a3606eb98e0000e26ada39450105cc5b9773cb21473324312e0010cc43816f03a89e00e2853517528c5c4a296f2892451a8a54c5c7c2d97b4a2ac8e7bc064aed18f8a3606000389ab2f0510041771025cc4047a06addc0eb0f0c16cc0dcaf0345bca217128a5d4a349146a5ed28ab239eead208000e26acbc0a14d4020bb8812e62023d0356ee07587860b6606e5781a14001c4f82896614589a6a2ea518b89452de511a5a2f6864a648a3506c00cbca3107231052a62076006a5a384920aba9804e3e16e2508c89e4f0bda5156473dd5a41146c0dd731c0001c4d583c48c4f5a323150aac4cf27d3356c80ed8611edd81aa766ad1ec401720105dd351ad08b2c8a4753009c7c2d96f2885c4a297528d2451aab239e5ed288000e26ada3178684d2989a6a1031e81ab0f0c0ddc0ecaf0356cccf0a000eac14289f3809f4394c53136095bb253ca9e875f530082953171f0b66b422cb2290ac8e7bab48228d81bc064a000389ab68d241a13132ee9a8041771025d44e1711365bc46c7a06addc0eb0f0c16cc0dcaf0342800389f383724d238d3705cd400a54c5c7c2d97b4a2ac8e7bab48228d81bc064a000389ab2f12451aa316b2799a89e49226e244a3c718691c2216b90706e023e13c01c5081bb64075bb0358f62d852a624822bda192906c00c1c8c48942301d801a968e12482aea60138f85b56473de0325770c8451b03756904000713560f12313d68c5e51884c48aab921aa9ac28d6aca3106c00c1c8c447e5be2e26e8a89aa2508c0760052482a001d481e3506b0d192024627a8c4031414de4fd3593d1484ec4d45d46b15518c4d45a0d8018395dd58157d58555540c9d4e32450c7403b00251401000ea4c4d8ab1d64a0f1a43506b0d1923a6b32a9193e5553ffd4c023181fb2e03483d1665e0041771aac4828cb20505bc8c4812c6df091db82605d44748d2cee200fdc41125c46a47f190de80cdb60c45cc5bc851cce0010dbc0ea278038a54c5c7c2d97b4a2ac8e7bb463e28d81bae638ef191bb063a000388a05606ad20a7c056835aba0b114010048095b800d103141f8c4828a116b283dac4182ef05c79cb41cf2c814106,
0x13d4d28f7b4930cd74f9d4a2520dc4a1ac01711cf29a51d869c661a31326bc76cc92d72f8b54b62d32d498cb025e50c740a400ed08a29a93ce0f4ac0a1036aacab2a9418a9cce9ab2880ec0094500491859f532b46c588bc464eeed913b363cec18ebad63628d81bab4820003889eb663b53d0a400e6a4f38a10376c80eb7606b1ecb089f16c5dc64ab14865e52171e0086aca20a3606ead20ab239e00038f532b439b8f8c92ec5863d0356ee076d99580785684f8b62f22ce239e5a968e0a1a644920a8a2802076005591cf0001c5237521665605081b55655954a0c54e675d5a410001c44f03db66560041751385cc401711365bc4697b4a2000bc1768f6584974941b0e404832828d7304c31e1f2c586b31013ac3840cc90f1228b34822cb1f04b47a06a690059af3dae1c0b9a901cdfc0f1a701ade4099a3018ddc0e9ad1092c81e5c30472fc135bb0452dc14db502b2c4095b30372bc0d0a02b0aad6aaa75a9744d2b953792605d32c184010048031d6aa560db7032c4836b7b1911f8730092726aca234218711cf294500401c0a53453a84c082b239ef11939b1622eb98e3bb644ecd8f3ad636ead208000e3d48a109e07bc78bb8e6016694761a719868c4c9ad2e66bc768a400e6a4f39ab2886c5888a36060003889e07aaa1532aa1405600510d2ec4248820c056844a5a0f3f282d4b10b2ea41c79d1a5b50591010f00084c08000e3c021898031d602cd7a8b34a070d480e34e034d180c35a2125c04b97e09a5b82996204a5781a14058ede82170239a420ebb6c561bd161356511a10c388e794a2802362c45da31f776c89d9b1e75ac6dd5a4156473c00071ea45084f03d2ef1f87300b34a2f0d38cc346264d697335e3b65700f14801cd49e73565115399f556680d8b1175690451b030001c44f03db6e280b180b34a3b0d38cc346264d697335e3b45200735279c5096727e58d54a14b12822de215632789c0308356511a10c388e794a2802b06811898d54f43ad5399f556682db1586f4584d8b11146c0d591cf0001c7a914213c0f4bbc7e9083ac9f4505ec5000334d5704f474a7c50a4ec8a2414e2ac4911ad1096cc0dcaf034d0861c473ca514013ab48200038f522840f6c413e14259c0d0a000f2b8420a52706b142ab13449f4ccb4d18ad1977c5022b12c7c3ab48228d81800ea42781eb43b056f49f963538830ad5305d082d4f002012014b1b193c521473380042c847d3131ab6f025c8d2cf1fc644b90dee200fb7a032d34d75c407b6d81e5551bb30430cb308a910263550fad1c3390d6b690cb823f26d16469c4b1f04f80313d14b18063036006505350394c64ec8a2414e2d70a52b13966b0059a50f13204c5cd120e44974941b0ca0a310f00001c0a31e1f2c586b31013ac3840809273c7c649760105d44e1731005c44d96f11b228b34822cb1f04b47a06a6bc20b8702e6a40737f03c69c06b7902668c0637703a29407dc30472fc135bb0452dc14db502b2c4095b30372bc0d0a028ad0c949ab28827c5b17916711cf29434c85140154b4709241503b002ac8e7bb463eef191bae639eed6c1b1622f119397b4a2ead20bbb644ecd8f3ad63600038a46ea40f0ad00a2123388597820e3d60b92483a8961295c00043886312640c600296322083015908014844fea0f3f882cfd90d2f442cea9072f34c51442d44e0112a10f00084c08000e3c02187b1162ec7d941460166b4331a71b26945e1a31766bc76cae01e290039a93ce6aca21b1622ead208a36060003889e684280a280a21a758859132124ec838f78623040100900a30a9a29d4260408780000e051968ba0124e78f8c92ec020ba88e2e62dcb79182e23524c9bc91a59e428e690258e3f8c8728695c401f700085be1236f4066e8240b88226de075b704c2db0622f6945591cf790badde323768c7dd831d75cc70000712f027c5b0196f6322db0628fc5084f007,
0x156473cd8b110de4d4388354fe94bc390f4e6203ddad8756905ddb22766c79d6b1b000285582472765dcd531127a4e48491620e4519304e64020e49032918129c701871007ee5027b880f6638469821c0d200b35a115a3942004024029409640f2db8196f61d0350110da4fc1e88ba9e2163f86d47e3fd898c8a9a53cd180c962048d380d96e0a4d480e97e098d784114a03e5781a00e05087800076007a9804e3e016258633563b5591cf784c99de323362c45d731c0de4d438835f76b61d5a41776c89d9b1e75ac6c000a156091c9d97763cc580431027e00c1ca2c06e19c0003a8955381e347284028868cf2161a8838a221233a1190383624a0a8e082e4900010e63cc598831200a5000510d19e42c3542320706c4900401200c9cb2025c4248b107228c982749205ee380c38803f72813dc407b31c234c10e0690059ad08b2c81e5b7032dec3f59706360c3935b0aad1c338360060e42d345137604249a30192c4093790276d40a9a701b2dc149a901d2fc131af08229407caf03401c0a10f0000ec00f530091201844b0c717c2fa7c0669ec50a751629dc592791946ac76c7f0dac4c6471f00a0f445a3f1ff534a7ab239ef09933bc6466c588bae6389fd2978721e9cc4007106beed6c3ab482eed913b363ceb58d800142ac12393b2eec798b0086201b49f9c54200ac8600a416a69078db41a3f8858d0a5cb9694104848300878004260400071e010c9c8310864200c9c834b20159aa90891a20eae8794f80cd3d8a14ea2c53b8b24f23293fa52f0e43d398800e20d4002472ee1b41bb896404b8048032500149242b4c10586700000c02189327212458048032500147042b1ed0505100000c0218832720e450018370ce0e42d3460e4d144dd820fd6042486c0221ac3a37a0336d81e47f0db2cc28b131900241203d1168fc7fd4d29ec4421b0f0c12bc0d4b1024de409db502a0ec00f5300904c7310f001c7c02c4806112c31a7c0669ec50a751629dc592791941bc9a87106aac8e7bae6389fd2978721e9cc403ad636ead20800142ac12393b2eec798b1ab1da02886a5b21696884a5920e7400010e8263988820c0564200521123a43467a0f23642c3520b3ec41c5152724d08c81d1f24b06c495194390547000401200c7580702843c002130200038f313620c598f008190044368360d61d24505c8fe504379350e20d4003866f65d45b0110da0943587490410a3f9170de4d438835000df9bd97316600c1b85507a315ad03169814e2813d8be17c0003a277626cb8384fa27142a7d0f66b41f000960ac3a958068a26c3a47f14c1a80896e0101b4169752805cc9f97122c1bc9a87106a5e44697b4a2001bc37b2ed1f44b0334fa9413d9ca4f293d3b9c94ea721398804fe94bc390f0e20d40017911a938388350009cc4004568e508d600b8fe320d784134a071bd01914a178d49ec34e140d184f2f02da5c069b6c18a5902813c0d4d5944362c47ddad856473dd731c768c7c0007106a4095811468877c9d2292f0020bb8e68f8259bc813b6a054501452ea270b98802e226cb788d8f40d5bb81db663b5230b3ea6568bda5156473dd6b1b0001c44f0354e5184d91421cc0f0ac03920a4ec8a35314ed2c5eb5c294d0c422b13966b0059a50f13204c5cd120e44974941b0ca0a355a1515486e31e1f2c586b31013b5284fb0e1020249c9ab289c7c02a46167d4cad47a06addc0edb31da68c064b102469c06cb70526a4074bf04c6bc208a501f2bc0d47c12cde409db502b208b2b7f03d6ec1148a2cce1c0bdc3046280a2fbb5b06c588bc464eac8e7bbb644ecd8f3ad636ead208000e2278bb8e600c5043593f06e4f452c5746513cd6c6018c0d8019431d00ec0094500491859f532b400038d53ab6d75a53522740e01e1584f4ac4910a400ed08a29a93ce6aca25b31da28d818000e2278501451344e89944d1c4c384f038006d48f8344,
0x1a9e216598516263200482462e0fd8884361e1825781a96204a5b829076007a99348263988780056473dd731c766c79d6b1b756904000a10d60f13ef1e48f1298f1ab28c159c401fb220d2e203d6aa42260858aba1e5909390040248491600a501898c820e4500482464c1c58b83f61e180d500b4f8a14d684734a11a63027b96061c782f62214acb9446b6156a695e06c00c1e8c36865164983891a1341c85a2e0020b984268a26cb782e2ea17241825b021263e82dafe0ea458366ee076d981b346032588126f204eda81534e0365b8296fe07add82235203a5f82670e05ee182335e1045280f95e06803814076007a980482639887800e3e016238b58900c22f85f2ee3b58f93f56473dde323362c45e13262f2234bda51f76b61d5a41776c89d9b1e75ac6c000a156091c9d86d288a153e83935a210004ae561d4abf34328a0f6e281f982185c48566aa422c88dfaba1e5909390040248491600a501898c820e4500482462e4819308661e4053d033358a153e831622149ad855a9a57803814826398878008900c22f85f63e4febf83a6ee076d981b4f22a6c78404ee23ec383b68a26ec0849ea60138f80596204a4684d4ea2c0b80082de0ba3e82d6f204eda8152ee3b4ba85c9160d9c3817b8608cb9842906095bf81eb76089de32356473d398804fe94838835f0e43cbda51766c78bc88d776c89d6b1b756904000a156091c9d86db2e0dca20334fa0c53b88f4f64853c8a9b2c0bec383bb1e100360110d60c93a8b09260e0b80082de0ba3e8962ea2d8b98b371c061bd019b9409edb03c98e11e598456b6155a386706c00c1c85a68a0f8d613f07a22d1fa00ab42a0d585796204a5f8266f204eda8156fe07add82270e05ee1823076007a9804e3e0162403089618e2f85f2ee3b5398804fe948379350e20d7c390f2f2234bda5156473de132675cc71ddb22766c79d6b1b00028558247276c7c9f831b2c0bdad8559260e01b0032e00201c8732e6108b782e6a6164ba85c9060963e82db1e102458360d80443593d71c061c401f700086e5027b880f6de04b98e11a60870972070d200b4f8a14d180c962049bc813b6a054d380d96e0a5bf81eb76088d480e97e099c3817b8608cd784114a03e5781a076004bc88d2f6944379350e20d5591cf784c99de323768c7cd8b11f76b61d5a41776c89d9b1e75ac6c000a1561d4a2f17635556c1e1ac27e020b78b92e635cba9e12e220a4903291812a4212b2f2234bda510005d9c0b8971e1ac9e80b34a118d684598c09e5903cb96062db81971e2b5bd909b2e0c6c18726b6155a386706c00c1c8736a6166c792d07a22c3501147e80036836ab42a24506e35615d8f0ed62e4f53e0334f62853c8ca4ee2c93a8b13460325881234e0365b82935203a5f82670e05ee182335e1045280f95e0681d801ea60138f80589618e2f85f362c45e132675cc71591cf0de4d4388354e62013fa52f0e43fddad8756905ddb22766c79d6b1b000285582472765dc7680b34a118d684598c09e5903cb96062db81971e2b5bd909b2e0c6c18726b6155a386706c00c1c8ab696122c39b607a22c3501147e7f836825aa4372410773560fcd180c962048d380d96e0a5bf81eb76088d480e97e098d784114a03e5781a076007a9804e3e016258638be17d3e0334f62853a8b14ee2c93c8ca362c45e132675cc71591cf0de4d4388354fe94bc390f4e6203ddad8756905ddb22766c79d6b1b0002852393b2eec5c9e80a20e28c868f22163c4848f083424e0a0bf0104fd8893d3563b487800e3e014000a156091c9d97763cc587684bb7a0865c81c702280d200bb1214cd688469a315a10c307800c1b95e072169a289bb02390350110da0b6a60528f8110d180c962049bc813b6a054d380d96e0a4d480e97e098d784114a03e5781a076007a9804e3e016238b58900c22813d4f80cd3d8a14ea2c53b8b24f2329da31f,
0x182a3c109810001c7804005420c44849101b683815d285c8834884252244200510b2ce82cfb51943841c8a00702843c002130200038f32164e0200290c420c40c482b41ed0106a454260400071e0108410510b2ce020bb84e2e20e0ba8b62e62ce490326f4065c7018b6c0f2e5027966146638716263219391462e0fd8884335402cd296501249d8f9632de0ba3e8e40d40443684935e105c3817352039bf81e34e035bc81335a0f8d180c14a03ee182397e09add82296e0a6da81596204a5781a00e052c007b8464e8bc88d2f6945591cf75cc71e1326362c44379350e20d7ddad8756905ddb22766c79d6b1b0009f52371e078d14838a12cc4518884464c138bb13d9240c9c701871007dc0021b9409ee203db7812e638469821c25c81c56473de1326778c8dda31f000018838a10d71f0041a52ca02cd295e35615cd180c962048d380d96e0a4d480e97e098d784114a03e5781a362c45591cff76b61d5a41776c89d9b1e75ac6c0027d48dc781e0a13581ad8f963228c44220093551f47241c3a36003d906014d102d038138434ba10b1de424774480604e8ad3530b363c96b5c1552283732609cd501a34c0a6c60a1d982145d89ed9615b2481959012f62050484256e404838e030e200fb800437304c5ca04f7101edbc0973243c4c708d304384b9038de409db502ae1c0bdc304601c0a10f0000ec009434c9d4c022b239ef1193bc264cef191bb463eeed913ad63600050f1e0789f52306b63e694af04c4865c12093747e4d89f00627a560a086b48a2fa2b895ab61cc1c00306e4fc1d80128a0092482a28699000752078919a6b556bad489d15a32e9082655c15890457a3f2df16432249054003a903c48cd541ca4427a5605293c29f18063000288509a6b556ba4e81b93f14a4f0a7c6018c0d8018390e6d4c2cd8f25ad705548a0dcd501a34c0a76608517627b6404bd88140e404838e030e200fb800437304c5ca04f7101edbc0973243c4c708d304384b903869005d5a1506ac2bb1e1364ec9f9431d068c064b102469c06cb70526a4074bf04ce1c0bdc30466bc208a501f2bc0d03b00251401753268ac8e7bc464ef09933bc646ed18f9b1623eed6c3ab482eed913b363ceb58d800142ac03583c3589f78f34248e26ca33260e2c802c4c604f3001edcb0317140fb8f064e2425493071234269700105dc3696f14d1f83a17516c5cc59b7a0336d81e4b30a2c4c64009048c5c1fb11086c3c301aa0166944d9a30192c4091a701b2dc14b7f03d6ec111a901d2fc1338702f70c119af08229407caf03504c7310f0004ec9fbc264cef191ab239e5e44697b4a2eb98e1b1623eed6c3ab482eed913b363ceb58d800142ac03583c3589f78f34248ec784d8a527853e300c606c00c1c89b6b82a9aa03469814ecc10ab2025ec40a0720241c401f700086e6098b880f6de04b9921e2608709720701d80128a008a18e8ea64d1591cf788c9dde323768c7c000a15601ac1e27de3cd092393a63c6944d8486942aec39b6aa43724107762c5198889b0120918789fa96415bf81eb7608ba99348263988780064020e4604a64c13a490322ec4f5c7018b9409e63846700086de04b972071c401fb880f66087056473dde323768c7de1326766c78000a15601ad3ef1e68491d8f1a507226c4db440bb6047254c0a51f0224b1024de409db502aac8e7bad63600050ab00d7d4923977072c444d80627e34ca093e8b01f6280e3000510a113a69ad549e03729e4e401009212458029406263208391400e05087800001c798f32164ec580431028c4f5c701871007dc0021b9409ee203db7812e638469821c25c81c34802cd594663e4fcbb8ed89618cd180c962048d380d96e0a4d480e97e098d784114a03e5781a56473de1326778c8dda31f362c47ddad8756905ddb22766c79d6b1b0002855806b0786b13ef1e48e4ec9f909b061c9bd01968e50adb03c,
0x11150ac7b3440ba4180520f23642c3554c0a44248851f24b06c493101905140175302c43c0021302043467c232068448ed2724c010048031d601c0a71f00a1bc9a87106aac8e7bbb644eb58dbc264cef191bb463eeb98e0a3606000d68a42844f9238390104f189b1e62c7040417139c5cd2c1770885bc1727d0b31f416d8f0805e44697b4a2003a93116f0505a9b862e81b4e08110da1243593db00378bb8a10de4d438835f0e43c00311702e25c7b784f62848709e00f31c238a1024d6c43cb007d58ca83440b4900e0038007538a10370ce8fcb745f0bf12c31c480604e80313d2de504ce83b002514012490542942f34608a50c7475302cf09930a3606eb58dbae638000d6cb30784f92316f00e2841309f0d32f853cb90ded4839b4d35f5685f5551ba910e08380060dc8354f38090457a3f2df1446903b0029241575302c2942f34608a28d81bbb644ed18fbae638000d6cb30789189e96f0532d85e8a000ed285589f21b548804c10c2908263552b09241523f2de90457f5302cecd8f0a3606ef19180035a2901e24627a0e5221c1098914c8a433200012424647c902a79c04c891c74000ea40f0a18e8012014488030f945cc5c131cc84c0810f00001c0a30e4ca024b971f67a5090693b16b11861800288d081e8c31860f0018390a80dc33c4e06f12c7c4472f60001d347684d289f9bc0480206430f0c0c4828b11086c7c2bc131cc43c004af0352c4094bf04ceed913ad636ead20800e3c28659b163566e0cf9ab4c52c0978a400e6a4f3bad63628d81800e3cdd84f0a034a020baa4d2e671cbc88d2f6947c390f0e20d40016e2e05d93b8ca0105d5261734965e44697b4a3e1c878002dc5c0bb2751640cd3d8a14f23293b8b24ea2c5398804fe94bc390f0e20d40027c2ee2c450a7a0669e4652771649d4589760105c4e696f3989f4d038803f7101ecc10c2d543e8360065d45b1731660e42a37a032e1c0bb7f03cd2c5eb79026ddc0edb607970c11dbb0452dc14db502b6cc0d8a000e27c140a501f2cc22caf0cc0ec00c4e06f16469f8721e1c41aa731009fd2917911a5ed28ab239eef191bae638eed913b363ceb58dbab48228d81800079d49a171e27ed18d69a4190024123120dac442230f0d8c7c373170ee5d80417109a5bc1748c0ad1f83f47d05b1ec63c8b06d20c1286c0221ac84d9106960c394131cc43c001731665d45b17911a5ed2886f26a1c41a800e3cd19bb3786fce19bdb547129f4d026a4827180075248c0f0a099d09890cb824126e8fc9b249054003a92460789109f9701f04f80344a2845052354f3220ec00945004003a9142078d1c9d13c48a6346ed5435e910ac4511a4003a924669a0f1aa83927a63015a1131a83cc620d31682cfa80042545cc580a20e3dc868f22163c4848f08623060a1a60040240482400a3098786c65a2e8bb0082ea238b98b72de460b88d493242e4687f90a4b2409628fe395ca91a712621c09496fa7b9bd8fb35c02cd69383462666696c9826fe5c9bd96a4c65985e00e052098e621e0029a29d4260415399d35279c5081b34a7a0d39e92f2234bda51362c45e42eb778c8dda31f760c75d731c7569040071e0db6ce3d3113552c45293801441c7b90d1e442c789091e10c460c1434c008048090480146130f0d8cb45d1760105cc5b9713045d44716f17126485c85259204b148d0fee556bb8142adf508b894317456b5bd3456e4acdc542ed854ab4d514d24c335551cac09c00702904c7310f0014d14ea130212d498cb937b304dfccd2d85e44697b4a2ac8e7bc85d6ef191bb463eec18e800e3c1b63d31114a6b49c1226841995813835802cd7a86b66afcd29e834e7a4d18bb95c03cd8b1156473dd5a410006a8d44b114add8cf8812ec584bc88d000c3a3d88100e27c140a10252cc28cb0086295310a3606eb98e3ad6360038f3116246accf18e41c0ae8c21d41a44105a44,
0x1a9a175a283e9620493a8b2768c7d591cf4e62013fa52784c99d6b1b0006b523839010c598f4508b1178508032ec9f0b72762e01ac591c64f637cb98d7b2025e4604a71007ee203d982185aa8acaba1e5591cf778c8c001ad48e0e62c0a12ec9f0b72762e01ad901e803ee244bdc407b6441a4c10c2d545655d0f2c84a33260f558843b5a3c81a80886d477608ccf1f00ac442954d0bad141f4b1024ac8e7bbc6461bc9a87106aeb58d80035ad1d23839010c598f4588bc285bd27d3cc061c78adb9409ecb83198e11d591cf784c98001ad1429f435b5a3c85199307a6401e6b1087ab82b1ad0476a8186630279800f6e5818b8a07dc7832712128350110da78d3e1df9260e24684d2e0020b782e8fa258ba8b62e62cfa9816e3e0162c8648be195bc813b6a055bf81eb76089c3817b8608d88852a9a175a283e962049e1326778c8d591cf0de4d4388352f2234bda5175ac6dddb22766c78001ad48e0e40431663c4f4509766f678c0c38f05f72813d9706331c23b5b10f58c3d32728cc803cd5c158d50f171f00ac442954d0bad141f4b1024ac8e7bc264ceb58d80035a91c1c80862cc7a2c45e1432324927d0da78c0fb890ad7101ed9106930430ab239eef19180035a2864627d0dad50f10334f29593b9e04f6d813a8b04e62013fa522f223438835f0e43c0075248e0e49e9762dc5c53e1df0fd1fc8bd834065c8e42783a09dcf027d0f76042496f05c1b008c7d12c1ac9e9773be9ec50b790276d4864b007cd102ed4c0a4c40a33260f4c803cd6210f5705638e030d6823b8803ed5030b80042de80cdca15d318875c411330086dbc0eb6d83175302dc7c02c590c917c3286f26a1c41aab239eeb58dbc264cef191bb463eeb98e00035a91c1c80862cc789eb1213e720651716be5e446800ea491c9e9762dc9f13b9e00221b41686b0e91f02247f0da1bc9a87106a0018937b622de0bb9df00c5046893b0c7128a154f10ac4ce083b0025140134608a50c7475302cc5ce531f3aa918b78a50bceb98e00035b2cc1e13e0720209e1c138ee1c0bdc337c278038a104d2f853b520e7568542b239eeed910a3606000d68a448e0e58f9d50221ac9686d06d6382cc8a0dc9f05897638e1c41a86f26a001a989f63ee18e38082e2134b78a691815a3f07e2e671ec8a0ab06ad93b1d04f64853e8594f22a6c78400d80443593d700086de07571007ee208971c062e50ae2ea2d9bd019b6c188bc88d2f6947c390f0e20d43793556473dd731c784c99de323768c7c0031f6a627dc317638e2e64902f2dc2cacba0b2e27253a0330d80443593d71007ee2089700086de07571c062e50ae4e62013fa520e20d43793556473de1326768c7dde32300027cbb2784f89e93b1d00669d505a7940765817d820fd24c5cc7f14c5b8e31713929f42427b2405dc3ba7711f61c1dc8304a1b00886b36c5cc59b7f03ce380c38803ee0010b7a0336ecb45ca15d71044dbc0eb6d83109e00e28414cb617ad2855d521b89cc4027f4a41bc9a87106aac8e7bb363cf09933bc646ed18fbae63828d8180035a2912383962e728aa27806762044275161214412731009fd2978721e1c41a8007021b53b27a4f85c4e49544f00cec40884ea2c2428822e0718bb8442de0b93e87b8fa0b6c08494f6285bc813b6a4325803e688176a6052700086de07571007ee208971c062e50ae4e62013fa52f0e43c3883556473dd6b1b784c99de323768c7c001ad48e0e44f9720da9d9889c868e9e0199740109d45978721e1c41aa731009fd2917911a5ed288002e49d93d27c2dc5d8b81c636d618244820ee9f05897627a0018bb4b702e25c7b7e0d66d8274920645d89e86a0221b4e097516ce1c0bdc337d2f853b5212b1583594000c4ec2fc5e10ede409b8e030d6823b8803ee0010b7a03358c3d5b5219728574c621d71044dbc0eb6d83132735627803d2f31e2840920c0572c01f20b,
0x168c115a606f9701a44f00714206a570846842c85285e768c7dd731c146c0dd5a410006b659b1127e3e02247d1c85d89e86a0221b424d800f69f0a027b142de409db52192c01f3440bb530293101905cc59809048dfc0f38e030e200fb80042de80cc131cd6ecb45ca15d71044dbc0eb6d83110f000c3c4f89e00ec4842f1f00ac7ceab1739552c828a1052918e00380072d85ed4e2840dc33b4a3789049ba3f26d12c7c13e1640f46183b00251401249055d4c0b0a50bcd182286f26a1c41aab239eeb58dbb363cf09933bc646ed18fbae63828d8180035b2cda10b238c9dc6517139a5bce61771625e446800ea44fcb927a4f8500051071464347910b1e24246741a1270505fc174420206431f35ec5cccb11280e200fb800437101edbc0962800389f0d330430cb90ded746335b0aad543eb4d1c718452c5f0cb164324511a44f00331210a5046893b0c75388344a0ce0d80183916443c0071f00a918b783b0022942f34608a50c7403d1865140175302cac8e7bbc646ed18f8a3606eb98e00035b2cda113e164724b81c64f6484b9842b1e102418250d80443593d4ee780b78cd2ee2c53e94aea6059bf81eb76089c3817b8608dc7018b9409e638470de4d4388352f2235591cf784c99ddb22766c78001ad48e4f5ad35c142e05c4b1f35e020bb86e2ea170b98422de0b8b89839160da418258fa0b64a1bb0d8046cc8aa0d6791bc813b6a055bf81eb76089c3817b8608dc8090b982626494a2f2234bda510de4d43883556473de2327776c89d9b1e75ac6c001ad6b4d7050b1f4fa528041750b85dc3b9730845bc1717130722c1b48304b1f416c943761b008d991541acf227c333d4c0b3790276d40ab7f03d6ec1138702f70c11b8e03172813cc708ee40485cc131324a517911a5ed2886f26a1c41aab239ef1193bc264ceed913b363ceb58d80035a91c9eb5a6b8285c0b8962e664e497038c9ec9017308561c1dc8304a1b00886b27a9dcf016f19a5dc5886f26a1c41a97911a003a924727adf9c0b8971ec5d3e19938c5cc2117139320c1286c0221ac9ea773c05bc669771629f4a027b143d4c0b3790276d40ab7f03d6ec113800436f025cb90dee380c5ca04f31c2386f26a1c41a97911aac8e7bc264ced18fbb363ceb58d80035ad1d2393d698d6850b89622500041711045dc2216f05c5d45b1731672104447d05ade91d86c0221acf25890a7608ccb790276d40ab7f03d6ec1138702f70c11b800436f025cb90de5e44697b4a21bc9a87106aac8e7bb463eeed913b363ceb58d80035ad1da635a142c453e9400f4c9cd5d6210f4bcc7b5a08e83015cc621c82c4542b1ec27803906014284091092212c01f21123a43467a0f23642c353440bb49c9342320747c92c1b12553029004012c40640031d6c485945f0ca4f0e0b1f3aac5ce5009048c3c4fd4b20a2942f00702884c084131cc43c0071f00a918b783d1865140175302cf09930a3606eb58dbae638000d6cb36844f81c8b23c4d545648d1075743cb2128cc98d786c0221ac3a37a3cd1fc36a7c1625d859002012014a03110a55342eb4507d2c4090a000e27ce434608a01c0a10f001c7c02b17394c7cea8a50bd1643245f0ca1bc9a87106aeb58d8a3606eb98e00035b2cd238390104f5890b2030e3c17dca04f65c18cc708ed6c43c9309d58c3d27c162ac8e7bc264c000d6a47073178509770dac98d78082ea170b98429160da418250d8044358b22e277d3b9e02de3353e9e66f678fa98168a234a2c8648be195bf81eb76089c3817b8608cbc88d2f6944379350e20d5591cf776c89d9b1e0006b5a3a470720218b31e27a284019761642290502b20c0290891c21a97a9015b838b798c2a7aa86bda606f97012ede821702282c49544f00cd3d886b2c2b5c7018b9409e638476b621d078db41a3f8858d021244ab187aa50412120c064e519901e821e00109810e3e01588852,
0x10060e45913f349c7c02b471b52cc2283b0020f461b431085140175302c9cc4027f4a41bc9a87106a5e446f8721e5ed28ab239ef09933bc646ed18fbae63828d81bab482eed913b363ceb58d80035a91c9e9320d8c381247b18e02064311088c5c3bb120da5d8041711045bc174841111f83f48304b1f41686c0221ac84d890a760c3927c1f0e0010dbc096c7c544b90df56d1934d1c715835c5127cddc0edb3036de409db502ad4c53cbf04c5cc59b7f03d6ec1117516ce1c0bdc3046de80cdb6078280038a501f2bc3309f05104c7310f0000d8018391644fcd271f00ad1c6d4b308a0ec0083d186d0c42145005d4c0b17911a5ed2886f26a1c41aab239eed18fbae63828d81bab482eed913b363ceb58d80035a91ca08f80105bd2b97139c5dc58f5302c5cc59b7f03d6ec1117516ce1c0bdc3046de80cdb6078280038a501f2bc3334310827c144b308a5e44697b4a2ac8e7bae63828d81bab482eed913b363c000d69414f83e0031410d64ec1813d11915c4ac490b512c623471b450c7403d1865140175302cd141f4b1024d4c53cbf04c280038a501f2bc3334310827c144b308aeed913ae63828d81bab482eb58d80035a4f81c8b22644ec4d30e13c9191c44d1c40e001d4a25250c7435d3e6d48f834a3ded24c33443d40f4b9cc92d72f8b54b62d32d498cb025e290038371282840d44716b2b84203b00251401249055d4c0b09f0512cc22bc464eeed913b363cec18ebad63628d81bab482eb98e00035ad0c4200a21a758859132124ec838f78623040100900a30996a750125c8a118e27e45632b028a23141e136a68a750981021e0038f82000e879888f86c0a51aa0616981bda41859988fe6010d9701a65a0e713c01c5081a95c211a10b268c1145285e28a00ba9816790badde323768c7dd831d146c0dd5a4175cc70001ad966114519062e30684990d26d0505f808012014488030f8c384f3173949191c0380075289483b002924150a50bc0dc4a44716bd4c0b34216504c7310f00145cc5a13021c7c1000743cc447c3ae638000d6cb30784d89b8082f6918b783d31c50cc693f1f05140134608ad20c2cb41ced3037cb80d2d5030cc021a278038a10352b8420a50bc0dc4a44716bd4c0b342164ef191bae63828d81bab482ed18fbb063a000d6cb36223e0031413024ec4d13d1191649544d20f12d78000288d1da4b5527c5081e98e2f6024b92466aa0f074000ea4d0da4b4d6aac44a198d1d05090683d5d84ec5a945004003a934388e2d415a1138a83ce220d38682ce110c22041cbda13021c7c02800ea4d0da4b4d6aac45238082f60ad089f841e639069f7a30b640100900a5ed0588a8305dc038144260438f805001d49a1b4969ad5588a4701041cbd9e588c4a4a18e807aa1ea589e62888d87891076004a280282639887800a2e62d09810e3e01400752686d25a6b5548f0640297b2da4280520a056424882113f083cc720d3ef4610e80401200cd34152e201c0a10f00084c08000623c780410c20c4400510b1e24247800021c430834152e20189d88b2865c8a08ea27a3a41e0030724dc8693647e478838a2a9427e0aa1f61c0901d80128a00ba981614a1789f8f8482a8522aa2a9814a098e621e0038f80575cc70001ad966c45238360124dc0510b3a44245a42224f06849b1f3aac5ce510f001c7c0280035a2912380920c4301c9370060e4e503d50ec5849b145b706c7a4194b80ec00945005d4c0b34830b2d073b4c0df2e034b540c33008689e00e2840d4ae108d08590a50bcef191bae63828d81bab482ed18fbb063a000d6cb348e0d80490d26c028859d221a3d0848ce20e5c61112783424e0ba21416a780400900a2440187ca2e62e098e64260408780000e0518f9d562e72989085e3e0158709e48c5c2a7142a944a52298d07000c1e8c527a230a1a672760c01b8948a0456258f889275e2397b076007a9816,
0x10060e45917516c5cc59b7a032e1c0bb7f03cde409db607970c11dbb0456d40a8a000eac4e59431d02940783d1872bc33343108d1c6d09f0512cc229450040ec00f5302cac8e797911a5ed28bc264c1bc9a87106aeb98e3bb644ecd8f3ad63628d81fbb5b0ead2080035a058124131cc020a310f000c806fb0f202c98433111bcc7c90b17241c7c99a7a3929dc47d9605f6402b58f08161c1dd7f07560424c930712342686c0225c00406b27a5bc669771629f453b8e030e0010dca04f6f025cc708f2e437b5b0aad3471c5f0cb1446913c00c4fc5eb8803f7101ecc10c2d543ec5926c4ec1f14133a50c7437703b6cc0db790276d40a973166dfc0f5bb0445d45b38702f70c11b7a0336d81e0a000e29407caf0cc27c144b308a0d8018391640ec0083d186d0c42145005d4c0b06f26a1c41a97911a5ed28ab239ef09933b463eef191bae63828d81bab482eed913b363ceb58d80035a9181f2e200c0818f94ae3c29c5000714a03e5786613e0a2598456b61562f8656ba31a308a52780189f8bd2826749d83e2863a01b0030722c81d80107a30da188428a00ba981675cc7051b03756904001ad48c9f4538887000843601190a20ade04b0d6424b8008b1214e5c86fb061c8b782e69a6b93e1408fa25aaa8dd4f64ccbb8c94885c38f1a468e369bc813b6a054b98b36fe07add8222ea2d9c3817b8608dbd019b6c0f05000714a03e5786613e0a25984506c00c1c8b20760041e8c3686210a2802ea6059591cf0de4d438835768c7cbc88d2f6945d731c146c0dd5a41776c89d9b1e75ac6c001ad48c4fc5e83727c2ca278546962f65b82914001c5280f95e199a188413e0a259845766c79d731c146c0dd5a410006b41c8b200c4fc6993d0c850c7414133a0f461b431085140175302c4ec1f00035a91a2c93603f7101eb8934130430b550fb164320360064f0030391644fcd203b002d1c6d1431d0ddc0edb3036de409db502adfc0f5bb044e1c0bdc3046de80cdb6078280038a501f2bc3309f0512cc2294133a0f461b431085140175302c4ec1f2b239eef191bae63828d81bab482eed913b363ceb58d80035a9193ef1e14e092098e60103208780061e1b18884463e1b98b8776241b78fac22ec020b88382de9fa4902f8fc1fa458369060963e82d8f631e4730b0d80453c8a94ee23d3aab5b26ae8359e4b2e0c6c7a09b0e66ac18724f84d9c7018714866e5027b8cc5a63847986a3dad8556aebec1b00307216a2f85f8b69b624030076005a38da07a30ca2802ea6059bb81db6606da283e962049bc813b6a055a58bd96e0a5a98a797e098b98b36fe07add8222ea2d9c3817b8608dbd019b6c0f05000714a03e578666862104f828966115398800e20d4bc88d2f69443793556473de132677cc91d731c146c0dd5a41776c89d9b1e75ac6c001ad48c4ec1f1140120908300a826398869742163bc848ee21e0000381461e4059308662237b8f9334f40cd3c8a94ee23ecb02fb1e102c383bafe0eac08490d8044358324ea2c2498382e0020b782e8fa258bb8b12863a1bb81db6606dbc813b6a054b98b36fe07add8222ea2d9c3817b8608dbd019b6c0f1c7018b9409e638476b61541b00307216a2403068a0fa588120760041e8c328a00ba98168be17c5000714a03e578666862104f828966115398804fe948379350e20d7c390f2f2234bda5156473de132675cc7051b03756905d6b1b776c89d9b1e0006b52313b4f84d81200828cc3c80b2610cc446f3201bf5fc1d5810929e819d9605f6402b06c0229e52b27516124c1c48d09a9dcf006b27a5c00416f19a5dc58b17332c7cd7a7d340e380c38803ee0010dca04f7101edbc09731c23cc10c32e437b5d18cd6c2ab550fad3471c6114b17c32c590c91446937703b6cc0db790276d40a973166dfc0f5bb0445d45b38702f70c11b7a0336d81e0a000e29407caf0cc27c144131cc43c00036,
0x10016e04f8cf1ceec18e80096827c6685e75cc70004b314a1781e3ae63800050cb2b6c0f0313ae638002db09f0c40a1d731c0012c84f82825eeb58d8009602946601575ac6c000a1b6a054093ad63600050cb1024431d6b1b00027e58db519403dd5a410012b85280f036ead208001436cc0d81a756904000a195e06969ab239e001c95cf18c241591cf000e42e68905a4ac8e7800b94e3c5e81856473c0038eb960610c2b239e002e238916407d591cf000e22e281f02eac8e7800b84e1c0b82156473c00380b7a0840f2b239e002dd37f03cb1d591cf000dfadd8a7422ac8e7800b70df44b12356473c0037cb722000cab239e001bd5b703204d591cf0016d1bc81303aac8e7800b64ddc0e8334fe949398800009f13b2744f49e01980b362c44d68160006b8d31a8344690d500b0105ed2897911a000bb1742dc5c0b900800e28d81800140278520070221c41a86f26a0003506c02271dc38176a41cee1861ab42a0d784114a17a5902856473fddad875cc700024735027c1cb1f1086250891d21a33e9392684640c0071e64ec8404005620c783780b34a2f0d18bb356988d38cc95c03cd6816362c45d5a41001c78d41ae5542943300b34a2f0d18bb356988d38cc95c03c5200713e2bae5a1a6b6198d49e714211d55a0fb70840d78cb560a17a9804e3e014d6816362c45d5a41146c0de1326f76b60002476929f02384506c1bca18e807aa1c360116283f03593d35402daa21771007da61a2700084d281c34e140d184fb88226de0759701a65a0e79640a04f00714a199c7018b9486ca28022ee2c4d78cb55683edc210560a17a9804e3e014d49e714211c379350e20d4d6816362c45591cf778c8dda31f760c75d731c146c0fddad800091da4a7c6b6198e827b6c29e45497201163c2017516ce1c0ba7719570c3797139a5bce64573b64f80313b14e5044b13d1080e0019431d00ec009450045dc58ab050bd4c0271f00ade80cdb60c45e44697b4a2ac8e7bae6386b40b00048e9f0d409f0da0d81e06f086c411d4b1218de16038702f6d0815c30ded102d4573b5120181aa0166940e4b80d268c279a70a12c8141af196ac142f53009c7c0287106aeb58dab239e6c588fbb5b06b40b3ae638ed18f80048e9f0d409f0724ec539c64f6d893b8ca2e8020b7a572e2738b9a58ea60138f8052ee2c4bc88d2f6944002474f80e4a08963295491831707ed29634b72d16e80f37e1665c80417516ce1c0bdc30dede80cdb62aed18621713be5bc66c5730113c9e44a1185dc589aa0166940e4b80d268c279a70a12c8141af196ac142f53009c7c02bb363cac8e797911a5ed289b1623eed6c1ad02ceb98e3b463e00123a7c35027c1c93d10865aad23363e185a92cb35e32fddad800091d589a813e0e62b5c30de02cd5a62346264d28ec34e33153acf552b40d6816362c440071e35caa8d45cb14a198059ab0ae6940e1a70a068c27cbf37d2e034cb20506b40b1b1622eed913b463eeb98e00035c6a2e1b1f13e1840417516c5cc59b7a0336d8abb461885c4ef96f19b1284613c00c5043593f06e4ec1845712b13c2a4490b40e00183708ad681f1431d00f461b53346e1c0bb4b426dfc0f345204d0c915c30476ec115b502b6cc0d83b00251401177162ac142f53009c7c0297911a5ed28ab239eeed913b363ceb58dbab4826b40b00048ed253e0a108e0189e86527617ca09d927e7622f0558986b000144692509ad83708a4181b003a9e215a31a10728d989948b6c0f2b11519666e19307162e0fcd500b34a11a63027b968681d80135e32cd180c962048d380d96e0a4d480e97e0981e8c368648ad981b28a00ba9804e3e015d731c35a058d8b11784c99d5a41776c89d9b1e75ac6fddad800091d588a16b40f819493070e380c1700117281396f05d31c2386a0231f44b35b0aa1b4a21771db17c2f93a00c4fcd213d2645047c71f00a9181f036,
0x113069005dcd1206ac1fb91214c58ca5991555488035d3649088883c0060e473c603ba0ec00f53009c7c02a7c08e68c064b102469c06cb70526a4074bf04c6bc208a501f2bc0d0a017800123b490d65dc1b44627e39c3647b2bec384f57e07352870b42136ac50983d5fcd282a35a5fbc7c02a7c08f6ec1137703b6cc0d8a01791381bc5e4e000123b490d65de2313f07239c2d038006d148103d20eac076c4c1351201803b003d4c0271f00b6d40a8a017800123b492ee0d89d8d20d91ecafb0e13d5f81cd4a1c2d084dab1346d484a8380060f4654560d60ec00f53009c7c02a7c08f70c11b7703b6cc0d8a017800123b490d65dc1b4462823283c4c813069005dcd1206ac2bb91214c78cb5991555685f35d3649107527c08e68c064b102469c06cb70526a4074bf04c6bc208a501f2bc0d0a0179180ef00048ed243594107a328031411d44fc8893d1d24ec4583c0060e4d8b5d2ab664dd1432f80dc4a4941b1590cc24529c90ca6a412988fc8f44716aca12a0051235284fb1e1f2c586b31013ad088fb0e1025d846c822c91f0da57e3671e83448a36e1a80886d60ae44c538630edf88cb7d3dcde0c21ae01669c6c9a517868c5d9ab4c532491cbe2132d880cb51cf2c0664ae01edd8d28a400e27c651a93cf04c7310f00145cc5a130200ec00945005d4c0271f00b6110327c08e00123b491402f00313d1a44ec31c501c712833b4c0a6d18395881116083f4853c31fca09740105cc651770c25c41c16f173248179413b24fcec597063130d635b08a0d8019431d00f47886c0221ac78039108914c8a43320904a823f561538c95622a2c507e3120a2c98389aa0166bc20b8e030e200fb800426940e37a0322942f1a70a068c27dca15d318875c41136f03acb80d32d066db60c52c81403b00251401753009c7c02a7c08e00123b4935027c6500627a1909d8638b01f6250676a80d1a3072b2015ac107e91a35e3f9170005113eb7b7121b4a103727c500b98ca06ce1c0bc8a0dd70c30b1e0dec44653260e3318873120a2c802c1aa0166940e4b80d268c279a70a06bc208a50bd2c8144c02180038f1a813e1b4bb861026de016db51951f0224b00860004f9ab0da5dd888ca00c50cbf1411d44fc8893d1d24ec45c4d20e000a234962a8f9202424880f47884506c00ca18e807aa1daa03469814dad031b2025ec40a0b2c2b41d80128a008007526929f5c0b8971ec541c06b1e01123e8e42ec4f4350110da125bc813b001eeda8ca68817658043a981498806f63e2138f805700086de07571007ee208971c062e50ae64c1c66310e6241459005835402cd281c9701a4d184f34e140d784114a17a59028980430002474fa6a04f8391080288393a21a3c8858f12123c2111278282fc0406f21e0000071e64ec4d90b1e6201bc048050de00c758070280038f327626c858f3100101bcb19ad02c00050a46e3c0f13e86b63e0584d9ad02c00050ab04fa91da171e0d60f04d9612f22340047b2ec235429ad02c003a927c56043c20ab239feed6c0001486bc208cbf76b60002b135e32d29fbb5b0001579af1602c038835f0e43c002752e20d4b63c85d6002668a52648fde42eb0013304f931632f1994000b9c27c9831878cca0004ca13e4bcb5bc464e002648a5246261e2327000286645cc130c5de132600131c5292204ef099300014331ae502715cf0993000b9427c5710e784c98004c613e438dfbbc646002608a521a0f5de323000286605c407a225de3230017104f88921aef19180098027c8616a776c88004be14a42411bbb64400050dc3046099ddb220002865f82637aed18f8009722948184b768c7c000a19716f025875768c7c005bc13e1d434bb463e0025c09f0d25a5d9b1e0012d852901044ecd8f0001436ec11029766c78000a196e0a4b43b363c0004fcb7b763e098bb063a0025a8a51cec49d831d000286dc4b41b44c1d831d,
0x1b6a0563d8c70d80443589b6ee076d981b1402f2098e621e0038f80500091da4b8f7121140313d1185043593f06f12c6245712b13c2a0380064ec6903b002d2c24587076d4c2cd8f08050c7403d186d0c1cd7f074ddc0edb30369f023945005d4c0271f00a5d8041710a45cc2148304adfc0f5bb0445d42e48b06ce1c0bdc30465bc1747d05a1b00886b136de409db502a2805e00048ed25a30361500c6cb02f6b621e4984eac61e9939466402a22f865278018a08d107000c9d8d28945089f9bc06e4181d801696122c383b2863a01e8c36860e6bf83a4f811ca2802ea6012a78856263218b87763e1b80482461e1b23d8c76ee076d981b82639887800622110bb0082e2148b9842906095bf81eb76088ba85c9160d9c3817b8608cb782e8fa0b4360110d626dbc813b6a054500bce3e01400247692e3dc4b4710e0d2c80566aa2b246883aba1e41c0038b21909e0062823462514227e6f1a5848b0e0ec1d8012763481b906a9e215898c862e1dd8f86e0120918786c8f631e098e621e001888442ec020b88522e610a418256fe07add8222ea1724583670e05ee18232de0ba3e82d6f204eda8152863a01e8c36860e6bf83a0d80443589b6ee076d981b1402f13e04728a00ba9804e3e01400247692e25a3b2015002cd585834a1c26003db8a07dc4856b220d1aa8acaba1e59094664c1eab10878be1962c864278018048242821ad8f8a827e0dd8b8dc2760c18885261e27e2b895ab61ce27854aa62ae2485aa9a176a590507000c1b8456b40c6cb02f71c329bd0e59260e24684d8fc352098e621e0001d8013460325881234e0365b82935203a5f82635e1045280f95e069a287bb02125bc813b6a055a5848b0e0edbf81eb76089a9859b1e101c3817b8608ca18e807a30da1839afe0e8360110d626dbb81db6606c500bc4f811ca2802ea60138f80500091da49710a4681c401f68e41ae203d6aa4201b003982162ae8790728daa788564251ab11516263200482464c1c58f85762e0fd8884361e180d500b34a119ad99c98c09ecbb0db96062098e621e0001d801346032588126f204eda81534e0365b8296fe07add82235203a5f82670e05ee182335e1045280f95e0681e8c36860e6bf83a0d80443589b6ee076d981b1402f13e04728a00ba9804e3e01400247692dedc70ca28cc9838b200b131813cc007b72c0c5c503ee3c1938909524c1c48d09a5c00416f14d1f83a17516c5cc59b7a0336d81e4b33700241231f0aec5c1fb11086c3c301aa0166944f17713704c7310f001c7c029a30192c4091a701b2dc14b7f03d6ec111a901d2fc1338702f70c119af08229407caf0342805e00048ed243589b27ae380c38803ee0010dca04f7101edbc09731c234c10e12e40e0001421acbb1a513c0f95809b07a41dad845686252261ac06c27a239e5286328a2802ea60138f8054f811c500bc00091da486b2ee26c62c504d2d3029b1828762050484256e0010dbc0972e40e1a40166ac7e4b41b56e44037d6092053c3151e20f07424549490d24a414908fd2394500468c064b102469c06cb70526a4074bf04c6bc208a501f2bc0d000ea4d253e8a10d65dca18ca07ec58641aa016c48369a51c31f83a31f150c442937a03356c39d4d0ba024125b62aed4cd1b45204c3c4fab013752c82b4313cd18620380060f483c4c1491284613c00c4fc7394119511cf2c131cc43c0003b00251401753009c7c02a7c08f6d40adc304668c064b102469c06cb70526a4074bf04c6bc208a501f2bc0d0a01784ec6900048ed243597706c5084f14662e3b59304e64020e49032918129c701871007dc0021b9409ee203db7812e638469821c25c81ce3e015bf81eb76088002471421acbb839010c418f1a51c21b23d95f61c27abf039a943853e0476ee076d981b1402f0002476921acbbc46072d0c4f0ab6966daa90dc00091dbf06b072e05c4b8f62e3b43c4c8,
0x10d64fc1b93d14915c4ac4f0a913471145005d4c0271f00ad242280048ed29a91422740e44a831b2c0bdad9b071c14ab187a64e1bd90079ab84238f80562210e5881263e15e5f82600091d3e86d143249aab163560dc3c8082de298ba8b68fc1d1bd019b6c0f2599b862e0fcd500b35ea21c3817352038d380d3460325a0da34a27ae182397e09a5b8299620485008713e33cb98d72e2136dc880918129be9b5001c79c4976b081ac429b50d4045be0800da186dc0cf13c21cd49e714218ec29534f82c78f805692114002477125dc318062821ac9f83727a2909d89a8ae2562785489a3881c0032863a01b9b007a30dad0316a6165a58486860e6cb02fb1e102c383bafe0e8360110d60ca4984eac61e99386370e05dbf81e6ee076e1823b7608ad981b076004a2802ea6011a48454f82c5c709be3e014002477125dc5086301200d70005446c7856423275060bb90618802454315326c5c76d5145c0e0692451ba90ccbd5432b57100b5c154c60a1b54068c8041d982156205048425765856d9012f2302506a0221b442b90120e0010dcc1316f025cc90f12e40e1a40166ac31a412a1588a880702843c00753008d2422a7c162e384df1f00a68c064b102469c06cb7052dfc0f5bb0446a4074bf04c6bc208a501f2bc0d00048ee24bb8a164e18c9f83600650c7403d1944ec4e03b0025140134c0a6003a927d48165ec4b216aad75212440703493614200d164951411d44fc8893d1d2000a2240642d55212442740f46525d838b7c8400aa424708586a4206260d892008024018c46224400381421a2f0048a821e0000071e64ec858cb1620c3108b108272c4c758070280038f327642020830031880ad089c541e711069c341670909810001c780410d1780ad0698f41e46d0891da5c6ae8f925a4e498020090064a10588a8563d8038144260400071e64ec580431e20e2b00510916841c7a90d4c242cea41a127094aec2b5ce00087327642c58048a82e2434bb1071e70505fc16350020a33130de43c00000e3cc9d90b1663cc40378062821ac9f83727a2909d89a8ae2562785489a3881c00306e4b8a18e86425180482407a30da985963e1b98b8776961218884461e1b1a1839b1e10245836906096c383b8fa0b63d8c7afe0ea098e621e0001d80128a00ba9804e3e015a48454f82c5bb81db6606dbc813b6a055bf81eb76089c3817b8608c002477125dc50b270da2145213c00d134711411a24ec3183800650c7444a2844fcde03d186d183934b090d0c1cd820fc0dc975870775fc1d06c0221ac2537a03323441c7f0db53c42db6078c84a3313190024124b3370c7c2bb1707ec4421b0f0c104c7310f0000ec00945005d4c0271f00ad2422a7c1632bc0d4b10252dc14cbf04cddc0edb3036dfc0f5bb04400123b892ee285939ab0c620e4604a642518048240d40458f85762e0fd8884361e180369b935402e4914735e7c8d2846352038d380d3460319305298c09e5f82696e0a65881295e0685008713e2bae581882639887800001c79c497771c26cc41ae0cd304868a400e6a4f3aab59b71059000e3ce244f0a010e02cd587135e7c8d2846352038d380d3460326302797e09a5b82996204ae5818000e39930a10a402cd587134a1199394798c09e499b9b96061c784571011cbb0082e2148ba85c2e6108b782e9160da418258fa0b4360110d626cd784170e05cd480e6fe078d380d6f204cd180c14a03ee182397e09add82296e0a6da81596204a5781a1402f000247692114059ab0b0694383211f53001ec8d0ff7140f9a30192c4091a701b2dc149a901d2fc131af08229407caf0340005086d2eee202384e9240bd93946b2e0c59012e6b61141b0a868e21ca18e807a30da1839afe0e93e04728a00ba98046221118b87763e1b80482461e1b0bb0082e2148b9842906095bf81eb76088ba85c9160d9c3817b8608cb782e8fa0b5bc813,
0x196e0a658812b6606e5781a140200ba88e2de2e24687fb228f4360110d618ee281f7120f9a484528a0081d801ea60138f80500091c0280a21644c8493b20e3de188c1004024868bc0121e58b86700a309968ba626355908fa2ec020b98b72e23524c90b90a4b23f8e572a469c09496f63ecd706655655a6693297240e5985eb64074520076ec694d49e700e05087800a68a7509810e3e0144f889b8a07cb78b82ea23a4687f0d8044358637120f8002471402000510b1a04347a10916841c51c2444d0684980021cc818b0090f20288697620e3cc849122161aa0b1a884889a0d9a901019c87800001c7990312658c5c3380a21644c848b420e28e188c1834b740100921a2f00381421e000028c2a68a7509810001c799631701019c031411d44fc8893d1d24ec4583c0060e4d8b5d2ab664dd4941b1590cc3284a8c787cb1013b228dbc7c36850cbe037128914a724329a904a623f23ce44c538630ede0c244716a01448d4a13ec586b1ae01669c6cb4223ec3840c822c868c4c9a51d86ad314c92472f884cb01992b807d7e3671e83437e0f229003b7634a6a4f38a10ceaa5625b9100df4dad852a69f0589760c704c7310f00145cc5a130200ec00945005d4c0271f00ad2422aa759827c44dc503ee241f00048e1ac3186762e0fcd507096e0a5c483e00091c358a10ce464d706696c4045200735279f8f80513e226e281f7120f955a12b7629c002476fc2803c80b35e7c4d2870352038d380d3460326003d97e09a5b82996204ae281f000e20d50a10e01d23f86d6f406589948b6c0f2599b814001c52a62e3e0144f889b8a07dc483e2ec18c002470d6c58d58670105c41c16f1725d45b1731672481937a032e38295b6078c9c37cb3370c802c31f0aec5c1fb110866a8059af3e2e1c0b9a901cdfc0f1a701a68c061a513d3001edc30472fc135bb0452dc14cb1024280d2b770d11ec46f1f00a27c44dc503ee241f00048e1acbb0630dec806fb2610cc7c2bb1707ec4421a7a38c5bc5c9aa0169dd051731ae5c426d9615b248191a513d6404bc8c0941a80886d0e4e380c5ca436e1c0b9a901cdfc0f1a701a68c0635a07d70c11cbf04d6ec114b70532c4090a010edf44b09f19f6e4ac9af196ac087a7d0ce5dc31f53009c7c02b4908a00123b8907c020ba85c2e6108b89822de46245836906096409620005d9be37e70c1b43928392cc40b7008b36af0b884d6bec02460568c49cec8834284019aa8ca2823a89f91127a3a49d88b07800c1b867696122c383b6fe07add8f896c0fea90dc62c2552199047ea8d228dd4827fea7192aa86559529264c1c5900586283f1890516303f4baa772e69d8d500b900c18d7841724319c002134a071be0806f40645285e34e140d184f072212e71309944be6310e980432de0759701a6dc0cf968336db0629640a04f08735279c508790d804435885b0a54c1d80128a00ba9804e3e015a48452ee18c002477129f4339ad89c0dc9f00628219ca197e27a2909d89a89a8b4a2802ea60138f805692116a819300091cbb27d0dadedc09722e8c56a9b4a06e19c041711045bc534841111f83f5890a760c3934d1c6d1c33c5127d12c688002ec9f436b7b7025c8ba03728219c15a112968354ca0f237468d3d265c347c9280401200c75b1e15882c4542327505c798091504186200702843c002130200038f319626c8593b1612a1e58b83f35402cd281c97012ede821702222c485369a53c9e8648b01f41b0030722549d944562565aa034b7025ac80566f858a4983891a13642882900608a18e82e00201e8c36a6164ba85c2e6109a58482de0b9a1839b1e10245836906096c383b8fa0b6bf83a35e105c3817352039bf81e34e035bc813346031bb81d14a03ee182397e09add82296e0a6da81596204ad981b95e0681d80128a00ba98040d804435885b0a54da48452ee18f8f80500091dc4a7d1421e403141,
0x100a0038f3122ecc81872ae9181b45007e05ee380c59710d7285727a0ec278439ab1082840adb4026de016b880fe1b00886b0c724c5cc7f14d1f01716e0105d4311731ae5c4269434c9d4c0271f04001c1624700a0018b3122ecc995748d0c41f9bd019b06812db0624f41d84f08735621050823b8405dc30367101fc360110d618e4505c8fe504a1a64ea60138f82000e0b123805000c598917655d234ba8620166bcf69ab3706a4071a701a68c064b20786944f4bf04d2dc14cb1024280d289f0c56dc0cb7b0e8ddc3471f04001c1647b11a0018b1768fc1ac318082de2e4ba8b69240c9bd01971c14adb03c64e45259851622678d500b34a278350110da1e8d784170e05cd480e34e035bc8133460305280fb8608e5f82696e0a6da81596204a5781a1400f8b98d72e213646063e3e0800382c000c59890082ec41d9083e0105d42e16f05d22c1b47d05a000bb1702e4de1c306d0f402cd281c34e140d184f9701a65902813c198d78cb56043d3e83eb0a8158aa22a3a7eabf952b0e81ec819bb2e2190802b4f41d9078db41a3f957872a504118787c004024028e064e45188865356210d49e7426042098e621e000a1a64ea60123d88d8282890588ae3e0800382c48e01400316624020bb1076422801f00b34a070d385034613e5c0699640a04f06635e32d5810f4fa0fabf952b0a816c3a07b2066ecb8864f41d8d588435279c5088062a88a8e9fa4200acb900841e36d068fe55e1c8b8863a504118787c004024028e064e4518887a2ea238b78b8426042098e621e000a1a64ea60120a0a28563d90588ae3e0800382c48e01400316624020bb10764323031956b64075550666ec6945200735279c0071e1406b84f06605027803cb30a229531000e3cc48501ab1086e0d50709640f1c484ab6e064350116f62cc368256fe07add822e3e0800382c904108003169185cc508800936006f06c0229e83b06b094abd07379026e20385b502a280329ab33c50d327530091ec46a4700a0038f3122ed2318887a0166bc209a50382942f1a70a068c27cb80d32c81409e0ca6a4f3800e3d1e9889aa1401940886d2701ac345b203b2c06637634a29003800e3d1e9889aa140278329a513e22450870b8a07dbb868712128350110da196c819bb2e2193d07655e1c8d586363256e9091c4200ad078db41a3f993928a504118787c426042098e621e000a1a64ea60123d88d9260e123805001c798917685482990c8c2e200c3188713e2b850852b96061c423d71e0bc0071e924c9acb5910da194262456b48fcb713a00c4fc69a4332e90555c580fb570840360060e41f14133a0f46193d0cad0c1cb4940cd2c24354068d6cce03b0025140124905450d3275300891c02800e3c41d08d96b2361ac257e4fa0f80183907c0dc3e83d46e50468c5f0cb1643244a1180ec00800ea4d69aab4a6904f432852140695c78bd13e189bb81db96b46dbac3b66af40071e624c39932af0e42bd2004c278019228be27e0dd219002760c11f8ffab61ce27854aa62ae2485aa9a1741c0452826741e8c36a6165a584868a1eda18394f80cd3b88f4f68213c954b1e102c383bb02126bf83ab2c0bec40880d8045c00210d60c9c38176fe079bc8136ee076de04b71c14ae1823b7608ada815b6606c5000713e0a25c8fd96614452a6228a0092482a286993a980490a20a498384ea0d523805001c798917164cc60d58632e04f8032451ba4f432d5435d1782a93b1380d80183b002514011434c8d3029b5a062504cea4700a003a9589b2e9f41e03808a0189f83727a2909d89a89e152268e228a008a1a6448e01400752694501a403907c00c1b9b0072be9ad03107a30daaab9b2c0bda19454f843e49838562564b8008b70259c7052ac61e8b9842ab8805be07264e1be41825afe0e98b83f640161c381763e15dbf81e62210dbb81d2ee11cd50709800f6e182397e09add822,
0x18282890588ae3e081bb81db6606dbc813b6a055bf81eb76089c3817b8608d238050000180417720e2843681f0166ac7e9a503868c064b102469c06cb70526a4074bf04c6bc208a501f2bc0d000142c625c85503f23441a7c16324c27000ea45dc50b26274c800f80306e1541c85a8be17e240300000e9a203c6b64ec018090063040295c65a2e9908fa93242e4687f0d80443596472a469bf11999a4ca5b10114801cd706671221c4f835356210d49e7a68a75098108600cc868bc21e0038f820000019890082ef20a128a009442dca91a0d8046669320d61a05200735c199bb1a513e0d4d588435279c5081f9302ea468838f6205960c16423018787c0040264984e00a491939162763ba1291282c33a098e6a68a7509810286993a98044f82c61803321a2f087800e3e08123805000019890082ee4241f158278019228be27e0dead87389e1501c00306e190a099d07a30dad0316a6165a58486860e5aa034b2c0bec7840b0e0eebf83ab20158360110d6129c38176fe079bb81d71c149c401fb8608edd822b6606c1d80128a008a1a6448e014007524fa4e9934926412305081f0060dc3e8390a916469c4e06e4f80314133a0f461b4b090d0c1cb5406961c1dd7f0756402b06c0221ac2537f03cddc0eb8803f6ec115b30362801ec9228f23441c7b102c9973321180c3c3e52e53600804a102ce0144913d4aa4ec77a0b2db0a8ea4251a1068354131cc43c0003b002514011434c9d4c0271f04001c1627c1625d81724700a0018b31201042c1e9b971ea403601198e4883586814801cd70666ec6944f835356210d49e7001c798947a9262801e80a21644c8493b20e3dc0010e2190c01987e55e2c24687f35c199c488713e0d4d588435279c5082e6423018787c0040240289284a3420d06a214028848330d8044358626224408383e8263988780021a2f38f82000e0b000316624020bb02e0166bc209a50382942f1a70a068c27cb80d32c8140003506a84f8351657156738803eab81732118000804805125068350070590946800062c020bb06d216284170806423018787c0040240292464e45a1291282c33a098e621e000360110d61898891020e0f8868bce3e0800382c000c59890082ec424198030721501b94f89c0dda605327c01ac4088282675c002107a30ede04b6a80d1a18396961225c8fd4f80ccd50764f637ec805671007d8c95b6423029091c0040250816700a2489ea552763bd0596d84a3420d06a076004a2802286993a9804e3e0800382cafe0e9bb81db6606d3b88fb0e0ed3c8a9b1e1024288291a1353a8352e0020b9842906095bf81eb76088b782e8fa0b5bc813b6a054ba85c9160d9c3817b8608d23805000c58041760da2855710b05c1626003d3541c2e281f0002859038803e1bd9005863e15e6003d3541c19305297e098501a513e1d6e281fb7a085c7832712129c092b9260e24684d90a208b80082ea504b99172de29a3f0636ee1a38f82000e0b23d88d000c58bb3100d61881938e0a524c1c0a034a5c00409f1125cc8bdc503f1f831b770d0e242506a0221b44017511c5bc5c48d0c4abc39327250c3c3e002012014ae32107d0ac7b4241eb04c7310f001c7c100070591ec4680062cc480417620e0f8ac13c00c9145f13f06e4ec1855b0e713c2a4490b40e0018370c8d501a5900ac504ceb8803e0f461dc407ad143db43072d4c2cb4b090d6818cc10b09f0199aa0ec9ec4359605e9e454a7711e9d41ac9307163c2058707760424d7f0745c00438702edfc0f379026ddc0eb8e0a45cc405c30476ec115b502b6cc0d8a00fc0ec0094500450d327530085bc5c17511d234312af0e5c7c1000705891c0280062cc48bb32061cc983688000c4ec2f93f1a64f43245e0ab1603e94500450d3224700a003a935b280d541b8641137140f89e34ae242b3774736446fd7f2a49e83b1ab10850d327530091ec46a47,
0x1a3c8928d1a741622a0d8a382e3cc83110008024018eb012baa1803300e050878004260418b019001c7988b1365a430158110d61a0368206ec6963d88d14207c00176e3c2781000a2122d0859758348920b1a7a3ea628d94b42062483914008024018eb21a2f00482c6401618905164c0b8d50359804325902800e0508780062c0640071e350c404f82c1ea418b890d1e5094aec1417e00087310642024160082e62dcb88d490a4b23f8e5702525bd8fb2ea238b78b897240e5985e91a1fc5200735c199c488714207c00176e3c1b44f0200761b008d862401ac4f27a0ec690059af0826a4072af58adfc0f1ab07e69c069a301829407cbf04d6ec114b70532c4094af03450d32753008c580ca4700a000bb71e14207c90a7a0ed63c202af5946ac2b86c022c786406b0c4c441917705ae1c0bdc30472fc130a00780240fb1203250d32753009c7c1000705891c0280062c0642486c0236006f06b13c9e83b1a4016abd071ab08650d32753009c7c1000705868c064b1024de409db502a69c06cb70526a4074bf04c6bc208a501f2bc0d0a00785dc16a4700a0018b31106413a4903264e255c709b6405718c2257101c2120f5838744d584320c441880360d40443682d21a2f0020090063ad89019e3e0800481f00e0b2588121400f0003162ee0b4031413024fced93d30116495456468d501a3530b36404b93b1dd63c96b880e04200503c02d228371ab0ae41c5131e1910547010f000514011434c9d4c0210d17842c3541b124010048031d6c480cf1f0400240f8070592fc1338702f70c118a00789f05886a0221b416a4700a0018b1776200d86431f0dcc442248b06d1f416f1f04001c163120320240fb790276d40ab8702f70c118a00780018b1770da0b472b7b1f61b008c7e1ab2cc2f06b0d05d81e0a400e6b83337634a27c1e9a93cf1ec40b0f122010048031d6c480c80903f04c7310f00145cc5a13021c7c100070580018b0a00782558c0fd6401619302e3540d66010c9701a78f82000e0b189019000c58d409f07a54abf2394f41d836011356989578b00d61a05200735c199bb1a5286993a98048f620587891008024018eb6240640481f82639887800a2e62d09810e3e0800382c48e014003161405d84f03c0e26a81acc621c000d432613e0b88709e00f31c388a54c46a832c7b11a5dc170a103ec64d541c2f0c405f90a015054b8b271504347a10916841c51b200f306849b0e04904c7310f001c7c100070580018b00903e21dc407f13e184360110d60ba4984e9183ea418d635279c5081f6326aa0e178214028848b46202fe0a97120e28c868f483424d938a86401e58702482639887800e3e0800382c000c580497705c4065b91914801cd706613e2bae581871e0c9bf964001c78504829241ac170110d60c8368c792613a3d06c2ec1d93d8a1700085c4070b7812dbc81355eaf9bb81d3561825c85571c14ada815b6606e5781a286993a980448e0140071e61ec9988b1814207c0510b2ea4347a10916841c51c163510684980803243c0071f04001c1600062cc480c806276770a0a6627e75c9e97d8b24aa2422a0785798f0ac68a1ed9304eb02391aa0349240ca3e165b2025dc709b34802dc40703566e25903cb6e065bd8740d40443681f35e104d480e34e035bc8133460305280f97e09a5b829b6a0565881295e0685004a8483d48300a2120f88583d8fe1b6418d64f82c4bb02e21a2f08780028a008a1a64ea60138f82000e0b123805000c59890080322bd2004c2780191f8ff48a2f92190027e0dea685dab61cea98ab89e1501c045b10221c0021b7812e5c85590a50d8c95ba424710802b41e36d068fea504119001f27600dad031b2c0bc01009926138a099d00a3819391407a30d888446a6165a584868a1eda183971c26e3e82db1e102c383bb02126bf83a71011d09810076004a28024920a8a1a64ea60113e0b1,
0x95d64000c0400084800400000179c7c0710c000000040003a64300000084800415f1f01cc4801310002cb000000218000fa1aa001330020006580002c1aa0013000180064000c1671f01c6a40689e00200188001262278008009980108609e00200260003109c7c071aa000284010006240083371f01c6bc008a10040004f0010532d801000142008208a5002000d780107ec580c9aa0000025b0024c5c7c071aa000000528012cc4180534400642c779091dc4e80313f06e4f4c644f0a80e02294133a0f40810d1780241230f0d91ec04b5a062d501a34c0a765856b4b36d6404bd881401a808b800421b412dbc096e384db7f03d2e40e3880e16ec111a4016280039af0822942f1a70a068c27cb201827c1aa7c01fc7c0724700a43c0003b00250c0b945005d4c024130285d804316033208091a901a000d500000c4fc8a9412fe4f49e13b4d114462c4e5e4d2cdb38e136e203834c0a7620503800436f025cb9038690059af08268c279a70a01a80886d04adfc0f5bb044280038a50bd2c80609f06a50c0b9450049f007c820246a406b16033c7c07176010000d503d02097c8400a84449c8697a20e5e48586a63e05a16ae98366a41e8c3010025a183900a2440187cafe57d870816ee076d981b650a064a30f720242e60989921e0d200b35e104d184f34e140350110da095bf81eb760885000714a17a5900c13e0d4878004f803f8f80e48e0158b01928a008038138260528b8102ec02241012352034001aa8f60257fb5d2ab18452d993744f0034941b05043593f06e4ec183284a915d7c44f5e71251583c25201448b52412d28cd344404d088fb1e1f2c404eb0e1036398558660f600b057e367228dbc7c3691e83406a0221b40d395234e44c538630edf88cb78309334994c92472f884cb62032c06637b1f6290039ae0cce2443b7634a284061a53d627c1aa7c01e50c0b9450045d804316033c7c0744703152c0a83b00304c0a5170206a4068003552c80606765a2e9898d56423ea4c90b8fe3964687f62c0678f80e2ec020003886f4e503681a47091c02a4902a002a58153ca50c0b945004002238184c891c02f53008000a1817055d4c0200049205401753008000a2802003d4c02000076004c5a130200028b8101cc43c000008260500271f01c003a9804021c7c070004260400071f01c00087800029c7c0700000e04c3bb160325d804000904048589760100013e00f1925d804000e3e038041a901a000bb00804c280f3cbe01c000d480d0105cc5b9711a85d44716f1712149647f1cb2343f86c022e04a4b7b1f6e24c406b0d06b805b7633e69c6c9a317730486cb92072c0664ae01e290038a1018694f5cb302627c1ac7b11a6ac2df1e03e000bb1a801002cd784134e034d180c14a03e5b82996204a5781a0006a8d41a4142030ad13b0060f4619450040ec00b5c154d6818b54068d3029b530b2d0c1cb450f7d4c9a59837765817d900ad6204427c393254c1c9307123426c851045c03d27711e5cc21390120e380c38004363c2058707720c12d810935fc1d06c0237304c5ca04f6f025b8702edfc0f379026ddc0e86b13d3243c4c708d2e40e3880e170c11dbb0456d40adb3036690058a000e6bc208a50bc69c281a309e9ec9989f06a6ac2df1e03e91c028002ec6a2598132ba0205e4243a643015b2c3e8c802c3120a2c40161aa06b33098cc02192c81409e0406a4f38a103e000bb71e03e0ad06a9742252d079f9]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW_sound F_4 c_K_4 11 c_P_4 (by decide +kernel)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_4 (List.range 16) (by decide) unsat_4

theorem eq_2_0_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_2_0_1 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_0_0 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨0, by omega⟩
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [eq_2_0_0]; intro t ht; have := lower_3 t ht; omega)
    (by rw [eq_2_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_1_0_0]; exact lower_2)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 6 => (48 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [eq_0_0_1]; exact lower_1)

end PEqualNP.Outside.V_meta_104121__k9.Helpers

theorem PEqualNP.Outside.V_meta_104121__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059696016956907150099087360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059696016956907150099087360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104121__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_104121__k9.Helpers.lower_0⟩
