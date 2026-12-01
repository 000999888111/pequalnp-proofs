import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101791__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938463463374607350161735680 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446744073709221888 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4294966976 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (65512 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4294967008 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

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
0x10000000000000000000000000000000000000000000000000000000000000ec13e000a60000000000014b8000000014b2950000000000000000000000528a4d4900000000000291000a40001d700000000000000000001d60000004b8470007540000027a4488893c00000147800000000000000000000000051c0cd46800000001460000007500000005e000000000000000028b00000023110514000000005123b5442870002e41b1d350c000bd0ec276000000000443ad42800000001422831d47480004521e00000000000000000001d2000140e80e44e8bc80014e298528a4000744000002f00000000000000000000000000000005040000000000000000000000001408003a0000000005009fce79ce0000000000000000000000000000000000000000000000000000000000000000000000000000039a230001cc2ee5d89ca7e0009f4000004f800000000000000ba83e0004e051a7b4f44dc0017405c72c9b1350009e4000000e25ccb9278394724e410e0001c00b800170168739342e200013a771929d93a8002e0000000214e839939a72000000b780016e71c868002665b8b696c000000860e51903907180000000000000000000000000000000000000000138a704de000b596a0009b800000000000000004da0000000000000000000000000000000000013610b2d2388b41c600000000000000000000004d62588526a0009a4001c512a384001c44d0000e18004ce42400000000380378b61289980000011600132967264000000a24c898ce100018e00050a623824c4e01bf0009853025f4bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0df00000000000000000000840000009740012f4b837c000000006f40000000096d2d00000000000000378000000000000012c8004b095d2b2550004b80025414094d290000000000000025a00000000000000000000000000012c0000000000000000000000000000838004a21f400000000000000000000000000000000128000000000000000000000000000093c00000000000000000000000000000000000000000000000000001486f08a000000000000000000000049c0000024d00000000000256000950b549824c131bb3746e40010600041416a4b0b20940024a0000000016606a0003e00000059400000000924001040249203700f48e000000000006e0160000b0000000002c80000000036e0512303d000000000002c6000000630360f0120000c41ec368570000000024536c0012200000000000000000000000000000000000000000000000000000000000000000000036a6d0b124300000000000000000d980000000000000000001212410000000000000000000000000000d9000000001200922c22d03087a0000000023f00000000000000000d88003601e42b23e00027c001af0005805983b252244000000000008195f35c1451ea3c000408001010d80443c1281ba000000000ee6b4d623b0a08e800000000224d59aa4728e02200024e4006e0c60d61a827860000000000000000000000000000000000000000000000000000000000000000000000000931a9000000000000000011b8000000000000046c0000000000000000000000000000001fe578590db0000000000000000000235350000928fe2482c40000000031400076000000000000000d0ae8000008d0000690d05707e80000000119800086000000000008c9189a70840011822f45c698d29a40008b51622b454000000000000000000000000000000000001149a3000000000000000000000000000000000000000000004506886d0d900000000000000001139a144c360002254482c0d000000048c00000000488ad9211ae000cf99e1106740019c3366684f000332480ad11f3300ac0d0550120180400b00e0280280d,
0x100000000000640c7d8f31d000000000000000000000000000000000000000000006380000000000000000000636c698cb1843c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043a55cab000000000000000000000000000000000000000000000000000000011e1ac00000000000000000000000000000062e00000000000000000000003f000000000000000000000000031600000000315000c50000000000007d8fa6262bcaa9540000002715312021c430750008708e88f238274428002a486d0d21932a00000000000001890f943000000000000000000000001350bb11620c3d8721642a54586b0c616c29848000000000030860ec1982800608c0c0030200000000000000000000002a06510a213424844c9a1032464507a0e41a8310594f236828a7209602000000000000000009c6004687c2ff29a531042071aa81902a0440664000000000000002025fcbf57e2014007fc6a0d315cbec8cafa0be4600a8c431e08c0c074296be47b81f5f0bdd7b000000bd57a2f35e4000002f10200040c8005e000810004018000000c35de00177000000000002ed00000000000000bb000000000000002eb0000000000000000175000000000000005d2000000000000000000000000000000000001740000000000000000000173800000000000005cc00000000000000002e500000000000000b900000000000171ae2000000002e15c0b7c00000000b796e8000000016e1fe5b6b696cad831c000002d7000000001fd294b5800000000000000000000016a80000000000000000000001fc000000a48000000000018d000000002d4000000002d3000000000005a40000000000000000000000000000000000000000000000061000000000608f600000000000000000002d15a07ec000000e600000000136238c60000002100000000020c568003f4000000670a862c00000290000000c0000000000660980016780000012c29947000000002ce0000004103a1a40000000001cb340003905462800000000000000000007e4002cc3f000000000000b2c00000000000000000000016500000000000000000000002c93120000014600000000000000000000003ee0000000000000164000000b1c00000000000001f6000000001f53e8000329453e60006882958c00000000000000000000007c800000082b14f8ac41021788b8000000c8a21f05862683200058400000040070b04f78f5158b0000031310264f703f038000000000000781b8d03da3d0000000000000e83019e7b07980002cafcf588d17e4595f04a000000000003d4000002bd00000000000000000000000000000000000000000000000000000000000015e1e9000000c3943000000000000000015d80000000000000000000002ba00000000000000000000000000000014200000079186572000788be00000000000000000000000006140000017a7a15c000156610002b7000260f38000002a8671e60000015b0cd092000001e522a60c000bc282ad400048152ad1598000002002eab23c800158ab0000abc3f85c55cab4f1aac0b600d558cc000001552a90fc00000000550a9cc100000000000000000000000000000000000000000000000000000000003c400000000000000002a6000000000000000000000000000000000000000000000000000000000000000000000000002a50000008a000000000000a80000000000000000000000000a90c0800300000f08002fe5f95197d0005f1512a10003c05d9e0000000001df3bc000000001de500002a0000774000cb53e7708980000076c5d000000000ed13f2f60014f0ca000000000000263b94e8000000014e29b000a68ec8005320000000000000000000,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019280000000000000000000000000000000000000000000000000000cb9592b088c0000000000000000000c91110000000000000000000000000000000000000000000000000065910b230000000000000000000220000c88000000000000000000000000000000000000000000000021f64200000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x1362b61d82dc56465c0003d6fb2bc52a4728e290264b4490ac8cbfbb57cec16e0006fa6bd2419756285957b1055ac3d55b0e552c3553a1535cc455aad9f76afbc38f6000ac8cb808352038d583c9682fe58839140018d784c34e918d2a49346ba0d681a14a0344f865362b61d82dc75ab6851ad7f76af9d59fd000d0d88ab3b712b91680406e60c1c85b8a62c2240410000e9a7b440784ecd28072762c09e87527e19e290bc8a025e260bb2825301c00407a16a239a306e11eab909aaa382a88b548806521aee482bb51fa6848e1cca194a076060a280049203c00752692d35a7b42688d19a571f34801ca0a2d27e6949e9a427668c0014428511cd19a527c01e2305a27a8609d9940780101c8cc06e11ca094baa4422a8893076060a2800001d49a4b426945091f240486bb8d213c00f1182d13b3280f0020371520e43f94140e4fd02d553875389883b03051400000ea4d35a13462848f920aed0b511cd183c0084e8038371540e43f14140c4fd0213d40555d3454c18c0ec0c145000003a934f684d10a123f4d0065228e448631d208e347e3880024848d5a1760090da0dc3581b904142408770de4600037e6fa1c0b9aea0121ac3186d06d2144847e09e1bc8c0006f4e04381715d20243585d0da0be4389e8f810c37918000de1c18702de9e00296f13c5c4481730ef218204840632001817541a1b00487102b1ed7586b07d62c515892696142ca780549dd752754f09cd74a7b0445dc0ba7d1865e4c771e03c5ed457871ec1bc8c27f5ce001bb3786f4df9beb81707d4cc70052ea1a8b98692e2138b785f2f2638bb817e3c078bda8a001d4e3daeb0d25c802c7a02a5c44e16f1081c00486d07e1ac1f175419618e45851cc5ed4506f231e1c7b0006ecdf9be9782ec9c93a2775d4138b80058f4054b78840e0024358990da074baa0b2e646ac4a78b045bcbda8a0de463c38f6000dd9bd3812f05d9392754f00563d85f0e0024b70050d62003681c2ea828b9a092e2822c5936b005b8bc98e2ee05f8f01e0de460bda8af0e3d8003766f0e0fa9a735d20185085313e12e5b16496a91851ad7766b75d82dc000290d3a4600c27c560a10a52e524cb22c628d6bbb45bcebd6d8001486952480613e234508399766e258162146b5ddb2df75ab68000a4346ba179f871ec0013fae75e5e1c7b0002f6a2978f871ec0003791801069cb21a52c668cb14b70a72cc294b10726a5838a000c29406caf5d227c32db91d6ab0cbaab5d0aa5452a75ceabc8b9ab028ac57c9ad0bdc780f2b35f46bc8c7521ec6c56c3b35baebd6dbad5b5eed5f0a35aeeacfebb05b8ad56c800f0e3d8041a90c269c3d1a50d868c2b1af2306b42f1ab029c780f7521ec6c56c000f0f2bd7480834e1e8d28853461d25700d1480185086613e194d4b06b743b2dc93a35e460d685e3560538f01eea43d953ae7552a28d8ad87567f451ad7766b75d82dcf76af800787556ba0041a50d868c3a4ae01a2900309f104284251a960a69d81dbd5156d8749af2306b42f1ab029c780f7521eca9d739b15b0eacfe8a35aeed16f3af5b7eed5f000f0eaa54500d95e158520063440204f89a142204d4b0434ec08d2b01b7e74eda0e835e460d685e3560538f01eea43d9d59fd146b5cd8ad876cb7dd6adaf76af80078754eb9d76e28598001e42cc5d98a16600078cb9975e28598001e22e55d58a166000784b9174e28598001e02e35d18a16600077cb8973e28598001dd2e15cd8a166000770b8172e28598001db2df5c98a166000768b7971e28598001d9add5c38a166000760b716f628598001d7adb5b98a16600075ab68fee28598001d59fd5efeed5f00056ab657b7bb57c000d8ad85ebeed5f000146b5d777bb57c003142cc5b18896bb0e1db8956c806184d08016275b5c780f03a002dd95f6293fbd487b06e5e0ea9667865f02897a61b5b78756ee1f5bf8857062b5c4003ddabe,
0x1352184d185695c0345227934e6e8d29b99766e0d8ad87567f4003426ec1c0b7b4e354aac041af09869d231a54926b45a0a53f46a4129a33706c56c7bb57cac8cbbb65be001a71aa9766e13c382064de4225be0e56d4408a000c27c46ab232eed96fbad5b428d6b8000e05bc524ba4f2014bc8ff2ee470b991b2e2270ba88e2de2123d0152f6a28003426ec9c93a2764f49e038a76032915322432cc0012424048c8faa7a640a883d0021120e428055222fc41d160090facb0c0d3444484c0fc3045243c01800e3c00c8420c414c408631b4c280c9e0074800649d9a547e9a01d81828a0012480f001d49a103c6884f8a01424849112334f4c0014b88602de1e4bb86b2ea0424502890006cbda8a000c51beb872f05c835a5f00a5e4571772385cc8d9711385d44716f1085ed4500007a9c93a2764f09e838a5e0b0c64bdcb81594849709e00c8402a0a10a483d2d4b20aec485cbb45bc28d6bbaf5b6001091ab14905e0e42241483002a5d00c27c7a8a10a72fc44cb60f6c7c89b163bd49c97d1e37828d6bbba5c2ecd6e8003562921100541e96917142346000a230e88e8b80ca474c2914e0243260904dfa3f37c0012430ea969640296f0f25dc35975021228144800365c5749735d41a80497929e5ed4506f231e1c7b000628de9bf37d70ee053e86c0e08d02a2114b483d2c8004248290651d45e0300197d00a3260f8d78282740397a000c418d80820e8b00486b3dc1b4c3d872e561037b4b3cad20c144e0671343386f2300001eb7c0e0dfd3e93f456024359ec0da50ec1a76b105cda62b668eace28875894108379180000f43837b7009f49ea2a0549ecc9a794269dd092754229cd081781f1e1c7b27f5ce001587523589f07c00a21a8b085a2b2128a883a2900043a182290a88453020f4be8352f20b4ba00109534444020d595235223cd388634a214d1874362b60001ae54caa1552ac358ab8529a71f22910a7bb57c0001eab135a560d386b648ddc13a7a0556ccc4a7941e9dcc8a753209cd0709e00c5d8028a10525d4cb1732b05c4ab96f444918a8b0f45e29426cae0345093c9ac1f114d1a447556ac8cba7f5ceeacfef871ec28d6b97b5140001eb434f85e3a92b02ae020d7862352184d387a34a1b0d185635a178d5814e3c078d8ad8000ddba9caf4f401ca08fe2763f22b94189a451a90516900465f0f596812c4f0061420a45284d95c068d60f828a0009e92327e3f629a34774b85d82dc146b5dd59fd0000f5a1ab04f85e0a17524f20184f88d1420a45284d9762d25701a3583e3a9aef69e610a2a34146b5ddb2df7567f40003d686ac13e1788a68d16cb1b34e508039411fc4ec7e4572831348a3520a2d2008cbe1eb2d02589e00c284148a509b2b80d1ac1f05e49347b17c1b0048714f56293c93f1fa4f491945001d4c0f71f18401c76ab10e36cc73bba5c2ec16e0a35aeeacfe86f230ac8cb80007ac39a186a6ec9f2291a700a5dc629730d25c42717511c5bc4247a02a5e45727326c9e45117b5140001eb0e6ed62c38a7a00a5dc629750d45bc2f9732365c44e47a02a5e4570700121b5782774f49d53cf5303dc7c610071da5ed4506f2300001eb0e6861a9bb27c8a56293c8052ee1e0b99582e255d8d9a728401ca08fe2ea154b789e2763f22b94190c102269146a4145c10326900465f0f5b7c26a5a04b13c0185082914a1365701a3583e0bc9268f62f8a28005621c6d98e727a48c9f8fd2f6a2959197774b85db2df760b7051ad77567f40003dea4d0dbb27c8a562836af00549dcc8a753205d80297532c5ccac1712ae5bd1117924d1ec5f06c0121c56ca7b26e9e45127326c9fd73f871ec5ed4506f2300001eb43ea4dd8a1b1a0d49f2c5ad900a5ccac1712ae5dc8e17511c5bc4217915c5ed4500007bd48a1a7c4e49e13d0715b25e55715262a91cd500835a3e65a947b702e0d7a48346158d286c34e1e8d4861,
0x155cac1c3a0d0b29e0155840609dca72752352043b97200a5d5059714309ccb716f4f16040e38005d6f0413820656f84d27f5cfe1c7b17b514ac8cbbb65beed16f00070edf44f86d4f81c0bc1764f4de10602a4f28353ba0c4ea82d3fae7f0e3d80027c0e09e9391754160a93b9754f24d2c7064b100c53a94d916182428904feb9fc38f6000e1dc086d4f81c13d2722e28602a2114ae83d2b20d4aa82d2a00042545d0383b35869e5700d54e4ed54910556445d59fd000d0ae19ae558ab8529c800a5c43016f0f25d40848a0c92001858f3976145ba7a42eabcbcdb81705ed452b232e0038f1426285e0b93876fa1b4d524663c5d8bc80c00a77001a9a83035a0991e20c028858d521a554848fb012551238a02ec015872042f23fcba86a2e61a4b884e2de17e3d01500e02c878032f6a280071e684dd89d9426295283893640650c7ba40246001a1376358d29c3b7e6fae05bd314079d481c93a246054382348f68103681d61e282c102648c0653e0f848a5a1589d4ab6615a305c6a648e250422784d91fa022865c92480fb8425aa58cb486422a98cc27e0ce2784856465c00752684dd8d634a70edf9beb816f4c501e03927490091a0747ebf800752078909201432e412c4f00696a1b450881354022da044352095bc02f9749e63e0432dc014bb86b2ea042400300d88d0bc94fb0a0593e0f82e6ba8b8ae9562a14388156922ee3da04aa21b9878a048c0652294c89a1a0a000747e808a280049203cd1ae834a924d3a4614a69d5797955a3aedc0b85564455491054e4eee109635e922a58cb760b7051ad775ab68d8ad856465cbda8af0e3d800752684dd8d63876fcdf5c0b7a6280f01ca4227c4e92013c2844d91a0714ec9ec5ba752701b40ea791449cc9b27739161037d8e3996081358a2e961cb927c1f0ac54234e56ed215a3460b914891c4c2b7128215b71d4ac8cb800ea4d09bb1ac694e1dbf37d702de98a0396a64f49181948e26d22aff49203c007520789092023e28681c4da4603250803a452d05047f55b30b15d5c14500092407a4321154c6613f06713c24000ea40f01c93a480d291f13c6a48180297718a5e47f9750d45cc3497109c5bc2f97b514001873428f6810029791fe5cc349711385d44716f1091e80a9772381c11a27b4ee1b41fa793929d4e3a7321b6183827c1f0ac544b7f08a5ed452b232e003a93166296e9bb37a702df5a1387358d2d0085442280507afd41abf105afb42607c0071e010434f2a014201508600a41a6ed07a5b4169608488721688c8399fa3676a90aa1a32a760b8b983aa808780342607d8883c9620e5898579661485000614a6e44f8ac972161d7adb768b7851ad775ab680071e6306ac040053740300198100aa9d96a52012c4a6698d00e02e1822921e00e9a22242607de42cc001c78d58a53720101caaa06eaa40003aa951181e34332801c9ea18276650001442805091f24027c0f4c215e62e5c4bb0054f4978bc8ae904b04b991b2e2270ba88e2de210380090d62003688c4f24c93b96d4ea5b13996bb160f6c3972afc2d93e0f87040c9bf8455621c5bb82735a06adf072b7619ad983895e0a45000614a6e44f88d9766e1a59e589c0cda79848a43f4bda8a0de4615919776cb7dd9add7567f451ad7001d489f83d6866a87ea2b4f83e1bf1650e23e9589d235c022dc835352184d18566fa91cd68f996c7e65700d69060a2686734a6e4d39ba9766e1a79848a43f4d8ad856465dd9add7567f40075227e0f4d50a537201ca0a0627e8109ea0228a000007522745091fa02226c7844d2737b2f87aa0c0a88448389e00c83d2d5222fe2841c8040192c01e0032fac411620b15b08c6c41f1ae418050095444245780701643c01a1303fc7c0a0a53172e1253ba5c228d6bbad5b4ed16f000356c658d90a2190750280727a80ca0a0727e814a2800001d489d1420789050180835e188d683b,
0x12f6a280024762ae1dbe86b2760101e85a0721f9a181a68a0801b8aa358022c08ce69c6e0d48256f2110d583c9741cada8819620e6578291400184f89ab7e0c9c185daae256438786365fe919074201510792f41a6f6a60a18f8222931136203240200c00629d058ad8463620f8d78282748300a2126ea23a2e216949879ef21a7940380b21e00d0981f076060a2800ea607b8f873346ba0d2a4934e918d8ad856465ddb2df75ab69d59fd146b5c0024762a6b83597763e9f45200837a0101b8a907a1681c87f6980b1a181a68e098d6008b0633cd48246f60865c083b6e12a578291400184f882b7a0b9c08633566eaaa89490a2c98c97ba424b90805441e4bea708a8fc1da931136242e40200c00629d068d341634a118d983a2be0b08700e02d0981f076060d1ae834a924d3a4688e8b9879ef28a003a981ee3e1ccd8ad856465dda2de75eb6dd59fd146b5c0024735c1acbbb1f4fa2900410937440cd61ee96a51d5393b5524415591135e921568ebb702e1d82dc56465c005c36fad245293b53e0100651d45e00d4f20d3fe82cff4192b401c05a1303e0038f31501042d2900727a4949d9a82821a09f8678bc50a260a8000511a4b5b2840dd2501948259d1f9c548624ead0f0aa011c002486929112335306e91c020393d00dc23d624dd5445a800074d241e35a48a7a0020393d00dc23d624e154437000074d241e3276b4c5123a44398d4828d8f2892f860b8712cee970ab232e0013e9ad0da286e11cc168d3cba4ba0e562d625bf064ed96fab232e0013e9ad0da285c1243022d2437cb417f614c3db906aec16e2b232e0013e9ad0da285be222058d34b9cb8107624a1dbd05ced16f2b232e0013e9ad1421b5c02070e2d081dab009a6b0041af0c56cc73b773f06a4309a70f4694361a30ac6acdccae01a6c56c2b232eeacfe800e3d1ea498706b4294fc04d3587b958a9735e41ae51d771c6203600955a299558a5552291538a30d6126d902798e7ed591970de461e12e40011ea498706b4295bb9f801442c8f9092b241c8f4125380100610d3ca01c0590f00600d4dd1740e84c0f800e3cc3c041ef014424579071ae4349090b2b5070be41e3010609f808018015530033034d11143045284c0f90f00601c05b1b35ec64afb2d488c548071f02e5d8029794569d540a735009e53fa774fc5d4da17124e5bc6e59b59566564d97591264fc49331121cf84853df2044c17b514001c137c71ce49ca3907001c0b906d3020a93e94f4f664d3fae7f0e3d8000704ec9e1392742f28ac029771b65e49317b51400187b432e45b8b81748f44994c3614a6ac0269ac3dc6bc82dd0532e50fc3803de1b00486b09326121c842511ec34aa7146aa4522ab14aab4535b204f2e4c5ccd31aac8cb86f230f21663b45bc001bb8a50e05cd119b9e3e45cd500855c69cd288534e218d187435223cd8ad8000a99542aa558294d71ac3dc020d681a35608cd480e95e6265a04b13c018d784c34e918d2a49346ba050838362b61d59fd760b7051ad7f76af959197000c3da1db31487b00486d3d41ac24b763935fc9947b0d21bc8c00061ed0c381734f2724041a901c6b40d1ab0472d05fcaf052280031af09869d231a549268d740a52a4aac762a91d2a9c745bb21f6e41adb71d56d48737f3dcdf41f37b3d8de4f586a01227c602ad2781b4a25c308ce1d06ab10e2abcbc5b31cf60538d834e96142cd87393638bb1b15b0ec16e3ab3fa28d6bfbb57cac8cb86f230ee97080061ed0c381734f2dd8e480835e188d684d35223cd187434e218d288535654a5700d362b61d59fd000dd9572b0558a99542aa14a548041af0c46b4269a911e68c3a1a710c694429ab2a52b8068a400c284332ad51027c32dba08b6e41ab7e06edf41806c012aac88aa9220a9c9d86b0517084b4810ef2082848b1666c56c3ab3fa28d6bbb35baec16e2b232e1bc8c0000e05cec2376,
0x1685c7c5006b2ea820041af0c46b41d9a50d86a4479a710c68c3a4ae01a290032ad27827c412ab1d8a9c745c308d6f4175bb21f6d487387050e0431b7f1e8de47948b0c1214484834791f51b9ab028ddcf0d7f39e9ec1107134f1ec7f97702e6c56c3ab3fa28d6bbb45bcac8cb800685c7c5006b2e27cc0296f6005e5081754145cd049714105ed457871ec000bb0704e67a80486d3d41ac2486f2300023d070afcddcf082a4fa7193c9324ee5b53a96c4e65ad3fae7000d093d57f39e014bc9b02e64a2439f190a459c103269c6e1c002eb7c26a5d08db782084f00614a69cb79ce2ea700b89bf5624e45083855a299558a5552291538a3b6409dbb015356051579178f63fcbb8172f6a295919776cb7dda2de146b5dd59fd000d0b8f87134e134d61a735e3e8002ae0e2a99542aa558ac0529a73906bc7d0a400c27c32dc212d6e41ab863e6df455c8b0f32006e0a35aeec16e2b232e001a12ae0e2ab05016f39c134d61a71480184f8c0b86118d7a4870e7d1be2bf91458240810146b5ddd2e156465c002ae0e2a99542aa55828158175380720d78fa1480184f865b8425adc83570c7cdbe8ab91618240127146b5dd82dc56465c0034255c1c5560a02e26fc029791fe5d4351730d25c42716f0be5ed450006845da3d8ff032914e0243260904dfa3f37c00124246a966f8ca34240952d2c8000780e9244468f6c38e68052f2404b889c2de210ba88e9022ac380090da076c102668c1fc1c0044ea739399cd06e92acb1cf6b4912a708a2ee6f5931e162a3b98911261c04a159a283035a0b99c8264788300a212868869c5216864a189b07a611228e448631d208e347e38ab490b65a1f41d81828a003a98c34f2166c206f6ee09ed98386f6086db84a8608a487803e3e1ccbda8a0de4615919775eb6dd59fd000df53eb4914291c35172012714029792025c44e16f1085d4474811561c00486d039600103440fc0e00227539c9cce6837495658e7b5a4895305097737ac98f0b151dcc409f30e0250ad14418241054ccc132b20ec0c2790b361037b7704f6cc1c3790896d4409431360f4c22451c890c63a411c68fc71569216cb43ec3045243c01f1f0e6514007531865ed4506f230ac8cbbad5b4eacfe8006fa9f5a48a148e1a8b9009212868029792025c42716f0be5d4474811571e80a8700121b4e2d4e1155305097737ac488931027cc380941733d054cdc133309e42cd840deddc13db307050c4d83d3089147224318e90471a3f1c55a485b2d0fb0c11490f007c7c39945001d4c6197b5141bc8c2b232eeacfe8006fa9f5a48a148e1a8b900921a7148097800a5c42716f0be5d4474811571e80a8700121b4e297737b5384554c142c488931027cc380941733b054cd41323e9e42cd840deddc13db307050c4d83d3089147224318e90471a3f1c55a485b2d0fb0c11490f007c7c39945001d4c6197b5141bc8c2b232eeacfe8006fa9f5a48a148e1a8b90092168640393b0824f4211410d04fc33c4955b12d58c4c1500d8020390fed141034704d6040e58303a0ec0c145001d4c61b790896d440b7b0436dc252b232eebd6dbad5b40013eb491420f0a154da9e1b4e29842828689fa1928654c001440128f9202424880f4c20be0d80263d0db0e255037918000dd83500961e5dcde9842828689fa1928654c1e00406e2a81c8cb69c6e1a18b69741cabf915b7e0c9bb82735608dc185db660e257829aae25643878a942823d0db1400198daa361c0484f9fc83c6820991fba27608500a72a7dc86a27212480838d69326d611aa48323b99687d0106f45293b6900592096747e7153e02aab49ad3d99263c244bb0052f28ad3a9384e69f4b88602de1e53c8594ee398388ab2ea040b9877b1c34245028b080fa4001b8608a487803076060a2800ea607b8f87348624d228b5aa037ee109635e921db2df56465dd59fd146b5de42cc4feb9fc38f6,
0x12a5230d8c8b0f32006e16e00a5c4a697323563c9c5822de5e504a733d45dc0b87134e5d4880a35aeee970ab232e1bc8c17b515e1c7b000685c7c50275278111bc01cb6a346c002096004da21a468e09ac181d6f6086dba114f80a93c8596960d1a40116980b2c2030358021a71b86f80d4d480e96e62a5d08d9702b2dc06596812c4f00635e130d3a4634a924d1ae814a82954a9655aa2d539d3b74116e51d7b7ca35bf03771c621c11f00d80243593c9246ce4323d904142408772e4014b7a082e245fa98010760093d822356050bca094e67a8bb8170e269cba91056465dd6ada4feb9cd8ad8766b75db2df768b79d82dc146b5fddabe0de460bda8a000d0b8f8a04ec9d08b80835e188d683b34e1e8d187435223cd288595c034d58146ee786bf9cf4f6088389a78f63fcbb817362b61d59fd000d0b8faa6558aa052a0a0106b41d9a30ac6a4479a510a69c434ae01a291042a93aaab475aab275710eb1af4916e05c3883eadf04c06c0121aca948c3632006e1ab0281c4d39b15b0eacfeab232e1bc8c000685c7c502764e85bd04026b06075a31a46f6085a5a10b6e8453e02a4f2289a2813690045a602cb14100d60087040c8d4825962346df09a9702b25a04b9749e44f00634e918d2a49346ba3a9801076009399ea90e279a72ab356051bb9e1afe73d3d8228f63fcbb81735e921be098900372da0446f00bc360090d6548389a78f810d591974feb9cd8ad875ab69db2df768b79d82dc146b5c37918000d0b8f8a04ec9d0b78a4410111bc01cb6a346c002096004da21a4696841a40116980b1a3826358022c181d69c6e0d480e6f60865d08d9702b25a04bb6e8444f00635e130d3a4634a924d1ae814a7cd54910556a4153a8fb8425ae329370c7c9c52c70d802435a084f882e47241914583a98010760093d822356051399ea0e269cbb81756465dd6ada362b61db2df768b79d82dc146b5fddabe0de46000342e3e280ba9100106bc311ad0766a4309a510a69c431a30e92b8069ab028ddcf0d7f39e9ec1107134f1ec7f97702e6c56c3ab3fa001a171f54caa9540a53e6020d683b34a1b0d488f34e218d187495c034522114f80a93ca0a55aa0d55a8254e744d7a48b6c085be0986f40d8360090d67ce4289090049e3f04f4f6088d581455e45d399ea0e269cbb817362b61d59fd4feb9d591970de46000342e3e2813b2742e245c223780396d468d800412c009b44348d2d08347056d2008b4c0586b00434e3706a4074b328d2e846cb81592d02589e00c69d231a549268d747530020ec011ab028ac8cbbad5b46c56c3af5b6ed96fbb45bcec16e0a35ae001a171f1401b6db9ae4fa291088456fc0fedd98ab0c1c25b03456465dd9add0001b53e89f35ad2d0800614a7204f882b8425ade82e70c511c0831b1c5dac4934146b5dda2de56465c0034255c2824206d35cab13ca0a4129dd09275423e1c7b0000e09c8bca094269e115f871ec0013b0704e45e53a2090106bc311ad07669c3d1a510a68c3a4ae01a6a4478a400cab49e09f0caaa474aa71d170c235b906b6dc755b521ce1c1437d036dec79b791e522c59c810ef1fd1d47d4706ac0a3773c35fce7a7b0441c4d3c7b1fe5dc0b9b15b0eacfe8a35aeec16e2b232e001a171f1401acb993c01068c2b1af42a694429a710d2b806aa62a46a4479ad09a290032ad278ac54609f134aac762a91d370c235bf0656ec87db71d4e1c143830badfc7a37b1e6d3955c8b0f321c4f4834771fd1c9ab028abc8bb773c35fce7a7b0441c4d3c7b1fe5dc0b9b15b1eed5f3ab3fa28d6bbb65beac8cb800685c7c5006b2de548041af0c46b41d9a90c2694429a710c68c3a4ae01a290032ab1d827c32aa91d2a9c745bb21f6e41adb71d56d48737f1e8df40db7b1e6de47948335b2040847f3571f4d49ab028ddcf0d7f39e9ec1107134f1ec7f97702e6c56c3ab3fa28d6bbb05b8ac8cb800,
0x12a563cbad851cc000380a02ec5c8ba1aa4f42913b93c0106bc311ad0766a4309a70f4694361a30ac6c56c0006846a9bb4af22e548b994eb1e5d6c28e64ec45d3a93c2ea440509a414a036579880e269cd58144f6088bb817f0e3d9d59fd000d0b8f91003290c70a451c0904b523f2d356878554153588c30360080e4f835a0f8d4828b4c059318a44be1832e041dcb27b70c235bd05ce3ca2b87050e0574c932c322c3017000a5ccd216f3ae5d4e986a0121b4e8b4b068dec10b47056d1409cb70a76dc254b30a52c41ca4901e91c3983d0b511cd1943294514007530020ec011794129ccf517702e1c4d39ac0106a4d89af0986ac0a1a549268d741a748c29406caf310f09723ba5c2ed16f2b232e5ed4506f230ecd6ebaf5b6eb56d1b15b0eacfefbb57c001a171f142690a614000e9100c93d0849049893b0828fc6313f06690c8444b0b953c3fc490b75343f44f09154c6614500092407800ea45092303c688d19a50393e00a93e83d4f228ac50807040cadf0729766e1a79a46984d1a40119682fedc8356faba93b94e4ea46ba98010760093d8224e67a8bb81768a04e5883968e0ae598526960d25b853358020d49b135e130d581434a924d1ae834e9185280d95e621bf845b76198350090da744389a74feb9d5919776cb7dd82dcf0e3d837918766b74d8ad87567f7ddabe75eb6dd6ada000d0b8f8a12e66904cd89268e00172780556f041a7d3ad2e4162b232e9fd73bb45bc0013d27235a28435a744ecd309a0356fa0fadc0bfb0a05a5a811692691a61d64f87549d9a569caac1e85a88e68ca194a28a003a9801076009bb9e1afe73d3d8228f63fcbca094e67a8bb81768a04e5883968e0ae598526960d25b853358020d49b135e130d581434a924d1ae834e9185280d95e620350090da744389a756465dd82dc0de460d8ad87567f7ddabe766b75d7adb75ab6800342e3e284b79d705d6f041b811332e41658905aac8cbbb45bc000d68a10d69f5a61d600e5059113d6364fd90145000003a91422f05bc9d27c3aa691a71b86980b1a40119741ca5c0839682fedf832b7a0badc835706175c08636fa06e4385590a0ea40810ea60041d80268a04e5883968e0ae598526960d25b853358020d49b135e130d581434a924d1ae834e9185280d95e620350090da744389a776cb7dda2de760b71591970de460d8ad87567f7ddabe766b75d7adb75ab6800342e3e284ba9d3348d381eb4802cd3016d8a08161018588062e0921b7c444e0103a7c41721c2ac850752040817400a5c42796f0865cc2847f06d1f417c8306fd4c0083b0049ec111794129ccf517702e1c4d3b450272c41cb790896d440b470572cc2937b0436dc2534b0692dc299ac0106a4d89af0986ac0a1a549268d741a748c29406caf310dfc22dbb0cc5ed452b232eecd6e9b15b0eacfefbb57cebd6dbad5b4001a171f1421b4e89a469c0f5a602d68a081a40166961c1a3826b14102c4031b02072c2030b0e0fec181d0d80243581b4f882e4385590a0ea408102e8014b9aea2e2ba5c10327000b9be0356fe115bd8216f2112df072b7820edc0bfb7619adb84ab6a204500062de9e44f84b9760965c82496a03ba98010760093d8222f2825399ea2ee05c389a714a036579880de460bda8a56465ddb2df768b79d82dc766b75d7adb75ab6851ad77567f400342e3e6a4d880835e188d683b352184d387a34a1b0d1856356051bb9e1afe73d3d8220e269e3d8ff2ee05cd8ad8000d0b8fcaf310014b78792e2862450644fa1bc360096900443583e358021c30467000b9be03535203ae10c0b7820adc06596812c4f00635e130d3a4634a924d1ae82f2825399ea2f6a2837918362b6159197774b85da2de760b7051ad7f76af8001764f46a8380a02e9612c7172148548030a53e627c602a73a2aa4eaaab27570c235b6043710eb5b8170e1c3237a03ae20fab7c1301b00486b,
0x15c8ee970bb45bcac8cbbaf5b6ecd6ebad5b4eacfe8000e01acbb37d684918d50a12e249cb92432329047b9423e00001e24668cd13a934a0724e80ca431c2914702412d48fcb4d5a1e155054d6230c0012424669ad4dad83724e0288699e2166748492020e35a0b1128323b80010e62ac48048eb1940080651d45e0145ca0d1a682c6941610e01c05a1303e0038f315624020848b800a5bc4f1711212182ec840c6e081938005d6f84d5bc1045ed452b232eed96fbb45bc000359762f05c8ba09f13647dc30466f80d6e10c0b701944f00614a036579176ee124350090da23e3d8ff2f2825399ea56465ddd2e1760b7051ad77567f437918000d08380a02ec5c8ba1aa48e23c2b1a20106b41d9a50d86a4479a710d2b8068a4136ab475aab2746bd245b8170df04c4801b85e504a733d46c56c3ab3faac8cb8006841c0501762e45d0d52470da23ca81ac010ab84d9a901d708604b4096278031a748c695249a35d06bd2437c1312006e1794129ccf57bb57c6c56c3ba5c2ec16e0a35ae001a10701405d8b917435491c368a4136014b89272de370bda8a0005d8bc1722e92006e18ab741165b0346fc0fda50ccb0c5c6a91c262c6208500a21266083a2c622396c081c6f21118988ab6a3458d095a9e1fe58013aac2f1a382b688696298b09665198f1cb6304d49d007b6c086c7064b100c49fa1e282881bd2e927ac7a4586090a240b80052de6101c00406e928a189b07a16a23a2e61e7bc869e50123893e90b6c027dad07c690044d600869c6e1c002e35203a6614998c6325d08db7820a5a04b13c018d3a4634a924d1ae814a721568eb35e922dc0b828a003a98010760080380b21e00f8f9102f2825399ea4f4565c3046766b755919775ab69d7adb2f6a28d8ad8790b31e12e476cb7dda2de760b7051ad7000d08380a02ec5c8ba1aa48e1b5575c36fa26c060031740145cc1d15f0584380000c0218cb122126600600314e014eec233430689100000c0218fb16216620ea93b632003a91784f691d3e1420725bcc20792dc016450642e2536c79382f2825399ea2f6a2bc38f60001c0bb1722e81b5c3a752707549da1d2dc0153a02a2e28613e90b0d80243591f28626c1e85a88e8b9879ef012389230e34f2166c21524ee4f1b009f69004557950358021c30467040c9a71b87000b9be03535203a66149b84302df09a974236de082b701965a04b13c018d784c34e918d2a49346ba05280d95e45dbb9e1afe73ca2800ea60041d802e3e4423d8ff2f2825399ea2f6a293fae70de463ddabe362b6159197790b31dd2e176cb7dda2de760b7051ad77567f4003420e0280bb1722e86a93d159276c512f8002f05c9beb8748e1ac8f8446f0072da8d1b0008258013688391a390b27e0ce27848696841a602c9702b01c00406e928a189b6900465a04b6b41f26318c07a16a23a2e61e7bc048e26c027e66149e3e440a2800ea60041d80256465dd6ada790b31e12e4760b71da2de000d084fb4f35a91d3e86d216086db9466f40765902bb040995919775eb6c0009f35a9f436b472165d58d0956302518a06eaac2f2aa097aa02ee299248a23122686828001c9e84262622a2585ca9e1fca189b2766941e85a88e8b9879efe3e440a2800ea60041d802622286a687e000d09a7b4969a91c0403927cd11a30e42e40f4a8a432329047b94242fd4c0083b005c7c880006845d8d527a55c9187180407a6101c8cb06eaf1228e448631d208e347e38aa50a0ad242ca2800ea60041d80265a1f61822961c04a0991e21e00f8f910000d09b080948e3880510d33042c8f9092b241c8f00021d04c8f00c0062e8028b983a2be0b08721002885a5220e8b0869e500e02c87803001c798831262ac658d8082ea1024389eb16288b70054f00a8b8a180d80253e86f0d60f93a9332f2825399ea2f6a293fae70de460000702ec5c8ba27a6fae05c1b876929dac2152,
0x169e6c01e8ae2f0015a10ff2ee550ba86a90e7c6429162e2270b78848f4055bb827b660e0a2800ea60041d9622f6a29591977567f4000a12e4e05c1a724e8d2038884014424579071ae4349090b2b5070be41e3010609fb19388c6d353151bf554f35573cf544a024637c0e00254a3280dd5424901fd4c0090f007c7ca5000074d21a183c69cd3004c462b473623a2e28a0012480fea60040003a8f60f18718e32952cdf44734691c399432945140024901fd4c00800074d0c1e71f2947bd870c50125538f8170001c63d9772a87bd870c50125538f8172ec014ba86a2f286cb889c2de2123d0150e058dbb827b660e0b99644e65c13a9332f6a29591977567f4000a16fae065d5844f858c0a8705d51ec34b7704f6cc1c37f08b6ec332b232eecd6ebab3fa00050b7d2e65900817400b2001816f4f25c57486c0125e5049772b29ccb827526629406caf052dec10db70941ac1f17b5141bc8c2b232eebd6dbab3fa002c20a14f8df5c0cba2e41c0b198e7040c9c002eb7c1cade0836f80d65d825972092dc22d3500218817a356050030c2e3c078d681aea4061a10026ee09ed983834658a588396f2112da88134a58e598526f6086db84a34e5925b8536fe116dd86635e1305280d95e0a55919776cb7dda2de362b63ddabe7567f5d9add75eb6dd6ada0002841d962272ac07c5b204e6b41db7622f2b806ab232eeacfe8004f9d49a10a533a024389160da0c03583e7000b9be035b7820adc0659021de421280de46159197768b79d82dc001610b989f3224e9a583468e0ada281396e14e598529620e5d9add75eb6dd6ada0009181e03a35a0d8509840549ed8fa7963a9dd8e13c00e4fd0f1414405140027f5ce003a906b48e508bc13a4e49d13e1712d20a93d9924f283d3b9914feb9fc38f60009c93a27c0e05dcac9ef01254d8722e28468e2305ae3e440a2800ea60041d802000d081e85a2b2d683e3520a3318a44be18372c9edc308c0d89d38f28ae1c14345026d3955c9348522c3cb4b068d1c1596e00a6b0c217124e0f4b4a4901fd4c0083b0052c41ccb30a52dc298a000c2948bb770931ec7f89f1365e504a733d46acc53c25c8ee970ab232e5ed453b35ba28d6bbaf5b6eb56d0000e01acbb1722e8df5a124624e030018a700a326118d88282748300a2166208499863c2258c05897c3065c083b8611ade82e70e0a1c0ae9916180b80052de618869e50120498883c62e1ed8985761e08c0380b82647887803e3e442578299620e65985296e14dbd821b6e1285000614a45dbb8498f63fc4f89b2f2825399ea774b85da2de56465cbda8a75eb6c51ad7766b75d6ada7567f4000700d65d8b91746846acc500c00629c028b98463660b0872100288598863c2265f0c120e8b2e1846634249c38289749e64587962615e5985262e1ee5b8536220f2588390120498782395e0a60991e774b85591977567f5d6ada766b75d7adb0001c03580621c290509ab2185bcc32792dc0165d8252e249cd400835e920d1ae834a924d3a46140018529176ee1263d8ff13e26cbca094e67a8bda8a362b6051ad70001c0359762e45d1beb4248c6b0d518422e6acdccae01bc7c883ab3fa001a137614a45c030a10a629406cb60692bc1d8a35aeecd6ebab3fa0004f3426966b4b51a32865462305a28a003a98010760080034248c0f4b48040724eba98010000e92334468cd281b03c274065229094863852096a47e5a6ab0aaab43c2b11860009212334f6a6d6c1b9592740e00203724e0f42d44745cc3cf78091d6c4c6431416e9e871b4b068d1c15b45026d683e3520a2d30162af2a06b0041a9049318a44be1832e041dcb27b70c235bd05ce3ca2b8705160c67b815d324cb0c8b0c11f8279af4916101f10f007c7c8814500092407f530020ec011a35d0695249a748c29406caf22eddc24c7b1ff2c41ccb30a52dc29b7b0436dc257bb57c6c56c3c2,
0x156465c005b26ee09c73ab232e001bb5b31ce0a93fae70009f13a2764e49e13d02a0106c56c0003446a8d21a635c6b0d400800a5ed450002f05d8b71722e85c002806146b5c0009e148280030090de460000700d81a80482a4ea8753cb184f635d3bb17274757a981ee3e1cd3fae70009f1239424e45e03596f1ae0a45000695c0685284d3583e158871684436e1846b7a0bad98e78ae36a2404170e0a1c08636ee1249d1694ea5364586090a2423d84eea607b8f87313e26cbca094e67a9d59fd146b5d59197f0e3d80027c48e5d8a10700d60f0b91742e24340203717a0e42db520a2d14099ac0106a4124be1832e041cb1072280031af09869d231a549268d741ab314294ce83b03027c4d9794129ccf51b15b0ee970bb45bceb56d0a35afeed5f2b232e0013e7522ec1c03583c2e45d224c56b79709a110d3aa4ed8d000ea45093e2472f01ad3d96f1ae014bb86b2ea0424001b2de9e4b8ae90d4024bca090e20563da0462a37d878a048c31c3683f4e6436c3070694bb9a401614a036578296ee09ed98386f6086db84a6fe116dd8662e6592c2084286273a980107658aa5930aa224d1f8c6a9a70520931a9e598bda8a0de46159197766b75d7adb7567f4000a16fae065d03c68490d3e8c7458c444431a0f05d8029750211f4674860bb2000d96f4f25c57486a0125e50487102b1ed0230f3de02471906015600101091f6434aa90b1aad10d293a00e4f46b8a501b2bc14b7704f6cc1c3790896d440b7b0436dc251450005ccb23820656f83910f007c7c8854b260504a593f1a89cc8686d07f6183834a5dc8fc6354d38290498d4f2cc50c4e753002dfc22dbb0ccd38f3d564d3670e83603d20e00203708ed200b5841095444983b2c55a06397b5141bc8c2b232eecd6ebb65beebd6dbad5b4eacfe800142df5c0cba078d0921a7d48c31c0dc810d61a8049761c61c49b1ab046abcbc27b2eec547730e024cb43ecaf052ddc13db30710c114c1323d0606b1060144247d90b1aa434aa90f007c7c8806f230ac8cbbab3fa00050b7d284d0aa506cb3a9189d8091c63ad898766281ae3f8cf90006c350092ec38c38a7635608d579784f65dd8701265a1f4040d7b04099a305c21a5588591d89410a578296ee09ed98386f6086db84a4ee3993c859b082121822982647887803e3e4413990d4ea71c3683f6fe116dd8660de46159197766b75d7adb7567f4000a16fae065d1426849f6c3839b3a9189e8d70a883cde20d37684483d1f3bd46ced5222fe010060032fa82c56c1f1ae41805109170c683c3140d6c5c813130ec5d8029750211fc67c860bb20d604800365bd3c9715d21a8049794121c40ac7b408c3cf78a501b2bc14b7704f6cc1c37b0436dc251732c8e08195be0e401c0590f00684c0ff1f2209cc8686d07edfc22dbb0cc5ed4506f230ac8cbbb35baed96fbaf5b6eacfe800142df5c0cba68561c8510cb060206b80727a1d49f8d428252e280cd4846781b13a48e6911fa68286271a602db100c6428b26323be908de2766950622f69c0f68e0cab141000100c90e1e0028c96368b1058ad8282748300a21a794848b8216948048128264798a06b6261d98888861e36d0981f21e00c0380b2ec0141e85ae3e440ba8106961c1a382668a081a18b69000c2c383f8fe0dac181d8fa0bec081cafe2323d8be2de9e4b8ae90d8024bca090e2211a486f4f858c3583e4ea4cd3997014a036578296ee09ed98386f2112da8816f6086db84a6fe116dd86628a003a9801076588b99647040cadf0722f6a283791856465ddb2df766b75d7adb75ab69d59fd000285beb819756104200406e2a81c940aae256a80df0000e9a403c62ac69a7a47348426ab0aa4880641b13a49203d20a032862709d9a5ea60040003a688d19a503c69e8f92124633c5c9219194823dc0075207850c4e172486465208f728468e2315a0107bd8718ee3e529a69ae,
0x11d42dd8a93bb080f9c30466f80d6e10c0b701940027b0d691c4f8e900e4f42113f06712c2e44f0900e00203710c50591a4633c90d772415da4ecd2a3f4d0d3016348022d2c1a347056d1409b43034d38dc1ac0106ac429a901d2e8394b81072d05fcb70a72cc294b10732bc148a000c6bc261a748c695249a35d02943a14332c0f48c9450000ec0c2ab1d827c32aa91d2a9c7475303d6fc195bd05d6ec87db906b6dc755b521dc7c113830bae0431b7f1e8df40db7b1e6de4793770929e905c9236921c2ac8507520cd6c810211fcd5c7d3531ec351794120013e0704e41acba8e800e4f43a93f0cf14066c4c150000a2142692d349d14006e218ba809024c602c3140dac6849311078c4c2bb0f04704c8f10f0060038f4ae9612ca5acb99766ac4280835a940d7862352184d288534e218d18746b47e0d59b998e6925700d0001c23d4936edc79532a85542943a00d95e9e8520066ee124509628f6bac1d001ea435c4f89b2f2825399ea0009f0bb0700d65c8ba0d71ae918869431380f48c89f1365e504a733d40013e1760e01acb9174ea435c030a53dc2841c2ad14caac52aa9148a9c51db20e26b4ac1af3a2ac0abb420b40013e17813dd481e9192c3248a297000ae389996f557728a434f4c05043413f0ce90c49cc70f8914f444c15154023b5b494d2008b450260d8c21ac0106a4074b417f2c41cdb906addc248a000c6bc261a748c695249a35d0df4939ab3151ec7f8a533ad0cca09f1365e504a733d40ec0c54b37c92407c4734650c7b9450000013e1760e01acb9174ea49181e10d2e40f4a8a432329047b800ea4918a18f70e2ac0abdb31ced082d3770920f086c7b09c5c00296f1ae5e504a733d40013e1760e01acb9174ea491ca10d745aac8cb8006872b988db832e13159197f76af8000a435e1310b7bb57c001589af3a2853ddabe000290d6ab139e543ddabe000abcd6950619eed5f00055a6b4e5b0bf76af8002ab35a721857bb57c001549ad38ec27ddabe000a9cd69c1611eed5f0001486ad5794f29fe1c7b0004fa1c0bc8f6327e1c7b0004f65e4c9992f0e3d8000702ee9ecc9190f0e3d8002752ee641077871ec0013997737853bc38f60001c0b9a7729c46bc38f60009d4b991a31af216600099a294c6ad6790b30000a1ba1330dd9fc790b30005d013e6c4a4bc85980026609f292b55e32e600132c529b05a8f1172800992294d39fb784b90004c714a690a43c25c8002e50a198c520c63c25c80026309f318b4de02e3000286e44c4316b49e02e30017204f9895a2ef97100014371a6117f182ee970800b842865f0c1180ee970800b8427c600f5774b84004be13e3d5683b85c0002e009f2fab3ddc2e00012f04f9783f4ed96f800976294b807276cb7c000a19756f83909a76cb7c005be13e26846bb65be0025d09f11a62dda2de0012e452969106ed16f000b782865c083104ed16f000b7827c410ac768b78004b813e2b0fcbb35ba0025b0a52cc199d9add000286dd8660a6ecd6e8001432dc29947760b70004b514a51c5fbb05b800050db89682fc32bb05b8002dc09f0ca12dd82dc0012d04f84b59cebd6d800964294b184a75eb6c000a1b6e128293af5b600050cb30a4519d7adb00027edbcb328cb35d6ada0012c05294d102eb56d0001436d44083975ab68000a19620e468bad5b40004fcb1b6a34406bab3fa002570a501a0e1d59fd000286d9838052eacfe8001432bc149897567f4004af13f6cc9e9d856465c00394ba24d89eab232e001c75cb266a5559197000e32e4931524ac8cb80071571c9809656465c005c270e258232b232e001c35c308ca3959197000e12e0918064ac8cb8007056fc1902e56465c00380b7a0b822ab232e002dd37f08a43d59197000dfadd90f06aac8cb8006f96e41a82156465c005b66f6084752b232e001bd5b71d4111591970016d1bc84421cac8cb8006f16d487027,
0x11ec1c44758c4f961037aad396abca838005d6f04135049b2f0bc384231700beb520a32f87a8380080dd2535a0f9318c6143138d2008cb4096278030a52e12e894945001d4c00f1f2200001e03a69ed34d68a06849f44705441e4bd0892ea4c44e9017b008030018ba41a34d058d28463660e8af21002883a2c6222223e8ce216948869e50121f5961b563c2458d0786302c8bb00562897cb789e2e2240ba8102e61de4c1f79140a24305d90818e4001b6f80d6dc0657000bade0827040cadf09a70c11ae10c07284dae81b100e02d0981f8608a48780300027f8f178b02de03591316a9100cd5017690c6a44d0ce4f8039412364f485a414068fd3413b34a5140024901e50c4e7530020001e03a69ed35a4b53072d09233442380652294c48652d2480f0000f3a924647c900a091b03290c70a451c156878d5412f15c58c510ea0012434d6a60e52323e4804f4858772e447e4001b0d40243690b6f80d6dc06570c11ae10c02f23d80027d69e6b44fb420e091c7327b4f44718ea3e2ec014bc9ae912b14ba88e90a458b991b2de738b89bf4ee3993c859001615a6aac55c281c0b85b1ad083888e1c80240941323c4fc19b0f14043c01c4f09152c65f1f0e6d2c1a347056d0c0d2463092dc29cb30a52bc14838008001a483a06c0f1a234f69a6b4508730d05004344c150000a2142692d349d03710c054380098f63fc3688c2ee6f6bf10c0107bd871196ee09ed9838e3e441a181a95e0a4001ad1421a93e3494f64640393f0664f42113b08313c2444b0b91242d9414420e0022463080dc87c870ab2141d17400a5cc2817109e5bc21c8306f1fc1b47d05e1b0049773241c40a8090251ece683b03092407b7704f6cc1c3450272c41cb790896d440b470572cc2937b0436dc2534b0692dc29b7f08b6ec3341323c43c01f1f22111cd19431380f42d3430352bc14945001d4c2f179326000d68a10d49f1a4a7b61c4644aa464c15585534e1692e8395bf064e0c2058b26ec6d161060144245c10b4a4c50879410d04fc33a4516a90c49c4c15154023b450272c41c90f00650c4e03d0b5d4c2f10d3cbc7c883430352bc14b111cb6040e3790896d440b1319160c0eb7b0436dc2500035a285a4a7b0101b64248606e43c0393b1aa4f48e90a014424cc31826b62018b8005d6f041cb9058d3487107458c689bd8a080e08195be0e52ecdc34f4c06ac36a470dc514003450272c41c80701643c019431380f42d7530bd2d08190d3cbc7c883430352bc14b111cb6040e3790896d440b1319160c0eb7b0436dc252431269145ad5008e4fc339410d11305400035a285a4a7b0101b64248606ec508781947e63d209c327421aaa0a928a0012480f2862712189348a2d6a80472821a2260a8001d481e34906e919a690e06b6e05fb7d07d2d408d8502c000d68a10d69f5a410d064e0c405be0e562c1ecbb168000d68a10d69f5a70ea00e4f45893b1b51585eb520a32f860dc308ce1c1413f43e504cac8b1665c86b9773241c40ac7b39ac3cf780921a0d8020391d4d1409b7704f2c41cdb3070280030a51d911cd19431380f48c83b0305140024901fd4c2f71f0445e4c989f1d2000d6a7b0d691cba27c1d24dae81bb72ab2e6689fb3a5ddb08e265a1f61822921e00f8f82268606a578290006b53d86b48e2840490d3dec392c8092b5528ca34f252d3482349206d08cecbb2e12e4b4cb528e0ec0c24901f11cd1943138514007530bc000d6f1e4f80f0528ec1d49d4b787102b60d3ac7b39a4fc19b131144f42130f14113c2454f0ff12c2e54b196d2c1a347056ddc13b430352dc29cb30a56cc1c4af052280030a529b2c52283b03092407c4734650c4e03d2325e4c989f1d2514007530bc000d6a7b0d691cba27c072d107519528001cb90d72ee5653996eb029c9888a1276106a687e89216ca28002f264c007524f61acba27c48e5081c93c0e09d09f344,
0x1096278030a533bd4c0083b004001a12474f81c05031011e030018ba00a7720e8af830480000066280218c90915e0288391821244ca09242762c2290bcaae2558d88f622344360092169483593b21e00dbe035b70195c3046b84301a71b8974235a905197c3d41c00406e929ad07c98c630a189c690044a280007a168869e5012389b009f358020d587d35e130d3a4634a924d480e96812cd1ae89985244f00614a677a980107600b8f910000d0923a7c0e02818a9131ca9e906581038de4225b51a32c009b440fd530509794129ccf5177216df01adb80cae18235c218000123a7c0e027cd68390dac4468a5d41a34d058d28463660b0870080308400a0062e88399f83a81485a5221a7940487d6589458c0586281b58d09200e02d0981f8608a48780396812e5c0ac97423666149001c785209f3561f4733442380001d34f69ad25a983c6840e5230e61ae5d4742733d45dc858004f81c0b906b1ae0be3e0430d8024b70050d635cba9352e2ba4bca094e67a8bb90b000dd9bc37a0e0c553e1727024d46f20c45f48077d1c1940080600519282c56c1413a4180510b4a4434f29091700240931826ac4c643111cac3c8641323d62018d8303b6040e57f11884c0f90f00601c0586c013c7c1106b1d09e905c850749ccf5177216001bb3786f41c18aa7c7025d49a8090da81c3590d000d20d68a10e0e013e93300a5bc3c9770d65d40848a0c92001806c46963c459791ed6140b1715d2001a93486f4df9c3b7d0e05c98a3814fa1e50313d0844ec20c4b0b91242db47056d1409cb30a52c41cb4b2d42800309f1eb2fc28b531e315c9783d0b5d4c0083b00429406caf07690532d510dc001a11ad48e8fa3d314ab55501c92f00a5bd3c1770d65d4083824872001806c0125e47b58502c1ac86a7c25e5cd751715d21c40ab8005cdf01ab7f08adec10b79088ddc13dbc1076e05fdbb0cd6dc255b51036cc1c0a000c27c25cb90592d408b4d12ed245dc511891343414000e4fcae93d1624ec6d14500050c4e7530020ec0103d0b429406caf077544370006846b523c7a6295501cc5725e8853d20b2e8014b79d52f2825399ea2ee42ca189cea60041d80207a1680034248e0e49d1410e05c0b927c25e01c9f95d27a4962b0f18bcaeead90aac69bd8f8a764ea940100c00a326159a28463620a09d00e02f8f91028a000a189cea60041d80207a168003426a6d6c1ca47010c409d14020e46065002019475178053c083469a0b1a50791280701684c0f800e3c0218d31521244c060031740152ea0d1a682c694231b305843c1d40a4200510b4a4c602c3140da6a84790745801c0590f00684c0f8a533bd4c0083b0045dc85cb40972e05610d3ca0247136013f330a4f1f220001a127c0e027cd6a47140c418d88f2b29d4c82733780013e0702ee42ca35b60432c815b7a03ad183fd82191538453121704200510b4a4c505ba7a0541b004a790b21ac0dd843229dca72752352043b97211e9ccf510f006df01adb80ca0e002037494d683e4c631850c4e3480232d025945001d4c0083b0040f42d10d3cbc7c881074580247136013f330a48006849f03809f35a28123b1b6206a8bb08f28d6d810cb2056de80eb460ff6086454e114c48bab1826ac505bd880636101827a4172141d4810201b00497411e1ac8ff1f220df01adb80cae00175bc104e18235c21800e002037494d683e4c631850c4e3480232d025945001d4c0083b0040f42d0091c4d804fccc2925e504a733d4001a127c0e027cd68a048ec6d881aa2ec5c847a62488066a62ae48635224a3027c01ca091b27a42d1fa0248280c9d8e628a0012480f286273a98010760081e85a000d09a2b4d69ed4c1ca461cc065218e148259d22909ab43c6ab0bc47e63e2b8da8a62c01e85a49203fa98010760080034269ed4c1ca462763980486d0381ac89b790896d468cb00276001034423891c73179,
0x104d60c0eb7b0436dc2534b0e161c1fb7f08b6ec330a011c2941da7c0f8001a12477061b4bbb1a17201ca08c427e0cc9e8422761062809789e1222585c89216c1c0046980b41b847b100c6a886e90a2caaa89462a2e18c99800e02f8f9102862701e85a28a003a9801076008049c569005ac20847000bade0839720925d8252e6591be035b702fe5a80e68a082c081c6f2112da88168e09ac181d6961c2c383f6fe116dd8666261da3f8360d80243888f6f6086db84a1402385283b4f81f00034248e6a4351772122bc0510b2444244390713b06ceec171730546480021c4318831262c014511817264b1c892b71e419c090572a4b5c192a6fa9203600935c020b9a230d6af4d683b352184d387a34a1b0d18563566e5bb11799a636659b099269e639a49765c25c96995c0378f910afe7183888f000d093e8a5076134d61ee35e3e85208e5624e45083855a299558a5552291538a3b6409dbb0158f627c003424fa1c44782c69a238d600869c6e0d480e3561f65d08d9702b25a04b13c018d784c34e918d2a49346ba01d802e3e4401e85a000d093e8a014823897a3f4cf56c85555128c7d1fb15200c64af97600a0e0021732500dd2548b3e92148b4811565bce717137e5d4e035a0f8e182338005cdf01ab48022abca84c6319708605bc1056e032cb40966b07c09e00cac49c8a1070ab4532ab14aaa4522a71476c813b7602b1ec4f9794361c0478a533a50c4e03d0b4514007530020ec0100068491d3e07c1fe5dcaa0006841c63d89f0549ed0fa796424f80393b46c4f51ac5d57516d5c83600958136d5e4d80e4a032449ec8927359528d5d48b493a46a8042b01f06b4511a901d310c5cc22ff2d05fdc926371c985b906ae34fb38b58cdf57514132a9dca7275235244d948f4805c86b86a0121b457d501bec504fb7f08b6ec330a011e5e504a733d45dc859431380f42d14500068d741a549269d231af098294cef530020ec0100068491d3e07011e2181b073276695a71b83562165d072b7e0c9c1880b1628a5c1044f00a9a61346900453d8e968a04f8f9102862701e85a28a003a980107600a578299620e6598522ea3a1399ea2ee42d3a91a4ee53a5a0bfb720d5beaea2e435c350090da2bdbf845b761985008f000d0923a7c0e06b45100406e2a41c9406980b1a4919358020d5858aaa250d482463272a5c083b1250ede82e4f482dc09352e8014358d72e6140b884f2de10e418378fe0da3e82f07a168d1ae834a924d3a4635e1305299dea60041d8022f2825399ea2ee42dbb827b660e1bc844b6a205bd821b6e129bf845b761985008faa037d8a09f000d0923a7c0e01b457919690044d60083561b4d480e9682fedc8356fa0c2c28b74f482e408102e8014b98502e213cb78439060de3f8368fa0bc360090d627cd1ae834a924d3a4635e1305299dea60041d8022f2825399ea2ee42dbc844b6a205bd821b6e129bf845b761985008f000d0923a7c0e0c504f832b7c1c9c18809762d2c58a269e1cd3c02a6984d01b8474f63a5a2813690044d60083561b4d480e9682fedc8356faba93b94e4ea468b90d72ea3a01e85a346ba0d2a4934e918d784c14a677a9801076009399ea2ee42e588396fe116dd86614023ea886e000d0923a7c0e0c503589f365240fb1721ae1a80486d1a2c40478380080dc23b480226b00438c2626a4075510dc6ac3edc83132d025b152262780371f2200f42d1a35d0695249a748c6bc260a533bd4c0083b004001a12474f81c05008f01800c538053c108cd0c1e3404280510915ec788531812956878d5412f15c58c510ea41c8c13c00e4ec5845217955c4ab1b11e01c0590f00650c4e145000d38dc4ba11ad30164b8158d4828cbe1ead683e4c6318434f28091c4d804fccc2924fc339410d11305d8380080dc2383d0b554437315226d20089ac0106ac3ef1f2206bc261a748c695249a901c68d744b4,
0x100a288869e562615e598526220f25883900e02c0481261e08e578298264788780362e1ee5b853e3e440bb8b92e2ba5c002eb7820e5c8586322e8d50083522bcd784c34e918d2a49346ba1bd821b6e1285008e14a0ec3888f4f81f00034248e6b18a0d11c84fc19b4c3cd13c240380080dc23b4e07ad200b58a081610184870ab2040817400ad2c3817109ed1c1334504161c1fc7f06d60c0ed810381b00486b23e5ccb237c06b6e05fcb50db54437382064c546516f4f36f83951d45f2ec4920b15ac6d0290601442c6c20d1bd48077c1c174424cc5543880ec0103d0b484c0f9791ec1c447b790896d440b7b0436dc2537f08b6ec3338608d70860cbf112c7c538020180145110d3cac4c2bcb30a4c441e4b107201c05809024c3c11caf05304c8f10f006c5c3dcb70a7c7c880a011c2941da7c0f85dc5c80068491cd5b191740cadf0727062e65d892636814858d8a403be0e0ba63035a288c428001c9f83327a1089d84189e1222585c89216c1c00406e3c1a908bb1c192458916961c1a382668a082c383fb06076c081c0d8024358d12862701e85a28a003a98010760083888f6f2112da8816f6086db84a6fe116dd866ab6429c3046b843065f88963e29c0100c00a288869e562615e598526220f25883900e02c0481261e08e578298264788780362e1ee5b853e3e4405008e14a0ed3e07c000d09239ab2ee2e42a20f40082cff21303e8346f21125c0038f008a4242c6c0317000bac482db7820da689790a2ca5c858aaa250002474fa284d59770da0e6283181ac028848d920e362110a72166200380b21e00c869e5001c798b008006c7c538d820c02a110a7216620849ba63c324d784c004030028a221a795898579661498883c9620e58b87b96e14c0380b0120498782395e0a60991e21e00c0071e48e9f4520a13565dc358d108ce1c145c218322c48cbf112000509ab2ee1ad8f0c901441c6b10d33642ccd1093330647741427c02064b111a2c503597600a5d4084800361a8579715d25ccb238005cdf01a96f4f36f041db817f2ec12cb90492d40710f007c7c881791ec1c447b7b0436dc250a011c2941da7c0f8001a12473522bc0203710c0e43f13b34ad141058119d1f04454c14250c4e03d0b4514007530020ec013790896d440b4802d6104234c05b6204cb4e07b628403820656f83917600a5d4084800361a8579715d2e00175bc1072e41237b0436dc251732c8df01adb817f2d4070a011c5e47b16f4f32ec128a50761c447a7c0f8001a1247352c44689a5274219a2aac06c0101c87f68e09ac18cf8fc1daa708a6245d6a6a63e3e440a189c07a168a2800ea60041d80269005ac20846980b6c409969c0f6c50806281ad8c0b290818d8d0782ec014ba81090006cb8ae97000bade083972091bd821b6e128b99646f80d6dc0bf96a038bc8f62de9e43888f90c174350af7040cadf0729760945008e14a0ed3e07c000d09239a9010c406483327c392278480700101b886276695a703d6980b6c5040b100c64385590a0e8ba0052ee2bda587068e099a2820b0e0fec181db02070049c50d8024a189c07a168a2800ea60041d8022f23d9bc844b6a205bf845b76198b7a797040cadf0722e6590b8ae96f6086db84a0e223da4016b08211c002eb7820e5c824976095be035b702fe5a80e1402385283b4f81f00034248e6a4350af4c2834ffa0b4b8428055222fc41d1631a1724245780201801451317204c4c3b31111001c0590f006e08195be0e51f417b790896d440c7f06cdec10db709520c1b86c0121c447b7f08b6ec3310d3ca024e2b4802d6104238005d6f041cb90492ec129732c8df01adb817f2d4070a011c2941da7c0f9c7c8800068491cd486a2ee2bc039412484fc1993d0851485e44f09112c2e0380080dc5513b34ad381ed8a08121c3c55712a50c4e03d0b4514007530020ec013450416040e3790896d440b47,
0x11402385283b0d40243685c0e223ca091b48280c9d84189216ca189c47e31aa687e07001123842ea60041d80207a168003424fa0d9a234a0664e9a587068e099a2820b0e0fec181db020701d80207a169238426f2112da8816f6086db84a6fe116dd8661402385283b000d093e8360da1701886c0136241686b0c6d3468c851655544a3190840e0020370e65d82e3800dc1c447a7c0f80ec0103d0b4001a12470846949d07369c3a8350090da1fc1d802e3e4401e85a0e223da28133582be588391402385283b4f81f0bb05c7001b80034248e0dc3988bb1c191a98f0916246ad90a63e29c0100c00a288869e50120498b9026261d98888861e36dc30469060de3f8368fa0be3d8beb847300380b826478878036ee09ed98386f2112da8816f6086db84a6fe116dd866001c7923a7d1426b4bb8370da1fc4334821ad30eb1431380f42d145001d4c0083b004280470a50769f03e1ac15e001a124706e4e83587310c4ecd28360e6d387534c0581a804cb81061b503b482676f4171431380f42d145001d4c0083b0041c447b450266b057cb1072280470a50769f03e00068491dc006e00a5d42a9732c92182037c444e081906c0136f83906b1d562c1e96f5572ec5a34f34a4e8433480b80d802039084c604a5541a2d305d1715d250c4e03d0b4514007530020ec011791ec1c447b7704f6cc1c37b0436dc253450266b057cb1072280470a50769f03e1ab172001a12472ece042e0102e8014b78439000c0b99648fa0bdbe0350d8026dc0bfb0a0583590d96a044bc8f66f2112da8810009f4380a135a5d8b83480b8211be222b0a058360096922ec358ea9762d2a886e69e2f18a8caaae2568ea2f6368b1058ad20c028858d841a37a900ef004030028a28a64922686821a794a00072126600481227e0cc9e8422761058b9c2626229888a161e282278488961722485baa6332a787fa9a1faa58cb00e02d0981f2862701e85a28a003a980107600a0991e21e00f8f9100e223da28139620e5a382b966149a58343582be5b8531402385283b4f81f00034248ee058c83908401ca08c427e0cc9e8422761062809789e1222585c89216c1c00406e2a4a189c07a168a2800ea60041d80268a04e5883968e0ae598526960d0d60af96e14c5008e14a0ed3e07c000d0923b4daa83440296f0865ccb21750751f417b7c4452101886c0136241686b3ac5e47b3790896d4409715d2dec10db70940013e8701426b4bb3816982e80296f0865ccb21750751f417b7c4452101886c0125c574d8905a1aceb38005cd34825bc1072e42c3191745dc5c9791ec1c447b790896d440b7b0436dc250a011c2941da7c0f86b05780068491cd58b9458c684910601442d294ba1ac4245c3141a2e00175bc1072e42c555128c645d177172e18235c21832fc44b1f14e00806005144434f2809024c5c3db130aec441e30f0466a80400701704c8f10f007c7c881a35d0695249a748c6bc264af0532c41ccb30a52dc298a011c2941da7c0f86a45780068491cd60af06362416c85074d345497400a0d8021730a00e46b48306e1b00486b1b2e081916f4f36f83903b0040f42d1791ecdfc22dbb0cc5c574b7b0436dc250a011c2941d87111e001a127d70e5daaa381974358029750aa5cc59c860bb228140002f0e1cbb1702dce0c358d912ed3016c511896201894000f2141d13f0664f42113b0825d002c4f09112c2e4490b65cc2834b0e0d1c1334504120c1bd8707f60c0ed8103850c4e03d0b4514007530020ec011791ecde4225b5102dfc22dbb0cc5c574b7b0436dc250a011c2941d87111e001a127d2ed551c096e0721b46b04127448e2485b0700101b84769005ac2030902040ba0052de10da28208fa0bec081c0d88d1a5a012e6591be035b702fe5a86daa21b81e85aea60041d8022f23d9bb827b660e1bc844b6a205bf845b76199c3046b843065f88963e29c0100c,
0x1b6e129bf845b7619ac482d3520940071e4fa1c0d11a434c6b850b4c976df038008356214d682c3520940071e344690d31ae95d2c25934c9772d65c87010b2e041cb417f6f4175b906ae0418b7d0612141d4810205d0029771225c42796f0872283247f06d1f41786c0125cd0686b1a0ac4ea38608cc7c6edc21832fc242af29e6a8dc4ba0b962c1ed8905ad3c5534d15355c84d551c163c45d8502c9103735317ad24542431a915caec4d0cfc7c8803d0b5d4c0083b0045e47b07111f2bc14cb10732cc2937704f6cc1c3790896d440b7b0436dc250a011c2941d8360664342d8006849f49d13f0ce211c002e6f80d6de083b702fe5c82496a038d400835a732e184670e1924589163e29c0100c00a2880481235692d8b90261e36d898766341e1888882ec014ba8552e6140b884f90c102418378fe0da3e82f8f62f8360090d6201c10322de9e6df07200e02e0991e21e00f8f91021a16cbc8f60e223cd1ae834a924d3a4635e131bb827b660e1bc844b6a205bd821b6e129bf845b761985008e14a0ec003424fb612c758a9741708d94000e8fd012414064fd0e13d2ac4ecaaf1f22050c4e03d0b4514007530020ec01247084001a110d0b68b08300a01238c848fb2163549d06e48a5a2ad9856341e1888886a6398bb12769c0f5a602d690058ba810b142024305d48631ec4099b080fa4001b2e6591c10327000b9be035b7c1cade083b702fe5d8259720925a80e350020d584897c306e184670e16c87803e3e440a189ca966f8d1ae834a924d3a4635e130d6984b38741b01e90700101e85aad0bb12384249203fa980107600a3e8ceb00081a20336f2112da8811402385283b0d40243685c0e223c003424fa0d8860330328fd0124140650c4e03d0b492407f530020ec01247084001a12424884e8370e669c0f5a602d69005ac5080b10266c203e7040c9c002e6f80d6df072b7820edc0bf9760965c82496a038d400835616da908bb1c340d1ae834a924d3a4635e1301c00435a611238420760085008e14a0ec1e85a0d40243685c0e223c003424fa0d8863870b62165c0839682fede82eb720d65d07270218dbe81bb7e0ca4283a902041c18d92e8628bb8c963e3765f848e3e440bc8f695e0a658839966148b78438fa33ac00206880cdbc844b6a2045008e14a0ecb88602e62ce450280d40243685c0e223c003424fa0d88638735616c195be0e4e0c6ccbb1245c43031b459228141060145dc64b8608c42d29109170c7c6edc2182024093140db2fc2416f30cc4c2bb11078c3c119aa0106a4074b417f6e41ab7d07d6140b3491775445aa440324350e2431a91343393e00e4f4199412369050193b0828fc634490b75343f00701650c4e14500092407f5300304c8f10f007c7c881791ec68d741a549269d231af0992bc14cb10732cc290380086b4c22470840ec010a011c2941d83d0b41a80486d0b81c4478006849f41b34406631dc002e6f80d6de083b702fe5d8259720925a80e350020d584897c306e184670e342c788b6a63c6ad8e148406522a66aa4ad4869568ae2c62795ce3e4412480f346ba0d2a4934e918d784c35a611238421402385283b0d40243685c0e223d1f8c6a9a1f920a032761062485b070010a189c07a16ba9801076009a5033000d093e8366884f41980c00629c028a20120498f08962e1ed898576220f18782300e02e0991e21e00e578299620e65985296e14c0071e1424325f9ab090365c103270c11adf072b843065d8922ee3265f8896368b18f8a720c0280100c212660028a20120498c0582de6198b87b62615d8883c61e08cd50083520925c083b7a0b9c0899b120b5a689721a5588591d8a21d6aa8e02e213c9e0074880663f8cf27e0cd21908b0409a27848aa6331a313a00e02ca280049203e0991e21e00f8f9102f23d8d1ae834a924d3a4635e132578299620e65985296e14dbd821b6e128d6984,
0x1098294cef530020ec014b10732cc294b70a6ddc13db3070de4225b5102dec10db7094dfc22dbb0cc5e504a733d45dc85a7d032001a10a13541c03680c022d24878363086b0041a901c0f42d24708468d741a549269d231af098294cea7d033d4c0083b0040240930f2195fc4637704f6cc1c41323c43c01f1f220001a10a13541b6424864f72d41680a2122e085a5221e00f8f91021a16c003426240208331503e448040ad6261d9050542ec01506b1341ec5108b152ea154b98502e213d2001990c102418378fe0d9218930d8025229e8aa011c35880690059c1032b08172df0722deaae5d9b83560c60b99cb1e22ec583d20c029ad9426a62f5a79832123ec858d547e63e2f9a88ae36a298b02740b41b0336fe115bd8216ee09edd866b6e12ad9838140238bc8f614a0ec3888f21e00d0981fe3e440a189c07a1692480fea60041d80248e1088685b000d093e81900a5d42a9771225c4279732c92182048a0c91fc1b37c30ee081906c0136102e16f4f36f83906b1a12ec4938608cc6d1631f1bb708608090252fc24311078c3c11c1323c5e47b07111f2bc14cb1072dec10db7094280470a5076418051091f642c6aa4708450c4e03d0b5d4c0083b00443c01f1f22162c1eb4f30714c5858f116d4c5ec571b44e8168360664342d8006849f4d58310db2d05fb151956e41ad1d45e82c56b7d0608346f1060156140b5201de424cc3495dcc602c24233d2e041b4e07b6f41758a080e0418c870ab2141d4810205d0029771225cc2817109f2283248306f1fc1b06c0121ac6838608c0080631f1bb70860805144024094bf090c5c3db130aec441e30f0466a8373820645bd3cdbe0e52ec3858f11762416b5317ad3466b4b3c8d14f110b23b15c58c510eb13cae44934c4f00393f0ced1cf194123753d3223f4049050180701684c0f9431380f42d14500092407f530020ec0141323c43c01f1f22091c211791ec1c447caf0532c41ccb30a52dc29b7b0436dc2537f08b6ec330a011c2941d8360664342d8006849f49d02d01c6a0044b417e6b5115b906a1b004b7d0dc1ac4cb8005d6f041cb90581c4479a35d0695249a748c6bc260a011c2941dd8905ad3466c510ea4f00393f0ce5140014123690501a3f40450c4e247085d4c0083b0040f42d0360664342d8006849f49d1aa0dc020d682c352090d1ae834a924d3a4635e130000a46986aa5c82c3d0d200b2440dd6104224318e280470a5076d6ca145f24a4f00393f0ce5140014123690501a3f40450c4e247085d4c0083b0040f42d0360664342dcbb0e0001a127d274df5c086e01800c5380514402475b1e122c5c813130ecc4444176174c503cc8a0c920c1bc7f06d1f417b8608ce009986c01370860b495dc1aceb4bf0a2908cf1ac010d38dc1ab0e65ccb237c0e06a41280701643c01f1f2201c4479a35d0695249a748c6bc263790896d440b7b0436dc2537f08b6ec330a011c2941db473c753d3224901ed14f144934cd2cf244f2b8d3466c510eb63c45b5317b15c5893c00e4fc339450005048da414068fd0114313891c217530020ec0103d0b40d81990d0b6001a127d2752ec380796927a1c002e4881bade083486c5a5c85841c1510890762a2e18c99841a34d058d2a445f88400a70c1180100c20e8b2e10c100a2880481263424a5f84862e1ed898576220f18782300e02d0981f8264788780395e0a65883996614a5b8536f6086db84a6fe116dd866216475a98bd8ae2c5ad9428be494b99646f81c1a68cd8a21d49e00727e19ca280028246d20a0347e808a189c48e10ba98010760081e85a06c0cc8685b35e130d3a4634a924d1ae80e223f8f9101402385283b000d093e93a9766ac399002ec0158a06d2ea0e8d50082e6140b78439080c4d6a22902262418378fa0bc360090d6264b8ae97000bade0839721c25a0bfb720d4bc8f695e0a658839966149bc844b6a205bd821,
0x10d40243688c2f23dabf0b64f8005a10020001c1bb00110b2e041cb417f6f4175b906b2e8393810c6df40ddbf0652141d481020e0c6c97400a5cc599710c122814177192e182331f1bb7086096f30d2fc2410d3ca0240930f0466a809c1323c43c018070172bc14cb10732cc290a000c27c0647b22a1a80486d1195f85b1791ec9f0008a5008d08010000e0ddb8f00b2eac4c3b3111111fc67c7d19d60813580040d195934455f12d19449462500039434664f4ad93b1f84fc7ec4d2280f0ca00902552d2cc4745cc5035b1a0f0c605930f24c5d802975020d200b4860ba5c574c840c72000dd8407c5ccb2382064e001737c06a5bd3cdbe0e56f041db817f2ec12cb90492d4071a80100ec0c14500092407f5318668d741a549269d231af0986b40d4af052de4225b5102dec10db70942800309f0191ec8a86a0121b44657e16c5e47b27c0022940241323c43c01b4200400038376e3c6a8098072823f89e95b2763f22b94127e3f626914078650d587d88e8bb8f817a966f8a18f761e498bb09b48e47da908b2de278b88902ea040b987769005ac70d090c1764206390006ec203e70c119c10327000b9be035b84302df09ab7820adc065076060a280049203fa98c36840080027d2f01ae3d0a413e030dcf1f0286a8041af0c46a4309a70f4694361a30ac6b426cae01aac438db31ced08010006ec294020f8ea69e8d684d95c0345200613e302e184670e070350090da010508015621c6d98e7684008000706ec9f0009115541d38f8c2b842585200600e3b5c314413e64554a8754ea19879c9b1c5dac2859b741153c02a6fc0dd3b94e4ea46a491b3904140b900c4f6012bf88c8f62f8bca094e67a8bb90b14200558871b6639da10020001c1bb27c0da0107c7530026b40d03b2c52bc14b420040015827c1420040309f0fa294dcf1f0286a8060006ec9f0368702e42800614a07a55c1d818ea604f8f00c35e921be098900370baa0b4f6012bf88c5621c6d98e72f2825399ea2ee42da10020001c1bb27c0da5c8501aa0189325e1783500204f00634e918d2a49346ba05280d95e9e8d685e000dd8d70a0355d4c0982a4f21653a938b08549c30467040c9c002e690046e10c0b7c26ade08296812d3b93c13c018528ec3583e01e957ea6079be098900370baa0b2f2825399ea2ee42da10020001c15827c0da9e8b90a0355c7806194a9696623a2e07a55d2480f28a0001d818ea60798790ce3e089a1002000ac13e178afc9ec020040723981b90e6a4145a4011358021a71b86980b0d480e3561f65f0f59742365c0ac96812c4f006142030d784c34e918d2a49346ba05299d4fa06523842ea60041e85ae3e4401d802000d08010356fa0c2dc0bfb0a2de5a86d62a4d5c001d4f482e408102e8014b98502e213cb78439060de3f8368fa0bc360090d6071c3046b84304bca0997e121399ea354030bb90b0e204dbf8456f6085bc8446ee09edd866b6e12ada881b660e38f91021a16d3e819000d085080c0b0c64e54b8107624a1dbd05c000509ab0da9edc001d167228141721ae0013e07070e1ac0e0158f627c003426ec1c4099e848891dada4a6a4145a401106c610d600835203a5f0c19682fee1846b720d5c38286fabaa458b32e435c350090da030a189c07a168a280049203d23842346ba0d2a4934e918d784c14a6753e819ea60041d8026fe116dd866000d08509aa0e00306a13e00e908cf23f4d04ecd29411884f43ab4e37114066cba0e40d8c234b068d1c15b450276fc191ac010e0c2034c0586a41258b26f2e041b1b4596f41710603ee049ab142f2df01adb817f2d416b1f14e00806005144024093172e2c4c643111cac3c863863e49e905c8a2c121c2ac850745d0029730a05c42796f08720c1bd8707f1fc1b58303b1f417d810395fc4600701650c4e03d0b45140041323c43c01f1f22091c2110d0b668d741a549269d231af,
0x10000b9c0884b7820ec28169760965c824692714d40086f80d4d5823b702fe578291400184f84b4f801123000010014b98170d6048d781135a030d280f346034d381061c024528030012d0001be49202ea5000000918001940760281e80168400a23800001528001efe3e01d87009000020029a328a000a180500111c0018e07602a3d01307a0040030e012273a980907a0040014300a2b8380012f00140003d002455bb8128f404ebf01a0001ac090052de050ba8182e2054bb8192e605c0017800a2d9a10024f80100057e034550380018f404c001770321aa3d0130005d40c0698f404c0017302e13a3d0130005c40a85f8f404c0016f0283e3a980935a031588040009f0020150e0005bb8120011e80987168400ad9804000ac402027b6601000377024010528030016cc0204c14a00c001af0229185280300069c0824914a00c001a501eba05280300068c069b935400f8f80735a030000a50067bd8725901256aa519488e68ca189c69e4a5a690469240c1e8f99765c25c96996a51c5200ce3e01d2480b6840081d80a28a003a98090006b4061012f0016408ab2ee550b98692e2138b785f6f80d5a40118f4056dc06596812cba9c06ee09c4f00656273ed980454e705549c7556721569cb55e5405082995c06838001684008001ad14803007f530120012480b001d4c0480028a0000c7530120001d80a03dc7c03800ea60252f2792649dcb6a752d89ccb5d7e16c9f0abab12b05e45703c2940ec0c7530bc6b003a7b0441c000b420040038f8072940f45703b2c45e0028a000c5d4351730d25c42716f0be27c25c7a02b2d40737704e6a0045b33d86bc261a748c695249a35d02940197702e6ac0a30e1da018613420041c000800e3e6b003808352184d387a34a1b0d185635e3ea5700d0e0004001aa358294018052ea1a8b884e2de17e3d0490d4024369817264b1c892b71e419c090572a4b5c192a6fa920d71ee35a01cbca094e67a8bb817e3c00cb9a2399a636659b099269e639a49765c25c969148011568a6556295548a454e28ed90276ec004000700025281d81807a3e7a985e148012d90276ec0078f0036840080007035a01cf7b0e4b2024ad54a32911cd19431380f47cb4f252d34823492066b001a4901e5140003b031d4c0f4b528f2e4b4cbb2e0290025b204edd800b420040003871e00668e2315a2862701e80769e5d1a69736921bec5ac3b12b0ac29ed90c6be4215f9004018d1806305f18a13f83e89a0ea248324848600a2164888488720e2760d9df82e76e0a9d90107bd870c562c579891ac6206a8bb0052ea1a8b884e2de17e410f48fc3ce3e0f28f4124350092f23d8369814f83e1c992c7224adc7906702415bf1656f46ddbc1b672a4b5c192a562745bea4835c7b9538a3552291558a555a29a5814d96458e5b1669725a65d97098e692649a79966c26698d2e688c52004b6409dbb00121e00c1d81828a003a981e68400800070e3c6b0018072821a09d841898608a1953892ac09ea2a27e3f4d59b928a001a2273b007ada486fb0a7b6401006284fe0c9212180288592283677d8b15e9043d1bf16596c5988488782e76d891ac8fc3cdbd1b796458c8389d82a765881aa8f83c9bc1b6960534878030107bd870c52ec014ba86a2e2138bc8f62de17e3d0490d4024369817224ae649a72e688dc09059725a5ca92d99a635bea4871e41a639a47264b2659b07064aa5d9704f83e1589d135c7b9548a4556295568a6148011538a3b6409dbb001ea6079a10020001c38f1ac07a01c041ab0fa6b40d1a901dc7c614af27b2d0258071da2780330f3d86bc261a748c695249a35d02841c342004002d98a4008014b8ae92ea041c002e90006cb99642de9e6de0836f80d65d825972092dc1973500218817a356050bb81700c30b8f00b6f6084d681ab6e12a578291400184f80c35e130d3a4634a924d1ae814a0123d915,
0x4148a00032b8000000000185280313e004000a000208d87009354000004ae0001f78f80714a00cd500000027c0080834e040d180d34a03cd680c35e044d48000006a80000e968000001a9]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

theorem eq_2_0_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_4_0_0 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_1_0 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨1, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_1_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨1, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_0]; exact lower_3)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_4_0_0]; exact lower_3)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨1, by omega⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [eq_1_1_0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [eq_1_1_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (11 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [eq_0_0_0]; exact lower_1)

end PEqualNP.Outside.V_meta_101791__k9.Helpers

theorem PEqualNP.Outside.V_meta_101791__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607350161735680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607350161735680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101791__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_101791__k9.Helpers.lower_0⟩
