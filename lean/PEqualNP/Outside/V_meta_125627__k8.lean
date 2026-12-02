import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125627__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (17154738819251109905 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0xa5850505 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0x9111 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0x91 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 12]⟩], 13⟩
def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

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
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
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

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upper : HasCircuitSize 6 f_0 8 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

theorem eq_0_0_0 : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_1_0 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨1, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_2_1 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨2, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 4 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x10001f800005c1f70850000da0001f60000000001f500000010a0aa0000001f40000a905b1661650a80a70d90a61f30001f21091080a50001f11641630001f01621ef0001611ee1070000000000000000001ed16000000015f0a40001060d80d700015e1ec1eb15d04d02606f00601000a02100400d014025,
0x11131751741731720002020b32010df08705d0000000002000001ff1120b20000000001fe1711110b10b00000000001700000de16f1fd0000000001fc00000016e16d16c00000011010f0dd0af0860dc00016b16a0ae04f07004e1691fb10e10d10c0ad0ac0db0000ab0001fa1681670000000001f910b000,
0x100017a2132122110880000470e10601790000000000000001780b70001770000000000002100000b604100017600020f00000020e11700020d0b500000020c00000000000020b05f00020a00000000000020900007203011620820700020601d2050000b40270e011511401707120420305e00004601c000,
0x10e518422a2292282270002262252240002230001830002220000bf00011b18222122011a00021f18121e00021d00000018021c21b05021a0e417f08a0000be0e30bd0890bc0000000730bb0ba11900011821921800017e21700000017d0000000000e20000000000002160000000b917c2150000b817b214,
0x12420280e824100018924012112011f0000c30310000c200023f23e23d23c23b11e0c10000000e70e60c000000000000000023a23923800023723600000018823500000000000000000000000000000000023423300000023200023123018711d00000022f00022e22d18600000022c00018522b08b11c000,
0x119300024d12824c19200012700007400000012612524b00000000000024a00019106200019018f00000024918e00006100000000000000000000000000004224800000000000018d0000000002470e90002460000002450000000000c400000000024400000000000012403912324300018c00018b18a122,
0x100025d07712d0000ec12c25c25b1a025a06419f00019e12b19d19c19b00005200012a00000000005106307600007500019a0eb0c50000000002590000001992582570000001982561970002551962540000000000002530000ea00000000000000000000000000019525200000025119425012924f24e000,
0x10000000000000000f02692680002671aa2660001a91331a81a708d2650481320001a60790001310c92640c80780ef0c71a52631a40350530000000002621302610000000000000000000001a31a200000012f2600000001a108c0ee0000000c600000000000000000000000025f00025e0000000ed12e000,
0x100027627500000000013a0f40002740000001b009113900000000001100000009003613800000000000f27300003202013700000002200027206500000000004901508f0002710001af08e1360ca27000013500000026f0f326e26d1ae26c1ad0000001ac07a26b1ab0f226a0000000000000f1000000134,
0x100003a0552862850000000001b500000000028428328200000028100028000027f00000000000000027e00000000000000027d0000000000001b427c27b00000000027a0000000000000000002790130002781b30000000000930ce0001b22770000920cd1b10000000000cc00000007b0540cb0000000f5,
0x10000000001c229309709609514614514414329229129028f28e28d0000000000000001c11421411c01400fe1bf1be1bd13f0000000000000fd13e1bc1bb1ba28c28b13d28a07e0fc07d2892881b91b81b70cf01f02900e2870fb0670fa0940f913c06607c0f80f704301900702313b1b60f601e00c018000,
0x100000000014b0000000000000000002a12a029f00000029e00000002d04a0d20000ff29d00000006a0d10990d005700000000000000029c0000000980690370000001c614a1490681c500000000000000000000002c0561c429b29a2990001c3148147000000000298297000296295000294000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a21c7000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c90001c8000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x105440b1b30002690000f850e05440b27906d27100026600202950e2860001c91c902950e0fa00011f00802950e05440b1b326827200006d00728040427820a19640727a00603922419e40927b4a800d0280f524613140b1b44ca02804a0422722764ec01e06c0f840d2854032834012823ff27f00050f029,
0x111729411529311d13c11b07d4ca02811f0fa06d06650f0f91c92413bc11e3bb23b0004ed1bd1ca0f850e05440b28406d27700027400a02950e05440b1b400027302d02950e05440b2810002710110f850e05440b27e06d27500026e03b02950e05440b27d00026d03a02950e05440b27c00026b00402950e,
0x10071c728a11d13c1c528911b07d4ca0280004ed03c00511507011305631200e06e00306b08f0690481bd1ca26b00426900026600211929711729511d13c11b07d4ca02811f0fa06d06650f0f91c91233be1893bb23c0004ed1bf2a201c31401011200506e00306b03106904826b004269000266002119296,
0x10551c31c31c129a1bf2991bd29811c1484ed03c1c91c950f0290001c600103c4ec13b0001a507e03c4ec0650000fb03203c4ec07b00004b01901611600531200e1150cf11305606e00306904806b07a3bb23d3c418c1c015c1c30fb11907c4a800d1bf2a21bd1ca2710112690002660021c91c911f00806d,
0x100f0f50de0f10b10f30b02fd1352fa1ad2f80f104600c0491ae25308725017724e0b504d02c31f01231c1b131a0cb06e02b3a62a31c60010fb03204b01927400a27302d27101150f0290f92870f71b74a800d00011d4cb1cb04c1a507e1a32881a11b84a800d19f0e619d0e519b0bf0004cb3a62a315c1c5,
0x11592a50d62ad24c0ac0200080240b11bb0af1b90b300b0070170031923592140004a82032050041571cc06e15b11715921815721700015c36203e04c1a31c11a12921a507e4ed03c00004c19c19e19a0f903d1c11a204c0f800f1a507e0fb0324ed03c1a11b80f71b700004c0f20f419c19e0f019a4a92a4,
0x104600c0491ae25308725017724e0b524807104d02c2460b331f01231c1b131a0cb31401031200e06e02b1c600127400a27302d27101126b00426900050f01e0fb06504b07b4ed0f71a523a00011d3a709915e0ae0202af2500ad1490080241571cc0b113d0b300b00701700307335717a0004a8203205004,
0x124411d0b215b0f700914b0200b11600af1c50ad1492b51970080240030733570b715a06e1592a51571cc00519936203e20410e2020ad20f0b220a17015d01d0b300b0070170f600f0f903d4a92a419f22b0f50de19b2370f10b119d2340f30b02f208c39a1302f00c82fd1353a426c2fa1ad3a21aa2f80f1,
0x150f01e4ed0420b300b00701704b0773590b83570b70f10850fb0db0f504e0f306f00024411d4a815b2f32f12a600c0470f10491a42f91702ee10c20b1972001252b41602ab15d24e0b50b00200af1c50ad14931a0cb06e02b15917b1572131c600127101104d0fe50f01e4ed04204b0773590b83570b7000,
0x106e02b2f12a63a70991c600127400a26e03b26900050f01e4ed0420b300b00701704b07735c0e13590b80fb16b0f50dc0f108500024411d4a815b2f32a70200ad0a30af0d72ae1282ac1910040240030730b10fc20410e2020ad00914b0f600f0f903d04d02c19f0e619d0e519b0bf06e02b3a70991c6001,
0x102b2f32a73a70991c600127400a26e03b26b00450f01e0fb0654ed0420b300b00701704b07736211735c0e100024411d4a815b1cd1920020240050e920410e00914b20916f0f600f0f30862fd08d2f70f004800c0470c80f903d25308724d11604d02c2460b319f0e619d0e519b0bf31f0123190f431200e,
0x104b07b4ed0f60fb1710002fd2f011d09a0200b11f00af1630ad1620000b22b80230200af1630ad1622b90c40b10fc0020240050e900914b20f0b220916f0f600f0f105c0f50dd2fd08d2f70f004800c04708c0f903d25308724d11624807104d02c0f30ae19f0e619d0e519b0bf31f0123190f431401006e,
0x100806d0071c61484ed04204b2703a713500020f2fd20011c1a30473ba3bc1be1c025214d0df2252401c406931200e11a00526900011f0081190d01170981150cf1130561bd11e00011c3bc1be1c01c206f14c00c04908d0470c825308704d02c2460b331f01231200e06e02b1c600127400a26900050f01e,
0x111704400306b03506901426b00426600206d06650f09311f20831420531117300006e11503f00306b01f06901426900026600206d06650f09311f20431220331117200006e11304300511b0e011717411517311317211911231e1b231006406a00306f14c1c318e0690483c906123111d27400a26600211f,
0x135a2150004a80082060031591ce0200b11bb0af1b90ad28b0b300b0004a800815709b02400524a0032490000060082aa35420103306e15b17915921215721100015c3550370200b115d0af1eb0ad1ea0000b22ab02a00306b05306901427101126600206d06650f09331a20e11f20d31820b31117400006e,
0x10372ab02a2b802315d01d0b300b00701727302d27101126d03a2690002660024a907c06d06650f09311f21031e05f00020f06e11909c0200af1610ad1062b72562b525336017d35e17c0b10fc15a06e1591ce15709b15d01d0b300b0004a800820620a20c0031cf0200ad15f0b113d0af1ba0b300b2b1251,
0x13ba0642ef2a81c60011a507e04b0192660022230450000f004c11b2000f606b3101d000f0fb1680f910d0f50ac0f30ab0000f00f62222ef2a80200ad0d60b11ef0af1612ad1262b72570040240031cf20d17620b17520720920311431d0cc31b05331709031301f06a003069014311112201033009075355,
0x122517b22417922300020f18038405703d0f800f19d2380f311119f1870f51103a526e2fb0f23a31ab2f907925106024f0413c70913c507a19b1841c600127302d2710110fb0654ed04204b13139b1a50000f024604c0f606b04914e04c19f18319d22919b2281a311b1a10e43980ee04800c047034244030,
0x103f1130432b802326b00426900026600211f0081c61484cb00d1a513b4ed04215d01d0b300b04b0772450340072522f20ae2ef0ab00020f11c2fd3bc06e1c21c01be4a82032052080f606b04719e19c19a0f32a902517d14117b1401791bf0d41c41810180001184ca1c24a80f61a017e09d02517f22617d,
0x10f00f619b1d10aa0d40092db0520cf0360d30970d106802a0132300c017908917d0bc17b08802719d0250503a60c937a04f3780bd37707225214d17e09d1a204c1a111c39d1a724903822502622201b2010330090753bf08f31301f31006411a0050d70060290223bb03011909c3550372ab02a117044115,
0x10231c600126e03b26600211f00806d00750f01e4ed0420d70064cb0f515d01d0b300b00701724d13339d1a704b07724503402912c1c31882fc0862f716e2f20ae2f106f2ef0ab00020f0f619a2034a806e2050473bc22624822319e19c0f32aa00f0f90940f528f0f328d0fb0654ed0f71a522d39a184000,
0x10473bc2262230f80f517f2ab0d90d40092d50c50d10680d30970cf03602a01302505017b0882082a917d0e31790890270eb1bf14622a0b43770723182741c12443780bd06a00337a04f20103300907506904811a00517e09d3c30e81a111c3bb03011909c3550372ab02a11704411503f11304311d09a2b8,
0x137707220103300907511a0053bf1223bb03017908917d0bc17b08811909c3550372ab02a11704411503f11304311d09a2b80231c600111f00850f01e4ed0420d70064cb0f515d01d0b300b00701724908c04b07724503402912c0270eb37a04f3780bd2fc0de2f30dc2f104e2ef0ac00020f2034a806e205,
0x10fd0d700602912c0270eb02505037a17e3770b90004ca22622c2230d417817b2ac05a2d00760ce00902a0130d31be0d11bc0d700602919e02719d0250503780bb3771180004ca2242262230d41791d20c03a60c923105225214d2da0aa1a21c80d40090d30970d10680cf03602a0131c11471bf189025050,
0x103531301f11a00511d02b1810180d700602902219b1d111909c3550372ab02a11704411503f1130432b80231c60010fb03227101126b00426900011f00850f01e4ed0284cb00d15d01d0b300b0070171c318800020f0f00f62034a806e20504704c3bc06b19e19c2ad1f62d625f0d00090cf03602a0130d3,
0x10f52900f328e0fb0654ed0f71a523039c22e0000f00f604c19d1d30a60d20092ce0630d10680cf03602a0130271a002505038011a3770ba17c02517b2ac1791d20d51c81a308a3990e41a009d17f2ab0f400f0f32aa22d04022702f22502622201b3101d00f903d20103300907524903831b0533bf08f315,
0x10e719d1d319b1d11c600126e03b26600206d0070fb0654ed04204d04704b1312470c80f104d00020f2f00f62034a806e2050472af1112fb26d0f200f3a42390f90960f529119e2ad2510603c709119d1d31c60010fb03227302d4ed0284cb00d00020f0f00f62034a806e20504704c3bc06b2ae00f0f9095,
0x104411503f1130431c60014ed03c26900011f00806d00750f0290000f920f06e2b02632ee1fa04c03d22201b24403019f09619d09519b0943ba0483100141c60014ed03c2660020000f911b0691d403d0f800f19f1830f50ac0f316e3981a32ee0342f613324c0e82440303c21393ba04806800306b2ae3bd,
0x122304511a00511d02c11301c11701611507004c03d11905f19f09619d09519b09431f01231401031200e31102106e2b01c60014ed03c27400a26b00426900026600211f0080000f920f04a0472f116a2470272250263bd03131301f06a0030691d404c03d19f09619d09519b09411a00511d02b11909c117,
0x10c73bb0c12ef10d1c406922304511a0051190d10080240050ea0030c436203e2b802315d01d0b300b11d02c4a903911301c11701611507004c03d00707419f09619d09519b09431401031200e31102120f04a1c60014ed03c26b00426900026600211f0080000f906f14f0c22440c73bb0c12ef10d1c4069,
0x131f1784a903911800511704411503f11304300707411d02b11b1d506f14f20f04a1c600127400a27302d27101126900011f00806d00750f0290000f902e0472f116a04c03d22502624702719f09619d09519b0943bd03131301f06a00306f14f0691d41c60014ed03c26900006d0070000f911b1d50c2244,
0x102406a0030050ea0030c40690cd36203e2b802331f17815d01d0b300b00701720f09c27400a26b00426900006d0074a907c00006e1190d20200b11050ad1ee0af1ed2ac1272b62582b425520d17620b17520311400802431d0cc31b05331301f0050ea0030c406a00336203e2b80230690cd15d01d0b300b,
0x10b300b4a903925308e24926624604700724b2fc0b22f210f2f10ad00020f20220504d0f72b20200b113d0af1ba0b300b0000084a80ac1592b106e15b0b715917a00015c1563570ff0240050ea0030c40000080062b936320e06a0200ad0a30b11050af0d72ae1932ac12720520720311431503531301f008,
0x10fb16b0f50dc0f104d00004d0f62f01c22f32b30c11c406922304511a0053110211130561170981150cf1190d03ba0c206e0031bd18d1c11201bf11f1c318b2440c72ef10b06909206b0313c90613bf1223bc0272010333550372ab02a11d09a1c600127400a26900026600211f00806d0070090fe15d01d,
0x100026600211f00806d0072460470f104d00020204d0f62f02b40c11c406922304511a0053110211190d01170981150cf11305606e0030690921bd18d3ba0c23c90612440c711d09a25308e1c11201bf11f2ef0ab2fc08606b0313bc0270f200f0f902e1c600127400a26900026600211f00806d007246047,
0x103227400a27302d06d00700020f20020220504d2b50c11c406922304511a0053110211190d01170981150cf11305606e0030690923ba0c23c90612440c711d09a25308e1bd1212ef0ac2fc0de3be0380f400f2481a90f30ae2f32b31c11201bf11f1c323f06b0313bc0270f902e1c60010fb03227400a269,
0x100d04b07b4ed0f60fb0db0f504e0f306f0004a820020b20220520704c0f62f106e0692b600306f14c1c318e0690921bf24806b0911c118c11d0993c90613c60603c52473a60bf25308e25013424f26b19a29b2fc05c2fb0b12f80af3bd0e70f000f2472640f504e0f306f2f02b40f72b20f904a1c60010fb,
0x10263800be37a04f3790e237707222d04031313617e09d31b0ca3bc0271a10e43c40412460783980ee24e07904800c04703422201b2ef0da2f80af1c323e2440303ba04831001411a00511d02b0d70060290220f000f1190d20f902e11704411503f1130431c600127101126900026600211f00850f01e4cb,
0x11130432b802336203e1c600127101126d03a26b00426900026600211f00806d00750f01e4cb00d1a513b04b07b4ed0f615d01d0b300b0071240fb0db0f504e0f306f0004a820020b20220520704c0f62f106e2b70a70d40092ce0630d10680d30970cf03602a01317b18117d0e31790bb0250500271a0225,
0x11a204c3bb03019f1871a123219d23124503420e06a3a326a39f2681bf14622702f1c11472f416c2ef0da2fc05c2f80af1c324304600c04907800912524f04124b0c32470273c507a3c11af3150353bd03111a00506a00311d02b0d700602902219b28c0f000f0692b61190d20f902e2ab02a11704411503f,
0x11d714c1bf1461c31c21c114711a00511d0b311701611507024702731200e1c600126900011f00850f0291130561bd11e00006f1183bc1d60aa0d40092db0520d10680d30970cf03602a0132300c017b18117d0e30270eb1790bb0250503a60c922201b3800be37a04f3790e237707225214d31006417e09d,
0x111331401031200e3110210f000f06e2b70f902e26b00426900026600211f0080fb0db0f504e0f306f0004a820015b20b20220520704c0f62f12b800c04908d04708c2531902481223c918f3be24223104622611531f0123140101c600127400a26b0041c406904b07b4ed0f60fb17100004c2f22fd06f11b,
0x100511301c11701611507011d15011911331f0123190f431401031200e3110210f914f1c60010fb03204b01927400a26e03b26b00426900026600211f0080f104d0004a815b20920204c0f62f006f2b91cd24505d0004a815b31011d1501cd24505d11c00511b1d711301c1170161150702f30852fc05c119,
0x10000f60f02ef15100306b1d006901411a00511d02b1190d211704411503f1130431c600126600211f00806d00750f01e4ed0284cb00d4a903900712400020004c0f60f006e3101d800f0f30860f50dd2fd08d2f70f004800c25319024d2460470c83c918f3c32452460e723104622b20c1c40693bc1d611a,
0x13980ee04800c22a0b40470342440303180f33ba0480d70060290221c600104b01926e03b2660021c31c24cb00d50f09311f2023100450004a820020920b20220504c0f611811b2232ee0692bb0090d50d90d30970d10680cf0362d50c50000d620922b17817c17a02b2ba00f0f902e0fb1680f50ac0f30ab,
0x120520704c0f62bc0090d51f10d31080d11070cf0a40000d62002cd04b0090d51f70d305b0cf0a90d11090d70064cb0f52d708b02925d2d30ec00018020b22822c0271520090d31080d11070cf0a42cc1290d51c002601302b2ba17b18017d0e31790bb02505037e11937a04f3790e237707217e09d1a10e4,
0x104022905e22702f22502631b05331709031503531301f06a0030250620692bb22201b11a0052cd04b2ef1513101d81190d211704411503f1130430f104d11d02b1810180d700602902206f2b92f12b81c600127101126d03a26b00426900011f00806d00750f01e4ed0284cb00d0004a820015b20920b202,
0x131200e06e1da26b00426900011f00800020211c11a1140d30051190d211704411304311f00800011c11a11406e1da00306f01206b05306901427400a27101126600206d06650f09331e04611f20f31a04031101b00023122d22211b1d90090cf05a0d50a70d30a60d10d82d00762ce06302a01302715222d,
0x120d0af02b0d40cf2bd02517f07217d0ba17b0b917911800018020037707f09031605e06a00322815206f01222d1d931e04623026102601306901427400a26d03a26600206d00702b05131101b0000281803852cc20b11b02422210000e06e03f26900031307000011501a00511301c117016119113314010,
0x120b20d2020af11b0242c00090d70060d12be0cf2bd4cb00d0004a815b20920d0af02b0d20d42bf0030690f306b01f3190b431202626e03b26900006d00722b0c52240632d41f52cf0a600011b06e02b0d306b11937f18017e1c617a0680004a815b2090af02b0d40d12be22238322117e14a1780360004a8,
0x121e0004a800515b0af02a17e17d2c102517f1c017d14117b1401791bf1810180004ca02a0d509e0030690f306b01f3190b431202622b0c52240632d40d92cf0a70d42bf0d306b02a01306f02102712931004522210038405718101802902226e03b26900026600206d0074cb00d0004a820f2cc37615b209,
0x12080e920319136017d35e17c35c0e10ad0d60004a820f20035600515b0b02ac2c30fd0d20090d11c617a0251791530cf14a1810180d700617d2c10d509e4cb00d0004a800515b0af02a17e2c20090d31be0d11bc0d70060004ca0d40ce1791530090d12a10cf14a0d51410d313f0d70064cb13a18121f37e,
0x117e2c206901402b05139911b31101b2230620242c011a0d311d09a1a204c2f10ad19f14419d14319b1422ef10b2fc0b21a11450f62bc04d2b520619420424d2b01ec2ae15e37707f2cd04b1810180d70060ae02011501a1c60011a507e04b01926900026600206d0074ed0284cb00d0b300b20c19820a254,
0x111a06e0150090d305b0d11090cf0a52d70ed2d312d2cf19c22d04022905e22502631b05331709031301f06a00306f01006901427101126d03a26b00426900026600206d00731511531101b0000d60d437d38137922202522611b2c400c0470340490ee2440303ba06406a00306f00e3130df22519b3790e2,
0x117d0bc17b08800018020737937c2c602517f21917908917d0bc17b08800018020437937b2c50130271290250620000282cc37602a22305800511301c11701611d15011920631401031200e31102106e01511501a26b00426900026600211f0080004a815b20411a1db02b11c1da11503f1c600150f029000,
0x12b41062b015f2af0a30004a83852cc37600515b2030ad02a2c90090cf29f0d51400d30fd0d11bd0d70064cb13a18121a37a17e0004a815b0ad02a17e17b2c822017802517f0be3812c422725a37c2c637b2c502410017d0bc17b0880000280d61803852cc20b20420711b0d42223792c702517f21c17921b,
0x12240632da1672cf0d800011b02b0d109f0b622e1a131d0cc2d810a06a0030d000906f00e0d313f3821820cf2a03130df17c02506901417b2c817f0bd22519b1790bb31101b0241003792c722305811a1db0d509e27302d26900026600206d0070d70060290224cb13a20a1952061942051281812273590b8,
0x12010332ab02a26e03b26b00406d0070b10fc4cb00d0b300b00701720e1992080e936211735c0e13590b83570b73551790000084a800515b2cb21d37e11917e29e1780360ce0090d70064cb00d0004a815b2090ad02b0d20d00d42ca0030690cd06b01f31f0e031202627400a26900006d00706f049231052,
0x104914e04d0472470273bd0310472af1c600104b0192690000f71690f104d0004a820f20520306e06b2f02cc0030690f306b0353190b431402f22b0c52260762d40d92d11f30d42ca0d306b06f0490d109f11a1db2051282af0a302a2c90ac0203840572021260af0d737707f2cd04b1810180d70062ac2c3,
0x108f3bd0312f02cc06a0030690cd31f0e006f04923105202a09e0f904a1c60011a507e0fb03204b01927400a26b00426900006d0074ed0284cb1b52da0aa0d71652ce1640004a820f2052030d511b2ce0c93a70c004600c1a21c704d1a904b2650f92012fc05c2f30850004ca0d52302482530480f12cd00c,
0x122205122525911b2ce02a09e11501a0f904a04b01927400a26b00426900026600211f00850f01e4ed0284cb1b50d71652ce1640004a820f2cc2052030d52cf0c01a204c3a60c91a114504600c04d08e19f14419d14319b1422fc0b20f600f0f12cd0490782520612490382470270f504e0f306f3c81b23bf,
0x10004ca20f0d402b2230493bf10102f2260763151372d105a0680030ce00906b08f0d109f0d306b26b00406f04906d06650f0f91c91230000d60d402b3bf11b2d000c0471300490c639b18539808a1a206704d02c2460b324505d1c505511c00511905f11301c11701631f01231401031200e31102106e015,
0x120520d0d402b2230492d100511301c11701611d0711190d031401031200e06e01511501a26b00426900011f0080002481c211a0d408a3990c61a206724505d1c505511c00511905f31f01231102111709811305606e01511b2d011501a0f904a27400a26600211f0fa50f0f90d70061c91231c118a1bd121,
0x102b0470d11dc04f37b08917e29d1780360004a81590ad2050d402b0cf2d204f37b08917e1c41780361191120ce0090d306b06f0493100450d109f11a0d40f710f1a111c39d1a82f31321c318b2010330090752490380d70063bf1013550372ab02a2b80231c60014cb00d15d01d0b300b0070170004a820f,
0x101031200e06e01511501a0f904a27400a27101126b00426900011f00850f01e4ed0280004ca20f04722c11a15418639c1a61a20672480711c505511c00511905f11301c11701631f01231401031200e06e01511b09f11501a0f904a27400a26b00426900011f00850f01e4ed02822725c2d00a80004ca20f,
0x126b00426900011f0084cb00d2220510004a820f2cc1590ad20520d0d402b2d30090d109f0d306b06f0490000d60d402b0ce11b15606b06f04911a15422d12e2d605b0d20090d11dc0d70060004ca20f0d402b0ce0471552353a21aa1a206724e0b51c505511c00511301c11701611905f31f01231a0cb314,
0x101a0f904a27400a26b00426900011f00850f01e4ed0280004ca20f23111a10201302712f02526000002838502a2db2300810090d31f90d11670cf1660000d60d42da08000511905f11301c11701631f01231401031200e11d02c06e01511b15604c00c0d70060471550cf2d20492d111501a04b01927400a,
0x10252d605b17b0fd17d13f0d20090d12d41791531810180d70060004ca20520b0d402a02522c22622e0ce1dd02517d18217f04f17b1bd1810183831a137b25b2d810a2d00a80004ca20502a02522622e1780d12d411d1a20673a70991c505511c00511301c11701611905f31f01231401031200e06e015115,
0x12cf20a19520212620424e20c1982b41062ac0d635817b3602160ac2b138405737707f2cd04b1810180d700602902215806e15b2cb20e06a15709b2010333550372ab02a2b802336203e27400a27302d26d03a26b00426900026600206d0074cb00d15d01d0b300b0070170000084a80050d50be3810ed17e,
0x10ed37d12d2d60842d20a90004ca02502a22c22820b0cf2d502517d11a17b17f17f0bd3810ed37d12d37919c17913e2d60842d20a92ce0a50ce1dd22f0b622905e22702f22502631d0cc31709031503531301f06a00306f01206901422d1d902410031e04631101b11a1022300812230582da08002b2d30d5,
0x12f00472fa1342f81ac25106024f0412470273c70913c507a3bd0310f904a1c60010fb03227302d27101126900000020f20020206b04d2d70302450343ba06406a0032ef10b04600c0690140f61d81c600104b01926600206d00700020031006e0f004804c2d602517f0be17d11a17b17f17913e181018381,
0x107925106024f04124b0c32470273c70913c507a3c11af3bd0310020240050d51c600127302d27101126d03a2690000070170000084a804c0f006b0492d80302450343ba06406a0032ef0da04600c0690140f02d61c600104b01926600206d00700020031006e04c0481de00f0f504e0f10b10f30b00f70ad,
0x120307337707f2cd04b3101de04600c31503531301f1810180d70060290220020240492d80050d511a0153570ff20e06a15709b2010333550372ab02a2b802336203e04b01926b0042690004cb00d15d01d0b300b0070170000084a804c0f006e06b1df1cf2071fb20d1ff20b1fd2f50ef0f614e2fb0f22f9,
0x122c15404600c0491013be03824807111c0d331401006e01511501a1c600104b01926b0040004ca20f20204c02b2230d411a1e00030690cd27400a06d00706f04931f0e000002b23006a11b1030800d50aa0000d620f2da0a00090cf05a0d50a70d306b2d00762ce0630d11dc02a05822702f22502622201b,
0x10ff20e06a0f902e15709b2010333550372ab02a2b802336203e04b01926d03a26600250f01e4ed0284cb00d15d01d0b300b0070170000084a804c0f002b2da0522da0a00d700623010306b1df20e06a2b802336203e06f0494cb00d15d01d0b300b0070170000084a804c0f002b11b2d90842d712e0ce155,
0x12ab02a2b802336203e27400a26600206d0074cb00d15d01d0b300b0070170000084a804c0f02db23322925e39e2672d21f404600c2061ce0490c615806e39808a24a20a24505d15b1501a20673162733110211c50550d41e022205106e01511c0d32030732cd04b0d700600202411b2d90050d511501a357,
0x101b11a1022300812da0802230580d509e37707f2cd04b3840571c600126900026600206d0071810180d70060290220004ca20f20004c2f12f22fd02a2dc1df06a00306f01206901431e04631101b11a1022300812230583840572da0a037707f2cd04b1810180d700602902202b2da20e06a201033355037,
0x10333550372ab02a2b802336203e04b01926600250f01e4ed0284cb00d15d01d0b300b0070170000084a804c2de05a0ce0090d50a72d00762ce06322702f22502631503531301f06a1030d109f0d306b26b00426900006f0490000d620202b23011b2dd0273bd03124607806a0030690140481de06f1d7311,
0x10002db06a11b02b1e102c11c0d306e01511501a00020204d11a2df00c0490c604708c24505d39808a2480d43110211a21c71c31c306e0150d41e011c0d311b2dd23105222205102a2dc2f30852f004d2fc05c2030732da0a02cd04b0d70060020240f02db0050d511501a3570ff20e06a0f902e15709b201,
0x10691e301406800331101b06f01222305831e04623008102b1e111a2df06b2d72030733840572da0a037707f2cd04b1810180d700602902200202404c2de0050d53570ff20e06a15709b2010333550372ab02a2b802336203e27400a26600206d0074cb00d15d01d0b300b0070170000084a81e2103231052,
0x100f0f504e0f10b10f30b02f00472fa1342f81ac25106024f0412470273c70913c507a3bd03106a0030691e30f902e1c60010fb03227302d27101126900006d0070000f606e04d2e000f0f30860f105c0f50dd2fd08e2f726925206124c0e83c80923c21390f902e1c60010fb03227400a26e03b0000f604d,
0x126600206d0074cb07d17f1b60d50ce0060390004a902a11b0ce2e10090d31080d11070000d40d60ce2cd1572d50ce1dd02401302715222f0b622d04022905e22702f31d0cc31b05331709031503518101802902220424f20a19627302d27101126d03a26b0044cb07d0d50ce0060390004a902a11b06b1e4,
0x106f01231e0462300813840572da1662cd0a417913e18101802902220e0740ce2e106b1e427400a26600206d0074cb07d17f1b60060390004a902a11b2e202517d0ba17b0b937605822201b31001406800306f01231e0462300813840572da0a02cd1571810180d700602902220e07406b1e417915327400a,
0x111907c0d50ce0060392d60842cd0a40004a94ca11a0cf2e30813840572da0a02311021810180d70060290224cb1cb11c0051170981130561c118a1bd12106e0153be0382480d420e07411b2e211501a1c600111f0081c30fb11907c0060390004a902a15802517d0ba17b0b937605822201b310014068003,
0x10cf2e302a1582480d406e01511501a1c600104b01926b00426900011f0081c30fb11907c0d50ce0d70060060390004a94ca11a2e402c11c00504c00c11301c1170160471540491013be03831401031200e20e07422d12e22205102a1582480d406e01511501a1c600104b01926b00426900011f0081c30fb,
0x101c11701631401031200e06e01511d1cb11b07d4ca2e511501a26b00426900011f00811907c0004a90a102f2260763150352d105a06a1e10ce15611a2e402a1582da08026b0040d50ce0d70060004a94ca2e500511d02c11301c11701604c00c0491012220513be03831401031200e0471552cd15720e074,
0x14ed0f71a522a00011a3992e91250081e22ab02a0b300b4a90390071240002001e60752b82e600805900020f2e80a14a800d4ca0180001812e70a14a800d4ca0060000d706c0a14a800d4ca0220000290821e50b20230002b82e60a14a81e20000080590a14a800d0004cb1040a14a800b0000b31e5005113,
0x100022311a0831570d71f20cf0a40000d42cd0a200f0f710c0f30b00f50dc0f10852ef2622f80f12f208c04600c0490c624e0b524807104d02c24505d11c00511301c1170161190d131a0cb31401031200e3110212001e600805906e01511501a0f902e27101126b00426900026600211f0080fb06504b07b,
0x10f61e300006904d1e71d222702f22502617803631503531301f0ce15606a10311a0832310522220512da0802cd0a20d706c4cb10426b0042690000000d402b06d05511c00511301c1170161c40671a308a1190d131401031200e3992e90080594cb10406e01511501a0f902e26b00426900011f00850f029,
0x100006d00722c08b2280ec22412a2d60842d20a92ce0a500011b02717f06e0cf2ea1510f72000f11fc2ee0342fc26f2f613325206124c0e82440303c80923c21393ba04820f2e81c600127400a26e03b26600200006904715a04c1a114519f14419d14319b1421a507e4ed03c00004c1a20f71590fe008059,
0x10042500f224a0ef2481322fa1112f416d2f20ae0000d42230690490f32eb1590f600f0f51100f316d1a322c0f104d2f90792f50ef39b1a52f107804800c24f04124b0c324702704715a04d1e73c50ca3c11383bd13606800306b01f31a04031605e3120260f91d51c60010fb03204b01927101126d03a269,
0x10832cd0a20d706c0290821c600127302d2710112500f224e0792fa1fe2f81100000d42230690490f52ec0090d31f80cf0a90d10a82d91a22d30ec2d112b02601322f0b622905e22702f02506231d1b03171383151373c60603c00c33be03802b06d11a0832cd0a20d706c0290821c600127302d26d03a26b,
0x106231b0ca3171383131363c40413c00c33bc02702b06d11a0832cd0a20d706c0290821c600127101126d03a26900024e07924a0ef2460782f80af2f416c2f004d0000d42230690490f12ed0090d110a0d305b0cf0842d91a22d708b02601322f0b622d04002506231d1b031b0ca3c60603c404102b06d11a,
0x104800c06f02131001404715a02b06d11a0832cd0a21812e70d706c0290820f902e1c60010fb03204b01926b0042660020000d422304c0692ef0413c50ca1c600127101124e1ab3a223631a04000011b0690491a322d2ee0090d305b0d11090cf0a52d708b2d30ec2cf12a02601322d04022905e225026025,
0x122702f22502602506231b05331503531301f02b06d11a0832cd0a20d706c02908227101126b0042690000000d422306b2f00383bf1372481a831402f39c22f22612b2d00a80d00090d305b2d708b22d2ee0cf2ea1a215917e0250f600f17d0ba17b0b91791180f12ed0f32eb0f52ec026013025062376058,
0x10212001e600805906e01511501a0f902e0fb03227400a26e03b26b00426900026600211f00800011a0492f201511b01b06f0213100142660020002220692f12ef04d1e706800306f02131004506b2f011a08326600206d0070000d42231e80090d305b0d10a80cf0a52d708b2d112b2cf12a02601322d040,
0x13bc1d61190d131401031200e0492f202b06d0d706c0290820080594cb10406e01511501a0f902e1c600104b01926b00426900011f00850f0290000d411a1e900f0f30860f105c0f50dd0f710c2fd08d2f70f02ef1a425308724d11624505d11c00511301c1170161190d131f0123190f431401031200e311,
0x112f2310462261152240df2da08031f01231401031200e11a1e902b06d0d706c02908227400a26b0042690000000d406f15b0090cf05a0d30a60d10d82d019f2ce19a22418502401339a13002712f22618639c1a604600c23111d1a206724807104d02c3a70991c50552460e711c00511301c1170162da080,
0x124f0412490382470273c507a3bf08f3bd0310080590b31e51c600127101126b00426900000006b0492f41590f61511a311b0f10da3981a32ee0342440303ba06431101b06a00306f15b11a1e92231e806915a1c600126600206d0070000d404c0472f30090cf05a0d30a60d10d82d019f2ce19a024013027,
0x12f80d42f74cb1040002f929c0d406d00805900002b2f82f604c2f506f15b0000d42f70fe0080590f62e000006e04d2f62f404800c06a0030472f306f15b0692f12231e804b01906d0070000d404c2f50200ad0a30b11050af0d72ae1932ac12720510f2031690f614e0f10af04d0472f31322f10782f9079,
0x109e02b
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 3 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_2_1]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 4 => (11 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_1_1_0]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_0_0_0]; exact lower_1)

end PEqualNP.Outside.V_meta_125627__k8

theorem PEqualNP.Outside.V_meta_125627__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17154738819251109905 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17154738819251109905 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125627__k8.upper, PEqualNP.Outside.V_meta_125627__k8.lower_0⟩
