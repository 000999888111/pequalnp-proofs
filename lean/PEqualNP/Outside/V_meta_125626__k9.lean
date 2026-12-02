import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125626__k9
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (17055692203903540497 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0xebfbc1d1 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0xebc1 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0xc1 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (0xeb : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [7, 13]⟩], 14⟩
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

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upper : HasCircuitSize 6 f_0 9 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

theorem eq_0_2_1 : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_3_1 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨3, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_3_0 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_3_1 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

def rows_4 : List ℕ := [0,1,2,3,4,5,6,7]
def F_4 : List (List ℕ) := enc2 3 4 (rowFun 3 f_4) rows_4
def c_Kw_4 : List Nat := [
0x10000000000ee2120000000001320be04e13100000000018118021113012f21001807102d00020f00020e17f17e00017d17c09c0bd09b00000020d20c00000007e12e00012d12c0ed00012b17b20b00000017a0000000bc1790bb20a2090000ec20817820712a17703802c02801400300601100500a009024,
0x10c518b0f518a0000000000f400018921b00000009e00005121a21913b13a0002180002170000c400013900000009d13808013701f0450000000000002160001362151880000f307f0440c30f20500000000001870000000001861850c22140c10c00f10bf04f0001351842131341830001330001820f00ef,
0x122422319222200013e0002210852200000000000000001910000fc0c90000c800000003e00021f0000000fb0000fa00000000000000013d05f0f908421e03d00000000021d0000000c70000000000f800008300019002508203c0f70810290c600021c00013c09f00000000000018f18e18d0000f603b18c,
0x119e0a208a0a10000fe23c14319d23b23a14223919c14123800023723623500000023408919b19a1991980000002330002320002310880870fd14000000000023000022f22e19708622d0cc0a00cb00022c22b22a00019613f2290002280002270000ca226000000000000000000195194193000000000225,
0x124e00014600000000000024d00024c00024b01d00024a0000000002490002482471000000001a31a21450000ce1a10001a00000002460000000000000000000000002450cd0621440000ff24424300024200000000000000000019f06103f08b0002410a424023f00000000000000000023e0a306005223d,
0x114b2552540002530002521a800000000000004704602f0000000001a708c00000014a00000000000000000000000000002e00000000000000000000000000010100000000000000000000014900e00000000025100025024f0000000001480000000000000000000001a600c0001a50001a4000000147000,
0x125e0d204a0541530d110325d0a506515200000025c0000000000001b21b10530490d015100000015006400000000000006300025b00000010214f1b000014e14d00025a2591af0000000001ae25800000025714c1ad1ac0000cf0000002560001ab0000000000000000000000001aa0720480001a9000000,
0x115d00000000026c00000000026b00002603915c0d70551bc0d615b15a0001bb00000000000000000007426a07308d0d50001ba1590661581b90d40001571081072690001062681562671551052660001b81540000000002650002642632621b71040001b60d32611b51b40a61b300000026000000025f000,
0x10752740000190211610000000db0002732720000000001c510f00001227100000f01510e0000000a80002701c40000000001c310d10c00026f02a00000000010b0201c20000000001c126e1c026d0000340000001bf0001601be15f1bd10a00000000000010900000000000001e0da15e08e0a70000d90d8,
0x128801a0672872860000000000002850000000002840002830000000002821ca28100000028000027f0000000000001c900027e27d00000027c00000000000000000027b00000000000000000027a0dc0002791620000000002781100aa0002770350000000001c808f2760002751c70000000001c60a9000,
0x10000000000b10790590580571d11d01cf1ce0000000000000001cd00028f0000000000930b01170e21670e10921cc1161150000000000001140e00af1130df07828e16628d06928c0de1650ae1cb0dd05607711203204b28b0ad0910ac0ab09028a01711107616402203100703616328902b00d013068000,
0x10000000001dc0000000000000000000000002a20000002a100000016911a2a005b1db07b0000001da1d90001d81d700006a07a1d60e41190000001d50e305a00000029f16829e0b21d40000000000000000000001181d329d29c29b29a2990000002980002970002962950002942932922912900001d2000,
0x10000000000000000000000000000000000000000000002a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a3000000000000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a92a82a70000000000000000000000000000000000000000000000000000000000002a62a5000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000
]
noncomputable def c_K_4 : List Nat := unpack 12 c_Kw_4
def c_P_4 : List Nat := [
0x127b06d26f00026803608f50e06640b27a06d26e00026600a06a50e28a0001c91dc06a50e0ac00011f03206a50e06640b1c826a27000006d00727c40427920404740727d0060192260534092804a804a02802a24c0d940b1c94ca03104a02126e2734ec11106c08f40d2863ff28340128140327f00050f06a,
0x111529011d16511b0684ca03111f0ac50f0ab1c924d3bc24b0004ed1bd1dd08f50e06640b28506d27800027404008f50e06640b28406d27600027200f08f50e06640b28206d27400027004b06a50e06640b1c900026f00308f50e06640b27e06d27200026c03f06a50e06640b1c800026b00008f50e06640b,
0x10361c91dc11f03206d0071c728d11d1651c528c11b0684ca0310004ed0410131150f71131d63170da06e00406b00e06910a1bd1dd26c03f26b00026600a11929511729311d16511b0684ca03111f0ac06d09050f0ab1c91a53be1463bb2480004ed1bf2a90a731218e06e28f112013268036119294117292,
0x10004cb3a62aa1761c51d21c329c1c129b1bf29a1bd29911c29d4ed0411c91dc50f06a0001c60010414ec2890001a505b0414ec0160000fb01a0414ec11000004b04c0801160133140111151d71131d606e00406b0180691c23c224f3bd24c1c01761c328b1190dd4a804a1bf2a91bd1dd26f00326b000268,
0x11a11ca0f70dc00004c0f00f419a19e0f219c4a91df0020f51880f301e0f10442fd1bf2f60d70460090491c025313d24c13c04d16831f0db31807406e1173a62aa1c60010fb01a04b04c27404026f00350f06a0f90ad0f70dc4a804a00011d4cb1de0371a505b1a31641a11ca4a804a19f1a219d1a119b144,
0x10b301200706700325535d2250004a82052090041561592ab12d2b614e0ac0100080230b10ae0af0de0b30120071af00314a3591920004a820500420c1570b202715b22b15922a15722900015c36205c0371a30b01a10781a505b4ed04100004c19a19e19c0f906b0b01a20370f80021a505b0fb01a4ed041,
0x107a0d31d40d10e20cf05902a00802715438214117e02b1810300d700602526802915517d14217b19c17923a0004ca23120d00922e3842ac12a0b00102b314b0af29e0ad16700802300314a35919415a0271592ab15d00c0b30120070670004a82052090041560931780ae0102af1a90ad1670080230b10df,
0x10004ca22722b22e17e22422216a09b0d20052cc0520d10e20cf05902a0080250a437b0fc0d50af17c02b17b11a0d70060271540290481812391792370004ca22722b22e17e2223831690bc0d00052cc0520cf05902a0080d51160d30e00d70060251b302904837f1980004ca22b22217802617b11a0050d5,
0x131110b06e1174cb1de1c600127404027200f26f00326b00026600a50f1110fb01604b1104ed0751a52470001c411d3a72ad09a2cc05202a1140ce0050d50e10d30910d11150d70060004ca22722b22217911b05202a1142cd09a0ce0050d50e10d30910d111517802b17d19b17b1403831691810300d7006,
0x10050622300ff22a06122603e36205c20404320f0f320807f1a20b115d00c0b30120070670f60020f906b4a91df19f2400f518819d24319b2420f301e0f104439c0d52f215a2fd1bf3a00d82f60d70460090491c011b1d925313d25119024c13c24818f04d16824518c18103031f0db31d0a9318074314011,
0x12cd09a02a1140ce0050f90b00d50e10d30910d11150fb0164ed0210d700604b07200004c24424924d4ca19a19c19e1a317e1792ae02b17d19b17b14017911b38316922305f17f23b3991b93842ac2ee0c022f0cd2000462ab1293a51bd0080230ac0102fa0500032590b10ae0af0de36122820c0b2156093,
0x107039c0d50d00050cf05904600902a00804b0720490d402514f22205100004c2442490280d61a31783760d20d40263992af07715602700904615b2a11592a02ab1290ac0102010c00b12a20af1db15d00c0b30120f60024a91df0f50c20f301e0f10442f215a2ef1b92f60d70460090490d439805f222052,
0x11420004ca23017d0d002a1e125e0240082292412d221002b05939f26b0ce0050480090470d83a10610d12b022b11a22305f3992af0d51160d30e00d700604b0720290d302715638419c37c23137709f00004c24424924a24d4ca1a323017817b1e01cb02b0522cd0bc0004ca17b2220d12b00d122603e2d0,
0x11e01792ae1810300d700604b0720290d300004c24424924a24d4ca19a19c19e1a323017e2b100802b0e20271070251062da13300002823017a3850d116b09b0d20052cc0520cf05902a1e10d50af0d70060004ca23017817d2220d01e21822db1060ce0050240080d50af0d31660d70060290d3027156384,
0x139c0d52f215a00024924d0f81a302b0d50472b306122b1b63a00d82d40bd0460090490d439805f0d20052221e20cf0590d50af0d700604b07200004c24424d4ca1a32301780d002b17d2b20613a00d822b1b60460092d40bd0490d40d200539805f0cf0592221e202a1e10d116b3841420d50af17c02b17b,
0x10f81a323017f02a0cf1e30020f321a0f50c30f11380f70f32fd26d2f910820e1830480090472b30d40050d31d417d2b20cf0590fb0164ed0210d700604b0722da1b800004c24424624924a24d24e2524ca0f81a32301780d002b2b412e2040432d10d10f60020f301e22603e0f50c20f104f0fb01a2f60d7,
0x11a323017f1780d02b50b215609320404320d05020807f0f60020f50c30f301e0f10442f215b2fb15f2f91082f615d0480090470d50050623a106139d03e20f0fd36205c22b0a522706438510615d00c0240084a90550fb0164ed02104b1ba0271072da1822d51302d102c00004c24624924a24d24e250028,
0x12090931570b220404320d0500f60020f313a0f50c30f11382f215b2fb15f2f91080480090050620470d520f0fd39d03e3851062270640240080271072da2122d101736205c0d20050d509215d00c0cf1e302b2b44a90550fb0164ed0210d700604b0720290d300004c24424624924a24d24e2502524ca0f8,
0x10470d83a106100506236205c22b0a520f0fd15d00c02400838516b02b0e24a90550fb0164ed02104b1ba0271072da1332d504d2d007000004c24624924a24d24e2500280f81a323017f17a0d12b70432050872f215b37b25c2270600002491a317f2d10250490f739c2b606122b1b33a015d37f19a2f707f,
0x122e2672220522d90ee2cd09a02a1e32090880ce0050d50e10d309137f1971782b50fb0164ed0210d700604b0720290d300004c24424624924a24d24e2502524ca0f81a323017f0d02b80931570b220408637a0a422603e39c2b620d05020807f0f60020f50c30f301e0f10442fb15f2f91082f615d048009,
0x116824721b24518c19f1a219d1a119b14402903531f0db31d0a931b2753180743170da3140113130a731110b06e1173a72ad4cb1de1c600127404027200f27004b26f00326c03f26b00026803626600a50f06a0001c411d2b90020f52180f301e0f10440f707f2fb1bd2f60d70460090490d43a40cd39805f,
0x11e502715919315b0c93591a835d0ce0040230092ba00704700020420820d0b215c0b00021561e40100af07d0ad1672b710100020d0b20b01560092ba0100af2060ad1290000b20b02ab11c1e017911517a2b70d02b817e2b12312461a20b10f906b11b1d925313d25119024f21e24c13c24b21c24818f04d,
0x10b01e520c0c72090834a90dd20503b2000c411801311718a11318931c08e31916031001f06800406b01806f01127200f26f00326b00026600a11f0ac06d09050f0ab1c914811502800011c3c311a31411d0710080772af0ba0ac0100af0de1561e400308b2ab11c15d00c0b301200020120420820d4a80b0,
0x112c0ad0ec00020b2084a80082b416c0100b112c0ad0ec0af1782b51ae2af1a900020520b20d0b20091e700406901f26600a06f1d706d09050f0aa11f0823140283110f40001be06a11511e0040690a827004b06d00706f1d831b0f90001c206a20a1191e611300907115a0272af0bb1590df1570ae15d00c,
0x11131590df1570ae0b02bb0af12b2b416c0091e715d00c0b301200020520b20120820d4a81e802715919115b0c935402e35d0ce15707700402300308b0ac0102ab11c15d00c0b30120071ab0002012084a80080ae0b02bb0c915a02735d0ce1570de1591120040230ae01015d00c0b30120032560071ab0b1,
0x102715b1130090711590df1570ae2af0bb0b01e515d00c0004a820d2042082011e91e820c0c72090832000c431c08e31916031001f4a90dd2040f606800420a1e606f1d81180131170801130c506b01431411d27200f26f00326b00026600a11f0ac06d09050f0ab1c914800011c1c23c311411a2bc02715b,
0x122d1532260492d60ed2d10170d20050d51310d104d0cf13027004b26b00006d0072d41030000d620806e11b22a02b1eb02b17f22c17d0cb17b09f1790ca00018020037716d00802b1b20271020250632d217f2d00702cd0bc0000282232262290d11ea02715b1131590df1570ae15d00c0004a80080b106c,
0x111606a11a06e1ed0e415d22300035503911c0b32070b11770002ab0151770b011c2aa02e3550e415d00c0b30124a905517e02b20016d17d0cb17b09f00018000517837711f02715b22215919115722100015c3550e40050d517b0d309b0d10bc0cf09a0000d62002cd1ec0040690a806b01431b0fa314024,
0x100c1150f74a901931f0db3170da00704506e1ed20102e06b01411d0223550392ab01527404026c03f26b00011f0821170801130c500000531511a1ee1d21c42b950f06a00011d0220f41140131190c431001f06800411d1171c600126600a11f03206d00750f1114ed0314cb04a4a9019007045000200112,
0x11563840fd20e06236205c15d00c4a90190d70060d509202904817911b17e16a00704523122022f0fb22a0f84cb06822608102b11922513b2230f520102e31f0db31d0a93180743130a731110b11a1ee3550392ab01527404027200f26f00326803626600a00000531506f2bd06220f21f36205c11801315d,
0x122c0fa22409e22203a37716d2cd1ec4a901931e10f31a0a831210c31001f1810300d70060290350070450680044cb06822608120102e06b01406f2bd11a1ee3550392ab01527404027004b26b00026803626600a06d09050f0aa11f08200000531501b0050d30170cf02c0d116b2d006417b11a024008027,
0x10164ed02104b03804715800024524824c2051a339804c12005c36306215d00c20f1344a90760d40050d11330d30170cf02c0d70064cb02a2db1572d004902905300000522623102b0940050d30ed0d10700cf17d0d51342db1572d71532d10d12cf15120e06202a00836205c0250630270cf15d00c230084,
0x102504b0382f115900024824724b2031a204d2bf0020f909c0f70790f51d50f30e30f11182f601d19b24519f0fe1a108a19d0a304c1200fb0164ed02104b0383a40cd3a106139d03e39905100022622224524822a24c22d20522f1a32be0020f707e0f50f00f30be0f104e2f30542ee08c0480090f90b00fb,
0x122602524524822a24c0d317f24724b22d2c10020fb01a0f32a50f12a40004ca0d31a20f40f60f82c00371a11d019f1cf19d1ce19b1cd1a505b4ed0410001a204c0f709500904b0d90490a60470652f61362ef0f000024524c04c0f506d0020f31350f50c20f71860f11850f90690fb0164ed0212f515c2f2,
0x104d2bf1a32be22e2653821412041a820c14d35819336013e1580272021a71570772ac0eb0ac0100af12b15b0c90b106c2b416c35d0ce00904620108515d00c0b301220a2352090882ab01537711f1790914a90554ed0211810304cb02a04b03838026237f1b40290482230632d81812d40bd2cd09b000005,
0x117e02b3170c631309e31103a31501b2ab01537711f1c600126f00326c03f26b00026803626600a06d00717d16617b0e01790911810304cb02a22925d2270642251b10290482230632d60ed2d40bd2d31802d10172cf20d2cd09b00000511b02a0250d31ef06b19f05819d05719b0560f82c00f506d0f7095,
0x117b1161790e11810300004ca02a0d506e1120ae0101580271572260ad0ec15b0c935f1ad2b525735d0ce20b23620908838126337f1b422d2c124d00d22b05e24a14724900b24614524401c3c30183190203c02713bf00e3bc1c33ba02915d00c0b30120b106c06a0044a905500904620108506f01106901f,
0x12d526002905337b0d02d11020004a80d422622a2050af0272c20020f30be0f104e0f92132ee08c0480090f70950f506d0fb0164ed02104b0380471580001a222239824824524c04c0e500802514f0270cf2cd1ec37716d1810300d70060290354cb04a4a901900704500020002a2230b302b17f09217d0af,
0x10b106c15d00c0b301206901f4a901931103a0070452230b322702400904620102e06f0110d70060290350d506e31501b3550392ab0151c600127200f27004b26f00326b00026600a06d0074cb0680fb0164ed02104b0380000051a202a39824824711b2c31db0ce0050d30bd17f0870d10700d70064cb02a,
0x13c510022e0c824f10931c0342f82163c702d20a1ad2510330d31ef35e2272fa05002400815a02720c14c0272c21591122b607d0ae0101572240ad0eb3572512ad1a72040432031860f60020f50c20f301e0f10442f20252f11590f90692f601d04c0e524d00d22b05e24401c3c30183190203ba02906a004,
0x12482510f72261a32c402b17d0cb17b09f1790ca17f08737b0d03760cf0260080250632cd0970d506e1810300d70060290530002054ca22622302a16e0050d309b0d10bc0cf09a0000d60d42cd09701311d02211f18d11718a11318900011a1141183110962112d62610d000522c0fa0cf0ee31a1c62d81b7,
0x112e00002b0d52050f704d0052c50100af0de0ad0770b106c1560930b30120004a80082052090040e60050d10ef0d30170cf02c0d517c2d91052d00492000bf22e1a02cd1b002a16e2ee0653a415e22205104600939812004d0791a108a0d70064cb02a04b03804905402905339d03e2f207e00024c205245,
0x113e0af07d36114d2b714c20d0502fb03325002d3c603431d03d11201311b08411703c31e16131902006a0040692773c91492531c12fc0f320e1832da1b811903b11502806f01115d00c0b301223109431501b11d0220b106c1c600127404027200f26f00326b00011f03206d00700907a4a90762270d12d0,
0x100d24900b3c60343c30183bf00e06a00406908e1c600127200f26f00326b00006d0070fb01604b1104ed0751a50a231d0c800023006e22e0f63993a63a404c0f811b2c61121580270ae01015b1941571920ad0ba0b106c15d00c0b301235814a2ae2540004a800820500316f0771560270ac01015b195159,
0x13bf00e3ba02906a00424d00d06901f3c311d31109611b2c606f01111d0221c600127200f26f00326b00026600a11f03206d0070f90b00fb01604b1104ed0753a70ff3a51a01a50a211502800031423011822e0f61a339904c1f00020f30f10f11390f51362f30542fa1be2f70a604800904715e25002d24d,
0x11a119d19f0a119d08919b0a00002001a23991210020f905a0f51d50f30e30f111819f0a119d08919b0a004c1f00fb0164ed0751a50a239805f00002b22631423011822322e0f61a32c70020f30f10f11392f30542fa1be04800904715e25002d3c603431d03d1120130f506d11703c24900b24401c319020,
0x10f61a204d2c90040691c506b00e3c51003be00b1c600127004b26b00006d00724f1092480252f80c32f30c200006e04d0f502f00406b00e0691c53be00b3c510024802524f1092f304f2f81380f000206f01131501b1c60010fb01a27004b26b00006d0070002050050f61a204d0f80f20f42c80371a50a2,
0x10f82272ca0b302b09422702422203a23008411a09611903b11502820102e31e10f31001f31501b3550392ab01527404026600a0000052050690b400406b0180691c73c200d3c702d24c01d2510332f701e2fa13a0f22c80f502f06f01131501b1c600127200f26f00326b00006d0070f906900002b205005,
0x101a26b0002d012e0004ca20504d0050d51700371a107819f05819d05719b0560f82cb1a505b4ed0310000d20d52050054ca1a204c2cc0020f70950fb01a0f52a80f32a70f12a60004ca0d20d52050051a204c0f82cb0194a804a0070454ca0b111b02420102e31501b3550392ab0151c51a40000051a23be,
0x103d0260081120130250a511b05e22a09c11703c2f601d24d00d3c301831902011d0221c600127200f26f00311f03202b05a1150282d80ef2d504d00002804d31411806b0d10f91f10020f11180f30e319b14419d0a30f502f3a70ff39d03e2310940f905a06f0112270d11a22c90f72c502a06e31501b0fb,
0x13190203bf00e2d80ef2d504d0f91f10f502f06a00411903b11502820102e06f0112cd0970d00050d51700690b431501b11d0223550392ab0151c600127200f26f00326b00011f03206d0070fb1d14ed0310290350d712f0d30170cf02c0004ca1a320504d0052d11f203325002d2fa09d3c603422e10431d,
0x111f0321a00794ed0314cb02a0250642d81812d101700002804d00511806b0f702a0d32272cd0502fb03320c19f25002d3a40cd3c603422e10431d03d02600811201302b0520250a511b05e22305f22a06139919d3a01431a007920807f0f60020f301e0f104f2f601d2f202524d00d11703c24900b3c3018,
0x137711f1c600126b00006d0071a007917d16617b0e01790914ed1631810300290350fb1872f207e0004ca20504d0050f702a0d32ce03325002d2fa0503c603420c19f31d03d3a40cd11201311703c22e1041a22ca11b0241150283190203bf00e0f907802600831501b11d0221c600127200f26f00326b000,
0x10b431501b3550392ab0151c600126b00026803606d0070f90784ed0750290351a519e39c08a2d00702cf17e0004ca20504d0051a102a1c40d12cf0b111b1ef1c52490240083ba24a0270d01a303e37a0872442692ef0bf2230b32272cd06a00411903b20108506f01139c08a0f907817e02b0690b431501b,
0x11810300d70060290350fb1872f207e0004ca20504d0050f72d00771560270ac01015b19515913e0af07d0b106c15d00c0b30124a901900914e0071af36114d2b714c00000520c0b51c33bd14531309e2472c32251b124900b0240083bf00e02710239912106a00422702420102e06f01111a0b11a31f2069,
0x123008431e16122e0c822b05e2270241c52983c914911a0132531c111303d2fc0f331c03411703c20e0623c702d31902036205c2510332fa05006a00411903b11502806f01115d00c20c0b50d51700690b431501b11d0221c600127404027200f26f00326b00011f03206d0071a00794a90dc50f1114ed163,
0x10450f502f06a00411903b11502820102e06f0110f72d020c0b50d51700690b431501b11d0223550392ab0151c60010fb01a27200f26f00326b00011f03206d0074ed0310290350004ca20504d00512202b17d19917f08717b13f37f0d237b0d00260080251b72d90ee1791140ce0050d12cf0d32ce02b094,
0x104c0f90b700904b0380490540470652f20f12ef0be00004c2452480f30b60332fa09d25002d22e1543c603402600831d03d0250641120133821412d11f211b02417e1d302b05a1a20692260f21a10780f80020f301e0f104f2f601d2f202524d00d11703c24900b1c31a34a90193c30183190203bf00e007,
0x10020230072524a907600907a20320e0d40050d11ea0050942cf1512300842280c622409e31e10f31610e31210c0680040d30170cf02c27404026c03f26803606f11906d09050f0aa2d004911f18d3100f50002052262230280d602b06a11b2d10371a30b01a107819f05819d05719b0561a505b4ed041000,
0x11bf1461a50a20000f619a19c19e3be04939920512301106e00431501b0690b40040e62081314a907600907a0d40050d104d2d410322b0cc3a108d0d30170cf02c24d00d2d00493c32bc11b2d102a16e11d02211511e1c600126b00006d0070d70064cb02a0290530001be0492051c21a322622306a2d216f,
0x12d120f0002042260d50e710522e1f02d813223109420c0b50040e62081314a907600907a0d40050d104d2d410322b0cc3a108d24d00d11903b0d30170cf02c3c30183150142d004902a16e0d700606a2d22270602220514cb1641a20371a108a04d02539d0d62f305424900b1c600126f00326b0001c31a3,
0x10492ee1a32222d40050d30170d10e20cf0592d00490002260d60d417a17802b2d30440f00020f70430f90f22f20252f601d0f502f24d00d24900b3c301806f0113bf00e3150141c60010fb01a26f00326b0000f30e300020422619c06b04d12409611b03a0001141182223111f306e4cb02a02b049029053,
0x11641a203719b1cc2ef04e0f000219d0a30f30f119f0fe0f51361c32501190831a114339d0d62f30543a108d2f70a624d00d24900b3c30183190203bf00e0f90b71c60011a505b0fb01a4ed04126f00326b00000006b2090f604c0492d50f41141f33100293bb01c1c600126600a24508c39905100006b118,
0x10b51150280040e611903b00907a31501402a06e3550392ab0151c600127404026b00026600a4a90764cb02a0290530001a306b2090472052260d51f400802b2d30270d217919717b13f37e08837b08617e1d30250634a90192cd0970070470d50e720512339805f0d70060290352222d422b0cc2270604cb,
0x120b1e706f29f20c0b20b30120080e61560934a90dd50f0aa11f08231403b00020506a0041192091f629106f0da1be11e26c03f50f0aa3160f711f08231402800006a1151f50293110963bb01c11b08424506531e1612ef0bf3c91490f62c725326c22205222f1053a70ff2cd17b2d813223109420102e20c,
0x10b30120070670290482230f50001a33984a811b31006e2d70020f10440f90f22f20250f70790f30e32f601d1a108a19d0a30f502f04c1200fb0164ed02104b03839d03e0001a339806e22624824c2452051f70b704d0690f80b10001c44ca11a1a22d616f4a90190020230002050060040080e82961c21e6,
0x120d1e900502e00308b2091372000bf0f60020f104e2ee08c2f70a60f506d0f90b70f30b604800904d12419d0a339d03e0471582051f724d00d24900b22702424401c3c30183bf00e3150143ba02906a00406901f2ab0153550e41c600104b04c26f00326b00026600a06d0070fb1d14ed0314cb02a15d00c,
0x131d0a93180743140113130a706e2d72ab01527200f26f00326b0002680360d700600706702904839905131103a0004ca2221a34a811b1260050d10ef0d30170cf02c2d91042d01520260080d506e0d70060291550250a40004ca02a22722e37a1250100af17a0b10bb0ad12d2b21ac2ae0712b614e008023,
0x12091f61180131150f706b01411708000501b11318e3180743170da3140113130a711d02226f00326c03f26b00026803611f03200011a20506f1f80050d104d0d30170cf02c2d40a52d00640240080271503760852000460080e820408600501b37a1250d509217e16a22f0fb22a0f822608122513b02b119,
0x126b0000fb0164ed02104b0d92d006439c06011903b00020506e31424c06b2452272010280d61a30d40252d81e84a90dd2091f620c0c720a0f911801331c08e31a0a81151f52001ed06800406b01406f1f800501b11d02227200f27004b26b00006d09050f0aa11f0821170801130c500011a2053151f921d,
0x10330051222f601d4cb04a04c2d94a90dc00020524c2482452510f71fa1bb39c0600460092262c41a209504b0380490542f207e00020524c2482452510f704c2d901e0f20020f70790f11180f502f2f601d1a123c0f91f104c1203990510d000522306324900b3bf00e0d30170cf02c19b23f2cd0971c6001,
0x122f09d22a09c2230c14cb0ad2260f20f80020f71fa2f202524900b3bf00e0f301e0f10440f502f2ab0151c600126b0000fb0164ed0212fb0332f601d04b0d92ef07300020506e31424c06b24525104d2da14017a02b17911b3831691810300002274ca22222b22e17c17e1fb0931570b220d05020807f2fb,
0x100e3ba02906a00406901f24d00d31109611903b1150283c311d3151f906f1f811d0221c60010fb01a04b04c4ed04127200f26f00326b00026600a11f03206d00700011a2050421500260083760850252d82000460080e80070674a905517e1fb17d0fc0051220d506e0d700602903537a12502b05a1a2069,
0x115d00c0b30124a90190070470002042082010e90190070474a804a2050424ca2d61c51a41a306000011a3be39c2272db08919c12319f0fe39808c3a108d0480090471bc19b1cc2ef04e2fb1390f00020f506d0f90b70f30b604d2da0f71fa25002d3c603431d03d11201311703c24900b24401c3190203bf,
0x10d23760cf02600802506322205102b12722b0cc1a20372cd0971810300d70060290531a11431a50a219f0a119d08919b0a00004ca3992260d43a02092dc0050d104d0d30170cf02c2d41032d00490000d62260d422a02b1270100b10bb0af17a0ad20a2ae0712b21ac0080230031a60050b53550e420d1e9,
0x102211f0821170801130c500011a1143152dd0131170801130c511511e1190f631411d06b01820504211d02226f00311f0ac50f0ab1c91481bf24e00011a3c30b812702a0b322b0cc2220511a21212010e92092dc0d50e70d70064cb02a0290530002043992263a017102b17f08817d0cb17b09f1790ca37f,
0x100004706500011a2ee04c2452de0100af07d0b112c0ad0ec2b71012b51ae00802300502e00308b2000c420c0c720a0f91180960b301231c08e31a0a831001f4a901906800400704706f0113152dd2050421151f53550392ab01527200f27004b26b00026600a06d00700011a06a06f0f61180132051f911d,
0x12f601d0f502f24d00d24900b06f0113bf00e31501406a06f3c30b82050421c60010fb01a26b00000011a0f804d2df0e92090832000c431902006a06f20504211809626f0031150f400011a3110ea1712272db39d0d63a108d39808c24d00d24900b3bf00e04800906a06f3c30b82050421c600104b04c26b,
0x10bf0b30120f60020f104e4a901911703c1150280f506d2ee2de0f30b600704724d00d24900b24401c3190203bf00e3150143ba02904d2df3110ea06a06f3c30b820504211d0223550392ab0151c60010fb01a04b04c27200f26f00326b00026600a11f03200011a0f805d0020f70430f301e0f10442f2025,
0x104c06b24d00d24401c3ba02919f05819d05719b0560f805d3110ea06a06f3c30b82050421c600126600a4ed0314cb02a02915500011a22e17210120c2192b607d2fa1bc25002d0ae0100460090ad0ba3c60340b112a0490a62ae07131d03d2b314b2f613700802311201300502e2080e900308b11918b200,
0x10c10ce0052f601d2ef0730d11cb02b05a04c06b24d00d24401c3ba02919f05819d05719b05617922d0f805d3110ea06a06f3c30b81c600126600a0d51160d30e04ed0310d70064cb16237f19818123037a13f37922e00011a17b2e01fb17f08617d0fc22a09c2230c137a1252f601d2ef07322612402b05a,
0x111303d31c0343c702d25103311703c1150282fa09d04c06b31902031501419f05819d05719b05615707700907122e1720f805d06a06f20504211d0221c600127200f26f00326b00011f0324ed0314cb04a15d00c4a92872b712d2af0ba0b32090b12082ac0eb00011a0ad2e11b502611a2d513022a09c223,
0x101911703c11502822612402b05a2fa09d04c06b00704731902031501419f05819d05719b0560ad2e122e1720f805d3110ea06a06f20504211d0222ab0151c600127200f27004b26f00326b00011f0324ed0310290354cb16238023418123337e19937b0fc00011a17d2e22580021e420c0c7209083118013,
0x10143ba02917d2e217b2e022e1720f805d3110ea06a06f3c30b820504211d0221c60014ed04127200f26f00326b00026600a11f03200011a02612b2b416c0ae01020a0f90b106c31a1c60090463c510020908320118b24f1091180132f821711303d22c26431c0340260083c702d0b30120250a42510334a9,
0x14cb0b90050d104d0d30170cf02c2d41b52d015237f19a0260082090830250a411801337b08611303d17e02b31c03417911b3c702d22a09c2230c10d506e1810300d70060290352510332f601d2ef07322612411703c11502802b05a2fa09d4cb0ad04c06b24d00d24401c19f05819d05719b056319020315,
0x100204b0d904d0730fb1840f50f00f30be0f104e00024524b20924c2060f82ef2e406b19f05819d05719b0564ed16304d0730fb1842ee0c10002232450f91fc05d11b0680f90ad4ca0060000d709805d11b0680f90ad4ca03500002917302611b29750f0ab1c91a53be1460001bf2e305d11b0680f90ad000,
0x100326c03f26b00026803626600a06d0070d728e0d50924cb04a0b30124a90192d015200704720508700002a17f02722737a2e606039d0d61a22a30f00020480090f30b60f506d0fb0164ed0214cb28804b0380d712f2d00700002270d124524824c0f80460f604c2e50090490a604726a2f61372f52150f6,
0x10d22ad2532b314b37e08800802320222f2080e900308b37825b2000b30f91fc24a14724900b22409e24401c2221f33c01c43bf10d31210c3ba10a31001f11511e06800406b0141190f600501b06f0a92cf17e31402431c0fb0d00050d30170cf02c1bf2e311a02622e1252ab0151c60010fb01a27200f26f,
0x105b04b04c26c03f26b00026600a06d0070f70c000022720520106e0f82ee2e80020f31350f104f0f502f0fb0164ed0212f515c2f202504b03800006e24b2480f80f604d2e70020f31350f12140f502f2f515c04c2e50470650f70c02ef2e42071aa24d00d2b01793c31600ae01031805e0ad0eb0b112a22a,
0x106b01400501b20408631402400706737a2e611a0262ab0151c60010fb01a04b04c26b00026600a06d0074a905500002a17f0272272e90371a30601a108a19f0a119d08919b0a039d0d639808c04800904d2e704706524a14724900b24401c3c01c43bf10d3ba10a06800406b01431402411a0421c60011a5,
0x127200f26f00326c03f06d0070d70064cb16215d00c0b30124a90190070471811963760850000d417f02706e0d02042012ea1bb04600939c0600490541a20952f207e0f60020f50f00f30be0f104e04d0732ee2e80f91fc24900b24401c3bf10d3ba10a06800406f10b3100f52221503760852000460080e8,
0x11c60010fb01a26f00326b00026600a06d0074a905500002a17f0272eb0050cf0ee0d31802d82662d225f38323837d23220d1012071aa22e0c82280c62b607d2b017931c08e31610e0ae0100680040b10bb0ad0ba06b0202ae07131805e00802322a0d237e0880031a600511f1790ca11a0262080e93550e4,
0x126b00026600a06d0074cb02a0290480000062221a220006e1fd0020f301e0f70430f104f0f90690f502f2f601d2f202504c0e524d00d24900b24401c3c30183bf00e3ba02906a00439912106901f1a312631103a2230b32012ea0d107006f01120508737b0d02d11020d50923150812272e94cb0b911a026,
0x101106e1fd0090461a312611a0262ab01526b0004cb02a4a901902904800704500017f0252222002ec0e80051222040430f60020f301e0f104f0f90690f502f2f601d2f202504c0e524d00d24900b24401c3c30183bf00e3ba02906a00406901f31103a00904611a0263991212ab0151c60010fb01a26f003,
0x11da0fb0164ed0212f601d2f202504b03800000906e24824c0f804d2f00b704d0690001a20f92ef0050d712f0d30170cf02c0000d40d02d12ee0050d104d0d30170cf02c2d40a52d006422a0f82260813180743140110d709811a02626f00326b0000000d402506f2ed08637a0a42050e822608100501b314,
0x13c30183bf00e3150143ba02906a0040080230f92ef06901f00502e00308b1a312631103a2002ec22306306f2ed2cd0970240080d50920070670272eb0d70980291734cb0b911a0263550392ab0151c60010fb01a04b04c26f00326b00026600a06d0074a905500002a17f1fe0020f301e0f104f0f502f0f7,
0x122702424401c3c30183bf00e3150143ba02906a00406901f31103a11a05d0f70951c60010fb01a04b04c26f00326b00026600a06d00700006e0f804c1a22222f11712051233a108d0480090470652ef04e19f0a119d08919b0a00f00020f70950f506d3980e50f30b604d2f024d00d24900b22702424401c,
0x126600a06d0074cb02a02904839905100022206e1a31ff00802514f0270cf2cd0970d506e3772f217f1fe0d70980291734cb0b900002a2232f302b18119617d0cb17b09f1790ca00017e3772f21712051233a108d0480090470652ef04e19f0a119d08919b0a00f00023980e50f506d0f30b624d00d24900b,
0x124d00d24900b24401c3c30183bf00e3ba02906a00406901f0f502f04c2f131103a1a31ff11a05d1c60010fb01a26f00326b00026600a06d00700022206e0f82f41f724d00d24900b22702424401c3c30183bf00e3150143ba02906a00420404706901f00601931103a4a812611a0261c600126f00326b000,
0x116a22f0fb22a0f822608122513b31d0a93180743140113130a706e2002232f317f1fe4cb0b911a02627200f26f00326b00026803600002a07b0371a107819f05819d05719b0560f82f41a31ff1a505b4ed0314cb02a02904800022206e2001fd0070452010c00f60020f301e0f104f2f601d2f20252ef073,
0x10f72f82ee0d11ea2d00490d50e72280c622702431610e31510d06800406b00e3be00b22220106f09902a07b02917311a0261c600126c03f26b00006d0072480252f304300004d0f72042f705a02a07b04c0b70000f92f61b022220102a07b0002cd2f509906e20000022220111902a07b11a02600006f099,
0x101d2510332f701e2fa13a0f20020f502f0f12f90f72f80f92f606f0991c60010fb01a27200f26f00306d00700004d17400406b00e0691c23be00b3bd14506f0991c600126b00026803606d0072480252471592f304f2f018500004d0f12f912200402300316f0070672042f74cb0b90091da4a90dc00004d,
0x10d709811a02627404027200f27004b26c03f2680360000692fa1f41a22cc0460090d30170040e64a90762040e70492d52d004900907a2081eb0d412722b05e22702431902031501404d17406f09902a07b0d70984cb0b911a02604b04c26f00326b0000000f606b12800406b0180691c73c200d3c702d24c,
0x106f09906d00700006a07c0100af20c0ad20b2b925a36205c0020230050b515d00c0b30120070450b106c20f13420d1324a907620117c00907a0d40050d30ed0d117f0cf17d2db1572d91052d71532d31b22cf15123008422e0c822c0fa2280c622409e31e10f31c08e31a0a831610e31210c2cd2f502a07b,
0x14ed0751a519e39c0a300019d30007c06b1280f71cd4ed0751a523e39a23d00019b2ff05e3192fd11a02600022b20300b3bf2fc1c60010002492fe0243152fb11a02600022717507c06b1280000f620202006a07c26f0030003192fd00e06a07c26b0000003bf2fc01406a07c26b0000003152fb0040692fa,
0x12042050f62020002f23040e70d420422717500020420512722b20322717502a07b0d70980000d42041eb22b20306f09902a07b0d709811a0260002083030371a11d019f30119d30019b2ff0f620204d1741a505b4ed0410001a230207c06b1280f71cf4ed0751a52443a00fe00019f30107c06b1280f71ce,
0x100904930604730504d17404b04c0003070542f23042492fe0000493061f42042050d42042083031a230222717506a07c00004730507e
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW_sound F_4 c_K_4 12 c_P_4 (by decide +kernel)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_4 rows_4 (by decide) unsat_4

def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 4 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x10001e00001df0000000000001de16a1dd1130000000000000001dc0000001691681120d40001db07e0d30940ae1da0000ad1671d91d80001d71d61d50000000000000001d41661111d31651640931d20001631620001101610511d109206b0910001d010f16015f01e01802900302200e01000500d00c024,
0x108011f11e11d1f01ef00011c17204511b0d80001ee00000000007f1ed1ec00000000000017111a00011905b1eb0b11ea1e90441e81700000000000000000001e71e600000016f1e516e16d1180b01171e40d70d60af02a0970521e316c1160d511505a0960950001140001e21e116b000000000000000000,
0x10002022012000000de0001760461ff1251fe1fd1fc0000000001fb0000000000000000000000001fa0dd0000dc0000000000001f90001750360001f80001f70000000000000001f60000db0000000000001f50000da03a1241740000001f40531f30000d902e1230811f205d05c1731f112200012106c120,
0x10e521512a17e0002140e421312921200000000000021100000000000000000021000017d0e30e212800000020f20e20d20c0000b412717c20b06e00017b0e10b317a0e005f00017906d08205e0b200020a2092080000000000000001260000000002072060000001782050000000df000204000177203000,
0x112e02f0b91852251840000000000b808408301f22418322312d06f0980eb2220ea0e900022100000022000000000000000000000000000000021f18200021e00000000021d18118000021c21b21a0000000000000000002190000000b70e812c2180000000000000b60e717f2172160000000e60b512b000,
0x113118e2330850542320000bb00018d2310001300ee23000000000000022f00018c06000022e22d22c00000000000022b0ed00022a0000000002290000000ba00000000000000000000000022802018b00018a0000000ec18918800018700000000000000000000000022702b18622600000000000012f000,
0x100024108708600009b19700000024019603b09a1950bc0f000023f23e00009913307100000000007005503000000000019423d19300000000000000000000000000000000023c19223b00000000013200000000019100023a2392380000000ef00000000000000019023718f000236061000235000234000,
0x100000000000000024f24e0000000000be24d00013d13c24c1a013b19f06213a19e0f30bd00013913819d09d19c09c13724b00024a0250f20002490002481361350f100000000000000024700000000000000000000000024619b00000000024513424419a199243000198000000000000000000242000000,
0x11a600000002c06409f00000000000025d00025c0f825b00000000003c00000003704914100000000002725a00002601a1400000000630002590480000000000470560f70002582572560f61a50f51a413f0000000000002550000002542530000000000000f41a300025200009e2510001a208825013e1a1,
0x10130001aa03106526f26e00000000000026d00000000026c26b00000026a2690002682670000000001a90000000002660002650000000000001a80002640000000002630000000000000000002620720002610bf0000000000fa04a26000025f0000000000000f900000025e0000001420a01a7000000000,
0x12790000000000001021470760750740a408b0c70c60c51010c42782771ac00000000000000003503402304c1460670c31000ff0000000000000000c20a30fe0c10fd2762751452740662730730002721440a21430a103301903227104b03803f0fc0fb0c01ab03e27003d08a01700f021089000057008006,
0x100000000000000010500000000000000000000000000000000000000000008d14b2850cb1b128400000007a0ca08c07907800000000014a0001b00000000c90a60680000002831af0c810407700000000000000000000004d0a528228128027f1ae1031491481ad00000027e27d00027c27b00027a000000,
0x1000000000000288000000000000000000000000000000000000287000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000286000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000028d00000000000000000000000000000000000000000000000000000000000000000014c28c28b00000000000000000000000000000000000000000000000000000000000028a289000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x106440b1a70002690000fa50e06440b26206d25800026600604d50e2700001c91b104d50e04a00011f00804d50e06440b1a726825900006d01026940426120a23a4072630060302240994092664a803102805624c25040b1a84ca01804a08926c25c4ec03206c0fa40d26e3ff26b40326840126500050f04d,
0x111727a11527911d14411b0654ca01811f04a06d03750f03e1c912d3bc0b73bb0ea0004ed1bd1b20fa50e06440b26d06d2600002740110fa50e06440b26c06d25e0002720cb04d50e06440b26a00027104e04d50e06440b26700026f00904d50e06440b1a800026d0a604d50e06440b26400026b00304d50e,
0x10101c727411d1441c527311b0654ca0180004ed03f00211505b11307731202606e00406b0360690461bd1b226b00326900026600611927d11727b11d14411b0654ca01811f04a06d03750f03e1c92263be12e3bb0970004ed1bf28d05231403b11200206e00406b02506904626b00326900026600611927c,
0x10a41c32811c12801bf27f1bd27e11c0c74ed03f1c91b150f04d0001c600103f4ec0bf0001a505703f4ec1aa0000fb04103f4ec03d00004b04005c11600231202611507811307706e00406904606b02b3bb06e3c20eb1c015e1c32721190724a80311bf28d1bd1b226f0092690002660061c91b111f00806d,
0x10902ad2320ac00f0080230b10fd0af0fc0b30050070120031303592030004a82032050041571b302815b20915920815720700015c36214c01d1a31011a11461a50574ed03f00004c19c19e19a0f90421011a201d0f80211a50570fb0414ed03f1a11430f70a100004c0f20f419c19e0f019a4a928e15e1c5,
0x10492552530dd24e1f924c1742480d92460d804d08c31f07131a25d3181a531403b31202606e04c1c600127401127104e26f00926b00326900050f0320fb1aa04b03d4ed26f1a522100011d3a71051600ae00f2af2350ad1ae0080231571b30b10a20b300500701200318c3572020004a820320500415928f,
0x11d50ad1d40000b22b802700f0b11d30af2820ad1ae2b523b00802300318c35717615a02815928f1571b300519336214c20416d2020ae20f11b20a17015d0070b30050070120f60210f90424a928e19f2150f504419d21a19b2190f31e70f116f2f213a39a1382f01372fd1a42f82513a013d2f61a004600c,
0x111c1a30473ba3bc1be1c02522901222251841c407931202611a00226900011f0081190c911708b1150781130771bd0b700011c3bc1be1c01c206f0cc00c0490f50471372530dd2460d804d08c31f07131202606e04c1c600127401126900050f03204b03d4ed03c0fb1ef0002fd2f011d03800f0b11d60af,
0x111f1f43141f331111d00006e11501a00406b01906905526900026600606d03750f0fb11f1f231217231111c00006e11301c00211b04511711e11511d11311c11907f31e0be31004706a00406f0cc1c322c0690463c905f2310e927401126600611f00806d0101c60c74ed08904b2573a71a400020f2fd200,
0x10fc0ad2750b30050004a800815707a02300522f00322e0000060082aa35420101502815b2011592001571ff00015c35501400f0b11cf0af10e0ad15f0000b22ab01300406b06306905526f00926600606d03750f0fb11f1f83181f631111e00006e11701b00406b04806905526b00326600606d03750f0fb,
0x10d50220d30660d700e4cb0881810b337a06d0004a815b0af17e17b29200d0cf1040d504b0d30c20d10fe0d700e4cb08818117a37805e0004a80af17e17929101717f21317d21217b12817921100020f1803841b400f0ad1610b10a20af0c00b30052b123635a2040004a800820600315914d00f0b10fd0af,
0x117a0d20d408d00d0d11d80cf1d70000d60d20d42cd07b00b02b0c80270700250542cd16600002822337617c0d30a71670d200d2d00860d10a502a00b0cf10402719802506f0d503337e0e137708117c01717b2921792911810160d700e4cb0560290850004a815b0af22322a22617e1b500d0d12850cf104,
0x11a10290201a201d04800c0020231a10a319f08a19d0c619b0c54cb0311a50bf4ed08904b13904702400518f00912f0070ed3590de2ef1142b31632b01622ab10e00024604c4a820024520224820624c20a15b0af0f714e00d0d10a50cf06702a00b0270702cd07b0d700e02902002506f0004ca223376178,
0x14a90300070ed00020020e0581f13120262031832690001c20c90001193bc06f1b70210fb1e20f71140f50590002000f00f80f22ef1b603a02a0342cf07d0d408d0d30a717d0e117b06d17905e37f0e237b17b3790b237706c17e1b522b21c2270b62250b522212a2090ee20513039b0f239809b39d13c3a1,
0x100104b04026f00926b0032690004ed0184cb03115d0070b30050f10510004a820006b24520220620a0031a32f02930210f31170f50432f313b2f708724d01f24902a3c302b3bf0361c60010fb04126f00926b00300006b0f00f80f604908e02300912f0031920051932ab0132b802736214c15d0070b3005,
0x10d62252270d402514f0942ee0240f002104600c0f91010fb04104b0404ed03f0002451a30f20f40480f604c2940950f21b62ee02404600c04908e0f714e0ae00f0ad1102b51310b10c135e12515a02815707a15914d0f910104d06100902f24d01f24902a24702e3c302b3bf0363bd02520e0582b80271c6,
0x10d200d0cf2960d129502600b02514f1810160d700e0290204cb0310004a82022080af22522722b02a0d41b80e217e10437e1992d51120004a82080af22b0d40270cf29601717f0b217d17917b0ff1790fe1810163781942cf0930004ca20222502a0270d129500d0cf0d30d30d20d10932d023f2ce23d000,
0x10bd15707a15914d04c2940490bc0f70ae0f50290f309600902f24d01f24902a24702e3c302b3bf0363bd0251810162f029320e0582b80271c600126f00926b0032690000fb2784ed0184cb03115d0070b30050004a820006b24520220620820a0031a32970b217e01737819417d14517b0661790c22cf0d2,
0x11810b337a06d0fb05a2f61ea0000f917b22b2980ca04c04202a03419f07519d07419b07317e0171810164ed03f17d03317b02217904b4cb2710000f90d515001717f03417d03317b02217904b0d41b80ae00f0ad11022616e2240d602b0ca22a0b02b51310f80210b10c135e1250f10af15a0282f609d2f2,
0x126f00926600611f00806d01019f07519d07419b0730d50220d30664ed0180d700e4cb05622b19722523e02913222306f38412837f1273790df37705d0000f917b0252991122d41990ce00d02600b0d10ff02b0ca04c04219f07519d07419b0730d50220d30664ed03c0d700e0290204cb08802519737f127,
0x10b337a06d37705d0000f917b29a12c1c20c920111f11800231106211b07911708b11507811307706e0040690f93c905f11d0382530f62fc1ee1c106e06b02b1c51891bf1881bd1872301343ba0823c201f2da16a24409c24c09d0ce00d0d10ff2f70b02f10d602b0982ef1152cd07b04c0421c6001274011,
0x11891bf1881bd1872ce0ad3a60e92fa1ed2ef1153c201f0ce00d23024722e24622307024c09d0d10ff02600b2f70b002b0ca1a201d02529922b2982cd07b04c0421c60011a50572720cb26f00911f00806d0101a114619f07519d07419b0730d50220d30664ed0180d700e0290204cb088384128382210181,
0x131906306a00406f10626f00911f00806d0100001bc1be1c01c422b11c0681181b900211f00811b07911708b1150781130770001bc1be1c01c411c11806f1060021191b711b07911708b1150781130773bd0b806e00424719e0690f81c106e2f01e33c70ec3ba0822240ef11d10525113e24409c06b02b1c5,
0x10324ed0184cb05602913200022206a11806e06802f0080153550142ab0132b802720e12420007f31e04931005515d0070b300500701206800406f1ba2740112660064a907206d03750f03e1c90830003bb06a11915111f31106220012c2660061c20c90003bb11906f1ba03511a00211701b11501a11301c,
0x101c11d04c06f29b1c518222316b2ef19c04c04224401e19f07519d07419b0731c60014ed03f26900011f04a50f03e1c90831c106e1bf0971bd0ea0000f91183bb1bb10611d08c00004d1181bc1be1c01c406f29b06b31005511a00206800411d04c11701b11501a11301c1c600126600611f00806d01050f,
0x109d24d01f2f70b03c302b22b1b91c11481bf1471bd1ac04c04206a0041c51ad19f07519d07419b07306904611a00211d04c3bb1bb11701b11501a11301c1c60014ed03f26f00926600611f00806d01050f04d0000f911806e29c0612f10d624702e22502d3bd02531301911a00206a06811701b11501a113,
0x126b00326900026600606d0100000f93101bd05820f1fe31f0712012223bb1ba2740111c20c900011906f06912022211511a00211d08c2ee09c11305211705c11505b04c04224508219f07519d07419b07331403b31202631106206e29c3bb1bb1c60014ed03f26b00326900026600611f0080000f91181bc,
0x120b0db24d01f2091f72070da24902a24702e2030802b802724401e31b09f3c302b3190633170f73bf0363bd0253130190b30050070ed20e05802b0ca04c0423ba04706a0044a907220111f1a201d1a114619f07519d07419b07306905506f0691181bc0d51501c60011a50574ed03f27104e26f00926d0a6,
0x120517320308031504831301906a00406904931f12420f02f0080153550142ab0132b802715d0070b30050070124a907220007f3101bd06f0691181bc27401126b00326900006d0100000f902c00f0b11640ad0900af1b82b32372ad0ba22a0b022616e2240d60040232f609d2f20bd2f006100902f003297,
0x126600606d01015d0070070124a91a92b41100b31d02ac0902ab15f0001190ad1be00f0ad0500b10910af06a2ae0602ac08420517320308031504831301906a00406904931f12420f02f2b80270b300527401126b00326900006d01006f2844a90720001190090a800f0ad0500b10910af06a2ae0602ac084,
0x126b00326900026600606d0104a907200011904d1c002815b0c10090a81590a21570fd15d0074a91a90b31d22b21640001190b11bf12515a02835f13115914d0020230050ba20b0db2070da20308031b09f3170f731301906a00406905531107f15707a2010150090a806f06935501427104e26d0a6269000,
0x100926d0a626b00326900026600606d0104a907204b03d4ed03c0fb1160f50290f30960001192f11520210f10af0f70ae0f50290f30962f20bd2f006124902a24702e2030803bf0363bd02531301906a00406905531107f2010153550142ab01315d0070b30050070120090a80f902c06f0691c60010fb041,
0x109404600c0f00210490bc0f714e20b0db24d01f2070da24902a24702e20308024401e31b09f3c302b3170f73bf0363bd0253130193ba04706a00406905531107f15a0282010151590c03550142ab0130ae00f15707a15d0070b300500701204d1c00b11bf0ad1be0090a80f902c06f0691c600127104e26f,
0x109f3c302b3170f73bf0363bd0253130193ba04706a00406905531107f15a0282010151590c03550142ab0130f10510ae00f15707a15d0070b30050070122f115204d1c00b11bf0ad1be0090a80f902c06f0691c600104b04027104e26f00926d0a626b00326900026600606d0104a907200011900a0242ef,
0x102a0342d11680d408d0d30a717d0e137f0e22090ee20513037706c00202317b20b2010153550142ab0134cb05615d0074a903002908500518f37d20d0b31d10000060082232262b12b235817f1782061530950f21b62ee02404600c04908e0f714e20b0db24d01f2070da24902a24702e20308024401e31b,
0x102a00b17b12702709a37e17c37a1260d30a720823820423317d20c00402337c20e02506f00318e20615317905e37706c35c20635b1773590de3790b217e1b515a0282010153550141590c01570fc4cb05615d0074a90300290990070532b31632b01622ae1602ab10e00020200822322422622a0af1c1086,
0x102908500705335b1773590de0000f62020081c21a02232260ae15b1c200a1180760d504b4cb0884a903000705318117a17f0b237805e0000f62021c21a01790cd01717d0330d407617f15311900a1810164cb0564a90300290850000f60060081c21a02232263582b12b220617a17829d07d2ce03a0d408d,
0x117d0e137706c37f0e217e07602902011900a4cb0310000f64a82001c21a022317820817a0d41c300a1180760d50224cb0881810b317f17b37a06d0000f64a81c21a020417b29e0220d407617a29d17f15320718e0020230050ba2b30922b01612ac0900ac00f1790cd11900a0b10c14cb0560b30054a9030,
0x10b62250b522206811701b11501a11301c0680041a201d06f0cc1790cd1a10e41c312c18101611915115707a2010153550142ab01326f0094cb03111f04a06d03750f03e15d0070b30054a90300070531c90831c106e1bf0971a50e50003bc0f619a19c19e11c3bb39a06a3993c320239c00829f08d0d30a7,
0x10d700e4cb0560b30050290850000f64a80091c22052311a017822617a1c403417e01702b28317d0331810160004ca00917817a0d508f03417e01702b03a17d0332cf07d0d41c317b29e2090ee20518d0020230050ba2b30922af0502ac0900ac00f0b10a215802815b1c20af1c122b03511a00231909e227,
0x112f20f02f00829f1191512ab0132b80272740114cb03111f04a06d03750f03e0b30054a90300070531c90831c106e1bf0971a50e50003bc0f619a19c19e11c3bb39a06a3993c33c920239c2a000d0d10a50cf0670d30c802a00b0250f017d20a02709a3850e337a12617e07620f02f0d508f1190a82b8027,
0x111301c26f0090d50220d306611f04a06d03750f03e0d700e0290201c92273790df37705d00011c06a3c34ca17b06e10707617f1780d502237705d17a1c42270b61a201d1790cd1a112b2040602300452af05011a00231e0490ac00f11701b11501a11301c0680040b10910af06a06f0cc1c322b2ac084200,
0x116717c0a70d208d0290850002234ca17a2260d41783761c500211b1021191b71c20cc11708b11507811307711f04a50f03e1c90831c106e1bf0971bd0ea0003bc11c3bb06f1541dc0d000d2d41330cf06702a00b02707002505422b03522206831909e11a00206800417905e11900a2cd07b11701b11501a,
0x106104b13924719d0070531c90831a50e519d12919b17d2fc0442f81192f60432f10290003bc0f60f519e11c3bb04939a06a3992022a100d0d30c80d10a50cf06702a00b0250f002709a37a1263850e317e01717d0813761c51810160d700e0290850002232314ca17a2260d420520e17810808602a1452d1,
0x102a23004522d0dc11a00224813c39c2a011701b11501a11301c22206831e04931b1a617b1070d700e0290200680043c818b3c40b93c201f06f1541191513550142ab0132b80270f904227401127104e26b0031c60c74cb03111f04a06d03750f03e4ed08915d0070b30054a90302520f524e0f324c08704d,
0x108d0d30a70002234ca02817a0d417c1783762a21122d41330ce00d02a00b0d30c20d10fe0d700e02924302506f3770b100022322a4ca0d40261791550862d10d302a00b0ce00d02724502506f0d30c20d10fe38020f3770b117810820f02f0080152042172000e40d514b1a001d1a30e72270393151403be,
0x10b30050070120000f62231c222a2312034ca1a017a2244a82a400d0d30c80d10a50cf06702a00b0250f03850e320f02f00801520006c3762a217915517d1790270bb3780e017e07611900a3550142ab0132b80270d700e15d0070b30050070120290990000f62231c222a2312034ca1a017a2244a80d42a3,
0x10703770b12cd07b0261550d30c217810917f1420d50a04a82a40d700e0002231c222a2312034ca1a00f617a22415603a02a1452cf0d20d208d37708117c0171810160002234ca17a2240d417e17810905820f1132010152db0f102a03417e01700908f17d03317904b0d42a33550142ab01318101615d007,
0x100231e04931909e3c201f1a117e11701b11501a11301c2220680680041c31832022a124c08739b0f206f15439809b06b08e3bd0b83ba08204800c11900a0f904227401126f00911f00806d0101c60c719f0c419d10019b0c31a50bf4ed08904b1390470242f60432ef05900004c0f02460f60f511c2452a5,
0x101315707a15d0070b30054a903015b1c21790cd0af1c10070530092a62031561810160000f64ca22317a22422a1a01c22262312a70502ae0600ac00f0b10910af06a2051c41790cd0b30054a90302ac0840070530000f617a1a01c22262312020092a610717a1562250b54cb06523004522b0351a201d11a,
0x12233a11800690463bb01e1a201d11900a27401126b00326600611f00806d0101c60c750f0321a50bf4ed08904b19b00004c1bc0f62f219a19c19e11c2444ca22317a22422a1a015703417e01702b03a17d0332cf07d0d41c32090ee0020230050ba2b30922ac0900ac00f0b10a22010153550141580282ab,
0x10153550142ab01315d0070b300500701220b18120512b2000e44a91433a321e39d0e73980b40002231a122622c1a32a805f2530f43c80be3a70e831f0452312a71c310222703911a00231504811701b11501a11301c06a00406f1061bf12e1c10eb3bf1853c318a24913a24d13d04600c0491363980b41c5,
0x12f00512ef0940000f60f104c04706b2aa00b02b0860270ef2d10d32ce0ad0250540ce00d2cd07b0d528a0d32880d12860d700e0290990f916b2ef0940000f12234ca2242261a22a91182f90f30f008e24f0b93c51410f902c1c600127104e0000f606b04915800f0b110f0ad0500af1652ae0602b4191008,
0x122206b19d21819f21d11a0021bd0b711711e11511d11311c39f24d3a31a224f0b924b18611d04c3c514131b09f3190633c125b3150483bd02531301906f0623100473bb01e1191521c600127104e26f00926d0a626b00326900026600611f00819b1ab50f0324ed08904b19b2450242f81182f41e52f30af,
0x12aa04600c1191521c60012720cb26b00311f00806d01004b03d4ed03c2fb1eb2f716f2f30af0fb1162f00510000f60480f104c2ab0930d000d2ce03a0cf06702a00b02709a17905e02506f0d50220d306637a06d3790df37705d17a1570d700e1a12a80290991a22a922d0dc22b0354cb06522703922502d,
0x103619a1af3c905f3be02a3bd0b83ba0822530f62480bd24719e24409c04c2ab1c600127401126b00306d0102fc0d72f30af2f00512ef0940000f60480f107c2252261231c407911a00211d0d911305231403b11708b11507806e0040690f81bf2281c10eb3bf1853c70ec3c318a24913a25125324d1a006b,
0x126900006d01024606124409c2fc11a2f10962ef09500004d0680f32ad0210f902c0fb0410f507e0f31ec0000f60f02fa2ac12022218231106211a0021c410611906926600611708b11507811307711f04a50f03e1c90831c106e1bf0971bd0ea00004d11c3bb06f1c615411d10506e0043a621f0690f906b,
0x13993c306e2ae1550270bb37805e0002234ca22422a0d417910b00406b02506f1c63bc02e3ba08224606124409c11d0382f10292ef0592fc0440f40210f32ad0690f83c70ec25113e2fa2ac0f902c1c60010fb0412720cb26900006d0100000f60f004d10a00406f1c606b0253bc02e3ba08211d0381c6001,
0x117e1091a001d17910b17b1070d728c0d514b1a30e602909923004522b0354cb06522502d22206831e04931909e31313f11a00206800411900a11701b11501a11301c11d0380f904227401126f00926900004d14911f04a06d03750f03e1c912d1a50e519d12919b17d2fc0442f10290000f519e06a3bd39b,
0x125f31403b31202611906911d0381c60012720cb26b00326900011f00804b03d4ed03c2fc0440fb05a2f60432f102900004c2fb0f506f0ce00d0d30c80d10a50cf06702a00b0250f03850e320f02f0080153550142ab0132b80270270bb17d08115d0070b30050070123780e03761782022162000e44a9143,
0x119f0c404800c04d13e0470242500ec2460b824401e3c60f83ba0460680041c60012720cb26600606d03750f03e04b03d4ed03c1c912d2fa07e0fb05a2f60432f10292ef0590000f506a06e3bd2af00c04925404713725122a2460b83c72293bc18422f1fa2241221c407911a00211305211705c11505b31d,
0x100926600611f00806d01019d10019b0c31a50bf04b03d4ed03c2fc0442f81190fb05a2f60432f10292ef0590000f506a06e0cf06c17e1093761c517910b0002234ca20017a22a2242260d415a1403be02a1c600126b00324813c39c0b622612300006911b0491a331515901f3c32ae39a19d39809b24c087,
0x115a22b03522703931b1a617b10731909e3151592250b53c40b93c201f1a201d39b0f224e0f324c0872030d52010d420a1701a10a319f0c404800c0290200f62a504d0610470244cb06522206824702e24401e3ba04611a0020680040f10513bd2af11900a11701b11501a11301c11d0381c600127104e26f,
0x106a0cf02a03417e01718101606f0ce04d10c11900a11d03826900011f00817d03317b02217904b4cb0314a90300070532fc0442fa07e2f10292cf07d0000f52020d51c708a0f610a19e1490f11af19b0c34ed03c0fb05a2f60430000f504d10c00b02b03a02505402719a2d61df2cf07d2cd0ac22d0dc0d4,
0x102b3190633150483130190d700e0290200d51c706a0cf06f0ce11900a11d0381c600126f00926b00326900026600611f00804d14919f08a4cb03104b03d4ed03c4a90300070ed2fc0442fa07e0fb05a2f60432030d52f10292010d42ef0590000f50f715b02d11a00231301922403a11701b11501a11301c,
0x100e0290204cb0881810b337a06d3790df2fc0442fa07e0fb05a2f60432f10292ef0590000f50d417b2b00930d000d2ce03a0cf06702a00b02709a02506f0d306637a06d37705d17a15a17910b22206b3100473bb01e24502422b03522703922502d04600c11a00204908711701b11501a11301c24d01f3c3,
0x10d42b10930d000d2ce03a0cf06702a00b02505422206b3100473bb01e02709a24502422703922502d11a00204600c31504831301911701b11501a11301c04908e06a0cf17905e06f0ce0f10510f715b04d10c11900a0f929a2cd07b11d0381c600126b00326900026600611f0080d306604b03d4ed03c0d7,
0x13c302b3190633150483bd02531301911701b11501a11301c04908e06a0cf19f0c406f0ce0f105117b2b00f715b04d10c11900a0f902c11d0381c600127401127104e26f00926b00326900026600611f00819d10019b0c304b03d4ed03c2fc0442fa07e2f81190fb05a2f60432f316c2f10292ef0590000f5,
0x13c905f2af10f2530f40b000f0ad0923a72200af1652b219020f02f2b41910080153550142ab0132b802715d0070b300500701220b18120917f4a91421a015717e10920015a17910b22206b3100473bb01e4cb0652450243a31a23a124f24f0b924d01f22b0352270391bd0b722502d11a00204600c3c5141,
0x13130194cb03115d0070b300500701211701b11501a11301c04908e06a0cf4a90a02021c719f0c406f0ce0f10510d42b10f715b04d10c11900a0f902c11d03826f00926900011f00819d10019b0c304b03d4ed03c2fc0442fa07e0fb05a2f60432f316c2f10292ef0590000f50a904523110831e0be204060,
0x10fb04104b04026f00926b00326900011f00817d03317b02217904b4a90a050f0324ed0181810160004ca0d50f604c06b2b215722209802a0341a117e2cd0ac17e01739b0e620101524502422b0351bd0b722502d00908f17d03317b02217904b1810161a214b3550142ab01311a00204600c3190633bd025,
0x122502d2450242010152d00862270b639d24b11a0022f21172ef0952fc11a1c10eb1bf12e11701b11501a1131723550142ab01302a0341a228b24902a11d04c0f202104600c3c302b3190633bf03606f0263bd02531301915d0070b300500701217e0170f50a90f107c04915800908f11900a0f91501c6001,
0x10a411c00211900a0f902c1c600104b04026900026600611f00850f0324ed0181171fd1151fc1131fb0004ca22322404c06a11a31e2b300406904927401106d01006f14a31f04500002b23006a11b15c0e83a60f423115620207d2522902220981a112b2ce03a3bb01e20e0582cd0ac2041681c310222b035,
0x11c600111f00850f04d00011a06e0d00f324f25204807c2f81180f010a0004ca0d50f604d2b400211701b11501a11301c11d04c06f07131e2b311900a1c600127401111f00850f0324ed01800022322404c4ca06a11a1c800c0491360471382460d82451213980b439b0e61a210331202631106206e04c1c5,
0x104b4a90a050f0324ed0181810160004ca0d50f61ca0382fc11a2f109600011d0f31c900211b07911305211705c11505b11d0dd1c522d3c818b31f07131403b3120262520f504807c1190691c600127401126b00326900011f0082fc0d70002300f606f3990f12b500211d04c11900a11701b11501a11301c,
0x111a2b62b53980b40f00211a21030f31c91c50a411c00211305211705c11505b31403b31202606e0d011b15c2310f12da11322209820e0582cd0ac2010153550142ab01302a03406b2b215d0070b300500701217e01704d2b40f50a900908f11900a0f91500fb04126b00326900011f00817d03317b022179,
0x10004ca0d504f1da2020ae2cf1952f00382241c82fc11b22209804d08c20e0582cd0ac11c00220101511305206b01911705c11505b3550142ab01302a03431403b31202615d0070b300500701217e0170f61ca06e0d000908f11900a26b00326900011f00817d03317b02217904b4a90a01810160004ca0d5,
0x106904906a15c31f0452310f12da1132fc11b20e05811d04c1c51ad20101506f14a3550142ab01302a03415d0070b30050070121c11481bf1471bd1ac19f08a19d0c619b0c517e01711a2b60f61ca00908f11900a1c60011a505704b04027401126f00917d03317b02217904b4a90a050f0324ed018181016,
0x111b02b0aa00d0d504f0d700e0d31e10d11e00cf16a0004ca2da0d100d0cf0d30d30d20d10932d00862ce03a22703922502d3150483130190d504f26b0032690000d700e0004ca11b02b06b2b70f404600c3a70e80490871a201d2f61e91a10a32081dd04d0f62d413324d01f25205f22b1b93c302b3c80be,
0x102b0aa2da0d11c60011a505704b04027401106d01019f08a19d0c619b0c54a90a14ed01818101602924831f0450004ca11b0f72302b812322714f31403b2242243bc0cc11d0a40d504f26b0031c40791c31021c11481bf14750f0324ed0180d700e0004ca11b02506f1cb0f123015c2da0d106b2b70004ca,
0x104f0d407b0d71d90d31660004ca2cd0ab01e3ba0471c600126600624524939912a31106b00011b06b1a30472222b90e81a201d3a62561a10a304800c04d1b00471a300802325205f2fd17100523c0031923c80be20f1b436214c2b802706a00406f1cb38513402400b02713515d0070b3005007012069049,
0x10152051e42030d52001142f313b2f10bc2ee09b04800c3550142ab0130472b939912a24902a24702e24401e3bf0363bd0251a201d15d0070b30050070123ba0471c60011a505704b04026b0032690002660061a10a319f08a19d0c619b0c54a90a14ed0184cb05602913231106b00011b0f706b22204c2ba,
0x13bd02515d0070b30050070120b12bb15707a1c600126f00926b0032690000091b04a90a10000f706b04d2bd17635623115a0280040231590c01570fc15d0070070120032302ad06a0004a80082030af2bc02815b0c11590a21570fd15d0070004a80080b12bb00f0ad0500b10910af06a2ae0602ac084008,
0x103522703922502d2222ba31906331504831301904d2bd2cd0ab02b0aa0d504f26f00926b0032690000d700e0290200004ca11b0f706b2be02815920515b0de35c23935823400402300318d2b30922af0500ac00f0af2bc2081e820416d2020ae2f20bd2f00612f609d24d01f24902a24702e3c302b3bf036,
0x100406f0713550142ab0132b802731e17515d0070b300500701206b2be2cd0ab2302b802b0aa0d504f11900a1c60011a505704b04027401126900026600606d01019f08a19d0c619b0c54a90a14ed0181810160290200004ca11b0f710d00d0d31690d11110cf0ad2d52422d11962cf0ef02600b02505422b,
0x10f62462f12bf13f31202d3bc02e2240bb2460bc3780e02f00d52020842ad06a0ae00f0b110f0ad0502ae06020510822703931515904800c0471a31a201d2fd1711a10a320f02f04d19c0080152ee0d420006c17e01717d08117b05d1790b137607002600b25205f24401e0250543c80f93ba046222068068,
0x11790b10f20213760700f105102600b2f12bf02505424702e24401e3bd13f3ba0460f710d2cd0ab02b0aa0d504f0f50a90f902c1c60011a50570fb04104b04026d0a62690002660064ed0181810160d700e0290202241220004ca11b04c2230693132c00210f107c0f902c0490bc0fb1160f50290f3096000,
0x100926b0032660064ed0181810160290200004ca11b04c2230692c100c04b24c04913b0470242f21172ef09500004c2452480f31cc2412d21db2291f50ce00d31725a0d32890d12871a001d3c01861a30b519f21424a24e39b0f239809b04800c04702417e0172f41e619d2772ef09519b27617d08117b05d,
0x10500ac00f0b10910af06a2ac08420f02f0080153550142ab0132b802715d0070b30050070534a91422030e020006c17e01717d08117b05d17905e3760703790bb02600b23004522502d02505424401e31e0493ba0463132c00f710d2cd0ab02b0aa0d504f0f50a90f902c1c60011a50570fb04127401126f,
0x12cd0ab02b0aa0d504f27104e26b00326900026600606d03750f0fb0d700e02902011f1f03101200004ca11b04c2231cd12919c01d19f21b1a117f39809b1a31593a11a12ef09419b1ab04807c0f002124d01f0f31cc3c309e24902a3180353bf14022a19831403937e17c2261082081902040602b30922af,
0x10d127401102b14a0290200004ca11b06f2c31cc24902a24401e0f20213bf0363ba0470f50a90f107c0491580f91bd1c60010fb04126b0032660060000f604c31006b2c200d0d31de0d11110cf0ad2d719a2d11962cf0ef02600b22d0dc22703922502d02505431b09f31504831301906a00406f0620692c1,
0x10a911900a0f902c0fb04127401126b00326900011f00800011a0f61ce1cd22206b3102c204d10a0f107c04915806a2c40f710d0004ca11b15d0d70f010a2fd0f604c1cd22206825205f3c80f906800406f2c30f710d11900a1c600127401106d0100004ca11b06a2c417523013531f07102600b0251cb2da,
0x11c50a411c00211305211705c11505b31403b31202631106206e0d00f61ce11b15d2da0d10d504f11900a0f902c04b04026b00326900026600611f00850f0324ed0181810160d700e0004ca0252c50f52fc0d704807c0f00212530dd0f31c911c00211305211705c11505b31f07131403b31202606e0d00f5,
0x131403b31202631106206e0d00252c511b15d2cd0ab2da0d10d504f11900a0f902c04b04026f00926b00326900026600611f00850f0324ed0180d700e0290200004ca2c614f2260e72240e639c19f39a13804600c04924a2ee0d420005820f1b43851342310e91a21032480d92460d804d08c3a7105245121,
0x14a90a10000f72c915d4cb06500011b2c82c64cb0310004a82c700d0d11110d31692d12402d52442260e722a18039c19f3a013d04600c0cf0ad0491362cf1953980b42241c822209802a00b0271352310e91a210324c1742480d904d08c3a71052451211c50a411c00211305206b01911705c11505b3181a5,
0x11ce0f72c911b2c80002ca2c7
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t :=
  size_ge_add_two_of_restrict f_2 ⟨3, by omega⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_3_0]; exact lower_3) (by rw [eq_2_3_1]; exact lower_4)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_1_3_1]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    8 (by rw [eq_0_2_1]; exact lower_1)

end PEqualNP.Outside.V_meta_125626__k9

theorem PEqualNP.Outside.V_meta_125626__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17055692203903540497 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17055692203903540497 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125626__k9.upper, PEqualNP.Outside.V_meta_125626__k9.lower_0⟩
