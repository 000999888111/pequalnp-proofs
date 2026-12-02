import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126244__k9
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (18446743853234520835 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0xfffcaa33 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0xfca3 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0xe1 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (0xed : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [6, 13]⟩], 14⟩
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

theorem eq_0_2_0 : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_2_0 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_0_0 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_0_1 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

def rows_4 : List ℕ := [0,1,2,3,4,5,6,7]
def F_4 : List (List ℕ) := enc2 3 4 (rowFun 3 f_4) rows_4
def c_Kw_4 : List Nat := [
0x100018a0001890e818800000018712c18608e0002060002052040000000000002030e71850002020ab08d05e0e60001840001830541820002012001810001ff0001fe0000e512b0aa00018012a08c0000000001290000001fd1fc0001280c00a90001270e412617f01b02904700a01001e01a00700500d018,
0x10c407b04807a0000000000c32150000000000002140002130000000002120000eb21106a0910790ae18f00000009018e0ad0c218d06900013400021000020f20e0ea00020d00000020c00013300000013208f0c104e0680780ac00020b20a18c13113012f18b00020920812e12d0e9000000000000000207,
0x100019919819700013b00019621b19500000000000000000000000019400021a00000000000019300006c09313a09200003e00000000013906b0c60af19203d0000000002190001380ee0002180000000ed00021700013700000019100000000000000013604907e02c1350ec0c503000019000007d07c216,
0x107f0b204f05f0002291a01400f322800000000022700000000013f19f0c80000000002260f20b122500000000000022400000000000000019e19d0000000f10f013e0ef0b00002230c700000000000022222122000021f00000000013d19c13c00021e21d21c00000000000000000000000000019b19a000,
0x10000140980970cc2371450fa0cb1440000f90110000f80002360961a70ca0002352340000001a61a51a40000000000002330000000000001430800000f72320002310000620f60f52300c91a30f40001a200000022f1a100000000022e00000000022d22c00000006106009514222b22a141000094050000,
0x100023e0fd0991ad23d0001ac00014c1ab0000d123c14b0000000000d006d0001aa0fc0001a900000000000000000000014a0000000000000000000000000fb01f0000cf00000023b00000000000f0ce0cd00000000023a0002390001490b30001480000000000002380001471a8000146000000000000000,
0x124e00024d00024c24b1510000000001b30560311000d61500000810ff1b20fe0000d524a00000000005524900000000006e00014f0000002480000000002470000000002460d414e0d300014d0d20001b11b024509a0002442432420002411af1ae00000000000024000000000023f000000000000000000,
0x110300000026200015900000000026100000000026015800000025f0d702d25e25d04208225c0b709c15715600002415500025b1540321b825a0000000b61b70b52590000000000000002580000000002571531b60002560b41b500025525425315200010209b1b400025210125100000000000025000024f,
0x107100000002102307000000008400000026e00000000010810710600000026d00000000026c26b00001c26a0000250220b900000006f00000003a00000000006302015b0000000001bc2692680002671bb0000002660000000000000000392650000831ba15a1b90d810500004a0002640430b826310409d,
0x100008628100028000000000000027f00000000000000027e00000000000027d00000000000000027c00000000000000027b0000000000000001be27a27927800027727600000000027527427327209e0000000000000000001092710000000001bd00000000027026f08500000003b000000000064057000,
0x10000000001611c203803703605105b05a0590000001c10001c00000000000000000000880350a110e1600da15f04c0871bf00000000000015e10d10c15d0a028f28e10b28d05828c04428b04b10a06515c09f28a0d903428928828700000028628528428300000028202e01501900000003301701602a000,
0x100000000011400000000000000000000000000000000000000000011300029e0461120de00000008929d0bb0ba0a30000000a229c11111000000029b0dd16500000029a10f2990dc1640000000000000000000000451c62982972962951630db1620001c50001c42942930001c3292291290000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a029f000000000000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a32a22a1000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000
]
noncomputable def c_K_4 : List Nat := unpack 12 c_Kw_4
def c_P_4 : List Nat := [
0x126a0a31bd40a08900026900127540a08900026600328850f00d0001c91c628750f00d00011f00a28650f00d00006d00728050f00d00040a0892774042712021ac4072780060852240304092794a803302803224625d40b1bd4ca0d804a2812682694ec28906c2853ff27240127340327440d27600050f00d,
0x12a30833160ec06e00611200906b02406906211729111528f3bc1433bb0c911d10a11b0571190434a80334ca0d826c03b06d00711f00a26900126600350f00d0004ed1bd1c727f40a08900027405b27e40a08900027211427d40a08900027000b27c40a08900026f00227b40a08900026c03b27a40a089000,
0x100726f0022660031c91c60004ed0080091150c41130a231201b06e2a31171c211d10a11b0571190434a80334ca0d81bd1c711f00a26900150f00d0004ed1bf2a407911200931003911529006a00611d10a11b0571190434a80334ca0d81171c20690623bb1a611f00a26600350f00d06d0070004ed1bf06e,
0x12961bf2951bd29411c2981c91c650f00d4ed0080001c60002844ed0080001a501c2834ed0080000fb0112824ed00800004b0050091170eb1150b91130a231201b06e00606b0200690623c22393bb0951c017e1bf2a41bd1c71c328b1190431c528c11b0574a80331c728d11d10a4ca0d811f00a26900106d,
0x10680f50670f30772f609c2f009b0460040491bb3a62a50f70640f904a4a803304d11224613531201b24c13831807025313a31f09d06e0440fb01104b00527405b1c600050f00d26f00226900100011d4cb1c801a19f1a519d1a419b1a31a328a1a11094a80331a501c0004cb3a62a517e1c51c51c32971c1,
0x10fc2ac0a80080170ac0190032400b110b0af09f35d21b0070290b30150004a82032090041571ca04615b22115922015721f00015c36207101a1a31601a11c11a501c4ed00800004c19c19e19a0f902a1601a201a0f800f1a11090f70644ed0081a501c0fb01100004c0f20f419c19e0f019a4a91c900f0f1,
0x138013e17e02802525817d13f17b0f21792270290180d701418102d0004ca23120b00922c3842a60190b117f0ad10e0af2992b324400801700314b35719a15a0460000060b215c2032090041561581150190af12a0ad10e2b414d00801700314b0b110c3571990070290b30150004a820300415620a1591cb,
0x10022690012660030001c411d3a72a912d0d201d2db1b70d10dc02a00c0cf1130270b317b19c0250800d50343800c737b19d37913d0290180d70140004ca4a82252310af22c17e17d2a81130ce01d0d510d0d315e0d10860d70140004ca4a80af17e1792a701d0d329a0d10dc0cf1640d50dd02a00c0270b3,
0x102a15d0160b30150070294a91c919b0f30f106819f22a19d2290f50670f30772fd2673a01032f609c39a0b62f009b0460040491bb04d11211b08824518f31106e24613531201b24c13831807024f19231b08425313a31f09d06e0440d701418102d4cb1c80fb01104b00527405b1c600050f00d27000b26f,
0x120920a00408a0fd02a04b2cd0530d001d0cf1130d50a00d30d917a02817d2a81792a717f19f3842a622d1423a31b822309339925a2ee18b2000d02ab0e30ae0190ad10e0080172f806900314b20a1cb0b110c3571991581151571ca00506d36207120f0c22080ac20204d23023322405f0f600f1a20db0f9,
0x114d0ad0a935f14c2b50d100408a20b0692080ac20204d0f600f0f10680f50670f30772f91b82f609c2f009b0460040491b93a214222c1b50b129f02a04b2d70e70b301515d0160d50a00fb01104b00500004c24724d24e4ca0f81a34a817e17b0d12aa1cb1581151571ca0070290b301515d0160004a8203,
0x105f22624c2251b202a1be2d11842ce0e50ce01d0d510d0d315e0d10860d701404b00500004c2472484ca1a317911600c0250b402b1642da0e80ce01d0d12aa1790af0d50a00d30d93790ee0290180d70140270b500004c24724d24e4ca0f81a32304a817e38517b2ab15c1580460ae01915b13c15713b009,
0x11a323017817e17a1cc0e80ce01d2db0b40d315f02400c02b1170290180d70140d50340270b538413f00004c24424d4ca1a323017817d0d02ac0040471030491543a10f539809322b2522220fd2d412b2cd1820d201d0cf16404b00500004c24424d0d61a31780d40d002b11700404925f0470b639c22d39b,
0x104c24424724d4ca0f81a323017817f17b1ce0b42da0e802400c0ce01d02b1170270b500004c24424d0280d61a32301783850d20d40d01652ab3840f217a1cc00004c24424724d24e4ca0f81a32301784a817e1cd00c0250b402b0dc2da12c0d02ac0270b538413f17c02802901818102d00004c24424d4ca,
0x10180d70140270b500004c24424d4ca1a323017817f3850d002a2ae00c0250b402b0dc2da12c0270b500002823017a3850d12ad00f0f10680f704d0f50670f30772f609c2f009b0460040491543980932220fd02a04b2cd0530d01652030f00d50a00d30d93840f23790ee0290180d70140fb01104b005000,
0x10472af0d411702a2ae0d12ad20e19f0290180d701417b1ce1791160fb01104b00500004c24424724824a24d24e2524ca0f81a323017f3852b004d2032010f600f2cf1b20f106822405f0f50670f30772f609c39a0b62f009b0fb01100024724d0f81a302b0d50472af12d0d21652db0b40d508702400c029,
0x10f10e90f31322f91592f51582f31570fb01100024724824a24d24e0f81a34a817f0040250491cf05f39a25c2250802f104d3790ef0002471a317f0250490f72022b22070d41172da25900004c24424d0d61a323017820e0d002b2b100f0f70c20f50780f10e90f31322fd2682f91592f51582f3157048004,
0x106d36207115d01600004c24424724824a24d24e4ca0f81a32304a820e0d02b401d0cf08d0d308c2d41002ce0fe22a0f522405f3a010339a0b60460040491cf04b00500004c24724824a24d24e0d60f81a34a817f0040d00d40252b30f53a026322b2512f70ac37f0f120908a2022b220b0690f600f0f5078,
0x10b639b05f0460042250fe0491cf02400c0271b602b0dc2da12c2cf05d0d02b400506d20f2283852b017b1ce17e1cd36207115d01602901817911604b00500004c24424724824a24d24e2524ca0f81a32304a816601d0d312d0cf0e82db1b602600c0252b30d508702b2b10290180d701417e1cd179116005,
0x11791162312341a20db0f902a19f1a519d1a419b1a33a72a90d70140290184cb1c825313a24f19224c13824b21824921624613524518f11b08804d11231f09d31b08431807031708331510531201b31106e06e04404b00527405b27000b26f00226c03b26a0a326900126600350f00d1c60000001c411d072,
0x10170ac0190030cf0af09f3551960b301500020120b4a80060b00041572b500911929c11b0881170ba1150b91130a211d07211f00a0001c41c21c01be1bc06f1d01c90f10680f50670f30772f609c2f009b0460040491543980932220fd02a04b2cd0530d01650d30d93840f217a1cc17f15b0d509e4a8166,
0x114a0b110c3551971582b70b30150004a820100504c0190b11260ad1252aa14a3551670af2b60b301515d0160004a82010051582b704615b19815719600015c15835516719815a04635414a15709f2ab0e315d0160004a82010051580af2b60190af15c0b110c0b30150004a80ac0081591180d32b40a9008,
0x10f312e2f225e2ee0310fb0110002452492040f80f00472b900f0f70c00f512f0f312e0f118a2f125b2ee03104600404904139a0600f91600fb01104b0054ed00800022520324524604c1a316800606926a06b02131519031202b06f29d06d00726a0a32690010000092032041192b80190af0e30ad1252aa,
0x106f01b2b512a35c21d15a04615915c15709f15d01611f00a26600306d00726f0021c600050f00d2690010000084a811a3120af31b2bb0170031af00524220a0912090ae11800911703c11302f11d04406f01b11503d11f00a1c600050f00d26900100000800611a3122b435d31b3182ba00f0f720b0f512f,
0x101d1790af0cf0e53790d52cf14f0d701418102d0004ca02720a22d02a0d217c0d42242bc00f0f50780f70ac0f91330f320d0f10e92f90382f60492f51020fb01100024c24f20824b22904d1d101700504c0031af2000c320a09111800911707a31001f06800606b0223182ba11503d00702911302f11d044,
0x12450313110c32ef1301c60002660030000f706b1190472002bd01d0cf1be0d315e0d10860d70140004ca02a0d417911902817f08717b0a017910d18102d0004ca02a17c0d503e02817f08717b0a01790af0d42bc3790d518102d0004ca02720a22d02a0d217c2241d219e17e02838025517b04b2d70e70d0,
0x14a906420302b3130211c600027000b2690010000f706b1190472bf16715919b3540cf35e1b00020170092be1572b50b301515d0160b116900504c0070290004a820220120b06501700909800306c2ad1272ab1260000062022010040b11690bf0ae0192ac0980ad10e0000b22020b01560092be0103ba039,
0x100504c0070294a904327000b26c03b06d0072660030001192010ae2c108b0ac0192b20990b11692090ae20302b3190223130210b30150080170030cf35516a15d01600504c0070294a904326f0022690010001192010ae06b2c016715919700015c35516a01e3c403a24f10431b0912f909020b0652002bd,
0x12240d40d00271d30190b11260af0e30ad1250000b22ab0732b820523e2020982ae1fc2ad0bf0ae2c10080170030cf00504c00702935516a15d0164a90430001192010a40190b10e40ad1282b50d32b11ad20a09120621731a05631610606800606b2c00b301506f06e3102150080170030cf35516a15d016,
0x102600c0d320202b0550250542d00e62cf05d2cd0530290180004ca20a22a22422d2230d11d400c02b0550250542cf08c2cd1820d201d0cf2c20271d30290180d70140004ca22a2242230d40d005100c02b1510250542d508d2cd18100002822a2230260cf2c201d0d312b0cf0e52d51b32cf14f0000d622a,
0x104d02c2ef1302f104d0472bf2f909019f05a19d05919b0584cb0334a908500723b2470133bd02424d00e3c30202440103ba03924e01e3c403a31b09106a00606f01b31313406901f3110c31a501c04b0054ed0081c600027000b26600306d00726900126f00200020011920220a0f72c30b037f09a17c1d2,
0x123c15709f2ad0bf15d0160004a82031580050af1d61181580460ad0a915b13c15713b2b50d135f14c00408a15d0160090dd02a03e17d0344cb0334a909e0000d520320920a1d505502a03e2cf0aa17d0340d40510d11d422204f22c07f22506022b0613980233a208239b0413a10421a201a0480041a1050,
0x111307931610631001f50f00d1c600011f00a26600326c03b00022811806911a1150051d615709f0ae0190b12c41591180070290b301515d0160090dd02a03e17d0344cb0334a909e0000d52032090ac2c504615b15d15710b15d0160090dd02a03e17d0344cb0334a909e0000d51580b12c419a15a046356,
0x122c3a219c1180683111d700f0f10ab0f50c12f10812f70b704800404d0380f92100f30ad2f82c60470d70fb01104b00500002b22c3a219c24624c24f0f62c700f0f31100f904504c0040490820f50780f118e0470d70fb01104b00500002b3a219c24f0f62f82c604411c00911b0ed06f06e11707a115047,
0x12f108139b04102a03e17d0344cb0334a909e0000d51a30f70492462c800404908104d0a12f00c00f62c70470d724e01e3c403a24d00e24701331b0923c30203bd02411a00906a00611d04406f06e11707a11504711307904b0051c600027000b26f00226900111f00a06d00750f00d26600300002b2031a0,
0x100a00011c31b11211631122422a20b2232ca0c32010a400031111903f0091190c311b09220118322d1522cd1b102a03e17d0344cb0332d61894a909e11503d11f00a00011c31b11211631120b2230d52c900606f1d006b0241bf0ca06d0072690010001bc1c00681c21c43bd0a50aa2ce0552030c0225060,
0x100011c31231831b31102e1d52081862020aa2d41512ce05502a03e17d0340d40510d11d400022d22a2242234ca20a0bb0652000c62030f04a915b17e02817d0b03760d437f09a3790d517b04b02600c02b0550250541790862cf05d2cd0530d00510d52c902901818102d4cb05711a00911903f11503d11f,
0x100024e24520a11822d1c22220d417e1a32cb01d0d105d0d31880cf1872ce0552d715200022d2240d60d402b0a61d52081862020aa2d41512ce05502a03e17d0344cb0334a90850070d200020a22422a0d511b0bb20b2ca22207b22b06a2250484cb05722c09211a00911903f11302f11703c11503d11f00a,
0x10f61a116b00f0f318c0f529b0f110f2f60490fb01100024c0f60f819a19e04d1d900f0f512f0f312e0f118a0fb0110000f60f82ef02605004d2641a001a2f909019f05a19d05919b0584ed0081a501c00024e20a1a20f71d80a104c0040f61630471531a10f60491b939904f3a21424a90850070d204b005,
0x10a60d511b0d70144cb0334a90850070d200020a22d22422a3802cc0190ad08b0af12a2b20992b414d0080170b116900306c00504c2090f420309420007e3a104239b04139802304800404d1d90470312ef02619f23119b2300f91c13a30f62ab0730b30154a90850070d204b0054ed00800024624c24520a,
0x117d03417910d18102d00017e4ca17a0d516c1631a116b0f71d81a32cb17f19e3802cc0d511b22307c22b06a2250481c30da22c09211a0094a90851190910070d211302f11703c11503d31102e50f00d11f00a00024624e11c31231831b24c24520a2cd12b0d21d22d51b302600c02525417d0c702901802b,
0x111b0881130a21170ba31201b1bd14311d07250f00d11f00a2690010003bc1c01c406f0de1341180092032361c21d01150b911d07231201b1170ba1130a21bd14311b08811f00a2690010003bc1c01c406f1be2cf02e31003931a03a31902231302126600327000b26f0022690010003c411c3ba06b2ce028,
0x10d516c0290180d701418102d02b04520302b3130210070290090d02ab0730b30154a90432010a42721141c600026900100006b4ca0f904d2251190ae22617e17a2d000f0f50670f318c0f10682f002c2f604904c0040470312ef0260fb01104b00500024624c2450f60480f80662931180091150c41be2cf,
0x10ae31902226f0022690011c600000006b4ca0f904d2251190ae2262d200c02724a02508037a19c3790ee00002802a22522617b2d10170032450051ab20c2192b71fd2ac0a831c1bc0ac0193c71490b129e2511ba0ce01d2fa2130d10e622e2572d115002600c0250800d315f38222637913d17c028179119,
0x102508037f0f13790ef0d50870290180d70144cb04a02b04504c02a19f03719d03619b0354ed0080000f922522b20220817f1da01d0cf08d0d308c0d10e62d41012ce0ff2d115002600c02508037f0f13790ef0d508717e2d017b2d10290180d701402b04522a08f2f604924d00e3c302020302b313021209,
0x11132d508d2d11840ce01d0d50aa0d308c0d105d2ce0ff1790af0d701418102d4cb04a4a904317f1da2090ae31902220302b31302122a08f2f604924d00e3c302004c02a19f03719d03619b0354ed0081c600026f0022690010000f922506b1190273782d301d0cf08d0d308c0d105d2d41012ce0ff02600c,
0x14cb04a02b04531302131902222a08f2f604924d00e3c302004c02a19f03719d03619b0354ed0081c600026f0022690010000f922506b1192d41191780280d516c17d13d17b0ee18102d4cb04a02b04504c02a19f03719d03619b0354ed0080000f917e37916d19d17c02837a24b17b2242262d237e1010af,
0x104a02b04504c02a19f03719d03619b03511f00a27000b26f00226900106d0071c60004ed0080000f91183782251dc03e0d401d17d0c70cf1873810b32d71b40d70144cb04a02b04504c02a19f03719d03619b0354ed0080000f90270d00d222c1db00c0272d302508037916d17f1da2090ae20302b029018,
0x100d06d00726a0a31c60004ed0082690010000f91182240270d12d516c17b0a00004ca17e0d51dd00911503d11703c11b04811302f31a03a31902231302106a00606f0de0690631c123a3c501e24f0382f80ea22c1db11d0720d308c0d105d1c50962ce0ff3bd09702600c2470d60250802f01310290184cb,
0x103719d03619b0351790af37916d4ed0080000f917e0d32d60091130a21170ba1150b911b0da06e0061c20a51bd23706926b3c10b23bf1a724b1022492602f41332f220c22824f2261502d22032d00e61bf0ca1c10f906b02411d0721c50cb3bc01324602c2f108e04c02a19f03719d03619b03511f00a50f,
0x124602c2f108e04c02a19f03719d03619b03526f00226900127000b2660031c60004ed0080000f91182240cf2d70091130a21170ba1150b911b0da06e0061c20a51bf0ca1c10f906b02411d07211f00a50f00d06d0072690010001183bd1c41bc06816e02817d15f17b0d918102d4cb04a02b04504c02a19f,
0x137916d0290180d701418102d4cb04a02b04504c02a19f03719d03619b0351c60004ed0080000f911817e1de02e31906f3130b831a05631001f06816e1bd0c93c200e3ba0f824c0492441552f708f2ef20922b10022305402400c02714f2d508d2ce0e52cd1810290184cb04a02b04511d0721c50cb3bc013,
0x126c03b4ed0080000f91180691700091130ec11b0881170ba1150b931708311d07211f00a26c03b0001181be1c01c406f16f2383c200e1bc16e24c04906911a2f708f22924e22b10037d22302400c17c0280272d517b04b2d51850d001d0cf2d70d32d60d51dd1c50cb3bc01324602c2f108e2251dc1790af,
0x100a50f00d26f0022690010000f91180d00d22d80972470d63bc0962f01311c408822407d11a0091130ec1170eb1150c411d11231708331201b04c02a19f03719d03619b0351c600011f00a26c03b2690014ed0080000f911806f1711022f413324a0b222811a3c010704c02a19f03719d03619b0351c6000,
0x108d0271db0ce01d0290180d70140d508717e1de4cb04a02b04522a08f2f604924d00e3c302022d0ea2f903824e01e3c403a31b03d11400911b04822408e2f002c2470133bd02411302f31302111703c31902211d04406a00606f17106917004c02a19f03719d03619b0354ed0081c600027000b06d00711f,
0x11882cf08c0290184cb04a02b04522d0ea2f903824e01e3c403a31b03d11400911b04822408e2f002c2470133bd02411302f31302111703c31902211d04406a00606f17106917004c02a19f03719d03619b0354ed0081c600027000b06d00711f00a50f00d26f0022690010000f91180d32d910002400c2d5,
0x12f60492f002c24d00e11703c24701311302f3c30203190223bd02431302106a00611d04406f1710691702ab07315d0160b30154a915b17e1de0290184cb04a02b04504c02a19f03719d03619b0351c600027000b26600311f00a26f00226900106d00750f00d4ed0080000f91181df00c0271b40250fe2d6,
0x100d4ed0080000f92252da1181580460ad0a915b13c15713b2b50d135f14c00408a0090d02080f120122220b13e37e1013772493810b302600c0250fe2d51852cf05d0d02d80d32d922d0ea22320a2f90382ef15624e01e2440103c403a3ba03931b03d3110471140092020ef11b0483781dc22a08f22408e,
0x12f108e2252da36207106901f15d01631103f1c11c31bd2924a90431181df04c02a50f00d2660031c600026900106d00726f00227000b27405b00019c19e19a0f92db0961c40de3bd09706e0062470d606b2d42f013104c02a19f03719d03619b0351c11c306901f31103f1181df1c600006d00726600350f,
0x131a2dc06d00408a20f19420b13920819120213431f09d31b08431807031201b36207115d0164a904327405b27000b26f00226900100011906f0742db19f03719d03619b0354ed0080000f901206d00408a20f19420b13920819131f09d31b08431807020214406e0061c20a506b0241c50cb3bc01324602c,
0x10f50c119f0b119d04e19b05e3a10422f70b73980230480662ef0261a116b0f72c324e01e20b1393c403a4cb0320290302010a420302b3130212470133bd02424d00e3c30202440103ba03906a00606f07406901f31103f0f90120fb0111a501c1c600027000b26600306d00726f0022690010002241190f0,
0x11e004615b15d15710b15d0160090d02ab0730b30154a90432010a40001191580b12de0190b117f0ad0a82b32412ad1ab0b30154a904320302b3130212090ae31902206a00606f07406901f31103f26f00226600306d0072690010001190ae0052dd07f3a208222d0bb2f90ad22b06122204f0f200f1a201a,
0x11192f019e19a19c22c2e00260f71300f90120002002ef05c0510d11e04cb0320290300002240d420b22c22a2232df05502a03e2cf0aa17d0344cb0320290300002242020d50df02817f13e17d0c73810b317b04b02600c02b0550250541790862cf05d2cd05318102d4cb03202903000022420b22c2230d1,
0x10020170052dd0af2bb11b0924cb0320290300070290090d02ab0730b30154a904324d00e3c30202440103ba0390d50df20302b3130212ef05c2010a404d02c2470133bd02406a00606f07406901f31103f20a09131a2dc0f10ab1a501c04b0050f90121c600026a0a326900126600306d00726f002000224,
0x102c2470133bd0242ef05c2440103ba03906a00606f07406901f31103f2010a41a501c1c600026600306d00726900104b00526f0020002241192f019e19a19c2e10510d11e022b06122204f1a201a1a107e3980233a10420480040472b92481a73be26c31519020523d2af1fb0ac0190b12de15919b35e1b0,
0x101f31103f04b0051c600026600306d00726f0022690010002241192f02e202817f0c617d0b03760d437f09a02600c02505417b04b2cd0530d005122b06122204f1a201a17911902b0a622c2e00d701418102d4cb0320290300d50df20302b3130213a104224d00e3c30201a107e39802304800404703104d,
0x124401024d00e24701320302b3ba0393c30203bd02431302106a00606f07406901f31103f0f90121c600026600326f00226900106d0070002241190a70c819e2e119b14019d04e3980233a104239b04104800404d02c2470133bd02424d00e3c30200470312ef05c2010a42440103ba03906a00606f074069,
0x104b00526f00250f00d26900100022424c2450480f720331206b3103992e302817d0b017f0f037f09a3790d502600c02505417b04b1790862cd0530d005118102d4cb0320290300002242032230d402a22a1e10a104c0041a107e04703120118b04b0050002450480f73992ee0e00660f704d0490812f02e2,
0x13a20d72f810424e01e3c403a31b03d11400911b07c0ad0a822204f2ad0fc1a201a0080171a105004600400306c00504c04d15620005c2ee0e00d70144cb0320290301190a719b05819d05919f05a0070292ab0730b30154a906411302f11d04406f01b11703c3190221c600027000b11f00a1a501c4ed008,
0x124e01e3c403a22b0cc31b03d1c40db11400911b07c4cb0320290301190a711302f11d04406f01b11703c3190221c600027000b0f901211f00a26f00250f00d2690010002243c20f731206b31004d1a22232e40613a126222a1e102b0a62f618d0d52c52080992b31290ae0190b10e42b50d322c07f20a090,
0x10f037f09a3790d502600c02525317b04b2d70e718102d17911902b0a60d70144cb03202903000022420322a22d0d40d11e304615b15d15710b0b00190af2e51591180b301515d0160004a82030082090ac1e21150051d615709f0070290b301515d0160004a82032091580af2e506920a0bb2f903822c0ce,
0x115d0164a90643190221c600027000b27211426c03b0f901204b00526f00200022424c2450480f720331206b3102e703e02b25017d0342d22050004ca2072290d52e601d0cf2060d32042d82562d224d02400c0271d30d11e302b0a60d70144cb03202903000022420322a22922f22d0d41e402817d0b017f,
0x131c1bc3c71492511ba2280ed2fa21231626d20c2463c10b236021e24b10215a0462f420f15921c20623f35c2430040170031ae15728e2b40a92b308b2b01280ac1e222b06a11a0db1c50f72232e41a305f2080ac39a0940091112f60491a00a104c0040471533992e34cb0320290303c30cd3ba0f8007029,
0x11150473102e711703c3190224cb0320290301190a711302f11d04406f01b04b0051c600027000b11f00a26f00250f00d26900100022424c2450480f720331206b2e81b52d70e702a1e10d00514cb03202903000022420322c22322a0d411c01e3c403a24f03831b0922f806922d1e420a0d10d52e622e193,
0x10ac0b22ad0e10190ad1800b11270af0bf2b914e2ac1aa00201700506d20f2082db1b70090dd36207102a03e15d0160b301500702917d0344a909e0004ca2032310d52e90312ef05c04600420118304d0382cd1b12f806902a03e20a11b17d0340d411c24e01e22b06a22207b22d06b3c403a11a00931b02e,
0x11c550f00d00011d02504411c00911903f06f06e1130791150c41170eb50f00d1c600011f00a26600300011a3133112eb0810482e82f00c024d00e3c30201c600026f00200020322431206b2462450f71e50190af1ff0b10e40ad0a82b92482b50d32ad0fc0002030b220b20f0092ea0190b11270af0bf000,
0x13c403a31b03d11400911703c31902211902b11302f3130521c50963bd0240f90122690011c600027000b11f00a11d02526f00226600300020311a06b2254a82ec0091130ec11907431708306e00606901f3112eb06b0211170eb1150c411d02511f00a26c03b06d00726600326900100011a3130520721c5,
0x103931104711400911703c31902211902b11302f3130521a501c0f90121c600026600311f00a11d02526f00226900100020311a06b2252ed0d12b40a900408a0ac1e220b0690091112080ac0f60662f90382f604904904104c16839a0601a20db4cb03324701324d00e3c30202440103ba03931104724e01e,
0x111902b3130520f90120fb0111a501c1c600027000b26600311d02511f00a26f00226900100020311a06b2ef1e30d00514cb03202903000020322422a22322d0d42ee01a1a306019d04e19b05e19f0c839b0413980233a10420480662ef0261a11090f70644a82ec2470133bd02424d00e3c30202440103ba,
0x10d42ee20a0bb22c07f3a20822f90ad22204f22b0610f200f1a201a1a10940f10ab19d04e19b05e19f0c80f50c139b0412f10813980233a10422f70b70480662ef0264cb0320f71e50290302252ed24e01e2440103c403a3ba03931b03d31104711400924d00e11703c2470133c30203190223bd02411302f,
0x100026f00211d02527000b26600327211426c03b27405b0002030693121a317200404703104d1d92ef02604b0050f901200024524c19a04819e0f60e200911707a11504731001f06800606b2ef11902b06f01b11302f31305211d02511f00a26600306d00726900100020311a07515202a0872d618917e1dd,
0x105c0b301500702904d0a12ee0e04a90640f60e219f1a00490421a109419b14039809339e1a13a006139b05f22207b2440103ba06224e01e3c40632520fb3c810822a1e42250480d52e923021a31e2704cb0572280ed31610622c09222e19331c26e11a07524d00e3c306f31802e31001f31a05604b0051c6,
0x10002030693123a11e606d00408a20f0c220b0692fd15a2f903820822f04c0503620711a001a15d01619f05a4a906424e01e3c40632520fb3c810819b0f319d1a24ed0081a501c1c600027405b27000b0002030691a23a10f72f02ea20e21420a0900080172fc2662f810400306c00504c2ab073046004200,
0x11a501c1c600026f00211d02527000b2660032721140002030693120f619a2f100f0f50780f110f2f90380f311004c0040470312ef0260f72f004904219d1a219b0f32440103ba06224e01e3c406324d00e3c306f31802e31001f31a0561a31720f90120fb01104b0051c600026f00211d02527000b266003,
0x120b0d32b61fe2b40e40b00190af1290ad0a82b20992ad0fc00801700306c2ab07300504c0b301500702920007e2090f44a91091a001a19d04e0f50c13980232f70b70480e22440103ba06224e01e3c40632501493c626f24d00e3c306f31802e31001f31a0561a317219f0c83a11e62ef0260f90120fb011,
0x10030002030693121e70492f706804c0040f000f0490230f51c00f31bf39905e19a2f10470312ef0262440103ba06224d00e3c306f31802e31001f31a05604b0050f90120fb0114ed0081c600026f00211d02527000b2660030002030693120f62f200f0f12110f30ad2fa2652f80823a52323a30f620d247,
0x119b05819d05919f05a1a501c4ed0081c60002690012660030002030690f704c2f31d12090f404c0501a001a19d05919b0580f62f219f0c83a11e61a317224d00e3c306f31802e31001f31a0562280ed31610611a07524a0b23c010724e01e3c40634ed0081a501c1c600026f00211d02527000b26c03b266,
0x118e0f50670f30772f90382f002c0f90120fb01100024f2460f604d1731800ac0e12b914e2ac1aa00201700506d20f0c20091112fd15a04c2f336207115d0160b30150070294a90642520fb3c81081c600027405b0002030690f72f401a1a10501a31682440103ba06222407d11a0752470133bd0b83121e7,
0x12f91592f51582f31570f90120fb01100024824a24e0f60492f501a1a109419f0b119d04e19b05e39b0413980230480041a316804d1730470312ef0260f72f42470133bd0b822407d3121e724e01e2440103c40633ba06211a0751a501c04b0050f90121c600026900127000b26600300020306911d00f0f1,
0x107031708331510531201b31106e4cb05711a0751a501c0f90124ed0081c600027405b27000b26f00226c03b26a0a326900126600300020306f11e00f0f10680f50670f30772f609c2f009b0460040492f504d1552ef0260f90120fb01104b00500024424724824a24d24e0f617400f0f50780f10e90f3132,
0x126f00206d00726900150f00d0002030f71e801a1a31661a105004d0d62f00c019f05a19d05919b0584a90640f61742531a924f0fa24c0cd24b1482491462460972450f83c91a83c50ce3c20cc3c11473bf1453bc0963bb0f723119522d06b22a0c522913722713622407d22307c1c408831f09d31b084318,
0x11a201a1a105004d0382f806902a03e20a11b17d0340d411c22d06b31b02e22207b24e01e3100393c42ce3bb0102451e519f05a19d05919b0584cb0572470133bd0a51c51621bd1c41c30da1c116111902b22504831302122b06a31902206a00606f11e06911d11a0751a501c4ed00811d0251c6000266003,
0x111d11a0750f71e80f90120fb01111d02526f00206d0072690010002033112f71d719d04e1a10943a307f39809339b05f11902b02a03e17d0340d411c22d06b31b02e22b06a31902222207b22504831302106a00606f11e06911d4cb05711a07526900106d00726f00211d0250002033111a32f607f3a21d7,
0x107c3112f72ef0260f71e824d00e2470133c30203bd0a506a0061c516206f11e06911d1c30da1c11611bd1c411a0751a501c0f90121c600026600326f00206d00750f00d00020302700f0f52a20f32a10f12a01a32f60d411c22d06b31b02e22207b4cb05722504831302122b06a31902206a00606f11e069,
0x10760001811ea0144cb0760000d71e90184cb07600002917507115d2f80003622f90730b30bd0002ab11f0334a90400004cb0760164a904000015d2f80154a90400000b30bd0850070bc0004a90401ac2030270000070bc01a1a10941a304f19f0b119d04e19b05e39b0413980230480662440103ba039223,
0x11c10952440101c600026f00206d0070003bb1a21180681c41eb05004d02c1a001a2f104d19f05a19d05919b0580f62fa2030271a501c4ed0080001a224524624c12006520007e20a16b1a001a19f0b119d04e19b05e3980230480662ef0262030274a90401a501c0f90120002451a224624c0f62fa02d4cb,
0x10580b30bd3622f90070bc4ed0081a501c0001a222924b24f25324c0f72fc00606b02006f01b3c200e31305224c12011b07c2470132220f73bd0cb1c41eb06901f2440101190a706d00726f0022690011c60002660030003bb1a22243102fb12024d00e3c302024701306a0063bd16e06f16f1bd0c91bf1a6,
0x120302700024524f24c0f619c1a11ec08b0ac0e12b20992ac09800801700306c00504c2090f420007e3a10423980230b30bd2030270070bc2ab11f4a904000024524c2ee1a10492fd0190b12000af1290ad08b2b914e2b21ae00201700506d20f0c22081d10091112fd15a04c0501a001a19f05a19d05919b,
0x102604b0050f90120fb0114ed0080002452470f619b2fe00f0f50780f31100f110f2f903804c0040490233990b119e01a0470312ef0260f90120fb01104b0051a501c0002451a224f0f619c1a019a1ed00f0f50780f31100f110f2f903804c0040492fd19b14039b1410470312ef0260f90120fb01104b005,
0x116231307d11a00906f06e11707a1150471130793102fb1190a72440101c600026f00211d02527405b27000b26c03b50f00d11f00a2660030003bb1a22241ee0e219f22c04902339c22b39904e2ef0260f901200024524c0f619a19d2ff0d62f00ab04c0040f000f0490230f51c00f31bf39905e0470312ef,
0x12660031c60000003bb1a224c3000c511a05222b0cc31807031201b1c40a506e0061bd0c91c109506b0241c314426f00226900106d0072030270003bb3c23bd0681ef1ed1a11ec19d2ff19b2fe0f72fc24612024d00e3c306f2520fb24e01e31802e24a0b222811a3c81083c406331a0563c01070681eb1c5,
0x11c31441bd0c91c109506b02026900126600306d00720302726f0020003bb3c33bd1f002e31906f3130b831a05631001f11d02526f00226900127000b2660030003c33bd06930100911b04811903f11707a1150471130793130b831001f0681ef3bc0132461203c30cd2440102241ee11d02511f00a269001,
0x100f0ac0e10f30ad2ac0982f80820080173a30f600306c20b06500504c20007e1a01ed0f10ab19d04e19b05e2f108139802304800404703104d1732ef0260f90120fb0110b30bd2030270070bc2ab11f4a904004b0050002451a224624b24f0f630207c11a0522220f731201b31106e1c40a506e006069301,
0x124a0b23c40633c010706800606f0de1c50962470133bd1f006b0203c200e24c3002241ee1c10952440101c600027000b26c03b06d00726f0020003bb1a20be05004d02c1a001a2f104d19f05a19d05919b0580f63022030271a501c4ed0080001a224624524b24f30322e39e2612071ad2f520e2b01280f4,
0x10de31b08431201b27000b2690010001c03bc3c506f3051730f70a104c0040471031a11410490413a10f539a06022b06a22407d11a00931202e11903f11707a11504711307931906f31a05631001f3c200e04b00520302711d02511f00a26f00227000b2660031c60000001a324624f24d06930430324e01e,
0x139904f2ef05c2232df20106520a0902f808204800404d02c2f104d0f61f10470d73a307f2440101a20be0d50df2030274a904004b0051c60000003bb24624f24c22422a22c30600f0f30ad0f50c10f10ab2f80822f70b72f10810480660f90120fb01100024524624f24c3a20f61f10ce22d06b11a0521c4,
0x11e94cb0762030270f90121c60000003bb24624f24c0f61f20230480662ef0260f73070f901200024624524c39812108b0ac0e12b20992ac09800801700306c00504c20005c20918d2ee0232f70b704800404d02c2f104d0471530b30bd2030270070bc2ab11f4a904004b00500024524624c3980f7307023,
0x10be0f61f21811ea0291752030274a90404cb0760d71e91c60000003bb24624f24c0493080d402600c3770c602505417e1632cd0531c323502b0a60d00512010650d50df1190a720a0bb22b06122506022c07f3a104239b0411a11ec3a21f104806619d04e22204f3981212440101a20be0291754a90400d7,
0x120005c2f81042ee0e004600404930804d02c2f104d0f61f23981212440102030274a904004b0051c60000003bb24624f24c30902817f0c617d0b03760d437f09a02600c02505420106517b04b1790862cd05302b0a620a0bb0d005122c30622b0612250603a10420d52c839b04122204f3981212440101a2,
0x130a3bd0971c10952440101a20be11d02511f00a2030274a90401c600027000b26f00226900106d0070003bb24630b07d22509611a0521c40de31201b2690010001c03bc06f1f300606b0200693043c200e24c30906f3053c40fa1c10951a20be3bd09706d00726f0021c60000003bb24624f30a06520a090,
0x11f03bc01324630b1a20be24401004b00511d02511f00a26900127000b2660031c60000003bb1760e00f60e204904139a0602240a711800911b07c2ef05c22204f19f0b119b05e20106539812120a2cd31102e11503d24d00e11703c11302f31a03a3c302031902231302106a00606f1f30690633c501e24f,
0x127000b26c03b27405b0002471a330c0f81c60003bb1760002451f40622660033bb1760000691771562ee0e004c0040f60e20470b604904219b0f339809339b05f19f1a03a006122207b22504839e1a122a0c511a00922811a31802e11903f11707a1150471130793130b831a05631001f0681ef24d00e3c3,
0x13c91a823119531f09d0f617424b1483c114722913731708324f0fa3c50ce22d06b31b08424c0cd3c20cc22a0c53180702491463bf14522713611a05231201b3151051c416f11907406e00606b0241c10f91bf0ca3bc0132030270f90124cb0764a90402451f41c600006917706d00726900126a0a326f002,
0x131201b06e00606b0241c10f91bf0ca3bc0131c600027000b26f00226c03b26a0a326900106d00706917700024730e1552ef05c04c0502010651a001a20a1d81a330c19f05a19d05919b0580f61741a501c4a90402030274ed0082451f400024824d24e24724a30d0a11a114104c16639a06022407d2531a9,
0x126900106a17800031317900606917706d00706f31000006a17816111a0521c01f331201b50f00d3bd30f26900100006f3100971c600024730e0003bd30f30d24b14824914624f0fa24c0cd3c11473bf1453c50ce3c20cc22913722713622d06b1c416f22a0c511a05211907431b084318070317083315105,
0x11f504831317911a12300022517b00911f00a11731211331111531411d02511931500011a12303f31012200011931504731012200011531402e11d02531317931012231917a00031b31303c31917a00011731202f3131790001133110392660033bb17606a17800031012202226f00206a17800031917a021,
0x122517b2cf31800002b1f705422217c2cd1f600002531a0864cb0760d012400017931905d0d01240002cf3180530d01240002cd1f60514cb07622217c22517b0d531722b1f50000d01240df20302722517b0000d531707b31012211a12300022217c06b31b31311a12300022d31606a31917a11a12300022b,
0x137f31d17e1f80002093200c637631e17e1f80002001f90281811ea17b31b17931917d31f00017e1f80c738131c00017d31f0d42cd1f622217c02617d00037631e09a22b1f502617d00037f31d0b322d31602617d00038131c04b0d01244cb07602b1f700017b31b00c02b1f702917502531a00002617d055,
0x108b2b23240ac3250003260e10b30bd2ac3230000ac3250992093200081fa0002b23240982030270081fa0002ac3230170070bc0053210033220000081fa06c2ab11f2001f900000332204c4a90402001f9000005321225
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
0x100000000011d11c19200000000011b00019100000000000000011a00000019018f11907f00018e0ce05906e0cd0001180cc0a418d18c00018b1171160000000000000000000001150000cb0000ca00000000000000018a18906d0000a306c11400011318818711203101104600601601f02000400902f02e,
0x104712712612500000000003f1241a019f19e00000000019d0000000d519c0000000000d40000d30000d200000019b0000830a70000d100000000000000000019a00000000019912305b12208204d0001981970d00320810710a60001211960a50cf07005a06f00008000012011f11e000195000000194193,
0x10001ac1ab1aa0000ac0001a90401a812d0000000000001a700012c0da00000000000000000012b00012a0870000000000000000000000d90861a60000001a50000000000000001290000000000000000000000000ab04e0d81280000001a408500000008402a0d70330000aa0a91a30001a20000d60a81a1,
0x11c007308a0890001bf1be1bd1bc1bb0000000000000000000000001ba0000000000000e10001b91b80000000000000001b70000000e01b60df0de0000000af0ae0ad1300720000dd1b504904804f0001b41b31b20001b112f0000000dc0000000000001b00000000000000000000db1af1ae00008812e1ad,
0x10000171350e80001ca1c900000013400008c0260001330000e71c81c71c60001c50e60000000e50e40e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001320000000000000001c400005c1c31310001c21c100000008b0e2000,
0x113e1d213d08d13c1d10000000000740000000b31d01cf0000000000001ce0000000350000001cd00000000000000013b0ea00013a00000000000000000013913800013700000000000000000005d0e91cc0000000000b20000000001cb0000000000000000000000000000340b11360000000000000b0000,
0x100000008e0001e00f01df1de0001dd1dc0501db1440ef1431da1421410ee0b71d90360000001d805f0b605e0000000000b50001400000000000000000000ed0000000000001d70000000000ec1d60000000000eb13f0001d50000000000000000000000000000000000000000001d40b40001d3000000000,
0x10000000000000001f30000000000000ba0000001490770001f20611f10521f00000600761ef1480751ee1470000b91460b81ed1ec0230510000000001eb0001ea1e90001450000000000000000000001e80f20000001e70000000000001e60000000001e50f11e41e30000000000000000000001e21e1000,
0x10be0000000630bd1510000000000000000000001f81f700000000005300000003904a1500000000000381f600001801b0bc00000009000000003700000000002c0270780000000001f50bb14f0f414e14d00000000000014c0000001f414b0000000000000f300000000000014a00000000008f000000062,
0x10130000000f620c00020b00000000000020a0000000000000002090000000000002080000000000002070000000000000002060000000000001532052042030002022010000000002001ff1fe1fd07900000009100000000006404b0f50000001520000000001fc1fb0c00000001fa0000000001f90bf000,
0x10000000000000000fd2210fc0fb0fa09709609509422021f21e21d21c00000000000000000004203c04103b0c315b15a1590f909300000000000015815715615515421b21a0f821909221806500000021701d0f70c22160c101921521421300000021221121020f00000020e01c02903a00000020d01200b,
0x100000000000000016200000000000000023400000023300000023200000006816123116006709800000010310215f10110000023000022f22e22d00022c0c50c407a0000000ff0fe22b22a00000000000000000000000005422922822722622500015e15d15c000066000000000000224223000222000000,
0x1000000000000236000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235163000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023a239164000000000000000000000000000000000000000000000000000000000000238237000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x126b00b15240a05400026900120040a05400026600721450f0130001c916421350f01300011f00621250f01300006d00420b50f01300040a0542024041fc20213b4072030060f52241da4092044a801802820c2461ef40b1524ca0c004a20d2681f54ec21506c2113ff1fd4011fe4031ff40d20100050f013,
0x123a05231508406e00311200506b01706902b1172221152213bc1333bb1c511d0f711b0911190644a80184ca0c026b00b06d00411f00626900126600750f0130004ed1bd16620a40a05400027401420940a05400027206820840a05400027004220740a05400026f02720640a05400026d16520540a054000,
0x123a1bd1661c32171190641c521811b0914a80181c721911d0f74ca0c011f00626900106d00426f0272660071c91640004ed0230051150a81130ff31203706e00306b03806902b1172233be0af3bb1c611d0f711b0911190644a80184ca0c01bd16611f00626900106d00426b00b26600750f0130004ed1bf,
0x10f701c4ed0231a503c0fb01900004c0f20f419c19e0f019a4a923b1111c52281c32271c12261bf2251bd22411c22a1c916450f0134ed0230001c60002104ed0230001a503c20f4ed0230000fb01920e4ed02300004b0090051170a91151001130ff31203706e00306b06206902b3c20b13bb1c71c01111bf,
0x102d0030730b115635712d0070120b300a1571030004a820320500415909913c2ac11300802d0ac01f00313d0b11550af1533591ad0070120b300a0004a820320500415710304515b1b31591b21571b100015c3620980301a30fc1a12201a503c4ed02300004c19c19e19a0f90690fc1a20300f80151a1216,
0x10070124a923b19b1c30f104c19f1c119d1c00f50800f30702fd14e2f606139c1f12f206039a1472f00740460080491f404d0672460833120372480aa31405224c0d83180bd2530ab31f07806e0530fb01904b0092740141c600050f01326f02726b00b26900100011d3a710401f0af1880ad0fd2af1d3008,
0x11120b001f0ad0fd0af0fe04d06724c0d83180bd06e0531571ac3570871591ae3590da04b00926f0271c600050f01300024411d0b215b0f700910501f0b10ca0ad0fd0af0fe2b30ea00802d00307335708715a0451590991571030050b436209820f03e20808220405a2020310f60150f906915d0110b300a,
0x10ad06c0af06b2ae1d22ac1d00b115700402d00910500307320405a2020310f60150f30700f906919b0e219f0e419d0e33a710404d06706e0530070120b300a3570873590da0f104c0f51210fb0191c600050f01300024411d4a815b2f32f123c0080470610490b72f70822ee0a42090ea2000b22b20ca2ab,
0x120b0d300910520405a0f60150f30d42fb14b2f90f20480080470742f123c0f51210f104c24608331203724f12a31b0bf2511a631d0f40f906919b0e219f0e419d0e33a710404d06706e0530070120b300a3590da35e0db0fb01904b0091c600050f01327206827004226900100024411d4a815b2f323d01f,
0x11050f60150f50d20f10d12fd0ba2f90f20480080470600f30812f323d35e0db2480aa31405224f12a31b0bf2530ab31f0780f906919b0e219f0e419d0e33a710404d06706e0530070120b300a36209815d0110fb01904b0091c600050f01327401427004226b00b00024411d4a815b23e0eb00402d00313d,
0x11001130ff3120371bd13311f00626900100011c3bc1be1c01c206f1680080490ba0470742530ab24608304d06731f07831203706e05304b00927401426900150f0131c60000002fd2f011d16701f0b118a0af1160ad1150000b22b805501f0af1160ad1152b913f00202d0050eb0b115720f03e20b0d3009,
0x10690263121a231112406d00426900126600700006e11316900511b03f11904611712611512511312431e09031003606a00306f1682311c41c31cc3a714e3c903406902b11f00627401426600706d0041c600000020f2fd20011c1a30473ba3bc1be1c025223f0e71c41022240d611a00511910111715e115,
0x10004a800815709a02d0051ce0031cd0000060082aa3542010210451591aa1571a915b1ab00015c35502001f0b11120af1870ad1860000b22ab01d00306b0bc0690263181a431112606d00426f02726600700006e11716b00306b0490690263141a331112506d00426b00b26600700006e11516a00306b01a,
0x10d52f10472020f124101e0d10c30cf07902a02e0270352cd09b0290390d70280004ca22337617817a0240d20d40c501e0d118c0cf18b0000d60d20d42cd09b02e02703502b0c42cd0a300002822337617c0240d310601017f1be17d1bc17b1bb1791ba00020f18038424001f0ad21a0b11550af1530b300a,
0x10b11bf0af06902b39a05b3c30e83bf0b03bb0251a216324d0612490602450220f91202f70d02f304c2ef06e2220b62cd0cb2010210090972ab01d0b300a35502015d01100701222404f2cf0cd02a04117e01017b04017d03b17903a18101b4cb0184a90c111f00626b00b06d0042690011c6000266007000,
0x109702a04117e01017b04017d03b17903a18101b4cb0184a90c10000d520320c15b24208311c1683120373bd1342690011c60000001be1c02461c206f10706919f0fb19d0fa19b0f94ed02300004c0f905600511d0aa11308411b16011910111715e11510031405206e00306b0171c31c83bc0162461ee1c1,
0x106826b00b26600706d00450f0131c60000000d52f10f11a30472440ec00409936012e15804515b24220d19420418f2d91442d008d22e0d922704d15d01115709a00909702a04117e01017b04017d03b17903a18101b4cb0184a90c10000d520331431d11b24302d0050ec0030733601b0357087007012009,
0x105306f1071c31c93bd13424714739b1c21c10b11bf0af06902b2251db3c70e93c30e83bf0b03bb0252ce18d2511f324d06124906024502220224120102100909702a04117e01017b04017d03b17903a18101b4cb0182ab01d0b300a35502015d0110070124a90c12ef06e2f304c2f70d02fb19b11f006272,
0x11672fc03e04b00900011d04c25224d00600835635c2b220f0f724502d00313f0050b42b805536209815d0110090b22ab01d0b300a4a90f50071cf00020020e02a00306902606f10131104606d0042660070002001c206a11902f00511904611b24331c15131504931003606a00311716b11516a11316911d,
0x102015d0114a901c0f616c00011d04c25224d15a0082470150f519f0f319e0f119d2fd2460f90560fb01900011d04c25224d0f616c0d02f60610f00150460080f50800f30700490ba2f01670f90560fb01904b00900011d04c25224d0f62fd2461d420808200402d2f60610030730460082020310490ba2f0,
0x12ab01d2b805515b23e15d0110b300a4a901c0f616c24c0d82480aa2530ab04d0672460832451a131108f3120373140523180bd31f07804b00927401426f02726b00b26900126600700006f11d1080c90ac01f2b22450af1540b115635d1af35712d20e02a15804520102115709a0070122ab01d0b300a355,
0x10992ad13c20808220405a2020312f60612f20602f00740460080490b72ee0a40050b42000b220f05d3620982ab01d2b805515d0110b300a04d0664a901c04b00900000924724424924d0f724804515909915710320405a2020312f20602f00740460080490b72ee0a40050b42000b220f05d008247362098,
0x100050f01311f00626b00b26900127206827004226f02726600700006f00924a0150f30d40f50d20f10d12fb14b2f90f20480080472490f90560fb01904b00900024724924e2500f604c16d0150f104c0f50800f30702f20602f00740fb0190002472490f60f804724901f0b10ca0af0fe0ad1132b30ea159,
0x11970f10a52ee1462f11f004c16d0f724825113a24f13824c0e82480b024508b3c71393c51363c21cb3be1353bb13224610722f12b22d12922a1a52260d71c41021c315d1c115c1bf15b2240d62230d511a00511923031108f3180bd31b0bf31d0f41150a81170a931203711308431405211d1080fb0191c6,
0x115d1c115c1bf15b11a00511916e1150a81130843140521170a931203711d10850f01311f00626900126b00b1c600027206827004226600700006f0f624b0150f91950f506f0f106e0f30590fb0190002220f62ef0c602a20f1a72011a031108f31f07827401426600700006f11916e0150f506f0f30590f9,
0x10912240d62230d511a00511916e00924a11d1081130841170a91150a831f07831405231203731108f11f00627401426b00b26900126600700006f00214604c16d2ef0c624508b3bb1322230d531108f2480b03be1352260d724f1383c513622d12931b0bf25113a3c713922f12b31d0f41c41022461071c3,
0x116b06f00200011700f16a06f00200011500e16906f00200011300d0531c600050f01306f00200011d00c01e0d507f0cf07e0d30580d106d2db1e92d01dc2ce14002402e0271ea38424020e02a2010213550202ab01d15d0110b300a0070124a901c0f624b18101b0d70280291d82311a82260d702b1604cb,
0x104f02a02e0270352cd06a0290390d702802505e0004ca2232242263760d410909b0d30a30000d60d42cd06a01017f1b417d04817b04717904e0001802003770570b502402e2cd09b0271420d30580290390d70280004ca2232240d402a2cf24d02d0050eb00307335e0db35708700000600820a20315b24c,
0x14a901c1a20301a109619b09319f09519d09431003631301a3bd0173150491bf0af3bf0381c10b13c306206a00306902b3bb02511d00c04b00911500e11300d11700f11f00626f02706f00206d0042660071c600026b00b2690011a503c4ed0230000f704c24420024e01e0cf07e0d30580d106d2d008d2ce,
0x119d09411500e11300d11700f11d00c11f0062740141c600004b00926600706d00406f0021a503c4ed0230000f704c24410a04102b05017e0102da07f17d03b17b04017903a0d41093770572300e53a60f325223f04600804914539808a22704d2250292220a711a0052fc03e11904620e02a18101b4cb018,
0x131f12c20f05d2b805526b00b26900106d00406f0022740140000b200911907a00511912c11b0a731e09022308a3c90343991ec25314d0460082fd1230490b720f05d2ee0a400802120024e31003606a00306902b3bb0250070122b80552ab01d0b300a35502015d0114a901c1a20301a109619b09319f095,
0x10070122ab01d0b300a35502015d0114a901c1a20301a109619b09319f09519d09424410a1c600026b00b26900106d00406f00226600711500e11300d11700f11d00c11f00604b0091a503c4ed0230000f704c22210b01f0ad06c0b10a20af06b2ae0b32ac08c20512720303231504931301a06a00306904a,
0x117b04717d0480000d600937702b16f01017d03b17b04017903a0d410917f0dc18101b0004ca22320122422637624f01f0ad06c0b10a20af06b2ae0b32ac08c2051222030cf2f30762f10752490332470163bf0383bd01706a0030690263110a711a00511907a0080212000ce2ee0b80480080471eb3990e1,
0x117f02720525001e0d11180d311a2d11de2d51e302602e0cf0cc0250b52cf24d2cd06a0d504102b16f17e01017d04817b04717904e37624f22b08522704d2250293190bc31504931301a0290390d702818101b26f02726b00b2690010004ca22320100911b06b17001e0d30c40d10c30cf0790d509717904e,
0x11bd17e01002b16f17d04817b04717904e0290390d702818101b4cb01820f05d2b805523003f31e04a11a00511907a0b300a4a901c2690011c600011f00611d00c11700f11300d11500e2740140000f700906904937725114f31404d3be0332260ef24807637a0df2f212226b00b1c60000000f711b069049,
0x10270352cd06a0d504017a0101791710d31060290390d702818101b02505e0004ca22322d23137617e17c2520f102a0922d61910ce01e0d503a0d10f80d70280004ca22d0d21791710bb3120293bc0162240ee2460753780ae2f00cf20208c2ad06b0ae01f0b11890ad06c2ae0b320525002602e0251e8385,
0x125203423003f22c0863c806331e04a31a0be06800306b17011a0052fd12311907a20f05d0080210070124cb0182b80552ab01d0b300a35502015d0114a901c22210b04b0091c600027401427004206d00406f00211500e11300d11700f11d00c11f0060000f704c20117201e0d111e0cf0792db05002a02e,
0x12d611c2cf0580d20c517b0dd1790710d503b37b0de3790ac02505e37705718101b11500e11300d11700f11d00c11f00627004206d00406f0022690011c60000004ca1a32232001c204917d10c0f102a0c22d611c0d20c517b0dd1790710d503b37b0de3790ac17c25202505e17f0dc37725104800804714d,
0x111700f11d00c11f0061a503c4ed02304b0090000f704c17a1782540cf2020cd2f10752ce04f2470162250293bd01731301a06a00306904a31f03f1c600026900106d00406f0022740140000f70490d502b23011b25308611a00531a0be11902f06800306b0173bc01624605f39a05b22d0f122404f02a0c2,
0x139b05f2cf0cd2470162030323bd01731301a06a02f11800511b25323105002a0412da07f0d40c517e01020e02a0d310617d10c0480080470222ef0ce1c30e63ba08b24410a1a20301a109619b09319f09519d09402505e37705720117218101b22210b0290394cb0184a901c1c600026900111500e11300d,
0x10022690011c600004b0091a503c4ed0230000f704c07b08611a00531a0be11902f06800306b0383be03324814839c13122608d02a0922d107e0ce01e22d1710d503a0d10f80d702811500e11300d11700f11d00c11f00627004206d00406f00226b00b1c60000004ca1a32001c20490d217925505b22404f,
0x104f2d81932cf06d0d001e0cf07902a02e0270352cd06a0d504017a2541792550d310617d10c04800802505e0470221c30e63770572ef0ce20117222210b3ba08b24410a1a20301a109619b09319d09419f0950290390d702818101b4cb0184a901c11500e11300d11700f11d00c11f00627206806d00406f,
0x13171f706a0030690633c90342530772fc03e20e02a2010210090662ab01d0b300a35502015d0110070124a901c04c07b26d16506f00206d0042740141c600011f00611d00c11700f11300d11500e26900126b00b0000f717b09c0d911a00531c1fa11902f06800306b0173bc01624605f39a05b22f144224,
0x106d00427401411f00611d00c11700f11300d11500e26b00b0000f702a0250d40cf2561190ce01e2d31e00d115802402e02b0b62231092cd06a0270ef0d50400d315a37c1b637a0dd0290390d702837705718101b4cb01822704d31504922502922912811a0051190322020312f00512470163bd01731301a,
0x122f1e73791d91790922d91922ce0cc18101b4cb01815709a20405a2f20b92490333bf03822502911a0051190322020312f00512470163bd01731301a06a0030690633c90342530772fc03e20e02a2010210090662ab01d0b300a35502015d0110070124a901c04c07b17b09c1c600027206826900106f002,
0x10210090662ab01d0b300a35502015d0110070124a901c04c07b1c600027004226b00b06f00206d00427401411f00611d00c11700f11300d11500e2690010000f70250d40d12570ec36012e00402d20d19c1580450031d12fb14c15b2332af06c2500e90ac01f3c61510b11620af16117c01031d0d917f0ae,
0x102a0250d32581142b51d50ac01f0040990af15415804515b24c20b0d32f914a24e1373c41f90b123431b08617f0df22d1e537b1dd2d711b2d011815709a20405a2f20b92490333bf03822704d11a0051190322020312f00512470163bd01731301a31504906a0030690633c90342530772fc03e20e02a201,
0x12f614924d05c3c306222b08511a0051190322020312f00512470163bd01731301a3190bc06a0030690633c90342530772fc03e20e02a2010210090662ab01d0b300a35502015d0110070124a901c04c07b17b09c26f02706f00206d0042740141c600011f00611d00c11700f11300d11500e2690010000f7,
0x106f00206d0042740141c600011f00611d00c11700f11300d11500e26f0270000f702725b01017f04117d03b17903a18101b4cb0184a901c17b09c0000f702a0d525a01e0d12570cf2560d70284cb0184a901c0d32580000f702a0250d42590e017e01037f1e217d0c21791592d411a18101b4cb018208082,
0x100f11300d11500e2690010000f702b25c01017d1b817f0ae17907137f0f03790ee18101b4cb01822b0853190bc22502911a0051190322020312f00512470163bd01731301a06a0030690633c90342530772fc03e20e02a2010210090662ab01d0b300a35502015d0110070124a901c04c07b17b09c269001,
0x10f702c01e0d507f0d311f0cf11d2db0500d10c30d70284cb01823003f11a0051190322020312f00512470163bd01731301a31e09006a0030690633c90342530772fc03e20e02a2010210090662ab01d0b300a35502015d0110070124a901c04c07b17b09c2740141c600006f00206d00411f00611d00c117,
0x106a0030690262ef0c61a503c04b0091c600026900126600706d00406f0020f702c00022222420331025d0150f104c0f91960f50800f30702f20b92f00512470163bd0172490333bf0380f702c0fb0191c600026b00b26900100022406b04d07c25902402e0d525a02b25c02725b0290394cb0184a901c000,
0x10090f702c1c600026600706f00206d00400022220f22417302135502000907a2ab01d15d0110b300a0070122000464a906411800511b0a711f00611d00c11700f11300d11500e0002223110430301a11301a30e119f07219d08919b08839b05f3980b804800804d07c0470222470162440253bd0173ba036,
0x117d0ac11800537814111b02911500e11300d11700f11d00c11f00600002517a18031217822525e0301a11bf1a30e119f07219d08919b0882010213980b800905d0480083550202ab01d2b805515d0110b300a4a90f504d07c00713b20325d0470222440253ba03606a0030690263110432ef0c61a503c04b,
0x100700002502a17a4ca0d425f0150f50a60f30810f10a52f708e2f30762f10750480080f90562470163bd0172490333bf03824d05c3c30620470222440253ba03606a0030690263110432ef0c60f702c0fb01904b0091c600026600706f00206d00426f02726b00b26900100022204c09d0ad17e010203032,
0x14cb02400002926000511906411b0914a801811500e11300d11700f11d00c11f0060004cb02401017f04117d03b17903a0d425f18101b00002502a17a4ca1740580d201e0cf0920d106d17825e2ce14022407c04c09d31301a06a0030690263110432230b52cd06a0d702818101b26900106d00406f002266,
0x10251760ed2cc0b522226102a1744cb02400002517a2620dc2000cb17e22b0d409b3771d70d30a32cc0b602a17417b1750d704b4cb02400002522226100306b07c06902604c09d31104322514122305e37912f37704706d00406f00226600700002517b17501b4cb02400018103d0284cb0240000d704b039,
0x11764cb0240d704b00002b22317a0d40d226400306b04906904a31404d31f03f06d00406f00226b00b27401400022723011b17702135502000907a2ab01d15d0110b300a0070124a906400020111909e01e0d51170d30c40cf07920005717d04817904e0d704b18103d00002b2cc0d037726326217b175000,
0x102300011a1c41a217804515b2321592310ac01f0b11620af16117f0ad20303215709a31301a00907a06a02f15d0110b300a20109e1c30654a906411800511b17723105022608d3780712da11d2d107e1780c50ce01e3772630d10c32cd0ed26900150f01306f00211500e11300d11700f11d00c11f006025,
0x111f2d118e2cf0580f702c0fb01904b0094cb0241c600026900126600750f01306f00211500e11300d11700f11d00c11f00600002b2230d32660150f522e0f322d0f122c0f702c0fb01900019a19c19e0f804d10d15f04c0fc4ed02300002b1a30f926506904d22f19f0fb19d0fa19b0f90f82294cb0244ed,
0x11c30652ef0592f208104b0091c600026b00b26600750f01306f00200020004c0f31191790150f506f0f30590f106e2ee02204600804d10d0f926519f07219d08919b08804910c39808a1a21781c50e72440253bd0173ba03606a02f31104620109e1c306511800511b17723105022608d22404f17c0c42da,
0x100406f0020003a604c2f731e2680080470f30490762520342490333c80903bf03806a00306904a31f03f11a0051191792f208104b0091c600027401426b00b06d00406f00211500e11300d11700f11d00c11f0060002002303a604c0f32670080490760470222490332440253bf0383ba03606a02f311046,
0x102224d05c2440253c30623ba03606a02f3110461c306511800511b03f31e2682f60a62ef06f04b0091c600026f02726600750f01306f00211500e11300d11700f11d00c11f0060002002303a604c0f517a0080470f304908e25203424d05c3c80903c306206a00306904a04b0091c600027401426f02706d,
0x131e04a11902f06800306b0171c30e63bc0163ba08b2460752441450480080472442f00a50f00150f517a0f326704d10d19f07219d08919b0883a70e539808a11500e11300d11700f11d00c11f00627401406d00406f0022690011c600004b0090f702c0fb0190002230d52002300f81a326900804908e047,
0x102931f03f06d00406f00226900127401400022523011b17c0502da07f23026b20e02a2011170f917b2cd0ed00002b2230d526c06904d15f19f0fb19d0fa19b0f94ed02300002b0f917b26a1a32690000d52002232300f826b0150f52390f32380f11634cb0240fb0190f702c0000d50f81a226a03f11a005,
0x100c11700f11300d11500e0000f822322523020026e17a0f40150f31790f117d2440253ba0363110462470163bd01706a02f1c30650f702c0fb0191c600026900106f00250f0132660070000f82301192003a604c26d0080490750470222f00a52ef06e04b00900024524604c0f117d00306b01a06904a312,
0x111800511b17c23105022404f2da11e2cf06d0d001e0cf07917907137912f17a2640d526c0d32660f917b11500e11300d11700f11d00c11f0060d704b00002b22326f10d19f07219d08919b08804c26d3a70e539808a1a21781c50e73bd01706a02f1c306511800511b17c26900106f00250f01311f00611d,
0x104017903a18103d4cb02402b09f0000d50c702e02517602926002b09f00002604427022326f00002b09f02911a00522407c31301a11909e06a0032000cb0690260d409b0d30a304c09d3110432cc0b60d704b26600706f00206d00426900111f00611d00c11700f11300d11500e00002b22227009e20026e,
0x102306f00206d00426900118103d2cd07d26600700011b2250d20f32710150f30d40f50d20f10d10f91202fb14c2f914a2ef1ed2220433100262440253ba02b24e1373c41f82500e93c61fb0f702c0fb0191c600027206827004226600700006904d0c806a0d704b0d50c70002cd07d01017f04117d03b17b,
0x12352291281a00303171f61a305b3c01ca19f07239b05f24a1f23980b804800804702219d21c19b21b2f41992ef0592440253ba02b2470163bd0bb17e01017d04817b04717904e3760352220433100260f905604d0c806800306b01a3120290d50c70d704b0260444cb0241a503c26d1651c600004b0094ed,
0x119f21f19d21e19b21d2f60a62ef06f2440253ba02b2470163bd0bb0b300a4a90f617e01017d04817b04717904e37603522204331002604d0c806800306b01a3120290260441a503c26f0271c600004b0094ed02306f00206d00426900118103d2cd07d26600700011b2250090f52721190ce01e2d31e10d1,
0x12440252220433bd0bb3ba02b31002606800306b01a31202904b0094cb0240f702c0fb01918103d2cd07d0260441c600026900126600706d00406f00200011b20122517e0c90ac01f2b213e0b10a20af06b2090e02ac08c37f0f020313022b0851a00303191501a305b3c205c39b05f24c08e048008047022,
0x10f905604b0094cb02400004c2452270d32480f12740080490760470222f20812ef05904b00900004c2452480f327305f39a05b0480081a22370470220d22712ef0590f20150f52720f117d0f905604d0c80080213550202ab01d15d0110b300a0070124a90f617e01017d04817b04717904e376035247016,
0x115d0110b300a0070122030ae4a90f617e01017d04817b04737603522209d0f90561790713790ee0cf0cc2cf14222517e04b0090f702c0fb0191c60000d50c70d704b26f02726b00b02604427004226600706d00406f0024cb02418103d2cd07d00011b20104c27514804800839c1310470221a22362ef06e,
0x104908e0470222f60a62ef06f0f40150f12740f327324d05c2490330d201e3c31503bf14f0d111b31808531404d2d61e622a0f02260ef3811b937e0e037a0df20b1d620813e2040b32b41142b30c92af06c22c0862440250ac01f31a0be3ba02b0b10a20af06b0680032ac08c06b1700080213550202ab01d,
0x106506f00250f0131180a00001c327800511f00611d00c11700f11300d11500e11b2770001180a001a06a00331202906902622417331104322303537705720e02a20127626900106d00406f0022660072cd07d02604418103d00011b27700306b07c0690c804c27522517e06f00206d00400011b201276008,
0x10350260442cd07d37727a00022317f06226f02706a0a10003c327f03826b00b06a0a10003bf27e04926b00b06a0a100031527d01726900106a0a10003bd27c01a26900106a0a100031327b05718103d20110e00037727a02a20110e00020e27902f20110e1c32781180a000006a0a109e1180a000020110e,
0x10f328514904c10f24d2830002f62840b904c10f2492820002f218305104c10f2472800002f018217320e27922317f00022418109d22317f00004c10f05c1c60003c327f00024d2830331c60003bf27e0002492821271180a031527d0002052810161c60003bd27c0002472800321180a031327b000203180,
0x102402b09f0000d128b0ad17e01037814317d0c217b15a1791592cf05820318018103d0260442241814cb02402b09f0000d328a19a2f62840f818400022a2891982f21830f81840002262880150fb0190f52860f32850f702c0f12870000f818404c2f21830000f12870802f01820000f52860702f0182000,
0x118500017d2901e422a2890260442d528d00037e28f1df2262880260442d128c00037a18509202b09f4cb0240ce11000017928e1900ce1100002d528d07e0ce1100002d128c01e0d704b0d328a0d50c70d128b0000ce11001017f0ad17d0ac37814317b1581790f82cf06d18103d2031800260442241814cb,
0x101018103d17928e17b29217d29017f2910002931b737e28f00017b2921b520528137a18500017f2910de37a
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t :=
  size_ge_add_two_of_restrict f_2 ⟨0, by omega⟩
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_0]; exact lower_3) (by rw [eq_2_0_1]; exact lower_4)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_1_2_0]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    8 (by rw [eq_0_2_0]; exact lower_1)

end PEqualNP.Outside.V_meta_126244__k9

theorem PEqualNP.Outside.V_meta_126244__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743853234520835 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743853234520835 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126244__k9.upper, PEqualNP.Outside.V_meta_126244__k9.lower_0⟩
