import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125915__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (1229781838448226528 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0x5544fac8 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0x50e0 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0x48 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [7, 12]⟩], 13⟩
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
theorem eq_2_1_0 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨1, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 4 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x10000000000000001cd0000000001150000000001cc1cb0a20630420000001550e10a11540000000001ca0000710000001530e00ba0810001c91c81c70000700b911400000000000000000000015200015105c0390001131c60b80000df1c51c40001c31c215011201e02c05500a00d01901800200501d062,
0x10bf04a0490480001d61590900e90be0430e80001170000bd0e70720000bc0000000000000000000000000000000000001d51d41d300000008f0000a405608e0840830000000e61580bb0000650000000000000000e50000001d20000001d10a30820e40e31160001d00001570e208d0001cf1560521ce064,
0x10001de1dd1dc0000000eb02f0000a500000005d00000007400015e0440000c000000011c00000000000000000000000000000000000000011b00000000015d00000000007300011a02d00011915c00000000000015b0921db1da00000003c0000000000ea0911d91d800000000015a0000000660361181d7,
0x11f31f21f10000001f01240c40c30c20001ef0c11ee0001ed0000000000000000000001ec0001eb0000000001230850ec1220000001211ea1631e91620001200000000001e800009316111f1e71600001e61e51e40001e300000000000000000000000000000000011e15f1e20001e11e01df00011d000000,
0x10000a600000000000000000000000000005316912a0000001680c80c70ee0000941671660001291651fb0001280c60001fa1f90000000000001f800000000000000000000000000000000000000000012704b0000ed0c51f70000001261641f60000000000000001f51250000000000000000000751f4000,
0x120d20c20b0f100000000000000012c00000001a01220a00000000000020900002e16f0f000020800016e16d16c00020701720612b00000000000016b00000020500000000000020400000000016a20320200000000000000000000020100e0000ef0000002001ff1fe0000371fd1fc000000000000000000,
0x10cb2191320000001781311771300f412f0000000001760f317500000000003a21812e0ca0000000000f20c900021700017400017300000006721600000000021521400017200000000000000000000000000000021300000000000000000021204517100000021117021012d00020f0a700000020e000000,
0x10770000001371360cd22b04e04d0000aa00018022a06913500022900022800017f2272260002252240000a922322209613422117e0860cc0000000000f704c09517d22006817c00021f0000f617b0f507621e00000000000000000000000000000000000021d17a21c00000003221b00021a1790a813305e,
0x10000000002370fb2360000000590000000d000000000001303100013900000018207803d0000000000cf0000001810ad0fa0000000000302350000580500ac0000002342330002320ce04f06b2310f90572300000000f81380000ab06a00000000000000000000022f00000022e00000000022d00000022c,
0x105400813b00000001024624500000000000000000000024400000000000000000000000000000024300000000000024224100000000024023f00000000023e23d00000000023c18323b23a2392380000fc0000000d103b03400000005f00000013a00000000001f033000000000000000000000000000000,
0x100000000000000000000025d18b25c25b25a04604003f05a00000025907925825700000000000000018a25625514114013f0ff0870af0d200000000000018925425318825213e1870fe13d0281860971851840fd03e0512512500ae01424f24e24d00000024c24b24a24900000024802401502700013c247,
0x100000000000000000000008a00000000000000026800000019000000018f00000006007b10210118e26700000018d14209808907a0000002660000000000000000000000d300000000000026508800000000000000000000000002510026426326226100000000000000000000000000000018c26025f25e,
0x100000000000000019326b19200000000026a0000000000000000000002690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001910d4000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026e26d26c000000000000000000000000000000000000000000000000000000000000103000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x126b01f23c40a09800026904018240a09800026700824e50f0100001c914224d50f01000011f00a24c50f01000006d00224550f01000040a09823840423720001140723900600f22221740923a4a801302824624422240b1824ca0ad04a2472662344ec24f06c24b3ff23b40123d40323f40d24100050f010,
0x10fd11b0271190964a80134ca0ad06b0d03c814326700806d00211f00a27200650f01027500b0004ed1bd1931111c116d1bf16c1bd16b1c71861c513c1c31854a80134ca0ad1c91420004ed3c814324440a09800027500b24340a09800027200624240a09800026f0af24040a09800026c00323e40a098000,
0x111718b11d0fd11b0271190964a80134ca0ad1bd19311f00a26700850f0100004ed1bf26f11b11200931c03211525e06800111d0fd11b0271190964a80134ca0ad06b0d03c814311718b11f00a27200650f01006d00227500b0004ed1bf06e26e02f31104706e00111200906901e11725f11525d3c716a11d,
0x10001a50202494ed0150000fb00e2484ed01500004b00500911704911508811307931002f06e0010690123c11ff1c01111bf26f1bd19306b0d03c81431c31851190961c513c11b0274a80131c718611d0fd4ca0ad11f00a26700806d00226c0031c914227500b0004ed01500911504811307931002f06e26e,
0x119b0340040490f704717d3a41f83991f104b00500024504c25019f14500404913504717d39e1f63991f004b00500024504c24a19d14401d19f12819d16419b1fa1a31841a10fc4a80131a50200004cb3a62701111c50ff1c32631c12621bf2611bd26011c2641c914250f0104ed0150001c600024a4ed015,
0x104b00500024504c2500f50d50040490cc0470852f40832ef0e204b00500024504c24a0f30d40040490cc0470852f40822ef11504b00500024504c24a0f11940874cb0130f918a4a90fc1a001d4ed0151a50200001c411a19c19e19a1a210300c0f92590f70590f52580f32570f12564ed0150fb00e00004c,
0x104800406b0570470853ba05211d02411f00a27500b1c600027200626c00326700806d00204b00550f01000022304c2ee06e20f2fd2450d712e02a0d12ce0700ce0180d51400d30fe0d10ae0d70140004ca22517919502b17f1ef17d0c317b0c21790c100018020f3840d60040491370470852fa0712ef0e3,
0x10773130ac31104f06a0010690123c100d24b04d0460040490952450d72fc08f11d02411f00a27500b26f0af26b01f26904026700806d00226c0031c600004b00550f01000039922339e0f704c2ee06e20f1960091190a411505c31f03311311b11715b11b0353c802d31c0323160303110ab25204e068001,
0x10950000d602b0f70d21a30492442710170b11c80af1c70ad1c60000b22b809905415b1e51591e41571e300015c3621970180d51cb0d10620cf0410000d62070d22d20b000106903206b0ac31d11b31215906d00227200626904000006e1130280091190a411715c11503b11315911b03531f03a3190fa315,
0x103e2290312d20411bd0ed1bf0c61c10c711f00a2720061a50204ed01500002b0f70d40cf04c3bb2512ee27214f2aa0190ac0170080610b10d30af08900317200517317f12300713a2b80990b300736219715d0530004a80d40cf38520020e1980180d51520d10b90cf0802cc0392010a22230742ef133399,
0x10631bd0ed1bf0c61c10c706b05711f00a26904006d00226c0031c60002670081a50204ed01500002b0f70d40cf04c3bb04927300911d07311914111709711508811307911b07a31d05e06e19620e1981c31672010a24a903d3840c11780d23980742220392cd08039f04a1a201d1a104519f03f19b05919d,
0x10010690123c100d24b13624717e2f50552f10e420704420320a00813d15605415b18f15918e2b00382ac1c30ac0170b10d30af08917f0922000812ee2722500f70b300715d0534a903d37715f1780d239b12422512e2ce07039f04a2290312d20413a41271a201d1a104519f03f19b05919d03e22e17b2d9,
0x11bf0c61bd0ed3ba0520b300715d0534a903d37715f1780d239b12422512e2ce07039f04a1a201d1a104519f03f19b05919d03e2290312d204111f00a26904006d00226c0031c600004b0052670081a50204ed01500002b0f70d40cf04c24527400911d0e911910111709711508811307911b07a3120ce06e,
0x10cb2da08c3840c11780d211f00a2670081c600004b0051a50204ed01500002b0f70d40d20cf04c27513d00910115605411800911d0e915b18f15918e11709711508811307911b07a3120ce0ac01706e0010b10d30af08906901217f0923c100d20008124722424b04d2ee08504600404927306b0571c10c7,
0x109711508811307911b07a31002f1c320706e1961c120320e1981bf1fe1bd1fd3c916e3c52042010a23c100d25323024f22e2ef22024b04d0460040492712452743a71663a31f739f04a3980741a201d1a104519b05919d03e19f03f0d70144cb0134a903d2220392cd0802290312d204122d21d2d61cc231,
0x11bf0c61bd0ed1a30743ba0523991f22440a81a026522903122203904c27519b05919d03e19f03f2cd0802d20412010a226c00326700806d0021c60004ed0150000f70d40d20cf2ee02b27700911914111709711508811307911b07a11d05f11f00a00002b04d1bc1be1c01c206f27600911d065119141117,
0x106511c0091190be11704911504811304731705831002f04b00511f00a26c0032670080002002ee2f511a06f19906100317200517300713a2b80990b300736219715d0530004a800820e0290170b11c20af1c10ad14f0000b22ab01a1031c50ee11b0353c00123110ab06800106f2761c316706b0571c10c7,
0x111f00a50f01000011a06e0f720700914600106903206b0ac31d0bf3121d706d00227200626904000006e20320c1192781400d42771780d24cb0134a903d0d31c92ce0700000f72ee0cf02b19a00106b0fa06903031815c31715b06d00226f0af26c00300006e11702a0040490cc04708504d05f24b072244,
0x106d00226b01f00006e2fd2f404c1152790040490680470692490362500163bf03c3c601e06800106b07731403b1140091192782fb0e62f215720d0662040a62020f02b606f2af1122ad0de0b00170af05b0ad0382b104404d18d11d02411302811702a0b30074a903d04b0051c600026b01f27200606d002,
0x100520900320800713a2ab01a0b300735527a15d0530000084a820102105415b1dd1591dc1571db00015c35527a00106b03a06903031e0a431711806d00227500b26c00300006e20f20611910400404904e04704c25302d24a00d3c90333c001206800106b07731e05c31403b04b0051c600027500b26c003,
0x12500163bf03c3c601e06800106b07704c27931403b2fc08f20e0290090192ab01a0b30074a900f0070112070a31c600026b01f27200606d00200006e2000f72f411519b1871580540ae01715b1e01571de0b11120ad0b735820c2ae20b15d0530090192ab01a0b30074a900f00701100020020500309a061,
0x118815925315725215d0530090192ab01a0b30074a900f0070110002000b110518815a0540b001715915e1571e10af05b0ad03835b2102b116f15d0530090192ab01a0b30074a900f0070110002002060050d80170b106f0af05b0ad0382b72142b116f00406100309a2040ba20d0bc2f20a92fb056249036,
0x100020020c23022f2290ce02519c02c2291263160cf39f22a3c100d26c0031c60000002f51a306b11b04724a27b00106b0570690123ba0523c100d2440a824b07606d00226700826c0031c60000002ee2f506e04d0b10170af2510ad13d0090192ab01a0b30074a900f0070110b11050002001570d905415b,
0x14cb0134a900f0070112720061c600004b00511f00a27500b2670080002002fd20720c2f52fa11c11211604c1a311406b27d0b00d30df2d30312cc0390000d620722222902b27c0180d10e10d51550d30a12db0942d80752d20ca0d70143840d620e0290090192ab01a0b30071810234cb0134a900f007011,
0x12fa06e04c1a311427f0630ce19c2d807500020020c22922f23002527e0630ce19c2d807502401c02b27c22804a39e04d24a27b22e04331c1393c70162510690270f604600423102e22303504904e11a00925302d1190a43c90d031f03a31104f0290260d70143840d620e0290090192ab01a0b3007181023,
0x131f0333c802d25204e04800422e04322802c04706911a0092500161190bf3c601e31c03231603006800106b27d0290260d70143840d620e0290090192ab01a0b30071810234cb0134a900f00701111d02411302811702a27500b1c600004b00511f00a27200626c00306d00250f0100002002fd20720c2f5,
0x14a900f0070112f40a32fb0e61a50204ed0150002000f720720c06e19d00404904e04706925302d2500163c90333c601e06800106b07731e05c31403b11427f26b01f06d00227200627500b1c600004b0050002fd20720c2f52fa06e20004c1a32800510d20b02d90672d303102a01c02527e0270f623102e,
0x105e31705831002f06e19d2fb0e62f40a320d17120620f2b71132b00380ac0170af18735a15e0090192ab01a0b30074a900f0070110b11052ef08104b0051c600027200626c0032670080002000f70031591062801a201d1a104504d0b119b05919d03e19f03f2ef0812fc08f20e0290090192ab01a0b3007,
0x10070110002002cd0601fb1c418c2261da11a0093bf1fc11d0e92492282472233120ce31413811304711504811704931002f11f00a1c600026700826b01f2690400002f22f006f11804719e00404d22f0490cc04708525120624b2002441683c712a3c10ee3ba1291c418c22f15d22911922211711a19931d,
0x10070112cd06000020022322817802728102b17f16017d11e17b12137612d37d17802601c0250f11791952291192241d822211702b07a0290261810234cb0134a900f0070112cd06031002f3120ce31705826c00326904026700800020006f11b07b0180d51520d30df0d10b90cf0800d70144cb0134a900f,
0x10112f30ba20509a2440652460e93120ce24815a31413824b07231705825107311c00911b07b1130471190be11704911504831002f31d05e04b0051a50204ed01527200611f00a26700826c00326b01f2690400002000f700320c06f04c28202b17f16017d11e17b12137612d37d1781810234cb0134a900f,
0x10a00d51552d221a2d12180cf19a2d817b02a01c0272811791950250f122f1272291262261632241242221f33a50f739f13539c17f39a17e3982210480041a201d1a10450290260d70144cb0132cd06019b05919d03e19f03f2ef08104719e2f10e420312b35711c15a0541591061570d915d0534a900f007,
0x12f020c2f606e11b04d2841890d401817e02b0d10a00d311417d1ea17b1e81791e70cf0702d11302d517937f21c37b1773791752cf0f20d70141810230004ca22622422a02a02719f05f04c28211c00911b07b1190be11704911504811304731002f11f00a2670080002000f700320c06f2830180d30a10d1,
0x103922b11a22509022303522709122e04322802c3192353130f93110ab31503c31c03231603006800106b0573c21693bc0a53be0363ba05224c22d2462272480a92440a80290260d70141810234cb0134a900f0070112cd06026f0af26904026700826b01f27200626c00306d0021c60000002002ee2f2206,
0x120e0290090192ab01a0b30074a900f0070110002002da14700404904e04704c25302d24a00d3c90333c001206800106b03a04b0051c600027500b26c00306d0020002fd2f406e04c31f09b08617a02b0d001817d0eb17f0c01791ec0cf0630d51ca0d30a137c05d3820f42d80752d20ca02401c02719f02b,
0x103f2ef0812fc08f20e0290090192ab01a0b30072f30ba20509a3601e22f10e420312b35711c2f505520712c35b11d15a0541591061570d915d0534a900f0070111c600026c00304b00506d0022670081a50204ed01511f00a50f0100002000f700320c1a00180cf08c0d31560d51cf0d10e10d70144cb013,
0x104c3c001204600406800104909506b04f2450d739807431003522203902a01c0250940270f623102e31f09b1a201d1a104504d28411a00911519b11910411702a11302811d02406f2832f71d42092112b31510ac0170af0b82b72130290263840d61810234cb0130b11052cd0602da14719b05919d03e19f,
0x111910411702a11302811d02420e0290090192ab01a0b30074a900f0070112f505511f00a50f0101c60000002000f720611a06e2860180d51ce0d30510d10622d90672d303122e04322802c31c03231603006800106b04f31003506f07a27200626c00306d0022670080000d620d02b0ce22311b28500d24b,
0x10000f72f42fb11b06e2231a100404913704d05f25107311c00904719e1190be11704911504811304731d05e31002f06e2862f30ba20509a20712c35b11d2f10e420312b35711c15a0541591061570d915d0534a900f0070112fa0bc20c1a004b00511f00a2720062670080002000f700311a28700911519b,
0x10290263840d620e0290090192ab01a0b30071810234cb0134a900f0070112da14700020002a23008a0743990951a201d0480041a104504d05604704c24505225001624a00d3bb0ab3c601e3c001206800106b04f31003519b05919d03e19f03f1a502004b0054ed0151c600026700827200626c00306d002,
0x106e04c1a323107c0163c601e25105606800104c09b06b03a31e02e23008a02b0392231a106f07b11a2872fa0bc20c1a02f505520712c35b11d15a05415910615d0531570d92cd0602fc08f20e0290090192ab01a0b30074a900f0070111c600027200606d00227500b0002000f70031a201c0250940270f6,
0x104520c19d04d0b106f07b0d70144cb0132cd06019b05919d03e19f03f2ef0812fc08f20e0292f40a32060d80040610031a20090192ab01a0b30074a900f0070111a50204ed0150002000f711b28800404706a04904e25302d3c903306800106b03a3a609331e02e04b0051c600027500b06d0020002fd11b,
0x12ab01a0b30074a900f00701104b0051c600027500b27200626c00306d0021a50204ed01550f0100002000f706b0091190a411505c11f00a00020f11a11c11211631e0da0091190a411503b31f03a31507711f00a27500b26b01f00020f11a11c11211606b09c2852220390cf19a02a08a23107c1a201d1a1,
0x12d906702a08a22e0c523109322804a3a40aa3a706a39e04d04600404904e25302d3c903331e0da25001624a00d3c601e3c001206800106b09c1a201d1a104504d0b111702a11302811d02406f19911b2882f40a32060d80040610031a22fc08f2ef08119f03f19d03e19b0590d70144cb01320e029009019,
0x10f706b25302d3c903331e0da24a00d3c00122500163c601e06800106b09c11702a11302811d02420e0290090192ab01a0b30074a900f0070112310cb2da14719b0341c600026b01f11f00a1a50200fb00e04b00527200606d00250f01026c00327500b00020011a06e02b04c0f42fd2890b00d30512d3031,
0x10204ed01500004c0f902213439c1252490362261313bf03c2d115431403b20509a1140090020611191040050d80d40182070b00d30510d10620cf0412d90672d303122e0c522804a2f20641a201d0f200c1a116519d16419f0c40f10bb3a40aa3a706a39e04d2fa0690460040f915804904e0d70144cb013,
0x101026c00300020011a06e02b10709b2fc0bd2f508d0f428a31e0da11702a11302811d02420e0290090192ab01a0b30074a900f0070111c600050f01000020011a06e02b04c28b00c0f30420f10e72fd2890f706b0f90220fb00e00020011a06e02b04c0f428a01d1a325c1a118a19f25b19d25a19b0341a5,
0x100300020011a06e04d0d128c02b17f18917d25517b2541791401810230004ca02a0d503700c0f50710f30830f10820f91002fb0562f507604c28b0f706b24a00d3c00122500163c601e06800106b09c11702a11302811d02420e0290090192ab01a0b30074a900f0070110fb00e1c600027200606d00250f,
0x10a717b0861790ae2d81cd2d20620290261810234cb01302b10722908e22f1160f800c0f30830f10822f507624a00d3c00120f706b0f50712fb0562500163c601e06800106b09c11702a11302811d02420e0290090192ab01a0b30074a900f0070111c600026b01f11f00a27200606d00250f0100fb00e26c,
0x100106b09c11702a11302811d02420e0290090192ab01a0b30074a900f00701111f00a26b01f1c600026c00306d00250f0100fb00e27200600020011a06e04d0cf28d0a92f30e524903622712f3bf03c37b1e931403b20509a1140090020611191040050d820712217e02b17d1ed37d13238317a02401c027,
0x112220c0bf2051d920611811800911503b31503c3be0362480a92f30e517b1212270f337d13202401c0270a71790d12d20412d115315d0530290261810230b11051570d931603031c0320d503702b1074cb01322908e0f800c0f30830f10820f706b0f50712fb0562500163c601e2f507624a00d3c0012068,
0x131c03224a00d3c00122500163c601e06800106b09c11702a11302811d02420e0290090192ab01a0b30070d503702b1074cb0134a900f00701126b01f1c600011f00a0fb00e27200606d00250f01026c00300020011a06e04d28e20d3581df00406115805400317115b2672b71130ac01717c02b0af08917f,
0x11c600027200626c00327500b06d00250f01000020011a06e28f03c31403b3be0361140092480a91190bf2f30e520d1ee2270f338317a02401c17e02b0270f517d13f17b13e1790fe2d80512d10e00d20180cf28d0d128c22f1160f800c0f50710f30830f10822fb0562f50760290260d70141810230f706b,
0x100800020011a0b200c0f30420f10bb0f508d2fd06a2fa0692f404c0460040490cd3a60931a20870f902204d28e1c50ef23008a02b10725001624a00d25302d3c601e3c00123c903306800131e0da06b09c11702a11302811d0244cb01320e0290090192ab01a0b30074a900f0070110f706b0fb00e04b005,
0x127200606d00226c00300020004c0f129008a02b03923102e22303531f03a31104f2cd06011a0b227500b26700800020006b0db00c0f90220f50d50f30d40f119404d05f25107324b07224406511c0091190be11704911504811304731d05e31705831002f06e28f0f706b0fb00e11f00a27200626c003267,
0x10d30510d10620cf0412450d72d90672d303122203902a08a23102e31f0333c802d25204e0480040470692fc0e72fb0bb2ef1150d70144cb01320e0290090192ab01a0b30074a900f0070112cd06022802c31603022e04331c0322500163c601e06800106b0db06f07b11a0b20f902227500b1c600004b005,
0x10510d10620cf0412450d72d90672d30312220390d70144cb01320e0290090192ab01a0b30074a900f0070112cd06022802c31603022e04331c03206800106b0db06f07b11a0b20f90222ef0e22f20642fc0421c600026b01f04b00527200606d00226c00300020004c0f302b29126b1a30740d4018399095,
0x10782fc04220e0290090192ab01a0b30074a900f00701124a00d3c001206800106b0db06f07b11a0b219b0341a502004b0051c600027500b4ed01526c00306d00200020004c0f32920362481343bf03c39c1253140912261312d115404600420509a0490950020613980740050d81a226c2070b00d40180d3,
0x14cb01320e0290090192ab01a0b30074a900f0070112cd0600f706b22802c31603024a00d3c001222e04331c03206800106b0db06f07b11a0b204b0050fb00e27200606d0021c600026c00300020004c29301d1a116519f0c43a706a39e04d04600404904e25302d3c90331a307c31e02e23008a02b29119d,
0x124a00d22802c3c601e3c001231603006800106b0db06f07b11a0b20f706b0fb00e1c600027200626c00306d00200020001b26d1a30740d40183990950d30510d10620cf0412450d72d90672d303122203902a08a23102e04800431f09b04704c2fc0bd2f508d2ef0e30f400c0f32920f12900f90220d7014,
0x10562440a82fa0712ef0e30f400c0f70b30f309e0f109d0f910006d0022720062670081c60000fb00e00006e02b04d1a302100918d4a903d20001b00004d0f70b30b12f40832ef0e200006e04d0f309e0b12f40822ef11500006e04d0f109d00c0f50710f908e0f30830f10822fb0562f507604c293250016,
0x131003522f0672220392d80512cd0df06d00227200626700800011b06e02b0d329400404704c04922c24a00d24d1693c00cf3c323606a0010690302f508d2f61d304b0051c600026c00326f0af06d00200006e04c0f53161480210092664a925020001b00002b0d51a400106901e06b0573c70163ba052251,
0x10f80f42f41a500106903006b04f31702c3100352290312220392d20412cd0800ce0180d12950d32940d51a40d70144cb02706d00226c00326700800011b06e02b04600106903006b04f31702c3100352290312220392d20622cd0b906d00226c00326700800011b06e02b0d129500106903206b04f31d043,
0x111b06e22320d2060f80f00f20f429601d1a10ec19f0c439e04d0460041a307c04906819d0782fc0422f206419b0341a502004b0054ed01500011b06e23124b20624804c0f31a60040470690492252fb0bb2f01d104b00500025124604c0f10dc0bc2fb1a10f600c0f30830f10820fb00e00011b06e22320d,
0x11c600026b01f20001b26904027200626c00306d00226700800011b06e0cf22310809b2fc0bd2f508d0f42960f31a60f10dc0f902231e02e24a00d3c00122500163c601e06800106b04f3100351c600027200606d00226700826c00300011b06e22323124620d20624804c2970550f600c2f41a50fb00e000,
0x10ac0170b106f0af0b82b706620c0c00080210b300738221e4a90502470a525001622e04324a00d17e02b3bd0f93c601e31c0323c001217d11e17b1e631209006800123004b37612d2240f22280a706b04f02601c3100350250f10290261810232cd0802ce0702d20412d90632da08c1790d14cb02702b046,
0x10b30f309e0f109d26c00306d0022670081c60000fb00e00011b06e22204d0b500106901e06b0573c70163ba0522510562440a82fa0712ef0e306d0022720062670081c600000006e04d0f50b40710f41a50f908e2fb0562f507604c2972490363bf03c31409122617737a1202070442040a62b00382af0b7,
0x100d3c001217f0923770c922310825302d3c903331e02e23004b02601c02507522e04331c0322d90630290264cb02702b0462da08c20001b1a502004b0054ed0151c600027500b27200626c00300011b06e0cf0690f329803006800131702c06b05722908e3ba0522f50b12440a82ef1d00f800c0f50b40f7,
0x10464cb0272ce0702d906319b0340f902204d0b522310804b0051a502020001b4ed0150fb00e1c600026904027200626c00300011b06e0cf0f40692990380ac0172b10440af0890b10d30080210b30072060ec4a90fc1a001d19f0c439e04d0460041a307c04904e19d0782fc0420d503719b03404d0b524a,
0x101b00004c24420624b0f71a704c2f50550460042070440492262b003839a1f40ac0171a201d0af0890b10d30080210b30071a104519f03f19d03e4a903d0f600c0f32980f10dc2470a53bd0f917f0923120903770c92240f202601c02507525001622e04324a00d3c601e31c0323c00120290260d503702b,
0x13bf1813bd1803130ac3bb05706a0010692990290261810232ce0702d90632da08c1790d14cb02702b04619b0340f902204d0b52231081a502004b0054ed0150fb00e1c600026c00320001b27200627500b26b01f26904026700806d00200011b06e0cf0f429a00404704c0491332f50552ee0a204b005200,
0x139e04d04600404906819d0782f20640f200c0f71a724a00d3c00cf31702c22905d37d0842070442b00380ac0170b10de0af1c40f10dc2ac0f00080210b300725001620311f4a90503c613917e02b31d04317d0c317b0c237917422f07538509402401c0270f223102e2490362470a522509024505231f03a,
0x106a0012060844a905006903217e02b31d04317d0c317b0c237c05d22f07538509402401c02704b23102e22802c31f09b3161482fc0bd2f508d0f429a04d0b52231081790d12da08c2d90632ce0700290261810234cb02702b04626904020001b06d00227200600011b06e0cf06c01d1a10ec1a304a19f0c4,
0x12d00a00d001817d0eb0d30a137c05d2d20ca02401c02719f22b11a2270912250903190fa3150773130ac0290260d70141810230d503702b0464cb0270cf06c26f0af26b01f26904000011b06e2290090ac0ae06b1a80f020311f2ad0de3791740b00172250900af05b0ad0383130ac2b10440080210b3007,
0x12480f024420629c07c1a22682fc0e74cb0270f902200011b06e04c2310d10f11a909b2fc0bd2f508d00006e04c31f0f506d0180d31560d10e10000d60d40ce2da07d0180d10e10d31142db04b2d51790000d60d40ce23022a02729b0170b11120b30072ae0a64a905020512017e02b37b17617b0861790ae,
0x14ed0150fb00e1c600026700820001b06d00227500b26b01f27200600011b06e04c0270d117f1aa0040470690491332fb0e62ee0a204b00520001b00004c25124420c0f714900c0f31a60f71a70f902224a00d3c001206800106b03a0f506d31e02e0fb00e1c600026c00306d00227500b00011b06e04c231,
0x12fc0420f200c0f714920d0662b606f0b00170af05b0ad0382b104420629c2450523bb0ab3100352220c90080210b30073760924a905019b0340f90222500163c601e0f506d2490363bf03c3140912261302d00a006800106b03a31e02e0f11a923004b2da07d0cf06c0d503702b0460d70144cb0271a5020,
0x10222500163c601e2490363bf03c3140912261302d00a006800106b03a31e02e23004b2da07d0cf06c0d50370d701417c02b17f1aa17b08602b0461790ae1810234cb02720001b1a502004b0054ed0151c600006d00227500b26b01f27200600011b06e04c0270d10f329d01d1a126a19f1911a307c19d078,
0x107d0cf06c0d503702b0460d70144cb02704b0051a502020001b4ed0150fb00e1c600027500b06d00226c00300011b06e04c0270d129e0170ad0b70af0b82ae0a62b70660b11900080210b30072051f520c1f94a90fc1a001d3a40aa39d13419f2690460041a307c04906819d0782fc0422f206419b0340f9,
0x120001b27200626c00306d00227500b00011b06e04c02714a0170af05b0ad0382b10442060552f404c0460040490cd3a60931a201d0b11900080210b30071a104519f03f19d03e4a903d0f600c0f329d17f1aa0f11a919b0340f902224a00d3c001225302d3c903306800106b03a0f506d31e02e23004b2da,
0x13bb0ab0af05b0ad0383100352b10442220c90080210b30073760924a905020608417e02b37c21917d13f17b13e1790fe2d30a10d20180d129e0f506d25001622802c3c601e31603006800106b03a31e02e23004b1810232da07d0cf06c0d503702b0460d70144cb0270f90220fb00e1c6000269040267008,
0x10d70141810230d50370cf06c19b0340f902202401c02714a0290264cb02702b0462fc04219d0781a502004b0051c600027500b26c00306d0024ed01500011b06e04c0f323129f07c1a21022fc0420f200c0f10dc2470a53bd0f93120902241750f714937811f20d0662020f02b606f2ad0de2450520b0017,
0x105b0ad0382b70662b104420c0c02060843820f437c05d22e04322802c31c0323160300b30070080214a905027200626c00320001b00011b02517f06914b01d19f1911a119217e02b04600417d0eb04904e37c05d25302d22802c17b0861790ae3c90333160300d00180680010d310206b03a1a307c31e02e,
0x10cf06c0d50370d701419b0340f902202401c02714a0290264cb02702b0461c600026c00304b00527500b26b01f06d00220001b4ed01500011b06e04c0f31ab01d1a10ec1a304a39e04d24a00d3c00cf31702c22905d37d0841a50201c600026c00300011b19a02519c17f06b04719e2062a00170b106f0af,
0x10250f217f06b0f420c1ac04a39e04d1a210224a00d0d20b03c00cf2d313231702c2291a80af05b0ad0382b104437c1222062a019f1283a706a04600404906825302d2490363c90d03bf18106a00106914b0080214a905017e02b17d0c317b0c21790c138509423129f19d0782fc0422f20641810232da07d,
0x106e17f0250ae2a20180d31140d10a02d521b2d117637e1eb37a1202082122040a62b31512af0b70080214a905020001b0000d60d40ce02517f22622a0ad2a100c0f71490f10dc2500163c613931d04322f0f43830c00f90222450523bb0572470a53bd1800fb00e1c600027200626904026700800011b04c,
0x114b0080214a905026700806d00220001b00011b06e17f0252a31ac20d0660f51482b606f31702c0b00172291a80b30070080214a90500ad2a122b11a3190fa2270913150770cf06c0d503702b0460d70144cb0270f31ab04d0b522303531104f06a00106914b26700806d00226b01f26f0af20001b00011b,
0x10123160300680010f800c06b03a0f50b40f70b30f309e0f109d31e02e04c14a23004b2da07d0cf06c0d503702b0460d70144cb0271c600026c00306d0020fb00e27500b00011b06e0272a402c31614822905d0f41ac37d08420d0662070442b60b82b005b0ae2a20f31ab04d0b522303531104f06a001069,
0x102e31f03a06a00106903031702c22910917f2a302401c0272a42da07d0cf06c0d503702b0460290260d70141810234cb02727500b06d00226c00300011b06e1ad02b17b0861790ae0d001817d0eb0d30a137c05d2d20ca0d70141810230d50370004ca02a0ce02517e2291090762f408e24a00d22802c3c0,
0x10d30510d10620cf0412d90f52d30a702601c0250f12cd2a50d503722f15d22911922211702b07a31d05e31705831002f06e1ad0d70140290264cb02727200626c00326700800011b0250180d30df0d10b90cf0800d70140d503702b07a06e1ad4cb02700011b2cd2a502b17d0c317b0c21790c1385094231,
0x131705826c00326700800006f04c0f111d10a0040470f80492312520ea2fd0e811c00920f0c83a71661191012b80991a201d0080210b30071a104519f03f19d03e4a903d31e0fb11304711504811704931002f19b03404b00511b02511f00a1a502020001b4ed01526700827500b00006f23004c0f72a6018,
0x100626c0032670080000240282db2d306f10b0d40f200c0f50d50f110a0f72a60f902224406524b07231705825107311c00911909f11304711704911504831002f31d05e0fb00e27200611f00a26700811b02526c00300006f23004c14c0210091014a909620001b00006f11909f19424b07224406531002f,
0x11262b80992280a70080210b300702601c4a903d02b0cb0f600c1a210323014c0f30d40f902219b0340f50d519d14419f1450f110a04d05f2520ea25107324b0722440651c50ff11c00911909f11704911504811304731e0fb31d05e31705831002f04b00520001b0fb00e11b02550f01011f00a27500b272,
0x10f72a70170ad0380b106f0af0b82b10442b70660080210b300720c0bf4a909620611831603031c03220001b27200626c00300006911907e00911503b1191d631507731104f11d02411302811702a11b02511f00a20001b26b01f2670081c600050f01000006e06b05a0f80460042fd0e804913520f0c839e,
0x102406800106b05a04b0051c600006d00227500b11f00a50f01011b02527200600006e04c0f10b600404704c0490682f50552f215724a00d3c00122490363bf03c31403b11400911907e11302811702a11d02406800106b05a04b0051c600006d00226b01f11f00a50f01011b02526c00300006e20520604c,
0x101026c0030000240282db2d30f71ae0a722908e02601c0f800c2f50760f50b402b1a30f70b30f309e0f109d24a00d3c001206800106b05a0fb00e1c600026c00306d0020000240282d306e04d10c00404904e0470692fc0e72fb0bb2500163c601e25302d3c903331e05c11400911907e11302811702a11d,
0x103102704b22804a23109339e1363a70cd04800404704c2f50552071461a201d0080211a104519f03f19d03e4a903d24a00d3c001225302d3c903331e05c11400911907e11302811702a11d02406800106b05a19b03404d10c06f10b04b00511b0251a502020001b4ed0151c600006d00227500b11f00a50f,
0x10332fc04239e04d0460040490682f20640f200c0f71ae0f10b60f90220f506d31e05c2490363bf03c31403b11400911907e11302811702a11d02404d10c24a00d3c001206800106b05a06f10b1c600026c00306d00204b00526b01f11f00a50f01011b0250fb00e27500b0000240282db2d31a31af01c02b,
0x106d0f902204d10c2490363c90333bf03c31e05c31403b11400911907e06800106b05a11702a11302811d02406f10b2d20622cd0b90290264cb13b2da07d11b0251c600004b0050fb00e27500b26b01f11f00a06d00250f0100000240d60ce0d40d12a801c02b03102704b22804a2310933a706a25302d3c9,
0x102511f00a26700850f01000023122f2231c52a905c11400931f03311907e06800111702a11302811b02511f00a27500b06d00200011c3c906a06e0dd01c02729b02b0392310ef22b2012231291c40871a31af3c32023bb16824d22b2450850460040490682f71d22f20642ef0e20f200c0f71ae0f10b60f5,
0x10f110a04d05f2520ea25107324b07224406511c00911704911504811304711909f31e0fb31d05e31705831002f04b0050fb00e11b02511f00a27500b27200626c0032670080000f820e3a506f2aa00911709711508811307911909f06e0dd06b0571c10c71bf0c61bd16a3c80ef3ba12911d0ff3c620511b,
0x12ac0552071460f600c0f30422fd06a2f404c0460040f10b60f506d24a00d3c00120490cd25302d3c90dd31e05c11400911907e06800106b05a11302811702a11d02411b0250fb00e04b00511f00a1c600050f01006d00226c0030000f80093a706e04c2ab0f82fd0e80460040f600c0490f70f50d50f30d4,
0x102b22e22706e2ae2ac06f2aa3a41273a60931a20871c52a920f0c82b80992220c90080210b30073760924a905017e02b22e0f523004b17d13f02601c0290261810232d80511790fe17b13e11b02520001b0000244ca2db0d30f802a2ad00c0f50b40f70b30f309e0f109d04c2ab0fb00e0000090f83a706e,
0x10672310cb02a2ad2d10e02d805111b02511f00a2670080000244ca2db0d30f82af2290480042490360470aa3bf03c39c1253a50c531403b1a20871140091c512a25001611907e3c601e04d1a306800106b05a11702a11302811d02404b0051c600026b01f11b02511f00a27200606d00250f0100004ca0f8,
0x12fc1d522e0f523004b02601c02b10004c0220f82af2d80510d20180d12a82da07d0290264cb13b06d0022720061c60000000240d60ce0d42b100911709711508811307911d05f11909f11b02511f00a00004d1bc1be1c006f2b000911d05f11704911504811304704c14c11909f31002f06e2ae22613122f,
0x12310ef2280ee1c40873c00120f90220680013c90dd04d10c06b05a11d0241a31af06f10b2da08c2d20410ce2b10d51b00290264cb13b11b02526c00306d00250f0101c60000000240d62b21a402a0370004ca0d51b000106b05a06f2b006901e1c116d1bf16c1bd16b3c70163c916e2510562532332fa116,
0x100c0f50b40f309e0f109d04c2b30f91830f703d4a80130fb00e0004cb06e2b40422fd06a0f200c0460040f506d0f10b60f91830f703d31e0da11702a11302820e21600600f4a80130490cd25302d3c90dd06b05a11d0243a62700fb00e04b0051c600050f01011b0250004cb06e04c2b301c02704b02b031,
0x100800006f06e2b20d710d00002408b1b04cb07f0000d510e0234cb07f0001811b10144cb07f0000d710d10319b03419d14419f14504d05f25107324b07224406511c00911704911504811304731d05e31705831002f06e2b41190961c513c1a31844a801311b02511f00a27200626c0032670080004cb07f,
0x114c0f902219b0340f50d50f30d419d14419f1450f110a04d05f2520ea25107324b07224815a2440651c50ff11c00911704911504811304711909f31e0fb31d05e31705831413831002f4cb07f1811b10d510e0d710d02408b04b00520001b0fb00e11b02550f01011f00a27500b27200626c00326b01f267,
0x101006f06e00011d1b208617a02b0d001817d1621791610d30e037a12f2d00f322616339c17f2f30ba20520e0cf0892ae1c50ae0170ad1130b11502b62152b017020d0bc2070a32fb1372f50cc0480040470f82fd0e817f12320f0c82b80990080210b300702b0cb4a903d38417c2da21f0f600c1a2103230,
0x100d1c60003c01b500024a1b707e06810f0001192b801e27200606810f0003c61b601226c00306810f0003c01b502d1c60003c92b70002531b400106f06e06d00206b1b300006810f0dd11d1b206f06e06b1b30003c92b705a06f06e00006b1b302a06f06e0001172b602806f06e0001132b50241c600050f,
0x119b03402408b4cb07f0d510e24a1b704b00506f06e11b0251a502020001b4ed01500004c0f71bb0361c60003bf2ba00024914d03c06810f26b01f3142b90003bf2ba05c1141b900031e1ba03b1141b90003142b900911f00a11d1b21172b611b0251132b51192b80001141b90161c60003c61b60002501b8,
0x10503820f417e10937c05d22e0c522804a39e04d3a40aa20001b02408b4cb07f2501b824a1b700004702a0ce1a32bb1090cf08917f08402b03137c05d2d20ca22804a39e1360ae0170480040ad0b704704c2ae0a60b11502f50552052a72b01702071461a201d0080210b30071a104519f03f19d03e4a903d,
0x11a32bb19b03419d07819f1283a706a0460040490682f20642fc0420f200c0f71bb0f10b60f506d02408b4cb07f3c01b50d510e0d710d1a502011b0250fb00e06f06e31e1ba2531b404b00524914d4ed0150000f804c02a0ce2bc0170b106f0af05b0ad0382b70662b10440080210b300720c0c02060844a9,
0x12be0fb00e06f06e0000f81102bc02b0670cf0632d807522e2bd3a40aa0460040490682f20640f200c0f71bb0f506d0f10b602408b2501b804b00524914d0fb00e31e1ba06f06e0000f804c2be0871c512a1a30c511b0254cb07f3c61b60000f83a522e2bd10917f1922280ee0d00181a001d1c40870d3102,
0x112f02408b2261bc00037a1be0f302408b2261bc0002d01bd17c02408b2302c20003842c30e50f81102f22c10002261bc1580f81102fc2c00002302c20a924914d04c14e0002f22c12322531b404c14e0002fc2c01000f811004c14e00002b2bf0220f811000004c14e00c0f50b40f70b30f309e0f109d04c,
0x10082cc0074a91c00000b32cb1233842c317e1bf00020e2ca05017e1bf0004a91c002b1811b117d2c71792c617b2c900017e1bf08602b2bf4cb07f0d02c800017b2c90180d710d0cf2c40d510e0d32c50000d02c816237a1be00017d2c716137a1be0001792c60e02d01bd0000d32c51532d01bd0000cf2c4,
0x10990b32cb2b92cd0002ce0c80082cc20e2ca0002b92cd02120001b4a91c0000
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_1_0]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_1_1_0]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_0_0_0]; exact lower_1)

end PEqualNP.Outside.V_meta_125915__k8

theorem PEqualNP.Outside.V_meta_125915__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229781838448226528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229781838448226528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125915__k8.upper, PEqualNP.Outside.V_meta_125915__k8.lower_0⟩
