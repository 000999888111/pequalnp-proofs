import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125622__k9
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (15372465580980627182 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0x557f446e : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0x5746 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0x76 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (0xd5ffc4ee : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (0x5f4e : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 3 → Bool) : Bool := (0x72 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 4 → Bool) : Bool := (0xdfce : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [9, 13]⟩], 14⟩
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
theorem eq_0_2_1 : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_2_1 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_2_0 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨2, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem eq_4_2_0 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨2, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem eq_4_2_1 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨2, by omega⟩ true x)) = f_7 := by
  funext x
  revert x
  decide +kernel
theorem eq_5_1_0 : (fun x : Fin 3 → Bool => f_5 (insertBit ⟨1, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem eq_7_1_0 : (fun x : Fin 3 → Bool => f_7 (insertBit ⟨1, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel

def rows_6 : List ℕ := [0,1,2,3,4,5,6,7]
def F_6 : List (List ℕ) := enc2 3 3 (rowFun 3 f_6) rows_6
def c_Kw_6 : List Nat := [
0x100005400000000000000000009000000000008f02a02900000000008e00000000000000000000000000005300005200008d08c00008b08a08908800008708605100000005000000000000000008504f08404e00000000008308200004d00000008104c02800008004b01502702602500a007010003009008,
0x10a600000000000000000000000000005c0000a50000000000a40000a30a20000000000000a10000000000000000a002e09f00005b05a09e00009d00000000009c00000000009b00000000009a00000009900009800000009705909609505805700009401602d02c02b056000093000055092091000000000,
0x105f0000000000000000000000b00000af0ae0ad0000000000000ac0000000000000000000000000000ab0aa00000000000000000000000000000000000000000005e00000000000005d0000a90000a80a7000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x10000c10000000000c00000000bf0000600000000be00001a01900000000000000003000002f0000000000bd0bc0bb0000000ba0000000000000000000000000000000000000000000000180000000000000b90000b80000000000000000b70b60000000000000000b50000b40000170000000b30b20b1000,
0x10000000000000000000c90000000000000000000630000000000000000000000620000330000000c80000000610c70000000000000000320000000000c60000000000000c50000000000000000000000000000000000000c40000000000000000000000310000000000000000c30000000000000000c2000,
0x100001d0340000000000000dd06a0dc0000000000000000000db0690000000000da0000d900000000000000d01c00001b0680000d80d70d60000000000000670000660d50650000000d40000d30000d20d10000000000000000000000000d00000000000000000cf0ce0cd0cc0000cb0640000ca000000000,
0x103903800006f0370040f20000000f10f00ef0ee0ed0000000000000ec0000000000000eb0000000000000ea0000000000000e90e80e70000000e60000000000000360000000e500000000000006e0e406d00000006c0000e30000000000000e20e106b0000e00000000000000000000350000df0de000000,
0x110707700010600000000000000000000010500000000000000000000004010410310210103f0000000000001000ff0000fe00000000000000000003e0fd0fc0fb0000000fa0000f90f80000000000000760750740f70f600007301f07201200000003d00c0f503c00b07100e0110f401e0f307000003b03a,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109041000000000108000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000
]
noncomputable def c_K_6 : List Nat := unpack 12 c_Kw_6
def c_P_6 : List Nat := [
0x100330d0e80001c70430103c200330d0e50470d80001c40010003c200330d0350001c30120003c20f400014d0420003c203b0000cd01f0003c200330d0351c20670000470410e63080e41860c130b0e70060361a60c830d03538200b02603a1c20673a203c0460103070f03050ef3030ee30f0ed0003c3000,
0x10702cb0b82c80b614d0b32c40b00003a314307802614d04214b07214907138200b1470bc1450bb1430ba0003a32d01090003c200330d0f10001d10130103c200330d0ec0470e20001ce0200103c200330d0eb0470df0001cc0770103c200330d0ea0470de0001ca0040003c200330d0e90001c90440003c2,
0x10003a300e0090c502a0c307624201a0480020450da04300c1430781c70431c40011c30120c70ff0cb01e0c901138200b0cd03b04700a3c307014d0b52c60b42c50b10003a314510a09f24d06a0c200904800204301c0450dc1cc0771ca0041c90440c70fe0c50fd0cb01e0c901138200b0cd03b04700a3c3,
0x11451011431000ca1043a300e14d0423c300000014a00500e3a20f300012b04600e3a201d0000ab02100e3a20f200002704502b0c60090c307624201a0c510604800204300c2c50b204506d14602614510a1430782d01091d10131c40011c301214d0420cd01f04704114b0720cb01e1490710c901138200b,
0x112b05d2a405c0000281230790080270ce0250cc0230602aa0a92a30a70001a30281aa12710d0080270d20250d10230602ae0ab2a30a60001a30281ae12510c0060a70f90a50f80a30f70ab01d3a306f12b05d2a405c0000280a812310b02512b0461270ae1250ad1230ac0001282b0047026149103147102,
0x122d0cf22b0cb0240080230c62230220a903d12802512307912510c12710d1af0a30291081ad0a01ab09e24f06b24d06a24b03404803f14a00512b0460ab0210270451ce0201cc0771ca0043a301e3c300d0cd0561a20930002430cb07a0060ab08b0a70890a50880a30870000a822302210b0a90fa3a306f,
0x10291100220a90522220322250621a40162c400c02810e14a0051c40010250c72a20a80001830431a218512910f0060a70510a50290a302822406122a0631a40161aa0170220080a903d2ca01c2c400c14a0050ab0210270453a300e1ca0041c400100004312902402810e0060a50530a308f0a708e22f0d0,
0x10c520b0c300008818b18f08200911400f08708008504b0000880822051130070050310090bf00302f2100502040272030140001830061851900831120060a70510a50290a302822406122a0631a40161aa0172ca01c2c400c14a0050ab0211ca0041c40010000430a80231110220a91052220320001a2128,
0x108903800703704200238301104910718202c0450d60c80090cb07a14a0050270451d10131ce0201ca0041c40011c301204700a3c300d0cd0560c702b0c502a0c305500014824304800f0870860850852110310040070030bd00911420511308311200018300608818518b18f19011500f08504f08704e20f,
0x10431c40010cd01f0470413c30000c30570000480c82441160020450e304301b1d10131c400104700a3c300d2500a40cd02d24a09d2450950000480c707b0920a81112310640220080250651b102e2d106c25005b2b004719011502911012910f18e0a118a0591840581a305e24e0e024a03324401b2c30d5,
0x107d02512903d1270fc1250fb12307912b0463a300e0000280a907c0940c40090cb03f0c31172441160c707b14a0050cd01f3c30000000480c81180020430330450691ca0041c904404700a3c300d24b09c24809a0cd0972440570000480c311706824609804400204301b0c40090cb03f0c707b14a0051c7,
0x120b04d20808220301400018218818b08311b0220a908a00018222311a0060a70540a50290a30282310d422a0cd0240080230ca2ab0aa1280472b107d0a907c0ab01d3a303a0270660001b018a1ab0281190060a70540a50910a30902310640220080a907c0ab01d3a303a0270660250650001b01ab0282b1,
0x104200225005b2b011c04506919003118405f24809b00400704903418811b14a0050ab0211d10131ce0201ca0041c90441c400104700a3c300d0030300090190070180cd02d24a05a18301521005020b04d2040272030140000c924218b08311d0471290af0001912b011c0070030300050c2009019007018,
0x10041c70431c40011050f61030f504700a3c300d1090393830360030300090190070180cd02d24a05a18301520b08320604c20504b20304a0000c924218b08511e0060a50530a708d0a90520a308c22f0d32280c922506202807d1ae0b91aa0171a90b71a40161b102e2ce0e12ca01c2c90db2c400c2d106c,
0x10321b102e1aa0171a305e2d106d2ca0dd2c30d704400204901a04303322311a14a0051d10131ca0041c301204704124b0591830150000c924218a12002410707510507410307310903900901920307f00038218208711f01b0420022450580450681850be2460992850a51860c01060240040070490341ca,
0x13c303c3a300b10903938306e08908420a04e0000c90871220c418f0a200400724f06b00904000302f04803e18202c1480482420491ce0203c303c3a300b00703738306e20e04f08908120604c20304a0000c908512100f08511e08311d18a12008711f0890383830360070181830150000c9242049119029,
0x10000c51250232430550000c312401a0481231c301200024202307e0c811800004812305f18509600400700302f2450d900904020402720301404803e08200f18202c1480480890380070370871220851212420491c40013c30003830110000c907e03e049040008075148048106024242049105074103073,
0x10090cb1270c71260c51250c31240c907e0cd01f00012802324307a0000cb12702324302b0000c712602324302a
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW_sound F_6 c_K_6 12 c_P_6 (by decide +kernel)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 3 f_6 t → 4 ≤ t :=
  size_of_unsat2 3 3 f_6 rows_6 (by decide) unsat_6

theorem lower_7 : ∀ t : ℕ, HasCircuitSize 4 f_7 t → 5 ≤ t :=
  size_ge_add_one_of_restrict f_7 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq_7_1_0]; exact lower_6)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  size_ge_add_one_of_restrict f_5 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq_5_1_0]; exact lower_6)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 7 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨2, by omega⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_4_2_0]; exact lower_5) (by rw [eq_4_2_1]; exact lower_7)
def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 4 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x10001c40001401c313f0000000001c21c10f20000000000000f113e0810000f00490700250ef0001c008006507f00013d13c04804707e0001bf1be1bd0001bc13b00000013a0000000001bb0001ba0001b91b80000ee1b70ed0ec1391b61380c31b51370c20eb0ea01801d05500a00f00806f002007009022,
0x10fb02903a0261470000000c81d10a60850a50000000000001d01cf0000000000000000001461ce0001cd0000000000000000fa0f90f80000000001cc1cb1ca0f71450f60c71c90a41441c80840831431c70000a31c60720a20f50821c514207104a0c60a10c50001410000f40f30c4000000000000000000,
0x10000a80ca1031e50001e403b14c10200014b1e31e20000000000000001e10000000000000001e000014a1df0001de0000000001dd0870000000a70001dc1db0000000000001da0570000000000001d91d810106700002d1000ff1490000fe1d71d60860001d50160fd1481d41d31d20c90000660150560fc,
0x10001f41f30000001f20001051511f10000000000000000000000000000000000000000000000001500000001f000000000000014f1ef1040cc00014e00000014d1ee0000000000cb0000000000000001ed1ec1eb0000000000000000000000000000001ea0000000000000000001e90000001e81e70001e6,
0x120215e01e00020100015d2001ff1fe0000190000000000000001fd15c1fc0001fb0000000000000000000000000000000000000000000001fa1f90000000000000000000000000001f81f710800000015b1f60000000000000001070731060001f515a1590001581571560000001550001540000a9153152,
0x10002131662120ce21100021000020f00000004b00003300000000020e03200006910d16500020d00020c16420b00000016300000000000000020a0000000000cd00000000000000000020900020806800000000000020720600000010c00000000000000000020520420310b03110a16200016116015f109,
0x10000aa1110d116d0000d022011003410f16c00016b00000000000005800002a0740000cf16a00000006a21f00021e00021d00021c00000021b00000000000021a00000000016900000000000000000000000021900021821700000000000000021621516800000000000000000016710e088214000000000,
0x100000022b22a17d17c00000017b0ad17a1171791160ac1781770d51151762292281750d400011403c22702e1741730ab08a0001720892260002250000d30590d200000000000000000000000000000000011300017100000022400000022322200000017000000000000016f00000016e000000112221000,
0x100023c18400000000008d0d800023b23a0000d705b1830000000120002390ae00000000006b08c05a00023807600000000003501a00000b23700002702308b00000011800023600023507523400023323200000000000000000000023118200000000023000000022f18118000017f22e22d22c00017e0d6,
0x105c24e24d00000024c24b24a24924800000000000000024700000000000000024600000000000000018700024524400000000024300000000000000000024200000000000000018600000000024100011c00000011b04108f00000024000023f00000000000023e00011a00023d00000000000011918508e,
0x10000df19619519425505d04f04e0b41931922541911902530000000000000000b30930920b20de0dd0dc1230db0da00000000000025225118f18e12218d18c12118b04318a1200d900011f03800011e04d02402825011d03f18904c0910900b10370b003e18801b01000e00007703d01302f03624f0af042,
0x100000000000000000000000000000000000000000000000006c19a1260000951990000000e10b60e007809400000025f0000000000000000000000b500000025e00025d12500000000000000000000000005012425c25b25a259000000000000000000000198258000197257000256000000000000000000,
0x100026200000000000000000000000000000000019c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b261000000000000000000000000000260000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000026a26926800000000000000000000026700000000000000000000000000000000000019f12719e0000000000000000000002662652640000000000000000000000000000000e219d000000000000000000263,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x105b40b24106d23700026800404350e05b40b18500026700004350e24f0001c912704350e11c00011f00b04350e05b40b18526623600006d00324340424020616740724400604122816d40924c4a802702803c25223540b1864ca02304a18726c2394ec04c06c09040324b40124a3ff24940d24800050f043,
0x14a80271c20e91c91271c718b1c518a4ca0231c120b1bf1631bd20a0004ed3c826a04350e05b40b24d00027501309050e05b40b24706d23e00027219f09050e05b40b24606d23c00027006c09050e05b40b24506d23b00026e01e04350e05b40b18600026d02a09050e05b40b24206d23800026a00509050e,
0x126800426700011919711719611d12011b0424ca02311f11c06d03e50f1883c02041c92023be15e3bd1fe0004ed1bf26b02531000a11200906e00106b0d606906a26d02a26a00526700011925711725611525511d12011b0424ca02311f11c06d03e50f1883c02033bf1081c92013bc1fd0004ed1bd1a0189,
0x102003f4ec03600004b01f02811600931000a11507711309306e0010690343bd1ff1c00e91c318911911f06b11a4a80271bf26b1bd1a03c826a2750132680042670001c912711f00b06d0031c718b11d1201c518a11b0424ca0230004ed03f00911503911309331000a06e00106b0d60690341bd1a026d02a,
0x12520fb0b04ed0af1a515739a15300004c19b0b600604b17e04922c0471713a01f63991f300024504c24c19f26d00604b11604911504717139c1583991f200024504c24819d26c0e91c51231c325b1c125a1bf2591bd25811c25c4ed03f1c912750f0430001c600203f4ec08f0001a502f03f4ec0b00000fb,
0x117e04922b0470882f60f92ef0c500024504c24c0f509700604b1160490ab0470882f20832ef0a000024504c2480f309600604b2280490d30470882f00f42ef0c400024504c2460f10951244cb0270f91954a911e1a00171a502f4ed03f0001c411a19c19e19a1a226e00e0f92540f70b30f52530f318f0f1,
0x108e0680013c806806b0262520743ba01811d04f0480061c600227501326700011f00b06d00350f04c04b0364ed03d0470880fb14600022304c2ee06e20f2fd2451a107e2cf10e02a0d90ce0070d50b10d30db0d10da0d700f0004ca22517905001c17f1f117d10417b1501791f000018020f3840b700604b,
0x106d03e50f04b31e14a11f1dc3181da3131d300006e11705f00106b05a06901926d02a26800406d03e50f04b3161d811f1003140fd3131d200006e11505e00106b05a06908b26d02a26a00506d03e50f04b3161d73151d611f1d53121d100006e11305d00911b01411910111714a1151e21131e131108a31f,
0x100321b00521c2b81a236227015d0120b302e00721d0004a800820e04406e0b11360af0c10ad0ea0000b22ab06006e0b11be0af1bd0ad1bc0000b22b81a205415b1ec1591eb1571ea00015c3622701122d61c322c1f820a1453a222e2f818000002b0d50f71a304724f26f00106b040069019275013268004,
0x116520004a00827126800426700006d0032ac0c22ab0ea00006e1190ad2720541591e915b1e835c2163582130040210032122081db2041483180d731408b06800106b04031e10120e04427501326e01e26a00506d00315718c15d0120070354a90ae2b31b92af0eb0b31382ac0c200006e1190ad008271021,
0x10070354a90ae0b30ed2ae0ec2ad1372ab0c100006e1190af2740a715a05435403215918d00402100916620414831408b06800106b02226a00526700015712106d03e50f04b15d0120070354a90ae00303111f0c83100fb0b30ed2ae0ec2ab0c100006e1190af20127300106901906b0223131473100fb203,
0x11843100fb31b1dd20004a20b16800825115a05415925015718e2b41392ab0600b006e15d0120b302e0af2740ad27227006c26700006d0034a911f00006e11900c02100521000320e20214731201906800106b0403571e631e10115a05415918d20e04400904a20127327501326800406d00315712115d012,
0x119f1540f507119d1070f30f80f10f71a11f739a1132f003b3a017d2f60d524c06724601d3c208c3bc03419b0b61c60021a502f0fb02026e01e2680044ed0234cb0274a90410072170002080690f604c04727600604d09404718004b1730490892f91452ee07000020100920a24f2440f727500106b022069,
0x10a83990aa2ef08924c06724803024601d3c208c3be06a3bc03404800604727619b0b61c600226e01e26a0052680041a508f0fb0b04ed18704b1730002012080692232440f604c27800e0f10f70f51910f31900fb0b04ed0af2f622d3a11071a510639c15800024d0f604c0490f819d2770de0f800e1a2017,
0x10f10c40f91c62f11142ee02d22401504c2780f727524e0cc24601d2450183c41183bc0343120193bb08a1c60020fb02027006c26800426700020b1682092182220552b41392b21ba00011b2010090b106931127900e0f10820f30a12f21782f02270f519239d15939b15419e01719d2771a11510f91c41a3,
0x131001400006911b00904919c19e22312900911702811302531000a26700011f00b11d06b11912511b0e011507700000904d1be1c406f27a1de31a18411a00906800111d04f11900c11705f11505e11305d1c600227006c11f00b06d00350f04c4ed0234cb03c02917000022c06a06e12800e0f50c50f30a0,
0x127b00e0f50a50f30840f10a42fd0742530683c911a1c60020fb0202750130000f606b0f80490610b217e01c02b19817d09217b09118101a0004ca0091780d50b80600b31b40002ab0510602aa04a0b302e2011514a911e1a001719b0b61a30a804d02d3990aa2ef0892450183bb08a1c60021a502f267000,
0x10fb02026a00526700011f00b06d00350f04c4ed0234cb03c0290d000004d0f60f20f422606e1a30171a30de19f19419d1930f806104800604727b19b0b61a502f04b01f4ed0234cb03c0290d00000f61a022606b24924d04c27c01719d1071a310519f1591a502f3a017d39c1760001a022624924d19a047,
0x11170df11507711309311b0e01bf2051c115f1bd10811d06b06e1a31c51613c22073be10a0f50f90f30831c600226a00511f00b2f717f2f30ac00004d0f624924d22627d00e0f10c40f91412ee02d2450182230143bb02631102206a00106908b3150ff11a00911d04f11900c11705f11505e11305d1c6002,
0x102c31501111d06b1170df11309311507706e00106b0261bf1630691183ba0183c910c3c50cc24402d25311724f1811c115f1bd1082ef0c42fc0a42f81cc3be10a0f000e0f90c61c60020fb02027006c26a00526700011f00b06d0032f30ac00004d0f62270f40f224927e1601c20b52050fe118009315011,
0x150f0430000f622704d0f40f227f06e0ad0c20b11bb0af13a2ad20f2b72190040210b302e0070cd00303120d1e04a911f2030fc2000fa11800911702811302531d23f31305931000a2ab05100927a27219f26800426700011f00b11d06b11b0e011507700004d1be1c406f0e21602050fe1c20b511800911b,
0x13bf0303ba0181c600226a00526700006d0032490ac24402d2f20832ef0a000004d2270f328002d2ef14124501822301411a0093bb02631102211705f11505e11305d11d04f11900c0f800e06a00106f0e20f108206906a1bf15e1c51092f21793bf03024927e1c60020fb02026a00526700011f00b06d003,
0x10df1c40e211507711309306e00106b0261bf2091bd20806908c1c12063bc15d3ba0183c71623c50cc3c306724617524402d25123124f18124d17f2f60f92f10712ef0c52fa1ce2f81cd0f427f1c600226e01e26800426700011f00b06d0030000f604d2270f22810e206e0011bf15b1c510906906a06b026,
0x100226e01e26700006d00300004d2260f60f228200911503911302531000a1191971171961be0e226700011f00b50f04311d06b11b0e000004d1c406f12b00e0fb0f50f91c80f51c70f10820002260f60f22f312a2810f328000004d0f622709815c2030fc1c20b511800911b1d422420031305911d06b117,
0x11c11fc1bf15b1bd1fb06906a06b0263c910c3bf0303bc15d3ba0181c600227501326a00526800426700011f00b06d0032531172490ac24617524402d2fc0842f20832f10a12ef0a000004d0f306202d2450182ef0c53bb0260f41a306a00106f12b06908c1c51613c30673be10a24d27d2481792f312a1c6,
0x100004d2260f207800911b14b1190b52311641c320c3c910c1170281150391130252531172fc0c731e11b31000a1c412b20e0441c600227501326700011f00b11d06b0090944a903700004d0f706f0b915c2030fc1c20b511800911b14b23116431e11b1c412b31305911d06b1170df11507711309306e001,
0x14a904100708700004d20420112c05415b0a71590c91571023540320040210030312000492ee02d2450183bb02606a00106908b3150ff15d01200703511a00911705f11505e11305d11900c0090944a903711d04f06f0b90f62822ab0511c600226a00526700011f00b06d00350f04c4ed0234cb03c0290d0,
0x122400708700004d2042302840070d513b0d30470d10460cf0b42cc0290000d620022217802b09909400818c0f60980ac06e2260780f30620b118e0af1210b302e4a924e15d1e73561e500004d15728305415b0a71590c91571023540320040210090940f60980030312260780f30622ab06015d0120b302e,
0x105024601d2240152230143bc03431201931108a0680010270d211a00906b0263840b711705f11505e11305d11d04f11900c3ba01820e04406f0b924402d2ef0490f609800904a20112c2260780f30622ab0601c600226800426700011f00b06d00350f04c4ed02318101a0d700f4cb03c0b302e4a9041029,
0x10762da0c32d50f12d10240d70ee2ce07e00004d2040cf2851220d000717a01c17d0cb17914d0d30480cf0240d50ef17f10302b0a937a10f2d003318101a0d700f2260780f30624cb0274a904100708700004d2040251a40070cf0240d51bf0d307f0d10642d00332ce0570240082030a202b0992f1114179,
0x102a0270d11a50d73190a606800122b16f11a00906b02637f14f11705f11505e11305d11d04f11900c3ba01817a01c17d0cb06f0b924402d17f1032ef04937a16c0f60980260081790d902b2250251a423028420112c2260780f30621c600226e01e26700011f00b06d00350f04c4ed02318101a02900d4cb,
0x10d700f02900d0cf2850251a420112c2260780f30621c600226800426700011f00b06d00350f04c4ed0234cb0274a904100708700004d20428601c17f14c17d0dd17b0dc1790db18101a37816a2cf07f0004ca22520202a0270d31a601c17f14c17d1ed17b1221790da18101a37816a2cf0640004ca225202,
0x100006d00300004d22701601c17d09217b09117f2660d40070d31a60d11a50260082030a202b0992f111417905024601d2240152230143bc03431201931108a06800111a00906b0261a307211705f11505e11305d11d04f11900c3ba01839d1f40f90c606f0b924402d1a025e2f31432ef0490f609818101a,
0x10380e304c0b60f318f4ed0af1a515739a15300019b0520e30f306200004d02b01622607800004d0f20e305415b0a71590c93540320040210030312000492ee02d2450183bb02606a00106906a3bf03015d0120070352490ac0090944a90372f20a320428615728306f0b90f60982ab0511c600226a005267,
0x102204d0161c600227501326d02a26800426700004b0364ed03d0d700f02900d0fb0810002274ca2ef0092f011b06b28700802711102505702b0292d20f02cf0642cd0460000282222282250d112d00802b0b40271110250332d213d2d10240002270282281780cf0e405415b0a71590c915710200015c355,
0x12cc0290000d61780d42220d202b12e0080271a602505702b0290290732cf07f2cd0470004ca2022252220d328800802705802505702b0292da0f32cf07f2cd0470d20070cf0e40d50b81790500d112d2240153120753bd01d24703b04600604908923103a22905622301424501831f04031705a3bb026311,
0x100d35503804d01611900c2ab06011705f11505e11305d1c600226e01e26800411f00b06d00319f04e19d04d50f04c4cb02704b0364ed03d15d0120b302e4a90410070cd2f11c50fb0812ee0700002270f720120206e2890070cf0240d10642d00332ce0570002270d62250d40d202506d0070d10460cf0b4,
0x12ac0c22ab0ea0002270f72010ad28a01c17b14f17d0cb37e16f37a16c2d50f12d102417f0ca0ce0073770ce0d11a502600802506d02b12e0d32882231290480060d50b804703b17905022a0a624601d2240153180d73bc03431201906800106b28700802100303100503211a00911d04f18101a0d700f029,
0x10ba0060490ab04717724906611c00911b02c11702811503911302531501111912531000a2f20a306e28920410d20316539c0721a20171a105c00802100503235503804d01626a00526700011f00b19f04e19d04d19b0b31a508f04b0364ed03d15d0120070354a90ae0030310fb0812ee0702af0eb0b3138,
0x12f411b06e24b1a800604717a04911524a1d924906611c00911702811503911302531623a31501131000a06e01004d0e326d02a26a00526700011f00b04b0364ed0af1a51060f30f600039d1182f411a1a700911d04f11705f11505e11305d1c600211f00b50f04300011811a06e01000c06f125000009119,
0x11c600226a00526800426700006d0031a105c19f04e19d04d19b0b34cb0271a508f4ed03d15d0120b302e4a904104d2262440890071672071cb0fb0812ee0700002270f72012f404928b18206800131605606b0d62281f539e2293c010b04800604d0e31c600204b01f26d02a06d00304717a0f30f60001a3,
0x10282222300d312f0ca17e01c3770ce17d0dd02600802505702b02917b0dc2cf07f2cd0470d20070d50b80cf0e40d112d17905022915a22401539f17c22312931201924b1a806800106f01131402c11a1a71190ba00802139c07200303100503206b02618101a0d700f02900d1a20173ba0183550382ab060,
0x10702b613a2b01b70b30ed2ae0ec2ab0c10002270f72010af28d01c17b25f0d000718114e17f10317d0cb17914d0d70800d50ef0cf02437a10f2d00330002274a80af1592040d202528c0070d10460cf07d0d51982cc0290000d60092220d202b1a900802705802503302b0292da0f32d10482cd047000227,
0x101104600631402c04928b11a1a72f51ca2fb1cf20721520516620d21a1190ba39c07215825d0d700f02900d1a20171a105c00802100503235503804d0161c600227501327219f26d02a26a00526700006d00319f04e19d04d19b0b34cb0271a508f04b0364ed03d15d0120070354a90ae0030310fb0812ee,
0x10090b122311b1aa0b81790b10004ca0090d51300070d119a0cf26017f0ca0d513c0d700f4cb03c0290733770ce2cd1690004a82010b10d202722228e0070cf13d0d10f00d513c2d31112cd16902600802528c02b1a90d312f23103a22905622301431f04031705a31102206a00106923d3c716225123006f,
0x10120070350030312b11b82ab1360002274a82010b106e0d229000911702811302531000a06e01026700011f00b11d06611b02c1150fd0002271182493140e500604d02b04b1160490ab04717700039d2f324828f00106f01106b02206927926a00526700006d03e50f04b31402c11f0c8310014000227201,
0x104e19d04d19b0b34a90371a508f4ed03d0fb0812ee0700002270f72010bb22022905637c1ef31705a17e19a2d20f006a0010d00070690190cf0243130152d003322506d02400820621402728e02b1a92231aa0d51300d700f02900d00802100503211a01035503811900c26d02a26800406d0034cb02715d,
0x10ca17e01c3770ce17d0dd02600802503302b02917b0dc1790db2d10482cd0472231aa0d229011a01006f0113140e524828f2f20a320410d1190ba0080210050322af1b618101a02900d35503839c0720b006e0030314cb02715d0120b302e0070351a20171a105c0af28d0ad28a04d0162ab05126a00519f,
0x10f706e06902b29112806b02222d11231001402a00822212f11a01011900c2670000270580250332da0f32d613f2d104800022702806e2300d30790060472330492342530683c908e06800106b04031e03a11a01004d02b11900c1c600227501306d00304b0364ed03d3a61fa0fb1460001a32fd06e23109a,
0x12fc0c72220990d40070d31c10cf07e20e0441790500d700f2d52212cf10e2ef04922a0a622401500904a24e0cc1a20171a105c19f04e19d04d3c41183180d73120194cb0270d106f2010bb11a01019b05204d0162ab05111900c1c60021a502f04b01f4ed03f27006c26e01e2680044a90372d10a9000227,
0x10252921400d406d2db0d10240080270d20d307923109a2fc0c73840b720e04418101a0d700f02900d22401500904a1a20171a105c19f04e19d04d3120194cb02702b2912010bb11a01019b05204d0162ab05111900c1a502f4ed03f2680044a90370002270f706e0691ab0aa0480062451a13980a804726f,
0x106a0014cb0270252920691ab2010bb11a0102ab05111900c27501326700006d0034a90370002270f706e2930070d51400d10f22db0d13840b720e04423103a00904a31f04006a00118114e0d70800d30480cf0240691ab2010bb11a0102ab05111900c27501306d0034a903737a10f2d00330002270f706e,
0x107211b02c2490e51190fa2ef0491a20171a105c19f04e19d04d31501131000a06e2932010bb19b05204d0161a502f04b01f4ed03f26a00526700011f00b0002270f70530070d513b0d10460cf07d2cc02902a0080270d23840b70d312f20e04418101a0d700f02900d23103a22301400904a31f040311022,
0x111909b0f705319b05204d0161c60020fb0204ed03f26e01e26800426700011f00b11b02c1150fd0002270f231406f2940210050320030312000fa31000a0090ba3550382ab06026700015d0120b302e4a90410070872050fe00031406f11909b08804600624406504911511c00911702811503911302539c,
0x10fb1422f00f400022711b0691a20f11ad0171a30de1a119519f19419d19319b05204d02b1a502f4ed03f0000f901b00c11801006f29411b02c0002270f23141ac0de0f800e1a226e0f50970f109519f26d19d26c24d0862470852440651c510911c0093bf0301170281130252490e531908d31305931000a,
0x100426700006d03e50f04b11f0c80002270f23111a22950683c908e25207431e03a04800623005802600802b10e0470d42da0c32ce07e02506d2240152480303be06a3120190ce00702900d04d0161c600227501326a0052680040d72670d519d0d319c0d119b4cb04204b0364ed03d2fc0a40f90c62f3082,
0x11292520744a911e0480061a001704703b2f107119f19219d1912fc0a518101a02900d0d72690d519e17905024601d0f400e4cb0422240152220553bc0343120190f11ad11a01011900c06800106f01106b0220f901b3141ac0f705319b05204d0161c60021a502f0fb02004b01f4ed03f27501326a005268,
0x10182220553c208c3bc0343bb08a11a01011900c06800106f01106b0221a22950f901b3141ac0f705304d0161c60020fb02004b01f26e01e26a00526800426700006d03e50f04b11f0c80002270f231107a06f0d00072d10a90cf0b402a00802506d0270d20d307923103a31f08e3840b73c806820e044009,
0x103200303120009902a0b235503817e01c15d01200703517d09217b0914a911d0091300d40070d112d22301411a01011900c06f00a31107a0cf0e42ab05117905026700018101a0d700f4cb03c02916d0002270f20d22282250e600e0f50710f10f72f003b2f60d50460060490aa3980a824c06724601d245,
0x12f41440f90c62f30820fb1422f00f40002270f21a30f129701d3bc07524711331301539b1552250e622905631705a11a01006a00111900c0d307923109a06906a06f00a02900d3bf03031107a1c600226d02a26a00526800426700006d0034cb0d82490d42fc0a42f30820002270f21a30f1047296021005,
0x111900c1c600226d02a26800406d00304b22a04917c39e15a00006e1a32f024a2292980e62290562240153171823120193c010b11a01006800111900c24a17b0d307923109a06b06106f00a02900d04800604729631107a0f705304d0161c600226d02a26800426700006d0034cb0d804b0364ed03d2fc0a4,
0x13130152250e62292980d307923109a24b1a811a01011900c2f51c92f10712fc0a506f00a02900d0f400e0f129731107a0f901b0f705304d0161c600226800426700006d0034cb0d80fb0b004b0364ed0af1a510639c0720002270f21a31310340680013bd01d06b05a24703b31605604600611a01004d02b,
0x119b0f000e0f50712f003b0d700f02907304600624601d4cb04222905622301404906131705a3bc07511a01006a00111900c06901906f00a1a313131107a0f901b0f705304d0161c60020fb02004b01f26d02a26800426700006d0030002270f20d231229903b04600624601d0490613bc07506a001069019,
0x10a524601d0f400e3bc0340f11ad06800106b05a3160560d700f1790502280e60290734cb04222401522301411a01011900c06f00a3122991a313131107a0f901b0f705304d0161c60020fb02004b01f27501326d02a26800426700006d0030002270f20d229a02902a0d91780e42cd07d0ce0070d519d0d1,
0x117b0dc1790db18101a0f119c02b0290290734cb04222301411a01011900c0250332d10482cd04706f00a0d229a1a313131107a0f901b0f705319b0521a502f0fb0202670000002270f209c0070d10f20cf0c32db05823103a31f08e3c806825207402600804800602506d02b12e04703b2f10710d519e2fc,
0x122711b1a222217829b0070d10f20cf0c30000d60d20d42da0bc00604907404703b25306824601d3c908e3bc03406800106b04004d0621c600227501326800406d03e50f04b04b0364ed03d11f1e42fc0840fb0f52f20832f10a10000f306e31f1ae01719f26419d2631a126517e01c0f400e02600817d0dd,
0x12610690190d000717e01c3130150cf02417d10417b15022506d2d00333850d102400802705823103a31f1ae19d19002b12e2da0bc0d51260d30e106f00a0f209c0f901b0f705319b05204d0161a502f04b01f2680042670004ed02306d03e50f04b18101a0d700f4cb03c02907311f10031402c311055000,
0x131f1ae02900d0d72680d51260d30e106f01122229c0f209c0f901b26a0052680042670004cb04206d03e50f04b11f10031402c00022711b1a21af07d2cc02902a0d90ce0070d10da0d51260d30e117829b0f209c0f901b0d700f4cb03c02907300022711b1a222229c0060472620490611a001706a00119f,
0x14cb04231402c00022711b0260d429e02206a12831001422d11222202902a00806f01126a00526700002900d4cb07602503331402c2d613e2d10240d70ee2ce07e2cd07d00022711b0260cf29d06f0d00072d10a90cf0b402a00802506d17905022401531201906800102705806b0222da0bc23103a310014,
0x10320040212ab0600b302e4a904100320d0000080063542010bd03b04600624601d0490613bc07506a12831301522d22222505702400802b0a92d71c22d006f2cf0640d00070d307923109a2f10a12fc0840d700f02900d06f0110cf29d1a21af0f209c0f901b0f705304d0161c600204b01f26a005268004,
0x108c24d0d506800104600606b0220490aa2451a13100143980a82220992010bd35503802a0b217e01c18101a0d700f20e04415d01200703504d0620090b81c600226e01e26700006d00317d09217b0911790b14cb0d84a911d04b0364ed03d2fc0842f70f80fb0f52f20832ef0a00000f311b06e1a30d529f,
0x10290bf06524509611c0091170281150391130252490e511909b31501131000a06e0be11b2a00f209c04d01626a00526700011f00b00022704501011900c00011a06e0be0582da0bc0d307902629e23109a0d529f2fc0840d700f02900d06f0111a21af0f209c26a0054cb04231402c00022711b2a00673c2,
0x10f30960f10952521e324d08624906624708524406511c00911702811503911302511909b31e11b31908d31501131305931000a06e0be0f901b04d02b0fb02027501326e01e26a00526800426700011f00b00011a0470e70c04ca01a0001811b00c04ca00f0000d709d0bf02803c0004cb0c00452260d0000,
0x100a0470e70f901b06e0101190ba04d02b0fb02004b01f26e01e26a00526800426700011f00b00011a0091b106f2d10cf0d00070d313f0cf13e2270450d700f4cb03c0291702d722300022c0d40271320bd00921e3550382b81a215d0120b302e0070354a903720e1d02000490f600e2fc2322ee0880f5097,
0x100802b11022704502900d4cb0760250692d10240d70ee2ce07e2cd07d0002230260cf13306e0ad0eb0b11b50af1370b302e2ae10d2ac2114a90372050a32030a20f600e2f30ab2f10d30f50970f30960f109524d08624906624708524406511c00911702811503911302504800631908d315011313059310,
0x10960f10951a212424d0862490662470852440651c512311c00911702811503911302511909b04800631908d31501131305931000a0091b10470e706e0be0f901b04d02b0fb02004b01f26e01e26a00526800426700011f00b50f04c4ed02302900d4cb0760d70802d006f2cf0642cd04600011a0260d12a1,
0x131908d31501131305931000a0091b10470e70d709d4cb0c00290bf06e0be0f901b04d02b0fb02004b01f27006c26e01e26a00526800426700011f00b50f04300011a0d42a20492ee1722010bd39915235503822306915d0120240080070cd4a903702b16b2030a20f600e22515639b1742f10d30f50970f3,
0x102b16b0250692cf07f2cd0470d20070cf1332221523981722ef0492010bd35503815d0120d12a10070cd4a90370271322030a20f600e22d1f92251563a322f39b1742f10d30f50970f30960f10951a212424f1df24d0862490662470852440651c512311c00911702811503911302511909b04800631b119,
0x108524406511c00911702811503911302511909b04800631908d31501131305931000a2042a30d42a20470e706e0be0f901b04d02b0fb02004b01f26e01e26a00526800426700011f00b00011a06301c17f0b202b1101811b022704517d09217b0911790b14cb0274a90410070872d10ef0000d52042a3008,
0x102231001406a00122209906f1992010bd35503802a0b217e01c00913017d09217b0911790b115d01200703506907b11a0631811b00d709d4cb0c026700006d0034a911d0000d507c08b31509e26a00500006907b0ff11a06322704500031509e0a30f600e2f30ab0f50970f30960f109524d086249066247,
0x10d507c06907b31509e11a0632270450f901b04d02b1c600204b01f27501326a00526800426700006d00318101a02900d4cb0760d70800d30480cf0240002d11a32a40292cd0462230140d00073110220d30480cf02406a00106f1992d01100d507c06907b11a0630d709d22704526700006d00300002b09f,
0x102302900d4cb0760d70800d30480cf0240002d11a02a51ee20414317e01c2f21780f606117d1040480063850d104711323103a24803024601d31f0403be0ad3bc07506a00106f00a31301539b1553110552250572230692cf0642cd04637b21f02400839d1050270cf17b1221790da2da0bc0d000702b09f,
0x100d4cb0760d70800d30480cf0240002d12a601719f04e19d04d0f627c24c0672480303c21833be0ad06a00106f00a3190a631105522b16e2230692d51c02cd0460240080270cf0d00071a32a402b09f0d507c06907b31509e11a06322704519b05204d02b1c60021a502f26e01e26a00526700006d0034ed,
0x106f0000d113412a0f30a12f20d42f003b04600624803024601d0490613be0ad3bc07506a00106f00a3130153110552250572230692cf0642cd0460240080270cf0f705c0d00071a02a502b09f0d507c06907b31509e11a0632270450f901b04d02b1c600204b01f26a00526800426700006d0034ed023029,
0x10f62a80a622b16e3181830240083c30670270582d50f124d0d52da0bc0ce0072f70f80d30e10f212a2f20d404600623103a04906124803031f0403be0ad0d113402b09f0d507c31509e11a0630d709d4cb0c00290bf2270450f901b04d02b1c600204b01f27501326e01e26a0050001a20f606b2a72a62d0,
0x127006c26700000006f2ab1051a22a922704500039d2aa0171a105c19f04e19d04d0f62a819b05204d02b1a502f4ed03f0001a22a90070d30470cf1332cc06902400802713222d14922205531b11931000a06e00106b2a70d113402b09f0d507c06907b11a0630d709d0290bf27006c26700006d0030001a2,
0x11c60020002452b00ad06a0e831509e26a0050003be2af11a06a0e82750130003c92ae0d606a0e826d02a0003c12ad02606a0e82670000003bb2ac00106f2ab06907b06d00300006a0e80070d30470cf1332cc06902400802713222d14922205531b11931000a0d113402b09f0d507c11a0630d709d0290bf,
0x12f40f60000f32b71b22f41440000f12b60740481352532b20002fd1b317b04813524b2b10002f51b20890481352452b00002ef2b50060472b404d02b04b01f0000481351762482b339d2aa0000472b40303be2af1c60020002482b30683c92ae1c60020002532b210b3c12ad1c600200024b2b10183bb2ac,
0x100e0f72b90f52b80f32b70f12b60f901b0fb0200002ba04400904a20f0c72010702fd1b32ef2b52ab0514a90370000f72b91b32fc0a50000f52b81b2
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_2_0]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_1_2_1]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t :=
  size_ge_add_two_of_restrict f_0 ⟨2, by omega⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_0_2_0]; exact lower_1) (by rw [eq_0_2_1]; exact lower_4)

end PEqualNP.Outside.V_meta_125622__k9

theorem PEqualNP.Outside.V_meta_125622__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15372465580980627182 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15372465580980627182 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125622__k9.upper, PEqualNP.Outside.V_meta_125622__k9.lower_0⟩
