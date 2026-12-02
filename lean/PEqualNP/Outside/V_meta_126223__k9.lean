import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126223__k9
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (17294091146077925376 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0xc0ead5c0 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0xcedc : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0x24 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [6, 13]⟩], 14⟩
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

theorem upper : HasCircuitSize 6 f_0 9 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

theorem eq_0_0_0 : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_1_1 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨1, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_1_0 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨1, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 5 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x10b40a009700000043b1bd39c50e00043a27210f2712bf0000f850d08c0bc07600000032743927012350c00050b43843743650a50939b1bc00000039a10e2be26f1401630002bd26e22900022826d1bb0001911ba1220005083991b950743550643439809f07503305b16208701701402502e04800402602d,
0x11ee0000004411291ed27732b22d0000005183a332a3a22765170001433a11281121110a10e60004403a022c39f0e543f5160000002c21272c11ec1261eb0001255151641100e41420d300051432951343e43d43c1920000001be14122b0c651251151039e0002752c027400000039d50f22a273000124328,
0x10d70000003a91681c00c83331bf4474460000003a83323a72c951d2c83a651c0004453a50a20be11423019709819600051b3311951ef22f1671662c73300000004441940c70bd4432c60d61930000d532f08e07d2c50e70a708d0d400000027b2c427a51a44232e32d2790005193a41651132c327822e32c,
0x10c90001990005240000000000000000bf00016a00f2ce0715230b55223aa5210000001f00533371442cd44d00044c0000000000000e903433611652011500000044b0000000a90001c101a2cc04000016944a00044900000051f0e82cb0fb51e3350000000004480000000a803f05605c3341982ca0fa0f9,
0x11f44572330004563b116e45500000027f3b01f323252e0001f216d23127e2d100045433a52d45352c00016c33927d1c22d000027c52b00000045252a0000004513af0000003ae4500000001f13380000003ad5295280005273ac00000044f44e00000000016b0273ab0a35260d82cf000000000000000525,
0x11f60000cb17016f3b911712a1c600023853b53a00045e45d00000014508f28319b3b83b75390001c55385370002370005360000ca2822815353b65345330000fc0623b51c42d63b445c0002d553200045b53145a0000000a423619a1f52802d433b0005304592352342d300045852f3b33b20000002d21c3,
0x10000000882882390002da00046946853f00028700053e00046700000000053d0000eb0684660fe3bf2d933f0cd3be0000fd33e28646546400028546346200019e19d3bd53c3bc00028433d0000000ea0720000da0002d80633bb19c0003ba2d733c00000000046100046000007e0cc0d945f0001f714612b,
0x10000000000000000000000000000005500690002db00046b00054f0003c254e0000ff54d54c54b0000000000000000000000000ce54a3c10000000000000003405495480000000770003c00005470005465450005440001f846a5430005420000000001715410000000ec54023a000000000000000000000,
0x10000004731fc00000055b00055a00028b1741731180005593445583c73c62de28a0000003c50000004722dd3c423b1a00000001fb3431fa00019f14747155755600000047046f3423c30000000002dc0001c755500003217246e0000000000003410001f955446d00046c000000000553552551000289000,
0x108912f5655640001c90db1784790000002e200056334a3493cb0004780b612e00028e1770cf3483472002e114b0003ca14a3c95625612e01ff12d0005602df1034771c828d0aa1023461a11fe1493c823d10155f23c00047647517655e34547400001d55d1481750000000001fd09955c10000000012c28c,
0x156e0ed56d1a407f2072061cb1a33d247c00056c20505e1042042030003d10000002e82942930003d009024256b20214f0b72410730ae3cf2920000001791192e756a3ce2e620100056914e08a14d24023f0ad23e00013014c1ca2e50780573cd29100047b5682e434b3cc47a5670ac5661a20ab2902e328f,
0x148100000035034f2970000000000b05750002ea0dc1510000003d720b00057417d06a0c034e24400024300000048015034d00057303834c00047f17c17b47e0470305720af0005711310ee1a83d62965701a70003d520a0642091a617a0190000003d41a51ce3d303502c20810500056f2e91cd47d2951cc,
0x100000000058300058258100000000000058000057f00000000000057e48357d57c57b57a5790005780000002992462980000000005770000004823da2ed0000002ec0000003530000000000790910003d90000003522451520000000005760000002eb0ef11a0000003d800000035100000000008005f000,
0x120d48709a00000048611b1cf05002915320c0280f004d5922ef00a00c59159058f00000058e58d58c58b00000058a0540070030000004850180010240004842ee04f005036000247039589588000000000000000000000587000000000000000000000586000000000000000585000000000000000584000,
0x10000000000000000000000002f61aa3593583572f51341331561551a929b2f42f32f259d59c59b59a5995980000000000000000003562493553e13e01320de1d11d00dd17e2482f13542f000059700000000048f3df5963de48e29a48d10648c48b0000000000003dd5955941545933dc48a3db489008488,
0x10001070c10f25ac35c09211c0f113505800000020f2f949335b29e35a0005ab3e424b24a29d2f80005aa20e3e31d41d30004925a90001ab0000000000005a815709b1d20000000000000000000000002f74914905a75a65a55a400029c3e25a35a20000005a10000000000000000000000005a059f00059e,
0x10000000000000005b44990004985b30000000005b20000005b10005b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004974960000000000000000000000000000000000000000003e50000000000000000000005af4955ae5ad494000,
0x10000000000000000000000000000000000000000000000000000000000005ba0000000000000000000000000000000000001ac49b35d0000000000000000000005b90000000000000000000000000000000000005b83e60000000000000000005b75b649a0000000005b500000000000000000000011d000,
0x100000000000000000000000000000000000024c3e70000000000000000000000000000000000000000000000000000000000000000000000000000000002fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049f49e5bc49d00000000000000000000049c0005bb0000000000000000000000000000000000000000000000000002fc2fb29f000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x148252020f00031b03959067b0800002513e758f67b08000017917e58e67b08000009702e58867b08000052020f57951857828a17151b57a0060382ae55c51d57b5ea00b02a2ed2d256551f57c60e00904e4842f656c5214826322ee07258931a57465659109658d51357d51757f51558252358100067b080,
0x117e31e03067b0803290b700065724349f39724755224555124355024f48924d48824b4872494865ea00b60e0096322ee2513e70006574d83e858752020f0003290b758652020f00032717f58552020f00032403658452020f00032309258352020f00032106a58052020f00031e03057e52020f00031d0f2,
0x109307816f59f4d53c11773da17500717320c1710995ea00b60e0096322ee0952984d83e824349f17917e31b03909702e32403667b0803290b70006572455bc0af3f30d609802d16a16109307f16f59e16d59d4cf5431773da17500717320c1710995ea00b60e0096322ee0952984d83e831b03909702e179,
0x100015308a58a65702900007304816116f0f916d29d16b3593f20af09802d09307f4cf5442463972455bc24349f0952984d83e824948617109924b48717320c5ea00b24d48817500760e00924f4891773da6322ee17917e31b03909702e31e0302513e73290b700065702916116d0f816b3593f20af09802d,
0x159a14959814759765702915308a00007421f04d04707117b06f1ca4b033e4a71450730480002f70743002231d40470711a406f1ca4aa3ba4a712a0730480002f70742fa22118039724d49024b48f2495a62475a52455a42435a31765a72513e767b08065702900024e02158c65702900022b0a458b657029,
0x11cd06f1a23d208c3cf32b0730480002f70742fa14918104707117a06f1a23d81953cf1ed0730480002f70743001471ac1566330091511a960f48522609e2255bd65702922b0a400024c17422022221e22813500963215660f00b1513585eb1ce65702900024c1742282255bd0861512f414f1a814d2f114b,
0x112d0060006322d32d91fa2d61fd5be3cc3ac19105000312201604d14e04b28e12b3df1291cf12724712535348c53848333a04f00212d0060006322d32d52dc1fb4a007420116e2030ca1ff1161fd1291fb1c50002042992bd4901d604707117a06f1a23d81963cf22d0730480002f707430014b1d5047071,
0x10de00304d0b604b0880513e23b41103ab0c500004e1fe2d32dc1272fc0e31260163ae23d1251d31231d205000304d14e04b28e12b3541290dd48c3b748327f04f00212d0060006322d32dc1fa2d61fc1ff5bf1251240163b12e51231d205000304d14b04b28e12b3e01291d012717d4863b34832d304f002,
0x10515c00240df5930dd5920db3db0e10040005ea0081b30493db1b205a0090981b74941b54933701bb0da0240df4950dd3e40fe0131053dd10348c10148b0e10041b904e10700060f00b0005ea2991dc1d74a10321dd52f1db2341d92331d72d20001de29946c09301612551112351000012c12a1261283ab,
0x11d81dc10318248e1040131dc0321032741012700ff1221db2341d92331d72d23950da38d10238917546d1c81070001df01700060e2b02b42bc02c02924c04707156e06f2940730480004a80743d02f95c11111280163b42411251d31231d212d00612b24863300960f00b5eb20b0002012941fc1fa2dc126,
0x102e3290b731e0300000ff46d1730980272fd01310550a1034371014360ff43500010628a3870542341da03246d1771d748a3942730fe0131031821dd1c21d945610532710109f4683463901ff02602502924c02b0231070001df01700060e2942b02b42b92bc02c5c20321db48d1d748c1df01700060e02c,
0x109e22513222315522115421f45f65702922b0a40004a82282f814f3e902d09305e0952453f703f4000a22b31a02bc1c80280250272fd0990af3f333338b07546323046c23409702e31e0303290b731b03900002a2ae02c0ff1db1735c302d09524509305e4000a23f703f2bc1772b310038b075394273097,
0x117917e32403609702e24e02100004e20107514d24424624809404a24a48d3ea0161255b71233e512d00663300900060e12a1031261282020c10131053de10348d10700000010002c60e0fe1db4a208614d24a1472f714b24914929c15308a00021e14e1502202242220752102793d01042b133b074133226,
0x13fd2eb3f20af09802d09534f2471702453c117917e32403631b03909702e31d0f20000754d52480924cd3eb46a24a2f82b92cd3fd2eb3240360004d50991735c414e04c0032dd1690510c017416117149216d29d1732f816f35a16b3591771063fd2eb09802d09307824354d4d50683010373d811329419a,
0x102c2b01d929f0130ff48a10148b10700010500f00060e02c1021d70b80321dd48e1db3de1d95951d73dd1df01700060e02c10500f0161290dd12335c12549a1fe0741271ab12d00620505363300900060e1051fa2001fc12a2022fe2da2dd16924c20e1741611735c416b0d617149216d29d16f35a177106,
0x12031c448b5351fa1d212201612b43f1070001df01712d0066330091270e400005160e1241283b20292b75c608614d1661492c614f0a114b19614719515135b3d60ae3d903715308a0000512b93012fe2920755c51753881220280250fe01302734610110510329946945602b02310700010500f00060e2b9,
0x13d60ae15135b14719514b19614f0a13d903715308a0000512b90753012fe35d1531b405a0dc0241b74500df26e44555836d3430e10041b904e1b30490005ea0082940da0053ec02c0053430032dc36c16236b2280002930082940060db4a30321db5b11d95b01d75af1dd5b20fe01310111c1030c110535c,
0x11b30490005ea0080df09b3dc1b605a0de0241b544f0dd26d44247136a2dc00202c0053ec0db4a30e10041b904e1b30495eb0380071170002940082931573dc1b605a0de0241b544f0dd26d44247136a2dc00202c0053ec0db4a31b30491b904e0e100400703529511300911b5eb04f14c0861492c62925c5,
0x10702fa0764d92974d40783fc0904ce07f09202d0953d90993d84000a23fe1983fb2cc0e10041b904e07304824e0213290b732403631e03009702e32717f3230920005ea0292b63902bb2bd1dd14d0031735c701310500f02d14a1031bc38f3c810700000060e0290fe1002b62a005a1b73dc1b55941b904e,
0x12f616d3a90993d716f44916b4483fc0903f605e17917e67b08024e02131e0303240360000e00031721740932a104707106906f02b3dc0c73d30e629828b28f46f3701bb44827b43f3ac0da0241b605a0df09b1b30491b53ae0091730dd13f0750374443c636c3c53d81132941c246828d3051f83000682b8,
0x10903f605e09202d0950db3f203e2d20ab3ab0de12d0066330070990c032403631e03009702e31b03900017505112a1281261581531b405a0dc0241b73ac1b352700919e0df1900db12143e46f36646e0e10041b904e0005ea00328f0420240dd13f0df1900db12136c3c536646e2940b428e168170161177,
0x11690930900990c01271361fb1cf1fd1d063300720020d0e10040df09b0091345eb02731b03909702e3240360000031750511293fc5c802d0930900950db3fd00e3f203e2dd08f2d20ab3b41103ab0c50990c009702e32403631b0390001750511271360161230e51251413b508f3af0ac2dc00e2d60193fc,
0x113007004722529a06f02b0750ae3d30e63d71662232f32212f221f2f122b0a407304865702900060e2922db2fb2fe28e3022f802914d5c91620da3ec36d3430005ea00829400509c0240dd5050db4330000e00de3631d734036343328a22a0da0243aa0ab0dd13f2d303e36c3c53f30db2945c009402d2dd,
0x12d52f802914c0745ca0861511a914f13315308a65702900014c07414614a1482272a208614f3e91472781493a52290fc15151a14b1653d11cc4a92e83db14f4af1303d70ed15308a0002db2fe3022f814c07135e2a01012290ff1223933483891752b72852bb53d2b133b22609e2290fc4a92e84b347f4af,
0x10295cb2a00ff1221012293891753933482b12c32b71942bb3313db34c3d147c3d71a714e0864b22864a83b94ae0fc1512f522809e2272a22210cc1490972252d722306214b0a61470d34b00463d802f4aa0343d202b06e04721f04d07135e15308a65702922b0a407304800060e2db2fb3012fe28e2df302,
0x13862d32f602807014f35f1fc0260252ae11202d0913ce0ec00002a3862f602814f0752a30bb38b1481000132b308d10500f14e08602d12d1030b30ff09614b1963910ce1492c614732f3d90372b935d3d301815135b3d60ae0745ca14d5c910700015308a00005160e2922db2fb3012fe28e2df3022d52f8,
0x13000684d407815308a24e02132403631e03000009314c14e15006f0b001310308b0ff07510109f38a1003901ff02602510500f02d01c2af1643cf2054a607d2b80bd2b207c22809e3d802f3d202b22713306e0470752a322513222315522115421f1a802b02310700022b0a465702907304800060e2fb301,
0x10932fe3022f814e14c4a42f522809e07535b2271a922535822335722135621f2f465702922b0a400005115105808614b1961492c614732f3d90373d60ae07404706f0b03000684d407815308a07304824e0213240360000932fe14c07014e15015908614909714b0a61470d33d802f3d202b2fa0764ce07f,
0x102814d4a501310308b0ff07510109f38a1003901ff02602510500f02d01c2af0d82b80fd2b20d922609e2290fc4b047e4aa3d34a707e4af13007004722529a21f04d02b0231070002212f22232f306f02b22b0a407304865702900060e2db2fb3012fe3862f602814d3d23d80745cc15907135e0001502db,
0x103e2d20ab3ab22a28b34000202c00509c0070353631d70df09b0e10045eb02709202d0952443fa0522da2913b339e2931570091340990c024e02131d0f232717f09702e32309231b03931e0303240360001750511292940db5cd0ae0745cc3d922f3d30e63d716600060e2942922db2fb3012fe28e3862f6,
0x14a407135e14d4a50295cb2f91f74cd2963f40e72d42903032883ad43d4d72ec28d1c63fe0c843d3ab2de3d01b405a3b73291b745029728a44555736f10d36c1621510581b904e1b30492fa0764ce07f3000684d40782ff0fe4d315128f1633af0ac2d60193f605e38705410700060f00b2f70eb4cb1503f2,
0x14a83b94ae0fc22809e06e0472271330755ce02835f21f1a822115422315522513222b0a407304865702900005160e2db2fb3012fe3862d32f62d52d92f82fc14f0705cf0131010bb1030b30ff09638b14810500f3910ce2b308d02d0912b935d3d301810700000005160e2fb3012fe14f0290755ce35f14e,
0x10633d11cc4a92e84af1303d70ed22b0a465702915308a00015060e2942922db2fb3012fe28e3862f62f82fc14e0715d03e92290fc4a92e84af1300705cf00060e2db2fb3012fe3862d32f62d52d92f80512fc14f4a62a01012700ff12238d1023891752b51932b12c32b71943d52083d147c3d71a74ac19d,
0x110700060f00b3631d70df09b0091340e10045eb02707304824e02132106a31d0f231b03932309232403631e03009702e0001750511292945d12a01012700ff12238d1023891752b53bc2b133b2b728522609e0284a522529a14c08622133c1490d514727821f45f2290fc2232840750ae14b1654ad2093d5,
0x12911f92d42904411f03ad43d1b605a28d5541b51533653980dc0240db5cd2f70eb4cb1503f203e2d20ab3ab22a38705428b34000202c00509c28f1633af0ac2ff0fe3000682fa0762d60194d31514d40784ce07f3f605e09202d0952443fa0522da2913b339e2931570990c01510580070351b904e1b3049,
0x12d303e3f30db00402c09402d0035c80930903fd00e2dd08f3b41272945d13631d70df09b1b30491b904e0e10040070350091345eb0270990c031b03909702e32403600017505112915a04706f02b0750ae3d30e63d716614c1590715d014f4a62fd0cd4d11193f80332f91f72d82004cd2963b12c03f40e7,
0x135115308a24e02132309232106a31d0f200015029309514e0714a708614909714d0e614b0a61470d33d802f3d202b15308a00015028e30114e2fb06f0cf05a1b744e1b544d43a46d00402c0033403631d70df09b1b30490070350e10041b904e0005ea28b00801a05a1b744e1b544d43a46d28a22a3aa0ab,
0x10a465702924e02132403632309231b03909702e0001750512af2933b55d308614b49d14749c14d49e2290671490974b00463d802f06e0470714a715308a07304800063215012b2932dc09530107414e5d20861490d514727814d22e14b1653d50633d11cc3d70ed2f91f74cd34f2fd0cd4d12ea2ff0fe4d3,
0x12dc2f630107414f3600131034371014360ff4350001061043870220464b106706e04722809e0712062271333ce16422513222315522115414e5d221f04d07535d3000682ff0fe2f70eb4d43524d33514cb2e909402d0930903fd00e2b83a02dd08f6330070990c015105812a15812915a12713607304822b,
0x112713615308a07304824e02131e03032403632309232106a31d0f231b03909702e0001750512af2b95d408614b0a61470d314d22f1490973d202b3d802f15308a0001503012942fb14e06f06b0464b106706e04722809e0712062271333ce16422513222315522115421f04d07304822b0a46570290002af,
0x136c26e3671903655074d43524d33514d12ea4cd34f4cb2e90de02409402d0dd26d0db22809309036a2893fd00e2935d32dd08f3b41420990c01510580e100400801a28a3385eb0ef1dc0321d72cf1d91c11db27c45e1470280250271fc02b02338702210500f02d0f01070001df01760f15212a15812915a,
0x110500f02d0f010700060f15212a15812915a12713632309231d0f209702e31e0300001750512af1d80861490d514d51914727814b1653d50633d11cc3d70ed07004706f06b14f3602fa0764ce3503f70192d70ac3ae1242b21fd4621f107535d29517328e14628c3c23000682ff0fe2fd0cd2f91f72f70eb,
0x12b03283b22913ac2902db0522d50e73fb2443f534e09402d09305e3f70192d70ac3ae1242b21480dd13f38f39b38a0bb38926f36c1721000132952d11030b30ff0964691763910ce2b95d400801a0e100428a3385eb0ef1dc0321db27c1d91c11d72cf45e1470280250271fc0990c002b0231df017387022,
0x107004707511b3da2c806f06b14c4a42fa0764ce07f3000684d407807304824e02132403631e0300001500930092942972db2f82fe30214e5d50321db1f31d72321d927d1dd16b4691764631fd45f1740001de2ae2b22b828b02924d0240df2bc0db1b836b2dd3653412923b028c3394663c94604752b639f,
0x13631d70e12bd36c1722b91423b508f2dc00e3fc0902b31243af0ac2d60193f605e09202d0950db3f203e2d20ab3ab1bd0990c02af1d81df01702b02360f15202d0f012a15812915a12713665702924e02132717f32309231d0f231e03009702e31b03932403667b0800001750510092940de1dc1d95d614f,
0x12de3d04d31514cd2963b75173fa0523f40e72bc1772bb4772da2912d42903942733932723b339f3ad3280fe0132b75602b134410110510329946c2334674544614522493e115105820124863300710700010500f1710b45eb0380071172961fb36f10d2990983701bb0da0240dd13f02602502924d28a031,
0x11bd0990c02af1d81df01702b02360f15202d0f012a15812915a12713624e02132309232106a31d0f231e03009702e31b03932403667b0800001750510092942931dc5d704707120607511b3ce2c20730480002f600928b06e14d0df33214c1d13dc16722513214e5d53032884d72ec3fe0c82ff0fe2f91f7,
0x10321d70b81031821d95d62493e115105820124863300738702210500f1070002fa0764ce07f3000684d40782f70eb4cb1501710b45eb03800711702602502924d28a0313631d70df2bc36b2dd0e12bd36c1722b91423b508f2dc00e3fc0902b31243af0ac2d60193f605e09202d0950db3f203e2d20ab3ab,
0x10693d50633d11cc15308a0001502f82fc30414e14c0711ad1304ae4630701592241d114d0df06f06b14f4a62ff0fe4d31513fa0522da2913b339f2fd0cd2f91f72b72df4d11194cd29638f39b3f80333f40e71004a22d82002d42900ff0963b12c13ad3283913472b51c72b13444681f34651f246152c1da,
0x132106a31d0f232403609702e31b03931e0300001750510092942935d808614719514908c14b1653d90373d30183d75710740472fe1590711ad14d0df06f06b2fa0764ce07f3000684d407815308a07304824e02132403631e0300001500932f600929428b2f82fc30414e4a808614b1be1490d51472783dd,
0x13631d70df2bc36b2dd15105802b0231df01738702210500f02d0f010700060f1522fa0764ce07f3000684d40782f70eb4cb1502b31243af0ac2d60193f605e2b91423b508f2dc00e3fc09009202d0950db3f203e2d20ab3ab1bd2af1d80990c012a15812915a1271360dd13f0e12bd36c17224e0213290b7,
0x12d32fb3012f602814f0c23e92293b94a92e807035f14e4a83051f82fd0cd2f91f74d92974d11194cd2964000263f80333f40e72e047b2d82002d42903b94403b12c13ad3282bd4782b51c72b134446d4584653af4613391dc5d702602502924d2990982913c328d3413701bb3681ba3641b828a0310da024,
0x10db3f203e2d20ab3ab1bd2af1d80990c012a15812915a12713607304832403609702e31b03931e03024e0210001750510092945d908614b49d1495bb14749c15308a00063215012b14e14c2284a909e22907d2271334a707e0752a307035f22513222315522115421f1a802b02322b0a465702900060e386,
0x11f54b00ea4a607d2284a914d0df06f06b14f0c202924d28a0313634340de0240db22836a2892935d80e12bd0dd13f36c1726330071510581df01738702210500f02d0f010700060f1522fa0764ce07f3000684d40782f70eb4cb1502b31243af0ac2d60193f605e2b91423b508f2dc00e3fc09009202d095,
0x10093ed1d70e15060000de3635da4a914d49e00063215012b14e2282ff20506e0df3ce2c214c1ae07107e22314522112a21f1f50001500932f600914e28b4a724e08614b24914929c1472f707404706f0b015308a07304800015009314e21e22022207014c1ae2100740472252d807107e22314522112a21f,
0x11732945d96330071510581df01738702210500f02d0f010700060f1522fa0764ce07f3000684d40782f70eb4cb1502b31243af0ac2d60193f605e2b91423b508f2dc00e3fc09009202d0950db3f203e2d20ab3ab1bd2af1d80990c012a15812915a12713632403609702e31b03931e03024e021000175051,
0x11d70b800060e02c5ea0dd1da1021dc3611ae07107e22314522112a21f1f54a607d2282ff14f0c214d04f02924d5ea01a1df01760f1522fa0764ce07f3000684d407824e02132403631e03000063215012b3862ae2d30932f62b22b800828b3ee07d4a724e2282ff14f0c202924d28a0313635da0df26e36d,
0x115a12713615105863300724e02132106a09702e31b03931e03032403607304800017505114e0270dd5db0130ff0961010bb39134738b3c74682d14621f11dc36110310e1db1f238c28c4641c710700010500f00060e02c2b22b85ea28f2950270dd2b54aa1051000131d80320ff3e41070001df01710500f,
0x104707521022112a2231452251f621f1f507107e4a607d2282ff2fa0764ce07f3000684d40785eb03800717128b3ee0093ed2b91423b508f2dc00e3fc0902b31243af0ac2d60193f605e2f70eb4cb15009202d0950db3f203e0990c02d20ab3ab1bd2af1d838702210500f02d0f010700060f15212a158129,
0x114e0275dc0130ff0961010bb39134738b3c74682d14621f10001061042b22b828f2950271021dd3620cd2fc2084d11194ac19d3f803324e02132106a00017509322906f3d52d93ef0cd2fc2084d11194ac19d3f80332d82003b12c12b54aa3d40bc2901fa36826c14c1ae29406b00402c00304228e0cf06e,
0x10684d40785eb03800717128b3ee0093ed2b91423b508f2dc00e3fc0902b31243af0ac2d60193f605e2f70eb4cb15009202d0950db3f203e0990c02d20ab3ab1bd2af1d838702210500f02d0f010700060f15212a15812915a12713615105863300709702e31b03924e02131e030324036073048000175051,
0x10321dd3621d70b810310e1db1f238c28c4641c72b42c13b02002d93ef1b405a3d40bc1b73ac2901fa43e5563681ba3671210da0240dd5db1df0170e10041b904e1b30490df09b14c1ae29406b00402c00304228e0cf06e04707521022112a2231452251f621f1f507107e4a607d2282ff2fa0764ce07f300,
0x13ee0093ed2b91423b508f2dc00e3fc0902b31243af0ac2d60193f605e2f70eb4cb15009202d0950db3f203e0990c02d20ab3ab1bd2af1d838702210500f02d0f010700060f15212a15812915a12713615105863300707304809702e31b03924e02131e03032403600017505114e5dd0130ff5ac1011051d8,
0x110500f10700002d0f060f15212a15812915a1271360990c009702e31e03032403631b03924e02100017505100c0321db1f31d72321dd1f11d927d4691764631fd0280250275dc28e0cf06e0470752102251f607107e22314522112a21f1f54a607d2282ff02b0231df0172fa0764ce07f3000684d407828b,
0x12b84ab0742033552012481ff3541fd3e01fb3df20505363300705100c00017512b0120131030b30ff0961010bb3910ce38b1480280c214e5dd2b91422b31243b508f3af0ac2f70eb3000682dc00e2fa0762d60194cb1504d40783fc0904ce07f3f605e09202d0950db3f203e2d20ab3ab1bd2af1d8387022,
0x112401612311c1d910512d0061df0171d70b81030c112b0121270dc05100c1290dd6330070001752021ff60e02c0291013f04991240161dc03212311c1d91051000131db1f30ff0964691763910ce12d0061070001df0171d70b81030c112b0121270dc05100c1290dd6330070001752021ff60e10402c029,
0x13b832a09702e3290b732403631b0390001751ff12504b5de0632fd0cd0700474d111906f3ef09202d0950ee3f803324e02107304832106a09702e0001750983d50742292d91af00304d1a104b28e04f00248327f3ab0de1290dd1270dc05100c12b01212d0066330070001751ff2d31830321db5b41dd499,
0x10dd1270dc63300705100c0001751ff3b021109e2291af2271330750182fa0764ce07f09202d0950ee3f803321f1a822115422315522513222b0a465702924e02131e03009702e32106a00017509814f3d53d32d95df02d0952450930904000263fd00e2e01032dd0ad4901160990af3f30552d31833b50a0,
0x103909702e32403631e0300001752021ff14f10402c0295e00264012452e010309402d3b822c09305e1220163f70191255de2d707712d00612b0124872d54901161290dd1270dc63300705100c0990af3f30552d31833290b709702e31e03031b0390001751ff04b1070161251251231ea12d00612b012129,
0x104707106307503706f02b3d35df3d41932b410238c2be0fe0131013f03d80a12b84ab2fa0764ce07f3000684d40782fd0cd4d111909202d0950ee0990af3f30552d31833f80332d808904c00304b10704f0023b02111070001030c160f11a12b0121270dc05100c1290dd63300707304824e02132106a31b,
0x150d00010610410238f11d19d4ad20922809e07004722713321f1a822115422315522513222b0a40730486570290002d92fc14f06e07424f0130ff07510109f38a1003901ff2b207c2b80bd3d202b3d802f2fa0764ce07f3000684d407810700060f11a24e02132403631e03000009314f10410202706f5e1,
0x117848a2362fd0cd4d111909202d0950ee3f80330990af3f30552d31832d808904c00304b10704f00263300705100c3b021131b03909702e32106a24e0213230920001752021ff14f10402c5e30ae3d71ee07424f2b72df06f5e138f11d10700060f11a0002d90932fc2fe14f1041020275e201310139b0ff,
0x10950ee3f80332d80893b02110990af3f30552d31833fa0522da17804c00304b10704f00205100c48a2361fe07420505363300722b0a465702924e02132309231b03909702e32106a0001752001fa1fc20214f5e40250295e002b0230275e21030c160f11a12b0121270dc1290dd2ff0fe4d31513fa0522da,
0x12b80fd4aa0344b00462fa0764ce07f3000684d407824e02132403631e03000009310410610202d22706f3f10fc4af1a722809e06e24f2271333d61940750912b614a02c5e338f11d1030c11052fe10700022513222315522115421f1a860f11a12b0121290dd1270dc2fd0cd4d11192ff0fe4d315109202d,
0x124a0003014b114d07530001a28a1f600911b22424a07404706f3f15eb04f14c1ae22314507113022146221f4614a60d84ae2851511a922609a17305b2ae01c24b29b12b01238702210700007304865702967b0800001752023f20932fe14e10460e1022b702d5e50131010bb0ff09638b0a93910b52b20d9,
0x10ee3f80332d80893b02110990af3f30552d31834872d512d00648553004c00304b10704f00202b0231df01738f11d1030c112b0121270dc05100c1290dd63300710700007304865702931e03031b03909702e32106a24e02132309232403667b0800001752021ff14e10460e2b73f21132942d83d9037224,
0x113022146221f4614a833b4b04654ae2851511a922609a1730fa2b017538b0753881221d94540fe0134663c91013f02b84ab0280251d70b802d5e50272df24b29b2fa0764ce07f3000684d40782ff0fe4d31513fa0522da17848a2363f52ca2d547a3ad43b1240161230d23ae12f2d60193f605e09202d095,
0x126e0dd1b936d17336719e0083630e10040030420005ea28f2952980da4ac39a37112b0dc02400402c0df09b0070350e10040005ea0022980da00836302c0092890051fa36b2283681ba0000060022902920db2a40321db2301dd3b04621a029322e2b20d93d71a74aa03406e04707530014c1ae223460071,
0x131b03909702e32106a3290b732403631e0300001752021ff14e10460e0740705e702c0091730051fa36c1623681ba0da4ac2990c72910bc3dd0bf3d52084b42384ac3bc2bc0da2b410202802502710039427338c2be38b0750070350030425eb04f0002fc30402a02c22714d06f28f2952b30ff5e60240df,
0x14d92974000262e02044901162ff0fe4d315109202d0950ee3f80332d80893b02110990af3f30552d318302b02302d14a38f11d1030c11270dc1290dd1070001511a922609a1732cc2b73f23fa0522da17804c00304b10704f00263300705100c48a23612b01224b29b07304865702967b08024e021323092,
0x126d0db22836823a36a2890002902920e00091840240df2270dd1b936823a36719e0083630db2a40030420070350e10040005ea29029829228f5e80250271ff0293f039109f1000130ff5e62b20d92b80fd29406b4aa03428e0cf4b004606e04714c1592fa0764ce07f3000684d40782fd0cd4d11193051f8,
0x12d504c00304b10704f0021270dc05100c1290dd12b01212d00663300731e03031b03909702e32106a65702967b08024e0213230923290b732717f0001752021ff14e10460e0745e94511b605a4475591b515336e3990dc0240023630e10041b904e1b30490df09b0005ea2962980080da3f30240df2270dd,
0x10630705e72fd0cd4d11193032884d72ec3fe0c82de2e748e45d3051f84d92974000262e02044901162ff0fe4d31511472f92290fc4af4641511a922609a1732cc2b73f23fa0522da17848a23624b29b1240161230d23ae12f2d60193f605e09202d0950ee3f80332d80893b02110990af3f30552d3183487,
0x112d00663300715308a65702931e03031b03909702e32106a24e02132309267b0800001752021ff14e10460e5ea05a1b727b1b533744928b4413420022a43701bb3681ba0da3f31b30490091841b904e0e100400703529322e2990c72972c82910bc5eb04f14c2a214b2c71490d53d70ed3dd0693db14f3d5,
0x114c0861492c614b2493d60ae0745e91472f92290fc2232844af4641511a922609a1732cc2b73f224b29b2ff0fe4d31513fa0522da17848a2361240161230d23ae12f2d60193f605e09202d0950ee3f80332d80893b02110990af3f30552d31834872d504c00304b10704f0021270dc05100c1290dd12b012,
0x10390001752001fa1fc20215b08614b2c71490d51471923db14f3d50630701591515eb14d04f5ea00b3000684d407815308a24e0213240360002dd0932fc3022fe14e60f5ec2f522809e07503722335722135621f2f43d84442274852251ce5ea00b65702922b0a40002dd30160f1515eb46329216622424a,
0x11505ed5ea1052fe60f5ec14f5e42ff0fe3032882fd0cd4d31514d72ec4d111909202d0950ee3fa0523fe0c83f80332da1782de2e72d80892dc14e04c00304b1073b02110990af3f30552d318348e45d48c3b748a2361fe07404f00220505363300705100c12b01224e02132309232717f32106a09702e31b,
0x12b22d64ab4ae27728b01a3ce0ec00911b5eb04f00014d2f607525054b2da33624c20e3fa3d83230920001754d20994ad2f522809e0750372271a922535822335722135621f2f43d844465702922b0a40002dd30115101e08614b2c71490d51471923db14f3d506307015915308a00014e2fe0932fc30214c,
0x10ed3dd0693d506307004706f0344ab4ae2fa0764ce3503f70192d70774870615eb04f2fd0cd4d12ea3051f84d929822529a0752502f70eb4cb2e907304824e02131e03065702931b0393290b732106a0001752032fe14d09504b2b25ee09e2270d922907121f2f12212f22232f322b0a465702900014d224,
0x105a1b727b1b533744928b4413420022a43701bb3681ba0da3f329322e2990c72972c82910bc3d70ed3dd0693db14f3d50630070351b904e2fd0cd4d12ea3032884d74813051f84d92981b30495eb04f24e0213290b732717f32106a0002fe14d0950080715ef22e2925e828e0e62990c72910bc3d23d33d7,
0x13fd00e2dd07248d08e21f2f12212f22232f322529a0752502f70eb4cb2e922b0a424e02132403665702931b03900017520314d09506f04b2b83f508b10211d38a10038e2df0001061042b72b30273f405a1b727b1b533744928b4413420022a43701bb3681ba0070351b904e0005ea1b22922902980db4af,
0x152d1012700ff2be4652de38d1022b50c948914c3b03011df01760f0280001752032d804b12602c0292913020161291261251251231ea12d00663300712b0120001751262913b03010130ff0961010bb1031bc3910b538b0a938f2e00001061042b72b32b902d2a509e2270fd2290674b00463000684d4352,
0x110211d3910b538e14a0001061042b62b902d36501310308b0ff07510109f38a1003901ff0001061042b32b90275f102c0032dc0051fa36b26d36826c0dc0240db5f00070350e10040df09b0005ea00829029336402c0032dc0051fa36b2283681ba0000060082902930db5f00321db4a21dd27e1d92311d7,
0x12995f24af1b30490da3f30091842973a229912829322b2913011280161270e41251251231ea3b905d3b72933b31183b108904c0032e10262df0c82db0522d903312b01205100c0e100404f00212d00663300960f00b3f90ee3fb2443ff3d94012453290b732717f32309232106a0005ea09504a17506c0b3,
0x117e24e02167b08031b03932309232106a31d0f23290b70005ea0951742900085f327b1b605a44928b1b515337039a0023630dc0240db4af0e10041b904e1b30490df09b2933640005ea29000829818535512a01620207412912820116e12d00620505312322c12532a1ff1160006321263b80504901fa1fc,
0x12d30883af0e33ab0c509702e31e03031b03900009404b1751273030131032741012bf0ff2fd39517710500f02602502d01c0291c82af05b2bd0a21721611710d746c09329818538705428b01a02b0231070001df01760f00b40124516b4473f534e16d44a3f90ee16f44b3fb2441772f60990af3f30db179,
0x131b03931d0f20001740991702f83f60161250a012910f1230d23b40ad3ae0562dc00e2d60193fc0903f605e09202d0990af3f30552d30883ab30412730312b01232403631e03009702e31b03900012c28a28e09404b1752120de12922a00012c28a12a1263ab30402d09305e0990af3f70193f30552d7056,
0x11ff3541fd3e01fb3df20505300063205012b0945f40515661270c53aa08800004b63228a2d310835520207412a3042011f41ff27f1fd2d31fb33a3aa08848228e12d00620505300004b63228a1260502d35f45412b051d24a2f817216117751e4cd4693f448016b0d616d0f816f0f93f20af17917e24e021,
0x137112b0da4ac0005ea28f2950052981b01d70df4340000e036304102d09524409305e3fa44b3f744909702e32309231e03000009816f25202d0930900950ee3fd3a93f844a09702e32403632106a00009816d2a602d09305e09534e3f74483f444709702e31e03031d0f200009816b251074203355201248,
0x10ff2be00010610410238c0e04431500863d41a614f3e314929c14d24a14b2491472f715308a0002d821e2202222262fc2240754b026c0dc0243691fa0db2a400402c00304228e1683f605e09202d0955f32933640df09b0090313630410e10045eb03800717131e03009702e00028a17409817129011e1bb,
0x124e02100028a1741d71720981d902d0930900950db3fd0703f205b0990f109702e32403631b0390002af02d2b817336627e2901851dc0322990931db5c346d2fd02b0231df0170090313630410e100402d01c38705410700060f00b5eb0380071711d923100028a2ae1d60981730274640ff5f5013101270,
0x10231df0170271fc38705410700060f00b5eb03800717100028a1022af02c5f64a12981b01dd1f100402c2940b428e1680032a13fc0903f605e09202d0950ee3f811429011e17016116f25216d2a616b2511772f60090313630410e10045eb0380071714632d032403631e03009702e32106a17917e67b080,
0x12511772f609702e32106a31e03017917e67b08024e02100017417228e29109821302d09305e0950db3f703f3f205b0990f109702e31e03031b0390002af02d2b21734b10321dd3381db27c1d91c11d72cf1df01760f00b5eb03800717100028a45f2a70321dd3381db27c1d91c145e1470280251d70b802b,
0x11411230e53af1c93b50b604c00304b0883ab0de1291312dd1692d71c02d205505100c04f00212d0063f20af3f73d73fd2eb32403631e03031b03900063212a2011260991755f701612549a12335c12d00663300900060e12612a20212810525302d0950ee09305e3f81143f716817016116f25216d2a616b,
0x12d64aa0e92d53cc2d623d05000304d5f83b40e53af0d23ac19104f00263300907304800060e12a2ae17224a2f72f92fa30007422904a3aa1235f923520209a4821a114f11222745e2d20cb3ce1a24a61ca06e04707117b4b00ea2dc0b607304800060e12a2ae17224a2f73000742293aa3b504d5f8016125,
0x14a61ca06e0470711a44aa0e92d61c904c0030513673ae1411240161235f93ab0de04f00212d00663300907304800060e12a2ae17224a2f72f92fa2fd30007422912604a1285fa04706f1a507117b4ad19c4b00ea2d92e52dc2413b01253b50a00730480002fd30007422912505136704706f2940711a44a9,
0x11020e010543938a10138d1fe0001062b22912b502d25426c0dc0243691fa0db2a42933640e10040df09b00402c0070350005ea0080022900811852991282911263b93d13b12e52e02872d819c4b434d4ac1a55eb0270091340002fd30522912905106f36823520209a4821a114f11222745e2d20cb3ce1a2,
0x10213290b732106a22b0a465702932403631e03000014f12904d0930741715fb5f102602510500f02b02310700000060e2b32b902802c06d1231043653910b50001062952b92b602d2a80240df26e0db1620dd1b936d17336719e0000e028f2950090820470713d306f0340730480003d24aa0742fb25508b,
0x102f3d202b3051f84b408706e24f2fd0cd4d92972e005d2d80894d11194000d73b812846c0933b01263f81142981b029008100402c0090820030422940b428e1681070001df01760f11a0070350e10045eb0273f605e3fc0902fa0764ce07f3000684d407822809e22713322115421f1a822513222315524e,
0x11b10eb2f60c24cb1503000682fa0763f203e4d40784ce07f2d20aa09202d04c00309506c04b0774870614820a304f00263300960f11a05100c24e02131b03932403631e03009702e00014f3862af2b20280981755ea2d72034b22a51051232b62a83910b502c06d0291c82bd1672b80bd2b207c3dd0bf3d8,
0x121f1a822513222315507509122b0a465702900014f02d2b25ea0981751054b31312000741280161fd3b61250a048c0723b40ad12d00620505305100c12b0121ff10700063217504b1fa2021221262dd2563504cf07609402d2fb25509305e4ab0713f701931e03024e02109702e0000742293d20981752d6,
0x116e17017616a16c1721740b108615308a00014614a14815014e14c02a02d09702e00009809209400504707304800007406e0700112fe2011311fd1d01fb1cf1282531271ab2034b22ae01c38705428b01a00905710700063300960f11a02914838a10105100c12b0122d61b13d307c22809e227133221154,
0x14d50010fe24e0210004d22ff04a54c24e0210002fe4d34b50cd24e0210004d02fd02054924e0210002fc4d14b407624e0210002fa4cf0081f724e0210004cc2f904046924e0210002f84cd5fc0eb24e0210004ca2f701f53f24e0210002f64cb36909e22b0a400022222421e22022622805f16117917e000,
0x10954cd0b934e31d0f20000953f518629631d0f20000933f54cd1090af31b0390003f20990432e931b0390000954cb05c0db31b0390000953f306e15031b0390000933f34cb0591f824e0210004d830501b55324e0210003044d936b28824e0210004d63030c354f24e0210004d430136a06824e021000300,
0x10953fb2571513230920000933fb4d307957532106a0003f80990ba2ea32106a0000954d10600ee32106a0000953f906411932106a0000933f94d10833d731e0300003f709901d35031e0300003f64ce0950b207f31e0300004ce09300d05e31e0300003f609301448031d0f20003f409936c34f31d0f2000,
0x10934014d903a57632717f0003fe0995fd48132717f0000954d72a93d932717f0000953ff1b22ec32717f0000933ff4d71382eb3240360003fd0990663523240360003fc0954d40650783240360004d409300a0903240360003fc0930103d83230920003fa0991873513230920000954d3137244323092000,
0x121f14f30529a65702900007414d2253702f365702900022314d36f2f265702900022114d36e2f165702900021f14d60059c65702900007422314b36d59b65702900022114b5ff5996570290000742211495fe5773290b700040009911f2983290b70000954d90952453290b70000954010452973290b7000,
0x10002491733712f56570290000742291510f31a965702900022715110a3586570290002251512143576570290002231512aa3566570290002211513f72f465702900021f15130613365702900014f0742271db13265702900022514f1b315565702900022314f1da15465702900022114f1881a8657029000,
0x114f3d20745ea0983b104a6010161252f01291d012d00605100c12b0120006321751261221fd1dc2f624e02167b0800000981772ab49067b08000024d1770f448f67b08000024b17730729b67b08000024b1751893e167b0800002491752585a267b0800002471753f95a167b0800002451753f85a067b080,
0x101612913120015b1fd1dc12311c2ae01c1000133870221054b310700004f00212d00663300960f2ed02b34505100c12b0123d307c0750910ff07510308b38a1010002b21751261fa20214f02d5ea09860224f2fd02006f02b4d10832fa0083f80334ce00d2d808909200504c00309506c05100c00004e175,
0x107509138702212b0121000131054b310308b0ff07538a10110700060f2ed02b3450002b217514f02d5ea0981266035be1fc15b2d83352d71c02d20552015f73f80ba3f701d3f204312b0120006321751261fa2020993fa3603000012f701f4d40654cb05c0940050930103fd00e2dd25604a6013b0125124,
0x106c04b0563b63a13af0e31266032d61b104f00263300960f2ed02b34505100c3d307c22805f2271db07509122118821f3052251b32231da0002b217514f02d5ea0983fb0161291cf1253531fa60212d00663300912311c2034b22ae01c0291482d61b13d307c22805f2271db22118821f3052251b32231da,
0x100c12b0120ff07510308b38a1010002b217502d09960401310532710109f29512739012d1280162b91441230e512514148d14e3b50b63af1c910700012d00663300900060e12a02d0fe1022d62dc12620304d4b647f0700113030c306f02b4d71382fa0084b22863fe0c84ce00d2de29309200504c003095,
0x12f82fc2fe3042912af14e07414c0712ac36007509100002d2dc2f63012af14f1dd2542902c02b42811280de3b023e48823f3aa08804a00304d4b62023fa1272fc1fb4a01ff1832dd1692d83352d71c02d42ca2d20553fd0663f80ba3f701d3f436c3f204310700004f00212d00663300960f2ed02b345051,
0x114c14814e1503d808415729243a2952a838e14a2b72852b80fd22605f2254664b334c4af1a722336d3da2c73d616521f04d0090571075961dc49160f00b5eb04c2210cc00002d07410506f4b12282fe30229714b60505f2290f32253bb22133c2232842270d81501ad4ad2094af1304a707e21f04d0002f6,
0x13f61c005100c04f00263300702c00f60f0280001751262031291050743d52292d74b712c38d2712b50c929130148914d3b108902c00f60f0280001751262031052d804d3fc15b2011311fb1cf1fd1dc12825312335c1271ab63300960f00b5eb04c05100c12b0120001051752020d002a14b196147195000,
0x101d00017520302d04d09930800304d4b604b0882dd1692d20553fd0663f20430981b12d74b722829e3d419205100c12b01204f0026330070ff1aa1d73dd1035a81db3de02c00f60f0280001751262031291053aa3d20741501476060f738b0a928e10f2b20613ae05648607704a00304d3fc2d91af09901d,
0x10012fa0084cb0594d400a4ce00d0920053d51af09930822314522112a4a607d3f203e2d83fc2d20aa04c00309506c05100c04f0026330074820a30291472ae01c38705410700045f2a728b01a00905702c00f60f0285eb04c21f04d1510f300017512620310507422904a25914b4860fb2d71c02b26043f7,
0x11230d23b114c3ae0562d90332d61b13f90643d30e60942124880c928f0422b412c00208138d2712910bc12b01212d0060990433f30552d310804a25928b01a00905702c00f60f0285eb04c6330070001751262031050742293d414d4b80810030422910bc28e0cf14c1ae06e01107107e14f0c22f701f300,
0x105c2f90404cd0b92fd0204d10602ff04a4d313730501b4d909500017502d2af07422914c0952912dc30910f3ae0561280162d61b11251251231ea3d30a63b114c14a02a4880c914f19312b01212d0066330071510f31471921490d500017512620307422904b0983d414c2d828e2b560701612512512910f,
0x130929027138c12c2b56072d50e73f518609421212b01212d0060070351b904e1b30492ae01c3870541070000990433f30552d310804a25928b01a00905702c00f60f0285eb04c63300714d4b80001751262031050742293d42d828e6080110712ac06f04614f1dd3000014d40654b10673fd00e2f701f4cb,
0x114a02a2d707714f3fb4870611510f30990433f30552d310828b01a00905702c00f60f0285eb04c63300700017520310507422904b14614814c2b24b91c628c32643d3ab38823b1b405a2b12d41b71f048534a4401f93ac19100202c12201600509c1291112951233910b52b808e1250a048c0723b40ad2dc,
0x13d43720990433f30552d310804a25928b01a00905702c00f60f0285eb04c63300700017512620310507422914c1461486090333f90642d860809421228f0f738b0a92b24b914d4b81490d514719212d00663300728b01a00905702c00f60f0285eb04c04a2590001751262031050742293d43720a63d21b1,
0x100663300702c00f60f02804a2593d43720001751262031050742293d80954ba0084ce0b22fb0344ab0713f701906e0112d74b70712061280162f701f1251251231ea4cb05c3b114c0942124880c928f0f73ce1642b40c638b0a914e02a2b24b912b01212d0062ae01c3870541070001510f314b2c52d91af,
0x10f709200528e21212d0060990433f30552d310828b01a00905702c00f60f0285eb04c63300700017520310504b09425a0082fb0344ce0b24ab0713f70192d70563af0d21220161291112951233910b52b808e1250a048c0723b40ad2dc00e3fc0654d500130102f06e0110710632fd0204d106012b01212d,
0x10a03b01251240161230d23ae0562d61b11296063d30d31466093ab30412b01212d0062ae01c3870541070001510f32d91af3d43720990433f30552d310828b01a00905702c00f60f0285eb04c6330071490973d84ba09425a04a25900017512620310507422914c60a0774870612d60192b30a93f601438a,
0x112b01212d00663300700905702c00f60f0282ff04a4d313709425a21f04d2292ad00017520310504b12607414d3730b53901232b83f529422f14c60a06e0110710632fd0203d84ba4d106009425a3d437204a25902c00f60f0280001751262031050742292ad27138c12c2913092b50c92dd0ad48914c3b5,
0x109425a00017520310504b1260743d80031b560b05a1b75261b53ab0001b81b243d25b0a03b40ad1240162dc00e1230d23fc0653ae0564d50012d601930102f3f60b23d922f4cf0082951232fb02b3910b53d30e612949b2b83f528f0f715110a06e01138b0a922605f0715ef2b25ee22537022336f22136e,
0x10dd1534453ae44033712b01212d0066330070e10040df09b2ae01c38705428b01a1070002f701f4cb05c2f90404cd0b92fd0204d10602ff04a4d31372df0c83ff1b230501b4d909514d3731231913ad34a4842d42b023b38932628d1c643d25b1b30490090571b904e5eb04c02c00f60f0282d50e73f5186,
0x11882272a214e0841492fa15132e2252d72230623d202b4aa03421f04d14719514b19600063207422814c3d828e1292d62fb06f60c1113b40ad1280162dc00e1252753fc0653b72924d500148e23730102f2ba2e106e01139339c0712ac14f0a129728a2903422b812d36f10d3681ba3913270da0242953c6,
0x12b023b38932628d1c628f04212b01212d0066330072ae01c38705428b01a10700043d25b1b304900905702c00f60f0281b904e5eb04c2f701f4cb05c2d50e73f51862d90333f90642fd0204d10602ff04a4d313730501b4d909509425a21f04d2292ad14d37300017520310504b1260743d800360d05f221,
0x12ff04a4d313730501b4d909509425a14d37300017520310504b1260743d860e05f2252d922328422133c2270d84b517c4af1304ad2094a707e07001106f60c2fa0084ce0b23f70192d70563af10f1280161251253b114c4880c92b412c29818538d2712911f94411f01b605a1b560b1231913ad34a4842d4,
0x11513a314932b14b19614719514d2503ce0ec3d90370002d22f630114e0751de0110712ac06f02f14f1dd3000014d40653fd00e2dd07248d08e2b90b539012329409c00402c29008100360d0070352ae01c38705428b01a0090575eb04c10700002c00f60f0282f701f4cb05c2f90404cd0b92fd0204d1060,
0x14791fd2f03ad43b04f0020006320502d62d512521500304d1c90511d33ae14100004e2d604a1fc12537401a28a2c90095ab5eb0993f204300009917118a1143f90831700b109200516f25216d2a616b2511772ab0950600002911724d11740981b405f22907d2270d80002af21e2202222242d34a62ae02a,
0x11442012821fd4591ff3b548d2404843cb48823f04a00304d0b61fb2ef3b40e512201612730a12521504f00212d00620505312b0940006322952b90502d92dc2d61282d560f00304d0b604b4793b41103ad43c00004e0502dc2d512730a00304d0b604b3cd3b40e53b351500004e0502dc2db1232af37404b,
0x10131010bb1030b30ff09638b1483910ce0280250274aa10500f02d25402b02310700060f00b0005ea2952b828f2910dd2b52b23fe0b116d29d17520e0980051770be17152209301016f52116b5202453c14d436a00030124c2950941723fc3fd0100923eb3fd0702493710000754d52b84cd173610074203,
0x109b0090823ae16328d33428e1683f51090032a13f60141700b109200516f25216b2511772ab17500e09906616d3a93fc3fd1736100950b90070350e10045eb02724d2da4d436a30034b3d93a40740f322805f22710a2213f721f3062252142232aa2941112b914448d24000015104b1292032dc3b54cd611,
0x121f04d0002b80743012d92202222243d52fc3ff00304b2e404d0b62d70d42dd01e15008414f08d14d2c414908c3d90373d301800004e3b505028f3af2fb3012b34870756120d43d30182d62e42fa0084860fb4ce00d2b23fe2b428148823f0dc0242d84b00db1b82fd0203652db4d11b400402c2900810df,
0x107712730348c07263300900029109460e2951752d82d72dd04b6142a52b62a802c37610700000029160e2951752d804b1262031042b92b361330202806d00029160e1752d804b1262032b92b302c3760830920053f811409918a0950600002914d117137505f22919d2270fd4ad2084b004606e011071063,
0x13ae1b71f04443c64401f90001b82951b22910036162a52b636502c61510700000029160e2b42b32b91043771821dd27e1d92311020e04652de38d10202806d10700000029160e2b42b32b910402c6152a52b62a80002b31062b910429502d15c6132b808e2b206110525a2022561230d21fb45b3ae056486,
0x12ae2252d922346822146721f53e4a707e4b517c07015914d30b30501b2ff04a4d903a4d30794000263fa0522e005d2da1183b82763b20e42f701f4cb0593f203e15101e3000014d400a2dc00e3fc0100002af29917504d2d309314e06e1276170110710690752503dc0c70002992f606e30414d30b05a1b5,
0x10045eb03800747000028e29100930c43a38e14a1043650001062b62b929202d37805a1b73ad1b55284433c443f5551b904e5eb03800747000028e1b22920056181db22605f0750ae2290fc3d70ed4af13021f3052211882231da2251b30002fe2db14f07140002a14944614744500014c15014e14a3dc1df,
0x112d00663300715101e2dc00e3fc0103000014d400a00009317507104d10620314e02d10210461905f22537022136e21f04d00007422822622214d2160131012bf10308b0ff07539517738a10002602510500f02b0231070000291c800060e2b346d2bc02c3790240dd26c0df1900db1213693c33661460e1,
0x114e2af2912fc61a02a14729e1492fa12801612727612532a12322c3b905d2e102640103a4d801b3040693dc1df14d21614b1652232842270d822907d0750ec3d70ed4af1304a707e3cf2062ff04a2f701f4d30794cb0593fa0523f203e2da1782d20aa48a1c44820a32b614a2ae01c38f11d38702212b012,
0x130406930214f2fe0ed2f71a322336d2215ff3dc1be3da2c73d61653cf22d22907d21f04d0002d34a607115007414b61b01612322c1252751270e43b905d3b72933b311800012a12c1282da2de2e004d37a36d2222ae14a02a2253bb22133c1490d51471924ad2093d506321f04d00014c2d34a6150071074,
0x11252f912929e1273e612d00604f00209920e12b01205100c6330070950950002d32281501474d924c17561c0de1273033aa08804a00304d37a2e10262df0c82db05240103a3ff1383fb0790920051292fb12d00604f00209920e12b01205100c63300717413509513724d2394d801b4d60c34d204a4cb369,
0x13fc3fd0981b429411729019f00603817320c5ea00b60e00963215617561c24d2394d00204cb3690950952fc0632f71a34d801b3d41923cf1ed30406914602a3dc1df14b61b07503730017a3d808422907d00014c2d34a607114e15014830d00304d05d2e102604b0883b822c40103a3ab0de122016092005,
0x10f816f0f93f204300017409960f1b518114802a1471ac3013fd0950950753d64d801b3dc1df00015014a24c14e17214c2953fc2f72fa3054bb0b116f25216d2a616b2511772ab17320c1710995ea00b00017460f0980440b11770a716f0f916d0f816b0d617320c1710995ea00b00017460f2f63f361d066,
0x12413b53a00500940006322b82dc12b4bc0883ab0de04a5fa00012c2f960e17224a0742f72fa2fd3002291282d32ae12612a30e0f315002a22813514b1d51471ac2231d422118014918121f04d3010be2fb0a807510624d0f41760b114d04f2f661d17320c14f11a5ea00b3f701d3fd06617118a16b0d616d,
0x12b52b22b85eb4bd2ef05123d1fa30f3af0d212201612540104f00212d0060006320743002292fd12612a12804a2dc2d64022f00513671fc37404f0020006320743002292fd04a2d612540100304d0b60511d23b40e500004e04a2dc1fa12330f5bf1fb2471fe2fc1fd17d04f0020006322d32dc2d612710b,
0x129125439512e02c1395eb4bd10700000060e2af2b52bd2b22b84030131010bb1030b30ff09638b1483910ce0280250271fc38702210500f02b02310700000060e2af2b22b802c1390131010bb1030b30ff09638b1483910ce0280250271fc02d25438702229019f10504c00603802b02310700000060e2af,
0x109f10505738955e38f2e039012d0001060092b72b82b102d4be47546133938926f1dc0321000131d91c11db1f31d72321030b30ff09645e1474691763910ce0280250273f43870222b213910500f02b0231070001df01700060e2af2b72b82b128c02c61e18529939d0090571040131032741012bf0ff273,
0x14950e10040000da1040ff1dc5ea1e03b04663c92932dd1dc03238f11d36a2bc1d91c11db1f31d72321030b30de02445e1474691763910ce0db1b80280253653410273f438702228c61e2b213910500f02d4be0e100402b0231070001df01760f00b0005ea0090dc2af2b72b82b14bf0130ff1221031bc101,
0x10594d71384d400a3fc0104ce00d09200509506e3fa0523fe0c83f203e1740b116f25216d2a616b2511772ab09961f14d04f1710991733660290ce39012d2d20aa4820a32ae01c38702210700060f02810504c00002d5eb2032b804d2db2df2f86203f617530800020302d17004d2f809961f0240dd3e40df,
0x13000012dc00e2fa0084d30794cb0594d400a3fc0104ce00d0920050993083fa0523f203e14d04f2da17848a1c42b614a38f11d2d20aa4820a32ae01c38702210700060f02810504c00002d5eb20302810204d09417540435e07015914f0c215101e2ff04a2f701f3030c33000012dc00e2fa0084d30794cb,
0x109f39012d10700060f02800002d5eb2032b82b004d6211cb06e0113d12790711a414e02a4aa0e91510f322813514b1d51471ac2231d422118014918121f04d00014c2b02d72f917424c2f72fa3000744c00b116f25216d2a616b2511772ab00017017217409803b61907015914f0c215101e2ff04a2f701f,
0x10be2fb0a82f60a724d0f41760b116b0d616d29d16f35a3fd0663f701d3f204309803b1754040950b92471702455404cc0402f86202de2e72d614b2da17814d04f1710991733662ae01c3870220290ce48a1c42b614a38f11d4860fb2b210138b07548e2372ba2e13932720fe01310343838823b10504c101,
0x110624d0f41760b116f0f916d0f816b0d63fd0663fa1873f80ba3f701d3f204309803b14d04f1710991733662ae01c38702210504c10109f39012d00002d5eb1062b81743101cd0700113d208d06f1792b21013d50c638b0752b51fe0fe01338c0e000002d1041061000742fa2fd14f1024051060744c0301,
0x10060386330092ae01c38702210504c0930103fd00e2dd07248d08e17431010700060f02800002d5eb2032b804b10362201106f2950711cd3d71ee3d208d2b72e02b210138e1bc38b08b10240514e02a1510f322813514b1d51471ac2231d422118014918121f04d3010be2fe1ef2fc0e82fb0a82f60a7075,
0x11490974b00463d802f06e0110712ac22930921f04d1263010751de3b114c14f1dd30000130501b2ff04a2fd0202d90332f90402f701f2d303e4d40654d90954d31374d10603f90644cd0b94cb05c3f306e0940050991873fb3362db56948b5374880c92b72e02b412c38e1bc38d10e14d04f2251ce29019f,
0x12ba2e148928148a1c43932722b51fe2b614a0fe01338c0e038f11d1036220930103fd00e2dd07212902714d04f2251ce29019f00603812d0066330092ae01c38702210504c48d08e10109f39012d12b01217431010700060f02800002d5eb2032b804b62336d14a02a22205f1473e62270fd2210cc1513a4,
0x13f70192270fd2210cc2d70564b00463af0d206e0111220160712ac22930921f04d1252751270e40751de3b72923b32e614f1dd30000130501b2df0c82ff04a2db0522fd0202f90402f701f2d303e4d40654d90953ff1b24d31373fb2574d10604cd0b94cb05c3f306e0940050990ba3f933548e2372d923f,
0x10104ce00d39427438d10e3f40e70920051024042d456709506e4842d43f203e0993082b06212d20aa04c00304b62305100c1743100290ce39012d14d04f2980ff00603804f0026330091fb33a1fd2d34820a32ae01c38702210700060f02810504c00002d5eb2032b84060342fa0084ab0624ce0b222205f,
0x104c14d04f17109929411700603814f09100002d5eb07509809362408414908c3d90373d30180740110711ad30501b4d903a4000262fd0202e005d4d10833b85f23f803312761706f0b02d814d14f0c215101e49116f4880c92f701f2f90403000012dc00e2fa0082bd12e2b412c4cb0594cd1094d400a3fc,
0x12f701f4cb05c3f306e09400509362414d04f14f09100002d5eb07509862502238601c1070002af05b60f04417203b10504c17109900002d5eb0983f21744c12a52b62a81070002b203f2b807060f04417203b17500e2dd01e15008414908c3d90373d30183000012fa0084d400a3fc0104ce00d3f6014105,
0x100012809917509d0161232af12521512710b12d00604f0022dd1692da3362d71c02d42ca2d205512b01205100c6330071740b116f0f916d0f816b0d61771061730f13fd0663fa1873f701d3f436c3f204309862512902717109900002d5eb07525c3a32d303e15002a14b22d1744c114932b1471ed3ce0ec,
0x117509d16f0f916d0f816b0d61730f140011f3fd0663f80ba3f701d3f204310504c12902714d04f17109929019f29411700603821f04d07525c00002d5eb0992170161232af12521512710b12d00604f0022dd1692da3362d71c02d42ca2d205512b01205100c6330073f20433f436c3f701d3fa1873fd066,
0x102d5eb0931734c215c2b24b12b83102ae3331070003f24c160f04417203b10504c17109929411700603809921700002d5eb17421801107117a06f1793d80a13d50c614e4bb2b52541510f32b315c2281352b831014b1d52231d422118010700030416a3010be2fc0e82fb0a82f60a724d0f460f1b51760b1,
0x103807525c24b18905100c12b01204f00212d0066330072d20552fa0084ce00d2f701f4cb05915101e3000014d400a2dc00e3fc0101742181734c209200509506e09921760f4832ae01c38702210504c00002d5eb3f31062b962615c1070002b80702b203f60f20c10504c2941170060383f60143fc010000,
0x112b0122d20552fa0084ce00d2f701f4cb05915101e3000014d400a2dc00e3fc0101742181734c209200509506e09921700002d5eb3f310662700304b08804d4043ab0de20209a12724b2270d814830d22907d4a707e07001106f0b014f0c20291481030b338a1013910b52b315c12902714d04f294117006,
0x12f701f3000012dc00e4cb0594d400a3fc0100920052d205509506e12902714d04f29019f00603807525c09921705100c12b01204f00212d00663300717421800002d5eb3f362807e4a60d807001122609a06f0b014f0c20290ce20340639012d2b96262ae01c38702260f48310504c14d04f07525c24b189,
0x120014c07417520214e4910936290741fb45b1fd3b64860771ff10748c0722050536330072d60193f60142dc00e3fc01000020017520209304b37b08904c0032d903304b0883f90833b03013ab0de4d002012724b2fc61a14830d22907d4a707e07001106f0b014f11a2ae01c60e00038750b10662715101e,
0x11172980ff00603821f04d07525c09921712b01212d0062050536330071ff10717421800002d5eb04b49062a01612727612532a12322c00012812a12c3b80731df14b1be3dd06930501b4d903a4000262e020404c00304b37b07001106f0b015101e3000012dc00e4d400a3fc01005100c04f002633007000,
0x10e72f701f4ce0b24d90954d31373fb2574d10604cd0b93f51864cb05c4842d40940052b023b09301438926f3f70191000132d70772ae01c1030b30ff09648706148a1c43870223910b52b315c2b62a810750f2b84063945642020742bd1d61fd1291fb1c510504c12902720120b14d04f2251ce29019f294,
0x162a10504c20120b2941170060380992173b807312d00663300712b01217421812902700002d5eb04b40705f2210cc2270d92230624b00464aa03406e0110712ac14f1dd3000014d40652293093fd00e2dd0ad3b50a01240161270e41231913b32e63ad34a2fa00830501b2ff04a2db0522fd0202f90402d5,
0x100205100c3b807312d00663300712b01212902717421800002d5eb14f62c02238601c1070002af0a360f02810504c4830aa04c00304b40704f00263300705100c2d303e3f362817421800002d5eb20362b0612b315c1070004860772b840660f0282d601920237b3f60140920050950454000262e0103490,
0x11291fb1c549162900014c07417509320220014e40815c2b80bd2b207c3d802f3d202b06e01107117c4b408722805f1070002271db2231da22118860f11a10504c2251ce29411700603821f04d07525c2fa0084ce00d3000014d400a30501b4d903a0920050950450992174000262e005d04c00304b40704f,
0x13012d92fc0742b814f40915b1fd5331fb53200020217520048837c2a52b636510700060f00b5eb01500002d1042b32b915d40814f62c20362b0920050950454000262e005d04c00304b4073b807312d00604f00212b01205100c63300717421809921707525c14d04f20120b12902700002d5eb01515b1fd,
0x11380fe01310111c3fe0c81030c11221dc2de2e71291d012717d48e45c1b904e10700012b0121050d02fa0084ce00d15101e3000014d400a2dc00e3fc0102fd0204d10833f80332d814d48837c04c00304b37b04f00263300960f00b5eb01505100c00002d2021750932000741fd62d02f3d90bd06e24f000,
0x10084ce00d15101e3000014d400a2dc00e3fc01000002d2021750932003110161232ef1291cf12724712535312d00605100c12b0120006321751fb10c14f3da2c807001114c40806f06b14f4092961fb2951730083db1b205a1b74941b549336f10d36c1620da1e02b90b53030c31dd4971d61aa3900964d7,
0x12d30070353630410e10040005ea2011fd62e20a3dd3322994a130501b14c0841dd4971d61aa4d903a14908c0fe01310111c4000263d90373d301814f0911030c11221dc2e020407462d1291d012717d4901291fc15b04c00304b37b10700004f00205100c12b0121050d01fb10c63300960f00b5eb0152fa,
0x128e1c348612f3af13a1250a03b420112913112b01212d00604c00304b07248d19a2dc00e3fc01004f00263300960f00b05100c2d60193f60142003115eb01500002d20217509329412662f0161270e31230d200012c12a1281243af13a02c00509c00304200903129528228e1c328b19948d3b64863b3483,
0x100534336c1620da1e02fd0202f90401dd1f14d10834cd1094632d03f80333f40e71d61aa0291022b51fe2d80892d42e30fe01338c0e010111c3b01ea3ac1911030c11220160070353630410e10043870221050d01070002fa0084ce00d15101e3000014d400a30501b4d903a4000262e005d3b8073003042,
0x100304b07248d19a2dc00e3fc01004f00263300960f00b5eb01505100c00002d1752af09320129412700963130d14924b07015922907d14d0df4a724e06f06b2fa0084ce00d3000014d400a0006320931502941272fe00928b2d32f614e6304a814f0c22f701f4cb0593f203e2d20aa48219928a03100802c,
0x10193f60142dc00e3fc01012913120031163300960f00b5eb01505100c00002d2021750932944c320506e0114a62ae0714003ce1640750912251b32231da22118821f30514e6302f701f4cb0593f203e2d20aa48219928a0313630410e100415101e3000014d400a2ff04a4d30793fa0522da1183b20e404c,
0x100002d20217509312740a15d2b84092b23fb0750915eb01509901d3f60143000014d400a2fd0204d10833f803300002d1751040932d914f4c402c00509c00963112662f00304228e1c348612f3af13a1250a03b420104c00304b07248d19a00703504f00212d00612b0122ae01c3870221050d01070002d6,
0x13fe0c83fa05228e1c32de2932da11848612f09506c04c00304b0563b63a13b20e43af0e33ab0c50e100404f0026330092453f82473f924925824b18905100c12b0122ae01c3870221050d010700060f00b5eb0152d60193f60142fa0084ce00d15101e3000014d400a2dc00e3fc01048c2822944c3200311,
0x100960f00b5eb01512b01200002d20217509304d14e0743f96320d94aa0342b315c06e0112b83ff0710632251f60753ea3d40bc22336f22136e4a60d814c5ed22609a14f4c42fd0204d108317305b3f80333f30552d814d2d31a14882804831f43030c32ff04a29008128b01a4d71384d3079009082003042,
0x10aa2990c72910bc2d303e14c2a23f305914b1be1490d51471924ca01f3dd0693d50632f607e07001106f3f14a60d822609a2fd02017351f4d10833630410e100424b1892ae01c3870222b51fe38c0e01030c112740a1050d010700030501b4d903a4000262e005d3b807312913120031105100c12d006633,
0x108414d11314908c3d90373d301807463214f4c43f80332d80891050d02fa0084ce00d15101e3000014d400a2dc00e3fc0102944c33b025d12740a12913120031105100c12b01212d00663300960f00b5eb01500002d20217509304d6330161251251231ea00012c12a1281263b025d03128b199008185483,
0x100424b18912b0122d303e17305b3f306e2ae01c3870221050d010700060f00b5eb0152f701f4cb05c2d90333f90642e102640104500002d20217504b0951236340d23ae05612225604a00304d63312740a2dc00e2d60193fc0103f601404f00205100c1fb10c63300960f00b5eb01500002d2021750934c5,
0x100b5eb0150934c51ff10700002d20217504b1264c601106f06b0714a715110a0751de22609a14f1dd3000014d40653fd00e2dd07248d19a29517329218436c1620081852fa0080da1e02912804ce0b21dd5b329916e20037c3f70190fe01349110348914c2d70561033e510111c3b822c3b01ea3af0d20e1,
0x110314f1dd1240163b025d1030c13b80733000011291314d40652000743fd00e1fd1dc2dd2561236342e10262ff04a2d90332f701f17305b2d303e4010454d31373f90644cb05c3f306e0940050993fa3630410e100412d00620505324b18905100c12b0122ae01c3870221050d01070001fb10c63300960f,
0x10221050d010700060f00b5eb0152f701f4cb05c2fa0084ce0b23f70192d70563af0e30943031264c600002d20217504b2dc63502a14b16514d2c21490973d71a73cf2053d802f06e0111472f928a03107107e2290cb0081854ae2854a60d815110a2912802b614a29916e0751de22609a48914c38f11d491,
0x102a14b0a63d202b3cf2050070353630410e10040005ea2f62fb29829514e1504a714814606f63601107107e06f06b4a60d815110a0751de22609a14f1dd3000012952824d406548d2403fd00e24b18912b0123b41102d30883ab0c52000741fd17d1fb10c1ff10720505363300917305b3f306e2ae01c387,
0x112b0122ae01c3870221050d01070001fb10c63300960f00b5eb01500002d20217504b63802a14b24914d25007401106f6361473e614924b07107e2290cb2231454a60d815110a22609a63300960f00b0005ea20224a12a2af1272d21722f62fb29829514e63702c0051b000304200903128e0e628b2c214c,
0x120217513b03406e0114ab07107120622805f3ce1642271db0750912251b32231da22118821f30514e63729419a48c0722dc63529916e2fa0084911034ce0b22e10262f701f17305b3f70194010454cb05c3f306e2000742d70562d30880943031fd17d3b82763af0e33ab0c51264c61ff10720505324b189,
0x14af33d4aa0e92281562fe1ef2fb0a807510624d0f41760b11730f117118a3fa1873f701d63300960f00b5eb01516b0d616d0f816f0f900002d1743f32d71502da0996392fc1ff0dd2dd1692d20551263fa12809d3fd0663f204309800509506c04b6380934c51fb10c04f00263300960f00b5eb01500002d,
0x107e22112a06f04622306221f19b4a607d4b10674aa0e922815614f1dd2f701f24d2da3000014cb0594d400a0920050996392ae01c3870222db3ce1510581051ab0500dc12b3542d610b1fe2fc10700004f00263300960f00b5eb01517513b3b20e409506e00002d2021272d33f32dc63a01106f3d50711a4,
0x105317513b3ab0c53ad43c3b11eb3b41101fb2471fd17d63300960f00b5eb01500002d20212704a2d33f34c720506e0113ce16407509114e24e07107e4a607d22815615101e24d2392f701f3000014cb0594d400a63300960f00b00801a5eb01500002d1742d33f32dd28b2af09363b25007401114c1ae071,
0x11d422118014918121f04d3010be2fe1ef2fc0e82fb0a82f60a707510624d0f41760b12f83f61730f117118a3fd0663fa1873f80ba3f701d09800509363b00801a2ae01c28a1f43870224821a12000741051ab04c0031ff0dc12b09405108f2dc63a09506e16f0f916d0f816b0d60e100410700004f002205,
0x15eb0150990433f34c700002d20212704a2d305063c4be2b90a12b61ee2b04c014e02a14d1662932dd36a2bc2d614b0de0244863b40dd26c0db1b828e30c3693c336534129053428c45a48856848447a2d819c2d42d63d947d3d62954ac1a54a829406e01107117b4b00ea1510f322813514b1d51471ac223,
0x12dd08f12b0f015105805063c0990433f34c70070353630410e100410700063300960f00b5eb01517513b3b11eb3b411000002d20212704a2d363d03b17305b1711972ae01c28a1f43870224821a12000741051ab04c0031ff0dc12b09410700004f00220505317513b3ab0c51fb2471fd17d63300960f00b,
0x100a2210cc00002d0931504b121e07022207563e21014f09107401107120922112a06f04622333e21f3bd3000012253be4ac19d4a607d4b10674d400a29409c22815609200500402c24d3c02fd0200950640030424d11b43f811428e21329011e00903128b19717003b17305b2ae01c3870221051ab2d8200,
0x14ce00d2981b029409c0920052d614b00402c24d3c02fd0200950642d814d4863b40030424d11b43f811448828028e21329011e17003b17305b0990430070356330092ae01c38702210700060f00b0090313630410e10045eb01500002d17404d1042012dd2df2e128a3f263f1ae14d30014f0913000014d4,
0x163300960f00b5eb01500002d20212704a4c815d2b80702b203f3fc0103f601417203b09200500002d1741040941700981e115c2b207c2b840914e0b014d0c73dd0bf3d202b06e01107563e22306207117c21f53c4aa0e94b40874b22864b00ea22815630501b15101e4d903a3000012fa0084000d74d400a,
0x12231d422118021f04d3010be2fb0a82f60a707510624d0f41760b11730f13fd0663f701d0981e11712c909506e16f0f916d0f816b0d63f263f28b1994830aa2e005d2de2932dc0b62000741051ab04c0031ff0dc12b0940510ab2d363d04f00220505317513b3ab0c53b41103b63a13b82761fb2471fd17d,
0x10be2fc0e82fb0a82f60a707510624d0f424b3071760b116f0f916d0f816b0d61730f117118a3fd0663f80ba3f701d3f204317513b2d923e3b11eb2ae01c3870221051ab12b0940510ab2d308804a4c83ab0c563300910700060f00b5eb01500002d20212709964001106f1ca07117b4a70cb4b00ea228135,
0x105363300960f00b5eb01517513b00002d20212737d08200801a2940b428e16828a2c93fc0103f60141701e109200509506e0e10045eb01500002d1741040983f325e0e010308b38d1fe38a1012b40c62b308d3d43d43d31cd07001114e09a06f1ca2270d84ad19c4a70cb2281352231d422118021f04d301,
0x10d749016e48c2824d400a4ce00d2981b029409c09200500402c0950640030423f811428e21300903129011e28b19717003b17305b3f325e0996402ae01c3870222000741051ab1ff0dc12b0940510ab2d70562d308804a4c81fd17d1fb2473b82763b41103af0e33ab0c50070353630410e1004107000205,
0x115d38b0a910700060f00b5eb01500002d1040fe2fc3012270742b340b15c2b25462b846a10700060f00b5eb01500002d1042954cf4d524b64108414d3003d903714929c14f09107401107117c06f0342213ba4b40874b00ea4ab07122815630501b15101e4d903a2e01032dc24030000124d3bf2fa008400,
0x140c1df14d0bc3dd0693d506314b0a60700113d225506f0344ab0d92b340b0752102251f622314522112a21f1f54a60d815110a22609a2ae01c38702210700060f00b5eb01500002d20212a10417228a2910fe2fc2fb30130424a14e6423bc4ad2092b412c07001138d10e06f0461020134b10fd1010bb2b9,
0x10db1b81b405a3652db1b73ad28d3344433c43f510929344c4cc0403fb0792f81cc4d204a3d02c32fe0ed2b023b3d619438926f2b614a07001110001338f11d06f02b10308b3d307c38a1010e10041b904e10700060f00b1b30490df09b5eb0152fa0084ce00d07509100002d1041710080fe00509314f2b2,
0x164224b64130501b4d903a3000012fa0084000d74d400a4ce00d2981b029409c09200500402c2fd0200950640030420ff1aa4d11b43f811428e2131d71d900903129011e28b19717003b17305b2ae01c3870220070353630410e100410700060f00b5eb01517513b00002d2020983f212a1046430240dd153,
0x10582ae01c0501313870542002fe28b01a1fd1d01fb1cf00905712825310464300703510700063300960f00b5eb01517513b12737d00002d2020983f212a6442553d307c07509100002d2b22fb4aa14f4c91933d50632b412c07001138d10e06f02f1020133d90bd1010bb2b915d38b0a92b240c07509114e,
0x121014f4c92214672253be06f04622333e21f3bd4ab0714b528730501b4b10672281562e13d14d903a2dd08f30000124d3bf2fa0083b81284000d73b41274d400a4ce00d2981b029409c0920052d70ac2b30a900402c2fd0200950643ae16338a0f70030424d11b43f811428e21329011e17003b17305b151,
0x10542002fe2f701f3000012fa00828b01a1fd1d01fb1cf4cb0594d400a4ce00d3f60140090571282531dc49109200510425e09506e3f264410700012d00617513b12737d12b21963300960f00b5eb01500002d20209840d5a905009400063220212b2191df14d0bc3dd0693d506314b0a60700113d2255075,
0x10f816b0d617513b17118a16f0f93f204309840d00002d2020514cb3d13b80732e02871293684b434d00012c12a2fd30522905106f4ca01107521007107e2251f622314522112a21f1f506f0cf4a607d28f0f722815638b0a914f0c224d2392b203f2d20ab15105817203b0295b90501311712c93ab304387,
0x110f29411100913412813a3ae23d3b42412d70e92dd0ea4ab1a43d31cd4b117b3d917a07001106f4ca12536710700012d00612b21963300960f00b5eb0152fc0e83f80ba30416a40011f1491811510f32281352231d43010be3fd0662211802fb0a83f701d2f60a724d0f421f04d0751061760b11730f116d,
0x116f0f93f204309840d17513b3ab0de12d0061030c12ae01c3870221052531290500514cb12b21963300912737d10700060f00b5eb01500002d2020716450742011311ff0dd1fd1d01fb1cf2050530006322020501290503d44ad19c3d50c62d92e52b52543b01262b308d29008114e08400304214d11328e,
0x137d17513b10700063300960f00b5eb01500002d20205109f39012d1004052b90a114e09a2270d84a70cb2d308804a4022d70e92dd0ea4ab1a44b117b3d917a24b3072fc0e83f80ba2281352231d43010be3fd0662211802fb0a83f701d2f60a724d0f421f04d0751061760b11730f116d0f816b0d617118a,
0x116d0f816b0d616f35a17118a3f204300024617217417609918b0240df5080dd39a0db1bb0000e037008509a22753b14f0c64ac1a53d417906e0110716452b51fe38c0e01030c11052531290500514cb2fc0e807510624b3071760b116f0f916d0f816b0d61730f117118a3f80ba3f204309840d12b219127,
0x11ac22118014918124d0f430416a3010be2fb0a82f60a717618b40011f3fd0663f701d3f204309840e29909828a0313630413700850e10045eb01521f04d24733f0950604d002014b2c53d41792232834ac1a500002d07406f2fd14e1041721740096461973f325e1701e100002d09410417428b09840e0b1,
0x10096465eb01524733f0950604d002000002d07406f2fd14e1041721746470f315002a22813514d2771471ac2211803ce1a21491813010be2fb0a82f60a73fd0663f701d3f20430982ab24d0f421f04d14b2c53d41792232834ac1a500007406f2fd14e17428a1774cc02a1510f314d3322281353dc243147,
0x100060f00b5eb01500002d12807406f2fd14e10464915d2b80fd2b20d922621614c0b022919c4b004615101e4aa0342d90333000012dc00e2fa0083f90834d400a3fc0104ce00d09200509909d0950604d00202232834ac1a500002d12807406f2fd14e10417564811e1701e12911b409918b1774cc28b01a,
0x144228e0cf29406b14c0b01510c44b00463d802f3000012fa0083f90834d400a4ce00d0920053d41790950604d00202232834ac1a52ae01c38705428b01a00905710700060f00b5eb01500002d07406f2fd14e1050984cd01e2dc3a40003013d91510c425e3f205b0990f11726471756482ae01c387022107,
0x13d629530416a2fe1ef17618b17509d1730f140011f3fa18710700060f00b5eb01500002d12806f24614f38c09964b4cc17618b17509d1730f10984cd28b01a0090571046495eb01524733f4d002000002d12807406f2fd14e64a19c2d90332282161741b42270fd1734b12b30a92b90b538a0f7390123290,
0x13f90834d400a3fc0104ce00d3f60141751af09200509964b2d819c38d1fe22805f2b40c62271db2251b322118814e64a22328309506024733f4ac1a53d41794d002010700060f00b5eb01521f04d00002d12807406f2fd25f18529939d2914390090571040e01031bc39512e38f2e02bc1bf2b61ee3dc243,
0x103b0070353630410e10045eb01500002d06f14f09817417240f0082fb02b4ce00d3d307c0920052b30a909506438a0f73f811428e21329011e28b01a0090575eb01517003b00002d06f14f09817417210564c0f710415c38b0a92940b428e1682b80bd2b207c17003b3d802f3d202b1731153000012fa008,
0x112812a07406f14f09817464d00304b0560513e23af0e300004e1fe2d704c12718c05b2ae01c3f325e38702210700060f00b5eb01500002d09817417310431202f3d90bd3000012b915d4d400a2b240c09200500402c0950640030423f811428e2130ff1aa29011e1d71d900903128b1973f325e10564c170,
0x13ab0de12718c04d0aa2d60712dc3602d30c24aa0342f701f3000012fa0084cb0594d400a4ce00d09200509506e1ff27f0291473f205b4820a32ae01c38705445f2a728b01a00905710431217240f10700004f00212d00663300960f00b5eb01520205122805f2271db2251b321f04d2211882231da00002d,
0x11a74d30790920054ae0fc3fa05209506c2da11804b05604c18c04f00263300960f00b3af0e33b20e40005ea06f2290981751fe1273d72d764f00e2dd0723fc06504a06c09400509300a4d500130102f3d90bd48d08e5eb01520205100002d06f14f0981752b864e0a012413a3b40ad3ae05604a0030510ab,
0x12b63782931571262ad00905729512310415d3910b52b864e1ff2d54860fb2b23fb17464d10700060f00b5eb01520205122805f2271db2251b321f04d2211882231da00002d12812a07406f14f09837e0b24cf0080940052fb0340930144ab0713f70192d764f00006f2290981751fe5ea1273d765004a2fe,
0x10022020513b807312d00663300960f00b5eb01522306200002d12812a21e1fa1fc1fe4ab22014d2244b42b265205700801a10425e28a2c95eb01500002d0981741713f36510b11770e816f0f916d29d16b35917509d1730f117118a3f80ba3f20432435472455484d14b400002d1282fc09937f6503d6194,
0x11aa2ae01c29011e1d71d938705400903128b1973f365117003b0070353630410e100410700004f0022020513b807312d00663300960f00b5eb01521f04d14f37e09937f2fd25f00002d12812a07406f1741726530161231d21251d305000312718c04d05d2e108704b07722805f2d64ae2270d948706104f,
0x105f48d08e22740b2b915d1050f738b0a92b26524b50bf3dc0c722537014c02a2210cc1510c414909714b0a61470d322306230501b4b00463d802f3d202b4aa0344d903a3000012fa0084000d74d400a4ce00d2981b029409c09200500402c1ff27f1fd2d31fb33a0950640030424820a33f811428e2130ff,
0x12221512600c415006b3d802f3000012fa0084d400a4ce00d09200529512309506e3910b53f205b2b83662ae01c38705428b01a00905710431217265310700060f00b5eb01514f37e09937f2fd25f00002d12812a07406f1744ce0161231d21251d305000312718c04d05d04b0722e10872dc0672d6071228,
0x136e1fb36823a36719e2974660080814b334c0030423030c32913bb28e2d74d72a922405f4ad2080940052215fe3da3a53d40d50930b014802a14d2160e100421f04d1470d314b0a63d202b1512602230624aa0340005ea07406f2fc09814e2fb22822631305f2290f322710a2252142213f721f04d000074,
0x114965404a06c5eb0152020511470d314b0a63d202b1512602230624aa03438b0a900002d07406f14e1752fb2282b30956550722dc00e48d08e3fc0652b915d4d500110560e30102f12724b3d909763300960f00b20205104a06c5eb01500002d07406f1751502282b30951496540240db10d0df2270dd1b9,
0x10622d60714aa03400002d07406f09814e1752fb2292b92b36562612b80fd29406b4b00463000014d400a0920050956552b20d922631310700060f00b5eb0151512602230624aa03400002d07406f2fc09814e1752fb2284cf0b539012310415c0002b902d1062b329526115d1050f72b83f528e0e614c02a,
0x10e314c0b04d400a3ae12f09200504c00309506c04b0770e100404f00212d00663300960f00b05100c3d202b1512602230622d60714aa0340005ea12812a07406f09814e1752fb22948641006c09400504b05609300a3af0e34d50011262ad30106b10415d29526110700060f00b5eb015202051151260223,
0x10954d001b3040bf4d903a3dc0c74b40874000262981b02e005d00402c04c00300908200304204b07228e0e62dc00e14c0b03fc0100070350e100404f00263300960f00b05100c0005ea3b906f14e1753d315022948c2950934110bc3d51af2900810090822d808900304229406b3b025d28e0e6300001127,
0x112a07406f41206b3000012954114d400a0920050954d048d08e2b96562b20614864102284cf1512602230623d202b4aa0342020513b807312d00663300960f00b5eb01514f37e09937f2fd25f1744ce00002d12812a07406f2fb6570013010464d40654b10673fd00e2dd07204a06c0005ea06f17522948c,
0x10a03b025d2b206112413a12718c4860773ae05604d37a2d60191ff1072e10263030c32df0c82ff04a2db0522d90333f60b204a06c4010454d72a93ff1b24d31373fb2573f906409400509300d4cf0082fb6571744ce14f37e09937f2fd25f10700004f00212d00663300960f00b5eb01520205100002d128,
0x118821f04d00007422814f07a2602232aa0000741510d111e28b40e1701e100002d0940982901741044d160514a02a1472f929639c14d3732290671510c41490971040134b00463d802f0ff27230000110310e3922e14d406538c12c2bb2373fd00e2b50c91010bb48f2922dd0ad48914c38b0a93b62753b5,
0x100009417402d4d10981044d218b1730f100017624617402d09941302640103a2e005d09200504c00309909d05100c00004e1283b90944d904a1753800833f80330920052d808909909d04c00317413505129124d54a00004e12821e2280944d12222203b13b24d304a2da65805f2271db2251b32231da221,
0x12f64163741fd2f004f0020006320502d604a12541500304b2e404d1c94860fb3ae16320205004f00200063228f0502d62b31292b000304d08904b0883b025d3ab0de04f00212d00612b0940006322d30501262d81286591392ae1122b308d2b90a102d0910000753d23d860e3cf14f4143751701e12904d1,
0x10091fd3b31ff27f00060e12a1284861261234831fa2b365a0e53b50b612201604c00312541504b0883ab0de1292b02b203f17203b12710b17500e12b0942d70d42dd01e05105815002a2d21de14f4143ce0ec14908c14719514b1963d903704f00212d0066330090000983f73fd3010753d260e14c28f170,
0x103800717100028a0982ae2b40272911732ba10265b3041270c500012c12a28a3ab41711e29111428b1973f306e3f90640000980951741712624980280251dc1e00271000db12138b07536614600801a0fe01328f3b428a1f45eb20b10111c1052531033e520007402d0512030fb02b023107000205053633,
0x138c0e01000131db23010308b0ff07546223c38a1001070001df01710500f00060e2b402c2911d62b302765c3772b80702b203f3f60143fc01000060e2b41042910931734183ca46a3b23922291da0321000131dd27e0ff5f51d923146547638c0e01d70b81df01710500f02d01c38705410700060f00b5eb,
0x118d05a1b74511b55291b904e1b30490090313630410e10045eb03800717100028a44665e1821dd27e1d92311020e04652de38d10210700010500f00060e2b429102c02965d0b31020e03910ce38d10202802502765c2b937702b02310700010500f00060e2b402c2911d62b34d327e1dc0324654761d9105,
0x14d52952992fb3042f82bd2b91282dc65f60f2d70d42d427a2d844305105815002a14932c14b2491472f73d30183d41a63d010414f3e314d24a0006322fc2952fb2f82b91282dc21e2222242260753815aa0740d115015600017463224c2284d402a14d0c714f16714b1be1494461474450002992bd1503dc,
0x12d11db1f30001de2951d61d846831405a1b55ad1b75ae0da1e00fe0131032991d80321dd2d11db1f31d723246934710109f1070001df0171b904e00060e5ea1b22950271042b83912630693dc18d0700111510d10753812274652253be06f04622333e21f3bd4b10672284d424d2da3000010006321742fc,
0x11510d109300a06e01107117a30136a63348404f56a3700850e10045eb0270000741484d43d92dc12917566009800801a29833228a2773700850e10040005ea3cf3dd14d41949b22621614c02a14f07a1510d100007422214806f63212920314614a22826401107147e06f0460000744b03d83013150321dd,
0x15422d42ca24c20e1743f64cd5fc3f436c17118a0000992f812009800801a2981ec28a1083b820204a00304d14e48c1442b80bd14e02a14d4193dc24314b1d53ce1a214732f30436b2f63693d62954d846c4ca2392fe4b52e03aa2d20554d24ad24c20e40011f3f20430980050950652020503fd00e05100c,
0x105005136804f00263300960f1b52471704cc04022807a0752073d01cb2f812000006f17409914f2dd2fd3052b82b31296613d24aa0e92fb0a82d614b17618b3d208d4860fb1732cb3f701d00006f24614f22920304d0991742b341a18b1771ef1732cc2ff2952b71943fa18700006f24614f0991743d64d5,
0x13f438702210500f02d25f1296612b24032bc1bf2b90a12b40c63dc2433d947d3d417930416a3010be2fc0e83f80ba3fd06640011f02b0231070001df01760f1b52b02792b61ee3d64d52471704cc0404b00ea22807a0752073d01cb2f812000006f17409914f2dd2af17766200304b07204d41a48d08e202,
0x117618b3cf1121733333f20432471704cc0402f812000006f17409914f2ae3821392b32cb2b92cd02d41317218b1776623f701d3fd06660f1b52471704cc0402f812000006f17409914f2dd2af41b13f36c1720dc4bf00801a5eb0ef1dc03229531428a2a71db27c1d91c11d72cf46917645e147028025027,
0x14bc04f00212d00663300960f1b52471704cc0402d42d64a82942dd41b2ae3822fb0a83f701d2b40c63d41792fc0e83f80ba2d20cb4a61ca2f60a73f20432da33d4ae3d52fe1ef3fa1872e02874b434d22807a0752073d01cb2f81202bc1bf3dc24330416a40011f00006f17409914f1772b84d60a72f71a2,
0x11704cc0402fc0e83f80ba2d20cb4a61ca2f60a73f20432e02874b434d30416a40011f22807a0752073d01cb2f812000006f17409914f1772b312966309800801a2981ec28a1083b820204a00337008504d41a0e10042020505eb0271280161252152d70e94ab3d21232af12730a3d208d0514ca2b240312b,
0x10a73f20432da33d4ae3d52fe1ef3fa18722807a0752073d01cb2f81202b84d600006f17409914f1772b36640161252151232af12b09404f00212d0060006322d52dc2db2d612612805041c09800801a2981ec28a1083b820204a00337008504d41a0e10042020500513685eb02704f00263300960f1b5247,
0x10280250271fc38702210500f02b0231070001df01700060e2af2b52bb2b202c4d75c63b33ce12536705041c02806d02d25f12966312710b2d70e94ab3d23d208d63300960f1b52d42d64a82942b61ee3d64d52471704cc0403010464b10672dd41b2ae3822fc0e83f80ba2fb0a83f701d2d20cb4a61ca2f6,
0x110700004f00263300960f1b522807a0752073d01cb2f81202dd41b2ae38200006f17409914f17766556239327246b52e0fe01329747210310e36e39938c55f0dc0244653af0df1900db12129130c36614600801a0e100428f1f15eb0ef1dc0321010bb28a2a71db27c1d91c11d72cf38b1484631fd45e147,
0x11764d81392b32cb2b92cd02d41317218b1776652ae3823f701d3fd06660f1b52471704cc0402f812000006f17409914f66600304b23e04d14e0513683b12c048c14412825f29125420205102c4d72b36642b84d62ba3a62b40c62d819c3da5723d41794ac1a530252430416a2fc0e83f80ba3fe5fd40011f,
0x160e2b42bc2b028e2b302c6674195eb04f14c02a3dc2431471ac3ce1a230416a3010be2f60a71764d814f6661510d107520714b32d14932c3d01cb2f812040011f3fd0663f204300006f17409915e1392b32cb2b92cd2ae33302d41317218b3f20433f701d3fd06660f1b52471704cc0402f8120000174099,
0x11d72d228e66746d3791070001df0170e100410500f02602502924c02b02300060e2b42bc2ba2b05ea02c2b326501a28a05400905738601c10431210700060f0442af05b17203b1712623f306e0001740980955ea02d21a16c1dc03246223c1db2341d92331d72d202602546d37902924c02b0231df017000,
0x10642bd0a24010452bb1983ff1b22b10fa3f51861510c414f0bd2b92cd17203b1712623d802f3000014d406509400509301009915e00006f1743fc5ea6681fb29745736f10d46b3ca0da0243922290dd1b90df22710001336719e36823a10308b0ff0750081851dc0322914d338a1002990931db2341d9233,
0x10a22b511517203b1712624010453f90643f518609400509301002b0231070001df01760f04409915e00006f1743fc3160b310265b39126329008128b01a1b304900908200304229406b28e0cf2fa0084ce0b23f703f2b326502602502924c10500f02d21a0e100402b02360f0442af05b3f306e2b51153f9,
0x101310109f0ff2fd3901ff02602510318202924c1d929f2bd0a22b51152b10fa4010453f90643f518602b02310700010500f1dd0ef46c0932980ff0060381df01700009860e02c1732b95eb0956690131032741012bf3951770ff2fd02602546c09302924c2980ff02d01510504c0060385ea6682b10fa2bd,
0x102f4b00464aa0343d202b2bc3793000012fa0082b203f4d400a4ce00d3f601409200509566946c0932980ff2251ce14d04f1290270060381df01712d00620505363300960f04409915e2b80703fc31600006f17402c1735eb66a1033b807304a00312b09404f00212d00604d2040006321284912e00500f5,
0x10161271101230e512b1241251413b508f3af0ac0500f512d0060006322b34912dd2d72e012818e0161271101230e512b1241251413b508f3af0ac0500f52e10874b50bf2d60712dc06730501b3dc18d22805f2272a24d903a1510c41490972210cc22306221f19b07501814b0a61470d34901d64000a23d8,
0x13f811500006f17309314f4ad2b566c16c4621a01dc1e038b0750001045ea2b302928e0da0ff66b1a046316c38b0751dc0321d70b81d93b10fe0131db3b210350e10122946b3493933481070001df01710500f00060e02c2b302928e2ba3170c330234c4d71383da3313fe19800006f17309314f4b32bb41d,
0x14b50bf0df09b1b30493dc18d4901d600909810700004f00220505363300910500f0070351b904e3700850e10042b203f3f601430501b4d903a4000a221f19b2230624aa0342fa0084ce00d2210cc4b00461510c43d802f3000014d400a00006f60e02c1735ea2bd09302929941e0202fc2084d10833d4193,
0x11dc18238b08b1d92311020e04652de38d1022b566c4ac19d2d82003b12c02911f94411f01b605a1b51530dc0240db10d36e28a2963293b63d02df2864b341d2ba31700202c00509c14e0cf29512728f1633b508f3af0ac05000304b1033b812812818e04d2042e10872d60712dc06722805f2252d9227238,
0x13af10f0511343aa14000004e28e2d700928b2d212938461600202c1b304900930c0070351b904e0005ea00428e29529141f16c4621a01dc1821d929938b08b00060e02c2b302928e10331816c4621a01dc18238b08b1d92311020e04652de38d10210700010500f00060e02c2b302928e2b438316c4621a0,
0x10412b203f3f601421f19b2230622210cc00512b3700850e10042252d72dc0674b00462d60714aa0342e10874b50bf3dc16730501b4d903a4000a222807a14e0cf1510c43d802f3000014d400a0750183d202b2fa0084ce00d00006f60e1041732b95ea2bd09302929828e2de1021dd66d05604a00304d28f,
0x107412b2192030ca1ff1161fd1291fb1c549118e1293842db0fc2d32ae4af1a74a72052ff04a2f701f4d30794cb0593d61943fa1433f205b3ce1642b61492ae17446645545e16b29218428a03100818529141f2941c246828d39109f1000130ff07538a1a046316c10700004f00212d006205053633009363,
0x12b203f3f601400006f60e02c1735ea2bd09302928e1dc00966f1d312401605000312718c04b07704d37a12311c4871c312b2482030ca1ff1161fd1292001d149118e04f00212d00663300900060e1042485ea2bd2b317028e14c2242dd2d72de2e01dc1012da12866e18c12601604d37a1255b512311c200,
0x10dc0240df1900db12129218429130c36614610700004f00263300910500f2493710e10041712ce29941e14d0e62252d72dc0674b00462d60714aa0342df2864b341d2ba3172e10874b50bf3dc16730501b4d903a4000a222807a14e0cf1510c43d802f3000014d400a0750183d202b2fa0084ce00d103318,
0x129941e02806d2b203f3f601400006f60e02c1732b95ea2bd09328e67005a1b727b1b552a44928b00202c1b30490070351b904e00512b3700850e10040005ea29800803c00304d11804b0563b222b3af10f05113412866e2db0fc4af1a72ff04a4d30793d61943fa1432b614946616d1000131da3610ff66b,
0x11fb1c549118e04f00212d00620505363300900060e2bd2b30292942dd2d72e01dd0ff12867200304b3cf04d28f3b73290511343aa14000004e00928b2d22df2961296712862de66d4b341d22807a1dc66f1033182ba31714e0cf10500f0750183d202b2fa0084ce00d1510c43d802f3000014d400a00803c,
0x107a14e06b1510c43d802f3000014d400a0750183d202b2fa0084ce00d00006f60e1041732b92bd09302900928b2941dd6730ad04a00304d28f3b51110511343aa14000004e00928b2942dd2d21294d91d312401605000312718c04b07204d05d48d19a3b807312349820007412b2192030ca1ff1161fd129,
0x12191020132030ca1ff1161fd1291fb1c50ff67249118e1294d92d32ae4a72052f701f4cb05910109f3f205b3ce16439028d2ae1744691c245e16b10700004f0022050536330092b203f3f601421f19b2230622210cc2252d82dc0674b00462d60714aa0342e10874b50bf3dc16730501b4d903a4000a2228,
0x110500f60f04409915e2493712b80703fc3163630410e10045eb66a00006f17402c1732bd4da0161251d31231d212718c05000304d05d04b0723b807348d19a12b2481ff1161fd1291fb1c52001d149118e04f00212d0060006321042485ea2b317029414c2242dd2d72e01dc1286740c11275b820007412b,
0x12020503b51110511341286741dd6732e10874b50bf2d60712dc0673dc16722807a2252d814d22f14e06b29508228e67028a03100803c1712ce29941e1510c40750183d802f4b00464aa0343d202b02806d30501b3000012fa0082b203f4d903a4d400a4ce00d3f60140920050950454000a204f002633009,
0x11432b10fa0dc0244664553fb2573f51860df26e0db16229218409400536d17329141f28f0820930142941c210109f3f703f4683463901ff2b306d02602502b02310700010500f0e100400009860e02c1732b95ea1dd0040090284db0321db2341d92331d72d20001de1dc46c1e220404c0034900ca04b0ad,
0x11734da2bc0da1df01704f00212d0062050536330093fc31639407b10500f10700060f04409915e00006f17402c0294dd00305108f04b1033b41273b812804d20400004e2952994912dd2e01294dc0131032741012bf0ff27300010610439407b55d3881224604530fe01328c3c21031bc36539838f5612b7,
0x13af0ac4631fd0500f52b318e1294dc2e10872d60712dc06722805f2252d92272384b50bf30501b4d903a3dc18d4901d64000d71d71d91510c42210cc22306221f19b29803c28b01a3d802f4b00464aa0340090823000012fa00828e1684d400a4ce00d3f60140920050e10042940b40952625eb09917003b,
0x102b0090823000012fa00828e1680032a14d400a4ce00d3f60140920050e10042940b40952625eb09917003b1734da1070001df01704f00212d0062050536330093fc31610500f0260250294dd02b02360f04409915e00006f17402c2bd6751422b817612a0164683141271101230e51251411d927d3b508f,
0x11424ad20812a0163d40bc1271101230e512514114c0b03b508f3af0ac14f07c0500f52b318e1294dc2e10872d60712dc06722805f2252d92272384b50bf30501b4d903a2fd0203dc18d4901d64000d74d11b41d71d91510c42210cc22306221f19b29803c29008128b01a1b30493d802f4b00464aa0343d2,
0x12e02dd21b01612b4401273e21251d31231d23b847b1fb1c51fd1291ff11600012c2bc1282e04900514de0161271101230e51251413b508f3af0ac12b2190500f520316f12d0060006322bc1282d72e02dd4916761f21da0321d91054641c71dd3621000132b42c11030b30ff0963b02003912632d919d2b9,
0x10140920053f716809526200017409828e17121c0742011c320306148607704a00304d05d3b807312b0940514de1ff1161fd1291fb1c504f00212d0062050530006322bc2b228e1282d72e049067713a1250a03ae0563b40ad04a00304d05d3b807312b0940514de49167604f00212d0060006322bc1282d7,
0x13630410e10045eb01500017409802d0090e108228e21c2940b417003b1731e300512b37008500803c0e10045eb0ef1dc1e229909346d1772bd6750260250294dd39407b10500f02b0231070001df01760f04409915e3fc31600006f17402c3194db2b80705eb0ef00009860e3fd02c0281dd0090041731e3,
0x100060f0442fd0204d14d20ff1aa1d71d928b01a2253700750183d202b2fa0084ce00d3d40bc2904d14b50bf30501b4d903a4000d71701e13dc0c714c0b014f40f1733121510c43d802f3000014d400a09200509521a29803c0090e109915e5eb01502c31900006f17410410367840e10505728a03109521a,
0x105128b01a0090e109915e5eb01502c31900006f17410467920d05000312821b04b0722e10872d60712dc06704d14d2283132d93ff48d08e4880c922740b2b90b52b412c2b21013900b338d10e38b08b04f0026330092230624aa0342210cc4b00462011f44820a32ae01c3870542020512bd12e39407b107,
0x13131000132273f11036784b50bf3dc0c730501b0ff1aa14c0b04d903a2fd0202bd12e1d71d914f40f4000d74d14d239407b1733121701e104f0026330094aa0344b00460750183d202b2fa0084ce00d1510c43d802f3000014d400a09200509521a29803c2011f44820a32ae01c38705410700060f044202,
0x100a09200509521a0291472ae01c38705410700060f04445f2a728b01a0090e109915e5eb01502c31900006f1742d328e67a2612b20612941112b808e4860773b40ad48c07220205100010602d1292dd2d704b31a00304d05d04b07705120d3b812848706112821b2b30a92e10872d60712dc06738a0bb228,
0x10624aa0342fa0084ce00d2210cc4b00461490971510c43d802f3000014d400a09200509521a2011f44820a32ae01c38705410700060f04420205128b01a0090e109915e5eb01502c31910467900006f17412967b0594ca01f3f205b2f60c217203b14e0cf17121c2fa0084ce00d1510c43d802f3000014d4,
0x109521a5eb01502c31963300960f04409915e00006f1740a53ff3d40bc2b90b52fd4cd14c0b02d808939012314f07c3b012629409c2b30a929008100402c38a0f700304228e67a2251f64a607d2d20aa04c00304b31a2d60712dc06705120d22826404f0026330090070351470d314b0a60750183d202b223,
0x115101e2dc00e3fc0101740a51470d314b0a60750183d202b2230624aa0342fa0084ce00d1490973d802f3000014d400a00006f09809302d26636429239e2911263b20e43b11eb1262ad0090575eb01520205100017507402d12922910567c0f005009412a41212967b0750183d202b2fa0084ce00d092005,
0x11503d960e1042913d44df1af2d80893d40bc3b012629008100908200304228e0cf29406b14c0b014f0c22f701f4cb0593f203e2d20aa0290da4820a32bd12e2ae01c39407b38702210567c04c00304b31a10700022826460f00b0e10041284122020515eb01505100c12b01204f0026330072d60193f6014,
0x10045eb0270002d72dd12929004b3850612b306d2b808e48607702930248c07204a00304d0892d91af3d44df1271eb3b012604f00220205005100c63300710500f60f00b5eb0270001750982d72dd3d31503d907402c12922929167d3772b51932b207c2b80bd14e02a14d0bc1470d314b0a61490970003d3,
0x10014d400a2230624aa0340750183d202b2fa0084ce00d04c00304b3852dc00e3fc0102d60193f601404f00263300705100c1740a500006f09302c1292902b467f38302806d2b207c2b80bd14e0cf3d202b3d802f00006f2fb30115002c60e2b428e67e08100908200304228e10f2941113ae0563b40ad0e1,
0x14ce00d1490973d802f3000014d400a02d26600006f0980931292b11943d71a72b62a02ff04a1012700ff2be4d307938d1024ae0fc3fa05202806d2da1182b207c2b80bd3b222b14e06b29218429508200808100304228e67e15101e0e100460f00b5eb0272282642020501470d314b0a61490973d802f300,
0x14ce00d1ff3b500006f0980935ea20314e29148922968008100304200908228e0cf29406b14f1933d53ef2d814d4880c92b467f04c00304b38529167d2282640e10042020505eb02705100c04f0026330072d60193f601415101e2dc00e3fc0101740a51470d314b0a60750183d202b2230624aa0342fa008,
0x14ce00d00006f09302c12860e20346d3dd22768130204a00312718c02806d04d14d2b808e2b20612d91af48c41148641005100c04f0022d60193f60140750183b80731292b112d00663300712b01229406b3d44df10500f02d26660f00b3d802f15101e2dc00e3fc0101740a53000014d400a3d202b2fa008,
0x12dc00e3fc0103000014d400a0750183d202b2230624aa0342fa0084ce00d3b80731292b112d00663300712b0121740a50e10041df01710500f60f00b02d26600304200006f0980935ea28f20314e68203a4d801b4000263040bf2e00f54b42384900ca2bc3792b20d963300705100c1740a54aa0342fa008,
0x107c2b80bd22807a14e68263300705100c1740a53d802f3000014d400a0750183d202b2fa0084ce00d1292b139407b10500f02d26610700060f00b00006f0980935ea28f2036833772b50c92b808e2b206148968048c4114864102282162276813dc0c746c09329008129803c00908229406b14c0b015101e,
0x12b33dc14f4210d212225612718c1ff1163ae05604a00304d05d49118e05100c1fb10c04f0023b807312d00663300712b0120001752d72dd1282022b32e031b01b4d903a3040bf4000264b40871740a500006f0932293dd2e142001b4d903a3040bf4000264b40872e00f53dc1674900ca2bc0da02806d2b2,
0x112b0120001753f73d34ab60e2022b268503c0090822990c729406b14c0b014f4213dd4202e031b2d60193f60142fa0084ce00d15101e2dc00e3fc0101740a53d802f3000014d400a0e100460f00b00006f09302c1285ea28f2022292b36840da02806d2bd1672b80bd39407b10500f1070000003d902c60e,
0x130501b29406b14c0b04d903a14f07a4000262296842e031b2b26852036832d60193f601415101e2dc00e3fc0101740a54b00463000014d400a0750183d202b2230624aa0342fa0084ce00d1292b10e100439407b10500f02d26610700060f00b00006f0980935ea28f68609a2270d914f07c17303f24b189,
0x106f0980934220ca20231b49118e2bc1bf2e14203dc4212b207c22807a14e0cf28f68660f00b6330072d60193f601415101e2dc00e3fc0101740a53d802f3000014d400a0750183d202b2fa0084ce00d02d2661292b100006f0980935ea6872384b50bf2bc0da3dc0c702806d29803c2b80fd009082226216,
0x11752e05eb21d0ca20231b49118e2bc1bf2e14203dc4212b207c60f11a22805f14e02a2272a22251ce14d04f5ea6871292b102d2661490972210cc22306221f19b07501814b0a61470d33d802f4b004615101e4aa0343d202b3000012dc00e2fa0082d60194d400a3fc0104ce00d3f60146330071740a5000,
0x10653010463fd00e4b10671740a500006f0952292dc6890082fb0344ce0b24ab0713f70191740a500006f0952292d66880250271770290da46c1e239407b1df01710700060f02802b56320215b2bd1d61fd1294910f52980ff02d01520120b1290271dd0ef10504c00603805100c1fb10c205053633007000,
0x107704a06c5eb21d2e10264010450001750952d71292dd68a37602d31a29038512813a2b20612b808e1250a02022563b40ad2dc6891270e31230d23ae0564860772d668848c4d012b0121fb10c12d0066330072d90333f906404a06c10700060f00b5eb21d2e10264010451740a500006f09522931c0014d4,
0x148749048848e02c2034e036f22226414c02a14729e14b2fb14f07a1510c40750371490973d802f3000014d40653fd00e2dd68a20205063300705100c1740a522931c00006f0952d712968b3762b808e02d31a29038548c0722d90333f906410700060f00b1270e33ae0562b206120205005100c633007486,
0x14910f512968b1270e33ae05648607705100c12b01212d0066330072d90333f90642df0c83ff1b20e100404a06c5eb21d2e10264010451740a500006f0952d73860130ff07510343810126f38a1003884730260252b02650290da2bb2372b50c92bd0ca2b206102b02339407b10500f10700060f00b0005ea,
0x104515132e14f07a0750183d202b2fa0084ce0b23f70192d73861740a522931c00006f09520129468c0240dd1b90df2270db10d36719e36823a36e1fb00803c29753929128028e1c329916e20037c2034e002d4120750373d802f3000014d40653fd00e48f2922dd0ad48914c3b62753b50a03b025d12413a,
0x13630410e10041470d314b0a615132e2b20d922631314f07a0750183d202b2fd0204d106022931c5eb21d4aa0342fa0084ce0b23f70192d73861fd1294910f505100c2e10264010450940050934226330071740a500006f09812820268d00e3fc0652dd0724d500148d19a30106b04a06c5eb21d2e1026401,
0x122931c2fd0204d10600750183d202b2fa0084ce0b23f70192d738610700060f00b5eb21d2e10264010450940050934221740a500006f09812868e2562dc00e12365a3fc06512724b4d500114802a3010cf4871c314d0e628f08229468c48219928a03100803c29916e20015b12b0121fb10c60f00b04a06c,
0x106215132e07501814b0a61470d34aa0343d202b2fa0084ce0b23f70192d738622931c09400509342263300705100c1740a500006f09868f0654d50013fd00e3010462dd0724b10fd48d08e2b906d0290da2bd0ca20268d4910f563300705100c04a06c2b20d92263134aa03439407b10500f02d4cf14f07a,
0x120714b32d14932c60f00b0e10044d52da4d03c01272fc2fe4b54d846c4ca2394a82943d01cb2020501ff0dd5eb0272e03aa2dd1692d83352d71c02d20554d24ad24c20e2f812012809d40011f3fd0663f80ba3f701d3f204309868f04f00205100c6330071740a500006f03d2641492fa20205012868e223,
0x120309904d6900982981ec00801a3b820228a5f604a00310331804d14b0280254860fb28f2b002d12e0271fc2b240339407b3870222b40c62ae1122bc1bf2b90a11052ad14e02a22826414d4193d417914732f3dc2433ce1a21510d13d966010700002b0233700852fc4b43d629530436b2f6369223460075,
0x12d205512809d40011f3f204305100c04f00263300700017520309906f0240dd13f0df1900db12136c17236614600801a28a22a3aa1a14832352af1392b914429512728f1632b30fb02d30848d14e3b50b63af1c948714b60f0282d20553f20432d71c03f701d2dd1693fd0660e10045eb02712809d000175,
0x103e3f306e09400509331d09906f28a0313630410e10045eb02704f00263300700017520312904b0092d72b902c69108229411128e10f3b40ad3ae0562dc00e2d60193fc0103f60140e10045eb02700017512904b00909331d0982981ec00801a3b820228a10804a00304d6903700850e10045eb0272e03aa,
0x13b12bb2371d803248f2921d70b83b63a21031bc1db16d2961fb38f3c846714936f10d2b71c40da02448b2e60df2273b222b1dd16b36823a29218445f17429137602806d1df01760f0281270c52d90333f90642db0523fb2572df0c83ff1b22af0a34832e23aa1402b20614860770dd1b936719e28e3842d3,
0x160f02800020312904b2de02c2b32b82976944571dc03246b3ca1d91053922291000131db2301d72d010308b0ff07546223c38a1001070001df01710500f00060e02c2b32972ba02769302210505738601c0001060092ae02d2b205710415d02c6912b206148607700017520312904b0092d72b969234946a,
0x100263300702b0231270c52d90333f90642df0c83ff1b202d2b22af0a34832e22d303e3f306e09400509331d09906f3aa14028a0313630410e10045eb02710700060f02800017520312904b0092d74e10131012291030b30ff0963933483910ce0280250276932bb23748f2923b63a202b02310700010500f,
0x13630410e10045eb02710700060f0282d74e100017520312904b0092b34e23611dd16c1db23010308b46223c38a10000060e5ea02c2b328e0dd0276952d01d64d346223c2b50c902602548914c0293023b012629023a3692270de0240db10d36e1fb2976942b96920dd1b936719e2b206128e38448607704f,
0x102710700060f0282b34e200017520312904b0090296963611db16d1dd16b46714945f1741033180280250276952b71c448b2e60dc0243b222b0df1900db12129218436614629130c28f2b063300705100c02b0232db0523fb25702d2b22af0a34832e22d303e3f306e09400509331d09906f3aa14028a031,
0x102b02360f02809906f0001752032f63862d60283d214f4e314946616d2b71c41da03248b2e61d70b83b222b1031822921841dd16b1d927d29130245f1744631fd1df0171270c52d90333f90642db0523fb25702d2b22af0a34832e22d303e3f306e09400509331d09906f3aa14028a0313630410e10045eb,
0x15eb02706f03d00017520312904b0094244b00740d122710a2252142232aa2213f721f3060002d82fc1512b30d11506970751de0002d22f62f82fc30414c14e3014234e33d307c0001752032f63862d62b202814f6980110751de0711ad06f03d0002d22f62f82fc30414c30115014e69707a2291b10752a3,
0x114b32d14932c3da2423d01040740110711ad1512b314f6980296962b34e22d74e138702210500f02d2b22af0a314d0df4832e230501b3030c32fd0202d90332f90402f701f2d303e4d90954d72a94d10603f90644cd0b94cb05c3f306e09400509331d3aa14028a03110700060f02809906f3630410e1004,
0x107514a09569909c29561400402c2900812dc00e2d60190030423fc0103f601428e21209200512d00663300760f02809906f00703528b01a0001752035ea04b0082d809442502a14932b1471ed14f2a33ce0ec14d30b30501b2f701f4d90954cb05c06f03d00002a29938615007514a0280954e402a14751b,
0x14d400a3fc0104ce00d3f601428e21209200509569914b2c53d41a605100c04f00212d00663300709906f38705428b01a10700060f0283b812829803c0094245eb02700017520312904b1502fc07569a0ca4911032bc1c82e10260284e440104502b02346c0931df01760f02800017520304b2993863b9150,
0x110700046c0931df01760f02806f03d00017520304b2993863b91502fc0710954e50bc14c02a29008114f24f0030422d842528e21212d00663300728b01a1471921490d53d506307001106f03d0001752035ea04b0081502fc07414a09469b6122b20613b40ad4860773000012dc00e2fa0082d60193ae163,
0x169b2d84250954e54ad20907001107569a63300738705428b01a10700060f0283b812829803c0094245eb02706f03d00017520312904b1502fc69c17739407b02602510500f02d01c0291c82af1642bd0ca14e1ad4911033cf20614d30b30501b2e10262f90402f701f4d90954010454cd0b94cb05c02b023,
0x10014d400a3d30182fa0084ce00d0000932d72dd2d907507022969d0183d20d42fa0082d60194ce00d3f60140920050950643f80332d82b30740d115069c2fd0204d14e600942409906f5eb02700017520312904b2670333f90832d842509200509506009906f0001752035ea04b0084d14e62fb22919d14a,
0x10182fa0084ce00d3d90373000014d400a09200509506c04b2675eb02709906f0001752031290080753d514f69e01310126f0ff09610310e38847339126338c28c10700000060e5ea1b22b52b81042952b10274260d92b308d2263e314e1ae14d3002210cc21f19b2232834b00ea4aa0e94ac19d15101e300,
0x12793d01042f90404cd1093f40e72d42e33ac51228c2db3641b80da0240dd3fe00402c29008100304229411128e10f3b42013ae12f48d08e48706110500f2b90a12b308d2b40c602d09102b0231df01760f0280070350e100404c00304f00263300705100c2d60193f60142dc00e3fc0101b30490df09b3d3,
0x12fc0082d96a05ba22424a14c02a14f69e22969d14719514908c07106314b2c53d90373d30183d41a66330072d60193f60142fa0084ce00d15101e3000014d400a2dc00e3fc01009200509506c04b2675eb02709906f0001752031292fc0082d907569f3141d72321d927d4691764631fd0280250274262b0,
0x130429014e4e71df14d0c714b1be00015029914e3dc26802a14d0c714b1be1490d51471923dd0693d506314f24f07001107569f15101e3000014d400a2dc00e3fc01030501b4d903a4000262e005d3b812829803c04c00304f00263300705100c09200509506c04b2675eb02709906f06f03d000175203129,
0x12d96a030501b4d903a4000262e005d3b812829803c04c00304f00263300705100c2fa0084ce00d15101e3000014d400a2dc00e3fc01009200509506c04b2675eb02709906f06f03d0001752031292fc0086a108414908c14d4423d90373d30183d41a60740110710693dc26806f03d0002fb3011502fc299,
0x104b2675eb02709906f06f03d0001752031292fc4ea4143ce0ec3d90373d30180740110714e82fa0084ce00d3000014d400a06f03d00060e0932fc2d32f614f4e907a22907d0751a64a707e3d50630002fc2d32f614f0714e80874b517c22807a0700110751a63d50c614e4e72911262b50c93b108948914d,
0x12fb22907d14d0df4a724e00801a5eb02706f03d00063212909315014e2f62d328b6a202a1492fa14729e14b2fb22907d4a724e14f4e914d0df2f701f4cb0593f203e2d228f3aa14028a0310086a160f0283630410e100404c00304f00263300705100c15101e3000014d400a2dc00e3fc01009200509506c,
0x16330073630410e10045eb02715101e3000014d400a2dc00e3fc01000017512904d0932fd14e2f64eb0841490d53d90373d556f07401114d30b07106930501b4d903a4000262e005d3dc2683b812815101e3000014d400a2dc00e3fc01006f03d00017512904d0932fd14e2f62996a302a1492fa14729e14b,
0x11000131dd16c1db2301d72d010308b0ff07546223c38a1000260250293832b206148612f3af10f28f04210500f00208102d01c00903138705428b1402af0a33ab28f4830aa02b0231070001df01760f0283630410e10045eb02700020312904d2d72b42902d24ec28f2d36a23aa14028a03100803c2996a3,
0x10c23ab41738705445f2a712b01212d00610700060f0282fa0084ce00d3000014d400a14e4eb2f701f4cb0593f203e2d24ec2911263b10892b50c948914d2d90333f90834d00202d60193f60142fc4ea09200509506c5eb02709906f04c00304b26704f00263300705100c00017520312928a6a41051d8032,
0x114000801a28a6a414e4eb2f701f4cb0593f203e2d24ec2911262b50c93b108948914d2d90333f90834d00202fc4ea3000012fa0082d60194d400a4ce00d3f601409200509506c04c00304b2670e10045eb02705100c04f00263300710700060f02809906f06f03d0001752031291b62352af1474821a1028,
0x14d400a14d0df06f03d00060e00928b0931502d32f62fc6a60d514830d3d50630001502d314c2fc14e4a60716a50de1270c512b01212d0066330070001751283ab3870a13d90372b80ce0740113900b30714001020e02ff04a38d1024d30790280c23fa0523870222da1181053fc3b222b1270c52921843aa,
0x12dc00e3fc0100920050950454000262e005d3b80731291b612d00663300712b01209906f06f03d00017520300928b04d2d36a824b14830d22907d0701594a724e14d0df06f03d00063200928b0931502d32f61272fe14e6a708414908c3d90373d30180740110716a54a724e14f4e92fa0084ce00d300001,
0x11122251b306f03d00024802a1285ea28b2982e11703042ae20002c10414f4ed0110750180714003d208d14e6a72ff04a4d30793fa0522b20612da11848612f3b20e43af0e31266592d90333f90834d00202fc6a62f701f4cb0593f203e05100c60f0282d60193f60142fa0084ce00d15101e3000014d400a,
0x11df22908722346807520a14b1be4b517c3dd06902b0231df01739407b10500f10700000060e0090e02e12fb30130415002c14e0716aa0fd2b93464b03154691c23d922f00030107414d2270271dd2946a90874b517c22807a07001107520a3dd1bf2bd47802602502917445e16b46d4581dc1d114d2c23cf,
0x13b80731291b612d00663300712b01228a0313630412990983700850e10040001752030095ea04d42808414908c3d90373d301814d11b0740110716aa06f03d0000090e02e12fb30130415060e02c14e4270d94aa2552b323c3d30e646316c28f0822946a91dc1e246d1770260250290da2bd23822621614c,
0x100d0920054cf0080950452fb42740002660f02809906f0001752030090e014e02c3041503012e16ab42714f4ed10500f02d2b22011992af0a34830aa2d36a815101e30501b3000012dc00e2fa0084d903a4d400a3fc0104ce00d0920051712ce0950454000262e005d24925802b02310700060f02809906f,
0x10103f60140920050954292bd0ca4911032e16ab09906f3b807312d00612b01228a0313630410e10042d308804a00304d42804f00263300705100c3ab3871291b60001752030095ea14e02c3041503016ac42314d0df2fd0202f90402f701f4d10604cd0b94cb05c06f03d00000928b2d214e304301095429,
0x100509505c4ca01f2f60ec3cf3a30740d10001750982d215138802a14b22d1471ed1490973ce0ec3d834b0740110711ad14d0df2fd0202f90402f701f4d10604cd0b94cb05c09400509300a4d50013016ac09906f28a0313630410e100406f03d0001752030095ea14e02c3041506ad21b2dc00e2d60193fc,
0x149116f2bd12e39407b10505702c6ad10700060f02828a0313630410e10041513882d308804a00304d42804f00263300705100c3ab3871291b609906f06f03d0001752030095ea14e3046af21b2dc00e2d60193fc0103f60146330070001751282bc2e00936ae0183d20d42fa0082d60194ce00d3f6014092,
0x11291b612d00663300712b01206f03d0001752030095ea3890a012413a3b40ad3ae0562dc00e2d60193fc0103f601412b01212d00663300700017512804b09313c02a14b22d1471ed1490973ce0ec3d834b0740110711ad14d0df2fd0202f90402f701f3014294d10604cd0b94cb05c0940050936ae2e1203,
0x12b326548f53a48928102d2b22bb3312b51932b12c32af1643db14f3d50633d11cc3cf20607001107520a3dd1bf2bd0ca14e6af49110330501b2e10263030c32fd0202f90402f701f4d90954010454d72a94d10604cd0b94cb05c09400509313c04a00304d42805100c04f00210700060f02809906f3b8073,
0x13f601409200509504540002646c1e239407b2980ff2e021d02d01514d04f1dd0ef10504c00603805100c12b01204f00212d00663300702b0231070001df01760f02809906f1291b606f03d0001752035eb38a0250271770290da00002a02c39546d2bc31e4e32d70773870223d307c4874e002924c10500f,
0x10050950454000262e00f54900ca05100c1291b663300709906f06f03d0001752032bd14f6b00a012413a3b42013ae12f48d08e4870612b90a12b308d14e08414908c3d90373d30180740110710693dc18d2bc31e15101e04c00330501b3000012dc00e2fa0082d601904b13c4d903a4d400a3fc0104ce00d,
0x125b1b30490093891b904e5eb38a06f03d0001752032bd4ee0a012413a3b42013ae12f48d08e4870612b90a12b308d12b01212d0062d60193f601404c00304b13c04f0023d30182fa0084ce00d3d90370740110710693dc18d15101e2dc00e3fc01029803c0093895eb38a30501b4d903a3000014d400a092,
0x11134b130022336f22136e21f60014c08414f6b014908c3d90373d30180740110710693dc18d15101e04c00330501b3000012dc00e2fa00804b13c4d903a4d400a3fc0104ce00d0920050950454000262e00f54900ca05100c12b01204f00212d00663300709906f1291b60070350e10040df09b29803c43d,
0x146d2bc02c15f28a36f10d29651c0da0243da2420dd1533030c31b405a4d71381b71f03fe0c84401f92de2932904e73b62752fd0201240164d16581231913b025d3ad2e31270e42d50e73b31183f51092db0524cc0403fb0792f81044d204a3d14412fe0ae28d1c63d716600202c29315700509c2290ea295,
0x130501b0920054d93800950453f203e04b2034000262d20aa2e005d04f00209906f3b80731291b612d00663300712b01249116f0291c84820a32ae01c02c15f2bd4ee46c09329803c1df01738705428b01a0093895eb38a10700060f02806f03d00017520304d6b107b39531e10500f02b02310700000060e,
0x14ee46c09338705429803c28b01a0093895eb38a3ab3873b80731291b609906f1df01710700002b02360f02805100c12b01204f00212d00663300706f03d0001752030f608414908c3d90373d30180740110710693dc26814f0c214d30b15101e2f701f3000012dc00e2fa0084cb0594d400a3fc0104ce00d,
0x12030f61df01700703543d25b1b30491b904e00017560e1503d81480275ea0083d53d16b202c0031c600509c28c44129511300703543d25b1b30491b904e0003d85ea0083d114d38b32d14a4e43d01040740112f90400714e54cd0b92fd0200940051513884d14e609313c2d308804a00304d6b10291c82bd,
0x100e3fc01004c00304b13c1290502030f604f00263300705100c3d30182fa0084ce00d3d90373000014d400a00017560e0930750275ea1b23d512214f6b333928d1c61dc03200202c1d70b81d945200509c1db1f210310e4603442954264641c738c28c2b02792b40c62b90a114e08414d38b02d0511050d0,
0x11f11dc0324633c71d910538a0bb1000130ff09639126329419a48c2012935363b50a020015b1240161fd1dc1270e43b311848b1782db0523fb0794d204a2fe0ae3d71ee2b72df38f11d1d70b81db1f210310e4641c738c28c2b40c62b90a12b308d12b0121fb10c12d00602d0511050d01070001df0172dc,
0x12d50e73f51094cc0402f81043d16b22453f82473f924925824b18912b0121fb10c12d00604c00304b13c04f00215101e2dc00e3fc0103d90373000014d400a14908c3d30182fa0084ce00d09200509909d1290502030f605100c6330071b304900017560e0940750275ea0083d56b441f0056182903af28f,
0x109909d4000262e00f54901d62bc31e39407b1070001050d046c0931df01702d05102b0232050531290502030f605100c63300706f03d00017529960e0275ea6b520148d3ea3b50a020015b1240161fd1dc1270e43b31182db0523fb0794d204a2fe0ae3d716629315729511314c08414f6b31231913ad2e3,
0x103d00017529960e0276b61c328f04248612f0020813af13a29128012512520037c3b108948914d2d90333f90834d00202fc1a63d56b40090983700850e100412b01212d0062d60193f601404c00304b13c04f0020740110710693dc18d15101e3000014d400a2dc00e3fc01030501b4d903a092005095045,
0x16b512b0121fb10c04c00304b13c04f0023d903714908c3d30180740110710693dc18d15101e3000014d400a2dc00e3fc01030501b4d903a2fa0084ce00d0920050950454000262e00f54901d62bc31e39407b1070001050d046c0931df01702d05102b02320505309909d1290502030f605100c63300706f,
0x12b90a12b308d0001041063d23d802914f38c24d2af4bd2b90a12b308d2b465d14e08429019f28a17114d04f0060381df01714908c00002c60e1503d23d80295eb6b73a62bb4773da2423932723030c30fe0134d713810111c3fe0c81221dc1030c12de2e712717d48e45c14e0841fc15b14d04f20120b5ea,
0x14d903a4d400a3fc0104ce00d0920050950454000262e00f54901d62bc31e46c09339407b1df01710700002b0232453f82473f924925824b18912b0121fb10c04f00212d00620505302d0511050d009909d1290502030f605100c63300706f03d00017529960e21e0131030b30ff0961010bb3910ce38b148,
0x120015b1240161fd1dc1270e43b31181231912db0523ad2e33fb0792d50e74d204a3f51092fe0ae4cc0403d71662f81042931573d138b29511314c08414f38c0090983700850e10045eb6b70280250276b614908c3d90373d30180740110710693dc18d15101e04c00330501b3000012dc00e2fa00804b13c,
0x112d00609909d3ab3871290502030f605100c63300700017514c14e3d83013d26b808414908c15101e3d90373d30183000012dc00e2fa0080744084d400a3fc0104ce00d0920050950454000262e021d14d04f20120b14f11a5ea00b09909d1290502030f605100c63300700017560f1e420148d3ea3b50a0,
0x10404d90954d10604cb05c3f306e4cd3eb09400509300d4cf0082fb0183d26b84d436a30034b24925809909d1290502030f605100c63300714d11b00803c5eb0380070ff29921e60f1e400017507514e3d86b901612330f12541512710b04b0882dd01e2d70d42d238815008414908c12b0121fb10c04f002,
0x10f605100c63300760f1e414e42a0001750754d44ef02a14b22d1471ed3ce0ec1513882f701f2d303e4cb05c3f306e09400509300a4d50013010371490973d86b909909d1290502030f605100c63300714d11b00803c5eb0380070ff29921e60f1e400017507514e42a42330501b2fd0202f701f2d303e2f9,
0x103c5eb0380070ff29921e60f1e42b90a13d90373000014d44ef14e42a0001750750926ba0b24cf0083f70192fb0182d731b3d208d2b24d72ba3a62b40c62ae1123da2423d41a63ce0ec2dc00e2e10263030c32fd0202f701f3fc0654010454d72a94d10604cb05c09400509300a02d05109909d129050203,
0x10e10045eb0380070ff29921e60f1e400017507538d17229531436d13f1d91c10dc4bf45e1471d72322b61ee2ae1124691762b02793d60ae3ce0ec0282a33d01042ff04a2f701f2f90404d31374cb05c4cd3eb09400524925809909d12905005100c63300702b0231df0173870221070001050d02030f6008,
0x13f30594821994ca01f2004ed1712ce2f60ec2af1394000263cf4142b308d30501b2e005d3d30184d938009506c04c0032fa00804b13c4ce00d0926ba2b90a13d90373000014d44ef14e42a24925804f00202d0511050d03b80731290502030f605100c12d00663300712b01202b02328a03100803c363041,
0x100c12d00663300712b0120e100400803c5eb0380070ff29921e60f1e407001107538d06f03d00017514f4f017c4b408730501b2e005d4d938009506c04c00304f0023b80731290502030f605100c12d00663300712b0125eb0380070ff29921e60f1e407001107538d06f03d00017522904a6bb03e2d20aa,
0x10bd3000012b95c24d40652950824b10673fd00e28e6772dd21b2d61b13d307c2b32652bd1672bb3312b51932b12c33dd0694911033db14f3d50633d11cc30501b2e10263030c32fd0202f90404d90954010454d72a94d10604cd0b909400509313c04a6bb22807a02d05109909d3b80731290502030f6051,
0x10070ff29921e60f1e43b807309909d12905002d0512030f612d00604f00212b01205100c63300700017504b1ad14d0df30501b2fd0202f90402f701f4d90954d10604cd0b94cb05c28a03100803c3630410e10045eb0380070ff29921e60f1e41510d107001107538d14f4f006f03d0001750956bc3153d9,
0x12b203f2b80703fc01002d0e160f0442af05b17203b17119709901d3f60143f30594ca01f2f60df28a0313630410e10045eb04f06f03d17504b00009307114d0090db6bd42730501b2e005d4d938004c0033000012fa00804b13c4d400a4ce00d0920050956bc14f4f01510d107538d00803c0e10045eb038,
0x11070001df01760f04409901d3f601417504b06f03d00014e09330407121f1821d929900060e02c1dc1034f10321d70b81d93b11031bc1db16d46b34938f3c84671492bb1982b71433ff1383fb0794d60c34d204a30214f2fe0ed3da2c83d622e2961fb29228936f10d36b2281df0171dd16b45f17402806d,
0x13d622e3fa1432922892b614936b26d46616d0dc0241da0320df4961d91051000131d70b81034f10ff1e00db6bd1dd16b45f17402806d2af05b2b203f2b807017203b1711973f30594ca01f10500f2f60df28a03102d0e136304100803c0e10045eb04f14c1df2992681510d107520a14b1be3dd0693fc010,
0x12e11dc46746b28b5ea0dd6c037404b0881fd62e1240163ab0de2001d104f00212d00600063214c1042242d612a1dc5ea1702481222d31261286bf00304d0aa04b2034821994913b82001d11296712990983700850e100400004e00914c1042240502e11dc28b5ea2961702482df2d26be04a2fe0ed4d3079,
0x11432ba3492b614902806d2b203f2b807017203b24954517121c29747229417228f19e36e39936d13f3661b93fc01004f00214d11b10500f02d0e12252142d70d43d30182fa0084ce00d2dd01e3000014d400a12b09405105863300960f04409901d3f60142990983700850e100417504b000093075009151,
0x100a04f00263300914d11b10500f02d0e160f04409901d3f60142252140510582d70d43d30182fa0084ce00d17504b0000930750091512e11dc46746b28b1015ea6c100304d0b604b2023b41273b91ec1286bf12710b2d26be1232af2de3a72da3303da2423d60ae3030c32ff04a4d71384d30793fe1983fa,
0x11514675eb4f31101260163b50b612541504c00304f00212d00612b0940006320502d62dc12812204a4f200304d0aa04b2034821994913b82001d12d35181292b03cf56d2b203f2f641617203b1710b424954e29517328e14636c1623671210da0240dd6c02990983700850df4960e10043fc0103000014d4,
0x11232af2da3303d60ae2ff04a4d30792d82b33fa1432fd0202b61494d108302806d3f81152b203f2b80702b441817203b29019f1710991290270060383fc01004f00212d00610500f2d70d43d30182fa0084ce00d2dd01e3000014d400a12b09405105863300960f04409901d3f601417504b00009307502c,
0x11070001df01710500f1d70b802d0e160f04409901d3f601417504b0000930750091512e11d81021dc6c31a002806d2b203f2b807017203b1710b429517336c1620da1e038b0753fc01010500f02d0e160f04409901d3f601417504b0000930091dc4625ea0ff6c201612543e1271eb3b23cd3b023e04a4f2,
0x11e32b203f2b80700db12117203b36614617121c3fc0102fa0084ce00d04f00263300960f04402d0e109901d3f601400512b2990983700850e10045eb0ef17504b00009307500921e2222242260502dc2e11dd0de39028e6c46c128a0311000133630410ff6c20e10045eb4f346a3b246616d4632301da032,
0x108228e6c43fc01060f04402d0e109901d3f601400512b2990983700850e10045eb0ef17504b00009307500921e2222242260502dc2e11dd0de3906c500304d0b604b2023b41273b91ec1283812f90404cd1093f40fa2b04742fd0204604534d108328c3c23f81152941c23653982b438346828d0dc024028,
0x142b01f2f64164cb05928e16c3f205b4621a02ae1740281e32b203f17203b3fc0103000014d400a60f0443d30182fa0084ce00d02d0e109901d3f601414d11b00512b29909837008545e16b28a0313630410e10045eb0ef17504b0000930750091dd38a1704f428d0281e32b807017203b4691c21710b4295,
0x109828a0313700853630410e10045eb0ef1dc6c33fc0101070003d30182fa0084ce00d14d11b10500f02d0e160f04409901d3f601421f3062232aa22521422710a0510582dd01e3000014d400a17504b0000930750091512e11d81026c608228e21c2940b43fc01009901d3f601417504b0000930090e0171,
0x15eb0990000930091712b44f51dc18238b08b1026c660f04402d0e109901d3f601417504b0000930750091512e11d86c70040e042b5eb0ef1704f40000750090931dd38a4f514628f4163671902f701f0de6c54cb05939109f3f205b1000132ae1740ff0750281e338a4f417203b17142b45e16b00512b299,
0x13d90373000014d400a3dc20a14908c3d301807401107121f2fa0084ce00d17504b06f03d00014e0933040092b565f12902729855b2941725ea00437150936d2bd4d400a2fa0084ce00d63300960f0442b807017203b1712b409901d3f60143fc01017504b0000933040092dc2bd2f82fc0e16c80040e042b,
0x14d10832f90403f81154cd1092b41023f40fa02806d2b029f2b203f2b807024937117203b1712b41dd4f538b0750fe01338c0e02bc15f10110510329946c2331d86c712b0942e03a82dd01e2d70d405105822521415008410500f14d11b02d0e13fc01010700004f00212d00663300960f04409901d3f6014,
0x122521422710a2d70d43d30182fa0084ce00d2dd01e3000014d400a12b09405105863300960f04409901d3f601417504b0000930750085ea1512b91282fc2f86c920304a30f1fb2ef4913b81220162001d11292b028e1463671212990980da1e03700855eb2460e16c812521512730a2d427a2fd0203d0104,
0x110700010500f60f04409901d17504b00014e3f72262dc12a02c24a2b91283f404b1261236ca07420145a1fd4592031441ff3b74843cb48d24004a30f1fb2ef3b40e528d1c612201600202c12521512730a00509c2d427a2953813d010404f00212d00620505300703543d25b1b30491b904e21f3062232aa,
0x106d2b71432b10fa2b203f1d70b820007417209a1030c11070001df01720505322710a12b09410500f1fb3531fd2f063300960f04409901d05105817504b00014e3f715102c24a2b91283f404b1261fe1253fa2026cb17502806d3881222b10fa2b203f0fe01317209a10111c1030c120314448d2403b40e5,
0x14ce00d2dd01e3000014d400a12b09405105863300924b46b2bc15f46c09329803c1df01760f04409901d3f60144d936b2d82b33f51094cc0402f86c95eb2460092b507401107121f17504b06f03d00014e0933040e015102c2b91282fc04b6cc5b61dc0321000131db16d0ff1224671493891751d929f028,
0x12d62dc12804a38e1530dc0241b405a0db1b81b73ad3652db4433c400402c29344c28d3340032a117003b17303f2b30fb2026cb3fb0794d204a2fe0ae3d73302db3cd4872e43b343e3ae1411240161236ca1ff3b51271eb48823f3b023e12d0060070351b904e1b30490df09b22710a2d70d43d30182fa008,
0x104b00014e0933040e015102c2b91286ce11e2911b417003b1736cd3f908309901d3f601428b01a17504b0000930085ea02c2b94d14f604200208128e38329141802806d2b51152b203f10500f60f04409901d3f601417504b0000930085ea02c2b93f81736cd0e53b50b61224f204c00304f002000632050,
0x101407401107121f0070351b904e1b30490df09b5eb2460092b50510582dd01e3000014d400a17504b06f03d00014e0933040e015102c2b96cf6cc04a38e63300960f04409901d3f60140510582d70d43d301807401107121f2fa0084ce00d2dd01e3000014d400a2fd0204d14f65eb2460092b506f03d175,
0x11296d03293b63cf29728a2de3a736f10d3da2420da0243030c30dd1534d71381b405a3fe1981b71f02ba31702806d4401f928f0422b203f00202c17203b00509c1710b42951272902c03b52403b023e04a00304d14e48c1442020501286ce2d82b32fd0204d14f63fc01004f00263300960f04409901d3f6,
0x160f04409901d3f601417504b06f03d00014e0933040e015102c6d127d1d83144631fd4691760280250274262b05314843cb2d427a3d01042f90402b42814cd61148823f04a00304d0b62b32b03b412702b0231df01704f00263300905105810500f00060e0755ea1b21512d62dc02c2b81d620329528f2d9,
0x129655a4d137500402c29011e28e21c2940b420209a1d71d90032a117003b1730702b96cf24b46b2bc15f3fc01012d0064d936b0070351b30490df09b46c09329803c1df01744665e28b01a5eb2460092b522710a2d70d43d301807401107121f2fa0084ce00d2dd01e3000014d400a12b094051058633009,
0x109901d3f601417504b06f03d00014e0933040e01516d239d10407b00010629939438f2db28d3343641b83f51090da0244cc0400dd3fe2f81042b30fb3d127a4872e42d52153ae1411240161235162b42811271eb3b63cf48823f3b023e04a38e1296d02de3a73da2423030c34d71382d82b33fe5232fd020,
0x12b517504b06f03d00014e0933040e06d303b1710b417303f2951272b30fb3b50b648714b12838e04c00304b20349116f2bd12e20205102c6d12e03a82dd01e2d70d40510583fc0103000014d400a04f0026330093d30182fa0084ce00d3dc20a07401107121f39438f29803c5eb2460092b510700060f044,
0x10704cc0403d716600202c17203b3f30592f810429315700509c17121c4ca01f3d138b29511328f2c42f625014c02a1516d238705446c09328b01a29803c0070355eb2463fc0101070001df01760f04409901d3f601414908c3d30182fa0084ce00d14719514b1963d903707401107121f3000014d400a009,
0x101807401107121f3fc0102fa0084ce00d3000014d400a1df01763300960f04409901d3f601417504b06f03d00014e0933043905c71dc03239109f1db16d1002a04671491d752b0ff1222b71432ba3174614743891751d929f3fb07902806d2bc15f2b10fa4d204a02d01c3f51092fe0ae2af05b2b203f2b8,
0x160f04417504b00009840002c5eb3911094cc0403f40fa2f83812b029f2fd0201d80324d10831db16d3f81152b80704674f32dd01e22710a2232aa21f3061d70b82b441817203b1500841034f129411729019f02d0151710992251ce14d04f1290271dd0ef10504c0060385ea0040e06d314908c3d90373d3,
0x11e117504b00009809417002d1046d503b17504b00009817017213d04417504b00009860f31f1d917504b00009828a1721d74f80df06f03d00028b00914d2f64f72a117504b0000930e01720036d44d417504b00063222824c39201106f03d00007407018f0a22bc15f17203b46c1e21710991dd0ef1df017,
0x10355eb3913fc01009901d3f601400009340002c3200da02806d2bd0a22b203f2b807039407b10500f10700060f31f09901d0003f73fd40002c1736d70e117504b00009802d0092b621c17504b00009828e17142c21a17504b00009802d0955ea6d64d817504b0000991761e526217504b000098095171220,
0x10583000014d400a04f00263300948c1442b80703fc0102020512f701f4cb0593f205b2ae01c38705428b01a10700060f31f17213d1710d729803c0092b65eb01502c32040103a4d801b30439009901d3f601400014e0931514f91b000402c2990d70092b428e42c2940b40036d417013d1736d70e1004007,
0x16d902a14d22f14909714b1653d70ed07018f0753d63dc2681514f92ff04a4d30793fa1432b63782931572952612b203f2b80703fc01010700060f31f17213d1710d729803c0092b65eb01502c32040103a4d801b30439009901d3f601400014e0931463d96d800304b10804d14e2d21de2dd01e0740d1051,
0x10241b405a0db10d1b71f036e28a4401f929639c2902713922e138c12c2bb1982b51153ff1383f90834d60c34d002030214f2fc0633da3a53d40d50e10041b904e1b30490df09b00202c00509c2952612b80703fc01010700060f31f2b203f0092b609901d3f60140070355eb01500009302d173071105149,
0x101a14b1653d70ed2232844af13007018f0753d63dc2681514f92ff04a4d30793fa1432b63782931572952612b203f2b80703fc01010700060f31f17213d1710d729803c0092b65eb01502c32040103a4d801b30439009901d3f601400014e0931056db4173aa0ab12b0f000012c02d28a2d20516da1530dc,
0x12d82210cc4b03153d96d81472783d11cc2f90404cd1093f40fa2b023b38932628f0f72fa0084ce00d3000014d400a04f00212d00663300949116f2bd12e39438f4820a320205138b0a928d1c600202c00509c00703543d25b1b30491b904e21f04d2270d84a707e2f701f4cb0593f205b2ae01c38705428b,
0x110700060f00b5eb01500002d2dc2d610404d6dc6d60940055eb01500009202d09842d6d50950951056db1710d729803c0092b65eb01502c32040103a4d801b30439009901d3f601400014e0931e621b12931a2e120304a0030516da2d60714aa2553d30e614c02a1496d92dc06704d0aa22805f2d32ae225,
0x120d12b0f005000312710b04b1082d20cb4a61a33cf27720116e28b01a29803c04f00263300949116f2bd12e39407b10700060f00b5eb01520205104d6dc2dd0ea4b117b07018f00002d0742fd2f73002292d614d1040086dd01310109f10308b0ff07539012d38a1012b91442b30fb48d14e48714b202051,
0x11ac4b117b3d917a1491814ab1a43d31cd07018f1510d12283923010be2fb0a82f60a72fc0e807510624d0f41761e53fd0663f80ba3f701d3f204309842d04f00263300910700060f00b0e10042020515eb0150931e600014e02d2690240dd13f0df1900db12136c1723661460000e028e29400942e402129,
0x100663300900002c60e2d62dc28e2942d51262db1241220516de00b60e00f5eb04c00002c10522140212920d12b0f005000304d14b12710b04b10820116e4860fb2d20cb49116f2b21014a61a32bd12e38b50c3cf27739438f1046dd28b01a29803c00942e29511328f2c414c02a2d70e92dd0ea14b1d5147,
0x107018f1510d10931e602d26904f00212d00663300960f00b29803c28b01a00014e5ea2d62290080746df28d4691c239109f1dc0321000131db16d0ff1221d70b846714938917510331802806d1d929f2b25142b743f2b15132b83a012a01612910f3b33ce3ad3cc3b42413ae23d1052211070001df01712d,
0x12da33d1fb4a012710b04b1084ae5702d20cb2d42d63d71664a61a34a85c12931573cf2773d138b29511328f2c42dd0ea14c02a14b1d51471ac4b117b3d917a1491813d31cd3010be2fe1ef2fb0a82f60a72fc0e81761e52f81203fd0663fa1873f80ba3f701d3f20430980050950954d801b3040693dc268,
0x100014e60e2d62200092980040756e113d1730a21712204010450940050993210746df2bc15f46c09329803c0931e602d2691df01760f00b00014e5ea2d62290086e01061761e50000750993211392ae2352b91442b30fb2020504821a148d14e48714b3ab41712841c04c00312b0940516de12330f125401,
0x14d40653fd1e32e03a82da3302d427a0510581dc1e215002a0290da46d15f14b22d1471ed2bd0a23dc20a3d60ae3d01043ce0ec17213d30501b2ff04a2f90402f701f1712204d90954010454d31374cd0b94cb05c09400514d11b09932114929c0931e61df01739407b10700010522102d26904f002633009,
0x107018f1510d10756e100512b29909828a0310086e02213ba4ab0710931e660f00b3630413700850e100400014e5ea2d62296e31ad14d4f730501b2fd0202f90402f701f4d90954d10604cd0b94cb05c00014e00928b1500710956e200304d56b04b20249116f3b91ec20205012841c12730a2dd01e300001,
0x12bb1982b51152b10fa2bd0a22b203f17213d3f60b21712204010453ff1b23f90643f51860940050991e54cf3bf1770f424c3922296e30931e602d26963300960f00b00014e5ea2d64fa42e28f2c429511314c0843d917a1491813d31cd3010be2fb0a82f60a71761e53fd0663f701d3f20430980050956e2,
0x163300960f00b2d64fa00014e5ea0986e40013014294d406528a0313fd1e300512b00803c1dc1e22990930290da46d15f2bd0a217213d30501b2d32391712204d90954010454cb05c0940050991e51770f40931e63630413700850e10041df01739407b10700060f00b10522102d26900014e5ea24d4fb265,
0x100803c3f703f1dc1e22990932b32650290da46d15f2bb1982b51152b10fa2bd0a217213d30501b2fd0202f90402f701f1712204d90954010453ff1b24d10603f90644cd0b93f51864cb05c0940050931e63630413700850e10041df01739407b10700010522102d26921f19b2230624aa0e922839224d4fb,
0x13f204314d04f2941170060385ea4fc00014e0996e51a407018f2fb0a80753211761e53f701d0986e44aa0e922839224d4fb2d64fa63300960f00b00014e5ea4fc02a1510d414b2491472f73d301814929c07418f07107e22112a4a607d2d242330000114d4f72fa0084d406528a0314ce0b23fd1e300512b,
0x163316000004f32200960f13e00063316001760f13e0001df39400060f13e00010722202360f13e00002b39311a14e0e200060f13e0454003910940050996e55ea4fc02d2690931e600014e0e24bb14b1d51732f81510d130416a3010be2fb0a82f60a724d0f424b3070753211761e540011f3fd0663f701d,
0x11e22990933d307c0290da46d15f3700853630412b32cb2bd0a20e100439407b3870222fa00817213d30501b5eb3912fd0202f701f1052214ce0b21712204d90954010454d10604cb05c02d42d09400509301404f32263316014e0e260f13e02b3931df3941072220000983f639500663316000012d2b7002,
0x14001736e62652bb1982b51152b10fa5eb3913ff1b23f90643f518602d42d0940052bd0a22b203f3f639560f13e0000984001730924fd0822944d928e38412821b2dc0674b03152e10873000012d60712d34e84b517c4d40653d90bd28a03122807a4aa25507018f3fd1e32b94db00512b00803c0752a31dc,
0x10000740932bc2e01712004862dd2d76e90131050f71010bb10722200028f0fe10238a6e82b400803c0920052990d70952205eb09917013d1736e60000980714006e704a4d30792fe0ed3fa1433d61942b63782931572952610092b62b807002c3203fc0100924fd2b203f3f639514e0e2107222000098071,
0x115f00402c29008128b01a46c0930030420070352940b40092b42982ce28e42c5eb09917013d1735252e10872bd1674b517c3dd06930501b3000014d903a4d400a3fc0100920050950454006e722807a07018f14e0e260f13e1df3940000980744fe00304d5fb05120d12821b04b07704f32214e0e2633160,
0x109200528e42c0952205eb0993f639510522102d0910744fe60f13e1df39410722214e0e202b3930000981716ea4c92fa0084ab0714ce00d2d76e92dc0674b03153d90bd2b90b539012310440c4870612b30a938a6e810310e38c12c2b519320116e3d506349116f2fd0200ff1aa2020514d13751d74f802c,
0x12b203f17213d1716ea0744fe3f639514e0e20000981e71051d80321000131dd3620ff09610310e1db1f239126338c28c4641c71d74f82b40c602602517303f3d41a62b90a102938c2b308d2fd0203d90373d30184d137528b01a1b30493000012940b42fa0082900810092b44d400a3fc0104ce00d003042,
0x11762b80002f63240e83f86ed1762b80002fc26a3071762b800024b2b93210981e70000751e81e50981e70001762b81200981e70002f832311f0981e70004006ef0660981e70003fd6ee0ba0981e70003f86ed01d0981e70003f76ec0430981e70003f26eb0454004fd09400509300d4cf0082fb0183d208d,
0x12fb2230701b70004ab6f21cd2fb2230701b70003d343017b0701b73012240004b16f117a0701b73012240003d942f2f80981e724b2b900017332507a14e0e20751e80002281e918f0751e80000701b716a4006ef1762b80003046f00be3fd6ee1762b80003012240a83f76ec1762b80002fb2230a73f26eb,
0x122512d2b724b2b91733250751e82fc26a2281e90701b72f632414e0e212b2bb3012242fb2232f832360f13e2dd2260002ae28f2d90086f34bc6331602b92ba2dd22600012b2bb08d14e0e23d34300002b33960a114e0e23d942f0002b92ba0ea4b16f12281e90002dd2260e94ab6f22281e90002d72251a4,
0x10cb4a61a33cf11263316004f32212d2b724b2b91733250751e82fc26a2281e90701b72f632414e0e212b2bb3012242fb2232f832360f13e2dd2262d72250002ae04c0504312e50500033b012604b10829008128b01a0030425eb02704d1c93ae16312830e12710b2d20cb4a61a33cf11204f3226331602d7,
0x110b2d20cb4a61a33cf1122af13902602502938c1052211df39460f13e1072222b33962b92ba02b3933d942f3d343014e0e20701b72fc26a2281e912d2b724b2b91733250751e82f632412b2bb3012242fb2232f83236331602dd2262d722500002c28f1026f423548228e20205004a00312830e12710b2d2,
0x10751e82fc26a2281e90701b72f632414e0e22b339612b2bb3012242fb2232f832363316002b3933d942f1072223d343000002c28f6f50321d91051000131dd3621d70b80ff0963912632941113b42411b30495eb0271db1f24641c72b40c63d43d44ad19c2d96f300913405043104d1c93ae16312830e127,
0x130122412b2bb2281e92fc26a0751e817332524b2b912d2b70701b714e0e22b92ba2b339600002c26b0b31026f43912632941111b30493b424100913405043104d1c93ae16302602502938c1052215eb02712830e12710b2d20cb4a61a33cf1122af1392b92ba60f13e2dd2262d722512d2b724b2b9173325,
0x12b339602c26b00038a6f712d2b92ba02c26b00039050005102c26b0002024ff01502c26b0005eb6f601a00942e28a22a2951273aa1a13b50b648323504c43120205005123d3af10f28f6f50e10045eb02712830e12710b2d20cb4a61a33cf1122af1392dd2266331602d72252f632460f13e2f83232fb223,
0x11072222986fc0003946fe28248d6f82945020002016fd03c5eb6f60096fb0002986fc32739050010450100029450205702c26b1045010000096fb40502c26b14e0e21072222fc26a0751e82fb2231036fa1016f900010450108b38a6f70001036fa09f3905000001016f908e2b92ba2024ff00048d6f8101,
0x104b4322dd2262016fd2945020001295044016331600751e83012242281e92fc26a2d722504b4320001257032034917002e070200004b4322872281e94b47010002e07025733046f00701b73dd6ff0004b470116f2024ff2bd5030004917001bf14e0e22bd5030003dd6ff12e02c26b3946fe0002bd50338f,
0x123d2d72253af70505070400070613a12d2b712b2bb1257031295040003af70538e63316004b4322d72252dd22612950400005070400304d0b605120d3b412704f322
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  size_of_unsat2 3 5 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_2_1_0]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_1_1_1]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (6 : ℕ).testBit k.val), by decide⟩
    8 (by rw [eq_0_0_0]; exact lower_1)

end PEqualNP.Outside.V_meta_126223__k9

theorem PEqualNP.Outside.V_meta_126223__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294091146077925376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294091146077925376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126223__k9.upper, PEqualNP.Outside.V_meta_126223__k9.lower_0⟩
