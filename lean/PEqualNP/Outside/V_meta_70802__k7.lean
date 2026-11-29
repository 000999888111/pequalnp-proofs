import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70802__k7.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (16927037485566453992 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (3941264104 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (60136 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩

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

theorem upperHalf : HasCircuitSize 6 f0 7 :=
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

def F : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f2) (List.range (2 ^ 4))

def c_Kw : List Nat := [
0x1a4400001ed001ec00000001eb00290000007a800a3c0000000000000000010924a3800000c0000000000000000a3400000000000000000000002fc817a4000000038800001e8000800b0003868c79e8b00000001e62989400000294000000000000000000000000000a2a89a2000a1c00600280007f00000000000017f0007e0306d07d7ea197da1400001e524c7d1f000001e40000000123000a4044000ade37880000000001e10d1e02f8000000077c0000000778132f41e0012248520184000017c28ce05ee840000000283002820009200000000000000000000a06800000000000000000027f000000000000000000009f97a47cbc000000000000000000009f67c00000000009ec0037c005e4000027a00279479dd2887b00000000009e1dc5e000000000000000000000000000000000000009dcbb47400000ba0027600177180a176c4d00000001da765d80011c0000000275000de1b0470cd76374000027446d1a000001e800000005d455371194611706c009cdd72e4465d1165cd15002720000000000758000000000000001140000000000001d50027100000751d39c26f0000000000001d29b800000009b40044c0000000001724486b744000026c4466b9a97100000000000000000000000007400073c79738db734a04403a43c00000000026973268001700006a17d6f5b8000000099e664396d72c005b10d5ad6a115ca99569431c9369c80026498e625a0000000071dc600261714009800059d0b00000000000025f000009780059800001659749f000007125c96e5a0000000000000009665895c5e001c34286942400708d995a55950b81749e2de53706521e2510016458d6206800941082d8b5700680901d0700b024020180701403,
0x100196000000000000000000000000000000000000000000000000000a60b654000000000000000000000065000000000000000000000004e0ec1bc000000000000b5800000eb0c000214000000000000000002a9372640000000b54000000000000000000000000000000000000064c43001360000000000002d4000c50380019000b4c000020ab4800094ea2100000000002d10000000098060003a40000209b400000000034e81b8000000000000000000001531135000000000000000b3c00124e7b38e6002cd4d1334c93100000000000020881e068140000204002cc0000000000000000000000000000000000025c0080c0064a020000000000b2c00b28000000000000b2400b2000b1c00000000000018c00394008060000000646c6b1400b1000000000000000000000000000000000000c300130b0c0000000000000d9ff2a5900012f000004bac263c00002c100000000000d6c01892d638000000025abf39000afabd7fabc000484b18d632bbaeab97f4007f000ae2b77edfa7e5f8002b6002b5ad2b3ac80000000000000000000000000000000000000ac40062d8a00000000000000000000000007deb00000000000002af624004adf600000000000000000000000000000000000000000000000000000000000020ca80012a00000002aeab400000000000029df57d0000000062187ab2abaa8000008200000aa4004a400aa2a7a9aa5a92a3002a2a86a0a7c00a7800000000029d00000000007ce9c00000000000000000000a6c00a68000029938d860000000000000000000000000000006140000000000c2001f200000a61f100000a5cc14a1f000000a580049c0000295002946100060d264958200181000957be937b80000000a4800,
0x10000000000001530000015000000005489c1d80000027000000007514c002bc000002a19e3100000168000003d00000000591480054400000170c5ad00000000fc00000098162b800000001d3130003c23b12000008c00000000c44cfc40000000000000c3c00c38008bc0000000000000030d000000000000000000733ed50001acc30000030b000000030a0022e000000030953e2d000008b308000510022b000ad14000c1c00001ab53b060022a0000000000000000000000000c140053400c100026c726ab03000660014c00058112298a000000fa89e26002253e5a900038c088d0004b15c00c0700000562314b0014a6a149001481282e2b2ff3e22433800bf9a73dc00bf420bf00000000bec0088c0000000000000000000000001470000000000000000000088afabe44f0014633400000008840000000000000000000000002f8002203d8000000087ef7001a600000bd8f522ef53d0000000051400002f400000000000000000000001a50000000000bcc000008a22400000cc002f2000650b400002f187800bc000002ef3cc00000f20021d0008813800bb9a45114350800002ed8721b32eec2ac7168c00baeea5061a866e900000862e800000500004fda24f800002e70000000000002e600217b94000000000000b9000001a100000001a0b8c0000000b880000000000000000000000000000021667c0000000678000013db84000019d67215b80000000000000000000000000000000000000000214b7c00b78000000084c874f19b0ed9a00212000f132add846dc002db4ec00000003c0c932210b68efb653a31d9983e0e001983b80000000834c62180083022002d8000000287008400b5c003b4370013965c0026800000000000000000,
0x15824c000000000000000000000000000000000000000000000000000000000000000000024b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a00000000000000000000000000000000000000000000000000000b4000000000000000000000000000000000000000000000000001dc00000000000000000000000000000365924000036400000000b39236357cd76f400000416f15e574d62c800d8907d86470036000000000000000000000919bb41b5f915050000000000000000000010244d7b5dd735bd68004135990e429040000358d5f5600355d535300352d4400d4000000000000000000000d50fdba9023f8f95cd3e3dd3a3cd35b9d334b56f4ad2748d1f460000000000000008edb86ddb6d15034090156b44d0d592c500350000000000000561b56d1b3d0a3a8e4d33fc91d0557d0012cfc4c08c000f832cfa38cf6370bf3ccef3a00000ce738cdf3600000cd4100100f003343f80800419ccf3205331003300000000000cbc000000000000cb800000000032d000000000000000cb000000000032b000000000000000ca8000000000000ca4000000000000ca0000000000000c9c000000000000003260000000000003250000000000c93230000000322c8720c7c00c7b1dc700000000c6e360031a00319240000000000000001b2c6317000008d40000000c59b1c54000000000000000006c0008d00000039171560000000000003140000000233000003f400001af2c15500000274000008f00000000d25500034400000d016e32000006b80000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000368d9c00000000000000000000000000000000000000000000000000000000000000000000024f6fdbe93800000000000000000d9800000000000000000000000000000000000000000000000584d89340000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_Sw : List Nat := [
0x12e67dc031561185d40f972000ddc3837c2e276c031561183700f914000ddc3837c2de70c33a881a80f9448000e09c93a2764f05e4760012ae41c5a8b4040008df8000303b0c10450006bf8f2118f65dcdd0061ac558460dd1902dc910596388a4eda14386005229f052e6e89329520a60d4a1e51a0c841fb68516000d790e4225dc049bf386850eda29002001229ba20a0080c0ec304071501d7448a7c8c94953c36c7b93e59c01cdf9f73f07e4fd09161e11405236522bf0b99152e44500f8062acc40003770e0de5bdb7f70ee52ceaa1002000da0d85b86e8828020303b092800e3cc3d8b80441483107aa0002000d9a390ee660828020303b092000e3cc3d898044148354fa0c032004001b24703f8010181d86040071e61ec440220b53c07150aa053ea7800212a68b3833a881a80f9449fa3f27e0fb8000e15fcbca911a8a2433a8807a0291b0310001c0b71702e45d1392744ec9e38f9bf37ec6521b5d6b8d6dad3596d0d7944800564a2d9ba890009fd44336512000bda3666aa240006f2ac06d8c15602212d4589c6445706a8b100ac4867ad4642161041bf632d019fb3e05c8d9442915fec700078751206d8c156484d5daa3685126b5900d55222c57f8056240a56831d0b0b3d8e000f0eaad4401b63055920b566a6d45b428835ac8058aff00ac48d72d56461d104b1e001e1d54a9111ea440db182ac901aab526a0d3db432800ac4812ace46a54569b1f001e1d53aff65ebfc003c8650cb97f80078cc9d96aff000f119332c5fe001e1b25656bfc003c0648ca97f80077ec8d94aff000ef1913285fe001ddb2164ebfc003b8640c997f80076cc7d92aff000ed18f3245fe001d9b1d644bfc003b0638c7d7f80075ec6d8daff000eb51aa355fe001d5b1a676da0002b5632ce9b4000362c619cb6800028d893306d0003142ff630c8d1ab12670c797fb346328647eb1d41a04c17236678c859031c634003ddb68,
0x1446001bb9770e24f4008004c69889e80227e4f96700737e6e80071e010c39962040020005b85c18c1acd40972481a06485f6043103187d0eac782e886174c10c91352fe5498f840036c60591bb2ba4ccae1321aa4c45893000ac481db1a3626599428b0043580c125062002d99770e21a95737b6f2dfdc5b943040040025d1b04e8ec2282ca6793d22d0320842a1a700c5586709127cb3803800e3cde5bdb7f716e50bb86a00a4947620440a81903aa10148d8fc1f73b670c92800686df1bbb796f6dfdc0387710e2dca1763020291b2724463788da282f08b40d1a7000d0dbbb796f6dfdc59760e2494740a30b2c702001b6306ecae95c1aa2c4001ae54caa1552ac55d6e452924038608929243020010951720e0052790716a0008310e82659c008003f441c5a8202ce7e42281f2f61cd8d0062ac3384893e59c01c1898011eca01fb68516000831770e0014d79a103849492181000849085172ce07c2282024a071148b61202d00315619c244d09670048500c22a59c01c003770e0de5bdb7c704e50bbf1e42041d1c0062ac3384893d2ce07c22836168001bb8707285de9a9070068a8010202480d82281f00c558460dd418060f78006ee1c1bdb7c2efc7a0941901082906a29004b656c00000d0640451d628830031566069d96f05d1ee36d060190001c1bcb822ee41c04a1403801cda1b33640038f21021a7e9a080920e07003a394700038f21061c42cf293d59c01c0100916a4fcd0a61001c798732c2126fc9eace00e008048b427e684b3800e3cc3996107374004ab9c438cb954ea8061aa418b3274beb8d4e27e618a3d8a3260046fc000185c0a613c22a00c5580f9ba0148d87620440a81903aa13ba3ed1a9e02a0c6cf20ae63a7946832130023d941f83ce271911f72fc1d58f1db3862c8910596380fdb428b0006bdbbf1e4227e4031564547700f973000ddc383882ea7e0031562967680f915000ddc38380,
0x1188a2c02b12446a14bf06c508000d62ac702c644f4b845406d8c0a40b4c84ef030636000d61a234c6b8d50a144606d8c03f6d0a2c7017d3cc2399117c0c00551a8050eac798900035827ae232097283c1180f474d1000752078909222402867680523608c0c8260650340b4031560ae0d5221ba1f0003a934c6fa6b1c0ab06f05da409b40083c8b68700882243c000074d25a7b442766cc05236372a2423032098194c780d0e8c785c94c584108a8b1f00c3e0ab04a25805c2c31c5160004f9769029e4d91a93b40343a31e51656805236370a24ba8dc00027cbb4802f09dcab81c00e55cda1b33640038f00821a784f28130de3010785c000c398a80521659c0e0071826643401e0a4c787113c13c380a9b2200ac48180bd1da1dd8d8d20122d47f04b000c38521ab00a4245a1671680008741338c2400e00718049c9c9f11e00040001316e170630681920080000662ac6402008388005301c45c8a38d7b2638cb98f580204059d1401827c0001501e0fc26d8f90700e12c0db1807eda14597d3c27a8d832700a1658e3124465f0001ac96b2e587a290043bc5b02016800187b1500c00a8b10745006d8c03f0b2c71b428b2f42358d1e23c21800aa350006b25a9a461e285118082de5c50f10f1105b879000288d25a6b5562a4e81ea07046a9952aa4546a880024861d52d030bc2681007da350016d0d68a540a08d5aab4566ac958800490cb6b41bf00c5581681a03e450003780e0ddcb79bb1d88f51f23f372a24000702f26e8761fc0927f42aa013221c80523623c2ec7d079116068168006fcde0bb38e6f41c036982002000ab85c41e3002eadd3080038f00862ac6c0290842257000a580b8318340c90ba2180010e62ac658d80327c6080f8e70da77ca831b1864d05e0fb46a3a44187c15cc747586e1003f191840036c60591bb5985749995c264354988b12600158903b090c68d8996650a2d178914080c46b0b8,
0x15609f06700a46c9d07c0170b0c71b02bd48caf13db0b3268c99228b6beaec9105519c2540009f62ac6589b7a692d1d3e93f0148d8dd0460641580b8586381302180d0e8c785c8710845458fa8b00c5580009f0d85d83812200c354ab05529446800315632c4dbd5832ee3380db1807eda1459e20a2c70f328a2a6c880291f624338301db0006b0d5121446180ed9e30ccc741f91f6d0a2c001ac3542846701b6300fdb428b2f42358d0a40b4c845f85b64a38457b230c00551a80523ec4867000358c3c900026c44fd4908f6500808380706c7180004b5061cd8d1db1f68d4001ac14a47d148516381498f00061e6b04f8ce00a16451b1c6246b019b1b000282dbb476926b4488062ac33848a0403e1141b1c60000080c0310005dc38377008e50040b106c7190209119c008eb8003f437446176296018ab1c33c82b98e8183428e0ee9e02a0c6c91059638a18a931f30023d941f92f61cd8d0312fa2c45901b6304849011f50e6b59017e0006b0d54b13b60042e0c80d06680010e2184198a31801275c0e00754075d1229f2325254f03108a07c6d8f70005ddbdb796feddd080040d670cf51b064e0158901546a06d8c03f6d0a2c9092023e000d61aa962290bf01b6305f83ab1e2424808fa820e6c68001ac3552c5c08a51620291b1ba3f079c4e3223ee76ce197b0e6c68591220b2c700db182424808f8b15a20158901546a1d006a8b63c000d61aa9625d9c017d002784b38b4032084e20850127180004b000c64521ab61cc418a97c04041c039c60001146693d388060188d6000c64bbb150e2354a3113010768110f23e67d0439290c81a42f04d0681281c82c06a15d01a2e32ac55938d50628204b85f086a2c0014406e6b0bbb154fa1adbeb812ba004f09671680641081d388060049c60005e846b1a036c601fb685165f45f85b64a5f03001546a0143aa2a63cc48001ace3cc55563816322786a81b6305746aa09,
0x107a018ab31f0240551a80526039945b122446995b9152284800027c4f6dd9879730083ccb80a50b4c84070700880480aa351121e00400349a93125a4a374450138530841c45ca8b63e0013e75235a1ac5096f2e408c07b65204404801592ae2483331d49c0f9449330660c18da0700602c1300d0862818f02b11c0bc560e433a591910c816e0040003d4b69692cadf588c14bb8a919ec84d980e0220401e0170ac1198e0270a61083891c516c7c0901546a0013e27b35a024358a12ea4c4040030bc4c400752694509a493a0784f0a01570085048682c0720001d34669a0f09e9330083d4890be15ec8c16039010178988920cc580df03e51281c0182b11c0bc278a16443202e1b301c0440803c02e1581931c04e14c2109a25e84d2bb1f0240551a80b04c0342b8a82764240080007a7052aa544206391291b0480a58ea8b63c0013e27b35a024358a12e64c9342ef008bc0268080065b800752694500a13492740f2261311beb3420073634002d91ad14a4c033a882b6451a723c69a8ed448004f85dc8ab611f00013e0712280086b01804041c0383638c0001884519a4f4988000e25e07c0840fe271910ea60e1e82011f00ac482c0171f05d40523622a4509803b090334c031a516c70000712f05d89880516430cd381a6241600b8f81b8a2d8e0000e2280b793040a47c005b414a2c8920b22604c499133206da08f89735011802b12076c686882f45677145b220001c6d997522a490591302624c8999036d047c4b9a800ac481d84819a45545b1a2ae0c9230000e25e0bb1732280291b17322a5c88a0002f05da3d9800148d8dd1b82b41e82820005e3459128b0340b49123c5120004fb780e09dcbf00a46c6e91db4a690d19a2a890001c13997d244124c615b5120018889f6f01c13d97b27e0a828b1c03c1498f00c5163381704b0da6b05e921636000d609f626d25a397a0cea201f1b947e8f91ea89488000d6752,
0x12280013e27b61c6b49da3e1420dc029db0467d0f98004908f923240aa270c0e007490d8c0071e2844ec0290741491908241372040438a61660f41e017094184b3a8b6380013d94261c6b49d8a106e1ac0290b360070039f233e808a78bb3e0b68c72252360291b03e5124543c94a1c63b43b8d21fc0f40027c4f6021bd37e71c1acb717400a424d41f633c5950f8be2a84dca70de6461d8009e12ce064109c40de1841b84602e160540651400291b03e5126e4d400434e734871a128c44cf61b064e5ec0d02d0282b4091b301c0440805163809c4db1f46a0343a31e51648802b1222a450049c60000f40027c4f6c38d68a4276280d689003801c60127272614ce0013c21706309e336008049c6000214d683d0c20dc190170b0c70720501420bc68b2228a104aa8281f42ed45b250009eca130e35a4ec4f86d072c40b99b93e467d5807603801c7113c13c348008003c2314b381904260d05800e3c5098713b620c5590d6200a6b4c38ed0ee5084880c1161e50e16d0ec004f097543e2f8aa13729c5e191819042008429320127180003d1501942600d0e8c78720500f40bc68b225160013d94261c6b49d8a013e1b41cb102e26a10aa9a3ca7d859800e3c5098713babc01485975120070038c11e0388c299c002000f0a5c13c66c0071e010c65908032640158905a14a3ccb83210a402c4410e0105d49913163c000a214235a2901e9a70148d88aa4e37c6f5269ba2280013e75228668402b1211a288a010b63454c15a1e2e2c88001ad1480f4a097500ac482d0a51e69a99085201622087b1e0006b45203d27e4c802b120b429479a6964226c139a439cc7c001ad1480f49e93144074546313326c2564ae14bcc909983306002c1300d0861318f0080066f46b95f3660380803c02e128308ef13ac701385308426897a134ac004e02514a08387194a0f20291b03e5124c4991720220300b31b0040601010700e0d8e3000,
0x10085108804d0d20001d03c692d48a0964008510880a54622a4a69776420b04f9571248c0120f931c840e0b1d366048568142f6314b1a352660384880c0aa38d071c00022747786106e1180523635a6ec1389b63e0bc68b22144c44849cd02e1608413b2360080c02020e01c1b1c60000f4031142ac07cc003e5124540805163869c019a102202c2931e00ac481d8482e6a2d8d1200009f13d8a461e391742a70ec004b219d1c81400101804041c0383638c0001e8041121e00436637a35caf83e5123f499a191220ec241736340304587900c450ab04f0f4a2c900004f89ed8783c692d35a7b8968441885171376048d980e0201458e027136c7c978ad0286ec8a28b46a0013e75235addc4f96f39a0040003d2c8674720501422747786106e0c80027b0121b5beb8920c428b99ad4501841b8320148d81f2893765cc0b858002708b10c52f6050568123660380805163809c4db1f46a1a0cd0020740808380706c7180003d2946b4d3803342044260a00ca2a00687463ca2c911152280013e27b35a2904fb1823608c07882196628c4945082554140fa176c940200e0580e40585263c2c07f9571248c01222623648945b1d34204028b1c2c00291b1ba228454978004f9d48d683c13ec60b81742746b40400334293125a4a3744500027cea44e8b792f04c0342b8a8016190410c90d01d8009e13ca6110912f134108298271121e18f9c542cb2d171954687b0a311364e018ab1820480a58e81404a4541403864a0300b31b5164500100938c0001e86f3b634c021a739a438d080e0221c02201202a8d58f1ad0009f13db0e35a2909d94a04629c3200b04c0342184c63cd900e00724c65c7194a0f20291b03e5120c82b017078040439c301ec70dc8901020840c9a20880480a95c1dc2d8008003c20f4d81a125e268d40095ac5c80891c0e2108298271121e18f8062ac6081202963a05012a3522a0a01c3250180598da8b,
0x102cc6c17a0f0d805c1e02a6381082987e242c7d4580063227850839275d49a3314640c68d61500148d83591c0641583d04f1721c400178628e25beb830d64d0052361a8a24358460641580b83c054c703d04f05e83c9906c0342ac031bb0180598d9432ea03c69a1b490070038c11e0008108193de830378b62f8240049c6240004002491661d8a816b03a12c0db1807eda05205a6422fc2db251c22bd918602d85582484719c0480ab333944d0380440280951a805624a2c003191482781c93b38208d55aaa0009211f24648153cba8013c25d51d21b55e7a05a0190420080c1320127180020f05e13c3d00a46c3514486b08c0c82b0170780a8be12003ac700d0ab00c6ec060162866185e8306365b0ab04908e3381733d2680501286c036c601fb6851604838044148169908bf0b6c94708af6461800aa3500ac48003191482781c93b48e540ef95063647c0034614a7002185f2440343a31e516000358700d8c604f9bd4e6c007c0006f4d18389bb33a56cbd84e001d498c34d692d29ad13a07855ced1b636e6d4ab8006924f09d34aea40f0a019d008330e984d0d20001d3496b40f0a097b04603c410cb314624a280409c0b01c8b01fe003a931869ad681e13d2b60342b8a800c558c1024052c740a0252b60a01c3250180598d8f807ca241301e2f84800e81546a5ec90b1e00ac48cea8b000290d627b35a018ab1820480a58e81404a8d4ad828070c94060166363e01f2890941840b83c054c71458003569ec50b142f6050bd8f807ca245681d2f80782931e2400a828b1c2428d5458001486b13d89f33a050bd91415a074be01e0a4c787202a0a2c709099d46aa2c0027b4f82904f9752ee0107a91217c5509b94e1bcc8c1603901059052a31152534bbb2131c038d380334204408051638104aa8281f447891115228a2d9294a1c802c2931e0009ed3e0a413e5d4d699d008330e904d0bc0001d03c692d689f98e,
0x16246bcf4a213a80109883d1b20399328b0000e3a913d35ac646a00a46c6e8d49151402842784c0865c8310ac05e23815b22516003a91ad6a8285c086b19cb9c72930080011238000700ea231ad14a0f433a8806a0f4c7a001580bc4702b1141a99112e0ae0341300b0580e40213101cc780315630409014b1d0280951a8310500e19297d3760300b28b0660c18d8056240001c75227a6b4a171f13c2905f9cd38200c0890d2820cc1831b46e3302085b64a01589121096510003191482781c81b268351448170780a8be31c08414c3f0860bac7c0314343aab01180f14a09014910028094b486a05e83c9900201271800018042064e11200f61998e81d0d806d8c03f6d02902d32117e16d928e10c00551a8b0348bc8e70ff3965582a895282434670be15e0b8370f52245d4e99ae6460300b31b00ac49458006322904f039e3c510eca271f0001bf34a0e250cba2eb5505207c0062ac2b0311a5254001bc0398911613e86c71290c881d943aab5138f800c5585606234a6200037e07313a2c27d62c1b19038948e294e91c12866185e83063608c079025e84048015905c998be01d02a8d4e11200f61998e92114a5108805a642015890006322904f039e3c504e98885e2368ed1b636e540e082e3a60018c8a413c0e78f13c2805d4c30bd060c6cba80f2b0540a1a65010748be01d3844803d86663a06d8c03f6d0a2c208cc39a7040182e148169908bf0b6c94708af6461800aa3500ac48003191482781cf1e278500a11d301000cdab420004eba913c280904a80013c23609d0b4004024e30005b654000319149c79871ab62c418e11e51823c0008003841a064800633c7987106006540a802e2642182e802276420638ee16c0018c89e1420e49d71e68c6b18a1073a4020e99d20004e8a213c285178e699d0680dc3590d25a3e576941220510c81aa15233d9091530409014b1d0280951a828070c94031562686e8dd80c,
0x162a2783683d2ea91c8f80007a294b890e34e00c170130746081202963a05012a350500e19280c02cc6c02b125160003831862a2783683d284290a30080060b80983a3981a42f04d0201458e03905802c3c08904e26d8f92103c1498f00063027c1b9440148d85087a0005e0bb16e2e9234a18050ea1f58f31202a0491a80069ad144f1ad2269e5158f8000d55c48711c280ca3113008038380442820884a8550180598d92d1f209014b1d12c1c81403864a2d4fd9a60900ed8d0350ca17c0682608e1240a02546ac393f9954687ad0b1c50027842e0c62624e40100938c0001892007443593a8b00c418d69561c20148fb120a407890b1e22a000d631862a5dc8709f0583380204e21c00cad957001d498c31568cd29ad34d0784e8a09cd2de87066000288c55ad13c274d201c90e010724b412021643c6c94021c220001ac684d341e8b5038300938d20122d4900fe664a58001aca3a424988010007840983a3344245a12023e484842110006b18c31500a434068430be0980f17c23e4800e81546a0f490b1e516000d60a12ee1ac708170ac1ac1e02a638a2c001ab1425dc35b1407a0d4670950aa0300b31b3a05c57b0650be0341301e07a1884512163c0148fb12516003a91ac13c0dd3e9770db1606a02301e20853b43252190ac00800673016133346003a903768c4e8a003c630d346702f0a047507932004024e30000300840c9c20624803d86663a0740aa3500a47d8906c242a2c001ac13c5dc36d906320f43283522a17c6a1820480a58e81404a8d41403864a018dd80c02c0cc1831b2ac3384506a01a0980582c072c7802b1235e7a5109d40084c41e8d901cc9945800071d489e9ad17e004f08d8274761130771da46845819042150168020304c8049c60002fc6d0b81ec1201db1a23a1403111505e23815b2230409014b1d0280951a828070c94031bb018058198306365586708a0d40341300b0580e58f005,
0x10040811403638c0002281f00c4f4ab08c1ba6046f87363425c740a30b2c70731301862c87386d3803a44187c15cc74620630fa1d58f13613024c683211d42103f89c6443ac370801f8c8c9c09912823d9404023e2a14590700e04c1d0006302798a8c00040840c85405a2182e8013c2024e30001703d82403b6342cc3b0820c86687994105c04c1d0ba2983082105304e5002384912a154968f912c1c8ba94622a17c8731f30409014b1d0280951a828070c9406016636c18a68a919ec85459b500ac480031813cc54520a801000c7990b390364e3a180085780721740c03c171d619a1201db1a1f063cd200d04c0798f0420a61f84305d63e0bc470e03386140e00718049c480013c217063131272008049c600004c9003a21a484543225160018c315148284361b52866e85c87114010c278062ac00036176702e0dc487031e528b9986280410099036d02083219a0240551a81e0fa3cc2403b2820444906663a1042db252d0690031bb01805945833060c6cab1af07428846b1a000c618a8a41421b0d68a82b4a2433a8815063c9717d0148d8dd1bb01805819830636280260432e40d42b80d04c02d8f28b0220018c0a12ec6b435b4c2d0668ca800630c55a2346694d681e34f69a500011bc04041c0383638c0000996834e724a000000c290d6b4207a6bc011bc0740808380706c718000312d05005108d63469c018223340480aa351241998e8410b6c94ca80b04c0342185f63c6188a8063760300b28b0660c18d90e2ac0018c31514828436177348110380042823f427000630c55a2346694d69a6836078668670fd3461e0e79a41120018c34669ad3c1b9950842686105304ec7d458001429f4d686b69c6180686506a09805b1e5160005086d4fb210d6b4c28c768db1b736a003a903c2863cd35a7729a6081202963a05012a350500e19280c02cc6c799903542a467b2100ac49459a105c04c1d1462e200038318,
0x13088482e8860fc14c210711720291b1ba08c0c82b0170780a98e04c0860341301e63c018ab1820480a58e81404a8d42f828070c94060166360f81728b63e0148fb120040e8540c03c2024e300009648490000630278d603c14a2987886904603c81101200294798441621c0940aa001d498a3786fc1b18b27d69ad25a23207120f01c8b514c70c079501e217804003001d498a3492840e49d23e2785005282301e294e58a71960e48806a160003a93786fc1b18b27d69ac81c483c0731211f13d162020018f32167206c9c7430010af00e42e818079200666ec06016060c6ceb0cd0900ed8d28b1f0003a90a10e20f81f28920c3e058800630278bb85f38603c6995725a3e41202963a2989486410e0d01b86b02e0f01531c0083580184709205012a3512c1c81403864a3cc9980e0442542a80c02cc6c5a9fb34c1201db1a06a1942f80d04c0798f28b00c5581e921198014633121804540031813c5dc380b138603c698ce13e0b0411290c821c5b06b00c558c31950083580191308216d928f326603808833060c6c589150be6bc1d0a211ac68028c6180c480031813c5dc381ad198110381cd198000a23446b45089e0391ac05c1b8340780418e28b0002853ec8035a1b5a40b60860341300b63ca2c0315628c00050a7d9081c0d6b4c1620040001318e4250889d16c3b800318628430028a803e1141010700e7180012502631c5893d30237c39b1a12e3a05185963830c590e70da700748830f82b98e8c40c61f43ab1e26c260498d06423a84207f138c887586e1003f1918e62604e04c89411eca02011f5162a000318628294632141ac6489a97f2a4c7cc08df0e6c684b8e81461658e0e626030c590e70da700748830f82b98e8c40c61f43ab1e26c260498d06423a84207f138c887586e1003f19193813225047b2808047d459d74a62dc64000630c5052809150004b310a3405e4d5a0a32848d19b250ee6608c949,
0x19743e4a8b1f0016f84f89b136c7c004ba13e1d43ab1e0012e45282604cc78000a19716f03a07463c002de09f0a41498f00097027c570ae63a0025b0a50520a58e8001436ec3306663a00050cb70b21658e00096a2941e03c63800050cb4b701602c31c0016e04f8510a2c70004b413e0580b31b000286db830060c6c000a19663acd631b00027edbcb31d43ed1a8009602941282546a00050db502a0551a8001432c4568ad46a0004fdb59621cc39b1a0012b85283b076c68000a1b6623446b1a000286578e9270a2c005d072a39ccb28b000e52e8828050a2c005ca71e3990528b000e3ae58d9326a2c0038cb923389ba8b001719c58cd1d6a2c0038ab8e3307528b001711c482f05ea2c00388b8a2a454a8b001709c38c626ca2c00386b86310c928b0016f9c1842084a2c00382b7e30c6228b0016f1c080d01aa2c00380b7a0901228b0016e9bf8c01d2a2c0037eb7625c4ba8b0016e1be81702ea2c0037cb720300628b0016d9bd8b91cea2c0037ab6e0500a28b0016d1bc8b5186a2c005b56f01202428b0016c9bb8b11cca2c00376b6619c33a880009e13a27a4e49d93e0a8242000d21a635c688d41ac354028052360005e0ba1762e05b8b900500ac480009e148280030062ac0003806c0d417ca517330c65482013206da04106403c1f42403b19c27c160041ac00c0901508216c7993301c0cc181af07428846b1a2d0018ab1820480a58e81404a8d42f828070c9406016636a2c1f011150014630c06240018c09e14a0200196b03a0548621a08e2ac0d00a46c6e8230320ac1302190f1100d4b716d1e40d033a8835a4b0c684a02e0f0150c06384b82b80d04c0798f0062ac6081202963a05012a350be0a01c3250180598da8b2fa0f81704b2420148fb1214a0018c09e3582a0040030d2178268390581d8530870080385a87b0cc0d41a04715606833a8835a4b0c684a25c15cbe82f11c380cd89e6443cc009e5,
0x12bc3e02f8a50ae0d4440da104090290062e23c8b581846e0213810c2d486937a6e5f00013eb446b40f4510a235e5c47492103a2b40003d622018508f2304300330e60b62e418006074150a402d16a078b88881b42080027d07a50d8886d14a3c8b782a02c4841a037368088058ae04818c440da104148060510009f41e9436f01b4bb09f074484058ae03a1cc0301500029188b4cb6a079021bc4c8ba4d7a715f67b8929a70060b80983a242078570a52e23f40031810457c029ba228478978bb1f4398870412a20200189f07232c411045a41488d83c22a548960f3016010a21b301c0b80983a020058138750241cc5a953242078570a5000c601e0fd2b602c6b0030241cc5a953242078570f31fa0102714414a0018c03c6b44b0ad80b242078570d600611c249512a43cc0200e0444b0a20a5000c601e3782a6104870e60e4258a892103c2b8528006309f5ad95237a17c7082b1a04840f0ae152424528006301b0a88053744c44781a05a4b45403f2444548d92103c2b8590482fa5f852914000c61bc27c2580dc961b20181440009f2ec1b53c83f07eda1458001486bca6a436d0001589af20640db400055e6b4a33586d0001569ad282909b40005566b4a02416d0001549ad27a901b400054e6b49c9ba0009f438179270d31448000e09e4ba937370a24002772ea4d9a5a890009d4ba9312b4a24000704ee5cc973495120013a97325ad1d448000e09d4b888f11eca0004cd14a4a4d8b280017404f92762eca0004cc13e49519b2500131852838070c94000a1b9616c2db250002866390f2aac940009fb9731c87232648002e409f1f83f191800984294869ae64600050dc715e2bd9180014330c859546460004fcc3b8e2704e3220013045288e11cc88000a1981710688d1644002e209f21254d9100098027c680d06420025f0a519e33d9080014370c2d05a64200050cbf1f65498f8009762942985363e00050dbe,
0x11b41c0531c301e34cfa8f410e0108d08b1703d85888d304300330b502a3982d8b906017c1f18600c6cc040031e65ecc704e1442fc0d88207828c760110009f5a235a6206b5aab491422e4750330aa2549980b15c020018f30445ecc70a2366138080270ea3684402824e7b8928e902c2840027d688d684f8ec0545f04111f240484004b56206b0748ea1724fc1997a1ac2849f0000624d0dd0a92122085d0712444cc1a857048148040031e6088bd98e1446cc27034094030288c213430c4d85f0009f5a235a13e1b0380da00258cb116118a008101c60008a03810700e04d06800620c54013121ac004f09670ee3b40c821388208049c600004c37800620c558930e0e00207997b31c0d0250bf2ba00c0204e0ca088911342702a4848c313617c5007a2561c006051048148220a51440013eb446b427d888a12e85207c000688de0388a04ea0781e01616a6a4120521f017d7f000b0027d8886c6f21e8a392b2905d09c0da0882940204e0ca088510004fad11ad09f6221b4380b004603c4098a312514940aa1ac00c79800ea4d11ad03c6220e4328051401502606506a0902901a05a2d40f03c02c0b01c8a10a01884506a01000c798220f41c0549090009f5ad03c13ec449d06d2f00dc6d05405a6d01100b15c0903185216a0781e01605827c1b83409a1a4060510009f5ad03c13ec44368372821e80284606e0d02685e0181442a07a0340b45a87303a484158d01421403108a2222a4848004fad681e09f6221b4bc03727e1c0538643680902913506e0d0439c30181441192a1e8188281431d87f0959fd57cbb0b62c0582bb933ac358abccb80540340b45a87303a470a60a921217c4402824e888df80f3da494ea89a18430c4d9b9120005248b32b8008049c60de4809f0000540584107e0ec2042592104e2243c075010728798222185a8b4928344010650700009f5a203c13ec46248a55028bc7c00072ad8438888,
0x12b20106504d0d2003a9344622d241e1410c42747780120a0018a90e414430850090749f4a785f31e1c84b08d1cc4394699f5360700395c0f0240009e12ce2d08f8020127183792027c0002582a02c2083f0750481486189b152424500b50e61680e9210009f5a23113580d0e6a6d006088e8a20594c293e0ce1f80e97c88d0ec2542aac8610188281431524241a0370640149c0de29c3344e1e842aa642a0791162e4750bd32e4980100938c0002586f240b5d4981a05a030288651402d43985a03a4840027d688c44d620d0f00107a9121141a82b82208829435af70009f5a231113ed19ab3556920f03b0041ea9b0268690000e9ab349078504359c301e560408aa2a03c4020ca09a178040031e6003a9344622d241e13a2785002b8081e61a42f0f138603c940811d22a9549420085749997a32e4980100938c000189220de480781f110481c0182206a15c120520c42b054909054058909b31940d02500c0a23084d0c313617c0027d6886b04f87041a1b03292108243c0e8ad000d6d888a109c030250340b0040ce8bf0f02482c9cf1126182f86b07c2d40a8b9060300330e60b6018128bc00813832822144168760760009f5a235a11a15016982000c44383786f4df9c706d0d62b40311f03a4840009e6226b02d0080063ccb21903543182d1110d4350020a20366cc2703406e1ac6114c1746086006616a0547305b1720c02f9342700f81117c15283c9906c018160748c31f21f84305d004024e3000042064e10820262149007b0b20187611f2422d80027d688d698807603208401132002784049c60002e07b0b111a2cc3b2ae23a140310a91a20acc10c00cc2d40a8e60b62e41805f07c618d9af53a02840201310a020018f32f6638270a21b40185f81b1040e0918ec0220013eb446b4c40d68b60e01ac5b11a1162e07b0b111a6086006616a0547305b1720c02f83e0221281a00c0b00400027d6206b450b48,
0x10da7004b8830f80a4068632263104c09319e0bc4207f11c3303708021a39c4c894252100030ad02412c0027d35a278128012cc428d0179356364ca1230701dccc119292850211352fe14c0102020e01c1b1c600004c6384503e17c831fe06a52cbb0823023940b9242064e49e940282518339300902c80a06d38025c4187c05203431913188260498cf05e2103f88e1981b84010d1ce2644a1290800181284715a0482582c0820013eb14054058151210b40018a3113580b05484f2864e01e81a1561182b00c0b017c1f02209211c258b502a83c9900201271800021032708098852401ec2c80602c3a48f86c104484160004fac51880410be418c594b2ec2087b8db3023940b9242064e49e940282518339300281b4e00971061f01480d0c644c6209812633c178840fe2386606e100434738991284a4200481640181284715a048258004fac51881ad0584d0dd00c0a230c4d85f1c20ac680a92121245a8730016058a1ad96227c12934270030288c313617c7082b1a02a4848721cc4380302517843c20834044258468650580013eb4409630c9a1ba15283c9906c0181602f83e0e43982d8f90fc2182e802012718000c7042064e10820964803d85900c0587491f242003a9597620c50d60342f82088f921240134328004fad118a82c28461c1180f204404801590080b04f84e2660d06b13e00004c428651042e83885f31e1c84b0e621c090290c31363845490940e00c0882b1a06cc6501002c09c3a80b15c018128bc21e104468004fad118a9ad09a70c0795830e508a80f100868c2685e01000c79800ea4d249d03c626d189e14009c2e47503327e208080160009f58a9ad14027d89b4706808c0788115429c658392201e8958bf14a1a8580ff0ae1890380304402c57134270030288c313617c7082b1a02a48487212c398870413663280801604e1d403025178138468340009f5a23110ca2a84082301e40880900,
0x1602afc1213d280504003156226b53d83c150ae95c02a57251c1e0250011f036c8c4f40f8ff8501524245403f0440a8bf0061641201881804a00036c8c4f4de01e182180198110e60b62e4180180001b5bc0a10622a09b8182620a89b0250009e8ba81f0ae528b98a826e4c41513617e06c410620242b40805800c4881100c0ac1181e1a70066841281126019c0f8310be0600031135a1b0120a70c802c3a0240861301180f1026882201215a4a8fa8f41a60206b80504e3982d9111140ac6880615213ca1828034074021a70066841280e17e06c411300ce07c1885f2440880c011000c44d686c2e80f0a5173150644a78bb25a0a89701803e0c40436737c58012828022000d686b1484f1c713e2e609c031300ce07c1897204a0442d1220be060138050504601111622e00188c7d03a1cc2d01d24205c460dc00a0a08c02222c45c5a82d000c463e86d04e6cc0701002c09c3a8120e60181e93d2805040a92f04a0440016f6fb6d4d68171d028c1e017080001beaa8554ab0d68a507a4c033afd56c0c4a502507000036a7b276c381d1ad23e0013d9ac070600140220011ec1897d0300013982a37406000179050454128002ee0888a0250001c40c0080063cc8616a2d2ba8eaa220085787c00e5f46fc078223da4944402824e63c248470962d43981d030090290c31362a48485a2f82088f9212400a81c0004fa0942f8d505a2ac2384b0a82d43985a03a5f04111f2400a8908380009f4bb818038304cc8681c44f04f11d09e348009e12ce06410983416008049c606a1505590700e0609f0000620a8410ba0e217cc784908e2d439812096090290c3136384158d0152424128004fa6b41c0012c6588b08c5004080e3228000c540310e6214580130f06a0e94f0db1ee598851a02f26ac6c9942460e00101804041c0383638c0001884503e17c831fe1040d4460dd0546047281724840c9c93d280504a306726012059014,
0x109e50c1417204a17c5f80700869c0700300006c410302440c45a815044060051de1d678c0686015a2907d87b274360008133c20440481c13a3b8118190421640b80061cc40029740162445c88b0f24cc0000b15c69c0400e00635caf80700a0a00d03206e1841194a04a0e40a122044060060510203a40b006060001873102e82800b8b502e0f0168000da6b5bec7d0285341800035e034c08df0760f49e94028219c98048164050369c012e20c3e02901a18c3e826188260498cf05e2103f88e1981b84010d1ce2644a12908047c1100014a0c0d082500e000a180300601c0014501c038038000760008380000145c171c60260020981c05c0440075300e01c088004260000001100043c0981301e0038f81118e08c0000701e6047283d27a500a0867260120590140da7004b8830f80a4068630fa0986209812633c178840fe2386606e100434738991284a42000f0380441100062a08c1a90700e0d8e30000262141180062ac3c08ac733c595160de19a2bc0f83e2f8004f0967032084119c4012718000130de17c0300434e00cd082501c0440781b104488198220300018a8a461c070c413c1c4070038c13323487f09e1e80ac688a909e50c141046629483b9463502e4180c00cc3982d972004214118c90d0208111a104a0449080062a6a8041090d62841b97407c014141180444588b8002dd1f41e08c1b805c028282300888b11716a0b41e00f000c545230e0da0cc0297704435c0d160050138080160744cc070331d42e42a8e30e002c5700606251cc582307269c019a104a0440780062a2918706d8f80f0a18280440680f83e0001b63e27a0725f04111f2424801180062a6b00783e2441680c1430500880d01d03e0e00780062ac44119430500880d01f07c0741203c000c55889ad01e08c0788115429c6583903c4a8d286a0563405f8b01fe15c1d0e40c40483981002c0180a8b5092630d38033420940883d,
0x20e40180100c000000240040000006c006074010008fa00462801008001880022c200c004150020040980700a008001080064200180020e0085b8020004340385c004000858052762080200083a00c640230080020c00200403c01805000020020e404a0c0020004f60181b01c008000018050400b80e00400001401920008000d60001161e4028282ee0880d03206e184060511722449980003c15ca50250c401c0907334e0380181002c0181801516a124c603903a09016023012001870042ee0181801706251cc583c25e0940383a0100100030e6200245a8150620100b81f000c398827a0102b0ff8a83220a90083400e08c128a941e1b09080b2640440100903803c04006036208181220440282f818000c398806c0086207a02b00869c07030000410089461c03445484f2860a0b902500e07c11003000c80358a10709e8d680b33a2fc0d8822940944905900e1ac000be2160402c0062440880604a0c208c2f81834e038018380600018706c4f60282f8180622d40a94f404b888500102678408809038274770230320848f0e60b6018bb81f04a02c1800061cc4002808018128c68a858c8b0bc0cd15e23cd802a0b0040438a61660206b80504e3982d9111140ac688a9]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 11 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨3, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨3, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f1 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_70802__k7.Helpers

theorem PEqualNP.Outside.V_meta_70802__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037485566453992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037485566453992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_70802__k7.Helpers.upperHalf, PEqualNP.Outside.V_meta_70802__k7.Helpers.lower_0⟩
