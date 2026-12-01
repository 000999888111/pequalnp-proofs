import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101747__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282346558991212305993187301919817728 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18441941410945957888 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4206936064 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (51328 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [14, 13]⟩], 15⟩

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
0x153a230001a4000db9b6b6c6d6a70000ea000da80000000000000000000001078006d200000000000000000000000001e000536001073682aa00000000168d9db3000000001b28006c80000036300000000000000000000000000006629a2a8000000006c400000000000d840e000346000599a2532a614b800116d8106800342001af800000000000b26bc6800000000000000000000000cfb5d6b8d6c00000000a58000000001890619e52a00000000000d694a0001d2001058006b2000000006b000000357000a4c00000000000000006ac0010519d412d54ce0000000000000000054c45000410a49aa2915200006584800044c00000000274001126a6a3c0000000081da90006a2d414700051ad3c000000002700f80013600030a8c69c0001c28b40ca28a90005120000000000000000000000000000002a2d3400000698001028000001040aa881340a4cda8750c000198e840800000150406d2c0019a694d2400202690a140000029e8040000068e538000000000b465111000800ff94d2200003028468c001a2999506d10001fe29800000000686000cc0000f0325410b119043c7390e000d09409fd3f87ed400004fe15800197000d040034067e9f8a5996000000000000009f400000000cf82ab3d09e000000000769f044b3c6760000033a0009ec00000000ce4fd00032ace19bb360006501902818e64cc90001607e59a877668000001f80000005780000000199b326622659832f0000e8fba7a4f25293c0002926453ba7615c00000190000cb8fb32d21acb04c32b3ea5213ab2a000ca59432764c00000000000c94003244e8c8d9100064200000000000c81398000000006300063e000002720000000000028e000000000005188614531e0000010b31c000000000000000000063cc7400000000c700031b0000018d000632000003180000018b80028850cfa316000634002712140018a800000000000003e60013801b0000940000000003c0000000011c0004500000000000000000000006280005680000000000000000508003130280001380001c00000000000c482000009c000000000580000000000063000311000000000000000000014109a000f931031600000000000628001400264240900d00000000000000c3c1b8000e0000000000480000000061c130000ac61a0000030c000000001080ec000000000004fc000000000013782361611800000000045850000004f81fb09610c1c0000002e0000000020e17c003060000000000027a000001060de2202a0c51cc414821030003118293c3120000026e00000000000608178000006062ac0000000039400188204000f8800000001368006047c000000000000001ef0dc4ec1b0006020000030010ebfc6180018400000000000bf800000000000000000000009d26c30e000f7000000618000e40ba218718e23da000000aa1c2bf4c28850a69ac000005f84e400000270becf6000000000f59840007a8f4a6a000000f406d4d29a0c19823ce000001e6202794002fa1c000000000000791338000000013300000078cc08843005fc9b97e000788be9e13c077cef0005f2000002655f009800000000bdd7b2f54c800000000000bd000000000bcc00263088bc8000005e2000802f007200000000000000000004c4000000002f8984eea600004d9778221824d49a000000000bd8c017e000000000007712faee1be00000000000979768004ba0012e0be1fe2a44180000096ced8001bc76800000000001762eb4b4ba8bd1d92f24ccec0dd104964991782ee0007f2584ae4c4002e94acba0980005ceb98000000003f4bb1d74aa00172ae42ea758000004a8b8d298004a4945712e13aa2f52817425e000ea0810eab800000049eb7ce98002e693926ade4984b8b90bc1760016e9d225a92c00171494924e88001b85c09612b4901d00402b0340400180703c02c01016,
0x10000000040b81400000000000000000005b6001222da0000000000000000000000000000000000000000000017400000000000000000005b200000000812000000000010200000000101c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080d0152180000000000000000000002d80000000000000000000000000000004041b600000000000000000000000000000000000000000000000000000003f000000000000000000000016bad680600000402802002003ff0000005412a2523ece8128000000b7a4239e49c7d0da000b54b724112e29c53000000498b696c2d6001ff2d4480739fe96a7f800000000000000000000000f8e6bfb7f4fe5fc3f77ecb4c00000000000001cc396fd4000007e8b49f98005a2fc9f8bf0000000000000000000000024a4916823f47c8f51e2cf3948ed1d169472b391c3ef7dcfb4b41c959a00000000000000000802461fd1bacc2ce3e5f63eb1f0fa9f48f73908d80000000000000235596b2964ac84688cc9116614afa0b2be71b2f9804ac70003d80306807af94908317c8f8df1000000f85f03df7bc000003dd06a010052c6464b140c80100a000b20f57b8001ed800000000003da000000000007b200000000000000003d800000000000000001eb800000000003d600000000000000f5400000000000003d4000000000007a6f4800000000f45e80000000000000079e00000000000001e7000000001e6bcc00000000000000f2c00000000f29e4800000001e42c478ef19e2bc446200000000000000000a44608bc0000045c000000000b816c00000000001e1a2d1e800000000000000003c258671c0000038c0000012000000000052096001e0800000f00e28a300000000000000001dfa2c00000000000388000001c338447c00000094000001c100000000021086001df000000b08e00d8000000003bd000001159bf1ae0000000037c0000011e2c6ef0000000008a80000037a5884b000000000de0000006ec4aa29000000001ba0000011411d776000000000ceee8002271acee400000128ee00022676eb05db0b976a001da0001aa001d9bb20b4198003b1000001d80652c2000000000000000000044a890000002c0ebc000b875c6e400034060001d68007582883207e58000000000000000003ab00000000000000000002231e6ea80015f0d8000000a10003c95f81d0b2ea45000057c1cc2c06b444000003a8000000dc15e238e9dd300057a000003a52bae90000f1746350002bc0e40bc499b7744000db0007421f4492bb000884000000000015d1b5740e7d5c8001a6e78da0003660007807c0d4ae00000073a3495bb9c56c8800000073687c0039a0c60b9cc800000000ae0d143c001cc397000000002b500000000000364e58002b4566000000200aee55ca0000001ec5b85172600000000000001c90005640000000043a001c88ef362000003900e2000002b1438e3d0d80c054e38d80000001e8770d0434e35c61af0000008dab02340010c800716000000b655e0000038a712464000002b6108282ae710000d700000033c76b874306b400386000e148c2ad70800000383030ab1558ce3580010b89f1d82450b00022e0008b0000002d5c1000000000000007026adc02aa000001bf9aa6fcdf400000000000000006f8dec00000120aa4000006f4000002a854ea98d4800000455bcaa50000000021542800000000548000002a33500000015a000000000000d223dbc00000069dbb95900084cd30000005604737600000000375000000001a5000000002a22280000000000000000374424235508000001e5b9b72000a80ab80000000108800000dc54f8cd0000000037000000000000092dbc75800000000ab2100000004f00053c0000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123a4681c91400000000000000000000000000000000000000000000000000000000000000000000000000b7206c0c000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x1212c580a80322a024244302ed04c950070080148b53464a84c0c000e3cc399610762a018859312125dc839768624540101500ade59693b64a7ba4cac09226e03600a0d61ec86a348f6554049cda58c7cbb00f2eab4dc694198a714b9aa22e29acb7a5170a6265e8492f28fd3ca914eed4d3aa904e6a3eceb0972a63266a3070c5025f1c36fc41e5b1bd6f44f6591bb6f041a581b90e229c5203d00e01087800a68c95098180de590bdad056491fddb6e75af15d7bc6766f21ddbcc790e75dc3cb780f3c001af6efc79089550141b4dc06b0f72409d47b2fe1bcb20006ee1c1c61755a6028368f10d61ee440e28f65f837964000ddc383842e6a880506d1e21ac3dc881c31ec9b06f2c8001bb8707085c53580a0da3c43587b9107b23d97d0de590003770e0e10b7a510e69f49227b2469fd68f87240000382724e89d93c17947e0188596f2124ac8392a8243a886a34008054049cd0065558708300e01087800a2e50c001afe3c8463d9772aa0283595e0da3c645a6b91038d8faa263823a112518422f08600620e73484a3f216b4c388a770a6265e84970c5025f1c31480f505b16a32c5d06b18a36c6507b1ca3ec7437964776f3159247f76db9dc3cb0006bc872112ee024e680621a944839cd2128fc85ad3846a88040150065568b9434200a907b2741ac9905b1500a45a9a32565a4ed8f26b62c60d891e4620999870832ec03cbcb554260608780000e0138fb094f231d3b90e4ea3993990d2ea5fcb997e2e24d8b797d932ed64515e9043c23f2208f8ae2bf0ef8f41ec3500a0daed8bdad00de590003770e0de5bdb7f70ee52ceb0900c42d2690739a4251fc1b5420200a8032aa4356551728401c0210f0000038f30f62e0110520c41ec9c0310925841ce6c1753e0200a8032aa4356490b46745cf980700843c00000e3cc3d898044148359329e8287400401520c0180195521ab2085a322125968bb1500e01087800001c7987b1100882d8a82a422ca107b2741ac9905b2500084a9a3250e69f49227b2469cc86a751cc9dc8727918e9fd68f872400003857f2f2d549227c0e65e007a7b1ea5dc02f872409fd6897b5a00003816e2e05c8ba2724e89d93c71f61291d589cc55efe956bf9556fe154bf754efd8d73fc56af13ddb6ef0e480002b248ef7fc39200009fd68bdef0e4800017b5a0f77c39200001bcb2019352394d392634a3e4d18d995c1985201d1427084f820b84d86e09a155891d55ad1552b4153b5555ef94d5808562f98d68d8e3c0c159be735e593a9120362f0dd5ac3146ee5ddbcc770f2d5abc4001e1c9001934e410d28f9346366570661480744f851142474d4bf3b92552dd29535e590d68d83560238f030ea448153b55552b40d8bc3756b0c51bb9780f3dd9bc8f76db800787556b440c9a520668c6ccae0cc291849a95a269d681af2c86b46c1ab011c7818752240a9daa9b1786ead61fbb6dc003c3aa95a0c24d101996a254d2bf013c074d796435a360d5808e3c0c3a9120b70d64d3ad0352b44509bab6cd5cd8bc3762f1fddb6e146ee5d7bc6001e1d548a461219a57902148074d101913e16c50a27352fc8d3bf134afbee7a9bb68d54d796435a360d5808e3c0c3a9120756b0c51bb9362f0de33d275af17ddb6e001e1d53b557b58a1ce800790e75ece2873a001e33d27b18a1ce80078af45ebe2873a001e1bd07ad8a1ce800780f3deae2873a001dfbce7a98a1ce80077af35e9e2873a001ddbcc7a38a1ce800770f2de7e2873a001dbbca79d8a1ce80076af25e6e2873a001d9bc87978a1ce800762f1de562873a001d7bc67918a1ce80075af1561e2873a001d5ac37c7eedb700056af11f17bb6dc000d8bc37c3eedb7000146ee5edfbb6dc0031439d789889e1b0e6dd895e28061e8d0955e2778dc781803a588dd9cee29587d489006e7b8ea9dcf867c8289f061b78f875e4e1f799885e862b7a4003ddb6e,
0x10dd32916caf1aa2800e8a54532d5851ac61c0e420b4960718c12c471b84e8011434884f45c83b013d4d189454b85045e93f1fcaa5b52ab6d6ab5b609f0b76ccce3770f71ecbebc67a4ead618a3772ec5e3ab248e000bc1ae2de9c9535ce0d69f1c2c4d2fab61230074f41cd218ae4eed1eaa919b1246da699f7022c6dea2a14007452b0e48a09d209494ea532ac00baa213ec289206c0051fa356fa1841e8176a068adca946868215816990079a421ebb80d813c828b180701d8094920d2238dc8a03789d00227a2e4a08bd27e3f8a1a44072105a4b03ea68c4a2a5cb66671bb87b8f65f53fad156491ddabc9146ee40017835c5bd392a60d6aa1552ac13c9f1c2c4d358c38cdaae482c38621aa0326a4e71a724c6947c9a31b32b8331b1786ead6180035ca99542aa5596c8d60a561c66d5724161c310d501935a21cd49ce34e498d28f934636657066148074509bcb70675a1a08560bd8d8bc3756b0c51bb9762f1c0017835ca99542aa55827ad927cea4d25819611400765a02214a5b8d6169762f1c51bb90005e04f27cea4d25582f60141ac3286d36925c5547c4ca1bcb20007261c1bc16f4ca03cba8852e64dcb89812de9964405890a46e408928fae7c3500a0daae6c4199b080b2c01fd2f6b4037964000e14bb0702f0d15a4b4d6f0df1c027d5a6008a0a6227e3009e9342764ce2e9b18aa1c0a1927000024a23516b20f5310022829889f8c027a4d09d9338ba6c62a8706b004da8012358064d5aa298812a5e04213c074508d5352394d390434a40cd190228649c52a6b362f0de03cf770f2c51bb9756b0c0003d288024d74af56e018868fc21693c8497320e4b88780085223e10868e3e021920266380465e042988129e03cf770f2c0000913e6ad51019352394d390434a40cd190235a4a4d592895c198d8bc3756b0c0003d0126b852a6b01e5d5699735445c53596f4a2e34a0b85312dd882cc538b2f424cae0cc2901e97b5a0f01e7bb8796ead61fbb6dcac9238002ec1c0bc1af4a2008a08ff27e2fc9e8a88b6e5229b8d89ae201e0012763ec1bab62865f2322b7072e7123a80ad0b29ab28a69c39da3283690326c93abb14af6c13a0b08aedb09520d802aceb090d6881ca98c714c45c3140704c39bf1076f89b9bd13d6f0419bb10599a8c2613c097c70e5d3bd96c6f65a2299646ee581b995c1985203d076024a2803ea60c037964790e75dfbce776f31dbbca766f21d8bc775ef19d6bc5756b0fddb6e56491c0071e0e09f484b12628cb23f48090d238d7a200045057b13f5ea000a21422744f2302f5004504ed93d5da000a21422744fa28aed35912d2d0360025080103d56e504f013f3be4f4ef13b3ba0ec04945006003a93126c0d1c1c46456e008a092527e5b09e96b2765a81e001072344a197c8c8b241baadaa27d92300748a7f1219fb4827e91fa7f076024a28034920d000752628cb1b0349ad0b283f9420040f55b9413c04fcef93d3bc4ecee945006003a936048f19164b2700a3a98b18361c20e410f08f41ec3500a0da3c6440e3638a7a9210ba2e5090702a41a484038044260620992b8405cd059650de590003770e0dfdc2177e3c840848081e2c9c028ea62c60d870839043c23d07b0d4028368f191038d8e29ea4842e8b94241c0a906ab841629004a668404ba0992a00e011098180de590003770e0de5bdb7f708e48bbf1e42041d5c32600a3a9891e461c20e3f2208f41ec3500a0da3c6440e3638a7a92144a2e7cc038040de590003770e0dedc2177e3d04a108084148355c015006dd8029a600001a10808a4ac714f00a0d6ae036bb28fa99a4b303622a7995381828742179300de590000706f2e48bb9070129981520f59483564a0b59084c0c000e3c84086ac858e8381500909083519a0b46504cb7a130300038f21061c42d8b815006454048488605de0992b00e01002916a68c9509818001c798732c,
0x127a5ac001444849018924468c4e81ea5a00c435731090e842d271073a50adbdc1f11b074d200021cc618d32600a9380083705a0e55783d35b18c12c501bd12cec800074d19a635f276c9003a4729090c2724504f53dc356003f560058360020e4762411ec8fce3c4a1ba0f4d713c0051457683b01251401a49068003a93516b2d198993e280509a613a60e018838ba2162008492c8321e20f88d82e84002015006a6c86a3462a1158d86f626c1d950246480998e011012a8a5a89597635e59a2899416a6204a9781084f01d14a7388780000e01154bf4e3e020509ba762f1ddbbca75ef19e33d2780f3ddc3cb146ee7ddb6e00173cd75b7b7f6e5562aa356c000506b0ca1b417497155200f306f2c8001c98706f85bd5e1212100190602a2165d507a72416c910894520e4c2142a6a58a9e99380a48562171aa21e0010981821a8d00032be3c02192b1d006a6c0310b49c4245d9073a1074d24190f1055b780021c43188318628014e80ea0124a38f80861c310d501935ac98d49ce34e498d28f93463665706654ea6cd8bc3756b0c001aeb9eaa1552ac14a73875009251c7c0430e1886a80c9ad64c6a4e71a724c6947c9a31b26bc53cae0cc2900e8a123aab5b389f040aad4c2a952ea9d4b5ba33d7394e5c90777040db7e578e49d9b8d2bee1435c834d3220f649060125c551b1786ead618a3772ecde43b8796ac9238002de1c5349a36be9bd5816e9968b9e33d200173c529ad64c028358580e2902448850de5900027870a1b0bab1f0141ad6d07114c5e491f53061c7c7a86f2c9e1c900004f69d12393d4f81b0b8ada0044ec6d13d8064fd6b9430fc5047c24200e51401a49069d4c1823f65c90597a456600038f10b42354d2331d02a00db980542106d264162580000331762402084ac701e5c45316f14a1c00506b0661b5d22755045dce49754716543058629b60ccc2734645ed6806f2c9e1c900002f0e35bf1724ee8cd5e07059920d3496e01e5dd1c97546e5c4e47872405ed680002f0df8b927346403cbba3a2e259d3a0734e62713c8282de2a83886b2ea216cd059b180724b065910161c201bb80081c908bb9c16cbdad0f0e4813fad156491de33d2770f2c0027c2f027cb927a4ec1ad07969562d6cd6875b764765b962766f200027cea45e1a58a13e60089f96c27a5ac9d96a0005111f242480500a103d2860745091d13e146dd19eb920edbf3a371a0be411e99220d451bb9766f21e03cf56491c005872e629035942054844a1a0f2854587500402a00d07a0d24282cb2c13256420031073e642d1900700843c002130304351a000011c79878ea054844a1a0f284834f9d161d40100a80341e82c5241325401c022130300000471e61e41cf98eaa2e50c020154200a801a0f41eb1d06a334168ca0996f00e011098180000238f30f2168c8031074944347e90b4ae4252b4162ad0bc5a00021ccad89009638b2108a34001c780410d46802eac8316a00498ea87978702c6abeb8206ddc3cb56491c001ad9120dd2386b1429edc23190020dd850391d80f4d723f38f1286ec515da4f0011434885058893f61c0ec04945006000bc75268cde9a634e6ac4e8bb0704f85d0b930a01e5c60696f4885ed680002f1d48bb27c2e85c8a1a4400e91c3fa4524490c3f24146c5080113d6148fda05660c40d80083b01251401a490684fd87141622000bc7526f4d39ab35f2745d83827c2e85c81c03c63003cb8c0c2df02cbdad00005e3a91764f85d0b914162203cb8c0a2df024bdad00005e3a91764f85d0b913f61cb693d0730d40293ca434eeb643689148c01d3a9674e67223f0df48a221218762e003eaf850aae33cb78b94823da2d0388a42f9248344feb4437964f0e480bdad00005e3a937a69cd58bb0704f85d0b903c06e8f89eb0a0020dc168395580f40bc6304b1212cc471b80001d342688d7c9da5c0020dc1683d02ed780d343,
0x100c41d5c1091e25d9289792489f0b4b85312df883b7a27add882b933e41c453b7820cac4e610b62e6b80ca112aa6ac621a91ca69c821a520668c814cb45d2f424cb637b2c8ddcb03732b83310f001d4c1810d468c3c75787241eedb71b1786f19e93b8796ecde43af78ceb5e2bab5860038f0083582947880f2ee5b4b98962e2298b78a52f23e83800a2eac7cbdad00de5900003d70a9d13c27a4ec9c83506c5588fc38ad44f2b3d3ba3e4ea8f539a3c2f05a7c3920001d48d62b04f85a482b772aa6b80c9ab1886a4729a7208694819a32046c5e1800e3cc39089ac95e5540e89f45e2846accd2132b8370a525228ddcbc873aead6180007ad0db01ad538008a0beb27efa4a2803001d489d1422789054d9d06322ad88b0562a1165891c96a5865c9be76af25d8bc775af140010e142430029ab3a001d20a3647eb2d24834001d492324248850d4a806216368848fb2749641e870286bb8a082148a09e2a029ab002c87800ea60c00071e06e43083246638d65a8a930326ac131ad0273108fdc9076e3419b5913668c9e4b12386940b4b312869c9f4b72c46a4c54bf3826bc1e8a50cd2bc6a9b1786f01e7ab248feedb73ab586eede63b3790ebde33ad78a00050a7d0d6c92ca28800e9047b23f38e4f00113f08690c2745c0ad5800f9450069241a000ea40dd232442805081e13a6b2964e05c10372f409385038d44203b8796ac9238001429f4359adb187b01ddc823ee3419cc50276540f1ac032d640f9ab2fb5842a1a32792c48e1a502d2cc4a1a727d2dcb11a93152fce09af07a294334af1aaac923bc079e6c5e1fbb6dcead61bbb798ecde43af78ceb5e28001420dd3e86b48ec90be815006a6c03804001c7995b2563a010041ce066e301dd9503d7208fb5903f314135610a8ac923bc079e0013e8370d6284d5a476485f40a803354024d40050f10bc984273ab0605d10600c4352110b1b44247da475b0c548832a224c8d02a7a0e69dccd58d57ce14bec4c1044e8015cf1164f45cb93579220f616e01e5c43d9434884fd8714162201c0210f00051401f530609d5442792a29cc879af4a2a9d49db9416df4db27f5a2ac92397b5a00038f592b0966cbc1762e45d03806b6ac9f03d91fb920ee6281371a0cdac81fb2a26ab085464aa6d8e099004056c601c00a7418898f708c658c9f748c01d22a7a4862b920949abaac6aa919a9ae0ea884f06c0051fa35072ab01e8178b0986280de89820a2425988e3709d30a6aa62da783669a12da383e68a179a186e3585a558b2e21a8d004b1c626d158a9106544493d0734ee53ec586ab06ae9c188a6f63a260a2bb7eb065d9bf9726fadb9ba9662525891c95e3545001d14a739a4b03556a56e729cb7ad744fb28b76d72d999c724ec5c0ba56fe3c1bb87b92cc0a440e190c14a42afa9067a23f0df8f64d80380421e0001d8094920d3a98304eaa213c9514e643cd7a51552d8d56b64b8ed99c5abf54ea4edca0b6fa6d9e03cf56491d3fad177af35dbbca76af25d7bc675af15d5ac3146ee40071eb25612cd9782ec5c8ba0700d6d593e1710f6c289db2469e831a3a0a69a67daf1a3076025bd8e856491c007522f05d8b91740e0d593e5bcb9f6dadf2b165c05401a9b00a95d878ea21a8d0048b485c95883b2721e0000380462a4419511264826991a056382678f8f54f41cd3ba33b280cec601c7180edc201bb90146e00204e62713c9514feb4559247780f3ddc3cb0005e0b906bb369d1bf584b249f04fb2862e4280321118a424ba52b22909dbc10f0000038f32220c431870054ae018868fd21695c84a560004388342e4ac054019aa0121a00287885e4c21012e8302e80031d656c500310764e028368f20d6160388d391461a4488590299c37964000e15be3862eac9860c8f0fa5c00786a0145bd5e17b5a01bcb2000726df1c51782ec5c8ba5930d81c17325a28400a251ad2824949f96c,
0x13aa018849d620e7548597185223e131a88302300427221e0000031de3cc5191004218c955302a41a4850596521001883aee41e9c885975422516962a7850a9a921580040540380421e00109818000c778f314008431928084e4c690602aa3adc9058a48302e909818001c798a008006841071075dc73804b1c21e0000031de3cc4802325656ab4979064af0b4d480439cca42232309ac3c7510d468ca81232404d32479cc3144025514ca0b53102509e03a284e15cc1d371859dc2196e403238a0c6e187948a30d2386149430fc7c040a50932f0843c57a2efde73c67a4f01e78a3772eede62b248eee1e580063a5d4d586d3960744f85114289ae483bb64825c695f6ec34a4813a8f65fcba1ca14a1265e108146ee5e03cf756b0d59247770f2c001ab63ae153a2724ec1c4e505b13c076e7b0014289adf08ab70186db0e8b64825c109f6f834dbd1b56ec34a438a990279e3f9e58f6789a7a19692ab5a3a1768685aabb34aa29e6a7a76a967d12200748e64d218c64826491f991ab286a2a2ee06c0041cad807a3e8bc00f6a29fd559ca55a72c1d8094920d3a9830e3e020d783d14a1265e1082de294b88a62e6258bb8e39121ade33d2146ee5d5ac356491cbdad0f76db9dc3cb0006ad8eb854e89c93b0712e87282ddcf6002780edbe1156e030db61d02851538213edf069b7a36b6f058c87153204f3c7f3cae01d3b4f718d25c3b473592157dc532f51345ec4b3b4d350c1400051457694326a4fc6013d2684ec99aab394ab4e5945007d4c1871f0106bc1e8a50932f0843c67a428ddcab248eed5e4fbb6dcee1e5800356c743897906f1517716648801ca000248e64d218c64826491f9912864d49f8c027a4d09d933ab286e2ab8e28a00d24834001d498eb500780e56c27f0e0028bab1f0de5900031d70ad453c2724e81a93b06c46a008a0bea27efa09e9c72768d4a2803001d481e14247e71c3ed9206ed583d55e0752386097001e5dc9c96f1545cc1ac8b75325832c9005e1a8051792481c53f97563e1b5112754089cc4e2770c09e41458e2a1668655941376302027c2d2ac4a9b521dcd790f358564d410dd5a3f35993f56067b560c9b871965ed6806f2c9e1c902b248e000d675263ae1592b8d656e4ee131f646e281ca4756c03cbb8e32f26164486b2e6258b88a62de294bdad0000c75c2b514ec9c93a1740e29fc0083756c0e4688000755a41e4656c078003a47682914fe2433f6904fd23f4fe0012432dad077c011412f04fc9913d3ae4ec6e44602ed0d773610d3190ee9435b051401b8719770c8f2b248eeede6000ea46b0d71ab61c27e5f83d3bc008a09e027e77c9e9de27677400144285190eeb00b7c22adc061b6c3a1c10726f81c5bd07cb140cac202cb0417da71af690461a31ad8a65ea268bd896768a000227e9809e9dc27697e2b21c6a6542c7a220d8ab0358b84f62c13c8c74ee4393a8e64e6436ce889afc1dd3e169562a74a2803556729569cbb9c16dc201bb80081ca09dba028d59247790e75dc3cb78cf4bddb6e001d48d61ae356c384fb8607a509a1b605dcc02df08ab70186db0e870415dbe02e6f4246430529006063f0df2e003cb78aa2e60d4bb9392ea618bcb0492c352480b79163ca4c2250d8ab0358b84f62c13c8c74ee4393a8e64e6436cd847b2a07ace889afc1dd3e169562689b08696be87dac9b16a21c1a10178c8786312f88b8bca2a13588e761559ca55a72d8e011978109c201bb8008192026988129c603bb9014595024994169c908bb9c16d963149988bdca09dba028d8f30f70e32ee191e56491cbdad0776f31e439d78cf49e03cf770f2fddb6e001d48d61ae356c384fcbf07a50d6c01d1427044f84297c62a5e80c146ee5ddbcc770f2c000a4352af80e89f094284b14c501b2d89f0a3772f01e7bb3790000521a75700744f85a1424726580e9604f051bb978cf49d6bc5000290d1989,
0x10d6071c201b99416a6204ab800804f01d1427418e2fb0e25bcd4abe34eae0d198935e0f4528f161e3a80492b8404ba0992a4f6be93aa044e6d453ca8c4eed3ac4b49afc1dec202cb1a052ca09bb240dec7150b32d4acbb4f4f85a558af835aa71afa1f6b6e59ac3956ace4da921c6a21c1a6b8b690461a238568405c86c058c49922f2f38ba10e2daef8ae9822a0c08a097a268fe892bae239326bae609f0028c0bd49e96b2765a9b086900e01087800aa4260a08f847e432a69f54822b6a7a758c8774a187e28a00fa9830362f0ddfbce762f1d592470de591e33d2780f3ddc3cb146ee7ddb6e001c792324307a4ad53b1b0dec54228053a0c8c26b290886a80c9a502d325164c33892ecdfcb52c32cc4a10f0006c5e1bc57a2efde73b7794ec5e3baf78c0038f10c358c38d71a234c6a18e8a13a05d213aa42100199184d20e948d501984aa8cd28166425ce619c49662505001d13e93c85b1da54316942714200a90790b41a5110598e00405692a9e00a698038044260621012e21e000d783d346624d3ab8352af8528f1362f0ddfbce75ef1851bb956491fddb6e001c79235532186b2c627a0101c18e2fb1401b0054890b81ac0e1765dcabc593840366ac08dc00412f02106f2c8ac923bb87960038f246b189e83831c13e93c0c9ab6206940b4c14572cc4a1b1786ef5e6baf78c000d61ae344698d43211425cc079772da5e47d1754805cc4b17114c5bc5297b5a00001ea764f09c93a27a0e25bc95b1d0d0c38240a52de0038f24607a6b2cad8cb109d93c2724e89ea094210124ac9710600c42d279092e60008710c8404b80506d75a1add338d282e018687114e6b935cc538b2e1de06f2c8f01e7bb57920001ed95b100245296f1401b15606b038e100ddc00402780e8a11292242e4b202c5d97d9a40326ac29caf56e6a55f1a757068cc49af07a51401f53060ac923bb879628ddcbaf78c6c5e1fbb6dc0038f24607a6b2c62764f09c93a27a012c3d8e0a42560188596f2124ac8392a00043886413254c7189b58654db6dba28b9c16c4f01d1422525901655cbb8d201921e000d783d346624d3ab8352af9d7bc678cf4851bb9362f0d59247f76db80071e48c6b13d0091485d8d52fb01e5dce797312c5c45316f14a5d58f8700141b45086b038e2c59b8403771c515c00402780e8a112930815cb202c6900c9ab0a72bd5b9a957c69d5c1a33126bc1e8a55f40207530e1605e491945007d4c1817b5a01bcb22b248eefde73b879628ddcbaf78c6c5e1fbb6dde1c90000e3c0f4d6593b195fd3b2784e49d13dafa4a25dd1d87114e6b935979247e1c9000007a9ec048a55f43c404a6b14807450a2713e16eda29235e732e79a3146ee5d6bc578cf4bddb6e001c781eb456bc6b158af802a00dbe0057ff4c59120c05482c520090d08456aa0f5e50809710600c4352110b1b44247d93a5364f47b24000e8fce3a4906801c0210f00084c0c14352a0018ef52e3cca5232444840f17929b2770049e8f648001d1f9c74920d0a1a95001d4b8f24648890883a0f078bc94aa4524490c3f1427f7d4c180002ec6ab8f2ae4f491977059b3611dc908b6be9bee722d56491de33d20006b4358a14fb3293792d2187560c08c000c7487314644024eaaa700a9399484464e2b19184d6361bd8c8ab62a115878539928b263ac29867125d9bf9726fa5a96195e3545001d13e082e081b70ac7c369cb14a124878009784238f80878af45e1bd077ef39dbbca76af25d8bc7756b0c51bb9770f2d59247000c74baa7835672c2400846904c6d90c54e0038f30e628c699131d65001153a73a62df5072ee8584bc8300621259485b1742251692158004054049d500e01087800000c778f30e628c69913280084315390a41c0aa91b7541a4850596583c1d109818001c798d0080068408496500c424b99073aa42cb8c210d1098d44181180018e90e628c8886009,
0x12823e0a187eea6b181c91aaa82b83796456491ddbbca362f0de33d2780f3fddb6e770f2c0009f4fad338f1ac35490d231340141ac2c0712db2242e1765dc9ec4cb1d3d66ad0f38f41ce0c455cb38d6fc6bd966a131989d8629d628194ba06cd695a34a16ad383ca731389dc30038003668655941360dc0fd8c080d780d358026d40092af5a46b17506d36e9e500cc40953282d0a50932f0213840377001054d3eb5484c55415d5583b56109d5893e564295598cb3435d711d3013f1ee50c3f1411f05140183d25752ca383b013d4c183811636f46b06f2c8ac923bc37a0edde57bb6dced5e4bb8796f19e93c079e0038f24613e90e5ca7db126dd2c10c25d0c475c210d0020e700549cc9d363240daca82eb19270c6c7032c3105d8079710a45bcf5c9344721c35173285261da4960cb24017c852365e51f86a46a1c53f90f00029424cbc084e301ddc80a2e4845dce0b6e504edd01469d54217563e1b4dba79402e100ddc00405ed682b248eee1e5bc873af19e93c079e0038f09f701625a8a764e562ec3d97704e398e9eb1af2e837dbe114c6979b8243c0e00083703ed600f5944cad400a58c5dec70089aa0326a4061a701b310251a301d3282d1af07a29424cbc085534fad52131550575560ed5606356109d5893e564295598cb454266d0d75c474c04fc7b9430fc5047c1450060f495d4b28e0ec04f5306069585a755089e50086d36ee0458dbd1acedde52b248e6c5e1bb5793eedb73b8796f19e93c079e0038f24613e90e5ca7db126b1750e22e403e4486b2e2298b78a52f28f8bb9c90e00293b2350d60cd39b4d7180eee40512eac7dc201bb80080bdad0f0e4803796456491ddc3cb780f3c0009f4e89e03631d6a365132a654ea81ac4199b0c53ac5032b30445a611a6942d5a70796bc879ae15b001d4aa6553aab55eb2d672805089f34214827cd5a78972e093eb51072878079710a45dc9c16f3d65e51fc870d45cca14852361c53f86a46a9dda15803fad112e13a0044f532b811636f46b3186180ec04945006e100ddc00405d4e5b1c0232f0212731396686506d0e45ed682b248eed5e4bb8796003a954c2805089f34214827cd5a78072d45afa7db1761ec4a747052e53280f2e2148bb9382de994bca3f90e1a8b994290a46dbcb9e0e29fc352354ee662c105fb0252da30ec68ae12250dd892ba9c201bb80081c908bb9c16c368722f6b415924778cf49dc3cb0015305209f63a9e0ba0396a29f6c5d87b129d139382632e009ea651c85d97317947e5cca14952c01c53f86a46a9dccc59206f6082fb8b166d585b3461d971c5106d36f1681c44a1bb30826b911d2e045893c004c888a37d0c373479dbd1ac4ed6b52a18b6e44acc80892e055a100552d022b28352c60d220b148c5193c2c25f070e910600c83c8520d31a42c401090e948cabc1f11a01c0210f00084c0c1450065047c1430fc4fc7bb84037700103921177382d90d468010e732a0493282d32404d310250095445d4e5b505b00f495b1c0232f021753061618a734a16b5484c588332d308d55415c9d503598222d70add642949cc4e59a194d790f56632cac923bbf79cf15e8bb5792ec5e3bb8796f01e7bc67a40038f2464862904f9ab4f00e53eb1a5e6939938ac6361bd8c8ab98e71a5d8d797235ae5368b7c832de19f5605a53e8406b4ad1a611a69c1e5a82d80700041b93421e0001d809ea60c2e405100873995024994169920269881298e01197810804aa2786f41dbbca76af25dc3cb780f3de33d2001c7aaad57ab3582b183c8aa6b04f9abb18bbcb4a7d080ac54d350434d640f800ea5566b0455359726c60372680089e9342764cc001442805089f4542660041caaa06e8580003aa940f2233435d60089e9d7276370001442805089f4474c095c83b27008a99950246480998a845646134d501934a042618a296a256e30b3b70185c50a16f81c43600a,
0x10220255171f011708a99aa032ac0b49ad044694081af07a68cc49a75706a55f4bc085310254ca0b4eede61b1786f19e93c079eee1e5ab248feedb700014827d3e353ea4d265a28300e91c1d24511157c3d35707f30c515c6166e283eb2251364994585124df430db912b2d011348083131021ac2d2ac4a9dc3532e1caf37f1e09d4b3c8e18322cf6c833d09e90797001e50d224803cc4fd871416225bc5517306a1c43597510b25832c9005f2202c59a0b2e100ddc0040e301ddc80a2e4845dce0b68fd9aa4166c90d9b945007d4d62a49670efde72b248eec5e3f872405ed683c67a4f01e7bb8796000bb17813e9f13b35307356c35a820044f45413b104000a214027c50a2620406b240179725cc1a80507114c9d50206d0f89e5a22773309cda1d9206f638a85820bee301ddc80a2e4845dce0b61bcb22b248ef19e93c079e0004fb476aede9be38a6a65d0bb1784fa661301412f04fc9900028850a239db2630c48a90a00c0080a90962c41d8a80522ccb4f0b0f1d44351a1423ba0255bc650d32b837360538d080bc471b86bc1e8a525251401f531b001c0210f0014d192a13031eedb72b248e000d6f1e07a75c7530e3b002493942004504bc13f2644f4eb93b1b8000a271e07b11c6e13327e300a09db8aa1c2281ae078a08a1a7828a00c0075268cd21a534c69cd49ae35148c6b97a93b1bc4f45f46143b1448cc5319e0d80083916b590a55560ed5505755213090803a454f89053ca3f38e0ec049450069241a1434f0003a9346690d29a634e6a4d71a8a46078a08008391dc0dc05d5a329564138006a40e9a883c48a9f027c4c1040d80093a5360e46713d1ed540a4d4e15a0ec04800ea4d19a41420789053ca9548a4892187e001d49231434f01fca12f507a6bc9e8be8c2342298ed0709d4a2803276c901d80900028435f52684d19a434c69cd59ae35f4fad45acf1e62402123a750a15781d45a070c892b93c00441d9380455a50410b1c0624fc21b2a0ab15014d580171702b5660c4c90be83600250c3f83d4eac541cd514ca5140193b6480ec048070084351a30f1d40005086bea4d09a3348698d59afa7d6a2d678f31201091c1c2754c050d2d93f180504edc4602f1308c4550e1140d7000684d21a61446a2c501ea754b40f0faa454f290d3c1450064ed9203b01290456d4f320003a9346690d31afb516b2c4923838aa29941db8d0677208fd9503d31409ab248ef01e78001421acd6a7d6b0900079754805cc4b17114c5bc5297b5a0001392764e89e0bb1780e22980797312c5c45316f14a1c00506d4345d5933840361acf65c03816340a4bd024df430db9378e1c65dc33849d541583506d1c1f4b31285ed6806f2c8ac923bb8796ebde33bb798ec5e380035a9f5392761425d8bc35043c7a4b91e69065724082e6fa186dc9bc6fe67add91d56491dd9bc8762f1c000a12ec5e0ba06d434064d584534a040d180e34e034d68123520325a89599416a6204a978108d8bc3762f1de33d2780f3ddc3cb000d418adb935c27d0080f2e2604b79e62f6b40001762f05d0b94803cc008a082127a2a09db2427e10e2a02989a13da3a178b81581b0012861fc1d80928a00c0075248f546a734c070d45acb5f6900f0faa654eaa2c0031d13ed453c06cb287ac7e90c25d0bc5a4210d00008731d656024cb158a4a51401015420c5c02a5721401886a3420ec9c84ac7012c719183a6380c58a839626521878976541558b33148c4d2b3196abeceeac0c6aa4262a8a78a9e9d6a594700e0108780000027d3eb4ce3c6b0d5243268bb8bb96d55e2c93d8990e00298ea650da1cac503269c33e290be278008358334eaa2c9d8de4f20a2ca81e8a2466c61346a0869ac81f8a84cc1b00127e3dc1e92bb80081c603bb901441d80928a00dc188ab7e35e5d023348064d480c35e0f452849978108d380d988128d180e99416aab076ab031ab084e,
0x150672d3c968f0e480001ab63a1c0baa1c0044fd6ba425e44ec6d1435e04f41c24707516c5b55f0f4ca0d4b576ca8418bc2c4ab71c5110a00d308269091760f50e1412f6914ca3224af0643c45736156c7710764e010e730f1d44351a10f00001c02353506c5422b2a048c901331c0220255171f010d214a1aa032ac0b49450066a4061a701b310251a301d3282d1af07a29424cbc084694084b512b6e030b7c14aefde71b1786ec5e3ab248feedb73b8796f19e93c079e0013e039ea427cd620b3045c92fc801a61c14144d082d24ceab02d26b452db94165e51f3840377001017747ee504edd0146ac923bc873aee1e58004f80e7a909f6f82952700439c43c00327158c6c37b19156ca81232404cc7008809545c7c041aa03269411cc738d2ec6bcb91ad729075be1156f058b8e448e082bb802ba1b00506b05f248f7c9106b2184248426e5c9339753d06a4061a701b3102538c077720289a301d3282d1af07a29424cbc0845dd1fb9413b740519b1786f0de83b7794ed5e4ab248e1bcb23c873beedb73b8796f19e93c079e0013e75213e6b226070504008a1a4427ec38a0b112f28f8a28032762089e8a80009f3a91768985d0b92670566900ccc31446ace5dc6166c704cb8a0c76305006c63e9e839a792d09dd1c27559a9cd1bc8e185224429a9018e100ddc004069c06cc409468c074ca0b46bc1e8a50932f0211b1786efde72b248e9fd68f87241eedb73b8796f19e93c079e0013e09f3581c0ba9e80704f17a93b4c716c5b4611a0d5c1fb5d08d30c514c91e771859dcc1d2e2831b900c81b18f94348c9e4b449430f2386117414a1c52f9735085e51f145006e100ddc00405dd1fb9413b74051bbf79cf15e8ab248fe1c903c873aee1e58004f80e7a909f6f86b4528022763689e83848e0e8850068b62daaf87a2122edab83f8321e086a34986288021ce20ec9c0499621e00003804b8c2cd8a9106482698e09965444b8f8f57141f5912894f483ec93284ee8cec2892b280cec601cb34165bf8f00d40293a96791c306419e80da0b8b800f2869109fb0e900798a28037180eee40512deaf038a5f2e6a11c201bb80080bca3e72422ee705b2825ee2b9b06a6294bba3f728276e80a314a1265e04277ef39592470de593c39202f6b41dc3cb790e75e33d2780f3c0027c073d484fb7c35a5d05280f2e2384baa679121ae400d32de9a4bdad00005e1c29766f85c838a5f2630c48a90a00c0080a90962c41d8a80522ccb49db0f1d44351a499126024e78704774d192a7a0e684c0c10f00001c0227959c9dce4a754749cd1cf1f00be1c9027f5a20013e3952ee8fd0213f61c50588943489134529450065cd4217947c5d59338719770c8f4be098e100ddc0040ac923bb8796eede60004f80e7a90a413edf0d6b532ec2951f8715a89e567a7747c9d51ea73479e1c900004f85e51f00227a7709da5f8ace42ada824ee182ca0330d42943682e286912401e62e6a10a280327e3f8a08bd7180eee40512eac99c38cbb8647a5f04c70806ee002056491ddc3cb776f31e03cf0009f01cf5289a2904fb536f86b4bb17814a03cb7a692e27203800a4e4294bdad0f0e480379640009f01cf5214827da99742ec5e0b906c0d42957a93d17c4ec6f4611a114c76c5155ed742334f06cd3425cc91e72ec6bcb91ad73074dbe1156f058b900c8e082bb802ba1b00506b05e1c46994348b25080c9106b2184248426f204c1145006e301ddc80a2f15e8bb7794ed5e4ab248e1bcb23c079e0013e039ea427dbe1ad2f05cd420e12e003e4486b2de2943800a0da0b9be861b722565a2836901062620427ec38a0b11286912401e670806ee002028a00cbdad00de59159247762f1ddc3cb000290bb17813e9f139353073d48351742e42958ba1128c428035272b24245db1f3e30643c10764e010e730f1d44351a10f00001c024bf23cc5422b2a048c901331c,
0x13796dcdd5b544e2800e8a52066bce617947c51401a4906827c528004f80e7a92b120801d23ac948acf1218c64826491f9918ca346b0ab2ab286db0a706b2c49a893f35840a66a3098a7165e8494920d000039ea46b8529031e20249471f0106a80c9a91ca69c821a520668c814ae0cc000d61ae14a4081eab248feedb70001486bc1e9ccf76db8002b135e731fafbb6dc001588a435ab3d697bb6dc001579ad248493c39200009f43817924048fc39200009ecbc92347be1c900004ea5e51ea3cf0e480002732f28f11df87240000381774f68ed677872400013c97759c727c39200009dcbb9c9475e1c900004ea5dd1d239f0e480002732ee8e4b4787240000381754f25a11c7872400013b975470b37c39200009d4baacd46fe1c900004e65d51bbeef0e480000702e69dd663edf0e480002752e6b1df67872400013997358659fc39200001c13a9712ce723c39200009ccb89c8599e1c900000e05bd39ac2460f21ce80099a295180a3790e74005d013e28d17bc873a0026609f45e8b9e33d200132c52a2e45af19e900014373a6522d0b6f19e9000b9c27c2d85a78cf48004ca13e169e13c57a200050dcd5828b1e2bd100028664a2c1e6f15e880013f736648f3782f0de800014372d5a2c2786f40000a198eabce33c37a00004fdcb98e718e2bc079e002628a538a47de03cf000286e44c423e145e03cf0017204f851094f01e780098827c253bf77ef38000a1b8ea6ce23bf79c00050cc3388289dfbce00027e61dc7144ef9debcd000286e2a99456ef5e6800143305159c3776f30004be14a70ce13bb79800050dc3384705ddbcc0002865f9c123ceede600013f70e5f91e092ee1e580097a294249c0770f2c000a1b812f0e0020770f2c005c013e080213b87960025e09f084b05dbbca000286dfa9437eedde50001432ecdf8d776ef280009f9776fc6ba2a76af24000a1b7a8a8df3b579200050cb937c359dabc900027edecb91ac6f5d9bc80012d8529bd23aecde40001436ec8e962766f20000a196e589ddbb37900004fcb7b76a2d14bb178e0025a0a54526f1d8bc7000286dc9bc2c2ec5e38001432d4b0895762f1c0009fb732d44a9bb75ef18004b214a6ecdd3af78c00050db7374251d7bc600028659894450ebde300013f2cedba28372eb5e2800960294dca2775af14000a1b6a89c8e3ad78a00050cb1238ee9d6bc500027edacb1512199d5ac30012b85286644cead618001436cd130d5756b0c000a195e355dc3ab5860004fcafb66a104eab248e001ca5d113a22d59247000e4ae788b1d2ac923800b98e4474a0e56491c005ca71e8381dab248e001c65c90762cd59247001719c58b36c4ac923800b88e25418cb56491c005c270e32d4cab248e001c35c341606d59247000e12e081b114ac923800b7ce0c4535f56491c00382b7e82458ab248e002de381162679592470016e9bf99e0c2ac923800b70df4308e856491c005b66f63a1ab2b248e002da379338825592470016c9bb981338ac9238006ed6ccb20734feb44002724e89f13b2784f41cc0c9b1786000d11a434c6b8d41ac3540640797b5a0000ba1722dc5e0bb17001e07451bb9000278520a003a028379640001c03606a01403cba93a2e6388b898192257e4486b902e88b7a690e082dbe0a52ee8fdca09d7180edc201bba028ee4051b80080bca3e2f6b4159247790e75e03cf770f2c0027c073d484f8a51e7320235cc1d2d70683900c91817a86c63e50d232792d1250c39744ce5cd4197947c51401b840377001017747ee504edd01464ec4113d15113420b490446b105cb512b6e030b7c14af15e8ab248fe1c903b178ef21cebb87960013e039ea427c3820b1e773074cc808ce403235c1a01b0054605ea1add094348b25080c813045e51f1450064ec4113d15113420b490446b105cb512b6e030b7c14af15e8ab248e1bcb23b178e0013e039ea427c38173,
0x105a0d80083d3ae6b0a9c643ba5140194333a5dcb4f1f2080ec04f530600e4528004f81c0b91746be284d188b726b99c58b36fa186e722d0da86ae3a9bb726f05001d13e168001780e05d8521722e964e651a25ec27c2d3484f332c0d24000ed7c16b4735891603a4380c91e0446304b12cec93a0044f45c96e01e5c4b3a490688fce3ab159e294334af10ed0c4f0360020f4ebf1f2080ec0483914b11ced9ac2a7190ee94500650cce93f61c505889772d3d4c1817947c0013e0702e45d13a96701e5bd61171390000bc0702ec5c8ba27333e910b9a452ea918bca3eea60c00027c2ec50cce8734f68ed3cace4ee7253aa3a4e68e40027c0e05dcb4831ab002d231ae6a068ae01c097a0458eaa700a9399484464e2b19184d6361bd8c8ab61e14d8a84506c004d501907a05daeb696a654da7a0c69a67da499d68e828d2816686821a59f3b9ab0664a2c98eabe619c4b8670adfa949766fedea2a9726fadc9bc96a586db9ba966252d9a2695e3545001d13e68e239db2f28f81c8a5076024a280321e0038f904346624d3ab8352af85290235e73158169ea60c00027c0e06b2329422a6064d2810356c025a895b6c3a2df08ab70185bd09170415dbe02e0d8b693d0734f290d3a96790c14a3f0df4ee8ccb800f90079939a322e67a5bf99eb76d69a5b892de2e627aec48c9649e002276095228278c40b6ac00b06c0041e8692ee8fca08bd27e3f9b029d728275af1a36b0a69c603b556551a81a255a684ba9e8898a0ae80a3b9c16ee4051b80080bca3e0722941d80928a00cd198934eae0d4abe14a408d79cc5605a7a98300009f0381ac8ca5084f9a30141ac1786d2b92441ac823d20003838d6fc5ccf49942e4411c603b706229be8616f63a0ba9e8b90146df8d7b72256dba2813c0765d023968042590161425ccd201935a83cd4abe34eae0d198914a362b41df35e946321dd65885590213356020bb8052860f0030f42f28f81d80928a00d24834ea60c00027c0e1c7c8229c68405db086907883e321dd88e76ca183c28a00fa98300009f03871f35a83d2c93b04a50410a4504f18816c5405356005b5e034d6009b500253282d4c40952f02109e41e0d80083914a0ec04f5306050c1e2470ce0013e070e3e6b41e20f0e69dd6627558e9cd619726144ec6f2790516300e06a0141b50d17564ce100ddc03812f40935135c9053cb5d08cd5c1fb55316e1c65b53098d3c1b34d096df430b7b1d0d1c1f34b3e7325164c338930515dc33852fce0cbb37f2e4df5b93796dcdd4b31282800eb495ec91c33a7b1eaac5678a51b15a0efb2c42a0187a2490686bd2897700a5e51f4643ba514018360020ec0483914a8fce3943079d4c180004f81c38f9ad0782790780748a9e9218aeabaac6aa9198b0986280de0009212303747cd31aa240276378f003d252d85381ac20533518000075194d756914a3612887114e6b8810a441e5dc029ad1b1c781817947c0013e7530607a0ba1040e297cb99947180edc201b706229be8616f63a2e4051b80082df8d7b72256dba2813c0765d023968042590161425ccd2019352af8d3ab8346624d783d2f28f8d68d82ee014d580864084c030f4e3c0c00027cea6291079b50e00283582f0da15e4883590c2123faf9000de9c138d2e66503027641f6501986a0141b4170714bf200f317947c5dc02a7b1eae100ddc0040e301ddc80a20013e71f13edf0ba172208aaaa5b2b88eba5a12ab490b14a2231074b13a90a50009f01c8a50fe918039425ea914ca2431311846855b1dd54c5ab5d08cd4c2634b3e7325164bf3820f48c13d1504ec412412928fd3b8a003b13420d512b4294b73495ec6b0b4ab120827c52a490685140197947c0013e039ea42943fa4600e509021412f6914ca24115a8fc8603d7144fd2ea4313115cd855b1dd13420d4f19d5348bc4f55d54c5ab532a6d24ceb47414d154934b3e770ce15b9,
0x1690d6009a7a0e73108fa795197241dd992c165d11d8b0d56248db8d3d29053c86a014e4474b8f41cd5c1fb55316e0c45381162d3425b7f33cd1c1f06d43573560dcb56930ce24c14576fd4a5bd4552e4df5bb23b2cc4a0a003ad257b24906843c0023f38eac5678a50cd2bc43b4313c0d80083d3afc7c8203b0120e452c473b66b0a9c643ba5140194333a5dcb4c8426f218424881c5248f7c942029cd61a7558e5056df530605e51f2775985c83d9751720013e07013c378e700932cca88959a0b2e4845dce45b32c0d35f4b84e80113d07116c2855e074c888cb1c1336300e315072c902a3846320ec0490f000d0c4f4473b651401b450bd2c48e35707f30ce2000ea5c78a11ad06f224a00a10d69ed8d328ac20109f55048e448750093aac395390f0000038f31a6500118a31d6444648fcc50277241db5903ee3419d610a96544d32554c0152b90764ec541cd5109f1310213f4c8c3c7510d46918dcc80932d5993f32a2256682cb9211773916ccb034d7c8cb1c06250410a4635d15014d58016d400932951cc9d46b2340b2f0e05992c165d11d930fb7040d86a014e159306d1e4e4474b5d08ce3d0738b166e1c65b53098d3c1b34d096df430b4707cd2cf9dcd583325165cb56971d4ddc33852fce0cbb37f2e4df5b93792cc4a0a003ad257b09f1729e839a792d09dd1c27559a9cd1bc9430f24980c8e185228c317947c01c0210f000ac5678a50cd2bc43b4313c0d80083d3afc7c8203b0120e452c473b66b0a9c643ba51401f5306050cce9772d20013e0702ea2e419d95134e301db2539d7208f80549d31409b1b15ec64fbb590ad55c67d5523317421c5217f1412f13e0044f4b380932cca82a93b4b95983103b01243c0034313d11ced945006d142f4b1238d3425cb937cd3c1b4bb37e003a971e2846b41ba7b69028435b2264cca12394063ad7c8ca57008a9c83b276362bd8a839aae33ea884f8a42fa260a800e01086a3461e3a80499621e0000071e06ed21a732265091d8eb2b27a59c4acb40456e030b4809edf038d500736108831464e4192bb2307557c2835707ec3c7510d468010e745a07130c5100932cca82ab240a84f00144c40971859b1c1329192c93b04a4fc21b8a0c76305014104291413c6205b5983145c0ad5800f86c63f15014d58016d780d358026e100db500253282d4c4095700104bc0845140180700843c0003d3af22442c8e184003a971e2846b41b9754f09ec4f8b901e5bc5c9715b24f0012464b24ec12a4504f18816d580169d839b5e034d6009b500249ece4cca0b5310254bc0842780e8a10f69e4e42752ce9cccf9416224fd8717947c294334af10ed0c4f0360020f4ebf1f2080ec0483914b11ced9ac2a7190ee945007d4c1814333a5dcb48004f81c0b91740f6165c908bb361eee722db2668ac28929960683500a6ae0fdbe8616be68c36a1a986712dc9bc14a19a578876862781b00107a75f8f9040760241c8a588e76cd61538c8774a2803ea60c0a199d900798bb9692f28f80027c0e05c8ba0a10f695c83b276460e98a839abe142a884f6ae0fda482298628a5a895b8c2cedc06171418dbe02e0d8b6a470c161e3a886a342e003c021ce012658b78b98b40e1920546380c59505527800923259276095228278c40b6b3062ac007eac00b6bc069ac0136a004a6505a98812a5e04200e0108780006c0041e9d735854e321dd28a00ca199de3e4101d8090722962626727ec38a0b11ea60c2401e62ee5a4bca3e4ea59c0027c0e05c8ba27b13e7252ca454f8d6009b50025310254bc0842780e8a134691d2197001ed4dc796f17315cee13c0044ec12c6205ad780d4ca345648a88a50cd2bc43b4313c0d80083d3afc7c8203b0120e452c473b66b0a9c643ba5140194333a4fd871416225dcb4f530605e51f0004f81c0b91744f27218c35707ed3c1b37b1d130ce24bb37f6dcdd17947c4ec12c62,
0x1509d4c3983b01251401a7c060000bb89f6856cd8e0e300e8fce3a4115a90c4c24712e50cbcd4f19d54c5ad4b19b11cd5a49069d4c39800684c3c1e34a68c9101c89800e914442430ed57c3d5570f29053cb5706ed3c19349058d1c2fd9314362c395850e360c3e38b166e0c4537d0c2dec745c71456fc6bdb912b6dd144c20572e811cb40212c80b1a40328fce39ad1ec91c4b9432f352c66c473560e0008372093247983d4c52fc8f4b75172c544dcc1d2d600f5c21976e8cf5b4338e403259416ee187937e2b8de0da4941c924436c8a273208f547c3c6ca154b2511ec78d3b16226c406642d5cf0a0eb4235c306d264154904200310b1c6d7823d9a1a925c2eb2b1690b92b10f0006a4061a701b3102538c077720289a301d3282d3921177382d9af07a29424cbc0846ac29caf5084345e42011c0207530e1071e8d9f1f00ad400a58c1412242e06c0141ac77b762c95fc6407114ae100ddc00409241a7530e69f01803b012514018002ee27da15b3638418718f648001c9e2f54862611f90c8c2342a98b5a9a45d22a7c276971ae8466961d5a984c68a17ba98734920d0a2803076024003426a2d7e584b697c0f264039284918d68f60aa91949d660c40038f31c218d448332a6bed641b9040aa91949d660c40d8008391bc9153e353098d241134707cd142f3580260f4eb9ac0326940b4bf23d2d44acb34512c544dc21976e030db61d16d0ce3861e4df01737a122de0da48a2732003647e2011f0f1b1e34ec50463122acc40664234a1064b8c173a3055249a901869c06cc409468c074ca0b46bc1e8a50932f0211ab0a72bd4210d17908047350029630504890b8e100ddc0040d7823d9a1a925c2eb2b1690b92b10f0000207530e1071e8d9f1f00a1b00506b1dedd8b257f1901c452b921177382d83b0129f0180002ee27da15b3638418858e31ee4f90224200e504bda4115a8fc8624712e50cbcc5736113420d4f19d5348bd4b19b11cd5f530e651401a49068001a130f078d11a33486a49101c8de2630c48a90a00c0080a90962c41d8a80534ccb49db1d1c726449c890d6e504eb8403774051dc00402780e8a50f6285132b16a96c8c0b430eedd86957f1611ec41c2025cc3c7510d468024e7a7a2da01c0210f0014d192a13031c7c02a7c060000bb87114a5b8d60f1001c78042b014a1ec1a7530e600124834007d4c3980028a00c04f530e60001d80958c9f018000ea61ccf09423bb1946c1af14e2900e8a144d6c8c0b761a55a0efc7b106cb0c409f146c3c7549876f7444e80939ee551ff1f00a5d83d8700e69241a1450060ec04f530600013e0300020f49483713cd08439ac2046bc53cae0cc2900e8a144d6c8c0b761a51ec6f09f0f711ced94333a0e45283b01251401f530601c0398004f85d83d80f2ea5fcb997e2e24d8bca3e2de9a4380730009f0bb47b1bc4850602a21001908b2341e9cd05b21012aa486ae82169548392fa62dfa169a921e00109818001c7802b2817203cba93a2e6388b88e192257e4486b7180edc201bb90146e00202f28f8b7a690e01cc0027c2ec27c3d8a1b24545c58b34f01cee38a24f64426103fb0a1c5ab0506fa186af03ab722559111496808a950c569013d0802aaa00e5058a4628c9c8300641e4290698d21620084874a4655e0f88d6362beab8cf00873886a3469e0d80499697635d950556380c5920548b40e2290beb7c22923259278009c10578988109d8250d80289f84348a09e3102dacc1883582f8b815ab001fab002daf01a7180edac0136a004a6505ab901466204a9781084f0de4eeb30a0adb4eab1d39ac39220d6430842e41ecba8b906c0041e9d735854e321dd286674bb9694260608780000e0138f9042f28f81c8a5076024a2803ea60c00027c0e01cc1c45b0a04f00155e1104ec6f24400e91c8955109f1310213f08690c2700549d1702b56003eca54732751ac6d01b19,
0x16542ba6505a0700041e81788e76ca18f261e3a8048986ee606d9883e3e0141d80928a00c0017713ed081b35163a1b45719c6f0ae6daa89b007f65805e4f80c00009f0da6b5a28f602c6900ccb31ba6a4061a701b310251a301d3282d1af07a29424cbc084000bb89f2840e4369aa35837474dcd1e6e40324c808925072328172010e732404dc7c02cc4094000bb89f010c7436b2b3563b0011411fe4fc5f93b10516c5b4531db13420b5706ed3c1934905964c50d8b0e561438b8b166e0c4537d0c371c515bf1af6e44acc20572e811cb40204f46e9a403312c761ab60cd1c2fb1320160c3e47f122dec745b74506a4061a701b310251a301d3282d1af07a29424cbc08451401a7c060000bb89f2840e4369ac96637423d9a1a8d7c574970bae4845dce0b650c7930f1d40244c3773036cc41f1f00a9f0180002ee27da10366a21b5950ae02e0f03fc473b09194aa4524490c3f7530e6001a130e2863c8011411fe4fc5f93d1bb16c5b4531db12c7635706ed3c193470bf64c50d8b0e560c3e38b166e0c4537b1d171c515bf1af6dd144c20572e811cb202c6900c9ad1a04ec12c6273559c2aa4615c914658380020f40bc473b66a4061a701b310251a301c6bc1e8a50932f0211ab0493282d1450069f01803b0120038f09f6840d9a886d654d7ca10ae1d373479b9075f32023598222d70684605ea4f46ec4b1d8d1c1f4b31c69f0181450060004f86d2840e49d1ad1a01f2c105f6f63a1a3308b6e8a13e03000027c369ad96638c7437a0f96dd145820bf2c81f34619d53856a4000e90c571ac032694719a901869c06cc409468c074ca0b46bc1e8a50932f02123f38e9f018249069d4c39800e3c27c369aa2840f01ca4448c2b8dbd883332e025b4c2355505727c0600038f09f072918d6a4315c1d921007aae1e520a7969e0c9a482c68e17ec5872b0a1c6c187c706229be8616f63a2df8d7b72256dba2897408e5a0109640591f9c74920d3a98734f80c00009f0da5081e039488918d28e3032694159ad09930c514bf23d71859dc2196e2850b864456481bd8e2a0d583d3524f9578441a901869c06cc409468c074ca0b46bc1e8a50932f02127c0600ec0480013ed44369aa0780e5228cb3651e8c006c014c382406b0cb04c6dc970ba4309732b32d0843431c13043c0071f00a1c452b84037700103921177382d8002ee27dbb009130601870488f66ca0992a0d8028868bc0d61621008e91217087800e3e014388a50005ddc2b76012c704c2042825989fa5d2865e62684148826227aae88e6ac1c00106e3c89da5c692089a285e68e0f9a5875358064d281607a98a5ba8b6a08065a8959668a258a896c0225ac01eb7467adc061b6c3a2da19cb38896ca0b76fc571be02e6f4245bc1b49326224886d9047aa4006c8fc4023e1e36bc11d968eb64a23d8b11362823189156620332cd0d4860962140fc8365ca0c92d82eb720a97092e1748612e65665a1086863838cd58530103a9870838f46cc3600a0d63be57a846ec59087800e3e014388a5352030d380d988129c603bb90144d180e994169c908bb9c16dca09dba028cd783d14a1265e042afe320a2803ea61cc1d8094f80c00017713ed0ad98834b250410a4504e91c2a9432f915014d580175983146456bd4c39800654cb1afb596c2d441e13a06e3c92c93b04a50410a4706250cbe46205b15014d580171915a8360020e44c2454f8d1c1f34b0ead4c2635e0346b00c9a502c0f5314bf23d2dd45cb3450d8044b5803d70865dba33d6d87459c44b6505bb861e4df8ae37a123264c44910db2289cc823d51f88032d1d6c9447b1e34ec5889b122ad0c0bb4284a908d7041b5bb05d251061c6d400a58c1412242e1a9018e100ddc004069c06cc4094e301ddc80a268c074ca0b4e504edd01466bc1e8a50932f0210081d5c7c029ab0a6c3841c7a3661b00506b1de1c452b762c95fc644af,
0x1b70185a404f6f8456a8039628c9c83257646474d601934a46cd59108b40e09e002898811232f22760949f843486138a082148a09d940b98c40b62e056ac007e2a029ab002c021ce6bc11dac01e6a00519505d6481b58e05cb34166ca033b180724b0659200be4405800e010d480c70806ee002034e0366204a7180eee405134603a6505a72422ee705b35e0f45284997810886a3407a05e239db2863c9878ea012261bb981b6620f8f80506c2b8a2803ea61cd3e0300005dc4fb420d644059dc7144e283ecc207f6481bb560a15781d48e10c9f0180002ee27c1b86b48f16cd6b2323a0ddab050b261f6af03a91c2199125720ec9d8a9157162cdbe861b8e28adc8959840ae5a01000e01086a3448cbc92184eac007d22827ab002d940b90087399505d92c1959206d9200bd8e05c9101601e81788e76e262048b40e09e00227e10e2e0566b007aca0337180eee40512863c9878ea012261bb981b6620f8f8052760963102d6bc11ecd05972422ee705b2820862a0296a0052c601c70806ee002006c2b93e03028a00fa98730005dc4fb420d66948d82c69013ec2892aa00e64006c4f80c00017706e1ad23c4d6f8c548a8616f824adc895b080b1a404f968116a80399001b18a32720c95d9191000e01086a3448cbc92184eac007d22827ab002d940b90087399505d92c1959206d9200bd8e05c9101601e81788e76e262048b40e09e00227e10e2e0566b007aca0337180eee40512863c9878ea012261bb981b6620f8f8052760963102d6bc11ecd05972422ee705b2820862a0296a0052c601c70806ee002006c2b93e03028a00fa98730005dc4fb420d66ac8807d7162cec9037b8e289ab050984136af03a91c2193e0300005dc4f8370d691e2d9ab646441cbb5c2b71857a5642244f00113b04aca05c93f0871881680439d1702b35e08eca82eb240dad600f59a0b325832c9005f650f586a0141b48814104315014b505b0c707c27959c1c452b8c07772028b921177382d83d02f11ced9431e4c3c75009130ddcc0db3107c7c0283615c51401a7c061d4c398002ee27da10391f03b195024354374d6910994168a18f261e3a8048986ee606d9883e3e0141b0ae6383e00017713ed081c86d2200963102d274341af01a9941680009f2840dc1c86d35a440573505b0c707c0380020f40bc473b650c7930f1d40244c3773036cc41f1f00bd4c3983b012514018002ee27da103615c971a28f6274341af01a3583743600a0d6160d5811912170388a597810a6505a70806ee00202863c9878ea012261bb981b6620f8f8050760240017713ed081cb1c1f03b5a78328a42fec586a27c812430e089a1058d1576920b29110ab0a2490702a9001b1088c541ac79058a4628c9e9591420c95d9188691e1f6c90376ac1e8a0966abc221222f248e455218f87162cdc188a6fa186e38a2b7e35edc8959840ae5d023968040d2019356112648f3b983a5c816035a442cc1116b856eb2112928391940b90087399505d6481b64b0659200bc3500a0da2b803804426060388a5352030d380d988129c603bb90144d180e994169c908bb9c16cd783d14a1265e04221a8d01c00107a05e239db2863c9878ea012261bb981b6620f8f8054f80c0a2803ea61cc1d8090005dc4fb4206cd458e8ae06ed583d5930fb5781d48e10cc892b90764ec548a8070084351a30f1d5c7c02a7c060000bb808072c7435b2b00adf1c524722a0b1a415ab0a24aa80399001b13e0300005dc1c86b6f891d8a91500c41d9390b1004243a3150d907c46c81124c6c7058405921c353480836281944c408d383c93f1ee5047c5560ec01c0210f001c7c02a7c06051401f530e6000bb90c2840f01cb1d0d6cac02b7c70490c7c2f248ecfd22a7d48652ba9873001c781e31d653590890e9b9a3cdc816099011acc1114f80c00009f0d7254d6b5d220971af01a68a3d89d0d0358374d58ec,
0x1728276e80a30e22953e03028a00fa98730005dc4fa464881b415211804835ff20f80082c520090d04180342025c42c6d1091f64352113a0044f4b5a3e00e43c0021303050d3c13f2d890c9594124a51401a49069d4c39800e3c9181ea4463a9006d1434829d11fb2928a00c0014207a908a054b1e401d229f448651d20a74a94bad1f9c788e76ca1a784920d01d809ea61cca2803000d0d2303c15ca552387f48a7d1219472849801eb822825e09f932a9485a2309e28a00fa9873000d0c1b89e00e9056aa435ac4180310b1b44247d93a1ee91c18a4504f56005a10054d400a20f216834a220b31d630501ab0234954f4890b8c747c06c0141ac8803615c8fce383d02f11ced9431e50809730f1d44351a009130ddcc0db310601c0210f00084c0c71f00a1c452cbc084e100ddc00409241a27c061d4c39945006000bb89f68420d76c504304fc7bb4c26890803a414f2d24163470bf61438d830f8df430b7b1d16e44adb74512d0084b202c6900c9ad2366a4061a701b310251a301d3282d1af07a29424cbc0848fce3945007d4c39a7c0609241a000e3c27ca103c06e1b4d524448c4e87b8ba20c95e0c878008475918866ae0dd8d8e062a1b247863b26286438579020b9c58b3706229be861b8e28adf8d7b722566102b97408e5a010348064d691b2760963102d6bc11ecd0d43560924b85d656455238f8352030d380d988129c603bb90144d180e994169c908bb9c16cd783d14a1265e04221a8d01e81788e76ca18f261e3a8048986ee606d9883e3e0141b0ae0d8028359100e22953e03028a00c0017713ed098e8f80704f00145b0a0504b355e1109117913f08690c2745c0ad5800fb5803d6505bc910daca08cb254e44351a71f00a51401f530e69f0180002eee34041420780dc36b1d48c4e98a31a6acc880211d4b250410a4504f15014d58016d6009b500252f0214c4095d4c3980013e5081e03748c4e8d691b4b250410a4504f15014d58016d40091ac03269411cbb1af6f8453820af2187031a2ca4ec7d90800cd600f10b62f6505b907260844a2c910db0b8d55242b0c94e700202a0148a9ab1d801c0210f0006a4061a701b3102538c077720289a301d3282d1af07a29424cbc0844351a03d02f11ced9431e4c3c75009130ddcc0db3107c7c0283615c1b00506b2201c452a471f1d4c39a7c060514018002ee27da131d6564552b90764ec8c433150d923c31c8105ce2c59b7d0c371c515b912b30815cb40206900c9ad22aca05c8070086a4061a701b310251a301d3282d1af07a29424cbc0844351a03d02f11ced9431e4c3c7571f00a0d8572471f06ac7606c0141ac8807114a0244c3773036cc41945006000bb89f684c759580522abc92184e48a09eb001fab002dac0136a004a5e04298812ba9873001c784f83c06ec752332935a4541c13c5eb16c2846143a4ed2e35707ed74233451ecd780d1ac03269415cc314571859cc91e6e2831dcc1d35781d48e10ce40323224af590894941c841c7c328172010e73242366ac7632a22a6a4061a701b3102538c077720289a301d3282d3921177382d9af07a29424cbc0844351a03d02f11ced9431e4c3c75009130ddcc0db3107c7c0283615c1b00506b2201c4529450060ec048002ee27da131d48e3e00f35903f6505bd610a924436a7c060000bbb8d06e1b523b2423611daf862b34352b385592e1753e0300005ddc98370da91d9511560e4fc21b124ca4ed2e34707d1702b34d096d24113451ed2cc71b5e034d60099410426b00cc54052694081ab0892e46b3504032d44acc91e76f058db80c373074b802badf0173900c92109c550073200364941c8c60d23140f0ca05c9a901869c06cc409468c074ca0b46bc1e8a50932f0211431e4c3c75009130ddcc0db3107c7c0283615c0e47c06c0141ac8807114b0605d41c3a5d4c3983b012000bb89f68491c838051f02565a022,
0x13581b4d78d995c198388a513e1741d809ea61cc001770781ae329aa14a364008391a20dc4f3612a4d086459d6135f877b95318e18a037e20ede89eb7620ade0834ae0cd2c0dccb23772d8decbe3873351803b0129f0180000e00f035c6514a6bc6c81935e414d6887352394d392634a3e4d18d995c198520d46ee3bebf8c8556a6154a9754ea59a189eb8206c1b00170a0701cad8b1a051a88833562b44f85d4f80c01d809ea61cc001770781aca131d1067b0d606d140074d783d4f80c00009e0d66aac60a41a8a9c02a4e652111938ac6461358d86f6322ad8a84561e14e64a2c98eabe619c49766fe5c9be96a586578d51400745284997842087800e3e0144f85d0005dd8e9ab15a0f4d706d14a3c4d689801220f8f80513e174001770781aca131d6a26a841b0727e10ca08218b815a2a02906c0041c8cea9c52189275276971231ae6bc069ae8466ae0fda984c69e0d9a684b6961d5a482268e0f9a285e6861b9ac2409949be64a2c9867125f9c19766fe5c9be96e58a5a9619662525891c95e3545001d14a1265e13fe3e0144f85dea61cc1d8094f80c0001770781aca13510106b44c00106e5f41c8de48c6b922a7c6ba119a984c69e0d9a684b6961d5a482268e0f9a285e6861ba64a2c97e7065d9bf9726fa5b96296a58659894962472578d5140074528499784fcd606d35e7359288f61c121083fd8503f2098db2184ba1086821e0038f80513e1741d8094f80c3a98730005dc1e06b63ad44d50091060ae619c43480645001d352af8d3ab834662452902000278d51ae3581b4cb32a0bac702e4960cb2202c06a0141b46e9ad0dd2bd425b2302dd84c1ab5440207530e65552975c473b650c3f8380020f456a460da0dc4f342106e4845b840377382ddc004043c0071f00a1c45283b01251401f530e6000bb89f0ba1c22a1356a00518e05cb18072440580d4028368d42842b4388a570806ee00204f80c00017713e0f456a5a68e17d89900b061f23f8916f63a2dba28964058d2019356350d480c34e0366204a34603a6505a35e0f452849978108d69d7e3e01520a364861f92292201249c9d96a47eb2ca10ad28a00d3e030ea61cc0017713e0f4368d41d8c7008b2a0492f0214ca0b4000bb89f0101b4d58d41d8c7008809544ca8121aa0326945686c0141ac5c59d112d8434c643ba1c4529a901869c06cc409468c074ca0b4e504edd01466bc1e8a50932f0211ad3afc7c02a7c060514018002ee27c1e94215a50d2187647e9dd208adaae7e2a89f6a9e6418d8e062a1b18990090e15e4082e8fe245c188a6fa185bd8e8b7e35edc895b6e8a25d0239680425901648c1b4a092548a3503600a0d62e2ce8896c21a6321dd728276e80a30e2294d69d7e3e014a28034f80c00017713e0f4a11a515a28ae30b39840adc5063348066470863560459127b63a64eaf088ab209cd480c34e0366204a34603a6505a35e0f4528499781092306d0005dc4f9ac0da9146a01934a058d5b009668a2df08ab70186db0e87041c9be0716f41f2c5032b080b2c105f69c6bda411868c6b62997a89a2f6259da28050d208ad47e432a7a76a9acb52206d0d8028358b8b3a225b086935a75d2192b0782ba321dd2869e38f8050e2296e705b352031569a1b80080d380d98812955954b90144d180e994169ca09dba028cd783d14a1265e04268420d3e03028a00fa98730005dc4fa460da95c83b276462198a86c91e18e4082e7162cdbe861b8e28adc8959840ae5a010348064021ce3563b19505d6481b5878ea92c352480b70121a2cd847b2a07a1012e6be87dac9b121b012312f78b8bc49e0022765a91f90ca9acb1200da63893ec68146a21c22a1332824940380421e0013da3b352030d380d988129c603bb90144d180e994169c908bb9c16cd783d14a1265e04235a75c9f96c4864af8f8050d8028358b8b3a225b08690782b9a10838c8774a1a78,
0x12861f8bc92070806d578b2b80081c603bb90144bb8054f80c01d80935e0f4a2803001c78d11a635043187b1c20cca988b1362ac7d91b2c0e027cd503c0cc1f03631f4f231ec105f2e8662bf0776ac1e9a30ce6a43b9a10cdabc0eaa7148ab47e6a509748cbb93da07b38549b00d170806ee00204f80c0bb805001c7987b1363ec8d9617813e6a9574656f4df1c50390d8661c58b36fa185bd8e8b8e28adc895b6e8a0bab1f9840fe5a0229640f8368f66ac1e9a415a68c339a90ee68845eaf03aaa00e6a7148ab47e6a618f48cbb81c0014f62653c82806e412c60406bc069ac0136a004a5e04298812a6505a70806d578b2b80080bb8054f80c01d809001c788631c20cca988b1362ac7d9197813e6a81e1ad0cc0041cb9106e02eae339ab20c5a821e48cbb93b94d4e665d3da81b0e802c094bafe321aa98b6961d5a285e6861b81e9d755e66cd58533585ce60a2b96e58a5891cb6689a578d5076024bb8054f80c0d783d001c78d11a6350c3d8e3212f02842e88713e1081ea6b35620e5e84935e0f400009e3c2942e05c1480f4001af07a944bc9200e229d3e0302ee014001af14a1700506d3701ac784903dd20cc1b24550c5d50c292eb0692690a00c4242e9074cce4cf938d282df883b7820c435644cb45d314e2cb637b2c0dca1139a2901e9ae0b80207530e0cc1c45290f001c7c028002ee0151048f5fd21d7e4814d11fcf232d1d6c8d52b1b424c5508b1353f0c0bbc262e90783a4181770589607114a0207530e0cdc7c029ae0b89f0180002ee4242e85395eadcd506d13e174d69d7078170040ea61c19b8f80528a00c0017735c1704c31d15ac8c2680549cc9c5631b0dec6455cc755f30ce24bb37f2e4df1aa0dac84360a003a6bc1e8a50cc43c0009f0ba6b4eb83c0b9c7c028002eec383312a21ab2209048422554040f195c1988780035a75c1e05ce3e0140017761c29433173140074d4abe34eae0d198935e0f44f85d35a75c1e05ce3e014001776422903609863a46402a4e65239193a6c64621990afd6363818c93862a1b18798092a19249a2491e18e46baa90e15e4295d9020ba3d9b27223a5c7a0e7162cdc4a83706229c08b16fa185bb981b9ab06e5ab4b8ea6ee2a99b7ea52dea2ab726f2d9a261400745287b0d80283585c2861f887800e3e014388a513e174001770781702400846904c6d90c13000187320644c9b8f0046382600310b5ca424ba1074a50adbd42754909551d2e6414a862d284e28401520f216834a220b31c0080ad2553c0242442025d04c9500700843c002130300038f30e640c89930046384304c12a21ab22090484225540407b61e260d696e562730d708735620e5706621e0038f80513e174001770782943dac8218261089cd0103a88780035c21cd5883e3e0144f85d0005dc1e0a561e2604f036002d08438392066b036cae0cc0ec04f530e60004f03c14a6a8d70871936115db49595205343154230605d90800c42cbac285515a4f032d276c94f73612a526560491371675849074cce54c638d282e18a037e20ede89eb7c4dce4cf937820c43c004643bb2c0dccb23772d114cb637b2f8e1cc538b32d174cd4600207571f00add8d947a3001b00506b0b850c3f07114a9f0187530e60ec04945006000bb83c14ac3c861af1303a9870c40124a257066001c78529ab1061fd2329548a4892187eea61cc0003c2861f87530e188024944ae0cc2900e8a13812f4089aa1317040db850b12242e31d107c7c0289f0ba000bb83c0d65082e0de0700058704806e02e0992aab20c4868bc48c6b922a7c840239ae8466a6131a783669a12da5875692089a383e68a179a186e010261a80149928b25f9c19766fe5c9be96e58a5a9619662525891c95e354d606db183505001d35e0f4528d921e0038f80513e176321dd63a20c1d809ea61cd3e03028a00c001770781aca11aa1302781b00168421c1c903,
0x155e682dfa094f80c000009e3cc3d8e31b650cb0bc3820da1fc929401e450c9383c0020dc3f8390f29153ea4318d55857d695015284bd6567d56418a465dc6ad510a50b80ec0497700a00004f1e61ec718db286585e15706d2e4d393d09f0fe0b9be86190079adc8952ea2165a010910280d2019b1a050d69096a202db0b9b346624d3ab8352afa6622f70806ee00202ee014d783d4f80c0000a42f01b4b909f355562b40370fe1aac503290c149a70792e003cb78aa0700041ea6206e02da80142ea216ab0afab20c64b065b180724405848cbb9c908b70806cd5aa2b9c16ee002013c1993d89a6b0078b9835b280ce4802f14a171579a0b7e8253e0302ee0141d80928a00c00009e3cc3d8e31b6485e1c138d0d61ec0c9ad07e69415b5651530c5159257f718599a331269d5c1a957c6bc1ea7c0600005206b13e6a9c586c0020e4668372fb5284bb430dc0f4eba465dc6b0369ab0a72bc6a8a003a0ec04a7c0605dc029af07a0038f0a461ec915706b4f427833083070004a187f06e4101ea6248cbb9af0476b0079a80144f681ecd059b280cec601cb382e03500a0da218b99947162cdc188a6fa185bd8e8b8e28adf8d7b72256dba289840ae5d02396804259016348064d687b2f2481ca09d72422dc603b55e2c9c201b0e21b0d5aa2ba028ee705bb90146e002013c0745085d65a3ad9288f6408518da12630dd1880cc8605de141d684ab8a0f07483ab7a0aa48210018858666562d217256346624d3ab8352af85285ce3e58d870488264a98e8688404b81d809ea61cca28032ee0153e03035e0f40000921c4308305d1845d0f348f0c72041717700a000bc37c7145c8368860141b45086b0396481bd8d028d585b3515611687fc550425000113f1064f45413b10513420b490596143e27918f5f83bb4219b5842a54a12f56418a465dc9ed03d9c2a4d8068c643ba9f0181450065dc02800e3cc3d8e3246586a83838555ce35be3827145c8a1039106028358330da1caca81eb140c9acab369c3b62e8438a42fd3e0300001c1c6b820735809f8833cd2044917563e1a80506d0e25e49017700a9f0180000e0e15be1724f16143e095b701865a0226f8b4da40417022c5bc99c898812de8d6b6aa249f84397012e5805e2820862e2b3698469a21178a8ac2b0854aa87dea618fab20c5232ee0700053d89906e412c60402861f9af01a6b004da801207a75e5e04298812a6505a70806d578b2b80080bc9204f80c0bb80528a00c1d809001c788631c20cca988b1964827cd507035a1ec6947b3c41c090377302d0c371780ba6b0b9db344d2bc6aa7c0606bc1e800e3c688d31a861ec71908a10ba34a3d9e26ee605a186e2f0174d6173b6689a578d51400744f86c0e01999021463684a12a5383c200d198934eae0d4abe14a170d783d0000278f10c61ec708332a2161984fc87152e0c4534f4336fc6b8360032e8118391a26900cd573f1191649ad02491977361186d44c283d1f49ec9197801e5d49d1731c45c470c99127244afc890d6e504eb8c076abc593840366ad515d014772028dc00412f0211a331269d5c1a957c2942e16f4d20ec049af07bd4c3997700a00004f1e638c683889f0d8308ba1e691e18e4082e0d8028b99940d62e1c58b3706229be8616f63a2ce889b8e28adf8d7b72256dba286c21a66102b97408e5a01096405a321dd348064a192735a75c1e066728275c603b356a8ae80a3b901444f01d142174bc920346624d3ab8352af85285c6203320aa4962455a0b9d16282320c97163c69e11a5064085212a536446a213ae365a3ae181312ee0153e03028a00cd783d0000278f10c61ec708332a2161c0330c22e879a478639020b83600a0d6072c68146a202eac83148cbb93da81afe321a189e06c0041c86c2e6651c58b3706229be8616f63a2e38a2b7e35edc895b6e8a26102b97408e5a010964058d201935a19a321dd,
0x14e6b0e4883590c21123867356020528d88c8774a183ce3c002b41df6582421888121c123a98734f80c0bb80535e0f41d8094920d0a2803000024b985c3d69e5a33504022780ed950c1618a6db80c2284dd27612cdf069db61d01c00537a3281ac17b1411906525b1c11d084ea0a51b1190ee943079c78005683becb048431102438244813052441a86d0aee0c2e4861086bc1e83b0129241a1450060000497371a174008391a00dc8d93b4b8d0c5703d4c4d147b35e034d6009b500241b0051ac0321ac179a5046e301dcbb1af3282d5c80a3310254bc0842780e8a15281c5d45be11491c339ab01068cc49a75706a55f0a51b1190ee943079c78005683becb048431102438244861092441a83b012514019af07a9241a0000125cdc185c114e08ca5bf1ae5c835b7b1d16dd144ba0472c80b1a40326b43438c0766ad515c80a22783332b168c9447b1c11cc68d2b16226c5046310198c382442e1fb0a07e42117907ce9c1b2e506496c152e104c6d90c0ba6a55f1a757068cc48a50b9c7cb19af07a0000490e090e481b001abe9ec1cad848cbb9ab2ff6a26141e8fa4f648cbc25f9121ae473ac0e01b991aa584cb91c201bb8008157a0db90145be861b722565a0107162cee38a29840acd201935a1a1958b485c3f59288f8503f18e08e8422f18b1138365c9880cc82a5c0d4abe34eae0d5aa23466244f0666346960f9d36282320c92d61c122098db2181745285ce3e58c1d809ea61ccbb80535e0f40000921c5c83580106e1881c95aaa00e6b38556920b1232ee07a98ac287c6bc11d3d89a6b0079a80144f20a2cd059b280cec601c0d4028368862f2481c201bb80081c603b55e836e405172422ee705b6fa186dc895968041c58b3b8e28a6102b348064d68686562d2170fd64a23e140fc63823a108bc62c44e0d9726203320a970352af8d3ab8356a88d198913c1998d1a583e74d8a08c8324b58704882636c8605d14a1738f9630760253e0302ee014a280335e0f40000921c5c83806e0f8df4309732841c53fdb912a5d58f86a46a9d4734b40456101606d1ed618a757e0eed20ad34422ed285ab4219a0e0008370c55401cd52665530c7d670ab5284ba465dc9cc4e27b1349dc30279051668655941376302035e034d6009b500240f4ebcbc085310254ca0b4e100ddc0040abd06dc80a29f01803b0125dc02800e3c29187b1162ac5d8eb2465427cd51ad0d027e438a90e0480bc21e6a20a62a8212808109f8bf89a13e298cf06c0041c8cdaac2bea8039a9425d232ee4e665d3da034ee53ec094bb1639ca187e692089a285e6861b9a783607a75cd606d7062295799b35614edfa949766fe5a961962472d9a2695e3545001d4f80c0bb80528a00c1d80935e0f40071e148c3d8ab1b13c198079791525ccbf17126cd3c1b47a1a46b036b773026ac29cbb37f6cd134af1aa2800e89f0fe5d4c248613e5bd348700ccabcd03831156fc3db2d1d6ca5bfb2511ec68d2b154230c0bb42c25f0a12a41f5bf0605d1060bac743430e091080974132542942e71f2c65dc029af07a0000490e21817430db912adf069cb4021204f39a4032d25655693c1191649ad02491977361186d44c283d1f49ec9197801e5cc711711c326449c890d6e504eb840366ad515d0147700104bc08468cc49a75706a55f0a50b85bd349af07bd4c3983b0125dc02800013c798a32c55c1c4ba09f0fe0041c87906e02eab0afab20c5232ee4f626aca09b6a0049a78366b004c1e9d7358064d282355e2ca5d8d7356a8a6204ab800825e04213c07450a94346624d3ab8352af85285c076024bb8054f80c0d783d0000278f31c636c92df87b1356514427a0cc2800e89f0a37241db8d0f61a80506d0feabcd05bf4122942e1792409f018000013c7987b1c636c919432c0e0e08330867162cdbe861b8ea6edc9bc1400744f87f4f680da78322e6212c587290e15c5285c,
0x121a8d003804276972a884facc18ab001fe3e1a2ac00b6862781b001072106262042861f9ac013988129af01a9941680484828a00c1d8090000f1a889f35ad59a23482804f82e25c274341a28f60d88d41c0014e6271a18ae4f20a035a214ee53d3aa0206e1a2cd0ca07a98ac6040b1639daf01a6b004da801269e0d8d601934a08dc201b97635e6505a98812ae00209781084f01d142a52df08a704170d4abe34eae0d198914a362321ddad077cd580848e19ca183c6582418e08ee3c00218881842750870480760253e03028a00cd783d4920d0000090904cc9f8c02825ea2a8708a46bc1e06c69e0cac58720d81953c828b18101a806e2e214a4385d0e2199c908b70806ee705bb800804f05e2860f38f00021c120b985c28a00d3e030000025c105c00e90c3b24166755c3ca451960e0008370d88fce394307891c339ab011c780010e090d3c1958b0e41b032a79051630203500dc5c4294870ba1c4333921177382db840377001009e0bc5cc2e2490680ec04f530e69f018000012e081e06c1545b807c960ca5d58f86a0145e49017700a9f0180002e4e15c98702e09e03606504e910365580169e41458c080d403727c06000004b820780dc360b3b8e289c50869840ac3600a6fa184d20190d6072dca0135a04ac68146282320ca4b356020d198934eae0d4abe14a362321dd2860f38f000ad077d96090862204870482e61725e04270806ee002013c178bc9200e2198d783d4f80c01d8094920d0a2803000025c13500dc219c58b36fa186e38a2b722566102b968040361eb348066ca81e35a04dac86c2820862a02963823a109d4356020d198934eae0d4abe14a362321dd2860f38f000ad077d96090862204870482e61726204a13c178bc9200e2198d783d4f80c01d8094920d0a2803000025c103c06e9e1223510d8256dc061968041be07c348066c202c35a069a42796be0b5a39ac48001e318258967652184e274966b001f48e19cd5808346624d3ab8352af8528d88c8776b41df658242188812e61726505a70806ee002013c1783886647e71ca183ce3c0008704835e0f53e030ea61cd24834076024a2803000025c103c06e9e1221406b21b12c93b04a50410a4504f18816c54053560058360020e435a3f38e0f53135e08ed5c1bb4f064d600f3500296682cd930fb62c355940676300e38b0d92386086a0145c00786d0ae5d4c216f4d491c339ab0102946c4643ba50c1e71e0015a0efb2c1210c44090e0905cc2e38c0777202eb84037700103921177382d89e0bc5e4900710cdd4c3983b01251401a7c0605dc02a490686bc1e800012e0a4385d67490003a430ec914445570f357c3d2490680012334e6ac8f81c86b04b1881693a23650c1e2470ce0038f89f6be0f0d68370d0781b08c307a3e8bc00f2e29b4ba98493224e4309f2de9a6b41df658242188818c8774a183ce3c000870482e6171ca09dba028c4f05e076024bb80528a00d24834000025c10710cc27e438a90e0480bc21e4e665d3b94f6a26bac094bb1639dae8466a6131a684b6961d5a482268e0f9a285e69e0da64a2c97e7065d9bf9726fa5b96296a58659894962470d606d14007523867356020528d88c8774a183ce3c002b41df6582421888121c1213e0302ee017a987335e0f41d8094920d0a2803000025c109e0bc27e438a90e0480bc21e4e665d3b8606a26bac094bb2826dae8466a6131a684b6961d5a482268e0f9a285e69e0d9ac01398847e64a2c97e7065d9bf9726fa5b96296a58659894962470d606d1400744f85148e19cd580814a362321dd2860f38f000ad077d96090862204870484f80c0bb805ea61ccd783d0760252483428a00c000097057202e9ae6ba119a984c69a12da482268e0f9a594e69e0da64a2c97e7065d9bf9726fa5a961966252c39426a0878d606d1400743500a4eeb30bc92013e14438baeb920edc685d0da15dc185c,
0x100e90c2714104291413d6003f15014d580168fce39430fc51401a49069d4c39800078901a8b5927cc55a40370c603cbc9202de7c03889f2e6210b885292a192438572ee0153e030000e09c81740da15c0796f3e05cc421710a5254324870ae5d50e06c0145e4900713941ac0e2773349d54327350a5dc02a7c060001c1385356c75c858c0bc0ba401e66fa184b9901b728064a864628c9dc88e920c01ae68f3216200848749901120f88d6502e4baa1c0d8028bc920008738389ca21a8d08780000e011920266540918e0116361bf8f8080d6070d501934a08cd180e34e035c201b35a048d480c97635e6505a98812ae00209781084f05c4ee6693aa864e6a16c68146a212450a94b7c228bb80535e0f53e0300121200003c70612520aaf2486a8439ac2042900e9af07a0001e0a013c1709f9ac2052f4248a403a27c2e0a15296f8451af07a0001e3836a21246197814d264498700149cc4e06b4429dca7a754056686558b1ced8084b5e034d3c1b1ac0bc1b42e39413b2ec6bdd014733117cca0b56f8452790516302017700a9f018000078e0da889f0b897cbca3c2e6b0c3800a4e48d435a214ea80ac58e769e179be861b722565a045628c9c830062162008487483e2353b86000873aca1eb21a8d08780000e011920266540918e0116361bf8f8083540653c828b18100d480c978109c201bb80080d380d988128d180e994168d282397635edf08a0da170bb8054f80c00484835e0f40003c706d444f9ac0bc0d4b92e6b240de4802f2f2481ab07a0d48d4389caabc2213aa0648801d21af3b3044523ab66b856c1c00106e17939b4ab140c91f9c72861f8528497180eee405172422ee705b2eac7dc201bb800813b8606b007aca1eb4f20a2c6040482656b21126502e5be861b722565a045628c9c03804b8647a5f1f163c566931467162cee38a298413591114a543150802a416290830062162008487483e23486a3421e0010698d41e42a91957426060021ce6540926505a6380465e04264809a6204ae3e020bb8054f80c124834ea61cc1d8090121200003c6a227c361ac356c69a785e00e91cfc24309c91413d564335800fd580169241a00047cd458d359480d3c1b85e05d200f337d0c25e4905b912a1c5d81732032d022c950c8c5193b911d2418035cd1e642c401090e93202241f11aca05c80439c4351a10f00001c02175396c901332a048c7008b1b0dfc7c041aa0326b41b34e0b89e41458c0806a4064bc08469c06cc409468c074ca0b469411cbb1af6f84517700a9f0180090906bc1e800078e0da889f0da170e700549c43c0032404cca81231c022c9c5631b0dec6455f1f0106a80c9ad0bd31ce34b91ad7290735803d6f058b8e4496505bb802bb248f7c9106b2109b9720b85e4549753085bd3548657b62c739a90192f0211a701b3102538c077720289a301d3282d1a50472ec6bdbe114024241af07a9f018000078e0da889f0dad382e061b72255be07196808ac202c6907d6a8039628c9c830062162020f88d6362bc8492caae33e0ba108a42faa79900087389e002626c1d920546541558e03121a8d08780000e010a082148c46eb3062ac007f8f8688a80a6ac00b06c0041c8d0276c91a383e69a12e598e36bc068a187e9941689f85d4f80c3a9873012120a28030760240003c6a227c36b4e6b32e0d685e0b84fc2eb49044d147b358026d5c1f9ac03330c511ab6012d44adc61676d8745b80c2e2831b7a122df01748e1831f86fc803cc5c007aad6bd7382d9a90192f0211a701b310252ab2a9720289a301d3282d1a50472ec6b9af07a5dc028000796fda889f0dad38b71742f05c82e0010722d81b8298b43fe2a8212801701d809000d444f9ad6acd101e34827c170008370ac0e476c5d0871485f83b0120001e34e6b24fc2e83a64495eaf85020ec9c021ce8b40e18a839648151950556380c49e00248c46d878ea,
0x147c27cd21ad06f5853b44d63b16da400d0326ac2b9a90192f0211a701b310251a301d3282d1a503c6bc1e80007827cd600c024d44059ac033564189ab022c75390050664351a323074c541cb240a9c7c33a4600e914441a901890c272412926bc1e8090909241a00047d2f4d31a23480deb0d50abc01c5d1064af0643c10d468c3c750090900038f31464401419a5761e3a886a34008ab483b276380c78f86700ea819183aabe14189b078b40e1a6a186541559205427800a28aed48c01c9d825486138a082148a09d8a8638c40b6b3062ac007e2a029ab002c1b0010721a09f85d4829e5a783268e17ec586ab06ae9a482c90c14a3f0df6ae0dec287c2e003ec9ae66bc11dac01e6a00513c8282ea216cd059b280cec601c910160b7abc0d4028368860e297cbc8662e6651c58b36fa185bd8e8b8e28adc895b6e8a26102b9680425901647e71ca187e706125c201bb80081c603bb90145c908bb9c16dca09dba028c04848ea61cca28034920d01d8094f80c0bb8050000f04f9a503c810a08ff89a1062d8b628a00c001426acd209f0390d0dc20b9d10040548500600a45884b1620ec569a32561e3a886a34426060878006246438f86700e85523007a9c85d969df48a7f1219fb4827e81b001ad27801c8d168c795b08c38fc6d64c8930e04811f9c78c8774a187e012121248340760253e03028a00fa98730000f1cab7a2f2198e50702409d51ea734785e0332770c1650f586d0ae5d4e5b500289e41458c0bce4474dcd1e732022328172010e732404cca81231c023c7c043830932f0214c40953282d3840377001027c0600242400007827cd61ab0ae9b4b800f93224cb98962de9a438066728276e80a34ee182ca1eb0da15cba9cb4f20a1a8014b18179c88e9b9a3ce640446502e4021ce6540926505a64809a6204ae3e021c201bb80081c18496380465e0422ee0153e0300121200003c13e6b0d59780cc1422d038abc0e89e00248c01c9d825486138a082148a09e3102dac007e2a029ab002c1b0010721adab83763c566c987da4c519c58b3420c5ee38a221401a6104d2122ed912578321e083b2762a1a18d06627e176e1a0b69e0c9c395eb161aa470c19167b6430522e0195af0472e60d6cd0599200bc3500a47e71ca187e7180eee405172422ee705b00e0108780021a8d1878ea482656b21126b007aca1eb0da15cba9cb4f20a1a8014b18179c88e9b9a3ce640446502e4021ce6540926505a64809a6204ae3e021c201bb80081c18496380465e04228a00d248340760253e030012123a98730000f04f9ac3565e0380660d691d5b3840377001038c07772028b921177382db1c0232f02132a0493282d32404d3102538b16771c514c209bd4c3980047c27cd61ab69d70991b1f6ac0e43596648801ca020448e2bd2187689a106ab8790700041b8636920b2c287c6fa186dc8959681151f9c72861f920995ac84489f85d69e0cac586a90c148b80652e60d64802f7180eee405172422ee705b0d4029ac01eb287ac368572ea72d3c8286a0052c605e7223a6e68f3990111940b9008739950249941699202698812b8f80870806ee00207061258e01197810ba98734920d0a28030760253e0300121200003c13e6ac3831b62a1a15b2460d60e0008370c6d5c1bd935cce2c59b4905971c515850f930826b7d0c2c888a31e2b36e44ad2a18b498a34b408a8401531464e82c5210600c83c8520d31a42c401090e948cabc1f11a8fce39430fc01c0210f00084c0c10d468904cad6422570d05b872bd22cf693f0bad3c1958b0d5218291700ca5cc1ac9005ee301ddc80a2e4845dce0b61a80535803d650f586d0ae5d4e5a79050d400a58c0bce4474dcd1e732022328172010e732a0493282d32404d3102571f010e100ddc0040e0c24b1c0232f0217530e60ec04a7c0605dc028090900001e09f3586acbc07063419827d5007313102246,
0x1000504050fe8980080013f0124601e0016920080044c0040b13e030b0a00800349004532c28020009d40310fb0a00800273008185be00eb722543896f9680413d8b04ea3993990d348066bf077356045a101763a012238dc61e3ab8f8067180edc201bb90146e00209781084f01d14201cd4abe34eae0d198914a408d68026903253c9ff4ee7f81e00135e0f53e03028a00c04848001614010710d8ab1be8610d62e13aa904e6a3edc895b3a2265a0106c21a4d20198c8774d58084f63d4a183c4ee7f93c9ff346624d3ab8352af9c201bb80081ca09dba028c4f01d14201c5290235a009a40c90780053e03035e0f4a28030016178f80662e4280321128c4245dd272b30643c10764ec7cf880439cc5422cbf3bcca81232404c6a80c9a50212d44adb80c2df0070712de9ec582751cc9cc86d7e0eed080bc471b8c3c7510d46843c000070089dcff2793fe68cc49a75706a55f4c40953282d3840377001038c0777202889e03a284038a52046b4013481920242403c0026bc1ef530e69f018145006002c2b1de3c0104c005172c74e810d468c9c5632309ac3c29b29089c7c7a1aa03201d099a502cc84b9cc945931d57cc33892cc4a4af1aa68cc49a75706a55f0a52046bc1e809090000d60a100e5845001d9680884f81e14a4a41e001000d24d680200227c0600007800464b49045610009ac0052d4b08a00b89f018000078278008a62f22a64309f0e00053a94c4e643dc184969e0da5d9bf4ee536c3a006961d65b9624f2d2ec7b4c6a6130d600297e7045005c13e030bb8054f80c00003cb080044c005172c74e810d468c9c5632309ac3c29b29089c7c043212e66a836caf1ab30ce24c755f325161a32792c48e1a727d2dcb11a93152fce08a00b827c061af07a024240000786b0011942e4219c603b0d802ae411f0d6902628136b2005231ae9784fda821e4ee536c3a004829e5ae8466ae0fda984c69e0d9a684b6961d5a383e2861f9c18499662525b9629726fa5d9bf97e706619c49928b1bd8e8b6e6e9be861b726f1c58b3b8ea6c5005c13e0313990f6920b0bc9204f80c3a98732ee0140003cb081c0d68014c64e80146143a4f41c56422516c28328173578038044e5544fb3240a850410b1c062c5431d6003f15014d580160d8008390d04fc2ea3f38e50c3f1a32792c48e1a502d2cc4a1a727d2dcb10a00b827c0610d469c7c339450060242403b013d4c39800078d21a73566b8901a8cbd48ed64008b3b8e289c52e69840fec90376ac1a09f85d69e0cac586a90c148b80652e60d5be9b69200bc3500a2f2480388252eac7c368d02762093a94c89a106c28c96920781c0014ee1801b80db2826dac0134e62713c828b3432ac60406c0425af01a6a0048d600c728275c908b7180edc201bba028e6622fb9c16e6505ab901466204ab800825e0422861f9c18492ee0153e0300760240003c13e0306197814d2644997700a001cab614f09c93b2740e2094619784bf2644997312c1c00737d0c36e44acb4045610163840377001038c07772028b9413b74051b6021333117a79051630203500252f0212770c16504db580273102517700a9f01800013e6b5a481e1865e12fc991265cc4b07001cdf430db912b2d011584058d2006c5a070c701893c005131022464b24fc21a770c11702b56003f6504da3f38e50c3f3840377001038c07772028b9413b740519a503cd8084ccc45e9e41458c08091413d5801650410c54052d40094bc0844ec12c6205ad780d1ac0193282d17700a9f018145007d4c3980007827c1bb5901a0d64802f2e41f03500a0da1c40038571a9e2c2b7c0e00397317306a5e49037d36d240178714fe1a91a97563e1b450b8b16771c514c207f6481bb560a157803d5109e9d4a627321f61464b84037700101a701b3102538c077720289a301d3282d3921177382da79051630203500252f02117700a9f018000,
0x2a70d6000078005a10026c200c0000002e0f000c47004001a10020d20f000c64008001b08033b651401943004002238023ba5140194300400232004079c7801000286008eb83c0026b000000e3c008431792405ccca06c5581c4b7b8b166e0c4537b1d09e548dc71456fc6bdb745167444b7d0c330815cba0472c80b3610d36e5009a4033190eeb145406ac041430780187a27b50e9dccd71e00a1ac0e58d028d4438454004c700038c076e100ddc80a37001009e03a6a55f1a757068cc48a100e2948127c0609cc0227500c0f0009af07a51401800358000745b7600de848db80c31f86fb7c05c5c007c803cc5cc8096f3e16f8454950c8e082f3911d373479cc8088ca05c80439cca81232404c6a80c9a50125d442c881401b1561792401c4b7a7b1609e463a7721d5f83bb4202f11c6e30f1d468cc49a75706a55f4c40953282d5ce0b6ab4d0aab2a97202886b0396340a3510e11500131c000e100ddc00402780e8a100e294811af07a5dc028090909cc0227500c0f000a7c06051401800359c78028862e6651c58b3706229be8616f63a2e38a2b7e35edc895b6e8a26102b97408e5a010964059c603bb90144bc9200e25bc362ac0d6072c68146a21c22a0026380013b90e4f231d3d8b0afc1dda101788e371878ea70806ee00200121213e030078004a28034ea0193980400027f8f1a50124cca193528a00c9f8092820280031d8a8008a19434b690c632413248fcc8b156e356418d1d636919772100549ec5800202a83c85a0d28882cc757e0ee014d352553cd080bc2025d11c6e30f1d44351a21303043c0071f1e8abc591ab02201dbbcbc0857001003c002504051450071300117700a0242427c0600004fb1c0002f626002]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

def F_4 : List (List Nat) := enc2 4 4 (rowFun 4 f_4) (List.range 16)

def c_Kw_4 : List Nat := [
0x1000ac40000000000000000000000000000000000000000000000000000000f682d00062c0000056000157aae0006281f0001b60000000055a0000000007a0000000000000000000000000000600000000000000000000000000000581ec3d600000000558000000000001cc089893d4000469e91b41c86c800048aad550000000000000000000000026552aa000000000000000000000004618830e00000000000a9c000000000b1532a5000000000000000000000015e618c280000000000000548000000711b035c002a3000000000005440001592815ca8400000000000f400000000000000000610c1982302000000000000000000000000000000000000000000000000000054049d4f9e70000006b0d5000a78380003cca746a000000000f2800538000c00000000000017f000a6c0029a0000014c8000000014c0003c8000000000005f819800084054be97c2f60009300024a000000d33c60000005f52e5e8000002f2000bc0003c40014b0000005dc000000000d94aa94000000001243c20014980000000149000246000000d2000000001e0000000bb000116a44001222422b4688ac000a400028f51ca354600000000000000000000000000000000000000000145a8a00000144a88000000902873be0000000050c000000000000000028500000000000000000000003bc000000000000002f049508a0d410002eaa040017450000000173000000b9000000000000000009fc0000000047d3f0000004793e8004f8000000004f60000027a000000000004f2000001712e05bcb716d0009e13ba764ea0000000000000000000000000000004e8000ee9dc00076cb60000000008e8004e60000011c000001390003b4000000002d62283788915600000271000000000003b2000000004e09bc000000000013726d000001360004d60000011b4d49a5340002d4468b49d80005a0002673ae0013300000000000000000000000000000000000000000000000000000000000000000000000000132a643ac07c0016700000044087000598001190460002e80010c000000000000001e00015400131a624c2980000000001b8000d000000000000000000001182ca7552f8003a8000000000002a40005c0640ec1508515029c5300000000018a5e10800000000000000000004ba0d52e05b4b6000000000000000016422e58d2d000000458000000000012c8294b01680000000000000000000588679612c0000000002be000000002bc1648a9d34ae000000002280000025606829467113090748e89d0000954001120000000000000000000000000950000000000000000000000000000000000000004a60008895d0000000d822000000001100b03340c000000000002524a20006600021e00000000000940000cb000001278000000000010e1480000000000020c8685708e050650820da000000000d800000056146000000000001ad27000192000860000000000010b000204000000000000005549a000000c8214000000004984240000010000000000000570ad800000000510000002848404120e4188290400073c0024b494925240000000000000000000000000000000000000000000000039c000638a00000000015a18c00000000000000ac80018a00000000000734000002b0000000003980000000000055c0006a13e150348000000012389e0d000000000000918620000fe0000024548840c00000000001219564842744e2410000000000018600081000480554000000fc0000023f2a854ca91010008f8e59ca392000000000008f400000000000000000008f0a89c80008ec4da3a4720011c000184000000000000003e800200000000000003fca814f1fc000000fd1f8000000001f60004d00046e71c000000008d80014e1f4000000001f2000001c638a7104c80046a5347c0f738605c0d01c0260180400f00601403804,
0x1000000000f6298000000000000000000000000000000000000000000000000000000000000000000000000002960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a80000000000000000000000000000000000000000000000000000001bf2940000000000000000000000000000000000000000000000000000000cd000000000000000000000000033300000000332000cc4000000000007a8984668c8df330000000200c137a3003e07b000cbcde2312925205f8000000000000065c0000023037651d9694645e00000000000000000000000859632b45cca994b2837400000000000001168000000000000064ec9992800648c8c00322000000000000000000000028a6e45f3216406e0339b717a3d079a2c63e8acdb1b5454510da0f236600000000000000001434528a1139b21e26c4d81af44c8951222335c6b400000000000001ac4448851021f3566a90f1a9350c78a131d0a6c700ca1d43869c5e21b434c6c7800c634c658c000000c5d8b3156280000031301a00805000176118058010126980000e624001888000000000031000000000000000000000000000000030f00000000000000001870000000000030d00000000000000c30000000000000030b00000000000614c2400000000c21838000000000000060c00000000000001828000000018230300000000000000c0800000000c05800000000017fa195fcbf57e2fb282000000000000000021834a00000000000000000005f40000000000000000000000000001a40000005d0000000001f82512e000000ef0000000006603c0017c800000258180ee00000000000000000d19401720000000012a0000013f3446840000005e00000052000000000280240017c0000001e87685100000000217000000329a00f200000000170000000ec12885800000000854000000f03ac3b8000000005b8000003a832214000000000760000004983a4260000000002cbdc0002e040bd800000424000000005ea8457a0000000000000000000000000000bcc0000000000000000000000002100000000000033e000cf0b627c000000005e44f40013c1d2001788000006744919c000000002f00000009d8e841e000000000000000020e1cebbc0013a0c62d4000e641a1410604f08abb8cd800000394310e400000176aec0000009c8b41c600175a0b5d40000013826eba4001365d0b9c000001c4244708005cc82972800000668702e40004d57180000000104934410b88cca0704eb850319840a0017004e408000000005be0016f0000000000000000000000000000000000000000000000000000000203000000002dd00000101044402000002dc5b6b68000df1bc0000000000000099ad900000000000000000001325b000000000000000002003fe0000000009a000001fe5aeb5800039166000000005aab5026197000000002d3120000fe88f262000001fc5a4000002d13f6000000000007e8002d032c1d49800059e00000000000b38caacd00000000194000001661935960000000007064859000594001648b1000000000001ba000978000000000000000000000000000b2000000000000000000000000000032200000000000b1cc81f958c7e00000058a0016218f25c00000000000b0cfb92d000000000000000016118e2580000012b000000001f6000000000000967d408000000128c68613e800160800000000952c00000015f80057c0015e88e578000001f3576ae80000000000000000572ae0000000003715bab60007c800000000000f8800000000c62b5000000002b40004a4f800003a7bc218000000003a037000accf70005640000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000468cd800000000000000000000000000000000000000000000000000000000000000000000000000708e09c0000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_4 : List Nat := unpack 11 c_Kw_4

def c_P_4 : List Nat := [
0x1038834d520b35304ca62130140038f21061c42ce48030064b80481c860726098f700e020028dca689d10980a001c798732c2127200180325c0240e43039104c7b0070100146e5344e884c05000e3cc3996107374038859ca212724839c88624b80100300ab119691164a43e4ca109224f0360040d6134869ab8f66e804946a58768bb0052ea9b9c696598a258b9a6b2e29a8b7a6770a2a25e82e2f28bd3c9834ee6093a9814e6602cea7572a59e6694070c45e5f0946fc58e5b0b76f4586590b66f0576580750e23d05202000e02087800a689d10980a0de504bdaa156470bddae075abf5d7afe766c01ddb04790bd9dc303780c1c001af6efc79089460081b49e06b09b2406647b20c1bca08006ee1c1c61754dc0103684f0d6136440c98f641437941000ddc383842e69ac0206d09e1ac26c881031ec8206f282001bb8707085c5350040da13c3584d9101b23d9030de504003770e0e10b7a6702c9f4a227b3709fd51f871de000382724e89d93c17945e0388594c2123dc838f6824108869ab00800c049460061cd8704000e02087800a2e5a4001afe3c8463d977374010359390da13e4590d9101598f92a6387d2110ff8423f88600e20e518849ba2168bc388f470a2a25e82e70c45e5f09414808105a67a3246906a6aa369ad07a6ea3e9bc37941776c11591c2f76b81dc3030006bc872112ee024a300e21a3fc839462126e885a2f8464a8040030061ce8b96942006d07a7741a9d905a7500a3729a27465a4458f10d62c42989108620569870402ec014bcaab4260288780000e0238faa64f24813b8ac4ea341398ab2ea418b99052e2410b7903932bce451399044d63f1348f8662bf2df8f4134350040dabd0bdaa10de504003770e0de5bdb7f70ee52cea7501c42ce310728c424dd41b3e4020018030e643510d1723201c0410f0000038f30f62e0110520c41e9dc071091f041ca34173e2020018030e64351010b35545cb400701043c00000e3cc3d898044148353b18b8282600400320c0380187321a87c859a92126a28b9d700e02087800001c7987b1100882d3a81b4229dd07a7641a9d505a7400084a9a27402c9f4a227b3709cc55a751a09dc562792409fd51f871de0003857f2f2aaca227c02c5e002a7b34c5dc5df871de9fd5197b5420003816e2e05c8ba2724e89d93c71f54c70958b2b55eca956a2d556ca554b2854ec9cd732c56abf3ddae0f0e3bc002b2384c57c38ef0009fd51b14f0e3bc0017b542c4fc38ef0001bca081235211cd38bf34a1ecd187a95c054520021424f84f827b84aaee09e855870955aa6552a8d53aa155ec6cd5818562c70d6852e3c02d59b1d35e507a90ef362bedd5a18146be9ddb04770c0d5aafc001e1c7781234e744d287b3461ea570151480084f8651423acd4b26b92ab2dd2a635e504d68523560638f00bea43bd53aa1552a8cd8afb75686051afa780c1dd9b00f76b8000787556a98091a53a068c3d4ae02a2900109f07c284749a964a69d91dcb55d6d9519af2826b4291ab031c7805f521dea9d509b15f6ead0c0a35f4f09843af5fdeed70000f0eaa55181595e73c520023440484f83e142248d4b2434ec88d2b21b96ab6da2a135e504d68523560638f00bea43bdd5a18146be8d8afb784c21d6afdf76b800078754ea85886285ec001e42f661f8a17b00078cc25876285ec001e130861b8a17b000780c1d866285ec001dfb066178a17b00077ac15856285ec001ddb046118a17b000770c0d836285ec001dbb0260b8a17b00076ac05826285ec001d9b006058a17b000762bfd80e285ec001d7afe5ff8a17b00075abf50c6285ec001d5a18633eed7000056abf18c7bb5c0000d8afb62feed70000146be988fbb5c0003142f65f78897d30e3dd8957e00601ad08c8e275fbc780583a08add970629431d487786e624ea97b7866342898b61b5fd8758061f60788583e2b612003ddae0,
0x1770c0d591c2f0e3bc0027c4f3d48b886b3780fcd61450009f0bc75214aac12694a2dc014bc9b72ee3c8ba9b52e650cb88f12f6a87c38ef001d489ea7c4e66dc039412b250cab13f13c4f42993b0d117500455098000a23516b2c741ea4c00e50d1f1412a64fca913d2a2000a230e27511d1f019482a211fa874867792385d48a122b1201ac037aac038000921a8b596b6c701ba3a00c0dc218393240f41bc5f13f1203ec472000001d35b688d089da343d2d442dab007e6b0091a9378290011af15027c089a714e694531a314aab4f45c00e46c57d8a35f4ee181ab2384001c28a03552f0f400300a2340192d6321699205c9721e26201d0121284f0026380a45282e8383ea1014f852269dab01780c1c51afa770c0c005bd140018859ab97a5300206b16a1b459c930432108586f282001c7b800e05bc7b80e21a8d08594c2123dc838f600043a098f600a5dcdd9754605cca417128e5bc5f17b542001392744ec9e13d1780e28bd710703651f05096e00a5e4db9771e45d4da9732865c478f871de5ed508006f29cd0f012356958d49bc34e2fcd287b3461ea58075362bedd6afd0006b9532a8554ab1881ac14a6a83acb1228290dcbad5fbeed70000562d10d69a942a278014b622c2941f9ac28aecd800a35f40013e178ea4281a5dbb5606600206b5d01c4a44821001bca08006fd61d3b06c2e660c0206b40e1c45f47c1421bca08006f16053906c2de608314881041c0a27871de001a8b854fa5e4a201235e45cd484735a25e57015148600d38a734a298d18a5362bedd5a180000f5a19aa978604091a93a66b419cbf3432bc0f8a00046bc101a314a694531a714e27c089b15f6eed823ab43028d7d7bb5c0ac8e13b8606001a19aa978290c000213e0445081f97a0a6570cd14a8c851afa770c0dd5a1800002587b1c35659c0ca4751e9154724351a9054623f5160012432dad05940710d47442ca790929d0a562c210940008731d64a418049632bec48844b34271f89a5b615cebd7f2b2384000bb86b35627dbd9613a4c40ad4b14251f0cc5b40e0eb57eab2384000bb86b35627dbc95a45e9e45ea776409d58fa7336fe1c778000e05e4aeaa6e3c518baa6e2e69acb8a6a2de99d3c9834ee6093a9814e6602cea7572a59dc696570c45dc28a86fc58dbd1616f0574388f499a5026289697c2525e82e96c2de590b69601d5bb255148081e42f6780c1dddb04770c0dd9b0075ebf9d6afdf76b81591c20012bcd79170081ad7506d27921526c9021ec655f3243ee0210f20e036834d520b3530a44d41c1f44280710949841d3790d43e844a321301443c0037c4b12d10a3804b92e10b38f4c931cd197600a5d53738d2cb3144b1734d65c53516f4cee14544bd05c5e517a793069dcc12753029ccc059d4eae54b3ccd280e188bcbe128df8b1cb616ede8b0cb216cde0aecb00ea1c47a0a40401bca097b542ac8e17bb5c0eb57ebaf5fcecd803bb608f217b3b8606f0183bc2610ed580bb15fe000d7b77e3c5180206b5ca1b4cf48149924888315570c98c80084ed0aca841829a1bca08006ee1c1beb7f708e38bbf1e4204252627700a1098b10a61c102411358f4134350040da13e440566388869206ea2e4650701b41a8740380842602a098f7840539059a80de504003770e0dfdc2177e3c840848084ec9dc0284262c429870409044d63d04d0d40103684f9101598e221a481ba8b91941c06d06a6f41669c04a208403f6098f600e0210980a0de504003770e0de5bdb7f708e38bbf1e42041d37a7600a1098910861c1023f1348f4134350040da13e4405663888692088a2e5a0038080de504003770e0dedc2177e3d04a10808414835378030066300284900001a10808a4ac71108040d66603699e8fa56a4911062262d93190828262159c70de504000706f2e38bb9070128800da0f4428351020b43e84c05000e3c84086a1f43c8380d809,
0x109e1b0e94880d91f05089f022c741d0a35f4eb57eab2384ee1818004fad0c381ab978d2da896f3a40652397048a5bd2196e4825b51f96ca942c41c00607a7b81b8b088e77ca19d668a346c09826f21c1889d261e336da8929620e65781f140008528c055e232e007270882c35004076024a2801492033a9a1c4e62aebf08a13e0458e83ab185f64406c564709d6afd75686051afa0de505dc3030009f5a18703572f1a5b512de1b0e90072825509e8532761a09f90289064e2a84c89e7ec00144696d45a214207a7b80ca452de90cb72412da8fcb654a1620e0032473ae0ec04a490180dc584473be51400800ea4d0d873276b40f0eba3e2764000014461d11cef806072b701bac8ac4a2aa59700000e9a1b0e64ed681e2473ae5081e99348c06624a3f48a8a121a274828991f9b149203000752620d10a19d600a5dc231750272202206a0081c5179733065ed5086f282001bf278b0e9c83627a4e85c0b731c70a5e13b1ce3945e0a2800359d495827c28a57438b2e0009f0bc9ca28a9f44517917b5fc907871de003a91ac686ac13c8bd1f24180741956c4250ed1c4d88300d90b3924350f90f00084c0571f01a01cf700061c02001b1441483908169036834ee20b3b683cb5a111134b8c7d2c31d490303262ccc902e31c0526a8091a510e68c431a710a6a4424c60493100ecbc022278011af0406c57dbc2610f0183bb860628d7d7bb5c0ac8e1000006848d60a01485a00710d47a42ce510939041cdd43125ccb4e7465406d80eb4cc348278010a103f2b819b4206f11d1f30f06c008018052d02944b80701104c7b10f0014d13a213015c7d0c80965ef217b0a35f4ead0c0002884e8a183d35a4b8010a103e27cd24ae067334eb34206ed8501c4747d190e730f084cb06e4131ec43c005344e945c8ca13015c7d0c8a512e28d7d3ab430f217b0002884e8a183d35a014b401b4225a50791941a5a1059d700084a8b9192849180c94200e914ee94139690d3f13f2049053d13d1848fd3c55b3ff15cff5535a113cfd54f59b12cca54d5960f41bc47592d4cb234b22cd1c673450b0d0c19cbf3432dc49cb30c72c41ccaf03e280010a53be27cdb145002924063bb608ecd803af5fceb57ebab43028d7d0004f89e7a91ad2e44e81c9b628450803a46032504aca4550c4fc4f13d0a690d41a415048fd40c5d5b35856d4555ab5656b359230d442d83d12f3144b4bd05c51400a49018f0183bb8606003a91ad2740e4529df00e4fc7a9434665c00296f49a504ac13d18916c9935707730c76dc6078e28ce06c0085d5158713be1ac2738c07ae10085c80cb70013d8d029648bf97736c5e45e9450025ed50bbf60cac8e106f283e1c77bc060eee1818004f89e7a91ad2e44e81c89f36c01c9f94b286cd4a280127a310a09580009f0bc752275168b7a4d1985d002c9127a5c4a396f17c5dcdb17917a9ccbad813be9d4915835225ed50f871de0013c97271a1c4ef9bc2e0014350042ea8acbb9b62f22f4bdaa10de507c38ef0009f13cf522e41b0b70703780103693a0d6139c485f708042e28b8b8009c4f0021420e66006d960161aa13168864ac6814b20a6437941564709deb05770c0c51afa75abf40027935a290384498b20e4f79ef82a710010032149340496320e62c0380821e0000071e63ac940231131606d07a6941a9a108889a304a29206041669c0100301262e0a09800e0210980a001c798e80462241cc580e21a714849c38287bc0100301258c0000621cc75928046224288324d01c4351b90b1f841c7c9091f109cfb41f2530646dc173e000189314634c888700546e30157aa2354049881aa35a6a5a28d6560934d79173526f0d38bf34a1ecd187a95c0545200214225556aaf13e09d558d95521c5538d8b8c0f2e582cb6a35ee081071466dc78b56f2b85c284eb0277ec6814b245fcbc8bd91c43a4981a362bedd5a18146be9dfb06,
0x13b628416db2054dd81347b080c3c1b2751e69dc5e4131ec43c0071f1774b0ed52e4e65bc36179370e105a0700cd224232b2384f09843c060e28d7d3b8606ead0c7871de000bb90c422c713d80337087d089ab001c780410d356014bb90f2ea3324893d2e6520b89472f6a840038d64a5e0b72744ec1c4f700e212538838fd0004388510c840538030390e80dc1c349050d4018cb50ed2f00889e0042843bbb15feee1818a35f40001e03a89b560d68a4b727a40889e0052f4148a5224ee1818a35f40038f31c1406aced81948689520a2447e88d2480c001d481e24448c4fce90072825609f89d27a2709d89b8b64ca2984b89a1d000144690d39ab1420725600180508400c1b30e224025194ae02a01c044131ec43c0051723284c053ab4300038f1ab14a44814cbc0a2c74600a0004abd1609f04eee1818a35f5eed70000e3d700d58a4350048d484734a1ee570151480085082f34e984d1a5f98457cd8afb75686051afa77ec18001ae358aa04f1aa34e048d391534644e5b8939620e45000214abe0d4a6234a980d8afb766c01d6afd146be9dfb060006b8d609e355308af80300a8dc018d0012071918a963620d8c85a62a1658995f61e3366182f9763b25c99f96a3aa5986395e07c5000214a300038088263d88780077ec19dbb0276ac05d8aff75ebf9d5a18146be80071e13cc75571ab1800181b8430721d22f89f89826c0003a078d6da413b2e00181b8dd0727ea2e8c589c4080003a078d65a513f2040181b8430726522f8c68943080003a078d6da313d2de0652394248a8a121a274828991f9b14920300075207850ca11454fa0c9589e935a0c40075297b706c6b502dc038848fb20e2660fabf83aaee91270a40761071694162f4859c921a3f9088898407ce92060012072098f621e0000071e61cc518c31a006c746800e20e69c849a821e0000071e0104308520b17a7362fa0228001dad0ab2865589f89e27a14c9d8686b29322a84c6380a65e16d0780181c8b1a965b12480c0760241b8b088e77ca2801ea602f8f8180006acbc06c61cd0da88ab0081c51786b2769ec90a771589d46827315765437d7e1149f0a2a7917aac46d38c07b7203289e004284b7753017c7c0c0a502a6b419caf2241bca0ab2384f01838a35f4ead0c000356d0d871786b0d68360ab2d282ceda0f2d74b8c7d2c31cc98b33240b93185ccc41dd72c165c907ae3cceb8d2761a8022111121c517d240c09ec90a771589d46827315600801d9724d65437d7e1140151ba7c28a9e45eb23152c6c41b150b2c4cafab115b30c17cbb1d92d4754b30c76cc16807011d4c0580903904c7b10f001c7c0c1ad0672bc8931c0532f0b6bc2610f0183ab23841bca0bbf60cedd813b15feebd7f3ab430000d5b4361c5e1ac35a0d8284b71ce2e25b4b79d2b0c785a52d189e5b89f89e27a14c9d8688aa131a8032b18138350040e28bc369974f64853b8ac4ea341398abafc2293e1454f22f5c20106fe22d8ba595622b5bb82ab80146dd8eb96e24ed982d1400098e83a13e0445281535a0ce579120780181c8b1a965b12480c0760241b8b088e77ca2801ea602f8f8180de505591c2770c0dd9b0075686051afa0006ada1b0e2f12f0b6807286910a0a430005118b13a2784fa2796e00e50d211412aa4f42993b0d04fc8144c3f31542644f3f60f00303916352cb634906a0dc585851c111cefb7d056c542cb0f19b6e43bcb51d52bc0f8a0004294602af119700393844161a80206d3dd22040c8018e0ec0494500292406753439630be89f022c741d2b2384ec57fbab43028d7d06f282ee1818004fad0da5b513561c25e1712da0652397048a5bd2196e4825b51f96c0009218754b2d83005200255e23050895b801cae303c70813dc509113e0458e83a9102064710e146be9dfb06564709dc3030006ae5e1710da7b8010a5180284492af1196d0385c00e4de099b84,
0x1384f0183bb86060004f9762e05e0b706b2b2738369374ee34d3a8d54e6352c31e1b28a76cb29f4f20513d841000c72c6b856b6d64b8178696df8b727d29001ca192e2825649f89e27a14c9d8688ba8022a84c000511a89ad6b20f487033684a40d60124f8058d2887346218d38853522113b8ac95ebd6630249880765e1e8afc814d7946b640a84f10535676dbb1040d8010509ee0d64393a9b34e63c53c8144f6106239df28a006a596c492033a980b00400c02849840538869ab012072098f621e0038f80d00e03e3d9032f2574388b1362bed3faa3756861e1308780c1d591c20de507c38ef000c72c697661ce14b88ac00e4eca493d37c4fce92470ba914241410d35601c4541640d8030392b042807143284424609070f80f41bc2725909495b43156c8c54b2119e6a8833573c8d3c92b4906ad401927c02c9dc6959333762c71d851c01b46f9af4c6e2c1e383046df415b7b15d3185cdc712b30c17cc127f6fc3cdb90ef6dc74cb10732bc0f8a020a27c1f5cb058e3c5a83b0129e40a27b08311cef945003d4c0580200601424d282374a88e21003683c3720b15483444525443080a710d3560240e4131ec43c00213015c7c0680701e5e4aeaaf1197003947e0ff20063c86145238874930349cc78a753661c458a7f546ac8e13c2610efd833bd60aedd813b15feebd7f3ad5faead0c7871de0018e58d2ecc39c29710d64381c03600d5642e8392b0919171433ac0f41bb450b0d0c199ac2be0ec04c473be51400f53016c44945192348400da0f0dc82c5520d11149510a1301400801805093080a710d3560240e4131ec43c0071f01a01c078006389e8bb30e55c27a574b09846b9a8b4869cd58d510605d2f0f40a40046acedf1f01a01c07bb860628d7d000638e144f0a020a5601c0062865081e8376864101ba3a6ae0edad01e6b0089a78306920a2618ed9761425a87698c0926201d3585a04f0026a053c5282eb8c0f2df023b700ae5e1e8afe65dc5091704185be09035676c360041427b90980a076024a2801492033a980be3e0340380f2f2576400c790c28a4710e77ec19dbb02762bfde1308780c1c51afa770c0d591c20de5040031c2ed11aa50030e0e14b8b760d44100393d0a64ec344550984fc7a943466504e003c1609f44503b01251400800ea511aa51782e35f9a8b43208014ba9062e6414b89042de40cbdaa10005d8bc47b206014b99052e2410b79038f4099bb9da2f22c6e081070a18a441482ea8c13c8142f6a85591c2000c72c697661c1c4588b06842901e89795c054d61a7148008d59db1420b4d7946b640a81d80988e77ca2801a965b12480cea602f8f80d00e03d5487113e09dd5a18146be9591c2770c0c0031c61d701bb9da07e6b0d38a40046aced8a105a6bca35b2054dd81347b140d0c582b1310d408603d4620ec04c473be51400d4b2d892406753017c7c0680701eaa43889f04f704083850c428d7d3ab430ac8e13b86060018e30e0e3224bc8b100c0e4588371600001d446a940f1a18b0064d444127c3945e0029731925c44096f0d85ed50800b1a5d8ba488290014ba9062f22823d0262e6520b89472de2f8381ee2ee7683584e4ee5f13a97b4e65e9bb82ab660b4bdaa1564709d5a18000c71870a1684e16c614700a5d4659730aa5bc849710ff23c48c870c32044847f1be1b0021792badec575b71d2df415db90eee0c11dbf0f2e2c1e5c712a5ed5086f282ac8e13bf60cedd813b15feebd7f0001421a8bb0703dc010388260da3963d8409121183584e0de5040031c61cdd9c2d8c2ee768091a722a694af1a32272dc49cb30c72c41c8a02d06bc101ad0626ac148a505c6a4421b15f6ecd803af5fceb57efbb5c0ac8e13b86060010931c006d425e94f29c42ca780021c4321014e4764280742b58c4251c907470c9c8842958724d07b253dce381638c07b7281f5c80ca278010a505d2f0f41ab,
0x13841bca0a7f547e1c778001416358e1770102302ea46033560fea451e11543494000e90cb893f187554fe45111cd342f5891629048ea3f4f84f44e55132b1343a13b2e0d241ad8515650ca103800c0f487037474d601135a03c6b0b40a505d318124c403b2f0f409e20ae11062130146aced83b01251400a49019d4c05f1f01a01c07b50064ee181bc2610f01838001416358e27d0061b483078b780965c0347004e1a629676ac05591c20009f43689f35b62458876b700ae5a0286f8385a4294762bfd591c20009f43689f35b6145588c562621538d8b820405200270a415591c2146be80031c6a2c40502a8558aa84f08c3546bc8b9ad07f2b80abab430001882a8558aa9532b014a230039413984f44e13f1864ec3f4592631343a45111c0e003037396d6037d94276e301edc81dd3142e32525b0a44d10a01c424609070f80f41bc2725909495b43156c8c54b2119e6a8091ad20c50ceb3552fcd1468b4906ad342f3500649f00b09f07c9dcbc27524772c1659141d624715851c0e3c7bd813049ccd948c49d21085c802120ec04a790289ec20c473be51400f530165e4aed282374a88e3112514648d21003683c3720b1548344452544284c0500200601424c2029c434d580903904c7b10f001c7c0680701eabc465c00e41a80206d2901c458cc127f30c179a32272c41cb790e16d4491a52bd2cc31b7d0576e43b9a722b2dc49b8104b6f4321a93a72fcd0b890bf714d11af0402940acaf03eac8e13c060e6c57da7f546f09847871dfeed703ab430ef582bbb608ed580bb3600ec57fbaf5fceb57ebbf60c1bca0800639634bb30e70a284b787200e4eca493d37c4fc62a470ba50434c5c1bb5601c45416451400f53017c7c0680701e0018e35128442dac837396418d58296ae0eda783097816e588399763b26182f35e0805281595e07d591c2f76b81d5a1877ec19dbb0275abf40031c4f45d9872ae142279a8b4835a4185096e3971f499b8104ade4385bd0c96d4490a0290eb57ebb5602ac8e1000b1a5d98731c70a1b4a40d2b163913b01670608d3e8354ea48d399e0b7e142c28e19740c1be82b69c12da4074b727a6290678982709e0072821a62a1fdab21749d95948c8b81c0062865081e90e06e8e89f9486b0089ad01e3585a1a816e14a0ba630249880765e1e813c414d59db4260281d80928a0052480cea602d3c8144f6104388b100400c02849840538869ab012072098f621e0038f80d00e03cb88ac55e232e00724fea8d591c276ec09dc303784c21e0307000c72c697661ce14368a029001c9e8c428272e2d9328ae7f89d959070018a194207a4381ba3a6ae0eda996427e521ac0226b4078d616814a25263024988076618ed97e6804f1056a00cae303cb842bc509ee4f8059c509170c398358444ea8aa470cb91428e448132e80153b9784e65dcb98c8b124e2428b34260281d80928a0052480cea602d3c8144f6104bc95d0e22c40100300a1261014e21a6ac0481c8263d887800e3e0340380f2e22b1ddb04784c21e030777ec19591c24fea8fc38ef2f6a840031cb1a5d9873850da5b9c01cb00a5d46517319123473c851661b00206b2b25bc7bb890bee0412dc51716f43c4c00db2e01a354262d30474582af1403f38e0597281f1792ba5ed5086f282ac8e13bd60aed580bc26100004f9ad0725d8381702765640b2732ee9dc692753c56249c58b1c81b00206b2b29f4a416f1eee0c11b8104adfc45dbf0a16f43c5bb42b2e8184b80692d88b34e096d304734a2051484ec501869e40a27b082e38165ca07c0e00303d21c5140083b0120dd1d3580453100eb502dd2f008b5a03d31812249019d4c05f1f01a01c07971158e10085c004e5e4ae8711629fd5186f282ac8e13b7604ed580bb3600ee181bc2610f01838006396344f9ad2ecc389f94800a5cc0b97502724074488088e10085c004ee301edc80ca5ed50ab2,
0x169c12dab132b6e84c1c0069643381b8434e66dcb794a68c5be2f8c68b4312290676b407a630240760241e90e6b008a6201d6a00c65e01128a007a98522f27293e8abf0e3bd3faa32f6a85591c276ec09dfb0675ebf9dc303780c1de13080001b44f9ad27a3640b2771789e4f7a7b0cc5d8aca752469ccf00715cc5c463d851c32044837d0576e43b03800d2d014037086d20b845f13f160abc480fad680f4c60480ec0483d21cd60114c403ad4018cbc02251400f530a49f455a7f547e1c77ab2384ec57fbb8606f0183bc2610000368a413e6b49d8d802c9dc5e2751e69ec3317600a1c5779751949cd4c48d1cf6449d3890be9e4db5c51700e0034c00da0dc5913b0fad50461733825c4e016f37f15434c492a80ec0483d21cd60114c403ad4018cbc02251400f530a45e4e527d1569fd51f871de5ed50ab2384ef582bb8606f01838000da27cd694116217ee28b87104ea6006db205f9aa08c28001c9f8bf27a25c9d97069a179a4835b122c6c28ab6b407a63024076024a194207a439ac022988075a8031978044a2801ea6149591c277ac15dc303780c1de13080001b44f9ad4fa2ac030371ba0e44745d18b140618006b20e81e34c27e2fc030370860e43a45f18d1304e0006b60e81e34827a25c030392620dc59458399154348006a20e81e35428223072d8d1192242317612ee10085c00f40240e30f06d04c7b10f001c7c0680701e1b00206b20cac8e106f2820005031c0e000c3d0072826fc9e94a27e52cb707b276564b89046ee816bf8972ea04d3e97d9103953b97c4ea5ed3997ab1a5223d9032f2574360040d641a239dfa965b1589b90700181ba3a6b407a630244920301d8092865081e90e6b008a6201d13c414d616814a0b9a814f9787a1c2010b801e9878368263d88780035676d0980a28a007a980be3e0340380f564709dc303780c1de1308f76b80379410002818e0700065d84b8164f64853c9204fea8c0030e4e49d13b27cafe25c33c530964f003b4f0604fc814bb0a0d2ccc5be0476e845b820c2df89b1413832182ac821005c80293b2b20ec049450025e4aeb580453100e943284edd812b23845ed50bc060e000507520e01b44f9ad5600f01c9764f85d0b71700f62c1a10a407a25cd601235e45cd48473461e8d38bf34a1ee570151480084f8275563655487154e360d59db076026239df28a006a596c492033a980be3e0340380f362bedd5a18146be9dc3030002818e30eb801e8583421480f44b9ac0246bc8b9a908e68c3d1a717e6943dcae02b52cb64473be2900130f06c27c13aab1b2aa438aa71b0008835c1020e14841ab3b704c7b10f0000ec0494500292406753017c7c0680701e5e4ae9b15f6ead0c0a35f4ee181ab23840005031c0e01ac830052e2068b78212e605e490b59203a1c702c7180f6e503eb90194bb8462ea04c4f105910110bdaa1564709e1308780c1c000a06385e035b85210038868ff216718848f820e8821192a8367ca0b9f101000d8f10d62c4298910800a108bb0059144e6411358fc4d1871da2ea9b8b8a6a2de99cb9a6b70c7adbf1876f4615bb12771e7b1c69896f035ee11eab7461adb184b642b6e598ab9236ada0d66a4751a516268c581a2114684291ad9d56b24615803f358048d791735211cd187a34e2fcd287b98e68e6289697c2525b0b79642da5807595c0545200213e09d558d95521c5538d8b82040d59db8263d887800a2e4650980ae3e0340380f2f2574bdaa1564708d8afb784c21e0307776c11d9b0075ebf9d6afd75686051afa770c0c000a06381c035802708418d39af45a6b41faac118290012b131027c13aab1b2aa438dc1020e142206a0081b4833112514648d21003683c3720d11082c5500200749510805093080a710d35643c002130146acedf1f01a01c07c8908c1c4ddb500649f00b2771789e40a27b0829cc792751e7eed700a35f4ee181ab2,
0x10d521459b8104b6f432009038c3c8397600a5e4aec131ec01c0410f001c7d5317514722c7316f1431f499a7524560ccca732eb605043790e16d4492772ed61c9ba793c763d06b8715f70c9f17310120c9b37f1176ec759710ff1fc6fb7b15d6dc7487104d1ed023770556cc168a009eac8e13ab430ebd7f3b3600eed823ad5fa5ed50bb5602edd813bd60aec57fbbf60c9fd51f871de00036b510f60388589a212540868fe8507de1519020e882101f401000c028dc0061ea9a27465a4459290f64e4418e8564260288780000e020bb005e3ea993ca9c2ea9ba4999e9328424893cb2abc5bc0d76ec49dc79ec72aac9c69892f2576da0d6b642b6e598aba2ac6e48da0e22d0b98c92e2204b786c4ee5f13a97b4e65e9a2114684291ad9d56c2999ac9185600fe4484fb1a830d601270a7a0d58b135e45cd484734e744d29d034673e6694098e68e6289697a0ba5807595c0545207b756861d6afd770c0de0307784c21e42f6362bed591c22f6a840006d14013c8971f030000529ab162014ba8ca2e231e468e7902241c485f6fa0aee28b8b721d8bc95d98033e5a0592ee1a838aeb2e6320b790b6406358a0db90a2ce1207c8303e5c082520c03ade8782163f0848fb97016a0f9296304118d8b100800c869ab0122ac019684260288780000e0219205c6380a78f818354048d687b34a21cd188634e214d488498c0926201d9780444f00235e080bdaa1564709deb05762bfddab01362bede1308780c1ddc303146bebddae00001b4500a40f6328ba00591a39cb78f771217dc0825b8a2e2de87898033e5c05a6406358c08d8481f20e09920c038858d82122c4bc95d2ee1ac3899a2e6154b88a290e185c1823b7e1425d08371c0b2e503e21a6ac020030122ac878006481718e0290065a10980a00e0238f818354048d687b34a21cd78203522125e01134e2166201d34621a6302413c008bdaa1564709deb0576ac05dbb02362bede1308146be9e0307770c0fddae00001b4500a46362c47338715f22851dc33405d002cbe4bc5bc7bb1e3eae0412d263b36f4a6210392e38165ca07cc3c2100400602455b240b8c70148032d001c044131ec43c0051723284c0571f0305c4511730aa5dc359792ba1c4cd4870c2e0c11dbf0a12e8419aa0246b43d9a510e6bc101a91092f0089a710b3100e9a310d3181209e004ac8e13bb6085ed508a35f4edd811b15f6f09843c060eee181fbb5c0000368a0148c6c858d800a5d46596f21323c48c81120e2c1e37d05771c76db90ed30854cb40b2c88fb3141b709860c1829a5c4511730aa5dc359792ba1c4cd4870c2e0c11dbf0a12e84197b542ac8e13bf60cec57fbb76040003689f3560158d9091623f4831638421280031d64a438048ab1fa418b1c210940200180306cc3868315210c908fa46032914eed5b3fed4cb24bf34170857b1c082014823861cd63072c8a14722409c131ec5d03d90f00001c043192f2c6c921770cdc7cd327a02c9d4f158b1c8e0c11a732ee9e4db5bf0a16249c2772ec1c5749731012e81838104b61c9bc8326d5816db4e0976f43c37f1160e0034b80696eccc0371bad305f96f2965c47ab4a20490d12a414488fd11c5d18b1484e93e00e4f46c93b1b0504589793949f4559432840f4872490185140083b012d6011350062ac4dcf530a52f008cc403ae10085c004e278013bb608ac8e17871de9fd51bb7604ed580fbb5c0ee1818a35f4f01838000da280521ad0f600c018d0012070038088263d88780000a4100071e634c618eb1461c3403b4b40516e015b4832adf070d5023d61149bb15feac8e10000da27cd68394f691d8a90801c434d59071320256010b1f84247dc1d11b07c9490f0000038f31a630014820664f4058bb0054ee348b98554f25fcba8cbb1639243861b266724789170608dc583c4ea48838ae42e21fedf850b8e3b6c19998fe37e5d0309840edbd8ae,
0x1978c700e05c9883b99292db920f61489a71a3a08500e92205c848c120e1f0b900584e4b21292b2e22b0b78726462a5908cf2ee118ba81335457e44044b1851cd782070804052815b801466182f9824fe5781f1401e8350042f25744f81135a16da80416862c2a596c4920301e88a88e77d878368263d8a2801076027a980ba5046e9511c42006d0786e41a221058aaa4a63001049840538869ab0120708780042602b8f80d00e03de0307564708bdaa1f76b81d5a18770c0ddfb0677ac14379410da13c004bc6381c02082035c57c528159860be5781f140418350040e21c4d596761c0704f8118263d887800e3e0340380f35a16da8041f76b81591c2756861dfb060de5043684f770c0c004bc6380240e0f4148008d71a714214554871b82041c29444f8728bc07713e044d685b6a0104d596761c072098f621e0038f80d00e03c51afa770c0d591c20012f18e0090e21c424c2029c0100190d35643c0071f01a01c0780063800804049093080a7004006434d580908200c4810f001c7c0680701e0025e31c6a01057848f4a2e2c1e3570766b0afdc712b30c179af15028082b84169224861780ee6acb3b0e03827c08c131ec43c0071f01a01c07870082ac8e13bf60cee181800978c71a8009082014b98802e21fcb78be90682a3fa094e6879bf1876f4615bc0d7b7461adb184b68358ba813694589a31606886a6440b496c2de590b65600fdc2905148008d61a71420b5549e735e51ad902a6ec09a3d90335659d8701c8263d887800e3e0340380f2ee6f4bdaa1564709d9b0075ebf851afa7568600009e6381c4049780ee3493b016b1638d3a9b34e63c6430a22e0014b78ae2e6284bb8462ea04d3e8324f61053c814910112c604e708041c1823702095be82bb80146df879b7a192dc877140418350042f25753faa3f0e3bcbdaa1564709dc30376ec09dab01762bfc379410da13c004bc638d403804102c9dcbc275247624715851c09ccd94842172008486a0089fd51f871de1b42786f2820003837c7009e13d27c2de2b80b2773689d514a732869fd51f871de000382784f49f0b98a102c9dcda2754529cca197200a5c45616f0e45dc231750269f41927b0829e40a488089630a3b84021700288a00f41a80207104cddc4947b1225e4483431600f44554b2d911cefb0f06c27c08c131ec43c0003b01251400a49019d4c05f1f01a01c07a7f547e1c7797b542ac8e13b86061bca086d09e0025e31c6a000c481057080405082db8076ad902a564709d5a180002798e30e6ee24881977080001871788f6244a38a020ae105a58d065224860702ba9f0e500013cc71a830e6845e44807b2f05b4d51816840dc004bc61d1181e88a2ba1c51880007a5e43d8194866c1209af47e6b8a000727e748a2801492030a1942001d492313c0784e922061020e1472dc00a3634194bd29ed443dc8908c00801b1d1a0014820090389f00b4131ecc6c35b190d4c542a30f20e9ec3321301443c000070105d802f1f54c5e4ae9751469e4f1a772ec5cc402752445c43f96f1429ccba87104d22c7358f41b21c30c8516761c9bc8326d204485833331fc6fc7d2676050447b408e1c57b83046e0412b7f116df415b7b15cde43837705570c9f5bf0f36f4325bb1d76e43bdb71d36d4495b305a28027ab2384ee181a7f547e1c7797b542eed823b7604ed580bb3600ec57fbaf5fceb57ebab4300003684f00e4eca493d37c4fce92470ba91424558070504463552fd6449d03600c0e4ac3573c964cce1433acd1468b112b6d241ad851c2d3c92d8b1c80ec0483d06ed0c4527c02c9ec3357f32f11cef945003d4c0590a01c42460c272594a88e3234a123c48b8b07971c4a9070f909495d282368400da0b1548344420f0dd494c642029c434d5b1d1a0c542a481120df415db90ee84c0532149f23473b890bf714d10020060148231b0d721c30b830476fc3cb19,
0x1040ac8e17bb5c02940e00035e080173b86072f00880014a070424bc022000d48151a0c6c35b190d4c542a30f20fc7c5d97600a5cc401710fe5e4861750265bc5f4875db2157648341520573c7f4131ed034881681c01927343ce0955380550df8c3b7c54ade8c2b781aedd893dbe5536f153dba30d6e1525b63096d06b5b215ad392eb4c4b6d28b13484aed18b0344228d442dab007ee14f41ac0246bc8b8a103e6a423cba5ef2e10b4b616f2d10a4b216d2c03acae02a290c03420226ac1d31c03869c539a514c68c5297b542ac8e11b15f6ead0c3b7604ed580bb3600ec57fbaf5fceb57e8009780447f90c29d08c954210940200180508545c8cc131ec84c0510f00001c0471f176c7886b0e1225d802c8a2731e8269754dc5c53516f4ce5cd3586a0085e4ae803082e14f40a103edd893db215ae18f5dc23d4d48ea4be128e34c4dc91b4d648c4c512cac01f9ac0246a4239a514c6bc8bcae02a69c539a314a290c03420226ac1d31c0385ed5086f2821b427ab23846c57dbab430f0183bbb6080025e07006401ca192e28254c9f95227a5449d90088c0dc1e0320e2199c201035857dbb82ab801466182fb660b45000235e080a280114a057a984595e1b81d99113e044d583a638071591c2770c0ddfb0675686051afaf76b80004bc6840442b1762065e4504890c51e81300063ad09bb3850e21991b10c29d0695d4210940200180520843c00007572c64bcb1b249c7cd331752b62c71d891c49e850d873069dcda4860ab2106417200a5dc231710ee5bc391750269f4192790292202258c09c1a8021792ba00c20b7f1176ec75b8104b6f4323830476fc3cb8402170028b510b66b0afcc305e280011af0402940acaf0dc6ac1d31c03827c08943285d4c2283b3221b427f871de5ed5086f282ee181ab2385eed703ab430efd830a35f4edd813b5602ecd80000978d081e0700640593d8664ee2f13a8f34e63c93faa3f0e3bc000704f09f0bb84602c9ec332771789d479a731e45d8029710ee5bc391730e25d409a7d0649e40a488089630273510b6e10081ac2bf70028cc305e280011af0402940acaf0dc1a8021792ba1c41347b08cddc20943284d0c5803d11552cb64473be924061450020ec04b0f0e7d4c05d17233c7cd2a132d54903009f0226ac1d31c0389fd51f871de5ed50ab2384ee181bbf60c28d7d7bb5c0ead0c06f2821b42780097800c208072768d09e96f6b407a630b9b960b1c78b527e3d4a09c09260681d80928a004a194268a1625883968e33a59863784c21591c275ebf9d6afd001d481e3422f01ac509ad4f85c43b81e6b68d2630b927401ee582c2826fc9e94a27e52dc78f7076024a28012f2575c0825b7a191a28589620e5e1308564709d6afd76ac0400752684508380a135a9f0b787200e4ed1a13d2ded680f4c617372c1638f33b65cf332731f4bcee20c0364fc8120f4dad601151c56b310773141a17241eb1b248c64bcb8d1d162c71d891c4504e0a7a1432440bc860ab2106434316152cb624901911cef9450020ec04a0b17a42ce4b0f0e745c8ca111124347f009095080f9943285d4c05f1f34a84cb55240c05e4ae86a008e0412dbd0c8e0c11dbf0f2d142c4b1072d1c674b30c6d2c8b4b7126f09842b2384f0183bb3600ebd7f3ad5faedd813b56021b42786f2820018e8030781c0509ad4f09f0b98710246b4521af22e6a4239a314a694531a714e6ac1d31c0386c57d800978d0a5786e2065e450177080001873428f61181f8a40046b0d3ab154028416aa93ce6bca35b205427c089ab074d0c5854b2d89240603d11511cefb0f0e745c8c9450020ec04f53017c7cd2a132d54903031c03828d7d3ab430ac8e13b86060025e0036ee104819791405dc2047a04c1c020b431600f44537712552cb64473bec3c1b0020920240e2490185140083b01304c7b75301643c0071f01a01c0789f022ee181800,
0x1700e3cb78872c21a80200013e5dcd5b7b10c5683500400027cbb9ab6f22155307102a000b81744f09d9391722dc9d38f8841ea5e40e8004f9d489f97103a8b05281cf76b80001ab55e2098f7871de0013b9751028abc38ef0009d4ba88036be1c778004e65d43faf978cc24005ce13e1ec5cbc261000050dca98c1e81f3c2610002e509f07c091e13080013184f8241dcf0183800143722620790caf0183800b9027c3289577ec18000a1b8e1e017bbf60c00050cc305e689deb05000286e287727eef5828001433043b13e776c10000a1b861d413bb8606002e009f04e1e5dbb02000286df8731d8edd810001432ec3805076ec080009f9776fc2806476ac04000a1b7a190cfbb560200050cb90dc1e1dab0100027e5cdbd0d83a9d8aff0002865a8660ecec57f80013f2d6dc8630c6ebd7f0001432cc3103975abf4000a19620e5093ad5fa0004fcb1b6a17c0fbab43000050caf03ebc835004000e4e4b05c33a1a80200071f6582d8b50d40100038f9241589d86a008001c6d940a23a035004001241c684e3361a80200071523ec984d41c1a802000711236c88495dc1a80200070d22ec784709c1a80200070b630220440d4010003859101087186a008001c1487b161047106a008001c0485b121007006a008001be481b0a0fd7186a008001bd47fb060f50386a008001bc47db020f1582b2384001c95cf0640b1591c2000e3ae582c07aac8e10007197241883c564708005c67160b82fab2384002e238905a2bd591c2001709c382b020ac8e100070970408023564708005be70608c12ab2384002de38104a0ad591c20016e1be82a0e0ac8e1000b68de414831978044001ad6a009814cbc0220018e1ab0400593faa30009c93e2744f09e93b01600a5ed5097903a000b71722e05d8ba0050042940e0a35f40004f0a00040103684f0de504388150001a80215d0e20540017903a055c2010b800c9591c20001c40a9032ee0ba3d0266ee074bc8826a00c4d60123560a58e81591218a5e0110001c5c281501c42ce490939041cdd2113700082490d356cb488b0f20e9e8dd80937a5d80297519926508c9127ae50f6b8c07b7410bdc80ca278010a105b1ed035b20545bc361711025cc6490f001c7c0680701e5e4413500626b0091ab052c740ac890c4e10085c00645ed50ab2384f217b3c060e28d7d0a5038ead0c4bc02200038b7703a01ca0a4a27e9249ea4827691e32add06c0181cadead059596265354048d68312865092480c28a0041d8096c2951a888207a1efa9a1b2f0014ba8cc9328464893d7287b5c603dba085e661a4b901944f0021420b6d902a6ec054bb8562de1b0b88812e632644862708042e0032978044bdaa1564709e42f6780c1c51afa14a071d5a180001c58e8150246ac0c71e07e6b418b511045e081c7a04c5dc2b4890c4e10085c00652f008ab238400038b1d6ec05417cc22be2800109f0242940e0a35f46bc103bf60c000d61aa024048d2887346218d388598c0926201d352054d7820362bede1308780c1c001ac35427c0904200800d871d70122adada5264c5999205c92683cd501271c0b0d2887346218d3885b940fa630249880740196813c0085083aa2e466098f64260288780000e021a1066ea686c1e87b35a0c5a88822f040e3d0262ee15a44862708042e0032352054d7820362bed591c2784c21e030714a07051afa9780440007163addb8f03f1a0c6c41b190b4c542cb0f19a6a8091a722a694af1a32272ec764b933f2dc49cb51d52cc31cb10732bc0f9a902a6bc101b15f6edd813b5602ecd803b15feebd7f3ad5faead0c00063a6b38f0a10746a38f81835457cd6833684280bc1032ee0ba3d0266ee0aa6182fb660b65781f1400084f82714a070d7820564709dfb0675686051afa770c0c00071b800c80180508400c1b51723304c7b21301443c00007010c382000937bc7c5d8000e31ecbb82e,
0x171c0b2e503e00027ec49ab9720b81210713001001c1508c00c15b112b6c542a3190d51f41e48107f21420379052df41538104b6d42fdb90c76f4364b00b12d0144b806801c043262b96202f58406b60068a7c02a9e40a58c088434d5809156c902b97600a5cc0b9710345d409c88084e10085c004e5bc10c920ace38165ca07d2402738c0637203290f000c700200068ad25a6f1e13e6b414856926069c702c2e022ae503e13c0085086e9700d0d6012356060bb8bb69823a2807e0004ec1cf1f04c0652083748e86b8f02648a122ac0384860812480c47e6b1a8011ea62e8a29018901f4001420784ec1b8200f84181242531a01001803056c908fd601bcd60114c40f372418b8d09d2440b97209e9e00d90d3560241331523cc64b9321508c453ca7d24c5c40d2460325bc43d960b72482b24123ae381655125f554985ca0f55756bd4d594d241434d06931c0f3550dad142c1ac07443c000070111304dc500fd160aba490188fcd624304091424558070d4008cb10732d4334b90dd3043b38104b6f4320a000427c0e35b08717c4ff5317451480c480fac70020000784ec1bf1e04c2f5051692162690796b4222261412da5863987836a48182098f621e000869ab6380100071e628021928030560388494d2163ea0c8db83a2340010e630c508610600a0900da0f3b08353920b4e2844ecd215794ad6152958349cfa80400600c2a907131054233263ccc8d4db1f52e9e80b59309b63c23a7710323865c8a1465d0029730485dc0ab8705770c3ab8b05d71c3c00701084c052731a89d46a90d3560241310f0000001e037143c7acb96e48e5c13e310640c613c01b01c42ce49092a084444c2a3f0c3c1b5240c104c7b10f000c7002000e3c43193906006154fc42b38e0080190601c0155990b388424e180904c0000310e62043193c1508c7148614e828ad21084a6380100010e6200241311fac0379928ab6b0088040039881e402904b920c58d92471a13ac58410061c53d08b92205e4305570608edf87300e020878003580e98e0040000f01b8a1e3c91d3e3184f05cc121264f8516cb05b562629c702c35a07ae503e98c090007526b427c0e044b1a045c2010b800738f818354048d6826001d49a80110042843309f0492d0144c703c6b0091ab031c781bb4825f5408ec4c136d6c21c5f13e000a113b06e9192083703682c5ea0d66083d98a116640242510601d080a71096664359a10b29284c0510f000c70020002844ec1ba46483c781b86f4f8516ca051562369c6031b901944f0c055e20b8f818354048d680f6b2379a6130ac277aaa1718a01fba98ba28a4062407d6b610e2f89f6380100013b06e90c100021421b84f8249700d26381e000d69a69ad01e06521971482476aa930aa24bd1f9ac8a01fa2609b27401c9e89127e7492385d48a122ac03806c018a088c07a0de23890072560a1846492030a2801076025ab83b6aa1b5a783069a0d1a48286860cda8026ea602e6182f9821da5d8709721ba5a86695e07cd6012e3e034500043560800380f000c7002173484066ab9964828891f9ad8a419d2480c48a1212385dab00e01b00607a0de238906860ce5781f0760241c958286119ab83b9860bda482896a199a78309761c05000428a007a980be3e0340380f6a0098d60123560800031c27a244039412a64fca913d2a24ec80145003d4c05f1f01a01c0794308c0018e4471204b89db2d0785091f9b1358048d582028a007a980be3e0340380f000c70a184608c1c40a8004f09f0bb8150e41c40a800ea4d08a10a135a9f0b78720e21c40a80063a00c1e0a135a9e13e1730e2284388150009e13e27a2e622c8306a0081c40a800638280021590e20540017613e5c0d6839276228d40a5038002e071e356070b74bc022003a95c16a16340896814a070001ac424280018883781b42787102a000b916eea49f13c84f1ee1c40a800,
0x107530c17a450915601c350023d4c22a414fe90cb9b1c0080001e03a143c781bd5627a0351a90c29d0615bc21094c700200021cc500480d2e69080cd5732c9051123f35b1483393c0c2914245580700d8030392b0d5c1db4f060d24141ac0246ac0c2474344ec1014500292406350023d4c2283b11ed3404cb50cd2ec384c305e000a103c143c7c0506e14000a5c03413e0dcd6012630af4d581800c0378f0090005081e34d0120d0d603a9721b85000213e0258e0040000f0a134de3c0240393f13a5047845309691030b4f04691c8f31404841c4cb1a20907446b1906e01001803065544ca83800c0dc1b10d35602455b580dec902ba7c02a5d8029710345bc1097302e5d409a790292482b5940a3240274880856302213d12ee381638c062e100835a0397281f5c80cb7001393b04001c0410f0000ec04945003d4c05b49014c70020002840f1a6f1e13e024091ab1066b4184bb0a16f811b8208362892a7c02a9e40a58c0892183597600a5cc0bc9009ce3018dc80ca5c40d175027220213840217001396f0432482b38e0597281f00013ec6da78230246ac2d1ad0692e4365bc04ae00204840d56202f27c02a5d80297302f2402738c063720329710345d409c880845bc10c920ace38165ca07c9e40a58c088e10085c004e001a689f6320dd1e42e58e4182ab262b8ca929c960b8e48195ce0f6434d5809156c902b97600a5cc0b9710345d409c88084e10085c004e5bc10c920ace38165ca07d2402738c0637203290f000c7002000e3c27c0183200e4fc629410d31706ec5416451400b50022000a113aea44f1ac83706c01c9fa4127a318a0869898b3a2f0438a82c81b0066b40701c80a13c0085082e2760801d80928a005a8011ea602c00142078d378f3490140a0d603a96a1998e004001c79a48a105c9f523061aa0b3d228f089a5558a85428001e4083f27e275be82a8a612edc86369e0da5a02835802ac2035b101793e0152ec014b881a2de084b98172ea04d3c81492415a4804e91010ac604471c0b1c6031708042e503eb90196e002713c0089d82028a007a980b27a0dc00142078d378f3490722800502a6f80fedc8639001525a0596280908389983a2358c85a00800e5c82e006220d501200e0210980a21a6ac048ab64815cbb0052e605cb881a2ea04e44042708042e00272de0864905671c0b2e503e920139c6031b901944f00221e0018e004001c7850589b0a6b0050f821003a0b9f02163e88389962692e0e88d63216a3f83d00800e5c82e6f621801888354048d683621a6ac048abb04a4ac405e64815d3e0152ec014b881a2de084b98172ea04d3c81492415a4804e91010ac604471c0b1c6031708042e503eb90196e002713c0085082669c12da31948a419e250c200e020878004260298e004000d378f3490724f41b80300a4100182b6361ad8a8546321aa438419020fe4284070608dbe82a702096df850b7218ede86c9740c25a0289700d003808b1017ac2035b144953e0154f2052c60440122ad920572ec014b98172e2068ba813910109c2010b8009cb7821924159c702cb940fa4804e7180c6e406521e0018e004000d378f34969e27cd683619c6b01d4b30c4c7002000e3cd1c50826053c7c1334c11cd203a3443240e0030370400ec04f5317451480c500fd1304dc480fa000a103c2760802c1ac0752c41c8a0052c7002000692d35a2f1e0520a9be03fb7218e400549681658a02463216a5c82e20e2620a84662256e3e83c00800dbc885006220d501235a0a4869ab0122aec00d1b080d6c405e64815d9315c4f8054bb0052e2068b78212e605cba8134f20524905692013a44042b18111c702c7180c5c2010b940fae4065b8009c4f00200e020878004260298e004000d15a4b4de3c280148409081a9c082563096ade86c2ec014b9817920139c6031b90194b881a2ea04e44042708042e00272de08649056,
0x1098d400183c0011500080000050ba98022840000003c0005598e00428400000454002000a280100050800011ea600800350006007a980200051400812356060d6852e3c02c0075300401c9f89e2761a22a84c6a0047a98ba27a008a080307800000142288000091ab0306b407f1e052d6d0134c5a4d20fcb44327178e6c5148b134aac492a80001e941006047a98ba6a2130a2a408a814e250c20000f49e8020c72d02cdb80546a80937c07e6b40b58406ad204b93c00d2002a3141b70607c90601c42c7e1091f707c94b1b046d3806804006434d580915600c1910f00001c043240ae9f00af1f1085d802a751aa9cc6a1710345bc10a771a65cc0b9750269e40a5960b72482b5940a3240274880856302238e058e3018b84020d680e5ca07d72032dc004e278010a1015d4c2283b11ed3404b1c008000a103c000a0123019aacb501c00648a3c1219b04826bd1f9ae8a69181b83628001c9d82028a0052480cea61149f8bf6b01bd3e0152ec014ba813910108b881a2e605e4804e2de0864905671c0b2e503e4f2052c6044708042e0027b28145c6031b901941d88f69a0258d82369c0344f002142028001420784f00302a6f80fedc863b080d65a0284f8054bb0052ea04e440422e2068b9817920139c6031b90194b7821924159c702cb940f93c814b18111c2010b8009c0009f9026b5a481600c0dc2183909717c634520ce4f006b5a038278010a1015d4c2283b11ed34048002840f1a700d208c64b931b2e955d69d553f89180c83800c91478243360904d7a3f35c0dc1b14000e4ec101450029240675308a4fc5fb580de9f00a83b11ed340480400602455b240ae5d80290f00000c19007011c7c422751aa5bc1097302f240272731a96582da771a765028b8c06372032a790296302217502722021384021700139710352482b38e0597281f09e0042840531c008000a103c69c4f00680727e2749e8678a665aab00d06c0181c958282231ab83b6aa1b5a78306920b8d603ae3e02a6182f9821da5d870276080a28016a0047a984507623da6809638010001420782840501e6b68066307aac6a26e582c64ea79c785bb2e06d8898b64879590a9a4f405ac88494ea2013987f918328ba0052ee0553c84f2de1c8b881d4fa1bd3b8d32e605eca051920138029047180c58c972b901e6aa93098a08a280c36365d1ac83627c01d2306127a0349d8207120b6e28776860ce5781f282231aa86d9821d922848ab00e01b006072561ab83b9860bda482e69e0c0d603ae3e02a5d87028a005a8011ea61141d88f69a0258e0040005081e0a1aac034f2a7a02c9e427a771a65cc0bd940a32402738c0637203ccc5044d646f56123ec941580200602406a7d24c9d46aa731a85bc43d960b6e381600546f7283d31b2e8c548f32350ac4d3dcc703c9180cd5f5b154497d4f598d6c4ba3f35b1686244c13912861249018e0412dbd0c801c0410f000d1c1334905cd5c1d9ac]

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

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨0, by omega⟩
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [eq_2_0_0]; intro t ht; have := lower_3 t ht; omega)
    (by rw [eq_2_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_1_0_0]; exact lower_2)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 6 => (48 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (28 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [eq_0_0_0]; exact lower_1)

end PEqualNP.Outside.V_meta_101747__k9.Helpers

theorem PEqualNP.Outside.V_meta_101747__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346558991212305993187301919817728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346558991212305993187301919817728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101747__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_101747__k9.Helpers.lower_0⟩
