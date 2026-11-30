import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77136__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

structure CDag (n m : ℕ) where
  op : Fin m → Fin 3
  s1 : Fin m → ℕ
  s2 : Fin m → ℕ
  hs1 : ∀ j : Fin m, s1 j < n + j.val
  hs2 : ∀ j : Fin m, s2 j < n + j.val
  hord : ∀ j : Fin m, (op j = 2 ∧ s1 j = s2 j) ∨ (op j ≠ 2 ∧ s1 j < s2 j)

theorem fin3_eq_one {o : Fin 3} (h0 : o ≠ 0) (h2 : o ≠ 2) : o = 1 := by
  have := o.isLt
  have : o.val ≠ 0 := fun h => h0 (Fin.ext h)
  have : o.val ≠ 2 := fun h => h2 (Fin.ext h)
  exact Fin.ext (by omega)

theorem fin3_exhaust {o : Fin 3} (h0 : o ≠ 0) (h1 : o ≠ 1) (h2 : o ≠ 2) : False :=
  h1 (fin3_eq_one h0 h2)

theorem bool_and_le_and {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ && b₁) ≤ (a₂ && b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

theorem bool_or_le_or {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ || b₁) ≤ (a₂ || b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

def gateApply (o : Fin 3) (a b : Bool) : Bool :=
  if o = 0 then a && b else if o = 1 then a || b else !a

def CDag.evalK {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) : ℕ → (ℕ → Bool)
  | 0 => fun w => if h : w < n then x ⟨w, h⟩ else false
  | k + 1 =>
    let prev := D.evalK x k
    if hk : k < m then
      let j : Fin m := ⟨k, hk⟩
      let v := gateApply (D.op j) (prev (D.s1 j)) (prev (D.s2 j))
      fun w => if w = n + k then v else prev w
    else prev

def CDag.eval {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) : Bool :=
  D.evalK x m (n + m - 1)

theorem CDag.evalK_ne {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) {k w : ℕ} (h : w ≠ n + k) :
    D.evalK x (k + 1) w = D.evalK x k w := by
  simp only [CDag.evalK]; split_ifs <;> simp [h]

theorem CDag.evalK_ge {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) {k₁ k₂ w : ℕ}
    (hw : w < n + k₁) (hk : k₁ ≤ k₂) : D.evalK x k₂ w = D.evalK x k₁ w := by
  induction hk with
  | refl => rfl
  | @step k hle ih =>
    have hle' : k₁ ≤ k := hle
    rw [CDag.evalK_ne D x (by omega), ih]

theorem CDag.evalK_in {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) {k w : ℕ} (hw : w < n) :
    D.evalK x k w = x ⟨w, hw⟩ := by
  rw [CDag.evalK_ge D x (k₁ := 0) (by omega) (Nat.zero_le k)]
  simp [CDag.evalK, hw]

theorem CDag.evalK_gate {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) (j : Fin m) :
    D.evalK x m (n + j.val) =
      gateApply (D.op j) (D.evalK x m (D.s1 j)) (D.evalK x m (D.s2 j)) := by
  have h1 := CDag.evalK_ge D x (k₁ := j.val + 1) (k₂ := m) (w := n + j.val) (by omega) (by omega)
  have h2 := CDag.evalK_ge D x (k₁ := j.val) (k₂ := m) (D.hs1 j) (by omega)
  have h3 := CDag.evalK_ge D x (k₁ := j.val) (k₂ := m) (D.hs2 j) (by omega)
  rw [h1, h2, h3]; simp [CDag.evalK, j.isLt]

def CDag.snoc {n m : ℕ} (D : CDag n m) (o : Fin 3) (a b : ℕ)
    (ha : a < n + m) (hb : b < n + m)
    (ho : (o = 2 ∧ a = b) ∨ (o ≠ 2 ∧ a < b)) : CDag n (m + 1) where
  op j := if h : j.val < m then D.op ⟨j.val, h⟩ else o
  s1 j := if h : j.val < m then D.s1 ⟨j.val, h⟩ else a
  s2 j := if h : j.val < m then D.s2 ⟨j.val, h⟩ else b
  hs1 j := by
    split_ifs with h
    · exact D.hs1 ⟨j.val, h⟩
    · have : j.val = m := by omega
      rw [this]; exact ha
  hs2 j := by
    split_ifs with h
    · exact D.hs2 ⟨j.val, h⟩
    · have : j.val = m := by omega
      rw [this]; exact hb
  hord j := by
    split_ifs with h
    · exact D.hord ⟨j.val, h⟩
    · exact ho

theorem CDag.evalK_snoc {n m : ℕ} (D : CDag n m) (o : Fin 3) (a b : ℕ)
    (ha : a < n + m) (hb : b < n + m) (ho : (o = 2 ∧ a = b) ∨ (o ≠ 2 ∧ a < b))
    (x : Fin n → Bool) : ∀ k ≤ m, ∀ w, (D.snoc o a b ha hb ho).evalK x k w = D.evalK x k w
  | 0, _, _ => rfl
  | k + 1, hk, w => by
    have ih := CDag.evalK_snoc D o a b ha hb ho x k (by omega)
    have hkm : k < m := by omega
    have h1 : (D.snoc o a b ha hb ho).op ⟨k, by omega⟩ = D.op ⟨k, hkm⟩ := by simp [CDag.snoc, hkm]
    have h2 : (D.snoc o a b ha hb ho).s1 ⟨k, by omega⟩ = D.s1 ⟨k, hkm⟩ := by simp [CDag.snoc, hkm]
    have h3 : (D.snoc o a b ha hb ho).s2 ⟨k, by omega⟩ = D.s2 ⟨k, hkm⟩ := by simp [CDag.snoc, hkm]
    simp only [CDag.evalK, show k < m + 1 by omega, hkm, dite_true, h1, h2, h3, ih]

def CDag.take {n m : ℕ} (D : CDag n m) (k : ℕ) (hk : k ≤ m) : CDag n k where
  op j := D.op ⟨j.val, by omega⟩
  s1 j := D.s1 ⟨j.val, by omega⟩
  s2 j := D.s2 ⟨j.val, by omega⟩
  hs1 j := D.hs1 ⟨j.val, by omega⟩
  hs2 j := D.hs2 ⟨j.val, by omega⟩
  hord j := D.hord ⟨j.val, by omega⟩

theorem CDag.evalK_take {n m : ℕ} (D : CDag n m) (k : ℕ) (hk : k ≤ m) (x : Fin n → Bool) :
    ∀ t ≤ k, ∀ w, (D.take k hk).evalK x t w = D.evalK x t w
  | 0, _, _ => rfl
  | t + 1, ht, w => by
    have ih := CDag.evalK_take D k hk x t (by omega)
    have htk : t < k := by omega
    have htm : t < m := by omega
    have h1 : (D.take k hk).op ⟨t, htk⟩ = D.op ⟨t, htm⟩ := rfl
    have h2 : (D.take k hk).s1 ⟨t, htk⟩ = D.s1 ⟨t, htm⟩ := rfl
    have h3 : (D.take k hk).s2 ⟨t, htk⟩ = D.s2 ⟨t, htm⟩ := rfl
    simp only [CDag.evalK, htk, htm, dite_true]
    rw [h1, h2, h3, ih, ih, ih]

def evalWireVal {n m : ℕ} (D : CDag n m) (x : Fin n → Bool) : Bool ⊕ ℕ → Bool
  | Sum.inl b => b
  | Sum.inr w => D.evalK x m w

def ValOk (n m : ℕ) : Bool ⊕ ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr w => w < n + m

theorem valOk_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {v : Bool ⊕ ℕ} (hv : ValOk n m₁ v) : ValOk n m₂ v := by
  cases v with | inl _ => trivial | inr w => dsimp [ValOk] at *; omega

theorem evalWireVal_snoc {n m : ℕ} (D : CDag n m) (o : Fin 3) (a b : ℕ)
    (ha : a < n + m) (hb : b < n + m) (ho : (o = 2 ∧ a = b) ∨ (o ≠ 2 ∧ a < b))
    (x : Fin n → Bool) {v : Bool ⊕ ℕ} (hv : ValOk n m v) :
    evalWireVal (D.snoc o a b ha hb ho) x v = evalWireVal D x v := by
  cases v with
  | inl _ => rfl
  | inr w =>
    dsimp [evalWireVal, ValOk] at hv ⊢
    rw [CDag.evalK_ne _ x (by omega), CDag.evalK_snoc D o a b ha hb ho x m le_rfl]

theorem wires_fold_len (l : List Gate) : ∀ acc : List Bool,
    (l.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) acc).length =
      acc.length + l.length := by
  induction l with
  | nil => intro acc; simp
  | cons hd tl ih => intro acc; simp only [List.foldl_cons, List.length_cons]; rw [ih, List.length_append, List.length_singleton]; omega

theorem foldl_append_step (gs : List Gate) (n : ℕ)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ (m : ℕ) (D : CDag n m) (env : List (Bool ⊕ ℕ)),
      m ≤ gs.length ∧ env.length = n + gs.length ∧ (∀ v ∈ env, ValOk n m v) ∧
      (∀ x : Fin n → Bool, ∀ i, evalWireVal D x (env.getD i (Sum.inl false)) =
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨0, ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩,
      (List.range n).map Sum.inr, le_rfl, by simp, ?_, ?_⟩
    · intro v hv; simp only [List.mem_map, List.mem_range] at hv; obtain ⟨i, hi, rfl⟩ := hv; simpa [ValOk] using hi
    · intro x i; simp only [List.foldl_nil]
      by_cases hi : i < n
      · have h1 : ((List.range n).map Sum.inr).getD i (Sum.inl false) = Sum.inr i := by simp [List.getD_eq_getElem?_getD, hi]
        rw [h1]; simp [evalWireVal, CDag.evalK, hi, List.getD_eq_getElem?_getD]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]; rfl
  | append_singleton gs g ih =>
    have hgs0 : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (List.mem_append_left _ hg')
    have hg := hgs g (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨m, D, env, hm, hlen, hok, hev⟩ := ih hgs0
    have step_fold : ∀ (x : Fin n → Bool) (i : ℕ),
        ((gs ++ [g]).foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false =
        if i = n + gs.length then g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))
        else evalWireVal D x (env.getD i (Sum.inl false)) := by
      intro x i; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set W := gs.foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)
      have hWlen : W.length = n + gs.length := by rw [wires_fold_len, List.length_ofFn]
      have hmap : (g.inputs.map fun idx => W.getD idx false) = (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false))) :=
        List.map_congr_left fun idx _ => (hev x idx).symm
      rw [hmap]; split_ifs with hi
      · subst hi; rw [← hWlen]; simp
      · by_cases hlt : i < W.length
        · rw [List.getD_append _ _ _ _ hlt, hev x i]
        · have h1 : (W ++ [g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))]).getD i false = false := List.getD_eq_default _ _ (by simp [hWlen]; omega)
          have h2 : W.getD i false = false := List.getD_eq_default _ _ (by omega)
          rw [h1, hev x i, h2]
    have getOk : ∀ idx, ValOk n m (env.getD idx (Sum.inl false)) := by
      intro idx; by_cases hlt : idx < env.length
      · rw [List.getD_eq_getElem _ _ hlt]; exact hok _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (by omega)]; trivial
    have mkNoGate : ∀ v : Bool ⊕ ℕ, ValOk n m v →
        (∀ x : Fin n → Bool, evalWireVal D x v = g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))) →
        ∃ (m' : ℕ) (D' : CDag n m') (env' : List (Bool ⊕ ℕ)), m' ≤ (gs ++ [g]).length ∧ env'.length = n + (gs ++ [g]).length ∧
          (∀ u ∈ env', ValOk n m' u) ∧ (∀ x : Fin n → Bool, ∀ i, evalWireVal D' x (env'.getD i (Sum.inl false)) =
            ((gs ++ [g]).foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false) := by
      intro v hv heq
      refine ⟨m, D, env ++ [v], by simp; omega, by simp [hlen]; omega, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact hok u hu
        · rw [List.mem_singleton.1 hu]; exact hv
      · intro x i; rw [step_fold x i]; split_ifs with hi
        · subst hi; rw [← hlen]; simp [heq x]
        · by_cases hlt : i < env.length
          · rw [List.getD_append _ _ _ _ hlt]
          · rw [List.getD_eq_default _ _ (by simp [hlen]; omega), List.getD_eq_default _ _ (by omega)]
    have mkOneGate : ∀ (o : Fin 3) (a b : ℕ) (ha : a < n + m) (hb : b < n + m) (ho : (o = 2 ∧ a = b) ∨ (o ≠ 2 ∧ a < b)),
        (∀ x : Fin n → Bool, gateApply o (D.evalK x m a) (D.evalK x m b) =
          g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))) →
        ∃ (m' : ℕ) (D' : CDag n m') (env' : List (Bool ⊕ ℕ)), m' ≤ (gs ++ [g]).length ∧ env'.length = n + (gs ++ [g]).length ∧
          (∀ u ∈ env', ValOk n m' u) ∧ (∀ x : Fin n → Bool, ∀ i, evalWireVal D' x (env'.getD i (Sum.inl false)) =
            ((gs ++ [g]).foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false) := by
      intro o a b ha hb ho heq
      let D' := D.snoc o a b ha hb ho
      refine ⟨m + 1, D', env ++ [Sum.inr (n + m)], by simp; omega, by simp [hlen]; omega, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact valOk_mono (by omega) (hok u hu)
        · rw [List.mem_singleton.1 hu]; dsimp [ValOk]; omega
      · intro x i; rw [step_fold x i]; split_ifs with hi
        · subst hi
          have hget : (env ++ [Sum.inr (n + m)]).getD (n + gs.length) (Sum.inl false) = Sum.inr (n + m) := by rw [← hlen]; simp
          rw [hget]; change D'.evalK x (m + 1) (n + m) = _
          rw [CDag.evalK_gate D' x ⟨m, by omega⟩]
          have hsn1 : D'.op ⟨m, by omega⟩ = o := by simp [D', CDag.snoc]
          have hsn2 : D'.s1 ⟨m, by omega⟩ = a := by simp [D', CDag.snoc]
          have hsn3 : D'.s2 ⟨m, by omega⟩ = b := by simp [D', CDag.snoc]
          rw [hsn1, hsn2, hsn3, CDag.evalK_ne D' x (by omega), CDag.evalK_snoc D o a b ha hb ho x m le_rfl,
              CDag.evalK_ne D' x (by omega), CDag.evalK_snoc D o a b ha hb ho x m le_rfl]
          exact heq x
        · by_cases hlt : i < env.length
          · rw [List.getD_append _ _ _ _ hlt]; exact evalWireVal_snoc D o a b ha hb ho x (getOk i)
          · rw [List.getD_eq_default _ _ (by simp [hlen]; omega), List.getD_eq_default _ _ (by omega)]; rfl
    rcases g with ⟨gop, gins⟩; dsimp only at hg; rcases hg with ⟨hop, hglen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · rcases gins with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, l⟩⟩⟩
      · exact mkNoGate (Sum.inl true) trivial (fun _ => rfl)
      · exact mkNoGate (env.getD i1 (Sum.inl false)) (getOk i1) (fun x => by simp [GateOp.eval])
      · have ok1 := getOk i1; have ok2 := getOk i2
        cases hv1 : env.getD i1 (Sum.inl false) with
        | inl b1 =>
          cases b1
          · exact mkNoGate (Sum.inl false) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
          · exact mkNoGate (env.getD i2 (Sum.inl false)) ok2 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
        | inr w1 =>
          rw [hv1] at ok1; dsimp [ValOk] at ok1
          cases hv2 : env.getD i2 (Sum.inl false) with
          | inl b2 =>
            cases b2
            · exact mkNoGate (Sum.inl false) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
          | inr w2 =>
            rw [hv2] at ok2; dsimp [ValOk] at ok2
            rcases lt_trichotomy w1 w2 with hlt | heq | hgt
            · exact mkOneGate 0 w1 w2 ok1 ok2 (Or.inr ⟨by decide, hlt⟩) (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal])
            · subst heq; exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkOneGate 0 w2 w1 ok2 ok1 (Or.inr ⟨by decide, hgt⟩) (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal, Bool.and_comm])
      · simp at hglen
    · rcases gins with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, l⟩⟩⟩
      · exact mkNoGate (Sum.inl false) trivial (fun _ => rfl)
      · exact mkNoGate (env.getD i1 (Sum.inl false)) (getOk i1) (fun x => by simp [GateOp.eval])
      · have ok1 := getOk i1; have ok2 := getOk i2
        cases hv1 : env.getD i1 (Sum.inl false) with
        | inl b1 =>
          cases b1
          · exact mkNoGate (env.getD i2 (Sum.inl false)) ok2 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
          · exact mkNoGate (Sum.inl true) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
        | inr w1 =>
          rw [hv1] at ok1; dsimp [ValOk] at ok1
          cases hv2 : env.getD i2 (Sum.inl false) with
          | inl b2 =>
            cases b2
            · exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkNoGate (Sum.inl true) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv2]; simp [GateOp.eval, evalWireVal])
          | inr w2 =>
            rw [hv2] at ok2; dsimp [ValOk] at ok2
            rcases lt_trichotomy w1 w2 with hlt | heq | hgt
            · exact mkOneGate 1 w1 w2 ok1 ok2 (Or.inr ⟨by decide, hlt⟩) (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal])
            · subst heq; exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkOneGate 1 w2 w1 ok2 ok1 (Or.inr ⟨by decide, hgt⟩) (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal, Bool.or_comm])
      · simp at hglen
    · rcases gins with _ | ⟨i1, rest⟩
      · exact mkNoGate (Sum.inl true) trivial (fun _ => rfl)
      · have ok1 := getOk i1
        cases hv1 : env.getD i1 (Sum.inl false) with
        | inl b1 => exact mkNoGate (Sum.inl (!b1)) trivial (fun x => by dsimp only; simp only [List.map_cons]; rw [hv1]; simp [GateOp.eval, evalWireVal])
        | inr w1 =>
          rw [hv1] at ok1; dsimp [ValOk] at ok1
          exact mkOneGate 2 w1 w1 ok1 ok1 (Or.inl ⟨rfl, rfl⟩) (fun x => by dsimp only; simp only [List.map_cons]; rw [hv1]; simp [GateOp.eval, gateApply, evalWireVal])

abbrev Ess {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!(x i)))

abbrev IsMono {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (x : Fin n → Bool) (i : Fin n), f (Function.update x i false) ≤ f (Function.update x i true)

abbrev IsAnti {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (x : Fin n → Bool) (i : Fin n), f (Function.update x i true) ≤ f (Function.update x i false)

theorem hasClean_of_hasCircuitSize {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (hess : ∀ i : Fin n, Ess f i) (hn : 2 ≤ n) (h : HasCircuitSize n f s) :
    ∃ m ≤ s, 1 ≤ m ∧ ∃ D : CDag n m, ∀ x, D.eval x = f x := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hclen : C.gates.length ≤ s := hsz
  obtain ⟨m, D, env, hm, _, hok, hwire⟩ := foldl_append_step C.gates n hfan
  have hgetOk : ValOk n m (env.getD C.output (Sum.inl false)) := by
    by_cases hlt : C.output < env.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hok _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  cases hv : env.getD C.output (Sum.inl false) with
  | inl b =>
    exfalso; obtain ⟨x, hx⟩ := hess ⟨0, by omega⟩
    have h1 : f x = b := by have hw := hwire x C.output; rw [hv] at hw; exact (hev x).symm.trans hw.symm
    have h2 : f (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))) = b := by
      have hw := hwire (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))) C.output; rw [hv] at hw; exact (hev _).symm.trans hw.symm
    exact hx (h1.trans h2.symm)
  | inr w =>
    rw [hv] at hgetOk; dsimp [ValOk] at hgetOk
    by_cases hwn : w < n
    · exfalso
      let j : Fin n := if w = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hjne : j.val ≠ w := by dsimp [j]; split_ifs with hw0 <;> dsimp <;> omega
      obtain ⟨x, hx⟩ := hess j
      have h1 : f x = x ⟨w, hwn⟩ := by
        have hw := hwire x C.output; rw [hv] at hw
        exact ((hev x).symm.trans hw.symm).trans (CDag.evalK_in D x hwn)
      have h2 : f (Function.update x j (!(x j))) = Function.update x j (!(x j)) ⟨w, hwn⟩ := by
        have hw := hwire (Function.update x j (!(x j))) C.output; rw [hv] at hw
        exact ((hev _).symm.trans hw.symm).trans (CDag.evalK_in D _ hwn)
      have h3 : Function.update x j (!(x j)) ⟨w, hwn⟩ = x ⟨w, hwn⟩ :=
        Function.update_of_ne (by intro he; exact hjne (congrArg Fin.val he).symm) _ _
      exact hx (h1.trans (h2.trans h3).symm)
    · refine ⟨w - n + 1, by omega, by omega, D.take (w - n + 1) (by omega), ?_⟩
      intro x; dsimp [CDag.eval]
      rw [show n + (w - n) = w by omega, CDag.evalK_take D (w - n + 1) (by omega) x (w - n + 1) le_rfl,
          ← CDag.evalK_ge D x (k₁ := w - n + 1) (k₂ := m) (by omega) (by omega)]
      have hw := hwire x C.output; rw [hv] at hw; exact hw.trans (hev x)

def CDag.delGate {n m : ℕ} (D : CDag n (m + 1)) (h : Fin (m + 1))
    (hun : ∀ g : Fin (m + 1), h.val < g.val → D.s1 g ≠ n + h.val ∧ D.s2 g ≠ n + h.val) : CDag n m where
  op j := D.op (if hj : j.val < h.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)
  s1 j := let w := D.s1 (if hj : j.val < h.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩); if w < n + h.val then w else w - 1
  s2 j := let w := D.s2 (if hj : j.val < h.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩); if w < n + h.val then w else w - 1
  hs1 j := by
    have hjlt := j.isLt; by_cases hj : j.val < h.val
    · simp only [hj, dite_true]; have hlt : D.s1 ⟨j.val, by omega⟩ < n + j.val := D.hs1 ⟨j.val, by omega⟩; split_ifs <;> omega
    · simp only [hj, dite_false]; have hlt : D.s1 ⟨j.val + 1, by omega⟩ < n + (j.val + 1) := D.hs1 ⟨j.val + 1, by omega⟩
      have hu := hun ⟨j.val + 1, by omega⟩ (show h.val < j.val + 1 by omega); split_ifs <;> omega
  hs2 j := by
    have hjlt := j.isLt; by_cases hj : j.val < h.val
    · simp only [hj, dite_true]; have hlt : D.s2 ⟨j.val, by omega⟩ < n + j.val := D.hs2 ⟨j.val, by omega⟩; split_ifs <;> omega
    · simp only [hj, dite_false]; have hlt : D.s2 ⟨j.val + 1, by omega⟩ < n + (j.val + 1) := D.hs2 ⟨j.val + 1, by omega⟩
      have hu := hun ⟨j.val + 1, by omega⟩ (show h.val < j.val + 1 by omega); split_ifs <;> omega
  hord j := by
    have hjlt := j.isLt; by_cases hj : j.val < h.val
    · simp only [hj, dite_true]
      have h1 : D.s1 ⟨j.val, by omega⟩ < n + j.val := D.hs1 ⟨j.val, by omega⟩
      have h2 : D.s2 ⟨j.val, by omega⟩ < n + j.val := D.hs2 ⟨j.val, by omega⟩
      have h1' : D.s1 ⟨j.val, by omega⟩ < n + h.val := by omega
      have h2' : D.s2 ⟨j.val, by omega⟩ < n + h.val := by omega
      simp only [h1', h2', ite_true]; exact D.hord ⟨j.val, by omega⟩
    · simp only [hj, dite_false]
      have ho := D.hord ⟨j.val + 1, by omega⟩
      have hu := hun ⟨j.val + 1, by omega⟩ (show h.val < j.val + 1 by omega)
      rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, by rw [h2]⟩
      · right; refine ⟨h1, ?_⟩; split_ifs <;> omega

theorem CDag.evalK_delGate {n m : ℕ} (D : CDag n (m + 1)) (h : Fin (m + 1))
    (hun : ∀ g : Fin (m + 1), h.val < g.val → D.s1 g ≠ n + h.val ∧ D.s2 g ≠ n + h.val) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w < n + k, (D.delGate h hun).evalK x k w = D.evalK x (m + 1) (if w < n + h.val then w else w + 1) := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hlt : w < n + h.val := by omega
    rw [CDag.evalK_in _ x hw, ite_eq_left_iff.2 (fun hc => absurd hlt hc), CDag.evalK_in D x hw]
  | succ k ih =>
    intro hk w hw
    by_cases hwk : w = n + k
    · subst hwk
      have hgate := CDag.evalK_gate (D.delGate h hun) x ⟨k, by omega⟩
      rw [CDag.evalK_ge (D.delGate h hun) x (k₁ := k + 1) (k₂ := m) (by omega) hk] at hgate
      rw [hgate]
      have h1 := CDag.evalK_ge (D.delGate h hun) x (k₁ := k) (k₂ := m) ((D.delGate h hun).hs1 ⟨k, by omega⟩) (by omega)
      have h2 := CDag.evalK_ge (D.delGate h hun) x (k₁ := k) (k₂ := m) ((D.delGate h hun).hs2 ⟨k, by omega⟩) (by omega)
      rw [h1, h2, ih (by omega) _ ((D.delGate h hun).hs1 ⟨k, by omega⟩), ih (by omega) _ ((D.delGate h hun).hs2 ⟨k, by omega⟩)]
      by_cases hkh : k < h.val
      · have hcond : n + k < n + h.val := by omega
        rw [ite_eq_left_iff.2 (fun hc => absurd hcond hc), CDag.evalK_gate D x ⟨k, by omega⟩]
        have hs1lt : D.s1 ⟨k, by omega⟩ < n + h.val := by have : D.s1 ⟨k, by omega⟩ < n + k := D.hs1 ⟨k, by omega⟩; omega
        have hs2lt : D.s2 ⟨k, by omega⟩ < n + h.val := by have : D.s2 ⟨k, by omega⟩ < n + k := D.hs2 ⟨k, by omega⟩; omega
        simp [CDag.delGate, hkh, hs1lt, hs2lt]
      · have hcond : ¬ (n + k < n + h.val) := by omega
        rw [ite_eq_right_iff.2 (fun hc => absurd hc hcond), show n + k + 1 = n + (k + 1) by omega, CDag.evalK_gate D x ⟨k + 1, by omega⟩]
        have hu := hun ⟨k + 1, by omega⟩ (show h.val < k + 1 by omega)
        simp only [CDag.delGate, hkh, dite_false]
        have e1 : (if (if D.s1 ⟨k + 1, by omega⟩ < n + h.val then D.s1 ⟨k + 1, by omega⟩ else D.s1 ⟨k + 1, by omega⟩ - 1) < n + h.val
            then (if D.s1 ⟨k + 1, by omega⟩ < n + h.val then D.s1 ⟨k + 1, by omega⟩ else D.s1 ⟨k + 1, by omega⟩ - 1)
            else (if D.s1 ⟨k + 1, by omega⟩ < n + h.val then D.s1 ⟨k + 1, by omega⟩ else D.s1 ⟨k + 1, by omega⟩ - 1) + 1) = D.s1 ⟨k + 1, by omega⟩ := by split_ifs <;> omega
        have e2 : (if (if D.s2 ⟨k + 1, by omega⟩ < n + h.val then D.s2 ⟨k + 1, by omega⟩ else D.s2 ⟨k + 1, by omega⟩ - 1) < n + h.val
            then (if D.s2 ⟨k + 1, by omega⟩ < n + h.val then D.s2 ⟨k + 1, by omega⟩ else D.s2 ⟨k + 1, by omega⟩ - 1)
            else (if D.s2 ⟨k + 1, by omega⟩ < n + h.val then D.s2 ⟨k + 1, by omega⟩ else D.s2 ⟨k + 1, by omega⟩ - 1) + 1) = D.s2 ⟨k + 1, by omega⟩ := by split_ifs <;> omega
        rw [e1, e2]
    · rw [CDag.evalK_ne _ x hwk]; exact ih (by omega) w (by omega)

def fanout {n m : ℕ} (D : CDag n m) (w : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin m => D.s1 j = w).card +
  (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card

def notCount {n m : ℕ} (D : CDag n m) : ℕ :=
  (Finset.univ.filter fun j : Fin m => D.op j = 2).card

theorem sum_fanout {n m : ℕ} (D : CDag n m) (hm : 1 ≤ m) :
    (Finset.range (n + m - 1)).sum (fanout D) = 2 * m - notCount D := by
  have h1 : (Finset.range (n + m - 1)).sum (fun w => (Finset.univ.filter fun j : Fin m => D.s1 j = w).card) = m := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin m))) (t := Finset.range (n + m - 1)) (g := D.s1)]
    have hall : (Finset.univ.filter fun j : Fin m => D.s1 j ∈ Finset.range (n + m - 1)) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, iff_true]; have := D.hs1 j; omega
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.range (n + m - 1)).sum (fun w => (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card) = m - notCount D := by
    have hfilt : ∀ w, (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w) =
        ((Finset.univ.filter fun j : Fin m => D.op j ≠ 2).filter fun j => D.s2 j = w) := fun w => by ext j; simp
    simp_rw [hfilt]; rw [Finset.sum_card_fiberwise_eq_card_filter]
    have hall : ((Finset.univ.filter fun j : Fin m => D.op j ≠ 2).filter fun j => D.s2 j ∈ Finset.range (n + m - 1)) =
        (Finset.univ.filter fun j : Fin m => D.op j ≠ 2) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, and_iff_left_iff_imp]; intro _; have := D.hs2 j; omega
    rw [hall]
    have hcomp : (Finset.univ.filter fun j : Fin m => D.op j ≠ 2).card + notCount D = m := by
      unfold notCount; rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter fun j : Fin m => D.op j ≠ 2) ∪ (Finset.univ.filter fun j : Fin m => D.op j = 2) = Finset.univ := by ext j; simp [em']
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_filter]; intro j _ hne heq; exact hne heq
    omega
  have hsum : (Finset.range (n + m - 1)).sum (fanout D) =
      (Finset.range (n + m - 1)).sum (fun w => (Finset.univ.filter fun j : Fin m => D.s1 j = w).card) +
      (Finset.range (n + m - 1)).sum (fun w => (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card) := by
    rw [← Finset.sum_add_distrib]; rfl
  rw [hsum, h1, h2]
  have hle : notCount D ≤ m := le_trans (Finset.card_filter_le _ _) (by simp)
  omega

theorem cdag_zero_not_ess {n : ℕ} {f : (Fin n → Bool) → Bool} (hn : 2 ≤ n)
    (hess : ∀ i : Fin n, Ess f i) (D : CDag n 0) (hD : ∀ x, D.eval x = f x) : False := by
  obtain ⟨x, hx⟩ := hess ⟨0, by omega⟩
  have h1 : D.eval x = x ⟨n - 1, by omega⟩ := CDag.evalK_in D x (by omega)
  have h2 : D.eval (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))) =
      Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩)) ⟨n - 1, by omega⟩ := CDag.evalK_in D _ (by omega)
  have h3 : Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩)) ⟨n - 1, by omega⟩ = x ⟨n - 1, by omega⟩ :=
    Function.update_of_ne (by intro he; have := congrArg Fin.val he; dsimp at this; omega) _ _
  exact hx (by rw [← hD x, ← hD _, h1, h2, h3])

theorem exists_min_cdag {n s : ℕ} {f : (Fin n → Bool) → Bool} (hn : 2 ≤ n)
    (hess : ∀ i : Fin n, Ess f i) (h : ∃ m ≤ s, 1 ≤ m ∧ ∃ D : CDag n m, ∀ x, D.eval x = f x) :
    ∃ m ≤ s, 1 ≤ m ∧ ∃ D : CDag n m, (∀ x, D.eval x = f x) ∧ (∀ m' < m, ∀ D' : CDag n m', ¬ ∀ x, D'.eval x = f x) := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ ∃ D : CDag n m, ∀ x, D.eval x = f x := by obtain ⟨m, _, hm1, D, hD⟩ := h; exact ⟨m, hm1, D, hD⟩
  obtain ⟨m₀, hm₀le, hm₀1, D₀, hD₀⟩ := h
  refine ⟨Nat.find hex, le_trans (Nat.find_min' hex ⟨hm₀1, D₀, hD₀⟩) hm₀le, ?_⟩
  obtain ⟨hm1, D, hD⟩ := Nat.find_spec hex
  refine ⟨hm1, D, hD, fun m' hm' D' hD' => ?_⟩
  by_cases hm'0 : m' = 0
  · subst hm'0; exact cdag_zero_not_ess hn hess D' hD'
  · exact Nat.find_min hex hm' ⟨by omega, D', hD'⟩

theorem exists_min_mono_cdag {n s : ℕ} {g : (Fin n → Bool) → Bool} (hn : 2 ≤ n)
    (hess : ∀ i : Fin n, Ess g i)
    (h : ∃ m ≤ s, 1 ≤ m ∧ ∃ M : CDag n m, notCount M = 0 ∧ ∀ x, M.eval x = g x) :
    ∃ m ≤ s, 1 ≤ m ∧ ∃ M : CDag n m, notCount M = 0 ∧ (∀ x, M.eval x = g x) ∧
      (∀ m' < m, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = g x) := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ ∃ M : CDag n m, notCount M = 0 ∧ ∀ x, M.eval x = g x := by
    obtain ⟨m, _, hm1, M, hno, hM⟩ := h; exact ⟨m, hm1, M, hno, hM⟩
  obtain ⟨m₀, hm₀le, hm₀1, M₀, hno₀, hM₀⟩ := h
  refine ⟨Nat.find hex, le_trans (Nat.find_min' hex ⟨hm₀1, M₀, hno₀, hM₀⟩) hm₀le, ?_⟩
  obtain ⟨hm1, M, hno, hM⟩ := Nat.find_spec hex
  refine ⟨hm1, M, hno, hM, fun m' hm' M' hno' hM' => ?_⟩
  by_cases hm'0 : m' = 0
  · subst hm'0; exact cdag_zero_not_ess hn hess M' hM'
  · exact Nat.find_min hex hm' ⟨by omega, M', hno', hM'⟩

theorem fanout_pos_of_min {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hm : 1 ≤ m) (hD : ∀ x, D.eval x = f x)
    (hmin : ∀ m' < m, ∀ D' : CDag n m', ¬ ∀ x, D'.eval x = f x)
    (hess : ∀ i : Fin n, Ess f i) : ∀ w < n + m - 1, 1 ≤ fanout D w := by
  intro w hw; by_contra h0; have hfo0 : fanout D w = 0 := by omega
  have hno1 : ∀ j : Fin m, D.s1 j ≠ w := fun j hj => by
    have : 0 < (Finset.univ.filter fun j : Fin m => D.s1 j = w).card := Finset.card_pos.2 ⟨j, by simp [hj]⟩; unfold fanout at hfo0; omega
  have hno2 : ∀ j : Fin m, D.s2 j ≠ w := fun j hj => by
    rcases D.hord j with ⟨_, heq⟩ | ⟨hop, _⟩
    · exact hno1 j (heq.trans hj)
    · have : 0 < (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card := Finset.card_pos.2 ⟨j, by simp [hop, hj]⟩; unfold fanout at hfo0; omega
  by_cases hwn : w < n
  · obtain ⟨x, hx⟩ := hess ⟨w, hwn⟩
    have hdep : ∀ k ≤ m, ∀ u < n + k, u ≠ w → D.evalK x k u = D.evalK (Function.update x ⟨w, hwn⟩ (!(x ⟨w, hwn⟩))) k u := by
      intro k; induction k with
      | zero => intro _ u hu hne; rw [CDag.evalK_in D _ hu, CDag.evalK_in D _ hu]; exact (Function.update_of_ne (by intro he; exact hne (congrArg Fin.val he)) _ _).symm
      | succ k ih =>
        intro hk u hu hne; by_cases huk : u = n + k
        · subst huk; simp only [CDag.evalK, show k < m by omega, dite_true, ite_true]
          rw [ih (by omega) _ (D.hs1 ⟨k, by omega⟩) (hno1 _), ih (by omega) _ (D.hs2 ⟨k, by omega⟩) (hno2 _)]
        · rw [CDag.evalK_ne D _ huk, CDag.evalK_ne D _ huk]; exact ih (by omega) u (by omega) hne
    exact hx (by rw [← hD x, ← hD _, CDag.eval, CDag.eval]; exact hdep m le_rfl (n + m - 1) (by omega) (by omega))
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    let h : Fin (m' + 1) := ⟨w - n, by omega⟩
    have hun : ∀ g : Fin (m' + 1), h.val < g.val → D.s1 g ≠ n + h.val ∧ D.s2 g ≠ n + h.val := fun g _ => by
      have he : n + h.val = w := by dsimp [h]; omega
      rw [he]; exact ⟨hno1 g, hno2 g⟩
    refine hmin m' (by omega) (D.delGate h hun) fun x => ?_
    dsimp [CDag.eval]
    have he := CDag.evalK_delGate D h hun x m' le_rfl (n + m' - 1) (by omega)
    have hcond : ¬ (n + m' - 1 < n + h.val) := by dsimp [h]; omega
    rw [he, ite_eq_right_iff.2 (fun hc => absurd hc hcond), show n + m' - 1 + 1 = n + (m' + 1) - 1 by omega]; exact hD x

theorem fanout_pos_of_mono_min {n m : ℕ} {g : (Fin n → Bool) → Bool}
    (M : CDag n m) (hm : 1 ≤ m) (hno : notCount M = 0) (hM : ∀ x, M.eval x = g x)
    (hmin : ∀ m' < m, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = g x)
    (hess : ∀ i : Fin n, Ess g i) : ∀ w < n + m - 1, 1 ≤ fanout M w := by
  have hno_all : ∀ j : Fin m, M.op j ≠ 2 := fun j hj => by have : 0 < notCount M := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
  intro w hw; by_contra h0; have hfo0 : fanout M w = 0 := by omega
  have hno1 : ∀ j : Fin m, M.s1 j ≠ w := fun j hj => by have : 0 < (Finset.univ.filter fun j : Fin m => M.s1 j = w).card := Finset.card_pos.2 ⟨j, by simp [hj]⟩; unfold fanout at hfo0; omega
  have hno2 : ∀ j : Fin m, M.s2 j ≠ w := fun j hj => by have : 0 < (Finset.univ.filter fun j : Fin m => M.op j ≠ 2 ∧ M.s2 j = w).card := Finset.card_pos.2 ⟨j, by simp [hno_all j, hj]⟩; unfold fanout at hfo0; omega
  by_cases hwn : w < n
  · obtain ⟨x, hx⟩ := hess ⟨w, hwn⟩
    have hdep : ∀ k ≤ m, ∀ u < n + k, u ≠ w → M.evalK x k u = M.evalK (Function.update x ⟨w, hwn⟩ (!(x ⟨w, hwn⟩))) k u := by
      intro k; induction k with
      | zero => intro _ u hu hne; rw [CDag.evalK_in M _ hu, CDag.evalK_in M _ hu]; exact (Function.update_of_ne (by intro he; exact hne (congrArg Fin.val he)) _ _).symm
      | succ k ih =>
        intro hk u hu hne; by_cases huk : u = n + k
        · subst huk; simp only [CDag.evalK, show k < m by omega, dite_true, ite_true]
          rw [ih (by omega) _ (M.hs1 ⟨k, by omega⟩) (hno1 _), ih (by omega) _ (M.hs2 ⟨k, by omega⟩) (hno2 _)]
        · rw [CDag.evalK_ne M _ huk, CDag.evalK_ne M _ huk]; exact ih (by omega) u (by omega) hne
    exact hx (by rw [← hM x, ← hM _, CDag.eval, CDag.eval]; exact hdep m le_rfl (n + m - 1) (by omega) (by omega))
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    let h : Fin (m' + 1) := ⟨w - n, by omega⟩
    have hun : ∀ g : Fin (m' + 1), h.val < g.val → M.s1 g ≠ n + h.val ∧ M.s2 g ≠ n + h.val := fun g _ => by
      have he : n + h.val = w := by dsimp [h]; omega
      rw [he]; exact ⟨hno1 g, hno2 g⟩
    have hdel_no : notCount (M.delGate h hun) = 0 := by
      unfold notCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj; dsimp [CDag.delGate] at hj; split_ifs at hj with hlt
      · exact hno_all ⟨j.val, by omega⟩ hj
      · exact hno_all ⟨j.val + 1, by omega⟩ hj
    refine hmin m' (by omega) (M.delGate h hun) hdel_no fun x => ?_
    dsimp [CDag.eval]
    have he := CDag.evalK_delGate M h hun x m' le_rfl (n + m' - 1) (by omega)
    have hcond : ¬ (n + m' - 1 < n + h.val) := by dsimp [h]; omega
    rw [he, ite_eq_right_iff.2 (fun hc => absurd hc hcond), show n + m' - 1 + 1 = n + (m' + 1) - 1 by omega]; exact hM x

theorem evalK_mono_const {n m : ℕ} (D : CDag n m) (hno : ∀ j : Fin m, D.op j ≠ 2) :
    (∀ k ≤ m, ∀ w < n + k, D.evalK (fun _ => false) k w = false) ∧
    (∀ k ≤ m, ∀ w < n + k, D.evalK (fun _ => true) k w = true) := by
  constructor
  · intro k; induction k with
    | zero => intro _ w hw; rw [CDag.evalK_in D _ hw]
    | succ k ih =>
      intro hk w hw; by_cases hwk : w = n + k
      · subst hwk; simp only [CDag.evalK, show k < m by omega, dite_true, ite_true]
        rw [ih (by omega) _ (D.hs1 ⟨k, by omega⟩), ih (by omega) _ (D.hs2 ⟨k, by omega⟩)]
        unfold gateApply
        split_ifs with h0 h1
        · rfl
        · rfl
        · exact False.elim (fin3_exhaust h0 h1 (hno ⟨k, by omega⟩))
      · rw [CDag.evalK_ne D _ hwk]; exact ih (by omega) w (by omega)
  · intro k; induction k with
    | zero => intro _ w hw; rw [CDag.evalK_in D _ hw]
    | succ k ih =>
      intro hk w hw; by_cases hwk : w = n + k
      · subst hwk; simp only [CDag.evalK, show k < m by omega, dite_true, ite_true]
        rw [ih (by omega) _ (D.hs1 ⟨k, by omega⟩), ih (by omega) _ (D.hs2 ⟨k, by omega⟩)]
        unfold gateApply
        split_ifs with h0 h1
        · rfl
        · rfl
        · exact False.elim (fin3_exhaust h0 h1 (hno ⟨k, by omega⟩))
      · rw [CDag.evalK_ne D _ hwk]; exact ih (by omega) w (by omega)

theorem notCount_pos_of_f0_true {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hm : 1 ≤ m) (hD : ∀ x, D.eval x = f x) (hf0 : f (fun _ => false) = true) :
    1 ≤ notCount D := by
  by_contra h0
  have hno : ∀ j : Fin m, D.op j ≠ 2 := fun j hj => by have : 0 < notCount D := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
  have h1 : D.eval (fun _ => false) = false := (evalK_mono_const D hno).1 m le_rfl (n + m - 1) (by omega)
  rw [hD, hf0] at h1; cases h1

def evalFixW {n m : ℕ} (D : CDag n m) (wstar : ℕ) (b : Bool) (x : Fin n → Bool) : ℕ → (ℕ → Bool)
  | 0 => fun w => if w = wstar then b else if h : w < n then x ⟨w, h⟩ else false
  | k + 1 =>
    let prev := evalFixW D wstar b x k
    if hk : k < m then
      let j : Fin m := ⟨k, hk⟩
      let v := if n + k = wstar then b else gateApply (D.op j) (prev (D.s1 j)) (prev (D.s2 j))
      fun w => if w = n + k then v else prev w
    else prev

theorem evalFixW_eq_evalK {n m : ℕ} (D : CDag n m) (wstar : ℕ) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w < n + k, evalFixW D wstar (D.evalK x m wstar) x k w = D.evalK x k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hwn : w < n := by omega
    simp only [evalFixW, CDag.evalK, hwn, dite_true]
    split_ifs with hwst
    · subst hwst; exact CDag.evalK_in D x hwn
    · rfl
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [evalFixW, CDag.evalK, hkm, dite_true]
    split_ifs with hwk hst
    · rw [← hst, CDag.evalK_ge D x (k₁ := k + 1) (k₂ := m) (by omega) (by omega)]
      simp [CDag.evalK, hkm]
    · rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · exact ih (by omega) w (by omega)

theorem evalFixW_mono_gnot {n m : ℕ} (D : CDag n m) (gnot : Fin m)
    (huniq : ∀ j : Fin m, D.op j = 2 → j = gnot) (b : Bool)
    {x y : Fin n → Bool} (hxy : ∀ i, x i ≤ y i) :
    ∀ k ≤ m, ∀ w < n + k, evalFixW D (n + gnot.val) b x k w ≤ evalFixW D (n + gnot.val) b y k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    have hne : w ≠ n + gnot.val := by omega
    simp [evalFixW, hw', hne, hxy]
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [evalFixW, hkm, dite_true]
    split_ifs with hwk hst
    · exact le_rfl
    · have hne : D.op ⟨k, hkm⟩ ≠ 2 := fun h2 => hst (by have := congrArg Fin.val (huniq _ h2); dsimp at this; omega)
      have h1 := ih (by omega) _ (D.hs1 ⟨k, hkm⟩)
      have h2 := ih (by omega) _ (D.hs2 ⟨k, hkm⟩)
      unfold gateApply; split_ifs with h0 h1'
      · exact bool_and_le_and h1 h2
      · exact bool_or_le_or h1 h2
      · exact False.elim (fin3_exhaust h0 h1' hne)
    · exact ih (by omega) w (by omega)

theorem evalK_before_gnot_const {n m : ℕ} (D : CDag n m) (gnot : Fin m)
    (huniq : ∀ j : Fin m, D.op j = 2 → j = gnot) :
    (∀ k ≤ gnot.val, ∀ w < n + k, D.evalK (fun _ => false) k w = false) ∧
    (∀ k ≤ gnot.val, ∀ w < n + k, D.evalK (fun _ => true) k w = true) := by
  have hno : ∀ j : Fin gnot.val, (D.take gnot.val (by omega)).op j ≠ 2 := fun j hj => by
    have := congrArg Fin.val (huniq ⟨j.val, by omega⟩ hj); dsimp at this; omega
  have hc := evalK_mono_const (D.take gnot.val (by omega)) hno
  exact ⟨fun k hk w hw => by rw [← CDag.evalK_take D gnot.val (by omega) _ k hk w]; exact hc.1 k hk w hw,
         fun k hk w hw => by rw [← CDag.evalK_take D gnot.val (by omega) _ k hk w]; exact hc.2 k hk w hw⟩

theorem one_not_top {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hm : 1 ≤ m) (hn : 2 ≤ n) (hD : ∀ x, D.eval x = f x)
    (hess : ∀ i : Fin n, Ess f i)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = false)
    (hu : notCount D = 1) :
    ∃ m' ≤ m - 1, 1 ≤ m' ∧ ∃ M : CDag n m', notCount M = 0 ∧ ∀ x, M.eval x = !(f x) := by
  obtain ⟨gnot, hgnot⟩ := Finset.card_eq_one.1 hu
  have hop2 : D.op gnot = 2 := (Finset.mem_filter.1 (by rw [hgnot]; simp : gnot ∈ _)).2
  have huniq : ∀ j : Fin m, D.op j = 2 → j = gnot := fun j hj =>
    Finset.mem_singleton.1 (by rw [← hgnot]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  have hbc := evalK_before_gnot_const D gnot huniq
  have hgn0 : D.evalK (fun _ => false) m (n + gnot.val) = true := by
    rw [CDag.evalK_gate D _ gnot, CDag.evalK_ge D _ (D.hs1 gnot) (by omega), hbc.1 gnot.val le_rfl _ (D.hs1 gnot), hop2]; rfl
  have hgn1 : D.evalK (fun _ => true) m (n + gnot.val) = false := by
    rw [CDag.evalK_gate D _ gnot, CDag.evalK_ge D _ (D.hs1 gnot) (by omega), hbc.2 gnot.val le_rfl _ (D.hs1 gnot), hop2]; rfl
  have htrue : ∀ x, evalFixW D (n + gnot.val) true x m (n + m - 1) = true := by
    intro x
    have h0 : evalFixW D (n + gnot.val) true (fun _ => false) m (n + m - 1) = true := by
      calc evalFixW D (n + gnot.val) true (fun _ => false) m (n + m - 1)
          = evalFixW D (n + gnot.val) (D.evalK (fun _ => false) m (n + gnot.val)) (fun _ => false) m (n + m - 1) := by rw [hgn0]
        _ = D.evalK (fun _ => false) m (n + m - 1) := evalFixW_eq_evalK D (n + gnot.val) _ m le_rfl (n + m - 1) (by omega)
        _ = true := by rw [← CDag.eval, hD, hf0]
    have hle := evalFixW_mono_gnot D gnot huniq true (x := fun _ => false) (y := x) (fun i => by cases x i <;> decide) m le_rfl (n + m - 1) (by omega)
    rw [h0] at hle
    cases h : evalFixW D (n + gnot.val) true x m (n + m - 1)
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl
  have hfalse : ∀ x, evalFixW D (n + gnot.val) false x m (n + m - 1) = false := by
    intro x
    have h1 : evalFixW D (n + gnot.val) false (fun _ => true) m (n + m - 1) = false := by
      calc evalFixW D (n + gnot.val) false (fun _ => true) m (n + m - 1)
          = evalFixW D (n + gnot.val) (D.evalK (fun _ => true) m (n + gnot.val)) (fun _ => true) m (n + m - 1) := by rw [hgn1]
        _ = D.evalK (fun _ => true) m (n + m - 1) := evalFixW_eq_evalK D (n + gnot.val) _ m le_rfl (n + m - 1) (by omega)
        _ = false := by rw [← CDag.eval, hD, hf1]
    have hle := evalFixW_mono_gnot D gnot huniq false (x := x) (y := fun _ => true) (fun i => by cases x i <;> decide) m le_rfl (n + m - 1) (by omega)
    rw [h1] at hle
    cases h : evalFixW D (n + gnot.val) false x m (n + m - 1)
    · rfl
    · rw [h] at hle; exact absurd hle (by decide)
  have heq : ∀ x, D.evalK x gnot.val (D.s1 gnot) = !(f x) := by
    intro x
    have h1 : f x = D.evalK x m (n + gnot.val) := by
      rw [← hD x, CDag.eval, ← evalFixW_eq_evalK D (n + gnot.val) x m le_rfl (n + m - 1) (by omega)]
      cases D.evalK x m (n + gnot.val)
      · exact hfalse x
      · exact htrue x
    have h2 : D.evalK x m (n + gnot.val) = !(D.evalK x gnot.val (D.s1 gnot)) := by
      rw [CDag.evalK_gate D x gnot, CDag.evalK_ge D x (D.hs1 gnot) (by omega), hop2]; rfl
    rw [h1, h2, Bool.not_not]
  have hs1ge : n ≤ D.s1 gnot := by
    by_contra hlt; push Not at hlt
    let j : Fin n := if D.s1 gnot = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hjne : j.val ≠ D.s1 gnot := by dsimp [j]; split_ifs with h0 <;> dsimp <;> omega
    obtain ⟨x, hx⟩ := hess j; have e1 := heq x; have e2 := heq (Function.update x j (!(x j)))
    rw [CDag.evalK_in D _ hlt] at e1 e2
    have e3 : Function.update x j (!(x j)) ⟨D.s1 gnot, hlt⟩ = x ⟨D.s1 gnot, hlt⟩ :=
      Function.update_of_ne (by intro h'; exact hjne (congrArg Fin.val h').symm) _ _
    rw [e3, e1] at e2; exact hx (by cases f x <;> cases f (Function.update x j (!(x j))) <;> simp_all)
  let m' := D.s1 gnot - n + 1
  have hm'le : m' ≤ gnot.val := by have := D.hs1 gnot; omega
  let M := D.take m' (by omega)
  refine ⟨m', by omega, by omega, M, ?_, ?_⟩
  · unfold notCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj; have := congrArg Fin.val (huniq ⟨j.val, by omega⟩ hj); dsimp at this; omega
  · intro x; dsimp [CDag.eval, M]
    rw [show n + m' - 1 = D.s1 gnot by dsimp [m']; omega, CDag.evalK_take D m' (by omega) x m' le_rfl,
        ← CDag.evalK_ge D x (k₁ := m') (k₂ := gnot.val) (by dsimp [m']; omega) hm'le]; exact heq x

inductive MTreeC (n : ℕ) where
  | const (b : Bool)
  | var (i : Fin n)
  | and (l r : MTreeC n)
  | or (l r : MTreeC n)

def MTreeC.eval {n : ℕ} : MTreeC n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

def MTreeC.vars {n : ℕ} : MTreeC n → Finset (Fin n)
  | .const _ => ∅
  | .var i => {i}
  | .and l r => l.vars ∪ r.vars
  | .or l r => l.vars ∪ r.vars

def MTreeC.ro {n : ℕ} : MTreeC n → Prop
  | .const _ => True
  | .var _ => True
  | .and l r => l.ro ∧ r.ro ∧ Disjoint l.vars r.vars
  | .or l r => l.ro ∧ r.ro ∧ Disjoint l.vars r.vars

theorem MTreeC.eval_congr {n : ℕ} : ∀ (t : MTreeC n) (x y : Fin n → Bool),
    (∀ i ∈ t.vars, x i = y i) → t.eval x = t.eval y
  | .const _, _, _, _ => rfl
  | .var i, x, y, h => h i (by simp [MTreeC.vars])
  | .and l r, x, y, h => by
    simp only [MTreeC.eval]
    rw [MTreeC.eval_congr l x y (fun i hi => h i (by simp [MTreeC.vars, hi])),
        MTreeC.eval_congr r x y (fun i hi => h i (by simp [MTreeC.vars, hi]))]
  | .or l r, x, y, h => by
    simp only [MTreeC.eval]
    rw [MTreeC.eval_congr l x y (fun i hi => h i (by simp [MTreeC.vars, hi])),
        MTreeC.eval_congr r x y (fun i hi => h i (by simp [MTreeC.vars, hi]))]

abbrev IsMinterm {n : ℕ} (f : (Fin n → Bool) → Bool) (p : Fin n → Bool) : Prop :=
  f p = true ∧ ∀ i, p i = true → f (Function.update p i false) = false

abbrev IsMaxterm {n : ℕ} (f : (Fin n → Bool) → Bool) (q : Fin n → Bool) : Prop :=
  f q = false ∧ ∀ i, q i = false → f (Function.update q i true) = true

theorem MTreeC.ro_inter_card {n : ℕ} : ∀ (t : MTreeC n), t.ro →
    ∀ (p q : Fin n → Bool),
      t.eval p = true →
      (∀ i ∈ t.vars, p i = true → t.eval (Function.update p i false) = false) →
      t.eval q = false →
      (∀ i ∈ t.vars, q i = false → t.eval (Function.update q i true) = true) →
      (t.vars.filter fun i => p i = true ∧ q i = false).card = 1
  | .const b, _, _, _, hp, _, hq, _ => by simp only [MTreeC.eval] at hp hq; rw [hp] at hq; cases hq
  | .var i, _, p, q, hp, _, hq, _ => by simp only [MTreeC.eval] at hp hq; simp [MTreeC.vars, Finset.filter_singleton, hp, hq]
  | .and l r, ⟨hl, hr, hdisj⟩, p, q, hp, hpm, hq, hqm => by
    simp only [MTreeC.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hq
    have hpl : ∀ i ∈ l.vars, p i = true → l.eval (Function.update p i false) = false := fun i hi hpi => by
      have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi
      have hrp := MTreeC.eval_congr r (Function.update p i false) p fun j hj =>
        Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_left.1 hdisj hi hj) _ _
      simp only [MTreeC.eval, hrp, hp.2, Bool.and_true] at h0; exact h0
    have hpr : ∀ i ∈ r.vars, p i = true → r.eval (Function.update p i false) = false := fun i hi hpi => by
      have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi
      have hlp := MTreeC.eval_congr l (Function.update p i false) p fun j hj =>
        Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_right.1 hdisj hi hj) _ _
      simp only [MTreeC.eval, hlp, hp.1, Bool.true_and] at h0; exact h0
    rcases hq with hql | hqr
    · have hqr1 : ∀ i ∈ r.vars, q i = true := fun i hi => by
        by_contra hqf; have hqi : q i = false := by cases h : q i <;> simp_all
        have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi
        have hle := MTreeC.eval_congr l (Function.update q i true) q fun j hj =>
          Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_right.1 hdisj hi hj) _ _
        simp [MTreeC.eval, hle, hql] at h0
      have hqlm : ∀ i ∈ l.vars, q i = false → l.eval (Function.update q i true) = true := fun i hi hqi => by
        have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi; simp only [MTreeC.eval, Bool.and_eq_true] at h0; exact h0.1
      have hfilt : ((l.vars ∪ r.vars).filter fun i => p i = true ∧ q i = false) = (l.vars.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
        · rintro ⟨hl' | hr', hp', hq'⟩
          · exact ⟨hl', hp', hq'⟩
          · have := hqr1 i hr'; rw [hq'] at this; cases this
        · rintro ⟨hl', hp', hq'⟩; exact ⟨Or.inl hl', hp', hq'⟩
      dsimp only [MTreeC.vars]; rw [hfilt]; exact MTreeC.ro_inter_card l hl p q hp.1 hpl hql hqlm
    · have hql1 : ∀ i ∈ l.vars, q i = true := fun i hi => by
        by_contra hqf; have hqi : q i = false := by cases h : q i <;> simp_all
        have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi
        have hre := MTreeC.eval_congr r (Function.update q i true) q fun j hj =>
          Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_left.1 hdisj hi hj) _ _
        simp [MTreeC.eval, hre, hqr] at h0
      have hqrm : ∀ i ∈ r.vars, q i = false → r.eval (Function.update q i true) = true := fun i hi hqi => by
        have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi; simp only [MTreeC.eval, Bool.and_eq_true] at h0; exact h0.2
      have hfilt : ((l.vars ∪ r.vars).filter fun i => p i = true ∧ q i = false) = (r.vars.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
        · rintro ⟨hl' | hr', hp', hq'⟩
          · have := hql1 i hl'; rw [hq'] at this; cases this
          · exact ⟨hr', hp', hq'⟩
        · rintro ⟨hr', hp', hq'⟩; exact ⟨Or.inr hr', hp', hq'⟩
      dsimp only [MTreeC.vars]; rw [hfilt]; exact MTreeC.ro_inter_card r hr p q hp.2 hpr hqr hqrm
  | .or l r, ⟨hl, hr, hdisj⟩, p, q, hp, hpm, hq, hqm => by
    simp only [MTreeC.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hq
    have hql : ∀ i ∈ l.vars, q i = false → l.eval (Function.update q i true) = true := fun i hi hqi => by
      have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi
      have hrq := MTreeC.eval_congr r (Function.update q i true) q fun j hj =>
        Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_left.1 hdisj hi hj) _ _
      simp only [MTreeC.eval, hrq, hq.2, Bool.or_false] at h0; exact h0
    have hqr : ∀ i ∈ r.vars, q i = false → r.eval (Function.update q i true) = true := fun i hi hqi => by
      have h0 := hqm i (by simp [MTreeC.vars, hi]) hqi
      have hlq := MTreeC.eval_congr l (Function.update q i true) q fun j hj =>
        Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_right.1 hdisj hi hj) _ _
      simp only [MTreeC.eval, hlq, hq.1, Bool.false_or] at h0; exact h0
    rcases hp with hpl | hpr
    · have hpr0 : ∀ i ∈ r.vars, p i = false := fun i hi => by
        by_contra hpt; have hpi : p i = true := by cases h : p i <;> simp_all
        have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi
        have hle := MTreeC.eval_congr l (Function.update p i false) p fun j hj =>
          Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_right.1 hdisj hi hj) _ _
        simp [MTreeC.eval, hle, hpl] at h0
      have hplm : ∀ i ∈ l.vars, p i = true → l.eval (Function.update p i false) = false := fun i hi hpi => by
        have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi; simp only [MTreeC.eval, Bool.or_eq_false_iff] at h0; exact h0.1
      have hfilt : ((l.vars ∪ r.vars).filter fun i => p i = true ∧ q i = false) = (l.vars.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
        · rintro ⟨hl' | hr', hp', hq'⟩
          · exact ⟨hl', hp', hq'⟩
          · have := hpr0 i hr'; rw [hp'] at this; cases this
        · rintro ⟨hl', hp', hq'⟩; exact ⟨Or.inl hl', hp', hq'⟩
      dsimp only [MTreeC.vars]; rw [hfilt]; exact MTreeC.ro_inter_card l hl p q hpl hplm hq.1 hql
    · have hpl0 : ∀ i ∈ l.vars, p i = false := fun i hi => by
        by_contra hpt; have hpi : p i = true := by cases h : p i <;> simp_all
        have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi
        have hre := MTreeC.eval_congr r (Function.update p i false) p fun j hj =>
          Function.update_of_ne (fun he => by subst he; exact Finset.disjoint_left.1 hdisj hi hj) _ _
        simp [MTreeC.eval, hre, hpr] at h0
      have hprm : ∀ i ∈ r.vars, p i = true → r.eval (Function.update p i false) = false := fun i hi hpi => by
        have h0 := hpm i (by simp [MTreeC.vars, hi]) hpi; simp only [MTreeC.eval, Bool.or_eq_false_iff] at h0; exact h0.2
      have hfilt : ((l.vars ∪ r.vars).filter fun i => p i = true ∧ q i = false) = (r.vars.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
        · rintro ⟨hl' | hr', hp', hq'⟩
          · have := hpl0 i hl'; rw [hp'] at this; cases this
          · exact ⟨hr', hp', hq'⟩
        · rintro ⟨hr', hp', hq'⟩; exact ⟨Or.inr hr', hp', hq'⟩
      dsimp only [MTreeC.vars]; rw [hfilt]; exact MTreeC.ro_inter_card r hr p q hpr hprm hq.2 hqr

theorem MTreeC.no_ro_obs_on {n : ℕ} {g : (Fin n → Bool) → Bool} (T : MTreeC n) (hro : T.ro)
    (hT : ∀ x, T.eval x = g x) (S : Finset (Fin n)) (hsub : T.vars ⊆ S)
    (p q : Fin n → Bool)
    (hp : g p = true ∧ ∀ i ∈ S, p i = true → g (Function.update p i false) = false)
    (hq : g q = false ∧ ∀ i ∈ S, q i = false → g (Function.update q i true) = true)
    (hcard : 2 ≤ (S.filter fun i => p i = true ∧ q i = false).card) : False := by
  have h1 := MTreeC.ro_inter_card T hro p q
    (by rw [hT]; exact hp.1) (fun i hi hpi => by rw [hT]; exact hp.2 i (hsub hi) hpi)
    (by rw [hT]; exact hq.1) (fun i hi hqi => by rw [hT]; exact hq.2 i (hsub hi) hqi)
  have hfilt : (S.filter fun i => p i = true ∧ q i = false) ⊆ (T.vars.filter fun i => p i = true ∧ q i = false) := by
    intro i hi; simp only [Finset.mem_filter] at hi ⊢
    refine ⟨?_, hi.2⟩
    by_contra hni
    have he := MTreeC.eval_congr T p (Function.update p i false) fun j hj =>
      (Function.update_of_ne (fun h => by subst h; exact hni hj) _ _).symm
    rw [hT, hT, hp.1, hp.2 i hi.1 hi.2.1] at he; cases he
  have := Finset.card_le_card hfilt; omega

inductive NTree (n : ℕ) where
  | var (i : Fin n)
  | and (l r : NTree n)
  | or (l r : NTree n)
  | not (t : NTree n)

def NTree.eval {n : ℕ} : NTree n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x
  | .not t, x => !(t.eval x)

def NTree.vars {n : ℕ} : NTree n → Finset (Fin n)
  | .var i => {i}
  | .and l r => l.vars ∪ r.vars
  | .or l r => l.vars ∪ r.vars
  | .not t => t.vars

def NTree.ro {n : ℕ} : NTree n → Prop
  | .var _ => True
  | .and l r => l.ro ∧ r.ro ∧ Disjoint l.vars r.vars
  | .or l r => l.ro ∧ r.ro ∧ Disjoint l.vars r.vars
  | .not t => t.ro

def NTree.pol {n : ℕ} : NTree n → Fin n → Bool
  | .var _, _ => false
  | .and l r, i => if i ∈ l.vars then l.pol i else r.pol i
  | .or l r, i => if i ∈ l.vars then l.pol i else r.pol i
  | .not t, i => !(t.pol i)

theorem NTree.eval_congr {n : ℕ} : ∀ (t : NTree n) (x y : Fin n → Bool),
    (∀ i ∈ t.vars, x i = y i) → t.eval x = t.eval y
  | .var i, x, y, h => h i (by simp [NTree.vars])
  | .and l r, x, y, h => by
    simp only [NTree.eval]; rw [NTree.eval_congr l x y (fun i hi => h i (by simp [NTree.vars, hi])),
      NTree.eval_congr r x y (fun i hi => h i (by simp [NTree.vars, hi]))]
  | .or l r, x, y, h => by
    simp only [NTree.eval]; rw [NTree.eval_congr l x y (fun i hi => h i (by simp [NTree.vars, hi])),
      NTree.eval_congr r x y (fun i hi => h i (by simp [NTree.vars, hi]))]
  | .not t, x, y, h => by simp only [NTree.eval]; rw [NTree.eval_congr t x y h]

theorem NTree.ro_pol_mono {n : ℕ} : ∀ (t : NTree n), t.ro → ∀ i ∈ t.vars,
    (t.pol i = false → ∀ x, t.eval (Function.update x i false) ≤ t.eval (Function.update x i true)) ∧
    (t.pol i = true → ∀ x, t.eval (Function.update x i true) ≤ t.eval (Function.update x i false))
  | .var j, _, i, hi => by
    have hij : i = j := Finset.mem_singleton.1 hi; subst hij
    exact ⟨fun _ x => by simp [NTree.eval], fun h => by simp [NTree.pol] at h⟩
  | .not t, ht, i, hi => by
    obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono t ht i hi
    constructor
    · intro hp x; simp only [NTree.pol, Bool.not_eq_false'] at hp
      have h := ih1 hp x; simp only [NTree.eval]
      cases h1 : t.eval (Function.update x i false) <;> cases h2 : t.eval (Function.update x i true) <;> simp_all
    · intro hp x; simp only [NTree.pol, Bool.not_eq_true'] at hp
      have h := ih0 hp x; simp only [NTree.eval]
      cases h1 : t.eval (Function.update x i false) <;> cases h2 : t.eval (Function.update x i true) <;> simp_all
  | .and l r, ⟨hl, hr, hdisj⟩, i, hi => by
    rcases Finset.mem_union.1 hi with hil | hir
    · have hnr : i ∉ r.vars := Finset.disjoint_left.1 hdisj hil
      obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono l hl i hil
      have hr_eq : ∀ x, r.eval (Function.update x i false) = r.eval (Function.update x i true) := fun x =>
        NTree.eval_congr r _ _ fun j hj => by
          have hne : j ≠ i := fun h => by subst h; exact hnr hj
          simp [Function.update_of_ne hne]
      constructor
      · intro hp x; simp only [NTree.pol, hil, ite_true] at hp
        simp only [NTree.eval, hr_eq x]; exact bool_and_le_and (ih0 hp x) le_rfl
      · intro hp x; simp only [NTree.pol, hil, ite_true] at hp
        simp only [NTree.eval, hr_eq x]; exact bool_and_le_and (ih1 hp x) le_rfl
    · have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hir
      obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono r hr i hir
      have hl_eq : ∀ x, l.eval (Function.update x i false) = l.eval (Function.update x i true) := fun x =>
        NTree.eval_congr l _ _ fun j hj => by
          have hne : j ≠ i := fun h => by subst h; exact hnl hj
          simp [Function.update_of_ne hne]
      constructor
      · intro hp x; simp only [NTree.pol, hnl, ite_false] at hp
        simp only [NTree.eval, hl_eq x]; exact bool_and_le_and le_rfl (ih0 hp x)
      · intro hp x; simp only [NTree.pol, hnl, ite_false] at hp
        simp only [NTree.eval, hl_eq x]; exact bool_and_le_and le_rfl (ih1 hp x)
  | .or l r, ⟨hl, hr, hdisj⟩, i, hi => by
    rcases Finset.mem_union.1 hi with hil | hir
    · have hnr : i ∉ r.vars := Finset.disjoint_left.1 hdisj hil
      obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono l hl i hil
      have hr_eq : ∀ x, r.eval (Function.update x i false) = r.eval (Function.update x i true) := fun x =>
        NTree.eval_congr r _ _ fun j hj => by
          have hne : j ≠ i := fun h => by subst h; exact hnr hj
          simp [Function.update_of_ne hne]
      constructor
      · intro hp x; simp only [NTree.pol, hil, ite_true] at hp
        simp only [NTree.eval, hr_eq x]; exact bool_or_le_or (ih0 hp x) le_rfl
      · intro hp x; simp only [NTree.pol, hil, ite_true] at hp
        simp only [NTree.eval, hr_eq x]; exact bool_or_le_or (ih1 hp x) le_rfl
    · have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hir
      obtain ⟨ih0, ih1⟩ := NTree.ro_pol_mono r hr i hir
      have hl_eq : ∀ x, l.eval (Function.update x i false) = l.eval (Function.update x i true) := fun x =>
        NTree.eval_congr l _ _ fun j hj => by
          have hne : j ≠ i := fun h => by subst h; exact hnl hj
          simp [Function.update_of_ne hne]
      constructor
      · intro hp x; simp only [NTree.pol, hnl, ite_false] at hp
        simp only [NTree.eval, hl_eq x]; exact bool_or_le_or le_rfl (ih0 hp x)
      · intro hp x; simp only [NTree.pol, hnl, ite_false] at hp
        simp only [NTree.eval, hl_eq x]; exact bool_or_le_or le_rfl (ih1 hp x)

theorem NTree.ro_to_mtree {n : ℕ} : ∀ (t : NTree n), t.ro →
    ((∀ i ∈ t.vars, t.pol i = false) → ∃ m : MTreeC n, m.ro ∧ m.vars = t.vars ∧ ∀ x, m.eval x = t.eval x) ∧
    ((∀ i ∈ t.vars, t.pol i = true) → ∃ m : MTreeC n, m.ro ∧ m.vars = t.vars ∧ ∀ x, m.eval x = !(t.eval x))
  | .var i, _ => ⟨fun _ => ⟨.var i, trivial, rfl, fun _ => rfl⟩,
      fun h => by have := h i (by simp [NTree.vars]); simp [NTree.pol] at this⟩
  | .not t, ht => by
    obtain ⟨ih0, ih1⟩ := NTree.ro_to_mtree t ht
    constructor
    · intro h
      obtain ⟨m, hm1, hm2, hm3⟩ := ih1 fun i hi => by have := h i hi; simp [NTree.pol] at this; exact this
      exact ⟨m, hm1, hm2, fun x => hm3 x⟩
    · intro h
      obtain ⟨m, hm1, hm2, hm3⟩ := ih0 fun i hi => by have := h i hi; simp [NTree.pol] at this; exact this
      exact ⟨m, hm1, hm2, fun x => by simp [NTree.eval, hm3 x]⟩
  | .and l r, ⟨hl, hr, hdisj⟩ => by
    obtain ⟨l0, l1⟩ := NTree.ro_to_mtree l hl
    obtain ⟨r0, r1⟩ := NTree.ro_to_mtree r hr
    constructor
    · intro h
      obtain ⟨ml, hml1, hml2, hml3⟩ := l0 fun i hi => by have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hi] using this
      obtain ⟨mr, hmr1, hmr2, hmr3⟩ := r0 fun i hi => by
        have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hi
        have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hnl] using this
      exact ⟨.and ml mr, ⟨hml1, hmr1, by rw [hml2, hmr2]; exact hdisj⟩, by simp [MTreeC.vars, NTree.vars, hml2, hmr2],
        fun x => by simp [MTreeC.eval, NTree.eval, hml3, hmr3]⟩
    · intro h
      obtain ⟨ml, hml1, hml2, hml3⟩ := l1 fun i hi => by have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hi] using this
      obtain ⟨mr, hmr1, hmr2, hmr3⟩ := r1 fun i hi => by
        have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hi
        have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hnl] using this
      exact ⟨.or ml mr, ⟨hml1, hmr1, by rw [hml2, hmr2]; exact hdisj⟩, by simp [MTreeC.vars, NTree.vars, hml2, hmr2],
        fun x => by simp [MTreeC.eval, NTree.eval, hml3, hmr3, Bool.not_and]⟩
  | .or l r, ⟨hl, hr, hdisj⟩ => by
    obtain ⟨l0, l1⟩ := NTree.ro_to_mtree l hl
    obtain ⟨r0, r1⟩ := NTree.ro_to_mtree r hr
    constructor
    · intro h
      obtain ⟨ml, hml1, hml2, hml3⟩ := l0 fun i hi => by have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hi] using this
      obtain ⟨mr, hmr1, hmr2, hmr3⟩ := r0 fun i hi => by
        have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hi
        have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hnl] using this
      exact ⟨.or ml mr, ⟨hml1, hmr1, by rw [hml2, hmr2]; exact hdisj⟩, by simp [MTreeC.vars, NTree.vars, hml2, hmr2],
        fun x => by simp [MTreeC.eval, NTree.eval, hml3, hmr3]⟩
    · intro h
      obtain ⟨ml, hml1, hml2, hml3⟩ := l1 fun i hi => by have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hi] using this
      obtain ⟨mr, hmr1, hmr2, hmr3⟩ := r1 fun i hi => by
        have hnl : i ∉ l.vars := Finset.disjoint_right.1 hdisj hi
        have := h i (by simp [NTree.vars, hi]); simpa [NTree.pol, hnl] using this
      exact ⟨.and ml mr, ⟨hml1, hmr1, by rw [hml2, hmr2]; exact hdisj⟩, by simp [MTreeC.vars, NTree.vars, hml2, hmr2],
        fun x => by simp [MTreeC.eval, NTree.eval, hml3, hmr3, Bool.not_or]⟩

def toNTreeK {n m : ℕ} (D : CDag n m) (hn : 0 < n) : ℕ → (ℕ → NTree n)
  | 0 => fun w => if h : w < n then .var ⟨w, h⟩ else .var ⟨0, hn⟩
  | k + 1 =>
    let prev := toNTreeK D hn k
    if hk : k < m then
      let j : Fin m := ⟨k, hk⟩
      let t := if D.op j = 0 then .and (prev (D.s1 j)) (prev (D.s2 j))
               else if D.op j = 1 then .or (prev (D.s1 j)) (prev (D.s2 j))
               else .not (prev (D.s1 j))
      fun w => if w = n + k then t else prev w
    else prev

theorem toNTreeK_eval {n m : ℕ} (D : CDag n m) (hn : 0 < n) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w < n + k, (toNTreeK D hn k w).eval x = D.evalK x k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toNTreeK, CDag.evalK, NTree.eval, hw']
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [toNTreeK, CDag.evalK, hkm, dite_true]
    split_ifs with hwk h0 h1
    · simp only [NTree.eval, gateApply, h0, ite_true]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · simp only [NTree.eval, gateApply, h0, ite_false]; simp only [h1, ite_true]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · simp only [NTree.eval, gateApply, h0, h1, ite_false]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩)]
    · exact ih (by omega) w (by omega)

def Unread {n m : ℕ} (D : CDag n m) (k w : ℕ) : Prop :=
  w < n + k ∧ ∀ j : Fin m, j.val < k → D.s1 j ≠ w ∧ D.s2 j ≠ w

theorem fanout_le1_uniq {n m : ℕ} (D : CDag n m) {w : ℕ} (hfo : fanout D w ≤ 1)
    {j₁ j₂ : Fin m} (h₁ : D.s1 j₁ = w ∨ (D.op j₁ ≠ 2 ∧ D.s2 j₁ = w))
    (h₂ : D.s1 j₂ = w ∨ (D.op j₂ ≠ 2 ∧ D.s2 j₂ = w)) : j₁ = j₂ := by
  by_contra hne
  have hm1 : (j₁ ∈ Finset.univ.filter fun j : Fin m => D.s1 j = w) ∨
      (j₁ ∈ Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w) := by
    rcases h₁ with h₁ | ⟨ho, h₁⟩
    · exact Or.inl (by simp [h₁])
    · exact Or.inr (by simp [ho, h₁])
  have hm2 : (j₂ ∈ Finset.univ.filter fun j : Fin m => D.s1 j = w) ∨
      (j₂ ∈ Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w) := by
    rcases h₂ with h₂ | ⟨ho, h₂⟩
    · exact Or.inl (by simp [h₂])
    · exact Or.inr (by simp [ho, h₂])
  unfold fanout at hfo
  rcases hm1 with a1 | a1 <;> rcases hm2 with a2 | a2
  · have := Finset.one_lt_card.2 ⟨j₁, a1, j₂, a2, hne⟩; omega
  · have := Finset.card_pos.2 ⟨j₁, a1⟩; have := Finset.card_pos.2 ⟨j₂, a2⟩; omega
  · have := Finset.card_pos.2 ⟨j₂, a2⟩; have := Finset.card_pos.2 ⟨j₁, a1⟩; omega
  · have := Finset.one_lt_card.2 ⟨j₁, a1, j₂, a2, hne⟩; omega

theorem toNTreeK_ro_inv {n m : ℕ} (D : CDag n m) (hn : 0 < n)
    (hfo : ∀ w < n + m - 1, fanout D w ≤ 1) :
    ∀ k ≤ m, (∀ w < n + k, (toNTreeK D hn k w).ro) ∧
      (∀ a b, Unread D k a → Unread D k b → a ≠ b → Disjoint (toNTreeK D hn k a).vars (toNTreeK D hn k b).vars) := by
  have hread_imp : ∀ (j : Fin m) (w : ℕ), (D.s1 j = w ∨ D.s2 j = w) → (D.s1 j = w ∨ (D.op j ≠ 2 ∧ D.s2 j = w)) := by
    intro j w h; rcases h with h | h
    · exact Or.inl h
    · rcases D.hord j with ⟨_, heq⟩ | ⟨hop, _⟩
      · exact Or.inl (heq.trans h)
      · exact Or.inr ⟨hop, h⟩
  intro k; induction k with
  | zero =>
    intro _; refine ⟨fun w hw => ?_, ?_⟩
    · have hw' : w < n := by omega
      simp [toNTreeK, hw', NTree.ro]
    · intro a b ha hb hne
      have ha' : a < n := by have := ha.1; omega
      have hb' : b < n := by have := hb.1; omega
      simp only [toNTreeK, ha', hb', dite_true, NTree.vars, Finset.disjoint_singleton]
      intro he; exact hne (congrArg Fin.val he)
  | succ k ih =>
    intro hk; obtain ⟨ih_ro, ih_disj⟩ := ih (by omega); have hkm : k < m := by omega
    let j : Fin m := ⟨k, hkm⟩
    have hs1_unr : Unread D k (D.s1 j) := ⟨D.hs1 j, fun g hg => by
      have hne : g ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
      exact ⟨fun h => hne (fanout_le1_uniq D (hfo _ (by have := D.hs1 j; omega)) (Or.inl h) (Or.inl rfl)),
             fun h => hne (fanout_le1_uniq D (hfo _ (by have := D.hs1 j; omega)) (hread_imp g _ (Or.inr h)) (Or.inl rfl))⟩⟩
    have hs2_unr : D.op j ≠ 2 → Unread D k (D.s2 j) := fun hop => ⟨D.hs2 j, fun g hg => by
      have hne : g ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
      exact ⟨fun h => hne (fanout_le1_uniq D (hfo _ (by have := D.hs2 j; omega)) (Or.inl h) (Or.inr ⟨hop, rfl⟩)),
             fun h => hne (fanout_le1_uniq D (hfo _ (by have := D.hs2 j; omega)) (hread_imp g _ (Or.inr h)) (Or.inr ⟨hop, rfl⟩))⟩⟩
    have to_prev : ∀ u, Unread D (k + 1) u → u ≠ n + k → Unread D k u ∧ u ≠ D.s1 j ∧ u ≠ D.s2 j := fun u hu hune => by
      have hlt : u < n + k := by have := hu.1; omega
      have hnotj := hu.2 j (by dsimp [j]; omega)
      exact ⟨⟨hlt, fun g hg => hu.2 g (by omega)⟩, Ne.symm hnotj.1, Ne.symm hnotj.2⟩
    have hvars_sub : (toNTreeK D hn (k + 1) (n + k)).vars ⊆
        (toNTreeK D hn k (D.s1 j)).vars ∪ (if D.op j = 2 then ∅ else (toNTreeK D hn k (D.s2 j)).vars) := by
      simp only [toNTreeK, hkm, dite_true, ite_true]
      by_cases h2 : D.op j = 2
      · have h0 : D.op j ≠ 0 := by rw [h2]; decide
        have h1 : D.op j ≠ 1 := by rw [h2]; decide
        simp [j, h2, NTree.vars]
      · simp only [h2, ite_false]
        by_cases h0 : D.op j = 0
        · simp [j, h0, NTree.vars]
        · have h1 : D.op j = 1 := fin3_eq_one h0 h2
          simp [j, h1, NTree.vars]
    constructor
    · intro w hw; by_cases hwk : w = n + k
      · subst hwk; simp only [toNTreeK, hkm, dite_true, ite_true]
        split_ifs with h0 h1
        · have hop : D.op j ≠ 2 := by intro h2; rw [h0] at h2; cases h2
          have h12 : D.s1 j ≠ D.s2 j := by
            rcases D.hord j with ⟨h2, _⟩ | ⟨_, hlt⟩
            · exact absurd h2 hop
            · omega
          exact ⟨ih_ro _ (D.hs1 j), ih_ro _ (D.hs2 j), ih_disj _ _ hs1_unr (hs2_unr hop) h12⟩
        · have hop : D.op j ≠ 2 := by intro h2; rw [h1] at h2; cases h2
          have h12 : D.s1 j ≠ D.s2 j := by
            rcases D.hord j with ⟨h2, _⟩ | ⟨_, hlt⟩
            · exact absurd h2 hop
            · omega
          exact ⟨ih_ro _ (D.hs1 j), ih_ro _ (D.hs2 j), ih_disj _ _ hs1_unr (hs2_unr hop) h12⟩
        · exact ih_ro _ (D.hs1 j)
      · simp only [toNTreeK, hkm, dite_true, hwk, ite_false]; exact ih_ro w (by omega)
    · intro a b ha hb hne
      have hdisj_new : ∀ u, Unread D (k + 1) u → u ≠ n + k → Disjoint (toNTreeK D hn (k + 1) (n + k)).vars (toNTreeK D hn k u).vars := by
        intro u hu hune
        obtain ⟨hu0, hu1, hu2⟩ := to_prev u hu hune
        apply Finset.disjoint_of_subset_left hvars_sub
        apply Finset.disjoint_union_left.2
        refine ⟨ih_disj _ _ hs1_unr hu0 (Ne.symm hu1), ?_⟩
        split_ifs with h2
        · exact Finset.disjoint_empty_left _
        · exact ih_disj _ _ (hs2_unr h2) hu0 (Ne.symm hu2)
      by_cases hak : a = n + k
      · subst hak; have hbk : b ≠ n + k := Ne.symm hne
        have hbeq : toNTreeK D hn (k + 1) b = toNTreeK D hn k b := by simp [toNTreeK, hkm, hbk]
        rw [hbeq]; exact hdisj_new b hb hbk
      · by_cases hbk : b = n + k
        · subst hbk
          have haeq : toNTreeK D hn (k + 1) a = toNTreeK D hn k a := by simp [toNTreeK, hkm, hak]
          rw [haeq]; exact (hdisj_new a ha hak).symm
        · obtain ⟨ha0, _, _⟩ := to_prev a ha hak
          obtain ⟨hb0, _, _⟩ := to_prev b hb hbk
          simp only [toNTreeK, hkm, dite_true, hak, hbk, ite_false]
          exact ih_disj a b ha0 hb0 hne

theorem no_ro_cdag_mono {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hn : 0 < n) (hm : 1 ≤ m) (hD : ∀ x, D.eval x = f x)
    (hfo : ∀ w < n + m - 1, fanout D w ≤ 1)
    (hmono : IsMono f) (hess : ∀ i : Fin n, Ess f i)
    (p q : Fin n → Bool) (hp : IsMinterm f p) (hq : IsMaxterm f q)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card) : False := by
  let T := toNTreeK D hn m (n + m - 1)
  have hTev : ∀ x, T.eval x = f x := fun x => (toNTreeK_eval D hn x m le_rfl (n + m - 1) (by omega)).trans (hD x)
  have hTro : T.ro := (toNTreeK_ro_inv D hn hfo m le_rfl).1 (n + m - 1) (by omega)
  have hvars : T.vars = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]; by_contra hni
    obtain ⟨x, hx⟩ := hess i
    have he := NTree.eval_congr T x (Function.update x i (!(x i))) fun j hj =>
      (Function.update_of_ne (fun h => by subst h; exact hni hj) _ _).symm
    rw [hTev, hTev] at he; exact hx he
  have hpol : ∀ i ∈ T.vars, T.pol i = false := fun i hi => by
    cases hpi : T.pol i
    · rfl
    · exfalso; obtain ⟨x, hx⟩ := hess i
      have h1 := (NTree.ro_pol_mono T hTro i hi).2 hpi x
      rw [hTev, hTev] at h1
      have h2 := hmono x i
      have heq : f (Function.update x i false) = f (Function.update x i true) := le_antisymm h2 h1
      cases hxi : x i
      · have : Function.update x i false = x := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update_of_ne hji]
        rw [hxi] at hx; rw [this] at heq; exact hx heq
      · have : Function.update x i true = x := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update_of_ne hji]
        rw [hxi] at hx; rw [this] at heq; exact hx heq.symm
  obtain ⟨M, hMro, _, hMev⟩ := (NTree.ro_to_mtree T hTro).1 hpol
  exact MTreeC.no_ro_obs_on M hMro (fun x => (hMev x).trans (hTev x)) Finset.univ (Finset.subset_univ _) p q
    ⟨hp.1, fun i _ => hp.2 i⟩ ⟨hq.1, fun i _ => hq.2 i⟩ hcard

theorem no_ro_cdag_anti {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (D : CDag n m) (hn : 0 < n) (hm : 1 ≤ m) (hD : ∀ x, D.eval x = f x)
    (hfo : ∀ w < n + m - 1, fanout D w ≤ 1)
    (hanti : IsAnti f) (hess : ∀ i : Fin n, Ess f i)
    (p q : Fin n → Bool) (hp : IsMinterm (fun x => !(f x)) p) (hq : IsMaxterm (fun x => !(f x)) q)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card) : False := by
  let T := toNTreeK D hn m (n + m - 1)
  have hTev : ∀ x, T.eval x = f x := fun x => (toNTreeK_eval D hn x m le_rfl (n + m - 1) (by omega)).trans (hD x)
  have hTro : T.ro := (toNTreeK_ro_inv D hn hfo m le_rfl).1 (n + m - 1) (by omega)
  have hvars : T.vars = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]; by_contra hni
    obtain ⟨x, hx⟩ := hess i
    have he := NTree.eval_congr T x (Function.update x i (!(x i))) fun j hj =>
      (Function.update_of_ne (fun h => by subst h; exact hni hj) _ _).symm
    rw [hTev, hTev] at he; exact hx he
  have hpol : ∀ i ∈ T.vars, T.pol i = true := fun i hi => by
    cases hpi : T.pol i
    · exfalso; obtain ⟨x, hx⟩ := hess i
      have h1 := (NTree.ro_pol_mono T hTro i hi).1 hpi x
      rw [hTev, hTev] at h1
      have h2 := hanti x i
      have heq : f (Function.update x i false) = f (Function.update x i true) := le_antisymm h1 h2
      cases hxi : x i
      · have : Function.update x i false = x := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update_of_ne hji]
        rw [hxi] at hx; rw [this] at heq; exact hx heq
      · have : Function.update x i true = x := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update_of_ne hji]
        rw [hxi] at hx; rw [this] at heq; exact hx heq.symm
    · rfl
  obtain ⟨M, hMro, _, hMev⟩ := (NTree.ro_to_mtree T hTro).2 hpol
  exact MTreeC.no_ro_obs_on M hMro (fun x => (hMev x).trans (by rw [hTev])) Finset.univ (Finset.subset_univ _) p q
    ⟨hp.1, fun i _ => hp.2 i⟩ ⟨hq.1, fun i _ => hq.2 i⟩ hcard

theorem fanout_le1_of_sum_eq {n m : ℕ} (D : CDag n m)
    (hpos : ∀ w < n + m - 1, 1 ≤ fanout D w)
    (hsum : (Finset.range (n + m - 1)).sum (fanout D) = n + m - 1) :
    ∀ w < n + m - 1, fanout D w ≤ 1 := by
  intro w hw; by_contra hgt
  have hsplit : (Finset.range (n + m - 1)).sum (fanout D) = fanout D w + ((Finset.range (n + m - 1)).erase w).sum (fanout D) := (Finset.add_sum_erase _ _ (Finset.mem_range.2 hw)).symm
  have hrest : ((Finset.range (n + m - 1)).erase w).card ≤ ((Finset.range (n + m - 1)).erase w).sum (fanout D) := by
    calc ((Finset.range (n + m - 1)).erase w).card = ((Finset.range (n + m - 1)).erase w).sum (fun _ => 1) := by simp
      _ ≤ ((Finset.range (n + m - 1)).erase w).sum (fanout D) :=
        Finset.sum_le_sum fun u hu => hpos u (Finset.mem_range.1 (Finset.mem_of_mem_erase hu))
  have hcard_e : ((Finset.range (n + m - 1)).erase w).card = n + m - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hw), Finset.card_range]; omega
  omega

theorem reduce_mono_n_to_fo2 {n : ℕ} (f : (Fin n → Bool) → Bool) (hn : 2 ≤ n)
    (hmono : IsMono f) (hess : ∀ i : Fin n, Ess f i)
    (p q : Fin n → Bool) (hp : IsMinterm f p) (hq : IsMaxterm f q)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card)
    (ht : HasCircuitSize n f n) :
    ∃ M : CDag n n, notCount M = 0 ∧ (∀ w < 2 * n - 1, 1 ≤ fanout M w) ∧
      (∀ x, M.eval x = f x) ∧ (∀ m' < n, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = f x) := by
  obtain ⟨m, hm_le, hm1, D, hD, hmin⟩ := exists_min_cdag hn hess (hasClean_of_hasCircuitSize hess hn ht)
  have hpos := fanout_pos_of_min D hm1 hD hmin hess
  have hsum := sum_fanout D hm1
  have hge : n + m - 1 ≤ (Finset.range (n + m - 1)).sum (fanout D) := by
    calc n + m - 1 = (Finset.range (n + m - 1)).sum (fun _ => 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun w hw => hpos w (Finset.mem_range.1 hw)
  by_cases heq_sum : (Finset.range (n + m - 1)).sum (fanout D) = n + m - 1
  · exact False.elim (no_ro_cdag_mono D (by omega) hm1 hD (fanout_le1_of_sum_eq D hpos heq_sum) hmono hess p q hp hq hcard)
  · have hmn : m = n := by omega
    have hu0 : notCount D = 0 := by omega
    subst hmn
    refine ⟨D, hu0, ?_, hD, fun m' hm' M' _ hM' => hmin m' hm' M' hM'⟩
    intro w hw; exact hpos w (by omega)

theorem reduce_anti_n1_to_fo2 {n : ℕ} (f : (Fin n → Bool) → Bool) (hn : 2 ≤ n)
    (hanti : IsAnti f) (hess : ∀ i : Fin n, Ess f i)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = false)
    (p q : Fin n → Bool)
    (hp : IsMinterm (fun x => !(f x)) p) (hq : IsMaxterm (fun x => !(f x)) q)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card)
    (ht : HasCircuitSize n f (n + 1)) :
    ∃ M : CDag n n, notCount M = 0 ∧ (∀ w < 2 * n - 1, 1 ≤ fanout M w) ∧
      (∀ x, M.eval x = !(f x)) ∧ (∀ m' < n, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = !(f x)) := by
  obtain ⟨m, hm_le, hm1, D, hD, hmin⟩ := exists_min_cdag hn hess (hasClean_of_hasCircuitSize hess hn ht)
  have hpos := fanout_pos_of_min D hm1 hD hmin hess
  have hsum := sum_fanout D hm1
  have hge : n + m - 1 ≤ (Finset.range (n + m - 1)).sum (fanout D) := by
    calc n + m - 1 = (Finset.range (n + m - 1)).sum (fun _ => 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun w hw => hpos w (Finset.mem_range.1 hw)
  have hu1 := notCount_pos_of_f0_true D hm1 hD hf0
  by_cases heq_sum : (Finset.range (n + m - 1)).sum (fanout D) = n + m - 1
  · exact False.elim (no_ro_cdag_anti D (by omega) hm1 hD (fanout_le1_of_sum_eq D hpos heq_sum) hanti hess p q hp hq hcard)
  · have hu_eq : notCount D = 1 := by omega
    obtain ⟨m', hm'le, hm'1, M, hMno, hMev⟩ := one_not_top D hm1 hn hD hess hf0 hf1 hu_eq
    have hess_not : ∀ i : Fin n, Ess (fun x => !(f x)) i := fun i => by
      obtain ⟨x, hx⟩ := hess i
      exact ⟨x, fun he => hx (by cases f x <;> cases f (Function.update x i (!(x i))) <;> simp_all)⟩
    have hmono_not : IsMono (fun x => !(f x)) := fun x i => by
      have := hanti x i; cases h1 : f (Function.update x i false) <;> cases h2 : f (Function.update x i true) <;> simp_all
    obtain ⟨m₂, hm₂_le, hm₂1, M₂, hM₂no, hM₂ev, hminM⟩ :=
      exists_min_mono_cdag hn hess_not ⟨m', by omega, hm'1, M, hMno, hMev⟩
    have hpos2 := fanout_pos_of_mono_min M₂ hm₂1 hM₂no hM₂ev hminM hess_not
    have hsum2 := sum_fanout M₂ hm₂1
    have hge2 : n + m₂ - 1 ≤ (Finset.range (n + m₂ - 1)).sum (fanout M₂) := by
      calc n + m₂ - 1 = (Finset.range (n + m₂ - 1)).sum (fun _ => 1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun w hw => hpos2 w (Finset.mem_range.1 hw)
    by_cases heq2 : (Finset.range (n + m₂ - 1)).sum (fanout M₂) = n + m₂ - 1
    · exact False.elim (no_ro_cdag_mono M₂ (by omega) hm₂1 hM₂ev (fanout_le1_of_sum_eq M₂ hpos2 heq2) hmono_not hess_not p q hp hq hcard)
    · have hm₂n : m₂ = n := by omega
      subst hm₂n
      refine ⟨M₂, hM₂no, fun w hw => hpos2 w (by omega), hM₂ev, hminM⟩

theorem fo2_unique {n : ℕ} (M : CDag n n) (hn : 1 ≤ n) (hno : notCount M = 0)
    (hpos : ∀ w < 2 * n - 1, 1 ≤ fanout M w) :
    ∃ wstar < 2 * n - 1, fanout M wstar = 2 ∧ ∀ w < 2 * n - 1, w ≠ wstar → fanout M w = 1 := by
  have hsum : (Finset.range (2 * n - 1)).sum (fanout M) = 2 * n := by
    have := sum_fanout M hn; rw [show n + n - 1 = 2 * n - 1 by omega] at this; omega
  have hex : ∃ w ∈ Finset.range (2 * n - 1), 2 ≤ fanout M w := by
    by_contra hall; push Not at hall
    have hle : (Finset.range (2 * n - 1)).sum (fanout M) ≤ 2 * n - 1 := by
      calc (Finset.range (2 * n - 1)).sum (fanout M) ≤ (Finset.range (2 * n - 1)).sum (fun _ => 1) :=
            Finset.sum_le_sum fun w hw => by have := hall w hw; omega
        _ = 2 * n - 1 := by simp
    omega
  obtain ⟨wstar, hwstar, hge2⟩ := hex
  have hsplit : (Finset.range (2 * n - 1)).sum (fanout M) = fanout M wstar + ((Finset.range (2 * n - 1)).erase wstar).sum (fanout M) := (Finset.add_sum_erase _ _ hwstar).symm
  have hrest_ge : ((Finset.range (2 * n - 1)).erase wstar).card ≤ ((Finset.range (2 * n - 1)).erase wstar).sum (fanout M) := by
    calc ((Finset.range (2 * n - 1)).erase wstar).card = ((Finset.range (2 * n - 1)).erase wstar).sum (fun _ => 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun u hu => hpos u (Finset.mem_range.1 (Finset.mem_of_mem_erase hu))
  have hcard_e : ((Finset.range (2 * n - 1)).erase wstar).card = 2 * n - 2 := by
    rw [Finset.card_erase_of_mem hwstar, Finset.card_range]; omega
  have hfo_eq : fanout M wstar = 2 := by omega
  have hrest_eq : ((Finset.range (2 * n - 1)).erase wstar).sum (fanout M) = 2 * n - 2 := by omega
  refine ⟨wstar, Finset.mem_range.1 hwstar, hfo_eq, fun w hw hne => ?_⟩
  have hwmem : w ∈ (Finset.range (2 * n - 1)).erase wstar := Finset.mem_erase.2 ⟨hne, Finset.mem_range.2 hw⟩
  have hsp2 : ((Finset.range (2 * n - 1)).erase wstar).sum (fanout M) = fanout M w + (((Finset.range (2 * n - 1)).erase wstar).erase w).sum (fanout M) := (Finset.add_sum_erase _ _ hwmem).symm
  have hr2 : (((Finset.range (2 * n - 1)).erase wstar).erase w).card ≤ (((Finset.range (2 * n - 1)).erase wstar).erase w).sum (fanout M) := by
    calc (((Finset.range (2 * n - 1)).erase wstar).erase w).card = (((Finset.range (2 * n - 1)).erase wstar).erase w).sum (fun _ => 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun u hu => hpos u (Finset.mem_range.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))
  have hc2 : (((Finset.range (2 * n - 1)).erase wstar).erase w).card = 2 * n - 3 := by
    rw [Finset.card_erase_of_mem hwmem, hcard_e]; omega
  have h1 := hpos w hw
  omega

def toFixTreeK {n m : ℕ} (D : CDag n m) (wstar : ℕ) (b : Bool) : ℕ → (ℕ → MTreeC n)
  | 0 => fun w => if w = wstar then .const b else if h : w < n then .var ⟨w, h⟩ else .const false
  | k + 1 =>
    let prev := toFixTreeK D wstar b k
    if hk : k < m then
      let j : Fin m := ⟨k, hk⟩
      let t := if n + k = wstar then .const b
               else if D.op j = 0 then .and (prev (D.s1 j)) (prev (D.s2 j))
               else .or (prev (D.s1 j)) (prev (D.s2 j))
      fun w => if w = n + k then t else prev w
    else prev

theorem toFixTreeK_eval {n m : ℕ} (D : CDag n m) (hno : ∀ j : Fin m, D.op j ≠ 2)
    (wstar : ℕ) (b : Bool) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w < n + k, (toFixTreeK D wstar b k w).eval x = evalFixW D wstar b x k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw; have hw' : w < n := by omega
    simp only [toFixTreeK, evalFixW, hw', dite_true]; split_ifs <;> rfl
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [toFixTreeK, evalFixW, hkm, dite_true]
    split_ifs with hwk hst h0
    · rfl
    · simp only [MTreeC.eval, gateApply, h0, ite_true]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · have h1 : D.op ⟨k, hkm⟩ = 1 := fin3_eq_one h0 (hno ⟨k, hkm⟩)
      simp only [MTreeC.eval, gateApply, h1]
      have h10 : ¬ ((1 : Fin 3) = 0) := by decide
      simp only [h10, ite_false, ite_true]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · exact ih (by omega) w (by omega)

def UnreadEx {n m : ℕ} (D : CDag n m) (wstar k w : ℕ) : Prop :=
  w < n + k ∧ (w = wstar ∨ ∀ j : Fin m, j.val < k → D.s1 j ≠ w ∧ D.s2 j ≠ w)

theorem toFixTreeK_vars_wstar {n m : ℕ} (D : CDag n m) (wstar : ℕ) (b : Bool) :
    ∀ k ≤ m, wstar < n + k → (toFixTreeK D wstar b k wstar).vars = ∅ := by
  intro k; induction k with
  | zero => intro _ _; simp [toFixTreeK, MTreeC.vars]
  | succ k ih =>
    intro hk hw; have hkm : k < m := by omega
    by_cases hst : n + k = wstar
    · rw [← hst]; simp [toFixTreeK, hkm, MTreeC.vars]
    · simp only [toFixTreeK, hkm, dite_true, show wstar ≠ n + k by omega, ite_false]
      exact ih (by omega) (by omega)

theorem toFixTreeK_ro_inv {n m : ℕ} (D : CDag n m) (hno : ∀ j : Fin m, D.op j ≠ 2)
    (wstar : ℕ) (b : Bool) (hfo : ∀ w < n + m - 1, w ≠ wstar → fanout D w ≤ 1) :
    ∀ k ≤ m, (∀ w < n + k, (toFixTreeK D wstar b k w).ro) ∧
      (∀ a b', UnreadEx D wstar k a → UnreadEx D wstar k b' → a ≠ b' →
        Disjoint (toFixTreeK D wstar b k a).vars (toFixTreeK D wstar b k b').vars) := by
  have huniq : ∀ w < n + m - 1, w ≠ wstar → ∀ j₁ j₂ : Fin m,
      (D.s1 j₁ = w ∨ D.s2 j₁ = w) → (D.s1 j₂ = w ∨ D.s2 j₂ = w) → j₁ = j₂ := fun w hw hne j₁ j₂ h₁ h₂ =>
    fanout_le1_uniq D (hfo w hw hne)
      (h₁.elim Or.inl fun h => Or.inr ⟨hno j₁, h⟩) (h₂.elim Or.inl fun h => Or.inr ⟨hno j₂, h⟩)
  intro k; induction k with
  | zero =>
    intro _; refine ⟨fun w hw => ?_, ?_⟩
    · have hw' : w < n := by omega
      simp only [toFixTreeK, hw', dite_true]; split_ifs <;> trivial
    · intro a c ha hc hne
      have ha' : a < n := by have := ha.1; omega
      have hc' : c < n := by have := hc.1; omega
      simp only [toFixTreeK, ha', hc', dite_true]
      split_ifs with h1 h2
      · simp [MTreeC.vars]
      · simp [MTreeC.vars]
      · simp [MTreeC.vars]
      · simp only [MTreeC.vars, Finset.disjoint_singleton]; intro he; exact hne (congrArg Fin.val he)
  | succ k ih =>
    intro hk; obtain ⟨ih_ro, ih_disj⟩ := ih (by omega); have hkm : k < m := by omega
    let j : Fin m := ⟨k, hkm⟩
    have hs1_unr : UnreadEx D wstar k (D.s1 j) := ⟨D.hs1 j, by
      by_cases hst : D.s1 j = wstar
      · exact Or.inl hst
      · right; intro g hg
        have hne : g ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
        exact ⟨fun h => hne (huniq _ (by have := D.hs1 j; omega) hst g j (Or.inl h) (Or.inl rfl)),
               fun h => hne (huniq _ (by have := D.hs1 j; omega) hst g j (Or.inr h) (Or.inl rfl))⟩⟩
    have hs2_unr : UnreadEx D wstar k (D.s2 j) := ⟨D.hs2 j, by
      by_cases hst : D.s2 j = wstar
      · exact Or.inl hst
      · right; intro g hg
        have hne : g ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
        exact ⟨fun h => hne (huniq _ (by have := D.hs2 j; omega) hst g j (Or.inl h) (Or.inr rfl)),
               fun h => hne (huniq _ (by have := D.hs2 j; omega) hst g j (Or.inr h) (Or.inr rfl))⟩⟩
    have hs12_ne : D.s1 j ≠ D.s2 j := by
      rcases D.hord j with ⟨h2, _⟩ | ⟨_, hlt⟩
      · exact absurd h2 (hno j)
      · omega
    have to_prev : ∀ u, UnreadEx D wstar (k + 1) u → u ≠ n + k → u ≠ wstar → UnreadEx D wstar k u ∧ u ≠ D.s1 j ∧ u ≠ D.s2 j := by
      intro u hu hune hust
      have hlt : u < n + k := by have := hu.1; omega
      have hall := hu.2.resolve_left hust
      have hnotj := hall j (by dsimp [j]; omega)
      exact ⟨⟨hlt, Or.inr fun g hg => hall g (by omega)⟩, Ne.symm hnotj.1, Ne.symm hnotj.2⟩
    constructor
    · intro w hw; by_cases hwk : w = n + k
      · subst hwk; simp only [toFixTreeK, hkm, dite_true, ite_true]
        split_ifs with hst h0
        · trivial
        · exact ⟨ih_ro _ (D.hs1 j), ih_ro _ (D.hs2 j), ih_disj _ _ hs1_unr hs2_unr hs12_ne⟩
        · exact ⟨ih_ro _ (D.hs1 j), ih_ro _ (D.hs2 j), ih_disj _ _ hs1_unr hs2_unr hs12_ne⟩
      · simp only [toFixTreeK, hkm, dite_true, hwk, ite_false]; exact ih_ro w (by omega)
    · intro a c ha hc hne
      by_cases ha_st : a = wstar
      · subst ha_st; rw [toFixTreeK_vars_wstar D a b (k + 1) hk ha.1]; exact Finset.disjoint_empty_left _
      · by_cases hc_st : c = wstar
        · subst hc_st; rw [toFixTreeK_vars_wstar D c b (k + 1) hk hc.1]; exact Finset.disjoint_empty_right _
        · by_cases hak : a = n + k
          · subst hak; have hck : c ≠ n + k := Ne.symm hne
            obtain ⟨hc0, hc1, hc2⟩ := to_prev c hc hck hc_st
            simp only [toFixTreeK, hkm, dite_true, ite_true, hck, ite_false, ha_st]
            split_ifs <;> exact Finset.disjoint_union_left.2 ⟨ih_disj _ _ hs1_unr hc0 (Ne.symm hc1), ih_disj _ _ hs2_unr hc0 (Ne.symm hc2)⟩
          · by_cases hck : c = n + k
            · subst hck
              obtain ⟨ha0, ha1, ha2⟩ := to_prev a ha hak ha_st
              simp only [toFixTreeK, hkm, dite_true, ite_true, hak, ite_false, hc_st]
              split_ifs <;> exact Finset.disjoint_union_right.2 ⟨ih_disj _ _ ha0 hs1_unr ha1, ih_disj _ _ ha0 hs2_unr ha2⟩
            · obtain ⟨ha0, _, _⟩ := to_prev a ha hak ha_st
              obtain ⟨hc0, _, _⟩ := to_prev c hc hck hc_st
              simp only [toFixTreeK, hkm, dite_true, hak, hck, ite_false]
              exact ih_disj a c ha0 hc0 hne

theorem evalFixW_input_eq {n m : ℕ} (D : CDag n m) (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w, evalFixW D i.val b x k w = D.evalK (Function.update x i b) k w := by
  intro k; induction k with
  | zero =>
    intro _ w; simp only [evalFixW, CDag.evalK]
    by_cases hwi : w = i.val
    · subst hwi; simp [i.isLt]
    · by_cases hwn : w < n
      · simp only [hwi, ite_false, hwn, dite_true]
        exact (Function.update_of_ne (fun h => hwi (congrArg Fin.val h)) _ _).symm
      · simp [hwi, hwn]
  | succ k ih =>
    intro hk w; have hkm : k < m := by omega
    have hne : n + k ≠ i.val := by have := i.isLt; omega
    simp only [evalFixW, CDag.evalK, hkm, dite_true, hne, ite_false, ih (by omega)]

theorem toFixTreeK_input_no_var {n m : ℕ} (D : CDag n m) (i : Fin n) (b : Bool) :
    ∀ k ≤ m, ∀ w < n + k, i ∉ (toFixTreeK D i.val b k w).vars := by
  intro k; induction k with
  | zero =>
    intro _ w hw; have hw' : w < n := by omega
    simp only [toFixTreeK, hw', dite_true]; split_ifs with hwi
    · simp [MTreeC.vars]
    · simp only [MTreeC.vars, Finset.mem_singleton]; intro h; exact hwi (congrArg Fin.val h).symm
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    have hne : n + k ≠ i.val := by have := i.isLt; omega
    simp only [toFixTreeK, hkm, dite_true, hne, ite_false]
    split_ifs with hwk h0
    · simp only [MTreeC.vars, Finset.mem_union, not_or]
      exact ⟨ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)⟩
    · simp only [MTreeC.vars, Finset.mem_union, not_or]
      exact ⟨ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)⟩
    · exact ih (by omega) w (by omega)

def bits (n : ℕ) (m : ℕ) (i : Fin n) : Bool := m.testBit i.val

abbrev InputWitOk {n : ℕ} (h : (Fin n → Bool) → Bool) (i : Fin n) (b : Bool) (pm qm : ℕ) : Prop :=
  let p := bits n pm
  let q := bits n qm
  p i = b ∧ q i = b ∧
  h p = true ∧ (∀ j : Fin n, j ≠ i → p j = true → h (Function.update p j false) = false) ∧
  h q = false ∧ (∀ j : Fin n, j ≠ i → q j = false → h (Function.update q j true) = true) ∧
  2 ≤ (Finset.univ.filter fun j : Fin n => p j = true ∧ q j = false).card

theorem no_fo2_input_of_wit {n : ℕ} {h : (Fin n → Bool) → Bool}
    (M : CDag n n) (hn : 1 ≤ n) (hno : ∀ j : Fin n, M.op j ≠ 2) (hM : ∀ x, M.eval x = h x)
    (i : Fin n) (hfo : ∀ w < 2 * n - 1, w ≠ i.val → fanout M w ≤ 1)
    (b : Bool) (pm qm : ℕ) (hw : InputWitOk h i b pm qm) : False := by
  let F := toFixTreeK M i.val b n (2 * n - 1)
  have hFro : F.ro := (toFixTreeK_ro_inv M hno i.val b (fun w hw' => hfo w (by omega)) n le_rfl).1 (2 * n - 1) (by omega)
  have hFev : ∀ x, F.eval x = h (Function.update x i b) := fun x => by
    have h1 := toFixTreeK_eval M hno i.val b x n le_rfl (2 * n - 1) (by omega)
    have h2 := evalFixW_input_eq M i b x n le_rfl (2 * n - 1)
    rw [h1, h2, show 2 * n - 1 = n + n - 1 by omega]; exact hM (Function.update x i b)
  have hFsub : F.vars ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.2 ⟨fun he => by subst he; exact toFixTreeK_input_no_var M j b n le_rfl (2 * n - 1) (by omega) hj, Finset.mem_univ j⟩
  let p := bits n pm; let q := bits n qm
  obtain ⟨hpi, hqi, hpt, hpm, hqf, hqm, hcard⟩ := hw
  have hp_up : Function.update p i b = p := by
    ext j; by_cases hji : j = i
    · subst hji; simp [p, hpi]
    · simp [Function.update_of_ne hji]
  have hq_up : Function.update q i b = q := by
    ext j; by_cases hji : j = i
    · subst hji; simp [q, hqi]
    · simp [Function.update_of_ne hji]
  have hcard' : 2 ≤ ((Finset.univ.erase i).filter fun j : Fin n => p j = true ∧ q j = false).card := by
    have heq : ((Finset.univ.erase i).filter fun j : Fin n => p j = true ∧ q j = false) =
        (Finset.univ.filter fun j : Fin n => p j = true ∧ q j = false) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨_, h1⟩; exact h1
      · rintro ⟨h1, h2⟩; refine ⟨fun he => (by subst he; change bits n pm j = true at h1; change bits n qm j = false at h2; rw [hpi] at h1; rw [hqi] at h2; rw [h1] at h2; cases h2), h1, h2⟩
    rw [heq]; exact hcard
  refine MTreeC.no_ro_obs_on F hFro hFev (Finset.univ.erase i) hFsub p q ?_ ?_ hcard'
  · refine ⟨by rw [hp_up]; exact hpt, fun j hj hpj => ?_⟩
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hcomm : Function.update (Function.update p j false) i b = Function.update p j false := by
      ext u; by_cases hui : u = i
      · subst hui; simp [p, Function.update_of_ne (Ne.symm hji), hpi]
      · simp [Function.update_of_ne hui]
    rw [hcomm]; exact hpm j hji hpj
  · refine ⟨by rw [hq_up]; exact hqf, fun j hj hqj => ?_⟩
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hcomm : Function.update (Function.update q j true) i b = Function.update q j true := by
      ext u; by_cases hui : u = i
      · subst hui; simp [q, Function.update_of_ne (Ne.symm hji), hqi]
      · simp [Function.update_of_ne hui]
    rw [hcomm]; exact hqm j hji hqj

theorem toFixTreeK_eq_none_before {n m : ℕ} (D : CDag n m) (g : Fin m) (b : Bool) :
    ∀ k ≤ g.val, ∀ w < n + k, toFixTreeK D (n + g.val) b k w = toFixTreeK D (n + m) false k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toFixTreeK, hw', show w ≠ n + g.val by omega, show w ≠ n + m by omega]
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    by_cases hwk : w = n + k
    · subst hwk
      simp only [toFixTreeK, hkm, dite_true, ite_true, show n + k ≠ n + g.val by omega, show n + k ≠ n + m by omega, ite_false]
      rw [ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)]
    · simp only [toFixTreeK, hkm, dite_true, hwk, ite_false]
      exact ih (by omega) w (by omega)

theorem MTreeC.nonempty_of_toFix_none {n m : ℕ} (D : CDag n m) :
    ∀ k ≤ m, ∀ w < n + k, (toFixTreeK D (n + m) false k w).vars.Nonempty := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toFixTreeK, hw', show w ≠ n + m by omega, MTreeC.vars]
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [toFixTreeK, hkm, dite_true, show n + k ≠ n + m by omega, ite_false]
    split_ifs with hwk h0
    · obtain ⟨i, hi⟩ := ih (by omega) _ (D.hs1 ⟨k, hkm⟩); exact ⟨i, by simp [MTreeC.vars, hi]⟩
    · obtain ⟨i, hi⟩ := ih (by omega) _ (D.hs1 ⟨k, hkm⟩); exact ⟨i, by simp [MTreeC.vars, hi]⟩
    · exact ih (by omega) w (by omega)

def MTreeC.pure {n : ℕ} : MTreeC n → Prop
  | .const _ => False
  | .var _ => True
  | .and l r => l.pure ∧ r.pure
  | .or l r => l.pure ∧ r.pure

theorem MTreeC.pure_const_vals {n : ℕ} : ∀ (t : MTreeC n), t.pure →
    ∀ (x : Fin n → Bool),
      t.eval (fun i => if i ∈ t.vars then false else x i) = false ∧
      t.eval (fun i => if i ∈ t.vars then true else x i) = true
  | .const _, hp, _ => False.elim hp
  | .var i, _, _ => by simp [MTreeC.eval, MTreeC.vars]
  | .and l r, ⟨hl, hr⟩, x => by
    have hl0 := (MTreeC.pure_const_vals l hl x).1; have hr0 := (MTreeC.pure_const_vals r hr x).1
    have hl1 := (MTreeC.pure_const_vals l hl x).2; have hr1 := (MTreeC.pure_const_vals r hr x).2
    constructor
    · simp only [MTreeC.eval, MTreeC.vars]
      rw [MTreeC.eval_congr l _ (fun i => if i ∈ l.vars then false else x i) (fun i hi => by simp [hi]),
          MTreeC.eval_congr r _ (fun i => if i ∈ r.vars then false else x i) (fun i hi => by simp [hi]), hl0, hr0]; rfl
    · simp only [MTreeC.eval, MTreeC.vars]
      rw [MTreeC.eval_congr l _ (fun i => if i ∈ l.vars then true else x i) (fun i hi => by simp [hi]),
          MTreeC.eval_congr r _ (fun i => if i ∈ r.vars then true else x i) (fun i hi => by simp [hi]), hl1, hr1]; rfl
  | .or l r, ⟨hl, hr⟩, x => by
    have hl0 := (MTreeC.pure_const_vals l hl x).1; have hr0 := (MTreeC.pure_const_vals r hr x).1
    have hl1 := (MTreeC.pure_const_vals l hl x).2; have hr1 := (MTreeC.pure_const_vals r hr x).2
    constructor
    · simp only [MTreeC.eval, MTreeC.vars]
      rw [MTreeC.eval_congr l _ (fun i => if i ∈ l.vars then false else x i) (fun i hi => by simp [hi]),
          MTreeC.eval_congr r _ (fun i => if i ∈ r.vars then false else x i) (fun i hi => by simp [hi]), hl0, hr0]; rfl
    · simp only [MTreeC.eval, MTreeC.vars]
      rw [MTreeC.eval_congr l _ (fun i => if i ∈ l.vars then true else x i) (fun i hi => by simp [hi]),
          MTreeC.eval_congr r _ (fun i => if i ∈ r.vars then true else x i) (fun i hi => by simp [hi]), hl1, hr1]; rfl

theorem toFixTreeK_none_pure {n m : ℕ} (D : CDag n m) :
    ∀ k ≤ m, ∀ w < n + k, (toFixTreeK D (n + m) false k w).pure := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toFixTreeK, hw', show w ≠ n + m by omega, MTreeC.pure]
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    simp only [toFixTreeK, hkm, dite_true, show n + k ≠ n + m by omega, ite_false]
    split_ifs with hwk h0
    · exact ⟨ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)⟩
    · exact ⟨ih (by omega) _ (D.hs1 ⟨k, hkm⟩), ih (by omega) _ (D.hs2 ⟨k, hkm⟩)⟩
    · exact ih (by omega) w (by omega)

theorem fanout_take_le {n m k : ℕ} (D : CDag n m) (hk : k ≤ m) (w : ℕ) :
    fanout (D.take k hk) w ≤ fanout D w := by
  let emb : Fin k → Fin m := fun j => ⟨j.val, by omega⟩
  have hinj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  unfold fanout; apply Nat.add_le_add
  · calc (Finset.univ.filter fun j : Fin k => (D.take k hk).s1 j = w).card
        = ((Finset.univ.filter fun j : Fin k => (D.take k hk).s1 j = w).image emb).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter fun j : Fin m => D.s1 j = w).card := by
          apply Finset.card_le_card; intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · calc (Finset.univ.filter fun j : Fin k => (D.take k hk).op j ≠ 2 ∧ (D.take k hk).s2 j = w).card
        = ((Finset.univ.filter fun j : Fin k => (D.take k hk).op j ≠ 2 ∧ (D.take k hk).s2 j = w).image emb).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter fun j : Fin m => D.op j ≠ 2 ∧ D.s2 j = w).card := by
          apply Finset.card_le_card; intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj

theorem toFixTreeK_take_eq {n m k : ℕ} (D : CDag n m) (hk : k ≤ m) :
    ∀ t ≤ k, ∀ w < n + t, toFixTreeK (D.take k hk) (n + k) false t w = toFixTreeK D (n + m) false t w := by
  intro t; induction t with
  | zero =>
    intro _ w hw
    have hw' : w < n := by omega
    simp [toFixTreeK, hw', show w ≠ n + k by omega, show w ≠ n + m by omega]
  | succ t ih =>
    intro ht w hw
    have htk : t < k := by omega
    have htm : t < m := by omega
    by_cases hwt : w = n + t
    · subst hwt
      simp only [toFixTreeK, htk, htm, dite_true, ite_true, show n + t ≠ n + k by omega, show n + t ≠ n + m by omega, ite_false]
      have h1 : (D.take k hk).op ⟨t, htk⟩ = D.op ⟨t, htm⟩ := rfl
      have h2 : (D.take k hk).s1 ⟨t, htk⟩ = D.s1 ⟨t, htm⟩ := rfl
      have h3 : (D.take k hk).s2 ⟨t, htk⟩ = D.s2 ⟨t, htm⟩ := rfl
      rw [h1, h2, h3, ih (by omega) _ (D.hs1 ⟨t, htm⟩), ih (by omega) _ (D.hs2 ⟨t, htm⟩)]
    · simp only [toFixTreeK, htk, htm, dite_true, hwt, ite_false]
      exact ih (by omega) w (by omega)

theorem toFixTreeK_gate_disj_S {n m : ℕ} (D : CDag n m) (hno : ∀ j : Fin m, D.op j ≠ 2)
    (g : Fin m) (b : Bool) (hfo : ∀ w < n + m - 1, w ≠ n + g.val → fanout D w ≤ 1) :
    let Tg := toFixTreeK D (n + m) false (g.val + 1) (n + g.val)
    ∀ k, g.val + 1 ≤ k → k ≤ m → ∀ u, UnreadEx D (n + g.val) k u →
      Disjoint (toFixTreeK D (n + g.val) b k u).vars Tg.vars := by
  intro Tg
  have huniq : ∀ w < n + m - 1, w ≠ n + g.val → ∀ j₁ j₂ : Fin m,
      (D.s1 j₁ = w ∨ D.s2 j₁ = w) → (D.s1 j₂ = w ∨ D.s2 j₂ = w) → j₁ = j₂ := fun w hw hne j₁ j₂ h₁ h₂ =>
    fanout_le1_uniq D (hfo w hw hne)
      (h₁.elim Or.inl fun h => Or.inr ⟨hno j₁, h⟩) (h₂.elim Or.inl fun h => Or.inr ⟨hno j₂, h⟩)
  have hDtake_fo : ∀ w < n + (g.val + 1) - 1, fanout (D.take (g.val + 1) (by omega)) w ≤ 1 :=
    fun w hw => le_trans (fanout_take_le D (by omega) w) (hfo w (by omega) (by omega))
  have hbase : ∀ u, UnreadEx D (n + g.val) (g.val + 1) u → Disjoint (toFixTreeK D (n + g.val) b (g.val + 1) u).vars Tg.vars := by
    intro u hu
    by_cases hust : u = n + g.val
    · subst hust; rw [toFixTreeK_vars_wstar D (n + g.val) b (g.val + 1) (by omega) (by omega)]; exact Finset.disjoint_empty_left _
    · have hu_lt : u < n + g.val := by have := hu.1; omega
      have hu_all := hu.2.resolve_left hust
      have hu_unr_take : UnreadEx (D.take (g.val + 1) (by omega)) (n + (g.val + 1)) (g.val + 1) u :=
        ⟨by omega, Or.inr fun j hj => hu_all ⟨j.val, by omega⟩ (by dsimp; omega)⟩
      have hg_unr_take : UnreadEx (D.take (g.val + 1) (by omega)) (n + (g.val + 1)) (g.val + 1) (n + g.val) :=
        ⟨by omega, Or.inr fun j hj => ⟨by have := D.hs1 ⟨j.val, by omega⟩; dsimp [CDag.take] at *; omega,
                                        by have := D.hs2 ⟨j.val, by omega⟩; dsimp [CDag.take] at *; omega⟩⟩
      have hdisj_take := (toFixTreeK_ro_inv (D.take (g.val + 1) (by omega))
        (fun j => hno ⟨j.val, by omega⟩) (n + (g.val + 1)) false (fun w hw _ => hDtake_fo w hw)
        (g.val + 1) le_rfl).2 u (n + g.val) hu_unr_take hg_unr_take hust
      rw [toFixTreeK_take_eq D (by omega) (g.val + 1) le_rfl u (by omega),
          toFixTreeK_take_eq D (by omega) (g.val + 1) le_rfl (n + g.val) (by omega)] at hdisj_take
      have hu_eq : toFixTreeK D (n + g.val) b (g.val + 1) u = toFixTreeK D (n + m) false (g.val + 1) u := by
        simp only [toFixTreeK, g.isLt, dite_true, hust, ite_false]
        exact toFixTreeK_eq_none_before D g b g.val le_rfl u hu_lt
      rw [hu_eq]; exact hdisj_take
  intro k hgk
  induction hgk with
  | refl => intro _ u hu; exact hbase u hu
  | @step k hle ih =>
    intro hkm u hu
    have hle' : g.val + 1 ≤ k := hle
    have hk_lt : k < m := by omega
    by_cases hust : u = n + g.val
    · subst hust; rw [toFixTreeK_vars_wstar D (n + g.val) b (k + 1) hkm hu.1]; exact Finset.disjoint_empty_left _
    · let j : Fin m := ⟨k, hk_lt⟩
      have hne_g : n + k ≠ n + g.val := by omega
      have hs1_unr : UnreadEx D (n + g.val) k (D.s1 j) := ⟨D.hs1 j, by
        by_cases h1 : D.s1 j = n + g.val
        · exact Or.inl h1
        · right; intro j' hj'
          have hne : j' ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
          exact ⟨fun h => hne (huniq _ (by have := D.hs1 j; omega) h1 j' j (Or.inl h) (Or.inl rfl)),
                 fun h => hne (huniq _ (by have := D.hs1 j; omega) h1 j' j (Or.inr h) (Or.inl rfl))⟩⟩
      have hs2_unr : UnreadEx D (n + g.val) k (D.s2 j) := ⟨D.hs2 j, by
        by_cases h2 : D.s2 j = n + g.val
        · exact Or.inl h2
        · right; intro j' hj'
          have hne : j' ≠ j := fun he => by have := congrArg Fin.val he; dsimp [j] at this; omega
          exact ⟨fun h => hne (huniq _ (by have := D.hs2 j; omega) h2 j' j (Or.inl h) (Or.inr rfl)),
                 fun h => hne (huniq _ (by have := D.hs2 j; omega) h2 j' j (Or.inr h) (Or.inr rfl))⟩⟩
      by_cases huk : u = n + k
      · subst huk
        simp only [toFixTreeK, hk_lt, dite_true, ite_true, hne_g, ite_false]
        split_ifs <;> exact Finset.disjoint_union_left.2 ⟨ih (by omega) _ hs1_unr, ih (by omega) _ hs2_unr⟩
      · simp only [toFixTreeK, hk_lt, dite_true, huk, ite_false]
        have hu_all := hu.2.resolve_left hust
        exact ih (by omega) u ⟨by have := hu.1; omega, Or.inr fun j' hj' => hu_all j' (by omega)⟩

inductive ModWit where
  | notMod (a y1 y2 : ℕ)
  | obsC0 (pm qm : ℕ)
  | obsC1 (pm qm : ℕ)
  | obsG (y0 pm qm : ℕ)

def mixBits (n sm am ym : ℕ) (i : Fin n) : Bool :=
  if sm.testBit i.val then am.testBit i.val else ym.testBit i.val

def setSBits (n sm : ℕ) (b : Bool) (ym : ℕ) (i : Fin n) : Bool :=
  if sm.testBit i.val then b else ym.testBit i.val

abbrev ModWitOk {n : ℕ} (h : (Fin n → Bool) → Bool) (sm : ℕ) : ModWit → Prop
  | .notMod a y1 y2 =>
      h (mixBits n sm a y1) ≠ h (setSBits n sm false y1) ∧
      h (mixBits n sm a y2) ≠ h (setSBits n sm true y2)
  | .obsC0 pm qm =>
      let p := bits n pm; let q := bits n qm
      (∀ i : Fin n, sm.testBit i.val = true → p i = false ∧ q i = false) ∧
      h p = true ∧ (∀ i : Fin n, sm.testBit i.val = false → p i = true → h (Function.update p i false) = false) ∧
      h q = false ∧ (∀ i : Fin n, sm.testBit i.val = false → q i = false → h (Function.update q i true) = true) ∧
      2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card
  | .obsC1 pm qm =>
      let p := bits n pm; let q := bits n qm
      (∀ i : Fin n, sm.testBit i.val = true → p i = true ∧ q i = true) ∧
      h p = true ∧ (∀ i : Fin n, sm.testBit i.val = false → p i = true → h (Function.update p i false) = false) ∧
      h q = false ∧ (∀ i : Fin n, sm.testBit i.val = false → q i = false → h (Function.update q i true) = true) ∧
      2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card
  | .obsG y0 pm qm =>
      let p := bits n pm; let q := bits n qm
      h (setSBits n sm false y0) = false ∧ h (setSBits n sm true y0) = true ∧
      (∀ i : Fin n, sm.testBit i.val = false → p i = y0.testBit i.val ∧ q i = y0.testBit i.val) ∧
      h p = true ∧ (∀ i : Fin n, sm.testBit i.val = true → p i = true → h (Function.update p i false) = false) ∧
      h q = false ∧ (∀ i : Fin n, sm.testBit i.val = true → q i = false → h (Function.update q i true) = true) ∧
      2 ≤ (Finset.univ.filter fun i : Fin n => p i = true ∧ q i = false).card

instance {n : ℕ} (h : (Fin n → Bool) → Bool) (sm : ℕ) (w : ModWit) : Decidable (ModWitOk h sm w) := by
  cases w <;> dsimp [ModWitOk] <;> infer_instance

def maskOfList {n : ℕ} (S : Finset (Fin n)) : List (Fin n) → ℕ
  | [] => 0
  | i :: l => (if i ∈ S then 2 ^ i.val else 0) ||| maskOfList S l

def maskOf {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  maskOfList S (List.finRange n)

theorem testBit_maskOfList {n : ℕ} (S : Finset (Fin n)) : ∀ (l : List (Fin n)) (i : Fin n),
    (maskOfList S l).testBit i.val = decide (i ∈ l ∧ i ∈ S)
  | [], i => by simp [maskOfList]
  | j :: l, i => by
    simp only [maskOfList, Nat.testBit_or, testBit_maskOfList S l i]
    by_cases hj : j ∈ S
    · simp only [hj, ite_true, Nat.testBit_two_pow]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [hne, hij]
    · simp only [hj, ite_false, Nat.zero_testBit, Bool.false_or]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]

theorem testBit_maskOf {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (maskOf S).testBit i.val = decide (i ∈ S) := by
  unfold maskOf; rw [testBit_maskOfList]; simp [List.mem_finRange]

theorem maskOfList_lt {n : ℕ} (S : Finset (Fin n)) : ∀ l : List (Fin n), maskOfList S l < 2 ^ n
  | [] => by simp [maskOfList]
  | j :: l => by
    simp only [maskOfList]
    apply Nat.or_lt_two_pow
    · split_ifs
      · exact Nat.pow_lt_pow_right (by omega) j.isLt
      · exact Nat.two_pow_pos n
    · exact maskOfList_lt S l

theorem maskOf_lt {n : ℕ} (S : Finset (Fin n)) : maskOf S < 2 ^ n :=
  maskOfList_lt S (List.finRange n)

theorem no_fo2_gate_of_wits {n : ℕ} {h : (Fin n → Bool) → Bool}
    (M : CDag n n) (hn : 2 ≤ n) (hno : ∀ j : Fin n, M.op j ≠ 2) (hM : ∀ x, M.eval x = h x)
    (p0 q0 : Fin n → Bool) (hp0 : IsMinterm h p0) (hq0 : IsMaxterm h q0)
    (hcard0 : 2 ≤ (Finset.univ.filter fun i : Fin n => p0 i = true ∧ q0 i = false).card)
    (g : Fin n) (hg_lt : g.val < n - 1)
    (hfo : ∀ w < 2 * n - 1, w ≠ n + g.val → fanout M w ≤ 1)
    (wits : Fin (2 ^ n) → ModWit)
    (hwits : ∀ sm : Fin (2 ^ n),
      let c := (Finset.univ.filter fun i : Fin n => sm.val.testBit i.val = true).card
      2 ≤ c → c < n → ModWitOk h sm.val (wits sm)) : False := by
  let Tg := toFixTreeK M (n + n) false (g.val + 1) (n + g.val)
  let S := Tg.vars
  have hTg_pure : Tg.pure := toFixTreeK_none_pure M (g.val + 1) (by omega) (n + g.val) (by omega)
  have hTg_ev : ∀ x, Tg.eval x = M.evalK x n (n + g.val) := fun x => by
    have h1 := toFixTreeK_eval M hno (n + n) false x (g.val + 1) (by omega) (n + g.val) (by omega)
    have h2 : evalFixW M (n + n) false x (g.val + 1) (n + g.val) = M.evalK x (g.val + 1) (n + g.val) := by
      have := evalFixW_eq_evalK M (n + n) x (g.val + 1) (by omega) (n + g.val) (by omega)
      have hnm : M.evalK x n (n + n) = false := by
        have hzero : ∀ k ≤ n, M.evalK x k (n + n) = false := by
          intro k; induction k with
          | zero => intro _; simp [CDag.evalK, show ¬ (n + n < n) by omega]
          | succ k ih => intro hk; rw [CDag.evalK_ne M x (by omega)]; exact ih (by omega)
        exact hzero n le_rfl
      rw [hnm] at this; exact this
    rw [h1, h2, CDag.evalK_ge M x (k₁ := g.val + 1) (k₂ := n) (by omega) (by omega)]
  have hDtake_fo : ∀ w < n + (g.val + 1) - 1, fanout (M.take (g.val + 1) (by omega)) w ≤ 1 :=
    fun w hw => le_trans (fanout_take_le M (by omega) w) (hfo w (by omega) (by omega))
  have hTg_ro : Tg.ro := by
    have := (toFixTreeK_ro_inv (M.take (g.val + 1) (by omega)) (fun j => hno ⟨j.val, by omega⟩)
      (n + (g.val + 1)) false (fun w hw _ => hDtake_fo w hw) (g.val + 1) le_rfl).1 (n + g.val) (by omega)
    rwa [toFixTreeK_take_eq M (by omega) (g.val + 1) le_rfl (n + g.val) (by omega)] at this
  have hS_ge2 : 2 ≤ S.card := by
    have hTg_def : Tg = if M.op g = 0 then .and (toFixTreeK M (n + n) false g.val (M.s1 g)) (toFixTreeK M (n + n) false g.val (M.s2 g))
                        else .or (toFixTreeK M (n + n) false g.val (M.s1 g)) (toFixTreeK M (n + n) false g.val (M.s2 g)) := by
      dsimp [Tg]; simp only [toFixTreeK, g.isLt, dite_true, ite_true, show n + g.val ≠ n + n by omega, ite_false]
    have h1ne : (toFixTreeK M (n + n) false g.val (M.s1 g)).vars.Nonempty := MTreeC.nonempty_of_toFix_none M g.val (by omega) _ (M.hs1 g)
    have h2ne : (toFixTreeK M (n + n) false g.val (M.s2 g)).vars.Nonempty := MTreeC.nonempty_of_toFix_none M g.val (by omega) _ (M.hs2 g)
    have h12 : Disjoint (toFixTreeK M (n + n) false g.val (M.s1 g)).vars (toFixTreeK M (n + n) false g.val (M.s2 g)).vars := by
      rw [hTg_def] at hTg_ro; split_ifs at hTg_ro <;> exact hTg_ro.2.2
    have hSc : S = (toFixTreeK M (n + n) false g.val (M.s1 g)).vars ∪ (toFixTreeK M (n + n) false g.val (M.s2 g)).vars := by
      dsimp [S]; rw [hTg_def]; split_ifs <;> rfl
    rw [hSc, Finset.card_union_of_disjoint h12]
    have := Finset.card_pos.2 h1ne; have := Finset.card_pos.2 h2ne; omega
  let F0 := toFixTreeK M (n + g.val) false n (2 * n - 1)
  let F1 := toFixTreeK M (n + g.val) true n (2 * n - 1)
  have hF0_ro : F0.ro := (toFixTreeK_ro_inv M hno (n + g.val) false (fun w hw => hfo w (by omega)) n le_rfl).1 (2 * n - 1) (by omega)
  have hF1_ro : F1.ro := (toFixTreeK_ro_inv M hno (n + g.val) true (fun w hw => hfo w (by omega)) n le_rfl).1 (2 * n - 1) (by omega)
  have hroot_unr : UnreadEx M (n + g.val) n (2 * n - 1) := ⟨by omega, Or.inr fun j _ =>
    ⟨by have := M.hs1 j; have := j.isLt; omega, by have := M.hs2 j; have := j.isLt; omega⟩⟩
  have hF0_disj : Disjoint F0.vars S := toFixTreeK_gate_disj_S M hno g false (fun w hw => hfo w (by omega)) n (by omega) le_rfl (2 * n - 1) hroot_unr
  have hF1_disj : Disjoint F1.vars S := toFixTreeK_gate_disj_S M hno g true (fun w hw => hfo w (by omega)) n (by omega) le_rfl (2 * n - 1) hroot_unr
  have hdecomp : ∀ x, h x = if Tg.eval x then F1.eval x else F0.eval x := fun x => by
    rw [← hM x, CDag.eval, show n + n - 1 = 2 * n - 1 by omega,
        ← evalFixW_eq_evalK M (n + g.val) x n le_rfl (2 * n - 1) (by omega), ← hTg_ev x]
    cases hv : Tg.eval x
    · exact (toFixTreeK_eval M hno (n + g.val) false x n le_rfl (2 * n - 1) (by omega)).symm
    · exact (toFixTreeK_eval M hno (n + g.val) true x n le_rfl (2 * n - 1) (by omega)).symm
  have hF0_ev : ∀ x, F0.eval x = h (fun i => if i ∈ S then false else x i) := fun x => by
    rw [hdecomp, (MTreeC.pure_const_vals Tg hTg_pure x).1]; simp only [Bool.false_eq_true, ite_false]
    exact MTreeC.eval_congr F0 x _ fun i hi => by simp [Finset.disjoint_left.1 hF0_disj hi]
  have hF1_ev : ∀ x, F1.eval x = h (fun i => if i ∈ S then true else x i) := fun x => by
    rw [hdecomp, (MTreeC.pure_const_vals Tg hTg_pure x).2]; simp only [ite_true]
    exact MTreeC.eval_congr F1 x _ fun i hi => by simp [Finset.disjoint_left.1 hF1_disj hi]
  have hS_lt : S.card < n := by
    by_contra hge
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by have := Finset.card_le_univ S; rw [Fintype.card_fin] at this ⊢; omega)
    have hc0 : ∀ x, F0.eval x = false := fun x => by
      have h0 : h (fun _ => false) = false := by rw [← hM, CDag.eval]; exact (evalK_mono_const M hno).1 n le_rfl (n + n - 1) (by omega)
      rw [hF0_ev x]; convert h0 using 2; ext i; simp [hSuniv]
    have hc1 : ∀ x, F1.eval x = true := fun x => by
      have h1 : h (fun _ => true) = true := by rw [← hM, CDag.eval]; exact (evalK_mono_const M hno).2 n le_rfl (n + n - 1) (by omega)
      rw [hF1_ev x]; convert h1 using 2; ext i; simp [hSuniv]
    have hTeq : ∀ x, Tg.eval x = h x := fun x => by rw [hdecomp x, hc0 x, hc1 x]; cases Tg.eval x <;> rfl
    exact MTreeC.no_ro_obs_on Tg hTg_ro hTeq Finset.univ (Finset.subset_univ _) p0 q0
      ⟨hp0.1, fun i _ => hp0.2 i⟩ ⟨hq0.1, fun i _ => hq0.2 i⟩ hcard0
  let sm : Fin (2 ^ n) := ⟨maskOf S, maskOf_lt S⟩
  have hS_eq : (Finset.univ.filter fun i : Fin n => sm.val.testBit i.val = true) = S := by
    ext i; simp [sm, testBit_maskOf]
  have hw := hwits sm (by rw [hS_eq]; exact hS_ge2) (by rw [hS_eq]; exact hS_lt)
  have htest : ∀ i : Fin n, sm.val.testBit i.val = true ↔ i ∈ S := fun i => by simp [sm, testBit_maskOf]
  have htestF : ∀ i : Fin n, sm.val.testBit i.val = false ↔ i ∉ S := fun i => by simp [sm, testBit_maskOf]
  cases hwm : wits sm with
  | notMod a y1 y2 =>
    rw [hwm] at hw; obtain ⟨h1, h2⟩ := hw
    have hm1 : mixBits n sm.val a y1 = fun i => if i ∈ S then bits n a i else bits n y1 i := by
      ext i; simp only [mixBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hm2 : mixBits n sm.val a y2 = fun i => if i ∈ S then bits n a i else bits n y2 i := by
      ext i; simp only [mixBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hs1 : setSBits n sm.val false y1 = fun i => if i ∈ S then false else bits n y1 i := by
      ext i; simp only [setSBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hs2 : setSBits n sm.val true y2 = fun i => if i ∈ S then true else bits n y2 i := by
      ext i; simp only [setSBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    cases hta : Tg.eval (bits n a)
    · apply h1; rw [hm1, hs1, hdecomp, ← hF0_ev]
      have htg : Tg.eval (fun i => if i ∈ S then bits n a i else bits n y1 i) = false :=
        (MTreeC.eval_congr Tg _ (bits n a) fun i hi => by have hi' : i ∈ S := hi; simp [hi']).trans hta
      rw [htg]; simp only [Bool.false_eq_true, ite_false]
      exact MTreeC.eval_congr F0 _ _ fun i hi => by simp [Finset.disjoint_left.1 hF0_disj hi]
    · apply h2; rw [hm2, hs2, hdecomp, ← hF1_ev]
      have htg : Tg.eval (fun i => if i ∈ S then bits n a i else bits n y2 i) = true :=
        (MTreeC.eval_congr Tg _ (bits n a) fun i hi => by have hi' : i ∈ S := hi; simp [hi']).trans hta
      rw [htg]; simp only [ite_true]
      exact MTreeC.eval_congr F1 _ _ fun i hi => by simp [Finset.disjoint_left.1 hF1_disj hi]
  | obsC0 pm qm =>
    rw [hwm] at hw; obtain ⟨hfix, hpt, hpm, hqf, hqm, hcard⟩ := hw
    let p := bits n pm; let q := bits n qm
    have hsub : F0.vars ⊆ Finset.univ \ S := fun i hi => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 hF0_disj hi⟩
    have hp_s : (fun i => if i ∈ S then false else p i) = p := by
      ext i; by_cases hi : i ∈ S
      · simp [p, hi, (hfix i ((htest i).2 hi)).1]
      · simp [hi]
    have hq_s : (fun i => if i ∈ S then false else q i) = q := by
      ext i; by_cases hi : i ∈ S
      · simp [q, hi, (hfix i ((htest i).2 hi)).2]
      · simp [hi]
    have hcard' : 2 ≤ ((Finset.univ \ S).filter fun i => p i = true ∧ q i = false).card := by
      have heq : ((Finset.univ \ S).filter fun i => p i = true ∧ q i = false) =
          (Finset.univ.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h'⟩; exact h'
        · rintro ⟨hp', hq'⟩; refine ⟨fun hi => ?_, hp', hq'⟩; have : p i = false := (hfix i ((htest i).2 hi)).1; rw [this] at hp'; cases hp'
      rw [heq]; exact hcard
    refine MTreeC.no_ro_obs_on F0 hF0_ro hF0_ev (Finset.univ \ S) hsub p q ?_ ?_ hcard'
    · refine ⟨by rw [hp_s]; exact hpt, fun i hi hpi => ?_⟩
      have hni : i ∉ S := (Finset.mem_sdiff.1 hi).2
      have hup : (fun j => if j ∈ S then false else Function.update p i false j) = Function.update p i false := by
        ext j; by_cases hj : j ∈ S
        · have hji : j ≠ i := fun h => by subst h; exact hni hj
          simp [p, hj, Function.update_of_ne hji, (hfix j ((htest j).2 hj)).1]
        · simp [hj]
      rw [hup]; exact hpm i ((htestF i).2 hni) hpi
    · refine ⟨by rw [hq_s]; exact hqf, fun i hi hqi => ?_⟩
      have hni : i ∉ S := (Finset.mem_sdiff.1 hi).2
      have hup : (fun j => if j ∈ S then false else Function.update q i true j) = Function.update q i true := by
        ext j; by_cases hj : j ∈ S
        · have hji : j ≠ i := fun h => by subst h; exact hni hj
          simp [q, hj, Function.update_of_ne hji, (hfix j ((htest j).2 hj)).2]
        · simp [hj]
      rw [hup]; exact hqm i ((htestF i).2 hni) hqi
  | obsC1 pm qm =>
    rw [hwm] at hw; obtain ⟨hfix, hpt, hpm, hqf, hqm, hcard⟩ := hw
    let p := bits n pm; let q := bits n qm
    have hsub : F1.vars ⊆ Finset.univ \ S := fun i hi => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 hF1_disj hi⟩
    have hp_s : (fun i => if i ∈ S then true else p i) = p := by
      ext i; by_cases hi : i ∈ S
      · simp [p, hi, (hfix i ((htest i).2 hi)).1]
      · simp [hi]
    have hq_s : (fun i => if i ∈ S then true else q i) = q := by
      ext i; by_cases hi : i ∈ S
      · simp [q, hi, (hfix i ((htest i).2 hi)).2]
      · simp [hi]
    have hcard' : 2 ≤ ((Finset.univ \ S).filter fun i => p i = true ∧ q i = false).card := by
      have heq : ((Finset.univ \ S).filter fun i => p i = true ∧ q i = false) =
          (Finset.univ.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h'⟩; exact h'
        · rintro ⟨hp', hq'⟩; refine ⟨fun hi => ?_, hp', hq'⟩; have : q i = true := (hfix i ((htest i).2 hi)).2; rw [this] at hq'; cases hq'
      rw [heq]; exact hcard
    refine MTreeC.no_ro_obs_on F1 hF1_ro hF1_ev (Finset.univ \ S) hsub p q ?_ ?_ hcard'
    · refine ⟨by rw [hp_s]; exact hpt, fun i hi hpi => ?_⟩
      have hni : i ∉ S := (Finset.mem_sdiff.1 hi).2
      have hup : (fun j => if j ∈ S then true else Function.update p i false j) = Function.update p i false := by
        ext j; by_cases hj : j ∈ S
        · have hji : j ≠ i := fun h => by subst h; exact hni hj
          simp [p, hj, Function.update_of_ne hji, (hfix j ((htest j).2 hj)).1]
        · simp [hj]
      rw [hup]; exact hpm i ((htestF i).2 hni) hpi
    · refine ⟨by rw [hq_s]; exact hqf, fun i hi hqi => ?_⟩
      have hni : i ∉ S := (Finset.mem_sdiff.1 hi).2
      have hup : (fun j => if j ∈ S then true else Function.update q i true j) = Function.update q i true := by
        ext j; by_cases hj : j ∈ S
        · have hji : j ≠ i := fun h => by subst h; exact hni hj
          simp [q, hj, Function.update_of_ne hji, (hfix j ((htest j).2 hj)).2]
        · simp [hj]
      rw [hup]; exact hqm i ((htestF i).2 hni) hqi
  | obsG y0 pm qm =>
    rw [hwm] at hw; obtain ⟨hy00, hy01, hfix, hpt, hpm, hqf, hqm, hcard⟩ := hw
    let p := bits n pm; let q := bits n qm
    have hF0y : F0.eval (bits n y0) = false := by
      rw [hF0_ev]; convert hy00 using 2; ext i; simp only [setSBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hF1y : F1.eval (bits n y0) = true := by
      rw [hF1_ev]; convert hy01 using 2; ext i; simp only [setSBits, bits]; by_cases hi : i ∈ S <;> simp [hi, (htest i).2, (htestF i).2]
    have hTg_mix : ∀ x, Tg.eval x = h (fun i => if i ∈ S then x i else bits n y0 i) := fun x => by
      rw [hdecomp]
      have ht := MTreeC.eval_congr Tg (fun i => if i ∈ S then x i else bits n y0 i) x (fun i hi => by have hi' : i ∈ S := hi; simp [hi'])
      have hf0 := (MTreeC.eval_congr F0 (fun i => if i ∈ S then x i else bits n y0 i) (bits n y0)
        (fun i hi => by simp [Finset.disjoint_left.1 hF0_disj hi])).trans hF0y
      have hf1 := (MTreeC.eval_congr F1 (fun i => if i ∈ S then x i else bits n y0 i) (bits n y0)
        (fun i hi => by simp [Finset.disjoint_left.1 hF1_disj hi])).trans hF1y
      rw [ht, hf0, hf1]; cases Tg.eval x <;> rfl
    have hp_s : (fun i => if i ∈ S then p i else bits n y0 i) = p := by
      ext i; by_cases hi : i ∈ S
      · simp [hi]
      · simp [p, hi, bits, (hfix i ((htestF i).2 hi)).1]
    have hq_s : (fun i => if i ∈ S then q i else bits n y0 i) = q := by
      ext i; by_cases hi : i ∈ S
      · simp [hi]
      · simp [q, hi, bits, (hfix i ((htestF i).2 hi)).2]
    have hcard' : 2 ≤ (S.filter fun i => p i = true ∧ q i = false).card := by
      have heq : (S.filter fun i => p i = true ∧ q i = false) =
          (Finset.univ.filter fun i => p i = true ∧ q i = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h'⟩; exact h'
        · rintro ⟨hp', hq'⟩; refine ⟨?_, hp', hq'⟩; by_contra hni
          have hf := hfix i ((htestF i).2 hni); change bits n pm i = true at hp'; change bits n qm i = false at hq'; rw [hf.1] at hp'; rw [hf.2] at hq'; rw [hp'] at hq'; cases hq'
      rw [heq]; exact hcard
    refine MTreeC.no_ro_obs_on Tg hTg_ro hTg_mix S (Finset.Subset.refl S) p q ?_ ?_ hcard'
    · refine ⟨by rw [hp_s]; exact hpt, fun i hi hpi => ?_⟩
      have hup : (fun j => if j ∈ S then Function.update p i false j else bits n y0 j) = Function.update p i false := by
        ext j; by_cases hj : j ∈ S
        · simp [hj]
        · have hji : j ≠ i := fun h => by subst h; exact hj hi
          simp only [hj, ite_false, Function.update_of_ne hji]
          exact ((hfix j ((htestF j).2 hj)).1).symm
      rw [hup]; exact hpm i ((htest i).2 hi) hpi
    · refine ⟨by rw [hq_s]; exact hqf, fun i hi hqi => ?_⟩
      have hup : (fun j => if j ∈ S then Function.update q i true j else bits n y0 j) = Function.update q i true := by
        ext j; by_cases hj : j ∈ S
        · simp [hj]
        · have hji : j ≠ i := fun h => by subst h; exact hj hi
          simp only [hj, ite_false, Function.update_of_ne hji]
          exact ((hfix j ((htestF j).2 hj)).2).symm
      rw [hup]; exact hqm i ((htest i).2 hi) hqi

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def posL (v : ℕ) : ℕ := 2 * v
def negL (v : ℕ) : ℕ := 2 * v + 1

theorem sat_pos (v : ℕ) {a : ℕ → Bool} {c : List ℕ} (hv : a v = true) (hm : posL v ∈ c) : ClauseSat a c :=
  ⟨posL v, hm, by unfold litVal posL; rw [Nat.mul_div_right v (by omega), Nat.mul_mod_right]; simp [hv]⟩

theorem sat_neg (v : ℕ) {a : ℕ → Bool} {c : List ℕ} (hv : a v = false) (hm : negL v ∈ c) : ClauseSat a c :=
  ⟨negL v, hm, by
    unfold litVal negL
    have h1 : (2 * v + 1) / 2 = v := by omega
    have h2 : (2 * v + 1) % 2 = 1 := by omega
    rw [h1, h2]; simp [hv]⟩

def mfS (n : ℕ) : ℕ := 2 * n - 1
def mfB (n : ℕ) : ℕ := n * mfS n
def mfRBase (n : ℕ) : ℕ := 1 + 2 * n + 5 * mfB n + mfS n + 2 * (n - 1)

def vOp (g o : ℕ) : ℕ := 1 + 2 * g + o
def vSelA (n g w : ℕ) : ℕ := 1 + 2 * n + g * mfS n + w
def vSelB (n g w : ℕ) : ℕ := 1 + 2 * n + mfB n + g * mfS n + w
def vAGe (n g w : ℕ) : ℕ := 1 + 2 * n + 2 * mfB n + g * mfS n + w
def vBGe (n g w : ℕ) : ℕ := 1 + 2 * n + 3 * mfB n + g * mfS n + w
def vUses (n g w : ℕ) : ℕ := 1 + 2 * n + 4 * mfB n + g * mfS n + w
def vFo2 (n w : ℕ) : ℕ := 1 + 2 * n + 5 * mfB n + w
def vEqB (n g : ℕ) : ℕ := 1 + 2 * n + 5 * mfB n + mfS n + g
def vEqAB (n g : ℕ) : ℕ := 1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g
def vW (n ri g : ℕ) : ℕ := mfRBase n + ri * (3 * n) + g
def vVA (n ri g : ℕ) : ℕ := mfRBase n + ri * (3 * n) + n + g
def vVB (n ri g : ℕ) : ℕ := mfRBase n + ri * (3 * n) + 2 * n + g

def encOp (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun g =>
    [[posL (vOp g 0), posL (vOp g 1)], [negL (vOp g 0), negL (vOp g 1)]]

def encSel (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun g =>
    let W := n + g
    [[posL (vAGe n g 0)], [posL (vBGe n g 0)]] ++
    ((List.range (W - 1)).flatMap fun w =>
      [[negL (vAGe n g (w + 1)), posL (vAGe n g w)],
       [negL (vBGe n g (w + 1)), posL (vBGe n g w)]]) ++
    ((List.range W).flatMap fun w =>
      if w + 1 < W then
        [[negL (vSelA n g w), posL (vAGe n g w)],
         [negL (vSelA n g w), negL (vAGe n g (w + 1))],
         [posL (vSelA n g w), negL (vAGe n g w), posL (vAGe n g (w + 1))],
         [negL (vSelB n g w), posL (vBGe n g w)],
         [negL (vSelB n g w), negL (vBGe n g (w + 1))],
         [posL (vSelB n g w), negL (vBGe n g w), posL (vBGe n g (w + 1))],
         [negL (vAGe n g w), posL (vBGe n g (w + 1))]]
      else
        [[negL (vSelA n g w), posL (vAGe n g w)],
         [posL (vSelA n g w), negL (vAGe n g w)],
         [negL (vSelB n g w), posL (vBGe n g w)],
         [posL (vSelB n g w), negL (vBGe n g w)],
         [negL (vAGe n g w)]]) ++
    ((List.range W).flatMap fun w =>
      [[negL (vSelA n g w), posL (vUses n g w)],
       [negL (vSelB n g w), posL (vUses n g w)],
       [negL (vUses n g w), posL (vSelA n g w), posL (vSelB n g w)]])

def encUsed (n : ℕ) : List (List ℕ) :=
  ((List.range (n - 1)).map fun h =>
    ((List.range (n - (h + 1))).map fun d => posL (vUses n (h + 1 + d) (n + h)))) ++
  [[posL (vSelB n (n - 1) (2 * n - 2))]] ++
  ((List.range n).map fun i => (List.range n).map fun g => posL (vUses n g i))

def encFo2 (n : ℕ) (allowIn : List ℕ) (allowGate : Bool) : List (List ℕ) :=
  ((List.range (mfS n)).flatMap fun w =>
    let sg := if w < n then 0 else w - n + 1
    let isAl := if w < n then allowIn.contains w else allowGate
    if !isAl then
      [[negL (vFo2 n w)]] ++
      ((List.range (n - sg)).flatMap fun d1 =>
        let g1 := sg + d1
        (List.range (n - (g1 + 1))).map fun d2 =>
          [negL (vUses n g1 w), negL (vUses n (g1 + 1 + d2) w)])
    else
      (List.range (n - sg)).flatMap fun d1 =>
        let g1 := sg + d1
        (List.range (n - (g1 + 1))).flatMap fun d2 =>
          let g2 := g1 + 1 + d2
          [[negL (vUses n g1 w), negL (vUses n g2 w), posL (vFo2 n w)]] ++
          ((List.range (n - (g2 + 1))).map fun d3 =>
            [negL (vUses n g1 w), negL (vUses n g2 w), negL (vUses n (g2 + 1 + d3) w)])) ++
  ((List.range (mfS n)).flatMap fun w1 =>
    (List.range (mfS n - (w1 + 1))).map fun d =>
      [negL (vFo2 n w1), negL (vFo2 n (w1 + 1 + d))])

def encColex (n : ℕ) : List (List ℕ) :=
  (List.range (n - 1)).flatMap fun g =>
    let W := n + g
    ((List.range (W - 1)).map fun d => [negL (vBGe n g (1 + d)), posL (vBGe n (g + 1) (1 + d))]) ++
    ((List.range W).map fun v => [negL (vSelB n g v), negL (vSelB n (g + 1) v), posL (vEqB n g)]) ++
    ((List.range (W - 1)).map fun d => [negL (vEqB n g), negL (vAGe n g (1 + d)), posL (vAGe n (g + 1) (1 + d))]) ++
    ((List.range W).map fun u => [negL (vEqB n g), negL (vSelA n g u), negL (vSelA n (g + 1) u), posL (vEqAB n g)]) ++
    [[negL (vEqAB n g), posL (vOp g 0)], [negL (vEqAB n g), posL (vOp (g + 1) 1)]]

def encS1 (n : ℕ) : List (List ℕ) :=
  (List.range (n - 1)).flatMap fun h =>
    (List.range (n - (h + 1))).flatMap fun d =>
      let g := h + 1 + d
      (List.range (n + h)).map fun a =>
        [negL (vUses n h a), negL (vSelA n g a), negL (vSelB n g (n + h))]

def encAssoc (n : ℕ) : List (List ℕ) :=
  (List.range (n - 1)).flatMap fun h =>
    (List.range (n - (h + 1))).flatMap fun d =>
      let g := h + 1 + d
      let others := ((List.range (n - (h + 1))).filterMap fun d' =>
        let gp := h + 1 + d'
        if gp != g then some (posL (vUses n gp (n + h))) else none)
      (List.range (n + h - 1)).flatMap fun a =>
        [[negL (vOp h 0), negL (vOp g 0), negL (vSelB n g (n + h)), negL (vSelA n g a), negL (vBGe n h (a + 1))] ++ others,
         [negL (vOp h 1), negL (vOp g 1), negL (vSelB n g (n + h)), negL (vSelA n g a), negL (vBGe n h (a + 1))] ++ others]

def encSym (n : ℕ) (symPairs : List (ℕ × ℕ)) : List (List ℕ) :=
  symPairs.flatMap fun p =>
    (List.range n).map fun g =>
      [negL (vUses n g p.2)] ++ ((List.range (g + 1)).map fun gp => posL (vUses n gp p.1))

def encRows (n : ℕ) (hFun : ℕ → Bool) (rows : List ℕ) : List (List ℕ) :=
  (List.range rows.length).flatMap fun ri =>
    let r := rows.getD ri 0
    ((List.range n).flatMap fun g =>
      ((List.range n).flatMap fun u =>
        if r.testBit u then
          [[negL (vSelA n g u), posL (vVA n ri g)], [negL (vSelB n g u), posL (vVB n ri g)]]
        else
          [[negL (vSelA n g u), negL (vVA n ri g)], [negL (vSelB n g u), negL (vVB n ri g)]]) ++
      ((List.range g).flatMap fun h =>
        let u := n + h
        [[negL (vSelA n g u), negL (vVA n ri g), posL (vW n ri h)],
         [negL (vSelA n g u), posL (vVA n ri g), negL (vW n ri h)],
         [negL (vSelB n g u), negL (vVB n ri g), posL (vW n ri h)],
         [negL (vSelB n g u), posL (vVB n ri g), negL (vW n ri h)]]) ++
      [[negL (vOp g 0), negL (vW n ri g), posL (vVA n ri g)],
       [negL (vOp g 0), negL (vW n ri g), posL (vVB n ri g)],
       [negL (vOp g 0), posL (vW n ri g), negL (vVA n ri g), negL (vVB n ri g)],
       [negL (vOp g 1), posL (vW n ri g), negL (vVA n ri g)],
       [negL (vOp g 1), posL (vW n ri g), negL (vVB n ri g)],
       [negL (vOp g 1), negL (vW n ri g), posL (vVA n ri g), posL (vVB n ri g)]]) ++
    [if hFun r then [posL (vW n ri (n - 1))] else [negL (vW n ri (n - 1))]]

def encMonoFO2 (n : ℕ) (hFun : ℕ → Bool) (rows : List ℕ) (allowIn : List ℕ)
    (allowGate : Bool) (symPairs : List (ℕ × ℕ)) : List (List ℕ) :=
  encOp n ++ encSel n ++ encUsed n ++ encFo2 n allowIn allowGate ++
  encColex n ++ encS1 n ++ encAssoc n ++ encSym n symPairs ++ encRows n hFun rows

-- Helper: gateApply is commutative for op ≠ 2
theorem gateApply_comm {o : Fin 3} (ho : o ≠ 2) (a b : Bool) : gateApply o a b = gateApply o b a := by
  unfold gateApply
  split_ifs with h0 h1
  · exact Bool.and_comm a b
  · exact Bool.or_comm a b
  · exact False.elim (fin3_exhaust h0 h1 ho)

-- Helper: monotone foldl preserving notCount = 0
theorem foldl_append_mono (gs : List Gate) (n : ℕ)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ (m : ℕ) (D : CDag n m) (env : List (Bool ⊕ ℕ)),
      m ≤ gs.length ∧ notCount D = 0 ∧ env.length = n + gs.length ∧ (∀ v ∈ env, ValOk n m v) ∧
      (∀ x : Fin n → Bool, ∀ i, evalWireVal D x (env.getD i (Sum.inl false)) =
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨0, ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩,
      (List.range n).map Sum.inr, le_rfl, rfl, by simp, ?_, ?_⟩
    · intro v hv; simp only [List.mem_map, List.mem_range] at hv; obtain ⟨i, hi, rfl⟩ := hv; simpa [ValOk] using hi
    · intro x i; simp only [List.foldl_nil]
      by_cases hi : i < n
      · have h1 : ((List.range n).map Sum.inr).getD i (Sum.inl false) = Sum.inr i := by simp [List.getD_eq_getElem?_getD, hi]
        rw [h1]; simp [evalWireVal, CDag.evalK, hi, List.getD_eq_getElem?_getD]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]; rfl
  | append_singleton gs g ih =>
    have hgs0 : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (List.mem_append_left _ hg')
    have hg := hgs g (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨m, D, env, hm, hno0, hlen, hok, hev⟩ := ih hgs0
    have hno_all : ∀ j : Fin m, D.op j ≠ 2 := fun j hj => by have : 0 < notCount D := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
    have step_fold : ∀ (x : Fin n → Bool) (i : ℕ),
        ((gs ++ [g]).foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false =
        if i = n + gs.length then g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))
        else evalWireVal D x (env.getD i (Sum.inl false)) := by
      intro x i; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set W := gs.foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)
      have hWlen : W.length = n + gs.length := by rw [wires_fold_len, List.length_ofFn]
      have hmap : (g.inputs.map fun idx => W.getD idx false) = (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false))) :=
        List.map_congr_left fun idx _ => (hev x idx).symm
      rw [hmap]; split_ifs with hi
      · subst hi; rw [← hWlen]; simp
      · by_cases hlt : i < W.length
        · rw [List.getD_append _ _ _ _ hlt, hev x i]
        · have h1 : (W ++ [g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))]).getD i false = false :=
            List.getD_eq_default _ _ (by simp [hWlen]; omega)
          have h2 : W.getD i false = false := List.getD_eq_default _ _ (by omega)
          rw [h1, hev x i, h2]
    have getOk : ∀ idx, ValOk n m (env.getD idx (Sum.inl false)) := fun idx => by
      by_cases hlt : idx < env.length
      · rw [List.getD_eq_getElem _ _ hlt]; exact hok _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (by omega)]; trivial
    have mkNoGate : ∀ v : Bool ⊕ ℕ, ValOk n m v →
        (∀ x : Fin n → Bool, evalWireVal D x v = g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))) →
        ∃ (m' : ℕ) (D' : CDag n m') (env' : List (Bool ⊕ ℕ)), m' ≤ (gs ++ [g]).length ∧ notCount D' = 0 ∧
          env'.length = n + (gs ++ [g]).length ∧ (∀ u ∈ env', ValOk n m' u) ∧
          (∀ x : Fin n → Bool, ∀ i, evalWireVal D' x (env'.getD i (Sum.inl false)) =
            ((gs ++ [g]).foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false) := by
      intro v hv heq
      refine ⟨m, D, env ++ [v], by simp; omega, hno0, by simp [hlen]; omega, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact hok u hu
        · rw [List.mem_singleton.1 hu]; exact hv
      · intro x i; rw [step_fold x i]; split_ifs with hi
        · subst hi; rw [← hlen]; simp [heq x]
        · by_cases hlt : i < env.length
          · rw [List.getD_append _ _ _ _ hlt]
          · rw [List.getD_eq_default _ _ (by simp [hlen]; omega), List.getD_eq_default _ _ (by omega)]
    have mkOneGate : ∀ (o : Fin 3) (ho2 : o ≠ 2) (a b : ℕ) (ha : a < n + m) (hb : b < n + m) (hab : a < b),
        (∀ x : Fin n → Bool, gateApply o (D.evalK x m a) (D.evalK x m b) =
          g.op.eval (g.inputs.map fun idx => evalWireVal D x (env.getD idx (Sum.inl false)))) →
        ∃ (m' : ℕ) (D' : CDag n m') (env' : List (Bool ⊕ ℕ)), m' ≤ (gs ++ [g]).length ∧ notCount D' = 0 ∧
          env'.length = n + (gs ++ [g]).length ∧ (∀ u ∈ env', ValOk n m' u) ∧
          (∀ x : Fin n → Bool, ∀ i, evalWireVal D' x (env'.getD i (Sum.inl false)) =
            ((gs ++ [g]).foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) (List.ofFn x)).getD i false) := by
      intro o ho2 a b ha hb hab heq
      let D' := D.snoc o a b ha hb (Or.inr ⟨ho2, hab⟩)
      have hno' : notCount D' = 0 := by
        unfold notCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj; dsimp [D', CDag.snoc] at hj; split_ifs at hj with hjm
        · exact hno_all ⟨j.val, hjm⟩ hj
        · exact ho2 hj
      refine ⟨m + 1, D', env ++ [Sum.inr (n + m)], by simp; omega, hno', by simp [hlen]; omega, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact valOk_mono (by omega) (hok u hu)
        · rw [List.mem_singleton.1 hu]; dsimp [ValOk]; omega
      · intro x i; rw [step_fold x i]; split_ifs with hi
        · subst hi
          have hget : (env ++ [Sum.inr (n + m)]).getD (n + gs.length) (Sum.inl false) = Sum.inr (n + m) := by rw [← hlen]; simp
          rw [hget]; change D'.evalK x (m + 1) (n + m) = _
          rw [CDag.evalK_gate D' x ⟨m, by omega⟩]
          have hsn1 : D'.op ⟨m, by omega⟩ = o := by simp [D', CDag.snoc]
          have hsn2 : D'.s1 ⟨m, by omega⟩ = a := by simp [D', CDag.snoc]
          have hsn3 : D'.s2 ⟨m, by omega⟩ = b := by simp [D', CDag.snoc]
          rw [hsn1, hsn2, hsn3, CDag.evalK_ne D' x (by omega), CDag.evalK_snoc D o a b ha hb _ x m le_rfl,
              CDag.evalK_ne D' x (by omega), CDag.evalK_snoc D o a b ha hb _ x m le_rfl]
          exact heq x
        · by_cases hlt : i < env.length
          · rw [List.getD_append _ _ _ _ hlt]; exact evalWireVal_snoc D o a b ha hb _ x (getOk i)
          · rw [List.getD_eq_default _ _ (by simp [hlen]; omega), List.getD_eq_default _ _ (by omega)]; rfl
    rcases g with ⟨gop, gins⟩; dsimp only at hg; rcases hg with ⟨hop, hglen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl
    · rcases gins with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, l⟩⟩⟩
      · exact mkNoGate (Sum.inl true) trivial (fun _ => rfl)
      · exact mkNoGate (env.getD i1 (Sum.inl false)) (getOk i1) (fun x => by simp [GateOp.eval])
      · have ok1 := getOk i1; have ok2 := getOk i2
        cases hv1 : env.getD i1 (Sum.inl false) with
        | inl b1 =>
          cases b1
          · exact mkNoGate (Sum.inl false) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
          · exact mkNoGate (env.getD i2 (Sum.inl false)) ok2 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
        | inr w1 =>
          rw [hv1] at ok1; dsimp [ValOk] at ok1
          cases hv2 : env.getD i2 (Sum.inl false) with
          | inl b2 =>
            cases b2
            · exact mkNoGate (Sum.inl false) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
          | inr w2 =>
            rw [hv2] at ok2; dsimp [ValOk] at ok2
            rcases lt_trichotomy w1 w2 with hlt | heq | hgt
            · exact mkOneGate 0 (by decide) w1 w2 ok1 ok2 hlt (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal])
            · subst heq; exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkOneGate 0 (by decide) w2 w1 ok2 ok1 hgt (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal, Bool.and_comm])
      · simp at hglen
    · rcases gins with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, l⟩⟩⟩
      · exact mkNoGate (Sum.inl false) trivial (fun _ => rfl)
      · exact mkNoGate (env.getD i1 (Sum.inl false)) (getOk i1) (fun x => by simp [GateOp.eval])
      · have ok1 := getOk i1; have ok2 := getOk i2
        cases hv1 : env.getD i1 (Sum.inl false) with
        | inl b1 =>
          cases b1
          · exact mkNoGate (env.getD i2 (Sum.inl false)) ok2 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
          · exact mkNoGate (Sum.inl true) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1]; simp [GateOp.eval, evalWireVal])
        | inr w1 =>
          rw [hv1] at ok1; dsimp [ValOk] at ok1
          cases hv2 : env.getD i2 (Sum.inl false) with
          | inl b2 =>
            cases b2
            · exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkNoGate (Sum.inl true) trivial (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv2]; simp [GateOp.eval, evalWireVal])
          | inr w2 =>
            rw [hv2] at ok2; dsimp [ValOk] at ok2
            rcases lt_trichotomy w1 w2 with hlt | heq | hgt
            · exact mkOneGate 1 (by decide) w1 w2 ok1 ok2 hlt (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal])
            · subst heq; exact mkNoGate (Sum.inr w1) ok1 (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, evalWireVal])
            · exact mkOneGate 1 (by decide) w2 w1 ok2 ok1 hgt (fun x => by dsimp only; simp only [List.map_cons, List.map_nil]; rw [hv1, hv2]; simp [GateOp.eval, gateApply, evalWireVal, Bool.or_comm])
      · simp at hglen

theorem cdag_elim_equiv_gate {n : ℕ} {h : (Fin n → Bool) → Bool} (M : CDag n n)
    (hn : 2 ≤ n) (hno0 : notCount M = 0) (hM : ∀ x, M.eval x = h x) (hess : ∀ i : Fin n, Ess h i)
    (g : Fin n) (target : ℕ) (htgt : target < n + g.val)
    (heq : ∀ x, M.evalK x n (n + g.val) = M.evalK x n target) :
    ∃ m' < n, ∃ M' : CDag n m', notCount M' = 0 ∧ ∀ x, M'.eval x = h x := by
  have hno : ∀ j : Fin n, M.op j ≠ 2 := fun j hj => by have : 0 < notCount M := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
  let remap (w : ℕ) : ℕ := if w < n + g.val then w else if w = n + g.val then target else w - 1
  let gs : List Gate := (List.finRange (n - 1)).map fun j =>
    let j' : Fin n := if hj : j.val < g.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    let gop := if M.op j' = 0 then GateOp.and else GateOp.or
    Gate.mk gop [remap (M.s1 j'), remap (M.s2 j')]
  have hgs : ∀ gm ∈ gs, gm.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gm.inputs.length ≤ 2 := by
    intro gm hgm; simp only [gs, List.mem_map] at hgm; obtain ⟨j, _, rfl⟩ := hgm
    refine ⟨?_, by simp⟩; dsimp only; split_ifs <;> simp
  have hfold_eq : ∀ (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n - 1) (w : ℕ) (hw : w < n + k),
      ((gs.take k).foldl (fun acc gm => acc ++ [gm.op.eval (gm.inputs.map fun idx => acc.getD idx false)])
        (List.ofFn x)).getD w false =
      M.evalK x n (if w < n + g.val then w else w + 1) := by
    intro x k; induction k with
    | zero =>
      intro _ w hw
      have hwn : w < n := by omega
      have hwg : w < n + g.val := by omega
      simp only [List.take_zero, List.foldl_nil, hwg, ite_true, CDag.evalK_in M x hwn,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, hwn, dite_true, Option.getD_some]
    | succ k ih =>
      intro hk w hw
      have hglen : gs.length = n - 1 := by simp [gs]
      have hklt : k < gs.length := by omega
      have htake : gs.take (k + 1) = gs.take k ++ [gs[k]] := List.take_succ_eq_append_getElem hklt
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set W := (gs.take k).foldl (fun acc gm => acc ++ [gm.op.eval (gm.inputs.map fun idx => acc.getD idx false)]) (List.ofFn x)
      have hWlen : W.length = n + k := by rw [wires_fold_len, List.length_ofFn, List.length_take]; omega
      by_cases hwk : w = n + k
      · subst hwk
        have hget : (W ++ [gs[k].op.eval (gs[k].inputs.map fun idx => W.getD idx false)]).getD (n + k) false =
            gs[k].op.eval (gs[k].inputs.map fun idx => W.getD idx false) := by rw [← hWlen]; simp
        rw [hget]
        have hgk : gs[k] =
            let j' : Fin n := if hj : k < g.val then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩
            Gate.mk (if M.op j' = 0 then GateOp.and else GateOp.or) [remap (M.s1 j'), remap (M.s2 j')] := by
          simp [gs]
        rw [hgk]; dsimp only; simp only [List.map_cons, List.map_nil]
        have hrem : ∀ u, u < n + (if k < g.val then k else k + 1) → W.getD (remap u) false = M.evalK x n u := by
          intro u hu
          have hru_lt : remap u < n + k := by
            by_cases hkg : k < g.val
            · simp only [hkg, ite_true] at hu; dsimp [remap]; split_ifs <;> omega
            · simp only [hkg, ite_false] at hu; dsimp [remap]; split_ifs <;> omega
          rw [ih (by omega) (remap u) hru_lt]
          by_cases h1 : u < n + g.val
          · have hr : remap u = u := by simp [remap, h1]
            rw [hr]; simp [h1]
          · by_cases h2 : u = n + g.val
            · subst h2; have hr : remap (n + g.val) = target := by simp [remap]
              rw [hr]; simp [htgt, (heq x).symm]
            · have hr : remap u = u - 1 := by simp [remap, h1, h2]
              have hge : ¬ (u - 1 < n + g.val) := by omega
              rw [hr]; simp [hge, show u - 1 + 1 = u by omega]
        by_cases hkg : k < g.val
        · have h1 := hrem (M.s1 ⟨k, by omega⟩) (by simpa [hkg] using M.hs1 ⟨k, by omega⟩)
          have h2 := hrem (M.s2 ⟨k, by omega⟩) (by simpa [hkg] using M.hs2 ⟨k, by omega⟩)
          simp only [hkg, dite_true, show n + k < n + g.val by omega, ite_true]
          rw [h1, h2, CDag.evalK_gate M x ⟨k, by omega⟩]
          by_cases ho : M.op ⟨k, by omega⟩ = 0
          · simp [ho, GateOp.eval, gateApply]
          · have ho1 : M.op ⟨k, by omega⟩ = 1 := fin3_eq_one ho (hno ⟨k, by omega⟩)
            simp [ho1, GateOp.eval, gateApply]
        · have h1 := hrem (M.s1 ⟨k + 1, by omega⟩) (by simpa [hkg] using M.hs1 ⟨k + 1, by omega⟩)
          have h2 := hrem (M.s2 ⟨k + 1, by omega⟩) (by simpa [hkg] using M.hs2 ⟨k + 1, by omega⟩)
          simp only [hkg, dite_false, show ¬ (n + k < n + g.val) by omega, ite_false, show n + k + 1 = n + (k + 1) by omega]
          rw [h1, h2, CDag.evalK_gate M x ⟨k + 1, by omega⟩]
          by_cases ho : M.op ⟨k + 1, by omega⟩ = 0
          · simp [ho, GateOp.eval, gateApply]
          · have ho1 : M.op ⟨k + 1, by omega⟩ = 1 := fin3_eq_one ho (hno ⟨k + 1, by omega⟩)
            simp [ho1, GateOp.eval, gateApply]
      · rw [List.getD_append _ _ _ _ (by omega)]; exact ih (by omega) w (by omega)
  obtain ⟨m, D, env, hm, hnoD, _, hok, hwire⟩ := foldl_append_mono gs n hgs
  have hglen : gs.length = n - 1 := by simp [gs]
  let outW := if g.val = n - 1 then target else 2 * n - 2
  have hout_lt : outW < n + (n - 1) := by dsimp [outW]; split_ifs <;> omega
  have hout_ev : ∀ x, evalWireVal D x (env.getD outW (Sum.inl false)) = h x := fun x => by
    rw [hwire x outW]
    have htake_all : gs.take (n - 1) = gs := List.take_of_length_le (by omega)
    have hf := hfold_eq x (n - 1) le_rfl outW hout_lt
    rw [htake_all] at hf; rw [hf, ← hM x, CDag.eval]
    by_cases hgl : g.val = n - 1
    · have ho : outW = target := by simp [outW, hgl]
      rw [ho, show (if target < n + g.val then target else target + 1) = target by simp [htgt]]
      rw [← heq x, show n + n - 1 = n + g.val by omega]
    · have ho : outW = 2 * n - 2 := by simp [outW, hgl]
      have hge : ¬ (2 * n - 2 < n + g.val) := by omega
      rw [ho, show (if 2 * n - 2 < n + g.val then 2 * n - 2 else 2 * n - 2 + 1) = 2 * n - 2 + 1 by simp [hge]]
      rw [show 2 * n - 2 + 1 = n + n - 1 by omega]
  have hgetOk : ValOk n m (env.getD outW (Sum.inl false)) := by
    by_cases hlt : outW < env.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hok _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  cases hv : env.getD outW (Sum.inl false) with
  | inl b =>
    exfalso; obtain ⟨x, hx⟩ := hess ⟨0, by omega⟩
    have h1 : h x = b := by have := hout_ev x; rw [hv] at this; exact this.symm
    have h2 : h (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))) = b := by
      have := hout_ev (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))); rw [hv] at this; exact this.symm
    exact hx (h1.trans h2.symm)
  | inr w =>
    rw [hv] at hgetOk; dsimp [ValOk] at hgetOk
    by_cases hwn : w < n
    · exfalso
      let j : Fin n := if w = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hjne : j.val ≠ w := by dsimp [j]; split_ifs with hw0 <;> dsimp <;> omega
      obtain ⟨x, hx⟩ := hess j
      have h1 : h x = x ⟨w, hwn⟩ := by have := hout_ev x; rw [hv] at this; exact this.symm.trans (CDag.evalK_in D x hwn)
      have h2 : h (Function.update x j (!(x j))) = Function.update x j (!(x j)) ⟨w, hwn⟩ := by
        have := hout_ev (Function.update x j (!(x j))); rw [hv] at this; exact this.symm.trans (CDag.evalK_in D _ hwn)
      have h3 : Function.update x j (!(x j)) ⟨w, hwn⟩ = x ⟨w, hwn⟩ :=
        Function.update_of_ne (by intro he; exact hjne (congrArg Fin.val he).symm) _ _
      exact hx (h1.trans (h2.trans h3).symm)
    · refine ⟨w - n + 1, by omega, D.take (w - n + 1) (by omega), ?_, ?_⟩
      · unfold notCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj; have hj' : D.op ⟨j.val, by omega⟩ = 2 := hj
        have : 0 < notCount D := Finset.card_pos.2 ⟨⟨j.val, by omega⟩, by simp [hj']⟩; omega
      · intro x; dsimp [CDag.eval]
        rw [show n + (w - n) = w by omega, CDag.evalK_take D (w - n + 1) (by omega) x (w - n + 1) le_rfl,
            ← CDag.evalK_ge D x (k₁ := w - n + 1) (k₂ := m) (by omega) (by omega)]
        have := hout_ev x; rw [hv] at this; exact this

-- Colex key & word
def colexB (n : ℕ) : ℕ := 2 * (2 * n) * (2 * n)

def colexKey (n : ℕ) (M : CDag n n) (g : ℕ) : ℕ :=
  if hg : g < n then M.s2 ⟨g, hg⟩ * (4 * n) + M.s1 ⟨g, hg⟩ * 2 + (M.op ⟨g, hg⟩).val else 0

def colexWord (n : ℕ) (M : CDag n n) : ℕ :=
  lexWord (colexB n) (colexKey n M) n

theorem colexKey_lt {n : ℕ} (M : CDag n n) (hno : ∀ j : Fin n, M.op j ≠ 2) {g : ℕ} (hg : g < n) :
    colexKey n M g < colexB n := by
  simp only [colexKey, hg, dite_true, colexB]
  have h1 := M.hs1 ⟨g, hg⟩; have h2 := M.hs2 ⟨g, hg⟩
  have h3 : (M.op ⟨g, hg⟩).val < 2 := by
    have := (M.op ⟨g, hg⟩).isLt; have hne : (M.op ⟨g, hg⟩).val ≠ 2 := fun h => hno ⟨g, hg⟩ (Fin.ext h); omega
  have hmul : M.s2 ⟨g, hg⟩ * (4 * n) + 4 * n ≤ (2 * n) * (4 * n) := by
    have : M.s2 ⟨g, hg⟩ + 1 ≤ 2 * n := by omega
    calc M.s2 ⟨g, hg⟩ * (4 * n) + 4 * n = (M.s2 ⟨g, hg⟩ + 1) * (4 * n) := by ring
      _ ≤ (2 * n) * (4 * n) := Nat.mul_le_mul_right _ this
  have hring : (2 * n) * (4 * n) = 2 * (2 * n) * (2 * n) := by ring
  omega

-- 1. Swap adjacent independent gates (using min/max on later readers to guarantee s1 < s2!)
def tswW (n g w : ℕ) : ℕ := if w = n + g then n + g + 1 else if w = n + g + 1 then n + g else w

theorem tswW_inj (n g : ℕ) : Function.Injective (tswW n g) := fun a b h => by
  unfold tswW at h; split_ifs at h <;> omega

def CDag.swapAdj {n : ℕ} (M : CDag n n) (hno : ∀ j : Fin n, M.op j ≠ 2)
    (g : ℕ) (hg : g + 1 < n) (hs2 : M.s2 ⟨g + 1, hg⟩ < n + g) : CDag n n where
  op j := if j.val = g then M.op ⟨g + 1, hg⟩ else if j.val = g + 1 then M.op ⟨g, by omega⟩ else M.op j
  s1 j := if j.val = g then M.s1 ⟨g + 1, hg⟩ else if j.val = g + 1 then M.s1 ⟨g, by omega⟩
          else if g + 1 < j.val then min (tswW n g (M.s1 j)) (tswW n g (M.s2 j)) else M.s1 j
  s2 j := if j.val = g then M.s2 ⟨g + 1, hg⟩ else if j.val = g + 1 then M.s2 ⟨g, by omega⟩
          else if g + 1 < j.val then max (tswW n g (M.s1 j)) (tswW n g (M.s2 j)) else M.s2 j
  hs1 j := by
    have h1g1 : M.s1 ⟨g + 1, hg⟩ < n + g := by
      rcases M.hord ⟨g + 1, hg⟩ with ⟨h2, _⟩ | ⟨_, hlt⟩
      · exact absurd h2 (hno _)
      · omega
    split_ifs with h1 h2 h3
    · omega
    · have : M.s1 ⟨g, by omega⟩ < n + g := M.hs1 ⟨g, by omega⟩; omega
    · apply min_lt_iff.2; left; unfold tswW; have := M.hs1 j; split_ifs <;> omega
    · exact M.hs1 j
  hs2 j := by
    split_ifs with h1 h2 h3
    · omega
    · have : M.s2 ⟨g, by omega⟩ < n + g := M.hs2 ⟨g, by omega⟩; omega
    · apply max_lt_iff.2; constructor <;> (unfold tswW; first | (have := M.hs1 j; split_ifs <;> omega) | (have := M.hs2 j; split_ifs <;> omega))
    · exact M.hs2 j
  hord j := by
    right; constructor
    · split_ifs with h1 h2
      · exact hno ⟨g + 1, hg⟩
      · exact hno ⟨g, by omega⟩
      · exact hno j
    · have hord_lt : ∀ i : Fin n, M.s1 i < M.s2 i := fun i => by
        rcases M.hord i with ⟨h2, _⟩ | ⟨_, hlt⟩
        · exact absurd h2 (hno i)
        · exact hlt
      split_ifs with h1 h2 h3
      · exact hord_lt ⟨g + 1, hg⟩
      · exact hord_lt ⟨g, by omega⟩
      · have hne : tswW n g (M.s1 j) ≠ tswW n g (M.s2 j) := fun he => by have := tswW_inj n g he; have := hord_lt j; omega
        omega
      · exact hord_lt j

theorem CDag.notCount_swapAdj {n : ℕ} (M : CDag n n) (hno : ∀ j : Fin n, M.op j ≠ 2)
    (g : ℕ) (hg : g + 1 < n) (hs2 : M.s2 ⟨g + 1, hg⟩ < n + g) :
    notCount (M.swapAdj hno g hg hs2) = 0 := by
  unfold notCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj; dsimp [CDag.swapAdj] at hj; split_ifs at hj
  · exact hno ⟨g + 1, hg⟩ hj
  · exact hno ⟨g, by omega⟩ hj
  · exact hno j hj

theorem CDag.evalK_swapAdj {n : ℕ} (M : CDag n n) (hno : ∀ j : Fin n, M.op j ≠ 2)
    (g : ℕ) (hg : g + 1 < n) (hs2 : M.s2 ⟨g + 1, hg⟩ < n + g) (x : Fin n → Bool) :
    ∀ k ≤ n, ∀ w < n + k,
      (M.swapAdj hno g hg hs2).evalK x k w =
        if k ≤ g then M.evalK x n w
        else if k = g + 1 then (if w = n + g then M.evalK x n (n + g + 1) else M.evalK x n w)
        else M.evalK x n (tswW n g w) := by
  have h1g1 : M.s1 ⟨g + 1, hg⟩ < n + g := by
    rcases M.hord ⟨g + 1, hg⟩ with ⟨h2, _⟩ | ⟨_, hlt⟩
    · exact absurd h2 (hno _)
    · omega
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hwn : w < n := by omega
    simp only [Nat.zero_le, ite_true, CDag.evalK_in _ x hwn]
  | succ k ih =>
    intro hk w hw
    have hkn : k < n := by omega
    by_cases hwk : w = n + k
    · subst hwk
      have hgate := CDag.evalK_gate (M.swapAdj hno g hg hs2) x ⟨k, hkn⟩
      rw [CDag.evalK_ge (M.swapAdj hno g hg hs2) x (k₁ := k + 1) (k₂ := n) (by omega) hk] at hgate
      rw [hgate]
      have h1 := CDag.evalK_ge (M.swapAdj hno g hg hs2) x (k₁ := k) (k₂ := n) ((M.swapAdj hno g hg hs2).hs1 ⟨k, hkn⟩) (by omega)
      have h2 := CDag.evalK_ge (M.swapAdj hno g hg hs2) x (k₁ := k) (k₂ := n) ((M.swapAdj hno g hg hs2).hs2 ⟨k, hkn⟩) (by omega)
      rw [h1, h2, ih (by omega) _ ((M.swapAdj hno g hg hs2).hs1 ⟨k, hkn⟩), ih (by omega) _ ((M.swapAdj hno g hg hs2).hs2 ⟨k, hkn⟩)]
      by_cases hkg : k < g
      · have hs1e : (M.swapAdj hno g hg hs2).s1 ⟨k, hkn⟩ = M.s1 ⟨k, hkn⟩ := by simp [CDag.swapAdj, show k ≠ g by omega, show k ≠ g + 1 by omega, show ¬ (g + 1 < k) by omega]
        have hs2e : (M.swapAdj hno g hg hs2).s2 ⟨k, hkn⟩ = M.s2 ⟨k, hkn⟩ := by simp [CDag.swapAdj, show k ≠ g by omega, show k ≠ g + 1 by omega, show ¬ (g + 1 < k) by omega]
        have hope : (M.swapAdj hno g hg hs2).op ⟨k, hkn⟩ = M.op ⟨k, hkn⟩ := by simp [CDag.swapAdj, show k ≠ g by omega, show k ≠ g + 1 by omega]
        simp only [show k ≤ g by omega, show k + 1 ≤ g by omega, ite_true, hs1e, hs2e, hope]
        exact (CDag.evalK_gate M x ⟨k, hkn⟩).symm
      · by_cases hkeq : k = g
        · subst hkeq
          have hs1e : (M.swapAdj hno k hg hs2).s1 ⟨k, hkn⟩ = M.s1 ⟨k + 1, hg⟩ := by simp [CDag.swapAdj]
          have hs2e : (M.swapAdj hno k hg hs2).s2 ⟨k, hkn⟩ = M.s2 ⟨k + 1, hg⟩ := by simp [CDag.swapAdj]
          have hope : (M.swapAdj hno k hg hs2).op ⟨k, hkn⟩ = M.op ⟨k + 1, hg⟩ := by simp [CDag.swapAdj]
          simp only [le_rfl, show ¬ (k + 1 ≤ k) by omega, ite_true, ite_false, hs1e, hs2e, hope]
          have := (CDag.evalK_gate M x ⟨k + 1, hg⟩).symm
          simpa [show n + (k + 1) = n + k + 1 by omega] using this
        · by_cases hkg1 : k = g + 1
          · subst hkg1
            have hs1e : (M.swapAdj hno g hg hs2).s1 ⟨g + 1, hkn⟩ = M.s1 ⟨g, by omega⟩ := by simp [CDag.swapAdj]
            have hs2e : (M.swapAdj hno g hg hs2).s2 ⟨g + 1, hkn⟩ = M.s2 ⟨g, by omega⟩ := by simp [CDag.swapAdj]
            have hope : (M.swapAdj hno g hg hs2).op ⟨g + 1, hkn⟩ = M.op ⟨g, by omega⟩ := by simp [CDag.swapAdj]
            have hne1 : M.s1 ⟨g, by omega⟩ ≠ n + g := by have : M.s1 ⟨g, by omega⟩ < n + g := M.hs1 ⟨g, by omega⟩; omega
            have hne2 : M.s2 ⟨g, by omega⟩ ≠ n + g := by have : M.s2 ⟨g, by omega⟩ < n + g := M.hs2 ⟨g, by omega⟩; omega
            simp only [show ¬ (g + 1 ≤ g) by omega, show ¬ (g + 1 + 1 ≤ g) by omega, show ¬ (g + 1 + 1 = g + 1) by omega,
              ite_true, ite_false, hs1e, hs2e, hope, hne1, hne2]
            have hts : tswW n g (n + (g + 1)) = n + g := by unfold tswW; split_ifs <;> omega
            rw [hts]; exact (CDag.evalK_gate M x ⟨g, by omega⟩).symm
          · have hgt : g + 1 < k := by omega
            have hs1e : (M.swapAdj hno g hg hs2).s1 ⟨k, hkn⟩ = min (tswW n g (M.s1 ⟨k, hkn⟩)) (tswW n g (M.s2 ⟨k, hkn⟩)) := by
              simp [CDag.swapAdj, show k ≠ g by omega, show k ≠ g + 1 by omega, hgt]
            have hs2e : (M.swapAdj hno g hg hs2).s2 ⟨k, hkn⟩ = max (tswW n g (M.s1 ⟨k, hkn⟩)) (tswW n g (M.s2 ⟨k, hkn⟩)) := by
              simp [CDag.swapAdj, show k ≠ g by omega, show k ≠ g + 1 by omega, hgt]
            have hope : (M.swapAdj hno g hg hs2).op ⟨k, hkn⟩ = M.op ⟨k, hkn⟩ := by
              simp [CDag.swapAdj, show k ≠ g by omega, show k ≠ g + 1 by omega]
            simp only [show ¬ (k ≤ g) by omega, show ¬ (k = g + 1) by omega, show ¬ (k + 1 ≤ g) by omega,
              show ¬ (k + 1 = g + 1) by omega, ite_false, hs1e, hs2e, hope]
            have hinv : ∀ u, tswW n g (tswW n g u) = u := fun u => by unfold tswW; split_ifs <;> omega
            have htsw_k : tswW n g (n + k) = n + k := by unfold tswW; split_ifs <;> omega
            rw [htsw_k, CDag.evalK_gate M x ⟨k, hkn⟩]
            by_cases hle : tswW n g (M.s1 ⟨k, hkn⟩) ≤ tswW n g (M.s2 ⟨k, hkn⟩)
            · rw [min_eq_left hle, max_eq_right hle, hinv, hinv]
            · have hle' : tswW n g (M.s2 ⟨k, hkn⟩) ≤ tswW n g (M.s1 ⟨k, hkn⟩) := by omega
              rw [min_eq_right hle', max_eq_left hle', hinv, hinv, gateApply_comm (hno ⟨k, hkn⟩)]
    · rw [CDag.evalK_ne _ x hwk, ih (by omega) w (by omega)]
      by_cases hkg : k < g
      · simp only [show k ≤ g by omega, show k + 1 ≤ g by omega, ite_true]
      · by_cases hke : k = g
        · subst hke
          simp only [le_rfl, show ¬ (k + 1 ≤ k) by omega, ite_true, ite_false, show w ≠ n + k by omega]
        · by_cases hkg1 : k = g + 1
          · subst hkg1
            simp only [show ¬ (g + 1 ≤ g) by omega, show ¬ (g + 1 + 1 ≤ g) by omega,
              show ¬ (g + 1 + 1 = g + 1) by omega, ite_true, ite_false]
            by_cases hwg : w = n + g
            · subst hwg; have hts : tswW n g (n + g) = n + g + 1 := by unfold tswW; simp
              simp [hts]
            · have hts : tswW n g w = w := by unfold tswW; split_ifs <;> omega
              simp [hwg, hts]
          · simp only [show ¬ (k ≤ g) by omega, show ¬ (k = g + 1) by omega,
              show ¬ (k + 1 ≤ g) by omega, show ¬ (k + 1 = g + 1) by omega, ite_false]



-- Wait: note above: if g + 1 = n - 1, then output wire n + n - 1 = n + g + 1 IS swapped with n + g!
-- Wait! Can M.s2 ⟨n - 1, _⟩ < n + (n - 2)? NO!! Because fanout(n + n - 2) ≥ 1 forces M.s2 ⟨n - 1, _⟩ = n + n - 2!
-- So in CDag.eval_swapAdj we simply add hypothesis (hglt : g + 1 < n - 1), which ALWAYS holds whenever M.s2 (g+1) < n + g!

-- 2. Input permutation on pure monotone CDag n m
def permW {n : ℕ} (π : Equiv.Perm (Fin n)) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩).val else w

theorem permW_inj {n : ℕ} (π : Equiv.Perm (Fin n)) : Function.Injective (permW π) := by
  intro a b h; unfold permW at h
  by_cases ha : a < n <;> by_cases hb : b < n
  · simp only [ha, hb, dite_true] at h; exact congrArg Fin.val (π.injective (Fin.ext h))
  · simp only [ha, hb, dite_true, dite_false] at h; have := (π ⟨a, ha⟩).isLt; omega
  · simp only [ha, hb, dite_true, dite_false] at h; have := (π ⟨b, hb⟩).isLt; omega
  · simp only [ha, hb, dite_false] at h; exact h

def CDag.permIn {n m : ℕ} (M : CDag n m) (hno : ∀ j : Fin m, M.op j ≠ 2)
    (π : Equiv.Perm (Fin n)) : CDag n m where
  op j := M.op j
  s1 j := min (permW π (M.s1 j)) (permW π (M.s2 j))
  s2 j := max (permW π (M.s1 j)) (permW π (M.s2 j))
  hs1 j := by
    apply min_lt_iff.2; left; unfold permW; split_ifs with h
    · have := (π ⟨M.s1 j, h⟩).isLt; omega
    · exact M.hs1 j
  hs2 j := by
    apply max_lt_iff.2; constructor
    · unfold permW; split_ifs with h
      · have := (π ⟨M.s1 j, h⟩).isLt; omega
      · exact M.hs1 j
    · unfold permW; split_ifs with h
      · have := (π ⟨M.s2 j, h⟩).isLt; omega
      · exact M.hs2 j
  hord j := by
    right; refine ⟨hno j, ?_⟩
    have hlt : M.s1 j < M.s2 j := by
      rcases M.hord j with ⟨h2, _⟩ | ⟨_, h⟩
      · exact absurd h2 (hno j)
      · exact h
    have hne : permW π (M.s1 j) ≠ permW π (M.s2 j) := fun he => by have := permW_inj π he; omega
    omega

theorem CDag.notCount_permIn {n m : ℕ} (M : CDag n m) (hno : ∀ j : Fin m, M.op j ≠ 2)
    (π : Equiv.Perm (Fin n)) : notCount (M.permIn hno π) = 0 := by
  unfold notCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj; exact hno j hj

theorem CDag.evalK_permIn {n m : ℕ} (M : CDag n m) (hno : ∀ j : Fin m, M.op j ≠ 2)
    (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    ∀ k ≤ m, ∀ w < n + k, (M.permIn hno π).evalK x k (permW π w) = M.evalK (x ∘ π) k w := by
  intro k; induction k with
  | zero =>
    intro _ w hw
    have hwn : w < n := by omega
    have hpw : permW π w = (π ⟨w, hwn⟩).val := by simp [permW, hwn]
    rw [hpw, CDag.evalK_in _ x (π ⟨w, hwn⟩).isLt, CDag.evalK_in M _ hwn]; rfl
  | succ k ih =>
    intro hk w hw; have hkm : k < m := by omega
    by_cases hwk : w = n + k
    · subst hwk
      have hpw : permW π (n + k) = n + k := by simp [permW, show ¬ (n + k < n) by omega]
      rw [hpw]
      have hg1 := CDag.evalK_gate (M.permIn hno π) x ⟨k, hkm⟩
      rw [CDag.evalK_ge (M.permIn hno π) x (k₁ := k + 1) (k₂ := m) (by omega) hk] at hg1
      rw [hg1]
      have h1 := CDag.evalK_ge (M.permIn hno π) x (k₁ := k) (k₂ := m) ((M.permIn hno π).hs1 ⟨k, hkm⟩) (by omega)
      have h2 := CDag.evalK_ge (M.permIn hno π) x (k₁ := k) (k₂ := m) ((M.permIn hno π).hs2 ⟨k, hkm⟩) (by omega)
      rw [h1, h2]
      have hg2 := CDag.evalK_gate M (x ∘ π) ⟨k, hkm⟩
      rw [CDag.evalK_ge M (x ∘ π) (k₁ := k + 1) (k₂ := m) (by omega) hk] at hg2
      rw [hg2]
      have h3 := CDag.evalK_ge M (x ∘ π) (k₁ := k) (k₂ := m) (M.hs1 ⟨k, hkm⟩) (by omega)
      have h4 := CDag.evalK_ge M (x ∘ π) (k₁ := k) (k₂ := m) (M.hs2 ⟨k, hkm⟩) (by omega)
      rw [h3, h4]
      have hs1' : (M.permIn hno π).s1 ⟨k, hkm⟩ = min (permW π (M.s1 ⟨k, hkm⟩)) (permW π (M.s2 ⟨k, hkm⟩)) := rfl
      have hs2' : (M.permIn hno π).s2 ⟨k, hkm⟩ = max (permW π (M.s1 ⟨k, hkm⟩)) (permW π (M.s2 ⟨k, hkm⟩)) := rfl
      have hop' : (M.permIn hno π).op ⟨k, hkm⟩ = M.op ⟨k, hkm⟩ := rfl
      rw [hs1', hs2', hop']
      by_cases hle : permW π (M.s1 ⟨k, hkm⟩) ≤ permW π (M.s2 ⟨k, hkm⟩)
      · rw [min_eq_left hle, max_eq_right hle, ih (by omega) _ (M.hs1 ⟨k, hkm⟩), ih (by omega) _ (M.hs2 ⟨k, hkm⟩)]
      · have hle' : permW π (M.s2 ⟨k, hkm⟩) ≤ permW π (M.s1 ⟨k, hkm⟩) := by omega
        rw [min_eq_right hle', max_eq_left hle', ih (by omega) _ (M.hs2 ⟨k, hkm⟩), ih (by omega) _ (M.hs1 ⟨k, hkm⟩),
            gateApply_comm (hno ⟨k, hkm⟩)]
    · have hpne : permW π w ≠ n + k := by
        unfold permW; split_ifs with h
        · have := (π ⟨w, h⟩).isLt; omega
        · exact hwk
      rw [CDag.evalK_ne _ x hpne, CDag.evalK_ne M _ hwk]; exact ih (by omega) w (by omega)

theorem CDag.eval_permIn {n m : ℕ} (M : CDag n m) (hm : 1 ≤ m) (hno : ∀ j : Fin m, M.op j ≠ 2)
    (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    (M.permIn hno π).eval x = M.eval (x ∘ π) := by
  dsimp [CDag.eval]
  have h := CDag.evalK_permIn M hno π x m le_rfl (n + m - 1) (by omega)
  have hp : permW π (n + m - 1) = n + m - 1 := by simp [permW, show ¬ (n + m - 1 < n) by omega]
  rwa [hp] at h

-- 3. Fanout-1 Associativity Rotation (`reassoc`)
def CDag.reassoc {n : ℕ} (M : CDag n n) (hno : ∀ j : Fin n, M.op j ≠ 2)
    (h g : Fin n) (hhg : h.val < g.val) (a : ℕ)
    (ha_ne : a ≠ M.s1 h) (ha_lt : a < M.s2 h) : CDag n n where
  op j := M.op j
  s1 j := if j = h then min a (M.s1 h) else if j = g then M.s2 h else M.s1 j
  s2 j := if j = h then max a (M.s1 h) else if j = g then n + h.val else M.s2 j
  hs1 j := by
    split_ifs with h1 h2
    · subst h1; apply min_lt_iff.2; right; exact M.hs1 j
    · subst h2; have := M.hs2 h; omega
    · exact M.hs1 j
  hs2 j := by
    split_ifs with h1 h2
    · subst h1; apply max_lt_iff.2; have := M.hs2 j; exact ⟨by omega, M.hs1 j⟩
    · subst h2; omega
    · exact M.hs2 j
  hord j := by
    right; refine ⟨hno j, ?_⟩
    have hord_lt : ∀ i : Fin n, M.s1 i < M.s2 i := fun i => by
      rcases M.hord i with ⟨h2, _⟩ | ⟨_, hl⟩
      · exact absurd h2 (hno i)
      · exact hl
    split_ifs with h1 h2
    · omega
    · exact M.hs2 h
    · exact hord_lt j

theorem CDag.notCount_reassoc {n : ℕ} (M : CDag n n) (hno : ∀ j : Fin n, M.op j ≠ 2)
    (h g : Fin n) (hhg : h.val < g.val) (a : ℕ) (ha_ne : a ≠ M.s1 h) (ha_lt : a < M.s2 h) :
    notCount (M.reassoc hno h g hhg a ha_ne ha_lt) = 0 := by
  unfold notCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj; exact hno j hj

theorem CDag.evalK_reassoc {n : ℕ} (M : CDag n n) (hno : ∀ j : Fin n, M.op j ≠ 2)
    (h g : Fin n) (hhg : h.val < g.val) (a : ℕ) (ha_ne : a ≠ M.s1 h) (ha_lt : a < M.s2 h)
    (hop_eq : M.op h = M.op g) (hs1g : M.s1 g = a) (hs2g : M.s2 g = n + h.val)
    (honly : ∀ j : Fin n, j ≠ g → M.s1 j ≠ n + h.val ∧ M.s2 j ≠ n + h.val)
    (x : Fin n → Bool) :
    ∀ k ≤ n, ∀ w < n + k, w ≠ n + h.val →
      (M.reassoc hno h g hhg a ha_ne ha_lt).evalK x k w = M.evalK x k w := by
  let M' := M.reassoc hno h g hhg a ha_ne ha_lt
  intro k; induction k with
  | zero => intro _ w hw _; rw [CDag.evalK_in _ x hw, CDag.evalK_in M x hw]
  | succ k ih =>
    intro hk w hw hne_h; have hkn : k < n := by omega
    by_cases hwk : w = n + k
    · subst hwk
      have hkh : (⟨k, hkn⟩ : Fin n) ≠ h := fun he => hne_h (by rw [← he])
      have hg1 := CDag.evalK_gate M' x ⟨k, hkn⟩
      rw [CDag.evalK_ge M' x (k₁ := k + 1) (k₂ := n) (by omega) hk] at hg1
      have hg2 := CDag.evalK_gate M x ⟨k, hkn⟩
      rw [CDag.evalK_ge M x (k₁ := k + 1) (k₂ := n) (by omega) hk] at hg2
      rw [hg1, hg2]
      have h1 := CDag.evalK_ge M' x (k₁ := k) (k₂ := n) (M'.hs1 ⟨k, hkn⟩) (by omega)
      have h2 := CDag.evalK_ge M' x (k₁ := k) (k₂ := n) (M'.hs2 ⟨k, hkn⟩) (by omega)
      have h3 := CDag.evalK_ge M x (k₁ := k) (k₂ := n) (M.hs1 ⟨k, hkn⟩) (by omega)
      have h4 := CDag.evalK_ge M x (k₁ := k) (k₂ := n) (M.hs2 ⟨k, hkn⟩) (by omega)
      rw [h1, h2, h3, h4]
      by_cases hkg : (⟨k, hkn⟩ : Fin n) = g
      · have hgh : g ≠ h := fun he => hkh (hkg.trans he)
        have hkeq : k = g.val := congrArg Fin.val hkg
        rw [hkg]
        have hs1' : M'.s1 g = M.s2 h := by simp [M', CDag.reassoc, hgh]
        have hs2' : M'.s2 g = n + h.val := by simp [M', CDag.reassoc, hgh]
        have hop' : M'.op g = M.op g := rfl
        rw [hs1', hs2', hop', hs1g, hs2g]
        have h_s2h : M'.evalK x k (M.s2 h) = M.evalK x k (M.s2 h) :=
          ih (by omega) (M.s2 h) (by have := M.hs2 h; omega) (by have := M.hs2 h; omega)
        have h_nh' : M'.evalK x k (n + h.val) = gateApply (M.op h) (M.evalK x k a) (M.evalK x k (M.s1 h)) := by
          have := CDag.evalK_gate M' x h
          rw [CDag.evalK_ge M' x (k₁ := k) (k₂ := n) (by omega) (by omega)] at this
          rw [this]
          have ha' : M'.evalK x n (M'.s1 h) = M.evalK x k (M'.s1 h) := by
            rw [CDag.evalK_ge M' x (k₁ := k) (k₂ := n) (by have := M'.hs1 h; omega) (by omega)]
            exact ih (by omega) _ (by have := M'.hs1 h; omega) (by have := M'.hs1 h; omega)
          have hb' : M'.evalK x n (M'.s2 h) = M.evalK x k (M'.s2 h) := by
            rw [CDag.evalK_ge M' x (k₁ := k) (k₂ := n) (by have := M'.hs2 h; omega) (by omega)]
            exact ih (by omega) _ (by have := M'.hs2 h; omega) (by have := M'.hs2 h; omega)
          rw [ha', hb']; dsimp [M', CDag.reassoc]; simp only [ite_true]
          by_cases hle : a ≤ M.s1 h
          · rw [min_eq_left hle, max_eq_right hle]
          · have hle' : M.s1 h ≤ a := by omega
            rw [min_eq_right hle', max_eq_left hle', gateApply_comm (hno h)]
        have h_nh : M.evalK x k (n + h.val) = gateApply (M.op h) (M.evalK x k (M.s1 h)) (M.evalK x k (M.s2 h)) := by
          have := CDag.evalK_gate M x h
          rw [CDag.evalK_ge M x (k₁ := k) (k₂ := n) (by omega) (by omega),
              CDag.evalK_ge M x (k₁ := k) (k₂ := n) (by have := M.hs1 h; omega) (by omega),
              CDag.evalK_ge M x (k₁ := k) (k₂ := n) (by have := M.hs2 h; omega) (by omega)] at this
          exact this
        rw [h_s2h, h_nh', h_nh, ← hop_eq]
        by_cases ho0 : M.op h = 0
        · cases M.evalK x k a <;> cases M.evalK x k (M.s1 h) <;> cases M.evalK x k (M.s2 h) <;> simp [gateApply, ho0]
        · have ho1 : M.op h = 1 := fin3_eq_one ho0 (hno h)
          cases M.evalK x k a <;> cases M.evalK x k (M.s1 h) <;> cases M.evalK x k (M.s2 h) <;> simp [gateApply, ho1]
      · have hs1' : M'.s1 ⟨k, hkn⟩ = M.s1 ⟨k, hkn⟩ := by simp [M', CDag.reassoc, hkh, hkg]
        have hs2' : M'.s2 ⟨k, hkn⟩ = M.s2 ⟨k, hkn⟩ := by simp [M', CDag.reassoc, hkh, hkg]
        have hop' : M'.op ⟨k, hkn⟩ = M.op ⟨k, hkn⟩ := rfl
        have ho := honly ⟨k, hkn⟩ hkg
        rw [hs1', hs2', hop', ih (by omega) _ (M.hs1 ⟨k, hkn⟩) ho.1, ih (by omega) _ (M.hs2 ⟨k, hkn⟩) ho.2]
    · rw [CDag.evalK_ne M' x hwk, CDag.evalK_ne M x hwk]; exact ih (by omega) w (by omega) hne_h

-- Colex-minimal CDag n n existence
theorem exists_colex_min_cdag {n : ℕ} {h : (Fin n → Bool) → Bool}
    (hex : ∃ M : CDag n n, notCount M = 0 ∧ ∀ x, M.eval x = h x) :
    ∃ M : CDag n n, notCount M = 0 ∧ (∀ x, M.eval x = h x) ∧
      ∀ M' : CDag n n, notCount M' = 0 → (∀ x, M'.eval x = h x) → colexWord n M ≤ colexWord n M' := by
  classical
  have hexv : ∃ v : ℕ, ∃ M : CDag n n, notCount M = 0 ∧ (∀ x, M.eval x = h x) ∧ colexWord n M = v := by
    obtain ⟨M, hno, hev⟩ := hex; exact ⟨colexWord n M, M, hno, hev, rfl⟩
  obtain ⟨M, hno, hev, hcw⟩ := Nat.find_spec hexv
  refine ⟨M, hno, hev, fun M' hno' hev' => ?_⟩
  rw [hcw]; exact Nat.find_min' hexv ⟨M', hno', hev', rfl⟩

-- Satisfying assignment constructed from colex-minimal pure monotone CDag n n
def mkAssign {n : ℕ} (M : CDag n n) (rows : List ℕ) (v : ℕ) : Bool :=
  let S := mfS n
  let B := mfB n
  if v < 1 then false
  else if v < 1 + 2 * n then
    let g := (v - 1) / 2; let o := (v - 1) % 2
    if hg : g < n then decide ((M.op ⟨g, hg⟩).val = o) else false
  else if v < 1 + 2 * n + B then
    let idx := v - (1 + 2 * n); let g := idx / S; let w := idx % S
    if hg : g < n then decide (M.s1 ⟨g, hg⟩ = w) else false
  else if v < 1 + 2 * n + 2 * B then
    let idx := v - (1 + 2 * n + B); let g := idx / S; let w := idx % S
    if hg : g < n then decide (M.s2 ⟨g, hg⟩ = w) else false
  else if v < 1 + 2 * n + 3 * B then
    let idx := v - (1 + 2 * n + 2 * B); let g := idx / S; let w := idx % S
    if hg : g < n then decide (w ≤ M.s1 ⟨g, hg⟩) else false
  else if v < 1 + 2 * n + 4 * B then
    let idx := v - (1 + 2 * n + 3 * B); let g := idx / S; let w := idx % S
    if hg : g < n then decide (w ≤ M.s2 ⟨g, hg⟩) else false
  else if v < 1 + 2 * n + 5 * B then
    let idx := v - (1 + 2 * n + 4 * B); let g := idx / S; let w := idx % S
    if hg : g < n then decide (M.s1 ⟨g, hg⟩ = w ∨ M.s2 ⟨g, hg⟩ = w) else false
  else if v < 1 + 2 * n + 5 * B + S then
    let w := v - (1 + 2 * n + 5 * B)
    decide (2 ≤ fanout M w)
  else if v < 1 + 2 * n + 5 * B + S + (n - 1) then
    let g := v - (1 + 2 * n + 5 * B + S)
    if hg : g + 1 < n then decide (M.s2 ⟨g, by omega⟩ = M.s2 ⟨g + 1, hg⟩) else false
  else if v < mfRBase n then
    let g := v - (1 + 2 * n + 5 * B + S + (n - 1))
    if hg : g + 1 < n then decide (M.s2 ⟨g, by omega⟩ = M.s2 ⟨g + 1, hg⟩ ∧ M.s1 ⟨g, by omega⟩ = M.s1 ⟨g + 1, hg⟩) else false
  else
    let idx := v - mfRBase n
    let ri := idx / (3 * n); let rem := idx % (3 * n)
    let x := bits n (rows.getD ri 0)
    if h1 : rem < n then M.evalK x n (n + rem)
    else if h2 : rem < 2 * n then M.evalK x n (M.s1 ⟨rem - n, by omega⟩)
    else if h3 : rem < 3 * n then M.evalK x n (M.s2 ⟨rem - 2 * n, by omega⟩)
    else false

theorem mkAssign_vOp {n : ℕ} (M : CDag n n) (rows : List ℕ) {g o : ℕ} (hg : g < n) (ho : o < 2) :
    mkAssign M rows (vOp g o) = decide ((M.op ⟨g, hg⟩).val = o) := by
  unfold mkAssign vOp
  have h1 : ¬ (1 + 2 * g + o < 1) := by omega
  have h2 : 1 + 2 * g + o < 1 + 2 * n := by omega
  have h3 : (1 + 2 * g + o - 1) / 2 = g := by omega
  have h4 : (1 + 2 * g + o - 1) % 2 = o := by omega
  simp only [h1, h2, ite_false, ite_true, h3, h4, hg, dite_true]

theorem mul_add_div_eq {g S w : ℕ} (hw : w < S) : (g * S + w) / S = g ∧ (g * S + w) % S = w := by
  have hS : 0 < S := by omega
  constructor
  · rw [Nat.mul_comm g S, Nat.mul_add_div hS, Nat.div_eq_of_lt hw, Nat.add_zero]
  · rw [Nat.mul_comm g S, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]

theorem idx_lt_B {n g w : ℕ} (hg : g < n) (hw : w < mfS n) : g * mfS n + w < mfB n := by
  unfold mfB
  have h1 : (g + 1) * mfS n ≤ n * mfS n := Nat.mul_le_mul_right _ hg
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

theorem mkAssign_vSelA {n : ℕ} (M : CDag n n) (rows : List ℕ) {g w : ℕ} (hg : g < n) (hw : w < mfS n) :
    mkAssign M rows (vSelA n g w) = decide (M.s1 ⟨g, hg⟩ = w) := by
  have hB := idx_lt_B hg hw; have hdm := mul_add_div_eq (g := g) hw
  unfold mkAssign vSelA
  simp only [show ¬ (1 + 2 * n + g * mfS n + w < 1) by omega,
    show ¬ (1 + 2 * n + g * mfS n + w < 1 + 2 * n) by omega,
    show 1 + 2 * n + g * mfS n + w < 1 + 2 * n + mfB n by omega,
    show 1 + 2 * n + g * mfS n + w - (1 + 2 * n) = g * mfS n + w by omega,
    hdm.1, hdm.2, hg, ite_false, ite_true, dite_true]

theorem mkAssign_vSelB {n : ℕ} (M : CDag n n) (rows : List ℕ) {g w : ℕ} (hg : g < n) (hw : w < mfS n) :
    mkAssign M rows (vSelB n g w) = decide (M.s2 ⟨g, hg⟩ = w) := by
  have hB := idx_lt_B hg hw; have hdm := mul_add_div_eq (g := g) hw
  unfold mkAssign vSelB
  simp only [show ¬ (1 + 2 * n + mfB n + g * mfS n + w < 1) by omega,
    show ¬ (1 + 2 * n + mfB n + g * mfS n + w < 1 + 2 * n) by omega,
    show ¬ (1 + 2 * n + mfB n + g * mfS n + w < 1 + 2 * n + mfB n) by omega,
    show 1 + 2 * n + mfB n + g * mfS n + w < 1 + 2 * n + 2 * mfB n by omega,
    show 1 + 2 * n + mfB n + g * mfS n + w - (1 + 2 * n + mfB n) = g * mfS n + w by omega,
    hdm.1, hdm.2, hg, ite_false, ite_true, dite_true]

theorem mkAssign_vAGe {n : ℕ} (M : CDag n n) (rows : List ℕ) {g w : ℕ} (hg : g < n) (hw : w < mfS n) :
    mkAssign M rows (vAGe n g w) = decide (w ≤ M.s1 ⟨g, hg⟩) := by
  have hB := idx_lt_B hg hw; have hdm := mul_add_div_eq (g := g) hw
  unfold mkAssign vAGe
  simp only [show ¬ (1 + 2 * n + 2 * mfB n + g * mfS n + w < 1) by omega,
    show ¬ (1 + 2 * n + 2 * mfB n + g * mfS n + w < 1 + 2 * n) by omega,
    show ¬ (1 + 2 * n + 2 * mfB n + g * mfS n + w < 1 + 2 * n + mfB n) by omega,
    show ¬ (1 + 2 * n + 2 * mfB n + g * mfS n + w < 1 + 2 * n + 2 * mfB n) by omega,
    show 1 + 2 * n + 2 * mfB n + g * mfS n + w < 1 + 2 * n + 3 * mfB n by omega,
    show 1 + 2 * n + 2 * mfB n + g * mfS n + w - (1 + 2 * n + 2 * mfB n) = g * mfS n + w by omega,
    hdm.1, hdm.2, hg, ite_false, ite_true, dite_true]

theorem mkAssign_vBGe {n : ℕ} (M : CDag n n) (rows : List ℕ) {g w : ℕ} (hg : g < n) (hw : w < mfS n) :
    mkAssign M rows (vBGe n g w) = decide (w ≤ M.s2 ⟨g, hg⟩) := by
  have hB := idx_lt_B hg hw; have hdm := mul_add_div_eq (g := g) hw
  unfold mkAssign vBGe
  simp only [show ¬ (1 + 2 * n + 3 * mfB n + g * mfS n + w < 1) by omega,
    show ¬ (1 + 2 * n + 3 * mfB n + g * mfS n + w < 1 + 2 * n) by omega,
    show ¬ (1 + 2 * n + 3 * mfB n + g * mfS n + w < 1 + 2 * n + mfB n) by omega,
    show ¬ (1 + 2 * n + 3 * mfB n + g * mfS n + w < 1 + 2 * n + 2 * mfB n) by omega,
    show ¬ (1 + 2 * n + 3 * mfB n + g * mfS n + w < 1 + 2 * n + 3 * mfB n) by omega,
    show 1 + 2 * n + 3 * mfB n + g * mfS n + w < 1 + 2 * n + 4 * mfB n by omega,
    show 1 + 2 * n + 3 * mfB n + g * mfS n + w - (1 + 2 * n + 3 * mfB n) = g * mfS n + w by omega,
    hdm.1, hdm.2, hg, ite_false, ite_true, dite_true]

theorem mkAssign_vUses {n : ℕ} (M : CDag n n) (rows : List ℕ) {g w : ℕ} (hg : g < n) (hw : w < mfS n) :
    mkAssign M rows (vUses n g w) = decide (M.s1 ⟨g, hg⟩ = w ∨ M.s2 ⟨g, hg⟩ = w) := by
  have hB := idx_lt_B hg hw; have hdm := mul_add_div_eq (g := g) hw
  unfold mkAssign vUses
  simp only [show ¬ (1 + 2 * n + 4 * mfB n + g * mfS n + w < 1) by omega,
    show ¬ (1 + 2 * n + 4 * mfB n + g * mfS n + w < 1 + 2 * n) by omega,
    show ¬ (1 + 2 * n + 4 * mfB n + g * mfS n + w < 1 + 2 * n + mfB n) by omega,
    show ¬ (1 + 2 * n + 4 * mfB n + g * mfS n + w < 1 + 2 * n + 2 * mfB n) by omega,
    show ¬ (1 + 2 * n + 4 * mfB n + g * mfS n + w < 1 + 2 * n + 3 * mfB n) by omega,
    show ¬ (1 + 2 * n + 4 * mfB n + g * mfS n + w < 1 + 2 * n + 4 * mfB n) by omega,
    show 1 + 2 * n + 4 * mfB n + g * mfS n + w < 1 + 2 * n + 5 * mfB n by omega,
    show 1 + 2 * n + 4 * mfB n + g * mfS n + w - (1 + 2 * n + 4 * mfB n) = g * mfS n + w by omega,
    hdm.1, hdm.2, hg, ite_false, ite_true, dite_true]

theorem mkAssign_vFo2 {n : ℕ} (M : CDag n n) (rows : List ℕ) {w : ℕ} (hw : w < mfS n) :
    mkAssign M rows (vFo2 n w) = decide (2 ≤ fanout M w) := by
  unfold mkAssign vFo2
  simp only [show ¬ (1 + 2 * n + 5 * mfB n + w < 1) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + w < 1 + 2 * n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + w < 1 + 2 * n + mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + w < 1 + 2 * n + 2 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + w < 1 + 2 * n + 3 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + w < 1 + 2 * n + 4 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + w < 1 + 2 * n + 5 * mfB n) by omega,
    show 1 + 2 * n + 5 * mfB n + w < 1 + 2 * n + 5 * mfB n + mfS n by omega,
    show 1 + 2 * n + 5 * mfB n + w - (1 + 2 * n + 5 * mfB n) = w by omega, ite_false, ite_true]

theorem mkAssign_vEqB {n : ℕ} (M : CDag n n) (rows : List ℕ) {g : ℕ} (hg : g + 1 < n) :
    mkAssign M rows (vEqB n g) = decide (M.s2 ⟨g, by omega⟩ = M.s2 ⟨g + 1, hg⟩) := by
  unfold mkAssign vEqB
  simp only [show ¬ (1 + 2 * n + 5 * mfB n + mfS n + g < 1) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + g < 1 + 2 * n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + g < 1 + 2 * n + mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + g < 1 + 2 * n + 2 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + g < 1 + 2 * n + 3 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + g < 1 + 2 * n + 4 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + g < 1 + 2 * n + 5 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + g < 1 + 2 * n + 5 * mfB n + mfS n) by omega,
    show 1 + 2 * n + 5 * mfB n + mfS n + g < 1 + 2 * n + 5 * mfB n + mfS n + (n - 1) by omega,
    show 1 + 2 * n + 5 * mfB n + mfS n + g - (1 + 2 * n + 5 * mfB n + mfS n) = g by omega,
    hg, ite_false, ite_true, dite_true]

theorem mkAssign_vEqAB {n : ℕ} (M : CDag n n) (rows : List ℕ) {g : ℕ} (hg : g + 1 < n) :
    mkAssign M rows (vEqAB n g) = decide (M.s2 ⟨g, by omega⟩ = M.s2 ⟨g + 1, hg⟩ ∧ M.s1 ⟨g, by omega⟩ = M.s1 ⟨g + 1, hg⟩) := by
  unfold mkAssign vEqAB mfRBase
  simp only [show ¬ (1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1 + 2 * n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1 + 2 * n + mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1 + 2 * n + 2 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1 + 2 * n + 3 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1 + 2 * n + 4 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1 + 2 * n + 5 * mfB n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1 + 2 * n + 5 * mfB n + mfS n) by omega,
    show ¬ (1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1 + 2 * n + 5 * mfB n + mfS n + (n - 1)) by omega,
    show 1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g < 1 + 2 * n + 5 * mfB n + mfS n + 2 * (n - 1) by omega,
    show 1 + 2 * n + 5 * mfB n + mfS n + (n - 1) + g - (1 + 2 * n + 5 * mfB n + mfS n + (n - 1)) = g by omega,
    hg, ite_false, ite_true, dite_true]

theorem mkAssign_row_ge {n : ℕ} (M : CDag n n) (rows : List ℕ) {v : ℕ} (hv : mfRBase n ≤ v) :
    mkAssign M rows v =
      let idx := v - mfRBase n
      let ri := idx / (3 * n); let rem := idx % (3 * n)
      let x := bits n (rows.getD ri 0)
      if h1 : rem < n then M.evalK x n (n + rem)
      else if h2 : rem < 2 * n then M.evalK x n (M.s1 ⟨rem - n, by omega⟩)
      else if h3 : rem < 3 * n then M.evalK x n (M.s2 ⟨rem - 2 * n, by omega⟩)
      else false := by
  unfold mkAssign; unfold mfRBase at hv ⊢
  simp only [show ¬ (v < 1) by omega, show ¬ (v < 1 + 2 * n) by omega,
    show ¬ (v < 1 + 2 * n + mfB n) by omega, show ¬ (v < 1 + 2 * n + 2 * mfB n) by omega,
    show ¬ (v < 1 + 2 * n + 3 * mfB n) by omega, show ¬ (v < 1 + 2 * n + 4 * mfB n) by omega,
    show ¬ (v < 1 + 2 * n + 5 * mfB n) by omega, show ¬ (v < 1 + 2 * n + 5 * mfB n + mfS n) by omega,
    show ¬ (v < 1 + 2 * n + 5 * mfB n + mfS n + (n - 1)) by omega,
    show ¬ (v < 1 + 2 * n + 5 * mfB n + mfS n + 2 * (n - 1)) by omega, ite_false]

theorem mkAssign_vW {n : ℕ} (M : CDag n n) (rows : List ℕ) (ri : ℕ) {g : ℕ} (hg : g < n) :
    mkAssign M rows (vW n ri g) = M.evalK (bits n (rows.getD ri 0)) n (n + g) := by
  have hdm := mul_add_div_eq (g := ri) (S := 3 * n) (w := g) (by omega)
  rw [vW, mkAssign_row_ge M rows (by omega)]
  simp only [show mfRBase n + ri * (3 * n) + g - mfRBase n = ri * (3 * n) + g by omega, hdm.1, hdm.2, hg, dite_true]

theorem mkAssign_vVA {n : ℕ} (M : CDag n n) (rows : List ℕ) (ri : ℕ) {g : ℕ} (hg : g < n) :
    mkAssign M rows (vVA n ri g) = M.evalK (bits n (rows.getD ri 0)) n (M.s1 ⟨g, hg⟩) := by
  have hdm := mul_add_div_eq (g := ri) (S := 3 * n) (w := n + g) (by omega)
  rw [vVA, mkAssign_row_ge M rows (by omega)]
  simp only [show mfRBase n + ri * (3 * n) + n + g - mfRBase n = ri * (3 * n) + (n + g) by omega,
    hdm.1, hdm.2, show ¬ (n + g < n) by omega, show n + g < 2 * n by omega, dite_false, dite_true,
    show n + g - n = g by omega]

theorem mkAssign_vVB {n : ℕ} (M : CDag n n) (rows : List ℕ) (ri : ℕ) {g : ℕ} (hg : g < n) :
    mkAssign M rows (vVB n ri g) = M.evalK (bits n (rows.getD ri 0)) n (M.s2 ⟨g, hg⟩) := by
  have hdm := mul_add_div_eq (g := ri) (S := 3 * n) (w := 2 * n + g) (by omega)
  rw [vVB, mkAssign_row_ge M rows (by omega)]
  simp only [show mfRBase n + ri * (3 * n) + 2 * n + g - mfRBase n = ri * (3 * n) + (2 * n + g) by omega,
    hdm.1, hdm.2, show ¬ (2 * n + g < n) by omega, show ¬ (2 * n + g < 2 * n) by omega,
    show 2 * n + g < 3 * n by omega, dite_false, dite_true, show 2 * n + g - 2 * n = g by omega]

-- Fanout counting helper for 2 or 3 distinct readers
theorem fanout_ge_two_of_ne {n : ℕ} (M : CDag n n) (hno : ∀ j : Fin n, M.op j ≠ 2) {w : ℕ}
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (h₁ : M.s1 j₁ = w ∨ M.s2 j₁ = w) (h₂ : M.s1 j₂ = w ∨ M.s2 j₂ = w) : 2 ≤ fanout M w := by
  by_contra hlt; have hle : fanout M w ≤ 1 := by omega
  exact hne (fanout_le1_uniq M hle
    (h₁.elim Or.inl fun h => Or.inr ⟨hno j₁, h⟩) (h₂.elim Or.inl fun h => Or.inr ⟨hno j₂, h⟩))

theorem fanout_ge_three_of_ne {n : ℕ} (M : CDag n n) (hno : ∀ j : Fin n, M.op j ≠ 2) {w : ℕ}
    {j₁ j₂ j₃ : Fin n} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (h₁ : M.s1 j₁ = w ∨ M.s2 j₁ = w) (h₂ : M.s1 j₂ = w ∨ M.s2 j₂ = w) (h₃ : M.s1 j₃ = w ∨ M.s2 j₃ = w) :
    3 ≤ fanout M w := by
  let S1 := Finset.univ.filter fun j : Fin n => M.s1 j = w
  let S2 := Finset.univ.filter fun j : Fin n => M.op j ≠ 2 ∧ M.s2 j = w
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2
    rcases M.hord j with ⟨ho, _⟩ | ⟨_, hlt⟩
    · exact hno j ho
    · omega
  have hsub : ({j₁, j₂, j₃} : Finset (Fin n)) ⊆ S1 ∪ S2 := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2]
    rcases hj with rfl | rfl | rfl
    · exact h₁.elim Or.inl fun h => Or.inr ⟨hno j, h⟩
    · exact h₂.elim Or.inl fun h => Or.inr ⟨hno j, h⟩
    · exact h₃.elim Or.inl fun h => Or.inr ⟨hno j, h⟩
  have hc3 : ({j₁, j₂, j₃} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hc3] at hle; exact hle

theorem nat_mul_add_eq_imp {a b K r₁ r₂ : ℕ} (h1 : r₁ < K) (h2 : r₂ < K) (heq : a * K + r₁ = b * K + r₂) :
    a = b ∧ r₁ = r₂ := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have : (a + 1) * K ≤ b * K := Nat.mul_le_mul_right K hlt
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · exact ⟨rfl, by omega⟩
  · have : (b + 1) * K ≤ a * K := Nat.mul_le_mul_right K hgt
    rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem nat_mul_add_lt_imp {a b K r₁ r₂ : ℕ} (_ : r₁ < K) (h2 : r₂ < K) (hlt : a * K + r₁ < b * K + r₂) :
    a < b ∨ (a = b ∧ r₁ < r₂) := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact Or.inl h
  · exact Or.inr ⟨rfl, by omega⟩
  · have : (b + 1) * K ≤ a * K := Nat.mul_le_mul_right K h
    rw [Nat.add_mul, Nat.one_mul] at this; omega

abbrev SymPairOk {n : ℕ} (h : (Fin n → Bool) → Bool) (p : ℕ × ℕ) : Prop :=
  if hp : p.1 < p.2 ∧ p.2 < n then
    ∀ x : Fin n → Bool, h (x ∘ Equiv.swap (⟨p.1, by omega⟩ : Fin n) ⟨p.2, hp.2⟩) = h x
  else False

instance {n : ℕ} (h : (Fin n → Bool) → Bool) (p : ℕ × ℕ) : Decidable (SymPairOk h p) := by
  unfold SymPairOk; infer_instance

-- Master Soundness Theorem: if pure monotone CDag n n computing h exists (and no <n one does),
-- then encMonoFO2 is satisfiable!
theorem mono_fo2_formula_sat {n : ℕ} {h : (Fin n → Bool) → Bool} (hn : 2 ≤ n)
    (hess : ∀ i : Fin n, Ess h i)
    (hex : ∃ M : CDag n n, notCount M = 0 ∧ ∀ x, M.eval x = h x)
    (hmin : ∀ m' < n, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = h x)
    (rows : List ℕ) (allowIn : List ℕ) (allowGate : Bool) (symPairs : List (ℕ × ℕ))
    (hfo_in : ∀ M : CDag n n, notCount M = 0 → (∀ w < 2 * n - 1, 1 ≤ fanout M w) → (∀ x, M.eval x = h x) →
      ∀ i : Fin n, ¬ allowIn.contains i.val → fanout M i.val ≤ 1)
    (hfo_gate : allowGate = false → ∀ M : CDag n n, notCount M = 0 → (∀ w < 2 * n - 1, 1 ≤ fanout M w) → (∀ x, M.eval x = h x) →
      ∀ g : Fin n, g.val < n - 1 → fanout M (n + g.val) ≤ 1)
    (hsym : ∀ p ∈ symPairs, SymPairOk h p) :
    FormulaSat (encMonoFO2 n (fun r => h (bits n r)) rows allowIn allowGate symPairs) := by
  obtain ⟨M, hno0, hM, hcolex_min⟩ := exists_colex_min_cdag hex
  have hno : ∀ j : Fin n, M.op j ≠ 2 := fun j hj => by have : 0 < notCount M := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
  have hord_lt : ∀ j : Fin n, M.s1 j < M.s2 j := fun j => by
    rcases M.hord j with ⟨h2, _⟩ | ⟨_, hlt⟩
    · exact absurd h2 (hno j)
    · exact hlt
  have hpos : ∀ w < 2 * n - 1, 1 ≤ fanout M w := fun w hw =>
    fanout_pos_of_mono_min M (by omega) hno0 hM hmin hess w (by omega)
  obtain ⟨wstar, hwstar_lt, hwstar_eq, huniq_fo⟩ := fo2_unique M (by omega) hno0 hpos
  have hfo_le2 : ∀ w < 2 * n - 1, fanout M w ≤ 2 := fun w hw => by
    by_cases hwe : w = wstar
    · rw [hwe, hwstar_eq]
    · have := huniq_fo w hw hwe; omega
  have hs2_last : M.s2 ⟨n - 1, by omega⟩ = 2 * n - 2 := by
    have h1 := hpos (2 * n - 2) (by omega)
    have hex_r : ∃ j : Fin n, M.s1 j = 2 * n - 2 ∨ M.s2 j = 2 * n - 2 := by
      unfold fanout at h1
      by_cases hc : 0 < (Finset.univ.filter fun j : Fin n => M.s1 j = 2 * n - 2).card
      · obtain ⟨j, hj⟩ := Finset.card_pos.1 hc; exact ⟨j, Or.inl (Finset.mem_filter.1 hj).2⟩
      · have hc2 : 0 < (Finset.univ.filter fun j : Fin n => M.op j ≠ 2 ∧ M.s2 j = 2 * n - 2).card := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.1 hc2; exact ⟨j, Or.inr (Finset.mem_filter.1 hj).2.2⟩
    obtain ⟨j, hj⟩ := hex_r
    have hj1 : M.s1 j < n + j.val := M.hs1 j
    have hj2 : M.s2 j < n + j.val := M.hs2 j
    have hjl : M.s1 j < M.s2 j := hord_lt j
    have hjlt : j.val < n := j.isLt
    have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by omega)
    rw [hjeq] at hj hj1 hj2 hjl
    rcases hj with h1 | h2
    · omega
    · exact h2
  -- Colex property for every g < n - 1
  have hcolex : ∀ g (hg : g + 1 < n),
      M.s2 ⟨g, by omega⟩ < M.s2 ⟨g + 1, hg⟩ ∨
      (M.s2 ⟨g, by omega⟩ = M.s2 ⟨g + 1, hg⟩ ∧
        (M.s1 ⟨g, by omega⟩ < M.s1 ⟨g + 1, hg⟩ ∨
         (M.s1 ⟨g, by omega⟩ = M.s1 ⟨g + 1, hg⟩ ∧ M.op ⟨g, by omega⟩ = 0 ∧ M.op ⟨g + 1, hg⟩ = 1))) := by
    intro g hg
    by_cases hdep : M.s2 ⟨g + 1, hg⟩ = n + g
    · left; have : M.s2 ⟨g, by omega⟩ < n + g := M.hs2 ⟨g, by omega⟩; omega
    · have hs2lt : M.s2 ⟨g + 1, hg⟩ < n + g := by have : M.s2 ⟨g + 1, hg⟩ < n + (g + 1) := M.hs2 ⟨g + 1, hg⟩; omega
      have hglt : g + 1 < n - 1 := by
        by_contra hge
        have hlast : (⟨g + 1, hg⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (show g + 1 = n - 1 by omega)
        rw [hlast, hs2_last] at hs2lt; omega
      have hsw_ev : ∀ x, (M.swapAdj hno g hg hs2lt).eval x = h x := fun x => by
        rw [← hM x]; dsimp [CDag.eval]
        have h := CDag.evalK_swapAdj M hno g hg hs2lt x n le_rfl (n + n - 1) (by omega)
        have h1 : ¬ (n ≤ g) := by omega
        have h2 : ¬ (n = g + 1) := by omega
        have hts : tswW n g (n + n - 1) = n + n - 1 := by unfold tswW; split_ifs <;> omega
        simp only [h1, h2, ite_false, hts] at h; exact h
      have hcw_le : colexWord n M ≤ colexWord n (M.swapAdj hno g hg hs2lt) :=
        hcolex_min _ (M.notCount_swapAdj hno g hg hs2lt) hsw_ev
      have hkey_le : colexKey n M g ≤ colexKey n M (g + 1) := by
        by_contra hgt
        have hlt_k : colexKey n (M.swapAdj hno g hg hs2lt) g < colexKey n M g := by
          have hk_eq : colexKey n (M.swapAdj hno g hg hs2lt) g = colexKey n M (g + 1) := by
            simp [colexKey, CDag.swapAdj, hg, show g < n by omega]
          omega
        have hpref : ∀ i < g, colexKey n M i = colexKey n (M.swapAdj hno g hg hs2lt) i := fun i hi => by
          simp [colexKey, CDag.swapAdj, show i < n by omega, show i ≠ g by omega, show i ≠ g + 1 by omega, show ¬ (g + 1 < i) by omega]
        have hlt_w : colexWord n (M.swapAdj hno g hg hs2lt) < colexWord n M :=
          lexWord_lt_of hpref hlt_k n (by omega) fun i hi =>
            colexKey_lt _ (fun j hj => by have : 0 < notCount (M.swapAdj hno g hg hs2lt) := Finset.card_pos.2 ⟨j, by simp [hj]⟩; have := M.notCount_swapAdj hno g hg hs2lt; omega) hi
        omega
      have h1a : M.s1 ⟨g, by omega⟩ < n + g := M.hs1 ⟨g, by omega⟩
      have h1b : M.s1 ⟨g + 1, hg⟩ < n + (g + 1) := M.hs1 ⟨g + 1, hg⟩
      have ho1 : (M.op ⟨g, by omega⟩).val < 2 := by have := (M.op ⟨g, by omega⟩).isLt; have hn2 : (M.op ⟨g, by omega⟩).val ≠ 2 := fun h' => hno _ (Fin.ext h'); omega
      have ho2 : (M.op ⟨g + 1, hg⟩).val < 2 := by have := (M.op ⟨g + 1, hg⟩).isLt; have hn2 : (M.op ⟨g + 1, hg⟩).val ≠ 2 := fun h' => hno _ (Fin.ext h'); omega
      have hr1 : M.s1 ⟨g, by omega⟩ * 2 + (M.op ⟨g, by omega⟩).val < 4 * n := by omega
      have hr2 : M.s1 ⟨g + 1, hg⟩ * 2 + (M.op ⟨g + 1, hg⟩).val < 4 * n := by omega
      have hkey_ne : colexKey n M g ≠ colexKey n M (g + 1) := by
        intro heq
        simp only [colexKey, show g < n by omega, hg, dite_true, Nat.add_assoc] at heq
        obtain ⟨hs2eq, hreq⟩ := nat_mul_add_eq_imp hr1 hr2 heq
        have hs1eq : M.s1 ⟨g, by omega⟩ = M.s1 ⟨g + 1, hg⟩ := by omega
        have hopeq : M.op ⟨g, by omega⟩ = M.op ⟨g + 1, hg⟩ := Fin.ext (by omega)
        have hev_eq : ∀ x, M.evalK x n (n + (g + 1)) = M.evalK x n (n + g) := fun x => by
          rw [CDag.evalK_gate M x ⟨g + 1, hg⟩, CDag.evalK_gate M x ⟨g, by omega⟩, hs1eq, hs2eq, hopeq]
        obtain ⟨m', hm', M', hno', hM'⟩ := cdag_elim_equiv_gate M hn hno0 hM hess ⟨g + 1, hg⟩ (n + g) (by dsimp; omega) hev_eq
        exact hmin m' hm' M' hno' hM'
      have hkey_lt : colexKey n M g < colexKey n M (g + 1) := by omega
      simp only [colexKey, show g < n by omega, hg, dite_true, Nat.add_assoc] at hkey_lt
      rcases nat_mul_add_lt_imp hr1 hr2 hkey_lt with hs2_lt | ⟨hs2_eq, hr_lt⟩
      · exact Or.inl hs2_lt
      · right; refine ⟨hs2_eq, ?_⟩
        by_cases hs1_lt : M.s1 ⟨g, by omega⟩ < M.s1 ⟨g + 1, hg⟩
        · exact Or.inl hs1_lt
        · have hs1_eq : M.s1 ⟨g, by omega⟩ = M.s1 ⟨g + 1, hg⟩ := by omega
          right; exact ⟨hs1_eq, Fin.ext (by omega), Fin.ext (by omega)⟩
  -- S1 absorption / idempotence
  have hs1_abs : ∀ (h_i g_i : Fin n), h_i.val < g_i.val → ∀ a,
      (M.s1 h_i = a ∨ M.s2 h_i = a) → M.s1 g_i = a → M.s2 g_i = n + h_i.val → False := by
    intro hi gi hhg a hha hs1g hs2g
    by_cases hopeq : M.op gi = M.op hi
    · have hev : ∀ x, M.evalK x n (n + gi.val) = M.evalK x n (n + hi.val) := fun x => by
        rw [CDag.evalK_gate M x gi, hs1g, hs2g, CDag.evalK_gate M x hi, hopeq]
        rcases hha with rfl | rfl
        · by_cases ho0 : M.op hi = 0
          · cases M.evalK x n (M.s1 hi) <;> cases M.evalK x n (M.s2 hi) <;> simp [gateApply, ho0]
          · have ho1 : M.op hi = 1 := fin3_eq_one ho0 (hno hi)
            cases M.evalK x n (M.s1 hi) <;> cases M.evalK x n (M.s2 hi) <;> simp [gateApply, ho1]
        · by_cases ho0 : M.op hi = 0
          · cases M.evalK x n (M.s1 hi) <;> cases M.evalK x n (M.s2 hi) <;> simp [gateApply, ho0]
          · have ho1 : M.op hi = 1 := fin3_eq_one ho0 (hno hi)
            cases M.evalK x n (M.s1 hi) <;> cases M.evalK x n (M.s2 hi) <;> simp [gateApply, ho1]
      obtain ⟨m', hm', M', hno', hM'⟩ := cdag_elim_equiv_gate M hn hno0 hM hess gi (n + hi.val) (by omega) hev
      exact hmin m' hm' M' hno' hM'
    · have hev : ∀ x, M.evalK x n (n + gi.val) = M.evalK x n a := fun x => by
        rw [CDag.evalK_gate M x gi, hs1g, hs2g, CDag.evalK_gate M x hi]
        rcases hha with rfl | rfl
        · by_cases ho0 : M.op hi = 0
          · have hgo1 : M.op gi = 1 := fin3_eq_one (by rw [← ho0]; exact hopeq) (hno gi)
            cases M.evalK x n (M.s1 hi) <;> cases M.evalK x n (M.s2 hi) <;> simp [gateApply, ho0, hgo1]
          · have ho1 : M.op hi = 1 := fin3_eq_one ho0 (hno hi)
            have hgo0 : M.op gi = 0 := by by_contra hne; exact hopeq ((fin3_eq_one hne (hno gi)).trans ho1.symm)
            cases M.evalK x n (M.s1 hi) <;> cases M.evalK x n (M.s2 hi) <;> simp [gateApply, ho1, hgo0]
        · by_cases ho0 : M.op hi = 0
          · have hgo1 : M.op gi = 1 := fin3_eq_one (by rw [← ho0]; exact hopeq) (hno gi)
            cases M.evalK x n (M.s1 hi) <;> cases M.evalK x n (M.s2 hi) <;> simp [gateApply, ho0, hgo1]
          · have ho1 : M.op hi = 1 := fin3_eq_one ho0 (hno hi)
            have hgo0 : M.op gi = 0 := by by_contra hne; exact hopeq ((fin3_eq_one hne (hno gi)).trans ho1.symm)
            cases M.evalK x n (M.s1 hi) <;> cases M.evalK x n (M.s2 hi) <;> simp [gateApply, ho1, hgo0]
      have ha_lt : a < n + gi.val := by have := M.hs1 gi; omega
      obtain ⟨m', hm', M', hno', hM'⟩ := cdag_elim_equiv_gate M hn hno0 hM hess gi a ha_lt hev
      exact hmin m' hm' M' hno' hM'
  -- Now verify every block of encMonoFO2 under mkAssign M rows
  refine ⟨mkAssign M rows, fun c hc => ?_⟩
  simp only [encMonoFO2, List.mem_append] at hc
  rcases hc with (((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc
  -- 1. encOp
  · simp only [encOp, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨g, hg, rfl | rfl⟩ := hc
    · by_cases h0 : M.op ⟨g, hg⟩ = 0
      · exact sat_pos (vOp g 0) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [h0]) (by simp)
      · have h1 : M.op ⟨g, hg⟩ = 1 := fin3_eq_one h0 (hno ⟨g, hg⟩)
        exact sat_pos (vOp g 1) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [h1]) (by simp)
    · by_cases h0 : M.op ⟨g, hg⟩ = 0
      · exact sat_neg (vOp g 1) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [h0]) (by simp)
      · exact sat_neg (vOp g 0) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [show (M.op ⟨g, hg⟩).val ≠ 0 from fun he => h0 (Fin.ext he)]) (by simp)
  -- 2. encSel
  · simp only [encSel, List.mem_flatMap, List.mem_range, List.mem_append] at hc
    obtain ⟨g, hg, hc⟩ := hc
    have hWle : n + g ≤ mfS n := by unfold mfS; omega
    rcases hc with ((hc | hc) | hc) | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact sat_pos (vAGe n g 0) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp) (by simp)
      · exact sat_pos (vBGe n g 0) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨w, hw, rfl | rfl⟩ := hc
      · by_cases hle : w + 1 ≤ M.s1 ⟨g, hg⟩
        · exact sat_pos (vAGe n g w) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp; omega) (by simp)
        · exact sat_neg (vAGe n g (w + 1)) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp; omega) (by simp)
      · by_cases hle : w + 1 ≤ M.s2 ⟨g, hg⟩
        · exact sat_pos (vBGe n g w) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp; omega) (by simp)
        · exact sat_neg (vBGe n g (w + 1)) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp; omega) (by simp)
    · obtain ⟨w, hw, hc⟩ := hc
      split_ifs at hc with hlt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · by_cases h : M.s1 ⟨g, hg⟩ = w
          · exact sat_pos (vAGe n g w) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp [h]) (by simp)
          · exact sat_neg (vSelA n g w) (by rw [mkAssign_vSelA M rows hg (by omega)]; simp [h]) (by simp)
        · by_cases h : M.s1 ⟨g, hg⟩ = w
          · exact sat_neg (vAGe n g (w + 1)) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp [h]) (by simp)
          · exact sat_neg (vSelA n g w) (by rw [mkAssign_vSelA M rows hg (by omega)]; simp [h]) (by simp)
        · by_cases h1 : w ≤ M.s1 ⟨g, hg⟩
          · by_cases h2 : w + 1 ≤ M.s1 ⟨g, hg⟩
            · exact sat_pos (vAGe n g (w + 1)) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp [h2]) (by simp)
            · exact sat_pos (vSelA n g w) (by rw [mkAssign_vSelA M rows hg (by omega)]; simp; omega) (by simp)
          · exact sat_neg (vAGe n g w) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp [h1]) (by simp)
        · by_cases h : M.s2 ⟨g, hg⟩ = w
          · exact sat_pos (vBGe n g w) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp [h]) (by simp)
          · exact sat_neg (vSelB n g w) (by rw [mkAssign_vSelB M rows hg (by omega)]; simp [h]) (by simp)
        · by_cases h : M.s2 ⟨g, hg⟩ = w
          · exact sat_neg (vBGe n g (w + 1)) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp [h]) (by simp)
          · exact sat_neg (vSelB n g w) (by rw [mkAssign_vSelB M rows hg (by omega)]; simp [h]) (by simp)
        · by_cases h1 : w ≤ M.s2 ⟨g, hg⟩
          · by_cases h2 : w + 1 ≤ M.s2 ⟨g, hg⟩
            · exact sat_pos (vBGe n g (w + 1)) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp [h2]) (by simp)
            · exact sat_pos (vSelB n g w) (by rw [mkAssign_vSelB M rows hg (by omega)]; simp; omega) (by simp)
          · exact sat_neg (vBGe n g w) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp [h1]) (by simp)
        · by_cases h1 : w ≤ M.s1 ⟨g, hg⟩
          · exact sat_pos (vBGe n g (w + 1)) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp; have := hord_lt ⟨g, hg⟩; omega) (by simp)
          · exact sat_neg (vAGe n g w) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp [h1]) (by simp)
      · have hweq : w = n + g - 1 := by omega
        have hs2lt : M.s2 ⟨g, hg⟩ < n + g := M.hs2 ⟨g, hg⟩
        have hs1lt : M.s1 ⟨g, hg⟩ < w := by have := hord_lt ⟨g, hg⟩; omega
        have hs2le : M.s2 ⟨g, hg⟩ ≤ w := by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · exact sat_neg (vSelA n g w) (by rw [mkAssign_vSelA M rows hg (by omega)]; simp; omega) (by simp)
        · exact sat_neg (vAGe n g w) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp; omega) (by simp)
        · by_cases h : M.s2 ⟨g, hg⟩ = w
          · exact sat_pos (vBGe n g w) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp [h]) (by simp)
          · exact sat_neg (vSelB n g w) (by rw [mkAssign_vSelB M rows hg (by omega)]; simp [h]) (by simp)
        · by_cases h : M.s2 ⟨g, hg⟩ = w
          · exact sat_pos (vSelB n g w) (by rw [mkAssign_vSelB M rows hg (by omega)]; simp [h]) (by simp)
          · exact sat_neg (vBGe n g w) (by rw [mkAssign_vBGe M rows hg (by omega)]; simp; omega) (by simp)
        · exact sat_neg (vAGe n g w) (by rw [mkAssign_vAGe M rows hg (by omega)]; simp; omega) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨w, hw, rfl | rfl | rfl⟩ := hc
      · by_cases h : M.s1 ⟨g, hg⟩ = w
        · exact sat_pos (vUses n g w) (by rw [mkAssign_vUses M rows hg (by omega)]; simp [h]) (by simp)
        · exact sat_neg (vSelA n g w) (by rw [mkAssign_vSelA M rows hg (by omega)]; simp [h]) (by simp)
      · by_cases h : M.s2 ⟨g, hg⟩ = w
        · exact sat_pos (vUses n g w) (by rw [mkAssign_vUses M rows hg (by omega)]; simp [h]) (by simp)
        · exact sat_neg (vSelB n g w) (by rw [mkAssign_vSelB M rows hg (by omega)]; simp [h]) (by simp)
      · by_cases h1 : M.s1 ⟨g, hg⟩ = w
        · exact sat_pos (vSelA n g w) (by rw [mkAssign_vSelA M rows hg (by omega)]; simp [h1]) (by simp)
        · by_cases h2 : M.s2 ⟨g, hg⟩ = w
          · exact sat_pos (vSelB n g w) (by rw [mkAssign_vSelB M rows hg (by omega)]; simp [h2]) (by simp)
          · exact sat_neg (vUses n g w) (by rw [mkAssign_vUses M rows hg (by omega)]; simp [h1, h2]) (by simp)
  -- 3. encUsed
  · simp only [encUsed, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hc
    rcases hc with (hc | rfl) | hc
    · obtain ⟨hi, hhi, rfl⟩ := hc
      have h1 := hpos (n + hi) (by omega); unfold fanout at h1
      have hex_r : ∃ j : Fin n, M.s1 j = n + hi ∨ M.s2 j = n + hi := by
        by_cases hc1 : 0 < (Finset.univ.filter fun j : Fin n => M.s1 j = n + hi).card
        · obtain ⟨j, hj⟩ := Finset.card_pos.1 hc1; exact ⟨j, Or.inl (Finset.mem_filter.1 hj).2⟩
        · have hc2 : 0 < (Finset.univ.filter fun j : Fin n => M.op j ≠ 2 ∧ M.s2 j = n + hi).card := by omega
          obtain ⟨j, hj⟩ := Finset.card_pos.1 hc2; exact ⟨j, Or.inr (Finset.mem_filter.1 hj).2.2⟩
      obtain ⟨j, hj⟩ := hex_r
      have hjgt : hi < j.val := by
        rcases hj with h' | h'
        · have := M.hs1 j; omega
        · have := M.hs2 j; omega
      have hmem : posL (vUses n j.val (n + hi)) ∈ (List.range (n - (hi + 1))).map fun d => posL (vUses n (hi + 1 + d) (n + hi)) := by
        simp only [List.mem_map, List.mem_range]; exact ⟨j.val - (hi + 1), by omega, by rw [show hi + 1 + (j.val - (hi + 1)) = j.val by omega]⟩
      exact sat_pos (vUses n j.val (n + hi)) (by rw [mkAssign_vUses M rows j.isLt (by unfold mfS; omega)]; simp [hj]) hmem
    · exact sat_pos (vSelB n (n - 1) (2 * n - 2)) (by rw [mkAssign_vSelB M rows (by omega) (by unfold mfS; omega)]; simp [hs2_last]) (by simp)
    · obtain ⟨i, hi, rfl⟩ := hc
      have h1 := hpos i (by omega); unfold fanout at h1
      have hex_r : ∃ j : Fin n, M.s1 j = i ∨ M.s2 j = i := by
        by_cases hc1 : 0 < (Finset.univ.filter fun j : Fin n => M.s1 j = i).card
        · obtain ⟨j, hj⟩ := Finset.card_pos.1 hc1; exact ⟨j, Or.inl (Finset.mem_filter.1 hj).2⟩
        · have hc2 : 0 < (Finset.univ.filter fun j : Fin n => M.op j ≠ 2 ∧ M.s2 j = i).card := by omega
          obtain ⟨j, hj⟩ := Finset.card_pos.1 hc2; exact ⟨j, Or.inr (Finset.mem_filter.1 hj).2.2⟩
      obtain ⟨j, hj⟩ := hex_r
      have hmem : posL (vUses n j.val i) ∈ (List.range n).map fun g => posL (vUses n g i) :=
        List.mem_map.2 ⟨j.val, List.mem_range.2 j.isLt, rfl⟩
      exact sat_pos (vUses n j.val i) (by rw [mkAssign_vUses M rows j.isLt (by unfold mfS; omega)]; simp [hj]) hmem
  -- 4. encFo2
  · simp only [encFo2, List.mem_append, List.mem_flatMap, List.mem_range] at hc
    rcases hc with ⟨w, hw, hc⟩ | ⟨w1, hw1, hc⟩
    · have hwlt : w < 2 * n - 1 := by unfold mfS at hw; omega
      let sg := if w < n then 0 else w - n + 1
      have hsg_le : sg ≤ n := by dsimp [sg]; split_ifs <;> omega
      by_cases hnot : (!if w < n then allowIn.contains w else allowGate) = true
      · rw [ite_cond_eq_true _ _ (eq_true hnot)] at hc
        have hle1 : fanout M w ≤ 1 := by
          by_cases hwn : w < n
          · simp only [hwn, ite_true, Bool.not_eq_true'] at hnot
            exact hfo_in M hno0 hpos hM ⟨w, hwn⟩ (by rw [hnot]; decide)
          · simp only [hwn, ite_false, Bool.not_eq_true'] at hnot
            have := hfo_gate hnot M hno0 hpos hM ⟨w - n, by omega⟩ (by dsimp; omega)
            rwa [show n + (w - n) = w by omega] at this
        simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range] at hc
        rcases hc with rfl | ⟨d1, hd1, d2, hd2, rfl⟩
        · exact sat_neg (vFo2 n w) (by rw [mkAssign_vFo2 M rows hw]; simp; omega) (by simp)
        · let g1 := sg + d1; let g2 := g1 + 1 + d2
          have hg1 : g1 < n := by omega
          have hg2 : g2 < n := by omega
          by_cases hu1 : M.s1 ⟨g1, hg1⟩ = w ∨ M.s2 ⟨g1, hg1⟩ = w
          · by_cases hu2 : M.s1 ⟨g2, hg2⟩ = w ∨ M.s2 ⟨g2, hg2⟩ = w
            · exfalso; have := fanout_ge_two_of_ne M hno (show (⟨g1, hg1⟩ : Fin n) ≠ ⟨g2, hg2⟩ by intro he; have := congrArg Fin.val he; dsimp at this; omega) hu1 hu2; omega
            · exact sat_neg (vUses n g2 w) (by rw [mkAssign_vUses M rows hg2 hw]; simp [hu2]) (by simp [g1, g2, sg])
          · exact sat_neg (vUses n g1 w) (by rw [mkAssign_vUses M rows hg1 hw]; simp [hu1]) (by simp [g1, sg])
      · rw [ite_cond_eq_false _ _ (eq_false hnot)] at hc
        simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_singleton, List.mem_map] at hc
        obtain ⟨d1, hd1, d2, hd2, hc⟩ := hc
        let g1 := sg + d1; let g2 := g1 + 1 + d2
        have hg1 : g1 < n := by omega
        have hg2 : g2 < n := by omega
        rcases hc with rfl | ⟨d3, hd3, rfl⟩
        · by_cases hu1 : M.s1 ⟨g1, hg1⟩ = w ∨ M.s2 ⟨g1, hg1⟩ = w
          · by_cases hu2 : M.s1 ⟨g2, hg2⟩ = w ∨ M.s2 ⟨g2, hg2⟩ = w
            · have h2 := fanout_ge_two_of_ne M hno (show (⟨g1, hg1⟩ : Fin n) ≠ ⟨g2, hg2⟩ by intro he; have := congrArg Fin.val he; dsimp at this; omega) hu1 hu2
              exact sat_pos (vFo2 n w) (by rw [mkAssign_vFo2 M rows hw]; simp [h2]) (by simp)
            · exact sat_neg (vUses n g2 w) (by rw [mkAssign_vUses M rows hg2 hw]; simp [hu2]) (by simp [g1, g2, sg])
          · exact sat_neg (vUses n g1 w) (by rw [mkAssign_vUses M rows hg1 hw]; simp [hu1]) (by simp [g1, sg])
        · let g3 := g2 + 1 + d3
          have hg3 : g3 < n := by omega
          by_cases hu1 : M.s1 ⟨g1, hg1⟩ = w ∨ M.s2 ⟨g1, hg1⟩ = w
          · by_cases hu2 : M.s1 ⟨g2, hg2⟩ = w ∨ M.s2 ⟨g2, hg2⟩ = w
            · by_cases hu3 : M.s1 ⟨g3, hg3⟩ = w ∨ M.s2 ⟨g3, hg3⟩ = w
              · exfalso
                have h3 := fanout_ge_three_of_ne M hno
                  (show (⟨g1, hg1⟩ : Fin n) ≠ ⟨g2, hg2⟩ by intro he; have := congrArg Fin.val he; dsimp at this; omega)
                  (show (⟨g1, hg1⟩ : Fin n) ≠ ⟨g3, hg3⟩ by intro he; have := congrArg Fin.val he; dsimp at this; omega)
                  (show (⟨g2, hg2⟩ : Fin n) ≠ ⟨g3, hg3⟩ by intro he; have := congrArg Fin.val he; dsimp at this; omega)
                  hu1 hu2 hu3
                have := hfo_le2 w hwlt; omega
              · exact sat_neg (vUses n g3 w) (by rw [mkAssign_vUses M rows hg3 hw]; simp [hu3]) (by simp [g1, g2, g3, sg])
            · exact sat_neg (vUses n g2 w) (by rw [mkAssign_vUses M rows hg2 hw]; simp [hu2]) (by simp [g1, g2, sg])
          · exact sat_neg (vUses n g1 w) (by rw [mkAssign_vUses M rows hg1 hw]; simp [hu1]) (by simp [g1, sg])
    · simp only [List.mem_map, List.mem_range] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      let w2 := w1 + 1 + d
      have hw1lt : w1 < 2 * n - 1 := by unfold mfS at hw1; omega
      have hw2lt : w2 < 2 * n - 1 := by unfold mfS at hw1 hd; omega
      by_cases h1 : 2 ≤ fanout M w1
      · have hne : w2 ≠ wstar := by
          have : w1 = wstar := by by_contra hn'; have := huniq_fo w1 hw1lt hn'; omega
          omega
        have hfo2 := huniq_fo w2 hw2lt hne
        exact sat_neg (vFo2 n w2) (by rw [mkAssign_vFo2 M rows (by unfold mfS; omega)]; simp; omega) (by simp [w2])
      · exact sat_neg (vFo2 n w1) (by rw [mkAssign_vFo2 M rows hw1]; simp [h1]) (by simp)
  -- 5. encColex
  · simp only [encColex, List.mem_flatMap, List.mem_range, List.mem_append] at hc
    obtain ⟨g, hg, hc⟩ := hc
    have hg1 : g + 1 < n := by omega
    have hcx := hcolex g hg1
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · simp only [List.mem_map, List.mem_range] at hc; obtain ⟨d, hd, rfl⟩ := hc
      by_cases h1 : 1 + d ≤ M.s2 ⟨g, by omega⟩
      · have h2 : 1 + d ≤ M.s2 ⟨g + 1, hg1⟩ := by rcases hcx with hlt | ⟨heq, _⟩ <;> omega
        exact sat_pos (vBGe n (g + 1) (1 + d)) (by rw [mkAssign_vBGe M rows hg1 (by unfold mfS; omega)]; simp [h2]) (by simp)
      · exact sat_neg (vBGe n g (1 + d)) (by rw [mkAssign_vBGe M rows (by omega) (by unfold mfS; omega)]; simp [h1]) (by simp)
    · simp only [List.mem_map, List.mem_range] at hc; obtain ⟨v, hv, rfl⟩ := hc
      by_cases h1 : M.s2 ⟨g, by omega⟩ = v
      · by_cases h2 : M.s2 ⟨g + 1, hg1⟩ = v
        · exact sat_pos (vEqB n g) (by rw [mkAssign_vEqB M rows hg1]; simp [h1, h2]) (by simp)
        · exact sat_neg (vSelB n (g + 1) v) (by rw [mkAssign_vSelB M rows hg1 (by unfold mfS; omega)]; simp [h2]) (by simp)
      · exact sat_neg (vSelB n g v) (by rw [mkAssign_vSelB M rows (by omega) (by unfold mfS; omega)]; simp [h1]) (by simp)
    · simp only [List.mem_map, List.mem_range] at hc; obtain ⟨d, hd, rfl⟩ := hc
      by_cases heqb : M.s2 ⟨g, by omega⟩ = M.s2 ⟨g + 1, hg1⟩
      · by_cases h1 : 1 + d ≤ M.s1 ⟨g, by omega⟩
        · have h2 : 1 + d ≤ M.s1 ⟨g + 1, hg1⟩ := by rcases hcx with hlt | ⟨_, hlt | ⟨heq, _⟩⟩ <;> omega
          exact sat_pos (vAGe n (g + 1) (1 + d)) (by rw [mkAssign_vAGe M rows hg1 (by unfold mfS; omega)]; simp [h2]) (by simp)
        · exact sat_neg (vAGe n g (1 + d)) (by rw [mkAssign_vAGe M rows (by omega) (by unfold mfS; omega)]; simp [h1]) (by simp)
      · exact sat_neg (vEqB n g) (by rw [mkAssign_vEqB M rows hg1]; simp [heqb]) (by simp)
    · simp only [List.mem_map, List.mem_range] at hc; obtain ⟨u, hu, rfl⟩ := hc
      by_cases heqb : M.s2 ⟨g, by omega⟩ = M.s2 ⟨g + 1, hg1⟩
      · by_cases h1 : M.s1 ⟨g, by omega⟩ = u
        · by_cases h2 : M.s1 ⟨g + 1, hg1⟩ = u
          · exact sat_pos (vEqAB n g) (by rw [mkAssign_vEqAB M rows hg1]; simp [heqb, h1, h2]) (by simp)
          · exact sat_neg (vSelA n (g + 1) u) (by rw [mkAssign_vSelA M rows hg1 (by unfold mfS; omega)]; simp [h2]) (by simp)
        · exact sat_neg (vSelA n g u) (by rw [mkAssign_vSelA M rows (by omega) (by unfold mfS; omega)]; simp [h1]) (by simp)
      · exact sat_neg (vEqB n g) (by rw [mkAssign_vEqB M rows hg1]; simp [heqb]) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · by_cases heq : M.s2 ⟨g, by omega⟩ = M.s2 ⟨g + 1, hg1⟩ ∧ M.s1 ⟨g, by omega⟩ = M.s1 ⟨g + 1, hg1⟩
        · have hop : M.op ⟨g, by omega⟩ = 0 := by
            rcases hcx with hlt | ⟨_, hlt | ⟨_, h0, _⟩⟩
            · omega
            · omega
            · exact h0
          exact sat_pos (vOp g 0) (by rw [mkAssign_vOp M rows (by omega) (by omega)]; simp [hop]) (by simp)
        · exact sat_neg (vEqAB n g) (by rw [mkAssign_vEqAB M rows hg1]; simp [heq]) (by simp)
      · by_cases heq : M.s2 ⟨g, by omega⟩ = M.s2 ⟨g + 1, hg1⟩ ∧ M.s1 ⟨g, by omega⟩ = M.s1 ⟨g + 1, hg1⟩
        · have hop : M.op ⟨g + 1, hg1⟩ = 1 := by
            rcases hcx with hlt | ⟨_, hlt | ⟨_, _, h1⟩⟩
            · omega
            · omega
            · exact h1
          exact sat_pos (vOp (g + 1) 1) (by rw [mkAssign_vOp M rows hg1 (by omega)]; simp [hop]) (by simp)
        · exact sat_neg (vEqAB n g) (by rw [mkAssign_vEqAB M rows hg1]; simp [heq]) (by simp)
  -- 6. encS1
  · simp only [encS1, List.mem_flatMap, List.mem_map, List.mem_range] at hc
    obtain ⟨hi, hhi, d, hd, aw, haw, rfl⟩ := hc
    let g := hi + 1 + d
    have hg : g < n := by omega
    by_cases hu : M.s1 ⟨hi, by omega⟩ = aw ∨ M.s2 ⟨hi, by omega⟩ = aw
    · by_cases h1 : M.s1 ⟨g, hg⟩ = aw
      · by_cases h2 : M.s2 ⟨g, hg⟩ = n + hi
        · exact False.elim (hs1_abs ⟨hi, by omega⟩ ⟨g, hg⟩ (by dsimp [g]; omega) aw hu h1 h2)
        · exact sat_neg (vSelB n g (n + hi)) (by rw [mkAssign_vSelB M rows hg (by unfold mfS; omega)]; simp [h2]) (by simp [g])
      · exact sat_neg (vSelA n g aw) (by rw [mkAssign_vSelA M rows hg (by unfold mfS; omega)]; simp [h1]) (by simp [g])
    · exact sat_neg (vUses n hi aw) (by rw [mkAssign_vUses M rows (by omega) (by unfold mfS; omega)]; simp [hu]) (by simp)
  -- 7. encAssoc
  · simp only [encAssoc, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨hi, hhi, d, hd, aw, haw, hc⟩ := hc
    let g := hi + 1 + d
    have hhi_lt : hi < n := by omega
    have hg : g < n := by omega
    have handle : ∀ (opv : ℕ) (hopv : opv < 2),
        ClauseSat (mkAssign M rows) ([negL (vOp hi opv), negL (vOp g opv), negL (vSelB n g (n + hi)), negL (vSelA n g aw), negL (vBGe n hi (aw + 1))] ++
          ((List.range (n - (hi + 1))).filterMap fun d' => let gp := hi + 1 + d'; if gp != g then some (posL (vUses n gp (n + hi))) else none)) := by
      intro opv hopv
      by_cases hoh : (M.op ⟨hi, hhi_lt⟩).val = opv
      · by_cases hog : (M.op ⟨g, hg⟩).val = opv
        · by_cases hsb : M.s2 ⟨g, hg⟩ = n + hi
          · by_cases hsa : M.s1 ⟨g, hg⟩ = aw
            · by_cases hbg : aw + 1 ≤ M.s2 ⟨hi, hhi_lt⟩
              · by_cases hoth : ∃ gp : Fin n, hi < gp.val ∧ gp.val ≠ g ∧ (M.s1 gp = n + hi ∨ M.s2 gp = n + hi)
                · obtain ⟨gp, hgp1, hgp2, hgpu⟩ := hoth
                  have hmem : posL (vUses n gp.val (n + hi)) ∈
                      ((List.range (n - (hi + 1))).filterMap fun d' => let gp' := hi + 1 + d'; if gp' != g then some (posL (vUses n gp' (n + hi))) else none) := by
                    rw [List.mem_filterMap]
                    refine ⟨gp.val - (hi + 1), List.mem_range.2 (by omega), ?_⟩
                    simp [show hi + 1 + (gp.val - (hi + 1)) = gp.val by omega, hgp2]
                  exact sat_pos (vUses n gp.val (n + hi)) (by rw [mkAssign_vUses M rows gp.isLt (by unfold mfS; omega)]; simp [hgpu]) (List.mem_append_right _ hmem)
                · exfalso
                  have hane : aw ≠ M.s1 ⟨hi, hhi_lt⟩ := fun he => hs1_abs ⟨hi, hhi_lt⟩ ⟨g, hg⟩ (by dsimp [g]; omega) aw (Or.inl he.symm) hsa hsb
                  have honly : ∀ j : Fin n, j ≠ ⟨g, hg⟩ → M.s1 j ≠ n + hi ∧ M.s2 j ≠ n + hi := fun j hj => by
                    constructor <;> intro he
                    · have : hi < j.val := by have := M.hs1 j; omega
                      exact hoth ⟨j, this, fun h' => hj (Fin.ext h'), Or.inl he⟩
                    · have : hi < j.val := by have := M.hs2 j; omega
                      exact hoth ⟨j, this, fun h' => hj (Fin.ext h'), Or.inr he⟩
                  let M' := M.reassoc hno ⟨hi, hhi_lt⟩ ⟨g, hg⟩ (by dsimp [g]; omega) aw hane (by omega)
                  have hM'ev : ∀ x, M'.eval x = h x := fun x => by
                    rw [← hM x]; dsimp [CDag.eval]
                    exact CDag.evalK_reassoc M hno ⟨hi, hhi_lt⟩ ⟨g, hg⟩ (by dsimp [g]; omega) aw hane (by omega)
                      (Fin.ext (hoh.trans hog.symm)) hsa hsb honly x n le_rfl (n + n - 1) (by omega) (by dsimp; omega)
                  have hcw_le := hcolex_min M' (M.notCount_reassoc hno _ _ _ _ _ _) hM'ev
                  have hpref : ∀ i < hi, colexKey n M i = colexKey n M' i := fun i hlt => by
                    simp [colexKey, M', CDag.reassoc, show i < n by omega,
                      show (⟨i, by omega⟩ : Fin n) ≠ ⟨hi, hhi_lt⟩ by intro he; have := congrArg Fin.val he; dsimp at this; omega,
                      show (⟨i, by omega⟩ : Fin n) ≠ ⟨g, hg⟩ by intro he; have := congrArg Fin.val he; dsimp [g] at this; omega]
                  have hk_lt : colexKey n M' hi < colexKey n M hi := by
                    simp only [colexKey, hhi_lt, dite_true, M', CDag.reassoc, ite_true]
                    have hlt2 : max aw (M.s1 ⟨hi, hhi_lt⟩) < M.s2 ⟨hi, hhi_lt⟩ := max_lt (by omega) (hord_lt ⟨hi, hhi_lt⟩)
                    have h1 : min aw (M.s1 ⟨hi, hhi_lt⟩) * 2 + (M.op ⟨hi, hhi_lt⟩).val < 4 * n := by
                      have := M.hs1 ⟨hi, hhi_lt⟩; have := (M.op ⟨hi, hhi_lt⟩).isLt; omega
                    have hmul : (max aw (M.s1 ⟨hi, hhi_lt⟩) + 1) * (4 * n) ≤ M.s2 ⟨hi, hhi_lt⟩ * (4 * n) :=
                      Nat.mul_le_mul_right _ hlt2
                    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
                  have hcw_lt : colexWord n M' < colexWord n M :=
                    lexWord_lt_of hpref hk_lt n hhi_lt fun i hi' =>
                      colexKey_lt M' (fun j hj => by have : 0 < notCount M' := Finset.card_pos.2 ⟨j, by simp [hj]⟩; have hnoM' : notCount M' = 0 := M.notCount_reassoc hno ⟨hi, hhi_lt⟩ ⟨g, hg⟩ (by dsimp [g]; omega) aw hane (by omega); omega) hi'
                  omega
              · exact sat_neg (vBGe n hi (aw + 1)) (by rw [mkAssign_vBGe M rows hhi_lt (by unfold mfS; omega)]; simp [hbg]) (by simp)
            · exact sat_neg (vSelA n g aw) (by rw [mkAssign_vSelA M rows hg (by unfold mfS; omega)]; simp [hsa]) (by simp)
          · exact sat_neg (vSelB n g (n + hi)) (by rw [mkAssign_vSelB M rows hg (by unfold mfS; omega)]; simp [hsb]) (by simp)
        · exact sat_neg (vOp g opv) (by rw [mkAssign_vOp M rows hg hopv]; simp [hog]) (by simp)
      · exact sat_neg (vOp hi opv) (by rw [mkAssign_vOp M rows hhi_lt hopv]; simp [hoh]) (by simp)
    rcases hc with rfl | rfl
    · exact handle 0 (by omega)
    · exact handle 1 (by omega)
  -- 8. encSym
  · simp only [encSym, List.mem_flatMap, List.mem_map, List.mem_range] at hc
    obtain ⟨p, hp, g, hg, rfl⟩ := hc
    have hsp := hsym p hp; unfold SymPairOk at hsp
    split_ifs at hsp with hp12
    obtain ⟨hp12a, hp2n⟩ := hp12
    by_cases hub : M.s1 ⟨g, hg⟩ = p.2 ∨ M.s2 ⟨g, hg⟩ = p.2
    · by_cases hex_a : ∃ gp : Fin n, gp.val ≤ g ∧ (M.s1 gp = p.1 ∨ M.s2 gp = p.1)
      · obtain ⟨gp, hgp, hua⟩ := hex_a
        have hmem : posL (vUses n gp.val p.1) ∈ (List.range (g + 1)).map fun gp' => posL (vUses n gp' p.1) :=
          List.mem_map.2 ⟨gp.val, List.mem_range.2 (by omega), rfl⟩
        exact sat_pos (vUses n gp.val p.1) (by rw [mkAssign_vUses M rows gp.isLt (by unfold mfS; omega)]; simp [hua]) (List.mem_append_right _ hmem)
      · exfalso
        -- Take the LEAST gate g0 ≤ g reading p.2!
        have hex_b : ∃ g0 : ℕ, ∃ hg0 : g0 < n, M.s1 ⟨g0, hg0⟩ = p.2 ∨ M.s2 ⟨g0, hg0⟩ = p.2 := ⟨g, hg, hub⟩
        classical
        let g0 := Nat.find hex_b
        have hg0_le : g0 ≤ g := Nat.find_min' hex_b ⟨hg, hub⟩
        obtain ⟨hg0_lt, hg0_b⟩ : ∃ hg0 : g0 < n, M.s1 ⟨g0, hg0⟩ = p.2 ∨ M.s2 ⟨g0, hg0⟩ = p.2 := Nat.find_spec hex_b
        have hno_b_lt : ∀ i (hi : i < g0), M.s1 ⟨i, by omega⟩ ≠ p.2 ∧ M.s2 ⟨i, by omega⟩ ≠ p.2 := fun i hi => by
          have h := Nat.find_min hex_b hi
          exact ⟨fun h1 => h ⟨by omega, Or.inl h1⟩, fun h2 => h ⟨by omega, Or.inr h2⟩⟩
        have hno_a_le : ∀ i (hi : i ≤ g0), M.s1 ⟨i, by omega⟩ ≠ p.1 ∧ M.s2 ⟨i, by omega⟩ ≠ p.1 := fun i hi =>
          ⟨fun h1 => hex_a ⟨⟨i, by omega⟩, by dsimp; omega, Or.inl h1⟩, fun h2 => hex_a ⟨⟨i, by omega⟩, by dsimp; omega, Or.inr h2⟩⟩
        let π : Equiv.Perm (Fin n) := Equiv.swap ⟨p.1, by omega⟩ ⟨p.2, hp2n⟩
        let M' := M.permIn hno π
        have hM'ev : ∀ x, M'.eval x = h x := fun x => by
          rw [CDag.eval_permIn M (by omega) hno π x, hM, hsp x]
        have hcw_le := hcolex_min M' (M.notCount_permIn hno π) hM'ev
        have hpw_fix : ∀ w, w ≠ p.1 → w ≠ p.2 → permW π w = w := fun w h1 h2 => by
          unfold permW; split_ifs with hw
          · have : π ⟨w, hw⟩ = ⟨w, hw⟩ := Equiv.swap_apply_of_ne_of_ne (fun he => h1 (congrArg Fin.val he)) (fun he => h2 (congrArg Fin.val he))
            rw [this]
          · rfl
        have hpw_b : permW π p.2 = p.1 := by unfold permW; simp [hp2n, π]
        have hpref : ∀ i < g0, colexKey n M i = colexKey n M' i := fun i hi => by
          have hnb := hno_b_lt i hi; have hna := hno_a_le i (by omega)
          have e1 := hpw_fix (M.s1 ⟨i, by omega⟩) hna.1 hnb.1
          have e2 := hpw_fix (M.s2 ⟨i, by omega⟩) hna.2 hnb.2
          have hle : M.s1 ⟨i, by omega⟩ ≤ M.s2 ⟨i, by omega⟩ := Nat.le_of_lt (hord_lt ⟨i, by omega⟩)
          simp [colexKey, M', CDag.permIn, show i < n by omega, e1, e2, min_eq_left hle, max_eq_right hle]
        have hk_lt : colexKey n M' g0 < colexKey n M g0 := by
          simp only [colexKey, hg0_lt, dite_true, M', CDag.permIn]
          have hna := hno_a_le g0 le_rfl
          have hlt0 := hord_lt ⟨g0, hg0_lt⟩
          rcases hg0_b with hb1 | hb2
          · -- M.s1 g0 = p.2 < M.s2 g0, so M.s2 g0 ≠ p.1, p.2
            have he2 := hpw_fix (M.s2 ⟨g0, hg0_lt⟩) hna.2 (by omega)
            rw [hb1, hpw_b, he2]
            rw [min_eq_left (by omega : p.1 ≤ M.s2 ⟨g0, hg0_lt⟩), max_eq_right (by omega : p.1 ≤ M.s2 ⟨g0, hg0_lt⟩)]
            omega
          · -- M.s1 g0 < M.s2 g0 = p.2, so M.s1 g0 ≠ p.1, p.2
            have he1 := hpw_fix (M.s1 ⟨g0, hg0_lt⟩) hna.1 (by omega)
            rw [hb2, hpw_b, he1]
            have hmax : max (M.s1 ⟨g0, hg0_lt⟩) p.1 < p.2 := max_lt (by omega) hp12a
            have hmul : (max (M.s1 ⟨g0, hg0_lt⟩) p.1 + 1) * (4 * n) ≤ p.2 * (4 * n) := Nat.mul_le_mul_right _ hmax
            rw [Nat.add_mul, Nat.one_mul] at hmul
            have hmin_lt : min (M.s1 ⟨g0, hg0_lt⟩) p.1 * 2 + (M.op ⟨g0, hg0_lt⟩).val < 4 * n := by
              have := (M.op ⟨g0, hg0_lt⟩).isLt; omega
            omega
        have hcw_lt : colexWord n M' < colexWord n M :=
          lexWord_lt_of hpref hk_lt n hg0_lt fun i hi' =>
            colexKey_lt M' (fun j hj => by have : 0 < notCount M' := Finset.card_pos.2 ⟨j, by simp [hj]⟩; have hnoM' : notCount M' = 0 := M.notCount_permIn hno π; omega) hi'
        omega
    · exact sat_neg (vUses n g p.2) (by rw [mkAssign_vUses M rows hg (by unfold mfS; omega)]; simp [hub]) (by simp)
  -- 9. encRows
  · simp only [encRows, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_singleton] at hc
    obtain ⟨ri, hri, hc⟩ := hc
    let r := rows.getD ri 0; let x := bits n r
    rcases hc with hc | rfl
    · obtain ⟨g, hg, (hc | hc) | hc⟩ := hc
      · obtain ⟨u, hu, hc⟩ := hc
        by_cases hbit : (rows.getD ri 0).testBit u = true
        · simp only [hbit, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · by_cases hs : M.s1 ⟨g, hg⟩ = u
            · exact sat_pos (vVA n ri g) (by rw [mkAssign_vVA M rows ri hg, hs, CDag.evalK_in M _ hu]; exact hbit) (by simp)
            · exact sat_neg (vSelA n g u) (by rw [mkAssign_vSelA M rows hg (by unfold mfS; omega)]; simp [hs]) (by simp)
          · by_cases hs : M.s2 ⟨g, hg⟩ = u
            · exact sat_pos (vVB n ri g) (by rw [mkAssign_vVB M rows ri hg, hs, CDag.evalK_in M _ hu]; exact hbit) (by simp)
            · exact sat_neg (vSelB n g u) (by rw [mkAssign_vSelB M rows hg (by unfold mfS; omega)]; simp [hs]) (by simp)
        · have hbitF : (rows.getD ri 0).testBit u = false := by cases h' : (rows.getD ri 0).testBit u <;> simp_all
          simp only [hbitF, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · by_cases hs : M.s1 ⟨g, hg⟩ = u
            · exact sat_neg (vVA n ri g) (by rw [mkAssign_vVA M rows ri hg, hs, CDag.evalK_in M _ hu]; exact hbitF) (by simp)
            · exact sat_neg (vSelA n g u) (by rw [mkAssign_vSelA M rows hg (by unfold mfS; omega)]; simp [hs]) (by simp)
          · by_cases hs : M.s2 ⟨g, hg⟩ = u
            · exact sat_neg (vVB n ri g) (by rw [mkAssign_vVB M rows ri hg, hs, CDag.evalK_in M _ hu]; exact hbitF) (by simp)
            · exact sat_neg (vSelB n g u) (by rw [mkAssign_vSelB M rows hg (by unfold mfS; omega)]; simp [hs]) (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        obtain ⟨hi, hhi, rfl | rfl | rfl | rfl⟩ := hc
        · by_cases hs : M.s1 ⟨g, hg⟩ = n + hi
          · cases hv : M.evalK x n (n + hi)
            · exact sat_neg (vVA n ri g) (by rw [mkAssign_vVA M rows ri hg, hs]; exact hv) (by simp)
            · exact sat_pos (vW n ri hi) (by rw [mkAssign_vW M rows ri (by omega)]; exact hv) (by simp)
          · exact sat_neg (vSelA n g (n + hi)) (by rw [mkAssign_vSelA M rows hg (by unfold mfS; omega)]; simp [hs]) (by simp)
        · by_cases hs : M.s1 ⟨g, hg⟩ = n + hi
          · cases hv : M.evalK x n (n + hi)
            · exact sat_neg (vW n ri hi) (by rw [mkAssign_vW M rows ri (by omega)]; exact hv) (by simp)
            · exact sat_pos (vVA n ri g) (by rw [mkAssign_vVA M rows ri hg, hs]; exact hv) (by simp)
          · exact sat_neg (vSelA n g (n + hi)) (by rw [mkAssign_vSelA M rows hg (by unfold mfS; omega)]; simp [hs]) (by simp)
        · by_cases hs : M.s2 ⟨g, hg⟩ = n + hi
          · cases hv : M.evalK x n (n + hi)
            · exact sat_neg (vVB n ri g) (by rw [mkAssign_vVB M rows ri hg, hs]; exact hv) (by simp)
            · exact sat_pos (vW n ri hi) (by rw [mkAssign_vW M rows ri (by omega)]; exact hv) (by simp)
          · exact sat_neg (vSelB n g (n + hi)) (by rw [mkAssign_vSelB M rows hg (by unfold mfS; omega)]; simp [hs]) (by simp)
        · by_cases hs : M.s2 ⟨g, hg⟩ = n + hi
          · cases hv : M.evalK x n (n + hi)
            · exact sat_neg (vW n ri hi) (by rw [mkAssign_vW M rows ri (by omega)]; exact hv) (by simp)
            · exact sat_pos (vVB n ri g) (by rw [mkAssign_vVB M rows ri hg, hs]; exact hv) (by simp)
          · exact sat_neg (vSelB n g (n + hi)) (by rw [mkAssign_vSelB M rows hg (by unfold mfS; omega)]; simp [hs]) (by simp)
      · have hgate := CDag.evalK_gate M x ⟨g, hg⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · by_cases ho : M.op ⟨g, hg⟩ = 0
          · cases ha : M.evalK x n (M.s1 ⟨g, hg⟩)
            · exact sat_neg (vW n ri g) (by rw [mkAssign_vW M rows ri hg, hgate, ho]; simp [gateApply, ha]) (by simp)
            · exact sat_pos (vVA n ri g) (by rw [mkAssign_vVA M rows ri hg]; exact ha) (by simp)
          · exact sat_neg (vOp g 0) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [show (M.op ⟨g, hg⟩).val ≠ 0 from fun h' => ho (Fin.ext h')]) (by simp)
        · by_cases ho : M.op ⟨g, hg⟩ = 0
          · cases hb : M.evalK x n (M.s2 ⟨g, hg⟩)
            · exact sat_neg (vW n ri g) (by rw [mkAssign_vW M rows ri hg, hgate, ho]; simp [gateApply, hb]) (by simp)
            · exact sat_pos (vVB n ri g) (by rw [mkAssign_vVB M rows ri hg]; exact hb) (by simp)
          · exact sat_neg (vOp g 0) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [show (M.op ⟨g, hg⟩).val ≠ 0 from fun h' => ho (Fin.ext h')]) (by simp)
        · by_cases ho : M.op ⟨g, hg⟩ = 0
          · cases ha : M.evalK x n (M.s1 ⟨g, hg⟩)
            · exact sat_neg (vVA n ri g) (by rw [mkAssign_vVA M rows ri hg]; exact ha) (by simp)
            · cases hb : M.evalK x n (M.s2 ⟨g, hg⟩)
              · exact sat_neg (vVB n ri g) (by rw [mkAssign_vVB M rows ri hg]; exact hb) (by simp)
              · exact sat_pos (vW n ri g) (by rw [mkAssign_vW M rows ri hg, hgate, ho]; simp [gateApply, ha, hb]) (by simp)
          · exact sat_neg (vOp g 0) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [show (M.op ⟨g, hg⟩).val ≠ 0 from fun h' => ho (Fin.ext h')]) (by simp)
        · by_cases ho : M.op ⟨g, hg⟩ = 1
          · cases ha : M.evalK x n (M.s1 ⟨g, hg⟩)
            · exact sat_neg (vVA n ri g) (by rw [mkAssign_vVA M rows ri hg]; exact ha) (by simp)
            · exact sat_pos (vW n ri g) (by rw [mkAssign_vW M rows ri hg, hgate, ho]; simp [gateApply, ha]) (by simp)
          · exact sat_neg (vOp g 1) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [show (M.op ⟨g, hg⟩).val ≠ 1 from fun h' => ho (Fin.ext h')]) (by simp)
        · by_cases ho : M.op ⟨g, hg⟩ = 1
          · cases hb : M.evalK x n (M.s2 ⟨g, hg⟩)
            · exact sat_neg (vVB n ri g) (by rw [mkAssign_vVB M rows ri hg]; exact hb) (by simp)
            · exact sat_pos (vW n ri g) (by rw [mkAssign_vW M rows ri hg, hgate, ho]; simp [gateApply, hb]) (by simp)
          · exact sat_neg (vOp g 1) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [show (M.op ⟨g, hg⟩).val ≠ 1 from fun h' => ho (Fin.ext h')]) (by simp)
        · by_cases ho : M.op ⟨g, hg⟩ = 1
          · cases ha : M.evalK x n (M.s1 ⟨g, hg⟩)
            · cases hb : M.evalK x n (M.s2 ⟨g, hg⟩)
              · exact sat_neg (vW n ri g) (by rw [mkAssign_vW M rows ri hg, hgate, ho]; simp [gateApply, ha, hb]) (by simp)
              · exact sat_pos (vVB n ri g) (by rw [mkAssign_vVB M rows ri hg]; exact hb) (by simp)
            · exact sat_pos (vVA n ri g) (by rw [mkAssign_vVA M rows ri hg]; exact ha) (by simp)
          · exact sat_neg (vOp g 1) (by rw [mkAssign_vOp M rows hg (by omega)]; simp [show (M.op ⟨g, hg⟩).val ≠ 1 from fun h' => ho (Fin.ext h')]) (by simp)
    · have hout : M.evalK (bits n (rows.getD ri 0)) n (n + (n - 1)) = h (bits n (rows.getD ri 0)) := by
        rw [show n + (n - 1) = n + n - 1 by omega]; exact hM (bits n (rows.getD ri 0))
      by_cases hhr : h (bits n (rows.getD ri 0)) = true
      · simp only [hhr, ite_true]
        exact sat_pos (vW n ri (n - 1)) (by rw [mkAssign_vW M rows ri (by omega), hout, hhr]) (by simp)
      · have hhrF : h (bits n (rows.getD ri 0)) = false := by cases h' : h (bits n (rows.getD ri 0)) <;> simp_all
        simp only [hhr]
        exact sat_neg (vW n ri (n - 1)) (by rw [mkAssign_vW M rows ri (by omega), hout, hhrF]) (by simp)

theorem mode_c_lower_anti {n : ℕ} (f : (Fin n → Bool) → Bool) (π : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (hanti : IsAnti f) (hess : ∀ i : Fin n, Ess f i)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = false)
    (p0 q0 : Fin n → Bool) (hp0 : IsMinterm (fun x => !(f x)) p0) (hq0 : IsMaxterm (fun x => !(f x)) q0)
    (hcard0 : 2 ≤ (Finset.univ.filter fun i : Fin n => p0 i = true ∧ q0 i = false).card)
    (p0' q0' : Fin n → Bool) (hp0' : IsMinterm (fun x => !(f (x ∘ π))) p0') (hq0' : IsMaxterm (fun x => !(f (x ∘ π))) q0')
    (hcard0' : 2 ≤ (Finset.univ.filter fun i : Fin n => p0' i = true ∧ q0' i = false).card)
    (rows : List ℕ) (allowIn : List ℕ) (allowGate : Bool) (symPairs : List (ℕ × ℕ))
    (inWits : Fin n → Bool × ℕ × ℕ)
    (hinWits : ∀ i : Fin n, ¬ allowIn.contains i.val →
      InputWitOk (fun x => !(f (x ∘ π))) i (inWits i).1 (inWits i).2.1 (inWits i).2.2)
    (modWits : Fin (2 ^ n) → ModWit)
    (hmodWits : allowGate = false → ∀ sm : Fin (2 ^ n),
      let c := (Finset.univ.filter fun i : Fin n => sm.val.testBit i.val = true).card
      2 ≤ c → c < n → ModWitOk (fun x => !(f (x ∘ π))) sm.val (modWits sm))
    (hsym : ∀ p ∈ symPairs, SymPairOk (fun x => !(f (x ∘ π))) p)
    (hunsat : ¬ FormulaSat (encMonoFO2 n (fun r => !(f (bits n r ∘ π))) rows allowIn allowGate symPairs)) :
    ∀ t : ℕ, HasCircuitSize n f t → n + 2 ≤ t := by
  intro t ht; by_contra hlt; push Not at hlt
  have htn1 : HasCircuitSize n f (n + 1) := by obtain ⟨C, h1, h2, h3⟩ := ht; exact ⟨C, h1, le_trans h2 (by omega), h3⟩
  obtain ⟨M₀, hno0, _, hM₀, hmin₀⟩ := reduce_anti_n1_to_fo2 f hn hanti hess hf0 hf1 p0 q0 hp0 hq0 hcard0 htn1
  have hno : ∀ j : Fin n, M₀.op j ≠ 2 := fun j hj => by have : 0 < notCount M₀ := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
  let h : (Fin n → Bool) → Bool := fun x => !(f (x ∘ π))
  have hess_h : ∀ i : Fin n, Ess h i := fun i => by
    obtain ⟨x, hx⟩ := hess (π.symm i)
    refine ⟨x ∘ π.symm, ?_⟩
    have h1 : (x ∘ π.symm) ∘ π = x := by ext j; simp
    have h2 : (Function.update (x ∘ π.symm) i (!(x (π.symm i)))) ∘ π = Function.update x (π.symm i) (!(x (π.symm i))) := by
      ext j; simp only [Function.comp_apply]
      by_cases hji : π j = i
      · have hj : j = π.symm i := by rw [← hji, Equiv.symm_apply_apply]
        rw [hji, hj]; simp
      · have hj : j ≠ π.symm i := fun h' => hji (by rw [h', Equiv.apply_symm_apply])
        rw [Function.update_of_ne hji, Function.update_of_ne hj]; simp
    dsimp [h]; rw [h1, h2]
    intro he; exact hx (by cases f x <;> cases f (Function.update x (π.symm i) (!(x (π.symm i)))) <;> simp_all)
  have hex_h : ∃ M : CDag n n, notCount M = 0 ∧ ∀ x, M.eval x = h x :=
    ⟨M₀.permIn hno π, M₀.notCount_permIn hno π, fun x => (M₀.eval_permIn (by omega) hno π x).trans (hM₀ (x ∘ π))⟩
  have hmin_h : ∀ m' < n, ∀ M' : CDag n m', notCount M' = 0 → ¬ ∀ x, M'.eval x = h x := fun m' hm' M' hno' hM' => by
    by_cases hm'0 : m' = 0
    · subst hm'0; exact cdag_zero_not_ess hn hess_h M' hM'
    · have hno'' : ∀ j : Fin m', M'.op j ≠ 2 := fun j hj => by have : 0 < notCount M' := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
      refine hmin₀ m' hm' (M'.permIn hno'' π.symm) (M'.notCount_permIn hno'' π.symm) fun x => ?_
      rw [M'.eval_permIn (by omega) hno'' π.symm x, hM']; dsimp [h]
      have : (x ∘ π.symm) ∘ π = x := by ext j; simp
      rw [this]
  have hfo_in : ∀ M : CDag n n, notCount M = 0 → (∀ w < 2 * n - 1, 1 ≤ fanout M w) → (∀ x, M.eval x = h x) →
      ∀ i : Fin n, ¬ allowIn.contains i.val → fanout M i.val ≤ 1 := fun M hnoM hposM hMM i hni => by
    by_contra hgt
    have hnoM' : ∀ j : Fin n, M.op j ≠ 2 := fun j hj => by have : 0 < notCount M := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
    obtain ⟨wstar, _, hw2, huniq⟩ := fo2_unique M (by omega) hnoM hposM
    have hweq : wstar = i.val := by by_contra hne; have := huniq i.val (by omega) (Ne.symm hne); omega
    subst hweq
    exact no_fo2_input_of_wit M (by omega) hnoM' hMM i (fun w hw hne => by have := huniq w hw hne; omega)
      (inWits i).1 (inWits i).2.1 (inWits i).2.2 (hinWits i hni)
  have hfo_gate : allowGate = false → ∀ M : CDag n n, notCount M = 0 → (∀ w < 2 * n - 1, 1 ≤ fanout M w) → (∀ x, M.eval x = h x) →
      ∀ g : Fin n, g.val < n - 1 → fanout M (n + g.val) ≤ 1 := fun hag M hnoM hposM hMM g hg => by
    by_contra hgt
    have hnoM' : ∀ j : Fin n, M.op j ≠ 2 := fun j hj => by have : 0 < notCount M := Finset.card_pos.2 ⟨j, by simp [hj]⟩; omega
    obtain ⟨wstar, _, hw2, huniq⟩ := fo2_unique M (by omega) hnoM hposM
    have hweq : wstar = n + g.val := by by_contra hne; have := huniq (n + g.val) (by omega) (Ne.symm hne); omega
    subst hweq
    exact no_fo2_gate_of_wits M hn hnoM' hMM p0' q0' hp0' hq0' hcard0' g hg
      (fun w hw hne => by have := huniq w hw hne; omega) modWits (hmodWits hag)
  exact hunsat (mono_fo2_formula_sat hn hess_h hex_h hmin_h rows allowIn allowGate symPairs hfo_in hfo_gate hsym)

def fn (x : Fin 6 → Bool) : Bool := (243044846296629247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def permPi : Equiv.Perm (Fin 6) where
  toFun := fun j => match j with | ⟨0, _⟩ => ⟨5, by omega⟩ | ⟨1, _⟩ => ⟨0, by omega⟩ | ⟨2, _⟩ => ⟨1, by omega⟩ | ⟨3, _⟩ => ⟨2, by omega⟩ | ⟨4, _⟩ => ⟨3, by omega⟩ | ⟨5, _⟩ => ⟨4, by omega⟩
  invFun := fun j => match j with | ⟨0, _⟩ => ⟨1, by omega⟩ | ⟨1, _⟩ => ⟨2, by omega⟩ | ⟨2, _⟩ => ⟨3, by omega⟩ | ⟨3, _⟩ => ⟨4, by omega⟩ | ⟨4, _⟩ => ⟨5, by omega⟩ | ⟨5, _⟩ => ⟨0, by omega⟩
  left_inv := by decide
  right_inv := by decide

def p0 (i : Fin 6) : Bool := (43 : ℕ).testBit i.val
def q0 (i : Fin 6) : Bool := (54 : ℕ).testBit i.val
def p0' (i : Fin 6) : Bool := (29 : ℕ).testBit i.val
def q0' (i : Fin 6) : Bool := (51 : ℕ).testBit i.val

def rows : List ℕ := [29,30,54,57,60]
def allowIn : List ℕ := [5]
def allowGate : Bool := false
def symPairs : List (ℕ × ℕ) := []

def inWits : Fin 6 → Bool × ℕ × ℕ
  | ⟨0, _⟩ => (true, 29, 51)
  | ⟨1, _⟩ => (true, 30, 51)
  | ⟨2, _⟩ => (true, 29, 54)
  | ⟨3, _⟩ => (true, 30, 57)
  | ⟨4, _⟩ => (true, 29, 51)
  | ⟨5, _⟩ => (false, 0, 0)

def modWits (sm : Fin 64) : ModWit :=
  match sm.val with
  | 3 => .notMod 1 28 56
  | 5 => .notMod 4 26 24
  | 6 => .notMod 2 56 24
  | 7 => .notMod 2 56 24
  | 9 => .notMod 1 52 20
  | 10 => .notMod 8 21 20
  | 11 => .notMod 1 52 20
  | 12 => .notMod 4 49 17
  | 13 => .notMod 5 48 16
  | 14 => .notMod 4 49 16
  | 15 => .notMod 5 48 16
  | 17 => .notMod 16 14 12
  | 18 => .notMod 16 13 12
  | 19 => .notMod 17 12 40
  | 20 => .notMod 16 42 9
  | 21 => .notMod 16 42 8
  | 22 => .notMod 18 40 8
  | 23 => .notMod 18 40 8
  | 24 => .notMod 16 37 5
  | 25 => .notMod 17 36 4
  | 26 => .notMod 16 37 4
  | 27 => .notMod 17 36 4
  | 28 => .notMod 20 33 1
  | 29 => .notMod 21 32 0
  | 30 => .notMod 20 33 0
  | 31 => .notMod 21 32 0
  | 33 => .notMod 1 28 20
  | 34 => .notMod 2 28 21
  | 35 => .notMod 1 28 20
  | 36 => .notMod 4 25 17
  | 37 => .notMod 4 26 16
  | 38 => .notMod 4 25 17
  | 39 => .notMod 5 24 16
  | 40 => .notMod 8 21 18
  | 41 => .notMod 8 22 18
  | 42 => .notMod 8 21 16
  | 43 => .notMod 9 20 16
  | 44 => .notMod 36 17 18
  | 45 => .notMod 12 18 16
  | 46 => .notMod 12 17 16
  | 47 => .obsG 16 29 51
  | 48 => .notMod 16 13 5
  | 49 => .notMod 16 14 4
  | 50 => .notMod 16 13 5
  | 51 => .notMod 17 12 4
  | 52 => .notMod 20 9 1
  | 53 => .notMod 20 10 0
  | 54 => .notMod 20 9 1
  | 55 => .notMod 21 8 0
  | 56 => .notMod 24 5 2
  | 57 => .notMod 24 6 2
  | 58 => .notMod 24 5 0
  | 59 => .notMod 25 4 0
  | 60 => .notMod 52 1 2
  | 61 => .notMod 28 2 0
  | 62 => .notMod 28 1 0
  | _ => .notMod 0 0 0

def F : List (List ℕ) := encMonoFO2 6 (fun r => !(fn (bits 6 r ∘ permPi))) rows allowIn allowGate symPairs

def c_Kw_0 : List Nat := [
0xb6857ad9c002f2000a2c00000000c71b30f2000594411f93f00cce89c10a0324ba89d078d940001b48014cfb8006c82382280042498c0017415a170b9a622c800108849052af1450a40008904a363312000132895e2d8800361000d814400063600143a61634aec002f0000000003190000040000200000c0000a00005400013,
0x8006ec001baa150000b400321000791609fd428001218004ca00000000640dd00d0003f81898fa8f09e30d130a50a8a392104c580dcc1eb720000fd7a01219c001b883a02cbcccbb1e0004783a83132cafc3400063a70866a250000740028d3f67e9b8000028a315f0006dedb80002b482db5b60006d6001b5264000da400213,
0xb8158a0007580035aa44f29c370052000154000404000ea000000003246fe080000e900c4a9158596fc8a8ea063452c8c3b2680001ed7a8000acdf40004b6440402a8006f80c00618a1c0dec000f30a21289496613c001621763a68a000021000748002275860001f2670000014837a00010561000000001bc800022999bc377,
0x8001700008f8000000019438d01a000370082ce3d0bc0352149b0d718b7181f1228000d29ac000a164e0001a38b0000ed4982a038001c5025046148a4ac900024070902334798163891f46652217700002d9322c000e20cc000032e1d640000009a80001770ca48000004d20001238558e0000038400001d63325706001c1000,
0x8ed4e00006aa980003b17c00008ee60000462400101380072e1e0ce07e3364b00007d4de9b8628000124ac4aaca65a754000182689200032c52e00038a2d52c0017ba950001c10b80072ccad368000d691dca800000a500006a5ece500000072600007216000e4800391000e4123000188000b41166541dd9487271e269c70b1,
0xbad0000a0631af000001d6000044431d5800000ea8000e2000000000007520001c22e000000003a80000e4ff800000001d380006e7f800000000e980004074a001d2000746001d1330000e84003a00f2e7c5339e1f0e749ab9c2aae6ceb39a5f4001978000000019739900a0002e97a1761817c82f19e0001710b0009c4bc800,
0x92e76c678b513d59829c5c90d1ae00000000532bec969c540040cd817c4943587a8fd15400198a74432710eba18000ed40f0650fe3f1da00000038c000002960002f1210001bd1780009aecc000004e60009b24900045d390001f6b2c0019d764000a50bc000ec4003b0000001d780018e0002d000000eb80000f2f65a400000,
0x9a1668a701b00000000000000000000000007720000000000000000000000a6cd00000000000000000000000000000000000000003f800000770b4526afd25e67ca690f112ccd262753185f80000076eb41182cf3b2718be90e2b26c56711827c24400000664b350dafc534868f39d82b0530ab9222ac2b80000000092d008f9,
0x800000001ddad23b4cd53b80038e0000000012ebf93b3ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b400123086248000001081208c93009c0000010431a2002d864,
0x800000000000000000000000000000000000000000000000000017fa025aeb594fa9e784000000000000000000000000000000000000003c10009e56aa9d672f0000000000000001e849e5ad2721c77e001df00000000000000000ef400000000b51699c8670cdc828000000000000003e2e93c3367780000000000000000000,
0x80026e6ccf62043d6a85829db462c1181b0278600000000000000000000000000000000000180b004a2a813d0003d480d281b23d2ced9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0xb45000d100000000000000343000d0800252796c21e53c90000000000000000000000000001e43c778cf1400000000000000000000000000000000000000000214ad21d60e001e23414645b00000000000000000000000002d93b8d019fb3e548b60e4a05546cf59e3065449ec00000000000000000000000000000000000000,
0xbda7b2f61ebb477acf55ea0004f8001530005b600185800614001e98007a4000000000000000000000000000000000000000000000000000000000000000000000000006120012980054af456d3d079e00000346000f38003cd000f3000000000000000000000000000000000000000000000000000000000000000000000000,
0xb4900068c00000000000003f62486d103000000001fabf4000000f69a2000fcdf93f17e0fbdf73ed000fb1f5bea7d2fa1f3be6000f95f23e3000000000000000000000000000000000000000000004fc878eea554fa9516eadc690f89863e17c0f7def3dd000000000000000000000000000000000000000000007b8a9deda33,
0x800000000bf800000000ef800410001fe80000000000000262001fe2070000000014012c0016f000000000ad8005540012b0004680009f800000000000007f60008d000000aa4000000002bcda80000000000000270000000a84fe001fd30e000aa0000003480000030d000d2c000d93bc0000000000036000000694fe5fc3f7,
0xc06000002029825560000000000044602403000000000000000020100039400000000000828db20900000200800800001ff800000000c08575be00000000300218003fe000000000000001e8000000003280000000095c000000005700016d000000000000000000014e0000006d000000000928bd0003b8000000004400021f,
0x8000002fc5f0000000011b126000394000000006140025a000000001b7000000001e00000000000000000000000000000001134b2002050002de2a4002af000000001a5000ab8002ad0009600016e000d300000000000000000000449560008120007218e0000000000000053c000003088d4004080000000000000101c00183,
0x80034d05800000118a00000ff001054001b80005440041400036d711cb82704800000000000478002e088608c10000640001e10000000013269a4e40040f46e000c7c0e81a000af30f4405400040c114b84000000007bc590008160000000000000068000000000ae80000000170000000000f70000000000000000000000000,
0x80000083400000000504000008360004d800000000440006a2000000001ce21c688000002d0000000003d8001f00000000013a00000000238000000de0004180000000032200066000000000dd8ef1660020d186000000000cb832b9000310000b8c00418374000d38006a0001058002be000000001cc6e5a780069cac20b800,
0x8002c200210800000000c980020e789590005ceb9800000000888004200001cd8a0001d0000e68004740020f80030e000603131b80020f000000000001f20008e4df2b1352001408006240008a8003e26f4b0000000d4c002e5622731a90000000020e80022824c001a832450800000838000000000000006400000000083000,
0x9cf2e24240000084a000000000000005a80000000078800000000e70000000008400000000000194000234004240000000011b00049c330de0000006e8000000007800047800000000286000000004b8000001e300096c001ac000000000000002ac0018827634800423356000000002000021100047600174000000838001aa,
0x9f60d8adc00000084a14fa8002e4c5d2f800000270000d400034c000b7000d68002b60002885b42c6b283c7bb580000004f9f462d0aca92b55084a141a82568bac00133000518000836aed58000004bcba800000184acc8e3553808f98a8c10010a8004298501600025d00109cf980037e88ca2ae92888f613000000d5045800,
0x430800146474560000010c000000000000000740000000016300000000162000000000b00000000000028e000a98002780000000000000033832140bbd8c04450c0000005f47e37c002606be205af2ee85eae8002ed32abb15cb5d6b80015c0003a00010842e13226216b5b]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

set_option maxRecDepth 1000000 in
def c_P_0 : List Nat := [
0xb656e60f5b28001809358db7116ac6c00030482da5b81455e60001eb656dc6f9b18003802d9b236a37cd8c000b5636dac9c31b0006f9b1b69270c6c0013a060d85b28256c200054235630d904fb1800006915b626c64b51f80004ad85b11a86be000d50a06c0d80d435f00027d8c361244c60001a86bed7c913180004900d430,
0x8001eec9dc897a64e0010037471e5e9938002f81c9b8b8c0dadc4000f04fac8dc50e16460002e26d6e6e24baa920001b5b8b813d4dc0000e1646e08b23230007a9b83802c8c8c001660b8dadbf0556d60006c26563edf065b1f0001192bb6e6f6575908000aadadba9d46d400065b1f6ec5398f8003a8da9ba14e63e000a8046,
0xb8173e899bf000448cb5d722865a0008fb807408a19680044cdf9d81206f60011432d65aab1da000240dedd989d6f6000902ad65aec486b2d0002214cb7c75e6945d80013adedd12166f600086b2d7466419680042cdedd099065a000c90886eae6042b750004214ab2772e3dd938000e4a0dbb39631a47c000856eae4100374,
0x897522e45e21206f60004aa8f65ae950c32d00043dbf3a6434df800111720e650d37e00086196ba7438cb40011371ee690e32d000869bf3a843cdf800115718e6d0f37e00087196ba9440cb400117714e711032d000879bf3ab444df800119712e751137e00088196bac448cb40011b704e791232d000889bf3ad44cdf80011d,
0x81501ae71e99d46d40015427c0e641c0980b736f44ea36a000aa14905d1e203c05b6379e6f9b180054ca413205d1de04404b9a79c6f9b180054ca413205d1de03c03b5f7926a1af800548a393c24c08e35c06805732f20d435f000a914727849811c6b80b006e61e39206f60004da9572ef189037b00026549b9678a481bd800,
0xbe8240dec0020711e0640aba27ce481bd80040e23c0b813742f989037b0008144681902ae81f29206f60010288d02e04dcfbe4240dec0020311605c09b747c6801ba1206f60004481902ae79f12006e8481bd80011205c09b707ba7a9b80005541cc84815022e75ee1ea6e00015507321204c07b6a7a8751b50005509f039907,
0xb7b000c118fbaf7fa481bd8005c0bedd73f1240dec002111320640abad7e0481bd8004222640b813758fbc9037b00083c4b81902aeadf71206f60010789702e04dd4bed240dec0020d12a0640aba87d8481bd80041a2540b81374efac9037b00082c49817026e99f51206f600104891032055d2be9240dec0020912205c09ba3,
0x8af5b056d770856fe2ac0b000032289b98605c41580038b702b904abb45e04954381c2e8069b122c3ac8a90ba4357e905b48338520c61429b59422ca6aee10aa65be08917cc4858b0611243dbf2e20ac0000b8b6140a094226c4dc9592c3776f70bc9037b000dc5c53b3848481bd80069ad99d8c1b240dec00329684ec205120,
0xb8112af20d1032054b98ee93a6c20180a0313920244130a788dacb0ada4acbb842b7f15605800019144dcc302e20ac001c5b8327825de380202226007c2c000e1dbdb6e78c024068a10170ac003856f2db1e281401220803aaa6d65857f2df6242c5bf8ab02c0000c8a26e618183089000e2dc1b0a12ef10090050ae00cd9b69,
0x86060c22571056000e2dc295a132f255b36d2c43c01489801c7e0111a004e3bc038972c29ec26b6a6ae9900f9f63ce360078006fce1dc299f344785da0a325258c930252569889243004688810ae803e8f00d9806ea971841b50040480e9a100a15d723b46d22bd7e1ed6242c5bf8ab02c0000c8a225a8fdb986060c2240038b,
0xbc40385043393e0260e5aa03747a0d4603776aa50d8e8060280ee018091044f1e3b0a788dacb0b7f1560580001914451579b730c0001c5b8312ef3808153080541b295507a124d184730455c102e8368c30c695913a0280485156813c9384d50212d7500d142de5e2b6d2c4c00ae2dc192bb842b12162dfc5581600006451373,
0xa22042ba00fa3c6106d5721b36ea9700101200a15db4a5e5f895d6c2330d00acb800a2dc060b60162d408cb40062ccdac2e9110be465870a85d4254b9ac801c008359f40ce26c328d30c6348308b6022261bdbc66de1cd810cf5bc1e5770856242c5bf8ab02c0000c8a225a8fcbaa926e6181830895c41580038b70ee05b589b,
0x9a004e678108957906707099a06e6601c19606c6501f9926ea2245f31216222ca688d27623ca909128cdfc558932d8bb842816000064511a5176b882b3730c0c1844800716e25c3b8512ce05e7bc92b60bc4c00e3c2ed1bf8ab02c0000c8a26e61800038b70ee14cf9a1344f1c5192604a4a4b19248604ad3101b300074d0823,
0x82920c66cfc02241c9b477a8420ad7906201000e25c3a103eeda9e88915245e53e00c20c66c7802941c9b4fc022418804fb0e02e0028b70182d8058b50232d0018b336b0ba4442f91961c2a17509501c0083389b0ca34c318d20c22d9088031dea1082b5e022261bdbc6212011b5bc46de1cd810cf5bc1e54ab97134318d13c7,
0x95848812d230a406804c5d0cc27e704a90102a0d942384a4ae3f0248554b2430e11fa2780a89d3610620f9208a94540680d43024a24c1983c4863591609c140d80001aa2ac711ea06f3041a8c28703001a43e9940f6ae03cb5b0eeadc0017f30cdf1e99795262448319b4f8031072fe1e00a4002103f2d7848a7c018a48bc8f0,
0x81400e3619e08b674239798d71a81245f0153b8748e30303b49dce23d42ae0805e84e1a674c278624925312fb3f66882d450ec5b45697b13f5bc1e57708520c171490644fac8c7881b3f2d784187c3161dd088032120114ab972b2141958925c41580001735426d5400f390ccc779de0f6f702015507a12c3d04d0ea96caba5d,
0x8690f26ac3b9906b23759a8d00240040a8e66c83bda00f5690419920e567822db00720005fc839821aaca1a600d7c4c701c28e282b4d2427358c4112fa291a812469a2717c054ee0b917a654279d1000a81192743907794515638ef7472b251ea03004b411a002d1901200205443329760d0ca0b3618ec985933e194c886d008,
0x8754ba5602603d48c14caa2d206c07000156280b1c9fbe20d4600348793561dcc83590cacd44301400204c922f921eb745700a012035f134d762ca5d8367210d0ca0b5a168cd863b4a1a2c98593621fecf86534617ec886d2e075cbe8bfaf514ed3c4532b124b882b00002e5fc4d80f666d5c77907304cedaf8d5012f8c35180,
0xa8514c8b04e0a06c06ac141ad0b66bc221b10a42a4f90a737c294a20a3286001503804e8720839de514608ab3e567c9703a8780d41301e9800d2550200771d612c3d2873cc96cab952020541b284709495c7e0490aa9648617e01a5f1b887308aa0c6aa2a03406a181251261d42328514c8b04e0a06c0000d510730455922be4,
0x85600005cbf89b01eccdab8ef20e6086a8bf7c8cf52d07a0ec1a4250403021a8aa83d0f2350268755125f12e95848c14c1b01c27c04c1a84b48af90a087438ef75199640465cc9588d2780a89d3610620f9208a90660f1218d62a4040a836508e1292b8fc0921552c90c2fc034be3710e6115418d54540680d43024a24c3a846,
0x82b3ec380b800a2dc060b60162d408c3389b0c6348308b66f6f19b78731343895501d2e60914ab2730c1c0fcb5e212098c58770fa76d0887d23ee000037e70e5a53086430a41df30884bc74d2404e1a47485e0303b49dce23d438e2e4ab9750006a8ee3e3028025f18071b0d78f8b3a11cbcc6bada2b4bd89fade0f2bb842ae2,
0x89b72ea500220c592420019860ec8403b98822a6283e19c1c26681b9980706581b19407e649ba88917cc485888b29a2349d88f2a4244a337f15624cb62ee10a05800019144d3c4532b1246945dae20acdcc30306112001c58965e0ce5a895367ad844c156106f9c0418802e2041707f05aa4423a8f3189e803a780683b811068,
0x98b256d3c4532b1246945d98d23e475c0ae20acdcc30306112001c5b8712cbc19cb5127a5a4a0261130cedaf864104615f40402aa0f4259b709a73198b4e6aaac40500901a395a4a3b64a7bdac86566a219a6bb1652ec1b3908686505ad10766c501a21bc6404c40201202800401923026e9d6c15b128084cf827342038d18c6,
0xbb06ce421a19416b441d9b1406886f1901310080480a00100648c3f82d026e9d6c15b51ecb44a02133e09cd080e3463184db97528010840034188050835e3ec3a8fc01b1e0c8d3e06452617083be6338384cd0373300e0cb0363280fcc93751122f9890b11165344693b11e548489466fe2ac4996c5dc2140b0000322895494a,
0xb60392da0a08744c01619e08b6c01c86a0493b8f8cd582835a16cd7844362148549f214e6f85294414650d5494a69e2299589234a2ec8eb815c4159b986060c2248ab8c000e2dc3896700718ef0982acfa40993f0380d4c7837350cbce53531b60180a0091b4d1ca13232722000418802e6183807d376d6432b3510cd35d8b29,
0x9980706581b19407e649ba88917cc485888b29a2349d88f2a4244a337f15624cb62ee10a05800019144bc4f633843ed408993c0544e9b083107c9045483307890c6b152020541b284709495c7e0490aa9648616800c599b585d0749b47a05f0669bc5c17e01a5f1b887308aa0c6aa2a03406a181251261d42328514c8b04e0a0,
0x9ab0ee641ac86566a219a6bb1652ec1b3908686505ad10766c501a21bc6404c40201202800401923026e9d6c15b128084cf827342038d18c6136e5d4a00421000d06201420d78fb0ea3f006c783234f81914985c20ef94c186f30afa041be70f63b03287b5165313a90e6bc8e19d16f4901385e030388f5150a72338384cd037,
0x99407e649ba88917cc485888b29a2349d88f2a4244a337f15624cb62ee10a05800019144cac491a5176b882b3730c0c184480071625978339130c9441b4e01202da700d1ca0019eb31648f95641720561acb31700149ecac867544200040f064662c95a7c0c820c5d1755246348f8004c2aa0b79090d0625493680d460034879,
0xb603b8f8cd582835a16cd7844362148549f214e6f85294414650d9589234a2ec8eb815c4159b986060c2240038b70ee144b38038c779f514166c501a13b06404c5940860080480a00100648c09ba75b056c4a02133e09cd080e3463184db97528011062c921000cc30764201dcc41156687bcc507c338384cd0373300e0cb036,
0x95b05e350249590a07841619c1c26681b9980706581b19407e649ba88917cc485888b29a2349d88f2a4244a337f15624cb62ee10a05800019144bc4f633843e5a0031666d61741d26d1e817c19a6f1705f80697c6e21cc22a831aa1d42328514c708fd13c0544e9b083107c90454a2a03406a181251260cc1e2431ac8b04e0a0,
0xb97528010840034188050835e3ec3a8fc01b1e0c8d3e06452617041b4e648f9483be63081bcb70183041a8b60163001a4b50230ee3ac308a00f23503186850e799389d75125f13990d48812d230a406804c5d0cc27e704e28300f63b03287b17a13945afc4ea4b9248886603f92f06209c080ab3e95525284cbc967822d30058,
0xb06112001c5b8770a25850b35212fa4a0b36280d09d8320262ca0430040240500080324604dd3ad82b6bb842af13d8ce10fb2b124b882b00002e2859aa0d12ad3843329760cd0ddb432821f03833628061c0bb20262625b40040241a41a01400200c9187f05a9e48181374eb60ada8f65aa902609404267c139a101c68c6309b,
0x867136194698631a41845b37b78cdbc3989a1c45cc122aa03a7e5af29564e8440191f700001bf38770a5a4ef9087d6f1cd002733c0844ab4e34631906167136e5d070c352801108026338384cd0373300e0cb0363280fcc93751122f9890b11165344693b11e548489466fe2ac4996c5dc2140b000032288d28bb5c4159b9860,
0x9a2314cf4f0bed768678109e0016254260d700aa9481a630c66707099a06e6601c19606c6501f9926ea2245f31216222ca688d27623ca909128cdfc558932d8bb842816000064512e20acdcc30306112001c5b8770a77cd12797d803c6c81f3c002d3284d1ae7cd3d0076d2978770220d00acfb0e02e0028b70182d8058b5023,
0x88127225010b2282c67dda0d801e6707099a06e6601c19606c6501f9926ea2245f31216222ca688d27623ca909128cdfc558932d8bb842816000064512f13d8d408987b4161f4dd9800d21dcc817e01a5f1b887308aa0c6aa2a03406a181251261d42328514c8b04e0a06c0d3c452e20acdcc30306112001c5b8770a6a99a20d,
0x96800c599b585d0749b47a22a03406a1812512617c19a6f1708b04e0a06c06ac141ad0b66bc221b10a42a4f90a737c294a20a3286dfc55816000064511a5176dcc30000716e1dc2b803becd0c533d7dc195a6bb16b06adb39080f01a9ad1073061bda21bc30a1c00201230e05c0a00100648c3f82d31202009ba75b056d47b2d,
0x8a06c06ac141ad0b66bc221b10a42a4f90a737c294a20a3286d3c451a5176dcc302e20acc1844800716e1dc2b803becd0c535302400e13005262da0f9b2134ace10f8a06c0dd5a981a8604944980070a6a99e0d77da04802c27007039b41f36410546b00b3c2fb596c0b6ead4d0616741c30d080263463184db97528010843eb,
0xbee338384cd0373300e0cb0363280fcc93751122f9890b11165344693b11e548489461265b1770855e27b1a81130f682c3e9bb41859d070c3420098d18c6136e5d4a004210facb40062ccdac2e83a4da3d02f8334de2e1bf8ab02c0000c8a23001a43b9902fc034be3710e6115418d54540680d43024a24c3a84650a2991609c,
0x8334de2e11609c140d80d582835a16cd7844362148549f214e6f85294414650cc691f34a2ed710566e618183089000e2dc3b8512ce00efbed0cad60d5b4d7621e03536721060c37b5a20e6143834437861c0b8040246240401400200c9187f05a2041701374eb60ada8f65aa44978940429900f99f768360079e001635df6b3d,
0xb6915e9e8038940423b81119f04e7e4149a101c3c40609972c9f4422921742089598a6a67d8808ed2ee9e5f61a318c26dcbb357d2a50021087d67d12719c1c26681b9980706581b19407e649ba88917cc485888b29a2349d88f2a4244a337f15624cb62ee10a058000191445a0031666d61741d26d1e88a80d01a8604944985f,
0x88917cc485888b29a2349d88f2a4244a337f15624cb62ee10a058000191445642833a11c2f80a9c903c1ed059a5176b882b3730c0c1844915718001c5b8712c8c89e9531d0778e389858e1f19a181514629983e71fc138103317ca559f3b253de001c58965e0ce5a89532b0cf5b089866820da980f3c002c6c81f1ae7cd3284d,
0x8130941009fbe2282b4caa83d0004f4a9ac7098559f601400e728048da6464e44000831005c3f82d51ecb44a02133e09cc3070342038c206f346318c106a1361cc3c8d46dcf199718f512b39bd0d306804d2e0750c86289fbe2282b4c2603d4e8f74ab8202a8100278fe0966dd50a72338384cd0373300e0cb0363280fcc9375,
0x86735a9dccf87d4e0a354d24a0c22f80a9c903c9802c0d4092771f19a5176465c498d23e475c0ae20acdcc30306112001c5b8770a259191aa3bc71d9a3ef210d6883b66762d10de34c0ca0100901400200c9181374eb60adaee10abc4f60a06c0d408981a86049449b4f114b882b00002e6a9aca0d12afb8aba440969683d034,
0x83e4822a41983c486358a90102a0d942384a4ae3f0248554b2430b40062ccdac2e83a4da3d02f8334de2e0bf00d2f8dc4398455063551501a0350c0928930ea119428a6458270503601d265c7fa94410b54f916a2b2140a183967822db007249ac6c608cd674239af1f158c411318e80a63c86b8df5525284cbc92b60bcf082c,
0xa472f8d60d5a881a81e03507f48e60c379870e2615f41410ce1943d8391849d4972491109783104e040559f604d828cc1f398b25620da9a8b2f06003487b4161dcc819c1c26681b9980706581b19407e649ba88917cc485888b29a2349d88f2a4244a337f15624cb62ee10a05800019144bc4f633843ed408993c0544e9b0831,
0xbe46acb9d992e26886f19013120c17002012524190019234fac8d6c2331dc0887881b5d4254fcb5e01c00908803022260848046de1cd6f07952ae5c4d0c6344f1c340f334009d3c0fb33c08552a2e12afb9478ce206751062011da664fb0e02e0028b70182d8058b50230c2281389d748812c1a01327e0703186806e14d39acf,
0x9e105877df69dc7c65f80696800c5f1b89666d61cc2285d074a0c6aa6d1e81d42305f066d4089a2a034a145326f17006a1833843ebc4f622c138494498a06c06ac142332c86b42d8232e66bc2212b11a6c4290a93e429cdf0a528828ca1b8179ebb842b7f1560580001914447dc011d702dcc302e20ac001c5b8970ee144b353,
0x9bc6404c40201200648d6c2331dc0883402b3ec380b800a2dc060b60165d4254b502330af98070020ca34c318d20c22d88305c022261bdbc6524191b78735bc1e53eb231343887881b2e60904187c554074fcb5e3161dd4ab2742200c84be9668fbc339ad4ee67d5494a4941844cbc917c055300582b60bce33ea1a8124e481e,
0x9f93c2ed05e91b1766fc5cb143461e1c1bce342314cf1ae12cd4dbf8ab02c0000c8a2380f71b9860000e2dc4b8717ce15bc3783acdb4000cd6e4eece03dc000759b6b6d380f70000b76c8d805089c356ee5168d6484dc85b364000701ee1f31ac02db4a5d3bc07860011000e15c11e0392f3c379827c81edee3565cecc971344,
0x800032288fa24e12eed0ef0493b8748ed2261a2a08ec28f19eacc69a831aa545c2b7834a2ece03dc3acdb5710566e618183089000e2dc4b8717ce09dc819180045268353900553100538c0c06b00b388330f080f3847e46c81f17a46c5d9bf172c5132918706f395306e380f700038b17c77c4bbb406071c0a9c4198725e79c2,
0x9a318c264b109b72edb15b2940083c0149080067e0112107a23bd4236b1ec680138d801e678109e00167d88089509835c028ed62ca94d026306ada52ea4c032300089c802a718181c4198708fc8bd2362ecdf8b96286707099a06e6601c19606c6501f9926ea2245f31216222ca688d27623ca909128cdfc558932d8bb842816,
0x9013c002ccf0211da5dc6b89e12a2bd3ca9b6d0ba526019338384cd0373300e0cb0363280fcc93751122f9890b11165344693b11e548489466fe2ac4996c5dc2140b000032288fa24e12eed0ef0493b8748ed2261a2a08ec28f19eacc69a831aa545c2b78704ee4d28bb3acdb5710566e618183089000e2dc4b8717c3058a00e,
0x88b29a2349d88f2a4244a337f15624cb62ee10a0580001914425dda1de092770e91da44c345411d851e33d598d3506354a8b856f06c44b1c702a724088c16286348f9a5176759b6ae20acdcc30306112001c5b8970e2f8f0bb901c68c630992c426dcbb6c56ca50020f0052420019f8044841e88ef508dac7b0d801e680139f6,
0x9ab0e62a99ab4e6b2fb8503603560a0d685b35e110c381714e6f85294414650c3f82d702f2147b2d128084cf827312020d080e3164acd18c613258841884136e5db62b64f80314a0041e00a4840033f00884082e420f4477a845224bd062016d63d93201f3ec79c6c00f338384cd0373300e0cb0363280fcc93751122f9890b1,
0xa7e0a0274ac0202ac0f4aa04009e1882587a4be2212d9574901392204b6923c05e03006804dad9083883309f81c6ccec4268751762901b8536981952eace48e5f1ac1ab510350a08745b8325770853847e9a788a5c41580001738c5684c8152a64f43cb4e0d4600349830de5f8069850e05f1b88773201d46587d3c41ed2d079,
0xa7f5d29f8002dd648145e880901a6e0059b46609fd74a7e0a0274ac0202ac0f42786209a1d52f8884ba5612404e48c14c5e03064a4141b01c3887059b9412a81009f013684ec02587a06a12d940864b6bed229e6668641430eb2821d16e0c95dc215958925c41580001738c5684c8152a64f43bbbb012034f080b368d5189ae9,
0xc3024a24c249b14582705036069e229958925c4158000172b435c4cb6c02a618d5183492f9c1e954080134e604b36ed5558b317cad8110b3c34ad10de32026201009003246b609baf415cbc4f633843ed4089952020541b28473d08a80d01a860494498493628b04e0a06c00006badd354c91a4156016f900480d37002cda330,
0xaa50fe988028004986c06b80b2a6559921ab4e6fb00480d16a02cda378568ba53f0005badb028be807a5502004d50212d7537916a0300480b7c855c1015913a145e8b491e0c9482b5b210cdca0b66762d09d834c0caca0433583c4cd0dd87c0e06103787b1d813c3128b29897c442dc192bb842952020541b28473d08a80d01a,
0x8811780c053044388330d705b1762905283248e56118a024b81d42603d2a8100d60283847e42587a14613c5ca414b6a651792148a80d380a0362258e03dc0007186b8ef2a6558d58617e04c59c18e00804853044006944d705b3580a1909a514613d9ebe545e93d981b7094100aa83d09a1d4528324ba761189174f218d4785a,
0x87f4c40140a001026eb108026210c9d4a01d2a4040a836508e6098618d600571890b109268d741b45b83257708569e229958925c41598308900005cfaa4c38c35db4099554dbc779700165583ebfd15a91120a2e09e2e0fc8a205070c661ad0b62ec520a506491cac2314049703a9c07b80006b9ab3886b826bf12fa92027232,
0x8040242902d8034a26b0140a309e8bd2784a0805541e84d7e26bc221c506029c408bd09c8cd3a2493649d03d8640305b00b16a046185f80630d09cdf616800c6a9f21666d6d247832520a17dac85d56ad6c84337282de8fab66762d09d816f0140380134c0caca04306735a0453e3583c4cd0dda7760c6c44b2790c6a3c2d2a5,
0x84a0805541e84d0ea2ec520a5064975672472f88c56693d69ca206a1b112c701ee00002e718ad0d7132054a99560f2fc02bb80288010090a40b600d289ac05028c27a2f49e1282015507a135f89aa7a8714181af0882f4270a7102924a62334966c44b2790c6a3c2d2a50fe988028004987186bb6801654cab28b7d815dc0144,
0xa5a0f49e431a8f0b4a943fa6200a001261b01aeda00598009700db887308a5f406a831aa1d42322a034a145301a8608b04e125126281b00002fc6a9f8b610620f89d82a4822a41983c454069218d60350c11609c24a24c503603560a0d685b35e110538814665f52404e1780c0e20cc3847e45ca4114613d2295745e93d2d07a,
0xadc192bb842ae20acc184498d23e0000b9f5498718ad0d76d02655536f1de5c00595681d0c0928250366000e9a16106d5721b3000b657e92600702cbea4809c8c8408bc060298221c41986b82d9c24ea6c44b00038c2905d1ad814110d705b14e6f85294470215c02012006944d6028354fc4bf8690ee3ac5184f50ebed17a4f,
0x81200702c9384835b0285d8a414a0c9239584628092e0750980f4aa04009700cc086a0f2fc0c186f0f63b145bec30a1c03ebfd3622580a001026eb10802630e05cc48081025653d007210c9d4a01d3164ac418ba526e583f82d51e169310055b04dd7a0ae5f85398c0e32a4040a836508e6098618d600571890b109268d741b4,
0x9050620f9923e54822a59e1a50660f11501a6404c5218d60350c19c21f458270bf3f124a24c503603560a05194370215c0201200702c938486562480001738c5686bb68132054c32d95fa54d9887a358fb1b083107c4ec152411520cc1e13d7768a80d2431ac1d83481a8608b04e17e7e2494498a06c06ac140a3286e042b804,
0x98d5d06d18c0e35e82b8d88965b832577085600571890b102800409bac420098c3817312020409594f401c84327528074c592b1062e949b960fe0b54785a4c4014c691f60c2257105600005cfaa4c38c5686bb68132aa9b78ef2e056005b4e0de614381820d41f4dd9800d2cd4430777761e5a73297604f0153432824e9b0b36,
0xb061120000b8d7132054c300d2a41e1ae80324c1e96cc0a4487117e8ba8146b82d80038c6b4523fd8142ec520a506491cbe23159a000e31ad512fc0482461488c0190ba1982902d9c24ea6b1f61c50606bc2207b1d82f4270a7102a2d7e249110cc07f2333d29783104e04055a07152020541b2847304124d1afc29cb609bb0c,
0x9c61aeda04c81530c034a91ad81c1a8c00693061bc3b99030a1c19a8860fa78994bb06b2195a19412fc035a6bb166c4143a8466ce421921b850a3e1ad0f06605412c055690418be371090041b02210e6114a836568857d418d508e609a8113454069862ab0350c18c94e24a0957ec0b03a685721b3600571890b1656249a788a,
0x8460660f1aa1864ac129428a6486358233654580eca8810038094249a32490c1742a8036fc97a9375cafd56cc0a0f63b14594c24e28d2404e03e8f05e0306ea970e20cc27e070010121762901b85300a15d238902522b1c01446b872d783f44600c8d7972148ff43c8d4512fc0e12752821d16e0c95dc215a788a5c415800017,
0xa2e09ed35d8a2c07628814367210070129aa1265f1b8b5a1e04921807308ad20f081b034a0c9635430c8acf425609449c2434f1140000b8d7132054c300d3581e023bf20d4600349830de1dc759850e0a1cf307d3c491025b590ca0d009b4d7625f80693c054d9c8417c6e24e9b0b5a1e01cc2283107cd20f0a83258904bd875,
0xb710fa6ec3da0b0ee3ac3984566a2194395650635594bb045c13d1501a686504510280350c19b105354d80928250ea119921b81422700e83b50a3e19815045a6c52c055090040a836508efc893848656248000171ae2640a98601a548d60787e81a8c186f3001a4c28702fc0343b8eb0fa7883da5a0ea119439566b2195428a6,
0xaa50fe988028d6016785dc99c1c26681b9980706581b19407e649ba88917cc485888b29a2349d88f2a4244a337f15624cb62ee10a0580001914425dda1de092770e91da44c345411d851e33d598d3506354a8b856f0d3c4518d23e47dc01d66dab882b3730c0c1844800716e25c38be344fc8351800d260c3797e01a6143817c,
0xa81096ba9bc8b501802405b4e2b227428be830e05cc48081025640a0014f401cb882b026eb0770222e6091b7285420098fc8293164ac843271e2ad8418ba528075b69625b832549b965563884c00e13616526b1b2821d0e381539204460b142b60bc348344f218c3f82d51e168fb1011dac59b489e3e8938d002733c0844a84c,
0x8bb3acdb5b986060c22571056000e2dc4b8717cad81513d0264e9b08350960c41f24515a90454a2e09e8a80d0a205006a181aa6c0494128330782844e01d07690c9e22d3629602a848020541b284730cd54f0b491e0d6c8413f038d99d88370a6d3032a472f8d60d5a881a81e1fa1270906b6071530805541e95704013c9384d,
0x96a0465b40c16800c5bc051666d65c41585d22217c8c973048c38542ea12a7e5af00e00419c4d8651a618c6906116c84401811130dede3109008dbc39b0219eb783ca9572e268631a27e41a41a2790c6988028d6016785dc9de092770e91da44c761478d52a234d418d150433d59b856f0bb842b12162dfc55816000064511a5,
0x800602d2023b14012034dc00b368cc0a82e93460016eb24092acc0b16a0465b40c16800c5bc051666d65c41585d22217c8c973048c38542ea12a7e5af00e00419c4d8651a618c6906116c84401811130dede3109008dbc39b0219eb783ca9572ebb842b12162dfc55816000064513730c0c1844ae20ac001c5b870d026d47816,
0xa790c6a3c2d2a50fe9880280049835db40a60166ac25b783e42a0293810ae6c0220040246b82d8038166b01412714628c2781f1908bc56a440960d00993f0384a4b18370a6294190213a091cac2314049703a8001aeda0531402546ad6cafd27a1357503d2a810026a81096ba8001562a6de1a700901a7840598d6a861986982,
0xb1b182334e4af2600571890b12b227428be85b8325770852b60bcf098902800409bac4200999f0ca6443699d08e6c43fda30bf6bc7c4199a25ccc300401400e361798d769e2299589225a8fd7105660c2240001717e35db40996d84247780f5b6195dc844362148d705b1527c85294470215c02012006944d602814613d17a4f,
0x8306c24ec150a50644f5752314041301e95408012dbc2fc29cb609b9aa7c8c6071af415c0280480d16ade1a7152020541b284762812559b491e0c9482b5b210cdca0b66762d09d834c24cca0731570404ad313641b8d00599410ce13c310a710208cfc34a1a2c985903918497c972334e8d58d4b3234c924d92740f650c1ca4d,
0x9557e44c4020126708d801b42150148d804435c16cd62ea4f218d4785a54a1fd3100514e205199e90009306bb6814813c05ad95fac810fb603560a050a1f14650d9c93170215c0201200702c93848000da16cafd6406b175057008049c014300702c5102824e120d685b35e110d88521529d962b342490c00d81a4562a52003e,
0x9bb0ee6403a8cb66a21994bb06865059b105648f959e1a564087d7e14e5b04dd8c0e35e82b8050090f63b0069e114e20545afc6a839d980fe4667a52f0624b2bd027020092994ab03d2a49094daca1165356e0c95dc2158015c6242c59589219adc9830895c415887b7e00005c7c24c1aeda04c95802a619372420f029026348,
0xa620468880fa3c6ea9700101200a15dc02fc25a8fc000d76d0c04103485b26bdfa81009268ca9b4e5d0aa1bc8b5018024058ae000b75b61512acbd0f9052360110549f214e6f8001af700bf0221ae0b66c4291ac0502a4f90a3286e042b80402400e05927510070ba0a13106a9f897f0d2604351830de8b0eb1850e0a157b87d,
0x81400204dd621004c05800019144cac4934f114dcc302e20acc1844915718001c58f817e35db409921261807a6e6c69093a0637e8d38a93f46f22d4000171ae265b601530c1e0ab1ac01b02910b442bed848335c5c8d408980c0122982201a86002c719b10a449412b1929c2a50281d342bf605af0246b90d99271464a4b192b,
0x85b14e844d8b1a35efd56c1375e87c92fa2909e744aba132aafc8a836508ec51a48f06b6421b33b1698499b20dc09a1d452832042741a50d10f2f0d2e9d846245dab1604e41a150a7212251869a2749ac6c608cd392bc87fa94410b54f916a3b82e4e3196600571890b12b227428be86da589bf8ab5b8325770852b60bcf0989,
0x97e7e249449b205d46ac1415913a145f42dc192bb84295b05e784c4ae20ac0000b9421aeda04cb6c02a61819076068289922d95fa554d63c3416cd44307a2f0ca5d828a4e6d0ca0a497cecd8829820d4c91f29808066adbc33036e1282033c34a548083205d4124d1afc29cba0da3181c60280480d8148ccb20232e64ac469ad,
0x88900005ce40d76d0265b601530c0c83b03403c28825324016f9c2b804024e017e0036826b82d8a50648c5012790c6a3c2d2a50fe9880280049835db400b35a135670c2492f9c1c0673041a8a001c0f23501b85327c04d44ace48e5609e02a4b81d49d3610980f41883e2ae081208a909e3f91501a662f94c00690350c19e1a5,
0xae20acc18448007163e05f8d76d0264848ef2dc03d371695b687e0580202449c518050ae4a4563802886bcb90a443ec84d2b3d7cacc07f04e0405581e84d59c6b1e1954080548081506ca11cc12fc29cb609bb0c31ac6071af415c50c1ca4d63630466b002b8c485895913a145f415b05e784c4849566b7064aee10ab882b306,
0xb0c68c2fd910da010050038d85e635d9d08e6bc7c526b1b182334e4af21d265cf916a3b82e4e31964f218d5287f600571890b12b227428be86da589bf8ab5b8325770852b60bcf098902800409bac4200980b000032288c3817312020409594f401cc592b1062e949b960fe0b54785a4c4015a788a6562485bb6431a47db9860,
0x87308a0080935a1e0c615581b034a0c96005732d218a30d3048acf4256094119b295102054da715704013c93b7916a0300480b7ce12559b2520acdca0b42760ca07334016612c3d0a309e07c643261640d42587768096d4ca2f242cc9052454069c0500600465ac0b0637e85b40c275314195dca4357e0ccd13621fecf8652e6,
0x8696b2194bf00d69aec4be3716ce420398456b43c14192c690c512b04a600571890b169e2298308900005c4c8150e86103b0475e4971ba2e8700bf01016335c2b0940a324c0940e83b45a299420460e8034bf8693021a8c186f30a1c09588d0fa7883da5a0f26acd88526b219454a0869aec4be371628825b39085f853892430,
0xb7835efd425040042fccaa83d5ca68426ace0385d0d6028142620d53e40009306bb685bac04ab32445a288a9ad9016d21e183d2a810026ace096de0d6028354f91a48f06b6421b33b114e205a606546692dac25a5143b16e0c95dc215a788a5c41580001749835db409902a559920a22a602c3dbb90de6083507b4b41e4d5980,
0x96e01e5599222d144128b59515e41a4bf3f13021a8d58280f26acd6ace6b21942603d69aec4aa0406ce42025a396b43c1aa2e6690f0cc186f0f6ee40500901a2d56c1376f0d397a1f22a4040a836508ebc98015c6242c424ab35b83257708569e2297105660c2240001749835db40996d80543a1842acc91168a20ecf91088a6,
0x8bf68e3fc040146c6345a58dc00ec21ab1a96ca4983201869aec4b60166ce420318686b43c1399d8690f0d2e0750140242603d01a2d56c1372a8101bc34e5e87c8a90104cac7c6c8543c26258015c6242c40a001026eb10802652211d3d007092acd6e0c95dc215a788a5c41598308900005ce3b5f498a986bb68132db0848ef,
0xa2b3d0958250466ca5457916a04612c3d0350961845025b5f6914f30797289c5a02861d66057a8767c89e431aa50fec00ae312162050008137588401318702e624040812b29e80398b25620c5d29372c1fc16a8f0b49880298d23ec184480002e71daf942498a986bb68132db0848ef2dc03cb48743085597eb240648b4513b9,
0x8f9706f04f62f2000809a03833d8bc8000e35f6ef8eb36d0007b1791b24903083201807019cb60162800703186806e14d3991748e2411803214816cd784414e638d88526724e054a0865853d8a2090385d09f013004049909a51426209e02a00ae64d640a67a394d5093274d84060092490c01883e0166340d81a4825ed86982,
0xa4e3bc37cfc8291e20313e842550174c592b1062e949b960fe0b54785a4c40141983c4863582f8334de2e03a84650a299bc34e2a4040249b15b832577085600571890b102800409bac42009884327528075558e2136164d197a69e2288fb8060c2257105631a47c8db82000264a88d72acda1920a245a05db6392724809a0000,
0x81a8601d9f2125126614381ab0501f4f11ad59cd643284c07ad35d8954080d9c8404b472d68783545ccbf0a7348786c607180a012b609b80d16abd0f92a724025c629a02d056c179e13125c4158690685cc121ee436760fe1da3c677190143072724088c10329341a98702e624040812b29e8038ee0447d8808ed2ee9e4319f4,
0x8291e20313e84255017484327528075558e2136164d197a3164ac418ba526e583f82d51e1693100570a7cc3a84650a298a90100926c5a788a6e6180c691f23ee00000992a235cab36864828916817728028b73b90ce4d9af1f14941845f01538ceecb40062780a8b336b274d842e83a0620f9368f44822a40700245406808b0b,
0xbb369aec594bb0716289b39ce68669db986069e2299589200004cc33416cae240cb92762d9c8434c0cad6878358154d20f08726e2d50e617d01a1301e97f7a65502037d06212cdbb71766cc4dc38b15603004b7e2c402dac36c724050008137588401318702e624040812b29e8038ee0447d8808ed2ee9e4319f449c7786f9f9,
0x8490a2b0cac850000a894603a4ec7786a34006e6601c19b1c26581b19d0426501f99f04e649ba9a101c235cf88f742245d189374c255d3897752225b809975822dba1a318c26dcba94008811c6a0671c8219420a652830b3a0e186840132026806945d8000264240bbb901a5f1b897f7a61cc55075196df44fb591bacd468371,
0x8004c29659fb1a524aa08487c38c04c4ab5502801daa8096ac001bbb836d4e352e3744780080901e146014f8129158e00a235c3966bcb90a47fa6b02400038cda1a21276e8ac4050096a8730068e50980f4aa0402a4040259b709254198be5000545a433d6c2559923706308d1980a93ec92cfd9b112c2fccb1c7172985151dd,
0x9ed2fc0349e02a6ba57d7e9b52f8dc49d361004048398450620f8029bc506355208a96a044d849804540680d43024a09493b740d20d03f82d4f240da29076d22bd47b2d5481300e83b0660f12193c0be0cd3792d0ea119428f8354d805089c45a430a08746b65c1bf91c652ec1a19a70300000bbb960c225958926e6181a788a,
0xb6a06ee39b416e0306200b96c02c6183816a0466103796800c608350650f618c341666d6184500791a89d48727321a17488a712421ed05a892f8920273351a0918298bc060d0059836038710e0b0e4b0c98dd1800d24f8098100041dc7583509603cb72872ac91456b021c88b827b1c46a2881430475e6b5feb1e5c0294e5b13,
0x88a656248d28bb0009852cb3f634a49541091241f0e301374c9d4e18cc3581205dab024c095af8db2490c00301403606804b124562a5a91144800f80001c68c71018ba36c24ec150312284f409b531b60d460006028dddc68091b4e088db5e470ce8b7800064da99134627c2f5cf91b1780c1c1b8d388705bb23d27ca30001c6,
0xb8237edd8600ba1980d0099c23f44f01513a6c20c5d19c50602f5cf93f0380ddc734739ac8d0636b2c22581399e042255aa99c1c26681b9980706581b19407e649ba88f1182248d09113423443b7f238d6cb8337322060000177720741da2d2180cc1e24327822cce29b400684071a318c26dcba940082642e9410e8dcc3034f,
0x81b3164ac418ba5262453e00c2eaa48c691f0003c4b898712ecd0e30ba198291fe9c24ea6b0242c56684981292486006c0d22b1529001f0306c24ec1513d6aa0741d83307890c9e1aa6c02844e22d2180012c9c6388e8dfe9ac050294190a309e8c44822f15a918522440962e866034026708fd13f382000d59c63884f5aab8d,
0x88b338a6d00067544a4c489a101c68c6309b72ea5002108006841af1f80362642eaa90849f0060650f69d48707b1d8a2ca609126aa84cf1291586bc220a71028ccbea4809c2f0181c47466c44b1a517600130a591e22483e1c6482ea41a2794381a01587e02e5cd641890101acb308105c9ec41a91722a9837108006841af1f8,
0x86f2dc060cc0383041a8b601632c0d8c00692d408c479160c61a0468fa0ee3ac308a053e6c13991753a52d439564e2485180320f2351170c8148ff544bf003c28cd60483280fcbf00d2d001893025324dd4be3712ccdac92430112524398450ba0e80d81a5327fd419024da6bd158a903a0ed1690c0be0cd3792d0ea119428f8,
0x9b112c0012c9c627a661df2495305251501a110dd40d4303260fc9282532a0d8938a311a3e80f8c853a865178ad48812c1a01332e0e09f81c11e4581b85353e6c12389003a0ed1690c1166714da00000964a012827a66118bbb6d06200b8690681fc16a79206a3d96aa40982501099f04e25d9a19c1c2618381700146681b984,
0x908006841af1f80366348f8001aa02c2f0f102a190341897760e04791632c0d94f9c53280fd23053324dd41b01c1125249f013532924468fa06a12d1501a53a52d228ad0350c11704f24a0945102824e120d6bfd14a0c918bbb03a0ec4599c536800d53601422711690c2821d0948ac35e110538814665f52404e1780c0e23a3,
0x87508ca147c31b55cc0471b19306831009f61d4aac3629400842001a106bc7e00db061120006a80b4b23c40a864702255e1bfd3580a05294414650c001ab38ce01e08232d0018b58162ccdac31b0a0c2c242eb6301c00808a7d2da060400082deda1300583b07f0ed1e33b8595548423164ac418ba5262453e00c5561b14a004,
0x8990baaa42127c018c18449a51766348f8001aa02d2c8f167e2483e1c67c85b9810e401c0098e0bd022e75889125561b14a004000c688481560a1cddd96e604390070026382f408b9d622448393712fa034bfbd36fa0c5b8bb3716f20c3817312eed823af63c7b83483402c0003f82d4f240c0cba851ecb55204c0be0cd3792d,
0x8e13340dccc3be2780a89d3610620f920ba91224d43287b5426793a90e70446d2404e1780c0e23a302800409ba63b07f0ed1e33b85941983c4864f02f8334de4b43a84650a3e0d53601422711690c0cea8930058636ab9808e363260cfb0ea41cbf8c592b1062e9498915561b0d080e3463184db9752801084003420d78fc01b,
0x80980a01cc080062cc297fa5c02400d2e0050ae001bab816d0ba0b19281460857401f478000951276e8e981196800c5ac0b1666d618d85061612175b180e0045b40c0113b85bc0507e02e5c59a1867a65f80697c6e21cdddb0475edf418b1e3dc624043717660580008105ce2de7019756a45c889604e67810895786e01e099c,
0x97f32abf9c0b6902a03d7e05b35ebf0529440006b5c03f40706641b89128c23ca919606c66c7088d27667410b7f15667c1381600025de7019144dcc30000340249c1995128e2df98383320dc4893511e45950b3253e6c1190814607405304404058cd70ac256234001b033465c94bf202e1fd5c9867a6000bf9886d2df1f3814,
0xb4c0cad9ce7358284060003461b605cf7006028c7dd7809104c145eb6b100c44db080010621f3b7d062dc5d9b8b7e6255e1b1d1c81956d3032dc770b2b1b55cc0471b1930662c95883174a4c489a101c68c6309b72ea5002108006841af1f80362642eaa90849f00634f114c18449a51766348f8001aa02d2c8f1124d7dc1b53,
0xb4f114cac491a51760006a80b2a496478b3f1241f17e0703081bcc38173041a8c48083001a440a7d0f6b703cb470fe7703bb0b02000807afc3e45a8f824d3dc86cec1fc3b478cee1653ec3a8c592b1062e9498914f80315586c52801084003420d78fc01b31a47c000d5016964788920f8d7dc1b532fe6557f3816d205602bb1,
0xb712490c0449490e61140d81a5327fd419024562a5a91146167252003e256234183613621489d82a1523c49e9c746a3f563104704305af1f162e4412506117c054e33e44c0160e481e3be4a00e83b45a4301983c4864f03a84650a3e04599c536800d080e3463184db9752801084003420d78fc01b132175548424f8031b9860,
0xc051a0d0059b29760c98dd34334e0400101800003d29817772aac36294008cd0ddb2b124000fab3f2121f409be402801c6d80917ed1ce689604e6781099c1c26681b9980706581b09515e23c4609113423443b7f238d6cb8337322060000177720480081580ada1743807e8bfd2e37474c6b02419407e5f80692604a649ba97c,
0x895786dc018b4c0caca04301400204df20650f69d487382236920270bc060e01e09c474671c0a8bf0c292d4d37c328d60f1334376a313807c5f89802c1c903c77c9408b338a6d001aa6c02844e22d218684071a318c26dcba9400842001a106bc7e00d8990baaa42127c018d3c4532b1246945d8001aa02ca92593ea3c59f892,
0x9c758c411af1f162e44132b1f1b2150f082c3be4a08db82000354a90326c41a989a9017eeca02b3e30a9602a848020541b2847826cc1a68935f80006ab25016548fa8f1714ec88bb8a126bf0002a32d80000c99102e2159b41a5de5b1958925c4158000935f8469ad908110dd40b0003260fc0c9a732afcdc53b36ccec5a13b0,
0x9543344d0ce0f733c294d0078344165b9860226e3d71056000054e308102e970b80ed1366ac5d0640401893916935901456a440968b8278340262881413f0386b5fe8370a62941924721a8c57fa720d05043a00038c3b4d593d0c6f0c0a0071b60245fb471fe3b836a7a0fca9c900975bebfd2e352228c2ce48306c24ec1513d,
0x9c44825ed158fc362258938480003980a9c60642040ba5c2e03b44d9ac4aee544b810004dbc3980f12adfc55b7a136bac9f38a766198053700625b80c37c1005b00b36a71c5a81183644a185282464308b827a313ee288140a54c2a25378fd4d8819ca9801601e523182132610389860ec6204a2de0f2bb842a9f49023cff198,
0x9f06fe7c8f21f43caa7d2408f3fc660aa19a2686707b99e14a680b41da44c7619a9c23f43459111371e000e30ed460054408994b84f4d5c0553e8b01d85e00c0701296980a9cd22063786085081291586bc220650f629c40a7521c8ccbea4809c2f0180bb448711aa93c0546a8499666d64e9b09248601741d03107c06c0d26d,
0x9e13ce7dcccadc192bb842b4f114cac492e20ac000e30ed4604ec0a88102e2652e0326fef25c53b3708545b80311a8125be0803b8749b538e1a674c1b2254be2212321849013939a441780c05da240c6f0ce23552b60bc73a693be02c6b8054c618d3c1773c279cfb9995129bc3ca46304264c207130c1d8c40941fa9b10329e,
0x8ed3588ac0a88102e424260338143305d9bf38a0c1c1b8d17ae7dbb0c068e5099193906804dac86566a2189f81c69aec594bb006ee39b3908686505b58806b43c19b1056fa0c5a4106648395b8bb3018025c5bc90162b9c21516c01c99e08b5ea29c6a0493b8f8cd5c053847e89e02a2821d0ad82f3be02c6b8054c618d3c177,
0xa504b6555228ad45c13c510282d0018a9010354d802f8330921545089c4de5a52c93c45a359739a24840f0b88e02b60bcac8503be02c6b8054c618d3c1773c279cb336b0ba9e4a836508e1292b8fc5c0eb97d17f130529540645261708387d4200984187c3164a93eb231e206cfc8ea3ee66595892380f708eb815c4158001c6,
0x8111dc03c4aade1dacc8dcaeb27cbe06c866014bb4bf16e030b6cee96c02c0180a0630d0c9c598091049cc86b411cce08dfa46148dac403297602e86637d062d0ca09c5060dc5d9b3620a1943d8bd09ce2de4b247ca9d497249110e10a8b3c116cc07f25e0c43502484e040770ba95607a550201c23f25a81184b0f42e520861,
0x84f4800f9178ad060d85222412760a85c1f927a7e8e03dc0006b0191c26fe330e2a77176290edac248e560682283847e92e37f2780a819c0a4627dc10a102522b0d7a8614a9849d3610620f9208a9130529540645261708387d4200984187c3164a93eb231e206cfc8ea3ee6648eb81000718769ac4560544081721213207002,
0x8935f800076815102188471ac706190483856da0c6098bd63a391889b66062a17faaa01c00803014608ebc088970122098f1ee6de10db588021000c0b000712199be83142066c0c91c6e2ecc839796fc589c5bc9526e590726e310251830896e61800015a02a205c1b856dac298737b13302a1812512606c0d1ab0508ac548a3,
0x8382d8058cb0362d408cca03f11a3e8b400611667030a5053a52c2fa9f536b2d1704f4580ec51028038094d5093324dd4b336b2490c0449490ba0e80d81a5327fd369af4562a5859c94800f8b88e02b60bcf09e712a131529034f05dd3eb231e206cfc8ea3ee6644187c3164a84bb915200b8938486e61817105634a2ec8eb81,
0x8a40c61a1399d811e4594fa2f35aff4528324624f49f81c06e14d239582821d0d28bb126bf1b98605c4158001c61da05440a5d0650280101112e03c4ab6f0e6b783cb7f156bb8428160000645138a766dc0333880bc4182e09a18ca48321a201caa4a50998146801399e042de84db0f2dabac9f19c1c21980519a06e5b80c198,
0xb8a766494498a06c0dc0189ab050df04006114028c27b6a71a9c4eba2f15add8602440960d00993c0544e9b0831826db1e2b842a2350249dc3a42449a8650f634ce9b78502a84cf27521c97c4404c450e088da4809c345610bc0607693b9c4198709bf9711c056c17895098a94819df01635c02a630c69e0bb9e13ce7dccc8bb,
0xaaa03aa559390904c8443e9060b8a483227d6463c55137a136bac9f11f700000412a85dedf9308678280080889701e255bd09b5d64f9b78735bc1e43300a134318b7018344038b6016340fccb50233280fcb4006324dd4b336b112525bf8ab5dc2142ea795329244599c02c0011501a0bea7d4dacb132f240c8a20350c11609c,
0x9583568ad37c1b2aa9683d22e09e128200a20505541e9ad7fa1343a8a5064974ac231120000e31ab2a655923c1a08012cdb95507acc5f284d0eac947aa5d814d047300038c3b4191532accf483b281020560b36b0ba9e4b38064540682fa9f0350c11609c24a24c503600003b4b41aa82a0080889701e255b78735bc1e44d0e2,
0xa9284d051772de6fe4700c00002e5fd710566e6180002610ce209542fa8484f52e0754600c82603d148ff4aa0403580a02587a14613d2d95745e2b52204b06804c9f81c06e14d23c1a2ae080278624be2212404e1780c0e23552a40409e02a0921541983c4b24b5219692821d09d3610620f9208a92a0d942384a4ae3f0001c6,
0xaf8248b81d72fa8484182e0830f862c952f514ecf045b600e4e10a8aa9244ca5d834334ed35d8b6739cdc5d9b8b1445043a1c702a2fc30a4b33e9d8d6a600b07240f1df250ce8b7b82236dcc3034f114cac490001aaa4c0c86717a04c40c272380600037e2c405dd6098294840cdaa80c841cbcb730c0475c08006da9f107813,
0x89a1c4aa80ea9564ea442f90904c414622110fa838cd337322d6cb837f2385043a33a2ded791c11b70447dc03730c0d3c4532b1240013206a032ccdabb7b38c2f440107850781979ca064e7c0301427e0700488206ee39a39426464e5b58806b23759a8d06fa27db20ef6803d5c405e690419920e56d8284060090162b96e10f,
0xb8b144bac9f37a136b882b1a5176dcc3034f114000e324170a5584c01912c6743388385604c9e02a27e0709d36106e6a0189140667801a98f000501973528527801939f65e7289f81c00c0501bb8e0122fd918ca6d6105a38ff1dc1b53d07e6c63459f8b254e4800700212e315c3bc60223b8d00786de1cda58b464e31cd1059,
0x89571227d6f0ed6f83797c1246d8f15703ae6f0d397d2de2a40417795b0921556c9b34b2431729a14580ec0e02500404893b7400a15c0900168a41db48af02aea04a02133e09cd080e3463184db97528011062c921000cc30764201dcc41153141f0a836508e1292b97b700f04d50932490c00d81a4562a5ad9706fe471b8bb3,
0x883856de84db5641acc8dcb842a255c101590a077c9404f0c497c4409972c1ac479730487e4148f10189f44889739ad35d8b6739c6707099a06e6601c19606c6501f88b6a0649ba889292a64ff88d10ecdcc888f118d6cb809126aa84cf24809c24d7e34f114cac4900038cd1c5ea411aa991498190cf0b04b810004dbc2180f,
0xaa724025c629a00f06882c89a1c4aa80ea9564e424132110fa6183807d3b69802c11b70447dc034f114455c632b124dcc300001aa06483a5e6b0a28331850c4b7d81838464d1e18b706923bd928f56ca499a08e6652ec1a19a769aec5b39ce69e229958920005459eb612ac0648381585e1940a0016b050809c271010a08305c,
0xa8e70ef98b58164909ccb40062da0613a98a2ccdac329a90ba4442f9196ae345870a85d4254b780a01c008b882b02261c348346c43fd3c98c1dc1b54702d4f41f83f01752217cc4808102508749973e45a8ee1654cac7c6c8543c20b0ef9286fe47150a721222699b99120a3110719a3161dc3588f2e6090fcb5e6962d1ad970,
0x98a3f0409932a6548199be06230e500d613e68c2f6198232d0018b58162ccdacb68180c2a902eb5f0beb64b780a01c008b882b0226e83483467c3293c98c1dc1b54702d4f41f83f01752217cc48080d623ce03dc0009908218a2e4c99530660c461ce186400ec8c404325480180a1c2578024413822367115f36b082180118bc,
0xa420785bc050691f20c8151711c04f4099f70449e07d8351803bc03a8f19cdddc6a7b08e1fc99b6b100a4017188128202193223944e9b0b2e8520c48a3531b60180a0650f60245fa7521c7095e382236d791c33a2de920271c457c9958f8d90a89358d8c119a7240f2631d014c7915b05e784160d71be5cc12127090000ef104,
0x9a00f06882c89a1c4aa80ea9564e424132110fa97d1484f3a234d139dc2ca6183807d3b69802c1c07b8465c491f70046dc132b1240006a81920e559ac28a0cc615be0a406c2e8312df60671a1a0062d208cb336b0c29402ea7945c13d1501a1440a00d430354d80928250be0cc5089c03a0ecb58164de5a5168d62da060760f3,
0x9705bc1e5772de0300000b97f5c4159a788a6562480009b5f4a08faada480959818656382b51704f488904510281707e4d53d4386330e283017b0cda3c3146659053a110465ccd7a862562349f81c072c70d6bfd362258a08743be4a0828c43161dcfcb5e2067510616741c669938c766e6455392012e31552a2e12a42ccf0a5,
0xaa420edf9931850c8e05471ad1da5a8b4c3102400cda805378bf1563454743b0809f7044d4089b093003bcad01a6c4c68b73631a2bd89fa2a42e0380126d6e60447705d222d58d4b3234cc39a59f96bc84401909008a55cba996f82259799265c6517c9963aa660aa19a2686707b99e14a6803c1a20b2c9c63b37322d2c5a35b,
0x8993081c52bb6e08e850ab82009e188ac8503be4a1b98605c4159a788a6562488ab8c232e248db820003543318a38626c83afa30e18809b8300e7d56d0222769012415127cc8d2f303866d0c07002004048088ee00a15d9920a6d25c43002370ef993005849ac6c608cd392079318e80a63c8ad82f3c20b06b8df3be4a0000d5,
0x8e932e9958f8d90a8784162a724025c62aa545c254859730487e5af2110064240229572ea853909145a6689a19c1ee678529a00f06882c90518840cea20c2ce838cd37f238c9c63b37322ca5d834334ed2c5a35b2e0dc5d9b8b144060000172fea2cbc07b42c3fd4a2085aa7c8b51dc2caa0dbb07348a5f08f17e16e60058182,
0x93a01e2a1ab19261e4442e36b2ce018b4c310be0cd379694840f01902a27a04c1a8c06eee35b58806fa27dc405e6d8f14b58166f0d38b68182a4040b780a092540761012e238198be53ee088d628664a3d47780751e339c01be35c845a08d04f611c3f93314c5919a1395200b8c40944649cc404324ea62832b1c67822dc2151,
0x8925c41588db820003543318a38a26c83afa30e18809b46178d2c0100f610046048ee0dac39a5a7a0fc192192910be204db31024ac11d7b1e5c0c4c67aa724025c629a00f06882c86b11e5cc121f96bc84401909008a55cbb2718ecdcc8b06112cac4911b7040013206631470c4d90403261c3101338e01d7f3236050d401011,
0xa7733eb1882382182d78f8b3a11cc5c882f31ae928308be02a718182600b0cf0458d344e7c8b51dc2ca50c1c9c903c9958f8d90a8784161df2507095e2a724025c629a00f06882c9730487e5af2110064240229572e4146220e334c9c63b37322ca5d834334e060000172fea0dbb07348a5f08f17e16e6005818213261038b2b,
0xb600e4564281df250d3c4532b124000838191aa05569be2282b4c002c727e5598e0f5648f95a08d06603f99a13909c8a4404324bd0cc32b1c6050d52bb6e64472823a1465d0a49f81c2a0cdd24a8e28219d20b69274d84119730726f41b9a80624509588d6a636d7f9815b6360d88523e890c030141523c475a6b0122fd1a8fd,
0x87b4ea4b8828c441c6683588f2e6090fcb5e54e4804b8c53401e0d10591343895501d52ac9c848264221f4e11fa236e088fb800003552f9076fc615be13d6ee71958809016ac406906000d85aab487c4d94a8c2f08e618ab8206aaac4278fe01402598be501a395a48ef64a3d5b292668239994bb068669da6bb16ce7399e08b,
0x8aa5129bc3c9ab1fa9b10329e3e0934ed1e33b85941ba8c23ee0089b8f236e08000d509e41dbf187694d61be13e27a7e9f33860825a0030ee0da599b5a7a0fc1741d2910be9b47a05f0662044022a0349bc5c36a71a06a1822c138e08df925126281b00ba1986adaa9c50609802c26563e3642a1e105877c940bd09c92444065,
0x9c903c39d34a6563e3642a1e105877c9425d450135331563a234586af514e29c40a33316978312576dc11cc130c80e4146220e33462c3b86b11e5cc121f96bca9c9009718aa7d2408f3fca65be08965e649971945f2658ea9982a86689a19c1ee678529a00f06882cb6f0e6268712aa03aa559390904c8443e9840e2a0dbb073,
0x8d100ed7dab1920b8dcd36217456d880d9136a257c0101200a7c1ae1cb1487dd182184e6910318d201c009bdbc6022261c30410428407706d68a96c948ac4f41f83f01735e1114885f312020d8852102200548f16d4e351a8fd48e895c10c16bc7c5250611768905f015388848e32b1482da5bb0c006298c1a013274a2930058,
0xa683dc86cec1fc3b478cee1654ba8a026a662ac74468b0d0ca1ed3a92e4bc1892da670968e5aa0e719ea9d7a8a753e920479fe53a9c4469fd32c754cc1543344d0ce0f733c294d0078344165b78731343895501d52ac9c848264221f48fb80222e4089b8f000354279076fc615432884889181036870eac45fb471fe0200a363,
0x9a00f06882c89a1c4aa80ea9564e4241326563e3642a1e105877c9406b11e5cc121f96bc8443e91b70447dc011172044dc78001aa13c8398764cd2943288676d7ce1866488918100806d001c3132e478078e03755d028d5db802886b1308a43ee8c10c22e3869cd222714d418c6906158cdede31697cc9802c0e74d27c1268e5,
0xc291487dd979ca46086191c324e691073a693e093472a683dc86cec1fc3b478cee1654ba8a026a662ac74468b0d0ca1ed3a92e4b699c25a396a839c67aa75ea29ca0867072309248884bc188a1839392078c587753e920479fe53a9c4469fd32c754cc1543344d0ce0f733c2947706d4f41f94885f20a3110719a54e4804b8c5,
0x9df2504146220e33462c3b86b11e5cc121f96bca9c9009718a6803c1a20b2268712aa03aa559390904c8443e97e16e60058182132610389c257846dc111f7000006a84f20edf8c3b26694df143288676d7dc19c50cc911230201008f1350615489c0e180e0048bce001130e07d1e3621fedd5740a3576d186db802886b130b52,
0x9410ce0e461249110978311430727240f1df250a1d4b8773203ed49a0453a7b90d9d83f8a25378793563f53620653c7c1269da3c6770b283557a0dd4613f5e20006a84f20edf8c3b26694cd1ac37c2782fd588020224e807a526ac5803132e00c050048826d6105c3ab11dc1b53d07e6d2f9d4885f31202132b1f1b2150f082c,
0x8bf482dbce123c0002e4fcb603560a05089c14613d168d645e2b52103c4889041937f1707e4d6a75380f70001c24790a5979ca6a636c030140122fd9193968e5084023c042840948ac35e110d885248e89522a8d1523c4339ad176fe05cbf646a3f53b99f388849c10c16bc7c59d08e5e635d2506138c6593005814e2051998b,
0x8a23081c4c3392710179b63c56f049dc21516c83bda43e26a839db007250abdc3a8cb50ea5c3b99066a34194bb068669da00f5648f95980fe67822c0900102ab4c7da93408a74f721b3b07f0ed1e33b859522a8d380f7071afb16ed905c9f96562487cb836e6181a788a23ee0087b7e222e408db8219adc8000d509e41c0c834,
0x84b47233d53af514e504338391849244425e0c450c1c9c903c77c94105188838cd18b0ee1ac479730487e5af2a724025c62a9d4e2234fea9b59422dd21945f2658ea9982a86689a19c1ee678529a00f06882cb2718ecdcc8b4b168d6cb836f0e6dfc8e09a1c4aa80ea9564e424132110fad646eb4d762d9ce737d13edc5d9b8b,
0x9c34e29a830ac601c008b4be6022261c30411dc1b590a3703e88d3d07e0fc05c9384852217cc480835a16c4088014a0c9b538d462240d78446ec8f5230533621481b01c486afc548f127c04c19a4046a3f49e2b17043059d08e494185300584cac7c6c8543c20b072a6814e2051998b0ca1ed3a92e4b2bd0249a35d0fe52da67,
0x9270906b42d8a50648c4482461482e8661c50602f4272491106bc221b112c71c0a8bf4827240f1df25029c40a33316978311c24782e4fcb2b12447dc034f114dcc301117200006a84f20e0641a0ef0129d46d3231940200a33f16401d6cb322bc1799326e3ac8b4ba01d29ecb49c002024014988a1310ce0ae9aa512288e022e,
0x9fd32c754cc1543344d0ce0f733c294d0078344165bf91c6962d1ad9701343895501d52ac9c848264221f4c207130ce49c405e6d8f15bc127708545b20ef690f89aa0e76c01c943a970ee6419a8d0652ec1a19a76803d5923e56603f99e08b0240040aad31f6a4d0229d3dc86cec1fc3b478cee16548aa35af2b07046fc0fa23,
0x87d60c224e03dc3848f1958921727e488b9023ee008db82000354279070320d0038ef01eac61812504a06c0d01d0768ae0da2d1709b8199aa512178030a2380599b5a2e386174c92714d4d5c6886158c038011697cc044c3b86082d887fb6a104d185fa600b0564280e54d01943da7525c96d3384b47233d53af514ea753888d,
0xa31120918520ba198714180bd09c924441af0886c44b1c702a2fd209c903c77c940a71028ccc5a5e0c4c851bb351a0ca5d834334e5c4158690689e4c628e05a1f80b9890102041729108e9e80398b0ee619c901200205569b880bcdb1e2b7824ee10a8b401eac91f2b301fccf045b641ded21f13541ced80391730487e5af211,
0xb5f0beb6430aa44c016132b1f1b2150f082c1ca9a03287b4ea4b92da670968e467aa75ea29d549225245e44187c54e4804b8c553a9c4469fd32c754cc1543344d0ce0f733c294d00783441644d0e25540754ab2721209943a970ee6407da93408a74f721b3b07f0ed1e33b859522a8d0c61a13990d03e88c9384835a16c52832,
0xb541ced80390630d09cc86a461482e8661c506071c0a8bf4827240f1df2502f427249110978311c247847dc034f114cac490001aa13c8381906801c779e33bec4092afd816c11d7ad83bcc79702ec178c4c67ae075cc0c542fa848c3cb68660140080916e0300149896c02cce0ae96a046288e016800c8b8e19666d69c53505d,
0x8182ccdacb780a0ba648339b90c28282f95e6ae4e9998ee02000807ab12e20ac348344f26314702d0fc05cc48081020b9488474f401c3287b4ea4b8c58772e6090fcb5e64e31d9b9916962d1ad9701343895501d52ac9c848264221f4c33920240040aad3710179b63c56f049dc21516803d5923e56603f99e08b6c83bda43e2,
0x85e6d8f15bc127708545a00f5648f95980fe67822db20ef690f89aa0e76c01c9bf91c6bcac0318684e64349384835a16c52832462241230a4174330e283017a1392488835e110d889638e0545fa41392078ef92814e2051998b4bc188e123c6e61808fb8069e2288cb89236e08000d509e41c0c83400e7f01196b02c5a00316d,
0x8d90a89358d8c119a98c740531e456c179e105835c6f8650f69d497105188aa4912922f240cea20c2ce838cd0830f862c3b86b11e5cc121f96bca9c9009718aa9517095216678529a00f06882c93d3f44fce0b7d13edc5d9b8b144d646eb4d762d9ce734b168d6cb809a1c4aa80ea9564e424132110fa619c901200205569b88,
0x9070320d0f18232d6058b40062da060b336b2de02830a500ba9e433c2445c13d1501a5f6eb8510280350c1708bc354d80928255da5f82f8331422700e83b5b67753796945a359739a24840f01902a1d83cc9d3614f03ec1891451e339a98db0fe4cda39423102504005f0d23e54807e2e23813d86d3ee088779e34c016132b1f,
0x8812843bd3ab4617e0200a0073f8d79580ba198714181c702a2fd209c903c9958f8d90a8784161df2502f42724911097831105188838cd06b11e5cc121f96bca9c9009718a6803c1a20b2268712aa03aa559390904c8443eb591bad35d8b6739cd9077b487c4d5073b600e4048008155a67091e34f11446dc111f7000006a84f,
0x8bf3e22ed581c2478000e40bc6bc78cfd13f5164f15e8343c6619c937d13ed646e812002dc5d9b4d762d2c5a0155a6e2c5137f238d9ce735b2e0d007ab247cacc07f33c116e202f36c78ade093b842a2d9077b487c4d5073b600e4268712aa03aa559390904c8443eb730c0d3c4511f7000006a84f20e064fe07e52217d3d86d,
0xa044d09a0f72750003950da1b3b07e8001ee4eade4ec1fa00033d20b353848f0001d83f4058b50232da060b44152de028761012e2380fb8221de104318686d4e353990d7046fd230a4356d545d0cc38a0c05e84e4922203287b4ea4b89e2bd6ec300308a04e275d2204b3848f00025f3f00d4333863ea718f883038e054e20cc,
0xafa2fec11d7b1e3dcdc5d9b8b15605800019238d3c4511b704475c091f70044dc7b730c0c1844ae20ac000e384f06adfdc4aa700a98c1a8d60169300c9de03c300089c802a2fc60b8371adac400800bea403f26563e3642a1e13ce9ec369f70441ac47973048000e3b776f87e1531041dca4d49a044d00007da9d53a7b93a800,
0x81b1061f0bf00d5129bd5501d3f2d78c58772f8dc43cb5b52ac9d088030e64483a93053e921be89f212ee5881255d82f047ba10240040a86617a654ee0b91ce9a47ea6c40ca78f824d6a839d2ea2809a998ab1d11a2b08ed27714e2051998b4bc189bb0c048e8941ba8c27ea2c5da243888480f8c814613d178ad48812d703ae,
0x8214204a4561af0886c4290a91e2d9077a351fad21f124a0c2d80392600b0d78f18be02a350249c902277c058c103235c02a4d666bf0efad83bc98d6c28e05ada5f387e02e624041e101e204170d903ea4423a6509a9e8038ee5264146220e3344182e2920c8a9c902a929425c628992f46803c1a20b29f5919867a6268710f1,
0xb807e84b51f8000c0db1520d72dc5f8d684f5622e1370334580ec2f006038094b336b2490c02e83a03606936a98456354001262d0a0d580bf68e3fc040146c634403a5201c0080893a6962d1ad9086ccec5a60dd6b096da21bc6a044dab1600350c03124424a24d392183560a1189f735afd05294470215c0201200702c938a3,
0x80b2ac54d5e0f44d80e91501a0b8dac0d4302ce018928250be0cc0e83b4de929168a65081183a00d2f8dc439845506ac0b48232d6058318684e645d1803214816cd7844362d080101224ee98028576eaba0b6818256988050096d22783287b14e204119f801a2d5c2bc54ea4b9199e96f049d2f06249a0d53c86351e16931005,
0xaa35081189fa8b03e321178ad0961e92d9570c2281389d748812d3eb231e206cad82f3c203c6c81f4ca1353d007552489491792de02833936494184b882b0d20d13c8634c4014b98243f214571056656248eb36d0000d47781520edb06b8bf35a1383aace13cda16738578a1301eb7869c5502024d06a98802800094db06b9ad,
0x8650f69cc8ba754e88c0e8232102080b18a60884ac469b10a42a53b2c55a26b85616a0464a05196800c498129666d64921805d07406c0d26d3888acf4256094119b295102054d5e1570405644e8517d0b7087af81b2b81d72fa2fe0580001934ed09d805f0660741d80a012ca0430490aa9bd2522d14c035a3334196bb498259,
0x8152e20ace481130e05c348341820643fad84f218d268354c40149fa8b6ec3000f8c814613d178ad0961e92d9570c2281389d748812cb98244fac8c7881b3f2144ad82f3c203c6c81f4ca1353d0075524894917954a8b84a90b33c294d00783441658308969e2288cb8900071c1a8ef02a41cc436c13635d7c8162da06031868,
0xa2d3629602a84802054d5e1570405644e851468c30c6b00308c705eb0475ec78f7016000064e71666d649218366762541b285d07406c0d00a012d30328470949b54c22b1aa035ce358154c44892575aea08228726e25f40687559c13d589ac0506a9f897f7a6df418b71766e2d47b860825bc0536a71a19c9b382182928308be,
0x89a1c4aa80eb6d0bca5593989010418cd90904c62c3b9dc1724f15e88105c784078d903e99426a0e4da4157c29108e9e803a0c4027d8a411f700000e38357103bc0aa10562058b68180c61a03287b4e645d3aa744607411908104058c53044256234d88521529d962ad135c2b0b502325028cb400624c0942f83303a0ed3792d,
0xa412f68ac7e1ad0b6958250a5064119b2a31120544082461481242a93d6aa2e866259746714181af0882f4270a7102924442333166a9f19b112c71c5c9c2478000a91dc4be544249dc3a4769130d52a234d418d1504760fd0003bce115e8202acd38279272a471dbcbc558c411c215117c0546a049392078ac8503be02c6baf9,
0xa831ac9081e22c0760c81501c04a4e9b09248600c41f01b034904bda2b1f80009e1264ae544e98d23a497ca89da504000a91dc4d29a4f827700039d26a4d3b4a08001f04eeb08ed2820003451315848c2912e3221743306822638a9dce123c3b07e8001da5043592103c4580ec1902a0380949d3612490c01883e03606893848,
0x856656248c691f34a2ec001de6d2c94bf96f33ab713e17220c2004b1096dc0556114a132f2554064714ecd4985c6e00c44187c6f8f9cc59152b60bcf082c708af48eb81000779b497f4f84180a9882a22a52003e454068183610350c09d82a24a0941983c03a0ed2193c45a4312c055090040a836508e1292b9510005489e126,
0xaec410bd87faeb40cca87eb5c6e61819589234a2ed02268000e20ef36964a5fcb799d5b89f0b91064f6b380101112e03c4ab7a136bac9f066014b7876971056be06c869068b81d7279206be8bfaa409805800094042064d399f04ed09d81a101cca04309972cbb50f3343dea485d082256628041882a268c6309b72ea50022e2,
0xa8f318de84da7635ae18b8a782ee198050ec2025c4701f70443bc03a7b59c7d0cc173048001c41de4c2da59297f2de614ceadc3f09f0832c204e678109a101c2545789920adfc8e337322060000177720480081558468c6309b72edbc21a9400842001a10336839368970dc4157c08105ca9c41a9108e831961035da82995901,
0x8503e866171056000e20ef37838c2f5b4951482c29a996f30a675b62f902801d55009104bf8db36b100200041887cedf418b1017a05000813248dc5d9b0475eb81d738b156c78f72fa2fe05800019238dcc30306112b882b000706da58517f5f0c70c537f59c9b90799b31005d0880330c1c0848430fa9c03f82d6dcf1946bb8,
0x87d3b6a48bca110fa419611730489f5919f90523c5c53011c602804add3e403450a6563e3642a1e1058e115ea600b0bd453b19306d791c3822361943da7521c920273247cacc0a833c116350249dc4d25a0031666d61741d26d35e17c19a6f25a5f80697c6e21cc22a832041d4232851f09602a84802054da715704013c93959,
0x9b112c24d7e1a51767091e000710779bc1c6278e04a8ac26469f1610f1036001c41de4c2da59297f2de614ce9065b87e18680002e2140cc2c5df0503300a2e20ac348344f26314702d0fc05da30db312020030141020b80488252211db58414f401c770223ec4047697170ef99bface1061f0c3070552488c587763a6117c90f,
0x9a34b0154240104c01617a8a767822c6a0493b89a43c8d4512fc0318684e645c4791653e6c11803270446c308a04e24843b8eb50e558468fa53a52d170c803c28c948ac35e5c83287b4ea4383d8ec516530489355426792404e1780c0e20cc176718523fd358121629d96d0ba1ba3a624ca0ca9b4e2ae080279272b21409588d,
0xa106bc3c0149f861ab755400c01241c2f00b41cdb17c99c1c27d0cc19a06e6103796e0306601c1820d45b00b19606c6003496a0466501f97e01a5a0031926ea5f1b89666d6224a487308a1741d2993fea0c8126d35ed488a30b3929001f0306c24ec1508b3381d42305f0660cc1e3247caa6d002851f09bc96a43278cc0a82e9,
0xb83702d24ca96f30a67484a7d644375b20dc69aec5a51876ce7380800203000007a5302eee40900102a0c5be1946b07895586c528011a788a0007d484b636e01f586bf312af2049afc000e0dc0995340e2d7cbf312af20d080e714eccd18c66e00c44db970280044c85d52801009be46f86515484221000c3e3a967c6153e00c,
0x93e028005703ae0cc02809bb95f45fcb882b02c000348340324713c9036fc2bd5204c5c4159b9860000da4b79096dc5c976095544da0c40170d20d03f82d4f240d47b2d5481304a02133e09c4bb3430c1c03eb0d6e2ecdc5af9342038b800a132175b11aa0cea8954842526244783233e8660d18c6136e5d4a00434a2ec00261,
0x9de6d25fc831094f87dc0787f684e59490ba1300384112b34009cc500833c084c401712a1303fa1c54a40cd18c6136e5d4a00431a47cd28bb0006748488012c61d3cb350565c0050694bc19c4d8006d25bcb937a65ef19bd09b70c5c43300a1d8404b88e03e8660003692dedb8fb32e12a038012de1da0444baf81b2de84daeb,
0xb4965e5fcca96f30a674831092a200409be402a5443e0703121d8001de6d25fcc29f520c4253e33f30ca890f2ec5442089589445c628042a41f66200ba7966a9358d8c119a7240f2631d014c7915b05e784160d71be6348f919712000ef3692de67484b6e2e42004b07e51cb70c3b5b002054a88134a862499aab0d8a5002000,
0xa7966a6200b986544a3c6707f684cf8653223940180a0091040380136b0820444bb8778cde9978970dc204acaa71069e8038ee0447d9971730487e4148f10189f59136f0869358d8c119a7240f2631d014c7915b05e784160d71bee115ea600b0bd453b3a2dee088d9035da7d0cc3730c0465c498d23e001c41de1aa2f5c0b69,
0xa6138c2f5b497f2de41cc3af8310544a50992f4aa0321a20b29f591a930b8268710f103620c3e2aa03a7e5af18b0eea5593a11006424a891f700475c08003bc3545eb816d2d259797f32a5bcc2b8833a41951001026ee40a83102c001be0de032471b8bb36d8285bf0af716f20060091288b84112b0162b9520fb3140216e35b,
0x9ac090b14ec92650654da715704013c939590a047dc00935f87091e000710779bc1c6278e05a13b37162adb80316fd0500a0015dc2140992402c001703ae0330a17d4246ac835991b90cc028b882b0d20d13c98c51c0b43f0176f8f9c40894552489491791061f0c58770d623dbd32f2e6090fcb5e4221f5b98605c415800264,
0x97b6a86192b04a08cd94a8ac26d0ba132b1f1b2150f082c708af5300585ea29db00721a8124ee2696e8e989588d3622583c8d4512fc0318684e645c4791653e6c11803270446c308a04e24843b8eb50e558468fa53a52d170c803c28c948ac35e5c83287b4ea4383d8ec516530489355426792404e1780c0e20cc176718523fd,
0x80d142aa4911f96bc4241318b0ee1f4edb6d0bca48bca110fa4195119c1c27d0cc19a06e6103796e0306601c1820d45b00b19606c6003496a0466501f97e01a5a00308b3381d42305f066a6ddaa8533a9bcb4b2e3c0b9cd12420780c8151926ea5f1b89666d64e9b08892921cc2285d0740c41f3487c4a657d2832589b4e2241,
0x925126281b00002a46a9613f4702d08d604824ca0ca9b4e2ae080279272b2140003883bcde0e313c544050039dd0122096d17e6d6201760d96fa0c40a001026491b8bb35c0eb9c5a8f5f5091c31710cc028348f91d8404b88e03ee088778074f611d4802e100020c41515f243c4d0e25ba2b95501d0140254ab271061f0c3070,
0x8221de01d3d8476f82014802e100020c41515f243c4d0e25ba2b95501d0140254ab271061f0c307001a285549223f2d78848263161dc3e9db6da179491794221f532b1f1b2150f082c708af5300585ea29cfa19823ee00003883bc354e30bd2fedacb79856d241da136508e128a88104ae3f0248554540692c90c0350c11609c,
0x8ef654f19c30416f4cbc770222e6090fc8291e2030fb32e4fac89b784321000d0819b20ed090726d418cb081aed414cac80aec410bd87faeb40cca87eb5c4c0161c111b20a97d02268000e20ef0d538ce045eb492fe655b596f30a675b495100205418813248dc5d9ae075ce2d47afa848e18b88660141a47c8ec2025c4701f7,
0x89666a6200b87f438b882b3730c06348f80070abd1c1b6b33a4253c9875f020195bb36e00c5c5bc7028004d002702694ccf0216f8f4c3e07012a130c3b3554a40d3c0340d00acb800a0ce26c0700212e1b9bdbc60222604095954e20dc30414f401cfa1985561b0d18c6136e5d4a00434a2ec003852fedacb798533a425b7172,
0x8ec2025c4701f70443bd951730487e4149a318c3c40609b72e9f59136f086a5002380782e088d8bc060711aa9f4330d3c451a5176001c43854b89857a1ab38c4f5a497f32a8c1b596f30a6756c109658024058ae01a2856e21e6da379760d96fa0c40a0015c0eb809bb95f45fc0b000032471b8bb31044adbf161716f38c5008,
0x8160000648e37e7cce1820aed3bc3b83687e02e9e83f189010a442f9860e01f4edae20acdcc300004c8984321696d6410c2ad83141a9531075f02019700002eee40c970024005ad0f002b0144c00e34009c4bb915200b84032b5f23b56f93f33c0840700230c1c04a84c02225c3eb0654a40dbd09b4ec6b57ba554f05dc3300a,
0xbe26a8619b00721a8124ee2695ca6840e174142620d52c22a6d38ab82009e49cac8502d00182f8334de2e0b336b0ba0e9369c42fc0343a84650a298be3710e61154192c3280fc4599c536b2cc93751125254cafa4ac12873a4d236e088eb8123ee0049afc1a2898003883bcde0e304745a6b1ad80102a364099245c0eb97d17f,
0xb6a71c918298360386581b1800d25a81193e0262347d0771d618450035096a74a5a872ac9c490a4515a8b827a313ee288140a54c29958f8d90a87841638457a9751404d5029802c2f514e5043a033480e01e08650f69d48707b1d8a2ca609126aa84cf0214204a4561af08829c40a332fa920270bc060711aa93c5446c44b348,
0x8475200b84032e5f243d6e8ae014024068a16da1788305c54e4814906412e3155494a1325e8d00783441653eb230d623c4d0e21e206cb98241061f15501d3f2d78c587752ac9d08803212cb16c9b3004048028576d2544ce0e13e8660cd0373081bcb70183300e0c106a2d8058479160f23503186820a97d4f9c55125f13990d,
0x82242200cfb0e0212010b800a52ae5c33c14134319bf8ab5dc214d100e5525280b000340fcc4abc8132f240c8a22b60bcf082c708af44187c3164a8778074f611d4802e34a2edb98605c41588eb81126bf0001de4c2e05c19952de205c5a8100005dca8195a605000813248b81d72fa848198050ec2025c4701f70443bc03a7b,
0x91d702d3c450003bc355c08bd08e655b596f30a67440b6f01419e139711c0a48bc9f7044418cd9f96bc839371881283bc03a7b08ea40170001aa2f4b78810260650835c0120355580b15cc00c22dc21e418cdb1c46abe092211006c11d7ae075c425dcb1e3dcbe8bfaf514ec64c1b06112b882b0001aac310781302ecb1af1f8,
0xb492d25fccab6b2de614cea90032de4368ef6541ac479730487e4148f10189f59136f086001c43854c2e05c1b492fe655b596f30a6753d9096b81913eb225261708400320e1f50835c5525284c8f06b65c00c00002ecb00900102a0c5b8bb3716a044187c41c9b9be0803164a8c40944c0161c111b61a609a43e26a8619b0072,
0x8543c20b1c22bd4c01617a8a720a97c8db8223ae048fb80000e20ef0d50c85a5b59855b02010837f7cc4182e386082a48320ee0da9f59186b11e3c40d97304820c3e1f96bc62c3ba11006425ae27a0fca9c902a929425cb08991e0dfc8e35b2e09958f8d90a87841638457a46dc111d702dcc3034f114001c41de4c2e05c1864,
0xa692a6d38ab82009e49cac8502ccdac2e83a4da710be3710e61154192c324dd444949532be92b04a236e0849afc000e20ef37838c11d16b2e15c02804adc21e03450af865cdb42f1060b8a48322a7240aa4a509718a264bd1a00f06882c89a1c49f59186b11eaa80e8f10365cc1229564e20c3e1f96bc4241318b0ee9958f8d9,
0x8370a6a7cd827322e91c482300641e46a0a47faa25f81ac6b66501f97e01a5a0032e534222cce07508c17c1981c2e8a6d65a8514c9bc5c26563e3642a1e1058e115ea600b0bd4538a13105043a380782e088d8650f69d48707b1d8a2ca609126aa84cf24809c2f0181c46aa6a96113c544c34c13487c4d50c33600e4350249dc,
0x9203ee088fc82954c1f8778071e20300a0014f6d713eb226de10c09b2c21000d070c3420dfc0b000032de54885f102dbd6c9b3004048028576d2544ce0e13e8660cd0373081bcb70183300e0c106a2d8058cb0363001a4b502320a97c468fa0ee3ac308a06d4e354ea1950e799389d76ec3012204b06804c9f81c11e45831868,
0x8e0708af5300585ea29cfa1983463184db975280119589234a2ec001de1aae05c1b6b64a5bcca99d30a425b71f65960709f01306e14c1a84b48e241228ad4600c9170c8148ff40f0a3358120a08740007189e92824e54476adf27ebe19580e004619e981112edf418b7a136dc5d9af74aa9e0bb866014e2de70ec2025c470096,
0xa693e8660003883bc549c0b836d6c94b797f32a674c290960cca8770222e6090003856d65bcbf99d30a425b71f73f0be80001932205ddcb3620a0480089801c054189a004edc5d9897722e2d40b7c100a4017080656be476adf12a6781080e004618380950980444b87d60ca9481b7a136bac9f27635a9e0bb8660143b080971,
0x91d70247dc00935f8001c41de6f07181a81b5020040a831026491b8bb35c0eb9c5a816f82017d42410017c3300a5201f8b88e04f61b4fb8224cac7c6c8543c20b03588f2e6090001de4c2e05c1b6b2085bcca9f8104aa1532f81dcb2c8300c012d259100b7149f0060f00527e17d1f6596dbc21b8457a9802c3600e4350249dc,
0x980454069c22bd4c01617a8a763260d9e08b1a8124ee269700f043287b4ea4383d8ec516530489355426792404e0c2281389d70ee3ad439e620a97db538d6ec301c111b1780c0e2355278a883c8d4512fc0318684e645d18032148ff4d602814613d178ad48812cd52c22a6d38ab82009e49cac85060c225710566e61808db82,
0x9a00f06882ca7d646268710f103620c3e2aa03a7e5af18b0eea5593a11006425831840de608351800d26707099407e5f80699a06e22cce07508c5b80c3247ca661df29b400a147c16c02ccc0a82580aa5a8118480205a0031926ea5f1b89666d6541b285f066224a487308a1741d0470949be0da99492a0c6aa6d1e895c7e309,
0x85508ecb92c90c2a6d38ab82009e49cac850000e20ef37838c8b59580102a2f409924608ebd703ae62277d8f1ee5f45fc3f01702c000c48080324704082e6fcf994884770c1053d0071dcb2d8e9845fa6d5808e30040497c90f0140240285730c1c16e9f201a285b4b420fa76db685e20c1714906454e4815494a12e3144c97a,
0xc3024a0940e83b45acac939512522b0d78441224d43d8ec0ca1ec538815426794594c4ea4391997d70446d2404e1780c0e2355700f049e2a2362258a0874708af5300585ea29d8c98367822c6a0493b89a4d52c22a6d38ab82009e49cac85060c225710566e61808db8223ae048fb80126bf0003883bcde0e332e020541b2849,
0xa712428b82799c1c26501f97e01a2881419a06e22cce07508c6b42db247ca661df29b400a147c0791a818c340a5064cc0a82580aa4152fa892f89cc86a311201200836a71c9182996800c649ba97c6e2599b59506ca0d80e05f066224a487308a1741d0470944f809a6f836a6524a831aa9b47a2571f80d540b093008a80d01a,
0x91c1020b9bf3e652211dc30414f401d8e9845fa6d4772cb60238c010125f243c0500900a15cc30705ba7c8068a16d2d083e9db6da1788305c524191539205525284b8c51325e8d00783441653eb231343887881b1061f15501d3f2d78c587752ac9d08803212c18c206f2dc060c106a2d8058c00692d408c3b8eb0c228143956,
0x84a4b6afd7a0cd6e40002425951ade8aeb2100056c291d23a4769410003b8348fca8d1727e40003448aa895f8b76c8000192434c4c74a2af300050c1d0cc1987091e0001747111fa6225a8fc0012b0449b1362065020007ea9e53c7c13b80040ca040081517a04c9230475eb81d73113bec78f72fa2fe1f80b81600062404019,
0x8bb00068c4d0e11c224d7e00033866d37a6f1faa78000785129a94b8fb53a0003b287256bdc7cb830001d14291f2566348f80031620926af640ca04000fe410911220e749a000312734369a872a1b00018138a9264c38d7d8000bc9bd33ac82eaa48001730d48a1c39f04ee000741f244c8a068a260001312ea414ce33d20800,
0xa9e7987091e00054ca413d0d901a02425a9d796701ee00054ca413d0d901a02424a97660a8cb60004c08d12528c4ec3887111f7000004d2ab2945288eb810002615492024046dc100012ca9d1722e232e240009454a9c939115718000482a149092089b8f0002394fa714e2445c8000118a74632ca21edf80008a5362ec631a5,
0x80b0eebd1a31d66da0015427c02a41c068755e6f54eb36d000aa13e00b20e04c3aad9614769410001e202d5429201e18d65b093b07e8002a81e202d4900f0c2a91e91d66da0015429201e02c7885f478a90e123c000a9803a641dea4007861594f40e03dc000a99482641de17c04811590b64e03dc000a99482641de17c0380f,
0x879612f84f8277000aa88481301e1e53ab0b3dc9d4002aa2120540887760cf80f7275000aa88481301e1dd793df3d8bc8002aa212054088755f6f78f62f200042409aaa01e1d5413d93b4a08002a84f80548380d0f2bddec1da5040015427c20e04c058793f4f5cec1fa000aa13e00d20e0543baf67ac760fd0005509f083813,
0xb5b6ce248d3b2b124001a181932264595892000cdc0c941282cac4900002ed0d9b8895c0c1844800032c79891ee3dcc184480063c05c588b160c2240031202e1596f2e20ac0000cafa5dc5fcbfae20ac0017d01710a21571056000bb80ba817448194080002a06447a687408113400003205446a7768e7c13b8005544240a811,
0x9ce7e624d7e0007066544a1a07165b1a02a32d80006a03a3bc9d9461a743e3e5c18005b62fc6bb681324247796901e9b9c596e144dec5bb640009b12b2821409b92c37750805c300a26e61800038b0324708e3730c0001bf8191562adb986000005dc5b7f114739a788a000d9c0c9702e0d3c450006b60648410869e22800017,
0x9666d61741d26d35e17c19a6f25a5f80697c6e21cc22a832049001f0306c24ec1503307890c9e13d38eb188207508ca147c06b11e5cc1227d6463c40daa9240264bd1a20b2c0867b1239cc74c23011c6c64c18003ba2fc6a9524b27e04d907016be1bf06402687d1ab0475e04800b1e3dc0556981800005c2b0001aa41d8e312,
0x9524b27e04d907016be1bf0645bc61c080026c4ec80796e52211d8d9a44f401c770223ec404769716962d1c3be66b6420c206f030000c106a02e214c00695f6eb83c9fa0eebd1709240f68c8fa2431d69ad3b99f3e45a9b42e86e8e989588d362148548f146a3f5250614c0161c03f4358120932835fe971859c962e440b4006,
0x8195a60500081343eda17437474c4ac469b10a42a478a351fa92830a600b0e01fa1ac09049941aff4b8c2ce4b172205a0031666d61741d26d35e9001f0306c24ec1503307890c9e13d38eb188205f0669bc9686b11e5cc122a745c25c629a00f06882c905188838cd36f0e6c0867b1239cc74c23011c6c64c18004c87745f8d5,
0xb0b392c5c8817e01a5f1b887308aa0c8124007c0c1b093b0540cc1e2432784f4e3ac62082f80a9c903c350249dc1721d4232851f09602a84802054da715704013c939590a0000ef38838ede0a8a1043e058b68182d408cb7b2f0c6348308b66f625c0800201e5b98d9a41dc1b53d07e52217c409b66202f5823af63c2c40b000,
0x9ce6de1cdbface63a611808e35f243c050095ba7c8068a16da1788305c524191549201325e8d10591345293eb235540747881b52ac9c4187c3f2d78848263161ddc22bd4cac7c6c8543c20b1c10c15ea29d8c9833e890c75a6b4ee67cf916a6d0ba1ba3a6256234d88521523c51a8fd49418530058700fd0d604824ca0d7fa5c,
0xaf514e7d1218eb4d69dccf9f22d4da17437474c4ac469b10a42a478a351fa92830a600b0e01fa1ac0904994193d38eb18820be02a7240f0d40927705caab0d868c7089b72ea50020003bc71ca91025d0c95851692fe65484b6e314a498e0643f2b78d20ee044c68b71f6202038010ed2e20444bb8778cde8698645bcc0867b12,
0xadd59c950090010fc3380a83151c3edbe3e754a9c8c4b6812a2bcb70186feb38b60165f23b53c8f32d408d6f93f0d2978318d20c22d8070026e2ecdbdbc6022261c5af95eeb75c306b3420396eaa86d82844c85d01802554842016e293e00c1da664780293ec3a9c22bd49ac6c608cd4c63a0298f22b60bcf082c1ae37dc10c1,
0xabd3e890c75a6b4ee67cf916a6d0ba1ba3a6256234d88521523c51a8fd49418530058700fd0d604824ca0c9e9c758c4117fa5c62e4405f01539207954920132aa16eace5ea29c6a0493b82e4001de38e548812e864ac28b497f32a41884b6e104b8000017502064a0aef192cd88280064ab704caa801202c5700d5500017a2e8,
0x8ab6b64219b9415f6eb80c0005c22f00bbb949ac6c608cd392079318e80a63c8ad82f3c20b06b8df5e635dc10c10007785fb6932a4257608030ea3809ade4501ad5697265ec385416e030c087216c02cc716f16a046194698631a41845b00e004dede3011130e1835b6c1420300480b7147e00d8f06469f0322930b862d26b84,
0xb82182bd453b19306cf0459035dada17437474c4ac469b10a42a478a351fa92830a600b0e01fa1ac0904994193d38eb18820be02a7240f0d40927705c95369c55c1004f24e564280003bce20e3b782a2bf00a0071b0024412da4acdacb089666a6713799a06e9e07d998070a953919606c2545788f1182444d08d10ebb8bfb7f,
0x80e132aa16eace3463844db976de10d4a00420a3108400320e1f5070c342087cca03f2fc034b4006324dd4be3712ccdac449490e61142e83a5fe9714c9ff506409369af6167252003e060d849d82a1166703a8460be0cc1983c648f954da0050a3e13792d4864f1981505d268d2c055090041c22bd4cac7c6c8543c20b18b910,
0x96f65e194698631a41845b37b12e0400100f2dcc6cd20ee0dac087227a0fcc705eaa745cc11d78975bec452cb1e162c482b3011c60580000a012064c880d142d09d836d1bcca04337d062050008135bc1ac47973048a3c671f9052a442f87f2666183b0f10182049518822acd0f7a7d1086283e2ed43c20970371766e2d7c9a1,
0x88d10edfc55b5b210cdca081800005ddc81200205418b71766e2d0024d63630466a631d014c7915b05e784160d71bed78f18bd32ae08608be02a7240f0003bc71da9b7d10061c84a8e340da4caa1f114df857816000250b6019238001c19a06d2655c5a0007c904bd8306c29582513b66e119b280058e540ce0162da060b5023,
0x8232da060b40060cac202fa9e0c694830aca3888480026438e59d482a61de5b80380f5bc050038db012209a39cd6d6585ad9086fe2ac0035f706d4c0c8971762ec45a00000a6ca68000325040ba8166cd417794d00022d0001400e36c0488268e735b596112ccd4ce26f4f03eccd03754a9c8cc03832c0d84a8af11e2304889a,
0x81000403d6f3621fed186d9590a0d78f18bd32acf045b600e4540ce2c62082f80a9c903c350249dc172d488a1666d61741d26d35e9001f1080068403b8ee0da9e83f2910be4146220e4dc6208a8812546283e26563e3642a1e10581ac479730487e4148f10189f448a92174000ef1c706220db732869804d5316e00eb800b16a,
0x8f146a3f52506117c054e481e4c01606a0493b82e492430036069158a92ccdac2e83a4da6bd2003e116800001de38e0c441b7d6dce05842e8700fd1ba3a63581200012a6d049d768d06687bda00b3648dc1930ee2ae0819915e09e39c2f0066aaf88b48236928ecb58166b2374b68186c8370328d30c6348308b669461dbd897,
0x9e1058d78f18bd32ae086086735a9dccf9aa126a442f9051888393706b11e5cc121f90523c40627d122cb0a796800c17c19a6f1708b01d81c04a49d76b6943e6501f9926ea224a4a993fe684071a31c226dcba94008265cb292174a3c671033a88316487f26642001a100ee6183b18822a2049518a0f8d488a12b11a6c4290a9,
0xbc64e645dc30414600c9b508214816c0401435e110d602800eb805398e146574b780a6724e0b882b642500348341280853cb353389bc7706d3340dd3d07e3300e0cb03633e09d53a2e69aec44788c652ec04889a11a21c4b8bb6ce5c1ad9086866459b9410300000bbb90240040a831004049b8bb300a15dc5af94cac7c6c854,
0x804210b8045a000007cdc187c6da905be98a524db8c08986104804c97a550190d10594fac8c4d14a1e206d5501d3f2d794ab2742200c00292210b80019090868403bb6e6106283e3804dc6a84992486006c0d22b1529001f0003bce20e38316fa20d6482835afd0519430006adc026e02c5b40c16a0461946986116c18c3437b,
0xa7d084e2de4aa80bae115e95b05e7841620e186840131085c0000ef36d6faa484cb0a0e061c0b9840de624041820d42050e8794ea1fd2a07b5b6038010120020444c1f61d405418b860d67e00db717663c191b8b5f29f0321a101caa49019407e649ba889292a64ffb804dc6a84992486006c0d22b152aac361a31c226dcba94,
0xb975561b1b7843528010842e0526170c5a4d106b24bf00d0ea73cf916a7043043ea7051aa69250614c01608385e6d8f15bc2fc2a06716310417c054e481e1a8124ee0b9708af4be3710e6115419023280fcc93751125254c9ff7009b8d50932490c00d81a4562a52003e116800001de71071c18b7d6160040a831027099b8bb3,
0xb697cee01371aa1261845b0631a4194699867a600104af2706198951252ce655be1093403c5bd00f02a5fcc43087a661c0b97e01a624040755042050e87f4a8aac362940087d8750002fadf0c51093f203c09ac95e4038010120020444c015062e1835b717663c1918760d2e2d7ca7c0c8605841a101caa49009961468c7089b,
0xa92550681bd00f02a5fd8e83832c0d8cc83711a9dc48ba511e9a00c00002e2157dbae5c23657c8ed5be25575aa95b6360030143369bc0488233a085b59f433e09c3522812ecd0b902b2e0028b70182d8058b50232d00182f8335da779378b85b26cd729a14580ec3483412acb4010120380953ca1c51c0b40285724ebb43f017,
0xaea12ac08722de1dac705eaf81b2c11d7ae075cc7858afa10a058000192e0d99d8b4c0cad60a12ed2fcd186dadb1b05cd140060281acb3009104c44db27b2b2dac400800106218428523e1d50a8a1310e01371aa126421700f06469f03206116c18c690651a6a6ca6800412d7d793834c2198952586a6bf9211252ce655be18a,
0x813592194698631a41845b00e004dede3011130e18359f80363c191a7c0c8684072a924062d268831bc68c7089b72ea50021085c000104b5f5e4e0d30866254db52c3535fc908929672fa655be2926dc2618401200702c028575f895d6c2336d2cbc343682dc06093a882d80580e1742d408d161d62d001937a670be465870a8,
0xb3b6a659d53326694a407796e2d218807b2102801c6d809104d1ca136b100001afb836a6df1ac08163a360030145b4aa4048825d4255b59f45bc3b4352285f0364b932f5c0eb8b70185f4214b601602c001b42ed2d408c0c99124c094b4006684ec00e83b0be0cd9408645a29937a3166832d769305081183a00d2fec740a001,
0x910674239c10c15ea29d9e08b6c01c8339ad3e890c75a6b4ee67cf916a256234d88521523c51a8fd494185300584b2a342493220e179b63c56f0bf0a819c58c4105f0153920786a0493b82e5c22bd116800001de71071c18b2602c5a81196d03018505065352ccc593571a2cf8653621fec886d3466240200a0075bc001321c7,
0x99e14adf8b12a80ba680b4098610414622ab0d883861b6f086a500221004c421702930b862d268831bcdf585b804dc6501f9aa126649ba97c6e2599b5924860224a487308a1741d01b03490d312ff4b8a64ffa832049b4d7a2b1520cdb6352228c2ce4a4007c4ed31a6563e3642a1e1058821220ff5d6d78f18bd32abcc6bb17,
0x82b1dc1b590a3700a15c93aed1da5dc348344f41f83f0176d2f9d3cb3552217cc4808102c74c33d32fc035a58dc0ea32d938b36b2195b292666a219a08e669aec594bb06ce249a18896b43c19b105690419920e5018024058ae0d623d6e0c92e609177281028004fc82902c00009c261e203153a2e3383dc0c8ab4fa1084b8c5,
0x814002a4832013772aa490016000dc5d98992d00645db8b79c6846289645ca983f27b0da9f5918ef0823c43586b3e8e1c4c37b12e0013235f706db4833536d6a4084b6e0227fc010113b803d908630d09cc8ba300642902d96800c6bc221ac05017c198a731c28caea6f170ce49c32c29e8b01d96f0140080901c04a7d880971,
0xb43112d9c4927c0c8cd90635a39aa4c2e287256c886d346624a74630831bc1dd5b808028234feb7d06201c6c1963aa05000ada4ac660aa013772bb940aa92406689a016000dc5d98992d06707b819176e2de71a118a678d72455440d5400006bebc99db834acdb52c1066a696992b496ee07884b6e01e25d358de6fa0c44105c,
0xab741c30d080264fac8c7881b3f21454d94d0009919db6d4b0419212444b4c95a481e100a408480f54c3bd3837c0c1095c0143140180511c04de99d36b7345c70c2f95e0ba64938a9250a47d998b2506dd9ab8d10c22d83a8cb64e2cc398aa696371bdbc666a219a08e66b2195b29266c46a99f18570c1ad94bb069aec478323,
0xb322bc17933a6e3ac8b4ba01d29ecb49c002024c851b8050ae1f80bb697ce619e997e01a5f1b8a8523e284c40731541d465b27166e00a1b382ba6a944b590cacd4433411cc288e034d762ca5d822e386d9c49343112a74630160002361181975ad687833620a0500089824004e132a80c8624042930b862d26a8725620c6f077,
0x82c54e8b94d94d116800001de38edb52c1066a696992b49120dac4701e100a4084b6e12c3bd85a6e354d81c0af9142fa4ca03f6687bcc9375104170448be524191890563420395492002c0004cbc9032471c22bd2b60bcf082c3463844db9752801045a00000779c190664a4244b3874f8e2d840da6463280401467e2c803a9e,
0xa87256a3c670820b8265cb0180001dd7907f4a8a4a1301777204800815062dc5d9b8b610a148f87539edf0302715241845b27d646dede30f1036e18209f90a27d8a433a11c90d3103362291551035500aac361a31c226dcba9400840cea20c2ce83861a1004c038010113fee08608be02ad78f18bd32a7240f26563e3642a1e1,
0x8003bce20e3b53100424300da6463280401467e2c803a9e6645782f2674dc7591697403a53d969386425004a0213389bc010123340dc5098800a15ccc03870050d9c15d354a25b4a1f32c0d8511c03280fd171c364e2ccc3076324dd54e8c6682340c411533e09c4491a652ec0468876687bcc507c342039ad9086866459b941,
0x88b690f89aa0e76c01c8489355429304791653e7140fa2324e120d685b14a0c91889048c14cd784414e2051998b362148548f146a3f5250614c01614885f20a97db538d6ec8f41b01c28219c1c8c24922212f06209c080ab31c58c4106a0493b82e4ac8502860e49f01306aa009e02a066c449d361062c99c10c117c054e481e,
0xb8457a22d000003bce20e3b5343e1f04105c3161dd492e042200c001062107fc358f0052e1de31f8048de8fa17211e1a8368ef6169e83f2a745c25d3580e004044ffb6f0869958f8d90a87841635e3c62f4caaf31aece8472576dc11d0a25951a124991070bcdb1e2b785f8540ce38457a96d5f84b582551693247cacc07f33c,
0xb8d462241bb23d48c14c1b01c28219cd7844072308538814922211998b4bc1892dabf09c08025ac12acc70aa2d227c04d22aa22780a81aa80066c44ac8502860e5c10c1362148548f146a3f5250614c01609d361062c99b78435561b0d18e1136e5d4a0042107fc8385e6d8f15bc2fc2a06716310417c054e481e1a8124ee0b9,
0x9a0716180a18a2380e057ca2e3866501fa9d18c649ba88d2762245f37f114c482b0160000648e38a766dc0188140029c54901343a1845b00e004dede3011130e18359f80363c191a872569f0320775ea684072a9240600580996146084ca930b8610388830f86183b37c10062c951881282003001f44649c241ad0b62941936a,
0x86b2cc9ecaca872561dd7a9801606084c9840e26183b188128000ef1c76da4ec84b6e27ccbc40a9201e0792d0f14befa59a3ef140d81199643569b8539be702be4ca03f324dd4448be6241580b000032471c22bd70430411973256234d88521523c51a8fd4941845f015392079300581a8124ee0b9116800001de38e4244b387,
0x83c6684e5889b65da5f81902a6447297f9815b63609e81348aa880301406a300048826eee35b58806fa0c5b8bb371618138a92342038328d30c6348308b61321740a0016f6f1954842026875c306b4f8030fc01b5e635d8b910674239c10c117c054e481e4c01606a0493b82e55586c3463844db975280104bb915200b8b9a28,
0x8003bccedc1af467adb508b2f102a493e26b02400e058050aebf12bad8466da5978686d05b80c16c02c5a81196800c49c241666d66b55d85d222288e030e150ba84aa2e386c08722de1daa746331c17abe06c88d10ec11d7ae075ccdc44b1e162be842b804dc058001aa6c0064c885f0662844e3427609bcb4a2d1acca043242,
0x96800ce01371aa6c017c198a11389bcb4a2d1ac9081e0320544f40983509618582a452ae18c690651a6599b585d2220013093b2124f8c4a922e43c55437a5d6c3c9325b5ea2259b105684ec1920e5650218060096684e4058ae6447296e0c900c051772810122080b0006d62000cbad6fac280a00113048009c26550191070c3,
0x97e16e60058182132610389860ec6204a1f8036dede3371766e2c301a101c2642eaa908468c7089b72ea50023860d63c191a7c4d68401333c116bd4538d40927705cb82182ce8470be02a7240f097722a40170003bc71db693b480425b713e65e2054900f61004801c0b00a15d7e2575b08cdb4b2f0d0da0b70182d8058b5023,
0xb6245485d36b730ba445870a85d4255810e45bc3b58e0bd532df17c0d9608ebc448be5c0eb98f0b16241597d08502c0000c991684ec1940866684e5889b65da5f9911ca5fe6056d8d800c050048826d6201be83102800409a1d5e635d8b9104c01612bb6e08e850a819c58c4115586c2e68a0359664f656541b760e6914be11e,
0x8775e41fd2a07b5b65f8068120025f1b88150621d4e787341eaac36294008000f987c2127dc079886e0df53580202226007b0870c1ac783234f89ad4985c1061f0c592a674239c10c117c054e481e5ea29d9e08b1a8124ee0b9420098841ff000778e3b6d20c4ed2036e27ccbc40a5f4be07dff25b5ea49d77b093004954381a,
0xb71766e2de720e186840131f61d47e00da93122aa42118b49a20c4227c018001af9f35e4e0d9eb610cc1f084b2f1e203c300620c86204bb0820cd24d500c012d8c6880b6c6d58c9293122aa42127c018001b08f101ed282eac96e21cdb517d592aac36294008000849f931403dbe0135ea1bcc106a30a1c0c006930e05c3ca75,
0xa09310679be0156381d1c081b616395929850180259f8b20168f19915e0bc018b336b0bab24b48232d6058b68182de028b8b3430cf4cbf00d2f8dc4398aa6963703a8cb64e2cdac8656ca4999a886682399a6bb1652ec1b3892686225ad1cd66c831a30bf644b840401400e3616d2565dca040b000032eac0a001026bd5bea6b,
0x89b72ea50021033a8830b3a910be4146220e186840130003bc824e3b6d276425b713e65e20078a680706581b19906e2353b89174a23d3401800005c58b1f75ec145e99b4dec44ef99d042bf4da89565a0080928e05a0142b87e02eda5f39867a66501f97e01a649ba97c6e2224a487308aa6524a831aac24c022a03422d00000,
0x8d20c22d8070023169344c85d1da665bdbc602226041884552108778513ec3a9c306b4f8030fc01b4cac7c6c85449ac6c608cd4c63a0298f22b60bcf082c1ae37daf1e317a654f916a5e635d8b9107043059e08b6c01c8339ad4ee67c3ea7051aa689588d362148548f146a3f52506117c054e481e4c01606a0493b82e4d18e1,
0x8944e41c9b8aa41f65f406a8f19c5fdf387f572da17692604a4921801b616e01371aa6c01d4230a11380741db1d1c8a14cea2d1acc0c54242078c3d56832054bfcc093d0260180a0351809e4798140020244137771a1a5c40135eadacfa17211edf53586a0dadc5d9a7a0fce2c3019f04ea9d17097610624041a101c19469863,
0xadc1929e83f2ee502a9d1719c1ee0580009718a6785281975a680b40140022609001384caa0322930b820c6f2910be4146220e186840131083fe1ac478004c871dafaf467ad843336d20ccbc4027c2e403dbe30817ed1c7f808028d8c688076bed58c90004c8d7d4800f54c3bda505d4ee0000b8b1032ea18fbaf60a2f588912,
0x9c7212259c3b8b622058b50232da060b40060c6580329a60c28282f95e6ae345998b26c43fd9f0ca68c2fd912e101005003ade2ccdac2ea772de028b882b0d20d13cb3530cf4cbf00d2f8dc4398aa6963703a8cb64e2cdac8656ca4999a886682399a6bb1652ec1b3892686225ad0f066c415a4106648394060090162b87706d,
0xa40212db9230804f803dbe8961dee1d89266098904ab3dd4b8861199644627dc53ae414a72dae95f004048029bc042ffda811361260011973256234d88521523c51a8fd4941845f015392079300581a8124ee0b9000778e3a464e49d145288540a79a201b0c0038d0060132f25c22bd2b60bcf082c3463844db97528010001de,
0xa753149cd0d8651a618c6937b78c5642826563e3642a1e1058d78f18bd32a3a4cb9f22d4d803907d4e0a354d0232e64ac469b10a42a478a351fa92830a600b095db7047428540ce2c62082f80a9c903c350249dc172aac361a31c226dcba94008a442f90518883861a1004ca0dbb07341ea9d171f629022d000003bc3f8e3b6d,
0xa6e4d885c0e02535424da6bb1456d889243024ebb5b3970036181a2907642501b48af128084ce26f3340dccc03832c0d8ca03f53e9c54cb7c324dd550a4833e09c4788c1124684889a11a21cd080e6fe2adad90866e50544a6a5165e04cb960300003ca750f6b6d4942602eee44124d024004c500802a0c4c426b6e2ecdc5b11,
0xb81706250d030a614a4dcb0003bcdb5be8995342adbf13b0300004603602eee4cb838024004cc83702a0c4cda6f6e2eccce821716be4cf82711e230489933280fcc937511246845a00000e0c84b7d12ce044a35a3409c01004f1ce559eeb557c48ccb234947629cc73591bace49c3641b80080934a4ee0142b85c6e6cb0a7b80,
0xaa745c9958f8d90a87841638218219cd6a7733e928308be02a7240f2600b0350249dc172a442f90518883861a1004c1ac479a101c2654d1a31c226dcba94008000ef0fe38edb49da40212db92313e1009f0b900f6fa259382f9714eccca03f6e00c4c9375028004448be026ee58905602c0000c9086b49c045a00000425be896,
0xb7c1bc050008820b804ddca920c8058002a9240064a0b71766264b4336418e2de71a118a420ff800706db48327c64625ce501400e728048da000ced97b22622c284a84c54a40dc026e4f00d0d53600d00ac5089c2e0029168d62dcb792103c2ccdac1902a0bad7c9e81300c0501a8c0012209bbb8d6d6105c3b121dc1b53d07e,
0x89b72ea50021083fe000ef0fe38edb4832464f825939274038e05bea704e0df18426563e3642a1e1058d78f18bd32abd453b3c116d803906735a9dccfa4a0c29802c0d40927705c9730487e414897394c8988b3a11c9f5918f14d02052f9083fe821223821822f80a9c903c000ef0fe38edb48313b480db92313e65e03d89031,
0xc3024ebb40d8606d22bda29075129a9bf8ab6b6421459780f29180c0000f6858c109902eee54fa713081c409001542920479fe30c1d80a8311228b4cc154310455b8bb33344d0c507c716f20ce3aa1041704a30a524190d080e5524804ca9a7043049588d362148548f146a3f52506117c054e481e4c01606a0493b82e4d18e1,
0x9f90523c5342910be2052fb2e8524fc0e1410ce91d1283937a0dcd4105188d4d0faab0d883861b6f086a500221004c420ffa416d24e9b083164c41c2f36c78ade17e1503383a4cbac6208e0860b3a11c350249f22d42ed120be02a7705c9c4424e115e9430727240f26563e3642a1e1058821220ff5d6000ef38838ec2012924,
0xb5f0c8cd19334a30ec8d0f80d2fef4cbe37130e05c39b9d0fe7700a001027098c4808526170c5a4d106379bea707009b8d53600ea1185089c03a0ed4299d45a3592103c0640a89e81306a301bbb8d4ea62939a1b6d6104328d30c6349c38986f625c0800201ec48fb1481dc1b53d07e54e8b84b9ca644c443588f2e60913eb23,
0xb8457a000ef38812cdf13e13e38a9105fb471fe0200a3631a201d293562c01880b16a0465b40c16800c5bc051666d619cdc86141417caf05d4eeccc5900e004044ee33e1947d8a41710563b8368690681f80ba7a0fc9e59a989010a442f881272aac362940084146220e186840132a745c1ac478004c84244b18a02a5c8ce9c5,
0x87267822d7a8a71a8124ee1f90ca1ec699d34ea4392f88870446daf2386745bd2404e1780c132b1f1b2150f082c2821d15586c528010828c454e8b8c5a4d0d623cb98243f20a47880c3383dccf0a53405a16e0c95dca040b000032eb40a001027099070c3420098841ff13048154064526170418de20e179b63c56f0cb8e3b08,
0x9666d6d887f9f6290175501710563b836a4007c1a41a07e02e9e83f0306c29e59a989010a442f93b0542058e93d026d186db528520d4c78333c00180a32f6220246d32343e619e997e01a5f1b8873154d2c6e075196c9c59b590cad949333510cd047334d762ca5d8367124d0c44b5a1e0cd882b4820cc907280c01202c57360,
0x91d2860e4e481e6de10d6e0c95dca040b000032eb5080262107fc8385e6d8f15bc32e38ec21c22bd1d705d9fc18000779c42a65182640a93e6bee0c31126644191480ef01e5c03325f0465a00306159417d4f0004c8a99480ef01e5a8b380743e060b60162de028b50230ce834b40066ae34431a520c2b282fa9e01c008089dc,
0x8966f89f09f3220c8620c3a6804a0741d9248608b45c01b0349b819a2b1521780324007c5a4118306c21845b13b054dede313d026e182083531e0ccf036a104cbd7080802801d0f9666d61753bb4b1b8d949334d762d9c4935a1e0d208300c01202c5716b02cd80392f514e5b40c0d434e5bc052772129958f8d90a87841603b,
0x9982a86689a19c1ee678529a02d0260902a80c8a4c2e0831bcd78f18bd57c7240f38237e18c3427321a07d119270906b5fe8a50648c4482461482e91f9c54887d8a40ee0da9e83f2910be2044a10518883861a1004c420ff9070bcdb1e2b7865c71d8438457aa9d1726563e3642a1e10581ac479730487e4148f1018000ef388,
0x9de48aa89880bd5d83641a8c063a3917c8ed4e2a49bbb8d6062a16f8950c2fe9b5b2a61e5b57593e2dc8ac3325f2fc2dcb882b01c008c00b00d20d0089dc6d2ae4c10994f2cd43f0173081c5b78435561b14a00450e4ac3bab751a4283e994202bb1703ae5f4215823af63c2c40b000032eb40a0010270994e8c611a7f4cb1d5,
0xbb1652ec1b3892686225ad0f066c415a43e2648f95b007267822daa0e76603f86a04909c080ee1752ad068d53f12b2140a90100924c8a836508e5140b000032eb5080262107fc8385e6d8f15bc32e38ec21c22bd000779c409902a91cbf25f5821295f954426968e19567a88bce01ab78228ca1b810ae01009003816bf0efad8,
0x90b1228b4479fe330550cd1343383dccf0a53405a1c11bf09a1d52e9580c61a13990d24e120d6bfd14a0c91889030cf4cbf25f48c2905d23f38a9100a001027099070c3420098841ff13048154064526170418de20e179b63c56f0cb8e3b08708af4001de710259be27c27cc88322706e25f4068731541d465b590cacd44334d,
0xbd448c2905d23f000718a99c42ac9a01da2d1ac07012a420784921803205406c0d13a6c28ae070318263b0798691f24f4099711c00d4601f7044dddc68ef00e9e07db6b1009ecaca8f19c2000407f2666213424d636304669c903c98c740531e456c179e105835c6f9033a8830b398b49a7e4148f10180580001975aa9539095,
0x9e31748fc5eabe38a910ac85039207932b1f1b2150f082c2a4040249322a0d94239456de10d5586c528010828c454e8b8c5a4d0d623cb98243f20a47880c02c0000cbad02800409c2641c30d080262107fcce0f733c294d016813048154064526170418de20e179b63c56f0cb8e3b08708af4001de710259be27c27cb2a0d1aa,
0x96f654e1820b3e1947d8a40ee0da1f80ba7a0fc624042910bed2c6e081272c9c59b6a104d949333510cd0473008028d35d8b2976001e09367124d0c44b224e0d687833620a1943db487c4c91f2a7525cd803933c116d5073b301fc978310d4092138101dc2ea559341840e2619e997e4be18c3427321ae08dfb3b8209185235e,
0x8a50d623cd01682e60900a001130480fc829027099540641e2030ac8504cac7c6c8543c20b0a08742a4040249322a0d94239456de10c828c441c30d080262107fd53a2e526170418de20e179b63c56f0cb8e3b08708af4001de710259be27c4880182f95e2ccdacb48236662c82ea772d6058308b601c008b68186f6f18089dc,
0x8811000013210454cdf07737a6d697db585d07459c0326d1e817c199690468a80d26f1705ac0b06116c06a1822c1385b40c37b78c494498a06c05bd953860826ae0d0ee0da55c1027a0fc610388650f613c312910be619e98630d09d48725f1102044017e4be9cc86a4809cda9c72460a62f018036038710e093e5946707b99e,
0x8401440a0aa83d35aff42687514a0c92ea2f4626c0001c62a6558d5a9f5d60000b856032e79898be00005444aca27a9703aa300641301e8a47fa550201ac05012c3d0a309e96d0d22f296000e31532ac6ad4eabe6c20c41f13b054904548330788a80d2431ac06a1822c138494498a06c00009e1aa4e01f93d86d52217c359f4,
0x8743280fcc9375112b2845a00000718a9a0d6f86780ab6a310559890d64840f11603b0640a80e025274d84924300620f80d81a482409158d5504114393712fa0343a8cb66a21994bb06862259b1406404c40201267057401c0b1440a0938483549c16c15b5dca057e1ed624158000152782540b97e358bf0aaa5a0f48b82784a,
0xa2f2aa9683d04a0805541e84d0ea9749eb5c3968c0190a47fa6b17e2fc3dab60ad97f7a6c482b2ee50261c0b8160001fc16819750a3d968940426713799a06e6601c08f22ca7d7599606c2347d29d57c6a9381291584f4099af0880d46009126a29c40b7771aa84cf2332fae088da4809c2f0181c44d06c44b13f0380ddc7141,
0xb75112b280a001026bd407002022261c306b6de10cfc01b1e0c8cc5a4d106378841ff20e179b63c56f0cb8e3b08708af445a00000779c42a66f89f4cf08064c2a52003e454068183610350c09d82a24a0941983c03a0ed2199d45a299420460e8034be3710e62a9ac86569aec5b38926b441da21f000804801c0b24e28c0f8c8,
0x9566245b8e11705205c84786a0da9e83f189010a442f9590a054808049264541b284728a830b3a601c492cfd8bf32c8d58c0a93ec6c44b3600e4350d3a772123acbb1f43587d8750671360ec8e9430727240f28d2141f4ca1015d84fc0e03771cdad2fb7b78c3bc2890518883861a1004c9958f8d90a8784161410e86501f992,
0x82a0380949d3612490c01883e036069209af4563d00013c24c9b5762fc2fef4c0b00030e1c40cba830ac884a0213389bccd0373300e0cb03611a3e94e94b45c13c51028700f04d527027a04cd6bfd06a3004791614a0c9bbb8d53e715188907046fd230a41748fce28301224d45e84e690f8950a4c492221aa0e74bc18827020,
0x84e11e4585e03053ebace2268000718a99ab32e668ab32b1cac94c280c012cfc5900b478cc8af05e00cc9c59b411ccca5d8169046d0c4496b02ccd8a016d030c809896f6d00100906906800e05a79206bf0f6ad82b6a90262ee502c482b000212a4878aa801e1803106402a9859e98924cce4b381712abf06b2420788b01d832,
0xaec32c0d8468fa53a52d9c15d45c13c5102824e1210616741c30d080263280fcc9375112b2845a00000560e3153212a4878aa801e1803106433c05530b3d3126ac9e1ac6567154f11648c290470381748fccc83738a0c04893517a13950a4c4922212f06209c080ab32b000560e315335665ccd2eb26a2401baa133c6601c248,
0x8c83389bd17955334bad2d07a32c0d82504011a3e8aa83d53aaf8ab82009e1892f8884901385e0303888fc268751762912e93d48e240948ac4600c8d7972148ff4d632b3280fcc9375112b2845a00000560e3153212a4878aa801e1803106433c05530b3d3126ac9e2fc00005d7e0197502501099c4de669759666d61741d26d,
0x81533c46c181c447e2f48d8bb37e000e33825f8e35c111b6ec3005e03006804ce2355278bf09f81c06ee38a0874000560e3153212a4878aa801e1803106433c05530b3d6d4624d5b2b8604941281b0340741da2b8368b45c26e066178031690465ac0b16d0305bdb41666d61a41a05d0749e481a6d5d8a90261271462501081f,
0xaf91325a0d08a52a4040249322a0d94239456de10d5586c5280110616741c30d080262107fc8385e6d8f15bc32e708af553a2e0ca1ed3a90e2ae080278622b21413005867822c6a0493b87e4699d34be221c03c13549c09e81306a301bbb8d704bf09f81c06ee38a087438ec20ca03f324dd444aca116800001de71025924b6a,
0x9c64b054c84b3b0c85598c33d35604c4aa6e2d220d421701de8b18943024a0940d81a03a0ed15c1b45a2e00015838c6ac9326f5349113e8426faa695405d6d8f15bc32e38ec21c22bd000779c40961326fd958631a41845b00e004dede30114fae18359f8036201930f0646a4c2e1886249f1220831bcdf418b71766aa49038b,
0x84c07ac907296a0465502000c0121845004b0f402c71a7124296caab004b2c087222e09ec4092b1c46a2881430475e6b5feb1e3dc294e5b133dacf86535d2bebf4dab22622d4089b09300cb8f001a8600c93112504a908eb01d076ca5d834332249dba34520ed6c840020240142bb6915edfc5581800005ddcb80782a6ca6800,
0x849264541b284728a5642837f156060000177720480081523667c139a101c264df9a31c226dcba94008920271083fe41c2f36c78ade19738457a4f409835180dddc6b825f84fc0e03771c5043a1c761022d000003bce204b0bd6d49f19816d0cc029870a82dc060070022d8058089ba0c61a1938b34e6761a08d04b81d59a1ef,
0xa8d20a311070c342009953a2e5524819d16f0ca1ed3a90e63260d9e08b1a8124ee1f91a674c509886425019b9410d20d13c9035481300101200a15dc03c12d00182f8334dea68b336b0ba0e936aec24edd1a29076d22bc4a0213389bccd2eb32c0d8ca03f324dd44491a6b6420468fa53aaf8ab82009e1892f8883549c0a9010,
0xb8812c2f5b52be5329c05025a0f41801184a0805ac0b15507a18c3404d0ea9cc8ba5d27a5b40c2300645bc050a47fa19e159ac0509001f0a32ba0c1b0b392704ec1532c29e0cc1e01c2e890c6b22c6243b836a7a0fc5c41586b11ea442fa8523e5cc120816ba1d4e78820b87e414b7c488a48320f10189958f8d90a878416259,
0x9ff20e179b63c56f0cb8e3b08708af445a00000779c40966d63c48d8083109ac40a1d0fa94dbe2f501c008fa1ac022260fb0ea316935c306b3f006c418841e0c8d3e3306e2bb80900102a46db78435561b0cf8273420384c9bf3463844db97528010841ff20e179b63c56f0cb8e3b08708af4f92261d2e2d3a90e490138001de,
0xb8a766649bab700622256538457ae097e08b400000ef1c612c681beb8702a8997cb807d46501fb8a766649bab700622256501400204d0e8800bea403f27b0da1acfa37c4be0380137b78c0444c0ef0a2e18359f80369958f8d90a87841636f086aac3610518883861a1004ce097e2a745c6840709937e68c7089b72ea5002108,
0x8136c83709e2ec6949dd3603a0b8dacb380627e0702f83306e14d37a9a48f068ac8504cac7c6c8543c20b0a08742a4040249322a0d942394552217c4092a3141f0828c441c30d0802669aec5b39700300000bbb92107fc8385e6d8f15bc32e38ec21c22bd000779c42a66be559b08831de03c099262d06ad892f9700fa8ca03f,
0xa1004ca9d172a924067c139a101c264df9a31c226dcba94008420ff9070bcdb1e2b7865c71d8438457a22d000003bce204b0bd624dac2e83a2ce019368f40be0cd1501a4de2e00d43045827092893140d80d5b12000e215335f2acd84418ef01e04cef1262d0cc01e954080134e604b0f4d55f125b2aed251da44096d646e834,
0x8b601c009bdbc6022261c30413ec5207706d4f41f8c207152217cc30762fc0344092a310454be3713141f03a9cf0e683c4105c0d623dbe244524190b98244fac8cfc8291e246db52be6c01c86a0493b87e4ab8201224d43287b1a674c278625426793a90e4be221af238490138ac8504cac7c6c8543c20b1b784320a311070c3,
0x96a046da9c6861406dd8602440965cc121f90a2001c29096dce0c3106433a3bcbf9852d20d54d360142270d5a9a45a2e00015838c49937abe6605a41196b02c49dba16d030da457b4520e5bd7d0940426713799a06e6601c19606c6501f9926ea23c4608923423443b7f156d6c84337282060000177720480081544c18c69061,
0xb7c488d2c6e3651bad611db487c4d507384e040564283600e4350249dc2ea559341c50602f589152020124991506ca11ca2b4d762d9cb801800005ddc9083fe610389860ec6208a98a0f82082e2920c89f5918f10367e428aa9240264df9070bcdb1e2b7865c71d8438457a22d000003bce204b0131de03d950182d8058b7b2a,
0x8684e64343287b4ea4b82f8334deaf89384835aff452832462241909406d22bdbf8ab52211d3d0072e20acb98240d20d13c9035481304a0213389bccd0373300e0cb0363280fcc9375112469ad90811a21d9b94111e4594f9c548c2905d23f1224d550a4c4bc188cf827342038d18e1136e5d4a0042fc034be3710e683c3a9cf,
0x9c7610e115e88b400000ef38812c04c77a9a46ac11d7b1d1c8c78f7303150c4cf6b0f2dabf4da866014c24c016e03006a1816c02c4941296a046074a7861140cb49c271242008093382ba8b8278050ae288143807826a93813d0260d54d16800c599b585d4ee9958f8d90a87841636f086e097e2a745cd78f19c903c4fce0863,
0xbfd14a0c91889069aec5b39700d20d13c9035481304a0213389bccd0373300e0cb0363280fcc9375112469ad90811a21d9b9410300000bbb911e4594f9c548c2905d23f1224d550a4c4bc188270202ac9a0e283017ac48a90100924c8a836508e514ac85033e09cd080e1326fcd18e1136e5d4a0042107fc8385e6d8f15bc32e,
0x9f62027d0cc0006da425b72a83e6985928136e01a0760ee2deca81196b02c5a00316d030599b596f014174c90671361845b357274dec4b81000403d9534b1b8d946eb584762082e2920c89f5919710563c40d9730487e428b6f086aa4900630d09cc86b487c4d5073b600e4350249dc2ea1943da7525c17c19a6f57c49c241ad,
0xb6c78ae115e9f22d423c8b29f38a918520ba47e9802c3247cacc07f33c116350249dc2ea1943da7525c2449aaa14989783104e040559341c50602f589152020124991506ca11ca2b7865c71d841590a022d000003bce204b013330bd5bea6b01c008c5a4d312da03ebe4022260418845262459f18570c1ad3e00c1e00a4fc022,
0x87e3e890d3d86d1d6efc3588f592f00b9a902da060b89c22deca877a9a1da5dc348344f240d5204c128084ce26f3340dccc03832c0d8ca03f324dd44491a11a21dad90866e5040c00002eee5b8aee4cac7c6c8543c20b1b78435561b0828c441c30d0802654e8b95492033e09cd080e1326fcd18e1136e5d4a0042107fc8385e,
0x92033e09cd080e1326fcd18e1136e5d4a0042107fc8385e6d8f15c22bd27e704318684e6435230a41748fd3005867822c6a0493b85d43287b4ea4b92f06209c080ab26838a0c05eb122a4040249322a0d94239456f0cb8e3b082b21400a001026660001de71025840a43130e18358100043c01480f43a7e0110800be7d880a90,
0xa00000779c409644c899be32670c1ad3e00c54e8b8cf8273420384c9bf3463844db97528010841ff20e179b63c56f0cb8e3b08708af40a00102666040a43000779c40961e246d3813d0266ad958351801845b00e004dddc6b7b78c0453eb6b236e18359f80363c191a7c0c8a4c2e0830f862c95188128dbc21aab0d8e097e2a9,
0x8942d8e057c819238e29d9b58476dc0188820b8df1222920c89f5918f12366501f9926ea2256501400204ccc3487c4d80393541ce3502484e040770ba9564d0714180bd624684072a9240264df9590a054808049264541b284728a830b3a0e186840131a31c226dcba94008420ff9070bcdb1e2b7865ce115eb825f871d8408b,
0x8630d0294190320549cc86a311204e9b0a461480c48a3271662e91fb53176d04681c5060d78f1b343de1943d8bd09cc91f2a7525c924443301fc97831329760d0cc8806028024411aa4e04f409835180dddc6b825f84fc0e03771cdacb0b7f156060000177725043a000390718848972e020c098ed67a13c8dbee356f040b000,
0xa7212a42ccf1ae5524804c968342314778074f620d5306e12c898001de7103c0df9e065ec441939f6745bc0032268cda89f0bd330008088ee01e255991b95d64f83300a2dc060b60162d408d6f0ed2d00197c1242ccdad703ae0c29402e83a5f45fd1704f4dabb177a560be0cc5102824e1216d9dd4de5a4d6bfd5ce6892103c,
0x8ec1e6060002781f605ddca8f19c0480087f2660541898822adf06f18a0f81a47c8820b85c470323394a48321f70449f5919f90525642824d636304669c903c98c740531e456c179e105835c6f9410e854808049264541b284728a40cea20c2ce83861a1004c420ff9070bcdb1e2b7865ce115eb71766e2de73825f871d842a5,
0x8160e61140d81a2d408d419024562a4b40064800f8b336b060d842e83a2760a936aec00025c788600c4190331266f81781913c394d849d82a062724199a2614aa9731dd27a04c0301406a300048826eee340038327cb6d7fb6a23622d9e91b1a8124270203b85d4ab26838a0c05e99827e0701bb8e6d6585a39cd6fe2adad908,
0x98901062d268831089f0060f037e420ff9070bcdb1e2b7865c71d8438457a20417291722259130003bce20e22440465a00316b02c599b596d0301741d16f0149b47a1716688a80d1867a606a1817e7e24944980012e3c4300620c8199be05e35490c0687508c5fde9a8514c61d9a22c0765c00501c04a5b80c17c6e24921816c,
0x8d62ccdad2103c0ba0e8191ca4dabb09eb5535490c2f8336fa9ad37abe0fac34938486c46a8d6bfd690f89b007214a0c9aa0e71a81251889009c080ee17548c290ab2681748fcac8502a4040249322a0d94239456e2ecdc5bce704bf007002022260308b60c6348328d30ce26dbdbc670c1adb78433e4790fa1ac3ec3a8fc01b,
0xa6b02a0c55586c528010f91e43e86b0001096e07dc079886fa7286aa8208a8a80d0726e206a1817d01a4941287508c0741da8533a8b46b2420780c8e517f7a60004b8f10c0188320662786189305e6f8a680697c6e25fde987308a61d9a2831aa5c00522a0345b80c01a8605b00b12504a5a81187508c0741d96800ca14cea2d,
0x9e105835c6f92b11a6c44b1033a8830b3a0e186840132a54e42548599e35c3b4cc86116c18c690651a619c4db7b78cdf4e518901062d268831089f00608105ca45c880e0040444c3860d6dbc219f61d47e00d8f037edc5d9b8b79c259133825f8420ff9070bcdb1e2b7865c71d8438457a000ef388278178c33124a60480087c,
0x92b11a6c44b06116c18c690651a619c4db7b78cdf4e518901062d268831089f00608105ca45c880e0040444c3860d6dbc219f61d47e00d8f037edc5d9b8b79c259133825f8420ff9070bcdb1e2b7865c71d8438457a000ef388278179930f30d29793c0fb6d0bb5478ce24ca683fa4749ac6c608cd392079318e80a63c8ad82f,
0x96741c30d0802654a9c84a90b33c6b9bdbc61da665be9ca312020c5a4d1062113e00c1020b948b9101c0080889870c1adb78433ec3a8fc01b1e06fdb8bb3716f384b226704bf0841ff20e179b63c56f0cb8e3b08708af4001de710da58936b2ce0182e83a2d208d36aec2d605893aed2da061b4ab92de0283f0172e2cd0c3312,
0x802316935bdbc6022260418843ec3a9c306b4f8030fc01b1e06fdb8bb31020b9c5bce522e444b226704bf1b78432107fc8385e2a4040a83656d8f142493208e5149588d6f0cb8d88962821d0e3b082b2141c22bd000779c42b91f6a3c672791e61fd5c8694bc9358d8c119a7240f2631d014c7915b05e784160d71be40cea20c,
0x93d3560651339f27e0705e03006ee38e23552821d019a400004f4d5b2268cda8e31bf27a9703aa300641301e8a47fa550201ac05012c3d0a309e96caba2f15a910258340264fc0e0370a691e0d13c64c6a92185f0669bd5f1275dada58937d39455c1004f0c497c4424809c2f0181c448862404067136194698631a41845b00e,
0x8d20ca34c3389b1020b948b91210c9d4a01d5565284d8593461e0d08c5000721be37a12e0449e8f1610f4cbf00d30e05cbe3710fe7703aafb0e6e74843275280740037c554044fb98802a910339408520e4deb2f622d4c5db82182ce84735e3c62f80a8bd32a718dfb6b2c2d1ce6b23418dfc55b5b210cdca0943072000e4097,
0x8003bcdf0933686f425d890ce0fe4cd470fb3104553c8f33141f0348f9104170b88e0524190fb8224fac8cfc82949ac6c608cd392079318e80a63c8ad82f3c20b06b8df000778812a45503b8830ec1e090c5c26e0668b04e05e486281b01ab44c06000017772048008154886240418b49a20c421f61d49f0061f80361845b063,
0x9410300000bbb90240040aa442ccdacc48080ba0e8c5a4d4dabb09faf1106210fb0ea27ac213e00c3f006c782431dac59c342d020008079f520e1f5b7285420098843275280755594a1de01d5492013616552a721020b93d8831325a0d187812a42d48b9154c1b8d08c533c6b8e481e2070b9c42b90c22d8318d20ca34c3389b,
0x87401a0701297c6e24921807308a06c0d2832048ac5480024c5f920a9a1aaa0822a2a0341c9b881a8605f40692504a1d42301d076a14cea2d1ac0009317e48690c0c16c02c5bc0516a0465c59a16800c6194d05f0669bcb4a420780c81513a6c20c48a3531b60180a00917ed78f18bd330dacb0b4739ac8d0637f156d6c84337,
0x8e706e14daabe248e241a49aa4600c9b198714816da58dc35e111b28dd362149199643580a1ac0aa1528d85398e146574393716724e0be80d65853c3a8460385d1428a62b2140e481e69aec5b39705429204889a66e5040c00002eee450988354fc4001de0449d1453611e2425b5011026c80bf00327a8b5840a65081191603b,
0x8512b214132b1f1b2150f082c710ae41197325698094aba54e8b84bb124ea628749970ca34d459781fea51042d53e47903dab867822db00721a869d4690a202a59052d60fa6501d91d2860e4e481e4ee424759763e86b03389b116800001de6f8499b437a3107dcfcb161800d009b7771a4fc0e3825f85043a1c77ba55c1004f,
0xb804dc6a9f897f7a661c0b87f05ad1483b21280a3d968940426713799a06e6601c19606c6501f9926eaa852408f1182248d3297602444d08d10ed6c84343322cdca081800005ddc81200267c138154886840701000468c7080f3ea26dcbaab0d82642eb6e50aa500236b4beaa4211080064146227c018841af20e5fc3c0148ef,
0xb4e09e49c001582a6de16a81c06ee38a087438ef74ab82009e3f89f013662f941a84b64a615228ad67e6e91704f64e2cc51028682340d685b66832cd78440e8034d8852466590be371152d4853ae414a72c398456ba57d418d56a044d1501a0350c09282503a0ed16b082780a89d3610620f920a9a0660f121a4300404802857,
0xb411a004800b2976005569b433220600001710abedd72e1610aa4912925c0418cd90904cbd453b3c116cd0658001aa9f107875420c98572dc21e02804af81b20357981400204c5e2ed2600017a27c0ea41d542e16109100a0015561b009c265280114985c21000c8387d1061f0c5915000df0c41f74f883db6811422bf810156,
0xb7a3107dd3e20f6da845959f501c009b7285022bf884003420c99b63c56f0b54a90100921552c8f85081183a00d2f8dc4a83650e61142384a5063552b8fc2b2141c22bd710ae46a1a751a42880a96414b583e994076474a18393920793b9091d65d8fa1ac0ce26c001de6f8de8c41f74f883cbf22b6543940600964a3d405ad9,
0x83b0380949243003606915b2a2b2141c22bd710ae58c9831a869d4690a202a59052d60fa6501d91d2860e4e481e4ee424759763e86b03389b000779be1266f4620fba7c41e5f998106018025a48ef016e6db28dd024005a6bb102ab4db39706c01c9ac0aa0003553e07320eaa00cb2e3ea0380136e50a0457f108006001c4b7c,
0x8003bc499530ef5be17d9a36b0ba0e8b38064da3d02f833454069378b80350c11609c24a24c503600005a0d532a1c6c00c200a012c705e80d7380500081324ac11d7b1e1620580001965caa4912925c0418cd90904c84595b6c78ade16a952020541b284709495c96311224a08228726e25f40687508c1242aa8514c9648622c,
0x83a0b8dacb38060becd1810cf5bc1e5b58416241597728170ed4c0b000714ecc0cad36e0198e481e708af532b1f1b2150f082c710ae553a2e52211d3d007000778930961aa3bcb41071360559a8d800c0516d15a012b217b2065e635c0800217c0540789538caf9759194dc0ccac85039207932b1f1b2150f082c52211d3d007,
0x8474f401c001de24ca987796a2d026c07a3800005c2b019210c4c67b5a168c0c5434a4eec3c88a6563e3642a1e1058d79699c903ca4423a7a00e000ef2a61de26c0785d3c678c5ea38000721af2d30260d46013f038dddc683771ce097e1410e871c0a8bf220c58c0afe3480180a31a4b0025cd01000403c5413c5d8c3c88a6c,
0xa9564e418cd90904ca9d170003bc4984b0d51de83c3f96a2d000d08340000064a0817502cd863aef0f2c98772df668cc8af0003bc499530ef1360442fb37164c9c63b3e194cdca0b221b40600033a11c05d408be02abbc3c9c657c0200a2df668cc8af26e06601d0f85e00c599b585d3c6564281c903c9958f8d90a878416291,
0xad61d65d9062013e86b0ac850708af41d91d2860e4e481e710ae43e9940c22d8318d20ca34c3389b12ec484187c316454001de6f8499b437a3107dd1c0bc5da779703ae5b26cd7d0855ca6840b0000380940c9082490c1ad0b4036069a513a4563d1ab1924d80e82e36b2ce0182fb3702000807a380240040ab351345295501d,
0x817502cc5f2aef192c95542dd15c2609000a01254d6aaa80c803450b7978aa4c2e36d65641c3ea10680008090050aee01371aa6545a41196b02c5b40c16f0145c4158690689e4c628e05a1f80b9867a65f99820e4da4157c29108e9e803a7d6463b8110f10365cc121f962cd803933c116bd4538d434ea348510152c9dc84a0a,
0x80b15cb7087ada2fcbe0922ec178d79698003902059434c026da8d59075e8cf5b0ae1528a51041d40003fc62296414310001014daca1050c4000820ea1d441830c00103334ca5060c3000828620c441c804001052ce59d07201000830619ff2120988399a42230c0020e402f89aa1866923c0233656b6420a881003000024950,
0xb4820cc9072943072d796998b254a2cbc07b42c610389860ec6204a06352219d1596f28e5b4a9b3c116d80390ff188000e4081650d31500136d45a8111071369d06aa5e5f4034df82a27a6fc9d36138e054189140666885f8d76a636d731dd5e4360030140122fda39426464e5ac8dd66a341b20ef6803d5a410664839406009,
0x92a5165e03da163081c4c3076310251a6bb16ce5c031a910ce8acb79472da54d6f0795dc5fd810cf6247398e98460238d8c9831fe3100008103204dbe16a20e26c6a9565f402ca9b4952c8445316435ebf51927338ad2d24a8e17a6609f81c28219c1c9bd06e6a1a98db00c050048bf68e509919396b23759a8d06c83bda00f5,
0x8543c20b150a481222699b94153e9c44788c6b6421be89f0240040a866710ae5b8bb371647010a100465cc95a6020a59c7f8c4000778771f854c065391284e85592e0ba38e9a1341c7424000ab1533888e4ca8bc69671a1a1c447e2ec520370a6294192472b08c49ea5c0ea1301eb47284550203591ba12d1cb641ded517318b,
0xb1f1b2150f082c354ca832ac74e686c31a910ce8acb79472da54cb59000465cc95a60252ae90720120a59c80a6d206668001de1dc7d9530192d0499082a843091d12a313ee0dd1e8a5818ce0c70a62c88c9eeb775267240f28b2f01ed0b2894d41e523182132610389860ec6204a0800bea403f27b0da1ac479730489958f8d9,
0x9a00f06882c89a294aa80eb6c47ca5593906336424131590a00ec8e9430729358d8c119a7240f2631d014c7915b05e35c6f8691f25c47028f19c1fc99a8d2141f5161860ec6204a329760d0cc8b4d762d9cb82a14902444d337282dac4037d13e048008150cce215cb71766e2c8e0800bea403f27b0da1ac479730487e475265,
0x8130be0cc9f81c06ee3937abe2821d0e3a68176890e223906a12d229574b41e8250402aa0f52ea4109a731aabe2692a58a90102a0d942493208e515bc20e014024069bf5f6eb970a944be8a4ab8201a689c279fc6c01c99e08b5ea29cee1651a869d3a98a4ee424749971d65d8f91e43e8794760f34f03ed52a7212a42ccf0a5,
0x94a5540754ab272120990887d00072040b28698a8009b6a20edb4b52741aa9797d15024ed94239862a2dc1aabe26c01c99e08b1a8124ee2692ae080a9ad509e49da48f064a415bcbc5130481b6c26550190ac850708af59b9416b64200900102a199b8bb3716471c42b941c804001de4f80654919b074171b5a6d5d859c0313d,
0xaa60325a0dfb4b388bf45e84e35c2b1a39424925f4942606b2375191f82545cdb20ef0446fda41063164a8c30763102504d14a5540754ab272120990887d0c6a4433a2b2de51cb69536c01c8001c8102ca1a62a0026da88396a4e83552f2fa01a9a0b992b11a088df9b112c030049c702a02d070bf208de4a2ac7338119b289a,
0x9e43e8794760f34f03ed52a7212a42ccf0a53401e0d10591345295501d52ac9c848264221f48305c52466d3eb231e206c4187c3164a926b1b182334e481e51e3383f9333102504005f5201f93d86d0d623cb98243f23a932b1f1b2151318e80a63c8ad82f3c20b06b8df0d23e4b88e05365348199a20a59c80a6d000778771f6,
0x9dc2ca350d3a753149dc84a2d2e86b02401d510499540674561956396f28e284c416d2a66a99516b2005642803b23a50c1ca8d2141f51628523e1d50a97e16e60058182132610389860ecca5d8343322d35d8b672e0a8524091134cdca0b6b100df44f81200205433371766e2c8e36c47ce215cb6f0e6dfc558eb2ec3a4cb9f2,
0xaed4dc7589588d486988d8852066780548f165ec451a8fd6742392506117c054e33fd14a5c8d70ac25028c0f8c845e5552d07a6464e42504066a340aa83d6803d4269cc648dc1aabe2692a58a90104b2a34249326f08380500901a9a0a81275bc1e57717f5f6eb92fa292ae08170a941a689c279fc6c01c99e08b5ea29d30058,
0x9bc70215c00368688014939cc0980f5aabe22a8101a4a962a4040249320961e9bc20e4b6a64050094e028006a682a049c30023652ec1a199169aec5b39705429204889a66e505b58801345295501d52ac9c848264221f5b007200072040819026df083b6d2d25586aa5e4e8be8b52a800403c4a811130bac8cb862e217933b68,
0x98a1d265cf91e43e8795b497170ef98c207130c1d9300586fe2ac760f34f03ed52a7212a42ccf0a53401e0d10591345295501d52ac9c848264221f526b1b182334e481e51e3383f933310251318e80a63c8ad82f3c20b06b8df0d23e48199a1fe310001de2e02040caa820e5a4ab0d54bc1917d1bc8604944981b2266ad37351,
0x92b11a49c240a13d86b42d8a74226c58d2f02466bda200202401493b45474b612ab631a2bd89f95507a0380104d0ea29419011274974ec2315fed58b02720d01880b16a5505b40c2de0f25bc052ee2fe19e120830f862c9528b2f01ed0b2a14902444d337282df44f81200205433371766e2c8e36c47ce215cb4b168d6c84275,
0x9e51d83cd3c0fb54a9c84a90b33c294d00783441644d14a5540754ab272120990887d49ac6c608cd392079478ce0fe4ccc40944c63a0298f22b60bcf082c1ae37c348f95ea29d9e08b6c01c88199a1fe310001de2e02040caa820e5a4ab0d54bc191340402a4a0c2587a27af0d2d95538ef751704f466590510280465ccd5360,
0xb47284c8c9c9c77bad646eb351a08ccb23641ded007a823800d20833241cac24c00a74220300481a8606bd4300b15c711ea1251266b58cadc21e6ad4a2f8248b81d72fa3789d4c528b2f01ed0b1840e26183b329760d0cc8b4d762d9cb82a14902444d337282dac4037d13e048008150cce215cb71766e2c8e0e932e7c8f21f4,
0x8ce0fe4ccc409410017d4807e4f61b43588f2e6090fc8ea4cac7c6c8544c63a0298f22b60bcf082c1ae37c348f92e2380b41bf2ae080ac85020666882967000778771f654c064270d552c04c9fb1c06a301631046eea4c5f01538c0c0e23d42789c082967000720771f854cdf0ab0d51786a8de01c27c6605e03006ee38a0874,
0x8d344ed803933c116c64c1af514e770b29860ecca5d8343322d35d8b672e0dac4037d13e048008150cce215cb71766e2c8e2a9244c9c63b37282d2c5a35b210dbc39b7f1563b079a781f6a9539095216678529a00f06882c89a294aa80ea9564e424132110fa4182e2923369f5918f103620c3e18b2549358d8c119a7240f28f,
0xa3927ad54e3a1238ad2da39426b2375b20ef6904180600901638d80184638739898cf6065b98daac5fb02d6c2555ec4fd6f0795dc5fd7dbae5c2a50d51bc0040480292768a8e893aed6c634495a6c6d25c40700217a138119f870ef18088ee49243833a2b0c6e1519b006f434dab1a96646993a07b2dee18b62c70c89a12fa29,
0x80102a19800389102b8582b8327cdc0b28493b85d46a9fc2ac7442716520c1714919b4fac8c7881b1061f0c592a10017d4807e4f61b43588f2e6090fc8ea4cac7c6c8543c20b082967000778771f654c064de04e4922205e0304bc74ce22391a47e4a926938e2e4ee8491aaa58ab8202b2140001de1dc7d95301909c59541953,
0x92e4bc189300581a8124ee1752ac745549225245e4fa1e51d83cd3c0fb54a9c84a90b33c294d00783441644d14a5540754ab272120990887d49ac6c608cd392079478ce0fe4ccc40944c63a0298f22b60bcf082c1ae37c348f92e23808199a000778fb09610205c2790738c6fc8dafe36cb68bf36b100c4092aec178df44f812,
0xa2e09e1741d0a20509b5761aa4e05ac0b13d0265b40c0353e25bc05067828dfc453876a6e29d9b702ca17c19a6f57c49c241ad0b618c340a50649cc86a31120918520ba47e4fce09af088714183825f86c44b1590a0e115eb885727e4750830f862c952ee502b81d72fa10ac11d7b1e16229c40a333162f4272491101943da75,
0x80010205da089b1dabc98b33b2d8d289f3686dc49809a6800c5a4119666d65ac0b05f2bc174c90631a4ccc77357274dec4b8002d8d29b73260c0045280140122fc038d868e5096d17e6b2375760bc0240040a926000d7c40ae16cabc9a61f1816bf1562d84aac68b72f627e0016fb031da4980180f39c08cb40060c2940b336b,
0x80f4b8580310166ae344b50236c48e8b400668849cb336b0080482e9110be464019ce61c2a17509501c00808a500c2281389d764e31d2204b66e2241a013684ec09e02a650340199a26684e49d3615ccc31910da06272404014614970038d85fc6d96d17e620495760bc5c0eb97d085608ebd8f0b15bc1e57728160433d89056,
0xbaf63c2c52ea4109a998ab1d12569b0119f846662d2f0625bc1e57728160433d8905653e9c4479fe330550cd1343383dccf0a53401e0d10590007784b08102e13da089b1da2e979316676e0cb60206944f8a221b0c6581392186ae345189f76c48e85294468849dc0857008048019ce000a212e2df6063b54f020694919b4126,
0x8d86464e56d17e66a341760bc0240040a8e600020570b415e4ced942180465a00306141417caf0002d459d991f716c1812837b12e0400100f4b8c9c63b37112d09d83281cc050008134d049d76b6f0e6da4b8b7f114e1da9b8a76691d12b702ca0dd4638457ae215ca894d41e523182132610389860ec6204a2e075cbe842b04,
0x8493b85d4ab1d16a839c82967206668001de1dc7d84b04f20e9045933e61ecc8fbb205d4599b5afc558b612a85d222c68b72f627ec385400e0040450db6f0e6da4b8b7f114e1da9b8457ae215cade0f2bb940b0219ec482b0003bc2580b89b1da5b1a51ac2d4c99c5a25414181283331dc000b634a64cdb808a1b0280246d007,
0xb641ded007aa110fa9358d8c119a98c740531e456c178d71bee215cb5e5a61a47c9711c0a3c6707f2666204a0800bea403f27b0da1ac479730487e47526563e3642a1e1058b81d72fa10a05800019378a9d170a71028ccc58650f69d4972600b0504338391849244425e0c450c1c9c903cc91f2b3c116cc07f3487c4d80390d4,
0xbb0650860b581635a16c3186814a0c9be2934e6435188906ec8f52305306c0709f1446962d1ad8926ccec5a61f1042840948ac35e110b6818362148b780a1523c4339ad46a3f53b99f7043059d08e62e441798d74941845da2417c054e221238c6fc760f34f03ed52a7212a42ccf0a53401e0d10591345295501d52ac9c84826,
0xb0e150c0867b120ac17c8caea12a03801011436dbc39b7f114b783c89a294aa80ea9564e424132110fabb9408003bc258c2a8e02e41c76b8b64c5b06ab4a2d467dd9b8b792dc03309824005000aa80c804ddca930b8420ffb8457a56c179e1058e215c8003bc9f04101720c5100081313e05433371766e2d12b2718ecdc44b42,
0xa894d41e523182132b783caee502c0867b120aca9539095216a7d3888f3fc660aa19a2686707b99e14a6803c1a20b2da4b8b876a6e215cb8457adbc39b7f114268a52aa03aa559390904c8443e8003bc258c2a8e02e41c76b8b64c5b06ab4a35b0c5c03f435889552a7212a42ccf0a53401e0d10590cab1cb40062ccdac2e911,
0x8945c0eb97d0856d88f9c42b91345295501d52ac9c848264221f4759763e879480a6d206668001de12c2040b9072ac3b5c581564c5b0cfb4435c16c010123581200292724c971a2a3a14a0c8109d06c63452e9d848e43518aff6ac581390680c4058b519f01c00808a1b49ac6c608cd392079318e80a63c8ad82f3c20b06b8df,
0x84a0805043393a6c2bb06c9520200e4de8373500c48a2f921e124993531b65541e9506cab745737841c0180a04d39811cc300a0120245fb557c403483347284d2477b590cad949334d762d9c4935a168d28d6b600e4bd4538d434e9dc848674565bca383b23a50c1cb5e5a67240f1840e2a3c6707f266a348507d4586183b188,
0x81e51e3383f933310251318e80a63c8ad82f3c20b06b8df0d23e48199a000778b809610205c83956716055932240aee01fa0040246b17500339cc8587afc558b612a9275dacfc5931a2dcbd89f92b4d8038010233f004477233600cc8d30005bec0c76b6864c194df8132780a81a84b066689229575cc7752d07a27e0716d17e,
0x8233f0d8c68a33600d58d48005bec0c76b6869403c32a250040444b80f12ade84daeb27c0016fb6e0ce67c010111dc03c4ab32372bac9f0660145b80c06537e5b0cfade0f2bb940b0219ec482b3692e2e1da9b88572e115e8ec1e69e07daa54e42548599e14a6803c1a20b2268a52aa03aa559390904c8443ea4d636304669c9,
0x80339c4a55d1c903ca2cbc07b42c610389860ec6204a2a14902451699a2686707b99e14a6803c1a20b2268a52aa03aa559390904c8443e952020541b284728ade10700a01203472b6c47ce215c8492a0cc5f2b251ead04730ff188000ef08120e5596fb031dada19e81565003d3a1264567380101224ebb4029272569b1a2a3a,
0x9a20b2268a52aa03aa559390904c8443e8e932e7c8f21f43ca18c342733b09703a84c07a55020152020541b284728ade10700a01203472b6c47ce215c8492a012cdbb317cac947ab411cc40ccd0003bc204839565bec0c76b682dccf40ab2869403d28416066900e3bdd2789c1199643569b8539be70215c1197300804895a60,
0x91d2860e4e481e51a4283ea2c30c1d8c40942029b48199a1fe310001de2e02584081720e559c581544a04802857006d0dc03f43581209322b0c008cb58162da0613a98a0ca894b40062ccdac2e9110be465870a85d425526b1b182334e481e4c63a0298f22b60bcf082c1ae37d478ce0fe4ccc409454a9c84a90b33c294d0078,
0x89145aa7d3888f3fc660aa19a2686707b8e932e7c8f23692e2e1da9b88572e115e96f014cf045b600e4350d3a7721219ccfb6f0e6dfc452de0f2bb9408eb2ec7d0f28ec1e69e07daa54e42548599e14a6803c1a20b2268a52aa03aa559390904c8443ea4d63630466a8f19c1fc99a631d014c7915b05e784160d71be1a47c83b,
0xb6b0c22d9a2a3a0ca6a42e9926f625db19876ae4e80800201e940318686962d1399d848e561ad8924b81d5b33b10980f5a61262a8101b20ef2a4041a43702a0d94239456f0838259b709254005009662f94068e564a3d5a08e6652ec1a188966c31d932245165e03da165129a83ca46304264c20716d88f9810cf62415950a48,
0x8336745bc1b8534deaf85e03048f068a087438e0545f8606464e59a8d02b2140e481e3888e4d532a00077840ae12ac04ca9b412d0499941fe430ce8472f31ae00040ae1682ca05f8608604941281b0c049d769c68144ad3603307808d1101d07690cb4b755d08b54fa6e066e013705e00c6a9951690465ac0b16d0309d4c5166,
0x8920b8dadad0b4642c3cb39f769486d9f9ba6663b9938c766e225a13b06507f893aed2569b011a22004049baae800a15dc026e354ca8b48232d6058b68180ca34c318d20c22d9bd8976bcb4ce481e5c0eb97d085000778408172ac26c76b686dc5b809953682d9408a165d89b01d13d026171b583531e59c0332f6224fc0e05f,
0xb88572e115eade0f2268a52aa03aa559390904c8443eaee50240536a0e40240ccd0003bc2584081720e55876b8b2dc04d931fe07a5502004d0ea12c3d25d27a96caba30064910258a47fa0d0099ac0504fc0e0a32ba0dc29b3927091e0d1410e8cb0a79c702a070128bf1ae492182f23e206c0d13c5d8d35d8a2b4f29b01d367,
0x97e5d82f0b40062ccdac2e91161c2a1810cf6241582f9195d425407002022859b20ef690419b00726803d5920e5018024058ae67822ca901009268d742ce5b843d7c1245c0eb97d0855ea29ca836508e6098632c1a869d3b9090ce67c759763e87941d91d2860e4e481e51a4283ea2c30c1d8c40946de1cdbf88a6d25c5c3b53,
0x99a2029b4001de2e02584081720e559c59ad0960d009a452ae4f01525a0f44e9b084a0800ccd10312285541e93f038b98eeb531b61343a8370a60180a1410e8974ec24721a0245f9c702a9c8343472842fc6b86202cd646eaf23e25a811b4d76218610367124d5a1135a168d28d696d030194dfb5e5a661038a8f19c1fc99ada,
0x96f01419ccfb6f0e6da4b8b7f114e1da9b8457a0ec8e943072e215ca8d2141f5161860ecb81d72fa10ab783caee502c0867b120ac3acbb1f43ca3b079a781f6a9539095216678529a00f06882c89a294aa80ea9564e424132110fa9358d8c119a7240f28f19c1fc9998812898c740531e456c179e105835c6f8691f283900903,
0xaed6745bd2404e2562345e030362258a087438e0559193917e1819a8d0652ec031b4f6862259941966c31d931fe2d0018b336b0ba4442f91961c2a17509501c00808a166c83bda00f53888e5a4106648394a9010018024249a30162b9742ce2a0d956e10f08e6097c124618cb00900102a895b007267822d7a8a71a869d3b909,
0x9590a07240f26563e3642a1e1058e215c9711c09f5918f10369ec3686b11e5cc121f91d4414b38003bc3b8fb0962660709f11b06ee39c12fc2821d00036a5b6bfce30600ea1301ea5d2b0550202460a612c3d03603896d4c93e0269c05013c4e0180119ab4dc5ac0b3810ae5b40c0040240d4c78650f600ce732f6229d487127,
0x9dc1725642838457ae215cb5e5a67240f10864ea500eaab29426c2c9a30f0684628003bc25c419c71c0c709f11b58c411c10c11a81245f0153b82e4e30605fc6d96d17e6d6201881255d82f1be89f0240040a8666e2ecdc59ad2ae08027a4120c511823af5c0eb98f0b15f42140b0000326f04187c3164a84005f5201f953a2e,
0x85c20e1f508026210c9d4a01d5241915594a5524804d8591325a0d18783423144b1334fac8c7881b3f23a8ac850708af5c42b96bcb4ce481e000778771f62540a819bbc274d849e9c7090040189145a2ef4a9ad56a62ec068a16f2f140c0006da3780bbb96fa27c0900102a199b8bb32a0671c5bce58c411c10c11a81245f015,
0x83832c0d8ca03f324dd44491a11a21c4788c6b64204889a66e50445a00000778fc9c66f80644b8e038c291fe8ba47e6b0241c5060b14ec9265062f4cc13d44c4fc0e1aa5840dcd436b2c2d1ce6b2341854d6ab53176dfc55b5b210cdca0b7978a0600036d1bc05ddcb7d13e048008150ccdc5d9b8b79ce097e1410e871c70082,
0x85d0745591ca2e09e5f921a6d5d8549418a205049c241ad7fa18c340a506417c19a7321a8c44826f2d291852242078e01370ba47e0c8151aa4e07141813d0262f4cc0351804fc0e13a6c2dddc68373500c48a36b2c2d1ce6b23418d4c5d9590a0d79699c903c9f0060f005242001a106bc5043a3825f8dfc5599c4de6681b998,
0x8203b85d5230a42ac8e45d23f2b21413e00c1e00a484003420d78ce26f3340dccc03832c0d8ca03f324dd44491a11a21c4788c6b64204889a66e50445a00000778fcb8303254dc09852d6710750182dec88b6016690f8832b3c6c01c9300582d408cb40066a839d2f0621a8124308a03081c4b336b09c080ee1754e2484c33d3,
0x82133e09c4b8e0342038d18e1136e5d4a00421000d0835e132175548424f8030780293389bccd0373300e0cb0363280fcc93751124684688711e231ad9081222699b9416fe2ac9588d362258ac850116800001de3f2719be0192a64f1219330305bd9116c02cd21f1065678d80392600b018c343541ce978310d40929cc8684e,
0xa5c0ea3502484c07a770fc9570401943d8d33a613c3127521c97c4424809c2f0181c41d45a8119540801845004b0f49c490a5b2aa8b8278a20506b5fe8a5396d74afb5022606a181840e2494129867a60741d97e4868b46b3825f80080900524ed1483b804dc6a93816800c599b585d0749b57605f0669bd5f1275dada457894,
0x82133e09c4b8e0342038d18e1136e5d4a004132175548424f8030780293389bccd0373300e0cb0363280fcc93751124684688711e231ad9081222699b9416fe2ac0c00002eee484003420d78fc0223ec4a89588d362258ac85011680080a6d000778771c66f804ca993c1d4060b60162dec89a43e20c6cedb00724c0161aa1cc,
0x81c04a6200b924860619e981b0345f94d22b152d488a24007c0c1b093b0540cc1e2432665a0031666d61741d26d5d86a93803b23a50c1cb5e5a67240f0eb2ec7d0d63825f8a348507d3280400100f5ea62d26883108d35d8b672e0c84a007f05aa3d968690689e481aa40980080900524ed148385f0669bd5f1275dada457894,
0xc1a2ae080278624be2212404e1780c0e23552821d00015838c54c9e9ab2660f4aa0402ae0802587a09e39d2db056aaf88300236c01c8b581609a1d46a1a72da0612e93d4ee424b780a4600c9a49aa0ce834329a90c6580523fd6c661dab93a2e20acd6028696370b9a28146575b28dd0d65999c9386b0c753d95965853c40008,
0x9ee5c0eb9b58806267b57d17f1000217e9b55de56cc40176126016c92330cf4c0d4305e27b0bf3f124a24c503602821d1c12fc0fe0b547b2d0040480292768a41dad9086d22bdbf8ab000e24c51c66f8dc00c8953545c49ea5c0ea8c01904c07a291fe9540806b01404b0f428c27a5b2ae8bc56a440960d00993f0380dc29a47,
0x8351d44cc9e0ea2b2140d5171128084cf82712e380d080e3463844db975280104c85d552108ce26f3340dccc03832c0d8ca03f324dd44491a11a21c4788c6b64204889a66e5040c00002eee5b8b17316934418844f80307802921000d0835e3f0088fb12a710ae445a00000778771c66f804ca98932ca4fc0e30475e0ddc731e,
0xb55278a0ca989324ebb5b48af6fe2ac9588d362258d5171128084cf82712e380d080e3463844db975280104c85d552108ce26f3340dccc03832c0d8ca03f324dd44491a11a21c4788c6b64204889a66e5040c00002eee5b8b17316934418844f80307802921000d0835e3f0088fb12a710ae482967116800001de1dc719be013,
0x8490aad8cc3a59218d2c6e22c076d95c901c04ad0059924860c987701b226cc971b512be1a836b5c39661c0ba7a0fc291fe989010a442f9ac050204400a309eda9c6b226228bc56b76180cb8c7a440969958f8d90a8784163825f80400100f5eaa9d1707f05aa3d9680202401493b4520ed80390d409277134b3a2de2f0181c4,
0xb2d128084cf82712e380ce26f3340dccc03832c0d8ca03f324dd44788c1124684889a11a21dbf8ab6b64219b9410300000bbb96e2c5dc42b931693441884342038d18e1136e5d4a00421000d0835e132175548424f8030780293f0088fb12a2821d09588d36225845a00000778771c66f804cb298608cd95aabe22a2041a49aa,
0x8424f803078029116800001de3f2e0c0a8931f0a10232580aa1d0068480205f1b89506ca1cc22847094a0c6aa571f88a80d01a8604941281d29ecb49c3382ba5fde98a205061c0b9ad7fa624040a506420440231120da9c72460a60d80e13e0260d47513c50654c499aa2e20080900524e49d7687f05ad1483b21280da457a8f,
0x891134cdca088b400001af9a0706b1c950192a43a9d9b8b238dc04f818000df0b281777204800815126e097e38857242001a106bc7e0111f6254000ef0ee38c381611535aa6ad3737978ae057cb6d0d66501fb876a625de71926eae29d9889594dc0331590a0e115eb88572684071a31c226dcba9400842001a106bc2642eaa9,
0x9076b6421b48af6fe2ac0018a62ce0c098196f8254932431770a4a086765ec441c9bd646831a98bb2860e5af2d366e504001c8676e0c0c8972ca451a98bb060d844b0272760a8cf0210660f04a8af4864f1b42ed4b0154932830900409e9c72a0671bf8ab3389bccd0373300e0cb0363280fcc93751124684688711e231ad908,
0xb8b238e215c81800005ddc81200205449b82182c5c880be02a718701c903c62d268831089f0060f005242001a106bc7e0111f6254414b388b400000ef0ee6a45c492b1136cc11d7aff302c78f7006028c4cf6809104bf4dab6b100c24c008001006a1818802e494129867a60741d97e4868b46b07f05aa3d9680202401493b45,
0x82c6c01c80800201ebd4a90ea58c411af2d354e8b83f82d51ecb41983c4862ec93aed6d22bdbf8ab256234d88521523c51a8fd494185300581a8124ee0b9128084cf82712e5959d08e342038d18e1136e5d4a004132175548423389bccd0373300e0cb0363280fcc93751124684688711e231ad9081222699b9416fa27db8bb3,
0xa106bc7e0111f62540d5403522e222d000003bc3b8c30ea0405581e84f1ce134e63557c4d24d536330ed2c6e365724d0059b261dccc97186a0da61c0ba7a0fc624042910be5502008110012c3d36a71a96cabb76180910258340264f0153226224fc0e32e8525043393a6c20e4de8373500c48a1590a050c1ca6563e3642a1e1,
0x8521523c51a8fd494185300581a8124ee0b9128084cf82712e5959d08e342038d18e1136e5d4a004132175548423389bccd0373300e0cb0363280fcc93751124684688711e231ad9081222699b9416fa27db8bb3716471c42b90300000bbb90240040a8937043058b91017c054e30e0392078c5a4d1062113e00c1e00a484003,
0xa4d1321754a0041062115484221000d3e00c420d78780293f0088fb12a392079c42b9116800001de1dc2edc93641b8d0059b4a30ec98dd362354cf8c2b487c4c91f2b541cecc07f04e0405598e13e0264f01513a6c20c41f2415345fde99590a0b188233c116d803901000403d7a83307890c5d9275dada457b7f1564ac469b1,
0x80524e49d7687f05ad1483b6915ea3d9689404267c138972ca6713799a06e6601c19606c6501fb7d13e649bab7176623c460892342444d08d10ee2c8e37f156d6c843372820600012b11a05ddc9b10a4048008a91e205449a351fa9802c382182ce847317220bcc6ba4a0c2350248be02a7705c9c61c0684071a31c226dcb98b,
0xb9652466d3eb231e206cfc8511dc2edbe89f0240040a866710ae5b8bb3716470ce26f3340dccc03832c0d8ca03f324dd44491a11a21c4788c6b64204889a66e50445a000007780c90912702d7e1ed5b056d891ee5dc5fd8fbaf5f6eb9829255c22f1889b65da5f97f9815b636003014012209b5880100020c401730c3a801012,
0xafc3dab60adb123dcbb8bfb1f75ebedd71275dac1492ae11784ad363114b2bb50f023444c0471add15c008093755d0c64c1af514e01493b804dc35024b4520eda4579aa58477134894042028049535aa67c1380d142de5e29a101cdb46f1a31c22082e09b72e41c3ea94008840131590a0e115e8970dca9c41a7a00edfc55899,
0x8504cac7c6c8543c20b01d91d2860e4e481e52211d538834f401c759763e86b0fb1481dc2ed4690a0fa651be89f0240040a866710ae5b8bb3716470831ff21224c80a6d0007780c97024c59c07b6a0cc3a841008028e08608075bc2f80a9c903c9958f8d90a87841629108ea9c41a7a00e3b85d8003bc59c07b6a2dc71c7040b,
0x80102a199c42b96e2ecdc591c2e20ac348344f26314702d0fc05cc48083161dd0880321224c4082e52211d3d0072e6090fc8511dc2ec001de03261c9312a030194d916c02c920270634a42f0181c44725494193d0265a90f8351800180a37771a0244113f0380ddc73825f85043a1c71c055c1004f3f8350d396f0149dc84959,
0x9aa4e000e0593d026bf0efad83bc0d46031024abb05e37771a4fc0e30475eb81d703771ce097e1410e8c78f72fa2fe71c0ab1319ebbc3c8bf0c2c0c542df33e92c9b30f2da1987536b082038011666d6e1de301112e1755ab7a4707240f1f6290dbc3989a294aa80ea9564edfc55b697ce5f85b9801606084c9840e2df44f812,
0x9e105835c6fb885723b4cc8eb2ec7d0d61f62909f5918f10367e4288ee17683900903334405368003bc064952226eaba01126c700fd0952ed3581209312a6d2f9cbf0b73002c0c10993081c5be89f0240040a866710ae5b8bb3716470c48083161dd0880321224c4082e52211d3d0071dc2ec001de03261c750577009b802012,
0xa0120666880a6d000779be186126034be3710eac9839b2e1a869d3b9090cec94b80f90d03cd3c0fb51e33952a722fef4c3fa4712a42cc38ea33c294d00783441644d14a554074831ff52ac9d0880321224d4690a0fa651be89f0240040a866552489b8bb352466dc591c076474a183949ac6c608cd392079318e80a63c8ad82f,
0x9701f21a079a781f6a9539095216678529a00f06882c89a294aa80ea9564eaa49110904ca48bca110fa418a20830f8a3c6718b22a5fde987f48e6243b03b23a50c1ca4d636304669c903c98c740531e456c179e105835c6f8ed3323acbb1f43587d8a427d6463c40d9f90a23b85db0475ec78588160000649528d2141f4ca20e,
0x8396a80dd1e835180000a113d6ec5c5dc90864e04800a9403a054332ab294dc5d989b0b2e2cb61a30f0e215c99407e649ba88917cc482b016000064953821d47240f08b400000ef0943405100a9c65f82fc60800390e08750e3600610050096382f406b9c02800409925622448393712fa0343ab2663260c6a1a74ee42433b25,
0x99b02671c8232101c009a91a80223b831a9106c0719920a2d6e10a08670c0a481c8c24e070d248884b6afd2f062096b042702048aa88aa2d22acc701aa8b2b2140a18394cac7c6c8543c20b14884754e20d3d0071dc2ed9d08e58c4105f0153920786a0493b82e4001de50ca70e396e2ce5a51734a64c4fc6001c28219c9f013,
0x89145aa746308d3fa658ea9982a8b7087af8248418ffb697ce5f85b9801606084c9840e2b783c89a294aa80ea9564ebb940ad83bcbb05e2e075cbe842afc3bec4092b0475ec78589710561a41a279318a381687e02e6240418b0ee84401909772058000192542041729108e9e8039861265cc121f90a23b85d8ff188000ef37c,
0x92770215cb336b0080482eab500702c2fb346f48e00fa2324ebb4119736c83bda00f5256235a4106648394d8852018024b780a1523c4058ae0ce4d91a8fd6c01c99e08b5ea29d30058674239250611a81245f0153b82e4ac8502860e5c42b954e20c749973e4790fa1ac3ec521c10ea3920794392b0eeadd459780f6ae150a48,
0xa4809c9703a8bc0601301e9c47a8000779c63545acaa96e2ac3005933234c03801064314044dd2747bacf865157040c898884f54ecb8c78340264fc6037e0e6db9e3386082da9c6b762e2c9c63b37112d2c5a342760d6c493281a0d99d8b3446ed306e93c4e0c81752332c88bce03584b66ad371ad7e829cdf0a32865a003344,
0x84b27e70522a0338a0c03002317a138b5943492220aa2134bc188ab1d11dc2ec9e270000778e31693545b82792e0040447700f12acc8dcaeb27c0016fb260ce300f5a461481880b0ba47e5b40c1c50601943d8bd09c9d4972491109783104e040558601590a03b85d8003bc718d516b2aa5b8a18162da060318680ca6c9399d8,
0x98300059d9334a38a7799d96c2862fda38ff010051b18d100e949ab1600c4058b51f766650d32b1f1b2150f082c6bcb4ce481e52211d538834f401c770bb000778b3b266947159d96c01e60d0f96b02c0180a0091b4c8c6533f16418da7a6563e3642a1e1058a4423aa71069e8038ee176000ef16764ccecb600f66650c09835,
0x9de51c0b56f0796d2f9c3f017134528c4808554074c58775b843c831ff52ac9d088036204957c1245d82f084bb92b2140fb1482e6090fc85154e20c4082e52211d3d0071dc2ed772815c0eb97d085608ebd8f0b102c0000c92a2fc2dcc00b0304264c207130c24c001de6f866c0998302c18cb016a3eed5c9d3331dc0400100f,
0x9c47a855c1004f25c5bc05067180d2c5a32718ed6c49337112d99d8b42760d306eb281a0d9077b401ead20833241ca0300480b15cd803933c116bd4538d4092cd11b9dc7c6c81753584b66ad371ad7e85a00334424ee042b9666d60100905d56a00e0585f668de91c1275da4ac469b112c71c821710561a41a279318bf0efad8,
0xbc9714ecdb8066028004099833344d0ce0f733c295c22bd2b60bcf082c076474a1839710ae4b98243f2144759763e86b0fb1481020b94884712e1b9538834f401c770bb5dca058905602c0000c92a7043a8e481e51a4283e9942fc2dcc00b0304264c207130c24c80a6d000779be1a10e450cb68180ca6c99d16f4901385e030,
0x8c3116800001de6f822c302fe348b68ad1c71c0c68b72f627e038011661d20444b96866ade91c16f01449d769710564ad3606906808d11279318dd57428e05ada5f387e02e624040d434e62c3bb804dc9dc849063fe844019aa4e019ccf9090084f4b8b6f0e6c0867ade0f2a55cbb7771a26870b6b0826880737f114e1da9899,
0x82f3c20b1c22bd116800001de2a6718c21c41260040989f02a199c42b96f822c001de6e01c96a952584de5e29ab4dcdb46f3815f220926b8a766628043700cc6200b8140021fc1681374ea3d96894288684391861265642838457ae215c88105ca4423a7a00e3b85d99407e649ba88917cc482b016000064953821d47240f20c,
0x9ad7fa1ed9f8791a82941925e0c4a24be231120138102461485591c8ba47e5642817e01a5f1b887341e1d4e7b7c116418ff909008a55cb89a1c2688071a05f2e01371aa4e04f4b8b7771adac20b876a625c372a71069e803b885723b85d9430726501f9926ea2245f3120ac05800019254e08751c903c265e4b8a766dc03915b,
0x87a45e5592db3d50c3ac831ff2120114ab97134384d100e340be5c026e3549c09e9716eee35b584170ed4c4b86e54e20d3d007710ae4770bb2860e4ca03f324dd4448be6241580b0000324a9c10ea3920784cbc9714ecdb80722b60bcf082c708af445a00000778a99c62ac1dc538eb50e5583b06945c13cc086a1440a0c186f,
0xa0f0ea73dbe08b20c7fc8480452ae5c4d0e1344038d02f97009b8d527027a5c5bbb8d6d6105c3b5312e1b9538834f401dc42b91dc2eca18393280fcc93751122f98905602c0000c92a7043a8e481e132f25c53b36e01c8ad82f3c20b1c22bd116800001de2a6718c210427a8c01925c0ea291fe84c07a6b01415408028c2784b,
0x807710ae4770bb2860e4ca03f324dd4448be6241580b0000324a9c10ea3920784cbc9714ecdb80722b60bcf082c708af445a00000778c315338c22c3d25b2aa1282022e09e5541e8a20501343a9ad7e09759f2881a81e0351800d21dc539830de55c1007b1d813c3128b29897c4424809c2f0181c41265642817e01a5f1b8873,
0x99407e649ba88917cc482b3821d47240f09979256c179e1058e115eb7f114e29d9b700e4058000192545b8e11701f222d000003bc1a4e389309c924440bc060978e99c4472348fc9572ea774248d50b0984ed87c0e0610821063fe4240229572e268709a201c6817cb804dc6a93813d2e2dddc6b6b082e1da98970dca9c41a7a,
0x8575f895d6c2336d2cbd872585d4819bd8970200089588d01e4fcd88526366917b95a1523c57f9815b63611a8fd4c01618b9105e635d250611a81245f0153b82e4b98243f2144030140122096f0795dca05810cf6de1cc4d0e1344038d02f97009b8d527027a5c5bbb8d6d6105c3b5312e1b9538834f401dc42b91dc2eca1839,
0xa8160433db78736fe228c48083161dd088032120114ab97134384d100e340be5c026e3549c09e9716eee35b584170ed4c4b86e54e20dc42b92860e4ca03f324dd4448be6241580b0000324a9c10ea3920784cbc9714ecdb80722b60bcf082c708af44082e52211d3d0071dc2ec8199a116800001de0fc1240900381649d76805,
0xbb36e01c84b86e54e20d3d007710ae5c22bd1dc2edc10ea2860e4e481e000778a905f116018b336b0bed642eab50005a1bd8580c0bf8d22da2b4c68b72f627e0380101112ede92f3685da4994192b11a54c459b112c71c498681e69e07d98702ea3c6724d63630466a631d014c790d71be3b4cc9f6290a9539095790b783caee,
0x9696f429c9e2580aa9081e0480200c8151506ca4e9b08470940c41f2573889055026c0744f4b8b7771adac20b876a6e29d9b700e425c372a71069e803b88572e115e8ee176e08751430727240f0003bc5482e8932f69582524007c119b28306c25440813b0541242a83307896496a433d49b81993d2e2dddc6b6b082e1da9b8a,
0x87e0925cc121f90a219ccfb6f0e6dfc452de0f2268709a201c6817cb804dc6a93813d2e2dddc6b6b082e1da98970dca9c41a7a00ee215c8ee17650c1c99407e649ba88917cc482b3821d47240f099792e29d9b700e456c179e1058e115eaee5020580001925422d000003bc5485b0162da060b50230ca34c318d20c22d80016e,
0x9716eee35b584170ed4c4b86e54e20d3d007710ae4770bb2860e4ca03f324dd4448be624159c10ea3920784cbc9714ecdb80722b60bcf082c708af57728102c0000c92a116800001de2ce03c458605fc6916d15a38e3818d16e5ec4fc0700202225dbd0a72d0018b336b0ba24c2f88b60433cb780a2e20ac348344f26314702d,
0x8834f401dc42b91dc2eca18393280fcc93751122f9c10ea3920784cbc9714ecdb80722b60bcf082c708af58905602c0000c92a2a42d845a000007782e8600c0bf8d22da2b471c7031a2dcbd89fb0219e5bc051710561a41a279318a381687e0925cc121f90a219ccfb6f0e6dfc452de0f2268709a201c6817cb804dc6a93813d,
0x8003bc24c1e9570405502004f0c412c3d25f11096caaa4809c8b8640bc0601343a81e1467111fa5d27a4a4560bb38c8c0191af2e4291fe9c702a2fc88316302bf8d231a4b0b14ec9ac090040011265d803cf1b0f2229b01d1590a00180a009104c086789a1c2688071a05f2e01371aa4e04f4b8b7771adac20b876a625c372a7,
0x8b62de028b882b0d20d13c98c51c0b43f0490ce67db78735bc1e44d0e1344038d02f97009b8d527027a5c4030146eee34048826d6105bf88a70ed4c4cbc9714ecdb80727043a8ca03f324dd4448be6241597728102c0000c92a12e1b9538832e60913d0073f2144770bb710ae4a18392b60bdc22bd392078ac8503c20b045a00,
0x9dc03c0006985049c778498003e8124941de1260006a82c640778498003b80781e9570405502004f0c412c3d25f11096caaa4809c8b8640bc0601343a81e1467111fa5d27a4a4560bb38c8c0191af2e4291fe9c702a2fc6baf21b0b68ad2c53b26b0242f640c4999a2eb2321780316914edec4b81000403c459666d617430152,
0x87401a9b81997c6e21780307308a5a411a832045ac0b24007c5b40c0306c25bc0513b05419cb6833802c392c30b808c6cd21710561a41a2790c6988028d6016784078d903e99426a7a00e5cc121f90a2778498002ce0447793c0c41818b86400e5f981afe16c65cf90600003a4459763e8124000eb0e45a8ee01e0007c830227,
0x8782781883007662ecec3207a4c201c4d8bb0f2b7d032ee502bac9f016000198050192825b80c33618e5b00b3263745a811b3e194bdcad16800cc8988adb3ba17cf532e3c0b9cd12420785c4158690689e431a6200a358059e101e3640fa6509a9e8039730487e4289de126000b38111de1883033b0c801c4d83317211942a4a,
0x8ef70adb55509916c4200c0006b42d00b85669461d898cf6c43fd818b668c36d7faaa6a4451859c9060d849d82a0662e4bf8693021a8c186f30a1c0c38173120203e9db3161dc831ff42200c8480452ae5c4082e52211c3f82d51e169af2d33920446081949a0d5310051ac02cf080f1b207d3284d4f401cef09300059c088ef,
0xaab29468c70a7d6463c40d9f90a225c372a7106254262a50fee08751c90223040ca4d06a988028d6016784078d903e99426a7a00e778498000223bdc0b856da26866a446fa0c4c4808028004c5a4d6e2ecc09c261062e9c5bc9526e58fb1484fac8c7881b3f21444082e52211cad82f3c203c6c81f4ca1353d00741c80400011,
0xa7322e91c481291588c0191af2e41e46a38413c291fea897e0e01fa3685da6b02408105ca44238970dca9c4195b05e1fc16a8f0b4e08751c90223040ca4d06a988028d6016784078d903e99426a7a00e4ac469b112c778498002ce044779c62a649c5b0de104171beb0a524190d080e5524804c8b620e1f508026210c9d4a01d,
0xbb330e05dbf3eb716d4cc480870c104b40060fa76dc405e3161ddb50820beb20831ff42200c04014212010038bb52ae5c4d0cd6d8f15bc2b44c0df42809d2b00803d8ec09e188329b25165312f8882ac0f59d16f62d0092404e2a81003b8eb0c22805e03009693d439564e2484e223f45c320318681762909e95103c28c26a02,
0x96800cda84105f59025c372a7106e08751c90223040ca4d06a61c0b98901062c3ba110062041729108e1fc16a8f0b4988028d6016784078d903e99426a7a00e778498002ce0447790870ae24048bb6e25f4068732241d49831024abb05e17f0d2c11d7ae075c6043531e162be84281200260c37816000054331850e006455b71,
0xb7e0e6db84c386082da9c6b762e24f01513a6c20c41f0330789054d24348650c1cb821d4724088c10329341aa6200a358059e101e3640fa6509a9e8039de126000088ef24c26c0997e1a4dc4be80d0e64483a930620495760bc2fef4d823af5c0eb9be89f63c2c57d0850240040b00002a1980c8ab6e2ecdbf3eb716d4dc3041,
0x86733e4f4b8b6f0e6b783cb7771adfc452ee502dac20816000e1da981923825c372a71065c4158690689e4319730487e428943072e08751c90223040ca4d06a988028d6016784078d903e99426a7a00e778498002ce04477926136e15c4b8b1bedc4be80d0e64483a930620495760bc608ebd703ae63c2c57d08502c0000c8ab,
0xab4000568a9b781bef4dbe89f2fc3480900102a199b8bb371637cc3817312020c587742200c8480452ae5c4082e52211c3f82d51e169310051ac02cf080f1b207d3284d4f401cef09300059c088ef24c26dc2b891c02a51501a4800f80d430060d84928252760a80e83b0660f1168b84867a9370330bc018b48a72de029bd897,
0x80f1b207d3284d4f401cef09300059c088ef17c4984db891faf4dbe89f2fc3480900102a198c3817312020c587742200c8480452ae5c4082e52211c3f82d51e169310051ac02cf080f1b207d3284d4f401cef09300004477926136e25b80e00bcdb1e2b891c0418ff909008a55cb8002ce044779266f226dc28f213a5616a851,
0x8073bc24c001670223bc9309b71641054a2a0349001f01a8600c1b092504a4ec1501d0760cc1e22d17090cf526e0661780316914e5bc0537b12e19ccf93d2e2dbc39ade0f2dddc6b7f114bb940b6b0820580038756c0648e38a766dc0701710561a41a2790c65cc121f90a250c1cb821d4724088c10329341aa6200a358059e1,
0x9ea4dc0cc000ef24c4f02f9281528a80d24007c06a180306c24941293b0540741d8330788b45c2433d49b81985e00c5a45396f014dec4b86733e4f4b8b6f0e6b783cb7771adfc452ee502dac20816000e1d478192385c4158690689e4319730487e428943072e08751c90223040ca4d06a988028d6016784078d903e99426a7a,
0x8320544e9b083107c904950020240142bb804dc6a9382e075cbe842b0475ec78588001ae498839866d002db80172784b8572f526eb7087ad9366be0922e53420480081c04a05418924860df1e981b0345f94d22b1520006b92620e61805b705c200d2092a1528a80d24007c06a180306c24941293b0540741d8330788b45c243,
0x8793f41ed1917e1a49f5918f10367e428aa9240264bd1a20b2418ff98702e6240418b0ee84401909008a55cb88105ca442387f05aa3c2d26200a358059e101e3640fa6509a9e8039de1267700f0000223bc9309b01604c6b0e3632539801845fa6d58e235612600090010350c00a83124a095be3d303a0ecbf24345a3592103c,
0x8d903e99426a7a00e778498002ce044779c62a626ca1b710e6448be80d6202f43a93063a611760d96026357c90f5bafa186a340a0274ac1332784b9823af5c0eb98f0b15f42146b00b014024068b56f037cad82f354fc4bfbd36fa0c4ef093000780e315324c41cc33686d8dc00a8172541bcc106a30a1c0c00690faa983baf4,
0x97170e2609e02a6de1cc9d3616fe2ac1883e0660f00c000482a6921a4302e4a8bfbd36fa0c40a001026359b8bb37164100500901a2d5b685e7123f5b489e70a3c8c3817312020c587720c7fd088032120114ab971020b9488470fe0b54785a2860e5c10ea3920446081949a0d5310051ac02c5f99624e2d9bc0df2b60bcf080f,
0xbb3030001b809f02eee400109712df40996a6c24ec1503107c0cc1e24153490d2180024c4f0bf14400c17c9416914e4f4b896f014dddc6867136dac20b7b12ee1c4c1710561a41a2790c65cc121f90a250c1cb821d4724088c10329341aa6200a358059e101e3640fa6509a9e8039de126000b38111de499b70f271adac20b76,
0x895098a943fa6200a358059e101e3640fa6509a22d001de1260013d909712680bb16c3280fdc53b3324dd5b8066112b284a84c54a1fdc10ea3920446081949a0d445a0000098dc49a002a5a8351830de600349850e01ed6e07760c1e58487d4f8050008132d4df1e990864ea500e9f20c07d024800022aa9c497f30c5d48e38a,
0x8df24e2d93eb231e206cfc8511020b9488472b60bc3f82d51e168a18397043a8e4811182065268354c40146b00b3c203c6c81f4ca1353d00717e659072013bc24c001670223bce31533060d8ca03f32e0e0c93753320dc4788c1124684889a11a21dad90866e5040c00002eee40900102a5a8cda6f33a084cf82712e1b953883,
0x8b66e21cc8917d01ac4092875260c11d7aec178c78f72e075cc4cae2fa2fec04c6aef19202804add7d00345a818000db613017772048008150ccdc5d9b8b56cc351a3860821404eb6a71a56099b762e24f0a21aa7e25fcba98702e6240418b49a20c5d29372c260071a02ece2021b6e1e442193a9403aaaca51a31c226ca1b78,
0xb40166d289d3261dcd5906b3237219884a761c4a348507d52a6144c9831606045b97f2ea61c0b98901062d26883174a4dcb09801c680bb08105ca442387f05aa3c2d26200a358059e101e3640fa6509aaac361a31c226dcba940083ac391014da778498000229ed252344c0425c4943000065c901777200084b8930cd05b2813,
0x84124c3c9bd89770e261b784371250d5586c528011c10ea2821d1259fb17e6581d91d2860e4e4811182065268354c40146b00b3c203c6c81f4ca1353d00746ac60549f636225930a2a0a2b0cacac02ae84caaa422a660cfa0492029b4758721aa0b0ef09300059c088ef38c424c600d2f8dc43aafb0e6e740a0010262d9b20dc,
0x80b54cbb503a7d6463c40d9f90a2358059e101e3640fa6509a9e80392b11a6c44b1063feaa4912925c0268a52aa03aa5593909318778498002ce044779c66d804c3e943330d1c7fb23194d8d86b3f7c8dc5770bc060048009c447e0553e0bb38c1f0852c53b2a307113f0384f4b88a47fa9dc8483771cdddc69ac09019c4db6b,
0x86927c04c3b8eb06a12d4395648a2b51704f1440a0d69973061bc3d8ec5165312404e1780c0e23552821d0001c6356610bf93d33012c1a01348a7989f81c50c3ac1b8530ec1a5238903021a9180320f2350523fd512fc0a0874000718bf93d3046b4cb8736dc3c9bf8ab24ebb40c0006d22780b88570a2857dbae018025708bc,
0x8352562351ab181527d8d8896354b0930a2a0a2b0cacac02ae84caaa422a660c831ff552489492e01345295501d52ac9cc3817312020c587742200c8498c1020b9488470fe0b54785a4c40146b00b3c203c6c81f4ca1353d0073b8078758722029b4ef0931aa0b0001670223bce336c02665cbe2881a8918298780d40d80e180,
0xb690f01d83207a2fe50c351800d260c378775e81ed1900a012034508791a8e104f2897e0da1769ac0904994193d3305f80697c6e21cc89075260c4092aec178c11d7ae075cc7858afa10a05800019282cd863b261dccc8dc8662129d8711850e0a348507d2869f5918f10367e428a4b3f62fccb03b23a50c1c9c90223040ca4d,
0x8354c40146b00b3c203c6c81f4ca1353d0072562351ab181527d8d88961d61c880a6d3bc24c000111de719301071366180a92733686cb68186962d1938c72decbdad89266e225bd8976ccec5a13b06de1cda6065650219bf88a6b07899a1bb02c0003e070032470c206f714eccc106a6e00c4c00696f8f4c000112e426cc3015,
0xb3618e0661434a274c987737a136d5906b3237219884a761c4a348507d52a6144c9831606045b97f2861ec76065364a2ca624809c1dc758bc060a1cab1c447e8b8640bb14807851a471204a4562300646bcb90791a8291fea897e0da1769ac0901ac479730487e42888105ca4423a4b3f62fccb03b23a50c1c9c90223040ca4d,
0xb181527d8d88964c28a828ac32b2b00aba132aa908a998320c7fc4d14a5540754ab2730e05cc48083161dd088032126304082e52211c3f82d51e169310051ac02cf080f1b207d3284d4f401c758722029b4ef0931aa0b0001670223bce3015286dc4be80d0e62a83a8cb6b21959a88669aec594bb06ce249a188902c001ad0b4,
0x8051ac02cf080f1b207d3284d4f401cef09300059c088ef38c651b897d01a1cc55075196d6432b3510cd35d8b29760d9c49343112d685a33618ed289d326180d59068662129d8712de0f2a34852ee5025fde987d3280580037d06206455b71766df839b8b208db87912733692cfd8bf32c0ec8e943072724088c10329341aa35,
0xa712427111fa2e19018c340bb1484f4a881e1460180a27322e91c481291580245da300646bcb90791a8e104f0a47faa25f83685da6b0241261fae202f36c32e0480081528661c0b89a294624042aa03a62c3b9063fea5593a11006424c61533064ac469b112c2fccb08105ca442387f05aa3c2d35e5a6724088c10329341aa62,
0x909772bb9409dc03c778498002ce044779276fa04c0b87b1481c03ea073081bd760bc3041a9703ae3001a57d0852fc0340b0000eaa8c0c9084b0155ad0b4090041a51872f8dc4a83656c43fc3984508e129a30db5064092b97b6a44512003e060d849d82a0f63b0198b90ca6c94594c6745bd2404e0ee3ac308a01780c143956,
0x95a6de1cd6d8d86fe22803014714ecc048bb6e027dc405e6d8285c209e6d0bb495a6c0467e00600946692c05a325143b13eb231e206d798d72de028339364941845f01538c650e4811182065268352e20ac348344f218d310051ac02cf080f1b207d3284d4f401cb98243f2144831ff552489492e05bc1e44d14a5540754ab27,
0x8735b6361bf88a00c051c53b30122edb809f710179b60a15e635cb780a0ce4d92506117c054e31943920446081949a0d4b882b0d20d13c8634c40146b00b3c203c6c81f4ca1353d0072e6090fc85120c7fd6f0791345295501d52ac9c84bb95dca04ef09300059c088ef6fa04c0b80d70a2e40305f2325a453aea40cdec4baf7,
0x81e0009f1c297f30804dc41071481a4c086a0eebd03c9fa014024068b93061bc3d8a4552488831ff524b8084bb94fac8c7881b3f2145c209e6d02ec6b00b3c203c6c81f4ca1353d0073bc24c001670223bc9397f6fa610098171fa8881126c6eaba0952ed700fd0d604800049db40bb00c17c8c96914eba90337b12ebdcad36f,
0x81800005c7ea7d6463c40d95b05e50c1cb821d45bc0506726c928308be02a718ca1c90223040ca4d06a5c4158690689e431a6200a5cc121f90a2e104f368176358059e101e3640fa6509a9e803a0e402778498002ce044779272fedf4c208202650c349810d460c378775e81e4fd07b4640280480d142aa49136d0bca48bc9dc,
0x8344f218d310052e6090fc851708279b40bb1ac02cf080f1b207d3284d4f401c45a003bc24c001670223bc9397f0f86187e97b4ac1292003e08cd94183612a20409d82a0921541983c4b24b5219ea4dc0cc9e9710bc019bbb8d2a637cb48a76d6105bcbc56f625dc38986db099b7843526170841ff20e291c489f6e2ecdc591c,
0xaf640cb6c6c2eb2320180a05e00c0244116914edac20b7b12ee1d47b6f0e6b783c89a1c2dfc452ee50268807016000265e49a02d80648e19407ee29d99926eadc0188895940500081328620c3e18b22a6143837c7a66243b15b05e254262a50fee08752f31ae5bc0506726c928308be02a718ca1c90223040ca4d06a5c415869,
0x89770e261b78432a637dc49766f2f14d080e6da334d18e1136e5d4a004132e58840035242e908077104934ad82f2860e5c10ea2de028339364941845f01538c650e4811182065268352e20ac348344f218d310052e6090fc851700fd0d6048708279b40bb1ac02cf080f1b207d3284d4f401cef09300059c088ef24e62ca195a,
0x895098a943fb821d4bcc6b8be02a718ca1c90223040ca4d06a988028d6016784078d903e99426a7a00ecd0dd9f4092778498002ce04477b816fa1f4b418300005d40819282bbc3cb3618e00193ade1365e4bda560949001f0466ca0c1b09510204ec150490aa0cc1e25925a90cf526e0664f4b885e00cdddc696914edac20b7b,
0x85a4c40146b00b3c203c6c81f4ca1353d0073bc24c001670223bc9397f32e10c843277125d54a01d000044c317f6deaa8c6191030001a13b002eeb1940d00240044c00e6802cc0aa7c340c2908026210c9d4a01d556528d18e11365e56fa065ee5696d8d800c051930ee012b21759196647dc2f0062d64014884712e1b953883,
0x8002ce0447797e13605c0a834016549760fd00205418813178dc5d9ae075ce2c452fa10a05800019156df83989a294aa8c636e12ede853968306bb50387c1fadf1f396f01419c9b24a0c22f80a9c6328724088c10329341a9710561a41a2790c65cc121f90a2e01fa1ac090da05d98702e6240418b2862041729108e1fc16a8f,
0x8ee4825ed938c74ac1299b88908cd95a13b00660f0a88106502192199d09268d9a0cb508119741b40e80356e10f2f8dc57c0d90e6feca1839674238b780a0ce4d92506117c054e31943920446081949a0d4b882b0d20d13c8634c40146b00b3c203c6c81f4ca1353d0072e6090fc85120c7fc8480452ae5d703ae5f4214ef093,
0xb890cc56c17943072d79699c90223040ca4d06a988029c6328e104f368176358059e101e3640fa6509a9e80397f32e844019063fe4240229572edc5d9b8b11405800019156778498002ce04477927136dfc0a9830380dc299410ce91cf593e0260e51006202c4f01532f6225b40c13a6c2c8c6516a3ee194d303107ccfcdd333,
0xae075cc7858afa10a058000191565fccb8002ce04477927136dfc7e8672800701c9bd06e6a1a98db27c04c030142780a8048bf0660f1a38ff4864f1b19874b0155a58b4090041ad892274d84a83656ccec41883e08e129a60654824092bad76b02a9410450e4dc4be80d0ea4c1760fd2a637c050096f2f14068a106aac5b685e,
0x8d85d6465991f700c0502f0062d6400048822d229db58416f625dc38986de1cdbf8fd7043a9798d72de028339364941845f01538c650e4811182065268352e20ac348344f218d310051ac02cf080f1b207d3284d4f401cb98243f2144ef09300059c088ef24e26cc1b712fa034399120ea4c1881255d82f00900102a60d823af,
0x93a6c2d2c6e0470940c41f3651ba95c96241204d605528208a50c1cb5e5a6724088c10329341aa6200a358059e101e3640fa6509a9e803b4d762d9cb801800005ddc9de126000088ef2dc424a91690261cccd92c4ac1294104508cd94393712a2040be80d0921543aa314b24b40017e212549378fd40cb78bcaf72b4c98772db,
0x96f01419c9b24a0c22f80a9c6328724088c10329341a9710561a41a2790c6988028d6016784078d903e99426a7a00e5cc121f90a2778498002ce0447792734e0709f01328219c1a84b0726f41b9a848a80c9e02a6a636c300230660f0030142d60592193c0122fcb68184b0155a38ff0ca6a431960090041b19876ae4e8a8365,
0x83c6823412c8f84866759a0cb5081183a00d2f8dc43999b652ec1a19910300000bbb90240040a86671010db70976f429cb40060be0cd378fd6e2ecdc5bc9130481540645261708387d420098a98df210c9dbcbc5528075b68cd5565284d9832fe65c4187c31650dc209e6d02edc03f43581213eb231e206cad82f2860e59d08e,
0x98802e260071a31c2618ba9a02ec26dcbaab0d8e2021a940082041729108e1fc16a8f0b4988028d6016784078d903e994269de12600008a7b6de5fc849430264f01513f0380dc2993a6c250433a473d60c41f0394400d4c786202c904bdb2f6225b40c256094c8c6516a3ee194d30466cacfcdd3331dc544083271661242a833,
0xa6509a9e8039de126000779b035a4fc329751bad60d5b4d7621e03536712460c37b5a1681ec7634a274a2d683563529d03d8640305b00b0632ea0000896e13605c09b653085acc09831bad612d34d7621e837b671246083535a1681e46a34a274a2567b562c09c83400002226c0b8136ca610c08632ea934418ba31402149b96,
0x8133580a01a84b14613d229e645e559430eb0ec1a4c09832860e4e4811182065268354c40146b00b3c203c6c81f4ca1353d0073bc24c000111de5b8d593d2fe26c0b8136ca610d816b32e2411803248c14c5205b06c070d784428219c5388107230919a744926c93a07b2860e4e4811182065268354c40146b00b3c203c6c81f,
0xa6200a358059e101e3640fa6509a9e8039730487e428b6e1e46a96113c50649cd39de126000b38111de5a4be95208e66d66a881a88c0190780d42902d9830de6bc2207b1d829c40a8b2988ccbe8003086c0d698149260cbea32102920610a60880e0339ae0b65000e0a50640dc29a3122e91cf5a720d01880b16d030194ba93e,
0x8d663c2c57d0850240040b00002a0c40c8ab6e2ecdbe3d36fc1cdc590430e05c4d14a3120215501d3161dc831ff52ac9d0880321250cbf00d0ea119428a64580ec0e0252490c00d81a4567a1aa18661a6084082e52211d5287f0fe0b54785a2860e4b780a0ce4d92506117c054e31943920446081949a0d4b882b0d20d13c863,
0x9404666ad25a8a1d88c84087a0de298221820d46b82d8791a8294192892f88c4482460a60d80e1410ce0e461249306600349ac0504f8098771d628c27835096a1d6622f24291501a701401801196b32e6c4290a9410c5104afc29cc61559850e0d9077802024c00c207d40ed20f0805732c711aaec17803004b0475eb81d700b,
0x8930000447796e2d26ac9e97f6a241c4d81702603401984360500529ac2f8a206a2460a61e0350360386003493e0261dc75835096a1d662454069c0500600465accbb641ded21fa9830de6b90887b1d8298b228b496358059e101e3640fa6509a9e8039de126000088ef2dc080111693564f4bf90713605c09b016d06116c9b0,
0x8771d618450035096a1cab27124291456a2e09e288141ad0b6294d61af08829c40a333566c4290a940abc0918000223bcb70200445a4d593d2fed448389b02e04c06b016d000cc22d928065c118614065accba44096d9077834026d208313f038d81108370a6d10afa47120d70e5a30064358059e101e3640fa6509a9e8039de,
0x943072ce84716f01419c9b24a0c22f80a9c6328724088c10329341a9710561a41a2790c6988028d6016784078d903e99426a7a00e5cc121f90a2db87902142008cb992b4c04a55d12734e778498002ce044779692fa548d5ad05143b13a07b0f41bc320183041a8b60160f2350319eb5125f12305306c070c00692d408c9f013,
0x924018025703ae0163597d0856da1780900102c001c48e002a0c40c8ab6e2ecdbe3d36fc1cdc590430e05c4d14a3120215501d3161dc831ff52ac9d088036a044c849430350c0bf00d24a0943a84603a0ed428f845a6c5981506190192c055090040a836508e66caba13278a0cd52c22aa9084082e52211d5287f0fe0b54785a,
0xb351362e41196b02c184500630d09c490a7359e8b827a881a8288140780d46b4c19800d21dcc83351a0ca5d8343112cd863b2637460c37b3e1945b40c07b1d8c8988865364a2ca632e440920610380ce500cb9b10a42a502af0246b609b9850e0bd0f93401ea0080936913c1f503adc21ec90dc005794e145cb00810bb05e2f8,
0x8d903e99426a7a00edb87912734e778498002ce04477b792fe2e4c8b42760060003281a005ddcb401660480090864e0552229403aaaca509b1726243b1870e26144cb7d39ecd0659831601d00698116e7d8a40000223bc9336f2fac9cbf173760d0c44b2810c05800014002064558131a4cd863b7e0e6000088ef24cdbd9397e,
0x9943920446081949a0d4b882b0d20d13c8634c40146b00b3c203c6c81f4ca1353d0072e6090fc8516dc3c8939a73bc24c001670223bcb497d208024068b5016359b685e024005c48e002a0c5b8bb36f8f4dc590430e05c4d14a3120215501d3161dc831ff52ac9d0880321250c4082e52211c3f82d51e169310051ac02cf080f,
0x9c6328724088c10329341a9710561a41a2790c6988028d6016784078d903e99426a7a00e5cc121f90a2778498002ce0447793d64c2e40e1410ce4f8098370a60e51003531e91cf5b2f6221880b16d030c8c6516a3ee194d333f374ccc773272e64f0a217f172de06f95235656c17943072ce84716f01419c9b24a0c22f80a9c6,
0x87630e1c4c28993062c0c08b72fe478000111de499b797c64ed2c693b16ce249a606502c0000a0010322adad0b4026349bf0732fe479ac0aa0e4dc4000111de499b797c69626ccb81c28219c9f01306e14c1ca2006a63d239eb65ec44310162da061918ca2d47dc329a667e6e9998ee2860e59d08e2de028339364941845f015,
0x9876ae4e9a58d264c2e49e1442fe478be9042860e5af2d32de028339364941845f01538c650e4811182065268352e20ac348344f218d310051ac02cf080f1b207d3284d4f401cb98243f2145b70f224e69cef09300059c088ef2d22d85b3641b8d0059b880860480090864e0552229403aaaca509b32e7d8a437d41e1c9b8989,
0x8060285f1b8b261dc025642eb2321cc22b323ee178032835605ac8016916cdb87912734ebcc6b8be02a718ca1c90223040ca4d06a988028d6016784078d903ea9c41a9108e99426a7a00e778498002ce044778b90384f8099410ce0d42583937a0dcd4245406d4c6d8600460180a16b02c0245f96d030d1c7f86535218cb0363,
0x8ee6dee04bf93d32ab204d0d261425dc8b7c100a40170800106840718b49a2642eb6a71a20c422a9084dd8b8a7c018e08751430723c01498802e724089f80442542607f05a3040c9f6202a943fa8f0b49341a8ed670988029f40920007738127ab20d118721235c5b14a1365e55501d5be8194ab275ee568849435b6360bf173,
0xb6f7025fc9e81132ab20790383320dccb03611e2304889a11a21dad90866e5040c0003369bc0bbb933a0840900112acb40a9dc51c0b43f01733e09cc4808342038c5a4d132174418845521093e00c12e1b84082e1e00a5539185224bcfc0224c807cfb1e71b003cf000b1ae2d88432730c6314a01d556528d18e13bc24c00011,
0x99407e5480813c054649ba9506ca4e9b088929211c2503107ca6524a571f890454a2a03406a1817e01a4941287508c1242a8330780741da8549496496a432d28b45c26e066e013705e00c6a9950ef17222d000002ce0449336f2fa5a0693381ac02c761013c279cfb8223f2d79088032120114ab97134348fa0493bc24c000ee,
0x9a230e4246b8be226d460e01a6c4070ba22a42e8b0eb2576dc96546847428125329504c8a148f87542aa0dbb07348a5f08f2434c40cd202416d20c53193a514a648d29b29a0013617f27a2813715307e0fc45a003242f800194208df044904000a648d3751124100019217c0000c90802e159ad11a6262f8000892083c964a78,
0x811212628d01874ca524cc9f6290000769010c698802a782ee358058ec202784f39de1267d0248003ec52185097722df04029005c200041a101c62d268990ba20c422a90849f0060f0052da9c69f8044dd8b898802e7d880b821d450c1c8950981fc168ed2ee72408aa50fea3c2d2790c63059b26200a7d0248001dc4f5c0ac6,
0x80802eee4c40170240044a84c0fe0b40a96a54a1fd4785a4c40146b00b3c203c6c81f4ca524ca1043bc24c00011212628d038930e5cc1c19906e6581b08f1182444d08d10ed6c843372820600019b4de05ddc99d0420480089565a054ee28e05a1f80b99f04e624040970dc204172a7230a4497aab0d8a50021942087d8a4000,
0x9f6290650820002ce044bf0132e07185296547e2ece30a47fa714182c53b26b0241c702a498a20bf11c2f4b793d44ccecb2b821d4724088c10329341aa6200a358059e101e3640fa65230a98371aa7e2778498002fc0644b97706e66d379980706741099606c67c1388f1182444d08d10e25dc8b5b210cdca0a9005c06000080,
0x91748e241ae1cb4600c9a6bb16ce5c1a2907004048028577009b8a08740ca1ed3a90e4901385e030388d54d53f1278510938bb6d22bc4a02133e09c4b977342038d18e1136e5d4a004132175548424f8030780293389bccd0373300e0cb03611a21c4788c6b64204889a66e505bf8ab0300000bbb921000d0835e3f0088778b9,
0x9a101c68c7089b72ea50020990baaa42127c0183c014b8808642001a106bc7e0110ef1727d8a4194208000b38116de04ce3187274d5906b4b1b8198053651ba5b80c3581545b00b0726e25a81197d01a5a00307508c17c19861140a145326f1709c4eba2c0769102581c04a0d0099248604fc0e01b22618c340370a6d44afa73,
0x84f1440a0d6bfd14a5943287b4ea4392404e1780c0e23552821d194bb068664590940004048028577009b8d53f1278510938bb6d22bdbf8ab2e20ac348344f240d5204c128084cf82712e5dcbf98c30e5ccc5a4d1062115586c3389bccd0373300e0cb03611a21c4788c6b64204889a66e5040c00002eee4b9a280d65993d976,
0x88d10e23c4635b2102444d3372820600001777242001a106bc7e0110ef1727d8a4194208414b38002ce045b7813146438dc866014ccc7716e030c9c5996c02cd046816a046cd0659681a41d00697c6e21cc228630d0a0c6aa7321a8a80d2460a606a180360384941293e026074a78611400d425b2d2709c490a4515ace0aea2e,
0x8ab2e20ac348344f240cb9a280d6598a18392b2274289da4941845f01538c61ce4811182065269a01b0c7d3207e54e8b93d97652217c408943121d8ad9d20a64a53187f5481304a02133e09c4b9772fe630c397371010cc5a4d1062115586c342038d18e1136e5d4a004132175548424f8030780293389bccd0373300e0cb036,
0x96d0305bc05067372194d3154080ccc77152020c9c598490aad04682591f05a811b34196a10231681a41d00697c6e2541b287308a11c252831aa95c7e22a03406a1812504a4f80981d29e1845004b0f40d425b2d2709c490a5b2aa91456b382ba8b827b29760d0cc8b21280008090050aee01371aa7e24f0a2127176da457b7f,
0x803420d78fc0221de2e4ca1043ec5208296700059c08b6f026434612494600e03384e0405000e15607a4f8099540800d42584b0f4914eba5b60a9c0500001e23649e9422b00d8261530c23b8221b10a46b82d8a96a429d720a5396000d6b5c1a430924a3007019c27020280070ab03d06e14c2687548e4352eb3b4e41a031016,
0xb4520ec84a036915ea90260d863e25010a640fc67c13aa745c25cbb99c4de6681b9980706581b34d76223c4609113423443b7f156d9cb835b210cdca081800005ddc9734501acb327b2eca442f8811286243b3804dc6a9f897f31861cb9b88086684071a31c226dcb8990baaa42118b49a20c4227c0183c014aab0d8a5002108,
0x8dc08e129180326ca3752b92c14816dac0aa504114d78440e4dc4d88522fa03454a3614e6383a8460921559c93850a2992c90c65853d1603b0380949243003644da895f6b8348d6028146438ac89d0a27692506117c054e31872860e4b882b2b6748e4811278510010120d20d029929182064938bb00a15d3c9034c61fd269a0,
0x8112125f80a90d01a5f1b88755f61cdce81400204c8697f31861cb9b8808662d26883108aac361a101c68c7089b72ea5002108006841af0990baaa42127c0183c0149f80443bc5c9f6290000b38116de3b8119685601847716b02c5b40c16f01419d06865352548080630d01343a8370a6d5c9d1506ca9cc8ba5d27a91c4834b,
0xaa40982501099c4de6681b9980706581b19f04e23c46091134234438972eedfc55b5b210cdca081800005ddc812002054869a101c68c7089b72ea5002108006841af0990baaa42127c018db435b871303c0149f80443bc5c867136dec4bb6f1dc778499942087d8a40002ce044bf10e01a5f1b88755f61cdceaab0d8a5002000,
0x94307256ce91c902214c948c103298c3fa4d340a902609404267c138970dca9c8c26403e000d036c33a4f4a98d92ca0182f8332d229d378fd2de028a98df2e20adbcbc52e68a1c20f60d6721b538d4c807dbb1711b003dc10ea2860e4f000b2b6748e4811278510348341ae01429929182064938bb4f240d3187f49a681b48af,
0xa2a03406a1812504a0741d8490aa8b45c2595429b81985e00c6a9951a101c68c7089b72ea5002108006841af0990baaa42127c018db435b87130dbc770f00527e0110ef1726713799a06e6601c19606c2344388f118d6c84091134cdca09de126650821f6290000b38110324f4931682e63d9b538d70af15bb1716f037dc10ea,
0xa106bc2642eaa90849f0060f0052778498003f2674b898c106a983727a2cc2581386a4506781097205625426069408a943f9a101c68c7089b72ea5002108006841af0990baaa42127c0183c0148003f2674b8a6330e09c4ba2633c084e481112a1306081954a1fd268354c40146b00b3c203c6c9652a4040a836508e1292b8fc,
0x97e21cdfc559aa6545a45396f0145c4c619c4de6681b9980706581b08d10e23c4635b2102444d3372827e0110ef17219c4db7b12edbc771de126a648d1f6290650820002ce0440c93d20640d5204c4f00d04a0210d00accf8272e68a04b86e0d6721539184c807c6c00f3c002c6b8054c661cd080e3463844db9752801084003,
0x8b90ce26dbd8976de3b8ef093328410fb14800059c088192e602cf080f1aecd86c81f58e670600114ca460a8a143908995306e08cdb84b0274ac85ccf021456d884a8af036a1db40bb248bbc93173482da418a63274a2936b730bab10d080e3463844db9752801084003420d784c85d5521093e00c1e00a541b760e6914be11e,
0x952020498129506ca4921804709406c0d2572f68ac54a4007c0c1b093b0540cc1e01d07690cb493d2061242aa2d17096550a6e0661780316914e5bc051713186713799a06e6601c19606c23c4609113423443b7f156d6c84337282684071a31c226dcba9400842001a106bc2642eaa90849f00636d0d6e1c4c0f00527e0110ef,
0x893000e2c4b8b90de614381820d461c0b9800d26240407f3b81ed6e07760c1e58487d4f82053e81400204ddc816000064b997e21caac3618b49aa500208310842001a7c018841af0f00527e0110ef1727d0249f20c07d8a40002ce0444bbc5708279bc0df1ac02cad82f3c203c6c81f4ca4615306e12c09ccf02112a2bdb40bb,
0xaa40983618f8940429903f19f04ea9d170971729ec3686b11e5cd481713186713799a06e6601c19606c244a308f2a42349db7f114e29d9a910bedc0e5081128df1e99890ec3bc289a101c68c7089b72ea5002108006841af1f80362642eaa90849f0061de126650821052ce7d8a400001e05c7897f30c30460b8379c2f9da1de,
0x8723bc24c001675c23c40aa8c706df1b7038668d604090e0706641b99606c244a308f2a42349d994208000cd37e2064bd3201f5200b86c00f100020f000b31005c6b8050fe0b53187f51ecb55204c3bc24c0018a30e254770f66d4e35c2bed6ec5c5c306b7043a8a18396d8594e48112789c0a92c2182064d5a6e49a681c0bc8,
0xaed2fc17c199b112cb6ceea6f2d292cfd9c702ab9cd12420782fc47032054ced8893a6c2cba14831228d4d8eb5e5a6724089710563040c8694089341aa6200a5043393d2e2358059431987840783b5640180a1734503640fb7771a0244106b2cc99497b23272dac4027b2b2a401700e0040444b908006841af1f8036354160eb,
0x9e001635c02a630b4a38168690689e50e108006841af1f80367784980001eb84788156dc2983207f64000cd5b792d2074548a94800f91501a060d840d4302760a8928250660f00e83b4865a5168b80004989e26f2721adb63e870ef182822a6f429d300e25b8b74b780a4ee4257b13f0ce67d6f0ed46ac617c0d92d0018549f6,
0x9f8036820ea1de126000b3ae11e20543a19e6e0298321880fec81a21260064f09daa40140243002301a2d4b58166da1ac3186870ef19399172da061bd0a74600c8b780a14816c3399f35e1116f0ed362148d60285f036454a36146575769de6724e16c9b365853d729a1526245548424f8030b882b2e68a0359c84c807c6c00f,
0x8a02da061bd0a74e2484b780a45c13c3396d1440a1870a835a349810e46ba57d8e30b6a044c0d43024a0940e8a92d00182f8334de4e5bc0df7009b8a92833549c00700202225d498915521093e00c6fa0c5b7843712198ad9d20a64a4b882b2e68a0359c84c807c6c00f3c002c6b8054c61694702d0d20d13ca1c21000d0835e,
0xa106bc7e00d9de126650821014da000b38171e25fccf38312254850b6d0d603004b8778c02d52b7a136a4c48aa90849f0061de126000078f16dce143394602c5a8118635961855200a01203450b6d0d6e1de316d030de853a93122aa42127c018000078f16dc191c29692dc2a40480b5960345a86202cdb43596a046e1de3061,
0x90e64e2cdac8656823999a88669aec594bb00ca1ec27862072308538816ce249a18894eaedd2fa4c49267919b326b464d9b09a5404d5703ae5f42143aa1551a4283ea2c6fa0c5b7843712199b8bb37165b04a8ee30c3040700202225cc5a4d1062e949891342038d18e1136e5d4a004132175548424f80300a001026ee484003,
0xb3d1cacc4dc01d076c94c28490aa03004a2d170cfc5925954202d1e26e066cc8fb85e00c5ac801691525bc0506728ce107b36a71add8b893c2765c4159734501ace426403e360079410ce7800595b3a450c1c80202435c028532527240880524e1a41a2630b430574927176d152db2146e9e50e28e05ada5f387e02e62404081,
0xa571f8d4089a2a03406a1812504a0741d8490aa4f09ca2d17096550a6e066178031aa6540dc29a4738a1343aa5d45e50c1c8002ce3c54f8d9688498e40032b45a08705348ec0c1b01c0980f49f0132a81001a98f2a404197b112a0d959d08e08e1285f0154ae3f0ab82038caf91501a2b22740d430646abc28a7f0966dc92825,
0x80524e98c2d0c15d249c5db454b6a3816b697ce1f80b9890102041729125e9900f98b49a20c5d2931229f0060002ce3c4bf987706df1b729f6b05b8068d9276274ac0200a276827a30494185240c217c0541c06738c1d0ab03d280070aa04027c04c2587a06a12d2d95548a2b51704f2a4040510282a0d94d68d208e129ae95f,
0xb610624509e9716a636daf2d32860e403014392045bbb8d0122086081968e509b588049a0d44005f4c40154807e1ac02cad82f4cac7cf080f1b24ec829673bc24c001671e25fcc3aa6706df1b729f6b09e8b700d21c5c5bbb8d278a0db58f62a637dc28a16f22d5b686b70ef19bd0a72d0438ad9d22860e4010120a64a4e4811,
0x8e1136e5d4a00421000d0835e3bc24c001f930ee11bc1e021c08cb58162d0018b68180be8f030aa40cab680500901a4380700202225d498915521093e00c0c61a139bb63b8078001671e25fcc3aa6706df1b729f6b09e8b711417649941b6913c54c6fb85142de45ab6d0d6e1de337a14e5a00305f0669bcb4a420780c81513a,
0xaec1b2db435b1d1c8be47680c012e1de3303150e14a32df33e02d52b7a136c3cb6ae075cbe842b0475ec7858aa908462d26883174a4c48a7c01861860b7d062dbc21b890cc0500081377242001a106bc7e00d9de126000078171e25fdb83580ce508e3ac617c4f141b804dc49c5d9aa584da44f1531be3580595b05e3bc289a3,
0xaa6706df1b729f6b01993193b4389e01a07e02e1a0159890105cd1408105c5c00506b390a449796e2769900f908006841af1f803662d26883174a4c48a7c018000b38f12fe61dc1b7c6dca7dac06601a3649381200702c0292724e2ed7e1df5b0779a2a5b6d2f9c3f0173120204082e5224bd3201f1b003cf010e6f22d5880bd,
0xb8b2d8254771861820380101112e62d26883174a4c489a101c68c7089b72ea50020990baaa42127c0180500081377242001a106bc7e00d9de126650820002ce05c7897f54ce0c479650565c0051734505b88a06b2cc9ecac8800106200b87f05a1a50228f0b442001a106bc7e00d98b49a20c5d2931229f0060002ce3c4bf987,
0x8f130e1ac9392f4c807d4802e1b003c400083c002cc40171ae0143fa1c4c68113c03421000d0835e3f006cc5a4d1062e9498914f8030ef0930003c4c38692280acb800a0d29ecb9a282dc450050090d67213d84d01a49d3201f1b003cf000b1ae0153193b0ce509ac86569aec5b38926b42314f1166fa0c5b7843712199b8bb3,
0x81b2b60bcf09893920446081949a0d53100500059d708f102adb80f16e1ae2040393c35a034a13c66f429dc306b2d0019b60b50be0cdbc0df4de4e4a928300059c78b6e2dc5689e00d24c4ec2d26200aa38168d60161f80b9e101e624040d903e204aca653909e8b3108006841af1f803662d26883174a4c48a7c01877849800,
0x80c00059c7897f30ee0dbe36e2dc035b617e0465ac0b16800c5b40c05f47818d658655b40380101112ea4c48aa90849f0061dc03c000b38f10c05b8059731dabe06cadf12abb4bf2eb232b6c6c05e00cbcc6b96914e2f80ab7b78c719feb860d6294b936c1426b85638413c4a051b681764989d80e0040444b908006841af1f8,
0x8ba5262453e00c3463844db9752801084003420d78fc01b7009b8d532a03a0ed168b83bc24c000f12fe61dc1b7c068128b426f090cf02705024c4ece90532525689da630b449c5da8e05a4f4b8b697ce1f80b9431986240403b5642041737771aa4497b6b1ec9900f8d801e78087385142de45a9f803662d26883174a4c48a7c,
0xb8303c2881a04a0c0c98b71390ce5000e0394400dc29b2f62291d81b3a11c1301e8be02a55c101c657c5644e95b3a450c1c85325272408a630b430574a8e05ada5f387e02e6240408105ca4497b2355e9900f8d801e780058d716cb253c154080548081506ca11c252571f88a80d01a8604f80992504a4f09c8ef0a262d26883,
0x8514fe13c7f33d1cacc4dc32530a1242ab3f16496550a6e0666b0143323ee178031aa6545ac8016914edede33860d6db0bf00c01202cb980e0040444bb7d062dbc21b890ccdc5d9b8b2d82547718b49a20c5d293122684071a31c226dcba940082642eaa90849f006108006841af1f803677849994208000b3ae11e2054bf987,
0x9734501ac93869228a9d1719b4de674108951dc6186080e0040444b98b49a20c5d29312267c139a101c68c7089b72ea5002108006841af1f80362642eaa90849f0061de126650820002ce05c7897f12ce0c9d94227a5c46b00b286330f080f076ac8030141b207dbbb8d0122093292f6d62014802e100020c43e76d02ec9313b,
0x8bd5d8365b686b63a3917c8ed018025c3bc66062a1c29465be67c05aa56f426d8796d0cc028b713964e2cda08e6652ec0308a00961e81a84b14613c0f8c868622538b314b686922a1945e52d9b0875383e84603632e0e0479653320dc489526de10dbe831712199b8bb37165b1703ae5f4215823af63c2c40a001026ee4b882b,
0x8c101c00808897316934418ba5262453e00c3bc24c0016702e3c4bf91425ea401726403e200040d801e6200b9e00161fc168d700aa3d99a6306a7784980031461d2690e0ae010093804dc00e059aa4e049c5dafc3beb60ef13d2e2da5f387e02e50c661890100ed5908105cdddc6a9125edac7b26403e360079e021cde45ab10,
0x99e35c7e00d8d50583ac391014da000b38171e298c4b873272dc4be80d0e64483a9306202f5760d963a3917c8ed6062a16f99f61e5b5703ae5f4215823af63c2c40a001026ee40000f02e424bf36e0ce49c2d26200aa38168d60161f80b9e101e624040d903e20417265230a45c8aa60dc2589db821d4724088c103293487186,
0x8d800c050048bf68e735ad892274d85b33b10620f9a6065482409ac0aa504114d53f151a4283ea9530a264c18b03022ddaf2d3076474a18393920446081949a0d53b9095b4959772812de028339276de10dc496a02800409bb9342038d18e1136e5d4a004132175548424f8030bf91421000d0835e01c008088972e2630ce0f7,
0xb6913c54c6fb85142de45a95b05e358059de126000f001c090db00693b78ce1835b7a14edb05a968560030049272a202cb9929158de15a0611406bc220504549c4eb8a7102980712440968ccbea356300d009a4809c2a4fb13f0382f0181c46aa6c44b1410ce4f01524b3f671c0a83937a0dcd40333442fc6bb531b6b98eeaf2,
0x8060921540e83b0be0cd2c8f845a29937a315081183a00d2f8dc4399392de028b898c3383dccf1ae526244339276de10dc496a4c40146b00b02800409bb9342038d18e1136e5d4a004132175548424f8030bf91421000d0835e3f006c0700202225cef09300059c0b8f13c025ca101a0350c1159e824a0942336524e2eca8810,
0x8884667a52f06209c080ab03d2a810025c0336214854a055e048c0101200a15db489e70af15bc0df2a4040a836508e7a11501a0350c092825278510c08b77009b8d53f12b60bca18393920446081949a0d5310051ac02cef0930005f8f000b6d81200e2d92b02901b04c24c4e4b98615480280480d276db435b8778cde853968,
0x8865f03659a0cb5da4c1703ae5f42140a001026ee484003420d78fc01b51e3383fa4730e1c4c28993062c0c08b72b60bd3c86354a1fdaf2d33920446081949a0d5310051ac02cca1043bc24c8199a00003c0b8f12fc7803599a016db02401c0ea54856a440968b8278340262881413f0386b42d9410ce6bc2203918429c40a49,
0xb5684200dcc35430cd185f8466ca0200a15102001c6c1531bebcc6bb7978a2f80ab8413c719feb5c1a4da05d9ac0904989cb4b1b8d949334d7621343a8370a62941936712497517a4738a8c4d835a118a788b08e0705644ead826e6641b99606c145f42f415c2444d08d10eb716eada552cdc44af627eba84ab42760b7876b28,
0x97e3c01accd00b6d8120a90102a637ca83656f2f142384a7082792b92c6d02ed4104524c90c39371484758be80d50a47c3a95245a5d050988354fc4ad82f1ac02d37a670beb14b41002d454cb61472dc708b82902e423d2ca8d536534ef09300003c0b8f12fc7803599a016db02401c2caf89b02216926a9a21f06c634402012,
0x8df2b22744899311e230a90100a28d17e14e6b6248a83656186358c0e36ccec42384a600ab9a60654ae4b18d3bb6b02a9410450e4dc4be80d0ea119428a62785111603b24ea200e165608ebd8f0b102800409bb921000d0835e3f006dc026e354fc4ad82f2860e4e4811182065268354c40146b00b328410ef09300003c0b8f1,
0xa790c6a943f9c90223040ca4d06a9880299420840ccd00001e05c7897e1ae1accd00b092594482460a68c0190360382902d9410ce6bc2203918429c40a491108ccf4a5e0c4138101b10a45595e13e0266b0140a941012c3d03509628c27b1441296d0d2454328bca5802024a707d0050ae2301b36913c65c1c38578a6641bb78,
0x83712264c4788c5fcab49e02a24c095ad89261c2a09d3612490c1b33b16043901883e036069a60656382f520902456355ac0aa622449410450e4dc4be80d0ea1181983c0080480e83b50a3e12193c006c1d169b16605412c055608ebd8f0b102800409bb921000d0835e3f006cd53f151e3383fa4730e1c4c28993062c0c08b7,
0xb021c8c015731c17ac69ddb1122442001a106bc7e00d83b23a50c1c8d505800007b051e2055461c84ec1ac058070e65b0291b00882a51b0a731cce498b2134acf5f2b2530acfc593325c6c9c599ae158c886d3411cc4a051808028ca5d801f19001cc0b431128bca5b3a11cc5c8833610ea707d0be02a2301b1c677c65c1c199,
0x9831606045b95b05ee08751c90223040ca4d06a9dc8486724edbc21b892d4988028d601605000813772684071a31c226dcba940082642eaa90849f006108006841af1f8036650820eb0e4778499014da000078171e25f8f006b33402cbf3181527d91a0e2362259259fb38e0545f91062c60530a2a5fcab428a3461c2a18618d,
0x80001e05c7897e3c01accd07528abacac89d38e05428a7e17e35ccb0365d06d1790d811a21d6e2dd5b4aa59b8895ec4fd75095684ec16f0ed6502197c0d966832d769300e8034be3710e65b0030142a4040048822a0d95b59f408e515bdbc66f0839c306b6d8548249655c0eb97d085608ebd8f0b1354fc54690a0faa54c2899,
0x8366f6f184889a11a21d6d2a970c1ad9b8895d4255b613b684ec16f0ed0921540e83b6502197c0d94b23e1168a666832d76930508119703ae5f4215b78437125a80a001026ee4d080e3463844db975280104c85d5521093e00c21000d0835e3f006ca18397043a8e4811182065268354c40146b00b0180240597e328410ef093,
0x83a4da5ac3937121000d0835e3f006cca1043bc24c000f101a5f0359650264fc0e13c2880dc2992714691c481291588c0191af2e4291fe9410e807c640350969150c9ac05028c27a2f2966a9f88002fca74e315202a719fe9ac0902fc6b8a5064498a22f21b08c4d813d2e20180a29e22cdddc68091042381c36b3e86641b996,
0x99906e3580595b05e66d379e101edbc2199d3183640fb892ec5c1482fe55a994e427a2cc5c8479a101c68c7089b72e2642eaa90849f00617f23c541b284709495c9628208a23c46091326d6c4930e150c087231c17ac11d7b1e162058000192e0d99d8b4c0cad6055311224050008136d4aac362940080380101112e599b585d,
0x85f102250c487630e1c4c28993062c0c08b72fe4792506120a59cca1040003c40697c7062fc468092d8040249502a637d989b86f22d5929856da1ad9f8b270ef19992e36f47d1910da6d42080401400e6059d08e62e4405f01538c549938b368239994bb07043a9a18893920459b0875383e8608191180d92683532e0e131005,
0x89b72e2642eaa90849f00633a11c711091c632c12c3d25b434a707d327166d0473329760d0c44b3610e058000192e0d99d8b4c0cad605501400204db500e0040444b9666d61741d26d2d61c9b8aab0d8a5002108006841af0513b43618fa640fca9d1709735c67c7b99d26866caa1993aa65cfea7b0da1acb28ef0a27e00da91,
0x96830e0acb800a0d2810b70a74c44a4b40060a47482f95e2b4275998b26f6f18ac02067c615c306b2ac0f5920e56d8284aa040678abdc20f62a4041910da6d420826bcd09ed1424a972a0d942384a4ae4b1410450ce5b5870a86043918e0bd608ebd8f0b1622448b9a286de10dc48666e2ecdc5af97009b8d53f1342038d18e1,
0x84709495c9628208a1c9b884b36e650821052ce0007880d2f87205fb26660c88ca27615014962bba360234951630427411889048c14c1b01c28219c1ca2065ec4591aaf67a3959298567e2c8940a36647dc932b02d64014104501c008088972ccdac2e83a4da5ac84003420d78fc01b674238000f101a1cca10bf03cc986c93f,
0xbaf63c2c40b0000325c1b33b1698195ac0aa622448b9a284f61b4359651de144a18396de10dc48666e2ecdc5af97043a9c026e354fc4bf91e342038d18e1136e5c4c85d5521093e00c02800409b6a01c008088972ccdac2e83a4da5ad5586c52801084003420d78fc01b62e4419d08e09e3f828a7f2a8100a9010092540a8365,
0x8523a4e183595a13adb050958040e107b15607a3618f84d0ea9903f25d2b067c13aa745c91829b6a71a25d6f8360384f809b762e2bfcc09410ce4f0150060280e51003531e0ccf00091b4cbd8893a6c20c41f241204a442f8811286243b1870e26144c9831606045bb120ac23c46091326d6c490672dac38543021c8c705eb04,
0x8b03022dcbf91e494184329a62d00182f95e2ccdac2e83a4da5ac3937121000d0835e3f006cca10420a59c000f101a5f0e40bf646cc9c299745ca983f0972849958f9e101e0007896752005d3d0d830e3e94e94b1180d9170c832e0e00f1873320dcb48a93369bcb780a33a084b882b12a13034a0454a1fc328d34c44a5bdbc6,
0x88f118244c9b5b12419cb6b0e150c087231c17ac11d7b1e162c448917345050c1cb6f086e2433371766e2d7cb821d4e01371aa7e2684071a31c226dcb8990baaa42127c018144ed0d830e9ec3686b2ca3bc28816000064b8366762d303281400204db500e0040444baab0d8a5002358154a442f8811286243b1870e26144c983,
0x8144b686922a1935e110d6028362148248550125b14e0fa14e6385195d1528212c90c2b2274460366724e18a20965853d1603b2b6748cb8380040480e025278510299293320dc0285724e2ed90ae25f895d31a043369bdb4b2f0d00acce98c6f6f18b800a70c1acb70a96d828492430036069158d52a0d942384a4ae4b141045,
0xb6a01c008088975561b14a0046b02a94885f102250c487630e1c4c28993062c0c08b72fe478b336b0ba0e93696b21000d0835e3f006ca836508e1292b92c5041143937120a59c000f101a5f1b713c2de5b11804e0409206115607a0e03384d0ea5000e25d27a0de0793e0268c019154080cba0884b0f40d4258a40b654808006,
0xa9400842001a106bc7e00d994208414b38001e2034be1c817ec99919991be56ce937916a14c94b6d0d698d0238778c1a015b7a65e5c0050672dac38543021c8c705eb0475ec7858b112245cd14368176498a215202012580a420780c81513a6c20c41f241204360c3a7b0da1acb28ef0a2058000192e0d99d8b4c0ca05000813,
0xb610620f9209022a0d942384a4ae4b1410451b061d3d86d0d65947785102c0000c9706ccec5a60656b02a94885f102250c487630e1c4c28993062c0c08b72860e5b7843712199b8bb3716be5c10ea7009b8d53f12fe478d080e3463844db97132175548424f80300a001026da80700202225cb336b0ba0e93696b0e4dc55586c,
0x85d5521093e00c02800409b6a01c008088972ccdac2e83a4da5ac393715561b14a00421000d0835e3f006d9d08e328410829670003c40697c3902fd930e53a414d8a95a1bede45ab6d0d6e1de337a14e5bcb615202012580a42078da05d832054498a213d2e2dddc6b6b1ece14cb96800c17caf333164cf8c2b241cacf15793a,
0xb30328cbd88b233324921801b0348ac6a93a6c20c41f241204a08228672dac38543021c8c705eb0475ec7858b112245cd140d830e9ec3686b2ca3bc28816000064b8366762d3032b58154a442f8811286243b1870e26144c9831606045b943072dbc21b890ccdc5d9b8b5f2e08753804dc6a9f897f23c684071a31c226dcb899,
0x951148ff4d60480004f4939c62ba16cd78443580a0d885214e6385195d1528219c9386288259614f0040480e02500a15c938bb642b897e2576d2cbc3402b6f6f18b800a70c1ac528322dc2a5b60a12d0019188907083d8329a60be579230536d4e35998b206c071bb17167c614a086727c04c9e02a6486e01ca2006a63c199e0,
0x8192e0d99d8b4c0ca050008136d40380101112eaac36358154a442f8811286243b1870e26144c9831606045b9a101c68c7089b72ea50020990baaa42127c0184995828208acc8fb96b2005487ea6e066178031666d61741d26d2d61c9b8908006841af1f80365fc8f194208414b38001e2034be13d2845a0609511586bcb9128,
0xb034b81d42603d2ae080ac89d0a29fc278fe6626e19298567e2c9938b3682398aa04027c04c940a3652ec02587a06a12c0f8c86862252da1a48a8651794b66c21d4e0fa1180d8cb8383320dccda6f33a084ad9d212a13029b0454a6812601911e230489936b6248cf82712e1b9539184c807c6c1874f61b4359651de1440b000,
0x8000325c1b33b16981940a001026da80700202225d5586c6b02a94885f102250c487630e1c4c28993062c0c08b72fe478b336b0ba0e93696b0e4dc4d080e3463844db9752801084003420d78fc01b132175548424f8030ca10420a59c000f101a5f09e9422d0578fc233672089360380ce4a8b1940038084e80370a68c49ea47,
0xaf024656ce900202414c948053e098c3fb21280d1483ad82b6a90260940426713799a06e6601c19606c23443b37112d09d83281ccd00598513b4c9872a4a0c22f80a9c9022304a89c62ba5487eb5c1a49b8199ac09017803126560a0822aee50223c46091326d6c4919f04e25c372a72309900f8d830e9ec3686b2ca3bc28816,
0x8b03022dcbf91e2ccdac2e83a4da5ac3937121000d0835e3f006c829670003c40697c6dc5b89e9422a28c1240c209c0801c0672ac0f4a001c09a1d41b8534ba4f5238904600c85205b35e110aa04027c04c5398e0961e81a84b6724e12d95548a2b59630e45c3200f0a325258c95a6c36214811b10042d4454a052b2275a895f,
0xa2c07654c6f81c04a56ce912717614d823694ba9300c8c00227207538371adac7b385142de45ab6d0d6e1de337a14e5a0af3762e24921801b0348ac6a9506ca11c25257258a08228d830e9ec3686b2ca3bc28816000064b8366762d303281400204db500e0040444baab0d8a5002358154a442f8811286243b1870e26144c983,
0x9734501acb30690689e54db6f086e2433371766e2c4501400204ddc81600006455b7e20666d3799d04267c139a101c68c7089b72ea50020990baaa42127c01825c372a7230254262a534042001a106bc3c0149f80443bc03a7b09a9900f8d801e780058d700a98c1a9942087d8a41de1260012696924c1ccaf0554b243024010,
0x8090c2280068b54e2cc5bc0df5383e8a90101180d82485532e0e12c90c3320dd1603b12264c4788c038095ad8922a0d94924306ccec42384a036069a60654ae4b1158d56b02a9410452b6748299292cc3a5b686b70ef19bd0a72de0283392701c00808a443120204082e5224bd5586c2fef4dbe83130e438c5a4d106210b882b,
0x98b49a20c4236f086e2433371766e2c4501400204ddc81600006455b7e20666d3799d04267c139a101c68c7089b72ea50020990baaa42127c0183c0148970dca9c8c095098a94d0108006841af1f80443bc039710565cd1406b2cc9ec26a6403e360079e001635c02a6306a1a41a279536778499f6290001269670165b0b980a,
0x8ab6fc40ccda6f33a084cf827342038d18e1136e5d4a004132175548424f80304b86e54e4604a84c54a68084003420d78780293f0088778074f61353201f1b003cf000b1ae014ad9d20a64a5318353ec520ef093000934b492630a5cc30aa4526244b780a0ce49c07002022910c48081020b94892f5561b0bfbd36fa0c4c390e,
0xa2a034119b281a8605440812504a1242a81d0769647c22d14ca102307401a5f1b88732bc54c6fb7916a0300480b2d859874b6d0d6e1de337a14e5bc0506724e038010114886240408105ca4497aab0d85fde9b7d06261c8718b49a20c421710565cd1406b2cc1a41a279536dbc21b890ccdc5d9b8b1140500081377205800019,
0xb8b1140500081377205800019156df88199b4de6741099f04e684071a31c226dcba940082642eaa90849f0060f005225c372a7230254262a534042001a106bc7e0110ef00e5c4159734501acb327b09a9900f8d801e780058d700a98c1a8690689e54d9de1267d8a400049ae14b4971198508b883b5640009eb762bc3f12b04a,
0x9a030e438c5a4d10621084003420d793e00c1e00a4fc0221de01d3d84d4c807c6c00f3c002c6b8054c60d526019180044e4039328410fb1483bc24c001432d09bcb30a16da1ac0600970ef180596c6f429cb30e92de0283392701c00808a443120204082e5224bd5586c2fef4dbe83130e438c5a4d106211b7843712199b8bb3,
0x88c06c65c1c19906e244c988f118d6c49366762d3032926560d605528208a1c9b897d01a1d5189521fa4ac469b10a42a478a356745644e8513b49298f03a19856ce90532525fde9b7d062dc5d9b8b1140500081377205800019156df88199b4de6741099f04e684071a31c226dcba940082642eaa908425c372a7230254262a5,
0x8990baaa4210970dca9c8c095098a94d018721c62d2688310842001a106bc9f0060f00527e0110ef00e9ec26a6403e360079e001635c02a6306a9300c8c00227201c9942087d8a41de126000a185d2d8080ab03d09e188268754be62d2e93d464205181d014c1101016335c2b0aa04025028c2587a03e3212da1a45e52d4e0fa,
0x84866e224a901024c095a13b00921540e83b6502192c8f845a2999a0cb5081183a00d2490c0a83652f8dc40d81a08e1283996b4563d12ba7a4d80e8d88521523c51ab3a2b2274289da494c781d0cc2b6748299292fef4dbe8316e2ecdc588a02800409bb902c0000c8ab6fc40ccda6f33a084cf827342038d18e1136e5d4a004,
0x83971ae092eb6b1ecda05db852e2498c2968198360079e001635c02a6306a9300c8c00227201c9de126001bb9431e20cc2f0064de598b336b0ba5b0001432d03303125f316138102321025581e8a6088550201ae0b612c3d04d0ea2941925b2aa97517a313608b86429e22c0785188e0704a5f919906e6581b091134234439ac,
0xa7c0c8a4c2e1070fa8401310864ea500eaab2949e83f2a924026c2caa745c264b41a30f00580009735c6845281915667c7bb7e2066749a1e101e9958f8830f862c8a9890ec61c3898513260c5818116e000078d82fc1d54819a1983d9b538d1b003dc125d3c002db40bb1ae015c297124c61531835180c6cef093000ddcb4a4d,
0x87d5bc3b54a00442009937a670beb140700202225cb30e92b60bdb489e0d20d13c8634c40146b00b3c203c6c8f66d4e35c10ea3920446081949a0e5bb15e5dca04fb1483bc24c0013d2d2e10a99ab10467c0b8155f2cd88496c01c2642e9a004eaa4210972849f0060002ce780cf8173443c4b306d1de144359453f006c78323,
0x8d6016784078d91ecda9c6b821d4724088c10329341cb762bc7d8a41de126414b380027a5a5c21530385f83aa9c02e4cc5138a7662f80ab700cc71899b880865644eb6e78c145e8b7a14ec9482adc1925bc05098240b68ad3860825c415aa80c83b8111730489f5919f90523c4b306727c68c70a930b8bd89faea12a26dcb907,
0xb2742200c8496c66e225a13b05f036594086028004098bc5c0eb97d0855dca0532b1f2b60bc348344f218c0fa2324e2ec24a6550e4ac3bb935da4c19a0cb004048028577009b8d53f16d22784187c316454c487630e1c4c28993062c0c08b733c084ce26f3343314885f102201be9cf01c008088972cc3a44a84c54a1fd31005,
0x86534c18505333164cf86525b57ec886d04b80691551008028ce8471b10a40d5588075bc2f80a95913a5bc050a940a7189538947c1453f067180dc5d9aa7106bc091b6d6b0ba0da32718ee2de22de0f2e1820a7a00e5c415ad826e0280489a2943b811173048b7087af461003579aa92449f448aaa03a7e5af1063fea4970295,
0x886652ec1bf8ab6866459b94101c008088972cc3a57693066832c001696d61a03a81918029dbdbc62de029c30412e20ac770222e6090fcb5e42200c338c0212011b787364e31d6f07952ae5cfb1480005a5b586866cdf97789b2564e42687514a9841b8534ba760d6abb48e7ad390681447003101645c70cb68184e2a48b51f7,
0x9cf0e80340700202225c348344f218d310051ac02cf080f1b23d9b538d7043a8e4811182065268396ec5780eaf024aa1c0d36245485d2bb6e08e850a8264482da418a63274a2936b730bab10b30e9506dd839a4520a59d4c91a3bc24c0013d2d2e10be9532fc4ad93909504a500eaab29426c95aee2febedd72e117804800815,
0x8d6016784078d91ecda9c6b821d4724088c10329341cb762bc7d8a41de1260009e96970854c0e17f02e6844d0fe04013c7f156728cc5f28001aeda0a8a2d14405c4c95867ac905d0e1136e5cd100e5280104cb9621000d490ba4201dc4124d000684c58c618ca709988d3fa058001963aa064601982a8668662910be2044037d,
0x9ca026ee4843276005716e0c95280744c00e556528d18e12863c40700202225d32b1f2b60bdb489e2a099024a65458270d6b19146a24d59881400fd37a670beb1536b730bab1177281624158b882b2e6090348344f218d538836f8f4cc3817312020c58c61020b9488474f401c770223f20a4789142cc3a43f82d51e16931005,
0x81c2fe05cd083f0385043393e0260e5a4835690b9da50080280dc298075bcb6c512472f85bc052881a819c9b0780d4928309830de2f80a9850e0719f61800d21f4dd87b4161dcc833510cca5d8343112cd882b3069ac905d33c34ac81752d826ebf0a72f415cc607195913a028048517d00349db6d2c4dfc4538a76605000b70,
0x812002054189063feaa490371766424020992f4e2d47a9572e6882c89a1fcdf1e998702e6240418b18c1a41a2790c61fc16a8f0b4988028d6016784078d91ec12532ae075cbe842a7d646e1820b6a71ae08751c90223040ca4d072dd8af08105ca4423a7a00e3b8111f90523c48a1661d27700f1f62907784980027a5a5c2153,
0x8437125d8843275280755594a136164d18783420fdc30414f401cb882b1dc088b98243f20a4789142cc3a4348344f218d310051ac02cf080f1b23d9b538d7043a8e4811182065268396ec578fb1483bc24c0013d2d2e10a981c2fe05c4e06a3001a4c186f0eebd03c9fa0f68c80500930a1c00693b0fa81db685e5d82f1c489f,
0x8e90d20d13c8630fe0b54785a12a1315287f4c40146b00b3c203c6c8f66d4e35c10ea3920446081949a0e5bb15e506dd839a453ec5214c91a3bc24c0013d2d2e10be953174f4dbe9ca30e05cc48081025653d0071dc088fc8291e2030842e04fa10949b96550174fb14800003c3f17f6e06284c83f0145b853867136dede336f,
0x96e14e19c4d8002d25c1bd09c0145b853867136dede33860825c4158ee0445cc121f96bc84401909008dbc39a9572e268709a201c2641f98b18c6801399e04267137b7176625cb099a206e2c8e37f156060000171385f89581d5e04954381a6c48a90ba576dc11d0a1504c8905b48314c64e94526d6e61756200e0040444b966,
0x8ad45c13d2204b1440a01a01335a16c9f81c14a0c81b85346245d239eb4e41a0310162d47dd998b264e31d9b8892da060a086735e111a13b00ca1ec1c8c214e205940d04eab412494c46692d9a20b5143b0a18f16ec5780700202225c770223f2d79088032120114ab973ec5200013d2ce6ac4d8172dc04d9fb413601ec4d80a,
0xa334e8924d92740f61900c16c02c5a8118611fc18c340370a62941927359e91cbe23159aa206a0780d450c78b762bc0009e9693563bcb7184360608c091a1840e033a493065000e1ac0504f8098a309e0d425a2f24291501a7014050c78b762bc0009e9ab1de610d818106c1847f0162da060b51f70ca698001672dc189990d0,
0x8e95b843d7c1245c0eb97d08502c0000c8ab6fc1cdb73c66f4270b882b2e6090348344f218d3100570c104770223f2d79088036d4e35c10ea3920446081949a0e5bb15e20c7fc8480452ae5cfb1480004f4b48d73565580189b2fe04db618467e1246a0ad45c13d2204b1440a01a01335a16c9f81c35e110a086714e2041c8c2,
0x83627e26cbea32102920610a60880e0339ae0b65000e0a50640dc29a3122e91cf5a720d01880b16d030194ba96a0464f8099ac0501845003509628c27a71598914f322f2aca18758760d26048d1830de1ec4d9b10a42a502af0246b609bb401eabd0f9324566541bb9431e25bc0506727cba84aade0f2bb94080e0040444b966,
0x813308d8db29b02d626cf586202c9182996d0300d84d8652ea000a10ef2dc6c0b593f35a1ec68b562c0d2c5a06202cd6c4916d030d99d88650f6d306ea755a0d612d28a1d80000789b02e5b809b636ca5ac3d90f0b66bc220a506429c40a3122e8ccbea720d09206106202c0e03396d0305000e0652ea000a10ef2dc6c0b59ad,
0x8972cc3a4b882b2e6090fcb5e42200c8480452ae5c4d0e10d20d13c8634c40146b00b3c203cef0933ec5200013d2d2360a90033465fc3d84f1440a11795635a1ec9f01306a12d229e650c3ac3b069302468c186f0f643ca18f16ec5780700202225cb30e91dc088fcb5e42200c8480452ae5cfb1480004f4b49ab13605cb717f,
0x815062df1e9b5e5a69958faa50fe55d09955484a9d1709718a418ffb71766e2de23804dc6a96118702e6240408105ca4423a7a00e62c631a00f01fc16a8f0b4b81d72fa10ac11d7b1e1625bc0506727cba84aade0f2bb94081600006455b7e0e6db9e337a138e18208ee044da9c6b821d4724088c10329341cb762bc03801011,
0x83246692d188905143b1230530f41bc1b0fe304468c00693580a03b8eb14613d43acc45e485380a00c008cb589b36214854a086288257e14e630aadb20ef018025a4314016e618698208cd94a88100923519f0ca6c43fd910da68c2fc0401467423803ade17c054e319830a1c1801840fa81d8e2355d82f1b685e71227c09001,
0xaed2601d00697f0f6b81d72fa10a05800019156df839b6e78cde84e3860825c4158ee0445cc1227d1227e5af1063fea49702110064240229572eaa49009a1c2264bd36a71ae08751c90223040ca4d072dd8af28f0b4a943f8690689e431a6200a358059e101e7d8a41de1260009e9691b05f4a900334626c221ae0b629c408a5,
0x8344f218c3f82d51e169310051ac02cf080f1b23d8843275280755594a136164ef093000b9cb4b6b7085f4d10ef1baa083a00d024004bf83f02a198843275280740000f0fc5f555389314265b80d40ce5000e13e0260e5a48377ee0d5a41431e2dd8af00027ab983db980140242336501abcca8810028004248550262f12caa3,
0x80b3c203c6c8f66d4e35c10ea3920446081949a0e5bb15e3ec520ca10420a59cef0930004f4b4b842fa2880a00969401d6f2db1445bc0506726c928309c632c2f95b38a766dc06a09801c62c631a02ece2021b6e78cde84e171056a9c41a9108e5cc123860829e8039f90a29bd3385f58a0380101112e59874a6563eda44f069,
0x9671b05f1481a21e21ec1099f2cc67137816000668660191801d00697f7a6df4e5371766e2d7c9a101c2642ea910beaa4210811289f0061890ec3c01498717c7e0110ef1ba42193a9403aaaca509b0b268c4d8020240142bb804dcb1ce39aa58454c5d2e60f60380101112e59874b6913c1a41a2790c6254262a50fe988028d6,
0x8830f862c8a9890ec61c3898513260c5818116e5fc8f1f6290414b39de126000b4b6b1b05f17a3793442e80480b2fc034b299b4de1a83699d0423bc28a7a30e67cb31f8036254262a50fe988028d60167840797f23c058000192e0d99d8b4c0ca050008136d442193a9403a0380101112eaaca509b0b2d60550726e277849800,
0x88a6fc589c53b36d82d5b8066018025c40430162b9b73c65b8325bd09c130481c30412e20ad540641dc088b98244fac8cfc8291e21ed7728102c0000c9706ccec5a60655261700a00120e1f409b6a420098843275280755594a1361640700202225cb30e90d20d13c8634c40146b00b3c203dac0aa52217c408806fa83c39371,
0x9870e2a442f84709406c0d0050ae6144c88110095c9622b1aae0137183160df507b58154c448928208a6a9f898116e1c9b897f23c5f45106906849c5da790c6da44f26200a3580595b05e9958f9e101e3647b1431e20380101112e59874b5e5a6da9c6b821d4724088c10329341cb762bc7d8a41052ce7784980027a5a5c20be,
0xb9c698194b780a0280043393e02649575095608ebd6f07963c2c57728102c0000c8ab6fc1cdb8bb36dcf19c5bc46f4271c30412e20ac770222e60913e8913f2d78831ff524b810880321201153a2e52ae5d5492012e3144d0e11325e8d00783442e9bc0df5ea4dca90105b26cc249b15ca6851603b038094a83652490c001012,
0xa300640d80e0a40b6504339af0880e4610a7102924442333d29783104e0405595e1ac05028c27a2f2429c0500600465ac0b16d030194d48632c0d5c6884b806d887f9b10a4d185f8a94100200a13e0265644eb1441201d6f0355621451a2fc29cd2c5a1c6254c30c6b181c6d6c49300308db42f00a012d99d8b1c17ae243300d,
0xb0475ec7858b71766e2c4528f0b45bc0506727cba84aade0f2bb94081600006455b7e7d6e1820b6a71ae08751c90223040ca4d072dd8af38417c0380101112e598749710561a41a2790c6988028d6016784078d903e99426a7a00e3b8111730487e5af2110064240229572e268709de1267d8a400027a5a4d197c14424123053,
0x81538c574930250080480e83b006c1d169b1660540240102a637da58b46f2f15ad8926da178050096ccec5c486601ae71a60652490c0a83650280040d81a08e128099254563552bad76b02a988912504114d53f10e4dc4bf91e6bcb4d549201325e953a2e12e31552a7212a42ccf0a53401e0831ff4fa245492e052211cad82f,
0x8d903e99426a7a00e3b8111f96bc84401909008a55cb89a1c27d8a41de1260009e9693465480a8230a46c0220a946c29cc7339262c84d29ae158cf5f2928146c947a81f190d047322f242ca5d8270140d0c44860046cd86396b02cc985916d030cc86806535218cb03571a2cf8653621fec886d34617e0200a33a11c01d6f0be,
0x8cb5081183a00d2fef4dbe8316bcb4d53a2e12e315b8bb3716228c38170feb60831ff3120204082e52211cc58c63401e0b780a0ce4f9750955bc1e57728102c0000c8ab6fcfadc30416d4e35c10ea3920446081949a0e5bb15e7082f80700202225cb30e92e20ac348344f218d310051ac02cf080f2e60900201200626cbe0a2,
0x8755b27784980070aaa083a7c310da5b81862fa02c0989b168d2868b5b124d58b03667621886834c24cccc593641decf8653621fed21f13221b4d185fb604420200a33a11cd10f80075bc2f80ab5c1a4718ae9ac0904981292486006c0d22b3d0d50c332718e119b2b37112544083427600741d8490aaca04322d14c96551b34,
0xb762bce105f1de1267d8a400027a5a4d182378ade06fb6d0bc54811b890cc418ff95b05e784078d903e99426a7a00edc5d9b8b11405800019156df9f5b860823b8111f96bc84401b6a71ae08751c90223040ca4d072dd8af38417c4240229572e268709de1267d8a400027a5a4d181514027dc40a46f8f9cc28702fc0343eaa6,
0x89f710291be3e730a1c0bf00d0fa81c3a9305d82f00900102a280be0a230e05c3fad86e2ecd703ae6d07cd310057162297d0851ac02c0b000312020f080f0322ac4082e1b207dbf3eb52211d3284d70c1053d0071dc0893e8913f2d78831ff524b81088032120114ab973163184d0e13401e1b538d7043a8e481118206526839,
0x8755041fd2a0736d41e53a87b5b61dd7907d4a605ddc80e0040444b9661d242193a9403a7d8a41f20c07d0248002d2dadc2aaa6e004c523c66f429dc30412debe8770223ec520001696d6e148497f33a615b71f8144088fc8291de01c7880c4f65d93e8843423184124d314020408806fa27cfb148000dac84b70026625c48a0,
0x89c0ce5180700202225cb30e9526245548424f8030ee01e0005a5c2b6e1e25c0510213389bccf82733440c4bbab6fe2ac4a8ee030000c33d302e4510720100059c0ab7c1e2628d017f140934418843140213e00c102874780293f0289b7843712280c401730c1c0c206f3389bcc106a33440cc00696fe2acbf00d2f8dc40c000,
0x8a20506b46935d2bed1573b571a2d88d515607ad2083154080d817284b53ad185fb5e5a6724088c10329341cb762bc9ec26a6403e0300480b4f67802a00e0040444b9661d2a4c48aa90849f00615b3a414c94a634080009e9695203c4d5aa61b21a41b04c69400da89530122a40480d14202d6d36d0d619054b8778c5bc0537a,
0x84045c13caa83d1440a0ab82035a34827a306ba57d240c268ab9c1c0676ae344a001c6c46a89f0136904181aa806c0b95a941d2863c5bb15e01802405a7b3c0151498915521093e00c0004f4078f135636434836098d2801b512a601cac347174274289da2b00812506109ed145f01538c1d0a001c27c04c1a84b48a2b51704f,
0x85934608dc20be328410829670004f4b4b703f21d45d18b4642052f06214c1102702035c16cab03d3580a0aa04014613c25b0245e2b52204b06804c9f81c28219c1c9bd6a636da38ba2863c40700202225cb30e96bcb4ce4811182065268396ec5780013d2d23c4d58d90d22901b04c69400da89b02a601cac0c00f496caa84a,
0xb427601242a81d076ca0432591f08b453334196bb49828408c0380101112ea442f881100a4c48b804dc6a9f897f140684070990baaa42118b49a20c4227c018df4189661d25b8e119b4dea9d1709735c67c7b99d3185c0510f0052dbc21b890cc05000813148da9c6b821d4724088c10329341cb762bc42193a9403aaaca509b,
0x9230350c00101224a0940285724e2edb4b2f6f6f19c306b6d8284ad9d2696370060090a64a5b29260169ed6c2334c6811a6bb109a1d41b85314a0c83402b6ce2492ea2f48e715189b02e68a1ad08c53c458359c811c0e13201f3c0150cc8371b0331750955bc3b4cb0365f03644889a11a21d703ae66e2257d08502c0000c991,
0x843712198843275280754885f102201be831028004098a45565284d85934608dc20be6d4e35c10ea3920446081949a0e5bb15e328410829670004f4b4b703f22a456a440968b8278340262881413f0386b5fe9410e871c0a8bf0c292ced05013a5606000602802454952020541b28470946c4292571f82a502b502268a80d2f0,
0xb411ccc9872b297602f80ab43112718a933610ea707d08c06c65c1c00c0126641b80b4f6244c988f1181a015b5b1245cd143667621ace434c0ca9900f9e00a8d60550d80f61c9b88160005f4068191561d45d37e20666d3799d3185c05117f1406840718b49a2642e883108aa4212931229f0060f00520380101112e59874b6f,
0x9f62900009e969148f1ccf0a5340be5c03ed12e2e4ca1043bc24c0038370a689c5b8714002c6b9f33c203db4b2f2dc29c6c81f6f6f193284d70c1053d0071dc088b98243f22a5b78437121980a001026291b538d7043a8e4811182065268396ec579c20be210c9d4a01d5565284d85934608cef0933ec5200013d2d2dc03d8b3,
0x9480005a1c2b6b716175e79c81d478407b8371a365ab8006eee15b50391c26880709b72e2642ea94008aa4211080069f0062106bc3c0148003427e4118a22e2630780293f0089b7b5a1de105c38a03389bccd1036fe2280b000032471c53b36e01ecd18237082f9b538d7043a8e48111820652683901c008088972cc3a5bb15e,
0x8071343848305c524191549201325e93eb231e206cfc8511061f0c58c63401e0ef0930004f5c28ef34605c5036b2ce0182e9110be465870a85d4254001685bec0c0787b1c2689e389b51ee18208ee0447e4119a004e6781099c4de66881b7f1140580009579025c5c819238e01371aa6541a47c9713845bca396d2a65ac801f6,
0xb7978a124d8b6d0bc8b01db891c0070129272ba71c0a8bf220c58c09506ca492182fe34811c2501b0340180a31a4b095ce222b1e8025cd30f2229b01d05c6d659c4b81000403c3db0219eb783cb120acbb940b71766e2c2eb6a072dd8af169148a4423aa710656c179c90223040ca4d06a988028d6016784078d903e99426a7a,
0x93e0262fc470bd2de0d4c7b3b1b4cbd70b231940200a33f16401d0fb323ee599b585d4ee03801011130dbc39b4b168c9c63b7f156d6c84337282060000171402687096b2005a452386082da81cb762bca4423aa7106d79699c90223040ca4d06a988028d6016784078d903e99426a7a00e7784980027ae14779a314437ca9010,
0x8502c808e068a731ccb5a6339262c84d2b3d6e08c93995704097d1484f1ced55f1360442d10f80d30a00013a0d75145455035d690c90ac24800a281b88736d45f4068120025fc1f81575a2600718b18c6801399e0426713799a206dfc55a1004c42193a9403aaaca509b0b2001b80960fc250d100f0e806439830388704e3815,
0xa4951c504339431e2dd8af27531419469b7b0b09e4798691f25c4e116f28e5b4a996b2005a4521504c8d70690ed2023a44580027a35d452dd2a6a80d68bc690c90ac13f0702a4f4a32102138100a60885581e9b10a4550200a940a12d28af0246b609baf415c9341aa8f0b4a943fa6200a0013c0d75ba54cd69580986bc0180b,
0x8004f035ca9927690c90ac24917c16c5283235ed0518a020980f4aa0400969452683551e1695287f4c4014002781ae54cd695601600c5d0402aa0f4259b709a731989b86aa78400153690c90ab00d1720f4aa0402ae080259b709e39d989b86aa784060090161400101200a280d705b09a1d4528324ba5611889048c14c1b01c,
0x84c54a1fc3f82d51e169310051ac02cf080f1b207d3284d12e1b9538834f401c843275280755594a1361647f8c43bc24c769010004f5b80ef34403cb39a11722b0d784425028cd885203ec3854a3665ad319c9316426959eb706c0885a21f0008048018ba014024068b92ae0802786214e2052f8884665f4a82646b8348d6048,
0x8bd32ad99d89c62ba6b02434c0ca49958358154a0822aa14901c9b889145a5487e97d01a6689a2dc1925fc1f99c1ee2600718b18c67852a791e61a47c9713845bca396d2a656c179c90223040ca4d06acc8fb80802801d0fa9108e5ac802ee502a2cbc07b570df41881400204ddc816000064398754629b81985e00c5a452095,
0x94a136164d18a2328410ef0931da4040013d70a3bc0796714a0f4ab82009a808279e94607411908104058c53044256234d88521529d962ad135c2b0aa04025028c2587a03e3212d95745e2b52204b06804c9f8a9072309248be2b227428bd164a4159b889684ec1940e66802cd930b267c329910da6923c19d08e6b62485f015,
0x8190e61242a81d0761d518a5925a8b45c0080289b81980743ecc8fb85e00c9e4798691f25c4e116f28e5b4a996b200dc5d9b8b0bada81cb762bc5a45229108e9f5918f10367e4288970dca9c4195b05e1fc16a8f0b4254262a50fe724088c10329341aa6200a358059e101e3640fa6509a9e8039070fa8401310864ea500eaab,
0x88912264c4788c684ec1ad892650399b33b16802cda606564c2c9ac23b67c329a43e2644369b0221674239a21f017c055ae0d238c574d604824c094924300080480d81a006e61159e86a8618233652a2040a98df014025bcbc501a285b68de104170cda6f524190ce821552480cf8271325a0d08b96fa0c40a001026ee40b000,
0x81d076a147c1595808b4d8b5583ccc0a82580aa55d09848020555211aa6549d4c50651a6dec2c2791e61a47c9713845bca396d2a65ac803683e69341a87f05aa3c2d095098a943fa6200a42193a9403aaaca509b0b2650820ff1883b4808e9116000b43856e02004b0d734403db297d24a544a90aa06c65c1c08d10e6641bb37,
0x9a54902819ebe564a7bcd70ac66a218940a3652ec00f8c86862251794b66c21d4e0fa1180d8cb838008048cc837692b9801b073369bc0500933a084068a1542920cf8276da3784899311e230d08c6104935ad892314021459786ccec4c43e70f6ae1a61266fa0c40a001026ee5ae0d202c000d60482fc0340c87324c0943a846,
0x9d617c0545e99545a5d0e315d03aa2121a6206690050988354ca93c8f30d23e4b89c22de51cb69532d6400b48a42b60bce4811182065268354c40146b00b3c203c8387d420098843275280752ca8d0929947f8c4536534ef0931da4040013d5209f06c2aa01e9b9b29536da6b49388b0a46c0220a946c29c40b392628ccbeb21,
0x92b11a6c4290a94ecb15689ae1585502012814612c3d01f19096caba2f15a910258340264fc548391849245f15913a145e8b2520ad24782dc192cdc44b5b124bb940816000064b8098240d09d8366762aa0322a1490ca04334c24ca4c2e28b2f02451681400220c6f07b7f866866013504df4e7b34196bb49817f42a1d08fa84,
0xb5e5a6724088c10329341aa6200a358059e101e3640fa6509a9e80390864ea500eaab29426c2c9a31447784980027ae147780f140934c5008106378c43e76fa0c40a001026ee40b0002fc0340c873210c9d4a01d5565284d859000dc0400966d21f84a1a201e5f5b687411a0f4ab82009a808279e94607411908104058c53044,
0x8396ec5780013d70a3bc4588b3581209302503a0ed168a65081183a08d6d8f15bc0df2a42a8a83652490c0be37108e1280d81a6c83703996b4ae711158f44de99da52774d80e82fb240b8dacb38a56e2ecdc585d6d40e5bb15e2d22913eb231e206cfc8511020b94884712e1b9538832b60bdb41f30fe0b54785a12a1315287f,
0xaab0d8a5002108006841af12486006c0d22b1e89b01d05c6d659c4b8003f20443a8591f09602aa8408c1200807401a541b297c6e211c250732d695ce21531be9b01d17f286de5e285c6d6db84c36d19a59c4b81000403c5010864ea500eaab29426c2c9a314456c179e101e3640fa6509ae1820a7a00ee01371aa6545a45236a,
0xa5921854c6fa2c07656ce901c04a14c9492717698c3fb6915ea90260002a2495bc37e12a28122189010df4188814fa62d268831089f0060f0052aac3629400842001a106bc7d8a40006e07e40881511a084ce26f33e09c4a8af33440c4b9776fe2adb40bb0300009302502eee40e83b024005168a602abed420462fe854d0823,
0x82112e5844a8a03389bccd1036fe2ac0c00002eee40900102a235bcbc56da1adc38986de3c8bf00d0ea16564ad42490c0a83652f8dc40d81a08e1283996b4563d12ba7a4d80e82e36b2ce25dc026e354ca9b8bb3716175b50396ec578b48a41e00a4d082321000d0835e3f00887788b328410fb1480004f5c281114415424010,
0x97f14a0007880f2fa05dbe18824a545bc0a902054c6f8490aa56ce925921814c94a2c07698c2d01c04aa38169271761f80bb697ce618608001e203c0bb7c310494a8b782fe295b585d6c659cb986158c5bca396d2a65ac80293122aa42127c018000b40f101e02c5002133e09cce26f12e584cd103000dacd00946fc1641399e,
0x80027ae144a12533c1743a8aa0960d009a4515a4fc0e22e1905043381e1460e4de9292c6d4c6d92b4d80180a0236200245fb512bed7969802024724088053e03040cb4583e935821431e2dd8af35c1a46b02400027a3649382006cd19aa05314a74829b152b437db40bb2a4040930250921540e83b4b23e1168a65081183a00d,
0xa2e12e6b9ab1922a4040249326f02a4c4808102200c5a4d1062113e00c6fa0c40a001026ee484003420d79b8bb37161740b0000322adbf05934208db50392f854406009016281b79f56f6160a18f16ec578b79472da54cb59002d229007002022288a836508e1292ba7a1e00a4fc0221de22c8199a328410fb14820a59c76901,
0xb49354d1d72b631a2d8564b4b1b8d949334d7621343a8370a6084e836712497517a4738a8c4d835a118a788b08e070a3c6719906e6581b07f48e2444d08d10e61c38b3711249812985132d09d801d07660c5832810c8b45318116ecd065a8408c5fd0aa791e61a47c971384a953919b4de674108d73127802a0d863e9912faa7,
0x8670941001c9bd06e6a0aa83d6a636cab82000c050ac89d0122fc28b1309e39c269cc68eb95aa9e16c2418a18f16ec5780013d01a364a995a6bed20529f8466ce41126c07019c95163280070940a327c04c0f8c806a12d1795548ac092d07a094100aa83d180c6cab8204983ecac89d4c63a0ad9d20a629428b1309e39daa9e1,
0x8f12de51cb69532d6401823af63c2c4c4808102200c5a4d1062113e00c1e00a4cda6f33a0846c31f4c897d53a2e12e6b9bd8586fa0c40a001026ee40b0000322adbf05934208c84003420d78fc0226e2ecdc585d2d22907788b6d40e5bb15e3284114d94d3ec520829670004f5c289424a678b30ba0260d42593f03891581141,
0x8a9410d7969b144127240895b3a4008092fc3be3040cb2c29e14e150050ae1f80ba4d21c070ba3697ce61860a2c3ac5f806a8523e1d45515202096546849264de054b1017a541b2b1d1c811c253031509bd33a574f4d58c930f22217d9205c6d690d31033480284c43804dc6a99517c2a20300480b140dbcfa80e00404451143,
0x8200a276827a30494185240c217c0541c06738c1d0ab03d2800702687506e14d2e93d48e2411803214816cd784414e6399c9386428dd9a8862a81009f0133580a194bb00961e81a84b14613da18894b686922a1945e52d9b0875383e84603632e0e0cc83712264c4788c6b6249b33b1698499b20dc694345b11aa690294d8852,
0xb7d06205000813772dc5d9b8b0ba62d268831089f0061670e805800019156df82c9a1046da81c97c2a20300480b140dbcfa80e0040445137b0b050c78b762bc5bca396d2a65ac80108006841af0f00527e0110ef1165a4521de1267d8a400027ae144a1251548c43a00d4dc0ccbf9140bc018001681e2424be8172ce1d04e958,
0x8581e00a4fc0221de22ca18f16ec578b79472da54cb59002d2290fb1480004f5c2894100050048da00e3619d08e5e635c5f015646830e315d66e22493025684ec00e83b650219168a666832d420463920443a00d182064bfbe749a0d5b41f34c40146b00b3c203c6c81f4ca4616d25654c1b84b02733c2e97728131202040880,
0x8a06de7d407002022288c5a4d106210840034f80310835e1e00a4fc0221de22db8bb3716175b50392863c5bb15e6f6160b79472da54cb59002d2291060c320a59cfb1480004f5c28aa03406a1822b1e84945526c074171b59670e805800019156df82cb6a07268411908006841af17c2a20300480b140dbcfa80e0040445137b,
0x9506ca06c0d0470948ac7a32128095d3d3563249b01d337112171b5ad82b6d09d80490aa0741d9670e8bb940b2810c9647c22d14c05800334196a10230197501d006814002d79698d863e5fde98135ea56ce91c90229912fb7d39414c948c1032a9d171890ec98c3fa4d34025cd71871dca902619f2162504017c2a20300480b,
0x81c09a1d41b8534ba4f5238904600c85205b35e110aa04027c04c5398e0961e81a84b6724e12d95548a2b59630e45c3200f0a325258cd88522569b054a05046c4010b515e048da895f004048029f068a41dad8926ccec4ac89d698498289da6c8371250616943445f0156b8349b11aa38c574d6048690294930252a404092430,
0xb7912c425be880062df1e9814002dc5d998716c04ddcb8b5f268c3c10800668411a106bc3bc28b804dc6a995169148e08751c90223040ca4d06a988029942080009e81759035cbf9f90ba3d9b538d1b003dc10ea3c002ce48111ae014608194c61fd269a06ec579c28aa3bc24c0013d54a0e518248184138100380ce5581e940,
0x8aa7009b8d532a2d2291af2d37043a8e4811182065268354c4015bc0df1020b94884712e1b9538834f401cca1040004f40b85d4c85686b9535e85fc77b872122185a80c012db4b100b15cdfc452dc192e29d989801cdc0189a0614e01371aa6545a452095098a941caee5020500081377268c7089b72ea500200027a05dc1af4,
0xb14412244c988f1181451a2fc29cd6c4930c31ac6071b66762c012cb4c24cc405eb641b8c747234a4eec0c5400e00466d378111300280499d042dbc2180d16a67c13b892ecdb46f1a118c2092698a0106200b9867a6df44001400204ddc9431e2dd8af095098a941cb0475ec7858b0f2221fc16a8f0b4008090050aeda44f385,
0x8a470a2a977281624158be3710e611541a98592b50a836508e1292b9c44d80e82e36b3ec520ef0930004f4928172ccdac2209048c14d1803206c0705205b28219cd784407230853881492221199e94bc188270202acaf09f0133580a02587a06a12c5184f4b686922a1945e52d4e0fa1180d8d885232e0e054a083320dcac89d,
0x80f0f6dc5d9b7c7a6c0867ade0f2e2de218702e268a5189010aa80e98b0ee418ffa9564e8440190910c2041729108ee1820a7a00e3b8111f90bade06f97e01abd49b9520201d4232d9366124d8a8514cb94d0a2c0760080901c04a1fc168050ae49c5da8f0b4da44f26200a3580595b05e9958f9e101e3647b3804dc6a995169,
0x8f005225c3717e01a7e0112a72301d4230ef5389900fa8514c36007a2c0767800581c04a35c0292717698c1ab694ba9300c8c00227207538371adac222c95a85f1b89506ca1cc22847094a0d4c2573889b01d05c6d6dd8af095098a941c9f62907784980027a4940b9660a42d4060096da178058d6712380090010200080a831,
0xb8913e048008150627d8a40006e0e1cc437d2121e8139a104625c371f8044a9c8c0ef5389900f9f62900016419f1b2174088c14ba7207538371adac7b0d801e780058d713cdd8af3851547784980027ada4223b36e00c5c588a6f8f4dbf10330e438cda6f3169340a00133a08441884026ee4cf82721000d3e00c34208d0835e,
0xa6200a35805a6563e784078d90ba67810ac95a8671379506cadc5d999a20611c2538b238dfc55b5b21095ce2018000d58c926c07405c2905c6d65f80696700c1d42305f066a145326f1708b01d81c04add8af1aa654254262a50725f1b887308aa0d58127176da4221691487d8a41de1260009e9250f6260080026de10c079ca,
0x85d0749b47a22a03406a181250f67784980027a3bcc29a10760c0e235538e0545f88e17a5bcd532a2d22900013d390ce81280201e9dc0893a6962d04d14a5540754ab272121e9be3d330e05cc48081020b94884770c1053d0071dc088fc823316318d002754e8b9b538d12e899c10ea6bcb4ce48110fe0b46081951e16926835,
0x8c61020b83f82d51e168d18e1712a15b79f56f61617c8ed210c9d4a01d5565284d97964c2c99f0ca6443699d0253920446081949a0d5310051ac02cf080f1b2a7164a782a4040248554b24b5370332a0d942384a4ae3f00401400ea793284d54e20d488474f401d991f72d64016f8955d64642f0062d22900700202225cb336b,
0x85035c16d3c8f30d23e4b89c22de51cb69532d64000101200a15db48447009b8d532a2a4040248554b24b5370330bc018b336b0ba0e9368f42d2290a836508e1292b8fc4540680d43024a1ec769010004f46b80b5ba5605204c35a149d72e11b2be842aed40e0580007c0e00500081923861c0b8135dce29d9989010dc05c98b,
0xa9403aaaca509b2f2b7c4aaeb232c985933e194c886d33a04a724088c10329341aa6200a358059e101e3654e2c94f0548080490aa96496a6e066541b284709495c7e00802801d4f26509aa9c4185e00ca4423a7a00ecc8fb96b2005a45200e0040444b9666d61741d26d1e88a80d01a8604943d9942087784980027a3bdbe050,
0xbe8684ec16e21e650399760d9028005703ae01402409bb95f4214068b53369bc0b0006da378ce8210322ac4124d33e09dbf059314020d083b31005cc207130cf4ca18f1354ca84a84c54a0e4bf00d0ea11942a4a2f8dc439845506ac0938bb6d21104082e12e1b9bc0df2b60bdb53566ec5783f82d51e1697c8ed6802cc84327,
0x92d4dc0cc2f0062ccdac2e83a4da3d0a836508e1292b8fc4540680d43024a1ecb48a43bc24c0013d1de04c612491100e033a5e0c45000e04e0404f80995607a0d4259540809145684b6f08b8278a7422288141af50c6b42904d0ea0dc298a506497517a4738a8c4d829e22c2381c19906e6581b0911342344395913acdc44851,
0xb7c0a042193a9403aaaca51a31c226cbcb26164cf8653221b4ce812b821d4724088c10329341ab1929c98802b781be0200a0d601656c178970dc01d4f1e101ea9c41a9108e994268d95389e803895098a941cafd36ac24c00020240142bb69088e01371aa654cc8fb96b200b7c4aaeb2320380101112eb253c1520201242aa59,
0x8231e00a4fc0221de04d64a782fc034a90100ea1182485550a9292c92d4dc0cc2f0062ccdaca83650ba0e82384a4da3d12b8fc4540680d43024a1ecbe3710e611541ab024e2edb484412a131528392d2291bb15e3bc24cfb1480004f40e00901a2d4058e36da5898015c6fe2298905602c0000c91c714ecc4c00e6e02e4d030a,
0x87f6e2ecdc5af97043a8e481118206526835700094ca10400098cd0387212629be81a23a50c0d000076081b3941040000a181a4dc6a80d000700095b313f026000a08204e04f40e0003540697893d0380009f81300a98c1a8d60169300c9e101e300088d90ba7207519e042e0dc699c4dedac2c99a206dfc5581800005c8a1a1,
0x8c10329341aa6200ae00129942087d8a40001ae0347737c5200e4cea42078a10230320541d00693a6c25f1b883107c1ccb5a4135e9b01d05c6d659ca1016000064bb97f7a661c0b98901020417291722784c487f05aa3c2d26200a62d268831089f00613d0380006b8f1212df04b82805c200042917226203d096614254262a5,
0x93d038414b3b8004a7d8a40001ae035b68ee0765143a00d2fef4cbe16530e05c3506d3120213d07e1020b932b1f1b2150f09890fe0b54785a316934418844f803153a2e01c0080888d02800409bb902c0000c8ab6fc40ccda6f33a084cf82712e0a07802912a1315287f21000d0835e6e2ecdc5af934208cfc0227043a8e4811,
0x8763102504005f5200e403014012209b5a5f6f6f18070026de10c0888d7125a80a001608ebc09bb963c2c40b0000322adbf1033369bcce82133e09d53a2e12e0a1be81a316935b8bb3106211c5af921000dc306b4f8030d0823420d78780293f008932b1f1b2150f098912a1315287f7043a8e4811182065268354c4014ca104,
0xb612f8dc41883e0e65ad20aa04d80e89e81c0003bc8497e0ba0d81c19906e6581b09126a2347d2a133ca74a5a4809c8b8640bc06023c8b01e1467111fa9f3604a4560bb38c8c0191af2e4291fe9c702a2fc88316302bf8db31017ac74722c53b26b0243031504997630f2229b01d05c6d659c8a17e16e6005818213261038986,
0x9890fe0b54785a7043a8e48111820652683554e20cb882b2e6090348344f218d310054fac8c7881b3f21444082e52211d3d00720e1f50802627a071072013ec520000d76da3bc84b7c0704092003e504114183610e4dc49d82a2fa0341983c0ea8c5219ea4dc0cc9e81c0003bc8497e0be0dccea42078a10230320541d00693a,
0xa4809c5b00b0bc06018c341c447e9cc8b8bb38c8c0190a47fa71d6f16a43e0180a009104dac20b8778cde84e16800c17c1b9666d61741b16f01419c93b6f086e2433371766e2c452c53b26b024016000498a201975adf8b100e0045fde9814002260900115fc61c0b81384caa032189010a4c2e18b49a20c6f26563e3642a1e1,
0x9850e06003487d7b61eded0775ec1e57b9de1267700f00001a9f083aa830c5fc0a837766e2c45370062058000140020645581384cdf8b129372c260071a0614df01c1a31c226dcba94008254262a50fee08751c90223040ca4d06a98802a7d6463c40d9f90a225c372a71069e803a0e402e00128001aedb47790906c6c832018,
0x8760d2a1cab1813068b86424809c078518bc0604a4561c447e6bcb90bb38c291fe9b112c71c0a8bf220c58c0afe348b14ec9ac090c692c1265d8c3c88a6c074171b596712e0400100f0700180a009104e087513d038000e40ef2feb7d819846d404c8dafe348b68ad31a2dcbd89f93f026001c18ef5bec0db500f0701bcc106a,
0x8320545f1b893a6c21cc2283107ca0d4c2415409b01d13d0380007797e0ba0dc3807d40e61009aec178c0867ae075cb783cb120acbe842aee50205800019238dac1eb8a766dc04f8120020541b97e01a5f1b887539e1cd07a7d6463c40d9f90a2000e400d1de41d54389136619be840788e1820b8004a0007789b716dac1e8eb,
0x9c90223040ca4d06aa9c4186b11e5c4159730487e4288690689e431a6200a2041729108e9e80380e0040444b8001ae3bc8389b35ab10b3b6a02c6c832018490138b60161780c0318683888fd3991717671918032148ff4e3ade2d487c0700202225d4884754e20d3d007000990779ad58859c0396e088675420464840f03a00d,
0x811182065268354c40149e81c3bc24c003791ae0340c3712fa034399120ea4c1881255d82f1823af5c0eb98f0b15f42140017e02605c0a8303888fc5ec281767180c000148ff40ba8138e0557787917e1856f99f4964d9ab20d6646e43300a2dc111bd09c2d00182fa9e6ded6803014012209c3a844cac7c6c8543c2625c10ea,
0x97d01a4ec1507508c0cc1e28549490cf526e066178031697d6dfc5581800005c0a81200205433371766e2c1eb86082da80b1666d61741bb8413cb14ecb681766b0241262885fde9b7d08061c0b89a294624043880bcaa4912aa03a62c3b9063fea497029564e8440190906c2041729108e9e8038ee076db05a87f05aa3c2d1c9,
0x8ef6da0c1b897d1361cdcd812002054333880bcaa4901063fe264b110906c9f5919890ecdb1e28ee0443c40d9870e2e104f1f90466144cb6817668013983160498a20972ee6045b80a0120340c371766e2c8e19e0426713799a206dfc55895098a943fa6200a7d8a413d038001bc8d70325f80a9025041152003e0e4dc418361,
0x9850e01dd7a07d54c1e4fd07b464418ffaa9240424e509907e0380101112e599b585d0749b576127176da44f38578adb41827d6463c40d9f90a21fc16a8f0b49880280a0120340c18b22a6243b38913e04800815062dc5d9b8b238df1e997e02a778499dc03c7d8a413d038001bc8d7032618778323fe4241b1070bc0006bb88,
0x85912c09c840034f8030d0823420d787802933c084ce26f33440c4a84c54a1fd3100500035dbf1893f20557626c07449c5d85c6d6da44f16712ee15e2810004db43580f394e1c0d10800668411a106bc3c0149f80443bc1918b22adf1e99890ec98802b71766e2c8e17e02a4f40e1f6290001bc8d70326180f06a3061bcc0069,
0xb1d1c8be476b03150b7ccfb0f2da0380101112e599b585d0749b57613d0380006b80b5c2c14419096dc054930030ce078631a004e628040970dc204172a7106a4423a7a00e3b8111f902a6200b98603c6781099c4de66881b7f1561fc16a8f0b4254262a50fe988029f6290001bc8d70320680418b49a205aeb7c05020c4236b,
0x98802e1f51626563e3642a1e13121fc16a8f0b4e08751c90223040ca4d06a0280480d030b81d72fa10ac11d7b1e16205800019034a9c419710565cc121f90a21a41a2790c69880288105ca4423a7a00e3541603b0403ac3913d038e00129014da001bc8d71de61c1940b5f85396c13763038d7a0ae6009656e21e6202f5760d9,
0x8ed6382f57c0d962296576a1e6026356ebe861a8d02822a4c03891ab181527d9259fb3622585f99638eb78b780a4ee4243381e00c050048826d6105c3bc66f4270070022d0018088972ccdac2e83a0040482f9284dabb00285724e2edb489e028005c2bc56de10c09bb96da0d9c497621000cd08c64201dc4124d3140214690a,
0xa7c30c41d5437024c04a05afc29cb609bb181c6bd057002024c00ae2dc1920142b89801cda44f1a31c2e15e289b72e6818536d06ca5002095098a943fb821d4724088c10329341aa6200a0280480d030bb940b120ac0580001903425c372a71069e803b7c7a65f8a2187064e001293d038001bc8d71de4988481e070c08722de,
0x92603cdb41b0006f235c77909024dc4be89b0e6e6c0900102a199c405e6d8f15c209e6d02ec930126e2ecdc583d13452954922554074831ff524b814ab270140240681802c0000c81a4fac8c7881b3f2144c487630e0c8003791ae3bdb59080400040989b02a0c5c209e6f8f4cbe11e6d04b8bf1443121d89e81c00035c05817,
0x865028005a6bb1026a99ac1e26ce2483e0706b42d0c20136944e8bf0376ac6482e36b2ce25c0800201e0e1810cf5bc1e44d14a5524895501d6d6080831ff524b814ab27212048c38324fac8c7881b3f2145c10ea3920446081949a0d531005014024068185dca058905602c0000c81a3bc24c003791ae3bc0f09e6d02edc2bc5,
0x97e2dc5ccbf9143369bcb30e933a08430aa40cea94b40a033e09c0700212e0a00888d6fa0c40a0016e2ecc09bb955210949891716be4840034f8030d0823420d78780293f00887781e02c0000c81a014024068187043a8e481112a130348341820655287f4f218d268354c4014f09893bc24cca104700094fb148000de46b812,
0xb8b12a0c9d420c1860004a8150320b13e1f4092001550112120543e82a4a67d024800212aa8078130fa0896e1f20c0001550112120543d82054a778498001e202d5429201e19c0f1d927a0700012758a0742f9052ce00040291034088fb1480003b8fc00b016778498003c03580c02a27a0700013b06404c159734505c00506b,
0x86703c5a050293122aa42127c0185cd1406b3909900f8d801e000789e101603c0e14427a0700017e24c124e51f62900008480f310dc1be8405d84f40e00024c9b412b0a700094001a0212259c18946fa0ed359f20c07d8a40006e003cc41096fa1f01c2f9700094ca104000681c1b8b06ea0c9e81c00054893036790e0012800,
0x81e0426713789515e66881b7f15606000017772da05d8120024981281503c9b01d05c6d661ca496712e62d268831089f0060f005242001a106bc67c138970dca9c8c1a1046000fca65022080379820d4614381800d21ec1007760c1e58487d0545f886aab0d8a5002000212044c301503c028b71732e20acb30e90d29ec30aa4,
0xb710bc018be87400005c789092d059c1619d4840f14204606404c3a00d274d84be3710620f83996b4826bc001092fc9b41526f33a084cd10312a0b1bf8ab0006780a819044ecdc591c6e00e00c0006f8bd43e82202eee55586c528010c48081020b94892f316934418844f80307802921000d0835e01c008088200007e532813,
0xa7c0183c014908006841af0160000641101400204c0f19f04e25c372a7230684118003f2995c3b700540b0b336b0ba0e93682a2d229cb7b2f6d02ec9304921000d0835e2e68a0359c81e00a40b0000320880a001026078cf82712e1b95391834208c001f94cade8bf0426c24ec0983107c0cc1e24120490cb4a8208a9b819872,
0xb6b2d23a4c48081020b94892f316934418844f80307802921000d0835e6fa0c5b8bb37160b00b000032088cf82712e1b95391834208c0a001026078001f94ca5981926f33440cce8216fe2284a8320006780bb8b0580e9368250b8dac938bb2ce451b4be72fc109bdbc66de10dc48666fa0c4c48081020b94892f31693441884,
0x8220280040981e0180240581c01c0080882033e09cc480812e1b84082e54e4614892f4c807c6c00f34208cc5a4d1062113e00c1e00a484003420d78001f93c2109b093b0260c41f033078905e124333a119b2a8408c5445487401a49177926092000788d931003c0bb7c6f05f8be825176da5f392604a5f82126c074dec2c05c,
0x908006841af26563e3642a095098a943fb71766e2c1bb821d4724088c10329341aa6200a3580c1e1084684119f80160007700f2fc07180a4207812008032026541b293a6c211c2503107c95c96241204a08228726e25f4129531be56ce905362ada05d9260925fc8a166064de45ab6d0d6e1c1537d062dc5d9b8b05805800019,
0x908006841af1a30f01fc16a8f0b4254262a50fedc5d9b8b06ee08751c90223040ca4d06a988028d6030784211a10467e0058001dc59c0617e02c000cda6f0140243506d032088ce82101a0e53d07e028004cf82754e8b94881a026bd44b828102251be8383121d83ea9530e1c4c28993062c0c08b7316934418844f803078029,
0xa6501606cfc80b0003c40d0243f202c0017300e01c770150009e8060511dc054001f90164f12103c4b0154190130900409d3612a0d941883e08e129209af4ae9e93603a0b8dacb380c2a637dbc8121ac060ad82f3c2108780293f002c000ee02a101be0283120544b0736fe2ac0c00002e4503aa152fc0700700202225c78029,
0xa62030001528210b49880c00051e08031a620300013c81c06a9880c00049a048090d6034001bc80500a3580d0004c40600c1e10380006b01a05e7840e0002b603c078d9034000f081c0dca9c0e00012e06c172910360004081f03e994058001b2069918f10340013e81e1069e80600054e07023a7a0180014881b09a9e806000,
0x8150005fdbe9886e003c1089e1ac069b4011000e10100ea3920840038203a07493020000b14090bb24c08000368022120930200006b00382b2e601c348120005c402811182014001c90420d8a98180004981004c54a084000950380b5478200001fc0c8344f20700006902406526812000304028df2b603dbc80500054c0c07f,
0x80e046000bfb7d3100080101102e0000702312e5981100002205db585d02e000b30222789602aa4207812008032026541b293a6c211c2503107c95ce22415409b01d1530303b80a8000ba05c4daa9240418ff89907e4242017c23c62c8a98702e0280480d142db41838913e04800815062e10103680229f40f07f0323580d0ee,
0xbe76fa038a981801c08c4081f6d00443f81912e06c4a81c704075c20204f40300017f0ce0081d908006684632100ee628041880042040fb8203a25c0d895038000bfb7d01c059b583d20c1704d0e1524190d100e552480d0037132f25c53b31061f1b8021316454b302235801d628121dc0546b01a4fa079c101d2b603dc2020,
0x93b0261242a83307896496a433d49b8199530303b80a8000be025b295102011cc1049346c30c6ae8368c012cadc43cc405eaec1b2c74722f91dac0c542df33ec3cb6b6f086e24bb00a01203450b6d1bc20926ae075cbe842b0475ec785881400204ddc81600006439b71766e2c1b9a30f06846307542a42001a100ee62804188,
0x8b0302008001830062dcbf809000604013c670c105b78436d4209c497621000c040143423190807700e110c50082de028c43e70ce009be80e6f4018770157040753d00c35801d628122cc0893280b10207cb88056d00440017f012270b88052d00580037a00c018b30220be0240016802c5ed2b04a4800f823365060d84a8810,
0xbb3716f244c1205501914985c20e1f508026708080ad80f4fa078418020004240a80502802441007088dac2096f014e1de306724e5fc0480e046de80317100a994058ee02a598112c50246b003b8203a00084b6e02e00c3e18b0060004180222a6240100031600c3b187006000c48020e26140100030e00c4c983006000c2802,
0x872002001410026e25f4010000e40040697f0121d4008002fa008bda4007c958250306c2119b293b026544080330781242aa4333a96551a8408c54c0c1060000003a8013fe4240100020c0000001200205402aab0d8a50020002120080697c6e21d5410736d40381197f01200084aaa02600001b6f086058003890cc065d6b71,
0x127896000a420040000003c06400000242004154240020009600081327400400032000040a98182a000000048004d84188020004e800b6508e004001500000f9208000000c40104a4ae00c0004700240941002000904002d720c0003900100095c01845]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

set_option maxHeartbeats 0 in
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (243044846296629247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  mode_c_lower_anti fn permPi (by omega) (by decide) (by decide) (by decide) (by decide) p0 q0 (by decide) (by decide) (by decide)
    p0' q0' (by decide) (by decide) (by decide) rows allowIn allowGate symPairs
    inWits (by decide) modWits (by decide) (by decide) unsat

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [12]] 13

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_77136__k8

theorem PEqualNP.Outside.V_meta_77136__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (243044846296629247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (243044846296629247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77136__k8.upper, PEqualNP.Outside.V_meta_77136__k8.lower⟩
