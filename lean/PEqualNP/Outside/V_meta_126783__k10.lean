import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_126783__k10.Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace ElevenGateFamily
def Exact (n : Nat) (f : (Fin n → Bool) → Bool) (k : Nat) : Prop :=
  HasCircuitSize n f k ∧ ∀ s, s < k → ¬HasCircuitSize n f s
end ElevenGateFamily
namespace FreshGate
def pin (useAnd a b : Bool) : Bool := if useAnd then a && b else a || b
end FreshGate
namespace InputWiring
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity ElevenGateFamily
variable {n m : ℕ}

private def wire (p : Fin n → Fin m) (i : ℕ) : ℕ :=
  if h : i < n then (p ⟨i,h⟩).val else m + (i - n)

private def renameGate (p : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wire p)⟩

private def renameCircuit (p : Fin n → Fin m) (c : Circuit) : Circuit :=
  ⟨c.gates.map (renameGate p), wire p c.output⟩

private theorem readWire (p : Fin n → Fin m) (x : Fin m → Bool)
    (tail : List Bool) (i : ℕ) :
    (List.ofFn x ++ tail).getD (wire p i) false =
    (List.ofFn (x ∘ p) ++ tail).getD i false := by
  by_cases h : i < n
  · simp only [wire, dite_eq_left h]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · simp only [wire, dite_eq_right h]
    rw [List.getD_append_right _ _ _ _ (by simp),
      List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp

private def step (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]

private theorem trace (p : Fin n → Fin m) (x : Fin m → Bool) (gs : List Gate)
    (tail : List Bool) : ∃ more : List Bool,
      (gs.map (renameGate p)).foldl step (List.ofFn x ++ tail) = List.ofFn x ++ more ∧
      gs.foldl step (List.ofFn (x ∘ p) ++ tail) = List.ofFn (x ∘ p) ++ more := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, rfl, rfl⟩
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    simp only [step, renameGate, List.map_map, Function.comp_def, readWire, List.append_assoc]
    exact ih _

theorem rewire_ops (q : Fin n → Fin m) (g : (Fin n → Bool) → Bool) (c : Circuit)
    (fit : FanInTwo c) (computes : ∀ x, c.eval (List.ofFn x) = g x) :
    ∃ d : Circuit, FanInTwo d ∧ d.size = c.size ∧ d.gates.map Gate.op = c.gates.map Gate.op ∧
      ∀ x, d.eval (List.ofFn x) = g (x ∘ q) := by
  refine ⟨renameCircuit q c, ?_, ?_, ?_, ?_⟩
  · intro gate hg
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    simpa [renameGate] using fit w hw
  · simp [Circuit.size, renameCircuit]
  · simp [renameCircuit,renameGate,List.map_map,Function.comp_def]
  · intro x
    obtain ⟨more, left, right⟩ := trace q x c.gates []
    simp only [List.append_nil] at left right
    change (renameCircuit q c).eval (List.ofFn x) = g (x ∘ q)
    rw [← computes (x ∘ q)]
    change ((c.gates.map (renameGate q)).foldl step (List.ofFn x)).getD (wire q c.output) false =
      (c.gates.foldl step (List.ofFn (x ∘ q))).getD c.output false
    rw [left, right, readWire]

theorem rewire_size (q : Fin n → Fin m) (g : (Fin n → Bool) → Bool) {s : ℕ}
    (h : HasCircuitSize n g s) : HasCircuitSize m (fun x => g (x ∘ q)) s := by
  obtain ⟨c,fit,size,computes⟩ := h
  obtain ⟨d,hd,sz,_,eq⟩ := rewire_ops q g c fit computes
  exact ⟨d,hd,sz.le.trans size,eq⟩

theorem embedding_size (q : Fin n → Fin m) (r : Fin m → Fin n) (inverse : Function.LeftInverse r q)
    (g : (Fin n → Bool) → Bool) (s : ℕ) :
    HasCircuitSize n g s ↔ HasCircuitSize m (fun x => g (x ∘ q)) s := by
  refine ⟨rewire_size q g, fun h => ?_⟩
  have hi (i : Fin n) : r (q i) = i := inverse i
  simpa [Function.comp_def, hi] using rewire_size r (fun x => g (x ∘ q)) h

end InputWiring

namespace PhysicalRestriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev St := Bool ⊕ ℕ

def sv (nv : ℕ → Bool) : St → Bool
  | .inl b => b
  | .inr j => nv j

def simpAnd : List St → St ⊕ Gate
  | [] => .inl (.inl true)
  | [s] => .inl s
  | [.inl b, s] => .inl (bif b then s else .inl false)
  | [.inr j, .inl b] => .inl (bif b then .inr j else .inl false)
  | [.inr j, .inr l] => .inr ⟨.and, [j, l]⟩
  | _ => .inl (.inl false)

def simpOr : List St → St ⊕ Gate
  | [] => .inl (.inl false)
  | [s] => .inl s
  | [.inl b, s] => .inl (bif b then .inl true else s)
  | [.inr j, .inl b] => .inl (bif b then .inl true else .inr j)
  | [.inr j, .inr l] => .inr ⟨.or, [j, l]⟩
  | _ => .inl (.inl false)

def simpNot : List St → St ⊕ Gate
  | [] => .inl (.inl true)
  | .inl b :: _ => .inl (.inl (!b))
  | .inr j :: _ => .inr ⟨.not, [j]⟩

def simpG (op : GateOp) (ins : List St) : St ⊕ Gate :=
  match op with
  | .and => simpAnd ins
  | .or => simpOr ins
  | .not => simpNot ins
  | _ => .inl (.inl false)

def okG (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

lemma simpG_inl (nv : ℕ → Bool) {op : GateOp} (hop : op = .and ∨ op = .or ∨ op = .not)
    (ins : List St) (hl : ins.length ≤ 2) (s : St) (h : simpG op ins = .inl s) :
    op.eval (ins.map (sv nv)) = sv nv s ∧ ∀ j, s = .inr j → .inr j ∈ ins := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;>
      simp [GateOp.eval, sv]
  · rcases a with (_ | _) | j <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;> simp [GateOp.eval, sv]
  · rcases a with (_ | _) | j <;> rcases b with (_ | _) | l <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;> simp [GateOp.eval, sv]
  · simp only [List.length_cons] at hl
    omega

lemma simpG_inr (nv val : ℕ → Bool) (st : ℕ → St) (hw : ∀ a j, st a = .inr j → val a = nv j)
    {op : GateOp} (hop : op = .and ∨ op = .or ∨ op = .not)
    (l : List ℕ) (hl : l.length ≤ 2) (g' : Gate) (h : simpG op (l.map st) = .inr g') :
    okG g' ∧ (∀ j ∈ g'.inputs, ∃ a, st a = .inr j) ∧
      op.eval (l.map val) = g'.op.eval (g'.inputs.map nv) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [simpG, simpAnd, simpOr, simpNot] at h
  · rcases hsa : st a with (_ | _) | j <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot, hsa] at h
    subst h
    refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa]⟩
    intro j' hj'
    rw [List.mem_singleton] at hj'
    exact ⟨a, hj' ▸ hsa⟩
  · rcases hop with rfl | rfl | rfl
    · rcases hsa : st a with (_ | _) | j <;> rcases hsb : st b with (_ | _) | k <;>
        simp [simpG, simpAnd, hsa, hsb] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa, hw b k hsb]⟩
      intro j' hj'
      rw [List.mem_cons, List.mem_singleton] at hj'
      rcases hj' with hj' | hj'
      · exact ⟨a, hj' ▸ hsa⟩
      · exact ⟨b, hj' ▸ hsb⟩
    · rcases hsa : st a with (_ | _) | j <;> rcases hsb : st b with (_ | _) | k <;>
        simp [simpG, simpOr, hsa, hsb] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa, hw b k hsb]⟩
      intro j' hj'
      rw [List.mem_cons, List.mem_singleton] at hj'
      rcases hj' with hj' | hj'
      · exact ⟨a, hj' ▸ hsa⟩
      · exact ⟨b, hj' ▸ hsb⟩
    · rcases hsa : st a with (_ | _) | j <;> simp [simpG, simpNot, hsa] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa]⟩
      intro j' hj'
      rw [List.mem_singleton] at hj'
      exact ⟨a, hj' ▸ hsa⟩
  · simp only [List.length_cons] at hl
    omega

def ostep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun a => w.getD a false)]

def sstep (m : ℕ) (acc : List St × List Gate) (g : Gate) : List St × List Gate :=
  match simpG g.op (g.inputs.map fun a => acc.1.getD a (.inl false)) with
  | .inl s => (acc.1 ++ [s], acc.2)
  | .inr g' => (acc.1 ++ [.inr (m + acc.2.length)], acc.2 ++ [g'])

lemma difP {α : Type} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬p → α) : dite p a b = a h := by
  simp [h]

lemma difN {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a : p → α) (b : ¬p → α) : dite p a b = b h := by
  simp [h]

lemma getD_big {α : Type} (l : List α) (d : α) (a : ℕ) (h : l.length ≤ a) : l.getD a d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma getD_snoc_lt {α : Type} (l : List α) (v d : α) (a : ℕ) (h : a < l.length) :
    (l ++ [v]).getD a d = l.getD a d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_snoc_eq {α : Type} (l : List α) (v d : α) (a : ℕ) (h : a = l.length) :
    (l ++ [v]).getD a d = v := by
  subst h
  simp [List.getD_eq_getElem?_getD]

lemma getD_snoc_gt {α : Type} (l : List α) (v d : α) (a : ℕ) (h : l.length < a) :
    (l ++ [v]).getD a d = d :=
  getD_big _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)

lemma getD_fn {α : Type} {m : ℕ} (F : Fin m → α) (d : α) (a : ℕ) :
    (List.ofFn F).getD a d = if h : a < m then F ⟨a, h⟩ else d := by
  by_cases h : a < m
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [difN h]
    exact getD_big _ _ _ (by simpa using h)

lemma ostep_len (G : List Gate) : ∀ Y : List Bool, (G.foldl ostep Y).length = Y.length + G.length := by
  induction G with
  | nil => intro Y; simp
  | cons g G ih =>
    intro Y
    simp only [List.foldl_cons, ih, ostep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma ostep_length (w : List Bool) (g : Gate) : (ostep w g).length = w.length + 1 := by
  simp [ostep]

lemma ostep_lt (w : List Bool) (g : Gate) (a : ℕ) (h : a < w.length) :
    (ostep w g).getD a false = w.getD a false := getD_snoc_lt _ _ _ _ h

lemma ostep_eq (w : List Bool) (g : Gate) (a : ℕ) (h : a = w.length) :
    (ostep w g).getD a false = g.op.eval (g.inputs.map fun a => w.getD a false) :=
  getD_snoc_eq _ _ _ _ h

lemma ostep_gt (w : List Bool) (g : Gate) (a : ℕ) (h : w.length < a) :
    (ostep w g).getD a false = false := getD_snoc_gt _ _ _ _ h

def Inv (c0 m : ℕ) (A : Prop) (Y w : List Bool) (S : List St) (G : List Gate) : Prop :=
  Y.length = m ∧ S.length = w.length ∧ c0 + G.length ≤ w.length ∧ (∀ g ∈ G, okG g) ∧
  (∀ a j, S.getD a (.inl false) = .inr j → j < m + G.length) ∧
  ((w.length = c0 + G.length ∨ A) → ∀ a j, S.getD a (.inl false) = .inr j →
      w.getD a false = (G.foldl ostep Y).getD j false) ∧
  (A → ∀ a b, S.getD a (.inl false) = .inl b → w.getD a false = b)

lemma inv_step {c0 m : ℕ} {A : Prop} {Y w : List Bool} {S : List St} {G : List Gate} (g : Gate)
    (hg : okG g) (h : Inv c0 m A Y w S G) :
    Inv c0 m A Y (ostep w g) (sstep m (S, G) g).1 (sstep m (S, G) g).2 := by
  obtain ⟨hY, hlen, hcnt, hok, hval, hw, hc⟩ := h
  have hnl : (G.foldl ostep Y).length = m + G.length := by rw [ostep_len, hY]
  have hol := ostep_length w g
  unfold sstep
  cases hs : simpG g.op (g.inputs.map fun a => S.getD a (.inl false)) with
  | inl s =>
    dsimp only
    have h1 := fun nv => simpG_inl nv hg.1 _ (by simpa using hg.2) s hs
    have hsj : ∀ j, s = .inr j → j < m + G.length := by
      intro j hj
      obtain ⟨a, _, ha⟩ := List.mem_map.1 ((h1 (fun _ => false)).2 j hj)
      exact hval a j ha
    have hA : A → (g.op.eval (g.inputs.map fun a => w.getD a false)) =
        sv (fun j => (G.foldl ostep Y).getD j false) s := by
      intro hA
      have hv : ∀ a, sv (fun j => (G.foldl ostep Y).getD j false) (S.getD a (.inl false)) =
          w.getD a false := by
        intro a
        rcases hsa : S.getD a (.inl false) with b | j
        · exact (hc hA a b hsa).symm
        · exact (hw (Or.inr hA) a j hsa).symm
      rw [← (h1 _).1, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact (hv a).symm
    refine ⟨hY, ?_, ?_, hok, ?_, ?_, ?_⟩
    · simp [ostep, hlen]
    · show c0 + G.length ≤ (ostep w g).length
      omega
    · intro a j ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        exact hval a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        exact hsj j ha
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hP a j ha
      have hA' : A := by
        rcases hP with hP | hP
        · exfalso
          have hP' : (ostep w g).length = c0 + G.length := hP
          omega
        · exact hP
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hw (Or.inr hA') a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        rw [ostep_eq w g a (by omega), hA hA', ha]
        rfl
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hA' a b ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hc hA' a b ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        rw [ostep_eq w g a (by omega), hA hA', ha]
        rfl
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        rw [ostep_gt w g a (by omega)]
        exact Sum.inl.inj ha
  | inr g' =>
    dsimp only
    obtain ⟨hg'ok, hg'in, _⟩ := simpG_inr (fun _ => false) (fun _ => false)
      (fun a => S.getD a (.inl false)) (fun _ _ _ => rfl) hg.1 g.inputs hg.2 g' hs
    refine ⟨hY, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ostep, hlen]
    · show c0 + (G ++ [g']).length ≤ (ostep w g).length
      rw [List.length_append, List.length_singleton]
      omega
    · intro g2 hg2
      rcases List.mem_append.1 hg2 with h2 | h2
      · exact hok g2 h2
      · rw [List.mem_singleton] at h2
        rw [h2]
        exact hg'ok
    · intro a j ha
      show j < m + (G ++ [g']).length
      rw [List.length_append, List.length_singleton]
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        have := hval a j ha
        omega
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        have := Sum.inr.inj ha
        omega
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hP a j ha
      have hP' : w.length = c0 + G.length ∨ A := by
        rcases hP with hP | hP
        · left
          have hP2 : (ostep w g).length = c0 + (G ++ [g']).length := hP
          rw [List.length_append, List.length_singleton] at hP2
          omega
        · exact Or.inr hP
      have hev := (simpG_inr (fun j => (G.foldl ostep Y).getD j false) (fun a => w.getD a false)
        (fun a => S.getD a (.inl false)) (hw hP') hg.1 g.inputs hg.2 g' hs).2.2
      show (ostep w g).getD a false = ((G ++ [g']).foldl ostep Y).getD j false
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        have := hval a j ha
        rw [ostep_lt w g a (by omega), ostep_lt (G.foldl ostep Y) g' j (by omega)]
        exact hw hP' a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        have := Sum.inr.inj ha
        rw [ostep_eq w g a (by omega), ostep_eq (G.foldl ostep Y) g' j (by omega)]
        exact hev
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hA' a b ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hc hA' a b ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        exact absurd ha (by simp)
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        rw [ostep_gt w g a (by omega)]
        exact Sum.inl.inj ha

lemma inv_run {c0 m : ℕ} {A : Prop} {Y : List Bool} : ∀ (gs : List Gate) (w : List Bool) (S : List St)
    (G : List Gate), (∀ g ∈ gs, okG g) → Inv c0 m A Y w S G →
    Inv c0 m A Y (gs.foldl ostep w) (gs.foldl (sstep m) (S, G)).1 (gs.foldl (sstep m) (S, G)).2
  | [], _, _, _, _, h => h
  | g :: gs, w, S, G, hg, h => by
    simp only [List.foldl_cons]
    exact inv_run gs _ _ _ (fun g' hg' => hg g' (by simp [hg'])) (inv_step g (hg g (by simp)) h)

def st0 (i : ℕ) (c : Bool) (a : ℕ) : St :=
  if a = i then .inl c else if a < i then .inr a else .inr (a - 1)

lemma st0_lt (i : ℕ) (c : Bool) (a : ℕ) (h : a < i) : st0 i c a = .inr a := by
  simp [st0, Nat.ne_of_lt h, h]

lemma st0_eq (i : ℕ) (c : Bool) : st0 i c i = .inl c := by
  simp [st0]

lemma st0_gt (i : ℕ) (c : Bool) (a : ℕ) (h : i < a) : st0 i c a = .inr (a - 1) := by
  simp [st0, Nat.ne_of_gt h, Nat.not_lt_of_gt h]

lemma succAbove_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold Fin.succAbove
  by_cases h : j.val < i.val
  · simp [Fin.lt_def, h]
  · simp [Fin.lt_def, h]

lemma inv_start {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin (n + 1) → Bool) :
    Inv (n + 1) n (x i = c) (List.ofFn fun j => x (i.succAbove j)) (List.ofFn x)
      (List.ofFn fun k : Fin (n + 1) => st0 i.val c k.val) [] := by
  have hi := i.isLt
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro a j ha
    rw [getD_fn] at ha
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inr j at ha
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        have := Sum.inr.inj ha
        simp only [List.length_nil]
        omega
      · rw [h2, st0_eq] at ha
        exact absurd ha (by simp)
      · rw [st0_gt _ _ _ h2] at ha
        have := Sum.inr.inj ha
        simp only [List.length_nil]
        omega
    · rw [difN h1] at ha
      exact absurd ha (by simp)
  · intro _ a j ha
    rw [getD_fn] at ha
    rw [List.foldl_nil, getD_fn, getD_fn]
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inr j at ha
      rw [difP h1]
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        have hj := Sum.inr.inj ha
        subst hj
        rw [difP (by omega)]
        congr 1
        apply Fin.ext
        rw [succAbove_val]
        simp [h2]
      · rw [h2, st0_eq] at ha
        exact absurd ha (by simp)
      · rw [st0_gt _ _ _ h2] at ha
        have hj := Sum.inr.inj ha
        subst hj
        rw [difP (by omega)]
        congr 1
        apply Fin.ext
        rw [succAbove_val]
        have h3 : ¬ (a - 1 < i.val) := by omega
        simp only [h3, ite_false]
        omega
    · rw [difN h1] at ha
      exact absurd ha (by simp)
  · intro hA a b ha
    rw [getD_fn] at ha
    rw [getD_fn]
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inl b at ha
      rw [difP h1]
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        exact absurd ha (by simp)
      · subst h2
        rw [st0_eq] at ha
        have hb := Sum.inl.inj ha
        rw [← hb, ← hA]
      · rw [st0_gt _ _ _ h2] at ha
        exact absurd ha (by simp)
    · rw [difN h1] at ha
      rw [difN h1]
      exact Sum.inl.inj ha

theorem elim_one {n : ℕ} (i : Fin (n + 1)) (c : Bool) {f : (Fin (n + 1) → Bool) → Bool} {t : ℕ}
    (h : HasCircuitSize (n + 1) f t)
    (yd : Fin n → Bool) (hdep : f (i.insertNth true yd) ≠ f (i.insertNth false yd))
    (y0 : Fin n → Bool) (hy0 : f (i.insertNth c y0) = false) :
    HasCircuitSize n (fun y => f (i.insertNth c y)) (t - 1) := by
  obtain ⟨C, hfan, hsize, hcomp⟩ := h
  have hok : ∀ g ∈ C.gates, okG g := by
    intro g hg
    have := hfan g hg
    simpa [okG] using this
  have hrem : ∀ (b : Bool) (y : Fin n → Bool),
      (fun j => (i.insertNth b y : Fin (n + 1) → Bool) (i.succAbove j)) = y := by
    intro b y
    funext j
    simp
  have hinv := fun x : Fin (n + 1) → Bool => inv_run C.gates _ _ _ hok (inv_start i c x)
  generalize hR : C.gates.foldl (sstep n) (List.ofFn fun k : Fin (n + 1) => st0 i.val c k.val, []) = res
    at hinv
  have hwl : ∀ x : Fin (n + 1) → Bool, (C.gates.foldl ostep (List.ofFn x)).length = n + 1 + C.gates.length := by
    intro x
    rw [ostep_len]
    simp
  have hev : ∀ x : Fin (n + 1) → Bool, (C.gates.foldl ostep (List.ofFn x)).getD C.output false = f x :=
    fun x => hcomp x
  change C.gates.length ≤ t at hsize
  rcases hst : res.1.getD C.output (.inl false) with b | j
  · have hconst : ∀ y : Fin n → Bool, f (i.insertNth c y) = b := by
      intro y
      obtain ⟨_, _, _, _, _, _, hc⟩ := hinv (i.insertNth c y)
      rw [← hev]
      exact hc (by simp) _ _ hst
    cases b
    · refine ⟨⟨[], n⟩, by simp [FanInTwo], by simp [Circuit.size], ?_⟩
      intro y
      show (List.ofFn y).getD n false = f (i.insertNth c y)
      rw [hconst y]
      exact getD_big _ _ _ (by simp)
    · rw [hconst y0] at hy0
      exact absurd hy0 (by simp)
  · have hlt : res.2.length < C.gates.length := by
      obtain ⟨_, _, hcnt, _, _, _, _⟩ := hinv (i.insertNth c y0)
      rw [hwl] at hcnt
      by_contra hge
      have heq : res.2.length = C.gates.length := by omega
      apply hdep
      obtain ⟨_, _, _, _, _, hw1, _⟩ := hinv (i.insertNth true yd)
      obtain ⟨_, _, _, _, _, hw0, _⟩ := hinv (i.insertNth false yd)
      rw [hwl] at hw1 hw0
      have e1 := hw1 (Or.inl (by omega)) _ _ hst
      have e0 := hw0 (Or.inl (by omega)) _ _ hst
      rw [hev, hrem] at e1 e0
      rw [e1, e0]
    refine ⟨⟨res.2, j⟩, ?_, by simp only [Circuit.size]; omega, ?_⟩
    · obtain ⟨_, _, _, hokr, _, _, _⟩ := hinv (i.insertNth c y0)
      intro g hg
      have := hokr g hg
      simpa [okG] using this
    · intro y
      obtain ⟨_, _, _, _, _, hw, _⟩ := hinv (i.insertNth c y)
      have e := hw (Or.inr (by simp)) _ _ hst
      rw [hev, hrem] at e
      exact e.symm

end PhysicalRestriction
namespace FreshInputExact
open ElevenGateFamily PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {n : ℕ}

def extend (f : (Fin n → Bool) → Bool) (i : Fin n) (op : Bool)
    (x : Fin (n+1) → Bool) : Bool :=
  f (Function.update (x ∘ Fin.castSucc) i (FreshGate.pin op (x i.castSucc) (x (Fin.last n))))

private theorem at_snoc (f : (Fin n → Bool) → Bool) (i : Fin n) (op b : Bool) (y : Fin n → Bool) :
    extend f i op (Fin.snoc y b) = f (Function.update y i (FreshGate.pin op (y i) b)) := by
  simp [extend, Fin.snoc_comp_castSucc]

private theorem neutral (f : (Fin n → Bool) → Bool) (i : Fin n) (op : Bool) (y : Fin n → Bool) :
    extend f i op (Fin.snoc y op) = f y := by
  rw [at_snoc]
  have e : FreshGate.pin op (y i) op = y i := by cases op <;> simp [FreshGate.pin]
  rw [e, Function.update_eq_self]

private theorem changed (f : (Fin n → Bool) → Bool) (i : Fin n) (op b : Bool) (x : Fin n → Bool) :
    extend f i op (Fin.snoc (Function.update x i op) b) = f (Function.update x i b) := by
  rw [at_snoc, Function.update_self, Function.update_idem]
  cases op <;> simp [FreshGate.pin]

private theorem genericRead {a : ℕ} (x : Fin a → Bool) (j : Fin a) :
    (List.ofFn x).getD j.val false = x j := by
  simp [List.getD_eq_getElem?_getD]

private theorem upper {f : (Fin n → Bool) → Bool} {k : ℕ} (h : HasCircuitSize n f k)
    (i : Fin n) (op : Bool) : HasCircuitSize (n+1) (extend f i op) (k+1) := by
  let route (l : Fin n) : Fin (n+1+1) := if l = i then Fin.last (n+1) else l.castSucc.castSucc
  obtain ⟨c, fit, size, computes⟩ := InputWiring.rewire_size route f h
  let first : Gate := ⟨if op then .and else .or, [i.val,n]⟩
  refine ⟨⟨first :: c.gates,c.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · cases op <;> simp [first]
    · exact fit g hg
  · simpa [Circuit.size] using Nat.succ_le_succ size
  · intro x
    let v := FreshGate.pin op (x i.castSucc) (x (Fin.last n))
    let y : Fin (n+1+1) → Bool := Fin.snoc x v
    have arr : List.ofFn y = List.ofFn x ++ [v] := by
      rw [List.ofFn_succ']; simp [y, List.concat_eq_append]
    have wire (j : Fin (n+1)) : (List.ofFn x).getD j.val false = x j := by
      exact genericRead x j
    have head : first.op.eval (first.inputs.map fun j => (List.ofFn x).getD j false) = v := by
      change (if op then GateOp.and else .or).eval
        [(List.ofFn x).getD i.castSucc.val false,(List.ofFn x).getD (Fin.last n).val false] = v
      rw [wire, wire]
      cases op <;> simp [GateOp.eval, v, FreshGate.pin]
    have eq : y ∘ route = Function.update (x ∘ Fin.castSucc) i v := by
      funext l
      by_cases e : l = i
      · subst l; simp [y, route]
      · simp [y, route, e, Function.update_of_ne]
    change _ = f (Function.update (x ∘ Fin.castSucc) i v)
    have computes_y : c.eval (List.ofFn y) = f (y ∘ route) := computes y
    rw [← eq, ← computes_y]
    unfold Circuit.eval Circuit.wires
    simp only [List.foldl_cons, arr, head]

private theorem zero_form {a : ℕ} {f : (Fin a → Bool) → Bool} (h : HasCircuitSize a f 0) :
    f = (fun _ => false) ∨ ∃ i : Fin a, f = (fun x => x i) := by
  obtain ⟨⟨gs,o⟩, _, sz, computes⟩ := h
  change gs.length ≤ 0 at sz
  have empty : gs = [] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  change ∀ x, (List.ofFn x).getD o false = f x at computes
  by_cases ho : o < a
  · exact Or.inr ⟨⟨o,ho⟩, funext fun x => (computes x).symm.trans (genericRead x ⟨o,ho⟩)⟩
  · exact Or.inl (funext fun x => (computes x).symm.trans
      (PhysicalRestriction.getD_big _ _ _ (by simpa using Nat.le_of_not_gt ho)))

private theorem extend_not_zero {f : (Fin n → Bool) → Bool} (i : Fin n) (op : Bool)
    (x : Fin n → Bool) (hx : f (Function.update x i false) ≠ f (Function.update x i true)) :
    ¬HasCircuitSize (n+1) (extend f i op) 0 := by
  intro small
  have dep : extend f i op (Fin.snoc (Function.update x i op) false) ≠
      extend f i op (Fin.snoc (Function.update x i op) true) := by
    simpa only [changed] using hx
  rcases zero_form small with eq | ⟨j,eq⟩
  · rw [eq] at dep
    exact dep rfl
  · refine Fin.lastCases ?_ (fun l => ?_) j eq
    · intro last
      have e (y : Fin n → Bool) : f y = op := by
        rw [← neutral f i op y, last]; exact Fin.snoc_last ..
      exact hx ((e _).trans (e _).symm)
    · intro old
      rw [old] at dep
      apply dep
      simp only [Fin.snoc_castSucc]

theorem contract_size {f : (Fin n → Bool) → Bool} (i : Fin n)
    (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) {s : ℕ} (small : HasCircuitSize (n+1) (extend f i op) s) :
    HasCircuitSize n f (s-1) := by
  obtain ⟨x,hx⟩ := depends
  obtain ⟨y,hy⟩ : ∃ y, f y = false := by
    cases h : f (Function.update x i false) with
    | false => exact ⟨_, h⟩
    | true =>
      refine ⟨Function.update x i true, ?_⟩
      cases e : f (Function.update x i true) <;> simp_all
  have restricted := PhysicalRestriction.elim_one (Fin.last n) op small (Function.update x i op)
    (by simpa only [Fin.insertNth_last', changed] using Ne.symm hx) y
    (by simpa only [Fin.insertNth_last', neutral] using hy)
  simpa only [Fin.insertNth_last', neutral] using restricted

theorem exact_extension {f : (Fin n → Bool) → Bool} {k : ℕ} (base : Exact n f k)
    (i : Fin n) (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Exact (n+1) (extend f i op) (k+1) := by
  refine ⟨upper base.1 i op, ?_⟩
  rintro s lt small
  obtain ⟨x,hx⟩ := depends
  have hs : s ≠ 0 := fun eq => extend_not_zero i op x hx (eq ▸ small)
  exact base.2 (s-1) (by omega) (contract_size i ⟨x,hx⟩ op small)

theorem exact_extension_iff {f : (Fin n → Bool) → Bool} {k : ℕ}
    (i : Fin n) (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Exact (n+1) (extend f i op) (k+1) ↔ Exact n f k := by
  refine ⟨fun extended => ⟨?_, ?_⟩, fun base => exact_extension base i depends op⟩
  · simpa using contract_size i depends op extended.1
  · intro s lt small
    exact extended.2 (s+1) (by omega) (upper small i op)

end FreshInputExact

open ElevenGateFamily
def tab (n w : Nat) (x : Fin n → Bool) := w.testBit (tableIndex x)
theorem reindex {n m : Nat} (q : Fin n → Fin m) (r : Fin m → Fin n)
    (inv : Function.LeftInverse r q) (f : (Fin n → Bool) → Bool) (k : Nat) :
    Exact m (fun x => f (x ∘ q)) k ↔ Exact n f k := by
  have b := InputWiring.embedding_size q r inv f
  exact ⟨fun h => ⟨(b k).mpr h.1,fun s lt small => h.2 s lt ((b s).mp small)⟩,
    fun h => ⟨(b k).mp h.1,fun s lt small => h.2 s lt ((b s).mpr small)⟩⟩

namespace CircuitDuality
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def dual {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  !f (fun i => !x i)

theorem involution {n : ℕ} (f : (Fin n → Bool) → Bool) : dual (dual f) = f := by
  funext x
  simp [dual]

private def rd (w : List Bool) (i : ℕ) := w.getD i false

private theorem rd_in (w : List Bool) (i : ℕ) (h : i < w.length) :
    rd (w.map not) i = !rd w i := by simp [rd, List.getD_eq_getElem?_getD, h]

private theorem rd_out (w : List Bool) (i : ℕ) (h : ¬ i < w.length) :
    rd w i = false := by simp [rd, List.getD_eq_getElem?_getD, h]

private def dg (k : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if g.inputs.all (· < k) then ⟨.or, g.inputs⟩ else ⟨.and, []⟩
  | .or => ⟨.and, g.inputs.filter (· < k)⟩
  | .not => match g.inputs with
    | i :: _ => if i < k then ⟨.not, [i]⟩ else ⟨.or, []⟩
    | [] => ⟨.or, []⟩
  | _ => ⟨.or, []⟩

private def admissible (g : Gate) := g.op = .and ∨ g.op = .or ∨ g.op = .not

private theorem and_eq (w : List Bool) (is : List ℕ) :
    (if is.all (· < w.length) then (is.map (rd (w.map not))).any id else true) =
    !(is.map (rd w)).all id := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases hi : i < w.length
    · simp only [List.all_cons, List.map_cons, List.any_cons, id_eq]
      rw [show decide (i < w.length) = true from decide_eq_true hi, Bool.true_and, rd_in w i hi]
      cases h : is.all (· < w.length) <;> rw [h] at ih <;>
        cases e : rd w i <;> simp_all
    · simp [hi, rd_out w i hi]

private theorem or_eq (w : List Bool) (is : List ℕ) :
    (((is.filter (· < w.length)).map (rd (w.map not))).all id) =
    !(is.map (rd w)).any id := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases hi : i < w.length
    · simp [hi, rd_in w i hi, ih]
    · simp [hi, rd_out w i hi, ih]

private theorem eval_dg (w : List Bool) (g : Gate) (hg : admissible g) :
    (dg w.length g).op.eval ((dg w.length g).inputs.map (rd (w.map not))) =
    !g.op.eval (g.inputs.map (rd w)) := by
  rcases g with ⟨op, is⟩
  rcases hg with h | h | h <;> change op = _ at h <;> subst op
  · have h := and_eq w is
    cases e : is.all (· < w.length) <;> simpa [dg, e, GateOp.eval] using h
  · simpa [dg, GateOp.eval] using or_eq w is
  · cases is with
    | nil => rfl
    | cons i is =>
      by_cases h : i < w.length
      · simp [dg, h, GateOp.eval, rd_in w i h]
      · simp [dg, h, GateOp.eval, rd_out w i h]

private theorem fit_dg (k : ℕ) (g : Gate) (hg : admissible g) (hlen : g.inputs.length ≤ 2) :
    admissible (dg k g) ∧ (dg k g).inputs.length ≤ 2 := by
  rcases g with ⟨op, is⟩
  rcases hg with h | h | h <;> change op = _ at h <;> subst op
  · simp only [dg]
    split <;> simp_all [admissible]
  · exact ⟨Or.inl rfl, (List.length_filter_le _ _).trans hlen⟩
  · cases is with
    | nil => simp [dg, admissible]
    | cons i is => by_cases h : i < k <;> simp [dg, h, admissible]

private def gates (k : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => dg k g :: gates (k+1) gs

private theorem length_gates (k : ℕ) (gs : List Gate) : (gates k gs).length = gs.length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih => simp [gates, ih]

private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (rd w))]

private theorem run (gs : List Gate) (w : List Bool) (ok : ∀ g ∈ gs, admissible g) :
    (gates w.length gs).foldl step (w.map not) = (gs.foldl step w).map not := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have he : step (w.map not) (dg w.length g) = (step w g).map not := by
      simp [step, eval_dg w g (ok g (by simp))]
    have hl : (step w g).length = w.length + 1 := by simp [step]
    simp only [gates, List.foldl_cons, he]
    rw [← hl]
    exact ih _ (fun h hh => ok h (by simp [hh]))

private theorem fit_gates (k : ℕ) (gs : List Gate)
    (ok : ∀ g ∈ gs, admissible g ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ gates k gs, admissible g ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing k with
  | nil => simp [gates]
  | cons g gs ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact fit_dg _ _ (ok _ (by simp)).1 (ok _ (by simp)).2
    · exact ih (k+1) (fun a ha => ok a (by simp [ha])) _ hu

private theorem run_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, step, Nat.add_comm, Nat.add_left_comm]

theorem dual_size {n s : ℕ} {f : (Fin n → Bool) → Bool} (ht : ∃ x, f x = true)
    (h : HasCircuitSize n f s) : HasCircuitSize n (dual f) s := by
  obtain ⟨⟨gs, o⟩, hg, hs, hw⟩ := h
  have ok : ∀ g ∈ gs, admissible g ∧ g.inputs.length ≤ 2 := hg
  have valid : o < n + gs.length := by
    obtain ⟨x,hx⟩ := ht
    by_contra ho
    have hh := hw x
    change rd (gs.foldl step (List.ofFn x)) o = f x at hh
    rw [rd_out _ _ (by simpa [run_length] using ho), hx] at hh
    contradiction
  refine ⟨⟨gates n gs, o⟩, fit_gates _ _ ok, ?_, ?_⟩
  · simpa [Circuit.size, length_gates] using hs
  · intro x
    let w := List.ofFn (fun i => !x i)
    have hx : w.map not = List.ofFn x := by simp [w, List.map_ofFn, Function.comp_def]
    have hk : w.length = n := by simp [w]
    change rd ((gates n gs).foldl step (List.ofFn x)) o = _
    have hr := run gs w (fun g h => (ok g h).1)
    rw [hk] at hr
    rw [← hx, hr, rd_in _ _ (by simpa [run_length, hk] using valid)]
    exact congrArg not (hw (fun i => !x i))

theorem dual_budget {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ht : ∃ x, f x = true) (hf : ∃ x, f x = false) (s : ℕ) :
    HasCircuitSize n f s ↔ HasCircuitSize n (dual f) s := by
  refine ⟨dual_size ht, fun h => ?_⟩
  obtain ⟨x, hx⟩ := hf
  have htd : ∃ y, dual f y = true := ⟨fun i => !x i, by simp [dual, hx]⟩
  simpa [involution] using dual_size htd h

end CircuitDuality
namespace CheckedLower

namespace Gates

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 7) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 7) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 7) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

def LI (i : Fin 7) (f : F) : Prop := Ind i f ∨ ∃ e, f = fun x => xor (x i) e

def Prog (s : Set F) (f : F) : ℕ → Prop
  | 0 => Av s f
  | k + 1 => ∃ (t : Bool) (a b : F), Av s a ∧ Av s b ∧ Prog (insert (comb t a b) s) f k

theorem Prog.done {s f} (h : Av s f) : Prog s f 0 := h

theorem Prog.gate {s f a b k} (t : Bool) (ha : Av s a) (hb : Av s b)
    (tail : Prog (insert (comb t a b) s) f k) : Prog s f (k + 1) :=
  ⟨t, a, b, ha, hb, tail⟩

theorem av_mem {s : Set F} {f} (h : f ∈ s) : Av s f := Or.inr ⟨f, h, Or.inl rfl⟩

theorem av_ins {s : Set F} {f} (g) (h : Av s f) : Av (insert g s) f := by
  rcases h with h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, Set.mem_insert_of_mem _ hu, h⟩

theorem av_not {s : Set F} {f} (h : Av s f) : Av s (fun x => !f x) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨_, hu, Or.inr rfl⟩
  · exact Or.inr ⟨u, hu, Or.inl (by funext x; simp)⟩

theorem av_rs {s t : Set F} {i c} (hs : ∀ u ∈ s, Av t (rs i c u)) {f} (h : Av s f) :
    Av t (rs i c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact hs _ hu
  · exact av_not (hs _ hu)

theorem av_cheap {s : Set F} (t) {a b : F} (ha : Av s a) (hb : Av s b) (h : Cst a ∨ Cst b) :
    Av s (comb t a b) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e (fun _ => e) b = b by funext x; cases e <;> simp [comb]]
      exact hb
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e a (fun _ => e) = a by funext x; cases e <;> simp [comb]]
      exact ha
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩

theorem smp_av {s : Set F} {i c} (hs : ∀ u ∈ s, Smp i c u) {f} (h : Av s f) : Smp i c f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨b, h⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!b, by funext x; exact congrArg not (congrFun h x)⟩

theorem li_av {s : Set F} {i} (hs : ∀ u ∈ s, LI i u) {f} (h : Av s f) : LI i f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨e, rfl⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!e, by funext x; cases e <;> simp⟩

theorem restrict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → (∀ u ∈ s, Smp i c u) → Smp i c f) := by
  induction k generalizing s with
  | zero =>
    have h : Av s f := p
    exact fun t hs => ⟨0, le_rfl, .done (av_rs hs h), fun _ h' => smp_av h' h⟩
  | succ k ih =>
    obtain ⟨tag, a, b, ha, hb, tail⟩ := p
    specialize ih tail
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs _ hu)
      exact ⟨j, by omega, q, fun he => by omega⟩
    · obtain ⟨j, hj, q, act⟩ := ih (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hs _ hu))
      refine ⟨j + 1, by omega, .gate tag pa pb q, fun he ss => act (by omega) ?_⟩
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have sa := (smp_av ss ha).resolve_right (fun h => hc (.inl h))
        have sb := (smp_av ss hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x e => by simp only [comb, sa x e, sb x e]
      · exact ss _ hu

theorem strict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

theorem li_smp {i c f} (h : LI i f) : Smp i c f := by
  rcases h with h | ⟨e, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨xor c e, by funext x; simp [rs]⟩

theorem kill {i : Fin 7} {t : Bool} {a b : F} (h : (∃ e, a = fun x => xor (x i) e) ∨
    ∃ e, b = fun x => xor (x i) e) : ∃ c, Cst (rs i c (comb t a b)) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]

theorem double {i : Fin 7} {s : Set F} {f k} (p : Prog s f k) (hs : ∀ u ∈ s, LI i u)
    (hf : ∀ c, ¬ Smp i c f) :
    ∃ c, ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) → ∃ j, j + 2 ≤ k ∧ Prog t (rs i c f) j := by
  induction k generalizing s with
  | zero =>
    have h : Av s f := p
    exact absurd (li_smp (li_av hs h)) (hf true)
  | succ k ih =>
    obtain ⟨tag, a, b, ha, hb, tail⟩ := p
    specialize ih tail
    by_cases hl : (∃ e, a = fun x => xor (x i) e) ∨ ∃ e, b = fun x => xor (x i) e
    · obtain ⟨c, hc⟩ := kill (t := tag) hl
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := strict tail t (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl hc
        · exact ht _ hu) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inr hc
        · exact li_smp (hs _ hu)) (hf c)
      exact ⟨j, by omega, q⟩
    · have ia := (li_av hs ha).resolve_right (fun h => hl (.inl h))
      have ib := (li_av hs hb).resolve_right (fun h => hl (.inr h))
      obtain ⟨c, hc⟩ := ih (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl fun x e => by simp only [comb, ia x e, ib x e]
        · exact hs _ hu)
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := hc (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (ht _ hu))
      exact ⟨j + 1, by omega, .gate tag (av_rs ht ha) (av_rs ht hb) q⟩

def stock : Set F := Set.range fun (i : Fin 7) (x : X) => x i

theorem stock_li (i) : ∀ u ∈ stock, LI i u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨false, by simp⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

theorem stock_rs (i c) : ∀ u ∈ stock, Av stock (rs i c u) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inl ⟨c, by funext x; simp [rs]⟩
  · exact Or.inr ⟨_, ⟨j, rfl⟩, Or.inl (by funext x; simp [rs, Function.update_of_ne h])⟩

def pt (n : ℕ) : X := fun i => n.testBit i

theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (pt a)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha (hi _ _)
  · rw [e] at hb
    simp at hb

def Low (n : ℕ) (f : F) : Prop := ∀ k, Prog stock f k → n ≤ k

theorem zero (f : F) : Low 0 f := fun _ _ => Nat.zero_le _

theorem one {n f} (i c) (h : ¬ Smp i c f) (t : Low n (rs i c f)) : Low (n + 1) f := by
  intro k p
  obtain ⟨j, hj, q⟩ := strict p stock (stock_rs i c) (fun u hu => li_smp (stock_li i u hu))
    h
  have := t j q
  omega

theorem two {n f} (i) (h0 : ¬ Smp i false f) (h1 : ¬ Smp i true f)
    (t0 : Low n (rs i false f)) (t1 : Low n (rs i true f)) : Low (n + 2) f := by
  intro k p
  obtain ⟨c, hc⟩ := double p (stock_li i) (by
    intro c
    cases c
    · exact h0
    · exact h1)
  obtain ⟨j, hj, q⟩ := hc stock (stock_rs i c)
  cases c
  · have := t0 j q
    omega
  · have := t1 j q
    omega

def rd (w : List F) (i : ℕ) : F := fun x => (w.map fun f => f x).getD i false

def gv (w : List F) (g : Gate) : F := fun x => g.op.eval (g.inputs.map fun i => rd w i x)

theorem rd_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (i : ℕ) : Av s (rd w i) := by
  by_cases h : i < w.length
  · have e : rd w i = w[i] := by funext x; simp [rd, h]
    rw [e]
    exact hw _ (List.getElem_mem h)
  · exact Or.inl ⟨false, by funext x; simp [rd, Nat.le_of_not_lt h]⟩

theorem gv_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2) :
    Av s (gv w g) ∨ (g.op ≠ .not ∧ ∃ t a b, Av s a ∧ Av s b ∧ gv w g = comb t a b) := by
  obtain ⟨op, args⟩ := g
  simp only at hop hl
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, r⟩⟩⟩
  · left
    exact Or.inl ⟨op.eval [], by funext x; simp [gv]⟩
  · left
    rcases hop with rfl | rfl | rfl
    · rw [show gv w ⟨.and, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.or, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.not, [i]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨by simp, true, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · exact Or.inr ⟨by simp, false, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · left
      rw [show gv w ⟨.not, [i, j]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · simp at hl

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

theorem toProg (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (o : ℕ) :
    ∀ (w : List F) (s : Set F), (∀ u ∈ w, Av s u) →
    ∃ k ≤ (gs.filter fun g => !isNot g).length,
      Prog s (rd (gs.foldl (fun w g => w ++ [gv w g]) w) o) k := by
  induction gs with
  | nil => exact fun w s hw => ⟨0, le_rfl, .done (rd_av hw o)⟩
  | cons g gs ih =>
    intro w s hw
    have hg' := hg g (by simp)
    have ih := ih fun v hv => hg v (by simp [hv])
    have hlen : (gs.filter fun g => !isNot g).length ≤
        ((g :: gs).filter fun g => !isNot g).length := by
      rw [List.filter_cons]
      split <;> simp
    rcases gv_av hw g hg'.1 hg'.2 with h | ⟨hn, t, a, b, ha, hb, e⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) s (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact hw _ h'
        · rw [List.mem_singleton.mp h']
          exact h)
      exact ⟨k, hk.trans hlen, p⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) (insert (comb t a b) s) (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact av_ins _ (hw _ h')
        · rw [List.mem_singleton.mp h', e]
          exact av_mem (Set.mem_insert _ _))
      refine ⟨k + 1, ?_, .gate t ha hb p⟩
      have : isNot g = false := by
        rcases hg'.1 with h | h | h
        · simp [isNot, h]
        · simp [isNot, h]
        · exact absurd h hn
      simp [this]
      simpa using hk

theorem fold_eval (gs : List Gate) (x : X) : ∀ w : List F,
    (gs.foldl (fun w g => w ++ [gv w g]) w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil]
    rfl

theorem all_not_not {n : ℕ} {f : F} (hl : Low n f) (gs : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hn : gs.length ≤ n)
    (he : ∀ x : X, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  obtain ⟨k, hk, p⟩ := toProg gs hg o
    (List.ofFn fun (i : Fin 7) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 7) (x : X) => x i)) o = f := by
    funext x
    rw [← he x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at p
  have h := hl k p
  have hle := List.length_filter_le (fun g => !isNot g) gs
  have hall : ∀ g ∈ gs, (!isNot g) = true := by
    rw [← List.length_filter_eq_length_iff]
    omega
  intro g hm
  have h2 := hall g hm
  refine ⟨?_, (hg g hm).2⟩
  rcases (hg g hm).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp [isNot, h] at h2
namespace CoreSearch

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 64

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 32 := ((x >>> 32) ^^^ x).setWidth 32
def cuts (ws : List W) : BitVec 32 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 32) ++ (0 : BitVec 32)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 32) (w : W) : Prop :=
  w.getLsbD (32+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 32) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 32+i.val < 64 := by omega
  have hi' : i.val < 64 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 32) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 32)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 64)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def natSep (w : Nat) : Nat := ((w >>> 32) ^^^ w) % 4294967296

private def natCuts (ws : List Nat) : Nat := ws.foldr (fun w v => natSep w ||| v) 0

private def natOps (x y : Nat) : List Nat :=
  [x &&& y, x ||| y, x &&& (18446744073709551615 - y), y &&& (18446744073709551615 - x)]

private def natDispatch (extra : Nat) (next : Nat → List Nat → Bool) (a b : Nat) (r : List Nat) : Bool :=
  let base := natCuts r
  (natOps a b).any fun w =>
    let v := natSep w ||| base
    ((v == 4294967295) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| natSep a == 4294967295) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| natSep b == 4294967295) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| natSep a ||| natSep b == 4294967295) && next (extra - 2) (w :: a :: b :: r))

private def natOptimized : Nat → Nat → List Nat → Bool
  | 0, _, ws => (ws == [18446744069414584320] || ws == [4294967295])
  | k + 1, extra, ws => (ws == [18446744069414584320] || ws == [4294967295]) ||
    (pairs ws).any (fun (a, b, r) => natDispatch extra (natOptimized k) a b r)

def replay (n : Nat) (roots : List Nat) : Bool :=
  roots.sublists.any fun ws =>
    decide (ws.length ≤ n + 1) && (natCuts ws == 4294967295) && natOptimized n (n + 1 - ws.length) ws

private theorem natSep_eq (w : W) : natSep w.toNat = (sep w).toNat := by
  simp only [natSep, sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]

private theorem natCuts_eq (ws : List W) : natCuts (ws.map BitVec.toNat) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, natCuts, cuts, List.foldr_cons] at ih ⊢
    rw [natSep_eq, ih, BitVec.toNat_or]

private theorem natOps_eq (a b : W) : natOps a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [natOps, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not]

private theorem beqNat {n : ℕ} (x y : BitVec n) : (x.toNat == y.toNat) = (x == y) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, BitVec.toNat_inj])

private theorem beqSingle (ws : List W) (w : W) :
    (ws.map BitVec.toNat == [w.toNat]) = (ws == [w]) := by
  cases ws with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simpa [List.beq] using beqNat a w
    | cons b other => simp [beqNat]

private theorem singles_map {α β : Type} (f : α → β) (ws : List α) :
    singles (ws.map f) = (singles ws).map (fun (a, r) => (f a, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, singles, ih, List.map_map]; rfl

private theorem pairs_map {α β : Type} (f : α → β) (ws : List α) :
    pairs (ws.map f) = (pairs ws).map (fun (a, b, r) => (f a, f b, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, pairs, singles_map, ih, List.map_append, List.map_map]
    rfl

private theorem natDispatch_eq (extra : ℕ) (a b : W) (r : List W)
    (natNext : Nat → List Nat → Bool) (wordNext : Nat → List W → Bool)
    (next_eq : ∀ e ws, natNext e (ws.map BitVec.toNat) = wordNext e ws) :
    natDispatch extra natNext a.toNat b.toNat (r.map BitVec.toNat) =
      dispatch extra wordNext a b r := by
  simp only [natDispatch, dispatch, natOps_eq, List.any_map]
  congr 1
  funext w
  have hmask : 4294967295 = (-1 : BitVec 32).toNat := rfl
  have h0 := next_eq extra (w :: r)
  have ha := next_eq (extra - 1) (w :: a :: r)
  have hb := next_eq (extra - 1) (w :: b :: r)
  have hab := next_eq (extra - 2) (w :: a :: b :: r)
  simp only [List.map_cons] at h0 ha hb hab
  simp only [Function.comp_apply, natSep_eq, natCuts_eq, ← BitVec.toNat_or, hmask, beqNat, h0, ha, hb, hab]

private theorem natOptimized_eq (fuel extra : ℕ) (ws : List W) :
    natOptimized fuel extra (ws.map BitVec.toNat) = optimized fuel extra ws := by
  have h1 : 18446744069414584320 = goal.toNat := rfl
  have h2 : 4294967295 = (~~~goal).toNat := rfl
  induction fuel generalizing extra ws with
  | zero => simp only [optimized, natOptimized, h1, h2, beqSingle]
  | succ n ih =>
    simp only [optimized, natOptimized, h1, h2, beqSingle, pairs_map, List.any_map]
    congr 1
    congr 1
    funext p
    obtain ⟨a, b, r⟩ := p
    exact natDispatch_eq extra a b r (natOptimized n) (optimized n) ih

theorem replay_eq (n : ℕ) (ws : List W) : replay n (ws.map BitVec.toNat) = search n ws := by
  have hmask : 4294967295 = (-1 : BitVec 32).toNat := rfl
  simp only [replay, search, List.sublists_map, List.any_map]
  congr 1
  funext ws
  simp only [Function.comp_apply, List.length_map, natCuts_eq, hmask, beqNat, natOptimized_eq]

private def viable (n : Nat) (ws : List Nat) : Bool :=
  decide (ws.length ≤ n + 1) && (natCuts ws == 4294967295)

private def doneGoal (ws : List Nat) : Bool :=
  ws == [18446744069414584320] || ws == [4294967295]

def replayDone (n : Nat) (roots : List Nat) : Bool :=
  roots.sublists.any fun ws => viable n ws && doneGoal ws

def replaySlice (n : Nat) (roots : List Nat) (i : Nat) : Bool :=
  roots.sublists.any fun ws =>
    viable n ws && match n with
    | 0 => false
    | k + 1 =>
      match (pairs ws)[i]? with
      | none => false
      | some (a, b, r) => natDispatch (k + 2 - ws.length) (natOptimized k) a b r

def sliceCount (roots : List Nat) (m : Nat) : Bool :=
  roots.sublists.all fun ws => decide ((pairs ws).length ≤ m)

theorem replay_split {n m : Nat} {roots : List Nat}
    (cover : sliceCount roots m = true) (done : replayDone n roots = false)
    (part : ∀ i : Nat, i < m → replaySlice n roots i = false) :
    replay n roots = false := by
  cases e : replay n roots
  · rfl
  · unfold replay at e
    obtain ⟨ws, hws, hw⟩ := List.any_eq_true.mp e
    have hvi : viable n ws = true := (Bool.and_eq_true_iff.mp hw).1
    have hopt := (Bool.and_eq_true_iff.mp hw).2
    have notDone : doneGoal ws ≠ true := by
      intro yes
      have htrue : replayDone n roots = true := List.any_eq_true.mpr
        ⟨ws, hws, Bool.and_eq_true_iff.mpr ⟨hvi, yes⟩⟩
      rw [done] at htrue
      contradiction
    cases n with
    | zero => exact (notDone hopt).elim
    | succ k =>
      obtain ⟨⟨a, b, r⟩, mem, hit⟩ := List.any_eq_true.mp
        ((Bool.or_eq_true_iff.mp hopt).resolve_left notDone)
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp mem
      have le : (pairs ws).length ≤ m :=
        of_decide_eq_true (List.all_eq_true.mp cover ws hws)
      have htrue : replaySlice (k + 1) roots i = true := List.any_eq_true.mpr
        ⟨ws, hws, Bool.and_eq_true_iff.mpr ⟨hvi, by
          rw [List.getElem?_eq_getElem hi, he]
          exact hit⟩⟩
      rw [part i (hi.trans_le le)] at htrue
      contradiction

def columnBit (w : W) (i : Fin 64) : Bool := w[i.val]

def point (columns : List W) (i : Fin 64) : X :=
  fun j => columnBit (columns.getD j.val 0) i

def Rep (queries : Fin 64 → X) (f : F) (w : W) : Prop :=
  ∀ i, f (queries i) = columnBit w i

theorem rep_not {queries f w} (h : Rep queries f w) :
    Rep queries (fun x => !f x) (~~~w) := by
  intro i
  simpa only [columnBit, BitVec.getElem_not] using congrArg not (h i)

theorem rep_comb {queries a b wa wb} (ha : Rep queries a wa) (hb : Rep queries b wb) (t : Bool) :
    Rep queries (comb t a b) (if t then wa &&& wb else wa ||| wb) := by
  intro i
  cases t <;> simp [comb, columnBit, ha i, hb i]

theorem rep_av {queries : Fin 64 → X} {s : Set F} {f : F} {roots : Finset W}
    (inv : ∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) (h : Av s f) :
    ∃ w, Rep queries f w ∧ holds roots w := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · cases b
    · exact ⟨0, fun i => by simp [columnBit], .inl rfl⟩
    · refine ⟨~~~0, ?_, .inr (.inl rfl)⟩
      intro i
      exact (BitVec.getElem_allOnes i.val i.isLt).symm
  · exact inv _ hu
  · obtain ⟨w, hw, hav⟩ := inv _ hu
    exact ⟨~~~w, rep_not hw, holds_not hav⟩

theorem project_prog {queries : Fin 64 → X} {g : W}
    (nonzero : g ≠ 0) (nonone : g ≠ ~~~0)
    {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) (target : Rep queries f g) :
    ∀ roots : Finset W, (∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) →
      build basicOps g k roots ∨ build basicOps (~~~g) k roots := by
  induction k generalizing s with
  | zero =>
    have av : Av s f := p
    intro roots inv
    obtain ⟨w, hw, hp⟩ := rep_av inv av
    have e : w = g := BitVec.eq_of_getElem_eq (fun i hi => (hw ⟨i, hi⟩).symm.trans (target ⟨i, hi⟩))
    subst w
    rcases hp with h | h | ⟨v, hv, h | h⟩
    · exact (nonzero h).elim
    · exact (nonone h).elim
    · exact .inl (h.symm ▸ hv)
    · right
      change ~~~g ∈ roots
      rw [h, BitVec.not_not]
      exact hv
  | succ k ih =>
    obtain ⟨t, a, b, ha, hb, tail⟩ := p
    specialize ih tail
    intro roots inv
    obtain ⟨wa, hwa, ava⟩ := rep_av inv ha
    obtain ⟨wb, hwb, avb⟩ := rep_av inv hb
    let z := if t then wa &&& wb else wa ||| wb
    have hz : Rep queries (comb t a b) z := rep_comb hwa hwb t
    have hreach : reachable roots z := by
      cases t
      · exact or_reach ava avb
      · exact and_reach ava avb
    rcases hreach with old | ⟨u, hu, v, hv, ne, w, hw, new⟩
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ w, Rep queries y w ∧ holds roots w := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, old⟩
        · exact inv _ hy
      rcases ih roots h with l | r
      · exact .inl (.inl l)
      · exact .inr (.inl r)
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ v, Rep queries y v ∧ holds (insert w roots) v := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, new⟩
        · obtain ⟨v, hv, hav⟩ := inv _ hy
          exact ⟨v, hv, holds_insert hav⟩
      rcases ih (insert w roots) h with l | r
      · exact .inl (.inr ⟨u, hu, v, hv, ne, w, hw, l⟩)
      · exact .inr (.inr ⟨u, hu, v, hv, ne, w, hw, r⟩)

theorem root_at (columns roots : List W)
    (h : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (i : ℕ) : holds roots.toFinset (columns.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : columns[i]? with
  | none => exact .inl rfl
  | some w =>
    have ok := List.all_eq_true.mp h w (List.mem_of_getElem? e)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    rcases ok with (h0 | h1) | hw
    · exact .inl h0
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨w, List.mem_toFinset.mpr hw, .inl rfl⟩)

theorem build_extend {g : W} {k a : ℕ} {roots : Finset W}
    (h : build basicOps g k roots) (le : k ≤ a) : build basicOps g a roots := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem lower {n : ℕ} {f : F} (columns roots : List W)
    (distinct : roots.Nodup)
    (valid : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (sample : Rep (point columns) f goal)
    (reject : replay n (roots.map BitVec.toNat) = false) : Low (n + 1) f := by
  intro k p
  by_contra! small
  have repr : ∀ u ∈ stock, ∃ w, Rep (point columns) u w ∧ holds roots.toFinset w := by
    rintro u ⟨i, rfl⟩
    exact ⟨columns.getD i.val 0, fun _ => rfl, root_at columns roots valid i.val⟩
  have h := project_prog (queries := point columns) (g := goal)
    (by decide) (by decide) p sample roots.toFinset repr
  have bound : k ≤ n := by omega
  have yes : search n roots = true := by
    rcases h with h | h
    · exact search_complete (.inl rfl) n roots distinct (build_extend h bound)
    · exact search_complete (.inr rfl) n roots distinct (build_extend h bound)
  rw [← replay_eq, reject] at yes
  contradiction

end CoreSearch

end Gates
namespace MonotoneReplay.Frontier
open Gates.CoreSearch
def insertWire (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertWire x ys

def canonical : List W → List W
  | [] => []
  | x :: xs => insertWire x (canonical xs)

def hashState (ws : List W) : Nat :=
  ws.foldl (fun n w => let a := w.toNat % 65521; n + a*a) 0

end MonotoneReplay.Frontier

namespace FreeFrontier
open Gates
open CoreSearch

def permitted (k : Nat) (ws : List W) : Bool :=
  decide (ws.length ≤ k+1) && (cuts ws == -1)

theorem permitted_of_live {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (h : live basicOps g k ws.toFinset) : permitted k ws = true := by
  have sz := live_card h
  rw [List.toFinset_card_of_nodup hn] at sz
  simp [permitted,sz,cuts_full hg h]
def step (k : ℕ) (blocked : List W → Bool) (ws : List W) : Bool :=
  (!ws.contains goal && !ws.contains (~~~goal)) && (pairs ws).all fun (a,b,r) =>
    (ops a b).all fun z =>
      ws.contains z || (keepChoices a b r).all fun kept =>
        !permitted k (z :: kept) || blocked (z :: kept)

theorem step_sound {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {blocked : List W → Bool}
    (ih : ∀ ws, ws.Nodup → blocked ws = true → ¬live basicOps g k ws.toFinset)
    {ws : List W} (hn : ws.Nodup) (check : step k blocked ws = true) :
    ¬live basicOps g (k+1) ws.toFinset := by
  intro h
  simp only [step, Bool.and_eq_true] at check
  obtain ⟨absent, all⟩ := check
  rcases first_live h with done | ⟨a, ha, b, hb, ne, z, hz, fresh, needed, eq, tail⟩
  · have mem : g ∈ ws := List.mem_toFinset.mp (done ▸ Finset.mem_singleton_self _)
    rcases hg with rfl | rfl <;> simp [mem] at absent
  obtain ⟨r,pair,perm⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) ne
  have close {a b : W} (member : (a,b,r) ∈ pairs ws) (hp : ws.Perm (a::b::r))
      (hs : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
    obtain ⟨kept,hk,hnd,hfin⟩ := recover_kept hp hn hs
    have hzout : z ∉ kept := by
      intro hm
      apply fresh
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hm))
    have nd := List.nodup_cons.mpr ⟨hzout,hnd⟩
    have hl : live basicOps g k (z :: kept).toFinset := by simpa [hfin] using tail
    have one := List.all_eq_true.mp all (a,b,r) member
    have two := List.all_eq_true.mp one z (by simpa [basicOps] using hop)
    have notin : z ∉ ws := by simpa using fresh
    have notcontains : ws.contains z = false := by simpa using notin
    simp only [notcontains, Bool.false_or] at two
    have child := List.all_eq_true.mp two kept hk
    simp [permitted_of_live hg nd hl] at child
    exact ih _ nd child hl
  rcases pair with hp | hp
  · exact close hp perm eq hz
  · apply close hp (perm.trans (.swap ..)) (by rw [eq, Finset.insert_comm])
    rwa [ops_swap]

def start (ws : List W) : Bool := !ws.contains goal && !ws.contains (~~~goal)

def Sound (k : Nat) (blocked : List W → Bool) : Prop :=
  ∀ g, g = goal ∨ g = ~~~goal → ∀ ws, ws.Nodup → blocked ws = true → ¬live basicOps g k ws.toFinset

theorem start_sound : Sound 0 start := by
  intro g hg ws _ pass hl
  have eq : ws.toFinset = {g} := hl
  have mem : g ∈ ws := List.mem_toFinset.mp (eq ▸ Finset.mem_singleton_self _)
  rcases hg with rfl | rfl <;> simp [start,mem] at pass

open MonotoneReplay.Frontier (canonical insertWire) in
private theorem canonical_perm (ws : List W) : (canonical ws).Perm ws := by
  have insert_perm (x : W) (l : List W) : (insertWire x l).Perm (x :: l) := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [insertWire]
      split
      · rfl
      · exact (ih.cons y).trans (.swap ..)
  induction ws with
  | nil => rfl
  | cons a t ih => exact (insert_perm a (canonical t)).trans (ih.cons a)

def checkedLookup {p : List W → Bool} (count : Nat)
    (pick : Nat → {b : List (List W) // b.all p = true}) (ws : List W) : Bool :=
  (pick (MonotoneReplay.Frontier.hashState ws % count)).val.contains
    (MonotoneReplay.Frontier.canonical ws)

theorem checkedLookup_sound {k : Nat} {blocked : List W → Bool}
    (ih : Sound k blocked) (count : Nat)
    (pick : Nat → {b : List (List W) // b.all (step k blocked) = true}) :
    Sound (k+1) (checkedLookup count pick) := by
  intro g hg ws nd ok
  let sorted := MonotoneReplay.Frontier.canonical ws
  let entry := pick (MonotoneReplay.Frontier.hashState ws % count)
  have mem : sorted ∈ entry.val := List.contains_iff_mem.mp ok
  have good := List.all_eq_true.mp entry.property _ mem
  have hp : sorted.Perm ws := canonical_perm ws
  have eq : sorted.toFinset = ws.toFinset := by
    ext w
    simpa only [List.mem_toFinset] using hp.mem_iff
  rw [← eq]
  exact step_sound hg (ih g hg) (hp.nodup_iff.mpr nd) good
theorem exclude_build {g : W} (hg : g = goal ∨ g = ~~~goal) {k : Nat} (roots : List W) (distinct : roots.Nodup)
    (blocked : List W → Bool)
    (deads : ∀ ws, ws.Nodup → blocked ws = true → ¬live basicOps g k ws.toFinset)
    (check : roots.sublists.all (fun ws => !permitted k ws || blocked ws) = true) :
    ¬build basicOps g k roots.toFinset := by
  intro b
  obtain ⟨s, hs, hl⟩ := compress b
  let ws := roots.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have nd : ws.Nodup := distinct.filter _
  have hl' : live basicOps g k ws.toFinset := eq.symm ▸ hl
  have pass := List.all_eq_true.mp check ws (List.mem_sublists.mpr (List.filter_sublist ..))
  simp [permitted_of_live hg nd hl'] at pass
  exact deads ws nd pass hl'

theorem lower {n : ℕ} {f : F} (columns roots : List W)
    (distinct : roots.Nodup)
    (valid : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (sample : Rep (point columns) f goal)
    (blocked : List W → Bool) (sound : Sound n blocked)
    (check : roots.sublists.all (fun ws => !permitted n ws || blocked ws) = true) : Low (n+1) f := by
  intro k p
  by_contra! small
  have repr : ∀ u ∈ stock, ∃ w, Rep (point columns) u w ∧ holds roots.toFinset w := by
    rintro u ⟨i,rfl⟩
    exact ⟨columns.getD i.val 0, fun _ => rfl, root_at columns roots valid i.val⟩
  have h := project_prog (queries := point columns) (g := goal)
    (by decide) (by decide) p sample roots.toFinset repr
  have bound : k ≤ n := by omega
  rcases h with h | h
  · exact exclude_build (.inl rfl) roots distinct blocked (sound _ (.inl rfl)) check (build_extend h bound)
  · exact exclude_build (.inr rfl) roots distinct blocked (sound _ (.inr rfl)) check (build_extend h bound)

end FreeFrontier

namespace RowSeparation
open Gates.CoreSearch

def compatibleRows (i : Fin 32) : List W → W
  | [] => goal
  | w :: ws => (if w[i.val]'(by omega) then w else ~~~w) &&& compatibleRows i ws

private theorem compatibleRows_bit (i : Fin 32) (j : Fin 64) (ws : List W) :
    (compatibleRows i ws)[j.val] = true ↔ goal[j.val] = true ∧
      ∀ w ∈ ws, w[i.val]'(by omega) = w[j.val] := by
  induction ws with
  | nil => simp [compatibleRows]
  | cons w ws ih =>
    cases a : w[i.val]'(by omega) <;> cases b : w[j.val] <;>
      simp [compatibleRows,a,b,ih]

private theorem wire_diff (i j : Fin 64) {g : W} {k : Nat} {ws : List W}
    (d : g[i.val] ≠ g[j.val]) (h : live basicOps g k ws.toFinset) :
    ∃ w ∈ ws, w[i.val] ≠ w[j.val] := by
  have step (a b : W) : ∀ z ∈ basicOps a b,
      z[i.val] ≠ z[j.val] → a[i.val] ≠ a[j.val] ∨ b[i.val] ≠ b[j.val] := by
    intro z hz diff
    by_contra! same
    simp [basicOps,ops] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [same.1,same.2] at diff
  simpa using live_separates (fun w : W => w[i.val] ≠ w[j.val]) d step h

private theorem lowBits : ∀ a : Fin 32, goal[a.val]'(by omega) = false := by decide +kernel

theorem of_live {g : W} {k : Nat} {ws : List W}
    (which : g = goal ∨ g = ~~~goal) (h : live basicOps g k ws.toFinset)
    (i : Fin 32) : compatibleRows i ws = 0 := by
  have hi : i.val < 64 := by omega
  apply BitVec.eq_of_getElem_eq
  intro j hj
  by_contra! bad
  have bit : (compatibleRows i ws)[j] = true := by simpa using bad
  obtain ⟨one, same⟩ := (compatibleRows_bit i ⟨j,hj⟩ ws).mp bit
  change goal[j] = true at one
  have zero := lowBits i
  have d : g[i.val] ≠ g[j] := by
    rcases which with rfl|rfl <;> simp [zero,one]
  obtain ⟨w,hw,diff⟩ := wire_diff ⟨i.val,hi⟩ ⟨j,hj⟩ d h
  exact diff (same w hw)

def prune (rows : List (Fin 32)) (blocked : List W → Bool) (ws : List W) : Bool :=
  rows.any (fun i => compatibleRows i ws != 0) || blocked ws

theorem prune_sound {k : Nat} {blocked : List W → Bool} (sound : FreeFrontier.Sound k blocked)
    (rows : List (Fin 32)) : FreeFrontier.Sound k (prune rows blocked) := by
  intro g which ws nd result live
  have none : rows.any (fun i => compatibleRows i ws != 0) = false := by
    simp only [List.any_eq_false]
    intro i _
    simp [of_live which live i]
  have marked : blocked ws = true := by simpa only [prune,none,Bool.false_or] using result
  exact sound g which ws nd marked live

end RowSeparation

namespace SampledCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Gates
open CoreSearch

private def query (i : Fin 64) : X := fun j => i.val.testBit j.val
private def index (x : X) : Fin 64 :=
  ⟨(List.range 6 |>.foldl (fun n j => if x ⟨j%7, Nat.mod_lt _ (by decide)⟩ then n + 2^j else n) 0)%64,
    Nat.mod_lt _ (by decide)⟩
private theorem roundtrip : ∀ i : Fin 64, index (query i) = i := by decide +kernel

theorem cost {k : Nat} (columns : List W) (C : Circuit) (basis : FanInTwo C)
    (agrees : ∀ i, C.eval (columns.map (fun w => columnBit w i)) = columnBit goal i)
    (distinct : columns.Nodup) (blocked : List W → Bool) (sound : FreeFrontier.Sound k blocked)
    (check : columns.sublists.all (fun ws => !FreeFrontier.permitted k ws || blocked ws) = true) :
    k+1+PEqualNP.NotBracket.notCount C ≤ C.size := by
  obtain ⟨gs,o⟩ := C
  let read : W → F := fun w x => columnBit w (index x)
  let ws := columns.map read
  let stock : Set F := {f | f ∈ ws}
  have fit : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    exact ⟨by simpa using (basis g hg).1, (basis g hg).2⟩
  obtain ⟨n,hn,prog⟩ := toProg gs fit o ws stock (fun _ hu => av_mem hu)
  have sample : Rep query (rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o) goal := by
    intro i
    have vals : ws.map (fun f => f (query i)) = columns.map (fun w => columnBit w i) := by
      simp [ws,read,List.map_map,Function.comp_def,roundtrip]
    have eq := fold_eval gs (query i) ws
    rw [vals] at eq
    change _ = columnBit goal i
    rw [← agrees i]
    change _ = (gs.foldl _ (columns.map (fun w => columnBit w i))).getD o false
    exact congrArg (fun w : List Bool => w.getD o false) eq
  have inv : ∀ f ∈ stock, ∃ w, Rep query f w ∧ holds columns.toFinset w := by
    intro f hf
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
    exact ⟨w,fun i => by simp [read,roundtrip],Or.inr (Or.inr ⟨w,List.mem_toFinset.mpr hw,Or.inl rfl⟩)⟩
  have limits := project_prog (queries := query) (g := goal) (by decide) (by decide) prog sample columns.toFinset inv
  have hard : k < n := by
    by_contra! small
    rcases limits with h|h
    · exact FreeFrontier.exclude_build (.inl rfl) columns distinct blocked (sound _ (.inl rfl)) check (build_extend h small)
    · exact FreeFrontier.exclude_build (.inr rfl) columns distinct blocked (sound _ (.inr rfl)) check (build_extend h small)
  have total := List.length_eq_length_filter_add (l := gs) isNot
  have same : (gs.filter isNot).length = PEqualNP.NotBracket.notCount ⟨gs,o⟩ := by
    unfold PEqualNP.NotBracket.notCount
    congr 2
    funext gate
    cases e : gate.op <;> simp [isNot,e]
  change k+1+_ ≤ gs.length
  omega

def reject (rows : List (Fin 32)) : Nat → List W → Bool
  | 0 => FreeFrontier.start
  | k+1 => RowSeparation.prune rows (FreeFrontier.step k (reject rows k))

theorem reject_sound (rows : List (Fin 32)) (k : Nat) : FreeFrontier.Sound k (reject rows k) := by
  induction k with
  | zero => exact FreeFrontier.start_sound
  | succ k ih => exact RowSeparation.prune_sound (fun g hg ws nd => FreeFrontier.step_sound hg (ih g hg) nd) rows

end SampledCircuit

namespace MonotoneEvaluation
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PhysicalRestriction

theorem readGate (op : GateOp) (good : op = .and ∨ op = .or)
    (inputs : List Nat) {u v : Nat → Bool} (le : ∀ i, u i ≤ v i) :
    op.eval (inputs.map u) ≤ op.eval (inputs.map v) := by
  rcases good with rfl | rfl
  · induction inputs with
    | nil => exact le_rfl
    | cons i is ih =>
      exact (by decide : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a && c) ≤ (b && d))
        _ _ _ _ (le i) ih
  · induction inputs with
    | nil => exact le_rfl
    | cons i is ih =>
      exact (by decide : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a || c) ≤ (b || d))
        _ _ _ _ (le i) ih

theorem fold (gs : List Gate) (good : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (xs ys : List Bool) (size : xs.length = ys.length)
    (le : ∀ i, xs.getD i false ≤ ys.getD i false) (i : Nat) :
    (gs.foldl ostep xs).getD i false ≤ (gs.foldl ostep ys).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact le i
  | cons g gs ih =>
    apply ih (fun h hh => good h (List.mem_cons_of_mem _ hh)) _ _ (by simpa [ostep_length] using size)
    intro a
    rcases lt_trichotomy a xs.length with h | h | h
    · rw [ostep_lt _ _ _ h, ostep_lt _ _ _ (by omega)]
      exact le a
    · rw [ostep_eq _ _ _ h, ostep_eq _ _ _ (by omega)]
      exact readGate g.op (good g (by simp)) g.inputs le
    · rw [ostep_gt _ _ _ h, ostep_gt _ _ _ (by omega)]

theorem computes {n : Nat} {c : Circuit} (fit : Monotone2 c) :
    Monotone (fun x : Fin n → Bool => c.eval (List.ofFn x)) := by
  intro x y hxy
  apply fold c.gates (fun g hg => (fit g hg).1) _ _ (by simp)
  intro i
  rw [getD_fn, getD_fn]
  split
  · exact hxy _
  · exact le_rfl

end MonotoneEvaluation

namespace TwoDrops
open ElevenGateFamily PhysicalRestriction PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Gates

abbrev Ordered (x y : List Bool) := ∀ i, x.getD i false ≤ y.getD i false
abbrev value (g : Gate) (x : List Bool) := g.op.eval (g.inputs.map (fun i => x.getD i false))

theorem advance (g : Gate) {x y : List Bool} (len : x.length = y.length)
    (order : Ordered x y) (gate : value g x ≤ value g y) : Ordered (ostep x g) (ostep y g) := by
  intro i
  rcases lt_trichotomy i x.length with h | h | h
  · rw [ostep_lt _ _ _ h,ostep_lt _ _ _ (by omega)]
    exact order i
  · rw [ostep_eq _ _ _ h,ostep_eq _ _ _ (by omega)]
    exact gate
  · rw [ostep_gt _ _ _ h,ostep_gt _ _ _ (by omega)]

private theorem after_one (gs : List Gate)
    (fit : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (budget : (gs.filter isNot).length ≤ 1)
    (a b c d : List Bool) (ab : a.length = b.length) (bc : b.length = c.length) (cd : c.length = d.length)
    (lab : Ordered a b) (lbc : Ordered b c) (lcd : Ordered c d) :
    Ordered (gs.foldl ostep a) (gs.foldl ostep b) ∨ Ordered (gs.foldl ostep c) (gs.foldl ostep d) := by
  induction gs generalizing a b c d with
  | nil => exact Or.inl lab
  | cons g gs ih =>
    have tail := fun h hh => fit h (List.mem_cons_of_mem g hh)
    by_cases hn : g.op = .not
    · have none : gs.filter isNot = [] := by
        simpa [List.filter_cons, isNot, hn] using budget
      have mono : ∀ h ∈ gs, h.op = .and ∨ h.op = .or := by
        intro h mem
        rcases tail h mem with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · have bad : h ∈ gs.filter isNot := List.mem_filter.mpr ⟨mem,by simp [isNot,e]⟩
          simp [none] at bad
      have survive : value g a ≤ value g b ∨ value g c ≤ value g d := by
        cases inp : g.inputs with
        | nil => simp [value,hn,inp]
        | cons i rest =>
          simpa [value,hn,inp,GateOp.eval] using
            (by decide : ∀ s t u v : Bool, s ≤ t → t ≤ u → u ≤ v → (!s) ≤ (!t) ∨ (!u) ≤ (!v))
              _ _ _ _ (lab i) (lbc i) (lcd i)
      rcases survive with keep | keep
      · exact Or.inl (MonotoneEvaluation.fold gs mono _ _ (by simpa [ostep_length] using ab) (advance g ab lab keep))
      · exact Or.inr (MonotoneEvaluation.fold gs mono _ _ (by simpa [ostep_length] using cd) (advance g cd lcd keep))
    · have good : g.op = .and ∨ g.op = .or := by rcases fit g (by simp) with h|h|h <;> tauto
      have keep {x y : List Bool} (len : x.length = y.length) (ord : Ordered x y) :=
        advance g len ord (MonotoneEvaluation.readGate g.op good g.inputs ord)
      have budget' : (gs.filter isNot).length ≤ 1 := by
        rcases good with h|h <;> simpa [List.filter_cons,isNot,h] using budget
      apply ih tail budget' (ostep a g) (ostep b g) (ostep c g) (ostep d g)
        (by simpa [ostep_length] using ab) (by simpa [ostep_length] using bc) (by simpa [ostep_length] using cd)
        (keep ab lab) (keep bc lbc) (keep cd lcd)

def Drops {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ a b c d, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ f a = true ∧ f b = false ∧ f c = true ∧ f d = false

theorem two_negations {n : Nat} {f : (Fin n → Bool) → Bool} (drops : Drops f) (C : Circuit)
    (fit : FanInTwo C) (eq : ∀ x, C.eval (List.ofFn x) = f x) : 2 ≤ (C.gates.filter isNot).length := by
  by_contra! small
  obtain ⟨a,b,c,d,ab,bc,cd,va,vb,vc,vd⟩ := drops
  have ord {s t : Fin n → Bool} (h : s ≤ t) : Ordered (List.ofFn s) (List.ofFn t) := by
    intro i
    rw [getD_fn,getD_fn]
    split
    · exact h _
    · exact le_rfl
  have pairs := after_one C.gates (fun g hg => by simpa using (fit g hg).1) (by omega)
    (List.ofFn a) (List.ofFn b) (List.ofFn c) (List.ofFn d) (by simp) (by simp) (by simp)
    (ord ab) (ord bc) (ord cd)
  rcases pairs with h|h
  · have bad : C.eval (List.ofFn a) ≤ C.eval (List.ofFn b) := h C.output
    simp [eq,va,vb] at bad
    exact (by decide : ¬ (true ≤ false)) bad
  · have bad : C.eval (List.ofFn c) ≤ C.eval (List.ofFn d) := h C.output
    simp [eq,vc,vd] at bad
    exact (by decide : ¬ (true ≤ false)) bad

end TwoDrops

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Gates Gates.CoreSearch
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def target (x : Fin 5 → Bool) := (2725740544 : Nat).testBit (tableIndex x)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def columns : List W := [8817651858224556714, 7248867171062631628, 8583235753993138416, 8655363787710168832, 13830550049022509056]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def negatives : List (Fin 32) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire0 : Gates.CoreSearch.W := 1077302528
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire1 : Gates.CoreSearch.W := 11197876899211771904
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire2 : Gates.CoreSearch.W := 11522453040971251712
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire3 : Gates.CoreSearch.W := 13830550049018970112
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire4 : Gates.CoreSearch.W := 13830550049022509056
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire5 : Gates.CoreSearch.W := 18446744069989173384
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire6 : Gates.CoreSearch.W := 1893360829206635042
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire7 : Gates.CoreSearch.W := 1893360829240748586
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire8 : Gates.CoreSearch.W := 2632673149810737152
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire9 : Gates.CoreSearch.W := 34113544
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire10 : Gates.CoreSearch.W := 36064015801945100
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire11 : Gates.CoreSearch.W := 4039169764092674048
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire12 : Gates.CoreSearch.W := 4201457834967793664
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire13 : Gates.CoreSearch.W := 577024255234805504
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire14 : Gates.CoreSearch.W := 595056262078040586
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire15 : Gates.CoreSearch.W := 6924291028983808128
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire16 : Gates.CoreSearch.W := 6924291029017921672
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire17 : Gates.CoreSearch.W := 6924291029524174080
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire18 : Gates.CoreSearch.W := 6924291029524700416
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire19 : Gates.CoreSearch.W := 7212803155260686528
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire20 : Gates.CoreSearch.W := 7248867171062631628
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire21 : Gates.CoreSearch.W := 7284931186830430416
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire22 : Gates.CoreSearch.W := 8078339532475363328
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire23 : Gates.CoreSearch.W := 8078339533549499648
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire24 : Gates.CoreSearch.W := 8222595596146516128
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire25 : Gates.CoreSearch.W := 8240627604063887530
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire26 : Gates.CoreSearch.W := 8583235753993138416
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire27 : Gates.CoreSearch.W := 8655363786632866304
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire28 : Gates.CoreSearch.W := 8655363787709642496
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire29 : Gates.CoreSearch.W := 8655363787710168832
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire30 : Gates.CoreSearch.W := 8673395795627540234
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire31 : Gates.CoreSearch.W := 8817651858190443170
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire32 : Gates.CoreSearch.W := 8817651858224556714
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire33 : Gates.CoreSearch.W := 8817651858731335458
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire34 : Gates.CoreSearch.W := 8817651859301859242
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire35 : Gates.CoreSearch.W := 9178292016037065458
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire36 : Gates.CoreSearch.W := 9629092214054715392
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire37 : Gates.CoreSearch.W := 9791380284929835008
open Gates.CoreSearch
namespace MemoK1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 0 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] FreeFrontier.start)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 0 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] FreeFrontier.start)) = true} :=
  ⟨b0,ok0⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 1 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 1 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound FreeFrontier.start_sound [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) 1 pick
end MemoK1
open Gates.CoreSearch
namespace MemoK2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire16, wire17, wire4], [wire16, wire22, wire3]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 1 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK1.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 1 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK1.blocked)) = true} :=
  ⟨b0,ok0⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 1 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 2 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK1.sound [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) 1 pick
end MemoK2
open Gates.CoreSearch
namespace MemoK3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire6, wire23, wire32, wire4], [wire7, wire16, wire29, wire4], [wire16, wire23, wire32, wire4], [wire16, wire28, wire32, wire4], [wire17, wire20, wire32, wire4], [wire19, wire29, wire32, wire2], [wire20, wire22, wire32, wire3], [wire20, 8078339532475756544, wire32, wire4], [wire20, wire23, wire32, wire4], [wire20, wire28, wire32, wire4], [wire20, wire29, 8817651858224030378, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b1 : List (List W) := [[wire0, wire16, wire22, wire4], [wire6, wire25, wire29, wire4], [wire15, wire29, wire32, wire2], [wire16, wire18, wire26, wire4], [wire16, wire26, wire29, wire3], [wire16, wire29, wire31, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok1 : b1.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK2.blocked)) = true} :=
  (if i<1 then ⟨b0,ok0⟩ else ⟨b1,ok1⟩)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 2 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 3 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK2.sound [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) 2 pick
end MemoK3
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire0, wire16, wire26, wire29, wire4], [wire6, wire16, wire26, wire29, wire4], [wire12, wire16, wire26, wire29, wire4], [wire16, wire26, wire29, wire32, wire2]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b1 : List (List W) := [[wire10, wire19, wire29, wire32, wire4], [wire14, wire6, wire29, wire32, wire4], [wire14, wire16, wire29, wire32, wire4], [wire6, wire19, wire29, wire32, wire4], [wire6, wire24, wire29, wire32, wire4], [wire6, wire26, wire29, wire32, wire4], [wire6, wire26, wire32, wire33, wire4], [wire8, wire19, wire29, wire32, wire4], [wire12, wire20, wire24, wire29, wire4], [wire16, wire19, wire29, wire32, wire4], [wire16, wire24, wire29, wire32, wire4], [wire16, wire26, wire29, wire32, wire4], [wire16, wire26, wire29, wire32, wire5], [wire16, wire26, wire29, wire36, wire4], [6960355044785753228, wire26, wire29, wire32, wire4], [7248867171060254924, wire26, wire29, wire32, wire4], [wire20, wire26, wire29, wire32, wire2], [wire20, wire26, wire29, wire32, 13830550050096272640], [wire20, wire26, wire29, 9629092214339945540, wire4], [wire20, wire26, wire29, 9629092214390280272, wire4], [7248867172137557452, wire26, wire29, wire32, wire4], [7320995202632375516, wire26, wire29, wire32, wire4], [wire26, wire29, wire32, 11197876899413110832, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok1 : b1.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b2 : List (List W) := [[324576142078823500, wire20, wire29, wire32, wire4], [324576143119635780, wire20, wire26, wire29, wire4], [wire14, wire20, wire29, wire32, wire4], [wire7, wire20, wire29, wire32, wire4], [1893360830281560866, wire26, wire29, wire32, wire4], [wire19, wire20, wire29, wire32, wire4], [wire19, wire29, wire32, wire1, wire4], [7212803155294800072, wire26, wire29, wire32, wire4], [7212803155462025456, wire20, wire29, wire32, wire4], [7248867170777401480, wire26, wire29, wire32, wire4], [wire20, wire24, wire29, wire32, wire4], [wire20, wire24, wire29, wire36, wire4], [wire20, 8222595596149682336, wire29, wire32, wire4], [wire20, 8294723627716260016, wire29, wire32, wire4], [wire20, 8511107722423394528, wire29, wire32, wire4], [wire20, 8583235753989972208, wire29, wire32, wire4], [wire20, wire26, 8655363786636405248, wire32, wire4], [wire20, wire26, 8655363787203390088, wire29, wire4], [wire20, wire26, wire29, 8817651855934457992, wire4], [wire20, wire26, wire29, 8817651857511524864, wire4], [wire20, wire26, wire29, wire32, 11522453040968990720], [wire20, wire26, wire29, wire32, wire3], [wire20, wire26, wire29, wire32, wire5], [wire20, wire26, wire29, 9629092215128478976, wire4], [wire20, wire26, wire32, wire33, wire4], [wire20, 8583235755067274736, wire29, wire32, wire4], [wire20, wire29, wire32, 9863508316482604044, wire4], [wire20, wire29, wire32, wire4, 17869719818411831536], [wire26, wire29, wire32, 11197876901501870626, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok2 : b2.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b3 : List (List W) := [[wire20, wire23, wire32, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok3 : b3.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b4 : List (List W) := [[wire0, wire20, wire22, wire32, wire4], [wire13, wire20, wire22, wire32, wire4], [wire6, wire18, wire26, wire32, wire4], [wire16, wire26, wire27, wire29, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok4 : b4.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b5 : List (List W) := [[324576142613646540, wire20, wire29, wire32, wire4], [577024254160669184, wire20, wire29, wire32, wire4], [577024255237971712, wire20, wire29, wire32, wire4], [wire14, wire20, wire24, wire29, wire4], [wire14, wire20, wire30, wire32, wire4], [1731072759261183744, wire20, wire29, wire32, wire4], [1965488860776378930, wire26, wire29, wire32, wire4], [wire11, wire20, wire22, wire32, wire4], [6924291028448985088, wire20, wire29, wire32, wire4], [6924291029020298376, wire26, wire29, wire32, wire4], [wire18, wire20, wire26, wire32, wire4], [7248867171012296896, wire26, wire29, wire32, wire4], [7248867171061842124, wire20, wire29, wire32, wire4], [wire20, wire22, wire32, wire34, wire4], [wire20, 8583235752986505216, wire29, wire32, wire4], [wire20, wire26, 8655363784488930304, wire32, wire4], [wire20, wire26, 8655363784488939520, wire32, wire4], [wire20, wire26, wire29, 8817651856035127456, wire4], [wire20, wire26, wire30, wire32, wire4], [wire20, wire26, wire32, 9791380285785473228, wire4], [wire20, wire26, wire32, 9791380285936468208, wire4], [wire20, 8619299769760969972, wire29, wire32, wire4], [wire20, 8655363787709379328, wire29, wire32, wire4], [wire20, wire29, wire32, 9863508319653498624, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok5 : b5.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b6 : List (List W) := [[wire9, wire16, wire29, wire32, wire4], [wire10, wire6, wire29, wire32, wire4], [wire10, wire16, wire29, wire32, wire4], [wire13, wire6, wire29, wire32, wire4], [wire13, wire16, wire29, wire32, wire4], [wire6, wire21, wire29, wire32, wire4], [wire6, wire29, wire32, wire35, wire4], [wire15, wire16, wire29, wire32, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok6 : b6.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b7 : List (List W) := [[789504, wire20, wire29, wire32, wire4], [wire9, wire20, wire29, wire32, wire4], [wire10, wire20, wire29, wire32, wire4], [wire13, wire20, wire29, wire32, wire4], [wire14, wire20, wire23, wire32, wire4], [595056263152176906, wire20, wire29, wire32, wire4], [613088271035961100, wire20, wire29, wire32, wire4], [739312325752359594, wire20, wire29, wire32, wire4], [wire6, wire22, wire29, wire32, wire4], [wire15, wire20, wire29, wire32, wire4], [wire16, wire22, wire29, wire32, wire4], [wire20, wire21, wire29, wire32, wire4], [wire20, 7429187249966760176, wire29, wire32, wire4], [wire20, 8078339532472197120, wire29, wire32, wire4], [wire20, wire23, wire26, wire32, wire4], [wire20, wire23, wire29, wire32, wire4], [wire20, 8222595596482081008, wire29, wire32, wire4], [wire20, wire25, wire29, wire32, wire4], [wire20, 8366851659287064768, wire29, wire32, wire4], [wire20, 8438979690318819408, wire29, wire32, wire4], [wire20, 8601267761910509818, wire29, wire32, wire4], [wire20, 8619299769794294012, wire29, wire32, wire4], [wire20, wire29, wire31, wire32, wire4], [wire20, wire29, wire32, 9160260009227154416, wire4], [wire20, wire29, wire32, wire35, wire4], [wire20, wire29, wire32, wire4, 17851687810536796400]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok7 : b7.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b8 : List (List W) := [[631120277845872142, wire20, wire29, wire32, wire4], [6924291029303151820, wire26, wire29, wire32, wire4], [7248867170206993408, wire26, wire29, wire32, wire4], [7248867171028518084, wire20, wire29, wire32, wire4], [wire20, wire22, wire29, wire32, wire4], [wire20, wire22, wire32, wire37, wire4], [wire20, 8078339533481996528, wire29, wire32, wire4], [wire20, 8294723627181436976, wire29, wire32, wire4], [wire20, 8583235753657573536, wire29, wire32, wire4], [wire20, 8583235753791799488, wire29, wire32, wire4], [wire20, wire26, wire29, wire32, 18446744069418765312], [wire20, wire26, wire32, 9791380285642866858, wire4], [wire20, wire29, wire32, 9863508318621698570, wire4], [wire20, wire29, wire32, wire4, 18410680054673797360], [wire26, wire29, wire32, 11197876902433010432, wire4], [wire26, wire29, wire32, wire4, 16553383243357867212]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok8 : b8.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK3.blocked)) = true} :=
  (if i<4 then (if i<2 then (if i<1 then ⟨b0,ok0⟩ else ⟨b1,ok1⟩) else (if i<3 then ⟨b2,ok2⟩ else ⟨b3,ok3⟩)) else (if i<6 then (if i<5 then ⟨b4,ok4⟩ else ⟨b5,ok5⟩) else (if i<7 then ⟨b6,ok6⟩ else (if i<8 then ⟨b7,ok7⟩ else ⟨b8,ok8⟩))))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 9 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 4 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK3.sound [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) 9 pick
end MemoK4
open Gates.CoreSearch
namespace MemoK5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[162288071591690410, wire20, wire26, wire29, wire32, wire4], [324576142044709956, wire20, wire26, wire29, wire32, wire4], [324576142612857036, wire20, wire26, wire29, wire32, wire4], [504896221517775088, wire20, wire26, wire29, wire32, wire4], [wire14, wire20, wire26, wire29, wire32, wire4], [1370432598732451888, wire20, wire26, wire29, wire32, wire4], [1731072759260394240, wire20, wire26, wire29, wire32, wire4], [wire11, wire20, wire26, wire29, wire32, wire4], [4616194021251894476, wire20, wire26, wire29, wire32, wire4], [4616194021402898672, wire20, wire26, wire29, wire32, wire4], [4616194023256763050, wire20, wire26, wire29, wire32, wire4], [4616194023617494784, wire20, wire26, wire29, wire32, wire4], [6924291028449774592, wire20, wire26, wire29, wire32, wire4], [wire19, wire20, wire26, wire29, wire32, wire4], [wire20, wire22, wire26, wire29, wire32, wire4], [wire20, wire24, wire26, wire29, wire32, wire4], [wire20, wire26, wire27, wire29, wire32, wire4], [wire20, wire26, wire29, wire32, wire34, wire4], [wire20, wire26, wire29, wire32, 8979939930323025868, wire4], [wire20, wire26, wire29, wire32, 9142228000269266670, wire4], [wire20, wire26, wire29, wire32, 9178292016071179002, wire4], [wire20, wire26, wire29, wire32, wire36, wire4], [wire20, wire26, wire29, wire32, wire37, wire4], [wire20, wire26, wire29, wire32, 9863508316432269312, wire4], [wire20, wire26, wire29, wire32, wire1, wire4], [wire20, wire26, wire29, wire32, wire4, 18446744070274403532], [wire20, wire26, wire29, wire32, wire4, 18446744070425407728], [wire20, wire26, wire29, wire32, wire4, 18446744072279272106], [wire20, wire26, wire29, wire32, wire4, 18446744072640003840]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b1 : List (List W) := [[wire10, wire20, wire29, wire32, wire4], [wire13, wire20, wire29, wire32, wire4], [wire6, wire26, wire29, wire32, wire4], [wire16, wire26, wire29, wire32, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok1 : b1.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b2 : List (List W) := [[wire0, wire20, wire26, wire29, wire32, wire4], [wire10, wire20, wire26, wire29, wire32, wire4], [360640157846622288, wire20, wire26, wire29, wire32, wire4], [wire13, wire20, wire26, wire29, wire32, wire4], [wire14, wire20, wire29, wire32, wire4], [wire6, wire20, wire26, wire29, wire32, wire4], [wire8, wire20, wire26, wire29, wire32, wire4], [3967041732590239744, wire20, wire26, wire29, wire32, wire4], [wire12, wire20, wire26, wire29, wire32, wire4], [wire16, wire20, wire26, wire29, wire32, wire4], [wire19, wire20, wire29, wire32, wire4], [wire20, wire22, wire29, wire32, wire4], [wire20, wire24, wire29, wire32, wire4], [wire20, wire26, 8619299769795083516, wire29, wire32, wire4], [wire20, wire26, wire29, wire32, 9160260009227943920, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok2 : b2.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK4.blocked)) = true} :=
  (if i<1 then ⟨b0,ok0⟩ else (if i<2 then ⟨b1,ok1⟩ else ⟨b2,ok2⟩))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 3 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 5 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK4.sound [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) 3 pick
end MemoK5
open Gates.CoreSearch
namespace MemoK6
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire20, wire26, wire29, wire32, wire4]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 5 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK5.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 5 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] MemoK5.blocked)) = true} :=
  ⟨b0,ok0⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 1 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 6 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK5.sound [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) 1 pick
end MemoK6

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (fit : HasCircuitSize 5 target s) : 9 ≤ s := by
  obtain ⟨C,hf,hs,hr⟩ := fit
  have binary : 7 + PEqualNP.NotBracket.notCount C ≤ C.size := by
    apply SampledCircuit.cost (k := 6) columns C hf ?_ (by decide +kernel)
      (RowSeparation.prune negatives MemoK6.blocked)
      (RowSeparation.prune_sound MemoK6.sound negatives) (by decide +kernel)
    intro z
    have sample := (by decide +kernel : ∀ i : Fin 64, ∃ x : Fin 5 → Bool,
      columns.map (fun w => columnBit w i) = List.ofFn x ∧ target x = columnBit goal i) z
    obtain ⟨x,hx,hbit⟩ := sample
    rw [hx,hr,hbit]
  let pt (r : Nat) : Fin 5 → Bool := fun j => r.testBit j.val
  have neg := TwoDrops.two_negations (f := target)
    ⟨pt 16,pt 24,pt 25,pt 27,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩ C hf hr
  have same : (C.gates.filter isNot).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 2
    funext gate
    cases e : gate.op <;> simp [isNot,e]
  omega

end CheckedLower

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem targetStep0 : Exact 6 (tab 6 18446557156715803184) 10 ↔ Exact 5 (tab 5 4283825714) 9 := by
  let q : Fin 6 → Fin 6 := (![0,1,2,4,5,3])
  let r : Fin 6 → Fin 6 := (![0,1,2,5,3,4])
  have eq : tab 6 18446557156715803184 = (fun x => (FreshInputExact.extend (tab 5 4283825714) 0 true) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  exact FreshInputExact.exact_extension_iff 0 (by decide +kernel : ∃ x : Fin 5 → Bool, tab 5 4283825714 (Function.update x 0 false) ≠ tab 5 4283825714 (Function.update x 0 true)) true

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private def smallCircuit : Circuit := ⟨[⟨.not,[0]⟩,⟨.and,[5,4]⟩,⟨.or,[1,4]⟩,⟨.not,[7]⟩,⟨.or,[3,8]⟩,⟨.or,[0,7]⟩,⟨.or,[2,10]⟩,⟨.and,[9,11]⟩,⟨.or,[6,12]⟩],13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem smallOptimum : Exact 5 (tab 5 4283825714) 9 := by
  constructor
  · exact ⟨smallCircuit,by simp [smallCircuit,FanInTwo],by decide +kernel,by decide +kernel⟩
  · intro j lt fit
    let q : Fin 5 → Fin 5 := (![4,1,2,0,3])
    let r : Fin 5 → Fin 5 := (![3,1,2,4,0])
    have eq : tab 5 4283825714 = (fun x => (CircuitDuality.dual CheckedLower.target) (x ∘ q)) := funext (by decide +kernel)
    rw [eq] at fit
    have src := (InputWiring.embedding_size q r (by decide +kernel : ∀ i, r (q i) = i) (CircuitDuality.dual CheckedLower.target) j).mpr fit
    have src := (CircuitDuality.dual_budget CheckedLower.target (by decide +kernel) (by decide +kernel) j).mpr src
    exact (Nat.not_le_of_lt lt) (CheckedLower.lower j src)

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem result : Exact 6 (tab 6 18446557156715803184) 10 := by
  exact (targetStep0.mpr smallOptimum)
end PEqualNP.Outside.V_meta_126783__k10.Transfer

theorem PEqualNP.Outside.V_meta_126783__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446557156715803184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446557156715803184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  have h := PEqualNP.Outside.V_meta_126783__k10.Transfer.result
  exact ⟨h.1, fun s small => Nat.le_of_not_gt (fun lt => h.2 s lt small)⟩
