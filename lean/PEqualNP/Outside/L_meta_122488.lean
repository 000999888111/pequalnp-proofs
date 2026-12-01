import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_122488
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace Restrict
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
end Restrict
namespace Wiring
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

theorem rewire_size (q : Fin n → Fin m) (g : (Fin n → Bool) → Bool) {s : ℕ}
    (h : HasCircuitSize n g s) : HasCircuitSize m (fun x => g (x ∘ q)) s := by
  obtain ⟨c, fit, size, computes⟩ := h
  refine ⟨renameCircuit q c, ?_, ?_, ?_⟩
  · intro gate hg
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    simpa [renameGate] using fit w hw
  · simpa [Circuit.size, renameCircuit] using size
  · intro x
    obtain ⟨more, left, right⟩ := trace q x c.gates []
    simp only [List.append_nil] at left right
    change (renameCircuit q c).eval (List.ofFn x) = g (x ∘ q)
    rw [← computes (x ∘ q)]
    change ((c.gates.map (renameGate q)).foldl step (List.ofFn x)).getD (wire q c.output) false =
      (c.gates.foldl step (List.ofFn (x ∘ q))).getD c.output false
    rw [left, right, readWire]
end Wiring
namespace Core

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 6 → Bool
abbrev F := X → Bool

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 6) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 6) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 6) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

def LI (i : Fin 6) (f : F) : Prop := Ind i f ∨ ∃ e, f = fun x => xor (x i) e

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

theorem restrict {i : Fin 6} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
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

theorem strict {i : Fin 6} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

theorem li_smp {i c f} (h : LI i f) : Smp i c f := by
  rcases h with h | ⟨e, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨xor c e, by funext x; simp [rs]⟩

theorem kill {i : Fin 6} {t : Bool} {a b : F} (h : (∃ e, a = fun x => xor (x i) e) ∨
    ∃ e, b = fun x => xor (x i) e) : ∃ c, Cst (rs i c (comb t a b)) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]

theorem double {i : Fin 6} {s : Set F} {f k} (p : Prog s f k) (hs : ∀ u ∈ s, LI i u)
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

def stock : Set F := Set.range fun (i : Fin 6) (x : X) => x i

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
    (List.ofFn fun (i : Fin 6) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 6) (x : X) => x i)) o = f := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem boundaryReplay0 : CoreSearch.replay 3 [18446743927680663433, 18446744017874976786, 472446402596] = false := by decide +kernel

def target : F := fun x => Nat.testBit (18446744060824451584 * 2 ^ 64 + 18446744060824451584) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or,[0,2]⟩,⟨.and,[6,3]⟩,⟨.or,[7,4]⟩,⟨.or,[1,2]⟩,⟨.or,[9,3]⟩,⟨.and,[8,10]⟩,⟨.or,[11,5]⟩,⟨.or,[8,10]⟩,⟨.and,[12,13]⟩],14⟩
theorem basis : Monotone2 witness := by simp [Monotone2, witness]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem computes : ∀ x : X, witness.eval (List.ofFn x) = target x := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem lower : Low 8 target := (one 1 false (good_at 16 9 0 (by decide +kernel)) (two 0 (good_at 8 12 0 (by decide +kernel)) (good_at 8 8 0 (by decide +kernel)) (one 2 false (good_at 8 24 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 false (rs 0 false (rs 1 false target)))) [0, 0, 0, 18446743927680663433, 18446744017874976786, 472446402596, 0] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) boundaryReplay0)) (one 3 false (good_at 0 20 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 false (rs 0 true (rs 1 false target)))) [0, 0, 18446743927680663433, 0, 18446744017874976786, 472446402596, 0] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) boundaryReplay0))))

namespace MonotoneReplay

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_122488.Core.CoreSearch (W Rep point columnBit build live)

def ops (a b : W) : Finset W := {a &&& b, a ||| b}

def available (s : Finset W) (w : W) : Prop := w = 0 ∨ w = -1 ∨ w ∈ s

private theorem available_insert {s : Finset W} {a z : W} (h : available s a) :
    available (insert z s) a := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

private theorem combine {s : Finset W} {a b : W} (ha : available s a) (hb : available s b)
    (t : Bool) :
    let z := if t then a &&& b else a ||| b
    available s z ∨ (a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ z ∈ ops a b) := by
  dsimp only
  have andL (x : W) : (-1 : W) &&& x = x := BitVec.allOnes_and
  have orL (x : W) : (-1 : W) ||| x = -1 := BitVec.allOnes_or
  have andR (x : W) : x &&& (-1 : W) = x := BitVec.and_allOnes
  have orR (x : W) : x ||| (-1 : W) = -1 := BitVec.or_allOnes
  rcases ha with rfl | rfl | ha
  · cases t <;> simp_all [available]
  · left
    cases t
    · change available s ((-1 : W) ||| b)
      rw [orL]; exact .inr (.inl rfl)
    · change available s ((-1 : W) &&& b)
      rw [andL]; exact hb
  rcases hb with rfl | rfl | hb
  · cases t <;> simp_all [available]
  · left
    cases t
    · change available s (a ||| (-1 : W))
      rw [orR]; exact .inr (.inl rfl)
    · change available s (a &&& (-1 : W))
      rw [andR]; exact .inr (.inr ha)
  by_cases same : a = b
  · subst b; cases t <;> simp [available, ha]
  · right; refine ⟨ha, hb, same, ?_⟩; cases t <;> simp [ops]

private def represented (q : Fin 64 → X) (s : Finset W) (u : F) :=
  ∃ a, Rep q u a ∧ available s a

private theorem read_rep {q s} {ws : List F} (hw : ∀ u ∈ ws, represented q s u) (i : ℕ) :
    represented q s (rd ws i) := by
  by_cases h : i < ws.length
  · rw [show rd ws i = ws[i] by funext x; simp [rd, h]]
    exact hw _ (List.getElem_mem h)
  · exact ⟨0, fun j => by simp [rd, Nat.le_of_not_lt h, columnBit], .inl rfl⟩

private theorem constant_rep {q s} (b : Bool) : represented q s (fun _ => b) := by
  cases b
  · exact ⟨0, fun _ => by simp [columnBit], .inl rfl⟩
  · exact ⟨-1, fun j => (BitVec.getElem_allOnes j.val j.isLt).symm, .inr (.inl rfl)⟩

private theorem gate_rep {q s ws} (hw : ∀ u ∈ ws, represented q s u) (g : Gate)
    (hg : g.op = .and ∨ g.op = .or) (hsize : g.inputs.length ≤ 2) :
    represented q s (gv ws g) ∨ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, Rep q (gv ws g) z := by
  obtain ⟨op, args⟩ := g
  simp only at hg hsize
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
  · exact .inl (constant_rep (op.eval []))
  · have eq : gv ws ⟨op, [i]⟩ = rd ws i := by
      rcases hg with rfl | rfl <;> funext x <;> simp [gv, GateOp.eval]
    rw [eq]; exact .inl (read_rep hw i)
  · obtain ⟨a, hpa, ha⟩ := read_rep hw i
    obtain ⟨b, hpb, hb⟩ := read_rep hw j
    have go (t : Bool) (e : gv ws ⟨op, [i,j]⟩ = comb t (rd ws i) (rd ws j)) :
        represented q s (gv ws ⟨op, [i,j]⟩) ∨ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧
          ∃ z ∈ ops a b, Rep q (gv ws ⟨op, [i,j]⟩) z := by
      have hp := CoreSearch.rep_comb hpa hpb t
      rw [e]
      rcases combine ha hb t with old | ⟨ma,mb,ne,mem⟩
      · exact .inl ⟨_, hp, old⟩
      · exact .inr ⟨a, ma, b, mb, ne, _, mem, hp⟩
    rcases hg with rfl | rfl
    · exact go true (by funext x; simp [gv, GateOp.eval, comb])
    · exact go false (by funext x; simp [gv, GateOp.eval, comb])
  · simp at hsize

private theorem rep_unique {q f a b} (ha : Rep q f a) (hb : Rep q f b) : a = b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  exact (ha ⟨i,hi⟩).symm.trans (hb ⟨i,hi⟩)

private theorem project {q : Fin 64 → X} {goal : W} (hn : goal ≠ 0) (ht : goal ≠ -1)
    (gs : List Gate) (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (o : ℕ) (ws : List F) (s : Finset W) (hw : ∀ u ∈ ws, represented q s u)
    (target : Rep q (rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o) goal) :
    build ops goal gs.length s := by
  induction gs generalizing ws s with
  | nil =>
    obtain ⟨a, ha, hav⟩ := read_rep hw o
    have eq := rep_unique ha target
    subst a
    exact (hav.resolve_left hn).resolve_left ht
  | cons g gs ih =>
    have tail := fun u hu => hg u (List.mem_cons_of_mem _ hu)
    obtain ⟨hop, len⟩ := hg g (by simp)
    rcases gate_rep hw g hop len with prev | ⟨a,ma,b,mb,ne,z,mz,hz⟩
    · apply Or.inl
      apply ih tail (ws ++ [gv ws g]) s _ target
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hw u hu
      · exact (show u = gv ws g by simpa using hu) ▸ prev
    · refine Or.inr ⟨a, ma, b, mb, ne, z, mz, ?_⟩
      apply ih tail (ws ++ [gv ws g]) (insert z s) _ target
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨a, hp, av⟩ := hw u hu
        exact ⟨a, hp, available_insert av⟩
      · have eq : u = gv ws g := by simpa using hu
        exact eq ▸ ⟨z, hz, .inr (.inr (Finset.mem_insert_self ..))⟩

theorem circuit_build {f : F} (columns roots : List W) (goal : W) (hn : goal ≠ 0) (ht : goal ≠ -1)
    (valid : ∀ i : Fin 6, available roots.toFinset (columns.getD i.val 0))
    (rep : Rep (point columns) f goal)
    (c : Circuit) (fit : Monotone2 c) (he : ∀ x : X, c.eval (List.ofFn x) = f x) :
    build ops goal c.size roots.toFinset := by
  obtain ⟨gs,o⟩ := c
  let primary := List.ofFn fun (i : Fin 6) (x : X) => x i
  apply project hn ht gs (by simpa [Monotone2, Set.mem_insert_iff, Set.mem_singleton_iff] using fit)
    o primary roots.toFinset
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨columns.getD i.val 0, fun _ => rfl, valid i⟩
  · have eq : rd (gs.foldl (fun w g => w ++ [gv w g]) primary) o = f := by
      funext x
      rw [← he x, rd, fold_eval, List.map_ofFn]
      rfl
    exact eq ▸ rep

private def stable (q : Fin 64 → X) (lo hi : X) (u : F) : Prop :=
  ∀ w, Rep q u w → w ≠ 0 → w ≠ -1 → u lo = u hi

private theorem read_stable {q lo hi} {ws : List F} (hw : ∀ u ∈ ws, stable q lo hi u) (i : ℕ) :
    stable q lo hi (rd ws i) := by
  by_cases h : i < ws.length
  · rw [show rd ws i = ws[i] by funext x; simp [rd, h]]
    exact hw _ (List.getElem_mem h)
  · intro _ _ _ _
    simp [rd, Nat.le_of_not_lt h]

private theorem constant_combine {s : Finset W} {a b : W}
    (ha : available s a) (hb : available s b) (t : Bool)
    (simple : a = 0 ∨ a = -1 ∨ b = 0 ∨ b = -1) :
    available s (if t then a &&& b else a ||| b) := by
  have andL (x : W) : (-1 : W) &&& x = x := BitVec.allOnes_and
  have orL (x : W) : (-1 : W) ||| x = -1 := BitVec.allOnes_or
  have andR (x : W) : x &&& (-1 : W) = x := BitVec.and_allOnes
  have orR (x : W) : x ||| (-1 : W) = -1 := BitVec.or_allOnes
  rcases simple with rfl | rfl | rfl | rfl
  · cases t <;> simp_all [available]
  · cases t
    · change available s ((-1 : W) ||| b)
      rw [orL]; exact .inr (.inl rfl)
    · change available s ((-1 : W) &&& b)
      rw [andL]; exact hb
  · cases t <;> simp_all [available]
  · cases t
    · change available s (a ||| (-1 : W))
      rw [orR]; exact .inr (.inl rfl)
    · change available s (a &&& (-1 : W))
      rw [andR]; exact ha

private theorem gate_stable_or_old {q lo hi s ws} (hw : ∀ u ∈ ws, represented q s u)
    (hs : ∀ u ∈ ws, stable q lo hi u) (g : Gate)
    (hg : g.op = .and ∨ g.op = .or) (hsize : g.inputs.length ≤ 2) :
    represented q s (gv ws g) ∨ gv ws g lo = gv ws g hi := by
  obtain ⟨op, args⟩ := g
  simp only at hg hsize
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
  · exact .inr rfl
  · have e : gv ws ⟨op,[i]⟩ = rd ws i := by
      rcases hg with rfl | rfl <;> funext x <;> simp [gv,GateOp.eval]
    rw [e]; exact .inl (read_rep hw i)
  · obtain ⟨a,pa,ha⟩ := read_rep hw i
    obtain ⟨b,pb,hb⟩ := read_rep hw j
    by_cases simple : a = 0 ∨ a = -1 ∨ b = 0 ∨ b = -1
    · left
      have go (t : Bool) : represented q s (comb t (rd ws i) (rd ws j)) :=
        ⟨_, CoreSearch.rep_comb pa pb t, constant_combine ha hb t simple⟩
      rcases hg with rfl | rfl
      · rw [show gv ws ⟨.and,[i,j]⟩ = comb true (rd ws i) (rd ws j) by funext x; simp [gv,GateOp.eval,comb]]
        exact go true
      · rw [show gv ws ⟨.or,[i,j]⟩ = comb false (rd ws i) (rd ws j) by funext x; simp [gv,GateOp.eval,comb]]
        exact go false
    · push Not at simple
      have ea := read_stable hs i a pa simple.1 simple.2.1
      have eb := read_stable hs j b pb simple.2.2.1 simple.2.2.2
      right
      simp [gv,ea,eb]
  · simp at hsize

private theorem project_strict {q : Fin 64 → X} {goal : W} (hn : goal ≠ 0) (ht : goal ≠ -1)
    (gs : List Gate) (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (o : ℕ) (ws : List F) (s : Finset W) (hw : ∀ u ∈ ws, represented q s u)
    (lo hi : X) (hs : ∀ u ∈ ws, stable q lo hi u)
    (target : Rep q (rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o) goal)
    (different : rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o lo ≠
      rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o hi) :
    ∃ k < gs.length, build ops goal k s := by
  induction gs generalizing ws s with
  | nil => exact False.elim (different (read_stable hs o goal target hn ht))
  | cons g gs ih =>
    have tail := fun u hu => hg u (List.mem_cons_of_mem _ hu)
    obtain ⟨hop, len⟩ := hg g (by simp)
    by_cases old : represented q s (gv ws g)
    · refine ⟨gs.length, by simp, project hn ht gs tail o (ws ++ [gv ws g]) s ?_ target⟩
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact hw u h
      · exact (show u = gv ws g by simpa using h) ▸ old
    · obtain ⟨a, ma, b, mb, ne, z, mz, hz⟩ := (gate_rep hw g hop len).resolve_left old
      have eq := (gate_stable_or_old hw hs g hop len).resolve_left old
      obtain ⟨k,lt,run⟩ := ih tail (ws ++ [gv ws g]) (insert z s) (by
        intro u hu
        rcases List.mem_append.mp hu with h | h
        · obtain ⟨a, p, av⟩ := hw u h
          exact ⟨a,p,available_insert av⟩
        · exact (show u = gv ws g by simpa using h) ▸ ⟨z,hz,.inr (.inr (Finset.mem_insert_self ..))⟩)
        (by
          intro u hu
          rcases List.mem_append.mp hu with h | h
          · exact hs u h
          · have e : u = gv ws g := by simpa using h
            exact e ▸ fun _ _ _ _ => eq) target different
      exact ⟨k+1, Nat.succ_lt_succ lt, .inr ⟨a,ma,b,mb,ne,z,mz,run⟩⟩

theorem circuit_build_strict {f : F} (columns roots : List W) (goal : W) (hn : goal ≠ 0) (ht : goal ≠ -1)
    (valid : ∀ i : Fin 6, available roots.toFinset (columns.getD i.val 0))
    (rep : Rep (point columns) f goal) (lo hi : X) (different : f lo ≠ f hi)
    (fixed : ∀ i : Fin 6, lo i = hi i ∨ columns.getD i.val 0 = 0 ∨ columns.getD i.val 0 = -1)
    (c : Circuit) (fit : Monotone2 c) (he : ∀ x : X, c.eval (List.ofFn x) = f x) :
    ∃ k < c.size, build ops goal k roots.toFinset := by
  obtain ⟨gs,o⟩ := c
  let primary := List.ofFn fun (i : Fin 6) (x : X) => x i
  have e : rd (gs.foldl (fun w g => w ++ [gv w g]) primary) o = f := by
    funext x
    rw [← he x, rd, fold_eval, List.map_ofFn]
    rfl
  apply project_strict hn ht gs (by simpa [Monotone2, Set.mem_insert_iff, Set.mem_singleton_iff] using fit)
    o primary roots.toFinset ?_ lo hi ?_ (e ▸ rep) (e ▸ different)
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨columns.getD i.val 0, fun _ => rfl, valid i⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    intro w p nonzero nonones
    have ep : Rep (point columns) (fun x => x i) (columns.getD i.val 0) := fun _ => rfl
    rcases fixed i with eq | c0 | c1
    · exact eq
    · exact False.elim (nonzero ((rep_unique p ep).trans c0))
    · exact False.elim (nonones ((rep_unique p ep).trans c1))

end MonotoneReplay

namespace MonotoneReplay.Frontier
open PEqualNP.Outside.L_meta_122488.Core.CoreSearch
open MonotoneReplay

abbrev negativeRows : Nat := 4
abbrev pairCount : Nat := 32
def mask : W := 4294967295
def goal : W := 68719476720

def separation (w : W) : W :=
  let n := w &&& 15
  let copies := n ||| (n <<< 4) ||| (n <<< 8) ||| (n <<< 12) ||| (n <<< 16) ||| (n <<< 20) ||| (n <<< 24) ||| (n <<< 28)
  (w >>> 4) &&& (mask ^^^ copies) &&& mask

private theorem separation_bit (w : W) (i : Nat) (hi : i < 64) :
    (separation w).getLsbD i =
      ((decide (i < pairCount) && w.getLsbD (negativeRows+i)) && !w.getLsbD (i%negativeRows)) := by
  interval_cases i <;>
    simp (config := { decide := true, ground := true }) [separation, mask, negativeRows]

private theorem and_separation (a b : W) :
    separation (a &&& b) &&& ~~~(separation a ||| separation b) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, separation_bit _ i hi]
  cases decide (i < pairCount) <;> cases a.getLsbD (negativeRows+i) <;> cases b.getLsbD (negativeRows+i) <;>
    cases a.getLsbD (i%negativeRows) <;> cases b.getLsbD (i%negativeRows) <;> simp

private theorem or_separation (a b : W) :
    separation (a ||| b) &&& ~~~(separation a ||| separation b) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, separation_bit _ i hi]
  cases decide (i < pairCount) <;> cases a.getLsbD (negativeRows+i) <;> cases b.getLsbD (negativeRows+i) <;>
    cases a.getLsbD (i%negativeRows) <;> cases b.getLsbD (i%negativeRows) <;> simp

def coverage (ws : List W) : W := ws.foldr (fun w v => separation w ||| v) 0

private theorem coverage_bit (ws : List W) (i : Fin 64) :
    (coverage ws)[i.val] = true ↔ ∃ w ∈ ws, (separation w)[i.val] = true := by
  induction ws with
  | nil => simp [coverage]
  | cons w ws ih =>
    change (separation w ||| coverage ws)[i.val] = true ↔ _
    simp [ih]

theorem coverage_of_live {k : ℕ} {ws : List W}
    (h : live MonotoneReplay.ops goal k ws.toFinset) : coverage ws &&& mask = mask := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and]
  cases v : mask[i] with
  | false => simp
  | true =>
    simp only [Bool.and_true]
    have eg : separation goal = mask := by decide +kernel
    have hg : (separation goal)[i] = true := by rw [eg, v]
    apply (coverage_bit ws ⟨i,hi⟩).mpr
    have step (a b z : W) (hz : z ∈ MonotoneReplay.ops a b)
        (hd : (separation z)[i] = true) : (separation a)[i] = true ∨ (separation b)[i] = true := by
      have e : separation z &&& ~~~(separation a ||| separation b) = 0 := by
        rcases (show z = a &&& b ∨ z = a ||| b by simpa [MonotoneReplay.ops] using hz) with rfl | rfl
        · exact and_separation a b
        · exact or_separation a b
      have bit := congrArg (fun v : W => v[i]) e
      simp [hd] at bit
      cases ha : (separation a)[i] <;> simp_all
    simpa using live_separates (fun w : W => (separation w)[i] = true) hg step h

def permitted (k : ℕ) (ws : List W) : Bool :=
  decide (ws.length ≤ k + 1) && (coverage ws &&& mask == mask)

theorem permitted_of_live {k : ℕ} {ws : List W} (hn : ws.Nodup)
    (h : live MonotoneReplay.ops goal k ws.toFinset) : permitted k ws = true := by
  have sz := live_card h
  rw [List.toFinset_card_of_nodup hn] at sz
  simp [permitted, sz, coverage_of_live h]

def step (k : ℕ) (blocked : List W → Bool) (ws : List W) : Bool :=
  !ws.contains goal && (pairs ws).all fun (a,b,r) =>
    [a &&& b, a ||| b].all fun z =>
      ws.contains z || (keepChoices a b r).all fun kept =>
        !permitted k (z :: kept) || blocked (z :: kept)

theorem step_sound {k : ℕ} {blocked : List W → Bool}
    (ih : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    {ws : List W} (hn : ws.Nodup) (check : step k blocked ws = true) :
    ¬live MonotoneReplay.ops goal (k+1) ws.toFinset := by
  intro h
  simp only [step, Bool.and_eq_true] at check
  obtain ⟨absent, all⟩ := check
  rcases first_live h with done | ⟨a, ha, b, hb, ne, z, hz, fresh, needed, eq, tail⟩
  · have mem : goal ∈ ws := List.mem_toFinset.mp (done ▸ Finset.mem_singleton_self _)
    simp [mem] at absent
  obtain ⟨r,pair,perm⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) ne
  have close {a b : W} (member : (a,b,r) ∈ pairs ws) (hp : ws.Perm (a::b::r))
      (hs : ws.toFinset = insert a (insert b needed)) (hop : z ∈ MonotoneReplay.ops a b) : False := by
    obtain ⟨kept,hk,hnd,hfin⟩ := recover_kept hp hn hs
    have hzout : z ∉ kept := by
      intro hm
      apply fresh
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hm))
    have nd := List.nodup_cons.mpr ⟨hzout,hnd⟩
    have hl : live MonotoneReplay.ops goal k (z :: kept).toFinset := by simpa [hfin] using tail
    have one := List.all_eq_true.mp all (a,b,r) member
    have two := List.all_eq_true.mp one z (by simpa [MonotoneReplay.ops] using hop)
    have notin : z ∉ ws := by simpa using fresh
    have notcontains : ws.contains z = false := by simpa using notin
    simp only [notcontains, Bool.false_or] at two
    have child := List.all_eq_true.mp two kept hk
    simp [permitted_of_live nd hl] at child
    exact ih _ nd child hl
  rcases pair with hp | hp
  · exact close hp perm eq hz
  · apply close hp (perm.trans (.swap ..)) (by rw [eq, Finset.insert_comm])
    simpa [MonotoneReplay.ops, BitVec.and_comm b a, BitVec.or_comm b a] using hz

def insertWire (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertWire x ys

def canonical : List W → List W
  | [] => []
  | x :: xs => insertWire x (canonical xs)

private theorem insert_perm (x : W) (ws : List W) : (insertWire x ws).Perm (x :: ws) := by
  induction ws with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertWire]
    split
    · rfl
    · exact (ih.cons y).trans (.swap ..)

private theorem canonical_perm (ws : List W) : (canonical ws).Perm ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih => exact (insert_perm x (canonical xs)).trans (ih.cons x)

def hashState (ws : List W) : Nat :=
  ws.foldl (fun n w => let a := w.toNat % 65521; n + a*a) 0

def start (ws : List W) : Bool := !ws.contains goal

theorem start_sound (ws : List W) (_nd : ws.Nodup) (h : start ws = true) :
    ¬live MonotoneReplay.ops goal 0 ws.toFinset := by
  intro hl
  have eq : ws.toFinset = {goal} := hl
  have mem : goal ∈ ws := List.mem_toFinset.mp (eq ▸ Finset.mem_singleton_self _)
  simp [start, mem] at h

def checkedLookup {p : List W → Bool} (count : Nat)
    (pick : Nat → {b : List (List W) // b.all p = true}) (ws : List W) : Bool :=
  (pick (hashState ws % count)).val.contains (canonical ws)

theorem checkedLookup_of_sound {k : Nat} {p : List W → Bool}
    (sound : ∀ ws, ws.Nodup → p ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (count : Nat) (pick : Nat → {b : List (List W) // b.all p = true})
    (ws : List W) (nd : ws.Nodup) (ok : checkedLookup count pick ws = true) :
    ¬live MonotoneReplay.ops goal k ws.toFinset := by
  let entry := pick (hashState ws % count)
  have mem : canonical ws ∈ entry.val := List.contains_iff_mem.mp ok
  have check := List.all_eq_true.mp entry.property _ mem
  have hp := canonical_perm ws
  have eq : (canonical ws).toFinset = ws.toFinset := by
    ext w; simpa only [List.mem_toFinset] using hp.mem_iff
  rw [← eq]
  exact sound _ (hp.nodup_iff.mpr nd) check

private theorem extend {j k} {roots : Finset W} (h : build MonotoneReplay.ops goal j roots)
    (hj : j ≤ k) : build MonotoneReplay.ops goal k roots := by
  induction hj with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem exclude_build {k : Nat} (roots : List W) (distinct : roots.Nodup)
    (blocked : List W → Bool)
    (deads : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (check : roots.sublists.all (fun ws => !permitted k ws || blocked ws) = true) :
    ¬build MonotoneReplay.ops goal k roots.toFinset := by
  intro b
  obtain ⟨s, hs, hl⟩ := compress b
  let ws := roots.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have nd : ws.Nodup := distinct.filter _
  have hl' : live MonotoneReplay.ops goal k ws.toFinset := eq.symm ▸ hl
  have pass := List.all_eq_true.mp check ws (List.mem_sublists.mpr (List.filter_sublist ..))
  simp [permitted_of_live nd hl'] at pass
  exact deads ws nd pass hl'

theorem exclude_circuit {f : PEqualNP.Outside.L_meta_122488.Core.F} {k : Nat}
    (columns roots : List W) (distinct : roots.Nodup)
    (valid : ∀ i : Fin 6, available roots.toFinset (columns.getD i.val 0))
    (rep : Rep (point columns) f goal)
    (blocked : List W → Bool)
    (deads : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (check : roots.sublists.all (fun ws => !permitted k ws || blocked ws) = true) :
    ¬ ∃ c : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 c ∧
      c.size ≤ k ∧ ∀ x, c.eval (List.ofFn x) = f x := by
  rintro ⟨c, fit, bound, computes⟩
  have b := circuit_build columns roots goal (by decide) (by decide) valid rep c fit computes
  exact exclude_build roots distinct blocked deads check (extend b bound)

theorem exclude_circuit_strict {f : PEqualNP.Outside.L_meta_122488.Core.F} {k : Nat}
    (columns roots : List W) (distinct : roots.Nodup)
    (valid : ∀ i : Fin 6, available roots.toFinset (columns.getD i.val 0))
    (rep : Rep (point columns) f goal)
    (lo hi : PEqualNP.Outside.L_meta_122488.Core.X) (different : f lo ≠ f hi)
    (fixed : ∀ i : Fin 6, lo i = hi i ∨ columns.getD i.val 0 = 0 ∨ columns.getD i.val 0 = -1)
    (blocked : List W → Bool)
    (deads : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (check : roots.sublists.all (fun ws => !permitted k ws || blocked ws) = true) :
    ¬ ∃ c : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 c ∧
      c.size ≤ k+1 ∧ ∀ x, c.eval (List.ofFn x) = f x := by
  rintro ⟨c, fit, bound, computes⟩
  obtain ⟨j, small, b⟩ := circuit_build_strict columns roots goal (by decide) (by decide)
    valid rep lo hi different fixed c fit computes
  exact exclude_build roots distinct blocked deads check (extend b (by omega))

end MonotoneReplay.Frontier

namespace MonotoneReplay.Frontier

open PEqualNP.Outside.L_meta_122488.Core.CoreSearch

def tryGate (k : Nat) (dead : List W → Bool) (a b z : W) (r : List W)
    (width : Nat) (rest ca cb : W) : Bool :=
  let covered := separation z ||| rest
  let check := fun (n : Nat) (c : W) (ws : List W) =>
    !(decide (n ≤ k + 1) && (c &&& mask == mask)) || dead ws
  check width covered (z :: r) &&
    (check (width+1) (ca ||| covered) (z :: a :: r) &&
    (check (width+1) (cb ||| covered) (z :: b :: r) &&
     check (width+2) (ca ||| cb ||| covered) (z :: a :: b :: r)))

private theorem tryGate_eq (k : Nat) (blocked : List W → Bool) (a b z : W) (r : List W) :
    tryGate k blocked a b z r (r.length+1) (coverage r) (separation a) (separation b) =
      (keepChoices a b r).all (fun kept => !permitted k (z :: kept) || blocked (z :: kept)) := by
  have swap (x y t : W) : x ||| (y ||| t) = y ||| (x ||| t) := by
    rw [← BitVec.or_assoc, BitVec.or_comm x y, BitVec.or_assoc]
  have width : (r.length + 2 ≤ k) = (r.length + 1 < k) := propext (by omega)
  simp [tryGate, keepChoices, permitted, coverage, BitVec.or_assoc, swap,
    BitVec.or_comm, width]

def compactStep (k : Nat) (blocked : List W → Bool) (ws : List W) : Bool :=
  !ws.contains goal && (pairs ws).all fun (a,b,r) =>
    let rest := coverage r
    let width := r.length + 1
    let test := fun z => ws.contains z ||
      tryGate k blocked a b z r width rest (separation a) (separation b)
    test (a &&& b) && test (a ||| b)

theorem compactStep_eq (k : Nat) (blocked : List W → Bool) (ws : List W) :
    compactStep k blocked ws = step k blocked ws := by
  simp [compactStep, step, tryGate_eq]

theorem compactStep_sound {k : Nat} {blocked : List W → Bool}
    (ih : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    {ws : List W} (nd : ws.Nodup) (checked : compactStep k blocked ws = true) :
    ¬live MonotoneReplay.ops goal (k+1) ws.toFinset := by
  rw [compactStep_eq] at checked
  exact step_sound ih nd checked

def exhaustive : Nat → List W → Bool
  | 0 => start
  | k + 1 => compactStep k (exhaustive k)

theorem exhaustive_sound (k : Nat) (ws : List W) (nd : ws.Nodup)
    (checked : exhaustive k ws = true) : ¬live MonotoneReplay.ops goal k ws.toFinset := by
  induction k generalizing ws with
  | zero => exact start_sound ws nd checked
  | succ k ih => exact compactStep_sound ih nd checked

end MonotoneReplay.Frontier
namespace RootCut
open CoreSearch (W live)
open MonotoneReplay.Frontier
abbrev w0 : W := 4027515122
abbrev w1 : W := 64425557764
abbrev w2 : W := 68718428168
abbrev w3 : W := 18446744005241794801
abbrev w4 : W := 18446744005005807363
def cut6Cases0 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases0Ok : cut6Cases0.all (exhaustive 6) = true := by decide +kernel
def cut6Cases1 : List (List W) := [[w0, w1, w2, w3, 18446744009033322483]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases1Ok : cut6Cases1.all (exhaustive 6) = true := by decide +kernel
def cut6Cases2 : List (List W) := [[3840, w0, w1, w2, w4, w3], [w0, w1, w2, 68719476492, w4, w3], [w0, w1, w2, 18446744004990074881, w4, w3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases2Ok : cut6Cases2.all (exhaustive 6) = true := by decide +kernel
def cut6Cases3 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases3Ok : cut6Cases3.all (exhaustive 6) = true := by decide +kernel
def cut6Cases4 : List (List W) := [[61440, w0, w1, w2, w4, w3], [4026531840, w0, w1, w2, w4, w3], [w0, w1, w2, w4, w3, 18446744069667291125], [w0, w1, w2, w4, w3, 18446744073708506891]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases4Ok : cut6Cases4.all (exhaustive 6) = true := by decide +kernel
def cut6Cases5 : List (List W) := [[w0, 64424509440, w1, w2, w4, w3], [w0, w1, 68452089846, w2, w4, w3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases5Ok : cut6Cases5.all (exhaustive 6) = true := by decide +kernel
def cut6Cases6 : List (List W) := [[251658240, w0, w1, w2, w4, w3], [w0, w1, w2, w4, w3, 18446744005257527283]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases6Ok : cut6Cases6.all (exhaustive 6) = true := by decide +kernel
def cut6Cases7 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases7Ok : cut6Cases7.all (exhaustive 6) = true := by decide +kernel
def cut6Cases8 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases8Ok : cut6Cases8.all (exhaustive 6) = true := by decide +kernel
def cut6Cases9 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases9Ok : cut6Cases9.all (exhaustive 6) = true := by decide +kernel
def cut6Cases10 : List (List W) := [[15728640, w0, w1, w2, w4, w3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases10Ok : cut6Cases10.all (exhaustive 6) = true := by decide +kernel
def cut6Cases11 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases11Ok : cut6Cases11.all (exhaustive 6) = true := by decide +kernel
def cut6Cases12 : List (List W) := [[w0, w1, w2, w3, 18446744005257527283]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases12Ok : cut6Cases12.all (exhaustive 6) = true := by decide +kernel
def cut6Cases13 : List (List W) := [[w0, w1, w2, w4, w3, 18446744009269309683], [w0, w1, w2, w4, w3, 18446744073708564729]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases13Ok : cut6Cases13.all (exhaustive 6) = true := by decide +kernel
def cut6Cases14 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases14Ok : cut6Cases14.all (exhaustive 6) = true := by decide +kernel
def cut6Cases15 : List (List W) := [[983040, w0, w1, w2, w4, w3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases15Ok : cut6Cases15.all (exhaustive 6) = true := by decide +kernel
def cut6Cases16 : List (List W) := [[2, w0, w1, w2, w4, w3], [240, w0, w1, w2, w4, w3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases16Ok : cut6Cases16.all (exhaustive 6) = true := by decide +kernel
def cut6Cases17 : List (List W) := [[w0, w1, w2, 68719411450, w4, w3], [w0, w1, w2, w4, w3, 18446744009033322483]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases17Ok : cut6Cases17.all (exhaustive 6) = true := by decide +kernel
def cut6Cases18 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases18Ok : cut6Cases18.all (exhaustive 6) = true := by decide +kernel
def cut6Cases19 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases19Ok : cut6Cases19.all (exhaustive 6) = true := by decide +kernel
def cut6Cases20 : List (List W) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases20Ok : cut6Cases20.all (exhaustive 6) = true := by decide +kernel
def cut6Cases21 : List (List W) := [[w0, w1, w2, w4, w3, 18446744069431361287]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem cut6Cases21Ok : cut6Cases21.all (exhaustive 6) = true := by decide +kernel
def cut6Pick (i : Nat) : {b : List (List W) // b.all (exhaustive 6) = true} :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then ⟨cut6Cases0, cut6Cases0Ok⟩ else ⟨cut6Cases1, cut6Cases1Ok⟩) else (if i < 3 then ⟨cut6Cases2, cut6Cases2Ok⟩ else (if i < 4 then ⟨cut6Cases3, cut6Cases3Ok⟩ else ⟨cut6Cases4, cut6Cases4Ok⟩))) else (if i < 8 then (if i < 6 then ⟨cut6Cases5, cut6Cases5Ok⟩ else (if i < 7 then ⟨cut6Cases6, cut6Cases6Ok⟩ else ⟨cut6Cases7, cut6Cases7Ok⟩)) else (if i < 9 then ⟨cut6Cases8, cut6Cases8Ok⟩ else (if i < 10 then ⟨cut6Cases9, cut6Cases9Ok⟩ else ⟨cut6Cases10, cut6Cases10Ok⟩)))) else (if i < 16 then (if i < 13 then (if i < 12 then ⟨cut6Cases11, cut6Cases11Ok⟩ else ⟨cut6Cases12, cut6Cases12Ok⟩) else (if i < 14 then ⟨cut6Cases13, cut6Cases13Ok⟩ else (if i < 15 then ⟨cut6Cases14, cut6Cases14Ok⟩ else ⟨cut6Cases15, cut6Cases15Ok⟩))) else (if i < 19 then (if i < 17 then ⟨cut6Cases16, cut6Cases16Ok⟩ else (if i < 18 then ⟨cut6Cases17, cut6Cases17Ok⟩ else ⟨cut6Cases18, cut6Cases18Ok⟩)) else (if i < 20 then ⟨cut6Cases19, cut6Cases19Ok⟩ else (if i < 21 then ⟨cut6Cases20, cut6Cases20Ok⟩ else ⟨cut6Cases21, cut6Cases21Ok⟩)))))
def cut6Dead := checkedLookup 22 cut6Pick
theorem cut6Sound (ws : List W) : ws.Nodup → cut6Dead ws = true →
    ¬live MonotoneReplay.ops MonotoneReplay.Frontier.goal 6 ws.toFinset :=
  checkedLookup_of_sound (exhaustive_sound 6) 22 cut6Pick ws
def blocked := compactStep 6 cut6Dead
theorem sound (ws : List W) : ws.Nodup → blocked ws = true →
    ¬live MonotoneReplay.ops MonotoneReplay.Frontier.goal 7 ws.toFinset :=
  compactStep_sound cut6Sound
end RootCut

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem no_monotone : ¬ ∃ c : Circuit, Monotone2 c ∧ c.size ≤ 8 ∧
    ∀ x : X, c.eval (List.ofFn x) = target x := by
  refine MonotoneReplay.Frontier.exclude_circuit_strict [0, 18446744005005807363, 18446744005241794801, 4027515122, 64425557764, 68718428168, 0] [4027515122, 64425557764, 68718428168, 18446744005005807363, 18446744005241794801] (by decide +kernel) ?_ ?_
    (pt 8) (pt 9) (by decide +kernel) (by decide +kernel) RootCut.blocked RootCut.sound ?_
  · unfold MonotoneReplay.available
    decide +kernel
  · unfold CoreSearch.Rep
    decide +kernel
  · decide +kernel

end Core
open PEqualNP.Outside.L_meta_122488.Core PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Core.exact_size : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ((18446744060824451584 * 2 ^ 64 + 18446744060824451584) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ((18446744060824451584 * 2 ^ 64 + 18446744060824451584) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  constructor
  · refine ⟨witness, ?_, le_rfl, computes⟩
    intro g hg
    obtain ⟨h, fit⟩ := basis g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨h.elim Or.inl (fun e => Or.inr (Or.inl e)), fit⟩
  · intro s h
    obtain ⟨⟨gs,o⟩, fit, size, he⟩ := h
    have hf : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      exact ⟨by simpa using (fit g hg).1, (fit g hg).2⟩
    by_contra! small
    have limited : gs.length ≤ 8 := by change gs.length ≤ s at size; omega
    have mono : Monotone2 ⟨gs,o⟩ := all_not_not lower gs o hf limited he
    exact no_monotone ⟨⟨gs,o⟩,mono,limited,he⟩
def f8 (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def f7 (x : Fin 7 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 1 && x 3) || (x 1 && x 4) || (x 1 && x 5) || (x 1 && x 6) || (x 2 && x 5) || (x 2 && x 6) || (x 3 && x 5) || (x 3 && x 6) || (x 5 && x 6)

def f6 (x : Fin 6 → Bool) : Bool := (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 4) || (x 1 && x 5) || (x 2 && x 4) || (x 2 && x 5) || (x 4 && x 5)

def rename (i : Fin 6) : Fin 6 := Fin.ofNat 6 (([3, 1, 2, 0, 4, 5] : List ℕ).getD i.val 0)
theorem lower (h8 : HasCircuitSize 8 f8 10) : False := by
  have h7 : HasCircuitSize 7 f7 9 := by
    have h := Restrict.elim_one (f := f8) (2 : Fin 8) false h8
      (fun a => decide (a.val = 4)) (by decide +kernel) (fun _ => false) (by decide +kernel)
    have eq : ∀ y : Fin 7 → Bool, f8 ((2 : Fin 8).insertNth false y) = f7 y := by decide +kernel
    rwa [funext eq] at h
  have h6 : HasCircuitSize 6 f6 8 := by
    have h := Restrict.elim_one (f := f7) (1 : Fin 7) false h7
      (fun a => decide (a.val = 3)) (by decide +kernel) (fun _ => false) (by decide +kernel)
    have eq : ∀ y : Fin 6 → Bool, f7 ((1 : Fin 7).insertNth false y) = f6 y := by decide +kernel
    rwa [funext eq] at h
  have h := Wiring.rewire_size rename f6 h6
  have eq : ∀ x, f6 (x ∘ rename) = Core.target x := by decide +kernel
  rw [funext eq] at h
  have impossible := Core.exact_size.2 8 h
  omega

def upper : List Gate := [⟨.or,[0,1]⟩,⟨.or,[8,2]⟩,⟨.or,[5,4]⟩,⟨.and,[10,9]⟩,⟨.or,[11,6]⟩,⟨.or,[3,4]⟩,⟨.or,[13,9]⟩,⟨.and,[12,14]⟩,⟨.or,[15,7]⟩,⟨.or,[12,14]⟩,⟨.and,[16,17]⟩]
theorem upper_ok : ∀ x, Circuit.eval ⟨upper,18⟩ (List.ofFn x) = f8 x := by decide +kernel
end PEqualNP.Outside.L_meta_122488

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_122488 in
theorem PEqualNP.Outside.L_meta_122488 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o basis _ computes
  by_cases short : gs.length ≤ 10
  · apply False.elim
    apply lower
    refine ⟨⟨gs,o⟩,?_,short,computes⟩
    intro g hg
    simpa using basis g hg
  · refine ⟨upper,18,?_,?_,upper_ok⟩
    · intro g hg
      simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · change 11 ≤ gs.length
      omega
