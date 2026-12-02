import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127557__k12

open PEqualNP.MetaComplexity

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]
theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds
variable {n : ℕ}
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp
end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)
def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false
def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)
theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]
theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp
theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp
theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega
theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h
theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false
theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2
end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds
theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]
theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false
theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩
end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g
theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk
theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x

def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this
theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)
theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]
theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]
theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]
theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)
theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b := by
  show (elim n gs (statAt n i b, [])).1.getD i (Stat.const false) = _
  rw [elim_getD n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [statAt_length]; exact i.isLt)]
  exact statAt_at n i b
theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩
theorem elim_split_getD (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d := by
  rw [elim_append, elim_cons, elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append, elim_fst_len, List.length_singleton]; omega)]
theorem elim_split_getD_lt (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len]; omega)

theorem const_of_read (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
    (hlt : a < acc.1.length + p)
    (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  rw [elim_split_getD_lt n pre g post acc a _ hlt] at hc
  obtain ⟨c, hc'⟩ := elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [elim_split_getD n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'

theorem elim_count (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
        ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g, hg, _⟩ := hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g := by
      rw [elim_append]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h => elim_split_getD_lt n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (List.mem_append_left _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
      obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
      have hpl : p < gs.length := by
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append, List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g', hg', a, ha, hlt, c, hc⟩)
    rw [hstep, List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
      have hgg : g' = g := by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2 := elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard := Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega

def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c
end ReaderSupport

namespace ReaderSupport
open PEqualNP.CircuitLowerBounds

def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false
theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩
theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm
theorem vl_congr {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs, vl gs u a = vl gs u' a) :
    vl gs u (k + p) = vl gs u' (k + p) := by
  rw [vl_gate gs hcl u p g hp, vl_gate gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h

theorem agree_B {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool)
    (B : ℕ → Prop) (L : ℕ) (hin : ∀ j, j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep : ∀ p g, gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs, B a) →
      (∀ j, j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
    ∀ j, j < L → ¬ B j → vl gs u j = vl gs u' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL hB
    by_cases hjk : j < k
    · exact hin j hjk hB
    · obtain ⟨p, rfl⟩ : ∃ p, j = k + p := ⟨j - k, by omega⟩
      cases hp : gs[p]? with
      | none =>
        have hlen : gs.length ≤ p := List.getElem?_eq_none_iff.1 hp
        have h1 : ∀ v : Fin k → Bool, vl gs v (k + p) = false := by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
        rw [h1, h1]
      | some g =>
        by_cases hr : ∃ a ∈ g.inputs, B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have := (hcl p g hp).lt a ha; omega)
              (fun hBa => hr ⟨a, ha, hBa⟩))
theorem gate_eq {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
    (h' : gs[q]? = some g') (e : p = q) : g = g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'
theorem two_inputs {m : ℕ} {g : Gate} (hg : CleanGate m g) (a b w : ℕ) (ha : a ∈ g.inputs)
    (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
  rcases hg with ⟨_, j, _, hin⟩ | ⟨_, j, k, _, _, hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega
theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h

theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]

theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc

abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y

def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2

def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c
theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)
theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm
theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm

theorem st_gate (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ t, stF n gs i b (n + 1 + p)
      = (simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2 := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  refine ⟨(elim n pre (statAt n i b, [])).2.length, ?_⟩
  have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
      = (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false) :=
    elim_split_getD n pre g post _ _ _ (by rw [hL])
  have e2 : (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (simplify g.op (n + (elim n pre (statAt n i b, [])).2.length)
          (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))).2 :=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len, hL])
  have e3 : (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g :: post) i b) :=
    List.map_congr_left (fun a ha =>
      (elim_split_getD_lt n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1, e2, e3]
theorem simp_allconst (op : GateOp) (t : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (h : ∀ s ∈ ins, ∃ c, s = Stat.const c) : ∃ c, (simplify op t ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
theorem st_allconst (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, IsC n gs i b a) : IsC n gs i b (n + 1 + p) := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  have hn := (hcl p g hp).nok
  obtain ⟨c, hc⟩ := simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      exact h a ha)
  exact ⟨c, by rw [ht]; exact hc⟩
theorem const_read (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs)
    (hc : stF n gs i b a = Stat.const (fixBit g)) : IsC n gs i b (n + 1 + p) := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have h := const_of_read n gs (statAt n i b, []) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h
section
variable {n : ℕ} {gs : List Gate} {o : ℕ}
end
end ReaderSupport

namespace ReaderSupport.PermInputs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false
theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)
theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this
end ReaderSupport.PermInputs

namespace ReaderSupport.Forest
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport.PermInputs
end ReaderSupport.Forest

namespace ReaderSupport.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity ReaderSupport
open ReaderSupport.PermInputs

def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
  ∃ x : Fin m → Bool, f (Function.update x p (!x p)) ≠ f x

abbrev set2 {m : ℕ} (x : Fin m → Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
    Fin m → Bool :=
  Function.update (Function.update x p a) q b

def PairFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) (p q : Fin m) : Prop :=
  ∃ a b : Bool, ∀ x : Fin m → Bool,
    f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))

def Drop {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop :=
  ∃ s' : ℕ, s' + k ≤ s ∧ HasCircuitSize m (fun x => f (Function.update x y b)) s'

def Pays {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (s : ℕ) : Prop :=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)

def RestrNC {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p : Fin m, Dep f p → ∀ b : Bool, ∃ x y : Fin m → Bool,
    f (Function.update x p b) ≠ f (Function.update y p b)

def NoFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p q : Fin m, p ≠ q → Dep f p → Dep f q → ¬ PairFunnel f p q

structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool, vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
    gs.length ≤ gs'.length

def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs
theorem dep_nc {m : ℕ} {f : (Fin m → Bool) → Bool} {p : Fin m} (h : Dep f p) :
    ∃ x y : Fin m → Bool, f x ≠ f y := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, _, hx⟩
theorem Drop.mono {m : ℕ} {f : (Fin m → Bool) → Bool} {y : Fin m} {b : Bool} {k s k' s' : ℕ}
    (h : Drop f y b k s) (hk : k' ≤ k) (hs : s ≤ s') : Drop f y b k' s' := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, by omega, hc⟩

theorem has_of_clean (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL k gs) :
    HasCircuitSize k (fun y => vl gs y o) gs.length := by
  refine ⟨⟨gs, o⟩, ?_, le_refl _, fun y => rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1
theorem reads_lt {k : ℕ} {gs : List Gate} (hcl : CleanL k gs) {q w : ℕ} (h : Reads gs q w) :
    w < k + q := by
  obtain ⟨g, hg, hw⟩ := h
  exact (hcl q g hg).lt w hw
theorem reads_len {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length := by
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1
theorem vl_beyond {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
theorem vl_not {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = GateOp.not) (hin : g.inputs = [j]) :
    vl gs u (k + q) = !vl gs u j := by
  rw [vl_gate gs hcl u q g hq, hop, hin]
  rfl

theorem exists_least (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : HasCircuitSize m f s) :
    ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
  classical
  have hc := clean_of m f s hnc h
  have hex : ∃ t, HasClean m f t := ⟨s, hc⟩
  obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hc
  refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
  intro gs' o' hc' he'
  have := Nat.find_min' hex ⟨gs', o', hc', le_refl _, he'⟩
  omega

theorem drop_dead (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (hp : p < gs.length)
    (ho : o ≠ k + p) (hno : ∀ q, ¬ Reads gs q (k + p))
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  have hpos : 0 < k + p := by
    rcases hcl p g hg with ⟨_, j, hj, _⟩ | ⟨_, j, _, hj, _, _⟩ <;> omega
  let g0 : Gate := ⟨GateOp.and, [0, 0]⟩
  let gs' := gs.set p g0
  have hlen : gs'.length = gs.length := by simp [gs']
  have hget_p : gs'[p]? = some g0 := by simp [gs', hp]
  have hget_ne : ∀ r, r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs', Ne.symm hr]
  have hcl' : CleanL k gs' := by
    intro r g' hr'
    by_cases hrp : r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl, 0, 0, hpos, hpos, rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree : ∀ y : Fin k → Bool, ∀ w, w ≠ k + p → vl gs' y w = vl gs y w := by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwk : w < k
      · rw [vl_input gs' y w hwk, vl_input gs y w hwk]
      · obtain ⟨r, rfl⟩ : ∃ r, w = k + r := ⟨w - k, by omega⟩
        have hrp : r ≠ p := fun e => hw (by rw [e])
        cases hr : gs[r]? with
        | none =>
          have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
          rw [vl_beyond gs' y _ (by omega), vl_beyond gs y _ (by omega)]
        | some g' =>
          have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
          rw [vl_gate gs' hcl' y r g' hr', vl_gate gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hno r ⟨g', hr, e ▸ ha⟩)
  have halias : ∀ y : Fin k → Bool, vl gs' y (k + p) = vl gs' y 0 := by
    intro y
    rw [vl_gate gs' hcl' y p g0 hget_p]
    simp [g0, GateOp.eval]
  have hnc' : ∃ y y' : Fin k → Bool, vl gs' y o ≠ vl gs' y' o := by
    obtain ⟨y, y', h⟩ := hnc
    exact ⟨y, y', by rw [hagree y o ho, hagree y' o ho]; exact h⟩
  obtain ⟨gs'', o'', hc'', hl'', he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'', o'', hc'', by omega, fun y => by rw [he'' y, hagree y o ho]⟩
section
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
    ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩

theorem Least.lower (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (s : ℕ)
    (h : HasCircuitSize m f s) : gs.length ≤ s := by
  obtain ⟨gs', o', hc', hl', he'⟩ := clean_of m f s hnc h
  have := L.hmin gs' o' hc' he'
  omega

theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = c := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
    ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = vl gs u j := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q, p < q ∧ Reads gs q (m + p) := by
  by_contra hno
  have hno' : ∀ q, ¬ Reads gs q (m + p) := by
    intro q hq
    by_cases hpq : p < q
    · exact hno ⟨q, hpq, hq⟩
    · have := reads_lt L.hcl hq
      omega
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
end
theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
    Function.update x i b = ins i b (Fin.removeNth i x) :=
  (Fin.insertNth_removeNth i b x).symm
theorem restr_const {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
    f (Function.update x i b) = c := by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _

theorem save (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o : ℕ)
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) S (by
    intro p hp
    obtain ⟨g, hg, a, ha, c, hc⟩ := hS p hp
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil, zero_add] at hcount
  cases hst : stF n gs i b o with
  | const c =>
    exfalso
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | wire j =>
    have hc : CleanL n (passG n gs i b) :=
      clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
        (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
    have h2 := relabel_size (Fin.succAbove i) _ _ (has_of_clean n (passG n gs i b) j hc)
    have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i b))
        = fun x => vl (passG n gs i b) (x ∘ Fin.succAbove i) j := by
      funext x
      rw [upd_ins, ← hev, st_val_wire n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length, hcount, ?_⟩
    rw [e]
    exact h2
section
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.save (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length :=
  ReaderSupport.Readers.save n f gs o L.hcl L.hev i b hnc S hS
theorem Least.save2 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 : ℕ) (h12 : p1 ≠ p2) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) :
    Drop f i b 2 gs.length := by
  have := L.save i b hnc {p1, p2} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption)
  rwa [Finset.card_pair h12] at this
theorem Least.save3 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    Drop f i b 3 gs.length := by
  have := L.save i b hnc {p1, p2, p3} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩] at this
theorem Least.save4 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    Drop f i b 4 gs.length := by
  have := L.save i b hnc {p1, p2, p3, p4} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rwa [hcard] at this
theorem rc_input {gs : List Gate} {q : ℕ} {i : Fin (n + 1)} (b : Bool) (h : Reads gs q i) :
    RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  exact ⟨g, hg, i, hin, b, stF_self n gs i b⟩
theorem rc_of_reads {gs : List Gate} {q w : ℕ} {i : Fin (n + 1)} {b : Bool} (h : Reads gs q w)
    (hc : IsC n gs i b w) : RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  obtain ⟨c, hc⟩ := hc
  exact ⟨g, hg, w, hin, c, hc⟩

theorem Least.read_dep (L : Least (n + 1) f gs o) (hnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (i : Fin (n + 1)) (q : ℕ) (hq : Reads gs q i) : Dep f i := by
  by_contra hnd
  have hnd' : ∀ x : Fin (n + 1) → Bool, f (Function.update x i (!x i)) = f x := by
    intro x
    by_contra h
    exact hnd ⟨x, h⟩
  have hfix : ∀ x : Fin (n + 1) → Bool, f (Function.update x i false) = f x := by
    intro x
    by_cases hx : x i = false
    · have e : Function.update x i false = x := by
        rw [← hx]
        exact Function.update_eq_self i x
      rw [e]
    · have e : (!x i) = false := by simpa using hx
      have := hnd' x
      rwa [e] at this
  have hnc' : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i false) ≠ f (Function.update y i false) := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨x, y, by rw [hfix, hfix]; exact h⟩
  obtain ⟨s', hs', hc⟩ := L.save i false hnc' {q} (by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact rc_input false hq)
  rw [Finset.card_singleton] at hs'
  have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i false)) = f := funext hfix
  rw [e] at hc
  have := L.lower hnc s' hc
  omega

theorem Least.next (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p : ℕ) (hp : p < gs.length) (hc : IsC n gs i b (n + 1 + p)) :
    ∃ q, p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  have ho : o ≠ n + 1 + p := by
    intro e
    obtain ⟨c, hc'⟩ := hc
    obtain ⟨x, y, hxy⟩ := hnc
    rw [← e] at hc'
    exact hxy ((restr_const L.hcl L.hev i b c hc' x).trans (restr_const L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q, hpq, hr⟩ := L.live hfnc p hp ho
  exact ⟨q, hpq, hr, rc_of_reads hr hc⟩
end
end ReaderSupport.Readers

namespace ReaderSupport.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity ReaderSupport

section
variable {n : ℕ} {gs : List Gate}
theorem isC_reader (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (p : ℕ) (gp : Gate)
    (hgp : gs[p]? = some gp) (hip : (i : ℕ) ∈ gp.inputs) (b : Bool)
    (h : gp.op = GateOp.not ∨ b = fixBit gp) : IsC n gs i b (n + 1 + p) := by
  rcases h with h | rfl
  · apply st_allconst n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha, ← hip]
      exact ⟨b, stF_self n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact const_read n gs hcl i _ p gp hgp i hip (stF_self n gs i _)

end
end ReaderSupport.Readers

namespace ReaderSupport.PermInputs

open PEqualNP.MetaComplexity

theorem drop_pinned (n : ℕ) (hn : 0 < n) (f : (Fin (n + 1) → Bool) → Bool)
    (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (h : HasCircuitSize (n + 1) (fun x ↦ f (Function.update x p b)) s) :
    HasCircuitSize n (fun x ↦ f (Fin.insertNth p b x)) s := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hinj : Function.Injective p.succAbove := Fin.succAbove_right_injective
  obtain ⟨π, hπ⟩ := hinj.hasLeftInverse
  have hArg (x : Fin n → Bool) : Function.update (x ∘ π) p b = Fin.insertNth p b x := by
    apply Fin.eq_insertNth_iff.mpr
    refine ⟨by simp, ?_⟩
    funext i
    change Function.update (x ∘ π) p b (p.succAbove i) = x i
    rw [Function.update_of_ne (Fin.succAbove_ne p i)]
    exact congrArg x (hπ i)
  have hnew := relabel_size π (fun x ↦ f (Function.update x p b)) s h
  have eq : (fun x : Fin n → Bool ↦ f (Function.update (x ∘ π) p b)) =
      fun x ↦ f (Fin.insertNth p b x) := funext fun x ↦ congrArg f (hArg x)
  rw [eq] at hnew
  exact hnew

end ReaderSupport.PermInputs

namespace L126597.ReaderPath

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open ReaderSupport.Readers
open ReaderSupport.PermInputs (drop_pinned)

theorem has_reader {n : Nat} {f : (Fin (n + 1) → Bool) → Bool}
    {gs : List Gate} {o : Nat} (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (dep : Dep f i)
    (nonconstant : ∃ x y, f (Function.update x i false) ≠ f (Function.update y i false)) :
    ∃ p, Reads gs p i := by
  by_contra! noReader
  have output : o ≠ (i : Nat) := by
    intro ho
    obtain ⟨x, y, different⟩ := nonconstant
    have forced : stF n gs i false o = Stat.const false := by rw [ho, stF_self]
    exact different ((restr_const L.hcl L.hev i false false forced x).trans
      (restr_const L.hcl L.hev i false false forced y).symm)
  obtain ⟨x, hdep⟩ := dep
  let y := Function.update x i (!x i)
  have agrees (w : Nat) (neq : w ≠ (i : Nat)) : vl gs y w = vl gs x w := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases raw : w < n + 1
      · rw [vl_input gs y w raw, vl_input gs x w raw]
        exact Function.update_of_ne (fun eq ↦ neq (congrArg Fin.val eq)) _ _
      obtain ⟨p, rfl⟩ : ∃ p, w = n + 1 + p := ⟨w - (n + 1), by omega⟩
      cases hp : gs[p]? with
      | none =>
        have above := List.getElem?_eq_none_iff.mp hp
        rw [vl_beyond gs y _ (by omega), vl_beyond gs x _ (by omega)]
      | some g =>
        rw [vl_gate gs L.hcl y p g hp, vl_gate gs L.hcl x p g hp]
        congr 1
        apply List.map_congr_left
        intro a ha
        exact ih a ((L.hcl p g hp).lt a ha) (fun eq ↦ noReader p ⟨g, hp, eq ▸ ha⟩)
  have equal := agrees o output
  rw [L.hev, L.hev] at equal
  exact hdep equal

private theorem forced_and_false {n : Nat} {gs : List Gate} (clean : CleanL (n + 1) gs)
    (i : Fin (n + 1)) {p : Nat} {g : Gate} (hp : gs[p]? = some g)
    (reads : (i : Nat) ∈ g.inputs) (operation : g.op = GateOp.and) :
    stF n gs i false (n + 1 + p) = Stat.const false := by
  obtain ⟨t, state⟩ := st_gate n gs clean i false p g hp
  rcases clean p g hp with ⟨neg, _⟩ | ⟨_, a, b, _, _, inputs⟩
  · rw [operation] at neg
    cases neg
  rw [state, operation, inputs]
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at reads
  rcases reads with same | same
  · rw [← same]
    cases later : stF n gs i false b <;> simp [simplify, simpAnd, stF_self, later]
  · rw [← same]
    cases earlier : stF n gs i false a <;> simp [simplify, simpAnd, stF_self, earlier]

structure Shape (n : Nat) (i : Fin (n + 1)) (gs : List Gate) (p q : Nat) (first next : Gate) : Prop where
  firstGate : gs[p]? = some first
  nextGate : gs[q]? = some next
  ordered : p < q
  firstAnd : first.op = GateOp.and
  nextOr : next.op = GateOp.or
  firstRead : (i : Nat) ∈ first.inputs
  nextRead : n + 1 + p ∈ next.inputs
  uniqueFirst : ∀ r, Reads gs r i → r = p
  uniqueNext : ∀ r, Reads gs r (n + 1 + p) → r = q

theorem one_and_one_or {n s falseFloor trueFloor : Nat} (positive : 0 < n)
    (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (dep : Dep f i)
    (nonconstant : ∀ b, ∃ x y, f (Function.update x i b) ≠ f (Function.update y i b))
    (lower : ∀ (b : Bool) (t : Nat), HasCircuitSize n (fun x ↦ f (Fin.insertNth i b x)) t →
      (if b then trueFloor else falseFloor) ≤ t)
    (capFalse : s ≤ falseFloor + 2) (capTrue : s ≤ trueFloor + 1)
    (computed : HasCircuitSize (n + 1) f s) :
    ∃ gs o p q first next, Least (n + 1) f gs o ∧ gs.length ≤ s ∧ Shape n i gs p q first next := by
  obtain ⟨gs, o, L, size⟩ := exists_least _ f s (dep_nc dep) computed
  have noTrue : ¬ Drop f i true 2 gs.length := by
    rintro ⟨u, removed, reduced⟩
    have min := lower true u (drop_pinned n positive f i true u reduced)
    simp at min
    omega
  have noFalse : ¬ Drop f i false 3 gs.length := by
    rintro ⟨u, removed, reduced⟩
    have min := lower false u (drop_pinned n positive f i false u reduced)
    simp at min
    omega
  obtain ⟨p, first, hp, firstRead⟩ := has_reader L i dep (nonconstant false)
  have headReader : Reads gs p i := ⟨first, hp, firstRead⟩
  have firstAlone (r : Nat) (read : Reads gs r i) : r = p := by
    by_contra h
    apply noTrue
    exact L.save2 i true (nonconstant true) p r (Ne.symm h)
      (rc_input true headReader) (rc_input true read)
  have operation : first.op = GateOp.and := by
    by_contra h
    have absorbing : first.op = GateOp.not ∨ true = fixBit first := by
      rcases (L.hcl p first hp).nok.1.1 with hand | hor | hnot
      · exact (h hand).elim
      · exact Or.inr (by simp [fixBit, hor])
      · exact Or.inl hnot
    have constant := isC_reader L.hcl i p first hp firstRead true absorbing
    obtain ⟨r, after, _, removed⟩ := L.next i true (nonconstant true) p (reads_len headReader) constant
    apply noTrue
    exact L.save2 i true (nonconstant true) p r (by omega) (rc_input true headReader) removed
  have outputFalse := forced_and_false L.hcl i hp firstRead operation
  obtain ⟨q, after, nextReader, removedNext⟩ := L.next i false (nonconstant false) p
    (reads_len headReader) ⟨false, outputFalse⟩
  obtain ⟨next, hq, nextRead⟩ := nextReader
  have nextReader : Reads gs q (n + 1 + p) := ⟨next, hq, nextRead⟩
  have nextAlone (r : Nat) (read : Reads gs r (n + 1 + p)) : r = q := by
    by_contra h
    have order := reads_lt L.hcl read
    apply noFalse
    exact L.save3 i false (nonconstant false) p q r (by omega) (by omega) (Ne.symm h)
      (rc_input false headReader) removedNext (rc_of_reads read ⟨false, outputFalse⟩)
  have nextOperation : next.op = GateOp.or := by
    by_contra h
    have fix : fixBit next = false := by
      rcases (L.hcl q next hq).nok.1.1 with hand | hor | hnot
      · simp [fixBit, hand]
      · exact (h hor).elim
      · simp [fixBit, hnot]
    have nextConstant := const_read n gs L.hcl i false q next hq (n + 1 + p) nextRead
      (by rwa [fix])
    obtain ⟨r, order, _, removed⟩ := L.next i false (nonconstant false) q
      (reads_len nextReader) nextConstant
    apply noFalse
    exact L.save3 i false (nonconstant false) p q r (by omega) (by omega) (by omega)
      (rc_input false headReader) removedNext removed
  exact ⟨gs, o, p, q, first, next, L, size,
    ⟨hp, hq, after, operation, nextOperation, firstRead, nextRead, firstAlone, nextAlone⟩⟩

end L126597.ReaderPath

namespace ReaderSupport.Readers

open PEqualNP.CircuitLowerBounds
open ReaderSupport

theorem Least.output_at_end {n : Nat} {f : (Fin n → Bool) → Bool} {gs : List Gate} {out : Nat}
    (least : Least n f gs out) (varies : ∃ a b, f a ≠ f b) (nonempty : 0 < gs.length) :
    out = n + gs.length - 1 := by
  by_contra different
  obtain ⟨q, later, gate, entry, _⟩ := least.live varies (gs.length - 1) (by omega) (by omega)
  have inside := (List.getElem?_eq_some_iff.mp entry).1
  omega

end ReaderSupport.Readers

namespace L126597.AigCare

def gateOps (x y : Nat) : List Nat :=
  [x &&& y, x ||| y, x &&& (127 ^^^ y), (127 ^^^ x) &&& y]

inductive Reach (base : List Nat) : Nat → List Nat → Prop
  | zero : Reach base 0 base
  | step {k : Nat} {state : List Nat} {x y z : Nat} :
      Reach base k state → x ∈ state → y ∈ state → z ∈ gateOps x y →
        Reach base (k + 1) (z :: state)

end L126597.AigCare

namespace L126597.AigCare

def careInputs : List Nat := [103, 68, 118, 120]

theorem bounded_op {x y z : Nat} (hx : x < 128) (hy : y < 128) (hz : z ∈ gateOps x y) :
    z < 128 := by
  have cx : (127 ^^^ x) < 128 := Nat.xor_lt_two_pow (n := 7) (by decide) hx
  have cy : (127 ^^^ y) < 128 := Nat.xor_lt_two_pow (n := 7) (by decide) hy
  simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact Nat.and_lt_two_pow x (n := 7) hy
  · exact Nat.or_lt_two_pow (n := 7) hx hy
  · exact Nat.and_lt_two_pow x (n := 7) cy
  · exact Nat.and_lt_two_pow (127 ^^^ x) (n := 7) hy

theorem bounded_state {k wires} (reach : Reach careInputs k wires) : ∀ x ∈ wires, x < 128 := by
  induction reach with
  | zero => simp [careInputs]
  | @step k state x y z h hx hy hz ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hm
    · exact bounded_op (ih x hx) (ih y hy) hz
    · exact ih w hm

theorem permute_gateOp {x y z : Nat} (h : z ∈ gateOps x y) : z ∈ gateOps y x := by
  simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl (Nat.and_comm ..)
  · exact Or.inr (Or.inl (Nat.or_comm ..))
  · exact Or.inr (Or.inr (Or.inr (Nat.and_comm ..)))
  · exact Or.inr (Or.inr (Or.inl (Nat.and_comm ..)))

end L126597.AigCare

namespace L126597.CircuitMasks

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L126597.AigCare

private def pack (f : Fin 7 → Bool) : BitVec 7 :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

private theorem pack_bit (f : Fin 7 → Bool) {i : Nat} (hi : i < 7) :
    (pack f).getLsbD i = f ⟨i, hi⟩ := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

private def representative (f : Fin 8 → Bool) : BitVec 7 :=
  pack (fun i => f i.succ != f 0)

def mask (f : Fin 8 → Bool) : Nat := (representative f).toNat

private theorem representative_bit (f : Fin 8 → Bool) {i : Nat} (hi : i < 7) :
    (representative f).getLsbD i = (f (Fin.succ ⟨i, hi⟩) != f 0) := pack_bit _ hi

theorem constant (x : Bool) : representative (fun _ => x) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [representative_bit _ hi]

theorem complement (f : Fin 8 → Bool) :
    representative (fun i => !f i) = representative f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [representative_bit _ hi, representative_bit _ hi]
  cases f 0 <;> cases f (Fin.succ ⟨i, hi⟩) <;> rfl

private theorem and_cases (f g : Fin 8 → Bool) :
    let p := representative f
    let q := representative g
    let r := representative (fun i => f i && g i)
    r = p &&& q ∨ r = p ||| q ∨ r = p &&& ~~~q ∨ r = ~~~p &&& q := by
  dsimp only
  cases hf : f 0 <;> cases hg : g 0
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, representative_bit _ hi, hf, hg]
    cases f (Fin.succ ⟨i, hi⟩) <;> cases g (Fin.succ ⟨i, hi⟩) <;> rfl
  · right; right; left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, representative_bit _ hi, hi,
      decide_true, Bool.true_and, hf, hg]
    cases f (Fin.succ ⟨i, hi⟩) <;> cases g (Fin.succ ⟨i, hi⟩) <;> rfl
  · right; right; right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, representative_bit _ hi, hi,
      decide_true, Bool.true_and, hf, hg]
    cases f (Fin.succ ⟨i, hi⟩) <;> cases g (Fin.succ ⟨i, hi⟩) <;> rfl
  · right; left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, representative_bit _ hi, hf, hg]
    cases f (Fin.succ ⟨i, hi⟩) <;> cases g (Fin.succ ⟨i, hi⟩) <;> rfl

theorem and_gateOps (f g : Fin 8 → Bool) :
    mask (fun i => f i && g i) ∈ gateOps (mask f) (mask g) := by
  have invert (a : BitVec 7) : (~~~a).toNat = 127 ^^^ a.toNat := by
    rw [← BitVec.allOnes_xor, BitVec.toNat_xor]
    rfl
  rcases and_cases f g with h | h | h | h
  · simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl (by simpa only [mask, BitVec.toNat_and] using congrArg BitVec.toNat h)
  · simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inl (by simpa only [mask, BitVec.toNat_or] using congrArg BitVec.toNat h))
  · simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inl (by simpa only [mask, BitVec.toNat_and, invert] using congrArg BitVec.toNat h)))
  · simp only [gateOps, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr (by simpa only [mask, BitVec.toNat_and, invert] using congrArg BitVec.toNat h)))

private theorem or_gateOps (f g : Fin 8 → Bool) :
    mask (fun i => f i || g i) ∈ gateOps (mask f) (mask g) := by
  have h : (fun i => f i || g i) = (fun i => !((!f i) && (!g i))) := by
    funext i; cases f i <;> cases g i <;> rfl
  rw [h]
  simpa only [mask, complement] using and_gateOps (fun i => !f i) (fun i => !g i)

private def wire (w : Fin 8 → List Bool) (i : Nat) : Fin 8 → Bool :=
  fun r => (w r).getD i false

private def evalGate (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private def extend (g : Gate) (w : Fin 8 → List Bool) : Fin 8 → List Bool :=
  fun r => w r ++ [evalGate g (w r)]

def nonNot (g : Gate) : Bool :=
  match g.op with
  | .not => false
  | _ => true

private def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

private theorem gate_output (w : Fin 8 → List Bool) (g : Gate) (h : legal g) :
    let z := mask (fun r => evalGate g (w r))
    z = 0 ∨ (∃ i, z = mask (wire w i)) ∨
      (nonNot g = true ∧ ∃ i j, z ∈ gateOps (mask (wire w i)) (mask (wire w j))) := by
  obtain ⟨op, count⟩ := h
  dsimp only
  rcases op with ha | ho | hn
  · match hi : g.inputs with
    | [] => exact Or.inl (by simp [evalGate, hi, ha, GateOp.eval, mask, constant])
    | [i] =>
      have he : (fun r => evalGate g (w r)) = wire w i := by
        funext r
        unfold evalGate wire
        simp [hi, ha, GateOp.eval]
      exact Or.inr (Or.inl ⟨i, congrArg mask he⟩)
    | [i,j] =>
      refine Or.inr (Or.inr ⟨by simp [nonNot, ha], i, j, ?_⟩)
      simpa [evalGate, hi, ha, GateOp.eval, wire] using and_gateOps (wire w i) (wire w j)
    | _ :: _ :: _ :: _ => simp [hi] at count
  · match hi : g.inputs with
    | [] => exact Or.inl (by simp [evalGate, hi, ho, GateOp.eval, mask, constant])
    | [i] =>
      have he : (fun r => evalGate g (w r)) = wire w i := by
        funext r
        unfold evalGate wire
        simp [hi, ho, GateOp.eval]
      exact Or.inr (Or.inl ⟨i, congrArg mask he⟩)
    | [i,j] =>
      refine Or.inr (Or.inr ⟨by simp [nonNot, ho], i, j, ?_⟩)
      simpa [evalGate, hi, ho, GateOp.eval, wire] using or_gateOps (wire w i) (wire w j)
    | _ :: _ :: _ :: _ => simp [hi] at count
  · cases hi : g.inputs with
    | nil => exact Or.inl (by simp [evalGate, hi, hn, GateOp.eval, mask, constant])
    | cons i tail =>
      have he : (fun r => evalGate g (w r)) = fun r => !wire w i r := by
        funext r
        unfold evalGate wire
        simp [hi, hn, GateOp.eval]
      exact Or.inr (Or.inl ⟨i, by unfold mask; rw [he, complement]⟩)

private def known (s : List Nat) (v : Nat) : Prop := v = 0 ∨ v ∈ s
private def allWires (s : List Nat) (w : Fin 8 → List Bool) : Prop :=
  ∀ i, known s (mask (wire w i))

theorem small_mask (f : Fin 8 → Bool) : mask f < 128 :=
  (representative f).isLt

private theorem zero_left {y z : Nat} (hy : y < 128) (h : z ∈ gateOps 0 y) :
    z = 0 ∨ z = y := by
  have ha : 127 &&& y = y := (Nat.and_comm 127 y).trans (Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) hy)
  simp [gateOps, ha] at h
  tauto

private theorem zero_right {x z : Nat} (hx : x < 128) (h : z ∈ gateOps x 0) :
    z = 0 ∨ z = x := by
  have ha : x &&& 127 = x := Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) hx
  simp [gateOps, ha] at h
  tauto

private theorem snoc_ne (vs : List Bool) (v : Bool) (i : Nat) (hne : i ≠ vs.length) :
    (vs ++ [v]).getD i false = vs.getD i false := by
  by_cases hi : i < vs.length
  · exact List.getD_append _ _ _ _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem extend_known {s s' : List Nat} {w : Fin 8 → List Bool} {n : Nat} {g : Gate}
    (old : allWires s w) (lengths : ∀ r, (w r).length = n) (keep : ∀ z ∈ s, z ∈ s')
    (new : known s' (mask (fun r => evalGate g (w r)))) : allWires s' (extend g w) := by
  intro i
  by_cases hi : i = n
  · subst i
    have h : wire (extend g w) n = fun r => evalGate g (w r) := by
      funext r
      simp [wire, extend, ← lengths r]
    rwa [h]
  · have h : wire (extend g w) i = wire w i := by
      funext r
      exact snoc_ne _ _ _ (by rwa [lengths r])
    rw [h]
    rcases old i with heq | hmem
    · exact Or.inl heq
    · exact Or.inr (keep _ hmem)

private theorem extend_reach {base state : List Nat} {k n : Nat} {w : Fin 8 → List Bool}
    (reached : Reach base k state) (old : allWires state w) (lengths : ∀ r, (w r).length = n)
    {g : Gate} (fit : legal g) :
    ∃ k' state', Reach base k' state' ∧ allWires state' (extend g w) ∧
      k' ≤ k + (if nonNot g then 1 else 0) := by
  have reuse (new : known state (mask (fun r => evalGate g (w r)))) :
      ∃ k' state', Reach base k' state' ∧ allWires state' (extend g w) ∧
        k' ≤ k + (if nonNot g then 1 else 0) :=
    ⟨k, state, reached, extend_known old lengths (fun _ h => h) new, Nat.le_add_right _ _⟩
  rcases gate_output w g fit with h0 | ⟨i, hi⟩ | ⟨op, i, j, hj⟩
  · exact reuse (Or.inl h0)
  · exact reuse (hi ▸ old i)
  rcases old i with hi | hi
  · rw [hi] at hj
    rcases zero_left (small_mask (wire w j)) hj with h0 | hsame
    · exact reuse (Or.inl h0)
    · exact reuse (hsame ▸ old j)
  rcases old j with h | h
  · rw [h] at hj
    rcases zero_right (small_mask (wire w i)) hj with h0 | hsame
    · exact reuse (Or.inl h0)
    · exact reuse (Or.inr (hsame ▸ hi))
  let z := mask (fun r => evalGate g (w r))
  refine ⟨k+1, z :: state, Reach.step reached hi h hj,
    extend_known old lengths (fun _ hmem => List.mem_cons_of_mem _ hmem) (Or.inr (by simp [z])), ?_⟩
  simp [op]

private theorem fold_reach (gs : List Gate) (legalGates : ∀ g ∈ gs, legal g)
    {base state : List Nat} {k n : Nat} {w : Fin 8 → List Bool}
    (reached : Reach base k state) (wires : allWires state w) (lengths : ∀ r, (w r).length = n) :
    ∃ k' state', Reach base k' state' ∧ allWires state' (fun r => gs.foldl (fun vs g => vs ++ [evalGate g vs]) (w r)) ∧
      k' ≤ k + gs.countP nonNot := by
  induction gs generalizing state k n w with
  | nil => exact ⟨k, state, reached, wires, by simp⟩
  | cons g gs ih =>
    obtain ⟨k₁, S₁, reached₁, wires₁, cap₁⟩ := extend_reach reached wires lengths (legalGates g (by simp))
    have len₁ (r : Fin 8) : ((extend g w) r).length = n + 1 := by simp [extend, lengths]
    obtain ⟨k₂, S₂, reached₂, wires₂, cap₂⟩ := ih (fun a ha => legalGates a (List.mem_cons_of_mem _ ha))
      reached₁ wires₁ len₁
    exact ⟨k₂, S₂, reached₂, wires₂, by rw [List.countP_cons]; omega⟩

private def care (r : Fin 8) : Nat := ([0, 1, 5, 7, 8, 12, 13, 15] : List Nat).getD r 0
private def input (r : Fin 8) (i : Fin 4) : Bool := (care r).testBit i.val

theorem transmitted_on {n : Nat} (C : Circuit) (fits : FanInTwo C)
    (rows : Fin 8 → Fin n → Bool) (base : List Nat)
    (inputs : ∀ i : Fin n, mask (fun r => rows r i) = 0 ∨ mask (fun r => rows r i) ∈ base) :
    ∃ k state, k ≤ C.gates.countP nonNot ∧ Reach base k state ∧
      (mask (fun r => C.eval (List.ofFn (rows r))) = 0 ∨
        mask (fun r => C.eval (List.ofFn (rows r))) ∈ state) := by
  let seed (r : Fin 8) : List Bool := List.ofFn (rows r)
  have seedKnown : allWires base seed := by
    intro i
    by_cases hi : i < n
    · have h : wire seed i = fun r => rows r ⟨i, hi⟩ := by
        funext r
        unfold wire seed
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
      rw [h]
      exact inputs ⟨i, hi⟩
    · have h : wire seed i = fun _ => false := by
        funext r
        exact List.getD_eq_default _ _ (by simp [seed]; omega)
      exact Or.inl (by simp [h, mask, constant])
  obtain ⟨k, st, reached, knownWires, hk⟩ := fold_reach C.gates fits (n := n)
    (Reach.zero (base := base)) seedKnown (by simp [seed])
  exact ⟨k, st, by simpa using hk, reached, knownWires C.output⟩

theorem transmitted (C : Circuit) (fits : FanInTwo C)
    (evaluates : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = (0x2f8a : ℕ).testBit (tableIndex x)) :
    ∃ k st, k ≤ C.gates.countP nonNot ∧ Reach [103, 68, 118, 120] k st ∧ 45 ∈ st := by
  have target : mask (fun r => C.eval (List.ofFn (input r))) = 45 := by
    simp_rw [evaluates]
    decide
  obtain ⟨k, st, bound, reached, computed⟩ := transmitted_on C fits input [103, 68, 118, 120]
    (by intro i; fin_cases i <;> decide)
  rw [target] at computed
  exact ⟨k, st, bound, reached, computed.resolve_left (by decide)⟩

end L126597.CircuitMasks

namespace L126597.NotLower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def isNot (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

private def WireLE (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

private def readGate (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private def step (w : List Bool) (g : Gate) : List Bool := w ++ [readGate w g]

private theorem getD_snoc_ne (w : List Bool) (b : Bool) (i : ℕ) (h : i ≠ w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  by_cases hi : i < w.length
  · exact List.getD_append _ _ _ _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem step_le {x y : List Bool} (h : WireLE x y) {g : Gate}
    (hg : readGate x g = true → readGate y g = true) : WireLE (step x g) (step y g) := by
  rcases h with ⟨hl, hw⟩
  refine ⟨by simp [step, hl], ?_⟩
  intro i
  by_cases hi : i = x.length
  · subst i
    have hy : (step y g).getD x.length false = readGate y g := by rw [hl]; simp [step]
    simpa only [hy, show (step x g).getD x.length false = readGate x g by simp [step]] using hg
  · have hy : i ≠ y.length := by rwa [← hl]
    simpa only [step, getD_snoc_ne x _ i hi, getD_snoc_ne y _ i hy] using hw i

private theorem readGate_mono {x y : List Bool} (h : WireLE x y) {g : Gate}
    (hg : g.op = .and ∨ g.op = .or) : readGate x g = true → readGate y g = true := by
  rcases hg with ha | ho
  · simp only [readGate, ha, GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    rintro hx _ ⟨i, hi, rfl⟩
    exact h.2 i (hx _ ⟨i, hi, rfl⟩)
  · simp only [readGate, ho, GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h.2 i hx⟩

private theorem readGate_not {x y : List Bool} (h : WireLE x y) {g : Gate}
    (hg : g.op = .not) : readGate y g = true → readGate x g = true := by
  cases he : g.inputs with
  | nil => simp [readGate, hg, GateOp.eval, he]
  | cons i rest =>
    simp only [readGate, hg, GateOp.eval, he, List.map_cons, List.headD_cons, Bool.not_eq_true']
    intro hy
    cases hx : x.getD i false with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (hy.symm.trans (h.2 i hx)))

private theorem fold_mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {x y : List Bool} (h : WireLE x y) : WireLE (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))
    exact step_le h (readGate_mono h (hg g (by simp)))

private theorem no_two_falls (gs : List Gate)
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (few : gs.countP isNot ≤ 1) (out : ℕ) {x₀ x₁ x₂ x₃ : List Bool}
    (h₀₁ : WireLE x₀ x₁) (h₁₂ : WireLE x₁ x₂) (h₂₃ : WireLE x₂ x₃)
    (v₀ : (gs.foldl step x₀).getD out false = true)
    (v₁ : (gs.foldl step x₁).getD out false = false)
    (v₂ : (gs.foldl step x₂).getD out false = true)
    (v₃ : (gs.foldl step x₃).getD out false = false) : False := by
  induction gs generalizing x₀ x₁ x₂ x₃ with
  | nil => exact Bool.false_ne_true (v₁.symm.trans (h₀₁.2 out v₀))
  | cons g gs ih =>
    have tailOps : ∀ a ∈ gs, a.op = .and ∨ a.op = .or ∨ a.op = .not :=
      fun a h => ops a (List.mem_cons_of_mem _ h)
    have tailCount : gs.countP isNot ≤ 1 := by
      rw [List.countP_cons] at few
      omega
    have continueMono (hg : g.op = .and ∨ g.op = .or) : False :=
      ih tailOps tailCount (step_le h₀₁ (readGate_mono h₀₁ hg))
        (step_le h₁₂ (readGate_mono h₁₂ hg)) (step_le h₂₃ (readGate_mono h₂₃ hg)) v₀ v₁ v₂ v₃
    rcases ops g (by simp) with ha | ho | hn
    · exact continueMono (Or.inl ha)
    · exact continueMono (Or.inr ho)
    have zero : gs.countP isNot = 0 := by
      rw [List.countP_cons_of_pos (show isNot g = true by simp [isNot, hn])] at few
      omega
    have mono : ∀ a ∈ gs, a.op = .and ∨ a.op = .or := by
      intro a h
      rcases tailOps a h with ha | ho | hnot
      · exact Or.inl ha
      · exact Or.inr ho
      exact (List.countP_eq_zero.1 zero a h (by simp [isNot, hnot])).elim
    have drop₀₁ : ¬ (readGate x₀ g = true → readGate x₁ g = true) := by
      intro h
      exact Bool.false_ne_true (v₁.symm.trans ((fold_mono gs mono (step_le h₀₁ h)).2 out v₀))
    have drop₂₃ : ¬ (readGate x₂ g = true → readGate x₃ g = true) := by
      intro h
      exact Bool.false_ne_true (v₃.symm.trans ((fold_mono gs mono (step_le h₂₃ h)).2 out v₂))
    have yes₂ : readGate x₂ g = true := by
      cases h : readGate x₂ g with
      | false => simp [h] at drop₂₃
      | true => rfl
    exact drop₀₁ (fun _ => readGate_not h₁₂ hn yes₂)

private def row {n : ℕ} (u : ℕ) (i : Fin n) : Bool := u.testBit i.val

private theorem row_le {n u v : ℕ}
    (h : ∀ i : Fin n, row u i = true → row v i = true) :
    WireLE (List.ofFn (row u : Fin n → Bool)) (List.ofFn (row v : Fin n → Bool)) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  by_cases hn : i < n
  · have left : (List.ofFn (row u : Fin n → Bool)).getD i false = row u ⟨i, hn⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_ofFn]
    have right : (List.ofFn (row v : Fin n → Bool)).getD i false = row v ⟨i, hn⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_ofFn]
    exact right.trans (h _ (left.symm.trans hi))
  · exact (Bool.false_ne_true ((List.getD_eq_default _ _ (by simp; omega)).symm.trans hi)).elim

theorem needs_two {n : ℕ} {T a b c d : ℕ} (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = T.testBit (tableIndex x))
    (ab : ∀ i : Fin n, row a i = true → row b i = true)
    (bc : ∀ i : Fin n, row b i = true → row c i = true)
    (cd : ∀ i : Fin n, row c i = true → row d i = true)
    (va : T.testBit (tableIndex (row a : Fin n → Bool)) = true)
    (vb : T.testBit (tableIndex (row b : Fin n → Bool)) = false)
    (vc : T.testBit (tableIndex (row c : Fin n → Bool)) = true)
    (vd : T.testBit (tableIndex (row d : Fin n → Bool)) = false) : 2 ≤ C.gates.countP isNot := by
  by_contra! few
  exact no_two_falls C.gates (fun g hg => (fits g hg).1) (by omega) C.output
    (row_le ab) (row_le bc) (row_le cd) ((computes _).trans va) ((computes _).trans vb)
    ((computes _).trans vc) ((computes _).trans vd)

theorem needs_two_exact (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (765892898928494728 : ℕ).testBit (tableIndex x)) : 2 ≤ C.gates.countP isNot := by
  exact needs_two (a := 3) (b := 19) (c := 23) (d := 63) C fits computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem needs_two_cofactor (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) =
      (0x0affa088 : ℕ).testBit (tableIndex x)) : 2 ≤ C.gates.countP isNot := by
  exact needs_two (a := 3) (b := 11) (c := 15) (d := 31) C fits computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem needs_two_leaf (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) =
      (0x2f8a : ℕ).testBit (tableIndex x)) : 2 ≤ C.gates.countP isNot := by
  exact needs_two (a := 1) (b := 5) (c := 7) (d := 15) C fits computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def quotientFn (x : Fin 5 → Bool) : Bool := (0x0affa088 : ℕ).testBit (tableIndex x)

theorem complement_needs_two_cofactor (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = !quotientFn x) :
    2 ≤ C.gates.countP isNot := by
  have complementary : ∀ x : Fin 5 → Bool,
      (!quotientFn x) = (0xf5005f77 : ℕ).testBit (tableIndex x) := by decide +kernel
  exact needs_two (a := 0) (b := 3) (c := 11) (d := 15) C fits
    (fun x => (computes x).trans (complementary x))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem fold_length (gs : List Gate) (xs : List Bool) :
    (gs.foldl step xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [step]; omega

private theorem eval_last (gs : List Gate) (g : Gate) (xs : List Bool) :
    (⟨gs ++ [g], xs.length + gs.length⟩ : Circuit).eval xs = readGate (gs.foldl step xs) g := by
  unfold Circuit.eval Circuit.wires
  rw [List.foldl_append]
  change ((gs.foldl step xs) ++ [readGate (gs.foldl step xs) g]).getD
    (xs.length + gs.length) false = readGate (gs.foldl step xs) g
  rw [← fold_length gs xs]
  simp

theorem terminal_not_of_complement {n : Nat} (f : (Fin n → Bool) → Bool) (gs : List Gate)
    (g : Gate) (ng : g.op = .not) (fits : FanInTwo ⟨gs ++ [g], n + gs.length⟩)
    (computes : ∀ x : Fin n → Bool, (⟨gs ++ [g], n + gs.length⟩ : Circuit).eval (List.ofFn x) = f x)
    (zero : f (fun _ => false) = false)
    (complementLower : ∀ (D : Circuit), FanInTwo D →
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) = !f x) → 2 ≤ D.gates.countP isNot) :
    3 ≤ (gs ++ [g]).countP isNot := by
  have formula (x : Fin n → Bool) : readGate (gs.foldl step (List.ofFn x)) g = f x := by
    rw [← eval_last]
    simpa using computes x
  cases hi : g.inputs with
  | nil =>
    have h : true = f (fun _ => false) := by
      simpa only [ng, hi, readGate, GateOp.eval, List.map_nil, List.headD_nil, Bool.not_false]
        using formula (fun _ => false)
    have impossible : true = false := h.trans zero
    cases impossible
  | cons i rest =>
    let D : Circuit := ⟨gs, i⟩
    have hD : FanInTwo D := fun a ha => fits a (List.mem_append_left _ ha)
    have comp (x : Fin n → Bool) : D.eval (List.ofFn x) = !f x := by
      have h := formula x
      have hr : (!((gs.foldl step (List.ofFn x)).getD i false)) = f x := by
        simpa only [readGate, ng, GateOp.eval, hi, List.map_cons, List.headD_cons] using h
      change (gs.foldl step (List.ofFn x)).getD i false = !f x
      rw [← hr, Bool.not_not]
    have htwo := complementLower D hD comp
    change 2 ≤ gs.countP isNot at htwo
    simp [isNot, ng]
    omega

theorem terminal_not_needs_three (gs : List Gate) (g : Gate) (ng : g.op = .not)
    (fits : FanInTwo ⟨gs ++ [g], 5 + gs.length⟩)
    (computes : ∀ x : Fin 5 → Bool, (⟨gs ++ [g], 5 + gs.length⟩ : Circuit).eval (List.ofFn x) = quotientFn x) :
    3 ≤ (gs ++ [g]).countP isNot :=
  terminal_not_of_complement quotientFn gs g ng fits computes (by decide) complement_needs_two_cofactor

end L126597.NotLower

namespace L126597.Leaf8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L126597.AigCare L126597.CircuitMasks L126597.NotLower

def table (x : Fin 4 → Bool) : Bool := (0x2f80 : ℕ).testBit (tableIndex x)

private def care (r : Fin 8) (i : Fin 4) : Bool :=
  (([2, 4, 5, 7, 10, 12, 13, 15] : List Nat).getD r 0).testBit i.val

theorem gate_bounds_of_exclusion
    (excluded : ∀ {k st}, k ≤ 5 → Reach [102, 51, 119, 120] k st → 44 ∉ st)
    (C : Circuit) (fits : FanInTwo C)
    (evaluates : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = table x) :
    6 ≤ C.gates.countP nonNot ∧ 2 ≤ C.gates.countP isNot := by
  have negations : 2 ≤ C.gates.countP isNot :=
    needs_two (a := 8) (b := 12) (c := 13) (d := 15) C fits evaluates
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨k, st, capacity, reaches, known⟩ := transmitted_on C fits care [102, 51, 119, 120]
    (by intro i; fin_cases i <;> decide)
  have target : mask (fun r => C.eval (List.ofFn (care r))) = 44 := by
    simp_rw [evaluates]
    decide
  rw [target] at known
  refine ⟨?_, negations⟩
  by_contra! small
  exact excluded (by omega) reaches (known.resolve_left (by decide : 44 ≠ 0))

theorem gate_partition (C : Circuit) :
    C.gates.length = C.gates.countP isNot + C.gates.countP nonNot := by
  have parts := List.length_eq_countP_add_countP isNot (l := C.gates)
  have equal : (fun g : Gate => !isNot g) = nonNot := by
    funext g
    cases h : g.op <;> simp [isNot, nonNot, h]
  change C.gates.length = C.gates.countP isNot + C.gates.countP (fun g => !isNot g) at parts
  rwa [equal] at parts

theorem lower_of_exclusion
    (excluded : ∀ {k st}, k ≤ 5 → Reach [102, 51, 119, 120] k st → 44 ∉ st)
    (s : Nat) (computed : HasCircuitSize 4 table s) : 8 ≤ s := by
  obtain ⟨C, fits, size, evaluates⟩ := computed
  have ⟨binary, negations⟩ := gate_bounds_of_exclusion excluded C fits evaluates
  have parts := gate_partition C
  change C.gates.length ≤ s at size
  omega

end L126597.Leaf8

namespace L127557

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport.Readers
open ReaderSupport.PermInputs (drop_pinned relabel_size)

def original (x : Fin 6 → Bool) : Bool := (6911956294369583264 : Nat).testBit (tableIndex x)
def firstQuotient (x : Fin 5 → Bool) : Bool := (1609315232 : Nat).testBit (tableIndex x)
def core (x : Fin 4 → Bool) : Bool := (13804 : Nat).testBit (tableIndex x)

def coreWitness : Circuit := ⟨[
  ⟨.and, [1, 2]⟩,
  ⟨.not, [2]⟩,
  ⟨.and, [0, 5]⟩,
  ⟨.or, [0, 3]⟩,
  ⟨.not, [3]⟩,
  ⟨.and, [1, 8]⟩,
  ⟨.or, [4, 6]⟩,
  ⟨.not, [10]⟩,
  ⟨.and, [7, 11]⟩,
  ⟨.or, [9, 12]⟩], 13⟩

def witness : Circuit := ⟨[
  ⟨.and, [0, 2]⟩,
  ⟨.and, [3, 5]⟩,
  ⟨.and, [6, 4]⟩,
  ⟨.not, [4]⟩,
  ⟨.and, [1, 9]⟩,
  ⟨.or, [1, 7]⟩,
  ⟨.not, [7]⟩,
  ⟨.and, [6, 12]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.not, [14]⟩,
  ⟨.and, [11, 15]⟩,
  ⟨.or, [13, 16]⟩], 17⟩

set_option maxRecDepth 8192 in
theorem upper : HasCircuitSize 6 original 12 := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [witness, FanInTwo]

theorem upper_core : HasCircuitSize 4 core 10 := by
  refine ⟨coreWitness, ?_, by decide, by decide +kernel⟩
  simp [coreWitness, FanInTwo]

private theorem pinned_floor {n k : Nat} (positive : 0 < n)
    {f : (Fin (n + 1) → Bool) → Bool} {g : (Fin n → Bool) → Bool}
    (pin : Fin (n + 1)) (order : Fin n → Fin n) (essential : Dep f pin)
    (varies : ∀ b : Bool, ∃ x y, f (Function.update x pin b) ≠ f (Function.update y pin b))
    (table : (fun x => f (Fin.insertNth pin true (x ∘ order))) = g)
    (lower : ∀ s, HasCircuitSize n g s → k ≤ s) :
    ∀ s, HasCircuitSize (n + 1) f s → k + 1 ≤ s := by
  intro s fits
  obtain ⟨gs, out, least, size⟩ := exists_least _ f s (dep_nc essential) fits
  obtain ⟨j, reads⟩ := L126597.ReaderPath.has_reader least pin essential (varies false)
  obtain ⟨t, saves, fixed⟩ := least.save pin true (varies true) {j} (by
    intro i member
    have eq := Finset.mem_singleton.mp member
    subst i
    exact rc_input true reads)
  have reduced := relabel_size order _ t (drop_pinned n positive f pin true t fixed)
  rw [table] at reduced
  have floor := lower t reduced
  simp at saves
  omega

private theorem first_varies (b : Bool) : ∃ x y : Fin 6 → Bool,
    original (Function.update x (5 : Fin 6) b) ≠ original (Function.update y (5 : Fin 6) b) := by
  cases b <;> exact ⟨fun _ => false, fun i => (5 : Nat).testBit i.val, by decide +kernel⟩

private theorem second_varies (b : Bool) : ∃ x y : Fin 5 → Bool,
    firstQuotient (Function.update x (2 : Fin 5) b) ≠ firstQuotient (Function.update y (2 : Fin 5) b) := by
  cases b
  · exact ⟨fun _ => false, fun i => (8 : Nat).testBit i.val, by decide +kernel⟩
  · exact ⟨fun _ => false, fun i => (1 : Nat).testBit i.val, by decide +kernel⟩

set_option maxRecDepth 8192 in
private theorem first_table : (fun x : Fin 5 → Bool => original (Fin.insertNth (5 : Fin 6) true (x ∘ id))) =
    firstQuotient := by
  exact funext (show ∀ x : Fin 5 → Bool, _ from by decide +kernel)

private def coreOrder : Fin 4 → Fin 4 := ![1, 0, 3, 2]

set_option maxRecDepth 8192 in
private theorem second_table : (fun x : Fin 4 → Bool => firstQuotient (Fin.insertNth (2 : Fin 5) true (x ∘ coreOrder))) =
    core := by
  exact funext (show ∀ x : Fin 4 → Bool, _ from by decide +kernel)

theorem lower_from_core (floor : ∀ s, HasCircuitSize 4 core s → 10 ≤ s) :
    ∀ s, HasCircuitSize 6 original s → 12 ≤ s := by
  have first : Dep original (5 : Fin 6) := ⟨fun i => (8 : Nat).testBit i.val, by decide +kernel⟩
  have second : Dep firstQuotient (2 : Fin 5) := ⟨fun i => (1 : Nat).testBit i.val, by decide +kernel⟩
  have middle := pinned_floor (by decide) (2 : Fin 5) coreOrder second second_varies second_table floor
  exact pinned_floor (by decide) (5 : Fin 6) id first first_varies first_table middle

end L127557

namespace L127557.FreeCare

open L126597.AigCare

def bits (wire : Nat) : Nat := 1 <<< wire

def maskGate (x y : Nat) : Nat :=
  bits (x &&& y) ||| bits (x ||| y) ||| bits (x &&& (127 ^^^ y)) ||| bits ((127 ^^^ x) &&& y)

def binaryMask : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl (fun acc y ↦ acc ||| maskGate x y) (binaryMask xs)

def wireMask (xs : List Nat) : Nat := xs.foldl (fun acc x ↦ acc ||| bits x) 0

def mayComplete (xs : List Nat) (known computed : Nat) : Bool :=
  let first := known ||| computed
  first.testBit 45 || xs.any fun x ↦ (partnerMasks[x]?.getD 0 &&& first) != 0
where
  partnerMasks : Array Nat := #[
    35184372088832, 52776558133248, 175921860444160, 0, 37383395344384, 56075093016576, 0, 0,
    35321811042304, 52982716563456, 0, 0, 37529424232448, 56294136348672, 0, 0,
    2305878193585782784, 0, 11529390967928913920, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    35184372097024, 52776558145536, 0, 0, 37383395353088, 56075093029632, 0, 0,
    35321811050528, 52982716575792, 0, 0, 37529424241186, (((11529390967929241605 : Nat) <<< 64) ||| 11529412077693514551), 0, (((2305878193586044932 : Nat) <<< 64) ||| 2305878193586044932),
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, (((175921860771840 : Nat) <<< 64) ||| 175921860771840), 0, (((35184372350976 : Nat) <<< 64) ||| 35184372350976),
    (((35184372088832 : Nat) <<< 64) ||| 35184372088832), 0, (((175921860444160 : Nat) <<< 64) ||| 175921860444160), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    (((2305878193585782784 : Nat) <<< 64) ||| 2305878193585782784), 0, (((11529390967928913920 : Nat) <<< 64) ||| 11529390967928913920), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, (((327685 : Nat) <<< 64) ||| 11529390967928913920), 0, (((262148 : Nat) <<< 64) ||| 2305878193585782784),
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, (((327680 : Nat) <<< 64) ||| 175921860444160), 0, (((262144 : Nat) <<< 64) ||| 35184372088832)
  ]

def prefixNext (xs : List Nat) : List Nat :=
  let allowed := binaryMask xs
  0 :: ((List.range 128).filter fun x ↦ x != 0 && allowed.testBit x && !(xs.contains x))

def augment (w : Nat) (xs : List Nat) : List Nat := if w = 0 then xs else w :: xs

def testedTwo (xs : List Nat) : Bool := mayComplete xs (wireMask xs) (binaryMask xs)

def rejectLater (xs : List Nat) (computed known : Nat) : Bool :=
  (prefixNext xs).all fun w ↦
    if w = 0 then !(mayComplete xs known computed) else
      let added := xs.foldl (fun acc v ↦ acc ||| maskGate w v) computed
      !(mayComplete (w :: xs) (known ||| bits w) added)

def rejectPrefix : Nat → List Nat → Bool
  | 0, wires => rejectLater wires (binaryMask wires) (wireMask wires)
  | k + 1, wires => (prefixNext wires).all fun w ↦ rejectPrefix k (augment w wires)

end L127557.FreeCare

namespace L127557.FreeCare

open L126597.AigCare

def base : List Nat := [106, 89, 102, 120]

inductive Prefix : Nat → List Nat → Prop
  | zero : Prefix 0 base
  | step {k wires w} : Prefix k wires → w ∈ prefixNext wires → Prefix (k + 1) (augment w wires)

theorem bits_test {x z : Nat} : (bits x).testBit z = decide (x = z) := by
  simp [bits, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem gate_test {x y z : Nat} : (maskGate x y).testBit z = true ↔ z ∈ gateOps x y := by
  simp only [maskGate, gateOps, Nat.testBit_or, bits_test, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> intro h
  · rcases h with (((h | h) | h) | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · rcases h with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h.symm))
    · exact Or.inl (Or.inl (Or.inr h.symm))
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr h.symm

theorem wire_test {xs : List Nat} {start z : Nat} :
    (xs.foldl (fun acc x ↦ acc ||| bits x) start).testBit z = true ↔
      start.testBit z = true ∨ z ∈ xs := by
  induction xs generalizing start with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, bits_test, decide_eq_true_eq,
      List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h

theorem binary_fold_test {a : Nat} {xs : List Nat} {start z : Nat} :
    (xs.foldl (fun acc y ↦ acc ||| maskGate a y) start).testBit z = true ↔
      start.testBit z = true ∨ ∃ y ∈ xs, z ∈ gateOps a y := by
  induction xs generalizing start with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, gate_test, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl rfl, h⟩
      · obtain ⟨y, hy, h⟩ := h
        exact Or.inr ⟨y, Or.inr hy, h⟩
    · rintro (h | ⟨y, h | h, hy⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (h ▸ hy))
      · exact Or.inr ⟨y, h, hy⟩

theorem binary_test {xs : List Nat} {a b z : Nat} (ha : a ∈ xs) (hb : b ∈ xs)
    (distinct : a ≠ b) (hop : z ∈ gateOps a b) : (binaryMask xs).testBit z = true := by
  induction xs with
  | nil => simp at ha
  | cons x l ih =>
    rw [binaryMask, binary_fold_test]
    rcases List.mem_cons.mp ha with rfl | h₁ <;> rcases List.mem_cons.mp hb with rfl | h₂
    · contradiction
    · exact Or.inr ⟨b, h₂, hop⟩
    · exact Or.inr ⟨a, h₁, permute_gateOp hop⟩
    · exact Or.inl (ih h₁ h₂)

private theorem zero_bounded (x : Fin 128) : ∀ z ∈ gateOps 0 x, z = 0 ∨ z = x := by
  revert x
  decide +kernel

private theorem same_bounded (x : Fin 128) : ∀ z ∈ gateOps x x, z = 0 ∨ z = x := by
  revert x
  decide +kernel

theorem prefix_has_bound {k wires} (h : Prefix k wires) : ∀ x ∈ wires, x < 128 := by
  induction h with
  | zero => simp [base]
  | @step k wires w shown hw ih =>
    intro x hx
    by_cases hw0 : w = 0
    · exact ih _ (by simpa [augment, hw0] using hx)
    rw [augment, ite_eq_right hw0, List.mem_cons] at hx
    rcases hx with rfl | h
    · exact List.mem_range.mp ((List.mem_filter.mp
        ((List.mem_cons.mp hw).resolve_left hw0)).1)
    · exact ih _ h

private theorem hard_bounded_state {k wires} (h : Reach base k wires) : ∀ w ∈ wires, w < 128 := by
  induction h with
  | zero => simp [base, List.mem_cons]
  | @step k wires x y z h hx hy hz ih =>
    intro w member
    rcases List.mem_cons.mp member with rfl | earlier
    · exact bounded_op (ih x hx) (ih y hy) hz
    · exact ih w earlier

theorem prefix_normalization {k wires} (h : Reach base k wires) :
    ∃ state, Prefix k state ∧ ∀ w ∈ wires, w = 0 ∨ w ∈ state := by
  induction h with
  | zero => exact ⟨base, Prefix.zero, fun _ h ↦ Or.inr h⟩
  | @step k wires x y z h hx hy hz ih =>
    obtain ⟨state, hst, hr⟩ := ih
    by_cases fresh : z ≠ 0 ∧ z ∉ state
    · have xb := hard_bounded_state h _ hx
      have yb := hard_bounded_state h _ hy
      have hne : x ≠ y := by
        intro e
        subst y
        rcases same_bounded ⟨x, xb⟩ z hz with h0 | h1
        · exact fresh.1 h0
        · rcases hr x hx with h0 | ha
          · exact fresh.1 (h1.trans h0)
          · exact fresh.2 (h1 ▸ ha)
      have sx : x ∈ state := by
        rcases hr x hx with rfl | already
        · rcases zero_bounded ⟨y, yb⟩ z hz with h0 | e
          · exact (fresh.1 h0).elim
          · rcases hr y hy with h0 | already
            · exact (fresh.1 (e.trans h0)).elim
            · exact (fresh.2 (e ▸ already)).elim
        · exact already
      have sy : y ∈ state := by
        rcases hr y hy with rfl | already
        · rcases zero_bounded ⟨x, xb⟩ z (permute_gateOp hz) with h0 | e
          · exact (fresh.1 h0).elim
          · exact (fresh.2 (e ▸ sx)).elim
        · exact already
      have new : z ∈ prefixNext state := by
        apply List.mem_cons_of_mem
        apply List.mem_filter.mpr
        exact ⟨List.mem_range.mpr (bounded_op xb yb hz), by
          simp [fresh.1, fresh.2, binary_test sx sy hne hz]⟩
      have advanced := Prefix.step hst new
      rw [augment, ite_eq_right fresh.1] at advanced
      refine ⟨z :: state, advanced, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr List.mem_cons_self
      · exact (hr w hw).imp id (List.mem_cons_of_mem _)
    · have advanced := Prefix.step (w := 0) hst (by simp [prefixNext])
      refine ⟨state, by simpa [augment] using advanced, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · tauto
      · exact hr w hw

theorem prefix_pad {k wires} (h : Prefix k wires) (extra : Nat) : Prefix (k + extra) wires := by
  induction extra with
  | zero => exact h
  | succ j ih =>
    have advanced := Prefix.step (w := 0) ih (by simp [prefixNext])
    simpa [augment, Nat.add_assoc] using advanced

theorem checked_at_prefix {k wires} (checked : rejectPrefix 3 base = true)
    (h : Prefix k wires) (small : k ≤ 3) : rejectPrefix (3 - k) wires = true := by
  induction h with
  | zero => exact checked
  | @step k wires w shown hw ih =>
    have previous := ih (by omega)
    have eq : 3 - k = (3 - (k + 1)) + 1 := by omega
    rw [eq, rejectPrefix] at previous
    exact List.all_eq_true.mp previous w hw

theorem chosen_bit {wires : List Nat} {w : Nat} (hw : w ∈ prefixNext wires) (hn : w ≠ 0) :
    (binaryMask wires).testBit w = true := by
  have h := (List.mem_filter.mp ((List.mem_cons.mp hw).resolve_left hn)).2
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem two_reject
    (mate : ∀ x y : Fin 128,
      (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val = (gateOps x.val y.val).contains 45)
    {wires : List Nat} {known : Nat} {w v : Nat} (bounded : ∀ x ∈ wires, x < 128)
    (covered : ∀ x ∈ wires, known.testBit x = true)
    (rejected : mayComplete wires known (binaryMask wires) = false)
    (hw : w ∈ prefixNext wires) (hv : v ∈ prefixNext (augment w wires)) :
    45 ∉ augment v (augment w wires) := by
  intro hit
  have found (bit : (known ||| binaryMask wires).testBit 45 = true) : False := by
    simp [mayComplete, bit] at rejected
  have absent : 45 ∉ wires := fun h ↦ found (by simp [covered 45 h])
  have unavailable : (binaryMask wires).testBit 45 = false := by
    cases h : (binaryMask wires).testBit 45
    · rfl
    · exact (found (by simp [h])).elim
  have prev : 45 ∉ augment w wires := by
    by_cases n : w = 0
    · simpa [augment, n] using absent
    rw [augment, ite_eq_right n, List.mem_cons]
    rintro (equal | h)
    · subst w
      exact found (by simp [chosen_bit hw (by decide : 45 ≠ 0)])
    · exact absent h
  have vtarget : v = 45 := by
    by_cases n : v = 0
    · exact (prev (by simpa [augment, n] using hit)).elim
    rw [augment, ite_eq_right n, List.mem_cons] at hit
    exact (hit.resolve_right prev).symm
  subst v
  have final_bit := chosen_bit hv (by decide : 45 ≠ 0)
  by_cases n : w = 0
  · rw [augment, ite_eq_left n, unavailable] at final_bit
    exact Bool.false_ne_true final_bit
  rw [augment, ite_eq_right n, binaryMask, binary_fold_test] at final_bit
  obtain ⟨a, ha, hop⟩ := final_bit.resolve_left (by simp [unavailable])
  have wb : w < 128 := List.mem_range.mp ((List.mem_filter.mp
    ((List.mem_cons.mp hw).resolve_left n)).1)
  have partner := mate ⟨a, bounded a ha⟩ ⟨w, wb⟩
  rw [List.contains_iff_mem.mpr (permute_gateOp hop)] at partner
  have present : (known ||| binaryMask wires).testBit w = true := by simp [chosen_bit hw n]
  have nonzero : (mayComplete.partnerMasks[a]?.getD 0 &&& (known ||| binaryMask wires)) ≠ 0 := by
    intro hz
    have hb := Nat.testBit_and (mayComplete.partnerMasks[a]?.getD 0) (known ||| binaryMask wires) w
    rw [hz] at hb
    simp [partner, present] at hb
  have hitPair : (wires.any fun x ↦ (mayComplete.partnerMasks[x]?.getD 0 &&&
      (known ||| binaryMask wires)) != 0) = true :=
    List.any_eq_true.mpr ⟨a, ha, by simp [nonzero]⟩
  simp [mayComplete, hitPair] at rejected

theorem at_four (checked : rejectPrefix 3 base = true) {state w}
    (firstThree : Prefix 3 state) (step : w ∈ prefixNext state) :
    ∃ known, (∀ a ∈ augment w state, known.testBit a = true) ∧
      mayComplete (augment w state) known (binaryMask (augment w state)) = false := by
  have audited : rejectLater state (binaryMask state) (wireMask state) = true :=
    checked_at_prefix checked firstThree (by decide)
  have claim := List.all_eq_true.mp audited w step
  by_cases zero : w = 0
  · refine ⟨wireMask state, ?_, ?_⟩
    · intro a ha
      rw [augment, ite_eq_left zero] at ha
      exact wire_test.mpr (Or.inr ha)
    · rw [augment, ite_eq_left zero]
      simpa [zero] using claim
  refine ⟨wireMask state ||| bits w, ?_, ?_⟩
  · intro a ha
    rw [augment, ite_eq_right zero, List.mem_cons] at ha
    rcases ha with rfl | old
    · simp [bits_test]
    · have bit : (wireMask state).testBit a = true := wire_test.mpr (Or.inr old)
      simp [bit]
  · rw [augment, ite_eq_right zero, binaryMask]
    simpa [zero] using claim

theorem take_prefix {k wires} (h : Prefix (k + 1) wires) :
    ∃ state w, Prefix k state ∧ w ∈ prefixNext state ∧ wires = augment w state := by
  cases h with
  | step h hw => exact ⟨_, _, h, hw, rfl⟩

theorem exclude_if_verified
    (checked : rejectPrefix 3 base = true)
    (mate : ∀ x y : Fin 128,
      (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val = (gateOps x.val y.val).contains 45)
    {k wires} (size : k ≤ 6) (build : Reach base k wires) : 45 ∉ wires := by
  intro h
  obtain ⟨last, lastBuild, transfer⟩ := prefix_normalization build
  have padded := prefix_pad lastBuild (6 - k)
  rw [show k + (6 - k) = 6 by omega] at padded
  have hmem := (transfer 45 h).resolve_left (by decide)
  obtain ⟨s5, v, p5, hv, rfl⟩ := take_prefix padded
  obtain ⟨s4, w, p4, hw, rfl⟩ := take_prefix p5
  obtain ⟨s3, u, p3, hu, rfl⟩ := take_prefix p4
  obtain ⟨known, covered, rejected⟩ := at_four checked p3 hu
  exact two_reject mate (prefix_has_bound (Prefix.step p3 hu)) covered rejected hw hv hmem

end L127557.FreeCare

namespace L127557.FreeCare

def mateMask (wire : Nat) : Nat := (mayComplete.partnerMasks[wire]?).getD 0

def mateUnion : List Nat → Nat
  | [] => 0
  | x :: tail => mateMask x ||| mateUnion tail

def knownMask : List Nat → Nat
  | [] => 0
  | x :: tail => bits x ||| knownMask tail

def freshChoices (computed known : Nat) : List Nat :=
  0 :: (List.range 128).filter fun w => w != 0 && computed.testBit w && !(known.testBit w)

def addPairs (wires : List Nat) (wire computed : Nat) : Nat :=
  wires.foldl (fun acc other => acc ||| maskGate wire other) computed

def combines (known computed mates : Nat) : Bool :=
  let first := known ||| computed
  first.testBit 45 || mates &&& first != 0

def rejectFast : Nat → List Nat → Nat → Nat → Nat → Bool
  | 0, wires, computed, known, mates =>
    (freshChoices computed known).all fun w =>
      if w = 0 then !(combines known computed mates) else
      !(combines (known ||| bits w) (addPairs wires w computed) (mates ||| mateMask w))
  | k + 1, wires, computed, known, mates =>
    (freshChoices computed known).all fun w =>
      if w = 0 then rejectFast k wires computed known mates else
      rejectFast k (w :: wires) (addPairs wires w computed) (known ||| bits w) (mates ||| mateMask w)

def startFast (depth : Nat) (wires : List Nat) : Bool :=
  rejectFast depth wires (binaryMask wires) (knownMask wires) (mateUnion wires)

end L127557.FreeCare

namespace L127557.FreeCare

private theorem knownMask_fold (wires : List Nat) (start : Nat) :
    wires.foldl (fun acc wire => acc ||| bits wire) start = (start ||| knownMask wires) := by
  induction wires generalizing start with
  | nil => simp [knownMask]
  | cons x rest ih => simp [ih, knownMask, Nat.lor_assoc]

private theorem knownMask_eq (wires : List Nat) : knownMask wires = wireMask wires := by
  simp [wireMask, knownMask_fold]

private theorem known_test (wires : List Nat) (w : Nat) :
    (knownMask wires).testBit w = wires.contains w := by
  apply Bool.eq_iff_iff.mpr
  simp [knownMask_eq, wireMask, wire_test]

private theorem fresh_eq (wires : List Nat) :
    freshChoices (binaryMask wires) (knownMask wires) = prefixNext wires := by
  unfold freshChoices prefixNext
  congr 1
  apply List.filter_congr
  intro w _
  rw [known_test]

private theorem union_intersection (a b c : Nat) : (a ||| b) &&& c = ((a &&& c) ||| (b &&& c)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

private theorem mateUnion_some (wires : List Nat) (wanted : Nat) :
    wires.any (fun w => (mateMask w &&& wanted) != 0) = (mateUnion wires &&& wanted != 0) := by
  induction wires with
  | nil => simp [mateUnion]
  | cons a rest ih =>
    simp only [List.any_cons, ih, mateUnion, union_intersection]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, bne_iff_ne, Ne, Nat.or_eq_zero_iff]
    constructor
    · intro one both
      exact one.elim (fun absent => absent both.1) (fun absent => absent both.2)
    · intro notBoth
      by_cases left : mateMask a &&& wanted = 0
      · exact Or.inr (fun right => notBoth ⟨left, right⟩)
      · exact Or.inl left

private theorem combines_eq (wires : List Nat) (known computed : Nat) :
    combines known computed (mateUnion wires) = mayComplete wires known computed := by
  unfold combines mayComplete
  dsimp only
  rw [← mateUnion_some]
  rfl

theorem startFast_eq (depth : Nat) (wires : List Nat) : startFast depth wires = rejectPrefix depth wires := by
  induction depth generalizing wires with
  | zero =>
    simp only [startFast, rejectFast, rejectPrefix, rejectLater, fresh_eq]
    apply List.all_congr rfl
    intro w
    by_cases empty : w = 0
    · simp [empty, combines_eq, knownMask_eq]
    · have eq : mateUnion wires ||| mateMask w = mateUnion (w :: wires) := by
        simp [mateUnion, Nat.lor_comm]
      simp only [empty, ite_false, eq, combines_eq, knownMask_eq, addPairs]
  | succ k ih =>
    simp only [startFast, rejectFast, rejectPrefix, fresh_eq]
    apply List.all_congr rfl
    intro w
    by_cases empty : w = 0
    · simpa only [empty, ite_true, augment, startFast] using ih wires
    · simp only [empty, ite_false, augment]
      have eq := ih (w :: wires)
      unfold startFast at eq
      simpa only [binaryMask, addPairs, knownMask, mateUnion, Nat.lor_comm] using eq

theorem verifyFast {depth : Nat} {wires : List Nat} (h : startFast depth wires = true) :
    rejectPrefix depth wires = true :=
  (startFast_eq depth wires).symm.trans h

end L127557.FreeCare

namespace L127557.FreeCare

open L126597.AigCare

theorem flush_pairs (extra : List Nat) (wire start : Nat) :
    addPairs extra wire start = start ||| addPairs extra wire 0 := by
  unfold addPairs
  induction extra generalizing start with
  | nil => simp
  | cons head rest ih =>
    simp only [List.foldl_cons]
    rw [ih (start ||| maskGate wire head), ih (0 ||| maskGate wire head)]
    simp [Nat.lor_assoc]

private theorem maskGate_swap (a b : Nat) : maskGate a b = maskGate b a := by
  unfold maskGate
  rw [Nat.and_comm a b, Nat.or_comm a b, Nat.and_comm a (127 ^^^ b),
    Nat.and_comm (127 ^^^ a) b]
  ac_rfl

private theorem pairs_perm {a b : List Nat} (p : a.Perm b) (wire initial : Nat) :
    addPairs a wire initial = addPairs b wire initial := by
  unfold addPairs
  induction p generalizing initial with
  | nil => rfl
  | cons x p ih => exact ih _
  | swap x y rest =>
    simp only [List.foldl_cons]
    rw [show (initial ||| maskGate wire y) ||| maskGate wire x =
      (initial ||| maskGate wire x) ||| maskGate wire y by ac_rfl]
  | trans p q ih ih' => exact (ih _).trans (ih' _)

private theorem binary_swap (a b : Nat) (rest : List Nat) :
    binaryMask (a :: b :: rest) = binaryMask (b :: a :: rest) := by
  change addPairs rest a (addPairs rest b (binaryMask rest) ||| maskGate a b) =
    addPairs rest b (addPairs rest a (binaryMask rest) ||| maskGate b a)
  rw [flush_pairs rest a (addPairs rest b (binaryMask rest) ||| maskGate a b),
    flush_pairs rest b (addPairs rest a (binaryMask rest) ||| maskGate b a),
    flush_pairs rest a (binaryMask rest), flush_pairs rest b (binaryMask rest), maskGate_swap b a]
  ac_rfl

private theorem binary_perm {a b : List Nat} (p : a.Perm b) : binaryMask a = binaryMask b := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [binaryMask, ih]
    exact pairs_perm p _ _
  | swap x y rest => exact binary_swap y x rest
  | trans p q ih ih' => exact ih.trans ih'

private theorem known_perm {a b : List Nat} (p : a.Perm b) : knownMask a = knownMask b := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [knownMask, ih]
  | swap x y rest => simp only [knownMask]; ac_rfl
  | trans p q ih ih' => exact ih.trans ih'

private theorem mates_perm {a b : List Nat} (p : a.Perm b) : mateUnion a = mateUnion b := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [mateUnion, ih]
  | swap x y rest =>
    change mateMask y ||| (mateMask x ||| mateUnion rest) =
      mateMask x ||| (mateMask y ||| mateUnion rest)
    rw [← Nat.lor_assoc, Nat.lor_comm (mateMask y) (mateMask x), Nat.lor_assoc]
  | trans p q ih ih' => exact ih.trans ih'

private theorem fast_perm {a b : List Nat} (p : a.Perm b) (depth possible known mates : Nat) :
    rejectFast depth a possible known mates = rejectFast depth b possible known mates := by
  induction depth generalizing a b possible known mates with
  | zero =>
    simp only [rejectFast]
    apply List.all_congr rfl
    intro w
    rw [pairs_perm p]
  | succ depth ih =>
    simp only [rejectFast]
    apply List.all_congr rfl
    intro w
    rw [ih p, pairs_perm p, ih (p.cons w)]

theorem swapped_prefix (a b : Nat) :
    rejectPrefix 1 (augment b (augment a base)) = rejectPrefix 1 (augment a (augment b base)) := by
  by_cases az : a = 0
  · simp [az, augment]
  by_cases bz : b = 0
  · simp [bz, augment]
  simp only [augment, az, bz, ite_false]
  let swaps : (b :: a :: base).Perm (a :: b :: base) := List.Perm.swap a b base
  rw [← startFast_eq, ← startFast_eq]
  unfold startFast
  rw [binary_perm swaps, known_perm swaps, mates_perm swaps, fast_perm swaps]

theorem reject_for_perm {a b : List Nat} (p : a.Perm b) (n : Nat) :
    rejectPrefix n a = rejectPrefix n b := by
  rw [← startFast_eq n a, ← startFast_eq n b]
  unfold startFast
  rw [binary_perm p, known_perm p, mates_perm p, fast_perm p]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mates_checked : ∀ x y : Fin 128,
    (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val =
      (L126597.AigCare.gateOps x.val y.val).contains 45 := by
  decide +kernel

def rowSwap (w : Nat) : Nat :=
  let word := w <<< 1
  let permuted := ((word &&& 160) >>> 5) ||| (word &&& 66) |||
    ((word &&& 16) >>> 1) ||| ((word &&& 8) <<< 1) ||| ((word &&& 5) <<< 5)
  (if permuted % 2 == 0 then permuted else permuted ^^^ 255) >>> 1

private theorem finite_agreement : ∀ w : Fin 128,
    rowSwap w.val < 128 ∧ rowSwap (rowSwap w.val) = w.val := by
  decide +kernel

private theorem swapBound {w : Nat} (h : w < 128) : rowSwap w < 128 :=
  (finite_agreement ⟨w, h⟩).1

private theorem twiceSwap {w : Nat} (h : w < 128) : rowSwap (rowSwap w) = w :=
  (finite_agreement ⟨w, h⟩).2

private theorem swap_zero : rowSwap 0 = 0 := by decide

private theorem swap_target : rowSwap 45 = 45 := by decide

private theorem swap_eq {a b : Nat} (ha : a < 128) (hb : b < 128) :
    rowSwap a = rowSwap b ↔ a = b := by
  constructor
  · intro equal
    simpa only [twiceSwap ha, twiceSwap hb] using congrArg rowSwap equal
  · exact congrArg rowSwap

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem finite_gate (a : Fin 128) : ∀ b : Fin 128,
    (gateOps a.val b.val).all
      (fun v => (gateOps (rowSwap a.val) (rowSwap b.val)).contains (rowSwap v)) = true := by
  fin_cases a <;> decide +kernel

private theorem map_gate {a b w : Nat} (ha : a < 128) (hb : b < 128)
    (mem : w ∈ gateOps a b) : rowSwap w ∈ gateOps (rowSwap a) (rowSwap b) := by
  have check := List.all_eq_true.mp (finite_gate ⟨a, ha⟩ ⟨b, hb⟩) w mem
  simpa using check

private theorem gate_equiv {a b w : Nat} (ha : a < 128) (hb : b < 128) (hw : w < 128) :
    w ∈ gateOps a b ↔ rowSwap w ∈ gateOps (rowSwap a) (rowSwap b) := by
  constructor
  · exact map_gate ha hb
  · intro mem
    simpa only [twiceSwap ha, twiceSwap hb, twiceSwap hw] using
      map_gate (swapBound ha) (swapBound hb) mem

private def Mirror (l r : Nat) : Prop :=
  l < 2 ^ 128 ∧ r < 2 ^ 128 ∧ ∀ w < 128, l.testBit w = r.testBit (rowSwap w)

private theorem mirror_zero : Mirror 0 0 := ⟨by decide, by decide, by simp⟩

private theorem mirror_or {a b c d : Nat} (h : Mirror a b) (k : Mirror c d) :
    Mirror (a ||| c) (b ||| d) :=
  ⟨Nat.or_lt_two_pow h.1 k.1, Nat.or_lt_two_pow h.2.1 k.2.1, by
    intro w hw
    rw [Nat.testBit_or, Nat.testBit_or, h.2.2 w hw, k.2.2 w hw]⟩

private theorem mirror_and {a b c d : Nat} (h : Mirror a b) (k : Mirror c d) :
    Mirror (a &&& c) (b &&& d) :=
  ⟨Nat.and_lt_two_pow _ k.1, Nat.and_lt_two_pow _ k.2.1, by
    intro w hw
    rw [Nat.testBit_and, Nat.testBit_and, h.2.2 w hw, k.2.2 w hw]⟩

private theorem mirror_zero_iff {a b : Nat} (h : Mirror a b) : a = 0 ↔ b = 0 := by
  constructor <;> intro pure <;> apply Nat.eq_of_testBit_eq <;> intro w
  · by_cases small : w < 128
    · simpa only [pure, Nat.zero_testBit, twiceSwap small] using
        (h.2.2 (rowSwap w) (swapBound small)).symm
    · have larger : 2 ^ 128 ≤ 2 ^ w :=
        Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt small)
      simpa only [Nat.zero_testBit] using Nat.testBit_lt_two_pow (h.2.1.trans_le larger)
  · by_cases small : w < 128
    · simpa only [pure, Nat.zero_testBit] using h.2.2 w small
    · have larger : 2 ^ 128 ≤ 2 ^ w :=
        Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt small)
      simpa only [Nat.zero_testBit] using Nat.testBit_lt_two_pow (h.1.trans_le larger)

private theorem bits_small (w : Nat) (small : w < 128) : bits w < 2 ^ 128 := by
  simpa only [bits, Nat.one_shiftLeft] using Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide) small

private theorem mirror_bits {w : Nat} (h : w < 128) : Mirror (bits w) (bits (rowSwap w)) := by
  refine ⟨bits_small w h, bits_small _ (swapBound h), ?_⟩
  intro v hv
  rw [bits_test, bits_test]
  apply Bool.eq_iff_iff.mpr
  simpa using (swap_eq h hv).symm

private theorem gate_small {a b : Nat} (ha : a < 128) (hb : b < 128) :
    maskGate a b < 2 ^ 128 := by
  have aBound : a < 2 ^ 7 := ha
  have bBound : b < 2 ^ 7 := hb
  have mask : (127 : Nat) < 2 ^ 7 := by decide
  have one : a &&& b < 2 ^ 7 := Nat.and_lt_two_pow _ bBound
  have two : a ||| b < 2 ^ 7 := Nat.or_lt_two_pow aBound bBound
  have three : a &&& (127 ^^^ b) < 2 ^ 7 :=
    Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow mask bBound)
  have four : (127 ^^^ a) &&& b < 2 ^ 7 := Nat.and_lt_two_pow _ bBound
  unfold maskGate
  exact Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (bits_small _ one) (bits_small _ two))
      (bits_small _ three)) (bits_small _ four)

private theorem mirror_gate {a b : Nat} (ha : a < 128) (hb : b < 128) :
    Mirror (maskGate a b) (maskGate (rowSwap a) (rowSwap b)) := by
  refine ⟨gate_small ha hb, gate_small (swapBound ha) (swapBound hb), ?_⟩
  intro w hw
  apply Bool.eq_iff_iff.mpr
  rw [gate_test, gate_test]
  exact gate_equiv ha hb hw

private theorem small_mate : ∀ w : Fin 128, mateMask w.val < 2 ^ 128 := by
  decide +kernel

private theorem mirror_mate {w : Nat} (hw : w < 128) :
    Mirror (mateMask w) (mateMask (rowSwap w)) := by
  refine ⟨small_mate ⟨w, hw⟩, small_mate ⟨rowSwap w, swapBound hw⟩, ?_⟩
  intro v hv
  unfold mateMask
  rw [mates_checked ⟨w, hw⟩ ⟨v, hv⟩, mates_checked ⟨rowSwap w, swapBound hw⟩ ⟨rowSwap v, swapBound hv⟩]
  apply Bool.eq_iff_iff.mpr
  simpa only [List.contains_iff_mem, swap_target] using gate_equiv hw hv (show 45 < 128 by decide)

private theorem mirror_add {wire computed next : Nat} (bound : wire < 128) {wires : List Nat}
    (small : ∀ w ∈ wires, w < 128) (havePair : Mirror computed next) :
    Mirror (addPairs wires wire computed) (addPairs (wires.map rowSwap) (rowSwap wire) next) := by
  unfold addPairs
  induction wires generalizing computed next with
  | nil => exact havePair
  | cons x rest ih =>
    apply ih (fun w hw => small w (List.mem_cons_of_mem _ hw))
    exact mirror_or havePair (mirror_gate bound (small x (by simp)))

private theorem mirror_binary {wires : List Nat} (small : ∀ w ∈ wires, w < 128) :
    Mirror (binaryMask wires) (binaryMask (wires.map rowSwap)) := by
  induction wires with
  | nil => exact mirror_zero
  | cons x rest ih =>
    have h := fun w mem => small w (List.mem_cons_of_mem _ mem)
    exact mirror_add (small x (by simp)) h (ih h)

private theorem mirror_known {wires : List Nat} (small : ∀ w ∈ wires, w < 128) :
    Mirror (knownMask wires) (knownMask (wires.map rowSwap)) := by
  induction wires with
  | nil => exact mirror_zero
  | cons x rest ih =>
    exact mirror_or (mirror_bits (small x (by simp))) (ih fun w hw => small w (List.mem_cons_of_mem _ hw))

private theorem mirror_mates {wires : List Nat} (small : ∀ w ∈ wires, w < 128) :
    Mirror (mateUnion wires) (mateUnion (wires.map rowSwap)) := by
  induction wires with
  | nil => exact mirror_zero
  | cons x rest ih =>
    exact mirror_or (mirror_mate (small x (by simp))) (ih fun w hw => small w (List.mem_cons_of_mem _ hw))

private theorem fresh_range {w possible known : Nat}
    (mem : w ∈ freshChoices possible known) : w < 128 := by
  rcases List.mem_cons.mp mem with rfl | h
  · decide
  · exact List.mem_range.mp (List.mem_filter.mp h).1

private theorem mapped_nonzero {w : Nat} (small : w < 128) (nz : w ≠ 0) : rowSwap w ≠ 0 :=
  fun ez => nz ((swap_eq small (by decide : 0 < 128)).mp (by simpa only [swap_zero] using ez))

private theorem fresh_mirror {w possible other known known' : Nat}
    (hw : w < 128) (h : Mirror possible other) (k : Mirror known known') :
    w ∈ freshChoices possible known ↔ rowSwap w ∈ freshChoices other known' := by
  by_cases zero : w = 0
  · simp [zero, freshChoices, swap_zero]
  have nz := mapped_nonzero hw zero
  simp [freshChoices, zero, nz, hw, swapBound hw, h.2.2 w hw, k.2.2 w hw]

private theorem all_mirror {left right : List Nat} {first second : Nat → Bool}
    (boundL : ∀ w ∈ left, w < 128) (boundR : ∀ w ∈ right, w < 128)
    (matching : ∀ w < 128, w ∈ left ↔ rowSwap w ∈ right)
    (agree : ∀ w < 128, first w = second (rowSwap w)) :
    left.all first = right.all second := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro h y mem
    have bound := boundR y mem
    have valid := swapBound bound
    have m : rowSwap y ∈ left := (matching _ valid).mpr (by rwa [twiceSwap bound])
    simpa only [agree _ valid, twiceSwap bound] using h _ m
  · intro h x mem
    have bound := boundL x mem
    rw [agree _ bound]
    exact h _ ((matching _ bound).mp mem)

private theorem combines_mirror {known known' possible possible' mates mates' : Nat}
    (a : Mirror known known') (b : Mirror possible possible') (c : Mirror mates mates') :
    combines known possible mates = combines known' possible' mates' := by
  have union := mirror_or a b
  have first := union.2.2 45 (by decide)
  rw [swap_target] at first
  have null := mirror_zero_iff (mirror_and c union)
  have nonzero : (mates &&& (known ||| possible) != 0) =
      (mates' &&& (known' ||| possible') != 0) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [bne_iff_ne] using not_congr null
  unfold combines
  dsimp only
  rw [first, nonzero]

private theorem fast_mirror (depth : Nat) {wires : List Nat}
    (small : ∀ w ∈ wires, w < 128) {possible possible' known known' mates mates' : Nat}
    (a : Mirror possible possible') (b : Mirror known known') (c : Mirror mates mates') :
    rejectFast depth wires possible known mates =
      rejectFast depth (wires.map rowSwap) possible' known' mates' := by
  induction depth generalizing wires possible possible' known known' mates mates' with
  | zero =>
    simp only [rejectFast]
    apply all_mirror (fun _ => fresh_range) (fun _ => fresh_range) (fun _ w => fresh_mirror w a b)
    intro w hw
    by_cases zero : w = 0
    · simp [zero, swap_zero, combines_mirror b a c]
    · simp only [zero, mapped_nonzero hw zero, ite_false]
      rw [combines_mirror (mirror_or b (mirror_bits hw)) (mirror_add hw small a) (mirror_or c (mirror_mate hw))]
  | succ depth ih =>
    simp only [rejectFast]
    apply all_mirror (fun _ => fresh_range) (fun _ => fresh_range) (fun _ w => fresh_mirror w a b)
    intro w hw
    by_cases zero : w = 0
    · simp [zero, swap_zero, ih small a b c]
    · simp only [zero, mapped_nonzero hw zero, ite_false]
      have ws : ∀ x ∈ w :: wires, x < 128 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | next
        · exact hw
        · exact small x next
      exact ih ws (mirror_add hw small a) (mirror_or b (mirror_bits hw)) (mirror_or c (mirror_mate hw))

private theorem swapped_set {wires : List Nat} (n : Nat) (small : ∀ w ∈ wires, w < 128) :
    rejectPrefix n wires = rejectPrefix n (wires.map rowSwap) := by
  rw [← startFast_eq n wires, ← startFast_eq n (wires.map rowSwap)]
  exact fast_mirror n small (mirror_binary small) (mirror_known small) (mirror_mates small)

private theorem map_augment {w : Nat} (small : w < 128) (wires : List Nat) :
    (augment w wires).map rowSwap = augment (rowSwap w) (wires.map rowSwap) := by
  by_cases zero : w = 0
  · simp [augment, zero, swap_zero]
  · simp [augment, zero, mapped_nonzero small zero]

private theorem augment_perm {a b : List Nat} (w : Nat) (p : a.Perm b) :
    (augment w a).Perm (augment w b) := by
  by_cases zero : w = 0
  · simpa [augment, zero] using p
  · simpa [augment, zero] using p.cons w

theorem row_symmetry {a b : Nat} (ha : a < 128) (hb : b < 128) :
    rejectPrefix 1 (augment b (augment a base)) =
      rejectPrefix 1 (augment (rowSwap b) (augment (rowSwap a) base)) := by
  have keep : ∀ w ∈ augment b (augment a base), w < 128 := by
    intro w hw
    by_cases az : a = 0 <;> by_cases bz : b = 0
    all_goals
      simp only [augment, az, bz, ite_true, ite_false, base, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      omega
  have flip := swapped_set 1 keep
  rw [map_augment hb, map_augment ha] at flip
  have bases : (base.map rowSwap).Perm base := by decide +kernel
  exact flip.trans (reject_for_perm (augment_perm (rowSwap b) (augment_perm (rowSwap a) bases)) 1)

end L127557.FreeCare

namespace L127557.FreeCare

private def prefixAfterPair (first second : Nat) : Bool :=
  rejectPrefix 1 (augment second (augment first base))

private theorem sharePair {first second : Nat} (saved : prefixAfterPair second first = true) :
    prefixAfterPair first second = true := (swapped_prefix first second).trans saved

private theorem shareRows {first second : Nat} (a : first < 128) (b : second < 128)
    (saved : prefixAfterPair (rowSwap first) (rowSwap second) = true) :
    prefixAfterPair first second = true := (row_symmetry a b).trans saved

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_0 :
    prefixAfterPair 0 0 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_1 :
    prefixAfterPair 0 1 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_2 :
    prefixAfterPair 0 2 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_4 :
    prefixAfterPair 0 4 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_6 :
    prefixAfterPair 0 6 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_16 :
    prefixAfterPair 0 16 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_17 :
    prefixAfterPair 0 17 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_24 :
    prefixAfterPair 0 24 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_25 :
    prefixAfterPair 0 25 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_32 :
    prefixAfterPair 0 32 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_34 :
    prefixAfterPair 0 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_38 :
    prefixAfterPair 0 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_88 :
    prefixAfterPair 0 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_98 :
    prefixAfterPair 0 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_110 :
    prefixAfterPair 0 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_2 :
    prefixAfterPair 1 2 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_4 :
    prefixAfterPair 1 4 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_6 :
    prefixAfterPair 1 6 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_16 :
    prefixAfterPair 1 16 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_17 :
    prefixAfterPair 1 17 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_24 :
    prefixAfterPair 1 24 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_25 :
    prefixAfterPair 1 25 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_32 :
    prefixAfterPair 1 32 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_34 :
    prefixAfterPair 1 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_38 :
    prefixAfterPair 1 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_88 :
    prefixAfterPair 1 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_98 :
    prefixAfterPair 1 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_103 :
    prefixAfterPair 1 103 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_110 :
    prefixAfterPair 1 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_4 :
    prefixAfterPair 2 4 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_6 :
    prefixAfterPair 2 6 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_8 :
    prefixAfterPair 2 8 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_16 :
    prefixAfterPair 2 16 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_17 :
    prefixAfterPair 2 17 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_24 :
    prefixAfterPair 2 24 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_25 :
    prefixAfterPair 2 25 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_32 :
    prefixAfterPair 2 32 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_34 :
    prefixAfterPair 2 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_38 :
    prefixAfterPair 2 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_64 :
    prefixAfterPair 2 64 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_72 :
    prefixAfterPair 2 72 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_88 :
    prefixAfterPair 2 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_91 :
    prefixAfterPair 2 91 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_96 :
    prefixAfterPair 2 96 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_98 :
    prefixAfterPair 2 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_100 :
    prefixAfterPair 2 100 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_104 :
    prefixAfterPair 2 104 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_110 :
    prefixAfterPair 2 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_121 :
    prefixAfterPair 2 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_122 :
    prefixAfterPair 2 122 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_123 :
    prefixAfterPair 2 123 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_126 :
    prefixAfterPair 2 126 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_2_127 :
    prefixAfterPair 2 127 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_6 :
    prefixAfterPair 4 6 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_8 :
    prefixAfterPair 4 8 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_16 :
    prefixAfterPair 4 16 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_17 :
    prefixAfterPair 4 17 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_24 :
    prefixAfterPair 4 24 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_25 :
    prefixAfterPair 4 25 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_32 :
    prefixAfterPair 4 32 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_34 :
    prefixAfterPair 4 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_38 :
    prefixAfterPair 4 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_72 :
    prefixAfterPair 4 72 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_88 :
    prefixAfterPair 4 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_93 :
    prefixAfterPair 4 93 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_96 :
    prefixAfterPair 4 96 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_98 :
    prefixAfterPair 4 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_104 :
    prefixAfterPair 4 104 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_110 :
    prefixAfterPair 4 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_121 :
    prefixAfterPair 4 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_122 :
    prefixAfterPair 4 122 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_123 :
    prefixAfterPair 4 123 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_124 :
    prefixAfterPair 4 124 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_126 :
    prefixAfterPair 4 126 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_127 :
    prefixAfterPair 4 127 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_16 :
    prefixAfterPair 6 16 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_17 :
    prefixAfterPair 6 17 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_24 :
    prefixAfterPair 6 24 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_25 :
    prefixAfterPair 6 25 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_32 :
    prefixAfterPair 6 32 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_34 :
    prefixAfterPair 6 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_38 :
    prefixAfterPair 6 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_72 :
    prefixAfterPair 6 72 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_88 :
    prefixAfterPair 6 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_95 :
    prefixAfterPair 6 95 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_96 :
    prefixAfterPair 6 96 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_98 :
    prefixAfterPair 6 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_104 :
    prefixAfterPair 6 104 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_110 :
    prefixAfterPair 6 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_121 :
    prefixAfterPair 6 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_122 :
    prefixAfterPair 6 122 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_123 :
    prefixAfterPair 6 123 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_126 :
    prefixAfterPair 6 126 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_127 :
    prefixAfterPair 6 127 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_17 :
    prefixAfterPair 16 17 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_24 :
    prefixAfterPair 16 24 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_25 :
    prefixAfterPair 16 25 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_32 :
    prefixAfterPair 16 32 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_34 :
    prefixAfterPair 16 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_38 :
    prefixAfterPair 16 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_88 :
    prefixAfterPair 16 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_96 :
    prefixAfterPair 16 96 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_98 :
    prefixAfterPair 16 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_104 :
    prefixAfterPair 16 104 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_110 :
    prefixAfterPair 16 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_118 :
    prefixAfterPair 16 118 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_121 :
    prefixAfterPair 16 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_122 :
    prefixAfterPair 16 122 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_123 :
    prefixAfterPair 16 123 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_126 :
    prefixAfterPair 16 126 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_127 :
    prefixAfterPair 16 127 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_24 :
    prefixAfterPair 17 24 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_25 :
    prefixAfterPair 17 25 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_32 :
    prefixAfterPair 17 32 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_34 :
    prefixAfterPair 17 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_38 :
    prefixAfterPair 17 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_88 :
    prefixAfterPair 17 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_96 :
    prefixAfterPair 17 96 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_98 :
    prefixAfterPair 17 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_104 :
    prefixAfterPair 17 104 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_110 :
    prefixAfterPair 17 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_119 :
    prefixAfterPair 17 119 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_121 :
    prefixAfterPair 17 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_122 :
    prefixAfterPair 17 122 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_123 :
    prefixAfterPair 17 123 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_17_126 :
    prefixAfterPair 17 126 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_25 :
    prefixAfterPair 24 25 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_32 :
    prefixAfterPair 24 32 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_34 :
    prefixAfterPair 24 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_38 :
    prefixAfterPair 24 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_88 :
    prefixAfterPair 24 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_96 :
    prefixAfterPair 24 96 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_98 :
    prefixAfterPair 24 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_104 :
    prefixAfterPair 24 104 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_110 :
    prefixAfterPair 24 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_121 :
    prefixAfterPair 24 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_122 :
    prefixAfterPair 24 122 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_123 :
    prefixAfterPair 24 123 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_32 :
    prefixAfterPair 25 32 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_34 :
    prefixAfterPair 25 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_38 :
    prefixAfterPair 25 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_88 :
    prefixAfterPair 25 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_96 :
    prefixAfterPair 25 96 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_98 :
    prefixAfterPair 25 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_104 :
    prefixAfterPair 25 104 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_110 :
    prefixAfterPair 25 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_121 :
    prefixAfterPair 25 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_25_122 :
    prefixAfterPair 25 122 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_32_34 :
    prefixAfterPair 32 34 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_32_38 :
    prefixAfterPair 32 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_32_70 :
    prefixAfterPair 32 70 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_32_88 :
    prefixAfterPair 32 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_32_98 :
    prefixAfterPair 32 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_32_110 :
    prefixAfterPair 32 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_34_38 :
    prefixAfterPair 34 38 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_34_88 :
    prefixAfterPair 34 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_34_96 :
    prefixAfterPair 34 96 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_34_98 :
    prefixAfterPair 34 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_34_104 :
    prefixAfterPair 34 104 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_34_110 :
    prefixAfterPair 34 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_34_121 :
    prefixAfterPair 34 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_38_88 :
    prefixAfterPair 38 88 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_38_98 :
    prefixAfterPair 38 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_38_104 :
    prefixAfterPair 38 104 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_38_110 :
    prefixAfterPair 38 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_38_121 :
    prefixAfterPair 38 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_88_98 :
    prefixAfterPair 88 98 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_88_110 :
    prefixAfterPair 88 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_88_121 :
    prefixAfterPair 88 121 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_10 :
    prefixAfterPair 96 10 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_98_110 :
    prefixAfterPair 98 110 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_123_3 :
    prefixAfterPair 123 3 = true := verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_127_7 :
    prefixAfterPair 127 7 = true := verifyFast (by decide +kernel)

theorem c_0_8 :
    prefixAfterPair 0 8 = true :=
  shareRows (by decide) (by decide) c_0_4

theorem c_0_64 :
    prefixAfterPair 0 64 = true :=
  shareRows (by decide) (by decide) c_0_2

theorem c_0_72 :
    prefixAfterPair 0 72 = true :=
  shareRows (by decide) (by decide) c_0_6

theorem c_0_96 :
    prefixAfterPair 0 96 = true :=
  shareRows (by decide) (by decide) c_0_34

theorem c_0_104 :
    prefixAfterPair 0 104 = true :=
  shareRows (by decide) (by decide) c_0_38

theorem c_0_121 :
    prefixAfterPair 0 121 = true :=
  shareRows (by decide) (by decide) c_0_88

theorem c_0_122 :
    prefixAfterPair 0 122 = true :=
  shareRows (by decide) (by decide) c_0_25

theorem c_0_123 :
    prefixAfterPair 0 123 = true :=
  shareRows (by decide) (by decide) c_0_24

theorem c_0_126 :
    prefixAfterPair 0 126 = true :=
  shareRows (by decide) (by decide) c_0_17

theorem c_0_127 :
    prefixAfterPair 0 127 = true :=
  shareRows (by decide) (by decide) c_0_16

theorem c_1_8 :
    prefixAfterPair 1 8 = true :=
  shareRows (by decide) (by decide) c_1_4

theorem c_1_64 :
    prefixAfterPair 1 64 = true :=
  shareRows (by decide) (by decide) c_1_2

theorem c_1_72 :
    prefixAfterPair 1 72 = true :=
  shareRows (by decide) (by decide) c_1_6

theorem c_1_96 :
    prefixAfterPair 1 96 = true :=
  shareRows (by decide) (by decide) c_1_34

theorem c_1_104 :
    prefixAfterPair 1 104 = true :=
  shareRows (by decide) (by decide) c_1_38

theorem c_1_107 :
    prefixAfterPair 1 107 = true :=
  shareRows (by decide) (by decide) c_1_103

theorem c_1_121 :
    prefixAfterPair 1 121 = true :=
  shareRows (by decide) (by decide) c_1_88

theorem c_1_122 :
    prefixAfterPair 1 122 = true :=
  shareRows (by decide) (by decide) c_1_25

theorem c_1_123 :
    prefixAfterPair 1 123 = true :=
  shareRows (by decide) (by decide) c_1_24

theorem c_1_126 :
    prefixAfterPair 1 126 = true :=
  shareRows (by decide) (by decide) c_1_17

theorem c_1_127 :
    prefixAfterPair 1 127 = true :=
  shareRows (by decide) (by decide) c_1_16

theorem c_4_64 :
    prefixAfterPair 4 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_8)

theorem c_6_8 :
    prefixAfterPair 6 8 = true :=
  shareRows (by decide) (by decide) (sharePair c_4_72)

theorem c_6_64 :
    prefixAfterPair 6 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_72)

theorem c_8_16 :
    prefixAfterPair 8 16 = true :=
  shareRows (by decide) (by decide) c_4_127

theorem c_8_17 :
    prefixAfterPair 8 17 = true :=
  shareRows (by decide) (by decide) c_4_126

theorem c_8_24 :
    prefixAfterPair 8 24 = true :=
  shareRows (by decide) (by decide) c_4_123

theorem c_8_25 :
    prefixAfterPair 8 25 = true :=
  shareRows (by decide) (by decide) c_4_122

theorem c_8_32 :
    prefixAfterPair 8 32 = true :=
  shareRows (by decide) (by decide) c_4_32

theorem c_8_34 :
    prefixAfterPair 8 34 = true :=
  shareRows (by decide) (by decide) c_4_96

theorem c_8_38 :
    prefixAfterPair 8 38 = true :=
  shareRows (by decide) (by decide) c_4_104

theorem c_8_64 :
    prefixAfterPair 8 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_4)

theorem c_8_72 :
    prefixAfterPair 8 72 = true :=
  shareRows (by decide) (by decide) c_4_6

theorem c_8_81 :
    prefixAfterPair 8 81 = true :=
  shareRows (by decide) (by decide) c_4_124

theorem c_8_88 :
    prefixAfterPair 8 88 = true :=
  shareRows (by decide) (by decide) c_4_121

theorem c_8_96 :
    prefixAfterPair 8 96 = true :=
  shareRows (by decide) (by decide) c_4_34

theorem c_8_98 :
    prefixAfterPair 8 98 = true :=
  shareRows (by decide) (by decide) c_4_98

theorem c_8_104 :
    prefixAfterPair 8 104 = true :=
  shareRows (by decide) (by decide) c_4_38

theorem c_8_110 :
    prefixAfterPair 8 110 = true :=
  shareRows (by decide) (by decide) c_4_110

theorem c_8_112 :
    prefixAfterPair 8 112 = true :=
  shareRows (by decide) (by decide) c_4_93

theorem c_8_121 :
    prefixAfterPair 8 121 = true :=
  shareRows (by decide) (by decide) c_4_88

theorem c_8_122 :
    prefixAfterPair 8 122 = true :=
  shareRows (by decide) (by decide) c_4_25

theorem c_8_123 :
    prefixAfterPair 8 123 = true :=
  shareRows (by decide) (by decide) c_4_24

theorem c_8_126 :
    prefixAfterPair 8 126 = true :=
  shareRows (by decide) (by decide) c_4_17

theorem c_8_127 :
    prefixAfterPair 8 127 = true :=
  shareRows (by decide) (by decide) c_4_16

theorem c_16_64 :
    prefixAfterPair 16 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_127)

theorem c_16_72 :
    prefixAfterPair 16 72 = true :=
  shareRows (by decide) (by decide) (sharePair c_6_127)

theorem c_16_73 :
    prefixAfterPair 16 73 = true :=
  shareRows (by decide) (by decide) c_127_7

theorem c_17_64 :
    prefixAfterPair 17 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_126)

theorem c_17_72 :
    prefixAfterPair 17 72 = true :=
  shareRows (by decide) (by decide) (sharePair c_6_126)

theorem c_17_127 :
    prefixAfterPair 17 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_126)

theorem c_24_64 :
    prefixAfterPair 24 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_123)

theorem c_24_65 :
    prefixAfterPair 24 65 = true :=
  shareRows (by decide) (by decide) c_123_3

theorem c_24_72 :
    prefixAfterPair 24 72 = true :=
  shareRows (by decide) (by decide) (sharePair c_6_123)

theorem c_24_126 :
    prefixAfterPair 24 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_123)

theorem c_24_127 :
    prefixAfterPair 24 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_123)

theorem c_25_64 :
    prefixAfterPair 25 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_122)

theorem c_25_72 :
    prefixAfterPair 25 72 = true :=
  shareRows (by decide) (by decide) (sharePair c_6_122)

theorem c_25_123 :
    prefixAfterPair 25 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_122)

theorem c_25_126 :
    prefixAfterPair 25 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_122)

theorem c_25_127 :
    prefixAfterPair 25 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_122)

theorem c_32_64 :
    prefixAfterPair 32 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_32)

theorem c_32_72 :
    prefixAfterPair 32 72 = true :=
  shareRows (by decide) (by decide) (sharePair c_6_32)

theorem c_32_74 :
    prefixAfterPair 32 74 = true :=
  shareRows (by decide) (by decide) c_32_70

theorem c_32_96 :
    prefixAfterPair 32 96 = true :=
  shareRows (by decide) (by decide) c_32_34

theorem c_32_104 :
    prefixAfterPair 32 104 = true :=
  shareRows (by decide) (by decide) c_32_38

theorem c_32_121 :
    prefixAfterPair 32 121 = true :=
  shareRows (by decide) (by decide) c_32_88

theorem c_32_122 :
    prefixAfterPair 32 122 = true :=
  shareRows (by decide) (by decide) (sharePair c_25_32)

theorem c_32_123 :
    prefixAfterPair 32 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_32)

theorem c_32_126 :
    prefixAfterPair 32 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_32)

theorem c_32_127 :
    prefixAfterPair 32 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_32)

theorem c_34_64 :
    prefixAfterPair 34 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_96)

theorem c_34_68 :
    prefixAfterPair 34 68 = true :=
  shareRows (by decide) (by decide) c_96_10

theorem c_34_72 :
    prefixAfterPair 34 72 = true :=
  shareRows (by decide) (by decide) (sharePair c_6_96)

theorem c_34_122 :
    prefixAfterPair 34 122 = true :=
  shareRows (by decide) (by decide) (sharePair c_25_96)

theorem c_34_123 :
    prefixAfterPair 34 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_96)

theorem c_34_126 :
    prefixAfterPair 34 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_96)

theorem c_34_127 :
    prefixAfterPair 34 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_96)

theorem c_38_64 :
    prefixAfterPair 38 64 = true :=
  shareRows (by decide) (by decide) (sharePair c_2_104)

theorem c_38_72 :
    prefixAfterPair 38 72 = true :=
  shareRows (by decide) (by decide) (sharePair c_6_104)

theorem c_38_96 :
    prefixAfterPair 38 96 = true :=
  shareRows (by decide) (by decide) (sharePair c_34_104)

theorem c_38_122 :
    prefixAfterPair 38 122 = true :=
  shareRows (by decide) (by decide) (sharePair c_25_104)

theorem c_38_123 :
    prefixAfterPair 38 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_104)

theorem c_38_126 :
    prefixAfterPair 38 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_104)

theorem c_38_127 :
    prefixAfterPair 38 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_104)

theorem c_64_42 :
    prefixAfterPair 64 42 = true :=
  shareRows (by decide) (by decide) c_2_100

theorem c_64_56 :
    prefixAfterPair 64 56 = true :=
  shareRows (by decide) (by decide) c_2_91

theorem c_64_72 :
    prefixAfterPair 64 72 = true :=
  shareRows (by decide) (by decide) c_2_6

theorem c_64_88 :
    prefixAfterPair 64 88 = true :=
  shareRows (by decide) (by decide) c_2_121

theorem c_64_96 :
    prefixAfterPair 64 96 = true :=
  shareRows (by decide) (by decide) c_2_34

theorem c_64_98 :
    prefixAfterPair 64 98 = true :=
  shareRows (by decide) (by decide) c_2_98

theorem c_64_104 :
    prefixAfterPair 64 104 = true :=
  shareRows (by decide) (by decide) c_2_38

theorem c_64_110 :
    prefixAfterPair 64 110 = true :=
  shareRows (by decide) (by decide) c_2_110

theorem c_64_121 :
    prefixAfterPair 64 121 = true :=
  shareRows (by decide) (by decide) c_2_88

theorem c_64_122 :
    prefixAfterPair 64 122 = true :=
  shareRows (by decide) (by decide) c_2_25

theorem c_64_123 :
    prefixAfterPair 64 123 = true :=
  shareRows (by decide) (by decide) c_2_24

theorem c_64_126 :
    prefixAfterPair 64 126 = true :=
  shareRows (by decide) (by decide) c_2_17

theorem c_64_127 :
    prefixAfterPair 64 127 = true :=
  shareRows (by decide) (by decide) c_2_16

theorem c_72_48 :
    prefixAfterPair 72 48 = true :=
  shareRows (by decide) (by decide) c_6_95

theorem c_72_88 :
    prefixAfterPair 72 88 = true :=
  shareRows (by decide) (by decide) c_6_121

theorem c_72_96 :
    prefixAfterPair 72 96 = true :=
  shareRows (by decide) (by decide) c_6_34

theorem c_72_98 :
    prefixAfterPair 72 98 = true :=
  shareRows (by decide) (by decide) c_6_98

theorem c_72_104 :
    prefixAfterPair 72 104 = true :=
  shareRows (by decide) (by decide) c_6_38

theorem c_72_110 :
    prefixAfterPair 72 110 = true :=
  shareRows (by decide) (by decide) c_6_110

theorem c_72_121 :
    prefixAfterPair 72 121 = true :=
  shareRows (by decide) (by decide) c_6_88

theorem c_72_122 :
    prefixAfterPair 72 122 = true :=
  shareRows (by decide) (by decide) c_6_25

theorem c_72_123 :
    prefixAfterPair 72 123 = true :=
  shareRows (by decide) (by decide) c_6_24

theorem c_72_126 :
    prefixAfterPair 72 126 = true :=
  shareRows (by decide) (by decide) c_6_17

theorem c_72_127 :
    prefixAfterPair 72 127 = true :=
  shareRows (by decide) (by decide) c_6_16

theorem c_88_96 :
    prefixAfterPair 88 96 = true :=
  shareRows (by decide) (by decide) (sharePair c_34_121)

theorem c_88_104 :
    prefixAfterPair 88 104 = true :=
  shareRows (by decide) (by decide) (sharePair c_38_121)

theorem c_88_122 :
    prefixAfterPair 88 122 = true :=
  shareRows (by decide) (by decide) (sharePair c_25_121)

theorem c_88_123 :
    prefixAfterPair 88 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_121)

theorem c_88_126 :
    prefixAfterPair 88 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_121)

theorem c_88_127 :
    prefixAfterPair 88 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_121)

theorem c_96_98 :
    prefixAfterPair 96 98 = true :=
  shareRows (by decide) (by decide) c_34_98

theorem c_96_104 :
    prefixAfterPair 96 104 = true :=
  shareRows (by decide) (by decide) c_34_38

theorem c_96_110 :
    prefixAfterPair 96 110 = true :=
  shareRows (by decide) (by decide) c_34_110

theorem c_96_121 :
    prefixAfterPair 96 121 = true :=
  shareRows (by decide) (by decide) c_34_88

theorem c_96_122 :
    prefixAfterPair 96 122 = true :=
  shareRows (by decide) (by decide) (sharePair c_25_34)

theorem c_96_123 :
    prefixAfterPair 96 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_34)

theorem c_96_126 :
    prefixAfterPair 96 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_34)

theorem c_96_127 :
    prefixAfterPair 96 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_34)

theorem c_98_104 :
    prefixAfterPair 98 104 = true :=
  shareRows (by decide) (by decide) (sharePair c_38_98)

theorem c_98_121 :
    prefixAfterPair 98 121 = true :=
  shareRows (by decide) (by decide) (sharePair c_88_98)

theorem c_98_122 :
    prefixAfterPair 98 122 = true :=
  shareRows (by decide) (by decide) (sharePair c_25_98)

theorem c_98_123 :
    prefixAfterPair 98 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_98)

theorem c_98_126 :
    prefixAfterPair 98 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_98)

theorem c_98_127 :
    prefixAfterPair 98 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_98)

theorem c_104_110 :
    prefixAfterPair 104 110 = true :=
  shareRows (by decide) (by decide) c_38_110

theorem c_104_121 :
    prefixAfterPair 104 121 = true :=
  shareRows (by decide) (by decide) c_38_88

theorem c_104_122 :
    prefixAfterPair 104 122 = true :=
  shareRows (by decide) (by decide) (sharePair c_25_38)

theorem c_104_123 :
    prefixAfterPair 104 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_38)

theorem c_104_126 :
    prefixAfterPair 104 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_38)

theorem c_104_127 :
    prefixAfterPair 104 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_38)

theorem c_110_121 :
    prefixAfterPair 110 121 = true :=
  shareRows (by decide) (by decide) (sharePair c_88_110)

theorem c_110_122 :
    prefixAfterPair 110 122 = true :=
  shareRows (by decide) (by decide) (sharePair c_25_110)

theorem c_110_123 :
    prefixAfterPair 110 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_110)

theorem c_110_126 :
    prefixAfterPair 110 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_110)

theorem c_110_127 :
    prefixAfterPair 110 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_110)

theorem c_121_122 :
    prefixAfterPair 121 122 = true :=
  shareRows (by decide) (by decide) (sharePair c_25_88)

theorem c_121_123 :
    prefixAfterPair 121 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_88)

theorem c_121_126 :
    prefixAfterPair 121 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_88)

theorem c_121_127 :
    prefixAfterPair 121 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_88)

theorem c_122_123 :
    prefixAfterPair 122 123 = true :=
  shareRows (by decide) (by decide) (sharePair c_24_25)

theorem c_122_126 :
    prefixAfterPair 122 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_25)

theorem c_122_127 :
    prefixAfterPair 122 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_25)

theorem c_123_126 :
    prefixAfterPair 123 126 = true :=
  shareRows (by decide) (by decide) (sharePair c_17_24)

theorem c_123_127 :
    prefixAfterPair 123 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_24)

theorem c_126_20 :
    prefixAfterPair 126 20 = true :=
  shareRows (by decide) (by decide) c_17_119

theorem c_126_127 :
    prefixAfterPair 126 127 = true :=
  shareRows (by decide) (by decide) (sharePair c_16_17)

theorem c_127_21 :
    prefixAfterPair 127 21 = true :=
  shareRows (by decide) (by decide) c_16_118

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_0 :
    prefixNext (augment 0 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_0 : rejectPrefix 2 (augment 0 base) = true := by
  change (prefixNext (augment 0 base)).all
    (fun w ↦ prefixAfterPair 0 w) = true
  rw [pref_0]
  simp only [List.all_cons, List.all_nil,
    c_0_0, c_0_1, c_0_2, c_0_4, c_0_6, c_0_8,
    c_0_16, c_0_17, c_0_24, c_0_25, c_0_32, c_0_34,
    c_0_38, c_0_64, c_0_72, c_0_88, c_0_96, c_0_98,
    c_0_104, c_0_110, c_0_121, c_0_122, c_0_123, c_0_126,
    c_0_127, Bool.and_self]

theorem c_1_0 :
    prefixAfterPair 1 0 = true := sharePair c_0_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_1 :
    prefixNext (augment 1 base) = [0, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 103, 104, 107, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_1 : rejectPrefix 2 (augment 1 base) = true := by
  change (prefixNext (augment 1 base)).all
    (fun w ↦ prefixAfterPair 1 w) = true
  rw [pref_1]
  simp only [List.all_cons, List.all_nil,
    c_1_0, c_1_2, c_1_4, c_1_6, c_1_8, c_1_16,
    c_1_17, c_1_24, c_1_25, c_1_32, c_1_34, c_1_38,
    c_1_64, c_1_72, c_1_88, c_1_96, c_1_98, c_1_103,
    c_1_104, c_1_107, c_1_110, c_1_121, c_1_122, c_1_123,
    c_1_126, c_1_127, Bool.and_self]

theorem c_2_0 :
    prefixAfterPair 2 0 = true := sharePair c_0_2

theorem c_2_1 :
    prefixAfterPair 2 1 = true := sharePair c_1_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_2 :
    prefixNext (augment 2 base) = [0, 1, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 91, 96, 98, 100, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_2 : rejectPrefix 2 (augment 2 base) = true := by
  change (prefixNext (augment 2 base)).all
    (fun w ↦ prefixAfterPair 2 w) = true
  rw [pref_2]
  simp only [List.all_cons, List.all_nil,
    c_2_0, c_2_1, c_2_4, c_2_6, c_2_8, c_2_16,
    c_2_17, c_2_24, c_2_25, c_2_32, c_2_34, c_2_38,
    c_2_64, c_2_72, c_2_88, c_2_91, c_2_96, c_2_98,
    c_2_100, c_2_104, c_2_110, c_2_121, c_2_122, c_2_123,
    c_2_126, c_2_127, Bool.and_self]

theorem c_4_0 :
    prefixAfterPair 4 0 = true := sharePair c_0_4

theorem c_4_1 :
    prefixAfterPair 4 1 = true := sharePair c_1_4

theorem c_4_2 :
    prefixAfterPair 4 2 = true := sharePair c_2_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_4 :
    prefixNext (augment 4 base) = [0, 1, 2, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 93, 96, 98, 104, 110, 121, 122, 123, 124, 126, 127] := by
  decide +kernel

theorem all_4 : rejectPrefix 2 (augment 4 base) = true := by
  change (prefixNext (augment 4 base)).all
    (fun w ↦ prefixAfterPair 4 w) = true
  rw [pref_4]
  simp only [List.all_cons, List.all_nil,
    c_4_0, c_4_1, c_4_2, c_4_6, c_4_8, c_4_16,
    c_4_17, c_4_24, c_4_25, c_4_32, c_4_34, c_4_38,
    c_4_64, c_4_72, c_4_88, c_4_93, c_4_96, c_4_98,
    c_4_104, c_4_110, c_4_121, c_4_122, c_4_123, c_4_124,
    c_4_126, c_4_127, Bool.and_self]

theorem c_6_0 :
    prefixAfterPair 6 0 = true := sharePair c_0_6

theorem c_6_1 :
    prefixAfterPair 6 1 = true := sharePair c_1_6

theorem c_6_2 :
    prefixAfterPair 6 2 = true := sharePair c_2_6

theorem c_6_4 :
    prefixAfterPair 6 4 = true := sharePair c_4_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_6 :
    prefixNext (augment 6 base) = [0, 1, 2, 4, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 95, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_6 : rejectPrefix 2 (augment 6 base) = true := by
  change (prefixNext (augment 6 base)).all
    (fun w ↦ prefixAfterPair 6 w) = true
  rw [pref_6]
  simp only [List.all_cons, List.all_nil,
    c_6_0, c_6_1, c_6_2, c_6_4, c_6_8, c_6_16,
    c_6_17, c_6_24, c_6_25, c_6_32, c_6_34, c_6_38,
    c_6_64, c_6_72, c_6_88, c_6_95, c_6_96, c_6_98,
    c_6_104, c_6_110, c_6_121, c_6_122, c_6_123, c_6_126,
    c_6_127, Bool.and_self]

theorem c_8_0 :
    prefixAfterPair 8 0 = true := sharePair c_0_8

theorem c_8_1 :
    prefixAfterPair 8 1 = true := sharePair c_1_8

theorem c_8_2 :
    prefixAfterPair 8 2 = true := sharePair c_2_8

theorem c_8_4 :
    prefixAfterPair 8 4 = true := sharePair c_4_8

theorem c_8_6 :
    prefixAfterPair 8 6 = true := sharePair c_6_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_8 :
    prefixNext (augment 8 base) = [0, 1, 2, 4, 6, 16, 17, 24, 25, 32, 34, 38, 64, 72, 81, 88, 96, 98, 104, 110, 112, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_8 : rejectPrefix 2 (augment 8 base) = true := by
  change (prefixNext (augment 8 base)).all
    (fun w ↦ prefixAfterPair 8 w) = true
  rw [pref_8]
  simp only [List.all_cons, List.all_nil,
    c_8_0, c_8_1, c_8_2, c_8_4, c_8_6, c_8_16,
    c_8_17, c_8_24, c_8_25, c_8_32, c_8_34, c_8_38,
    c_8_64, c_8_72, c_8_81, c_8_88, c_8_96, c_8_98,
    c_8_104, c_8_110, c_8_112, c_8_121, c_8_122, c_8_123,
    c_8_126, c_8_127, Bool.and_self]

theorem c_16_0 :
    prefixAfterPair 16 0 = true := sharePair c_0_16

theorem c_16_1 :
    prefixAfterPair 16 1 = true := sharePair c_1_16

theorem c_16_2 :
    prefixAfterPair 16 2 = true := sharePair c_2_16

theorem c_16_4 :
    prefixAfterPair 16 4 = true := sharePair c_4_16

theorem c_16_6 :
    prefixAfterPair 16 6 = true := sharePair c_6_16

theorem c_16_8 :
    prefixAfterPair 16 8 = true := sharePair c_8_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_16 :
    prefixNext (augment 16 base) = [0, 1, 2, 4, 6, 8, 17, 24, 25, 32, 34, 38, 64, 72, 73, 88, 96, 98, 104, 110, 118, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_16 : rejectPrefix 2 (augment 16 base) = true := by
  change (prefixNext (augment 16 base)).all
    (fun w ↦ prefixAfterPair 16 w) = true
  rw [pref_16]
  simp only [List.all_cons, List.all_nil,
    c_16_0, c_16_1, c_16_2, c_16_4, c_16_6, c_16_8,
    c_16_17, c_16_24, c_16_25, c_16_32, c_16_34, c_16_38,
    c_16_64, c_16_72, c_16_73, c_16_88, c_16_96, c_16_98,
    c_16_104, c_16_110, c_16_118, c_16_121, c_16_122, c_16_123,
    c_16_126, c_16_127, Bool.and_self]

theorem c_17_0 :
    prefixAfterPair 17 0 = true := sharePair c_0_17

theorem c_17_1 :
    prefixAfterPair 17 1 = true := sharePair c_1_17

theorem c_17_2 :
    prefixAfterPair 17 2 = true := sharePair c_2_17

theorem c_17_4 :
    prefixAfterPair 17 4 = true := sharePair c_4_17

theorem c_17_6 :
    prefixAfterPair 17 6 = true := sharePair c_6_17

theorem c_17_8 :
    prefixAfterPair 17 8 = true := sharePair c_8_17

theorem c_17_16 :
    prefixAfterPair 17 16 = true := sharePair c_16_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_17 :
    prefixNext (augment 17 base) = [0, 1, 2, 4, 6, 8, 16, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 104, 110, 119, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_17 : rejectPrefix 2 (augment 17 base) = true := by
  change (prefixNext (augment 17 base)).all
    (fun w ↦ prefixAfterPair 17 w) = true
  rw [pref_17]
  simp only [List.all_cons, List.all_nil,
    c_17_0, c_17_1, c_17_2, c_17_4, c_17_6, c_17_8,
    c_17_16, c_17_24, c_17_25, c_17_32, c_17_34, c_17_38,
    c_17_64, c_17_72, c_17_88, c_17_96, c_17_98, c_17_104,
    c_17_110, c_17_119, c_17_121, c_17_122, c_17_123, c_17_126,
    c_17_127, Bool.and_self]

theorem c_24_0 :
    prefixAfterPair 24 0 = true := sharePair c_0_24

theorem c_24_1 :
    prefixAfterPair 24 1 = true := sharePair c_1_24

theorem c_24_2 :
    prefixAfterPair 24 2 = true := sharePair c_2_24

theorem c_24_4 :
    prefixAfterPair 24 4 = true := sharePair c_4_24

theorem c_24_6 :
    prefixAfterPair 24 6 = true := sharePair c_6_24

theorem c_24_8 :
    prefixAfterPair 24 8 = true := sharePair c_8_24

theorem c_24_16 :
    prefixAfterPair 24 16 = true := sharePair c_16_24

theorem c_24_17 :
    prefixAfterPair 24 17 = true := sharePair c_17_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_24 :
    prefixNext (augment 24 base) = [0, 1, 2, 4, 6, 8, 16, 17, 25, 32, 34, 38, 64, 65, 72, 88, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_24 : rejectPrefix 2 (augment 24 base) = true := by
  change (prefixNext (augment 24 base)).all
    (fun w ↦ prefixAfterPair 24 w) = true
  rw [pref_24]
  simp only [List.all_cons, List.all_nil,
    c_24_0, c_24_1, c_24_2, c_24_4, c_24_6, c_24_8,
    c_24_16, c_24_17, c_24_25, c_24_32, c_24_34, c_24_38,
    c_24_64, c_24_65, c_24_72, c_24_88, c_24_96, c_24_98,
    c_24_104, c_24_110, c_24_121, c_24_122, c_24_123, c_24_126,
    c_24_127, Bool.and_self]

theorem c_25_0 :
    prefixAfterPair 25 0 = true := sharePair c_0_25

theorem c_25_1 :
    prefixAfterPair 25 1 = true := sharePair c_1_25

theorem c_25_2 :
    prefixAfterPair 25 2 = true := sharePair c_2_25

theorem c_25_4 :
    prefixAfterPair 25 4 = true := sharePair c_4_25

theorem c_25_6 :
    prefixAfterPair 25 6 = true := sharePair c_6_25

theorem c_25_8 :
    prefixAfterPair 25 8 = true := sharePair c_8_25

theorem c_25_16 :
    prefixAfterPair 25 16 = true := sharePair c_16_25

theorem c_25_17 :
    prefixAfterPair 25 17 = true := sharePair c_17_25

theorem c_25_24 :
    prefixAfterPair 25 24 = true := sharePair c_24_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_25 :
    prefixNext (augment 25 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 32, 34, 38, 64, 72, 88, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_25 : rejectPrefix 2 (augment 25 base) = true := by
  change (prefixNext (augment 25 base)).all
    (fun w ↦ prefixAfterPair 25 w) = true
  rw [pref_25]
  simp only [List.all_cons, List.all_nil,
    c_25_0, c_25_1, c_25_2, c_25_4, c_25_6, c_25_8,
    c_25_16, c_25_17, c_25_24, c_25_32, c_25_34, c_25_38,
    c_25_64, c_25_72, c_25_88, c_25_96, c_25_98, c_25_104,
    c_25_110, c_25_121, c_25_122, c_25_123, c_25_126, c_25_127, Bool.and_self]

theorem c_32_0 :
    prefixAfterPair 32 0 = true := sharePair c_0_32

theorem c_32_1 :
    prefixAfterPair 32 1 = true := sharePair c_1_32

theorem c_32_2 :
    prefixAfterPair 32 2 = true := sharePair c_2_32

theorem c_32_4 :
    prefixAfterPair 32 4 = true := sharePair c_4_32

theorem c_32_6 :
    prefixAfterPair 32 6 = true := sharePair c_6_32

theorem c_32_8 :
    prefixAfterPair 32 8 = true := sharePair c_8_32

theorem c_32_16 :
    prefixAfterPair 32 16 = true := sharePair c_16_32

theorem c_32_17 :
    prefixAfterPair 32 17 = true := sharePair c_17_32

theorem c_32_24 :
    prefixAfterPair 32 24 = true := sharePair c_24_32

theorem c_32_25 :
    prefixAfterPair 32 25 = true := sharePair c_25_32

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_32 :
    prefixNext (augment 32 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 34, 38, 64, 70, 72, 74, 88, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_32 : rejectPrefix 2 (augment 32 base) = true := by
  change (prefixNext (augment 32 base)).all
    (fun w ↦ prefixAfterPair 32 w) = true
  rw [pref_32]
  simp only [List.all_cons, List.all_nil,
    c_32_0, c_32_1, c_32_2, c_32_4, c_32_6, c_32_8,
    c_32_16, c_32_17, c_32_24, c_32_25, c_32_34, c_32_38,
    c_32_64, c_32_70, c_32_72, c_32_74, c_32_88, c_32_96,
    c_32_98, c_32_104, c_32_110, c_32_121, c_32_122, c_32_123,
    c_32_126, c_32_127, Bool.and_self]

theorem c_34_0 :
    prefixAfterPair 34 0 = true := sharePair c_0_34

theorem c_34_1 :
    prefixAfterPair 34 1 = true := sharePair c_1_34

theorem c_34_2 :
    prefixAfterPair 34 2 = true := sharePair c_2_34

theorem c_34_4 :
    prefixAfterPair 34 4 = true := sharePair c_4_34

theorem c_34_6 :
    prefixAfterPair 34 6 = true := sharePair c_6_34

theorem c_34_8 :
    prefixAfterPair 34 8 = true := sharePair c_8_34

theorem c_34_16 :
    prefixAfterPair 34 16 = true := sharePair c_16_34

theorem c_34_17 :
    prefixAfterPair 34 17 = true := sharePair c_17_34

theorem c_34_24 :
    prefixAfterPair 34 24 = true := sharePair c_24_34

theorem c_34_25 :
    prefixAfterPair 34 25 = true := sharePair c_25_34

theorem c_34_32 :
    prefixAfterPair 34 32 = true := sharePair c_32_34

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_34 :
    prefixNext (augment 34 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 38, 64, 68, 72, 88, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_34 : rejectPrefix 2 (augment 34 base) = true := by
  change (prefixNext (augment 34 base)).all
    (fun w ↦ prefixAfterPair 34 w) = true
  rw [pref_34]
  simp only [List.all_cons, List.all_nil,
    c_34_0, c_34_1, c_34_2, c_34_4, c_34_6, c_34_8,
    c_34_16, c_34_17, c_34_24, c_34_25, c_34_32, c_34_38,
    c_34_64, c_34_68, c_34_72, c_34_88, c_34_96, c_34_98,
    c_34_104, c_34_110, c_34_121, c_34_122, c_34_123, c_34_126,
    c_34_127, Bool.and_self]

theorem c_38_0 :
    prefixAfterPair 38 0 = true := sharePair c_0_38

theorem c_38_1 :
    prefixAfterPair 38 1 = true := sharePair c_1_38

theorem c_38_2 :
    prefixAfterPair 38 2 = true := sharePair c_2_38

theorem c_38_4 :
    prefixAfterPair 38 4 = true := sharePair c_4_38

theorem c_38_6 :
    prefixAfterPair 38 6 = true := sharePair c_6_38

theorem c_38_8 :
    prefixAfterPair 38 8 = true := sharePair c_8_38

theorem c_38_16 :
    prefixAfterPair 38 16 = true := sharePair c_16_38

theorem c_38_17 :
    prefixAfterPair 38 17 = true := sharePair c_17_38

theorem c_38_24 :
    prefixAfterPair 38 24 = true := sharePair c_24_38

theorem c_38_25 :
    prefixAfterPair 38 25 = true := sharePair c_25_38

theorem c_38_32 :
    prefixAfterPair 38 32 = true := sharePair c_32_38

theorem c_38_34 :
    prefixAfterPair 38 34 = true := sharePair c_34_38

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_38 :
    prefixNext (augment 38 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 64, 72, 88, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_38 : rejectPrefix 2 (augment 38 base) = true := by
  change (prefixNext (augment 38 base)).all
    (fun w ↦ prefixAfterPair 38 w) = true
  rw [pref_38]
  simp only [List.all_cons, List.all_nil,
    c_38_0, c_38_1, c_38_2, c_38_4, c_38_6, c_38_8,
    c_38_16, c_38_17, c_38_24, c_38_25, c_38_32, c_38_34,
    c_38_64, c_38_72, c_38_88, c_38_96, c_38_98, c_38_104,
    c_38_110, c_38_121, c_38_122, c_38_123, c_38_126, c_38_127, Bool.and_self]

theorem c_64_0 :
    prefixAfterPair 64 0 = true := sharePair c_0_64

theorem c_64_1 :
    prefixAfterPair 64 1 = true := sharePair c_1_64

theorem c_64_2 :
    prefixAfterPair 64 2 = true := sharePair c_2_64

theorem c_64_4 :
    prefixAfterPair 64 4 = true := sharePair c_4_64

theorem c_64_6 :
    prefixAfterPair 64 6 = true := sharePair c_6_64

theorem c_64_8 :
    prefixAfterPair 64 8 = true := sharePair c_8_64

theorem c_64_16 :
    prefixAfterPair 64 16 = true := sharePair c_16_64

theorem c_64_17 :
    prefixAfterPair 64 17 = true := sharePair c_17_64

theorem c_64_24 :
    prefixAfterPair 64 24 = true := sharePair c_24_64

theorem c_64_25 :
    prefixAfterPair 64 25 = true := sharePair c_25_64

theorem c_64_32 :
    prefixAfterPair 64 32 = true := sharePair c_32_64

theorem c_64_34 :
    prefixAfterPair 64 34 = true := sharePair c_34_64

theorem c_64_38 :
    prefixAfterPair 64 38 = true := sharePair c_38_64

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_64 :
    prefixNext (augment 64 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 42, 56, 72, 88, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_64 : rejectPrefix 2 (augment 64 base) = true := by
  change (prefixNext (augment 64 base)).all
    (fun w ↦ prefixAfterPair 64 w) = true
  rw [pref_64]
  simp only [List.all_cons, List.all_nil,
    c_64_0, c_64_1, c_64_2, c_64_4, c_64_6, c_64_8,
    c_64_16, c_64_17, c_64_24, c_64_25, c_64_32, c_64_34,
    c_64_38, c_64_42, c_64_56, c_64_72, c_64_88, c_64_96,
    c_64_98, c_64_104, c_64_110, c_64_121, c_64_122, c_64_123,
    c_64_126, c_64_127, Bool.and_self]

theorem c_72_0 :
    prefixAfterPair 72 0 = true := sharePair c_0_72

theorem c_72_1 :
    prefixAfterPair 72 1 = true := sharePair c_1_72

theorem c_72_2 :
    prefixAfterPair 72 2 = true := sharePair c_2_72

theorem c_72_4 :
    prefixAfterPair 72 4 = true := sharePair c_4_72

theorem c_72_6 :
    prefixAfterPair 72 6 = true := sharePair c_6_72

theorem c_72_8 :
    prefixAfterPair 72 8 = true := sharePair c_8_72

theorem c_72_16 :
    prefixAfterPair 72 16 = true := sharePair c_16_72

theorem c_72_17 :
    prefixAfterPair 72 17 = true := sharePair c_17_72

theorem c_72_24 :
    prefixAfterPair 72 24 = true := sharePair c_24_72

theorem c_72_25 :
    prefixAfterPair 72 25 = true := sharePair c_25_72

theorem c_72_32 :
    prefixAfterPair 72 32 = true := sharePair c_32_72

theorem c_72_34 :
    prefixAfterPair 72 34 = true := sharePair c_34_72

theorem c_72_38 :
    prefixAfterPair 72 38 = true := sharePair c_38_72

theorem c_72_64 :
    prefixAfterPair 72 64 = true := sharePair c_64_72

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_72 :
    prefixNext (augment 72 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 48, 64, 88, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_72 : rejectPrefix 2 (augment 72 base) = true := by
  change (prefixNext (augment 72 base)).all
    (fun w ↦ prefixAfterPair 72 w) = true
  rw [pref_72]
  simp only [List.all_cons, List.all_nil,
    c_72_0, c_72_1, c_72_2, c_72_4, c_72_6, c_72_8,
    c_72_16, c_72_17, c_72_24, c_72_25, c_72_32, c_72_34,
    c_72_38, c_72_48, c_72_64, c_72_88, c_72_96, c_72_98,
    c_72_104, c_72_110, c_72_121, c_72_122, c_72_123, c_72_126,
    c_72_127, Bool.and_self]

theorem c_88_0 :
    prefixAfterPair 88 0 = true := sharePair c_0_88

theorem c_88_1 :
    prefixAfterPair 88 1 = true := sharePair c_1_88

theorem c_88_2 :
    prefixAfterPair 88 2 = true := sharePair c_2_88

theorem c_88_4 :
    prefixAfterPair 88 4 = true := sharePair c_4_88

theorem c_88_6 :
    prefixAfterPair 88 6 = true := sharePair c_6_88

theorem c_88_8 :
    prefixAfterPair 88 8 = true := sharePair c_8_88

theorem c_88_16 :
    prefixAfterPair 88 16 = true := sharePair c_16_88

theorem c_88_17 :
    prefixAfterPair 88 17 = true := sharePair c_17_88

theorem c_88_24 :
    prefixAfterPair 88 24 = true := sharePair c_24_88

theorem c_88_25 :
    prefixAfterPair 88 25 = true := sharePair c_25_88

theorem c_88_32 :
    prefixAfterPair 88 32 = true := sharePair c_32_88

theorem c_88_34 :
    prefixAfterPair 88 34 = true := sharePair c_34_88

theorem c_88_38 :
    prefixAfterPair 88 38 = true := sharePair c_38_88

theorem c_88_64 :
    prefixAfterPair 88 64 = true := sharePair c_64_88

theorem c_88_72 :
    prefixAfterPair 88 72 = true := sharePair c_72_88

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_88 :
    prefixNext (augment 88 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_88 : rejectPrefix 2 (augment 88 base) = true := by
  change (prefixNext (augment 88 base)).all
    (fun w ↦ prefixAfterPair 88 w) = true
  rw [pref_88]
  simp only [List.all_cons, List.all_nil,
    c_88_0, c_88_1, c_88_2, c_88_4, c_88_6, c_88_8,
    c_88_16, c_88_17, c_88_24, c_88_25, c_88_32, c_88_34,
    c_88_38, c_88_64, c_88_72, c_88_96, c_88_98, c_88_104,
    c_88_110, c_88_121, c_88_122, c_88_123, c_88_126, c_88_127, Bool.and_self]

theorem c_96_0 :
    prefixAfterPair 96 0 = true := sharePair c_0_96

theorem c_96_1 :
    prefixAfterPair 96 1 = true := sharePair c_1_96

theorem c_96_2 :
    prefixAfterPair 96 2 = true := sharePair c_2_96

theorem c_96_4 :
    prefixAfterPair 96 4 = true := sharePair c_4_96

theorem c_96_6 :
    prefixAfterPair 96 6 = true := sharePair c_6_96

theorem c_96_8 :
    prefixAfterPair 96 8 = true := sharePair c_8_96

theorem c_96_16 :
    prefixAfterPair 96 16 = true := sharePair c_16_96

theorem c_96_17 :
    prefixAfterPair 96 17 = true := sharePair c_17_96

theorem c_96_24 :
    prefixAfterPair 96 24 = true := sharePair c_24_96

theorem c_96_25 :
    prefixAfterPair 96 25 = true := sharePair c_25_96

theorem c_96_32 :
    prefixAfterPair 96 32 = true := sharePair c_32_96

theorem c_96_34 :
    prefixAfterPair 96 34 = true := sharePair c_34_96

theorem c_96_38 :
    prefixAfterPair 96 38 = true := sharePair c_38_96

theorem c_96_64 :
    prefixAfterPair 96 64 = true := sharePair c_64_96

theorem c_96_72 :
    prefixAfterPair 96 72 = true := sharePair c_72_96

theorem c_96_88 :
    prefixAfterPair 96 88 = true := sharePair c_88_96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_96 :
    prefixNext (augment 96 base) = [0, 1, 2, 4, 6, 8, 10, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_96 : rejectPrefix 2 (augment 96 base) = true := by
  change (prefixNext (augment 96 base)).all
    (fun w ↦ prefixAfterPair 96 w) = true
  rw [pref_96]
  simp only [List.all_cons, List.all_nil,
    c_96_0, c_96_1, c_96_2, c_96_4, c_96_6, c_96_8,
    c_96_10, c_96_16, c_96_17, c_96_24, c_96_25, c_96_32,
    c_96_34, c_96_38, c_96_64, c_96_72, c_96_88, c_96_98,
    c_96_104, c_96_110, c_96_121, c_96_122, c_96_123, c_96_126,
    c_96_127, Bool.and_self]

theorem c_98_0 :
    prefixAfterPair 98 0 = true := sharePair c_0_98

theorem c_98_1 :
    prefixAfterPair 98 1 = true := sharePair c_1_98

theorem c_98_2 :
    prefixAfterPair 98 2 = true := sharePair c_2_98

theorem c_98_4 :
    prefixAfterPair 98 4 = true := sharePair c_4_98

theorem c_98_6 :
    prefixAfterPair 98 6 = true := sharePair c_6_98

theorem c_98_8 :
    prefixAfterPair 98 8 = true := sharePair c_8_98

theorem c_98_16 :
    prefixAfterPair 98 16 = true := sharePair c_16_98

theorem c_98_17 :
    prefixAfterPair 98 17 = true := sharePair c_17_98

theorem c_98_24 :
    prefixAfterPair 98 24 = true := sharePair c_24_98

theorem c_98_25 :
    prefixAfterPair 98 25 = true := sharePair c_25_98

theorem c_98_32 :
    prefixAfterPair 98 32 = true := sharePair c_32_98

theorem c_98_34 :
    prefixAfterPair 98 34 = true := sharePair c_34_98

theorem c_98_38 :
    prefixAfterPair 98 38 = true := sharePair c_38_98

theorem c_98_64 :
    prefixAfterPair 98 64 = true := sharePair c_64_98

theorem c_98_72 :
    prefixAfterPair 98 72 = true := sharePair c_72_98

theorem c_98_88 :
    prefixAfterPair 98 88 = true := sharePair c_88_98

theorem c_98_96 :
    prefixAfterPair 98 96 = true := sharePair c_96_98

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_98 :
    prefixNext (augment 98 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 96, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_98 : rejectPrefix 2 (augment 98 base) = true := by
  change (prefixNext (augment 98 base)).all
    (fun w ↦ prefixAfterPair 98 w) = true
  rw [pref_98]
  simp only [List.all_cons, List.all_nil,
    c_98_0, c_98_1, c_98_2, c_98_4, c_98_6, c_98_8,
    c_98_16, c_98_17, c_98_24, c_98_25, c_98_32, c_98_34,
    c_98_38, c_98_64, c_98_72, c_98_88, c_98_96, c_98_104,
    c_98_110, c_98_121, c_98_122, c_98_123, c_98_126, c_98_127, Bool.and_self]

theorem c_104_0 :
    prefixAfterPair 104 0 = true := sharePair c_0_104

theorem c_104_1 :
    prefixAfterPair 104 1 = true := sharePair c_1_104

theorem c_104_2 :
    prefixAfterPair 104 2 = true := sharePair c_2_104

theorem c_104_4 :
    prefixAfterPair 104 4 = true := sharePair c_4_104

theorem c_104_6 :
    prefixAfterPair 104 6 = true := sharePair c_6_104

theorem c_104_8 :
    prefixAfterPair 104 8 = true := sharePair c_8_104

theorem c_104_16 :
    prefixAfterPair 104 16 = true := sharePair c_16_104

theorem c_104_17 :
    prefixAfterPair 104 17 = true := sharePair c_17_104

theorem c_104_24 :
    prefixAfterPair 104 24 = true := sharePair c_24_104

theorem c_104_25 :
    prefixAfterPair 104 25 = true := sharePair c_25_104

theorem c_104_32 :
    prefixAfterPair 104 32 = true := sharePair c_32_104

theorem c_104_34 :
    prefixAfterPair 104 34 = true := sharePair c_34_104

theorem c_104_38 :
    prefixAfterPair 104 38 = true := sharePair c_38_104

theorem c_104_64 :
    prefixAfterPair 104 64 = true := sharePair c_64_104

theorem c_104_72 :
    prefixAfterPair 104 72 = true := sharePair c_72_104

theorem c_104_88 :
    prefixAfterPair 104 88 = true := sharePair c_88_104

theorem c_104_96 :
    prefixAfterPair 104 96 = true := sharePair c_96_104

theorem c_104_98 :
    prefixAfterPair 104 98 = true := sharePair c_98_104

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_104 :
    prefixNext (augment 104 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_104 : rejectPrefix 2 (augment 104 base) = true := by
  change (prefixNext (augment 104 base)).all
    (fun w ↦ prefixAfterPair 104 w) = true
  rw [pref_104]
  simp only [List.all_cons, List.all_nil,
    c_104_0, c_104_1, c_104_2, c_104_4, c_104_6, c_104_8,
    c_104_16, c_104_17, c_104_24, c_104_25, c_104_32, c_104_34,
    c_104_38, c_104_64, c_104_72, c_104_88, c_104_96, c_104_98,
    c_104_110, c_104_121, c_104_122, c_104_123, c_104_126, c_104_127, Bool.and_self]

theorem c_110_0 :
    prefixAfterPair 110 0 = true := sharePair c_0_110

theorem c_110_1 :
    prefixAfterPair 110 1 = true := sharePair c_1_110

theorem c_110_2 :
    prefixAfterPair 110 2 = true := sharePair c_2_110

theorem c_110_4 :
    prefixAfterPair 110 4 = true := sharePair c_4_110

theorem c_110_6 :
    prefixAfterPair 110 6 = true := sharePair c_6_110

theorem c_110_8 :
    prefixAfterPair 110 8 = true := sharePair c_8_110

theorem c_110_16 :
    prefixAfterPair 110 16 = true := sharePair c_16_110

theorem c_110_17 :
    prefixAfterPair 110 17 = true := sharePair c_17_110

theorem c_110_24 :
    prefixAfterPair 110 24 = true := sharePair c_24_110

theorem c_110_25 :
    prefixAfterPair 110 25 = true := sharePair c_25_110

theorem c_110_32 :
    prefixAfterPair 110 32 = true := sharePair c_32_110

theorem c_110_34 :
    prefixAfterPair 110 34 = true := sharePair c_34_110

theorem c_110_38 :
    prefixAfterPair 110 38 = true := sharePair c_38_110

theorem c_110_64 :
    prefixAfterPair 110 64 = true := sharePair c_64_110

theorem c_110_72 :
    prefixAfterPair 110 72 = true := sharePair c_72_110

theorem c_110_88 :
    prefixAfterPair 110 88 = true := sharePair c_88_110

theorem c_110_96 :
    prefixAfterPair 110 96 = true := sharePair c_96_110

theorem c_110_98 :
    prefixAfterPair 110 98 = true := sharePair c_98_110

theorem c_110_104 :
    prefixAfterPair 110 104 = true := sharePair c_104_110

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_110 :
    prefixNext (augment 110 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 104, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem all_110 : rejectPrefix 2 (augment 110 base) = true := by
  change (prefixNext (augment 110 base)).all
    (fun w ↦ prefixAfterPair 110 w) = true
  rw [pref_110]
  simp only [List.all_cons, List.all_nil,
    c_110_0, c_110_1, c_110_2, c_110_4, c_110_6, c_110_8,
    c_110_16, c_110_17, c_110_24, c_110_25, c_110_32, c_110_34,
    c_110_38, c_110_64, c_110_72, c_110_88, c_110_96, c_110_98,
    c_110_104, c_110_121, c_110_122, c_110_123, c_110_126, c_110_127, Bool.and_self]

theorem c_121_0 :
    prefixAfterPair 121 0 = true := sharePair c_0_121

theorem c_121_1 :
    prefixAfterPair 121 1 = true := sharePair c_1_121

theorem c_121_2 :
    prefixAfterPair 121 2 = true := sharePair c_2_121

theorem c_121_4 :
    prefixAfterPair 121 4 = true := sharePair c_4_121

theorem c_121_6 :
    prefixAfterPair 121 6 = true := sharePair c_6_121

theorem c_121_8 :
    prefixAfterPair 121 8 = true := sharePair c_8_121

theorem c_121_16 :
    prefixAfterPair 121 16 = true := sharePair c_16_121

theorem c_121_17 :
    prefixAfterPair 121 17 = true := sharePair c_17_121

theorem c_121_24 :
    prefixAfterPair 121 24 = true := sharePair c_24_121

theorem c_121_25 :
    prefixAfterPair 121 25 = true := sharePair c_25_121

theorem c_121_32 :
    prefixAfterPair 121 32 = true := sharePair c_32_121

theorem c_121_34 :
    prefixAfterPair 121 34 = true := sharePair c_34_121

theorem c_121_38 :
    prefixAfterPair 121 38 = true := sharePair c_38_121

theorem c_121_64 :
    prefixAfterPair 121 64 = true := sharePair c_64_121

theorem c_121_72 :
    prefixAfterPair 121 72 = true := sharePair c_72_121

theorem c_121_88 :
    prefixAfterPair 121 88 = true := sharePair c_88_121

theorem c_121_96 :
    prefixAfterPair 121 96 = true := sharePair c_96_121

theorem c_121_98 :
    prefixAfterPair 121 98 = true := sharePair c_98_121

theorem c_121_104 :
    prefixAfterPair 121 104 = true := sharePair c_104_121

theorem c_121_110 :
    prefixAfterPair 121 110 = true := sharePair c_110_121

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_121 :
    prefixNext (augment 121 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 104, 110, 122, 123, 126, 127] := by
  decide +kernel

theorem all_121 : rejectPrefix 2 (augment 121 base) = true := by
  change (prefixNext (augment 121 base)).all
    (fun w ↦ prefixAfterPair 121 w) = true
  rw [pref_121]
  simp only [List.all_cons, List.all_nil,
    c_121_0, c_121_1, c_121_2, c_121_4, c_121_6, c_121_8,
    c_121_16, c_121_17, c_121_24, c_121_25, c_121_32, c_121_34,
    c_121_38, c_121_64, c_121_72, c_121_88, c_121_96, c_121_98,
    c_121_104, c_121_110, c_121_122, c_121_123, c_121_126, c_121_127, Bool.and_self]

theorem c_122_0 :
    prefixAfterPair 122 0 = true := sharePair c_0_122

theorem c_122_1 :
    prefixAfterPair 122 1 = true := sharePair c_1_122

theorem c_122_2 :
    prefixAfterPair 122 2 = true := sharePair c_2_122

theorem c_122_4 :
    prefixAfterPair 122 4 = true := sharePair c_4_122

theorem c_122_6 :
    prefixAfterPair 122 6 = true := sharePair c_6_122

theorem c_122_8 :
    prefixAfterPair 122 8 = true := sharePair c_8_122

theorem c_122_16 :
    prefixAfterPair 122 16 = true := sharePair c_16_122

theorem c_122_17 :
    prefixAfterPair 122 17 = true := sharePair c_17_122

theorem c_122_24 :
    prefixAfterPair 122 24 = true := sharePair c_24_122

theorem c_122_25 :
    prefixAfterPair 122 25 = true := sharePair c_25_122

theorem c_122_32 :
    prefixAfterPair 122 32 = true := sharePair c_32_122

theorem c_122_34 :
    prefixAfterPair 122 34 = true := sharePair c_34_122

theorem c_122_38 :
    prefixAfterPair 122 38 = true := sharePair c_38_122

theorem c_122_64 :
    prefixAfterPair 122 64 = true := sharePair c_64_122

theorem c_122_72 :
    prefixAfterPair 122 72 = true := sharePair c_72_122

theorem c_122_88 :
    prefixAfterPair 122 88 = true := sharePair c_88_122

theorem c_122_96 :
    prefixAfterPair 122 96 = true := sharePair c_96_122

theorem c_122_98 :
    prefixAfterPair 122 98 = true := sharePair c_98_122

theorem c_122_104 :
    prefixAfterPair 122 104 = true := sharePair c_104_122

theorem c_122_110 :
    prefixAfterPair 122 110 = true := sharePair c_110_122

theorem c_122_121 :
    prefixAfterPair 122 121 = true := sharePair c_121_122

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_122 :
    prefixNext (augment 122 base) = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 104, 110, 121, 123, 126, 127] := by
  decide +kernel

theorem all_122 : rejectPrefix 2 (augment 122 base) = true := by
  change (prefixNext (augment 122 base)).all
    (fun w ↦ prefixAfterPair 122 w) = true
  rw [pref_122]
  simp only [List.all_cons, List.all_nil,
    c_122_0, c_122_1, c_122_2, c_122_4, c_122_6, c_122_8,
    c_122_16, c_122_17, c_122_24, c_122_25, c_122_32, c_122_34,
    c_122_38, c_122_64, c_122_72, c_122_88, c_122_96, c_122_98,
    c_122_104, c_122_110, c_122_121, c_122_123, c_122_126, c_122_127, Bool.and_self]

theorem c_123_0 :
    prefixAfterPair 123 0 = true := sharePair c_0_123

theorem c_123_1 :
    prefixAfterPair 123 1 = true := sharePair c_1_123

theorem c_123_2 :
    prefixAfterPair 123 2 = true := sharePair c_2_123

theorem c_123_4 :
    prefixAfterPair 123 4 = true := sharePair c_4_123

theorem c_123_6 :
    prefixAfterPair 123 6 = true := sharePair c_6_123

theorem c_123_8 :
    prefixAfterPair 123 8 = true := sharePair c_8_123

theorem c_123_16 :
    prefixAfterPair 123 16 = true := sharePair c_16_123

theorem c_123_17 :
    prefixAfterPair 123 17 = true := sharePair c_17_123

theorem c_123_24 :
    prefixAfterPair 123 24 = true := sharePair c_24_123

theorem c_123_25 :
    prefixAfterPair 123 25 = true := sharePair c_25_123

theorem c_123_32 :
    prefixAfterPair 123 32 = true := sharePair c_32_123

theorem c_123_34 :
    prefixAfterPair 123 34 = true := sharePair c_34_123

theorem c_123_38 :
    prefixAfterPair 123 38 = true := sharePair c_38_123

theorem c_123_64 :
    prefixAfterPair 123 64 = true := sharePair c_64_123

theorem c_123_72 :
    prefixAfterPair 123 72 = true := sharePair c_72_123

theorem c_123_88 :
    prefixAfterPair 123 88 = true := sharePair c_88_123

theorem c_123_96 :
    prefixAfterPair 123 96 = true := sharePair c_96_123

theorem c_123_98 :
    prefixAfterPair 123 98 = true := sharePair c_98_123

theorem c_123_104 :
    prefixAfterPair 123 104 = true := sharePair c_104_123

theorem c_123_110 :
    prefixAfterPair 123 110 = true := sharePair c_110_123

theorem c_123_121 :
    prefixAfterPair 123 121 = true := sharePair c_121_123

theorem c_123_122 :
    prefixAfterPair 123 122 = true := sharePair c_122_123

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_123 :
    prefixNext (augment 123 base) = [0, 1, 2, 3, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 104, 110, 121, 122, 126, 127] := by
  decide +kernel

theorem all_123 : rejectPrefix 2 (augment 123 base) = true := by
  change (prefixNext (augment 123 base)).all
    (fun w ↦ prefixAfterPair 123 w) = true
  rw [pref_123]
  simp only [List.all_cons, List.all_nil,
    c_123_0, c_123_1, c_123_2, c_123_3, c_123_4, c_123_6,
    c_123_8, c_123_16, c_123_17, c_123_24, c_123_25, c_123_32,
    c_123_34, c_123_38, c_123_64, c_123_72, c_123_88, c_123_96,
    c_123_98, c_123_104, c_123_110, c_123_121, c_123_122, c_123_126,
    c_123_127, Bool.and_self]

theorem c_126_0 :
    prefixAfterPair 126 0 = true := sharePair c_0_126

theorem c_126_1 :
    prefixAfterPair 126 1 = true := sharePair c_1_126

theorem c_126_2 :
    prefixAfterPair 126 2 = true := sharePair c_2_126

theorem c_126_4 :
    prefixAfterPair 126 4 = true := sharePair c_4_126

theorem c_126_6 :
    prefixAfterPair 126 6 = true := sharePair c_6_126

theorem c_126_8 :
    prefixAfterPair 126 8 = true := sharePair c_8_126

theorem c_126_16 :
    prefixAfterPair 126 16 = true := sharePair c_16_126

theorem c_126_17 :
    prefixAfterPair 126 17 = true := sharePair c_17_126

theorem c_126_24 :
    prefixAfterPair 126 24 = true := sharePair c_24_126

theorem c_126_25 :
    prefixAfterPair 126 25 = true := sharePair c_25_126

theorem c_126_32 :
    prefixAfterPair 126 32 = true := sharePair c_32_126

theorem c_126_34 :
    prefixAfterPair 126 34 = true := sharePair c_34_126

theorem c_126_38 :
    prefixAfterPair 126 38 = true := sharePair c_38_126

theorem c_126_64 :
    prefixAfterPair 126 64 = true := sharePair c_64_126

theorem c_126_72 :
    prefixAfterPair 126 72 = true := sharePair c_72_126

theorem c_126_88 :
    prefixAfterPair 126 88 = true := sharePair c_88_126

theorem c_126_96 :
    prefixAfterPair 126 96 = true := sharePair c_96_126

theorem c_126_98 :
    prefixAfterPair 126 98 = true := sharePair c_98_126

theorem c_126_104 :
    prefixAfterPair 126 104 = true := sharePair c_104_126

theorem c_126_110 :
    prefixAfterPair 126 110 = true := sharePair c_110_126

theorem c_126_121 :
    prefixAfterPair 126 121 = true := sharePair c_121_126

theorem c_126_122 :
    prefixAfterPair 126 122 = true := sharePair c_122_126

theorem c_126_123 :
    prefixAfterPair 126 123 = true := sharePair c_123_126

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_126 :
    prefixNext (augment 126 base) = [0, 1, 2, 4, 6, 8, 16, 17, 20, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 104, 110, 121, 122, 123, 127] := by
  decide +kernel

theorem all_126 : rejectPrefix 2 (augment 126 base) = true := by
  change (prefixNext (augment 126 base)).all
    (fun w ↦ prefixAfterPair 126 w) = true
  rw [pref_126]
  simp only [List.all_cons, List.all_nil,
    c_126_0, c_126_1, c_126_2, c_126_4, c_126_6, c_126_8,
    c_126_16, c_126_17, c_126_20, c_126_24, c_126_25, c_126_32,
    c_126_34, c_126_38, c_126_64, c_126_72, c_126_88, c_126_96,
    c_126_98, c_126_104, c_126_110, c_126_121, c_126_122, c_126_123,
    c_126_127, Bool.and_self]

theorem c_127_0 :
    prefixAfterPair 127 0 = true := sharePair c_0_127

theorem c_127_1 :
    prefixAfterPair 127 1 = true := sharePair c_1_127

theorem c_127_2 :
    prefixAfterPair 127 2 = true := sharePair c_2_127

theorem c_127_4 :
    prefixAfterPair 127 4 = true := sharePair c_4_127

theorem c_127_6 :
    prefixAfterPair 127 6 = true := sharePair c_6_127

theorem c_127_8 :
    prefixAfterPair 127 8 = true := sharePair c_8_127

theorem c_127_16 :
    prefixAfterPair 127 16 = true := sharePair c_16_127

theorem c_127_17 :
    prefixAfterPair 127 17 = true := sharePair c_17_127

theorem c_127_24 :
    prefixAfterPair 127 24 = true := sharePair c_24_127

theorem c_127_25 :
    prefixAfterPair 127 25 = true := sharePair c_25_127

theorem c_127_32 :
    prefixAfterPair 127 32 = true := sharePair c_32_127

theorem c_127_34 :
    prefixAfterPair 127 34 = true := sharePair c_34_127

theorem c_127_38 :
    prefixAfterPair 127 38 = true := sharePair c_38_127

theorem c_127_64 :
    prefixAfterPair 127 64 = true := sharePair c_64_127

theorem c_127_72 :
    prefixAfterPair 127 72 = true := sharePair c_72_127

theorem c_127_88 :
    prefixAfterPair 127 88 = true := sharePair c_88_127

theorem c_127_96 :
    prefixAfterPair 127 96 = true := sharePair c_96_127

theorem c_127_98 :
    prefixAfterPair 127 98 = true := sharePair c_98_127

theorem c_127_104 :
    prefixAfterPair 127 104 = true := sharePair c_104_127

theorem c_127_110 :
    prefixAfterPair 127 110 = true := sharePair c_110_127

theorem c_127_121 :
    prefixAfterPair 127 121 = true := sharePair c_121_127

theorem c_127_122 :
    prefixAfterPair 127 122 = true := sharePair c_122_127

theorem c_127_123 :
    prefixAfterPair 127 123 = true := sharePair c_123_127

theorem c_127_126 :
    prefixAfterPair 127 126 = true := sharePair c_126_127

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_127 :
    prefixNext (augment 127 base) = [0, 1, 2, 4, 6, 7, 8, 16, 17, 21, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 104, 110, 121, 122, 123, 126] := by
  decide +kernel

theorem all_127 : rejectPrefix 2 (augment 127 base) = true := by
  change (prefixNext (augment 127 base)).all
    (fun w ↦ prefixAfterPair 127 w) = true
  rw [pref_127]
  simp only [List.all_cons, List.all_nil,
    c_127_0, c_127_1, c_127_2, c_127_4, c_127_6, c_127_7,
    c_127_8, c_127_16, c_127_17, c_127_21, c_127_24, c_127_25,
    c_127_32, c_127_34, c_127_38, c_127_64, c_127_72, c_127_88,
    c_127_96, c_127_98, c_127_104, c_127_110, c_127_121, c_127_122,
    c_127_123, c_127_126, Bool.and_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_choices : prefixNext base = [0, 1, 2, 4, 6, 8, 16, 17, 24, 25, 32, 34, 38, 64, 72, 88, 96, 98, 104, 110, 121, 122, 123, 126, 127] := by
  decide +kernel

theorem checked : rejectPrefix 3 base = true := by
  change (prefixNext base).all (fun w ↦ rejectPrefix 2 (augment w base)) = true
  rw [prefix_choices]
  simp only [List.all_cons, List.all_nil,
    all_0, all_1, all_2, all_4, all_6, all_8,
    all_16, all_17, all_24, all_25, all_32, all_34,
    all_38, all_64, all_72, all_88, all_96, all_98,
    all_104, all_110, all_121, all_122, all_123, all_126,
    all_127, Bool.and_self]

theorem excluded {k state} (cap : k ≤ 6) (h : L126597.AigCare.Reach base k state) :
    45 ∉ state :=
  exclude_if_verified checked mates_checked cap h

end L127557.FreeCare

namespace L127557

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L126597.CircuitMasks (nonNot)
open L126597.NotLower (isNot needs_two terminal_not_of_complement)

theorem core_needs_two (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = core x) : 2 ≤ C.gates.countP isNot := by
  exact needs_two (a := 8) (b := 9) (c := 13) (d := 15) C fits computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nine_gate_counts (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = core x)
    (size : C.size ≤ 9) (binary : 7 ≤ C.gates.countP nonNot) :
    C.gates.countP nonNot = 7 ∧ C.gates.countP isNot = 2 := by
  have lower := core_needs_two C fits computes
  have partition := L126597.Leaf8.gate_partition C
  change C.gates.length ≤ 9 at size
  omega

private theorem complement_needs_two (C : Circuit) (fits : FanInTwo C)
    (computes : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = !core x) : 2 ≤ C.gates.countP isNot := by
  have exactTable : ∀ x : Fin 4 → Bool, (!core x) = (0xca13 : Nat).testBit (tableIndex x) := by
    decide +kernel
  exact needs_two (a := 0) (b := 8) (c := 9) (d := 13) C fits
    (fun x => (computes x).trans (exactTable x))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem last_gate_binary (gs : List Gate) (g : Gate)
    (fits : FanInTwo ⟨gs ++ [g], 4 + gs.length⟩)
    (computes : ∀ x : Fin 4 → Bool, (⟨gs ++ [g], 4 + gs.length⟩ : Circuit).eval (List.ofFn x) = core x)
    (budget : (gs ++ [g]).countP isNot ≤ 2) : g.op = .and ∨ g.op = .or := by
  rcases (fits g (by simp)).1 with andGate | orGate | notGate
  · exact Or.inl andGate
  · exact Or.inr orGate
  · have needsThree := terminal_not_of_complement core gs g notGate fits computes (by decide) complement_needs_two
    omega

end L127557

namespace L127557

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L126597.AigCare L126597.CircuitMasks

private def onCare (r : Fin 8) (i : Fin 4) : Bool :=
  (([1, 3, 4, 5, 10, 11, 12, 14] : List Nat).getD r 0).testBit i.val

theorem seven_binary (C : Circuit) (fits : FanInTwo C)
    (evaluates : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = core x) :
    7 ≤ C.gates.countP nonNot := by
  obtain ⟨k, st, capacity, reaches, known⟩ := transmitted_on C fits onCare [106, 89, 102, 120]
    (by intro i; fin_cases i <;> decide)
  have target : mask (fun r => C.eval (List.ofFn (onCare r))) = 45 := by
    simp_rw [evaluates]
    decide
  rw [target] at known
  by_contra! small
  exact FreeCare.excluded (by omega) reaches (known.resolve_left (by decide : 45 ≠ 0))

end L127557

namespace L127557.Aig

structure Projection where
  flip : Bool
  nodes : List (Nat × Nat)
  deriving DecidableEq

def phaseAt (phases wire : Nat) : Bool :=
  decide (4 ≤ wire) && phases.testBit (wire - 4)

def physical (phases literal : Nat) (isOr : Bool) : Nat :=
  let wire := literal / 2
  let complemented := (literal % 2 == 1) ^^ isOr ^^ phaseAt phases wire
  2 * wire + complemented.toNat

def output (projection : Projection) (phases : Nat) : Nat :=
  physical phases (20 + projection.flip.toNat) false

def inverted (projection : Projection) (phases : Nat) : Nat :=
  let use := fun marked address =>
    if address % 2 == 1 then marked ||| (1 <<< (address / 2)) else marked
  projection.nodes.zipIdx.foldl (fun marked ((left, right), gate) =>
    let isOr := phases.testBit gate
    use (use marked (physical phases left isOr)) (physical phases right isOr))
    (use 0 (output projection phases))

end L127557.Aig

namespace L127557.Aig

open PEqualNP.MetaComplexity

def readLiteral (values : List Bool) (literal : Nat) : Bool :=
  values.getD (literal / 2) false ^^ (literal % 2 == 1)

def stepAig (values : List Bool) (gate : Nat × Nat) : List Bool :=
  values ++ [readLiteral values gate.1 && readLiteral values gate.2]

def aigSignals (nodes : List (Nat × Nat)) (x : Fin 4 → Bool) : List Bool :=
  nodes.foldl stepAig (List.ofFn x)

def evalAig (projection : Projection) (x : Fin 4 → Bool) : Bool :=
  readLiteral (aigSignals projection.nodes x)
    (2 * (3 + projection.nodes.length) + projection.flip.toNat)

structure Admissible (projection : Projection) (phases : Nat) : Prop where
  length : projection.nodes.length = 7
  ordered : ∀ j l r, projection.nodes[j]? = some (l, r) → l / 2 < r / 2 ∧ r / 2 < 4 + j
  phaseRange : phases < 128
  budget : ((List.range 11).filter (inverted projection phases).testBit).length ≤ 2
  computes : ∀ x : Fin 4 → Bool, evalAig projection x = (0x35ec : Nat).testBit (tableIndex x)

end L127557.Aig

namespace L127557.Aig

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open ReaderSupport.Readers
open L126597.CircuitMasks (nonNot)
open L126597.NotLower (isNot)

private def baseOf (address : Nat) : Nat := address / 2
private def signOf (address : Nat) : Bool := address % 2 == 1
private def addressOf (base : Nat) (sign : Bool) : Nat := 2 * base + sign.toNat
private def opposite (address : Nat) : Nat := addressOf (baseOf address) (!signOf address)

@[simp] private theorem base_address (i : Nat) (sign : Bool) : baseOf (addressOf i sign) = i := by
  cases sign <;> simp [baseOf, addressOf, Bool.toNat]
  omega

@[simp] private theorem sign_address (i : Nat) (sign : Bool) : signOf (addressOf i sign) = sign := by
  cases sign <;> simp [signOf, addressOf, Bool.toNat]

private theorem address_split (address : Nat) : addressOf (baseOf address) (signOf address) = address := by
  by_cases one : address % 2 = 1
  · simp [addressOf, baseOf, signOf, one, Bool.toNat]
    omega
  · have zero : address % 2 = 0 := by omega
    simp [addressOf, baseOf, signOf, zero, Bool.toNat]
    omega

@[simp] private theorem base_opposite (address : Nat) : baseOf (opposite address) = baseOf address := by
  simp [opposite]

@[simp] private theorem sign_opposite (address : Nat) : signOf (opposite address) = !signOf address := by
  simp [opposite]

private theorem physical_address (phases address : Nat) (isOr : Bool) :
    physical phases address isOr =
      addressOf (baseOf address) (signOf address ^^ isOr ^^ phaseAt phases (baseOf address)) := rfl

@[simp] private theorem physical_base (phases address : Nat) (isOr : Bool) :
    baseOf (physical phases address isOr) = baseOf address := by simp [physical_address]

@[simp] private theorem physical_sign (phases address : Nat) (isOr : Bool) :
    signOf (physical phases address isOr) =
      (signOf address ^^ isOr ^^ phaseAt phases (baseOf address)) := by simp [physical_address]

private theorem physical_involutive (phases address : Nat) (isOr : Bool) :
    physical phases (physical phases address isOr) isOr = address := by
  calc
    _ = addressOf (baseOf address) (signOf address) := by
      rw [physical_address, physical_base, physical_sign]
      cases isOr <;> cases signOf address <;> cases phaseAt phases (baseOf address) <;> rfl
    _ = address := address_split address

private def physicalValue (wires : List Bool) (phases address : Nat) : Bool :=
  readLiteral wires (physical phases address false)

private theorem read_reoriented (wires : List Bool) (phases address : Nat) (isOr : Bool) :
    readLiteral wires (physical phases address isOr) = (physicalValue wires phases address ^^ isOr) := by
  change (wires.getD (baseOf (physical phases address isOr)) false ^^ signOf (physical phases address isOr)) =
    ((wires.getD (baseOf (physical phases address false)) false ^^ signOf (physical phases address false)) ^^ isOr)
  simp only [physical_base, physical_sign]
  cases isOr <;> cases signOf address <;> cases phaseAt phases (baseOf address) <;>
    cases wires.getD (baseOf address) false <;> rfl

private theorem opposite_value (wires : List Bool) (phases address : Nat) :
    physicalValue wires phases (opposite address) = !physicalValue wires phases address := by
  simp only [physicalValue, readLiteral]
  change (wires.getD (baseOf (physical phases (opposite address) false)) false ^^
    signOf (physical phases (opposite address) false)) =
    !(wires.getD (baseOf (physical phases address false)) false ^^
    signOf (physical phases address false))
  simp only [physical_base, physical_sign, base_opposite, sign_opposite]
  cases signOf address <;> cases phaseAt phases (baseOf address) <;>
    cases wires.getD (baseOf address) false <;> rfl

private def addPhase (phases i : Nat) (isOr : Bool) : Nat :=
  phases ||| (if isOr then 2 ^ i else 0)

private theorem add_phase_bound {phases i : Nat} (bound : phases < 2 ^ i) (isOr : Bool) :
    addPhase phases i isOr < 2 ^ (i + 1) := by
  have next : 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega
  apply Nat.or_lt_two_pow (bound.trans next)
  cases isOr <;> simp [next]

private theorem add_phase_earlier (phases i base : Nat) (isOr : Bool) (earlier : base < 4 + i) :
    phaseAt (addPhase phases i isOr) base = phaseAt phases base := by
  have unequal : 4 ≤ base → i ≠ base - 4 := by omega
  by_cases raw : base < 4
  · simp [phaseAt, show ¬4 ≤ base by omega]
  · have high : 4 ≤ base := by omega
    cases isOr <;> simp [phaseAt, addPhase, high, Nat.testBit_two_pow_of_ne (unequal high)]

private theorem add_phase_here {phases i : Nat} (bound : phases < 2 ^ i) (isOr : Bool) :
    phaseAt (addPhase phases i isOr) (4 + i) = isOr := by
  have minus : 4 + i - 4 = i := by omega
  have raw : 4 ≤ 4 + i := by omega
  cases isOr <;> simp [phaseAt, addPhase, minus, raw, Nat.testBit_lt_two_pow bound]

private theorem aigSignals_append (nodes : List (Nat × Nat)) (gate : Nat × Nat) (x : Fin 4 → Bool) :
    aigSignals (nodes ++ [gate]) x = stepAig (aigSignals nodes x) gate := by
  simp [aigSignals, List.foldl_append]

private theorem signal_length_aux (nodes : List (Nat × Nat)) (init : List Bool) :
    (nodes.foldl stepAig init).length = init.length + nodes.length := by
  induction nodes generalizing init with
  | nil => simp
  | cons gate nodes ih => simp [ih, stepAig]; omega

private theorem aigSignals_length (nodes : List (Nat × Nat)) (x : Fin 4 → Bool) :
    (aigSignals nodes x).length = 4 + nodes.length := by
  simp [aigSignals, signal_length_aux]

private theorem value_push_old (nodes : List (Nat × Nat)) (gate : Nat × Nat) (x : Fin 4 → Bool)
    (phases address : Nat) (isOr : Bool) (earlier : baseOf address < 4 + nodes.length) :
    physicalValue (aigSignals (nodes ++ [gate]) x) (addPhase phases nodes.length isOr) address =
      physicalValue (aigSignals nodes x) phases address := by
  have bound : baseOf address < (aigSignals nodes x).length := by rwa [aigSignals_length]
  let phases' := addPhase phases nodes.length isOr
  change ((aigSignals (nodes ++ [gate]) x).getD (baseOf (physical phases' address false)) false ^^
    signOf (physical phases' address false)) =
    ((aigSignals nodes x).getD (baseOf (physical phases address false)) false ^^
      signOf (physical phases address false))
  dsimp only [phases']
  simp only [physical_base, physical_sign, add_phase_earlier _ _ _ _ earlier]
  rw [aigSignals_append]
  unfold stepAig
  rw [List.getD_append _ _ _ _ bound]

private def sortedOperands (left right : Nat) : Nat × Nat :=
  if baseOf left < baseOf right then (left, right) else (right, left)

private theorem sorted_order (left right : Nat) (distinct : baseOf left ≠ baseOf right) :
    baseOf (sortedOperands left right).1 < baseOf (sortedOperands left right).2 := by
  unfold sortedOperands
  split <;> simp_all
  omega

private theorem sorted_preserves (left right : Nat) (valid : Nat → Prop)
    (haveLeft : valid left) (haveRight : valid right) :
    valid (sortedOperands left right).1 ∧ valid (sortedOperands left right).2 := by
  unfold sortedOperands
  split <;> exact ⟨by assumption, by assumption⟩

private theorem sorted_eval (wires : List Bool) (left right : Nat) :
    (readLiteral wires (sortedOperands left right).1 && readLiteral wires (sortedOperands left right).2) =
      (readLiteral wires left && readLiteral wires right) := by
  unfold sortedOperands
  split
  · rfl
  · exact Bool.and_comm _ _

private theorem physical_phase_input (phases address : Nat) (isOr : Bool) :
    physical phases (addressOf address false) isOr = addressOf address (isOr ^^ phaseAt phases address) := by
  simp [physical_address]

private theorem read_appended (wires : List Bool) (next sign : Bool) :
    readLiteral (wires ++ [next]) (addressOf wires.length sign) = (next ^^ sign) := by
  change ((wires ++ [next]).getD (baseOf (addressOf wires.length sign)) false ^^
    signOf (addressOf wires.length sign)) = _
  simp

private def ordinaryBinary (isOr a b : Bool) : Bool := if isOr then a || b else a && b

private theorem value_push_new (nodes : List (Nat × Nat)) (x : Fin 4 → Bool)
    (phases left right : Nat) (isOr : Bool) (bound : phases < 2 ^ nodes.length) :
    let gate := sortedOperands (physical phases left isOr) (physical phases right isOr)
    physicalValue (aigSignals (nodes ++ [gate]) x) (addPhase phases nodes.length isOr)
      (addressOf (4 + nodes.length) false) =
      ordinaryBinary isOr (physicalValue (aigSignals nodes x) phases left)
        (physicalValue (aigSignals nodes x) phases right) := by
  dsimp only
  unfold physicalValue
  rw [physical_phase_input, add_phase_here bound, Bool.false_xor, aigSignals_append]
  conv_lhs => arg 2; rw [← aigSignals_length nodes x]
  unfold stepAig
  rw [read_appended, sorted_eval, read_reoriented, read_reoriented]
  change (((physicalValue (aigSignals nodes x) phases left ^^ isOr) &&
    (physicalValue (aigSignals nodes x) phases right ^^ isOr)) ^^ isOr) =
      ordinaryBinary isOr (physicalValue (aigSignals nodes x) phases left)
        (physicalValue (aigSignals nodes x) phases right)
  cases isOr <;> cases physicalValue (aigSignals nodes x) phases left <;>
    cases physicalValue (aigSignals nodes x) phases right <;> rfl

private theorem equal_address_of_equal_bits {a b : Nat}
    (base : baseOf a = baseOf b) (sign : signOf a = signOf b) : a = b := by
  calc
    a = addressOf (baseOf a) (signOf a) := (address_split a).symm
    _ = addressOf (baseOf b) (signOf b) := by rw [base, sign]
    _ = b := address_split b

private theorem opposite_address_of_different_bits {a b : Nat}
    (base : baseOf a = baseOf b) (sign : signOf a ≠ signOf b) : opposite a = b := by
  apply equal_address_of_equal_bits ((base_opposite a).trans base)
  rw [sign_opposite]
  cases ha : signOf a <;> cases hb : signOf b <;> simp_all

private def f0 : (Fin 4 → Bool) → Bool := core

private theorem f0_varies : ∃ x y : Fin 4 → Bool, f0 x ≠ f0 y :=
  ⟨fun _ => false, fun i => (8 : Nat).testBit i.val, by decide⟩

private structure Stage where
  nodes : List (Nat × Nat)
  phases : Nat
  wires : List Nat

private def Stage.wire (s : Stage) (i : Nat) : Nat := s.wires.getD i 0

private def Stage.value (s : Stage) (x : Fin 4 → Bool) (i : Nat) : Bool :=
  physicalValue (aigSignals s.nodes x) s.phases (s.wire i)

private def Stage.appendNot (s : Stage) (input : Nat) : Stage :=
  ⟨s.nodes, s.phases, s.wires ++ [opposite (s.wire input)]⟩

private def Stage.inputsOf (s : Stage) (isOr : Bool) (left right : Nat) : Nat × Nat :=
  sortedOperands (physical s.phases (s.wire left) isOr) (physical s.phases (s.wire right) isOr)

private def Stage.appendBinary (s : Stage) (isOr : Bool) (left right : Nat) : Stage :=
  ⟨s.nodes ++ [s.inputsOf isOr left right], addPhase s.phases s.nodes.length isOr,
    s.wires ++ [addressOf (4 + s.nodes.length) false]⟩

private def PairedRead (left right a b : Nat) : Prop :=
  (left = a ∧ right = b) ∨ (left = b ∧ right = a)

private inductive GateImage (s : Stage) (index : Nat) (g : Gate) : Prop where
  | neg (input : Nat) (op : g.op = .not) (ins : g.inputs = [input])
      (direct : signOf (s.wire input) = false)
      (out : s.wire (4 + index) = opposite (s.wire input))
  | binary (k : Nat) (pair : Nat × Nat) (a b : Nat) (isOr : Bool)
      (op : g.op = if isOr then .or else .and) (ins : g.inputs = [a, b])
      (out : s.wire (4 + index) = addressOf (4 + k) false)
      (entry : s.nodes[k]? = some pair) (phase : phaseAt s.phases (4 + k) = isOr)
      (reads : PairedRead (physical s.phases pair.1 isOr) (physical s.phases pair.2 isOr)
        (s.wire a) (s.wire b))

private structure Tracks (gs : List Gate) (processed : Nat) (s : Stage) : Prop where
  size : s.wires.length = 4 + processed
  binaryCount : s.nodes.length = (gs.take processed).countP nonNot
  notCount : s.wires.countP signOf = (gs.take processed).countP isNot
  phaseRange : s.phases < 2 ^ s.nodes.length
  ordered : ∀ j (pair : Nat × Nat), s.nodes[j]? = some pair →
    baseOf pair.1 < baseOf pair.2 ∧ baseOf pair.2 < 4 + j
  raw : ∀ i < 4, s.wire i = addressOf i false
  bound : ∀ i < 4 + processed, baseOf (s.wire i) < 4 + s.nodes.length
  direct : ∀ w < 4 + s.nodes.length, ∃ i < 4 + processed, s.wire i = addressOf w false
  eval : ∀ i < 4 + processed, ∀ x, s.value x i = vl gs x i
  operands : ∀ j (pair : Nat × Nat), s.nodes[j]? = some pair →
    physical s.phases pair.1 (phaseAt s.phases (4 + j)) ∈ s.wires ∧
    physical s.phases pair.2 (phaseAt s.phases (4 + j)) ∈ s.wires
  images : ∀ i < processed, ∀ g, gs[i]? = some g → GateImage s i g

private def initial : Stage := ⟨[], 0, [0, 2, 4, 6]⟩

private theorem initial_raw (i : Nat) (raw : i < 4) : initial.wire i = addressOf i false := by
  interval_cases i <;> rfl

private theorem initial_eval (gs : List Gate) (i : Nat) (raw : i < 4) (x : Fin 4 → Bool) :
    initial.value x i = vl gs x i := by
  rw [vl_input _ _ _ raw]
  change physicalValue (List.ofFn x) 0 (initial.wire i) = x ⟨i, raw⟩
  rw [initial_raw _ raw]
  unfold physicalValue
  rw [physical_phase_input]
  have phase : phaseAt 0 i = false := by simp [phaseAt]
  rw [phase, Bool.false_xor]
  change ((List.ofFn x).getD (baseOf (addressOf i false)) false ^^ signOf (addressOf i false)) = _
  simp only [base_address, sign_address, Bool.xor_false]
  rw [List.getD_eq_getElem _ _ (by simpa using raw), List.getElem_ofFn]

private theorem initial_tracks (gs : List Gate) : Tracks gs 0 initial where
  size := rfl
  binaryCount := rfl
  notCount := rfl
  phaseRange := by decide
  ordered := by simp [initial]
  raw := initial_raw
  bound := fun i h => by rw [initial_raw i (by simpa using h), base_address]; exact h
  direct := fun w h => ⟨w, by simpa [initial] using h, initial_raw w h⟩
  eval := fun i h => initial_eval gs i (by simpa using h)
  operands := by simp [initial]
  images := by simp

private theorem take_next {gs : List Gate} {j : Nat} {g : Gate} (next : gs[j]? = some g) :
    gs.take (j + 1) = gs.take j ++ [g] := by
  rw [List.take_add_one, next]
  rfl

private theorem wire_append_old (s : Stage) (nodes : List (Nat × Nat)) (phases value i : Nat)
    (prior : i < s.wires.length) : (Stage.mk nodes phases (s.wires ++ [value])).wire i = s.wire i := by
  exact List.getD_append _ _ _ _ prior

private theorem wire_append_last (s : Stage) (nodes : List (Nat × Nat)) (phases value : Nat) :
    (Stage.mk nodes phases (s.wires ++ [value])).wire s.wires.length = value := by
  simp [Stage.wire]

private theorem some_wire_mem {s : Stage} {i : Nat} (existsWire : i < s.wires.length) :
    s.wire i ∈ s.wires := by
  rw [Stage.wire, List.getD_eq_getElem _ _ existsWire]
  exact List.getElem_mem _

private theorem extend_image {gs : List Gate} {j i : Nat} {s t : Stage} {g : Gate}
    (tracks : Tracks gs j s) (prior : i < j) (legal : CleanGate (4 + i) g)
    (sameWire : ∀ w < 4 + j, t.wire w = s.wire w)
    (sameNode : ∀ k < s.nodes.length, t.nodes[k]? = s.nodes[k]?)
    (samePhase : ∀ w < 4 + s.nodes.length, phaseAt t.phases w = phaseAt s.phases w)
    (known : GateImage s i g) : GateImage t i g := by
  have atOut := sameWire (4 + i) (by omega)
  have atIn (input : Nat) (member : input ∈ g.inputs) : t.wire input = s.wire input :=
    sameWire input ((legal.lt input member).trans (by omega))
  rcases known with ⟨input, op, ins, direct, out⟩ | ⟨k, pair, a, b, isOr, op, ins, out, entry, phase, reads⟩
  · have earlier := atIn input (by simp [ins])
    exact .neg input op ins (by rwa [earlier]) (by rw [atOut, earlier, out])
  · have inside := (List.getElem?_eq_some_iff.mp entry).1
    have ab := tracks.ordered k pair entry
    refine .binary k pair a b isOr op ins (atOut.trans out) ((sameNode k inside).trans entry)
      ((samePhase (4 + k) (by omega)).trans phase) ?_
    have physicalSame (addr : Nat) (h : baseOf addr < 4 + s.nodes.length) :
        physical t.phases addr isOr = physical s.phases addr isOr := by
      simp only [physical_address, samePhase _ h]
    rw [physicalSame _ (by omega), physicalSame _ (by omega), atIn a (by simp [ins]), atIn b (by simp [ins])]
    exact reads

private theorem append_not_tracks {gs : List Gate} {out j input : Nat} {s : Stage} {g : Gate}
    (least : Least 4 f0 gs out) (tracks : Tracks gs j s) (next : gs[j]? = some g)
    (op : g.op = .not) (ins : g.inputs = [input]) (before : input < 4 + j) :
    Tracks gs (j + 1) (s.appendNot input) := by
  have inputBase := tracks.bound input before
  have positive : signOf (s.wire input) = false := by
    cases neg : signOf (s.wire input)
    · rfl
    obtain ⟨earlier, earlierBound, sameBase⟩ := tracks.direct _ inputBase
    exfalso
    apply least.no_alias f0_varies j (List.getElem?_eq_some_iff.mp next).1 earlier earlierBound
    have same : opposite (s.wire input) = s.wire earlier := by simp [opposite, neg, sameBase]
    intro x
    rw [vl_not gs least.hcl x j g next input op ins, ← tracks.eval input before x,
      ← tracks.eval earlier earlierBound x]
    unfold Stage.value
    rw [← same, opposite_value]
  have old (i : Nat) (prior : i < 4 + j) : (s.appendNot input).wire i = s.wire i :=
    wire_append_old _ _ _ _ _ (by rwa [tracks.size])
  have new : (s.appendNot input).wire (4 + j) = opposite (s.wire input) := by
    rw [← tracks.size]
    exact wire_append_last _ _ _ _
  refine {
    size := ?_
    binaryCount := ?_
    notCount := ?_
    phaseRange := tracks.phaseRange
    ordered := tracks.ordered
    raw := ?_
    bound := ?_
    direct := ?_
    eval := ?_
    operands := ?_
    images := ?_ }
  · simp [Stage.appendNot, tracks.size, Nat.add_assoc]
  · simp [Stage.appendNot, take_next next, tracks.binaryCount, nonNot, op]
  · simp [Stage.appendNot, take_next next, tracks.notCount, isNot, op, positive]
  · intro i raw
    rw [old i (by omega), tracks.raw i raw]
  · intro i valid
    by_cases prior : i < 4 + j
    · rw [old i prior]
      exact tracks.bound i prior
    · have last : i = 4 + j := by omega
      rw [last, new, base_opposite]
      exact inputBase
  · intro w valid
    obtain ⟨i, prior, eq⟩ := tracks.direct w valid
    exact ⟨i, by omega, (old i prior).trans eq⟩
  · intro i valid x
    by_cases prior : i < 4 + j
    · change physicalValue (aigSignals s.nodes x) s.phases ((s.appendNot input).wire i) = vl gs x i
      rw [old i prior]
      exact tracks.eval i prior x
    · have last : i = 4 + j := by omega
      subst i
      rw [Stage.value, new]
      change physicalValue (aigSignals s.nodes x) s.phases (opposite (s.wire input)) = _
      rw [opposite_value, ← Stage.value, tracks.eval input before x, vl_not gs least.hcl x j g next input op ins]
  · intro i p pair
    obtain ⟨hl, hr⟩ := tracks.operands i p pair
    exact ⟨List.mem_append_left _ hl, List.mem_append_left _ hr⟩
  · intro i valid g' entry
    by_cases prior : i < j
    · exact extend_image tracks prior (least.hcl i g' entry) old (fun _ _ => rfl) (fun _ _ => rfl)
        (tracks.images i prior g' entry)
    · have last : i = j := by omega
      subst i
      have same : g' = g := Option.some.inj (entry.symm.trans next)
      subst g'
      exact .neg input op ins (by rwa [old input before]) (by rw [new, old input before])

private theorem physical_add_phase (phases i address : Nat) (newMode oldMode : Bool)
    (bound : baseOf address < 4 + i) :
    physical (addPhase phases i newMode) address oldMode = physical phases address oldMode := by
  simp only [physical_address, add_phase_earlier phases i (baseOf address) newMode bound]

private theorem binary_value {gs : List Gate} {j a b : Nat} {g : Gate} {isOr : Bool}
    (clean : CleanL 4 gs) (next : gs[j]? = some g) (x : Fin 4 → Bool)
    (op : g.op = if isOr then .or else .and) (ins : g.inputs = [a, b]) :
    vl gs x (4 + j) = ordinaryBinary isOr (vl gs x a) (vl gs x b) := by
  rw [vl_gate gs clean x j g next, op, ins]
  cases isOr <;> simp [GateOp.eval, ordinaryBinary]

private theorem binary_distinct {gs : List Gate} {out j a b : Nat} {s : Stage} {g : Gate} {isOr : Bool}
    (least : Least 4 f0 gs out) (tracks : Tracks gs j s) (next : gs[j]? = some g)
    (op : g.op = if isOr then .or else .and) (ins : g.inputs = [a, b])
    (earlierA : a < 4 + j) (earlierB : b < 4 + j) : baseOf (s.wire a) ≠ baseOf (s.wire b) := by
  intro sameBase
  have live := (List.getElem?_eq_some_iff.mp next).1
  by_cases sameSign : signOf (s.wire a) = signOf (s.wire b)
  · have sameWire := equal_address_of_equal_bits sameBase sameSign
    apply least.no_alias f0_varies j live a earlierA
    intro x
    have sameValue : vl gs x b = vl gs x a := by
      rw [← tracks.eval b earlierB x, ← tracks.eval a earlierA x, Stage.value, Stage.value, sameWire]
    rw [binary_value least.hcl next x op ins, sameValue]
    cases isOr <;> simp [ordinaryBinary]
  · have oppositeWire := opposite_address_of_different_bits sameBase sameSign
    apply least.no_const f0_varies j live isOr
    intro x
    have oppositeValue : vl gs x b = !vl gs x a := by
      rw [← tracks.eval b earlierB x, ← tracks.eval a earlierA x, Stage.value, Stage.value,
        ← oppositeWire, opposite_value]
    rw [binary_value least.hcl next x op ins, oppositeValue]
    cases isOr <;> cases vl gs x a <;> rfl

private theorem append_binary_tracks {gs : List Gate} {out j a b : Nat} {s : Stage} {g : Gate}
    {isOr : Bool} (least : Least 4 f0 gs out) (tracks : Tracks gs j s) (next : gs[j]? = some g)
    (op : g.op = if isOr then .or else .and) (ins : g.inputs = [a, b])
    (earlierA : a < 4 + j) (earlierB : b < 4 + j) :
    Tracks gs (j + 1) (s.appendBinary isOr a b) := by
  let pair := s.inputsOf isOr a b
  let t := s.appendBinary isOr a b
  let nextAddress := addressOf (4 + s.nodes.length) false
  change Tracks gs (j + 1) t
  have leftBound := tracks.bound a earlierA
  have rightBound := tracks.bound b earlierB
  have length : t.nodes.length = s.nodes.length + 1 := by simp [t, Stage.appendBinary]
  have old (i : Nat) (prior : i < 4 + j) : t.wire i = s.wire i :=
    wire_append_old _ _ _ _ _ (by rwa [tracks.size])
  have new : t.wire (4 + j) = nextAddress := by
    rw [← tracks.size]
    exact wire_append_last _ _ _ _
  have oldNode (k : Nat) (prior : k < s.nodes.length) : t.nodes[k]? = s.nodes[k]? := by
    exact List.getElem?_append_left prior
  have newNode : t.nodes[s.nodes.length]? = some pair := by
    simp [t, Stage.appendBinary, pair]
  have nodeCases (k : Nat) (p : Nat × Nat) (hk : t.nodes[k]? = some p) :
      (k < s.nodes.length ∧ s.nodes[k]? = some p) ∨ (k = s.nodes.length ∧ p = pair) := by
    by_cases prior : k < s.nodes.length
    · exact Or.inl ⟨prior, (oldNode k prior).symm.trans hk⟩
    · have valid := (List.getElem?_eq_some_iff.mp hk).1
      have last : k = s.nodes.length := by omega
      subst k
      exact Or.inr ⟨rfl, Option.some.inj (hk.symm.trans newNode)⟩
  refine {
    size := ?_
    binaryCount := ?_
    notCount := ?_
    phaseRange := ?_
    ordered := ?_
    raw := ?_
    bound := ?_
    direct := ?_
    eval := ?_
    operands := ?_
    images := ?_ }
  · simp [t, Stage.appendBinary, tracks.size, Nat.add_assoc]
  · cases isOr <;> simp [length, tracks.binaryCount, take_next next, nonNot, op]
  · cases isOr <;> simp [t, Stage.appendBinary, tracks.notCount, take_next next, isNot, op]
  · rw [length]
    exact add_phase_bound tracks.phaseRange isOr
  · intro k p present
    rcases nodeCases k p present with ⟨_, previous⟩ | ⟨rfl, rfl⟩
    · exact tracks.ordered k p previous
    unfold pair Stage.inputsOf
    refine ⟨sorted_order _ _ (by simpa using binary_distinct least tracks next op ins earlierA earlierB), ?_⟩
    exact (sorted_preserves _ _ (fun v => baseOf v < 4 + s.nodes.length)
      (by simpa using leftBound) (by simpa using rightBound)).2
  · intro i raw
    rw [old i (by omega), tracks.raw i raw]
  · intro i existsWire
    by_cases prior : i < 4 + j
    · rw [old i prior, length]
      have shape := tracks.bound i prior
      omega
    · have last : i = 4 + j := by omega
      rw [last, new, length]
      simp [nextAddress]
  · intro wire existsWire
    by_cases prior : wire < 4 + s.nodes.length
    · obtain ⟨i, previous, eq⟩ := tracks.direct wire prior
      exact ⟨i, by omega, (old i previous).trans eq⟩
    · have last : wire = 4 + s.nodes.length := by omega
      exact ⟨4 + j, by omega, by rwa [last]⟩
  · intro i existsWire x
    by_cases prior : i < 4 + j
    · change physicalValue (aigSignals (s.nodes ++ [pair]) x) (addPhase s.phases s.nodes.length isOr)
        (t.wire i) = vl gs x i
      rw [old i prior, value_push_old _ _ _ _ _ _ (tracks.bound i prior)]
      exact tracks.eval i prior x
    · have last : i = 4 + j := by omega
      subst i
      change physicalValue (aigSignals (s.nodes ++ [pair]) x) (addPhase s.phases s.nodes.length isOr)
        (t.wire (4 + j)) = vl gs x (4 + j)
      have value := value_push_new s.nodes x s.phases (s.wire a) (s.wire b) isOr tracks.phaseRange
      change physicalValue (aigSignals (s.nodes ++ [pair]) x) (addPhase s.phases s.nodes.length isOr)
        nextAddress = ordinaryBinary isOr (s.value x a) (s.value x b) at value
      rw [new, value, tracks.eval a earlierA x, tracks.eval b earlierB x, binary_value least.hcl next x op ins]
  · intro k p present
    change physical (addPhase s.phases s.nodes.length isOr) p.1
        (phaseAt (addPhase s.phases s.nodes.length isOr) (4 + k)) ∈ s.wires ++ [nextAddress] ∧
      physical (addPhase s.phases s.nodes.length isOr) p.2
        (phaseAt (addPhase s.phases s.nodes.length isOr) (4 + k)) ∈ s.wires ++ [nextAddress]
    rcases nodeCases k p present with ⟨prior, previous⟩ | ⟨rfl, rfl⟩
    · have earlier : 4 + k < 4 + s.nodes.length := by omega
      rw [add_phase_earlier _ _ _ _ earlier]
      obtain ⟨o₁, o₂⟩ := tracks.ordered k p previous
      rw [physical_add_phase _ _ p.1 _ _ (by omega), physical_add_phase _ _ p.2 _ _ (by omega)]
      obtain ⟨left, right⟩ := tracks.operands k p previous
      exact ⟨List.mem_append_left _ left, List.mem_append_left _ right⟩
    · rw [add_phase_here tracks.phaseRange]
      have left : physical s.phases (physical s.phases (s.wire a) isOr) isOr ∈ s.wires := by
        rw [physical_involutive]
        exact some_wire_mem (by rwa [tracks.size])
      have right : physical s.phases (physical s.phases (s.wire b) isOr) isOr ∈ s.wires := by
        rw [physical_involutive]
        exact some_wire_mem (by rwa [tracks.size])
      have stable (wire : Nat) (h : baseOf wire < 4 + s.nodes.length)
          (read : physical s.phases wire isOr ∈ s.wires) :
          physical (addPhase s.phases s.nodes.length isOr) wire isOr ∈ s.wires ++ [nextAddress] := by
        rw [physical_add_phase _ _ _ _ _ h]
        exact List.mem_append_left _ read
      exact sorted_preserves (physical s.phases (s.wire a) isOr) (physical s.phases (s.wire b) isOr)
        (fun w => physical (addPhase s.phases s.nodes.length isOr) w isOr ∈ s.wires ++ [nextAddress])
        (stable _ (by simpa using leftBound) left)
        (stable _ (by simpa using rightBound) right)
  · intro i valid g' entry
    by_cases prior : i < j
    · exact extend_image tracks prior (least.hcl i g' entry) old oldNode
        (add_phase_earlier s.phases s.nodes.length · isOr) (tracks.images i prior g' entry)
    · have last : i = j := by omega
      subst i
      have same : g' = g := Option.some.inj (entry.symm.trans next)
      subst g'
      refine .binary s.nodes.length pair a b isOr op ins new newNode (add_phase_here tracks.phaseRange isOr) ?_
      rw [old a earlierA, old b earlierB]
      unfold pair Stage.inputsOf sortedOperands
      have left : physical t.phases (physical s.phases (s.wire a) isOr) isOr = s.wire a := by
        rw [show t.phases = addPhase s.phases s.nodes.length isOr from rfl,
          physical_add_phase _ _ _ _ _ (by simpa using leftBound), physical_involutive]
      have right : physical t.phases (physical s.phases (s.wire b) isOr) isOr = s.wire b := by
        rw [show t.phases = addPhase s.phases s.nodes.length isOr from rfl,
          physical_add_phase _ _ _ _ _ (by simpa using rightBound), physical_involutive]
      split
      · exact Or.inl ⟨left, right⟩
      · exact Or.inr ⟨right, left⟩

private theorem tracks_exists {gs : List Gate} {out : Nat} (least : Least 4 f0 gs out) :
    ∀ j ≤ gs.length, ∃ s, Tracks gs j s := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨_, initial_tracks gs⟩
  | succ j ih =>
    intro remaining
    obtain ⟨s, tracks⟩ := ih (by omega)
    have present : j < gs.length := by omega
    let g := gs[j]
    have next : gs[j]? = some g := List.getElem?_eq_getElem present
    rcases least.hcl j g next with ⟨op, input, before, ins⟩ | ⟨op | op, a, b, beforeA, beforeB, ins⟩
    · exact ⟨_, append_not_tracks least tracks next op ins before⟩
    · exact ⟨_, append_binary_tracks (isOr := false) least tracks next op ins beforeA beforeB⟩
    · exact ⟨_, append_binary_tracks (isOr := true) least tracks next op ins beforeA beforeB⟩

private theorem final_tracks {pre : List Gate} {last : Gate}
    (least : Least 4 f0 (pre ++ [last]) (4 + pre.length))
    (notBudget : (pre ++ [last]).countP isNot ≤ 2) :
    ∃ s, Tracks (pre ++ [last]) (pre.length + 1) s ∧
      s.wire (4 + pre.length) = addressOf (3 + s.nodes.length) false := by
  obtain ⟨s, tracks⟩ := tracks_exists least pre.length (by simp)
  have next : (pre ++ [last])[pre.length]? = some last := by simp
  have finish (isOr : Bool) (op : last.op = if isOr then .or else .and)
      (a b : Nat) (beforeA : a < 4 + pre.length) (beforeB : b < 4 + pre.length)
      (ins : last.inputs = [a, b]) :
      ∃ t, Tracks (pre ++ [last]) (pre.length + 1) t ∧
        t.wire (4 + pre.length) = addressOf (3 + t.nodes.length) false := by
    refine ⟨s.appendBinary isOr a b, append_binary_tracks least tracks next op ins beforeA beforeB, ?_⟩
    have new := wire_append_last s (s.nodes ++ [s.inputsOf isOr a b])
      (addPhase s.phases s.nodes.length isOr) (addressOf (4 + s.nodes.length) false)
    rw [tracks.size] at new
    have index : 3 + (s.nodes.length + 1) = 4 + s.nodes.length := by omega
    simpa only [Stage.appendBinary, List.length_append, List.length_singleton, index] using new
  rcases least.hcl pre.length last next with ⟨op, _, _, _⟩ | ⟨op | op, a, b, beforeA, beforeB, ins⟩
  · have fits : FanInTwo ⟨pre ++ [last], 4 + pre.length⟩ := fun gate mem =>
      (clean_nok 4 _ least.hcl gate mem).1
    rcases L127557.last_gate_binary pre last fits least.hev notBudget with h | h <;> simp_all
  · exact finish false op a b beforeA beforeB ins
  · exact finish true op a b beforeA beforeB ins

private def markInverse (bits address : Nat) : Nat :=
  if signOf address then bits ||| (1 <<< baseOf address) else bits

private def InversesPresent (wires : List Nat) (bits : Nat) : Prop :=
  ∀ b, bits.testBit b = true → addressOf b true ∈ wires

private theorem mark_preserves {wires : List Nat} {bits address : Nat}
    (old : InversesPresent wires bits) (existsWire : address ∈ wires) :
    InversesPresent wires (markInverse bits address) := by
  intro b marked
  unfold markInverse at marked
  by_cases negative : signOf address = true
  · rw [ite_eq_left negative, Nat.testBit_or] at marked
    rcases Bool.or_eq_true_iff.mp marked with prev | now
    · exact old b prev
    have eq : baseOf address = b := by simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using now
    have addressEq : addressOf b true = address := by
      calc
        _ = addressOf (baseOf address) (signOf address) := by rw [eq, negative]
        _ = _ := address_split address
    rwa [addressEq]
  · rw [ite_eq_right negative] at marked
    exact old b marked

private def markAtGate (phases bits : Nat) : (Nat × Nat) × Nat → Nat
  | ((left, right), index) =>
    let isOr := phases.testBit index
    markInverse (markInverse bits (physical phases left isOr)) (physical phases right isOr)

private theorem mark_keeps {bits address i : Nat} (marked : bits.testBit i = true) :
    (markInverse bits address).testBit i = true := by
  unfold markInverse
  split
  · rw [Nat.testBit_or, marked]
    rfl
  · exact marked

private theorem mark_adds {bits address : Nat} (negative : signOf address = true) :
    (markInverse bits address).testBit (baseOf address) = true := by
  simp [markInverse, negative, Nat.shiftLeft_eq, Nat.testBit_two_pow_self]

private theorem mark_gate_keeps {phases bits i : Nat} (g : (Nat × Nat) × Nat)
    (marked : bits.testBit i = true) : (markAtGate phases bits g).testBit i = true := by
  obtain ⟨⟨a, b⟩, j⟩ := g
  exact mark_keeps (mark_keeps marked)

private theorem fold_marks_keep {phases i : Nat} (gates : List ((Nat × Nat) × Nat))
    (bits : Nat) (marked : bits.testBit i = true) :
    (gates.foldl (markAtGate phases) bits).testBit i = true := by
  induction gates generalizing bits with
  | nil => exact marked
  | cons g rest ih => exact ih _ (mark_gate_keeps g marked)

private theorem fold_marks_add {phases i : Nat} (gates : List ((Nat × Nat) × Nat))
    (bits : Nat) (g : (Nat × Nat) × Nat) (member : g ∈ gates)
    (marks : ∀ b, (markAtGate phases b g).testBit i = true) :
    (gates.foldl (markAtGate phases) bits).testBit i = true := by
  induction gates generalizing bits with
  | nil => contradiction
  | cons head rest ih =>
    rcases List.mem_cons.mp member with rfl | prior
    · exact fold_marks_keep rest _ (marks bits)
    · exact ih _ prior

private theorem phase_index (phases i : Nat) : phaseAt phases (4 + i) = phases.testBit i := by
  simp [phaseAt, show 4 ≤ 4 + i by omega, show 4 + i - 4 = i by omega]

private theorem fold_marks_preserves {wires : List Nat} (phases : Nat)
    (gates : List ((Nat × Nat) × Nat)) (bits : Nat) (old : InversesPresent wires bits)
    (uses : ∀ g ∈ gates, physical phases g.1.1 (phases.testBit g.2) ∈ wires ∧
      physical phases g.1.2 (phases.testBit g.2) ∈ wires) :
    InversesPresent wires (gates.foldl (markAtGate phases) bits) := by
  induction gates generalizing bits with
  | nil => exact old
  | cons gate rest ih =>
    obtain ⟨left, right⟩ := uses gate (by simp)
    exact ih _ (mark_preserves (mark_preserves old left) right)
      (fun g hg => uses g (List.mem_cons_of_mem _ hg))

private theorem inverted_backed {gs : List Gate} {j : Nat} {s : Stage} (tracks : Tracks gs j s)
    (flip : Bool) (existsOutput : output ⟨flip, s.nodes⟩ s.phases ∈ s.wires) :
    InversesPresent s.wires (inverted ⟨flip, s.nodes⟩ s.phases) := by
  have seed : InversesPresent s.wires 0 := by simp [InversesPresent]
  have uses (g : (Nat × Nat) × Nat) (hg : g ∈ s.nodes.zipIdx) :
      physical s.phases g.1.1 (s.phases.testBit g.2) ∈ s.wires ∧
      physical s.phases g.1.2 (s.phases.testBit g.2) ∈ s.wires := by
    rw [← phase_index]
    exact tracks.operands g.2 g.1 (List.mem_zipIdx_iff_getElem?.mp hg)
  exact fold_marks_preserves s.phases s.nodes.zipIdx _ (mark_preserves seed existsOutput) uses

private theorem used_inverse {gs : List Gate} {out i : Nat} {s : Stage}
    (least : Least 4 f0 gs out) (tracks : Tracks gs gs.length s)
    (positiveOut : signOf (s.wire out) = false) (valid : i < 4 + gs.length)
    (negative : signOf (s.wire i) = true) (flip : Bool) :
    (inverted ⟨flip, s.nodes⟩ s.phases).testBit (baseOf (s.wire i)) = true := by
  have computed : 4 ≤ i := by
    by_contra! raw
    rw [tracks.raw i raw, sign_address] at negative
    contradiction
  have neOut : out ≠ i := by
    intro same
    rw [same, negative] at positiveOut
    contradiction
  have index : 4 + (i - 4) = i := by omega
  obtain ⟨next, _, g, entry, consumes⟩ := least.live f0_varies (i - 4) (by omega) (by simpa only [index] using neOut)
  have nextValid := (List.getElem?_eq_some_iff.mp entry).1
  rw [index] at consumes
  rcases tracks.images next nextValid g entry with
    ⟨k, op, inputs, direct, outEq⟩ | ⟨k, pair, a, b, isOr, _, inputs, _, node, phase, reads⟩
  · have same : i = k := by simpa [inputs] using consumes
    rw [← same, negative] at direct
    contradiction
  · have input : i = a ∨ i = b := by simpa [inputs] using consumes
    have mentioned : physical s.phases pair.1 isOr = s.wire i ∨
        physical s.phases pair.2 isOr = s.wire i := by
      rcases reads with ⟨left, right⟩ | ⟨left, right⟩ <;> rcases input with rfl | rfl
      · exact Or.inl left
      · exact Or.inr right
      · exact Or.inr right
      · exact Or.inl left
    have inZip : (pair, k) ∈ s.nodes.zipIdx := List.mem_zipIdx_iff_getElem?.mpr node
    have strong (bits : Nat) : (markAtGate s.phases bits (pair, k)).testBit (baseOf (s.wire i)) = true := by
      rcases pair with ⟨l, r⟩
      have mode := (phase_index s.phases k).symm.trans phase
      simp only [markAtGate, mode]
      rcases mentioned with left | right
      · rw [left]
        exact mark_keeps (mark_adds negative)
      · rw [right]
        exact mark_adds negative
    exact fold_marks_add s.nodes.zipIdx _ (pair, k) inZip strong

private theorem addresses_distinct {gs : List Gate} {out a b : Nat} {s : Stage}
    (least : Least 4 f0 gs out) (tracks : Tracks gs gs.length s)
    (ordered : a < b) (inside : b < 4 + gs.length) : s.wire a ≠ s.wire b := by
  intro same
  by_cases raw : b < 4
  · have eq := congrArg baseOf same
    rw [tracks.raw a (ordered.trans raw), tracks.raw b raw, base_address, base_address] at eq
    omega
  · have compute : 4 + (b - 4) = b := by omega
    apply least.no_alias f0_varies (b - 4) (by omega) a (by omega)
    intro x
    rw [compute, ← tracks.eval b inside x, ← tracks.eval a (ordered.trans inside) x]
    simp only [Stage.value, same]

private theorem addresses_injective {gs : List Gate} {out a b : Nat} {s : Stage}
    (least : Least 4 f0 gs out) (tracks : Tracks gs gs.length s)
    (ha : a < 4 + gs.length) (hb : b < 4 + gs.length) (same : s.wire a = s.wire b) : a = b := by
  rcases lt_trichotomy a b with lt | eq | gt
  · exact (addresses_distinct least tracks lt hb same).elim
  · exact eq
  · exact (addresses_distinct least tracks gt ha same.symm).elim

private theorem invert_budget {wires : List Nat} {bits : Nat}
    (backed : InversesPresent wires bits) (count : wires.countP signOf ≤ 2) :
    ((List.range 11).filter bits.testBit).length ≤ 2 := by
  let needed := (List.range 11).filter bits.testBit
  let sources := (wires.filter signOf).toFinset
  have covered : needed.toFinset ⊆ sources.image baseOf := by
    intro n hn
    have present := List.mem_toFinset.mp hn
    have neg := backed n (List.mem_filter.mp present).2
    exact Finset.mem_image.mpr ⟨addressOf n true,
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨neg, by simp⟩), by simp⟩
  have length : needed.toFinset.card = needed.length :=
    List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  have upper : sources.card ≤ 2 := by
    calc
      sources.card ≤ (wires.filter signOf).length := List.toFinset_card_le (wires.filter signOf)
      _ = wires.countP signOf := List.countP_eq_length_filter.symm
      _ ≤ 2 := count
  rw [← length]
  exact (Finset.card_le_card covered).trans (Finset.card_image_le.trans upper)

private theorem stage_of_minimum {C : Circuit} (least : Least 4 f0 C.gates C.output)
    (size : C.gates.length = 9) (last : C.output = 12) (notBudget : C.gates.countP isNot ≤ 2) :
    ∃ s, Tracks C.gates C.gates.length s ∧
      s.wire C.output = addressOf (3 + s.nodes.length) false := by
  have nonempty : C.gates ≠ [] := by intro h; simp [h] at size
  let pre := C.gates.dropLast
  let g := C.gates.getLast nonempty
  have total : pre ++ [g] = C.gates := List.dropLast_concat_getLast nonempty
  have length : C.gates.length = pre.length + 1 := by simp [← total]
  have outEq : C.output = 4 + pre.length := by omega
  have preLeast : Least 4 f0 (pre ++ [g]) (4 + pre.length) := by
    simpa only [total, ← outEq] using least
  obtain ⟨s, tracks, eq⟩ := final_tracks preLeast (total ▸ notBudget)
  exact ⟨s, by simpa only [total, ← length] using tracks, outEq ▸ eq⟩

private theorem assemble_admissible {C : Circuit} {s : Stage} (least : Least 4 f0 C.gates C.output)
    (size : C.gates.length = 9) (last : C.output = 12)
    (counts : C.gates.countP nonNot = 7 ∧ C.gates.countP isNot = 2)
    (tracks : Tracks C.gates C.gates.length s)
    (address : s.wire C.output = addressOf (3 + s.nodes.length) false) :
    let p : Projection := ⟨phaseAt s.phases 10, s.nodes⟩
    Admissible p s.phases ∧ output p s.phases = s.wire C.output := by
  obtain ⟨binaryCount, notCount⟩ := counts
  have length : s.nodes.length = 7 := by simpa using tracks.binaryCount.trans (by simpa using binaryCount)
  have inversions : s.wires.countP signOf = 2 := by simpa using tracks.notCount.trans (by simpa using notCount)
  let p : Projection := ⟨phaseAt s.phases 10, s.nodes⟩
  have resultAddress : output p s.phases = s.wire C.output := by
    rw [address, length]
    change physical s.phases (addressOf 10 (phaseAt s.phases 10)) false = addressOf 10 false
    rw [physical_address, base_address, sign_address]
    cases phaseAt s.phases 10 <;> rfl
  have existsOutput : output p s.phases ∈ s.wires := by
    rw [resultAddress]
    apply some_wire_mem
    rw [tracks.size, size, last]
    decide
  have correct (x : Fin 4 → Bool) : evalAig p x = s.value x C.output := by
    unfold evalAig Stage.value physicalValue
    rw [← resultAddress]
    change readLiteral (aigSignals s.nodes x) (2 * (3 + s.nodes.length) + p.flip.toNat) =
      readLiteral (aigSignals s.nodes x) (physical s.phases (physical s.phases (20 + p.flip.toNat) false) false)
    rw [physical_involutive, length]
  refine ⟨⟨length, ?_, ?_, invert_budget (inverted_backed tracks p.flip existsOutput) (by omega), ?_⟩,
    resultAddress⟩
  · intro j a b gate
    exact tracks.ordered j (a, b) gate
  · simpa [length] using tracks.phaseRange
  · intro x
    rw [correct, tracks.eval C.output (by omega : C.output < 4 + C.gates.length) x]
    exact least.hev x

theorem admissible_of_minimum {C : Circuit} (least : Least 4 (core) C.gates C.output)
    (size : C.gates.length = 9) (last : C.output = 12)
    (counts : C.gates.countP nonNot = 7 ∧ C.gates.countP isNot = 2) :
    ∃ (p : Projection) (phases : Nat), Admissible p phases ∧ (output p phases) % 2 = 0 := by
  have notBudget : C.gates.countP isNot ≤ 2 := counts.2.le
  obtain ⟨s, tracks, address⟩ := stage_of_minimum least size last notBudget
  obtain ⟨valid, eq⟩ := assemble_admissible least size last counts tracks address
  refine ⟨⟨phaseAt s.phases 10, s.nodes⟩, s.phases, valid, ?_⟩
  rw [eq, address]
  simp [addressOf]

end L127557.Aig

namespace L127557

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open ReaderSupport.Readers
open L126597.CircuitMasks (nonNot)
open L126597.NotLower (isNot)

theorem lower_core_of_aig
    (binaryFloor : ∀ C : Circuit, FanInTwo C →
      (∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = core x) →
      7 ≤ C.gates.countP nonNot)
    (excluded : ∀ p phases, Aig.Admissible p phases → Aig.output p phases % 2 = 0 → False) :
    ∀ s, HasCircuitSize 4 core s → 10 ≤ s := by
  intro s fits
  by_contra! small
  have varies : ∃ x y : Fin 4 → Bool, core x ≠ core y :=
    ⟨fun _ => false, fun i => (8 : Nat).testBit i.val, by decide⟩
  obtain ⟨gs, out, least, size⟩ := exists_least 4 core s varies fits
  let candidate : Circuit := ⟨gs, out⟩
  have legal : FanInTwo candidate := fun g part => (clean_nok 4 gs least.hcl g part).1
  have evaluates : ∀ x : Fin 4 → Bool, candidate.eval (List.ofFn x) = core x := least.hev
  have within : candidate.size ≤ 9 := by change gs.length ≤ 9; omega
  have counts := nine_gate_counts candidate legal evaluates within (binaryFloor candidate legal evaluates)
  have partition := L126597.Leaf8.gate_partition candidate
  change gs.length = gs.countP isNot + gs.countP nonNot at partition
  change gs.countP nonNot = 7 ∧ gs.countP isNot = 2 at counts
  have length : gs.length = 9 := by omega
  have last := least.output_at_end varies (by omega)
  have output : candidate.output = 12 := by change out = 12; omega
  obtain ⟨p, phases, admits, positive⟩ := Aig.admissible_of_minimum (C := candidate) least
    length output counts
  exact excluded p phases admits positive

theorem exact_size_of_aig
    (binaryFloor : ∀ C : Circuit, FanInTwo C →
      (∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = core x) →
      7 ≤ C.gates.countP nonNot)
    (excluded : ∀ p phases, Aig.Admissible p phases → Aig.output p phases % 2 = 0 → False) :
    HasCircuitSize 6 original 12 ∧ ∀ s, HasCircuitSize 6 original s → 12 ≤ s :=
  ⟨upper, lower_from_core (lower_core_of_aig binaryFloor excluded)⟩

end L127557

namespace L127557.Aig.BinaryOrder

open PEqualNP.MetaComplexity

structure Logical (p : Projection) : Prop where
  length : p.nodes.length = 7
  ordered : ∀ j l r, p.nodes[j]? = some (l, r) → l / 2 < r / 2 ∧ r / 2 < 4 + j
  computes : ∀ x : Fin 4 → Bool, evalAig p x = (0x35ec : Nat).testBit (tableIndex x)

theorem Logical.ofAdmissible {p : Projection} {phases : Nat} (ok : Admissible p phases) : Logical p :=
  ⟨ok.length, ok.ordered, ok.computes⟩

def nodeAt (p : Projection) (i : Nat) : Nat × Nat := p.nodes[i]?.getD (0, 0)

def key (p : Nat × Nat) : Nat := 32 * p.2 + p.1

def FrontOrdered (p : Projection) : Prop :=
  ∀ j < 3, key (nodeAt p j) ≤ key (nodeAt p (j + 1))

end L127557.Aig.BinaryOrder

namespace L127557.Aig.BinaryOrder

private def transpose (first index : Nat) : Nat :=
  if index = first then first + 1 else if index = first + 1 then first else index

@[simp] private theorem transpose_self (first : Nat) : transpose first first = first + 1 := by
  simp [transpose]

@[simp] private theorem transpose_next (first : Nat) : transpose first (first + 1) = first := by
  simp [transpose]

private theorem transpose_fixed {first index : Nat} (a : index ≠ first) (b : index ≠ first + 1) :
    transpose first index = index := by simp [transpose, a, b]

private theorem transpose_early {first index : Nat} (early : index < first) : transpose first index = index :=
  transpose_fixed (by omega) (by omega)

@[simp] private theorem transpose_twice (first index : Nat) : transpose first (transpose first index) = index := by
  by_cases a : index = first
  · subst index
    simp
  by_cases b : index = first + 1
  · subst index
    simp
  simp [transpose_fixed a b]

private theorem transpose_injective (first : Nat) : Function.Injective (transpose first) := by
  intro a b same
  simpa only [transpose_twice] using congrArg (transpose first) same

private theorem transpose_bound {first index limit : Nat} (swapped : first + 1 < limit) (valid : index < limit) :
    transpose first index < limit := by
  unfold transpose
  split_ifs <;> omega

private theorem transpose_wire (cut i : Nat) : transpose (4 + cut) (4 + i) = 4 + transpose cut i := by
  unfold transpose
  by_cases left : i = cut
  · subst i
    simp [Nat.add_assoc]
  by_cases right : i = cut + 1
  · subst i
    simp [Nat.add_assoc]
  have sameSecond : 4 + i ≠ 4 + cut + 1 := by omega
  simp [left, right, sameSecond]

private def moveLiteral (cut literal : Nat) : Nat :=
  2 * transpose (4 + cut) (literal / 2) + literal % 2

@[simp] private theorem move_base (cut literal : Nat) :
    moveLiteral cut literal / 2 = transpose (4 + cut) (literal / 2) := by
  unfold moveLiteral
  omega

@[simp] private theorem move_sign (cut literal : Nat) : moveLiteral cut literal % 2 = literal % 2 := by
  unfold moveLiteral
  omega

private theorem move_early {cut literal : Nat} (early : literal / 2 < 4 + cut) : moveLiteral cut literal = literal := by
  unfold moveLiteral
  rw [transpose_early early]
  omega

@[simp] private theorem move_twice (cut literal : Nat) : moveLiteral cut (moveLiteral cut literal) = literal := by
  unfold moveLiteral at *
  have base := move_base cut literal
  have sign := move_sign cut literal
  unfold moveLiteral at base sign
  rw [base, sign, transpose_twice]
  omega

private def reorderPair (a b : Nat) : Nat × Nat := if a / 2 < b / 2 then (a, b) else (b, a)

private def movePair (cut : Nat) (p : Nat × Nat) : Nat × Nat :=
  reorderPair (moveLiteral cut p.1) (moveLiteral cut p.2)

private theorem move_pair_early {cut : Nat} {p : Nat × Nat}
    (distinct : p.1 / 2 < p.2 / 2) (early : p.2 / 2 < 4 + cut) : movePair cut p = p := by
  rcases p with ⟨a, b⟩
  simp [movePair, reorderPair, move_early (distinct.trans early), move_early early, distinct]

private theorem move_pair_twice {cut : Nat} {p : Nat × Nat} (ordered : p.1 / 2 < p.2 / 2) :
    movePair cut (movePair cut p) = p := by
  obtain ⟨a, b⟩ := p
  change movePair cut (reorderPair (moveLiteral cut a) (moveLiteral cut b)) = (a, b)
  unfold reorderPair
  split
  · change reorderPair (moveLiteral cut (moveLiteral cut a)) (moveLiteral cut (moveLiteral cut b)) = (a, b)
    simp only [move_twice]
    exact ite_eq_left ordered
  · change reorderPair (moveLiteral cut (moveLiteral cut b)) (moveLiteral cut (moveLiteral cut a)) = (a, b)
    simp only [move_twice]
    exact ite_eq_right (show ¬ b / 2 < a / 2 by omega)

def exchange (p : Projection) (cut : Nat) : Projection :=
  ⟨p.flip, (List.range 7).map fun i => movePair cut (nodeAt p (transpose cut i))⟩

@[simp] theorem exchange_length (p : Projection) (cut : Nat) : (exchange p cut).nodes.length = 7 := by
  simp [exchange]

private theorem exchange_at (p : Projection) (cut i : Nat) (valid : i < 7) :
    nodeAt (exchange p cut) i = movePair cut (nodeAt p (transpose cut i)) := by
  simp [exchange, nodeAt, valid]

theorem at_exists {p : Projection} (length : p.nodes.length = 7) {i : Nat} (valid : i < 7) :
    p.nodes[i]? = some (nodeAt p i) := by
  have hi : i < p.nodes.length := by omega
  rw [nodeAt, List.getElem?_eq_getElem hi]
  rfl

theorem Logical.ports {p : Projection} (ok : Logical p) {i : Nat} (valid : i < 7) :
    (nodeAt p i).1 / 2 < (nodeAt p i).2 / 2 ∧ (nodeAt p i).2 / 2 < 4 + i := by
  exact ok.ordered i _ _ (at_exists ok.length valid)

def Independent (p : Projection) (cut : Nat) : Prop := (nodeAt p (cut + 1)).2 / 2 < 4 + cut

theorem independent_of_decrease {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3)
    (decrease : key (nodeAt p (cut + 1)) < key (nodeAt p cut)) : Independent p cut := by
  have earlier := (ok.ports (by omega : cut < 7))
  have later := (ok.ports (by omega : cut + 1 < 7))
  unfold key at decrease
  unfold Independent
  omega

private theorem input_before {p : Projection} (ok : Logical p) {cut i a : Nat}
    (firstFour : cut < 3) (valid : i < 7) (independent : Independent p cut)
    (source : a ≤ (nodeAt p (transpose cut i)).2 / 2) : transpose (4 + cut) a < 4 + i := by
  by_cases atFirst : i = cut
  · subst i
    rw [transpose_self] at source
    have early : a < 4 + cut := source.trans_lt independent
    rwa [transpose_early early]
  by_cases atSecond : i = cut + 1
  · subst i
    rw [transpose_next] at source
    have early : a < 4 + cut := source.trans_lt (ok.ports (by omega : cut < 7)).2
    rw [transpose_early early]
    omega
  rw [transpose_fixed atFirst atSecond] at source
  have before : a < 4 + i := source.trans_lt (ok.ports valid).2
  by_cases early : i < cut
  · rwa [transpose_early (show a < 4 + cut by omega)]
  · exact transpose_bound (by omega) before

private theorem exchange_ports {p : Projection} (ok : Logical p) {cut i : Nat}
    (firstFour : cut < 3) (valid : i < 7) (independent : Independent p cut) :
    (nodeAt (exchange p cut) i).1 / 2 < (nodeAt (exchange p cut) i).2 / 2 ∧
      (nodeAt (exchange p cut) i).2 / 2 < 4 + i := by
  let old := nodeAt p (transpose cut i)
  have ports := ok.ports (transpose_bound (by omega : cut + 1 < 7) valid)
  have readLeft := input_before ok firstFour valid independent ports.1.le
  have readRight := input_before ok firstFour valid independent (Nat.le_refl (old.2 / 2))
  have unequal : transpose (4 + cut) (old.1 / 2) ≠ transpose (4 + cut) (old.2 / 2) := by
    intro same
    exact (Nat.ne_of_lt ports.1) (transpose_injective _ same)
  rw [exchange_at p cut i valid]
  change (movePair cut old).1 / 2 < (movePair cut old).2 / 2 ∧ (movePair cut old).2 / 2 < 4 + i
  unfold movePair reorderPair
  split
  · rename_i ordered
    simp only [move_base] at ordered ⊢
    exact ⟨ordered, readRight⟩
  · rename_i reversed
    simp only [move_base] at reversed ⊢
    exact ⟨by omega, readLeft⟩

private theorem exchange_ordered {p : Projection} (ok : Logical p) {cut : Nat}
    (firstFour : cut < 3) (independent : Independent p cut) :
    ∀ i l r, (exchange p cut).nodes[i]? = some (l, r) → l / 2 < r / 2 ∧ r / 2 < 4 + i := by
  intro i l r found
  have valid := (List.getElem?_eq_some_iff.mp found).1
  rw [exchange_length] at valid
  have eq : nodeAt (exchange p cut) i = (l, r) := by simp [nodeAt, found]
  simpa only [eq] using exchange_ports ok firstFour valid independent

theorem exchange_inverse {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3) :
    exchange (exchange p cut) cut = p := by
  have equal : (exchange (exchange p cut) cut).nodes = p.nodes := by
    apply List.ext_getElem?
    intro i
    by_cases valid : i < 7
    · rw [at_exists (exchange_length _ _) valid, at_exists ok.length valid]
      rw [exchange_at _ cut i valid, exchange_at _ cut (transpose cut i) (transpose_bound (by omega) valid),
        transpose_twice, move_pair_twice (ok.ports valid).1]
    · have noLeft : (exchange (exchange p cut) cut).nodes.length ≤ i := by rw [exchange_length]; omega
      have noRight : p.nodes.length ≤ i := by rw [ok.length]; omega
      rw [List.getElem?_eq_none_iff.2 noLeft, List.getElem?_eq_none_iff.2 noRight]
  rcases p with ⟨flip, nodes⟩
  exact congrArg (fun ns => (⟨flip, ns⟩ : Projection)) equal

private theorem exchange_before {p : Projection} (ok : Logical p) {cut i : Nat}
    (firstFour : cut < 3) (prior : i < cut) : nodeAt (exchange p cut) i = nodeAt p i := by
  have valid : i < 7 := by omega
  have ports := ok.ports valid
  rw [exchange_at p cut i valid, transpose_early prior]
  exact move_pair_early ports.1 (by omega)

private theorem exchange_first {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3)
    (independent : Independent p cut) : nodeAt (exchange p cut) cut = nodeAt p (cut + 1) := by
  rw [exchange_at p cut cut (by omega), transpose_self]
  exact move_pair_early (ok.ports (by omega : cut + 1 < 7)).1 independent

private theorem exchange_second {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3) :
    nodeAt (exchange p cut) (cut + 1) = nodeAt p cut := by
  rw [exchange_at p cut (cut + 1) (by omega), transpose_next]
  exact move_pair_early (ok.ports (by omega : cut < 7)).1 (ok.ports (by omega : cut < 7)).2

theorem exchange_independent {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3) :
    Independent (exchange p cut) cut := by
  unfold Independent
  rw [exchange_second ok firstFour]
  exact (ok.ports (by omega : cut < 7)).2

def readAssignment (values : Nat → Bool) (literal : Nat) : Bool :=
  values (literal / 2) ^^ (literal % 2 == 1)

def gateValue (values : Nat → Bool) (gate : Nat × Nat) : Bool :=
  readAssignment values gate.1 && readAssignment values gate.2

private theorem fold_kept (gates : List (Nat × Nat)) (values : List Bool) {i : Nat}
    (before : i < values.length) : (gates.foldl stepAig values).getD i false = values.getD i false := by
  induction gates generalizing values with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [stepAig]; omega)]
    exact List.getD_append _ _ _ _ before

private theorem fold_gate (j : Nat) (gates : List (Nat × Nat)) (values : List Bool) {gate : Nat × Nat}
    (present : gates[j]? = some gate) (left : gate.1 / 2 < values.length + j)
    (right : gate.2 / 2 < values.length + j) :
    let finished := gates.foldl stepAig values
    finished.getD (values.length + j) false = gateValue (fun w => finished.getD w false) gate := by
  induction j generalizing gates values with
  | zero =>
    cases gates with
    | nil => simp at present
    | cons head rest =>
      have eq : head = gate := by simpa using present
      subst head
      let next := stepAig values gate
      have length : next.length = values.length + 1 := by simp [next, stepAig]
      change (rest.foldl stepAig next).getD values.length false =
        gateValue (fun w => (rest.foldl stepAig next).getD w false) gate
      rw [fold_kept rest next (by omega)]
      unfold gateValue readAssignment
      dsimp only
      rw [fold_kept rest next (i := gate.1 / 2) (by omega),
        fold_kept rest next (i := gate.2 / 2) (by omega)]
      unfold next stepAig
      rw [List.getD_append _ _ _ _ (by omega : gate.1 / 2 < values.length),
        List.getD_append _ _ _ _ (by omega : gate.2 / 2 < values.length)]
      simp [readLiteral]
  | succ j ih =>
    cases gates with
    | nil => simp at present
    | cons head rest =>
      have remains : rest[j]? = some gate := by simpa using present
      let next := stepAig values head
      have length : next.length = values.length + 1 := by simp [next, stepAig]
      have index : next.length + j = values.length + (j + 1) := by omega
      have result := ih rest next remains (by rwa [index]) (by rwa [index])
      simpa only [index, List.foldl_cons, next] using result

def atValue (p : Projection) (x : Fin 4 → Bool) (i : Nat) : Bool :=
  (aigSignals p.nodes x).getD i false

theorem raw_value (p : Projection) (x : Fin 4 → Bool) {i : Nat} (raw : i < 4) :
    atValue p x i = x ⟨i, raw⟩ := by
  unfold atValue aigSignals
  rw [fold_kept p.nodes (List.ofFn x) (by simpa using raw),
    List.getD_eq_getElem _ _ (by simpa using raw), List.getElem_ofFn]

theorem gate_value (p : Projection) (x : Fin 4 → Bool) {i : Nat} (length : p.nodes.length = 7)
    (valid : i < 7) (shape : (nodeAt p i).1 / 2 < (nodeAt p i).2 / 2 ∧ (nodeAt p i).2 / 2 < 4 + i) :
    atValue p x (4 + i) = gateValue (atValue p x) (nodeAt p i) := by
  have result := fold_gate i p.nodes (List.ofFn x) (at_exists length valid)
    (by simpa using shape.1.trans shape.2) (by simpa using shape.2)
  unfold atValue aigSignals
  change _ = gateValue (fun w => (p.nodes.foldl stepAig (List.ofFn x)).getD w false) (nodeAt p i)
  simpa only [List.length_ofFn] using result

theorem model_unique (p : Projection) (x : Fin 4 → Bool) (values : Nat → Bool)
    (size : p.nodes.length = 7)
    (legal : ∀ i < 7, (nodeAt p i).1 / 2 < (nodeAt p i).2 / 2 ∧ (nodeAt p i).2 / 2 < 4 + i)
    (raw : ∀ i (h : i < 4), values i = x ⟨i, h⟩)
    (gates : ∀ i < 7, values (4 + i) = gateValue values (nodeAt p i)) :
    ∀ w < 11, atValue p x w = values w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w previous =>
    intro valid
    by_cases first : w < 4
    · rw [raw_value p x first, raw w first]
    obtain ⟨i, rfl⟩ : ∃ i, w = 4 + i := ⟨w - 4, by omega⟩
    have index : i < 7 := by omega
    have reads := legal i index
    rw [gate_value p x size index reads, gates i index]
    unfold gateValue readAssignment
    rw [previous _ (reads.1.trans reads.2) (by omega), previous _ reads.2 (by omega)]

private theorem read_moved (values : Nat → Bool) (cut literal : Nat) :
    readAssignment (fun w => values (transpose (4 + cut) w)) (moveLiteral cut literal) =
      readAssignment values literal := by
  simp only [readAssignment, move_base, move_sign, transpose_twice]

private theorem gate_moved (values : Nat → Bool) (cut : Nat) (gate : Nat × Nat) :
    gateValue (fun w => values (transpose (4 + cut) w)) (movePair cut gate) = gateValue values gate := by
  unfold movePair reorderPair
  split
  · simp [gateValue, read_moved]
  · simp [gateValue, read_moved, Bool.and_comm]

theorem output_value {p : Projection} (length : p.nodes.length = 7) (x : Fin 4 → Bool) :
    evalAig p x = readAssignment (atValue p x) (20 + p.flip.toNat) := by
  unfold evalAig readAssignment readLiteral atValue
  rw [length]

theorem exchange_logical {p : Projection} (ok : Logical p) {cut : Nat}
    (firstFour : cut < 3) (independent : Independent p cut) : Logical (exchange p cut) where
  length := exchange_length p cut
  ordered := exchange_ordered ok firstFour independent
  computes := by
    intro x
    let values := fun w => atValue p x (transpose (4 + cut) w)
    have raw (i : Nat) (hi : i < 4) : values i = x ⟨i, hi⟩ := by
      unfold values
      rw [transpose_early (show i < 4 + cut by omega), raw_value p x hi]
    have gates (i : Nat) (hi : i < 7) :
        values (4 + i) = gateValue values (nodeAt (exchange p cut) i) := by
      rw [exchange_at _ _ _ hi]
      unfold values
      rw [transpose_wire, gate_moved]
      have index := transpose_bound (by omega : cut + 1 < 7) hi
      exact gate_value p x ok.length index (ok.ports index)
    have full := model_unique (exchange p cut) x values (exchange_length _ _)
      (fun _ valid => exchange_ports ok firstFour valid independent) raw gates
    have outputIndex : (20 + p.flip.toNat) / 2 = 10 := by
      cases flip : p.flip <;> simp [Bool.toNat]
    have phase : (exchange p cut).flip = p.flip := rfl
    rw [output_value (exchange_length _ _), ← ok.computes x, output_value ok.length, phase]
    unfold readAssignment
    rw [outputIndex, full 10 (by decide)]
    unfold values
    rw [transpose_fixed (by omega : 10 ≠ 4 + cut) (by omega : 10 ≠ 4 + cut + 1)]

def frontWeight (p : Projection) : Nat :=
  1073741824 * key (nodeAt p 0) + 1048576 * key (nodeAt p 1) +
    1024 * key (nodeAt p 2) + key (nodeAt p 3)

private theorem key_limit {p : Projection} (ok : Logical p) {i : Nat} (valid : i < 7) :
    key (nodeAt p i) < 1024 := by
  have ports := ok.ports valid
  unfold key
  omega

theorem exchange_decreases {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3)
    (decrease : key (nodeAt p (cut + 1)) < key (nodeAt p cut)) : frontWeight (exchange p cut) < frontWeight p := by
  have independent := independent_of_decrease ok firstFour decrease
  have logical := exchange_logical ok firstFour independent
  have changed := exchange_first ok firstFour independent
  have a := key_limit logical (i := 1) (by decide)
  have b := key_limit logical (i := 2) (by decide)
  have c := key_limit logical (i := 3) (by decide)
  interval_cases cut
  · unfold frontWeight
    rw [changed]
    omega
  · unfold frontWeight
    rw [exchange_before ok firstFour (i := 0) (by decide), changed]
    omega
  · unfold frontWeight
    rw [exchange_before ok firstFour (i := 0) (by decide), exchange_before ok firstFour (i := 1) (by decide), changed]
    omega

end L127557.Aig.BinaryOrder

namespace L127557.Aig.BinaryOrder

open L126597.AigCare L126597.CircuitMasks
open PEqualNP.MetaComplexity
open ReaderSupport (getD_ofFn getD_snoc_len split_at)

def careInput (r : Fin 8) (i : Fin 4) : Bool :=
  (([1, 3, 4, 5, 10, 11, 12, 14] : List Nat).getD r.val 0).testBit i.val

def careWire (p : Projection) (wire : Nat) (r : Fin 8) : Bool :=
  (aigSignals p.nodes (careInput r)).getD wire false

def careMask (p : Projection) (wire : Nat) : Nat := mask (careWire p wire)

def base : List Nat := [106, 89, 102, 120]

theorem mask_complement (f : Fin 8 → Bool) : mask (fun r ↦ !f r) = mask f := by
  rw [mask, mask, complement]

theorem mask_constant (b : Bool) : mask (fun _ ↦ b) = 0 := by
  simp [mask, constant]

private theorem signal_extension (nodes : List (Nat × Nat)) (start : List Bool) :
    ∃ rest : List Bool, nodes.foldl stepAig start = start ++ rest ∧ rest.length = nodes.length := by
  induction nodes generalizing start with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons gate nodes ih =>
    obtain ⟨tail, equal, count⟩ := ih (stepAig start gate)
    refine ⟨(readLiteral start gate.1 && readLiteral start gate.2) :: tail, ?_, by simp [count]⟩
    rw [List.foldl_cons, equal]
    simp [stepAig, List.append_assoc]

theorem normalized_read (p : Projection) (l : Nat) :
    mask (fun r ↦ readLiteral (aigSignals p.nodes (careInput r)) l) = careMask p (l / 2) := by
  unfold readLiteral careMask careWire
  cases negated : l % 2 == 1
  · simp
  · simpa only [negated, Bool.xor_true] using
      mask_complement (fun r ↦ (aigSignals p.nodes (careInput r)).getD (l / 2) false)

theorem careGate_value {p : Projection} {j l r : Nat} (ok : Logical p)
    (reads : p.nodes[j]? = some (l, r)) (row : Fin 8) :
    careWire p (4 + j) row =
      (readLiteral (aigSignals p.nodes (careInput row)) l &&
        readLiteral (aigSignals p.nodes (careInput row)) r) := by
  have order := ok.ordered j l r reads
  obtain ⟨pre, post, nodes, count⟩ := split_at p.nodes j (l, r) reads
  let front := pre.foldl stepAig (List.ofFn (careInput row))
  let current := readLiteral front l && readLiteral front r
  obtain ⟨before, frontEq, hlen⟩ := signal_extension pre (List.ofFn (careInput row))
  have frontLength : front.length = 4 + j := by
    change (pre.foldl stepAig (List.ofFn (careInput row))).length = _
    rw [frontEq, List.length_append, List.length_ofFn, hlen, count]
  obtain ⟨tail, afterEq, _⟩ := signal_extension post (front ++ [current])
  have allSignals : aigSignals p.nodes (careInput row) = (front ++ [current]) ++ tail := by
    unfold aigSignals
    rw [nodes, List.foldl_append, List.foldl_cons]
    exact afterEq
  unfold careWire
  rw [allSignals, List.getD_append _ _ _ _ (by simp [frontLength]),
    getD_snoc_len _ _ _ _ frontLength]
  have same {wire : Nat} (before : wire / 2 < 4 + j) :
      readLiteral ((front ++ [current]) ++ tail) wire = readLiteral front wire := by
    unfold readLiteral
    rw [List.getD_append _ _ _ _ (by simp [frontLength]; omega),
      List.getD_append _ _ _ _ (by simpa [frontLength] using before)]
  rw [same (order.1.trans order.2), same order.2]
theorem normalized_gate {p : Projection} {j l r : Nat} (ok : Logical p)
    (reads : p.nodes[j]? = some (l, r)) :
    careMask p (4 + j) ∈ gateOps (careMask p (l / 2)) (careMask p (r / 2)) := by
  have step := and_gateOps
    (fun row ↦ readLiteral (aigSignals p.nodes (careInput row)) l)
    (fun row ↦ readLiteral (aigSignals p.nodes (careInput row)) r)
  rw [normalized_read, normalized_read, ← funext (careGate_value ok reads)] at step
  exact step

theorem seed_masks (p : Projection) (wire : Nat) (bound : wire < 4) :
    careMask p wire ∈ base := by
  have eq : careWire p wire = fun r ↦ careInput r ⟨wire, bound⟩ := by
    funext row
    obtain ⟨rest, equal, _⟩ := signal_extension p.nodes (List.ofFn (careInput row))
    unfold careWire aigSignals
    rw [equal, List.getD_append _ _ _ _ (by simpa using bound)]
    exact getD_ofFn 4 _ false ⟨wire, bound⟩
  rw [careMask, eq]
  exact (show ∀ i : Fin 4, mask (fun r ↦ careInput r i) ∈ base from by decide +kernel) ⟨wire, bound⟩

theorem result_mask {p : Projection}  (ok : Logical p) :
    careMask p 10 = 45 := by
  have checked : mask (fun r ↦ evalAig p (careInput r)) = 45 := by
    simp_rw [ok.computes]
    decide +kernel
  unfold evalAig at checked
  rw [normalized_read] at checked
  have last : (2 * (3 + p.nodes.length) + p.flip.toNat) / 2 = 10 := by
    rw [ok.length]
    cases p.flip <;> decide
  simpa only [last] using checked

def contains (state : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ state

private theorem gate_zero_left {x z : Nat} (bound : x < 128) (op : z ∈ gateOps 0 x) : z = 0 ∨ z = x := by
  have eq : 127 &&& x = x :=
    (Nat.and_comm 127 x).trans (Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) bound)
  simp [gateOps, eq] at op
  tauto

private theorem gate_zero_right {x z : Nat} (bound : x < 128) (op : z ∈ gateOps x 0) : z = 0 ∨ z = x := by
  have eq : x &&& 127 = x := Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) bound
  simp [gateOps, eq] at op
  tauto

theorem add_normalized {p : Projection} {state : List Nat} {k l r z : Nat}
    (reached : Reach base k state) (seenL : contains state (careMask p l))
    (seenR : contains state (careMask p r)) (op : z ∈ gateOps (careMask p l) (careMask p r))
    (fresh : ¬ contains state z) : Reach base (k + 1) (z :: state) := by
  rcases seenL with zero | found
  · rw [zero] at op
    rcases gate_zero_left (small_mask (careWire p r)) op with outZero | same
    · exact (fresh (Or.inl outZero)).elim
    · exact (fresh (same ▸ seenR)).elim
  rcases seenR with zero | found'
  · rw [zero] at op
    rcases gate_zero_right (small_mask (careWire p l)) op with outZero | same
    · exact (fresh (Or.inl outZero)).elim
    · exact (fresh (Or.inr (same ▸ found))).elim
  exact Reach.step reached found found' op

private theorem shortened_reach {p : Projection} {bad : Nat} (ok : Logical p)
    (badBound : bad < 7)
    (repeats : careMask p (4 + bad) = 0 ∨
      ∃ wire < 4 + bad, careMask p (4 + bad) = careMask p wire) :
    ∃ k state, k ≤ 6 ∧ Reach base k state ∧ 45 ∈ state := by
  have walk (j : Nat) (jBound : j ≤ 7) :
      ∃ k state, Reach base k state ∧ k ≤ j ∧ (bad < j → k < j) ∧
        ∀ wire < 4 + j, contains state (careMask p wire) := by
    induction j with
    | zero => exact ⟨0, base, Reach.zero, by omega, by omega, fun w h ↦ Or.inr (seed_masks p w (by omega))⟩
    | succ j ih =>
      obtain ⟨k, state, reached, cap, short, seen⟩ := ih (by omega)
      have inRange : j < p.nodes.length := by rw [ok.length]; omega
      let pair := p.nodes[j]'inRange
      have pairAt : p.nodes[j]? = some (pair.1, pair.2) := by
        rw [List.getElem?_eq_getElem inRange]
      let z := careMask p (4 + j)
      by_cases seenZ : contains state z
      · refine ⟨k, state, reached, by omega, by omega, ?_⟩
        intro wire before
        by_cases earlier : wire < 4 + j
        · exact seen wire earlier
        · have eq : wire = 4 + j := by omega
          rw [eq]
          exact seenZ
      · have jNe : bad ≠ j := by
          intro eq
          subst j
          apply seenZ
          rcases repeats with zero | ⟨wire, earlier, equal⟩
          · exact Or.inl zero
          · rw [show z = careMask p (4 + bad) from rfl, equal]
            exact seen wire earlier
        have both := ok.ordered j _ _ pairAt
        have reaches := add_normalized reached (seen _ (both.1.trans both.2)) (seen _ both.2)
          (normalized_gate ok pairAt) seenZ
        refine ⟨k + 1, z :: state, reaches, by omega, ?_, ?_⟩
        · intro before
          have step := short (by omega)
          omega
        · intro wire before
          by_cases earlier : wire < 4 + j
          · rcases seen wire earlier with zero | old
            · exact Or.inl zero
            · exact Or.inr (List.mem_cons_of_mem z old)
          · have eq : wire = 4 + j := by omega
            rw [eq]
            exact Or.inr List.mem_cons_self
  obtain ⟨k, state, reached, _, kBound, last⟩ := walk 7 (by omega)
  have goal := last 10 (by omega)
  rw [result_mask ok] at goal
  exact ⟨k, state, by have := kBound badBound; omega, reached, goal.resolve_left (by decide)⟩

def Excluded : Prop := ∀ {k state}, k ≤ 6 → Reach base k state → 45 ∉ state

theorem careMask_fresh (excluded : Excluded) {p : Projection} {j : Nat} (ok : Logical p) (before : j < 7) :
    careMask p (4 + j) ≠ 0 ∧ ∀ w < 4 + j, careMask p (4 + j) ≠ careMask p w := by
  have impossible (same : careMask p (4 + j) = 0 ∨
      ∃ w < 4 + j, careMask p (4 + j) = careMask p w) : False := by
    obtain ⟨k, state, cap, reached, hit⟩ := shortened_reach ok before same
    exact excluded cap reached hit
  exact ⟨fun zero ↦ impossible (Or.inl zero), fun w bound equal ↦
    impossible (Or.inr ⟨w, bound, equal⟩)⟩

theorem care_not_constant (excluded : Excluded) {p : Projection} {j : Nat} (ok : Logical p) (before : j < 7)
    (constant : Bool) : ∃ row : Fin 8, careWire p (4 + j) row ≠ constant := by
  by_contra! all
  have eq : careWire p (4 + j) = fun _ ↦ constant := funext all
  exact (careMask_fresh excluded ok before).1 (by rw [careMask, eq, mask_constant])

theorem care_not_alias (excluded : Excluded) {p : Projection} {j wire : Nat} (ok : Logical p)
    (before : j < 7) (earlier : wire < 4 + j) (complemented : Bool) :
    ∃ row : Fin 8, careWire p (4 + j) row ≠ (careWire p wire row ^^ complemented) := by
  by_contra! all
  have eq := congrArg mask (funext all)
  apply (careMask_fresh excluded ok before).2 wire earlier
  unfold careMask
  cases complemented
  · simpa using eq
  · simpa [mask_complement] using eq

end L127557.Aig.BinaryOrder

namespace L127557.Aig.BinaryOrder

open L126597.AigCare L126597.CircuitMasks

theorem add_value {p : Projection} {k l r z : Nat} {state : List Nat}
    (reached : Reach base k state) (left : contains state (careMask p l))
    (right : contains state (careMask p r)) (op : z ∈ gateOps (careMask p l) (careMask p r)) :
    ∃ k' state', k' ≤ k + 1 ∧ Reach base k' state' ∧ contains state' z ∧
      ∀ w, contains state w → contains state' w := by
  by_cases already : contains state z
  · exact ⟨k, state, by omega, reached, already, fun _ h => h⟩
  · refine ⟨k + 1, z :: state, le_rfl, add_normalized reached left right op already,
      Or.inr List.mem_cons_self, ?_⟩
    intro w h
    exact h.elim Or.inl (fun prior => Or.inr (List.mem_cons_of_mem _ prior))

private theorem care_prefix {p : Projection} (ok : Logical p) (n : Nat) (cap : n ≤ 7) :
    ∃ k state, k ≤ n ∧ Reach base k state ∧
      ∀ w < 4 + n, contains state (careMask p w) := by
  induction n with
  | zero =>
    exact ⟨0, base, by omega, Reach.zero, fun w before =>
      Or.inr (seed_masks p w (by omega))⟩
  | succ n ih =>
    obtain ⟨k, state, bound, reached, earlier⟩ := ih (by omega)
    have ni : n < p.nodes.length := by rw [ok.length]; omega
    let pair := p.nodes[n]'ni
    have pairAt : p.nodes[n]? = some (pair.1, pair.2) := by
      rw [List.getElem?_eq_getElem ni]
    have legal := ok.ordered n _ _ pairAt
    obtain ⟨k', state', bound', reached', output, keep⟩ := add_value reached
      (earlier _ (legal.1.trans legal.2)) (earlier _ legal.2) (normalized_gate ok pairAt)
    refine ⟨k', state', by omega, reached', ?_⟩
    intro w inside
    by_cases h : w < 4 + n
    · exact keep _ (earlier _ h)
    · rw [show w = 4 + n by omega]
      exact output

theorem absurd_result {p : Projection} (excluded : Excluded) (ok : Logical p)
    {k : Nat} {state : List Nat} (cap : k ≤ 6) (reached : Reach base k state)
    (result : contains state (careMask p 10)) : False := by
  rw [result_mask ok] at result
  exact excluded cap reached (result.resolve_left (by decide))

private theorem combined (u v c d : Bool) :
    (u && ((v && (u ^^ c)) ^^ d)) =
      (if c then if d then u else false else u && (v ^^ d)) := by
  cases u <;> cases v <;> cases c <;> cases d <;> rfl

theorem tail_shape {p : Projection} (excluded : Excluded) (ok : Logical p)
    {q r : Nat × Nat} (qAt : p.nodes[5]? = some q) (rAt : p.nodes[6]? = some r) :
    r.2 / 2 = 9 ∧
      ((r.1 / 2 = 8 ∧ q.2 / 2 < 8) ∨ (r.1 / 2 < 8 ∧ q.2 / 2 = 8)) := by
  obtain ⟨ql, qr⟩ := q
  obtain ⟨rl, rr⟩ := r
  have orderQ := ok.ordered 5 ql qr qAt
  have orderR := ok.ordered 6 rl rr rAt
  have terminal : rr / 2 = 9 := by
    by_contra unequal
    have earlier : rr / 2 < 9 := by omega
    obtain ⟨k, state, cap, reached, haveMask⟩ := care_prefix ok 5 (by decide)
    obtain ⟨k', next, more, reached', output, _⟩ := add_value reached
      (haveMask _ (orderR.1.trans earlier)) (haveMask _ earlier) (normalized_gate ok rAt)
    exact absurd_result excluded ok (by omega) reached' output
  refine ⟨terminal, ?_⟩
  have rlBound : rl / 2 < 9 := by omega
  have qrBound : qr / 2 < 9 := by omega
  by_cases qMiddle : qr / 2 = 8
  · have earlyQL : ql / 2 < 8 := by omega
    refine Or.inr ⟨?_, qMiddle⟩
    by_contra! rMiddle
    have rExact : rl / 2 = 8 := by omega
    obtain ⟨k, state, cap, reached, haveMask⟩ := care_prefix ok 5 (by decide)
    let read (l : Nat) (row : Fin 8) := readLiteral (aigSignals p.nodes (careInput row)) l
    let c := (qr % 2 == 1) ^^ (rl % 2 == 1)
    let d := rr % 2 == 1
    have relation (row : Fin 8) : read qr row = (read rl row ^^ c) := by
      dsimp only [read, readLiteral, c]
      rw [qMiddle, rExact]
      cases (aigSignals p.nodes (careInput row)).getD 8 false <;>
        cases (qr % 2 == 1) <;> cases (rl % 2 == 1) <;> rfl
    have expr (row : Fin 8) :
        careWire p 10 row =
          if c then if d then read rl row else false else read rl row && (read ql row ^^ d) := by
      have inner : read rr row = ((read ql row && read qr row) ^^ d) := by
        change (careWire p (rr / 2) row ^^ d) = _
        rw [terminal, show 9 = 4 + 5 by decide, careGate_value ok qAt]
      change careWire p (4 + 6) row = _
      rw [careGate_value ok rAt]
      change (read rl row && read rr row) = _
      rw [inner, relation, combined]
    by_cases hc : c = true
    · by_cases hd : d = true
      · have eq : careWire p 10 = read rl := by
          funext row
          simpa [hc, hd] using expr row
        apply absurd_result excluded ok (by omega : k ≤ 6) reached
        unfold careMask
        rw [eq, normalized_read]
        exact haveMask _ rlBound
      · have eq : careWire p 10 = fun _ => false := by
          funext row
          simpa [hc, hd] using expr row
        apply absurd_result excluded ok (by omega : k ≤ 6) reached
        unfold careMask
        rw [eq, mask_constant]
        exact Or.inl rfl
    · have eq : careWire p 10 = fun row => read rl row && (read ql row ^^ d) := by
        funext row
        simpa [hc] using expr row
      have right : mask (fun row => read ql row ^^ d) = careMask p (ql / 2) := by
        cases d <;> simp [read, mask_complement, normalized_read]
      have test := and_gateOps (read rl) (fun row => read ql row ^^ d)
      rw [← eq, normalized_read, right] at test
      obtain ⟨k', next, more, reached', output, _⟩ := add_value reached
        (haveMask _ rlBound) (haveMask _ (by omega : ql / 2 < 9)) test
      exact absurd_result excluded ok (by omega) reached' output
  · have earlyQR : qr / 2 < 8 := by omega
    refine Or.inl ⟨?_, earlyQR⟩
    by_contra rMiddle
    have earlyRL : rl / 2 < 8 := by omega
    obtain ⟨k, state, cap, reached, haveMask⟩ := care_prefix ok 4 (by decide)
    obtain ⟨k', next, more, reached', output, keep⟩ := add_value reached
      (haveMask _ (orderQ.1.trans earlyQR)) (haveMask _ earlyQR) (normalized_gate ok qAt)
    have haveQ : contains next (careMask p (rr / 2)) := by rwa [terminal]
    obtain ⟨k'', last, more', reached'', result, _⟩ := add_value reached'
      (keep _ (haveMask _ earlyRL)) haveQ (normalized_gate ok rAt)
    exact absurd_result excluded ok (by omega) reached'' result

end L127557.Aig.BinaryOrder

namespace L127557.Aig.BinaryOrder

open L126597.AigCare L126597.CircuitMasks PEqualNP.MetaComplexity

def edgeSources (nodes : List (Nat × Nat)) : List Nat :=
  nodes.flatMap (fun gate => [gate.1 / 2, gate.2 / 2])

theorem source_at {p : Projection} {j a b : Nat} {w : Nat} (gate : p.nodes[j]? = some (a, b))
    (used : w = a / 2 ∨ w = b / 2) : w ∈ edgeSources p.nodes := by
  exact List.mem_flatMap.mpr ⟨(a, b), List.mem_of_getElem? gate, by simpa using used⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem raw_sensitive : ∀ pin : Fin 4, ∃ x y : Fin 4 → Bool,
    (∀ j : Fin 4, j ≠ pin → x j = y j) ∧
      (0x35ec : Nat).testBit (tableIndex x) ≠ (0x35ec : Nat).testBit (tableIndex y) := by
  decide +kernel

private theorem raw_used {p : Projection} (ok : Logical p) (pin : Nat) (raw : pin < 4) :
    pin ∈ edgeSources p.nodes := by
  by_contra unused
  obtain ⟨x, y, others, disagree⟩ := raw_sensitive ⟨pin, raw⟩
  let assigned (w : Nat) : Bool :=
    if w = pin then y ⟨pin, raw⟩ else atValue p x w
  have rawValue (w : Nat) (before : w < 4) : assigned w = y ⟨w, before⟩ := by
    by_cases eq : w = pin
    · subst w
      simp [assigned]
    · rw [show assigned w = atValue p x w by simp [assigned, eq], raw_value _ _ before]
      exact others _ (fun h => eq (congrArg Fin.val h))
  have gateValues (j : Nat) (bound : j < 7) :
      assigned (4 + j) = gateValue assigned (nodeAt p j) := by
    have atJ := at_exists ok.length bound
    have pairAt : p.nodes[j]? = some ((nodeAt p j).1, (nodeAt p j).2) := atJ
    have left : (nodeAt p j).1 / 2 ≠ pin := fun same =>
      unused (source_at pairAt (Or.inl same.symm))
    have right : (nodeAt p j).2 / 2 ≠ pin := fun same =>
      unused (source_at pairAt (Or.inr same.symm))
    have valid := ok.ports bound
    simp only [assigned, show 4 + j ≠ pin by omega, ite_false, gate_value _ _ ok.length bound valid]
    simp [gateValue, readAssignment, assigned, left, right]
  have eqValues := model_unique p y assigned ok.length (fun _ b => ok.ports b) rawValue gateValues
  apply disagree
  rw [← ok.computes x, ← ok.computes y, output_value ok.length, output_value ok.length]
  unfold readAssignment
  have source : (20 + p.flip.toNat) / 2 = 10 := by cases p.flip <;> decide
  rw [source, eqValues 10 (by decide)]
  simp [assigned, show 10 ≠ pin by omega]

private theorem middle_used {p : Projection} (excluded : Excluded) (ok : Logical p)
    (wire : Nat) (middle : 4 ≤ wire) (before : wire < 10) : wire ∈ edgeSources p.nodes := by
  by_contra absent
  have walk (n : Nat) (bound : n ≤ 7) :
      ∃ k state, k ≤ n ∧ (wire < 4 + n → k < n) ∧ Reach base k state ∧
        ∀ w < 4 + n, w ≠ wire → contains state (careMask p w) := by
    induction n with
    | zero =>
      exact ⟨0, base, by omega, by omega, Reach.zero,
        fun w hw _ => Or.inr (seed_masks p _ (by omega))⟩
    | succ n ih =>
      obtain ⟨k, state, cap, drop, reached, beforeMasks⟩ := ih (by omega)
      by_cases cut : 4 + n = wire
      · exact ⟨k, state, by omega, by omega, reached,
          fun w hw different => beforeMasks _ (by omega) different⟩
      · let pair := nodeAt p n
        have atJ : p.nodes[n]? = some (pair.1, pair.2) := by
          simpa [pair] using at_exists ok.length (show n < 7 by omega)
        have cond := ok.ordered n _ _ atJ
        have left : pair.1 / 2 ≠ wire := fun same =>
          absent (source_at atJ (Or.inl same.symm))
        have right : pair.2 / 2 ≠ wire := fun same =>
          absent (source_at atJ (Or.inr same.symm))
        obtain ⟨nextK, next, nextCap, reached', output, keep⟩ := add_value reached
          (beforeMasks _ (cond.1.trans cond.2) left) (beforeMasks _ cond.2 right) (normalized_gate ok atJ)
        refine ⟨nextK, next, by omega, ?_, reached', ?_⟩
        · intro h
          have prev := drop (by omega : wire < 4 + n)
          omega
        · intro w bound different
          by_cases prev : w < 4 + n
          · exact keep _ (beforeMasks _ prev different)
          · rwa [show w = 4 + n by omega]
  obtain ⟨k, state, _, short, reached, seen⟩ := walk 7 (by decide)
  have six : k ≤ 6 := by have := short (by omega : wire < 4 + 7); omega
  exact absurd_result excluded ok six reached (seen 10 (by decide) (by omega))

theorem every_used {p : Projection} (excluded : Excluded) (ok : Logical p) (w : Nat)
    (bound : w < 10) : w ∈ edgeSources p.nodes := by
  by_cases raw : w < 4
  · exact raw_used ok w raw
  · exact middle_used excluded ok w (by omega) bound

end L127557.Aig.BinaryOrder

namespace L127557.Aig.BinaryOrder

def sortedRoster : List Projection := [
  ⟨true, [(0, 4), (1, 6), (2, 7), (9, 11), (2, 4), (15, 17), (13, 19)]⟩,
  ⟨true, [(0, 4), (2, 4), (1, 6), (2, 7), (9, 13), (11, 17), (15, 19)]⟩,
  ⟨true, [(0, 4), (2, 4), (1, 6), (9, 13), (2, 7), (11, 15), (17, 19)]⟩,
  ⟨true, [(0, 4), (2, 4), (1, 6), (9, 13), (11, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 7), (9, 11), (2, 4), (14, 17), (13, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (2, 7), (9, 11), (13, 16), (15, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (2, 7), (9, 13), (11, 16), (15, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (2, 7), (11, 13), (9, 16), (15, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (9, 11), (2, 7), (13, 14), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (9, 11), (13, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (9, 13), (2, 7), (11, 14), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (9, 13), (11, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (11, 13), (2, 7), (9, 14), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (11, 13), (9, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (2, 7), (9, 11), (1, 7), (14, 17), (13, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (2, 7), (9, 11), (0, 5), (14, 17), (13, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (1, 7), (2, 7), (9, 11), (13, 17), (15, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (1, 7), (9, 11), (2, 7), (13, 15), (17, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (1, 7), (9, 11), (13, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (2, 7), (9, 11), (1, 7), (15, 17), (13, 19)]⟩
]

def rawGroup0 : List Projection := [
  ⟨true, [(0, 4), (1, 6), (2, 4), (2, 7), (9, 11), (13, 17), (15, 19)]⟩,
  ⟨true, [(0, 4), (1, 6), (2, 4), (9, 11), (2, 7), (13, 15), (17, 19)]⟩,
  ⟨true, [(0, 4), (1, 6), (2, 4), (9, 11), (13, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 4), (1, 6), (2, 7), (2, 4), (9, 11), (15, 17), (13, 19)]⟩,
  ⟨true, [(0, 4), (1, 6), (2, 7), (9, 11), (2, 4), (15, 17), (13, 19)]⟩,
  ⟨true, [(0, 4), (1, 6), (9, 11), (2, 4), (2, 7), (13, 15), (17, 19)]⟩,
  ⟨true, [(0, 4), (1, 6), (9, 11), (2, 4), (13, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 4), (1, 6), (9, 11), (2, 7), (2, 4), (13, 17), (15, 19)]⟩
]

def rawGroup1 : List Projection := [
  ⟨true, [(0, 4), (2, 4), (1, 6), (2, 7), (9, 13), (11, 17), (15, 19)]⟩,
  ⟨true, [(0, 4), (2, 4), (1, 6), (9, 13), (2, 7), (11, 15), (17, 19)]⟩,
  ⟨true, [(0, 4), (2, 4), (1, 6), (9, 13), (11, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 4), (2, 4), (2, 7), (1, 6), (9, 15), (11, 17), (13, 19)]⟩,
  ⟨true, [(0, 4), (2, 7), (1, 6), (2, 4), (9, 13), (15, 17), (11, 19)]⟩,
  ⟨true, [(0, 4), (2, 7), (1, 6), (9, 13), (2, 4), (15, 17), (11, 19)]⟩,
  ⟨true, [(0, 4), (2, 7), (2, 4), (1, 6), (9, 15), (13, 17), (11, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 4), (2, 7), (9, 11), (13, 16), (15, 19)]⟩
]

def rawGroup2 : List Projection := [
  ⟨true, [(0, 5), (1, 7), (2, 4), (2, 7), (9, 13), (11, 16), (15, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 4), (2, 7), (11, 13), (9, 16), (15, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 4), (9, 11), (2, 7), (13, 14), (17, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 4), (9, 11), (13, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 4), (9, 13), (2, 7), (11, 14), (17, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 4), (9, 13), (11, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 4), (11, 13), (2, 7), (9, 14), (17, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 4), (11, 13), (9, 14), (2, 7), (17, 19)]⟩
]

def rawGroup3 : List Projection := [
  ⟨true, [(0, 5), (1, 7), (2, 7), (2, 4), (9, 11), (15, 16), (13, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 7), (2, 4), (9, 15), (11, 16), (13, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 7), (2, 4), (11, 15), (9, 16), (13, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (2, 7), (9, 11), (2, 4), (14, 17), (13, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (9, 11), (2, 4), (2, 7), (12, 15), (17, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (9, 11), (2, 4), (12, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 5), (1, 7), (9, 11), (2, 7), (2, 4), (12, 17), (15, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (1, 7), (2, 7), (9, 11), (13, 16), (15, 19)]⟩
]

def rawGroup4 : List Projection := [
  ⟨true, [(0, 5), (2, 4), (1, 7), (2, 7), (9, 13), (11, 16), (15, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (1, 7), (2, 7), (11, 13), (9, 16), (15, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (1, 7), (9, 11), (2, 7), (13, 14), (17, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (1, 7), (9, 11), (13, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (1, 7), (9, 13), (2, 7), (11, 14), (17, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (1, 7), (9, 13), (11, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (1, 7), (11, 13), (2, 7), (9, 14), (17, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (1, 7), (11, 13), (9, 14), (2, 7), (17, 19)]⟩
]

def rawGroup5 : List Projection := [
  ⟨true, [(0, 5), (2, 4), (2, 7), (1, 7), (9, 11), (15, 16), (13, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (2, 7), (1, 7), (9, 15), (11, 16), (13, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (2, 7), (1, 7), (11, 15), (9, 16), (13, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (2, 7), (9, 11), (1, 7), (14, 17), (13, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (9, 11), (1, 7), (2, 7), (12, 15), (17, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (9, 11), (1, 7), (12, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(0, 5), (2, 4), (9, 11), (2, 7), (1, 7), (12, 17), (15, 19)]⟩,
  ⟨true, [(0, 5), (2, 7), (1, 7), (2, 4), (9, 13), (15, 16), (11, 19)]⟩
]

def rawGroup6 : List Projection := [
  ⟨true, [(0, 5), (2, 7), (1, 7), (2, 4), (9, 15), (13, 16), (11, 19)]⟩,
  ⟨true, [(0, 5), (2, 7), (1, 7), (2, 4), (13, 15), (9, 16), (11, 19)]⟩,
  ⟨true, [(0, 5), (2, 7), (1, 7), (9, 13), (2, 4), (14, 17), (11, 19)]⟩,
  ⟨true, [(0, 5), (2, 7), (2, 4), (1, 7), (9, 13), (15, 16), (11, 19)]⟩,
  ⟨true, [(0, 5), (2, 7), (2, 4), (1, 7), (9, 15), (13, 16), (11, 19)]⟩,
  ⟨true, [(0, 5), (2, 7), (2, 4), (1, 7), (13, 15), (9, 16), (11, 19)]⟩,
  ⟨true, [(0, 5), (2, 7), (2, 4), (9, 13), (1, 7), (14, 17), (11, 19)]⟩,
  ⟨true, [(1, 5), (1, 7), (2, 7), (3, 4), (9, 15), (11, 17), (13, 19)]⟩
]

def rawGroup7 : List Projection := [
  ⟨true, [(1, 5), (1, 7), (3, 4), (2, 7), (9, 13), (11, 17), (15, 19)]⟩,
  ⟨true, [(1, 5), (1, 7), (3, 4), (9, 13), (2, 7), (11, 15), (17, 19)]⟩,
  ⟨true, [(1, 5), (1, 7), (3, 4), (9, 13), (11, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 5), (2, 7), (1, 7), (3, 4), (9, 15), (13, 17), (11, 19)]⟩,
  ⟨true, [(1, 5), (2, 7), (3, 4), (1, 7), (9, 13), (15, 17), (11, 19)]⟩,
  ⟨true, [(1, 5), (2, 7), (3, 4), (9, 13), (1, 7), (15, 17), (11, 19)]⟩,
  ⟨true, [(1, 5), (3, 4), (1, 7), (2, 7), (9, 11), (13, 17), (15, 19)]⟩,
  ⟨true, [(1, 5), (3, 4), (1, 7), (9, 11), (2, 7), (13, 15), (17, 19)]⟩
]

def rawGroup8 : List Projection := [
  ⟨true, [(1, 5), (3, 4), (1, 7), (9, 11), (13, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 5), (3, 4), (2, 7), (1, 7), (9, 11), (15, 17), (13, 19)]⟩,
  ⟨true, [(1, 5), (3, 4), (2, 7), (9, 11), (1, 7), (15, 17), (13, 19)]⟩,
  ⟨true, [(1, 5), (3, 4), (9, 11), (1, 7), (2, 7), (13, 15), (17, 19)]⟩,
  ⟨true, [(1, 5), (3, 4), (9, 11), (1, 7), (13, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 5), (3, 4), (9, 11), (2, 7), (1, 7), (13, 17), (15, 19)]⟩,
  ⟨true, [(1, 6), (0, 4), (2, 4), (2, 7), (9, 11), (13, 17), (15, 19)]⟩,
  ⟨true, [(1, 6), (0, 4), (2, 4), (9, 11), (2, 7), (13, 15), (17, 19)]⟩
]

def rawGroup9 : List Projection := [
  ⟨true, [(1, 6), (0, 4), (2, 4), (9, 11), (13, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 6), (0, 4), (2, 7), (2, 4), (9, 11), (15, 17), (13, 19)]⟩,
  ⟨true, [(1, 6), (0, 4), (2, 7), (9, 11), (2, 4), (15, 17), (13, 19)]⟩,
  ⟨true, [(1, 6), (0, 4), (9, 11), (2, 4), (2, 7), (13, 15), (17, 19)]⟩,
  ⟨true, [(1, 6), (0, 4), (9, 11), (2, 4), (13, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 6), (0, 4), (9, 11), (2, 7), (2, 4), (13, 17), (15, 19)]⟩,
  ⟨true, [(1, 6), (2, 4), (0, 4), (2, 7), (9, 13), (11, 17), (15, 19)]⟩,
  ⟨true, [(1, 6), (2, 4), (0, 4), (9, 13), (2, 7), (11, 15), (17, 19)]⟩
]

def rawGroup10 : List Projection := [
  ⟨true, [(1, 6), (2, 4), (0, 4), (9, 13), (11, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 6), (2, 4), (2, 7), (0, 4), (9, 15), (11, 17), (13, 19)]⟩,
  ⟨true, [(1, 6), (2, 7), (0, 4), (2, 4), (9, 13), (15, 17), (11, 19)]⟩,
  ⟨true, [(1, 6), (2, 7), (0, 4), (9, 13), (2, 4), (15, 17), (11, 19)]⟩,
  ⟨true, [(1, 6), (2, 7), (2, 4), (0, 4), (9, 15), (13, 17), (11, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 4), (2, 7), (9, 11), (13, 16), (15, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 4), (2, 7), (9, 13), (11, 16), (15, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 4), (2, 7), (11, 13), (9, 16), (15, 19)]⟩
]

def rawGroup11 : List Projection := [
  ⟨true, [(1, 7), (0, 5), (2, 4), (9, 11), (2, 7), (13, 14), (17, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 4), (9, 11), (13, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 4), (9, 13), (2, 7), (11, 14), (17, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 4), (9, 13), (11, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 4), (11, 13), (2, 7), (9, 14), (17, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 4), (11, 13), (9, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 7), (2, 4), (9, 11), (15, 16), (13, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 7), (2, 4), (9, 15), (11, 16), (13, 19)]⟩
]

def rawGroup12 : List Projection := [
  ⟨true, [(1, 7), (0, 5), (2, 7), (2, 4), (11, 15), (9, 16), (13, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (2, 7), (9, 11), (2, 4), (14, 17), (13, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (9, 11), (2, 4), (2, 7), (12, 15), (17, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (9, 11), (2, 4), (12, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 7), (0, 5), (9, 11), (2, 7), (2, 4), (12, 17), (15, 19)]⟩,
  ⟨true, [(1, 7), (1, 5), (2, 7), (3, 4), (11, 15), (9, 17), (13, 19)]⟩,
  ⟨true, [(1, 7), (1, 5), (3, 4), (2, 7), (11, 13), (9, 17), (15, 19)]⟩,
  ⟨true, [(1, 7), (1, 5), (3, 4), (11, 13), (2, 7), (9, 15), (17, 19)]⟩
]

def rawGroup13 : List Projection := [
  ⟨true, [(1, 7), (1, 5), (3, 4), (11, 13), (9, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (0, 5), (2, 7), (9, 11), (13, 16), (15, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (0, 5), (2, 7), (9, 13), (11, 16), (15, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (0, 5), (2, 7), (11, 13), (9, 16), (15, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (0, 5), (9, 11), (2, 7), (13, 14), (17, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (0, 5), (9, 11), (13, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (0, 5), (9, 13), (2, 7), (11, 14), (17, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (0, 5), (9, 13), (11, 14), (2, 7), (17, 19)]⟩
]

def rawGroup14 : List Projection := [
  ⟨true, [(1, 7), (2, 4), (0, 5), (11, 13), (2, 7), (9, 14), (17, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (0, 5), (11, 13), (9, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (2, 7), (0, 5), (9, 11), (15, 16), (13, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (2, 7), (0, 5), (9, 15), (11, 16), (13, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (2, 7), (0, 5), (11, 15), (9, 16), (13, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (2, 7), (9, 11), (0, 5), (14, 17), (13, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (9, 11), (0, 5), (2, 7), (12, 15), (17, 19)]⟩,
  ⟨true, [(1, 7), (2, 4), (9, 11), (0, 5), (12, 15), (2, 7), (17, 19)]⟩
]

def rawGroup15 : List Projection := [
  ⟨true, [(1, 7), (2, 4), (9, 11), (2, 7), (0, 5), (12, 17), (15, 19)]⟩,
  ⟨true, [(1, 7), (2, 7), (0, 5), (2, 4), (9, 13), (15, 16), (11, 19)]⟩,
  ⟨true, [(1, 7), (2, 7), (0, 5), (2, 4), (9, 15), (13, 16), (11, 19)]⟩,
  ⟨true, [(1, 7), (2, 7), (0, 5), (2, 4), (13, 15), (9, 16), (11, 19)]⟩,
  ⟨true, [(1, 7), (2, 7), (0, 5), (9, 13), (2, 4), (14, 17), (11, 19)]⟩,
  ⟨true, [(1, 7), (2, 7), (1, 5), (3, 4), (13, 15), (9, 17), (11, 19)]⟩,
  ⟨true, [(1, 7), (2, 7), (2, 4), (0, 5), (9, 13), (15, 16), (11, 19)]⟩,
  ⟨true, [(1, 7), (2, 7), (2, 4), (0, 5), (9, 15), (13, 16), (11, 19)]⟩
]

def rawGroup16 : List Projection := [
  ⟨true, [(1, 7), (2, 7), (2, 4), (0, 5), (13, 15), (9, 16), (11, 19)]⟩,
  ⟨true, [(1, 7), (2, 7), (2, 4), (9, 13), (0, 5), (14, 17), (11, 19)]⟩,
  ⟨true, [(1, 7), (2, 7), (3, 4), (1, 5), (13, 15), (9, 17), (11, 19)]⟩,
  ⟨true, [(1, 7), (3, 4), (1, 5), (2, 7), (11, 13), (9, 17), (15, 19)]⟩,
  ⟨true, [(1, 7), (3, 4), (1, 5), (11, 13), (2, 7), (9, 15), (17, 19)]⟩,
  ⟨true, [(1, 7), (3, 4), (1, 5), (11, 13), (9, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(1, 7), (3, 4), (2, 7), (1, 5), (11, 15), (9, 17), (13, 19)]⟩,
  ⟨true, [(2, 4), (0, 4), (1, 6), (2, 7), (11, 13), (9, 17), (15, 19)]⟩
]

def rawGroup17 : List Projection := [
  ⟨true, [(2, 4), (0, 4), (1, 6), (11, 13), (2, 7), (9, 15), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 4), (1, 6), (11, 13), (9, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 4), (2, 7), (1, 6), (11, 15), (9, 17), (13, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (2, 7), (9, 11), (13, 16), (15, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (2, 7), (9, 13), (11, 16), (15, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (2, 7), (11, 13), (9, 16), (15, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (9, 11), (2, 7), (13, 14), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (9, 11), (13, 14), (2, 7), (17, 19)]⟩
]

def rawGroup18 : List Projection := [
  ⟨true, [(2, 4), (0, 5), (1, 7), (9, 13), (2, 7), (11, 14), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (9, 13), (11, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (11, 13), (2, 7), (9, 14), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (1, 7), (11, 13), (9, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (2, 7), (1, 7), (9, 11), (15, 16), (13, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (2, 7), (1, 7), (9, 15), (11, 16), (13, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (2, 7), (1, 7), (11, 15), (9, 16), (13, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (2, 7), (9, 11), (1, 7), (14, 17), (13, 19)]⟩
]

def rawGroup19 : List Projection := [
  ⟨true, [(2, 4), (0, 5), (9, 11), (1, 7), (2, 7), (12, 15), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (9, 11), (1, 7), (12, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (0, 5), (9, 11), (2, 7), (1, 7), (12, 17), (15, 19)]⟩,
  ⟨true, [(2, 4), (1, 6), (0, 4), (2, 7), (11, 13), (9, 17), (15, 19)]⟩,
  ⟨true, [(2, 4), (1, 6), (0, 4), (11, 13), (2, 7), (9, 15), (17, 19)]⟩,
  ⟨true, [(2, 4), (1, 6), (0, 4), (11, 13), (9, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (1, 6), (2, 7), (0, 4), (11, 15), (9, 17), (13, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (0, 5), (2, 7), (9, 11), (13, 16), (15, 19)]⟩
]

def rawGroup20 : List Projection := [
  ⟨true, [(2, 4), (1, 7), (0, 5), (2, 7), (9, 13), (11, 16), (15, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (0, 5), (2, 7), (11, 13), (9, 16), (15, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (0, 5), (9, 11), (2, 7), (13, 14), (17, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (0, 5), (9, 11), (13, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (0, 5), (9, 13), (2, 7), (11, 14), (17, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (0, 5), (9, 13), (11, 14), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (0, 5), (11, 13), (2, 7), (9, 14), (17, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (0, 5), (11, 13), (9, 14), (2, 7), (17, 19)]⟩
]

def rawGroup21 : List Projection := [
  ⟨true, [(2, 4), (1, 7), (2, 7), (0, 5), (9, 11), (15, 16), (13, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (2, 7), (0, 5), (9, 15), (11, 16), (13, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (2, 7), (0, 5), (11, 15), (9, 16), (13, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (2, 7), (9, 11), (0, 5), (14, 17), (13, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (9, 11), (0, 5), (2, 7), (12, 15), (17, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (9, 11), (0, 5), (12, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(2, 4), (1, 7), (9, 11), (2, 7), (0, 5), (12, 17), (15, 19)]⟩,
  ⟨true, [(2, 4), (2, 7), (0, 4), (1, 6), (13, 15), (9, 17), (11, 19)]⟩
]

def rawGroup22 : List Projection := [
  ⟨true, [(2, 4), (2, 7), (0, 5), (1, 7), (9, 13), (15, 16), (11, 19)]⟩,
  ⟨true, [(2, 4), (2, 7), (0, 5), (1, 7), (9, 15), (13, 16), (11, 19)]⟩,
  ⟨true, [(2, 4), (2, 7), (0, 5), (1, 7), (13, 15), (9, 16), (11, 19)]⟩,
  ⟨true, [(2, 4), (2, 7), (0, 5), (9, 13), (1, 7), (14, 17), (11, 19)]⟩,
  ⟨true, [(2, 4), (2, 7), (1, 6), (0, 4), (13, 15), (9, 17), (11, 19)]⟩,
  ⟨true, [(2, 4), (2, 7), (1, 7), (0, 5), (9, 13), (15, 16), (11, 19)]⟩,
  ⟨true, [(2, 4), (2, 7), (1, 7), (0, 5), (9, 15), (13, 16), (11, 19)]⟩,
  ⟨true, [(2, 4), (2, 7), (1, 7), (0, 5), (13, 15), (9, 16), (11, 19)]⟩
]

def rawGroup23 : List Projection := [
  ⟨true, [(2, 4), (2, 7), (1, 7), (9, 13), (0, 5), (14, 17), (11, 19)]⟩,
  ⟨true, [(2, 7), (0, 4), (1, 6), (2, 4), (11, 13), (15, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (0, 4), (1, 6), (11, 13), (2, 4), (15, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (0, 4), (2, 4), (1, 6), (11, 15), (13, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (0, 5), (1, 7), (2, 4), (11, 13), (15, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (0, 5), (1, 7), (2, 4), (11, 15), (13, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (0, 5), (1, 7), (2, 4), (13, 15), (11, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (0, 5), (1, 7), (11, 13), (2, 4), (14, 17), (9, 19)]⟩
]

def rawGroup24 : List Projection := [
  ⟨true, [(2, 7), (0, 5), (2, 4), (1, 7), (11, 13), (15, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (0, 5), (2, 4), (1, 7), (11, 15), (13, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (0, 5), (2, 4), (1, 7), (13, 15), (11, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (0, 5), (2, 4), (11, 13), (1, 7), (14, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 5), (1, 7), (3, 4), (11, 15), (13, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 5), (3, 4), (1, 7), (11, 13), (15, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 5), (3, 4), (11, 13), (1, 7), (15, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 6), (0, 4), (2, 4), (11, 13), (15, 17), (9, 19)]⟩
]

def rawGroup25 : List Projection := [
  ⟨true, [(2, 7), (1, 6), (0, 4), (11, 13), (2, 4), (15, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 6), (2, 4), (0, 4), (11, 15), (13, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 7), (0, 5), (2, 4), (11, 13), (15, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 7), (0, 5), (2, 4), (11, 15), (13, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 7), (0, 5), (2, 4), (13, 15), (11, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 7), (0, 5), (11, 13), (2, 4), (14, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 7), (1, 5), (3, 4), (13, 15), (11, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 7), (2, 4), (0, 5), (11, 13), (15, 16), (9, 19)]⟩
]

def rawGroup26 : List Projection := [
  ⟨true, [(2, 7), (1, 7), (2, 4), (0, 5), (11, 15), (13, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 7), (2, 4), (0, 5), (13, 15), (11, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 7), (2, 4), (11, 13), (0, 5), (14, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (1, 7), (3, 4), (1, 5), (13, 15), (11, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (2, 4), (0, 4), (1, 6), (13, 15), (11, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (2, 4), (0, 5), (1, 7), (11, 13), (15, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (2, 4), (0, 5), (1, 7), (11, 15), (13, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (2, 4), (0, 5), (1, 7), (13, 15), (11, 16), (9, 19)]⟩
]

def rawGroup27 : List Projection := [
  ⟨true, [(2, 7), (2, 4), (0, 5), (11, 13), (1, 7), (14, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (2, 4), (1, 6), (0, 4), (13, 15), (11, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (2, 4), (1, 7), (0, 5), (11, 13), (15, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (2, 4), (1, 7), (0, 5), (11, 15), (13, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (2, 4), (1, 7), (0, 5), (13, 15), (11, 16), (9, 19)]⟩,
  ⟨true, [(2, 7), (2, 4), (1, 7), (11, 13), (0, 5), (14, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (3, 4), (1, 5), (1, 7), (11, 13), (15, 17), (9, 19)]⟩,
  ⟨true, [(2, 7), (3, 4), (1, 5), (11, 13), (1, 7), (15, 17), (9, 19)]⟩
]

def rawGroup28 : List Projection := [
  ⟨true, [(2, 7), (3, 4), (1, 7), (1, 5), (11, 15), (13, 17), (9, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (1, 7), (2, 7), (9, 11), (13, 17), (15, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (1, 7), (9, 11), (2, 7), (13, 15), (17, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (1, 7), (9, 11), (13, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (2, 7), (1, 7), (9, 11), (15, 17), (13, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (2, 7), (9, 11), (1, 7), (15, 17), (13, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (9, 11), (1, 7), (2, 7), (13, 15), (17, 19)]⟩,
  ⟨true, [(3, 4), (1, 5), (9, 11), (1, 7), (13, 15), (2, 7), (17, 19)]⟩
]

def rawGroup29 : List Projection := [
  ⟨true, [(3, 4), (1, 5), (9, 11), (2, 7), (1, 7), (13, 17), (15, 19)]⟩,
  ⟨true, [(3, 4), (1, 7), (1, 5), (2, 7), (9, 13), (11, 17), (15, 19)]⟩,
  ⟨true, [(3, 4), (1, 7), (1, 5), (9, 13), (2, 7), (11, 15), (17, 19)]⟩,
  ⟨true, [(3, 4), (1, 7), (1, 5), (9, 13), (11, 15), (2, 7), (17, 19)]⟩,
  ⟨true, [(3, 4), (1, 7), (2, 7), (1, 5), (9, 15), (11, 17), (13, 19)]⟩,
  ⟨true, [(3, 4), (2, 7), (1, 5), (1, 7), (9, 13), (15, 17), (11, 19)]⟩,
  ⟨true, [(3, 4), (2, 7), (1, 5), (9, 13), (1, 7), (15, 17), (11, 19)]⟩,
  ⟨true, [(3, 4), (2, 7), (1, 7), (1, 5), (9, 15), (13, 17), (11, 19)]⟩
]

def rawRoster : List Projection := rawGroup0 ++ rawGroup1 ++ rawGroup2 ++ rawGroup3 ++ rawGroup4 ++ rawGroup5 ++ rawGroup6 ++ rawGroup7 ++ rawGroup8 ++ rawGroup9 ++ rawGroup10 ++ rawGroup11 ++ rawGroup12 ++ rawGroup13 ++ rawGroup14 ++ rawGroup15 ++ rawGroup16 ++ rawGroup17 ++ rawGroup18 ++ rawGroup19 ++ rawGroup20 ++ rawGroup21 ++ rawGroup22 ++ rawGroup23 ++ rawGroup24 ++ rawGroup25 ++ rawGroup26 ++ rawGroup27 ++ rawGroup28 ++ rawGroup29

private def highPrice (p : Projection) : Bool :=
  (List.range 128).all
    (fun phases => decide (2 < ((List.range 11).filter (inverted p phases).testBit).length))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price0 : rawGroup0.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price1 : rawGroup1.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price2 : rawGroup2.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price3 : rawGroup3.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price4 : rawGroup4.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price5 : rawGroup5.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price6 : rawGroup6.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price7 : rawGroup7.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price8 : rawGroup8.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price9 : rawGroup9.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price10 : rawGroup10.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price11 : rawGroup11.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price12 : rawGroup12.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price13 : rawGroup13.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price14 : rawGroup14.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price15 : rawGroup15.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price16 : rawGroup16.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price17 : rawGroup17.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price18 : rawGroup18.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price19 : rawGroup19.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price20 : rawGroup20.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price21 : rawGroup21.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price22 : rawGroup22.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price23 : rawGroup23.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price24 : rawGroup24.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price25 : rawGroup25.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price26 : rawGroup26.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price27 : rawGroup27.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price28 : rawGroup28.all highPrice = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem price29 : rawGroup29.all highPrice = true := by decide +kernel

private theorem noBudget : rawRoster.all highPrice = true := by
  simp only [rawRoster, List.all_append, price0, price1, price2, price3, price4, price5, price6, price7, price8, price9, price10, price11, price12, price13, price14, price15, price16, price17, price18, price19, price20, price21, price22, price23, price24, price25, price26, price27, price28, price29, Bool.true_and]

theorem raw_impossible {p : Projection} {phase : Nat} (mem : p ∈ rawRoster)
    (fits : Admissible p phase) : False := by
  have checks := List.all_eq_true.mp noBudget p mem
  have excessive := List.all_eq_true.mp checks phase (List.mem_range.mpr fits.phaseRange)
  exact (Nat.not_lt_of_ge fits.budget) (of_decide_eq_true excessive)

theorem raw_of_sorted {p : Projection} (h : p ∈ sortedRoster) : p ∈ rawRoster := by
  have all : sortedRoster.all (fun p => decide (p ∈ rawRoster)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p h)

end L127557.Aig.BinaryOrder

namespace L127557.Aig.BinaryOrder

private def staysInRoster (p : Projection) (cut : Nat) : Bool :=
  if (nodeAt p (cut + 1)).2 / 2 < 4 + cut then decide (exchange p cut ∈ rawRoster) else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup0 : rawGroup0.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup1 : rawGroup1.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup2 : rawGroup2.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup3 : rawGroup3.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup4 : rawGroup4.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup5 : rawGroup5.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup6 : rawGroup6.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup7 : rawGroup7.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup8 : rawGroup8.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup9 : rawGroup9.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup10 : rawGroup10.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup11 : rawGroup11.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup12 : rawGroup12.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup13 : rawGroup13.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup14 : rawGroup14.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup15 : rawGroup15.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup16 : rawGroup16.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup17 : rawGroup17.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup18 : rawGroup18.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup19 : rawGroup19.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup20 : rawGroup20.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup21 : rawGroup21.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup22 : rawGroup22.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup23 : rawGroup23.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup24 : rawGroup24.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup25 : rawGroup25.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup26 : rawGroup26.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup27 : rawGroup27.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup28 : rawGroup28.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exchangeGroup29 : rawGroup29.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

private theorem swaps_checked : rawRoster.all
    (fun p => (List.range 3).all (staysInRoster p)) = true := by
  simp only [rawRoster, List.all_append, exchangeGroup0, exchangeGroup1, exchangeGroup2, exchangeGroup3, exchangeGroup4, exchangeGroup5, exchangeGroup6, exchangeGroup7, exchangeGroup8, exchangeGroup9, exchangeGroup10, exchangeGroup11, exchangeGroup12, exchangeGroup13, exchangeGroup14, exchangeGroup15, exchangeGroup16, exchangeGroup17, exchangeGroup18, exchangeGroup19, exchangeGroup20, exchangeGroup21, exchangeGroup22, exchangeGroup23, exchangeGroup24, exchangeGroup25, exchangeGroup26, exchangeGroup27, exchangeGroup28, exchangeGroup29, Bool.true_and]

private theorem roster_closed {p : Projection} (known : p ∈ rawRoster) {cut : Nat}
    (firstFour : cut < 3) (independent : Independent p cut) : exchange p cut ∈ rawRoster := by
  have covered := List.all_eq_true.mp swaps_checked p known
  have actual := List.all_eq_true.mp covered cut (List.mem_range.mpr firstFour)
  unfold staysInRoster at actual
  unfold Independent at independent
  rw [ite_eq_left independent] at actual
  exact of_decide_eq_true actual

theorem raw_roster_complete_of_sorted
    (classified : ∀ p, Logical p → FrontOrdered p → p ∈ sortedRoster)
    {p : Projection} (logical : Logical p) : p ∈ rawRoster := by
  have visit : ∀ n (q : Projection), frontWeight q = n → Logical q → q ∈ rawRoster := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n prior =>
      intro q weight legal
      by_cases ordered : FrontOrdered q
      · exact raw_of_sorted (classified q legal ordered)
      · unfold FrontOrdered at ordered
        push Not at ordered
        obtain ⟨cut, firstFour, decrease⟩ := ordered
        have independence := independent_of_decrease legal firstFour decrease
        have smaller := exchange_decreases legal firstFour decrease
        rw [weight] at smaller
        have after := prior _ smaller (exchange q cut) rfl (exchange_logical legal firstFour independence)
        have restored := roster_closed after firstFour (exchange_independent legal firstFour)
        rwa [exchange_inverse legal firstFour] at restored
  exact visit (frontWeight p) p rfl logical

end L127557.Aig.BinaryOrder

namespace L127557.Aig.BinaryOrder.Check

def packWords : List Nat → Nat
  | [] => 0
  | x :: xs => (packWords xs <<< 16) ||| x

def laneOnes : Nat → Nat
  | 0 => 0
  | n + 1 => (laneOnes n <<< 16) + 1

def smear : Nat → Nat → Nat
  | 0, w => w
  | width + 1, w =>
    let spread := smear width w
    spread ||| (spread >>> (2 ^ width))

def broadMay (packed ones mask needed : Nat) : Bool :=
  let diff := (packed &&& (ones * mask)) ^^^ (ones * needed)
  (smear 4 diff &&& ones) != ones

def matchingLanes (packed ones mask needed : Nat) : Nat :=
  let diff := (packed &&& (ones * mask)) ^^^ (ones * needed)
  (smear 4 diff &&& ones) ^^^ ones

def allLanes : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, present, first, check => if present = 0 then true else check first
  | depth + 1, present, first, check =>
    if present = 0 then true else
      let half := 2 ^ depth
      let split := 16 * half
      allLanes depth (present &&& ((1 <<< split) - 1)) first check &&
      allLanes depth (present >>> split) (first + half) check

theorem pack_bit (words : List Nat) (small : ∀ x ∈ words, x < 2 ^ 16)
    {i bit value : Nat} (atI : words[i]? = some value) (inside : bit < 16) :
    (packWords words).testBit (16 * i + bit) = value.testBit bit := by
  induction words generalizing i with
  | nil => simp at atI
  | cons x rest ih =>
    have xSmall := small x (by simp)
    cases i with
    | zero =>
      have eq : x = value := by simpa using atI
      subst value
      simp [packWords, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le_of_lt inside]
    | succ i =>
      have before : 16 ≤ 16 * (i + 1) + bit := by omega
      have larger : (x.testBit (16 * (i + 1) + bit)) = false :=
        Nat.testBit_lt_two_pow (xSmall.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two before))
      simp only [packWords, Nat.testBit_or, Nat.testBit_shiftLeft, before, decide_true, Bool.true_and,
        larger, Bool.or_false]
      rw [show 16 * (i + 1) + bit - 16 = 16 * i + bit by omega]
      exact ih (fun y mem => small y (List.mem_cons_of_mem _ mem)) (by simpa using atI)

theorem pack_bound (words : List Nat) (small : ∀ x ∈ words, x < 2 ^ 16) :
    packWords words < 2 ^ (16 * words.length) := by
  induction words with
  | nil => simp [packWords]
  | cons word rest ih =>
    have restBound := ih (fun w mem => small w (List.mem_cons_of_mem _ mem))
    have perWord := small word (by simp)
    simp only [packWords, List.length_cons, Nat.mul_add, Nat.mul_one]
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right restBound (Nat.two_pow_pos _)
    · exact perWord.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

private theorem ones_mul (length value : Nat) (small : value < 2 ^ 16) :
    laneOnes length * value = packWords (List.replicate length value) := by
  induction length with
  | zero => simp [laneOnes, packWords]
  | succ n ih =>
    rw [laneOnes, Nat.add_mul, Nat.one_mul, Nat.shiftLeft_eq, Nat.mul_right_comm, ih,
      ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt small]
    rfl

private theorem cross_zero (x y : Nat) (small : y < 2 ^ 16) : (x <<< 16) &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [Nat.testBit_and, Nat.testBit_shiftLeft]
  by_cases lo : bit < 16
  · simp [show ¬16 ≤ bit by omega]
  · have zero := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 16 ≤ bit)))
    simp [zero]

theorem pack_take_and (words : List Nat) (count constant : Nat) (enough : count ≤ words.length)
    (small : ∀ w ∈ words, w < 2 ^ 16) (cSmall : constant < 2 ^ 16) :
    packWords ((words.take count).map (fun w => w &&& constant)) =
      packWords words &&& (laneOnes count * constant) := by
  induction count generalizing words with
  | zero => simp [packWords, laneOnes]
  | succ count ih =>
    cases words with
    | nil => simp at enough
    | cons word rest =>
      have wordSmall := small word (by simp)
      have less : count ≤ rest.length := by simpa using enough
      have columns := ih rest less (fun w mem => small w (List.mem_cons_of_mem _ mem))
      have rep : laneOnes (count + 1) * constant =
          ((laneOnes count * constant) <<< 16) ||| constant := by
        rw [laneOnes, Nat.add_mul, Nat.one_mul, Nat.shiftLeft_eq, Nat.mul_right_comm,
          ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt cSmall]
      simp only [List.take_succ_cons, List.map_cons, packWords]
      rw [columns, Nat.shiftLeft_and_distrib, rep, Nat.and_or_distrib_left,
        Nat.and_or_distrib_right, Nat.and_or_distrib_right,
        Nat.and_comm word ((laneOnes count * constant) <<< 16), cross_zero _ _ wordSmall,
        cross_zero _ _ cSmall]
      simp

theorem pack_append (front rest : List Nat) :
    packWords (front ++ rest) = (packWords rest <<< (16 * front.length)) ||| packWords front := by
  induction front with
  | nil => simp [packWords]
  | cons word front ih =>
    simp only [List.cons_append, List.length_cons, packWords, ih,
      Nat.shiftLeft_or_distrib, Nat.or_assoc]
    have shifts (a r s : Nat) : (a <<< r) <<< s = a <<< (r + s) := by
      simp only [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]
    rw [shifts, show 16 * front.length + 16 = 16 * (front.length + 1) by omega]

private theorem lane_bit {n value i j : Nat} (h : i < n) (inside : j < 16)
    (small : value < 2 ^ 16) :
    (laneOnes n * value).testBit (16 * i + j) = value.testBit j := by
  rw [ones_mul n value small]
  apply pack_bit (List.replicate n value) _ _ inside
  · intro x hx
    rw [List.mem_replicate] at hx
    rw [hx.2]
    exact small
  · simp [h]

private theorem smear_zero (width word start : Nat)
    (zero : ∀ j < 2 ^ width, word.testBit (start + j) = false) :
    (smear width word).testBit start = false := by
  induction width generalizing start with
  | zero => simpa [smear] using zero 0 (by decide)
  | succ width ih =>
    simp only [smear, Nat.testBit_or, Nat.testBit_shiftRight]
    have up : (smear width word).testBit (2 ^ width + start) = false := by
      apply ih
      intro j h
      rw [show 2 ^ width + start + j = start + (2 ^ width + j) by omega]
      exact zero (2 ^ width + j) (by rw [Nat.pow_succ]; omega)
    rw [ih start (fun j h => zero j (by rw [Nat.pow_succ]; omega)), up]
    rfl

private theorem unmarked {words : List Nat} {mask needed value i : Nat}
    (small : ∀ x ∈ words, x < 2 ^ 16)
    (maskSmall : mask < 2 ^ 16) (neededSmall : needed < 2 ^ 16)
    (get : words[i]? = some value) (matched : value &&& mask = needed) :
    let spread := laneOnes words.length
    let diff := (packWords words &&& (spread * mask)) ^^^ (spread * needed)
    (smear 4 diff).testBit (16 * i) = false ∧ spread.testBit (16 * i) = true := by
  have hi := (List.getElem?_eq_some_iff.mp get).1
  let spread := laneOnes words.length
  let diff := (packWords words &&& (spread * mask)) ^^^ (spread * needed)
  have spreadBit : spread.testBit (16 * i) = true := by
    have h := lane_bit (value := 1) (j := 0) hi (by decide) (by decide)
    simpa [spread] using h
  have zero (j : Nat) (hj : j < 2 ^ 4) : diff.testBit (16 * i + j) = false := by
    have bound : j < 16 := by simpa using hj
    have hb := congrArg (fun z : Nat => z.testBit j) matched
    simp only [diff, spread, Nat.testBit_xor, Nat.testBit_and, pack_bit _ small get bound,
      lane_bit hi bound maskSmall, lane_bit hi bound neededSmall, Nat.testBit_and] at hb ⊢
    rw [hb, Bool.xor_self]
  have bit := smear_zero 4 diff (16 * i) zero
  exact ⟨bit, spreadBit⟩

theorem broadMay_of_match {words : List Nat} {mask needed value : Nat}
    (small : ∀ x ∈ words, x < 2 ^ 16)
    (maskSmall : mask < 2 ^ 16) (neededSmall : needed < 2 ^ 16)
    (member : value ∈ words) (matched : value &&& mask = needed) :
    broadMay (packWords words) (laneOnes words.length) mask needed = true := by
  obtain ⟨i, hi, atI⟩ := List.getElem_of_mem member
  have get : words[i]? = some value := List.getElem?_eq_some_iff.mpr ⟨hi, atI⟩
  obtain ⟨bit, spreadBit⟩ := unmarked small maskSmall neededSmall get matched
  apply bne_iff_ne.mpr
  intro equal
  have contradiction := congrArg (fun z : Nat => z.testBit (16 * i)) equal
  simp only [Nat.testBit_and, bit, Bool.false_and, spreadBit] at contradiction
  cases contradiction

theorem matchingLane_of_match {words : List Nat} {mask needed value i : Nat}
    (small : ∀ x ∈ words, x < 2 ^ 16)
    (maskSmall : mask < 2 ^ 16) (neededSmall : needed < 2 ^ 16)
    (get : words[i]? = some value) (matched : value &&& mask = needed) :
    (matchingLanes (packWords words) (laneOnes words.length) mask needed).testBit (16 * i) = true := by
  obtain ⟨bit, spreadBit⟩ := unmarked small maskSmall neededSmall get matched
  simp only [matchingLanes, Nat.testBit_xor, Nat.testBit_and, bit, spreadBit]
  decide

theorem allLanes_covers {depth present first i : Nat} {check : Nat → Bool}
    (bound : i < 2 ^ depth) (active : present.testBit (16 * i) = true)
    (verified : allLanes depth present first check = true) : check (first + i) = true := by
  have nonzero : present ≠ 0 := by
    intro eq
    simp [eq] at active
  induction depth generalizing present first i with
  | zero =>
    have iz : i = 0 := by simpa using bound
    subst i
    simpa [allLanes, nonzero] using verified
  | succ depth ih =>
    simp only [allLanes, nonzero, ite_false] at verified
    have parts := Bool.and_eq_true_iff.mp verified
    by_cases left : i < 2 ^ depth
    · have keep : (present &&& ((1 <<< (16 * 2 ^ depth)) - 1)).testBit (16 * i) = true := by
        rw [Nat.one_shiftLeft, Nat.testBit_and, active, Nat.testBit_two_pow_sub_one]
        simp [show 16 * i < 16 * 2 ^ depth by omega]
      apply ih left keep parts.1
      intro eq
      simp [eq] at keep
    · have ix : i - 2 ^ depth < 2 ^ depth := by rw [Nat.pow_succ] at bound; omega
      have keep : (present >>> (16 * 2 ^ depth)).testBit (16 * (i - 2 ^ depth)) = true := by
        rw [Nat.testBit_shiftRight]
        simpa only [show 16 * 2 ^ depth + 16 * (i - 2 ^ depth) = 16 * i by omega] using active
      have nz : present >>> (16 * 2 ^ depth) ≠ 0 := by
        intro eq
        simp [eq] at keep
      have hit := ih ix keep parts.2 nz
      simpa only [show first + 2 ^ depth + (i - 2 ^ depth) = first + i by omega] using hit

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

def rawWords : Nat := 0xff00f0f0ccccaaaa

def wireAt (words wire : Nat) : Nat := (words >>> (16 * wire)) &&& 65535

def putWire (words wire value : Nat) : Nat :=
  words ||| (value <<< (16 * wire))

def literalAt (words literal : Nat) : Nat :=
  let v := wireAt words (literal / 2)
  if literal % 2 == 0 then v else v ^^^ 65535

def meet (words : Nat) (inputs : Nat × Nat) : Nat :=
  literalAt words inputs.1 &&& literalAt words inputs.2

def aigWords (nodes : List (Nat × Nat)) : Nat :=
  nodes.zipIdx.foldl (fun words (inputs, i) => putWire words (4 + i) (meet words inputs)) rawWords

def careBits (word : Nat) : Nat :=
  ((word >>> 1) &&& 1) ||| ((word >>> 2) &&& 14) |||
    ((word >>> 6) &&& 112) ||| ((word >>> 7) &&& 128)

def careNorm (word : Nat) : Nat :=
  let care := careBits word
  if care % 2 == 0 then care >>> 1 else (care ^^^ 255) >>> 1

def rawSeen : Nat := (1 <<< 106) ||| (1 <<< 89) ||| (1 <<< 102) ||| (1 <<< 120)

def containsWord (seen word : Nat) : Bool := ((seen >>> word) &&& 1) == 1

def addWord (seen word : Nat) : Nat := seen ||| (1 <<< word)

def pairs (wires : Nat) : List (Nat × Nat) :=
  (List.range (2 * wires)).flatMap fun right =>
    (List.range (2 * (right / 2))).map fun left => (left, right)

def clipContains (available needed : Nat) : Bool :=
  (available &&& needed) == needed

def target (flip : Bool) : Nat := if flip then 0xca13 else 0x35ec

def addReady (old : List (Nat × Nat)) (wire word needed : Nat) : List (Nat × Nat) :=
  let negated := word ^^^ 65535
  let withTrue := if clipContains word needed then (wire * 2, word) :: old else old
  if clipContains negated needed then (wire * 2 + 1, negated) :: withTrue else withTrue

def ready (words needed : Nat) : List (Nat × Nat) :=
  (List.range 8).foldl (fun soFar i => addReady soFar i (wireAt words i) needed) []

structure Prefix where
  wire : Nat
  words : Nat
  seen : Nat
  positive : List (Nat × Nat)
  negative : List (Nat × Nat)
  reverse : List (Nat × Nat)

def initial : Prefix := ⟨4, rawWords, rawSeen, [], [], []⟩

def extend (state : Prefix) (inputs : Nat × Nat) : Option Prefix :=
  let word := meet state.words inputs
  let norm := careNorm word
  if norm == 0 || containsWord state.seen norm then none else
    some ⟨state.wire + 1, putWire state.words state.wire word, addWord state.seen norm,
      addReady state.positive state.wire word (target false),
      addReady state.negative state.wire word (target true), inputs :: state.reverse⟩

def respects (state : Prefix) (inputs : Nat × Nat) : Bool :=
  match state.reverse with
  | [] => true
  | previous :: _ => decide (key previous ≤ key inputs)

def extendSorted (state : Prefix) (inputs : Nat × Nat) : Option Prefix :=
  if respects state inputs then extend state inputs else none

def classifyMatch (state : Prefix) (flip : Bool) (p q r : Nat × Nat) : Bool :=
  let proj : Projection := ⟨flip, state.reverse.reverse ++ [p, q, r]⟩
  sortedRoster.any fun candidate => decide (proj = candidate)

def packedMeets (state : Prefix) : Nat :=
  let words := state.words
  let vector := packWords ((List.range 16).map (literalAt words))
  (List.range 16).foldr (fun right acc =>
    let width := 2 * (right / 2)
    let here := vector &&& (laneOnes width * literalAt words right)
    (acc <<< (16 * width)) ||| here) 0

def hitLanes : Nat := laneOnes 112

def checkMeets (state : Prefix) (packed mask needed : Nat) (check : (Nat × Nat) → Bool) : Bool :=
  if broadMay packed hitLanes mask needed then
    let sources := ready state.words needed
    sources.all fun right => sources.all fun left =>
      if left.1 / 2 < right.1 / 2 && (left.2 &&& right.2 &&& mask) == needed
      then check (left.1, right.1) else true
  else true

def checkAttached (state : Prefix) (packed : Nat) (flip negative : Bool) (x : Nat × Nat) : Bool :=
  let goal := target flip
  let needed := if negative then x.2 ^^^ goal else goal
  let final := (x.1, 18 + negative.toNat)
  (ready state.words needed).all fun y =>
    let mask := x.2 &&& y.2
    checkMeets state packed mask needed
      (fun p => classifyMatch state flip p (y.1, 16) final) &&
    checkMeets state packed mask (mask ^^^ needed)
      (fun p => classifyMatch state flip p (y.1, 17) final)

def checkParallel (state : Prefix) (packed : Nat) (flip negative : Bool) (q : Nat × Nat) : Bool :=
  let raw := meet state.words q
  let value := if negative then raw ^^^ 65535 else raw
  let goal := target flip
  if clipContains value goal then
    checkMeets state packed value goal
      (fun p => classifyMatch state flip p q (16, 18 + negative.toNat)) &&
    checkMeets state packed value (value ^^^ goal)
      (fun p => classifyMatch state flip p q (17, 18 + negative.toNat))
  else true

def pairTable : Array (Nat × Nat) := (pairs 8).toArray

def checkParallels (state : Prefix) (packed : Nat) (flip negative : Bool) : Bool :=
  let goal := target flip
  let eligible := matchingLanes packed hitLanes goal (if negative then 0 else goal)
  allLanes 7 eligible 0 fun i =>
    checkParallel state packed flip negative (pairTable[i]?.getD (0, 0))

def plainTail (state : Prefix) : Bool :=
  let packed := packedMeets state
  [false, true].all fun flip =>
    let roots := if flip then state.negative else state.positive
    roots.all (fun x => checkAttached state packed flip false x && checkAttached state packed flip true x) &&
    (checkParallels state packed flip false && checkParallels state packed flip true)

def edgeSpecs : List Nat := [0x510, 0x3013, 0x602, 0xd9]

def wantedEdges : Nat := packWords edgeSpecs

def edgeView (truth : Nat) : Nat :=
  packWords [((truth ^^^ (truth >>> 1)) &&& 0x510),
    ((truth ^^^ (truth >>> 2)) &&& 0x3013),
    ((truth ^^^ (truth >>> 4)) &&& 0x602),
    ((truth ^^^ (truth >>> 8)) &&& 0xd9)]

def pending (state : Prefix) : List Nat :=
  (List.range 8).filter fun w =>
    !(state.reverse.any fun p => p.1 / 2 == w || p.2 / 2 == w)

def mergeEdges (words : Nat) (chosen : List Nat) : Nat :=
  chosen.foldl (fun soFar w => soFar ||| edgeView (wireAt words w)) 0

def coverEdges : Nat → Nat → List Nat → Bool
  | 0, haveEdges, _ => haveEdges == wantedEdges
  | n + 1, haveEdges, options =>
    if haveEdges == wantedEdges then true else
      let need := (wantedEdges ^^^ haveEdges).log2
      options.any fun v => v.testBit need && coverEdges n (haveEdges ||| v) options

def checkSupport (state : Prefix) : Bool :=
  let must := pending state
  if must.length > 4 then false else
  let options := (List.range 8).map (fun wire => edgeView (wireAt state.words wire))
  coverEdges (4 - must.length) (mergeEdges state.words must) options

def checkTail (state : Prefix) : Bool :=
  if checkSupport state then plainTail state else true

def checkPrefix : Nat → Prefix → Bool
  | 0, state => checkTail state
  | fuel + 1, state => (pairs state.wire).all fun inputs =>
    match extendSorted state inputs with
    | none => true
    | some next => checkPrefix fuel next

def checkFirst (inputs : Nat × Nat) : Bool :=
  match extendSorted initial inputs with
  | none => true
  | some next => checkPrefix 3 next

def checkFirstTwo (first second : Nat × Nat) : Bool :=
  match (extendSorted initial first).bind (extendSorted · second) with
  | none => true
  | some next => checkPrefix 2 next

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

theorem extend_wire {state next : Prefix} {inputs : Nat × Nat}
    (h : extend state inputs = some next) : next.wire = state.wire + 1 := by
  dsimp only [extend] at h
  split at h
  · cases h
  · rw [← Option.some.inj h]

theorem extendSorted_wire {state next : Prefix} {inputs : Nat × Nat}
    (h : extendSorted state inputs = some next) : next.wire = state.wire + 1 := by
  unfold extendSorted at h
  split at h
  · exact extend_wire h
  · cases h

theorem checkFirst_eq (first : Nat × Nat) :
    checkFirst first = (pairs 5).all (checkFirstTwo first) := by
  unfold checkFirst checkFirstTwo
  cases he : extendSorted initial first with
  | none => simp [Option.bind]
  | some next =>
    have hw : next.wire = 5 := extendSorted_wire he
    simp only [checkPrefix, hw, Option.bind]

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

def viableSeconds (first : Nat × Nat) : List (Nat × Nat) :=
  (pairs 5).filter fun second => ((extendSorted initial first).bind (extendSorted · second)).isSome

theorem checkFirst_pruned (first : Nat × Nat) :
    checkFirst first = (viableSeconds first).all (checkFirstTwo first) := by
  rw [checkFirst_eq, viableSeconds, List.all_filter]
  congr 1
  funext second
  unfold checkFirstTwo
  cases (extendSorted initial first).bind (extendSorted · second) <;> rfl

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

open PEqualNP.MetaComplexity
open ReaderSupport (getD_snoc_len)

def rowInput (r : Nat) (i : Fin 4) : Bool := r.testBit i.val

def Ordered (nodes : List (Nat × Nat)) : Prop :=
  ∀ j l r, nodes[j]? = some (l, r) → l / 2 < r / 2 ∧ r / 2 < 4 + j

theorem word_bounded (state wire : Nat) : wireAt state wire < 2 ^ 16 :=
  Nat.and_lt_two_pow _ (by decide)

theorem literal_bounded (state lit : Nat) : literalAt state lit < 2 ^ 16 := by
  unfold literalAt
  split
  · exact word_bounded _ _
  · exact Nat.xor_lt_two_pow (word_bounded _ _) (by decide)

theorem meet_bounded (state : Nat) (gate : Nat × Nat) : meet state gate < 2 ^ 16 :=
  Nat.and_lt_two_pow _ (literal_bounded _ _)

private theorem mask_bit (r : Nat) (hr : r < 16) : (65535 : Nat).testBit r = true := by
  calc
    (65535 : Nat).testBit r = decide (r < 16) := Nat.testBit_two_pow_sub_one 16 r
    _ = true := decide_eq_true hr

private theorem bit_outside {x r : Nat} (hx : x < 2 ^ 16) (hr : 16 ≤ r) :
    x.testBit r = false :=
  Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hr))

theorem wire_bit (state wire r : Nat) (hr : r < 16) :
    (wireAt state wire).testBit r = state.testBit (16 * wire + r) := by
  simp [wireAt, Nat.testBit_and, Nat.testBit_shiftRight, mask_bit _ hr]

theorem earlier_wire {state new i j : Nat} (h : i < j) :
    wireAt (putWire state j new) i = wireAt state i := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases within : r < 16
  · rw [wire_bit _ _ _ within, wire_bit _ _ _ within]
    have below : ¬ 16 * j ≤ 16 * i + r := by omega
    simp [putWire, Nat.testBit_or, Nat.testBit_shiftLeft, below]
  · rw [bit_outside (word_bounded _ _) (by omega), bit_outside (word_bounded _ _) (by omega)]

theorem added_wire {state new j : Nat} (bound : state < 2 ^ (16 * j))
    (newBound : new < 2 ^ 16) : wireAt (putWire state j new) j = new := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases within : r < 16
  · rw [wire_bit _ _ _ within]
    have hb : state.testBit (16 * j + r) = false := Nat.testBit_lt_two_pow <|
      bound.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    simp [putWire, Nat.testBit_or, Nat.testBit_shiftLeft, hb]
  · rw [bit_outside (word_bounded _ _) (by omega), bit_outside newBound (by omega)]

theorem put_bound {state new j : Nat} (old : state < 2 ^ (16 * j)) (fresh : new < 2 ^ 16) :
    putWire state j new < 2 ^ (16 * (j + 1)) := by
  apply Nat.or_lt_two_pow
  · exact old.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  · rw [Nat.shiftLeft_eq, show 16 * (j + 1) = 16 + 16 * j by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right fresh (Nat.two_pow_pos _)

theorem aigWords_snoc (front : List (Nat × Nat)) (gate : Nat × Nat) :
    aigWords (front ++ [gate]) = putWire (aigWords front) (4 + front.length)
      (meet (aigWords front) gate) := by
  simp [aigWords, List.zipIdx_append]

theorem words_bound (nodes : List (Nat × Nat)) : aigWords nodes < 2 ^ (16 * (4 + nodes.length)) := by
  induction nodes using List.reverseRecOn with
  | nil => decide +kernel
  | append_singleton front gate ih =>
    rw [aigWords_snoc]
    simpa [List.length_append, Nat.add_assoc] using
      put_bound ih (meet_bounded (aigWords front) gate)

@[simp] theorem signals_length (nodes : List (Nat × Nat)) (input : Fin 4 → Bool) :
    (aigSignals nodes input).length = 4 + nodes.length := by
  induction nodes using List.reverseRecOn with
  | nil => simp [aigSignals]
  | append_singleton front gate ih =>
    rw [show aigSignals (front ++ [gate]) input = stepAig (aigSignals front input) gate by
      simp [aigSignals]]
    simp [stepAig, ih, Nat.add_assoc]

@[simp] theorem signals_snoc (front : List (Nat × Nat)) (gate : Nat × Nat) (input : Fin 4 → Bool) :
    aigSignals (front ++ [gate]) input = stepAig (aigSignals front input) gate := by
  simp [aigSignals]

theorem literal_bit {state : Nat} {signal : List Bool} {r l : Nat} (hr : r < 16)
    (h : (wireAt state (l / 2)).testBit r = signal.getD (l / 2) false) :
    (literalAt state l).testBit r = readLiteral signal l := by
  unfold literalAt readLiteral
  have masks := mask_bit r hr
  rcases Nat.mod_two_eq_zero_or_one l with hl | hl
  · simp [hl, h]
  · simp [hl, h, Nat.testBit_xor, masks]

private theorem raw_bits : ∀ (w : Fin 4) (r : Fin 16),
    (wireAt rawWords w.val).testBit r.val = r.val.testBit w.val := by
  decide +kernel

theorem wire_semantics (nodes : List (Nat × Nat)) (order : Ordered nodes)
    {w r : Nat} (hw : w < 4 + nodes.length) (hr : r < 16) :
    (wireAt (aigWords nodes) w).testBit r = (aigSignals nodes (rowInput r)).getD w false := by
  induction nodes using List.reverseRecOn generalizing w with
  | nil =>
    have wi : w < 4 := by simpa using hw
    change (wireAt rawWords w).testBit r = (List.ofFn (rowInput r)).getD w false
    rw [List.getD_eq_getElem _ _ (by simpa using wi), List.getElem_ofFn]
    exact raw_bits ⟨w, wi⟩ ⟨r, hr⟩
  | append_singleton front gate ih =>
    have frontOrder : Ordered front := by
      intro j a b hj
      have hlen : j < front.length := by
        by_contra! no
        simp [List.getElem?_eq_none_iff.mpr no] at hj
      exact order j a b (by simpa [List.getElem?_append_left hlen] using hj)
    rw [aigWords_snoc, signals_snoc]
    by_cases prior : w < 4 + front.length
    · rw [earlier_wire prior]
      unfold stepAig
      rw [List.getD_append _ _ _ _ (by simpa using prior)]
      exact ih frontOrder prior
    · simp only [List.length_append, List.length_singleton] at hw
      have this : w = 4 + front.length := by omega
      subst w
      have gateAt : (front ++ [gate])[front.length]? = some gate := by
        simp
      have ordered := order front.length gate.1 gate.2 (by rw [gateAt])
      have leftBound := ordered.1.trans ordered.2
      rw [added_wire (words_bound front) (meet_bounded _ _)]
      unfold stepAig meet
      rw [getD_snoc_len _ _ _ _ (signals_length _ _), Nat.testBit_and,
        literal_bit hr (ih frontOrder leftBound), literal_bit hr (ih frontOrder ordered.2)]

private theorem row_index : ∀ row : Fin 16, tableIndex (rowInput row.val) = row.val := by
  decide +kernel

theorem last_word {p : Projection}  (ok : Logical p) :
    wireAt (aigWords p.nodes) 10 = target p.flip := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 16
  · have h := wire_semantics p.nodes ok.ordered (w := 10) (by rw [ok.length]; decide) hr
    have out := ok.computes (rowInput r)
    rw [row_index ⟨r, hr⟩] at out
    simp only [evalAig, ok.length, readLiteral] at out
    cases hflip : p.flip
    · simpa [hflip, target, h] using out
    · rw [h, show target true = 0xca13 from rfl]
      have flipBit : (0xca13 : Nat).testBit r = !(0x35ec : Nat).testBit r := by
        have hb := Nat.testBit_xor (0x35ec : Nat) 65535 r
        rw [mask_bit _ hr, Bool.xor_true] at hb
        exact hb
      rw [flipBit]
      simpa [hflip, target] using congrArg (!·) out
  · have hb : target p.flip < 2 ^ 16 := by cases p.flip <;> decide
    rw [bit_outside (word_bounded _ _) (by omega), bit_outside hb (by omega)]

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

def RootsComplete (state : Prefix) : Prop :=
  ∀ (flip : Bool) (literal : Nat), literal / 2 < state.wire →
    clipContains (literalAt state.words literal) (target flip) = true →
    (literal, literalAt state.words literal) ∈ (if flip then state.negative else state.positive)

theorem literal_earlier {words w value l : Nat} (h : l / 2 < w) :
    literalAt (putWire words w value) l = literalAt words l := by
  simp [literalAt, earlier_wire h]

private theorem addReady_old {xs : List (Nat × Nat)} {n word goal : Nat} {pair : Nat × Nat}
    (h : pair ∈ xs) : pair ∈ addReady xs n word goal := by
  dsimp only [addReady]
  split <;> split <;> simp_all

private theorem addReady_here {xs : List (Nat × Nat)} {words literal needed : Nat}
    (covers : clipContains (literalAt words literal) needed = true) :
    (literal, literalAt words literal) ∈
      addReady xs (literal / 2) (wireAt words (literal / 2)) needed := by
  rcases Nat.mod_two_eq_zero_or_one literal with h | h
  · have lid : literal / 2 * 2 = literal := by omega
    simp [literalAt, h] at covers
    simp only [literalAt, h, ite_true, addReady, covers, lid]
    split <;> simp
  · have lid : literal / 2 * 2 + 1 = literal := by omega
    simp [literalAt, h] at covers
    simp [literalAt, h, addReady, covers, lid]

private theorem foldReady_old {words needed : Nat} {pair : Nat × Nat}
    (rest : List Nat) (old : List (Nat × Nat)) (h : pair ∈ old) :
    pair ∈ rest.foldl (fun acc i => addReady acc i (wireAt words i) needed) old := by
  induction rest generalizing old with
  | nil => exact h
  | cons i rest ih => exact ih _ (addReady_old h)

theorem ready_mem {words literal needed : Nat} (bound : literal / 2 < 8)
    (covers : clipContains (literalAt words literal) needed = true) :
    (literal, literalAt words literal) ∈ ready words needed := by
  obtain ⟨left, right, eq⟩ := List.append_of_mem (List.mem_range.mpr bound)
  unfold ready
  rw [eq, List.foldl_append, List.foldl_cons]
  exact foldReady_old right _ (addReady_here covers)

private theorem raw_no_roots : ∀ (flip : Bool) (literal : Fin 8),
    clipContains (literalAt rawWords literal.val) (target flip) = false := by
  decide +kernel

theorem roots_initial : RootsComplete initial := by
  intro flip literal bound covers
  have h := raw_no_roots flip ⟨literal, by change literal / 2 < 4 at bound; omega⟩
  change clipContains (literalAt rawWords literal) (target flip) = true at covers
  rw [covers] at h
  cases h

theorem extend_roots {state next : Prefix} {inputs : Nat × Nat}
    (bound : state.words < 2 ^ (16 * state.wire)) (complete : RootsComplete state)
    (extension : extend state inputs = some next) : RootsComplete next := by
  dsimp only [extend] at extension
  split at extension
  · cases extension
  · rw [← Option.some.inj extension]
    intro flip literal boundLater covers
    dsimp only at boundLater covers ⊢
    by_cases older : literal / 2 < state.wire
    · rw [literal_earlier older] at covers ⊢
      have root := complete flip literal older covers
      cases flip <;> exact addReady_old root
    · have current : literal / 2 = state.wire := by omega
      have newAt := added_wire bound (meet_bounded state.words inputs)
      have currentWord :
          wireAt (putWire state.words state.wire (meet state.words inputs))
            (literal / 2) = meet state.words inputs := by rw [current, newAt]
      have h := addReady_here (xs := if flip then state.negative else state.positive) covers
      rw [currentWord, current] at h
      cases flip <;> exact h

theorem contains_left {x y t : Nat} (h : x &&& y = t) : clipContains x t = true := by
  unfold clipContains
  rw [← h, ← Nat.and_assoc, Nat.and_self]
  exact Nat.beq_refl _

theorem contains_right {x y t : Nat} (h : x &&& y = t) : clipContains y t = true :=
  contains_left ((Nat.and_comm y x).trans h)

theorem subtract_clip {x y t : Nat} (bound : x < 2 ^ 16)
    (h : x &&& (y ^^^ 65535) = t) : x &&& y = x ^^^ t := by
  have mask : x &&& 65535 = x := Nat.and_two_pow_sub_one_of_lt_two_pow bound
  rw [Nat.and_xor_distrib_left, mask] at h
  calc
    x &&& y = ((x &&& y) ^^^ x) ^^^ x := by simp
    _ = t ^^^ x := by rw [h]
    _ = x ^^^ t := Nat.xor_comm ..

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

def careRow (i : Fin 8) : Nat := ([1, 3, 4, 5, 10, 11, 12, 14] : List Nat).getD i.val 0

private theorem careRow_bounded : ∀ i : Fin 8, careRow i < 16 := by
  decide +kernel

private theorem careBits_bit (word : Nat) (r : Fin 8) :
    (careBits word).testBit r.val = word.testBit (careRow r) := by
  fin_cases r <;>
    simp only [careBits, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft] <;>
    norm_num [careRow, Nat.testBit_eq_decide_div_mod_eq]

theorem careNorm_bit (word : Nat) (i : Fin 7) :
    (careNorm word).testBit i.val =
      (word.testBit (careRow i.succ) ^^ word.testBit 1) := by
  have first : (careBits word).testBit 0 = word.testBit 1 := careBits_bit word 0
  have next : (careBits word).testBit (1 + i.val) = word.testBit (careRow i.succ) := by
    simpa [Nat.add_comm] using careBits_bit word i.succ
  have flip : (255 : Nat).testBit (1 + i.val) = true := by
    calc
      (255 : Nat).testBit (1 + i.val) = decide (1 + i.val < 8) := Nat.testBit_two_pow_sub_one 8 _
      _ = true := decide_eq_true (by have := i.isLt; omega)
  change ((if careBits word % 2 == 0 then careBits word >>> 1
    else (careBits word ^^^ 255) >>> 1).testBit i.val) = _
  rcases Nat.mod_two_eq_zero_or_one (careBits word) with h | h
  · have zero : word.testBit 1 = false := first ▸ Nat.mod_two_eq_zero_iff_testBit_zero.mp h
    simp [h, zero, Nat.testBit_shiftRight, next]
  · have one : word.testBit 1 = true := first ▸ Nat.mod_two_eq_one_iff_testBit_zero.mp h
    simp [h, one, Nat.testBit_shiftRight, Nat.testBit_xor, flip, next]

private theorem careEq {x y : Nat} (eq : careNorm x = careNorm y) (r : Fin 8) :
    x.testBit (careRow r) =
      (y.testBit (careRow r) ^^ (x.testBit 1 ^^ y.testBit 1)) := by
  refine Fin.cases ?_ (fun i => ?_) r
  · change x.testBit 1 = _
    change x.testBit 1 = (y.testBit 1 ^^ (x.testBit 1 ^^ y.testBit 1))
    cases x.testBit 1 <;> cases y.testBit 1 <;> rfl
  · have equal := congrArg (fun z : Nat => z.testBit i.val) eq
    rw [careNorm_bit, careNorm_bit] at equal
    cases hx : x.testBit 1 <;> cases hy : y.testBit 1 <;>
      cases ha : x.testBit (careRow i.succ) <;> cases hb : y.testBit (careRow i.succ) <;> simp_all

theorem careWord_semantics {p : Projection} {w : Nat} (ok : Logical p)
    (bound : w < 11) (row : Fin 8) :
    (wireAt (aigWords p.nodes) w).testBit (careRow row) = careWire p w row :=
  wire_semantics p.nodes ok.ordered (by rw [ok.length]; exact bound) (careRow_bounded row)

theorem packedCare_fresh {p : Projection} {j : Nat} (excluded : Excluded) (ok : Logical p)
    (jBound : j < 7) :
    careNorm (wireAt (aigWords p.nodes) (4 + j)) ≠ 0 ∧
      ∀ i < 4 + j, careNorm (wireAt (aigWords p.nodes) (4 + j)) ≠
        careNorm (wireAt (aigWords p.nodes) i) := by
  let x := wireAt (aigWords p.nodes) (4 + j)
  have xBound : 4 + j < 11 := by omega
  constructor
  · intro zero
    have eq : careNorm x = careNorm 0 := zero
    obtain ⟨r, diff⟩ := care_not_constant excluded ok jBound (x.testBit 1)
    have obs := careEq eq r
    rw [careWord_semantics ok xBound r] at obs
    apply diff
    simpa using obs
  · intro i prior same
    let y := wireAt (aigWords p.nodes) i
    have eq : careNorm x = careNorm y := same
    obtain ⟨r, diff⟩ := care_not_alias excluded ok jBound prior (x.testBit 1 ^^ y.testBit 1)
    have obs := careEq eq r
    rw [careWord_semantics ok xBound r, careWord_semantics ok (w := i) (by omega) r] at obs
    exact diff obs

theorem prefix_wire {front back : List (Nat × Nat)} {wire : Nat}
    (h : wire < 4 + front.length) :
    wireAt (aigWords (front ++ back)) wire = wireAt (aigWords front) wire := by
  induction back using List.reverseRecOn with
  | nil => simp
  | append_singleton rest gate ih =>
    rw [← List.append_assoc, aigWords_snoc, earlier_wire, ih]
    simp only [List.length_append]
    omega

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

private def block (words right : Nat) : List Nat :=
  (List.range (2 * (right / 2))).map (fun left => meet words (left, right))

private theorem block_vec (words right : Nat) (before : right < 16) :
    packWords (block words right) =
      packWords ((List.range 16).map (literalAt words)) &&&
        (laneOnes (2 * (right / 2)) * literalAt words right) := by
  have cap : 2 * (right / 2) ≤ 16 := by omega
  have bounded : ∀ w ∈ (List.range 16).map (literalAt words), w < 2 ^ 16 := by
    intro w found
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp found
    exact literal_bounded _ _
  have pack := pack_take_and ((List.range 16).map (literalAt words)) (2 * (right / 2))
    (literalAt words right) (by simpa using cap) bounded (literal_bounded _ _)
  rw [← List.map_take, List.take_range, min_eq_left cap, List.map_map] at pack
  exact pack

theorem packedMeets_eq (state : Prefix) :
    packedMeets state = packWords ((pairs 8).map (meet state.words)) := by
  let w := state.words
  let vector := packWords ((List.range 16).map (literalAt w))
  have packedRows (rows : List Nat) (every : ∀ r ∈ rows, r < 16) :
      packWords (rows.flatMap (block w)) =
        rows.foldr (fun r acc =>
          let size := 2 * (r / 2)
          (acc <<< (16 * size)) ||| (vector &&& (laneOnes size * literalAt w r))) 0 := by
    induction rows with
    | nil => rfl
    | cons right rows ih =>
      have steps := ih (fun i hi => every i (List.mem_cons_of_mem _ hi))
      have shape : (block w right).length = 2 * (right / 2) := by simp [block]
      simp only [List.flatMap_cons, List.foldr_cons, pack_append, shape,
        block_vec w right (every right (by simp)), steps, vector]
  have all : ∀ r ∈ List.range 16, r < 16 := fun _ mem => List.mem_range.mp mem
  have eq : (pairs 8).map (meet w) = (List.range 16).flatMap (block w) := by
    simp only [pairs, List.map_flatMap, List.map_map, Nat.reduceMul]
    rfl
  rw [eq, packedRows _ all]
  rfl

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

def wideSpecs : List Nat := [0x2f1a, 0x3897, 0x6b2, 0xd9]

def wantedWide : Nat := packWords wideSpecs

def wideView (truth : Nat) : Nat :=
  packWords [((truth ^^^ (truth >>> 1)) &&& 0x2f1a),
    ((truth ^^^ (truth >>> 2)) &&& 0x3897),
    ((truth ^^^ (truth >>> 4)) &&& 0x6b2),
    ((truth ^^^ (truth >>> 8)) &&& 0xd9)]

def mergeWide (words : Nat) (chosen : List Nat) : Nat :=
  chosen.foldl (fun soFar w => soFar ||| wideView (wireAt words w)) 0

def marks (g : Nat × Nat) : Nat := (1 <<< (g.1 / 2)) ||| (1 <<< (g.2 / 2))

def readMask (nodes : List (Nat × Nat)) : Nat :=
  nodes.foldr (fun g soFar => marks g ||| soFar) 0

structure Memo where
  edges : List Nat
  used : Nat

def memo (state : Prefix) : Memo :=
  ⟨(List.range state.wire).map (fun w => wideView (wireAt state.words w)), readMask state.reverse⟩

def extendMemo (state : Prefix) (saved : Memo) (g : Nat × Nat) : Memo :=
  ⟨saved.edges ++ [wideView (meet state.words g)], marks g ||| saved.used⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder

open L126597.AigCare PEqualNP.MetaComplexity

theorem edgeSources_append (first second : List (Nat × Nat)) :
    edgeSources (first ++ second) = edgeSources first ++ edgeSources second := by
  simp [edgeSources]

theorem edgeSources_length (nodes : List (Nat × Nat)) :
    (edgeSources nodes).length = 2 * nodes.length := by
  induction nodes with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    change ([a / 2, b / 2] ++ edgeSources rest).length = 2 * (rest.length + 1)
    simp [ih, Nat.mul_succ, Nat.add_comm]
    omega

theorem pair_reads {nodes : List (Nat × Nat)} {g : Nat × Nat} (mem : g ∈ nodes) :
    g.1 / 2 ∈ edgeSources nodes ∧ g.2 / 2 ∈ edgeSources nodes := by
  exact ⟨List.mem_flatMap.mpr ⟨g, mem, by simp⟩, List.mem_flatMap.mpr ⟨g, mem, by simp⟩⟩

theorem earlier_reads {p : Projection} (ok : Logical p) {front tail : List (Nat × Nat)}
    (shape : p.nodes = front ++ tail) {w : Nat} (member : w ∈ edgeSources front) :
    w < 4 + front.length := by
  obtain ⟨⟨a, b⟩, listed, fromPair⟩ := List.mem_flatMap.mp member
  obtain ⟨j, inside, atJ⟩ := List.getElem_of_mem listed
  have optionAt : p.nodes[j]? = some (a, b) := by
    rw [shape, List.getElem?_append_left inside, List.getElem?_eq_getElem inside, atJ]
  have legal := ok.ordered j a b optionAt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at fromPair
  rcases fromPair with same | same <;> omega

theorem common_suffix (nodes : List (Nat × Nat)) {x y : List Bool} (size : x.length = y.length)
    (agreement : ∀ w < x.length, w ∈ edgeSources nodes → x.getD w false = y.getD w false) :
    ∃ ext : List Bool, ext.length = nodes.length ∧
      nodes.foldl stepAig x = x ++ ext ∧ nodes.foldl stepAig y = y ++ ext := by
  induction nodes generalizing x y with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons g tail ih =>
    have readSame {l : Nat} (use : l / 2 ∈ edgeSources (g :: tail)) :
        readLiteral x l = readLiteral y l := by
      unfold readLiteral
      by_cases available : l / 2 < x.length
      · rw [agreement _ available use]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    have ports := pair_reads (by simp : g ∈ g :: tail)
    let bit := readLiteral x g.1 && readLiteral x g.2
    have yStep : stepAig y g = y ++ [bit] := by
      simp [stepAig, bit, ← readSame ports.1, ← readSame ports.2]
    have xStep : stepAig x g = x ++ [bit] := rfl
    have extSize : (x ++ [bit]).length = (y ++ [bit]).length := by simp [size]
    have agrees (w : Nat) (before : w < (x ++ [bit]).length) (use : w ∈ edgeSources tail) :
        (x ++ [bit]).getD w false = (y ++ [bit]).getD w false := by
      by_cases older : w < x.length
      · rw [List.getD_append _ _ _ _ older, List.getD_append _ _ _ _ (by omega)]
        apply agreement w older
        rcases g with ⟨a, b⟩
        change w ∈ [a / 2, b / 2] ++ edgeSources tail
        exact List.mem_append_right _ use
      · have last : w = x.length := by simp at before; omega
        subst w
        simp [size]
    obtain ⟨ext, len, sameX, sameY⟩ := ih extSize agrees
    refine ⟨bit :: ext, by simp [len], ?_, ?_⟩
    · simpa [List.foldl_cons, xStep, List.append_assoc] using sameX
    · simpa [List.foldl_cons, yStep, List.append_assoc] using sameY

def support (width : Nat) (tail : List (Nat × Nat)) : Finset Nat :=
  (edgeSources tail).toFinset.filter (· < width)

theorem mem_support {width w : Nat} {tail : List (Nat × Nat)} :
    w ∈ support width tail ↔ w ∈ edgeSources tail ∧ w < width := by
  simp [support]

theorem support_card {p : Projection} (excluded : Excluded) (ok : Logical p)
    {front tail : List (Nat × Nat)} (shape : p.nodes = front ++ tail)
    (still : front.length < 7) : (support (4 + front.length) tail).card ≤ tail.length + 1 := by
  let width := 4 + front.length
  let old := support width tail
  let new := Finset.Ico width 10
  let reads := (edgeSources tail).toFinset
  have newReads : new ⊆ reads := by
    intro w hw
    have ⟨later, before⟩ := Finset.mem_Ico.mp hw
    have existsRead := every_used excluded ok w before
    rw [shape, edgeSources_append, List.mem_append] at existsRead
    exact List.mem_toFinset.mpr (existsRead.resolve_left (fun h => by
      have early := earlier_reads ok shape h
      omega))
  have allReads : old ∪ new ⊆ reads := by
    intro w hw
    rcases Finset.mem_union.mp hw with older | newer
    · exact List.mem_toFinset.mpr (mem_support.mp older).1
    · exact newReads newer
  have noOverlap : Disjoint old new := by
    apply Finset.disjoint_left.mpr
    intro w ha hb
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hb).1) (mem_support.mp ha).2
  have total := (Finset.card_le_card allReads).trans (List.toFinset_card_le (edgeSources tail))
  rw [Finset.card_union_of_disjoint noOverlap, edgeSources_length] at total
  have laterCount : new.card = 10 - width := Nat.card_Ico _ _
  have count : front.length + tail.length = 7 := by
    simpa [shape] using ok.length
  change old.card ≤ _
  unfold width at *
  omega

theorem unread_in_support {p : Projection} (excluded : Excluded) (ok : Logical p)
    {front tail : List (Nat × Nat)} (shape : p.nodes = front ++ tail)
    (strict : front.length < 7) {w : Nat} (earlier : w < 4 + front.length)
    (unused : w ∉ edgeSources front) : w ∈ support (4 + front.length) tail := by
  have existsRead := every_used excluded ok w (by omega)
  rw [shape, edgeSources_append, List.mem_append] at existsRead
  exact mem_support.mpr ⟨existsRead.resolve_left unused, earlier⟩

private theorem signals_length (nodes : List (Nat × Nat)) (x : Fin 4 → Bool) :
    (aigSignals nodes x).length = 4 + nodes.length := by
  have foldLength : ∀ wires : List Bool,
      (nodes.foldl stepAig wires).length = wires.length + nodes.length := by
    induction nodes with
    | nil => simp
    | cons gate tail ih =>
      intro wires
      rw [List.foldl_cons, ih]
      simp [stepAig]
      omega
  simpa only [aigSignals, List.length_ofFn] using foldLength (List.ofFn x)

theorem support_separates {p : Projection} (ok : Logical p)
    {front tail : List (Nat × Nat)} (shape : p.nodes = front ++ tail)
    (strict : front.length < 7) {low high : Nat} (lowRange : low < 16) (highRange : high < 16)
    (differs : (0x35ec : Nat).testBit (tableIndex (Check.rowInput low)) ≠
      (0x35ec : Nat).testBit (tableIndex (Check.rowInput high))) :
    ∃ wire ∈ support (4 + front.length) tail,
      (Check.wireAt (Check.aigWords front) wire).testBit low ≠
        (Check.wireAt (Check.aigWords front) wire).testBit high := by
  by_contra! noCover
  have frontOrder : Check.Ordered front := by
    intro j a b found
    have hi := (List.getElem?_eq_some_iff.mp found).1
    apply ok.ordered j a b
    rwa [shape, List.getElem?_append_left hi]
  let x := Check.rowInput low
  let y := Check.rowInput high
  let first := aigSignals front x
  let second := aigSignals front y
  have hl : first.length = 4 + front.length := signals_length front x
  have hr : second.length = 4 + front.length := signals_length front y
  have same (w : Nat) (before : w < first.length) (needed : w ∈ edgeSources tail) :
      first.getD w false = second.getD w false := by
    have inside := hl ▸ before
    have mem := mem_support.mpr ⟨needed, inside⟩
    exact (Check.wire_semantics front frontOrder inside lowRange).symm.trans
      ((noCover w mem).trans (Check.wire_semantics front frontOrder inside highRange))
  obtain ⟨ext, _, eqL, eqR⟩ := common_suffix tail (hl.trans hr.symm) same
  have resultL : aigSignals p.nodes x = first ++ ext := by
    simpa [aigSignals, shape, List.foldl_append, first] using eqL
  have resultR : aigSignals p.nodes y = second ++ ext := by
    simpa [aigSignals, shape, List.foldl_append, second] using eqR
  have port : (2 * (3 + p.nodes.length) + p.flip.toNat) / 2 = 10 := by
    rw [ok.length]
    cases p.flip <;> decide
  have aligned : evalAig p x = evalAig p y := by
    unfold evalAig readLiteral
    rw [port, resultL, resultR, List.getD_append_right _ _ _ _ (by rw [hl]; omega),
      List.getD_append_right _ _ _ _ (by rw [hr]; omega), hl, hr]
  exact differs ((ok.computes x).symm.trans (aligned.trans (ok.computes y)))

end L127557.Aig.BinaryOrder

namespace L127557.Aig.BinaryOrder.Check

def unreadPorts (state : Prefix) (saved : Memo) : List Nat :=
  (List.range state.wire).filter fun w => !saved.used.testBit w

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

private def position (pin : Fin 4) (row : Fin 16) : Nat := 16 * pin.val + row.val

private theorem target_at (pin : Fin 4) (row : Fin 16) :
    wantedWide.testBit (position pin row) =
      (wideSpecs.getD pin.val 0).testBit row.val := by
  apply pack_bit wideSpecs _ _ row.isLt
  · simp [wideSpecs]
  · fin_cases pin <;> rfl

private def slots (word : Nat) : List Nat :=
  [((word ^^^ (word >>> 1)) &&& 0x2f1a), ((word ^^^ (word >>> 2)) &&& 0x3897),
    ((word ^^^ (word >>> 4)) &&& 0x6b2), ((word ^^^ (word >>> 8)) &&& 0xd9)]

private theorem slot_small (word : Nat) : ∀ w ∈ slots word, w < 2 ^ 16 := by
  intro w h
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact Nat.and_lt_two_pow _ (by decide)

private theorem edge_at (word : Nat) (pin : Fin 4) (row : Fin 16) :
    (wideView word).testBit (position pin row) =
      (wantedWide.testBit (position pin row) &&
        (word.testBit row.val ^^ word.testBit (row.val + 2 ^ pin.val))) := by
  rw [target_at]
  change (packWords (slots word)).testBit (position pin row) = _
  have entry : (slots word)[pin.val]? =
      some ((word ^^^ (word >>> (2 ^ pin.val))) &&& wideSpecs.getD pin.val 0) := by
    fin_cases pin <;> rfl
  unfold position
  rw [pack_bit _ (slot_small word) entry row.isLt]
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm, Bool.and_comm]

private theorem edge_small (word : Nat) : wideView word < 2 ^ 64 :=
  pack_bound (slots word) (slot_small word)

private theorem required_small : wantedWide < 2 ^ 64 := by decide

private theorem edge_pair : ∀ (pin : Fin 4) (row : Fin 16),
    wantedWide.testBit (position pin row) = true →
      row.val + 2 ^ pin.val < 16 ∧
        (0x35ec : Nat).testBit row.val ≠ (0x35ec : Nat).testBit (row.val + 2 ^ pin.val) := by
  decide +kernel

private theorem orFold_bit (values : List Nat) (f : Nat → Nat) (start bit : Nat) :
    (values.foldl (fun acc v => acc ||| f v) start).testBit bit =
      (start.testBit bit || values.any (fun v => (f v).testBit bit)) := by
  induction values generalizing start with
  | nil => simp
  | cons x rest ih => simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]

theorem lists_separate {words : Nat} {wires : List Nat}
    (separates : ∀ a b : Nat, a < 16 → b < 16 →
      (0x35ec : Nat).testBit a ≠ (0x35ec : Nat).testBit b →
      ∃ w ∈ wires, (wireAt words w).testBit a ≠ (wireAt words w).testBit b) :
    mergeWide words wires = wantedWide := by
  apply Nat.eq_of_testBit_eq
  intro bit
  unfold mergeWide
  rw [orFold_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases small : bit < 64
  · let pin : Fin 4 := ⟨bit / 16, by omega⟩
    let row : Fin 16 := ⟨bit % 16, Nat.mod_lt _ (by decide)⟩
    have eq : bit = position pin row := by
      dsimp [position, pin, row]
      omega
    rw [eq]
    simp only [edge_at]
    cases changeBit : wantedWide.testBit (position pin row)
    · simp
    · obtain ⟨other, changed⟩ := edge_pair pin row changeBit
      obtain ⟨w, member, diff⟩ := separates row.val (row.val + 2 ^ pin.val) row.isLt other changed
      apply List.any_eq_true.mpr
      refine ⟨w, member, ?_⟩
      cases l : (wireAt words w).testBit row.val <;>
        cases r : (wireAt words w).testBit (row.val + 2 ^ pin.val) <;> simp_all
  · have h : 64 ≤ bit := by omega
    have zero (v : Nat) (bound : v < 2 ^ 64) : v.testBit bit = false :=
      Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h))
    rw [zero _ required_small]
    apply List.any_eq_false.mpr
    intro w _
    rw [zero _ (edge_small _)]
    decide

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

theorem early_read_bit (nodes : List (Nat × Nat)) (w : Nat) :
    (readMask nodes).testBit w = nodes.any (fun p => p.1 / 2 == w || p.2 / 2 == w) := by
  induction nodes with
  | nil => simp [readMask]
  | cons g rest ih =>
    change (marks g ||| readMask rest).testBit w = _
    simp only [Nat.testBit_or, marks, Nat.one_shiftLeft, Nat.testBit_two_pow,
      List.any_cons]
    rw [ih]
    have computes (a b : Nat) : ((a == b) : Bool) = decide (a = b) := by
      apply Bool.eq_iff_iff.mpr
      simp
    rw [computes, computes]

private theorem built {state next : Prefix} {g : Nat × Nat} (h : extendSorted state g = some next) :
    next.wire = state.wire + 1 ∧ next.words = putWire state.words state.wire (meet state.words g) ∧
      next.reverse = g :: state.reverse := by
  unfold extendSorted at h
  split at h
  · dsimp only [extend] at h
    split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
  · cases h

set_option maxHeartbeats 0 in
theorem early_extension {state next : Prefix} {g : Nat × Nat}
    (limit : state.words < 2 ^ (16 * state.wire)) (he : extendSorted state g = some next) :
    next.wire = state.wire + 1 ∧ next.words < 2 ^ (16 * next.wire) ∧
      extendMemo state (memo state) g = memo next := by
  obtain ⟨width, packed, reverse⟩ := built he
  refine ⟨width, by rw [packed, width]; exact put_bound limit (meet_bounded _ _), ?_⟩
  have data : ((List.range next.wire).map fun w => wideView (wireAt next.words w)) =
      (List.range state.wire).map (fun w => wideView (wireAt state.words w)) ++
        [wideView (meet state.words g)] := by
    rw [width, packed, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      added_wire limit (meet_bounded _ _)]
    apply congrArg (· ++ [wideView (meet state.words g)])
    apply List.map_congr_left
    intro w mem
    rw [earlier_wire (List.mem_range.mp mem)]
  simp only [extendMemo, memo, data, reverse, readMask, List.foldr_cons]

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

private theorem roster_match {p : Projection} {state : Prefix} {a b c : Nat × Nat}
    (signature : p.nodes = state.reverse.reverse ++ [a, b, c])
    (verified : classifyMatch state p.flip a b c = true) : p ∈ sortedRoster := by
  have eq : (⟨p.flip, state.reverse.reverse ++ [a, b, c]⟩ : Projection) = p := by
    cases p
    simp_all
  simp only [classifyMatch, eq] at verified
  obtain ⟨q, mem, equal⟩ := List.any_eq_true.mp verified
  rwa [of_decide_eq_true equal]

private theorem pair_mem {width a b : Nat} (left : a / 2 < b / 2) (right : b / 2 < width) :
    (a, b) ∈ pairs width := by
  exact List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩⟩

private theorem meet_checked {state : Prefix} {a b mask needed : Nat}
    {check : (Nat × Nat) → Bool} (order : a / 2 < b / 2) (before : b / 2 < 8)
    (bounded : mask < 2 ^ 16)
    (equalMeet : meet state.words (a, b) &&& mask = needed)
    (verified : checkMeets state (packedMeets state) mask needed check = true) : check (a, b) = true := by
  have belongs : meet state.words (a, b) ∈ (pairs 8).map (meet state.words) :=
    List.mem_map.mpr ⟨(a, b), pair_mem order before, rfl⟩
  have sizes : ∀ x ∈ (pairs 8).map (meet state.words), x < 2 ^ 16 := by
    intro x mem
    obtain ⟨gate, _, rfl⟩ := List.mem_map.mp mem
    exact meet_bounded _ _
  have neededSmall : needed < 2 ^ 16 := by
    rw [← equalMeet]
    exact Nat.and_lt_two_pow _ bounded
  have candidates := broadMay_of_match sizes bounded neededSmall belongs equalMeet
  have yes : broadMay (packedMeets state) hitLanes mask needed = true := by
    rw [packedMeets_eq]
    exact candidates
  unfold checkMeets at verified
  simp only [yes, ite_true] at verified
  have aCover : clipContains (literalAt state.words a) needed = true := by
    apply contains_left (y := literalAt state.words b &&& mask)
    simpa [meet, Nat.and_assoc] using equalMeet
  have bCover : clipContains (literalAt state.words b) needed = true := by
    apply contains_left (y := literalAt state.words a &&& mask)
    simpa [meet, Nat.and_assoc, Nat.and_comm (literalAt state.words a) (literalAt state.words b)]
      using equalMeet
  have ha := ready_mem (order.trans before) aCover
  have hb := ready_mem before bCover
  have chosen := List.all_eq_true.mp (List.all_eq_true.mp verified _ hb) _ ha
  have equalWords : literalAt state.words a &&& literalAt state.words b &&& mask = needed := equalMeet
  simpa [order, equalWords] using chosen

private def sign (l : Nat) : Bool := l % 2 == 1

private theorem signed_address (l : Nat) : l = 2 * (l / 2) + (sign l).toNat := by
  unfold sign
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h] <;> omega

private def flipped (s : Bool) (x : Nat) : Nat := if s then x ^^^ 65535 else x

private theorem flipped_small {x : Nat} (h : x < 2 ^ 16) (s : Bool) :
    flipped s x < 2 ^ 16 := by
  cases s
  · exact h
  · exact Nat.xor_lt_two_pow h (by decide)

private theorem added_literal {last words wire value : Nat} (h : last / 2 = wire)
    (range : words < 2 ^ (16 * wire)) (valueRange : value < 2 ^ 16) :
    literalAt (putWire words wire value) last = flipped (sign last) value := by
  unfold literalAt flipped sign
  rw [h, added_wire range valueRange]
  rcases Nat.mod_two_eq_zero_or_one last with bit | bit <;> simp [bit]

private theorem unflip {x y t : Nat} (s : Bool) (bound : x < 2 ^ 16)
    (eq : x &&& flipped s y = t) :
    y &&& x = if s then x ^^^ t else t := by
  rw [Nat.and_comm]
  cases s
  · exact eq
  · exact subtract_clip bound eq

private theorem parallels_checked {state : Prefix} {flip negative : Bool} {q : Nat × Nat}
    (qMem : q ∈ pairs 8)
    (covers : clipContains (flipped negative (meet state.words q)) (target flip) = true)
    (tested : checkParallels state (packedMeets state) flip negative = true) :
    checkParallel state (packedMeets state) flip negative q = true := by
  let goal := target flip
  have small : goal < 2 ^ 16 := by cases flip <;> decide
  have eq : meet state.words q &&& goal = if negative then 0 else goal := by
    have raw := Nat.eq_of_beq_eq_true covers
    cases negative
    · exact raw
    · have eq : goal &&& ((meet state.words q) ^^^ 65535) = goal := by
        change ((meet state.words q) ^^^ 65535) &&& goal = goal at raw
        exact (Nat.and_comm _ _).trans raw
      simpa [Nat.and_comm] using subtract_clip small eq
  obtain ⟨i, hi, atI⟩ := List.getElem_of_mem qMem
  have lim : (pairs 8).length = 112 := by decide
  have index : i < 2 ^ 7 := by rw [lim] at hi; omega
  have get : ((pairs 8).map (meet state.words))[i]? = some (meet state.words q) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, atI]
    rfl
  have sizes : ∀ x ∈ (pairs 8).map (meet state.words), x < 2 ^ 16 := by
    intro x mem
    obtain ⟨gate, _, rfl⟩ := List.mem_map.mp mem
    exact meet_bounded _ _
  have valueSmall : (if negative then 0 else goal) < 2 ^ 16 := by split <;> omega
  have active := matchingLane_of_match sizes small valueSmall get eq
  have same : pairTable[i]?.getD (0, 0) = q := by
    simp [pairTable, List.getElem?_eq_getElem hi, atI]
  unfold checkParallels at tested
  have lane : (matchingLanes (packedMeets state) hitLanes goal
      (if negative then 0 else goal)).testBit (16 * i) = true := by
    simpa only [packedMeets_eq, hitLanes, List.length_map, lim] using active
  have result := allLanes_covers index lane tested
  simp only [Nat.zero_add, same] at result
  exact result

theorem early_tail_member {p : Projection} {state : Prefix} {front : List (Nat × Nat)}
    {a b c : Nat × Nat} (excluded : Excluded) (ok : Logical p)
    (signature : p.nodes = front ++ [a, b, c])
    (count : front.length = 4) (wireCount : state.wire = 8)
    (packed : state.words = aigWords front) (reverse : state.reverse = front.reverse)
    (roots : RootsComplete state) (tailChecked : plainTail state = true) : p ∈ sortedRoster := by
  have aAt : p.nodes[4]? = some a := by rw [signature]; simp [count]
  have bAt : p.nodes[5]? = some b := by rw [signature]; simp [count, List.getElem?_append_right]
  have cAt : p.nodes[6]? = some c := by rw [signature]; simp [count, List.getElem?_append_right]
  obtain ⟨leftA, rightA⟩ := ok.ordered 4 a.1 a.2 (by simpa using aAt)
  obtain ⟨leftB, rightB⟩ := ok.ordered 5 b.1 b.2 (by simpa using bAt)
  obtain ⟨leftC, rightC⟩ := ok.ordered 6 c.1 c.2 (by simpa using cAt)
  obtain ⟨last, shape⟩ := tail_shape excluded ok bAt cAt
  let mid := putWire state.words 8 (meet state.words a)
  let later := putWire mid 9 (meet mid b)
  have range : state.words < 2 ^ (16 * 8) := by simpa [packed, count] using words_bound front
  have midRange : mid < 2 ^ (16 * 9) := put_bound range (meet_bounded _ _)
  have lateRange : later < 2 ^ (16 * 10) := put_bound midRange (meet_bounded _ _)
  have full : aigWords p.nodes = putWire later 10 (meet later c) := by
    rw [signature, show [a, b, c] = (([a] ++ [b]) ++ [c]) from rfl,
      ← List.append_assoc, ← List.append_assoc, aigWords_snoc, aigWords_snoc, aigWords_snoc]
    simp [count, packed, mid, later]
  have result : meet later c = target p.flip := by
    have value := last_word ok
    rw [full, added_wire lateRange (meet_bounded _ _)] at value
    exact value
  have cRight : literalAt later c.2 = flipped (sign c.2) (meet mid b) :=
    added_literal last midRange (meet_bounded _ _)
  have cNum : c.2 = 18 + (sign c.2).toNat := by simpa only [last, Nat.reduceMul] using signed_address c.2
  have split := List.all_eq_true.mp tailChecked p.flip (by cases p.flip <;> simp)
  have nodes_eq : state.reverse.reverse = front := by simp [reverse]
  rcases shape with ⟨cMid, bothOld⟩ | ⟨cOld, bMid⟩
  · have wQ : meet mid b = meet state.words b := by
      simp [meet, mid, literal_earlier (leftB.trans bothOld), literal_earlier bothOld]
    have cLeft : literalAt later c.1 = flipped (sign c.1) (meet state.words a) := by
      dsimp only [later]
      rw [literal_earlier (by omega : c.1 / 2 < 9)]
      exact added_literal cMid range (meet_bounded _ _)
    have lNum : c.1 = 16 + (sign c.1).toNat := by
      simpa only [cMid, Nat.reduceMul] using signed_address c.1
    let available := flipped (sign c.2) (meet state.words b)
    have eq : available &&& flipped (sign c.1) (meet state.words a) = target p.flip := by
      rw [meet, cLeft, cRight, wQ, Nat.and_comm] at result
      exact result
    have covers : clipContains available (target p.flip) = true := contains_left eq
    have memQ : b ∈ pairs 8 := pair_mem leftB bothOld
    have parallel := (Bool.and_eq_true_iff.mp split).2
    have run : checkParallel state (packedMeets state) p.flip (sign c.2) b = true := by
      apply parallels_checked memQ covers
      cases sign c.2
      · exact (Bool.and_eq_true_iff.mp parallel).1
      · exact (Bool.and_eq_true_iff.mp parallel).2
    unfold checkParallel at run
    change (if clipContains available (target p.flip) then _ else true) = true at run
    rw [if_pos (by simpa using covers)] at run
    have availBound : available < 2 ^ 16 := flipped_small (meet_bounded _ _) _
    have condition := unflip (sign c.1) availBound eq
    cases ms : sign c.1
    · rw [ms] at condition
      have check := meet_checked leftA rightA availBound condition (Bool.and_eq_true_iff.mp run).1
      have gate : c = (16, 18 + (sign c.2).toNat) := Prod.ext (by simpa [ms] using lNum) cNum
      exact roster_match (state := state) (by rwa [nodes_eq, ← gate]) check
    · rw [ms] at condition
      have check := meet_checked leftA rightA availBound condition (Bool.and_eq_true_iff.mp run).2
      have gate : c = (17, 18 + (sign c.2).toNat) := Prod.ext (by simpa [ms] using lNum) cNum
      exact roster_match (state := state) (by rwa [nodes_eq, ← gate]) check
  · have bOld : b.1 / 2 < 8 := by omega
    let x := literalAt state.words c.1
    let y := literalAt state.words b.1
    have cLeft : literalAt later c.1 = x := by
      simp [x, later, mid, literal_earlier cOld, literal_earlier (by omega : c.1 / 2 < 9)]
    have bLeft : literalAt mid b.1 = y := by simp [y, mid, literal_earlier bOld]
    have bRight : literalAt mid b.2 = flipped (sign b.2) (meet state.words a) :=
      added_literal bMid range (meet_bounded _ _)
    have bNum : b.2 = 16 + (sign b.2).toNat := by
      simpa only [bMid, Nat.reduceMul] using signed_address b.2
    have eq : x &&& flipped (sign c.2) (y &&& flipped (sign b.2) (meet state.words a)) =
        target p.flip := by
      rw [meet, cLeft, cRight, meet, bLeft, bRight] at result
      exact result
    let needed := if sign c.2 then x ^^^ target p.flip else target p.flip
    have inner : (x &&& y) &&& flipped (sign b.2) (meet state.words a) = needed := by
      have eq' := unflip (sign c.2) (literal_bounded _ _) eq
      simpa [needed, Nat.and_assoc, Nat.and_comm x] using eq'
    have coversY : clipContains y needed = true := by
      apply contains_left (y := x &&& flipped (sign b.2) (meet state.words a))
      simpa [Nat.and_assoc, Nat.and_comm x y] using inner
    have hx := roots p.flip c.1 (by rwa [wireCount]) (contains_left eq)
    have hy := ready_mem bOld coversY
    have attached := List.all_eq_true.mp (Bool.and_eq_true_iff.mp split).1 (c.1, x) hx
    have run : checkAttached state (packedMeets state) p.flip (sign c.2) (c.1, x) = true := by
      cases sign c.2
      · exact (Bool.and_eq_true_iff.mp attached).1
      · exact (Bool.and_eq_true_iff.mp attached).2
    have each := List.all_eq_true.mp run (b.1, y) hy
    have maskBound : x &&& y < 2 ^ 16 := Nat.and_lt_two_pow _ (literal_bounded state.words b.1)
    have condition := unflip (sign b.2) maskBound inner
    cases ms : sign b.2
    · rw [ms] at condition
      have check := meet_checked leftA rightA maskBound condition (Bool.and_eq_true_iff.mp each).1
      have middle : b = (b.1, 16) := Prod.ext rfl (by simpa [ms] using bNum)
      have gate : c = (c.1, 18 + (sign c.2).toNat) := Prod.ext rfl cNum
      exact roster_match (state := state) (by rwa [nodes_eq, ← gate, ← middle]) check
    · rw [ms] at condition
      have check := meet_checked leftA rightA maskBound condition (Bool.and_eq_true_iff.mp each).2
      have middle : b = (b.1, 17) := Prod.ext rfl (by simpa [ms] using bNum)
      have gate : c = (c.1, 18 + (sign c.2).toNat) := Prod.ext rfl cNum
      exact roster_match (state := state) (by rwa [nodes_eq, ← gate, ← middle]) check

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

structure StateOf (state : Prefix) (front : List (Nat × Nat)) : Prop where
  count : state.wire = 4 + front.length
  packed : state.words = aigWords front
  reverse : state.reverse = front.reverse
  seen : ∀ value, containsWord state.seen value = true →
    ∃ w < state.wire, careNorm (wireAt state.words w) = value
  roots : RootsComplete state

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder

open L126597.AigCare PEqualNP.MetaComplexity

theorem saturated_reads {p : Projection} (excluded : Excluded) (ok : Logical p)
    {front tail : List (Nat × Nat)} (shape : p.nodes = front ++ tail)
    (full : (support (4 + front.length) tail).card = tail.length + 1)
    (nonempty : front.length < 7) : (edgeSources tail).Nodup := by
  let width := 4 + front.length
  let old := support width tail
  let new := Finset.Ico width 10
  let reads := (edgeSources tail).toFinset
  have includes : old ∪ new ⊆ reads := by
    intro w hw
    rcases Finset.mem_union.mp hw with old | new
    · exact List.mem_toFinset.mpr (mem_support.mp old).1
    · have ⟨later, before⟩ := Finset.mem_Ico.mp new
      have existsRead := every_used excluded ok w before
      rw [shape, edgeSources_append, List.mem_append] at existsRead
      exact List.mem_toFinset.mpr (existsRead.resolve_left (fun h => by
        have early := earlier_reads ok shape h
        omega))
  have disjoint : Disjoint old new := by
    apply Finset.disjoint_left.mpr
    intro w h k
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp k).1) (mem_support.mp h).2
  have lower := Finset.card_le_card includes
  rw [Finset.card_union_of_disjoint disjoint] at lower
  have laterCount : new.card = 10 - width := Nat.card_Ico _ _
  have length : front.length + tail.length = 7 := by simpa [shape] using ok.length
  have oldCount : old.card = tail.length + 1 := full
  have card : reads.card = (edgeSources tail).length := by
    have upper := List.toFinset_card_le (edgeSources tail)
    change reads.card ≤ (edgeSources tail).length at upper
    rw [edgeSources_length] at upper ⊢
    unfold width at laterCount
    omega
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp card

def SuffixOrdered (start : Nat) (nodes : List (Nat × Nat)) : Prop :=
  ∀ i a b, nodes[i]? = some (a, b) → a / 2 < b / 2 ∧ b / 2 < start + i

theorem suffix_ordered {p : Projection} (ok : Logical p) {front tail : List (Nat × Nat)}
    (shape : p.nodes = front ++ tail) : SuffixOrdered (4 + front.length) tail := by
  intro i a b found
  have atFull : p.nodes[front.length + i]? = some (a, b) := by
    rw [shape, List.getElem?_append_right (by omega)]
    simpa using found
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ok.ordered _ _ _ atFull

private def literalSign (literal : Nat) : Bool := literal % 2 == 1

def AlignedSigns (start : Nat) (nodes : List (Nat × Nat)) (signs : Nat → Bool) : Prop :=
  ∀ i a b, nodes[i]? = some (a, b) →
    signs (a / 2) = (signs (start + i) ^^ literalSign a) ∧
    signs (b / 2) = (signs (start + i) ^^ literalSign b)

private theorem ordered_tail {start : Nat} {gate : Nat × Nat} {rest : List (Nat × Nat)}
    (order : SuffixOrdered start (gate :: rest)) : SuffixOrdered (start + 1) rest := by
  intro i a b found
  have next := order (i + 1) a b found
  exact ⟨next.1, by omega⟩

theorem assign_signs (nodes : List (Nat × Nat)) (start : Nat) (resultSign : Bool)
    (linear : (edgeSources nodes).Nodup) (order : SuffixOrdered start nodes) :
    ∃ signs : Nat → Bool, signs (start + nodes.length - 1) = resultSign ∧
      AlignedSigns start nodes signs := by
  induction nodes generalizing start with
  | nil => exact ⟨fun _ => resultSign, rfl, by simp [AlignedSigns]⟩
  | cons gate rest ih =>
    rcases gate with ⟨a, b⟩
    change (a / 2 :: b / 2 :: edgeSources rest).Nodup at linear
    obtain ⟨leftUnused, rightTail⟩ := List.nodup_cons.mp linear
    obtain ⟨rightUnused, thatLinear⟩ := List.nodup_cons.mp rightTail
    have aUnused : a / 2 ∉ edgeSources rest := fun h => leftUnused (List.mem_cons_of_mem _ h)
    obtain ⟨old, final, aligned⟩ := ih (start + 1) thatLinear (ordered_tail order)
    have first := order 0 a b rfl
    simp only [Nat.add_zero] at first
    let signs := fun w => if w = a / 2 then old start ^^ literalSign a else
      if w = b / 2 then old start ^^ literalSign b else old w
    have same (w : Nat) (left : w ≠ a / 2) (right : w ≠ b / 2) :
        signs w = old w := by simp [signs, left, right]
    have greater (w : Nat) (small : start ≤ w) : signs w = old w :=
      same w (by omega) (by omega)
    refine ⟨signs, ?_, ?_⟩
    · have equal : start + ((a, b) :: rest).length - 1 = (start + 1) + rest.length - 1 := by
        simp
      rw [equal, greater]
      · exact final
      · omega
    · intro i x y found
      cases i with
      | zero =>
        have equal : (a, b) = (x, y) := Option.some.inj found
        cases equal
        rw [Nat.add_zero, greater start (by omega)]
        constructor
        · simp [signs]
        · simp [signs, show b / 2 ≠ a / 2 by omega]
      | succ i =>
        have sub : rest[i]? = some (x, y) := found
        obtain ⟨left, right⟩ := pair_reads (List.mem_of_getElem? sub)
        have xSame := same (x / 2) (fun h => aUnused (h ▸ left)) (fun h => rightUnused (h ▸ left))
        have ySame := same (y / 2) (fun h => aUnused (h ▸ right)) (fun h => rightUnused (h ▸ right))
        rw [xSame, ySame, greater _ (by omega),
          show start + (i + 1) = (start + 1) + i by omega]
        exact aligned i x y sub

def SignsLE (signs : Nat → Bool) (x y : List Bool) (wire : Nat) : Prop :=
  (x.getD wire false ^^ signs wire) = true → (y.getD wire false ^^ signs wire) = true

private theorem monotone_and : ∀ s l r a b c d : Bool,
    ((a ^^ (s ^^ l)) = true → (b ^^ (s ^^ l)) = true) →
    ((c ^^ (s ^^ r)) = true → (d ^^ (s ^^ r)) = true) →
    (((a ^^ l) && (c ^^ r)) ^^ s) = true → (((b ^^ l) && (d ^^ r)) ^^ s) = true := by
  decide +kernel

private theorem append_length (wires : List Bool) (gate : Nat × Nat) :
    (stepAig wires gate).length = wires.length + 1 := by simp [stepAig]

theorem propagate_signs (nodes : List (Nat × Nat)) {start dst : Nat} {x y : List Bool}
    (xs : x.length = start) (ys : y.length = start) (bound : dst < start + nodes.length)
    (order : SuffixOrdered start nodes) {signs : Nat → Bool} (aligned : AlignedSigns start nodes signs)
    (initial : ∀ w < start, w ∈ edgeSources nodes ∨ w = dst → SignsLE signs x y w) :
    SignsLE signs (nodes.foldl stepAig x) (nodes.foldl stepAig y) dst := by
  induction nodes generalizing start x y with
  | nil => exact initial dst (by simpa using bound) (Or.inr rfl)
  | cons gate rest ih =>
    rcases gate with ⟨a, b⟩
    have first := order 0 a b rfl
    simp only [Nat.add_zero] at first
    have phase := aligned 0 a b rfl
    simp only [Nat.add_zero] at phase
    have new_order := ordered_tail order
    have next : AlignedSigns (start + 1) rest signs := by
      intro i l r found
      have next := aligned (i + 1) l r found
      simpa only [show start + (i + 1) = (start + 1) + i by omega] using next
    change SignsLE signs (rest.foldl stepAig (stepAig x (a, b)))
      (rest.foldl stepAig (stepAig y (a, b))) dst
    apply ih (xs := by rw [append_length, xs]) (ys := by rw [append_length, ys])
      (bound := by simp only [List.length_cons] at bound; omega) new_order next
    intro w before pressed
    obtain ⟨left, right⟩ := pair_reads (by simp : (a, b) ∈ (a, b) :: rest)
    by_cases earlier : w < start
    · have used : w ∈ edgeSources ((a, b) :: rest) ∨ w = dst := by
        rcases pressed with h | h
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        · exact Or.inr h
      unfold SignsLE stepAig
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact initial w earlier used
    · have h : w = start := by omega
      subst w
      have ma := initial (a / 2) (by omega) (Or.inl left)
      have mb := initial (b / 2) first.2 (Or.inl right)
      unfold SignsLE at ma mb ⊢
      rw [phase.1] at ma
      rw [phase.2] at mb
      unfold stepAig
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        xs, ys, Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
      exact monotone_and _ _ _ _ _ _ _ ma mb

theorem saturated_separates {p : Projection} (excluded : Excluded) (ok : Logical p)
    {front tail : List (Nat × Nat)} (shape : p.nodes = front ++ tail)
    (nonempty : front.length < 7) (full : (support (4 + front.length) tail).card = tail.length + 1) :
    ∃ signs : Nat → Bool, ∀ x y : Fin 4 → Bool,
      evalAig p x = true → evalAig p y = false →
      ∃ w ∈ support (4 + front.length) tail,
        ((aigSignals front x).getD w false ^^ signs w) = true ∧
        ((aigSignals front y).getD w false ^^ signs w) = false := by
  have order := suffix_ordered ok shape
  have linear := saturated_reads excluded ok shape full nonempty
  obtain ⟨signs, final, aligned⟩ := assign_signs tail (4 + front.length) p.flip linear order
  refine ⟨signs, ?_⟩
  intro x y hx hy
  let frontX := aigSignals front x
  let frontY := aigSignals front y
  have len (zs : Fin 4 → Bool) : (aigSignals front zs).length = 4 + front.length := by
    unfold aigSignals
    have foldLen (nodes : List (Nat × Nat)) (w : List Bool) :
        (nodes.foldl stepAig w).length = w.length + nodes.length := by
      induction nodes generalizing w with
      | nil => simp
      | cons g rest step =>
        rw [List.foldl_cons, step, append_length]
        simp; omega
    rw [foldLen, List.length_ofFn]
  have total : front.length + tail.length = 7 := by simpa [shape] using ok.length
  have resultSign : signs 10 = p.flip := by
    rw [show 4 + front.length + tail.length - 1 = 10 by omega] at final
    exact final
  by_contra! impossible
  have comparison := propagate_signs tail (dst := 10) (len x) (len y) (by omega) order aligned
    (fun w inside need => by
      rcases need with reads | target
      · exact fun h => by
          have h' := impossible w (mem_support.mpr ⟨reads, inside⟩) h
          exact Bool.eq_true_of_not_eq_false h'
      · omega)
  unfold SignsLE at comparison
  rw [resultSign] at comparison
  have output (z : Fin 4 → Bool) : evalAig p z =
      ((tail.foldl stepAig (aigSignals front z)).getD 10 false ^^ p.flip) := by
    unfold evalAig readLiteral aigSignals
    rw [ok.length, shape, List.foldl_append]
    cases p.flip <;> rfl
  rw [output] at hx hy
  exact Bool.false_ne_true (hy ▸ comparison hx)

end L127557.Aig.BinaryOrder

namespace L127557.Aig.BinaryOrder.Check

def splitEdges (word : Nat) : Nat × Nat :=
  let delta := (word ^^^ 0x35ec) &&& 65535
  let opposite := wideView word &&& packWords [delta, delta, delta, delta]
  (wideView word ^^^ opposite, opposite)

def signedEdges (word : Nat) (sign : Bool) : Nat :=
  if sign then (splitEdges word).2 else (splitEdges word).1

def signedSweep : List (Nat × Nat) → Nat → Bool
  | [], covered => covered == wantedWide
  | (normal, opposite) :: rest, covered =>
    if covered == wantedWide then true else
    signedSweep rest (covered ||| normal) || signedSweep rest (covered ||| opposite)

def directs (words : Nat) (wires : List Nat) : Bool :=
  signedSweep (wires.map fun w => splitEdges (wireAt words w)) 0

private def treePos (pin : Fin 4) (row : Fin 16) : Nat := 16 * pin.val + row.val

private theorem treeTarget_at (pin : Fin 4) (row : Fin 16) :
    wantedWide.testBit (treePos pin row) = (wideSpecs.getD pin.val 0).testBit row.val := by
  apply pack_bit wideSpecs _ _ row.isLt
  · simp [wideSpecs]
  · fin_cases pin <;> rfl

private def treeSlots (word : Nat) : List Nat :=
  [((word ^^^ (word >>> 1)) &&& 0x2f1a), ((word ^^^ (word >>> 2)) &&& 0x3897),
    ((word ^^^ (word >>> 4)) &&& 0x6b2), ((word ^^^ (word >>> 8)) &&& 0xd9)]

private theorem treeSlots_small (word : Nat) : ∀ w ∈ treeSlots word, w < 2 ^ 16 := by
  intro w h
  simp only [treeSlots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact Nat.and_lt_two_pow _ (by decide)

private theorem treeEdges_at (word : Nat) (pin : Fin 4) (row : Fin 16) :
    (wideView word).testBit (treePos pin row) =
      (wantedWide.testBit (treePos pin row) &&
        (word.testBit row.val ^^ word.testBit (row.val + 2 ^ pin.val))) := by
  rw [treeTarget_at]
  change (packWords (treeSlots word)).testBit (treePos pin row) = _
  have entry : (treeSlots word)[pin.val]? =
      some ((word ^^^ (word >>> (2 ^ pin.val))) &&& wideSpecs.getD pin.val 0) := by
    fin_cases pin <;> rfl
  unfold treePos
  rw [pack_bit _ (treeSlots_small word) entry row.isLt]
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm, Bool.and_comm]

private theorem treePair : ∀ (pin : Fin 4) (row : Fin 16),
    wantedWide.testBit (treePos pin row) = true →
      row.val + 2 ^ pin.val < 16 ∧
        (0x35ec : Nat).testBit row.val ≠ (0x35ec : Nat).testBit (row.val + 2 ^ pin.val) := by
  decide +kernel

private theorem mark_at (word : Nat) (pin : Fin 4) (row : Fin 16) :
    ((packWords (List.replicate 4 ((word ^^^ 0x35ec) &&& 65535))).testBit (treePos pin row)) =
      (word.testBit row.val ^^ (0x35ec : Nat).testBit row.val) := by
  let delta := (word ^^^ 0x35ec) &&& 65535
  have entry : (List.replicate 4 delta)[pin.val]? = some delta := by
    fin_cases pin <;> rfl
  unfold treePos
  rw [pack_bit _ (by
    intro w mem
    have same : w = delta := by simpa using mem
    rw [same]
    exact Nat.and_lt_two_pow _ (by decide)) entry row.isLt]
  have mask : (65535 : Nat).testBit row.val = true := by
    change ((2 ^ 16 : Nat) - 1).testBit row.val = true
    exact (Nat.testBit_two_pow_sub_one 16 row.val).trans (decide_eq_true row.isLt)
  simp [delta, Nat.testBit_and, Nat.testBit_xor, mask]

private theorem signed_at (word : Nat) (pin : Fin 4) (row : Fin 16) (sign : Bool) :
    (signedEdges word sign).testBit (treePos pin row) =
      (wantedWide.testBit (treePos pin row) &&
        (word.testBit row.val ^^ word.testBit (row.val + 2 ^ pin.val)) &&
        ((word.testBit row.val ^^ sign) == (0x35ec : Nat).testBit row.val)) := by
  have mask := mark_at word pin row
  change (packWords [_ , _ , _ , _]).testBit (treePos pin row) = _ at mask
  cases sign <;>
    simp only [signedEdges, Bool.false_eq_true, ite_false, ite_true, splitEdges,
      Nat.testBit_and, Nat.testBit_xor, treeEdges_at, mask]
  all_goals
    cases wantedWide.testBit (treePos pin row) <;>
    cases word.testBit row.val <;>
    cases word.testBit (row.val + 2 ^ pin.val) <;>
    cases (0x35ec : Nat).testBit row.val <;> rfl

private theorem small_signed (word : Nat) (sign : Bool) : signedEdges word sign < 2 ^ 64 := by
  have bound : wideView word < 2 ^ 64 :=
    pack_bound (treeSlots word) (treeSlots_small word)
  have masked : (wideView word &&& packWords (List.replicate 4 ((word ^^^ 0x35ec) &&& 65535))) <
      2 ^ 64 := by rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ bound
  cases sign
  · exact Nat.xor_lt_two_pow bound masked
  · exact masked

private theorem tree_orFold (values : List Nat) (f : Nat → Nat) (start bit : Nat) :
    (values.foldl (fun acc v => acc ||| f v) start).testBit bit =
      (start.testBit bit || values.any (fun v => (f v).testBit bit)) := by
  induction values generalizing start with
  | nil => simp
  | cons x rest ih => simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]

private theorem directed_covers {words : Nat} {wires : List Nat} {sign : Nat → Bool}
    (directed : ∀ a b : Nat, a < 16 → b < 16 → (0x35ec : Nat).testBit a = true →
      (0x35ec : Nat).testBit b = false → ∃ w ∈ wires,
        ((wireAt words w).testBit a ^^ sign w) = true ∧
        ((wireAt words w).testBit b ^^ sign w) = false) :
    wires.foldl (fun acc w => acc ||| signedEdges (wireAt words w) (sign w)) 0 = wantedWide := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [tree_orFold]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases small : bit < 64
  · let pin : Fin 4 := ⟨bit / 16, by omega⟩
    let row : Fin 16 := ⟨bit % 16, Nat.mod_lt _ (by decide)⟩
    have eq : bit = treePos pin row := by dsimp [treePos, pin, row]; omega
    rw [eq]
    have none (absent : wantedWide.testBit (treePos pin row) = false) :
        wires.any (fun w => (signedEdges (wireAt words w) (sign w)).testBit (treePos pin row)) = false := by
      apply List.any_eq_false.mpr
      intro w _
      simp [signed_at, absent]
    cases yes : wantedWide.testBit (treePos pin row)
    · exact none yes
    · obtain ⟨valid, changes⟩ := treePair pin row yes
      apply List.any_eq_true.mpr
      let other := row.val + 2 ^ pin.val
      have diff (word : Nat) (s : Bool) (x y t : Bool)
          (left : word.testBit row.val = x) (right : word.testBit other = y)
          (goal : (0x35ec : Nat).testBit row.val = t)
          (good : (x ^^ s) = t) (bad : (y ^^ s) = !t) :
          (signedEdges word s).testBit (treePos pin row) = true := by
        rw [signed_at, yes, left, show word.testBit (row.val + 2 ^ pin.val) = y from right, goal]
        cases x <;> cases y <;> cases s <;> cases t <;> simp_all
      cases low : (0x35ec : Nat).testBit row.val
      · have high : (0x35ec : Nat).testBit other = true := by
          apply Bool.eq_true_of_not_eq_false
          exact fun h => changes (low.trans h.symm)
        obtain ⟨w, mem, hi, lo⟩ := directed other row.val valid row.isLt high low
        exact ⟨w, mem, diff _ _ _ _ _ rfl rfl low lo hi⟩
      · have high : (0x35ec : Nat).testBit other = false := by
          apply Bool.eq_false_iff.mpr
          exact fun h => changes (low.trans h.symm)
        obtain ⟨w, mem, lo, hi⟩ := directed row.val other row.isLt valid low high
        exact ⟨w, mem, diff _ _ _ _ _ rfl rfl low lo hi⟩
  · have none (x : Nat) (bound : x < 2 ^ 64) : x.testBit bit = false :=
      Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    rw [none wantedWide (by decide)]
    exact List.any_eq_false.mpr fun w _ => by rw [none _ (small_signed _ _)]; decide

private theorem sweep_accepts (words : Nat) (wires : List Nat) (sign : Nat → Bool) {covered : Nat}
    (all : wires.foldl (fun acc w => acc ||| signedEdges (wireAt words w) (sign w)) covered =
      wantedWide) :
    signedSweep (wires.map fun w => splitEdges (wireAt words w)) covered = true := by
  induction wires generalizing covered with
  | nil => simpa [signedSweep] using all
  | cons w rest ih =>
    simp only [List.map_cons, signedSweep]
    by_cases done : covered = wantedWide
    · simp [done]
    have step := ih (covered := covered ||| signedEdges (wireAt words w) (sign w)) all
    simp only [done, beq_iff_eq, ite_false]
    cases flag : sign w
    · apply Bool.or_eq_true_iff.mpr
      exact Or.inl (by simpa [signedEdges, flag] using step)
    · apply Bool.or_eq_true_iff.mpr
      exact Or.inr (by simpa [signedEdges, flag] using step)

theorem directs_complete {words : Nat} {wires : List Nat} {sign : Nat → Bool}
    (directed : ∀ a b : Nat, a < 16 → b < 16 → (0x35ec : Nat).testBit a = true →
      (0x35ec : Nat).testBit b = false → ∃ w ∈ wires,
        ((wireAt words w).testBit a ^^ sign w) = true ∧
        ((wireAt words w).testBit b ^^ sign w) = false) :
    directs words wires = true :=
  sweep_accepts words wires sign (directed_covers directed)

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

open L126597.AigCare PEqualNP.MetaComplexity

def coverTree (words : Nat) : Nat → Nat → List Nat → List (Nat × Nat) → Bool
  | 0, covered, chosen, _ => covered == wantedWide && directs words chosen
  | n + 1, covered, chosen, options =>
    if covered == wantedWide then true else
      let need := (wantedWide ^^^ covered).log2
      options.any fun (value, wire) =>
        value.testBit need && coverTree words n (covered ||| value) (wire :: chosen) options

def supportTree (state : Prefix) (saved : Memo) : Bool :=
  let must := unreadPorts state saved
  let budget := 12 - state.wire
  if must.length > budget then false else
    let covered := must.foldl (fun soFar w => soFar ||| saved.edges[w]?.getD 0) 0
    coverTree state.words (budget - must.length) covered must saved.edges.zipIdx

private theorem tree_or_merge (extra : List Nat) (f : Nat → Nat) (a b : Nat) :
    extra.foldl (fun s w => s ||| f w) (a ||| b) =
      extra.foldl (fun s w => s ||| f w) a ||| b := by
  induction extra generalizing a with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.foldl_cons]
    rw [show (a ||| b) ||| f w = (a ||| f w) ||| b by ac_rfl]
    exact ih _

private theorem tree_or_members (extra : List Nat) (f : Nat → Nat) (start bit : Nat) :
    (extra.foldl (fun acc v => acc ||| f v) start).testBit bit =
      (start.testBit bit || extra.any (fun v => (f v).testBit bit)) := by
  induction extra generalizing start with
  | nil => simp
  | cons x rest ih => simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]

private theorem coverTree_complete {words : Nat} {extra chosen : List Nat} {budget covered : Nat}
    {options : List (Nat × Nat)} {f : Nat → Nat}
    (count : extra.length ≤ budget) (optionsCover : ∀ w ∈ extra, (f w, w) ∈ options)
    (enough : extra.foldl (fun acc w => acc ||| f w) covered = wantedWide)
    (saturated : extra.length = budget → ∀ selected : List Nat,
      (∀ w, w ∈ selected ↔ w ∈ chosen ++ extra) → directs words selected = true) :
    coverTree words budget covered chosen options = true := by
  induction budget generalizing extra covered chosen with
  | zero =>
    have empty : extra = [] := List.length_eq_zero_iff.mp (by omega)
    subst extra
    have accepted := saturated rfl chosen (by simp)
    simpa [coverTree, accepted] using enough
  | succ budget ih =>
    by_cases done : covered = wantedWide
    · simp [coverTree, done]
    have δ : wantedWide ^^^ covered ≠ 0 := by
      intro eq
      have both := congrArg (fun v => v ^^^ covered) eq
      exact done (by simpa [Nat.xor_assoc] using both.symm)
    let k := (wantedWide ^^^ covered).log2
    have differs : (wantedWide.testBit k ^^ covered.testBit k) = true := by
      rw [← Nat.testBit_xor]
      exact Nat.testBit_log2 δ
    have total := congrArg (fun w : Nat => w.testBit k) enough
    rw [tree_or_members] at total
    have may : extra.any (fun w => (f w).testBit k) = true := by
      cases e : covered.testBit k <;> cases g : wantedWide.testBit k
      · simp [e, g] at differs
      · simpa [e, g] using total
      · simp [e, g] at total
      · simp [e, g] at differs
    obtain ⟨picked, member, yes⟩ := List.any_eq_true.mp may
    obtain ⟨front, back, shape⟩ := List.append_of_mem member
    have smaller : (front ++ back).length ≤ budget := by
      rw [shape] at count
      simp only [List.length_append, List.length_cons] at count ⊢
      omega
    have allowed : ∀ v ∈ front ++ back, (f v, v) ∈ options := by
      intro v mem
      apply optionsCover v
      rw [shape]
      rcases List.mem_append.mp mem with hv | hv
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
    have still : (front ++ back).foldl (fun acc w => acc ||| f w) (covered ||| f picked) = wantedWide := by
      rw [List.foldl_append, tree_or_merge]
      simpa only [shape, List.foldl_append, List.foldl_cons] using enough
    have nextCert : (front ++ back).length = budget → ∀ selected : List Nat,
        (∀ w, w ∈ selected ↔ w ∈ (picked :: chosen) ++ (front ++ back)) →
        directs words selected = true := by
      intro exactLength selected members
      have full : extra.length = budget + 1 := by
        rw [shape]
        simp only [List.length_append, List.length_cons] at exactLength ⊢
        omega
      apply saturated full selected
      intro v
      rw [members, shape]
      simp only [List.mem_append, List.mem_cons]
      tauto
    have fail : (covered == wantedWide) = false :=
      Bool.eq_false_iff.mpr fun ok => done (Nat.eq_of_beq_eq_true ok)
    simp only [coverTree, fail, Bool.false_eq_true, ite_false]
    exact List.any_eq_true.mpr ⟨(f picked, picked), optionsCover _ member,
      Bool.and_eq_true_iff.mpr ⟨yes, ih smaller allowed still nextCert⟩⟩

theorem tree_support_of_ports {state : Prefix} {ports : List Nat}
    (few : ports.toFinset.card ≤ 12 - state.wire)
    (before : ∀ w ∈ ports, w < state.wire) (included : unreadPorts state (memo state) ⊆ ports)
    (separates : ∀ a b : Nat, a < 16 → b < 16 →
      (0x35ec : Nat).testBit a ≠ (0x35ec : Nat).testBit b →
      ∃ w ∈ ports, (wireAt state.words w).testBit a ≠ (wireAt state.words w).testBit b)
    (saturated : ports.toFinset.card = 12 - state.wire → ∀ chosen : List Nat,
      (∀ w, w ∈ chosen ↔ w ∈ ports) → directs state.words chosen = true) :
    supportTree state (memo state) = true := by
  let must := unreadPorts state (memo state)
  let extra := (ports.toFinset \ must.toFinset).toList
  have subset : must.toFinset ⊆ ports.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (included (List.mem_toFinset.mp hw))
  have cardMust : must.toFinset.card = must.length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  have keep : must.length ≤ ports.toFinset.card := by
    rw [← cardMust]
    exact Finset.card_le_card subset
  have miss : must.length ≤ 12 - state.wire := by
    rw [← cardMust]
    exact (Finset.card_le_card subset).trans few
  have extraSize : extra.length = ports.toFinset.card - must.length := by
    simp [extra, Finset.card_sdiff_of_subset subset, cardMust]
  have inPorts (w : Nat) : w ∈ must ++ extra ↔ w ∈ ports := by
    by_cases h : w ∈ must
    · simp [h, included h]
    · simp [extra, h]
  have covered : mergeWide state.words (must ++ extra) = wantedWide := by
    apply lists_separate
    intro a b ha hb changeBit
    obtain ⟨w, mem, diff⟩ := separates a b ha hb changeBit
    exact ⟨w, (inPorts w).mpr mem, diff⟩
  have cached (w : Nat) (small : w < state.wire) :
      (memo state).edges[w]? = some (wideView (wireAt state.words w)) := by
    simp [memo, List.getElem?_range small]
  have unfolds (xs : List Nat) (all : ∀ w ∈ xs, w < state.wire) (start : Nat) :
      xs.foldl (fun acc w => acc ||| (memo state).edges[w]?.getD 0) start =
      xs.foldl (fun acc w => acc ||| wideView (wireAt state.words w)) start := by
    induction xs generalizing start with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.foldl_cons, cached w (all w (by simp)), Option.getD_some]
      exact ih (fun v hv => all v (List.mem_cons_of_mem _ hv)) _
  unfold supportTree
  change (if must.length > 12 - state.wire then false else
    coverTree state.words (12 - state.wire - must.length)
      (must.foldl (fun acc w => acc ||| (memo state).edges[w]?.getD 0) 0) must
      (memo state).edges.zipIdx) = true
  rw [ite_eq_right (Nat.not_lt_of_ge miss),
    unfolds must (fun w hw => List.mem_range.mp (List.mem_filter.mp hw).1)]
  apply coverTree_complete (extra := extra) (f := fun w => wideView (wireAt state.words w))
  · omega
  · intro w mem
    have small := before w ((inPorts w).mp (List.mem_append_right _ mem))
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (cached w small)
  · simpa [mergeWide, List.foldl_append] using covered
  · intro full selected listing
    apply saturated (by omega) selected
    intro w
    exact (listing w).trans (inPorts w)

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

open L126597.AigCare PEqualNP.MetaComplexity

def treePrefix : Nat → Prefix → Memo → Bool
  | 0, state, saved => if supportTree state saved then plainTail state else true
  | fuel + 1, state, saved =>
    if state.wire == 7 && !supportTree state saved then true else
      (pairs state.wire).all fun g =>
        match extendSorted state g with
        | none => true
        | some next => treePrefix fuel next (extendMemo state saved g)

def treeSecond (first second : Nat × Nat) : Bool :=
  match (extendSorted initial first).bind (extendSorted · second) with
  | none => true
  | some state => treePrefix 2 state (memo state)

def treeFirst (first : Nat × Nat) : Bool :=
  (viableSeconds first).all (treeSecond first)

private theorem tree_unread {state : Prefix} {front : List (Nat × Nat)} {w : Nat}
    (reverse : state.reverse = front.reverse) (needed : w ∈ unreadPorts state (memo state)) :
    w ∉ edgeSources front := by
  intro used
  obtain ⟨g, member, port⟩ := List.mem_flatMap.mp used
  have isPort : (g.1 / 2 == w || g.2 / 2 == w) = true := by
    have equal : g.1 / 2 = w ∨ g.2 / 2 = w := by simpa [eq_comm] using port
    simpa using equal
  have present : (state.reverse.any (fun p => p.1 / 2 == w || p.2 / 2 == w)) = true :=
    List.any_eq_true.mpr ⟨g, (by simpa [reverse] using member), isPort⟩
  have missing := (List.mem_filter.mp needed).2
  change (!(readMask state.reverse).testBit w) = true at missing
  rw [early_read_bit, present] at missing
  cases missing

private theorem tree_index : ∀ j : Fin 16, tableIndex (rowInput j.val) = j.val := by
  decide +kernel

theorem actual_support_tree {p : Projection} {front tail : List (Nat × Nat)} {state : Prefix}
    (excluded : Excluded) (ok : Logical p) (split : p.nodes = front ++ tail)
    (strict : front.length < 7) (width : state.wire = 4 + front.length)
    (words : state.words = aigWords front) (reverse : state.reverse = front.reverse) :
    supportTree state (memo state) = true := by
  let ports := (support (4 + front.length) tail).toList
  have length : front.length + tail.length = 7 := by simpa [split] using ok.length
  have size : ports.toFinset.card ≤ 12 - state.wire := by
    have card := support_card excluded ok split strict
    have portCard : ports.toFinset.card = (support (4 + front.length) tail).card := by simp [ports]
    omega
  have inside : ∀ w ∈ ports, w < state.wire := by
    intro w listed
    exact width.symm ▸ (mem_support.mp (Finset.mem_toList.mp listed)).2
  have included : unreadPorts state (memo state) ⊆ ports := by
    intro w must
    have before := List.mem_range.mp (List.mem_filter.mp must).1
    exact Finset.mem_toList.mpr
      (unread_in_support excluded ok split strict (width ▸ before) (tree_unread reverse must))
  apply tree_support_of_ports size inside included
  · intro a b ha hb changed
    have different : (0x35ec : Nat).testBit (tableIndex (rowInput a)) ≠
        (0x35ec : Nat).testBit (tableIndex (rowInput b)) := by
      rw [tree_index ⟨a, ha⟩, tree_index ⟨b, hb⟩]
      exact changed
    obtain ⟨w, member, separates⟩ := support_separates ok split strict ha hb different
    exact ⟨w, Finset.mem_toList.mpr member, by simpa [words] using separates⟩
  · intro full selected member
    have cap : (support (4 + front.length) tail).card = 12 - state.wire := by
      simpa [ports] using full
    obtain ⟨sign, separates⟩ := saturated_separates excluded ok split strict (by omega)
    have ordered : Ordered front := by
      intro j a b found
      have hi := (List.getElem?_eq_some_iff.mp found).1
      apply ok.ordered j a b
      rwa [split, List.getElem?_append_left hi]
    apply directs_complete (sign := sign)
    intro a b ha hb yes no
    have left : evalAig p (rowInput a) = true := by
      rw [ok.computes, tree_index ⟨a, ha⟩]
      exact yes
    have right : evalAig p (rowInput b) = false := by
      rw [ok.computes, tree_index ⟨b, hb⟩]
      exact no
    obtain ⟨w, found, on, off⟩ := separates (rowInput a) (rowInput b) left right
    have limit := (mem_support.mp found).2
    refine ⟨w, (member w).mpr (Finset.mem_toList.mpr found), ?_, ?_⟩
    · rwa [words, wire_semantics front ordered limit ha]
    · rwa [words, wire_semantics front ordered limit hb]

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

private theorem contains_bit (set value : Nat) : containsWord set value = set.testBit value := by
  unfold containsWord
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

private theorem initial_seen_small : ∀ n : Fin 128, containsWord rawSeen n.val = true →
    ∃ w : Fin 4, careNorm (wireAt rawWords w.val) = n.val := by
  decide +kernel

private theorem initial_state : StateOf initial [] where
  count := rfl
  packed := rfl
  reverse := rfl
  roots := roots_initial
  seen := by
    intro value hit
    by_cases small : value < 128
    · obtain ⟨w, eq⟩ := initial_seen_small ⟨value, small⟩ hit
      exact ⟨w.val, w.isLt, eq⟩
    · have bound : rawSeen < 2 ^ value := by
        have base : rawSeen < 2 ^ 128 := by decide
        exact base.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      change containsWord rawSeen value = true at hit
      rw [contains_bit, Nat.testBit_lt_two_pow bound] at hit
      cases hit

private theorem advance {p : Projection}  {state : Prefix}
    {front rest : List (Nat × Nat)} {gate : Nat × Nat} (excluded : Excluded) (ok : Logical p)
    (sig : p.nodes = (front ++ [gate]) ++ rest) (invariant : StateOf state front) :
    ∃ next, extend state gate = some next ∧ StateOf next (front ++ [gate]) := by
  let value := meet state.words gate
  let norm := careNorm value
  have oldBound : state.words < 2 ^ (16 * state.wire) := by
    simpa [invariant.packed, invariant.count] using words_bound front
  have here : wireAt (aigWords p.nodes) (4 + front.length) = value := by
    rw [sig, prefix_wire (by simp), aigWords_snoc, added_wire (words_bound front) (meet_bounded _ _)]
    change meet (aigWords front) gate = meet state.words gate
    rw [invariant.packed]
  have frontBound : front.length < 7 := by
    have h := congrArg List.length sig
    rw [ok.length] at h
    simp only [List.length_append, List.length_singleton] at h
    omega
  have distinct := packedCare_fresh excluded ok frontBound
  have nonzero : norm ≠ 0 := by simpa [norm, here] using distinct.1
  have absent : containsWord state.seen norm = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨w, within, eq⟩ := invariant.seen norm found
    have wBound : w < 4 + front.length := by simpa [invariant.count] using within
    have old : wireAt (aigWords p.nodes) w = wireAt state.words w := by
      rw [sig, List.append_assoc, prefix_wire wBound, invariant.packed]
    exact distinct.2 w wBound (by rw [here, old]; exact eq.symm)
  let next : Prefix := ⟨state.wire + 1, putWire state.words state.wire value,
    addWord state.seen norm, addReady state.positive state.wire value (target false),
    addReady state.negative state.wire value (target true), gate :: state.reverse⟩
  have extension : extend state gate = some next := by
    have nz : careNorm (meet state.words gate) ≠ 0 := nonzero
    have missing : containsWord state.seen (careNorm (meet state.words gate)) = false := absent
    simp [extend, next, value, norm, nz, missing]
  refine ⟨next, extension, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, extend_roots oldBound invariant.roots extension⟩
  · simp [next, invariant.count, Nat.add_assoc]
  · simp [next, value, aigWords_snoc, invariant.packed, invariant.count]
  · simp [next, invariant.reverse]
  · intro t hit
    change containsWord (addWord state.seen norm) t = true at hit
    rw [contains_bit, addWord, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at hit
    rcases Bool.or_eq_true_iff.mp hit with previous | added
    · obtain ⟨w, before, hw⟩ := invariant.seen t (by rwa [contains_bit])
      exact ⟨w, by dsimp [next]; omega, by
        dsimp only [next]
        rw [earlier_wire before]
        exact hw⟩
    · have equal : norm = t := of_decide_eq_true added
      exact ⟨state.wire, by dsimp [next]; omega, by
        dsimp only [next]
        rw [added_wire oldBound (meet_bounded _ _)]
        exact equal⟩

private theorem pair_in {wire a b : Nat} (left : a / 2 < b / 2) (right : b / 2 < wire) :
    (a, b) ∈ pairs wire := by
  apply List.mem_flatMap.mpr
  refine ⟨b, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨a, ?_, rfl⟩⟩
  exact List.mem_range.mpr (by omega)

private theorem respects_next {p : Projection} {state : Prefix} {gate : Nat × Nat}
    {front rest : List (Nat × Nat)} (ord : FrontOrdered p)
    (sig : p.nodes = (front ++ [gate]) ++ rest) (frontBound : front.length < 4)
    (invariant : StateOf state front) : respects state gate = true := by
  induction front using List.reverseRecOn with
  | nil => simp [respects, invariant.reverse]
  | append_singleton before previous _ =>
    have sig' : p.nodes = before ++ previous :: gate :: rest := by
      simpa [List.append_assoc] using sig
    have jBound : before.length < 3 := by
      simp only [List.length_append, List.length_singleton] at frontBound
      omega
    have old : nodeAt p before.length = previous := by unfold nodeAt; rw [sig']; simp
    have new : nodeAt p (before.length + 1) = gate := by
      unfold nodeAt
      rw [sig']
      simp [List.getElem?_append_right]
    have le := ord before.length jBound
    rw [old, new] at le
    simp [respects, invariant.reverse, le]

private theorem follow_early {p : Projection} (excluded : Excluded) (ok : Logical p) (ord : FrontOrdered p)
    (extra : List (Nat × Nat)) {front rest : List (Nat × Nat)} {state : Prefix}
    (sig : p.nodes = (front ++ extra) ++ rest) (invariant : StateOf state front)
    (frontBound : front.length + extra.length ≤ 4)
    (checked : treePrefix extra.length state (memo state) = true) :
    ∃ terminal, StateOf terminal (front ++ extra) ∧ plainTail terminal = true := by
  induction extra generalizing front state with
  | nil =>
    have supported := actual_support_tree excluded ok
      (show p.nodes = front ++ rest by simpa using sig) (by simp at frontBound; omega)
      invariant.count invariant.packed invariant.reverse
    refine ⟨state, by simpa using invariant, ?_⟩
    simpa [treePrefix, supported] using checked
  | cons gate extra ih =>
    have split : p.nodes = (front ++ [gate]) ++ (extra ++ rest) := by
      simpa [List.append_assoc] using sig
    obtain ⟨next, extension, newState⟩ := advance excluded ok split invariant
    have accepted := respects_next ord split
      (by simp only [List.length_cons] at frontBound; omega) invariant
    have sortedExtension : extendSorted state gate = some next := by
      simp [extendSorted, accepted, extension]
    have gateAt : p.nodes[front.length]? = some gate := by
      rw [split, List.append_assoc]
      simp
    have order := ok.ordered front.length gate.1 gate.2 (by rwa [show (gate.1, gate.2) = gate from rfl])
    have chosen : gate ∈ pairs state.wire := by
      rw [invariant.count]
      exact pair_in order.1 order.2
    have supported := actual_support_tree excluded ok
      (show p.nodes = front ++ ((gate :: extra) ++ rest) by simpa [List.append_assoc] using sig)
      (by simp only [List.length_cons] at frontBound; omega)
      invariant.count invariant.packed invariant.reverse
    simp only [List.length_cons, treePrefix, supported, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false] at checked
    have remaining := List.all_eq_true.mp checked gate chosen
    have bounded : state.words < 2 ^ (16 * state.wire) := by
      simpa [invariant.packed, invariant.count] using words_bound front
    have transfer := (early_extension bounded sortedExtension).2.2
    rw [sortedExtension, transfer] at remaining
    have short : (front ++ [gate]).length + extra.length ≤ 4 := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at frontBound ⊢
      omega
    have h := ih (front := front ++ [gate]) (state := next) (by simpa [List.append_assoc] using sig)
      newState short remaining
    simpa [List.append_assoc] using h

private theorem early_bootstrap (checked : (pairs 4).all treeFirst = true) :
    treePrefix 4 initial (memo initial) = true := by
  rw [treePrefix]
  have zeroGuard : (initial.wire == 7 && !supportTree initial (memo initial)) = false := rfl
  simp only [zeroGuard, Bool.false_eq_true, ite_false]
  apply List.all_eq_true.mpr
  intro first member
  cases firstStep : extendSorted initial first with
  | none => rfl
  | some middle =>
    obtain ⟨middleWidth, middleRange, memoMiddle⟩ :=
      early_extension (state := initial) (by decide +kernel) firstStep
    have five : middle.wire = 5 := middleWidth
    change treePrefix 3 middle (extendMemo initial (memo initial) first) = true
    rw [memoMiddle, treePrefix.eq_2, five]
    simp only [Nat.reduceBEq, Bool.false_and, Bool.false_eq_true, ite_false]
    apply List.all_eq_true.mpr
    intro second listed
    cases secondStep : extendSorted middle second with
    | none => rfl
    | some last =>
      have memoLast := (early_extension middleRange secondStep).2.2
      change treePrefix 2 last (extendMemo middle (memo middle) second) = true
      rw [memoLast]
      have viable : second ∈ viableSeconds first := by
        simp [viableSeconds, firstStep, secondStep, listed]
      have available : (viableSeconds first).all (treeSecond first) = true :=
        List.all_eq_true.mp checked first member
      simpa [treeSecond, firstStep, secondStep] using List.all_eq_true.mp available second viable

theorem classify_of_tree_checks (excluded : Excluded) (checked : (pairs 4).all treeFirst = true)
    {p : Projection} (ok : Logical p) (ord : FrontOrdered p) : p ∈ sortedRoster := by
  let front := p.nodes.take 4
  let tail := p.nodes.drop 4
  have count : front.length = 4 := by simp [front, ok.length]
  have tailCount : tail.length = 3 := by simp [tail, ok.length]
  obtain ⟨a, b, c, tailEq⟩ : ∃ a b c, tail = [a, b, c] := by
    rcases tail with _ | ⟨a, rest⟩
    · simp at tailCount
    rcases rest with _ | ⟨b, rest⟩
    · simp at tailCount
    rcases rest with _ | ⟨c, rest⟩
    · simp at tailCount
    have rem : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at tailCount
      omega
    exact ⟨a, b, c, by rw [rem]⟩
  have split : p.nodes = front ++ [a, b, c] := by
    have combined : p.nodes = front ++ tail := (List.take_append_drop 4 p.nodes).symm
    rwa [tailEq] at combined
  have checkedPrefix : treePrefix front.length initial (memo initial) = true := by
    rw [count]
    exact early_bootstrap checked
  obtain ⟨state, valid, hit⟩ := follow_early excluded ok ord front
    (by simpa using split) initial_state (by simp [count]) checkedPrefix
  exact early_tail_member excluded ok split count (by rw [valid.count, List.nil_append, count])
    (by simpa using valid.packed) (by simpa using valid.reverse) valid.roots hit

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_2 : treeFirst (0, 2) = true := by
  rw [treeFirst, show viableSeconds (0, 2) = [(1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 8), (7, 8), (0, 9), (2, 9), (5, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_2 : treeFirst (1, 2) = true := by
  rw [treeFirst, show viableSeconds (1, 2) = [(0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (4, 8), (5, 8), (1, 9), (2, 9), (4, 9), (5, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_3 : treeFirst (0, 3) = true := by
  rw [treeFirst, show viableSeconds (0, 3) = [(1, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (4, 8), (5, 8), (0, 9), (3, 9), (4, 9), (5, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_3 : treeFirst (1, 3) = true := by
  rw [treeFirst, show viableSeconds (1, 3) = [(0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 8), (7, 8), (1, 9), (3, 9), (4, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_4 : treeFirst (0, 4) = true := by
  rw [treeFirst, show viableSeconds (0, 4) = [(1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 9), (3, 9), (4, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_4 : treeFirst (1, 4) = true := by
  rw [treeFirst, show viableSeconds (1, 4) = [(2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (2, 8), (3, 8), (6, 8), (7, 8), (1, 9), (2, 9), (3, 9), (4, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_2_4 : treeFirst (2, 4) = true := by
  rw [treeFirst, show viableSeconds (2, 4) = [(3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (1, 9), (2, 9), (4, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_3_4 : treeFirst (3, 4) = true := by
  rw [treeFirst, show viableSeconds (3, 4) = [(0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 8), (1, 8), (6, 8), (7, 8), (0, 9), (1, 9), (3, 9), (4, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_5 : treeFirst (0, 5) = true := by
  rw [treeFirst, show viableSeconds (0, 5) = [(1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (2, 8), (3, 8), (6, 8), (7, 8), (0, 9), (2, 9), (3, 9), (5, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_5 : treeFirst (1, 5) = true := by
  rw [treeFirst, show viableSeconds (1, 5) = [(2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (1, 9), (2, 9), (5, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_2_5 : treeFirst (2, 5) = true := by
  rw [treeFirst, show viableSeconds (2, 5) = [(3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 8), (1, 8), (6, 8), (7, 8), (0, 9), (1, 9), (2, 9), (5, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_3_5 : treeFirst (3, 5) = true := by
  rw [treeFirst, show viableSeconds (3, 5) = [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 9), (3, 9), (5, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_6 : treeFirst (0, 6) = true := by
  rw [treeFirst, show viableSeconds (0, 6) = [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 9), (2, 9), (5, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_6 : treeFirst (1, 6) = true := by
  rw [treeFirst, show viableSeconds (1, 6) = [(2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (2, 8), (3, 8), (4, 8), (5, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_2_6 : treeFirst (2, 6) = true := by
  rw [treeFirst, show viableSeconds (2, 6) = [(3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 8), (1, 8), (4, 8), (5, 8), (0, 9), (1, 9), (2, 9), (4, 9), (5, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_3_6 : treeFirst (3, 6) = true := by
  rw [treeFirst, show viableSeconds (3, 6) = [(4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (1, 9), (3, 9), (4, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_4_6 : treeFirst (4, 6) = true := by
  rw [treeFirst, show viableSeconds (4, 6) = [(5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (2, 8), (3, 8), (1, 9), (2, 9), (3, 9), (4, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_5_6 : treeFirst (5, 6) = true := by
  rw [treeFirst, show viableSeconds (5, 6) = [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 8), (1, 8), (0, 9), (1, 9), (2, 9), (5, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_7 : treeFirst (0, 7) = true := by
  rw [treeFirst, show viableSeconds (0, 7) = [(1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (2, 8), (3, 8), (4, 8), (5, 8), (0, 9), (2, 9), (3, 9), (4, 9), (5, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_7 : treeFirst (1, 7) = true := by
  rw [treeFirst, show viableSeconds (1, 7) = [(2, 7), (3, 7), (4, 7), (5, 7), (1, 9), (3, 9), (4, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_2_7 : treeFirst (2, 7) = true := by
  rw [treeFirst, show viableSeconds (2, 7) = [(3, 7), (4, 7), (5, 7), (0, 9), (2, 9), (5, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_3_7 : treeFirst (3, 7) = true := by
  rw [treeFirst, show viableSeconds (3, 7) = [(4, 7), (5, 7), (0, 8), (1, 8), (4, 8), (5, 8), (0, 9), (1, 9), (3, 9), (4, 9), (5, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_4_7 : treeFirst (4, 7) = true := by
  rw [treeFirst, show viableSeconds (4, 7) = [(5, 7), (0, 8), (1, 8), (0, 9), (1, 9), (3, 9), (4, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_5_7 : treeFirst (5, 7) = true := by
  rw [treeFirst, show viableSeconds (5, 7) = [(2, 8), (3, 8), (0, 9), (2, 9), (3, 9), (5, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end L127557.Aig.BinaryOrder.Check

namespace L127557.Aig.BinaryOrder.Check

theorem tree_checked : (pairs 4).all treeFirst = true := by
  rw [show pairs 4 = [(0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7)] from rfl]
  simp only [List.all_cons, List.all_nil, first_0_2, first_1_2, first_0_3, first_1_3, first_0_4, first_1_4, first_2_4, first_3_4, first_0_5, first_1_5, first_2_5, first_3_5, first_0_6, first_1_6, first_2_6, first_3_6, first_4_6, first_5_6, first_0_7, first_1_7, first_2_7, first_3_7, first_4_7, first_5_7, Bool.true_and]

end L127557.Aig.BinaryOrder.Check

namespace L127557

open PEqualNP.MetaComplexity
open Aig.BinaryOrder

private theorem no_admissible (p : Aig.Projection) (phases : Nat)
    (ok : Aig.Admissible p phases) (_ : Aig.output p phases % 2 = 0) : False := by
  apply raw_impossible _ ok
  apply raw_roster_complete_of_sorted
    (fun _ legal ordered => Check.classify_of_tree_checks FreeCare.excluded Check.tree_checked legal ordered)
  exact Logical.ofAdmissible ok

theorem core_exact : HasCircuitSize 4 core 10 ∧ ∀ s, HasCircuitSize 4 core s → 10 ≤ s :=
  ⟨upper_core, lower_core_of_aig seven_binary no_admissible⟩

theorem exact_size : HasCircuitSize 6 original 12 ∧ ∀ s, HasCircuitSize 6 original s → 12 ≤ s :=
  exact_size_of_aig seven_binary no_admissible

end L127557

end PEqualNP.Outside.V_meta_127557__k12

theorem PEqualNP.Outside.V_meta_127557__k12 :(
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6911956294369583264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
      ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6911956294369583264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t
  ) := by
  exact PEqualNP.Outside.V_meta_127557__k12.L127557.exact_size
