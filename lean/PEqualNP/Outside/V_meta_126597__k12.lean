import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126597__k12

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

namespace L126597.Cofactors

open PEqualNP.MetaComplexity
open ReaderSupport.Readers
open ReaderSupport.PermInputs (drop_pinned)

def f6 (x : Fin 6 → Bool) : Bool := (765892898928494728 : Nat).testBit (tableIndex x)

def f5 (x : Fin 5 → Bool) : Bool := (184524936 : Nat).testBit (tableIndex x)

def f4 (b : Bool) (x : Fin 4 → Bool) : Bool :=
  (if b then (12170 : Nat) else 12160).testBit (tableIndex x)

private def inputD : Fin 6 := 3

private theorem changingD : Dep f6 inputD :=
  ⟨fun i => (32 : Nat).testBit i.val, by decide +kernel⟩

private theorem pinnedVaries (b : Bool) : ∃ x y : Fin 6 → Bool,
    f6 (Function.update x inputD b) ≠ f6 (Function.update y inputD b) := by
  cases b <;> exact ⟨fun _ => false, fun i => (3 : Nat).testBit i.val, by decide +kernel⟩

set_option maxRecDepth 8192 in
private theorem pinnedIsF5 : (fun x : Fin 5 → Bool => f6 (Fin.insertNth inputD true x)) = f5 := by
  exact funext (show ∀ x : Fin 5 → Bool, _ from by decide +kernel)

theorem lift6 {k : Nat} (_positive : 1 ≤ k) (lower : ∀ t, HasCircuitSize 5 f5 t → k ≤ t) :
    ∀ t, HasCircuitSize 6 f6 t → k + 1 ≤ t := by
  intro t builds
  obtain ⟨gs, out, least, size⟩ := exists_least 6 f6 t (dep_nc changingD) builds
  obtain ⟨j, read⟩ := L126597.ReaderPath.has_reader least inputD changingD (pinnedVaries false)
  obtain ⟨u, saves, pinned⟩ := least.save inputD true (pinnedVaries true) {j} (by
    intro i member
    have same := Finset.mem_singleton.mp member
    subst i
    exact rc_input true read)
  have smaller := drop_pinned 5 (by decide) f6 inputD true u pinned
  rw [pinnedIsF5] at smaller
  have fromLower := lower u smaller
  simp at saves
  omega

end L126597.Cofactors

namespace L126597.ReaderPath

open PEqualNP.MetaComplexity
open ReaderSupport.Readers

private theorem pinnedF4 (b : Bool) :
    (fun x : Fin 4 → Bool ↦ Cofactors.f5 (Fin.insertNth (1 : Fin 5) b x)) = Cofactors.f4 b := by
  cases b <;> exact funext (show ∀ x : Fin 4 → Bool, _ from by decide +kernel)

private theorem bothVary (b : Bool) : ∃ x y : Fin 5 → Bool,
    Cofactors.f5 (Function.update x (1 : Fin 5) b) ≠ Cofactors.f5 (Function.update y (1 : Fin 5) b) := by
  cases b
  · exact ⟨fun _ ↦ false, fun i ↦ (13 : Nat).testBit i.val, by decide +kernel⟩
  · exact ⟨fun _ ↦ false, fun i ↦ (1 : Nat).testBit i.val, by decide +kernel⟩

theorem specialized (floorFalse : ∀ s, HasCircuitSize 4 (Cofactors.f4 false) s → 8 ≤ s)
    (floorTrue : ∀ s, HasCircuitSize 4 (Cofactors.f4 true) s → 9 ≤ s)
    (small : HasCircuitSize 5 Cofactors.f5 10) :
    ∃ gs o p q first next, Least 5 Cofactors.f5 gs o ∧ gs.length ≤ 10 ∧
      Shape 4 (1 : Fin 5) gs p q first next := by
  have essential : Dep Cofactors.f5 (1 : Fin 5) :=
    ⟨fun i ↦ (1 : Nat).testBit i.val, by decide +kernel⟩
  apply one_and_one_or (falseFloor := 8) (trueFloor := 9) (by decide) _ _ essential bothVary
    ?_ (by decide) (by decide) small
  intro b t reduced
  rw [pinnedF4] at reduced
  cases b
  · exact floorFalse t reduced
  · exact floorTrue t reduced

end L126597.ReaderPath

namespace L126597.ReaderPath

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open ReaderSupport.Readers

variable {n : Nat} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {out p q : Nat}
  {i : Fin (n + 1)} {first next : Gate}

theorem path_agreement (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {x y : Fin (n + 1) → Bool} (raw : ∀ j, j ≠ i → x j = y j)
    (w : Nat) (notInput : w ≠ (i : Nat)) (notAnd : w ≠ n + 1 + p)
    (cut : w < n + 1 + q ∨ vl gs x (n + 1 + q) = vl gs y (n + 1 + q)) :
    vl gs x w = vl gs y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases init : w < n + 1
    · rw [vl_input gs x w init, vl_input gs y w init]
      exact raw _ (fun eq ↦ notInput (congrArg Fin.val eq))
    obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
    by_cases atOr : r = q
    · subst r
      exact cut.resolve_left (by omega)
    cases hr : gs[r]? with
    | none =>
      have above := List.getElem?_eq_none_iff.mp hr
      rw [vl_beyond gs x _ (by omega), vl_beyond gs y _ (by omega)]
    | some g =>
      rw [vl_gate gs L.hcl x r g hr, vl_gate gs L.hcl y r g hr]
      congr 1
      apply List.map_congr_left
      intro a pos
      have before : a < n + 1 + r := (L.hcl r g hr).lt a pos
      apply ih a before
      · intro e
        exact notAnd (by rw [shape.uniqueFirst r ⟨g, hr, e ▸ pos⟩])
      · intro e
        exact atOr (shape.uniqueNext r ⟨g, hr, e ▸ pos⟩)
      · exact cut.imp (fun l ↦ before.trans l) id

theorem active_sources (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {x y : Fin (n + 1) → Bool} (raw : ∀ j, j ≠ i → x j = y j)
    (lo : x i = false) (hi : y i = true) (changes : f x ≠ f y)
    (outNotRaw : out ≠ (i : Nat)) (outNotAnd : out ≠ n + 1 + p)
    {a b : Nat} (firstIn : first.inputs = [(i : Nat), a] ∨ first.inputs = [a, (i : Nat)])
    (nextIn : next.inputs = [n + 1 + p, b] ∨ next.inputs = [b, n + 1 + p])
    (bNotRaw : b ≠ (i : Nat)) (bNotAnd : b ≠ n + 1 + p) :
    vl gs y a = true ∧ vl gs x b = false := by
  have rawx : vl gs x i = false := by rwa [vl_input gs x i i.isLt]
  have rawy : vl gs y i = true := by rwa [vl_input gs y i i.isLt]
  have andx : vl gs x (n + 1 + p) = false := by
    rw [vl_gate gs L.hcl x p first shape.firstGate, shape.firstAnd]
    rcases firstIn with v | v <;> simp [v, GateOp.eval, rawx]
  have andy : vl gs y (n + 1 + p) = vl gs y a := by
    rw [vl_gate gs L.hcl y p first shape.firstGate, shape.firstAnd]
    rcases firstIn with v | v <;> simp [v, GateOp.eval, rawy]
  have bIn : b ∈ next.inputs := by
    rcases nextIn with e | e <;> simp [e]
  have bBefore := (L.hcl q next shape.nextGate).lt b bIn
  have bSame := path_agreement L shape raw b bNotRaw bNotAnd (Or.inl bBefore)
  have orx : vl gs x (n + 1 + q) = vl gs x b := by
    rw [vl_gate gs L.hcl x q next shape.nextGate, shape.nextOr]
    rcases nextIn with v | v <;> simp [v, GateOp.eval, andx]
  have ory : vl gs y (n + 1 + q) = (vl gs y a || vl gs y b) := by
    rw [vl_gate gs L.hcl y q next shape.nextGate, shape.nextOr]
    rcases nextIn with v | v <;> simp [v, GateOp.eval, andy, Bool.or_comm]
  have gateChanges : vl gs x (n + 1 + q) ≠ vl gs y (n + 1 + q) := by
    intro same
    have output := path_agreement L shape raw out outNotRaw outNotAnd (Or.inr same)
    rw [L.hev, L.hev] at output
    exact changes output
  rw [orx, ory, ← bSame] at gateChanges
  cases A : vl gs y a <;> cases B : vl gs x b <;> simp_all

end L126597.ReaderPath

namespace L126597.ReaderPath

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open ReaderSupport.Readers

variable {n : Nat} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {out p q : Nat}
  {i : Fin (n + 1)} {first next : Gate}

private theorem binary_sources {m : Nat} {g : Gate} (clean : CleanGate m g)
    (op : g.op = GateOp.and ∨ g.op = GateOp.or) {w : Nat} (occurs : w ∈ g.inputs) :
    ∃ z, z < m ∧ (g.inputs = [w, z] ∨ g.inputs = [z, w]) := by
  rcases clean with ⟨negation, _⟩ | ⟨_, a, b, ha, hb, inputs⟩
  · rcases op with binary | binary <;> rw [negation] at binary <;> cases binary
  rw [inputs] at occurs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl
  · exact ⟨b, hb, Or.inl inputs⟩
  · exact ⟨a, ha, Or.inr inputs⟩

private theorem other_mem {g : Gate} {a w : Nat} (pair : g.inputs = [w, a] ∨ g.inputs = [a, w]) :
    a ∈ g.inputs := by
  rcases pair with pair | pair <;> simp [pair]

structure Sources (n : Nat) (i : Fin (n + 1)) (p q : Nat) (first next : Gate)
    (a b : Nat) : Prop where
  firstIn : first.inputs = [(i : Nat), a] ∨ first.inputs = [a, (i : Nat)]
  nextIn : next.inputs = [n + 1 + p, b] ∨ next.inputs = [b, n + 1 + p]
  aBound : a < n + 1 + p
  bBound : b < n + 1 + q
  aNotRaw : a ≠ (i : Nat)
  bNotRaw : b ≠ (i : Nat)
  bNotAnd : b ≠ n + 1 + p

theorem exists_sources (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    (nonconstant : ∃ x y, f x ≠ f y) : ∃ a b, Sources n i p q first next a b := by
  obtain ⟨a, aBound, firstIn⟩ := binary_sources (L.hcl p first shape.firstGate)
    (Or.inl shape.firstAnd) shape.firstRead
  obtain ⟨b, bBound, nextIn⟩ := binary_sources (L.hcl q next shape.nextGate)
    (Or.inr shape.nextOr) shape.nextRead
  have pBound := reads_len (w := (i : Nat)) ⟨first, shape.firstGate, shape.firstRead⟩
  have qBound := reads_len (w := n + 1 + p) ⟨next, shape.nextGate, shape.nextRead⟩
  refine ⟨a, b, firstIn, nextIn, aBound, bBound, ?_, ?_, ?_⟩
  · intro equal
    apply L.no_alias nonconstant p pBound i (by omega)
    intro x
    rw [vl_gate gs L.hcl x p first shape.firstGate, shape.firstAnd]
    rcases firstIn with inputs | inputs <;> simp [inputs, equal, GateOp.eval]
  · intro equal
    have reads : Reads gs q i := ⟨next, shape.nextGate, equal ▸ other_mem nextIn⟩
    exact (Nat.ne_of_gt shape.ordered) (shape.uniqueFirst q reads)
  · intro equal
    apply L.no_alias nonconstant q qBound (n + 1 + p) (by omega)
    intro x
    rw [vl_gate gs L.hcl x q next shape.nextGate, shape.nextOr]
    rcases nextIn with inputs | inputs <;> simp [inputs, equal, GateOp.eval]

private def oldIndex (p q j : Nat) : Nat :=
  if j < p then j else if j < q - 1 then j + 1 else j + 2

private def newIndex (p q j : Nat) : Nat :=
  if j < p then j else if j < q then j - 1 else j - 2

private theorem oldIndex_valid {p q j size : Nat} (pq : p < q) (hq : q < size)
    (hj : j < size - 2) :
    oldIndex p q j < size ∧ oldIndex p q j ≠ p ∧ oldIndex p q j ≠ q := by
  unfold oldIndex
  split_ifs <;> omega

private theorem newIndex_valid {p q j size : Nat} (pq : p < q) (hq : q < size)
    (hj : j < size) (notP : j ≠ p) (notQ : j ≠ q) :
    newIndex p q j < size - 2 ∧ oldIndex p q (newIndex p q j) = j := by
  unfold oldIndex newIndex
  split_ifs <;> omega

private theorem indices_roundtrip {p q j : Nat} (pq : p < q) :
    newIndex p q (oldIndex p q j) = j := by
  unfold newIndex oldIndex
  split_ifs <;> omega

private theorem newIndex_lt {p q j k : Nat} (pq : p < q) (jk : j < k)
    (jNotP : j ≠ p) (jNotQ : j ≠ q) (kNotP : k ≠ p) (kNotQ : k ≠ q) :
    newIndex p q j < newIndex p q k := by
  unfold newIndex
  split_ifs <;> omega

private def rawWire (i : Fin (n + 1)) (p q w : Nat) : Nat :=
  if w < n + 1 then (if w < i.val then w else w - 1) else n + newIndex p q (w - (n + 1))

private def bypass (i : Fin (n + 1)) (p q b w : Nat) : Nat :=
  rawWire i p q (if w = n + 1 + q then b else w)

private theorem rawWire_raw {w : Nat} (hw : w < n + 1) (hi : w ≠ i.val) :
    rawWire i p q w < n := by
  have hi' := i.isLt
  simp only [rawWire, ite_eq_left hw]
  split_ifs <;> omega

private theorem rawWire_gate (r : Nat) :
    rawWire i p q (n + 1 + r) = n + newIndex p q r := by
  unfold rawWire
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem rawWire_lt {w r : Nat} (pq : p < q) (hr : w < n + 1 + r)
    (ri : r ≠ p) (rj : r ≠ q) (hi : w ≠ i.val)
    (hp : w ≠ n + 1 + p) (hq : w ≠ n + 1 + q) :
    rawWire i p q w < n + newIndex p q r := by
  by_cases input : w < n + 1
  · have := rawWire_raw (p := p) (q := q) input hi
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, w = n + 1 + j := ⟨w - (n + 1), by omega⟩
    rw [rawWire_gate]
    exact Nat.add_lt_add_left (newIndex_lt pq (by omega) (by omega) (by omega) ri rj) _

private theorem bypass_lt {w b r : Nat} (pq : p < q) (hr : w < n + 1 + r)
    (ri : r ≠ p) (rj : r ≠ q) (hi : w ≠ i.val) (hp : w ≠ n + 1 + p)
    (hb : b < n + 1 + q) (bi : b ≠ i.val) (bp : b ≠ n + 1 + p) :
    bypass i p q b w < n + newIndex p q r := by
  unfold bypass
  split_ifs with equals
  · exact rawWire_lt pq (by omega) ri rj bi bp (by omega)
  · exact rawWire_lt pq hr ri rj hi hp equals

private theorem ordinary_no_raw (shape : Shape n i gs p q first next)
    {r : Nat} {g : Gate} (hr : gs[r]? = some g) (rn : r ≠ p) {w : Nat} (hw : w ∈ g.inputs) :
    w ≠ i.val := by
  intro eq
  exact rn (shape.uniqueFirst r ⟨g, hr, eq ▸ hw⟩)

private theorem ordinary_no_and (shape : Shape n i gs p q first next)
    {r : Nat} {g : Gate} (hr : gs[r]? = some g) (rn : r ≠ q) {w : Nat} (hw : w ∈ g.inputs) :
    w ≠ n + 1 + p := by
  intro eq
  exact rn (shape.uniqueNext r ⟨g, hr, eq ▸ hw⟩)

private def projectedGate (n : Nat) (i : Fin (n + 1)) (p q b : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (bypass i p q b)⟩

private def projects (i : Fin (n + 1)) (p q b : Nat) (gs : List Gate) (pq : p < q) (hq : q < gs.length) :
    List Gate :=
  List.ofFn fun j : Fin (gs.length - 2) =>
    projectedGate n i p q b (gs[oldIndex p q j.val]'(oldIndex_valid pq hq j.isLt).1)

private theorem projects_length {b : Nat} (pq : p < q) (hq : q < gs.length) :
    (projects i p q b gs pq hq).length = gs.length - 2 := by
  simp [projects]

private theorem projects_at {b r : Nat} {g : Gate} (pq : p < q) (hq : q < gs.length)
    (hr : gs[r]? = some g) (rp : r ≠ p) (rq : r ≠ q) :
    (projects i p q b gs pq hq)[newIndex p q r]? = some (projectedGate n i p q b g) := by
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp hr
  obtain ⟨newBound, inverse⟩ := newIndex_valid pq hq bound rp rq
  apply List.getElem?_eq_some_iff.mpr
  refine ⟨by rwa [projects_length pq hq], ?_⟩
  simp only [projects, List.getElem_ofFn, inverse, eq]

private theorem projects_clean (L : Least (n + 1) f gs out)
    (shape : Shape n i gs p q first next) {a b : Nat}
    (src : Sources n i p q first next a b) (hq : q < gs.length) :
    CleanL n (projects i p q b gs shape.ordered hq) := by
  intro j g hj
  obtain ⟨hj', _⟩ := List.getElem?_eq_some_iff.mp hj
  rw [projects_length shape.ordered hq] at hj'
  obtain ⟨hr, rp, rq⟩ := oldIndex_valid shape.ordered hq hj'
  let r := oldIndex p q j
  let base := gs[r]'hr
  have hbase : gs[r]? = some base := List.getElem?_eq_some_iff.mpr ⟨hr, rfl⟩
  have carried := projects_at (i := i) (b := b) shape.ordered hq hbase rp rq
  simp only [r, indices_roundtrip shape.ordered] at carried
  rw [hj] at carried
  have eq := Option.some.inj carried
  rw [eq]
  have bind {w : Nat} (hw : w ∈ base.inputs) : bypass i p q b w < n + j := by
    have bound := bypass_lt shape.ordered ((L.hcl r base hbase).lt w hw) rp rq
      (ordinary_no_raw shape hbase rp hw) (ordinary_no_and shape hbase rq hw)
      src.bBound src.bNotRaw src.bNotAnd
    simpa only [r, indices_roundtrip shape.ordered] using bound
  rcases L.hcl r base hbase with ⟨op, u, _, ins⟩ | ⟨op, u, v, _, _, ins⟩
  · exact Or.inl ⟨op, bypass i p q b u, bind (by simp [ins]), by simp [projectedGate, ins]⟩
  · exact Or.inr ⟨op, bypass i p q b u, bypass i p q b v, bind (by simp [ins]),
      bind (by simp [ins]), by simp [projectedGate, ins]⟩

private theorem fixed_raw {w : Nat} (input : w < n + 1) (hi : w ≠ i.val)
    (bit : Bool) (x : Fin n → Bool) :
    (Fin.insertNth (α := fun _ ↦ Bool) i bit x) ⟨w, input⟩ =
      x ⟨rawWire i p q w, rawWire_raw input hi⟩ := by
  by_cases earlier : w < i.val
  · rw [Fin.insertNth_apply_below (show (⟨w, input⟩ : Fin (n + 1)) < i from earlier)]
    simp [rawWire, input, earlier]
    rfl
  · rw [Fin.insertNth_apply_above (show i < (⟨w, input⟩ : Fin (n + 1)) from by
      change i.val < w
      omega)]
    simp [rawWire, input, earlier]
    rfl

private theorem fixed_and (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {a b : Nat} (src : Sources n i p q first next a b) (bit : Bool) (x : Fin n → Bool) :
    vl gs (Fin.insertNth i bit x) (n + 1 + p) =
      (bit && vl gs (Fin.insertNth i bit x) a) := by
  rw [vl_gate gs L.hcl _ p first shape.firstGate, shape.firstAnd]
  rcases src.firstIn with hin | hin
  · simp [hin, GateOp.eval, vl_input, i.isLt]
  · simp [hin, GateOp.eval, vl_input, i.isLt, Bool.and_comm]

private theorem fixed_or (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {a b : Nat} (src : Sources n i p q first next a b) (bit : Bool) (x : Fin n → Bool) :
    vl gs (Fin.insertNth i bit x) (n + 1 + q) =
      ((bit && vl gs (Fin.insertNth i bit x) a) || vl gs (Fin.insertNth i bit x) b) := by
  rw [vl_gate gs L.hcl _ q next shape.nextGate, shape.nextOr]
  rcases src.nextIn with hin | hin <;>
    simp [hin, GateOp.eval, fixed_and L shape src bit x, Bool.or_comm]

private theorem low_values (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {a b : Nat} (src : Sources n i p q first next a b) (qBound : q < gs.length)
    (x : Fin n → Bool) (w : Nat) (bound : w < n + 1 + gs.length)
    (wi : w ≠ i.val) (wp : w ≠ n + 1 + p) :
    vl gs (Fin.insertNth i false x) w =
      vl (projects i p q b gs shape.ordered qBound) x (bypass i p q b w) := by
  have clean := projects_clean L shape src qBound
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases initial : w < n + 1
    · rw [vl_input gs _ w initial]
      have redirect : bypass i p q b w = rawWire i p q w := by simp [bypass, show w ≠ n + 1 + q by omega]
      rw [redirect, vl_input _ x _ (rawWire_raw initial wi)]
      exact fixed_raw initial wi false x
    obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
    by_cases rq : r = q
    · subst r
      have bBefore := src.bBound
      rw [fixed_or L shape src]
      simp only [Bool.false_and, Bool.false_or]
      have bvalue := ih b src.bBound (by omega) src.bNotRaw src.bNotAnd
      rw [bvalue]
      simp [bypass, show b ≠ n + 1 + q by omega]
    have rp : r ≠ p := by omega
    have oldBound : r < gs.length := by omega
    let g := gs[r]'oldBound
    have hg : gs[r]? = some g := List.getElem?_eq_some_iff.mpr ⟨oldBound, rfl⟩
    have redirect : bypass i p q b (n + 1 + r) = n + newIndex p q r := by
      rw [bypass, ite_eq_right (by omega), rawWire_gate]
    rw [vl_gate gs L.hcl _ r g hg, redirect, vl_gate _ clean x _ _ (projects_at shape.ordered qBound hg rp rq)]
    simp only [projectedGate, List.map_map]
    congr 1
    refine List.map_congr_left ?_
    intro u hmem
    have before := (L.hcl r g hg).lt u hmem
    exact ih u before (by omega) (ordinary_no_raw shape hg rp hmem) (ordinary_no_and shape hg rq hmem)

private theorem output_valid (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {a b : Nat} (src : Sources n i p q first next a b)
    (nonconstant : ∃ x y : Fin n → Bool, f (Fin.insertNth i false x) ≠ f (Fin.insertNth i false y)) :
    out < n + 1 + gs.length ∧ out ≠ i.val ∧ out ≠ n + 1 + p := by
  have changes : ¬ ∀ x : Fin n → Bool, vl gs (Fin.insertNth i false x) out = false := by
    intro fixed
    obtain ⟨x, y, neq⟩ := nonconstant
    exact neq (((L.hev _).symm.trans (fixed x)).trans ((L.hev _).symm.trans (fixed y)).symm)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! beyond
    exact changes (fun x ↦ vl_beyond gs _ out beyond)
  · intro equal
    apply changes
    intro x
    rw [equal, vl_input gs _ i i.isLt]
    simp
  · intro equal
    apply changes
    intro x
    rw [equal, fixed_and L shape src]
    rfl

private theorem low_least (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {a b floor : Nat} (src : Sources n i p q first next a b) (hq : q < gs.length)
    (nonconstant : ∃ x y : Fin n → Bool, f (Fin.insertNth i false x) ≠ f (Fin.insertNth i false y))
    (size : gs.length ≤ floor + 2)
    (lower : ∀ s, HasCircuitSize n (fun x ↦ f (Fin.insertNth i false x)) s → floor ≤ s) :
    Least n (fun x ↦ f (Fin.insertNth i false x)) (projects i p q b gs shape.ordered hq)
      (bypass i p q b out) ∧ (projects i p q b gs shape.ordered hq).length = floor := by
  have clean := projects_clean L shape src hq
  obtain ⟨outputBound, notInput, notAnd⟩ := output_valid L shape src nonconstant
  have eval (x : Fin n → Bool) :
      vl (projects i p q b gs shape.ordered hq) x (bypass i p q b out) = f (Fin.insertNth i false x) :=
    (low_values L shape src hq x out outputBound notInput notAnd).symm.trans (L.hev _)
  have atLeast (gs' : List Gate) (o' : Nat) (clean' : CleanL n gs')
      (eval' : ∀ x : Fin n → Bool, vl gs' x o' = f (Fin.insertNth i false x)) : floor ≤ gs'.length := by
    exact lower _ ((funext eval') ▸ has_of_clean n gs' o' clean')
  have ge := atLeast _ _ clean eval
  have eq : (projects i p q b gs shape.ordered hq).length = floor := by
    rw [projects_length shape.ordered hq] at *
    omega
  exact ⟨⟨clean, eval, fun gs' o' clean' eval' ↦ eq.symm ▸ atLeast gs' o' clean' eval'⟩, eq⟩

theorem project_false_least (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {floor : Nat}
    (nonconstant : ∃ x y : Fin n → Bool, f (Fin.insertNth i false x) ≠ f (Fin.insertNth i false y))
    (size : gs.length ≤ floor + 2)
    (lower : ∀ s, HasCircuitSize n (fun x ↦ f (Fin.insertNth i false x)) s → floor ≤ s) :
    ∃ gs' out', Least n (fun x ↦ f (Fin.insertNth i false x)) gs' out' ∧ gs'.length = floor := by
  obtain ⟨x, y, h⟩ := nonconstant
  obtain ⟨a, b, src⟩ := exists_sources L shape ⟨_, _, h⟩
  have qBound := reads_len (w := n + 1 + p) ⟨next, shape.nextGate, shape.nextRead⟩
  exact ⟨_, _, low_least L shape src qBound ⟨x, y, h⟩ size lower⟩

def spliceInput (mark : Bool) (source w : Nat) : Nat :=
  if mark && w == source then 0 else w + 1

def spliceGate (mark : Bool) (source : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (spliceInput mark source)⟩

def spliceGates (gs : List Gate) (source : Nat) (marked : Nat → Bool) : List Gate :=
  gs.mapIdx (fun j ↦ spliceGate (marked j) source)

def spliceEval {n : Nat} (gs : List Gate) (out a b : Nat) (marked : Nat → Bool)
    (markedOutput : Bool) (x : Fin n → Bool) : Bool :=
  let boost := vl gs x a || vl gs x b
  vl (spliceGates gs b marked) (Fin.insertNth 0 boost x) (if markedOutput then 0 else out + 1)

theorem splice_clean {gs : List Gate} (clean : CleanL n gs) (source : Nat) (marked : Nat → Bool) :
    CleanL (n + 1) (spliceGates gs source marked) := by
  intro j g hg
  cases h : gs[j]? with
  | none => simp [spliceGates, h] at hg
  | some base =>
    have eq : spliceGate (marked j) source base = g := by simpa [spliceGates, h] using hg
    rw [← eq]
    have inside {w : Nat} (hw : w < n + j) : spliceInput (marked j) source w < n + 1 + j := by
      unfold spliceInput
      split_ifs <;> omega
    rcases clean j base h with ⟨op, u, hu, ins⟩ | ⟨op, u, v, hu, hv, ins⟩
    · exact Or.inl ⟨op, spliceInput (marked j) source u, inside hu, by simp [spliceGate, ins]⟩
    · exact Or.inr ⟨op, spliceInput (marked j) source u, spliceInput (marked j) source v,
        inside hu, inside hv, by simp [spliceGate, ins]⟩

private theorem least_distinct {gs : List Gate} {out : Nat} {f : (Fin n → Bool) → Bool}
    (L : Least n f gs out) (nonconstant : ∃ x y, f x ≠ f y)
    {j : Nat} {g : Gate} (hg : gs[j]? = some g) : g.inputs.Nodup := by
  rcases L.hcl j g hg with ⟨_, u, _, ins⟩ | ⟨op, u, v, hu, _, ins⟩
  · simp [ins]
  have neq : u ≠ v := by
    intro e
    apply L.no_alias nonconstant j (List.getElem?_eq_some_iff.mp hg).1 u hu
    intro x
    rw [vl_gate gs L.hcl x j g hg]
    rcases op with op | op <;> simp [op, ins, ← e, GateOp.eval]
  simpa [ins] using neq

private theorem nodup_map_separates {α β : Type} {xs : List α} {map : α → β}
    (distinct : (xs.map map).Nodup) {u v : α} (hu : u ∈ xs) (hv : v ∈ xs)
    (eq : map u = map v) : u = v := by
  induction xs with
  | nil => simp at hu
  | cons z zs ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    simp only [List.mem_cons] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · rfl
    · exact (distinct.1 (List.mem_map.mpr ⟨v, hv, eq.symm⟩)).elim
    · exact (distinct.1 (List.mem_map.mpr ⟨u, hu, eq⟩)).elim
    · exact ih distinct.2 hu hv

private def marks (n : Nat) (p q : Nat) (gs : List Gate) (j : Nat) : Bool :=
  ((gs[oldIndex p q j]?).map fun g ↦ g.inputs.contains (n + 1 + q)).getD false

private theorem mark_at {r : Nat} {g : Gate} (shape : Shape n i gs p q first next) (hq : q < gs.length)
    (hg : gs[r]? = some g) (rp : r ≠ p) (rq : r ≠ q) :
    marks n p q gs (newIndex p q r) = g.inputs.contains (n + 1 + q) := by
  have inverse := (newIndex_valid shape.ordered hq (List.getElem?_eq_some_iff.mp hg).1 rp rq).2
  simp [marks, inverse, hg]

private theorem tap_selected {r b w : Nat} {g : Gate}
    (shape : Shape n i gs p q first next) (hq : q < gs.length)
    (hg : gs[r]? = some g) (rp : r ≠ p) (rq : r ≠ q)
    (distinct : (g.inputs.map (bypass i p q b)).Nodup) (hw : w ∈ g.inputs) :
    spliceInput (marks n p q gs (newIndex p q r)) (rawWire i p q b) (bypass i p q b w) =
      if w = n + 1 + q then 0 else bypass i p q b w + 1 := by
  rw [mark_at shape hq hg rp rq]
  by_cases isQ : w = n + 1 + q
  · subst w
    simp [spliceInput, bypass, hw]
  simp only [ite_eq_right isQ]
  by_cases occurs : n + 1 + q ∈ g.inputs
  · have neq : bypass i p q b w ≠ rawWire i p q b := by
      intro e
      apply isQ
      apply nodup_map_separates distinct hw occurs
      simpa [bypass] using e
    simp [spliceInput, occurs, neq]
  · simp [spliceInput, occurs]

private theorem pinned_agree (x : Fin n → Bool) :
    ∀ j : Fin (n + 1), j ≠ i →
      (Fin.insertNth (α := fun _ ↦ Bool) i false x) j = (Fin.insertNth (α := fun _ ↦ Bool) i true x) j := by
  intro j ji
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ji
  simp

private theorem boost_value (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {a b : Nat} (src : Sources n i p q first next a b) (hq : q < gs.length) (x : Fin n → Bool) :
    vl gs (Fin.insertNth i true x) (n + 1 + q) =
      (vl (projects i p q b gs shape.ordered hq) x (rawWire i p q a) ||
        vl (projects i p q b gs shape.ordered hq) x (rawWire i p q b)) := by
  rw [fixed_or L shape src]
  simp only [Bool.true_and]
  have ab := src.aBound
  have bb := src.bBound
  have order := shape.ordered
  have va := path_agreement L shape (pinned_agree (i := i) x) a src.aNotRaw (by omega) (Or.inl (by omega))
  have vb := path_agreement L shape (pinned_agree (i := i) x) b src.bNotRaw src.bNotAnd (Or.inl bb)
  rw [← va, ← vb, low_values L shape src hq x a (by omega) src.aNotRaw (by omega),
    low_values L shape src hq x b (by omega) src.bNotRaw src.bNotAnd]
  simp [bypass, show a ≠ n + 1 + q by omega, show b ≠ n + 1 + q by omega]

private theorem high_values (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {a b : Nat} (src : Sources n i p q first next a b) (hq : q < gs.length)
    (least : Least n (fun x ↦ f (Fin.insertNth i false x)) (projects i p q b gs shape.ordered hq)
      (bypass i p q b out))
    (nonconstant : ∃ x y : Fin n → Bool, f (Fin.insertNth i false x) ≠ f (Fin.insertNth i false y))
    (x : Fin n → Bool) (w : Nat) (bound : w < n + 1 + gs.length)
    (wi : w ≠ i.val) (wp : w ≠ n + 1 + p) :
    let base := projects i p q b gs shape.ordered hq
    let a' := rawWire i p q a
    let b' := rawWire i p q b
    let high := spliceGates base b' (marks n p q gs)
    let boost := vl base x a' || vl base x b'
    vl gs (Fin.insertNth i true x) w =
      vl high (Fin.insertNth 0 boost x) (if w = n + 1 + q then 0 else bypass i p q b w + 1) := by
  intro base a' b' high boost
  have highClean : CleanL (n + 1) high := splice_clean least.hcl _ _
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases initial : w < n + 1
    · have notQ : w ≠ n + 1 + q := by omega
      have redirect : bypass i p q b w = rawWire i p q w := by simp [bypass, notQ]
      have before := rawWire_raw (p := p) (q := q) initial wi
      rw [vl_input gs _ w initial, ite_eq_right notQ, redirect, vl_input high _ _ (by omega),
        fixed_raw (p := p) (q := q) initial wi true x]
      have same : (⟨rawWire i p q w + 1, by omega⟩ : Fin (n + 1)) =
          (⟨rawWire i p q w, before⟩ : Fin n).succ := by
        exact Fin.ext rfl
      rw [same]
      simpa only [Fin.succAbove_zero] using
        (Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) (0 : Fin (n + 1))
          boost x ⟨rawWire i p q w, before⟩).symm
    obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
    by_cases rq : r = q
    · subst r
      rw [ite_eq_left rfl, vl_input high _ 0 (by omega)]
      change vl gs (Fin.insertNth i true x) (n + 1 + q) =
        (Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin (n + 1)) boost x) 0
      rw [Fin.insertNth_apply_same]
      exact boost_value L shape src hq x
    have rp : r ≠ p := by omega
    have oldBound : r < gs.length := by omega
    let g := gs[r]'oldBound
    have hg : gs[r]? = some g := List.getElem?_eq_some_iff.mpr ⟨oldBound, rfl⟩
    have projection : base[newIndex p q r]? = some (projectedGate n i p q b g) :=
      projects_at shape.ordered hq hg rp rq
    have distinct : (g.inputs.map (bypass i p q b)).Nodup :=
      least_distinct least nonconstant projection
    have added : high[newIndex p q r]? =
        some (spliceGate (marks n p q gs (newIndex p q r)) b' (projectedGate n i p q b g)) := by
      change (spliceGates base b' (marks n p q gs))[newIndex p q r]? = _
      simp only [spliceGates, List.getElem?_mapIdx, projection, Option.map_some]
    have redirect : bypass i p q b (n + 1 + r) + 1 = n + 1 + newIndex p q r := by
      rw [bypass, ite_eq_right (by omega), rawWire_gate]
      omega
    rw [vl_gate gs L.hcl _ r g hg, ite_eq_right (by omega), redirect, vl_gate high highClean _ _ _ added]
    simp only [spliceGate, projectedGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    change vl gs (Fin.insertNth i true x) u =
      vl high (Fin.insertNth 0 boost x)
        (spliceInput (marks n p q gs (newIndex p q r)) (rawWire i p q b) (bypass i p q b u))
    rw [tap_selected shape hq hg rp rq distinct hu]
    have before := (L.hcl r g hg).lt u hu
    exact ih u before (by omega) (ordinary_no_raw shape hg rp hu) (ordinary_no_and shape hg rq hu)

private theorem before_splice {w : Nat} (pq : p < q) (before : w < n + 1 + q)
    (wi : w ≠ i.val) (wp : w ≠ n + 1 + p) :
    rawWire i p q w < n + (q - 1) := by
  by_cases input : w < n + 1
  · have := rawWire_raw (p := p) (q := q) input wi
    omega
  obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
  rw [rawWire_gate]
  unfold newIndex
  split_ifs <;> omega

private theorem marks_after (L : Least (n + 1) f gs out) (j : Nat)
    (marked : marks n p q gs j = true) : q - 1 ≤ j := by
  by_contra! early
  cases hg : gs[oldIndex p q j]? with
  | none => simp [marks, hg] at marked
  | some g =>
    have ins : n + 1 + q ∈ g.inputs := by simpa [marks, hg] using marked
    have later := (L.hcl _ g hg).lt _ ins
    unfold oldIndex at later
    split_ifs at later <;> omega

private theorem marks_reads (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {b : Nat} (hq : q < gs.length) (j : Nat) (marked : marks n p q gs j = true) :
    Reads (projects i p q b gs shape.ordered hq) j (rawWire i p q b) := by
  have later := marks_after L j marked
  have pq := shape.ordered
  have old : oldIndex p q j = j + 2 := by
    unfold oldIndex
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  cases hg : gs[oldIndex p q j]? with
  | none => simp [marks, hg] at marked
  | some g =>
    have ins : n + 1 + q ∈ g.inputs := by simpa [marks, hg] using marked
    have atGate := projects_at (i := i) (b := b) pq hq hg (by omega) (by omega)
    rw [indices_roundtrip pq] at atGate
    exact ⟨_, atGate, List.mem_map.mpr ⟨_, ins, by simp [bypass]⟩⟩

theorem least_output_last {gs : List Gate} {out : Nat} {f : (Fin n → Bool) → Bool}
    (L : Least n f gs out) (nonconstant : ∃ x y, f x ≠ f y) (nonempty : 0 < gs.length) :
    out = n + gs.length - 1 := by
  by_contra different
  obtain ⟨later, follows, reader⟩ :=
    L.live nonconstant (gs.length - 1) (by omega) (by omega)
  have valid := reads_len reader
  omega

theorem project_splice (L : Least (n + 1) f gs out) (shape : Shape n i gs p q first next)
    {floor : Nat}
    (nonconstant : ∃ x y : Fin n → Bool, f (Fin.insertNth i false x) ≠ f (Fin.insertNth i false y))
    (size : gs.length ≤ floor + 2)
    (lower : ∀ s, HasCircuitSize n (fun x ↦ f (Fin.insertNth i false x)) s → floor ≤ s) :
    ∃ (C : Circuit) (cut a b : Nat) (marked : Nat → Bool) (markedOutput : Bool),
      Least n (fun x ↦ f (Fin.insertNth i false x)) C.gates C.output ∧ C.gates.length = floor ∧
      cut ≤ C.gates.length ∧ a < n + cut ∧ b < n + cut ∧
      (∀ j, marked j = true → cut ≤ j ∧ Reads C.gates j b) ∧
      (markedOutput = true → C.output = b) ∧
      ∀ x : Fin n → Bool, spliceEval C.gates C.output a b marked markedOutput x = f (Fin.insertNth i true x) := by
  obtain ⟨x, y, h⟩ := nonconstant
  obtain ⟨a, b, src⟩ := exists_sources L shape ⟨_, _, h⟩
  have nc : ∃ x y : Fin n → Bool,
      f (Fin.insertNth i false x) ≠ f (Fin.insertNth i false y) := ⟨x, y, h⟩
  have hq := reads_len (w := n + 1 + p) ⟨next, shape.nextGate, shape.nextRead⟩
  obtain ⟨low, count⟩ := low_least L shape src hq nc size lower
  let C : Circuit := ⟨projects i p q b gs shape.ordered hq, bypass i p q b out⟩
  have nC : C.gates.length = gs.length - 2 := projects_length shape.ordered hq
  have order := shape.ordered
  have aBound := src.aBound
  refine ⟨C, q - 1, rawWire i p q a, rawWire i p q b, marks n p q gs,
    decide (out = n + 1 + q), low, count, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact before_splice order (by omega) src.aNotRaw (by omega)
  · exact before_splice order src.bBound src.bNotRaw src.bNotAnd
  · intro j tap
    exact ⟨marks_after L j tap, marks_reads L shape hq j tap⟩
  · intro marked
    have eq := of_decide_eq_true marked
    simp [C, bypass, eq]
  · intro input
    obtain ⟨large, wi, wp⟩ := output_valid L shape src nc
    have value := high_values L shape src hq low nc input out large wi wp
    rw [L.hev] at value
    by_cases tapped : out = n + 1 + q <;> simpa [C, spliceEval, tapped] using value.symm

end L126597.ReaderPath

namespace L126597.ReaderPath

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport.Readers

private theorem pinnedTable (b : Bool) :
    (fun x : Fin 4 → Bool ↦ Cofactors.f5 (Fin.insertNth (1 : Fin 5) b x)) = Cofactors.f4 b := by
  cases b <;> exact funext (show ∀ x : Fin 4 → Bool, _ from by decide +kernel)

private theorem zeroVaries : ∃ x y : Fin 4 → Bool, Cofactors.f4 false x ≠ Cofactors.f4 false y :=
  ⟨fun _ ↦ false, fun i ↦ (13 : Nat).testBit i.val, by decide +kernel⟩

theorem specialized_splice
    (floorFalse : ∀ s, HasCircuitSize 4 (Cofactors.f4 false) s → 8 ≤ s)
    (floorTrue : ∀ s, HasCircuitSize 4 (Cofactors.f4 true) s → 9 ≤ s)
    (small : HasCircuitSize 5 Cofactors.f5 10) :
    ∃ (C : Circuit) (cut a b : Nat) (marked : Nat → Bool) (markedOutput : Bool),
      Least 4 (Cofactors.f4 false) C.gates C.output ∧ C.gates.length = 8 ∧ C.output = 11 ∧
      cut ≤ 8 ∧ a < 4 + cut ∧ b < 4 + cut ∧
      (∀ j, marked j = true → cut ≤ j ∧ Reads C.gates j b) ∧ (markedOutput = true → C.output = b) ∧
      ∀ x : Fin 4 → Bool, spliceEval C.gates C.output a b marked markedOutput x = Cofactors.f4 true x := by
  obtain ⟨gs, out, p, q, first, next, least, size, shape⟩ := specialized floorFalse floorTrue small
  have pinnedFloor : ∀ s,
      HasCircuitSize 4 (fun x : Fin 4 → Bool ↦ Cofactors.f5 (Fin.insertNth (1 : Fin 5) false x)) s →
        8 ≤ s := by
    rw [pinnedTable false]
    exact floorFalse
  have pinnedVaries : ∃ x y : Fin 4 → Bool,
      Cofactors.f5 (Fin.insertNth (1 : Fin 5) false x) ≠ Cofactors.f5 (Fin.insertNth (1 : Fin 5) false y) := by
    obtain ⟨x, y, differs⟩ := zeroVaries
    refine ⟨x, y, ?_⟩
    rw [congrFun (pinnedTable false) x, congrFun (pinnedTable false) y]
    exact differs
  obtain ⟨C, cut, a, b, marked, markedOutput, low, count, cutBound, aBound, bBound, hmarks, hOutput, run⟩ :=
    project_splice least shape pinnedVaries size pinnedFloor
  rw [pinnedTable false] at low
  have output := least_output_last low zeroVaries (by omega)
  refine ⟨C, cut, a, b, marked, markedOutput, low, count, by omega, by omega,
    aBound, bBound, hmarks, hOutput, fun x ↦ (run x).trans (congrFun (pinnedTable true) x)⟩

end L126597.ReaderPath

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

namespace L126597.ZeroCare

open AigCare

def bits (wire : Nat) : Nat := 1 <<< wire

def maskGate (x y : Nat) : Nat :=
  bits (x &&& y) ||| bits (x ||| y) ||| bits (x &&& (127 ^^^ y)) ||| bits ((127 ^^^ x) &&& y)

def binaryMask : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl (fun acc y ↦ acc ||| maskGate x y) (binaryMask xs)

def wireMask (xs : List Nat) : Nat := xs.foldl (fun acc x ↦ acc ||| bits x) 0

def mayComplete (xs : List Nat) (known computed : Nat) : Bool :=
  let first := known ||| computed
  first.testBit 44 || xs.any fun x ↦ (partnerMasks[x]?.getD 0 &&& first) != 0
where
  partnerMasks : Array Nat := #[
    17592186044416, 52776558133248, 87960930222080, 263882790666240,
    18691697672192, 0, 0, 0,
    17660905521152, 0, 0, 0,
    18764712116224, 0, 0, 0,
    1152939096792891392, 3458817290378674176, 5764695483964456960, 17294086451893370880,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    17592186048512, 0, 0, 0,
    18691697676544, 0, 0, 0,
    17660905525264, 0, 0, 0,
    (((17294086451894353935 : Nat) <<< 64) ||| 17294087624420430111), (((5764695483965112330 : Nat) <<< 64) ||| 5764695483965112330), (((3458817290379460620 : Nat) <<< 64) ||| 3458817290379460620), (((1152939096793415688 : Nat) <<< 64) ||| 1152939096793415688),
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (((263882791649280 : Nat) <<< 64) ||| 263882791649280), (((87960930877440 : Nat) <<< 64) ||| 87960930877440), (((52776558919680 : Nat) <<< 64) ||| 52776558919680), (((17592186568704 : Nat) <<< 64) ||| 17592186568704),
    (((17592186044416 : Nat) <<< 64) ||| 17592186044416), (((52776558133248 : Nat) <<< 64) ||| 52776558133248), (((87960930222080 : Nat) <<< 64) ||| 87960930222080), (((263882790666240 : Nat) <<< 64) ||| 263882790666240),
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (((1152939096792891392 : Nat) <<< 64) ||| 1152939096792891392), (((3458817290378674176 : Nat) <<< 64) ||| 3458817290378674176), (((5764695483964456960 : Nat) <<< 64) ||| 5764695483964456960), (((17294086451893370880 : Nat) <<< 64) ||| 17294086451893370880),
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (((983055 : Nat) <<< 64) ||| 17294086451893370880), (((655370 : Nat) <<< 64) ||| 5764695483964456960), (((786444 : Nat) <<< 64) ||| 3458817290378674176), (((524296 : Nat) <<< 64) ||| 1152939096792891392),
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (((983040 : Nat) <<< 64) ||| 263882790666240), (((655360 : Nat) <<< 64) ||| 87960930222080), (((786432 : Nat) <<< 64) ||| 52776558133248), (((524288 : Nat) <<< 64) ||| 17592186044416)
  ]

def prefixNext (xs : List Nat) : List Nat :=
  let allowed := binaryMask xs
  0 :: ((List.range 128).filter fun x ↦ x != 0 && allowed.testBit x && !(xs.contains x))

def augment (w : Nat) (xs : List Nat) : List Nat := if w = 0 then xs else w :: xs

def rejectLater (xs : List Nat) (computed known : Nat) : Bool :=
  (prefixNext xs).all fun w ↦
    if w = 0 then !(mayComplete xs known computed) else
      let added := xs.foldl (fun acc v ↦ acc ||| maskGate w v) computed
      !(mayComplete (w :: xs) (known ||| bits w) added)

def rejectPrefix : Nat → List Nat → Bool
  | 0, wires => rejectLater wires (binaryMask wires) (wireMask wires)
  | k + 1, wires => (prefixNext wires).all fun w ↦ rejectPrefix k (augment w wires)

end L126597.ZeroCare

namespace L126597.ZeroCare

open AigCare

def base : List Nat := [102, 51, 119, 120]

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

private theorem bounded_reachable {k wires} (reach : Reach base k wires) :
    ∀ x ∈ wires, x < 128 := by
  induction reach with
  | zero => simp [base]
  | @step k state x y z h hx hy hz ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hm
    · exact bounded_op (ih x hx) (ih y hy) hz
    · exact ih w hm

theorem prefix_normalization {k wires} (h : Reach base k wires) :
    ∃ state, Prefix k state ∧ ∀ w ∈ wires, w = 0 ∨ w ∈ state := by
  induction h with
  | zero => exact ⟨base, Prefix.zero, fun _ h ↦ Or.inr h⟩
  | @step k wires x y z h hx hy hz ih =>
    obtain ⟨state, hst, hr⟩ := ih
    by_cases fresh : z ≠ 0 ∧ z ∉ state
    · have xb := bounded_reachable h _ hx
      have yb := bounded_reachable h _ hy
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

theorem checked_at_prefix {k wires} (checked : rejectPrefix 2 base = true)
    (h : Prefix k wires) (small : k ≤ 2) : rejectPrefix (2 - k) wires = true := by
  induction h with
  | zero => exact checked
  | @step k wires w shown hw ih =>
    have previous := ih (by omega)
    have eq : 2 - k = (2 - (k + 1)) + 1 := by omega
    rw [eq, rejectPrefix] at previous
    exact List.all_eq_true.mp previous w hw

theorem chosen_bit {wires : List Nat} {w : Nat} (hw : w ∈ prefixNext wires) (hn : w ≠ 0) :
    (binaryMask wires).testBit w = true := by
  have h := (List.mem_filter.mp ((List.mem_cons.mp hw).resolve_left hn)).2
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem two_reject
    (mate : ∀ x y : Fin 128,
      (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val = (gateOps x.val y.val).contains 44)
    {wires : List Nat} {known : Nat} {w v : Nat} (bounded : ∀ x ∈ wires, x < 128)
    (covered : ∀ x ∈ wires, known.testBit x = true)
    (rejected : mayComplete wires known (binaryMask wires) = false)
    (hw : w ∈ prefixNext wires) (hv : v ∈ prefixNext (augment w wires)) :
    44 ∉ augment v (augment w wires) := by
  intro hit
  have found (bit : (known ||| binaryMask wires).testBit 44 = true) : False := by
    simp [mayComplete, bit] at rejected
  have absent : 44 ∉ wires := fun h ↦ found (by simp [covered 44 h])
  have unavailable : (binaryMask wires).testBit 44 = false := by
    cases h : (binaryMask wires).testBit 44
    · rfl
    · exact (found (by simp [h])).elim
  have prev : 44 ∉ augment w wires := by
    by_cases n : w = 0
    · simpa [augment, n] using absent
    rw [augment, ite_eq_right n, List.mem_cons]
    rintro (equal | h)
    · subst w
      exact found (by simp [chosen_bit hw (by decide : 44 ≠ 0)])
    · exact absent h
  have vtarget : v = 44 := by
    by_cases n : v = 0
    · exact (prev (by simpa [augment, n] using hit)).elim
    rw [augment, ite_eq_right n, List.mem_cons] at hit
    exact (hit.resolve_right prev).symm
  subst v
  have final_bit := chosen_bit hv (by decide : 44 ≠ 0)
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

theorem at_three (checked : rejectPrefix 2 base = true) {state w}
    (firstTwo : Prefix 2 state) (step : w ∈ prefixNext state) :
    ∃ known, (∀ a ∈ augment w state, known.testBit a = true) ∧
      mayComplete (augment w state) known (binaryMask (augment w state)) = false := by
  have audited : rejectLater state (binaryMask state) (wireMask state) = true :=
    checked_at_prefix checked firstTwo (by decide)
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
    (checked : rejectPrefix 2 base = true)
    (mate : ∀ x y : Fin 128,
      (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val = (gateOps x.val y.val).contains 44)
    {k wires} (size : k ≤ 5) (build : Reach base k wires) : 44 ∉ wires := by
  intro h
  obtain ⟨last, lastBuild, transfer⟩ := prefix_normalization build
  have padded := prefix_pad lastBuild (5 - k)
  rw [show k + (5 - k) = 5 by omega] at padded
  have hmem := (transfer 44 h).resolve_left (by decide)
  obtain ⟨s4, v, p4, hv, rfl⟩ := take_prefix padded
  obtain ⟨s3, w, p3, hw, rfl⟩ := take_prefix p4
  obtain ⟨s2, u, p2, hu, rfl⟩ := take_prefix p3
  obtain ⟨known, covered, rejected⟩ := at_three checked p2 hu
  exact two_reject mate (prefix_has_bound (Prefix.step p2 hu)) covered rejected hw hv hmem

end L126597.ZeroCare

namespace L126597.ZeroCare

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_0 :
    {_u : Unit // rejectPrefix 1 (augment 0 base) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_3 :
    {_u : Unit // rejectPrefix 1 (augment 3 base) = true} :=
  ⟨reject_0.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_6 :
    {_u : Unit // rejectPrefix 1 (augment 6 base) = true} :=
  ⟨reject_3.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_7 :
    {_u : Unit // rejectPrefix 1 (augment 7 base) = true} :=
  ⟨reject_6.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_8 :
    {_u : Unit // rejectPrefix 1 (augment 8 base) = true} :=
  ⟨reject_7.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_17 :
    {_u : Unit // rejectPrefix 1 (augment 17 base) = true} :=
  ⟨reject_8.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_24 :
    {_u : Unit // rejectPrefix 1 (augment 24 base) = true} :=
  ⟨reject_17.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_34 :
    {_u : Unit // rejectPrefix 1 (augment 34 base) = true} :=
  ⟨reject_24.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_48 :
    {_u : Unit // rejectPrefix 1 (augment 48 base) = true} :=
  ⟨reject_34.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_68 :
    {_u : Unit // rejectPrefix 1 (augment 68 base) = true} :=
  ⟨reject_48.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_72 :
    {_u : Unit // rejectPrefix 1 (augment 72 base) = true} :=
  ⟨reject_68.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_96 :
    {_u : Unit // rejectPrefix 1 (augment 96 base) = true} :=
  ⟨reject_72.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_112 :
    {_u : Unit // rejectPrefix 1 (augment 112 base) = true} :=
  ⟨reject_96.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_123 :
    {_u : Unit // rejectPrefix 1 (augment 123 base) = true} :=
  ⟨reject_112.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_126 :
    {_u : Unit // rejectPrefix 1 (augment 126 base) = true} :=
  ⟨reject_123.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def reject_127 :
    {_u : Unit // rejectPrefix 1 (augment 127 base) = true} :=
  ⟨reject_126.1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem first_choices : prefixNext base = [0, 3, 6, 7, 8, 17, 24, 34, 48, 68, 72, 96, 112, 123, 126, 127] := by
  decide +kernel

theorem checked : rejectPrefix 2 base = true := by
  change (prefixNext base).all (fun w ↦ rejectPrefix 1 (augment w base)) = true
  rw [first_choices]
  simp only [List.all_cons, List.all_nil,
    reject_0.2, reject_3.2, reject_6.2, reject_7.2, reject_8.2, reject_17.2,
    reject_24.2, reject_34.2, reject_48.2, reject_68.2, reject_72.2, reject_96.2,
    reject_112.2, reject_123.2, reject_126.2, reject_127.2, Bool.and_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mates_checked : ∀ x y : Fin 128,
    (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val =
      (AigCare.gateOps x.val y.val).contains 44 := by
  decide +kernel

theorem excluded {k state} (bound : k ≤ 5)
    (reach : AigCare.Reach [102, 51, 119, 120] k state) : 44 ∉ state :=
  exclude_if_verified checked mates_checked bound reach

end L126597.ZeroCare

namespace L126597.Leaf8
open PEqualNP.MetaComplexity

theorem lower (s : Nat) (h : HasCircuitSize 4 table s) : 8 ≤ s :=
  lower_of_exclusion L126597.ZeroCare.excluded s h

end L126597.Leaf8

namespace L126597.PrefixCare

open AigCare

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
    35184372088832, 52776558133248, 175921860444160, 0, 37383395344384, 56075093016576,
    0, 0, 35321811042304, 52982716563456, 0, 0,
    37529424232448, 56294136348672, 0, 0, 2305878193585782784, 0,
    11529390967928913920, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 35184372097024, 52776558145536, 0, 0,
    37383395353088, 56075093029632, 0, 0, 35321811050528, 52982716575792,
    0, 0, 37529424241186, (((11529390967929241605 : Nat) <<< 64) ||| 11529412077693514551), 0, (((2305878193586044932 : Nat) <<< 64) ||| 2305878193586044932),
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, (((175921860771840 : Nat) <<< 64) ||| 175921860771840), 0, (((35184372350976 : Nat) <<< 64) ||| 35184372350976), (((35184372088832 : Nat) <<< 64) ||| 35184372088832), 0,
    (((175921860444160 : Nat) <<< 64) ||| 175921860444160), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, (((2305878193585782784 : Nat) <<< 64) ||| 2305878193585782784), 0, (((11529390967928913920 : Nat) <<< 64) ||| 11529390967928913920), 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, (((327685 : Nat) <<< 64) ||| 11529390967928913920), 0, (((262148 : Nat) <<< 64) ||| 2305878193585782784), 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, (((327680 : Nat) <<< 64) ||| 175921860444160),
    0, (((262144 : Nat) <<< 64) ||| 35184372088832)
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

end L126597.PrefixCare

namespace L126597.PrefixCare

def mateMask (wire : Nat) : Nat := (mayComplete.partnerMasks[wire]?).getD 0

def mateUnion : List Nat → Nat
  | [] => 0
  | x :: tail => mateMask x ||| mateUnion tail

def knownMask : List Nat → Nat
  | [] => 0
  | x :: tail => bits x ||| knownMask tail

def freshChoices (wires : List Nat) (computed : Nat) : List Nat :=
  0 :: (List.range 128).filter fun w => w != 0 && computed.testBit w && !(wires.contains w)

def addPairs (wires : List Nat) (wire computed : Nat) : Nat :=
  wires.foldl (fun acc other => acc ||| maskGate wire other) computed

def combines (known computed mates : Nat) : Bool :=
  let first := known ||| computed
  first.testBit 45 || mates &&& first != 0

def rejectFast : Nat → List Nat → Nat → Nat → Nat → Bool
  | 0, wires, computed, known, mates =>
    (freshChoices wires computed).all fun w =>
      if w = 0 then !(combines known computed mates) else
      !(combines (known ||| bits w) (addPairs wires w computed) (mates ||| mateMask w))
  | k + 1, wires, computed, known, mates =>
    (freshChoices wires computed).all fun w =>
      if w = 0 then rejectFast k wires computed known mates else
      rejectFast k (w :: wires) (addPairs wires w computed) (known ||| bits w) (mates ||| mateMask w)

def startFast (depth : Nat) (wires : List Nat) : Bool :=
  rejectFast depth wires (binaryMask wires) (knownMask wires) (mateUnion wires)

end L126597.PrefixCare

namespace L126597.PrefixCare

private theorem knownMask_fold (wires : List Nat) (start : Nat) :
    wires.foldl (fun acc wire => acc ||| bits wire) start = (start ||| knownMask wires) := by
  induction wires generalizing start with
  | nil => simp [knownMask]
  | cons x rest ih => simp [ih, knownMask, Nat.lor_assoc]

private theorem knownMask_eq (wires : List Nat) : knownMask wires = wireMask wires := by
  simp [wireMask, knownMask_fold]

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
    simp only [startFast, rejectFast, rejectPrefix, rejectLater]
    change (prefixNext wires).all _ = (prefixNext wires).all _
    apply List.all_congr rfl
    intro w
    by_cases empty : w = 0
    · simp [empty, combines_eq, knownMask_eq]
    · have eq : mateUnion wires ||| mateMask w = mateUnion (w :: wires) := by
        simp [mateUnion, Nat.lor_comm]
      simp only [empty, ite_false, eq, combines_eq, knownMask_eq, addPairs]
  | succ k ih =>
    simp only [startFast, rejectFast, rejectPrefix]
    change (prefixNext wires).all _ = (prefixNext wires).all _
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

end L126597.PrefixCare

namespace L126597.PrefixCare

open AigCare

def base : List Nat := [103, 68, 118, 120]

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

theorem prefix_normalization {k wires} (h : Reach careInputs k wires) :
    ∃ state, Prefix k state ∧ ∀ w ∈ wires, w = 0 ∨ w ∈ state := by
  induction h with
  | zero => exact ⟨base, Prefix.zero, fun _ h ↦ Or.inr h⟩
  | @step k wires x y z h hx hy hz ih =>
    obtain ⟨state, hst, hr⟩ := ih
    by_cases fresh : z ≠ 0 ∧ z ∉ state
    · have xb := bounded_state h _ hx
      have yb := bounded_state h _ hy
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
    {k wires} (size : k ≤ 6) (build : Reach careInputs k wires) : 45 ∉ wires := by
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

end L126597.PrefixCare

namespace L126597.PrefixCare

theorem flush_pairs (extra : List Nat) (wire start : Nat) :
    addPairs extra wire start = start ||| addPairs extra wire 0 := by
  unfold addPairs
  induction extra generalizing start with
  | nil => simp
  | cons head rest ih =>
    simp only [List.foldl_cons]
    rw [ih (start ||| maskGate wire head), ih (0 ||| maskGate wire head)]
    simp [Nat.lor_assoc]

end L126597.PrefixCare

namespace L126597.PrefixCare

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

private theorem fresh_perm {a b : List Nat} (p : a.Perm b) (possible : Nat) :
    freshChoices a possible = freshChoices b possible := by
  unfold freshChoices
  congr 1
  apply List.filter_congr
  intro w _
  have present : a.contains w = b.contains w := by
    apply Bool.eq_iff_iff.mpr
    simpa using (p.mem_iff : w ∈ a ↔ w ∈ b)
  rw [present]

private theorem fast_perm {a b : List Nat} (p : a.Perm b) (depth possible known mates : Nat) :
    rejectFast depth a possible known mates = rejectFast depth b possible known mates := by
  induction depth generalizing a b possible known mates with
  | zero =>
    simp only [rejectFast, fresh_perm p possible]
    apply List.all_congr rfl
    intro w
    rw [pairs_perm p]
  | succ depth ih =>
    simp only [rejectFast, fresh_perm p possible]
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

end L126597.PrefixCare

namespace L126597.PrefixCare

private def prefixAfterPair (first second : Nat) : Bool :=
  rejectPrefix 1 (augment second (augment first base))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_0 : prefixAfterPair 0 0 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_1 : prefixAfterPair 0 1 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_4 : prefixAfterPair 0 4 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_6 : prefixAfterPair 0 6 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_7 : prefixAfterPair 0 7 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_8 : prefixAfterPair 0 8 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_16 : prefixAfterPair 0 16 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_24 : prefixAfterPair 0 24 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_35 : prefixAfterPair 0 35 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_50 : prefixAfterPair 0 50 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_56 : prefixAfterPair 0 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_64 : prefixAfterPair 0 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_96 : prefixAfterPair 0 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_102 : prefixAfterPair 0 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_112 : prefixAfterPair 0 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_119 : prefixAfterPair 0 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_124 : prefixAfterPair 0 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_126 : prefixAfterPair 0 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_0_127 : prefixAfterPair 0 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_0 :
    prefixNext (augment 0 base) = [0, 1, 4, 6, 7, 8, 16, 24, 35, 50, 56, 64, 96, 102, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_0 : rejectPrefix 2 (augment 0 base) = true := by
  change (prefixNext (augment 0 base)).all
    (fun w ↦ prefixAfterPair 0 w) = true
  rw [pref_0]
  simp only [List.all_cons, List.all_nil,
    c_0_0, c_0_1, c_0_4, c_0_6, c_0_7, c_0_8,
    c_0_16, c_0_24, c_0_35, c_0_50, c_0_56, c_0_64,
    c_0_96, c_0_102, c_0_112, c_0_119, c_0_124, c_0_126,
    c_0_127, Bool.and_self]

theorem c_1_0 : prefixAfterPair 1 0 = true :=
  (swapped_prefix 1 0).trans c_0_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_4 : prefixAfterPair 1 4 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_6 : prefixAfterPair 1 6 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_7 : prefixAfterPair 1 7 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_8 : prefixAfterPair 1 8 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_16 : prefixAfterPair 1 16 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_24 : prefixAfterPair 1 24 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_35 : prefixAfterPair 1 35 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_50 : prefixAfterPair 1 50 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_56 : prefixAfterPair 1 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_64 : prefixAfterPair 1 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_69 : prefixAfterPair 1 69 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_96 : prefixAfterPair 1 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_102 : prefixAfterPair 1 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_112 : prefixAfterPair 1 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_119 : prefixAfterPair 1 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_121 : prefixAfterPair 1 121 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_124 : prefixAfterPair 1 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_126 : prefixAfterPair 1 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_1_127 : prefixAfterPair 1 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_1 :
    prefixNext (augment 1 base) = [0, 4, 6, 7, 8, 16, 24, 35, 50, 56, 64, 69, 96, 102, 112, 119, 121, 124, 126, 127] := by
  decide +kernel

theorem all_1 : rejectPrefix 2 (augment 1 base) = true := by
  change (prefixNext (augment 1 base)).all
    (fun w ↦ prefixAfterPair 1 w) = true
  rw [pref_1]
  simp only [List.all_cons, List.all_nil,
    c_1_0, c_1_4, c_1_6, c_1_7, c_1_8, c_1_16,
    c_1_24, c_1_35, c_1_50, c_1_56, c_1_64, c_1_69,
    c_1_96, c_1_102, c_1_112, c_1_119, c_1_121, c_1_124,
    c_1_126, c_1_127, Bool.and_self]

theorem c_4_0 : prefixAfterPair 4 0 = true :=
  (swapped_prefix 4 0).trans c_0_4

theorem c_4_1 : prefixAfterPair 4 1 = true :=
  (swapped_prefix 4 1).trans c_1_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_6 : prefixAfterPair 4 6 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_7 : prefixAfterPair 4 7 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_8 : prefixAfterPair 4 8 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_16 : prefixAfterPair 4 16 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_24 : prefixAfterPair 4 24 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_35 : prefixAfterPair 4 35 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_50 : prefixAfterPair 4 50 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_56 : prefixAfterPair 4 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_64 : prefixAfterPair 4 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_96 : prefixAfterPair 4 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_99 : prefixAfterPair 4 99 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_102 : prefixAfterPair 4 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_112 : prefixAfterPair 4 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_114 : prefixAfterPair 4 114 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_119 : prefixAfterPair 4 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_124 : prefixAfterPair 4 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_126 : prefixAfterPair 4 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_4_127 : prefixAfterPair 4 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_4 :
    prefixNext (augment 4 base) = [0, 1, 6, 7, 8, 16, 24, 35, 50, 56, 64, 96, 99, 102, 112, 114, 119, 124, 126, 127] := by
  decide +kernel

theorem all_4 : rejectPrefix 2 (augment 4 base) = true := by
  change (prefixNext (augment 4 base)).all
    (fun w ↦ prefixAfterPair 4 w) = true
  rw [pref_4]
  simp only [List.all_cons, List.all_nil,
    c_4_0, c_4_1, c_4_6, c_4_7, c_4_8, c_4_16,
    c_4_24, c_4_35, c_4_50, c_4_56, c_4_64, c_4_96,
    c_4_99, c_4_102, c_4_112, c_4_114, c_4_119, c_4_124,
    c_4_126, c_4_127, Bool.and_self]

theorem c_6_0 : prefixAfterPair 6 0 = true :=
  (swapped_prefix 6 0).trans c_0_6

theorem c_6_1 : prefixAfterPair 6 1 = true :=
  (swapped_prefix 6 1).trans c_1_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_2 : prefixAfterPair 6 2 = true :=
  verifyFast (by decide +kernel)

theorem c_6_4 : prefixAfterPair 6 4 = true :=
  (swapped_prefix 6 4).trans c_4_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_7 : prefixAfterPair 6 7 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_8 : prefixAfterPair 6 8 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_16 : prefixAfterPair 6 16 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_24 : prefixAfterPair 6 24 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_35 : prefixAfterPair 6 35 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_50 : prefixAfterPair 6 50 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_56 : prefixAfterPair 6 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_64 : prefixAfterPair 6 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_70 : prefixAfterPair 6 70 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_96 : prefixAfterPair 6 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_97 : prefixAfterPair 6 97 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_102 : prefixAfterPair 6 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_112 : prefixAfterPair 6 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_119 : prefixAfterPair 6 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_124 : prefixAfterPair 6 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_126 : prefixAfterPair 6 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_6_127 : prefixAfterPair 6 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_6 :
    prefixNext (augment 6 base) = [0, 1, 2, 4, 7, 8, 16, 24, 35, 50, 56, 64, 70, 96, 97, 102, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_6 : rejectPrefix 2 (augment 6 base) = true := by
  change (prefixNext (augment 6 base)).all
    (fun w ↦ prefixAfterPair 6 w) = true
  rw [pref_6]
  simp only [List.all_cons, List.all_nil,
    c_6_0, c_6_1, c_6_2, c_6_4, c_6_7, c_6_8,
    c_6_16, c_6_24, c_6_35, c_6_50, c_6_56, c_6_64,
    c_6_70, c_6_96, c_6_97, c_6_102, c_6_112, c_6_119,
    c_6_124, c_6_126, c_6_127, Bool.and_self]

theorem c_7_0 : prefixAfterPair 7 0 = true :=
  (swapped_prefix 7 0).trans c_0_7

theorem c_7_1 : prefixAfterPair 7 1 = true :=
  (swapped_prefix 7 1).trans c_1_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_3 : prefixAfterPair 7 3 = true :=
  verifyFast (by decide +kernel)

theorem c_7_4 : prefixAfterPair 7 4 = true :=
  (swapped_prefix 7 4).trans c_4_7

theorem c_7_6 : prefixAfterPair 7 6 = true :=
  (swapped_prefix 7 6).trans c_6_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_8 : prefixAfterPair 7 8 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_16 : prefixAfterPair 7 16 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_24 : prefixAfterPair 7 24 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_35 : prefixAfterPair 7 35 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_50 : prefixAfterPair 7 50 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_56 : prefixAfterPair 7 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_64 : prefixAfterPair 7 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_71 : prefixAfterPair 7 71 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_96 : prefixAfterPair 7 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_102 : prefixAfterPair 7 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_112 : prefixAfterPair 7 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_119 : prefixAfterPair 7 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_124 : prefixAfterPair 7 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_126 : prefixAfterPair 7 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_7_127 : prefixAfterPair 7 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_7 :
    prefixNext (augment 7 base) = [0, 1, 3, 4, 6, 8, 16, 24, 35, 50, 56, 64, 71, 96, 102, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_7 : rejectPrefix 2 (augment 7 base) = true := by
  change (prefixNext (augment 7 base)).all
    (fun w ↦ prefixAfterPair 7 w) = true
  rw [pref_7]
  simp only [List.all_cons, List.all_nil,
    c_7_0, c_7_1, c_7_3, c_7_4, c_7_6, c_7_8,
    c_7_16, c_7_24, c_7_35, c_7_50, c_7_56, c_7_64,
    c_7_71, c_7_96, c_7_102, c_7_112, c_7_119, c_7_124,
    c_7_126, c_7_127, Bool.and_self]

theorem c_8_0 : prefixAfterPair 8 0 = true :=
  (swapped_prefix 8 0).trans c_0_8

theorem c_8_1 : prefixAfterPair 8 1 = true :=
  (swapped_prefix 8 1).trans c_1_8

theorem c_8_4 : prefixAfterPair 8 4 = true :=
  (swapped_prefix 8 4).trans c_4_8

theorem c_8_6 : prefixAfterPair 8 6 = true :=
  (swapped_prefix 8 6).trans c_6_8

theorem c_8_7 : prefixAfterPair 8 7 = true :=
  (swapped_prefix 8 7).trans c_7_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_16 : prefixAfterPair 8 16 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_24 : prefixAfterPair 8 24 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_35 : prefixAfterPair 8 35 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_50 : prefixAfterPair 8 50 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_56 : prefixAfterPair 8 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_64 : prefixAfterPair 8 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_76 : prefixAfterPair 8 76 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_96 : prefixAfterPair 8 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_102 : prefixAfterPair 8 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_111 : prefixAfterPair 8 111 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_112 : prefixAfterPair 8 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_119 : prefixAfterPair 8 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_124 : prefixAfterPair 8 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_126 : prefixAfterPair 8 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_8_127 : prefixAfterPair 8 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_8 :
    prefixNext (augment 8 base) = [0, 1, 4, 6, 7, 16, 24, 35, 50, 56, 64, 76, 96, 102, 111, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_8 : rejectPrefix 2 (augment 8 base) = true := by
  change (prefixNext (augment 8 base)).all
    (fun w ↦ prefixAfterPair 8 w) = true
  rw [pref_8]
  simp only [List.all_cons, List.all_nil,
    c_8_0, c_8_1, c_8_4, c_8_6, c_8_7, c_8_16,
    c_8_24, c_8_35, c_8_50, c_8_56, c_8_64, c_8_76,
    c_8_96, c_8_102, c_8_111, c_8_112, c_8_119, c_8_124,
    c_8_126, c_8_127, Bool.and_self]

theorem c_16_0 : prefixAfterPair 16 0 = true :=
  (swapped_prefix 16 0).trans c_0_16

theorem c_16_1 : prefixAfterPair 16 1 = true :=
  (swapped_prefix 16 1).trans c_1_16

theorem c_16_4 : prefixAfterPair 16 4 = true :=
  (swapped_prefix 16 4).trans c_4_16

theorem c_16_6 : prefixAfterPair 16 6 = true :=
  (swapped_prefix 16 6).trans c_6_16

theorem c_16_7 : prefixAfterPair 16 7 = true :=
  (swapped_prefix 16 7).trans c_7_16

theorem c_16_8 : prefixAfterPair 16 8 = true :=
  (swapped_prefix 16 8).trans c_8_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_24 : prefixAfterPair 16 24 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_35 : prefixAfterPair 16 35 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_50 : prefixAfterPair 16 50 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_56 : prefixAfterPair 16 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_64 : prefixAfterPair 16 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_84 : prefixAfterPair 16 84 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_96 : prefixAfterPair 16 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_102 : prefixAfterPair 16 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_104 : prefixAfterPair 16 104 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_112 : prefixAfterPair 16 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_119 : prefixAfterPair 16 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_124 : prefixAfterPair 16 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_126 : prefixAfterPair 16 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_16_127 : prefixAfterPair 16 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_16 :
    prefixNext (augment 16 base) = [0, 1, 4, 6, 7, 8, 24, 35, 50, 56, 64, 84, 96, 102, 104, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_16 : rejectPrefix 2 (augment 16 base) = true := by
  change (prefixNext (augment 16 base)).all
    (fun w ↦ prefixAfterPair 16 w) = true
  rw [pref_16]
  simp only [List.all_cons, List.all_nil,
    c_16_0, c_16_1, c_16_4, c_16_6, c_16_7, c_16_8,
    c_16_24, c_16_35, c_16_50, c_16_56, c_16_64, c_16_84,
    c_16_96, c_16_102, c_16_104, c_16_112, c_16_119, c_16_124,
    c_16_126, c_16_127, Bool.and_self]

theorem c_24_0 : prefixAfterPair 24 0 = true :=
  (swapped_prefix 24 0).trans c_0_24

theorem c_24_1 : prefixAfterPair 24 1 = true :=
  (swapped_prefix 24 1).trans c_1_24

theorem c_24_4 : prefixAfterPair 24 4 = true :=
  (swapped_prefix 24 4).trans c_4_24

theorem c_24_6 : prefixAfterPair 24 6 = true :=
  (swapped_prefix 24 6).trans c_6_24

theorem c_24_7 : prefixAfterPair 24 7 = true :=
  (swapped_prefix 24 7).trans c_7_24

theorem c_24_8 : prefixAfterPair 24 8 = true :=
  (swapped_prefix 24 8).trans c_8_24

theorem c_24_16 : prefixAfterPair 24 16 = true :=
  (swapped_prefix 24 16).trans c_16_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_35 : prefixAfterPair 24 35 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_50 : prefixAfterPair 24 50 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_56 : prefixAfterPair 24 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_64 : prefixAfterPair 24 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_92 : prefixAfterPair 24 92 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_96 : prefixAfterPair 24 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_102 : prefixAfterPair 24 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_112 : prefixAfterPair 24 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_119 : prefixAfterPair 24 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_124 : prefixAfterPair 24 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_126 : prefixAfterPair 24 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_24_127 : prefixAfterPair 24 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_24 :
    prefixNext (augment 24 base) = [0, 1, 4, 6, 7, 8, 16, 35, 50, 56, 64, 92, 96, 102, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_24 : rejectPrefix 2 (augment 24 base) = true := by
  change (prefixNext (augment 24 base)).all
    (fun w ↦ prefixAfterPair 24 w) = true
  rw [pref_24]
  simp only [List.all_cons, List.all_nil,
    c_24_0, c_24_1, c_24_4, c_24_6, c_24_7, c_24_8,
    c_24_16, c_24_35, c_24_50, c_24_56, c_24_64, c_24_92,
    c_24_96, c_24_102, c_24_112, c_24_119, c_24_124, c_24_126,
    c_24_127, Bool.and_self]

theorem c_35_0 : prefixAfterPair 35 0 = true :=
  (swapped_prefix 35 0).trans c_0_35

theorem c_35_1 : prefixAfterPair 35 1 = true :=
  (swapped_prefix 35 1).trans c_1_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_3 : prefixAfterPair 35 3 = true :=
  verifyFast (by decide +kernel)

theorem c_35_4 : prefixAfterPair 35 4 = true :=
  (swapped_prefix 35 4).trans c_4_35

theorem c_35_6 : prefixAfterPair 35 6 = true :=
  (swapped_prefix 35 6).trans c_6_35

theorem c_35_7 : prefixAfterPair 35 7 = true :=
  (swapped_prefix 35 7).trans c_7_35

theorem c_35_8 : prefixAfterPair 35 8 = true :=
  (swapped_prefix 35 8).trans c_8_35

theorem c_35_16 : prefixAfterPair 35 16 = true :=
  (swapped_prefix 35 16).trans c_16_35

theorem c_35_24 : prefixAfterPair 35 24 = true :=
  (swapped_prefix 35 24).trans c_24_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_32 : prefixAfterPair 35 32 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_34 : prefixAfterPair 35 34 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_50 : prefixAfterPair 35 50 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_56 : prefixAfterPair 35 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_64 : prefixAfterPair 35 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_84 : prefixAfterPair 35 84 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_88 : prefixAfterPair 35 88 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_96 : prefixAfterPair 35 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_102 : prefixAfterPair 35 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_112 : prefixAfterPair 35 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_119 : prefixAfterPair 35 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_123 : prefixAfterPair 35 123 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_124 : prefixAfterPair 35 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_126 : prefixAfterPair 35 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_35_127 : prefixAfterPair 35 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_35 :
    prefixNext (augment 35 base) = [0, 1, 3, 4, 6, 7, 8, 16, 24, 32, 34, 50, 56, 64, 84, 88, 96, 102, 112, 119, 123, 124, 126, 127] := by
  decide +kernel

theorem all_35 : rejectPrefix 2 (augment 35 base) = true := by
  change (prefixNext (augment 35 base)).all
    (fun w ↦ prefixAfterPair 35 w) = true
  rw [pref_35]
  simp only [List.all_cons, List.all_nil,
    c_35_0, c_35_1, c_35_3, c_35_4, c_35_6, c_35_7,
    c_35_8, c_35_16, c_35_24, c_35_32, c_35_34, c_35_50,
    c_35_56, c_35_64, c_35_84, c_35_88, c_35_96, c_35_102,
    c_35_112, c_35_119, c_35_123, c_35_124, c_35_126, c_35_127, Bool.and_self]

theorem c_50_0 : prefixAfterPair 50 0 = true :=
  (swapped_prefix 50 0).trans c_0_50

theorem c_50_1 : prefixAfterPair 50 1 = true :=
  (swapped_prefix 50 1).trans c_1_50

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_2 : prefixAfterPair 50 2 = true :=
  verifyFast (by decide +kernel)

theorem c_50_4 : prefixAfterPair 50 4 = true :=
  (swapped_prefix 50 4).trans c_4_50

theorem c_50_6 : prefixAfterPair 50 6 = true :=
  (swapped_prefix 50 6).trans c_6_50

theorem c_50_7 : prefixAfterPair 50 7 = true :=
  (swapped_prefix 50 7).trans c_7_50

theorem c_50_8 : prefixAfterPair 50 8 = true :=
  (swapped_prefix 50 8).trans c_8_50

theorem c_50_16 : prefixAfterPair 50 16 = true :=
  (swapped_prefix 50 16).trans c_16_50

theorem c_50_24 : prefixAfterPair 50 24 = true :=
  (swapped_prefix 50 24).trans c_24_50

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_34 : prefixAfterPair 50 34 = true :=
  verifyFast (by decide +kernel)

theorem c_50_35 : prefixAfterPair 50 35 = true :=
  (swapped_prefix 50 35).trans c_35_50

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_48 : prefixAfterPair 50 48 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_56 : prefixAfterPair 50 56 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_64 : prefixAfterPair 50 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_69 : prefixAfterPair 50 69 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_72 : prefixAfterPair 50 72 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_96 : prefixAfterPair 50 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_102 : prefixAfterPair 50 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_112 : prefixAfterPair 50 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_119 : prefixAfterPair 50 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_122 : prefixAfterPair 50 122 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_124 : prefixAfterPair 50 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_126 : prefixAfterPair 50 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_50_127 : prefixAfterPair 50 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_50 :
    prefixNext (augment 50 base) = [0, 1, 2, 4, 6, 7, 8, 16, 24, 34, 35, 48, 56, 64, 69, 72, 96, 102, 112, 119, 122, 124, 126, 127] := by
  decide +kernel

theorem all_50 : rejectPrefix 2 (augment 50 base) = true := by
  change (prefixNext (augment 50 base)).all
    (fun w ↦ prefixAfterPair 50 w) = true
  rw [pref_50]
  simp only [List.all_cons, List.all_nil,
    c_50_0, c_50_1, c_50_2, c_50_4, c_50_6, c_50_7,
    c_50_8, c_50_16, c_50_24, c_50_34, c_50_35, c_50_48,
    c_50_56, c_50_64, c_50_69, c_50_72, c_50_96, c_50_102,
    c_50_112, c_50_119, c_50_122, c_50_124, c_50_126, c_50_127, Bool.and_self]

theorem c_56_0 : prefixAfterPair 56 0 = true :=
  (swapped_prefix 56 0).trans c_0_56

theorem c_56_1 : prefixAfterPair 56 1 = true :=
  (swapped_prefix 56 1).trans c_1_56

theorem c_56_4 : prefixAfterPair 56 4 = true :=
  (swapped_prefix 56 4).trans c_4_56

theorem c_56_6 : prefixAfterPair 56 6 = true :=
  (swapped_prefix 56 6).trans c_6_56

theorem c_56_7 : prefixAfterPair 56 7 = true :=
  (swapped_prefix 56 7).trans c_7_56

theorem c_56_8 : prefixAfterPair 56 8 = true :=
  (swapped_prefix 56 8).trans c_8_56

theorem c_56_16 : prefixAfterPair 56 16 = true :=
  (swapped_prefix 56 16).trans c_16_56

theorem c_56_24 : prefixAfterPair 56 24 = true :=
  (swapped_prefix 56 24).trans c_24_56

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_32 : prefixAfterPair 56 32 = true :=
  verifyFast (by decide +kernel)

theorem c_56_35 : prefixAfterPair 56 35 = true :=
  (swapped_prefix 56 35).trans c_35_56

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_48 : prefixAfterPair 56 48 = true :=
  verifyFast (by decide +kernel)

theorem c_56_50 : prefixAfterPair 56 50 = true :=
  (swapped_prefix 56 50).trans c_50_56

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_64 : prefixAfterPair 56 64 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_70 : prefixAfterPair 56 70 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_71 : prefixAfterPair 56 71 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_96 : prefixAfterPair 56 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_102 : prefixAfterPair 56 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_112 : prefixAfterPair 56 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_119 : prefixAfterPair 56 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_124 : prefixAfterPair 56 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_126 : prefixAfterPair 56 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_56_127 : prefixAfterPair 56 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_56 :
    prefixNext (augment 56 base) = [0, 1, 4, 6, 7, 8, 16, 24, 32, 35, 48, 50, 64, 70, 71, 96, 102, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_56 : rejectPrefix 2 (augment 56 base) = true := by
  change (prefixNext (augment 56 base)).all
    (fun w ↦ prefixAfterPair 56 w) = true
  rw [pref_56]
  simp only [List.all_cons, List.all_nil,
    c_56_0, c_56_1, c_56_4, c_56_6, c_56_7, c_56_8,
    c_56_16, c_56_24, c_56_32, c_56_35, c_56_48, c_56_50,
    c_56_64, c_56_70, c_56_71, c_56_96, c_56_102, c_56_112,
    c_56_119, c_56_124, c_56_126, c_56_127, Bool.and_self]

theorem c_64_0 : prefixAfterPair 64 0 = true :=
  (swapped_prefix 64 0).trans c_0_64

theorem c_64_1 : prefixAfterPair 64 1 = true :=
  (swapped_prefix 64 1).trans c_1_64

theorem c_64_4 : prefixAfterPair 64 4 = true :=
  (swapped_prefix 64 4).trans c_4_64

theorem c_64_6 : prefixAfterPair 64 6 = true :=
  (swapped_prefix 64 6).trans c_6_64

theorem c_64_7 : prefixAfterPair 64 7 = true :=
  (swapped_prefix 64 7).trans c_7_64

theorem c_64_8 : prefixAfterPair 64 8 = true :=
  (swapped_prefix 64 8).trans c_8_64

theorem c_64_16 : prefixAfterPair 64 16 = true :=
  (swapped_prefix 64 16).trans c_16_64

theorem c_64_24 : prefixAfterPair 64 24 = true :=
  (swapped_prefix 64 24).trans c_24_64

theorem c_64_35 : prefixAfterPair 64 35 = true :=
  (swapped_prefix 64 35).trans c_35_64

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_64_39 : prefixAfterPair 64 39 = true :=
  verifyFast (by decide +kernel)

theorem c_64_50 : prefixAfterPair 64 50 = true :=
  (swapped_prefix 64 50).trans c_50_64

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_64_54 : prefixAfterPair 64 54 = true :=
  verifyFast (by decide +kernel)

theorem c_64_56 : prefixAfterPair 64 56 = true :=
  (swapped_prefix 64 56).trans c_56_64

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_64_96 : prefixAfterPair 64 96 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_64_102 : prefixAfterPair 64 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_64_112 : prefixAfterPair 64 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_64_119 : prefixAfterPair 64 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_64_124 : prefixAfterPair 64 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_64_126 : prefixAfterPair 64 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_64_127 : prefixAfterPair 64 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_64 :
    prefixNext (augment 64 base) = [0, 1, 4, 6, 7, 8, 16, 24, 35, 39, 50, 54, 56, 96, 102, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_64 : rejectPrefix 2 (augment 64 base) = true := by
  change (prefixNext (augment 64 base)).all
    (fun w ↦ prefixAfterPair 64 w) = true
  rw [pref_64]
  simp only [List.all_cons, List.all_nil,
    c_64_0, c_64_1, c_64_4, c_64_6, c_64_7, c_64_8,
    c_64_16, c_64_24, c_64_35, c_64_39, c_64_50, c_64_54,
    c_64_56, c_64_96, c_64_102, c_64_112, c_64_119, c_64_124,
    c_64_126, c_64_127, Bool.and_self]

theorem c_96_0 : prefixAfterPair 96 0 = true :=
  (swapped_prefix 96 0).trans c_0_96

theorem c_96_1 : prefixAfterPair 96 1 = true :=
  (swapped_prefix 96 1).trans c_1_96

theorem c_96_4 : prefixAfterPair 96 4 = true :=
  (swapped_prefix 96 4).trans c_4_96

theorem c_96_6 : prefixAfterPair 96 6 = true :=
  (swapped_prefix 96 6).trans c_6_96

theorem c_96_7 : prefixAfterPair 96 7 = true :=
  (swapped_prefix 96 7).trans c_7_96

theorem c_96_8 : prefixAfterPair 96 8 = true :=
  (swapped_prefix 96 8).trans c_8_96

theorem c_96_16 : prefixAfterPair 96 16 = true :=
  (swapped_prefix 96 16).trans c_16_96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_22 : prefixAfterPair 96 22 = true :=
  verifyFast (by decide +kernel)

theorem c_96_24 : prefixAfterPair 96 24 = true :=
  (swapped_prefix 96 24).trans c_24_96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_32 : prefixAfterPair 96 32 = true :=
  verifyFast (by decide +kernel)

theorem c_96_35 : prefixAfterPair 96 35 = true :=
  (swapped_prefix 96 35).trans c_35_96

theorem c_96_50 : prefixAfterPair 96 50 = true :=
  (swapped_prefix 96 50).trans c_50_96

theorem c_96_56 : prefixAfterPair 96 56 = true :=
  (swapped_prefix 96 56).trans c_56_96

theorem c_96_64 : prefixAfterPair 96 64 = true :=
  (swapped_prefix 96 64).trans c_64_96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_100 : prefixAfterPair 96 100 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_102 : prefixAfterPair 96 102 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_112 : prefixAfterPair 96 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_119 : prefixAfterPair 96 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_124 : prefixAfterPair 96 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_126 : prefixAfterPair 96 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_96_127 : prefixAfterPair 96 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_96 :
    prefixNext (augment 96 base) = [0, 1, 4, 6, 7, 8, 16, 22, 24, 32, 35, 50, 56, 64, 100, 102, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_96 : rejectPrefix 2 (augment 96 base) = true := by
  change (prefixNext (augment 96 base)).all
    (fun w ↦ prefixAfterPair 96 w) = true
  rw [pref_96]
  simp only [List.all_cons, List.all_nil,
    c_96_0, c_96_1, c_96_4, c_96_6, c_96_7, c_96_8,
    c_96_16, c_96_22, c_96_24, c_96_32, c_96_35, c_96_50,
    c_96_56, c_96_64, c_96_100, c_96_102, c_96_112, c_96_119,
    c_96_124, c_96_126, c_96_127, Bool.and_self]

theorem c_102_0 : prefixAfterPair 102 0 = true :=
  (swapped_prefix 102 0).trans c_0_102

theorem c_102_1 : prefixAfterPair 102 1 = true :=
  (swapped_prefix 102 1).trans c_1_102

theorem c_102_4 : prefixAfterPair 102 4 = true :=
  (swapped_prefix 102 4).trans c_4_102

theorem c_102_6 : prefixAfterPair 102 6 = true :=
  (swapped_prefix 102 6).trans c_6_102

theorem c_102_7 : prefixAfterPair 102 7 = true :=
  (swapped_prefix 102 7).trans c_7_102

theorem c_102_8 : prefixAfterPair 102 8 = true :=
  (swapped_prefix 102 8).trans c_8_102

theorem c_102_16 : prefixAfterPair 102 16 = true :=
  (swapped_prefix 102 16).trans c_16_102

theorem c_102_24 : prefixAfterPair 102 24 = true :=
  (swapped_prefix 102 24).trans c_24_102

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_102_34 : prefixAfterPair 102 34 = true :=
  verifyFast (by decide +kernel)

theorem c_102_35 : prefixAfterPair 102 35 = true :=
  (swapped_prefix 102 35).trans c_35_102

theorem c_102_50 : prefixAfterPair 102 50 = true :=
  (swapped_prefix 102 50).trans c_50_102

theorem c_102_56 : prefixAfterPair 102 56 = true :=
  (swapped_prefix 102 56).trans c_56_102

theorem c_102_64 : prefixAfterPair 102 64 = true :=
  (swapped_prefix 102 64).trans c_64_102

theorem c_102_96 : prefixAfterPair 102 96 = true :=
  (swapped_prefix 102 96).trans c_96_102

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_102_112 : prefixAfterPair 102 112 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_102_119 : prefixAfterPair 102 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_102_124 : prefixAfterPair 102 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_102_126 : prefixAfterPair 102 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_102_127 : prefixAfterPair 102 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_102 :
    prefixNext (augment 102 base) = [0, 1, 4, 6, 7, 8, 16, 24, 34, 35, 50, 56, 64, 96, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem all_102 : rejectPrefix 2 (augment 102 base) = true := by
  change (prefixNext (augment 102 base)).all
    (fun w ↦ prefixAfterPair 102 w) = true
  rw [pref_102]
  simp only [List.all_cons, List.all_nil,
    c_102_0, c_102_1, c_102_4, c_102_6, c_102_7, c_102_8,
    c_102_16, c_102_24, c_102_34, c_102_35, c_102_50, c_102_56,
    c_102_64, c_102_96, c_102_112, c_102_119, c_102_124, c_102_126,
    c_102_127, Bool.and_self]

theorem c_112_0 : prefixAfterPair 112 0 = true :=
  (swapped_prefix 112 0).trans c_0_112

theorem c_112_1 : prefixAfterPair 112 1 = true :=
  (swapped_prefix 112 1).trans c_1_112

theorem c_112_4 : prefixAfterPair 112 4 = true :=
  (swapped_prefix 112 4).trans c_4_112

theorem c_112_6 : prefixAfterPair 112 6 = true :=
  (swapped_prefix 112 6).trans c_6_112

theorem c_112_7 : prefixAfterPair 112 7 = true :=
  (swapped_prefix 112 7).trans c_7_112

theorem c_112_8 : prefixAfterPair 112 8 = true :=
  (swapped_prefix 112 8).trans c_8_112

theorem c_112_16 : prefixAfterPair 112 16 = true :=
  (swapped_prefix 112 16).trans c_16_112

theorem c_112_24 : prefixAfterPair 112 24 = true :=
  (swapped_prefix 112 24).trans c_24_112

theorem c_112_35 : prefixAfterPair 112 35 = true :=
  (swapped_prefix 112 35).trans c_35_112

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_112_48 : prefixAfterPair 112 48 = true :=
  verifyFast (by decide +kernel)

theorem c_112_50 : prefixAfterPair 112 50 = true :=
  (swapped_prefix 112 50).trans c_50_112

theorem c_112_56 : prefixAfterPair 112 56 = true :=
  (swapped_prefix 112 56).trans c_56_112

theorem c_112_64 : prefixAfterPair 112 64 = true :=
  (swapped_prefix 112 64).trans c_64_112

theorem c_112_96 : prefixAfterPair 112 96 = true :=
  (swapped_prefix 112 96).trans c_96_112

theorem c_112_102 : prefixAfterPair 112 102 = true :=
  (swapped_prefix 112 102).trans c_102_112

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_112_116 : prefixAfterPair 112 116 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_112_119 : prefixAfterPair 112 119 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_112_124 : prefixAfterPair 112 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_112_126 : prefixAfterPair 112 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_112_127 : prefixAfterPair 112 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_112 :
    prefixNext (augment 112 base) = [0, 1, 4, 6, 7, 8, 16, 24, 35, 48, 50, 56, 64, 96, 102, 116, 119, 124, 126, 127] := by
  decide +kernel

theorem all_112 : rejectPrefix 2 (augment 112 base) = true := by
  change (prefixNext (augment 112 base)).all
    (fun w ↦ prefixAfterPair 112 w) = true
  rw [pref_112]
  simp only [List.all_cons, List.all_nil,
    c_112_0, c_112_1, c_112_4, c_112_6, c_112_7, c_112_8,
    c_112_16, c_112_24, c_112_35, c_112_48, c_112_50, c_112_56,
    c_112_64, c_112_96, c_112_102, c_112_116, c_112_119, c_112_124,
    c_112_126, c_112_127, Bool.and_self]

theorem c_119_0 : prefixAfterPair 119 0 = true :=
  (swapped_prefix 119 0).trans c_0_119

theorem c_119_1 : prefixAfterPair 119 1 = true :=
  (swapped_prefix 119 1).trans c_1_119

theorem c_119_4 : prefixAfterPair 119 4 = true :=
  (swapped_prefix 119 4).trans c_4_119

theorem c_119_6 : prefixAfterPair 119 6 = true :=
  (swapped_prefix 119 6).trans c_6_119

theorem c_119_7 : prefixAfterPair 119 7 = true :=
  (swapped_prefix 119 7).trans c_7_119

theorem c_119_8 : prefixAfterPair 119 8 = true :=
  (swapped_prefix 119 8).trans c_8_119

theorem c_119_16 : prefixAfterPair 119 16 = true :=
  (swapped_prefix 119 16).trans c_16_119

theorem c_119_24 : prefixAfterPair 119 24 = true :=
  (swapped_prefix 119 24).trans c_24_119

theorem c_119_35 : prefixAfterPair 119 35 = true :=
  (swapped_prefix 119 35).trans c_35_119

theorem c_119_50 : prefixAfterPair 119 50 = true :=
  (swapped_prefix 119 50).trans c_50_119

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_119_51 : prefixAfterPair 119 51 = true :=
  verifyFast (by decide +kernel)

theorem c_119_56 : prefixAfterPair 119 56 = true :=
  (swapped_prefix 119 56).trans c_56_119

theorem c_119_64 : prefixAfterPair 119 64 = true :=
  (swapped_prefix 119 64).trans c_64_119

theorem c_119_96 : prefixAfterPair 119 96 = true :=
  (swapped_prefix 119 96).trans c_96_119

theorem c_119_102 : prefixAfterPair 119 102 = true :=
  (swapped_prefix 119 102).trans c_102_119

theorem c_119_112 : prefixAfterPair 119 112 = true :=
  (swapped_prefix 119 112).trans c_112_119

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_119_124 : prefixAfterPair 119 124 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_119_126 : prefixAfterPair 119 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_119_127 : prefixAfterPair 119 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_119 :
    prefixNext (augment 119 base) = [0, 1, 4, 6, 7, 8, 16, 24, 35, 50, 51, 56, 64, 96, 102, 112, 124, 126, 127] := by
  decide +kernel

theorem all_119 : rejectPrefix 2 (augment 119 base) = true := by
  change (prefixNext (augment 119 base)).all
    (fun w ↦ prefixAfterPair 119 w) = true
  rw [pref_119]
  simp only [List.all_cons, List.all_nil,
    c_119_0, c_119_1, c_119_4, c_119_6, c_119_7, c_119_8,
    c_119_16, c_119_24, c_119_35, c_119_50, c_119_51, c_119_56,
    c_119_64, c_119_96, c_119_102, c_119_112, c_119_124, c_119_126,
    c_119_127, Bool.and_self]

theorem c_124_0 : prefixAfterPair 124 0 = true :=
  (swapped_prefix 124 0).trans c_0_124

theorem c_124_1 : prefixAfterPair 124 1 = true :=
  (swapped_prefix 124 1).trans c_1_124

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_124_2 : prefixAfterPair 124 2 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_124_3 : prefixAfterPair 124 3 = true :=
  verifyFast (by decide +kernel)

theorem c_124_4 : prefixAfterPair 124 4 = true :=
  (swapped_prefix 124 4).trans c_4_124

theorem c_124_6 : prefixAfterPair 124 6 = true :=
  (swapped_prefix 124 6).trans c_6_124

theorem c_124_7 : prefixAfterPair 124 7 = true :=
  (swapped_prefix 124 7).trans c_7_124

theorem c_124_8 : prefixAfterPair 124 8 = true :=
  (swapped_prefix 124 8).trans c_8_124

theorem c_124_16 : prefixAfterPair 124 16 = true :=
  (swapped_prefix 124 16).trans c_16_124

theorem c_124_24 : prefixAfterPair 124 24 = true :=
  (swapped_prefix 124 24).trans c_24_124

theorem c_124_35 : prefixAfterPair 124 35 = true :=
  (swapped_prefix 124 35).trans c_35_124

theorem c_124_50 : prefixAfterPair 124 50 = true :=
  (swapped_prefix 124 50).trans c_50_124

theorem c_124_56 : prefixAfterPair 124 56 = true :=
  (swapped_prefix 124 56).trans c_56_124

theorem c_124_64 : prefixAfterPair 124 64 = true :=
  (swapped_prefix 124 64).trans c_64_124

theorem c_124_96 : prefixAfterPair 124 96 = true :=
  (swapped_prefix 124 96).trans c_96_124

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_124_100 : prefixAfterPair 124 100 = true :=
  verifyFast (by decide +kernel)

theorem c_124_102 : prefixAfterPair 124 102 = true :=
  (swapped_prefix 124 102).trans c_102_124

theorem c_124_112 : prefixAfterPair 124 112 = true :=
  (swapped_prefix 124 112).trans c_112_124

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_124_116 : prefixAfterPair 124 116 = true :=
  verifyFast (by decide +kernel)

theorem c_124_119 : prefixAfterPair 124 119 = true :=
  (swapped_prefix 124 119).trans c_119_124

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_124_126 : prefixAfterPair 124 126 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_124_127 : prefixAfterPair 124 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_124 :
    prefixNext (augment 124 base) = [0, 1, 2, 3, 4, 6, 7, 8, 16, 24, 35, 50, 56, 64, 96, 100, 102, 112, 116, 119, 126, 127] := by
  decide +kernel

theorem all_124 : rejectPrefix 2 (augment 124 base) = true := by
  change (prefixNext (augment 124 base)).all
    (fun w ↦ prefixAfterPair 124 w) = true
  rw [pref_124]
  simp only [List.all_cons, List.all_nil,
    c_124_0, c_124_1, c_124_2, c_124_3, c_124_4, c_124_6,
    c_124_7, c_124_8, c_124_16, c_124_24, c_124_35, c_124_50,
    c_124_56, c_124_64, c_124_96, c_124_100, c_124_102, c_124_112,
    c_124_116, c_124_119, c_124_126, c_124_127, Bool.and_self]

theorem c_126_0 : prefixAfterPair 126 0 = true :=
  (swapped_prefix 126 0).trans c_0_126

theorem c_126_1 : prefixAfterPair 126 1 = true :=
  (swapped_prefix 126 1).trans c_1_126

theorem c_126_4 : prefixAfterPair 126 4 = true :=
  (swapped_prefix 126 4).trans c_4_126

theorem c_126_6 : prefixAfterPair 126 6 = true :=
  (swapped_prefix 126 6).trans c_6_126

theorem c_126_7 : prefixAfterPair 126 7 = true :=
  (swapped_prefix 126 7).trans c_7_126

theorem c_126_8 : prefixAfterPair 126 8 = true :=
  (swapped_prefix 126 8).trans c_8_126

theorem c_126_16 : prefixAfterPair 126 16 = true :=
  (swapped_prefix 126 16).trans c_16_126

theorem c_126_24 : prefixAfterPair 126 24 = true :=
  (swapped_prefix 126 24).trans c_24_126

theorem c_126_35 : prefixAfterPair 126 35 = true :=
  (swapped_prefix 126 35).trans c_35_126

theorem c_126_50 : prefixAfterPair 126 50 = true :=
  (swapped_prefix 126 50).trans c_50_126

theorem c_126_56 : prefixAfterPair 126 56 = true :=
  (swapped_prefix 126 56).trans c_56_126

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_126_58 : prefixAfterPair 126 58 = true :=
  verifyFast (by decide +kernel)

theorem c_126_64 : prefixAfterPair 126 64 = true :=
  (swapped_prefix 126 64).trans c_64_126

theorem c_126_96 : prefixAfterPair 126 96 = true :=
  (swapped_prefix 126 96).trans c_96_126

theorem c_126_102 : prefixAfterPair 126 102 = true :=
  (swapped_prefix 126 102).trans c_102_126

theorem c_126_112 : prefixAfterPair 126 112 = true :=
  (swapped_prefix 126 112).trans c_112_126

theorem c_126_119 : prefixAfterPair 126 119 = true :=
  (swapped_prefix 126 119).trans c_119_126

theorem c_126_124 : prefixAfterPair 126 124 = true :=
  (swapped_prefix 126 124).trans c_124_126

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_126_127 : prefixAfterPair 126 127 = true :=
  verifyFast (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_126 :
    prefixNext (augment 126 base) = [0, 1, 4, 6, 7, 8, 16, 24, 35, 50, 56, 58, 64, 96, 102, 112, 119, 124, 127] := by
  decide +kernel

theorem all_126 : rejectPrefix 2 (augment 126 base) = true := by
  change (prefixNext (augment 126 base)).all
    (fun w ↦ prefixAfterPair 126 w) = true
  rw [pref_126]
  simp only [List.all_cons, List.all_nil,
    c_126_0, c_126_1, c_126_4, c_126_6, c_126_7, c_126_8,
    c_126_16, c_126_24, c_126_35, c_126_50, c_126_56, c_126_58,
    c_126_64, c_126_96, c_126_102, c_126_112, c_126_119, c_126_124,
    c_126_127, Bool.and_self]

theorem c_127_0 : prefixAfterPair 127 0 = true :=
  (swapped_prefix 127 0).trans c_0_127

theorem c_127_1 : prefixAfterPair 127 1 = true :=
  (swapped_prefix 127 1).trans c_1_127

theorem c_127_4 : prefixAfterPair 127 4 = true :=
  (swapped_prefix 127 4).trans c_4_127

theorem c_127_6 : prefixAfterPair 127 6 = true :=
  (swapped_prefix 127 6).trans c_6_127

theorem c_127_7 : prefixAfterPair 127 7 = true :=
  (swapped_prefix 127 7).trans c_7_127

theorem c_127_8 : prefixAfterPair 127 8 = true :=
  (swapped_prefix 127 8).trans c_8_127

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_127_9 : prefixAfterPair 127 9 = true :=
  verifyFast (by decide +kernel)

theorem c_127_16 : prefixAfterPair 127 16 = true :=
  (swapped_prefix 127 16).trans c_16_127

theorem c_127_24 : prefixAfterPair 127 24 = true :=
  (swapped_prefix 127 24).trans c_24_127

theorem c_127_35 : prefixAfterPair 127 35 = true :=
  (swapped_prefix 127 35).trans c_35_127

theorem c_127_50 : prefixAfterPair 127 50 = true :=
  (swapped_prefix 127 50).trans c_50_127

theorem c_127_56 : prefixAfterPair 127 56 = true :=
  (swapped_prefix 127 56).trans c_56_127

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem c_127_59 : prefixAfterPair 127 59 = true :=
  verifyFast (by decide +kernel)

theorem c_127_64 : prefixAfterPair 127 64 = true :=
  (swapped_prefix 127 64).trans c_64_127

theorem c_127_96 : prefixAfterPair 127 96 = true :=
  (swapped_prefix 127 96).trans c_96_127

theorem c_127_102 : prefixAfterPair 127 102 = true :=
  (swapped_prefix 127 102).trans c_102_127

theorem c_127_112 : prefixAfterPair 127 112 = true :=
  (swapped_prefix 127 112).trans c_112_127

theorem c_127_119 : prefixAfterPair 127 119 = true :=
  (swapped_prefix 127 119).trans c_119_127

theorem c_127_124 : prefixAfterPair 127 124 = true :=
  (swapped_prefix 127 124).trans c_124_127

theorem c_127_126 : prefixAfterPair 127 126 = true :=
  (swapped_prefix 127 126).trans c_126_127

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pref_127 :
    prefixNext (augment 127 base) = [0, 1, 4, 6, 7, 8, 9, 16, 24, 35, 50, 56, 59, 64, 96, 102, 112, 119, 124, 126] := by
  decide +kernel

theorem all_127 : rejectPrefix 2 (augment 127 base) = true := by
  change (prefixNext (augment 127 base)).all
    (fun w ↦ prefixAfterPair 127 w) = true
  rw [pref_127]
  simp only [List.all_cons, List.all_nil,
    c_127_0, c_127_1, c_127_4, c_127_6, c_127_7, c_127_8,
    c_127_9, c_127_16, c_127_24, c_127_35, c_127_50, c_127_56,
    c_127_59, c_127_64, c_127_96, c_127_102, c_127_112, c_127_119,
    c_127_124, c_127_126, Bool.and_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_choices : prefixNext base = [0, 1, 4, 6, 7, 8, 16, 24, 35, 50, 56, 64, 96, 102, 112, 119, 124, 126, 127] := by
  decide +kernel

theorem checked : rejectPrefix 3 base = true := by
  change (prefixNext base).all (fun w ↦ rejectPrefix 2 (augment w base)) = true
  rw [prefix_choices]
  simp only [List.all_cons, List.all_nil,
    all_0, all_1, all_4, all_6, all_7, all_8,
    all_16, all_24, all_35, all_50, all_56, all_64,
    all_96, all_102, all_112, all_119, all_124, all_126,
    all_127, Bool.and_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mates_checked : ∀ x y : Fin 128,
    (mayComplete.partnerMasks[x.val]?.getD 0).testBit y.val =
      (AigCare.gateOps x.val y.val).contains 45 := by
  decide +kernel

end L126597.PrefixCare

namespace L126597.AigCare

theorem excluded {k state} (hk : k ≤ 6) (h : Reach careInputs k state) : 45 ∉ state :=
  L126597.PrefixCare.exclude_if_verified L126597.PrefixCare.checked
    L126597.PrefixCare.mates_checked hk h

end L126597.AigCare

namespace L126597.Leaf9

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open L126597.AigCare L126597.CircuitMasks L126597.NotLower

def table (x : Fin 4 → Bool) : Bool := (0x2f8a : ℕ).testBit (tableIndex x)

theorem lower_of_exclusion
    (excluded : ∀ {k st}, k ≤ 6 → Reach [103, 68, 118, 120] k st → 45 ∉ st)
    (s : Nat) (computed : HasCircuitSize 4 table s) : 9 ≤ s := by
  obtain ⟨C, fits, size, evaluates⟩ := computed
  have negations := needs_two_leaf C fits evaluates
  obtain ⟨k, st, capacity, reaches, contains⟩ := transmitted C fits evaluates
  have parts := List.length_eq_countP_add_countP isNot (l := C.gates)
  have equal : (fun g : Gate => !isNot g) = nonNot := by
    funext g
    cases h : g.op <;> simp [isNot, nonNot, h]
  change C.size = C.gates.countP isNot + C.gates.countP (fun g => !isNot g) at parts
  rw [equal] at parts
  by_contra! small
  exact excluded (by omega) reaches contains

end L126597.Leaf9
namespace L126597.Leaf9
open PEqualNP.MetaComplexity

theorem lower (s : Nat) (h : HasCircuitSize 4 table s) : 9 ≤ s :=
  lower_of_exclusion L126597.AigCare.excluded s h

end L126597.Leaf9

namespace L126597.Leaf8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport.Readers
open L126597.CircuitMasks (nonNot)
open L126597.NotLower (isNot needs_two terminal_not_of_complement)

theorem exact_gate_counts {C : Circuit}
    (least : Least 4 (Cofactors.f4 false) C.gates C.output)
    (size : C.gates.length = 8) :
    C.gates.countP nonNot = 6 ∧ C.gates.countP isNot = 2 := by
  have fits : FanInTwo C := fun g hg =>
    (ReaderSupport.clean_nok 4 C.gates least.hcl g hg).1
  have evaluates : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = table x := least.hev
  obtain ⟨binary, negations⟩ := gate_bounds_of_exclusion ZeroCare.excluded C fits evaluates
  have parts := gate_partition C
  exact ⟨by omega, by omega⟩

private theorem complement_needs_two (C : Circuit) (fits : FanInTwo C)
    (evaluates : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = !table x) :
    2 ≤ C.gates.countP isNot := by
  have complements : ∀ x : Fin 4 → Bool, (!table x) = (0xd07f : Nat).testBit (tableIndex x) := by
    decide +kernel
  exact needs_two (a := 0) (b := 8) (c := 12) (d := 13) C fits
    (fun x => (evaluates x).trans (complements x))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem last_gate_binary {gs : List Gate} {g : Gate}
    (least : Least 4 (Cofactors.f4 false) (gs ++ [g]) (4 + gs.length))
    (size : (gs ++ [g]).length = 8) : g.op = .and ∨ g.op = .or := by
  let C : Circuit := ⟨gs ++ [g], 4 + gs.length⟩
  have fits : FanInTwo C := fun k hk =>
    (ReaderSupport.clean_nok 4 C.gates least.hcl k hk).1
  rcases (fits g (by simp [C])).1 with hop | hop | hop
  · exact Or.inl hop
  · exact Or.inr hop
  have count := (exact_gate_counts (C := C) least size).2
  have exceeds := terminal_not_of_complement table gs g hop fits least.hev
    (by decide) complement_needs_two
  change (gs ++ [g]).countP isNot = 2 at count
  omega

end L126597.Leaf8

namespace L126597.ZeroInsertion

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
  physical phases (18 + projection.flip.toNat) false

def inverted (projection : Projection) (phases : Nat) : Nat :=
  let use := fun marked address =>
    if address % 2 == 1 then marked ||| (1 <<< (address / 2)) else marked
  projection.nodes.zipIdx.foldl (fun marked ((left, right), gate) =>
    let isOr := phases.testBit gate
    use (use marked (physical phases left isOr)) (physical phases right isOr))
    (use 0 (output projection phases))

inductive Cell where
  | raw (word : Nat)
  | and (left right : Nat)
  | or (left right : Nat)
  | not (source : Nat)

def cells (projection : Projection) (phases : Nat) : List Cell :=
  let marked := inverted projection phases
  (List.range 10).flatMap fun wire =>
    let primary := if wire < 4 then .raw ([6, 0, 4, 0][wire]?.getD 0) else
      let (left, right) := projection.nodes[wire - 4]?.getD (0, 0)
      let isOr := phaseAt phases wire
      let a := physical phases left isOr
      let b := physical phases right isOr
      if isOr then Cell.or a b else Cell.and a b
    let other := if marked.testBit wire then Cell.not (2 * wire) else Cell.raw 0
    [primary, other]

def wordAt (packed index : Nat) : Nat := (packed >>> (3 * index)) &&& 7

def evaluate (tape : List Cell) (readers : List Nat) (new : Nat) : Nat :=
  tape.zipIdx.foldl (fun past (cell, index) =>
    let read := fun slot addr =>
      if readers.contains (2 * index + slot) then new else wordAt past addr
    let word := match cell with
    | .raw word => word
    | .and a b => read 0 a &&& read 1 b
    | .or a b => read 0 a ||| read 1 b
    | .not a => (read 0 a) ^^^ 7
    past ||| (word <<< (3 * index))) 0

def readerSlots (tape : List Cell) (out v : Nat) : List Nat :=
  let slot := fun id source => if v == source then [id] else []
  (tape.zipIdx.flatMap fun (cell, index) =>
    match cell with
    | .raw _ => []
    | .and a b | .or a b => slot (2 * index) a ++ slot (2 * index + 1) b
    | .not a => slot (2 * index) a) ++ slot 40 out

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let previous := subsets xs
    previous ++ previous.map (x :: ·)

def available (marked : Nat) : List Nat :=
  (List.range 20).filter fun addr => addr % 2 == 0 || marked.testBit (addr / 2)

def observed (old p : Nat) : Nat :=
  if p == 21 then 7 else wordAt old p

def cutOutput (tape : List Cell) (out new : Nat) (readers : List Nat) : Nat :=
  if readers.contains 40 then new else wordAt (evaluate tape readers new) out

def cutValue (tape : List Cell) (out old p v : Nat)
    (readers : List Nat) : Nat :=
  cutOutput tape out (observed old p ||| observed old v) readers

def insertedValues (old v : Nat) (wires : List Nat) : List Nat :=
  ((wires ++ [20, 21]).map (fun p => observed old p ||| observed old v)).eraseDups

def excludePhase (projection : Projection) (phases : Nat) : Bool :=
  let marked := inverted projection phases
  let count := ((List.range 10).filter marked.testBit).length
  if count > 2 then true else
    let tape := cells projection phases
    let out := output projection phases
    let old := evaluate tape [] 0
    let wires := available marked
    wires.all fun v =>
      (insertedValues old v wires).all fun new =>
        (subsets (readerSlots tape out v)).all fun readers =>
          cutOutput tape out new readers != 2

def excludeProjection (projection : Projection) : Bool :=
  (List.range 64).all (excludePhase projection)

theorem phase_excluded {projection : Projection} (valid : excludeProjection projection = true)
    {phases : Nat} (phaseRange : phases < 64)
    (budget : ((List.range 10).filter (inverted projection phases).testBit).length ≤ 2)
    {v p : Nat} (haveV : v ∈ available (inverted projection phases))
    (haveP : p ∈ available (inverted projection phases) ++ [20, 21])
    {readers : List Nat}
    (cut : readers ∈ subsets (readerSlots (cells projection phases) (output projection phases) v)) :
    cutValue (cells projection phases) (output projection phases)
      (evaluate (cells projection phases) [] 0) p v readers ≠ 2 := by
  have validPhase := List.all_eq_true.mp valid phases (List.mem_range.mpr phaseRange)
  simp only [excludePhase, Nat.not_lt.mpr budget, if_false] at validPhase
  have haveNew : observed (evaluate (cells projection phases) [] 0) p |||
        observed (evaluate (cells projection phases) [] 0) v ∈
      insertedValues (evaluate (cells projection phases) [] 0) v
        (available (inverted projection phases)) :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p, haveP, rfl⟩)
  exact bne_iff_ne.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp validPhase v haveV) _ haveNew) readers cut)

end L126597.ZeroInsertion

namespace L126597.ZeroInsertion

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
  length : projection.nodes.length = 6
  ordered : ∀ j l r, projection.nodes[j]? = some (l, r) → l / 2 < r / 2 ∧ r / 2 < 4 + j
  phaseRange : phases < 64
  budget : ((List.range 10).filter (inverted projection phases).testBit).length ≤ 2
  computes : ∀ x : Fin 4 → Bool, evalAig projection x = (0x2f80 : Nat).testBit (tableIndex x)

end L126597.ZeroInsertion

namespace L126597.ZeroInsertion

open ReaderSupport (getD_snoc_len split_at)

def RawWordsSmall (tape : List Cell) : Prop :=
  ∀ word : Nat, Cell.raw word ∈ tape → word < 8

private theorem all_three (lane : Fin 3) : (7 : Nat).testBit lane.val = true :=
  (show ∀ lane : Fin 3, (7 : Nat).testBit lane.val = true from by decide +kernel) lane

theorem wordAt_bit (packed wire : Nat) (lane : Fin 3) :
    (wordAt packed wire).testBit lane.val = packed.testBit (3 * wire + lane.val) := by
  simp [wordAt, Nat.testBit_and, all_three]

theorem wordAt_small (packed wire : Nat) : wordAt packed wire < 8 :=
  Nat.and_lt_two_pow _ (n := 3) (show 7 < 2 ^ 3 by decide)

private def packedWord (readers : List Nat) (new packed index : Nat) (cell : Cell) : Nat :=
  let read := fun slot addr =>
    if readers.contains (2 * index + slot) then new else wordAt packed addr
  match cell with
  | .raw word => word
  | .and a b => read 0 a &&& read 1 b
  | .or a b => read 0 a ||| read 1 b
  | .not a => read 0 a ^^^ 7

private def writePacked (readers : List Nat) (new packed : Nat) (entry : Cell × Nat) : Nat :=
  packed ||| (packedWord readers new packed entry.2 entry.1 <<< (3 * entry.2))

def laneCellValue (cell : Cell) (wires : Nat → Bool) (index : Nat) (readers : List Nat)
    (new : Bool) (lane : Fin 3) : Bool :=
  let read := fun slot addr =>
    if readers.contains (2 * index + slot) then new else wires addr
  match cell with
  | .raw word => word.testBit lane.val
  | .and a b => read 0 a && read 1 b
  | .or a b => read 0 a || read 1 b
  | .not a => !read 0 a

private def evalLanesFrom (readers : List Nat) (new : Bool) (lane : Fin 3) :
    List Cell → List Bool → List Bool
  | [], past => past
  | c :: rest, past =>
    let output := laneCellValue c (fun w ↦ past.getD w false) past.length readers new lane
    evalLanesFrom readers new lane rest (past ++ [output])

def evaluateLane (tape : List Cell) (readers : List Nat) (new : Bool) (lane : Fin 3) : List Bool :=
  evalLanesFrom readers new lane tape []

private theorem word_bound {readers : List Nat} {new packed index : Nat} {cell : Cell}
    (smallNew : new < 8) (smallRaw : ∀ w, cell = .raw w → w < 8) :
    packedWord readers new packed index cell < 8 := by
  have read {slot addr : Nat} :
      (if readers.contains (2 * index + slot) then new else wordAt packed addr) < 8 := by
    split_ifs
    · exact smallNew
    · exact wordAt_small packed addr
  cases cell
  · apply smallRaw
    rfl
  · exact Nat.and_lt_two_pow _ (n := 3) read
  · exact Nat.or_lt_two_pow (n := 3) read read
  · exact Nat.xor_lt_two_pow (n := 3) read (show 7 < 2 ^ 3 by decide)

private theorem word_lane {readers : List Nat} {new packed index : Nat} {cell : Cell}
    (lane : Fin 3) (wires : Nat → Bool)
    (agree : ∀ w, (wordAt packed w).testBit lane.val = wires w) :
    (packedWord readers new packed index cell).testBit lane.val =
      laneCellValue cell wires index readers (new.testBit lane.val) lane := by
  have one (slot addr : Nat) :
      (if readers.contains (2 * index + slot) then new else wordAt packed addr).testBit lane.val =
        if readers.contains (2 * index + slot) then new.testBit lane.val else wires addr := by
    split_ifs
    · rfl
    · exact agree addr
  cases cell <;> simp only [packedWord, laneCellValue, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
    one, all_three, Bool.xor_true]

private theorem earlier_exponent {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem append_bound {packed word i : Nat} (past : packed < 2 ^ (3 * i)) (size : word < 8) :
    packed ||| (word <<< (3 * i)) < 2 ^ (3 * (i + 1)) := by
  apply Nat.or_lt_two_pow
  · exact past.trans_le (earlier_exponent (by omega))
  · rw [Nat.shiftLeft_eq, show 3 * (i + 1) = 3 + 3 * i by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right size (Nat.two_pow_pos _)

private theorem append_bits {packed word i wire : Nat} (past : packed < 2 ^ (3 * i)) (size : word < 8)
    (lane : Fin 3) :
    (wordAt (packed ||| (word <<< (3 * i))) wire).testBit lane.val =
      if wire = i then word.testBit lane.val else (wordAt packed wire).testBit lane.val := by
  have laneBound := lane.isLt
  rw [wordAt_bit, wordAt_bit, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases same : wire = i
  · subst wire
    have zero : packed.testBit (3 * i + lane.val) = false :=
      Nat.testBit_eq_false_of_lt (past.trans_le (earlier_exponent (by omega)))
    simp [zero, show 3 * i ≤ 3 * i + lane.val by omega, show 3 * i + lane.val - 3 * i = lane.val by omega]
  by_cases earlier : wire < i
  · simp [same, show ¬3 * i ≤ 3 * wire + lane.val by omega]
  have zero : word.testBit (3 * wire + lane.val - 3 * i) = false :=
    Nat.testBit_eq_false_of_lt (size.trans_le (earlier_exponent (show 3 ≤ 3 * wire + lane.val - 3 * i by omega)))
  simp [same, zero]

private theorem fold_lanes (tape : List Cell) (valid : RawWordsSmall tape)
    (readers : List Nat) (new : Nat) (smallNew : new < 8) (lane : Fin 3)
    (before : List Bool) (packed : Nat) (bound : packed < 2 ^ (3 * before.length))
    (agrees : ∀ w, (wordAt packed w).testBit lane.val = before.getD w false) :
    let P := (tape.zipIdx before.length).foldl (writePacked readers new) packed
    let B := evalLanesFrom readers (new.testBit lane.val) lane tape before
    P < 2 ^ (3 * B.length) ∧ ∀ w, (wordAt P w).testBit lane.val = B.getD w false := by
  induction tape generalizing before packed with
  | nil => exact ⟨bound, agrees⟩
  | cons cell tape ih =>
    let word := packedWord readers new packed before.length cell
    let b := laneCellValue cell (fun w ↦ before.getD w false) before.length readers (new.testBit lane.val) lane
    have smallWord : word < 8 := word_bound smallNew (fun w h ↦ valid w (h ▸ List.mem_cons_self))
    have bitValue : word.testBit lane.val = b := word_lane lane _ agrees
    let P := packed ||| (word <<< (3 * before.length))
    let B := before ++ [b]
    have extent : P < 2 ^ (3 * B.length) := by simpa [B, P] using append_bound bound smallWord
    have same : ∀ w, (wordAt P w).testBit lane.val = B.getD w false := by
      intro w
      change (wordAt (packed ||| (word <<< (3 * before.length))) w).testBit lane.val =
        (before ++ [b]).getD w false
      rw [append_bits bound smallWord lane, bitValue]
      by_cases last : w = before.length
      · subst w
        rw [ite_eq_left rfl, getD_snoc_len _ _ _ _ rfl]
      · rw [ite_eq_right last, agrees]
        by_cases early : w < before.length
        · exact (List.getD_append _ _ _ _ early).symm
        · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
    have tailSmall : RawWordsSmall tape := fun w m ↦ valid w (List.mem_cons_of_mem _ m)
    simpa only [List.zipIdx_cons, List.foldl_cons, evalLanesFrom, writePacked, P, word, B, b,
      List.length_append, List.length_singleton] using ih tailSmall B P extent same

theorem evaluate_word_lane {tape : List Cell} (valid : RawWordsSmall tape)
    (readers : List Nat) (new : Nat) (smallNew : new < 8) (lane : Fin 3) (wire : Nat) :
    (wordAt (evaluate tape readers new) wire).testBit lane.val =
      (evaluateLane tape readers (new.testBit lane.val) lane).getD wire false := by
  have eq := fold_lanes tape valid readers new smallNew lane [] 0 (by decide) (by intro w; simp [wordAt])
  exact eq.2 wire

def cutLane (tape : List Cell) (out : Nat) (new : Bool) (readers : List Nat) (lane : Fin 3) : Bool :=
  if readers.contains 40 then new else (evaluateLane tape readers new lane).getD out false

theorem cut_output_lane {tape : List Cell} (valid : RawWordsSmall tape) (out new : Nat)
    (smallNew : new < 8) (readers : List Nat) (lane : Fin 3) :
    (cutOutput tape out new readers).testBit lane.val = cutLane tape out (new.testBit lane.val) readers lane := by
  unfold cutOutput cutLane
  split_ifs
  · rfl
  · exact evaluate_word_lane valid readers new smallNew lane out

theorem cut_value_lane {tape : List Cell} (valid : RawWordsSmall tape) (out old a b : Nat)
    (readers : List Nat) (lane : Fin 3) :
    (cutValue tape out old a b readers).testBit lane.val =
      cutLane tape out ((observed old a).testBit lane.val || (observed old b).testBit lane.val) readers lane := by
  have small (w : Nat) : observed old w < 8 := by
    unfold observed
    split_ifs
    · decide
    · exact wordAt_small old w
  rw [cutValue, cut_output_lane valid _ _ (Nat.or_lt_two_pow (n := 3) (small a) (small b)), Nat.testBit_or]

def cellInputs : Cell → List Nat
  | .raw _ => []
  | .and a b | .or a b => [a, b]
  | .not a => [a]

private theorem lane_cell_congr {cell : Cell} {wires other : Nat → Bool}
    (same : ∀ w ∈ cellInputs cell, wires w = other w) (index : Nat) (readers : List Nat)
    (boost : Bool) (lane : Fin 3) :
    laneCellValue cell wires index readers boost lane = laneCellValue cell other index readers boost lane := by
  cases cell <;> simp_all [cellInputs, laneCellValue]

private theorem lane_extension (tape : List Cell) (before : List Bool) (readers : List Nat)
    (boost : Bool) (lane : Fin 3) :
    ∃ tail, evalLanesFrom readers boost lane tape before = before ++ tail ∧ tail.length = tape.length := by
  induction tape generalizing before with
  | nil => exact ⟨[], by simp [evalLanesFrom], rfl⟩
  | cons cell cells ih =>
    let b := laneCellValue cell (fun w ↦ before.getD w false) before.length readers boost lane
    obtain ⟨tail, equal, len⟩ := ih (before ++ [b])
    refine ⟨b :: tail, ?_, by simp [len]⟩
    change evalLanesFrom readers boost lane cells (before ++ [b]) = before ++ b :: tail
    rw [equal]
    simp [List.append_assoc]

private theorem evalLanes_append (pre post : List Cell) (before : List Bool) (readers : List Nat)
    (boost : Bool) (lane : Fin 3) :
    evalLanesFrom readers boost lane (pre ++ post) before =
      evalLanesFrom readers boost lane post (evalLanesFrom readers boost lane pre before) := by
  induction pre generalizing before with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem evaluate_lane_length (tape : List Cell) (readers : List Nat) (boost : Bool) (lane : Fin 3) :
    (evaluateLane tape readers boost lane).length = tape.length := by
  obtain ⟨tail, equal, len⟩ := lane_extension tape [] readers boost lane
  simp [evaluateLane, equal, len]

theorem evaluate_lane_at {tape : List Cell} {i : Nat} {c : Cell} (atCell : tape[i]? = some c)
    (earlier : ∀ w ∈ cellInputs c, w < i) (readers : List Nat) (boost : Bool) (lane : Fin 3) :
    (evaluateLane tape readers boost lane).getD i false =
      laneCellValue c (fun w ↦ (evaluateLane tape readers boost lane).getD w false) i readers boost lane := by
  obtain ⟨pre, post, split, count⟩ := split_at tape i c atCell
  let current := evaluateLane pre readers boost lane
  let next := laneCellValue c (fun w ↦ current.getD w false) i readers boost lane
  have len : current.length = i := (evaluate_lane_length _ _ _ _).trans count
  obtain ⟨tail, after, _⟩ := lane_extension post (current ++ [next]) readers boost lane
  have all : evaluateLane tape readers boost lane = (current ++ [next]) ++ tail := by
    unfold evaluateLane
    rw [split, evalLanes_append]
    change evalLanesFrom readers boost lane (c :: post) current = _
    simp only [evalLanesFrom, len]
    exact after
  rw [all, List.getD_append _ _ _ _ (by simp [len]), getD_snoc_len _ _ _ _ len]
  apply lane_cell_congr
  intro wire owns
  have before : wire < current.length := (earlier wire owns).trans_eq len.symm
  symm
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ before]

def primaryCell (projection : Projection) (phases wire : Nat) : Cell :=
  if wire < 4 then .raw ([6, 0, 4, 0][wire]?.getD 0)
  else
    let (left, right) := projection.nodes[wire - 4]?.getD (0, 0)
    let isOr := phaseAt phases wire
    let a := physical phases left isOr
    let b := physical phases right isOr
    if isOr then .or a b else .and a b

def secondaryCell (projection : Projection) (phases wire : Nat) : Cell :=
  if (inverted projection phases).testBit wire then .not (2 * wire) else .raw 0

private theorem cells_eq_pairs (p : Projection) (phases : Nat) :
    cells p phases = (List.range 10).flatMap (fun w ↦ [primaryCell p phases w, secondaryCell p phases w]) := rfl

private theorem zip_pair_at {α β : Type} (first second : α → β) {items : List α} {i : Nat} {a : α}
    (chosen : items[i]? = some a) :
    ((items.flatMap fun x ↦ [first x, second x])[2 * i]? = some (first a)) ∧
    ((items.flatMap fun x ↦ [first x, second x])[2 * i + 1]? = some (second a)) := by
  induction items generalizing i with
  | nil => simp at chosen
  | cons x xs ih =>
    cases i with
    | zero =>
      have same : x = a := by simpa using chosen
      subst x
      simp
    | succ i =>
      have tail : xs[i]? = some a := by simpa using chosen
      obtain ⟨a, b⟩ := ih tail
      rw [Nat.mul_succ]
      exact ⟨a, b⟩

theorem cells_pair (p : Projection) (phases wire : Nat) (bound : wire < 10) :
    (cells p phases)[2 * wire]? = some (primaryCell p phases wire) ∧
    (cells p phases)[2 * wire + 1]? = some (secondaryCell p phases wire) := by
  rw [cells_eq_pairs]
  apply zip_pair_at
  simp [bound]

theorem cells_length (p : Projection) (phases : Nat) : (cells p phases).length = 20 := by
  rw [cells_eq_pairs]
  exact (show ∀ _a _b : Nat → Cell, ((List.range 10).flatMap (fun w ↦ [_a w, _b w])).length = 20 from by
    intros
    rfl) _ _

theorem cells_raw_small (p : Projection) (phases : Nat) : RawWordsSmall (cells p phases) := by
  intro w h
  rw [cells_eq_pairs] at h
  obtain ⟨wire, _, present⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with eq | eq
  · unfold primaryCell at eq
    split_ifs at eq with raw
    · cases eq
      exact (show ∀ j : Fin 4, ([6, 0, 4, 0][j.val]?.getD 0 : Nat) < 8 from by decide +kernel) ⟨wire, raw⟩
    · rcases ((p.nodes[wire - 4]?).getD (0, 0)) with ⟨l, r⟩
      simp only at eq
      split_ifs at eq
  · unfold secondaryCell at eq
    split_ifs at eq
    cases eq
    decide

theorem input_word_lane (wire : Fin 4) (lane : Fin 3) :
    (([6, 0, 4, 0] : List Nat)[wire.val]?.getD 0).testBit lane.val =
      (([0, 1, 5] : List Nat)[lane.val]?.getD 0).testBit wire.val := by
  exact (show ∀ (w : Fin 4) (l : Fin 3),
      (([6, 0, 4, 0] : List Nat)[w.val]?.getD 0).testBit l.val =
        (([0, 1, 5] : List Nat)[l.val]?.getD 0).testBit w.val from by decide +kernel) wire lane

private theorem physical_before (phases literal : Nat) (isOr : Bool) {wire : Nat} (early : literal / 2 < wire) :
    physical phases literal isOr < 2 * wire := by
  unfold physical
  dsimp only
  have bit : (((literal % 2 == 1) ^^ isOr ^^ phaseAt phases (literal / 2)).toNat) ≤ 1 := by
    cases ((literal % 2 == 1) ^^ isOr ^^ phaseAt phases (literal / 2)) <;> decide
  omega

theorem cells_inputs_before {p : Projection} {phases index : Nat} (ok : Admissible p phases)
    {cell : Cell} (entry : (cells p phases)[index]? = some cell) :
    ∀ wire ∈ cellInputs cell, wire < index := by
  have bound : index < 20 := by simpa [cells_length] using (List.getElem?_eq_some_iff.mp entry).1
  let base := index / 2
  obtain ⟨even, odd⟩ := cells_pair p phases base (by unfold base; omega)
  by_cases primary : index % 2 = 0
  · have place : index = 2 * base := by unfold base; omega
    rw [place, even] at entry
    have same := Option.some.inj entry
    rw [← same, place]
    by_cases initial : base < 4
    · simp [primaryCell, initial, cellInputs]
    have later : base - 4 < p.nodes.length := by rw [ok.length]; unfold base; omega
    let pair := p.nodes[base - 4]'later
    have present : p.nodes[base - 4]? = some (pair.1, pair.2) := by
      rw [List.getElem?_eq_getElem later]
    obtain ⟨before, right⟩ := ok.ordered _ _ _ present
    have rightBefore : pair.2 / 2 < base := by omega
    have leftBefore : pair.1 / 2 < base := before.trans rightBefore
    unfold primaryCell
    rw [ite_eq_right initial, present]
    simp only [Option.getD_some]
    split_ifs
    all_goals
      intro wire reads
      simp only [cellInputs, List.mem_cons, List.not_mem_nil, or_false] at reads
      rcases reads with rfl | rfl
      · exact physical_before _ _ _ leftBefore
      · exact physical_before _ _ _ rightBefore
  · have place : index = 2 * base + 1 := by unfold base; omega
    rw [place, odd] at entry
    have same := Option.some.inj entry
    rw [← same, place]
    unfold secondaryCell
    split_ifs
    · simp [cellInputs]
    · simp [cellInputs]

def slotSource : Cell → Nat → Option Nat
  | .raw _, _ => none
  | .and a _, 0 | .or a _, 0 | .not a, 0 => some a
  | .and _ b, 1 | .or _ b, 1 => some b
  | _, _ => none

theorem slot_mem {tape : List Cell} {out address index slot : Nat} {cell : Cell}
    (atCell : tape[index]? = some cell) (reads : slotSource cell slot = some address) :
    2 * index + slot ∈ readerSlots tape out address := by
  unfold readerSlots
  apply List.mem_append_left
  have onTape : (cell, index) ∈ tape.zipIdx :=
    List.mem_iff_getElem?.mpr ⟨index, by simp [List.getElem?_zipIdx, atCell]⟩
  refine List.mem_flatMap.mpr ⟨_, onTape, ?_⟩
  cases cell <;> cases slot
  all_goals
    simp [slotSource] at reads
    try rw [reads]
    try simp
  all_goals
    rename_i slot
    cases slot <;> simp [slotSource] at reads
    try rw [reads]
    simp

theorem output_slot_mem (tape : List Cell) (out : Nat) : 40 ∈ readerSlots tape out out := by
  unfold readerSlots
  apply List.mem_append_right
  simp

theorem filter_mem_subsets (xs : List Nat) (select : Nat → Bool) :
    xs.filter select ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    cases chosen : select x with
    | false => exact List.mem_append_left _ (by simpa [chosen] using ih)
    | true =>
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨xs.filter select, ih, by simp [chosen]⟩

end L126597.ZeroInsertion

namespace L126597.ZeroInsertion

open PEqualNP.CircuitLowerBounds

inductive CellRep (addr : Nat → Nat) : Gate → Cell → Prop
  | andDirect (a b : Nat) : CellRep addr ⟨.and, [a, b]⟩ (.and (addr a) (addr b))
  | andSwap (a b : Nat) : CellRep addr ⟨.and, [a, b]⟩ (.and (addr b) (addr a))
  | orDirect (a b : Nat) : CellRep addr ⟨.or, [a, b]⟩ (.or (addr a) (addr b))
  | orSwap (a b : Nat) : CellRep addr ⟨.or, [a, b]⟩ (.or (addr b) (addr a))
  | not (a : Nat) : CellRep addr ⟨.not, [a]⟩ (.not (addr a))

structure TapeModel (C : Circuit) (p : Projection) (phases : Nat) (addr : Nat → Nat) : Prop where
  addressBound : ∀ i < 4 + C.gates.length, addr i < 20
  addressInjective : ∀ {a b}, a < 4 + C.gates.length → b < 4 + C.gates.length → addr a = addr b → a = b
  raw : ∀ i < 4, addr i = 2 * i
  gate : ∀ j g, C.gates[j]? = some g →
    ∃ cell, (cells p phases)[addr (4 + j)]? = some cell ∧ CellRep addr g cell
  output : addr C.output = ZeroInsertion.output p phases

end L126597.ZeroInsertion

namespace L126597.ZeroInsertion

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

private def f0 : (Fin 4 → Bool) → Bool := Cofactors.f4 false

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
    (size : (pre ++ [last]).length = 8) :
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
  · rcases L126597.Leaf8.last_gate_binary least size with h | h <;> simp_all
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
    ((List.range 10).filter bits.testBit).length ≤ 2 := by
  let needed := (List.range 10).filter bits.testBit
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
    (size : C.gates.length = 8) (last : C.output = 11) :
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
  obtain ⟨s, tracks, eq⟩ := final_tracks preLeast (total ▸ size)
  exact ⟨s, by simpa only [total, ← length] using tracks, outEq ▸ eq⟩

private theorem assemble_admissible {C : Circuit} {s : Stage} (least : Least 4 f0 C.gates C.output)
    (size : C.gates.length = 8) (last : C.output = 11)
    (tracks : Tracks C.gates C.gates.length s)
    (address : s.wire C.output = addressOf (3 + s.nodes.length) false) :
    let p : Projection := ⟨phaseAt s.phases 9, s.nodes⟩
    Admissible p s.phases ∧ output p s.phases = s.wire C.output := by
  obtain ⟨binaryCount, notCount⟩ := L126597.Leaf8.exact_gate_counts least size
  have length : s.nodes.length = 6 := by simpa using tracks.binaryCount.trans (by simpa using binaryCount)
  have inversions : s.wires.countP signOf = 2 := by simpa using tracks.notCount.trans (by simpa using notCount)
  let p : Projection := ⟨phaseAt s.phases 9, s.nodes⟩
  have resultAddress : output p s.phases = s.wire C.output := by
    rw [address, length]
    change physical s.phases (addressOf 9 (phaseAt s.phases 9)) false = addressOf 9 false
    rw [physical_address, base_address, sign_address]
    cases phaseAt s.phases 9 <;> rfl
  have existsOutput : output p s.phases ∈ s.wires := by
    rw [resultAddress]
    apply some_wire_mem
    rw [tracks.size, size, last]
    decide
  have correct (x : Fin 4 → Bool) : evalAig p x = s.value x C.output := by
    unfold evalAig Stage.value physicalValue
    rw [← resultAddress]
    change readLiteral (aigSignals s.nodes x) (2 * (3 + s.nodes.length) + p.flip.toNat) =
      readLiteral (aigSignals s.nodes x) (physical s.phases (physical s.phases (18 + p.flip.toNat) false) false)
    rw [physical_involutive, length]
  refine ⟨⟨length, ?_, ?_, invert_budget (inverted_backed tracks p.flip existsOutput) (by omega), ?_⟩,
    resultAddress⟩
  · intro j a b gate
    exact tracks.ordered j (a, b) gate
  · simpa [length] using tracks.phaseRange
  · intro x
    rw [correct, tracks.eval C.output (by omega : C.output < 4 + C.gates.length) x]
    exact least.hev x

theorem admissible_of_minimum {C : Circuit} (least : Least 4 (Cofactors.f4 false) C.gates C.output)
    (size : C.gates.length = 8) (last : C.output = 11) :
    ∃ (p : Projection) (phases : Nat), Admissible p phases ∧ (output p phases) % 2 = 0 := by
  obtain ⟨s, tracks, address⟩ := stage_of_minimum least size last
  obtain ⟨valid, eq⟩ := assemble_admissible least size last tracks address
  refine ⟨⟨phaseAt s.phases 9, s.nodes⟩, s.phases, valid, ?_⟩
  rw [eq, address]
  simp [addressOf]

private theorem gate_eq {g : Gate} {tag : GateOp} {inputs : List Nat}
    (op : g.op = tag) (ins : g.inputs = inputs) : g = ⟨tag, inputs⟩ := by
  cases g
  simp_all

private theorem image_cell {gs : List Gate} {out i : Nat} {s : Stage} {g : Gate}
    (least : Least 4 f0 gs out) (tracks : Tracks gs gs.length s)
    (size : s.nodes.length = 6) (positiveOut : signOf (s.wire out) = false)
    (hg : gs[i]? = some g) (flip : Bool) :
    let p : Projection := ⟨flip, s.nodes⟩
    ∃ cell, (cells p s.phases)[s.wire (4 + i)]? = some cell ∧ CellRep s.wire g cell := by
  let p : Projection := ⟨flip, s.nodes⟩
  change ∃ cell, (cells p s.phases)[s.wire (4 + i)]? = some cell ∧ CellRep s.wire g cell
  have index := (List.getElem?_eq_some_iff.mp hg).1
  rcases tracks.images i index g hg with
    ⟨input, op, ins, direct, result⟩ | ⟨j, pair, a, b, isOr, op, ins, result, node, phase, reads⟩
  · let wire := baseOf (s.wire input)
    have before := (least.hcl i g hg).lt input (by simp [ins])
    have baseBound : wire < 10 := by
      have h := tracks.bound input (by omega : input < 4 + gs.length)
      simpa [wire, size] using h
    have source : s.wire input = 2 * wire := by
      have h := address_split (s.wire input)
      rw [direct] at h
      exact h.symm
    have target : s.wire (4 + i) = 2 * wire + 1 := by
      rw [result]
      simp [opposite, direct, addressOf, wire, Bool.toNat]
    have negative : signOf (s.wire (4 + i)) = true := by
      simp only [result, sign_opposite, direct, Bool.not_false]
    have marked := used_inverse least tracks positiveOut (i := 4 + i) (by omega) negative flip
    rw [result, base_opposite] at marked
    change (inverted p s.phases).testBit wire = true at marked
    refine ⟨.not (s.wire input), ?_, ?_⟩
    · rw [target, source]
      simpa only [secondaryCell, marked, ite_true] using (cells_pair p s.phases wire baseBound).2
    · rw [gate_eq op ins]
      exact .not input
  · have nodeIndex := (List.getElem?_eq_some_iff.mp node).1
    have baseBound : 4 + j < 10 := by omega
    have cellEq : primaryCell p s.phases (4 + j) =
        if isOr then .or (physical s.phases pair.1 isOr) (physical s.phases pair.2 isOr)
        else .and (physical s.phases pair.1 isOr) (physical s.phases pair.2 isOr) := by
      rcases pair with ⟨left, right⟩
      simp [primaryCell, p, show ¬4 + j < 4 by omega, show 4 + j - 4 = j by omega, node, phase]
    have entry := (cells_pair p s.phases (4 + j) baseBound).1
    rw [cellEq] at entry
    rw [result]
    change ∃ cell, (cells p s.phases)[2 * (4 + j)]? = some cell ∧ CellRep s.wire g cell
    rcases reads with ⟨left, right⟩ | ⟨left, right⟩
    · rw [left, right] at entry
      rw [gate_eq op ins]
      cases isOr
      · exact ⟨_, entry, .andDirect a b⟩
      · exact ⟨_, entry, .orDirect a b⟩
    · rw [left, right] at entry
      rw [gate_eq op ins]
      cases isOr
      · exact ⟨_, entry, .andSwap a b⟩
      · exact ⟨_, entry, .orSwap a b⟩

theorem tape_of_minimum {C : Circuit} (least : Least 4 (Cofactors.f4 false) C.gates C.output)
    (size : C.gates.length = 8) (last : C.output = 11) :
    ∃ p phases addr, Admissible p phases ∧ TapeModel C p phases addr ∧ (output p phases) % 2 = 0 := by
  obtain ⟨s, tracks, address⟩ := stage_of_minimum least size last
  obtain ⟨valid, eq⟩ := assemble_admissible least size last tracks address
  let p : Projection := ⟨phaseAt s.phases 9, s.nodes⟩
  have count : s.nodes.length = 6 := valid.length
  have positive : signOf (s.wire C.output) = false := by rw [address, sign_address]
  refine ⟨p, s.phases, s.wire, valid, ⟨?_, ?_, ?_, ?_, eq.symm⟩, ?_⟩
  · intro i inside
    have bound := tracks.bound i inside
    change s.wire i / 2 < 4 + s.nodes.length at bound
    omega
  · exact addresses_injective least tracks
  · intro i raw
    exact tracks.raw i raw
  · intro j g entry
    exact image_cell least tracks count positive entry p.flip
  · rw [eq, address]
    simp [addressOf]

end L126597.ZeroInsertion

namespace L126597.ZeroInsertion

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport
open L126597.ReaderPath (spliceInput spliceGate spliceGates splice_clean spliceEval)

private def portsAt (target index : Nat) (cell : Cell) : List Nat :=
  [0, 1].filterMap fun offset ↦
    if slotSource cell offset == some target then some (2 * index + offset) else none

private theorem ports_spec {target index id : Nat} {cell : Cell} :
    id ∈ portsAt target index cell ↔
      ∃ offset < 2, id = 2 * index + offset ∧ slotSource cell offset = some target := by
  constructor
  · intro h
    obtain ⟨offset, slot, eq⟩ := List.mem_filterMap.mp h
    have small : offset < 2 := by simp at slot; omega
    split_ifs at eq with found
    exact ⟨offset, small, (Option.some.inj eq).symm, beq_iff_eq.mp found⟩
  · rintro ⟨offset, small, eq, same⟩
    have slot : offset ∈ ([0, 1] : List Nat) := by
      simp
      omega
    apply List.mem_filterMap.mpr
    exact ⟨offset, slot, by simp [same, eq]⟩

private theorem readerSlots_specs (tape : List Cell) (out target : Nat) :
    readerSlots tape out target =
      (tape.zipIdx.flatMap fun entry ↦ portsAt target entry.2 entry.1) ++
        (if target = out then [40] else []) := by
  unfold readerSlots
  dsimp only
  have atCell (cell : Cell) (i : Nat) :
      (match cell with
      | .raw _ => []
      | .and a b | .or a b =>
        (if target == a then [2 * i] else []) ++ (if target == b then [2 * i + 1] else [])
      | .not a => if target == a then [2 * i] else []) = portsAt target i cell := by
    cases cell with
    | raw value => rfl
    | and a b | or a b =>
      by_cases left : target = a
      · subst a
        by_cases right : target = b
        · subst b
          simp [portsAt, slotSource]
        · simp [portsAt, slotSource, right, Ne.symm right]
      · by_cases right : target = b
        · subst b
          simp [portsAt, slotSource, left, Ne.symm left]
        · simp [portsAt, slotSource, left, right, Ne.symm left, Ne.symm right]
    | not a =>
      by_cases left : target = a
      · subst a
        simp [portsAt, slotSource]
      · simp [portsAt, slotSource, left, Ne.symm left]
  apply congrArg₂ List.append
  · apply congrArg (fun f : Cell × Nat → List Nat => tape.zipIdx.flatMap f)
    funext entry
    rcases entry with ⟨cell, i⟩
    exact atCell cell i
  · simp

private theorem entry_of_indexed {tape : List Cell} {cell : Cell} {index : Nat}
    (atIndex : (cell, index) ∈ tape.zipIdx) : tape[index]? = some cell := by
  obtain ⟨j, read⟩ := List.mem_iff_getElem?.mp atIndex
  cases h : tape[j]? with
  | none => simp [List.getElem?_zipIdx, h] at read
  | some c =>
    have same : c = cell ∧ j = index := by simpa [List.getElem?_zipIdx, h] using read
    obtain ⟨rfl, rfl⟩ := same
    exact h

private theorem slot_exact {tape : List Cell} {out target index slot : Nat} {cell : Cell}
    (atCell : tape[index]? = some cell) (within : index < 20) (valid : slot < 2) :
    2 * index + slot ∈ readerSlots tape out target ↔ slotSource cell slot = some target := by
  refine ⟨?_, slot_mem atCell⟩
  intro member
  rw [readerSlots_specs] at member
  rcases List.mem_append.mp member with found | found
  · obtain ⟨⟨other, i⟩, atI, onPort⟩ := List.mem_flatMap.mp found
    obtain ⟨offset, small, eq, same⟩ := ports_spec.mp onPort
    have ieq : i = index := by omega
    have req : offset = slot := by omega
    have otherCell := entry_of_indexed atI
    rw [ieq, atCell] at otherCell
    simpa [req, ← Option.some.inj otherCell] using same
  · by_cases eq : target = out
    · have contradiction : 2 * index + slot = 40 := by simpa [eq] using found
      omega
    · simp [eq] at found

private theorem output_slot_exact {tape : List Cell} {out target : Nat} (finite : tape.length ≤ 20) :
    40 ∈ readerSlots tape out target ↔ target = out := by
  refine ⟨?_, ?_⟩
  · intro member
    rw [readerSlots_specs] at member
    rcases List.mem_append.mp member with found | found
    · obtain ⟨⟨c, i⟩, indexed, port⟩ := List.mem_flatMap.mp found
      have inRange := (List.getElem?_eq_some_iff.mp (entry_of_indexed indexed)).1
      obtain ⟨offset, small, eq, _⟩ := ports_spec.mp port
      omega
    · by_contra unequal
      simp [unequal] at found
  · rintro rfl
    exact output_slot_mem _ _

private def markedSlots (C : Circuit) (addr : Nat → Nat) (mark : Nat → Bool) (markOutput : Bool) :
    List Nat :=
  ((List.range C.gates.length).filter mark).flatMap
    (fun j ↦ [2 * addr (4 + j), 2 * addr (4 + j) + 1]) ++
    (if markOutput then [40] else [])

def spliceReaders (C : Circuit) (p : Projection) (phases : Nat) (addr : Nat → Nat)
    (source : Nat) (mark : Nat → Bool) (markOutput : Bool) : List Nat :=
  (readerSlots (cells p phases) (output p phases) (addr source)).filter (markedSlots C addr mark markOutput).contains

private theorem marked_slot_exact {C : Circuit} {p : Projection} {phases j slot : Nat}
    {addr : Nat → Nat} (model : TapeModel C p phases addr) (gateBound : j < C.gates.length)
    (port : slot < 2) (mark : Nat → Bool) (markOutput : Bool) :
    2 * addr (4 + j) + slot ∈ markedSlots C addr mark markOutput ↔ mark j = true := by
  have physical := model.addressBound (4 + j) (by omega)
  constructor
  · intro member
    unfold markedSlots at member
    rcases List.mem_append.mp member with gates | result
    · obtain ⟨k, selected, whereSlot⟩ := List.mem_flatMap.mp gates
      obtain ⟨kBound, picked⟩ : k < C.gates.length ∧ mark k = true := by simpa using selected
      simp only [List.mem_cons, List.not_mem_nil, or_false] at whereSlot
      have equalAddr : addr (4 + j) = addr (4 + k) := by rcases whereSlot with h | h <;> omega
      have eq := model.addressInjective (by omega) (by omega) equalAddr
      obtain rfl : j = k := by omega
      exact picked
    · cases markOutput <;> simp at result
      omega
  · intro marked
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨j, by simp [gateBound, marked], ?_⟩
    have may : slot = 0 ∨ slot = 1 := by omega
    rcases may with rfl | rfl <;> simp

private theorem marked_result_exact {C : Circuit} {p : Projection} {phases : Nat} {addr : Nat → Nat}
    (model : TapeModel C p phases addr) (marks : Nat → Bool) (markOutput : Bool) :
    40 ∈ markedSlots C addr marks markOutput ↔ markOutput = true := by
  unfold markedSlots
  constructor
  · intro member
    rcases List.mem_append.mp member with found | tail
    · obtain ⟨j, picked, slot⟩ := List.mem_flatMap.mp found
      have jBound : j < C.gates.length := List.mem_range.mp (List.mem_filter.mp picked).1
      have inTape := model.addressBound (4 + j) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at slot
      rcases slot with equal | equal <;> omega
    · cases markOutput <;> simp_all
  · intro marked
    apply List.mem_append_right
    simp [marked]

private theorem splice_reader_bit {C : Circuit} {p : Projection} {phases j slot source w : Nat}
    {addr : Nat → Nat} (model : TapeModel C p phases addr) {cell : Cell}
    (atCell : (cells p phases)[addr (4 + j)]? = some cell) (read : slotSource cell slot = some (addr w))
    (jBound : j < C.gates.length) (wBound : w < 4 + C.gates.length)
    (sourceBound : source < 4 + C.gates.length) (port : slot < 2) (marks : Nat → Bool) (markOutput : Bool) :
    (spliceReaders C p phases addr source marks markOutput).contains (2 * addr (4 + j) + slot) =
      (marks j && w == source) := by
  have addrBound := model.addressBound (4 + j) (by omega)
  have addrEq : addr w = addr source ↔ w = source :=
    ⟨model.addressInjective wBound sourceBound, congrArg addr⟩
  apply Bool.eq_iff_iff.mpr
  simp [spliceReaders, List.mem_filter, slot_exact atCell addrBound port,
    read, marked_slot_exact model jBound port marks markOutput, addrEq, and_comm]

private theorem splice_result_bit {C : Circuit} {p : Projection} {phases source : Nat} {addr : Nat → Nat}
    (model : TapeModel C p phases addr) (marks : Nat → Bool) (markOutput : Bool)
    (outputMark : markOutput = true → C.output = source) :
    (spliceReaders C p phases addr source marks markOutput).contains 40 = markOutput := by
  apply Bool.eq_iff_iff.mpr
  have finite : (cells p phases).length ≤ 20 := by rw [cells_length]
  simp only [spliceReaders, List.contains_iff_mem, List.mem_filter,
    output_slot_exact finite, marked_result_exact model]
  exact ⟨And.right, fun h ↦ ⟨by rw [← model.output, outputMark h], h⟩⟩

private theorem not_raw_image {addr : Nat → Nat} {g : Gate} {w : Nat} :
    ¬ CellRep addr g (.raw w) := by
  intro rep
  cases rep

theorem model_available {C : Circuit} {p : Projection} {phases : Nat} {addr : Nat → Nat}
    (model : TapeModel C p phases addr) {wire : Nat} (bound : wire < 4 + C.gates.length) :
    addr wire ∈ available (inverted p phases) := by
  have onTape := model.addressBound wire bound
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr onTape, ?_⟩
  by_cases even : addr wire % 2 = 0
  · simp [even]
  have notRaw : ¬ wire < 4 := by
    intro input
    apply even
    rw [model.raw wire input]
    omega
  obtain ⟨j, rfl⟩ : ∃ j, wire = 4 + j := ⟨wire - 4, by omega⟩
  have jBound : j < C.gates.length := by omega
  let g := C.gates[j]'jBound
  obtain ⟨c, hc, rep⟩ := model.gate j g (List.getElem?_eq_getElem jBound)
  have cellIndex : addr (4 + j) = 2 * (addr (4 + j) / 2) + 1 := by omega
  have atPair := (cells_pair p phases (addr (4 + j) / 2) (by omega)).2
  rw [← cellIndex, hc] at atPair
  have used : (inverted p phases).testBit (addr (4 + j) / 2) = true := by
    by_contra! notUsed
    have eq : c = Cell.raw 0 := by
      simpa [secondaryCell, notUsed] using Option.some.inj atPair
    rw [eq] at rep
    exact not_raw_image rep
  simp [used]

def tapeInput (lane : Fin 3) (wire : Fin 4) : Bool :=
  (([0, 1, 5] : List Nat)[lane.val]?.getD 0).testBit wire.val

private def replaceValue (logical : Nat → Bool) (source : Nat) (replace : Bool) (boost : Bool) (wire : Nat) :
    Bool := if replace && wire == source then boost else logical wire

private theorem correct_cell {addr : Nat → Nat} {g : Gate} {cell : Cell} (rep : CellRep addr g cell)
    (index : Nat) (tapeRead operands : Nat → Bool) (readers : List Nat) (new : Bool) (lane : Fin 3)
    (same : ∀ offset < 2, ∀ wire ∈ g.inputs, slotSource cell offset = some (addr wire) →
      (if readers.contains (2 * index + offset) then new else tapeRead (addr wire)) = operands wire) :
    laneCellValue cell tapeRead index readers new lane = g.op.eval (g.inputs.map operands) := by
  cases rep with
  | andDirect a b =>
    simpa [laneCellValue, GateOp.eval] using
      congrArg₂ (· && ·) (same 0 (by decide) a (by simp) rfl) (same 1 (by decide) b (by simp) rfl)
  | andSwap a b =>
    simpa [laneCellValue, GateOp.eval, Bool.and_comm] using
      congrArg₂ (· && ·) (same 0 (by decide) b (by simp) rfl) (same 1 (by decide) a (by simp) rfl)
  | orDirect a b =>
    simpa [laneCellValue, GateOp.eval] using
      congrArg₂ (· || ·) (same 0 (by decide) a (by simp) rfl) (same 1 (by decide) b (by simp) rfl)
  | orSwap a b =>
    simpa [laneCellValue, GateOp.eval, Bool.or_comm] using
      congrArg₂ (· || ·) (same 0 (by decide) b (by simp) rfl) (same 1 (by decide) a (by simp) rfl)
  | not a =>
    simpa [laneCellValue, GateOp.eval] using
      congrArg (! ·) (same 0 (by decide) a (by simp) rfl)

private theorem logical_matches_tape {C : Circuit} {p : Projection} {phases source : Nat} {addr : Nat → Nat}
    (model : TapeModel C p phases addr) (ok : Admissible p phases) (clean : CleanL 4 C.gates)
    (sourceBound : source < 4 + C.gates.length) (marks : Nat → Bool) (markOutput new : Bool)
    (lane : Fin 3) (logical : Nat → Bool)
    (inputs : ∀ w (raw : w < 4), logical w = tapeInput lane ⟨w, raw⟩)
    (gates : ∀ j g, C.gates[j]? = some g →
      logical (4 + j) = g.op.eval (g.inputs.map (replaceValue logical source (marks j) new))) :
    ∀ w < 4 + C.gates.length,
      (evaluateLane (cells p phases) (spliceReaders C p phases addr source marks markOutput) new lane).getD
        (addr w) false = logical w := by
  intro wire inRange
  induction wire using Nat.strong_induction_on with
  | ind wire ih =>
    by_cases input : wire < 4
    · have atRaw : (cells p phases)[addr wire]? = some (.raw ([6, 0, 4, 0][wire]?.getD 0)) := by
        rw [model.raw wire input]
        simpa [primaryCell, input] using (cells_pair p phases wire (by omega)).1
      rw [evaluate_lane_at atRaw (cells_inputs_before ok atRaw), inputs wire input]
      exact input_word_lane ⟨wire, input⟩ lane
    obtain ⟨j, rfl⟩ : ∃ j, wire = 4 + j := ⟨wire - 4, by omega⟩
    have jBound : j < C.gates.length := by omega
    let g := C.gates[j]'jBound
    have hg : C.gates[j]? = some g := List.getElem?_eq_getElem jBound
    obtain ⟨cell, placed, rep⟩ := model.gate j g hg
    rw [evaluate_lane_at placed (cells_inputs_before ok placed), gates j g hg]
    apply correct_cell rep
    intro offset port w hmem read
    have early := (clean j g hg).lt w hmem
    have wBound : w < 4 + C.gates.length := by omega
    rw [splice_reader_bit model placed read jBound wBound sourceBound port marks markOutput]
    unfold replaceValue
    split_ifs
    · rfl
    · exact ih w early wBound

set_option maxHeartbeats 1000000 in
private theorem original_lane {C : Circuit} {p : Projection} {phases : Nat} {addr : Nat → Nat}
    (model : TapeModel C p phases addr) (ok : Admissible p phases) (clean : CleanL 4 C.gates)
    {wire : Nat} (wireBound : wire < 4 + C.gates.length) (lane : Fin 3) :
    (observed (evaluate (cells p phases) [] 0) (addr wire)).testBit lane.val =
      vl C.gates (tapeInput lane) wire := by
  have whereWire := model.addressBound wire wireBound
  rw [observed, ite_eq_right (by simp; omega), evaluate_word_lane (cells_raw_small p phases) _ _ (by decide)]
  let logical := vl C.gates (tapeInput lane)
  have noChange : replaceValue logical wire false false = logical := by
    funext i
    simp [replaceValue]
  have lanes := logical_matches_tape (source := wire) model ok clean wireBound (fun _ ↦ false) false false lane
    logical (fun w raw ↦ vl_input C.gates _ w raw) (by
      intro j g hg
      rw [noChange]
      exact vl_gate C.gates clean (tapeInput lane) j g hg)
  have empty : markedSlots C addr (fun _ ↦ false) false = [] := by simp [markedSlots]
  have noReaders : spliceReaders C p phases addr wire (fun _ ↦ false) false = [] := by
    unfold spliceReaders
    rw [empty]
    simp
  simpa only [noReaders, Nat.zero_testBit] using lanes wire wireBound

private theorem spliced_lane {C : Circuit} {p : Projection} {phases source : Nat} {addr : Nat → Nat}
    (model : TapeModel C p phases addr) (ok : Admissible p phases) (clean : CleanL 4 C.gates)
    (sourceBound : source < 4 + C.gates.length) (marks : Nat → Bool) (markOutput boost : Bool)
    (lane : Fin 3) {wire : Nat} (wireBound : wire < 4 + C.gates.length) :
    (evaluateLane (cells p phases) (spliceReaders C p phases addr source marks markOutput) boost lane).getD
      (addr wire) false = vl (spliceGates C.gates source marks) (Fin.insertNth 0 boost (tapeInput lane)) (wire + 1) := by
  let high := spliceGates C.gates source marks
  let x : Fin 5 → Bool := Fin.insertNth 0 boost (tapeInput lane)
  let logical (w : Nat) := vl high x (w + 1)
  have legal := splice_clean clean source marks
  refine logical_matches_tape model ok clean sourceBound marks markOutput boost lane logical ?_ ?_ wire wireBound
  · intro w raw
    change vl high x (w + 1) = _
    rw [vl_input high x (w + 1) (by omega)]
    have eq : (⟨w + 1, by omega⟩ : Fin 5) = (⟨w, raw⟩ : Fin 4).succ := Fin.ext rfl
    rw [eq]
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) (0 : Fin 5) boost (tapeInput lane) ⟨w, raw⟩
  · intro j g hg
    have onHigh : high[j]? = some (spliceGate (marks j) source g) := by simp [high, spliceGates, hg]
    change vl high x (4 + j + 1) = _
    rw [show 4 + j + 1 = 5 + j by omega, vl_gate high legal x j _ onHigh]
    simp only [spliceGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro w _
    change vl high x (spliceInput (marks j) source w) = replaceValue logical source (marks j) boost w
    unfold spliceInput replaceValue
    split_ifs
    · rw [vl_input high x 0 (by decide)]
      exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) (0 : Fin 5) boost (tapeInput lane)
    · rfl

theorem splice_matches_tape {C : Circuit} {p : Projection} {phases a b : Nat} {addr : Nat → Nat}
    (model : TapeModel C p phases addr) (ok : Admissible p phases) (clean : CleanL 4 C.gates)
    (outBound : C.output < 4 + C.gates.length) (aBound : a < 4 + C.gates.length)
    (bBound : b < 4 + C.gates.length) (marks : Nat → Bool) (markOutput : Bool)
    (outputMark : markOutput = true → C.output = b) :
    ∃ readers ∈ subsets (readerSlots (cells p phases) (output p phases) (addr b)),
      ∀ lane : Fin 3,
        (cutValue (cells p phases) (output p phases) (evaluate (cells p phases) [] 0)
          (addr a) (addr b) readers).testBit lane.val =
        spliceEval C.gates C.output a b marks markOutput (tapeInput lane) := by
  let readers := spliceReaders C p phases addr b marks markOutput
  refine ⟨readers, filter_mem_subsets _ _, ?_⟩
  intro lane
  rw [cut_value_lane (cells_raw_small p phases), original_lane model ok clean aBound, original_lane model ok clean bBound]
  let boost := vl C.gates (tapeInput lane) a || vl C.gates (tapeInput lane) b
  change cutLane (cells p phases) (output p phases) boost readers lane = _
  have mark := splice_result_bit model marks markOutput outputMark
  unfold cutLane spliceEval
  change (if readers.contains 40 then boost else _) =
    vl (spliceGates C.gates b marks) (Fin.insertNth 0 boost (tapeInput lane))
      (if markOutput then 0 else C.output + 1)
  rw [show readers.contains 40 = markOutput from mark]
  cases markOutput
  · simp only [Bool.false_eq_true, ite_false]
    rw [← model.output]
    exact spliced_lane model ok clean bBound marks false boost lane outBound
  · simp only [ite_true]
    rw [vl_input _ _ 0 (by decide)]
    exact (Fin.insertNth_apply_same (α := fun _ ↦ Bool) (0 : Fin 5) boost (tapeInput lane)).symm

private theorem cut_value_small (tape : List Cell) (out old a b : Nat) (readers : List Nat) :
    cutValue tape out old a b readers < 8 := by
  have bitWord (w : Nat) : observed old w < 8 := by
    unfold observed
    split_ifs
    · decide
    · exact wordAt_small old w
  unfold cutValue cutOutput
  split_ifs
  · exact Nat.or_lt_two_pow (n := 3) (bitWord a) (bitWord b)
  · exact wordAt_small _ _

theorem excluded_splice {C : Circuit} {p : Projection} {phases a b : Nat} {addr : Nat → Nat}
    (model : TapeModel C p phases addr) (ok : Admissible p phases) (clean : CleanL 4 C.gates)
    (outBound : C.output < 4 + C.gates.length) (aBound : a < 4 + C.gates.length)
    (bBound : b < 4 + C.gates.length) (marks : Nat → Bool) (markOutput : Bool)
    (outputMark : markOutput = true → C.output = b) (excluded : excludeProjection p = true)
    (target : ∀ lane : Fin 3,
      spliceEval C.gates C.output a b marks markOutput (tapeInput lane) = (2 : Nat).testBit lane.val) : False := by
  obtain ⟨readers, allowed, values⟩ := splice_matches_tape model ok clean outBound aBound bBound marks markOutput outputMark
  let actual := cutValue (cells p phases) (output p phases) (evaluate (cells p phases) [] 0) (addr a) (addr b) readers
  have small : actual < 8 := cut_value_small _ _ _ _ _ _
  have check : ∀ w : Fin 8, (∀ lane : Fin 3, w.val.testBit lane.val = (2 : Nat).testBit lane.val) → w.val = 2 := by
    decide +kernel
  have eq := check ⟨actual, small⟩ (fun lane ↦ (values lane).trans (target lane))
  exact phase_excluded excluded ok.phaseRange ok.budget (model_available model bBound)
    (List.mem_append_left _ (model_available model aBound)) allowed eq

end L126597.ZeroInsertion

namespace L126597.ZeroInsertion

def candidate0 : Projection := ⟨false, [(0, 3), (0, 7), (4, 9), (7, 13), (11, 12), (15, 17)]⟩
def candidate1 : Projection := ⟨false, [(1, 4), (2, 4), (6, 10), (7, 11), (13, 15), (9, 16)]⟩
def candidate2 : Projection := ⟨false, [(1, 4), (2, 4), (7, 11), (6, 10), (9, 13), (15, 16)]⟩
def candidate3 : Projection := ⟨false, [(1, 4), (2, 4), (7, 11), (6, 10), (13, 15), (9, 16)]⟩
def candidate4 : Projection := ⟨false, [(2, 4), (6, 8), (1, 4), (11, 13), (7, 9), (14, 17)]⟩
def candidate5 : Projection := ⟨false, [(2, 4), (1, 4), (6, 8), (11, 13), (7, 9), (14, 17)]⟩
def candidate6 : Projection := ⟨false, [(0, 7), (0, 3), (4, 11), (7, 13), (9, 12), (15, 17)]⟩
def candidate7 : Projection := ⟨false, [(0, 3), (4, 9), (0, 7), (10, 13), (7, 11), (15, 17)]⟩
def candidate8 : Projection := ⟨false, [(2, 6), (2, 4), (0, 9), (4, 13), (7, 11), (15, 17)]⟩
def candidate9 : Projection := ⟨false, [(2, 4), (2, 6), (0, 11), (4, 13), (7, 9), (15, 17)]⟩
def candidate10 : Projection := ⟨false, [(2, 4), (2, 6), (0, 11), (7, 9), (4, 13), (15, 17)]⟩
def candidate11 : Projection := ⟨false, [(2, 4), (6, 8), (1, 4), (7, 9), (11, 13), (15, 16)]⟩
def candidate12 : Projection := ⟨false, [(2, 4), (7, 9), (1, 4), (6, 8), (11, 13), (15, 16)]⟩
def candidate13 : Projection := ⟨false, [(2, 4), (7, 9), (1, 4), (6, 8), (11, 15), (13, 16)]⟩
def candidate14 : Projection := ⟨false, [(2, 4), (6, 8), (1, 4), (7, 9), (11, 15), (13, 16)]⟩
def candidate15 : Projection := ⟨false, [(2, 4), (6, 8), (1, 4), (7, 9), (13, 15), (11, 16)]⟩
def candidate16 : Projection := ⟨false, [(2, 4), (7, 9), (1, 4), (6, 8), (13, 15), (11, 16)]⟩
def candidate17 : Projection := ⟨false, [(2, 4), (1, 4), (7, 9), (6, 8), (13, 15), (11, 16)]⟩
def candidate18 : Projection := ⟨false, [(2, 4), (7, 9), (6, 8), (1, 4), (13, 15), (11, 16)]⟩
def candidate19 : Projection := ⟨false, [(2, 4), (6, 8), (7, 9), (1, 4), (13, 15), (11, 16)]⟩
def candidate20 : Projection := ⟨false, [(2, 4), (1, 4), (6, 8), (7, 9), (13, 15), (11, 16)]⟩
def candidate21 : Projection := ⟨false, [(2, 4), (7, 9), (1, 4), (11, 13), (6, 8), (14, 17)]⟩
def candidate22 : Projection := ⟨false, [(0, 3), (4, 9), (0, 10), (7, 13), (6, 10), (15, 17)]⟩
def candidate23 : Projection := ⟨false, [(2, 6), (0, 9), (2, 4), (4, 11), (7, 13), (15, 17)]⟩
def candidate24 : Projection := ⟨false, [(2, 4), (6, 8), (0, 11), (4, 13), (7, 9), (15, 17)]⟩
def candidate25 : Projection := ⟨false, [(2, 4), (6, 8), (0, 11), (7, 9), (4, 13), (15, 17)]⟩
def candidate26 : Projection := ⟨false, [(2, 6), (2, 4), (0, 9), (7, 11), (4, 13), (15, 17)]⟩
def candidate27 : Projection := ⟨false, [(0, 3), (4, 9), (0, 7), (7, 11), (10, 13), (15, 17)]⟩
def candidate28 : Projection := ⟨false, [(0, 3), (4, 9), (0, 10), (6, 10), (7, 13), (15, 17)]⟩
def candidate29 : Projection := ⟨false, [(0, 3), (0, 7), (4, 9), (11, 12), (7, 13), (15, 17)]⟩
def candidate30 : Projection := ⟨false, [(2, 4), (1, 4), (6, 8), (7, 9), (11, 15), (13, 16)]⟩
def candidate31 : Projection := ⟨false, [(2, 4), (1, 4), (7, 9), (6, 8), (11, 15), (13, 16)]⟩
def candidate32 : Projection := ⟨false, [(2, 4), (7, 9), (6, 8), (1, 4), (11, 15), (13, 16)]⟩
def candidate33 : Projection := ⟨false, [(2, 4), (7, 9), (6, 8), (1, 4), (11, 13), (15, 16)]⟩
def candidate34 : Projection := ⟨false, [(2, 4), (1, 4), (7, 9), (6, 8), (11, 13), (15, 16)]⟩
def candidate35 : Projection := ⟨false, [(2, 4), (1, 4), (6, 8), (7, 9), (11, 13), (15, 16)]⟩
def candidate36 : Projection := ⟨false, [(2, 4), (7, 9), (6, 8), (11, 13), (1, 4), (14, 17)]⟩
def candidate37 : Projection := ⟨false, [(2, 4), (6, 8), (7, 9), (11, 13), (1, 4), (14, 17)]⟩
def candidate38 : Projection := ⟨false, [(2, 4), (1, 4), (7, 9), (11, 13), (6, 8), (14, 17)]⟩
def candidate39 : Projection := ⟨false, [(2, 6), (0, 9), (2, 4), (7, 13), (4, 11), (15, 17)]⟩
def candidate40 : Projection := ⟨false, [(2, 6), (0, 9), (4, 11), (2, 4), (7, 15), (13, 17)]⟩
def candidate41 : Projection := ⟨false, [(2, 4), (7, 9), (2, 6), (0, 13), (4, 15), (11, 17)]⟩
def candidate42 : Projection := ⟨false, [(2, 4), (7, 9), (6, 8), (0, 13), (4, 15), (11, 17)]⟩
def candidate43 : Projection := ⟨false, [(0, 7), (0, 3), (4, 11), (9, 12), (7, 13), (15, 17)]⟩
def candidate44 : Projection := ⟨false, [(2, 6), (2, 4), (7, 11), (0, 9), (4, 15), (13, 17)]⟩
def candidate45 : Projection := ⟨false, [(0, 3), (4, 9), (7, 11), (0, 7), (10, 15), (13, 17)]⟩
def candidate46 : Projection := ⟨false, [(2, 4), (6, 8), (7, 9), (1, 4), (11, 15), (13, 16)]⟩
def candidate47 : Projection := ⟨false, [(2, 4), (6, 8), (7, 9), (1, 4), (11, 13), (15, 16)]⟩
def candidate48 : Projection := ⟨false, [(2, 4), (6, 8), (7, 9), (0, 11), (4, 15), (13, 17)]⟩
def candidate49 : Projection := ⟨false, [(2, 4), (2, 6), (7, 9), (0, 11), (4, 15), (13, 17)]⟩
def candidate50 : Projection := ⟨false, [(1, 4), (2, 4), (6, 10), (7, 11), (9, 13), (15, 16)]⟩
def candidate51 : Projection := ⟨false, [(1, 4), (2, 4), (6, 10), (7, 11), (9, 15), (13, 16)]⟩
def candidate52 : Projection := ⟨false, [(1, 4), (2, 4), (6, 10), (9, 13), (7, 11), (14, 17)]⟩
def candidate53 : Projection := ⟨false, [(1, 4), (2, 4), (7, 11), (9, 13), (6, 10), (14, 17)]⟩
def candidate54 : Projection := ⟨false, [(1, 4), (2, 4), (7, 11), (6, 10), (9, 15), (13, 16)]⟩
def candidate55 : Projection := ⟨false, [(0, 3), (4, 9), (6, 10), (0, 10), (7, 15), (13, 17)]⟩

def roster : List Projection := [candidate0, candidate1, candidate2, candidate3, candidate4, candidate5, candidate6, candidate7, candidate8, candidate9, candidate10, candidate11, candidate12, candidate13, candidate14, candidate15, candidate16, candidate17, candidate18, candidate19, candidate20, candidate21, candidate22, candidate23, candidate24, candidate25, candidate26, candidate27, candidate28, candidate29, candidate30, candidate31, candidate32, candidate33, candidate34, candidate35, candidate36, candidate37, candidate38, candidate39, candidate40, candidate41, candidate42, candidate43, candidate44, candidate45, candidate46, candidate47, candidate48, candidate49, candidate50, candidate51, candidate52, candidate53, candidate54, candidate55]

end L126597.ZeroInsertion

namespace L126597.ZeroInsertion

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check0 : excludeProjection candidate0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check1 : excludeProjection candidate1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check2 : excludeProjection candidate2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check3 : excludeProjection candidate3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check4 : excludeProjection candidate4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check5 : excludeProjection candidate5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check6 : excludeProjection candidate6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check7 : excludeProjection candidate7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check8 : excludeProjection candidate8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check9 : excludeProjection candidate9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check10 : excludeProjection candidate10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check11 : excludeProjection candidate11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check12 : excludeProjection candidate12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check13 : excludeProjection candidate13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check14 : excludeProjection candidate14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check15 : excludeProjection candidate15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check16 : excludeProjection candidate16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check17 : excludeProjection candidate17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check18 : excludeProjection candidate18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check19 : excludeProjection candidate19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check20 : excludeProjection candidate20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check21 : excludeProjection candidate21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check22 : excludeProjection candidate22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check23 : excludeProjection candidate23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check24 : excludeProjection candidate24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check25 : excludeProjection candidate25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check26 : excludeProjection candidate26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check27 : excludeProjection candidate27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check28 : excludeProjection candidate28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check29 : excludeProjection candidate29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check30 : excludeProjection candidate30 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check31 : excludeProjection candidate31 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check32 : excludeProjection candidate32 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check33 : excludeProjection candidate33 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check34 : excludeProjection candidate34 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check35 : excludeProjection candidate35 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check36 : excludeProjection candidate36 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check37 : excludeProjection candidate37 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check38 : excludeProjection candidate38 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check39 : excludeProjection candidate39 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check40 : excludeProjection candidate40 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check41 : excludeProjection candidate41 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check42 : excludeProjection candidate42 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check43 : excludeProjection candidate43 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check44 : excludeProjection candidate44 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check45 : excludeProjection candidate45 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check46 : excludeProjection candidate46 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check47 : excludeProjection candidate47 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check48 : excludeProjection candidate48 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check49 : excludeProjection candidate49 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check50 : excludeProjection candidate50 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check51 : excludeProjection candidate51 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check52 : excludeProjection candidate52 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check53 : excludeProjection candidate53 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check54 : excludeProjection candidate54 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem check55 : excludeProjection candidate55 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rosterChecked : roster.all excludeProjection = true := by
  simp only [roster, List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34, check35, check36, check37, check38, check39, check40, check41, check42, check43, check44, check45, check46, check47, check48, check49, check50, check51, check52, check53, check54, check55, Bool.true_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem roster_excluded {candidate : Projection} (mem : candidate ∈ roster) :
    excludeProjection candidate = true :=
  List.all_eq_true.mp rosterChecked candidate mem

end L126597.ZeroInsertion

namespace L126597.ZeroInsertion.BinaryOrder

open PEqualNP.MetaComplexity

structure Logical (p : Projection) : Prop where
  length : p.nodes.length = 6
  ordered : ∀ j l r, p.nodes[j]? = some (l, r) → l / 2 < r / 2 ∧ r / 2 < 4 + j
  computes : ∀ x : Fin 4 → Bool, evalAig p x = (0x2f80 : Nat).testBit (tableIndex x)

theorem Logical.ofAdmissible {p : Projection} {phases : Nat} (ok : Admissible p phases) : Logical p :=
  ⟨ok.length, ok.ordered, ok.computes⟩

def nodeAt (p : Projection) (i : Nat) : Nat × Nat := p.nodes[i]?.getD (0, 0)

def key (p : Nat × Nat) : Nat := 32 * p.2 + p.1

def FrontOrdered (p : Projection) : Prop :=
  ∀ j < 3, key (nodeAt p j) ≤ key (nodeAt p (j + 1))

end L126597.ZeroInsertion.BinaryOrder

namespace L126597.ZeroInsertion.BinaryOrder

def sortedRoster : List Projection := [
  ⟨true, [(0, 3), (0, 7), (4, 9), (10, 12), (6, 13), (15, 17)]⟩,
  ⟨false, [(0, 3), (0, 7), (4, 9), (11, 12), (7, 13), (15, 17)]⟩,
  ⟨true, [(0, 3), (0, 7), (4, 9), (6, 13), (10, 12), (15, 17)]⟩,
  ⟨false, [(0, 3), (0, 7), (4, 9), (7, 13), (11, 12), (15, 17)]⟩,
  ⟨false, [(0, 3), (4, 9), (0, 10), (6, 10), (7, 13), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (0, 10), (6, 11), (7, 12), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (0, 10), (7, 12), (6, 11), (15, 17)]⟩,
  ⟨false, [(0, 3), (4, 9), (0, 10), (7, 13), (6, 10), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (7, 10), (6, 11), (0, 12), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (7, 10), (0, 12), (6, 11), (15, 17)]⟩,
  ⟨false, [(1, 4), (2, 4), (6, 10), (7, 11), (13, 15), (9, 16)]⟩,
  ⟨false, [(1, 4), (2, 4), (6, 10), (7, 11), (9, 15), (13, 16)]⟩,
  ⟨false, [(1, 4), (2, 4), (6, 10), (7, 11), (9, 13), (15, 16)]⟩,
  ⟨false, [(1, 4), (2, 4), (6, 10), (9, 13), (7, 11), (14, 17)]⟩,
  ⟨false, [(1, 4), (2, 4), (7, 10), (6, 11), (13, 15), (9, 17)]⟩,
  ⟨false, [(1, 4), (2, 4), (7, 11), (9, 13), (6, 10), (14, 17)]⟩,
  ⟨false, [(2, 4), (2, 6), (7, 9), (0, 11), (4, 15), (13, 17)]⟩,
  ⟨false, [(2, 4), (2, 6), (0, 11), (4, 13), (7, 9), (15, 17)]⟩,
  ⟨false, [(2, 4), (6, 8), (7, 9), (0, 11), (4, 15), (13, 17)]⟩,
  ⟨false, [(2, 4), (6, 8), (7, 9), (11, 13), (1, 4), (14, 17)]⟩,
  ⟨false, [(2, 4), (6, 8), (0, 11), (4, 13), (7, 9), (15, 17)]⟩,
  ⟨false, [(2, 4), (7, 8), (6, 9), (11, 13), (1, 4), (15, 17)]⟩
]

end L126597.ZeroInsertion.BinaryOrder

namespace L126597.ZeroInsertion.BinaryOrder

def rawRoster : List Projection := [
  ⟨true, [(0, 3), (0, 7), (4, 9), (10, 12), (6, 13), (15, 17)]⟩,
  ⟨false, [(0, 3), (0, 7), (4, 9), (11, 12), (7, 13), (15, 17)]⟩,
  ⟨true, [(0, 3), (0, 7), (4, 9), (6, 13), (10, 12), (15, 17)]⟩,
  ⟨false, [(0, 3), (0, 7), (4, 9), (7, 13), (11, 12), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (0, 7), (6, 11), (10, 12), (15, 17)]⟩,
  ⟨false, [(0, 3), (4, 9), (0, 7), (7, 11), (10, 13), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (0, 7), (10, 12), (6, 11), (15, 17)]⟩,
  ⟨false, [(0, 3), (4, 9), (0, 7), (10, 13), (7, 11), (15, 17)]⟩,
  ⟨false, [(0, 3), (4, 9), (0, 10), (6, 10), (7, 13), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (0, 10), (6, 11), (7, 12), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (0, 10), (7, 12), (6, 11), (15, 17)]⟩,
  ⟨false, [(0, 3), (4, 9), (0, 10), (7, 13), (6, 10), (15, 17)]⟩,
  ⟨false, [(0, 3), (4, 9), (6, 10), (0, 10), (7, 15), (13, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (7, 10), (6, 11), (0, 12), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (7, 10), (0, 12), (6, 11), (15, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (6, 11), (0, 7), (10, 14), (13, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (6, 11), (0, 10), (7, 14), (13, 17)]⟩,
  ⟨true, [(0, 3), (4, 9), (6, 11), (7, 10), (0, 14), (13, 17)]⟩,
  ⟨false, [(0, 3), (4, 9), (7, 11), (0, 7), (10, 15), (13, 17)]⟩,
  ⟨false, [(1, 4), (2, 4), (6, 10), (7, 11), (13, 15), (9, 16)]⟩,
  ⟨false, [(1, 4), (2, 4), (6, 10), (7, 11), (9, 15), (13, 16)]⟩,
  ⟨false, [(1, 4), (2, 4), (6, 10), (7, 11), (9, 13), (15, 16)]⟩,
  ⟨false, [(1, 4), (2, 4), (6, 10), (9, 13), (7, 11), (14, 17)]⟩,
  ⟨false, [(1, 4), (2, 4), (7, 10), (6, 11), (13, 15), (9, 17)]⟩,
  ⟨false, [(1, 4), (2, 4), (6, 11), (7, 10), (13, 15), (9, 17)]⟩,
  ⟨false, [(1, 4), (2, 4), (7, 11), (6, 10), (13, 15), (9, 16)]⟩,
  ⟨false, [(1, 4), (2, 4), (7, 11), (6, 10), (9, 15), (13, 16)]⟩,
  ⟨false, [(1, 4), (2, 4), (7, 11), (6, 10), (9, 13), (15, 16)]⟩,
  ⟨false, [(1, 4), (2, 4), (7, 11), (9, 13), (6, 10), (14, 17)]⟩,
  ⟨false, [(2, 4), (1, 4), (6, 8), (7, 9), (13, 15), (11, 16)]⟩,
  ⟨false, [(2, 4), (1, 4), (6, 8), (7, 9), (11, 15), (13, 16)]⟩,
  ⟨false, [(2, 4), (1, 4), (6, 8), (7, 9), (11, 13), (15, 16)]⟩,
  ⟨false, [(2, 4), (1, 4), (6, 8), (11, 13), (7, 9), (14, 17)]⟩,
  ⟨false, [(2, 4), (1, 4), (7, 8), (6, 9), (13, 15), (11, 17)]⟩,
  ⟨false, [(2, 4), (1, 4), (6, 9), (7, 8), (13, 15), (11, 17)]⟩,
  ⟨false, [(2, 4), (1, 4), (7, 9), (6, 8), (13, 15), (11, 16)]⟩,
  ⟨false, [(2, 4), (1, 4), (7, 9), (6, 8), (11, 15), (13, 16)]⟩,
  ⟨false, [(2, 4), (1, 4), (7, 9), (6, 8), (11, 13), (15, 16)]⟩,
  ⟨false, [(2, 4), (1, 4), (7, 9), (11, 13), (6, 8), (14, 17)]⟩,
  ⟨false, [(2, 4), (2, 6), (7, 9), (0, 11), (4, 15), (13, 17)]⟩,
  ⟨false, [(2, 4), (2, 6), (0, 11), (7, 9), (4, 13), (15, 17)]⟩,
  ⟨false, [(2, 4), (2, 6), (0, 11), (4, 13), (7, 9), (15, 17)]⟩,
  ⟨false, [(2, 4), (6, 8), (1, 4), (7, 9), (13, 15), (11, 16)]⟩,
  ⟨false, [(2, 4), (6, 8), (1, 4), (7, 9), (11, 15), (13, 16)]⟩,
  ⟨false, [(2, 4), (6, 8), (1, 4), (7, 9), (11, 13), (15, 16)]⟩,
  ⟨false, [(2, 4), (6, 8), (1, 4), (11, 13), (7, 9), (14, 17)]⟩,
  ⟨false, [(2, 4), (6, 8), (7, 9), (1, 4), (13, 15), (11, 16)]⟩,
  ⟨false, [(2, 4), (6, 8), (7, 9), (1, 4), (11, 15), (13, 16)]⟩,
  ⟨false, [(2, 4), (6, 8), (7, 9), (1, 4), (11, 13), (15, 16)]⟩,
  ⟨false, [(2, 4), (6, 8), (7, 9), (0, 11), (4, 15), (13, 17)]⟩,
  ⟨false, [(2, 4), (6, 8), (7, 9), (11, 13), (1, 4), (14, 17)]⟩,
  ⟨false, [(2, 4), (6, 8), (0, 11), (7, 9), (4, 13), (15, 17)]⟩,
  ⟨false, [(2, 4), (6, 8), (0, 11), (4, 13), (7, 9), (15, 17)]⟩,
  ⟨false, [(2, 4), (7, 8), (1, 4), (6, 9), (11, 15), (13, 17)]⟩,
  ⟨false, [(2, 4), (7, 8), (6, 9), (1, 4), (11, 13), (15, 17)]⟩,
  ⟨false, [(2, 4), (7, 8), (6, 9), (11, 13), (1, 4), (15, 17)]⟩,
  ⟨false, [(2, 4), (6, 9), (1, 4), (7, 8), (11, 15), (13, 17)]⟩,
  ⟨false, [(2, 4), (6, 9), (7, 8), (1, 4), (11, 13), (15, 17)]⟩,
  ⟨false, [(2, 4), (6, 9), (7, 8), (11, 13), (1, 4), (15, 17)]⟩,
  ⟨false, [(2, 4), (7, 9), (1, 4), (6, 8), (13, 15), (11, 16)]⟩,
  ⟨false, [(2, 4), (7, 9), (1, 4), (6, 8), (11, 15), (13, 16)]⟩,
  ⟨false, [(2, 4), (7, 9), (1, 4), (6, 8), (11, 13), (15, 16)]⟩,
  ⟨false, [(2, 4), (7, 9), (1, 4), (11, 13), (6, 8), (14, 17)]⟩,
  ⟨false, [(2, 4), (7, 9), (2, 6), (0, 13), (4, 15), (11, 17)]⟩,
  ⟨false, [(2, 4), (7, 9), (6, 8), (1, 4), (13, 15), (11, 16)]⟩,
  ⟨false, [(2, 4), (7, 9), (6, 8), (1, 4), (11, 15), (13, 16)]⟩,
  ⟨false, [(2, 4), (7, 9), (6, 8), (1, 4), (11, 13), (15, 16)]⟩,
  ⟨false, [(2, 4), (7, 9), (6, 8), (0, 13), (4, 15), (11, 17)]⟩,
  ⟨false, [(2, 4), (7, 9), (6, 8), (11, 13), (1, 4), (14, 17)]⟩,
  ⟨false, [(2, 6), (2, 4), (0, 9), (7, 11), (4, 13), (15, 17)]⟩,
  ⟨false, [(2, 6), (2, 4), (0, 9), (4, 13), (7, 11), (15, 17)]⟩,
  ⟨false, [(2, 6), (2, 4), (7, 11), (0, 9), (4, 15), (13, 17)]⟩,
  ⟨false, [(2, 6), (0, 9), (2, 4), (4, 11), (7, 13), (15, 17)]⟩,
  ⟨false, [(2, 6), (0, 9), (2, 4), (7, 13), (4, 11), (15, 17)]⟩,
  ⟨false, [(2, 6), (0, 9), (4, 11), (2, 4), (7, 15), (13, 17)]⟩,
  ⟨true, [(0, 7), (0, 3), (4, 11), (8, 12), (6, 13), (15, 17)]⟩,
  ⟨false, [(0, 7), (0, 3), (4, 11), (9, 12), (7, 13), (15, 17)]⟩,
  ⟨true, [(0, 7), (0, 3), (4, 11), (6, 13), (8, 12), (15, 17)]⟩,
  ⟨false, [(0, 7), (0, 3), (4, 11), (7, 13), (9, 12), (15, 17)]⟩
]

end L126597.ZeroInsertion.BinaryOrder

namespace L126597.ZeroInsertion.BinaryOrder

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
  ⟨p.flip, (List.range 6).map fun i => movePair cut (nodeAt p (transpose cut i))⟩

@[simp] theorem exchange_length (p : Projection) (cut : Nat) : (exchange p cut).nodes.length = 6 := by
  simp [exchange]

private theorem exchange_at (p : Projection) (cut i : Nat) (valid : i < 6) :
    nodeAt (exchange p cut) i = movePair cut (nodeAt p (transpose cut i)) := by
  simp [exchange, nodeAt, valid]

private theorem at_exists {p : Projection} (length : p.nodes.length = 6) {i : Nat} (valid : i < 6) :
    p.nodes[i]? = some (nodeAt p i) := by
  have hi : i < p.nodes.length := by omega
  rw [nodeAt, List.getElem?_eq_getElem hi]
  rfl

theorem Logical.ports {p : Projection} (ok : Logical p) {i : Nat} (valid : i < 6) :
    (nodeAt p i).1 / 2 < (nodeAt p i).2 / 2 ∧ (nodeAt p i).2 / 2 < 4 + i := by
  exact ok.ordered i _ _ (at_exists ok.length valid)

def Independent (p : Projection) (cut : Nat) : Prop := (nodeAt p (cut + 1)).2 / 2 < 4 + cut

theorem independent_of_decrease {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3)
    (decrease : key (nodeAt p (cut + 1)) < key (nodeAt p cut)) : Independent p cut := by
  have earlier := (ok.ports (by omega : cut < 6))
  have later := (ok.ports (by omega : cut + 1 < 6))
  unfold key at decrease
  unfold Independent
  omega

private theorem input_before {p : Projection} (ok : Logical p) {cut i a : Nat}
    (firstFour : cut < 3) (valid : i < 6) (independent : Independent p cut)
    (source : a ≤ (nodeAt p (transpose cut i)).2 / 2) : transpose (4 + cut) a < 4 + i := by
  by_cases atFirst : i = cut
  · subst i
    rw [transpose_self] at source
    have early : a < 4 + cut := source.trans_lt independent
    rwa [transpose_early early]
  by_cases atSecond : i = cut + 1
  · subst i
    rw [transpose_next] at source
    have early : a < 4 + cut := source.trans_lt (ok.ports (by omega : cut < 6)).2
    rw [transpose_early early]
    omega
  rw [transpose_fixed atFirst atSecond] at source
  have before : a < 4 + i := source.trans_lt (ok.ports valid).2
  by_cases early : i < cut
  · rwa [transpose_early (show a < 4 + cut by omega)]
  · exact transpose_bound (by omega) before

private theorem exchange_ports {p : Projection} (ok : Logical p) {cut i : Nat}
    (firstFour : cut < 3) (valid : i < 6) (independent : Independent p cut) :
    (nodeAt (exchange p cut) i).1 / 2 < (nodeAt (exchange p cut) i).2 / 2 ∧
      (nodeAt (exchange p cut) i).2 / 2 < 4 + i := by
  let old := nodeAt p (transpose cut i)
  have ports := ok.ports (transpose_bound (by omega : cut + 1 < 6) valid)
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
    by_cases valid : i < 6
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
  have valid : i < 6 := by omega
  have ports := ok.ports valid
  rw [exchange_at p cut i valid, transpose_early prior]
  exact move_pair_early ports.1 (by omega)

private theorem exchange_first {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3)
    (independent : Independent p cut) : nodeAt (exchange p cut) cut = nodeAt p (cut + 1) := by
  rw [exchange_at p cut cut (by omega), transpose_self]
  exact move_pair_early (ok.ports (by omega : cut + 1 < 6)).1 independent

private theorem exchange_second {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3) :
    nodeAt (exchange p cut) (cut + 1) = nodeAt p cut := by
  rw [exchange_at p cut (cut + 1) (by omega), transpose_next]
  exact move_pair_early (ok.ports (by omega : cut < 6)).1 (ok.ports (by omega : cut < 6)).2

theorem exchange_independent {p : Projection} (ok : Logical p) {cut : Nat} (firstFour : cut < 3) :
    Independent (exchange p cut) cut := by
  unfold Independent
  rw [exchange_second ok firstFour]
  exact (ok.ports (by omega : cut < 6)).2

private def readAssignment (values : Nat → Bool) (literal : Nat) : Bool :=
  values (literal / 2) ^^ (literal % 2 == 1)

private def gateValue (values : Nat → Bool) (gate : Nat × Nat) : Bool :=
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

private def atValue (p : Projection) (x : Fin 4 → Bool) (i : Nat) : Bool :=
  (aigSignals p.nodes x).getD i false

private theorem raw_value (p : Projection) (x : Fin 4 → Bool) {i : Nat} (raw : i < 4) :
    atValue p x i = x ⟨i, raw⟩ := by
  unfold atValue aigSignals
  rw [fold_kept p.nodes (List.ofFn x) (by simpa using raw),
    List.getD_eq_getElem _ _ (by simpa using raw), List.getElem_ofFn]

private theorem gate_value (p : Projection) (x : Fin 4 → Bool) {i : Nat} (length : p.nodes.length = 6)
    (valid : i < 6) (shape : (nodeAt p i).1 / 2 < (nodeAt p i).2 / 2 ∧ (nodeAt p i).2 / 2 < 4 + i) :
    atValue p x (4 + i) = gateValue (atValue p x) (nodeAt p i) := by
  have result := fold_gate i p.nodes (List.ofFn x) (at_exists length valid)
    (by simpa using shape.1.trans shape.2) (by simpa using shape.2)
  unfold atValue aigSignals
  change _ = gateValue (fun w => (p.nodes.foldl stepAig (List.ofFn x)).getD w false) (nodeAt p i)
  simpa only [List.length_ofFn] using result

private theorem model_unique (p : Projection) (x : Fin 4 → Bool) (values : Nat → Bool)
    (size : p.nodes.length = 6)
    (legal : ∀ i < 6, (nodeAt p i).1 / 2 < (nodeAt p i).2 / 2 ∧ (nodeAt p i).2 / 2 < 4 + i)
    (raw : ∀ i (h : i < 4), values i = x ⟨i, h⟩)
    (gates : ∀ i < 6, values (4 + i) = gateValue values (nodeAt p i)) :
    ∀ w < 10, atValue p x w = values w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w previous =>
    intro valid
    by_cases first : w < 4
    · rw [raw_value p x first, raw w first]
    obtain ⟨i, rfl⟩ : ∃ i, w = 4 + i := ⟨w - 4, by omega⟩
    have index : i < 6 := by omega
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

private theorem output_value {p : Projection} (length : p.nodes.length = 6) (x : Fin 4 → Bool) :
    evalAig p x = readAssignment (atValue p x) (18 + p.flip.toNat) := by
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
    have gates (i : Nat) (hi : i < 6) :
        values (4 + i) = gateValue values (nodeAt (exchange p cut) i) := by
      rw [exchange_at _ _ _ hi]
      unfold values
      rw [transpose_wire, gate_moved]
      have index := transpose_bound (by omega : cut + 1 < 6) hi
      exact gate_value p x ok.length index (ok.ports index)
    have full := model_unique (exchange p cut) x values (exchange_length _ _)
      (fun _ valid => exchange_ports ok firstFour valid independent) raw gates
    have outputIndex : (18 + p.flip.toNat) / 2 = 9 := by
      cases flip : p.flip <;> simp [Bool.toNat]
    have phase : (exchange p cut).flip = p.flip := rfl
    rw [output_value (exchange_length _ _), ← ok.computes x, output_value ok.length, phase]
    unfold readAssignment
    rw [outputIndex, full 9 (by decide)]
    unfold values
    rw [transpose_fixed (by omega : 9 ≠ 4 + cut) (by omega : 9 ≠ 4 + cut + 1)]

def frontWeight (p : Projection) : Nat :=
  1073741824 * key (nodeAt p 0) + 1048576 * key (nodeAt p 1) +
    1024 * key (nodeAt p 2) + key (nodeAt p 3)

private theorem key_limit {p : Projection} (ok : Logical p) {i : Nat} (valid : i < 6) :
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

end L126597.ZeroInsertion.BinaryOrder

namespace L126597.ZeroInsertion.BinaryOrder

private def phaseFits (p : Projection) (phase : Nat) : Bool :=
  decide (((List.range 10).filter (inverted p phase).testBit).length ≤ 2)

private def kept (p : Projection) : Bool :=
  !((List.range 64).any (phaseFits p)) || decide (p ∈ roster)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem budget_checked : rawRoster.all kept = true := by
  decide +kernel

theorem raw_of_sorted {p : Projection} (h : p ∈ sortedRoster) : p ∈ rawRoster := by
  have check : sortedRoster.all (fun p => decide (p ∈ rawRoster)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check p h)

theorem roster_of_raw {p : Projection} {phases : Nat} (raw : p ∈ rawRoster)
    (phaseRange : phases < 64)
    (budget : ((List.range 10).filter (inverted p phases).testBit).length ≤ 2) : p ∈ roster := by
  have fits : ((List.range 64).any (phaseFits p)) = true :=
    List.any_eq_true.mpr ⟨phases, List.mem_range.mpr phaseRange, decide_eq_true budget⟩
  have checked := List.all_eq_true.mp budget_checked p raw
  simpa [kept, fits] using checked

end L126597.ZeroInsertion.BinaryOrder

namespace L126597.ZeroInsertion.BinaryOrder

open AigCare CircuitMasks
open PEqualNP.MetaComplexity
open ReaderSupport (getD_ofFn getD_snoc_len split_at)

def careInput (r : Fin 8) (i : Fin 4) : Bool :=
  (([2, 4, 5, 7, 10, 12, 13, 15] : List Nat).getD r.val 0).testBit i.val

def careWire (p : Projection) (wire : Nat) (r : Fin 8) : Bool :=
  (aigSignals p.nodes (careInput r)).getD wire false

def careMask (p : Projection) (wire : Nat) : Nat := mask (careWire p wire)

def base : List Nat := [102, 51, 119, 120]

private theorem mask_complement (f : Fin 8 → Bool) : mask (fun r ↦ !f r) = mask f := by
  rw [mask, mask, complement]

private theorem mask_constant (b : Bool) : mask (fun _ ↦ b) = 0 := by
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

private theorem normalized_read (p : Projection) (l : Nat) :
    mask (fun r ↦ readLiteral (aigSignals p.nodes (careInput r)) l) = careMask p (l / 2) := by
  unfold readLiteral careMask careWire
  cases negated : l % 2 == 1
  · simp
  · simpa only [negated, Bool.xor_true] using
      mask_complement (fun r ↦ (aigSignals p.nodes (careInput r)).getD (l / 2) false)

theorem normalized_gate {p : Projection} {j l r : Nat} (ok : Logical p)
    (reads : p.nodes[j]? = some (l, r)) :
    careMask p (4 + j) ∈ gateOps (careMask p (l / 2)) (careMask p (r / 2)) := by
  have order := ok.ordered j l r reads
  obtain ⟨pre, post, nodes, count⟩ := split_at p.nodes j (l, r) reads
  have gate (row : Fin 8) : careWire p (4 + j) row =
      (readLiteral (aigSignals p.nodes (careInput row)) l &&
        readLiteral (aigSignals p.nodes (careInput row)) r) := by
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
  have step := and_gateOps
    (fun row ↦ readLiteral (aigSignals p.nodes (careInput row)) l)
    (fun row ↦ readLiteral (aigSignals p.nodes (careInput row)) r)
  rw [normalized_read, normalized_read, ← funext gate] at step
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
    careMask p 9 = 44 := by
  have checked : mask (fun r ↦ evalAig p (careInput r)) = 44 := by
    simp_rw [ok.computes]
    decide +kernel
  unfold evalAig at checked
  rw [normalized_read] at checked
  have last : (2 * (3 + p.nodes.length) + p.flip.toNat) / 2 = 9 := by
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
    (badBound : bad < 6)
    (repeats : careMask p (4 + bad) = 0 ∨
      ∃ wire < 4 + bad, careMask p (4 + bad) = careMask p wire) :
    ∃ k state, k ≤ 5 ∧ Reach base k state ∧ 44 ∈ state := by
  have walk (j : Nat) (jBound : j ≤ 6) :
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
  obtain ⟨k, state, reached, _, kBound, last⟩ := walk 6 (by omega)
  have goal := last 9 (by omega)
  rw [result_mask ok] at goal
  exact ⟨k, state, by have := kBound badBound; omega, reached, goal.resolve_left (by decide)⟩

theorem careMask_fresh {p : Projection} {j : Nat} (ok : Logical p) (before : j < 6) :
    careMask p (4 + j) ≠ 0 ∧ ∀ w < 4 + j, careMask p (4 + j) ≠ careMask p w := by
  have impossible (same : careMask p (4 + j) = 0 ∨
      ∃ w < 4 + j, careMask p (4 + j) = careMask p w) : False := by
    obtain ⟨k, state, cap, reached, hit⟩ := shortened_reach ok before same
    exact ZeroCare.excluded cap reached hit
  exact ⟨fun zero ↦ impossible (Or.inl zero), fun w bound equal ↦
    impossible (Or.inr ⟨w, bound, equal⟩)⟩

theorem care_not_constant {p : Projection} {j : Nat} (ok : Logical p) (before : j < 6)
    (constant : Bool) : ∃ row : Fin 8, careWire p (4 + j) row ≠ constant := by
  by_contra! all
  have eq : careWire p (4 + j) = fun _ ↦ constant := funext all
  exact (careMask_fresh ok before).1 (by rw [careMask, eq, mask_constant])

theorem care_not_alias {p : Projection} {j wire : Nat} (ok : Logical p)
    (before : j < 6) (earlier : wire < 4 + j) (complemented : Bool) :
    ∃ row : Fin 8, careWire p (4 + j) row ≠ (careWire p wire row ^^ complemented) := by
  by_contra! all
  have eq := congrArg mask (funext all)
  apply (careMask_fresh ok before).2 wire earlier
  unfold careMask
  cases complemented
  · simpa using eq
  · simpa [mask_complement] using eq

end L126597.ZeroInsertion.BinaryOrder

namespace L126597.ZeroInsertion.BinaryOrder.Check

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

def nibble (word : Nat) : Nat :=
  ((word >>> 2) &&& 1) ||| ((word >>> 3) &&& 6) ||| ((word >>> 4) &&& 8)

def careNorm (word : Nat) : Nat :=
  let care := nibble word ||| (nibble (word >>> 8) <<< 4)
  if care % 2 == 0 then care >>> 1 else (care ^^^ 255) >>> 1

def rawSeen : Nat := (1 <<< 102) ||| (1 <<< 51) ||| (1 <<< 119) ||| (1 <<< 120)

def containsWord (seen word : Nat) : Bool := ((seen >>> word) &&& 1) == 1

def addWord (seen word : Nat) : Nat := seen ||| (1 <<< word)

def pairs (wires : Nat) : List (Nat × Nat) :=
  (List.range (2 * wires)).flatMap fun right =>
    (List.range (2 * (right / 2))).map fun left => (left, right)

def clipContains (available needed : Nat) : Bool :=
  (available &&& needed) == needed

def target (flip : Bool) : Nat := if flip then 0xd07f else 0x2f80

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

def classifyMatch (reversePrefix : List (Nat × Nat)) (l1 r1 l2 r2 : Nat) (flip : Bool) : Bool :=
  let proj : Projection := ⟨flip, (reversePrefix.reverse ++ [(l1, r1), (l2, r2)])⟩
  sortedRoster.any fun candidate => decide (proj = candidate)

def checkClippedPairs (x clip lastLeft sign : Nat)
    (reversePrefix : List (Nat × Nat)) (flip : Bool) (sources : List (Nat × Nat)) : Bool :=
  sources.all fun right => sources.all fun left =>
    if left.1 / 2 < right.1 / 2 && (left.2 &&& right.2 &&& x) == clip
    then classifyMatch reversePrefix left.1 right.1 lastLeft (16 + sign) flip
    else true

def checkTail (state : Prefix) : Bool :=
  [false, true].all fun flip =>
    let wanted := target flip
    let lefts := if flip then state.negative else state.positive
    lefts.all fun left =>
      let x := left.2
      let clip := x ^^^ wanted
      (lefts.all fun right =>
        left.1 / 2 ≥ right.1 / 2 || (x &&& right.2) != wanted) &&
      checkClippedPairs x wanted left.1 0 state.reverse flip lefts &&
      checkClippedPairs x clip left.1 1 state.reverse flip (ready state.words clip)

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

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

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

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

def viableSeconds (first : Nat × Nat) : List (Nat × Nat) :=
  (pairs 5).filter fun second => ((extendSorted initial first).bind (extendSorted · second)).isSome

theorem checkFirst_pruned (first : Nat × Nat) :
    checkFirst first = (viableSeconds first).all (checkFirstTwo first) := by
  rw [checkFirst_eq, viableSeconds, List.all_filter]
  congr 1
  funext second
  unfold checkFirstTwo
  cases (extendSorted initial first).bind (extendSorted · second) <;> rfl

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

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
    wireAt (aigWords p.nodes) 9 = target p.flip := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 16
  · have h := wire_semantics p.nodes ok.ordered (w := 9) (by rw [ok.length]; decide) hr
    have out := ok.computes (rowInput r)
    rw [row_index ⟨r, hr⟩] at out
    simp only [evalAig, ok.length, readLiteral] at out
    cases hflip : p.flip
    · simpa [hflip, target, h] using out
    · rw [h, show target true = 0xd07f from rfl]
      have flipBit : (0xd07f : Nat).testBit r = !(0x2f80 : Nat).testBit r := by
        have hb := Nat.testBit_xor (0x2f80 : Nat) 65535 r
        rw [mask_bit _ hr, Bool.xor_true] at hb
        exact hb
      rw [flipBit]
      simpa [hflip, target] using congrArg (!·) out
  · have hb : target p.flip < 2 ^ 16 := by cases p.flip <;> decide
    rw [bit_outside (word_bounded _ _) (by omega), bit_outside hb (by omega)]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

def careRow (i : Fin 8) : Nat := ([2, 4, 5, 7, 10, 12, 13, 15] : List Nat).getD i.val 0

def careBits (word : Nat) : Nat := nibble word ||| (nibble (word >>> 8) <<< 4)

private theorem careRow_bounded : ∀ i : Fin 8, careRow i < 16 := by
  decide +kernel

private theorem careBits_bit (word : Nat) (r : Fin 8) :
    (careBits word).testBit r.val = word.testBit (careRow r) := by
  fin_cases r <;>
    simp only [careBits, nibble, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft] <;>
    norm_num [careRow, Nat.testBit_eq_decide_div_mod_eq]

theorem careNorm_bit (word : Nat) (i : Fin 7) :
    (careNorm word).testBit i.val =
      (word.testBit (careRow i.succ) ^^ word.testBit 2) := by
  have first : (careBits word).testBit 0 = word.testBit 2 := careBits_bit word 0
  have next : (careBits word).testBit (1 + i.val) = word.testBit (careRow i.succ) := by
    simpa [Nat.add_comm] using careBits_bit word i.succ
  have flip : (255 : Nat).testBit (1 + i.val) = true := by
    calc
      (255 : Nat).testBit (1 + i.val) = decide (1 + i.val < 8) := Nat.testBit_two_pow_sub_one 8 _
      _ = true := decide_eq_true (by have := i.isLt; omega)
  change ((if careBits word % 2 == 0 then careBits word >>> 1
    else (careBits word ^^^ 255) >>> 1).testBit i.val) = _
  rcases Nat.mod_two_eq_zero_or_one (careBits word) with h | h
  · have zero : word.testBit 2 = false := first ▸ Nat.mod_two_eq_zero_iff_testBit_zero.mp h
    simp [h, zero, Nat.testBit_shiftRight, next]
  · have one : word.testBit 2 = true := first ▸ Nat.mod_two_eq_one_iff_testBit_zero.mp h
    simp [h, one, Nat.testBit_shiftRight, Nat.testBit_xor, flip, next]

private theorem careEq {x y : Nat} (eq : careNorm x = careNorm y) (r : Fin 8) :
    x.testBit (careRow r) =
      (y.testBit (careRow r) ^^ (x.testBit 2 ^^ y.testBit 2)) := by
  refine Fin.cases ?_ (fun i => ?_) r
  · change x.testBit 2 = _
    change x.testBit 2 = (y.testBit 2 ^^ (x.testBit 2 ^^ y.testBit 2))
    cases x.testBit 2 <;> cases y.testBit 2 <;> rfl
  · have equal := congrArg (fun z : Nat => z.testBit i.val) eq
    rw [careNorm_bit, careNorm_bit] at equal
    cases hx : x.testBit 2 <;> cases hy : y.testBit 2 <;>
      cases ha : x.testBit (careRow i.succ) <;> cases hb : y.testBit (careRow i.succ) <;> simp_all

theorem careWord_semantics {p : Projection} {w : Nat} (ok : Logical p)
    (bound : w < 10) (row : Fin 8) :
    (wireAt (aigWords p.nodes) w).testBit (careRow row) = careWire p w row :=
  wire_semantics p.nodes ok.ordered (by rw [ok.length]; exact bound) (careRow_bounded row)

theorem packedCare_fresh {p : Projection} {j : Nat} (ok : Logical p)
    (jBound : j < 6) :
    careNorm (wireAt (aigWords p.nodes) (4 + j)) ≠ 0 ∧
      ∀ i < 4 + j, careNorm (wireAt (aigWords p.nodes) (4 + j)) ≠
        careNorm (wireAt (aigWords p.nodes) i) := by
  let x := wireAt (aigWords p.nodes) (4 + j)
  have xBound : 4 + j < 10 := by omega
  constructor
  · intro zero
    have eq : careNorm x = careNorm 0 := zero
    obtain ⟨r, diff⟩ := care_not_constant ok jBound (x.testBit 2)
    have obs := careEq eq r
    rw [careWord_semantics ok xBound r] at obs
    apply diff
    simpa using obs
  · intro i prior same
    let y := wireAt (aigWords p.nodes) i
    have eq : careNorm x = careNorm y := same
    obtain ⟨r, diff⟩ := care_not_alias ok jBound prior (x.testBit 2 ^^ y.testBit 2)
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

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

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

private theorem subtract_clip {x y t : Nat} (bound : x < 2 ^ 16)
    (h : x &&& (y ^^^ 65535) = t) : x &&& y = x ^^^ t := by
  have mask : x &&& 65535 = x := Nat.and_two_pow_sub_one_of_lt_two_pow bound
  rw [Nat.and_xor_distrib_left, mask] at h
  calc
    x &&& y = ((x &&& y) ^^^ x) ^^^ x := by simp
    _ = t ^^^ x := by rw [h]
    _ = x ^^^ t := Nat.xor_comm ..

private theorem match_mem {p : Projection}  {rev : List (Nat × Nat)}
    {a b left right : Nat}
    (nodes : p.nodes = rev.reverse ++ [(a, b), (left, right)])
    (check : classifyMatch rev a b left right p.flip = true) : p ∈ sortedRoster := by
  have equality : (⟨p.flip, rev.reverse ++ [(a, b), (left, right)]⟩ : Projection) = p := by
    cases p
    simp_all
  simp only [classifyMatch, equality] at check
  obtain ⟨c, hm, same⟩ := List.any_eq_true.mp check
  rwa [of_decide_eq_true same]

private theorem clipped {p : Projection} {x goal l s a b av bv : Nat}
    {rev options : List (Nat × Nat)}
    (signature : p.nodes = rev.reverse ++ [(a, b), (l, 16 + s)])
    (order : a / 2 < b / 2) (meet : av &&& bv &&& x = goal)
    (la : (a, av) ∈ options) (rb : (b, bv) ∈ options)
    (verified : checkClippedPairs x goal l s rev p.flip options = true) : p ∈ sortedRoster := by
  have validB := List.all_eq_true.mp verified (b, bv) rb
  have validA := List.all_eq_true.mp validB (a, av) la
  simp [order, meet] at validA
  exact match_mem signature validA

theorem tail_mem {p : Projection}  {state : Prefix}
    {front : List (Nat × Nat)} {a b left right : Nat}
    (ok : Logical p) (signature : p.nodes = front ++ [(a, b), (left, right)])
    (count : front.length = 4) (wireCount : state.wire = 8)
    (packed : state.words = aigWords front) (reverse : state.reverse = front.reverse)
    (complete : RootsComplete state) (verified : checkTail state = true) : p ∈ sortedRoster := by
  let next := meet state.words (a, b)
  let later := putWire state.words 8 next
  let x := literalAt state.words left
  let av := literalAt state.words a
  let bv := literalAt state.words b
  let goal := target p.flip
  let lefts := if p.flip then state.negative else state.positive
  have fifth : p.nodes[4]? = some (a, b) := by rw [signature]; simp [count]
  have sixth : p.nodes[5]? = some (left, right) := by rw [signature]; simp [count]
  obtain ⟨orderAB, boundB⟩ := ok.ordered 4 a b fifth
  obtain ⟨orderLR, boundR⟩ := ok.ordered 5 left right sixth
  have lBound : left / 2 < 8 := by omega
  have result : literalAt later left &&& literalAt later right = goal := by
    have wordsFive : aigWords (front ++ [(a, b)]) = later := by
      simp only [aigWords_snoc, count, ← packed]
      rfl
    have wordsSix : aigWords p.nodes = putWire later 9 (meet later (left, right)) := by
      rw [signature, show front ++ [(a, b), (left, right)] = (front ++ [(a, b)]) ++ [(left, right)] by simp,
        aigWords_snoc, wordsFive]
      simp [count]
    have bound : later < 2 ^ (16 * 9) := by
      have h := words_bound (front ++ [(a, b)])
      rw [wordsFive] at h
      simpa [List.length_append, count] using h
    have h := last_word ok
    rw [wordsSix, added_wire bound (meet_bounded _ _)] at h
    exact h
  rw [literal_earlier lBound] at result
  have cvs : clipContains x goal = true := contains_left result
  have useLeft : (left, x) ∈ lefts := complete p.flip left (by omega) cvs
  have tests := List.all_eq_true.mp verified p.flip (by cases p.flip <;> simp)
  have entries := List.all_eq_true.mp tests (left, x) useLeft
  simp only [Bool.and_eq_true] at entries
  by_cases small : right / 2 < 8
  · rw [literal_earlier small] at result
    have useRight : (right, literalAt state.words right) ∈ lefts :=
      complete p.flip right (by omega) (contains_right result)
    have short : lefts.all (fun r => left / 2 ≥ r.1 / 2 ||
        (x &&& r.2) != goal) = true := by tauto
    have h := List.all_eq_true.mp short _ useRight
    simp [Nat.not_le.mpr orderLR] at h
    exact False.elim (h result)
  · have base : right / 2 = 8 := by omega
    have earlier : state.words < 2 ^ (16 * 8) := by
      simpa [packed, count] using words_bound front
    have value : wireAt later (right / 2) = next := by
      rw [base]
      exact added_wire earlier (meet_bounded _ _)
    have sig : p.nodes = state.reverse.reverse ++ [(a, b), (left, right)] := by
      simpa [reverse] using signature
    rcases Nat.mod_two_eq_zero_or_one right with hr | hr
    · have addr : right = 16 := by omega
      have rvalue : literalAt later right = next := by simp [literalAt, hr, value]
      rw [rvalue] at result
      have row : av &&& bv &&& x = goal := (Nat.and_comm ..).trans result
      have hasA : clipContains av goal = true := by
        rw [Nat.and_assoc] at row
        exact contains_left row
      have hasB : clipContains bv goal = true := by
        exact contains_left (show bv &&& (av &&& x) = goal by
          calc
            _ = av &&& bv &&& x := by ac_rfl
            _ = _ := row)
      have verifiedCase : checkClippedPairs x goal left 0 state.reverse p.flip lefts = true := by
        tauto
      rw [addr] at sig
      exact clipped sig orderAB row
        (complete p.flip a (by omega) hasA) (complete p.flip b (by omega) hasB) verifiedCase
    · have addr : right = 17 := by omega
      have ands : x &&& (next ^^^ 65535) = goal := by
        have rvalue : literalAt later right = next ^^^ 65535 := by simp [literalAt, hr, value]
        rw [rvalue] at result
        exact result
      have row : av &&& bv &&& x = x ^^^ goal := (Nat.and_comm ..).trans <|
        subtract_clip (literal_bounded _ _) ands
      have hasA : clipContains av (x ^^^ goal) = true := by
        rw [Nat.and_assoc] at row
        exact contains_left row
      have hasB : clipContains bv (x ^^^ goal) = true := by
        exact contains_left (show bv &&& (av &&& x) = x ^^^ goal by
          calc
            _ = av &&& bv &&& x := by ac_rfl
            _ = _ := row)
      have verifiedCase : checkClippedPairs x (x ^^^ goal) left 1 state.reverse p.flip
          (ready state.words (x ^^^ goal)) = true := by tauto
      rw [addr] at sig
      exact clipped sig orderAB row
        (ready_mem (by omega) hasA) (ready_mem (by omega) hasB) verifiedCase

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder

open L126597.AigCare
open PEqualNP.MetaComplexity

def readBases (nodes : List (Nat × Nat)) : List Nat :=
  nodes.flatMap fun (a, b) => [a / 2, b / 2]

theorem readBases_append (first second : List (Nat × Nat)) :
    readBases (first ++ second) = readBases first ++ readBases second := by
  simp [readBases]

theorem readBases_length (nodes : List (Nat × Nat)) :
    (readBases nodes).length = 2 * nodes.length := by
  induction nodes with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    change ([a / 2, b / 2] ++ readBases rest).length = 2 * (rest.length + 1)
    simp [ih, Nat.mul_succ, Nat.add_comm]
    omega

theorem pair_reads {nodes : List (Nat × Nat)} {g : Nat × Nat} (mem : g ∈ nodes) :
    g.1 / 2 ∈ readBases nodes ∧ g.2 / 2 ∈ readBases nodes := by
  exact ⟨List.mem_flatMap.mpr ⟨g, mem, by simp⟩, List.mem_flatMap.mpr ⟨g, mem, by simp⟩⟩

theorem earlier_reads {p : Projection} (ok : Logical p) {front tail : List (Nat × Nat)}
    (shape : p.nodes = front ++ tail) {w : Nat} (member : w ∈ readBases front) :
    w < 4 + front.length := by
  obtain ⟨⟨a, b⟩, listed, fromPair⟩ := List.mem_flatMap.mp member
  obtain ⟨j, inside, atJ⟩ := List.getElem_of_mem listed
  have optionAt : p.nodes[j]? = some (a, b) := by
    rw [shape, List.getElem?_append_left inside, List.getElem?_eq_getElem inside, atJ]
  have legal := ok.ordered j a b optionAt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at fromPair
  rcases fromPair with same | same <;> omega

private theorem live_gate {p : Projection} (ok : Logical p)
    {w : Nat} (real : 4 ≤ w) (before : w < 9) : w ∈ readBases p.nodes := by
  by_contra dead
  have walk (j : Nat) (cap : j ≤ 6) : ∃ k state, Reach base k state ∧ k ≤ j ∧
      (w < 4 + j → k < j) ∧ ∀ v < 4 + j, v ≠ w → contains state (careMask p v) := by
    induction j with
    | zero =>
      exact ⟨0, base, Reach.zero, by omega, by omega, fun v prev _ => Or.inr (seed_masks p v prev)⟩
    | succ j ih =>
      obtain ⟨k, state, reached, bounded, short, haveWire⟩ := ih (by omega)
      by_cases hit : 4 + j = w
      · refine ⟨k, state, reached, by omega, by omega, ?_⟩
        intro v range diff
        exact haveWire _ (by omega) diff
      have index : j < p.nodes.length := by rw [ok.length]; omega
      let g := p.nodes[j]'index
      have atJ : p.nodes[j]? = some (g.1, g.2) := by rw [List.getElem?_eq_getElem index]
      have legal := ok.ordered j _ _ atJ
      have gReads := pair_reads (List.getElem_mem (l := p.nodes) index : g ∈ p.nodes)
      have first : g.1 / 2 ≠ w := fun e => dead (e ▸ gReads.1)
      have second : g.2 / 2 ≠ w := fun e => dead (e ▸ gReads.2)
      let value := careMask p (4 + j)
      by_cases represented : contains state value
      · refine ⟨k, state, reached, by omega, by omega, ?_⟩
        intro v range diff
        by_cases older : v < 4 + j
        · exact haveWire _ older diff
        · rw [show v = 4 + j by omega]
          exact represented
      · have newer := add_normalized reached (haveWire _ (legal.1.trans legal.2) first)
          (haveWire _ legal.2 second) (normalized_gate ok atJ) represented
        refine ⟨k + 1, value :: state, newer, by omega, ?_, ?_⟩
        · intro passed
          have wasShort := short (by omega)
          omega
        · intro v range diff
          by_cases older : v < 4 + j
          · exact (haveWire v older diff).imp id (List.mem_cons_of_mem _)
          · rw [show v = 4 + j by omega]
            exact Or.inr List.mem_cons_self
  obtain ⟨k, state, reached, _, short, haveWire⟩ := walk 6 (by decide)
  have result := haveWire 9 (by decide) (by omega)
  rw [result_mask ok] at result
  exact L126597.ZeroCare.excluded (by have := short (by omega); omega) reached (result.resolve_left (by decide))

theorem common_suffix (nodes : List (Nat × Nat)) {x y : List Bool} (size : x.length = y.length)
    (agreement : ∀ w < x.length, w ∈ readBases nodes → x.getD w false = y.getD w false) :
    ∃ ext : List Bool, ext.length = nodes.length ∧
      nodes.foldl stepAig x = x ++ ext ∧ nodes.foldl stepAig y = y ++ ext := by
  induction nodes generalizing x y with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons g tail ih =>
    have readSame {l : Nat} (use : l / 2 ∈ readBases (g :: tail)) :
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
    have agrees (w : Nat) (before : w < (x ++ [bit]).length) (use : w ∈ readBases tail) :
        (x ++ [bit]).getD w false = (y ++ [bit]).getD w false := by
      by_cases older : w < x.length
      · rw [List.getD_append _ _ _ _ older, List.getD_append _ _ _ _ (by omega)]
        apply agreement w older
        rcases g with ⟨a, b⟩
        change w ∈ [a / 2, b / 2] ++ readBases tail
        exact List.mem_append_right _ use
      · have last : w = x.length := by simp at before; omega
        subst w
        simp [size]
    obtain ⟨ext, len, sameX, sameY⟩ := ih extSize agrees
    refine ⟨bit :: ext, by simp [len], ?_, ?_⟩
    · simpa [List.foldl_cons, xStep, List.append_assoc] using sameX
    · simpa [List.foldl_cons, yStep, List.append_assoc] using sameY

private def witnessRows (pin : Fin 4) : Nat × Nat :=
  ([(6, 7), (5, 7), (3, 7), (0, 8)] : List (Nat × Nat)).getD pin.val (0,0)

private theorem input_agreement : ∀ i j : Fin 4, i ≠ j →
    (Check.rowInput (witnessRows i).1 j) = Check.rowInput (witnessRows i).2 j := by
  decide +kernel

private theorem input_distinction : ∀ i : Fin 4,
    (0x2f80 : Nat).testBit (tableIndex (Check.rowInput (witnessRows i).1)) ≠
      (0x2f80 : Nat).testBit (tableIndex (Check.rowInput (witnessRows i).2)) := by
  decide +kernel

private theorem live_input {p : Projection} (ok : Logical p) {w : Nat} (raw : w < 4) :
    w ∈ readBases p.nodes := by
  by_contra dead
  let i : Fin 4 := ⟨w, raw⟩
  let x := Check.rowInput (witnessRows i).1
  let y := Check.rowInput (witnessRows i).2
  have hsize : (List.ofFn x).length = (List.ofFn y).length := by simp
  have hsame (v : Nat) (valid : v < (List.ofFn x).length) (reader : v ∈ readBases p.nodes) :
      (List.ofFn x).getD v false = (List.ofFn y).getD v false := by
    have bounded : v < 4 := by simpa using valid
    have diff : i ≠ (⟨v, bounded⟩ : Fin 4) := by
      intro equal
      have ident : w = v := congrArg Fin.val equal
      exact dead (ident.symm ▸ reader)
    rw [List.getD_eq_getElem _ _ valid, List.getD_eq_getElem _ _ (by simpa using bounded),
      List.getElem_ofFn, List.getElem_ofFn]
    exact input_agreement i ⟨v, bounded⟩ diff
  obtain ⟨ext, _, hx, hy⟩ := common_suffix p.nodes hsize hsame
  have port : (2 * (3 + p.nodes.length) + p.flip.toNat) / 2 = 9 := by
    rw [ok.length]
    cases p.flip <;> decide
  have aligned : evalAig p x = evalAig p y := by
    unfold evalAig readLiteral aigSignals
    rw [port, hx, hy]
    simp
  exact input_distinction i ((ok.computes x).symm.trans (aligned.trans (ok.computes y)))

theorem all_live {p : Projection} (ok : Logical p) :
    ∀ w < 9, w ∈ readBases p.nodes := by
  intro w range
  by_cases raw : w < 4
  · exact live_input ok raw
  · exact live_gate ok (by omega) range

end L126597.ZeroInsertion.BinaryOrder

namespace L126597.ZeroInsertion.BinaryOrder

open PEqualNP.MetaComplexity

def support (width : Nat) (tail : List (Nat × Nat)) : Finset Nat :=
  (readBases tail).toFinset.filter (· < width)

theorem mem_support {width w : Nat} {tail : List (Nat × Nat)} :
    w ∈ support width tail ↔ w ∈ readBases tail ∧ w < width := by
  simp [support]

theorem support_card {p : Projection} (ok : Logical p)
    {front tail : List (Nat × Nat)} (shape : p.nodes = front ++ tail)
    (still : front.length < 6) : (support (4 + front.length) tail).card ≤ tail.length + 1 := by
  let width := 4 + front.length
  let old := support width tail
  let new := Finset.Ico width 9
  let reads := (readBases tail).toFinset
  have newReads : new ⊆ reads := by
    intro w hw
    have ⟨later, before⟩ := Finset.mem_Ico.mp hw
    have existsRead := all_live ok w before
    rw [shape, readBases_append, List.mem_append] at existsRead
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
  have total := (Finset.card_le_card allReads).trans (List.toFinset_card_le (readBases tail))
  rw [Finset.card_union_of_disjoint noOverlap, readBases_length] at total
  have laterCount : new.card = 9 - width := Nat.card_Ico _ _
  have count : front.length + tail.length = 6 := by
    simpa [shape] using ok.length
  change old.card ≤ _
  unfold width at *
  omega

theorem unread_in_support {p : Projection} (ok : Logical p)
    {front tail : List (Nat × Nat)} (shape : p.nodes = front ++ tail)
    (strict : front.length < 6) {w : Nat} (earlier : w < 4 + front.length)
    (unused : w ∉ readBases front) : w ∈ support (4 + front.length) tail := by
  have existsRead := all_live ok w (by omega)
  rw [shape, readBases_append, List.mem_append] at existsRead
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
    (strict : front.length < 6) {low high : Nat} (lowRange : low < 16) (highRange : high < 16)
    (differs : (0x2f80 : Nat).testBit (tableIndex (Check.rowInput low)) ≠
      (0x2f80 : Nat).testBit (tableIndex (Check.rowInput high))) :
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
  have same (w : Nat) (before : w < first.length) (needed : w ∈ readBases tail) :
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
  have port : (2 * (3 + p.nodes.length) + p.flip.toNat) / 2 = 9 := by
    rw [ok.length]
    cases p.flip <;> decide
  have aligned : evalAig p x = evalAig p y := by
    unfold evalAig readLiteral
    rw [port, resultL, resultR, List.getD_append_right _ _ _ _ (by rw [hl]; omega),
      List.getD_append_right _ _ _ _ (by rw [hr]; omega), hl, hr]
  exact differs ((ok.computes x).symm.trans (aligned.trans (ok.computes y)))

end L126597.ZeroInsertion.BinaryOrder

namespace L126597.ZeroInsertion.BinaryOrder.Check

open PEqualNP.MetaComplexity

def packWords : List Nat → Nat
  | [] => 0
  | x :: xs => (packWords xs <<< 16) ||| x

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

def edgeSpecs : List Nat := [0x1040, 0x2020, 0xd08, 0xaf]

def wantedEdges : Nat := packWords edgeSpecs

def edgeView (truth : Nat) : Nat :=
  packWords [((truth ^^^ (truth >>> 1)) &&& 0x1040),
    ((truth ^^^ (truth >>> 2)) &&& 0x2020),
    ((truth ^^^ (truth >>> 4)) &&& 0xd08),
    ((truth ^^^ (truth >>> 8)) &&& 0xaf)]

def pending (state : Prefix) : List Nat :=
  (List.range state.wire).filter fun w =>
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
  if must.length > 11 - state.wire then false else
  let options := (List.range state.wire).map (fun wire => edgeView (wireAt state.words wire))
  coverEdges ((11 - state.wire) - must.length) (mergeEdges state.words must) options

private def position (pin : Fin 4) (row : Fin 16) : Nat := 16 * pin.val + row.val

private theorem target_at (pin : Fin 4) (row : Fin 16) :
    wantedEdges.testBit (position pin row) =
      (edgeSpecs.getD pin.val 0).testBit row.val := by
  apply pack_bit edgeSpecs _ _ row.isLt
  · simp [edgeSpecs]
  · fin_cases pin <;> rfl

private def slots (word : Nat) : List Nat :=
  [((word ^^^ (word >>> 1)) &&& 0x1040), ((word ^^^ (word >>> 2)) &&& 0x2020),
    ((word ^^^ (word >>> 4)) &&& 0xd08), ((word ^^^ (word >>> 8)) &&& 0xaf)]

private theorem slot_small (word : Nat) : ∀ w ∈ slots word, w < 2 ^ 16 := by
  intro w h
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact Nat.and_lt_two_pow _ (by decide)

private theorem edge_at (word : Nat) (pin : Fin 4) (row : Fin 16) :
    (edgeView word).testBit (position pin row) =
      (wantedEdges.testBit (position pin row) &&
        (word.testBit row.val ^^ word.testBit (row.val + 2 ^ pin.val))) := by
  rw [target_at]
  change (packWords (slots word)).testBit (position pin row) = _
  have entry : (slots word)[pin.val]? =
      some ((word ^^^ (word >>> (2 ^ pin.val))) &&& edgeSpecs.getD pin.val 0) := by
    fin_cases pin <;> rfl
  unfold position
  rw [pack_bit _ (slot_small word) entry row.isLt]
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm, Bool.and_comm]

private theorem edge_small (word : Nat) : edgeView word < 2 ^ 64 :=
  pack_bound (slots word) (slot_small word)

private theorem required_small : wantedEdges < 2 ^ 64 := by decide

private theorem edge_pair : ∀ (pin : Fin 4) (row : Fin 16),
    wantedEdges.testBit (position pin row) = true →
      row.val + 2 ^ pin.val < 16 ∧
        (0x2f80 : Nat).testBit row.val ≠ (0x2f80 : Nat).testBit (row.val + 2 ^ pin.val) := by
  decide +kernel

private theorem orFold_bit (values : List Nat) (f : Nat → Nat) (start bit : Nat) :
    (values.foldl (fun acc v => acc ||| f v) start).testBit bit =
      (start.testBit bit || values.any (fun v => (f v).testBit bit)) := by
  induction values generalizing start with
  | nil => simp
  | cons x rest ih => simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]

theorem lists_separate {words : Nat} {wires : List Nat}
    (separates : ∀ a b : Nat, a < 16 → b < 16 →
      (0x2f80 : Nat).testBit a ≠ (0x2f80 : Nat).testBit b →
      ∃ w ∈ wires, (wireAt words w).testBit a ≠ (wireAt words w).testBit b) :
    mergeEdges words wires = wantedEdges := by
  apply Nat.eq_of_testBit_eq
  intro bit
  unfold mergeEdges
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
    cases changeBit : wantedEdges.testBit (position pin row)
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

private theorem fold_left_or (extra : List Nat) (start another : Nat) :
    extra.foldl (· ||| ·) (start ||| another) = extra.foldl (· ||| ·) start ||| another := by
  induction extra generalizing start with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [show (start ||| another) ||| a = (start ||| a) ||| another by ac_rfl]
    exact ih _

private theorem cover_complete {extra : List Nat} {budget covered : Nat} {options : List Nat}
    (count : extra.length ≤ budget) (optionsCover : ∀ v ∈ extra, v ∈ options)
    (enough : extra.foldl (· ||| ·) covered = wantedEdges) :
    coverEdges budget covered options = true := by
  induction budget generalizing extra covered with
  | zero =>
    have empty : extra = [] := List.length_eq_zero_iff.mp (by omega)
    subst extra
    simpa [coverEdges] using enough
  | succ budget ih =>
    by_cases done : covered = wantedEdges
    · simp [coverEdges, done]
    have δ : wantedEdges ^^^ covered ≠ 0 := by
      intro eq
      have both := congrArg (fun v => v ^^^ covered) eq
      exact done (by simpa [Nat.xor_assoc] using both.symm)
    let k := (wantedEdges ^^^ covered).log2
    have differs : (wantedEdges.testBit k ^^ covered.testBit k) = true := by
      rw [← Nat.testBit_xor]
      exact Nat.testBit_log2 δ
    have total := congrArg (fun w : Nat => w.testBit k) enough
    change ((extra.foldl (fun acc v => acc ||| id v) covered).testBit k) = _ at total
    rw [orFold_bit] at total
    have may : extra.any (fun w => w.testBit k) = true := by
      cases e : covered.testBit k <;> cases g : wantedEdges.testBit k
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
    have allowed : ∀ v ∈ front ++ back, v ∈ options := by
      intro v mem
      apply optionsCover v
      rw [shape]
      rcases List.mem_append.mp mem with hv | hv
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
    have still : (front ++ back).foldl (· ||| ·) (covered ||| picked) = wantedEdges := by
      rw [List.foldl_append, fold_left_or]
      simpa only [shape, List.foldl_append, List.foldl_cons] using enough
    have fail : (covered == wantedEdges) = false :=
      Bool.eq_false_iff.mpr fun ok => done (Nat.eq_of_beq_eq_true ok)
    simp only [coverEdges, fail, Bool.false_eq_true, ite_false]
    exact List.any_eq_true.mpr ⟨picked, optionsCover _ member,
      Bool.and_eq_true_iff.mpr ⟨yes, ih smaller allowed still⟩⟩

theorem support_of_ports {state : Prefix} {ports : List Nat} (few : ports.length ≤ 11 - state.wire)
    (before : ∀ w ∈ ports, w < state.wire) (included : pending state ⊆ ports)
    (separates : ∀ a b : Nat, a < 16 → b < 16 →
      (0x2f80 : Nat).testBit a ≠ (0x2f80 : Nat).testBit b →
      ∃ w ∈ ports, (wireAt state.words w).testBit a ≠ (wireAt state.words w).testBit b) :
    checkSupport state = true := by
  let must := pending state
  let extra := (ports.toFinset \ must.toFinset).toList
  have subset : must.toFinset ⊆ ports.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (included (List.mem_toFinset.mp hw))
  have nodup : must.Nodup := (List.nodup_range).filter _
  have cardMust : must.toFinset.card = must.length := List.toFinset_card_of_nodup nodup
  have size : ports.toFinset.card ≤ 11 - state.wire := (List.toFinset_card_le _).trans few
  have miss : must.length ≤ 11 - state.wire := by rw [← cardMust]; exact (Finset.card_le_card subset).trans size
  have more : extra.length ≤ (11 - state.wire) - must.length := by
    rw [show extra.length = (ports.toFinset \ must.toFinset).card by simp [extra]]
    rw [Finset.card_sdiff_of_subset subset, cardMust]
    omega
  have covered : mergeEdges state.words (must ++ extra) = wantedEdges := by
    apply lists_separate
    intro a b ha hb changeBit
    obtain ⟨w, present, diff⟩ := separates a b ha hb changeBit
    refine ⟨w, ?_, diff⟩
    by_cases already : w ∈ must
    · exact List.mem_append_left _ already
    · exact List.mem_append_right _ (by simp [extra, present, already])
  change (if must.length > 11 - state.wire then false else
    coverEdges ((11 - state.wire) - must.length) (mergeEdges state.words must)
      ((List.range state.wire).map fun w => edgeView (wireAt state.words w))) = true
  rw [ite_eq_right (by omega : ¬must.length > 11 - state.wire)]
  apply cover_complete (extra := extra.map fun w => edgeView (wireAt state.words w)) (by simpa using more)
  · intro v mem
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    have inPorts : w ∈ ports :=
      List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).1
    exact List.mem_map.mpr ⟨w, List.mem_range.mpr (before w inPorts), rfl⟩
  · simpa [mergeEdges, List.foldl_append, List.foldl_map] using covered

private theorem pending_unread {state : Prefix} {front : List (Nat × Nat)} {w : Nat}
    (reverse : state.reverse = front.reverse) (listed : w ∈ pending state) : w ∉ readBases front := by
  intro used
  obtain ⟨⟨a, b⟩, hgate, read⟩ := List.mem_flatMap.mp used
  have picked : (a / 2 == w || b / 2 == w) = true := by
    change w ∈ [a / 2, b / 2] at read
    simp only [List.mem_cons, List.not_mem_nil, or_false] at read
    rcases read with h | h <;> simp [h]
  have hit : (state.reverse.any fun g => g.1 / 2 == w || g.2 / 2 == w) = true :=
    List.any_eq_true.mpr ⟨(a, b), by simpa [reverse] using hgate, picked⟩
  have h := (List.mem_filter.mp listed).2
  rw [hit] at h
  cases h

private theorem truthIndex : ∀ j : Fin 16, tableIndex (rowInput j.val) = j.val := by decide +kernel

theorem actual_support {p : Projection} {front tail : List (Nat × Nat)} {state : Prefix}
    (ok : Logical p) (split : p.nodes = front ++ tail) (strict : front.length < 6)
    (width : state.wire = 4 + front.length) (words : state.words = aigWords front)
    (reverse : state.reverse = front.reverse) : checkSupport state = true := by
  let ports := (support (4 + front.length) tail).toList
  have size : ports.length ≤ 11 - state.wire := by
    have card := support_card ok split strict
    have length : front.length + tail.length = 6 := by simpa [split] using ok.length
    simp only [ports, Finset.length_toList]
    omega
  have inside : ∀ w ∈ ports, w < state.wire := by
    intro w listed
    exact width.symm ▸ (mem_support.mp (Finset.mem_toList.mp listed)).2
  have included : pending state ⊆ ports := by
    intro w must
    have before := List.mem_range.mp (List.mem_filter.mp must).1
    exact Finset.mem_toList.mpr (unread_in_support ok split strict (width ▸ before) (pending_unread reverse must))
  apply support_of_ports size inside included
  intro a b ha hb changed
  have different : (0x2f80 : Nat).testBit (tableIndex (rowInput a)) ≠ (0x2f80 : Nat).testBit (tableIndex (rowInput b)) := by
    rw [truthIndex ⟨a, ha⟩, truthIndex ⟨b, hb⟩]
    exact changed
  obtain ⟨w, member, separates⟩ := support_separates ok split strict ha hb different
  exact ⟨w, Finset.mem_toList.mpr member, by simpa [words] using separates⟩

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

def checkPruned : Nat → Prefix → Bool
  | 0, state => if checkSupport state then checkTail state else true
  | fuel + 1, state =>
    if checkSupport state then
      (pairs state.wire).all fun inputs =>
        match extendSorted state inputs with
        | none => true
        | some next => checkPruned fuel next
    else true

def checkPrunedFirst (first : Nat × Nat) : Bool :=
  match extendSorted initial first with
  | none => true
  | some state => checkPruned 3 state

def checkPrunedSecond (first second : Nat × Nat) : Bool :=
  match (extendSorted initial first).bind (extendSorted · second) with
  | none => true
  | some state => checkPruned 2 state

theorem verifyPrunedFirst {first : Nat × Nat}
    (checked : (viableSeconds first).all (checkPrunedSecond first) = true) :
    checkPrunedFirst first = true := by
  unfold checkPrunedFirst
  cases root : extendSorted initial first with
  | none => rfl
  | some state =>
    have width : state.wire = 5 := extendSorted_wire root
    simp only [checkPruned, width]
    split
    · apply List.all_eq_true.mpr
      intro gate member
      cases next : extendSorted state gate with
      | none => rfl
      | some child =>
        have active : gate ∈ viableSeconds first := by
          simp [viableSeconds, member, root, Option.bind, next]
        have result := List.all_eq_true.mp checked gate active
        change checkPruned 2 child = true
        simpa only [checkPrunedSecond, root, Option.bind, next] using result
    · rfl

structure StateOf (state : Prefix) (front : List (Nat × Nat)) : Prop where
  count : state.wire = 4 + front.length
  packed : state.words = aigWords front
  reverse : state.reverse = front.reverse
  seen : ∀ value, containsWord state.seen value = true →
    ∃ w < state.wire, careNorm (wireAt state.words w) = value
  roots : RootsComplete state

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
    {front rest : List (Nat × Nat)} {gate : Nat × Nat} (ok : Logical p)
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
  have frontBound : front.length < 6 := by
    have h := congrArg List.length sig
    rw [ok.length] at h
    simp only [List.length_append, List.length_singleton] at h
    omega
  have distinct := packedCare_fresh ok frontBound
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

private theorem follow {p : Projection} (ok : Logical p) (ord : FrontOrdered p)
    (extra : List (Nat × Nat)) {front rest : List (Nat × Nat)} {state : Prefix}
    (sig : p.nodes = (front ++ extra) ++ rest) (invariant : StateOf state front)
    (frontBound : front.length + extra.length ≤ 4)
    (checked : checkPruned extra.length state = true) :
    ∃ terminal, StateOf terminal (front ++ extra) ∧ checkTail terminal = true := by
  induction extra generalizing front state with
  | nil =>
    have ready := actual_support ok (by simpa using sig) (by simp at frontBound; omega)
      invariant.count invariant.packed invariant.reverse
    exact ⟨state, by simpa using invariant, by simpa only [List.length_nil, checkPruned, ready, ite_true] using checked⟩
  | cons gate extra ih =>
    have ready := actual_support ok (List.append_assoc front (gate :: extra) rest ▸ sig)
      (by omega) invariant.count invariant.packed invariant.reverse
    have split : p.nodes = (front ++ [gate]) ++ (extra ++ rest) := by
      simpa [List.append_assoc] using sig
    obtain ⟨next, extension, newState⟩ := advance ok split invariant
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
    simp only [List.length_cons, checkPruned, ready, ite_true] at checked
    have remaining := List.all_eq_true.mp checked gate chosen
    rw [sortedExtension] at remaining
    have short : (front ++ [gate]).length + extra.length ≤ 4 := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at frontBound ⊢
      omega
    have h := ih (front := front ++ [gate]) (state := next) (by simpa [List.append_assoc] using sig)
      newState short remaining
    simpa [List.append_assoc] using h

theorem classify_pruned (checked : (pairs 4).all checkPrunedFirst = true)
    {p : Projection} (ok : Logical p) (ord : FrontOrdered p) : p ∈ sortedRoster := by
  let front := p.nodes.take 4
  let tail := p.nodes.drop 4
  have count : front.length = 4 := by simp [front, ok.length]
  have tailCount : tail.length = 2 := by simp [tail, ok.length]
  let g₁ := tail[0]'(by omega)
  let g₂ := tail[1]'(by omega)
  have tailEq : tail = [g₁, g₂] := List.eq_getElem_of_length_eq_two _ tailCount
  have split : p.nodes = front ++ [g₁, g₂] := by
    have combined : p.nodes = front ++ tail := (List.take_append_drop 4 p.nodes).symm
    rwa [tailEq] at combined
  have checkedPrefix : checkPruned front.length initial = true := by
    rw [count]
    change (if checkSupport initial then (pairs 4).all checkPrunedFirst else true) = true
    rw [checked]
    simp
  obtain ⟨state, valid, hit⟩ := follow ok ord front (by simpa using split) initial_state
    (by simp [count]) checkedPrefix
  exact tail_mem ok split count (by rw [valid.count, List.nil_append, count])
    (by simpa using valid.packed) (by simpa using valid.reverse) valid.roots hit

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_0 : checkPrunedSecond (0, 2) (0, 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_1 : checkPrunedSecond (0, 2) (1, 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_2 : checkPrunedSecond (0, 2) (1, 4) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_3 : checkPrunedSecond (0, 2) (0, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_4 : checkPrunedSecond (0, 2) (1, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_5 : checkPrunedSecond (0, 2) (2, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_6 : checkPrunedSecond (0, 2) (3, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_7 : checkPrunedSecond (0, 2) (4, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_8 : checkPrunedSecond (0, 2) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_9 : checkPrunedSecond (0, 2) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_10 : checkPrunedSecond (0, 2) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_11 : checkPrunedSecond (0, 2) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_12 : checkPrunedSecond (0, 2) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_13 : checkPrunedSecond (0, 2) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_14 : checkPrunedSecond (0, 2) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_15 : checkPrunedSecond (0, 2) (6, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_16 : checkPrunedSecond (0, 2) (7, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_17 : checkPrunedSecond (0, 2) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_18 : checkPrunedSecond (0, 2) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x2_19 : checkPrunedSecond (0, 2) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_2 : checkPrunedFirst (0, 2) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (0, 2) = [(0, 3), (1, 3), (1, 4), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 8), (7, 8), (0, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_0x2_0, case_0x2_1, case_0x2_2, case_0x2_3, case_0x2_4, case_0x2_5, case_0x2_6, case_0x2_7, case_0x2_8, case_0x2_9, case_0x2_10, case_0x2_11, case_0x2_12, case_0x2_13, case_0x2_14, case_0x2_15, case_0x2_16, case_0x2_17, case_0x2_18, case_0x2_19, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_2 : checkPrunedFirst (1, 2) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (1, 2) = [] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_0 : checkPrunedSecond (0, 3) (1, 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_1 : checkPrunedSecond (0, 3) (1, 4) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_2 : checkPrunedSecond (0, 3) (2, 4) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_3 : checkPrunedSecond (0, 3) (0, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_4 : checkPrunedSecond (0, 3) (1, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_5 : checkPrunedSecond (0, 3) (2, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_6 : checkPrunedSecond (0, 3) (3, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_7 : checkPrunedSecond (0, 3) (4, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_8 : checkPrunedSecond (0, 3) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_9 : checkPrunedSecond (0, 3) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_10 : checkPrunedSecond (0, 3) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_11 : checkPrunedSecond (0, 3) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_12 : checkPrunedSecond (0, 3) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_13 : checkPrunedSecond (0, 3) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_14 : checkPrunedSecond (0, 3) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_15 : checkPrunedSecond (0, 3) (6, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_16 : checkPrunedSecond (0, 3) (7, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_17 : checkPrunedSecond (0, 3) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_18 : checkPrunedSecond (0, 3) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_19 : checkPrunedSecond (0, 3) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_20 : checkPrunedSecond (0, 3) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x3_21 : checkPrunedSecond (0, 3) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_3 : checkPrunedFirst (0, 3) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (0, 3) = [(1, 3), (1, 4), (2, 4), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 8), (7, 8), (0, 9), (3, 9), (4, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_0x3_0, case_0x3_1, case_0x3_2, case_0x3_3, case_0x3_4, case_0x3_5, case_0x3_6, case_0x3_7, case_0x3_8, case_0x3_9, case_0x3_10, case_0x3_11, case_0x3_12, case_0x3_13, case_0x3_14, case_0x3_15, case_0x3_16, case_0x3_17, case_0x3_18, case_0x3_19, case_0x3_20, case_0x3_21, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_0 : checkPrunedSecond (1, 3) (2, 4) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_1 : checkPrunedSecond (1, 3) (0, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_2 : checkPrunedSecond (1, 3) (1, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_3 : checkPrunedSecond (1, 3) (2, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_4 : checkPrunedSecond (1, 3) (3, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_5 : checkPrunedSecond (1, 3) (4, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_6 : checkPrunedSecond (1, 3) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_7 : checkPrunedSecond (1, 3) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_8 : checkPrunedSecond (1, 3) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_9 : checkPrunedSecond (1, 3) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_10 : checkPrunedSecond (1, 3) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_11 : checkPrunedSecond (1, 3) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_12 : checkPrunedSecond (1, 3) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_13 : checkPrunedSecond (1, 3) (6, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_14 : checkPrunedSecond (1, 3) (7, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_15 : checkPrunedSecond (1, 3) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_16 : checkPrunedSecond (1, 3) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x3_17 : checkPrunedSecond (1, 3) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_3 : checkPrunedFirst (1, 3) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (1, 3) = [(2, 4), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 8), (7, 8), (3, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_1x3_0, case_1x3_1, case_1x3_2, case_1x3_3, case_1x3_4, case_1x3_5, case_1x3_6, case_1x3_7, case_1x3_8, case_1x3_9, case_1x3_10, case_1x3_11, case_1x3_12, case_1x3_13, case_1x3_14, case_1x3_15, case_1x3_16, case_1x3_17, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_4 : checkPrunedFirst (0, 4) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (0, 4) = [] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_0 : checkPrunedSecond (1, 4) (2, 4) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_1 : checkPrunedSecond (1, 4) (0, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_2 : checkPrunedSecond (1, 4) (1, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_3 : checkPrunedSecond (1, 4) (2, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_4 : checkPrunedSecond (1, 4) (3, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_5 : checkPrunedSecond (1, 4) (4, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_6 : checkPrunedSecond (1, 4) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_7 : checkPrunedSecond (1, 4) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_8 : checkPrunedSecond (1, 4) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_9 : checkPrunedSecond (1, 4) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_10 : checkPrunedSecond (1, 4) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_11 : checkPrunedSecond (1, 4) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_12 : checkPrunedSecond (1, 4) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_13 : checkPrunedSecond (1, 4) (6, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_14 : checkPrunedSecond (1, 4) (7, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_15 : checkPrunedSecond (1, 4) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_16 : checkPrunedSecond (1, 4) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x4_17 : checkPrunedSecond (1, 4) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_4 : checkPrunedFirst (1, 4) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (1, 4) = [(2, 4), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 8), (7, 8), (3, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_1x4_0, case_1x4_1, case_1x4_2, case_1x4_3, case_1x4_4, case_1x4_5, case_1x4_6, case_1x4_7, case_1x4_8, case_1x4_9, case_1x4_10, case_1x4_11, case_1x4_12, case_1x4_13, case_1x4_14, case_1x4_15, case_1x4_16, case_1x4_17, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_0 : checkPrunedSecond (2, 4) (0, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_1 : checkPrunedSecond (2, 4) (1, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_2 : checkPrunedSecond (2, 4) (2, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_3 : checkPrunedSecond (2, 4) (3, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_4 : checkPrunedSecond (2, 4) (4, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_5 : checkPrunedSecond (2, 4) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_6 : checkPrunedSecond (2, 4) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_7 : checkPrunedSecond (2, 4) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_8 : checkPrunedSecond (2, 4) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_9 : checkPrunedSecond (2, 4) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_10 : checkPrunedSecond (2, 4) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_11 : checkPrunedSecond (2, 4) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_12 : checkPrunedSecond (2, 4) (6, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_13 : checkPrunedSecond (2, 4) (7, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_14 : checkPrunedSecond (2, 4) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_15 : checkPrunedSecond (2, 4) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x4_16 : checkPrunedSecond (2, 4) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_2_4 : checkPrunedFirst (2, 4) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (2, 4) = [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 8), (7, 8), (0, 9), (6, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_2x4_0, case_2x4_1, case_2x4_2, case_2x4_3, case_2x4_4, case_2x4_5, case_2x4_6, case_2x4_7, case_2x4_8, case_2x4_9, case_2x4_10, case_2x4_11, case_2x4_12, case_2x4_13, case_2x4_14, case_2x4_15, case_2x4_16, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_3_4 : checkPrunedFirst (3, 4) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (3, 4) = [] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_5 : checkPrunedFirst (0, 5) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (0, 5) = [] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_5 : checkPrunedFirst (1, 5) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (1, 5) = [] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_2_5 : checkPrunedFirst (2, 5) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (2, 5) = [] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_3_5 : checkPrunedFirst (3, 5) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (3, 5) = [] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_0 : checkPrunedSecond (0, 6) (1, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_1 : checkPrunedSecond (0, 6) (2, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_2 : checkPrunedSecond (0, 6) (3, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_3 : checkPrunedSecond (0, 6) (4, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_4 : checkPrunedSecond (0, 6) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_5 : checkPrunedSecond (0, 6) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_6 : checkPrunedSecond (0, 6) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_7 : checkPrunedSecond (0, 6) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_8 : checkPrunedSecond (0, 6) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_9 : checkPrunedSecond (0, 6) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_10 : checkPrunedSecond (0, 6) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_11 : checkPrunedSecond (0, 6) (2, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_12 : checkPrunedSecond (0, 6) (3, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_13 : checkPrunedSecond (0, 6) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_14 : checkPrunedSecond (0, 6) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_15 : checkPrunedSecond (0, 6) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_16 : checkPrunedSecond (0, 6) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x6_17 : checkPrunedSecond (0, 6) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_6 : checkPrunedFirst (0, 6) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (0, 6) = [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (2, 8), (3, 8), (0, 9), (2, 9), (3, 9), (4, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_0x6_0, case_0x6_1, case_0x6_2, case_0x6_3, case_0x6_4, case_0x6_5, case_0x6_6, case_0x6_7, case_0x6_8, case_0x6_9, case_0x6_10, case_0x6_11, case_0x6_12, case_0x6_13, case_0x6_14, case_0x6_15, case_0x6_16, case_0x6_17, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_0 : checkPrunedSecond (1, 6) (2, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_1 : checkPrunedSecond (1, 6) (3, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_2 : checkPrunedSecond (1, 6) (4, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_3 : checkPrunedSecond (1, 6) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_4 : checkPrunedSecond (1, 6) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_5 : checkPrunedSecond (1, 6) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_6 : checkPrunedSecond (1, 6) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_7 : checkPrunedSecond (1, 6) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_8 : checkPrunedSecond (1, 6) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_9 : checkPrunedSecond (1, 6) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_10 : checkPrunedSecond (1, 6) (2, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_11 : checkPrunedSecond (1, 6) (3, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_12 : checkPrunedSecond (1, 6) (4, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_13 : checkPrunedSecond (1, 6) (5, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_14 : checkPrunedSecond (1, 6) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_15 : checkPrunedSecond (1, 6) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_16 : checkPrunedSecond (1, 6) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_17 : checkPrunedSecond (1, 6) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_18 : checkPrunedSecond (1, 6) (5, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x6_19 : checkPrunedSecond (1, 6) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_6 : checkPrunedFirst (1, 6) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (1, 6) = [(2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (2, 8), (3, 8), (4, 8), (5, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_1x6_0, case_1x6_1, case_1x6_2, case_1x6_3, case_1x6_4, case_1x6_5, case_1x6_6, case_1x6_7, case_1x6_8, case_1x6_9, case_1x6_10, case_1x6_11, case_1x6_12, case_1x6_13, case_1x6_14, case_1x6_15, case_1x6_16, case_1x6_17, case_1x6_18, case_1x6_19, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_0 : checkPrunedSecond (2, 6) (3, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_1 : checkPrunedSecond (2, 6) (4, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_2 : checkPrunedSecond (2, 6) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_3 : checkPrunedSecond (2, 6) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_4 : checkPrunedSecond (2, 6) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_5 : checkPrunedSecond (2, 6) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_6 : checkPrunedSecond (2, 6) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_7 : checkPrunedSecond (2, 6) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_8 : checkPrunedSecond (2, 6) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_9 : checkPrunedSecond (2, 6) (0, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_10 : checkPrunedSecond (2, 6) (1, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_11 : checkPrunedSecond (2, 6) (4, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_12 : checkPrunedSecond (2, 6) (5, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_13 : checkPrunedSecond (2, 6) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_14 : checkPrunedSecond (2, 6) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_15 : checkPrunedSecond (2, 6) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_16 : checkPrunedSecond (2, 6) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_17 : checkPrunedSecond (2, 6) (5, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x6_18 : checkPrunedSecond (2, 6) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_2_6 : checkPrunedFirst (2, 6) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (2, 6) = [(3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 8), (1, 8), (4, 8), (5, 8), (0, 9), (1, 9), (2, 9), (4, 9), (5, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_2x6_0, case_2x6_1, case_2x6_2, case_2x6_3, case_2x6_4, case_2x6_5, case_2x6_6, case_2x6_7, case_2x6_8, case_2x6_9, case_2x6_10, case_2x6_11, case_2x6_12, case_2x6_13, case_2x6_14, case_2x6_15, case_2x6_16, case_2x6_17, case_2x6_18, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_0 : checkPrunedSecond (3, 6) (4, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_1 : checkPrunedSecond (3, 6) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_2 : checkPrunedSecond (3, 6) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_3 : checkPrunedSecond (3, 6) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_4 : checkPrunedSecond (3, 6) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_5 : checkPrunedSecond (3, 6) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_6 : checkPrunedSecond (3, 6) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_7 : checkPrunedSecond (3, 6) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_8 : checkPrunedSecond (3, 6) (0, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_9 : checkPrunedSecond (3, 6) (1, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_10 : checkPrunedSecond (3, 6) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_11 : checkPrunedSecond (3, 6) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_12 : checkPrunedSecond (3, 6) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_13 : checkPrunedSecond (3, 6) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x6_14 : checkPrunedSecond (3, 6) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_3_6 : checkPrunedFirst (3, 6) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (3, 6) = [(4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 8), (1, 8), (0, 9), (1, 9), (3, 9), (4, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_3x6_0, case_3x6_1, case_3x6_2, case_3x6_3, case_3x6_4, case_3x6_5, case_3x6_6, case_3x6_7, case_3x6_8, case_3x6_9, case_3x6_10, case_3x6_11, case_3x6_12, case_3x6_13, case_3x6_14, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_0 : checkPrunedSecond (4, 6) (5, 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_1 : checkPrunedSecond (4, 6) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_2 : checkPrunedSecond (4, 6) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_3 : checkPrunedSecond (4, 6) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_4 : checkPrunedSecond (4, 6) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_5 : checkPrunedSecond (4, 6) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_6 : checkPrunedSecond (4, 6) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_7 : checkPrunedSecond (4, 6) (0, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_8 : checkPrunedSecond (4, 6) (1, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_9 : checkPrunedSecond (4, 6) (2, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_10 : checkPrunedSecond (4, 6) (3, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_11 : checkPrunedSecond (4, 6) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_12 : checkPrunedSecond (4, 6) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_13 : checkPrunedSecond (4, 6) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_14 : checkPrunedSecond (4, 6) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_15 : checkPrunedSecond (4, 6) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x6_16 : checkPrunedSecond (4, 6) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_4_6 : checkPrunedFirst (4, 6) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (4, 6) = [(5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (0, 8), (1, 8), (2, 8), (3, 8), (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_4x6_0, case_4x6_1, case_4x6_2, case_4x6_3, case_4x6_4, case_4x6_5, case_4x6_6, case_4x6_7, case_4x6_8, case_4x6_9, case_4x6_10, case_4x6_11, case_4x6_12, case_4x6_13, case_4x6_14, case_4x6_15, case_4x6_16, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_0 : checkPrunedSecond (5, 6) (0, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_1 : checkPrunedSecond (5, 6) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_2 : checkPrunedSecond (5, 6) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_3 : checkPrunedSecond (5, 6) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_4 : checkPrunedSecond (5, 6) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_5 : checkPrunedSecond (5, 6) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_6 : checkPrunedSecond (5, 6) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_7 : checkPrunedSecond (5, 6) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_8 : checkPrunedSecond (5, 6) (5, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x6_9 : checkPrunedSecond (5, 6) (6, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_5_6 : checkPrunedFirst (5, 6) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (5, 6) = [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (1, 9), (2, 9), (5, 9), (6, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_5x6_0, case_5x6_1, case_5x6_2, case_5x6_3, case_5x6_4, case_5x6_5, case_5x6_6, case_5x6_7, case_5x6_8, case_5x6_9, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_0 : checkPrunedSecond (0, 7) (1, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_1 : checkPrunedSecond (0, 7) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_2 : checkPrunedSecond (0, 7) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_3 : checkPrunedSecond (0, 7) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_4 : checkPrunedSecond (0, 7) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_5 : checkPrunedSecond (0, 7) (2, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_6 : checkPrunedSecond (0, 7) (3, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_7 : checkPrunedSecond (0, 7) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_8 : checkPrunedSecond (0, 7) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_9 : checkPrunedSecond (0, 7) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_10 : checkPrunedSecond (0, 7) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_0x7_11 : checkPrunedSecond (0, 7) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_0_7 : checkPrunedFirst (0, 7) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (0, 7) = [(1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (2, 8), (3, 8), (0, 9), (2, 9), (3, 9), (4, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_0x7_0, case_0x7_1, case_0x7_2, case_0x7_3, case_0x7_4, case_0x7_5, case_0x7_6, case_0x7_7, case_0x7_8, case_0x7_9, case_0x7_10, case_0x7_11, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_0 : checkPrunedSecond (1, 7) (2, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_1 : checkPrunedSecond (1, 7) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_2 : checkPrunedSecond (1, 7) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_3 : checkPrunedSecond (1, 7) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_4 : checkPrunedSecond (1, 7) (2, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_5 : checkPrunedSecond (1, 7) (3, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_6 : checkPrunedSecond (1, 7) (4, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_7 : checkPrunedSecond (1, 7) (5, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_8 : checkPrunedSecond (1, 7) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_9 : checkPrunedSecond (1, 7) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_10 : checkPrunedSecond (1, 7) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_11 : checkPrunedSecond (1, 7) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_12 : checkPrunedSecond (1, 7) (5, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_1x7_13 : checkPrunedSecond (1, 7) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_1_7 : checkPrunedFirst (1, 7) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (1, 7) = [(2, 7), (3, 7), (4, 7), (5, 7), (2, 8), (3, 8), (4, 8), (5, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_1x7_0, case_1x7_1, case_1x7_2, case_1x7_3, case_1x7_4, case_1x7_5, case_1x7_6, case_1x7_7, case_1x7_8, case_1x7_9, case_1x7_10, case_1x7_11, case_1x7_12, case_1x7_13, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_0 : checkPrunedSecond (2, 7) (3, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_1 : checkPrunedSecond (2, 7) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_2 : checkPrunedSecond (2, 7) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_3 : checkPrunedSecond (2, 7) (0, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_4 : checkPrunedSecond (2, 7) (1, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_5 : checkPrunedSecond (2, 7) (4, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_6 : checkPrunedSecond (2, 7) (5, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_7 : checkPrunedSecond (2, 7) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_8 : checkPrunedSecond (2, 7) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_9 : checkPrunedSecond (2, 7) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_10 : checkPrunedSecond (2, 7) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_11 : checkPrunedSecond (2, 7) (5, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_2x7_12 : checkPrunedSecond (2, 7) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_2_7 : checkPrunedFirst (2, 7) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (2, 7) = [(3, 7), (4, 7), (5, 7), (0, 8), (1, 8), (4, 8), (5, 8), (0, 9), (1, 9), (2, 9), (4, 9), (5, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_2x7_0, case_2x7_1, case_2x7_2, case_2x7_3, case_2x7_4, case_2x7_5, case_2x7_6, case_2x7_7, case_2x7_8, case_2x7_9, case_2x7_10, case_2x7_11, case_2x7_12, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x7_0 : checkPrunedSecond (3, 7) (4, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x7_1 : checkPrunedSecond (3, 7) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x7_2 : checkPrunedSecond (3, 7) (0, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x7_3 : checkPrunedSecond (3, 7) (1, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x7_4 : checkPrunedSecond (3, 7) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x7_5 : checkPrunedSecond (3, 7) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x7_6 : checkPrunedSecond (3, 7) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x7_7 : checkPrunedSecond (3, 7) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_3x7_8 : checkPrunedSecond (3, 7) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_3_7 : checkPrunedFirst (3, 7) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (3, 7) = [(4, 7), (5, 7), (0, 8), (1, 8), (0, 9), (1, 9), (3, 9), (4, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_3x7_0, case_3x7_1, case_3x7_2, case_3x7_3, case_3x7_4, case_3x7_5, case_3x7_6, case_3x7_7, case_3x7_8, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_0 : checkPrunedSecond (4, 7) (5, 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_1 : checkPrunedSecond (4, 7) (0, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_2 : checkPrunedSecond (4, 7) (1, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_3 : checkPrunedSecond (4, 7) (2, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_4 : checkPrunedSecond (4, 7) (3, 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_5 : checkPrunedSecond (4, 7) (0, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_6 : checkPrunedSecond (4, 7) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_7 : checkPrunedSecond (4, 7) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_8 : checkPrunedSecond (4, 7) (3, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_9 : checkPrunedSecond (4, 7) (4, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_4x7_10 : checkPrunedSecond (4, 7) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_4_7 : checkPrunedFirst (4, 7) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (4, 7) = [(5, 7), (0, 8), (1, 8), (2, 8), (3, 8), (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_4x7_0, case_4x7_1, case_4x7_2, case_4x7_3, case_4x7_4, case_4x7_5, case_4x7_6, case_4x7_7, case_4x7_8, case_4x7_9, case_4x7_10, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x7_0 : checkPrunedSecond (5, 7) (1, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x7_1 : checkPrunedSecond (5, 7) (2, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x7_2 : checkPrunedSecond (5, 7) (5, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem case_5x7_3 : checkPrunedSecond (5, 7) (7, 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_5_7 : checkPrunedFirst (5, 7) = true := by
  apply verifyPrunedFirst
  rw [show viableSeconds (5, 7) = [(1, 9), (2, 9), (5, 9), (7, 9)] from rfl]
  simp only [List.all_cons, List.all_nil, case_5x7_0, case_5x7_1, case_5x7_2, case_5x7_3, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem all_sorted_checked :
    (pairs 4).all checkPrunedFirst = true := by
  rw [show pairs 4 = [(0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7)] from rfl]
  simp only [List.all_cons, List.all_nil, first_0_2, first_1_2, first_0_3, first_1_3, first_0_4, first_1_4, first_2_4, first_3_4, first_0_5, first_1_5, first_2_5, first_3_5, first_0_6, first_1_6, first_2_6, first_3_6, first_4_6, first_5_6, first_0_7, first_1_7, first_2_7, first_3_7, first_4_7, first_5_7, Bool.true_and]

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem sorted_roster_complete {p : Projection} (ok : Logical p) (ord : FrontOrdered p) :
    p ∈ sortedRoster := classify_pruned all_sorted_checked ok ord

end L126597.ZeroInsertion.BinaryOrder.Check

namespace L126597.ZeroInsertion.BinaryOrder

private def staysInRoster (p : Projection) (cut : Nat) : Bool :=
  if (nodeAt p (cut + 1)).2 / 2 < 4 + cut then decide (exchange p cut ∈ rawRoster) else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem swaps_checked : rawRoster.all (fun p => (List.range 3).all (staysInRoster p)) = true := by
  decide +kernel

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

end L126597.ZeroInsertion.BinaryOrder

namespace L126597

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn (x : Fin 6 → Bool) : Bool :=
  (765892898928494728 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem upper : HasCircuitSize 6 fn 12 := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [witness, FanInTwo]

end L126597

namespace L126597

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ReaderSupport.Readers
open ReaderPath ZeroInsertion

private theorem lane_value :
    ∀ lane : Fin 3, Cofactors.f4 true (tapeInput lane) = (2 : Nat).testBit lane.val := by
  decide +kernel

theorem lowerFiveOfTapes
    (floorFalse : ∀ s, HasCircuitSize 4 (Cofactors.f4 false) s → 8 ≤ s)
    (floorTrue : ∀ s, HasCircuitSize 4 (Cofactors.f4 true) s → 9 ≤ s)
    (normalize : ∀ C : Circuit, Least 4 (Cofactors.f4 false) C.gates C.output →
      C.gates.length = 8 → C.output = 11 →
      ∃ (p : Projection) (phases : Nat) (addr : Nat → Nat), Admissible p phases ∧ TapeModel C p phases addr)
    (classifier : ∀ (p : Projection) (phases : Nat), Admissible p phases → excludeProjection p = true) :
    ∀ s, HasCircuitSize 5 Cofactors.f5 s → 11 ≤ s := by
  intro s fits
  by_contra! small
  obtain ⟨witness, legal, within, evaluates⟩ := fits
  have atTen : HasCircuitSize 5 Cofactors.f5 10 := ⟨witness, legal, within.trans (by omega), evaluates⟩
  obtain ⟨C, cut, a, b, marks, markOutput, low, length, last, cutBound, aBefore, bBefore, _,
    outputMark, high⟩ := specialized_splice floorFalse floorTrue atTen
  obtain ⟨p, phases, addr, ok, model⟩ := normalize C low length last
  refine excluded_splice (a := a) (b := b) model ok low.hcl (by omega) (by omega) (by omega) marks markOutput
    outputMark (classifier p phases ok) ?_
  intro lane
  exact (high (tapeInput lane)).trans (lane_value lane)

theorem lowerTwelveOfTapes
    (floorFalse : ∀ s, HasCircuitSize 4 (Cofactors.f4 false) s → 8 ≤ s)
    (floorTrue : ∀ s, HasCircuitSize 4 (Cofactors.f4 true) s → 9 ≤ s)
    (normalize : ∀ C : Circuit, Least 4 (Cofactors.f4 false) C.gates C.output →
      C.gates.length = 8 → C.output = 11 →
      ∃ (p : Projection) (phases : Nat) (addr : Nat → Nat), Admissible p phases ∧ TapeModel C p phases addr)
    (classifier : ∀ (p : Projection) (phases : Nat), Admissible p phases → excludeProjection p = true) :
    ∀ s, HasCircuitSize 6 Cofactors.f6 s → 12 ≤ s :=
  Cofactors.lift6 (k := 11) (by decide) (lowerFiveOfTapes floorFalse floorTrue normalize classifier)

end L126597

end PEqualNP.Outside.V_meta_126597__k12

open PEqualNP.Outside.V_meta_126597__k12.L126597

theorem PEqualNP.Outside.V_meta_126597__k12 :(
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (765892898928494728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
      ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (765892898928494728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t
  ) := by
  exact ⟨upper, lowerTwelveOfTapes Leaf8.lower Leaf9.lower
    (fun C least size last => by
      obtain ⟨p, phases, addr, ok, model, _⟩ := ZeroInsertion.tape_of_minimum (C := C) least size last
      exact ⟨p, phases, addr, ok, model⟩)
    (fun _ _ ok => by
      apply ZeroInsertion.roster_excluded
      refine ZeroInsertion.BinaryOrder.roster_of_raw ?_ ok.phaseRange ok.budget
      apply ZeroInsertion.BinaryOrder.raw_roster_complete_of_sorted
        (fun _ legal order => ZeroInsertion.BinaryOrder.Check.sorted_roster_complete legal order)
      exact ZeroInsertion.BinaryOrder.Logical.ofAdmissible ok)⟩
