import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94058__k9
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def tbl (n : ℕ) (a : ℕ) : BFn n := fun x => a.testBit (PEqualNP.MetaComplexity.tableIndex x)
def pt (n : ℕ) (a : ℕ) : Fin n → Bool := fun i => a.testBit i.val

private lemma lLC {α : Type _} {a : α} {l : List α} : (a :: l).length = l.length + 1 := List.length_cons
private lemma lLA {α : Type _} {l1 l2 : List α} : (l1 ++ l2).length = l1.length + l2.length := List.length_append
private lemma fUN {α : Type _} [DecidableEq α] {β : α → Sort _} {f : ∀ a, β a} {a b : α} {v : β a} (h : b ≠ a) :
    Function.update f a v b = f b := Function.update_of_ne h v f
private lemma fUS {α : Type _} [DecidableEq α] {β : α → Sort _} {f : ∀ a, β a} {a : α} {v : β a} :
    Function.update f a v a = v := Function.update_self a v f
private lemma nAA (a b d : Nat) : a + b + d = a + (b + d) := Nat.add_assoc a b d
private lemma lMMp {α β γ : Type _} {g : β → γ} {f : α → β} {l : List α} :
    (l.map f).map g = l.map (g ∘ f) := List.map_map
private lemma lGD {α : Type _} (l : List α) (d : α) {i : Nat} (h : l.length ≤ i) :
    l.getD i d = d := List.getD_eq_default l d h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def q3 (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma zd (gs gs' : List Gate) (w : List Bool) :
    q3 (gs ++ gs') w = q3 gs' (q3 gs w) := by
  simp [q3, List.foldl_append]

private lemma y1 (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, q3 gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [q3], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : q3 (g :: gs) w = q3 gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

private lemma qu (gs : List Gate) (w : List Bool) :
    (q3 gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := y1 gs w
  rw [ht]; simp [hl]

private def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private lemma q8 {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [lGD _ _ (by simp; omega), lGD _ _ (by omega)]

private lemma z0 {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by simp

private lemma z2 {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by subst h; simp

private def yb {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

private lemma q71 {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

private lemma kf {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ yb L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ := q71 _ _ _

private def zb {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [yb L g]) L

private def qr (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

private def q207 {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

private lemma k6 {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), q207 x y L w w' →
      q207 x y (zb gs L) (q3 gs w) (q3 gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [yb L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [z0] at hj
      rw [h1, z0, h2, z0]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a, ha, hi⟩))
    · rw [q8 _ _ _ _ hjl] at hj
      rw [q8 _ _ _ _ (by omega), q8 _ _ _ _ (by omega)]
      exact h3 j hj

private lemma j4 {n : ℕ} (x y : Fin n → Bool) :
    q207 x y (qr n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [qr], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [qr, hjn])
    simp [hjn, hx]
  · rw [lGD _ _ (by simp; omega), lGD _ _ (by simp; omega)]

private def vg (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

private lemma q107 (g : Gate) (F : ℕ → Bool) :
    (vg g).op.eval ((vg g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [vg]
  cases inputs <;> simp [GateOp.eval]

private def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

private lemma q45 (g : Gate) (h : Ok g) : NOk (vg g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [vg]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [vg]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [vg]

private lemma jd (gs : List Gate) : ∀ w : List Bool, q3 (gs.map vg) w = q3 gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : q3 ((g :: gs).map vg) w = q3 (gs.map vg)
        (w ++ [(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : q3 (g :: gs) w = q3 gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, q107, ih]

private abbrev Stat := Sum Bool ℕ
private def ze (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false
private def qn (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m
private def wr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)
private def ko (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)
private def ji (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)
private def qg (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => ko m ins
  | GateOp.or => ji m ins
  | GateOp.not => wr m ins
  | _ => (none, Sum.inl false)

private lemma q151 (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (qg op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [qg] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [ko, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [ji, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp_all [wr, Ok]
    subst g; simp
  · simp at hg
  · simp at hg

private lemma jh (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (qg op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> simp_all [qg, ko]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> simp_all [qg, ji]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [qg, wr]

private lemma kn (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, qn w.length s) :
    qn (w.length + (qg op w.length ins).1.toList.length) (qg op w.length ins).2 ∧
    ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2 = op.eval (ins.map (ze w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [qg, ko, qn, ze, GateOp.eval]
    · cases a <;> simp_all [qg, ko, qn, ze, GateOp.eval, q3]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;> simp_all [qg, ko, qn, ze, GateOp.eval, q3]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [qg, ji, qn, ze, GateOp.eval]
    · cases a <;> simp_all [qg, ji, qn, ze, GateOp.eval, q3]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;> simp_all [qg, ji, qn, ze, GateOp.eval, q3]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [qg, wr, qn, ze, GateOp.eval]
    · cases a <;> simp_all [qg, wr, qn, ze, GateOp.eval, q3]

private def qa (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(qg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2 ++ (qg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

private def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (qa n) acc

private lemma k4 (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (qa n acc g) := rfl

private lemma wy (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [k4, ih (qa n acc g) (by simp [qa]; omega)]
    exact q8 _ _ _ _ (by omega)

private lemma y2 {α : Type} (o : Option α) : o.toList.length ≤ 1 := by cases o <;> simp

private lemma q156 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (qa n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact q151 _ _ _ g' (by simpa using h1)

private lemma q29 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (qa n acc g)
    have h2 : (qa n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [qa, lLA]
      have := y2 (qg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [k4, lLC]; omega

private lemma zt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [k4, lLC]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (qg g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply jh
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (qa n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (qg g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := q29 n gs (qa n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [qa]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [qa]
          rw [q8 _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (qa n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [qa, lLA]
        have := y2 (qg g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

private lemma km {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, qn m s → qn m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

private lemma jg (w t : List Bool) : ∀ s : Stat, qn w.length s → ze (w ++ t) s = ze w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

private def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    qn (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

private lemma j7 (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (q3 gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := q3 acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', qu, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := qg g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (ze w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, lMMp]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : q3 (acc.2 ++ r.1.toList) y = q3 r.1.toList w' := by rw [zd]
    obtain ⟨t, ht, _⟩ := y1 r.1.toList w'
    refine ⟨by simp [qa, hl], ?_⟩
    intro i
    show qn (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      ze (q3 (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, lLA, ← nAA]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [z0, hl, z0]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [q8 _ _ _ _ hil, q8 _ _ _ _ (by omega)]
      refine ⟨km (by omega) _ (hi i).1, ?_⟩
      rw [ht, jg _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

private def qd (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

private lemma q159 (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (qd n b, []) := by
  refine ⟨by simp [qd], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [qd]
    rw [z2 _ _ _ _ l1, z2 _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [qd]
    rw [q8 _ _ _ _ (by omega), q8 _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, qn, ze, q3]
    · rw [lGD _ _ (by omega), lGD _ _ (by omega)]
      exact ⟨trivial, rfl⟩

private lemma q134 (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']; simp

private lemma jr (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (zb gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [z0]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (kf L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [q8 _ _ _ _ hjl]; exact h j hj

private lemma q74 (m j : ℕ) (h : j < m) : (qr m).getD j ∅ = {⟨j, h⟩} := by simp [qr, h]

private lemma yi (n : ℕ) : ∀ j : ℕ, j ≠ n → Fin.last n ∉ (qr (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (qr (n + 1)).getD j ∅ = {⟨j, hlt⟩} := q74 (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [lGD _ _ (by simp [qr]; omega)]; simp

private lemma q115 (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map vg with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact q45 g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (q3 gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, jd, ← hev x]; rfl
  set acc := elim n gs (qd n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [q134]
    exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
  have hval : ∀ y : Fin n → Bool,
      ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := zt n n gs (qd n b, []) hnok (by simp [qd])
          ⟨b, z2 _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, wy n n _ gs _ (by simp [qd])] at hst
          have hb : (qd n b).getD n (Sum.inl false) = Sum.inl b := z2 _ _ _ _ (by simp)
          rw [show ((qd n b, ([] : List Gate))).1 = qd n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := jr n gs (qr (n + 1)) hread (yi n) C.output hout
        have hag := (k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (j4 _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [fUN this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, q156 n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

private def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m
private def jt (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩
private def q174 (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (jt n m π), wmap n m π C.output⟩
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

private lemma q182 (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (jt n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (jt n m π g).op.eval ((jt n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [jt, lMMp]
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
      split <;> omega
    rw [he, hw, z0, z0]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split <;> omega
    rw [lGD _ _ (by simp; omega), lGD _ _ (by simp; omega)]

private lemma q184 (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih => intro W W' h; exact ih _ _ (q182 n m π W W' g h)

private lemma q183 (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [lGD _ _ (by simp), lGD _ _ (by simp; omega)]

lemma yn {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨q174 n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [jt] using (ok g0 hg0).2⟩
  · simpa [q174, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    exact (q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output

lemma elimSwap (n : ℕ) (f : BFn (n + 1)) (p : Fin (n + 1)) (b : Bool) (g : BFn n) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, g y ≠ g y')
    (heq : ∀ y : Fin n → Bool, f (Fin.snoc y b ∘ ⇑(Equiv.swap p (Fin.last n))) = g y)
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n g s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := yn (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨y, y', hy⟩ := hnc
    refine ⟨y, y', ?_⟩
    simpa only [heq] using hy
  obtain ⟨s', hs, h'⟩ := q115 n (fun x => f (x ∘ σ)) b s hdep' hnc' hg
  have hfun : (fun y : Fin n → Bool => f (Fin.snoc y b ∘ σ)) = g := funext heq
  rw [hfun] at h'
  exact ⟨s', hs, h'⟩

def fn (x : Fin 7 → Bool) : Bool := (28033641033945925648176449507896530231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [14]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 9 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def rows : List ℕ := [0,1,2,3,4,5,6,7]
def F : List (List ℕ) := enc2 3 4 (rowFun 3 (tbl 3 23)) rows

def c_Kw : List Nat := [
  0x11320000000000000000360261311301aa03507b07a00005b00012f05a12e12d0000340000000790000e407812c12b00000003300001f0001a90491a812a12912812700000012600000008d0ae0ad0000000001250ac00000007700000000012402c0000590000001a71a60580e30761a51230000000000ab02b0751220e20001a400008c1211a30741a200000000008b1a11a019f07300000019e0721200570aa07100019d19c11f11e11d0000000000e119b0a900000005605508a11c00019a19902511b11a0001980480321191970000541960e00700000001950000a800006f00000019406e0df0de0001181171160000001930a70001150dd1140001130000000000890dc0db00000005300000000000002a0001121111100da00a03101700900300200600500100b004,
  0x10000000940000000000000000000000000000930000000000001571561550001d11d01cf0001541531520000001511ce00000000000000015007d1cd1cc00000000000005f0f00000ef1cb0b20ee0000ed09214f00000000000000003914e0001ca14d0001c90000911c81c71c61c51c400000005e0b114c1c314b1c214a0001c10001c01bf1be0000ec0001bd1bc1490001481471460eb14500c0380b00081bb1440000ea1430af0001ba0001b90e91420900000000001410e80001400001b80e71b71b613f0001b51b41b300013e1b213d0001b113c00000007c0000000000e61b00000001af05d0000001ae0000e500013b13a13900000000003700013800000000000000000004b08f1ad1371ac0000000000000000200181361351ab08e00000000005c00013404a133,
  0x11e91711e80000000001e70000001e617016f0000f90f803d00000016e0bb16d0f70f604c16c0000000ba0b90001e516b16a0190b81e41e31e20000f516903c1680001670f40b70001e10001661650001640000970001e00000000b60001630000000001621610000001df0000f30b50960000000001600000001de0001dd15f15e15d0f20000000000001dc15c0001db0000000000821da0000000000f10b40621d90000001d815b0000810000000000801d700000000007f00000000015a0b30000000000000281d602700000000007e09500003b00000000000000000000000000006100000000000000000000000000002d0000000000000001d500000000000003a0001d40000000000000000000150001d30001d2000000159158000000060000000000000000000000,
  0x10000000000001f40000000000000001800000000000000000001f30000000000000000a20d00cf0ce00000000017f00000000000000000017e0000000000000000cd0cc0000000000cb0ca0c90c800000000000006a04017d00000000002f0000000a10a017c00000000001600000006900f0c700000002900000009f00000000009e06800000e0c600003f01b06700000000d00000017b00000000009d0660110000001f20000000000c506502100000017a00000000006402e00017900000010609c0000000000001050001f11f01780001ef0c40000c300010410317700009b04f1020000001ee17609a1010990c20001000c11750c004e1ed0bf04d0ff0000000000be0bd1740fe0fd1ec0000000001730981720fc0fb0000fa0001eb0630830000bc03e0001ea000000,
  0x100000000000000000000000000000000000000000000000000000000000000021019200000000000000000000000000000000000000000019100000000000000000000000000000000000000000001e03020f19010f06d00000006c00000020e18f00020d10e10d0d908800010c0470a601a00000010b08718e0860a500000000000000000000018d01d10a20c20b20a0002090000000000000000000000002082070002060000000000000000000000140240a40850d805205104604518c20518b20418a2030000000000000000d702310910806b1891881872022010000000000001861850d61841071832000d51ff0441fe0430001fd1820421fc0001fb0d40841810a31fa0000000d31f91f81f70000000d20410130220100000d101200701c0000000501f61f5000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214213212000000000000000000211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
noncomputable def c_K : List Nat := unpack 12 c_Kw

def c_S0 : List Nat := [
  0x10422660cb26817d11f0a250f0d206d0c526d0a140a0c74050cd20606100604f4a80834070ce2280b70280d04ca0d34090cf24a0c004a0d140d0cc4010c93ff0c84030ca0004ed06a18e00811503311318e31500c06e0040690631172073bb1551be21411d0d411b0431190422660cb26a17e11f0a250f0d206d0c526d0a140a0c74050cd20606100604f4a80834070ce2280b70280d04ca0d34090cf24a0c004a0d140d0cc4010c93ff0c84030ca0004ed06a1bc1fd00811703411520d11318e31600d06e0040690633bb1561c00d911d0d41c71ff11b0431c51fe1190421c31fd2660cb11f0a21c918050f0d206d0c526d0a140a0c74050cd20606100604f4a80834070ce2280b70280d04ca0d34090cf24a0c004a0d140d0cc4010c93ff0c84030ca0004ed06a1bc1be214,
  0x10004a820c2010041570d201615b1b41591b31571b200015c3620c81f440a0c80002750d11f340a0c80002730d017f40a0c80002710cf1f240a0c800026e0a10a140a0c800026d0ce17e40a0c800026a0cd17d40a0c80002680cb0cb40a0c80002660cc18050f0c70001c90a20a250f0c700011f0ca1f950f0c700006d0c91f550f0c700040a0c81fa4ed1fd00050f0c71f84ed1fd0001a50c51f74ed1fd0000fb0c01f64ed1fd00004b0b700811708d11507a11307931b00e31701a06a18e11f0a250f0d206d0c527117f26d0a140a0c74050cd2060614070ce11904200604f2280b74090cf11b0434a80830280d024a0c011d0d44ca0d304a0d14030ca3ff0c84010c940d0cc0004ed1fd01031203206e0041120080690631172061152053bb1541bc1fd11d0d411b043119,
  0x119d1800f904c2022ef0700f00020f90d70f70440f518a0f31894ed1fd0fb0c000024419b0d40d43a01ca39b1c40002442032471a204819f17f1250f80020f710d2fc1780f510c0f30d80f108704c0000470fb04906239b1c739805d1a20091a11ce19f15319d15219b1510fb0c004b0b71a50c500024425223022320f2242473a617e1042fb07604c0000f00020470fd0f90d70f70440f518a0f318939d1c804b0b70fb0c04ed1fd00025024904819b17d0020f50560f710d0f920c2ee0f90f30d80f108704c0001a11c60470fb19b0ed19d0b10fb0c004b0b70002442032471a20483a139a0d40050af0dc0ad0862b40f100800300307d0b118435513900701b0b30060004a820a2010041561590d315f2b70a60080030ac00500307d0b10d50af10635513800701b0b3006,
  0x102620420920720322522717f17f03017d02217b1081791070d40a41c32081810404cb04350f0c700011811b4a80f61a017e17e03017f1c017d1bf17b1be1791bd00018020f3840f90f904c0512ef11f0f60020f518a0f11890f30fb0f902339e14e1a000919d18019f17f0491051a31cf3a617e2460933bc1f12250e324b0143c103e24f02c3c506823103631f03f19b0d44ed1fd0fb0c01a50c52680cb2750d12710cf26d0ce0001c724425211b06b22320f20020720331218e0000470fa04d10c2f119f04b0b700024704819e0f518a0000471ec04d0872f40e104b0b700024a19a04839f0f11890000470fa04d0d82f119e04b0b700024704819c0f30fb0580f20022f80c20f108704c0000470fb0f90840f70450f520439b1c30fb0c004b0b74ed1fd00024e19a247048,
  0x100f18100b37e00700017d0d22d50e70010d10de0cf0dd2cc16202600a02b19f0d319e22a04922204831806731002d06800406b19406f0100251df3120e33771b63790e70290210d70120d50224cb00f18100b37e00726e0a12660cc06d0c92680cb00017d11b22513f0010d10a50cf01917913f3790e717b08f37b1410d70120d50224cb00f18100b37e00700017d0d202b19f04b02a06a2d40244cb00f18100b37e00700017d22b0d319e0310d20012d20180d10a50cf01902a00a02716d22d01722902531b00e31701a38014517913f3790e717b08f37b1410290210d70120d50224cb00f18100b37e0072710cf26d0ce00017d11b02406b1941940d40012cf1650d30460d10a50cf01902a00a17d0ae1791430251e017b08f37c0e937e03737b0e80290210d70120004ca,
  0x10030031db0090862b411335e1b01570e43571ad00000620a00415b0ad0a20d91c718c1c31091c90a250f0c700006e1bc1be1c41c011d14118c11c0081c60d911912f1c31d111307911507a1bd1571bf15850f0c711f0ca1c90a200011a06e3163c01c41161c020713f16402a06a2cf0a70d219422513f4cb00f18100b37e00700017d11b0e70010d119a0cf11b2d916e2d716c22f08e22d01731d09f31b00e06a00406f00d3171302290f402400a0270b922b1412d50e702b19f37d0ae3801453821bc0290210d70120d50224cb00f18100b37e00706906431307722513f2730d02710cf06d0c926d0ce2680cb00017d11b0d219400406b19406f02802516a31813306906431307722513f06d0c926e0a12680cb00017d11b2d422b1410010d111a0cf1190d70120d50224cb,
  0x10ad0a235513a15a0161590d31570d22001940050f220f13720d13620b13411800811d1413620c815d0110b30064a904f00706120713f1c11d411708d1c51d21bf1581bd15711507a11307931f03f31d09f3c506831b00e3c103e31701a11f0ca2750d12730d02710cf26d0ce00011a22906e06b1450270081832ab1100ae0050ad19235a1af1580161571840b118c15b1450b300615d0114a904f00706100020620a20c0042001940030031d70090862b00da00706100020600415635b0ad1920270081822ab10f0ac0050af1060b30060004a82000b01571840161591841570d515d0110004a815a0b118c0270081852ab1110b00050af0d90ad0a20b30064a904f00000620a20c00420015b1450030031dc00910a2b619236013d15905c3591ae00000620c00415b0af0d9,
  0x10af1390851a30900f902339b1c51a00a40f71102070f020307e2b00da2ac0290d50224cb00f18100b37e00711b0e74ed1fd00017e17d2254a820111824b1c21c404c2440090ad13800004704c0490822f502a2ee07104b0b700020124b04c2442060f71100050af0520ad0292af0802ad07e0080030050263550d90030942ab0a20b106115d0110b300600701b20813120412c20212a2001294a904211800811d1411c51d31c11561bf1551bd1541171281151271131263c209d3180673140653120643ba06331002d06800406b14511f0ca26e0a126a0cd2680cb2660cc06d0c900011a22a22906e10f01615b13a15913915713800015c3550d90050af1100ad10f0000b20b02ab0a21850091da15a18c2b21120004a82090b10610b32b10880080030b000500307d0af0d9,
  0x100600017e17d0d34a82010a20a20b11110000b22ab1381140b00052b515c0af1390ad1382261672d10df2241642cf0a70b300624a0351c501c20a13a24501e04d01d1c310924e01f11c00811503331500c11303231301011703431600d31a0151191a731102006e10f2280182d303102a06a22b19e11b0e70d50224cb00f18100b37e0072660cc2710cf26d0ce2680cb11f0ca26a0cd50f0c700017e17d0d34a820100911000004704e0490822f902b2ee0710f60a41a111004b0b700017e0d44a820111824f1c204c24420a13a00004709a0490623a31cb39814b04b0b700020124f04c24420a1a11100851a30380f902339d1c91a00a40f71102070f02050802b00db2ae0520d50224cb00f18100b37e00711b0e74ed1fd00017e17d2274a820111824b1c21c404c244009,
  0x10182d303102a06a4cb00f18100b37e00722b19e11b0e711f0ca26d0ce26a0cd2680cb2660cc00017e17d0d34a811810901615913b15b0e535e15b35a15a20a1aa2061a931600d31a0152710cf26d0ce00006f15c0031561190a400004906204709a39805d3a307c1a200919f05019d0450f60a41a11101c501c1c310924e01f11c0080d50222220b52cd06d22d0f72d605431a01511303231301011503331500c11703431600d06e10f2280182d303102a06a4cb00f18100b37e00722b19e11b0e72010a219b0d404b0b71a50c54ed1fd50f0c711f0ca26d0ce26a0cd2680cb2710cf00017e17d0d34a804c2441181110851a305d0f90233991c24cb00f18100b37e00711b0e74ed1fd00017d2232001c41a111000300502600911000307d00701b3550d915d0112ab1380b3,
  0x14a80a411703411503311303231a01531600d31500c31301031102006e10f22d0f72280182220b522b19e02a06a2d60542d30312cd06d4cb00f18100b37e00711b0e71a50c54ed1fd50f0c711f0ca2710cf26d0ce26a0cd2680cb2660cc00017e17d0d310900004906204709a39805d3a307c04b0b700022322c24f04c2441a30a201615905c1570e415b07b35907f35715935d08100400300311020512d20312b2091321181090090272010a22ab13815d0110b300600701b31301031500c31902806e10f2280182d303102a06a4cb00f18100b37e00722b19e11b0e726e0a126a0cd2680cb00017e17d0d34a80a413c36015e1560a420c1ab31c02e2730d000006f15c11900311011104d01d24501e11c00831102011303231301011503331500c11703431600d06e10f228,
  0x102a4a90412010710f60020f30730f10720f50742f30bc2f10972ef0822f70992f41740480000470be39f0912290f437d0ae0d70120d50224cb00f18100b37e0070d31090f90130fb0c004b0b74ed1fd00017e17d04c24424b24f25124624c2481a302513a01615913b15b0e535e15b35a15a00020715c15620b00313915d00200320c0ab0050b22fa1f02b70a62ac0293a51500ac00522f0f80b11910af1902d90a80b30064a904100017e0d42511a30250490f72020060080cf11100a02716202516100037602802a2cc22310f0010d10de0cf0dd0000d60d40d22cd0a40091a102319f0a319d0840f80854cb00f18100b37e00711b0e71a50c54ed1fd00017d19a1c41a206a00919f0a319d0840f80851a30a219b0d424501e04d01d1c501c24e01f11c0081190421a1181,
  0x102e19b0d40fb0c004b0b74ed1fd50f0c72730d02710cf26e0a126d0ce26a0cd2680cb00017e17d06f04c24411d11302600400320013b00701b2ab1380b30063550d915d0114a90410000d60d40d22462481a30270470f72080080020f00050af0db0b11140ad1132b10f02b515c00020720b0b200911206e2cf0960ce0012250900d106f39b1712d10b62f008a2270382020b239d1732ac0292f208b0ac00520407f0af18335805c15801615718415b07b0b111235d0812b31d900400300902700701b15d0112ab1380b30064a90410000d60d40d22462481a30270470f720800220013b01615905c15b07b35907f35d08100400300313920a02b2f81033a307c15718422d0f50b120f2d70890d00010cf1110090272ab13815d0110b30060071d520508b20308a209057206,
  0x120a1bd20950f0c700006e11d00f00f24501e11c00811900b11703411503311303231600d31500c31301031102011b0e711f0ca26d0ce26a0cd2680cb2660cc00017e17d06f02201d04c11300017d06f17e11d24400f01615905c1570e415b07b35907f35715935d08100400300311015d01100701b20512d20312b00920e2091324a904231301031500c31902826e0a126a0cd2680cb00006f11900b13c36015e1561390020f000911215d0110b300620c0ab20a02b20905720602a4a90410f60020f10760f30580f50742f71002fa0c32f804e2f404c0460000491753a005e22a0b902600a02513a0f90131a206a24905a24d05b2470781c501c25004a24e01f24a0350290210d70120d50224cb00f18100b37e00702b19f0d310931301031500c31600d31902831a01531c,
  0x11042fc1780f710e0fb0c000024a24e25025223000904d02200811708d11507a11307931b00e31701a06a00406902d3110421190e411d00f06f02211b0e711f0ca2710cf26d0ce06d0c92660cc00017e17d06a00811712811512711312611f0ca00011a11c1183110420050af0520ad0292af0802ad07e0080030b106100502600307d20813120412c20212a20012931806731406531206431002d06800406b06a3550d92ab13815d0110b300600701b4a904226e0a126a0cd2680cb2660cc06d0c900006e1190e40050b10880ad0862b00b30af10a0080031590d300307d1570d22001940050f220f13720d13620b13420712f31f03f31d09f31b00e31701a00701b0b30063620c83550d915d0114a90422750d12730d02710cf26d0ce00011906b06a1411c501c1c120b1bf,
  0x10020f50560f30a92ee03d0460000f11890490bf19b1490f902339e14e39814b1a017e0fb0c004b0b74ed1fd00017e11824a11b24504c4a82012070f607d0020f50560f30a90f10702ee03d0460000491020f90233a21cc1a017e0f707d0fb0c004b0b74ed1fd00017e11824e11b22224504c4a820b1090bb0460003990b00491761a20092f81231a105119f05019d04519b04404b0b71a50c54ed1fd00024e22224504c20b0f707d0bb0460003990b00491771a20092fa1241a105119f05019d04519b0440f607d04b0b71a50c54ed1fd00017e11825011b22224504c4a820d0f00020f50560f30a90f10702ee03d0460000491ef0f90233a41cd1a017e0fb0c004b0b74ed1fd00017e11825011b24504c4a820d0f607d0020f50740f30580f10760f91252f40ff2f80c22fa,
  0x10010d519c0d311e0d111d0cf11c2db1e702400a0271e83840f90002300280d618002a20f0d30460d20a42cc0b50d510b17d06a00017e0d622202b0b018c15b0e50b000535a1d80af0db0ad0da0b30060004a82070052b00a90a904d02200017e11824a24e25025211b23022224500907d0091a30b019f14a19d1c119b1493981ea04800004703d2ef07d1a11810f70414a811004b0b71a50c500011824a24e25011b22224517e00904c0a90020f919d0f50560f30a90f10700fb0c00002220f62ef07d0bb0460003990b004904d1a20092f40aa1a105119f05019d04519b0440f607d2060b32b10880b00050af10a1590d320b1090ad0861570d220d0f00050262000273550d92ab13815d0110b300604b0b71a50c54ed1fd00017e11824a24e25011b22224500904c4a8110,
  0x100017e2252270d602b0da0010cf0a80d10892d81e62d603c0d510b0d304602a00a0270db02516137707d2220483100da1810400d701202902122f08e22d0174cb04311a00811708d11507a11307931d09f31b00e31701a17d06a1c618d11f0ca2730d02710cf26d0ce4ed1fd00017e11811c06b0e503017b1bb1791443831e538116d17d06a00017e22c22e1800270db03017b1b517913e17d06a00017e18037707d0050b11170af1160ad1150000b22b804f0050b11170af1160ad1152b90950020030050f23620c815d0110b30064a904f0071de20f0d302b0b000907d2440923ba1792231a824b0143c103e24f02c3c50682510603c70a025303a3c906923103631f03f0290210d70121810404cb0432660cc2750d12730d02710cf26d0ce00017e1181c706b11b3100da,
  0x14ed1fd00017e4ca04c24824424624c24f2511a322c0da0da0d31870004ca0d402a1790850091a102319f0a319d0840f80851a50c54ed1fd0004ca11a1c419a1a20e50da0d318717803017b0dd22c13522712e02b02f17d06a31500c31a0150290211810400d507d2710cf26a0cd00017e06f4ca11b0de00a0250f60270f33810ea37a08f00002802a22622d17b0dd0010cf2000d12010d70120004ca0d402a0d21790da03017b10817910717d06a18104000017e4ca0d507d03017b1081791070d40010d306d0d10de0cf0dd2cc10f02b0da37707d1810400d70120290212220484cb04322605922407711a04231406531206431002d06800406b0e511d00f17d06a26a0cd2680cb2660cc06d0c900017e11806e0db0010d106f0cf06e2d103b2cf1650d510b0d304617d06a,
  0x12680cb2730d02710cf26e0a12660cc00017e1184ca03000300315d0050b22b70a62ac0290ac0050091120b11910af1900b300600701b20c0ab20602a20308a20a02b4a90410f60020f10760f30580f50742f11712fa0c32f804e2f404c39a0900460002240960490bd2ce06e02600a39c0380ce0010250f62260dd0d11860d31883810ea17a03017908517d06a0290210d70121810400d507d0f90130fb0c004b0b74ed1fd00017e4ca04c24824624b24f2511a322d02a08f11102400a0ce0010270f30d11860d318837a08f17a0301790850090272ab1380b300600701b20308a2010714a90410f60022270380f10720f50750f305839d0bd2f10972f70992f81032ef08204800004709a02b0b03a307c2230a217d06a0290210d70121810400d507d0f90130fb0c004b0b7,
  0x10300020f10720f50750f30732f10972f70992f30bc04800004706a25004a24e01f24d05b24a03524707824905a04d01d11c0080f704111b0430f91fc4a80834ca03011703411503311303231c02e31a01531902831600d31500c31301006e0db2680cb26a0cd26d0ce26e0a12710cf2730d011f0ca04b0b70fb0c000017e11807d0020f10760f30580f50742fa0c32f804e2f404c0fb0c00000f80f624b24f25104706a09122916939e0be2d21180460000d00010490620cf11b39805d2d70f72220b00d304602a08f22c0da1a20e519b0d425004a24e01f24d05b24a03524707824501e24905a04d01d1c501c11c00811b0de0d507d0d701217d06a31102031902831a01531c02e11303231301011503331500c11703431600d06e0db04b0b750f0c711f0ca26d0ce26a0cd,
  0x10280f10722f10972470783130100f901304d01d0f30732f30bc24905a31500c2ef08222305d3990621a20e519b0d424501e31102011b06b1c501c06e00f0d702102908f17e00b4cb01150f0c72660cc0fb0c026a0cd4ed1fd2680cb26e0a126d0ce00011d0492060b01840b10d54a90410002001570a90050ad0290af0520b10882ad0b22af1d62b00a90b301b4a90410002042022070050a21930d40a42cc0b50d30460d702100022220017c02b0400404cb0110001810120124cb0110000d70210214cb01100002908f0d915d0060003550850c815d00600036204f04f0b301b0002b80831380b301b0002ab07d0834a90410004cb0110114a904100015d0060064a90410000b301b01b4a90410000070431fb17e00b0004a904107d11903000017e00b0e406f00b000119,
  0x12d10b602600a0250f622c07c3a21033811462f902b20b1390020030050a22060b01570a90d50d602b04017d00737f0af00902720905720107120308a20508b0f600222703822b05e0f10722250900f50750f307322305d39d0bd3a11752f109739b1722f70992f30bc3990622ef08224707831301024905a31500c24d05b31902824e01f31a0150f90131a20e519b0d424501e31102011b06b1c501c04d01d06e00f0d702102908f17e00b15d0060070434cb0112ab07d0fb0c04ed1fd50f0c72660cc2710cf26e0a126a0cd2680cb00011d0490b20010cf06e0d30310d106f2cf0962d21e32d10b602600a0250f422809139e17437d1422f502a24a03531600d22509039b17222703839d0bd0d50d602b04017d00737f0af2090572010710f60020f50752f709924d05b319,
  0x106205e22a0b93a110037e0372f605720813b24707831301024905a31500c24d05b31902820102600400300300700911220602a2f404c20a02b2f804e0f606a0460000490b224e01f31a01524a03531600d25004a31c02e0f90131a20e519b0d424501e31102011b06b1c501c04d01d06e00f17e00b0d70213550852ab07d4ed1fd4cb01150f0c72660cc2730d026d0ce2710cf04b0b70b301b00704326e0a126a0cd2680cb00011d0d40d202705d0a915613920109420602a2f404c20a02b2f804e0f606a0460000490b224e01f31a01524a03531600d25004a31c02e0f90131a20e519b0d424501e31102011b06b1c501c04d01d06e00f15d0062ab07d4ed1fd4cb01150f0c72660cc2730d026d0ce2710cf04b0b700011d0030070010cf06e0d30240d106f2cf0962d50b8,
  0x101615b07b35d0812090572f71003a005e22a0b802600a0251682d40242d30310d206224905a31500c24d05b31902822809139e0be1570a920102600400300300700911220602a2f404c20a02b2f804e0f606a0460000490b224e01f31a01524a03531600d25004a31c02e0f90131a20e519b0d424501e31102011b06b1c501c04d01d06e00f17e00b15d00602908f3550852ab07d4ed1fd4cb01150f0c72660cc2730d026d0ce2710cf04b0b70b301b00704326e0a126a0cd00011d02a05d0010cf0a80d10892d80f82d60f502400a02705d22c07c3a209a24e01f31a01522e1503a41ee0460000490b204d01d25004a31c02e1a20e519b0d424501e31102011b06b1c501c06e00f0d50d60d702102908f17e00b4cb01150f0c72660cc2730d004b0b72710cf00011d02a0d2,
  0x102b22606a11b01f01615b13d1591b13611dd0040030031391570a900902720d0eb20a1462061422011b738314838014437c1b937713e15d0060070432ab07d17e00b00017901e0010d51990d10a50cf0192080af17b1ba1791430d702117e00b00002b0d22d437f01d16b2d50b800002b02722a01c18d4ed1fd11d0070001c600f1970d40012d31690cf0190d10a50d304602a05d17914817b0ea17d0ae3820eb38014737c0e920c0ab20a02b22809120602a0f606a2fa0c32f804e39e0be2f404c0460000490b20f90131a20e519b0d425004a24e01f24a03524501e04d01d31c02e31a01531600d31102011b06b06e00f1c501c0d702117e00b04b0b74ed1fd4cb0112730d02710cf26d0ce2660cc50f0c700011d00703839d1732260f32f208b37a1b820407f35805c158,
  0x106a01f0fb0c004b0b74ed1fd1c600f2750d111a03226a0cd00002b0d52260f60200091a102319f0a319d08419b0d70f80204ed1fd1a50c50000d50f61a20300020f52130f12110f32120fb0c04cb0110000d50f61a20f80200020f50740f30580f10760f918f2f40ff2f80c22fa10424b0143c103e24f02c3c50682510603c70a00fb0c01c600f2730d02710cf26d0ce00002b06b0f604d00800e06a01f31a01722c03c22703b2d70892d006f2710cf11a03200002b0d100700811708d11507a11307931b00e31701a06a00406f02006902d31104211903011f0ca11d0072710cf26d0ce06d0c92660cc00011a03200811703411503311303231600d31500c31301011903011f0ca11d00726d0ce26a0cd2680cb00011a06f02006506800431505906f02f26a0cd06d0c9000,
  0x100f26d0ce26a0cd06d0c911a0320d702117901e17e00b00002b22b0f71a30340000491020470fc24f02c24805f3c50c63be09c06800406b00e3a214f31a01704b0b71c600f2710cf26a0cd06d0c911a03200006e2f21a304c22d0200050ad1820b10d50af1060b301b4a904100000815701601615905c15b07b35907f35d08100400300313915d00600704300020800820420720b15601f14d1a200939c0fd1a105104600004d0fe04904d2f208b2f40aa19f05019d04519b0440f60202060472d201824b01422902524805f3c103e31701a3be17a20419506a01f3150592d01671a50c54ed1fd04b0b71c600f11a03226d0ce26a0cd00002b0d52260330020f508c0f30ad0f10ac2fd09b0480000470fd39d14d0f90131a203004d00824805f3be17a31505925303a3c9069,
  0x10242d504b0fb0c00d702117901e00002b22b04d02b0040690c606b00e3c402c31a01724e0c222c03c2f902b2d705520b01f20603504c0511a00091a303419f05019d04519b04406f02f20903737f01d2050532d103b22603315701600906c0d40010d10070cf0190d30242d504b06d0c92710cf1c600f11a0324ed1fd1a50c50d702117901e17e00b00002b22b0f702a00406906606b01a3c001431602524a0ff2280182f502a2d304706f02f06d0c926d0ce1c600f11a03200002b0d50f704d2060350000490bf0470fc24b01424805f3c10663be09c06800406b01a39e0ec3160252280182d304720701f20a0552d603c22d02004d10d1a10ee3a005e06f02f20903737f01d15701600906c2f31202050532d103b2260330d40010d10070cf0190d30242d504b04b0b71c6,
  0x106639e0ec3160252280182d304720701f20a0552d603c22d02004818a2f31a206f02f20903737f01d2050532d103b15701600906c19f14c39c0381a20300f702a2260330d40010d10070cf0190d30242d504b04d02b2460933bc0c41c600f26d0ce11a0322680cb0d702117901e17e00b00002b22b0690f50350182290252d304731706620701f3c001420a05524a04d2d603c04800022d02004703d2f40e12f31a12ef07006f02f20903737f01d2050532d103b22603315701600906c1a20300f702a0d40010d10070cf0190d30242d504b04d02b2440923ba06311a03226d0ce1c600f04b0b72660cc0d702117901e17e00b00002b22b0690f10340020f510c0f30d80f10870f918f19b0ed19d0b13a005e19f14c39c0381a20300f702a2260330d40010d10070cf0190d3,
  0x10b74ed1fd1c600f11a03226e0a106d0c92750d10d702117901e17d01d00002b0f601f0e711a03200017d01d01f20a0552060472d603c2d201822d01722902531b00e31701a06a0040690201570162050532d103b22603300906c0d400120903737f01d0d30242d504b0cf01906f02f0d100711a0322710cf26d0ce06d0c90d702117e00b17901e00002b22b02a02c24e1023c50c63a214f31a01722c03c2d705520b01f2060472d20182290253170663c001424a04d0480fb2f41210f20020f50350f10342460933bc0c420903737f01d2050532d103b22603315701600906c19d0b13a005e0f901304d02b1a20300f702a0d40010d10070cf0190d30242d504b1c600f2710cf11a03226d0ce0fb0c02680cb0d702117901e4ed1fd17e00b00002b22b06902001424a0bf3c1,
  0x10f70070d617e00b4cb01102b0080000d500600004703d04904d04d1012ef11f2f40aa2f60570f601f24418e31307722517f2220402020a220102600400300313920e19b20a0552060472da1e92d603c2d201820505324c03925303a23103622d01724b0142290252d103b1570163c209e3c906931f03f31b00e3c103e31701a22603320819800906c06a0040d40010690670d304602701c2d416b31904922b02a0d100706f02f0cf01904b0b711a0321c600f17e00b4cb01117d01d2ab07d35508500704315d00626e0a12750d12710cf26d0ce06d0c90d702117901e00002b0080020f508c0f30ad0f10ac2fd09b0480000470980f90133a10ef04d0081a20300d40010d30460cf0190d100725303a3c906924c0393c209e06a00406906706f02f31904922b02a0fb0c004b,
  0x10133a10ef24c0393c209e31904904d0220080030030950050b420f0d323103631f03f25303a3c90692510603c70a024f02c3c506824b0143c103e0f70070fb0c004b0b74ed1fd1c600f26d0ce2710cf2730d02750d111a0322b808302b00802908f0d702118101200704336204f26e0a100022a06b1a30160050af0dc0ad0860b10612b40f11570d22080e220b12320d1242f61ed2f91762fb1770480000470983a10ef1a20091a105119f05019d04519b04424c0393c209e31904904d02225303a3c90692510603c70a024f02c3c506824b0143c103e2000270080030030950050b420f0d323103631f03f0b301b4a904104b0b71a50c54ed1fd2ab07d2b808302b00802908f0d702118101211a0322750d100704336204f1c600f26d0ce2710cf2730d026e0a100022a06b,
  0x10270110091a102319f0a319d0841a50c54ed1fd00019a1a20f900700a0270b902516022204837e0372cd0a43101792080ee0d32103bb0921a000924503d19f18b2ef0560f400219d0b119b0ed0f91a50f31a40f11223a00982f60c10460000490181a30160f700704d0220080030030950050b420f0d324c03925303a23103625106024f02c24b0143c209e3c906931f03f3c70a03c50683c103e31904902908f02b00811a03217e00b0d50060d70212660cc4cb0111c600f1a50c54ed1fd0fb0c004b0b70070432b808336204f18101226e0a12750d12730d02710cf26d0ce00022a06b0190231a00090f800219f15319d15219b1510f508c0f30ad0f10ac3a71052fd09b4ed1fd1a50c50fb0c00002520f61a20490180020f508c0f30ad0f10ac2fd09b0480000470980f9,
  0x122f08e22d01731f03f31d09f31b00e06a00406902d3110482231602d80e02d60542cd06d0d20010b10610d111a0cf1192080af2d416a37e1e40b301b0070432b808336204f17e00b1810120d702102908f02b00811a0322750d12730d02710cf06d0c906f0102660cc0d50064a904122a00c00002500d02826e0a131800d00006f01013311a03222a00c00031800d0010cf0a80d10890d30312d80f82d60f52d216802400a02701122e1ac22c13522813031c02e31a01531600d06e00406b0190690673190490d50060d702102908f02b00811a0322730d02710cf26d0ce06d0c926e0a100022a00c0240d20010d106f0cf06e2d10b62cf0962d50b82250e331301022712e31500c06e00406b0190690673190490d50060d702111a03226a0cd26e0a106d0c92680cb00022a,
  0x131a01722c0ba2d605431e0362301702da11e0f700a1c600f11a0320260112750d106f01006d0c92710cf0000d304900d00004904d0470c12f40aa2f70e204d10e24c0393c209d20906124b0143c10663160252281e237c0e92060b32b10880b00050af0522af0802040e837a1662260593140652d10df0ad0292ad07e2021403781632240773120642cf0a70080030030940050262000e637610f22204831002d2cd06d06800406b00e31a01722c0ba2d605404b0b71c600f06f01006d0c92710cf11a03202601126d0ce17e00b3550852ab07d02908f02b0082660cc0070430b301b2680cb26a0cd4a904126e0a10000d30f700a00a02b00802908f02500d0000260110050ad0a60af0dc2b615f2b40f10080030030950050b420d0eb20b14720f0d338316e38116c231036,
  0x116337610f25106024f02c24c03924805f2260592460932240772440922220483c717b3c50c63c209d3be09c3140653bc0c43120643ba06331002d06800406b00e31c08e31a01722e16f22c0ba2d80e02d60542d10df2cf0a72cd06d4ed1fd0fb0c01a50c504b0b74a90410b301b0070432ab07d35508517e00b02601102b00802908f1c600f11a0322730d02710cf26e0a126a0cd2680cb2660cc06d0c906f0100000d300c0020f30730f10872f30fe04c0000470c10f91a60f507524c0393c209d0f700a19b17d04900d24805f3be09c2510603c717b06800406b00e31a01722c0ba2d605431c08e22e16f2d80e00fb0c004b0b722a00c1c600f11a0320260112730d006f01006d0c92710cf26a0cd26e0a10000d32f60121d01a20183a710525303a3c917c06800406b00e,
  0x100f3bc0120002460100921c600f3ba01000024400404811a03231000400022200d06631600d26d0ce0680150003c101909d26e0a10680150003c201809c26a0cd0680150003be01706526a0cd0680150003140160c42680cb0680150003bc0120632660cc0680150003ba01002d2660cc06801500031000400406f01006d0c906b01200006801501a26d0ce31600d00006b01202511a03222800e00031600d1e10260112d200d00022800e0010d11180cf1960d300c0d50060d70210002d200d0a40d70210d50060d300c0002cd00a0130f80021a200919f14a0f50561a10ee3980bb2ee03d3a009804600004d1010f11220f30fb2f601219d18019b17d04900d0f700a2090610b00050af0520ad0292af0802ad07e0080030050260030942040e82021402000e637a166378,
  0x10d70f80020f30040f10030f50014ed1fd0fb0c00000f604c0060fb04904d19d2032f412124601024b0184ed1fd00004c0f300400004904d04703d2f40e12ef07004b0b724b01824400400004c0f100318a04909b19f18b2fc08c2460102530034ed1fd00004c0f500103a1c600f3c900100025300317c0680152750d131e0030003c900103611a03223000100031e0031700260112da0030002300010010d111d0cf11c0d300c0d50060d70210002da00300300500b00704300300a0000080080263550852ab07d20000800000500b0942ab07d20000800000300a0e617e00b37601400020000810f2cd00a02908f02b00822200d0003760140141c600f3c101900024b0180391c600f3c201800024c01705f1c600f3be01700024801605911a0323140160002260120931c6,
  0x10522af0020000af0010292ad0010000ad0030614a90412080030000b10000800080082040000002af00207e0080082020020002ad0010e20f60012f60040002080031200f60012f20030002040001a00f60012f00000002020020c124c0170460020002f60040fc2480160460020002f20030fa2460100460020002f000000004d00604b0b70490030000460020bf24b01839e0020000490030ec22800e1a200a00039e0020091a50c519b00219d00319f0041a10070001a200a0510f60014ed1fd04d0060001a100710e0080080f600100004d0060504ed1fd0f600100019f0040454ed1fd0f600100019d0030444ed1fd0f600100019b0020020f50750f10720f91a30f30732f71012f11eb2f30fe04c0060fb0c022601224c0172460102480160000f60010071a301319b,
  0x10050b301b0ad0030b10000af001000002]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 12 c_S0 (by decide +kernel)

theorem lb_leaf : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (tbl 3 23) t → 5 ≤ t :=
  size_of_unsat2 3 4 (tbl 3 23) rows (by decide) unsat

theorem lb_3 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (tbl 4 5943) t → 6 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 3 (tbl 4 5943) ⟨3, by decide⟩ true (tbl 3 23) t
    ⟨pt 4 5, by decide +kernel⟩ ⟨pt 3 3, pt 3 0, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_leaf s' hsub
  omega

theorem lb_2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (tbl 5 389494583) t → 7 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 4 (tbl 5 389494583) ⟨3, by decide⟩ true (tbl 4 5943) t
    ⟨pt 5 21, by decide +kernel⟩ ⟨pt 4 3, pt 4 0, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_3 s' hsub
  omega

theorem lb_1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (tbl 6 1672866496880523063) t → 8 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 5 (tbl 6 1672866496880523063) ⟨3, by decide⟩ true (tbl 5 389494583) t
    ⟨pt 6 53, by decide +kernel⟩ ⟨pt 5 3, pt 5 0, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_2 s' hsub
  omega

theorem lb_0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (tbl 7 28033641033945925648176449507896530231) t → 9 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 6 (tbl 7 28033641033945925648176449507896530231) ⟨3, by decide⟩ false (tbl 6 1672866496880523063) t
    ⟨pt 7 1, by decide +kernel⟩ ⟨pt 6 3, pt 6 0, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_1 s' hsub
  omega

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 9 ≤ t := lb_0

end PEqualNP.Outside.V_meta_94058__k9

theorem PEqualNP.Outside.V_meta_94058__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28033641033945925648176449507896530231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28033641033945925648176449507896530231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_94058__k9.upper, PEqualNP.Outside.V_meta_94058__k9.lower⟩
