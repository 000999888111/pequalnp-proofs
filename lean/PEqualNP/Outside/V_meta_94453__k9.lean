import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94453__k9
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

def fn (x : Fin 7 → Bool) : Bool := (4441185277605664303156237560398174071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [11, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [14]] 15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 9 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def rows : List ℕ := [0,1,2,3,4,5,6,7]

def F : List (List ℕ) := enc2 3 4 (rowFun 3 (tbl 3 23)) rows

def c_Kw_0 : List Nat := [
92649663922864611672802889966667132179692143082690957825256856698267217853679720609948119667900915057851199242796649101809721431474518167343798685383432096537059820387121963892599761170791248157122509961490405638186519826393061121665215380368026515559860410294734020962175778591475507243666501022255065075713,
89887249794558605321530038019699836223270472849347663532662693505000812115259243956415436457775764877730018526844730851829050992483224255988774061463420832419476243246299384704675394572923238772116037294401723133900063746839643233891019696268364573388206821008742451850160402802033862301830983099563179640896,
89888365962696700115546461048826364712445169524646842128343396279231400906185956166924150605148482621904147034064814259893211545080153526744619382379781493755330290283869186317571765185335218963238676290793133141205307585790783358736430461164209199171888929950504500178282707941096287831214689504793123346554,
89884659182401804261544411159918657996598152551294352377663091674389205213761945298834862478233732414677068096005398656255501533671666500846092147501881732072851233600677580768618141603134049039287867209248754499405336420802524071781025704462698567845745734119774009716553330639983615559711845804202077978624,
89884656744434649157958459840821657325770004767431457948129035498640911705372993718803497979960660681567864377110052187190503555066148936409517187819206456172129385616593962013805702109773847260351350351042015289120479194720187151932383198392195348444152528064979663360012688650877689279021714207578803099882,
103183024647523635004010970948226052861659102043775679895795488493324979240775759325486126669598271546184961892127598016845781478520589861509065669768102238282785089229161879872609311557289295900774008117455127783826806464454902052918556806748655127189350217040283976007224963846087198896528133003733834932483,
106087585137813761586579082872881759815786607330608055514627412822513245121403894624843684145916792982163006849709961656398582844169700197036581540249849114544424700961139750285573277293202224356827227934689902953172878665406749009312309772791706747693971843503196907564829906831072975980286777392172404148528,
108063554631203762599721844102499569391110768700789174754767498310120058722132023467527870319889695682974226840808981234747813943874998710655778956238052312827291327059746740569332051380392273227527696459523246952510737023276883484752100440547256034790384358390861818539837502644733958746301910538255206158336,
89894412224390718051530269790294230699386414711317881966615584569091742214138631557488431982696212233642867617151871480452894990016105299250150045738966640942121970004252508026634797073236197911617893739876413077126190041131287800494133658754772336509906217702588711140118698564830095959925557111818389815296,
112355826278580868502717698807715233393474747143945847247443220937212702897722401116726933164531856593909426750902102498450862021197261340185644363831719297684688525066783056055462994851062494420338954825724450954853932322933661359604008850867099413292011753478969137939702827474243911910734085433455752923592,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715783913656524081625647256742600837732385654374409810169212000939493312210105688742079195737553871182131738352119614279105964692138005466191244883359042658437698049,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407216538992174111601631076810941976259757472371647314549353078802535997797752734205466277604666361921317954064741268902633698107034970856672983887909223817302528404136227483156480,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
2494800386918399764570465891296048207584314075544321926878184053046514864836205082231197456865794626361678058555240619054965547485491992075923964747856039275400007091188857095646922151805453733978316695930679904991663513068901087986111069085560055196883901133594695052052948119037930012409856]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
109218040943416317211743027439022669435364959685937170862500247333572836370025582264697519059148636249838168151405612276387710333914001553828465860055714658329663412718593368419450063740308970666600578472528400144497747045018309886035992069705889150325301932469328139618151494194095944767223992018300123869716,
108076755724531127354743343879768383556386574006193871112901983581515141281546982519375138022915485362498122331937843398084834455484174456884988173245533351287128842356978903177329803232246624283652092672902741495337908974029479448427543793897743345834057144382652897976399480190462352323887585671344619728970,
124785071889193611736672267568493548269567946627465672460101590721964714294676519936742918327385045174465382505302997076116889130681202458134357446689526496976170471353531016823766884825742447414593219160054116744503226329356741966610027387369361978003173842196356545640321429409154684478809810942915399994378,
117414846140255583444537404072863919476540745350529982571453267128087301944761033354559282658389986709843316916504490190311741533944850897065027818345582237929210191922128081521943210801008862648431951032289668408994188304283512409494636864758164786204836589116535642145519613457297648324784596189653603227769,
93008087204705778622291608578147411728005489148282253197988931138828091535196832085773827749104711383482439643146416165325700597828452261799888319804579799801858557107412538569822226529607612656642496221891694826485501790194356996208025214388698247910689821366105935643024114751339552631652664589232748158976,
112459975553531743810077229108169317538574531441442292960832759638080933599964195245143095666458550286182187085111804991760437169167455310819146280297882975406838808056529482676927612671598354341677538244434854503650684909750426699092137649174232468414900878659917886904718729352234353509223408226558970497234,
115612393506340995240310877009402527726650949159945018880124645594075746926185289150725228786085866712961280128903651792239512912379113628869610574779019030209267731704707443099697556231564268744282379377974531663217745152158563791549152278037681539330192651678570387265272942200397200408035064639695829872887,
114599330102432777284730205485990765658761760655035481528183454330952152950978848068274512696245762399097942540344924258432070909538453204892024537290313432291136279560186105655107181049210689718210134676324315834412559746162076110789946206770896380135545655660227701189509805680535291890517818710111376424960,
102306014243606862631096497061924320466312417719687411107818532483064027392130170459370645624676318995591805455806721932364087418922607737742610787557472217453706047718806971968144454932219961998780822779445435027271918222424060011482603247274235702769934966135983345832769738569623752945209558005028728353013,
90108585928591713514294203431260539628306270313833121056775531019153125378008766747933414005444572390446423013546706540843254645843455751712404912482880520479955634119943935554640288680129385221502779939217687800133163334698537374200746934371454498502834136412170168713907497263357489080514333382049030734205,
114947613042306037648226715973044655740258965750118738275505361624122249759601078538479533864974438446934711768546327491405537128008979261594966945517516892754556061629406651404261304420371234951924512022005077302716854007582710957937423694848006982112388451090754722269962479945464010465953468743856090589755,
97916346368042559744983572112232754908751676522391523118476869789730713339418148930593531850678560677927728690093209480726639840453049151342528727536656275164289718486029211024393782452247946788127893880202255308422673886811501878235762349158959448518129678996410881429568801339172259101944734689993924248101,
127500802175135278364506365056504216142996223776363322196314427850958194485128748706330848400717885084524874407961917652894756885512321465694798188720087711561373880009218190414818432036471500272886179482388776643823893917418645237959647172434523933756071634516094629528052075707098416341062541695024013628286,
108896074194946663422534393156116184072210501124130468409519194551748020301372009374780481978520652442816974294667956148777033360448075746039237590395163622194184967464207194667481301067014601497257533899820496611163480510294023313979135239849879693793736984579265020387639516290074404467559721961251530262680,
90243167891691052511944922211854598139052061704643327327609419414856667254599625239365588783208924859754581215731765654268258410862689673300727414363840247783483407965667639272189832810498147836754012080822305523001585221804427869732778140113959081092846644196961467914556343425083140921994048431695982633139,
109508184312116654024617775981383931577641045092953943549231770722669467730068835720658724654343766999821899490829869986482467408383614787430809986975391498144589288957948333952608472851831174330017724280145153544456829765032287479522057850453238056323258292165121551517624007733903414410777084942458420504922,
119905051331388633766628118480655983979453720884162378098722807216180684837794555442269176919140904225813935255982839387755661627495347491479849503869549092205158379544208543399013549407750428943976942526736956266143255338269227083255475682549136232385200845674870931982881106151068654708814912767762363189489,
106654807569495454729596106737629724577534439183477915844003404328479298982179858768121537722527543181867203962662704326536992298402611132785816528135781422844291219829413581884015383916124933364997869008176486482915911477431191641300835537754865220618360278893881487088418042168533082401936259040326333071377,
108901149939994899147689395729926538128015440307823218211173957478869813579239171336273166132827161232203897421840773347518486091733228128628689873607390173949693464014565258017326610987543416048283716223257132686643803924423136698397277283740607055469991377395543939774887628572319900430618625056855267786752,
113546979861795275855473470930550939381818815413123740925987010695144599449458977590997598579315141984927324173387313280789189073057930700516410134682716837390235133100656567736684321542458401420154435086187196870539103185548108657725967231885919605820683069803214139646436541148392789835084453987823600603315,
124741224020759768418531577409228951630734300110386587691362730340939496842422318970189960163221338207823718470020802186351432338104703202565037121726837678648016942884245262554601617937487763727978928841169950488870102127765883555909838050156531525986081050876063480494301396606296568717297952476285163846927,
106658419006921630612933509491932827556354868486644211302982590273199352100175723983359159910958504859213877140594847910108246100989165900657142451655797856944185675190143779700155779089299458210730804689059658957352316108707719979243939731569729103786817306325608947269070104438910575218472375666122528698766,
113760272689682492944570771121841345022149445095298672186909828109754733602959494321780921489111409170733399805469869767868573920757031804458025186709580557627866182393767196775863223218070550072744732835151172117041420016356752376957481199580515341232146994821878174130200971038539218117905185575503957919744,
113365271746414168321358586821204779495489593012148124156288215052456838643537681767395354005631216409756765759988700574401897434361820044142341761992132111758735114706421570819133085994982085162896729532893803853880053691872570878641730077471167919530343537659477192221215701412192733916297541102046779869798,
101603023186628717113402769154995765661299933459506006797002049425165853325855712733900254127498112477137312715547216490691386082435916611940266302598336402627315555190059731984201047491327835189903825765261641189513992962431935497465638046082688564681618993497297466878804595813110174807828695681424522532077,
116613248801946437304131213461446662764121053559396621646920017377100537650635982138396360256177892980667016044856167449713197838716655808038428894170490111570343039683286964065148232364995038933028144285292271728800408779120205267106519495491878168250172348298541304014888850855439392735780095467684891239258,
104910146482014787366242790297922786921340454192544518082779067304809284042288674512821313432470099289648295882375766764917340037624592663009866290373663577523126575388039144255671705803724667957326688362973829330065857693825688298012655810112147444395918266729121475235544010574193929381821248106320889915599,
107545051557470687308864269283209709390205888357335146654620787696775333482036228851942403203917243906694495112335831139805644686339162096503582991134322776899348421657125354590616782076744713749097902875026174731261214067029499212838788921163951651608288823588070366400717907617917043538945256307972078904219,
116923692593792400331642433325678086660073377375027779157737474529027391587047246468634953432781878991978384383468047630642971433552624338541179064020890231311629435199026738421406552716692770124044103474584396550642645796013517837084245599732864599327442443015866871348456785554200203704044282722859550012185,
115386478845259002714626124752665659334692691417322536913158237670858425620198407307788322839619228192778811029539817656131635192057117038975317894621529193488566815097425682238063118998435718994500300355877519308453325696577780468991558799772600168649972297529559750772123332142772208045266608339408323311897,
142253982095387294674853673123739843878587186717836971293242199131290666886834920111386614418220268288051627270871408379250538864442175482322938818091201475610777420728122530693837156330400853202171849350439312155327015213642018242613532832566027636596221733165874995106918224598973117608555315842436499200617,
107632765133425023409786805996319972496864306304991619018728760297591008970037354971576567712528641040567122303665542193287327896871814036764106213910483520332773998635751258747891805430852812676448618761931856774880639266859225845287631212456443968838064009615137002704288035468651306901435508740942261664176,
100694743555627609416845810615198669008032944924866296469463994000106022922545285662778887294956764453363040155799776107857253415588651426059877347869738064112470025594793019581466685017067923219340918685386242865748130586607821133578443702730954606539884619100366836726514107037287080732365236075395914386203,
112668322280951145897502735936184872699701099884525944330361517655141775903549797637186827618205663408520541569061277436363043046806981673625843532327125188135529503175710898162377100565464131601067343205726997359829917385595220486758732144419756492536063344056956114739996747654887149381088267194831301564899,
108021187172880097460915861124011842378678154373307694845949668384826444183762085625418513563943907907458572099295781969162322417804726493417017914429616556303042856937221009965960959608496111881000886014998317856009467433505251114018546900071908122720217806008960643241806945897151452856318551870923715461633,
108888602993098780094243296384384347490754309360202376750763185336029753367167545382745335502171570767631031812210826945437222142512995049012556851075361475491155358884750030224802207272298279895344161315687313742847699781169784671602554313956056990226246973375659000610201158512878992385398738030072710363621,
101009256215403649386898285264050967675388325887281886817385292868120909960550169458767873814761811543383927445941569805996433337126780763030194977523361103864266819413903641477544465502473570698467680664004886998636306831350475083653236901496239775082772804236623783978582062590180099306237665544190304487603,
117327048752502827030338814559746388548198633705497661029477689633557263115472712887803657058647357885458346535694097659634797515045777842598242661022356919786569761908344261845533040467906636910430731160087895210284631635303481536024543801570132196007257219525933795995811750126408839443891659779128649605711,
113861253367639088224071039542623833309278545211267049277200673586382997095802017989249451001734379223431479111590042623957231571835858264077739141288943676272584418755664442815646065178841464571460965259816696937883408660075710533397581726962694508665327395931410989444977104909039666553937920656130738199078,
91515386102021717485512986213126238292469683311168108910513733347780479040662908065611821323468778634670250386339271980297862385108648487030769050675642899042973234716886182850425389845127805988571240626726607996546341561527717976593947758760212816178644941646575109617342629393213322547674015395830771710570,
109068758559808271678293092509778721769702415055883791316330440935872678480945716714010532564465125304621396763281681571619701208982882920115731943015180724963925317452076717636377783516137878837347462898967707867645986795092586608604318805969844616357413005615547197463222165736786255705598166180202414356481,
91693472674895307147762575688908184038811767097965180656629558188285540171670617070908333295694858208590085116732345192679127461528952253411482758504128708072035905026464056786583956496723383537941003891451640385877803746094456126730434397865918246192333687502859643075550478695406313136786982485522679822377,
113817600159358291865723595015883836173772136658190824162083266292357395130730034605063769368331393936652086927239289593629780559002647140484155482799289129953142106034963716880053115901645942663056546954865241100520773220226875246058467081440389322892531808573237184468505021838161140218515992242826087492207,
118548867874349856610624585528412159071720684874363676621044914082146312914960926436051314155103914567666887400704109213516073174450216376085988917397837431329064221350831174566419524386530989985193366141529051628073116708231814210937861616908665657789789630875418918520362912684341880218037941452099787231848,
89973963106423955841819483073798620104316811800990644177105403568932681970276053198685493358358614940867107013293807633589653150138617071359432377342950501876138951814829398775819822767611205665639339534280633156312181224455086652351869535476123859730948616240578865070580460899691919185205324530141451421767,
119211903024793674811512685936595702531775310828731309783467214789942778533552323951792221207587612680614503238243116731001992646316852900309180754737796210313092735574432861053220245407558308739912432899939296510812700562473707081431579589853627383240666433047944148812355148709666802100777011574161718044744,
107935018227647226694925228589550266826516169866824468473131142404997613714409508766355409148616767426561507573583537867975972505716740228154636966423496077606249400153940580689728836858413242326597640491071230555757591508921793707686357546985237552148947801357818776469354334537225245406633415077250665021825,
116931955599405771561441203203269096822352563181864906353545222116315865199500012778383376880523172943337256277503826215437442575142680096611610980689748253411192055498156668669475312361084308658253117077915084029663335141680702797876575613800120470798695849603765900032994365032741200315257315737696230773384,
90159800996782758665016982453146446214988039928972342401470076384006111078148327105210217026680296208310297242488297170542166112056920540952278493052033127133544781670670670365094163514019705837778977330775744738663606217384720530174172769527518693483259274051298516771458900884331106219373356151068687553058,
118333537568810896383407617034868473203482220122845363683312819890957062652102134206690980058592196914032613618729489869288436595110126119137473946153362760271632556545751085460782533212212741692476315887495636915936210208165154153110171872169401157643495960099149934294048770968060755237478849537662009895158,
107884484941560267657094239585791220140982878769592716679263966854072345576638279487218573166122714590562265990113366509926264693933990580182970944459429909027188707031341478625777308113672825027488540076341112488538969945445745707009950195938016363789443952664692715581382733888301666683119518589498996775330,
107935018227647226694925228589550266826516152993093969362223671720753011329592074154088683006480358685218231612836468175799912152470644214075585904183878374747678473157426233828909784591271415256077312937522772665720078402275700136795823404869787316673955786956074551541511955021263910313714560060319280169756,
100823542479918897183859983268730323764463857063521298723749414865575004091997718875275777535109600434777292974833337518546274197883891667740562291131590939614036219468196964282689864250524401072317190140570543762216909047953668665519938518122920206458735500724033084029438034626606330041238904198775532491400,
113905099492860654595887394781804429740478000663207513045999489418896005458988283174044064988335267881675223855054731918149674537132742483916521269517744889231883269016741637792027569651623419300186407289177143519559695952424585331004935203886167838550247535049396730788268231231278535460895394941384445714842,
119686227830762450420087143659995470350148936014087630103760541217856074442692629946068266206114055895048019039346293729217001231732783485861041889554442662582578478148945987213933843285515863472528820500563420821719314707935605082070758016510475316316026997562869830616040678964576842723165876166711735036525,
95065942088970431941856924310165113558563194525549330908123062086385377985919758202662309776534188946880591932581097306522675369007225555813715311218314606923493699114099366602429053521740874488858461042895414718603128055528524054111637075852192367174251148140234950145574255769508161948338132862770473861574,
100683006224555788020520075892870063414377080527679969700603637680844133961546377216463677573826996738435063240158134833208447477413103856568107429179193465844394909658608005352905633524570942975762311036559823943462507786517128016631246159546071315227867085362192388904049220010611000108080487598504525437717,
145240146245308103136190612691227172565029478703650444147459694719627771198306280072082282376514018972810884267642852325401982172535775015103575746199583260831549880907869828307432213461377708401399206427991287788187786176330917183100002362289183922253771076733570805968120524979319065461830433948058043635819,
105481408257873362871943185016087098186740320690873783656241586217155302459913063191372742290149830066928283366637263236256384182909119190208876328603271953547799794958926237299823223060251652223853885092774195485863329813401692959747879327540597552030896431131197013191257840689158058172270639989737394428440,
120387550191712070079813898045632882177117882675916605512659416716028936684726828711763691744157674774929989153570546320043263941764987030512088052846272440909504032993025229667055090335786265337459344751489442097922435827392246615479595806422331601532304737245549112133722379129452262276823402348603278817353,
93275217281583623070478507194212548048907979012849705947046355504487580688615923696575171181622402024889688497657267990706820000711925136238335476607012792527238121933308683757089612220130865127922593223244887879361039789888302254105478052054063021141463124769436953313866608296336294377757918106100466956707,
120433029338847796293980869015450113916414230678134538324400076021276269463794242084807221689736937776310749015902337175602099839980762416769621018728456892072901160101783539458198460190267158762159537071317607178944736758237047968195638821052940388117301032351240894146225981277586706328710682888659932719351,
120531605580254591161646432212987127902008395441515659677733107049781984169328565976529562704860151902579311838071570270814435570290303572327321075734076731382130637605286856725840488215357083170425992566171513853934240809377328509225922206645137388877183771708066337942538732366655755255453174553671273652742,
119996946984590780988526327784849314805837156247956779353332849723547153189835492858341150631778696322666764702811687566910975138706260372989864678316541599809303093575181642034253731395675912327160992081234753536583441034825206750518595667657230368257925224722243246176595139870179948676790528572856342276173,
93279071807101607121921004045367157019264825490353553776030014269299716980265332425400429901515216483145243701644099943654389525466638362139043919521087091986280337247199836872128239341260551325522084147437622479201496694709493160264316042124068145968183932506566275227323719763882828183199667564010083985617,
112754795812410835267746313229944601208882206010474349635226071195754199781883979370369130383427968704682653696412434176248022041450684839010856506271824339803975534626439165166744381514574910561527591233978041154583263078149189674922536155231648870587573494653681608390461557653145554514971490502815529814507,
108245023236152654201287403012132307099479980294927552376634304305857125070936901125742601975994141699130900555415678908160803796520253195903493578407984698492806908405230117264190147272970640847162790130669045291738350589956000563035952625653362725054304649129324998601517626580586507150149205290416106545157,
108027937689163834341942048554551646407458032679364105815143067338937977163820040375933751960781280829675838667613108760924208927077280207123821060449929798969985557845861577764409173487313283807658060981422978184128325177929056915231117913815177715179525810336959070311371132610276309123224919179058533788335,
90205989809414331507546797109070161734672240523887205307816833838270023667769254186302220162354757959354738263923692704567657804554327032537524162550126242418582454480319427238417797092528770713355084680531838723077007160682776338652975764591058374140082005536139614741280555766408282659094301346075790576585,
114166414226009992689631854989169382417134659979270105748949938616206783315793461495667860149405800553935860372644562148282797030831298838837386367370387717682334545410032629437903258884580390195379739008986901501117765867242700373896636438786511088920736444752797003087982843633003077352746494229816886405671,
93008514114369364059375423277555850851448461683853132374698370521166830130408497658668439981738760833984800111682161656803780560326493631591941414898748020833583340977852395342463223289541204353085417404758729683008500585730337919854182968723990538764748296017947696765259441756915242339253137570894990324055,
95635000373482462352755833328373547290746367390182572002310351049228114324580639290539461905005781695128320274949625935172997001953003821944491036389626048080568721317108251759593163949056316479903280405703595043132875821056964942278991657694246189725978381873663502495352051174635323215420797268468428849154,
145240141493299297002680472904450427549919078974672555016813874083008534564884829238026956315094557642263240575779610195528805156284476576698496415560652256010842054108144895975298386933298375753374389221252266563001679200786933792113907328858765740868104504705042033635942691336377536267138121647659084964633,
124829089494226586465182406362064874072939826867797115452617610764342718741973382660053050218453599394826476812279446202196714080281445392687993393435647658893982232040351161310315994524411144505452464359340159938596474902867629687522201191938739611452291457676720814913612961185249884304749177862779795483162,
90107900979280379575617424945476804198671541587667244486302734530389112033030015273372216943320357182468120357147680816589627346525011080611853320996829357316221711511139319066696248955652689750220831750167973801511778096493922366393887016947733573208839033839169972343202567026957854622958386869565522002046,
121366378264352386300996670363545091537894383086170808389109664082818402863743409990110549840622945268243703324691315240827717584367614492658230375576393088253081879741949483208179993969046580747076577339179412116242635936077977919655069464105912927688129781062150115108338599971164329959391046371180393068754,
123198267322190152683456598282308404459323812957032033250870801691130852899481902836633111926918567475132311253836016763584153109390447943274359847630163814838957838428967692559732495415899113825573628375063865903728795795399101872613321706614125609869114573886234152862781185827857176043779767928974543775782,
107632826737005987517495123028636107200436936048100288723125866821995321878450210158301992488320742497854131512740791831617991253051241464306953593101433379758200550815905672076432961705474381513350550724233057246178761868436188331844931932853488489366455733785328750785952980803080298233734133998204164218963,
121749187248320698294766409043226316601774990024439868102399236151410304642249827768106722760074927048855658389209731337974226394315437621987477592627769272492961835944872031852402480042769973090923724264088807129774915288932955875489033452728775652388032451292647088180411866141204153586899813311234942441579,
93576545523327411196305422709613310181132009573062311505645524149719650629336724032849323783691948330997732245767001616840092909670397011798556788895814042361593959672699208306570213629280502617704393378690295445007148463253608329786973459689455402659317177223726935787299732561265500498481759494901929001016,
94464691708376772910525039634317875278297258816820277895752233012228655735722082431923981304236503149092352493533511431248282813042286800670163407178097987703498286681474119664744254554471306012060015282943167942074900707352102489180106178194884978858358565232023612449916277353212788457281893053163884998897,
100910530281346691460101345291788914094244005606634556546361041328353519272059912625018098565665753804452376138777072766671961257271544734029270805428121108020107446812326475609426161181523676679965392945221992365859247777276591641564701557619918181178385204447113304831417050537933781419649853295324719952416,
117502649436196825889054203999048546444343845095986154437815947405785735305579614304376078902164236155772295603355089467598236067726719485672396721353961110480219693155719458637277762530478392956727096701682799529046017376094123038798543402928851781931787041327099109956614566924085955722417055125522252716773,
122374991305479850690305265273630006058996959370077157588536762451990854296427113883122889269901953106944917206506271035186830422305631717398512427117276603504755943309740890378997438707059614826607497150706940694356228281056613800714978111458255629910730481993189574134516427188917366533272826453583626191575,
115663384821246743115360868525638183036629997691106608492383529750247810726177779947378517921400651019256614738591498560913993611262475303967932269149701762105943538546035963711949166975620853926970797942385627305771542633376803373898225494612719448189757052679352169965663475108103156960304385003035070763596,
123810849819692328345280335227852272044620495251971863549477537687446772003062766643550019900601435839661818067935849773118206216574128700482435827437797596054877079366663415140406848723993863699820091502026596265414861783622103070592953969442771198851660394380962032828510538017082850533739594055645096569188,
11172627389911541730531821057501284263821999]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lb_leaf : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (tbl 3 23) t → 5 ≤ t :=
  size_of_unsat2 3 4 (tbl 3 23) rows (by decide) unsat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lb_3 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (tbl 4 5495) t → 6 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 3 (tbl 4 5495) ⟨2, by decide⟩ true (tbl 3 23) t
    ⟨pt 4 10, by decide +kernel⟩ ⟨pt 3 0, pt 3 3, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_leaf s' hsub
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lb_2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (tbl 5 290936151) t → 7 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 4 (tbl 5 290936151) ⟨2, by decide⟩ false (tbl 4 5495) t
    ⟨pt 5 1, by decide +kernel⟩ ⟨pt 4 0, pt 4 3, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_3 s' hsub
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lb_1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (tbl 6 96076790643512695) t → 8 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 5 (tbl 6 96076790643512695) ⟨2, by decide⟩ false (tbl 5 290936151) t
    ⟨pt 6 24, by decide +kernel⟩ ⟨pt 5 0, pt 5 3, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_2 s' hsub
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lb_0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (tbl 7 4441185277605664303156237560398174071) t → 9 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 6 (tbl 7 4441185277605664303156237560398174071) ⟨2, by decide⟩ true (tbl 6 96076790643512695) t
    ⟨pt 7 9, by decide +kernel⟩ ⟨pt 6 0, pt 6 3, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_1 s' hsub
  omega

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 9 ≤ t := lb_0

end PEqualNP.Outside.V_meta_94453__k9

theorem PEqualNP.Outside.V_meta_94453__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185277605664303156237560398174071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185277605664303156237560398174071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_94453__k9.upper, PEqualNP.Outside.V_meta_94453__k9.lower⟩
