import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97849__k8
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

def fn (x : Fin 7 → Bool) : Bool := (340282366920938463463297747174966689792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 13]] 14

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def rows : List ℕ := [0,1,2,3,4,5,6,7]
def F : List (List ℕ) := enc2 3 3 (rowFun 3 (tbl 3 232)) rows

def c_Kw : List Nat := [
  0x10000000000000000000000000000000460b70b60b50000000b40b30b20000000000b10000000b00000000140000000000af0000000000ae0450000000000000ad0000ac0000000000ab0000aa0000000000000000000000750120000000a90000a80000a70110000a60000000000000100000440000000000000000000740a500000000000000000f00000004300000000000001c0000000000420000000a400907302e02d0410000000000a30a20a10000a000007200004000009f00000003f00000000000002c00000000000000003e09e09d00000000000003d00000000000000000003c00009c09b03b03a02b00000000000000000000009a00000007100000000009909800000000009700000009609500000000007000001b09402a02900700b00a00600400100200d,
  0x10000000d20510000000000000d105000000000000000000000000004f00000000000001804e0d004d00000000004c0000000000000cf0000000000000000000ce0000000000000cd0cc0000000000000000000000cb07d00007c0000000170000000000000ca0000000000000000000c90000000c800000007b0c70000000000000000000000c607a0000000000000200080c500000000000004b0000000000000000000000000000c40c30000c204a0490790000000130000c10000c00780000160000000000bf00000000000001f0000000be0000000000150000000000000bd00000001e00000000000000007700001d0000000000000000000000000000000000000000bc0480000000000000bb0470000000000000ba0000760000000000000000b90000000000b8000,
  0x100000000000000006b06a0690e40280270e30370900e200000000000003606808f00006708e0e10660e00030000000df06508d0350de0000000640dd0dc0db00000006300c0050620000000610da0000d900000000008c00000000000008b00000000008a00000000006008900000005f08800000005e08700000005d03405c05b05a08600000000000000000000000008500000008400000000002601a0d80000000830000000000250190000000000000330240590000000000000000d700000000002308200000000000003202205800000000000000000002103108100000000000e0570000300560d60000000000000000000000d50000000000800000000000000000d40550540d300000000000000000007f05300000000000005202f00000000007e000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00ef0000000000000000ee0000000000000000000000000390000000000000000000000000000000000000000000ed0ec0000000eb0930ea09203800000000000000000000009106f06e00000000000000000000006d06c0e90e80000000000000000000e70e60000e5000,
  0x1000000000000000000000000000000000000000]
noncomputable def c_K : List Nat := unpack 12 c_Kw

def c_S0 : List Nat := [
  0x12430400480000c20090430250450200c70e50c50e42cf0782c40761420bd0cd0343c30630470561ce08b1c50861c303330c05930905a18200730b05b0c90020060601a204d0cb06538206402606230705e30305c30505d30f05f0003a30bc0090c502c0c303724200d0480000430240450310c70e62cd0bf2c60bc1440f00cb0650c90021c70871cc08a0cd0343c30630470561c303330c05930905a18200700606038206430b05b1a204d02606230f05f30505d30305c30705e0003a31420bd0090c702d0c50910c303724200d0480000450320430222ca0be2c90bd1460280cb06514b0e00c90021490df1c80881cb0890cd03414d08c3c30630470561c303330c05930905a18200700606038206430b05b1a204d02606230f05f30505d30305c30705e0003a31421440f0,
  0x10890050a90e30a70e20a508f0a30e13a30bc0ab05600002812307b00308509808306e20a07b00800c0030ca00507a08706728d0af28604408900400018618a38200610218d10508807b20b09700800c0820030030cc0050c508708e08506628f0b02840ac08900400018418a18f38200610308700a1070b31050b21030b10001082900860050a909a0a703a0a50390a302a0ab05600018222305b0d830c05b0001d006508b30c05b0001ce06408a30c05b0001cc06308930c05b0001cb06208830c05b0001c806008730c05b0001c705f08630c05b0001c503303330c05b0001c305e08c3c305a00014d0340343c305a0000cd05d0dd3c305a00004705c0d93c305a00030c05b0de3a30bc0003c305a0dc3a30bc00012b0590db3a30bc0000ab0560da3a30bc00002704d00d,
  0x11ce06404705c1c305e1c705f1c50330002ce2cd2420ca08a0050a308a0ab0560001a41ad18218618a18f3820281020a40a60a808c0d32ae0bb02200112800602502e12702712502622e07122a02b12307b02704d12b0593a30bc0001aa1ae18f0280a707a00102305202504f22d03e22603c02704d0001a61ad0280a504400308503808308912904600507a18d08808706728604410400a10708b2ac07e02200102504e22403b00700708900410900b02704d0001a41ad18218618a18f3820281020a80a308a01f00803520301a08600308508a08308900501610504428a0132870ad00700708900400018218a18f3821020a80a32ad10708b07c18c04600200c12803800909020d0700003820060a80a32ad10400408508a00c0030cb00906e20f09900018f006102004083,
  0x124200d1450481470491430772cd08a0cd05d1d00651ce0641c305e0002ce0ca0490760c018d0a61480920c80090cb0a71ac01214a07624d0d70480000450550c702d0c502c0c304024207a0430250cd05d1cc06304705c1c305e1ce0640002ce2cd08a0ea0ca06d3a30bc00004914a07602814b06c14906b0ca08a1430762c502004400004900d14504814704904302514d0343c305a1c503304705c1c305e1ce0640002ce2cd24207a00612906a1270691250680a808c0a707a0a504412307b10308702901722305b00700738300218e01118b00f18700e18501b1830081af0c31ac0121ab0151a70141a501d1a301c0c800914a06d2c302f2c50202c70312cb03224e0830c30412450300c50422470210c704324b02304400004900d04302512b0593a30bc0cd05d1cb062,
  0x10250050a70a20a50a10a30a02310d402400102304b0a909b1820250ab05602704d0000281a31b02220760061290b61270b51250b42a20cf02400102304b22305b12307b12b05902704d0000281a318202501f00803520301a08600308507a08308900501628a01310600a10508810308710900b08900400700718c01038300218e01118b00f18700e18501b1830080c80090c70430c50420c304124e08324c08224b0232470212450302430550440000490760430252cd08a0cd05d1ce0641cc0631cb0621c705f1c50331c305e04705c0002ce0ca07000c00307c00909020d07000018d00610400408507a00308701a08509308302920204a00200c0050ce29008610900b0890040070cd1910a90090eb38300218f0741820720c80090c70e90c50910c303725108524f084,
  0x138218d18618a08306800c0090c900507900304a20809620406f20302908200318501b0870ee0850382450801290452c401d2a304c1a404e02400102305322f03f22403b0070610890043830021880732480810a90341c503314a02502704d1ae0281c80600000c90431831a20280a305a00612906a12706912506812307b12b0593a30bc0000280a90340c22ce06514a0250001ae02806d3a30bc0cb04900014a02506c14a02804902514906b1470e81450e73c305a14304814d0340000cb0490782ce06500014304806c14a02804902514906b0ca0701430772cd08a1470491450483c305a14d0340002ce06500612906a1270691250680a80050a703a0a50390a302a2220761b10aa1a20a312307b25108524200d0290ec1c305e1d00650ab0563a30bc12b0590000cb049,
  0x118c0102c30d52cc02424c0181820720420000c80090450550c702d0c502c0c30400ab05614a0251c305e1cc06304705c0cd05d0cb04900004824304504c2a204502400112800602305012702712502622903d0a60050a504a0a305a0a903412307b1a801e2c802202704d12b0593a30bc0ab05614a0251c80600000c90431831a202806107a1050880050c610306620609508400308306818b00f24b0582ca0151aa0512aa0751260060870ef12904518700e2a304c2470570240012c60140230521a604412503622d03e00706108900438300218c01024c0181ac0122cc02412307b0a90341cb06214a02512b0591c705f02704d3a30bc1cc0630000c90431831a20280a504a00a1070ab1050882820c410308d00400c0090c700304a20709420302900706110900b000183,
  0x11ae0280001a40280a301a03510600a00901f10506710308e20301a18300824304510900b3830020c803a00004808703001f00803520301a08600308507a08308900501628a01310600a10508810308700700718300824304508900410900b38300218501b24503018700e24702118b00f24b0230c803a1cb0621c705f1c503300004804518d18f02a0090c70430c50420c304124b02324702124503004400004302a0cd05d0cb0491cb0621c705f1c503304705c0000480c803a0090c30a80c50a50c70a424e01924c0182480810cd05d0cb0491ce0641cc0631c80600000c804302a00004302204502f2c901e2c201c1a907d1a201722809c22302a04705c1c80601c305e14a0250000480290a30390050a909e0a703a0a50390a302a22d0d22220170280611a301c1ac012,
  0x103018700e24702118b00f24b0231880732480d62c901e1a903b1260061290472ae05402200102504f22603c1a70142c70311250360a40050a703518f02a1ab0152cb0320a301a1a501d2c50200a903412307b0290171a301c2c302f22305b1830080c803a24304512b05914a0251c305e3a30bc0ab0561c50331cb0621ae02802704d1c705f1c806000004804518d1020400542af04702200112800602502e12702712502622a02b12307b1ae02802704d12b0593a30bc0001aa02818e0a703500102502e02305022a02b22903d0a60050a50350a903402704d0ab0560001a61aa0280a218e1a903b0061270b81290472a80d12ae05402200102504f12503622603c12307b12b0591ae02802704d3a30bc0001a602818e1a90a503500102305302504e22f03f22403b02704d,
  0x105c0000480251291870170050a90340a303f0a503e0a703d02901722e05322c0522280501a304b22305b1830080c803a2430451a801e2c80221ac0122cc02404200004501f0ab0561ae02814a0251cc06304705c1c806000004802301c07e2ad04602200112800602502e12702712502622a02b0a60050a50441ac0122cc08224d01018d0400a301a0a903412307b0290171ab0151a70141a501d1a301c2cb0322c70312c50202c302f22305b1830080c803a24304510300c02704d12b0593a30bc0ab05614a0251cc0631cb0621c705f1c50331c305e00004804501f01f00808d2030290820030850661830082430450890043830020c803a08703000004810300c06e00800c0820030050160030c80850ed28a0132890ae10600a10508800700708900410900b383002087,
  0x108703010300c18c01024c01818e01124e01904200004501f0c803a02301c12b0593a30bc0ab05602704d1ce06404705c1cc0630000480a80a402801a07900408920406f08200308503812902118501b2450802c401d1a401a00700718300824304508900438300208703010300c18e01124e01904200004501f0c803a02400102301c1c503314a02502704d1ce06404705c0000480a80280a302300a10508810708b18b0201870172ac0ba00700718300824304510900b38300210300c18c01024c01818e01124e01904200004501f0c803a1ce06404705c1cc0630000480a80250a31290210151aa0512cb0582aa0b924a00f0c803a04200004501f14a0251cb06204705c00004802512918b0200141a60d02c70572a60b724600e0c803a04200004501f14a0251c705f047,
  0x100004800307f02803422e09f1ae02800018f0a90010512aa0751ab0151260062cb05812902024a00f18a00518700e2470572c60141a604412503602400102907d12308f22809d0c803a1a801e2c80221ac0122cc02404200004501f02301c14a02512b0591cb0621c705f3a30bc02704d1cc06304705c1c80600000480a500200308507a08308900501628a01310600a10508800700718300824304508900410900b38300208703010300c18c01024c01818e01124e01904200004501f0c803a1ce06404705c1cc06300004818618a0050050a70710a303922f07f02801a1ae0280ab0560000480a80a401700308507a08308900501628a01310600a10508818b0201870171280061270271250260a60050a302302400112307b00700718300824304508900410900b383002,
  0x10c12ce06518f00314800200000007424f0010c800000018f0030920480030c80000001480020090c30020c50040cb0490cd05d0c70050000c800002d2420000000c700502c2420000000c50040371430480480030000c30020841ce06404800300024f00100d1c305e0480030002420000010a80170a500218e01124e01904200004501f0c803a1ce06404705c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 12 c_S0 (by decide +kernel)

theorem lb_leaf : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (tbl 3 232) t → 4 ≤ t :=
  size_of_unsat2 3 3 (tbl 3 232) rows (by decide) unsat

theorem lb_3 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (tbl 4 59528) t → 5 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 3 (tbl 4 59528) ⟨2, by decide⟩ true (tbl 3 232) t
    ⟨pt 4 9, by decide +kernel⟩ ⟨pt 3 0, pt 3 3, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_leaf s' hsub
  omega

theorem lb_2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (tbl 5 4169703424) t → 6 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 4 (tbl 5 4169703424) ⟨1, by decide⟩ true (tbl 4 59528) t
    ⟨pt 5 17, by decide +kernel⟩ ⟨pt 4 0, pt 4 3, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_3 s' hsub
  omega

theorem lb_1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (tbl 6 18369895542347705002) t → 7 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 5 (tbl 6 18369895542347705002) ⟨0, by decide⟩ false (tbl 5 4169703424) t
    ⟨pt 6 0, by decide +kernel⟩ ⟨pt 5 0, pt 5 13, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_2 s' hsub
  omega

theorem lb_0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (tbl 7 340282366920938463463297747174966689792) t → 8 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 6 (tbl 7 340282366920938463463297747174966689792) ⟨0, by decide⟩ false (tbl 6 18369895542347705002) t
    ⟨pt 7 48, by decide +kernel⟩ ⟨pt 6 0, pt 6 1, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_1 s' hsub
  omega

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 8 ≤ t := lb_0

end PEqualNP.Outside.V_meta_97849__k8

theorem PEqualNP.Outside.V_meta_97849__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463297747174966689792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463297747174966689792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97849__k8.upper, PEqualNP.Outside.V_meta_97849__k8.lower⟩
