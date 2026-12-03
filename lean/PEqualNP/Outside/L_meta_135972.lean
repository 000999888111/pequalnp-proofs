import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135972_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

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


theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

theorem gate_value {d : ℕ} (C : Circuit) (x : Fin d → Bool) (p : Nat) (g : Gate)
    (hp : C.gates[p]? = some g) :
    (C.wires (List.ofFn x)).getD (d + p) false =
      g.op.eval (g.inputs.map fun a =>
        if a < d + p then (C.wires (List.ofFn x)).getD a false else false) := by
  obtain ⟨pre, post, hgs, plen⟩ := split_at C.gates p g hp
  let w := wiresFrom pre (List.ofFn x)
  have wl : w.length = d + p := by simp [w, length_wiresFrom, plen]
  simp only [Circuit.wires, hgs, List.foldl_append, List.foldl_cons]
  change (wiresFrom post (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])).getD
        (d + p) false = _
  rw [getD_wiresFrom _ _ _ (by simp [wl])]
  have headValue : (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]).getD (d + p) false =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by rw [← wl]; simp
  rw [headValue]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases h : a < d + p
  · rw [ite_eq_left (by simpa [wl] using h)]
    change w.getD a false = (wiresFrom post
           (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD a false
    rw [getD_wiresFrom post (w ++ [_]) a (by simp [wl]; omega)]
    rw [List.getD_append _ _ _ _ (by simpa [wl] using h)]
  · rw [ite_eq_right (by simpa [wl] using h), List.getD_eq_default _ _ (by omega)]


def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

theorem isNot_iff (g : Gate) : isNot g = true ↔ g.op = GateOp.not := by
  unfold isNot
  cases g.op <;> simp

theorem ao_len (l : List Gate) (p : Gate → Bool) :
    (l.zipIdx.filter (fun x => !p x.1)).length + (l.filter p).length = l.length := by
  have h1 : (l.zipIdx.filter (fun x => !p x.1)).length = l.countP (fun g => !p g) := by
    rw [← List.countP_eq_length_filter]
    have : l.zipIdx.countP (fun x => !p x.1) = (l.zipIdx.map Prod.fst).countP (fun g => !p g) := by
      rw [List.countP_map]; rfl
    rw [this, List.zipIdx_map_fst]
  have h3 := List.length_eq_countP_add_countP p (l := l)
  have h4 : l.countP (fun a => decide ¬ p a = true) = l.countP (fun g => !p g) := by
    apply List.countP_congr
    intro g _
    simp
  have h5 : (l.filter p).length = l.countP p := List.countP_eq_length_filter.symm
  omega

theorem not_len (C : Circuit) :
    (C.gates.zipIdx.filter (fun x => !isNot x.1)).length + PEqualNP.NotBracket.notCount C = C.gates.length := by
  have h1 := ao_len C.gates isNot
  have h2 : PEqualNP.NotBracket.notCount C = (C.gates.filter isNot).length := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    unfold isNot
    cases g.op <;> simp
  omega

def gin (g : Gate) : List ℕ := if isNot g = true then g.inputs.take 1 else g.inputs

theorem eval_gin (g : Gate) (F G : ℕ → Bool) (h : ∀ a ∈ gin g, F a = G a) :
    g.op.eval (g.inputs.map F) = g.op.eval (g.inputs.map G) := by
  unfold gin at h
  by_cases hn : isNot g = true
  · rw [ite_eq_left hn] at h
    rw [(isNot_iff g).mp hn]
    cases hi : g.inputs with
    | nil => rfl
    | cons a t =>
      rw [hi] at h
      have := h a (by simp)
      simp [GateOp.eval, this]
  · rw [ite_eq_right hn] at h
    exact congrArg g.op.eval (List.map_congr_left h)

theorem gin_len (g : Gate) (h : g.inputs.length ≤ 2) :
    (gin g).length ≤ (if isNot g = true then 1 else 2) := by
  unfold gin
  split_ifs
  · simp
  · exact h

abbrev Slot (d q : ℕ) (C : Circuit) := Fin (d + C.gates.length + q)

def inp (d q : ℕ) (C : Circuit) (i : Fin d) : Slot d q C :=
  ⟨i.val, by have := i.isLt; omega⟩

def out (d q : ℕ) (C : Circuit) (i : Fin q) : Slot d q C :=
  ⟨d + C.gates.length + i.val, by have := i.isLt; omega⟩

theorem inp_inj (d q : ℕ) (C : Circuit) : Function.Injective (inp d q C) :=
  fun _ _ h => Fin.ext (congrArg (fun v : Slot d q C => v.val) h)

theorem out_inj (d q : ℕ) (C : Circuit) : Function.Injective (out d q C) := by
  intro i j h
  have h' := congrArg Fin.val h
  apply Fin.ext
  change d + C.gates.length + i.val = d + C.gates.length + j.val at h'
  omega

def reads {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (b : Slot d q C) : List ℕ :=
  if h₀ : b.val < d then [] else
  if h : b.val < d + C.gates.length then
    gin (C.gates[b.val - d]'(by omega))
  else [o ⟨b.val - (d + C.gates.length), by have := b.isLt; omega⟩]

def raw {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (a b : Slot d q C) : Prop :=
  a.val < b.val ∧ a.val < d + C.gates.length ∧ a.val ∈ reads C o b

def alive {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (a : Slot d q C) : Prop :=
  ∃ j : Fin q, Relation.ReflTransGen (raw C o) a (out d q C j)

def liveRead {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (a b : Slot d q C) : Prop :=
  raw C o a b ∧ alive C o b

theorem live_read_source {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a b : Slot d q C}
    (h : liveRead C o a b) : alive C o a := by
  obtain ⟨j, path⟩ := h.2
  exact ⟨j, path.head h.1⟩

theorem out_always_alive {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (j : Fin q) :
    alive C o (out d q C j) := ⟨j, .refl⟩

theorem live_read_step {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a : Slot d q C}
    (ha : alive C o a) (hn : a.val < d + C.gates.length) :
    ∃ b, liveRead C o a b := by
  obtain ⟨j, path⟩ := ha
  have ne : a ≠ out d q C j := by
    intro h; subst a
    change d + C.gates.length + j.val < d + C.gates.length at hn
    omega
  rcases Relation.ReflTransGen.cases_head path with h | ⟨b, edge, rest⟩
  · exact (ne h).elim
  · exact ⟨b, edge, j, rest⟩

theorem from_out_impossible {d q : ℕ} {C : Circuit} {o : Fin q → ℕ}
    (j : Fin q) (b : Slot d q C) : ¬ liveRead C o (out d q C j) b := by
  intro h
  have bad := h.1.2.1
  change d + C.gates.length + j.val < d + C.gates.length at bad
  omega

def oN {q : ℕ} (o : Fin q → ℕ) (k : ℕ) : ℕ := if h : k < q then o ⟨k, h⟩ else 0

def value {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (x : Fin d → Bool) (a : Slot d q C) : Bool :=
  if a.val < d + C.gates.length then (C.wires (List.ofFn x)).getD a.val false
  else (C.wires (List.ofFn x)).getD (oN o (a.val - (d + C.gates.length))) false

theorem inp_value {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (x : Fin d → Bool) (i : Fin d) :
    value C o x (inp d q C i) = x i := by
  have hi : i.val < d + C.gates.length := by have := i.isLt; omega
  unfold value
  split
  · change (wiresFrom C.gates (List.ofFn x)).getD i.val false = x i
    rw [getD_wiresFrom _ _ _ (by simp)]
    exact getD_ofFn d x false i
  · rename_i bad
    exact (bad hi).elim

theorem out_value {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (x : Fin d → Bool) (j : Fin q) :
    value C o x (out d q C j) = (C.wires (List.ofFn x)).getD (o j) false := by
  have hn : ¬ d + C.gates.length + j.val < d + C.gates.length := by omega
  unfold value
  split
  · rename_i bad
    exact (hn bad).elim
  · simp [out, oN]

theorem raw_difference {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} (x y : Fin d → Bool) (b : Slot d q C)
    (nonInput : ∀ i, b ≠ inp d q C i) (diff : value C o x b ≠ value C o y b) :
    ∃ a, raw C o a b ∧ value C o x a ≠ value C o y a := by
  classical
  have hb : ¬ b.val < d := by
    intro lt
    exact nonInput ⟨b.val, lt⟩ (Fin.ext rfl)
  by_cases hgate : b.val < d + C.gates.length
  · let p := b.val - d
    have hpos : b.val = d + p := by dsimp [p]; omega
    have hp : p < C.gates.length := by omega
    let g := C.gates[p]
    have hget : C.gates[p]? = some g := List.getElem?_eq_getElem hp
    have ds : ∃ a ∈ gin g, a < b.val ∧
        (C.wires (List.ofFn x)).getD a false ≠ (C.wires (List.ofFn y)).getD a false := by
      by_contra none
      apply diff
      have bnd : d + p < d + C.gates.length := by omega
      simp only [value, hpos, ite_eq_left bnd, gate_value C x p g hget, gate_value C y p g hget]
      apply eval_gin
      intro a am
      by_cases hl : a < b.val
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        by_contra hne
        exact none ⟨a, am, hl, hne⟩
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨a, am, al, delta⟩ := ds
    let w : Slot d q C := ⟨a, by omega⟩
    have wlt : w.val < d + C.gates.length := by change a < _; omega
    refine ⟨w, ⟨al, wlt, ?_⟩, ?_⟩
    · simpa only [reads, dite_eq_right hb, dite_eq_left hgate] using am
    · simpa only [value, ite_eq_left wlt] using delta
  · let j : Fin q := ⟨b.val - (d + C.gates.length), by have := b.isLt; omega⟩
    have hoN : oN o (b.val - (d + C.gates.length)) = o j := by
      have hlt : b.val - (d + C.gates.length) < q := j.isLt
      simp only [oN, hlt, ↓reduceDIte, j]
    have oj : o j < d + C.gates.length := by
      by_contra! beyond
      apply diff
      simp only [value, ite_eq_right hgate, hoN]
      change (wiresFrom C.gates (List.ofFn x)).getD (o j) false =
         (wiresFrom C.gates (List.ofFn y)).getD (o j) false
      rw [List.getD_eq_default _ _ (by simp [length_wiresFrom]; omega),
          List.getD_eq_default _ _ (by simp [length_wiresFrom]; omega)]
    let w : Slot d q C := ⟨o j, by omega⟩
    refine ⟨w, ⟨by dsimp [w]; omega, oj, ?_⟩, ?_⟩
    · simp [reads, hb, hgate, w, j]
    · have wlt : w.val < d + C.gates.length := oj
      simpa only [value, ite_eq_left wlt, ite_eq_right hgate, hoN] using diff

theorem live_before {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a b : Slot d q C}
    (h : liveRead C o a b) : a < b := h.1.1

theorem raw_to_live_path {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a b : Slot d q C}
    (path : Relation.ReflTransGen (raw C o) a b) (hj : alive C o b) :
    Relation.ReflTransGen (liveRead C o) a b := by
  induction path with
  | refl => exact .refl
  | @tail b c p e ih =>
    have aliveB := live_read_source (show liveRead C o b c from ⟨e, hj⟩)
    exact (ih aliveB).tail ⟨e, hj⟩

def notAt {d q : ℕ} (C : Circuit) (u : Slot d q C) : Prop :=
  ∃ g, C.gates[u.val - d]? = some g ∧ isNot g = true

def liveG {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (u : Slot d q C) : Prop :=
  d ≤ u.val ∧ u.val < d + C.gates.length ∧ alive C o u

open Classical in
theorem read_card {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (v : Slot d q C) :
    (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ (reads C o v).length := by
  have sub : (Finset.univ.filter (fun u => liveRead C o u v)).image Fin.val ⊆ (reads C o v).toFinset := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    have edge := (Finset.mem_filter.mp hu).2
    exact List.mem_toFinset.mpr edge.1.2.2
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at le
  exact le.trans (List.toFinset_card_le _)

theorem indicator_sum {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (n : ℕ) :
    (∑ a, (if a ∈ s then n else 0)) = n * s.card := by
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]

open Classical in
theorem atMostIn {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (fit : FanInTwo C) (v : Slot d q C) :
    (Finset.univ.filter (fun u => liveRead C o u v)).card ≤
      (if v ∈ Finset.univ.filter (fun u => liveG C o u ∧ ¬ notAt C u) then 2 else 0) +
      (if v ∈ Finset.univ.filter (fun u => liveG C o u ∧ notAt C u) then 1 else 0) +
      (if v ∈ Finset.univ.map ⟨out d q C, out_inj d q C⟩ then 1 else 0) := by
  by_cases aliveV : alive C o v
  · by_cases hv0 : v.val < d
    · have zero : (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ 0 := by
        simpa [reads, hv0] using read_card C o v
      exact zero.trans (Nat.zero_le _)
    · by_cases hv1 : v.val < d + C.gates.length
      · have lg : liveG C o v := ⟨by omega, hv1, aliveV⟩
        have idx : v.val - d < C.gates.length := by omega
        have ih : (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ (gin (C.gates[v.val - d]'idx)).length := by
          simpa [reads, hv0, hv1] using read_card C o v
        have legal := (fit _ (List.getElem_mem idx)).2
        have gl := gin_len _ legal
        by_cases hnot : isNot (C.gates[v.val - d]'idx) = true
        · have na : notAt C v := ⟨_, List.getElem?_eq_getElem idx, hnot⟩
          rw [ite_eq_left hnot] at gl
          have m : v ∈ Finset.univ.filter (fun u => liveG C o u ∧ notAt C u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lg, na⟩
          rw [ite_eq_left m]
          omega
        · have na : ¬ notAt C v := by
            rintro ⟨g, hg, hn⟩
            rw [List.getElem?_eq_getElem idx] at hg
            exact hnot ((Option.some.inj hg) ▸ hn)
          rw [ite_eq_right hnot] at gl
          have m : v ∈ Finset.univ.filter (fun u => liveG C o u ∧ ¬ notAt C u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lg, na⟩
          rw [ite_eq_left m]
          omega
      · let j : Fin q := ⟨v.val - (d + C.gates.length), by have := v.isLt; omega⟩
        have hs : out d q C j = v := by
          apply Fin.ext
          change d + C.gates.length + (v.val - (d + C.gates.length)) = v.val
          omega
        have sv : v ∈ Finset.univ.map ⟨out d q C, out_inj d q C⟩ :=
          Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hs⟩
        have ih : (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ 1 := by
          simpa [reads, hv0, hv1] using read_card C o v
        rw [ite_eq_left sv]
        omega
  · have empty : Finset.univ.filter (fun u => liveRead C o u v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact aliveV (Finset.mem_filter.mp hu).2.2
    simp [empty]

open Classical in
theorem ao_card {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) :
    (Finset.univ.filter (fun u : Slot d q C => liveG C o u ∧ ¬ notAt C u)).card +
      PEqualNP.NotBracket.notCount C ≤ C.gates.length := by
  let den : Slot d q C → ℕ := fun u => u.val - d
  have inj : Set.InjOn den (Finset.univ.filter (fun u : Slot d q C => liveG C o u ∧ ¬ notAt C u)) := by
    intro a ha b hb eq
    have h1 := (Finset.mem_filter.mp ha).2.1.1
    have h2 := (Finset.mem_filter.mp hb).2.1.1
    apply Fin.ext
    dsimp [den] at eq
    omega
  have incl : (Finset.univ.filter (fun u : Slot d q C => liveG C o u ∧ ¬ notAt C u)).image den ⊆
      ((C.gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd).toFinset := by
    intro j hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨_, ⟨lo, bound, _⟩, na⟩ := Finset.mem_filter.mp hu
    have idx : u.val - d < C.gates.length := by omega
    have hget : C.gates[u.val - d]? = some (C.gates[u.val - d]'idx) := List.getElem?_eq_getElem idx
    have hn : isNot (C.gates[u.val - d]'idx) = false := by
      cases h : isNot (C.gates[u.val - d]'idx)
      · rfl
      · exact absurd ⟨_, hget, h⟩ na
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(C.gates[u.val - d]'idx, u.val - d), ?_, rfl⟩)
    refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩
    simp [hn]
  have bc := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj] at bc
  have b2 := List.toFinset_card_le ((C.gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd)
  rw [List.length_map] at b2
  have b3 := not_len C
  omega

open Classical in
theorem enoughSlots {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (fit : FanInTwo C)
    (A T : Finset (Fin d))
    (ha : ∀ i ∈ A, alive C o (inp d q C i))
    (label : Fin d → Slot d q C) (inj : Set.InjOn label T)
    (fork : ∀ i ∈ T, ∃ a b, a ≠ b ∧ liveRead C o (label i) a ∧ liveRead C o (label i) b) :
    A.card + T.card + PEqualNP.NotBracket.notCount C ≤ C.gates.length + q := by
  let forks : Finset (Slot d q C) := T.image label
  let ins : Finset (Slot d q C) := A.map ⟨inp d q C, inp_inj d q C⟩
  let LG : Finset (Slot d q C) := Finset.univ.filter (fun u => liveG C o u)
  let LA : Finset (Slot d q C) := Finset.univ.filter (fun u => liveG C o u ∧ ¬ notAt C u)
  let LN : Finset (Slot d q C) := Finset.univ.filter (fun u => liveG C o u ∧ notAt C u)
  let sinks : Finset (Slot d q C) := Finset.univ.map ⟨out d q C, out_inj d q C⟩
  have pointwise (v : Slot d q C) : (if v ∈ ins then 1 else 0) +
      (if v ∈ LG then 1 else 0) + (if v ∈ forks then 1 else 0)
        ≤ (Finset.univ.filter (fun w => liveRead C o v w)).card := by
    have lowerFork : v ∈ forks → 2 ≤ (Finset.univ.filter (fun w => liveRead C o v w)).card := by
      intro hv
      obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hv
      obtain ⟨a, b, ne, ra, rb⟩ := fork i hi
      have inc : ({a,b} : Finset (Slot d q C)) ⊆ Finset.univ.filter (fun w => liveRead C o v w) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ ra⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ rb⟩
      simpa [ne] using Finset.card_le_card inc
    have lowerLive (h : alive C o v) (hn : v.val < d + C.gates.length) :
        1 ≤ (Finset.univ.filter (fun w => liveRead C o v w)).card := by
      obtain ⟨b, e⟩ := live_read_step h hn
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩⟩
    by_cases vi : v ∈ ins
    · obtain ⟨i, hiA, hi⟩ := Finset.mem_map.mp vi
      change inp d q C i = v at hi
      have lt : v.val < d := by rw [← hi]; exact i.isLt
      have ng : v ∉ LG := fun h => Nat.not_le_of_lt lt (Finset.mem_filter.mp h).2.1
      rw [ite_eq_left vi, ite_eq_right ng]
      split_ifs with vf
      · exact lowerFork vf
      · exact lowerLive (hi ▸ ha i hiA) (by omega)
    · rw [ite_eq_right vi]
      by_cases vg : v ∈ LG
      · obtain ⟨_, lt, hh⟩ := (Finset.mem_filter.mp vg).2
        rw [ite_eq_left vg]
        split_ifs with vf
        · exact lowerFork vf
        · exact lowerLive hh lt
      · rw [ite_eq_right vg]
        split_ifs with vf
        · exact (by decide : 1 ≤ 2).trans (lowerFork vf)
        · exact Nat.zero_le _
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun v _ => pointwise v)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun v _ => atMostIn (d := d) C o fit v)
  have balance : (∑ u : Slot d q C, (Finset.univ.filter (fun w => liveRead C o u w)).card) =
      ∑ v : Slot d q C, (Finset.univ.filter (fun u => liveRead C o u v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have ci : ins.card = A.card := by simp [ins]
  have cf : forks.card = T.card := Finset.card_image_of_injOn inj
  have co : sinks.card = q := by simp [sinks]
  have split : LA.card + LN.card = LG.card := by
    have h1 : LA = LG.filter (fun u => ¬ notAt C u) := by
      ext u; simp [LA, LG]
    have h2 : LN = LG.filter (fun u => notAt C u) := by
      ext u; simp [LN, LG]
    rw [h1, h2, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have aoc : LA.card + PEqualNP.NotBracket.notCount C ≤ C.gates.length := ao_card C o
  simp only [Finset.sum_add_distrib, indicator_sum] at lower upper
  rw [balance] at lower
  change 1 * ins.card + 1 * LG.card + 1 * forks.card ≤ _ at lower
  change _ ≤ 2 * LA.card + 1 * LN.card + 1 * sinks.card at upper
  omega

def Branches {m : ℕ} (reads : Fin m → Fin m → Prop) (v : Fin m) : Prop :=
  ∃ a b, reads v a ∧ reads v b ∧ a ≠ b

def Follow {m : ℕ} (reads : Fin m → Fin m → Prop) (v w : Fin m) : Prop :=
  reads v w ∧ ¬ Branches reads v

def Avoid {m : ℕ} (reads : Fin m → Fin m → Prop) (cut v w : Fin m) : Prop :=
  reads v w ∧ v ≠ cut ∧ w ≠ cut

open Relation

theorem follow_unique {m : Nat} {reads : Fin m → Fin m → Prop} {v a b : Fin m}
    (step : Follow reads v a) (other : reads v b) : a = b := by
  by_contra different
  exact step.2 ⟨a, b, step.1, other, different⟩

theorem exists_boundary {m : Nat} (reads : Fin m → Fin m → Prop)
    (forward : ∀ {a b}, reads a b → a < b) (v : Fin m) :
    ∃ cut : Fin m, (Branches reads cut ∨ ∀ w, ¬ reads cut w) ∧ ReflTransGen (Follow reads) v cut := by
  classical
  let distance (w : Fin m) := m - w.val
  induction v using (measure distance).wf.induction with
  | h v ih =>
    by_cases branches : Branches reads v
    · exact ⟨v, Or.inl branches, ReflTransGen.refl⟩
    by_cases goes : ∃ next, reads v next
    · obtain ⟨next, edge⟩ := goes
      have increase := forward edge
      have nextLt : distance next < distance v := by
        dsimp [distance]
        have bound := next.isLt
        change v.val < next.val at increase
        omega
      obtain ⟨cut, stop, route⟩ := ih next nextLt
      exact ⟨cut, stop, route.head ⟨edge, branches⟩⟩
    · exact ⟨v, Or.inr (fun w h => goes ⟨w, h⟩), ReflTransGen.refl⟩

theorem through {m : Nat} {reads : Fin m → Fin m → Prop} {source cut out : Fin m}
    (route : ReflTransGen (Follow reads) source cut) (dead : ∀ w, ¬ reads out w)
    (path : ReflTransGen reads source out) : ReflTransGen reads cut out := by
  refine ReflTransGen.head_induction_on (motive := fun a _ =>
    ReflTransGen reads a out → ReflTransGen reads cut out) route (fun h => h) ?_ path
  intro a c step tail ih h
  rcases h.cases_head with he | ⟨d, edge, next⟩
  · exact (dead c (he ▸ step.1)).elim
  · have hd := follow_unique step edge
    subst d
    exact ih next

theorem dead_only_self {m : Nat} {reads : Fin m → Fin m → Prop} {a b : Fin m}
    (dead : ∀ w, ¬ reads a w) (route : ReflTransGen reads a b) : a = b := by
  rcases route.cases_head with equal | ⟨next, edge, _⟩
  · exact equal
  · exact (dead next edge).elim

theorem cannot_avoid {m : Nat} {reads : Fin m → Fin m → Prop} {source cut out : Fin m}
    (route : ReflTransGen (Follow reads) source cut) (dead : ∀ w, ¬ reads out w)
    (path : ReflTransGen (Avoid reads cut) source out) : source = cut := by
  refine ReflTransGen.head_induction_on (motive := fun a _ =>
    ReflTransGen (Avoid reads cut) a out → a = cut) route (fun _ => rfl) ?_ path
  intro a c step tail ih h
  rcases h.cases_head with he | ⟨d, edge, next⟩
  · exact (dead c (he ▸ step.1)).elim
  · have hd := follow_unique step edge.1
    subst d
    exact (edge.2.2 (ih next)).elim

theorem trace {m n : Nat} {reads : Fin m → Fin m → Prop} {inputWire : Fin n → Fin m}
    (forward : ∀ {a b}, reads a b → a < b) {x y : Fin m → Bool}
    (localStep : ∀ b, (∀ i, inputWire i ≠ b) → x b ≠ y b → ∃ a, reads a b ∧ x a ≠ y a)
    {out : Fin m} (different : x out ≠ y out) :
    ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen reads (inputWire i) out := by
  classical
  have track : ∀ k (b : Fin m), b.val = k → x b ≠ y b →
      ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen reads (inputWire i) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hb diff
      by_cases atInput : ∃ i, inputWire i = b
      · obtain ⟨i, rfl⟩ := atInput
        exact ⟨i, diff, ReflTransGen.refl⟩
      · obtain ⟨a, edge, ha⟩ := localStep b (fun i he => atInput ⟨i, he⟩) diff
        have order : a.val < b.val := forward edge
        obtain ⟨i, hi, path⟩ := ih a.val (order.trans_eq hb) a rfl ha
        exact ⟨i, hi, path.tail edge⟩
  exact track out.val out rfl different

theorem trace_avoiding {m n : Nat} {reads : Fin m → Fin m → Prop}
    {inputWire : Fin n → Fin m} (forward : ∀ {a b}, reads a b → a < b)
    {x y : Fin m → Bool}
    (localStep : ∀ b, (∀ i, inputWire i ≠ b) → x b ≠ y b → ∃ a, reads a b ∧ x a ≠ y a)
    {out cut : Fin m} (sameCut : x cut = y cut) (different : x out ≠ y out) :
    ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen (Avoid reads cut) (inputWire i) out := by
  classical
  have track : ∀ k (b : Fin m), b.val = k → x b ≠ y b →
      ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen (Avoid reads cut) (inputWire i) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hb diff
      by_cases atInput : ∃ i, inputWire i = b
      · obtain ⟨i, rfl⟩ := atInput
        exact ⟨i, diff, ReflTransGen.refl⟩
      · obtain ⟨a, edge, ha⟩ := localStep b (fun i he => atInput ⟨i, he⟩) diff
        have order : a.val < b.val := forward edge
        obtain ⟨i, hi, path⟩ := ih a.val (order.trans_eq hb) a rfl ha
        have aOff : a ≠ cut := by rintro rfl; exact ha sameCut
        have bOff : b ≠ cut := by rintro rfl; exact diff sameCut
        exact ⟨i, hi, path.tail ⟨edge, aOff, bOff⟩⟩
  exact track out.val out rfl different

theorem branch_labels {m n q : ℕ} (reads : Fin m → Fin m → Prop)
    (forward : ∀ {a b}, reads a b → a < b)
    (inputWire : Fin n → Fin m) (outputWire : Fin q → Fin m)
    (outInjective : Function.Injective outputWire)
    (sinks : ∀ j w, ¬ reads (outputWire j) w)
    (T : Finset (Fin n))
    (reachable : ∀ i ∈ T, ∃ j k : Fin q, j ≠ k ∧ ReflTransGen reads (inputWire i) (outputWire j) ∧
      ReflTransGen reads (inputWire i) (outputWire k))
    (val : (Fin n → Bool) → Fin m → Bool)
    (onInput : ∀ x i, val x (inputWire i) = x i)
    (localStep : ∀ x y b, (∀ i, inputWire i ≠ b) → val x b ≠ val y b →
      ∃ a, reads a b ∧ val x a ≠ val y a)
    (separation : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ rows : Fin 4 → Fin n → Bool,
      (∀ a b k, k ≠ i → k ≠ j → rows a k = rows b k) ∧
      Function.Injective (fun a => fun d : Fin q => val (rows a) (outputWire d))) :
    ∃ label : Fin n → Fin m, Set.InjOn label T ∧ ∀ i ∈ T, Branches reads (label i) := by
  classical
  let label (i : Fin n) := Classical.choose (exists_boundary reads forward (inputWire i))
  have boundary (i : Fin n) := Classical.choose_spec (exists_boundary reads forward (inputWire i))
  have route (i : Fin n) : ReflTransGen (Follow reads) (inputWire i) (label i) := (boundary i).2
  have branches (i : Fin n) (hi : i ∈ T) : Branches reads (label i) := by
    rcases (boundary i).1 with fork | dead
    · exact fork
    · obtain ⟨j, k, hjk, pathJ, pathK⟩ := reachable i hi
      have atJ := dead_only_self dead (through (route i) (sinks j) pathJ)
      have atK := dead_only_self dead (through (route i) (sinks k) pathK)
      exact (hjk (outInjective (atJ.symm.trans atK))).elim
  refine ⟨label, ?_, branches⟩
  intro i hi j hj equal
  by_contra hij
  obtain ⟨rows, unchanged, distinct⟩ := separation i hi j hj hij
  have cutInj : Function.Injective (fun a : Fin 4 => val (rows a) (label i)) := by
    intro a b sameCut
    apply distinct
    funext d
    by_contra hd
    obtain ⟨p, different, path⟩ := trace_avoiding forward (localStep (rows a) (rows b)) sameCut hd
    have pIn : p = i ∨ p = j := by
      by_contra! h
      apply different
      rw [onInput, onInput]
      exact unchanged a b p h.1 h.2
    rcases pIn with hpi | hpj
    · have pathI : ReflTransGen (Avoid reads (label i)) (inputWire i) (outputWire d) := by
        simpa only [hpi] using path
      have atCut := cannot_avoid (route i) (sinks d) pathI
      apply different
      rw [hpi, atCut]
      exact sameCut
    · have pathJ : ReflTransGen (Avoid reads (label j)) (inputWire j) (outputWire d) := by
        simpa only [hpj, equal] using path
      have atCut := cannot_avoid (route j) (sinks d) pathJ
      apply different
      rw [hpj, atCut, ← equal]
      exact sameCut
  have count : 4 ≤ 2 := by
    simpa using Fintype.card_le_of_injective (fun a : Fin 4 => val (rows a) (label i)) cutInj
  omega

def pairInput {arity : ℕ} (i j : Fin arity) (row : Fin arity → Bool) (bits : Fin 4) : Fin arity → Bool :=
  Function.update (Function.update row i (bits.val.testBit 0)) j (bits.val.testBit 1)

theorem pairInput_other {arity : ℕ} (i j k : Fin arity) (row : Fin arity → Bool) (bits : Fin 4)
    (hi : k ≠ i) (hj : k ≠ j) :
    pairInput i j row bits k = row k := by
  rw [pairInput, Function.update_of_ne hj, Function.update_of_ne hi]

theorem floor (d q : ℕ) (f : (Fin d → Bool) → Fin q → Bool) (C : Circuit) (o : Fin q → ℕ)
    (legal : FanInTwo C)
    (out : ∀ x j, (C.wires (List.ofFn x)).getD (o j) false = f x j)
    (A T : Finset (Fin d))
    (affectsOne : ∀ i ∈ A, ∃ j x, f (Function.update x i false) j ≠ f (Function.update x i true) j)
    (affectsTwo : ∀ i ∈ T, ∃ j k : Fin q, j ≠ k ∧
      (∃ x, f (Function.update x i false) j ≠ f (Function.update x i true) j) ∧
      (∃ x, f (Function.update x i false) k ≠ f (Function.update x i true) k))
    (pairSeparates : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ row, Function.Injective
      (fun bits : Fin 4 => f (pairInput i j row bits))) :
    A.card + T.card + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  classical
  have correct (x : Fin d → Bool) (j : Fin q) :
      value C o x (PEqualNP.Outside.L_meta_135972_aux.out d q C j) = f x j := by
    rw [out_value]
    exact out x j
  have reachesRaw (i : Fin d) (j : Fin q) (row : Fin d → Bool)
      (different : f (Function.update row i false) j ≠ f (Function.update row i true) j) :
      ReflTransGen (raw C o) (inp d q C i) (PEqualNP.Outside.L_meta_135972_aux.out d q C j) := by
    let x := Function.update row i false
    let y := Function.update row i true
    have diff : value C o x (PEqualNP.Outside.L_meta_135972_aux.out d q C j) ≠
        value C o y (PEqualNP.Outside.L_meta_135972_aux.out d q C j) := by
      simpa only [correct] using different
    obtain ⟨k, changed, path⟩ := trace (reads := raw C o) (inputWire := inp d q C)
      (fun h => h.1)
      (fun b h => raw_difference x y b (fun l e => h l e.symm)) diff
    have hk : k = i := by
      by_contra hn
      apply changed
      simp only [inp_value, x, y, Function.update_of_ne hn]
    simpa only [hk] using path
  have inputAlive (i : Fin d) (hi : i ∈ A) : alive C o (inp d q C i) := by
    obtain ⟨j, row, diff⟩ := affectsOne i hi
    exact ⟨j, reachesRaw i j row diff⟩
  have reach (i : Fin d) (hi : i ∈ T) : ∃ j k : Fin q, j ≠ k ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_135972_aux.out d q C j) ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_135972_aux.out d q C k) := by
    obtain ⟨j, k, hjk, ⟨x, hx⟩, ⟨y, hy⟩⟩ := affectsTwo i hi
    exact ⟨j, k, hjk,
      raw_to_live_path (reachesRaw i j x hx) (out_always_alive C o j),
      raw_to_live_path (reachesRaw i k y hy) (out_always_alive C o k)⟩
  let val (x : Fin d → Bool) (a : Slot d q C) : Bool :=
    if a.val < d ∨ alive C o a then value C o x a else false
  have input (x : Fin d → Bool) (i : Fin d) : val x (inp d q C i) = x i := by
    have hlt : (inp d q C i).val < d ∨ alive C o (inp d q C i) := Or.inl i.isLt
    simpa only [val, ite_eq_left hlt] using inp_value C o x i
  have output (x : Fin d → Bool) (j : Fin q) :
      val x (PEqualNP.Outside.L_meta_135972_aux.out d q C j) = f x j := by
    have hal : (PEqualNP.Outside.L_meta_135972_aux.out d q C j).val < d ∨
        alive C o (PEqualNP.Outside.L_meta_135972_aux.out d q C j) := Or.inr (out_always_alive C o j)
    simpa only [val, ite_eq_left hal] using correct x j
  have localStep (x y : Fin d → Bool) (b : Slot d q C)
      (nonInput : ∀ i, inp d q C i ≠ b) (different : val x b ≠ val y b) :
      ∃ a, liveRead C o a b ∧ val x a ≠ val y a := by
    have hb : ¬ b.val < d := by
      intro lt
      exact nonInput ⟨b.val, lt⟩ (Fin.ext rfl)
    by_cases aliveB : alive C o b
    · have hc : b.val < d ∨ alive C o b := Or.inr aliveB
      have hd : value C o x b ≠ value C o y b := by
        simpa only [val, ite_eq_left hc] using different
      obtain ⟨a, step, changes⟩ := raw_difference x y b (fun i e => nonInput i e.symm) hd
      have liveStep : liveRead C o a b := ⟨step, aliveB⟩
      have aliveA : a.val < d ∨ alive C o a := Or.inr (live_read_source liveStep)
      exact ⟨a, liveStep, by simpa only [val, ite_eq_left aliveA] using changes⟩
    · have hc : ¬ (b.val < d ∨ alive C o b) := by
        rintro (h | h)
        · exact hb h
        · exact aliveB h
      exact absurd (by simp only [val, ite_eq_right hc]) different
  have separated (i : Fin d) (hi : i ∈ T) (j : Fin d) (hj : j ∈ T) (hne : i ≠ j) :
      ∃ rows : Fin 4 → Fin d → Bool,
      (∀ a b k, k ≠ i → k ≠ j → rows a k = rows b k) ∧
      Function.Injective (fun a => fun e : Fin q => val (rows a) (PEqualNP.Outside.L_meta_135972_aux.out d q C e)) := by
    obtain ⟨row, injective⟩ := pairSeparates i hi j hj hne
    refine ⟨pairInput i j row, ?_, ?_⟩
    · intro a b k hi hj
      rw [pairInput_other i j k row a hi hj, pairInput_other i j k row b hi hj]
    · intro a b same
      apply injective
      funext e
      simpa only [output] using congrFun same e
  obtain ⟨label, injective, branches⟩ :=
    branch_labels (liveRead C o) (fun h => live_before h) (inp d q C)
      (PEqualNP.Outside.L_meta_135972_aux.out d q C)
      (out_inj d q C) (fun j b => from_out_impossible j b) T reach val input localStep separated
  have h := enoughSlots C o legal A T inputAlive label injective (by
    intro i hi
    obtain ⟨a, b, ra, rb, ne⟩ := branches i hi
    exact ⟨a, b, ne, ra, rb⟩)
  exact h

def W (C : Circuit) (d : ℕ) (p : ℕ) : (ℕ → Bool) → Bool :=
  fun y => (C.wires (List.ofFn (fun i : Fin d => y i))).getD p false

theorem W_input (C : Circuit) (d p : ℕ) (hp : p < d) : W C d p = fun y => y p := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = y p
  rw [getD_wiresFrom _ _ _ (by simpa using hp)]
  simp [hp]

theorem W_big (C : Circuit) (d p : ℕ) (hp : d + C.gates.length ≤ p) : W C d p = fun _ => false := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = false
  rw [List.getD_eq_default]
  rw [length_wiresFrom]; simpa using hp


def plainGate (D n : ℕ) (a b : ℕ → ℕ → ℕ) (j r : ℕ) : Gate :=
  if r < n then ⟨GateOp.and, [a j r, b j r]⟩
  else ⟨GateOp.or, [D + ((2 * n - 1) * j + (if r = n then 0 else r - 1)),
                    D + ((2 * n - 1) * j + (r - n + 1))]⟩

def plain (D n q : ℕ) (a b : ℕ → ℕ → ℕ) : Circuit :=
  ⟨List.ofFn (fun p : Fin (q * (2 * n - 1)) => plainGate D n a b (p.val / (2 * n - 1)) (p.val % (2 * n - 1))), 0⟩

theorem plain_fan (D n q : ℕ) (a b : ℕ → ℕ → ℕ) : FanInTwo (plain D n q a b) := by
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold plainGate
  split_ifs <;> simp

theorem plain_val (D n q : ℕ) (a b : ℕ → ℕ → ℕ) (y : ℕ → Bool) (j : ℕ) (hj : j < q)
    (hab : ∀ k, k < n → a j k < D ∧ b j k < D) : ∀ r, r < 2 * n - 1 →
    W (plain D n q a b) D (D + ((2 * n - 1) * j + r)) y =
      if r < n then (y (a j r) && y (b j r))
      else (List.range (r - n + 2)).any (fun k => y (a j k) && y (b j k)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hp : (2 * n - 1) * j + r < q * (2 * n - 1) := by
      have h1 : (2 * n - 1) * (j + 1) ≤ (2 * n - 1) * q := Nat.mul_le_mul_left _ (by omega)
      have h2 : (2 * n - 1) * (j + 1) = (2 * n - 1) * j + (2 * n - 1) := Nat.mul_succ _ _
      have h3 : (2 * n - 1) * q = q * (2 * n - 1) := Nat.mul_comm _ _
      omega
    have hdiv : ((2 * n - 1) * j + r) / (2 * n - 1) = j := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]; rfl
    have hmod : ((2 * n - 1) * j + r) % (2 * n - 1) = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hg : (plain D n q a b).gates[(2 * n - 1) * j + r]? = some (plainGate D n a b j r) := by
      simp [plain, hp, hdiv, hmod]
    have gv := gate_value (plain D n q a b) (fun i : Fin D => y i) ((2 * n - 1) * j + r) _ hg
    show (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
      (D + ((2 * n - 1) * j + r)) false = _
    rw [gv]
    by_cases hrn : r < n
    · have e1 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD (a j r) false = y (a j r) :=
        congrFun (W_input (plain D n q a b) D (a j r) (hab r hrn).1) y
      have hk2 := (hab r hrn).2
      have hk1 := (hab r hrn).1
      have e2 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
          (b j r) false = y (b j r) :=
        congrFun (W_input (plain D n q a b) D _ hk2) y
      have a1 : a j r < D + ((2 * n - 1) * j + r) := by omega
      have a2 : b j r < D + ((2 * n - 1) * j + r) := by omega
      simp only [plainGate, hrn, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, a1, a2, e1, e2]
      simp
    · have hn2 : 2 ≤ n := by omega
      have b2 := ih (r - n + 1) (by omega) (by omega)
      have c2 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
          (D + ((2 * n - 1) * j + (r - n + 1))) false =
          (y (a j (r - n + 1)) && y (b j (r - n + 1))) := by
        have := b2
        simp only [show r - n + 1 < n by omega, ↓reduceIte] at this
        exact this
      have a2 : D + ((2 * n - 1) * j + (r - n + 1)) < D + ((2 * n - 1) * j + r) := by omega
      simp only [plainGate, hrn, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil]
      by_cases hre : r = n
      · have hre' : (if r = n then 0 else r - 1) = 0 := by simp [hre]
        have b1 := ih 0 (by omega) (by omega)
        have c1 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
            (D + ((2 * n - 1) * j + 0)) false = (y (a j 0) && y (b j 0)) := by
          have := b1
          simp only [show 0 < n by omega, ↓reduceIte] at this
          exact this
        have a1 : D + ((2 * n - 1) * j + 0) < D + ((2 * n - 1) * j + r) := by omega
        rw [hre']
        simp only [a1, a2, c1, c2, ↓reduceIte]
        subst hre
        simp [List.range_succ]
      · have hre' : (if r = n then 0 else r - 1) = r - 1 := by simp [hre]
        have b1 := ih (r - 1) (by omega) (by omega)
        have c1 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
            (D + ((2 * n - 1) * j + (r - 1))) false =
            (List.range (r - n + 1)).any (fun k => y (a j k) && y (b j k)) := by
          have := b1
          simp only [show ¬ (r - 1 < n) by omega, ↓reduceIte] at this
          rw [show r - 1 - n + 2 = r - n + 1 by omega] at this
          exact this
        have a1 : D + ((2 * n - 1) * j + (r - 1)) < D + ((2 * n - 1) * j + r) := by omega
        rw [hre']
        simp only [a1, a2, c1, c2, ↓reduceIte]
        rw [show r - n + 2 = (r - n + 1) + 1 by omega, List.range_succ (n := r - n + 1), List.any_append]
        simp

theorem plain_out (D n q : ℕ) (a b : ℕ → ℕ → ℕ) (hn : 0 < n) (y : ℕ → Bool) (j : ℕ) (hj : j < q)
    (hab : ∀ k, k < n → a j k < D ∧ b j k < D) :
    W (plain D n q a b) D (D + ((2 * n - 1) * j + (2 * n - 2))) y =
      (List.range n).any (fun k => y (a j k) && y (b j k)) := by
  rw [plain_val D n q a b y j hj hab (2 * n - 2) (by omega)]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : ¬ (2 * n - 2 < n) := by omega
    simp only [this, ↓reduceIte]
    have : 2 * n - 2 - n + 2 = n := by omega
    rw [this]

theorem plain_not (D n q : ℕ) (a b : ℕ → ℕ → ℕ) : PEqualNP.NotBracket.notCount (plain D n q a b) = 0 := by
  unfold PEqualNP.NotBracket.notCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold plainGate
  split_ifs <;> simp


def ip {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) (x : Fin d → Bool) : Bool :=
  (List.finRange n).any (fun i => x (pos a i) && x (pos b i))

theorem ip_true {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) (x : Fin d → Bool) :
    ip pos a b x = true ↔ ∃ i : Fin n, x (pos a i) = true ∧ x (pos b i) = true := by
  unfold ip
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, by simpa using h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, List.mem_finRange i, by simpa using h⟩

theorem ip_comm {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) (x : Fin d → Bool) :
    ip pos a b x = ip pos b a x := by
  apply Bool.eq_iff_iff.mpr
  rw [ip_true, ip_true]
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩
  · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩

def E {p q : ℕ} (u v : Fin q → Fin p) (w a : Fin p) (j : Fin q) : Prop :=
  (u j = w ∧ v j = a) ∨ (v j = w ∧ u j = a)

theorem ip_E {p n d q : ℕ} (pos : Fin p → Fin n → Fin d) (u v : Fin q → Fin p) {w a : Fin p} {j : Fin q}
    (h : E u v w a j) (x : Fin d → Bool) : ip pos (u j) (v j) x = ip pos w a x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, ip_comm]

theorem sep {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w1 a1 w2 a2 : Fin p) (i1 i2 : Fin n) (h1 : a1 ≠ w1) (h2 : a1 ≠ w2) (h3 : a2 ≠ w1)
    (h4 : w1 = w2 → a1 ≠ a2) (x : Fin d → Bool)
    (hx : ∀ t, t ≠ pos w1 i1 → t ≠ pos w2 i2 → (x t = true ↔ (t = pos a1 i1 ∨ t = pos a2 i2))) :
    ip pos w1 a1 x = x (pos w1 i1) := by
  apply Bool.eq_iff_iff.mpr
  rw [ip_true]
  constructor
  · rintro ⟨i, hw, ha⟩
    have e1 : pos a1 i ≠ pos w1 i1 := fun e => h1 (hpos _ _ _ _ e).1
    have e2 : pos a1 i ≠ pos w2 i2 := fun e => h2 (hpos _ _ _ _ e).1
    rcases (hx _ e1 e2).mp ha with e | e
    · have hi := (hpos _ _ _ _ e).2
      rw [hi] at hw
      exact hw
    · obtain ⟨ea, ei⟩ := hpos _ _ _ _ e
      by_cases hw12 : w1 = w2
      · exact absurd ea (h4 hw12)
      · by_cases hi : i = i1
        · rw [hi] at hw
          exact hw
        · have f1 : pos w1 i ≠ pos w1 i1 := fun e => hi (hpos _ _ _ _ e).2
          have f2 : pos w1 i ≠ pos w2 i2 := fun e => hw12 (hpos _ _ _ _ e).1
          rcases (hx _ f1 f2).mp hw with e' | e'
          · exact absurd (hpos _ _ _ _ e').1.symm h1
          · exact absurd (hpos _ _ _ _ e').1.symm h3
  · intro hw
    refine ⟨i1, hw, ?_⟩
    have e1 : pos a1 i1 ≠ pos w1 i1 := fun e => h1 (hpos _ _ _ _ e).1
    have e2 : pos a1 i1 ≠ pos w2 i2 := fun e => h2 (hpos _ _ _ _ e).1
    exact (hx _ e1 e2).mpr (Or.inl rfl)

theorem single {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a : Fin p) (i : Fin n) (h1 : a ≠ w) (b : Bool) :
    ip pos w a (Function.update (fun t => decide (t = pos a i)) (pos w i) b) = b := by
  apply Bool.eq_iff_iff.mpr
  rw [ip_true]
  have e1 (k : Fin n) : pos a k ≠ pos w i := fun e => h1 (hpos _ _ _ _ e).1
  constructor
  · rintro ⟨k, hw, ha⟩
    rw [Function.update_of_ne (e1 k)] at ha
    have hk := (hpos _ _ _ _ (of_decide_eq_true ha)).2
    rw [hk, Function.update_self] at hw
    exact hw
  · intro hb
    refine ⟨i, ?_, ?_⟩
    · rw [Function.update_self]; exact hb
    · rw [Function.update_of_ne (e1 i)]; exact decide_eq_true rfl

def deg {p q : ℕ} (u v : Fin q → Fin p) (w : Fin p) : ℕ :=
  (Finset.univ.filter (fun j : Fin q => u j = w ∨ v j = w)).card

theorem E_of_inc {p q : ℕ} (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j) {w : Fin p} {j : Fin q}
    (h : u j = w ∨ v j = w) : ∃ a, E u v w a j ∧ a ≠ w := by
  rcases h with h | h
  · exact ⟨v j, Or.inl ⟨h, rfl⟩, fun e => loop j (h.trans e.symm)⟩
  · exact ⟨u j, Or.inr ⟨h, rfl⟩, fun e => loop j (e.trans h.symm)⟩

theorem two_nbrs {p q : ℕ} (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j)
    (par : ∀ j k, j ≠ k → ¬ (u j = u k ∧ v j = v k) ∧ ¬ (u j = v k ∧ v j = u k))
    {w : Fin p} (h : 2 ≤ deg u v w) :
    ∃ j a j' a', E u v w a j ∧ E u v w a' j' ∧ a ≠ a' ∧ a ≠ w ∧ a' ≠ w ∧ j ≠ j' := by
  obtain ⟨j, hj, j', hj', hne⟩ := Finset.one_lt_card.mp (show 1 < _ from h)
  obtain ⟨a, ha, haw⟩ := E_of_inc u v loop (Finset.mem_filter.mp hj).2
  obtain ⟨a', ha', haw'⟩ := E_of_inc u v loop (Finset.mem_filter.mp hj').2
  refine ⟨j, a, j', a', ha, ha', ?_, haw, haw', hne⟩
  intro e
  subst e
  have hp := par j j' hne
  rcases ha with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases ha' with ⟨y1, y2⟩ | ⟨y1, y2⟩
  · exact hp.1 ⟨x1.trans y1.symm, x2.trans y2.symm⟩
  · exact hp.2 ⟨x1.trans y1.symm, x2.trans y2.symm⟩
  · exact hp.2 ⟨x2.trans y2.symm, x1.trans y1.symm⟩
  · exact hp.1 ⟨x2.trans y2.symm, x1.trans y1.symm⟩

theorem pick {p q : ℕ} (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j)
    (par : ∀ j k, j ≠ k → ¬ (u j = u k ∧ v j = v k) ∧ ¬ (u j = v k ∧ v j = u k))
    {w1 w2 : Fin p} (h1 : 2 ≤ deg u v w1) (h2 : 2 ≤ deg u v w2) :
    ∃ j1 a1 j2 a2, E u v w1 a1 j1 ∧ E u v w2 a2 j2 ∧ a1 ≠ w1 ∧ a2 ≠ w2 ∧ a1 ≠ w2 ∧ a2 ≠ w1 ∧
      (w1 = w2 → a1 ≠ a2) := by
  obtain ⟨j, a, j', a', ha, ha', hne, haw, haw', _⟩ := two_nbrs u v loop par h1
  obtain ⟨k, b, k', b', hb, hb', hnb, hbw, hbw', _⟩ := two_nbrs u v loop par h2
  by_cases hw : w1 = w2
  · subst hw
    exact ⟨j, a, j', a', ha, ha', haw, haw', haw, haw', fun _ => hne⟩
  · by_cases x1 : a = w2
    · have x1' : a' ≠ w2 := fun e => hne (x1.trans e.symm)
      by_cases x2 : b = w1
      · have x2' : b' ≠ w1 := fun e => hnb (x2.trans e.symm)
        exact ⟨j', a', k', b', ha', hb', haw', hbw', x1', x2', fun e => absurd e hw⟩
      · exact ⟨j', a', k, b, ha', hb, haw', hbw, x1', x2, fun e => absurd e hw⟩
    · by_cases x2 : b = w1
      · have x2' : b' ≠ w1 := fun e => hnb (x2.trans e.symm)
        exact ⟨j, a, k', b', ha, hb', haw, hbw', x1, x2', fun e => absurd e hw⟩
      · exact ⟨j, a, k, b, ha, hb, haw, hbw, x1, x2, fun e => absurd e hw⟩

theorem bits_ext : ∀ a b : Fin 4, a.val.testBit 0 = b.val.testBit 0 → a.val.testBit 1 = b.val.testBit 1 → a = b := by
  decide

theorem card_pos_image {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i') (P : Fin p → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun t : Fin d => ∃ w i, pos w i = t ∧ P w)).card =
      n * (Finset.univ.filter P).card := by
  have inj : Function.Injective (fun wi : Fin p × Fin n => pos wi.1 wi.2) := by
    rintro ⟨w, i⟩ ⟨w', i'⟩ e
    obtain ⟨e1, e2⟩ := hpos _ _ _ _ e
    exact Prod.ext e1 e2
  have eq : Finset.univ.filter (fun t : Fin d => ∃ w i, pos w i = t ∧ P w) =
      ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin n))).image (fun wi => pos wi.1 wi.2) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
      and_true, Prod.exists]
    constructor
    · rintro ⟨w, i, e, hw⟩; exact ⟨w, i, hw, e⟩
    · rintro ⟨w, i, hw, e⟩; exact ⟨w, i, e, hw⟩
  rw [eq, Finset.card_image_of_injective _ inj, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Nat.mul_comm]

theorem graph_lower (p n q d : ℕ) (pos : Fin p → Fin n → Fin d) (u v : Fin q → Fin p)
    (C : Circuit) (o : Fin q → ℕ)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (loop : ∀ j, u j ≠ v j)
    (par : ∀ j k, j ≠ k → ¬ (u j = u k ∧ v j = v k) ∧ ¬ (u j = v k ∧ v j = u k))
    (fan : FanInTwo C)
    (spec : ∀ x : Fin d → Bool, ∀ j : Fin q, (C.wires (List.ofFn x)).getD (o j) false =
      (List.finRange n).any (fun i => x (pos (u j) i) && x (pos (v j) i))) :
    n * (∑ w : Fin p, min 2 (deg u v w)) + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  classical
  let f : (Fin d → Bool) → Fin q → Bool := fun x j => ip pos (u j) (v j) x
  let A : Finset (Fin d) := Finset.univ.filter (fun t : Fin d => ∃ w i, pos w i = t ∧ 1 ≤ deg u v w)
  let T : Finset (Fin d) := Finset.univ.filter (fun t : Fin d => ∃ w i, pos w i = t ∧ 2 ≤ deg u v w)
  have affect (w a : Fin p) (i : Fin n) (j : Fin q) (hE : E u v w a j) (haw : a ≠ w) :
      ∃ x, f (Function.update x (pos w i) false) j ≠ f (Function.update x (pos w i) true) j := by
    refine ⟨fun t => decide (t = pos a i), ?_⟩
    show ip pos (u j) (v j) _ ≠ ip pos (u j) (v j) _
    rw [ip_E pos u v hE, ip_E pos u v hE, single pos hpos w a i haw, single pos hpos w a i haw]
    decide
  have h := floor d q f C o fan (fun x j => spec x j) A T ?_ ?_ ?_
  · have cA : A.card = n * (Finset.univ.filter (fun w : Fin p => 1 ≤ deg u v w)).card :=
      card_pos_image pos hpos _
    have cT : T.card = n * (Finset.univ.filter (fun w : Fin p => 2 ≤ deg u v w)).card :=
      card_pos_image pos hpos _
    have sm : (∑ w : Fin p, min 2 (deg u v w)) =
        (Finset.univ.filter (fun w : Fin p => 1 ≤ deg u v w)).card +
        (Finset.univ.filter (fun w : Fin p => 2 ≤ deg u v w)).card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> omega
    rw [sm, Nat.mul_add, ← cA, ← cT]
    exact h
  · intro t ht
    obtain ⟨w, i, rfl, hw⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < deg u v w from hw)
    obtain ⟨a, hE, haw⟩ := E_of_inc u v loop (Finset.mem_filter.mp hj).2
    obtain ⟨x, hx⟩ := affect w a i j hE haw
    exact ⟨j, x, hx⟩
  · intro t ht
    obtain ⟨w, i, rfl, hw⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨j, a, j', a', ha, ha', _, haw, haw', hjj⟩ := two_nbrs u v loop par hw
    exact ⟨j, j', hjj, affect w a i j ha haw, affect w a' i j' ha' haw'⟩
  · intro t1 ht1 t2 ht2 hne
    obtain ⟨w1, i1, rfl, hw1⟩ := (Finset.mem_filter.mp ht1).2
    obtain ⟨w2, i2, rfl, hw2⟩ := (Finset.mem_filter.mp ht2).2
    obtain ⟨j1, a1, j2, a2, hE1, hE2, c1, c2, c3, c4, c5⟩ := pick u v loop par hw1 hw2
    refine ⟨fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2), ?_⟩
    have key (bits : Fin 4) :
        f (pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits) j1 =
          bits.val.testBit 0 ∧
        f (pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits) j2 =
          bits.val.testBit 1 := by
      have hx : ∀ t, t ≠ pos w1 i1 → t ≠ pos w2 i2 →
          (pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits t = true ↔
            (t = pos a1 i1 ∨ t = pos a2 i2)) := by
        intro t e1 e2
        rw [pairInput_other _ _ _ _ _ e1 e2]
        exact decide_eq_true_iff
      have v1 : pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits
          (pos w1 i1) = bits.val.testBit 0 := by
        rw [pairInput, Function.update_of_ne hne, Function.update_self]
      have v2 : pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits
          (pos w2 i2) = bits.val.testBit 1 := by
        rw [pairInput, Function.update_self]
      constructor
      · show ip pos (u j1) (v j1) _ = _
        rw [ip_E pos u v hE1, sep pos hpos w1 a1 w2 a2 i1 i2 c1 c3 c4 c5 _ hx, v1]
      · show ip pos (u j2) (v j2) _ = _
        rw [ip_E pos u v hE2, sep pos hpos w2 a2 w1 a1 i2 i1 c2 c4 c3 (fun e => (c5 e.symm).symm) _
          (fun t e2 e1 => (hx t e1 e2).trans Or.comm), v2]
    intro b1 b2 same
    have s1 := congrFun same j1
    have s2 := congrFun same j2
    dsimp only at s1 s2
    rw [(key b1).1, (key b2).1] at s1
    rw [(key b1).2, (key b2).2] at s2
    exact bits_ext b1 b2 s1 s2

theorem handshake {p q : ℕ} (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j) :
    (∑ w : Fin p, deg u v w) = 2 * q := by
  classical
  unfold deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have each (j : Fin q) : (∑ w : Fin p, if u j = w ∨ v j = w then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun w : Fin p => u j = w ∨ v j = w) = {u j, v j} := by
      ext w
      simp [eq_comm]
    rw [this, Finset.card_pair (loop j)]
  simp [each, Nat.mul_comm]

theorem range_fin {n : ℕ} (g : ℕ → Bool) (h : Fin n → Bool) (e : ∀ i : Fin n, g i.val = h i) :
    (List.range n).any g = (List.finRange n).any h := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hg⟩
    exact ⟨⟨k, List.mem_range.mp hk⟩, List.mem_finRange _, by rw [← e]; exact hg⟩
  · rintro ⟨i, _, hh⟩
    exact ⟨i.val, List.mem_range.mpr i.isLt, by rw [e]; exact hh⟩

theorem exact_of_deg (p n q : ℕ) (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j)
    (hdeg : ∀ w : Fin p, deg u v w ≤ 2) (s N : ℕ) (hN : n = 0 → N ≤ s)
    (h : n * (∑ w : Fin p, min 2 (deg u v w)) + N ≤ s + q) : q * (2 * n - 1) + N ≤ s := by
  have e : (∑ w : Fin p, min 2 (deg u v w)) = 2 * q := by
    rw [← handshake u v loop]
    apply Finset.sum_congr rfl
    intro w _
    exact Nat.min_eq_right (hdeg w)
  rw [e] at h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h0 := hN hn
    subst hn
    simpa using h0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e2 : q * (2 * (m + 1) - 1) + q = (m + 1) * (2 * q) := by
      have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [this]
      ring
    omega

theorem graph_upper (p n q d : ℕ) (pos : Fin p → Fin n → Fin d) (u v : Fin q → Fin p) (hn : 0 < n) :
    ∃ (C : Circuit) (o : Fin q → ℕ), FanInTwo C ∧ PEqualNP.NotBracket.notCount C = 0 ∧
      C.size = q * (2 * n - 1) ∧ ∀ x : Fin d → Bool, ∀ j : Fin q,
        (C.wires (List.ofFn x)).getD (o j) false =
          (List.finRange n).any (fun i => x (pos (u j) i) && x (pos (v j) i)) := by
  let a : ℕ → ℕ → ℕ := fun j r => if h : j < q ∧ r < n then (pos (u ⟨j, h.1⟩) ⟨r, h.2⟩).val else 0
  let b : ℕ → ℕ → ℕ := fun j r => if h : j < q ∧ r < n then (pos (v ⟨j, h.1⟩) ⟨r, h.2⟩).val else 0
  refine ⟨plain d n q a b, fun j => d + ((2 * n - 1) * j.val + (2 * n - 2)), plain_fan d n q a b,
    plain_not d n q a b, ?_, ?_⟩
  · show (List.ofFn _).length = _
    rw [List.length_ofFn]
  · intro x j
    let y : ℕ → Bool := fun t => if h : t < d then x ⟨t, h⟩ else false
    have hx : x = fun i : Fin d => y i := by
      funext i
      simp [y]
    have hab : ∀ k, k < n → a j.val k < d ∧ b j.val k < d := by
      intro k hk
      have hjk : j.val < q ∧ k < n := ⟨j.isLt, hk⟩
      constructor
      · simp only [a, hjk, and_self, ↓reduceDIte]
        exact Fin.isLt _
      · simp only [b, hjk, and_self, ↓reduceDIte]
        exact Fin.isLt _
    have po := plain_out d n q a b hn y j.val j.isLt hab
    rw [hx]
    show W (plain d n q a b) d (d + ((2 * n - 1) * j.val + (2 * n - 2))) y = _
    rw [po]
    apply range_fin
    intro i
    have hji : j.val < q ∧ i.val < n := ⟨j.isLt, i.isLt⟩
    have ea : a j.val i.val = (pos (u j) i).val := by
      simp only [a, hji, and_self, ↓reduceDIte]
    have eb : b j.val i.val = (pos (v j) i).val := by
      simp only [b, hji, and_self, ↓reduceDIte]
    rw [ea, eb]

section Sem

open Classical

abbrev Fn := (ℕ → Bool) → Bool

def z0 : ℕ → Bool := fun _ => false

def N (f : Fn) : Fn := fun y => Bool.xor (f z0) (f y)

def Triv (f : Fn) : Prop :=
  (∃ c : Bool, f = fun _ => c) ∨ ∃ (i : ℕ) (s : Bool), f = fun y => Bool.xor s (y i)

def Step (A : Fn → Prop) (f : Fn) : Prop :=
  ∃ u v : Fn, A u ∧ A v ∧ ∃ s su sv : Bool,
    f = fun y => Bool.xor s (Bool.xor su (u y) && Bool.xor sv (v y))

def SC (S : Finset Fn) : Prop :=
  (∀ f ∈ S, ¬ Triv f ∧ f z0 = false) ∧
  ∀ T : Finset Fn, T ⊆ S → T.Nonempty →
    ∃ f ∈ T, Step (fun u => Triv u ∨ (u ∈ S ∧ u ∉ T)) f

def res (i : ℕ) (β : Bool) (f : Fn) : Fn := fun y => f (Function.update y i β)

def Ind (i : ℕ) (f : Fn) : Prop :=
  ∀ y, f (Function.update y i true) = f (Function.update y i false)

theorem bx1 : ∀ a b c : Bool, Bool.xor (Bool.xor a b) (Bool.xor a c) = Bool.xor b c := by decide

theorem bx2 : ∀ a b : Bool, Bool.xor a (Bool.xor a b) = b := by decide

theorem bx3 : ∀ s su sv a1 a2 b1 b2 : Bool,
    Bool.xor (Bool.xor s (Bool.xor su a1 && Bool.xor sv b1)) (Bool.xor s (Bool.xor su a2 && Bool.xor sv b2)) =
    Bool.xor (Bool.xor (Bool.xor s (Bool.xor su a1 && Bool.xor sv b1)) s)
      (Bool.xor (Bool.xor su a1) (Bool.xor a1 a2) && Bool.xor (Bool.xor sv b1) (Bool.xor b1 b2)) := by decide

theorem bx4 : ∀ s su t w : Bool, Bool.xor s (Bool.xor su (Bool.xor t (Bool.xor su t)) && w) = s := by decide

theorem bx5 : ∀ s sv t w : Bool, Bool.xor s (w && Bool.xor sv (Bool.xor t (Bool.xor sv t))) = s := by decide

theorem bx6 : ∀ w sa sb x y : Bool, Bool.xor w (Bool.xor sa x || Bool.xor sb y) =
    Bool.xor (Bool.xor w true) (Bool.xor (Bool.xor true sa) x && Bool.xor (Bool.xor true sb) y) := by decide

theorem upd_self {z : ℕ → Bool} {i : ℕ} {β : Bool} (h : z i = β) : Function.update z i β = z := by
  subst h; exact Function.update_eq_self i z

theorem N_z0 (f : Fn) : N f z0 = false := by simp [N]

theorem N_of_norm {f : Fn} (h : f z0 = false) : N f = f := by
  funext y; simp [N, h]

theorem f_eq_xor_N (f : Fn) : f = fun y => Bool.xor (f z0) (N f y) := by
  funext y; exact (bx2 (f z0) (f y)).symm

theorem N_xor (s : Bool) (f : Fn) : N (fun y => Bool.xor s (f y)) = N f := by
  funext y; exact bx1 s (f z0) (f y)

theorem N_const (κ : Bool) : N (fun _ => κ) = fun _ => false := by
  funext y; simp [N]

theorem triv_xor {f : Fn} (h : Triv f) (s : Bool) : Triv (fun y => Bool.xor s (f y)) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, t, rfl⟩
  · exact Or.inl ⟨Bool.xor s c, rfl⟩
  · exact Or.inr ⟨k, Bool.xor s t, by funext y; simp⟩

theorem triv_N {f : Fn} (h : Triv f) : Triv (N f) := triv_xor h (f z0)

theorem triv_of_N {f : Fn} (h : Triv (N f)) : Triv f := by
  rw [f_eq_xor_N f]; exact triv_xor h (f z0)

theorem N_res_N (i : ℕ) (β : Bool) (f : Fn) : N (res i β (N f)) = N (res i β f) := by
  funext y
  exact bx1 (f z0) (f (Function.update z0 i β)) (f (Function.update y i β))

theorem res_of_ind {i : ℕ} {f : Fn} (h : Ind i f) (β : Bool) : res i β f = f := by
  funext y
  show f (Function.update y i β) = f y
  have a1 := h y
  have e : f (Function.update y i (y i)) = f y := by rw [Function.update_eq_self]
  rw [← e]
  cases β <;> cases y i
  · rfl
  · exact a1.symm
  · exact a1
  · rfl

theorem ind_step {i : ℕ} {u v : Fn} (hu : Ind i u) (hv : Ind i v) (s su sv : Bool) :
    Ind i (fun y => Bool.xor s (Bool.xor su (u y) && Bool.xor sv (v y))) := by
  intro y
  show Bool.xor s (Bool.xor su (u _) && Bool.xor sv (v _)) = Bool.xor s (Bool.xor su (u _) && Bool.xor sv (v _))
  rw [hu y, hv y]

theorem ind_of_N {i : ℕ} {f : Fn} (h : Ind i (N f)) : Ind i f := by
  intro y
  have := h y
  simp only [N] at this
  have e := congrArg (Bool.xor (f z0)) this
  rw [bx2, bx2] at e
  exact e

theorem res_pi (i : ℕ) (β s : Bool) : res i β (fun y => Bool.xor s (y i)) = fun _ => Bool.xor s β := by
  funext y; simp [res]

theorem triv_res {i : ℕ} {β : Bool} {f : Fn} (h : Triv f) : Triv (res i β f) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, s, rfl⟩
  · exact Or.inl ⟨c, rfl⟩
  · by_cases hk : k = i
    · subst hk; exact Or.inl ⟨Bool.xor s β, res_pi k β s⟩
    · exact Or.inr ⟨k, s, by funext y; simp [res, Function.update_of_ne hk]⟩

theorem triv_dep {i : ℕ} {f : Fn} (h : Triv f) (hd : ¬ Ind i f) :
    ∃ s : Bool, f = fun y => Bool.xor s (y i) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, s, rfl⟩
  · exact absurd (fun _ => rfl) hd
  · by_cases hk : k = i
    · subst hk; exact ⟨s, rfl⟩
    · exact absurd (fun y => by simp [Function.update_of_ne hk]) hd

theorem sc_cut {S : Finset Fn} (h : SC S) (i : ℕ) (β : Bool) : SC (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · refine ⟨(Finset.mem_filter.mp hf).2, ?_⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
    exact N_z0 _
  intro T' hT' hne
  have hTS : S.filter (fun f => N (res i β f) ∈ T') ⊆ S := Finset.filter_subset _ _
  have hTne : (S.filter (fun f => N (res i β f) ∈ T')).Nonempty := by
    obtain ⟨h0, hh0⟩ := hne
    obtain ⟨f, hfS, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hT' hh0)).1
    exact ⟨f, Finset.mem_filter.mpr ⟨hfS, hh0⟩⟩
  obtain ⟨f, hfT, u, v, hu, hv, s, su, sv, hop⟩ := h.2 _ hTS hTne
  have hfT' := (Finset.mem_filter.mp hfT).2
  have conv : ∀ w : Fn, (Triv w ∨ (w ∈ S ∧ w ∉ S.filter (fun f => N (res i β f) ∈ T'))) →
      (Triv (N (res i β w)) ∨ (N (res i β w) ∈ ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ∧ N (res i β w) ∉ T')) := by
    intro w hw
    rcases hw with hw | ⟨hwS, hwT⟩
    · exact Or.inl (triv_N (triv_res hw))
    · by_cases ht : Triv (N (res i β w))
      · exact Or.inl ht
      · refine Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hwS, ht⟩, ?_⟩
        intro hin; exact hwT (Finset.mem_filter.mpr ⟨hwS, hin⟩)
  refine ⟨N (res i β f), hfT', N (res i β u), N (res i β v), conv u hu, conv v hv,
    Bool.xor (Bool.xor s (Bool.xor su (res i β u z0) && Bool.xor sv (res i β v z0))) s,
    Bool.xor su (res i β u z0), Bool.xor sv (res i β v z0), ?_⟩
  rw [hop]
  funext y
  exact bx3 s su sv (res i β u z0) (res i β u y) (res i β v z0) (res i β v y)

theorem direct {S : Finset Fn} (h : SC S) {i : ℕ} {c : Fn} (hc : c ∈ S) (hd : ¬ Ind i c) :
    ∃ f ∈ S, ¬ Ind i f ∧ ∃ β κ, res i β f = fun _ => κ := by
  obtain ⟨f, hfD, u, v, hu, hv, s, su, sv, hop⟩ :=
    h.2 (S.filter (fun f => ¬ Ind i f)) (Finset.filter_subset _ _)
    ⟨c, Finset.mem_filter.mpr ⟨hc, hd⟩⟩
  have hfS := (Finset.mem_filter.mp hfD).1
  have hfd := (Finset.mem_filter.mp hfD).2
  have cls : ∀ w : Fn, (Triv w ∨ (w ∈ S ∧ w ∉ S.filter (fun f => ¬ Ind i f))) →
      (Ind i w ∨ ∃ t : Bool, w = fun y => Bool.xor t (y i)) := by
    intro w hw
    by_cases hdw : Ind i w
    · exact Or.inl hdw
    · rcases hw with hw | ⟨hwS, hwD⟩
      · exact Or.inr (triv_dep hw hdw)
      · exact absurd (Finset.mem_filter.mpr ⟨hwS, hdw⟩) hwD
  refine ⟨f, hfS, hfd, ?_⟩
  rcases cls u hu with hu' | ⟨t, rfl⟩
  · rcases cls v hv with hv' | ⟨t, rfl⟩
    · exact absurd (hop ▸ ind_step hu' hv' s su sv) hfd
    · refine ⟨Bool.xor sv t, s, ?_⟩
      rw [hop]; funext y
      show Bool.xor s (Bool.xor su (u _) && Bool.xor sv (Bool.xor t (Function.update y i (Bool.xor sv t) i))) = s
      rw [Function.update_self]; exact bx5 s sv t _
  · refine ⟨Bool.xor su t, s, ?_⟩
    rw [hop]; funext y
    show Bool.xor s (Bool.xor su (Bool.xor t (Function.update y i (Bool.xor su t) i)) && Bool.xor sv (v _)) = s
    rw [Function.update_self]; exact bx4 s su t _

theorem loss1 {S : Finset Fn} (h : SC S) {i : ℕ} {c : Fn} (hc : c ∈ S) (hd : ¬ Ind i c) :
    ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card + 1 ≤ S.card := by
  obtain ⟨f, hfS, -, β, κ, hκ⟩ := direct h hc hd
  refine ⟨β, ?_⟩
  have sub : ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ⊆ (S.erase f).image (fun f => N (res i β f)) := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := Finset.mem_filter.mp hg
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hg1
    have hne : e ≠ f := by
      rintro rfl; apply hg2; rw [hκ, N_const]; exact Or.inl ⟨false, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, heS⟩)
  have c1 := Finset.card_le_card sub
  have c2 : ((S.erase f).image (fun f => N (res i β f))).card ≤ (S.erase f).card := Finset.card_image_le
  have c3 := Finset.card_erase_of_mem hfS
  have c4 : 0 < S.card := Finset.card_pos.mpr ⟨f, hfS⟩
  omega

theorem loss2 {S : Finset Fn} (h : SC S) {i : ℕ} {c : Fn} (hc : c ∈ S) (hd : ¬ Ind i c)
    (hnc : ∀ β κ, res i β c ≠ fun _ => κ) :
    ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card + 2 ≤ S.card := by
  obtain ⟨f, hfS, hfd, β, κ, hκ⟩ := direct h hc hd
  refine ⟨β, ?_⟩
  have hcf : c ≠ f := by
    rintro rfl; exact hnc β κ hκ
  have hcD : c ∈ (S.filter (fun f => ¬ Ind i f)).erase f :=
    Finset.mem_erase.mpr ⟨hcf, Finset.mem_filter.mpr ⟨hc, hd⟩⟩
  obtain ⟨g, hgD, u, v, hu, hv, s, su, sv, hg⟩ := h.2 ((S.filter (fun f => ¬ Ind i f)).erase f)
    ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) ⟨c, hcD⟩
  have hgf : g ≠ f := (Finset.mem_erase.mp hgD).1
  have hgS : g ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hgD).2).1
  have hgd : ¬ Ind i g := (Finset.mem_filter.mp (Finset.mem_erase.mp hgD).2).2
  have cls : ∀ w : Fn, (Triv w ∨ (w ∈ S ∧ w ∉ (S.filter (fun f => ¬ Ind i f)).erase f)) →
      ((Ind i w ∧ (Triv w ∨ (w ∈ S ∧ w ≠ f ∧ w ≠ g))) ∨ ∃ κ', res i β w = fun _ => κ') := by
    intro w hw
    by_cases hdw : Ind i w
    · left
      refine ⟨hdw, ?_⟩
      rcases hw with hw | ⟨hwS, -⟩
      · exact Or.inl hw
      · refine Or.inr ⟨hwS, ?_, ?_⟩
        · rintro rfl; exact hfd hdw
        · rintro rfl; exact hgd hdw
    · right
      rcases hw with hw | ⟨hwS, hwD⟩
      · obtain ⟨t, rfl⟩ := triv_dep hw hdw
        exact ⟨Bool.xor t β, res_pi i β t⟩
      · have : w = f := by
          by_contra hne
          exact hwD (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hwS, hdw⟩⟩)
        rw [this]; exact ⟨κ, hκ⟩
  have constR : ∀ κ' : Bool, res i β g = (fun _ => κ') →
      (Triv (N (res i β g)) ∨ ∃ w ∈ S, w ≠ f ∧ w ≠ g ∧ N (res i β w) = N (res i β g)) := by
    intro κ' e
    left; rw [e, N_const]; exact Or.inl ⟨false, rfl⟩
  have keepR : ∀ w : Fn, (Ind i w ∧ (Triv w ∨ (w ∈ S ∧ w ≠ f ∧ w ≠ g))) →
      ∀ s' : Bool, res i β g = (fun y => Bool.xor s' (w y)) →
      (Triv (N (res i β g)) ∨ ∃ w ∈ S, w ≠ f ∧ w ≠ g ∧ N (res i β w) = N (res i β g)) := by
    intro w hw s' e
    rcases hw.2 with ht | ⟨hwS, h1, h2⟩
    · left; rw [e]; exact triv_N (triv_xor ht s')
    · right
      refine ⟨w, hwS, h1, h2, ?_⟩
      rw [e, N_xor, res_of_ind hw.1]
  have hres : res i β g = fun y => Bool.xor s (Bool.xor su (res i β u y) && Bool.xor sv (res i β v y)) := by
    rw [hg]; rfl
  have R : Triv (N (res i β g)) ∨ ∃ w ∈ S, w ≠ f ∧ w ≠ g ∧ N (res i β w) = N (res i β g) := by
    rcases cls u hu with hu' | ⟨κu, hκu⟩
    · rcases cls v hv with hv' | ⟨κv, hκv⟩
      · exact absurd (hg ▸ ind_step hu'.1 hv'.1 s su sv) hgd
      · rw [hκv, res_of_ind hu'.1] at hres
        cases hb : Bool.xor sv κv
        · apply constR s
          rw [hres]; funext y; simp [hb]
        · apply keepR u hu' (Bool.xor s su)
          rw [hres]; funext y; simp [hb]
    · rw [hκu] at hres
      cases ha : Bool.xor su κu
      · apply constR s
        rw [hres]; funext y; simp [ha]
      · rcases cls v hv with hv' | ⟨κv, hκv⟩
        · rw [res_of_ind hv'.1] at hres
          apply keepR v hv' (Bool.xor s sv)
          rw [hres]; funext y; simp [ha]
        · rw [hκv] at hres
          exact constR _ hres
  have sub : ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ⊆ ((S.erase f).erase g).image (fun f => N (res i β f)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hk1
    have hne : e ≠ f := by
      rintro rfl; apply hk2; rw [hκ, N_const]; exact Or.inl ⟨false, rfl⟩
    by_cases heg : e = g
    · subst heg
      rcases R with ht | ⟨w, hwS, h1, h2, e2⟩
      · exact absurd ht hk2
      · rw [← e2]
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hwS⟩⟩)
    · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨heg, Finset.mem_erase.mpr ⟨hne, heS⟩⟩)
  have c1 := Finset.card_le_card sub
  have c2 : (((S.erase f).erase g).image (fun f => N (res i β f))).card ≤ ((S.erase f).erase g).card :=
    Finset.card_image_le
  have c3 := Finset.card_erase_of_mem hfS
  have c4 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hgf, hgS⟩)
  have c5 : 1 < S.card := Finset.one_lt_card.mpr ⟨f, hfS, g, hgS, fun e => hgf e.symm⟩
  omega

def H1 (c : Fn) (V : Finset ℕ) : Prop :=
  ∀ i ∈ V, ∀ y : ℕ → Bool, ∃ y' : ℕ → Bool, (∀ t ∈ V, t ≠ i → y' t = y t) ∧
    c (Function.update y' i true) ≠ c (Function.update y' i false)

def H2 (c : Fn) (V : Finset ℕ) : Prop :=
  ∀ i ∈ V, ∀ (y : ℕ → Bool) (s : Bool), ∃ y' : ℕ → Bool, (∀ t ∈ V, t ≠ i → y' t = y t) ∧
    c y' ≠ Bool.xor s (y' i)

theorem h1_dep {c : Fn} {V : Finset ℕ} (h : H1 c V) {i : ℕ} (hi : i ∈ V) : ¬ Ind i c := by
  obtain ⟨y', -, hy'⟩ := h i hi (fun _ => false)
  exact fun hind => hy' (hind y')

theorem h1_res {c : Fn} {V : Finset ℕ} (h : H1 c V) {i0 : ℕ} (hi0 : i0 ∈ V) (β : Bool) :
    H1 (res i0 β c) (V.erase i0) := by
  intro i hi y
  obtain ⟨hne, hiV⟩ := Finset.mem_erase.mp hi
  obtain ⟨y', hy1, hy2⟩ := h i hiV (Function.update y i0 β)
  have hb : y' i0 = β := by rw [hy1 i0 hi0 (Ne.symm hne)]; simp
  refine ⟨y', ?_, ?_⟩
  · intro t ht hti
    obtain ⟨ht0, htV⟩ := Finset.mem_erase.mp ht
    rw [hy1 t htV hti, Function.update_of_ne ht0]
  · have e : ∀ b : Bool, res i0 β c (Function.update y' i b) = c (Function.update y' i b) := by
      intro b
      show c (Function.update (Function.update y' i b) i0 β) = _
      rw [upd_self (by rw [Function.update_of_ne (Ne.symm hne)]; exact hb)]
    rw [e true, e false]; exact hy2

theorem h2_res {c : Fn} {V : Finset ℕ} (h : H2 c V) {i0 : ℕ} (hi0 : i0 ∈ V) (β : Bool) :
    H2 (res i0 β c) (V.erase i0) := by
  intro i hi y s
  obtain ⟨hne, hiV⟩ := Finset.mem_erase.mp hi
  obtain ⟨y', hy1, hy2⟩ := h i hiV (Function.update y i0 β) s
  have hb : y' i0 = β := by rw [hy1 i0 hi0 (Ne.symm hne)]; simp
  refine ⟨y', ?_, ?_⟩
  · intro t ht hti
    obtain ⟨ht0, htV⟩ := Finset.mem_erase.mp ht
    rw [hy1 t htV hti, Function.update_of_ne ht0]
  · show c (Function.update y' i0 β) ≠ Bool.xor s (y' i)
    rw [upd_self hb]; exact hy2

theorem ind_res {i i0 : ℕ} {β : Bool} {f : Fn} (h : Ind i f) : Ind i (res i0 β f) := by
  intro y
  by_cases e : i = i0
  · subst e; show f (Function.update (Function.update y i true) i β) = f (Function.update (Function.update y i false) i β)
    simp
  · show f (Function.update (Function.update y i true) i0 β) = f (Function.update (Function.update y i false) i0 β)
    rw [Function.update_comm e, Function.update_comm e]; exact h _

theorem private_bound (q : ℕ) : ∀ (m : ℕ) (c : ℕ → Fn) (V : ℕ → Finset ℕ) (S : Finset Fn), SC S →
    ∑ j ∈ Finset.range q, (V j).card = m →
    (∀ j < q, ∀ j' < q, j ≠ j' → ∀ i ∈ V j', Ind i (c j)) →
    (∀ j < q, H1 (c j) (V j)) → (∀ j < q, H2 (c j) (V j)) →
    (∀ j < q, N (c j) ∈ S ∨ Triv (c j)) →
    ∑ j ∈ Finset.range q, (2 * (V j).card - 1) ≤ S.card := by
  intro m
  induction m with
  | zero =>
    intro c V S _ hm _ _ _ _
    have hz : ∀ j ∈ Finset.range q, (V j).card = 0 := Finset.sum_eq_zero_iff.mp hm
    rw [Finset.sum_eq_zero (fun j hj => by simp [hz j hj])]
    exact Nat.zero_le _
  | succ m ih =>
    intro c V S hS hm hpriv h1 h2 hmem
    have hex : ∃ j0 ∈ Finset.range q, (V j0).Nonempty := by
      by_contra hcon
      have : ∑ j ∈ Finset.range q, (V j).card = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        by_contra hne
        exact hcon ⟨j, hj, Finset.card_pos.mp (Nat.pos_of_ne_zero hne)⟩
      omega
    obtain ⟨j0, hj0r, i, hi⟩ := hex
    have hj0 : j0 < q := Finset.mem_range.mp hj0r
    have hdep0 : ¬ Ind i (c j0) := h1_dep (h1 j0 hj0) hi
    have hdep : ¬ Ind i (N (c j0)) := fun hh => hdep0 (ind_of_N hh)
    have hcS : N (c j0) ∈ S := by
      rcases hmem j0 hj0 with hin | ht
      · exact hin
      · exfalso
        obtain ⟨s, e⟩ := triv_dep ht hdep0
        obtain ⟨y', -, hy'⟩ := h2 j0 hj0 i hi (fun _ => false) s
        exact hy' (by rw [e])
    have hloss : ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card + (if 2 ≤ (V j0).card then 2 else 1) ≤ S.card := by
      by_cases hbig : 2 ≤ (V j0).card
      · simp only [hbig, ite_true]
        apply loss2 hS hcS hdep
        intro β κ hκ
        obtain ⟨i', hi', hne⟩ : ∃ i' ∈ V j0, i' ≠ i := by
          by_contra hcon
          have hsub : V j0 ⊆ {i} := by
            intro t ht
            by_contra htn
            exact hcon ⟨t, ht, fun e => htn (by rw [e]; exact Finset.mem_singleton_self i)⟩
          have := Finset.card_le_card hsub
          simp at this
          omega
        have hh := h1_res (h1 j0 hj0) hi β
        have hdep' := h1_dep hh (Finset.mem_erase.mpr ⟨hne, hi'⟩)
        apply hdep'
        have hc : res i β (c j0) = fun _ => Bool.xor (c j0 z0) κ := by
          funext y
          have := congrFun hκ y
          simp only [res, N] at this
          show c j0 (Function.update y i β) = _
          rw [← this, bx2]
        rw [hc]; intro y; rfl
      · simp only [hbig, ite_false]
        exact loss1 hS hcS hdep
    obtain ⟨β, hβ⟩ := hloss
    have key := ih (fun j => res i β (c j)) (Function.update V j0 ((V j0).erase i)) (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)))
      (sc_cut hS i β) ?_ ?_ ?_ ?_ ?_
    · have s1 := Finset.add_sum_erase (Finset.range q) (fun j => 2 * (V j).card - 1) hj0r
      have s2 := Finset.add_sum_erase (Finset.range q)
        (fun j => 2 * ((Function.update V j0 ((V j0).erase i)) j).card - 1) hj0r
      have s3 : ∑ j ∈ (Finset.range q).erase j0,
          (2 * ((Function.update V j0 ((V j0).erase i)) j).card - 1) =
          ∑ j ∈ (Finset.range q).erase j0, (2 * (V j).card - 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have s4 : ((Function.update V j0 ((V j0).erase i)) j0).card = (V j0).card - 1 := by
        rw [Function.update_self]; exact Finset.card_erase_of_mem hi
      have s5 : 0 < (V j0).card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [s3, s4] at s2
      split_ifs at hβ <;> omega
    · have s1 := Finset.add_sum_erase (Finset.range q) (fun j => (V j).card) hj0r
      have s2 := Finset.add_sum_erase (Finset.range q)
        (fun j => ((Function.update V j0 ((V j0).erase i)) j).card) hj0r
      have s3 : ∑ j ∈ (Finset.range q).erase j0,
          ((Function.update V j0 ((V j0).erase i)) j).card =
          ∑ j ∈ (Finset.range q).erase j0, (V j).card := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have s4 : ((Function.update V j0 ((V j0).erase i)) j0).card = (V j0).card - 1 := by
        rw [Function.update_self]; exact Finset.card_erase_of_mem hi
      have s5 : 0 < (V j0).card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [s3, s4] at s2
      omega
    · intro j hj j' hj' hne i' hi'
      apply ind_res
      apply hpriv j hj j' hj' hne
      by_cases e : j' = j0
      · subst e; rw [Function.update_self] at hi'; exact Finset.mem_of_mem_erase hi'
      · rw [Function.update_of_ne e] at hi'; exact hi'
    · intro j hj
      by_cases e : j = j0
      · subst e; rw [Function.update_self]; exact h1_res (h1 j hj) hi β
      · rw [Function.update_of_ne e]
        have : res i β (c j) = c j := res_of_ind (hpriv j hj j0 hj0 e i hi) β
        show H1 (res i β (c j)) (V j)
        rw [this]; exact h1 j hj
    · intro j hj
      by_cases e : j = j0
      · subst e; rw [Function.update_self]; exact h2_res (h2 j hj) hi β
      · rw [Function.update_of_ne e]
        have : res i β (c j) = c j := res_of_ind (hpriv j hj j0 hj0 e i hi) β
        show H2 (res i β (c j)) (V j)
        rw [this]; exact h2 j hj
    · intro j hj
      rcases hmem j hj with hin | ht
      · by_cases ht : Triv (N (res i β (c j)))
        · exact Or.inr (triv_of_N ht)
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨N (c j), hin, N_res_N i β (c j)⟩, ht⟩
      · exact Or.inr (triv_res ht)

theorem bx6' : ∀ sa sb x y : Bool, (Bool.xor sa x || Bool.xor sb y) =
    Bool.xor true (Bool.xor (Bool.xor true sa) x && Bool.xor (Bool.xor true sb) y) := by decide

theorem bx7 : ∀ sa x : Bool, Bool.xor sa x = Bool.xor false (Bool.xor sa x && Bool.xor sa x) := by decide

theorem bx8 : ∀ s e : Bool, (!(Bool.xor s e)) = Bool.xor (!s) e := by decide

theorem bx9 : ∀ w s0 r : Bool, Bool.xor w (Bool.xor s0 r) = Bool.xor (Bool.xor w s0) r := by decide

def aoList (C : Circuit) : List (Gate × ℕ) :=
  C.gates.zipIdx.filter (fun p => !isNot p.1)

theorem gset_card (C : Circuit) (d : ℕ) :
    (((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))).card + PEqualNP.NotBracket.notCount C ≤ C.size := by
  have h0 : (((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))).card ≤ (aoList C).length := by
    have a := Finset.card_filter_le (((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset)
      (fun f => ¬ Triv f)
    have b := List.toFinset_card_le ((aoList C).map (fun p => N (W C d (d + p.2))))
    rw [List.length_map] at b
    exact a.trans b
  have h1 : (aoList C).length + (C.gates.filter isNot).length = C.gates.length :=
    ao_len C.gates isNot
  have h2 : PEqualNP.NotBracket.notCount C = (C.gates.filter isNot).length := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    unfold isNot
    cases g.op <;> simp
  show _ ≤ C.gates.length
  omega

theorem gset_mem (C : Circuit) (d t : ℕ) (g : Gate) (hget : C.gates[t]? = some g)
    (hop : g.op ≠ GateOp.not) (ht : ¬ Triv (N (W C d (d + t)))) : N (W C d (d + t)) ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) := by
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(g, t), ?_, rfl⟩), ht⟩
  unfold aoList
  refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩
  have hn : isNot g = false := by
    cases h : isNot g
    · rfl
    · exact absurd ((isNot_iff g).mp h) hop
  simp [hn]

theorem gset_norm (C : Circuit) (d : ℕ) (f : Fn) (hf : f ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))) : ¬ Triv f ∧ f z0 = false := by
  refine ⟨(Finset.mem_filter.mp hf).2, ?_⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1)
  exact N_z0 _

theorem signed_wire (C : Circuit) (d : ℕ) (T : Finset Fn) (B : ℕ)
    (hmin : ∀ t, d + t < B → ∀ g, C.gates[t]? = some g → g.op ≠ GateOp.not →
      N (W C d (d + t)) ∉ T) :
    ∀ a, a < B → ∃ (s : Bool) (E : Fn), (Triv E ∨ (E ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ E ∉ T)) ∧
      W C d a = fun y => Bool.xor s (E y) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro haB
    by_cases ht : Triv (W C d a)
    · exact ⟨false, W C d a, Or.inl ht, by funext y; simp⟩
    · have h1 : d ≤ a := by
        by_contra hlt
        exact ht (Or.inr ⟨a, false, by rw [W_input C d a (by omega)]; funext y; simp⟩)
      have h2 : a < d + C.gates.length := by
        by_contra hge
        exact ht (Or.inl ⟨false, W_big C d a (by omega)⟩)
      have hlen : a - d < C.gates.length := by omega
      have hget : C.gates[a - d]? = some (C.gates[a - d]) := List.getElem?_eq_getElem hlen
      generalize C.gates[a - d] = g at hget
      have had : d + (a - d) = a := by omega
      by_cases hop : g.op = GateOp.not
      · have hval : W C d a = fun y => !((g.inputs.map fun b =>
            (if b < d + (a - d) then W C d b else fun _ => false) y).headD false) := by
          funext y
          have gv := gate_value C (fun i : Fin d => y i) (a - d) g hget
          rw [had] at gv
          show (C.wires (List.ofFn (fun i : Fin d => y i))).getD a false = _
          rw [gv, hop]
          show (!((g.inputs.map _).headD false)) = _
          congr 2
          apply List.map_congr_left
          intro b _
          by_cases h : b < a
          · have h' : b < d + (a - d) := by omega
            simp [h, h', W]
          · have h' : ¬ (b < d + (a - d)) := by omega
            simp [h, h']
        rcases hi : g.inputs with _ | ⟨b, rest⟩
        · exfalso; apply ht
          rw [hval, hi]; exact Or.inl ⟨true, by funext y; simp⟩
        · by_cases hb : b < d + (a - d)
          · obtain ⟨s, E, hE, e⟩ := ih b (by omega) (by omega)
            refine ⟨!s, E, hE, ?_⟩
            rw [hval, hi]; funext y
            simp only [List.map_cons, List.headD_cons, hb, ↓reduceIte]
            rw [e]; exact bx8 s (E y)
          · exfalso; apply ht
            rw [hval, hi]; exact Or.inl ⟨true, by funext y; simp [hb]⟩
      · refine ⟨W C d a z0, N (W C d a), ?_, f_eq_xor_N _⟩
        have hnt : ¬ Triv (N (W C d a)) := fun h => ht (triv_of_N h)
        right
        have hm := gset_mem C d (a - d) g hget hop (by rw [had]; exact hnt)
        rw [had] at hm
        refine ⟨hm, ?_⟩
        have := hmin (a - d) (by omega) g hget hop
        rw [had] at this; exact this

theorem gset_sc (C : Circuit) (d : ℕ) (fan : FanInTwo C) : SC (((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))) := by
  refine ⟨gset_norm C d, ?_⟩
  intro T hT hne
  have hex : ∃ t, ∃ g, C.gates[t]? = some g ∧ g.op ≠ GateOp.not ∧ N (W C d (d + t)) ∈ T := by
    obtain ⟨f, hf⟩ := hne
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp (hT hf)).1)
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    refine ⟨p.2, p.1, List.mem_zipIdx_iff_getElem?.mp hp1, ?_, hf⟩
    intro hnot
    have := (isNot_iff p.1).mpr hnot
    simp [this] at hp2
  obtain ⟨g, hget, hop, hin⟩ := Nat.find_spec hex
  have hmin : ∀ t, d + t < d + Nat.find hex → ∀ g, C.gates[t]? = some g → g.op ≠ GateOp.not →
      N (W C d (d + t)) ∉ T := by
    intro t ht g' hg' hop' hmem
    exact Nat.find_min hex (by omega) ⟨g', hg', hop', hmem⟩
  have sw := signed_wire C d T (d + Nat.find hex) hmin
  generalize Nat.find hex = t0 at hget hin hmin sw
  have hgmem : g ∈ C.gates := List.mem_of_getElem? hget
  obtain ⟨hopS, hlen2⟩ := fan g hgmem
  have hop' : g.op = GateOp.and ∨ g.op = GateOp.or := by
    have : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by simpa using hopS
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hop
  have hval : W C d (d + t0) = fun y => g.op.eval (g.inputs.map fun a =>
      (if a < d + t0 then W C d a else fun _ => false) y) := by
    funext y
    have := gate_value C (fun i : Fin d => y i) t0 g hget
    show (C.wires (List.ofFn (fun i : Fin d => y i))).getD (d + t0) false = _
    rw [this]
    congr 1
    apply List.map_congr_left
    intro a _
    by_cases h : a < d + t0
    · simp [h, W]
    · simp [h]
  have hU : ∀ a : ℕ, ∃ (s : Bool) (E : Fn), (Triv E ∨ (E ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ E ∉ T)) ∧
      (if a < d + t0 then W C d a else fun _ => false) = fun y => Bool.xor s (E y) := by
    intro a
    by_cases h : a < d + t0
    · simp only [h, ↓reduceIte]; exact sw a h
    · simp only [h, ↓reduceIte]
      exact ⟨false, fun _ => false, Or.inl (Or.inl ⟨false, rfl⟩), by funext y; rfl⟩
  have hform : ∃ (u v : Fn) (s0 su sv : Bool), (Triv u ∨ (u ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ u ∉ T)) ∧
      (Triv v ∨ (v ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ v ∉ T)) ∧
      W C d (d + t0) = fun y => Bool.xor s0 (Bool.xor su (u y) && Bool.xor sv (v y)) := by
    rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
    · rcases hop' with ho | ho
      · refine ⟨fun _ => false, fun _ => false, true, false, false,
          Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩), ?_⟩
        rw [hval]; funext y; simp [hi, ho, GateOp.eval]
      · refine ⟨fun _ => false, fun _ => false, false, false, false,
          Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩), ?_⟩
        rw [hval]; funext y; simp [hi, ho, GateOp.eval]
    · obtain ⟨sa, Ea, hEa, ea⟩ := hU a
      refine ⟨Ea, Ea, false, sa, sa, hEa, hEa, ?_⟩
      rw [hval]; funext y
      have e1 : (if a < d + t0 then W C d a else fun _ => false) y = Bool.xor sa (Ea y) := by rw [ea]
      rcases hop' with ho | ho
      · simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1]
        rw [← bx7]; simp
      · simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1]
        rw [← bx7]; simp
    · obtain ⟨sa, Ea, hEa, ea⟩ := hU a
      obtain ⟨sb, Eb, hEb, eb⟩ := hU b
      have e1 : ∀ y, (if a < d + t0 then W C d a else fun _ => false) y = Bool.xor sa (Ea y) := by
        intro y; rw [ea]
      have e2 : ∀ y, (if b < d + t0 then W C d b else fun _ => false) y = Bool.xor sb (Eb y) := by
        intro y; rw [eb]
      rcases hop' with ho | ho
      · refine ⟨Ea, Eb, false, sa, sb, hEa, hEb, ?_⟩
        rw [hval]; funext y
        simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1, e2]
        simp
      · refine ⟨Ea, Eb, true, Bool.xor true sa, Bool.xor true sb, hEa, hEb, ?_⟩
        rw [hval]; funext y
        simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1, e2]
        rw [← bx6']; simp
    · exfalso; rw [hi] at hlen2; simp at hlen2
  obtain ⟨u, v, s0, su, sv, hu, hv, hW⟩ := hform
  refine ⟨N (W C d (d + t0)), hin, u, v, hu, hv, Bool.xor (W C d (d + t0) z0) s0, su, sv, ?_⟩
  funext y
  show Bool.xor (W C d (d + t0) z0) (W C d (d + t0) y) = _
  rw [← bx9]
  congr 1
  rw [hW]

theorem peel : ∀ (m : ℕ) (c : Fn) (V : Finset ℕ) (S : Finset Fn), SC S → V.card = m →
    H1 c V → H2 c V → (N c ∈ S ∨ Triv c) →
    ∃ S' : Finset Fn, SC S' ∧ S'.card + (2 * V.card - 1) ≤ S.card ∧
      ∀ g : Fn, (∀ i ∈ V, Ind i g) → (N g ∈ S ∨ Triv g) → (N g ∈ S' ∨ Triv g) := by
  intro m
  induction m with
  | zero =>
    intro c V S hS hm _ _ _
    refine ⟨S, hS, ?_, fun g _ hg => hg⟩
    rw [hm]
    omega
  | succ m ih =>
    intro c V S hS hm h1 h2 hmem
    obtain ⟨i, hi⟩ : V.Nonempty := Finset.card_pos.mp (by omega)
    have hdep0 : ¬ Ind i c := h1_dep h1 hi
    have hdep : ¬ Ind i (N c) := fun hh => hdep0 (ind_of_N hh)
    have hcS : N c ∈ S := by
      rcases hmem with hin | ht
      · exact hin
      · exfalso
        obtain ⟨s, e⟩ := triv_dep ht hdep0
        obtain ⟨y', -, hy'⟩ := h2 i hi (fun _ => false) s
        exact hy' (by rw [e])
    have hloss : ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card +
        (if 2 ≤ V.card then 2 else 1) ≤ S.card := by
      by_cases hbig : 2 ≤ V.card
      · simp only [hbig, ite_true]
        apply loss2 hS hcS hdep
        intro β κ hκ
        obtain ⟨i', hi', hne⟩ : ∃ i' ∈ V, i' ≠ i := by
          by_contra hcon
          have hsub : V ⊆ {i} := by
            intro t ht
            by_contra htn
            exact hcon ⟨t, ht, fun e => htn (by rw [e]; exact Finset.mem_singleton_self i)⟩
          have := Finset.card_le_card hsub
          simp at this
          omega
        have hh := h1_res h1 hi β
        have hdep' := h1_dep hh (Finset.mem_erase.mpr ⟨hne, hi'⟩)
        apply hdep'
        have hc : res i β c = fun _ => Bool.xor (c z0) κ := by
          funext y
          have := congrFun hκ y
          simp only [res, N] at this
          show c (Function.update y i β) = _
          rw [← this, bx2]
        rw [hc]; intro y; rfl
      · simp only [hbig, ite_false]
        exact loss1 hS hcS hdep
    obtain ⟨β, hβ⟩ := hloss
    have hcard : (V.erase i).card = V.card - 1 := Finset.card_erase_of_mem hi
    have hmem' : N (res i β c) ∈ ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ∨
        Triv (res i β c) := by
      by_cases ht : Triv (N (res i β c))
      · exact Or.inr (triv_of_N ht)
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨N c, hcS, N_res_N i β c⟩, ht⟩
    obtain ⟨S', hS', hc', hp'⟩ := ih (res i β c) (V.erase i)
      ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) (sc_cut hS i β)
      (by omega) (h1_res h1 hi β) (h2_res h2 hi β) hmem'
    refine ⟨S', hS', ?_, ?_⟩
    · rw [hcard] at hc'
      split_ifs at hβ <;> omega
    · intro g hg hgm
      have hgi : res i β g = g := res_of_ind (hg i hi) β
      apply hp' g (fun t ht => hg t (Finset.mem_of_mem_erase ht))
      rcases hgm with hin | ht
      · by_cases ht : Triv (N g)
        · exact Or.inr (triv_of_N ht)
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨N g, hin, ?_⟩, ht⟩
          rw [N_res_N, hgi]
      · exact Or.inr ht

def cf {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) : Fn :=
  fun y => (List.finRange n).any (fun i => y (pos a i).val && y (pos b i).val)

theorem cf_true {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) (y : ℕ → Bool) :
    cf pos a b y = true ↔ ∃ i : Fin n, y (pos a i).val = true ∧ y (pos b i).val = true := by
  unfold cf
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, by simpa using h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, List.mem_finRange i, by simpa using h⟩

theorem cf_z0 {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) : cf pos a b z0 = false := by
  cases h : cf pos a b z0 with
  | false => rfl
  | true =>
    obtain ⟨i, h1, _⟩ := (cf_true pos a b z0).mp h
    simp [z0] at h1

def Vset {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (w : Fin p) : Finset ℕ :=
  Finset.univ.image (fun i : Fin n => (pos w i).val)

theorem vset_card {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i') (w : Fin p) : (Vset pos w).card = n := by
  unfold Vset
  rw [Finset.card_image_of_injective]
  · simp
  · intro i i' e
    exact (hpos _ _ _ _ (Fin.ext e)).2

theorem vset_not {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i') {w a : Fin p} (haw : a ≠ w) (k : Fin n) :
    (pos a k).val ∉ Vset pos w := by
  intro h
  obtain ⟨i, -, e⟩ := Finset.mem_image.mp h
  exact haw (hpos _ _ _ _ (Fin.ext e)).1.symm

theorem cf_single {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a : Fin p) (i : Fin n) (haw : a ≠ w) (y' : ℕ → Bool)
    (hy : ∀ k : Fin n, y' (pos a k).val = decide (k = i)) (b : Bool) :
    cf pos w a (Function.update y' (pos w i).val b) = b := by
  apply Bool.eq_iff_iff.mpr
  rw [cf_true]
  have e1 (k : Fin n) : (pos a k).val ≠ (pos w i).val := fun e => haw (hpos _ _ _ _ (Fin.ext e)).1
  constructor
  · rintro ⟨k, hw, ha⟩
    rw [Function.update_of_ne (e1 k), hy] at ha
    have hk : k = i := of_decide_eq_true ha
    rw [hk, Function.update_self] at hw
    exact hw
  · intro hb
    refine ⟨i, ?_, ?_⟩
    · rw [Function.update_self]; exact hb
    · rw [Function.update_of_ne (e1 i), hy]; exact decide_eq_true rfl

theorem cf_h1 {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a : Fin p) (haw : a ≠ w) : H1 (cf pos w a) (Vset pos w) := by
  intro t ht y
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨fun z => if z ∈ Vset pos w then y z else decide (z = (pos a i).val), ?_, ?_⟩
  · intro t' ht' _
    simp only [ht', ↓reduceIte]
  · have hy : ∀ k : Fin n, (fun z => if z ∈ Vset pos w then y z else decide (z = (pos a i).val))
        (pos a k).val = decide (k = i) := by
      intro k
      simp only [vset_not pos hpos haw k, ↓reduceIte]
      apply decide_eq_decide.mpr
      constructor
      · intro e; exact (hpos _ _ _ _ (Fin.ext e)).2
      · intro e; rw [e]
    rw [cf_single pos hpos w a i haw _ hy true, cf_single pos hpos w a i haw _ hy false]
    decide

theorem cf_h2 {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a : Fin p) (haw : a ≠ w) : H2 (cf pos w a) (Vset pos w) := by
  intro t ht y s
  refine ⟨fun z => if z = t then !s else if z ∈ Vset pos w then y z else false, ?_, ?_⟩
  · intro t' ht' hne
    simp only [hne, ht', ↓reduceIte]
  · have hc : cf pos w a (fun z => if z = t then !s else if z ∈ Vset pos w then y z else false) = false := by
      cases h : cf pos w a (fun z => if z = t then !s else if z ∈ Vset pos w then y z else false) with
      | false => rfl
      | true =>
        obtain ⟨k, _, hk⟩ := (cf_true pos w a _).mp h
        have hnt : (pos a k).val ≠ t := fun e => vset_not pos hpos haw k (e ▸ ht)
        simp only [hnt, vset_not pos hpos haw k, ↓reduceIte] at hk
        exact absurd hk (by decide)
    rw [hc]
    simp only [↓reduceIte]
    cases s <;> decide

theorem cf_ind {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a b : Fin p) (h1 : w ≠ a) (h2 : w ≠ b) : ∀ t ∈ Vset pos w, Ind t (cf pos a b) := by
  intro t ht y
  have ka : ∀ (β : Bool) (k : Fin n), Function.update y t β (pos a k).val = y (pos a k).val := by
    intro β k
    exact Function.update_of_ne (fun e : (pos a k).val = t => vset_not pos hpos (Ne.symm h1) k (by rw [e]; exact ht)) _ _
  have kb : ∀ (β : Bool) (k : Fin n), Function.update y t β (pos b k).val = y (pos b k).val := by
    intro β k
    exact Function.update_of_ne (fun e : (pos b k).val = t => vset_not pos hpos (Ne.symm h2) k (by rw [e]; exact ht)) _ _
  apply Bool.eq_iff_iff.mpr
  rw [cf_true, cf_true]
  simp only [ka, kb]

theorem cf_nontriv {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (a b : Fin p) (hn : 0 < n) (hab : a ≠ b) : ¬ Triv (cf pos a b) := by
  rintro (⟨c, hc⟩ | ⟨t, s, hs⟩)
  · have h0 := cf_z0 pos a b
    rw [hc] at h0
    have h1 : cf pos a b (fun _ => true) = true := (cf_true pos a b _).mpr ⟨⟨0, hn⟩, rfl, rfl⟩
    rw [hc] at h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  · have h0 := cf_z0 pos a b
    rw [hs] at h0
    have hs0 : s = false := by simpa [z0] using h0
    have h1 := congrFun hs (fun z => decide (z = t))
    rw [hs0] at h1
    have h2 : cf pos a b (fun z => decide (z = t)) = true := by rw [h1]; simp
    obtain ⟨k, e1, e2⟩ := (cf_true pos a b _).mp h2
    have e1' := of_decide_eq_true e1
    have e2' := of_decide_eq_true e2
    exact hab (hpos _ _ _ _ (Fin.ext (e1'.trans e2'.symm))).1

theorem wire_mem (C : Circuit) (d a : ℕ) :
    N (W C d a) ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∨
      Triv (W C d a) := by
  obtain ⟨s, E, hE, eW⟩ := signed_wire C d ∅ (a + 1)
    (fun _ _ _ _ _ => Finset.notMem_empty _) a (Nat.lt_succ_self _)
  rw [eW]
  rcases hE with ht | ⟨hin, -⟩
  · exact Or.inr (triv_xor ht s)
  · left
    rw [N_xor, N_of_norm (gset_norm C _ E hin).2]; exact hin

theorem peel_all {p n d r : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (u1 v1 : Fin r → Fin p) (loop1 : ∀ j, u1 j ≠ v1 j)
    (order : ∀ j k : Fin r, j < k → u1 j ≠ u1 k ∧ u1 j ≠ v1 k)
    (S0 : Finset Fn) (hS0 : SC S0)
    (hmem : ∀ j : Fin r, N (cf pos (u1 j) (v1 j)) ∈ S0 ∨ Triv (cf pos (u1 j) (v1 j))) :
    ∀ r', r' ≤ r → ∃ S : Finset Fn, SC S ∧ S.card + r' * (2 * n - 1) ≤ S0.card ∧
      (∀ j : Fin r, r' ≤ j.val → N (cf pos (u1 j) (v1 j)) ∈ S ∨ Triv (cf pos (u1 j) (v1 j))) ∧
      ∀ g : Fn, (∀ j : Fin r, ∀ t ∈ Vset pos (u1 j), Ind t g) → (N g ∈ S0 ∨ Triv g) → (N g ∈ S ∨ Triv g) := by
  intro r'
  induction r' with
  | zero =>
    intro _
    exact ⟨S0, hS0, by omega, fun j _ => hmem j, fun g _ hg => hg⟩
  | succ r' ih =>
    intro hr
    obtain ⟨S, hS, hc, hm, hp⟩ := ih (by omega)
    obtain ⟨S', hS', hc', hp'⟩ := peel n (cf pos (u1 ⟨r', by omega⟩) (v1 ⟨r', by omega⟩))
      (Vset pos (u1 ⟨r', by omega⟩)) S hS (vset_card pos hpos _)
      (cf_h1 pos hpos _ _ (Ne.symm (loop1 _))) (cf_h2 pos hpos _ _ (Ne.symm (loop1 _)))
      (hm ⟨r', by omega⟩ (Nat.le_refl _))
    rw [vset_card pos hpos] at hc'
    refine ⟨S', hS', ?_, ?_, ?_⟩
    · have := Nat.add_mul r' 1 (2 * n - 1)
      omega
    · intro j hj
      have hlt : (⟨r', by omega⟩ : Fin r) < j := by
        show r' < j.val
        omega
      obtain ⟨o1, o2⟩ := order _ _ hlt
      exact hp' _ (cf_ind pos hpos _ _ _ o1 o2) (hm j (by omega))
    · intro g hg hg0
      exact hp' g (hg _) (hp g hg hg0)

theorem step_mono {A B : Fn → Prop} (h : ∀ u, A u → B u) {f : Fn} (hf : Step A f) : Step B f := by
  obtain ⟨u, v, hu, hv, rest⟩ := hf
  exact ⟨u, v, h u hu, h v hv, rest⟩

theorem sc_enum (S : Finset Fn) (h : SC S) : ∀ k, k ≤ S.card → ∃ l : List Fn, l.length = k ∧ l.Nodup ∧
    (∀ f ∈ l, f ∈ S) ∧
    ∀ (i : ℕ) (f : Fn), l[i]? = some f → Step (fun u => Triv u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) f := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨l, hl, hnd, hsub, hstep⟩ := ih (by omega)
    have hcard : l.toFinset.card = k := by rw [List.toFinset_card_of_nodup hnd, hl]
    have hne : (S \ l.toFinset).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub'
      have := Finset.card_le_card hsub'
      omega
    obtain ⟨f, hfT, hf⟩ := h.2 (S \ l.toFinset) Finset.sdiff_subset hne
    have hfS := (Finset.mem_sdiff.mp hfT).1
    have hfl : f ∉ l := fun hh => (Finset.mem_sdiff.mp hfT).2 (List.mem_toFinset.mpr hh)
    refine ⟨l ++ [f], by simp [hl], ?_, ?_, ?_⟩
    · rw [List.nodup_append_comm]
      exact List.nodup_cons.mpr ⟨hfl, hnd⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hsub g hg
      · rw [List.mem_singleton.mp hg]; exact hfS
    · intro i g hig
      by_cases hi : i < l.length
      · have hig' : l[i]? = some g := by rwa [List.getElem?_append_left hi] at hig
        refine step_mono ?_ (hstep i g hig')
        rintro u (hu | ⟨i', hi', e⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨i', hi', by rw [List.getElem?_append_left (by omega)]; exact e⟩
      · have hi2 : i = l.length := by
          have h1 : i < (l ++ [f]).length := (List.getElem?_eq_some_iff.mp hig).1
          simp at h1
          omega
        rw [hi2, List.getElem?_concat_length] at hig
        have hgf : f = g := Option.some.inj hig
        rw [← hgf, hi2]
        refine step_mono ?_ hf
        rintro u (hu | ⟨huS, huT⟩)
        · exact Or.inl hu
        · have hul : u ∈ l := by
            by_contra hn
            exact huT (Finset.mem_sdiff.mpr ⟨huS, fun hh => hn (List.mem_toFinset.mp hh)⟩)
          obtain ⟨i', hi', e⟩ := List.getElem_of_mem hul
          exact Or.inr ⟨i', hi', by rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi', e]⟩

def TrivD (D : ℕ) (u : Fn) : Prop :=
  (∃ c : Bool, u = fun _ => c) ∨ ∃ (t : ℕ) (s : Bool), t < D ∧ u = fun y => Bool.xor s (y t)

theorem trivD_of {u : Fn} (h : Triv u) : ∃ D, TrivD D u := by
  rcases h with ⟨c, e⟩ | ⟨t, s, e⟩
  · exact ⟨0, Or.inl ⟨c, e⟩⟩
  · exact ⟨t + 1, Or.inr ⟨t, s, by omega, e⟩⟩

theorem trivD_mono {D D' : ℕ} (h : D ≤ D') {u : Fn} (hu : TrivD D u) : TrivD D' u := by
  rcases hu with ⟨c, e⟩ | ⟨t, s, ht, e⟩
  · exact Or.inl ⟨c, e⟩
  · exact Or.inr ⟨t, s, by omega, e⟩

theorem bound_D (d0 : ℕ) (l : List Fn)
    (hstep : ∀ (i : ℕ) (f : Fn), l[i]? = some f → Step (fun u => Triv u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) f) :
    ∀ k : ℕ, ∃ D, d0 ≤ D ∧ ∀ i : ℕ, i < k → ∀ f : Fn, l[i]? = some f →
      Step (fun u => TrivD D u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) f := by
  intro k
  induction k with
  | zero => exact ⟨d0, Nat.le_refl _, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨D, hD, hprev⟩ := ih
    cases hk : l[k]? with
    | none =>
      refine ⟨D, hD, ?_⟩
      intro i hi f hf
      by_cases hik : i < k
      · exact hprev i hik f hf
      · have : i = k := by omega
        rw [this, hk] at hf
        cases hf
    | some f0 =>
      obtain ⟨u, v, hu, hv, rest⟩ := hstep k f0 hk
      have hu' : ∃ Du, TrivD Du u ∨ ∃ i' : ℕ, i' < k ∧ l[i']? = some u := by
        rcases hu with ht | he
        · obtain ⟨Du, h⟩ := trivD_of ht
          exact ⟨Du, Or.inl h⟩
        · exact ⟨0, Or.inr he⟩
      have hv' : ∃ Dv, TrivD Dv v ∨ ∃ i' : ℕ, i' < k ∧ l[i']? = some v := by
        rcases hv with ht | he
        · obtain ⟨Dv, h⟩ := trivD_of ht
          exact ⟨Dv, Or.inl h⟩
        · exact ⟨0, Or.inr he⟩
      obtain ⟨Du, hDu⟩ := hu'
      obtain ⟨Dv, hDv⟩ := hv'
      refine ⟨D + Du + Dv, by omega, ?_⟩
      intro i hi f hf
      by_cases hik : i < k
      · refine step_mono ?_ (hprev i hik f hf)
        rintro w (hw | hw)
        · exact Or.inl (trivD_mono (by omega) hw)
        · exact Or.inr hw
      · have hik' : i = k := by omega
        rw [hik', hk] at hf
        have hff : f0 = f := Option.some.inj hf
        rw [← hff, hik']
        refine ⟨u, v, ?_, ?_, rest⟩
        · rcases hDu with h | h
          · exact Or.inl (trivD_mono (by omega) h)
          · exact Or.inr h
        · rcases hDv with h | h
          · exact Or.inl (trivD_mono (by omega) h)
          · exact Or.inr h

def Vw (D : ℕ) (l : List Fn) (a : ℕ) : Fn :=
  fun y => if a < D then y a else if a = D then true else if a = D + 1 then false
    else (l.getD ((a - D - 2) / 7) (fun _ => false)) y

def okW (D i a : ℕ) : Prop := a < D + 2 ∨ ∃ i', i' < i ∧ a = D + 2 + 7 * i' + 6

theorem operand_wire (D : ℕ) (l : List Fn) (i : ℕ) (u : Fn)
    (h : TrivD D u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) :
    ∃ (a : ℕ) (s : Bool), okW D i a ∧ u = fun y => Bool.xor s (Vw D l a y) := by
  rcases h with (⟨c, e⟩ | ⟨t, s, ht, e⟩) | ⟨i', hi', e⟩
  · refine ⟨D, !c, Or.inl (by omega), ?_⟩
    rw [e]
    funext y
    simp [Vw]
  · refine ⟨t, s, Or.inl (by omega), ?_⟩
    rw [e]
    funext y
    simp [Vw, ht]
  · refine ⟨D + 2 + 7 * i' + 6, false, Or.inr ⟨i', hi', rfl⟩, ?_⟩
    funext y
    have h1 : ¬ (D + 2 + 7 * i' + 6 < D) := by omega
    have h2 : ¬ (D + 2 + 7 * i' + 6 = D) := by omega
    have h3 : ¬ (D + 2 + 7 * i' + 6 = D + 1) := by omega
    have h4 : (D + 2 + 7 * i' + 6 - D - 2) / 7 = i' := by omega
    simp only [Vw, h1, h2, h3, h4, ↓reduceIte, List.getD_eq_getElem?_getD, e, Option.getD_some, Bool.false_xor]

theorem bxa : ∀ a b c : Bool, Bool.xor a (Bool.xor b c) = Bool.xor (Bool.xor a b) c := by decide

theorem normal_form (D : ℕ) (l : List Fn) (i : ℕ) (f : Fn)
    (h : Step (fun u => TrivD D u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) f) :
    ∃ (a b : ℕ) (sa sb s : Bool), okW D i a ∧ okW D i b ∧
      f = fun y => Bool.xor s (Bool.xor sa (Vw D l a y) && Bool.xor sb (Vw D l b y)) := by
  obtain ⟨u, v, hu, hv, s, su, sv, e⟩ := h
  obtain ⟨a, s1, ha, eu⟩ := operand_wire D l i u hu
  obtain ⟨b, s2, hb, ev⟩ := operand_wire D l i v hv
  refine ⟨a, b, Bool.xor su s1, Bool.xor sv s2, s, ha, hb, ?_⟩
  rw [e, eu, ev]
  funext y
  simp only [bxa]

def bGate (D : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) (i r : ℕ) : Gate :=
  if r = 0 then ⟨GateOp.not, [A i]⟩
  else if r = 1 then ⟨GateOp.not, [D + (2 + 7 * i + 0)]⟩
  else if r = 2 then ⟨GateOp.not, [B i]⟩
  else if r = 3 then ⟨GateOp.not, [D + (2 + 7 * i + 2)]⟩
  else if r = 4 then ⟨GateOp.and, [if sa i = true then D + (2 + 7 * i + 0) else D + (2 + 7 * i + 1),
    if sb i = true then D + (2 + 7 * i + 2) else D + (2 + 7 * i + 3)]⟩
  else if r = 5 then ⟨GateOp.not, [D + (2 + 7 * i + 4)]⟩
  else ⟨GateOp.not, [if s i = true then D + (2 + 7 * i + 4) else D + (2 + 7 * i + 5)]⟩

def bCirc (D m : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) : Circuit :=
  ⟨List.ofFn (fun p : Fin (2 + 7 * m) => if p.val = 0 then ⟨GateOp.not, []⟩
    else if p.val = 1 then ⟨GateOp.not, [D + 0]⟩
    else bGate D A B sa sb s ((p.val - 2) / 7) ((p.val - 2) % 7)), 0⟩

theorem bcirc_fan (D m : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) : FanInTwo (bCirc D m A B sa sb s) := by
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold bGate
  split_ifs <;> simp

theorem bcirc_gate (D m : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) (i r : ℕ) (hi : i < m) (hr : r < 7) :
    (bCirc D m A B sa sb s).gates[2 + 7 * i + r]? = some (bGate D A B sa sb s i r) := by
  have h1 : 2 + 7 * i + r < 2 + 7 * m := by omega
  have e2 : ¬ (2 + 7 * i + r = 1) := by omega
  have e3 : (2 + 7 * i + r - 2) / 7 = i := by omega
  have e4 : (2 + 7 * i + r - 2) % 7 = r := by omega
  simp [bCirc, h1, e2, e3, e4]

theorem gv_not1 (C : Circuit) (D p a : ℕ) (y : ℕ → Bool) (hp : C.gates[p]? = some ⟨GateOp.not, [a]⟩)
    (ha : a < D + p) : W C D (D + p) y = !(W C D a y) := by
  show (C.wires (List.ofFn (fun i : Fin D => y i))).getD (D + p) false = _
  rw [gate_value C (fun i : Fin D => y i) p _ hp]
  simp [GateOp.eval, ha, W]

theorem gv_not0 (C : Circuit) (D p : ℕ) (y : ℕ → Bool) (hp : C.gates[p]? = some ⟨GateOp.not, []⟩) :
    W C D (D + p) y = true := by
  show (C.wires (List.ofFn (fun i : Fin D => y i))).getD (D + p) false = _
  rw [gate_value C (fun i : Fin D => y i) p _ hp]
  simp [GateOp.eval]

theorem gv_and (C : Circuit) (D p a b : ℕ) (y : ℕ → Bool) (hp : C.gates[p]? = some ⟨GateOp.and, [a, b]⟩)
    (ha : a < D + p) (hb : b < D + p) : W C D (D + p) y = (W C D a y && W C D b y) := by
  show (C.wires (List.ofFn (fun i : Fin D => y i))).getD (D + p) false = _
  rw [gate_value C (fun i : Fin D => y i) p _ hp]
  simp [GateOp.eval, ha, hb, W]

theorem bfin : ∀ s sa sb x z : Bool,
    (!(if s = true then (if sa = true then !x else !(!x)) && (if sb = true then !z else !(!z))
      else !((if sa = true then !x else !(!x)) && (if sb = true then !z else !(!z))))) =
    Bool.xor s (Bool.xor sa x && Bool.xor sb z) := by decide

theorem bcirc_val (D : ℕ) (l : List Fn) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool)
    (hA : ∀ i, i < l.length → okW D i (A i)) (hB : ∀ i, i < l.length → okW D i (B i))
    (hf : ∀ i, i < l.length → ∀ y, (l.getD i (fun _ => false)) y =
      Bool.xor (s i) (Bool.xor (sa i) (Vw D l (A i) y) && Bool.xor (sb i) (Vw D l (B i) y))) :
    ∀ i, i < l.length → ∀ y, W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 6)) y =
      (l.getD i (fun _ => false)) y := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi y
    have g0 : (bCirc D l.length A B sa sb s).gates[0]? = some ⟨GateOp.not, []⟩ := by
      simp [bCirc]
    have g1 : (bCirc D l.length A B sa sb s).gates[1]? = some ⟨GateOp.not, [D + 0]⟩ := by
      have : 1 < 2 + 7 * l.length := by omega
      simp [bCirc, this]
    have wT : W (bCirc D l.length A B sa sb s) D (D + 0) y = true := gv_not0 _ D 0 y g0
    have wF : W (bCirc D l.length A B sa sb s) D (D + 1) y = false := by
      rw [gv_not1 _ D 1 (D + 0) y g1 (by omega), wT]; rfl
    have wv : ∀ a, okW D i a → W (bCirc D l.length A B sa sb s) D a y = Vw D l a y := by
      rintro a (ha | ⟨i', hi', rfl⟩)
      · by_cases h1 : a < D
        · rw [W_input _ D a h1]
          simp [Vw, h1]
        · by_cases h2 : a = D
          · rw [h2]
            simpa [Vw] using wT
          · have h3 : a = D + 1 := by omega
            rw [h3]
            simpa [Vw] using wF
      · have e := ih i' hi' (by omega) y
        have e' : D + 2 + 7 * i' + 6 = D + (2 + 7 * i' + 6) := by omega
        rw [e', e]
        have h1 : ¬ (D + (2 + 7 * i' + 6) < D) := by omega
        have h2 : ¬ (D + (2 + 7 * i' + 6) = D) := by omega
        have h3 : ¬ (D + (2 + 7 * i' + 6) = D + 1) := by omega
        have h4 : (D + (2 + 7 * i' + 6) - D - 2) / 7 = i' := by omega
        simp only [Vw, h1, h2, h3, h4, ↓reduceIte]
    have hAi : A i < D + (2 + 7 * i + 0) := by
      rcases hA i hi with h | ⟨i', hi', e⟩ <;> omega
    have hBi : B i < D + (2 + 7 * i + 2) := by
      rcases hB i hi with h | ⟨i', hi', e⟩ <;> omega
    have w0 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 0)) y = !(Vw D l (A i) y) := by
      rw [gv_not1 _ D (2 + 7 * i + 0) (A i) y (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 0 hi (by omega)) hAi,
        wv _ (hA i hi)]
    have w1 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 1)) y = !(!(Vw D l (A i) y)) := by
      rw [gv_not1 _ D (2 + 7 * i + 1) (D + (2 + 7 * i + 0)) y
        (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 1 hi (by omega)) (by omega), w0]
    have w2 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 2)) y = !(Vw D l (B i) y) := by
      rw [gv_not1 _ D (2 + 7 * i + 2) (B i) y (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 2 hi (by omega)) hBi,
        wv _ (hB i hi)]
    have w3 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 3)) y = !(!(Vw D l (B i) y)) := by
      rw [gv_not1 _ D (2 + 7 * i + 3) (D + (2 + 7 * i + 2)) y
        (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 3 hi (by omega)) (by omega), w2]
    have w4 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 4)) y =
        ((if sa i = true then !(Vw D l (A i) y) else !(!(Vw D l (A i) y))) &&
         (if sb i = true then !(Vw D l (B i) y) else !(!(Vw D l (B i) y)))) := by
      rw [gv_and _ D (2 + 7 * i + 4) _ _ y
        (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 4 hi (by omega))
        (by split_ifs <;> omega) (by split_ifs <;> omega)]
      congr 1
      · split_ifs
        · exact w0
        · exact w1
      · split_ifs
        · exact w2
        · exact w3
    have w5 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 5)) y =
        !((if sa i = true then !(Vw D l (A i) y) else !(!(Vw D l (A i) y))) &&
         (if sb i = true then !(Vw D l (B i) y) else !(!(Vw D l (B i) y)))) := by
      rw [gv_not1 _ D (2 + 7 * i + 5) (D + (2 + 7 * i + 4)) y
        (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 5 hi (by omega)) (by omega), w4]
    rw [gv_not1 _ D (2 + 7 * i + 6) _ y
      (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 6 hi (by omega))
      (by split_ifs <;> omega), hf i hi y, ← bfin]
    congr 1
    by_cases hs : s i = true
    · simp only [hs, ↓reduceIte]
      exact w4
    · simp only [hs]
      exact w5

theorem bcirc_not (D m : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) :
    (bCirc D m A B sa sb s).size ≤ PEqualNP.NotBracket.notCount (bCirc D m A B sa sb s) + m := by
  have h1 := not_len (bCirc D m A B sa sb s)
  have h2 : ((bCirc D m A B sa sb s).gates.zipIdx.filter (fun x => !isNot x.1)).length ≤ m := by
    have hnd : (((bCirc D m A B sa sb s).gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd).Nodup := by
      have h0 : ((bCirc D m A B sa sb s).gates.zipIdx.map Prod.snd).Nodup := by
        rw [List.zipIdx_map_snd]
        exact List.nodup_range' _
      exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h0
    have hsub : (((bCirc D m A B sa sb s).gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd).toFinset ⊆
        (Finset.range m).image (fun i => 2 + 7 * i + 4) := by
      intro t ht
      obtain ⟨⟨g, t'⟩, hgt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      obtain ⟨hmem, hnn⟩ := List.mem_filter.mp hgt
      have hget : (bCirc D m A B sa sb s).gates[t']? = some g := List.mem_zipIdx_iff_getElem?.mp hmem
      have hlt : t' < 2 + 7 * m := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        simpa [bCirc] using this
      have hg : isNot g = false := by simpa using hnn
      by_cases t0 : t' = 0
      · rw [t0] at hget
        have : g = ⟨GateOp.not, []⟩ := by
          have h := hget
          simp [bCirc] at h
          exact h.symm
        rw [this] at hg
        simp [isNot] at hg
      by_cases t1 : t' = 1
      · rw [t1] at hget
        have : g = ⟨GateOp.not, [D + 0]⟩ := by
          have h := hget
          have h1 : 1 < 2 + 7 * m := by omega
          simp [bCirc, h1] at h
          exact h.symm
        rw [this] at hg
        simp [isNot] at hg
      have hr : (t' - 2) % 7 < 7 := Nat.mod_lt _ (by decide)
      have hi : (t' - 2) / 7 < m := by omega
      have hform : t' = 2 + 7 * ((t' - 2) / 7) + (t' - 2) % 7 := by omega
      have hgate := bcirc_gate D m A B sa sb s ((t' - 2) / 7) ((t' - 2) % 7) hi hr
      rw [← hform, hget] at hgate
      have hgg : g = bGate D A B sa sb s ((t' - 2) / 7) ((t' - 2) % 7) := Option.some.inj hgate
      have h4 : (t' - 2) % 7 = 4 := by
        by_contra hne
        rw [hgg] at hg
        unfold bGate at hg
        split_ifs at hg <;> simp [isNot] at hg
      exact Finset.mem_image.mpr ⟨(t' - 2) / 7, Finset.mem_range.mpr hi, by omega⟩
    have c1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at c1
    have c2 : ((Finset.range m).image (fun i => 2 + 7 * i + 4)).card ≤ (Finset.range m).card :=
      Finset.card_image_le
    rw [Finset.card_range] at c2
    omega
  show (bCirc D m A B sa sb s).gates.length ≤ _
  omega

theorem realize (d0 : ℕ) (S : Finset Fn) (hS : SC S) :
    ∃ (D : ℕ) (C : Circuit), d0 ≤ D ∧ FanInTwo C ∧ C.size ≤ PEqualNP.NotBracket.notCount C + S.card ∧
      ∀ f ∈ S, ∃ a, W C D a = f := by
  obtain ⟨l, hl, hnd, hsub, hstep⟩ := sc_enum S hS S.card (Nat.le_refl _)
  have hall : ∀ f ∈ S, f ∈ l := by
    have hsub' : l.toFinset ⊆ S := fun f hf => hsub f (List.mem_toFinset.mp hf)
    have hc : S.card ≤ l.toFinset.card := by rw [List.toFinset_card_of_nodup hnd, hl]
    have e := Finset.eq_of_subset_of_card_le hsub' hc
    intro f hf
    rw [← e] at hf
    exact List.mem_toFinset.mp hf
  obtain ⟨D, hD, hstepD⟩ := bound_D d0 l hstep l.length
  have H : ∀ i : ℕ, ∃ (a b : ℕ) (sa sb s : Bool), ∀ f : Fn, l[i]? = some f → (okW D i a ∧ okW D i b ∧
      f = fun y => Bool.xor s (Bool.xor sa (Vw D l a y) && Bool.xor sb (Vw D l b y))) := by
    intro i
    cases h : l[i]? with
    | none => exact ⟨0, 0, false, false, false, fun f hf => by cases hf⟩
    | some f0 =>
      have hi : i < l.length := (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨a, b, sa, sb, s, h1, h2, h3⟩ := normal_form D l i f0 (hstepD i hi f0 h)
      exact ⟨a, b, sa, sb, s, fun f hf => by cases hf; exact ⟨h1, h2, h3⟩⟩
  choose A B sa sb s hdata using H
  have hgetD : ∀ i (hi : i < l.length), l.getD i (fun _ => false) = l[i] := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine ⟨D, bCirc D l.length A B sa sb s, hD, bcirc_fan _ _ _ _ _ _ _, ?_, ?_⟩
  · rw [← hl]
    exact bcirc_not _ _ _ _ _ _ _
  · intro f hf
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hall f hf)
    refine ⟨D + (2 + 7 * i + 6), ?_⟩
    funext y
    rw [bcirc_val D l A B sa sb s
      (fun i hi => (hdata i l[i] (List.getElem?_eq_getElem hi)).1)
      (fun i hi => (hdata i l[i] (List.getElem?_eq_getElem hi)).2.1)
      (fun i hi y => by
        rw [hgetD i hi]
        exact congrFun (hdata i l[i] (List.getElem?_eq_getElem hi)).2.2 y) i hi y, hgetD i hi, e]

theorem pseudo_lower (p n r q d : ℕ) (pos : Fin p → Fin n → Fin d)
    (u1 v1 : Fin r → Fin p) (u2 v2 : Fin q → Fin p) (C : Circuit) (o1 : Fin r → ℕ) (o2 : Fin q → ℕ)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (loop1 : ∀ j, u1 j ≠ v1 j)
    (order : ∀ j k : Fin r, j < k → u1 j ≠ u1 k ∧ u1 j ≠ v1 k)
    (cross : ∀ (j : Fin r) (k : Fin q), u1 j ≠ u2 k ∧ u1 j ≠ v2 k)
    (loop2 : ∀ k, u2 k ≠ v2 k)
    (par2 : ∀ j k, j ≠ k → ¬ (u2 j = u2 k ∧ v2 j = v2 k) ∧ ¬ (u2 j = v2 k ∧ v2 j = u2 k))
    (fan : FanInTwo C)
    (spec1 : ∀ x : Fin d → Bool, ∀ j : Fin r, (C.wires (List.ofFn x)).getD (o1 j) false =
      (List.finRange n).any (fun i => x (pos (u1 j) i) && x (pos (v1 j) i)))
    (spec2 : ∀ x : Fin d → Bool, ∀ k : Fin q, (C.wires (List.ofFn x)).getD (o2 k) false =
      (List.finRange n).any (fun i => x (pos (u2 k) i) && x (pos (v2 k) i))) :
    r * (2 * n - 1) + n * (∑ w : Fin p, min 2 (deg u2 v2 w)) + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  have hN : PEqualNP.NotBracket.notCount C ≤ C.size := by
    have := not_len C
    show _ ≤ C.gates.length
    omega
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
    omega
  · have hS0 := gset_sc C d fan
    have hcard0 := gset_card C d
    have e1 : ∀ j : Fin r, cf pos (u1 j) (v1 j) = W C d (o1 j) := by
      intro j
      funext y
      exact (spec1 (fun i : Fin d => y i) j).symm
    have e2 : ∀ k : Fin q, cf pos (u2 k) (v2 k) = W C d (o2 k) := by
      intro k
      funext y
      exact (spec2 (fun i : Fin d => y i) k).symm
    obtain ⟨S, hS, hc, -, hp⟩ := peel_all pos hpos u1 v1 loop1 order _ hS0
      (fun j => by rw [e1 j]; exact wire_mem C d (o1 j)) r (Nat.le_refl _)
    have hk : ∀ k : Fin q, cf pos (u2 k) (v2 k) ∈ S := by
      intro k
      have h := hp (cf pos (u2 k) (v2 k))
        (fun j t ht => cf_ind pos hpos (u1 j) (u2 k) (v2 k) (cross j k).1 (cross j k).2 t ht)
        (by rw [e2 k]; exact wire_mem C d (o2 k))
      rcases h with h | h
      · rwa [N_of_norm (cf_z0 pos (u2 k) (v2 k))] at h
      · exact absurd h (cf_nontriv pos hpos _ _ hn (loop2 k))
    obtain ⟨D, C', hdD, fan', hsz, hw⟩ := realize d S hS
    choose a ha using (fun k : Fin q => hw _ (hk k))
    have hpos' : ∀ (w w' : Fin p) (i i' : Fin n),
        Fin.castLE hdD (pos w i) = Fin.castLE hdD (pos w' i') → w = w' ∧ i = i' := by
      intro w w' i i' e
      apply hpos
      apply Fin.ext
      have := congrArg Fin.val e
      simpa using this
    have gl := graph_lower p n q D (fun w i => Fin.castLE hdD (pos w i)) u2 v2 C' a hpos' loop2 par2 fan' (by
      intro x k
      let y : ℕ → Bool := fun t => if h : t < D then x ⟨t, h⟩ else false
      have hx : x = fun i : Fin D => y i := by
        funext i
        simp [y]
      rw [hx]
      exact congrFun (ha k) y)
    omega

theorem pseudo_exact (p n r q : ℕ) (u2 v2 : Fin q → Fin p) (loop2 : ∀ k, u2 k ≠ v2 k)
    (hdeg : ∀ w : Fin p, deg u2 v2 w ≤ 2) (sz N : ℕ) (hN : N ≤ sz)
    (h : r * (2 * n - 1) + n * (∑ w : Fin p, min 2 (deg u2 v2 w)) + N ≤ sz + q) :
    (r + q) * (2 * n - 1) + N ≤ sz := by
  have h1 := exact_of_deg p n q u2 v2 loop2 hdeg sz (r * (2 * n - 1) + N)
    (by intro h0; subst h0; simpa using hN) (by omega)
  have h2 := Nat.add_mul r q (2 * n - 1)
  omega

theorem pseudo_upper (p n r q d : ℕ) (pos : Fin p → Fin n → Fin d)
    (u1 v1 : Fin r → Fin p) (u2 v2 : Fin q → Fin p) (hn : 0 < n) :
    ∃ (C : Circuit) (o1 : Fin r → ℕ) (o2 : Fin q → ℕ), FanInTwo C ∧ PEqualNP.NotBracket.notCount C = 0 ∧
      C.size = (r + q) * (2 * n - 1) ∧
      (∀ x : Fin d → Bool, ∀ j : Fin r, (C.wires (List.ofFn x)).getD (o1 j) false =
        (List.finRange n).any (fun i => x (pos (u1 j) i) && x (pos (v1 j) i))) ∧
      (∀ x : Fin d → Bool, ∀ k : Fin q, (C.wires (List.ofFn x)).getD (o2 k) false =
        (List.finRange n).any (fun i => x (pos (u2 k) i) && x (pos (v2 k) i))) := by
  obtain ⟨C, o, fan, hnot, hsz, spec⟩ := graph_upper p n (r + q) d pos (Fin.append u1 u2) (Fin.append v1 v2) hn
  refine ⟨C, fun j => o (Fin.castAdd q j), fun k => o (Fin.natAdd r k), fan, hnot, hsz, ?_, ?_⟩
  · intro x j
    have := spec x (Fin.castAdd q j)
    simpa only [Fin.append_left] using this
  · intro x k
    have := spec x (Fin.natAdd r k)
    simpa only [Fin.append_right] using this

end Sem

end PEqualNP.Outside.L_meta_135972_aux

theorem PEqualNP.Outside.L_meta_135972 :
∀ (p n r q d : Nat) (pos : Fin p → Fin n → Fin d)
  (u₁ v₁ : Fin r → Fin p) (u₂ v₂ : Fin q → Fin p),
  (∀ u v i j, pos u i = pos v j → u = v ∧ i = j) →
  (∀ j, u₁ j ≠ v₁ j) →
  (∀ j k, j < k → u₁ j ≠ u₁ k ∧ u₁ j ≠ v₁ k) →
  (∀ j k, u₁ j ≠ u₂ k ∧ u₁ j ≠ v₂ k) →
  (∀ k, u₂ k ≠ v₂ k) →
  (∀ j k, j ≠ k → ¬((u₂ j = u₂ k ∧ v₂ j = v₂ k) ∨ (u₂ j = v₂ k ∧ v₂ j = u₂ k))) →
  let deg := fun w : Fin p =>
    (Finset.univ.filter (fun t : Fin q => u₂ t = w ∨ v₂ t = w)).card
  let computes := fun (C : PEqualNP.CircuitLowerBounds.Circuit)
      (o₁ : Fin r → Nat) (o₂ : Fin q → Nat) =>
    ∀ x : Fin d → Bool,
      let out := fun u v : Fin p =>
        (List.finRange n).any (fun i => x (pos u i) && x (pos v i))
      (∀ j, (C.wires (List.ofFn x)).getD (o₁ j) false = out (u₁ j) (v₁ j)) ∧
      (∀ k, (C.wires (List.ofFn x)).getD (o₂ k) false = out (u₂ k) (v₂ k))
  (∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o₁ : Fin r → Nat) (o₂ : Fin q → Nat),
    PEqualNP.MetaComplexity.FanInTwo C → computes C o₁ o₂ →
    (r*(2*n-1) + n*(Finset.univ.sum (fun w : Fin p => min 2 (deg w))) +
       PEqualNP.NotBracket.notCount C ≤ C.size + q) ∧
    ((∀ w, deg w ≤ 2) → (r+q)*(2*n-1) + PEqualNP.NotBracket.notCount C ≤ C.size)) ∧
  (0 < n → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o₁ : Fin r → Nat) (o₂ : Fin q → Nat),
    PEqualNP.MetaComplexity.FanInTwo C ∧ computes C o₁ o₂ ∧ PEqualNP.NotBracket.notCount C = 0 ∧
    C.size = (r+q)*(2*n-1)) := by
  intro p n r q d pos u1 v1 u2 v2 hpos loop1 order cross loop2 par2 deg computes
  have par3 : ∀ j k : Fin q, j ≠ k → ¬ (u2 j = u2 k ∧ v2 j = v2 k) ∧ ¬ (u2 j = v2 k ∧ v2 j = u2 k) :=
    fun j k hne => ⟨fun h => par2 j k hne (Or.inl h), fun h => par2 j k hne (Or.inr h)⟩
  refine ⟨fun C o1 o2 fan spec => ?_, fun hn => ?_⟩
  · have h := PEqualNP.Outside.L_meta_135972_aux.pseudo_lower p n r q d pos u1 v1 u2 v2 C o1 o2 hpos loop1 order
      cross loop2 par3 fan (fun x j => (spec x).1 j) (fun x k => (spec x).2 k)
    have hN : PEqualNP.NotBracket.notCount C ≤ C.size := by
      have := PEqualNP.Outside.L_meta_135972_aux.not_len C
      show _ ≤ C.gates.length
      omega
    exact ⟨h, fun hdeg => PEqualNP.Outside.L_meta_135972_aux.pseudo_exact p n r q u2 v2 loop2 hdeg _ _ hN h⟩
  · obtain ⟨C, o1, o2, fan, nc, sz, s1, s2⟩ := PEqualNP.Outside.L_meta_135972_aux.pseudo_upper p n r q d pos u1 v1 u2 v2 hn
    exact ⟨C, o1, o2, fan, fun x => ⟨fun j => s1 x j, fun k => s2 x k⟩, nc, sz⟩
