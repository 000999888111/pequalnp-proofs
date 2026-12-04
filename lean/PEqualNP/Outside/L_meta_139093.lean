import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139093_aux.threevec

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
      ∃ a b c : Fin 4, (fun d : Fin q => val (rows a) (outputWire d)) ≠ (fun d : Fin q => val (rows b) (outputWire d)) ∧
        (fun d : Fin q => val (rows a) (outputWire d)) ≠ (fun d : Fin q => val (rows c) (outputWire d)) ∧
        (fun d : Fin q => val (rows b) (outputWire d)) ≠ (fun d : Fin q => val (rows c) (outputWire d))) :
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
  obtain ⟨rows, unchanged, p1, p2, p3, d12, d13, d23⟩ := separation i hi j hj hij
  have cutSame : ∀ a b : Fin 4, val (rows a) (label i) = val (rows b) (label i) →
      (fun d : Fin q => val (rows a) (outputWire d)) = (fun d : Fin q => val (rows b) (outputWire d)) := by
    intro a b sameCut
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
  have three : ∀ u v w : Bool, u ≠ v → u ≠ w → v ≠ w → False := by decide
  exact three (val (rows p1) (label i)) (val (rows p2) (label i)) (val (rows p3) (label i))
    (fun e => d12 (cutSame p1 p2 e)) (fun e => d13 (cutSame p1 p3 e)) (fun e => d23 (cutSame p2 p3 e))

def pairInput {arity : ℕ} (i j : Fin arity) (row : Fin arity → Bool) (bits : Fin 4) : Fin arity → Bool :=
  Function.update (Function.update row i (bits.val.testBit 0)) j (bits.val.testBit 1)

theorem pairInput_other {arity : ℕ} (i j k : Fin arity) (row : Fin arity → Bool) (bits : Fin 4)
    (hi : k ≠ i) (hj : k ≠ j) :
    pairInput i j row bits k = row k := by
  rw [pairInput, Function.update_of_ne hj, Function.update_of_ne hi]

theorem floor3 (d q : ℕ) (f : (Fin d → Bool) → Fin q → Bool) (C : Circuit) (o : Fin q → ℕ)
    (legal : FanInTwo C)
    (out : ∀ x j, (C.wires (List.ofFn x)).getD (o j) false = f x j)
    (A T : Finset (Fin d))
    (affectsOne : ∀ i ∈ A, ∃ j x, f (Function.update x i false) j ≠ f (Function.update x i true) j)
    (affectsTwo : ∀ i ∈ T, ∃ j k : Fin q, j ≠ k ∧
      (∃ x, f (Function.update x i false) j ≠ f (Function.update x i true) j) ∧
      (∃ x, f (Function.update x i false) k ≠ f (Function.update x i true) k))
    (pairSeparates : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ (row : Fin d → Bool) (a b c : Fin 4),
      f (pairInput i j row a) ≠ f (pairInput i j row b) ∧ f (pairInput i j row a) ≠ f (pairInput i j row c) ∧
      f (pairInput i j row b) ≠ f (pairInput i j row c)) :
    A.card + T.card + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  classical
  have correct (x : Fin d → Bool) (j : Fin q) :
      value C o x (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C j) = f x j := by
    rw [out_value]
    exact out x j
  have reachesRaw (i : Fin d) (j : Fin q) (row : Fin d → Bool)
      (different : f (Function.update row i false) j ≠ f (Function.update row i true) j) :
      ReflTransGen (raw C o) (inp d q C i) (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C j) := by
    let x := Function.update row i false
    let y := Function.update row i true
    have diff : value C o x (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C j) ≠
        value C o y (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C j) := by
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
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C j) ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C k) := by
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
      val x (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C j) = f x j := by
    have hal : (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C j).val < d ∨
        alive C o (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C j) := Or.inr (out_always_alive C o j)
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
      ∃ a b c : Fin 4, (fun e : Fin q => val (rows a) (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C e)) ≠ (fun e : Fin q => val (rows b) (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C e)) ∧
        (fun e : Fin q => val (rows a) (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C e)) ≠ (fun e : Fin q => val (rows c) (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C e)) ∧
        (fun e : Fin q => val (rows b) (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C e)) ≠ (fun e : Fin q => val (rows c) (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C e)) := by
    obtain ⟨row, a, b, c, hab, hac, hbc⟩ := pairSeparates i hi j hj hne
    refine ⟨pairInput i j row, ?_, a, b, c, ?_, ?_, ?_⟩
    · intro a b k hi hj
      rw [pairInput_other i j k row a hi hj, pairInput_other i j k row b hi hj]
    · intro same
      apply hab
      funext e
      simpa only [output] using congrFun same e
    · intro same
      apply hac
      funext e
      simpa only [output] using congrFun same e
    · intro same
      apply hbc
      funext e
      simpa only [output] using congrFun same e
  obtain ⟨label, injective, branches⟩ :=
    branch_labels (liveRead C o) (fun h => live_before h) (inp d q C)
      (PEqualNP.Outside.L_meta_139093_aux.threevec.out d q C)
      (out_inj d q C) (fun j b => from_out_impossible j b) T reach val input localStep separated
  have h := enoughSlots C o legal A T inputAlive label injective (by
    intro i hi
    obtain ⟨a, b, ra, rb, ne⟩ := branches i hi
    exact ⟨a, b, ne, ra, rb⟩)
  exact h

theorem bits_pick : ∀ a b : Bool, ∃ c : Fin 4, c.val.testBit 0 = a ∧ c.val.testBit 1 = b := by
  decide

end PEqualNP.Outside.L_meta_139093_aux.threevec


namespace PEqualNP.Outside.L_meta_139093_aux

theorem threevec : ∀ (d q : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → ℕ) (A T : Finset (Fin d)), PEqualNP.MetaComplexity.FanInTwo C → (∀ i ∈ A, ∃ (j : Fin q) (x : Fin d → Bool), (C.wires (List.ofFn (Function.update x i false))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update x i true))).getD (o j) false) → (∀ i ∈ T, ∃ j k : Fin q, j ≠ k ∧ (∃ x : Fin d → Bool, (C.wires (List.ofFn (Function.update x i false))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update x i true))).getD (o j) false) ∧ (∃ x : Fin d → Bool, (C.wires (List.ofFn (Function.update x i false))).getD (o k) false ≠ (C.wires (List.ofFn (Function.update x i true))).getD (o k) false)) → (∀ i ∈ T, ∀ i' ∈ T, i ≠ i' → ∃ (x : Fin d → Bool) (a1 b1 a2 b2 a3 b3 : Bool), (∃ j : Fin q, (C.wires (List.ofFn (Function.update (Function.update x i a1) i' b1))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update (Function.update x i a2) i' b2))).getD (o j) false) ∧ (∃ j : Fin q, (C.wires (List.ofFn (Function.update (Function.update x i a1) i' b1))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update (Function.update x i a3) i' b3))).getD (o j) false) ∧ (∃ j : Fin q, (C.wires (List.ofFn (Function.update (Function.update x i a2) i' b2))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update (Function.update x i a3) i' b3))).getD (o j) false)) → A.card + T.card + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  intro d q C o A T fan h1 h2 h3
  refine PEqualNP.Outside.L_meta_139093_aux.threevec.floor3 d q (fun x j => (C.wires (List.ofFn x)).getD (o j) false) C o fan
    (fun _ _ => rfl) A T h1 h2 ?_
  intro i hi i' hi' hne
  obtain ⟨x, a1, b1, a2, b2, a3, b3, ⟨j12, h12⟩, ⟨j13, h13⟩, ⟨j23, h23⟩⟩ := h3 i hi i' hi' hne
  obtain ⟨c1, e1, f1⟩ := PEqualNP.Outside.L_meta_139093_aux.threevec.bits_pick a1 b1
  obtain ⟨c2, e2, f2⟩ := PEqualNP.Outside.L_meta_139093_aux.threevec.bits_pick a2 b2
  obtain ⟨c3, e3, f3⟩ := PEqualNP.Outside.L_meta_139093_aux.threevec.bits_pick a3 b3
  refine ⟨x, c1, c2, c3, ?_, ?_, ?_⟩
  · intro same
    apply h12
    have := congrFun same j12
    simpa only [PEqualNP.Outside.L_meta_139093_aux.threevec.pairInput, e1, f1, e2, f2] using this
  · intro same
    apply h13
    have := congrFun same j13
    simpa only [PEqualNP.Outside.L_meta_139093_aux.threevec.pairInput, e1, f1, e3, f3] using this
  · intro same
    apply h23
    have := congrFun same j23
    simpa only [PEqualNP.Outside.L_meta_139093_aux.threevec.pairInput, e2, f2, e3, f3] using this

end PEqualNP.Outside.L_meta_139093_aux

namespace PEqualNP.Outside.L_meta_139093_aux.sums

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
      value C o x (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C j) = f x j := by
    rw [out_value]
    exact out x j
  have reachesRaw (i : Fin d) (j : Fin q) (row : Fin d → Bool)
      (different : f (Function.update row i false) j ≠ f (Function.update row i true) j) :
      ReflTransGen (raw C o) (inp d q C i) (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C j) := by
    let x := Function.update row i false
    let y := Function.update row i true
    have diff : value C o x (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C j) ≠
        value C o y (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C j) := by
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
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C j) ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C k) := by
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
      val x (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C j) = f x j := by
    have hal : (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C j).val < d ∨
        alive C o (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C j) := Or.inr (out_always_alive C o j)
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
      Function.Injective (fun a => fun e : Fin q => val (rows a) (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C e)) := by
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
      (PEqualNP.Outside.L_meta_139093_aux.sums.out d q C)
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


theorem bits_ext : ∀ a b : Fin 4, a.val.testBit 0 = b.val.testBit 0 → a.val.testBit 1 = b.val.testBit 1 → a = b := by
  decide

def sdeg {n m : ℕ} (S : Fin m → Finset (Fin n)) (p : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card

theorem sum_one {n m : ℕ} (S : Fin m → Finset (Fin n)) (p : Fin n) (b : Bool) (j : Fin m) :
    decide (∃ t ∈ S j, Function.update (fun _ : Fin n => false) p b t = true) = (decide (p ∈ S j) && b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨t, ht, hx⟩
    by_cases e : t = p
    · rw [e] at ht hx
      rw [Function.update_self] at hx
      exact ⟨ht, hx⟩
    · rw [Function.update_of_ne e] at hx
      exact absurd hx (by decide)
  · rintro ⟨hp, hb⟩
    exact ⟨p, hp, by rw [Function.update_self]; exact hb⟩

theorem sum_two {n m : ℕ} (S : Fin m → Finset (Fin n)) (p p' : Fin n) (hne : p ≠ p') (bits : Fin 4) (j : Fin m)
    (hp : p ∈ S j) (hp' : p' ∉ S j) :
    decide (∃ t ∈ S j, pairInput p p' (fun _ : Fin n => false) bits t = true) = bits.val.testBit 0 := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hx⟩
    by_cases e' : t = p'
    · rw [e'] at ht
      exact absurd ht hp'
    · by_cases e : t = p
      · rw [e, pairInput, Function.update_of_ne hne, Function.update_self] at hx
        exact hx
      · rw [pairInput_other _ _ _ _ _ e e'] at hx
        exact absurd hx (by decide)
  · intro hb
    exact ⟨p, hp, by rw [pairInput, Function.update_of_ne hne, Function.update_self]; exact hb⟩

theorem sum_two' {n m : ℕ} (S : Fin m → Finset (Fin n)) (p p' : Fin n) (bits : Fin 4) (j : Fin m)
    (hp : p ∉ S j) (hp' : p' ∈ S j) :
    decide (∃ t ∈ S j, pairInput p p' (fun _ : Fin n => false) bits t = true) = bits.val.testBit 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hx⟩
    by_cases e' : t = p'
    · rw [e', pairInput, Function.update_self] at hx
      exact hx
    · by_cases e : t = p
      · rw [e] at ht
        exact absurd ht hp
      · rw [pairInput_other _ _ _ _ _ e e'] at hx
        exact absurd hx (by decide)
  · intro hb
    exact ⟨p', hp', by rw [pairInput, Function.update_self]; exact hb⟩

theorem two_sets {n m : ℕ} (S : Fin m → Finset (Fin n)) {p : Fin n} (h : 2 ≤ sdeg S p) :
    ∃ j k : Fin m, j ≠ k ∧ p ∈ S j ∧ p ∈ S k := by
  obtain ⟨j, hj, k, hk, hne⟩ := Finset.one_lt_card.mp (show 1 < _ from h)
  exact ⟨j, k, hne, (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩

theorem own_set {n m : ℕ} (S : Fin m → Finset (Fin n))
    (hpair : ∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) {p p' : Fin n} (hne : p ≠ p')
    (h : 2 ≤ sdeg S p) : ∃ j : Fin m, p ∈ S j ∧ p' ∉ S j := by
  obtain ⟨j, k, hjk, hj, hk⟩ := two_sets S h
  by_cases hp' : p' ∈ S j
  · refine ⟨k, hk, ?_⟩
    intro hp'k
    have hsub : ({p, p'} : Finset (Fin n)) ⊆ S j ∩ S k := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hj, hk⟩
      · exact Finset.mem_inter.mpr ⟨hp', hp'k⟩
    have c1 := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at c1
    have c2 := hpair j k hjk
    omega
  · exact ⟨j, hj, hp'⟩

theorem sums_lower (n m : ℕ) (S : Fin m → Finset (Fin n)) (C : Circuit) (o : Fin m → ℕ)
    (hpair : ∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) (fan : FanInTwo C)
    (spec : ∀ (i : Fin m) (x : Fin n → Bool), (C.wires (List.ofFn x)).getD (o i) false =
      decide (∃ p ∈ S i, x p = true)) :
    (∑ p : Fin n, min 2 (sdeg S p)) + PEqualNP.NotBracket.notCount C ≤ C.size + m := by
  have affect (p : Fin n) (j : Fin m) (hp : p ∈ S j) :
      ∃ x : Fin n → Bool, decide (∃ t ∈ S j, Function.update x p false t = true) ≠
        decide (∃ t ∈ S j, Function.update x p true t = true) := by
    refine ⟨fun _ => false, ?_⟩
    rw [sum_one, sum_one]
    simp [hp]
  have h := floor n m (fun x j => decide (∃ p ∈ S j, x p = true)) C o fan (fun x j => spec j x)
    (Finset.univ.filter (fun p : Fin n => 1 ≤ sdeg S p)) (Finset.univ.filter (fun p : Fin n => 2 ≤ sdeg S p))
    ?_ ?_ ?_
  · have sm : (∑ p : Fin n, min 2 (sdeg S p)) =
        (Finset.univ.filter (fun p : Fin n => 1 ≤ sdeg S p)).card +
        (Finset.univ.filter (fun p : Fin n => 2 ≤ sdeg S p)).card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> omega
    rw [sm]
    exact h
  · intro p hp
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < sdeg S p from (Finset.mem_filter.mp hp).2)
    obtain ⟨x, hx⟩ := affect p j (Finset.mem_filter.mp hj).2
    exact ⟨j, x, hx⟩
  · intro p hp
    obtain ⟨j, k, hjk, hj, hk⟩ := two_sets S (Finset.mem_filter.mp hp).2
    exact ⟨j, k, hjk, affect p j hj, affect p k hk⟩
  · intro p hp p' hp' hne
    obtain ⟨j, hj1, hj2⟩ := own_set S hpair hne (Finset.mem_filter.mp hp).2
    obtain ⟨k, hk1, hk2⟩ := own_set S hpair (Ne.symm hne) (Finset.mem_filter.mp hp').2
    refine ⟨fun _ => false, ?_⟩
    intro b1 b2 same
    have s1 := congrFun same j
    have s2 := congrFun same k
    dsimp only at s1 s2
    rw [sum_two S p p' hne b1 j hj1 hj2, sum_two S p p' hne b2 j hj1 hj2] at s1
    rw [sum_two' S p p' b1 k hk2 hk1, sum_two' S p p' b2 k hk2 hk1] at s2
    exact bits_ext b1 b2 s1 s2

theorem sdeg_sum {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    (∑ p : Fin n, sdeg S p) = ∑ i : Fin m, (S i).card := by
  unfold sdeg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  congr 1
  ext p
  simp

theorem W_app (C C' : Circuit) (ext : List Gate) (d p : ℕ) (h : C'.gates = C.gates ++ ext)
    (hp : p < d + C.gates.length) : W C' d p = W C d p := by
  funext y
  show (wiresFrom C'.gates (List.ofFn (fun i : Fin d => y i))).getD p false =
    (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false
  rw [h]
  have e : wiresFrom (C.gates ++ ext) (List.ofFn (fun i : Fin d => y i)) =
      wiresFrom ext (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))) := by
    simp [wiresFrom, List.foldl_append]
  rw [e, getD_wiresFrom _ _ _ (by rw [length_wiresFrom]; simpa using hp)]

theorem or_chain (d : ℕ) : ∀ (l : List ℕ), l ≠ [] → (∀ a ∈ l, a < d) → ∀ (C : Circuit),
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) →
    ∃ (C' : Circuit) (w : ℕ) (ext : List Gate), C'.gates = C.gates ++ ext ∧ ext.length + 1 = l.length ∧
      (∀ g ∈ C'.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧ w < d + C'.gates.length ∧
      W C' d w = fun y => l.any (fun a => y a) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _ hl C hC
    cases t with
    | nil =>
      have ha : a < d := hl a (by simp)
      refine ⟨C, a, [], by simp, rfl, hC, by omega, ?_⟩
      rw [W_input C d a ha]
      funext y
      simp
    | cons b t' =>
      have ha : a < d := hl a (by simp)
      obtain ⟨C1, w1, ext1, hg1, hlen1, hC1, hw1, hW1⟩ := ih (by simp)
        (fun x hx => hl x (List.mem_cons_of_mem _ hx)) C hC
      obtain ⟨C2, hg2⟩ : ∃ C2 : Circuit, C2.gates = C1.gates ++ [⟨GateOp.or, [a, w1]⟩] :=
        ⟨⟨C1.gates ++ [⟨GateOp.or, [a, w1]⟩], C1.output⟩, rfl⟩
      refine ⟨C2, d + C1.gates.length, ext1 ++ [⟨GateOp.or, [a, w1]⟩], ?_, ?_, ?_, ?_, ?_⟩
      · rw [hg2, hg1, List.append_assoc]
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen1 ⊢
        omega
      · intro g hg
        rw [hg2] at hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hC1 g hg
        · rw [List.mem_singleton.mp hg]
          exact ⟨rfl, by simp⟩
      · rw [hg2]
        simp
      · funext y
        have hget : C2.gates[C1.gates.length]? = some ⟨GateOp.or, [a, w1]⟩ := by
          rw [hg2]
          exact List.getElem?_concat_length
        show (C2.wires (List.ofFn (fun i : Fin d => y i))).getD (d + C1.gates.length) false = _
        rw [gate_value C2 (fun i : Fin d => y i) C1.gates.length _ hget]
        have va : (C2.wires (List.ofFn (fun i : Fin d => y i))).getD a false = y a :=
          congrFun (W_input C2 d a ha) y
        have vw : (C2.wires (List.ofFn (fun i : Fin d => y i))).getD w1 false = (b :: t').any (fun a => y a) :=
          (congrFun (W_app C1 C2 [⟨GateOp.or, [a, w1]⟩] d w1 hg2 hw1) y).trans (congrFun hW1 y)
        have a1 : a < d + C1.gates.length := by omega
        simp only [GateOp.eval, List.map_cons, List.map_nil, a1, hw1, ↓reduceIte, va, vw]
        simp

theorem multi_or (d : ℕ) : ∀ L : List (List ℕ), (∀ l ∈ L, l ≠ [] ∧ ∀ a ∈ l, a < d) →
    ∃ (C : Circuit) (o : ℕ → ℕ), (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
      C.gates.length = (L.map (fun l => l.length - 1)).sum ∧
      ∀ j, j < L.length → o j < d + C.gates.length ∧
        W C d (o j) = fun y => (L.getD j []).any (fun a => y a) := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨⟨[], 0⟩, fun _ => 0, by simp, by simp, by simp⟩
  | cons l L' ih =>
    intro hL
    obtain ⟨C, o, hC, hlen, ho⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    obtain ⟨hl1, hl2⟩ := hL l (by simp)
    obtain ⟨C', w, ext, hg, hext, hC', hw, hW⟩ := or_chain d l hl1 hl2 C hC
    have hlen' : C'.gates.length = C.gates.length + ext.length := by rw [hg, List.length_append]
    refine ⟨C', fun j => if j = 0 then w else o (j - 1), hC', ?_, ?_⟩
    · rw [hlen', hlen]
      simp only [List.map_cons, List.sum_cons]
      omega
    · intro j hj
      by_cases hj0 : j = 0
      · rw [hj0]
        simp only [↓reduceIte, List.getD_cons_zero]
        exact ⟨hw, hW⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hj' : j' < L'.length := by simpa using hj
        obtain ⟨hb, hv⟩ := ho j' hj'
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_succ]
        exact ⟨by omega, (W_app C C' ext d (o j') hg hb).trans hv⟩

theorem sums_plain (n m : ℕ) (S : Fin m → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty) :
    ∃ (C : Circuit) (o : Fin m → ℕ), (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
      C.gates.length = ∑ i : Fin m, ((S i).card - 1) ∧
      ∀ (i : Fin m) (x : Fin n → Bool), (C.wires (List.ofFn x)).getD (o i) false =
        decide (∃ p ∈ S i, x p = true) := by
  obtain ⟨C, o, hC, hlen, ho⟩ := multi_or n (List.ofFn (fun i : Fin m => (S i).toList.map Fin.val)) (by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    constructor
    · intro e
      have h1 : ((S i).toList.map Fin.val).length = (S i).card := by simp
      rw [e] at h1
      have := Finset.card_pos.mpr (hne i)
      simp at h1
      omega
    · intro a ha
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      exact p.isLt)
  refine ⟨C, fun i => o i.val, hC, ?_, ?_⟩
  · rw [hlen, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    simp
  · intro i x
    let y : ℕ → Bool := fun t => if h : t < n then x ⟨t, h⟩ else false
    have hx : x = fun i : Fin n => y i := by
      funext i
      simp [y]
    obtain ⟨_, hv⟩ := ho i.val (by simp)
    have e := congrFun hv y
    have hL : (List.ofFn (fun i : Fin m => (S i).toList.map Fin.val)).getD i.val [] = (S i).toList.map Fin.val := by
      simp [List.getD_eq_getElem?_getD]
    rw [hL] at e
    rw [hx]
    show W C n (o i.val) y = _
    rw [e]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, hya⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact ⟨p, Finset.mem_toList.mp hp, hya⟩
    · rintro ⟨p, hp, hyp⟩
      exact ⟨p.val, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩, hyp⟩

end PEqualNP.Outside.L_meta_139093_aux.sums


namespace PEqualNP.Outside.L_meta_139093_aux

theorem sums : (∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ p : Fin n, min 2 (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + m ∧ ((∀ p : Fin n, (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card ≤ 2) → (∀ w : Fin m, (S w).Nonempty) → (∑ w : Fin m, ((S w).card - 1)) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length)) ∧ (∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ w : Fin m, (S w).Nonempty) → ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧ gates.length = ∑ w : Fin m, ((S w).card - 1) ∧ ∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) := by
  refine ⟨?_, ?_⟩
  · intro n m S hpair gates out hg spec
    have fan : PEqualNP.MetaComplexity.FanInTwo ⟨gates, 0⟩ := by
      intro g hgm
      obtain ⟨h1, h2⟩ := hg g hgm
      refine ⟨?_, h2⟩
      rcases h1 with h | h | h <;> rw [h] <;> simp
    have h := PEqualNP.Outside.L_meta_139093_aux.sums.sums_lower n m S ⟨gates, 0⟩ out hpair fan (fun i x => spec i x)
    have h' : (∑ p : Fin n, min 2 (PEqualNP.Outside.L_meta_139093_aux.sums.sdeg S p)) +
        PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + m := h
    refine ⟨h', ?_⟩
    intro hdeg hne
    have e1 : (∑ p : Fin n, min 2 (PEqualNP.Outside.L_meta_139093_aux.sums.sdeg S p)) = ∑ i : Fin m, (S i).card := by
      rw [← PEqualNP.Outside.L_meta_139093_aux.sums.sdeg_sum S]
      apply Finset.sum_congr rfl
      intro p _
      exact Nat.min_eq_right (hdeg p)
    have e2 : (∑ i : Fin m, (S i).card) = (∑ i : Fin m, ((S i).card - 1)) + m := by
      have : ∀ i : Fin m, (S i).card = ((S i).card - 1) + 1 := by
        intro i
        have := Finset.card_pos.mpr (hne i)
        omega
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
      simp
    rw [e1, e2] at h'
    omega
  · intro n m S hne
    obtain ⟨C, o, hC, hlen, spec⟩ := PEqualNP.Outside.L_meta_139093_aux.sums.sums_plain n m S hne
    exact ⟨C.gates, o, hC, hlen, fun w x => spec w x⟩

end PEqualNP.Outside.L_meta_139093_aux

namespace PEqualNP.Outside.L_meta_139093_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_139093_aux.sums

abbrev Sig (X : Type) := X → Bool
abbrev Pair (X : Type) := Sig X × Sig X

def prod {X} (g : Pair X) : Sig X := fun z => g.1 z && g.2 z

def Unary {X} (a b : Sig X) := ∃ u : Bool → Bool, ∀ z, b z = u (a z)

def Av {X} (B : Set (Sig X)) (a : Sig X) :=
  (∃ c, ∀ z, a z = c) ∨ ∃ b ∈ B, Unary b a

theorem unary_id {X} (a : Sig X) : Unary a a := ⟨id, fun _ => rfl⟩

theorem unary_trans {X} {a b c : Sig X} (h : Unary a b) (k : Unary b c) : Unary a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨v ∘ u, fun z => by rw [hv,hu]; rfl⟩

theorem av_mem {X} {B : Set (Sig X)} {a} (h : a ∈ B) : Av B a :=
  Or.inr ⟨a,h,unary_id _⟩

theorem av_unary {X} {B : Set (Sig X)} {a b} (h : Av B a) (k : Unary a b) : Av B b := by
  rcases h with ⟨c,hc⟩ | ⟨f,hf,u⟩
  · obtain ⟨v,hv⟩ := k
    exact Or.inl ⟨v c,fun z => by rw [hv,hc]⟩
  · exact Or.inr ⟨f,hf,unary_trans u k⟩

theorem av_lift {X} {B C : Set (Sig X)} (h : ∀ f ∈ B, Av C f) {a} (v : Av B a) : Av C a := by
  rcases v with k | ⟨f,hf,u⟩
  · exact Or.inl k
  · exact av_unary (h f hf) u

theorem av_weaken {X} {B : Set (Sig X)} {a} (f) (v : Av B a) : Av (insert f B) a :=
  av_lift (fun _ h => av_mem (Set.mem_insert_of_mem _ h)) v

def Net {X K : Type} (B : Set (Sig X)) (O : K → Sig X) : List (Pair X) → Prop
  | [] => ∀ w, Av B (O w)
  | g :: gs => Av B g.1 ∧ Av B g.2 ∧ Net (insert (prod g) B) O gs

def Clean {X} (B : Set (Sig X)) : List (Pair X) → Prop
  | [] => True
  | g :: gs => ¬ Av B (prod g) ∧ Clean (insert (prod g) B) gs

theorem net_lift {X K} {O : K → Sig X} (gs) {B C} (h : ∀ f ∈ B, Av C f)
    (v : Net B O gs) : Net C O gs := by
  induction gs generalizing B C with
  | nil => exact fun w => av_lift h (v w)
  | cons g gs ih =>
    refine ⟨av_lift h v.1,av_lift h v.2.1,ih ?_ v.2.2⟩
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · exact av_mem (Set.mem_insert _ _)
    · exact av_weaken _ (h f hf)

theorem clean_net {X K} {O : K → Sig X} (gs) {B} (v : Net B O gs) :
    ∃ ts, ts.length ≤ gs.length ∧ Net B O ts ∧ Clean B ts := by
  induction gs generalizing B with
  | nil => exact ⟨[],le_rfl,v,trivial⟩
  | cons g gs ih =>
    by_cases h : Av B (prod g)
    · have rest := net_lift gs (C := B) (fun f hf => by
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact h
        · exact av_mem hf) v.2.2
      obtain ⟨ts,le,n,c⟩ := ih rest
      exact ⟨ts,by simp; omega,n,c⟩
    · obtain ⟨ts,le,n,c⟩ := ih v.2.2
      exact ⟨g :: ts,by simpa using le,⟨v.1,v.2.1,n⟩,h,c⟩

def Reads {X} (p : Sig X) (g : Pair X) := Unary p g.1 ∨ Unary p g.2

theorem av_map {X Y} (j : Y → X) {B C} (h : ∀ f ∈ B, Av C (f ∘ j))
    {a} (v : Av B a) : Av C (a ∘ j) := by
  rcases v with ⟨c,hc⟩ | ⟨b,hb,u,hu⟩
  · exact Or.inl ⟨c, fun y => hc (j y)⟩
  · exact av_unary (h b hb) ⟨u,fun y => hu (j y)⟩

theorem cut_net {X Y K} {O : K → Sig X} (gs) {B C} (j : Y → X) (p : Sig X)
    (off : ∀ y, p (j y) = false) (h : ∀ f ∈ B, Av C (f ∘ j)) (v : Net B O gs) :
    ∃ ts, Net C (fun w => O w ∘ j) ts ∧
      ts.length + gs.countP (fun g => @decide (Reads p g) (Classical.propDecidable _)) ≤ gs.length := by
  classical
  induction gs generalizing B C with
  | nil => exact ⟨[],fun w => av_map j h (v w),by simp⟩
  | cons g gs ih =>
    have a := av_map j h v.1
    have b := av_map j h v.2.1
    by_cases read : Reads p g
    · have skip : Av C (prod g ∘ j) := by
        rcases read with ⟨u,hu⟩ | ⟨u,hu⟩
        · exact av_unary b ⟨fun t => u false && t,fun y => by simp [prod,hu,off]⟩
        · exact av_unary a ⟨fun t => t && u false,fun y => by simp [prod,hu,off]⟩
      obtain ⟨ts,n,le⟩ := ih (fun f hf => by
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact skip
        · exact h f hf) v.2.2
      exact ⟨ts,n,by simp [read]; omega⟩
    · let g' : Pair Y := (g.1 ∘ j,g.2 ∘ j)
      obtain ⟨ts,n,le⟩ := ih (C := insert (prod g') C) (fun f hf => by
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact av_mem (Set.mem_insert _ _)
        · exact av_weaken _ (h f hf)) v.2.2
      exact ⟨g' :: ts,⟨a,b,n⟩,by simp [read]; omega⟩

section

open scoped Classical

def Stable {X} (p f : Sig X) (z t : X) := f z = f t ∨ Unary p f

theorem stable_av {X} {B : Set (Sig X)} {p z t} (h : ∀ f ∈ B, Stable p f z t)
    {a} (v : Av B a) : Stable p a z t := by
  rcases v with ⟨c,hc⟩ | ⟨b,hb,u,hu⟩
  · exact Or.inl ((hc z).trans (hc t).symm)
  · rcases h b hb with e | k
    · exact Or.inl (by rw [hu,hu,e])
    · exact Or.inr (unary_trans k ⟨u,hu⟩)

theorem stable_net {X K} {B : Set (Sig X)} {O : K → Sig X} {p z t} (gs)
    (h : ∀ f ∈ B, Stable p f z t) (v : Net B O gs)
    (fixed : ∀ g ∈ gs, Reads p g → prod g z = prod g t) : ∀ w, Stable p (O w) z t := by
  induction gs generalizing B with
  | nil => exact fun w => stable_av h (v w)
  | cons g gs ih =>
    apply ih (B := insert (prod g) B) _ v.2.2 (fun a ha => fixed a (by simp [ha]))
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · apply Or.inl
      by_cases r : Reads p g
      · exact fixed _ (by simp) r
      · have a := (stable_av h v.1).resolve_right (fun u => r (Or.inl u))
        have b := (stable_av h v.2.1).resolve_right (fun u => r (Or.inr u))
        simp [prod,a,b]
    · exact h f hf

theorem unique_reader {X} {p : Sig X} {gs : List (Pair X)}
    (h : gs.countP (fun g => decide (Reads p g)) ≤ 1)
    {a b} (ha : a ∈ gs) (ra : Reads p a) (hb : b ∈ gs) (rb : Reads p b) : a = b := by
  let l := gs.filter (fun g => decide (Reads p g))
  have al : a ∈ l := List.mem_filter.mpr ⟨ha,by simpa using ra⟩
  have bl : b ∈ l := List.mem_filter.mpr ⟨hb,by simpa using rb⟩
  have len : l.length ≤ 1 := by simpa [l,List.countP_eq_length_filter] using h
  rcases l with _ | ⟨x,_ | ⟨y,ys⟩⟩
  · simp at al
  · simpa using (show a = x from by simpa using al).trans (show b = x from by simpa using bl).symm
  · simp at len

variable {n m : ℕ}

abbrev Zone (n : ℕ) := Finset (Fin n) × (Fin n → Fin n → Prop)

def Safe (H : Zone n) (U : Finset (Fin n)) :=
  ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ H.2 a b

theorem safe_sub {H : Zone n} {A B : Finset (Fin n)} (h : Safe H B) (sub : A ⊆ B) : Safe H A :=
  fun a ha b hb => h a (sub ha) b (sub hb)

def zone (S : Fin m → Finset (Fin n)) (R : Finset (Fin n)) : Zone n :=
  (R, fun a b => ∃ x ∉ R, ∃ i j, i ≠ j ∧ x ∈ S i ∧ x ∈ S j ∧ a ∈ S i ∧ b ∈ S j)

abbrev Row (D : Finset (Fin n)) (H : Zone n) :=
  {s : Finset (Fin n) // s ⊆ D ∧ Safe H (s ∩ H.1)}

def bit {D : Finset (Fin n)} {H : Zone n} (i : Fin n) : Sig (Row D H) := fun z => decide (i ∈ z.val)

def inputs (D : Finset (Fin n)) (H : Zone n) : Set (Sig (Row D H)) := Set.range bit

def output (S : Fin m → Finset (Fin n)) {D : Finset (Fin n)} {H : Zone n} (w : Fin m) : Sig (Row D H) :=
  fun z => decide (∃ i ∈ S w, i ∈ z.val)

def zeroRow (D : Finset (Fin n)) (H : Zone n) : Row D H := ⟨∅,by simp [Safe]⟩

def singleRow {D : Finset (Fin n)} (H : Zone n) (i : Fin n) (hi : i ∈ D) : Row D H :=
  ⟨{i},Finset.singleton_subset_iff.mpr hi,by intro a ha b hb; simp_all⟩

theorem nonunary {D : Finset (Fin n)} {H : Zone n} {S : Fin m → Finset (Fin n)} {w i}
    (large : 1 < (S w ∩ D).card) : ¬ Unary (bit (D := D) (H := H) i) (output S w) := by
  obtain ⟨j,hj,k,hk,jk⟩ := Finset.one_lt_card.mp large
  obtain ⟨a,ha,ne⟩ : ∃ a ∈ S w ∩ D, a ≠ i := by
    by_cases q : j = i
    · exact ⟨k,hk,fun h => jk (q.trans h.symm)⟩
    · exact ⟨j,hj,q⟩
  obtain ⟨sa,da⟩ := Finset.mem_inter.mp ha
  rintro ⟨u,hu⟩
  have z := hu (zeroRow D H)
  have t := hu (singleRow H a da)
  simp [zeroRow,bit,output] at z
  simp [singleRow,bit,output,sa,Ne.symm ne] at t
  grind

def addRow {D : Finset (Fin n)} {H : Zone n} (z : Row D H) (i : Fin n) (hi : i ∈ D)
    (legal : Safe H (insert i z.val ∩ H.1)) : Row D H :=
  ⟨insert i z.val,Finset.insert_subset hi z.property.1,legal⟩

theorem detects {D : Finset (Fin n)} {H : Zone n} {S : Fin m → Finset (Fin n)} {gs}
    (net : Net (inputs D H) (output S) gs) {w i} (hi : i ∈ D) (mem : i ∈ S w)
    (large : 1 < (S w ∩ D).card) (z : Row D H) (legal : Safe H (insert i z.val ∩ H.1))
    (clear : ∀ a ∈ z.val, a ∉ S w) :
    ∃ g ∈ gs, Reads (bit i) g ∧ prod g z ≠ prod g (addRow z i hi legal) := by
  classical
  by_contra! h
  have s := stable_net (B := inputs D H) (p := bit i) gs (z := z) (t := addRow z i hi legal)
    (fun f hf => by
      obtain ⟨j,rfl⟩ := hf
      by_cases eq : j = i
      · subst j
        exact Or.inr (unary_id _)
      · exact Or.inl (by simp [bit,addRow,eq])) net h w
  have eq := s.resolve_right (nonunary large)
  have off : ¬ ∃ a ∈ S w, a ∈ z.val := fun ⟨a,ha,hz⟩ => clear a hz ha
  have on : ∃ a ∈ S w, a ∈ insert i z.val := ⟨i,mem,by simp⟩
  change decide (∃ a ∈ S w, a ∈ z.val) = decide (∃ a ∈ S w, a ∈ insert i z.val) at eq
  simp only [off,on,decide_false,decide_true] at eq
  contradiction

def active (S : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (i : Fin n) :=
  Finset.univ.filter (fun w => i ∈ S w ∧ 1 < (S w ∩ D).card)

theorem one_read {D : Finset (Fin n)} {H : Zone n} {S : Fin m → Finset (Fin n)} {gs}
    (net : Net (inputs D H) (output S) gs) {i} (hi : i ∈ D) (pos : (active S D i).Nonempty) :
    ∃ g ∈ gs, Reads (bit (D := D) (H := H) i) g := by
  obtain ⟨w,hw⟩ := pos
  obtain ⟨mem,large⟩ := (Finset.mem_filter.mp hw).2
  obtain ⟨g,hg,rg,_⟩ := detects net hi mem large (zeroRow D H)
    (by simpa [zeroRow,singleRow] using (singleRow H i hi).property.2) (by simp [zeroRow])
  exact ⟨g,hg,rg⟩

def Quiet {D : Finset (Fin n)} {H : Zone n} (a : Sig (Row D H)) :=
  ∀ z t : Row D H, z.val ∩ H.1 = t.val ∩ H.1 → a z = a t

def Simple {D : Finset (Fin n)} {H : Zone n} (a : Sig (Row D H)) :=
  Quiet a ∨ ∃ i ∈ D, i ∉ H.1 ∧ Unary (bit i) a

theorem simple_av {D : Finset (Fin n)} {H : Zone n} {B : Set (Sig (Row D H))} {a}
    (h : ∀ f ∈ B, Simple f) (v : Av B a) : Simple a := by
  rcases v with ⟨c,hc⟩ | ⟨b,hb,u,hu⟩
  · exact Or.inl (fun z t _ => (hc z).trans (hc t).symm)
  rcases h b hb with q | ⟨i,di,hi,k⟩
  · exact Or.inl (fun z t e => by rw [hu,hu,q z t e])
  · exact Or.inr ⟨i,di,hi,unary_trans k ⟨u,hu⟩⟩

theorem simple_inputs {D : Finset (Fin n)} {H : Zone n} : ∀ f ∈ inputs D H, Simple f := by
  rintro _ ⟨i,rfl⟩
  by_cases di : i ∈ D
  · by_cases hi : i ∈ H.1
    · left
      intro z t eq
      have e : i ∈ z.val ∩ H.1 ↔ i ∈ t.val ∩ H.1 := eq ▸ Iff.rfl
      simpa [bit,hi] using e
    · exact Or.inr ⟨i,di,hi,unary_id _⟩
  · left
    intro z t _
    have hz : i ∉ z.val := fun e => di (z.property.1 e)
    have ht : i ∉ t.val := fun e => di (t.property.1 e)
    simp [bit,hz,ht]

def LowRead {D : Finset (Fin n)} {H : Zone n} (g : Pair (Row D H)) :=
  ∃ i ∈ D, i ∉ H.1 ∧ Reads (bit i) g

def Candidate {D : Finset (Fin n)} {H : Zone n} (g : Pair (Row D H)) :=
  ∃ i ∈ D, i ∉ H.1 ∧ Reads (bit i) g ∧ ∃ b : Sig (Row D H),
    Simple b ∧ ¬ Unary (bit i) b ∧ (∃ z, b z = false) ∧ ∀ z, b z = false → prod g z = false

theorem oriented {X} {B : Set (Sig X)} {p a b f : Sig X} (ap : Av B p) (aa : Av B a)
    (u : Unary p a) (new : ¬ Av B f) (eq : ∀ z, f z = (a z && b z)) :
    ¬ Unary p b ∧ (∃ z, b z = false) ∧ ∀ z, b z = false → f z = false := by
  obtain ⟨v,hv⟩ := u
  refine ⟨?_,?_,fun z h => by simp [eq,h]⟩
  · rintro ⟨t,ht⟩
    exact new (av_unary ap ⟨fun s => v s && t s,fun z => by rw [eq,hv,ht]⟩)
  · by_contra! h
    apply new
    apply av_unary aa
    exact ⟨id,fun z => by simpa [h z] using eq z⟩

theorem first_gate {D : Finset (Fin n)} {H : Zone n} {B : Set (Sig (Row D H))} {O : Fin m → Sig (Row D H)}
    (gs) (v : Net B O gs) (clean : Clean B gs) (h : ∀ f ∈ B, Simple f)
    (base : ∀ i, Av B (bit i)) (ex : ∃ g ∈ gs, LowRead g) : ∃ g ∈ gs, Candidate g := by
  induction gs generalizing B with
  | nil => simp at ex
  | cons g gs ih =>
    have a := simple_av h v.1
    have b := simple_av h v.2.1
    by_cases k : LowRead g
    · obtain ⟨i,di,hi,r⟩ := k
      refine ⟨g,by simp,i,di,hi,r,?_⟩
      rcases r with u | u
      · exact ⟨_,b,oriented (base i) v.1 u clean.1 (fun _ => rfl)⟩
      · exact ⟨_,a,oriented (base i) v.2.1 u clean.1 (fun _ => Bool.and_comm ..)⟩
    · have qa := a.resolve_right (fun ⟨i,di,hi,u⟩ => k ⟨i,di,hi,Or.inl u⟩)
      have qb := b.resolve_right (fun ⟨i,di,hi,u⟩ => k ⟨i,di,hi,Or.inr u⟩)
      have hg : Quiet (prod g) := fun z t e => by simp [prod,qa z t e,qb z t e]
      obtain ⟨g',mem,cand⟩ := ih v.2.2 clean.2 (fun f hf => by
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact Or.inl hg
        · exact h f hf) (fun i => av_weaken _ (base i)) (by simpa [k] using ex)
      exact ⟨g',by simp [mem],cand⟩

theorem low_inter {H s : Finset (Fin n)} {i} (hi : i ∉ H) : insert i s ∩ H = s ∩ H := by
  ext j
  simp only [Finset.mem_inter,Finset.mem_insert]
  grind

def masked {D : Finset (Fin n)} {H : Zone n} (z : Row D H) (A : Finset (Fin n)) : Row D H :=
  ⟨z.val ∩ A,Finset.Subset.trans Finset.inter_subset_left z.property.1,
    safe_sub z.property.2 (Finset.inter_subset_inter_right Finset.inter_subset_left)⟩

theorem test_row {D : Finset (Fin n)} {H : Zone n} {i} (di : i ∈ D) (hi : i ∉ H.1) {b : Sig (Row D H)}
    (s : Simple b) (nu : ¬ Unary (bit i) b) (z : Row D H) (off : b z = false) :
    ∃ r : Row D H, (r.val ⊆ H.1 ∨ r.val.card ≤ 1) ∧ i ∉ r.val ∧ ∃ legal, b r = false ∧ b (addRow r i di legal) = false := by
  rcases s with q | ⟨j,_,_,u⟩
  · let r := masked z H.1
    have hr : r.val ∩ H.1 = z.val ∩ H.1 := by simp [r,masked]
    have legal : Safe H (insert i r.val ∩ H.1) := by rw [low_inter hi]; exact r.property.2
    refine ⟨r,Or.inl Finset.inter_subset_right,by simp [r,masked,hi],legal,(q r z hr).trans off,?_⟩
    apply Eq.trans (q _ z _) off
    exact (low_inter hi).trans hr
  · have ne : j ≠ i := fun e => nu (e ▸ u)
    let r := masked z {j}
    have card : r.val.card ≤ 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) (Finset.card_singleton j).le
    have legal : Safe H (insert i r.val ∩ H.1) := by rw [low_inter hi]; exact r.property.2
    obtain ⟨v,hv⟩ := u
    refine ⟨r,Or.inr card,by simp [r,masked,Ne.symm ne],legal,?_,?_⟩ <;>
      rw [← off,hv,hv] <;> simp [r,masked,bit,addRow,ne]

theorem missed {S : Fin m → Finset (Fin n)}
    (linear : ∀ a b, a ≠ b → (S a ∩ S b).card ≤ 1)
    {D r : Finset (Fin n)} {i} (small : r.card ≤ 1) (outside : i ∉ r)
    (two : 1 < (active S D i).card) : ∃ w ∈ active S D i, ∀ a ∈ r, a ∉ S w := by
  obtain ⟨v,va,w,wa,ne⟩ := Finset.one_lt_card.mp two
  by_contra! h
  obtain ⟨a,ar,av⟩ := h v va
  obtain ⟨b,br,bw⟩ := h w wa
  obtain rfl := Finset.card_le_one.mp small a ar b br
  have ai := Finset.card_le_one.mp (linear v w ne) a (Finset.mem_inter.mpr ⟨av,bw⟩) i
    (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp va).2.1,(Finset.mem_filter.mp wa).2.1⟩)
  exact outside (ai ▸ ar)

theorem double_read {D : Finset (Fin n)} {R : Finset (Fin n)} {S : Fin m → Finset (Fin n)} {gs}
    (net : Net (inputs D (zone S R)) (output S) gs)
    (linear : ∀ a b, a ≠ b → (S a ∩ S b).card ≤ 1)
    (many : ∀ i ∈ D, i ∉ R → 1 < (active S D i).card)
    {g} (hg : g ∈ gs) (cand : Candidate g) :
    ∃ i ∈ D, i ∉ R ∧ 2 ≤ gs.countP (fun a => decide (Reads (bit i) a)) := by
  obtain ⟨i,di,hi,read,b,s,nu,⟨z,off⟩,force⟩ := cand
  obtain ⟨r,card,miss,legal,b0,b1⟩ := test_row di hi s nu z off
  have ex : ∃ w ∈ active S D i, ∀ a ∈ r.val, a ∉ S w := by
    rcases card with sub | card
    · obtain ⟨v,hv,w,hw,ne⟩ := Finset.one_lt_card.mp (many i di hi)
      by_contra! allhit
      obtain ⟨a,ar,av⟩ := allhit v hv
      obtain ⟨b,br,bw⟩ := allhit w hw
      have iv := (Finset.mem_filter.mp hv).2.1
      have iw := (Finset.mem_filter.mp hw).2.1
      have ab : a ≠ b := by
        rintro rfl
        have eq := Finset.card_le_one.mp (linear v w ne) a (Finset.mem_inter.mpr ⟨av,bw⟩)
          i (Finset.mem_inter.mpr ⟨iv,iw⟩)
        exact miss (eq ▸ ar)
      exact r.property.2 a (Finset.mem_inter.mpr ⟨ar,sub ar⟩) b
        (Finset.mem_inter.mpr ⟨br,sub br⟩) ab ⟨i,hi,v,w,ne,iv,iw,av,bw⟩
    · exact missed linear card miss (many i di hi)
  obtain ⟨w,hw,clear⟩ := ex
  obtain ⟨mem,large⟩ := (Finset.mem_filter.mp hw).2
  obtain ⟨a,ha,ra,change⟩ := detects net di mem large r legal clear
  refine ⟨i,di,hi,?_⟩
  by_contra! few
  obtain rfl := unique_reader (by omega : gs.countP (fun k => decide (Reads (bit i) k)) ≤ 1) ha ra hg read
  exact change ((force _ b0).trans (force _ b1).symm)

theorem find_cut {D : Finset (Fin n)} {R : Finset (Fin n)} {S : Fin m → Finset (Fin n)} {gs}
    (net : Net (inputs D (zone S R)) (output S) gs) (clean : Clean (inputs D (zone S R)) gs)
    (linear : ∀ a b, a ≠ b → (S a ∩ S b).card ≤ 1)
    (low : ∀ i ∉ R, (Finset.univ.filter (fun w => i ∈ S w ∧ 2 ≤ (S w).card)).card ≤ 2)
    (live : ∃ j ∈ D, j ∉ R) :
    ∃ i ∈ D, i ∉ R ∧ (active S D i).card ≤ gs.countP (fun g => decide (Reads (bit i) g)) := by
  by_cases small : ∃ i ∈ D, i ∉ R ∧ (active S D i).card ≤ 1
  · obtain ⟨i,di,hi,le⟩ := small
    refine ⟨i,di,hi,?_⟩
    by_cases pos : (active S D i).Nonempty
    · obtain ⟨g,hg,r⟩ := one_read net di pos
      have ne : (gs.filter (fun a => decide (Reads (bit i) a))).length ≠ 0 := by
        intro eq
        have mem : g ∈ gs.filter (fun a => decide (Reads (bit i) a)) := List.mem_filter.mpr ⟨hg,show decide (Reads (bit i) g) = true by simp [r]⟩
        rw [List.length_eq_zero_iff.mp eq] at mem
        simp at mem
      rw [List.countP_eq_length_filter]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp pos]
  push Not at small
  obtain ⟨j,dj,hj⟩ := live
  have pos : (active S D j).Nonempty := Finset.card_pos.mp (by have := small j dj hj; omega)
  obtain ⟨g,hg,r⟩ := one_read net dj pos
  obtain ⟨a,ha,c⟩ := first_gate gs net clean simple_inputs (fun i => av_mem ⟨i,rfl⟩) ⟨g,hg,j,dj,hj,r⟩
  obtain ⟨i,di,hi,k⟩ := double_read net linear small ha c
  refine ⟨i,di,hi,le_trans (le_trans (Finset.card_le_card ?_) (low i hi)) k⟩
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2.1,le_trans (Finset.mem_filter.mp hw).2.2 (Finset.card_le_card Finset.inter_subset_left)⟩

def cost (S : Fin m → Finset (Fin n)) (D : Finset (Fin n)) := ∑ w, ((S w ∩ D).card - 1)

theorem cost_cut (S : Fin m → Finset (Fin n)) {D} {i} (di : i ∈ D) :
    cost S (D.erase i) + (active S D i).card = cost S D := by
  unfold cost active
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have eq : S w ∩ D.erase i = (S w ∩ D).erase i := by
    ext p
    simp only [Finset.mem_inter,Finset.mem_erase]
    tauto
  rw [eq]
  by_cases h : i ∈ S w
  · rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨h,di⟩)]
    simp [h]
    split <;> omega
  · simp [h]

def embedRow {D : Finset (Fin n)} {H : Zone n} (i : Fin n) (z : Row (D.erase i) H) : Row D H :=
  ⟨z.val,Finset.Subset.trans z.property.1 (Finset.erase_subset ..),z.property.2⟩

theorem lower_net {S : Fin m → Finset (Fin n)} {R : Finset (Fin n)}
    (linear : ∀ a b, a ≠ b → (S a ∩ S b).card ≤ 1)
    (low : ∀ i ∉ R, (Finset.univ.filter (fun w => i ∈ S w ∧ 2 ≤ (S w).card)).card ≤ 2)
    (D : Finset (Fin n)) (sub : R ⊆ D) (gs) (net : Net (inputs D (zone S R)) (output S) gs) :
    ∃ ts, Net (inputs R (zone S R)) (output S) ts ∧ cost S D + ts.length ≤ gs.length + cost S R := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases live : ∃ j ∈ D, j ∉ R
    · obtain ⟨ts,size,run,clean⟩ := clean_net _ net
      obtain ⟨i,di,hi,reads⟩ := find_cut run clean linear low live
      obtain ⟨rs,valid,saved⟩ := cut_net ts (C := inputs (D.erase i) (zone S R)) (embedRow i) (bit i)
        (fun y => by
          have off : i ∉ y.val := fun h => (Finset.mem_erase.mp (y.property.1 h)).1 rfl
          simp [embedRow,bit,off])
        (fun f hf => by
          obtain ⟨p,rfl⟩ := hf
          exact av_mem ⟨p,rfl⟩) run
      obtain ⟨us,netus,h⟩ := ih (D.erase i) (Finset.erase_ssubset di) (fun p hp => Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hp),sub hp⟩) rs valid
      refine ⟨us,netus,?_⟩
      have eq := cost_cut S di
      omega
    · push Not at live
      obtain rfl := Finset.Subset.antisymm sub live
      exact ⟨gs,net,by omega⟩

end

theorem net_select {X K J} {B : Set (Sig X)} {O : K → Sig X} (gs) (net : Net B O gs)
    (sel : J → K) : Net B (fun j => O (sel j)) gs := by
  induction gs generalizing B with
  | nil => exact fun j => net (sel j)
  | cons g gs ih => exact ⟨net.1,net.2.1,ih net.2.2⟩

def wire {X} (w : X → List Bool) (i : ℕ) : Sig X := fun x => (w x).getD i false

def next {X} (w : X → List Bool) (g : Gate) : Sig X :=
  fun x => g.op.eval (g.inputs.map fun i => wire w i x)

theorem append_av {X} {B : Set (Sig X)} {w : X → List Bool} {d : ℕ}
    (len : ∀ x, (w x).length = d) (base : ∀ i, Av B (wire w i)) {f} (v : Av B f) (i : ℕ) :
    Av B (wire (fun x => w x ++ [f x]) i) := by
  rcases lt_trichotomy i d with lt | rfl | gt
  · apply av_unary (base i)
    exact ⟨id,fun x => List.getD_append _ _ _ _ (by rwa [len])⟩
  · apply av_unary v
    exact ⟨id,fun x => by simp [wire,← len x]⟩
  · exact Or.inl ⟨false,fun x => List.getD_eq_default _ _ (by simp [len]; omega)⟩

def paid (g : Gate) : Bool := !isNot g

theorem paid_count (gs : List Gate) :
    gs.countP paid + PEqualNP.NotBracket.notCount ⟨gs,0⟩ = gs.length := by
  unfold PEqualNP.NotBracket.notCount
  change gs.countP paid + (gs.filter _).length = gs.length
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [paid,isNot,h] <;> omega

theorem semantic_compile {X} (gates : List Gate) (w : X → List Bool) (B : Set (Sig X)) (d : ℕ)
    (fan : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (len : ∀ x, (w x).length = d) (base : ∀ i, Av B (wire w i)) :
    ∃ gs, gs.length ≤ gates.countP paid ∧ Net B (wire (fun x => wiresFrom gates (w x))) gs := by
  induction gates generalizing d B w with
  | nil => exact ⟨[],by simp,base⟩
  | cons g gates ih =>
    let f := next w g
    let w' := fun x => w x ++ [f x]
    have rest := fun h (mem : h ∈ gates) => fan h (by simp [mem])
    have len' : ∀ x, (w' x).length = d+1 := fun x => by simp [w',len]
    have eq : (fun x => wiresFrom (g :: gates) (w x)) = fun x => wiresFrom gates (w' x) := rfl
    rw [eq]
    have free (v : Av B f) : ∃ gs, gs.length ≤ (g :: gates).countP paid ∧
        Net B (wire (fun x => wiresFrom gates (w' x))) gs := by
      obtain ⟨gs,size,net⟩ := ih _ _ _ rest len' (append_av len base v)
      exact ⟨gs,le_trans size (by simp [List.countP_cons]),net⟩
    have gate (g' : Pair X) (a : Av B g'.1) (b : Av B g'.2) (u : Unary (prod g') f)
        (pay : paid g = true) : ∃ gs, gs.length ≤ (g :: gates).countP paid ∧
        Net B (wire (fun x => wiresFrom gates (w' x))) gs := by
      have vf : Av (insert (prod g') B) f := av_unary (av_mem (Set.mem_insert _ _)) u
      obtain ⟨gs,size,net⟩ := ih _ _ _ rest len' (append_av len (fun i => av_weaken _ (base i)) vf)
      exact ⟨g' :: gs,by simpa [pay] using size,⟨a,b,net⟩⟩
    obtain ⟨op,arity⟩ := fan g (by simp)
    rcases eqi : g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
    · apply free
      exact Or.inl ⟨g.op.eval [],fun x => by simp [f,next,eqi]⟩
    · apply free
      exact av_unary (base a) ⟨fun t => g.op.eval [t],fun x => by simp [f,next,eqi]⟩
    · rcases op with op | op | op
      · apply gate (wire w a,wire w b) (base a) (base b) _ (by simp [paid,isNot,op])
        exact ⟨id,fun x => by simp [f,next,eqi,op,GateOp.eval,prod]⟩
      · let na := fun x => !(wire w a x)
        let nb := fun x => !(wire w b x)
        apply gate (na,nb) (av_unary (base a) ⟨Bool.not,fun _ => rfl⟩)
          (av_unary (base b) ⟨Bool.not,fun _ => rfl⟩) _ (by simp [paid,isNot,op])
        exact ⟨Bool.not,fun x => by simp [f,next,eqi,op,GateOp.eval,prod,na,nb]⟩
      · apply free
        exact av_unary (base a) ⟨Bool.not,fun x => by simp [f,next,eqi,op,GateOp.eval]⟩
    · simp [eqi] at arity

theorem circuit_proj (n m : ℕ) (S : Fin m → Finset (Fin n)) (R : Finset (Fin n))
    (linear : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (low : ∀ i ∉ R, (Finset.univ.filter (fun w => i ∈ S w ∧ 2 ≤ (S w).card)).card ≤ 2)
    (gates : List Gate) (out : Fin m → ℕ)
    (fan : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (works : ∀ (w : Fin m) (x : Fin n → Bool), Circuit.eval ⟨gates,out w⟩ (List.ofFn x) =
      decide (∃ v ∈ S w, x v = true)) :
    ∃ ts, Net (inputs R (zone S R)) (output S) ts ∧
      (∑ w, ((S w).card - 1)) + ts.length + PEqualNP.NotBracket.notCount ⟨gates,0⟩ ≤ gates.length + cost S R := by
  let H := zone S R
  let start : Row Finset.univ H → List Bool := fun z => List.ofFn (fun i => bit i z)
  have base : ∀ j, Av (inputs Finset.univ H) (wire start j) := by
    intro j
    by_cases lt : j < n
    · let i : Fin n := ⟨j,lt⟩
      apply av_unary (av_mem (B := inputs Finset.univ H) (a := bit i) ⟨i,rfl⟩)
      exact ⟨id,fun z => by simp [wire,start,List.getD_eq_getElem?_getD,lt,i]⟩
    · exact Or.inl ⟨false,fun z => List.getD_eq_default _ _ (by simp [start]; omega)⟩
  obtain ⟨gs,size,net⟩ := semantic_compile gates start (inputs Finset.univ H) n fan
    (fun _ => by simp [start]) base
  have eq : (fun w => wire (fun z => wiresFrom gates (start z)) (out w)) =
      (output S : Fin m → Sig (Row Finset.univ H)) := by
    funext w z
    have hw := works w (fun i => bit i z)
    change wire (fun z => wiresFrom gates (start z)) (out w) z = _ at hw
    simpa [output,bit] using hw
  have valid := net_select _ net out
  rw [eq] at valid
  obtain ⟨ts,run,h⟩ := lower_net linear low _ (Finset.subset_univ R) _ valid
  refine ⟨ts,run,?_⟩
  simp only [cost,Finset.inter_univ] at h
  have count := paid_count gates
  unfold cost
  omega

theorem cut_one {X K} {O : K → Sig X} (j : K) (gs) {A}
    (net : Net A O gs) (missing : ¬ Av A (O j)) :
    ∃ ts, ts.length < gs.length ∧ Net (insert (O j) A) O ts := by
  induction gs generalizing A with
  | nil => exact False.elim (missing (net j))
  | cons g gs ih =>
    by_cases seen : Av (insert (prod g) A) (O j)
    · have rev : Unary (O j) (prod g) := by
        rcases seen with c | ⟨b,hb,u,hu⟩
        · exact False.elim (missing (Or.inl c))
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · cases e : u false <;> cases t : u true
          · exact False.elim (missing (Or.inl ⟨false,fun x => by rw [hu]; cases prod g x <;> assumption⟩))
          · exact ⟨id,fun x => by rw [hu]; cases prod g x <;> simp [e,t]⟩
          · exact ⟨Bool.not,fun x => by rw [hu]; cases prod g x <;> simp [e,t]⟩
          · exact False.elim (missing (Or.inl ⟨true,fun x => by rw [hu]; cases prod g x <;> assumption⟩))
        · exact False.elim (missing (Or.inr ⟨_,hb,u,hu⟩))
      refine ⟨gs,by simp,net_lift _ ?_ net.2.2⟩
      intro f hf
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact av_unary (av_mem (Set.mem_insert _ _)) rev
      · exact av_weaken _ (av_mem hf)
    · obtain ⟨ts,h,rest⟩ := ih net.2.2 seen
      refine ⟨g :: ts,by simpa using h,av_weaken _ net.1,av_weaken _ net.2.1,?_⟩
      simpa only [Set.insert_comm (O j) (prod g)] using rest

abbrev TerminalRow {n m} (S : Fin m → Finset (Fin n)) (R : Finset (Fin n)) :=
  Row R (zone S R)

def flagged {n m} (S : Fin m → Finset (Fin n)) (R : Finset (Fin n)) (J : Finset (Fin m)) :
    Set (Sig (TerminalRow S R)) := inputs R (zone S R) ∪ output S '' (J : Set (Fin m))

theorem cut_labels {n m} {S : Fin m → Finset (Fin n)} {R : Finset (Fin n)}
    (linear : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (gs) (net : Net (inputs R (zone S R)) (output S) gs) (J : Finset (Fin m))
    (large : ∀ j ∈ J, 2 ≤ (S j ∩ R).card) :
    ∃ ts, ts.length + J.card ≤ gs.length ∧ Net (flagged S R J) (output S) ts := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨gs,by simp,by simpa [flagged] using net⟩
  | @insert j J fresh ih =>
    obtain ⟨ts,ht,nets⟩ := ih (fun k hk => large k (Finset.mem_insert_of_mem hk))
    have big := large j (Finset.mem_insert_self ..)
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (S j ∩ R).card by omega)
    obtain ⟨pj,pr⟩ := Finset.mem_inter.mp hp
    have missing : ¬ Av (flagged S R J) (output S j) := by
      rintro (⟨c,hc⟩ | ⟨f,hf,u,hu⟩)
      · have h := hc (zeroRow R (zone S R))
        have h' := hc (singleRow (zone S R) p pr)
        simp [zeroRow,singleRow,output,pj] at h h'
        grind
      · rcases hf with ⟨i,rfl⟩ | ⟨k,hk,rfl⟩
        · exact nonunary big ⟨u,hu⟩
        · have ne : j ≠ k := fun e => fresh (e ▸ hk)
          have ex : ∃ a ∈ S j ∩ R, a ∉ S k := by
            by_contra! allmem
            have sub : S j ∩ R ⊆ S j ∩ S k := fun a ha =>
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,allmem a ha⟩
            have := (Finset.card_le_card sub).trans (linear j k ne)
            omega
          obtain ⟨a,ha,nk⟩ := ex
          obtain ⟨aj,ar⟩ := Finset.mem_inter.mp ha
          have h := hu (zeroRow R (zone S R))
          have h' := hu (singleRow (zone S R) a ar)
          simp [zeroRow,singleRow,output,aj,nk] at h h'
          grind
    obtain ⟨us,lt,nu⟩ := cut_one j ts nets missing
    refine ⟨us,by rw [Finset.card_insert_of_notMem fresh]; omega,?_⟩
    have eq : flagged S R (insert j J) = insert (output S j) (flagged S R J) := by
      ext f
      simp [flagged]
    rwa [eq]

def Built {X} (w : X → List Bool) (d : ℕ) (f : Sig X) :=
  ∃ i < d, ∀ x, wire w i x = f x

def runG {X} (w : X → List Bool) (gs : List Gate) := fun x => wiresFrom gs (w x)

def Valid (gs : List Gate) := PEqualNP.MetaComplexity.FanInTwo (⟨gs,0⟩ : Circuit)

theorem run_append {X : Type} (w : X → List Bool) (a b : List Gate) :
    runG w (a ++ b) = runG (runG w a) b := by
  induction a generalizing w with
  | nil => rfl
  | cons g gs ih => exact ih (fun x => w x ++ [next w g x])

theorem valid_append {a b} (ha : Valid a) (hb : Valid b) : Valid (a ++ b) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact ha g h
  · exact hb g h

theorem built_keep {X} {w : X → List Bool} {d} (len : ∀ x, (w x).length = d)
    (gs : List Gate) {f} (h : Built w d f) : Built (runG w gs) (d + gs.length) f := by
  obtain ⟨i,hi,v⟩ := h
  refine ⟨i,by omega,fun x => ?_⟩
  exact (getD_wiresFrom _ _ _ (by rwa [len])).trans (v x)

theorem built_last {X} {w : X → List Bool} {d} (len : ∀ x, (w x).length = d) (g : Gate) :
    Built (runG w [g]) (d+1) (next w g) := by
  exact ⟨d,by omega,fun x => by simp [wire,runG,wiresFrom,← len x,next]⟩

theorem run_len {X} {w : X → List Bool} {d} (len : ∀ x, (w x).length = d) (gs : List Gate) :
    ∀ x, (runG w gs x).length = d + gs.length := by
  intro x
  simp [runG,length_wiresFrom,len]

def negGate (i : ℕ) : Gate := ⟨.not,[i]⟩

theorem make_neg {X} {w : X → List Bool} {d} (len : ∀ x, (w x).length = d)
    {f} (h : Built w d f) : ∃ i, Built (runG w [negGate i]) (d+1) (fun x => !(f x)) := by
  obtain ⟨i,_,v⟩ := h
  refine ⟨i,?_⟩
  have eq : next w (negGate i) = fun x => !(f x) := by funext x; simp [next,negGate,GateOp.eval,v]
  exact eq ▸ built_last len (negGate i)

theorem unary_forms (u : Bool → Bool) :
    (∃ c, ∀ b, u b = c) ∨ u = id ∨ u = Bool.not := by
  cases e : u false <;> cases h : u true
  · exact Or.inl ⟨false,fun b => by cases b <;> assumption⟩
  · exact Or.inr (Or.inl (by funext b; cases b <;> assumption))
  · exact Or.inr (Or.inr (by funext b; cases b <;> assumption))
  · exact Or.inl ⟨true,fun b => by cases b <;> assumption⟩

theorem cover {X} {w : X → List Bool} {d} {A : Set (Sig X)}
    (constants : ∀ c : Bool, Built w d (fun _ => c))
    (both : ∀ f ∈ A, Built w d f ∧ Built w d (fun x => !(f x))) :
    ∀ f, Av A f → Built w d f := by
  rintro f (⟨c,hc⟩ | ⟨b,hb,u,hu⟩)
  · exact (funext hc) ▸ constants c
  · rcases unary_forms u with ⟨c,hc⟩ | rfl | rfl
    · exact (funext (fun x => (hu x).trans (hc _))) ▸ constants c
    · exact (funext hu) ▸ (both b hb).1
    · exact (funext hu) ▸ (both b hb).2

theorem realize_net {X K} {O : K → Sig X} {A} (gs) (net : Net A O gs)
    {w : X → List Bool} {d} (len : ∀ x, (w x).length = d)
    (base : ∀ f, Av A f → Built w d f) :
    ∃ tail : List Gate, Valid tail ∧ tail.countP paid ≤ gs.length ∧
      ∀ j, Built (runG w tail) (d + tail.length) (O j) := by
  induction gs generalizing A w d with
  | nil =>
    refine ⟨[],?_,by simp,fun j => base _ (net j)⟩
    intro g hg
    cases hg
  | cons g gs ih =>
    obtain ⟨i,_,vi⟩ := base _ net.1
    obtain ⟨j,_,vj⟩ := base _ net.2.1
    let a : Gate := ⟨.and,[i,j]⟩
    have h : Built (runG w [a]) (d+1) (prod g) := by
      have eq : next w a = prod g := by funext x; simp [a,next,GateOp.eval,vi,vj,prod]
      exact eq ▸ built_last len a
    obtain ⟨k,hk⟩ := make_neg (run_len len [a]) h
    let pre := [a,negGate k]
    have plus : ∀ f, Av (insert (prod g) A) f → Built (runG w pre) (d+pre.length) f := by
      apply cover
      · intro c
        exact built_keep len pre (base _ (Or.inl ⟨c,fun _ => rfl⟩))
      · intro f hf
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact ⟨built_keep (run_len len [a]) [negGate k] h,hk⟩
        · exact ⟨built_keep len pre (base _ (av_mem hf)),
            built_keep len pre (base _ (av_unary (av_mem hf) ⟨Bool.not,fun _ => rfl⟩))⟩
    obtain ⟨tail,valid,cnt,ends⟩ := ih net.2.2 (run_len len pre) plus
    refine ⟨pre ++ tail,valid_append ?_ valid,?_,?_⟩
    · intro t ht
      simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl <;> simp [a,negGate]
    · simp [pre,a,negGate,paid,isNot]
      omega
    · simpa only [run_append,List.length_append,Nat.add_assoc] using ends

theorem realize {X K : Type} {d : ℕ} (row : X → Fin d → Bool)
    {A : Set (Sig X)} {O : K → Sig X} {gs} (net : Net A O gs)
    (raw : ∀ f ∈ A, ∃ i, ∀ x, row x i = f x) :
    ∃ (C : Circuit) (o : K → ℕ), PEqualNP.MetaComplexity.FanInTwo C ∧
      C.gates.countP paid ≤ gs.length ∧ ∀ k x,
        (C.wires (List.ofFn (row x))).getD (o k) false = O k x := by
  let w := fun x => List.ofFn (row x)
  let negs := List.ofFn (fun i : Fin d => negGate i.val)
  let pre : List Gate := (negs ++ [⟨.not,[]⟩]) ++ [negGate (d+d)]
  have len : ∀ x, (w x).length = d := fun _ => by simp [w]
  have count : pre.countP paid = 0 := by
    simp [pre,negs,List.countP_ofFn,negGate,paid,isNot]
  have valid : Valid pre := by
    intro g hg
    change g ∈ pre at hg
    simp only [pre,negs,List.mem_append,List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with (⟨i,rfl⟩ | rfl) | rfl <;> simp [negGate]
  have avail (i : Fin d) : Built (runG w pre) (d+pre.length) (fun x => row x i) :=
    built_keep len pre ⟨i,i.isLt,fun x => by simp [wire,w]⟩
  have inv (i : Fin d) : Built (runG w pre) (d+pre.length) (fun x => !(row x i)) := by
    refine ⟨d+i,by simp [pre,negs]; omega,fun x => ?_⟩
    let C : Circuit := ⟨pre,0⟩
    have h := gate_value C (row x) i (negGate i)
      (by simp [C,pre,negs,List.getElem?_append,i.isLt])
    have hi : i.val < d+i.val := by omega
    have eq : (C.wires (List.ofFn (row x))).getD i false = row x i := by
      change (wiresFrom pre _).getD _ _ = _
      rw [getD_wiresFrom _ _ _ (by simp)]
      simp
    change (C.wires (List.ofFn (row x))).getD (d+i) false = _
    rw [h]
    simp only [negGate, List.map_cons,List.map_nil,ite_eq_left hi,GateOp.eval,List.headD_cons,eq]
  have t : Built (runG w (negs ++ [⟨.not,[]⟩])) (d+negs.length+1) (fun _ => true) := by
    rw [run_append]
    exact built_last (run_len len negs) ⟨.not,[]⟩
  have consts (b : Bool) : Built (runG w pre) (d+pre.length) (fun _ => b) := by
    cases b
    · refine ⟨d+d+1,by simp [pre,negs]; omega,fun x => ?_⟩
      have sz : (runG w (negs ++ [⟨.not,[]⟩]) x).length = d+d+1 := by
        simp [runG,length_wiresFrom,negs,len,Nat.add_assoc]
      have ht : wire (runG w (negs ++ [⟨.not,[]⟩])) (d+d) x = true := by
        rw [run_append]
        have sz' : (runG w negs x).length = d+d := by simp [runG,length_wiresFrom,negs,len]
        simp [wire,runG,wiresFrom,← sz',GateOp.eval]
      rw [show pre = (negs ++ [⟨.not,[]⟩]) ++ [negGate (d+d)] from rfl,run_append]
      change ((runG w (negs ++ [⟨.not,[]⟩]) x) ++ [!(wire (runG w (negs ++ [⟨.not,[]⟩])) (d+d) x)]).getD (d+d+1) false = false
      rw [ht,← sz]
      simp
    · have h := built_keep (run_len len (negs ++ [⟨.not,[]⟩])) [negGate (d+d)] (f := fun _ => true)
          (by simpa [Nat.add_assoc] using t)
      unfold pre
      rw [run_append]
      simpa only [List.length_append,Nat.add_assoc] using h
  obtain ⟨tail,fan,cnt,ends⟩ := realize_net _ net (run_len len pre) (cover consts (fun f hf => by
    obtain ⟨i,hi⟩ := raw f hf
    rw [← funext hi]
    exact ⟨avail i,inv i⟩))
  choose o _ ho using ends
  exact ⟨⟨pre ++ tail,0⟩,o,valid_append valid fan,by simpa [count] using cnt,fun k x => by
    change wire (runG w (pre ++ tail)) (o k) x = _
    rw [run_append]
    exact ho k x⟩

section

variable {n m : ℕ}

def Allowed (S : Fin m → Finset (Fin n)) (R U : Finset (Fin n)) :=
  ∀ (x : Fin n) (i j : Fin m), x ∉ R → i ≠ j → x ∈ S i → x ∈ S j →
    ¬ ((S i ∩ U).Nonempty ∧ (S j ∩ U).Nonempty)

theorem allowed_sub {S : Fin m → Finset (Fin n)} {R U V} (h : Allowed S R V)
    (sub : U ⊆ V) : Allowed S R U := by
  rintro x i j hx ne hi hj ⟨a,b⟩
  exact h x i j hx ne hi hj ⟨a.mono (Finset.inter_subset_inter_left sub),
    b.mono (Finset.inter_subset_inter_left sub)⟩

def legalRow {S : Fin m → Finset (Fin n)} {R U} (sub : U ⊆ R) (h : Allowed S R U) :
    TerminalRow S R := by
  refine ⟨U,sub,?_⟩
  rintro a ha b hb _ ⟨x,hx,i,j,ne,hi,hj,ai,bj⟩
  exact h x i j hx ne hi hj ⟨⟨a,Finset.mem_inter.mpr ⟨ai,(Finset.mem_inter.mp ha).1⟩⟩,
    ⟨b,Finset.mem_inter.mpr ⟨bj,(Finset.mem_inter.mp hb).1⟩⟩⟩

def enc (S : Fin m → Finset (Fin n)) (J : Finset (Fin m)) (U : Finset (Fin n)) :
    Fin (m+n) → Bool :=
  Fin.addCases (fun j => decide (j ∈ J ∧ (S j ∩ U).Nonempty)) (fun p => decide (p ∈ U))

theorem output_hit {S : Fin m → Finset (Fin n)} {R} (j) (x : TerminalRow S R) :
    output S j x = decide ((S j ∩ x.val).Nonempty) := by
  apply Bool.eq_iff_iff.mpr
  simp [output,Finset.Nonempty,Finset.mem_inter]

theorem realize_cut {S : Fin m → Finset (Fin n)} {R J} {gs}
    (net : Net (flagged S R J) (output S) gs) :
    ∃ (C : Circuit) (o : Fin m → ℕ), PEqualNP.MetaComplexity.FanInTwo C ∧
      C.gates.countP paid ≤ gs.length ∧ ∀ U, U ⊆ R → Allowed S R U → ∀ j,
      (C.wires (List.ofFn (enc S J U))).getD (o j) false = decide ((S j ∩ U).Nonempty) := by
  let row := fun x : TerminalRow S R => enc S J x.val
  obtain ⟨C,o,fan,cost,works⟩ := realize row net (by
    rintro f (⟨i,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact ⟨Fin.natAdd m i,fun _ => Fin.addCases_right _⟩
    · refine ⟨Fin.castAdd n j,fun x => ?_⟩
      change j ∈ J at hj
      simp [row,enc,hj,output_hit])
  refine ⟨C,o,fan,cost,fun U sub ok j => ?_⟩
  exact (works j (legalRow sub ok)).trans (output_hit j _)

def Agree (S : Fin m → Finset (Fin n)) (J : Finset (Fin m)) (A B : Finset (Fin n)) :=
  ∀ j ∈ J, (S j ∩ A).Nonempty ↔ (S j ∩ B).Nonempty

theorem flag_eq {S : Fin m → Finset (Fin n)} {J U V} (h : Agree S J U V) (i : Fin m) :
    enc S J U (Fin.castAdd n i) = enc S J V (Fin.castAdd n i) := by
  by_cases hi : i ∈ J
  · simp [enc,hi,h i hi]
  · simp [enc,hi]

theorem flag_ne (i : Fin m) (p : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m p := by
  intro eq
  have h := congrArg Fin.val eq
  simp at h
  omega

theorem enc_one {S : Fin m → Finset (Fin n)} {J U V} {p : Fin n}
    (h : Agree S J U V) (rest : ∀ i, i ≠ p → (i ∈ U ↔ i ∈ V)) :
    Function.update (enc S J U) (Fin.natAdd m p) (decide (p ∈ V)) = enc S J V := by
  funext i
  induction i using Fin.addCases with
  | left j => simpa only [Function.update_of_ne (flag_ne j p)] using flag_eq h j
  | right j =>
    by_cases e : j = p
    · subst j
      simp [enc]
    · simp [Function.update_of_ne ((Fin.natAdd_inj m).not.mpr e),enc,rest j e]

theorem enc_two {S : Fin m → Finset (Fin n)} {J U V} {p q : Fin n} (ne : p ≠ q)
    (h : Agree S J U V) (rest : ∀ i, i ≠ p → i ≠ q → (i ∈ U ↔ i ∈ V)) :
    Function.update (Function.update (enc S J U) (Fin.natAdd m p) (decide (p ∈ V)))
        (Fin.natAdd m q) (decide (q ∈ V)) = enc S J V := by
  funext i
  induction i using Fin.addCases with
  | left j => simpa only [Function.update_of_ne (flag_ne j p),Function.update_of_ne (flag_ne j q)]
                using flag_eq h j
  | right j =>
    by_cases ep : j = p
    · subst j
      simp [Function.update_of_ne ((Fin.natAdd_inj m).not.mpr ne),enc]
    by_cases eq : j = q
    · subst j
      simp [enc]
    · simp [Function.update_of_ne ((Fin.natAdd_inj m).not.mpr ep),
        Function.update_of_ne ((Fin.natAdd_inj m).not.mpr eq),enc,rest j ep eq]

def deg (S : Fin m → Finset (Fin n)) (B : Finset (Fin m)) (p : Fin n) :=
  (B.filter (fun i => p ∈ S i)).card

def One (S : Fin m → Finset (Fin n)) (R : Finset (Fin n)) (J B : Finset (Fin m)) :=
  ∀ p ∈ R, 1 ≤ deg S B p → ∃ U : Finset (Fin n), U ⊆ R ∧ p ∉ U ∧
    Allowed S R (insert p U) ∧ (∀ j ∈ J, (S j ∩ U).Nonempty ∨ p ∉ S j) ∧
    min 2 (deg S B p) ≤ (B.filter (fun i => p ∈ S i ∧ ¬ (S i ∩ U).Nonempty)).card

def Diff (S : Fin m → Finset (Fin n)) (B : Finset (Fin m)) (U V : Finset (Fin n)) :=
  ∃ i ∈ B, ¬ ((S i ∩ U).Nonempty ↔ (S i ∩ V).Nonempty)

def Two (S : Fin m → Finset (Fin n)) (R : Finset (Fin n)) (J B : Finset (Fin m)) :=
  ∀ p ∈ R, ∀ q ∈ R, p ≠ q → 2 ≤ deg S B p → 2 ≤ deg S B q →
    ∃ U D1 D2 D3 : Finset (Fin n), U ⊆ R ∧ p ∉ U ∧ q ∉ U ∧
      D1 ⊆ {p,q} ∧ D2 ⊆ {p,q} ∧ D3 ⊆ {p,q} ∧
      Allowed S R (U ∪ D1) ∧ Allowed S R (U ∪ D2) ∧ Allowed S R (U ∪ D3) ∧
      (∀ j ∈ J, ((S j ∩ (U ∪ D1)).Nonempty ↔ (S j ∩ (U ∪ D2)).Nonempty) ∧
        ((S j ∩ (U ∪ D1)).Nonempty ↔ (S j ∩ (U ∪ D3)).Nonempty)) ∧
      Diff S B (U ∪ D1) (U ∪ D2) ∧ Diff S B (U ∪ D1) (U ∪ D3) ∧ Diff S B (U ∪ D2) (U ∪ D3)

def Change (F : (Fin (m+n) → Bool) → Fin m → Bool) (p : Fin n) (j : Fin m) :=
  ∃ x, F (Function.update x (Fin.natAdd m p) false) j ≠ F (Function.update x (Fin.natAdd m p) true) j

theorem one_witness {S : Fin m → Finset (Fin n)} {R J B}
    {F : (Fin (m+n) → Bool) → Fin m → Bool}
    (spec : ∀ U, U ⊆ R → Allowed S R U → ∀ j, F (enc S J U) j = decide ((S j ∩ U).Nonempty))
    (one : One S R J B) (p : Fin n) (pr : p ∈ R) (dp : 1 ≤ deg S B p) :
    ∃ L ⊆ B, min 2 (deg S B p) ≤ L.card ∧ ∀ j ∈ L, Change F p j := by
  obtain ⟨U,sub,pu,ok,guard,num⟩ := one p pr dp
  have a : Agree S J U (insert p U) := by
    intro j hj
    constructor
    · exact Finset.Nonempty.mono (Finset.inter_subset_inter_left (Finset.subset_insert ..))
    · rintro ⟨i,hi⟩
      obtain ⟨ij,hu⟩ := Finset.mem_inter.mp hi
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact (guard j hj).resolve_right (fun h => h ij)
      · exact ⟨i,Finset.mem_inter.mpr ⟨ij,hu⟩⟩
  have off := enc_one (p := p) (S := S) (J := J) (U := U) (V := U)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have on := enc_one a (p := p) (fun i hi => by simp [hi])
  simp only [pu,decide_false] at off
  simp only [Finset.mem_insert_self,decide_true] at on
  refine ⟨_,Finset.filter_subset ..,num,?_⟩
  intro j hj
  obtain ⟨pj,miss⟩ := (Finset.mem_filter.mp hj).2
  have hit : (S j ∩ insert p U).Nonempty := ⟨p,Finset.mem_inter.mpr ⟨pj,by simp⟩⟩
  exact ⟨enc S J U,by rw [off,on,spec _ sub (allowed_sub ok (Finset.subset_insert ..)),
    spec _ (Finset.insert_subset pr sub) ok]; simp [miss,hit]⟩

def three {d k : ℕ} (F : (Fin d → Bool) → Fin k → Bool) (i j : Fin d) : Prop :=
  ∃ (x : Fin d → Bool) (a b c e f g : Bool),
    (∃ w, F (Function.update (Function.update x i a) j b) w ≠
      F (Function.update (Function.update x i c) j e) w) ∧
    (∃ w, F (Function.update (Function.update x i a) j b) w ≠
      F (Function.update (Function.update x i f) j g) w) ∧
    ∃ w, F (Function.update (Function.update x i c) j e) w ≠
      F (Function.update (Function.update x i f) j g) w

theorem two_witness {S : Fin m → Finset (Fin n)} {R J B}
    {F : (Fin (m+n) → Bool) → Fin m → Bool}
    (spec : ∀ U, U ⊆ R → Allowed S R U → ∀ j, F (enc S J U) j = decide ((S j ∩ U).Nonempty))
    (two : Two S R J B) {p q : Fin n} (pr : p ∈ R) (qr : q ∈ R) (ne : p ≠ q)
    (dp : 2 ≤ deg S B p) (dq : 2 ≤ deg S B q) :
    three (fun x i => F x (B.equivFin.symm i).val) (Fin.natAdd m p) (Fin.natAdd m q) := by
  obtain ⟨U,D,E,G,sub,_,_,ds,es,gs,od,oe,og,same,de,dg,eg⟩ := two p pr q qr ne dp dq
  let x := enc S J (U ∪ D)
  let test := fun V : Finset (Fin n) =>
    Function.update (Function.update x (Fin.natAdd m p) (decide (p ∈ U ∪ V)))
      (Fin.natAdd m q) (decide (q ∈ U ∪ V))
  have pairsub : ({p,q} : Finset (Fin n)) ⊆ R := Finset.insert_subset pr (Finset.singleton_subset_iff.mpr qr)
  have eval (V : Finset (Fin n)) (sv : V ⊆ {p,q}) (ok : Allowed S R (U ∪ V))
      (flags : Agree S J (U ∪ D) (U ∪ V)) (j : Fin m) :
      F (test V) j = decide ((S j ∩ (U ∪ V)).Nonempty) := by
    have e : test V = enc S J (U ∪ V) := by
      apply enc_two ne flags
      intro i ip iq
      have h : i ∉ ({p,q} : Finset (Fin n)) := by simp [ip,iq]
      have nd : i ∉ D := fun e => h (ds e)
      have nv : i ∉ V := fun e => h (sv e)
      simp [nd,nv]
    rw [e,spec _ (Finset.union_subset sub (sv.trans pairsub)) ok]
  have vd := eval D ds od (fun _ _ => Iff.rfl)
  have ve := eval E es oe (fun j hj => (same j hj).1)
  have vg := eval G gs og (fun j hj => (same j hj).2)
  have apart (V W : Finset (Fin n))
      (v : ∀ j, F (test V) j = decide ((S j ∩ (U ∪ V)).Nonempty))
      (w : ∀ j, F (test W) j = decide ((S j ∩ (U ∪ W)).Nonempty))
      (diff : Diff S B (U ∪ V) (U ∪ W)) :
      ∃ i : Fin B.card, F (test V) (B.equivFin.symm i).val ≠ F (test W) (B.equivFin.symm i).val := by
    obtain ⟨j,hj,nj⟩ := diff
    refine ⟨B.equivFin ⟨j,hj⟩,?_⟩
    simpa [v,w] using nj
  exact ⟨x,_,_,_,_,_,_,apart D E vd ve de,apart D G vd vg dg,apart E G ve vg eg⟩

theorem branch_floor {S : Fin m → Finset (Fin n)} {R J B}
    (C : Circuit) (o : Fin m → ℕ) (fan : PEqualNP.MetaComplexity.FanInTwo C)
    (spec : ∀ U, U ⊆ R → Allowed S R U → ∀ j,
      (C.wires (List.ofFn (enc S J U))).getD (o j) false = decide ((S j ∩ U).Nonempty))
    (one : One S R J B) (two : Two S R J B) :
    (∑ p ∈ R, min 2 (deg S B p)) ≤ C.gates.countP paid + B.card := by
  classical
  let F := fun (x : Fin (m+n) → Bool) (i : Fin m) => (C.wires (List.ofFn x)).getD (o i) false
  let emb : Fin n → Fin (m+n) := Fin.natAdd m
  let pts (k : ℕ) := R.filter (fun p => k ≤ deg S B p)
  let out := fun i : Fin B.card => o (B.equivFin.symm i).val
  have inj : Function.Injective emb := Fin.natAdd_injective _ _
  have bound := PEqualNP.Outside.L_meta_139093_aux.threevec (m+n) B.card C out
    ((pts 1).image emb) ((pts 2).image emb) fan ?_ ?_ ?_
  · rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj] at bound
    have eq : (∑ p ∈ R, min 2 (deg S B p)) = (pts 1).card + (pts 2).card := by
      simp only [pts,Finset.card_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> omega
    have cnt := paid_count C.gates
    change C.gates.countP paid + PEqualNP.NotBracket.notCount C = C.size at cnt
    omega
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨pr,dp⟩ := Finset.mem_filter.mp hp
    obtain ⟨L,sub,num,h⟩ := one_witness (F := F) spec one p pr dp
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
    refine ⟨B.equivFin ⟨j,sub hj⟩,?_⟩
    simpa only [out,Equiv.symm_apply_apply,Change,F,emb] using h j hj
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨pr,dp⟩ := Finset.mem_filter.mp hp
    obtain ⟨L,sub,num,h⟩ := one_witness (F := F) spec one p pr (by omega)
    obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp (show 1 < L.card by omega)
    refine ⟨B.equivFin ⟨j,sub hj⟩,B.equivFin ⟨k,sub hk⟩,?_,?_,?_⟩
    · exact fun eq => ne (congrArg Subtype.val (B.equivFin.injective eq))
    · simpa only [out,Equiv.symm_apply_apply,Change,F,emb] using h j hj
    · simpa only [out,Equiv.symm_apply_apply,Change,F,emb] using h k hk
  · intro i hi j hj ne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨pr,dp⟩ := Finset.mem_filter.mp hp
    obtain ⟨qr,dq⟩ := Finset.mem_filter.mp hq
    exact two_witness (F := F) spec two pr qr (fun e => ne (congrArg emb e)) dp dq

end

end PEqualNP.Outside.L_meta_139093_aux


namespace PEqualNP.Outside.L_meta_139093_aux

theorem core :
    ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)) (R : Finset (Fin n)) (J B : Finset (Fin m)),
      (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) →
      (∀ x : Fin n, x ∉ R → (Finset.univ.filter (fun i : Fin m => x ∈ S i ∧ 2 ≤ (S i).card)).card ≤ 2) →
      Disjoint J B →
      (∀ j ∈ J, 2 ≤ (S j ∩ R).card) →
      (∀ p ∈ R, 1 ≤ (B.filter (fun i : Fin m => p ∈ S i)).card →
        ∃ U : Finset (Fin n), U ⊆ R ∧ p ∉ U ∧
          (∀ (x : Fin n) (i j : Fin m), x ∉ R → i ≠ j → x ∈ S i → x ∈ S j → ¬ ((S i ∩ insert p U).Nonempty ∧ (S j ∩ insert p U).Nonempty)) ∧
          (∀ j ∈ J, (S j ∩ U).Nonempty ∨ p ∉ S j) ∧
          min 2 (B.filter (fun i : Fin m => p ∈ S i)).card ≤ (B.filter (fun i : Fin m => p ∈ S i ∧ ¬ (S i ∩ U).Nonempty)).card) →
      (∀ p ∈ R, ∀ q ∈ R, p ≠ q →
        2 ≤ (B.filter (fun i : Fin m => p ∈ S i)).card → 2 ≤ (B.filter (fun i : Fin m => q ∈ S i)).card →
        ∃ U D1 D2 D3 : Finset (Fin n), U ⊆ R ∧ p ∉ U ∧ q ∉ U ∧
          D1 ⊆ {p, q} ∧ D2 ⊆ {p, q} ∧ D3 ⊆ {p, q} ∧
          (∀ (x : Fin n) (i j : Fin m), x ∉ R → i ≠ j → x ∈ S i → x ∈ S j → ¬ ((S i ∩ (U ∪ D1)).Nonempty ∧ (S j ∩ (U ∪ D1)).Nonempty)) ∧
          (∀ (x : Fin n) (i j : Fin m), x ∉ R → i ≠ j → x ∈ S i → x ∈ S j → ¬ ((S i ∩ (U ∪ D2)).Nonempty ∧ (S j ∩ (U ∪ D2)).Nonempty)) ∧
          (∀ (x : Fin n) (i j : Fin m), x ∉ R → i ≠ j → x ∈ S i → x ∈ S j → ¬ ((S i ∩ (U ∪ D3)).Nonempty ∧ (S j ∩ (U ∪ D3)).Nonempty)) ∧
          (∀ j ∈ J, ((S j ∩ (U ∪ D1)).Nonempty ↔ (S j ∩ (U ∪ D2)).Nonempty) ∧ ((S j ∩ (U ∪ D1)).Nonempty ↔ (S j ∩ (U ∪ D3)).Nonempty)) ∧
          (∃ i ∈ B, ¬ ((S i ∩ (U ∪ D1)).Nonempty ↔ (S i ∩ (U ∪ D2)).Nonempty)) ∧
          (∃ i ∈ B, ¬ ((S i ∩ (U ∪ D1)).Nonempty ↔ (S i ∩ (U ∪ D3)).Nonempty)) ∧
          (∃ i ∈ B, ¬ ((S i ∩ (U ∪ D2)).Nonempty ↔ (S i ∩ (U ∪ D3)).Nonempty))) →
      ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ),
      (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) →
      (∑ w : Fin m, ((S w).card - 1)) + J.card + (∑ p ∈ R, min 2 (B.filter (fun i : Fin m => p ∈ S i)).card) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + (∑ w : Fin m, ((S w ∩ R).card - 1)) + B.card := by
  intro n m S R J B linear low _ large one two gates out fan works
  obtain ⟨gs,net,elim⟩ := PEqualNP.Outside.L_meta_139093_aux.circuit_proj n m S R linear low gates out fan works
  obtain ⟨ts,cuts,net'⟩ := PEqualNP.Outside.L_meta_139093_aux.cut_labels linear gs net J large
  obtain ⟨C,o,fit,size,spec⟩ := PEqualNP.Outside.L_meta_139093_aux.realize_cut net'
  have floor := PEqualNP.Outside.L_meta_139093_aux.branch_floor C o fit spec one two
  unfold PEqualNP.Outside.L_meta_139093_aux.deg at floor
  unfold PEqualNP.Outside.L_meta_139093_aux.cost at elim
  omega

def dset {n : ℕ} (p q : Fin n) (s : Bool × Bool) : Finset (Fin n) :=
  (if s.1 then {p} else ∅) ∪ (if s.2 then {q} else ∅)

theorem dset_sub {n : ℕ} (p q : Fin n) (s : Bool × Bool) : dset p q s ⊆ {p, q} := by
  rcases s with ⟨s1, s2⟩
  intro x hx
  cases s1 <;> cases s2 <;> simp [dset] at hx ⊢ <;> tauto

theorem set_eq {n : ℕ} (U : Finset (Fin n)) (p q : Fin n) (s : Bool × Bool) :
    (if s.1 then insert p U else U) ∪ (if s.2 then {q} else ∅) = U ∪ dset p q s := by
  rcases s with ⟨s1, s2⟩
  ext x
  cases s1 <;> cases s2 <;> simp [dset]

theorem allow_bridge {n m : ℕ} (S : Fin m → Finset (Fin n)) (R U : Finset (Fin n))
    (h : ∀ p : Fin n, p ∉ R → ((Finset.univ : Finset (Fin m)).filter
      (fun i => p ∈ S i ∧ decide ((S i ∩ U).Nonempty) = true)).card ≤ 1) :
    ∀ (x : Fin n) (i j : Fin m), x ∉ R → i ≠ j → x ∈ S i → x ∈ S j →
      ¬ ((S i ∩ U).Nonempty ∧ (S j ∩ U).Nonempty) := by
  intro x i j hx hij hi hj hboth
  have e := Finset.card_le_one.mp (h x hx) i (by simp [hi, hboth.1]) j (by simp [hj, hboth.2])
  exact hij e

end PEqualNP.Outside.L_meta_139093_aux

theorem PEqualNP.Outside.L_meta_139093 : 
∀ (n m : ℕ) (S : Fin m → Finset (Fin n))
  (R : Finset (Fin n)) (J B : Finset (Fin m)),
  let hit : Finset (Fin n) → Fin m → Bool :=
    fun U i => decide ((S i ∩ U).Nonempty)
  let allowed : Finset (Fin n) → Prop :=
    fun U => U ⊆ R ∧ ∀ p : Fin n, p ∉ R →
      ((Finset.univ : Finset (Fin m)).filter
        (fun i => p ∈ S i ∧ hit U i = true)).card ≤ 1
  let d : Fin n → ℕ :=
    fun p => (B.filter (fun i => p ∈ S i)).card
  let setting : Finset (Fin n) → Fin n → Fin n → Bool × Bool → Finset (Fin n) :=
    fun U p q s => (if s.1 then insert p U else U) ∪ (if s.2 then {q} else ∅)
  let price : (Fin m → Finset (Fin n)) → ℕ :=
    fun F => ∑ i, ((F i).card - 1)
  (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) →
  (∀ p : Fin n, p ∉ R →
    ((Finset.univ : Finset (Fin m)).filter
      (fun i => p ∈ S i ∧ 2 ≤ (S i).card)).card ≤ 2) →
  Disjoint J B →
  (∀ i ∈ J, 2 ≤ (S i ∩ R).card) →
  (∀ p ∈ R, 1 ≤ d p →
    ∃ U : Finset (Fin n), p ∉ U ∧ allowed U ∧ allowed (insert p U) ∧
      (∀ i ∈ J, p ∈ S i → hit U i = true) ∧
      min 2 (d p) ≤ (B.filter (fun i => p ∈ S i ∧ hit U i = false)).card) →
  (∀ p ∈ R, ∀ q ∈ R, p ≠ q → 2 ≤ d p → 2 ≤ d q →
    ∃ U : Finset (Fin n), ∃ T : Finset (Bool × Bool),
      p ∉ U ∧ q ∉ U ∧ allowed U ∧ T.card = 3 ∧
      (∀ t ∈ T, allowed (setting U p q t)) ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ i ∈ J,
        hit (setting U p q a) i = hit (setting U p q b) i) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ i ∈ B,
        hit (setting U p q a) i ≠ hit (setting U p q b) i)) →
  ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ),
    (∀ g ∈ gs, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
    (∀ (w : Fin m) (x : Fin n → Bool),
      PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, out w⟩ (List.ofFn x) =
        decide (∃ v ∈ S w, x v = true)) →
    price S + J.card + R.sum (fun p => min 2 (d p)) +
      PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤
      gs.length + price (fun i => S i ∩ R) + B.card := by
  intro n m S R J B hit allowed d setting price hlin hlow hdisj hJ h1 h2 gs out hg spec
  refine PEqualNP.Outside.L_meta_139093_aux.core n m S R J B hlin hlow hdisj hJ ?_ ?_ gs out hg spec
  · intro p hp hd
    obtain ⟨U, hpU, hU, hUp, hJ', hcnt⟩ := h1 p hp hd
    refine ⟨U, hU.1, hpU, PEqualNP.Outside.L_meta_139093_aux.allow_bridge S R (insert p U) hUp.2, ?_, ?_⟩
    · intro j hj
      by_cases hpj : p ∈ S j
      · exact Or.inl (of_decide_eq_true (hJ' j hj hpj))
      · exact Or.inr hpj
    · refine le_trans hcnt (Finset.card_le_card ?_)
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.1, of_decide_eq_false hi.2.2⟩
  · intro p hp q hq hpq hdp hdq
    obtain ⟨U, T, hpU, hqU, hU, hT, hall, hJs, hBs⟩ := h2 p hp q hq hpq hdp hdq
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
    have ma : a ∈ ({a, b, c} : Finset (Bool × Bool)) := by simp
    have mb : b ∈ ({a, b, c} : Finset (Bool × Bool)) := by simp
    have mc : c ∈ ({a, b, c} : Finset (Bool × Bool)) := by simp
    have ea := PEqualNP.Outside.L_meta_139093_aux.set_eq U p q a
    have eb := PEqualNP.Outside.L_meta_139093_aux.set_eq U p q b
    have ec := PEqualNP.Outside.L_meta_139093_aux.set_eq U p q c
    refine ⟨U, PEqualNP.Outside.L_meta_139093_aux.dset p q a, PEqualNP.Outside.L_meta_139093_aux.dset p q b,
      PEqualNP.Outside.L_meta_139093_aux.dset p q c, hU.1, hpU, hqU,
      PEqualNP.Outside.L_meta_139093_aux.dset_sub p q a, PEqualNP.Outside.L_meta_139093_aux.dset_sub p q b,
      PEqualNP.Outside.L_meta_139093_aux.dset_sub p q c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← ea]
      exact PEqualNP.Outside.L_meta_139093_aux.allow_bridge S R _ (hall a ma).2
    · rw [← eb]
      exact PEqualNP.Outside.L_meta_139093_aux.allow_bridge S R _ (hall b mb).2
    · rw [← ec]
      exact PEqualNP.Outside.L_meta_139093_aux.allow_bridge S R _ (hall c mc).2
    · intro j hj
      rw [← ea, ← eb, ← ec]
      exact ⟨decide_eq_decide.mp (hJs a ma b mb j hj), decide_eq_decide.mp (hJs a ma c mc j hj)⟩
    · obtain ⟨i, hi, hne⟩ := hBs a ma b mb hab
      rw [← ea, ← eb]
      exact ⟨i, hi, fun hiff => hne (decide_eq_decide.mpr hiff)⟩
    · obtain ⟨i, hi, hne⟩ := hBs a ma c mc hac
      rw [← ea, ← ec]
      exact ⟨i, hi, fun hiff => hne (decide_eq_decide.mpr hiff)⟩
    · obtain ⟨i, hi, hne⟩ := hBs b mb c mc hbc
      rw [← eb, ← ec]
      exact ⟨i, hi, fun hiff => hne (decide_eq_decide.mpr hiff)⟩
