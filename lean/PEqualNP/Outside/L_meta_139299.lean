import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree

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
      value C o x (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C j) = f x j := by
    rw [out_value]
    exact out x j
  have reachesRaw (i : Fin d) (j : Fin q) (row : Fin d → Bool)
      (different : f (Function.update row i false) j ≠ f (Function.update row i true) j) :
      ReflTransGen (raw C o) (inp d q C i) (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C j) := by
    let x := Function.update row i false
    let y := Function.update row i true
    have diff : value C o x (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C j) ≠
        value C o y (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C j) := by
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
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C j) ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C k) := by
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
      val x (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C j) = f x j := by
    have hal : (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C j).val < d ∨
        alive C o (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C j) := Or.inr (out_always_alive C o j)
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
      ∃ a b c : Fin 4, (fun e : Fin q => val (rows a) (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C e)) ≠ (fun e : Fin q => val (rows b) (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C e)) ∧
        (fun e : Fin q => val (rows a) (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C e)) ≠ (fun e : Fin q => val (rows c) (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C e)) ∧
        (fun e : Fin q => val (rows b) (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C e)) ≠ (fun e : Fin q => val (rows c) (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C e)) := by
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
      (PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.out d q C)
      (out_inj d q C) (fun j b => from_out_impossible j b) T reach val input localStep separated
  have h := enoughSlots C o legal A T inputAlive label injective (by
    intro i hi
    obtain ⟨a, b, ra, rb, ne⟩ := branches i hi
    exact ⟨a, b, ne, ra, rb⟩)
  exact h

theorem bits_pick : ∀ a b : Bool, ∃ c : Fin 4, c.val.testBit 0 = a ∧ c.val.testBit 1 = b := by
  decide

end PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree


namespace PEqualNP.Outside.L_meta_139299_aux

theorem L_lib_tmpthree : ∀ (d q : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → ℕ) (A T : Finset (Fin d)), PEqualNP.MetaComplexity.FanInTwo C → (∀ i ∈ A, ∃ (j : Fin q) (x : Fin d → Bool), (C.wires (List.ofFn (Function.update x i false))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update x i true))).getD (o j) false) → (∀ i ∈ T, ∃ j k : Fin q, j ≠ k ∧ (∃ x : Fin d → Bool, (C.wires (List.ofFn (Function.update x i false))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update x i true))).getD (o j) false) ∧ (∃ x : Fin d → Bool, (C.wires (List.ofFn (Function.update x i false))).getD (o k) false ≠ (C.wires (List.ofFn (Function.update x i true))).getD (o k) false)) → (∀ i ∈ T, ∀ i' ∈ T, i ≠ i' → ∃ (x : Fin d → Bool) (a1 b1 a2 b2 a3 b3 : Bool), (∃ j : Fin q, (C.wires (List.ofFn (Function.update (Function.update x i a1) i' b1))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update (Function.update x i a2) i' b2))).getD (o j) false) ∧ (∃ j : Fin q, (C.wires (List.ofFn (Function.update (Function.update x i a1) i' b1))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update (Function.update x i a3) i' b3))).getD (o j) false) ∧ (∃ j : Fin q, (C.wires (List.ofFn (Function.update (Function.update x i a2) i' b2))).getD (o j) false ≠ (C.wires (List.ofFn (Function.update (Function.update x i a3) i' b3))).getD (o j) false)) → A.card + T.card + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  intro d q C o A T fan h1 h2 h3
  refine PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.floor3 d q (fun x j => (C.wires (List.ofFn x)).getD (o j) false) C o fan
    (fun _ _ => rfl) A T h1 h2 ?_
  intro i hi i' hi' hne
  obtain ⟨x, a1, b1, a2, b2, a3, b3, ⟨j12, h12⟩, ⟨j13, h13⟩, ⟨j23, h23⟩⟩ := h3 i hi i' hi' hne
  obtain ⟨c1, e1, f1⟩ := PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.bits_pick a1 b1
  obtain ⟨c2, e2, f2⟩ := PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.bits_pick a2 b2
  obtain ⟨c3, e3, f3⟩ := PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.bits_pick a3 b3
  refine ⟨x, c1, c2, c3, ?_, ?_, ?_⟩
  · intro same
    apply h12
    have := congrFun same j12
    simpa only [PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.pairInput, e1, f1, e2, f2] using this
  · intro same
    apply h13
    have := congrFun same j13
    simpa only [PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.pairInput, e1, f1, e3, f3] using this
  · intro same
    apply h23
    have := congrFun same j23
    simpa only [PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree.pairInput, e2, f2, e3, f3] using this

end PEqualNP.Outside.L_meta_139299_aux

namespace PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums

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
      value C o x (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C j) = f x j := by
    rw [out_value]
    exact out x j
  have reachesRaw (i : Fin d) (j : Fin q) (row : Fin d → Bool)
      (different : f (Function.update row i false) j ≠ f (Function.update row i true) j) :
      ReflTransGen (raw C o) (inp d q C i) (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C j) := by
    let x := Function.update row i false
    let y := Function.update row i true
    have diff : value C o x (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C j) ≠
        value C o y (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C j) := by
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
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C j) ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C k) := by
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
      val x (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C j) = f x j := by
    have hal : (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C j).val < d ∨
        alive C o (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C j) := Or.inr (out_always_alive C o j)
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
      Function.Injective (fun a => fun e : Fin q => val (rows a) (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C e)) := by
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
      (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.out d q C)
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

end PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums


namespace PEqualNP.Outside.L_meta_139299_aux

theorem L_meta_tmpsums : (∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (∑ p : Fin n, min 2 (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + m ∧ ((∀ p : Fin n, (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card ≤ 2) → (∀ w : Fin m, (S w).Nonempty) → (∑ w : Fin m, ((S w).card - 1)) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length)) ∧ (∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ w : Fin m, (S w).Nonempty) → ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧ gates.length = ∑ w : Fin m, ((S w).card - 1) ∧ ∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) := by
  refine ⟨?_, ?_⟩
  · intro n m S hpair gates out hg spec
    have fan : PEqualNP.MetaComplexity.FanInTwo ⟨gates, 0⟩ := by
      intro g hgm
      obtain ⟨h1, h2⟩ := hg g hgm
      refine ⟨?_, h2⟩
      rcases h1 with h | h | h <;> rw [h] <;> simp
    have h := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.sums_lower n m S ⟨gates, 0⟩ out hpair fan (fun i x => spec i x)
    have h' : (∑ p : Fin n, min 2 (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.sdeg S p)) +
        PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + m := h
    refine ⟨h', ?_⟩
    intro hdeg hne
    have e1 : (∑ p : Fin n, min 2 (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.sdeg S p)) = ∑ i : Fin m, (S i).card := by
      rw [← PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.sdeg_sum S]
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
    obtain ⟨C, o, hC, hlen, spec⟩ := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.sums_plain n m S hne
    exact ⟨C.gates, o, hC, hlen, fun w x => spec w x⟩

end PEqualNP.Outside.L_meta_139299_aux

namespace PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums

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
  have bound := PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree (m+n) B.card C out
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

end PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux


namespace PEqualNP.Outside.L_meta_139299_aux

theorem L_meta_tmpproj :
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
  obtain ⟨gs,net,elim⟩ := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux.circuit_proj n m S R linear low gates out fan works
  obtain ⟨ts,cuts,net'⟩ := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux.cut_labels linear gs net J large
  obtain ⟨C,o,fit,size,spec⟩ := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux.realize_cut net'
  have floor := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux.branch_floor C o fit spec one two
  unfold PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux.deg at floor
  unfold PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux.cost at elim
  omega

end PEqualNP.Outside.L_meta_139299_aux

namespace PEqualNP.Outside.L_meta_139299_aux.L_meta_tmppairs_aux

open CircuitLowerBounds MetaComplexity NotBracket
open L_lib_tmpthree (wiresFrom length_wiresFrom getD_wiresFrom gate_value)
open L_meta_tmpsums (sdeg two_sets)

def wire {d : ℕ} (C : Circuit) (x : Fin d → Bool) (i : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD i false

theorem wire_input {d : ℕ} (C : Circuit) (x : Fin d → Bool) (i : Fin d) :
    wire C x i = x i := by
  change (wiresFrom C.gates _).getD _ _ = _
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem wire_beyond {d : ℕ} (C : Circuit) (x : Fin d → Bool) (i : ℕ)
    (h : d + C.gates.length ≤ i) : wire C x i = false := by
  change (wiresFrom C.gates _).getD _ _ = _
  apply List.getD_eq_default
  simpa [length_wiresFrom] using h

def bits {n : ℕ} (D : Finset (Fin n)) (i : Fin n) := decide (i ∈ D)

def hit {n : ℕ} (a b : Fin n) (D : Finset (Fin n)) : Prop :=
  a ∈ D ∨ b ∈ D

def tracks {n : ℕ} (C : Circuit) (i : ℕ) (a b : Fin n) : Prop :=
  ∀ D E, wire C (bits D) i = wire C (bits E) i ↔ (hit a b D ↔ hit a b E)

theorem varying {n : ℕ} {C : Circuit} {i : ℕ} {a b : Fin n}
    (h : tracks C i a b) : wire C (bits (n := n) ∅) i ≠ wire C (bits {a}) i := by
  intro e
  simpa [hit] using (h _ _).mp e

theorem source {n : ℕ} (C : Circuit) (p q : Fin n) (hp : p ≠ q)
    (i : ℕ) (h : tracks C i p q) :
    ∃ j : Fin C.gates.length, C.gates[j.val].op ≠ GateOp.not ∧ tracks C (n + j.val) p q := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases lo : i < n
    · let r : Fin n := ⟨i, lo⟩
      have eqn (D : Finset (Fin n)) : wire C (bits D) i = decide (r ∈ D) := wire_input C _ r
      by_cases e : r = p
      · have f := (h {p} {q}).mpr (by simp [hit])
        simp [eqn, e, hp] at f
      · have f := varying h
        simp [eqn, e] at f
    by_cases hi : i < n + C.gates.length
    · let j : Fin C.gates.length := ⟨i - n, by omega⟩
      have ie : n + j.val = i := by dsimp [j]; omega
      let g := C.gates[j.val]
      by_cases hn : g.op = GateOp.not
      · have eqn (D : Finset (Fin n)) := gate_value C (bits D) j.val g
          (List.getElem?_eq_getElem j.isLt)
        change ∀ D : Finset (Fin n), wire C (bits D) (n + j.val) = g.op.eval
          (g.inputs.map fun a => if a < n + j.val then wire C (bits D) a else false) at eqn
        rw [ie, hn] at eqn
        cases he : g.inputs with
        | nil => exact False.elim (varying h (by simp [eqn, he, GateOp.eval]))
        | cons a t =>
          by_cases ha : a < i
          · apply ih a ha
            intro D E
            simpa [eqn, he, GateOp.eval, ha] using h D E
          · exact False.elim (varying h (by simp [eqn, he, ha, GateOp.eval]))
      · exact ⟨j, hn, ie ▸ h⟩
    · exact False.elim (varying h (by rw [wire_beyond, wire_beyond] <;> omega))

theorem endpoints {n : ℕ} {C : Circuit} {i : ℕ} {a b c d : Fin n}
    (h : tracks C i a b) (g : tracks C i c d) (r : Fin n) :
    (a = r ∨ b = r) ↔ (c = r ∨ d = r) := by
  have e := (h ∅ {r}).symm.trans (g ∅ {r})
  apply not_iff_not.mp
  simpa [hit] using e

def newGate (C : Circuit) (cuts : Finset (Fin C.gates.length)) (j : Fin C.gates.length) : Gate :=
  if j ∈ cuts then ⟨GateOp.not, [j.val]⟩ else
    ⟨C.gates[j.val].op, C.gates[j.val].inputs.map (C.gates.length + ·)⟩

def cutCircuit (C : Circuit) (cuts : Finset (Fin C.gates.length)) : Circuit :=
  ⟨List.ofFn (newGate C cuts), 0⟩

theorem cut_fan (C : Circuit) (cuts : Finset (Fin C.gates.length)) (fan : FanInTwo C) :
    FanInTwo (cutCircuit C cuts) := by
  intro g hg
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
  have h := fan C.gates[j.val] (List.getElem_mem j.isLt)
  by_cases e : j ∈ cuts <;> simp_all [newGate]

open Classical in
theorem not_card (C : Circuit) : notCount C =
    (Finset.univ.filter fun j : Fin C.gates.length => C.gates[j.val].op = GateOp.not).card := by
  unfold notCount
  rw [← List.countP_eq_length_filter]
  conv_lhs => rw [← List.ofFn_getElem (xs := C.gates), List.countP_ofFn]
  simp

theorem cut_count (C : Circuit) (cuts : Finset (Fin C.gates.length))
    (clean : ∀ j ∈ cuts, C.gates[j.val].op ≠ GateOp.not) :
    notCount (cutCircuit C cuts) = cuts.card + notCount C := by
  classical
  rw [not_card C]
  unfold notCount cutCircuit
  rw [← List.countP_eq_length_filter, List.countP_ofFn]
  let old := Finset.univ.filter fun j : Fin C.gates.length => C.gates[j.val].op = GateOp.not
  have e : (Finset.univ.filter fun j => decide ((newGate C cuts j).op = GateOp.not) = true) =
      cuts ∪ old := by
    ext j
    by_cases h : j ∈ cuts <;> simp [newGate, old, h]
  simp only [decide_eq_true_eq] at e ⊢
  rw [e, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro j hj ho
  exact clean j hj (Finset.mem_filter.mp ho).2

def row {n : ℕ} (C : Circuit) (R D : Finset (Fin n)) : Fin (C.gates.length + n) → Bool :=
  Fin.addCases (fun j => !(wire C (bits R) (n + j.val))) (bits D)

def agree {n k : ℕ} (u v : Fin k → Fin n) (R D : Finset (Fin n)) : Prop :=
  ∀ t, hit (u t) (v t) R ↔ hit (u t) (v t) D

theorem simulate {n k : ℕ} (C : Circuit) (cuts : Finset (Fin C.gates.length)) (u v : Fin k → Fin n)
    (src : ∀ j ∈ cuts, ∃ t, tracks C (n + j.val) (u t) (v t))
    (R D : Finset (Fin n)) (ok : agree u v R D) (i : ℕ) :
    wire (cutCircuit C cuts) (row C R D) (C.gates.length + i) = wire C (bits D) i := by
  let l := C.gates.length
  let B := cutCircuit C cuts
  let z := row C R D
  change wire B z (l + i) = _
  have len : B.gates.length = l := by simp [B, cutCircuit, l]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases lo : i < n
    · let a : Fin n := ⟨i, lo⟩
      exact (wire_input B z (Fin.natAdd l a)).trans
        ((Fin.addCases_right a).trans (wire_input C (bits D) a).symm)
    by_cases hi : i < n + l
    · let j : Fin C.gates.length := ⟨i - n, by change i - n < l; omega⟩
      have ie : n + j.val = i := by dsimp [j]; omega
      have a := gate_value C (bits D) j.val C.gates[j.val] (List.getElem?_eq_getElem j.isLt)
      have b := gate_value B z j.val (newGate C cuts j) (by simp [B, cutCircuit])
      change wire C (bits D) (n + j.val) = C.gates[j.val].op.eval
        (C.gates[j.val].inputs.map fun t => if t < n + j.val then wire C (bits D) t else false) at a
      change wire B z (l + n + j.val) = (newGate C cuts j).op.eval
        ((newGate C cuts j).inputs.map fun t => if t < l + n + j.val then wire B z t else false) at b
      rw [Nat.add_assoc, ie] at b
      rw [ie] at a
      rw [b]
      by_cases sel : j ∈ cuts
      · obtain ⟨t, hj⟩ := src j sel
        have e := (hj R D).mpr (ok t)
        rw [ie] at e
        have lt : j.val < l + i := by have : j.val < l := j.isLt; omega
        have w := wire_input B z (Fin.castAdd n j)
        change wire B z j.val = _ at w
        simp [newGate, sel, GateOp.eval, lt, w, z, row, ie, e]
      · rw [a]
        simp only [newGate, ite_eq_right sel, List.map_map]
        congr 1
        apply List.map_congr_left
        intro t _
        by_cases h : t < i
        · simpa [l, h] using ih t h
        · simp [l, h]
    · rw [wire_beyond, wire_beyond] <;> omega

theorem choose_cuts {n k : ℕ} (C : Circuit) (u v : Fin k → Fin n)
    (diff : ∀ t, u t ≠ v t)
    (unique : ∀ t t', t ≠ t' → ¬ (u t = u t' ∧ v t = v t') ∧ ¬ (u t = v t' ∧ v t = u t'))
    (o : Fin k → ℕ) (spec : ∀ t (x : Fin n → Bool), wire C x (o t) = (x (u t) || x (v t))) :
    ∃ cuts : Finset (Fin C.gates.length), cuts.card = k ∧
      (∀ j ∈ cuts, C.gates[j.val].op ≠ GateOp.not) ∧
      ∀ j ∈ cuts, ∃ t, tracks C (n + j.val) (u t) (v t) := by
  classical
  have pick (t : Fin k) : ∃ j : Fin C.gates.length,
      C.gates[j.val].op ≠ GateOp.not ∧ tracks C (n + j.val) (u t) (v t) := by
    apply source C _ _ (diff t) (o t)
    intro D E
    rw [spec, spec, Bool.eq_iff_iff]
    simp [bits, hit]
  choose f hf using pick
  have inj : Function.Injective f := by
    intro t t' e
    have h := (hf t).2
    rw [e] at h
    have a := (endpoints h (hf t').2 (u t)).mp (Or.inl rfl)
    have b := (endpoints h (hf t').2 (v t)).mp (Or.inr rfl)
    by_contra ne
    obtain ⟨x, y⟩ := unique t t' ne
    have := diff t
    grind
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ inj]
  · intro j hj
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
    exact (hf t).1
  · intro j hj
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨t, (hf t).2⟩

def adj {n k : ℕ} (u v : Fin k → Fin n) (p q : Fin n) : Prop :=
  ∃ t, (u t = p ∧ v t = q) ∨ (u t = q ∧ v t = p)

theorem adj_symm {n k : ℕ} {u v : Fin k → Fin n} {p q : Fin n} :
    adj u v p q → adj u v q p := fun ⟨t, h⟩ => ⟨t, h.symm⟩

theorem adj_irrefl {n k : ℕ} {u v : Fin k → Fin n} (diff : ∀ t, u t ≠ v t)
    (p : Fin n) : ¬ adj u v p p := by
  rintro ⟨t, h | h⟩ <;> exact diff t (h.1.trans h.2.symm)

theorem agree_insert {n k : ℕ} {u v : Fin k → Fin n} (D : Finset (Fin n)) (p : Fin n)
    (guard : ∀ r, adj u v p r → r ∈ D) : agree u v D (insert p D) := by
  intro t
  have h₁ : u t = p → v t ∈ D := fun e => guard _ ⟨t, Or.inl ⟨e, rfl⟩⟩
  have h₂ : v t = p → u t ∈ D := fun e => guard _ ⟨t, Or.inr ⟨rfl, e⟩⟩
  simp only [hit, Finset.mem_insert]
  grind

theorem update_row {n : ℕ} (C : Circuit) (R D : Finset (Fin n)) (p : Fin n) (b : Bool)
    (hp : p ∉ D) : Function.update (row C R D) (Fin.natAdd C.gates.length p) b =
      row C R (if b then insert p D else D) := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    have ne : Fin.castAdd n j ≠ Fin.natAdd C.gates.length p := by
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    simp [Function.update_of_ne ne, row]
  | right j =>
    by_cases e : j = p
    · subst j
      cases b <;> simp [row, bits, hp]
    · cases b <;> simp [row, bits, e]

def lit {n : ℕ} (s D : Finset (Fin n)) := decide (∃ v ∈ s, v ∈ D)

theorem lit_insert {n : ℕ} (s D : Finset (Fin n)) (p : Fin n) :
    lit s (insert p D) = (decide (p ∈ s) || lit s D) := by
  apply Bool.eq_iff_iff.mpr
  simp [lit]
  grind

def uncovered {n k : ℕ} (u v : Fin k → Fin n) (p q : Fin n) (s : Finset (Fin n)) : Prop :=
  p ∈ s ∧ ∀ r, adj u v q r → r ≠ p → r ∉ s

def separate {n m k : ℕ} (S : Fin m → Finset (Fin n)) (u v : Fin k → Fin n) : Prop :=
  ∀ (p q : Fin n), p ≠ q → 2 ≤ sdeg S p → 2 ≤ sdeg S q →
    (∃ w, uncovered u v p q (S w)) ∧
    ¬ (∀ w, uncovered u v p q (S w) ↔ uncovered u v q p (S w))

theorem adj_excludes {n m k : ℕ} {S : Fin m → Finset (Fin n)} {u v : Fin k → Fin n}
    (sep : ∀ t w, ¬ (u t ∈ S w ∧ v t ∈ S w)) {p r : Fin n} {w : Fin m}
    (a : adj u v p r) (hp : p ∈ S w) : r ∉ S w := by
  obtain ⟨t, ⟨e, f⟩ | ⟨e, f⟩⟩ := a <;> intro hr <;> apply sep t w <;> simp_all

theorem uncovered_iff {n m k : ℕ} {S : Fin m → Finset (Fin n)} {u v : Fin k → Fin n}
    (diff : ∀ t, u t ≠ v t) (sep : ∀ t w, ¬ (u t ∈ S w ∧ v t ∈ S w))
    {p q : Fin n} {D : Finset (Fin n)}
    (mem : ∀ r, r ∈ D ↔ (adj u v p r ∨ adj u v q r) ∧ r ≠ p ∧ r ≠ q) (w : Fin m) :
    uncovered u v p q (S w) ↔ p ∈ S w ∧ lit (S w) D = false := by
  simp only [uncovered, lit, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    rintro ⟨r, hr, hm⟩
    obtain ⟨a | b, ne, _⟩ := (mem r).mp hm
    · exact adj_excludes sep a hp hr
    · exact h r b ne hr
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro r a ne hr
    exact h ⟨r, hr, (mem r).mpr ⟨Or.inr a, ne, fun e => adj_irrefl diff q (e ▸ a)⟩⟩

def three {d m : ℕ} (F : (Fin d → Bool) → Fin m → Bool) (i j : Fin d) : Prop :=
  ∃ (x : Fin d → Bool) (a b c e f g : Bool),
    (∃ w, F (Function.update (Function.update x i a) j b) w ≠
      F (Function.update (Function.update x i c) j e) w) ∧
    (∃ w, F (Function.update (Function.update x i a) j b) w ≠
      F (Function.update (Function.update x i f) j g) w) ∧
    ∃ w, F (Function.update (Function.update x i c) j e) w ≠
      F (Function.update (Function.update x i f) j g) w

def settings {n : ℕ} (D : Finset (Fin n)) (p q : Fin n) (a b : Bool) : Finset (Fin n) :=
  let E := if a then insert p D else D
  if b then insert q E else E

theorem apply_settings {n m k : ℕ} {C : Circuit} {S : Fin m → Finset (Fin n)} {u v : Fin k → Fin n}
    {F : (Fin (C.gates.length + n) → Bool) → Fin m → Bool}
    (spec : ∀ R D, agree u v R D → ∀ w, F (row C R D) w = lit (S w) D)
    {R D : Finset (Fin n)} {p q : Fin n} (ne : p ≠ q) (hp : p ∉ D) (hq : q ∉ D)
    (a b : Bool) (h : agree u v R (settings D p q a b)) (w : Fin m) :
    F (Function.update (Function.update (row C R D) (Fin.natAdd C.gates.length p) a)
      (Fin.natAdd C.gates.length q) b) w = lit (S w) (settings D p q a b) := by
  rw [update_row _ _ _ _ _ hp, update_row]
  · exact spec _ _ h w
  · cases a <;> simp [hq, ne.symm]

theorem single_change {n m k : ℕ} {C : Circuit} {S : Fin m → Finset (Fin n)} {u v : Fin k → Fin n}
    {F : (Fin (C.gates.length + n) → Bool) → Fin m → Bool}
    (spec : ∀ R D, agree u v R D → ∀ w, F (row C R D) w = lit (S w) D)
    (diff : ∀ t, u t ≠ v t) (sep : ∀ t w, ¬ (u t ∈ S w ∧ v t ∈ S w))
    {p : Fin n} {w : Fin m} (hp : p ∈ S w) :
    ∃ x, F (Function.update x (Fin.natAdd C.gates.length p) false) w ≠
      F (Function.update x (Fin.natAdd C.gates.length p) true) w := by
  classical
  let D := Finset.univ.filter (adj u v p)
  have fr : p ∉ D := by simp [D, adj_irrefl diff]
  have ok := agree_insert D p (fun r a => Finset.mem_filter.mpr ⟨Finset.mem_univ r, a⟩)
  have off : lit (S w) D = false := by
    simp only [lit, decide_eq_false_iff_not]
    rintro ⟨r, hr, hm⟩
    exact adj_excludes sep (Finset.mem_filter.mp hm).2 hp hr
  refine ⟨row C D D, ?_⟩
  rw [update_row _ _ _ _ _ fr, update_row _ _ _ _ _ fr]
  change F (row C D D) w ≠ F (row C D (insert p D)) w
  rw [spec _ _ (fun _ => Iff.rfl), spec _ _ ok, off, lit_insert]
  simp [hp]

theorem lift_three {n m k : ℕ} {C : Circuit} {S : Fin m → Finset (Fin n)} {u v : Fin k → Fin n}
    {F : (Fin (C.gates.length + n) → Bool) → Fin m → Bool}
    (spec : ∀ R D, agree u v R D → ∀ w, F (row C R D) w = lit (S w) D)
    (R D : Finset (Fin n)) (p q : Fin n) (ne : p ≠ q) (hp : p ∉ D) (hq : q ∉ D)
    (a b c e f g : Bool)
    (ok₁ : agree u v R (settings D p q a b)) (ok₂ : agree u v R (settings D p q c e))
    (ok₃ : agree u v R (settings D p q f g))
    (h₁ : ∃ w, lit (S w) (settings D p q a b) ≠ lit (S w) (settings D p q c e))
    (h₂ : ∃ w, lit (S w) (settings D p q a b) ≠ lit (S w) (settings D p q f g))
    (h₃ : ∃ w, lit (S w) (settings D p q c e) ≠ lit (S w) (settings D p q f g)) :
    three F (Fin.natAdd C.gates.length p) (Fin.natAdd C.gates.length q) := by
  refine ⟨row C R D, a, b, c, e, f, g, ?_⟩
  simpa only [apply_settings spec ne hp hq _ _ ok₁, apply_settings spec ne hp hq _ _ ok₂,
    apply_settings spec ne hp hq _ _ ok₃] using! And.intro h₁ (And.intro h₂ h₃)

theorem pair_change {n m k : ℕ} {C : Circuit} {S : Fin m → Finset (Fin n)} {u v : Fin k → Fin n}
    {F : (Fin (C.gates.length + n) → Bool) → Fin m → Bool}
    (spec : ∀ R D, agree u v R D → ∀ w, F (row C R D) w = lit (S w) D)
    (diff : ∀ t, u t ≠ v t) (sep : ∀ t w, ¬ (u t ∈ S w ∧ v t ∈ S w))
    (cross : separate S u v) {p q : Fin n} (ne : p ≠ q) (dp : 2 ≤ sdeg S p) (dq : 2 ≤ sdeg S q) :
    three F (Fin.natAdd C.gates.length p) (Fin.natAdd C.gates.length q) := by
  classical
  let D := Finset.univ.filter fun r => (adj u v p r ∨ adj u v q r) ∧ r ≠ p ∧ r ≠ q
  have mem (r) : r ∈ D ↔ (adj u v p r ∨ adj u v q r) ∧ r ≠ p ∧ r ≠ q := by simp [D]
  have rev (r) : r ∈ D ↔ (adj u v q r ∨ adj u v p r) ∧ r ≠ q ∧ r ≠ p := by
    rw [mem]; tauto
  have frp : p ∉ D := by simp [mem]
  have frq : q ∉ D := by simp [mem]
  obtain ⟨⟨i, hi⟩, distinct⟩ := cross p q ne dp dq
  obtain ⟨j, hj⟩ := (cross q p ne.symm dq dp).1
  obtain ⟨pi, oi⟩ := (uncovered_iff diff sep mem i).mp hi
  obtain ⟨qj, oj⟩ := (uncovered_iff diff sep rev j).mp hj
  have gp (r) (a : adj u v p r) (e : r ≠ q) : r ∈ D :=
    (mem r).mpr ⟨Or.inl a, fun h => adj_irrefl diff p (h ▸ a), e⟩
  have gq (r) (a : adj u v q r) (e : r ≠ p) : r ∈ D :=
    (mem r).mpr ⟨Or.inr a, e, fun h => adj_irrefl diff q (h ▸ a)⟩
  by_cases edge : adj u v p q
  · have qi := adj_excludes sep edge pi
    have pj := adj_excludes sep (adj_symm edge) qj
    have hp : agree u v (insert q D) (insert p (insert q D)) := by
      apply agree_insert
      intro r a
      by_cases e : r = q <;> simp [e, gp, a]
    have hq : agree u v (insert p D) (insert q (insert p D)) := by
      apply agree_insert
      intro r a
      by_cases e : r = p <;> simp [e, gq, a]
    apply lift_three spec (insert q (insert p D)) D p q ne frp frq true false false true true true
    · exact fun t => (hq t).symm
    · intro t
      simpa only [settings, Bool.false_eq_true, ite_false, ite_true, Finset.insert_comm q p] using (hp t).symm
    · exact fun _ => Iff.rfl
    · exact ⟨i, by simp [settings, lit_insert, pi, qi, oi]⟩
    · exact ⟨j, by simp [settings, lit_insert, pj, qj, oj]⟩
    · exact ⟨i, by simp [settings, lit_insert, pi, qi, oi]⟩
  · apply lift_three spec D D p q ne frp frq false false true false false true
    · exact fun _ => Iff.rfl
    · exact agree_insert D p (fun r a => gp r a (fun e => edge (e ▸ a)))
    · exact agree_insert D q (fun r a => gq r a (fun e => edge (adj_symm (e ▸ a))))
    · exact ⟨i, by simp [settings, lit_insert, pi, oi]⟩
    · exact ⟨j, by simp [settings, lit_insert, qj, oj]⟩
    · by_contra! same
      apply distinct
      intro w
      rw [uncovered_iff diff sep mem, uncovered_iff diff sep rev]
      by_cases h : lit (S w) D = false
      · simpa [settings, lit_insert, h] using same w
      · simp [h]

theorem lower {n m k : ℕ} (S : Fin m → Finset (Fin n)) (u v : Fin k → Fin n)
    (diff : ∀ t, u t ≠ v t)
    (unique : ∀ t t', t ≠ t' → ¬ (u t = u t' ∧ v t = v t') ∧ ¬ (u t = v t' ∧ v t = u t'))
    (sep : ∀ t w, ¬ (u t ∈ S w ∧ v t ∈ S w)) (cross : separate S u v)
    (C : Circuit) (out : Fin m → ℕ) (opair : Fin k → ℕ) (fan : FanInTwo C)
    (base : ∀ w (x : Fin n → Bool), wire C x (out w) = decide (∃ v ∈ S w, x v = true))
    (pairs : ∀ t (x : Fin n → Bool), wire C x (opair t) = (x (u t) || x (v t))) :
    (∑ p, min 2 (sdeg S p)) + k + notCount C ≤ C.gates.length + m := by
  obtain ⟨cuts, card, clean, src⟩ := choose_cuts C u v diff unique opair pairs
  let B := cutCircuit C cuts
  let l := C.gates.length
  let o := fun w => l + out w
  let F := fun (x : Fin (l + n) → Bool) (w : Fin m) => wire B x (o w)
  have spec (R D : Finset (Fin n)) (ok : agree u v R D) (w : Fin m) :
      F (row C R D) w = lit (S w) D := by
    change wire B (row C R D) (l + out w) = _
    rw [simulate C cuts u v src _ _ ok, base]
    simp [lit, bits]
  let pts (k : ℕ) := Finset.univ.filter fun p : Fin n => k ≤ sdeg S p
  let emb : Fin n → Fin (l + n) := Fin.natAdd l
  have inj : Function.Injective emb := Fin.natAdd_injective _ _
  have bound := PEqualNP.Outside.L_meta_139299_aux.L_lib_tmpthree (l + n) m B o ((pts 1).image emb)
    ((pts 2).image emb) (cut_fan C cuts fan) ?_ ?_ ?_
  · rw [Finset.card_image_of_injective _ inj, Finset.card_image_of_injective _ inj] at bound
    have sm : (∑ p, min 2 (sdeg S p)) = (pts 1).card + (pts 2).card := by
      simp only [pts, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> omega
    have cnt : notCount B = cuts.card + notCount C := cut_count C cuts clean
    have sz : B.size = C.gates.length := by simp [B, cutCircuit, Circuit.size]
    omega
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < sdeg S p from (Finset.mem_filter.mp hp).2)
    exact ⟨w, single_change spec diff sep (Finset.mem_filter.mp hw).2⟩
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨u, v, ne, hu, hv⟩ := two_sets S (Finset.mem_filter.mp hp).2
    exact ⟨u, v, ne, single_change spec diff sep hu, single_change spec diff sep hv⟩
  · intro i hi j hj ne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact pair_change spec diff sep cross (fun h => ne (congrArg emb h))
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2

end PEqualNP.Outside.L_meta_139299_aux.L_meta_tmppairs_aux


namespace PEqualNP.Outside.L_meta_139299_aux

theorem L_meta_tmppairs :
    ∀ (n m k : ℕ) (S : Fin m → Finset (Fin n)) (u v : Fin k → Fin n),
      (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) →
      (∀ t : Fin k, u t ≠ v t) →
      (∀ t t' : Fin k, t ≠ t' → ¬ (u t = u t' ∧ v t = v t') ∧ ¬ (u t = v t' ∧ v t = u t')) →
      (∀ (t : Fin k) (w : Fin m), ¬ (u t ∈ S w ∧ v t ∈ S w)) →
      (∀ p q : Fin n, p ≠ q →
        2 ≤ (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card →
        2 ≤ (Finset.univ.filter (fun i : Fin m => q ∈ S i)).card →
        (∃ w : Fin m, p ∈ S w ∧ ∀ r : Fin n, (∃ t : Fin k, (u t = q ∧ v t = r) ∨ (u t = r ∧ v t = q)) → r ≠ p → r ∉ S w) ∧
        ¬ (∀ w : Fin m, (p ∈ S w ∧ ∀ r : Fin n, (∃ t : Fin k, (u t = q ∧ v t = r) ∨ (u t = r ∧ v t = q)) → r ≠ p → r ∉ S w) ↔
          (q ∈ S w ∧ ∀ r : Fin n, (∃ t : Fin k, (u t = p ∧ v t = r) ∨ (u t = r ∧ v t = p)) → r ≠ q → r ∉ S w))) →
      ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ) (opair : Fin k → ℕ),
      (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) →
      (∀ (t : Fin k) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, opair t⟩ (List.ofFn x) = (x (u t) || x (v t))) →
      (∑ p : Fin n, min 2 (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card) + k + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + m ∧
      ((∀ p : Fin n, (Finset.univ.filter (fun i : Fin m => p ∈ S i)).card ≤ 2) →
       (∀ w : Fin m, (S w).Nonempty) →
       (∑ w : Fin m, ((S w).card - 1)) + k + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length) := by
  intro n m k S u v _ diff unique sep cross gates out opair legal base pairs
  have fan : PEqualNP.MetaComplexity.FanInTwo ⟨gates, 0⟩ := by
    intro g hg
    obtain ⟨ops, arity⟩ := legal g hg
    refine ⟨?_, arity⟩
    rcases ops with h | h | h <;> rw [h] <;> simp
  have h := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmppairs_aux.lower S u v diff unique sep cross ⟨gates, 0⟩
    out opair fan base pairs
  refine ⟨h, ?_⟩
  intro deg nonempty
  have e₁ : (∑ p, min 2 (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.sdeg S p)) = ∑ w, (S w).card := by
    rw [← PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.sdeg_sum S]
    exact Finset.sum_congr rfl (fun p _ => Nat.min_eq_right (deg p))
  have e₂ : (∑ w, (S w).card) = (∑ w, ((S w).card - 1)) + m := by
    have pos (w : Fin m) : (S w).card = ((S w).card - 1) + 1 := by
      have := Finset.card_pos.mpr (nonempty w)
      omega
    rw [Finset.sum_congr rfl (fun w _ => pos w), Finset.sum_add_distrib]
    simp
  rw [e₁, e₂] at h
  change _ ≤ gates.length + m at h
  omega

end PEqualNP.Outside.L_meta_139299_aux

namespace PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpstack_aux

variable {a b c e : ℕ}

def cell (l : Fin a) (i : Fin b) (j : Fin c) : Fin (a * (b * c)) :=
  finProdFinEquiv (l, finProdFinEquiv (i, j))

def layer (p : Fin (a * (b * c))) := (finProdFinEquiv.symm p).1

def pos (p : Fin (a * (b * c))) := (finProdFinEquiv.symm p).2

def row (p : Fin (a * (b * c))) := (finProdFinEquiv.symm (pos p)).1

def col (p : Fin (a * (b * c))) := (finProdFinEquiv.symm (pos p)).2

theorem cell_coords (p : Fin (a * (b * c))) : cell (layer p) (row p) (col p) = p := by
  simp only [cell, layer, row, col, pos, Prod.mk.eta, Equiv.apply_symm_apply]

def rowIndex (p : Fin (a * (b * c))) := finProdFinEquiv (layer p, row p)

def colIndex (p : Fin (a * (b * c))) := finProdFinEquiv (layer p, col p)

def sets (a b c : ℕ) : Fin (a * b + a * c) → Finset (Fin (a * (b * c))) :=
  Fin.addCases (fun u => Finset.univ.filter (fun p => rowIndex p = u))
    (fun v => Finset.univ.filter (fun p => colIndex p = v))

theorem mem_row (p : Fin (a * (b * c))) (u : Fin (a * b)) :
    p ∈ sets a b c (u.castAdd (a * c)) ↔ rowIndex p = u := by
  simp [sets]

theorem mem_col (p : Fin (a * (b * c))) (v : Fin (a * c)) :
    p ∈ sets a b c (v.natAdd (a * b)) ↔ colIndex p = v := by
  simp [sets]

theorem eq_of_indices {p q : Fin (a * (b * c))} (hr : rowIndex p = rowIndex q)
    (hc : colIndex p = colIndex q) : p = q := by
  have er := Prod.mk.inj (finProdFinEquiv.injective hr)
  have ec := Prod.mk.inj (finProdFinEquiv.injective hc)
  rw [← cell_coords p, ← cell_coords q, er.1, er.2, ec.2]

theorem pairwise_inter (u v : Fin (a * b + a * c)) (hne : u ≠ v) :
    (sets a b c u ∩ sets a b c v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  induction u using Fin.addCases <;> induction v using Fin.addCases <;>
    simp only [Finset.mem_inter, mem_row, mem_col] at hp hq
  · exact (hne (congrArg _ (hp.1.symm.trans hp.2))).elim
  · exact eq_of_indices (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)
  · exact eq_of_indices (hp.2.trans hq.2.symm) (hp.1.trans hq.1.symm)
  · exact (hne (congrArg _ (hp.1.symm.trans hp.2))).elim

theorem degree (p : Fin (a * (b * c))) :
    (Finset.univ.filter (fun w => p ∈ sets a b c w)).card = 2 := by
  rw [Finset.card_filter, Fin.sum_univ_add]
  simp [sets]

def lineLayer : Fin (a * b + a * c) → Fin a :=
  Fin.addCases (fun u => (finProdFinEquiv.symm u).1) (fun v => (finProdFinEquiv.symm v).1)

theorem layer_of_mem {p : Fin (a * (b * c))} {w : Fin (a * b + a * c)}
    (h : p ∈ sets a b c w) : layer p = lineLayer w := by
  induction w using Fin.addCases with
  | left u => rw [mem_row] at h; simp only [lineLayer, Fin.addCases_left, ← h, rowIndex, Equiv.symm_apply_apply]
  | right v => rw [mem_col] at h; simp only [lineLayer, Fin.addCases_right, ← h, colIndex, Equiv.symm_apply_apply]

theorem row_image (u : Fin (a * b)) :
    sets a b c (u.castAdd (a * c)) = Finset.univ.image
      (cell (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) := by
  ext p
  rw [mem_row]
  constructor
  · rintro rfl
    exact Finset.mem_image.mpr ⟨col p, Finset.mem_univ _, by simpa [rowIndex] using cell_coords p⟩
  · intro h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    simp only [rowIndex, cell, layer, row, pos, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

theorem col_image (v : Fin (a * c)) :
    sets a b c (v.natAdd (a * b)) = Finset.univ.image
      (fun i => cell (finProdFinEquiv.symm v).1 i (finProdFinEquiv.symm v).2) := by
  ext p
  rw [mem_col]
  constructor
  · rintro rfl
    exact Finset.mem_image.mpr ⟨row p, Finset.mem_univ _, by simpa [colIndex] using cell_coords p⟩
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    simp only [colIndex, cell, layer, col, pos, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

theorem row_card (u : Fin (a * b)) : (sets a b c (u.castAdd (a * c))).card = c := by
  rw [row_image, Finset.card_image_of_injective]
  · simp
  · intro j k h
    simpa [col, pos, cell] using congrArg col h

theorem col_card (v : Fin (a * c)) : (sets a b c (v.natAdd (a * b))).card = b := by
  rw [col_image, Finset.card_image_of_injective]
  · simp
  · intro i k h
    simpa [row, pos, cell] using congrArg row h

theorem base_nonempty (hb : 1 ≤ b) (hc : 1 ≤ c) (w : Fin (a * b + a * c)) :
    (sets a b c w).Nonempty := by
  apply Finset.card_pos.mp
  induction w using Fin.addCases with
  | left u => rwa [row_card]
  | right v => rwa [col_card]

theorem base_cost (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (∑ w, ((sets a b c w).card - 1)) + a * b + a * c = 2 * a * b * c := by
  simp only [Fin.sum_univ_add, row_card, col_card, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have h₁ := congrArg (fun n => a * b * n) (Nat.sub_add_cancel hc)
  have h₂ := congrArg (fun n => a * c * n) (Nat.sub_add_cancel hb)
  simp only [Nat.mul_add, Nat.mul_one] at h₁ h₂
  calc
    _ = (a * b * (c - 1) + a * b) + (a * c * (b - 1) + a * c) := by ring
    _ = _ := by rw [h₁, h₂]; ring

theorem row_value (u : Fin (a * b)) (x : Fin (a * (b * c)) → Bool) :
    decide (∃ p ∈ sets a b c (u.castAdd (a * c)), x p = true) =
      decide (∃ j, x (cell (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 j) = true) := by
  simp only [row_image, Finset.exists_mem_image, Finset.mem_univ, true_and]

theorem col_value (v : Fin (a * c)) (x : Fin (a * (b * c)) → Bool) :
    decide (∃ p ∈ sets a b c (v.natAdd (a * b)), x p = true) =
      decide (∃ i, x (cell (finProdFinEquiv.symm v).1 i (finProdFinEquiv.symm v).2) = true) := by
  simp only [col_image, Finset.exists_mem_image, Finset.mem_univ, true_and]

abbrev flatten (x : Fin a → Fin b → Fin c → Bool) : Fin (a * (b * c)) → Bool :=
  fun p => x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2

def endpoint (f : Fin e → Fin a) (z : Fin (e * (b * c))) : Fin (a * (b * c)) :=
  finProdFinEquiv (f (layer z), pos z)

theorem layer_endpoint (f : Fin e → Fin a) (z : Fin (e * (b * c))) :
    layer (endpoint f z) = f (layer z) := by
  simp [endpoint, layer]

theorem pos_endpoint (f : Fin e → Fin a) (z : Fin (e * (b * c))) :
    pos (endpoint f z) = pos z := by
  simp [endpoint, pos]

variable (eu ev : Fin e → Fin a)

theorem endpoint_ne (hd : ∀ t, eu t ≠ ev t) (z : Fin (e * (b * c))) :
    endpoint eu z ≠ endpoint ev z := by
  intro h
  exact hd _ (by simpa only [layer_endpoint] using congrArg layer h)

theorem edge_unique
    (hs : ∀ t t', t ≠ t' → ¬ (eu t = eu t' ∧ ev t = ev t') ∧ ¬ (eu t = ev t' ∧ ev t = eu t'))
    (z z' : Fin (e * (b * c))) (hne : z ≠ z') :
    ¬ (endpoint eu z = endpoint eu z' ∧ endpoint ev z = endpoint ev z') ∧
    ¬ (endpoint eu z = endpoint ev z' ∧ endpoint ev z = endpoint eu z') := by
  have diff {f g : Fin e → Fin a} (h : endpoint f z = endpoint g z') : layer z ≠ layer z' := by
    intro ht
    have hp : pos z = pos z' := by simpa only [pos_endpoint] using congrArg pos h
    apply hne
    apply finProdFinEquiv.symm.injective
    exact Prod.ext ht hp
  constructor
  · rintro ⟨h, h'⟩
    apply (hs _ _ (diff h)).1
    simpa only [layer_endpoint] using And.intro (congrArg layer h) (congrArg layer h')
  · rintro ⟨h, h'⟩
    apply (hs _ _ (diff h)).2
    simpa only [layer_endpoint] using And.intro (congrArg layer h) (congrArg layer h')

def adjacent (p q : Fin (a * (b * c))) : Prop :=
  ∃ z, (endpoint eu z = p ∧ endpoint ev z = q) ∨ (endpoint eu z = q ∧ endpoint ev z = p)

theorem adjacent_pos {p q : Fin (a * (b * c))} (h : adjacent eu ev p q) : pos p = pos q := by
  obtain ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> simp only [pos_endpoint]

theorem separating_line (p q : Fin (a * (b * c))) (hne : p ≠ q) :
    ∃ w, (p ∈ sets a b c w ∧ ∀ r, adjacent eu ev q r → r ≠ p → r ∉ sets a b c w) ∧
      q ∉ sets a b c w := by
  by_cases hr : row q = row p
  · by_cases hc : col q = col p
    · have different : layer q ≠ layer p := by
        intro hl
        apply hne
        rw [← cell_coords p, ← cell_coords q, hl, hr, hc]
      refine ⟨(rowIndex p).castAdd _, ⟨(mem_row _ _).2 rfl, ?_⟩, ?_⟩
      · intro r h hne' hm
        have hl := (Prod.mk.inj (finProdFinEquiv.injective ((mem_row _ _).1 hm))).1
        have hp := adjacent_pos eu ev h
        apply hne'
        apply finProdFinEquiv.symm.injective
        exact Prod.ext hl (hp.symm.trans (by
          change pos q = pos p
          exact finProdFinEquiv.symm.injective (Prod.ext hr hc)))
      · intro hm
        exact different (Prod.mk.inj (finProdFinEquiv.injective ((mem_row _ _).1 hm))).1
    · refine ⟨(colIndex p).natAdd _, ⟨(mem_col _ _).2 rfl, ?_⟩, ?_⟩
      · intro r h _ hm
        have he := (Prod.mk.inj (finProdFinEquiv.injective ((mem_col _ _).1 hm))).2
        exact hc ((congrArg (fun k => (finProdFinEquiv.symm k).2) (adjacent_pos eu ev h)).trans he)
      · intro hm
        exact hc (Prod.mk.inj (finProdFinEquiv.injective ((mem_col _ _).1 hm))).2
  · refine ⟨(rowIndex p).castAdd _, ⟨(mem_row _ _).2 rfl, ?_⟩, ?_⟩
    · intro r h _ hm
      have he := (Prod.mk.inj (finProdFinEquiv.injective ((mem_row _ _).1 hm))).2
      exact hr ((congrArg (fun k => (finProdFinEquiv.symm k).1) (adjacent_pos eu ev h)).trans he)
    · intro hm
      exact hr (Prod.mk.inj (finProdFinEquiv.injective ((mem_row _ _).1 hm))).2

def pairSet (z : Fin (e * (b * c))) : Finset (Fin (a * (b * c))) :=
  {endpoint eu z, endpoint ev z}

theorem pair_card (hd : ∀ t, eu t ≠ ev t) (z : Fin (e * (b * c))) :
    (pairSet eu ev z).card = 2 := by
  simp [pairSet, endpoint_ne eu ev hd z]

theorem pair_value (z : Fin (e * (b * c))) (x : Fin (a * (b * c)) → Bool) :
    decide (∃ p ∈ pairSet eu ev z, x p = true) = (x (endpoint eu z) || x (endpoint ev z)) := by
  simp [pairSet, Bool.decide_or]

def family (b c : ℕ) : Fin (a * b + a * c + e * (b * c)) → Finset (Fin (a * (b * c))) :=
  Fin.addCases (sets a b c) (pairSet eu ev)

theorem family_nonempty (hb : 1 ≤ b) (hc : 1 ≤ c) (w : Fin (a * b + a * c + e * (b * c))) :
    (family eu ev b c w).Nonempty := by
  induction w using Fin.addCases with
  | left u => simpa [family] using base_nonempty hb hc u
  | right z => simp [family, pairSet]

theorem family_cost (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : ∀ t, eu t ≠ ev t) :
    (∑ w, ((family eu ev b c w).card - 1)) + a * b + a * c = 2 * a * b * c + e * b * c := by
  rw [Fin.sum_univ_add]
  simp only [family, Fin.addCases_left, Fin.addCases_right, pair_card eu ev hd, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, Nat.reduceSub, Nat.mul_one]
  have h := base_cost (a := a) hb hc
  rw [Nat.mul_assoc e b c]
  omega

end PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpstack_aux

open PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpstack_aux


namespace PEqualNP.Outside.L_meta_139299_aux

theorem L_meta_tmpstack : ∀ (a b c e : ℕ) (eu ev : Fin e → Fin a), 1 ≤ b → 1 ≤ c →
    (∀ t : Fin e, eu t ≠ ev t) →
    (∀ t t' : Fin e, t ≠ t' → ¬ (eu t = eu t' ∧ ev t = ev t') ∧ ¬ (eu t = ev t' ∧ ev t = eu t')) →
    (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (orow : Fin a → Fin b → ℕ) (ocol : Fin a → Fin c → ℕ) (opair : Fin e → Fin b → Fin c → ℕ),
      (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ (l : Fin a) (i : Fin b) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, orow l i⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ j : Fin c, x l i j = true)) →
      (∀ (l : Fin a) (j : Fin c) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, ocol l j⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ i : Fin b, x l i j = true)) →
      (∀ (t : Fin e) (i : Fin b) (j : Fin c) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, opair t i j⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = (x (eu t) i j || x (ev t) i j)) →
      2 * a * b * c + e * b * c + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + a * b + a * c) ∧
    (∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (orow : Fin a → Fin b → ℕ) (ocol : Fin a → Fin c → ℕ) (opair : Fin e → Fin b → Fin c → ℕ),
      (∀ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
      gates.length + a * b + a * c = 2 * a * b * c + e * b * c ∧
      (∀ (l : Fin a) (i : Fin b) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, orow l i⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ j : Fin c, x l i j = true)) ∧
      (∀ (l : Fin a) (j : Fin c) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, ocol l j⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ i : Fin b, x l i j = true)) ∧
      (∀ (t : Fin e) (i : Fin b) (j : Fin c) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, opair t i j⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = (x (eu t) i j || x (ev t) i j))) := by
  intro a b c e eu ev hb hc hd hs
  constructor
  · intro gates orow ocol opair hg hrow hcol hpair
    have h := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmppairs (a * (b * c)) (a * b + a * c) (e * (b * c))
      (sets a b c) (endpoint eu) (endpoint ev) pairwise_inter (endpoint_ne eu ev hd)
      (edge_unique eu ev hs) (by
        intro z w ⟨hu, hv⟩
        apply hd (layer z)
        simpa only [layer_endpoint] using (layer_of_mem hu).trans (layer_of_mem hv).symm) (by
        intro p q hpq _ _
        obtain ⟨w, hp, hq⟩ := separating_line eu ev p q hpq
        exact ⟨⟨w, hp⟩, fun hall => hq ((hall w).mp hp).1⟩)
      gates (Fin.addCases (fun u => orow (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2)
        (fun v => ocol (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2))
      (fun z => opair (layer z) (row z) (col z)) hg (by
        intro w x
        induction w using Fin.addCases with
        | left u =>
          simpa only [Fin.addCases_left, row_value, cell, Prod.mk.eta, Equiv.apply_symm_apply] using
            hrow (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 (fun l i j => x (cell l i j))
        | right v =>
          simpa only [Fin.addCases_right, col_value, cell, Prod.mk.eta, Equiv.apply_symm_apply] using
            hcol (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2 (fun l i j => x (cell l i j)))
      (by
        intro z x
        simpa only [cell, endpoint, row, col, Prod.mk.eta, Equiv.apply_symm_apply] using
          hpair (layer z) (row z) (col z) (fun l i j => x (cell l i j)))
    have bound := h.2 (fun p => (degree p).le) (base_nonempty hb hc)
    have cost := base_cost (a := a) hb hc
    rw [Nat.mul_assoc e b c]
    omega
  · obtain ⟨gates, out, hg, hlen, spec⟩ :=
      PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsums.2 (a * (b * c)) (a * b + a * c + e * (b * c))
        (family eu ev b c) (family_nonempty eu ev hb hc)
    refine ⟨gates, fun l i => out (((finProdFinEquiv (l, i)).castAdd (a * c)).castAdd (e * (b * c))),
      fun l j => out (((finProdFinEquiv (l, j)).natAdd (a * b)).castAdd (e * (b * c))),
      fun t i j => out ((cell t i j).natAdd (a * b + a * c)), hg,
      hlen ▸ family_cost eu ev hb hc hd, ?_, ?_, ?_⟩
    · intro l i x
      simpa only [family, Fin.addCases_left, row_value, flatten, cell, Equiv.symm_apply_apply] using
        spec (((finProdFinEquiv (l, i)).castAdd (a * c)).castAdd (e * (b * c))) (flatten x)
    · intro l j x
      simpa only [family, Fin.addCases_left, col_value, flatten, cell, Equiv.symm_apply_apply] using
        spec (((finProdFinEquiv (l, j)).natAdd (a * b)).castAdd (e * (b * c))) (flatten x)
    · intro t i j x
      simpa only [family, Fin.addCases_right, pair_value, flatten, endpoint, layer, pos, cell,
        Equiv.symm_apply_apply] using
        spec ((cell t i j).natAdd (a * b + a * c)) (flatten x)

end PEqualNP.Outside.L_meta_139299_aux

namespace PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpcube_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux
open PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpstack_aux
open scoped Classical

variable {n : ℕ} {ι : Type}

abbrev Pts (n : ℕ) := Finset (Fin n)

def hit (T s : Pts n) : Bool := decide (∃ x ∈ T, x ∈ s)

def vals (O : ι → Pts n → Bool) (D : Pts n) (H : Zone n) (k : ι) : Sig (Row D H) :=
  fun z => O k z.val

def Has (O : ι → Pts n → Bool) (A T : Pts n) :=
  ∃ k, ∀ s ⊆ A, O k s = hit T s

theorem Has.mono {O : ι → Pts n → Bool} {A D T} (h : Has O A T) (sub : D ⊆ A) : Has O D T := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun s hs => h s (hs.trans sub)⟩

def sep (R P Q : Pts n) : Zone n := (R,fun x y => x ∈ P ∧ y ∈ Q)

theorem map_net {X Y κ : Type} {O : κ → Sig X} (gs) {B C} (j : Y → X)
    (h : ∀ f ∈ B, Av C (f ∘ j)) (net : Net B O gs) :
    ∃ ts, ts.length = gs.length ∧ Net C (fun k => O k ∘ j) ts := by
  induction gs generalizing B C with
  | nil => exact ⟨[],rfl,fun k => av_map j h (net k)⟩
  | cons g gs ih =>
    let a : Pair Y := (g.1 ∘ j,g.2 ∘ j)
    obtain ⟨ts,ht,hn⟩ := ih (C := insert (prod a) C) (fun f hf => by
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact av_mem (Set.mem_insert _ _)
      · exact av_weaken _ (h f hf)) net.2.2
    exact ⟨a :: ts,by simp [ht],av_map j h net.1,av_map j h net.2.1,hn⟩

theorem change_zone {O : ι → Pts n → Bool} {D : Pts n} {H H' : Zone n}
    (imp : ∀ s ⊆ D, Safe H' (s ∩ H'.1) → Safe H (s ∩ H.1))
    {gs} (net : Net (inputs D H) (vals O D H) gs) :
    ∃ ts, ts.length = gs.length ∧ Net (inputs D H') (vals O D H') ts := by
  let j : Row D H' → Row D H := fun z => ⟨z.val,z.property.1,imp _ z.property.1 z.property.2⟩
  exact map_net (B := inputs D H) (C := inputs D H') gs j (fun _ ⟨p,hp⟩ => hp ▸ av_mem ⟨p,rfl⟩) net

theorem detect_line {O : ι → Pts n → Bool} {D T : Pts n} {H : Zone n} {gs}
    (net : Net (inputs D H) (vals O D H) gs) (has : Has O D T)
    {i} (di : i ∈ D) (mem : i ∈ T) (large : 1 < (T ∩ D).card)
    (r : Row D H) (legal : Safe H (insert i r.val ∩ H.1)) (miss : Disjoint r.val T) :
    ∃ g ∈ gs, Reads (bit i) g ∧ prod g r ≠ prod g (addRow r i di legal) := by
  obtain ⟨k,hk⟩ := has
  have sel := net_select _ net (fun _ : Fin 1 => k)
  have eq : (fun _ : Fin 1 => vals O D H k) = output (fun _ : Fin 1 => T) := by
    funext _ z
    exact hk _ z.property.1
  rw [eq] at sel
  exact detects sel (w := 0) di mem large r legal (Finset.disjoint_left.mp miss)

def Designs (O : ι → Pts n → Bool) (A R P Q : Pts n) :=
  ∀ i ∈ A, i ∉ R → ∃ T U : Pts n, Has O A T ∧ Has O A U ∧
    i ∈ T ∧ i ∈ U ∧ (T ∩ R).Nonempty ∧ (U ∩ R).Nonempty ∧
    (∀ x ∈ T, x ∈ U → x = i) ∧ T ∩ R ⊆ P ∧ U ∩ R ⊆ Q

theorem clear_test {A R P Q T U : Pts n} {i : Fin n}
    (inter : ∀ x ∈ T, x ∈ U → x = i) (left : T ∩ R ⊆ P) (right : U ∩ R ⊆ Q)
    (r : Row A (sep R P Q)) (small : r.val ⊆ R ∨ r.val.card ≤ 1) (off : i ∉ r.val) :
    Disjoint r.val T ∨ Disjoint r.val U := by
  by_contra! bad
  obtain ⟨x,xr,xt⟩ := Finset.not_disjoint_iff.mp bad.1
  obtain ⟨y,yr,yu⟩ := Finset.not_disjoint_iff.mp bad.2
  have ne : x ≠ y := by rintro rfl; exact off (inter x xt yu ▸ xr)
  rcases small with sub | card
  · exact r.property.2 x (Finset.mem_inter.mpr ⟨xr,sub xr⟩) y (Finset.mem_inter.mpr ⟨yr,sub yr⟩)
      ne ⟨left (Finset.mem_inter.mpr ⟨xt,sub xr⟩),right (Finset.mem_inter.mpr ⟨yu,sub yr⟩)⟩
  · exact ne (Finset.card_le_one.mp card x xr y yr)

theorem large_trace {T R D : Pts n} {i} (di : i ∈ D) (ri : i ∉ R) (ti : i ∈ T)
    (sub : R ⊆ D) (ex : (T ∩ R).Nonempty) : 1 < (T ∩ D).card := by
  obtain ⟨x,hx⟩ := ex
  obtain ⟨xt,xr⟩ := Finset.mem_inter.mp hx
  exact Finset.one_lt_card.mpr ⟨i,Finset.mem_inter.mpr ⟨ti,di⟩,x,
    Finset.mem_inter.mpr ⟨xt,sub xr⟩,fun e => ri (e ▸ xr)⟩

theorem two_readers {O : ι → Pts n → Bool} {A R P Q D : Pts n}
    (design : Designs O A R P Q) (sub : R ⊆ D) (upper : D ⊆ A)
    {gs} (net : Net (inputs D (sep R P Q)) (vals O D (sep R P Q)) gs)
    (clean : Clean (inputs D (sep R P Q)) gs) (live : ∃ i ∈ D, i ∉ R) :
    ∃ i ∈ D, i ∉ R ∧ 2 ≤ gs.countP (fun g => decide (Reads (bit i) g)) := by
  obtain ⟨j,dj,rj⟩ := live
  obtain ⟨T,_,has,_,jt,_,ex,_⟩ := design j (upper dj) rj
  let H := sep R P Q
  obtain ⟨g,hg,read,_⟩ := detect_line net (has.mono upper) dj jt (large_trace dj rj jt sub ex)
    (zeroRow D H) (by simpa [zeroRow,singleRow] using (singleRow H j dj).property.2) (by simp [zeroRow])
  have sel := net_select _ net (fun t : Fin 0 => t.elim0 : Fin 0 → ι)
  obtain ⟨a,ha,i,di,ri,ra,b,s,nu,⟨z,off⟩,force⟩ :=
    first_gate gs sel clean simple_inputs (fun i => av_mem ⟨i,rfl⟩) ⟨g,hg,j,dj,rj,read⟩
  obtain ⟨r,small,miss,legal,b0,b1⟩ := test_row di ri s nu z off
  obtain ⟨V,W,hv,hw,iv,iw,vr,wr,inter,left,right⟩ := design i (upper di) ri
  have witness : ∃ u ∈ gs, Reads (bit i) u ∧ prod u r ≠ prod u (addRow r i di legal) := by
    rcases clear_test inter left right r small miss with dis | dis
    · exact detect_line net (hv.mono upper) di iv (large_trace di ri iv sub vr) r legal dis
    · exact detect_line net (hw.mono upper) di iw (large_trace di ri iw sub wr) r legal dis
  obtain ⟨u,hu,ru,change⟩ := witness
  refine ⟨i,di,ri,?_⟩
  by_contra! few
  obtain rfl := unique_reader (by omega : gs.countP (fun g => decide (Reads (bit i) g)) ≤ 1) hu ru ha ra
  exact change ((force _ b0).trans (force _ b1).symm)

theorem two_phase {O : ι → Pts n → Bool} {A R P Q : Pts n} (design : Designs O A R P Q)
    (D : Pts n) (sub : R ⊆ D) (upper : D ⊆ A) (gs)
    (net : Net (inputs D (sep R P Q)) (vals O D (sep R P Q)) gs) :
    ∃ ts, Net (inputs R (sep R P Q)) (vals O R (sep R P Q)) ts ∧
      ts.length + 2 * D.card ≤ gs.length + 2 * R.card := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases live : ∃ i ∈ D, i ∉ R
    · obtain ⟨ts,size,run,clean⟩ := clean_net _ net
      obtain ⟨i,di,ri,reads⟩ := two_readers design sub upper run clean live
      obtain ⟨rs,ok,saved⟩ := cut_net (B := inputs D (sep R P Q)) ts (C := inputs (D.erase i) (sep R P Q)) (embedRow i) (bit i)
        (fun y => by
          have off : i ∉ y.val := fun h => (Finset.mem_erase.mp (y.property.1 h)).1 rfl
          simp [embedRow,bit,off])
        (fun _ ⟨p,hp⟩ => hp ▸ av_mem ⟨p,rfl⟩) run
      obtain ⟨us,valid,h⟩ := ih (D.erase i) (Finset.erase_ssubset di)
        (fun p hp => Finset.mem_erase.mpr ⟨fun e => ri (e ▸ hp),sub hp⟩)
        ((Finset.erase_subset ..).trans upper) rs ok
      refine ⟨us,valid,?_⟩
      rw [Finset.card_erase_of_mem di] at h
      have := Finset.card_pos.mpr ⟨i,di⟩
      omega
    · push Not at live
      obtain rfl := Finset.Subset.antisymm sub live
      exact ⟨gs,net,le_rfl⟩

def flag (D : Pts n) (H : Zone n) (e : Pts n) : Sig (Row D H) := fun z => hit e z.val

def bank (D : Pts n) (H : Zone n) (J : Finset (Pts n)) :=
  inputs D H ∪ flag D H '' (J : Set (Pts n))

theorem pair_charge {O : ι → Pts n → Bool} {D : Pts n} {H : Zone n} {gs}
    (net : Net (inputs D H) (vals O D H) gs) (J : Finset (Pts n))
    (spec : ∀ e ∈ J, e.card = 2 ∧ e ⊆ D ∧ Has O D e) :
    ∃ ts, ts.length + J.card ≤ gs.length ∧ Net (bank D H J) (vals O D H) ts := by
  induction J using Finset.induction_on with
  | empty => exact ⟨gs,by simp,by simpa [bank] using net⟩
  | @insert e J fresh ih =>
    have old := fun f (hf : f ∈ J) => spec f (Finset.mem_insert_of_mem hf)
    obtain ⟨ts,size,run⟩ := ih old
    obtain ⟨card,sub,k,hk⟩ := spec e (Finset.mem_insert_self ..)
    have eq : vals O D H k = flag D H e := funext (fun z => hk _ z.property.1)
    have missing : ¬ Av (bank D H J) (vals O D H k) := by
      rw [eq]
      rintro (⟨c,hc⟩ | ⟨f,hf,un⟩)
      · obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        have z := hc (zeroRow D H)
        have t := hc (singleRow H p (sub hp))
        simp [zeroRow,singleRow,flag,hit,hp] at z t
        grind
      · rcases hf with ⟨i,rfl⟩ | ⟨u,hu,rfl⟩
        · exact nonunary (S := fun _ : Fin 1 => e) (w := 0)
            (by rw [Finset.inter_eq_left.mpr sub,card]; decide) un
        · have miss : ¬ e ⊆ u := by
            intro h
            exact fresh ((Finset.eq_of_subset_of_card_le h (by rw [card,(old u hu).1])) ▸ hu)
          obtain ⟨p,pe,pu⟩ := Finset.not_subset.mp miss
          obtain ⟨v,hv⟩ := un
          have z := hv (zeroRow D H)
          have t := hv (singleRow H p (sub pe))
          simp [flag,zeroRow,singleRow,hit,pe,pu] at z t
          grind
    obtain ⟨rs,lt,ok⟩ := cut_one k ts run missing
    have beq : bank D H (insert e J) = insert (flag D H e) (bank D H J) := by
      ext f
      simp [bank]
    exact ⟨rs,by rw [Finset.card_insert_of_notMem fresh]; omega,by rwa [beq,← eq]⟩

theorem safe_side {R P Q s : Pts n} (dis : Disjoint P Q) (side : s ⊆ P ∨ s ⊆ Q) :
    Safe (sep R P Q) (s ∩ R) := by
  intro x hx y hy _ h
  rcases side with sp | sq
  · exact Finset.disjoint_left.mp dis (sp (Finset.mem_inter.mp hy).1) h.2
  · exact Finset.disjoint_left.mp dis h.1 (sq (Finset.mem_inter.mp hx).1)

theorem flag_stable {D Q e : Pts n} {H : Zone n} {i : Fin n} (eqsub : e ⊆ Q)
    (di : i ∈ D) (z : Row D H) (hz : z.val = (Q ∩ D).erase i)
    (legal : Safe H (insert i z.val ∩ H.1)) :
    Stable (bit i) (flag D H e) z (addRow z i di legal) := by
  by_cases mem : i ∈ e
  · by_cases other : ∃ p ∈ e, p ∈ D ∧ p ≠ i
    · obtain ⟨p,pe,pd,ne⟩ := other
      have on : p ∈ z.val := hz ▸ Finset.mem_erase.mpr ⟨ne,Finset.mem_inter.mpr ⟨eqsub pe,pd⟩⟩
      exact Or.inl (by
        have a : ∃ x ∈ e, x ∈ z.val := ⟨p,pe,on⟩
        have b : ∃ x ∈ e, x ∈ insert i z.val := ⟨p,pe,Finset.mem_insert_of_mem on⟩
        change decide (∃ x ∈ e, x ∈ z.val) = decide (∃ x ∈ e, x ∈ insert i z.val)
        simp only [a,b])
    · right
      refine ⟨id,fun t => ?_⟩
      change decide (∃ x ∈ e, x ∈ t.val) = decide (i ∈ t.val)
      rw [decide_eq_decide]
      constructor
      · rintro ⟨x,xe,xt⟩
        by_contra h
        exact other ⟨x,xe,t.property.1 xt,fun eq => h (eq ▸ xt)⟩
      · exact fun h => ⟨i,mem,h⟩
  · left
    simp [flag,hit,addRow,Finset.mem_insert,and_or_left, exists_or,mem]

theorem pair_reader {O : ι → Pts n → Bool} {R P Q D T : Pts n} {i : Fin n} {J : Finset (Pts n)}
    (hs : ∀ e ∈ J, e ⊆ Q) (dis : Disjoint P Q) (pd : P ⊆ D) (di : i ∈ D) (ip : i ∉ P) (iq : i ∈ Q)
    (it : i ∈ T) (tr : T ⊆ insert i P) (ex : (T ∩ P).Nonempty) (has : Has O D T)
    {gs} (net : Net (bank D (sep R P Q) J) (vals O D (sep R P Q)) gs) :
    ∃ g ∈ gs, Reads (bit i) g := by
  let H := sep R P Q
  let s := (Q ∩ D).erase i
  have sq : s ⊆ Q := (Finset.erase_subset ..).trans Finset.inter_subset_left
  let z : Row D H := ⟨s,(Finset.erase_subset ..).trans Finset.inter_subset_right,safe_side dis (Or.inr sq)⟩
  have legal := safe_side (R := R) dis (Or.inr (Finset.insert_subset iq sq))
  let t := addRow z i di legal
  have init : ∀ f ∈ bank D H J, Stable (bit i) f z t := by
    rintro f (⟨p,rfl⟩ | ⟨e,he,rfl⟩)
    · by_cases eq : p = i
      · subst p; exact Or.inr (unary_id _)
      · exact Or.inl (by simp [t,addRow,bit,eq])
    · exact flag_stable (hs e he) di z rfl legal
  obtain ⟨k,hk⟩ := has
  have eq : vals O D H k = output (fun _ : Fin 1 => T) (0 : Fin 1) :=
    funext (fun u => hk _ u.property.1)
  by_contra! none
  have stable := stable_net gs init net (fun g hg rd => (none g hg rd).elim) k
  rw [eq] at stable
  have same := stable.resolve_right (nonunary (large_trace di ip it pd ex))
  have off : ¬ ∃ x ∈ T, x ∈ z.val := by
    rintro ⟨x,xt,xz⟩
    rcases Finset.mem_insert.mp (tr xt) with rfl | xp
    · exact (Finset.mem_erase.mp xz).1 rfl
    · exact Finset.disjoint_left.mp dis xp (sq xz)
  have on : ∃ x ∈ T, x ∈ t.val := ⟨i,it,Finset.mem_insert_self ..⟩
  simp only [output,off,on,decide_false,decide_true] at same
  contradiction

def Pillars (O : ι → Pts n → Bool) (A P X : Pts n) :=
  ∀ i ∈ X, ∃ T : Pts n, Has O A T ∧ i ∈ T ∧ T ⊆ insert i P ∧ (T ∩ P).Nonempty

theorem pair_phase {O : ι → Pts n → Bool} {R P Q : Pts n} (splitR : R = P ∪ Q)
    (dis : Disjoint P Q) (J : Finset (Pts n)) (hs : ∀ e ∈ J, e ⊆ Q)
    (pill : Pillars O R P Q) (D : Pts n) (pd : P ⊆ D) (dr : D ⊆ R) (gs)
    (net : Net (bank D (sep R P Q) J) (vals O D (sep R P Q)) gs) :
    ∃ ts, Net (inputs P (sep R P Q)) (vals O P (sep R P Q)) ts ∧
      ts.length + D.card ≤ gs.length + P.card := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases live : ∃ i ∈ D, i ∉ P
    · obtain ⟨i,di,ip⟩ := live
      have iq := (Finset.mem_union.mp (splitR ▸ dr di)).resolve_left ip
      obtain ⟨T,has,it,tr,ex⟩ := pill i iq
      obtain ⟨g,hg,read⟩ := pair_reader hs dis pd di ip iq it tr ex (has.mono dr) net
      obtain ⟨rs,ok,saved⟩ := cut_net (B := bank D (sep R P Q) J) gs
        (C := bank (D.erase i) (sep R P Q) J) (embedRow i) (bit i)
        (fun y => by
          have off : i ∉ y.val := fun h => (Finset.mem_erase.mp (y.property.1 h)).1 rfl
          simp [embedRow,bit,off])
        (fun f hf => by
          rcases hf with ⟨p,rfl⟩ | ⟨e,he,rfl⟩
          · exact av_mem (Or.inl ⟨p,rfl⟩)
          · exact av_mem (Or.inr ⟨e,he,rfl⟩)) net
      obtain ⟨ts,run,bound⟩ := ih (D.erase i) (Finset.erase_ssubset di)
        (fun p hp => Finset.mem_erase.mpr ⟨fun e => ip (e ▸ hp),pd hp⟩)
        ((Finset.erase_subset ..).trans dr) rs ok
      refine ⟨ts,run,?_⟩
      have pos : 0 < gs.countP (fun g => decide (Reads (bit i) g)) := by
        rw [List.countP_eq_length_filter,List.length_pos_iff]
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hg,by simpa using read⟩)
      rw [Finset.card_erase_of_mem di] at bound
      have := Finset.card_pos.mpr ⟨i,di⟩
      omega
    · push Not at live
      obtain rfl := Finset.Subset.antisymm pd live
      refine ⟨gs,net_lift gs ?_ net,le_rfl⟩
      intro f hf
      rcases hf with h | ⟨e,he,rfl⟩
      · exact av_mem h
      · refine Or.inl ⟨false,fun z => ?_⟩
        have off : ¬ ∃ p ∈ e, p ∈ z.val := fun ⟨p,pe,pz⟩ =>
          Finset.disjoint_left.mp dis (z.property.1 pz) (hs e he pe)
        simp only [flag,hit,off,decide_false]

theorem make_designs {O : ι → Pts n → Bool} {X A R Q : Pts n}
    (pR : Xᶜ ⊆ R) (pill : Pillars O Finset.univ Xᶜ X)
    (lines : ∀ p ∈ A, p ∉ R → ∃ U : Pts n, Has O Finset.univ U ∧ p ∈ U ∧ U ⊆ X ∧
      (U ∩ R).Nonempty ∧ U ∩ R ⊆ Q) : Designs O A R Xᶜ Q := by
  intro p pa pr
  obtain ⟨U,hu,pu,ux,ex,uq⟩ := lines p pa pr
  obtain ⟨T,ht,pt,tp,vt⟩ := pill p (ux pu)
  obtain ⟨v,hv⟩ := vt
  obtain ⟨vt,vp⟩ := Finset.mem_inter.mp hv
  refine ⟨T,U,ht.mono (Finset.subset_univ _),hu.mono (Finset.subset_univ _),pt,pu,
    ⟨v,Finset.mem_inter.mpr ⟨vt,pR vp⟩⟩,ex,?_,?_,uq⟩
  · intro x xt xu
    exact (Finset.mem_insert.mp (tp xt)).resolve_right (fun h => Finset.mem_compl.mp h (ux xu))
  · intro x hx
    obtain ⟨xt,xr⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_insert.mp (tp xt)).resolve_left (fun e => pr (e ▸ xr))

section

variable {b c : ℕ}

abbrev GridEmb (b c n : ℕ) := (Fin b × Fin c) ↪ Fin n

def cells (u : GridEmb b c n) : Pts n := Finset.univ.map u

def lineR (u : GridEmb b c n) (i : Fin b) : Pts n :=
  Finset.univ.image (fun j => u (i,j))

def lineC (u : GridEmb b c n) (j : Fin c) : Pts n :=
  Finset.univ.image (fun i => u (i,j))

theorem in_cells (u : GridEmb b c n) (i : Fin b) (j : Fin c) : u (i,j) ∈ cells u :=
  Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem in_row (u : GridEmb b c n) {i k : Fin b} {j : Fin c} :
    u (k,j) ∈ lineR u i ↔ k = i := by simp [lineR,eq_comm]

theorem in_col (u : GridEmb b c n) {i : Fin b} {j k : Fin c} :
    u (i,k) ∈ lineC u j ↔ k = j := by simp [lineC,eq_comm]

theorem row_cells (u : GridEmb b c n) (i : Fin b) : lineR u i ⊆ cells u := by
  intro p hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  exact in_cells u i j

theorem col_cells (u : GridEmb b c n) (j : Fin c) : lineC u j ⊆ cells u := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact in_cells u i j

variable (u : GridEmb b c n) (v : Fin b ↪ Fin c) (σ : Equiv.Perm (Fin b))

def rowPair (i : Fin b) : Pts n := {u (i,v i), u (i,v (σ i))}

def colPair (k : Fin b) : Pts n := {u (k,v k), u (σ.symm k,v k)}

def cyclePts : Pts n := Finset.univ.biUnion (rowPair u v σ)

def edges : Finset (Pts n) :=
  Finset.univ.image (rowPair u v σ) ∪ Finset.univ.image (colPair u v σ)

def chosen : Pts n := Finset.univ.biUnion (fun k => lineC u (v k))

theorem in_cycle {i j} : u (i,j) ∈ cyclePts u v σ ↔ j = v i ∨ j = v (σ i) := by
  simp [cyclePts,rowPair,exists_or, and_or_left]

theorem cycle_cells : cyclePts u v σ ⊆ cells u := by
  intro p hp
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
  rcases Finset.mem_insert.mp hi with rfl | h
  · exact in_cells u _ _
  · obtain rfl := Finset.mem_singleton.mp h
    exact in_cells u _ _

theorem chosen_cells : chosen u v ⊆ cells u := by
  intro p hp
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
  exact col_cells u _ hi

theorem row_trace (i : Fin b) : lineR u i ∩ cyclePts u v σ = rowPair u v σ i := by
  ext p
  constructor
  · intro hp
    obtain ⟨hr,hk⟩ := Finset.mem_inter.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    simpa [rowPair] using (in_cycle u v σ).mp hk
  · intro hp
    refine Finset.mem_inter.mpr ⟨?_,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩⟩
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact (in_row u).mpr rfl
    · obtain rfl := Finset.mem_singleton.mp h
      exact (in_row u).mpr rfl

theorem col_trace (k : Fin b) : lineC u (v k) ∩ cyclePts u v σ = colPair u v σ k := by
  ext p
  constructor
  · intro hp
    obtain ⟨hc,hq⟩ := Finset.mem_inter.mp hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    rcases (in_cycle u v σ).mp hq with h | h
    · rw [← v.injective h]
      simp [colPair]
    · have eq : i = σ.symm k := by rw [v.injective h,Equiv.symm_apply_apply]
      rw [eq]
      simp [colPair]
  · intro hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,(in_cycle u v σ).mpr (Or.inl rfl)⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,(in_cycle u v σ).mpr (Or.inr (by simp))⟩

theorem rowPair_size (der : ∀ i, σ i ≠ i) (i : Fin b) : (rowPair u v σ i).card = 2 := by
  apply Finset.card_pair
  simpa using Ne.symm (der i)

theorem colPair_size (der : ∀ i, σ i ≠ i) (k : Fin b) : (colPair u v σ k).card = 2 := by
  apply Finset.card_pair
  have ne : k ≠ σ.symm k := fun h => der k (by simpa using congrArg σ h)
  simpa using ne

theorem cycle_size (der : ∀ i, σ i ≠ i) : (cyclePts u v σ).card = 2*b := by
  unfold cyclePts
  rw [Finset.card_biUnion]
  · simp [rowPair_size u v σ der,Nat.mul_comm]
  · intro i _ k _ ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rw [← row_trace u v σ] at hp hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hp).1
    exact ne ((in_row u).mp (Finset.mem_inter.mp hq).1)

theorem edges_size (der : ∀ i, σ i ≠ i) : (edges u v σ).card = 2*b := by
  have ir : Function.Injective (rowPair u v σ) := by
    intro i k eq
    have h : u (i,v i) ∈ rowPair u v σ k := eq ▸ Finset.mem_insert_self ..
    rw [← row_trace u v σ] at h
    exact (in_row u).mp (Finset.mem_inter.mp h).1
  have ic : Function.Injective (colPair u v σ) := by
    intro i k eq
    have h : u (i,v i) ∈ colPair u v σ k := eq ▸ Finset.mem_insert_self ..
    rw [← col_trace u v σ] at h
    exact v.injective ((in_col u).mp (Finset.mem_inter.mp h).1)
  unfold edges
  rw [Finset.card_union_of_disjoint,Finset.card_image_of_injective _ ir,
    Finset.card_image_of_injective _ ic]
  · simp [Nat.two_mul]
  · apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp hf
    have sub : rowPair u v σ i ⊆ lineC u (v k) := by rw [← eq,← col_trace u v σ]; exact Finset.inter_subset_left
    have a := (in_col u).mp (sub (Finset.mem_insert_self ..))
    have d := (in_col u).mp (sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact der i (v.injective (d.trans a.symm))

def freeZone (n : ℕ) : Zone n := (∅,fun _ _ => False)

theorem Has.trace {O : ι → Pts n → Bool} {A T D : Pts n} (h : Has O A T) (sub : D ⊆ A) :
    Has O D (T ∩ D) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun s hs => ?_⟩
  rw [h _ (hs.trans sub)]
  unfold hit
  rw [decide_eq_decide]
  exact ⟨fun ⟨p,pt,ps⟩ => ⟨p,Finset.mem_inter.mpr ⟨pt,hs ps⟩,ps⟩,
    fun ⟨p,pt,ps⟩ => ⟨p,(Finset.mem_inter.mp pt).1,ps⟩⟩

theorem trace_union {U P Q : Pts n} (dis : Disjoint P U) : U ∩ (P ∪ Q) = U ∩ Q := by
  ext p
  simp only [Finset.mem_inter,Finset.mem_union]
  have h (hp : p ∈ P) (hu : p ∈ U) := Finset.disjoint_left.mp dis hp hu
  tauto

theorem rotate_ne (hb : 2 ≤ b) (i : Fin b) : finRotate b i ≠ i := by
  cases b with
  | zero => omega
  | succ k =>
    intro h
    rw [finRotate_apply] at h
    have e := congrArg Fin.val h
    simp only [Fin.val_add_one] at e
    split at e
    · rename_i last
      simp [last] at e
      omega
    · omega

theorem finite_layer {O : ι → Pts n → Bool} (hb : 2 ≤ b)
    (pill : Pillars O Finset.univ (cells u)ᶜ (cells u))
    (rows : ∀ i, Has O Finset.univ (lineR u i))
    (cols : ∀ k, Has O Finset.univ (lineC u (v k)))
    (gs) (net : Net (inputs Finset.univ (freeZone n)) (vals O Finset.univ (freeZone n)) gs) :
    ∃ ts, Net (inputs (cells u)ᶜ (freeZone n)) (vals O (cells u)ᶜ (freeZone n)) ts ∧
      ts.length + 2 * b * c ≤ gs.length := by
  let perm := finRotate b
  have der : ∀ i, perm i ≠ i := rotate_ne hb
  let P := (cells u)ᶜ
  let Q := cyclePts u v perm
  let R := P ∪ Q
  let A := Q ∪ (chosen u v)ᶜ
  have pq : Disjoint P Q := Finset.disjoint_left.mpr (fun _ hp hq => Finset.mem_compl.mp hp (cycle_cells u v perm hq))
  have pr : P ⊆ R := Finset.subset_union_left
  have qr : Q ⊆ R := Finset.subset_union_right
  have pa : P ⊆ A := fun p hp => Finset.mem_union_right _ (Finset.mem_compl.mpr
    (fun hc => Finset.mem_compl.mp hp (chosen_cells u v hc)))
  have ra : R ⊆ A := Finset.union_subset pa Finset.subset_union_left
  have first : Designs O Finset.univ A P Q := by
    apply make_designs pa pill
    intro p _ np
    have pc : p ∈ chosen u v := by
      by_contra h
      exact np (Finset.mem_union_right _ (Finset.mem_compl.mpr h))
    obtain ⟨k,_,pk⟩ := Finset.mem_biUnion.mp pc
    have allc : lineC u (v k) ⊆ chosen u v := fun x hx => Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hx⟩
    refine ⟨lineC u (v k),cols k,pk,col_cells u _,⟨u (k,v k),Finset.mem_inter.mpr
      ⟨(in_col u).mpr rfl,Finset.mem_union_left _ ((in_cycle u v perm).mpr (Or.inl rfl))⟩⟩,?_⟩
    intro x hx
    obtain ⟨xc,xa⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_union.mp xa).resolve_right (fun e => Finset.mem_compl.mp e (allc xc))
  have second : Designs O A R P Q := by
    apply make_designs pr pill
    intro p _ np
    have px : p ∈ cells u := by
      by_contra h
      exact np (pr (Finset.mem_compl.mpr h))
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp px
    refine ⟨lineR u i,rows i,(in_row u).mpr rfl,row_cells u _,⟨u (i,v i),Finset.mem_inter.mpr
      ⟨(in_row u).mpr rfl,qr ((in_cycle u v perm).mpr (Or.inl rfl))⟩⟩,?_⟩
    intro x hx
    obtain ⟨xr,hx⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_union.mp hx).resolve_left (fun e => Finset.mem_compl.mp e (row_cells u i xr))
  obtain ⟨s0,l0,n0⟩ := change_zone (H := freeZone n) (H' := sep A P Q) (fun _ _ _ _ _ _ _ _ h => h.elim) net
  obtain ⟨s1,n1,l1⟩ := two_phase first Finset.univ (Finset.subset_univ _) (by rfl) s0 n0
  obtain ⟨s2,l2,n2⟩ := change_zone (H := sep A P Q) (H' := sep R P Q) (fun s _ safe x hx y hy ne h =>
    safe x (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,pr h.1⟩) y
      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,qr h.2⟩) ne h) n1
  obtain ⟨s3,n3,l3⟩ := two_phase second A ra (by rfl) s2 n2
  let J := edges u v perm
  have edgeSpec : ∀ e ∈ J, e.card = 2 ∧ e ⊆ Q ∧ Has O R e := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      have d : Disjoint P (lineR u i) := Finset.disjoint_left.mpr
        (fun _ hp hr => Finset.mem_compl.mp hp (row_cells u i hr))
      have eq : lineR u i ∩ R = rowPair u v perm i := (trace_union d).trans (row_trace ..)
      refine ⟨rowPair_size u v perm der i,?_,eq ▸ (rows i).trace (Finset.subset_univ R)⟩
      rw [← row_trace u v perm]
      exact Finset.inter_subset_right
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      have d : Disjoint P (lineC u (v k)) := Finset.disjoint_left.mpr
        (fun _ hp hc => Finset.mem_compl.mp hp (col_cells u _ hc))
      have eq : lineC u (v k) ∩ R = colPair u v perm k := (trace_union d).trans (col_trace ..)
      refine ⟨colPair_size u v perm der k,?_,eq ▸ (cols k).trace (Finset.subset_univ R)⟩
      rw [← col_trace u v perm]
      exact Finset.inter_subset_right
  obtain ⟨s4,l4,n4⟩ := pair_charge n3 J (fun e he =>
    ⟨(edgeSpec e he).1,((edgeSpec e he).2.1).trans qr,(edgeSpec e he).2.2⟩)
  have retained : Pillars O R P Q := by
    intro i hi
    obtain ⟨T,ht,h⟩ := pill i (cycle_cells u v perm hi)
    exact ⟨T,ht.mono (Finset.subset_univ _),h⟩
  obtain ⟨s5,n5,l5⟩ := pair_phase (R := R) rfl pq J (fun e he => (edgeSpec e he).2.1)
    retained R pr (by rfl) s4 n4
  obtain ⟨ts,lt,nt⟩ := change_zone (H' := freeZone n) (fun _ sub _ => safe_side pq (Or.inl sub)) n5
  refine ⟨ts,nt,?_⟩
  have hR : R.card = P.card + Q.card := Finset.card_union_of_disjoint pq
  have hQ : Q.card = 2*b := cycle_size u v perm der
  have hJ : J.card = 2*b := edges_size u v perm der
  have hX : (cells u).card = b*c := by simp [cells]
  have total : P.card + b*c = n := by
    rw [← hX]
    simpa only [Fintype.card_fin] using Finset.card_compl_add_card (cells u)
  simp only [Finset.card_univ,Fintype.card_fin] at l1
  rw [Nat.mul_assoc]
  omega

end

def circuitOut (n : ℕ) (gates : List Gate) (k : ℕ) (s : Pts n) : Bool :=
  Circuit.eval ⟨gates,k⟩ (List.ofFn (fun p : Fin n => decide (p ∈ s)))

theorem start_net (n : ℕ) (gates : List Gate) (fan : Valid gates) :
    ∃ gs, gs.length ≤ gates.countP paid ∧
      Net (inputs Finset.univ (freeZone n)) (vals (circuitOut n gates) Finset.univ (freeZone n)) gs := by
  let H := freeZone n
  let w : Row Finset.univ H → List Bool := fun z => List.ofFn (fun i => bit i z)
  have base : ∀ j, Av (inputs Finset.univ H) (wire w j) := by
    intro j
    by_cases lt : j < n
    · let i : Fin n := ⟨j,lt⟩
      apply av_unary (av_mem (B := inputs Finset.univ H) (a := bit i) ⟨i,rfl⟩)
      exact ⟨id,fun z => by simp [wire,w,List.getD_eq_getElem?_getD,lt,i]⟩
    · exact Or.inl ⟨false,fun _ => List.getD_eq_default _ _ (by simp [w]; omega)⟩
  exact semantic_compile gates w (inputs Finset.univ H) n fan (fun _ => by simp [w]) base

abbrev Cube (a b c : ℕ) := Fin a → Fin b → Fin c → Bool

def evalGrid {a b c : ℕ} (gates : List Gate) (k : ℕ) (x : Cube a b c) :=
  Circuit.eval ⟨gates,k⟩ (List.ofFn (flatten x))

def GridSpec {a b c : ℕ} (gates : List Gate) (r : Fin a → Fin b → ℕ)
    (s : Fin a → Fin c → ℕ) (p : Fin b → Fin c → ℕ) :=
  (∀ l i (x : Cube a b c), evalGrid gates (r l i) x = decide (∃ j, x l i j = true)) ∧
  (∀ l j (x : Cube a b c), evalGrid gates (s l j) x = decide (∃ i, x l i j = true)) ∧
  (∀ i j (x : Cube a b c), evalGrid gates (p i j) x = decide (∃ l, x l i j = true))

variable {a b c : ℕ}

def topEmb (a b c : ℕ) : GridEmb b c ((a+1)*(b*c)) :=
  ⟨fun z => cell (Fin.last a) z.1 z.2,by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    simpa [cell] using e⟩

theorem cell_in_top (l : Fin (a+1)) (i : Fin b) (j : Fin c) :
    cell l i j ∈ cells (topEmb a b c) ↔ l = Fin.last a := by
  simp [cells,topEmb,cell,eq_comm]

def assignment (z : Pts (a*(b*c))) : Cube a b c := fun l i j => decide (cell l i j ∈ z)

theorem eval_assignment (gates : List Gate) (k : ℕ) (z : Pts (a*(b*c))) :
    evalGrid gates k (assignment z) = circuitOut _ gates k z := by
  have eq : flatten (assignment z) = fun p => decide (p ∈ z) := by
    funext p
    change decide (cell (layer p) (row p) (col p) ∈ z) = _
    rw [cell_coords]
  unfold evalGrid circuitOut
  rw [eq]

theorem has_grid_lines {gates : List Gate} {r s p}
    (good : GridSpec (a := a+1) (b := b) (c := c) gates r s p) (ha : 1 ≤ a) :
    (∀ i, Has (circuitOut _ gates) Finset.univ (lineR (topEmb a b c) i)) ∧
    (∀ j, Has (circuitOut _ gates) Finset.univ (lineC (topEmb a b c) j)) ∧
    Pillars (circuitOut _ gates) Finset.univ (cells (topEmb a b c))ᶜ (cells (topEmb a b c)) := by
  let l := Fin.last a
  refine ⟨?_,?_,?_⟩
  · intro i
    refine ⟨r l i,fun z _ => ?_⟩
    rw [← eval_assignment,good.1]
    simp [hit,lineR,assignment,topEmb,l]
    rfl
  · intro j
    refine ⟨s l j,fun z _ => ?_⟩
    rw [← eval_assignment,good.2.1]
    simp [hit,lineC,assignment,topEmb,l]
    rfl
  · intro t ht
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp ht
    let T := Finset.univ.image (fun k : Fin (a+1) => cell k i j)
    refine ⟨T,⟨p i j,fun z _ => ?_⟩,Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩,?_,?_⟩
    · rw [← eval_assignment,good.2.2]
      simp [T,hit,assignment]
    · intro x hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      by_cases h : k = l
      · subst k; exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Finset.mem_compl.mpr (fun e => h ((cell_in_top ..).mp e)))
    · have ne : (0 : Fin (a+1)) ≠ Fin.last a := by
        intro e
        have h := congrArg Fin.val e
        simp at h
        omega
      exact ⟨cell 0 i j,Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩,
        Finset.mem_compl.mpr (fun e => ne ((cell_in_top ..).mp e))⟩⟩

def extend (x : Cube a b c) : Cube (a+1) b c := Fin.lastCases (fun _ _ => false) x

def support (x : Cube a b c) : Pts (a*(b*c)) := Finset.univ.filter (fun k => flatten x k = true)

theorem mem_support (x : Cube a b c) (k : Fin (a*(b*c))) :
    k ∈ support x ↔ flatten x k = true := by simp [support]

theorem flat_cell (x : Cube a b c) (l : Fin a) (i : Fin b) (j : Fin c) :
    flatten x (cell l i j) = x l i j := by simp [flatten,cell]

theorem support_retained (x : Cube a b c) : support (extend x) ⊆ (cells (topEmb a b c))ᶜ := by
  intro p hp
  apply Finset.mem_compl.mpr
  rintro h
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp h
  have on := (mem_support ..).mp hp
  change flatten (extend x) (cell (Fin.last a) i j) = true at on
  rw [flat_cell] at on
  simp [extend] at on

theorem eval_support (gates : List Gate) (k : ℕ) (x : Cube a b c) :
    circuitOut _ gates k (support x) = evalGrid gates k x := by
  simp only [circuitOut,evalGrid,mem_support,Bool.decide_eq_true]

theorem realize_layer (gates : List Gate) {gs}
    (net : Net (inputs (cells (topEmb a b c))ᶜ (freeZone _))
      (vals (circuitOut _ gates) (cells (topEmb a b c))ᶜ (freeZone _)) gs) :
    ∃ (small : List Gate) (o : ℕ → ℕ), Valid small ∧ small.countP paid ≤ gs.length ∧
      ∀ k (x : Cube a b c), evalGrid small (o k) x = evalGrid gates k (extend x) := by
  let D := (cells (topEmb a b c))ᶜ
  let H := freeZone ((a+1)*(b*c))
  let j : Cube a b c → Row D H := fun x => ⟨support (extend x),support_retained x,fun _ _ _ _ _ h => h.elim⟩
  let raw := fun (i : Fin (a*(b*c))) (x : Cube a b c) => flatten x i
  have base : ∀ f ∈ inputs D H, Av (Set.range raw) (f ∘ j) := by
    rintro f ⟨k,rfl⟩
    obtain ⟨l,i,t,rfl⟩ : ∃ l i t, cell l i t = k := ⟨_,_,_,cell_coords k⟩
    induction l using Fin.lastCases with
    | last =>
      exact Or.inl ⟨false,fun x => by
        simp [bit,j,mem_support]
        rw [flat_cell]
        simp [extend]⟩
    | cast l =>
      apply av_unary (av_mem (B := Set.range raw) (a := raw (cell l i t)) ⟨_,rfl⟩)
      exact ⟨id,fun x => by
        simp [bit,j,mem_support,raw]
        rw [flat_cell,flat_cell]
        simp [extend]⟩
  obtain ⟨ts,size,run⟩ := map_net gs j base net
  obtain ⟨C,o,fan,paidBound,works⟩ := realize (fun x : Cube a b c => flatten x) run (by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,fun _ => rfl⟩)
  refine ⟨C.gates,o,fan,size ▸ paidBound,fun k x => ?_⟩
  exact (works k x).trans (eval_support gates k (extend x))

theorem grid_step {gates : List Gate} {r s p} (fan : Valid gates)
    (good : GridSpec (a := a+1) (b := b) (c := c) gates r s p)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : b ≤ c) :
    ∃ (small : List Gate) (r' : Fin a → Fin b → ℕ) (s' : Fin a → Fin c → ℕ) (p' : Fin b → Fin c → ℕ),
      Valid small ∧ GridSpec small r' s' p' ∧ small.countP paid + 2*b*c ≤ gates.countP paid := by
  obtain ⟨gs,size,net⟩ := start_net ((a+1)*(b*c)) gates fan
  obtain ⟨rows,cols,pill⟩ := has_grid_lines good ha
  obtain ⟨ts,run,saved⟩ := finite_layer (topEmb a b c) (Fin.castLEEmb hc) hb pill rows
    (fun k => cols (k.castLE hc)) gs net
  obtain ⟨small,o,valid,bound,works⟩ := realize_layer gates run
  refine ⟨small,fun l i => o (r l.castSucc i),fun l j => o (s l.castSucc j),fun i j => o (p i j),
    valid,⟨?_,?_,?_⟩,by omega⟩
  · intro l i x
    rw [works,good.1]
    simp [extend]
  · intro l j x
    rw [works,good.2.1]
    simp [extend]
  · intro i j x
    rw [works,good.2.2]
    simp [Fin.exists_fin_succ',extend]

theorem grid_lower (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : b ≤ c) :
    ∀ (gates : List Gate) (r : Fin a → Fin b → ℕ) (s : Fin a → Fin c → ℕ) (p : Fin b → Fin c → ℕ),
      Valid gates → GridSpec gates r s p → (2*a+1)*b*c ≤ gates.countP paid + 2*b + 2*c := by
  induction a,ha using Nat.le_induction with
  | base =>
    intro gates r s p fan good
    have h := (PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpstack 2 b c 1 (fun _ => 0) (fun _ => 1)
      (by omega) (by omega) (fun _ => by decide)
      (fun t t' ne => absurd (Subsingleton.elim t t') ne)).1 gates r s (fun _ => p) fan good.1 good.2.1 (by
        intro _ i j x
        change evalGrid gates (p i j) x = _
        rw [good.2.2]
        simp [Fin.exists_fin_two])
    have count := paid_count gates
    rw [show (2*2+1)*b*c = 2*2*b*c + 1*b*c by ring]
    omega
  | succ a ha ih =>
    intro gates r s p fan good
    obtain ⟨small,r',s',p',valid,ok,saved⟩ := grid_step fan good (by omega) hb hc
    have bound := ih small r' s' p' valid ok
    rw [show (2*(a+1)+1)*b*c = (2*a+1)*b*c + 2*b*c by ring]
    omega

end PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpcube_aux


namespace PEqualNP.Outside.L_meta_139299_aux

theorem L_meta_tmpcube : ∀ (a b c : ℕ), 2 ≤ a → 2 ≤ b → b ≤ c →
    ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (orow : Fin a → Fin b → ℕ) (ocol : Fin a → Fin c → ℕ) (opil : Fin b → Fin c → ℕ),
      (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ (l : Fin a) (i : Fin b) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, orow l i⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ j : Fin c, x l i j = true)) →
      (∀ (l : Fin a) (j : Fin c) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, ocol l j⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ i : Fin b, x l i j = true)) →
      (∀ (i : Fin b) (j : Fin c) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, opil i j⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ l : Fin a, x l i j = true)) →
      (2 * a + 1) * b * c + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + 2 * b + 2 * c := by
  intro a b c ha hb hc gates orow ocol opil fan hr hs hp
  have h := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpcube_aux.grid_lower a b c ha hb hc gates orow ocol opil fan ⟨hr,hs,hp⟩
  have count := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux.paid_count gates
  omega

end PEqualNP.Outside.L_meta_139299_aux

namespace PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsquare_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux
open PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpcube_aux
open scoped Classical

variable {n : ℕ} {ι : Type}

abbrev Domain (n : ℕ) := Pts n → Prop

def Admissible (F : Domain n) :=
  F ∅ ∧ (∀ i, F {i}) ∧ ∀ A B, A ⊆ B → F B → F A

abbrev Sample (D : Pts n) (F : Domain n) := {s : Pts n // s ⊆ D ∧ F s}

def raw {D : Pts n} {F : Domain n} (i : Fin n) : Sig (Sample D F) :=
  fun z => decide (i ∈ z.val)

def base (D : Pts n) (F : Domain n) := Set.range (@raw n D F)

def targets (O : ι → Pts n → Bool) (D : Pts n) (F : Domain n) (k : ι) : Sig (Sample D F) :=
  fun z => O k z.val

def Runs (O : ι → Pts n → Bool) (D : Pts n) (F : Domain n) (gs : List (Pair (Sample D F))) :=
  Net (base D F) (targets O D F) gs

theorem restrict_run {O : ι → Pts n → Bool} {D E : Pts n} {F G : Domain n}
    (sub : E ⊆ D) (imp : ∀ s ⊆ E, G s → F s) {gs} (net : Runs O D F gs) :
    ∃ ts, ts.length = gs.length ∧ Runs O E G ts := by
  let j : Sample E G → Sample D F := fun z => ⟨z.val,z.property.1.trans sub,imp _ z.property.1 z.property.2⟩
  exact map_net (B := base D F) (C := base E G) gs j
    (fun _ ⟨p,hp⟩ => hp ▸ av_mem ⟨p,rfl⟩) net

def zeroS (D : Pts n) {F : Domain n} (h : Admissible F) : Sample D F := ⟨∅,by simp,h.1⟩

def unitS {D : Pts n} {F : Domain n} (h : Admissible F) (i : Fin n) (hi : i ∈ D) : Sample D F :=
  ⟨{i},Finset.singleton_subset_iff.mpr hi,h.2.1 i⟩

def plusS {D : Pts n} {F : Domain n} (z : Sample D F) (i : Fin n) (di : i ∈ D)
    (legal : F (insert i z.val)) : Sample D F :=
  ⟨insert i z.val,Finset.insert_subset di z.property.1,legal⟩

def signal (D : Pts n) (F : Domain n) (T : Pts n) : Sig (Sample D F) := fun z => hit T z.val

theorem unit_separates {D T : Pts n} {F : Domain n} (adm : Admissible F) {p i : Fin n}
    (pd : p ∈ D) (pt : p ∈ T) (ne : i ≠ p) :
    ¬ Unary (raw (D := D) (F := F) i) (signal D F T) := by
  rintro ⟨u,hu⟩
  have h := hu (zeroS D adm)
  have k := hu (unitS adm p pd)
  simp [zeroS,raw,signal,hit] at h
  simp [unitS,raw,signal,hit,pt,ne] at k
  grind

theorem stable_raw {D : Pts n} {F : Domain n} {i} (di : i ∈ D) (z : Sample D F)
    (legal : F (insert i z.val)) :
    ∀ f ∈ base D F, Stable (raw i) f z (plusS z i di legal) := by
  rintro _ ⟨j,rfl⟩
  by_cases eq : j = i
  · subst j
    exact Or.inr (unary_id _)
  · exact Or.inl (by simp [plusS,raw,eq])

theorem changing_reader {O : ι → Pts n → Bool} {D T : Pts n} {F : Domain n} (adm : Admissible F)
    {i p} (di : i ∈ D) (it : i ∈ T) (pd : p ∈ D) (pt : p ∈ T) (ne : i ≠ p)
    (has : Has O D T) (z : Sample D F) (legal : F (insert i z.val)) (miss : Disjoint z.val T)
    {B gs} (init : ∀ f ∈ B, Stable (raw i) f z (plusS z i di legal))
    (net : Net B (targets O D F) gs) :
    ∃ g ∈ gs, Reads (raw i) g ∧ prod g z ≠ prod g (plusS z i di legal) := by
  obtain ⟨k,hk⟩ := has
  have eq : targets O D F k = signal D F T := funext (fun t => hk _ t.property.1)
  by_contra! fixed
  have st := stable_net gs init net fixed k
  rw [eq] at st
  have same := st.resolve_right (unit_separates adm pd pt ne)
  have off : ¬ ∃ x ∈ T, x ∈ z.val := fun ⟨x,xt,xz⟩ => Finset.disjoint_left.mp miss xz xt
  have on : ∃ x ∈ T, x ∈ insert i z.val := ⟨i,it,Finset.mem_insert_self ..⟩
  change decide (∃ x ∈ T, x ∈ z.val) = decide (∃ x ∈ T, x ∈ insert i z.val) at same
  simp only [off,on,decide_false,decide_true] at same
  contradiction

def QuietOn {D : Pts n} {F : Domain n} (R : Pts n) (a : Sig (Sample D F)) :=
  ∀ z t : Sample D F, z.val ∩ R = t.val ∩ R → a z = a t

def SimpleOn {D : Pts n} {F : Domain n} (R : Pts n) (a : Sig (Sample D F)) :=
  QuietOn R a ∨ ∃ i ∈ D, i ∉ R ∧ Unary (raw i) a

theorem simple_avail {D R : Pts n} {F : Domain n} {B : Set (Sig (Sample D F))} {a}
    (h : ∀ f ∈ B, SimpleOn R f) (v : Av B a) : SimpleOn R a := by
  rcases v with ⟨c,hc⟩ | ⟨b,hb,u,hu⟩
  · exact Or.inl (fun z t _ => (hc z).trans (hc t).symm)
  rcases h b hb with q | ⟨i,di,hi,k⟩
  · exact Or.inl (fun z t e => by rw [hu,hu,q z t e])
  · exact Or.inr ⟨i,di,hi,unary_trans k ⟨u,hu⟩⟩

theorem simple_base {D R : Pts n} {F : Domain n} : ∀ f ∈ base D F, SimpleOn R f := by
  rintro _ ⟨i,rfl⟩
  by_cases di : i ∈ D
  · by_cases hi : i ∈ R
    · left
      intro z t eq
      have e : i ∈ z.val ∩ R ↔ i ∈ t.val ∩ R := eq ▸ Iff.rfl
      simpa [raw,hi] using e
    · exact Or.inr ⟨i,di,hi,unary_id _⟩
  · left
    intro z t _
    have hz : i ∉ z.val := fun e => di (z.property.1 e)
    have ht : i ∉ t.val := fun e => di (t.property.1 e)
    simp [raw,hz,ht]

def BatchRead {D : Pts n} {F : Domain n} (R : Pts n) (g : Pair (Sample D F)) :=
  ∃ i ∈ D, i ∉ R ∧ Reads (raw i) g

def FirstRead {D : Pts n} {F : Domain n} (R : Pts n) (g : Pair (Sample D F)) :=
  ∃ i ∈ D, i ∉ R ∧ Reads (raw i) g ∧ ∃ b : Sig (Sample D F),
    SimpleOn R b ∧ ¬ Unary (raw i) b ∧ (∃ z, b z = false) ∧ ∀ z, b z = false → prod g z = false

theorem first_read {D R : Pts n} {F : Domain n} {B : Set (Sig (Sample D F))} {O : ι → Sig (Sample D F)}
    (gs) (v : Net B O gs) (clean : Clean B gs) (h : ∀ f ∈ B, SimpleOn R f)
    (init : ∀ i, Av B (raw i)) (ex : ∃ g ∈ gs, BatchRead R g) : ∃ g ∈ gs, FirstRead R g := by
  induction gs generalizing B with
  | nil => simp at ex
  | cons g gs ih =>
    have a := simple_avail h v.1
    have b := simple_avail h v.2.1
    by_cases k : BatchRead R g
    · obtain ⟨i,di,hi,r⟩ := k
      refine ⟨g,by simp,i,di,hi,r,?_⟩
      rcases r with u | u
      · exact ⟨_,b,oriented (init i) v.1 u clean.1 (fun _ => rfl)⟩
      · exact ⟨_,a,oriented (init i) v.2.1 u clean.1 (fun _ => Bool.and_comm ..)⟩
    · have qa := a.resolve_right (fun ⟨i,di,hi,u⟩ => k ⟨i,di,hi,Or.inl u⟩)
      have qb := b.resolve_right (fun ⟨i,di,hi,u⟩ => k ⟨i,di,hi,Or.inr u⟩)
      have hg : QuietOn R (prod g) := fun z t e => by simp [prod,qa z t e,qb z t e]
      obtain ⟨g',mem,cand⟩ := ih v.2.2 clean.2 (fun f hf => by
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact Or.inl hg
        · exact h f hf) (fun i => av_weaken _ (init i)) (by simpa [k] using ex)
      exact ⟨g',by simp [mem],cand⟩

def Narrow (R s : Pts n) := s ⊆ R ∨ s.card ≤ 1

def BatchSpec (O : ι → Pts n → Bool) (A R : Pts n) (F : Domain n) :=
  ∀ i ∈ A, i ∉ R → ∀ s ⊆ A, F s → Narrow R s → i ∉ s →
    F (insert i s) ∧ ∃ T : Pts n, Has O A T ∧ i ∈ T ∧ (T ∩ R).Nonempty ∧ Disjoint s T

def maskS {D : Pts n} {F : Domain n} (adm : Admissible F) (z : Sample D F) (A : Pts n) : Sample D F :=
  ⟨z.val ∩ A,Finset.inter_subset_left.trans z.property.1,adm.2.2 _ _ Finset.inter_subset_left z.property.2⟩

theorem controlled_test {D R : Pts n} {F : Domain n} (adm : Admissible F) {i} (di : i ∈ D) (ri : i ∉ R)
    {b : Sig (Sample D F)} (s : SimpleOn R b) (nu : ¬ Unary (raw i) b) (z : Sample D F) (off : b z = false)
    (allowed : ∀ r : Sample D F, Narrow R r.val → i ∉ r.val → F (insert i r.val)) :
    ∃ r : Sample D F, Narrow R r.val ∧ i ∉ r.val ∧ ∃ legal, b r = false ∧ b (plusS r i di legal) = false := by
  rcases s with q | ⟨j,_,_,u⟩
  · let r := maskS adm z R
    have hr : r.val ∩ R = z.val ∩ R := by simp [r,maskS]
    have narrow : Narrow R r.val := Or.inl Finset.inter_subset_right
    have miss : i ∉ r.val := by simp [r,maskS,ri]
    refine ⟨r,narrow,miss,allowed r narrow miss,(q r z hr).trans off,?_⟩
    exact (q _ z ((low_inter ri).trans hr)).trans off
  · have ne : j ≠ i := fun e => nu (e ▸ u)
    let r := maskS adm z {j}
    have narrow : Narrow R r.val := Or.inr (le_trans (Finset.card_le_card Finset.inter_subset_right) (Finset.card_singleton j).le)
    have miss : i ∉ r.val := by simp [r,maskS,Ne.symm ne]
    obtain ⟨v,hv⟩ := u
    refine ⟨r,narrow,miss,allowed r narrow miss,?_,?_⟩ <;>
      rw [← off,hv,hv] <;> simp [r,maskS,raw,plusS,ne]

theorem batch_change {O : ι → Pts n → Bool} {A R D : Pts n} {F : Domain n}
    (adm : Admissible F) (spec : BatchSpec O A R F) (sub : R ⊆ D) (upper : D ⊆ A)
    {gs} (net : Runs O D F gs) {i} (di : i ∈ D) (ri : i ∉ R)
    (r : Sample D F) (small : Narrow R r.val) (miss : i ∉ r.val) (legal : F (insert i r.val)) :
    ∃ g ∈ gs, Reads (raw i) g ∧ prod g r ≠ prod g (plusS r i di legal) := by
  obtain ⟨_,T,has,it,⟨p,hp⟩,dis⟩ := spec i (upper di) ri r.val (r.property.1.trans upper) r.property.2 small miss
  obtain ⟨pt,pr⟩ := Finset.mem_inter.mp hp
  exact changing_reader adm di it (sub pr) pt (fun e => ri (e ▸ pr)) (has.mono upper) r legal dis
    (stable_raw di r legal) net

theorem batch_readers {O : ι → Pts n → Bool} {A R D : Pts n} {F : Domain n}
    (adm : Admissible F) (spec : BatchSpec O A R F) (sub : R ⊆ D) (upper : D ⊆ A)
    {gs} (net : Runs O D F gs) (clean : Clean (base D F) gs) (live : ∃ i ∈ D, i ∉ R) :
    ∃ i ∈ D, i ∉ R ∧ 2 ≤ gs.countP (fun g => decide (Reads (raw i) g)) := by
  obtain ⟨j,dj,rj⟩ := live
  obtain ⟨g,hg,read,_⟩ := batch_change adm spec sub upper net dj rj (zeroS D adm)
    (Or.inl (Finset.empty_subset _)) (Finset.notMem_empty _) (by simpa [zeroS] using adm.2.1 j)
  obtain ⟨a,ha,i,di,ri,ra,b,s,nu,⟨z,off⟩,force⟩ := first_read gs net clean simple_base
    (fun i => av_mem ⟨i,rfl⟩) ⟨g,hg,j,dj,rj,read⟩
  obtain ⟨r,small,miss,legal,b0,b1⟩ := controlled_test adm di ri s nu z off
    (fun r hr miss => (spec i (upper di) ri _ (r.property.1.trans upper) r.property.2 hr miss).1)
  obtain ⟨u,hu,ru,change⟩ := batch_change adm spec sub upper net di ri r small miss legal
  refine ⟨i,di,ri,?_⟩
  by_contra! few
  obtain rfl := unique_reader (by omega : gs.countP (fun g => decide (Reads (raw i) g)) ≤ 1) hu ru ha ra
  exact change ((force _ b0).trans (force _ b1).symm)

def omitS {D : Pts n} {F : Domain n} (i : Fin n) (z : Sample (D.erase i) F) : Sample D F :=
  ⟨z.val,z.property.1.trans (Finset.erase_subset ..),z.property.2⟩

theorem omit_off {D : Pts n} {F : Domain n} (i : Fin n) (z : Sample (D.erase i) F) :
    raw i (omitS i z) = false := by
  have off : i ∉ z.val := fun h => (Finset.mem_erase.mp (z.property.1 h)).1 rfl
  simp [omitS,raw,off]

theorem batch_phase {O : ι → Pts n → Bool} {A R : Pts n} {F : Domain n}
    (adm : Admissible F) (spec : BatchSpec O A R F) (D : Pts n) (sub : R ⊆ D) (upper : D ⊆ A)
    (gs) (net : Runs O D F gs) :
    ∃ ts, Runs O R F ts ∧ ts.length + 2 * D.card ≤ gs.length + 2 * R.card := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases live : ∃ i ∈ D, i ∉ R
    · obtain ⟨ts,size,run,clean⟩ := clean_net _ net
      obtain ⟨i,di,ri,reads⟩ := batch_readers adm spec sub upper run clean live
      obtain ⟨rs,ok,saved⟩ := cut_net (B := base D F) ts (C := base (D.erase i) F) (omitS i) (raw i)
        (omit_off i) (fun _ ⟨p,hp⟩ => hp ▸ av_mem ⟨p,rfl⟩) run
      obtain ⟨us,valid,h⟩ := ih (D.erase i) (Finset.erase_ssubset di)
        (fun p hp => Finset.mem_erase.mpr ⟨fun e => ri (e ▸ hp),sub hp⟩)
        ((Finset.erase_subset ..).trans upper) rs ok
      refine ⟨us,valid,?_⟩
      rw [Finset.card_erase_of_mem di] at h
      have := Finset.card_pos.mpr ⟨i,di⟩
      omega
    · push Not at live
      obtain rfl := Finset.Subset.antisymm sub live
      exact ⟨gs,net,le_rfl⟩

theorem has_signal {O : ι → Pts n → Bool} {D T : Pts n} (F : Domain n) (h : Has O D T) :
    ∃ k, targets O D F k = signal D F T := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,funext fun z => hk _ z.property.1⟩

theorem pair_missing {D : Pts n} {F : Domain n} (adm : Admissible F) {i j : Fin n}
    (di : i ∈ D) (dj : j ∈ D) (ne : i ≠ j) : ¬ Av (base D F) (signal D F {i,j}) := by
  have sep (k : Fin n) : ¬ Unary (raw k) (signal D F {i,j}) := by
    by_cases eq : k = i
    · exact unit_separates adm dj (by simp) (eq ▸ ne)
    · exact unit_separates adm di (by simp) eq
  rintro (⟨c,hc⟩ | ⟨_,⟨k,rfl⟩,un⟩)
  · exact sep i ⟨fun _ => c,hc⟩
  · exact sep k un

theorem pair_distinct {D : Pts n} {F : Domain n} (adm : Admissible F) {i j k : Fin n}
    (dk : k ∈ D) (ki : k ≠ i) (kj : k ≠ j) :
    ¬ Unary (signal D F {i,j}) (signal D F {i,k}) := by
  rintro ⟨u,hu⟩
  have z := hu (zeroS D adm)
  have t := hu (unitS adm k dk)
  simp [zeroS,signal,hit] at z
  simp [unitS,signal,hit,ki,kj] at t
  grind

theorem add_pair {O : ι → Pts n → Bool} {D : Pts n} {F : Domain n} {B gs T}
    (h : Has O D T) (missing : ¬ Av B (signal D F T))
    (net : Net B (targets O D F) gs) :
    ∃ ts, ts.length < gs.length ∧ Net (insert (signal D F T) B) (targets O D F) ts := by
  obtain ⟨k,hk⟩ := has_signal F h
  rw [← hk] at missing ⊢
  exact cut_one k gs net missing

theorem pair_omit {D : Pts n} {F : Domain n} (i j : Fin n) :
    Av (base (D.erase i) F) (signal D F {i,j} ∘ omitS i) := by
  have eq : signal D F {i,j} ∘ omitS i = raw j := by
    funext z
    have off : i ∉ z.val := fun h => (Finset.mem_erase.mp (z.property.1 h)).1 rfl
    simp [signal,hit,omitS,raw,off]
  rw [eq]
  exact av_mem ⟨j,rfl⟩

theorem count_read {X} {gs : List (Pair X)} {p : Sig X} {g} (hg : g ∈ gs) (rd : Reads p g) :
    0 < gs.countP (fun a => decide (Reads p a)) := by
  rw [List.countP_eq_length_filter,List.length_pos_iff]
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hg,by simpa using rd⟩)

theorem pin_pair {D : Pts n} {F : Domain n} {i j} (di : i ∈ D) (z : Sample D F)
    (legal : F (insert i z.val)) (on : j ∈ z.val) :
    Stable (raw i) (signal D F {i,j}) z (plusS z i di legal) := by
  left
  simp [signal,hit,plusS,on]

theorem single_move {O : ι → Pts n → Bool} {D T : Pts n} {F : Domain n} (adm : Admissible F)
    {i j k p : Fin n} (di : i ∈ D) (dj : j ∈ D) (dk : k ∈ D) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hrow : Has O D {i,j}) (hcol : Has O D {i,k}) (hpill : Has O D T)
    (it : i ∈ T) (pt : p ∈ T) (pd : p ∈ D) (ip : i ≠ p) (jt : j ∉ T) (kt : k ∉ T)
    (legal : F (insert i {j,k})) {gs} (net : Runs O D F gs) :
    ∃ ts, Runs O (D.erase i) F ts ∧ ts.length + 3 ≤ gs.length := by
  obtain ⟨rs,h1,n1⟩ := add_pair hrow (pair_missing adm di dj ij) net
  have missing : ¬ Av (insert (signal D F {i,j}) (base D F)) (signal D F {i,k}) := by
    rintro (h | ⟨f,hf,un⟩)
    · exact pair_missing adm di dk ik (Or.inl h)
    · rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact pair_distinct adm dk ik.symm jk.symm un
      · exact pair_missing adm di dk ik (Or.inr ⟨f,hf,un⟩)
  obtain ⟨ss,h2,n2⟩ := add_pair hcol missing n1
  let z : Sample D F := ⟨{j,k},Finset.insert_subset dj (Finset.singleton_subset_iff.mpr dk),adm.2.2 _ _ (Finset.subset_insert ..) legal⟩
  have dis : Disjoint z.val T := by simpa [z,Finset.disjoint_insert_left] using And.intro jt kt
  obtain ⟨g,hg,rd,_⟩ := changing_reader adm di it pd pt ip hpill z legal dis (B := insert (signal D F {i,k})
      (insert (signal D F {i,j}) (base D F))) (by
        intro f hf
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact pin_pair di z legal (by simp [z])
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact pin_pair di z legal (by simp [z])
        exact stable_raw di z legal f hf) n2
  obtain ⟨ts,nt,bound⟩ := cut_net ss (C := base (D.erase i) F) (omitS i) (raw i) (omit_off i) (by
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · exact pair_omit i k
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨v,rfl⟩
    · exact pair_omit i j
    · exact av_mem ⟨v,rfl⟩) n2
  have := count_read hg rd
  exact ⟨ts,nt,by omega⟩

def DiagonalSpec (O : ι → Pts n → Bool) (A R : Pts n) (F : Domain n) :=
  ∀ i ∈ A, i ∉ R → ∃ j ∈ R, ∃ k ∈ R, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    Has O A {i,j} ∧ Has O A {i,k} ∧ ∃ T : Pts n, ∃ p ∈ R, Has O A T ∧
    i ∈ T ∧ p ∈ T ∧ i ≠ p ∧ j ∉ T ∧ k ∉ T ∧ F (insert i {j,k})

theorem diagonal_phase {O : ι → Pts n → Bool} {A R : Pts n} {F : Domain n}
    (adm : Admissible F) (spec : DiagonalSpec O A R F) (D : Pts n) (sub : R ⊆ D) (upper : D ⊆ A)
    (gs) (net : Runs O D F gs) :
    ∃ ts, Runs O R F ts ∧ ts.length + 3 * D.card ≤ gs.length + 3 * R.card := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases live : ∃ i ∈ D, i ∉ R
    · obtain ⟨i,di,ri⟩ := live
      obtain ⟨j,jr,k,kr,ij,ik,jk,hr,hc,T,p,pr,hp,it,pt,ip,jt,kt,legal⟩ := spec i (upper di) ri
      obtain ⟨rs,run,size⟩ := single_move adm di (sub jr) (sub kr) ij ik jk (hr.mono upper) (hc.mono upper)
        (hp.mono upper) it pt (sub pr) ip jt kt legal net
      obtain ⟨us,valid,h⟩ := ih (D.erase i) (Finset.erase_ssubset di)
        (fun p hp => Finset.mem_erase.mpr ⟨fun e => ri (e ▸ hp),sub hp⟩)
        ((Finset.erase_subset ..).trans upper) rs run
      refine ⟨us,valid,?_⟩
      rw [Finset.card_erase_of_mem di] at h
      have := Finset.card_pos.mpr ⟨i,di⟩
      omega
    · push Not at live
      obtain rfl := Finset.Subset.antisymm sub live
      exact ⟨gs,net,le_rfl⟩

def firstPromise (P K : Pts n) (s : Pts n) := Disjoint s P ∨ (s ∩ K).card ≤ 1

def armPromise (X : Pts n) (c : Fin n) (s : Pts n) :=
  Disjoint s Xᶜ ∨ (c ∉ s ∧ (s ∩ X).card ≤ 1)

theorem first_adm (P K : Pts n) : Admissible (firstPromise P K) := by
  refine ⟨Or.inl (by simp),fun i => Or.inr ?_,?_⟩
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_singleton i).le
  · intro A B sub h
    rcases h with dis | card
    · exact Or.inl (dis.mono_left sub)
    · exact Or.inr ((Finset.card_le_card (Finset.inter_subset_inter_right sub)).trans card)

theorem arm_adm {X : Pts n} {c : Fin n} (cx : c ∈ X) : Admissible (armPromise X c) := by
  refine ⟨Or.inl (by simp),?_,?_⟩
  · intro i
    by_cases h : i ∈ X
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨by simpa using (fun e : c = i => h (e ▸ cx)),
        (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_singleton i).le⟩
  · intro A B sub h
    rcases h with dis | ⟨miss,card⟩
    · exact Or.inl (dis.mono_left sub)
    · exact Or.inr ⟨fun hc => miss (sub hc),(Finset.card_le_card (Finset.inter_subset_inter_right sub)).trans card⟩

theorem pillar_clear {O : ι → Pts n → Bool} {X s : Pts n} (pill : Pillars O Finset.univ Xᶜ X)
    {i} (ix : i ∈ X) (dis : Disjoint s Xᶜ) (off : i ∉ s) {A R : Pts n} (pr : Xᶜ ⊆ R) :
    ∃ T : Pts n, Has O A T ∧ i ∈ T ∧ (T ∩ R).Nonempty ∧ Disjoint s T := by
  obtain ⟨T,h,it,sub,⟨p,hp⟩⟩ := pill i ix
  obtain ⟨pt,pc⟩ := Finset.mem_inter.mp hp
  refine ⟨T,h.mono (Finset.subset_univ _),it,⟨p,Finset.mem_inter.mpr ⟨pt,pr pc⟩⟩,
    Finset.disjoint_left.mpr ?_⟩
  intro x xs xt
  rcases Finset.mem_insert.mp (sub xt) with rfl | xp
  · exact off xs
  · exact Finset.disjoint_left.mp dis xs xp

section

variable {s : ℕ} (u : GridEmb s s n) (d : Fin s)

def crossPts := lineR u d ∪ lineC u d

def diagonalPts := (Finset.univ.erase d).image (fun i => u (i,i))

def keepPts := crossPts u d ∪ diagonalPts u d

theorem in_cross {i j : Fin s} : u (i,j) ∈ crossPts u d ↔ i = d ∨ j = d := by
  simp only [crossPts,Finset.mem_union,in_row,in_col]

theorem in_diagonal {i j : Fin s} : u (i,j) ∈ diagonalPts u d ↔ i ≠ d ∧ i = j := by
  simp [diagonalPts,Finset.mem_image]
  grind

theorem cross_sub : crossPts u d ⊆ cells u := Finset.union_subset (row_cells ..) (col_cells ..)

theorem keep_sub : keepPts u d ⊆ cells u := by
  apply Finset.union_subset (cross_sub u d)
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact in_cells u i i

theorem center_cross : u (d,d) ∈ crossPts u d := (in_cross u d).mpr (Or.inl rfl)

theorem cross_keep : crossPts u d ⊆ keepPts u d := Finset.subset_union_left

theorem paired_row {i : Fin s} (ne : i ≠ d) :
    lineR u i ∩ ((cells u)ᶜ ∪ keepPts u d) = {u (i,i),u (i,d)} := by
  ext p
  constructor
  · intro h
    obtain ⟨hr,hk⟩ := Finset.mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    have h := (Finset.mem_union.mp hk).resolve_left (fun e => Finset.mem_compl.mp e (in_cells u i j))
    rcases Finset.mem_union.mp h with hc | hd
    · obtain rfl := ((in_cross u d).mp hc).resolve_left ne
      simp
    · obtain rfl := ((in_diagonal u d).mp hd).2
      simp
  · intro hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_inter.mpr ⟨(in_row u).mpr rfl,Finset.mem_union_right _ (Finset.mem_union_right _
        ((in_diagonal u d).mpr ⟨ne,rfl⟩))⟩
    · obtain rfl := Finset.mem_singleton.mp hp
      exact Finset.mem_inter.mpr ⟨(in_row u).mpr rfl,Finset.mem_union_right _ (cross_keep u d
        ((in_cross u d).mpr (Or.inr rfl)))⟩

theorem paired_col {i : Fin s} (ne : i ≠ d) :
    lineC u i ∩ ((cells u)ᶜ ∪ keepPts u d) = {u (i,i),u (d,i)} := by
  ext p
  constructor
  · intro h
    obtain ⟨hc,hk⟩ := Finset.mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    have h := (Finset.mem_union.mp hk).resolve_left (fun e => Finset.mem_compl.mp e (in_cells u j i))
    rcases Finset.mem_union.mp h with hcr | hd
    · obtain rfl := ((in_cross u d).mp hcr).resolve_right ne
      simp
    · obtain rfl := ((in_diagonal u d).mp hd).2
      simp
  · intro hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,Finset.mem_union_right _ (Finset.mem_union_right _
        ((in_diagonal u d).mpr ⟨ne,rfl⟩))⟩
    · obtain rfl := Finset.mem_singleton.mp hp
      exact Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,Finset.mem_union_right _ (cross_keep u d
        ((in_cross u d).mpr (Or.inl rfl)))⟩

theorem row_col_unique {i j : Fin s} {p : Fin n} (hr : p ∈ lineR u i) (hc : p ∈ lineC u j) :
    p = u (i,j) := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
  rw [(in_col u).mp hc]

theorem internal_clear {i j : Fin s} {z : Pts n} (one : (z ∩ cells u).card ≤ 1) (off : u (i,j) ∉ z) :
    Disjoint z (lineR u i) ∨ Disjoint z (lineC u j) := by
  by_contra! bad
  obtain ⟨x,xz,xr⟩ := Finset.not_disjoint_iff.mp bad.1
  obtain ⟨y,yz,yc⟩ := Finset.not_disjoint_iff.mp bad.2
  obtain rfl := Finset.card_le_one.mp one x (Finset.mem_inter.mpr ⟨xz,row_cells u i xr⟩)
    y (Finset.mem_inter.mpr ⟨yz,col_cells u j yc⟩)
  exact off (row_col_unique u xr yc ▸ xz)

theorem first_spec {O : ι → Pts n → Bool}
    (pill : Pillars O Finset.univ (cells u)ᶜ (cells u))
    (rows : ∀ i, Has O Finset.univ (lineR u i)) (cols : ∀ j, Has O Finset.univ (lineC u j)) :
    BatchSpec O Finset.univ ((cells u)ᶜ ∪ keepPts u d) (firstPromise (cells u)ᶜ (keepPts u d)) := by
  intro p _ np z _ hz narrow off
  have px : p ∈ cells u := by
    by_contra h
    exact np (Finset.mem_union_left _ (Finset.mem_compl.mpr h))
  have pk : p ∉ keepPts u d := fun h => np (Finset.mem_union_right _ h)
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp px
  constructor
  · rcases hz with dis | card
    · exact Or.inl (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_compl.mpr (in_cells u i j),dis⟩)
    · exact Or.inr (by rwa [low_inter pk])
  · rcases hz with dis | card
    · exact pillar_clear pill (in_cells u i j) dis off Finset.subset_union_left
    have one : (z ∩ cells u).card ≤ 1 := by
      rcases narrow with sub | small
      · refine (Finset.card_le_card ?_).trans card
        intro x hx
        obtain ⟨xz,xc⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨xz,(Finset.mem_union.mp (sub xz)).resolve_left (fun h => Finset.mem_compl.mp h xc)⟩
      · exact (Finset.card_le_card Finset.inter_subset_left).trans small
    rcases internal_clear u one off with dis | dis
    · exact ⟨lineR u i,rows i,(in_row u).mpr rfl,⟨u (i,d),Finset.mem_inter.mpr ⟨(in_row u).mpr rfl,
        Finset.mem_union_right _ (cross_keep u d ((in_cross u d).mpr (Or.inr rfl)))⟩⟩,dis⟩
    · exact ⟨lineC u j,cols j,(in_col u).mpr rfl,⟨u (d,j),Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,
        Finset.mem_union_right _ (cross_keep u d ((in_cross u d).mpr (Or.inl rfl)))⟩⟩,dis⟩

theorem diagonal_spec {O : ι → Pts n → Bool}
    (pill : Pillars O Finset.univ (cells u)ᶜ (cells u))
    (rows : ∀ i, Has O Finset.univ (lineR u i)) (cols : ∀ j, Has O Finset.univ (lineC u j)) :
    DiagonalSpec O ((cells u)ᶜ ∪ keepPts u d) ((cells u)ᶜ ∪ crossPts u d)
      (firstPromise (cells u)ᶜ (keepPts u d)) := by
  intro p hp miss
  have hd := (Finset.mem_union.mp ((Finset.mem_union.mp hp).resolve_left
    (fun h => miss (Finset.mem_union_left _ h)))).resolve_left (fun h => miss (Finset.mem_union_right _ h))
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
  have ne := (Finset.mem_erase.mp hi).1
  have ia : u (i,i) ≠ u (i,d) := by simpa using ne
  have ib : u (i,i) ≠ u (d,i) := by simpa using ne
  have ab : u (i,d) ≠ u (d,i) := fun e => ne (congrArg Prod.fst (u.injective e))
  obtain ⟨T,has,it,sub,⟨v,hv⟩⟩ := pill _ (in_cells u i i)
  obtain ⟨vt,vp⟩ := Finset.mem_inter.mp hv
  refine ⟨u (i,d),Finset.mem_union_right _ ((in_cross u d).mpr (Or.inr rfl)),
    u (d,i),Finset.mem_union_right _ ((in_cross u d).mpr (Or.inl rfl)),ia,ib,ab,?_,?_,T,v,
    Finset.mem_union_left _ vp,has.mono (Finset.subset_univ _),it,vt,?_,?_,?_,?_⟩
  · rw [← paired_row u d ne]
    exact (rows i).trace (Finset.subset_univ _)
  · rw [← paired_col u d ne]
    exact (cols i).trace (Finset.subset_univ _)
  · intro e
    exact Finset.mem_compl.mp vp (e ▸ in_cells u i i)
  · intro h
    exact ((Finset.mem_insert.mp (sub h)).elim ia.symm (fun e => Finset.mem_compl.mp e (in_cells u i d)))
  · intro h
    exact ((Finset.mem_insert.mp (sub h)).elim ib.symm (fun e => Finset.mem_compl.mp e (in_cells u d i)))
  · left
    simp [Finset.disjoint_insert_left,in_cells]

theorem pure_of_narrow {X z : Pts n} {c : Fin n} (off : c ∉ z)
    (narrow : Narrow (insert c Xᶜ) z) (mixed : ¬ Disjoint z Xᶜ) : z ⊆ Xᶜ := by
  intro x xz
  rcases narrow with sub | card
  · exact (Finset.mem_insert.mp (sub xz)).resolve_left (fun e => off (e ▸ xz))
  · obtain ⟨y,yz,yp⟩ := Finset.not_disjoint_iff.mp mixed
    exact (Finset.card_le_one.mp card x xz y yz) ▸ yp

theorem arm_spec {O : ι → Pts n → Bool}
    (pill : Pillars O Finset.univ (cells u)ᶜ (cells u))
    (rows : ∀ i, Has O Finset.univ (lineR u i)) (cols : ∀ j, Has O Finset.univ (lineC u j)) :
    BatchSpec O ((cells u)ᶜ ∪ crossPts u d) (insert (u (d,d)) (cells u)ᶜ)
      (armPromise (cells u) (u (d,d))) := by
  intro p pa pr z _ hz narrow off
  have pc : p ∈ crossPts u d := (Finset.mem_union.mp pa).resolve_left (fun h => pr (Finset.mem_insert_of_mem h))
  have px := cross_sub u d pc
  have ne : u (d,d) ≠ p := fun e => pr (e ▸ Finset.mem_insert_self ..)
  by_cases dis : Disjoint z (cells u)ᶜ
  · exact ⟨Or.inl (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_compl.mpr px,dis⟩),
      pillar_clear pill px dis off (Finset.subset_insert ..)⟩
  · obtain ⟨coff,_⟩ := hz.resolve_left dis
    have sub := pure_of_narrow coff narrow dis
    have zx : Disjoint z (cells u) := Finset.disjoint_left.mpr (fun _ h => Finset.mem_compl.mp (sub h))
    have card : (insert p z ∩ cells u).card ≤ 1 := by
      apply (Finset.card_le_card (t := {p}) ?_).trans (Finset.card_singleton p).le
      intro v hv
      obtain ⟨vm,vx⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp vm).resolve_right (fun vz => Finset.disjoint_left.mp zx vz vx))
    refine ⟨Or.inr ⟨by simpa [ne] using coff,card⟩,?_⟩
    rcases Finset.mem_union.mp pc with hr | hc
    · exact ⟨lineR u d,(rows d).mono (Finset.subset_univ _),hr,
        ⟨_,Finset.mem_inter.mpr ⟨(in_row u).mpr rfl,Finset.mem_insert_self ..⟩⟩,zx.mono_right (row_cells u d)⟩
    · exact ⟨lineC u d,(cols d).mono (Finset.subset_univ _),hc,
        ⟨_,Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,Finset.mem_insert_self ..⟩⟩,zx.mono_right (col_cells u d)⟩

theorem arm_first {z : Pts n} (h : armPromise (cells u) (u (d,d)) z) :
    firstPromise (cells u)ᶜ (keepPts u d) z := by
  rcases h with dis | ⟨_,card⟩
  · exact Or.inl dis
  · exact Or.inr ((Finset.card_le_card (Finset.inter_subset_inter_left (keep_sub u d))).trans card)

theorem finish_center {O : ι → Pts n → Bool} {X : Pts n} {c : Fin n} (cx : c ∈ X)
    (pill : Pillars O Finset.univ Xᶜ X) {gs}
    (net : Runs O (insert c Xᶜ) (armPromise X c) gs) :
    ∃ ts, Net (inputs Xᶜ (freeZone n)) (vals O Xᶜ (freeZone n)) ts ∧ ts.length + 1 ≤ gs.length := by
  let D := insert c Xᶜ
  let F := armPromise X c
  have adm : Admissible F := arm_adm cx
  have cd : c ∈ D := Finset.mem_insert_self ..
  obtain ⟨T,has,ct,_,⟨p,hp⟩⟩ := pill c cx
  obtain ⟨pt,pc⟩ := Finset.mem_inter.mp hp
  have ne : c ≠ p := fun e => Finset.mem_compl.mp pc (e ▸ cx)
  let z := zeroS D adm
  have legal : F (insert c z.val) := by simpa [z,zeroS] using adm.2.1 c
  obtain ⟨g,hg,rd,_⟩ := changing_reader adm cd ct (Finset.mem_insert_of_mem pc) pt ne (has.mono (Finset.subset_univ _))
    z legal (by simp [z,zeroS]) (stable_raw cd z legal) net
  let j : Row Xᶜ (freeZone n) → Sample D F := fun r => ⟨r.val,r.property.1.trans (Finset.subset_insert ..),
    Or.inr ⟨fun hc => Finset.mem_compl.mp (r.property.1 hc) cx,by
      have dis : Disjoint r.val X := Finset.disjoint_left.mpr (fun _ h => Finset.mem_compl.mp (r.property.1 h))
      simp [Finset.disjoint_iff_inter_eq_empty.mp dis]⟩⟩
  obtain ⟨ts,run,bound⟩ := cut_net (B := base D F) gs (C := inputs Xᶜ (freeZone n)) j (raw c)
    (fun r => by
      have off : c ∉ r.val := fun hc => Finset.mem_compl.mp (r.property.1 hc) cx
      simp [raw,j,off]) (fun _ ⟨p,hp⟩ => hp ▸ av_mem ⟨p,rfl⟩) net
  have := count_read hg rd
  exact ⟨ts,run,by omega⟩

theorem diagonal_size :
    ((cells u)ᶜ ∪ keepPts u d).card + 1 = ((cells u)ᶜ ∪ crossPts u d).card + s := by
  have split : (cells u)ᶜ ∪ keepPts u d = ((cells u)ᶜ ∪ crossPts u d) ∪ diagonalPts u d := by
    rw [keepPts,Finset.union_assoc]
  have dis : Disjoint ((cells u)ᶜ ∪ crossPts u d) (diagonalPts u d) := by
    apply Finset.disjoint_left.mpr
    intro p h hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    have ne := (Finset.mem_erase.mp hi).1
    rcases Finset.mem_union.mp h with hp | hp
    · exact Finset.mem_compl.mp hp (in_cells u i i)
    · exact ((in_cross u d).mp hp).elim ne ne
  have inj : Function.Injective (fun i : Fin s => u (i,i)) := fun _ _ h => congrArg Prod.fst (u.injective h)
  rw [split,Finset.card_union_of_disjoint dis,diagonalPts,Finset.card_image_of_injective _ inj,
    Finset.card_erase_of_mem (Finset.mem_univ d),Finset.card_univ,Fintype.card_fin]
  have := d.isLt
  omega

theorem square_layer {O : ι → Pts n → Bool} (hs : 2 ≤ s)
    (pill : Pillars O Finset.univ (cells u)ᶜ (cells u))
    (rows : ∀ i, Has O Finset.univ (lineR u i)) (cols : ∀ j, Has O Finset.univ (lineC u j))
    (gs) (net : Net (inputs Finset.univ (freeZone n)) (vals O Finset.univ (freeZone n)) gs) :
    ∃ ts, Net (inputs (cells u)ᶜ (freeZone n)) (vals O (cells u)ᶜ (freeZone n)) ts ∧
      ts.length + 2*s*s + s ≤ gs.length + 2 := by
  let d : Fin s := ⟨0,by omega⟩
  let X := cells u
  let P := Xᶜ
  let c := u (d,d)
  let A := P ∪ keepPts u d
  let E := P ∪ crossPts u d
  let R := insert c P
  let F := firstPromise P (keepPts u d)
  let G := armPromise X c
  have ea : E ⊆ A := Finset.union_subset_union_right (cross_keep u d)
  have re : R ⊆ E := Finset.insert_subset (Finset.mem_union_right _ (center_cross u d)) Finset.subset_union_left
  let j : Sample Finset.univ F → Row Finset.univ (freeZone n) := fun z => ⟨z.val,z.property.1,fun _ _ _ _ _ h => h.elim⟩
  obtain ⟨s0,l0,n0⟩ := map_net (B := inputs Finset.univ (freeZone n)) (C := base Finset.univ F) gs j
    (fun _ ⟨p,hp⟩ => hp ▸ av_mem ⟨p,rfl⟩) net
  obtain ⟨s1,n1,l1⟩ := batch_phase (first_adm ..) (first_spec u d pill rows cols) Finset.univ
    (Finset.subset_univ A) (by rfl) s0 n0
  obtain ⟨s2,n2,l2⟩ := diagonal_phase (first_adm ..) (diagonal_spec u d pill rows cols) A ea (by rfl) s1 n1
  obtain ⟨s3,l3,n3⟩ := restrict_run (G := G) (by rfl : E ⊆ E) (fun _ _ => arm_first u d) n2
  obtain ⟨s4,n4,l4⟩ := batch_phase (arm_adm (in_cells u d d)) (arm_spec u d pill rows cols) E re (by rfl) s3 n3
  obtain ⟨ts,nt,l5⟩ := finish_center (in_cells u d d) pill n4
  refine ⟨ts,nt,?_⟩
  have ad : A.card + 1 = E.card + s := diagonal_size u d
  have rc : R.card = P.card + 1 := Finset.card_insert_of_notMem (Finset.notMem_compl.mpr (in_cells u d d))
  have total : P.card + s*s = n := by
    have card : X.card = s*s := by simp [X,cells]
    rw [← card]
    simpa only [Fintype.card_fin] using Finset.card_compl_add_card X
  change s1.length + 2 * Finset.univ.card ≤ s0.length + 2 * A.card at l1
  change s2.length + 3 * A.card ≤ s1.length + 3 * E.card at l2
  change s4.length + 2 * E.card ≤ s3.length + 2 * R.card at l4
  simp only [Finset.card_univ,Fintype.card_fin] at l1
  rw [Nat.mul_assoc]
  omega

end

variable {a s : ℕ}

theorem square_grid_step {gates : List Gate} {r t p} (fan : Valid gates)
    (good : GridSpec (a := a+1) (b := s) (c := s) gates r t p)
    (ha : 1 ≤ a) (hs : 2 ≤ s) :
    ∃ (small : List Gate) (r' : Fin a → Fin s → ℕ) (t' : Fin a → Fin s → ℕ) (p' : Fin s → Fin s → ℕ),
      Valid small ∧ GridSpec small r' t' p' ∧ small.countP paid + 2*s*s + s ≤ gates.countP paid + 2 := by
  obtain ⟨gs,size,net⟩ := start_net ((a+1)*(s*s)) gates fan
  obtain ⟨rows,cols,pill⟩ := has_grid_lines good ha
  obtain ⟨ts,run,saved⟩ := square_layer (topEmb a s s) hs pill rows cols gs net
  obtain ⟨small,o,valid,bound,works⟩ := realize_layer gates run
  refine ⟨small,fun l i => o (r l.castSucc i),fun l j => o (t l.castSucc j),fun i j => o (p i j),
    valid,⟨?_,?_,?_⟩,by omega⟩
  · intro l i x
    rw [works,good.1]
    simp [extend]
  · intro l j x
    rw [works,good.2.1]
    simp [extend]
  · intro i j x
    rw [works,good.2.2]
    simp [Fin.exists_fin_succ',extend]

theorem square_grid_lower (a s : ℕ) (ha : 2 ≤ a) (hs : 2 ≤ s) :
    ∀ (gates : List Gate) (r t : Fin a → Fin s → ℕ) (p : Fin s → Fin s → ℕ),
      Valid gates → GridSpec gates r t p → (2*a+1)*s*s + a*s + 4 ≤ gates.countP paid + 6*s + 2*a := by
  induction a,ha using Nat.le_induction with
  | base =>
    intro gates r t p fan good
    have h := grid_lower 2 s s (by decide) hs (by rfl) gates r t p fan good
    omega
  | succ a ha ih =>
    intro gates r t p fan good
    obtain ⟨small,r',t',p',valid,ok,saved⟩ := square_grid_step fan good (by omega) hs
    have bound := ih small r' t' p' valid ok
    rw [show (2*(a+1)+1)*s*s = (2*a+1)*s*s + 2*s*s by ring, show (a+1)*s = a*s + s by ring]
    omega

end PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsquare_aux


namespace PEqualNP.Outside.L_meta_139299_aux

theorem L_meta_tmpsquare : ∀ (a s : ℕ), 2 ≤ a → 2 ≤ s →
    ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (orow : Fin a → Fin s → ℕ) (ocol : Fin a → Fin s → ℕ) (opil : Fin s → Fin s → ℕ),
      (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ (l : Fin a) (i : Fin s) (x : Fin a → Fin s → Fin s → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, orow l i⟩ (List.ofFn (fun k : Fin (a * (s * s)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ j : Fin s, x l i j = true)) →
      (∀ (l : Fin a) (j : Fin s) (x : Fin a → Fin s → Fin s → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, ocol l j⟩ (List.ofFn (fun k : Fin (a * (s * s)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ i : Fin s, x l i j = true)) →
      (∀ (i : Fin s) (j : Fin s) (x : Fin a → Fin s → Fin s → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, opil i j⟩ (List.ofFn (fun k : Fin (a * (s * s)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ l : Fin a, x l i j = true)) →
      (2 * a + 1) * s * s + a * s + 4 + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + 6 * s + 2 * a := by
  intro a s ha hs gates orow ocol opil fan hr hc hp
  have h := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsquare_aux.square_grid_lower a s ha hs gates orow ocol opil fan ⟨hr,hc,hp⟩
  have count := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux.paid_count gates
  omega

end PEqualNP.Outside.L_meta_139299_aux

namespace PEqualNP.Outside.L_meta_139299_aux.L_meta_tmprect_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux
open PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpcube_aux
open PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpsquare_aux
open scoped Classical

variable {n : ℕ} {ι : Type}

section

variable {s t : ℕ} (u : GridEmb s t n) (v : Fin s ↪ Fin t) (d : Fin s)

def rect_crossPts := lineR u d ∪ lineC u (v d)

def rect_diagonalPts := (Finset.univ.erase d).image (fun i => u (i,v i))

def rect_keepPts := rect_crossPts u v d ∪ rect_diagonalPts u v d

theorem rect_in_cross {i : Fin s} {j : Fin t} : u (i,j) ∈ rect_crossPts u v d ↔ i = d ∨ j = v d := by
  simp only [rect_crossPts,Finset.mem_union,in_row,in_col]

theorem rect_in_diagonal {i : Fin s} {j : Fin t} : u (i,j) ∈ rect_diagonalPts u v d ↔ i ≠ d ∧ v i = j := by
  simp [rect_diagonalPts,Finset.mem_image]

theorem rect_cross_sub : rect_crossPts u v d ⊆ cells u := Finset.union_subset (row_cells ..) (col_cells ..)

theorem rect_keep_sub : rect_keepPts u v d ⊆ cells u := by
  apply Finset.union_subset (rect_cross_sub u v d)
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact in_cells u i (v i)

theorem rect_center_cross : u (d,v d) ∈ rect_crossPts u v d := (rect_in_cross u v d).mpr (Or.inl rfl)

theorem rect_cross_keep : rect_crossPts u v d ⊆ rect_keepPts u v d := Finset.subset_union_left

theorem rect_paired_row {i : Fin s} (ne : i ≠ d) :
    lineR u i ∩ ((cells u)ᶜ ∪ rect_keepPts u v d) = {u (i,v i),u (i,v d)} := by
  ext p
  constructor
  · intro h
    obtain ⟨hr,hk⟩ := Finset.mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    have h := (Finset.mem_union.mp hk).resolve_left (fun e => Finset.mem_compl.mp e (in_cells u i j))
    rcases Finset.mem_union.mp h with hc | hd
    · obtain rfl := ((rect_in_cross u v d).mp hc).resolve_left ne
      simp
    · obtain rfl := ((rect_in_diagonal u v d).mp hd).2
      simp
  · intro hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_inter.mpr ⟨(in_row u).mpr rfl,Finset.mem_union_right _ (Finset.mem_union_right _
        ((rect_in_diagonal u v d).mpr ⟨ne,rfl⟩))⟩
    · obtain rfl := Finset.mem_singleton.mp hp
      exact Finset.mem_inter.mpr ⟨(in_row u).mpr rfl,Finset.mem_union_right _ (rect_cross_keep u v d
        ((rect_in_cross u v d).mpr (Or.inr rfl)))⟩

theorem rect_paired_col {i : Fin s} (ne : i ≠ d) :
    lineC u (v i) ∩ ((cells u)ᶜ ∪ rect_keepPts u v d) = {u (i,v i),u (d,v i)} := by
  ext p
  constructor
  · intro h
    obtain ⟨hc,hk⟩ := Finset.mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    have h := (Finset.mem_union.mp hk).resolve_left (fun e => Finset.mem_compl.mp e (in_cells u j (v i)))
    rcases Finset.mem_union.mp h with hcr | hd
    · obtain rfl := ((rect_in_cross u v d).mp hcr).resolve_right (fun h => ne (v.injective h))
      simp
    · obtain rfl := v.injective ((rect_in_diagonal u v d).mp hd).2
      simp
  · intro hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,Finset.mem_union_right _ (Finset.mem_union_right _
        ((rect_in_diagonal u v d).mpr ⟨ne,rfl⟩))⟩
    · obtain rfl := Finset.mem_singleton.mp hp
      exact Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,Finset.mem_union_right _ (rect_cross_keep u v d
        ((rect_in_cross u v d).mpr (Or.inl rfl)))⟩

theorem rect_row_col_unique {i : Fin s} {j : Fin t} {p : Fin n} (hr : p ∈ lineR u i) (hc : p ∈ lineC u j) :
    p = u (i,j) := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
  rw [(in_col u).mp hc]

theorem rect_internal_clear {i : Fin s} {j : Fin t} {z : Pts n} (one : (z ∩ cells u).card ≤ 1) (off : u (i,j) ∉ z) :
    Disjoint z (lineR u i) ∨ Disjoint z (lineC u j) := by
  by_contra! bad
  obtain ⟨x,xz,xr⟩ := Finset.not_disjoint_iff.mp bad.1
  obtain ⟨y,yz,yc⟩ := Finset.not_disjoint_iff.mp bad.2
  obtain rfl := Finset.card_le_one.mp one x (Finset.mem_inter.mpr ⟨xz,row_cells u i xr⟩)
    y (Finset.mem_inter.mpr ⟨yz,col_cells u j yc⟩)
  exact off (rect_row_col_unique u xr yc ▸ xz)

theorem rect_first_spec {O : ι → Pts n → Bool}
    (pill : Pillars O Finset.univ (cells u)ᶜ (cells u))
    (rows : ∀ i, Has O Finset.univ (lineR u i)) (cols : ∀ j, Has O Finset.univ (lineC u j)) :
    BatchSpec O Finset.univ ((cells u)ᶜ ∪ rect_keepPts u v d) (firstPromise (cells u)ᶜ (rect_keepPts u v d)) := by
  intro p _ np z _ hz narrow off
  have px : p ∈ cells u := by
    by_contra h
    exact np (Finset.mem_union_left _ (Finset.mem_compl.mpr h))
  have pk : p ∉ rect_keepPts u v d := fun h => np (Finset.mem_union_right _ h)
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp px
  constructor
  · rcases hz with dis | card
    · exact Or.inl (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_compl.mpr (in_cells u i j),dis⟩)
    · exact Or.inr (by rwa [low_inter pk])
  · rcases hz with dis | card
    · exact pillar_clear pill (in_cells u i j) dis off Finset.subset_union_left
    have one : (z ∩ cells u).card ≤ 1 := by
      rcases narrow with sub | small
      · refine (Finset.card_le_card ?_).trans card
        intro x hx
        obtain ⟨xz,xc⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨xz,(Finset.mem_union.mp (sub xz)).resolve_left (fun h => Finset.mem_compl.mp h xc)⟩
      · exact (Finset.card_le_card Finset.inter_subset_left).trans small
    rcases rect_internal_clear u one off with dis | dis
    · exact ⟨lineR u i,rows i,(in_row u).mpr rfl,⟨u (i,v d),Finset.mem_inter.mpr ⟨(in_row u).mpr rfl,
        Finset.mem_union_right _ (rect_cross_keep u v d ((rect_in_cross u v d).mpr (Or.inr rfl)))⟩⟩,dis⟩
    · exact ⟨lineC u j,cols j,(in_col u).mpr rfl,⟨u (d,j),Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,
        Finset.mem_union_right _ (rect_cross_keep u v d ((rect_in_cross u v d).mpr (Or.inl rfl)))⟩⟩,dis⟩

theorem rect_diagonal_spec {O : ι → Pts n → Bool}
    (pill : Pillars O Finset.univ (cells u)ᶜ (cells u))
    (rows : ∀ i, Has O Finset.univ (lineR u i)) (cols : ∀ j, Has O Finset.univ (lineC u j)) :
    DiagonalSpec O ((cells u)ᶜ ∪ rect_keepPts u v d) ((cells u)ᶜ ∪ rect_crossPts u v d)
      (firstPromise (cells u)ᶜ (rect_keepPts u v d)) := by
  intro p hp miss
  have hd := (Finset.mem_union.mp ((Finset.mem_union.mp hp).resolve_left
    (fun h => miss (Finset.mem_union_left _ h)))).resolve_left (fun h => miss (Finset.mem_union_right _ h))
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
  have ne := (Finset.mem_erase.mp hi).1
  have ia : u (i,v i) ≠ u (i,v d) := by simpa using ne
  have ib : u (i,v i) ≠ u (d,v i) := by simpa using ne
  have ab : u (i,v d) ≠ u (d,v i) := fun e => ne (congrArg Prod.fst (u.injective e))
  obtain ⟨T,has,it,sub,⟨w,hv⟩⟩ := pill _ (in_cells u i (v i))
  obtain ⟨vt,vp⟩ := Finset.mem_inter.mp hv
  refine ⟨u (i,v d),Finset.mem_union_right _ ((rect_in_cross u v d).mpr (Or.inr rfl)),
    u (d,v i),Finset.mem_union_right _ ((rect_in_cross u v d).mpr (Or.inl rfl)),ia,ib,ab,?_,?_,T,w,
    Finset.mem_union_left _ vp,has.mono (Finset.subset_univ _),it,vt,?_,?_,?_,?_⟩
  · rw [← rect_paired_row u v d ne]
    exact (rows i).trace (Finset.subset_univ _)
  · rw [← rect_paired_col u v d ne]
    exact (cols (v i)).trace (Finset.subset_univ _)
  · intro e
    exact Finset.mem_compl.mp vp (e ▸ in_cells u i (v i))
  · intro h
    exact ((Finset.mem_insert.mp (sub h)).elim ia.symm (fun e => Finset.mem_compl.mp e (in_cells u i (v d))))
  · intro h
    exact ((Finset.mem_insert.mp (sub h)).elim ib.symm (fun e => Finset.mem_compl.mp e (in_cells u d (v i))))
  · left
    simp [Finset.disjoint_insert_left,in_cells]

theorem rect_arm_spec {O : ι → Pts n → Bool}
    (pill : Pillars O Finset.univ (cells u)ᶜ (cells u))
    (rows : ∀ i, Has O Finset.univ (lineR u i)) (cols : ∀ j, Has O Finset.univ (lineC u j)) :
    BatchSpec O ((cells u)ᶜ ∪ rect_crossPts u v d) (insert (u (d,v d)) (cells u)ᶜ)
      (armPromise (cells u) (u (d,v d))) := by
  intro p pa pr z _ hz narrow off
  have pc : p ∈ rect_crossPts u v d := (Finset.mem_union.mp pa).resolve_left (fun h => pr (Finset.mem_insert_of_mem h))
  have px := rect_cross_sub u v d pc
  have ne : u (d,v d) ≠ p := fun e => pr (e ▸ Finset.mem_insert_self ..)
  by_cases dis : Disjoint z (cells u)ᶜ
  · exact ⟨Or.inl (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_compl.mpr px,dis⟩),
      pillar_clear pill px dis off (Finset.subset_insert ..)⟩
  · obtain ⟨coff,_⟩ := hz.resolve_left dis
    have sub := pure_of_narrow coff narrow dis
    have zx : Disjoint z (cells u) := Finset.disjoint_left.mpr (fun _ h => Finset.mem_compl.mp (sub h))
    have card : (insert p z ∩ cells u).card ≤ 1 := by
      apply (Finset.card_le_card (t := {p}) ?_).trans (Finset.card_singleton p).le
      intro v hv
      obtain ⟨vm,vx⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp vm).resolve_right (fun vz => Finset.disjoint_left.mp zx vz vx))
    refine ⟨Or.inr ⟨by simpa [ne] using coff,card⟩,?_⟩
    rcases Finset.mem_union.mp pc with hr | hc
    · exact ⟨lineR u d,(rows d).mono (Finset.subset_univ _),hr,
        ⟨_,Finset.mem_inter.mpr ⟨(in_row u).mpr rfl,Finset.mem_insert_self ..⟩⟩,zx.mono_right (row_cells u d)⟩
    · exact ⟨lineC u (v d),(cols (v d)).mono (Finset.subset_univ _),hc,
        ⟨_,Finset.mem_inter.mpr ⟨(in_col u).mpr rfl,Finset.mem_insert_self ..⟩⟩,zx.mono_right (col_cells u (v d))⟩

theorem rect_arm_first {z : Pts n} (h : armPromise (cells u) (u (d,v d)) z) :
    firstPromise (cells u)ᶜ (rect_keepPts u v d) z := by
  rcases h with dis | ⟨_,card⟩
  · exact Or.inl dis
  · exact Or.inr ((Finset.card_le_card (Finset.inter_subset_inter_left (rect_keep_sub u v d))).trans card)

theorem rect_diagonal_size :
    ((cells u)ᶜ ∪ rect_keepPts u v d).card + 1 = ((cells u)ᶜ ∪ rect_crossPts u v d).card + s := by
  have split : (cells u)ᶜ ∪ rect_keepPts u v d = ((cells u)ᶜ ∪ rect_crossPts u v d) ∪ rect_diagonalPts u v d := by
    rw [rect_keepPts,Finset.union_assoc]
  have dis : Disjoint ((cells u)ᶜ ∪ rect_crossPts u v d) (rect_diagonalPts u v d) := by
    apply Finset.disjoint_left.mpr
    intro p h hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    have ne := (Finset.mem_erase.mp hi).1
    rcases Finset.mem_union.mp h with hp | hp
    · exact Finset.mem_compl.mp hp (in_cells u i (v i))
    · exact ((rect_in_cross u v d).mp hp).elim ne (fun h => ne (v.injective h))
  have inj : Function.Injective (fun i : Fin s => u (i,v i)) := fun _ _ h => congrArg Prod.fst (u.injective h)
  rw [split,Finset.card_union_of_disjoint dis,rect_diagonalPts,Finset.card_image_of_injective _ inj,
    Finset.card_erase_of_mem (Finset.mem_univ d),Finset.card_univ,Fintype.card_fin]
  have := d.isLt
  omega

include v in
theorem rect_layer {O : ι → Pts n → Bool} (hs : 2 ≤ s)
    (pill : Pillars O Finset.univ (cells u)ᶜ (cells u))
    (rows : ∀ i, Has O Finset.univ (lineR u i)) (cols : ∀ j, Has O Finset.univ (lineC u j))
    (gs) (net : Net (inputs Finset.univ (freeZone n)) (vals O Finset.univ (freeZone n)) gs) :
    ∃ ts, Net (inputs (cells u)ᶜ (freeZone n)) (vals O (cells u)ᶜ (freeZone n)) ts ∧
      ts.length + 2*s*t + s ≤ gs.length + 2 := by
  let d : Fin s := ⟨0,by omega⟩
  let X := cells u
  let P := Xᶜ
  let c := u (d,v d)
  let A := P ∪ rect_keepPts u v d
  let E := P ∪ rect_crossPts u v d
  let R := insert c P
  let F := firstPromise P (rect_keepPts u v d)
  let G := armPromise X c
  have ea : E ⊆ A := Finset.union_subset_union_right (rect_cross_keep u v d)
  have re : R ⊆ E := Finset.insert_subset (Finset.mem_union_right _ (rect_center_cross u v d)) Finset.subset_union_left
  let j : Sample Finset.univ F → Row Finset.univ (freeZone n) := fun z => ⟨z.val,z.property.1,fun _ _ _ _ _ h => h.elim⟩
  obtain ⟨s0,l0,n0⟩ := map_net (B := inputs Finset.univ (freeZone n)) (C := base Finset.univ F) gs j
    (fun _ ⟨p,hp⟩ => hp ▸ av_mem ⟨p,rfl⟩) net
  obtain ⟨s1,n1,l1⟩ := batch_phase (first_adm ..) (rect_first_spec u v d pill rows cols) Finset.univ
    (Finset.subset_univ A) (by rfl) s0 n0
  obtain ⟨s2,n2,l2⟩ := diagonal_phase (first_adm ..) (rect_diagonal_spec u v d pill rows cols) A ea (by rfl) s1 n1
  obtain ⟨s3,l3,n3⟩ := restrict_run (G := G) (by rfl : E ⊆ E) (fun _ _ => rect_arm_first u v d) n2
  obtain ⟨s4,n4,l4⟩ := batch_phase (arm_adm (in_cells u d (v d))) (rect_arm_spec u v d pill rows cols) E re (by rfl) s3 n3
  obtain ⟨ts,nt,l5⟩ := finish_center (in_cells u d (v d)) pill n4
  refine ⟨ts,nt,?_⟩
  have ad : A.card + 1 = E.card + s := rect_diagonal_size u v d
  have rc : R.card = P.card + 1 := Finset.card_insert_of_notMem (Finset.notMem_compl.mpr (in_cells u d (v d)))
  have total : P.card + s*t = n := by
    have card : X.card = s*t := by simp [X,cells]
    rw [← card]
    simpa only [Fintype.card_fin] using Finset.card_compl_add_card X
  change s1.length + 2 * Finset.univ.card ≤ s0.length + 2 * A.card at l1
  change s2.length + 3 * A.card ≤ s1.length + 3 * E.card at l2
  change s4.length + 2 * E.card ≤ s3.length + 2 * R.card at l4
  simp only [Finset.card_univ,Fintype.card_fin] at l1
  rw [Nat.mul_assoc]
  omega

end

variable {a s t : ℕ}

theorem rect_grid_step {gates : List Gate} {r w p} (fan : Valid gates)
    (good : GridSpec (a := a+1) (b := s) (c := t) gates r w p)
    (ha : 1 ≤ a) (hs : 2 ≤ s) (hle : s ≤ t) :
    ∃ (small : List Gate) (r' : Fin a → Fin s → ℕ) (t' : Fin a → Fin t → ℕ) (p' : Fin s → Fin t → ℕ),
      Valid small ∧ GridSpec small r' t' p' ∧ small.countP paid + 2*s*t + s ≤ gates.countP paid + 2 := by
  obtain ⟨gs,size,net⟩ := start_net ((a+1)*(s*t)) gates fan
  obtain ⟨rows,cols,pill⟩ := has_grid_lines good ha
  obtain ⟨ts,run,saved⟩ := rect_layer (topEmb a s t) (Fin.castLEEmb hle) hs pill rows cols gs net
  obtain ⟨small,o,valid,bound,works⟩ := realize_layer gates run
  refine ⟨small,fun l i => o (r l.castSucc i),fun l j => o (w l.castSucc j),fun i j => o (p i j),
    valid,⟨?_,?_,?_⟩,by omega⟩
  · intro l i x
    rw [works,good.1]
    simp [extend]
  · intro l j x
    rw [works,good.2.1]
    simp [extend]
  · intro i j x
    rw [works,good.2.2]
    simp [Fin.exists_fin_succ',extend]

theorem rect_grid_lower (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : b ≤ c) :
    ∀ (gates : List Gate) (r : Fin a → Fin b → ℕ) (t : Fin a → Fin c → ℕ) (p : Fin b → Fin c → ℕ),
      Valid gates → GridSpec gates r t p →
      (2*a+1)*b*c + (a-2)*(b-2) ≤ gates.countP paid + 2*b + 2*c := by
  induction a,ha using Nat.le_induction with
  | base =>
    intro gates r t p fan good
    simpa using grid_lower 2 b c (by decide) hb hc gates r t p fan good
  | succ a ha ih =>
    intro gates r t p fan good
    obtain ⟨small,r',t',p',valid,ok,saved⟩ := rect_grid_step fan good (by omega) hb hc
    have bound := ih small r' t' p' valid ok
    rw [show (2*(a+1)+1)*b*c = (2*a+1)*b*c + 2*b*c by ring,
      show (a+1-2)*(b-2) = (a-2)*(b-2)+(b-2) by
        rw [show a+1-2 = (a-2)+1 by omega, Nat.add_mul,one_mul]]
    omega

end PEqualNP.Outside.L_meta_139299_aux.L_meta_tmprect_aux


namespace PEqualNP.Outside.L_meta_139299_aux

theorem L_meta_tmprect : ∀ (a b c : ℕ), 2 ≤ a → 2 ≤ b → b ≤ c →
    ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (orow : Fin a → Fin b → ℕ) (ocol : Fin a → Fin c → ℕ) (opil : Fin b → Fin c → ℕ),
      (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ (l : Fin a) (i : Fin b) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, orow l i⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ j : Fin c, x l i j = true)) →
      (∀ (l : Fin a) (j : Fin c) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, ocol l j⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ i : Fin b, x l i j = true)) →
      (∀ (i : Fin b) (j : Fin c) (x : Fin a → Fin b → Fin c → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, opil i j⟩ (List.ofFn (fun k : Fin (a * (b * c)) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)) = decide (∃ l : Fin a, x l i j = true)) →
      (2 * a + 1) * b * c + (a - 2) * (b - 2) + PEqualNP.NotBracket.notCount ⟨gates, 0⟩ ≤ gates.length + 2 * b + 2 * c := by
  intro a b c ha hb hc gates r t p fan hr ht hp
  have h := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmprect_aux.rect_grid_lower a b c ha hb hc gates r t p fan ⟨hr,ht,hp⟩
  have count := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmpproj_aux.paid_count gates
  omega

end PEqualNP.Outside.L_meta_139299_aux

namespace PEqualNP.Outside.L_meta_139299_aux

theorem pairBits {m n : ℕ} {α : Type*} (f : Fin m → Fin n → α) :
    (List.ofFn fun p : Fin (m * n) =>
      f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) =
    (List.ofFn fun i => List.ofFn (f i)).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h (hij : i.val * n + j.val < m * n) :
      (⟨i.val * n + j.val, hij⟩ : Fin (m * n)) =
      finProdFinEquiv (i, j) := by
    apply Fin.ext
    change i.val * n + j.val = j.val + n * i.val
    ac_rfl
  rw [h, Equiv.symm_apply_apply]

theorem cubeBits {a b c : ℕ} (x : Fin a → Fin b → Fin c → Bool) :
    (List.ofFn fun p : Fin (a * (b * c)) =>
      x (finProdFinEquiv.symm p).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2) =
    (List.ofFn fun i => (List.ofFn fun j => List.ofFn (x i j)).flatten).flatten := by
  rw [pairBits (fun i (p : Fin (b * c)) =>
    x i (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  exact pairBits (x i)

end PEqualNP.Outside.L_meta_139299_aux

theorem PEqualNP.Outside.L_meta_139299 : ∀ (a b c : ℕ), 2 ≤ a → 2 ≤ b → b ≤ c →
  ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (outA : Fin b → Fin c → ℕ) (outB : Fin a → Fin c → ℕ)
    (outC : Fin a → Fin b → ℕ),
  (∀ g ∈ gs, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
    g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
    g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
  (∀ x : Fin a → Fin b → Fin c → Bool,
    let bits : List Bool :=
      (List.ofFn (fun i : Fin a =>
        (List.ofFn (fun j : Fin b => List.ofFn (x i j))).flatten)).flatten
    let readWire : ℕ → Bool := fun w =>
      PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, w⟩ bits
    (∀ j k, readWire (outA j k) = decide (∃ i, x i j k = true)) ∧
    (∀ i k, readWire (outB i k) = decide (∃ j, x i j k = true)) ∧
    (∀ i j, readWire (outC i j) = decide (∃ k, x i j k = true))) →
  (2 * a + 1) * b * c - 2 * b - 2 * c + (a - 2) * (b - 2) +
    PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ gs.length := by
  intro a b c ha hb hbc gs outA outB outC hg hx
  have bound := PEqualNP.Outside.L_meta_139299_aux.L_meta_tmprect a b c ha hb hbc gs outC outB outA hg
    (fun i j x => by
      rw [PEqualNP.Outside.L_meta_139299_aux.cubeBits]
      exact (hx x).2.2 i j)
    (fun i k x => by
      rw [PEqualNP.Outside.L_meta_139299_aux.cubeBits]
      exact (hx x).2.1 i k)
    (fun j k x => by
      rw [PEqualNP.Outside.L_meta_139299_aux.cubeBits]
      exact (hx x).1 j k)
  have room : 2 * b + 2 * c ≤ (2 * a + 1) * b * c := calc
    2 * b + 2 * c ≤ c * b + b * c :=
      Nat.add_le_add (Nat.mul_le_mul_right b (by omega)) (Nat.mul_le_mul_right c hb)
    _ = 2 * b * c := by ring
    _ ≤ (2 * a + 1) * b * c :=
      Nat.mul_le_mul_right c (Nat.mul_le_mul_right b (by omega))
  omega
