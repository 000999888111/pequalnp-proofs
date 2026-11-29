import Mathlib

namespace PEqualNP.Outside.L_lib_1877

abbrev Col := Fin 3 × Fin 3 × Fin 3

def Col.at (s : Col) (i : Fin 3) : Fin 3 :=
  if i = 0 then s.1 else if i = 1 then s.2.1 else s.2.2

abbrev vert (s : Col) : Prop := s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2

def plus (x : Fin 3) (j : Nat) : Fin 3 := Fin.ofNat 3 (x.val + j)
def minus (x : Fin 3) (j : Nat) : Fin 3 := Fin.ofNat 3 (x.val + (3-j%3))

lemma plus_minus (x : Fin 3) (j : Nat) : plus (minus x j) j = x := by
  apply Fin.ext
  simp [plus, minus]
  have := x.isLt
  omega

lemma minus_plus (x : Fin 3) (j : Nat) : minus (plus x j) j = x := by
  apply Fin.ext
  simp [plus, minus]
  have := x.isLt
  omega

lemma plus_inj (j : Nat) : Function.Injective (fun x => plus x j) := by
  intro x y h
  simpa only [minus_plus] using congrArg (fun a => minus a j) h

lemma plus_step (x : Fin 3) (j : Nat) : plus x (j+1) = plus (plus x 1) j := by
  apply Fin.ext
  simp [plus]
  omega
abbrev edge (s t : Col) : Prop :=
  s.1 ≠ plus t.1 1 ∧ s.2.1 ≠ plus t.2.1 1 ∧ s.2.2 ≠ plus t.2.2 1
abbrev allowed (b : Bool) (s : Col) : Prop := b = true → s.1 = 2

def state (i : Fin 10) : Finset Col :=
  match i.val with
  | 0 => {(0,1,0),(0,1,2),(0,2,0),(0,2,1),(1,0,1),(1,0,2),(1,2,0),(1,2,1),(2,0,1),(2,0,2),(2,1,0),(2,1,2)}
  | 1 => {(2,0,1),(2,0,2),(2,1,0),(2,1,2)}
  | 2 => {(0,1,0),(0,2,0),(1,2,0),(2,1,0)}
  | 3 => {(2,1,0)}
  | 4 => {(0,1,0),(0,1,2),(0,2,0),(0,2,1),(2,0,1),(2,0,2),(2,1,0),(2,1,2)}
  | 5 => {(0,1,0),(0,2,0),(0,2,1),(1,0,1),(1,2,0),(1,2,1),(2,0,1),(2,1,0)}
  | 6 => {(2,0,1),(2,1,0)}
  | 7 => {(0,1,0),(0,2,0),(0,2,1),(2,1,0)}
  | 8 => {(0,1,0),(0,2,0),(0,2,1),(1,0,1),(1,0,2),(1,2,0),(1,2,1),(2,1,0)}
  | _ => {(0,1,0),(0,2,0),(0,2,1),(1,0,1),(1,0,2),(1,2,0),(1,2,1),(2,0,1),(2,0,2),(2,1,0),(2,1,2)}

def initial (bottom top : Bool) : Fin 10 :=
  if bottom then (if top then 3 else 2) else (if top then 1 else 0)

def step (i : Fin 10) (b : Bool) : Fin 10 :=
  match i.val with
  | 0 => if b then 1 else 0
  | 1 => if b then 1 else 4
  | 2 => if b then 6 else 5
  | 3 => if b then 3 else 7
  | 4 => if b then 1 else 0
  | 5 => if b then 1 else 0
  | 6 => if b then 1 else 4
  | 7 => if b then 3 else 8
  | 8 => if b then 1 else 9
  | _ => if b then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma state_step (i : Fin 10) (b : Bool) (t : Col) :
    t ∈ state (step i b) ↔ vert t ∧ allowed b t ∧ ∃ s ∈ state i, edge s t := by
  revert i b t
  decide

set_option maxRecDepth 4096 in
lemma state_initial (b a : Bool) (t : Col) :
    t ∈ state (initial b a) ↔ vert t ∧ allowed a t ∧ (b = true → t.2.2 = 0) := by
  revert b a t
  decide

set_option maxRecDepth 4096 in
lemma state_final (i : Fin 10) (b : Bool) :
    (∃ t ∈ state i, b = true → t.2.2 = 1) ↔ b = false ∨ (i ≠ 2 ∧ i ≠ 3) := by
  revert i b
  decide

def run (b : Bool) (p : Nat → Bool) : Nat → Fin 10
  | 0 => initial b (p 0)
  | n+1 => step (run b p n) (p (n+1))

lemma run_spec (b : Bool) (p : Nat → Bool) (n : Nat) (t : Col) :
    t ∈ state (run b p n) ↔ ∃ s : Nat → Col,
      s n = t ∧ (b = true → (s 0).2.2 = 0) ∧
      (∀ j ≤ n, vert (s j) ∧ allowed (p j) (s j)) ∧
      (∀ j < n, edge (s j) (s (j+1))) := by
  induction n generalizing t with
  | zero =>
    rw [run, state_initial]
    constructor
    · rintro ⟨hv, ha, hb⟩
      refine ⟨fun _ => t, rfl, hb, ?_, fun j hj => by omega⟩
      intro j hj
      obtain rfl : j = 0 := by omega
      exact ⟨hv,ha⟩
    · rintro ⟨s, he, hb, ha, _⟩
      obtain ⟨hv, ht⟩ := ha 0 (by omega)
      simpa only [he] using And.intro hv (And.intro ht hb)
  | succ n ih =>
    rw [run, state_step]
    constructor
    · rintro ⟨hv, ht, x, hx, he⟩
      obtain ⟨s, hs, hb, ha, had⟩ := (ih x).mp hx
      refine ⟨fun j => if j = n+1 then t else s j, by simp, ?_, ?_, ?_⟩
      · simpa using hb
      · intro j hj
        by_cases h : j = n+1
        · subst j; simpa using And.intro hv ht
        · simpa [h] using ha j (by omega)
      · intro j hj
        have h : j ≠ n+1 := by omega
        by_cases h' : j+1 = n+1
        · have hj' : j = n := by omega
          subst j
          simpa [h, hs] using he
        · simpa only [ite_eq_right h, ite_eq_right h'] using had j (by omega)
    · rintro ⟨s, he, hb, ha, had⟩
      obtain ⟨hv, ht⟩ := ha (n+1) (by omega)
      refine ⟨he ▸ hv, he ▸ ht, s n, (ih _).mpr ⟨s, rfl, hb, ?_, ?_⟩, he ▸ had n (by omega)⟩
      · exact fun j hj => ha j (by omega)
      · exact fun j hj => had j (by omega)

def pinPrefix (p : Nat → Bool) (n : Nat) : Prop :=
  p 0 = true ∧ ∀ j < n, p j = true ∨ p (j+1) = true

lemma pinPrefix_succ (p : Nat → Bool) (n : Nat) :
    pinPrefix p (n+1) ↔ pinPrefix p n ∧ (p n = true ∨ p (n+1) = true) := by
  unfold pinPrefix
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨h, fun j hj => h' j (by omega)⟩, h' n (by omega)⟩
  · rintro ⟨⟨h, h'⟩, hn⟩
    refine ⟨h, fun j hj => ?_⟩
    by_cases e : j = n
    · simpa [e] using hn
    · exact h' j (by omega)

lemma step_codes (i : Fin 10) (b : Bool) :
    (step i b = 3 ↔ b = true ∧ (i = 3 ∨ i = 7)) ∧
    (step i b = 7 ↔ b = false ∧ i = 3) ∧ step i b ≠ 2 := by
  revert i b
  decide

lemma run_codes (b : Bool) (p : Nat → Bool) (n : Nat) :
    (run b p n = 3 ↔ b = true ∧ pinPrefix p n ∧ p n = true) ∧
    (run b p n = 7 ↔ b = true ∧ pinPrefix p n ∧ p n = false) := by
  induction n with
  | zero =>
    cases b <;> cases h : p 0 <;> simp [run, initial, pinPrefix, h]
  | succ n ih =>
    obtain ⟨h1,h2,h3⟩ := step_codes (run b p n) (p (n+1))
    rw [run, h1, h2, ih.1, ih.2, pinPrefix_succ]
    cases h : p n <;> cases h' : p (n+1) <;> simp [h,h', and_assoc]

lemma run_not_two (b : Bool) (p : Nat → Bool) (n : Nat) (hn : 0 < n) :
    run b p n ≠ 2 := by
  cases n with
  | zero => omega
  | succ n => exact (step_codes _ _).2.2

lemma col_at_from (f : Fin 3 → Fin 3) (i : Fin 3) :
    Col.at (f 0, f 1, f 2) i = f i := by
  fin_cases i <;> rfl

lemma col_vert (s : Col) : vert s ↔
    ∀ i k : Fin 3, i.val + 1 = k.val → s.at i ≠ s.at k := by
  constructor
  · intro hs i k h
    have hi := i.isLt
    have hk := k.isLt
    have e : (i.val = 0 ∧ k.val = 1) ∨ (i.val = 1 ∧ k.val = 2) := by omega
    rcases e with ⟨hi,hk⟩ | ⟨hi,hk⟩
    · have ei : i = 0 := Fin.ext hi
      have ek : k = 1 := Fin.ext hk
      rw [ei, ek]
      exact hs.1
    · have ei : i = 1 := Fin.ext hi
      have ek : k = 2 := Fin.ext hk
      rw [ei, ek]
      exact hs.2
  · intro hs
    exact ⟨hs 0 1 rfl, hs 1 2 rfl⟩

lemma col_edge (s t : Col) : edge s t ↔ ∀ i : Fin 3, s.at i ≠ plus (t.at i) 1 := by
  constructor
  · intro hs i
    fin_cases i
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2
  · intro hs
    exact ⟨hs 0,hs 1,hs 2⟩

lemma plus_zero_col (a : Fin 3) : plus a 0 = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

lemma plus_end (n : Nat) : plus 1 n = Fin.ofNat 3 (n+2*2) := by
  apply Fin.ext
  simp [plus]
  omega

abbrev Grid (n : Nat) := Fin 3 × Fin (n+1)
abbrev Pin (n : Nat) := Sum Bool (Fin (n+1))

def gridAdj {n : Nat} (a b : Grid n) : Prop :=
  (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))

def gridFits {n : Nat} (p : Pin n → Bool) : Prop :=
  ∃ f : Grid n → Fin 3, (∀ a b, gridAdj a b → f a ≠ f b) ∧
    (p (.inl false) = true → f (Fin.last 2, 0) = 0) ∧
    (p (.inl true) = true → f (Fin.last 2, Fin.last n) = Fin.ofNat 3 (n+2*2)) ∧
    ∀ j : Fin (n+1), p (.inr j) = true → f (0,j) = Fin.ofNat 3 (2+j.val)

def topPins {n : Nat} (p : Pin n → Bool) (j : Nat) : Bool := p (.inr (Fin.ofNat (n+1) j))

lemma index_eq {n : Nat} (j : Fin (n+1)) : Fin.ofNat (n+1) j.val = j := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt j.isLt

lemma index_val {n j : Nat} (h : j ≤ n) : (Fin.ofNat (n+1) j).val = j :=
  Nat.mod_eq_of_lt (by omega)

lemma fits_state {n : Nat} (p : Pin n → Bool) : gridFits p ↔
    ∃ t ∈ state (run (p (.inl false)) (topPins p) n), p (.inl true) = true → t.2.2 = 1 := by
  constructor
  · rintro ⟨f, hf, hleft, hright, htop⟩
    let c := fun (j : Nat) (i : Fin 3) => minus (f (i, Fin.ofNat (n+1) j)) j
    let s : Nat → Col := fun j => (c j 0, c j 1, c j 2)
    have hc (i : Fin 3) (j : Nat) : plus ((s j).at i) j = f (i, Fin.ofNat (n+1) j) := by
      change plus (Col.at (c j 0,c j 1,c j 2) i) j = _
      rw [col_at_from, show c j i = _ from rfl, plus_minus]
    refine ⟨s n, (run_spec _ _ _ _).mpr ⟨s, rfl, ?_, ?_, ?_⟩, ?_⟩
    · intro h
      apply plus_inj 0
      have hzero : Fin.ofNat (n+1) 0 = 0 := index_eq (0 : Fin (n+1))
      simpa only [show (s 0).2.2 = (s 0).at 2 from rfl, hc, plus_zero_col, hzero,
        show (Fin.last 2 : Fin 3) = 2 from rfl] using hleft h
    · intro j hj
      constructor
      · apply (col_vert _).mpr
        intro i k hik he
        apply hf (i,Fin.ofNat (n+1) j) (k,Fin.ofNat (n+1) j) (Or.inr ⟨rfl,Or.inl hik⟩)
        rw [← hc i j, ← hc k j, he]
      · intro ht
        apply plus_inj j
        have he := htop (Fin.ofNat (n+1) j) ht
        rw [index_val hj] at he
        change plus ((s j).at 0) j = plus 2 j
        rw [hc]
        exact he
    · intro j hj
      apply (col_edge _ _).mpr
      intro i he
      have hadj : gridAdj (i,Fin.ofNat (n+1) j) (i,Fin.ofNat (n+1) (j+1)) := by
        exact Or.inl ⟨rfl, Or.inl (by rw [index_val (by omega : j ≤ n), index_val (by omega : j+1 ≤ n)])⟩
      apply hf _ _ hadj
      rw [← hc i j, ← hc i (j+1), plus_step, he]
    · intro h
      apply plus_inj n
      have hn : Fin.ofNat (n+1) n = Fin.last n := Fin.ext (index_val (le_refl n))
      simpa only [show (s n).2.2 = (s n).at 2 from rfl, hc, hn, plus_end,
        show (Fin.last 2 : Fin 3) = 2 from rfl] using hright h
  · rintro ⟨t, ht, hend⟩
    obtain ⟨s, hs, hstart, hpin, hadj⟩ := (run_spec _ _ _ _).mp ht
    let f : Grid n → Fin 3 := fun a => plus ((s a.2.val).at a.1) a.2.val
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · have hor (i : Fin 3) (j k : Fin (n+1)) (h : j.val+1 = k.val) : f (i,j) ≠ f (i,k) := by
        intro he
        have hj : j.val < n := by have := k.isLt; omega
        apply (col_edge _ _).mp (hadj j.val hj) i
        apply plus_inj j.val
        change plus ((s j.val).at i) j.val = plus ((s k.val).at i) k.val at he
        rwa [← h, plus_step] at he
      have ver (i k : Fin 3) (j : Fin (n+1)) (h : i.val+1 = k.val) : f (i,j) ≠ f (k,j) := by
        intro he
        exact (col_vert _).mp (hpin j.val (by have := j.isLt; omega)).1 i k h (plus_inj _ he)
      rintro ⟨i,j⟩ ⟨k,l⟩ (⟨h, h' | h'⟩ | ⟨h, h' | h'⟩)
      · change i = k at h; subst k; exact hor i j l h'
      · change i = k at h; subst k; exact (hor i l j h').symm
      · change j = l at h; subst l; exact ver i k j h'
      · change j = l at h; subst l; exact (ver k i j h').symm
    · intro h
      change plus (s 0).2.2 0 = 0
      rw [hstart h, plus_zero_col]
    · intro h
      change plus (s n).2.2 n = _
      rw [hs, hend h, plus_end]
    · intro j h
      have hp : topPins p j.val = true := by simpa only [topPins, index_eq] using h
      have he := (hpin j.val (by have := j.isLt; omega)).2 hp
      change plus (s j.val).1 j.val = _
      rw [he]
      rfl

lemma fits_failure {n : Nat} (hn : 0 < n) (p : Pin n → Bool) :
    ¬ gridFits p ↔ p (.inl false) = true ∧ p (.inl true) = true ∧
      pinPrefix (topPins p) n ∧ topPins p n = true := by
  rw [fits_state, state_final]
  have hne := run_not_two (p (.inl false)) (topPins p) n hn
  have hcodes := (run_codes (p (.inl false)) (topPins p) n).1
  cases h : p (.inl true) <;> simp [hne, hcodes, h, and_left_comm]

def compShift (k : Nat) : Nat ↪ Nat where
  toFun x := x + k
  inj' := by intro x y h; change x + k = y + k at h; omega

def compTwo (s : Finset Nat) : Finset Nat := insert 0 (s.map (compShift 2))

def compOneTwo (s : Finset Nat) : Finset Nat := insert 0 (insert 1 (s.map (compShift 3)))

theorem comp_mem_two {s : Finset Nat} {x : Nat} :
    x ∈ compTwo s ↔ x = 0 ∨ ∃ i ∈ s, i + 2 = x := by
  simp only [compTwo, Finset.mem_insert, Finset.mem_map]
  rfl

theorem comp_mem_oneTwo {s : Finset Nat} {x : Nat} :
    x ∈ compOneTwo s ↔ x = 0 ∨ x = 1 ∨ ∃ i ∈ s, i + 3 = x := by
  simp only [compOneTwo, Finset.mem_insert, Finset.mem_map]
  rfl

@[simp] theorem comp_mem_two_shift {s : Finset Nat} {x : Nat} :
    x + 2 ∈ compTwo s ↔ x ∈ s := by
  rw [comp_mem_two, or_iff_right (show x + 2 ≠ 0 by omega)]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain rfl : i = x := by omega
    exact hi
  · exact fun hx => ⟨x, hx, rfl⟩

@[simp] theorem comp_mem_oneTwo_shift {s : Finset Nat} {x : Nat} :
    x + 3 ∈ compOneTwo s ↔ x ∈ s := by
  rw [comp_mem_oneTwo, or_iff_right (show x + 3 ≠ 0 by omega),
    or_iff_right (show x + 3 ≠ 1 by omega)]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain rfl : i = x := by omega
    exact hi
  · exact fun hx => ⟨x, hx, rfl⟩

@[simp] theorem comp_two_no_one (s : Finset Nat) : 1 ∉ compTwo s := by
  rw [comp_mem_two]
  rintro (h | ⟨i, _, h⟩) <;> omega

@[simp] theorem comp_oneTwo_no_two (s : Finset Nat) : 2 ∉ compOneTwo s := by
  rw [comp_mem_oneTwo]
  rintro (h | h | ⟨i, _, h⟩) <;> omega

@[simp] theorem comp_oneTwo_one (s : Finset Nat) : 1 ∈ compOneTwo s := by
  exact comp_mem_oneTwo.mpr (Or.inr (Or.inl rfl))

@[simp] theorem comp_two_singleton : compTwo {0} = {0, 2} := by
  rw [compTwo, Finset.map_singleton]
  rfl

private def compTwoEmbedding : Finset Nat ↪ Finset Nat where
  toFun := compTwo
  inj' := by
    intro s t h
    ext i
    rw [← comp_mem_two_shift, h, comp_mem_two_shift]

private def compOneTwoEmbedding : Finset Nat ↪ Finset Nat where
  toFun := compOneTwo
  inj' := by
    intro s t h
    ext i
    rw [← comp_mem_oneTwo_shift, h, comp_mem_oneTwo_shift]

private def compPathNext (s t : Finset (Finset Nat)) : Finset (Finset Nat) :=
  t.map compTwoEmbedding ∪ s.map compOneTwoEmbedding

private def compPathStages : Nat → Finset (Finset Nat) × Finset (Finset Nat) × Finset (Finset Nat) :=
  Nat.rec ({{0}}, {{0, 1}}, {compTwo {0}}) (fun _ s => (s.2.1, s.2.2, compPathNext s.1 s.2.1))

def compPaths (n : Nat) : Finset (Finset Nat) := (compPathStages n).1

@[simp] theorem compPaths_zero : compPaths 0 = {{0}} := rfl

@[simp] theorem compPaths_one : compPaths 1 = {{0, 1}} := rfl

@[simp] theorem compPaths_two : compPaths 2 = {compTwo {0}} := rfl

theorem mem_compPaths_add_three {n : Nat} {s : Finset Nat} :
    s ∈ compPaths (n + 3) ↔ (∃ t ∈ compPaths (n + 1), compTwo t = s) ∨
      ∃ t ∈ compPaths n, compOneTwo t = s := by
  change s ∈ compPathNext (compPaths n) (compPaths (n + 1)) ↔ _
  simp only [compPathNext, Finset.mem_union, Finset.mem_map]
  rfl

/-- Vertices of a composition, parsed as an empty word, a final one, or a leading
`2` or `1,2` followed by another composition. -/
inductive CompPath : Nat → Finset Nat → Prop
  | zero : CompPath 0 {0}
  | one : CompPath 1 {0, 1}
  | two {n s} : CompPath n s → CompPath (n + 2) (compTwo s)
  | oneTwo {n s} : CompPath n s → CompPath (n + 3) (compOneTwo s)

theorem compPath_mem {n : Nat} {s : Finset Nat} (h : CompPath n s) : s ∈ compPaths n := by
  induction h with
  | zero => simp
  | one => simp
  | @two n s h ih =>
    cases n with
    | zero =>
      have hs : s = {0} := by simpa only [compPaths_zero, Finset.mem_singleton] using ih
      subst s
      simp
    | succ n => exact mem_compPaths_add_three.mpr (Or.inl ⟨s, ih, rfl⟩)
  | @oneTwo n s h ih => exact mem_compPaths_add_three.mpr (Or.inr ⟨s, ih, rfl⟩)

theorem compPath_of_mem {n : Nat} {s : Finset Nat} (h : s ∈ compPaths n) : CompPath n s := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · have hs : s = {0} := by simpa only [compPaths_zero, Finset.mem_singleton] using h
      rw [hs]
      exact .zero
    · change s ∈ compPaths 1 at h
      have hs : s = {0, 1} := by simpa only [compPaths_one, Finset.mem_singleton] using h
      rw [hs]
      exact .one
    · change s ∈ compPaths 2 at h
      have hs : s = compTwo {0} := by simpa only [compPaths_two, Finset.mem_singleton] using h
      rw [hs]
      exact .two .zero
    · rcases mem_compPaths_add_three.mp h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact .two (ih (n + 1) (by omega) ht)
      · exact .oneTwo (ih n (by omega) ht)

theorem mem_compPaths_iff {n : Nat} {s : Finset Nat} : s ∈ compPaths n ↔ CompPath n s :=
  ⟨compPath_of_mem, compPath_mem⟩

theorem compPath_zero {n : Nat} {s : Finset Nat} (h : CompPath n s) : 0 ∈ s := by
  cases h <;> simp [compTwo, compOneTwo]

theorem compPath_last {n : Nat} {s : Finset Nat} (h : CompPath n s) : n ∈ s := by
  induction h <;> simp_all

theorem compPath_vertex_le {n : Nat} {s : Finset Nat} (h : CompPath n s)
    {x : Nat} (hx : x ∈ s) : x ≤ n := by
  induction h generalizing x with
  | zero => simpa using hx
  | one =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  | two _ ih =>
    rcases comp_mem_two.mp hx with rfl | ⟨i, hi, rfl⟩
    · omega
    · have := ih hi
      omega
  | oneTwo _ ih =>
    rcases comp_mem_oneTwo.mp hx with rfl | rfl | ⟨i, hi, rfl⟩
    · omega
    · omega
    · have := ih hi
      omega

theorem compPath_cover {n : Nat} {s : Finset Nat} (h : CompPath n s)
    (i : Nat) (hi : i < n) : i ∈ s ∨ i + 1 ∈ s := by
  induction h generalizing i with
  | zero => omega
  | one =>
    obtain rfl : i = 0 := by omega
    exact Or.inl (by simp)
  | @two n s h ih =>
    by_cases h0 : i = 0
    · exact Or.inl (comp_mem_two.mpr (Or.inl h0))
    by_cases h1 : i = 1
    · subst i
      exact Or.inr (comp_mem_two_shift.mpr (compPath_zero h))
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rcases ih j (by omega) with hj | hj
    · exact Or.inl (comp_mem_two_shift.mpr hj)
    · exact Or.inr (comp_mem_two.mpr (Or.inr ⟨j + 1, hj, by omega⟩))
  | @oneTwo n s h ih =>
    by_cases h0 : i = 0
    · exact Or.inl (comp_mem_oneTwo.mpr (Or.inl h0))
    by_cases h1 : i = 1
    · exact Or.inl (comp_mem_oneTwo.mpr (Or.inr (Or.inl h1)))
    by_cases h2 : i = 2
    · subst i
      exact Or.inr (comp_mem_oneTwo_shift.mpr (compPath_zero h))
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    rcases ih j (by omega) with hj | hj
    · exact Or.inl (comp_mem_oneTwo_shift.mpr hj)
    · exact Or.inr (comp_mem_oneTwo.mpr (Or.inr (Or.inr ⟨j + 1, hj, by omega⟩)))

theorem compPaths_antichain {n : Nat} {s t : Finset Nat}
    (hs : s ∈ compPaths n) (ht : t ∈ compPaths n) (hst : s ⊆ t) : s = t := by
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · rw [compPaths_zero, Finset.mem_singleton] at hs ht
      exact hs.trans ht.symm
    · rw [compPaths_one, Finset.mem_singleton] at hs ht
      exact hs.trans ht.symm
    · rw [compPaths_two, Finset.mem_singleton] at hs ht
      exact hs.trans ht.symm
    · rcases mem_compPaths_add_three.mp hs with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
        rcases mem_compPaths_add_three.mp ht with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · apply congrArg compTwo (ih (n + 1) (by omega) hu hv ?_)
        intro x hx
        exact comp_mem_two_shift.mp (hst (comp_mem_two_shift.mpr hx))
      · exact False.elim (comp_oneTwo_no_two v (hst (comp_mem_two_shift.mpr
          (compPath_zero (compPath_of_mem hu)))))
      · exact False.elim (comp_two_no_one v (hst (comp_oneTwo_one u)))
      · apply congrArg compOneTwo (ih n (by omega) hu hv ?_)
        intro x hx
        exact comp_mem_oneTwo_shift.mp (hst (comp_mem_oneTwo_shift.mpr hx))

private theorem compPathNext_card (s t : Finset (Finset Nat)) :
    (compPathNext s t).card = s.card + t.card := by
  have hd : Disjoint (t.map compTwoEmbedding) (s.map compOneTwoEmbedding) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    rcases Finset.mem_map.mp hv with ⟨a, _, ha⟩
    rcases Finset.mem_map.mp hw with ⟨b, _, hb⟩
    change compTwo a = v at ha
    change compOneTwo b = v at hb
    exact comp_two_no_one a ((ha.trans hb.symm).symm ▸ comp_oneTwo_one b)
  rw [compPathNext, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, Nat.add_comm]

def compCounts : Nat → Nat × Nat × Nat :=
  Nat.rec (1, 1, 1) (fun _ s => (s.2.1, s.2.2, s.1 + s.2.1))

private theorem compPathStages_card (n : Nat) :
    ((compPathStages n).1.card, (compPathStages n).2.1.card, (compPathStages n).2.2.card) =
      compCounts n := by
  induction n with
  | zero => simp [compPathStages, compCounts]
  | succ n ih =>
    change ((compPathStages n).2.1.card, (compPathStages n).2.2.card,
      (compPathNext (compPathStages n).1 (compPathStages n).2.1).card) =
      ((compCounts n).2.1, (compCounts n).2.2, (compCounts n).1 + (compCounts n).2.1)
    rw [compPathNext_card]
    exact congrArg (fun s : Nat × Nat × Nat => (s.2.1, s.2.2, s.1 + s.2.1)) ih

theorem compPaths_card (n : Nat) : (compPaths n).card = (compCounts n).1 :=
  congrArg Prod.fst (compPathStages_card n)

@[simp] theorem compTwo_card (s : Finset Nat) : (compTwo s).card = s.card + 1 := by
  have h0 : 0 ∉ s.map (compShift 2) := by
    intro h
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
    change i + 2 = 0 at hi
    omega
  rw [compTwo, Finset.card_insert_of_notMem h0, Finset.card_map]

@[simp] theorem compOneTwo_card (s : Finset Nat) : (compOneTwo s).card = s.card + 2 := by
  have h1 : 1 ∉ s.map (compShift 3) := by
    intro h
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
    change i + 3 = 1 at hi
    omega
  have h0 : 0 ∉ insert 1 (s.map (compShift 3)) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
      change i + 3 = 0 at hi
      omega
  rw [compOneTwo, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_map]

theorem compPath_card_le {n : Nat} {s : Finset Nat} (h : CompPath n s) :
    s.card ≤ 1 + (2 * n + 1) / 3 := by
  induction h with
  | zero => decide
  | one => decide
  | two _ ih => rw [compTwo_card]; omega
  | oneTwo _ ih => rw [compOneTwo_card]; omega

theorem compPath_exists_card (n : Nat) :
    ∃ s : Finset Nat, CompPath n s ∧ s.card = 1 + (2 * n + 1) / 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · exact ⟨{0}, .zero, by decide⟩
    · exact ⟨{0, 1}, .one, by decide⟩
    · exact ⟨compTwo {0}, .two .zero, by decide⟩
    · obtain ⟨s, hs, hc⟩ := ih n (by omega)
      refine ⟨compOneTwo s, .oneTwo hs, ?_⟩
      rw [compOneTwo_card]
      omega


private def supportAssignment {P : Type*} [DecidableEq P] (S : Finset P) (x : P) : Bool :=
  decide (x ∈ S)

private def negativeLiteral (P : Type*) : P ↪ P × Bool where
  toFun x := (x, false)
  inj' := fun _ _ h => congrArg Prod.fst h

private def negativeClause (P : Type*) : Finset P ↪ Finset (P × Bool) where
  toFun S := S.map (negativeLiteral P)
  inj' := by
    intro S T h
    ext x
    have hm (U : Finset P) : (x, false) ∈ U.map (negativeLiteral P) ↔ x ∈ U := by
      change negativeLiteral P x ∈ U.map (negativeLiteral P) ↔ x ∈ U
      exact Finset.mem_map' _
    change S.map (negativeLiteral P) = T.map (negativeLiteral P) at h
    calc
      x ∈ S ↔ (x, false) ∈ S.map (negativeLiteral P) := (hm S).symm
      _ ↔ (x, false) ∈ T.map (negativeLiteral P) := by rw [h]
      _ ↔ x ∈ T := hm T

theorem cnf_optimum {P : Type*} (F : Finset (Finset P)) (fits : (P → Bool) → Prop)
    (maximum : Nat)
    (hanti : ∀ S ∈ F, ∀ T ∈ F, S ⊆ T → S = T)
    (hfit : ∀ p, fits p ↔ ∀ S ∈ F, ¬ (∀ x ∈ S, p x = true))
    (hmax : ∀ S ∈ F, S.card ≤ maximum)
    (hattain : ∃ S ∈ F, S.card = maximum) (budget width : Nat) :
    (∃ G : Finset (Finset (P × Bool)), G.card ≤ budget ∧
      (∀ D ∈ G, D.card ≤ width) ∧
      ∀ p : P → Bool, fits p ↔ ∀ D ∈ G, ∃ l ∈ D, p l.1 = l.2) ↔
    F.card ≤ budget ∧ maximum ≤ width := by
  classical
  constructor
  · rintro ⟨G, hbudget, hwidth, hcnf⟩
    have rejected (S : {S // S ∈ F}) :
        ∃ D ∈ G, ¬ (∃ l ∈ D, supportAssignment S.val l.1 = l.2) := by
      by_contra h
      have hs : fits (supportAssignment S.val) := (hcnf _).mpr (by
        intro D hD
        by_contra hfalse
        exact h ⟨D, hD, hfalse⟩)
      exact (hfit _).mp hs S.val S.property
        (fun x hx => by simp [supportAssignment, hx])
    let clause (S : {S // S ∈ F}) := (rejected S).choose
    have clause_mem (S : {S // S ∈ F}) : clause S ∈ G := (rejected S).choose_spec.1
    have clause_rejects (S : {S // S ∈ F}) :
        ¬ (∃ l ∈ clause S, supportAssignment S.val l.1 = l.2) :=
      (rejected S).choose_spec.2
    have literal_mem (S : {S // S ∈ F}) (x : P) (hx : x ∈ S.val) :
        (x, false) ∈ clause S := by
      have hdel : fits (supportAssignment (S.val.erase x)) := by
        apply (hfit _).mpr
        intro T hT hall
        have hsub : T ⊆ S.val := fun y hy =>
          Finset.mem_of_mem_erase (by simpa [supportAssignment] using hall y hy)
        have heq := hanti T hT S.val S.property hsub
        have hmem : x ∈ S.val.erase x := by
          have hh := hall x (heq.symm ▸ hx)
          simpa [supportAssignment] using hh
        exact Finset.notMem_erase x S.val hmem
      obtain ⟨⟨y, b⟩, hl, hb⟩ := (hcnf _).mp hdel (clause S) (clause_mem S)
      change supportAssignment (S.val.erase x) y = b at hb
      have hy : y = x := by
        by_contra hne
        apply clause_rejects S
        exact ⟨(y, b), hl, by simpa [supportAssignment, Finset.mem_erase, hne] using hb⟩
      subst y
      have hfalse : b = false := by simpa [supportAssignment] using hb.symm
      simpa [hfalse] using hl
    have clause_inj : Function.Injective clause := by
      intro S T heq
      apply Subtype.ext
      apply hanti S.val S.property T.val T.property
      intro x hx
      by_contra hn
      exact clause_rejects T
        ⟨(x, false), heq ▸ literal_mem S x hx, by simp [supportAssignment, hn]⟩
    have hcount : (F.attach.map ⟨clause, clause_inj⟩).card ≤ G.card := by
      apply Finset.card_le_card
      intro D hD
      obtain ⟨S, _, rfl⟩ := Finset.mem_map.mp hD
      exact clause_mem S
    have hc : F.card ≤ G.card := by simpa only [Finset.card_map, Finset.card_attach] using hcount
    refine ⟨hc.trans hbudget, ?_⟩
    obtain ⟨S, hS, rfl⟩ := hattain
    have hsub : S.map (negativeLiteral P) ⊆ clause ⟨S, hS⟩ := by
      intro l hl
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hl
      exact literal_mem ⟨S, hS⟩ x hx
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    exact hcard.trans (hwidth _ (clause_mem ⟨S, hS⟩))
  · rintro ⟨hbudget, hwidth⟩
    refine ⟨F.map (negativeClause P), by simpa only [Finset.card_map] using hbudget, ?_, ?_⟩
    · intro D hD
      obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hD
      change (S.map (negativeLiteral P)).card ≤ width
      rw [Finset.card_map]
      exact (hmax S hS).trans hwidth
    · intro p
      rw [hfit p]
      constructor
      · intro h D hD
        obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hD
        have hex : ∃ x ∈ S, p x = false := by
          by_contra hn
          apply h S hS
          intro x hx
          cases hxv : p x
          · exact False.elim (hn ⟨x, hx, hxv⟩)
          · rfl
        obtain ⟨x, hx, hpx⟩ := hex
        exact ⟨(x, false), Finset.mem_map.mpr ⟨x, hx, rfl⟩, hpx⟩
      · intro h S hS hall
        obtain ⟨l, hl, hpl⟩ := h (negativeClause P S) (Finset.mem_map.mpr ⟨S, hS, rfl⟩)
        change l ∈ S.map (negativeLiteral P) at hl
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hl
        change p x = false at hpl
        exact Bool.noConfusion ((hall x hx).symm.trans hpl)

lemma prefix_has_path (p : Nat → Bool) (n : Nat) (hp : pinPrefix p n) (he : p n = true) :
    ∃ s : Finset Nat, CompPath n s ∧ ∀ j ∈ s, p j = true := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · exact ⟨{0}, .zero, by simpa using hp.1⟩
    · exact ⟨{0,1}, .one, by simp [hp.1, he]⟩
    · refine ⟨compTwo {0}, .two .zero, ?_⟩
      simp [hp.1, he]
    · by_cases h2 : p 2 = true
      · have hs : pinPrefix (fun j => p (j+2)) (n+1) := by
          refine ⟨h2, fun j hj => ?_⟩
          simpa only [Nat.add_assoc, Nat.add_comm 1 2] using hp.2 (j+2) (by omega)
        obtain ⟨s, hpath, hall⟩ := ih (n+1) (by omega) _ hs he
        refine ⟨compTwo s, .two hpath, ?_⟩
        intro j hj
        rcases comp_mem_two.mp hj with rfl | ⟨i,hi,rfl⟩
        · exact hp.1
        · exact hall i hi
      · have h1 := (hp.2 1 (by omega)).resolve_right h2
        have h3 := (hp.2 2 (by omega)).resolve_left h2
        have hs : pinPrefix (fun j => p (j+3)) n := by
          refine ⟨h3, fun j hj => ?_⟩
          simpa only [Nat.add_assoc, Nat.add_comm 1 3] using hp.2 (j+3) (by omega)
        obtain ⟨s, hpath, hall⟩ := ih n (by omega) _ hs he
        refine ⟨compOneTwo s, .oneTwo hpath, ?_⟩
        intro j hj
        rcases comp_mem_oneTwo.mp hj with rfl | rfl | ⟨i,hi,rfl⟩
        · exact hp.1
        · exact h1
        · exact hall i hi

def topLiteral (n j : Nat) : Pin n := .inr (Fin.ofNat (n+1) j)

def support (n : Nat) (s : Finset Nat) : Finset (Pin n) :=
  insert (.inl false) (insert (.inl true) (s.image (topLiteral n)))

lemma mem_support {n : Nat} {s : Finset Nat} {x : Pin n} :
    x ∈ support n s ↔ x = .inl false ∨ x = .inl true ∨ ∃ j ∈ s, topLiteral n j = x := by
  simp only [support, Finset.mem_insert, Finset.mem_image]

lemma topLiteral_inj {n i j : Nat} (hi : i ≤ n) (hj : j ≤ n)
    (h : topLiteral n i = topLiteral n j) : i = j := by
  have e := congrArg Fin.val (Sum.inr.inj h)
  simpa only [index_val hi,index_val hj] using e

lemma support_sub {n : Nat} {s t : Finset Nat} (hs : CompPath n s) (ht : CompPath n t)
    (h : support n s ⊆ support n t) : s ⊆ t := by
  intro i hi
  have hm := mem_support.mp (h (mem_support.mpr (Or.inr (Or.inr ⟨i,hi,rfl⟩))))
  rcases hm with he | he | ⟨j,hj,he⟩
  · cases he
  · cases he
  · have e := topLiteral_inj (compPath_vertex_le ht hj) (compPath_vertex_le hs hi) he
    rwa [e] at hj

lemma support_card {n : Nat} {s : Finset Nat} (hs : CompPath n s) :
    (support n s).card = s.card + 2 := by
  have hf : Set.InjOn (topLiteral n) (↑s : Set Nat) := by
    intro i hi j hj h
    exact topLiteral_inj (compPath_vertex_le hs hi) (compPath_vertex_le hs hj) h
  have h0 : Sum.inl false ∉ insert (.inl true) (s.image (topLiteral n)) := by
    simp [Finset.mem_image, topLiteral]
  have h1 : Sum.inl true ∉ s.image (topLiteral n) := by
    simp [Finset.mem_image, topLiteral]
  rw [support, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
    Finset.card_image_of_injOn hf]

def forbidden (n : Nat) : Finset (Finset (Pin n)) := (compPaths n).image (support n)

lemma forbidden_count (n : Nat) : (forbidden n).card = (compCounts n).1 := by
  rw [forbidden, Finset.card_image_of_injOn, compPaths_card]
  intro s hs t ht h
  apply compPaths_antichain hs ht
  exact support_sub (compPath_of_mem hs) (compPath_of_mem ht) (h ▸ Finset.Subset.rfl)

lemma forbidden_anti (n : Nat) (S : Finset (Pin n)) (hS : S ∈ forbidden n)
    (T : Finset (Pin n)) (hT : T ∈ forbidden n) (h : S ⊆ T) : S = T := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hT
  exact congrArg (support n) (compPaths_antichain hs ht
    (support_sub (compPath_of_mem hs) (compPath_of_mem ht) h))

lemma all_support {n : Nat} (p : Pin n → Bool) (s : Finset Nat) :
    (∀ x ∈ support n s, p x = true) ↔ p (.inl false) = true ∧ p (.inl true) = true ∧
      ∀ j ∈ s, topPins p j = true := by
  constructor
  · intro h
    exact ⟨h _ (mem_support.mpr (Or.inl rfl)),
      h _ (mem_support.mpr (Or.inr (Or.inl rfl))),
      fun j hj => h _ (mem_support.mpr (Or.inr (Or.inr ⟨j,hj,rfl⟩)))⟩
  · rintro ⟨h0,h1,h⟩ x hx
    rcases mem_support.mp hx with rfl | rfl | ⟨j,hj,rfl⟩
    · exact h0
    · exact h1
    · exact h j hj

lemma forbidden_fit {n : Nat} (hn : 0 < n) (p : Pin n → Bool) : gridFits p ↔
    ∀ S ∈ forbidden n, ¬ (∀ x ∈ S, p x = true) := by
  classical
  have eq : ¬ gridFits p ↔ ∃ S ∈ forbidden n, ∀ x ∈ S, p x = true := by
    rw [fits_failure hn]
    constructor
    · rintro ⟨h0,h1,hp,he⟩
      obtain ⟨s, hs, hall⟩ := prefix_has_path _ _ hp he
      exact ⟨support n s, Finset.mem_image.mpr ⟨s,compPath_mem hs,rfl⟩,
        (all_support p s).mpr ⟨h0,h1,hall⟩⟩
    · rintro ⟨S,hS,hall⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hS
      have hpath := compPath_of_mem hs
      obtain ⟨h0,h1,hpins⟩ := (all_support p s).mp hall
      refine ⟨h0,h1,⟨hpins 0 (compPath_zero hpath), fun j hj => ?_⟩,
        hpins n (compPath_last hpath)⟩
      exact (compPath_cover hpath j hj).imp (hpins j) (hpins (j+1))
  simpa only [not_exists, not_and, not_not] using not_congr eq

lemma forbidden_max (n : Nat) :
    (∀ S ∈ forbidden n, S.card ≤ 3+(2*n+1)/3) ∧
      ∃ S ∈ forbidden n, S.card = 3+(2*n+1)/3 := by
  constructor
  · intro S hS
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hS
    have h := compPath_of_mem hs
    rw [support_card h]
    have := compPath_card_le h
    omega
  · obtain ⟨s,hs,hc⟩ := compPath_exists_card n
    exact ⟨support n s, Finset.mem_image.mpr ⟨s,compPath_mem hs,rfl⟩, by rw [support_card hs]; omega⟩

end PEqualNP.Outside.L_lib_1877

open PEqualNP.Outside.L_lib_1877

theorem PEqualNP.Outside.L_lib_1877 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ n : Nat, 0 < n →
      let I := Fin (2+1)
      let J := Fin (n+1)
      let V := I × J
      let P := Sum Bool J
      let adj := fun (a b : V) =>
        (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
        (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))
      let fits := fun (p : P → Bool) =>
        ∃ f : V → Fin 3, (∀ a b, adj a b → f a ≠ f b) ∧
          (p (.inl false) = true → f (Fin.last 2, 0) = 0) ∧
          (p (.inl true) = true → f (Fin.last 2, Fin.last n) = Fin.ofNat 3 (n+2*2)) ∧
          ∀ j : J, p (.inr j) = true → f (0,j) = Fin.ofNat 3 (2+j.val)
      let counts := Nat.rec (motive := fun _ => Nat × Nat × Nat)
        (1,1,1) (fun _ s => (s.2.1,s.2.2,s.1+s.2.1)) n
      ∀ budget width : Nat,
        (∃ F : Finset (Finset (P × Bool)), F.card ≤ budget ∧
          (∀ D ∈ F, D.card ≤ width) ∧
          ∀ p : P → Bool, fits p ↔ ∀ D ∈ F, ∃ l ∈ D, p l.1 = l.2) ↔
        counts.1 ≤ budget ∧ 3+(2*n+1)/3 ≤ width := by
  intro n hn
  dsimp only
  intro budget width
  simpa only [forbidden_count, gridFits, gridAdj, compCounts] using
    cnf_optimum (forbidden n) gridFits (3+(2*n+1)/3)
      (forbidden_anti n) (forbidden_fit hn) (forbidden_max n).1 (forbidden_max n).2 budget width
