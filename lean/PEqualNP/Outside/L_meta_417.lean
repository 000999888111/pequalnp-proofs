import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_417_aux

open PEqualNP.MetaComplexity

def W (gs : List BinaryGate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op (w.getD g.left false) (w.getD g.right false)]) x

theorem wires_eq (C : BinaryCircuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_concat (gs : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op ((W gs x).getD g.left false) ((W gs x).getD g.right false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List BinaryGate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List BinaryGate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op ((W (A ++ B) x).getD g.left false) ((W (A ++ B) x).getD g.right false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List BinaryGate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List BinaryGate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op ((W A x).getD g.left false) ((W A x).getD g.right false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem gate_split {gs : List BinaryGate} {j : Nat} {g : BinaryGate} (h : gs[j]? = some g) :
    ∃ A B, gs = A ++ g :: B ∧ A.length = j := by
  induction gs generalizing j with
  | nil => simp at h
  | cons a gs ih =>
    cases j with
    | zero =>
      simp at h
      exact ⟨[], gs, by simp [h], rfl⟩
    | succ j =>
      obtain ⟨A, B, he, hl⟩ := ih (by simpa using h : gs[j]? = some g)
      exact ⟨a :: A, B, by simp [he], by simp [hl]⟩

def parity (g : BinaryGate) : Bool := decide (∀ a b : Bool,
  g.op (!a) b = !(g.op a b) ∧ g.op a (!b) = !(g.op a b))

def turn (s a : Bool) := if s then !a else a

def addr (t v i : Nat) := if i < t then i else if i = t then v else i - 1

def phase (t : Nat) (s : Bool) (i : Nat) := decide (i = t) && s

def replaceGate (t v : Nat) (s : Bool) (g : BinaryGate) : BinaryGate :=
  ⟨fun a b => g.op (turn (phase t s g.left) a) (turn (phase t s g.right) b),
    addr t v g.left, addr t v g.right⟩

theorem parity_turn (f : Bool → Bool → Bool) (a b : Bool) :
    (∀ x y : Bool, f (turn a (!x)) (turn b y) = !(f (turn a x) (turn b y)) ∧
      f (turn a x) (turn b (!y)) = !(f (turn a x) (turn b y))) ↔
    (∀ x y : Bool, f (!x) y = !(f x y) ∧ f x (!y) = !(f x y)) := by
  cases a <;> cases b <;> simp [turn, Bool.forall_bool] <;> tauto

theorem parity_replace (t v : Nat) (s : Bool) (g : BinaryGate) :
    parity (replaceGate t v s g) = parity g := by
  unfold parity replaceGate
  simp only [parity_turn]

theorem count_replace (t v : Nat) (s : Bool) (gs : List BinaryGate) :
    ((gs.map (replaceGate t v s)).filter parity).length = (gs.filter parity).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [List.filter_cons, parity_replace]
    split <;> simp_all

theorem get_before (w : List Bool) (b : Bool) {i : Nat} (hi : i < w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem get_after (w : List Bool) {i : Nat} (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem same_tail (P : List BinaryGate) (g : BinaryGate) (S : List BinaryGate)
    (x : List Bool) (t v : Nat) (s : Bool) (ht : t = x.length + P.length)
    (hv : v < t ∨ t + S.length ≤ v)
    (headEq : g.op ((W P x).getD g.left false) ((W P x).getD g.right false) =
      turn s ((W P x).getD v false)) :
    ∀ i, (W ((P ++ [g]) ++ S) x).getD i false =
      turn (phase t s i) ((W (P ++ S.map (replaceGate t v s)) x).getD (addr t v i) false) := by
  induction S using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil, List.map_nil]
    intro i
    rcases lt_trichotomy i t with h | h | h
    · rw [W_getD_prefix _ _ _ _ (by omega)]
      simp [turn, phase, addr, h, Nat.ne_of_lt h]
    · subst i
      rw [ht, W_last, ← ht]
      simpa [turn, phase, addr] using headEq
    · have ho := get_after (W (P ++ [g]) x) (i := i) (by simp [W_length]; omega)
      have hn := get_after (W P x) (i := i - 1) (by rw [W_length]; omega)
      simp [-List.getD_eq_getElem?_getD, ho, phase, addr, turn, Nat.ne_of_gt h, Nat.not_lt_of_ge h.le, hn]
  | append_singleton S a ih =>
    simp only [List.length_append, List.length_singleton] at hv
    have eq := ih (by omega)
    simp only [List.map_append, List.map_singleton, ← List.append_assoc]
    let L := (P ++ [g]) ++ S
    let R := P ++ S.map (replaceGate t v s)
    let k := t + S.length
    have hl : x.length + L.length = k + 1 := by simp [L, k, ht]; omega
    have hr : x.length + R.length = k := by simp [R, k, ht, Nat.add_assoc]
    change ∀ i, (W (L ++ [a]) x).getD i false =
      turn _ ((W (R ++ [replaceGate t v s a]) x).getD _ false)
    intro i
    rcases lt_trichotomy i (k + 1) with h | h | h
    · rw [W_getD_prefix L [a] _ _ (by omega)]
      by_cases small : addr t v i < k
      · rw [W_getD_prefix R [replaceGate t v s a] _ _ (by omega)]
        exact eq i
      · have large : k + 1 ≤ addr t v i := by
          dsimp [k] at *
          unfold addr at *
          split at * <;> split_ifs at * <;> omega
        have h1 := get_after (W (R ++ [replaceGate t v s a]) x) (i := addr t v i)
          (by simp [W_length]; omega)
        have h2 := get_after (W R x) (i := addr t v i) (by rw [W_length]; omega)
        change (W L x).getD i false = turn _ _
        have hh := eq i
        change (W L x).getD i false = turn _ ((W R x).getD _ false) at hh
        rw [h2] at hh
        rwa [h1]
    · subst i
      have hkt : t < k + 1 := by dsimp [k]; omega
      have ha : addr t v (k + 1) = k := by simp [addr, Nat.not_lt_of_ge hkt.le, Nat.ne_of_gt hkt]
      rw [ha, ← hl, W_last, ← hr, W_last, hl]
      have hz : phase t s (k + 1) = false := by simp [phase, Nat.ne_of_gt hkt]
      rw [hz]
      exact congrArg₂ a.op (eq a.left) (eq a.right)
    · have hkt : t < i := by dsimp [k] at h; omega
      have h1 := get_after (W (L ++ [a]) x) (i := i) (by simp [W_length]; omega)
      have h2 := get_after (W (R ++ [replaceGate t v s a]) x) (i := i - 1) (by simp [W_length]; omega)
      simp [h1, phase, addr, turn, Nat.not_lt_of_ge hkt.le, Nat.ne_of_gt hkt, -List.getD_eq_getElem?_getD, h2]

theorem slice (g : BinaryGate) (u : Nat) (b : Bool) (hp : parity g = true)
    (hu : g.left = u ∨ g.right = u) :
    ∃ w s, ∀ ws : List Bool, ws.getD u false = b →
      g.op (ws.getD g.left false) (ws.getD g.right false) = turn s (ws.getD w false) := by
  have h := of_decide_eq_true hp
  rcases hu with he | he
  · refine ⟨g.right, g.op b false, ?_⟩
    intro ws hw
    rw [he, hw]
    have eq := (h b false).2
    cases e : ws.getD g.right false <;> cases hs : g.op b false <;> simp_all [turn]
  · refine ⟨g.left, g.op false b, ?_⟩
    intro ws hw
    rw [he, hw]
    have eq := (h false b).1
    cases e : ws.getD g.left false <;> cases hs : g.op false b <;> simp_all [turn]

def fixGate (t u v o : Nat) (s b c : Bool) : BinaryGate :=
  ⟨fun a z => if a = b then turn (phase t s o) z else c, u, addr t v o⟩

theorem parity_fix (t u v o : Nat) (s b c : Bool) : parity (fixGate t u v o s b c) = false := by
  apply decide_eq_false
  intro h
  have eq := (h (!b) false).2
  cases b <;> cases c <;> simp [fixGate] at eq

theorem compress {n : Nat} (C : BinaryCircuit) (P S : List BinaryGate) (g : BinaryGate)
    (splitG : C.gates = (P ++ [g]) ++ S) (u : Nat) (hu : u < n + P.length)
    (reads : g.left = u ∨ g.right = u) (hp : parity g = true) (b c : Bool)
    (side : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD u false ≠ b →
      C.eval (List.ofFn x) = c) :
    ∃ D : BinaryCircuit, D.size ≤ C.size ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      (D.gates.filter parity).length < (C.gates.filter parity).length := by
  let t := n + P.length
  obtain ⟨w, s, cut⟩ := slice g u b hp reads
  let v := if w < t then w else t + S.length
  let R := P ++ S.map (replaceGate t v s)
  let a := fixGate t u v C.output s b c
  let D : BinaryCircuit := ⟨R ++ [a], n + R.length⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · simp [D, R, BinaryCircuit.size, splitG]
  · intro x
    let xs := List.ofFn x
    have len : xs.length = n := List.length_ofFn
    have oldU : (C.wires xs).getD u false = (W P xs).getD u false := by
      rw [wires_eq, splitG, List.append_assoc, W_getD_prefix _ _ _ _ (by omega)]
    have newU : (W R xs).getD u false = (W P xs).getD u false :=
      W_getD_prefix _ _ _ _ (by omega)
    change (W (R ++ [a]) xs).getD (n + R.length) false = C.eval xs
    rw [← len, W_last]
    change (if (W R xs).getD u false = b then turn _ ((W R xs).getD _ false) else c) = _
    rw [newU]
    split
    next hc =>
      have bounds : v < t ∨ t + S.length ≤ v := by dsimp [v]; split <;> omega
      have rep : (W P xs).getD w false = (W P xs).getD v false := by
        dsimp [v]
        split
        · rfl
        · rw [get_after _ (by rw [W_length, len]; dsimp [t] at *; omega),
              get_after _ (by rw [W_length, len]; dsimp [t]; omega)]
      have headEq := cut (W P xs) hc
      rw [rep] at headEq
      have eq := same_tail P g S xs t v s (by simp [t, len]) bounds headEq C.output
      change _ = (W C.gates xs).getD C.output false
      rw [splitG]
      exact eq.symm
    next hc =>
      exact (side x (by change (C.wires xs).getD u false ≠ b; rwa [oldU])).symm
  · simp [D, R, a, splitG, List.filter_append, hp, parity_fix, count_replace]

end PEqualNP.Outside.L_meta_417_aux

theorem PEqualNP.Outside.L_meta_417 :
∀ (n : ℕ) (C : PEqualNP.MetaComplexity.BinaryCircuit), (∀ s : ℕ, PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => C.eval (List.ofFn x)) s → C.size ≤ s) → (∃ x y : Fin n → Bool, C.eval (List.ofFn x) ≠ C.eval (List.ofFn y)) → ∀ (j : Fin C.gates.length) (u : ℕ), (∀ a b : Bool, (C.gates.get j).op (!a) b = !((C.gates.get j).op a b) ∧ (C.gates.get j).op a (!b) = !((C.gates.get j).op a b)) → u < n + j.val → ((C.gates.get j).left = u ∨ (C.gates.get j).right = u) → u ≠ C.output → ((∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD u false = true → C.eval (List.ofFn x) = true) ∨ (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD u false = false → C.eval (List.ofFn x) = true) ∨ (∀ x : Fin n → Bool, C.eval (List.ofFn x) = true → (C.wires (List.ofFn x)).getD u false = true) ∨ (∀ x : Fin n → Bool, C.eval (List.ofFn x) = true → (C.wires (List.ofFn x)).getD u false = false)) → ∃ D : PEqualNP.MetaComplexity.BinaryCircuit, D.size ≤ C.size ∧ (∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧ (D.gates.filter (fun g => decide (∀ a b : Bool, g.op (!a) b = !(g.op a b) ∧ g.op a (!b) = !(g.op a b)))).length < (C.gates.filter (fun g => decide (∀ a b : Bool, g.op (!a) b = !(g.op a b) ∧ g.op a (!b) = !(g.op a b)))).length := by
  intro n C _ _ j u hp hu reads _ side
  obtain ⟨P, S, he, hl⟩ := PEqualNP.Outside.L_meta_417_aux.gate_split
    (show C.gates[j.val]? = some (C.gates.get j) by simp)
  have sides : ∃ b c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD u false ≠ b →
      C.eval (List.ofFn x) = c := by
    rcases side with h | h | h | h
    · exact ⟨false, true, fun x e => h x (Bool.eq_true_of_not_eq_false e)⟩
    · exact ⟨true, true, fun x e => h x (Bool.eq_false_iff.mpr e)⟩
    · exact ⟨true, false, fun x e => Bool.eq_false_iff.mpr (fun ht => e (h x ht))⟩
    · exact ⟨false, false, fun x e => Bool.eq_false_iff.mpr (fun ht => e (h x ht))⟩
  obtain ⟨b, c, side'⟩ := sides
  exact PEqualNP.Outside.L_meta_417_aux.compress C P S (C.gates.get j)
    (by simpa using he) u (by omega) reads (decide_eq_true hp) b c side'
