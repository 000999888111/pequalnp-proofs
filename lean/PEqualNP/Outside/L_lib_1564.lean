import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.ByContra

namespace PEqualNP.Outside.L_lib_1564

abbrev Mono {m n : Nat} (h : Fin m × Fin n → Bool → Bool → Bool) :=
  ∀ e a a' b b', a ≤ a' → b ≤ b' → h e a b ≤ h e a' b'

abbrev Agrees {m n : Nat} (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (cells : Finset (Fin m × Fin n))
    (x : Fin m → Bool) (y : Fin n → Bool) := ∀ e ∈ cells, h e (x e.1) (y e.2) = t e

abbrev Fits {m n : Nat} (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (cells : Finset (Fin m × Fin n)) :=
  ∃ x y, Agrees h t cells x y

lemma rise {a b : Bool} (hlt : a < b) : a = false ∧ b = true := by
  revert hlt
  cases a <;> cases b <;> decide

lemma propagate {m n : Nat} {h : Fin m × Fin n → Bool → Bool → Bool}
    {t : Fin m × Fin n → Bool} {domain : Finset (Fin m × Fin n)} (hm : Mono h)
    (bad : ¬ Fits h t domain) (fuel : Nat) (rows : Finset (Fin m)) (cols : Finset (Fin n))
    (cells : Finset (Fin m × Fin n)) (sub : cells ⊆ domain)
    (count : cells.card ≤ rows.card + cols.card)
    (remaining : fuel + rows.card + cols.card = m + n)
    (forced : ∀ x y, Agrees h t cells x y →
      (∀ i ∈ rows, x i = true) ∧ (∀ j ∈ cols, y j = false)) :
    ∃ W ⊆ domain, W.card ≤ m + n + 1 ∧ ¬ Fits h t W := by
  classical
  induction fuel using Nat.strong_induction_on generalizing rows cols cells with
  | ind fuel ih =>
    let row := fun i : Fin m => decide (i ∈ rows)
    let col := fun j : Fin n => decide (j ∉ cols)
    obtain ⟨e, he, wrong⟩ : ∃ e ∈ domain, h e (row e.1) (col e.2) ≠ t e := by
      by_contra! hall
      exact bad ⟨row, col, hall⟩
    let more := insert e cells
    have incl : more ⊆ domain := Finset.insert_subset he sub
    have bound : more.card ≤ cells.card + 1 := Finset.card_insert_le ..
    by_cases possible : Fits h t more
    · obtain ⟨x₀, y₀, first⟩ := possible
      have old : ∀ x y, Agrees h t more x y →
          (∀ i ∈ rows, x i = true) ∧ (∀ j ∈ cols, y j = false) :=
        fun x y sol => forced x y fun p hp => sol p (Finset.mem_insert_of_mem hp)
      have rowBound : rows.card ≤ m := by simpa using Finset.card_le_univ rows
      have colBound : cols.card ≤ n := by simpa using Finset.card_le_univ cols
      have step := fun (x : Fin m → Bool) (y : Fin n → Bool) (sol : Agrees h t more x y) =>
        sol e (Finset.mem_insert_self ..)
      cases target : t e with
      | true =>
        have pin (x : Fin m → Bool) (y : Fin n → Bool) (sol : Agrees h t more x y) :
            row e.1 < x e.1 := by
          by_contra! hle
          have hcol : y e.2 ≤ col e.2 := by
            by_cases hj : e.2 ∈ cols
            · simp [col, hj, (old x y sol).2 _ hj]
            · simp [col, hj]
          have := hm e _ _ _ _ hle hcol
          rw [step x y sol, target] at this
          exact wrong (target ▸ le_antisymm (Bool.le_true _) this)
        have fresh : e.1 ∉ rows := by
          intro hi
          simpa [row, hi] using (rise (pin x₀ y₀ first)).1
        have rc := Finset.card_insert_of_notMem fresh
        have capacity : (insert e.1 rows).card ≤ m := by simpa using Finset.card_le_univ (insert e.1 rows)
        refine ih (fuel - 1) (by omega) (insert e.1 rows) cols more incl (by omega) (by omega) ?_
        intro x y sol
        refine ⟨?_, (old x y sol).2⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact (rise (pin x y sol)).2
        · exact (old x y sol).1 _ hi
      | false =>
        have pin (x : Fin m → Bool) (y : Fin n → Bool) (sol : Agrees h t more x y) :
            y e.2 < col e.2 := by
          by_contra! hle
          have hrow : row e.1 ≤ x e.1 := by
            by_cases hi : e.1 ∈ rows
            · simp [row, hi, (old x y sol).1 _ hi]
            · simp [row, hi]
          have := hm e _ _ _ _ hrow hle
          rw [step x y sol, target] at this
          exact wrong (target ▸ le_antisymm this (Bool.false_le _))
        have fresh : e.2 ∉ cols := by
          intro hj
          simpa [col, hj] using (rise (pin x₀ y₀ first)).2
        have cc := Finset.card_insert_of_notMem fresh
        have capacity : (insert e.2 cols).card ≤ n := by simpa using Finset.card_le_univ (insert e.2 cols)
        refine ih (fuel - 1) (by omega) rows (insert e.2 cols) more incl (by omega) (by omega) ?_
        intro x y sol
        refine ⟨(old x y sol).1, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (rise (pin x y sol)).1
        · exact (old x y sol).2 _ hj
    · exact ⟨more, incl, by omega, possible⟩

abbrev Edge (k : Nat) := Bool ⊕ (Fin k ⊕ Fin (k - 1))

def cell {k : Nat} (hk : 3 ≤ k) : Edge k → Fin k × Fin k
  | .inl false => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | .inl true => (⟨1, by omega⟩, ⟨k - 1, by omega⟩)
  | .inr (.inl i) => (i, i)
  | .inr (.inr i) => (⟨i.val + 1, by have := i.isLt; omega⟩, ⟨i.val, by have := i.isLt; omega⟩)

def position {k : Nat} : Edge k → Nat
  | .inl false => 0
  | .inl true => 2 * k
  | .inr (.inl i) => 2 * i.val + 1
  | .inr (.inr i) => 2 * i.val + 2

lemma differentCells {k : Nat} (hk : 3 ≤ k) : Function.Injective (cell hk) := by
  intro a b eqn
  rcases a with (a | (a | a)) <;> rcases b with (b | (b | b))
  all_goals try cases ‹Bool›
  all_goals try cases ‹Bool›
  all_goals simp [cell, Prod.ext_iff, Fin.ext_iff] at *
  all_goals omega

lemma differentPositions {k : Nat} (hk : 3 ≤ k) : Function.Injective (@position k) := by
  intro a b eqn
  rcases a with (a | (a | a)) <;> rcases b with (b | (b | b))
  all_goals try cases ‹Bool›
  all_goals try cases ‹Bool›
  all_goals simp [position, Fin.ext_iff] at *
  all_goals omega

def gate {k : Nat} : Edge k → Bool → Bool → Bool
  | .inl false => fun a _ => a
  | .inl true => fun _ b => b
  | .inr (.inl _) => fun a b => a && b
  | .inr (.inr _) => fun a b => a || b

def output {k : Nat} : Edge k → Bool
  | .inr (.inl _) => false
  | _ => true

lemma gateMono {k : Nat} (p : Edge k) (a a' b b' : Bool) (ha : a ≤ a') (hb : b ≤ b') :
    gate p a b ≤ gate p a' b' := by
  rcases p with (p | (i | i)) <;> try cases p
  all_goals cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [gate]

lemma incompatible {k : Nat} (hk : 3 ≤ k) (x y : Fin k → Bool)
    (allEdges : ∀ p, gate p (x (cell hk p).1) (y (cell hk p).2) = output p) : False := by
  have rowTrue (j : Nat) (hj : j < k) : x ⟨j, hj⟩ = true := by
    induction j with
    | zero => exact allEdges (.inl false)
    | succ j ih =>
      have prev := ih (by omega)
      have diag := allEdges (.inr (.inl ⟨j, by omega⟩))
      have link := allEdges (.inr (.inr ⟨j, by omega⟩))
      simp [cell, gate, output, prev] at diag
      simpa [cell, gate, output, diag] using link
  have last := rowTrue (k - 1) (by omega)
  have diag := allEdges (.inr (.inl ⟨k - 1, by omega⟩))
  have endpoint := allEdges (.inl true)
  simp [cell, gate, output] at endpoint
  simp [cell, gate, output, last, endpoint] at diag

lemma cutFits {k : Nat} (hk : 3 ≤ k) (cut p : Edge k) (ne : p ≠ cut) :
    gate p (decide (2 * (cell hk p).1.val + 1 ≤ position cut))
      (decide (position cut < 2 * (cell hk p).2.val + 2)) = output p := by
  have diff : position p ≠ position cut := fun eqn => ne (differentPositions hk eqn)
  have cap : position cut ≤ 2 * k := by
    rcases cut with (b | (i | i)) <;> try cases b
    all_goals simp [position]
    all_goals omega
  generalize hq : position cut = q at diff cap ⊢
  by_cases hr : 2 * (cell hk p).1.val + 1 ≤ q <;>
    by_cases hc : q < 2 * (cell hk p).2.val + 2
  all_goals simp only [hr, hc, decide_true, decide_false]
  all_goals rcases p with (b | (i | i)) <;> try cases b
  all_goals simp [position, cell, gate, output] at diff hr hc ⊢
  all_goals omega

lemma sharp (k : Nat) (hk : 3 ≤ k) :
    ∃ (h : Fin k × Fin k → Bool → Bool → Bool) (t : Fin k × Fin k → Bool)
      (W : Finset (Fin k × Fin k)), Mono h ∧ W.card = 2 * k + 1 ∧ ¬ Fits h t W ∧
      ∀ e ∈ W, Fits h t (W.erase e) := by
  classical
  let h := Function.extend (cell hk) gate (fun _ _ _ => false)
  let t := Function.extend (cell hk) output (fun _ => false)
  let W := Finset.univ.image (cell hk)
  have hcell (p : Edge k) : h (cell hk p) = gate p := (differentCells hk).extend_apply ..
  have tcell (p : Edge k) : t (cell hk p) = output p := (differentCells hk).extend_apply ..
  refine ⟨h, t, W, ?_, ?_, ?_, ?_⟩
  · intro e a a' b b' ha hb
    by_cases belongs : ∃ p, cell hk p = e
    · obtain ⟨p, rfl⟩ := belongs
      simpa only [hcell] using gateMono p a a' b b' ha hb
    · simp [h, Function.extend_apply' _ _ _ belongs]
  · rw [Finset.card_image_of_injective _ (differentCells hk)]
    simp [Edge, Fintype.card_sum]
    omega
  · rintro ⟨x, y, sol⟩
    apply incompatible hk x y
    intro p
    simpa only [hcell, tcell] using sol (cell hk p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  · intro e he
    obtain ⟨cut, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨fun i => decide (2 * i.val + 1 ≤ position cut),
      fun j => decide (position cut < 2 * j.val + 2), ?_⟩
    intro f hf
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hf
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hmem
    rw [hcell, tcell]
    exact cutFits hk cut p (fun eqn => hne (congrArg _ eqn))

end PEqualNP.Outside.L_lib_1564

theorem PEqualNP.Outside.L_lib_1564 : (
  let mono := fun {m n : Nat} (h : Fin m × Fin n → Bool → Bool → Bool) =>
    ∀ (e : Fin m × Fin n) (a a' b b' : Bool),
      a ≤ a' → b ≤ b' → h e a b ≤ h e a' b'
  let fits := fun {m n : Nat} (h : Fin m × Fin n → Bool → Bool → Bool)
      (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)) =>
    ∃ (x : Fin m → Bool) (y : Fin n → Bool),
      ∀ e ∈ D, h e (x e.1) (y e.2) = t e
  (∀ (m n : Nat) (h : Fin m × Fin n → Bool → Bool → Bool)
      (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)),
    mono h → ¬ fits h t D →
      ∃ W ⊆ D, W.card ≤ m + n + 1 ∧ ¬ fits h t W) ∧
  (∀ k : Nat, 3 ≤ k →
    ∃ (h : Fin k × Fin k → Bool → Bool → Bool)
      (t : Fin k × Fin k → Bool) (W : Finset (Fin k × Fin k)),
      mono h ∧ W.card = 2 * k + 1 ∧ ¬ fits h t W ∧
        ∀ e ∈ W, fits h t (W.erase e))) := by
  dsimp only
  constructor
  · intro m n h t D hm bad
    apply PEqualNP.Outside.L_lib_1564.propagate hm bad (m + n) ∅ ∅ ∅
    all_goals simp
  · exact PEqualNP.Outside.L_lib_1564.sharp
