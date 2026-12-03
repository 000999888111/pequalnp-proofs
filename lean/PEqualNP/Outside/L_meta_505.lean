import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_505_aux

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

def Builds (n k : Nat) (P : (Fin n → Bool) → Prop) : Prop :=
  ∀ A : List BinaryGate, ∃ B : List BinaryGate, ∃ i : Nat,
    B.length ≤ k ∧ i < n + (A ++ B).length ∧
    ∀ x, (W (A ++ B) (List.ofFn x)).getD i false = true ↔ P x

theorem input {n : Nat} (a : Fin n) : Builds n 0 (fun x => x a = true) := by
  intro A
  refine ⟨[], a.val, by simp, by simp; omega, ?_⟩
  intro x
  rw [W_input _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, a.isLt]

theorem pair {n k l : Nat} {P Q : (Fin n → Bool) → Prop}
    (op : Bool → Bool → Bool) (R : Prop → Prop → Prop)
    (hop : ∀ b c, op b c = true ↔ R (b = true) (c = true))
    (hp : Builds n k P) (hq : Builds n l Q) :
    Builds n (k + l + 1) (fun x => R (P x) (Q x)) := by
  intro A
  obtain ⟨B, i, hk, hi, he⟩ := hp A
  obtain ⟨D, j, hl, _, hj⟩ := hq (A ++ B)
  let g : BinaryGate := ⟨op, i, j⟩
  let E := (A ++ B) ++ D
  refine ⟨(B ++ D) ++ [g], n + E.length, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · simp [E]
  · intro x
    have eqs : A ++ ((B ++ D) ++ [g]) = E ++ [g] := by simp [E]
    have last := W_last E g (List.ofFn x)
    rw [List.length_ofFn] at last
    rw [eqs, last]
    change op ((W E (List.ofFn x)).getD i false) ((W E (List.ofFn x)).getD j false) = true ↔ _
    rw [hop, W_getD_prefix _ D _ _ (by simpa using hi), he, hj]

theorem both {n k l : Nat} {P Q : (Fin n → Bool) → Prop}
    (hp : Builds n k P) (hq : Builds n l Q) : Builds n (k + l + 1) (fun x => P x ∧ Q x) :=
  pair Bool.and And (by simp) hp hq

theorem eitherB {n k l : Nat} {P Q : (Fin n → Bool) → Prop}
    (hp : Builds n k P) (hq : Builds n l Q) : Builds n (k + l + 1) (fun x => P x ∨ Q x) :=
  pair Bool.or Or (by simp) hp hq

theorem changeB {n k l : Nat} {P Q : (Fin n → Bool) → Prop}
    (hp : Builds n k P) (hkl : k ≤ l) (h : ∀ x, P x ↔ Q x) : Builds n l Q := by
  intro A
  obtain ⟨B, i, hk, hi, he⟩ := hp A
  exact ⟨B, i, hk.trans hkl, hi, fun x => (he x).trans (h x)⟩

theorem realize {n k : Nat} {P : (Fin n → Bool) → Prop} [DecidablePred P]
    (hp : Builds n k P) : HasBinarySize n (fun x => decide (P x)) k := by
  obtain ⟨B, i, hk, _, he⟩ := hp []
  refine ⟨⟨B, i⟩, hk, ?_⟩
  intro x
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  change (W B (List.ofFn x)).getD i false = true ↔ P x
  simpa only [List.nil_append] using he x

def vertex {n : Nat} (hn : 0 < n) (a : Nat) : Fin n :=
  ⟨a % n, Nat.mod_lt _ hn⟩

def segment {n : Nat} (hn : 0 < n) (a k : Nat) (x : Fin n → Bool) : Prop :=
  ∃ i : Nat, a ≤ i ∧ i < a + k ∧ x (vertex hn i) = true ∧ x (vertex hn (i + 1)) = true

theorem twoEdges {n : Nat} (hn : 0 < n) (a : Nat) :
    Builds n 2 (segment hn a 2) := by
  apply changeB (both (input (vertex hn (a + 1)))
    (eitherB (input (vertex hn a)) (input (vertex hn (a + 2))))) (by decide)
  intro x
  constructor
  · rintro ⟨hm, hl | hr⟩
    · exact ⟨a, by omega, by omega, hl, hm⟩
    · exact ⟨a + 1, by omega, by omega, hm, hr⟩
  · rintro ⟨i, hi, hj, hl, hr⟩
    rcases show i = a ∨ i = a + 1 by omega with rfl | rfl
    · exact ⟨hr, Or.inl hl⟩
    · exact ⟨hl, Or.inr hr⟩

theorem segBuild {n : Nat} (hn : 0 < n) (k : Nat) (hk : 0 < k) (a : Nat) :
    Builds n (k + (k + 1) / 2 - 1) (segment hn a k) := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    rcases k with _ | k
    · omega
    rcases k with _ | k
    · apply changeB (both (input (vertex hn a)) (input (vertex hn (a + 1)))) (by decide)
      intro x
      constructor
      · rintro ⟨hl, hr⟩
        exact ⟨a, by omega, by omega, hl, hr⟩
      · rintro ⟨i, hi, hj, hl, hr⟩
        obtain rfl : i = a := by omega
        exact ⟨hl, hr⟩
    by_cases hz : k = 0
    · subst k
      exact twoEdges hn a
    · have rest := ih k (by omega) (by omega) (a + 2)
      apply changeB (eitherB (twoEdges hn a) rest) (by omega)
      intro x
      constructor
      · rintro (⟨i, hi, hj, hl, hr⟩ | ⟨i, hi, hj, hl, hr⟩) <;>
          exact ⟨i, by omega, by omega, hl, hr⟩
      · rintro ⟨i, hi, hj, hl, hr⟩
        by_cases ht : i < a + 2
        · exact Or.inl ⟨i, hi, ht, hl, hr⟩
        · exact Or.inr ⟨i, by omega, by omega, hl, hr⟩

end PEqualNP.Outside.L_meta_505_aux

theorem PEqualNP.Outside.L_meta_505 :
∀ n s : ℕ, 5 ≤ n → n + (n + 1) / 2 ≤ s + 1 → PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => decide (∃ i j : Fin n, (i.val + 1) % n = j.val ∧ x i = true ∧ x j = true)) s := by
  intro n s hn hs
  have hpos : 0 < n := by omega
  apply PEqualNP.Outside.L_meta_505_aux.realize
  apply PEqualNP.Outside.L_meta_505_aux.changeB
    (PEqualNP.Outside.L_meta_505_aux.segBuild hpos n hpos 0) (by omega)
  intro x
  constructor
  · rintro ⟨i, _, hi, hl, hr⟩
    have hi' : i < n := by omega
    refine ⟨PEqualNP.Outside.L_meta_505_aux.vertex hpos i, PEqualNP.Outside.L_meta_505_aux.vertex hpos (i + 1), ?_, hl, hr⟩
    simp [PEqualNP.Outside.L_meta_505_aux.vertex, Nat.mod_eq_of_lt hi']
  · rintro ⟨i, j, he, hl, hr⟩
    refine ⟨i.val, by omega, by omega, ?_, ?_⟩
    · simpa [PEqualNP.Outside.L_meta_505_aux.vertex, Nat.mod_eq_of_lt i.isLt] using hl
    · have hj : PEqualNP.Outside.L_meta_505_aux.vertex hpos (i.val + 1) = j := Fin.ext he
      simpa only [hj] using hr

