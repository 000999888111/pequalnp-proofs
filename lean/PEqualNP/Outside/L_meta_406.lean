import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_406_aux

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

def Budget (n w : Nat) (P : (Fin n → Bool) → Prop) : Prop :=
  (∀ x, ¬ P x) ∨ ∃ k, k + 1 ≤ w ∧ Builds n k P

theorem transfer {n u v : Nat} {P Q : (Fin n → Bool) → Prop}
    (hp : Budget n u P) (hu : u ≤ v) (h : ∀ x, P x ↔ Q x) : Budget n v Q := by
  rcases hp with hp | ⟨k, hk, hb⟩
  · exact Or.inl fun x hx => hp x ((h x).mpr hx)
  · exact Or.inr ⟨k, hk.trans hu, changeB hb (by rfl) h⟩

theorem leaf {n : Nat} (a : Fin n) : Budget n 1 (fun x => x a = true) :=
  Or.inr ⟨0, by decide, input a⟩

theorem merge {n u v : Nat} {P Q : (Fin n → Bool) → Prop}
    (hp : Budget n u P) (hq : Budget n v Q) :
    Budget n (u + v) (fun x => P x ∨ Q x) := by
  rcases hp with h | ⟨k, hk, hb⟩
  · exact transfer hq (by omega) (fun x => by simp [h x])
  rcases hq with h | ⟨l, hl, hc⟩
  · exact transfer (Or.inr ⟨k, hk, hb⟩ : Budget n u P) (by omega) (fun x => by simp [h x])
  · exact Or.inr ⟨k + l + 1, by omega, eitherB hb hc⟩

theorem addCenter {n w : Nat} (a : Fin n) {P : (Fin n → Bool) → Prop}
    (hp : Budget n w P) : Budget n (w + 1) (fun x => x a = true ∧ P x) := by
  rcases hp with h | ⟨k, hk, hb⟩
  · exact Or.inl fun x hx => h x hx.2
  · exact Or.inr ⟨0 + k + 1, by omega, both (input a) hb⟩

theorem leaves {n : Nat} {ι : Type} (a : ι → Fin n) (T : Finset ι) :
    Budget n T.card (fun x => ∃ e ∈ T, x (a e) = true) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert t T ht ih =>
    apply transfer (merge (leaf (a t)) ih) (by rw [Finset.card_insert_of_notMem ht]; omega)
    intro x
    simp

theorem groups {n : Nat} {ι : Type} (u v : ι → Fin n)
    (S : Finset (Fin n)) (E : Finset ι) (hs : ∀ e ∈ E, u e ∈ S) :
    Budget n (E.card + S.card) (fun x => ∃ e ∈ E, x (u e) = true ∧ x (v e) = true) := by
  classical
  induction S using Finset.induction_on generalizing E with
  | empty =>
    left
    rintro x ⟨e, he, _⟩
    simpa using hs e he
  | @insert t S ht ih =>
    let L := E.filter fun e => u e = t
    let R := E.filter fun e => u e ≠ t
    have hR : ∀ e ∈ R, u e ∈ S := by
      intro e he
      obtain ⟨hE, hn⟩ := Finset.mem_filter.mp he
      exact (Finset.mem_insert.mp (hs e hE)).resolve_left hn
    have hc : L.card + R.card = E.card := by
      exact Finset.card_filter_add_card_filter_not _
    apply transfer (merge (addCenter t (leaves v L)) (ih R hR))
      (by rw [Finset.card_insert_of_notMem ht]; omega)
    intro x
    constructor
    · rintro (⟨hx, e, he, hv⟩ | ⟨e, he, hu, hv⟩)
      · obtain ⟨hm, heq⟩ := Finset.mem_filter.mp he
        exact ⟨e, hm, heq ▸ hx, hv⟩
      · exact ⟨e, (Finset.mem_filter.mp he).1, hu, hv⟩
    · rintro ⟨e, he, hu, hv⟩
      by_cases h : u e = t
      · exact Or.inl ⟨h ▸ hu, e, Finset.mem_filter.mpr ⟨he, h⟩, hv⟩
      · exact Or.inr ⟨e, Finset.mem_filter.mpr ⟨he, h⟩, hu, hv⟩

theorem finish {n s w : Nat} {P : (Fin n → Bool) → Prop} [DecidablePred P]
    (hp : Budget n w P) (hw : w ≤ s + 1) : HasBinarySize n (fun x => decide (P x)) s := by
  rcases hp with h | ⟨k, hk, hb⟩
  · refine ⟨⟨[], n⟩, Nat.zero_le _, ?_⟩
    intro x
    change (List.ofFn x).getD n false = _
    simp [List.getD_eq_getElem?_getD, h x]
  · exact realize (changeB hb (by omega) (fun _ => Iff.rfl))

theorem coverBudget {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A S : Finset (Fin n)) (hs : CoverPromise.IsVertexCover G S) :
    Budget n (A.card + G.edgeFinset.card + S.card)
      (fun x => (∃ a ∈ A, x a = true) ∨ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true) := by
  classical
  have orient : ∀ e : ↥G.edgeFinset, ∃ u v : Fin n, u ∈ S ∧ e.val = s(u, v) := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hadj : G.Adj a b := by simpa using he
      rcases hs a b hadj with ha | hb
      · exact ⟨a, b, ha, rfl⟩
      · exact ⟨b, a, hb, Sym2.eq_swap⟩
  choose u v hS hedge using orient
  have hg := groups u v S Finset.univ (fun e _ => hS e)
  have ha := leaves (id : Fin n → Fin n) A
  apply transfer (merge ha hg) (by simp [Nat.add_assoc])
  intro x
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨e, _, hu, hv⟩
    have he := e.property
    rw [hedge e] at he
    exact ⟨u e, v e, by simpa using he, hu, hv⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    let e : ↥G.edgeFinset := ⟨s(a, b), by simpa using hab⟩
    have he : s(a, b) = s(u e, v e) := hedge e
    refine ⟨e, Finset.mem_univ _, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁ ▸ ha, h₂ ▸ hb⟩
    · exact ⟨h₂ ▸ hb, h₁ ▸ ha⟩

end PEqualNP.Outside.L_meta_406_aux

theorem PEqualNP.Outside.L_meta_406 :
∀ (n s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A S : Finset (Fin n)), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G S → A.card + G.edgeFinset.card + S.card ≤ s + 1 → PEqualNP.MetaComplexity.HasBinarySize n (fun x : Fin n → Bool => decide ((∃ a ∈ A, x a = true) ∨ ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true)) s := by
  intro n s G _ A S hs hw
  exact PEqualNP.Outside.L_meta_406_aux.finish (PEqualNP.Outside.L_meta_406_aux.coverBudget G A S hs) hw
