import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3504

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem ifPos {c : Prop} [Decidable c] {α : Type} (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ifNeg {c : Prop} [Decidable c] {α : Type} (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wApp (gs gs' : List Gate) (x : List Bool) : W (gs ++ gs') x = W gs' (W gs x) := by
  simp [W, List.foldl_append]

theorem wLen (gs : List Gate) : ∀ x : List Bool, (W gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [W]
  | cons g gs ih =>
    intro x
    have h := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    simp only [W, List.foldl_cons, List.length_cons] at h ⊢
    rw [h, List.length_append, List.length_singleton]
    omega

theorem wKeep (gs : List Gate) : ∀ (x : List Bool) (i : ℕ), i < x.length →
    (W gs x).getD i false = x.getD i false := by
  induction gs with
  | nil => intro x i _; simp [W]
  | cons g gs ih =>
    intro x i hi
    have h := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) i
      (by rw [List.length_append]; omega)
    simp only [W, List.foldl_cons] at h ⊢
    rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wSnoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  rw [wApp]
  simp [W]

theorem gateVal (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    (W gs x).getD (x.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i =>
        if i < x.length + j then (W gs x).getD i false else false) := by
  have hsplit : gs = (gs.take j ++ [gs[j]]) ++ gs.drop (j + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj,
      List.take_append_drop]
  have hlt : (W (gs.take j) x).length = x.length + j := by
    rw [wLen, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hpre : ∀ i, (W (gs.take j) x).getD i false =
      if i < x.length + j then (W gs x).getD i false else false := by
    intro i
    by_cases hi : i < x.length + j
    · rw [ifPos hi]
      have e : gs = gs.take j ++ gs.drop j := (List.take_append_drop j gs).symm
      conv_rhs => rw [e, wApp]
      exact (wKeep _ _ i (by rw [hlt]; exact hi)).symm
    · rw [ifNeg hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlt]; omega)]
      rfl
  have h1 : (W gs x).getD (x.length + j) false =
      (W (gs.take j ++ [gs[j]]) x).getD (x.length + j) false := by
    conv_lhs => rw [hsplit, wApp]
    exact wKeep _ _ (x.length + j) (by rw [wLen, List.length_append, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj), List.length_singleton]; omega)
  rw [h1, wSnoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlt]), hlt,
    Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro i _
  exact hpre i

def inp {α : Type} [DecidableEq α] (m : ℕ) (b : Fin m → Finset α) (γ : α) : List Bool :=
  List.ofFn fun j : Fin m => decide (γ ∈ b j)

def Xs {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (b : Fin m → Finset α) (gs : List Gate)
    (w : ℕ) : Finset α :=
  Finset.univ.filter (fun γ => (W gs (inp m b γ)).getD w false = true)

theorem inpLen {α : Type} [DecidableEq α] (m : ℕ) (b : Fin m → Finset α) (γ : α) :
    (inp m b γ).length = m := by
  simp [inp]

theorem xsIn {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (b : Fin m → Finset α)
    (gs : List Gate) (w : ℕ) (hw : w < m) : Xs m b gs w = b ⟨w, hw⟩ := by
  ext γ
  unfold Xs
  rw [Finset.mem_filter, wKeep gs _ w (by rw [inpLen]; exact hw)]
  simp [inp, List.getD_eq_getElem?_getD, hw]

theorem xsOr {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (b : Fin m → Finset α)
    (gs : List Gate) (j : ℕ) (hj : j < gs.length) (hop : gs[j].op = GateOp.or) (γ : α) :
    γ ∈ Xs m b gs (m + j) ↔ ∃ i ∈ gs[j].inputs, i < m + j ∧ γ ∈ Xs m b gs i := by
  unfold Xs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := gateVal gs (inp m b γ) j hj
  rw [inpLen] at h
  rw [h, hop]
  simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
  constructor
  · rintro ⟨v, ⟨i, hi, rfl⟩, hv⟩
    by_cases hlt : i < m + j
    · rw [ifPos hlt] at hv
      exact ⟨i, hi, hlt, hv⟩
    · rw [ifNeg hlt] at hv
      exact absurd hv (by simp)
  · rintro ⟨i, hi, hlt, hv⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by rw [ifPos hlt]; exact hv⟩

theorem xsAnd {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (b : Fin m → Finset α)
    (gs : List Gate) (j : ℕ) (hj : j < gs.length) (hop : gs[j].op = GateOp.and) (γ : α) :
    γ ∈ Xs m b gs (m + j) ↔ ∀ i ∈ gs[j].inputs, i < m + j ∧ γ ∈ Xs m b gs i := by
  unfold Xs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := gateVal gs (inp m b γ) j hj
  rw [inpLen] at h
  rw [h, hop]
  simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
  constructor
  · intro H i hi
    have hv := H _ ⟨i, hi, rfl⟩
    by_cases hlt : i < m + j
    · rw [ifPos hlt] at hv
      exact ⟨hlt, hv⟩
    · rw [ifNeg hlt] at hv
      exact absurd hv (by simp)
  · rintro H v ⟨i, hi, rfl⟩
    obtain ⟨hlt, hv⟩ := H i hi
    rw [ifPos hlt]
    exact hv

def pr {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (b : Fin m → Finset α) (gs : List Gate)
    (A : Finset α) (g : Gate) : Finset α × Finset α :=
  (Xs m b gs (g.inputs.getD 0 0) \ A, Xs m b gs (g.inputs.getD 1 0) \ A)

theorem inv {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (b : Fin m → Finset α) (gs : List Gate)
    (A : Finset α) (hM : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (y : α) (F : Finset α → Prop) (hne : ∃ S, F S) (hsub : ∀ S, F S → S ⊆ Aᶜ)
    (hup : ∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T) (hb : ∀ j : Fin m, y ∈ b j → F (b j \ A))
    (hno : ∀ j, (hj : j < gs.length) → gs[j].op = GateOp.and →
      ¬ (F (pr m b gs A gs[j]).1 ∧ F (pr m b gs A gs[j]).2 ∧
        ¬ F ((pr m b gs A gs[j]).1 ∩ (pr m b gs A gs[j]).2))) :
    ∀ w, w < m + gs.length → y ∈ Xs m b gs w → F (Xs m b gs w \ A) := by
  have hc : ∀ S : Finset α, S \ A ⊆ Aᶜ := by
    intro S γ hγ
    rw [Finset.mem_sdiff] at hγ
    exact Finset.mem_compl.mpr hγ.2
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hy
    by_cases hwm : w < m
    · rw [xsIn m b gs w hwm] at hy ⊢
      exact hb ⟨w, hwm⟩ hy
    · have hj : w - m < gs.length := by omega
      have e : w = m + (w - m) := by omega
      obtain ⟨hop, hlen⟩ := hM _ (List.getElem_mem hj)
      rw [e] at hy ⊢
      rcases hop with hand | hor
      · have hall := (xsAnd m b gs (w - m) hj hand y).mp hy
        have hchar := xsAnd m b gs (w - m) hj hand
        rcases hin : gs[w - m].inputs with _ | ⟨i, _ | ⟨k, _ | ⟨l, rest⟩⟩⟩
        · obtain ⟨S, hS⟩ := hne
          refine hup S _ hS ?_ (hc _)
          intro γ hγ
          rw [Finset.mem_sdiff]
          refine ⟨(hchar γ).mpr (by rw [hin]; intro i hi; exact absurd hi (by simp)), ?_⟩
          exact Finset.mem_compl.mp (hsub S hS hγ)
        · rw [hin] at hall
          obtain ⟨hilt, hyi⟩ := hall i (by simp)
          have heq : Xs m b gs (m + (w - m)) = Xs m b gs i := by
            ext γ
            rw [hchar γ, hin]
            constructor
            · intro H
              exact (H i (by simp)).2
            · intro H i' hi'
              have : i' = i := by simpa using hi'
              rw [this]
              exact ⟨hilt, H⟩
          rw [heq]
          exact ih i (by omega) (by omega) hyi
        · rw [hin] at hall
          obtain ⟨hilt, hyi⟩ := hall i (by simp)
          obtain ⟨hklt, hyk⟩ := hall k (by simp)
          have f1 := ih i (by omega) (by omega) hyi
          have f2 := ih k (by omega) (by omega) hyk
          have hns := hno (w - m) hj hand
          have hp : pr m b gs A gs[w - m] = (Xs m b gs i \ A, Xs m b gs k \ A) := by
            unfold pr
            rw [hin]
            rfl
          rw [hp] at hns
          have f3 : F ((Xs m b gs i \ A) ∩ (Xs m b gs k \ A)) := by
            by_contra hc'
            exact hns ⟨f1, f2, hc'⟩
          have heq : Xs m b gs (m + (w - m)) \ A = (Xs m b gs i \ A) ∩ (Xs m b gs k \ A) := by
            ext γ
            rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_sdiff, hchar γ, hin]
            constructor
            · rintro ⟨H, hA⟩
              exact ⟨⟨(H i (by simp)).2, hA⟩, ⟨(H k (by simp)).2, hA⟩⟩
            · rintro ⟨⟨h1, hA⟩, ⟨h2, _⟩⟩
              refine ⟨?_, hA⟩
              intro i' hi'
              have hi'' : i' = i ∨ i' = k := by simpa using hi'
              rcases hi'' with h | h
              · rw [h]; exact ⟨hilt, h1⟩
              · rw [h]; exact ⟨hklt, h2⟩
          rw [heq]
          exact f3
        · rw [hin] at hlen
          simp at hlen
      · obtain ⟨i, hi, hilt, hyi⟩ := (xsOr m b gs (w - m) hj hor y).mp hy
        have f1 := ih i (by omega) (by omega) hyi
        refine hup _ _ f1 ?_ (hc _)
        intro γ hγ
        rw [Finset.mem_sdiff] at hγ ⊢
        exact ⟨(xsOr m b gs (w - m) hj hor γ).mpr ⟨i, hi, hilt, hγ.1⟩, hγ.2⟩

end PEqualNP.Outside.L_lib_3504

open PEqualNP.Outside.L_lib_3504 in
theorem PEqualNP.Outside.L_lib_3504 :
∀ (α : Type) [Fintype α] [DecidableEq α] (m a : ℕ) (b : Fin m → Finset α) (A : Finset α),
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    Nat.card {j : Fin C.gates.length //
      (C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.and} ≤ a ∧
    ∀ γ : α, C.eval (List.ofFn fun j : Fin m => decide (γ ∈ b j)) = decide (γ ∈ A)) →
  ∃ P : List (Finset α × Finset α),
    P.length ≤ a ∧ (∀ p ∈ P, p.1 ⊆ Aᶜ ∧ p.2 ⊆ Aᶜ) ∧
    ∀ y ∈ A, ∀ F : Finset α → Prop,
      (∃ S, F S) → (∀ S, F S → S ⊆ Aᶜ) → (∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T) → ¬ F ∅ →
      (∀ j : Fin m, y ∈ b j → F (b j \ A)) →
      ∃ p ∈ P, F p.1 ∧ F p.2 ∧ ¬ F (p.1 ∩ p.2) := by
  intro α _ _ m a b A hC
  obtain ⟨C, hM, hcard, hev⟩ := hC
  classical
  have hM' : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨h1, h2⟩ := hM g hg
    exact ⟨by simpa using h1, h2⟩
  refine ⟨((Finset.univ : Finset (Fin C.gates.length)).filter (fun j =>
      (C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.and)).toList.map
        (fun j => pr m b C.gates A (C.gates.get j)), ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    convert hcard
  · intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    constructor
    · intro γ hγ
      unfold pr at hγ
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hγ).2
    · intro γ hγ
      unfold pr at hγ
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hγ).2
  · intro y hy F hne hsub hup hF0 hb
    by_contra hnone
    have hno : ∀ j, (hj : j < C.gates.length) →
        C.gates[j].op = PEqualNP.CircuitLowerBounds.GateOp.and →
        ¬ (F (pr m b C.gates A C.gates[j]).1 ∧ F (pr m b C.gates A C.gates[j]).2 ∧
          ¬ F ((pr m b C.gates A C.gates[j]).1 ∩ (pr m b C.gates A C.gates[j]).2)) := by
      intro j hj hand hsplit
      apply hnone
      refine ⟨pr m b C.gates A C.gates[j], ?_, hsplit⟩
      rw [List.mem_map]
      refine ⟨⟨j, hj⟩, ?_, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hand⟩
    have hXo : Xs m b C.gates C.output = A := by
      ext γ
      unfold Xs
      rw [Finset.mem_filter]
      have h := hev γ
      have e : C.eval (inp m b γ) = (W C.gates (inp m b γ)).getD C.output false := rfl
      rw [show (List.ofFn fun j : Fin m => decide (γ ∈ b j)) = inp m b γ from rfl, e] at h
      rw [h]
      simp
    by_cases ho : C.output < m + C.gates.length
    · have h := inv m b C.gates A hM' y F hne hsub hup hb hno C.output ho (by rw [hXo]; exact hy)
      rw [hXo, Finset.sdiff_self] at h
      exact hF0 h
    · have hy' : y ∈ Xs m b C.gates C.output := by rw [hXo]; exact hy
      unfold Xs at hy'
      rw [Finset.mem_filter, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [wLen, inpLen]; omega)] at hy'
      exact absurd hy'.2 (by simp)
