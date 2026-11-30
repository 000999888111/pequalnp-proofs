import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_94760_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (cstep w g).length := by
      simp only [cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (cstep w g) hlen]
    exact getD_app_lt _ _ _ _ hi

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl cstep x := rfl

theorem wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  rw [wires_eq, foldl_len]; rfl

theorem wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [wires_eq]; exact foldl_stable _ _ _ hj

theorem wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl cstep (cstep (l1.foldl cstep x) g) := by
    rw [wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl cstep x).length = x.length + k := by rw [foldl_len, hl1]
  have hcl : (cstep (l1.foldl cstep x) g).length = x.length + k + 1 := by
    simp only [cstep, List.length_append, List.length_singleton, hW]
  have key : ∀ j, j < x.length + k → (C.wires x).getD j false = (l1.foldl cstep x).getD j false := by
    intro j hj
    rw [hw, foldl_stable _ _ _ (by omega)]
    exact getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl cstep x).getD i false) := by
    rw [hw, foldl_stable _ _ _ (by omega)]
    simp only [cstep]
    rw [getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact getD_ge _ _ _ (by omega)

def IsNot (C : Circuit) (k : ℕ) : Prop := ∃ g : Gate, C.gates[k]? = some g ∧ g.op = GateOp.not

def RSpec (C : Circuit) (n : ℕ) (R : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ k p j : ℕ, R k p j ↔ ∃ g : Gate, C.gates[k]? = some g ∧ g.inputs[p]? = some j ∧ j < n + k ∧
    (p = 0 ∨ g.op ≠ GateOp.not)

theorem indep (C : Circuit) (n : ℕ) (R : ℕ → ℕ → ℕ → Prop) (hR : RSpec C n R)
    (S : Set ℕ) (hS : ∀ k p j : ℕ, n + k ∈ S → R k p j → j ∈ S)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (hxy : ∀ j, j ∈ S → j < n → x.getD j false = y.getD j false) :
    ∀ w, w ∈ S → (C.wires x).getD w false = (C.wires y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro hw
  by_cases h1 : w < n
  · rw [wires_input C x w (by omega), wires_input C y w (by omega)]
    exact hxy w hw h1
  obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
  cases hg : C.gates[k]? with
  | none =>
    have hk : C.gates.length ≤ k := List.getElem?_eq_none_iff.mp hg
    have hs : C.size = C.gates.length := rfl
    rw [getD_ge _ _ _ (by rw [wires_len, hx]; omega), getD_ge _ _ _ (by rw [wires_len, hy]; omega)]
  | some g =>
    have ex := wires_gate C x k g hg
    have ey := wires_gate C y k g hg
    rw [hx] at ex
    rw [hy] at ey
    rw [ex, ey]
    have hin : ∀ p j, g.inputs[p]? = some j → j < n + k → (p = 0 ∨ g.op ≠ GateOp.not) →
        (C.wires x).getD j false = (C.wires y).getD j false := by
      intro p j hp hj hop
      exact ih j hj (hS k p j hw ((hR k p j).2 ⟨g, hg, hp, hj, hop⟩))
    by_cases hnot : g.op = GateOp.not
    · rw [hnot]
      simp only [GateOp.eval]
      cases hi : g.inputs with
      | nil => rfl
      | cons j rest =>
        simp only [List.map_cons, List.headD_cons]
        split_ifs with hj
        · rw [hin 0 j (by simp [hi]) hj (Or.inl rfl)]
        · rfl
    · congr 1
      apply List.map_congr_left
      intro j hjm
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hjm
      split_ifs with hj
      · exact hin p j hp hj (Or.inr hnot)
      · rfl

theorem input_mem (n : ℕ) (f : (Fin n → Bool) → Bool) (C : Circuit) (R : ℕ → ℕ → ℕ → Prop)
    (hR : RSpec C n R)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i)))
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (S : Set ℕ) (hout : C.output ∈ S) (hS : ∀ k p j : ℕ, n + k ∈ S → R k p j → j ∈ S)
    (i : ℕ) (hi : i < n) : i ∈ S := by
  by_contra hiS
  obtain ⟨x, hx⟩ := hdep ⟨i, hi⟩
  apply hx
  rw [← hC, ← hC]
  unfold Circuit.eval
  apply indep C n R hR S hS _ _ (by simp) (by simp) _ _ hout
  intro j hj hjn
  rw [getD_ofFn, getD_ofFn, dif_pos hjn, dif_pos hjn]
  have hne : (⟨j, hjn⟩ : Fin n) ≠ ⟨i, hi⟩ := by
    intro h
    apply hiS
    have : j = i := congrArg Fin.val h
    rw [← this]; exact hj
  rw [Function.update_of_ne hne]

theorem R_facts (C : Circuit) (n : ℕ) (R : ℕ → ℕ → ℕ → Prop) (hR : RSpec C n R)
    (hFan : FanInTwo C) {k p j : ℕ} (h : R k p j) : k < C.size ∧ p < 2 ∧ j < n + k := by
  obtain ⟨g, hg, hp, hj, -⟩ := (hR k p j).1 h
  have hk : k < C.gates.length := lt_of_getElem_some hg
  have hmem : g ∈ C.gates := List.mem_iff_getElem?.2 ⟨k, hg⟩
  have hl := (hFan g hmem).2
  have hp' : p < g.inputs.length := lt_of_getElem_some hp
  exact ⟨hk, by omega, hj⟩

theorem R_unique (C : Circuit) (n : ℕ) (R : ℕ → ℕ → ℕ → Prop) (hR : RSpec C n R)
    {k p j j' : ℕ} (h : R k p j) (h' : R k p j') : j = j' := by
  obtain ⟨g, hg, hp, -, -⟩ := (hR k p j).1 h
  obtain ⟨g', hg', hp', -, -⟩ := (hR k p j').1 h'
  rw [hg] at hg'
  have hgg : g = g' := Option.some.inj hg'
  subst hgg
  rw [hp] at hp'
  exact Option.some.inj hp'

theorem R_one_not (C : Circuit) (n : ℕ) (R : ℕ → ℕ → ℕ → Prop) (hR : RSpec C n R)
    {k j : ℕ} (h : R k 1 j) : ¬ IsNot C k := by
  rintro ⟨g', hg', hop⟩
  obtain ⟨g, hg, -, -, h1⟩ := (hR k 1 j).1 h
  rw [hg] at hg'
  have hgg : g = g' := Option.some.inj hg'
  subst hgg
  rcases h1 with h1 | h1
  · exact absurd h1 (by norm_num)
  · exact h1 hop

theorem count_le (R : ℕ → ℕ → ℕ → Prop)
    (huniq : ∀ k p j j' : ℕ, R k p j → R k p j' → j = j')
    (X : Finset ℕ) (Y : Finset (ℕ × ℕ)) (h : ∀ w ∈ X, ∃ kp ∈ Y, R kp.1 kp.2 w) :
    X.card ≤ Y.card := by
  classical
  let φ : ℕ → ℕ × ℕ := fun w => if hw : w ∈ X then Classical.choose (h w hw) else (0, 0)
  have hφ : ∀ w ∈ X, φ w ∈ Y ∧ R (φ w).1 (φ w).2 w := by
    intro w hw
    simp only [φ, dif_pos hw]
    exact Classical.choose_spec (h w hw)
  apply Finset.card_le_card_of_injOn φ
  · intro w hw
    exact (hφ w (Finset.mem_coe.1 hw)).1
  · intro a ha b hb hab
    have h1 := (hφ a (Finset.mem_coe.1 ha)).2
    have h2 := (hφ b (Finset.mem_coe.1 hb)).2
    rw [hab] at h1
    exact huniq _ _ _ _ h1 h2

theorem card_edges (E : Finset (ℕ × ℕ)) (Z AO : Finset ℕ)
    (h : ∀ kp ∈ E, (kp.2 = 0 ∧ kp.1 ∈ Z) ∨ (kp.2 = 1 ∧ kp.1 ∈ AO)) :
    E.card ≤ Z.card + AO.card := by
  classical
  calc E.card ≤ (Z ×ˢ ({0} : Finset ℕ) ∪ AO ×ˢ ({1} : Finset ℕ)).card := by
        apply Finset.card_le_card
        intro kp hkp
        obtain ⟨k, p⟩ := kp
        rcases h _ hkp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only at h1 h2
          subst h1
          exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨h2, Finset.mem_singleton_self _⟩)
        · simp only at h1 h2
          subst h1
          exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨h2, Finset.mem_singleton_self _⟩)
    _ ≤ (Z ×ˢ ({0} : Finset ℕ)).card + (AO ×ˢ ({1} : Finset ℕ)).card := Finset.card_union_le _ _
    _ = Z.card + AO.card := by simp only [Finset.card_product, Finset.card_singleton, mul_one]

theorem s_sub (C : Circuit) (s : Finset ℕ)
    (hs : ∀ k ∈ s, ∃ g : Gate, C.gates[k]? = some g ∧ g.op = GateOp.not) :
    ∀ k ∈ s, k < C.size ∧ IsNot C k := by
  intro k hk
  obtain ⟨g, hg, hop⟩ := hs k hk
  exact ⟨lt_of_getElem_some hg, g, hg, hop⟩

theorem main_proof : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (C : Circuit) (t : ℕ),
    (∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i))) → FanInTwo C →
    (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) →
    (∃ s : Finset ℕ, s.card = t ∧ ∀ k ∈ s, ∃ g : Gate, C.gates[k]? = some g ∧
      g.op = GateOp.not) → n - 1 + t ≤ C.size := by
  intro n f C t hdep hFan hC ⟨s, hs, hsnot⟩
  classical
  let R : ℕ → ℕ → ℕ → Prop := fun k p j => ∃ g : Gate, C.gates[k]? = some g ∧
    g.inputs[p]? = some j ∧ j < n + k ∧ (p = 0 ∨ g.op ≠ GateOp.not)
  have hR : RSpec C n R := fun _ _ _ => Iff.rfl
  let Live : Set ℕ := {w | ∀ S : Set ℕ, C.output ∈ S → (∀ k p j : ℕ, n + k ∈ S → R k p j → j ∈ S) →
    w ∈ S}
  have hLclosed : ∀ k p j : ℕ, n + k ∈ Live → R k p j → j ∈ Live :=
    fun k p j hk hr S ho hS => hS k p j (hk S ho hS) hr
  have hLout : C.output ∈ Live := fun S ho _ => ho
  have hLin : ∀ i, i < n → i ∈ Live := fun i hi S ho hS => input_mem n f C R hR hdep hC S ho hS i hi
  have hrd : ∀ w ∈ Live, w ≠ C.output → ∃ k p : ℕ, n + k ∈ Live ∧ R k p w := by
    intro w hw hne
    have hT := hw {w | w = C.output ∨ ∃ k p : ℕ, n + k ∈ Live ∧ R k p w} (Or.inl rfl) (by
      intro k p j hk hr
      refine Or.inr ⟨k, p, ?_, hr⟩
      rcases hk with hk | ⟨k', p', hk', hr'⟩
      · rw [hk]; exact hLout
      · exact hLclosed k' p' _ hk' hr')
    rcases hT with h | h
    · exact absurd h hne
    · exact h
  let LG := (Finset.range C.size).filter (fun k => n + k ∈ Live)
  let AO := LG.filter (fun k => ¬ IsNot C k)
  let V := Finset.range n ∪ LG.image (fun k => n + k)
  have hVcard : V.card = n + LG.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_range,
      Finset.card_image_of_injective _ (add_right_injective n)]
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    omega
  let E := (LG ×ˢ Finset.range 2).filter (fun kp : ℕ × ℕ => ∃ j, R kp.1 kp.2 j)
  have hE : E.card ≤ LG.card + AO.card := by
    apply card_edges
    intro kp hkp
    obtain ⟨k, p⟩ := kp
    simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkp
    obtain ⟨⟨hk, hp⟩, j, hr⟩ := hkp
    interval_cases p
    · exact Or.inl ⟨rfl, hk⟩
    · exact Or.inr ⟨rfl, Finset.mem_filter.2 ⟨hk, R_one_not C n R hR hr⟩⟩
  have hD : (V.erase C.output).card ≤ E.card := by
    apply count_le R (fun k p j j' h h' => R_unique C n R hR h h')
    intro w hw
    rw [Finset.mem_erase] at hw
    have hwL : w ∈ Live := by
      rcases Finset.mem_union.mp hw.2 with h | h
      · exact hLin w (Finset.mem_range.mp h)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hk).2
    obtain ⟨k, p, hk, hr⟩ := hrd w hwL hw.1
    obtain ⟨hks, hp, _⟩ := R_facts C n R hR hFan hr
    refine ⟨(k, p), ?_, hr⟩
    simp only [E, LG, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨hks, hk⟩, hp⟩, w, hr⟩
  have hV1 : V.card - 1 ≤ (V.erase C.output).card := Finset.pred_card_le_card_erase
  have hss := s_sub C s hsnot
  have hsub : AO ∪ s ⊆ Finset.range C.size := by
    intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    · exact Finset.mem_range.2 (hss k h).1
  have hdisj : Disjoint AO s := by
    rw [Finset.disjoint_left]
    intro k hk hks
    exact (Finset.mem_filter.mp hk).2 (hss k hks).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hcard
  omega

end PEqualNP.Outside.L_meta_94760_aux

theorem PEqualNP.Outside.L_meta_94760 :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit) (t : ℕ), (∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i))) → PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) → (∃ s : Finset ℕ, s.card = t ∧ ∀ k ∈ s, ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[k]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) → n - 1 + t ≤ C.size :=
  PEqualNP.Outside.L_meta_94760_aux.main_proof
