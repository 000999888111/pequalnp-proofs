import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60325

open Finset Classical

def eV (n : Nat) : (Fin n × Bool) ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.val + p.2.toNat, by cases p.2 <;> simp <;> omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, decide (k.val % 2 = 1))
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, b⟩
    cases b <;> ext <;> simp <;> omega
  right_inv k := by
    rcases k with ⟨k, hk⟩
    ext
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h] <;> omega

def eX (n : Nat) : Finset (Fin n × Bool) ≃ Finset (Fin (2 * n)) :=
  Equiv.finsetCongr (eV n)

@[simp] lemma mem_eX {n : Nat} (x : Finset (Fin n × Bool)) (v : Fin n × Bool) :
    eV n v ∈ eX n x ↔ v ∈ x := by
  simp [eX]

@[simp] lemma mem_eX_symm {n : Nat} (u : Finset (Fin (2 * n))) (v : Fin n × Bool) :
    v ∈ (eX n).symm u ↔ eV n v ∈ u := by
  have h := mem_eX ((eX n).symm u) v
  simpa using h.symm

lemma dec_mem_eX {n : Nat} (x : Finset (Fin n × Bool)) (v : Fin n × Bool)
    [Decidable (eV n v ∈ eX n x)] [Decidable (v ∈ x)] :
    decide (eV n v ∈ eX n x) = decide (v ∈ x) := by
  by_cases h : v ∈ x
  · have h' : eV n v ∈ eX n x := (mem_eX x v).mpr h
    simp [h, h']
  · have h' : eV n v ∉ eX n x := fun hc => h ((mem_eX x v).mp hc)
    simp [h, h']

lemma dec_mem_eX_symm {n : Nat} (u : Finset (Fin (2 * n))) (v : Fin n × Bool)
    [Decidable (v ∈ (eX n).symm u)] [Decidable (eV n v ∈ u)] :
    decide (v ∈ (eX n).symm u) = decide (eV n v ∈ u) := by
  by_cases h : eV n v ∈ u
  · have h' : v ∈ (eX n).symm u := (mem_eX_symm u v).mpr h
    simp [h, h']
  · have h' : v ∉ (eX n).symm u := fun hc => h ((mem_eX_symm u v).mp hc)
    simp [h, h']

def wiresFrom (gs : List PEqualNP.CircuitLowerBounds.Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma length_wiresFrom (gs : List PEqualNP.CircuitLowerBounds.Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    have hstep : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [hstep, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

lemma wiresFrom_snoc (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (g : PEqualNP.CircuitLowerBounds.Gate) (w : List Bool) :
    wiresFrom (gs ++ [g]) w =
      wiresFrom gs w ++ [g.op.eval (g.inputs.map fun i => (wiresFrom gs w).getD i false)] := by
  simp [wiresFrom, List.foldl_append]

lemma getD_snoc (V : List Bool) (e : Bool) (i : Nat) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma gateAt_eq_getElem (C : PEqualNP.CircuitLowerBounds.Circuit) (j : Nat) (hj : j < C.gates.length) :
    PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
  unfold PEqualNP.MetaComplexity.NestedCover.gateAt
  exact List.getD_eq_getElem C.gates _ hj

lemma rewire_circuit {m : Nat} (in1 in2 : List Bool) (h1 : in1.length = m) (h2 : in2.length = m)
    (π : Nat → Nat) (hπ_lt : ∀ i < m, π i < m) (hπ_ge : ∀ i, m ≤ i → π i = i)
    (hπ_val : ∀ i < m, in2.getD (π i) false = in1.getD i false)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hmono : PEqualNP.MetaComplexity.Monotone2 C)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack m C)
    (hout : C.output < m + C.size) :
    let C' : PEqualNP.CircuitLowerBounds.Circuit :=
      ⟨C.gates.map (fun g => ⟨g.op, g.inputs.map π⟩), π C.output⟩
    PEqualNP.MetaComplexity.Monotone2 C' ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack m C' ∧
    C'.output < m + C'.size ∧
    C'.size = C.size ∧
    ∀ t < m + C.size, (C'.wires in2).getD (π t) false = (C.wires in1).getD t false := by
  intro C'
  have hsz : C'.size = C.size := by simp [C', PEqualNP.CircuitLowerBounds.Circuit.size]
  have hmono' : PEqualNP.MetaComplexity.Monotone2 C' := by
    intro g hg
    simp only [C', List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    obtain ⟨hop, hlen⟩ := hmono g0 hg0
    exact ⟨hop, by simpa using hlen⟩
  have hrb_elem : ∀ (j : Nat) (hj : j < C.gates.length), ∀ i ∈ C.gates[j].inputs, i < m + j := by
    intro j hj i hi
    have := hrb j hj i
    rw [gateAt_eq_getElem C j hj] at this
    exact this hi
  have hrb' : PEqualNP.MetaComplexity.NestedCover.ReadsBack m C' := by
    intro j hj i hi
    rw [gateAt_eq_getElem C' j hj] at hi
    have hj0 : j < C.gates.length := by simpa [C'] using hj
    simp only [C', List.getElem_map, List.mem_map] at hi
    obtain ⟨i0, hi0, rfl⟩ := hi
    have hlt := hrb_elem j hj0 i0 hi0
    by_cases him : i0 < m
    · exact Nat.lt_of_lt_of_le (hπ_lt i0 him) (Nat.le_add_right m j)
    · rw [hπ_ge i0 (by omega)]; exact hlt
  have hout' : C'.output < m + C'.size := by
    rw [hsz]
    by_cases h : C.output < m
    · exact Nat.lt_of_lt_of_le (hπ_lt C.output h) (Nat.le_add_right m C.size)
    · simp only [C']; rw [hπ_ge C.output (by omega)]; exact hout
  have hwires : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
      (∀ (j : Nat) (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < m + j) →
      ∀ t < m + gs.length,
        (wiresFrom (gs.map (fun g => ⟨g.op, g.inputs.map π⟩)) in2).getD (π t) false =
        (wiresFrom gs in1).getD t false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _ t ht
      simp only [List.length_nil, Nat.add_zero] at ht
      simpa [wiresFrom] using hπ_val t ht
    | append_singleton gs g ih =>
      intro hrb_gs t ht
      have hrb_init : ∀ (j : Nat) (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < m + j := by
        intro j hj i hi
        have := hrb_gs j (by simp; omega) i
        rw [List.getElem_append_left hj] at this
        exact this hi
      have hrb_last : ∀ i ∈ g.inputs, i < m + gs.length := by
        intro i hi
        have := hrb_gs gs.length (by simp) i
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at this
        exact this hi
      have ih' := ih hrb_init
      simp only [List.map_append, List.map_singleton, wiresFrom_snoc]
      rw [getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom, List.length_map, h1, h2]
      by_cases hteq : t = m + gs.length
      · subst hteq
        have hpt : π (m + gs.length) = m + gs.length := hπ_ge _ (Nat.le_add_right m gs.length)
        rw [ite_eq_left hpt, ite_eq_left rfl]
        congr 1
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        exact ih' i (hrb_last i hi)
      · have hlt : t < m + gs.length := by simp at ht; omega
        have hpne : π t ≠ m + gs.length := by
          by_cases htm : t < m
          · have := hπ_lt t htm; omega
          · rw [hπ_ge t (by omega)]; exact hteq
        rw [ite_eq_right hpne, ite_eq_right hteq]
        exact ih' t hlt
  refine ⟨hmono', hrb', hout', hsz, ?_⟩
  intro t ht
  exact hwires C.gates hrb_elem t ht

lemma fits_transport {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (L1 : List (α → Bool)) (L2 : List (β → Bool))
    (N1 : Finset (α → Bool)) (N2 : Finset (β → Bool))
    (hlen : L1.length = L2.length)
    (hL12 : ∀ f ∈ L1, (fun b => f (e.symm b)) ∈ L2)
    (hL21 : ∀ g ∈ L2, (fun a => g (e a)) ∈ L1)
    (hN12 : ∀ f ∈ N1, (fun b => f (e.symm b)) ∈ N2)
    (hN21 : ∀ g ∈ N2, (fun a => g (e a)) ∈ N1)
    (A : Finset α) (p : Nat) :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L1.length C ∧
      C.output < L1.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ N1, ∃ j < L1.length + C.size,
        ∀ a ∈ A, (C.wires (L1.map (fun g => g a))).getD j false = f a) ↔
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L2.length C ∧
      C.output < L2.length + C.size ∧ C.size ≤ p ∧
      ∀ g ∈ N2, ∃ j < L2.length + C.size,
        ∀ b ∈ A.image e, (C.wires (L2.map (fun h => h b))).getD j false = g b) := by
  classical
  have fwd : ∀ {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
      (e0 : γ ≃ δ) (M1 : List (γ → Bool)) (M2 : List (δ → Bool))
      (T1 : Finset (γ → Bool)) (T2 : Finset (δ → Bool)),
      M1.length = M2.length →
      (∀ f ∈ M1, (fun b => f (e0.symm b)) ∈ M2) →
      (∀ g ∈ T2, (fun a => g (e0 a)) ∈ T1) →
      ∀ (B : Finset γ),
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack M1.length C ∧
        C.output < M1.length + C.size ∧ C.size ≤ p ∧
        ∀ f ∈ T1, ∃ j < M1.length + C.size,
          ∀ a ∈ B, (C.wires (M1.map (fun g => g a))).getD j false = f a) →
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack M2.length C ∧
        C.output < M2.length + C.size ∧ C.size ≤ p ∧
        ∀ g ∈ T2, ∃ j < M2.length + C.size,
          ∀ b ∈ B.image e0, (C.wires (M2.map (fun h => h b))).getD j false = g b) := by
    intro γ δ _ _ e0 M1 M2 T1 T2 hml hM hT B ⟨C, hm, hr, ho, hs, hw⟩
    have hex : ∀ i : Nat, ∀ hi : i < M1.length, ∃ k : Nat, ∃ hk : k < M2.length, ∀ a, (M2[k]'hk) (e0 a) = (M1[i]'hi) a := by
      intro i hi
      have hmem : (fun b => (M1[i]'hi) (e0.symm b)) ∈ M2 := hM _ (List.getElem_mem hi)
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨k, hk, fun a => by rw [hkeq]; simp⟩
    let π : Nat → Nat := fun i =>
      if h : i < M1.length then Classical.choose (hex i h) else i
    have hπ_lt : ∀ i < M1.length, π i < M1.length := by
      intro i hi
      simp only [π, dite_eq_left hi]
      rw [hml]
      exact (Classical.choose_spec (hex i hi)).1
    have hπ_ge : ∀ i, M1.length ≤ i → π i = i := by
      intro i hi
      simp [π, Nat.not_lt.mpr hi]
    let C' : PEqualNP.CircuitLowerBounds.Circuit :=
      ⟨C.gates.map (fun g => ⟨g.op, g.inputs.map π⟩), π C.output⟩
    have hsz : C'.size = C.size := by simp [C', PEqualNP.CircuitLowerBounds.Circuit.size]
    have hrun : ∀ a : γ,
        PEqualNP.MetaComplexity.Monotone2 C' ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack M1.length C' ∧
        C'.output < M1.length + C'.size ∧
        C'.size = C.size ∧
        ∀ t < M1.length + C.size,
          (C'.wires (M2.map (fun h => h (e0 a)))).getD (π t) false =
          (C.wires (M1.map (fun g => g a))).getD t false := by
      intro a
      refine rewire_circuit (M1.map (fun g => g a)) (M2.map (fun h => h (e0 a)))
        (by simp) (by simp [hml]) π hπ_lt hπ_ge ?_ C hm hr ho
      intro i hi
      have hspec := Classical.choose_spec (hex i hi)
      have hpi : π i = Classical.choose (hex i hi) := by simp [π, dite_eq_left hi]
      rw [List.getD_eq_getElem _ _ (by simp; rw [hpi]; exact hspec.1),
        List.getD_eq_getElem _ _ (by simp; exact hi)]
      simp only [List.getElem_map, hpi]
      exact hspec.2 a
    have hrb_elem : ∀ (j : Nat) (hj : j < C.gates.length), ∀ i ∈ C.gates[j].inputs, i < M1.length + j := by
      intro j hj i hi
      have := hr j hj i
      rw [gateAt_eq_getElem C j hj] at this
      exact this hi
    refine ⟨C', ?_, ?_, ?_, by omega, ?_⟩
    · intro g hg
      simp only [C', List.mem_map] at hg
      obtain ⟨g0, hg0, rfl⟩ := hg
      obtain ⟨hop, hlen⟩ := hm g0 hg0
      exact ⟨hop, by simpa using hlen⟩
    · rw [← hml]
      intro j hj i hi
      rw [gateAt_eq_getElem C' j hj] at hi
      have hj0 : j < C.gates.length := by simpa [C'] using hj
      simp only [C', List.getElem_map, List.mem_map] at hi
      obtain ⟨i0, hi0, rfl⟩ := hi
      have hlt := hrb_elem j hj0 i0 hi0
      by_cases him : i0 < M1.length
      · exact Nat.lt_of_lt_of_le (hπ_lt i0 him) (Nat.le_add_right M1.length j)
      · rw [hπ_ge i0 (by omega)]; exact hlt
    · rw [← hml, hsz]
      by_cases h : C.output < M1.length
      · exact Nat.lt_of_lt_of_le (hπ_lt C.output h) (Nat.le_add_right M1.length C.size)
      · simp only [C']; rw [hπ_ge C.output (by omega)]; exact ho
    · intro g hg
      obtain ⟨j, hj, hjv⟩ := hw (fun a => g (e0 a)) (hT g hg)
      refine ⟨π j, ?_, ?_⟩
      · rw [← hml, hsz]
        by_cases hjm : j < M1.length
        · exact Nat.lt_of_lt_of_le (hπ_lt j hjm) (Nat.le_add_right M1.length C.size)
        · rw [hπ_ge j (by omega)]; exact hj
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact ((hrun a).2.2.2.2 j hj).trans (hjv a ha)
  constructor
  · exact fwd e L1 L2 N1 N2 hlen hL12 hN21 A
  · intro h
    have hback := fwd e.symm L2 L1 N2 N1 hlen.symm
      (fun g hg => by simpa using hL21 g hg)
      (fun f hf => by simpa using hN12 f hf)
      (A.image e) h
    have himg : (A.image e).image e.symm = A := by
      ext a; simp
    simpa [himg] using hback

lemma eq_graph_edges (n : Nat) :
    let E : Finset (Fin (2 * n) × Fin (2 * n)) :=
      Finset.univ.image (fun i : Fin n => (eV n (i, false), eV n (i, true)))
    let color : Fin (2 * n) → Fin n := fun k => ⟨k.val / 2, by omega⟩
    Function.Surjective color ∧
    (∀ e ∈ E, e.1 < e.2) ∧
    (∀ V : Finset (Fin (2 * n)), (∀ e ∈ E, e.1 ∈ V ↔ e.2 ∈ V) ↔
      ∀ i k, color i = color k → (i ∈ V ↔ k ∈ V)) := by
  intro E color
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨eV n (i, false), ?_⟩
    ext; simp [color, eV]
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    simp [Fin.lt_def, eV]
  · intro V
    constructor
    · intro h a b hab
      have hcol : a.val / 2 = b.val / 2 := congrArg Fin.val hab
      have he : (eV n (color a, false), eV n (color a, true)) ∈ E :=
        Finset.mem_image_of_mem _ (mem_univ (color a))
      have hev := h _ he
      have ha : a = eV n (color a, false) ∨ a = eV n (color a, true) := by
        rcases Nat.mod_two_eq_zero_or_one a.val with h0 | h1
        · left; ext; simp [eV, color]; omega
        · right; ext; simp [eV, color]; omega
      have hb : b = eV n (color a, false) ∨ b = eV n (color a, true) := by
        rcases Nat.mod_two_eq_zero_or_one b.val with h0 | h1
        · left; ext; simp [eV, color]; omega
        · right; ext; simp [eV, color]; omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]
      · rw [ha, hb]; exact hev
      · rw [ha, hb]; exact hev.symm
      · rw [ha, hb]
    · intro h e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      apply h
      ext; simp [color, eV]; omega

def z0 (n : Nat) : Finset (Fin n × Bool) := ∅
def edg {n : Nat} (i : Fin n) : Finset (Fin n × Bool) := {(i, false), (i, true)}
def row {n : Nat} (S : Finset (Fin n)) : Finset (Fin n × Bool) :=
  Finset.univ.image (fun i : Fin n => (i, decide (i ∈ S)))
def mix0 (n : Nat) : Finset (Fin n × Bool) := row (∅ : Finset (Fin n))
def mix1 (n : Nat) : Finset (Fin n × Bool) := row (Finset.univ : Finset (Fin n))

lemma mem_row {n : Nat} (S : Finset (Fin n)) (i : Fin n) (b : Bool) :
    (i, b) ∈ row S ↔ b = decide (i ∈ S) := by
  simp only [row, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨j, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨i, rfl, rfl⟩

lemma mem_edg {n : Nat} (i j : Fin n) (b : Bool) :
    (j, b) ∈ edg i ↔ j = i := by
  cases b <;> simp [edg]

lemma dir_z0 {n : Nat} (i : Fin n) (s : Bool)
    [Decidable ((i, s) ∈ z0 n)] [Decidable ((i, !s) ∈ z0 n)] :
    (decide ((i, s) ∈ z0 n) && !decide ((i, !s) ∈ z0 n)) = false := by
  have h1 : (i, s) ∉ z0 n := by simp [z0]
  simp [h1]

lemma dir_edg {n : Nat} (k i : Fin n) (s : Bool)
    [Decidable ((i, s) ∈ edg k)] [Decidable ((i, !s) ∈ edg k)] :
    (decide ((i, s) ∈ edg k) && !decide ((i, !s) ∈ edg k)) = false := by
  by_cases hik : i = k
  · have h1 : (i, s) ∈ edg k := (mem_edg k i s).mpr hik
    have h2 : (i, !s) ∈ edg k := (mem_edg k i (!s)).mpr hik
    simp [h1, h2]
  · have h1 : (i, s) ∉ edg k := fun h => hik ((mem_edg k i s).mp h)
    simp [h1]

lemma dir_row {n : Nat} (S : Finset (Fin n)) (i : Fin n) (s : Bool)
    [Decidable ((i, s) ∈ row S)] [Decidable ((i, !s) ∈ row S)] [Decidable (i ∈ S)] :
    (decide ((i, s) ∈ row S) && !decide ((i, !s) ∈ row S)) =
      if s then decide (i ∈ S) else !decide (i ∈ S) := by
  cases s <;> by_cases hi : i ∈ S
  · have h1 : (i, false) ∉ row S := by rw [mem_row]; simp [hi]
    simp [h1, hi]
  · have h1 : (i, false) ∈ row S := by rw [mem_row]; simp [hi]
    have h2 : (i, true) ∉ row S := by rw [mem_row]; simp [hi]
    simp [h1, h2, hi]
  · have h1 : (i, true) ∈ row S := by rw [mem_row]; simp [hi]
    have h2 : (i, false) ∉ row S := by rw [mem_row]; simp [hi]
    simp [h1, h2, hi]
  · have h1 : (i, true) ∉ row S := by rw [mem_row]; simp [hi]
    simp [h1, hi]

lemma dir_row_ne_iff {n : Nat} (S : Finset (Fin n)) (i j : Fin n) (s : Bool)
    [Decidable ((i, s) ∈ row S)] [Decidable ((i, !s) ∈ row S)]
    [Decidable ((j, s) ∈ row S)] [Decidable ((j, !s) ∈ row S)] :
    ((decide ((i, s) ∈ row S) && !decide ((i, !s) ∈ row S)) ≠
      (decide ((j, s) ∈ row S) && !decide ((j, !s) ∈ row S))) ↔
    (i ∈ S ↔ j ∉ S) := by
  classical
  rw [dir_row, dir_row]
  cases s <;> by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

lemma sum_filter_ite_eq {α : Type} [DecidableEq α] [Fintype α]
    (P : α → Prop) [DecidablePred P] (a : α) (c : Nat) :
    (Finset.univ.filter P).sum (fun x => if x = a then c else 0) = if P a then c else 0 := by
  by_cases h : P a
  · rw [ite_eq_left h, Finset.sum_ite_eq']; simp [h]
  · rw [ite_eq_right h, Finset.sum_ite_eq']; simp [h]

abbrev E2 (n : Nat) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.image (fun i : Fin n => (eV n (i, false), eV n (i, true)))

abbrev F2 (n : Nat) := (Fin (2 * n) → Bool) → Bool

def val2 {n : Nat} (f : F2 n) (u : Finset (Fin (2 * n))) : Bool :=
  f (fun k => decide (k ∈ u))

noncomputable abbrev raw2 (n : Nat) : Finset (F2 n) :=
  {fun _ => false, fun _ => true} ∪
    Finset.univ.image (fun i x => x i) ∪
    (E2 n).image (fun e x => x e.1 == x e.2) ∪
    (E2 n).image (fun e x => xor (x e.1) (x e.2))

noncomputable abbrev target2 (n : Nat) : Finset (F2 n) :=
  Finset.univ.image (fun i x => !(x i)) ∪
    (E2 n).image (fun e x => !(x e.1) && !(x e.2)) ∪
    (E2 n).image (fun e x => x e.1 && !(x e.2)) ∪
    (E2 n).image (fun e x => !(x e.1) && x e.2)

lemma val_z0 {n : Nat} (v : Fin n × Bool) : v ∈ z0 n ↔ False := by
  simp [z0]

lemma val_edg {n : Nat} (k : Fin n) (v : Fin n × Bool) : v ∈ edg k ↔ v.1 = k := by
  cases v with | mk i b => exact mem_edg k i b

lemma val_mix0 {n : Nat} (v : Fin n × Bool) : v ∈ mix0 n ↔ v.2 = false := by
  cases v with | mk i b => simp [mix0, mem_row]

lemma val_mix1 {n : Nat} (v : Fin n × Bool) : v ∈ mix1 n ↔ v.2 = true := by
  cases v with | mk i b => simp [mix1, mem_row]

lemma guard_tr (n : Nat) : ∀ f ∈ target2 n, ∀ g ∈ raw2 n,
    ∃ x0 : Finset (Fin n × Bool),
      (x0 = z0 n ∨ (∃ k, x0 = edg k) ∨ x0 = mix0 n ∨ x0 = mix1 n) ∧
      val2 f (eX n x0) ≠ val2 g (eX n x0) := by
  classical
  intro f hf g hg
  simp only [target2, raw2, E2, mem_union, mem_image, mem_insert, mem_singleton, mem_univ, true_and] at hf hg
  rcases hf with ((⟨k, rfl⟩ | ⟨e1, ⟨i, rfl⟩, rfl⟩) | ⟨e1, ⟨i, rfl⟩, rfl⟩) | ⟨e1, ⟨i, rfl⟩, rfl⟩
  · let v := (eV n).symm k
    have hk : k = eV n v := ((eV n).apply_symm_apply k).symm
    rw [hk]
    rcases hg with (((rfl | rfl) | ⟨k2, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩
    · exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · exact ⟨edg v.1, Or.inr (Or.inl ⟨v.1, rfl⟩), by simp [val2, val_edg]⟩
    · let v2 := (eV n).symm k2
      have hk2 : k2 = eV n v2 := ((eV n).apply_symm_apply k2).symm
      rw [hk2]
      exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · exact ⟨edg v.1, Or.inr (Or.inl ⟨v.1, rfl⟩), by simp [val2, val_edg]⟩
    · exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
  · rcases hg with (((rfl | rfl) | ⟨k2, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩
    · exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · exact ⟨edg i, Or.inr (Or.inl ⟨i, rfl⟩), by simp [val2, val_edg]⟩
    · let v2 := (eV n).symm k2
      have hk2 : k2 = eV n v2 := ((eV n).apply_symm_apply k2).symm
      rw [hk2]
      exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · exact ⟨edg i, Or.inr (Or.inl ⟨i, rfl⟩), by simp [val2, val_edg]⟩
    · exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
  · rcases hg with (((rfl | rfl) | ⟨k2, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩
    · exact ⟨mix0 n, Or.inr (Or.inr (Or.inl rfl)), by simp [val2, val_mix0]⟩
    · exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · let v2 := (eV n).symm k2
      have hk2 : k2 = eV n v2 := ((eV n).apply_symm_apply k2).symm
      rw [hk2]
      exact ⟨edg v2.1, Or.inr (Or.inl ⟨v2.1, rfl⟩), by simp [val2, val_edg]⟩
    · exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · exact ⟨mix1 n, Or.inr (Or.inr (Or.inr rfl)), by simp [val2, val_mix1]⟩
  · rcases hg with (((rfl | rfl) | ⟨k2, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩
    · exact ⟨mix1 n, Or.inr (Or.inr (Or.inr rfl)), by simp [val2, val_mix1]⟩
    · exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · let v2 := (eV n).symm k2
      have hk2 : k2 = eV n v2 := ((eV n).apply_symm_apply k2).symm
      rw [hk2]
      exact ⟨edg v2.1, Or.inr (Or.inl ⟨v2.1, rfl⟩), by simp [val2, val_edg]⟩
    · exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · exact ⟨mix0 n, Or.inr (Or.inr (Or.inl rfl)), by simp [val2, val_mix0]⟩

lemma guard_tt (n : Nat) : ∀ f ∈ target2 n, ∀ g ∈ target2 n, f ≠ g →
    (∃ x0 : Finset (Fin n × Bool),
      (x0 = z0 n ∨ (∃ k, x0 = edg k) ∨ x0 = mix0 n ∨ x0 = mix1 n) ∧
      val2 f (eX n x0) ≠ val2 g (eX n x0)) ∨
    (∃ (i j : Fin n) (s : Bool), i ≠ j ∧
      (∀ x : Finset (Fin n × Bool), val2 f (eX n x) = (decide ((i, s) ∈ x) && !decide ((i, !s) ∈ x))) ∧
      (∀ x : Finset (Fin n × Bool), val2 g (eX n x) = (decide ((j, s) ∈ x) && !decide ((j, !s) ∈ x)))) := by
  classical
  intro f hf g hg hfg
  simp only [target2, E2, mem_union, mem_image, mem_univ, true_and] at hf hg
  rcases hf with ((⟨k1, rfl⟩ | ⟨e1, ⟨i, rfl⟩, rfl⟩) | ⟨e1, ⟨i, rfl⟩, rfl⟩) | ⟨e1, ⟨i, rfl⟩, rfl⟩
  · let v1 := (eV n).symm k1
    have hk1 : k1 = eV n v1 := ((eV n).apply_symm_apply k1).symm
    rw [hk1] at hfg ⊢
    rcases hg with ((⟨k2, rfl⟩ | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩
    · let v2 := (eV n).symm k2
      have hk2 : k2 = eV n v2 := ((eV n).apply_symm_apply k2).symm
      rw [hk2] at hfg ⊢
      have hv12 : v1 ≠ v2 := fun h => hfg (by rw [h])
      left
      by_cases h1 : v1.1 = v2.1
      · have hb : v1.2 ≠ v2.2 := fun h => hv12 (Prod.ext h1 h)
        exact ⟨mix0 n, Or.inr (Or.inr (Or.inl rfl)), by
          simp only [val2, mem_eX, val_mix0]; cases hv1b : v1.2 <;> cases hv2b : v2.2 <;> simp_all⟩
      · exact ⟨edg v1.1, Or.inr (Or.inl ⟨v1.1, rfl⟩), by
          simp [val2, val_edg, Ne.symm h1]⟩
    · left
      cases hv1b : v1.2
      · exact ⟨mix1 n, Or.inr (Or.inr (Or.inr rfl)), by simp [val2, val_mix1, hv1b]⟩
      · exact ⟨mix0 n, Or.inr (Or.inr (Or.inl rfl)), by simp [val2, val_mix0, hv1b]⟩
    · left; exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · left; exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
  · rcases hg with ((⟨k2, rfl⟩ | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩
    · let v2 := (eV n).symm k2
      have hk2 : k2 = eV n v2 := ((eV n).apply_symm_apply k2).symm
      rw [hk2]
      left
      cases hv2b : v2.2
      · exact ⟨mix1 n, Or.inr (Or.inr (Or.inr rfl)), by simp [val2, val_mix1, hv2b]⟩
      · exact ⟨mix0 n, Or.inr (Or.inr (Or.inl rfl)), by simp [val2, val_mix0, hv2b]⟩
    · have hij : i ≠ j := fun h => hfg (by rw [h])
      left; exact ⟨edg i, Or.inr (Or.inl ⟨i, rfl⟩), by simp [val2, val_edg, hij.symm]⟩
    · left; exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · left; exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
  · rcases hg with ((⟨k2, rfl⟩ | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩
    · left; exact ⟨z0 n, Or.inl rfl, by simp [val2, z0, eX]⟩
    · left; exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · have hij : i ≠ j := fun h => hfg (by rw [h])
      right
      refine ⟨i, j, false, hij, fun x => by simp [val2, dec_mem_eX], fun x => by simp [val2, dec_mem_eX]⟩
    · left; exact ⟨mix0 n, Or.inr (Or.inr (Or.inl rfl)), by simp [val2, val_mix0]⟩
  · rcases hg with ((⟨k2, rfl⟩ | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩) | ⟨e2, ⟨j, rfl⟩, rfl⟩
    · left; exact ⟨z0 n, Or.inl rfl, by simp [val2, z0, eX]⟩
    · left; exact ⟨z0 n, Or.inl rfl, by simp [val2, val_z0]⟩
    · left; exact ⟨mix0 n, Or.inr (Or.inr (Or.inl rfl)), by simp [val2, val_mix0]⟩
    · have hij : i ≠ j := fun h => hfg (by rw [h])
      right
      refine ⟨i, j, true, hij, fun x => by simp [val2, Bool.and_comm], fun x => by simp [val2, Bool.and_comm]⟩

noncomputable def MainClean (n L : Nat) (q : Fin n → Fin n → Nat) (side : Fin n → Bool) : Prop :=
  let I := Fin n
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j, false) x == bit (j, true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j, false) x && neg (j, true) x) ∪
    Finset.univ.image (fun j x => bit (j, false) x && neg (j, true) x) ∪
    Finset.univ.image (fun j x => neg (j, false) x && bit (j, true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  let share := fun (i j : I) =>
    if 0 < q i j then (1 + (side i).toNat + (side j).toNat + q i j) / 2 else 0
  (∀ i, (∑ j : I, share i j) ≤ L + (side i).toNat) →
  let D := 2 * L - 1
  let dir := fun (i : I) (s : Bool) (x : X) => bit (i, s) x && !(bit (i, !s) x)
  let gap := fun (e : X → Nat) (i j : I) (s : Bool) =>
    ((Finset.univ : Finset X).filter (fun x => dir i s x ≠ dir j s x)).sum e
  ∃ w : X → Nat,
    (∑ x, w x) ≤ (n + 3) * D + n * (L + 1) ∧
    ((Finset.univ : Finset X).filter (fun x => 0 < w x)).card ≤ 2 * n + 3 + Nat.choose n 2 ∧
    ∀ e : X → Nat, (valid D (fun x => w x + e x) ↔ ∀ i j s, q i j ≤ gap e i j s)

noncomputable def MainProp (n L : Nat) (q : Fin n → Fin n → Nat) (side : Fin n → Bool) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Fin n
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j, false) x == bit (j, true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j, false) x && neg (j, true) x) ∪
    Finset.univ.image (fun j x => bit (j, false) x && neg (j, true) x) ∪
    Finset.univ.image (fun j x => neg (j, false) x && bit (j, true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  let share := fun (i j : I) =>
    if 0 < q i j then (1 + (side i).toNat + (side j).toNat + q i j) / 2 else 0
  (∀ i, (∑ j : I, share i j) ≤ L + (side i).toNat) →
  let D := 2 * L - 1
  let dir := fun (i : I) (s : Bool) (x : X) => bit (i, s) x && !(bit (i, !s) x)
  let gap := fun (e : X → Nat) (i j : I) (s : Bool) =>
    ((Finset.univ : Finset X).filter (fun x => dir i s x ≠ dir j s x)).sum e
  ∃ w : X → Nat,
    (∑ x, w x) ≤ (n + 3) * D + n * (L + 1) ∧
    ((Finset.univ : Finset X).filter (fun x => 0 < w x)).card ≤ 2 * n + 3 + Nat.choose n 2 ∧
    ∀ e : X → Nat, (valid D (fun x => w x + e x) ↔ ∀ i j s, q i j ≤ gap e i j s)

lemma mainClean_eq_mainProp (n L : Nat) (q : Fin n → Fin n → Nat) (side : Fin n → Bool) :
    MainClean n L q side = MainProp n L q side := by
  unfold MainClean MainProp
  dsimp only
  congr!

set_option maxHeartbeats 800000 in
theorem main_clean (n L : Nat) (q : Fin n → Fin n → Nat) (side : Fin n → Bool)
    (hn : 0 < n) (hL : 0 < L)
    (hqdiag : ∀ i, q i i = 0) (hqsym : ∀ i j, q i j = q j i)
    (hqpar : ∀ i j, 0 < q i j → (q i j + (side i).toNat + (side j).toNat) % 2 = 1) :
    MainClean n L q side := by
  unfold MainClean
  dsimp only
  intro hshare0
  let I := Fin n
  let V := I × Bool
  let X := Finset V
  let bit : V → X → Bool := fun v x => decide (v ∈ x)
  let neg : V → X → Bool := fun v x => !(bit v x)
  let same : I → X → Bool := fun j x => bit (j, false) x == bit (j, true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need : Finset (X → Bool) := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j, false) x && neg (j, true) x) ∪
    Finset.univ.image (fun j x => bit (j, false) x && neg (j, true) x) ∪
    Finset.univ.image (fun j x => neg (j, false) x && bit (j, true) x)
  let share : I → I → Nat := fun i j =>
    if 0 < q i j then (1 + (side i).toNat + (side j).toNat + q i j) / 2 else 0
  have hshare : ∀ i : I, (∑ j : I, share i j) ≤ L + (side i).toNat := hshare0
  let D : Nat := 2 * L - 1
  let dir : I → Bool → X → Bool := fun i s x => bit (i, s) x && !(bit (i, !s) x)
  let pad : I → Nat := fun i => L + (side i).toNat - ∑ j : I, share i j
  let pairs : Finset (I × I) := Finset.univ.filter (fun p : I × I => p.1 < p.2)
  let w : X → Nat := fun x =>
    (if x = z0 n then D else 0) +
    (∑ i : I, if x = edg i then D else 0) +
    (if x = mix0 n then D else 0) +
    (if x = mix1 n then D else 0) +
    (∑ i : I, if x = row {i} then pad i else 0) +
    (∑ p ∈ pairs, if x = row ({p.1, p.2} : Finset I) then share p.1 p.2 else 0)
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hshare_sym : ∀ i j, share i j = share j i := by
    intro i j
    dsimp only [share]
    rw [hqsym i j]
    split_ifs with h
    · congr 1; omega
    · rfl
  have hshare_diag : ∀ i, share i i = 0 := by
    intro i; simp [share, hqdiag i]
  have h2share : ∀ i j, 0 < q i j → 2 * share i j = 1 + (side i).toNat + (side j).toNat + q i j := by
    intro i j hpos
    dsimp only [share]
    rw [ite_eq_left hpos]
    have hp := hqpar i j hpos
    omega
  have hsum_w : (∑ x : X, w x) ≤ (n + 3) * D + n * (L + 1) := by
    have hsplit : (∑ x : X, w x) =
        D + (n * D) + D + D + (∑ i : I, pad i) + (∑ p ∈ pairs, share p.1 p.2) := by
      simp only [w, sum_add_distrib]
      have h1 : (∑ x : X, if x = z0 n then D else 0) = D := by simp
      have h2 : (∑ x : X, ∑ i : I, if x = edg i then D else 0) = n * D := by
        rw [sum_comm]; simp [I]
      have h3 : (∑ x : X, if x = mix0 n then D else 0) = D := by simp
      have h4 : (∑ x : X, if x = mix1 n then D else 0) = D := by simp
      have h5 : (∑ x : X, ∑ i : I, if x = row {i} then pad i else 0) = ∑ i : I, pad i := by
        rw [sum_comm]; simp
      have h6 : (∑ x : X, ∑ p ∈ pairs, if x = row ({p.1, p.2} : Finset I) then share p.1 p.2 else 0) =
          ∑ p ∈ pairs, share p.1 p.2 := by
        rw [sum_comm]; simp
      rw [h1, h2, h3, h4, h5, h6]
    have hpairs_le : (∑ p ∈ pairs, share p.1 p.2) ≤ ∑ i : I, ∑ j : I, share i j := by
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hpad_sum : (∑ i : I, pad i) + (∑ i : I, ∑ j : I, share i j) ≤ n * (L + 1) := by
      rw [← sum_add_distrib]
      calc ∑ i : I, (pad i + ∑ j : I, share i j)
          = ∑ i : I, (L + (side i).toNat) := by
            apply sum_congr rfl; intro i _
            have hsi := hshare i
            dsimp only [pad]; omega
        _ ≤ ∑ _i : I, (L + 1) := by
            apply sum_le_sum; intro i _
            cases side i <;> simp
        _ = n * (L + 1) := by simp [I]
    rw [hsplit]
    have : D + n * D + D + D = (n + 3) * D := by ring
    omega
  have hsupp_w : ((Finset.univ : Finset X).filter (fun x => 0 < w x)).card ≤ 2 * n + 3 + Nat.choose n 2 := by
    let S : Finset X := {z0 n, mix0 n, mix1 n} ∪ Finset.univ.image edg ∪
      Finset.univ.image (fun i : I => row {i}) ∪
      pairs.image (fun p => row ({p.1, p.2} : Finset I))
    have hsub : (Finset.univ.filter (fun x => 0 < w x)) ⊆ S := by
      intro x hx
      have hpos : 0 < w x := (mem_filter.mp hx).2
      by_contra hnot
      have hne0 : x ≠ z0 n := fun h => hnot (by simp [S, h])
      have hnem0 : x ≠ mix0 n := fun h => hnot (by simp [S, h])
      have hnem1 : x ≠ mix1 n := fun h => hnot (by simp [S, h])
      have hnee : ∀ i, x ≠ edg i := fun i h => hnot (by
        apply mem_union_left; apply mem_union_left; apply mem_union_right
        exact mem_image.mpr ⟨i, mem_univ i, h.symm⟩)
      have hner1 : ∀ i, x ≠ row {i} := fun i h => hnot (by
        apply mem_union_left; apply mem_union_right
        exact mem_image.mpr ⟨i, mem_univ i, h.symm⟩)
      have hner2 : ∀ p ∈ pairs, x ≠ row ({p.1, p.2} : Finset I) := fun p hp h => hnot (by
        apply mem_union_right
        exact mem_image.mpr ⟨p, hp, h.symm⟩)
      have hwx0 : w x = 0 := by
        simp only [w, hne0, hnem0, hnem1, ite_false]
        have s1 : (∑ i : I, if x = edg i then D else 0) = 0 :=
          sum_eq_zero (fun i _ => ite_eq_right (hnee i))
        have s2 : (∑ i : I, if x = row {i} then pad i else 0) = 0 :=
          sum_eq_zero (fun i _ => ite_eq_right (hner1 i))
        have s3 : (∑ p ∈ pairs, if x = row ({p.1, p.2} : Finset I) then share p.1 p.2 else 0) = 0 :=
          sum_eq_zero (fun p hp => ite_eq_right (hner2 p hp))
        rw [s1, s2, s3]
      omega
    have hpairs_card : pairs.card = Nat.choose n 2 := by
      let f : I × I → Finset I := fun p => {p.1, p.2}
      have hbij : pairs.image f = (Finset.univ : Finset I).powersetCard 2 := by
        ext s
        simp only [mem_image, pairs, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
        constructor
        · rintro ⟨⟨a, b⟩, hab, rfl⟩
          exact card_pair (ne_of_lt hab)
        · intro hc
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), hlt, rfl⟩
          · exact ⟨(b, a), hgt, by ext u; simp [f, or_comm]⟩
      have hinj : Set.InjOn f (pairs : Set (I × I)) := by
        rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        simp only [mem_coe, pairs, mem_filter, mem_univ, true_and] at h1 h2
        dsimp only [f] at heq
        have h1mem : a1 ∈ ({a2, b2} : Finset I) := by rw [← heq]; simp
        have h2mem : b1 ∈ ({a2, b2} : Finset I) := by rw [← heq]; simp
        have h3mem : a2 ∈ ({a1, b1} : Finset I) := by rw [heq]; simp
        have h4mem : b2 ∈ ({a1, b1} : Finset I) := by rw [heq]; simp
        simp only [mem_insert, mem_singleton] at h1mem h2mem h3mem h4mem
        have ha : a1.val < b1.val := h1
        have hb : a2.val < b2.val := h2
        have h1v : a1.val = a2.val ∨ a1.val = b2.val := h1mem.imp (congrArg Fin.val) (congrArg Fin.val)
        have h2v : b1.val = a2.val ∨ b1.val = b2.val := h2mem.imp (congrArg Fin.val) (congrArg Fin.val)
        have h3v : a2.val = a1.val ∨ a2.val = b1.val := h3mem.imp (congrArg Fin.val) (congrArg Fin.val)
        have h4v : b2.val = a1.val ∨ b2.val = b1.val := h4mem.imp (congrArg Fin.val) (congrArg Fin.val)
        apply Prod.ext
        · dsimp only; apply Fin.ext; omega
        · dsimp only; apply Fin.ext; omega
      rw [← card_image_of_injOn hinj, hbij, card_powersetCard, card_univ, Fintype.card_fin]
    have hcard_S : S.card ≤ 2 * n + 3 + Nat.choose n 2 := by
      have c1 := card_union_le ({z0 n, mix0 n, mix1 n} ∪ Finset.univ.image edg ∪ Finset.univ.image (fun i : I => row {i}))
        (pairs.image (fun p => row ({p.1, p.2} : Finset I)))
      have c2 := card_union_le ({z0 n, mix0 n, mix1 n} ∪ Finset.univ.image edg)
        (Finset.univ.image (fun i : I => row {i}))
      have c3 := card_union_le ({z0 n, mix0 n, mix1 n} : Finset X) (Finset.univ.image edg)
      have c0 : ({z0 n, mix0 n, mix1 n} : Finset X).card ≤ 3 := by
        calc ({z0 n, mix0 n, mix1 n} : Finset X).card
            ≤ ({mix0 n, mix1 n} : Finset X).card + 1 := card_insert_le _ _
          _ ≤ ({mix1 n} : Finset X).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
          _ = 3 := by simp
      have ce : ((Finset.univ : Finset I).image edg).card ≤ n := by
        calc ((Finset.univ : Finset I).image edg).card ≤ (Finset.univ : Finset I).card := card_image_le
          _ = n := by simp [I]
      have cr1 : (Finset.univ.image (fun i : I => row {i})).card ≤ n := by
        calc (Finset.univ.image (fun i : I => row {i})).card ≤ (Finset.univ : Finset I).card := card_image_le
          _ = n := by simp [I]
      have cr2 : (pairs.image (fun p => row ({p.1, p.2} : Finset I))).card ≤ Nat.choose n 2 := by
        calc (pairs.image (fun p => row ({p.1, p.2} : Finset I))).card ≤ pairs.card := card_image_le
          _ = Nat.choose n 2 := hpairs_card
      dsimp only [S]
      omega
    exact (card_le_card hsub).trans hcard_S
  have hgap_w_like : ∀ (i j : I) (s : Bool), i ≠ j →
      ((Finset.univ : Finset X).filter (fun x => dir i s x ≠ dir j s x)).sum w =
        2 * L + (side i).toNat + (side j).toNat - 2 * share i j := by
    intro i j s hij
    let P : X → Prop := fun x => dir i s x ≠ dir j s x
    have hPz0 : ¬ P (z0 n) := by
      dsimp only [P, dir, bit]; rw [dir_z0, dir_z0]; exact not_not.mpr rfl
    have hPedg : ∀ k, ¬ P (edg k) := by
      intro k; dsimp only [P, dir, bit]; rw [dir_edg, dir_edg]; exact not_not.mpr rfl
    have hPmix0 : ¬ P (mix0 n) := by
      dsimp only [P, mix0, dir, bit]; rw [dir_row_ne_iff]; simp
    have hPmix1 : ¬ P (mix1 n) := by
      dsimp only [P, mix1, dir, bit]; rw [dir_row_ne_iff]; simp
    have hProw : ∀ S : Finset I, P (row S) ↔ (i ∈ S ↔ j ∉ S) := fun S => by
      dsimp only [P, dir, bit]; exact dir_row_ne_iff S i j s
    have hsum : (Finset.univ.filter P).sum w =
        (∑ k : I, if P (row {k}) then pad k else 0) +
        (∑ p ∈ pairs, if P (row ({p.1, p.2} : Finset I)) then share p.1 p.2 else 0) := by
      simp only [w, sum_add_distrib]
      rw [sum_filter_ite_eq P (z0 n) D, ite_eq_right hPz0]
      rw [sum_filter_ite_eq P (mix0 n) D, ite_eq_right hPmix0]
      rw [sum_filter_ite_eq P (mix1 n) D, ite_eq_right hPmix1]
      have se : (∑ x ∈ Finset.univ.filter P, ∑ k : I, if x = edg k then D else 0) = 0 := by
        rw [sum_comm]
        apply sum_eq_zero; intro k _
        rw [sum_filter_ite_eq P (edg k) D, ite_eq_right (hPedg k)]
      have sr1 : (∑ x ∈ Finset.univ.filter P, ∑ k : I, if x = row {k} then pad k else 0) =
          ∑ k : I, if P (row {k}) then pad k else 0 := by
        rw [sum_comm]; apply sum_congr rfl; intro k _; exact sum_filter_ite_eq P (row {k}) (pad k)
      have sr2 : (∑ x ∈ Finset.univ.filter P, ∑ p ∈ pairs, if x = row ({p.1, p.2} : Finset I) then share p.1 p.2 else 0) =
          ∑ p ∈ pairs, if P (row ({p.1, p.2} : Finset I)) then share p.1 p.2 else 0 := by
        rw [sum_comm]; apply sum_congr rfl; intro p _; exact sum_filter_ite_eq P (row ({p.1, p.2} : Finset I)) (share p.1 p.2)
      rw [se, sr1, sr2]; omega
    have hsing : (∑ k : I, if P (row {k}) then pad k else 0) = pad i + pad j := by
      have hiff : ∀ k : I, P (row {k}) ↔ k = i ∨ k = j := by
        intro k
        rw [hProw]
        simp only [mem_singleton]
        constructor
        · intro h
          by_cases hki : k = i
          · exact Or.inl hki
          · right
            by_contra hkj
            exact hki (h.mpr (fun he => hkj he.symm)).symm
        · rintro (rfl | rfl)
          · constructor
            · intro _ he; exact hij he.symm
            · intro _; rfl
          · constructor
            · intro he; exact absurd he hij
            · intro hne; exact absurd rfl hne
      calc (∑ k : I, if P (row {k}) then pad k else 0)
          = ∑ k : I, if k ∈ ({i, j} : Finset I) then pad k else 0 := by
            apply sum_congr rfl; intro k _
            by_cases h : k = i ∨ k = j
            · rw [ite_eq_left ((hiff k).mpr h), ite_eq_left (by simpa using h)]
            · rw [ite_eq_right (fun hp => h ((hiff k).mp hp)), ite_eq_right (by simpa using h)]
        _ = ({i, j} : Finset I).sum pad := by rw [← sum_filter]; congr 1; ext k; simp
        _ = pad i + pad j := sum_pair hij
    have hpairs_sum : (∑ p ∈ pairs, if P (row ({p.1, p.2} : Finset I)) then share p.1 p.2 else 0) =
        (∑ k ∈ (Finset.univ.erase i).erase j, share i k) +
        (∑ k ∈ (Finset.univ.erase i).erase j, share j k) := by
      let U := (Finset.univ.erase i).erase j
      let pi : I → I × I := fun k => if i < k then (i, k) else (k, i)
      let pj : I → I × I := fun k => if j < k then (j, k) else (k, j)
      have hsub_i : U.image pi ⊆ pairs.filter (fun p => P (row ({p.1, p.2} : Finset I))) := by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
        have hkj : k ≠ j := (mem_erase.mp hk).1
        have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
        simp only [mem_filter, pairs, mem_univ, true_and, hProw, mem_insert, mem_singleton]
        by_cases hlt : i < k
        · simp [pi, hlt, Ne.symm hij, Ne.symm hkj]
        · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hlt) hki
          simp [pi, hlt, hgt, Ne.symm hij, Ne.symm hkj]
      have hsub_j : U.image pj ⊆ pairs.filter (fun p => P (row ({p.1, p.2} : Finset I))) := by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
        have hkj : k ≠ j := (mem_erase.mp hk).1
        have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
        simp only [mem_filter, pairs, mem_univ, true_and, hProw, mem_insert, mem_singleton]
        by_cases hlt : j < k
        · simp [pj, hlt, hij, Ne.symm hki]
        · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hlt) hkj
          simp [pj, hlt, hgt, hij, Ne.symm hki]
      have hdisj : Disjoint (U.image pi) (U.image pj) := by
        rw [disjoint_left]
        intro p h1 h2
        obtain ⟨k1, hk1, rfl⟩ := mem_image.mp h1
        obtain ⟨k2, hk2, heq⟩ := mem_image.mp h2
        have hk1j : k1 ≠ j := (mem_erase.mp hk1).1
        have hk1i : k1 ≠ i := (mem_erase.mp (mem_erase.mp hk1).2).1
        have hk2j : k2 ≠ j := (mem_erase.mp hk2).1
        have hk2i : k2 ≠ i := (mem_erase.mp (mem_erase.mp hk2).2).1
        dsimp only [pi, pj] at heq
        split_ifs at heq with a b <;> cases heq <;> tauto
      have hcov : pairs.filter (fun p => P (row ({p.1, p.2} : Finset I))) = U.image pi ∪ U.image pj := by
        apply Subset.antisymm _ (union_subset hsub_i hsub_j)
        intro p hp
        obtain ⟨hpairs, hPp⟩ := mem_filter.mp hp
        have hlt : p.1 < p.2 := (mem_filter.mp hpairs).2
        rw [hProw] at hPp
        simp only [mem_insert, mem_singleton] at hPp
        by_cases hi1 : i = p.1 ∨ i = p.2
        · have hjnot : ¬ (j = p.1 ∨ j = p.2) := hPp.mp hi1
          apply mem_union_left
          rcases hi1 with rfl | rfl
          · exact mem_image.mpr ⟨p.2, mem_erase.mpr ⟨fun h => hjnot (Or.inr h.symm), mem_erase.mpr ⟨ne_of_gt hlt, mem_univ _⟩⟩, by simp [pi, hlt]⟩
          · exact mem_image.mpr ⟨p.1, mem_erase.mpr ⟨fun h => hjnot (Or.inl h.symm), mem_erase.mpr ⟨ne_of_lt hlt, mem_univ _⟩⟩, by simp [pi, not_lt.mpr (le_of_lt hlt)]⟩
        · have hj1 : j = p.1 ∨ j = p.2 := by
            by_contra hnj; exact hi1 (hPp.mpr hnj)
          apply mem_union_right
          rcases hj1 with rfl | rfl
          · exact mem_image.mpr ⟨p.2, mem_erase.mpr ⟨ne_of_gt hlt, mem_erase.mpr ⟨fun h => hi1 (Or.inr h.symm), mem_univ _⟩⟩, by simp [pj, hlt]⟩
          · exact mem_image.mpr ⟨p.1, mem_erase.mpr ⟨ne_of_lt hlt, mem_erase.mpr ⟨fun h => hi1 (Or.inl h.symm), mem_univ _⟩⟩, by simp [pj, not_lt.mpr (le_of_lt hlt)]⟩
      have hinj_i : Set.InjOn pi (U : Set I) := by
        intro k1 hk1 k2 hk2 heq
        dsimp only [pi] at heq
        have h1 : k1 ≠ i := (mem_erase.mp (mem_erase.mp hk1).2).1
        have h2 : k2 ≠ i := (mem_erase.mp (mem_erase.mp hk2).2).1
        split_ifs at heq with a b <;> cases heq <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
      have hinj_j : Set.InjOn pj (U : Set I) := by
        intro k1 hk1 k2 hk2 heq
        dsimp only [pj] at heq
        have h1 : k1 ≠ j := (mem_erase.mp hk1).1
        have h2 : k2 ≠ j := (mem_erase.mp hk2).1
        split_ifs at heq with a b <;> cases heq <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
      rw [← sum_filter, hcov, sum_union hdisj, sum_image hinj_i, sum_image hinj_j]
      congr 1
      · apply sum_congr rfl; intro k _
        dsimp only [pi]; split_ifs <;> [rfl; exact hshare_sym k i]
      · apply sum_congr rfl; intro k _
        dsimp only [pj]; split_ifs <;> [rfl; exact hshare_sym k j]
    have hsum_i : (∑ k ∈ (Finset.univ.erase i).erase j, share i k) + share i j = ∑ k : I, share i k := by
      have h1 : (∑ k ∈ (Finset.univ.erase i).erase j, share i k) + share i j =
          ∑ k ∈ Finset.univ.erase i, share i k :=
        sum_erase_add (Finset.univ.erase i) (share i) (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
      have h2 : (∑ k ∈ Finset.univ.erase i, share i k) + share i i = ∑ k : I, share i k :=
        sum_erase_add Finset.univ (share i) (mem_univ i)
      rw [hshare_diag i, add_zero] at h2
      rw [h1, h2]
    have hsum_j : (∑ k ∈ (Finset.univ.erase i).erase j, share j k) + share j i = ∑ k : I, share j k := by
      have h1 : (∑ k ∈ (Finset.univ.erase i).erase j, share j k) + share j j =
          ∑ k ∈ Finset.univ.erase i, share j k :=
        sum_erase_add (Finset.univ.erase i) (share j) (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
      rw [hshare_diag j, add_zero] at h1
      have h2 : (∑ k ∈ Finset.univ.erase i, share j k) + share j i = ∑ k : I, share j k :=
        sum_erase_add Finset.univ (share j) (mem_univ i)
      rw [h1, h2]
    have hsi := hshare i
    have hsj := hshare j
    have hsym_ij := hshare_sym j i
    rw [hsum, hsing, hpairs_sum]
    dsimp only [pad]
    omega
  let color : Fin (2 * n) → Fin n := fun k => ⟨k.val / 2, by omega⟩
  obtain ⟨hsurj, hsorted, hpart⟩ := eq_graph_edges n
  have hcrit := PEqualNP.GraphSampleDistance.criterion (2 * n) n (E2 n) color hsurj hsorted hpart
  dsimp only at hcrit
  let bank2 := fun S : Finset (Fin (2 * n)) =>
    (({fun _ : Finset (Fin (2 * n)) => false, fun _ => true} : Finset (Finset (Fin (2 * n)) → Bool)) ∪
      Finset.univ.image (fun i u => decide (i ∈ u)) ∪
      (E2 n).image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
      (E2 n).image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
      S.image (fun i u => decide (i ∉ u))).toList
  have hbank_eq : ∀ S : Finset V,
      ((raw ∪ S.image neg).image (fun f u => f ((eX n).symm u))) =
        ({fun _ : Finset (Fin (2 * n)) => false, fun _ => true} ∪
          Finset.univ.image (fun i u => decide (i ∈ u)) ∪
          (E2 n).image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          (E2 n).image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
          (eX n S).image (fun i u => decide (i ∉ u))) := by
    intro S
    ext g
    simp only [raw, E2, mem_image, mem_union, mem_insert, mem_singleton, mem_univ, true_and, bit, neg, same]
    constructor
    · rintro ⟨f, ((((rfl | rfl) | ⟨v, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨v, hv, rfl⟩, rfl⟩
      · left; left; left; left; left; rfl
      · left; left; left; left; right; rfl
      · left; left; left; right
        exact ⟨eV n v, by funext u; dsimp only; exact (dec_mem_eX_symm u v).symm⟩
      · left; left; right
        refine ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, ?_⟩
        funext u; dsimp only; rw [dec_mem_eX_symm, dec_mem_eX_symm]
        by_cases h1 : eV n (j, false) ∈ u <;> by_cases h2 : eV n (j, true) ∈ u <;> simp [h1, h2]
      · left; right
        refine ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, ?_⟩
        funext u; dsimp only; rw [dec_mem_eX_symm, dec_mem_eX_symm]
        by_cases h1 : eV n (j, false) ∈ u <;> by_cases h2 : eV n (j, true) ∈ u <;> simp [h1, h2]
      · right
        refine ⟨eV n v, (mem_eX S v).mpr hv, ?_⟩
        funext u; dsimp only; rw [dec_mem_eX_symm]; by_cases h1 : eV n v ∈ u <;> simp [h1]
    · rintro (((((rfl | rfl) | ⟨k, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨k, hk, rfl⟩)
      · exact ⟨fun _ => false, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))), rfl⟩
      · exact ⟨fun _ => true, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))), rfl⟩
      · refine ⟨bit ((eV n).symm k), Or.inl (Or.inl (Or.inl (Or.inr ⟨(eV n).symm k, rfl⟩))), ?_⟩
        funext u; dsimp only [bit]; rw [dec_mem_eX_symm, Equiv.apply_symm_apply]
      · refine ⟨same j, Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)), ?_⟩
        funext u; dsimp only [same, bit]; rw [dec_mem_eX_symm, dec_mem_eX_symm]
        by_cases h1 : eV n (j, false) ∈ u <;> by_cases h2 : eV n (j, true) ∈ u <;> simp [h1, h2]
      · refine ⟨fun x => !(same j x), Or.inl (Or.inr ⟨j, rfl⟩), ?_⟩
        funext u; dsimp only [same, bit]; rw [dec_mem_eX_symm, dec_mem_eX_symm]
        by_cases h1 : eV n (j, false) ∈ u <;> by_cases h2 : eV n (j, true) ∈ u <;> simp [h1, h2]
      · refine ⟨neg ((eV n).symm k), Or.inr ⟨(eV n).symm k, (mem_eX S ((eV n).symm k)).mp (by simpa using hk), rfl⟩, ?_⟩
        funext u; dsimp only [neg, bit]; rw [dec_mem_eX_symm, Equiv.apply_symm_apply]; by_cases h1 : k ∈ u <;> simp [h1]
  have hneed_eq : need.image (fun f u => f ((eX n).symm u)) = (target2 n).image val2 := by
    ext g
    simp only [need, target2, E2, mem_image, mem_union, mem_univ, true_and, bit, neg]
    constructor
    · rintro ⟨f, (((⟨v, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩), rfl⟩
      · refine ⟨fun x => !(x (eV n v)), Or.inl (Or.inl (Or.inl ⟨eV n v, rfl⟩)), ?_⟩
        funext u; dsimp only [val2]; rw [dec_mem_eX_symm]
      · refine ⟨fun x => !(x (eV n (j, false))) && !(x (eV n (j, true))),
          Or.inl (Or.inl (Or.inr ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, rfl⟩)), ?_⟩
        funext u; dsimp only [val2]; rw [dec_mem_eX_symm, dec_mem_eX_symm]
      · refine ⟨fun x => x (eV n (j, false)) && !(x (eV n (j, true))),
          Or.inl (Or.inr ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, rfl⟩), ?_⟩
        funext u; dsimp only [val2]; rw [dec_mem_eX_symm, dec_mem_eX_symm]
      · refine ⟨fun x => !(x (eV n (j, false))) && x (eV n (j, true)),
          Or.inr ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, rfl⟩, ?_⟩
        funext u; dsimp only [val2]; rw [dec_mem_eX_symm, dec_mem_eX_symm]
    · rintro ⟨f, (((⟨k, rfl⟩ | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩), rfl⟩
      · refine ⟨neg ((eV n).symm k), Or.inl (Or.inl (Or.inl ⟨(eV n).symm k, rfl⟩)), ?_⟩
        funext u; dsimp only [val2, neg, bit]; rw [dec_mem_eX_symm, Equiv.apply_symm_apply]
      · refine ⟨fun x => neg (j, false) x && neg (j, true) x, Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)), ?_⟩
        funext u; dsimp only [val2, neg, bit]; rw [dec_mem_eX_symm, dec_mem_eX_symm]
      · refine ⟨fun x => bit (j, false) x && neg (j, true) x, Or.inl (Or.inr ⟨j, rfl⟩), ?_⟩
        funext u; dsimp only [val2, neg, bit]; rw [dec_mem_eX_symm, dec_mem_eX_symm]
      · refine ⟨fun x => neg (j, false) x && bit (j, true) x, Or.inr ⟨j, rfl⟩, ?_⟩
        funext u; dsimp only [val2, neg, bit]; rw [dec_mem_eX_symm, dec_mem_eX_symm]
  have hfits_eq : ∀ (A : Finset X) (S : Finset V) (g : Nat),
      (let L1 := (raw ∪ S.image neg).toList
       ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
         PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L1.length C ∧
         C.output < L1.length + C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L1.length + C.size,
           ∀ x ∈ A, (C.wires (L1.map (fun col => col x))).getD t false = target x) ↔
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (bank2 (eX n S)).length C ∧
        C.output < (bank2 (eX n S)).length + C.size ∧ C.size ≤ g ∧ ∀ target ∈ (target2 n).image val2,
          ∃ t < (bank2 (eX n S)).length + C.size,
            ∀ u ∈ A.image (eX n), (C.wires ((bank2 (eX n S)).map (fun col => col u))).getD t false = target u) := by
    intro A S g
    have hinj_pre : Function.Injective (fun (f : X → Bool) (u : Finset (Fin (2 * n))) => f ((eX n).symm u)) := by
      intro f1 f2 h; funext x; have := congrFun h (eX n x); simpa using this
    have hlen : (raw ∪ S.image neg).toList.length = (bank2 (eX n S)).length := by
      simp only [bank2, Finset.length_toList, ← hbank_eq S, card_image_of_injective _ hinj_pre]
    refine fits_transport (eX n) (raw ∪ S.image neg).toList (bank2 (eX n S)) need ((target2 n).image val2) hlen ?_ ?_ ?_ ?_ A g
    · intro f hf
      rw [mem_toList] at hf
      simp only [bank2, mem_toList, ← hbank_eq S]
      exact mem_image_of_mem _ hf
    · intro g0 hg0
      simp only [bank2, mem_toList, ← hbank_eq S, mem_image] at hg0
      obtain ⟨f, hf, rfl⟩ := hg0
      have : (fun a => f ((eX n).symm (eX n a))) = f := by funext a; simp
      rw [this, mem_toList]; exact hf
    · intro f hf
      rw [← hneed_eq]
      exact mem_image_of_mem _ hf
    · intro g0 hg0
      rw [← hneed_eq, mem_image] at hg0
      obtain ⟨f, hf, rfl⟩ := hg0
      have : (fun a => f ((eX n).symm (eX n a))) = f := by funext a; simp
      rw [this]; exact hf
  have hguard_wt : ∀ (e : X → Nat) (x0 : X),
      (x0 = z0 n ∨ (∃ k, x0 = edg k) ∨ x0 = mix0 n ∨ x0 = mix1 n) → D ≤ w x0 + e x0 := by
    intro e x0 hx0
    have hw : D ≤ w x0 := by
      rcases hx0 with rfl | ⟨k, rfl⟩ | rfl | rfl
      · simp only [w, ite_true]; omega
      · have hle : D ≤ ∑ i : I, if edg k = edg i then D else 0 := by
          have := single_le_sum (f := fun i : I => if edg k = edg i then D else 0) (fun _ _ => Nat.zero_le _) (mem_univ k)
          simpa using this
        dsimp only [w]; omega
      · simp only [w, ite_true]; omega
      · simp only [w, ite_true]; omega
    omega
  have hgap_ge_of_pt : ∀ (W : X → Nat) (f g : F2 n) (x0 : X),
      D ≤ W x0 → val2 f (eX n x0) ≠ val2 g (eX n x0) →
      D - 1 < ((Finset.univ.filter (fun u => 0 < W ((eX n).symm u))).filter
        (fun u => val2 f u ≠ val2 g u)).sum (fun u => W ((eX n).symm u)) := by
    intro W f g x0 hWx0 hdiff
    have hmem : eX n x0 ∈ (Finset.univ.filter (fun u => 0 < W ((eX n).symm u))).filter
        (fun u => val2 f u ≠ val2 g u) := by
      simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      exact ⟨by omega, hdiff⟩
    have hle := single_le_sum (f := fun u => W ((eX n).symm u)) (fun _ _ => Nat.zero_le _) hmem
    simp only [Equiv.symm_apply_apply] at hle
    omega
  have huniv_char : ∀ (S : Finset V) (p : Nat),
      (let L1 := (raw ∪ S.image neg).toList
       ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
         PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L1.length C ∧
         C.output < L1.length + C.size ∧ C.size ≤ p ∧ ∀ target ∈ need, ∃ t < L1.length + C.size,
           ∀ x ∈ (Finset.univ : Finset X), (C.wires (L1.map (fun col => col x))).getD t false = target x) ↔
      ((∀ j : I, ∃ k ∈ eX n S, color k = j) ∧ 2 * n + 3 * (E2 n).card - (eX n S).card ≤ p) := by
    have hc0 := hcrit Finset.univ (fun _ => 1) 0 (fun _ _ => by decide)
    have hrhs0 : (∀ j : I, 0 < (Finset.univ.filter (fun u => Disjoint u (Finset.univ.filter (fun i => color i = j)) ∧
          u ∪ Finset.univ.filter (fun i => color i = j) ∈ Finset.univ)).sum (fun _ => min 1 1)) ∧
        (∀ f ∈ target2 n, ∀ g ∈ target2 n, f ≠ g → 0 < (Finset.univ.filter (fun u => val2 f u ≠ val2 g u)).sum (fun _ => 1)) ∧
        (∀ f ∈ target2 n, ∀ g ∈ raw2 n, 0 < (Finset.univ.filter (fun u => val2 f u ≠ val2 g u)).sum (fun _ => 1)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        have hmem : (∅ : Finset (Fin (2 * n))) ∈ Finset.univ.filter
            (fun u => Disjoint u (Finset.univ.filter (fun i => color i = j)) ∧ u ∪ Finset.univ.filter (fun i => color i = j) ∈ Finset.univ) := by
          simp
        exact Nat.lt_of_lt_of_le (by decide : 0 < min 1 1)
          (single_le_sum (f := fun _ => min 1 1) (fun _ _ => Nat.zero_le _) hmem)
      · intro f hf g hg hfg
        have hex : ∃ u : Finset (Fin (2 * n)), val2 f u ≠ val2 g u := by
          by_contra h
          push Not at h
          apply hfg
          funext x
          have hx := h (Finset.univ.filter (fun k => x k = true))
          have heq : (fun k => decide (k ∈ Finset.univ.filter (fun k => x k = true))) = x := by
            funext k; by_cases hk : x k = true <;> simp [hk]
          simpa [val2, heq] using hx
        obtain ⟨u, hu⟩ := hex
        have hmem : u ∈ Finset.univ.filter (fun u => val2 f u ≠ val2 g u) := by simp [hu]
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
          (single_le_sum (f := fun _ => 1) (fun _ _ => Nat.zero_le _) hmem)
      · intro f hf g hg
        obtain ⟨x0, _, hdiff⟩ := guard_tr n f hf g hg
        have hmem : eX n x0 ∈ Finset.univ.filter (fun u => val2 f u ≠ val2 g u) := by simp [hdiff]
        exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
          (single_le_sum (f := fun _ => 1) (fun _ _ => Nat.zero_le _) hmem)
    have h0 := hc0.mpr hrhs0 (fun _ => 0) (by simp)
    intro S p
    rw [hfits_eq Finset.univ S p]
    have himg : (Finset.univ : Finset X).image (eX n) = Finset.univ := by
      ext u; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨(eX n).symm u, Equiv.apply_symm_apply _ _⟩
    rw [himg]
    have hfilt : (Finset.univ : Finset (Finset (Fin (2 * n)))).filter (fun _ => (0 : Nat) < 1) = Finset.univ := by
      ext u; simp
    have h0' := h0 (eX n S) p
    rw [hfilt] at h0'
    exact h0'
  refine ⟨w, hsum_w, hsupp_w, fun e => ?_⟩
  let W : X → Nat := fun x => w x + e x
  let W2 : Finset (Fin (2 * n)) → Nat := fun u => W ((eX n).symm u)
  let A2 : Finset (Finset (Fin (2 * n))) := Finset.univ.filter (fun u => 0 < W2 u)
  have hvalid_iff : (∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
        ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧
            PEqualNP.MetaComplexity.NestedCover.ReadsBack (raw ∪ seeds.image neg).toList.length C ∧
            C.output < (raw ∪ seeds.image neg).toList.length + C.size ∧ C.size ≤ gates ∧
            ∀ target ∈ need, ∃ t < (raw ∪ seeds.image neg).toList.length + C.size,
              ∀ x ∈ Finset.univ.filter (fun x : X => loss x < W x),
                (C.wires ((raw ∪ seeds.image neg).toList.map (fun col => col x))).getD t false = target x) ↔
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧
            PEqualNP.MetaComplexity.NestedCover.ReadsBack (raw ∪ seeds.image neg).toList.length C ∧
            C.output < (raw ∪ seeds.image neg).toList.length + C.size ∧ C.size ≤ gates ∧
            ∀ target ∈ need, ∃ t < (raw ∪ seeds.image neg).toList.length + C.size,
              ∀ x ∈ Finset.univ,
                (C.wires ((raw ∪ seeds.image neg).toList.map (fun col => col x))).getD t false = target x))) ↔
      (∀ lost : Finset (Fin (2 * n)) → Nat, A2.sum lost ≤ D - 1 → ∀ (S2 : Finset (Fin (2 * n))) (p : Nat),
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack (bank2 S2).length C ∧
          C.output < (bank2 S2).length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ (target2 n).image val2,
            ∃ j < (bank2 S2).length + C.size, ∀ u ∈ A2.filter (fun u => lost u < W2 u),
              (C.wires ((bank2 S2).map (fun g => g u))).getD j false = f u) ↔
        (∀ j, ∃ i ∈ S2, color i = j) ∧ 2 * n + 3 * (E2 n).card - S2.card ≤ p) := by
    constructor
    · intro hval lost hlost S2 p
      let loss : X → Nat := fun x => if eX n x ∈ A2 then lost (eX n x) else 0
      have hloss_sum : (∑ x : X, loss x) < D := by
        have hsum_eq : (∑ x : X, loss x) = A2.sum lost := by
          have h1 : (∑ x : X, loss x) = ∑ u : Finset (Fin (2 * n)), if u ∈ A2 then lost u else 0 :=
            Equiv.sum_comp (eX n) (fun u => if u ∈ A2 then lost u else 0)
          rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        omega
      have hv := hval loss hloss_sum ((eX n).symm S2) p
      rw [huniv_char, hfits_eq, Equiv.apply_symm_apply] at hv
      have hfilt_eq : (Finset.univ.filter (fun x : X => loss x < W x)).image (eX n) =
          A2.filter (fun u => lost u < W2 u) := by
        ext u
        simp only [mem_image, mem_filter, mem_univ, true_and, A2, W2, loss]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [Equiv.symm_apply_apply] at hx ⊢
          by_cases hpos : 0 < W x
          · rw [ite_eq_left hpos] at hx; exact ⟨hpos, hx⟩
          · rw [ite_eq_right hpos] at hx; omega
        · rintro ⟨hpos, hlt⟩
          refine ⟨(eX n).symm u, ?_, Equiv.apply_symm_apply _ _⟩
          simp only [Equiv.apply_symm_apply, ite_eq_left hpos]
          exact hlt
      simpa [hfilt_eq] using hv
    · intro hval loss hloss S p
      rw [huniv_char, hfits_eq]
      let lost : Finset (Fin (2 * n)) → Nat := fun u => loss ((eX n).symm u)
      have hlost_sum : A2.sum lost ≤ D - 1 := by
        have hle : A2.sum lost ≤ ∑ u : Finset (Fin (2 * n)), lost u :=
          sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have heq : (∑ u : Finset (Fin (2 * n)), lost u) = ∑ x : X, loss x :=
          Equiv.sum_comp (eX n).symm loss
        omega
      have hv := hval lost hlost_sum (eX n S) p
      have hfilt_eq : (Finset.univ.filter (fun x : X => loss x < W x)).image (eX n) =
          A2.filter (fun u => lost u < W2 u) := by
        ext u
        simp only [mem_image, mem_filter, mem_univ, true_and, A2, W2, lost]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [Equiv.symm_apply_apply]; exact ⟨by omega, hx⟩
        · rintro ⟨_, hlt⟩
          exact ⟨(eX n).symm u, hlt, Equiv.apply_symm_apply _ _⟩
      simpa [hfilt_eq] using hv
  refine Iff.trans hvalid_iff (Iff.trans (hcrit A2 W2 (D - 1) (fun u hu => (mem_filter.mp hu).2)) ?_)
  have hc1 : ∀ j : I, D - 1 < (A2.filter (fun u => Disjoint u (Finset.univ.filter (fun k => color k = j)) ∧
      u ∪ Finset.univ.filter (fun k => color k = j) ∈ A2)).sum
      (fun u => min (W2 u) (W2 (u ∪ Finset.univ.filter (fun k => color k = j)))) := by
    intro j
    have hblk : Finset.univ.filter (fun k : Fin (2 * n) => color k = j) = eX n (edg j) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, color, eX, edg]
      constructor
      · intro hk
        have hdiv : k.val / 2 = j.val := congrArg Fin.val hk
        rcases Nat.mod_two_eq_zero_or_one k.val with hm | hm
        · have : k = eV n (j, false) := by ext; simp [eV]; omega
          rw [this]; simp
        · have : k = eV n (j, true) := by ext; simp [eV]; omega
          rw [this]; simp
      · intro hk
        simp only [Equiv.finsetCongr_apply, map_insert, map_singleton, mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl <;> (ext; simp [eV]; try omega)
    have hz_eq : eX n (z0 n) = ∅ := by simp [z0, eX]
    have hD0 : D ≤ W2 (eX n (z0 n)) := by
      simpa [W2] using hguard_wt e (z0 n) (Or.inl rfl)
    have hDe : D ≤ W2 (eX n (edg j)) := by
      simpa [W2] using hguard_wt e (edg j) (Or.inr (Or.inl ⟨j, rfl⟩))
    have hmem : eX n (z0 n) ∈ A2.filter (fun u => Disjoint u (Finset.univ.filter (fun k => color k = j)) ∧
        u ∪ Finset.univ.filter (fun k => color k = j) ∈ A2) := by
      simp only [mem_filter, A2, mem_univ, true_and, hz_eq, hblk, empty_union, disjoint_empty_left]
      exact ⟨by simpa [hz_eq] using Nat.lt_of_lt_of_le hD_pos hD0, Nat.lt_of_lt_of_le hD_pos hDe⟩
    have hle := single_le_sum
      (f := fun u => min (W2 u) (W2 (u ∪ Finset.univ.filter (fun k => color k = j))))
      (fun _ _ => Nat.zero_le _) hmem
    have hmin : min (W2 (eX n (z0 n))) (W2 (eX n (z0 n) ∪ Finset.univ.filter (fun k => color k = j))) =
        min (W2 (eX n (z0 n))) (W2 (eX n (edg j))) := by
      rw [hz_eq, empty_union, hblk]
    rw [hmin] at hle
    omega
  have hc3 : ∀ f ∈ target2 n, ∀ g ∈ raw2 n,
      D - 1 < (A2.filter (fun u => val2 f u ≠ val2 g u)).sum W2 := by
    intro f hf g hg
    obtain ⟨x0, hx0, hdiff⟩ := guard_tr n f hf g hg
    exact hgap_ge_of_pt W f g x0 (hguard_wt e x0 hx0) hdiff
  have hgap_sum_eq : ∀ (f g : F2 n) (i j : I) (s : Bool),
      (∀ x : X, val2 f (eX n x) = dir i s x) →
      (∀ x : X, val2 g (eX n x) = dir j s x) →
      (A2.filter (fun u => val2 f u ≠ val2 g u)).sum W2 =
        ((Finset.univ : Finset X).filter (fun x => dir i s x ≠ dir j s x)).sum w +
        ((Finset.univ : Finset X).filter (fun x => dir i s x ≠ dir j s x)).sum e := by
    intro f g i j s hf hg
    have h1 : (A2.filter (fun u => val2 f u ≠ val2 g u)).sum W2 =
        (Finset.univ.filter (fun u => val2 f u ≠ val2 g u)).sum W2 := by
      have hcomm : A2.filter (fun u => val2 f u ≠ val2 g u) =
          (Finset.univ.filter (fun u => val2 f u ≠ val2 g u)).filter (fun u => 0 < W2 u) := by
        dsimp only [A2]; rw [Finset.filter_comm]
      rw [hcomm]
      exact Finset.sum_filter_of_ne (fun u _ hne => Nat.pos_of_ne_zero hne)
    rw [h1, ← sum_add_distrib]
    have h2 : (Finset.univ.filter (fun u => val2 f u ≠ val2 g u)).sum W2 =
        ∑ u : Finset (Fin (2 * n)), if val2 f u ≠ val2 g u then W2 u else 0 := by
      rw [sum_filter]
    have h3 : (Finset.univ.filter (fun x : X => dir i s x ≠ dir j s x)).sum (fun x => w x + e x) =
        ∑ x : X, if dir i s x ≠ dir j s x then W x else 0 := by
      rw [sum_filter]
    rw [h2, h3, ← Equiv.sum_comp (eX n)]
    apply sum_congr rfl
    intro x _
    simp only [W2, Equiv.symm_apply_apply, hf x, hg x]
  constructor
  · rintro ⟨_, hc2, _⟩ i j s
    by_cases hij : i = j
    · subst hij; rw [hqdiag i]; exact Nat.zero_le _
    · by_cases hq0 : q i j = 0
      · rw [hq0]; exact Nat.zero_le _
      · have hqpos : 0 < q i j := Nat.pos_of_ne_zero hq0
        let f : F2 n := if s then (fun x => !(x (eV n (i, false))) && x (eV n (i, true)))
                        else (fun x => x (eV n (i, false)) && !(x (eV n (i, true))))
        let g : F2 n := if s then (fun x => !(x (eV n (j, false))) && x (eV n (j, true)))
                        else (fun x => x (eV n (j, false)) && !(x (eV n (j, true))))
        have hf_mem : f ∈ target2 n := by
          cases s
          · simp only [f, target2, E2, ite_false, mem_union, mem_image, mem_univ, true_and]
            left; right; exact ⟨(eV n (i, false), eV n (i, true)), ⟨i, rfl⟩, rfl⟩
          · simp only [f, target2, E2, ite_true, mem_union, mem_image, mem_univ, true_and]
            right; exact ⟨(eV n (i, false), eV n (i, true)), ⟨i, rfl⟩, rfl⟩
        have hg_mem : g ∈ target2 n := by
          cases s
          · simp only [g, target2, E2, ite_false, mem_union, mem_image, mem_univ, true_and]
            left; right; exact ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, rfl⟩
          · simp only [g, target2, E2, ite_true, mem_union, mem_image, mem_univ, true_and]
            right; exact ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, rfl⟩
        have hf_ev : ∀ x : X, val2 f (eX n x) = dir i s x := by
          intro x; cases s <;> simp [f, val2, dir, bit, dec_mem_eX, Bool.and_comm]
        have hg_ev : ∀ x : X, val2 g (eX n x) = dir j s x := by
          intro x; cases s <;> simp [g, val2, dir, bit, dec_mem_eX, Bool.and_comm]
        have hfg : f ≠ g := by
          intro heq
          have hval := congrArg (fun h => val2 h (eX n (row {i}))) heq
          rw [hf_ev, hg_ev] at hval
          have hne := (dir_row_ne_iff {i} i j s).mpr (by simp [Ne.symm hij])
          exact hne hval
        have hbound : D - 1 < (A2.filter (fun u => val2 f u ≠ val2 g u)).sum W2 :=
          hc2 f hf_mem g hg_mem hfg
        rw [hgap_sum_eq f g i j s hf_ev hg_ev, hgap_w_like i j s hij] at hbound
        have h2s := h2share i j hqpos
        have hle_sum : 2 * share i j ≤ 2 * L + (side i).toNat + (side j).toNat := by
          have hi1 : share i j ≤ L + (side i).toNat :=
            (single_le_sum (f := share i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (hshare i)
          have hj1 : share j i ≤ L + (side j).toNat :=
            (single_le_sum (f := share j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hshare j)
          rw [hshare_sym j i] at hj1
          omega
        refine le_trans (show q i j ≤ ((Finset.univ : Finset X).filter (fun x => dir i s x ≠ dir j s x)).sum e by dsimp only [D] at hbound; omega) ?_
        apply le_of_eq; congr 1
  · intro hgap_e
    refine ⟨hc1, ?_, hc3⟩
    intro f hf g hg hfg
    change D - 1 < (A2.filter (fun u => val2 f u ≠ val2 g u)).sum W2
    rcases guard_tt n f hf g hg hfg with ⟨x0, hx0, hdiff⟩ | ⟨i, j, s, hij, hf_ev, hg_ev⟩
    · exact hgap_ge_of_pt W f g x0 (hguard_wt e x0 hx0) hdiff
    · rw [hgap_sum_eq f g i j s hf_ev hg_ev, hgap_w_like i j s hij]
      have hge := hgap_e i j s
      by_cases hq0 : q i j = 0
      · have hs0 : share i j = 0 := by simp [share, hq0]
        rw [hs0]; dsimp only [D]; omega
      · have hqpos : 0 < q i j := Nat.pos_of_ne_zero hq0
        have h2s := h2share i j hqpos
        have hle_sum : 2 * share i j ≤ 2 * L + (side i).toNat + (side j).toNat := by
          have hi1 : share i j ≤ L + (side i).toNat :=
            (single_le_sum (f := share i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (hshare i)
          have hj1 : share j i ≤ L + (side j).toNat :=
            (single_le_sum (f := share j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hshare j)
          rw [hshare_sym j i] at hj1
          omega
        have hge' : q i j ≤ ((Finset.univ : Finset X).filter (fun x => dir i s x ≠ dir j s x)).sum e := by
          refine hge.trans (le_of_eq ?_)
          congr 1
        dsimp only [D]; omega

theorem main : ∀ (n L : Nat) (q : Fin n → Fin n → Nat) (side : Fin n → Bool), 0 < n → 0 < L →
    (∀ i, q i i = 0) → (∀ i j, q i j = q j i) →
    (∀ i j, 0 < q i j → (q i j + (side i).toNat + (side j).toNat) % 2 = 1) →
    MainProp n L q side := by
  intro n L q side hn hL hqdiag hqsym hqpar
  exact (mainClean_eq_mainProp n L q side) ▸ main_clean n L q side hn hL hqdiag hqsym hqpar

end PEqualNP.Outside.L_meta_60325

theorem PEqualNP.Outside.L_meta_60325 : (∀ (n L : Nat) (q : Fin n → Fin n → Nat) (side : Fin n → Bool), 0 < n → 0 < L →
  (∀ i, q i i = 0) → (∀ i j, q i j = q j i) →
  (∀ i j, 0 < q i j → (q i j + (side i).toNat + (side j).toNat) % 2 = 1) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Fin n
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  let share := fun (i j : I) =>
    if 0 < q i j then (1 + (side i).toNat + (side j).toNat + q i j)/2 else 0
  (∀ i, (∑ j : I, share i j) ≤ L + (side i).toNat) →
  let D := 2*L-1
  let dir := fun (i : I) (s : Bool) (x : X) => bit (i,s) x && !(bit (i,!s) x)
  let gap := fun (e : X → Nat) (i j : I) (s : Bool) =>
    ((Finset.univ : Finset X).filter (fun x => dir i s x ≠ dir j s x)).sum e
  ∃ w : X → Nat,
    (∑ x, w x) ≤ (n+3)*D + n*(L+1) ∧
    ((Finset.univ : Finset X).filter (fun x => 0 < w x)).card ≤ 2*n+3+Nat.choose n 2 ∧
    ∀ e : X → Nat, (valid D (fun x => w x + e x) ↔ ∀ i j s, q i j ≤ gap e i j s)) :=
  PEqualNP.Outside.L_meta_60325.main
