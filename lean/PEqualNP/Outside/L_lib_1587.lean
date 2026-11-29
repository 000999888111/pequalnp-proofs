import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1587

open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def ok (p : ℕ) (gs : List Gate) : Prop :=
  ∀ j (hj : j < gs.length), gs[j].op = GateOp.or ∧ gs[j].inputs.length ≤ 2 ∧
    ∀ i ∈ gs[j].inputs, i < p + j

theorem len_fold (x : List Bool) (gs : List Gate) :
    (gs.foldl step x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [List.foldl, ih, step]; omega

theorem fold_prefix (x : List Bool) (gs : List Gate) (w : ℕ) (hw : w < x.length) :
    (gs.foldl step x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl]
    rw [ih _ (by simp [step]; omega)]
    simp only [step]
    exact List.getD_append _ _ _ _ hw

theorem getD_snoc (L : List Bool) (b : Bool) (w : ℕ) :
    ((L ++ [b]).getD w false = true) ↔ (L.getD w false = true ∨ (w = L.length ∧ b = true)) := by
  rcases lt_trichotomy w L.length with h | h | h
  · rw [List.getD_append _ _ _ _ h]; simp [h.ne]
  · subst h; simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_append_right _ _ _ _ h.le]
    simp [List.getD_eq_getElem?_getD, h.ne', List.getElem?_eq_none (by omega : L.length ≤ w)]
    rw [List.getElem?_eq_none (by simp; omega)]
    simp

theorem step_or {g : Gate} (h1 : g.op = GateOp.or) (L : List Bool) (w : ℕ) :
    (step L g).getD w false = true ↔
      (L.getD w false = true ∨ (w = L.length ∧ ∃ i ∈ g.inputs, L.getD i false = true)) := by
  simp only [step, getD_snoc, h1, GateOp.eval]
  simp [List.any_map]

theorem ok_snoc {p : ℕ} {l : List Gate} {g : Gate} (h : ok p (l ++ [g])) :
    ok p l ∧ g.op = GateOp.or ∧ g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i < p + l.length := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have := h j (by simp; omega)
    rwa [List.getElem_append_left hj] at this
  · have := h l.length (by simp)
    simpa using this

theorem ok_snoc' {p : ℕ} {l : List Gate} {g : Gate} (hl : ok p l) (h1 : g.op = GateOp.or)
    (h2 : g.inputs.length ≤ 2) (h3 : ∀ i ∈ g.inputs, i < p + l.length) : ok p (l ++ [g]) := by
  intro j hj
  simp at hj
  rcases Nat.lt_or_ge j l.length with h | h
  · rw [List.getElem_append_left h]; exact hl j h
  · have : j = l.length := by omega
    subst this
    simpa using ⟨h1, h2, h3⟩

theorem supp (p : ℕ) (gs : List Gate) (hgs : ok p gs) (T : Finset ℕ) :
    ∃ T0 : Finset ℕ, (∀ a ∈ T0, a < p) ∧ T0.card ≤ T.card + gs.length ∧
      ∀ x : List Bool, x.length = p →
        ((∃ w ∈ T, (gs.foldl step x).getD w false = true) ↔ ∃ a ∈ T0, x.getD a false = true) := by
  induction gs using List.reverseRecOn generalizing T with
  | nil =>
    refine ⟨T.filter (· < p), fun a ha => (Finset.mem_filter.1 ha).2, ?_, ?_⟩
    · simpa using Finset.card_filter_le _ _
    intro x hx
    constructor
    · rintro ⟨w, hw, hv⟩
      refine ⟨w, Finset.mem_filter.2 ⟨hw, ?_⟩, by simpa using hv⟩
      by_contra hc
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : x.length ≤ w)] at hv
    · rintro ⟨a, ha, hv⟩
      exact ⟨a, (Finset.mem_filter.1 ha).1, by simpa using hv⟩
  | append_singleton l g ih =>
    obtain ⟨hl, h1, h2, h3⟩ := ok_snoc hgs
    by_cases hN : p + l.length ∈ T
    · obtain ⟨T0, hT0, hc, he⟩ := ih hl (T.erase (p + l.length) ∪ g.inputs.toFinset)
      refine ⟨T0, hT0, ?_, ?_⟩
      · have := Finset.card_union_le (T.erase (p + l.length)) g.inputs.toFinset
        have := Finset.card_erase_of_mem hN
        have := List.toFinset_card_le g.inputs
        have := Finset.card_pos.2 ⟨_, hN⟩
        simp; omega
      · intro x hx
        rw [← he x hx]
        have hlen := len_fold x l
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        constructor
        · rintro ⟨w, hw, hv⟩
          rcases (step_or h1 _ _).1 hv with hv | ⟨-, i, hi, hv⟩
          · by_cases hwN : w = p + l.length
            · subst hwN
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (l.foldl step x).length ≤ p + l.length)] at hv
            · exact ⟨w, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hwN, hw⟩), hv⟩
          · exact ⟨i, Finset.mem_union_right _ (List.mem_toFinset.2 hi), hv⟩
        · rintro ⟨w, hw, hv⟩
          rcases Finset.mem_union.1 hw with hw | hw
          · exact ⟨w, (Finset.mem_erase.1 hw).2, (step_or h1 _ _).2 (Or.inl hv)⟩
          · exact ⟨p + l.length, hN, (step_or h1 _ _).2
              (Or.inr ⟨by omega, w, List.mem_toFinset.1 hw, hv⟩)⟩
    · obtain ⟨T0, hT0, hc, he⟩ := ih hl T
      refine ⟨T0, hT0, by simp; omega, ?_⟩
      intro x hx
      rw [← he x hx]
      have hlen := len_fold x l
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · rintro ⟨w, hw, hv⟩
        rcases (step_or h1 _ _).1 hv with hv | ⟨hw', -⟩
        · exact ⟨w, hw, hv⟩
        · rw [hw', hlen, hx] at hw; exact absurd hw hN
      · rintro ⟨w, hw, hv⟩
        exact ⟨w, hw, (step_or h1 _ _).2 (Or.inl hv)⟩

theorem build (p : ℕ) (T0 : Finset ℕ) (hne : T0.Nonempty) (hT : ∀ a ∈ T0, a < p) :
    ∃ gs : List Gate, ∃ o : ℕ, ok p gs ∧ gs.length + 1 = T0.card ∧ o < p + gs.length ∧
      ∀ x : List Bool, x.length = p →
        ((gs.foldl step x).getD o false = true ↔ ∃ a ∈ T0, x.getD a false = true) := by
  induction T0 using Finset.induction_on with
  | empty => exact absurd hne (by simp)
  | insert a s ha ih =>
    have hap : a < p := hT a (Finset.mem_insert_self a s)
    by_cases hs : s = ∅
    · subst hs
      refine ⟨[], a, fun j hj => absurd hj (by simp), by simp, by simpa using hap, ?_⟩
      intro x hx; simp
    · obtain ⟨gs, o, hok, hl, ho, he⟩ := ih (Finset.nonempty_iff_ne_empty.2 hs)
        (fun b hb => hT b (Finset.mem_insert_of_mem hb))
      refine ⟨gs ++ [⟨GateOp.or, [o, a]⟩], p + gs.length, ok_snoc' hok rfl (by simp) ?_, ?_,
        by simp, ?_⟩
      · intro i hi
        simp at hi
        rcases hi with rfl | rfl
        · exact ho
        · omega
      · simp [Finset.card_insert_of_notMem ha]; omega
      · intro x hx
        have hlen := len_fold x gs
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [step_or rfl]
        constructor
        · rintro (hv | ⟨-, i, hi, hv⟩)
          · exfalso
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (gs.foldl step x).length ≤ p + gs.length)] at hv
          · simp at hi
            rcases hi with rfl | rfl
            · obtain ⟨b, hb, hb'⟩ := (he x hx).1 hv
              exact ⟨b, Finset.mem_insert_of_mem hb, hb'⟩
            · exact ⟨i, Finset.mem_insert_self _ _, by rwa [fold_prefix _ _ _ (by omega)] at hv⟩
        · rintro ⟨b, hb, hv⟩
          right
          refine ⟨by omega, ?_⟩
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact ⟨b, by simp, by rwa [fold_prefix _ _ _ (by omega)]⟩
          · exact ⟨o, by simp, (he x hx).2 ⟨b, hb, hv⟩⟩

noncomputable def inp {k : ℕ} (F : Finset (Finset (Fin k))) (i : Fin k) : List Bool :=
  F.toList.map (fun A => decide (i ∈ A))

def legal (p : ℕ) (C : Circuit) : Prop :=
  (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack p C ∧ C.output < p + C.size

theorem legal_ok {p : ℕ} {C : Circuit} (h : legal p C) : ok p C.gates := by
  intro j hj
  have hg := h.1 _ (List.getElem_mem hj)
  have hr := h.2.1 j hj
  have : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
    unfold PEqualNP.MetaComplexity.NestedCover.gateAt
    exact List.getD_eq_getElem _ _ hj
  rw [this] at hr
  exact ⟨hg.1, hg.2, hr⟩

theorem ok_legal {p : ℕ} {gs : List Gate} {o : ℕ} (h : ok p gs) (ho : o < p + gs.length) :
    legal p ⟨gs, o⟩ := by
  refine ⟨fun g hg => ?_, fun j hj => ?_, ho⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    exact ⟨(h j hj).1, (h j hj).2.1⟩
  · have : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, o⟩ j = gs[j] := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      exact List.getD_eq_getElem _ _ hj
    rw [this]
    exact (h j hj).2.2

theorem eval_eq (C : Circuit) (x : List Bool) :
    C.eval x = (C.gates.foldl step x).getD C.output false := rfl

theorem inp_getD {k : ℕ} (F : Finset (Finset (Fin k))) (i : Fin k) (a : ℕ) :
    (inp F i).getD a false = decide (i ∈ F.toList.getD a ∅) := by
  unfold inp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases F.toList[a]? <;> simp

theorem inp_len {k : ℕ} (F : Finset (Finset (Fin k))) (i : Fin k) : (inp F i).length = F.card := by
  simp [inp]

def cov {k : ℕ} (F : Finset (Finset (Fin k))) (U : Finset (Fin k))
    (S : Finset (Finset (Fin k))) : Prop :=
  S ⊆ F ∧ (∀ X ∈ S, X ⊆ U) ∧ ∀ u ∈ U, ∃ X ∈ S, u ∈ X

noncomputable def kc {k : ℕ} (F : Finset (Finset (Fin k))) (U : Finset (Fin k)) : ℕ :=
  sInf {c | ∃ S, cov F U S ∧ S.card = c}

theorem kc_le {k : ℕ} {F : Finset (Finset (Fin k))} {U : Finset (Fin k)}
    {S : Finset (Finset (Fin k))} (h : cov F U S) : kc F U ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

theorem kc_spec {k : ℕ} {F : Finset (Finset (Fin k))} (hF : ∀ i : Fin k, {i} ∈ F)
    (U : Finset (Fin k)) : ∃ S, cov F U S ∧ S.card = kc F U := by
  classical
  have : ({c | ∃ S, cov F U S ∧ S.card = c} : Set ℕ).Nonempty := by
    refine ⟨_, U.image (fun i => ({i} : Finset (Fin k))), ⟨?_, ?_, ?_⟩, rfl⟩
    · intro X hX
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hX
      exact hF i
    · intro X hX
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hX
      simpa using hi
    · intro u hu
      exact ⟨{u}, Finset.mem_image_of_mem _ hu, by simp⟩
  exact Nat.sInf_mem this

theorem lower {k : ℕ} (F : Finset (Finset (Fin k))) (P : Circuit) (hP : legal F.card P)
    (U : Finset (Fin k)) (hU : ∀ i, P.eval (inp F i) = decide (i ∈ U)) :
    kc F U ≤ P.size + 1 := by
  classical
  obtain ⟨T0, hT0, hc, he⟩ := supp F.card P.gates (legal_ok hP) {P.output}
  let S := T0.image (fun a => F.toList.getD a ∅)
  have hcov : cov F U S := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hX
      have hal : a < F.toList.length := by simpa using hT0 a ha
      rw [List.getD_eq_getElem _ _ hal]
      exact Finset.mem_toList.1 (List.getElem_mem hal)
    · intro X hX u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hX
      have h1 : P.eval (inp F u) = true := by
        rw [eval_eq]
        have := (he (inp F u) (inp_len F u)).2 ⟨a, ha, by rw [inp_getD]; simpa using hu⟩
        simpa using this
      rw [hU] at h1
      simpa using h1
    · intro u hu
      have h1 : P.eval (inp F u) = true := by rw [hU]; simpa using hu
      rw [eval_eq] at h1
      obtain ⟨a, ha, hv⟩ := (he (inp F u) (inp_len F u)).1 ⟨_, Finset.mem_singleton_self _, h1⟩
      rw [inp_getD] at hv
      exact ⟨_, Finset.mem_image_of_mem _ ha, by simpa using hv⟩
  have := kc_le hcov
  have : S.card ≤ T0.card := Finset.card_image_le
  simp at hc
  unfold Circuit.size
  omega

theorem upper {k : ℕ} (F : Finset (Finset (Fin k))) (hF : ∀ i : Fin k, {i} ∈ F)
    (U : Finset (Fin k)) (hU : U.Nonempty) :
    ∃ P : Circuit, legal F.card P ∧ P.size + 1 ≤ kc F U ∧
      ∀ i, P.eval (inp F i) = decide (i ∈ U) := by
  classical
  obtain ⟨S, ⟨hSF, hSU, hUS⟩, hSc⟩ := kc_spec hF U
  let T0 := S.image (fun A => F.toList.idxOf A)
  have hmem : ∀ A ∈ S, A ∈ F.toList := fun A hA => Finset.mem_toList.2 (hSF hA)
  have hidx : ∀ A ∈ S, F.toList.idxOf A < F.toList.length :=
    fun A hA => List.idxOf_lt_length_of_mem (hmem A hA)
  have hget : ∀ A ∈ S, F.toList.getD (F.toList.idxOf A) ∅ = A := by
    intro A hA
    rw [List.getD_eq_getElem _ _ (hidx A hA)]
    exact List.getElem_idxOf (hidx A hA)
  obtain ⟨u, hu⟩ := hU
  obtain ⟨X, hX, -⟩ := hUS u hu
  have hne : T0.Nonempty := ⟨_, Finset.mem_image_of_mem _ hX⟩
  have hT : ∀ a ∈ T0, a < F.card := by
    intro a ha
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
    simpa using hidx A hA
  obtain ⟨gs, o, hok, hl, ho, he⟩ := build F.card T0 hne hT
  refine ⟨⟨gs, o⟩, ok_legal hok ho, ?_, ?_⟩
  · have : T0.card ≤ S.card := Finset.card_image_le
    show gs.length + 1 ≤ kc F U
    omega
  · intro i
    rw [eval_eq]
    have := he (inp F i) (inp_len F i)
    apply Bool.eq_iff_iff.2
    rw [this]
    simp only [decide_eq_true_iff]
    constructor
    · rintro ⟨a, ha, hv⟩
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
      rw [inp_getD, hget A hA] at hv
      exact hSU A hA (by simpa using hv)
    · intro hi
      obtain ⟨A, hA, hiA⟩ := hUS i hi
      refine ⟨_, Finset.mem_image_of_mem _ hA, ?_⟩
      rw [inp_getD, hget A hA]
      simpa using hiA

theorem anti {k : ℕ} {F : Finset (Finset (Fin k))} {U : Finset (Fin k)}
    {S : Finset (Finset (Fin k))} (hS : cov F U S) (hc : S.card = kc F U) :
    ∀ X ∈ S, ∀ Y ∈ S, X ⊆ Y → X = Y := by
  classical
  intro X hX Y hY hXY
  by_contra hne
  have hcov : cov F U (S.erase X) := by
    refine ⟨(Finset.erase_subset _ _).trans hS.1, fun Z hZ => hS.2.1 Z (Finset.mem_of_mem_erase hZ), ?_⟩
    intro u hu
    obtain ⟨Z, hZ, huZ⟩ := hS.2.2 u hu
    by_cases hZX : Z = X
    · subst hZX
      exact ⟨Y, Finset.mem_erase.2 ⟨Ne.symm hne, hY⟩, hXY huZ⟩
    · exact ⟨Z, Finset.mem_erase.2 ⟨hZX, hZ⟩, huZ⟩
  have := kc_le hcov
  have := Finset.card_erase_of_mem hX
  have := Finset.card_pos.2 ⟨X, hX⟩
  omega

theorem kc_sub {k : ℕ} {F : Finset (Finset (Fin k))} (hF : ∀ i : Fin k, {i} ∈ F)
    (hlam : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) (U U' : Finset (Fin k)) :
    kc F (U ∪ U') + kc F (U ∩ U') ≤ kc F U + kc F U' := by
  classical
  obtain ⟨S, hS, hSc⟩ := kc_spec hF U
  obtain ⟨S', hS', hSc'⟩ := kc_spec hF U'
  have ha := anti hS hSc
  have ha' := anti hS' hSc'
  let Cu := S.filter (fun X => ¬∃ Y ∈ S', X ⊂ Y) ∪ S'.filter (fun X => ¬∃ Y ∈ S, X ⊆ Y)
  let Ci := S.filter (fun X => ∃ Y ∈ S', X ⊂ Y) ∪ S'.filter (fun X => ∃ Y ∈ S, X ⊆ Y)
  have hu : cov F (U ∪ U') Cu := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      rcases Finset.mem_union.1 hX with h | h
      · exact hS.1 (Finset.mem_filter.1 h).1
      · exact hS'.1 (Finset.mem_filter.1 h).1
    · intro X hX
      rcases Finset.mem_union.1 hX with h | h
      · exact (hS.2.1 X (Finset.mem_filter.1 h).1).trans Finset.subset_union_left
      · exact (hS'.2.1 X (Finset.mem_filter.1 h).1).trans Finset.subset_union_right
    · intro u hu
      rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨X, hX, huX⟩ := hS.2.2 u hu
        by_cases hc : ∃ Y ∈ S', X ⊂ Y
        · obtain ⟨Y, hY, hXY⟩ := hc
          refine ⟨Y, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hY, ?_⟩), hXY.1 huX⟩
          rintro ⟨Z, hZ, hYZ⟩
          have := ha X hX Z hZ (hXY.1.trans hYZ)
          subst this
          exact hXY.2 hYZ
        · exact ⟨X, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hX, hc⟩), huX⟩
      · obtain ⟨X, hX, huX⟩ := hS'.2.2 u hu
        by_cases hc : ∃ Y ∈ S, X ⊆ Y
        · obtain ⟨Y, hY, hXY⟩ := hc
          refine ⟨Y, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hY, ?_⟩), hXY huX⟩
          rintro ⟨Z, hZ, hYZ⟩
          have := ha' X hX Z hZ (hXY.trans hYZ.1)
          subst this
          exact hYZ.2 hXY
        · exact ⟨X, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hX, hc⟩), huX⟩
  have hi : cov F (U ∩ U') Ci := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      rcases Finset.mem_union.1 hX with h | h
      · exact hS.1 (Finset.mem_filter.1 h).1
      · exact hS'.1 (Finset.mem_filter.1 h).1
    · intro X hX
      rcases Finset.mem_union.1 hX with h | h
      · obtain ⟨hX, Y, hY, hXY⟩ := Finset.mem_filter.1 h
        exact Finset.subset_inter (hS.2.1 X hX) (hXY.1.trans (hS'.2.1 Y hY))
      · obtain ⟨hX, Y, hY, hXY⟩ := Finset.mem_filter.1 h
        exact Finset.subset_inter (hXY.trans (hS.2.1 Y hY)) (hS'.2.1 X hX)
    · intro u hu
      obtain ⟨X, hX, huX⟩ := hS.2.2 u (Finset.mem_inter.1 hu).1
      obtain ⟨X', hX', huX'⟩ := hS'.2.2 u (Finset.mem_inter.1 hu).2
      by_cases h : X' ⊆ X
      · exact ⟨X', Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hX', X, hX, h⟩), huX'⟩
      · rcases hlam X (hS.1 hX) X' (hS'.1 hX') with h1 | h1 | h1
        · exact ⟨X, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hX, X', hX', ⟨h1, h⟩⟩), huX⟩
        · exact absurd h1 h
        · exact absurd (Finset.disjoint_left.1 h1 huX) (by simpa using huX')
  have c1 := kc_le hu
  have c2 := kc_le hi
  have c3 : Cu.card ≤ (S.filter (fun X => ¬∃ Y ∈ S', X ⊂ Y)).card +
    (S'.filter (fun X => ¬∃ Y ∈ S, X ⊆ Y)).card := Finset.card_union_le _ _
  have c4 : Ci.card ≤ (S.filter (fun X => ∃ Y ∈ S', X ⊂ Y)).card +
    (S'.filter (fun X => ∃ Y ∈ S, X ⊆ Y)).card := Finset.card_union_le _ _
  have c5 := Finset.card_filter_add_card_filter_not (s := S) (fun X => ∃ Y ∈ S', X ⊂ Y)
  have c6 := Finset.card_filter_add_card_filter_not (s := S') (fun X => ∃ Y ∈ S, X ⊆ Y)
  omega

section comb

variable {α : Type} [Fintype α] [DecidableEq α]

def cnt (M : List (Finset α)) (a : α) : ℕ := M.countP (fun S => decide (a ∈ S))

def lev (M : List (Finset α)) (t : ℕ) : Finset α := Finset.univ.filter (fun a => t ≤ cnt M a)

theorem mem_lev (M : List (Finset α)) (t : ℕ) (a : α) : a ∈ lev M t ↔ t ≤ cnt M a := by
  simp [lev]
theorem cnt_cons (S : Finset α) (M : List (Finset α)) (a : α) :
    cnt (S :: M) a = cnt M a + if a ∈ S then 1 else 0 := by
  simp [cnt, List.countP_cons]
theorem lev_cons (S : Finset α) (M : List (Finset α)) (t : ℕ) :
    lev (S :: M) (t + 1) = lev M (t + 1) ∪ (lev M t ∩ S) := by
  ext a
  rw [Finset.mem_union, Finset.mem_inter, mem_lev, mem_lev, mem_lev, cnt_cons]
  by_cases h : a ∈ S <;> simp [h] <;> omega
theorem lev_zero (M : List (Finset α)) : lev M 0 = Finset.univ := by
  ext a; rw [mem_lev]; simp

theorem lev_big (M : List (Finset α)) : lev M (M.length + 1) = ∅ := by
  ext a
  have := List.countP_le_length (p := fun S => decide (a ∈ S)) (l := M)
  rw [mem_lev]
  simp only [Finset.notMem_empty, iff_false, cnt]
  omega
theorem lev_succ_sub (M : List (Finset α)) (t : ℕ) : lev M (t + 1) ⊆ lev M t := by
  intro a; rw [mem_lev, mem_lev]; omega

theorem tele (K : Finset α → ℕ) (hK : ∀ A B, K (A ∪ B) + K (A ∩ B) ≤ K A + K B)
    (S : Finset α) (M : List (Finset α)) (j : ℕ) :
    ∑ t ∈ Finset.range j, K (lev (S :: M) (t + 1)) + K (lev M j ∩ S) ≤
      ∑ t ∈ Finset.range j, K (lev M (t + 1)) + K S := by
  induction j with
  | zero => simp [lev_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, lev_cons]
    have h1 := hK (lev M (j + 1)) (lev M j ∩ S)
    have h2 : lev M (j + 1) ∩ (lev M j ∩ S) = lev M (j + 1) ∩ S := by
      rw [← Finset.inter_assoc, Finset.inter_eq_left.2 (lev_succ_sub M j)]
    rw [h2] at h1
    omega

theorem sort (K : Finset α → ℕ) (hK : ∀ A B, K (A ∪ B) + K (A ∩ B) ≤ K A + K B)
    (M : List (Finset α)) :
    ∑ t ∈ Finset.range M.length, K (lev M (t + 1)) ≤ (M.map K).sum := by
  induction M with
  | nil => simp
  | cons S M ih =>
    have := tele K hK S M (M.length + 1)
    rw [Finset.sum_range_succ (fun t => K (lev M (t + 1))), lev_big, Finset.empty_inter] at this
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem sum_lt (K : Finset α → ℕ) (opt : ℕ) (M : List (Finset α)) (h : ∀ S ∈ M, K S < opt) :
    (M.map K).sum + M.length ≤ M.length * opt := by
  induction M with
  | nil => simp
  | cons S M ih =>
    have h1 := h S (by simp)
    have h2 := ih (fun T hT => h T (by simp [hT]))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem ex_lt {M : List (Finset α)} {x y : α} (h : cnt M y < cnt M x) :
    ∃ S ∈ M, x ∈ S ∧ y ∉ S := by
  by_contra hc
  push Not at hc
  have : cnt M x ≤ cnt M y :=
    List.countP_mono_left (fun S hS hx => by simpa using hc S hS (by simpa using hx))
  omega

theorem ex_pos {M : List (Finset α)} {x : α} (h : 0 < cnt M x) : ∃ S ∈ M, x ∈ S := by
  obtain ⟨S, hS, h⟩ := List.countP_pos_iff.1 h
  exact ⟨S, hS, by simpa using h⟩

theorem ex_lt_len {M : List (Finset α)} {x : α} (h : cnt M x < M.length) : ∃ S ∈ M, x ∉ S := by
  by_contra hc
  push Not at hc
  have := (List.countP_eq_length (p := fun S => decide (x ∈ S)) (l := M)).2
    (fun S hS => by simpa using hc S hS)
  unfold cnt at h
  omega

theorem lev_con (g : Bool → Bool → Bool)
    (hg : ∀ a a' b b', a ≤ a' → b' ≤ b → g a b ≤ g a' b')
    (tv : Bool) (x y : α) (M : List (Finset α))
    (hM : ∀ S ∈ M, g (decide (x ∈ S)) (decide (y ∈ S)) = tv) (t : ℕ) (ht1 : 1 ≤ t)
    (ht2 : t ≤ M.length) :
    g (decide (x ∈ lev M t)) (decide (y ∈ lev M t)) = tv := by
  have hx : (x ∈ lev M t) ↔ t ≤ cnt M x := mem_lev M t x
  have hy : (y ∈ lev M t) ↔ t ≤ cnt M y := mem_lev M t y
  have s1 : g false true ≤ g true true := hg _ _ _ _ (by decide) (by decide)
  have s2 : g true true ≤ g true false := hg _ _ _ _ (by decide) (by decide)
  have s3 : g false true ≤ g false false := hg _ _ _ _ (by decide) (by decide)
  have s4 : g false false ≤ g true false := hg _ _ _ _ (by decide) (by decide)
  simp only [hx, hy]
  by_cases ha : t ≤ cnt M x <;> by_cases hb : t ≤ cnt M y <;> simp only [ha, hb, decide_true,
    decide_false]
  · obtain ⟨S1, hS1, hx1⟩ := ex_pos (M := M) (x := x) (by omega)
    obtain ⟨S2, hS2, hy2⟩ := ex_pos (M := M) (x := y) (by omega)
    have e1 := hM S1 hS1
    have e2 := hM S2 hS2
    simp only [hx1, hy2, decide_true] at e1 e2
    by_cases hy1 : y ∈ S1
    · simpa [hy1] using e1
    by_cases hx2 : x ∈ S2
    · simpa [hx2] using e2
    simp only [hy1, hx2, decide_false] at e1 e2
    rw [e1] at s2; rw [e2] at s1
    exact le_antisymm s2 s1
  · obtain ⟨S, hS, h1, h2⟩ := ex_lt (M := M) (x := x) (y := y) (by omega)
    simpa [h1, h2] using hM S hS
  · obtain ⟨S, hS, h1, h2⟩ := ex_lt (M := M) (x := y) (y := x) (by omega)
    simpa [h1, h2] using hM S hS
  · obtain ⟨S1, hS1, hx1⟩ := ex_lt_len (M := M) (x := x) (by omega)
    obtain ⟨S2, hS2, hy2⟩ := ex_lt_len (M := M) (x := y) (by omega)
    have e1 := hM S1 hS1
    have e2 := hM S2 hS2
    simp only [hx1, hy2, decide_false] at e1 e2
    by_cases hy1 : y ∈ S1
    · by_cases hx2 : x ∈ S2
      · simp only [hy1, hx2, decide_true] at e1 e2
        rw [e1] at s3; rw [e2] at s4
        exact le_antisymm s4 s3
      · simpa [hx2] using e2
    · simpa [hy1] using e1

theorem rel {ι : Type} [Fintype ι] (P : Finset (Finset α)) (v : Finset α → ι → ℤ)
    (hinj : Set.InjOn v P) (hcard : Fintype.card ι + 1 < P.card) :
    ∃ c : Finset α → ℤ, (∑ S ∈ P, c S = 0) ∧ (∀ i, ∑ S ∈ P, c S * v S i = 0) ∧
      ∃ S ∈ P, c S ≠ 0 := by
  classical
  have hc : Module.finrank ℤ (ι → ℤ) + 1 < (P.image v).card := by
    rw [Module.finrank_fintype_fun_eq_card, Finset.card_image_of_injOn hinj]; exact hcard
  obtain ⟨f, h1, h2, x, hx, hfx⟩ :=
    Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card hc
  refine ⟨fun S => f (v S), ?_, ?_, ?_⟩
  · rw [Finset.sum_image hinj] at h2; exact h2
  · intro i
    rw [Finset.sum_image hinj] at h1
    have := congrFun h1 i
    simpa [Finset.sum_apply] using this
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨S, hS, hfx⟩

theorem core (K : Finset α → ℕ) (hK : ∀ A B, K (A ∪ B) + K (A ∩ B) ≤ K A + K B)
    (a0 b0 : α) (hab : a0 ≠ b0) {β : Type} (W : Finset β) (con : β → Finset α → Prop)
    (hcon : ∀ w (M : List (Finset α)), (∀ S ∈ M, con w S) → ∀ t, 1 ≤ t → t ≤ M.length →
      con w (lev M t))
    (opt : ℕ) (S0 : Finset α) (h0a : a0 ∈ S0) (h0b : b0 ∉ S0) (h0 : ∀ w ∈ W, con w S0)
    (hQ : ∀ S, a0 ∈ S → b0 ∉ S → (∀ w ∈ W, con w S) → opt ≤ K S)
    (hmin : ∀ w ∈ W, ∃ S, a0 ∈ S ∧ b0 ∉ S ∧ (∀ v ∈ W, v ≠ w → con v S) ∧ K S < opt) :
    W.card + 2 ≤ Fintype.card α := by
  classical
  by_contra hlt
  push Not at hlt
  choose! pw hpa hpb hpc hpK using hmin
  have hviol : ∀ w ∈ W, ¬ con w (pw w) := by
    intro w hw hc
    have := hQ (pw w) (hpa w hw) (hpb w hw) (fun v hv => by
      by_cases hvw : v = w
      · subst hvw; exact hc
      · exact hpc w hw v hv hvw)
    have := hpK w hw
    omega
  have hinjW : Set.InjOn pw W := by
    intro w hw w' hw' he
    by_contra hne
    have := hpc w hw w' hw' (Ne.symm hne)
    rw [he] at this
    exact hviol w' hw' this
  have h0n : S0 ∉ W.image pw := by
    intro h
    obtain ⟨w, hw, he⟩ := Finset.mem_image.1 h
    have := h0 w hw
    rw [← he] at this
    exact hviol w hw this
  let P := insert S0 (W.image pw)
  have hPc : P.card = W.card + 1 := by
    rw [Finset.card_insert_of_notMem h0n, Finset.card_image_of_injOn hinjW]
  have hPa : ∀ S ∈ P, a0 ∈ S ∧ b0 ∉ S := by
    intro S hS
    rcases Finset.mem_insert.1 hS with rfl | hS
    · exact ⟨h0a, h0b⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hS
      exact ⟨hpa w hw, hpb w hw⟩
  have cheapP : ∀ S ∈ P, S ≠ S0 → K S < opt := by
    intro S hS hne
    rcases Finset.mem_insert.1 hS with h | hS
    · exact absurd h hne
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hS
      exact hpK w hw
  let v : Finset α → {a : α // a ≠ a0 ∧ a ≠ b0} → ℤ := fun S i => if i.1 ∈ S then 1 else 0
  have hinj : Set.InjOn v P := by
    intro S hS S' hS' he
    ext a
    by_cases ha : a = a0
    · subst ha; simp [(hPa S hS).1, (hPa S' hS').1]
    by_cases hb : a = b0
    · subst hb; simp [(hPa S hS).2, (hPa S' hS').2]
    have := congrFun he ⟨a, ha, hb⟩
    simp only [v] at this
    split_ifs at this with h1 h2 h2 <;> simp_all
  have hι : Fintype.card {a : α // a ≠ a0 ∧ a ≠ b0} + 2 = Fintype.card α := by
    have e1 : Fintype.card {a : α // a ≠ a0 ∧ a ≠ b0} =
        (Finset.univ.filter (fun a : α => a ≠ a0 ∧ a ≠ b0)).card := Fintype.card_subtype _
    have e2 : (Finset.univ.filter (fun a : α => a ≠ a0 ∧ a ≠ b0)) =
        (Finset.univ.erase a0).erase b0 := by
      ext a; simp [and_comm]
    have e3 : ({a0, b0} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
    rw [Finset.card_pair hab] at e3
    rw [e1, e2, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨c, hc0, hc1, S1, hS1, hcS1⟩ := rel P v hinj (by omega)
  have hrel : ∀ a : α, ∑ S ∈ P, c S * (if a ∈ S then 1 else 0) = 0 := by
    intro a
    by_cases ha : a = a0
    · subst ha
      rw [← hc0]; apply Finset.sum_congr rfl; intro S hS; simp [(hPa S hS).1]
    by_cases hb : a = b0
    · subst hb
      apply Finset.sum_eq_zero; intro S hS; simp [(hPa S hS).2]
    exact hc1 ⟨a, ha, hb⟩
  let Mp : List (Finset α) := P.toList.flatMap (fun S => List.replicate (c S).toNat S)
  let Mn : List (Finset α) := P.toList.flatMap (fun S => List.replicate (-c S).toNat S)
  have hcntp : ∀ a, (cnt Mp a : ℤ) = ∑ S ∈ P, ((c S).toNat : ℤ) * (if a ∈ S then 1 else 0) := by
    intro a
    simp only [cnt, Mp, List.countP_flatMap, Function.comp_def, List.countP_replicate]
    rw [Finset.sum_map_toList]
    push_cast
    apply Finset.sum_congr rfl; intro S _; by_cases h : a ∈ S <;> simp [h]
  have hcntn : ∀ a, (cnt Mn a : ℤ) = ∑ S ∈ P, ((-c S).toNat : ℤ) * (if a ∈ S then 1 else 0) := by
    intro a
    simp only [cnt, Mn, List.countP_flatMap, Function.comp_def, List.countP_replicate]
    rw [Finset.sum_map_toList]
    push_cast
    apply Finset.sum_congr rfl; intro S _; by_cases h : a ∈ S <;> simp [h]
  have hcnt : ∀ a, cnt Mp a = cnt Mn a := by
    intro a
    have : (cnt Mp a : ℤ) - cnt Mn a = 0 := by
      rw [hcntp, hcntn, ← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl (fun S _ => ?_)).trans (hrel a)
      rw [← sub_mul, Int.toNat_sub_toNat_neg]
    omega
  have hlev : lev Mp = lev Mn := by
    funext t; ext a; rw [mem_lev, mem_lev, hcnt]
  have hmemp : ∀ S ∈ Mp, S ∈ P ∧ 0 < c S := by
    intro S hS
    obtain ⟨T, hT, hST⟩ := List.mem_flatMap.1 hS
    obtain ⟨hn, rfl⟩ := List.mem_replicate.1 hST
    exact ⟨Finset.mem_toList.1 hT, by omega⟩
  have hmemn : ∀ S ∈ Mn, S ∈ P ∧ c S < 0 := by
    intro S hS
    obtain ⟨T, hT, hST⟩ := List.mem_flatMap.1 hS
    obtain ⟨hn, rfl⟩ := List.mem_replicate.1 hST
    exact ⟨Finset.mem_toList.1 hT, by omega⟩
  have hlenp : cnt Mp a0 = Mp.length :=
    List.countP_eq_length.2 (fun S hS => by simpa using (hPa S (hmemp S hS).1).1)
  have hlenn : cnt Mn a0 = Mn.length :=
    List.countP_eq_length.2 (fun S hS => by simpa using (hPa S (hmemn S hS).1).1)
  have hb0 : cnt Mp b0 = 0 :=
    List.countP_eq_zero.2 (fun S hS => by simpa using (hPa S (hmemp S hS).1).2)
  have hNn : Mn.length = Mp.length := by rw [← hlenp, ← hlenn, hcnt]
  have hN : 0 < Mp.length := by
    rcases lt_or_gt_of_ne hcS1 with h | h
    · rw [← hNn]
      exact List.length_pos_of_mem (List.mem_flatMap.2 ⟨S1, Finset.mem_toList.2 hS1,
        List.mem_replicate.2 ⟨by omega, rfl⟩⟩)
    · exact List.length_pos_of_mem (List.mem_flatMap.2 ⟨S1, Finset.mem_toList.2 hS1,
        List.mem_replicate.2 ⟨by omega, rfl⟩⟩)
  have hM : ∃ M : List (Finset α), M.length = Mp.length ∧ lev M = lev Mp ∧
      ∀ S ∈ M, K S < opt := by
    by_cases hS0 : 0 < c S0
    · refine ⟨Mn, hNn, hlev.symm, fun S hS => ?_⟩
      obtain ⟨hSP, hcS⟩ := hmemn S hS
      exact cheapP S hSP (by rintro rfl; omega)
    · refine ⟨Mp, rfl, rfl, fun S hS => ?_⟩
      obtain ⟨hSP, hcS⟩ := hmemp S hS
      exact cheapP S hSP (by rintro rfl; omega)
  obtain ⟨M, hML, hMl, hMK⟩ := hM
  have hs1 := sort K hK M
  have hs2 := sum_lt K opt M hMK
  have hex : ∃ t ∈ Finset.range Mp.length, K (lev M (t + 1)) < opt := by
    by_contra hc
    push Not at hc
    have : ∑ t ∈ Finset.range Mp.length, opt ≤ ∑ t ∈ Finset.range Mp.length, K (lev M (t + 1)) :=
      Finset.sum_le_sum hc
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    rw [hML] at hs1 hs2
    have : 0 < Mp.length := hN
    nlinarith
  obtain ⟨t, ht, hKt⟩ := hex
  rw [Finset.mem_range] at ht
  rw [hMl] at hKt
  have hcon' : ∀ w ∈ W, con w (lev Mp (t + 1)) := by
    intro w hw
    have hside : ∀ S ∈ P, S ≠ pw w → con w S := by
      intro S hS hne
      rcases Finset.mem_insert.1 hS with rfl | hS
      · exact h0 w hw
      · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hS
        exact hpc v' hv' w hw (by rintro rfl; exact hne rfl)
    by_cases hw0 : 0 < c (pw w)
    · rw [hlev]
      refine hcon w Mn (fun S hS => ?_) (t + 1) (by omega) (by omega)
      obtain ⟨hSP, hcS⟩ := hmemn S hS
      exact hside S hSP (by rintro rfl; omega)
    · refine hcon w Mp (fun S hS => ?_) (t + 1) (by omega) (by omega)
      obtain ⟨hSP, hcS⟩ := hmemp S hS
      exact hside S hSP (by rintro rfl; omega)
  have ha0 : a0 ∈ lev Mp (t + 1) := by rw [mem_lev]; omega
  have hb0' : b0 ∉ lev Mp (t + 1) := by rw [mem_lev, hb0]; omega
  have := hQ _ ha0 hb0' hcon'
  omega

end comb

def decU {m n : ℕ} (S : Finset (Fin m ⊕ Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => Sum.inl i ∈ S)

def decV {m n : ℕ} (S : Finset (Fin m ⊕ Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => Sum.inr j ∉ S)

def enc {m n : ℕ} (U : Finset (Fin m)) (V : Finset (Fin n)) : Finset (Fin m ⊕ Fin n) :=
  Finset.univ.filter (fun a => Sum.elim (fun i => decide (i ∈ U)) (fun j => decide (j ∉ V)) a = true)

theorem decU_enc {m n : ℕ} (U : Finset (Fin m)) (V : Finset (Fin n)) : decU (enc U V) = U := by
  ext i; simp [decU, enc]

theorem decV_enc {m n : ℕ} (U : Finset (Fin m)) (V : Finset (Fin n)) : decV (enc U V) = V := by
  ext j; simp [decV, enc]

def fitsD {m n : ℕ} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)) (s : Nat) : Prop :=
  ∃ P Q : Circuit,
    legal F.card P ∧ legal G.card Q ∧ P.size + Q.size ≤ s ∧
    P.eval (inp F r) = true ∧ Q.eval (inp G c) = true ∧
    ∀ e ∈ D, h e (P.eval (inp F e.1)) (Q.eval (inp G e.2)) = t e

def con {m n : ℕ} (h : Fin m × Fin n → Bool → Bool → Bool) (t : Fin m × Fin n → Bool)
    (e : Fin m × Fin n) (S : Finset (Fin m ⊕ Fin n)) : Prop :=
  h e (decide (Sum.inl e.1 ∈ S)) (decide (Sum.inr e.2 ∉ S)) = t e

noncomputable def KK {m n : ℕ} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (S : Finset (Fin m ⊕ Fin n)) : ℕ :=
  kc F (decU S) + kc G (decV S)

theorem bridge {m n : ℕ} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (hF : ∀ i : Fin m, {i} ∈ F) (hG : ∀ j : Fin n, {j} ∈ G)
    (r : Fin m) (c : Fin n) (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)) (s : Nat) :
    fitsD F G r c h t D s ↔ ∃ S, Sum.inl r ∈ S ∧ Sum.inr c ∉ S ∧ (∀ e ∈ D, con h t e S) ∧
      KK F G S ≤ s + 2 := by
  constructor
  · rintro ⟨P, Q, hP, hQ, hs, hr, hc, hD⟩
    let U := Finset.univ.filter (fun i => P.eval (inp F i) = true)
    let V := Finset.univ.filter (fun j => Q.eval (inp G j) = true)
    have hU : ∀ i, P.eval (inp F i) = decide (i ∈ U) := by intro i; simp [U]
    have hV : ∀ j, Q.eval (inp G j) = decide (j ∈ V) := by intro j; simp [V]
    refine ⟨enc U V, ?_, ?_, ?_, ?_⟩
    · simp [enc, U, hr]
    · simp [enc, V, hc]
    · intro e he
      have := hD e he
      rw [hU, hV] at this
      unfold con
      simpa [enc] using this
    · unfold KK
      rw [decU_enc, decV_enc]
      have := lower F P hP U hU
      have := lower G Q hQ V hV
      unfold Circuit.size at *
      omega
  · rintro ⟨S, hr, hc, hD, hK⟩
    obtain ⟨P, hP, hPs, hPe⟩ := upper F hF (decU S) ⟨r, by simp [decU, hr]⟩
    obtain ⟨Q, hQ, hQs, hQe⟩ := upper G hG (decV S) ⟨c, by simp [decV, hc]⟩
    refine ⟨P, Q, hP, hQ, ?_, ?_, ?_, ?_⟩
    · unfold KK at hK; omega
    · rw [hPe]; simpa [decU] using hr
    · rw [hQe]; simpa [decV] using hc
    · intro e he
      rw [hPe, hQe]
      have := hD e he
      unfold con at this
      simpa [decU, decV] using this

theorem KK_sub {m n : ℕ} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (hF : ∀ i : Fin m, {i} ∈ F) (hG : ∀ j : Fin n, {j} ∈ G)
    (lF : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (lG : ∀ A ∈ G, ∀ B ∈ G, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) (A B : Finset (Fin m ⊕ Fin n)) :
    KK F G (A ∪ B) + KK F G (A ∩ B) ≤ KK F G A + KK F G B := by
  have e1 : decU (A ∪ B) = decU A ∪ decU B := by ext i; simp [decU]
  have e2 : decU (A ∩ B) = decU A ∩ decU B := by ext i; simp [decU]
  have e3 : decV (A ∪ B) = decV A ∩ decV B := by ext i; simp [decV]
  have e4 : decV (A ∩ B) = decV A ∪ decV B := by ext i; simp [decV]; tauto
  have := kc_sub hF lF (decU A) (decU B)
  have := kc_sub hG lG (decV A) (decV B)
  unfold KK
  rw [e1, e2, e3, e4]
  omega

theorem con_lev {m n : ℕ} (h : Fin m × Fin n → Bool → Bool → Bool) (t : Fin m × Fin n → Bool)
    (hm : ∀ (e : Fin m × Fin n) (a a' b b' : Bool), a ≤ a' → b ≤ b' → h e a b ≤ h e a' b')
    (e : Fin m × Fin n) (M : List (Finset (Fin m ⊕ Fin n))) (hM : ∀ S ∈ M, con h t e S)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ M.length) : con h t e (lev M k) := by
  have := lev_con (fun a b => h e a (!b))
    (fun a a' b b' ha hb => hm e a a' (!b) (!b') ha (by cases b <;> cases b' <;> simp_all))
    (t e) (Sum.inl e.1) (Sum.inr e.2) M (fun S hS => by
      have := hM S hS; unfold con at this; simpa using this) k hk1 hk2
  unfold con
  simpa using this

theorem part1 (m n : Nat) (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n))
    (hF : (∀ A ∈ F, A.Nonempty) ∧ (∀ i : Fin m, {i} ∈ F) ∧
      ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hG : (∀ A ∈ G, A.Nonempty) ∧ (∀ i : Fin n, {i} ∈ G) ∧
      ∀ A ∈ G, ∀ B ∈ G, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hm : ∀ (e : Fin m × Fin n) (a a' b b' : Bool), a ≤ a' → b ≤ b' → h e a b ≤ h e a' b')
    (hex : ∃ s : Nat, fitsD F G r c h t D s) :
    ∃ W ⊆ D, W.card ≤ m + n - 2 ∧ ∀ s : Nat, fitsD F G r c h t W s ↔ fitsD F G r c h t D s := by
  classical
  obtain ⟨-, hF2, hF3⟩ := hF
  obtain ⟨-, hG2, hG3⟩ := hG
  obtain ⟨s0, hs0⟩ := hex
  obtain ⟨S1, hS1a, hS1b, hS1c, -⟩ := (bridge F G hF2 hG2 r c h t D s0).1 hs0
  obtain ⟨S0, hS0mem, hS0min⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun S => Sum.inl r ∈ S ∧ Sum.inr c ∉ S ∧ ∀ e ∈ D, con h t e S)) (KK F G)
    ⟨S1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS1a, hS1b, hS1c⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS0mem hS0min
  obtain ⟨h0a, h0b, h0c⟩ := hS0mem
  let fam := D.powerset.filter (fun W => ∀ S, Sum.inl r ∈ S → Sum.inr c ∉ S →
    (∀ e ∈ W, con h t e S) → KK F G S0 ≤ KK F G S)
  have hDf : D ∈ fam := by
    simp only [fam, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨subset_rfl, fun S ha hb hc => hS0min S ⟨ha, hb, hc⟩⟩
  obtain ⟨W, hWmem, hWmin⟩ := Finset.exists_min_image fam Finset.card ⟨D, hDf⟩
  simp only [fam, Finset.mem_filter, Finset.mem_powerset] at hWmem hWmin
  obtain ⟨hWD, hWQ⟩ := hWmem
  have hcard := core (KK F G) (KK_sub F G hF2 hG2 hF3 hG3) (Sum.inl r) (Sum.inr c) Sum.inl_ne_inr
    W (con h t) (fun e M hM k hk1 hk2 => con_lev h t hm e M hM k hk1 hk2) (KK F G S0) S0 h0a h0b
    (fun e he => h0c e (hWD he)) hWQ (by
      intro w hw
      by_contra hne
      push Not at hne
      have := hWmin (W.erase w) ⟨(Finset.erase_subset _ _).trans hWD, fun S ha hb hc =>
        hne S ha hb (fun v hv hvw => hc v (Finset.mem_erase.2 ⟨hvw, hv⟩))⟩
      have := Finset.card_erase_of_mem hw
      have := Finset.card_pos.2 ⟨w, hw⟩
      omega)
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  refine ⟨W, hWD, by omega, fun s => ⟨fun hW => ?_, fun hD => ?_⟩⟩
  · obtain ⟨S, ha, hb, hc, hK⟩ := (bridge F G hF2 hG2 r c h t W s).1 hW
    have := hWQ S ha hb hc
    exact (bridge F G hF2 hG2 r c h t D s).2 ⟨S0, h0a, h0b, h0c, by omega⟩
  · obtain ⟨P, Q, a, b, c', d, e', f⟩ := hD
    exact ⟨P, Q, a, b, c', d, e', fun x hx => f x (hWD hx)⟩

theorem kc_singles (k : ℕ) (U : Finset (Fin k)) :
    kc ((Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k)))) U = U.card := by
  classical
  have hs : ∀ i : Fin k, {i} ∈ (Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k))) :=
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  apply le_antisymm
  · have : cov ((Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k)))) U
        (U.image (fun i => ({i} : Finset (Fin k)))) := by
      refine ⟨fun X hX => ?_, fun X hX => ?_, fun u hu => ⟨{u}, Finset.mem_image_of_mem _ hu, by simp⟩⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hX; exact hs i
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hX; simpa using hi
    have h2 := kc_le this
    rwa [Finset.card_image_of_injective _ Finset.singleton_injective] at h2
  · obtain ⟨S, ⟨hSF, -, hUS⟩, hSc⟩ := kc_spec hs U
    rw [← hSc, ← Finset.card_image_of_injective U Finset.singleton_injective]
    apply Finset.card_le_card
    intro X hX
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨Y, hY, huY⟩ := hUS u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hSF hY)
    rw [Finset.mem_singleton.1 huY]
    exact hY

theorem part2 (m n : Nat) (r : Fin m) (c : Fin n) :
    ∃ (h : Fin m × Fin n → Bool → Bool → Bool) (t : Fin m × Fin n → Bool)
      (D : Finset (Fin m × Fin n)),
      (∀ (e : Fin m × Fin n) (a a' b b' : Bool), a ≤ a' → b ≤ b' → h e a b ≤ h e a' b') ∧
      D.card = m + n - 2 ∧
      fitsD ((Finset.univ : Finset (Fin m)).image (fun i => ({i} : Finset (Fin m))))
        ((Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n)))) r c h t D (m + n - 2) ∧
      ∀ e ∈ D, ∃ s : Nat,
        fitsD ((Finset.univ : Finset (Fin m)).image (fun i => ({i} : Finset (Fin m))))
          ((Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n)))) r c h t (D.erase e) s ∧
        ¬ fitsD ((Finset.univ : Finset (Fin m)).image (fun i => ({i} : Finset (Fin m))))
          ((Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n)))) r c h t D s := by
  classical
  have hsm : ∀ i : Fin m, {i} ∈ (Finset.univ : Finset (Fin m)).image (fun i => ({i} : Finset (Fin m))) :=
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsn : ∀ i : Fin n, {i} ∈ (Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))) :=
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hm0 := r.pos
  have hn0 := c.pos
  let D : Finset (Fin m × Fin n) :=
    (Finset.univ.filter (fun i : Fin m => i ≠ r)).image (fun i => (i, c)) ∪
      (Finset.univ.filter (fun j : Fin n => j ≠ c)).image (fun j => (r, j))
  have hmemD : ∀ e : Fin m × Fin n, e ∈ D ↔ (e.2 = c ∧ e.1 ≠ r) ∨ (e.1 = r ∧ e.2 ≠ c) := by
    rintro ⟨i, j⟩
    simp only [D, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro (⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, ha⟩
      · exact Or.inr ⟨rfl, ha⟩
    · rintro (⟨rfl, ha⟩ | ⟨rfl, ha⟩)
      · exact Or.inl ⟨i, ha, rfl, rfl⟩
      · exact Or.inr ⟨j, ha, rfl, rfl⟩
  have hconE : ∀ (U : Finset (Fin m)) (V : Finset (Fin n)) (e : Fin m × Fin n),
      con (fun e a b => if e.2 = c then a else b) (fun _ => true) e (enc U V) ↔
        (e.2 = c → e.1 ∈ U) ∧ (e.2 ≠ c → e.2 ∈ V) := by
    intro U V e
    unfold con
    by_cases he : e.2 = c <;> simp [he, enc]
  refine ⟨fun e a b => if e.2 = c then a else b, fun _ => true, D, ?_, ?_, ?_, ?_⟩
  · intro e a a' b b' ha hb
    dsimp only
    split_ifs
    · exact ha
    · exact hb
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
      Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.filter_ne',
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    · omega
    · rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
      obtain ⟨a, ha, rfl, rfl⟩ := h1
      obtain ⟨b, hb, h3, rfl⟩ := h2
      exact ha h3.symm
  · refine (bridge _ _ hsm hsn r c _ _ D _).2 ⟨enc Finset.univ Finset.univ, by simp [enc],
      by simp [enc], fun e he => (hconE _ _ e).2 ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩, ?_⟩
    unfold KK
    rw [decU_enc, decV_enc, kc_singles, kc_singles, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  · intro e he
    have hbig : 3 ≤ m + n := by
      rcases (hmemD e).1 he with ⟨-, h1⟩ | ⟨-, h1⟩
      · have := Fin.val_ne_of_ne h1; have := e.1.isLt; have := r.isLt; omega
      · have := Fin.val_ne_of_ne h1; have := e.2.isLt; have := c.isLt; omega
    refine ⟨m + n - 3, ?_, ?_⟩
    · rcases (hmemD e).1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine (bridge _ _ hsm hsn r c _ _ _ _).2 ⟨enc (Finset.univ.erase e.1) Finset.univ,
          by simp [enc, Ne.symm h2], by simp [enc], fun e' he' => (hconE _ _ e').2 ⟨fun h3 => ?_,
          fun _ => Finset.mem_univ _⟩, ?_⟩
        · rw [Finset.mem_erase]
          refine ⟨fun h4 => ?_, Finset.mem_univ _⟩
          exact (Finset.mem_erase.1 he').1 (Prod.ext h4 (h3.trans h1.symm))
        · unfold KK
          rw [decU_enc, decV_enc, kc_singles, kc_singles, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          omega
      · refine (bridge _ _ hsm hsn r c _ _ _ _).2 ⟨enc Finset.univ (Finset.univ.erase e.2),
          by simp [enc], by simp [enc, Ne.symm h2], fun e' he' => (hconE _ _ e').2
          ⟨fun _ => Finset.mem_univ _, fun h3 => ?_⟩, ?_⟩
        · rw [Finset.mem_erase]
          refine ⟨fun h4 => ?_, Finset.mem_univ _⟩
          have h5 := (hmemD e').1 (Finset.mem_erase.1 he').2
          rcases h5 with ⟨h6, -⟩ | ⟨h6, -⟩
          · exact h3 h6
          · exact (Finset.mem_erase.1 he').1 (Prod.ext (h6.trans h1.symm) h4)
        · unfold KK
          rw [decU_enc, decV_enc, kc_singles, kc_singles, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          omega
    · intro hf
      obtain ⟨S, ha, hb, hc, hK⟩ := (bridge _ _ hsm hsn r c _ _ D _).1 hf
      have hU : decU S = Finset.univ := by
        ext i
        simp only [decU, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hi : i = r
        · subst hi; exact ha
        · have := hc (i, c) ((hmemD _).2 (Or.inl ⟨rfl, hi⟩))
          unfold con at this
          simpa using this
      have hV : decV S = Finset.univ := by
        ext j
        simp only [decV, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hj : j = c
        · subst hj; exact hb
        · have := hc (r, j) ((hmemD _).2 (Or.inr ⟨rfl, hj⟩))
          unfold con at this
          simpa [hj] using this
      unfold KK at hK
      rw [hU, hV, kc_singles, kc_singles, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin] at hK
      omega

end PEqualNP.Outside.L_lib_1587

theorem PEqualNP.Outside.L_lib_1587 :
let bank := fun {k : Nat} (F : Finset (Finset (Fin k))) =>
  (∀ A ∈ F, A.Nonempty) ∧ (∀ i : Fin k, {i} ∈ F) ∧
    ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
let inputs := fun {k : Nat} (F : Finset (Finset (Fin k))) (i : Fin k) =>
  F.toList.map (fun A => decide (i ∈ A))
let legal := fun (p : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack p C ∧ C.output < p + C.size
let mono := fun {m n : Nat} (h : Fin m × Fin n → Bool → Bool → Bool) =>
  ∀ (e : Fin m × Fin n) (a a' b b' : Bool),
    a ≤ a' → b ≤ b' → h e a b ≤ h e a' b'
let fits := fun {m n : Nat} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)) (s : Nat) =>
  ∃ P Q : PEqualNP.CircuitLowerBounds.Circuit,
    legal F.card P ∧ legal G.card Q ∧ P.size + Q.size ≤ s ∧
    P.eval (inputs F r) = true ∧ Q.eval (inputs G c) = true ∧
    ∀ e ∈ D, h e (P.eval (inputs F e.1)) (Q.eval (inputs G e.2)) = t e
let singles := fun (k : Nat) => (Finset.univ : Finset (Fin k)).image
  (fun i => ({i} : Finset (Fin k)))
(∀ (m n : Nat) (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)),
  bank F → bank G → mono h → (∃ s : Nat, fits F G r c h t D s) →
  ∃ W ⊆ D, W.card ≤ m + n - 2 ∧
    ∀ s : Nat, fits F G r c h t W s ↔ fits F G r c h t D s) ∧
(∀ (m n : Nat) (r : Fin m) (c : Fin n),
  ∃ (h : Fin m × Fin n → Bool → Bool → Bool) (t : Fin m × Fin n → Bool)
    (D : Finset (Fin m × Fin n)), mono h ∧ D.card = m + n - 2 ∧
    fits (singles m) (singles n) r c h t D (m + n - 2) ∧
    ∀ e ∈ D, ∃ s : Nat, fits (singles m) (singles n) r c h t (D.erase e) s ∧
      ¬ fits (singles m) (singles n) r c h t D s)
:= by
  intro bank inputs legal mono fits singles
  exact ⟨fun m n F G r c h t D hF hG hm hex => PEqualNP.Outside.L_lib_1587.part1 m n F G r c h t D hF hG hm hex,
    fun m n r c => PEqualNP.Outside.L_lib_1587.part2 m n r c⟩
