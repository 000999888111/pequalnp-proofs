import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119405

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem evalW (C : Circuit) (x : List Bool) : C.eval x = (W C.gates x).getD C.output false := rfl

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

theorem getOfFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getOfFnBig {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : n ≤ i) :
    (List.ofFn x).getD i false = false := by
  simp [List.getD_eq_getElem?_getD, hi]

def MonoL (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem monoApp {gs gs' : List Gate} (h : MonoL gs) (h' : MonoL gs') : MonoL (gs ++ gs') := by
  intro g hg
  rcases List.mem_append.mp hg with a | a
  · exact h g a
  · exact h' g a

def Real (N : ℕ) (gs : List Gate) (F : (Fin N → Bool) → Prop) : Prop :=
  ∃ o, o < N + gs.length ∧ ∀ x : Fin N → Bool, ((W gs (List.ofFn x)).getD o false = true ↔ F x)

theorem realCongr {N : ℕ} {gs : List Gate} {F G : (Fin N → Bool) → Prop}
    (h : Real N gs F) (hFG : ∀ x, F x ↔ G x) : Real N gs G := by
  obtain ⟨o, ho, hx⟩ := h
  exact ⟨o, ho, fun x => (hx x).trans (hFG x)⟩

theorem realExt {N : ℕ} {gs : List Gate} {F : (Fin N → Bool) → Prop} (gs' : List Gate)
    (h : Real N gs F) : Real N (gs ++ gs') F := by
  obtain ⟨o, ho, hx⟩ := h
  refine ⟨o, by rw [List.length_append]; omega, fun x => ?_⟩
  rw [wApp, wKeep gs' _ o (by rw [wLen, List.length_ofFn]; exact ho)]
  exact hx x

theorem realInput {N : ℕ} (gs : List Gate) (e : Fin N) : Real N gs (fun x => x e = true) := by
  refine ⟨e.val, by omega, fun x => ?_⟩
  rw [wKeep gs _ e.val (by rw [List.length_ofFn]; exact e.isLt), getOfFn x e.val e.isLt]

theorem realAnd {N : ℕ} {gs : List Gate} {F G : (Fin N → Bool) → Prop}
    (hF : Real N gs F) (hG : Real N gs G) :
    ∃ g : Gate, MonoL [g] ∧ Real N (gs ++ [g]) (fun x => F x ∧ G x) := by
  obtain ⟨a, ha, hax⟩ := hF
  obtain ⟨b, hb, hbx⟩ := hG
  refine ⟨⟨GateOp.and, [a, b]⟩, ?_, N + gs.length, by simp, fun x => ?_⟩
  · intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    simp
  · rw [wSnoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [wLen, List.length_ofFn]),
      wLen, List.length_ofFn]
    show _ ↔ F x ∧ G x
    rw [← hax x, ← hbx x]
    simp [GateOp.eval]

theorem realOr {N : ℕ} {gs : List Gate} {F G : (Fin N → Bool) → Prop}
    (hF : Real N gs F) (hG : Real N gs G) :
    ∃ g : Gate, MonoL [g] ∧ Real N (gs ++ [g]) (fun x => F x ∨ G x) := by
  obtain ⟨a, ha, hax⟩ := hF
  obtain ⟨b, hb, hbx⟩ := hG
  refine ⟨⟨GateOp.or, [a, b]⟩, ?_, N + gs.length, by simp, fun x => ?_⟩
  · intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    simp
  · rw [wSnoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [wLen, List.length_ofFn]),
      wLen, List.length_ofFn]
    show _ ↔ F x ∨ G x
    rw [← hax x, ← hbx x]
    simp [GateOp.eval]

theorem realOrList {N : ℕ} : ∀ (es : List (Fin N)) (gs : List Gate) (F : (Fin N → Bool) → Prop),
    Real N gs F → ∃ gs' : List Gate, gs'.length = es.length ∧ MonoL gs' ∧
      Real N (gs ++ gs') (fun x => F x ∨ ∃ e ∈ es, x e = true) := by
  intro es
  induction es with
  | nil =>
    intro gs F hF
    refine ⟨[], rfl, fun g hg => by simp at hg, ?_⟩
    rw [List.append_nil]
    exact realCongr hF (fun x => by simp)
  | cons e es ih =>
    intro gs F hF
    obtain ⟨g, hg, hr⟩ := realOr hF (realInput gs e)
    obtain ⟨gs', hlen, hm, hr'⟩ := ih (gs ++ [g]) _ hr
    refine ⟨g :: gs', by simp [hlen], ?_, ?_⟩
    · exact monoApp hg hm
    · have h2 : gs ++ g :: gs' = gs ++ [g] ++ gs' := by simp
      rw [h2]
      refine realCongr hr' (fun x => ?_)
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

theorem realKill {N : ℕ} (gs : List Gate) (F : (Fin N → Bool) → Prop) (hF : Real N gs F)
    (es : List (Fin N)) (hne : es ≠ []) :
    ∃ gs' : List Gate, gs'.length = es.length ∧ MonoL gs' ∧
      Real N (gs ++ gs') (fun x => F x ∧ ∃ e ∈ es, x e = true) := by
  cases es with
  | nil => exact absurd rfl hne
  | cons e0 es =>
    obtain ⟨gs1, hlen1, hm1, hr1⟩ := realOrList es gs _ (realInput gs e0)
    obtain ⟨g, hg, hr⟩ := realAnd (realExt gs1 hF) hr1
    refine ⟨gs1 ++ [g], by simp [hlen1], monoApp hm1 hg, ?_⟩
    rw [← List.append_assoc]
    refine realCongr hr (fun x => ?_)
    simp only [List.mem_cons, exists_eq_or_imp]

theorem realKillAll {N B : ℕ} : ∀ (Ys : List (List (Fin N))), (∀ es ∈ Ys, es ≠ [] ∧ es.length ≤ B) →
    ∀ (gs : List Gate) (F : (Fin N → Bool) → Prop), Real N gs F →
    ∃ gs' : List Gate, gs'.length ≤ B * Ys.length ∧ MonoL gs' ∧
      Real N (gs ++ gs') (fun x => F x ∧ ∀ es ∈ Ys, ∃ e ∈ es, x e = true) := by
  intro Ys
  induction Ys with
  | nil =>
    intro _ gs F hF
    refine ⟨[], by simp, fun g hg => by simp at hg, ?_⟩
    rw [List.append_nil]
    exact realCongr hF (fun x => by simp)
  | cons es Ys ih =>
    intro hY gs F hF
    obtain ⟨hne, hB⟩ := hY es List.mem_cons_self
    obtain ⟨gs1, hlen1, hm1, hr1⟩ := realKill gs F hF es hne
    obtain ⟨gs2, hlen2, hm2, hr2⟩ := ih (fun es' h' => hY es' (List.mem_cons_of_mem _ h')) _ _ hr1
    refine ⟨gs1 ++ gs2, ?_, monoApp hm1 hm2, ?_⟩
    · rw [List.length_append, List.length_cons, hlen1, Nat.mul_succ]
      omega
    · rw [← List.append_assoc]
      refine realCongr hr2 (fun x => ?_)
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

def BLe (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true

theorem bleSnoc {a b : List Bool} {p q : Bool} (h : BLe a b) (hpq : p = true → q = true) :
    BLe (a ++ [p]) (b ++ [q]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  have h2 := h.2 i
  simp only [List.getD_eq_getElem?_getD] at h2
  rcases lt_trichotomy i a.length with hlt | rfl | hgt
  · have hb : i < b.length := h.1 ▸ hlt
    rw [List.getElem?_append_left hlt] at hi
    rw [List.getElem?_append_left hb]
    exact h2 hi
  · rw [List.getElem?_append_right (le_refl _)] at hi
    rw [h.1, List.getElem?_append_right (le_refl _)]
    simp at hi ⊢
    exact hpq hi
  · rw [List.getElem?_eq_none (by simp; omega)] at hi
    simp at hi

theorem gateMono {w w' : List Bool} (h : BLe w w') (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) :
    g.op.eval (g.inputs.map fun i => w.getD i false) = true →
      g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval, List.all_eq_true,
    List.any_eq_true, List.mem_map, id]
  · intro H b hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact h.2 i (H _ ⟨i, hi, rfl⟩)
  · rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h.2 i hb⟩

theorem wMono : ∀ (gs : List Gate), (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ w w' : List Bool, BLe w w' → BLe (W gs w) (W gs w')
  | [], _, _, _, h => h
  | g :: gs, hg, w, w', h => by
      simp only [W, List.foldl_cons]
      exact wMono gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _ _
        (bleSnoc h (gateMono h g (hg g List.mem_cons_self)))

theorem evalMono {N : ℕ} (C : Circuit) (hC : Monotone2 C) (x y : Fin N → Bool)
    (hxy : ∀ e, x e = true → y e = true) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  have hw := wMono C.gates (fun g hg => by
    have := (hC g hg).1
    simpa using this) (List.ofFn x) (List.ofFn y) ⟨by simp, fun i hi => by
      by_cases hiN : i < N
      · rw [getOfFn _ i hiN] at hi ⊢
        exact hxy _ hi
      · rw [getOfFnBig _ i (by omega)] at hi
        exact absurd hi (by simp)⟩
  exact hw.2 C.output

theorem countCard {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true = (Finset.univ.filter fun i => x i = true).card := by
  rw [List.count_ofFn]

theorem countFalse {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter fun i => x i = false).card + (List.ofFn x).count true = n := by
  rw [countCard]
  have h2 : (Finset.univ.filter fun i : Fin n => x i = false) =
      (Finset.univ.filter fun i : Fin n => x i = true)ᶜ := by
    ext i
    simp
  have h3 := Finset.card_le_univ (Finset.univ.filter fun i : Fin n => x i = true)
  rw [h2, Finset.card_compl, Fintype.card_fin]
  rw [Fintype.card_fin] at h3
  omega

theorem eqOfLe {n : ℕ} {y z : Fin n → Bool} (hyz : ∀ e, y e = true → z e = true)
    (hc : (List.ofFn z).count true ≤ (List.ofFn y).count true) : z = y := by
  rw [countCard, countCard] at hc
  have hs : (Finset.univ.filter fun i => y i = true) ⊆ (Finset.univ.filter fun i => z i = true) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact hyz e he
  have he := Finset.eq_of_subset_of_card_le hs hc
  funext e
  have h1 : e ∈ (Finset.univ.filter fun i => y i = true) ↔
      e ∈ (Finset.univ.filter fun i => z i = true) := by rw [he]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  cases hy : y e <;> cases hz : z e <;> simp_all

theorem maxAbove {n : ℕ} (FA : (Fin n → Bool) → Prop) (x : Fin n → Bool) (hx : FA x) :
    ∃ y, (FA y ∧ ∀ z, FA z → (∀ e, y e = true → z e = true) → z = y) ∧
      ∀ e, x e = true → y e = true := by
  classical
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter fun z => FA z ∧ ∀ e, x e = true → z e = true
  have hS : S.Nonempty := ⟨x, by simp [S, hx]⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image S (fun z => (List.ofFn z).count true) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy hmax
  refine ⟨y, ⟨hy.1, fun z hz hyz => ?_⟩, hy.2⟩
  exact eqOfLe hyz (hmax z ⟨hz, fun e he => hyz e (hy.2 e he)⟩)

theorem generalB (N l w B : ℕ) (F : (Fin N → Bool) → Prop) (h : Circuit) (hm : Monotone2 h)
    (hup : ∀ x y : Fin N → Bool, (∀ e, x e = true → y e = true) → F x → F y)
    (hdown : ∀ x : Fin N → Bool, F x → l ≤ (List.ofFn x).count true →
      ∃ x' : Fin N → Bool, (∀ e, x' e = true → x e = true) ∧ (List.ofFn x').count true = l ∧ F x')
    (hl : ∀ x : Fin N → Bool, (List.ofFn x).count true = l → (h.eval (List.ofFn x) = true ↔ F x))
    (hB : ∀ y : Fin N → Bool,
      (l < (List.ofFn y).count true ∧ (List.ofFn y).count true ≤ l + w ∧ ¬ F y ∧
        h.eval (List.ofFn y) = true) →
      ∃ Y : Fin N → Bool, (∀ e, y e = true → Y e = true) ∧ ¬ F Y ∧
        (Finset.univ.filter fun e => Y e = false).card ≤ B) :
    ∃ C : Circuit, Monotone2 C ∧
      C.size ≤ h.size + B *
        Nat.card {y : Fin N → Bool //
          (l < (List.ofFn y).count true ∧ (List.ofFn y).count true ≤ l + w ∧ ¬ F y ∧
            h.eval (List.ofFn y) = true) ∧
          ∀ z : Fin N → Bool,
            (l < (List.ofFn z).count true ∧ (List.ofFn z).count true ≤ l + w ∧ ¬ F z ∧
              h.eval (List.ofFn z) = true) →
            (∀ e : Fin N, y e = true → z e = true) → z = y} ∧
      ∀ x : Fin N → Bool, l ≤ (List.ofFn x).count true → (List.ofFn x).count true ≤ l + w →
        (C.eval (List.ofFn x) = true ↔ F x) := by
  classical
  have hA : ∀ x : Fin N → Bool, F x → l ≤ (List.ofFn x).count true → h.eval (List.ofFn x) = true := by
    intro x hFx hlx
    obtain ⟨x', hsub, hc, hF'⟩ := hdown x hFx hlx
    exact evalMono h hm x' x hsub ((hl x' hc).mpr hF')
  by_cases hex : ∃ x0, F x0
  swap
  · refine ⟨⟨[], N⟩, fun g hg => by simp at hg, by simp [Circuit.size], fun x _ _ => ?_⟩
    rw [evalW]
    simp only [W, List.foldl_nil]
    rw [getOfFnBig x N (le_refl _)]
    constructor
    · intro hc
      exact absurd hc (by simp)
    · intro hFx
      exact absurd ⟨x, hFx⟩ hex
  obtain ⟨x0, hx0⟩ := hex
  by_cases hout : h.output < N + h.gates.length
  swap
  · have hfalse : ∀ x : Fin N → Bool, h.eval (List.ofFn x) = false := by
      intro x
      rw [evalW, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        rw [wLen, List.length_ofFn]; omega)]
      rfl
    refine ⟨h, hm, Nat.le_add_right _ _, fun x hlx _ => ?_⟩
    constructor
    · intro hc
      rw [hfalse x] at hc
      exact absurd hc (by simp)
    · intro hFx
      exact hA x hFx hlx
  let FA : (Fin N → Bool) → Prop := fun y =>
    l < (List.ofFn y).count true ∧ (List.ofFn y).count true ≤ l + w ∧ ¬ F y ∧
      h.eval (List.ofFn y) = true
  have hch : ∀ y : Fin N → Bool, ∃ Y : Fin N → Bool, FA y →
      ((∀ e, y e = true → Y e = true) ∧ ¬ F Y ∧
        (Finset.univ.filter fun e => Y e = false).card ≤ B) := by
    intro y
    by_cases hy : FA y
    · obtain ⟨Y, hY⟩ := hB y hy
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨y, fun hy' => absurd hy' hy⟩
  choose G hG using hch
  let MX : Finset (Fin N → Bool) := Finset.univ.filter fun y =>
    FA y ∧ ∀ z : Fin N → Bool, FA z → (∀ e : Fin N, y e = true → z e = true) → z = y
  let Ys : List (List (Fin N)) :=
    MX.toList.map fun y => (Finset.univ.filter fun e => G y e = false).toList
  have hYs : ∀ es ∈ Ys, es ≠ [] ∧ es.length ≤ B := by
    intro es hes
    simp only [Ys, List.mem_map, Finset.mem_toList] at hes
    obtain ⟨y, hy, rfl⟩ := hes
    simp only [MX, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨_, hnF, hcard⟩ := hG y hy.1
    constructor
    · intro hnil
      have hall : ∀ e, G y e = true := by
        intro e
        by_contra hne
        have hmem : e ∈ (Finset.univ.filter fun e => G y e = false).toList := by
          rw [Finset.mem_toList]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases hye : G y e
          · rfl
          · exact absurd hye hne
        rw [hnil] at hmem
        simp at hmem
      exact hnF (hup x0 (G y) (fun e _ => hall e) hx0)
    · rw [Finset.length_toList]
      exact hcard
  have hbase : Real N h.gates (fun x => h.eval (List.ofFn x) = true) :=
    ⟨h.output, hout, fun x => Iff.rfl⟩
  obtain ⟨gs', hlen, hmono, o, ho, hox⟩ := realKillAll Ys hYs h.gates _ hbase
  have hcardP : Nat.card {y : Fin N → Bool //
      FA y ∧ ∀ z : Fin N → Bool, FA z → (∀ e : Fin N, y e = true → z e = true) → z = y} =
      Ys.length := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Ys, List.length_map, Finset.length_toList, MX]
  refine ⟨⟨h.gates ++ gs', o⟩, monoApp hm hmono, ?_, fun x hlx hux => ?_⟩
  · show (h.gates ++ gs').length ≤ h.gates.length + B * _
    rw [List.length_append]
    have := hcardP
    simp only [FA] at this
    rw [this]
    omega
  · rw [evalW]
    show (W (h.gates ++ gs') (List.ofFn x)).getD o false = true ↔ F x
    rw [hox x]
    constructor
    · rintro ⟨hhx, hall⟩
      by_contra hnF
      have hlt : l < (List.ofFn x).count true := by
        rcases Nat.lt_or_eq_of_le hlx with a | a
        · exact a
        · exact absurd ((hl x a.symm).mp hhx) hnF
      have hFAx : FA x := ⟨hlt, hux, hnF, hhx⟩
      obtain ⟨y, hymax, hxy⟩ := maxAbove FA x hFAx
      have hyY : (Finset.univ.filter fun e => G y e = false).toList ∈ Ys := by
        simp only [Ys, List.mem_map, Finset.mem_toList]
        exact ⟨y, by simp only [MX, Finset.mem_filter, Finset.mem_univ, true_and]; exact hymax, rfl⟩
      obtain ⟨e, he, hxe⟩ := hall _ hyY
      rw [Finset.mem_toList] at he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have := (hG y hymax.1).1 e (hxy e hxe)
      rw [he] at this
      exact absurd this (by simp)
    · intro hFx
      refine ⟨hA x hFx hlx, fun es hes => ?_⟩
      simp only [Ys, List.mem_map, Finset.mem_toList] at hes
      obtain ⟨y, hy, rfl⟩ := hes
      simp only [MX, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨_, hnF, _⟩ := hG y hy.1
      by_contra hno
      apply hnF
      apply hup x (G y) _ hFx
      intro e hxe
      by_contra hye
      apply hno
      refine ⟨e, ?_, hxe⟩
      rw [Finset.mem_toList]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hyv : G y e
      · rfl
      · exact absurd hyv hye

theorem general (N l w : ℕ) (F : (Fin N → Bool) → Prop) (h : Circuit) (hm : Monotone2 h)
    (hup : ∀ x y : Fin N → Bool, (∀ e, x e = true → y e = true) → F x → F y)
    (hdown : ∀ x : Fin N → Bool, F x → l ≤ (List.ofFn x).count true →
      ∃ x' : Fin N → Bool, (∀ e, x' e = true → x e = true) ∧ (List.ofFn x').count true = l ∧ F x')
    (hl : ∀ x : Fin N → Bool, (List.ofFn x).count true = l → (h.eval (List.ofFn x) = true ↔ F x)) :
    ∃ C : Circuit, Monotone2 C ∧
      C.size ≤ h.size + (N - l - 1) *
        Nat.card {y : Fin N → Bool //
          (l < (List.ofFn y).count true ∧ (List.ofFn y).count true ≤ l + w ∧ ¬ F y ∧
            h.eval (List.ofFn y) = true) ∧
          ∀ z : Fin N → Bool,
            (l < (List.ofFn z).count true ∧ (List.ofFn z).count true ≤ l + w ∧ ¬ F z ∧
              h.eval (List.ofFn z) = true) →
            (∀ e : Fin N, y e = true → z e = true) → z = y} ∧
      ∀ x : Fin N → Bool, l ≤ (List.ofFn x).count true → (List.ofFn x).count true ≤ l + w →
        (C.eval (List.ofFn x) = true ↔ F x) := by
  refine generalB N l w (N - l - 1) F h hm hup hdown hl (fun y hy => ⟨y, fun _ he => he, hy.2.2.1, ?_⟩)
  have hcf := countFalse y
  have hy1 := hy.1
  omega

theorem cardZero {α : Type} (p : α → Prop) (h : ∀ a, ¬ p a) : Nat.card {a // p a} = 0 := by
  have hE : IsEmpty {a // p a} := ⟨fun a => h a.1 a.2⟩
  exact Nat.card_of_isEmpty

theorem generalIff (N l w s : ℕ) (F : (Fin N → Bool) → Prop)
    (hup : ∀ x y : Fin N → Bool, (∀ e, x e = true → y e = true) → F x → F y)
    (hdown : ∀ x : Fin N → Bool, F x → l ≤ (List.ofFn x).count true →
      ∃ x' : Fin N → Bool, (∀ e, x' e = true → x e = true) ∧ (List.ofFn x').count true = l ∧ F x') :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin N → Bool, l ≤ (List.ofFn x).count true → (List.ofFn x).count true ≤ l + w →
        (C.eval (List.ofFn x) = true ↔ F x)) ↔
    (∃ h : Circuit, Monotone2 h ∧
      (∀ x : Fin N → Bool, (List.ofFn x).count true = l → (h.eval (List.ofFn x) = true ↔ F x)) ∧
      h.size + (N - l - 1) *
        Nat.card {y : Fin N → Bool //
          (l < (List.ofFn y).count true ∧ (List.ofFn y).count true ≤ l + w ∧ ¬ F y ∧
            h.eval (List.ofFn y) = true) ∧
          ∀ z : Fin N → Bool,
            (l < (List.ofFn z).count true ∧ (List.ofFn z).count true ≤ l + w ∧ ¬ F z ∧
              h.eval (List.ofFn z) = true) →
            (∀ e : Fin N, y e = true → z e = true) → z = y} ≤ s) := by
  constructor
  · rintro ⟨C, hC, hs, hband⟩
    refine ⟨C, hC, fun x hx => hband x (le_of_eq hx.symm) (by omega), ?_⟩
    rw [cardZero]
    · simpa using hs
    · rintro y ⟨⟨h1, h2, h3, h4⟩, _⟩
      exact h3 ((hband y (le_of_lt h1) h2).mp h4)
  · rintro ⟨h, hm, hl, hs⟩
    obtain ⟨C, hC, hsz, hband⟩ := general N l w F h hm hup hdown hl
    exact ⟨C, hC, le_trans hsz hs, hband⟩

theorem chooseTwoSucc (b : ℕ) : (b + 1).choose 2 = b.choose 2 + b := by
  rw [Nat.choose_succ_succ' b 1, Nat.choose_one_right, Nat.add_comm]

theorem edgeIdxLt {a b v : ℕ} (hab : a < b) (hbv : b < v) :
    b * (b - 1) / 2 + a < v * (v - 1) / 2 := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  have h := Nat.choose_le_choose 2 (show b + 1 ≤ v by omega)
  rw [chooseTwoSucc] at h
  omega

def HasClique (v k : ℕ) (x : Fin (v * (v - 1) / 2) → Bool) : Prop :=
  ∃ K : Finset (Fin v), K.card = k ∧
    ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ e : Fin (v * (v - 1) / 2),
      e.val = b.val * (b.val - 1) / 2 + a.val → x e = true

theorem edgeIdxInj {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (h : b * (b - 1) / 2 + a = d * (d - 1) / 2 + c) : a = c ∧ b = d := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right] at h
  have hbd : b = d := by
    rcases lt_trichotomy b d with lt | e | gt
    · have h1 := Nat.choose_le_choose 2 (show b + 1 ≤ d by omega)
      rw [chooseTwoSucc] at h1
      omega
    · exact e
    · have h1 := Nat.choose_le_choose 2 (show d + 1 ≤ b by omega)
      rw [chooseTwoSucc] at h1
      omega
  subst hbd
  exact ⟨by omega, rfl⟩

theorem pairsCard {α : Type} [LinearOrder α] (S : Finset α) :
    ((S ×ˢ S).filter fun p => p.1 < p.2).card = S.card.choose 2 := by
  classical
  have h1 : S.offDiag = ((S ×ˢ S).filter fun p => p.1 < p.2) ∪
      ((S ×ˢ S).filter fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · exact Or.inr ⟨⟨ha, hb⟩, h⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
      · exact ⟨ha, hb, ne_of_lt h⟩
      · exact ⟨ha, hb, ne_of_gt h⟩
  have hd : Disjoint ((S ×ˢ S).filter fun p => p.1 < p.2)
      ((S ×ˢ S).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_filter] at hp hq
    exact lt_asymm hp.2 hq.2
  have h2 : ((S ×ˢ S).filter fun p => p.2 < p.1).card =
      ((S ×ˢ S).filter fun p => p.1 < p.2).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2], rfl⟩
  have h3 := Finset.offDiag_card S
  rw [h1, Finset.card_union_of_disjoint hd, h2] at h3
  rw [Nat.choose_two_right]
  have h4 : S.card * (S.card - 1) = S.card * S.card - S.card := by
    rw [Nat.mul_sub_one]
  omega

theorem edgeIdxSurj {v : ℕ} (e : Fin (v * (v - 1) / 2)) :
    ∃ a b : Fin v, a < b ∧ e.val = b.val * (b.val - 1) / 2 + a.val := by
  classical
  let f : {p : Fin v × Fin v // p.1 < p.2} → Fin (v * (v - 1) / 2) := fun p =>
    ⟨p.1.2.val * (p.1.2.val - 1) / 2 + p.1.1.val,
      edgeIdxLt (show p.1.1.val < p.1.2.val from p.2) p.1.2.isLt⟩
  have hinj : Function.Injective f := by
    intro p q h
    have hv := congrArg Fin.val h
    simp only [f] at hv
    obtain ⟨e1, e2⟩ := edgeIdxInj (show p.1.1.val < p.1.2.val from p.2)
      (show q.1.1.val < q.1.2.val from q.2) hv
    exact Subtype.ext (Prod.ext (Fin.ext e1) (Fin.ext e2))
  have hcard : Fintype.card {p : Fin v × Fin v // p.1 < p.2} =
      Fintype.card (Fin (v * (v - 1) / 2)) := by
    rw [Fintype.card_subtype, Fintype.card_fin, ← Nat.choose_two_right]
    have := pairsCard (Finset.univ : Finset (Fin v))
    simpa using this
  obtain ⟨p, hp⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2 e
  exact ⟨p.1.1, p.1.2, p.2, by rw [← hp]⟩


def pt {n : ℕ} (E : Finset (Fin n)) : Fin n → Bool := fun e => decide (e ∈ E)

theorem ptTrue {n : ℕ} (E : Finset (Fin n)) (e : Fin n) : pt E e = true ↔ e ∈ E := by
  simp [pt]


def wt (b : ℕ) : ℚ := 2 / (((b : ℚ) + 1) * ((b : ℚ) + 2))

theorem wtStep (c : ℕ) : ((c : ℚ) + 1) * wt c = ((c : ℚ) + 3) * wt (c + 1) := by
  unfold wt
  push_cast
  have h1 : ((c : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((c : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((c : ℚ) + 1 + 1) ≠ 0 := by positivity
  have h4 : ((c : ℚ) + 1 + 2) ≠ 0 := by positivity
  field_simp
  ring

theorem setPairs {α ι : Type} [DecidableEq α] [DecidableEq ι] :
    ∀ (n : ℕ) (S : Finset α) (I : Finset ι) (A B : ι → Finset α), S.card = n →
      (∀ i ∈ I, A i ⊆ S ∧ B i ⊆ S ∧ (A i).card = 2 ∧ Disjoint (A i) (B i)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) →
      ∑ i ∈ I, wt (B i).card ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro S I A B hS h _
    have hI : I = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨h1, _, h3, _⟩ := h i hi
      have := Finset.card_le_card h1
      omega
    rw [hI, Finset.sum_empty]
    exact zero_le_one
  | succ n ih =>
    intro S I A B hS h hcross
    by_cases hempty : ∃ i ∈ I, B i = ∅
    · obtain ⟨i, hi, hBi⟩ := hempty
      have hI : I = {i} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hne
          apply hcross j hj i hi hne
          rw [hBi]
          exact Finset.disjoint_empty_right _
        · intro hj
          rw [hj]
          exact hi
      rw [hI, Finset.sum_singleton, hBi, Finset.card_empty]
      unfold wt
      norm_num
    · have hne : ∀ i ∈ I, B i ≠ ∅ := fun i hi hB => hempty ⟨i, hi, hB⟩
      have hx : ∀ x ∈ S, ∑ i ∈ I.filter (fun i => x ∉ A i), wt ((B i).erase x).card ≤ 1 := by
        intro x hxS
        apply ih (S.erase x) (I.filter fun i => x ∉ A i) A (fun i => (B i).erase x)
        · rw [Finset.card_erase_of_mem hxS, hS]
          omega
        · intro i hi
          obtain ⟨hiI, hxA⟩ := Finset.mem_filter.mp hi
          obtain ⟨h1, h2, h3, h4⟩ := h i hiI
          refine ⟨Finset.subset_erase.mpr ⟨h1, hxA⟩, Finset.erase_subset_erase x h2, h3, ?_⟩
          exact Finset.disjoint_of_subset_right (Finset.erase_subset x (B i)) h4
        · intro i hi j hj hij hdis
          obtain ⟨hiI, hxA⟩ := Finset.mem_filter.mp hi
          obtain ⟨hjI, _⟩ := Finset.mem_filter.mp hj
          apply hcross i hiI j hjI hij
          rw [Finset.disjoint_left] at hdis ⊢
          intro y hyA hyB
          exact hdis hyA (Finset.mem_erase.mpr ⟨fun hyx => hxA (hyx ▸ hyA), hyB⟩)
      have hsum : ∑ x ∈ S, ∑ i ∈ I.filter (fun i => x ∉ A i), wt ((B i).erase x).card ≤
          (n : ℚ) + 1 := by
        calc ∑ x ∈ S, ∑ i ∈ I.filter (fun i => x ∉ A i), wt ((B i).erase x).card
            ≤ ∑ x ∈ S, (1 : ℚ) := Finset.sum_le_sum hx
          _ = (n : ℚ) + 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS, Nat.cast_add, Nat.cast_one]
      have hswap : ∑ x ∈ S, ∑ i ∈ I.filter (fun i => x ∉ A i), wt ((B i).erase x).card =
          ∑ i ∈ I, ∑ x ∈ S \ A i, wt ((B i).erase x).card := by
        apply Finset.sum_comm'
        intro x i
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        tauto
      have hinner : ∀ i ∈ I, ∑ x ∈ S \ A i, wt ((B i).erase x).card =
          ((n : ℚ) + 1) * wt (B i).card := by
        intro i hi
        obtain ⟨h1, h2, h3, h4⟩ := h i hi
        have hBU : B i ⊆ S \ A i := by
          intro y hy
          exact Finset.mem_sdiff.mpr ⟨h2 hy, fun hyA => Finset.disjoint_left.mp h4 hyA hy⟩
        have hb : (B i).card ≠ 0 := by
          intro h0
          exact hne i hi (Finset.card_eq_zero.mp h0)
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_one_of_ne_zero hb
        rw [← Finset.sum_sdiff hBU]
        have e1 : ∑ x ∈ (S \ A i) \ B i, wt ((B i).erase x).card =
            (((S \ A i) \ B i).card : ℚ) * wt (B i).card := by
          rw [Finset.sum_congr rfl (g := fun _ => wt (B i).card) (fun x hx => by
            rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hx).2]),
            Finset.sum_const, nsmul_eq_mul]
        have e2 : ∑ x ∈ B i, wt ((B i).erase x).card =
            ((B i).card : ℚ) * wt ((B i).card - 1) := by
          rw [Finset.sum_congr rfl (g := fun _ => wt ((B i).card - 1)) (fun x hx => by
            rw [Finset.card_erase_of_mem hx]),
            Finset.sum_const, nsmul_eq_mul]
        have c1 := Finset.card_sdiff_add_card_eq_card hBU
        have c2 := Finset.card_sdiff_add_card_eq_card h1
        have c3 : (((S \ A i) \ B i).card : ℚ) = (n : ℚ) + 1 - 2 - ((c : ℚ) + 1) := by
          have h5 : ((S \ A i) \ B i).card + (c + 1) + 2 = n + 1 := by omega
          have h6 : ((((S \ A i) \ B i).card + (c + 1) + 2 : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
            rw [h5]
          push_cast at h6
          linarith
        rw [e1, e2, c3, hc]
        have h7 := wtStep c
        simp only [Nat.add_sub_cancel]
        push_cast
        linear_combination h7
      rw [hswap, Finset.sum_congr rfl hinner, ← Finset.mul_sum] at hsum
      have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      exact (mul_le_iff_le_one_right hpos).mp hsum

def Sat (v k : ℕ) (T : Finset (Fin (v * (v - 1) / 2))) : Prop :=
  ¬ HasClique v k (pt T) ∧ ∀ e, e ∉ T → HasClique v k (pt (insert e T))

theorem endsIn {v k : ℕ} {T : Finset (Fin (v * (v - 1) / 2))} (hfree : ¬ HasClique v k (pt T))
    {e : Fin (v * (v - 1) / 2)} {K : Finset (Fin v)} (hK : K.card = k)
    (hKe : ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ f : Fin (v * (v - 1) / 2),
      f.val = b.val * (b.val - 1) / 2 + a.val → f ∈ insert e T)
    {a0 b0 : Fin v} (h0 : a0 < b0) (he : e.val = b0.val * (b0.val - 1) / 2 + a0.val) :
    a0 ∈ K ∧ b0 ∈ K := by
  by_contra hcon
  apply hfree
  refine ⟨K, hK, ?_⟩
  intro a ha b hb hab f hf
  rw [ptTrue]
  rcases Finset.mem_insert.mp (hKe a ha b hb hab f hf) with h | h
  · exfalso
    apply hcon
    obtain ⟨h1, h2⟩ := edgeIdxInj (show a.val < b.val from hab) (show a0.val < b0.val from h0)
      (by rw [← hf, h, he])
    rw [← Fin.ext h1, ← Fin.ext h2]
    exact ⟨ha, hb⟩
  · exact h

theorem satBound {v k : ℕ} {T : Finset (Fin (v * (v - 1) / 2))} (hsat : Sat v k T) :
    v * (v - 1) / 2 ≤ T.card + (v - k + 2).choose 2 := by
  classical
  have hep : ∀ e : Fin (v * (v - 1) / 2), ∃ p : Fin v × Fin v,
      p.1 < p.2 ∧ e.val = p.2.val * (p.2.val - 1) / 2 + p.1.val := by
    intro e
    obtain ⟨a, b, hab, he⟩ := edgeIdxSurj e
    exact ⟨(a, b), hab, he⟩
  choose ep hep using hep
  have hKc : ∀ e : Fin (v * (v - 1) / 2), ∃ K : Finset (Fin v), e ∉ T →
      (K.card = k ∧ ∀ a ∈ K, ∀ b ∈ K, a < b → ∀ f : Fin (v * (v - 1) / 2),
        f.val = b.val * (b.val - 1) / 2 + a.val → f ∈ insert e T) := by
    intro e
    by_cases he : e ∈ T
    · exact ⟨∅, fun h => absurd he h⟩
    · obtain ⟨K, hK, hKe⟩ := hsat.2 e he
      exact ⟨K, fun _ => ⟨hK, fun a ha b hb hab f hf => (ptTrue _ f).mp (hKe a ha b hb hab f hf)⟩⟩
  choose Kc hKc using hKc
  have hAK : ∀ e, e ∉ T → ∀ g, g ∉ T → ({(ep e).1, (ep e).2} : Finset (Fin v)) ⊆ Kc g → e = g := by
    intro e he g hg hsub
    have ha : (ep e).1 ∈ Kc g := hsub (by simp)
    have hb : (ep e).2 ∈ Kc g := hsub (by simp)
    have h1 := (hKc g hg).2 _ ha _ hb (hep e).1 e (hep e).2
    rcases Finset.mem_insert.mp h1 with h | h
    · exact h
    · exact absurd h he
  have key := setPairs v (Finset.univ : Finset (Fin v)) (Tᶜ)
    (fun e => ({(ep e).1, (ep e).2} : Finset (Fin v))) (fun e => (Kc e)ᶜ)
    (by rw [Finset.card_univ, Fintype.card_fin])
    (by
      intro e he
      have heT : e ∉ T := Finset.mem_compl.mp he
      refine ⟨Finset.subset_univ _, Finset.subset_univ _, Finset.card_pair (ne_of_lt (hep e).1), ?_⟩
      obtain ⟨h1, h2⟩ := endsIn hsat.1 (hKc e heT).1 (hKc e heT).2 (hep e).1 (hep e).2
      rw [Finset.disjoint_left]
      intro y hy hyc
      apply Finset.mem_compl.mp hyc
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]
        exact h1
      · rw [Finset.mem_singleton.mp h]
        exact h2)
    (by
      intro e he g hg hne hdis
      apply hne
      apply hAK e (Finset.mem_compl.mp he) g (Finset.mem_compl.mp hg)
      intro y hy
      by_contra hyK
      exact Finset.disjoint_left.mp hdis hy (Finset.mem_compl.mpr hyK))
  have hcard : ∀ e ∈ Tᶜ, wt ((Kc e)ᶜ).card = wt (v - k) := by
    intro e he
    rw [Finset.card_compl, Fintype.card_fin, (hKc e (Finset.mem_compl.mp he)).1]
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, nsmul_eq_mul] at key
  have hpos : (0 : ℚ) < (((v - k : ℕ) : ℚ) + 1) * (((v - k : ℕ) : ℚ) + 2) := by positivity
  unfold wt at key
  rw [← mul_div_assoc, div_le_one hpos] at key
  have key2 : (Tᶜ).card * 2 ≤ (v - k + 1) * (v - k + 2) := by
    exact_mod_cast key
  have hch : (v - k + 2).choose 2 = (v - k + 2) * (v - k + 1) / 2 := by
    rw [Nat.choose_two_right]
    rfl
  have h3 : (Tᶜ).card ≤ (v - k + 2).choose 2 := by
    rw [hch, Nat.le_div_iff_mul_le (by decide)]
    rw [Nat.mul_comm (v - k + 2)]
    exact key2
  have h4 : (Tᶜ).card + T.card = v * (v - 1) / 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ T
    rw [Fintype.card_fin] at this
    omega
  omega

theorem extendSat {v k : ℕ} : ∀ (d : ℕ) (S : Finset (Fin (v * (v - 1) / 2))),
    ¬ HasClique v k (pt S) → S.card + d = v * (v - 1) / 2 → ∃ T, S ⊆ T ∧ Sat v k T := by
  classical
  intro d
  induction d with
  | zero =>
    intro S hf hc
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
    refine ⟨S, Finset.Subset.refl S, hf, ?_⟩
    intro e he
    rw [hS] at he
    exact absurd (Finset.mem_univ e) he
  | succ d ih =>
    intro S hf hc
    by_cases hs : ∀ e, e ∉ S → HasClique v k (pt (insert e S))
    · exact ⟨S, Finset.Subset.refl S, hf, hs⟩
    · have hex : ∃ e, e ∉ S ∧ ¬ HasClique v k (pt (insert e S)) := by
        by_contra hcon
        apply hs
        intro e he
        by_contra h2
        exact hcon ⟨e, he, h2⟩
      obtain ⟨e, he, hfe⟩ := hex
      obtain ⟨T, hT, hsat⟩ := ih (insert e S) hfe (by
        rw [Finset.card_insert_of_notMem he]
        omega)
      exact ⟨T, (Finset.subset_insert e S).trans hT, hsat⟩


theorem pairsLe (v k : ℕ) (S : Finset (Fin v)) (hS : S.card = k) :
    ((S ×ˢ S).filter (fun p : Fin v × Fin v => (p.1 : ℕ) < (p.2 : ℕ))).card ≤ k * (k - 1) / 2 := by
  have h2 := Finset.card_le_card_of_injOn (fun p : Fin v × Fin v => ({p.1, p.2} : Finset (Fin v)))
    (t := S.powersetCard 2) (s := (S ×ˢ S).filter (fun p : Fin v × Fin v => (p.1 : ℕ) < (p.2 : ℕ)))
    (by
      intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (by intro h; have := congrArg Fin.val h; omega)⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hp.1.1
      · exact hp.1.2)
    (by
      intro p hp q hq hpq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp hq
      have a1 : p.1 ∈ ({q.1, q.2} : Finset (Fin v)) := by
        rw [← show ({p.1, p.2} : Finset (Fin v)) = {q.1, q.2} from hpq]; simp
      have a2 : p.2 ∈ ({q.1, q.2} : Finset (Fin v)) := by
        rw [← show ({p.1, p.2} : Finset (Fin v)) = {q.1, q.2} from hpq]; simp
      have b1 : q.1 ∈ ({p.1, p.2} : Finset (Fin v)) := by
        rw [show ({p.1, p.2} : Finset (Fin v)) = {q.1, q.2} from hpq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at a1 a2 b1
      apply Prod.ext <;> apply Fin.ext <;> omega)
  rw [Finset.card_powersetCard, hS, Nat.choose_two_right] at h2
  exact h2

theorem cliqueUp (v k : ℕ) (x y : Fin (v * (v - 1) / 2) → Bool)
    (hxy : ∀ e, x e = true → y e = true) (hx : (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) : (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  obtain ⟨S, hS, hSc⟩ := hx
  refine ⟨S, hS, fun i hi j hj hij => ?_⟩
  have hlt := edgeIdxLt hij j.isLt
  have h1 := hSc i hi j hj hij
  rw [getOfFn x _ hlt] at h1
  rw [getOfFn y _ hlt]
  exact hxy _ h1

theorem cliqueDown (v k l : ℕ) (hkl : k * (k - 1) / 2 ≤ l) (x : Fin (v * (v - 1) / 2) → Bool)
    (hx : (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) (hlx : l ≤ (List.ofFn x).count true) :
    ∃ x' : Fin (v * (v - 1) / 2) → Bool, (∀ e, x' e = true → x e = true) ∧
      (List.ofFn x').count true = l ∧ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x').getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  classical
  obtain ⟨S, hS, hSc⟩ := hx
  let T : Finset (Fin (v * (v - 1) / 2)) := Finset.univ.filter (fun e => x e = true)
  let E : Finset (Fin (v * (v - 1) / 2)) := Finset.univ.filter
    (fun e => ∃ i ∈ S, ∃ j ∈ S, (i : ℕ) < (j : ℕ) ∧ (e : ℕ) = (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ))
  have hET : E ⊆ T := by
    intro e he
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨i, hi, j, hj, hij, he⟩ := he
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hSc i hi j hj hij
    rw [← he, getOfFn x e e.2] at this
    exact this
  have hcountT : (List.ofFn x).count true = T.card := countCard x
  have hEcard : E.card ≤ k * (k - 1) / 2 := by
    let P := (S ×ˢ S).filter (fun p : Fin v × Fin v => (p.1 : ℕ) < (p.2 : ℕ))
    have h1 : E.card ≤ P.card := by
      calc E.card = (E.map Fin.valEmbedding).card := (Finset.card_map _).symm
        _ ≤ (P.image (fun p : Fin v × Fin v => (p.2 : ℕ) * ((p.2 : ℕ) - 1) / 2 + (p.1 : ℕ))).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [E, P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.valEmbedding_apply, Finset.mem_image, Finset.mem_product, Prod.exists] at hn ⊢
          obtain ⟨e, ⟨i, hi, j, hj, hij, he⟩, rfl⟩ := hn
          exact ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, he.symm⟩
        _ ≤ P.card := Finset.card_image_le
    exact h1.trans (pairsLe v k S hS)
  obtain ⟨U, hEU, hUT, hUc⟩ :=
    Finset.exists_subsuperset_card_eq hET (hEcard.trans hkl) (by omega)
  refine ⟨fun e => decide (e ∈ U), fun e he => ?_, ?_, S, hS, fun i hi j hj hij => ?_⟩
  · have := hUT (by simpa using he)
    simpa [T] using this
  · rw [countCard, ← hUc]
    congr 1
    ext e
    simp
  · have hlt := edgeIdxLt hij j.isLt
    rw [getOfFn _ _ hlt]
    simp only [decide_eq_true_eq]
    apply hEU
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, j, hj, hij, rfl⟩

theorem hasCliqueIff (v k : ℕ) (x : Fin (v * (v - 1) / 2) → Bool) : HasClique v k x ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor
  · rintro ⟨K, hK, hKe⟩
    refine ⟨K, hK, fun i hi j hj hij => ?_⟩
    have hlt := edgeIdxLt hij j.isLt
    rw [getOfFn x _ hlt]
    exact hKe i hi j hj (Fin.lt_def.mpr hij) ⟨_, hlt⟩ rfl
  · rintro ⟨K, hK, hKe⟩
    refine ⟨K, hK, fun a ha b hb hab e he => ?_⟩
    have hab' : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
    have hlt := edgeIdxLt hab' b.isLt
    have h1 := hKe a ha b hb hab'
    rw [getOfFn x _ hlt] at h1
    have he2 : e = ⟨(b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ), hlt⟩ := Fin.ext he
    rw [he2]
    exact h1

theorem satCover (v k : ℕ) (y : Fin (v * (v - 1) / 2) → Bool) (hy : ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) :
    ∃ Y : Fin (v * (v - 1) / 2) → Bool, (∀ e, y e = true → Y e = true) ∧ ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn Y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
      (Finset.univ.filter fun e => Y e = false).card ≤ (v - k + 2).choose 2 := by
  classical
  let S : Finset (Fin (v * (v - 1) / 2)) := Finset.univ.filter fun e => y e = true
  have hpt : pt S = y := by
    funext e
    cases hye : y e <;> simp [pt, S, hye]
  have hfree : ¬ HasClique v k (pt S) := by
    rw [hpt, hasCliqueIff]
    exact hy
  have hSc : S.card ≤ v * (v - 1) / 2 := by
    have := Finset.card_le_univ S
    rwa [Fintype.card_fin] at this
  obtain ⟨T, hST, hsat⟩ := extendSat (v * (v - 1) / 2 - S.card) S hfree (by omega)
  refine ⟨pt T, fun e he => ?_, ?_, ?_⟩
  · rw [ptTrue]
    apply hST
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact he
  · rw [← hasCliqueIff]
    exact hsat.1
  · have hb := satBound hsat
    have hcf := countFalse (pt T)
    have hct : (List.ofFn (pt T)).count true = T.card := by
      rw [countCard]
      congr 1
      ext e
      simp [ptTrue]
    omega

theorem cliqueBest (v k l w : ℕ) (h : Circuit) (hm : Monotone2 h) (hkl : k * (k - 1) / 2 ≤ l)
    (hl : ∀ x : Fin (v * (v - 1) / 2) → Bool, (List.ofFn x).count true = l →
      (h.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) :
    ∃ C : Circuit, Monotone2 C ∧
      C.size ≤ h.size + min (v * (v - 1) / 2 - l - 1) ((v - k + 2).choose 2) *
        Nat.card {y : Fin (v * (v - 1) / 2) → Bool //
          (l < (List.ofFn y).count true ∧ (List.ofFn y).count true ≤ l + w ∧ ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
            h.eval (List.ofFn y) = true) ∧
          ∀ z : Fin (v * (v - 1) / 2) → Bool,
            (l < (List.ofFn z).count true ∧ (List.ofFn z).count true ≤ l + w ∧ ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
              h.eval (List.ofFn z) = true) →
            (∀ e : Fin (v * (v - 1) / 2), y e = true → z e = true) → z = y} ∧
      ∀ x : Fin (v * (v - 1) / 2) → Bool, l ≤ (List.ofFn x).count true →
        (List.ofFn x).count true ≤ l + w → (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  refine generalB (v * (v - 1) / 2) l w _ (fun x => (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) h hm (cliqueUp v k)
    (fun x hx hlx => cliqueDown v k l hkl x hx hlx) hl (fun y hy => ?_)
  rcases Nat.le_total (v * (v - 1) / 2 - l - 1) ((v - k + 2).choose 2) with hmin | hmin
  · rw [Nat.min_eq_left hmin]
    refine ⟨y, fun _ he => he, hy.2.2.1, ?_⟩
    have hcf := countFalse y
    have hy1 := hy.1
    omega
  · rw [Nat.min_eq_right hmin]
    exact satCover v k y hy.2.2.1

theorem cliqueIff (v k l w s : ℕ) (hkl : k * (k - 1) / 2 ≤ l) :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin (v * (v - 1) / 2) → Bool, l ≤ (List.ofFn x).count true →
        (List.ofFn x).count true ≤ l + w → (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) ↔
    (∃ h : Circuit, Monotone2 h ∧
      (∀ x : Fin (v * (v - 1) / 2) → Bool, (List.ofFn x).count true = l →
        (h.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) ∧
      h.size + (v * (v - 1) / 2 - l - 1) *
        Nat.card {y : Fin (v * (v - 1) / 2) → Bool //
          (l < (List.ofFn y).count true ∧ (List.ofFn y).count true ≤ l + w ∧ ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
            h.eval (List.ofFn y) = true) ∧
          ∀ z : Fin (v * (v - 1) / 2) → Bool,
            (l < (List.ofFn z).count true ∧ (List.ofFn z).count true ≤ l + w ∧ ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
              h.eval (List.ofFn z) = true) →
            (∀ e : Fin (v * (v - 1) / 2), y e = true → z e = true) → z = y} ≤ s) :=
  generalIff (v * (v - 1) / 2) l w s (fun x => (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) (cliqueUp v k)
    (fun x hx hlx => cliqueDown v k l hkl x hx hlx)

end PEqualNP.Outside.L_meta_119405

open PEqualNP.Outside.L_meta_119405 in
theorem PEqualNP.Outside.L_meta_119405 :
∀ (v k l w : ℕ) (h : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.Monotone2 h → k * (k - 1) / 2 ≤ l →
  (∀ x : Fin (v * (v - 1) / 2) → Bool, (List.ofFn x).count true = l → (h.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ h.size + (v * (v - 1) / 2 - l - 1) *
      Nat.card {y : Fin (v * (v - 1) / 2) → Bool //
        (l < (List.ofFn y).count true ∧ (List.ofFn y).count true ≤ l + w ∧ ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧ h.eval (List.ofFn y) = true) ∧
        ∀ z : Fin (v * (v - 1) / 2) → Bool,
          (l < (List.ofFn z).count true ∧ (List.ofFn z).count true ≤ l + w ∧ ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧ h.eval (List.ofFn z) = true) →
          (∀ e : Fin (v * (v - 1) / 2), y e = true → z e = true) → z = y} ∧
    ∀ x : Fin (v * (v - 1) / 2) → Bool, l ≤ (List.ofFn x).count true → (List.ofFn x).count true ≤ l + w →
      (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  intro v k l w h hm hkl hl
  exact general (v * (v - 1) / 2) l w (fun x => (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) h hm (cliqueUp v k)
    (fun x hx hlx => cliqueDown v k l hkl x hx hlx) hl
