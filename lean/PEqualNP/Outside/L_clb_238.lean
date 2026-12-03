import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Outside.L_clb_241
import PEqualNP.Outside.L_clb_239

namespace PEqualNP.Outside.L_clb_238

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def row (n : ℕ) : ℕ := n * (n - 1) / 2

theorem row_mono : Monotone row := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem row_succ (n : ℕ) : row (n + 1) = row n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold row
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

def edge {n : ℕ} (a b : Fin n) (hab : a < b) : Fin (row n) :=
  ⟨row b.val + a.val, by
    have h₁ : b.val + 1 ≤ n := b.isLt
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hab _) h₂⟩

theorem edge_inj {n : ℕ} {a b c d : Fin n} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have e : row b.val + a.val = row d.val + c.val := congrArg Fin.val h
  have sep : ∀ {i j k : Fin n}, i < j → j < k → row j.val + i.val < row k.val := by
    intro i j k hij hjk
    have h₁ : j.val + 1 ≤ k.val := hjk
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hij _) h₂
  have hbd : b = d := by
    rcases lt_trichotomy b d with hb | hb | hb
    · have := sep hab hb
      omega
    · exact hb
    · have := sep hcd hb
      omega
  subst d
  exact ⟨Fin.ext (by omega), rfl⟩

def Clique (n k : ℕ) (x : Fin (row n) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ hab : a < b, x (edge a b hab) = true

theorem clique_iff {n k : ℕ} (x : Fin (row n) → Bool) :
    Clique n k x ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, ?_⟩ <;> intro a ha b hb hab
  · change (List.ofFn x).getD (edge a b hab).val false = true
    simpa using h a ha b hb hab
  · have h' := h a ha b hb hab
    change (List.ofFn x).getD (edge a b hab).val false = true at h'
    simpa using h'

theorem clique_mono {n k : ℕ} {x y : Fin (row n) → Bool} (h : ∀ i, x i = true → y i = true) :
    Clique n k x → Clique n k y := by
  rintro ⟨S, hS, hed⟩
  exact ⟨S, hS, fun a ha b hb hab => h _ (hed a ha b hb hab)⟩

theorem clique_empty {n k : ℕ} (hk : 2 ≤ k) : ¬ Clique n k (fun _ => false) := by
  rintro ⟨S, hS, hed⟩
  have hcard : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hcard
  rcases lt_or_gt_of_ne hne with h | h
  · exact Bool.noConfusion (hed a ha b hb h)
  · exact Bool.noConfusion (hed b hb a ha h)

open PEqualNP.Outside.L_clb_241 in
theorem restrictCircuit {n m : ℕ} (C : Circuit) (hC : Monotone2 C)
    (f : Fin n → Sum Bool (Fin m)) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ C.size + 2 ∧
      ∀ y : Fin m → Bool,
        Q.eval (List.ofFn y) = C.eval (List.ofFn (fun i => (f i).elim id y)) := by
  let ren (i : ℕ) : ℕ :=
    if h : i < n then
      (f ⟨i, h⟩).elim (fun b => if b then m else m + 1) Fin.val
    else m + 2 + (i - n)
  let gate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩
  let gt : Gate := ⟨GateOp.and, []⟩
  let gf : Gate := ⟨GateOp.or, []⟩
  refine ⟨⟨gt :: gf :: C.gates.map gate, ren C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ gt :: gf :: C.gates.map gate at hg
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [gt]
    · simp [gf]
    · simpa [gate] using hC a ha
  · change (gt :: gf :: C.gates.map gate).length ≤ C.gates.length + 2
    simp
  · intro y
    have replay : ∀ (gs : List Gate) (u w : List Bool),
        n ≤ w.length → u.length + n = w.length + (m + 2) →
        (∀ i, u.getD (ren i) false = w.getD i false) →
        ∀ i, ((gs.map gate).foldl stp u).getD (ren i) false =
          (gs.foldl stp w).getD i false := by
      intro gs
      induction gs with
      | nil => intro u w _ _ h i; exact h i
      | cons g gs ih =>
        intro u w hw hlen h i
        let b := g.op.eval (g.inputs.map fun j => w.getD j false)
        have hmap : (gate g).inputs.map (fun j => u.getD j false) =
            g.inputs.map (fun j => w.getD j false) := by
          change (g.inputs.map ren).map (fun j => u.getD j false) = _
          rw [List.map_map]
          exact congrArg (fun k : ℕ → Bool => g.inputs.map k) (funext h)
        have hstep : stp u (gate g) = u ++ [b] := by
          change u ++ [g.op.eval ((gate g).inputs.map fun j => u.getD j false)] = _
          rw [hmap]
        simp only [List.map_cons, List.foldl_cons, hstep]
        change ((gs.map gate).foldl stp (u ++ [b])).getD (ren i) false =
          (gs.foldl stp (w ++ [b])).getD i false
        apply ih (u ++ [b]) (w ++ [b])
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · intro j
          have hren : j < n → ren j < m + 2 := by
            intro hj
            simp only [ren, dif_pos hj]
            cases f ⟨j, hj⟩ with
            | inl a => cases a <;> simp <;> omega
            | inr a => exact Nat.lt_trans a.isLt (by omega)
          have hshift : n ≤ j → ren j + n = m + 2 + j := by
            intro hj
            simp only [ren, dif_neg (Nat.not_lt_of_ge hj)]
            omega
          by_cases hj : j < w.length
          · have hu : ren j < u.length := by
              by_cases hn : j < n
              · have := hren hn
                omega
              · have := hshift (by omega)
                omega
            rw [getD_snoc_lt _ _ _ hu, getD_snoc_lt _ _ _ hj, h]
          · have hs := hshift (by omega)
            by_cases he : j = w.length
            · have hu : ren j = u.length := by omega
              rw [hu, he, getD_snoc_eq, getD_snoc_eq]
            · have hu : (u ++ [b]).length ≤ ren j := by
                simp only [List.length_append, List.length_singleton]; omega
              have hw' : (w ++ [b]).length ≤ j := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [getD_ge _ _ hu, getD_ge _ _ hw']
    have base : ∀ i,
        (((List.ofFn y) ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y)).getD i false := by
      intro i
      let u := List.ofFn y
      let w := List.ofFn (fun j => (f j).elim id y)
      have hu : u.length = m := List.length_ofFn
      have hw : w.length = n := List.length_ofFn
      change ((u ++ [true]) ++ [false]).getD (ren i) false = w.getD i false
      by_cases hi : i < n
      · have hi' : i < w.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        change ((u ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y))[i]'hi'
        rw [List.getElem_ofFn]
        simp only [ren, dif_pos hi]
        cases hf : f ⟨i, hi⟩ with
        | inl a =>
          cases a with
          | false =>
            change ((u ++ [true]) ++ [false]).getD (m + 1) false = false
            have hl : (u ++ [true]).length = m + 1 := by simp [hu]
            rw [← hl, getD_snoc_eq]
          | true =>
            change ((u ++ [true]) ++ [false]).getD m false = true
            have hl : m < (u ++ [true]).length := by simp [hu]
            rw [getD_snoc_lt _ _ _ hl, ← hu, getD_snoc_eq]
        | inr a =>
          change ((u ++ [true]) ++ [false]).getD a.val false = y a
          have ha : a.val < u.length := by rw [hu]; exact a.isLt
          have ha' : a.val < (u ++ [true]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [getD_snoc_lt _ _ _ ha', getD_snoc_lt _ _ _ ha, List.getD_eq_getElem _ _ ha]
          change (List.ofFn y)[a.val]'ha = y a
          rw [List.getElem_ofFn]
      · simp only [ren, dif_neg hi]
        rw [getD_ge w i (by omega), getD_ge _ _ (by simp [hu] <;> omega)]
    change (((gt :: gf :: C.gates.map gate).foldl stp (List.ofFn y))).getD
      (ren C.output) false =
      (C.gates.foldl stp (List.ofFn (fun i => (f i).elim id y))).getD C.output false
    change ((C.gates.map gate).foldl stp ((List.ofFn y ++ [true]) ++ [false])).getD
      (ren C.output) false = _
    exact replay C.gates _ _ (by simp) (by simp <;> omega) base C.output

abbrev OrderedFamily {v w L : ℕ} (blk : Fin L → Fin w → Fin v) :=
  ∀ t a b, a < b → blk t a < blk t b

abbrev DisjointFamily {v w L : ℕ} (blk : Fin L → Fin w → Fin v) :=
  ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂, a₁ ≠ b₁ →
    blk t₁ a₁ = blk t₂ a₂ → blk t₁ b₁ = blk t₂ b₂ → False

def Corr {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (t : Fin L) (i : Fin (row v)) (j : Fin (row w)) : Prop :=
  ∃ a b : Fin w, ∃ h : a < b, i = edge (blk t a) (blk t b) (ord t a b h) ∧ j = edge a b h

theorem corr_unique {v w L : ℕ} {blk : Fin L → Fin w → Fin v}
    {ord : OrderedFamily blk} {t : Fin L} {i : Fin (row v)} {j j' : Fin (row w)}
    (h : Corr blk ord t i j) (h' : Corr blk ord t i j') : j = j' := by
  obtain ⟨a, b, hab, he, hj⟩ := h
  obtain ⟨c, d, hcd, he', hj'⟩ := h'
  have mono : StrictMono (blk t) := fun _ _ hlt => ord t _ _ hlt
  have hinj := mono.injective
  obtain ⟨ha, hb⟩ := edge_inj (he.symm.trans he')
  cases hinj ha
  cases hinj hb
  exact hj.trans hj'.symm

theorem corr_disjoint {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    (disj : DisjointFamily blk) {t u : Fin L} (hne : t ≠ u)
    {i : Fin (row v)} {j l : Fin (row w)} (h : Corr blk ord t i j) (h' : Corr blk ord u i l) : False := by
  obtain ⟨a, b, hab, hi, _⟩ := h
  obtain ⟨c, d, hcd, hi', _⟩ := h'
  obtain ⟨ea, eb⟩ := edge_inj (hi.symm.trans hi')
  exact disj t u hne a b c d hab.ne ea eb

noncomputable def mask {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (p : ℕ) (i : Fin (row v)) : Bool := by
  classical
  exact decide (∃ t : Fin L, t.val < p ∧ ∃ j, Corr blk ord t i j)

theorem mask_spec {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {p : ℕ} {i : Fin (row v)} : mask blk ord p i = true ↔
    ∃ t : Fin L, t.val < p ∧ ∃ j, Corr blk ord t i j := by
  classical
  simp [mask]

noncomputable def selector {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (t : Fin L) (h : Fin (row v) → Bool) (i : Fin (row v)) : Sum Bool (Fin (row w)) := by
  classical
  exact if H : ∃ j, Corr blk ord t i j then .inr (Classical.choose H) else .inl (h i)

theorem select_active {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {t : Fin L} {h : Fin (row v) → Bool} {i : Fin (row v)} {j : Fin (row w)}
    (hi : Corr blk ord t i j) : selector blk ord t h i = .inr j := by
  classical
  unfold selector
  rw [dif_pos (show ∃ l, Corr blk ord t i l from ⟨j, hi⟩)]
  exact congrArg Sum.inr (corr_unique (Classical.choose_spec _) hi)

theorem select_inactive {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {t : Fin L} {h : Fin (row v) → Bool} {i : Fin (row v)}
    (hi : ¬ ∃ j, Corr blk ord t i j) : selector blk ord t h i = .inl (h i) := by
  classical
  simp [selector, hi]


theorem getD_edge {n : ℕ} (x : Fin (row n) → Bool) (a b : Fin n) (hab : a < b) :
    (List.ofFn x).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = x (edge a b hab) := by
  change (List.ofFn x).getD (edge a b hab).val false = _
  simp

theorem solve (v w L k s size_cap T : ℕ) (B : Fin L → Fin w → Fin v) (C : Circuit)
    (hs1 : 1 ≤ s) (hsk : s < k) (hTL : 2 ^ T ≤ L)
    (ord : OrderedFamily B) (disj : DisjointFamily B)
    (hloc : ∀ t : Fin L, ∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₁ c₁ = B t a ∧ B t₁ c₂ = z)) → (∀ z ∈ S, ∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₂ c₁ = B t b ∧ B t₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ t₃ : Fin L, (t₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₃ c₁ = z₁ ∧ B t₃ c₂ = z₂)) → False)
    (hC : FanInTwo C) (hs : C.size ≤ size_cap)
    (hn : (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T)
    (hCP : ∀ x, C.eval (List.ofFn x) = true ↔ Clique v k x) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ size_cap + T + 3 ∧
      (∀ y : Fin (row w) → Bool, (∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = true) ∧
      (∀ y : Fin (row w) → Bool, (¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = false) := by
  classical
  have hk : 2 ≤ k := by omega
  let E : Fin (L + 1) → Fin (row v) → Bool := fun p => mask B ord p.val
  have hE : ∀ (t : Fin L) (i : Fin (row v)),
      E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true := by
    intro t i hi
    obtain ⟨u, hu, hj⟩ := mask_spec.mp hi
    exact mask_spec.mpr ⟨u, Nat.lt_trans hu (Nat.lt_succ_self t.val), hj⟩
  obtain ⟨t, h, M, ht, hh, hM, hMs, htrue, hfalse⟩ :=
    PEqualNP.Outside.L_clb_241 (row v) L size_cap T E (Clique v k) C hTL hE
      (fun _ _ hz => clique_mono hz) (clique_empty hk) hC hs hn hCP
  obtain ⟨Q, hQ, hQs, hQeval⟩ := restrictCircuit M hM (selector B ord t h)
  refine ⟨Q, hQ, by omega, ?_⟩
  have key : ∀ y : Fin (row w) → Bool,
      Q.eval (List.ofFn y) = M.eval (List.ofFn (fun i => (selector B ord t h i).elim id y)) ∧
      ((∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        M.eval (List.ofFn (fun i => (selector B ord t h i).elim id y)) = true) ∧
      ((¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        M.eval (List.ofFn (fun i => (selector B ord t h i).elim id y)) = false) := by
    intro y
    refine ⟨hQeval y, ?_⟩
    let x : Fin (row v) → Bool := fun i => (selector B ord t h i).elim id y
    change ((∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn x) = true) ∧
      ((¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn x) = false)
    have active {i j} (hi : Corr B ord t i j) : x i = y j := by
      simp only [x, select_active hi, Sum.elim_inr]
    have inactive {i} (hi : ¬ ∃ j, Corr B ord t i j) : x i = h i := by
      simp only [x, select_inactive hi, Sum.elim_inl, id_eq]
    have hlo : ∀ i, h i = true → x i = true := by
      intro i hi
      have hoff : ¬ ∃ j, Corr B ord t i j := by
        rintro ⟨j, hj⟩
        obtain ⟨u, hu, l, hl⟩ := mask_spec.mp (ht i hi)
        exact corr_disjoint disj (fun he => (ne_of_lt hu) (congrArg Fin.val he)) hl hj
      exact (inactive hoff).trans hi
    have hhi : ∀ i, x i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true := by
      intro i hi
      by_cases he : ∃ j, Corr B ord t i j
      · exact mask_spec.mpr ⟨t, Nat.lt_succ_self _, he⟩
      · exact hE t i (ht i ((inactive he).symm.trans hi))
    have localEdge (a b : Fin w) (hab : a < b) :
        x (edge (B t a) (B t b) (ord t a b hab)) = y (edge a b hab) :=
      active ⟨a, b, hab, rfl, rfl⟩
    have hsupp : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j) := by
      intro i j hij he
      rw [getD_edge h i j hij] at he
      obtain ⟨u, hu, jj, p, q, hpq, hidx, _⟩ := mask_spec.mp (ht _ he)
      obtain ⟨hp, hq⟩ := edge_inj hidx
      exact ⟨u, hu, p, q, hp.symm, hq.symm⟩
    have hfree : ¬ ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true :=
      fun hc => hh ((clique_iff h).mpr hc)
    have hyx : ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true → (List.ofFn x).getD ((B t b : ℕ) * ((B t b : ℕ) - 1) / 2 + (B t a : ℕ)) false = true := by
      intro a b hab he
      rw [getD_edge y a b hab] at he
      rw [getD_edge x (B t a) (B t b) (ord t a b hab), localEdge a b hab]
      exact he
    have hx : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ∨ ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ B t a = i ∧ B t b = j ∧ (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true := by
      intro i j hij he
      rw [getD_edge x i j hij] at he
      by_cases hm : ∃ jj, Corr B ord t (edge i j hij) jj
      · obtain ⟨jj, p, q, hpq, hidx, hjj⟩ := hm
        have hact := active (i := edge i j hij) (j := jj) ⟨p, q, hpq, hidx, hjj⟩
        obtain ⟨hp, hq⟩ := edge_inj hidx
        refine Or.inr ⟨p, q, hpq, hp.symm, hq.symm, ?_⟩
        rw [getD_edge y p q hpq, ← hjj, ← hact]
        exact he
      · left
        rw [getD_edge h i j hij, ← inactive hm]
        exact he
    obtain ⟨up, down⟩ := PEqualNP.Outside.L_clb_239 v w L k s B t h x y hs1 hsk ord disj
      (hloc t) hsupp hfree hyx hx
    constructor
    · intro hy
      exact htrue x hlo ((clique_iff x).mpr (up hy))
    · intro hy
      exact hfalse x hlo hhi (fun hc => hy (down ((clique_iff x).mp hc)))
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [(key y).1]; exact (key y).2.1 hy
  · rw [(key y).1]; exact (key y).2.2 hy

end PEqualNP.Outside.L_clb_238

theorem PEqualNP.Outside.L_clb_238 : (∀ (v w L k s size_cap T : ℕ) (B : Fin L → Fin w → Fin v) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ s → s < k → 2 ^ T ≤ L → (∀ t : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (B t a : ℕ) < (B t b : ℕ)) → (∀ t₁ t₂ : Fin L, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → B t₁ a₁ = B t₂ a₂ → B t₁ b₁ = B t₂ b₂ → False) → (∀ t : Fin L, ∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₁ c₁ = B t a ∧ B t₁ c₂ = z)) → (∀ z ∈ S, ∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₂ c₁ = B t b ∧ B t₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ t₃ : Fin L, (t₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₃ c₁ = z₁ ∧ B t₃ c₂ = z₂)) → False) → PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ size_cap → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ size_cap + T + 3 ∧ (∀ y : Fin (w * (w - 1) / 2) → Bool, (∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = true) ∧ (∀ y : Fin (w * (w - 1) / 2) → Bool, (¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = false)) := by
  intro v w L k s size_cap T B C hs1 hsk hTL hord hdisj hloc hC hs hn hCP
  exact PEqualNP.Outside.L_clb_238.solve v w L k s size_cap T B C hs1 hsk hTL hord hdisj hloc hC hs hn
    (fun x => (hCP x).trans (PEqualNP.Outside.L_clb_238.clique_iff x).symm)
