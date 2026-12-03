import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Outside.L_clb_241
import PEqualNP.Outside.L_clb_244

namespace PEqualNP.Outside.L_clb_235_aux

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

theorem isolateClique {v w L k : ℕ} (blk : Fin L → Fin w → Fin v) (t : Fin L)
    (htri : ∀ a b : Fin w, a ≠ b → ∀ z : Fin v, (∀ c : Fin w, blk t c ≠ z) →
      (∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧
        (∃ c₁ c₂ : Fin w, blk t₁ c₁ = blk t a ∧ blk t₁ c₂ = z)) →
      (∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧
        (∃ c₁ c₂ : Fin w, blk t₂ c₁ = blk t b ∧ blk t₂ c₂ = z)) → False)
    (A G : Fin v → Fin v → Prop)
    (hA : ∀ a b, G a b → A a b ∨ (∃ i j : Fin w, blk t i = a ∧ blk t j = b))
    (hprev : ∀ a b, A a b → ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧
      ∃ i j : Fin w, blk u i = a ∧ blk u j = b)
    (hn : ¬ ∃ S : Finset (Fin v), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → A a b) :
    (∃ S : Finset (Fin v), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → G a b) →
    ∃ S : Finset (Fin v), S.card = k ∧ (∀ a ∈ S, a ∈ Set.range (blk t)) ∧
      ∀ a ∈ S, ∀ b ∈ S, a < b → G a b := by
  classical
  rintro ⟨S, hcard, hG⟩
  have hnew : ∃ a ∈ S, ∃ b ∈ S, a < b ∧ ¬ A a b := by
    by_contra hnone
    apply hn
    refine ⟨S, hcard, ?_⟩
    intro a ha b hb hab
    by_contra hnot
    exact hnone ⟨a, ha, b, hb, hab, hnot⟩
  obtain ⟨a, ha, b, hb, hab, hnot⟩ := hnew
  obtain ⟨i, j, hi, hj⟩ := (hA a b (hG a ha b hb hab)).resolve_left hnot
  have hij : i ≠ j := by
    intro he
    exact (ne_of_lt hab) (hi.symm.trans ((congrArg (blk t) he).trans hj))
  refine ⟨S, hcard, ?_, hG⟩
  intro z hz
  by_contra hout
  have hne : ∀ c : Fin w, blk t c ≠ z := fun c hc => hout ⟨c, hc⟩
  have old : ∀ x ∈ S, ∀ d : Fin w, blk t d = x →
      ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧
        ∃ p q : Fin w, blk u p = blk t d ∧ blk u q = z := by
    intro x hx d hd
    rcases lt_or_gt_of_ne (fun he : x = z => hne d (hd.trans he)) with hxz | hzx
    · rcases hA x z (hG x hx z hz hxz) with haxz | ⟨p, q, hp, hq⟩
      · obtain ⟨u, hu, p, q, hp, hq⟩ := hprev x z haxz
        exact ⟨u, hu, p, q, hp.trans hd.symm, hq⟩
      · exact (hne q hq).elim
    · rcases hA z x (hG z hz x hx hzx) with hazx | ⟨p, q, hp, hq⟩
      · obtain ⟨u, hu, p, q, hp, hq⟩ := hprev z x hazx
        exact ⟨u, hu, q, p, hq.trans hd.symm, hp⟩
      · exact (hne p hp).elim
  exact htri i j hij z hne (old a ha i hi) (old b hb j hj)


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

theorem pullClique {v w L k : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {t : Fin L} {y : Fin (row w) → Bool} {G : Fin v → Fin v → Prop}
    (hed : ∀ i j (h : i < j), G (blk t i) (blk t j) → y (edge i j h) = true)
    (H : ∃ S : Finset (Fin v), S.card = k ∧ (∀ a ∈ S, a ∈ Set.range (blk t)) ∧
      ∀ a ∈ S, ∀ b ∈ S, a < b → G a b) : Clique w k y := by
  classical
  obtain ⟨S, hcard, hsub, hc⟩ := H
  have mono : StrictMono (blk t) := fun _ _ hlt => ord t _ _ hlt
  let emb : Fin w ↪ Fin v := ⟨blk t, mono.injective⟩
  let U : Finset (Fin w) := Finset.univ.filter fun a => blk t a ∈ S
  have hu (a : Fin w) : a ∈ U ↔ blk t a ∈ S := by simp [U]
  have hs : U.map emb = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, he⟩ := Finset.mem_map.mp ha
      exact he ▸ (hu b).1 hb
    · intro ha
      obtain ⟨b, hb⟩ := hsub a ha
      exact Finset.mem_map.mpr ⟨b, (hu b).2 (hb.symm ▸ ha), hb⟩
  have hU : U.card = k := by rw [← Finset.card_map (f := emb), hs, hcard]
  exact ⟨U, hU, fun a ha b hb hab => hed a b hab (hc _ ((hu a).1 ha) _ ((hu b).1 hb) (ord t a b hab))⟩


theorem solve (v w D B k s T : ℕ) (C : Circuit) (hk : 2 ≤ k) (hw : 1 ≤ w)
    (hD : 1 ≤ D) (hB : 1 ≤ B) (hv : 2 * w ^ 2 * (w * B) ^ D ≤ v)
    (hT : 2 ^ T * (D * B ^ 2 + 1) ≤ w * (w * B) ^ D * B ^ D)
    (hC : FanInTwo C) (hs : C.size ≤ s)
    (hn : (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T)
    (hCP : ∀ x, C.eval (List.ofFn x) = true ↔ Clique v k x) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ s + T + 3 ∧
      ∀ y, Q.eval (List.ofFn y) = true ↔ Clique w k y := by
  classical
  obtain ⟨L, blk, hL, hord, hdisj, htri⟩ := PEqualNP.Outside.L_clb_244 v w D B T hw hD hB hv hT
  have ord : OrderedFamily blk := hord
  have disj : DisjointFamily blk := hdisj
  let E : Fin (L + 1) → Fin (row v) → Bool := fun p => mask blk ord p.val
  have hE : ∀ (t : Fin L) (i : Fin (row v)),
      E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true := by
    intro t i hi
    obtain ⟨u, hu, hj⟩ := mask_spec.mp hi
    exact mask_spec.mpr ⟨u, Nat.lt_trans hu (Nat.lt_succ_self t.val), hj⟩
  obtain ⟨t, h, M, ht, hh, hM, hMs, htrue, hfalse⟩ :=
    PEqualNP.Outside.L_clb_241 (row v) L s T E (Clique v k) C hL hE
      (fun _ _ hz => clique_mono hz) (clique_empty hk) hC hs hn hCP
  obtain ⟨Q, hQ, hQs, hQeval⟩ := restrictCircuit M hM (selector blk ord t h)
  refine ⟨Q, hQ, by omega, ?_⟩
  intro y
  let x : Fin (row v) → Bool := fun i => (selector blk ord t h i).elim id y
  have active {i j} (hi : Corr blk ord t i j) : x i = y j := by
    simp only [x, select_active hi, Sum.elim_inr]
  have inactive {i} (hi : ¬ ∃ j, Corr blk ord t i j) : x i = h i := by
    simp only [x, select_inactive hi, Sum.elim_inl, id_eq]
  have hlo : ∀ i, h i = true → x i = true := by
    intro i hi
    have hoff : ¬ ∃ j, Corr blk ord t i j := by
      rintro ⟨j, hj⟩
      obtain ⟨u, hu, l, hl⟩ := mask_spec.mp (ht i hi)
      exact corr_disjoint disj (fun he => (ne_of_lt hu) (congrArg Fin.val he)) hl hj
    exact (inactive hoff).trans hi
  have hhi : ∀ i, x i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true := by
    intro i hi
    by_cases he : ∃ j, Corr blk ord t i j
    · exact mask_spec.mpr ⟨t, Nat.lt_succ_self _, he⟩
    · exact hE t i (ht i ((inactive he).symm.trans hi))
  have localEdge (a b : Fin w) (hab : a < b) :
      x (edge (blk t a) (blk t b) (ord t a b hab)) = y (edge a b hab) :=
    active ⟨a, b, hab, rfl, rfl⟩
  have mono : StrictMono (blk t) := ord t
  have hclique : Clique v k x ↔ Clique w k y := by
    constructor
    · intro hx
      let A (a b : Fin v) : Prop := ∃ hab : a < b, h (edge a b hab) = true
      let G (a b : Fin v) : Prop := ∃ hab : a < b, x (edge a b hab) = true
      have hA : ∀ a b, G a b → A a b ∨ (∃ i j : Fin w, blk t i = a ∧ blk t j = b) := by
        rintro a b ⟨hab, he⟩
        by_cases hm : ∃ j, Corr blk ord t (edge a b hab) j
        · obtain ⟨j, p, q, hpq, hidx, _⟩ := hm
          obtain ⟨hp, hq⟩ := edge_inj hidx
          exact Or.inr ⟨p, q, hp.symm, hq.symm⟩
        · exact Or.inl ⟨hab, (inactive hm).symm.trans he⟩
      have hprev : ∀ a b, A a b → ∃ u : Fin L, u.val < t.val ∧
          ∃ i j : Fin w, blk u i = a ∧ blk u j = b := by
        rintro a b ⟨hab, he⟩
        obtain ⟨u, hu, j, p, q, hpq, hidx, _⟩ := mask_spec.mp (ht _ he)
        obtain ⟨hp, hq⟩ := edge_inj hidx
        exact ⟨u, hu, p, q, hp.symm, hq.symm⟩
      have hno : ¬ ∃ S : Finset (Fin v), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → A a b := by
        rintro ⟨S, hS, he⟩
        refine hh ⟨S, hS, ?_⟩
        intro a ha b hb hab
        obtain ⟨_, hv⟩ := he a ha b hb hab
        exact hv
      apply pullClique (ord := ord) (t := t) (G := G)
      · rintro a b hab ⟨_, he⟩
        exact (localEdge a b hab).symm.trans he
      · apply isolateClique blk t (htri t) A G hA hprev hno
        obtain ⟨S, hS, he⟩ := hx
        exact ⟨S, hS, fun a ha b hb hab => ⟨hab, he a ha b hb hab⟩⟩
    · rintro ⟨S, hS, he⟩
      let emb : Fin w ↪ Fin v := ⟨blk t, mono.injective⟩
      refine ⟨S.map emb, by simpa only [Finset.card_map] using hS, ?_⟩
      intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hb
      have hpq : p < q := mono.lt_iff_lt.mp hab
      exact (localEdge p q hpq).trans (he p hp q hq hpq)
  rw [hQeval y]
  change M.eval (List.ofFn x) = true ↔ Clique w k y
  rw [← hclique]
  constructor
  · intro hMx
    by_contra hnot
    rw [hfalse x hlo hhi hnot] at hMx
    contradiction
  · exact htrue x hlo

end PEqualNP.Outside.L_clb_235_aux

theorem PEqualNP.Outside.L_clb_235 : ∀ (v w D B k s T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ k → 1 ≤ w → 1 ≤ D → 1 ≤ B → 2 * w ^ 2 * (w * B) ^ D ≤ v → 2 ^ T * (D * B ^ 2 + 1) ≤ w * (w * B) ^ D * B ^ D → PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ s + T + 3 ∧ ∀ y : Fin (w * (w - 1) / 2) → Bool, (M.eval (List.ofFn y) = true ↔ (∃ S : Finset (Fin w), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  intro v w D B k s T C hk hw hD hB hv hT hC hs hn hCP
  obtain ⟨Q, hQ, hQs, hEval⟩ := PEqualNP.Outside.L_clb_235_aux.solve v w D B k s T C
    hk hw hD hB hv hT hC hs hn (fun x => (hCP x).trans (PEqualNP.Outside.L_clb_235_aux.clique_iff x).symm)
  exact ⟨Q, hQ, hQs, fun y => (hEval y).trans (PEqualNP.Outside.L_clb_235_aux.clique_iff y)⟩
