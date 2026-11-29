import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace PEqualNP.Outside.L_pcx_627_aux

def col (h : ℤ) : Fin 3 := Fin.ofNat 3 ((h % 3).toNat)

lemma col_val (h : ℤ) : (col h).val = (h % 3).toNat := by
  have h1 : 0 ≤ h % 3 := Int.emod_nonneg h (by decide)
  have h2 : h % 3 < 3 := Int.emod_lt_of_pos h (by decide)
  have h3 : (h % 3).toNat < 3 := by omega
  simp [col, Fin.ofNat, Nat.mod_eq_of_lt h3]

lemma col_eq_iff (a b : ℤ) : col a = col b ↔ a % 3 = b % 3 := by
  have ha1 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have ha2 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hb1 : 0 ≤ b % 3 := Int.emod_nonneg b (by decide)
  have hb2 : b % 3 < 3 := Int.emod_lt_of_pos b (by decide)
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [col_val, col_val] at hv
    omega
  · intro h
    apply Fin.ext
    rw [col_val, col_val, h]

lemma col_ne_of_abs_one (a b : ℤ) (h : |a - b| = 1) : col a ≠ col b := by
  intro heq
  rw [col_eq_iff] at heq
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1 <;> omega

lemma eq_of_abs_one_col_eq (a b c : ℤ) (ha : |a - c| = 1) (hb : |b - c| = 1) (hcol : col a = col b) :
    a = b := by
  rw [col_eq_iff] at hcol
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha with h1 | h1 <;>
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hb with h2 | h2 <;> omega

lemma exists_step_two (a : ℤ) (c : Fin 3) (hne : c ≠ col a) :
    ∃ δ : ℤ, (δ = 2 ∨ δ = -2) ∧ col (a + δ) = c := by
  have h1 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have h2 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hc : c.val < 3 := c.isLt
  have hne' : c.val ≠ (a % 3).toNat := fun h => hne (Fin.ext (by rw [col_val]; exact h))
  by_cases hplus : ((a + 2) % 3).toNat = c.val
  · refine ⟨2, Or.inl rfl, Fin.ext ?_⟩
    rw [col_val]; exact hplus
  · refine ⟨-2, Or.inr rfl, Fin.ext ?_⟩
    rw [col_val]; omega

lemma walk_height_bound {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → ℤ}
    (hf : ∀ u v, G.Adj u v → |f u - f v| = 1) {u v : Fin n} (p : G.Walk u v) :
    |f u - f v| ≤ (p.length : ℤ) ∧ (f u - f v - (p.length : ℤ)) % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hab := hf a b hadj
    rcases ih with ⟨h1, h2⟩
    have hlen : ((SimpleGraph.Walk.cons hadj p).length : ℤ) = (p.length : ℤ) + 1 := by simp
    rw [hlen]
    have hcases : f a - f b = 1 ∨ f a - f b = -1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hab with h | h
      · exact Or.inl h
      · exact Or.inr h
    constructor
    · have htri : |f a - f c| ≤ |f a - f b| + |f b - f c| := by
        have : f a - f c = (f a - f b) + (f b - f c) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    · rcases hcases with h | h <;> omega

lemma dist_height_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {f : Fin n → ℤ} (hf : ∀ u v, G.Adj u v → |f u - f v| = 1) (u v : Fin n) :
    |f u - f v| ≤ (G.dist u v : ℤ) ∧ (f u - f v - (G.dist u v : ℤ)) % 2 = 0 := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  have h := walk_height_bound hf p
  rw [hp] at h
  exact h

lemma dist_self_zero {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : G.dist u u = 0 :=
  Nat.eq_zero_of_le_zero (SimpleGraph.dist_le SimpleGraph.Walk.nil)

lemma dist_symm_eq {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (u v : Fin n) :
    G.dist u v = G.dist v u := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (hconn v u).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le p.reverse
    rw [SimpleGraph.Walk.length_reverse, hp] at hle
    exact hle
  · obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le p.reverse
    rw [SimpleGraph.Walk.length_reverse, hp] at hle
    exact hle

lemma dist_tri_le {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (u v w : Fin n) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hconn v w).exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at hle
  exact hle

lemma dist_adj_diff {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (x u v : Fin n) (hadj : G.Adj u v) :
    |(G.dist x u : ℤ) - (G.dist x v : ℤ)| ≤ 1 := by
  have h1 : G.dist x v ≤ G.dist x u + 1 := by
    have hle := dist_tri_le hconn x u v
    have huv : G.dist u v ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    omega
  have h2 : G.dist x u ≤ G.dist x v + 1 := by
    have hle := dist_tri_le hconn x v u
    have hvu : G.dist v u ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
    omega
  rw [abs_le]; omega

lemma sum_sub_fin_eq (M r : ℕ) (hr : r ≤ M) :
    ∑ z : Fin M, (r - (z.val + 1)) = r * (r - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ M := Nat.le_of_succ_le hr
    have hih := ih hr'
    have hstep : ∑ z : Fin M, ((r + 1) - (z.val + 1)) =
        ∑ z : Fin M, ((r - (z.val + 1)) + if z.val < r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z.val < r <;> simp [hz] <;> omega
    rw [hstep, Finset.sum_add_distrib, hih]
    have hcnt : ∑ z : Fin M, (if z.val < r then (1 : ℕ) else 0) = r := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : (Finset.univ.filter (fun z : Fin M => z.val < r)).card =
          (Finset.range r).card := by
        apply Finset.card_bij (fun z _ => z.val)
        · intro z hz; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hz).2
        · intro z1 _ z2 _ he; exact Fin.ext he
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcnt]
    have heven : 2 ∣ r * (r - 1) := by
      rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨m * (r - 1), ?_⟩; rw [hm]; ring
      · cases m with
        | zero => simp [hm]
        | succ m' =>
          refine ⟨(2 * (m' + 1) + 1) * (m' + 1), ?_⟩
          have hr1 : r - 1 = 2 * (m' + 1) := by omega
          rw [hr1, hm]; ring
    have heven2 : 2 ∣ (r + 1) * r := by
      rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨(r + 1) * m, ?_⟩; rw [hm]; ring
      · refine ⟨(m + 1) * r, ?_⟩
        have hr1 : r + 1 = 2 * (m + 1) := by omega
        rw [hr1]; ring
    have h1 := Nat.mul_div_cancel' heven
    have h2 := Nat.mul_div_cancel' heven2
    cases r with
    | zero => simp
    | succ r' =>
      have hmul : (r' + 1) * r' + 2 * (r' + 1) = (r' + 1 + 1) * (r' + 1) := by ring
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢
      omega

lemma multi_step_up {α : Type} [Fintype α] [DecidableEq α] (Adj : α → α → Prop)
    (hsym : ∀ x y, Adj x y → Adj y x) (hirr : ∀ x, ¬ Adj x x)
    (h1 h2 : α → ℤ)
    (hadj1 : ∀ x y, Adj x y → |h1 x - h1 y| = 1)
    (hadj2 : ∀ x y, Adj x y → |h2 x - h2 y| = 1)
    (hle : ∀ x, h1 x ≤ h2 x)
    (hpar : ∀ x, (h2 x - h1 x) % 2 = 0) :
    let D := ∑ x : α, (h2 x - h1 x).natAbs / 2
    ∃ L : ℕ → α → ℤ,
      L 0 = h1 ∧
      L D = h2 ∧
      (∀ s ≤ D, ∀ x y, Adj x y → |L s x - L s y| = 1) ∧
      (∀ s ≤ D, ∀ x, h1 x = h2 x → L s x = h1 x) ∧
      (∀ s < D, ∃ v, L (s + 1) v = L s v + 2 ∧ ∀ w, w ≠ v → L (s + 1) w = L s w) := by
  intro D
  suffices hgen : ∀ (d : ℕ) (h1 : α → ℤ),
      (∀ x y, Adj x y → |h1 x - h1 y| = 1) →
      (∀ x, h1 x ≤ h2 x) →
      (∀ x, (h2 x - h1 x) % 2 = 0) →
      (∑ x : α, (h2 x - h1 x).natAbs / 2) = d →
      ∃ L : ℕ → α → ℤ,
        L 0 = h1 ∧
        L d = h2 ∧
        (∀ s ≤ d, ∀ x y, Adj x y → |L s x - L s y| = 1) ∧
        (∀ s ≤ d, ∀ x, h1 x = h2 x → L s x = h1 x) ∧
        (∀ s < d, ∃ v, L (s + 1) v = L s v + 2 ∧ ∀ w, w ≠ v → L (s + 1) w = L s w) from
    hgen D h1 hadj1 hle hpar rfl
  intro d
  induction d with
  | zero =>
    intro h1 hadj1 hle hpar hsum
    have heq : h1 = h2 := by
      funext x
      have h0 : (h2 x - h1 x).natAbs / 2 = 0 := by
        have hle_sum : (h2 x - h1 x).natAbs / 2 ≤ ∑ y : α, (h2 y - h1 y).natAbs / 2 :=
          Finset.single_le_sum (f := fun y : α => (h2 y - h1 y).natAbs / 2) (fun y _ => Nat.zero_le _) (Finset.mem_univ x)
        omega
      have hx1 := hle x
      have hx2 := hpar x
      omega
    refine ⟨fun _ => h1, rfl, heq, ?_, ?_, ?_⟩
    · intro _ _ x y hxy; exact hadj1 x y hxy
    · intro _ _ _ _; rfl
    · intro s hs; omega
  | succ d ih =>
    intro h1 hadj1 hle hpar hsum
    set S := Finset.univ.filter (fun x : α => h1 x < h2 x)
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∑ x : α, (h2 x - h1 x).natAbs / 2 = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hnx : ¬ (h1 x < h2 x) := by
          intro hlt
          have : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
          rw [hempty] at this; exact Finset.notMem_empty x this
        have hx1 := hle x
        have hx2 : h1 x = h2 x := by omega
        simp [hx2]
      omega
    obtain ⟨v0, hv0S, hv0min⟩ := Finset.exists_min_image S h1 hne
    have hv0lt : h1 v0 < h2 v0 := (Finset.mem_filter.mp hv0S).2
    let h1' : α → ℤ := fun x => if x = v0 then h1 x + 2 else h1 x
    have hle' : ∀ x, h1' x ≤ h2 x := by
      intro x
      by_cases hx : x = v0
      · subst hx; simp only [h1', ↓reduceIte]; have := hpar x; omega
      · simp only [h1', hx, ↓reduceIte]; exact hle x
    have hpar' : ∀ x, (h2 x - h1' x) % 2 = 0 := by
      intro x
      by_cases hx : x = v0
      · subst hx; simp only [h1', ↓reduceIte]; have := hpar x; omega
      · simp only [h1', hx, ↓reduceIte]; exact hpar x
    have hadj1' : ∀ x y, Adj x y → |h1' x - h1' y| = 1 := by
      intro x y hxy
      have h1xy := hadj1 x y hxy
      have h2xy := hadj2 x y hxy
      by_cases hx : x = v0
      · have hy : y ≠ v0 := by intro he; rw [hx, he] at hxy; exact hirr v0 hxy
        simp only [h1', hx, hy, ↓reduceIte]
        have hdiff : h1 y = h1 v0 + 1 := by
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hx ▸ h1xy) with h | h
          · exfalso
            by_cases hyS : y ∈ S
            · have := hv0min y hyS; omega
            · have hy_eq : h2 y = h1 y := by
                have hny : ¬ (h1 y < h2 y) := fun hlt => hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩)
                have := hle y; omega
              have hv0p := hpar v0
              rw [hx] at h2xy
              rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2xy with h' | h' <;> omega
          · omega
        rw [hdiff]; norm_num
      · by_cases hy : y = v0
        · simp only [h1', hx, hy, ↓reduceIte]
          have hdiff : h1 x = h1 v0 + 1 := by
            rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hy ▸ h1xy) with h | h
            · omega
            · exfalso
              by_cases hxS : x ∈ S
              · have := hv0min x hxS; omega
              · have hx_eq : h2 x = h1 x := by
                  have hnx : ¬ (h1 x < h2 x) := fun hlt => hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
                  have := hle x; omega
                have hv0p := hpar v0
                rw [hy] at h2xy
                rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2xy with h' | h' <;> omega
          rw [hdiff]; norm_num
        · simp only [h1', hx, hy, ↓reduceIte]
          exact h1xy
    have hsum' : (∑ x : α, (h2 x - h1' x).natAbs / 2) = d := by
      have hsplit : ∑ x : α, (h2 x - h1 x).natAbs / 2 =
          (h2 v0 - h1 v0).natAbs / 2 + ∑ x ∈ Finset.univ.erase v0, (h2 x - h1 x).natAbs / 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)).symm
      have hsplit' : ∑ x : α, (h2 x - h1' x).natAbs / 2 =
          (h2 v0 - h1' v0).natAbs / 2 + ∑ x ∈ Finset.univ.erase v0, (h2 x - h1' x).natAbs / 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)).symm
      have herase : ∑ x ∈ Finset.univ.erase v0, (h2 x - h1' x).natAbs / 2 =
          ∑ x ∈ Finset.univ.erase v0, (h2 x - h1 x).natAbs / 2 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne_x : x ≠ v0 := (Finset.mem_erase.mp hx).1
        simp [h1', hne_x]
      have hv0drop : (h2 v0 - h1 v0).natAbs / 2 = (h2 v0 - h1' v0).natAbs / 2 + 1 := by
        simp only [h1', ↓reduceIte]
        have := hpar v0
        omega
      omega
    obtain ⟨L', hL'0, hL'd, hL'adj, hL'fix, hL'step⟩ := ih h1' hadj1' hle' hpar' hsum'
    let L : ℕ → α → ℤ := fun s => match s with | 0 => h1 | s' + 1 => L' s'
    refine ⟨L, rfl, hL'd, ?_, ?_, ?_⟩
    · intro s hs x y hxy
      cases s with
      | zero => exact hadj1 x y hxy
      | succ s' => exact hL'adj s' (Nat.le_of_succ_le_succ hs) x y hxy
    · intro s hs x hfix
      cases s with
      | zero => rfl
      | succ s' =>
        have hne_x : x ≠ v0 := by intro he; subst he; omega
        have hx1' : h1' x = h1 x := by simp [h1', hne_x]
        have hfix' : h1' x = h2 x := hx1'.trans hfix
        exact (hL'fix s' (Nat.le_of_succ_le_succ hs) x hfix').trans hx1'
    · intro s hs
      cases s with
      | zero =>
        refine ⟨v0, ?_, ?_⟩
        · dsimp only [L]; rw [hL'0]; simp [h1']
        · intro w hw; dsimp only [L]; rw [hL'0]; simp [h1', hw]
      | succ s' =>
        exact hL'step s' (Nat.lt_of_succ_lt_succ hs)

lemma main_thm (n k M : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n) (H : Fin n → ℤ)
    (hM : 0 < M) (hconn : G.Connected) (hinj : Function.Injective p)
    (hH : ∀ v w, G.Adj v w → |H v - H w| = 1) :
    let P := Fin (k + 1)
    let V := Sum (Fin n) (Sum (P × Fin M) (Fin 3))
    let site := fun (i : P) (j : Fin (M + 1)) =>
      Fin.cases (motive := fun _ => V) (.inl (p i)) (fun z => .inr (.inl (i, z))) j
    let pal := fun c : Fin 3 => (Sum.inr (Sum.inr c) : V)
    let good := fun f : V → Fin 3 =>
      (∀ v w, G.Adj v w → f (.inl v) ≠ f (.inl w)) ∧
      (∀ i (j : Fin M), f (site i j.castSucc) ≠ f (site i j.succ)) ∧
      (∀ c d, c ≠ d → f (pal c) ≠ f (pal d)) ∧
      ∀ i c, c ≠ col (H (p i) + M) → f (site i (Fin.last M)) ≠ f (pal c)
    let a := fun i v => (((G.dist (p i) v : ℤ) + H v - H (p i)) / 2).toNat
    ∀ (s : P → ℕ), (∀ i, s i ≤ M) → ∀ B : ℕ,
      let ht := fun i => H (p i) + 2 * (s i : ℤ)
      let fit := ∀ i j, |ht i - ht j| ≤ (G.dist (p i) (p j) : ℤ)
      let cost := ((List.finRange n).map (fun v =>
        (Finset.univ : Finset P).sup (fun i => s i - a i v))).sum +
        ((List.finRange (k + 1)).map (fun i => s i * (s i - 1) / 2)).sum
      (∃ t ≤ B, ∃ f : ℕ → V → Fin 3,
        (∀ v, f 0 (.inl v) = col (H v)) ∧
        (∀ c, f 0 (pal c) = c ∧ f t (pal c) = c) ∧
        (∀ i j, let h := H (p i) + (j.val : ℤ)
          f 0 (site i j) = col h ∧ f t (site i j) = col (h + 2 * ((s i - j.val : ℕ) : ℤ))) ∧
        (∀ h ≤ t, good (f h)) ∧
        ∀ h < t, ∃ v, f h v ≠ f (h + 1) v ∧ ∀ w, w ≠ v → f h w = f (h + 1) w) ↔
        fit ∧ cost ≤ B := by
  intro P V site pal good a s hsM B ht fit cost
  let E := Sum (Fin n) (P × Fin M)
  let emb : E → V := fun x => match x with | .inl v => .inl v | .inr iz => .inr (.inl iz)
  have hemb_inj : Function.Injective emb := by
    intro x y h
    cases x with
    | inl v =>
      cases y with
      | inl w => exact congrArg Sum.inl (Sum.inl.inj h)
      | inr iz => simp [emb] at h
    | inr iz =>
      cases y with
      | inl w => simp [emb] at h
      | inr jw => exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))
  let siteE : P → Fin (M + 1) → E := fun i j =>
    Fin.cases (motive := fun _ => E) (.inl (p i)) (fun z => .inr (i, z)) j
  have hemb_site : ∀ i j, emb (siteE i j) = site i j := by
    intro i j
    cases j using Fin.cases with
    | zero => rfl
    | succ z => rfl
  let AdjE : E → E → Prop := fun x y =>
    (∃ v w, x = .inl v ∧ y = .inl w ∧ G.Adj v w) ∨
    (∃ (i : P) (j : Fin M), (x = siteE i j.castSucc ∧ y = siteE i j.succ) ∨
      (x = siteE i j.succ ∧ y = siteE i j.castSucc))
  have hAdjE_sym : ∀ x y, AdjE x y → AdjE y x := by
    intro x y h
    rcases h with ⟨v, w, rfl, rfl, huv⟩ | ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨w, v, rfl, rfl, huv.symm⟩
    · exact Or.inr ⟨i, j, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩
  let H0 : E → ℤ := fun x => match x with
    | .inl v => H v
    | .inr (i, z) => H (p i) + (z.val + 1 : ℤ)
  have hH0_site : ∀ i (j : Fin (M + 1)), H0 (siteE i j) = H (p i) + (j.val : ℤ) := by
    intro i j
    cases j using Fin.cases with
    | zero => simp [siteE, H0]
    | succ z => simp [siteE, H0]
  have hAdjE_irr : ∀ x, ¬ AdjE x x := by
    intro x h
    rcases h with ⟨v, w, h1, h2, huv⟩ | ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have : v = w := Sum.inl.inj (h1.symm.trans h2)
      subst this; exact huv.ne rfl
    · have hEq := congrArg H0 (h1.symm.trans h2)
      rw [hH0_site, hH0_site] at hEq; simp at hEq
    · have hEq := congrArg H0 (h1.symm.trans h2)
      rw [hH0_site, hH0_site] at hEq; simp at hEq
  have hH0_adj : ∀ x y, AdjE x y → |H0 x - H0 y| = 1 := by
    intro x y h
    rcases h with ⟨v, w, rfl, rfl, huv⟩ | ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hH v w huv
    · rw [hH0_site, hH0_site]; simp
    · rw [hH0_site, hH0_site]; simp
  have ha_eq : ∀ i v, 2 * (a i v : ℤ) = (G.dist (p i) v : ℤ) + H v - H (p i) := by
    intro i v
    have hb := dist_height_bound hconn hH (p i) v
    have hnonneg : 0 ≤ (G.dist (p i) v : ℤ) + H v - H (p i) := by
      have h1 := hb.1; rw [abs_le] at h1; omega
    have hpar : ((G.dist (p i) v : ℤ) + H v - H (p i)) % 2 = 0 := by
      have h2 := hb.2; omega
    dsimp only [a]
    omega
  have hlast_eq : ∀ i, siteE i (Fin.last M) = .inr (i, ⟨M - 1, by omega⟩) := by
    intro i
    have hfl : (Fin.last M : Fin (M + 1)) = (⟨M - 1, by omega⟩ : Fin M).succ := by
      apply Fin.ext; simp; omega
    rw [hfl]; rfl
  have hcost_eq : cost =
      (∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => s i - a i v)) +
      (∑ i : P, ∑ z : Fin M, (s i - (z.val + 1))) := by
    dsimp only [cost]
    have h1 : ((List.finRange n).map (fun v => (Finset.univ : Finset P).sup (fun i => s i - a i v))).sum =
        ∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => s i - a i v) := by
      rw [← List.sum_toFinset _ (List.nodup_finRange n)]; simp [List.toFinset_finRange]
    have h2 : ((List.finRange (k + 1)).map (fun i => s i * (s i - 1) / 2)).sum =
        ∑ i : P, s i * (s i - 1) / 2 := by
      rw [← List.sum_toFinset _ (List.nodup_finRange (k + 1))]; simp [List.toFinset_finRange]; rfl
    rw [h1, h2]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (sum_sub_fin_eq M (s i) (hsM i)).symm
  constructor
  · rintro ⟨t, htB, f, hf0, hpal, hsite, hgood, hstep⟩
    have hpal_all : ∀ h ≤ t, ∀ c, f h (pal c) = c := by
      intro h
      induction h with
      | zero => intro _ c; exact (hpal c).1
      | succ h ih =>
        intro hh c
        have hprev := ih (Nat.le_of_succ_le hh)
        obtain ⟨v0, hv0ne, hv0eq⟩ := hstep h (Nat.lt_of_succ_le hh)
        by_cases hcv : pal c = v0
        · exfalso
          have htri := (hgood (h + 1) hh).2.2.1
          have hne_other : ∀ d : Fin 3, d ≠ c → f (h + 1) (pal c) ≠ d := by
            intro d hdc
            have hpd_ne : pal d ≠ v0 := by
              rw [← hcv]; intro he; exact hdc (Sum.inr.inj (Sum.inr.inj he))
            have hpd := (hv0eq (pal d) hpd_ne).symm.trans (hprev d)
            rw [← hpd]
            exact htri c d hdc.symm
          have hval_eq : f (h + 1) (pal c) = c := by
            have hlt1 := (f (h + 1) (pal c)).isLt
            have hlt2 := c.isLt
            by_contra hne_c
            have := hne_other (f (h + 1) (pal c)) hne_c
            exact this rfl
          rw [← hcv, hprev c] at hv0ne
          exact hv0ne hval_eq.symm
        · exact (hv0eq (pal c) hcv).symm.trans (hprev c)
    have hend_all : ∀ h ≤ t, ∀ i, f h (site i (Fin.last M)) = col (H (p i) + M) := by
      intro h hh i
      have hforb := (hgood h hh).2.2.2 i
      by_contra hne
      have hbad := hforb (f h (site i (Fin.last M))) hne
      rw [hpal_all h hh] at hbad
      exact hbad rfl
    have hf0E : ∀ x : E, f 0 (emb x) = col (H0 x) := by
      intro x
      cases x with
      | inl v => exact hf0 v
      | inr iz =>
        rcases iz with ⟨i, z⟩
        have hs0 := (hsite i z.succ).1
        simpa [emb, site, H0] using hs0
    have hgoodE : ∀ h ≤ t, ∀ x y : E, AdjE x y → f h (emb x) ≠ f h (emb y) := by
      intro h hh x y hxy
      rcases hgood h hh with ⟨hG, hP, _, _⟩
      rcases hxy with ⟨v, w, rfl, rfl, huv⟩ | ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hG v w huv
      · rw [hemb_site, hemb_site]; exact hP i j
      · rw [hemb_site, hemb_site]; exact (hP i j).symm
    have hlift : ∀ h ≤ t,
        ∃ L : E → ℤ,
          (∀ x, f h (emb x) = col (L x)) ∧
          (∀ x y, AdjE x y → |L x - L y| = 1) ∧
          (∀ i, L (siteE i (Fin.last M)) = H (p i) + M) ∧
          (∑ x : E, (L x - H0 x).natAbs) ≤ 2 * h := by
      intro h
      induction h with
      | zero =>
        intro _
        refine ⟨H0, hf0E, hH0_adj, ?_, ?_⟩
        · intro i; rw [hH0_site]; simp
        · simp
      | succ h ih =>
        intro hh
        obtain ⟨L, hLf, hLadj, hLend, hLsum⟩ := ih (Nat.le_of_succ_le hh)
        obtain ⟨v0, hv0ne, hv0eq⟩ := hstep h (Nat.lt_of_succ_le hh)
        have hv0_not_pal : ∀ c, v0 ≠ pal c := by
          intro c he
          have h1 := hpal_all h (Nat.le_of_succ_le hh) c
          have h2 := hpal_all (h + 1) hh c
          rw [he] at hv0ne; exact hv0ne (h1.trans h2.symm)
        have hv0E : ∃ x0 : E, emb x0 = v0 := by
          cases v0 with
          | inl v => exact ⟨.inl v, rfl⟩
          | inr r =>
            cases r with
            | inl iz => exact ⟨.inr iz, rfl⟩
            | inr c => exact absurd rfl (hv0_not_pal c)
        obtain ⟨x0, hx0⟩ := hv0E
        have hne_col : f (h + 1) (emb x0) ≠ col (L x0) := by
          rw [← hLf x0, hx0]; exact hv0ne.symm
        obtain ⟨δ, hδ, hcolδ⟩ := exists_step_two (L x0) (f (h + 1) (emb x0)) hne_col
        let L' : E → ℤ := fun x => if x = x0 then L x + δ else L x
        refine ⟨L', ?_, ?_, ?_, ?_⟩
        · intro x
          by_cases hx : x = x0
          · subst hx; simp only [L', ↓reduceIte]; exact hcolδ.symm
          · simp only [L', hx, ↓reduceIte]
            have hne_emb : emb x ≠ v0 := by rw [← hx0]; exact fun h => hx (hemb_inj h)
            exact (hv0eq (emb x) hne_emb).symm.trans (hLf x)
        · intro x y hxy
          have hprev := hLadj x y hxy
          have hne_f := hgoodE (h + 1) hh x y hxy
          have hfx : f (h + 1) (emb x) = col (L' x) := by
            by_cases hx : x = x0
            · subst hx; simp only [L', ↓reduceIte]; exact hcolδ.symm
            · simp only [L', hx, ↓reduceIte]
              have hne_emb : emb x ≠ v0 := by rw [← hx0]; exact fun h => hx (hemb_inj h)
              exact (hv0eq (emb x) hne_emb).symm.trans (hLf x)
          have hfy : f (h + 1) (emb y) = col (L' y) := by
            by_cases hy : y = x0
            · subst hy; simp only [L', ↓reduceIte]; exact hcolδ.symm
            · simp only [L', hy, ↓reduceIte]
              have hne_emb : emb y ≠ v0 := by rw [← hx0]; exact fun h => hy (hemb_inj h)
              exact (hv0eq (emb y) hne_emb).symm.trans (hLf y)
          rw [hfx, hfy] at hne_f
          have hmod3 : L' x % 3 ≠ L' y % 3 := fun hm => hne_f ((col_eq_iff _ _).mpr hm)
          by_cases hx : x = x0
          · have hy : y ≠ x0 := by intro he; rw [hx, he] at hxy; exact hAdjE_irr x0 hxy
            simp only [L', hx, hy, ↓reduceIte] at hmod3 ⊢
            rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hx ▸ hprev) with h1 | h1 <;>
              rcases hδ with rfl | rfl <;> (rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega)
          · by_cases hy : y = x0
            · simp only [L', hx, hy, ↓reduceIte] at hmod3 ⊢
              rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hy ▸ hprev) with h1 | h1 <;>
                rcases hδ with rfl | rfl <;> (rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega)
            · simp only [L', hx, hy, ↓reduceIte]
              exact hprev
        · intro i
          have hne_end : siteE i (Fin.last M) ≠ x0 := by
            intro he
            have h1 := hend_all h (Nat.le_of_succ_le hh) i
            have h2 := hend_all (h + 1) hh i
            rw [← hemb_site, he, hx0] at h1 h2
            exact hv0ne (h1.trans h2.symm)
          simp only [L', hne_end, ↓reduceIte]
          exact hLend i
        · have hsplit1 : ∑ x : E, (L' x - H0 x).natAbs =
              (L' x0 - H0 x0).natAbs + ∑ x ∈ Finset.univ.erase x0, (L' x - H0 x).natAbs :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)).symm
          have hsplit2 : ∑ x : E, (L x - H0 x).natAbs =
              (L x0 - H0 x0).natAbs + ∑ x ∈ Finset.univ.erase x0, (L x - H0 x).natAbs :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)).symm
          have herase : ∑ x ∈ Finset.univ.erase x0, (L' x - H0 x).natAbs =
              ∑ x ∈ Finset.univ.erase x0, (L x - H0 x).natAbs := by
            apply Finset.sum_congr rfl
            intro x hx
            have hne_x : x ≠ x0 := (Finset.mem_erase.mp hx).1
            simp [L', hne_x]
          have hstep_x0 : (L' x0 - H0 x0).natAbs ≤ (L x0 - H0 x0).natAbs + 2 := by
            simp only [L', ↓reduceIte]
            rcases hδ with rfl | rfl <;> omega
          omega
    obtain ⟨L, hLf, hLadj, hLend, hLsum⟩ := hlift t le_rfl
    have hL_path : ∀ i (j : Fin (M + 1)),
        L (siteE i j) = H (p i) + (j.val : ℤ) + 2 * ((s i - j.val : ℕ) : ℤ) := by
      intro i
      suffices hback : ∀ (d : ℕ) (hd : d ≤ M),
          L (siteE i ⟨M - d, by omega⟩) =
            H (p i) + ((M - d : ℕ) : ℤ) + 2 * ((s i - (M - d) : ℕ) : ℤ) by
        intro j
        have hd : M - j.val ≤ M := Nat.sub_le M j.val
        have hsub : M - (M - j.val) = j.val := by omega
        have hj := hback (M - j.val) hd
        have hfin : (⟨M - (M - j.val), by omega⟩ : Fin (M + 1)) = j := Fin.ext hsub
        rw [hfin] at hj
        simpa only [hsub] using hj
      intro d
      induction d with
      | zero =>
        intro _
        have hfl : (⟨M - 0, by omega⟩ : Fin (M + 1)) = Fin.last M := Fin.ext (by simp)
        rw [hfl, hLend i]
        have hs0 : s i - M = 0 := Nat.sub_eq_zero_of_le (hsM i)
        simp [hs0]
      | succ d ih =>
        intro hd
        have hprev := ih (Nat.le_of_succ_le hd)
        let j0 : Fin M := ⟨M - (d + 1), by omega⟩
        have hc : j0.castSucc = ⟨M - (d + 1), by omega⟩ := Fin.ext rfl
        have hs : j0.succ = ⟨M - d, by omega⟩ := Fin.ext (by simp [j0]; omega)
        have hadj_j : AdjE (siteE i j0.castSucc) (siteE i j0.succ) :=
          Or.inr ⟨i, j0, Or.inl ⟨rfl, rfl⟩⟩
        have hLdiff : |L (siteE i j0.castSucc) - L (siteE i j0.succ)| = 1 :=
          hLadj _ _ hadj_j
        rw [hc, hs, hprev] at hLdiff
        set Tprev := H (p i) + ((M - d : ℕ) : ℤ) + 2 * ((s i - (M - d) : ℕ) : ℤ)
        set Tcur := H (p i) + ((M - (d + 1) : ℕ) : ℤ) + 2 * ((s i - (M - (d + 1)) : ℕ) : ℤ)
        have hTdiff : |Tcur - Tprev| = 1 := by
          dsimp only [Tcur, Tprev]
          rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
          by_cases hcmp : M - (d + 1) < s i <;> omega
        have hcol_eq : col (L (siteE i ⟨M - (d + 1), by omega⟩)) = col Tcur := by
          rw [← hLf, hemb_site]
          exact (hsite i ⟨M - (d + 1), by omega⟩).2
        exact eq_of_abs_one_col_eq _ Tcur Tprev hLdiff hTdiff hcol_eq
    have hL_port : ∀ i, L (.inl (p i)) = ht i := by
      intro i
      have h0 := hL_path i 0
      simpa [siteE, ht] using h0
    have hL_Gadj : ∀ u v, G.Adj u v → |L (.inl u) - L (.inl v)| = 1 := fun u v huv =>
      hLadj (.inl u) (.inl v) (Or.inl ⟨u, v, rfl, rfl, huv⟩)
    have hfit : fit := by
      intro i j
      have hd := (dist_height_bound hconn hL_Gadj (p i) (p j)).1
      rwa [hL_port i, hL_port j] at hd
    refine ⟨hfit, ?_⟩
    have hsum_split : (∑ x : E, (L x - H0 x).natAbs) =
        (∑ v : Fin n, (L (.inl v) - H v).natAbs) +
        (∑ i : P, ∑ z : Fin M, (L (.inr (i, z)) - H0 (.inr (i, z))).natAbs) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hG_lb : ∀ v : Fin n,
        2 * (Finset.univ : Finset P).sup (fun i => s i - a i v) ≤ (L (.inl v) - H v).natAbs := by
      intro v
      suffices hsup : (Finset.univ : Finset P).sup (fun i => s i - a i v) ≤ (L (.inl v) - H v).natAbs / 2 by
        have h2 := (dist_height_bound hconn hL_Gadj (p ⟨0, Nat.succ_pos k⟩) v).2
        have h2H := (dist_height_bound hconn hH (p ⟨0, Nat.succ_pos k⟩) v).2
        have hp0 := hL_port ⟨0, Nat.succ_pos k⟩
        dsimp only [ht] at hp0
        omega
      rw [Finset.sup_le_iff]
      intro i _
      have hd := (dist_height_bound hconn hL_Gadj (p i) v).1
      rw [hL_port i, abs_le] at hd
      have ha := ha_eq i v
      dsimp only [ht] at hd
      omega
    have hP_eq : ∀ (i : P) (z : Fin M),
        (L (.inr (i, z)) - H0 (.inr (i, z))).natAbs = 2 * (s i - (z.val + 1)) := by
      intro i z
      have hsz := hL_path i z.succ
      simp only [siteE, Fin.cases_succ, Fin.val_succ] at hsz
      dsimp only [H0]
      rw [hsz]
      omega
    have h2cost : 2 * cost ≤ ∑ x : E, (L x - H0 x).natAbs := by
      rw [hcost_eq, hsum_split, mul_add]
      have hA : 2 * ∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => s i - a i v) ≤
          ∑ v : Fin n, (L (.inl v) - H v).natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun v _ => hG_lb v)
      have hB : 2 * ∑ i : P, ∑ z : Fin M, (s i - (z.val + 1)) =
          ∑ i : P, ∑ z : Fin M, (L (.inr (i, z)) - H0 (.inr (i, z))).natAbs := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        exact (hP_eq i z).symm
      omega
    omega
  · rintro ⟨hfit, hcostB⟩
    let Lend : E → ℤ := fun x => match x with
      | .inl v => H v + 2 * (((Finset.univ : Finset P).sup (fun i => s i - a i v) : ℕ) : ℤ)
      | .inr (i, z) => H (p i) + (z.val + 1 : ℤ) + 2 * ((s i - (z.val + 1) : ℕ) : ℤ)
    have hLend_ge : ∀ x, H0 x ≤ Lend x := by
      intro x; cases x <;> simp [H0, Lend] <;> omega
    have hLend_par : ∀ x, (Lend x - H0 x) % 2 = 0 := by
      intro x; cases x <;> simp [H0, Lend] <;> omega
    have hLend_port : ∀ i, Lend (.inl (p i)) = ht i := by
      intro i
      dsimp only [Lend, ht]
      have hsup : (Finset.univ : Finset P).sup (fun j => s j - a j (p i)) = s i := by
        apply le_antisymm
        · rw [Finset.sup_le_iff]
          intro j _
          have hf := hfit j i
          rw [abs_le] at hf
          have ha := ha_eq j (p i)
          dsimp only [ht] at hf
          omega
        · have hai : a i (p i) = 0 := by
            have := ha_eq i (p i)
            rw [dist_self_zero] at this
            omega
          have hle := Finset.le_sup (f := fun j => s j - a j (p i)) (Finset.mem_univ i)
          simpa [hai] using hle
      rw [hsup]
    have hLend_site : ∀ i (j : Fin (M + 1)),
        Lend (siteE i j) = H (p i) + (j.val : ℤ) + 2 * ((s i - j.val : ℕ) : ℤ) := by
      intro i j
      cases j using Fin.cases with
      | zero =>
        simp only [siteE, Fin.cases_zero, Fin.val_zero, Nat.sub_zero, CharP.cast_eq_zero, add_zero]
        exact hLend_port i
      | succ z =>
        simp [siteE, Lend]
    have hLend_inl_max : ∀ v : Fin n,
        Lend (.inl v) = max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
          (fun i => ht i - (G.dist (p i) v : ℤ))) := by
      intro v
      dsimp only [Lend]
      have h1 : ∀ i : P, H v + 2 * ((s i - a i v : ℕ) : ℤ) = max (H v) (ht i - (G.dist (p i) v : ℤ)) := by
        intro i
        have ha := ha_eq i v
        dsimp only [ht]
        omega
      apply le_antisymm
      · have hle_m : (((Finset.univ : Finset P).sup (fun i => s i - a i v) : ℕ) : ℤ) ≤
            (max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
              (fun i => ht i - (G.dist (p i) v : ℤ))) - H v) / 2 := by
          have hnat : (Finset.univ : Finset P).sup (fun i => s i - a i v) ≤
              ((max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
                (fun i => ht i - (G.dist (p i) v : ℤ))) - H v) / 2).toNat := by
            rw [Finset.sup_le_iff]
            intro i _
            have hle_i : ht i - (G.dist (p i) v : ℤ) ≤
                (Finset.univ : Finset P).sup' Finset.univ_nonempty
                  (fun i => ht i - (G.dist (p i) v : ℤ)) :=
              Finset.le_sup' (fun i => ht i - (G.dist (p i) v : ℤ)) (Finset.mem_univ i)
            have hi := h1 i
            omega
          have hnonneg : 0 ≤ max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
              (fun i => ht i - (G.dist (p i) v : ℤ))) - H v := by omega
          omega
        have hpar_max : (max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
            (fun i => ht i - (G.dist (p i) v : ℤ))) - H v) % 2 = 0 := by
          obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset P).Nonempty)
            (fun i => ht i - (G.dist (p i) v : ℤ))
          rw [hi0]
          have ha := ha_eq i0 v
          dsimp only [ht]
          by_cases hc : H v ≤ H (p i0) + 2 * (s i0 : ℤ) - (G.dist (p i0) v : ℤ)
          · rw [max_eq_right hc]; omega
          · rw [max_eq_left (le_of_not_ge hc)]; simp
        omega
      · rw [max_le_iff]
        constructor
        · omega
        · rw [Finset.sup'_le_iff]
          intro i _
          have hle_s : s i - a i v ≤ (Finset.univ : Finset P).sup (fun j => s j - a j v) :=
            Finset.le_sup (f := fun j => s j - a j v) (Finset.mem_univ i)
          have ha := ha_eq i v
          dsimp only [ht]
          omega
    have hLend_adj : ∀ x y, AdjE x y → |Lend x - Lend y| = 1 := by
      intro x y hxy
      rcases hxy with ⟨u, v, rfl, rfl, huv⟩ | ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hHuv := hH u v huv
        have hlip_sup : |((Finset.univ : Finset P).sup' Finset.univ_nonempty
            (fun i => ht i - (G.dist (p i) u : ℤ))) -
            ((Finset.univ : Finset P).sup' Finset.univ_nonempty
            (fun i => ht i - (G.dist (p i) v : ℤ)))| ≤ 1 := by
          rw [abs_le]
          constructor
          · have hsub : (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) ≤
                (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ)) + 1 := by
              rw [Finset.sup'_le_iff]
              intro i _
              have hle_i : ht i - (G.dist (p i) u : ℤ) ≤
                  (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ)) :=
                Finset.le_sup' (fun i => ht i - (G.dist (p i) u : ℤ)) (Finset.mem_univ i)
              have hd := dist_adj_diff hconn (p i) u v huv
              rw [abs_le] at hd; omega
            omega
          · have hsub : (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ)) ≤
                (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) + 1 := by
              rw [Finset.sup'_le_iff]
              intro i _
              have hle_i : ht i - (G.dist (p i) v : ℤ) ≤
                  (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) :=
                Finset.le_sup' (fun i => ht i - (G.dist (p i) v : ℤ)) (Finset.mem_univ i)
              have hd := dist_adj_diff hconn (p i) u v huv
              rw [abs_le] at hd; omega
            omega
        have hlip : |Lend (.inl u) - Lend (.inl v)| ≤ 1 := by
          rw [hLend_inl_max u, hLend_inl_max v]
          rw [abs_le] at hlip_sup ⊢
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hHuv with h | h <;> omega
        have hpu := hLend_par (.inl u)
        have hpv := hLend_par (.inl v)
        dsimp only [H0] at hpu hpv
        rw [abs_le] at hlip
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hHuv with h | h <;> omega
      · rw [hLend_site, hLend_site, Fin.val_castSucc, Fin.val_succ]
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        by_cases hcmp : j.val < s i <;> omega
      · rw [hLend_site, hLend_site, Fin.val_castSucc, Fin.val_succ]
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        by_cases hcmp : j.val < s i <;> omega
    have hD_eq : (∑ x : E, (Lend x - H0 x).natAbs / 2) = cost := by
      rw [hcost_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
      congr 1
      · apply Finset.sum_congr rfl
        intro v _; simp [Lend, H0]; omega
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro z _; simp [Lend, H0]; omega
    obtain ⟨L, hL0, hLD, hLadj, hLfix, hLstep⟩ :=
      multi_step_up AdjE hAdjE_sym hAdjE_irr H0 Lend hH0_adj hLend_adj hLend_ge hLend_par
    rw [hD_eq] at hLD hLadj hLfix hLstep
    let f : ℕ → V → Fin 3 := fun h v => match v with
      | .inl u => col (L h (.inl u))
      | .inr (.inl iz) => col (L h (.inr iz))
      | .inr (.inr c) => c
    have hf_emb : ∀ h (x : E), f h (emb x) = col (L h x) := by
      intro h x; cases x <;> rfl
    refine ⟨cost, hcostB, f, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; change col (L 0 (.inl v)) = col (H v); rw [hL0]
    · intro c; exact ⟨rfl, rfl⟩
    · intro i j
      dsimp only
      constructor
      · rw [← hemb_site, hf_emb, hL0, hH0_site]
      · rw [← hemb_site, hf_emb, hLD, hLend_site]
    · intro h hh
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v huv
        exact col_ne_of_abs_one _ _ (hLadj h hh (.inl u) (.inl v) (Or.inl ⟨u, v, rfl, rfl, huv⟩))
      · intro i j
        rw [← hemb_site, ← hemb_site, hf_emb, hf_emb]
        exact col_ne_of_abs_one _ _ (hLadj h hh _ _ (Or.inr ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩))
      · intro c d hcd; exact hcd
      · intro i c hc
        rw [← hemb_site, hf_emb]
        have hfix_i : H0 (siteE i (Fin.last M)) = Lend (siteE i (Fin.last M)) := by
          rw [hH0_site, hLend_site]
          have hs0 : s i - M = 0 := Nat.sub_eq_zero_of_le (hsM i)
          simp [hs0]
        rw [hLfix h hh _ hfix_i, hH0_site]
        simpa [pal, f] using hc.symm
    · intro h hh
      obtain ⟨x0, hx0step, hx0other⟩ := hLstep h hh
      refine ⟨emb x0, ?_, ?_⟩
      · rw [hf_emb, hf_emb, hx0step]
        intro heq
        rw [col_eq_iff] at heq
        omega
      · intro w hw
        cases w with
        | inl u =>
          have hne : (Sum.inl u : E) ≠ x0 := fun he => hw (congrArg emb he)
          exact congrArg col (hx0other (.inl u) hne).symm
        | inr r =>
          cases r with
          | inl iz =>
            have hne : (Sum.inr iz : E) ≠ x0 := fun he => hw (congrArg emb he)
            exact congrArg col (hx0other (.inr iz) hne).symm
          | inr c => rfl

end PEqualNP.Outside.L_pcx_627_aux

theorem PEqualNP.Outside.L_pcx_627 : ∀ (n k M : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (H : Fin n → ℤ),
  0 < M → G.Connected → Function.Injective p →
  (∀ v w, G.Adj v w → |H v - H w| = 1) →
  let P := Fin (k+1)
  let V := Sum (Fin n) (Sum (P × Fin M) (Fin 3))
  let site := fun (i : P) (j : Fin (M+1)) =>
    Fin.cases (motive := fun _ => V) (.inl (p i)) (fun z => .inr (.inl (i,z))) j
  let pal := fun c : Fin 3 => (Sum.inr (Sum.inr c) : V)
  let col := fun h : ℤ => Fin.ofNat 3 ((h % 3).toNat)
  let good := fun f : V → Fin 3 =>
    (∀ v w, G.Adj v w → f (.inl v) ≠ f (.inl w)) ∧
    (∀ i (j : Fin M), f (site i j.castSucc) ≠ f (site i j.succ)) ∧
    (∀ c d, c ≠ d → f (pal c) ≠ f (pal d)) ∧
    ∀ i c, c ≠ col (H (p i) + M) → f (site i (Fin.last M)) ≠ f (pal c)
  let a := fun i v => (((G.dist (p i) v : ℤ) + H v - H (p i)) / 2).toNat
  ∀ (s : P → ℕ), (∀ i, s i ≤ M) → ∀ B : ℕ,
    let ht := fun i => H (p i) + 2 * (s i : ℤ)
    let fit := ∀ i j, |ht i - ht j| ≤ (G.dist (p i) (p j) : ℤ)
    let cost := ((List.finRange n).map (fun v =>
      (Finset.univ : Finset P).sup (fun i => s i - a i v))).sum +
      ((List.finRange (k+1)).map (fun i => s i * (s i - 1) / 2)).sum
    (∃ t ≤ B, ∃ f : ℕ → V → Fin 3,
      (∀ v, f 0 (.inl v) = col (H v)) ∧
      (∀ c, f 0 (pal c) = c ∧ f t (pal c) = c) ∧
      (∀ i j, let h := H (p i) + (j.val : ℤ)
        f 0 (site i j) = col h ∧ f t (site i j) = col (h + 2*((s i - j.val : ℕ) : ℤ))) ∧
      (∀ h ≤ t, good (f h)) ∧
      ∀ h < t, ∃ v, f h v ≠ f (h+1) v ∧ ∀ w, w ≠ v → f h w = f (h+1) w) ↔
      fit ∧ cost ≤ B := by
  intro n k M G p H hM hconn hinj hH P V site pal col good a s hsM B ht fit cost
  exact PEqualNP.Outside.L_pcx_627_aux.main_thm n k M G p H hM hconn hinj hH s hsM B
