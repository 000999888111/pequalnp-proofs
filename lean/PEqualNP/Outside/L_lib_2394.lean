import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2394
open Finset

def pos (s : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, s i
def st (u v : Fin 3) : ℤ := if (u.val + 1) % 3 = v.val then 1 else -1

structure Geo (nx ny h : ℕ) (l r b t : Fin h → ℕ) : Prop where
  ins : ∀ q, 0 < l q ∧ l q < r q ∧ r q < nx ∧ 0 < b q ∧ b q < t q ∧ t q < ny
  dis : ∀ q q', q ≠ q' → r q < l q' ∨ r q' < l q ∨ t q < b q' ∨ t q' < b q

structure Gaps (nx ny h : ℕ) (l r b t : Fin h → ℕ) (sx sy : ℕ → ℕ) : Prop where
  px : ∀ i < nx, 0 < sx i
  py : ∀ j < ny, 0 < sy j
  wide : ∀ q, pos sx (l q) + 2 ≤ pos sx (r q) ∧ pos sy (b q) + 2 ≤ pos sy (t q)

def Msh {h : ℕ} (l r b t : Fin h → ℕ) (sx sy : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∀ q : Fin h, ¬ (pos sx (l q) < x ∧ x < pos sx (r q) ∧ pos sy (b q) < y ∧ y < pos sy (t q))

def Fcol (nx ny : ℕ) {h : ℕ} (l r b t : Fin h → ℕ) (c : ℕ → ℕ → Fin 3) (sx sy : ℕ → ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  (∀ x ≤ pos sx nx, ∀ y ≤ pos sy ny, Msh l r b t sx sy x y →
    (x < pos sx nx → Msh l r b t sx sy (x + 1) y → f x y ≠ f (x + 1) y) ∧
    (y < pos sy ny → Msh l r b t sx sy x (y + 1) → f x y ≠ f x (y + 1))) ∧
  (∀ i ≤ nx, ∀ j ≤ ny, Msh l r b t sx sy (pos sx i) (pos sy j) → f (pos sx i) (pos sy j) = c i j)

def rise {h : ℕ} (l r b t : Fin h → ℕ) (sx sy : ℕ → ℕ) (f : ℕ → ℕ → Fin 3) (q : Fin h) : ℤ :=
  let x := pos sx (l q)
  let y := pos sy (b q)
  let dx := pos sx (r q) - x
  let dy := pos sy (t q) - y
  (∑ i ∈ range dx, (st (f (x + i) y) (f (x + i + 1) y) - st (f (x + i) (y + dy)) (f (x + i + 1) (y + dy)))) +
  (∑ j ∈ range dy, (st (f (x + dx) (y + j)) (f (x + dx) (y + j + 1)) - st (f x (y + j)) (f x (y + j + 1))))

def visH {h : ℕ} (l r b t : Fin h → ℕ) (i j : ℕ) : Prop := ∀ q, ¬ (l q ≤ i ∧ i < r q ∧ b q < j ∧ j < t q)
def visV {h : ℕ} (l r b t : Fin h → ℕ) (i j : ℕ) : Prop := ∀ q, ¬ (l q < i ∧ i < r q ∧ b q ≤ j ∧ j < t q)
def solid {h : ℕ} (l r b t : Fin h → ℕ) (i j : ℕ) : Prop := ∀ q, ¬ (l q ≤ i ∧ i < r q ∧ b q ≤ j ∧ j < t q)

structure Good (nx ny : ℕ) {h : ℕ} (l r b t : Fin h → ℕ) (c : ℕ → ℕ → Fin 3) (sx sy : ℕ → ℕ)
    (HR VR : ℕ → ℕ → ℤ) : Prop where
  hb : ∀ i < nx, ∀ j ≤ ny, visH l r b t i j → |HR i j| ≤ sx i ∧ (HR i j - sx i) % 2 = 0 ∧
    (HR i j - (((c (i + 1) j).val : ℤ) - (c i j).val)) % 3 = 0
  vb : ∀ i ≤ nx, ∀ j < ny, visV l r b t i j → |VR i j| ≤ sy j ∧ (VR i j - sy j) % 2 = 0 ∧
    (VR i j - (((c i (j + 1)).val : ℤ) - (c i j).val)) % 3 = 0
  circ : ∀ i < nx, ∀ j < ny, solid l r b t i j → HR i j + VR (i + 1) j - HR i (j + 1) - VR i j = 0

def riseG {h : ℕ} (l r b t : Fin h → ℕ) (HR VR : ℕ → ℕ → ℤ) (q : Fin h) : ℤ :=
  (∑ i ∈ Ico (l q) (r q), (HR i (b q) - HR i (t q))) + ∑ j ∈ Ico (b q) (t q), (VR (r q) j - VR (l q) j)

section TwoEnded
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def mv (M : V → E → ℤ) (x : E → ℤ) (v : V) : ℤ := ∑ e, M v e * x e
def dl (w : V) (s : ℤ) (v : V) : ℤ := if v = w then s else 0
def one (e : E) (e' : E) : ℤ := if e' = e then 1 else 0

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem mv_add (M : V → E → ℤ) (x y : E → ℤ) (v : V) : mv M (fun e => x e + y e) v = mv M x v + mv M y v := by
  unfold mv; rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem mv_sub (M : V → E → ℤ) (x y : E → ℤ) (v : V) : mv M (fun e => x e - y e) v = mv M x v - mv M y v := by
  unfold mv; rw [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by ring
omit [Fintype V] [DecidableEq V] in
theorem mv_one (M : V → E → ℤ) (e : E) (v : V) : mv M (one e) v = M v e := by
  unfold mv one; simp

def Mini (M : V → E → ℤ) (x : E → ℤ) : Prop :=
  ∀ z : E → ℤ, (∀ e, 0 ≤ z e ∧ z e ≤ x e) → (∀ v, mv M z v = 0) → ∀ e, z e = 0

def pre (M : V → E → ℤ) (e : E) : Finset (V × Bool) :=
  univ.filter fun p => (if p.2 then (1 : ℤ) else -1) * M p.1 e < 0

def sg (p : Bool) : ℤ := if p then 1 else -1

omit [Fintype E] [DecidableEq E] in
theorem pre_card (M : V → E → ℤ) (hM : ∀ e, ∑ v, |M v e| ≤ 2) (e : E) : ((pre M e).card : ℤ) ≤ 2 := by
  refine le_trans ?_ (hM e)
  have h : (pre M e).card = ∑ v, ((univ : Finset Bool).filter fun p => (if p then (1 : ℤ) else -1) * M v e < 0).card := by
    unfold pre
    rw [card_filter, ← univ_product_univ, sum_product]
    exact sum_congr rfl fun v _ => by rw [card_filter]
  rw [h]; push_cast
  refine sum_le_sum fun v _ => ?_
  rcases lt_trichotomy (M v e) 0 with hm | hm | hm
  · have : ((univ : Finset Bool).filter fun p => (if p then (1 : ℤ) else -1) * M v e < 0) = {true} := by
      ext p; cases p <;> simp <;> omega
    rw [this]; simp; rw [abs_of_neg hm]; omega
  · simp [hm]
  · have : ((univ : Finset Bool).filter fun p => (if p then (1 : ℤ) else -1) * M v e < 0) = {false} := by
      ext p; cases p <;> simp <;> omega
    rw [this]; simp; rw [abs_of_pos hm]; omega

omit [Fintype E] [DecidableEq E] in

theorem col_rest (M : V → E → ℤ) (hM : ∀ e, ∑ v, |M v e| ≤ 2) (e : E) (w : V) (p : Bool) (h : sg p * M w e < 0) :
    (∀ v, dl w (sg p) v + M v e = 0) ∨ ∃ w' p', ∀ v, dl w (sg p) v + M v e = dl w' (sg p') v := by
  let g : V → ℤ := fun v => dl w (sg p) v + M v e
  have hsum : ∑ v, |g v| ≤ 1 := by
    have h1 : ∑ v, |g v| = ∑ v, |M v e| - 1 := by
      have : ∀ v, |g v| = |M v e| - dl w 1 v := by
        intro v
        by_cases hv : v = w
        · subst hv
          simp only [g, dl, if_true]
          cases p <;> simp only [sg] at h ⊢ <;> simp at h ⊢
          · rw [abs_of_pos h, abs_of_nonneg (by omega)]; ring
          · rw [abs_of_neg h, abs_of_nonpos (by omega)]; ring
        · simp [g, dl, hv]
      rw [sum_congr rfl fun v _ => this v, sum_sub_distrib]
      simp [dl]
    rw [h1]; have := hM e; omega
  by_cases hz : ∀ v, g v = 0
  · exact Or.inl hz
  · right
    push Not at hz
    obtain ⟨w', hw'⟩ := hz
    have hrest : |g w'| + ∑ v ∈ univ.erase w', |g v| ≤ 1 := by
      rw [add_sum_erase univ (fun v => |g v|) (mem_univ w')]; exact hsum
    have hp : 1 ≤ |g w'| := Int.one_le_abs hw'
    have hnn : ∀ v ∈ univ.erase w', 0 ≤ |g v| := fun v _ => abs_nonneg _
    have hs0 : ∑ v ∈ univ.erase w', |g v| = 0 := le_antisymm (by omega) (sum_nonneg hnn)
    have hz' : ∀ v, v ≠ w' → g v = 0 := fun v hv =>
      abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 hs0 v (mem_erase.2 ⟨hv, mem_univ _⟩))
    have h1 : |g w'| = 1 := by have := sum_nonneg hnn; omega
    refine ⟨w', decide (0 < g w'), fun v => ?_⟩
    change g v = _
    by_cases hv : v = w'
    · subst hv
      rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).1 h1 with q | q <;> simp [dl, sg, q]
    · rw [hz' v hv]; simp [dl, hv]

structure Wk (M : V → E → ℤ) (x : E → ℤ) (T : Finset E) (v0 : V) (s : ℤ) (z : E → ℤ) (w : V) (p : Bool) (P : Finset (V × Bool)) : Prop where
  bd : ∀ e, 0 ≤ z e ∧ z e ≤ x e
  eq : ∀ v, mv M z v = dl v0 s v + dl w (sg p) v
  vis : ∀ ρ ∈ P, ∃ y : E → ℤ, (∀ e, 0 ≤ y e ∧ y e ≤ z e) ∧ (∃ e, y e < z e) ∧ ∀ v, mv M y v = dl v0 s v + dl ρ.1 (sg ρ.2) v
  cnt : ∀ e, z e ≤ ((P.filter fun ρ => ρ ∈ pre M e).card : ℤ)
  tl : ∀ e ∈ T, z e = 0

theorem walk (M : V → E → ℤ) (hM : ∀ e, ∑ v, |M v e| ≤ 2) (x : E → ℤ) (T : Finset E)
    (hT : ∀ e ∈ T, ∑ v, |M v e| ≤ 1) (hmin : Mini M x) (d : V → ℤ) (hd : ∀ v, mv M x v = d v)
    (v0 : V) (s : ℤ) (hs : s = 1 ∨ s = -1) (n : ℕ) :
    ∀ z w p P, Wk M x T v0 s z w p P → (∑ e, (x e - z e)).toNat ≤ n →
    ¬ (0 < sg p * (d w - dl v0 s w)) →
    ∃ z', (∀ e, 0 ≤ z' e ∧ z' e ≤ x e ∧ z' e ≤ 2) ∧ ∑ e ∈ T, z' e ≤ 1 ∧
      ((∀ v, mv M z' v = dl v0 s v) ∨ ∃ w p, 0 < sg p * (d w - dl v0 s w) ∧ ∀ v, mv M z' v = dl v0 s v + dl w (sg p) v) := by
  induction n with
  | zero =>
    intro z w p P hW hn hnd
    exfalso
    have hall : ∀ e, x e - z e = 0 := by
      have hnn : ∀ e ∈ (univ : Finset E), 0 ≤ x e - z e := fun e _ => by have := hW.bd e; omega
      have h0 : ∑ e, (x e - z e) = 0 := le_antisymm (by omega) (sum_nonneg hnn)
      exact fun e => (sum_eq_zero_iff_of_nonneg hnn).1 h0 e (mem_univ _)
    have : mv M z w = d w := by rw [← hd]; unfold mv; exact sum_congr rfl fun e _ => by rw [show z e = x e by have := hall e; omega]
    rw [hW.eq] at this
    apply hnd
    have hh : d w - dl v0 s w = sg p := by rw [← this]; simp [dl]
    rw [hh]; cases p <;> simp [sg]
  | succ n ih =>
    intro z w p P hW hn hnd
    have hres : sg p * mv M (fun e => x e - z e) w < 0 := by
      rw [mv_sub, hd, hW.eq]
      have hpp : sg p * sg p = 1 := by cases p <;> simp [sg]
      have : sg p * (d w - (dl v0 s w + dl w (sg p) w)) = sg p * (d w - dl v0 s w) - 1 := by
        simp only [dl, if_true]; rw [← hpp]; ring
      rw [this]; omega
    obtain ⟨e, he1, he2⟩ : ∃ e, 0 < x e - z e ∧ sg p * M w e < 0 := by
      by_contra hcon
      push Not at hcon
      apply absurd hres; rw [not_lt]
      unfold mv; rw [mul_sum]
      refine sum_nonneg fun e _ => ?_
      have hb := hW.bd e
      rcases (show 0 ≤ x e - z e by omega).lt_or_eq with h | h
      · dsimp only; rw [← mul_assoc]; exact mul_nonneg (hcon e h) h.le
      · dsimp only; rw [← h]; simp
    have hcur : (w, p) ∉ P := by
      intro hmem
      obtain ⟨y, hy1, ⟨e', he'⟩, hy2⟩ := hW.vis _ hmem
      have := hmin (fun e => z e - y e) (fun e => by have a := hy1 e; have b := hW.bd e; constructor <;> omega)
        (fun v => by rw [mv_sub, hW.eq, hy2]; simp) e'
      omega
    let z1 : E → ℤ := fun e' => z e' + one e e'
    have hz1b : ∀ e', 0 ≤ z1 e' ∧ z1 e' ≤ x e' := by
      intro e'; have := hW.bd e'; dsimp only [z1, one]; split_ifs with h
      · subst h; omega
      · omega
    have hz1cnt : ∀ e', z1 e' ≤ (((insert (w, p) P).filter fun ρ => ρ ∈ pre M e').card : ℤ) := by
      intro e'
      have hc := hW.cnt e'
      dsimp only [z1, one]
      split_ifs with h
      · subst h
        rw [filter_insert, if_pos (by simp only [pre, mem_filter, mem_univ, true_and]; exact he2), card_insert_of_notMem (by simp [hcur])]
        push_cast; omega
      · have : (P.filter fun ρ => ρ ∈ pre M e').card ≤ ((insert (w, p) P).filter fun ρ => ρ ∈ pre M e').card :=
          card_le_card (filter_subset_filter _ (subset_insert _ _))
        omega
    have hz12 : ∀ e', z1 e' ≤ 2 := by
      intro e'
      have h1 := hz1cnt e'
      have h2 := pre_card M hM e'
      have h3 : ((insert (w, p) P).filter fun ρ => ρ ∈ pre M e').card ≤ (pre M e').card :=
        card_le_card fun ρ hρ => (mem_filter.1 hρ).2
      omega
    have hz1eq : ∀ v, mv M z1 v = dl v0 s v + (dl w (sg p) v + M v e) := by
      intro v; rw [mv_add, hW.eq, mv_one]; ring
    have hTsum : ∑ e' ∈ T, z1 e' ≤ 1 := by
      have : ∑ e' ∈ T, z1 e' = ∑ e' ∈ T, one e e' := sum_congr rfl fun e' he' => by dsimp only [z1]; rw [hW.tl e' he']; ring
      rw [this]; unfold one; rw [sum_ite_eq']; split_ifs <;> omega
    rcases col_rest M hM e w p he2 with hz | ⟨w', p', hw'⟩
    · exact ⟨z1, fun e' => ⟨(hz1b e').1, (hz1b e').2, hz12 e'⟩, hTsum, Or.inl fun v => by rw [hz1eq, hz]; ring⟩
    · have heq' : ∀ v, mv M z1 v = dl v0 s v + dl w' (sg p') v := fun v => by rw [hz1eq, hw']
      by_cases hdone : 0 < sg p' * (d w' - dl v0 s w')
      · exact ⟨z1, fun e' => ⟨(hz1b e').1, (hz1b e').2, hz12 e'⟩, hTsum, Or.inr ⟨w', p', hdone, heq'⟩⟩
      · have heT : e ∉ T := by
          intro heT
          have h1 := hT e heT
          have : ∀ v, |dl w (sg p) v + M v e| = |M v e| - dl w 1 v := by
            intro v
            by_cases hv : v = w
            · subst hv
              simp only [dl, if_true]
              cases p <;> simp only [sg] at he2 ⊢ <;> simp at he2 ⊢
              · rw [abs_of_pos he2, abs_of_nonneg (by omega)]; ring
              · rw [abs_of_neg he2, abs_of_nonpos (by omega)]; ring
            · simp [dl, hv]
          have h2 : ∑ v, |dl w (sg p) v + M v e| ≤ 0 := by
            rw [sum_congr rfl fun v _ => this v, sum_sub_distrib]; simp [dl]; omega
          rw [sum_congr rfl fun v _ => by rw [hw' v]] at h2
          have h3 : |dl w' (sg p') w'| ≤ ∑ v, |dl w' (sg p') v| := single_le_sum (f := fun v => |dl w' (sg p') v|) (fun v _ => abs_nonneg _) (mem_univ w')
          have h4 : |dl w' (sg p') w'| = 1 := by simp [dl]; cases p' <;> simp [sg]
          omega
        refine ih z1 w' p' (insert (w, p) P) ⟨hz1b, heq', ?_, hz1cnt, ?_⟩ ?_ hdone
        · intro ρ hρ
          rcases mem_insert.1 hρ with h | h
          · subst h
            refine ⟨z, fun e' => ⟨(hW.bd e').1, ?_⟩, ⟨e, ?_⟩, hW.eq⟩
            · dsimp only [z1, one]; split_ifs <;> omega
            · dsimp only [z1, one]; simp
          · obtain ⟨y, hy1, ⟨e', he'⟩, hy2⟩ := hW.vis ρ h
            refine ⟨y, fun e'' => ⟨(hy1 e'').1, ?_⟩, ⟨e', ?_⟩, hy2⟩
            · have := hy1 e''; dsimp only [z1, one]; split_ifs <;> omega
            · dsimp only [z1, one]; split_ifs <;> omega
        · intro e' he'
          dsimp only [z1, one]
          have hne : e' ≠ e := fun h => heT (by rw [← h]; exact he')
          rw [if_neg hne, hW.tl e' he']; ring
        · have : ∑ e', (x e' - z1 e') = ∑ e', (x e' - z e') - 1 := by
            have : ∀ e', x e' - z1 e' = (x e' - z e') - one e e' := fun e' => by dsimp only [z1]; ring
            rw [sum_congr rfl fun e' _ => this e', sum_sub_distrib]; simp [one]
          rw [this]; omega

theorem mini_bound (M : V → E → ℤ) (hM : ∀ e, ∑ v, |M v e| ≤ 2) (T : Finset E)
    (hT : ∀ e ∈ T, ∑ v, |M v e| ≤ 1) (n : ℕ) :
    ∀ x : E → ℤ, (∀ e, 0 ≤ x e) → Mini M x → (∑ v, |mv M x v|).toNat ≤ n →
      (∀ e, x e ≤ 2 * n) ∧ ∑ e ∈ T, x e ≤ n := by
  induction n with
  | zero =>
    intro x hx hmin hn
    have hnn : ∀ v ∈ (univ : Finset V), 0 ≤ |mv M x v| := fun v _ => abs_nonneg _
    have h0 : ∑ v, |mv M x v| = 0 := le_antisymm (by omega) (sum_nonneg hnn)
    have hz : ∀ v, mv M x v = 0 := fun v => abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 h0 v (mem_univ _))
    have hx0 := hmin x (fun e => ⟨hx e, le_rfl⟩) hz
    exact ⟨fun e => by rw [hx0]; simp, by rw [sum_eq_zero fun e _ => hx0 e]; simp⟩
  | succ n ih =>
    intro x hx hmin hn
    by_cases hz : ∀ v, mv M x v = 0
    · have hx0 := hmin x (fun e => ⟨hx e, le_rfl⟩) hz
      exact ⟨fun e => by rw [hx0]; positivity, by rw [sum_eq_zero fun e _ => hx0 e]; positivity⟩
    · push Not at hz
      obtain ⟨v0, hv0⟩ := hz
      obtain ⟨p0, hp0⟩ : ∃ p : Bool, 0 < sg p * mv M x v0 := by
        rcases lt_or_gt_of_ne hv0 with h | h
        · exact ⟨false, by simp [sg]; omega⟩
        · exact ⟨true, by simp [sg]; omega⟩
      have hs : sg p0 = 1 ∨ sg p0 = -1 := by cases p0 <;> simp [sg]
      have hneg : sg (!p0) = - sg p0 := by cases p0 <;> simp [sg]
      obtain ⟨z, hz1, hzT, hzd⟩ := walk M hM x T hT hmin (mv M x) (fun _ => rfl) v0 (sg p0) hs _ (fun _ => 0) v0 (!p0) ∅
        ⟨fun e => ⟨le_rfl, hx e⟩, fun v => by rw [hneg]; unfold mv dl; split_ifs <;> simp,
          fun ρ h => by simp at h, fun e => by simp, fun _ _ => rfl⟩ le_rfl
        (by rw [hneg]; simp only [dl, if_true]; rcases hs with h | h <;> rw [h] at hp0 ⊢ <;> omega)
      let y : E → ℤ := fun e => x e - z e
      have hy : ∀ e, 0 ≤ y e := fun e => by have := hz1 e; dsimp only [y]; omega
      have hymin : Mini M y := fun u hu1 hu2 e => hmin u (fun e => ⟨(hu1 e).1, by have a := (hu1 e).2; have b := hz1 e; dsimp only [y] at a; omega⟩) hu2 e
      have hdec : ∑ v, |mv M y v| + 1 ≤ ∑ v, |mv M x v| := by
        have key : ∀ (g : V → ℤ) (w : V) (p : Bool), 0 < sg p * g w → ∑ v, |g v - dl w (sg p) v| + 1 = ∑ v, |g v| := by
          intro g w p h
          have : ∀ v, |g v - dl w (sg p) v| = |g v| - dl w 1 v := by
            intro v
            by_cases hv : v = w
            · subst hv
              simp only [dl, if_true]
              cases p <;> simp only [sg] at h ⊢ <;> simp at h ⊢
              · rw [abs_of_neg h, abs_of_nonpos (by omega)]; ring
              · rw [abs_of_pos h, abs_of_nonneg (by omega)]
            · simp [dl, hv]
          rw [sum_congr rfl fun v _ => this v, sum_sub_distrib]; simp [dl]
        have k1 := key (mv M x) v0 p0 hp0
        rcases hzd with h | ⟨w, p, hwp, h⟩
        · rw [← k1]
          refine add_le_add (le_of_eq (sum_congr rfl fun v _ => ?_)) le_rfl
          rw [mv_sub, h]
        · have k2 := key (fun v => mv M x v - dl v0 (sg p0) v) w p hwp
          have : ∑ v, |mv M y v| = ∑ v, |mv M x v - dl v0 (sg p0) v - dl w (sg p) v| :=
            sum_congr rfl fun v _ => by rw [mv_sub, h]; congr 1; ring
          rw [this]; omega
      obtain ⟨i1, i2⟩ := ih y hy hymin (by omega)
      constructor
      · intro e; have a := i1 e; have b := hz1 e; dsimp only [y] at a; push_cast; omega
      · have : ∑ e ∈ T, x e = ∑ e ∈ T, y e + ∑ e ∈ T, z e := by rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => by dsimp only [y]; ring
        rw [this]; push_cast; omega

theorem mini_ex (M : V → E → ℤ) (n : ℕ) : ∀ x : E → ℤ, (∀ e, 0 ≤ x e) → (∑ e, x e).toNat ≤ n →
    ∃ y, (∀ e, 0 ≤ y e ∧ y e ≤ x e) ∧ (∀ v, mv M y v = mv M x v) ∧ Mini M y := by
  induction n with
  | zero =>
    intro x hx hn
    refine ⟨x, fun e => ⟨hx e, le_rfl⟩, fun _ => rfl, fun z hz _ e => ?_⟩
    have h0 : ∑ e, x e = 0 := le_antisymm (by omega) (sum_nonneg fun e _ => hx e)
    have := (sum_eq_zero_iff_of_nonneg fun e _ => hx e).1 h0 e (mem_univ _)
    have := hz e; omega
  | succ n ih =>
    intro x hx hn
    by_cases hm : Mini M x
    · exact ⟨x, fun e => ⟨hx e, le_rfl⟩, fun _ => rfl, hm⟩
    · unfold Mini at hm; push Not at hm
      obtain ⟨z, hz1, hz2, e0, he0⟩ := hm
      have hzpos : 1 ≤ ∑ e, z e := by
        have : z e0 ≤ ∑ e, z e := single_le_sum (fun e _ => (hz1 e).1) (mem_univ e0)
        have := (hz1 e0).1; omega
      have hs : ∑ e, (x e - z e) = ∑ e, x e - ∑ e, z e := sum_sub_distrib _ _
      obtain ⟨y, hy1, hy2, hy3⟩ := ih (fun e => x e - z e) (fun e => by have := hz1 e; omega) (by rw [hs]; omega)
      exact ⟨y, fun e => ⟨(hy1 e).1, by have a := (hy1 e).2; have b := hz1 e; omega⟩,
        fun v => by rw [hy2, mv_sub, hz2]; ring, hy3⟩

theorem two_ended (M : V → E → ℤ) (hM : ∀ e, ∑ v, |M v e| ≤ 2) (T : Finset E)
    (hT : ∀ e ∈ T, ∑ v, |M v e| ≤ 1) (x : E → ℤ) :
    ∃ y : E → ℤ, (∀ e, (0 ≤ y e ∧ y e ≤ x e) ∨ (x e ≤ y e ∧ y e ≤ 0)) ∧ (∀ v, mv M y v = mv M x v) ∧
      (∀ e, |y e| ≤ 2 * ∑ v, |mv M x v|) ∧ ∑ e ∈ T, |y e| ≤ ∑ v, |mv M x v| := by
  let σ : E → ℤ := fun e => if 0 ≤ x e then 1 else -1
  have hσ : ∀ e, σ e = 1 ∨ σ e = -1 := fun e => by dsimp only [σ]; split_ifs <;> simp
  have hσ2 : ∀ e, σ e * σ e = 1 := fun e => by rcases hσ e with h | h <;> rw [h] <;> norm_num
  let N : V → E → ℤ := fun v e => M v e * σ e
  have hab : ∀ v e, |N v e| = |M v e| := fun v e => by rcases hσ e with h | h <;> simp [N, h]
  have hax : ∀ e, σ e * x e = |x e| := fun e => by
    dsimp only [σ]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (by omega)]; ring
  have hNM : ∀ y v, mv N y v = mv M (fun e => σ e * y e) v := fun y v => by
    unfold mv; exact sum_congr rfl fun e _ => by dsimp only [N]; ring
  obtain ⟨y, hy1, hy2, hy3⟩ := mini_ex N _ (fun e => |x e|) (fun e => abs_nonneg _) le_rfl
  have hd : ∀ v, mv N y v = mv M x v := fun v => by
    rw [hy2, hNM]; unfold mv
    exact sum_congr rfl fun e _ => by dsimp only; rw [← hax, ← mul_assoc (σ e), hσ2, one_mul]
  obtain ⟨b1, b2⟩ := mini_bound N (fun e => by rw [sum_congr rfl fun v _ => hab v e]; exact hM e) T
    (fun e he => by rw [sum_congr rfl fun v _ => hab v e]; exact hT e he) _ y (fun e => (hy1 e).1) hy3 le_rfl
  have hc : (((∑ v, |mv N y v|).toNat : ℕ) : ℤ) = ∑ v, |mv M x v| := by
    rw [Int.toNat_of_nonneg (sum_nonneg fun v _ => abs_nonneg _)]
    exact sum_congr rfl fun v _ => by rw [hd]
  rw [hc] at b1 b2
  have hya : ∀ e, |σ e * y e| = y e := fun e => by
    rcases hσ e with h | h <;> simp [h, abs_of_nonneg (hy1 e).1]
  refine ⟨fun e => σ e * y e, fun e => ?_, fun v => by rw [← hNM, hd], fun e => ?_, ?_⟩
  · have := hy1 e
    dsimp only [σ]; split_ifs with h
    · left; rw [abs_of_nonneg h] at this; omega
    · right; rw [abs_of_neg (by omega)] at this; omega
  · dsimp only; rw [hya]; exact b1 e
  · rw [sum_congr rfl fun e _ => hya e]; exact b2

end TwoEnded

end PEqualNP.Outside.L_lib_2394

namespace PEqualNP.Outside.L_lib_2394
open Finset
private theorem ps (s : ℕ → ℕ) (i : ℕ) : pos s (i+1) = pos s i + s i := sum_range_succ ..
private theorem pm (s : ℕ → ℕ) : Monotone (pos s) :=
  monotone_nat_of_le_succ fun i => by rw [ps]; omega

private def seg (g : ℕ → ℤ) (a n : ℕ) := ∑ k ∈ range n, g (a+k)

private theorem tel (g : ℕ → ℤ) (a n : ℕ) :
    seg (fun k => g (k+1)-g k) a n = g (a+n)-g a := by
  induction n with
  | zero => simp [seg]
  | succ n ih => simp only [seg, sum_range_succ] at *; rw [ih]; simp [Nat.add_assoc]

private theorem splitSeg (s : ℕ → ℕ) (g : ℕ → ℤ) (a b : ℕ) (hab : a ≤ b) :
    seg g (pos s a) (pos s b - pos s a) =
      ∑ i ∈ Ico a b, seg g (pos s i) (s i) := by
  induction b, hab using Nat.le_induction with
  | base => simp [seg]
  | succ b hab ih =>
    have hm := pm s hab
    rw [sum_Ico_succ_top hab, ← ih, ps, show pos s b + s b - pos s a =
      (pos s b - pos s a) + s b by omega]
    simp only [seg, sum_range_add, ← Nat.add_assoc, Nat.add_sub_of_le hm]

private theorem path (g : ℕ → Fin 3) (a n : ℕ)
    (hd : ∀ k < n, g (a+k) ≠ g (a+k+1)) :
    let z := seg (fun k => st (g k) (g (k+1))) a n
    |z| ≤ n ∧ (z-n)%2=0 ∧ (z-((g (a+n)).val-(g a).val : ℤ))%3=0 := by
  dsimp only
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    obtain ⟨hh,hp,ht⟩ := ih (fun k hk => hd k (by omega))
    have he := hd n (by omega)
    have step : ∀ x y : Fin 3, x ≠ y →
        (st x y = 1 ∨ st x y = -1) ∧ (st x y - (y.val-x.val : ℤ))%3=0 := by decide
    obtain ⟨hs,hm⟩ := step _ _ he
    simp only [seg, sum_range_succ, Nat.cast_succ, ← Nat.add_assoc] at *
    rw [abs_le] at hh ⊢
    rcases hs with hs|hs <;> omega

private theorem insideIdx (s : ℕ → ℕ) {a b i x : ℕ}
    (lo : pos s i ≤ x) (hi : x ≤ pos s (i+1))
    (h₁ : pos s a < x) (h₂ : x < pos s b) : a ≤ i ∧ i < b := by
  constructor
  · by_contra! hn; have := pm s (show i+1 ≤ a by omega); omega
  · by_contra! hn; have := pm s hn; omega

private theorem gridIdx (s : ℕ → ℕ) {a b i : ℕ}
    (ha : pos s a < pos s i) (hb : pos s i < pos s b) : a < i ∧ i < b :=
  ⟨(pm s).reflect_lt ha, (pm s).reflect_lt hb⟩

private theorem square (a b c d : Fin 3) (ab : a ≠ b) (bd : b ≠ d)
    (ac : a ≠ c) (cd : c ≠ d) : st b d - st a c = st c d - st a b := by
  exact (by decide : ∀ a b c d : Fin 3, a ≠ b → b ≠ d → a ≠ c → c ≠ d →
    st b d - st a c = st c d - st a b) a b c d ab bd ac cd

private theorem rect (H V : ℕ → ℕ → ℤ) (a b w h : ℕ)
    (sq : ∀ x, a ≤ x → x < a+w → ∀ y, b ≤ y → y < b+h →
      V (x+1) y - V x y = H x (y+1) - H x y) :
    seg (fun x => H x b) a w + seg (V (a+w)) b h -
    seg (fun x => H x (b+h)) a w - seg (V a) b h = 0 := by
  have row (x) (hx : x ∈ range w) :
      seg (V (a+x+1)) b h - seg (V (a+x)) b h = H (a+x) (b+h) - H (a+x) b := by
    rw [← tel (H (a+x)) b h]
    simp only [seg, ← sum_sub_distrib]
    apply sum_congr rfl
    intro y hy
    exact sq _ (by omega) (by have := mem_range.mp hx; omega) _ (by omega) (by have := mem_range.mp hy; omega)
  have eqn := sum_congr (s₁ := range w) rfl row
  have ht := tel (fun x => seg (V x) b h) a w
  simp only [seg] at *
  rw [eqn, sum_sub_distrib] at ht
  omega
theorem extract (nx ny h : ℕ) (l r b t : Fin h → ℕ) (c : ℕ → ℕ → Fin 3) (sx sy : ℕ → ℕ)
    (hg : Geo nx ny h l r b t) (hs : Gaps nx ny h l r b t sx sy) (f : ℕ → ℕ → Fin 3)
    (hf : Fcol nx ny l r b t c sx sy f) :
    ∃ HR VR, Good nx ny l r b t c sx sy HR VR ∧ ∀ q, rise l r b t sx sy f q = riseG l r b t HR VR q
 := by
  let X := pos sx
  let Y := pos sy
  let H := fun x y => st (f x y) (f (x+1) y)
  let V := fun x y => st (f x y) (f x (y+1))
  let HR := fun i j => seg (fun x => H x (Y j)) (X i) (sx i)
  let VR := fun i j => seg (fun y => V (X i) y) (Y j) (sy j)
  refine ⟨HR, VR, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi j hj hv
    have en : X (i+1) = X i + sx i := ps ..
    have limit := pm sx (show i+1 ≤ nx by omega)
    change X (i+1) ≤ X nx at limit
    have other := pm sy hj
    have mesh (u : ℕ) (lo : X i ≤ u) (hi : u ≤ X (i+1)) :
        Msh l r b t sx sy u (Y j) := by
      intro q ⟨hx,hx',hy,hy'⟩
      obtain ⟨h₁,h₂⟩ := insideIdx sx lo hi hx hx'
      obtain ⟨h₃,h₄⟩ := gridIdx sy hy hy'
      exact hv q ⟨h₁,h₂,h₃,h₄⟩
    have pp := path (fun x => f x (Y j)) (X i) (sx i) (by
      intro k hk
      exact (hf.1 _ (by change X i + k ≤ X nx; omega) _ other (mesh _ (by omega) (by omega))).1
        (by change X i+k < X nx; omega) (mesh _ (by omega) (by omega)))
    dsimp only at pp
    rw [← en, hf.2 (i+1) (by omega) j (by omega) (mesh (X (i+1)) (by omega) (by omega)),
      hf.2 i (by omega) j (by omega) (mesh (X i) (by omega) (by omega))] at pp
    exact pp
  · intro i hi j hj hv
    have en : Y (j+1) = Y j + sy j := ps ..
    have limit := pm sy (show j+1 ≤ ny by omega)
    change Y (j+1) ≤ Y ny at limit
    have other := pm sx hi
    have mesh (u : ℕ) (lo : Y j ≤ u) (hi : u ≤ Y (j+1)) :
        Msh l r b t sx sy (X i) u := by
      intro q ⟨hx,hx',hy,hy'⟩
      obtain ⟨h₁,h₂⟩ := gridIdx sx hx hx'
      obtain ⟨h₃,h₄⟩ := insideIdx sy lo hi hy hy'
      exact hv q ⟨h₁,h₂,h₃,h₄⟩
    have pp := path (fun y => f (X i) y) (Y j) (sy j) (by
      intro k hk
      exact (hf.1 _ other _ (by change Y j + k ≤ Y ny; omega) (mesh _ (by omega) (by omega))).2
        (by change Y j+k < Y ny; omega) (mesh _ (by omega) (by omega)))
    dsimp only at pp
    rw [← en, hf.2 i (by omega) (j+1) (by omega) (mesh (Y (j+1)) (by omega) (by omega)),
      hf.2 i (by omega) j (by omega) (mesh (Y j) (by omega) (by omega))] at pp
    exact pp
  · intro i hi j hj hsld
    have ex : X (i+1) = X i + sx i := ps ..
    have ey : Y (j+1) = Y j + sy j := ps ..
    have bx : X (i+1) ≤ X nx := pm sx (by omega)
    have byy : Y (j+1) ≤ Y ny := pm sy (by omega)
    have mesh (x y) (hx : X i ≤ x) (hx' : x ≤ X (i+1)) (hy : Y j ≤ y) (hy' : y ≤ Y (j+1)) :
        Msh l r b t sx sy x y := by
      intro q ⟨u,v,w,z⟩
      obtain ⟨p,p'⟩ := insideIdx sx hx hx' u v
      obtain ⟨q₁,q₂⟩ := insideIdx sy hy hy' w z
      exact hsld q ⟨p,p',q₁,q₂⟩
    dsimp only [HR,VR]
    rw [ex,ey]
    apply rect
    intro x hx hx' y hy hy'
    have proper (u v) (u₀ : X i ≤ u) (u₁ : u ≤ X (i+1)) (v₀ : Y j ≤ v) (v₁ : v ≤ Y (j+1)) :=
      hf.1 u (u₁.trans bx) v (v₁.trans byy) (mesh _ _ u₀ u₁ v₀ v₁)
    apply square
    · exact (proper x y (by omega) (by omega) (by omega) (by omega)).1 (by change x < X nx; omega) (mesh _ _ (by omega) (by omega) (by omega) (by omega))
    · exact (proper (x+1) y (by omega) (by omega) (by omega) (by omega)).2 (by change y < Y ny; omega) (mesh _ _ (by omega) (by omega) (by omega) (by omega))
    · exact (proper x y (by omega) (by omega) (by omega) (by omega)).2 (by change y < Y ny; omega) (mesh _ _ (by omega) (by omega) (by omega) (by omega))
    · exact (proper x (y+1) (by omega) (by omega) (by omega) (by omega)).1 (by change x < X nx; omega) (mesh _ _ (by omega) (by omega) (by omega) (by omega))
  · intro q
    obtain ⟨_,hl,_,_,hb,_⟩ := hg.ins q
    have hx := pm sx hl.le
    have hy := pm sy hb.le
    simp only [rise, Nat.add_sub_of_le hx, Nat.add_sub_of_le hy, riseG, sum_sub_distrib]
    unfold HR VR
    simp only [X,Y,H,V]
    rw [← splitSeg sx _ _ _ hl.le, ← splitSeg sx _ _ _ hl.le,
      ← splitSeg sy _ _ _ hb.le, ← splitSeg sy _ _ _ hb.le]
    rfl
end PEqualNP.Outside.L_lib_2394

namespace PEqualNP.Outside.L_lib_2394
open Finset
private def tent (w d a : ℤ) := max (-a) (d - (w-a))

private theorem tent_zero {w d : ℤ} (h : |d| ≤ w) : tent w d 0 = 0 := by
  have := (abs_le.mp h).2
  simp [tent, max_eq_left (show d - w ≤ 0 by omega)]

private theorem tent_end {w d : ℤ} (h : |d| ≤ w) : tent w d w = d := by
  have := (abs_le.mp h).1
  simp [tent, max_eq_right this]

private theorem tent_step {w d a : ℤ} (h : (d-w)%2 = 0) :
    tent w d (a+1) - tent w d a = 1 ∨ tent w d (a+1) - tent w d a = -1 := by
  unfold tent
  omega

private def patch (w h p q r x y : ℤ) :=
  max (tent w p x - y) (q + tent w r x - (h-y))

private theorem patch_bottom {w h p q r x : ℤ} (hq : |q| ≤ h) (hs : |q+r-p| ≤ h) :
    patch w h p q r x 0 = tent w p x := by
  obtain ⟨_,_⟩ := abs_le.mp hq
  obtain ⟨_,_⟩ := abs_le.mp hs
  unfold patch tent
  omega

private theorem patch_top {w h p q r x : ℤ} (hq : |q| ≤ h) (hs : |q+r-p| ≤ h) :
    patch w h p q r x h = q + tent w r x := by
  obtain ⟨_,_⟩ := abs_le.mp hq
  obtain ⟨_,_⟩ := abs_le.mp hs
  unfold patch tent
  omega

private theorem patch_left {w h p q r y : ℤ} (hp : |p| ≤ w) (hr : |r| ≤ w) :
    patch w h p q r 0 y = tent h q y := by
  unfold patch
  rw [tent_zero hp,tent_zero hr]
  simp [tent]

private theorem patch_right {w h p q r y : ℤ} (hp : |p| ≤ w) (hr : |r| ≤ w) :
    patch w h p q r w y = p + tent h (q+r-p) y := by
  unfold patch
  rw [tent_end hp,tent_end hr]
  unfold tent
  omega

private theorem patch_steps {w h p q r x y : ℤ} (hp : (p-w)%2=0)
    (hr : (r-w)%2=0) (hq : (q-h)%2=0) :
    (patch w h p q r (x+1) y - patch w h p q r x y = 1 ∨
     patch w h p q r (x+1) y - patch w h p q r x y = -1) ∧
    (patch w h p q r x (y+1) - patch w h p q r x y = 1 ∨
     patch w h p q r x (y+1) - patch w h p q r x y = -1) := by
  unfold patch tent
  constructor <;> omega

private def paint (c : Fin 3) (d : ℤ) : Fin 3 :=
  ⟨((c.val + d) % 3).toNat, by omega⟩

private theorem paint_step {c : Fin 3} {a b : ℤ} (h : b-a=1 ∨ b-a= -1) :
    paint c a ≠ paint c b ∧ st (paint c a) (paint c b) = b-a := by
  have hval : (paint c a).val ≠ (paint c b).val := by simp only [paint]; omega
  refine ⟨fun e => hval (congrArg Fin.val e), ?_⟩
  simp only [st, paint]
  split_ifs <;> omega

private theorem psY (s : ℕ → ℕ) (i : ℕ) : pos s (i+1) = pos s i + s i := by
  simp [pos, sum_range_succ]

private theorem pmY (s : ℕ → ℕ) : Monotone (pos s) :=
  monotone_nat_of_le_succ fun i => by rw [psY]; omega

private theorem plt {s : ℕ → ℕ} {n i j : ℕ} (hp : ∀ k < n, 0 < s k)
    (hij : i < j) (hj : j ≤ n) : pos s i < pos s j := by
  have := pmY s (show i+1 ≤ j by omega)
  rw [psY] at this
  have := hp i (by omega)
  omega

private def idx (s : ℕ → ℕ) (n x : ℕ) := Nat.findGreatest (fun k => pos s k ≤ x) n

private theorem idx_spec (s : ℕ → ℕ) (n x : ℕ) :
    idx s n x ≤ n ∧ pos s (idx s n x) ≤ x ∧
    (idx s n x < n → x < pos s (idx s n x+1)) := by
  refine ⟨Nat.findGreatest_le .., Nat.findGreatest_spec (P := fun k => pos s k ≤ x) (m := 0) (by omega) (by simp [pos]), ?_⟩
  intro hn
  by_contra! hh
  have : idx s n x + 1 ≤ idx s n x := Nat.le_findGreatest (by omega) hh
  omega

private theorem idx_grid {s : ℕ → ℕ} {n i : ℕ} (hp : ∀ k < n, 0 < s k)
    (hi : i ≤ n) : idx s n (pos s i) = i := by
  have ha : i ≤ idx s n (pos s i) := Nat.le_findGreatest hi le_rfl
  obtain ⟨hb,hc,_⟩ := idx_spec s n (pos s i)
  by_contra hn
  have := plt hp (show i < idx s n (pos s i) by omega) hb
  omega

private theorem idx_open {s : ℕ → ℕ} {n i x : ℕ} (hi : i < n)
    (ha : pos s i ≤ x) (hb : x < pos s (i+1)) : idx s n x = i := by
  have hc : i ≤ idx s n x := Nat.le_findGreatest (by omega) ha
  have hd := (idx_spec s n x).2.1
  by_contra hn
  have := pmY s (show i+1 ≤ idx s n x by omega)
  omega

private def coloring (nx ny : ℕ) (c : ℕ → ℕ → Fin 3) (sx sy : ℕ → ℕ)
    (H V : ℕ → ℕ → ℤ) (x y : ℕ) : Fin 3 :=
  let i := idx sx nx x
  let j := idx sy ny y
  let u : ℤ := (x : ℤ) - pos sx i
  let v : ℤ := (y : ℤ) - pos sy j
  paint (c i j) (if u=0 then (if v=0 then 0 else tent (sy j) (V i j) v)
    else if v=0 then tent (sx i) (H i j) u
    else patch (sx i) (sy j) (H i j) (V i j) (H i (j+1)) u v)

private theorem paint_zero (c : Fin 3) : paint c 0 = c := by
  apply Fin.ext
  simp only [paint]
  have := c.isLt
  omega

private theorem paint_shift {c d : Fin 3} {p : ℤ}
    (h : (p - ((d.val : ℤ) - c.val)) % 3 = 0) (a : ℤ) :
    paint d a = paint c (p+a) := by
  apply Fin.ext
  simp only [paint]
  omega

section
variable {nx ny h : ℕ} {l r b t : Fin h → ℕ} {c : ℕ → ℕ → Fin 3}
  {sx sy : ℕ → ℕ} {H V : ℕ → ℕ → ℤ}

private theorem grid_color (hs : Gaps nx ny h l r b t sx sy) {i j : ℕ} (hi : i ≤ nx) (hj : j ≤ ny) :
    coloring nx ny c sx sy H V (pos sx i) (pos sy j) = c i j := by
  simp [coloring,idx_grid hs.px hi, idx_grid hs.py hj,paint_zero]

private theorem edgeH (hs : Gaps nx ny h l r b t sx sy) (g : Good nx ny l r b t c sx sy H V)
    {i j x : ℕ} (hi : i < nx) (hj : j ≤ ny) (hv : visH l r b t i j)
    (ha : pos sx i ≤ x) (hb : x ≤ pos sx (i+1)) :
    coloring nx ny c sx sy H V x (pos sy j) = paint (c i j) (tent (sx i) (H i j) (x - (pos sx i : ℤ))) := by
  obtain ⟨h1,_,h3⟩ := g.hb i hi j hj hv
  rcases hb.lt_or_eq with hx | rfl
  · simp only [coloring,idx_open hi ha hx,idx_grid hs.py hj,sub_self,ite_true]
    split <;> rename_i e
    · rw [e,tent_zero h1]
    · rfl
  · rw [grid_color hs (by omega) hj,psY,Nat.cast_add]
    simp only [add_sub_cancel_left,tent_end h1]
    simpa [paint_zero] using paint_shift h3 0

private theorem edgeV (hs : Gaps nx ny h l r b t sx sy) (g : Good nx ny l r b t c sx sy H V)
    {i j y : ℕ} (hi : i ≤ nx) (hj : j < ny) (hv : visV l r b t i j)
    (ha : pos sy j ≤ y) (hb : y ≤ pos sy (j+1)) :
    coloring nx ny c sx sy H V (pos sx i) y = paint (c i j) (tent (sy j) (V i j) (y - (pos sy j : ℤ))) := by
  obtain ⟨h1,_,h3⟩ := g.vb i hi j hj hv
  rcases hb.lt_or_eq with hy | rfl
  · simp only [coloring,idx_open hj ha hy,idx_grid hs.px hi,sub_self,ite_true]
    split <;> rename_i e
    · rw [e,tent_zero h1]
    · rfl
  · rw [grid_color hs hi (by omega),psY,Nat.cast_add]
    simp only [add_sub_cancel_left,tent_end h1]
    simpa [paint_zero] using paint_shift h3 0

private theorem sides {i j} (s : solid l r b t i j) :
    visH l r b t i j ∧ visH l r b t i (j+1) ∧ visV l r b t i j ∧ visV l r b t (i+1) j := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro q bad <;> have := s q <;> omega

private theorem face (hs : Gaps nx ny h l r b t sx sy) (g : Good nx ny l r b t c sx sy H V)
    {i j x y : ℕ} (hi : i < nx) (hj : j < ny) (s : solid l r b t i j)
    (xa : pos sx i ≤ x) (xb : x ≤ pos sx (i+1)) (ya : pos sy j ≤ y) (yb : y ≤ pos sy (j+1)) :
    coloring nx ny c sx sy H V x y = paint (c i j) (patch (sx i) (sy j) (H i j) (V i j) (H i (j+1))
      (x - (pos sx i : ℤ)) (y - (pos sy j : ℤ))) := by
  obtain ⟨hb,ht,hl,hr⟩ := sides s
  have p := g.hb i hi j hj.le hb
  have r' := g.hb i hi (j+1) hj ht
  have q := g.vb i hi.le j hj hl
  have z := g.vb (i+1) hi j hj hr
  have ec := g.circ i hi j hj s
  have eqv : V i j + H i (j+1) - H i j = V (i+1) j := by omega
  rcases xb.lt_or_eq with xi | rfl
  · rcases yb.lt_or_eq with yi | rfl
    · by_cases xe : x = pos sx i
      · subst x
        rw [edgeV hs g hi.le hj hl ya yb,sub_self,patch_left p.1 r'.1]
      by_cases ye : y = pos sy j
      · subst y
        rw [edgeH hs g hi hj.le hb xa xb,sub_self,patch_bottom q.1 (eqv ▸ z.1)]
      have xu : (x : ℤ) - pos sx i ≠ 0 := by omega
      have yu : (y : ℤ) - pos sy j ≠ 0 := by omega
      simp [coloring,idx_open hi xa xi,idx_open hj ya yi,xu,yu]
    · rw [edgeH hs g hi hj ht xa xb,psY sy j,Nat.cast_add,add_sub_cancel_left,
          patch_top q.1 (eqv ▸ z.1),paint_shift q.2.2]
  · rw [edgeV hs g hi hj hr ya yb,psY sx i,Nat.cast_add,add_sub_cancel_left,
        patch_right p.1 r'.1,eqv,paint_shift p.2.2]

private theorem interval_step {s : ℕ → ℕ} {n x : ℕ} (hx : x < pos s n) :
    ∃ i < n, pos s i ≤ x ∧ x+1 ≤ pos s (i+1) := by
  obtain ⟨ha,hb,hc⟩ := idx_spec s n x
  have hn : idx s n x < n := by
    rcases ha.lt_or_eq with hl | he
    · exact hl
    · rw [he] at hb
      omega
  exact ⟨_,hn,hb,hc hn⟩

private theorem interval_point {s : ℕ → ℕ} {n x : ℕ} (hx : x ≤ pos s n) :
    (∃ i ≤ n, x = pos s i) ∨ ∃ i < n, pos s i < x ∧ x < pos s (i+1) := by
  obtain ⟨ha,hb,hc⟩ := idx_spec s n x
  rcases hb.lt_or_eq with hh | he
  · right
    have hn : idx s n x < n := by
      rcases ha.lt_or_eq with hl | he
      · exact hl
      · rw [he] at hh
        omega
    exact ⟨_,hn,hh,hc hn⟩
  · exact Or.inl ⟨_,ha,he.symm⟩

private theorem avoid_step {a b x : ℕ} (hw : a+2 ≤ b) (ha : a ≤ x) (hb : x+1 ≤ b)
    (hm : ¬ (a<x ∧ x<b)) (hn : ¬ (a<x+1 ∧ x+1<b)) : False := by omega

private theorem properH (hg : Geo nx ny h l r b t) (hs : Gaps nx ny h l r b t sx sy)
    (g : Good nx ny l r b t c sx sy H V) {x y : ℕ} (ha : x < pos sx nx)
    (hb : y ≤ pos sy ny) (hm : Msh l r b t sx sy x y) (hn : Msh l r b t sx sy (x+1) y) :
    coloring nx ny c sx sy H V x y ≠ coloring nx ny c sx sy H V (x+1) y := by
  obtain ⟨i,hi,a1,a2⟩ := interval_step ha
  rcases interval_point hb with ⟨j,hj,rfl⟩ | ⟨j,hj,b1,b2⟩
  · have vis : visH l r b t i j := by
      intro q bad
      obtain ⟨d1,d2,d3,d4⟩ := bad
      have e1 := pmY sx d1
      have e2 := pmY sx (show i+1 ≤ r q by omega)
      have e3 := plt hs.py d3 hj
      have e4 := plt hs.py d4 (by have := hg.ins q; omega)
      have m := hm q
      have n := hn q
      apply avoid_step (hs.wide q).1 (by omega : pos sx (l q) ≤ x) (by omega)
      all_goals omega
    rw [edgeH hs g hi hj vis a1 (by omega),edgeH hs g hi hj vis (by omega) a2]
    push_cast
    rw [show (x : ℤ)+1-pos sx i = (x- (pos sx i : ℤ))+1 by ring]
    exact (paint_step (tent_step (g.hb i hi j hj vis).2.1)).1
  · have sol : solid l r b t i j := by
      intro q bad
      obtain ⟨d1,d2,d3,d4⟩ := bad
      have e1 := pmY sx d1
      have e2 := pmY sx (show i+1 ≤ r q by omega)
      have e3 := pmY sy d3
      have e4 := pmY sy (show j+1 ≤ t q by omega)
      have m := hm q
      have n := hn q
      apply avoid_step (hs.wide q).1 (by omega : pos sx (l q) ≤ x) (by omega)
      all_goals omega
    obtain ⟨p,r',q,_⟩ := sides sol
    rw [face hs g hi hj sol (by omega) (by omega) (by omega) (by omega),
        face hs g hi hj sol (by omega) (by omega) (by omega) (by omega)]
    push_cast
    rw [show (x : ℤ)+1-pos sx i = (x- (pos sx i : ℤ))+1 by ring]
    exact (paint_step (patch_steps (g.hb i hi j hj.le p).2.1 (g.hb i hi (j+1) hj r').2.1
      (g.vb i hi.le j hj q).2.1).1).1

private theorem properV (hg : Geo nx ny h l r b t) (hs : Gaps nx ny h l r b t sx sy)
    (g : Good nx ny l r b t c sx sy H V) {x y : ℕ} (ha : y < pos sy ny)
    (hb : x ≤ pos sx nx) (hm : Msh l r b t sx sy x y) (hn : Msh l r b t sx sy x (y+1)) :
    coloring nx ny c sx sy H V x y ≠ coloring nx ny c sx sy H V x (y+1) := by
  obtain ⟨j,hj,a1,a2⟩ := interval_step ha
  rcases interval_point hb with ⟨i,hi,rfl⟩ | ⟨i,hi,b1,b2⟩
  · have vis : visV l r b t i j := by
      intro q bad
      obtain ⟨d3,d4,d1,d2⟩ := bad
      have e1 := pmY sy d1
      have e2 := pmY sy (show j+1 ≤ t q by omega)
      have e3 := plt hs.px d3 hi
      have e4 := plt hs.px d4 (by have := hg.ins q; omega)
      have m := hm q
      have n := hn q
      apply avoid_step (hs.wide q).2 (by omega : pos sy (b q) ≤ y) (by omega)
      all_goals omega
    rw [edgeV hs g hi hj vis a1 (by omega),edgeV hs g hi hj vis (by omega) a2]
    push_cast
    rw [show (y : ℤ)+1-pos sy j = (y- (pos sy j : ℤ))+1 by ring]
    exact (paint_step (tent_step (g.vb i hi j hj vis).2.1)).1
  · have sol : solid l r b t i j := by
      intro q bad
      obtain ⟨d1,d2,d3,d4⟩ := bad
      have e1 := pmY sx d1
      have e2 := pmY sx (show i+1 ≤ r q by omega)
      have e3 := pmY sy d3
      have e4 := pmY sy (show j+1 ≤ t q by omega)
      have m := hm q
      have n := hn q
      apply avoid_step (hs.wide q).2 (by omega : pos sy (b q) ≤ y) (by omega)
      all_goals omega
    obtain ⟨p,r',q,_⟩ := sides sol
    rw [face hs g hi hj sol (by omega) (by omega) (by omega) (by omega),
        face hs g hi hj sol (by omega) (by omega) (by omega) (by omega)]
    push_cast
    rw [show (y : ℤ)+1-pos sy j = (y- (pos sy j : ℤ))+1 by ring]
    exact (paint_step (patch_steps (g.hb i hi j hj.le p).2.1 (g.hb i hi (j+1) hj r').2.1
      (g.vb i hi.le j hj q).2.1).2).1

private theorem line_sum {s : ℕ → ℕ} {L R : ℕ} (hLR : L ≤ R)
    (a : ℕ → Fin 3) (d : ℕ → ℤ) (cc : ℕ → Fin 3)
    (ok : ∀ i, L ≤ i → i < R → |d i| ≤ s i ∧ (d i - s i)%2=0 ∧
      ∀ k ≤ s i, a (pos s i + k) = paint (cc i) (tent (s i) (d i) k)) :
    ∑ k ∈ range (pos s R - pos s L), st (a (pos s L + k)) (a (pos s L + k + 1)) =
      ∑ i ∈ Ico L R, d i := by
  induction R, hLR using Nat.le_induction with
  | base => simp
  | succ R hR ih =>
    have hp := pmY s hR
    obtain ⟨bd,par,ed⟩ := ok R hR (by omega)
    rw [show pos s (R+1) - pos s L = (pos s R - pos s L) + s R by rw [psY]; omega,
        sum_range_add, sum_Ico_succ_top hR, ih (fun i h1 h2 => ok i h1 (by omega))]
    congr 1
    simp only [← Nat.add_assoc, Nat.add_sub_of_le hp]
    have ht := sum_range_induction (fun k => st (a (pos s R + k)) (a (pos s R + k + 1)))
      (fun k => tent (s R) (d R) k) (by simpa using tent_zero bd) (s R) (by
        intro k hk
        rw [Nat.add_assoc, ed k hk.le, ed (k+1) hk]
        push_cast
        have hh := (paint_step (c := cc R) (tent_step (a := (k : ℤ)) par)).2
        omega
        )
    exact ht.trans (tent_end bd)

private theorem hole_sides (hg : Geo nx ny h l r b t) (q : Fin h) :
    (∀ i, l q ≤ i → i < r q → visH l r b t i (b q) ∧ visH l r b t i (t q)) ∧
    (∀ j, b q ≤ j → j < t q → visV l r b t (l q) j ∧ visV l r b t (r q) j) := by
  have bounds := hg.ins q
  constructor <;> intro k hk hk' <;> constructor <;> intro z hz <;>
    by_cases e : q=z
  all_goals first | subst z; omega | have := hg.dis q z e; omega

end
theorem build (nx ny h : ℕ) (l r b t : Fin h → ℕ) (c : ℕ → ℕ → Fin 3) (sx sy : ℕ → ℕ)
    (hg : Geo nx ny h l r b t) (hs : Gaps nx ny h l r b t sx sy) (HR VR : ℕ → ℕ → ℤ)
    (hG : Good nx ny l r b t c sx sy HR VR) :
    ∃ f, Fcol nx ny l r b t c sx sy f ∧ ∀ q, rise l r b t sx sy f q = riseG l r b t HR VR q
 := by
  let f := coloring nx ny c sx sy HR VR
  refine ⟨f, ⟨?_,?_⟩,?_⟩
  · intro x hx y hy hm
    exact ⟨fun h hn => properH hg hs hG h hy hm hn, fun h hn => properV hg hs hG h hx hm hn⟩
  · intro i hi j hj _
    exact grid_color hs hi hj
  intro q
  obtain ⟨_,hl,hr,_,hb,ht⟩ := hg.ins q
  obtain ⟨vh,vv⟩ := hole_sides hg q
  have hor (j : ℕ) (hj : j ≤ ny) (vis : ∀ i, l q ≤ i → i < r q → visH l r b t i j) :=
    line_sum (s := sx) hl.le (fun x => f x (pos sy j)) (fun i => HR i j) (fun i => c i j) (by
      intro i h1 h2
      have hi : i < nx := by omega
      have v := vis i h1 h2
      have o := hG.hb i hi j hj v
      refine ⟨o.1,o.2.1,?_⟩
      intro k hk
      have e := edgeH hs hG hi hj v (x := pos sx i + k) (by omega) (by rw [psY]; omega)
      simpa [f] using e)
  have ver (i : ℕ) (hi : i ≤ nx) (vis : ∀ j, b q ≤ j → j < t q → visV l r b t i j) :=
    line_sum (s := sy) hb.le (fun y => f (pos sx i) y) (fun j => VR i j) (fun j => c i j) (by
      intro j h1 h2
      have hj : j < ny := by omega
      have v := vis j h1 h2
      have o := hG.vb i hi j hj v
      refine ⟨o.1,o.2.1,?_⟩
      intro k hk
      have e := edgeV hs hG hi hj v (y := pos sy j + k) (by omega) (by rw [psY]; omega)
      simpa [f] using e)
  unfold rise riseG
  simp only [Nat.add_sub_of_le (pmY sx hl.le), Nat.add_sub_of_le (pmY sy hb.le),sum_sub_distrib]
  rw [hor (b q) (by omega) (fun i a z => (vh i a z).1),
      hor (t q) (by omega) (fun i a z => (vh i a z).2),
      ver (r q) (by omega) (fun j a z => (vv j a z).2),
      ver (l q) (by omega) (fun j a z => (vv j a z).1)]
end PEqualNP.Outside.L_lib_2394

namespace PEqualNP.Outside.L_lib_2394
open Finset

section Red
variable (nx ny h g : ℕ) (l r b t : Fin h → ℕ) (lab : Fin h → Fin g) (neg : Fin h → Bool)

abbrev Fc (nx ny : ℕ) := Fin nx × Fin ny
abbrev Ed (nx ny : ℕ) := (Fin nx × Fin (ny + 1)) ⊕ (Fin (nx + 1) × Fin ny)

def inB {h : ℕ} (l r b t : Fin h → ℕ) (q : Fin h) (i j : ℕ) : Prop := l q ≤ i ∧ i < r q ∧ b q ≤ j ∧ j < t q
instance {h : ℕ} (l r b t : Fin h → ℕ) (q : Fin h) (i j : ℕ) : Decidable (inB l r b t q i j) := by unfold inB; infer_instance

def inc (f : Fc nx ny) : Ed nx ny → ℤ
  | .inl e => (if e.1 = f.1 ∧ e.2.val = f.2.val then 1 else 0) - (if e.1 = f.1 ∧ e.2.val = f.2.val + 1 then 1 else 0)
  | .inr e => (if e.2 = f.2 ∧ e.1.val = f.1.val + 1 then 1 else 0) - (if e.2 = f.2 ∧ e.1.val = f.1.val then 1 else 0)

def sn (b : Bool) : ℤ := if b then -1 else 1

def wt (f : Fc nx ny) : Fc nx ny ⊕ Fin g → ℤ
  | .inl f' => if f' = f ∧ ∀ q, ¬ inB l r b t q f.1 f.2 then 1 else 0
  | .inr k => ∑ q, if lab q = k ∧ inB l r b t q f.1 f.2 then sn (neg q) else 0

def Mx (v : Fc nx ny ⊕ Fin g) : Ed nx ny ⊕ Fin g → ℤ
  | .inl e => ∑ f, wt nx ny h g l r b t lab neg f v * inc nx ny f e
  | .inr k => if v = .inr k then -1 else 0

theorem inc_col (e : Ed nx ny) : ∑ f, |inc nx ny f e| ≤ 2 := by
  have tri : ∀ a c : ℤ, |a - c| ≤ |a| + |c| := fun a c => abs_sub a c
  have ind : ∀ (P : Fc nx ny → Prop) [DecidablePred P], (∀ f f', P f → P f' → f = f') →
      ∑ f, |(if P f then (1 : ℤ) else 0)| ≤ 1 := by
    intro P _ hP
    have : ∑ f, |(if P f then (1 : ℤ) else 0)| = ((univ.filter P).card : ℤ) := by
      rw [card_filter]; push_cast; exact sum_congr rfl fun f _ => by split_ifs <;> simp
    rw [this]
    have : (univ.filter P).card ≤ 1 := card_le_one.2 fun f hf f' hf' => hP _ _ (mem_filter.1 hf).2 (mem_filter.1 hf').2
    exact_mod_cast this
  rcases e with e | e
  · refine le_trans (sum_le_sum fun f _ => tri _ _) ?_
    rw [sum_add_distrib]
    refine (add_le_add (ind _ ?_) (ind _ ?_)).trans (by norm_num)
    · rintro ⟨f1, f2⟩ ⟨f1', f2'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
      exact Prod.ext (h1.symm.trans h3) (Fin.ext (h2.symm.trans h4))
    · rintro ⟨f1, f2⟩ ⟨f1', f2'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
      exact Prod.ext (h1.symm.trans h3) (Fin.ext (by dsimp only at *; omega))
  · refine le_trans (sum_le_sum fun f _ => tri _ _) ?_
    rw [sum_add_distrib]
    refine (add_le_add (ind _ ?_) (ind _ ?_)).trans (by norm_num)
    · rintro ⟨f1, f2⟩ ⟨f1', f2'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
      exact Prod.ext (Fin.ext (by dsimp only at *; omega)) (h1.symm.trans h3)
    · rintro ⟨f1, f2⟩ ⟨f1', f2'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
      exact Prod.ext (Fin.ext (h2.symm.trans h4)) (h1.symm.trans h3)

variable {nx ny h g l r b t lab neg} in
theorem inB_unique (hg : Geo nx ny h l r b t) {q q' : Fin h} {i j : ℕ} (h1 : inB l r b t q i j) (h2 : inB l r b t q' i j) : q = q' := by
  by_contra hne
  unfold inB at h1 h2
  rcases hg.dis q q' hne with h | h | h | h <;> omega

theorem wt_col (hg : Geo nx ny h l r b t) (f : Fc nx ny) : ∑ v, |wt nx ny h g l r b t lab neg f v| ≤ 1 := by
  rw [Fintype.sum_sum_type]
  by_cases hs : ∀ q, ¬ inB l r b t q f.1 f.2
  · have h1 : ∑ f', |wt nx ny h g l r b t lab neg f (.inl f')| = 1 := by
      rw [sum_eq_single f]
      · simp [wt, hs]
      · intro f' _ hne; simp [wt, hne]
      · simp
    have h2 : ∑ k, |wt nx ny h g l r b t lab neg f (.inr k)| = 0 :=
      sum_eq_zero fun k _ => by simp [wt, hs]
    rw [h1, h2]; norm_num
  · have h1 : ∑ f', |wt nx ny h g l r b t lab neg f (.inl f')| = 0 :=
      sum_eq_zero fun f' _ => by simp only [wt]; rw [if_neg (fun h => hs h.2)]; simp
    push Not at hs
    obtain ⟨q, hq⟩ := hs
    have hk : ∀ k, wt nx ny h g l r b t lab neg f (.inr k) = if lab q = k then sn (neg q) else 0 := by
      intro k
      simp only [wt]
      rw [sum_eq_single q]
      · simp [hq]
      · intro q' _ hne; rw [if_neg (fun h => hne (inB_unique hg h.2 hq))]
      · simp
    rw [h1, zero_add, sum_eq_single (lab q)]
    · rw [hk]; simp [sn]; split_ifs <;> simp
    · intro k _ hne; rw [hk, if_neg (fun h => hne h.symm)]; simp
    · simp

theorem Mx_col (hg : Geo nx ny h l r b t) (e : Ed nx ny ⊕ Fin g) : ∑ v, |Mx nx ny h g l r b t lab neg v e| ≤ 2 := by
  rcases e with e | k
  · calc ∑ v, |Mx nx ny h g l r b t lab neg v (.inl e)| ≤ ∑ v, ∑ f, |wt nx ny h g l r b t lab neg f v| * |inc nx ny f e| := by
          refine sum_le_sum fun v _ => ?_
          simp only [Mx]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => by rw [abs_mul])
      _ = ∑ f, (∑ v, |wt nx ny h g l r b t lab neg f v|) * |inc nx ny f e| := by
          rw [sum_comm]; exact sum_congr rfl fun f _ => by rw [sum_mul]
      _ ≤ ∑ f, 1 * |inc nx ny f e| := sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (wt_col nx ny h g l r b t lab neg hg f) (abs_nonneg _)
      _ ≤ 2 := by simpa using inc_col nx ny e
  · have : ∑ v, |Mx nx ny h g l r b t lab neg v (.inr k)| = 1 := by
      rw [sum_eq_single (.inr k)]
      · simp [Mx]
      · intro v _ hne; simp [Mx, hne]
      · simp
    rw [this]; norm_num

theorem Mx_colT (k : Fin g) : ∑ v, |Mx nx ny h g l r b t lab neg v (.inr k)| ≤ 1 := by
  refine le_of_eq ?_
  rw [sum_eq_single (.inr k)]
  · simp [Mx]
  · intro v _ hne; simp [Mx, hne]
  · simp

def cir (R : Ed nx ny → ℤ) (f : Fc nx ny) : ℤ := ∑ e, inc nx ny f e * R e
def tot (R : Ed nx ny → ℤ) (k : Fin g) : ℤ :=
  ∑ q, if lab q = k then sn (neg q) * ∑ f : Fc nx ny, (if inB l r b t q f.1 f.2 then cir nx ny R f else 0) else 0

theorem mv_edge (R : Ed nx ny → ℤ) (u : Fin g → ℤ) (v : Fc nx ny ⊕ Fin g) :
    mv (Mx nx ny h g l r b t lab neg) (Sum.elim R u) v =
      (∑ f, wt nx ny h g l r b t lab neg f v * cir nx ny R f) + ∑ k, (if v = .inr k then -1 else 0) * u k := by
  unfold mv
  rw [Fintype.sum_sum_type]
  congr 1
  simp only [Mx, Sum.elim_inl]
  rw [sum_congr rfl fun e _ => by rw [sum_mul], sum_comm]
  refine sum_congr rfl fun f _ => ?_
  unfold cir; rw [mul_sum]; exact sum_congr rfl fun e _ => by ring

theorem mv_solid (R : Ed nx ny → ℤ) (u : Fin g → ℤ) (f : Fc nx ny) :
    mv (Mx nx ny h g l r b t lab neg) (Sum.elim R u) (.inl f) =
      if ∀ q, ¬ inB l r b t q f.1 f.2 then cir nx ny R f else 0 := by
  have h2 : ∑ k', (if (Sum.inl f : Fc nx ny ⊕ Fin g) = .inr k' then (-1 : ℤ) else 0) * u k' = 0 :=
    sum_eq_zero fun k' _ => by rw [if_neg (by simp)]; ring
  rw [mv_edge, h2, add_zero, sum_eq_single f]
  · simp only [wt, true_and]; split_ifs <;> simp
  · intro f' _ hne; simp only [wt]; rw [if_neg (fun h => hne h.1.symm)]; ring
  · simp

theorem mv_group (R : Ed nx ny → ℤ) (u : Fin g → ℤ) (k : Fin g) :
    mv (Mx nx ny h g l r b t lab neg) (Sum.elim R u) (.inr k) = tot nx ny h g l r b t lab neg R k - u k := by
  rw [mv_edge]
  have h2 : ∑ k', (if (Sum.inr k : Fc nx ny ⊕ Fin g) = .inr k' then (-1 : ℤ) else 0) * u k' = - u k := by
    rw [sum_eq_single k]
    · simp
    · intro k' _ hne; rw [if_neg (fun h => hne (Sum.inr.inj h).symm)]; ring
    · simp
  rw [h2, sub_eq_add_neg]
  congr 1
  unfold tot
  simp only [wt]
  rw [sum_congr rfl fun f _ => by rw [sum_mul], sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : lab q = k
  · rw [if_pos hq, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    by_cases hb : inB l r b t q f.1 f.2 <;> simp [hq, hb]
  · rw [if_neg hq]; exact sum_eq_zero fun f _ => by simp [hq]

theorem cir_lin (R S : Ed nx ny → ℤ) (c : ℤ) (f : Fc nx ny) :
    cir nx ny (fun e => R e + c * S e) f = cir nx ny R f + c * cir nx ny S f := by
  unfold cir; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring

theorem tot_lin (R S : Ed nx ny → ℤ) (c : ℤ) (k : Fin g) :
    tot nx ny h g l r b t lab neg (fun e => R e + c * S e) k = tot nx ny h g l r b t lab neg R k + c * tot nx ny h g l r b t lab neg S k := by
  unfold tot
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : lab q = k
  · simp only [hq, if_true]
    have : ∑ f : Fc nx ny, (if inB l r b t q f.1 f.2 then cir nx ny (fun e => R e + c * S e) f else 0) =
        ∑ f : Fc nx ny, (if inB l r b t q f.1 f.2 then cir nx ny R f else 0) + c * ∑ f : Fc nx ny, (if inB l r b t q f.1 f.2 then cir nx ny S f else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun f _ => ?_
      split_ifs
      · exact cir_lin nx ny R S c f
      · ring
    rw [this]; ring
  · simp [hq]

theorem bmod_abs (x : ℤ) (p : ℕ) (hp : 0 < p) : |Int.bmod x (6 * p)| ≤ 3 * p ∧ |Int.bmod x (6 * p)| ≤ |x| := by
  have h1 := Int.bmod_lt (x := x) (m := 6 * p) (by omega)
  have h2 := Int.le_bmod (x := x) (m := 6 * p) (by omega)
  have h3 := Int.bmod_add_bdiv x (6 * p)
  push_cast at h1 h2 h3
  have a1 : |Int.bmod x (6 * p)| ≤ 3 * p := by rw [abs_le]; constructor <;> omega
  refine ⟨a1, ?_⟩
  by_cases h0 : Int.bdiv x (6 * p) = 0
  · rw [h0] at h3; rw [show Int.bmod x (6 * p) = x by simpa using h3]
  · have hb : 1 ≤ |Int.bdiv x (6 * p)| := Int.one_le_abs h0
    have : 6 * (p : ℤ) ≤ |6 * (p : ℤ) * Int.bdiv x (6 * p)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 6 * p)]; nlinarith
    have tri : |6 * (p : ℤ) * Int.bdiv x (6 * p)| ≤ |x| + |Int.bmod x (6 * p)| := by
      have : 6 * (p : ℤ) * Int.bdiv x (6 * p) = x - Int.bmod x (6 * p) := by linarith
      rw [this]; exact abs_sub _ _
    linarith

theorem shrink (hg : Geo nx ny h l r b t) (p B K : ℕ) (hp : 0 < p)
    (hK : 3 * p + 12 * (B + p * (nx * (ny + 1) + ny * (nx + 1))) ≤ K)
    (R : Ed nx ny → ℤ) (hsol : ∀ f : Fc nx ny, (∀ q, ¬ inB l r b t q f.1 f.2) → cir nx ny R f = 0)
    (rr : Fin g → ℤ) (hB : ∑ k, |rr k| ≤ B) (u : Fin g → ℤ)
    (hu : ∀ k, tot nx ny h g l r b t lab neg R k = 6 * rr k + 6 * p * u k) :
    ∃ R' : Ed nx ny → ℤ, (∀ e, |R' e| ≤ K ∧ |R' e| ≤ |R e| ∧ ∃ m, R' e = R e + 6 * p * m) ∧
      (∀ f : Fc nx ny, (∀ q, ¬ inB l r b t q f.1 f.2) → cir nx ny R' f = 0) ∧
      ∃ u' : Fin g → ℤ, (∀ k, (0 ≤ u' k ∧ u' k ≤ u k) ∨ (u k ≤ u' k ∧ u' k ≤ 0)) ∧
        (∀ k, tot nx ny h g l r b t lab neg R' k = 6 * rr k + 6 * p * u' k) ∧
        ∑ k, 6 * (p : ℤ) * |u' k| ≤ 6 * (B + p * (nx * (ny + 1) + ny * (nx + 1)) : ℕ) := by
  let R0 : Ed nx ny → ℤ := fun e => Int.bmod (R e) (6 * p)
  let y : Ed nx ny → ℤ := fun e => Int.bdiv (R e) (6 * p)
  have hR : ∀ e, R e = R0 e + 6 * p * y e := fun e => by
    have := Int.bmod_add_bdiv (R e) (6 * p); push_cast at this; exact this.symm
  have hR' : R = fun e => R0 e + (6 * (p : ℤ)) * y e := funext hR
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  let M := Mx nx ny h g l r b t lab neg
  obtain ⟨z, hz1, hz2, hz3, hz4⟩ := two_ended M (Mx_col nx ny h g l r b t lab neg hg) (univ.map ⟨Sum.inr, Sum.inr_injective⟩)
    (fun e he => by
      obtain ⟨k, _, rfl⟩ := mem_map.1 he
      exact Mx_colT nx ny h g l r b t lab neg k) (Sum.elim y u)
  let y' : Ed nx ny → ℤ := fun e => z (.inl e)
  let u' : Fin g → ℤ := fun k => z (.inr k)
  have hz : z = Sum.elim y' u' := by funext e; rcases e with e | e <;> rfl
  let S : ℤ := ∑ v, |mv M (Sum.elim y u) v|
  have hSnn : 0 ≤ S := sum_nonneg fun v _ => abs_nonneg _
  have hrow : ∀ v, 6 * (p : ℤ) * mv M (Sum.elim y u) v =
      (Sum.elim (fun _ => 0) (fun k => 6 * rr k) v) - mv M (Sum.elim R0 (fun _ => 0)) v := by
    rintro (f | k)
    · simp only [M, mv_solid, Sum.elim_inl]
      split_ifs with hs
      · have := hsol f hs; rw [hR', cir_lin] at this; linarith
      · ring
    · simp only [M, mv_group, Sum.elim_inr]
      have := hu k; rw [hR', tot_lin] at this; linarith
  have hdem : 6 * (p : ℤ) * S ≤ 6 * (B + p * (nx * (ny + 1) + ny * (nx + 1)) : ℕ) := by
    have e1 : 6 * (p : ℤ) * S = ∑ v, |6 * (p : ℤ) * mv M (Sum.elim y u) v| := by
      dsimp only [S]; rw [mul_sum]; exact sum_congr rfl fun v _ => by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 6 * p)]
    have e2 : ∑ v : Fc nx ny ⊕ Fin g, |(Sum.elim (fun _ => 0) (fun k => 6 * rr k) v : ℤ)| ≤ 6 * B := by
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, abs_zero, sum_const_zero, zero_add, abs_mul]
      rw [← mul_sum]; norm_num; exact hB
    have e3 : ∑ v, |mv M (Sum.elim R0 (fun _ => 0)) v| ≤ 2 * ((nx * (ny + 1) + ny * (nx + 1) : ℕ) * (3 * p)) := by
      calc ∑ v, |mv M (Sum.elim R0 (fun _ => 0)) v| ≤ ∑ v, ∑ e, |M v e| * |(Sum.elim R0 (fun _ => 0) e : ℤ)| := by
            refine sum_le_sum fun v _ => ?_
            unfold mv
            exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => by rw [abs_mul])
        _ = ∑ e, (∑ v, |M v e|) * |(Sum.elim R0 (fun _ => 0) e : ℤ)| := by
            rw [sum_comm]; exact sum_congr rfl fun e _ => by rw [sum_mul]
        _ ≤ ∑ e, 2 * |(Sum.elim R0 (fun _ => 0) e : ℤ)| := sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_right (Mx_col nx ny h g l r b t lab neg hg e) (abs_nonneg _)
        _ = 2 * ∑ e, |R0 e| := by rw [← mul_sum, Fintype.sum_sum_type]; simp
        _ ≤ 2 * ∑ e : Ed nx ny, (3 * (p : ℤ)) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => (bmod_abs _ p hp).1) (by norm_num)
        _ = 2 * ((nx * (ny + 1) + ny * (nx + 1) : ℕ) * (3 * p)) := by
            rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
            simp only [Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    rw [e1]
    calc ∑ v, |6 * (p : ℤ) * mv M (Sum.elim y u) v| ≤ ∑ v, (|(Sum.elim (fun _ => 0) (fun k => 6 * rr k) v : ℤ)| + |mv M (Sum.elim R0 (fun _ => 0)) v|) :=
          sum_le_sum fun v _ => by rw [hrow]; exact abs_sub _ _
      _ ≤ 6 * B + 2 * ((nx * (ny + 1) + ny * (nx + 1) : ℕ) * (3 * p)) := by rw [sum_add_distrib]; exact add_le_add e2 e3
      _ = _ := by push_cast; ring
  let R' : Ed nx ny → ℤ := fun e => R0 e + (6 * (p : ℤ)) * y' e
  refine ⟨R', fun e => ⟨?_, ?_, y' e - y e, ?_⟩, fun f hs => ?_, u', fun k => hz1 (.inr k), fun k => ?_, ?_⟩
  · have b1 := (bmod_abs (R e) p hp).1
    have b2 : |y' e| ≤ 2 * S := hz3 (.inl e)
    have b3 : |R' e| ≤ |R0 e| + 6 * p * |y' e| := by
      dsimp only [R']
      refine (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 6 * p)])
    have b4 : 6 * (p : ℤ) * |y' e| ≤ 2 * (6 * p * S) := by nlinarith
    have hK' : (3 * p + 12 * (B + p * (nx * (ny + 1) + ny * (nx + 1)) : ℕ) : ℤ) ≤ K := by exact_mod_cast hK
    change |R0 e| ≤ _ at b1
    linarith
  · have b1 := (bmod_abs (R e) p hp).2
    change |R0 e| ≤ _ at b1
    have hc : (0 ≤ y' e ∧ y' e ≤ y e) ∨ (y e ≤ y' e ∧ y' e ≤ 0) := hz1 (.inl e)
    have hb : (R0 e ≤ R' e ∧ R' e ≤ R e) ∨ (R e ≤ R' e ∧ R' e ≤ R0 e) := by
      have := hR e
      dsimp only [R']
      rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · left; constructor <;> nlinarith
      · right; constructor <;> nlinarith
    rw [abs_le] at b1 ⊢
    have := neg_abs_le (R e); have := le_abs_self (R e)
    rcases hb with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> constructor <;> linarith [b1.1, b1.2]
  · rw [hR e]; dsimp only [R']; ring
  · have hv := hz2 (.inl f)
    rw [hz] at hv
    simp only [M, mv_solid, if_pos hs] at hv
    have h0 := hsol f hs
    rw [hR', cir_lin] at h0
    dsimp only [R']
    rw [cir_lin, hv]; exact h0
  · have hv := hz2 (.inr k)
    rw [hz] at hv
    simp only [M, mv_group] at hv
    have h0 := hu k
    rw [hR', tot_lin] at h0
    dsimp only [R']
    rw [tot_lin]
    have : tot nx ny h g l r b t lab neg y' k = tot nx ny h g l r b t lab neg y k - u k + u' k := by linarith
    rw [this]; linarith
  · have h4 : ∑ k, |u' k| ≤ S := by
      have : ∑ e ∈ univ.map ⟨Sum.inr, Sum.inr_injective⟩, |z e| = ∑ k, |u' k| := by rw [sum_map]; rfl
      rw [← this]; exact hz4
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans hdem

end Red
end PEqualNP.Outside.L_lib_2394

namespace PEqualNP.Outside.L_lib_2394
open Finset

section Fin
variable {nx ny h g : ℕ} {l r b t : Fin h → ℕ}

def vec (nx ny : ℕ) (HR VR : ℕ → ℕ → ℤ) : Ed nx ny → ℤ
  | .inl e => HR e.1 e.2
  | .inr e => VR e.1 e.2
def unH (nx ny : ℕ) (R : Ed nx ny → ℤ) (i j : ℕ) : ℤ :=
  if h : i < nx ∧ j < ny + 1 then R (.inl (⟨i, h.1⟩, ⟨j, h.2⟩)) else 0
def unV (nx ny : ℕ) (R : Ed nx ny → ℤ) (i j : ℕ) : ℤ :=
  if h : i < nx + 1 ∧ j < ny then R (.inr (⟨i, h.1⟩, ⟨j, h.2⟩)) else 0

theorem vec_un (R : Ed nx ny → ℤ) : vec nx ny (unH nx ny R) (unV nx ny R) = R := by
  funext e
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · simp [vec, unH, i.isLt, j.isLt]
  · simp [vec, unV, i.isLt, j.isLt]

theorem cir_vec (HR VR : ℕ → ℕ → ℤ) (f : Fc nx ny) :
    cir nx ny (vec nx ny HR VR) f = HR f.1 f.2 + VR (f.1 + 1) f.2 - HR f.1 (f.2 + 1) - VR f.1 f.2 := by
  obtain ⟨i, j⟩ := f
  unfold cir
  rw [Fintype.sum_sum_type]
  have h1 : ∑ e : Fin nx × Fin (ny + 1), inc nx ny (i, j) (.inl e) * vec nx ny HR VR (.inl e) = HR i j - HR i (j + 1) := by
    simp only [inc, vec, sub_mul, ite_mul, one_mul, zero_mul]
    rw [sum_sub_distrib]
    congr 1
    · rw [sum_eq_single (i, ⟨j, by omega⟩)]
      · simp
      · rintro ⟨i', j'⟩ _ hne; rw [if_neg]; rintro ⟨e1, e2⟩; exact hne (Prod.ext e1 (Fin.ext e2))
      · simp
    · rw [sum_eq_single (i, ⟨j + 1, by omega⟩)]
      · simp
      · rintro ⟨i', j'⟩ _ hne; rw [if_neg]; rintro ⟨e1, e2⟩; exact hne (Prod.ext e1 (Fin.ext e2))
      · simp
  have h2 : ∑ e : Fin (nx + 1) × Fin ny, inc nx ny (i, j) (.inr e) * vec nx ny HR VR (.inr e) = VR (i + 1) j - VR i j := by
    simp only [inc, vec, sub_mul, ite_mul, one_mul, zero_mul]
    rw [sum_sub_distrib]
    congr 1
    · rw [sum_eq_single (⟨i + 1, by omega⟩, j)]
      · simp
      · rintro ⟨i', j'⟩ _ hne; rw [if_neg]; rintro ⟨e1, e2⟩; exact hne (Prod.ext (Fin.ext e2) e1)
      · simp
    · rw [sum_eq_single (⟨i, by omega⟩, j)]
      · simp
      · rintro ⟨i', j'⟩ _ hne; rw [if_neg]; rintro ⟨e1, e2⟩; exact hne (Prod.ext (Fin.ext e2) e1)
      · simp
  rw [h1, h2]; ring

theorem tele (F : ℕ → ℤ) (a c : ℕ) (hac : a ≤ c) : ∑ i ∈ Ico a c, (F i - F (i + 1)) = F a - F c := by
  induction c, hac using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; ring

theorem rectF (HR VR : ℕ → ℕ → ℤ) (x0 x1 y0 y1 : ℕ) (hx : x0 ≤ x1) (hy : y0 ≤ y1) :
    ∑ i ∈ Ico x0 x1, ∑ j ∈ Ico y0 y1, (HR i j + VR (i + 1) j - HR i (j + 1) - VR i j) =
      (∑ i ∈ Ico x0 x1, (HR i y0 - HR i y1)) + ∑ j ∈ Ico y0 y1, (VR x1 j - VR x0 j) := by
  have hA : ∑ i ∈ Ico x0 x1, ∑ j ∈ Ico y0 y1, (HR i j - HR i (j + 1)) = ∑ i ∈ Ico x0 x1, (HR i y0 - HR i y1) :=
    sum_congr rfl fun i _ => tele (fun j => HR i j) y0 y1 hy
  have hB : ∑ i ∈ Ico x0 x1, ∑ j ∈ Ico y0 y1, (VR i j - VR (i + 1) j) = ∑ j ∈ Ico y0 y1, (VR x0 j - VR x1 j) := by
    rw [sum_comm]; exact sum_congr rfl fun j _ => tele (fun i => VR i j) x0 x1 hx
  have hC : ∑ j ∈ Ico y0 y1, (VR x1 j - VR x0 j) = - ∑ j ∈ Ico y0 y1, (VR x0 j - VR x1 j) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [hC, ← hA, ← hB, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem hole_sum (hg : Geo nx ny h l r b t) (HR VR : ℕ → ℕ → ℤ) (q : Fin h) :
    ∑ f : Fc nx ny, (if inB l r b t q f.1 f.2 then cir nx ny (vec nx ny HR VR) f else 0) = riseG l r b t HR VR q := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg.ins q
  unfold riseG
  rw [← rectF HR VR _ _ _ _ g2.le g5.le, Fintype.sum_prod_type]
  let G : ℕ → ℕ → ℤ := fun i j => HR i j + VR (i + 1) j - HR i (j + 1) - VR i j
  have e1 : ∀ (i : Fin nx) (j : Fin ny), (if inB l r b t q i j then cir nx ny (vec nx ny HR VR) (i, j) else 0) =
      if l q ≤ i.val ∧ i.val < r q then (if b q ≤ j.val ∧ j.val < t q then G i j else 0) else 0 := by
    intro i j
    rw [cir_vec]
    unfold inB
    by_cases c1 : l q ≤ i.val ∧ i.val < r q <;> by_cases c2 : b q ≤ j.val ∧ j.val < t q
    · rw [if_pos ⟨c1.1, c1.2, c2⟩, if_pos c1, if_pos c2]
    · rw [if_neg (fun x => c2 x.2.2), if_pos c1, if_neg c2]
    · rw [if_neg (fun x => c1 ⟨x.1, x.2.1⟩), if_neg c1]
    · rw [if_neg (fun x => c2 x.2.2), if_neg c1]
  have conv : ∀ (n x0 x1 : ℕ) (F : ℕ → ℤ), x1 ≤ n → ∑ i : Fin n, (if x0 ≤ i.val ∧ i.val < x1 then F i else 0) = ∑ i ∈ Ico x0 x1, F i := by
    intro n x0 x1 F hn
    rw [Fin.sum_univ_eq_sum_range (fun i => if x0 ≤ i ∧ i < x1 then F i else 0) n, ← sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  have e2 : ∀ i : Fin nx, ∑ j : Fin ny, (if inB l r b t q i j then cir nx ny (vec nx ny HR VR) (i, j) else 0) =
      if l q ≤ i.val ∧ i.val < r q then ∑ j ∈ Ico (b q) (t q), G i j else 0 := by
    intro i
    rw [sum_congr rfl fun j _ => e1 i j]
    split_ifs with c
    · exact conv ny _ _ (fun j => G i j) g6.le
    · simp
  rw [sum_congr rfl fun i _ => e2 i]
  exact conv nx _ _ (fun i => ∑ j ∈ Ico (b q) (t q), G i j) g3.le

theorem solid_iff (i j : ℕ) : solid l r b t i j ↔ ∀ q, ¬ inB l r b t q i j := Iff.rfl

def totG {h g : ℕ} (l r b t : Fin h → ℕ) (lab : Fin h → Fin g) (neg : Fin h → Bool) (HR VR : ℕ → ℕ → ℤ) (k : Fin g) : ℤ :=
  ∑ q, if lab q = k then sn (neg q) * riseG l r b t HR VR q else 0

theorem tot_vec (hg : Geo nx ny h l r b t) (lab : Fin h → Fin g) (neg : Fin h → Bool) (HR VR : ℕ → ℕ → ℤ) (k : Fin g) :
    tot nx ny h g l r b t lab neg (vec nx ny HR VR) k = totG l r b t lab neg HR VR k := by
  unfold tot totG
  exact sum_congr rfl fun q _ => by rw [hole_sum hg]

theorem rise_mod (hg : Geo nx ny h l r b t) (p : ℕ) (HR VR HR' VR' : ℕ → ℕ → ℤ)
    (hH : ∀ i < nx, ∀ j ≤ ny, ∃ m, HR' i j = HR i j + 6 * p * m) (hV : ∀ i ≤ nx, ∀ j < ny, ∃ m, VR' i j = VR i j + 6 * p * m) (q : Fin h) :
    ∃ m, riseG l r b t HR' VR' q = riseG l r b t HR VR q + 6 * p * m := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg.ins q
  have d1 : (6 * (p : ℤ)) ∣ (∑ i ∈ Ico (l q) (r q), ((HR' i (b q) - HR' i (t q)) - (HR i (b q) - HR i (t q)))) := by
    refine dvd_sum fun i hi => ?_
    rw [mem_Ico] at hi
    obtain ⟨m1, e1⟩ := hH i (by omega) (b q) (by omega)
    obtain ⟨m2, e2⟩ := hH i (by omega) (t q) (by omega)
    exact ⟨m1 - m2, by rw [e1, e2]; ring⟩
  have d2 : (6 * (p : ℤ)) ∣ (∑ j ∈ Ico (b q) (t q), ((VR' (r q) j - VR' (l q) j) - (VR (r q) j - VR (l q) j))) := by
    refine dvd_sum fun j hj => ?_
    rw [mem_Ico] at hj
    obtain ⟨m1, e1⟩ := hV (r q) (by omega) j (by omega)
    obtain ⟨m2, e2⟩ := hV (l q) (by omega) j (by omega)
    exact ⟨m1 - m2, by rw [e1, e2]; ring⟩
  obtain ⟨m1, e1⟩ := d1
  obtain ⟨m2, e2⟩ := d2
  rw [sum_sub_distrib] at e1 e2
  refine ⟨m1 + m2, ?_⟩
  unfold riseG
  linarith

def Dat (nx ny : ℕ) {h g : ℕ} (l r b t : Fin h → ℕ) (c : ℕ → ℕ → Fin 3) (p : ℕ) (lab : Fin h → Fin g) (neg : Fin h → Bool)
    (res : Fin h → ℤ) (lo hi : Fin g → ℤ) (sx sy : ℕ → ℕ) (HR VR : ℕ → ℕ → ℤ) : Prop :=
  Good nx ny l r b t c sx sy HR VR ∧ (∀ q, riseG l r b t HR VR q % (6 * (p : ℤ)) = (6 * res q) % (6 * (p : ℤ))) ∧
  ∀ k, 6 * lo k ≤ totG l r b t lab neg HR VR k ∧ totG l r b t lab neg HR VR k ≤ 6 * hi k

def clp (K s : ℕ) : ℕ := min s (K + (s - K) % 2)

theorem clp_spec (K s : ℕ) : clp K s ≤ s ∧ clp K s % 2 = s % 2 ∧ (K ≤ clp K s ∨ clp K s = s) := by
  unfold clp; omega

theorem pos_le_of (sx : ℕ → ℕ) (i j : ℕ) (hij : i ≤ j) : pos sx j = pos sx i + ∑ k ∈ Ico i j, sx k := by
  unfold pos; rw [range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (Nat.zero_le _) hij]

theorem wide_clip (K n : ℕ) (hK : 3 ≤ K) (sx : ℕ → ℕ) (hs : ∀ i < n, 0 < sx i) (i j : ℕ) (hij : i < j) (hj : j < n)
    (hw : pos sx i + 2 ≤ pos sx j) : pos (fun i => clp K (sx i)) i + 2 ≤ pos (fun i => clp K (sx i)) j := by
  rw [pos_le_of _ i j hij.le] at hw ⊢
  by_cases h1 : j = i + 1
  · subst h1
    simp at hw ⊢
    have := clp_spec K (sx i); omega
  · have hpos : ∀ k ∈ Ico i j, 1 ≤ clp K (sx k) := fun k hk => by
      rw [mem_Ico] at hk
      have a := hs k (by omega); have b := clp_spec K (sx k); omega
    have : (Ico i j).card • 1 ≤ ∑ k ∈ Ico i j, clp K (sx k) := card_nsmul_le_sum _ _ _ hpos
    rw [Nat.card_Ico, smul_eq_mul, mul_one] at this
    omega

theorem shrinkD (hg : Geo nx ny h l r b t) (c : ℕ → ℕ → Fin 3) (p B K : ℕ) (hp : 0 < p)
    (hK : 3 * p + 12 * (B + p * (nx * (ny + 1) + ny * (nx + 1))) ≤ K) (lab : Fin h → Fin g) (neg : Fin h → Bool)
    (res : Fin h → ℤ) (lo hi rr : Fin g → ℤ) (hr : ∀ k, lo k ≤ rr k ∧ rr k ≤ hi k)
    (hres : ∀ k, rr k % (p : ℤ) = (∑ q : Fin h, if lab q = k then (if neg q then -(res q) else res q) else 0) % (p : ℤ))
    (hB : ∑ k, |rr k| ≤ B) (sx sy : ℕ → ℕ) (HR VR : ℕ → ℕ → ℤ)
    (hD : Dat nx ny l r b t c p lab neg res lo hi sx sy HR VR) :
    ∃ HR' VR', Dat nx ny l r b t c p lab neg res lo hi (fun i => clp K (sx i)) (fun i => clp K (sy i)) HR' VR' ∧
      ∑ k, |totG l r b t lab neg HR' VR' k - 6 * rr k| ≤ 6 * (B + p * (nx * (ny + 1) + ny * (nx + 1)) : ℕ) := by
  obtain ⟨hG, hq, hk⟩ := hD
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hdiv : ∀ k, ∃ u, totG l r b t lab neg HR VR k = 6 * rr k + 6 * p * u := by
    intro k
    have e1 : (p : ℤ) ∣ (∑ q : Fin h, if lab q = k then (if neg q then -(res q) else res q) else 0) - rr k :=
      Int.ModEq.dvd (hres k)
    have e2 : (6 * (p : ℤ)) ∣ totG l r b t lab neg HR VR k - 6 * ∑ q : Fin h, (if lab q = k then (if neg q then -(res q) else res q) else 0) := by
      unfold totG
      rw [mul_sum, ← sum_sub_distrib]
      refine dvd_sum fun q _ => ?_
      have hd : (6 * (p : ℤ)) ∣ riseG l r b t HR VR q - 6 * res q := Int.ModEq.dvd (hq q).symm
      by_cases h1 : lab q = k
      · simp only [h1, if_true]
        cases hn : neg q
        · simpa [sn] using hd
        · have := (dvd_neg).2 hd
          simp [sn]; convert this using 1; ring
      · simp [h1]
    obtain ⟨m1, f1⟩ := e1
    obtain ⟨m2, f2⟩ := e2
    exact ⟨m1 + m2, by linear_combination f2 + 6 * f1⟩
  choose u hu using hdiv
  obtain ⟨R', s1, s2, u', s3, s4, s5⟩ := shrink nx ny h g l r b t lab neg hg p B K hp hK (vec nx ny HR VR)
    (fun f hf => by rw [cir_vec]; exact hG.circ _ f.1.isLt _ f.2.isLt hf) rr hB u (fun k => by rw [tot_vec hg]; exact hu k)
  have hRv := vec_un R'
  let HR' := unH nx ny R'
  let VR' := unV nx ny R'
  have hH : ∀ i < nx, ∀ j ≤ ny, |HR' i j| ≤ K ∧ |HR' i j| ≤ |HR i j| ∧ ∃ m, HR' i j = HR i j + 6 * p * m := by
    intro i hi j hj
    have := s1 (.inl (⟨i, hi⟩, ⟨j, by omega⟩))
    rw [← hRv] at this; exact this
  have hV : ∀ i ≤ nx, ∀ j < ny, |VR' i j| ≤ K ∧ |VR' i j| ≤ |VR i j| ∧ ∃ m, VR' i j = VR i j + 6 * p * m := by
    intro i hi j hj
    have := s1 (.inr (⟨i, by omega⟩, ⟨j, hj⟩))
    rw [← hRv] at this; exact this
  have htot : ∀ k, totG l r b t lab neg HR' VR' k = 6 * rr k + 6 * p * u' k := fun k => by
    rw [← tot_vec hg, ← s4 k, hRv]
  have edge : ∀ (s : ℕ) (x x' m d : ℤ), |x| ≤ s → (x - s) % 2 = 0 → (x - d) % 3 = 0 → |x'| ≤ K → |x'| ≤ |x| →
      x' = x + 6 * p * m → |x'| ≤ (clp K s : ℕ) ∧ (x' - (clp K s : ℕ)) % 2 = 0 ∧ (x' - d) % 3 = 0 := by
    intro s x x' m d a1 a2 a3 a4 a5 a6
    obtain ⟨c1, c2, c3⟩ := clp_spec K s
    refine ⟨?_, ?_, ?_⟩
    · rcases c3 with c | c
      · have : (K : ℤ) ≤ (clp K s : ℕ) := by exact_mod_cast c
        linarith
      · rw [c]; linarith
    · have : x' = x + 2 * (3 * (p * m)) := by rw [a6]; ring
      omega
    · have : x' = x + 3 * (2 * (p * m)) := by rw [a6]; ring
      omega
  refine ⟨HR', VR', ⟨⟨fun i hi j hj hv => ?_, fun i hi j hj hv => ?_, fun i hi j hj hs => ?_⟩, fun q => ?_, fun k => ?_⟩, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hG.hb i hi j hj hv
    obtain ⟨b1, b2, m, b3⟩ := hH i hi j hj
    exact edge _ _ _ m _ a1 a2 a3 b1 b2 b3
  · obtain ⟨a1, a2, a3⟩ := hG.vb i hi j hj hv
    obtain ⟨b1, b2, m, b3⟩ := hV i hi j hj
    exact edge _ _ _ m _ a1 a2 a3 b1 b2 b3
  · have := s2 (⟨i, hi⟩, ⟨j, hj⟩) hs
    rw [← hRv, cir_vec] at this; exact this
  · obtain ⟨m, e⟩ := rise_mod hg p HR VR HR' VR' (fun i hi j hj => (hH i hi j hj).2.2) (fun i hi j hj => (hV i hi j hj).2.2) q
    rw [e, Int.add_mul_emod_self_left]; exact hq q
  · rw [htot]
    obtain ⟨k1, k2⟩ := hk k
    rw [hu k] at k1 k2
    obtain ⟨r1, r2⟩ := hr k
    have : 0 ≤ 6 * (p : ℤ) := by positivity
    rcases s3 k with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · have y1 := mul_le_mul_of_nonneg_left x1 this
      have y2 := mul_le_mul_of_nonneg_left x2 this
      rw [mul_zero] at y1
      constructor <;> linarith
    · have y1 := mul_le_mul_of_nonneg_left x1 this
      have y2 := mul_le_mul_of_nonneg_left x2 this
      rw [mul_zero] at y2
      constructor <;> linarith
  · refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) s5
    rw [htot, show 6 * rr k + 6 * (p : ℤ) * u' k - 6 * rr k = 6 * p * u' k by ring, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 6 * p)]

theorem stretchD (c : ℕ → ℕ → Fin 3) (p K : ℕ) (lab : Fin h → Fin g) (neg : Fin h → Bool)
    (res : Fin h → ℤ) (lo hi : Fin g → ℤ) (sx sy : ℕ → ℕ) (HR VR : ℕ → ℕ → ℤ)
    (hD : Dat nx ny l r b t c p lab neg res lo hi (fun i => clp K (sx i)) (fun i => clp K (sy i)) HR VR) :
    Dat nx ny l r b t c p lab neg res lo hi sx sy HR VR := by
  obtain ⟨hG, hq, hk⟩ := hD
  have edge : ∀ (s : ℕ) (x : ℤ), |x| ≤ (clp K s : ℕ) → (x - (clp K s : ℕ)) % 2 = 0 → |x| ≤ s ∧ (x - s) % 2 = 0 := by
    intro s x a1 a2
    obtain ⟨c1, c2, _⟩ := clp_spec K s
    constructor
    · have : ((clp K s : ℕ) : ℤ) ≤ s := by exact_mod_cast c1
      linarith
    · omega
  refine ⟨⟨fun i hi j hj hv => ?_, fun i hi j hj hv => ?_, hG.circ⟩, hq, hk⟩
  · obtain ⟨a1, a2, a3⟩ := hG.hb i hi j hj hv
    obtain ⟨x, y⟩ := edge _ _ a1 a2
    exact ⟨x, y, a3⟩
  · obtain ⟨a1, a2, a3⟩ := hG.vb i hi j hj hv
    obtain ⟨x, y⟩ := edge _ _ a1 a2
    exact ⟨x, y, a3⟩

end Fin
end PEqualNP.Outside.L_lib_2394

namespace PEqualNP.Outside.L_lib_2394

theorem st_eq (u v : Fin 3) : @ite ℤ ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1) = st u v := by
  unfold st; congr

theorem sel {h g : ℕ} (lab : Fin h → Fin g) (neg : Fin h → Bool) (F : Fin h → ℤ) (k : Fin g) :
    ∑ q : Fin h, @ite ℤ (lab q = k) (Classical.propDecidable _) (@ite ℤ (neg q = true) (Classical.propDecidable _) (-(F q)) (F q)) 0 =
    ∑ q : Fin h, if lab q = k then sn (neg q) * F q else 0 := by
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h1 : lab q = k
  · cases hn : neg q <;> simp [h1, sn]
  · simp [h1]

theorem sel' {h g : ℕ} (lab : Fin h → Fin g) (neg : Fin h → Bool) (F : Fin h → ℤ) (k : Fin g) :
    ∑ q : Fin h, @ite ℤ (lab q = k) (Classical.propDecidable _) (@ite ℤ (neg q = true) (Classical.propDecidable _) (-(F q)) (F q)) 0 =
    ∑ q : Fin h, if lab q = k then (if neg q then -(F q) else F q) else 0 := by
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h1 : lab q = k
  · cases hn : neg q <;> simp [h1]
  · simp [h1]

theorem main : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ nx ny h : Nat, 0 < nx → 0 < ny →
  ∀ left right bot top : Fin h → Nat,
  (∀ q, 0 < left q ∧ left q < right q ∧ right q < nx ∧
    0 < bot q ∧ bot q < top q ∧ top q < ny) →
  (∀ q r, q ≠ r → right q < left r ∨ right r < left q ∨ top q < bot r ∨ top r < bot q) →
  ∀ a b : Nat → Nat, (∀ i < nx, 0 < a i) → (∀ j < ny, 0 < b j) →
  let pos := fun (s : Nat → Nat) (j : Nat) => ∑ i ∈ Finset.range j, s i
  (∀ q, pos a (left q) + 2 ≤ pos a (right q) ∧ pos b (bot q) + 2 ≤ pos b (top q)) →
  let E := nx*(ny+1) + ny*(nx+1)
  ∀ p B K : Nat, 0 < p →
  let D := B + p*E
  3*p + 12*D ≤ K →
  let clip := fun (t : Nat) => min t (K + (t-K) % 2)
  ∀ g : Nat, ∀ label : Fin h → Fin g, ∀ neg : Fin h → Bool,
  ∀ residue : Fin h → Int,
  ∀ lo hi r : Fin g → Int, (∀ q, lo q ≤ r q ∧ r q ≤ hi q) →
  (∀ j, (r j) % (p : Int) =
    (∑ q : Fin h, if label q = j then (if neg q then -(residue q) else residue q) else 0) % (p : Int)) →
  (∑ q, (r q).natAbs) ≤ B →
  ∀ C : Fin (nx+1) → Fin (ny+1) → Fin 3,
    let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
    let fits := fun (s t : Nat → Nat) (close : Bool) =>
      let X := pos s
      let Y := pos t
      let mesh := fun (x y : Nat) => ∀ q : Fin h,
        ¬ (X (left q) < x ∧ x < X (right q) ∧ Y (bot q) < y ∧ y < Y (top q))
      ∃ f : Nat → Nat → Fin 3,
        (∀ x ≤ X nx, ∀ y ≤ Y ny, mesh x y →
          (x < X nx → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
          (y < Y ny → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
        (∀ i : Fin (nx+1), ∀ j : Fin (ny+1),
          mesh (X i.val) (Y j.val) → f (X i.val) (Y j.val) = C i j) ∧
        let rise := fun (q : Fin h) =>
          let x := X (left q)
          let y := Y (bot q)
          let dx := X (right q) - x
          let dy := Y (top q) - y
          (∑ i ∈ Finset.range dx, (step (f (x+i) y) (f (x+i+1) y) -
            step (f (x+i) (y+dy)) (f (x+i+1) (y+dy)))) +
          (∑ j ∈ Finset.range dy, (step (f (x+dx) (y+j)) (f (x+dx) (y+j+1)) -
            step (f x (y+j)) (f x (y+j+1))))
        let total := fun (k : Fin g) => ∑ q : Fin h,
          if label q = k then (if neg q then -(rise q) else rise q) else 0
        (∀ q, (rise q) % (6*(p : Int)) = (6*residue q) % (6*(p : Int))) ∧
        (∀ k, 6*lo k ≤ total k ∧ total k ≤ 6*hi k) ∧
          (close = true → (∑ k, (total k - 6*r k).natAbs) ≤ 6*D)
    fits a b false ↔ fits (fun i => clip (a i)) (fun j => clip (b j)) true) := by
  intro nx ny h hnx hny left right bot top hins hdis a b ha hb pos' hwide E p B K hp D hK clip g label neg residue
    lo hi r hr hres hB C step fits
  let c : ℕ → ℕ → Fin 3 := fun i j => if hh : i < nx + 1 ∧ j < ny + 1 then C ⟨i, hh.1⟩ ⟨j, hh.2⟩ else 0
  have hg : Geo nx ny h left right bot top := ⟨hins, hdis⟩
  have hs : Gaps nx ny h left right bot top a b := ⟨ha, hb, hwide⟩
  have hK3 : 3 ≤ K := by omega
  have hs' : Gaps nx ny h left right bot top (fun i => clp K (a i)) (fun i => clp K (b i)) := by
    have cpos : ∀ s, 0 < s → 0 < clp K s := fun s h0 => by have := clp_spec K s; omega
    refine ⟨fun i hi => cpos _ (ha i hi), fun i hi => cpos _ (hb i hi), fun q => ?_⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hins q
    exact ⟨wide_clip K nx hK3 a ha _ _ g2 g3 (hwide q).1, wide_clip K ny hK3 b hb _ _ g5 g6 (hwide q).2⟩
  have hfits : ∀ (s t : ℕ → ℕ) (cl : Bool), Gaps nx ny h left right bot top s t → (fits s t cl ↔
      ∃ HR VR, Dat nx ny left right bot top c p label neg residue lo hi s t HR VR ∧
        (cl = true → ∑ k, |totG left right bot top label neg HR VR k - 6 * r k| ≤ 6 * (D : ℤ))) := by
    intro s t cl hst
    have crossC : ∀ f : ℕ → ℕ → Fin 3, (∀ i : Fin (nx + 1), ∀ j : Fin (ny + 1),
          Msh left right bot top s t (pos s i.val) (pos t j.val) → f (pos s i.val) (pos t j.val) = C i j) ↔
        ∀ i ≤ nx, ∀ j ≤ ny, Msh left right bot top s t (pos s i) (pos t j) → f (pos s i) (pos t j) = c i j := by
      intro f
      constructor
      · intro H i hi j hj hm
        have := H ⟨i, by omega⟩ ⟨j, by omega⟩ hm
        rw [this]; simp only [c]; rw [dif_pos ⟨by omega, by omega⟩]
      · intro H i j hm
        rw [H i (by omega) j (by omega) hm]; simp only [c]; rw [dif_pos ⟨i.isLt, j.isLt⟩]
    let F0 : (ℕ → ℕ → Fin 3) → Fin h → ℤ := fun f q => ((∑ i ∈ Finset.range (pos s (right q) - pos s (left q)),
          (step (f (pos s (left q) + i) (pos t (bot q))) (f (pos s (left q) + i + 1) (pos t (bot q))) -
            step (f (pos s (left q) + i) (pos t (bot q) + (pos t (top q) - pos t (bot q))))
              (f (pos s (left q) + i + 1) (pos t (bot q) + (pos t (top q) - pos t (bot q)))))) +
        (∑ j ∈ Finset.range (pos t (top q) - pos t (bot q)),
          (step (f (pos s (left q) + (pos s (right q) - pos s (left q))) (pos t (bot q) + j))
              (f (pos s (left q) + (pos s (right q) - pos s (left q))) (pos t (bot q) + j + 1)) -
            step (f (pos s (left q)) (pos t (bot q) + j)) (f (pos s (left q)) (pos t (bot q) + j + 1)))))
    have hrise : ∀ f q, F0 f q =
        rise left right bot top s t f q := by
      intro f q
      have hstep : step = st := by funext u v; exact st_eq u v
      dsimp only [F0]; rw [hstep]; rfl
    have hcl : ∀ F : Fin g → ℤ, (((∑ k, (F k - 6 * r k).natAbs) ≤ 6 * D) ↔ ∑ k, |F k - 6 * r k| ≤ 6 * (D : ℤ)) := by
      intro F
      rw [← Nat.cast_le (α := ℤ)]
      push_cast
      simp only [Int.natCast_natAbs]
    constructor
    · rintro ⟨f, p1, p2, p3, p4, p5⟩
      have hF : Fcol nx ny left right bot top c s t f := ⟨p1, (crossC f).1 p2⟩
      obtain ⟨HR, VR, hG, hR⟩ := extract nx ny h left right bot top c s t hg hst f hF
      have hR' := fun q => (hrise f q).trans (hR q)
      have ht := fun k => (sel label neg (F0 f) k).trans
        (show _ = totG left right bot top label neg HR VR k from Finset.sum_congr rfl fun q _ => by rw [hR' q])
      refine ⟨HR, VR, ⟨hG, fun q => ?_, fun k => ?_⟩, fun e => ?_⟩
      · rw [← hR' q]; exact p3 q
      · rw [← ht k]; exact p4 k
      · have := (hcl _).1 (p5 e)
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
        exact congrArg (fun x => |x - 6 * r k|) (ht k).symm
    · rintro ⟨HR, VR, ⟨hG, q1, q2⟩, q3⟩
      obtain ⟨f, hF, hR⟩ := build nx ny h left right bot top c s t hg hst HR VR hG
      have hR' := fun q => (hrise f q).trans (hR q)
      have ht := fun k => (sel label neg (F0 f) k).trans
        (show _ = totG left right bot top label neg HR VR k from Finset.sum_congr rfl fun q _ => by rw [hR' q])
      refine ⟨f, hF.1, (crossC f).2 hF.2, fun q => ?_, fun k => ?_, fun e => ?_⟩
      · have := q1 q; rw [← hR' q] at this; exact this
      · have := q2 k; rw [← ht k] at this; exact this
      · refine (hcl _).2 (le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (q3 e))
        exact congrArg (fun x => |x - 6 * r k|) (ht k)
  refine (hfits a b false hs).trans (Iff.trans ?_ (hfits _ _ true hs').symm)
  have hB' : ∑ k, |r k| ≤ (B : ℤ) := by
    have : ((∑ q, (r q).natAbs : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    push_cast at this
    simpa only [Int.natCast_natAbs] using this
  constructor
  · rintro ⟨HR, VR, hD, _⟩
    obtain ⟨HR', VR', d1, d2⟩ := shrinkD hg c p B K hp hK label neg residue lo hi r hr
      (fun k => by rw [← sel']; exact hres k) hB' a b HR VR hD
    exact ⟨HR', VR', d1, fun _ => d2⟩
  · rintro ⟨HR, VR, hD, _⟩
    exact ⟨HR, VR, stretchD c p K label neg residue lo hi a b HR VR hD, fun e => by cases e⟩

end PEqualNP.Outside.L_lib_2394

theorem PEqualNP.Outside.L_lib_2394 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ nx ny h : Nat, 0 < nx → 0 < ny →
  ∀ left right bot top : Fin h → Nat,
  (∀ q, 0 < left q ∧ left q < right q ∧ right q < nx ∧
    0 < bot q ∧ bot q < top q ∧ top q < ny) →
  (∀ q r, q ≠ r → right q < left r ∨ right r < left q ∨ top q < bot r ∨ top r < bot q) →
  ∀ a b : Nat → Nat, (∀ i < nx, 0 < a i) → (∀ j < ny, 0 < b j) →
  let pos := fun (s : Nat → Nat) (j : Nat) => ∑ i ∈ Finset.range j, s i
  (∀ q, pos a (left q) + 2 ≤ pos a (right q) ∧ pos b (bot q) + 2 ≤ pos b (top q)) →
  let E := nx*(ny+1) + ny*(nx+1)
  ∀ p B K : Nat, 0 < p →
  let D := B + p*E
  3*p + 12*D ≤ K →
  let clip := fun (t : Nat) => min t (K + (t-K) % 2)
  ∀ g : Nat, ∀ label : Fin h → Fin g, ∀ neg : Fin h → Bool,
  ∀ residue : Fin h → Int,
  ∀ lo hi r : Fin g → Int, (∀ q, lo q ≤ r q ∧ r q ≤ hi q) →
  (∀ j, (r j) % (p : Int) =
    (∑ q : Fin h, if label q = j then (if neg q then -(residue q) else residue q) else 0) % (p : Int)) →
  (∑ q, (r q).natAbs) ≤ B →
  ∀ C : Fin (nx+1) → Fin (ny+1) → Fin 3,
    let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
    let fits := fun (s t : Nat → Nat) (close : Bool) =>
      let X := pos s
      let Y := pos t
      let mesh := fun (x y : Nat) => ∀ q : Fin h,
        ¬ (X (left q) < x ∧ x < X (right q) ∧ Y (bot q) < y ∧ y < Y (top q))
      ∃ f : Nat → Nat → Fin 3,
        (∀ x ≤ X nx, ∀ y ≤ Y ny, mesh x y →
          (x < X nx → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
          (y < Y ny → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
        (∀ i : Fin (nx+1), ∀ j : Fin (ny+1),
          mesh (X i.val) (Y j.val) → f (X i.val) (Y j.val) = C i j) ∧
        let rise := fun (q : Fin h) =>
          let x := X (left q)
          let y := Y (bot q)
          let dx := X (right q) - x
          let dy := Y (top q) - y
          (∑ i ∈ Finset.range dx, (step (f (x+i) y) (f (x+i+1) y) -
            step (f (x+i) (y+dy)) (f (x+i+1) (y+dy)))) +
          (∑ j ∈ Finset.range dy, (step (f (x+dx) (y+j)) (f (x+dx) (y+j+1)) -
            step (f x (y+j)) (f x (y+j+1))))
        let total := fun (k : Fin g) => ∑ q : Fin h,
          if label q = k then (if neg q then -(rise q) else rise q) else 0
        (∀ q, (rise q) % (6*(p : Int)) = (6*residue q) % (6*(p : Int))) ∧
        (∀ k, 6*lo k ≤ total k ∧ total k ≤ 6*hi k) ∧
          (close = true → (∑ k, (total k - 6*r k).natAbs) ≤ 6*D)
    fits a b false ↔ fits (fun i => clip (a i)) (fun j => clip (b j)) true) := by
  exact PEqualNP.Outside.L_lib_2394.main
