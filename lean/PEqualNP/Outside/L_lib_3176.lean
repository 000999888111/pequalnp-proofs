import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3176
open Finset

theorem bits {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (h : ∀ r < k, a.testBit r = b.testBit r) : a = b := by
  refine Nat.eq_of_testBit_eq fun r => ?_
  by_cases hr : r < k
  · exact h r hr
  · have hp : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]

def vs (B s : ℕ) : ℕ := s / B + 1
def bs (B s : ℕ) : ℕ := s % B
def pre (B : ℕ) (α : ℕ → Bool) (s c : ℕ) : Prop := ∀ s' < s, vs B s' = vs B s → c.testBit (bs B s') = !(α s')
def bad (B : ℕ) (α : ℕ → Bool) (t v c : ℕ) : Prop :=
  ∃ s ≤ t, (s < t → α s = true) ∧ v = vs B s ∧ c.testBit (bs B s) = true ∧ pre B α s c

def Ed {n q : ℕ} (r B : ℕ) (α : ℕ → Bool) (t : ℕ) (v : Fin n) (i : Fin (q - 1)) : Prop :=
  r - 1 ≤ i.val ∨ v.val = 0 ∨ bad B α t v.val (i.val + 1)

def askG (n q r B : ℕ) (α : ℕ → Bool) (t : ℕ) : SimpleGraph (Fin n ⊕ Fin (q - 1)) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inr i, .inr j => i ≠ j
    | .inl v, .inr i => Ed r B α t v i
    | .inr i, .inl v => Ed r B α t v i
  symm := by
    constructor
    rintro (u | i) (v | j) h
    · exact h
    · exact h
    · exact h
    · exact Ne.symm h
  loopless := by
    constructor
    rintro (u | i) h
    · exact h
    · exact h rfl

theorem acc {n q r : ℕ} (hr : 2 ≤ r) (hq : r ≤ q) (B : ℕ) (α : ℕ → Bool) (t : ℕ) (G : SimpleGraph (Fin n)) :
    (∃ f : (Fin n ⊕ Fin (q - 1)) → Fin q, (∀ u v, (askG n q r B α t).Adj u v → f u ≠ f v) ∧ ∀ u v, G.Adj u v → f (Sum.inl u) ≠ f (Sum.inl v)) ↔
    ∃ y : Fin n → Fin r, (∀ u v, G.Adj u v → y u ≠ y v) ∧ ∀ v, (y v).val ≠ 0 → ¬ (v.val = 0 ∨ bad B α t v.val (y v).val) := by
  classical
  constructor
  · rintro ⟨f, h1, h2⟩
    have ci : Function.Injective fun i : Fin (q - 1) => f (Sum.inr i) := by
      intro i j e
      by_contra hne
      exact h1 (Sum.inr i) (Sum.inr j) hne e
    have hE : ∀ v i, f (Sum.inl v) = f (Sum.inr i) → ¬ Ed r B α t v i := fun v i e h => h1 (Sum.inl v) (Sum.inr i) h e
    let y : Fin n → Fin r := fun v => if h : ∃ i : Fin (q - 1), f (Sum.inl v) = f (Sum.inr i) then
      ⟨h.choose.val + 1, by
        have := hE v _ h.choose_spec
        unfold Ed at this
        push Not at this
        omega⟩ else ⟨0, by omega⟩
    have y1 : ∀ v (h : ∃ i : Fin (q - 1), f (Sum.inl v) = f (Sum.inr i)), (y v).val = h.choose.val + 1 := fun v h => by
      dsimp only [y]; rw [dif_pos h]
    have y0 : ∀ v, (¬ ∃ i : Fin (q - 1), f (Sum.inl v) = f (Sum.inr i)) → (y v).val = 0 := fun v h => by
      dsimp only [y]; rw [dif_neg h]
    refine ⟨y, fun u v huv e => ?_, fun v hv => ?_⟩
    · have e' : (y u).val = (y v).val := by rw [e]
      by_cases hu : ∃ i : Fin (q - 1), f (Sum.inl u) = f (Sum.inr i) <;> by_cases hv : ∃ i : Fin (q - 1), f (Sum.inl v) = f (Sum.inr i)
      · rw [y1 u hu, y1 v hv] at e'
        have : hu.choose = hv.choose := Fin.ext (by omega)
        exact h2 u v huv (by rw [hu.choose_spec, hv.choose_spec, this])
      · rw [y1 u hu, y0 v hv] at e'; omega
      · rw [y0 u hu, y1 v hv] at e'; omega
      · have hc : (univ.image fun i : Fin (q - 1) => f (Sum.inr i)).card = q - 1 := by rw [card_image_of_injective _ ci]; simp
        have hne := h2 u v huv
        have hsub : insert (f (Sum.inl u)) (insert (f (Sum.inl v)) (univ.image fun i : Fin (q - 1) => f (Sum.inr i))) ⊆ univ := subset_univ _
        have hcard := card_le_card hsub
        rw [card_insert_of_notMem, card_insert_of_notMem, hc, card_univ, Fintype.card_fin] at hcard
        · omega
        · intro hm
          obtain ⟨i, _, hi⟩ := mem_image.1 hm
          exact hv ⟨i, hi.symm⟩
        · intro hm
          rcases mem_insert.1 hm with hm | hm
          · exact hne hm
          · obtain ⟨i, _, hi⟩ := mem_image.1 hm
            exact hu ⟨i, hi.symm⟩
    · by_cases h : ∃ i : Fin (q - 1), f (Sum.inl v) = f (Sum.inr i)
      · rw [y1 v h]
        have := hE v _ h.choose_spec
        unfold Ed at this
        tauto
      · exact absurd (y0 v h) hv
  · rintro ⟨y, h1, h2⟩
    have hE : ∀ v (i : Fin (q - 1)), Ed r B α t v i → (y v).val ≠ i.val + 1 := by
      intro v i h e
      rcases h with h | h
      · have := (y v).isLt; omega
      · exact h2 v (by omega) (by rw [e]; exact h)
    refine ⟨fun a => match a with
      | .inl v => ⟨(y v).val, lt_of_lt_of_le (y v).isLt hq⟩
      | .inr i => ⟨i.val + 1, by have := i.isLt; omega⟩, ?_, ?_⟩
    · rintro (u | i) (v | j) h e
      · exact h
      · exact hE u j h (Fin.mk.inj_iff.1 e)
      · exact hE v i h (Fin.mk.inj_iff.1 e).symm
      · exact h (Fin.ext (Nat.succ_injective (Fin.mk.inj_iff.1 e)))
    · intro u v h e
      exact h1 u v h (Fin.ext (Fin.mk.inj_iff.1 e))

section
variable {n r : ℕ} (B : ℕ) (α : ℕ → Bool) (P : (Fin n → Fin r) → Prop)

def FF (t : ℕ) (y : Fin n → Fin r) : Prop := P y ∧ ∀ s < t, ∀ v : Fin n, v.val = vs B s → (y v).val.testBit (bs B s) = !(α s)
def Ban (t : ℕ) (y : Fin n → Fin r) : Prop := P y ∧ ∀ s < t, α s = true → ∀ v : Fin n, v.val = vs B s → (y v).val.testBit (bs B s) = true → ¬ pre B α s (y v).val
def QQ (t : ℕ) : Prop := ∃ y, Ban B α P t y ∧ ∀ v : Fin n, v.val = vs B t → (y v).val.testBit (bs B t) = true → ¬ pre B α t (y v).val

theorem inv (L : ℕ) (h0 : ∃ y, P y) (hQ : ∀ t < L, α t = true ↔ QQ B α P t) : ∀ t ≤ L, (∃ y, FF B α P t y) ∧ ∀ y, Ban B α P t y → FF B α P t y := by
  have FB : ∀ t y, FF B α P t y → Ban B α P t y := by
    rintro t y ⟨h1, h2⟩
    refine ⟨h1, fun s hs ha v hv hb _ => ?_⟩
    have := h2 s hs v hv
    rw [ha, hb] at this
    exact absurd this (by decide)
  have Fp : ∀ t y, FF B α P t y → ∀ v : Fin n, v.val = vs B t → pre B α t (y v).val := by
    rintro t y ⟨_, h2⟩ v hv s hs e
    exact h2 s hs v (hv.trans e.symm)
  have Bm : ∀ t y, Ban B α P (t + 1) y → Ban B α P t y := fun t y h => ⟨h.1, fun s hs => h.2 s (by omega)⟩
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨y, hy⟩ := h0
    exact ⟨⟨y, hy, fun s hs => by omega⟩, fun y h => ⟨h.1, fun s hs => by omega⟩⟩
  | succ t ih =>
    intro ht
    obtain ⟨⟨y0, hy0⟩, i2⟩ := ih (by omega)
    have step : ∀ y, FF B α P t y → (∀ v : Fin n, v.val = vs B t → (y v).val.testBit (bs B t) = !(α t)) → FF B α P (t + 1) y := by
      rintro y ⟨h1, h2⟩ h3
      refine ⟨h1, fun s hs v hv => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | h
      · exact h2 s h v hv
      · subst h; exact h3 v hv
    by_cases ha : α t = true
    · obtain ⟨y, hy, hy2⟩ := (hQ t (by omega)).1 ha
      have hF := i2 y hy
      refine ⟨⟨y, step y hF fun v hv => ?_⟩, fun y hy => ?_⟩
      · rw [ha]
        have := fun hb => hy2 v hv hb (Fp t y hF v hv)
        simpa using this
      · have hF := i2 y (Bm t y hy)
        refine step y hF fun v hv => ?_
        rw [ha]
        have := fun hb => hy.2 t (by omega) ha v hv hb (Fp t y hF v hv)
        simpa using this
    · have hn : ¬ QQ B α P t := fun h => ha ((hQ t (by omega)).2 h)
      have go : ∀ y, FF B α P t y → FF B α P (t + 1) y := by
        intro y hF
        refine step y hF fun v hv => ?_
        have ha' : α t = false := by simpa using ha
        rw [ha']
        by_contra hb
        refine hn ⟨y, FB t y hF, fun v' hv' hb' _ => ?_⟩
        have : v' = v := Fin.ext (hv'.trans hv.symm)
        subst this
        exact hb hb'
      exact ⟨⟨y0, go y0 hy0⟩, fun y hy => go y (i2 y (Bm t y hy))⟩

end

theorem bad_split {n r : ℕ} (B : ℕ) (α : ℕ → Bool) (t : ℕ) (y : Fin n → Fin r) :
    (∀ v : Fin n, (y v).val ≠ 0 → ¬ (v.val = 0 ∨ bad B α t v.val (y v).val)) ↔
    (∀ v : Fin n, v.val = 0 → (y v).val = 0) ∧ (∀ s < t, α s = true → ∀ v : Fin n, v.val = vs B s → (y v).val.testBit (bs B s) = true → ¬ pre B α s (y v).val) ∧
      ∀ v : Fin n, v.val = vs B t → (y v).val.testBit (bs B t) = true → ¬ pre B α t (y v).val := by
  have nz : ∀ c b : ℕ, c.testBit b = true → c ≠ 0 := by rintro c b h rfl; simp at h
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun s hs ha v hv hb hp => ?_, fun v hv hb hp => ?_⟩
    · by_contra hne; exact h v hne (Or.inl hv)
    · exact h v (nz _ _ hb) (Or.inr ⟨s, hs.le, fun _ => ha, hv, hb, hp⟩)
    · exact h v (nz _ _ hb) (Or.inr ⟨t, le_rfl, fun hh => absurd hh (lt_irrefl _), hv, hb, hp⟩)
  · rintro ⟨h1, h2, h3⟩ v hne (h | ⟨s, hs, ha, hv, hb, hp⟩)
    · exact hne (h1 v h)
    · rcases lt_or_eq_of_le hs with hlt | rfl
      · exact h2 s hlt (ha hlt) v hv hb hp
      · exact h3 v hv hb hp

theorem pre_congr {B : ℕ} {α β : ℕ → Bool} {s c : ℕ} (h : ∀ s' < s, α s' = β s') : pre B α s c → pre B β s c := fun hp s' hs' e => by rw [← h s' hs']; exact hp s' hs' e

theorem bad_congr {B : ℕ} {α β : ℕ → Bool} {t v c : ℕ} (h : ∀ s < t, α s = β s) : bad B α t v c ↔ bad B β t v c := by
  constructor
  · rintro ⟨s, hs, ha, hv, hb, hp⟩
    exact ⟨s, hs, fun hh => by rw [← h s hh]; exact ha hh, hv, hb, pre_congr (fun s' hs' => h s' (by omega)) hp⟩
  · rintro ⟨s, hs, ha, hv, hb, hp⟩
    exact ⟨s, hs, fun hh => by rw [h s hh]; exact ha hh, hv, hb, pre_congr (fun s' hs' => (h s' (by omega)).symm) hp⟩

theorem part1 (n r q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q) (G : SimpleGraph (Fin n)) (hG : ∃ y : Fin n → Fin r, ∀ u v, G.Adj u v → y u ≠ y v)
    (bt : Fin ((n - 1) * (1 + Nat.log2 (r - 1))) → Bool)
    (hb : ∀ i, bt i = true ↔ ∃ f : (Fin n ⊕ Fin (q - 1)) → Fin q, (∀ u v, (askG n q r (1 + Nat.log2 (r - 1)) (fun s => ((List.ofFn bt).take i.val).getD s false) ((List.ofFn bt).take i.val).length).Adj u v → f u ≠ f v) ∧
      ∀ u v, G.Adj u v → f (Sum.inl u) ≠ f (Sum.inl v))
    (rd : Fin n → Fin r) (hrd : ∀ v, (∃ c : Fin r, (v.val = 0 → c.val = 0) ∧ ∀ s < (n - 1) * (1 + Nat.log2 (r - 1)), v.val = vs (1 + Nat.log2 (r - 1)) s → c.val.testBit (bs (1 + Nat.log2 (r - 1)) s) = !((List.ofFn bt).getD s false)) →
      (v.val = 0 → (rd v).val = 0) ∧ ∀ s < (n - 1) * (1 + Nat.log2 (r - 1)), v.val = vs (1 + Nat.log2 (r - 1)) s → (rd v).val.testBit (bs (1 + Nat.log2 (r - 1)) s) = !((List.ofFn bt).getD s false)) :
    ∀ u v, G.Adj u v → rd u ≠ rd v := by
  classical
  have hB : r - 1 < 2 ^ (1 + Nat.log2 (r - 1)) := by
    rw [Nat.log2_eq_log_two, Nat.add_comm]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hB0 : 0 < 1 + Nat.log2 (r - 1) := by omega
  generalize 1 + Nat.log2 (r - 1) = B at *
  generalize hL : (n - 1) * B = L at *
  let α : ℕ → Bool := fun s => (List.ofFn bt).getD s false
  have hα : ∀ i : Fin L, α i.val = bt i := by
    intro i
    dsimp only [α]
    simp [List.getD_eq_getElem?_getD]
  let P : (Fin n → Fin r) → Prop := fun y => (∀ u v, G.Adj u v → y u ≠ y v) ∧ ∀ v : Fin n, v.val = 0 → (y v).val = 0
  have h0 : ∃ y, P y := by
    obtain ⟨y, hy⟩ := hG
    by_cases hn : 0 < n
    · let z : Fin r := ⟨0, by omega⟩
      refine ⟨fun v => Equiv.swap (y ⟨0, hn⟩) z (y v), fun u v h e => hy u v h ((Equiv.swap (y ⟨0, hn⟩) z).injective e), fun v hv => ?_⟩
      have : v = ⟨0, hn⟩ := Fin.ext hv
      rw [this]
      dsimp only
      rw [Equiv.swap_apply_left]
    · exact ⟨y, hy, fun v => absurd v.isLt (by omega)⟩
  have hQ : ∀ t < L, α t = true ↔ QQ B α P t := by
    intro t ht
    have hlen : ((List.ofFn bt).take t).length = t := by simp; omega
    have hh := hb ⟨t, ht⟩
    dsimp only at hh
    rw [hlen, acc hr hq] at hh
    have e := hα ⟨t, ht⟩
    dsimp only at e
    rw [e, hh]
    have cg : ∀ s < t, (fun s => ((List.ofFn bt).take t).getD s false) s = α s := by
      intro s hs
      dsimp only [α]
      simp [List.getD_eq_getElem?_getD, List.getElem?_take, hs]
    unfold QQ
    constructor
    · rintro ⟨y, h1, h2⟩
      have h3 := (bad_split B α t y).1 (fun v hv h => h2 v hv (by rw [bad_congr cg]; exact h))
      exact ⟨y, ⟨⟨h1, h3.1⟩, h3.2.1⟩, h3.2.2⟩
    · rintro ⟨y, ⟨⟨h1, h4⟩, h5⟩, h6⟩
      refine ⟨y, h1, fun v hv h => ?_⟩
      rw [bad_congr cg] at h
      exact (bad_split B α t y).2 ⟨h4, h5, h6⟩ v hv h
  obtain ⟨⟨y, hy, hy2⟩, _⟩ := inv B α P L h0 hQ L le_rfl
  have hrd' : ∀ v, rd v = y v := by
    intro v
    obtain ⟨r1, r2⟩ := hrd v ⟨y v, hy.2 v, fun s hs hv => hy2 s hs v hv⟩
    refine Fin.ext ?_
    by_cases hv : v.val = 0
    · rw [r1 hv, hy.2 v hv]
    · refine bits (k := B) (by have := (rd v).isLt; omega) (by have := (y v).isLt; omega) fun b hbB => ?_
      have hs : (v.val - 1) * B + b < L := by
        have : (v.val - 1 + 1) * B ≤ (n - 1) * B := Nat.mul_le_mul_right _ (by have := v.isLt; omega)
        rw [Nat.add_mul] at this
        omega
      have e1 : v.val = vs B ((v.val - 1) * B + b) := by
        unfold vs
        rw [Nat.mul_comm, Nat.mul_add_div hB0, Nat.div_eq_of_lt hbB]; omega
      have e2 : bs B ((v.val - 1) * B + b) = b := by
        unfold bs
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbB]
      have x1 := r2 _ hs e1
      have x2 := hy2 _ hs v e1
      rw [e2] at x1 x2
      rw [x1, x2]
  intro u v h
  rw [hrd', hrd']
  exact hy.1 u v h

theorem part2 (n q h : ℕ) (hq : 2 ≤ q) (u v : Fin n) (huv : u ≠ v) (J : SimpleGraph (Fin n ⊕ Fin h)) (S : Finset (Fin n ⊕ Fin h)) (hS : S.card ≤ q - 2)
    (hc : ∀ a b, J.Adj a b → a ∈ S ∨ b ∈ S) : ∃ f : (Fin n ⊕ Fin h) → Fin q, (∀ a b, J.Adj a b → f a ≠ f b) ∧ f (Sum.inl u) ≠ f (Sum.inl v) := by
  classical
  let f : (Fin n ⊕ Fin h) → Fin q := fun a => if ha : a ∈ S then ⟨(S.equivFin ⟨a, ha⟩).val + 2, by have := (S.equivFin ⟨a, ha⟩).isLt; omega⟩ else
    if a = Sum.inl u then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have f1 : ∀ a (ha : a ∈ S), (f a).val = (S.equivFin ⟨a, ha⟩).val + 2 := fun a ha => by dsimp only [f]; rw [dif_pos ha]
  have f2 : ∀ a, a ∉ S → (f a).val ≤ 1 := fun a ha => by dsimp only [f]; rw [dif_neg ha]; split_ifs <;> simp
  have key : ∀ a b, a ≠ b → (a ∈ S ∨ b ∈ S) → f a ≠ f b := by
    intro a b hab hor e
    have e' : (f a).val = (f b).val := by rw [e]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · rw [f1 a ha, f1 b hb] at e'
      have : S.equivFin ⟨a, ha⟩ = S.equivFin ⟨b, hb⟩ := Fin.ext (by omega)
      exact hab (congrArg Subtype.val (S.equivFin.injective this))
    · have := f2 b hb; rw [f1 a ha] at e'; omega
    · have := f2 a ha; rw [f1 b hb] at e'; omega
    · tauto
  have hne : (Sum.inl u : Fin n ⊕ Fin h) ≠ Sum.inl v := fun e => huv (Sum.inl.inj e)
  refine ⟨f, fun a b h => key a b h.ne (hc a b h), ?_⟩
  by_cases hor : (Sum.inl u : Fin n ⊕ Fin h) ∈ S ∨ (Sum.inl v : Fin n ⊕ Fin h) ∈ S
  · exact key _ _ hne hor
  · push Not at hor
    intro e
    dsimp only [f] at e
    rw [dif_neg hor.1, dif_neg hor.2, if_pos rfl, if_neg hne.symm] at e
    exact absurd (Fin.mk.inj_iff.1 e) (by decide)

end PEqualNP.Outside.L_lib_3176

theorem PEqualNP.Outside.L_lib_3176 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n r q : Nat, 2 ≤ r → r ≤ q →
  let V := Fin n
  let proper := fun {p : Nat} (G : SimpleGraph V) (y : V → Fin p) =>
    ∀ u v, G.Adj u v → y u ≠ y v
  let accepts := fun {h : Nat} (G : SimpleGraph V) (J : SimpleGraph (V ⊕ Fin h)) =>
    ∃ f : (V ⊕ Fin h) → Fin q,
      (∀ u v, J.Adj u v → f u ≠ f v) ∧
      ∀ u v, G.Adj u v → f (Sum.inl u) ≠ f (Sum.inl v)
  let L := (n-1)*(1+Nat.log2 (r-1))
  (∃ (ask : List Bool → SimpleGraph (V ⊕ Fin (q-1))) (read : List Bool → V → Fin r),
    (∀ a (u v : V), ¬ (ask a).Adj (Sum.inl u) (Sum.inl v)) ∧
    (∀ a (i j : Fin (q-1)), i ≠ j → (ask a).Adj (Sum.inr i) (Sum.inr j)) ∧
    ∀ G : SimpleGraph V, (∃ y : V → Fin r, proper G y) →
      ∀ bits : Fin L → Bool,
        (∀ i, bits i = true ↔ accepts G (ask ((List.ofFn bits).take i.val))) →
        proper G (read (List.ofFn bits))) ∧
  (∀ p : Nat, p < n → ∀ y : V → Fin p,
    ∃ u v : V, u ≠ v ∧ y u = y v ∧
      ∀ h (J : SimpleGraph (V ⊕ Fin h)) (S : Finset (V ⊕ Fin h)),
        S.card ≤ q-2 → (∀ a b, J.Adj a b → a ∈ S ∨ b ∈ S) →
        ∃ f : (V ⊕ Fin h) → Fin q,
          (∀ a b, J.Adj a b → f a ≠ f b) ∧ f (Sum.inl u) ≠ f (Sum.inl v))) := by
  intro n r q hr hq V proper accepts L
  refine ⟨?_, ?_⟩
  · let B := 1 + Nat.log2 (r - 1)
    let good : List Bool → V → Fin r → Prop := fun a v c => (v.val = 0 → c.val = 0) ∧ ∀ s < L, v.val = PEqualNP.Outside.L_lib_3176.vs B s → c.val.testBit (PEqualNP.Outside.L_lib_3176.bs B s) = !(a.getD s false)
    refine ⟨fun a => PEqualNP.Outside.L_lib_3176.askG n q r B (fun s => a.getD s false) a.length, fun a v => if h : ∃ c, good a v c then h.choose else ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · intro a u v h
      exact h
    · intro a i j h
      exact h
    · intro G hG bt hb
      refine PEqualNP.Outside.L_lib_3176.part1 n r q hr hq G hG bt hb _ fun v hv => ?_
      have hv' : ∃ c, good (List.ofFn bt) v c := hv
      dsimp only
      rw [dif_pos hv']
      exact hv'.choose_spec
  · intro p hp y
    obtain ⟨u, v, huv, e⟩ := Fintype.exists_ne_map_eq_of_card_lt y (by rw [Fintype.card_fin]; exact lt_of_lt_of_eq hp (Fintype.card_fin n).symm)
    exact ⟨u, v, huv, e, fun h J S hS hc => PEqualNP.Outside.L_lib_3176.part2 n q h (by omega) u v huv J S hS hc⟩
