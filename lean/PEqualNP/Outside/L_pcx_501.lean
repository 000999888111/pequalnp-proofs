import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_501
theorem pa_card {n t : Nat} (S : Finset (Fin n)) (h : S.card = t) :
    Fintype.card (↥S → Fin 3) = 3 ^ t := by
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, h]
theorem partA :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (l r t : Nat) (f : (Fin l → Bool) → (Fin r → Bool) → Bool),
  (∀ x x' y y', x ≤ x' → y ≤ y' → f x y = true → f x' y' = true) →
  ((∃ (n : Nat) (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
      (side : Fin n → Bool) (port : (Fin l ⊕ Fin r) ↪ Fin n)
      (fixed : Fin n → Option (Fin 3)),
    let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
    let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
    S.card = t ∧ (∀ v ∈ S, deg v = 4) ∧ (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) ∧
    (∀ v w, G.Adj v w → v ∉ S → w ∉ S → side v = side w) ∧
    (∀ v, deg v ≤ 4) ∧ (∃ c, proper c) ∧
    (∀ j, deg (port j) = 1 ∧ port j ∉ S ∧ fixed (port j) = none) ∧
    (∀ i, side (port (Sum.inl i)) = false) ∧ (∀ j, side (port (Sum.inr j)) = true) ∧
    (∀ v a, fixed v = some a → deg v = 1 ∧ a ≠ 0) ∧
    ∀ x y, f x y = true ↔ ∃ c, proper c ∧ (∀ v a, fixed v = some a → c v = a) ∧
      (∀ i, x i = false → c (port (Sum.inl i)) = 1) ∧
      ∀ j, y j = false → c (port (Sum.inr j)) = 1) →
  ∃ (A : Fin (3^t) → (Fin l → Bool) → Prop) (B : Fin (3^t) → (Fin r → Bool) → Prop),
    ∀ x y, f x y = true ↔ ∃ j, A j x ∧ B j y) := by
  intro l r t f _ hex
  obtain ⟨n, G, S, side, port, fixed, h⟩ := hex
  obtain ⟨hcard, -, hSS, hside, -, -, -, hL, hR, -, hfe⟩ := h
  let e : (↥S → Fin 3) ≃ Fin (3 ^ t) := Fintype.equivFinOfCardEq (pa_card S hcard)
  refine ⟨fun j x => ∃ c : Fin n → Fin 3,
      (∀ v w, G.Adj v w → v ∉ S → side v = false → c v ≠ c w) ∧
      (∀ v (hv : v ∈ S), c v = e.symm j ⟨v, hv⟩) ∧
      (∀ v a, fixed v = some a → side v = false → c v = a) ∧
      (∀ i, x i = false → c (port (Sum.inl i)) = 1),
    fun j y => ∃ c : Fin n → Fin 3,
      (∀ v w, G.Adj v w → v ∉ S → side v = true → c v ≠ c w) ∧
      (∀ v (hv : v ∈ S), c v = e.symm j ⟨v, hv⟩) ∧
      (∀ v a, fixed v = some a → side v = true → c v = a) ∧
      (∀ i, y i = false → c (port (Sum.inr i)) = 1), ?_⟩
  intro x y
  rw [hfe x y]
  constructor
  · rintro ⟨c, hp, hpin, hx, hy⟩
    refine ⟨e (fun s => c s),
      ⟨c, fun v w hvw _ _ => hp v w hvw, fun v hv => by simp, fun v a hva _ => hpin v a hva, hx⟩,
      ⟨c, fun v w hvw _ _ => hp v w hvw, fun v hv => by simp, fun v a hva _ => hpin v a hva, hy⟩⟩
  · rintro ⟨j, ⟨cA, hpA, hSA, hpinA, hxA⟩, ⟨cB, hpB, hSB, hpinB, hyB⟩⟩
    have hAB : ∀ v, v ∈ S → cA v = cB v := fun v hv => (hSA v hv).trans (hSB v hv).symm
    let c : Fin n → Fin 3 := fun v => if side v = true then cB v else cA v
    have hcA : ∀ v, (side v = false ∨ v ∈ S) → c v = cA v := by
      intro v hv
      by_cases hs : side v = true
      · have hvS : v ∈ S := by
          rcases hv with h | h
          · simp [h] at hs
          · exact h
        simp only [c, hs, ite_true]
        exact (hAB v hvS).symm
      · simp only [c, hs]
        rfl
    have hcB : ∀ v, (side v = true ∨ v ∈ S) → c v = cB v := by
      intro v hv
      by_cases hs : side v = true
      · simp only [c, hs, ite_true]
      · have hvS : v ∈ S := by
          rcases hv with h | h
          · exact absurd h hs
          · exact h
        simp only [c, hs]
        exact hAB v hvS
    have key : ∀ v w, G.Adj v w → v ∉ S → c v ≠ c w := by
      intro v w hvw hv
      cases hsv : side v
      · rw [hcA v (Or.inl hsv), hcA w ?_]
        · exact hpA v w hvw hv hsv
        · by_cases hw : w ∈ S
          · exact Or.inr hw
          · exact Or.inl ((hside v w hvw hv hw).symm.trans hsv)
      · rw [hcB v (Or.inl hsv), hcB w ?_]
        · exact hpB v w hvw hv hsv
        · by_cases hw : w ∈ S
          · exact Or.inr hw
          · exact Or.inl ((hside v w hvw hv hw).symm.trans hsv)
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · intro v w hvw
      by_cases hv : v ∈ S
      · have hw : w ∉ S := fun hw => hSS v hv w hw hvw
        exact fun h => key w v hvw.symm hw h.symm
      · exact key v w hvw hv
    · intro v a hva
      cases hsv : side v
      · rw [hcA v (Or.inl hsv)]
        exact hpinA v a hva hsv
      · rw [hcB v (Or.inl hsv)]
        exact hpinB v a hva hsv
    · intro i hi
      rw [hcA _ (Or.inl (hL i))]
      exact hxA i hi
    · intro i hi
      rw [hcB _ (Or.inl (hR i))]
      exact hyB i hi
abbrev pb_Var (m t : Nat) := Fin m ⊕ (Fin t ⊕ Fin t)
abbrev pb_Cl (m t : Nat) := (Fin t → Fin 3) × (Fin m → Bool)
def pb_N (m t : Nat) : Nat := Fintype.card (pb_Var m t × Bool)
noncomputable def pb_dec (m t : Nat) : Fin (pb_N m t) ≃ pb_Var m t × Bool := (Fintype.equivFin _).symm
def pb_M (m t : Nat) : Nat := Fintype.card (pb_Cl m t × Fin (pb_N m t))
noncomputable def pb_e (m t : Nat) : pb_Cl m t × Fin (pb_N m t) ≃ Fin (pb_M m t) := Fintype.equivFin _
abbrev pb_L (m t : Nat) : Nat := 2 * pb_M m t + 1
abbrev pb_Core (m t : Nat) :=
  Fin m ⊕ ((pb_Var m t × Fin (pb_L m t)) ⊕ ((pb_Cl m t × Fin (pb_N m t)) ⊕ ((pb_Cl m t × Fin (pb_N m t)) ⊕
    ((pb_Cl m t × Fin (pb_N m t)) ⊕ ((pb_Cl m t × Fin (pb_N m t + 1)) ⊕ pb_Cl m t)))))
abbrev pb_HV (m t : Nat) := pb_Core m t ⊕ (pb_Core m t × Bool)
abbrev pb_HS (m t : Nat) := Fin t ⊕ pb_HV m t
abbrev pb_P {m t : Nat} (i : Fin m) : pb_Core m t := Sum.inl i
abbrev pb_W {m t : Nat} (v : pb_Var m t) (j : Fin (pb_L m t)) : pb_Core m t := Sum.inr (Sum.inl (v, j))
abbrev pb_X {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) : pb_Core m t :=
  Sum.inr (Sum.inr (Sum.inl (c, k)))
abbrev pb_Y {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) : pb_Core m t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, k))))
abbrev pb_O {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) : pb_Core m t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, k)))))
abbrev pb_Z {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t + 1)) : pb_Core m t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, k))))))
abbrev pb_E {m t : Nat} (c : pb_Cl m t) : pb_Core m t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))))
abbrev pb_hc {m t : Nat} (a : pb_Core m t) : pb_HS m t := Sum.inr (Sum.inl a)
abbrev pb_hp {m t : Nat} (a : pb_Core m t) (b : Bool) : pb_HS m t := Sum.inr (Sum.inr (a, b))
def pb_pres {m t : Nat} (c : pb_Cl m t) : pb_Var m t × Bool → Bool
  | (Sum.inl i, false) => !(c.2 i)
  | (Sum.inl _, true) => false
  | (Sum.inr (Sum.inl k), false) => decide (c.1 k = 1)
  | (Sum.inr (Sum.inl k), true) => decide (c.1 k = 0)
  | (Sum.inr (Sum.inr k), false) => decide (c.1 k = 2)
  | (Sum.inr (Sum.inr k), true) => decide (c.1 k = 0)
noncomputable def pb_present {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) : Bool := pb_pres c (pb_dec m t k)
def pb_pinB {m t : Nat} : pb_Var m t → Bool
  | Sum.inr (Sum.inr _) => false
  | _ => true
def pb_ext {m t : Nat} : pb_Var m t → pb_HS m t
  | Sum.inl i => pb_hc (pb_P i)
  | Sum.inr (Sum.inl k) => Sum.inl k
  | Sum.inr (Sum.inr k) => Sum.inl k
noncomputable def pb_tp {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) : Fin (pb_L m t) :=
  ⟨2 * (pb_e m t (c, k)).val + (pb_dec m t k).2.toNat, by
    have h1 := (pb_e m t (c, k)).isLt
    have h2 := Bool.toNat_le (pb_dec m t k).2
    show _ < 2 * pb_M m t + 1
    omega⟩
noncomputable def pb_tap {m t : Nat} (v : pb_Var m t) (j : Fin (pb_L m t)) : List (pb_HS m t) :=
  if h : j.val / 2 < pb_M m t then
    (if pb_present ((pb_e m t).symm ⟨j.val / 2, h⟩).1 ((pb_e m t).symm ⟨j.val / 2, h⟩).2 = true ∧
        (pb_dec m t ((pb_e m t).symm ⟨j.val / 2, h⟩).2).1 = v ∧
        j.val % 2 = (pb_dec m t ((pb_e m t).symm ⟨j.val / 2, h⟩).2).2.toNat
      then [pb_hc (pb_Y ((pb_e m t).symm ⟨j.val / 2, h⟩).1 ((pb_e m t).symm ⟨j.val / 2, h⟩).2)] else [])
  else []
noncomputable def pb_inc {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) : pb_Core m t :=
  if pb_present c k = true then pb_W (pb_dec m t k).1 (pb_tp c k) else pb_O c k
noncomputable def pb_inp {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) : pb_HS m t := pb_hc (pb_inc c k)
noncomputable def pb_nbC {m t : Nat} : pb_Core m t → List (pb_HS m t)
  | Sum.inl i => [pb_hc (pb_W (Sum.inl i) ⟨0, Nat.succ_pos _⟩)]
  | Sum.inr (Sum.inl (v, j)) => pb_hp (pb_W v j) (pb_pinB v) ::
      ((if h : j.val = 0 then [pb_ext v] else [pb_hc (pb_W v ⟨j.val - 1, by have := j.isLt; omega⟩)]) ++
      ((if h : j.val + 1 < pb_L m t then [pb_hc (pb_W v ⟨j.val + 1, h⟩)] else []) ++ pb_tap v j))
  | Sum.inr (Sum.inr (Sum.inl (c, k))) =>
      [pb_hc (pb_Z c k.castSucc), pb_hc (pb_Y c k), pb_hc (pb_Z c k.succ)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, k)))) =>
      [pb_inp c k, pb_hc (pb_X c k), pb_hc (pb_Z c k.succ)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, k))))) =>
      pb_hp (pb_O c k) false :: pb_hp (pb_O c k) true ::
        (if pb_present c k = true then [] else [pb_hc (pb_Y c k)])
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, k)))))) =>
      (if h : k.val = 0 then [pb_hp (pb_Z c k) false, pb_hp (pb_Z c k) true]
        else [pb_hc (pb_X c ⟨k.val - 1, by have := k.isLt; omega⟩),
              pb_hc (pb_Y c ⟨k.val - 1, by have := k.isLt; omega⟩)]) ++
      (if h : k.val < pb_N m t then [pb_hc (pb_X c ⟨k.val, h⟩)] else [pb_hc (pb_E c)])
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))) =>
      [pb_hp (pb_E c) false, pb_hp (pb_E c) true, pb_hc (pb_Z c (Fin.last _))]
def pb_pinned {m t : Nat} (act : pb_Cl m t → Bool) : pb_Core m t → Bool → Bool
  | Sum.inl _, _ => false
  | Sum.inr (Sum.inl (v, _)), b => decide (b = pb_pinB v)
  | Sum.inr (Sum.inr (Sum.inl _)), _ => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), _ => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))), _ => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, k)))))), _ => decide (k.val = 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))), _ => act c
noncomputable def pb_nb {m t : Nat} (act : pb_Cl m t → Bool) : pb_HV m t → List (pb_HS m t)
  | Sum.inl a => pb_nbC a
  | Sum.inr (a, b) => if pb_pinned act a b = true then [pb_hc a] else []
def pb_pc (b : Bool) : Fin 3 := if b then 2 else 1
def pb_T {m t : Nat} (v : pb_Var m t) : Fin 3 := if pb_pinB v then 1 else 2
def pb_bb {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) : pb_Var m t → Bool
  | Sum.inl i => x i
  | Sum.inr (Sum.inl k) => decide (s k ≠ 1)
  | Sum.inr (Sum.inr k) => decide (s k ≠ 2)
def pb_cW {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (v : pb_Var m t) (j : Nat) : Fin 3 :=
  if xor (pb_bb s x v) (decide (j % 2 = 1)) then pb_T v else 0
noncomputable def pb_ain {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (c : pb_Cl m t) (n : Nat) : Fin 3 :=
  if h : n < pb_N m t then
    (if pb_present c ⟨n, h⟩ = true then pb_cW s x (pb_dec m t ⟨n, h⟩).1 (pb_tp c ⟨n, h⟩).val else 0)
  else 0
def pb_gX (a b : Fin 3) : Fin 3 := if a ≠ 0 then 0 else 1
def pb_gY (a b : Fin 3) : Fin 3 := if a ≠ 0 then (if b = 1 then 2 else 1) else (if b ≠ 0 then 0 else 2)
def pb_gZ (a b : Fin 3) : Fin 3 := if a ≠ 0 then (if b = 1 then 1 else 2) else (if b ≠ 0 then 2 else 0)
noncomputable def pb_zc {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (c : pb_Cl m t) : Nat → Fin 3
  | 0 => 0
  | n + 1 => pb_gZ (pb_zc s x c n) (pb_ain s x c n)
noncomputable def pb_colC {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) : pb_Core m t → Fin 3
  | Sum.inl i => if x i then 2 else 1
  | Sum.inr (Sum.inl (v, j)) => pb_cW s x v j.val
  | Sum.inr (Sum.inr (Sum.inl (c, k))) => pb_gX (pb_zc s x c k.val) (pb_ain s x c k.val)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, k)))) => pb_gY (pb_zc s x c k.val) (pb_ain s x c k.val)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, k)))))) => pb_zc s x c k.val
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))) =>
      if pb_zc s x c (pb_N m t) = 0 then 1 else 0
noncomputable def pb_col {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) : pb_HV m t → Fin 3
  | Sum.inl a => pb_colC s x a
  | Sum.inr (a, b) => if pb_colC s x a = pb_pc b then 0 else pb_pc b
noncomputable def pb_colS {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) : pb_HS m t → Fin 3 :=
  Sum.elim s (pb_col s x)
theorem pb_gad1 : ∀ a b : Fin 3, pb_gX a b ≠ a ∧ pb_gY a b ≠ b ∧ pb_gX a b ≠ pb_gY a b ∧
    pb_gZ a b ≠ pb_gX a b ∧ pb_gZ a b ≠ pb_gY a b ∧ (pb_gZ a b ≠ 0 ↔ (a ≠ 0 ∨ b ≠ 0)) := by
  decide
theorem pb_gad2 : ∀ a b X Y Z : Fin 3, X ≠ a → Y ≠ b → X ≠ Y → Z ≠ X → Z ≠ Y → a = 0 → b = 0 → Z = 0 := by
  decide
theorem pb_pinc : ∀ (a : Fin 3) (b : Bool), a ≠ (if a = pb_pc b then 0 else pb_pc b) := by
  decide
@[simp] theorem pb_colS_hc {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (a : pb_Core m t) :
    pb_colS s x (pb_hc a) = pb_colC s x a := rfl
@[simp] theorem pb_colS_hp {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (a : pb_Core m t) (b : Bool) :
    pb_colS s x (pb_hp a b) = if pb_colC s x a = pb_pc b then 0 else pb_pc b := rfl
@[simp] theorem pb_colS_inl {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (k : Fin t) :
    pb_colS s x (Sum.inl k) = s k := rfl
@[simp] theorem pb_col_inl {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (a : pb_Core m t) :
    pb_col s x (Sum.inl a) = pb_colC s x a := rfl
@[simp] theorem pb_col_inr {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (a : pb_Core m t) (b : Bool) :
    pb_col s x (Sum.inr (a, b)) = if pb_colC s x a = pb_pc b then 0 else pb_pc b := rfl
@[simp] theorem pb_colC_P {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (i : Fin m) :
    pb_colC s x (pb_P i) = if x i then 2 else 1 := rfl
@[simp] theorem pb_colC_W {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) v j :
    pb_colC s x (pb_W v j) = pb_cW s x v j.val := rfl
@[simp] theorem pb_colC_X {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) c k :
    pb_colC s x (pb_X c k) = pb_gX (pb_zc s x c k.val) (pb_ain s x c k.val) := rfl
@[simp] theorem pb_colC_Y {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) c k :
    pb_colC s x (pb_Y c k) = pb_gY (pb_zc s x c k.val) (pb_ain s x c k.val) := rfl
@[simp] theorem pb_colC_O {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) c k :
    pb_colC s x (pb_O c k) = 0 := rfl
@[simp] theorem pb_colC_Z {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) c k :
    pb_colC s x (pb_Z c k) = pb_zc s x c k.val := rfl
@[simp] theorem pb_colC_E {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) c :
    pb_colC s x (pb_E c) = if pb_zc s x c (pb_N m t) = 0 then 1 else 0 := rfl
theorem pb_zc_succ {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) c n :
    pb_zc s x c (n + 1) = pb_gZ (pb_zc s x c n) (pb_ain s x c n) := rfl
theorem pb_T_ne {m t : Nat} (v : pb_Var m t) : pb_T v ≠ 0 := by
  unfold pb_T; split <;> decide
theorem pb_cW_succ {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (v : pb_Var m t) (j : Nat) :
    pb_cW s x v (j + 1) ≠ pb_cW s x v j := by
  have hT := pb_T_ne v
  unfold pb_cW
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have h' : (j + 1) % 2 = 1 := by omega
    cases pb_bb s x v <;> simp [h, h', hT, hT.symm]
  · have h' : (j + 1) % 2 = 0 := by omega
    cases pb_bb s x v <;> simp [h, h', hT, hT.symm]
theorem pb_tp_val {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) :
    (pb_tp c k).val = 2 * (pb_e m t (c, k)).val + (pb_dec m t k).2.toNat := rfl
theorem pb_tp_div {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) :
    (pb_tp c k).val / 2 = (pb_e m t (c, k)).val := by
  have h2 := Bool.toNat_le (pb_dec m t k).2
  rw [pb_tp_val]; omega
theorem pb_tp_mod {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) :
    (pb_tp c k).val % 2 = (pb_dec m t k).2.toNat := by
  have h2 := Bool.toNat_le (pb_dec m t k).2
  rw [pb_tp_val]; omega
theorem pb_tap_mem {m t : Nat} (c : pb_Cl m t) (k : Fin (pb_N m t)) (hp : pb_present c k = true) :
    pb_hc (pb_Y c k) ∈ pb_tap (pb_dec m t k).1 (pb_tp c k) := by
  have hd := pb_tp_div c k
  have hm := pb_tp_mod c k
  have hlt : (pb_tp c k).val / 2 < pb_M m t := by rw [hd]; exact (pb_e m t (c, k)).isLt
  have he : (pb_e m t).symm ⟨(pb_tp c k).val / 2, hlt⟩ = (c, k) := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hd
  unfold pb_tap
  rw [dif_pos hlt]
  simp only [he]
  simp [hp, hm]
theorem pb_tap_inv {m t : Nat} (v : pb_Var m t) (j : Fin (pb_L m t)) (w : pb_HS m t) (hw : w ∈ pb_tap v j) :
    ∃ c k, w = pb_hc (pb_Y c k) ∧ pb_present c k = true ∧ (pb_dec m t k).1 = v ∧ pb_tp c k = j := by
  unfold pb_tap at hw
  split_ifs at hw with h1 h2
  · simp only [List.mem_singleton] at hw
    refine ⟨_, _, hw, h2.1, h2.2.1, ?_⟩
    apply Fin.ext
    rw [pb_tp_val, Prod.mk.eta, Equiv.apply_symm_apply]
    have := h2.2.2
    simp only [Fin.val_mk]
    omega
  · simp at hw
  · simp at hw
theorem pb_ain_eq {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (c : pb_Cl m t) (k : Fin (pb_N m t)) :
    pb_ain s x c k.val = if pb_present c k = true then pb_cW s x (pb_dec m t k).1 (pb_tp c k).val else 0 := by
  unfold pb_ain; rw [dif_pos k.isLt]
theorem pb_zc_ne {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (c : pb_Cl m t) :
    ∀ n (k : Fin (pb_N m t)), k.val < n → pb_ain s x c k.val ≠ 0 → pb_zc s x c n ≠ 0 := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk ha
    rw [pb_zc_succ]
    refine ((pb_gad1 _ _).2.2.2.2.2).2 ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact Or.inl (ih k h ha)
    · exact Or.inr (h ▸ ha)
theorem pb_base_u {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (i : Fin m) :
    pb_cW s x (Sum.inl i) 0 ≠ (if x i then 2 else 1) := by
  cases h : x i <;> simp [pb_cW, pb_bb, pb_T, pb_pinB, h]
theorem pb_base_p {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (k : Fin t) :
    pb_cW s x (Sum.inr (Sum.inl k)) 0 ≠ s k := by
  have : s k = 0 ∨ s k = 1 ∨ s k = 2 := by omega
  rcases this with h | h | h <;> simp [pb_cW, pb_bb, pb_T, pb_pinB, h]
theorem pb_base_q {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (k : Fin t) :
    pb_cW s x (Sum.inr (Sum.inr k)) 0 ≠ s k := by
  have : s k = 0 ∨ s k = 1 ∨ s k = 2 := by omega
  rcases this with h | h | h <;> simp [pb_cW, pb_bb, pb_T, pb_pinB, h]
theorem pb_comp1 {m t : Nat} (act : pb_Cl m t → Bool) (s : Fin t → Fin 3) (x : Fin m → Bool) :
    ∀ a w, w ∈ pb_nb act a → pb_col s x a ≠ pb_colS s x w := by
  rintro (a | ⟨a, b⟩) w hw
  · rcases a with i | ⟨v, j⟩ | ⟨c, k⟩ | ⟨c, k⟩ | ⟨c, k⟩ | ⟨c, k⟩ | c
    · simp only [pb_nb, pb_nbC, List.mem_singleton] at hw
      subst hw
      simp only [pb_col_inl, pb_colS_hc, pb_colC_W]
      show pb_colC s x (pb_P i) ≠ _
      simp only [pb_colC_P]
      exact (pb_base_u s x i).symm
    · simp only [pb_nb, pb_nbC, List.mem_cons, List.mem_append] at hw
      rcases hw with hw | hw | hw | hw
      · subst hw
        simp only [pb_col_inl, pb_colS_hp]
        exact pb_pinc _ _
      · split_ifs at hw with h0
        · simp only [List.mem_singleton] at hw
          subst hw
          simp only [pb_col_inl]
          show pb_colC s x (pb_W v j) ≠ _
          simp only [pb_colC_W, h0]
          rcases v with i | k | k
          · simp only [pb_ext, pb_colS_hc, pb_colC_P]
            exact pb_base_u s x i
          · simp only [pb_ext, pb_colS_inl]
            exact pb_base_p s x k
          · simp only [pb_ext, pb_colS_inl]
            exact pb_base_q s x k
        · simp only [List.mem_singleton] at hw
          subst hw
          simp only [pb_col_inl, pb_colS_hc]
          show pb_colC s x (pb_W v j) ≠ pb_colC s x (pb_W v _)
          simp only [pb_colC_W]
          have e : j.val = (j.val - 1) + 1 := by omega
          rw [e]
          exact pb_cW_succ s x v _
      · split_ifs at hw with h0
        · simp only [List.mem_singleton] at hw
          subst hw
          simp only [pb_col_inl, pb_colS_hc]
          show pb_colC s x (pb_W v j) ≠ pb_colC s x (pb_W v _)
          simp only [pb_colC_W]
          exact (pb_cW_succ s x v _).symm
        · simp at hw
      · obtain ⟨c, k, rfl, hp, hv, hj⟩ := pb_tap_inv v j w hw
        simp only [pb_col_inl, pb_colS_hc]
        show pb_colC s x (pb_W v j) ≠ _
        simp only [pb_colC_W, pb_colC_Y, pb_ain_eq, hp, if_true, hv, hj]
        exact (pb_gad1 _ _).2.1.symm
    · simp only [pb_nb, pb_nbC, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [pb_col_inl]
      show pb_colC s x (pb_X c k) ≠ _
      rcases hw with rfl | rfl | rfl
      · simp only [pb_colS_hc, pb_colC_X, pb_colC_Z, Fin.coe_castSucc]
        exact (pb_gad1 _ _).1
      · simp only [pb_colS_hc, pb_colC_X, pb_colC_Y]
        exact (pb_gad1 _ _).2.2.1
      · simp only [pb_colS_hc, pb_colC_X, pb_colC_Z, Fin.val_succ, pb_zc_succ]
        exact (pb_gad1 _ _).2.2.2.1.symm
    · simp only [pb_nb, pb_nbC, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [pb_col_inl]
      show pb_colC s x (pb_Y c k) ≠ _
      rcases hw with rfl | rfl | rfl
      · unfold pb_inp pb_inc
        split_ifs with hp
        · simp only [pb_colS_hc, pb_colC_Y, pb_colC_W]
          have := (pb_gad1 (pb_zc s x c k.val) (pb_ain s x c k.val)).2.1
          rw [pb_ain_eq, if_pos hp] at this ⊢
          exact this
        · simp only [pb_colS_hc, pb_colC_Y, pb_colC_O]
          have := (pb_gad1 (pb_zc s x c k.val) (pb_ain s x c k.val)).2.1
          rw [pb_ain_eq, if_neg hp] at this ⊢
          exact this
      · simp only [pb_colS_hc, pb_colC_X, pb_colC_Y]
        exact (pb_gad1 _ _).2.2.1.symm
      · simp only [pb_colS_hc, pb_colC_Y, pb_colC_Z, Fin.val_succ, pb_zc_succ]
        exact (pb_gad1 _ _).2.2.2.2.1.symm
    · simp only [pb_nb, pb_nbC, List.mem_cons] at hw
      simp only [pb_col_inl]
      rcases hw with rfl | rfl | hw
      · simp only [pb_colS_hp]; exact pb_pinc _ _
      · simp only [pb_colS_hp]; exact pb_pinc _ _
      · split_ifs at hw with hp
        · simp at hw
        · simp only [List.mem_singleton] at hw
          subst hw
          show pb_colC s x (pb_O c k) ≠ _
          simp only [pb_colS_hc, pb_colC_Y, pb_colC_O]
          have := (pb_gad1 (pb_zc s x c k.val) (pb_ain s x c k.val)).2.1
          rw [pb_ain_eq, if_neg hp] at this ⊢
          exact this.symm
    · simp only [pb_nb, pb_nbC, List.mem_append] at hw
      simp only [pb_col_inl]
      show pb_colC s x (pb_Z c k) ≠ _
      rcases hw with hw | hw
      · split_ifs at hw with h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp only [pb_colS_hp]; exact pb_pinc _ _
          · simp only [pb_colS_hp]; exact pb_pinc _ _
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          have e : k.val = (k.val - 1) + 1 := by omega
          rcases hw with rfl | rfl
          · simp only [pb_colS_hc, pb_colC_X, pb_colC_Z]
            rw [e, pb_zc_succ]
            exact (pb_gad1 _ _).2.2.2.1
          · simp only [pb_colS_hc, pb_colC_Y, pb_colC_Z]
            rw [e, pb_zc_succ]
            exact (pb_gad1 _ _).2.2.2.2.1
      · split_ifs at hw with h0
        · simp only [List.mem_singleton] at hw
          subst hw
          simp only [pb_colS_hc, pb_colC_X, pb_colC_Z]
          exact (pb_gad1 _ _).1.symm
        · simp only [List.mem_singleton] at hw
          subst hw
          have e : k.val = pb_N m t := by have := k.isLt; omega
          simp only [pb_colS_hc, pb_colC_Z, pb_colC_E, e]
          split_ifs with h
          · rw [h]; decide
          · exact h
    · simp only [pb_nb, pb_nbC, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [pb_col_inl]
      show pb_colC s x (pb_E c) ≠ _
      rcases hw with rfl | rfl | rfl
      · simp only [pb_colS_hp]; exact pb_pinc _ _
      · simp only [pb_colS_hp]; exact pb_pinc _ _
      · simp only [pb_colS_hc, pb_colC_Z, pb_colC_E, Fin.val_last]
        split_ifs with h
        · rw [h]; decide
        · exact Ne.symm h
  · simp only [pb_nb] at hw
    split_ifs at hw with hp
    · simp only [List.mem_singleton] at hw
      subst hw
      simp only [pb_col_inr, pb_colS_hc]
      exact (pb_pinc _ _).symm
    · simp at hw
theorem pb_slot {m t : Nat} (s : Fin t → Fin 3) (x : Fin m → Bool) (c : pb_Cl m t) (v : pb_Var m t) (b : Bool)
    (hp : pb_pres c (v, b) = true) (hb : xor (pb_bb s x v) b = true) : pb_zc s x c (pb_N m t) ≠ 0 := by
  have hk : pb_dec m t ((pb_dec m t).symm (v, b)) = (v, b) := Equiv.apply_symm_apply _ _
  apply pb_zc_ne s x c (pb_N m t) ((pb_dec m t).symm (v, b)) ((pb_dec m t).symm (v, b)).isLt
  have hp' : pb_present c ((pb_dec m t).symm (v, b)) = true := by
    unfold pb_present; rw [hk]; exact hp
  rw [pb_ain_eq, if_pos hp']
  unfold pb_cW
  rw [pb_tp_mod, hk]
  have hT := pb_T_ne v
  revert hb
  cases b <;> cases pb_bb s x v <;> simp [hT]
theorem pb_comp2 {m t : Nat} (act : pb_Cl m t → Bool) (s : Fin t → Fin 3) (x : Fin m → Bool)
    (hQ : ∀ c, act c = true → (∃ k, s k ≠ c.1 k) ∨ (∃ i, x i = true ∧ c.2 i = false)) :
    ∀ a b, pb_pinned act a b = true → pb_colC s x a ≠ pb_pc b := by
  intro a b hab
  rcases a with i | ⟨v, j⟩ | ⟨c, k⟩ | ⟨c, k⟩ | ⟨c, k⟩ | ⟨c, k⟩ | c
  · simp [pb_pinned] at hab
  · simp only [pb_pinned, decide_eq_true_eq] at hab
    subst hab
    show pb_cW s x v j.val ≠ _
    unfold pb_cW
    split_ifs <;> rcases v with _ | _ | _ <;> simp [pb_T, pb_pinB, pb_pc]
  · simp [pb_pinned] at hab
  · simp [pb_pinned] at hab
  · show (0 : Fin 3) ≠ _
    cases b <;> decide
  · simp only [pb_pinned, decide_eq_true_eq] at hab
    show pb_zc s x c k.val ≠ _
    rw [hab]
    show (0 : Fin 3) ≠ pb_pc b
    cases b <;> decide
  · simp only [pb_pinned] at hab
    show (if pb_zc s x c (pb_N m t) = 0 then 1 else 0) ≠ _
    have hz : pb_zc s x c (pb_N m t) ≠ 0 := by
      rcases hQ c hab with ⟨k, hk⟩ | ⟨i, hi, hz⟩
      · have : c.1 k = 0 ∨ c.1 k = 1 ∨ c.1 k = 2 := by omega
        rcases this with h | h | h
        · have : s k = 1 ∨ s k = 2 := by rw [h] at hk; omega
          rcases this with h' | h'
          · exact pb_slot s x c (Sum.inr (Sum.inl k)) true (by simp [pb_pres, h]) (by simp [pb_bb, h'])
          · exact pb_slot s x c (Sum.inr (Sum.inr k)) true (by simp [pb_pres, h]) (by simp [pb_bb, h'])
        · exact pb_slot s x c (Sum.inr (Sum.inl k)) false (by simp [pb_pres, h])
            (by simp [pb_bb]; rw [h] at hk; exact hk)
        · exact pb_slot s x c (Sum.inr (Sum.inr k)) false (by simp [pb_pres, h])
            (by simp [pb_bb]; rw [h] at hk; exact hk)
      · exact pb_slot s x c (Sum.inl i) false (by simp [pb_pres, hz]) (by simp [pb_bb, hi])
    rw [if_neg hz]
    cases b <;> decide
theorem pb_flip : ∀ p a b : Fin 3, p ≠ 0 → a ≠ p → b ≠ p → a ≠ b → decide (b ≠ 0) = !decide (a ≠ 0) := by
  decide
theorem pb_three : ∀ a : Fin 3, a ≠ 0 → a ≠ 1 → a ≠ 2 → False := by decide
section snd
variable {m t : Nat} (act : pb_Cl m t → Bool) (s : Fin t → Fin 3) (x : Fin m → Bool) (cc : pb_HV m t → Fin 3)
  (hE : ∀ a b : pb_HV m t, Sum.inr b ∈ pb_nb act a → Sum.inr a ∈ pb_nb act b → a ≠ b → cc a ≠ cc b)
  (hfix : ∀ a b, pb_pinned act a b = true → cc (Sum.inr (a, b)) = pb_pc b)
include hE hfix in
theorem pb_spin (a : pb_Core m t) (b : Bool) (h1 : pb_pinned act a b = true) (h2 : pb_hp a b ∈ pb_nbC a) :
    cc (Sum.inl a) ≠ pb_pc b := by
  rw [← hfix a b h1]
  apply hE (Sum.inl a) (Sum.inr (a, b)) h2
  · simp [pb_nb, h1]
  · simp
include hE in
theorem pb_sedge (a b : pb_Core m t) (h1 : pb_hc b ∈ pb_nbC a) (h2 : pb_hc a ∈ pb_nbC b) (h3 : a ≠ b) :
    cc (Sum.inl a) ≠ cc (Sum.inl b) :=
  hE (Sum.inl a) (Sum.inl b) h1 h2 (by simpa using h3)
include hE hfix in
theorem pb_schain (v : pb_Var m t) : ∀ n (h : n < pb_L m t),
    decide (cc (Sum.inl (pb_W v ⟨n, h⟩)) ≠ 0) =
      xor (decide (cc (Sum.inl (pb_W v ⟨0, Nat.succ_pos _⟩)) ≠ 0)) (decide (n % 2 = 1)) := by
  intro n
  induction n with
  | zero => intro h; simp
  | succ n ih =>
    intro h
    have h' : n < pb_L m t := by omega
    have p1 := pb_spin act cc hE hfix (pb_W v ⟨n, h'⟩) (pb_pinB v) (by simp [pb_pinned])
      (by simp [pb_nbC])
    have p2 := pb_spin act cc hE hfix (pb_W v ⟨n + 1, h⟩) (pb_pinB v) (by simp [pb_pinned])
      (by simp [pb_nbC])
    have hne := pb_sedge act cc hE (pb_W v ⟨n, h'⟩) (pb_W v ⟨n + 1, h⟩)
      (by simp [pb_nbC, h]) (by simp [pb_nbC]) (by simp)
    have hp0 : pb_pc (pb_pinB v) ≠ 0 := by cases pb_pinB v <;> decide
    rw [pb_flip _ _ _ hp0 p1 p2 hne, ih h']
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · have hm' : (n + 1) % 2 = 1 := by omega
      simp [hm, hm']
    · have hm' : (n + 1) % 2 = 0 := by omega
      simp [hm, hm']
theorem pb_xf (P : Prop) [Decidable P] (h : true = xor (decide P) (decide (Bool.toNat false = 1))) : P := by
  by_cases hP : P <;> simp_all
theorem pb_xt (P : Prop) [Decidable P] (h : true = xor (decide P) (decide (Bool.toNat true = 1))) : ¬P := by
  by_cases hP : P <;> simp_all
include hE hfix in
theorem pb_sound
    (hσp : ∀ k, cc (Sum.inl (pb_W (Sum.inr (Sum.inl k)) ⟨0, Nat.succ_pos _⟩)) ≠ s k)
    (hσq : ∀ k, cc (Sum.inl (pb_W (Sum.inr (Sum.inr k)) ⟨0, Nat.succ_pos _⟩)) ≠ s k)
    (hport : ∀ i, x i = false → cc (Sum.inl (pb_P i)) = 1) : act (s, x) = false := by
  by_contra hact
  have hact' : act (s, x) = true := by simpa using hact
  have hE1 := pb_spin act cc hE hfix (pb_E (s, x)) false (by simp [pb_pinned, hact']) (by simp [pb_nbC])
  have hE2 := pb_spin act cc hE hfix (pb_E (s, x)) true (by simp [pb_pinned, hact']) (by simp [pb_nbC])
  have hE0 : cc (Sum.inl (pb_E (s, x))) = 0 := by
    by_contra h; exact pb_three _ h hE1 hE2
  have hZl : cc (Sum.inl (pb_Z (s, x) (Fin.last _))) ≠ 0 := by
    rw [← hE0]
    exact pb_sedge act cc hE _ _ (by simp [pb_nbC]) (by simp [pb_nbC]) (by simp)
  have hZ1 := pb_spin act cc hE hfix (pb_Z (s, x) ⟨0, Nat.succ_pos _⟩) false (by simp [pb_pinned])
    (by simp [pb_nbC])
  have hZ2 := pb_spin act cc hE hfix (pb_Z (s, x) ⟨0, Nat.succ_pos _⟩) true (by simp [pb_pinned])
    (by simp [pb_nbC])
  have hZ0 : cc (Sum.inl (pb_Z (s, x) ⟨0, Nat.succ_pos _⟩)) = 0 := by
    by_contra h; exact pb_three _ h hZ1 hZ2
  have step : ∀ k : Fin (pb_N m t), cc (Sum.inl (pb_Z (s, x) k.castSucc)) = 0 →
      cc (Sum.inl (pb_inc (s, x) k)) = 0 → cc (Sum.inl (pb_Z (s, x) k.succ)) = 0 := by
    intro k h1 h2
    have hin : pb_hc (pb_Y (s, x) k) ∈ pb_nbC (pb_inc (s, x) k) := by
      unfold pb_inc
      split_ifs with hp
      · simp only [pb_nbC]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (pb_tap_mem _ k hp)))
      · simp [pb_nbC, hp]
    have hne : pb_Y (s, x) k ≠ pb_inc (s, x) k := by
      unfold pb_inc; split_ifs <;> simp
    apply pb_gad2 (cc (Sum.inl (pb_Z (s, x) k.castSucc))) (cc (Sum.inl (pb_inc (s, x) k)))
      (cc (Sum.inl (pb_X (s, x) k))) (cc (Sum.inl (pb_Y (s, x) k))) _ ?_ ?_ ?_ ?_ ?_ h1 h2
    · exact pb_sedge act cc hE _ _ (by simp [pb_nbC]) (by simp [pb_nbC, k.isLt]) (by simp)
    · exact pb_sedge act cc hE _ _ (by simp [pb_nbC, pb_inp]) hin hne
    · exact pb_sedge act cc hE _ _ (by simp [pb_nbC]) (by simp [pb_nbC]) (by simp)
    · exact pb_sedge act cc hE _ _ (by simp [pb_nbC]) (by simp [pb_nbC]) (by simp)
    · exact pb_sedge act cc hE _ _ (by simp [pb_nbC]) (by simp [pb_nbC]) (by simp)
  have hall : (∀ k : Fin (pb_N m t), cc (Sum.inl (pb_inc (s, x) k)) = 0) →
      ∀ n (h : n < pb_N m t + 1), cc (Sum.inl (pb_Z (s, x) ⟨n, h⟩)) = 0 := by
    intro H n
    induction n with
    | zero => intro h; exact hZ0
    | succ n ih =>
      intro h
      exact step ⟨n, by omega⟩ (ih (by omega)) (H _)
  have hex : ∃ k, cc (Sum.inl (pb_inc (s, x) k)) ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    exact hZl (hall hn (pb_N m t) (by omega))
  obtain ⟨k, hk⟩ := hex
  by_cases hp : pb_present (s, x) k = true
  · rw [pb_inc, if_pos hp] at hk
    have hch := pb_schain act cc hE hfix (pb_dec m t k).1 (pb_tp (s, x) k).val (pb_tp (s, x) k).isLt
    have hk' : decide (cc (Sum.inl (pb_W (pb_dec m t k).1
        ⟨(pb_tp (s, x) k).val, (pb_tp (s, x) k).isLt⟩)) ≠ 0) = true := decide_eq_true hk
    rw [hk', pb_tp_mod] at hch
    unfold pb_present at hp
    generalize pb_dec m t k = vb at hp hch
    rcases vb with ⟨i | k' | k', b⟩
    · cases b
      · simp only [pb_pres, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
        have h0 : cc (Sum.inl (pb_W (Sum.inl i) ⟨0, Nat.succ_pos _⟩)) ≠ 0 := pb_xf _ hch
        have e := pb_sedge act cc hE (pb_W (Sum.inl i) ⟨0, Nat.succ_pos _⟩) (pb_P i)
          (by simp [pb_nbC, pb_ext]) (by simp [pb_nbC]) (by simp)
        have p := pb_spin act cc hE hfix (pb_W (Sum.inl i) ⟨0, Nat.succ_pos _⟩) true
          (by simp [pb_pinned, pb_pinB]) (by simp [pb_nbC, pb_pinB])
        rw [hport i hp] at e
        exact pb_three _ h0 e p
      · simp [pb_pres] at hp
    · have p := pb_spin act cc hE hfix (pb_W (Sum.inr (Sum.inl k')) ⟨0, Nat.succ_pos _⟩) true
          (by simp [pb_pinned, pb_pinB]) (by simp [pb_nbC, pb_pinB])
      have q := hσp k'
      cases b
      · simp only [pb_pres, decide_eq_true_eq] at hp
        have h0 : cc (Sum.inl (pb_W (Sum.inr (Sum.inl k')) ⟨0, Nat.succ_pos _⟩)) ≠ 0 := pb_xf _ hch
        rw [hp] at q
        exact pb_three _ h0 q p
      · simp only [pb_pres, decide_eq_true_eq] at hp
        have h0 : cc (Sum.inl (pb_W (Sum.inr (Sum.inl k')) ⟨0, Nat.succ_pos _⟩)) = 0 := not_not.1 (pb_xt _ hch)
        rw [hp, h0] at q
        exact q rfl
    · have p := pb_spin act cc hE hfix (pb_W (Sum.inr (Sum.inr k')) ⟨0, Nat.succ_pos _⟩) false
          (by simp [pb_pinned, pb_pinB]) (by simp [pb_nbC, pb_pinB])
      have q := hσq k'
      cases b
      · simp only [pb_pres, decide_eq_true_eq] at hp
        have h0 : cc (Sum.inl (pb_W (Sum.inr (Sum.inr k')) ⟨0, Nat.succ_pos _⟩)) ≠ 0 := pb_xf _ hch
        rw [hp] at q
        exact pb_three _ h0 p q
      · simp only [pb_pres, decide_eq_true_eq] at hp
        have h0 : cc (Sum.inl (pb_W (Sum.inr (Sum.inr k')) ⟨0, Nat.succ_pos _⟩)) = 0 := not_not.1 (pb_xt _ hch)
        rw [hp, h0] at q
        exact q rfl
  · rw [pb_inc, if_neg hp] at hk
    have p1 := pb_spin act cc hE hfix (pb_O (s, x) k) false (by simp [pb_pinned]) (by simp [pb_nbC])
    have p2 := pb_spin act cc hE hfix (pb_O (s, x) k) true (by simp [pb_pinned]) (by simp [pb_nbC])
    exact pb_three _ hk p1 p2
end snd
theorem pb_tap_len {m t : Nat} (v : pb_Var m t) (j : Fin (pb_L m t)) : (pb_tap v j).length ≤ 1 := by
  unfold pb_tap
  split_ifs <;> simp
theorem pb_len {m t : Nat} (act : pb_Cl m t → Bool) (a : pb_HV m t) : (pb_nb act a).length ≤ 4 := by
  rcases a with (i | ⟨v, j⟩ | ⟨c, k⟩ | ⟨c, k⟩ | ⟨c, k⟩ | ⟨c, k⟩ | c) | ⟨a, b⟩
  · simp [pb_nb, pb_nbC]
  · have := pb_tap_len v j
    simp only [pb_nb, pb_nbC, List.length_cons, List.length_append]
    split_ifs <;> simp <;> omega
  · simp [pb_nb, pb_nbC]
  · simp [pb_nb, pb_nbC]
  · simp only [pb_nb, pb_nbC, List.length_cons]
    split_ifs <;> simp
  · simp only [pb_nb, pb_nbC, List.length_append]
    split_ifs <;> simp
  · simp [pb_nb, pb_nbC]
  · simp only [pb_nb]
    split_ifs <;> simp
theorem pb_pin_back {m t : Nat} (act : pb_Cl m t → Bool) (a : pb_Core m t) (b : Bool)
    (h : pb_pinned act a b = true) : pb_hp a b ∈ pb_nbC a := by
  rcases a with i | ⟨v, j⟩ | ⟨c, k⟩ | ⟨c, k⟩ | ⟨c, k⟩ | ⟨c, k⟩ | c
  · simp [pb_pinned] at h
  · simp only [pb_pinned, decide_eq_true_eq] at h
    subst h
    simp [pb_nbC]
  · simp [pb_pinned] at h
  · simp [pb_pinned] at h
  · cases b <;> simp [pb_nbC]
  · simp only [pb_pinned, decide_eq_true_eq] at h
    cases b <;> simp [pb_nbC, h]
  · cases b <;> simp [pb_nbC]
def pb_G {V : Type} (nb : V → List V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ v ∈ nb u ∧ u ∈ nb v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
theorem pb_transfer {l r t : Nat} (f : (Fin l → Bool) → (Fin r → Bool) → Bool) {V : Type} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (side : V → Bool) (port : Fin l ⊕ Fin r ↪ V)
    (fixed : V → Option (Fin 3))
    (h1 : S.card = t)
    (h2 : ∀ v ∈ S, ∃ L : List V, L.Nodup ∧ L.length = 4 ∧ ∀ w, G.Adj v w ↔ w ∈ L)
    (h3 : ∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w)
    (h4 : ∀ v w, G.Adj v w → v ∉ S → w ∉ S → side v = side w)
    (h5 : ∀ v, ∃ L : List V, L.length ≤ 4 ∧ ∀ w, G.Adj v w → w ∈ L)
    (h6 : ∃ c : V → Fin 3, ∀ v w, G.Adj v w → c v ≠ c w)
    (h7 : ∀ j, (∃ u, ∀ w, G.Adj (port j) w ↔ w = u) ∧ port j ∉ S ∧ fixed (port j) = none)
    (h8 : ∀ i, side (port (Sum.inl i)) = false) (h9 : ∀ j, side (port (Sum.inr j)) = true)
    (h10 : ∀ v a, fixed v = some a → (∃ u, ∀ w, G.Adj v w ↔ w = u) ∧ a ≠ 0)
    (h11 : ∀ x y, f x y = true ↔ ∃ c : V → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) ∧
      (∀ v a, fixed v = some a → c v = a) ∧
      (∀ i, x i = false → c (port (Sum.inl i)) = 1) ∧ ∀ j, y j = false → c (port (Sum.inr j)) = 1) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ (n : Nat) (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
      (side : Fin n → Bool) (port : (Fin l ⊕ Fin r) ↪ Fin n)
      (fixed : Fin n → Option (Fin 3)),
    let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
    let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
    S.card = t ∧ (∀ v ∈ S, deg v = 4) ∧ (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) ∧
    (∀ v w, G.Adj v w → v ∉ S → w ∉ S → side v = side w) ∧
    (∀ v, deg v ≤ 4) ∧ (∃ c, proper c) ∧
    (∀ j, deg (port j) = 1 ∧ port j ∉ S ∧ fixed (port j) = none) ∧
    (∀ i, side (port (Sum.inl i)) = false) ∧ (∀ j, side (port (Sum.inr j)) = true) ∧
    (∀ v a, fixed v = some a → deg v = 1 ∧ a ≠ 0) ∧
    ∀ x y, f x y = true ↔ ∃ c, proper c ∧ (∀ v a, fixed v = some a → c v = a) ∧
      (∀ i, x i = false → c (port (Sum.inl i)) = 1) ∧
      ∀ j, y j = false → c (port (Sum.inr j)) = 1 := by
  classical
  let e := Fintype.equivFin V
  have hle : ∀ (v : Fin (Fintype.card V)) (L : List V), (∀ w, G.Adj (e.symm v) w → w ∈ L) →
      ∀ [DecidablePred (fun w => (G.comap e.symm).Adj v w)],
      (Finset.univ.filter (fun w => (G.comap e.symm).Adj v w)).card ≤ L.length := by
    intro v L hL _
    calc _ ≤ (L.map e).toFinset.card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj] at hw
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨e.symm w, hL _ hw, by simp⟩
      _ ≤ (L.map e).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
  have heq : ∀ (v : Fin (Fintype.card V)) (L : List V), L.Nodup → (∀ w, G.Adj (e.symm v) w ↔ w ∈ L) →
      ∀ [DecidablePred (fun w => (G.comap e.symm).Adj v w)],
      (Finset.univ.filter (fun w => (G.comap e.symm).Adj v w)).card = L.length := by
    intro v L hn hL _
    have : Finset.univ.filter (fun w => (G.comap e.symm).Adj v w) = (L.map e).toFinset := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj, List.mem_toFinset,
        List.mem_map]
      constructor
      · intro hw; exact ⟨e.symm w, (hL _).1 hw, by simp⟩
      · rintro ⟨a, ha, rfl⟩; simpa using (hL a).2 ha
    rw [this, List.toFinset_card_of_nodup (hn.map e.injective), List.length_map]
  have hone : ∀ (v : Fin (Fintype.card V)) (u : V), (∀ w, G.Adj (e.symm v) w ↔ w = u) →
      ∀ [DecidablePred (fun w => (G.comap e.symm).Adj v w)],
      (Finset.univ.filter (fun w => (G.comap e.symm).Adj v w)).card = 1 := by
    intro v u hu _
    have := heq v [u] (List.nodup_singleton u) (fun w => by simp [hu w])
    simpa using this
  refine ⟨Fintype.card V, G.comap e.symm, S.map e.toEmbedding, side ∘ e.symm, port.trans e.toEmbedding,
    fixed ∘ e.symm, ?_⟩
  intro deg proper
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1]
  · intro v hv
    rw [Finset.mem_map_equiv] at hv
    obtain ⟨L, hn, hl, hL⟩ := h2 _ hv
    exact (heq v L hn hL).trans hl
  · intro v hv w hw
    rw [Finset.mem_map_equiv] at hv hw
    exact h3 _ hv _ hw
  · intro v w hvw hv hw
    rw [Finset.mem_map_equiv] at hv hw
    exact h4 _ _ hvw hv hw
  · intro v
    obtain ⟨L, hl, hL⟩ := h5 (e.symm v)
    exact (hle v L hL).trans hl
  · obtain ⟨c, hc⟩ := h6
    exact ⟨c ∘ e.symm, fun v w h => hc _ _ h⟩
  · intro j
    obtain ⟨⟨u, hu⟩, hS, hf⟩ := h7 j
    refine ⟨hone _ u ?_, ?_, ?_⟩
    · intro w; simpa using hu w
    · rw [Finset.mem_map_equiv]; simpa using hS
    · simpa using hf
  · intro i; simpa using h8 i
  · intro j; simpa using h9 j
  · intro v a hva
    obtain ⟨⟨u, hu⟩, ha⟩ := h10 _ _ hva
    exact ⟨hone v u hu, ha⟩
  · intro x y
    rw [h11 x y]
    constructor
    · rintro ⟨c, hc1, hc2, hc3, hc4⟩
      refine ⟨c ∘ e.symm, fun v w h => hc1 _ _ h, fun v a h => hc2 _ _ h, fun i h => ?_, fun j h => ?_⟩
      · simpa using hc3 i h
      · simpa using hc4 j h
    · rintro ⟨c, hc1, hc2, hc3, hc4⟩
      refine ⟨c ∘ e, fun v w h => ?_, fun v a h => ?_, fun i h => ?_, fun j h => ?_⟩
      · have := hc1 (e v) (e w) (by simpa using h); simpa using this
      · have := hc2 (e v) a (by simpa using h); simpa using this
      · simpa using hc3 i h
      · simpa using hc4 j h
abbrev pb_V (l r t : Nat) := Fin t ⊕ (pb_HV l t ⊕ pb_HV r t)
def pb_liftL {l r t : Nat} : pb_HS l t → pb_V l r t := Sum.elim Sum.inl (fun a => Sum.inr (Sum.inl a))
def pb_liftR {l r t : Nat} : pb_HS r t → pb_V l r t := Sum.elim Sum.inl (fun a => Sum.inr (Sum.inr a))
abbrev pb_bp {m t : Nat} (k : Fin t) : pb_HV m t := Sum.inl (pb_W (Sum.inr (Sum.inl k)) ⟨0, Nat.succ_pos _⟩)
abbrev pb_bq {m t : Nat} (k : Fin t) : pb_HV m t := Sum.inl (pb_W (Sum.inr (Sum.inr k)) ⟨0, Nat.succ_pos _⟩)
noncomputable def pb_fnb {l r t : Nat} (aL : pb_Cl l t → Bool) (aR : pb_Cl r t → Bool) :
    pb_V l r t → List (pb_V l r t)
  | Sum.inl k => [Sum.inr (Sum.inl (pb_bp k)), Sum.inr (Sum.inl (pb_bq k)),
      Sum.inr (Sum.inr (pb_bp k)), Sum.inr (Sum.inr (pb_bq k))]
  | Sum.inr (Sum.inl a) => (pb_nb aL a).map pb_liftL
  | Sum.inr (Sum.inr a) => (pb_nb aR a).map pb_liftR
def pb_side {l r t : Nat} : pb_V l r t → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr _) => true
def pb_hfix {m t : Nat} (act : pb_Cl m t → Bool) : pb_HV m t → Option (Fin 3)
  | Sum.inl _ => none
  | Sum.inr (a, b) => if pb_pinned act a b = true then some (pb_pc b) else none
def pb_fix {l r t : Nat} (aL : pb_Cl l t → Bool) (aR : pb_Cl r t → Bool) : pb_V l r t → Option (Fin 3)
  | Sum.inl _ => none
  | Sum.inr (Sum.inl a) => pb_hfix aL a
  | Sum.inr (Sum.inr a) => pb_hfix aR a
def pb_portf {l r t : Nat} : Fin l ⊕ Fin r → pb_V l r t
  | Sum.inl i => Sum.inr (Sum.inl (Sum.inl (pb_P i)))
  | Sum.inr j => Sum.inr (Sum.inr (Sum.inl (pb_P j)))
def pb_port {l r t : Nat} : Fin l ⊕ Fin r ↪ pb_V l r t :=
  ⟨pb_portf, by
    rintro (i | i) (j | j) h <;> simp [pb_portf] at h <;> simp [h]⟩
theorem pb_port_apply {l r t : Nat} (j : Fin l ⊕ Fin r) : (pb_port : Fin l ⊕ Fin r ↪ pb_V l r t) j = pb_portf j := rfl
noncomputable def pb_fcol {l r t : Nat} (s : Fin t → Fin 3) (x : Fin l → Bool) (y : Fin r → Bool) :
    pb_V l r t → Fin 3 :=
  Sum.elim s (Sum.elim (pb_col s x) (pb_col s y))
theorem pb_fcolL {l r t : Nat} (s : Fin t → Fin 3) (x : Fin l → Bool) (y : Fin r → Bool) (w : pb_HS l t) :
    pb_fcol s x y (pb_liftL w) = pb_colS s x w := by
  rcases w with k | a <;> rfl
theorem pb_fcolR {l r t : Nat} (s : Fin t → Fin 3) (x : Fin l → Bool) (y : Fin r → Bool) (w : pb_HS r t) :
    pb_fcol s x y (pb_liftR w) = pb_colS s y w := by
  rcases w with k | a <;> rfl
theorem pb_bp_mem {m t : Nat} (act : pb_Cl m t → Bool) (k : Fin t) :
    (Sum.inl k : pb_HS m t) ∈ pb_nb act (pb_bp k) := by
  simp [pb_nb, pb_nbC, pb_ext]
theorem pb_bq_mem {m t : Nat} (act : pb_Cl m t → Bool) (k : Fin t) :
    (Sum.inl k : pb_HS m t) ∈ pb_nb act (pb_bq k) := by
  simp [pb_nb, pb_nbC, pb_ext]
theorem pb_fproper {l r t : Nat} (aL : pb_Cl l t → Bool) (aR : pb_Cl r t → Bool) (s : Fin t → Fin 3)
    (x : Fin l → Bool) (y : Fin r → Bool) :
    ∀ v w, (pb_G (pb_fnb aL aR)).Adj v w → pb_fcol s x y v ≠ pb_fcol s x y w := by
  rintro v w ⟨-, hw, -⟩
  rcases v with k | a | a
  · simp only [pb_fnb, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (pb_comp1 aL s x _ _ (pb_bp_mem aL k)).symm
    · exact (pb_comp1 aL s x _ _ (pb_bq_mem aL k)).symm
    · exact (pb_comp1 aR s y _ _ (pb_bp_mem aR k)).symm
    · exact (pb_comp1 aR s y _ _ (pb_bq_mem aR k)).symm
  · simp only [pb_fnb, List.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [pb_fcolL]
    exact pb_comp1 aL s x a z hz
  · simp only [pb_fnb, List.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [pb_fcolR]
    exact pb_comp1 aR s y a z hz
set_option synthInstance.maxSize 1024 in
theorem pb_partB_core (l r t : Nat) (f : (Fin l → Bool) → (Fin r → Bool) → Bool)
    (hf : ∀ x x' y y', x ≤ x' → y ≤ y' → f x y = true → f x' y' = true)
    (A : Fin (3^t) → (Fin l → Bool) → Prop) (B : Fin (3^t) → (Fin r → Bool) → Prop)
    (hAB : ∀ x y, f x y = true ↔ ∃ j, A j x ∧ B j y) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ (n : Nat) (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
      (side : Fin n → Bool) (port : (Fin l ⊕ Fin r) ↪ Fin n)
      (fixed : Fin n → Option (Fin 3)),
    let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
    let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
    S.card = t ∧ (∀ v ∈ S, deg v = 4) ∧ (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) ∧
    (∀ v w, G.Adj v w → v ∉ S → w ∉ S → side v = side w) ∧
    (∀ v, deg v ≤ 4) ∧ (∃ c, proper c) ∧
    (∀ j, deg (port j) = 1 ∧ port j ∉ S ∧ fixed (port j) = none) ∧
    (∀ i, side (port (Sum.inl i)) = false) ∧ (∀ j, side (port (Sum.inr j)) = true) ∧
    (∀ v a, fixed v = some a → deg v = 1 ∧ a ≠ 0) ∧
    ∀ x y, f x y = true ↔ ∃ c, proper c ∧ (∀ v a, fixed v = some a → c v = a) ∧
      (∀ i, x i = false → c (port (Sum.inl i)) = 1) ∧
      ∀ j, y j = false → c (port (Sum.inr j)) = 1 := by
  classical
  let E : (Fin t → Fin 3) ≃ Fin (3 ^ t) := finFunctionFinEquiv
  let QL : (Fin t → Fin 3) → (Fin l → Bool) → Prop := fun s x => ∃ x', x' ≤ x ∧ A (E s) x'
  let QR : (Fin t → Fin 3) → (Fin r → Bool) → Prop := fun s y => ∃ y', y' ≤ y ∧ B (E s) y'
  let aL : pb_Cl l t → Bool := fun c => decide (¬ QL c.1 c.2)
  let aR : pb_Cl r t → Bool := fun c => decide (¬ QR c.1 c.2)
  have hQL : ∀ s x, QL s x → ∀ c, aL c = true → (∃ k, s k ≠ c.1 k) ∨ (∃ i, x i = true ∧ c.2 i = false) := by
    intro s x hq c hc
    simp only [aL, decide_eq_true_eq] at hc
    by_contra hn
    simp only [not_or, not_exists, not_not, not_and, Bool.not_eq_false] at hn
    apply hc
    have hs : c.1 = s := funext fun k => (hn.1 k).symm
    obtain ⟨x', hx', hA⟩ := hq
    refine ⟨x', le_trans hx' (fun i => ?_), hs ▸ hA⟩
    cases hxi : x i
    · simp
    · have := hn.2 i hxi; simp [this]
  have hQR : ∀ s y, QR s y → ∀ c, aR c = true → (∃ k, s k ≠ c.1 k) ∨ (∃ i, y i = true ∧ c.2 i = false) := by
    intro s y hq c hc
    simp only [aR, decide_eq_true_eq] at hc
    by_contra hn
    simp only [not_or, not_exists, not_not, not_and, Bool.not_eq_false] at hn
    apply hc
    have hs : c.1 = s := funext fun k => (hn.1 k).symm
    obtain ⟨y', hy', hB⟩ := hq
    refine ⟨y', le_trans hy' (fun i => ?_), hs ▸ hB⟩
    cases hyi : y i
    · simp
    · have := hn.2 i hyi; simp [this]
  refine pb_transfer f (pb_G (pb_fnb aL aR)) (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) pb_side pb_port
    (pb_fix aL aR) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · simp
  · intro v hv
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hv
    obtain ⟨k, rfl⟩ := hv
    refine ⟨pb_fnb aL aR (Sum.inl k), ?_, rfl, ?_⟩
    · simp [pb_fnb]
    · intro w
      constructor
      · exact fun h => h.2.1
      · intro hw
        simp only [pb_fnb, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact ⟨by simp, by simp [pb_fnb], List.mem_map.2 ⟨Sum.inl k, pb_bp_mem aL k, rfl⟩⟩
        · exact ⟨by simp, by simp [pb_fnb], List.mem_map.2 ⟨Sum.inl k, pb_bq_mem aL k, rfl⟩⟩
        · exact ⟨by simp, by simp [pb_fnb], List.mem_map.2 ⟨Sum.inl k, pb_bp_mem aR k, rfl⟩⟩
        · exact ⟨by simp, by simp [pb_fnb], List.mem_map.2 ⟨Sum.inl k, pb_bq_mem aR k, rfl⟩⟩
  · intro v hv w hw h
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hv hw
    obtain ⟨k, rfl⟩ := hv
    obtain ⟨k', rfl⟩ := hw
    have := h.2.1
    simp [pb_fnb] at this
  · intro v w h hv hw
    have h2 := h.2.1
    rcases v with k | a | a
    · simp at hv
    · simp only [pb_fnb, List.mem_map] at h2
      obtain ⟨z, -, rfl⟩ := h2
      rcases z with k | b
      · simp [pb_liftL] at hw
      · rfl
    · simp only [pb_fnb, List.mem_map] at h2
      obtain ⟨z, -, rfl⟩ := h2
      rcases z with k | b
      · simp [pb_liftR] at hw
      · rfl
  · intro v
    refine ⟨pb_fnb aL aR v, ?_, fun w h => h.2.1⟩
    rcases v with k | a | a
    · simp [pb_fnb]
    · simp only [pb_fnb, List.length_map]; exact pb_len aL a
    · simp only [pb_fnb, List.length_map]; exact pb_len aR a
  · exact ⟨pb_fcol 0 (fun _ => false) (fun _ => false), pb_fproper aL aR _ _ _⟩
  · rintro (i | i)
    · refine ⟨⟨Sum.inr (Sum.inl (Sum.inl (pb_W (Sum.inl i) ⟨0, Nat.succ_pos _⟩))), fun w => ?_⟩,
        by simp [pb_port_apply, pb_portf], rfl⟩
      constructor
      · intro h
        have h2 := h.2.1
        simpa [pb_port_apply, pb_portf, pb_fnb, pb_nb, pb_nbC, pb_liftL] using h2
      · rintro rfl
        refine ⟨by simp [pb_port_apply, pb_portf], by simp [pb_port_apply, pb_portf, pb_fnb, pb_nb, pb_nbC, pb_liftL], ?_⟩
        simp only [pb_port_apply, pb_portf, pb_fnb, pb_nb]
        exact List.mem_map.2 ⟨pb_hc (pb_P i), by simp [pb_nbC, pb_ext], rfl⟩
    · refine ⟨⟨Sum.inr (Sum.inr (Sum.inl (pb_W (Sum.inl i) ⟨0, Nat.succ_pos _⟩))), fun w => ?_⟩,
        by simp [pb_port_apply, pb_portf], rfl⟩
      constructor
      · intro h
        have h2 := h.2.1
        simpa [pb_port_apply, pb_portf, pb_fnb, pb_nb, pb_nbC, pb_liftR] using h2
      · rintro rfl
        refine ⟨by simp [pb_port_apply, pb_portf], by simp [pb_port_apply, pb_portf, pb_fnb, pb_nb, pb_nbC, pb_liftR], ?_⟩
        simp only [pb_port_apply, pb_portf, pb_fnb, pb_nb]
        exact List.mem_map.2 ⟨pb_hc (pb_P i), by simp [pb_nbC, pb_ext], rfl⟩
  · intro v a hva
    rcases v with k | (a' | ⟨a', b⟩) | (a' | ⟨a', b⟩)
    · simp [pb_fix] at hva
    · simp [pb_fix, pb_hfix] at hva
    · simp only [pb_fix, pb_hfix] at hva
      split_ifs at hva with hp
      · simp only [Option.some.injEq] at hva
        subst hva
        refine ⟨⟨Sum.inr (Sum.inl (Sum.inl a')), fun w => ?_⟩, by cases b <;> decide⟩
        constructor
        · intro h
          have h2 := h.2.1
          simpa [pb_fnb, pb_nb, hp, pb_liftL] using h2
        · rintro rfl
          refine ⟨by simp, by simp [pb_fnb, pb_nb, hp, pb_liftL], ?_⟩
          simp only [pb_fnb, pb_nb]
          exact List.mem_map.2 ⟨pb_hp a' b, pb_pin_back aL a' b hp, rfl⟩
    · simp [pb_fix, pb_hfix] at hva
    · simp only [pb_fix, pb_hfix] at hva
      split_ifs at hva with hp
      · simp only [Option.some.injEq] at hva
        subst hva
        refine ⟨⟨Sum.inr (Sum.inr (Sum.inl a')), fun w => ?_⟩, by cases b <;> decide⟩
        constructor
        · intro h
          have h2 := h.2.1
          simpa [pb_fnb, pb_nb, hp, pb_liftR] using h2
        · rintro rfl
          refine ⟨by simp, by simp [pb_fnb, pb_nb, hp, pb_liftR], ?_⟩
          simp only [pb_fnb, pb_nb]
          exact List.mem_map.2 ⟨pb_hp a' b, pb_pin_back aR a' b hp, rfl⟩
  · intro x y
    constructor
    · intro hfxy
      obtain ⟨j, hA, hB⟩ := (hAB x y).1 hfxy
      have hqL : QL (E.symm j) x := ⟨x, le_refl _, by simpa using hA⟩
      have hqR : QR (E.symm j) y := ⟨y, le_refl _, by simpa using hB⟩
      have c2L := pb_comp2 aL (E.symm j) x (hQL _ _ hqL)
      have c2R := pb_comp2 aR (E.symm j) y (hQR _ _ hqR)
      refine ⟨pb_fcol (E.symm j) x y, pb_fproper aL aR _ _ _, ?_, ?_, ?_⟩
      · intro v a hva
        rcases v with k | (a' | ⟨a', b⟩) | (a' | ⟨a', b⟩)
        · simp [pb_fix] at hva
        · simp [pb_fix, pb_hfix] at hva
        · simp only [pb_fix, pb_hfix] at hva
          split_ifs at hva with hp
          · simp only [Option.some.injEq] at hva
            subst hva
            show pb_col (E.symm j) x (Sum.inr (a', b)) = pb_pc b
            rw [pb_col_inr, if_neg (c2L a' b hp)]
        · simp [pb_fix, pb_hfix] at hva
        · simp only [pb_fix, pb_hfix] at hva
          split_ifs at hva with hp
          · simp only [Option.some.injEq] at hva
            subst hva
            show pb_col (E.symm j) y (Sum.inr (a', b)) = pb_pc b
            rw [pb_col_inr, if_neg (c2R a' b hp)]
      · intro i hi
        show pb_colC (E.symm j) x (pb_P i) = 1
        simp [hi]
      · intro i hi
        show pb_colC (E.symm j) y (pb_P i) = 1
        simp [hi]
    · rintro ⟨c, hc1, hc2, hc3, hc4⟩
      let s : Fin t → Fin 3 := fun k => c (Sum.inl k)
      have sL := pb_sound aL s x (fun a => c (Sum.inr (Sum.inl a)))
        (fun a b h1 h2 hne => hc1 _ _ ⟨by simpa using hne, List.mem_map.2 ⟨_, h1, rfl⟩,
          List.mem_map.2 ⟨_, h2, rfl⟩⟩)
        (fun a b h => hc2 (Sum.inr (Sum.inl (Sum.inr (a, b)))) (pb_pc b) (by simp [pb_fix, pb_hfix, h]))
        (fun k => (hc1 (Sum.inl k) (Sum.inr (Sum.inl (pb_bp k)))
          ⟨by simp, by simp [pb_fnb], List.mem_map.2 ⟨_, pb_bp_mem aL k, rfl⟩⟩).symm)
        (fun k => (hc1 (Sum.inl k) (Sum.inr (Sum.inl (pb_bq k)))
          ⟨by simp, by simp [pb_fnb], List.mem_map.2 ⟨_, pb_bq_mem aL k, rfl⟩⟩).symm)
        (fun i h => hc3 i h)
      have sR := pb_sound aR s y (fun a => c (Sum.inr (Sum.inr a)))
        (fun a b h1 h2 hne => hc1 _ _ ⟨by simpa using hne, List.mem_map.2 ⟨_, h1, rfl⟩,
          List.mem_map.2 ⟨_, h2, rfl⟩⟩)
        (fun a b h => hc2 (Sum.inr (Sum.inr (Sum.inr (a, b)))) (pb_pc b) (by simp [pb_fix, pb_hfix, h]))
        (fun k => (hc1 (Sum.inl k) (Sum.inr (Sum.inr (pb_bp k)))
          ⟨by simp, by simp [pb_fnb], List.mem_map.2 ⟨_, pb_bp_mem aR k, rfl⟩⟩).symm)
        (fun k => (hc1 (Sum.inl k) (Sum.inr (Sum.inr (pb_bq k)))
          ⟨by simp, by simp [pb_fnb], List.mem_map.2 ⟨_, pb_bq_mem aR k, rfl⟩⟩).symm)
        (fun i h => hc4 i h)
      simp only [aL, aR, decide_eq_false_iff_not, not_not] at sL sR
      obtain ⟨x', hx', hA⟩ := sL
      obtain ⟨y', hy', hB⟩ := sR
      exact hf x' x y' y hx' hy' ((hAB x' y').2 ⟨E s, hA, hB⟩)
theorem partB :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (l r t : Nat) (f : (Fin l → Bool) → (Fin r → Bool) → Bool),
  (∀ x x' y y', x ≤ x' → y ≤ y' → f x y = true → f x' y' = true) →
  ((∃ (A : Fin (3^t) → (Fin l → Bool) → Prop) (B : Fin (3^t) → (Fin r → Bool) → Prop),
    ∀ x y, f x y = true ↔ ∃ j, A j x ∧ B j y) →
  (∃ (n : Nat) (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
      (side : Fin n → Bool) (port : (Fin l ⊕ Fin r) ↪ Fin n)
      (fixed : Fin n → Option (Fin 3)),
    let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
    let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
    S.card = t ∧ (∀ v ∈ S, deg v = 4) ∧ (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) ∧
    (∀ v w, G.Adj v w → v ∉ S → w ∉ S → side v = side w) ∧
    (∀ v, deg v ≤ 4) ∧ (∃ c, proper c) ∧
    (∀ j, deg (port j) = 1 ∧ port j ∉ S ∧ fixed (port j) = none) ∧
    (∀ i, side (port (Sum.inl i)) = false) ∧ (∀ j, side (port (Sum.inr j)) = true) ∧
    (∀ v a, fixed v = some a → deg v = 1 ∧ a ≠ 0) ∧
    ∀ x y, f x y = true ↔ ∃ c, proper c ∧ (∀ v a, fixed v = some a → c v = a) ∧
      (∀ i, x i = false → c (port (Sum.inl i)) = 1) ∧
      ∀ j, y j = false → c (port (Sum.inr j)) = 1)) := by
  intro l r t f hf ⟨A, B, hAB⟩
  exact pb_partB_core l r t f hf A B hAB
end PEqualNP.Outside.L_pcx_501
theorem PEqualNP.Outside.L_pcx_501 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (l r t : Nat) (f : (Fin l → Bool) → (Fin r → Bool) → Bool),
  (∀ x x' y y', x ≤ x' → y ≤ y' → f x y = true → f x' y' = true) →
  ((∃ (n : Nat) (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
      (side : Fin n → Bool) (port : (Fin l ⊕ Fin r) ↪ Fin n)
      (fixed : Fin n → Option (Fin 3)),
    let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
    let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
    S.card = t ∧ (∀ v ∈ S, deg v = 4) ∧ (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) ∧
    (∀ v w, G.Adj v w → v ∉ S → w ∉ S → side v = side w) ∧
    (∀ v, deg v ≤ 4) ∧ (∃ c, proper c) ∧
    (∀ j, deg (port j) = 1 ∧ port j ∉ S ∧ fixed (port j) = none) ∧
    (∀ i, side (port (Sum.inl i)) = false) ∧ (∀ j, side (port (Sum.inr j)) = true) ∧
    (∀ v a, fixed v = some a → deg v = 1 ∧ a ≠ 0) ∧
    ∀ x y, f x y = true ↔ ∃ c, proper c ∧ (∀ v a, fixed v = some a → c v = a) ∧
      (∀ i, x i = false → c (port (Sum.inl i)) = 1) ∧
      ∀ j, y j = false → c (port (Sum.inr j)) = 1) ↔
  ∃ (A : Fin (3^t) → (Fin l → Bool) → Prop) (B : Fin (3^t) → (Fin r → Bool) → Prop),
    ∀ x y, f x y = true ↔ ∃ j, A j x ∧ B j y) :=
  fun l r t f hf => ⟨PEqualNP.Outside.L_pcx_501.partA l r t f hf, PEqualNP.Outside.L_pcx_501.partB l r t f hf⟩
