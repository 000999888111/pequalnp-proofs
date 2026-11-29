import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3039_aux

open Classical

def adjLvl (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

abbrev len (m : ℕ) : ℕ := 2 * m + 1
abbrev V (m : ℕ) : Type := Fin (len m + 1)
abbrev E (m : ℕ) : Type := V m × V m
abbrev Slot (m : ℕ) : Type := Fin m × Fin 2
abbrev LInt (m : ℕ) (s l : V m) : Type := {v : V m // v ≠ s ∧ v ≠ l}
abbrev RInt (m : ℕ) (t r : V m) : Type := {v : V m // v ≠ t ∧ v ≠ r}
abbrev Scaff (m : ℕ) (s l t r : V m) : Type :=
  (LInt m s l ≃ Slot m) × (RInt m t r ≃ Slot m)

def isPathGraph {m : ℕ} (s l t r : V m) (D : Finset (E m)) : Prop :=
  D.card = 2 * len m ∧ ∃ f : (Fin 2 × Fin (len m + 1)) ≃ (V m ⊕ V m),
    f (0, 0) = Sum.inl s ∧ f (1, 0) = Sum.inl l ∧
    ((f (0, Fin.last (len m)) = Sum.inr t ∧ f (1, Fin.last (len m)) = Sum.inr r) ∨
     (f (0, Fin.last (len m)) = Sum.inr r ∧ f (1, Fin.last (len m)) = Sum.inr t)) ∧
    ∀ (j : Fin 2) (i : Fin (len m)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)

def isGood {m : ℕ} (s t : V m) (D : Finset (E m)) : Prop :=
  ∃ (c p : Fin 3) (left right : V m → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

def uLevel {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) :
    V m ⊕ V m → Fin (len m + 1) × Fin 2 :=
  Sum.elim
    (fun x =>
      if hx1 : x = s then (0, 0)
      else if hx2 : x = l then (0, 1)
      else let p := U.1 ⟨x, hx1, hx2⟩
           (⟨2 * p.1.val + 2, by have := p.1.isLt; unfold len; omega⟩, p.2))
    (fun y =>
      if hy1 : y = t then (Fin.last (len m), 0)
      else if hy2 : y = r then (Fin.last (len m), 1)
      else let p := U.2 ⟨y, hy1, hy2⟩
           (⟨2 * p.1.val + 1, by have := p.1.isLt; unfold len; omega⟩, p.2))

def leftAt {m : ℕ} {s l t r : V m} (U : Scaff m s l t r)
    (k : Fin (len m + 1)) (hk : k.val % 2 = 0) (a : Fin 2) : V m :=
  if hk0 : k.val = 0 then
    if a = 0 then s else l
  else
    (U.1.symm (⟨k.val / 2 - 1, by have := k.isLt; unfold len at *; omega⟩, a)).val

def rightAt {m : ℕ} {s l t r : V m} (U : Scaff m s l t r)
    (k : Fin (len m + 1)) (hk : k.val % 2 = 1) (b : Fin 2) : V m :=
  if hkl : k.val = len m then
    if b = 0 then t else r
  else
    (U.2.symm (⟨k.val / 2, by have := k.isLt; unfold len at *; omega⟩, b)).val

def uVert {m : ℕ} {s l t r : V m} (U : Scaff m s l t r)
    (p : Fin (len m + 1) × Fin 2) : V m ⊕ V m :=
  if h : p.1.val % 2 = 0 then Sum.inl (leftAt U p.1 h p.2)
  else Sum.inr (rightAt U p.1 (by omega) p.2)

lemma uLevel_inl_even {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) (x : V m) :
    (uLevel U (Sum.inl x)).1.val % 2 = 0 := by
  unfold uLevel
  simp only [Sum.elim_inl]
  split_ifs <;> simp

lemma uLevel_inr_odd {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) (y : V m) :
    (uLevel U (Sum.inr y)).1.val % 2 = 1 := by
  unfold uLevel
  simp only [Sum.elim_inr]
  split_ifs <;> simp [len] <;> omega

lemma uVert_uLevel {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) (v : V m ⊕ V m) :
    uVert U (uLevel U v) = v := by
  cases v with
  | inl x =>
    unfold uLevel uVert leftAt
    simp only [Sum.elim_inl]
    by_cases hx1 : x = s
    · subst hx1; simp
    · by_cases hx2 : x = l
      · subst hx2; simp [hx1]
      · simp only [hx1, hx2, ↓reduceDIte]
        have hev : (2 * (U.1 ⟨x, hx1, hx2⟩).1.val + 2) % 2 = 0 := by omega
        have hnz : 2 * (U.1 ⟨x, hx1, hx2⟩).1.val + 2 ≠ 0 := by omega
        simp only [hev, ↓reduceDIte, hnz]
        have hq : (⟨(2 * (U.1 ⟨x, hx1, hx2⟩).1.val + 2) / 2 - 1, by
            have := (U.1 ⟨x, hx1, hx2⟩).1.isLt; omega⟩ : Fin m) = (U.1 ⟨x, hx1, hx2⟩).1 := by
          ext; simp
        rw [hq]
        have hpair : ((U.1 ⟨x, hx1, hx2⟩).1, (U.1 ⟨x, hx1, hx2⟩).2) = U.1 ⟨x, hx1, hx2⟩ := rfl
        rw [hpair, Equiv.symm_apply_apply]
  | inr y =>
    unfold uLevel uVert rightAt
    simp only [Sum.elim_inr]
    by_cases hy1 : y = t
    · subst hy1; simp
    · by_cases hy2 : y = r
      · subst hy2; simp [hy1]
      · simp only [hy1, hy2, ↓reduceDIte]
        have hodd : ¬ (2 * (U.2 ⟨y, hy1, hy2⟩).1.val + 1) % 2 = 0 := by omega
        have hnl : 2 * (U.2 ⟨y, hy1, hy2⟩).1.val + 1 ≠ len m := by
          have := (U.2 ⟨y, hy1, hy2⟩).1.isLt; unfold len; omega
        simp only [hodd, ↓reduceDIte, hnl]
        have hq : (⟨(2 * (U.2 ⟨y, hy1, hy2⟩).1.val + 1) / 2, by
            have := (U.2 ⟨y, hy1, hy2⟩).1.isLt; omega⟩ : Fin m) = (U.2 ⟨y, hy1, hy2⟩).1 := by
          ext; simp; omega
        rw [hq]
        have hpair : ((U.2 ⟨y, hy1, hy2⟩).1, (U.2 ⟨y, hy1, hy2⟩).2) = U.2 ⟨y, hy1, hy2⟩ := rfl
        rw [hpair, Equiv.symm_apply_apply]

lemma uLevel_inl_int {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) (x : LInt m s l) :
    uLevel U (Sum.inl x.val) =
      (⟨2 * (U.1 x).1.val + 2, by have := (U.1 x).1.isLt; unfold len; omega⟩, (U.1 x).2) := by
  unfold uLevel
  simp only [Sum.elim_inl, x.property.1, x.property.2, ↓reduceDIte]

lemma uLevel_inr_int {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) (y : RInt m t r) :
    uLevel U (Sum.inr y.val) =
      (⟨2 * (U.2 y).1.val + 1, by have := (U.2 y).1.isLt; unfold len; omega⟩, (U.2 y).2) := by
  unfold uLevel
  simp only [Sum.elim_inr, y.property.1, y.property.2, ↓reduceDIte]

lemma uLevel_uVert {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) (p : Fin (len m + 1) × Fin 2) :
    uLevel U (uVert U p) = p := by
  rcases p with ⟨k, j⟩
  unfold uVert leftAt rightAt
  by_cases hke : k.val % 2 = 0
  · simp only [hke, ↓reduceDIte]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte]
      have hk_eq : k = 0 := Fin.ext hk0
      fin_cases j
      · simp [uLevel, hk_eq]
      · simp [uLevel, hk_eq, hsl.symm]
    · simp only [hk0, ↓reduceDIte]
      rw [uLevel_inl_int]
      ext
      · dsimp only
        rw [Equiv.apply_symm_apply]
        dsimp only; omega
      · dsimp only
        rw [Equiv.apply_symm_apply]
  · simp only [hke, ↓reduceDIte]
    by_cases hkl : k.val = len m
    · simp only [hkl, ↓reduceDIte]
      have hk_eq : k = Fin.last (len m) := Fin.ext hkl
      fin_cases j
      · simp [uLevel, hk_eq]
      · simp [uLevel, hk_eq, htr.symm]
    · simp only [hkl, ↓reduceDIte]
      rw [uLevel_inr_int]
      ext
      · dsimp only
        rw [Equiv.apply_symm_apply]
        dsimp only; omega
      · dsimp only
        rw [Equiv.apply_symm_apply]

def uEquiv {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) : (V m ⊕ V m) ≃ Fin (len m + 1) × Fin 2 where
  toFun := uLevel U
  invFun := uVert U
  left_inv := uVert_uLevel U
  right_inv := uLevel_uVert hsl htr U

-- Nonemptiness of Scaff

lemma card_LInt {m : ℕ} {s l : V m} (hsl : s ≠ l) :
    Fintype.card (LInt m s l) = 2 * m := by
  have heq : (Finset.univ.filter (fun v : V m => v ≠ s ∧ v ≠ l)) =
      (Finset.univ.erase s).erase l := by
    ext v; simp [and_comm]
  rw [Fintype.card_subtype, heq]
  have hl : l ∈ (Finset.univ : Finset (V m)).erase s := by
    simp [hsl.symm]
  rw [Finset.card_erase_of_mem hl, Finset.card_erase_of_mem (Finset.mem_univ s),
    Finset.card_univ, Fintype.card_fin]
  unfold len; omega

lemma card_RInt {m : ℕ} {t r : V m} (htr : t ≠ r) :
    Fintype.card (RInt m t r) = 2 * m :=
  card_LInt htr

lemma card_Slot (m : ℕ) : Fintype.card (Slot m) = 2 * m := by
  simp [Slot, Nat.mul_comm]

lemma card_Scaff_pos {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r) :
    0 < Fintype.card (Scaff m s l t r) := by
  have hL : Nonempty (LInt m s l ≃ Slot m) :=
    Fintype.card_eq.1 (by rw [card_LInt hsl, card_Slot])
  have hR : Nonempty (RInt m t r ≃ Slot m) :=
    Fintype.card_eq.1 (by rw [card_RInt htr, card_Slot])
  rcases hL with ⟨eL⟩
  rcases hR with ⟨eR⟩
  exact Fintype.card_pos_iff.2 ⟨(eL, eR)⟩

-- Gap edges and graphOf

def gapEdge {m : ℕ} {s l t r : V m} (U : Scaff m s l t r)
    (i : Fin (len m)) (a b : Fin 2) : E m :=
  if h : i.val % 2 = 0 then
    (leftAt U i.castSucc h a, rightAt U i.succ (by simp; omega) b)
  else
    (leftAt U i.succ (by simp; omega) b, rightAt U i.castSucc (by simp; omega) a)

lemma gapEdge_spec {m : ℕ} {s l t r : V m} (U : Scaff m s l t r)
    (i : Fin (len m)) (a b : Fin 2) :
    (uVert U (i.castSucc, a) = Sum.inl (gapEdge U i a b).1 ∧
     uVert U (i.succ, b) = Sum.inr (gapEdge U i a b).2) ∨
    (uVert U (i.castSucc, a) = Sum.inr (gapEdge U i a b).2 ∧
     uVert U (i.succ, b) = Sum.inl (gapEdge U i a b).1) := by
  unfold gapEdge uVert
  by_cases h : i.val % 2 = 0
  · left
    have h2 : ¬ (i.val + 1) % 2 = 0 := by omega
    simp [h, h2]
  · right
    have h2 : (i.val + 1) % 2 = 0 := by omega
    simp [h, h2]

lemma gapEdge_uLevel {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) (i : Fin (len m)) (a b : Fin 2) :
    (uLevel U (Sum.inl (gapEdge U i a b).1) = (i.castSucc, a) ∧
     uLevel U (Sum.inr (gapEdge U i a b).2) = (i.succ, b)) ∨
    (uLevel U (Sum.inr (gapEdge U i a b).2) = (i.castSucc, a) ∧
     uLevel U (Sum.inl (gapEdge U i a b).1) = (i.succ, b)) := by
  rcases gapEdge_spec U i a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [← h1, ← h2, uLevel_uVert hsl htr, uLevel_uVert hsl htr]
    exact ⟨rfl, rfl⟩
  · right
    rw [← h1, ← h2, uLevel_uVert hsl htr, uLevel_uVert hsl htr]
    exact ⟨rfl, rfl⟩

lemma gapEdge_inj {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) {i₁ i₂ : Fin (len m)} {a₁ b₁ a₂ b₂ : Fin 2}
    (h : gapEdge U i₁ a₁ b₁ = gapEdge U i₂ a₂ b₂) :
    i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hL : uLevel U (Sum.inl (gapEdge U i₁ a₁ b₁).1) =
      uLevel U (Sum.inl (gapEdge U i₂ a₂ b₂).1) := by rw [h]
  have hR : uLevel U (Sum.inr (gapEdge U i₁ a₁ b₁).2) =
      uLevel U (Sum.inr (gapEdge U i₂ a₂ b₂).2) := by rw [h]
  rcases gapEdge_uLevel hsl htr U i₁ a₁ b₁ with ⟨hl1, hr1⟩ | ⟨hr1, hl1⟩ <;>
  rcases gapEdge_uLevel hsl htr U i₂ a₂ b₂ with ⟨hl2, hr2⟩ | ⟨hr2, hl2⟩
  · rw [hl1, hl2] at hL; rw [hr1, hr2] at hR
    have hi : i₁ = i₂ := by
      have := congrArg (fun p => p.1.val) hL; simp at this; exact Fin.ext this
    exact ⟨hi, congrArg Prod.snd hL, congrArg Prod.snd hR⟩
  · rw [hl1, hl2] at hL; rw [hr1, hr2] at hR
    have h1 := congrArg (fun p => p.1.val) hL
    have h2 := congrArg (fun p => p.1.val) hR
    simp at h1 h2; omega
  · rw [hl1, hl2] at hL; rw [hr1, hr2] at hR
    have h1 := congrArg (fun p => p.1.val) hL
    have h2 := congrArg (fun p => p.1.val) hR
    simp at h1 h2; omega
  · rw [hl1, hl2] at hL; rw [hr1, hr2] at hR
    have hi : i₁ = i₂ := by
      have := congrArg (fun p => p.1.val) hR; simp at this; exact Fin.ext this
    exact ⟨hi, congrArg Prod.snd hR, congrArg Prod.snd hL⟩

def gapSet {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) (i : Fin (len m)) : Finset (E m) :=
  (Finset.univ : Finset (Fin 2 × Fin 2)).image (fun ab => gapEdge U i ab.1 ab.2)

def gapMatch {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) (i : Fin (len m)) (b : Bool) :
    Finset (E m) :=
  (Finset.univ : Finset (Fin 2)).image (fun a => gapEdge U i a (a + if b then 1 else 0))

lemma gapMatch_sub_gapSet {m : ℕ} {s l t r : V m} (U : Scaff m s l t r)
    (i : Fin (len m)) (b : Bool) : gapMatch U i b ⊆ gapSet U i := by
  intro e he
  rcases Finset.mem_image.1 he with ⟨a, _, rfl⟩
  exact Finset.mem_image.2 ⟨(a, a + if b then 1 else 0), Finset.mem_univ _, rfl⟩

lemma gapSet_disjoint {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) {i₁ i₂ : Fin (len m)} (hne : i₁ ≠ i₂) :
    Disjoint (gapSet U i₁) (gapSet U i₂) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases Finset.mem_image.1 h1 with ⟨ab1, _, rfl⟩
  rcases Finset.mem_image.1 h2 with ⟨ab2, _, heq⟩
  exact hne (gapEdge_inj hsl htr U heq).1.symm

lemma mem_gapSet_iff {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) (i : Fin (len m)) (e : E m) :
    e ∈ gapSet U i ↔
      ((uLevel U (Sum.inl e.1)).1 = i.castSucc ∧ (uLevel U (Sum.inr e.2)).1 = i.succ) ∨
      ((uLevel U (Sum.inr e.2)).1 = i.castSucc ∧ (uLevel U (Sum.inl e.1)).1 = i.succ) := by
  constructor
  · intro he
    rcases Finset.mem_image.1 he with ⟨⟨a, b⟩, _, rfl⟩
    rcases gapEdge_uLevel hsl htr U i a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
    · right; exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  · intro h
    rcases h with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · refine Finset.mem_image.2 ⟨((uLevel U (Sum.inl e.1)).2, (uLevel U (Sum.inr e.2)).2),
        Finset.mem_univ _, ?_⟩
      set a := (uLevel U (Sum.inl e.1)).2
      set b := (uLevel U (Sum.inr e.2)).2
      have h1 : uVert U (i.castSucc, a) = Sum.inl e.1 := by
        rw [← hL]; exact uVert_uLevel U (Sum.inl e.1)
      have h2 : uVert U (i.succ, b) = Sum.inr e.2 := by
        rw [← hR]; exact uVert_uLevel U (Sum.inr e.2)
      rcases gapEdge_spec U i a b with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · rw [h1] at g1; rw [h2] at g2
        exact Prod.ext (Sum.inl.inj g1).symm (Sum.inr.inj g2).symm
      · rw [h1] at g1; exact absurd g1 (by simp)
    · refine Finset.mem_image.2 ⟨((uLevel U (Sum.inr e.2)).2, (uLevel U (Sum.inl e.1)).2),
        Finset.mem_univ _, ?_⟩
      set a := (uLevel U (Sum.inr e.2)).2
      set b := (uLevel U (Sum.inl e.1)).2
      have h1 : uVert U (i.castSucc, a) = Sum.inr e.2 := by
        rw [← hR]; exact uVert_uLevel U (Sum.inr e.2)
      have h2 : uVert U (i.succ, b) = Sum.inl e.1 := by
        rw [← hL]; exact uVert_uLevel U (Sum.inl e.1)
      rcases gapEdge_spec U i a b with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · rw [h1] at g1; exact absurd g1 (by simp)
      · rw [h1] at g1; rw [h2] at g2
        exact Prod.ext (Sum.inl.inj g2).symm (Sum.inr.inj g1).symm

-- Cumulative parity

def par {m : ℕ} (σ : Fin (len m) → Bool) (k : ℕ) : Fin 2 :=
  Fin.ofNat 2 ((Finset.univ.filter (fun i : Fin (len m) => i.val < k ∧ σ i = true)).card)

lemma par_zero {m : ℕ} (σ : Fin (len m) → Bool) : par σ 0 = 0 := by
  simp [par, Fin.ofNat]

lemma par_succ {m : ℕ} (σ : Fin (len m) → Bool) (i : Fin (len m)) :
    par σ (i.val + 1) = par σ i.val + (if σ i then 1 else 0) := by
  unfold par
  have hset : Finset.univ.filter (fun j : Fin (len m) => j.val < i.val + 1 ∧ σ j = true) =
      if σ i = true then
        insert i (Finset.univ.filter (fun j : Fin (len m) => j.val < i.val ∧ σ j = true))
      else
        Finset.univ.filter (fun j : Fin (len m) => j.val < i.val ∧ σ j = true) := by
    by_cases hsi : σ i = true
    · simp only [hsi, ↓reduceIte]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hjt, hsj⟩
        by_cases heq : j.val = i.val
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, hsj⟩
      · rintro (heq | ⟨hjt, hsj⟩)
        · have hj : j = i := Fin.ext heq
          subst hj; exact ⟨by omega, hsi⟩
        · exact ⟨by omega, hsj⟩
    · rw [if_neg hsi]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjt, hsj⟩
        have hne : j ≠ i := fun h => hsi (h ▸ hsj)
        have : j.val ≠ i.val := fun h => hne (Fin.ext h)
        exact ⟨by omega, hsj⟩
      · rintro ⟨hjt, hsj⟩
        exact ⟨by omega, hsj⟩
  rw [hset]
  by_cases hsi : σ i = true
  · simp only [hsi, ↓reduceIte]
    have hnot : i ∉ Finset.univ.filter (fun j : Fin (len m) => j.val < i.val ∧ σ j = true) := by
      simp
    rw [Finset.card_insert_of_notMem hnot]
    ext
    simp [Fin.val_add, Fin.ofNat, Nat.add_mod]
  · simp [hsi]

lemma par_flip_last {m : ℕ} (σ : Fin (len m) → Bool) (i₀ : Fin (len m)) :
    par (Function.update σ i₀ (!σ i₀)) (len m) = par σ (len m) + 1 := by
  unfold par
  have h1 : ∀ f : Fin (len m) → Bool,
      Finset.univ.filter (fun j : Fin (len m) => j.val < len m ∧ f j = true) =
      Finset.univ.filter (fun j : Fin (len m) => f j = true) := by
    intro f; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _; exact j.isLt
  rw [h1, h1]
  by_cases h0 : σ i₀ = true
  · have hsub : Finset.univ.filter (fun j : Fin (len m) => Function.update σ i₀ (!σ i₀) j = true) =
        (Finset.univ.filter (fun j : Fin (len m) => σ j = true)).erase i₀ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i₀
      · subst hji; simp [h0]
      · simp [hji, Function.update_of_ne]
    rw [hsub]
    have hmem : i₀ ∈ Finset.univ.filter (fun j : Fin (len m) => σ j = true) := by simp [h0]
    have hpos : 0 < (Finset.univ.filter (fun j : Fin (len m) => σ j = true)).card :=
      Finset.card_pos.2 ⟨i₀, hmem⟩
    rw [Finset.card_erase_of_mem hmem]
    ext
    simp [Fin.val_add, Fin.ofNat]
    omega
  · have h0' : σ i₀ = false := Bool.eq_false_iff.2 h0
    have hsub : Finset.univ.filter (fun j : Fin (len m) => Function.update σ i₀ (!σ i₀) j = true) =
        insert i₀ (Finset.univ.filter (fun j : Fin (len m) => σ j = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i₀
      · subst hji; simp [h0']
      · simp [hji, Function.update_of_ne]
    rw [hsub]
    have hnot : i₀ ∉ Finset.univ.filter (fun j : Fin (len m) => σ j = true) := by simp [h0']
    rw [Finset.card_insert_of_notMem hnot]
    ext
    simp [Fin.val_add, Fin.ofNat]

def graphOf {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) (σ : Fin (len m) → Bool) :
    Finset (E m) :=
  (Finset.univ : Finset (Fin (len m) × Fin 2)).image
    (fun p => gapEdge U p.1 p.2 (p.2 + if σ p.1 then 1 else 0))

def pathEquiv {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) (σ : Fin (len m) → Bool) :
    (Fin 2 × Fin (len m + 1)) ≃ (V m ⊕ V m) :=
  let shift : (Fin 2 × Fin (len m + 1)) ≃ (Fin (len m + 1) × Fin 2) :=
    { toFun := fun p => (p.2, p.1 + par σ p.2.val)
      invFun := fun q => (q.2 - par σ q.1.val, q.1)
      left_inv := fun ⟨j, k⟩ => by simp
      right_inv := fun ⟨k, j⟩ => by simp }
  shift.trans (uEquiv hsl htr U).symm

lemma graphOf_card {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) (σ : Fin (len m) → Bool) :
    (graphOf U σ).card = 2 * len m := by
  unfold graphOf
  rw [Finset.card_image_of_injective]
  · simp [Nat.mul_comm]
  · intro p₁ p₂ hp
    have hi := gapEdge_inj hsl htr U hp
    exact Prod.ext hi.1 hi.2.1

lemma graphOf_isPathGraph {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) (σ : Fin (len m) → Bool) :
    isPathGraph s l t r (graphOf U σ) := by
  refine ⟨graphOf_card hsl htr U σ, pathEquiv hsl htr U σ, ?_, ?_, ?_, ?_⟩
  · simp [pathEquiv, uEquiv, par_zero, uVert, leftAt]
  · simp [pathEquiv, uEquiv, par_zero, uVert, leftAt]
  · have hodd : ¬ (len m) % 2 = 0 := by unfold len; omega
    rcases fin2_cases (par σ (len m)) with hp | hp
    · left
      simp [pathEquiv, uEquiv, uVert, rightAt, hodd, hp]
    · right
      simp [pathEquiv, uEquiv, uVert, rightAt, hodd, hp]
  · intro j i
    set a := j + par σ i.val
    refine ⟨gapEdge U i a (a + if σ i then 1 else 0),
      Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, rfl⟩, ?_⟩
    have h1 : pathEquiv hsl htr U σ (j, i.castSucc) = uVert U (i.castSucc, a) := rfl
    have h2 : pathEquiv hsl htr U σ (j, i.succ) = uVert U (i.succ, a + if σ i then 1 else 0) := by
      simp only [pathEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, uEquiv,
        Equiv.coe_fn_symm_mk, Fin.val_succ, par_succ, a, add_assoc]
    rw [h1, h2]
    exact gapEdge_spec U i a (a + if σ i then 1 else 0)

-- Edge characterization, uniqueness of witness f, and isGood

lemma edges_of_witness_eq {m : ℕ} {D : Finset (E m)}
    (hcard : D.card = 2 * len m)
    (f : (Fin 2 × Fin (len m + 1)) ≃ (V m ⊕ V m))
    (hedges : ∀ (j : Fin 2) (i : Fin (len m)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)) :
    ∀ e ∈ D, ∃ (j : Fin 2) (i : Fin (len m)),
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1) := by
  let pick : Fin 2 × Fin (len m) → E m := fun p => Classical.choose (hedges p.1 p.2)
  have hpick_mem : ∀ p, pick p ∈ D := fun p => (Classical.choose_spec (hedges p.1 p.2)).1
  have hpick_end : ∀ p,
      (f (p.1, p.2.castSucc) = Sum.inl (pick p).1 ∧ f (p.1, p.2.succ) = Sum.inr (pick p).2) ∨
      (f (p.1, p.2.castSucc) = Sum.inr (pick p).2 ∧ f (p.1, p.2.succ) = Sum.inl (pick p).1) :=
    fun p => (Classical.choose_spec (hedges p.1 p.2)).2
  have hpick_inj : Function.Injective pick := by
    intro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
    have h1 := hpick_end (j₁, i₁)
    have h2 := hpick_end (j₂, i₂)
    rw [heq] at h1
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · have hpair := f.injective (ha1.trans ha2.symm)
      rcases Prod.mk.inj hpair with ⟨rfl, hi⟩
      exact Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi))
    · have hpair1 := f.injective (ha1.trans hb2.symm)
      have hpair2 := f.injective (hb1.trans ha2.symm)
      have hi1 := congrArg (fun p : Fin 2 × Fin (len m + 1) => p.2.val) hpair1
      have hi2 := congrArg (fun p : Fin 2 × Fin (len m + 1) => p.2.val) hpair2
      simp at hi1 hi2; omega
    · have hpair1 := f.injective (ha1.trans hb2.symm)
      have hpair2 := f.injective (hb1.trans ha2.symm)
      have hi1 := congrArg (fun p : Fin 2 × Fin (len m + 1) => p.2.val) hpair1
      have hi2 := congrArg (fun p : Fin 2 × Fin (len m + 1) => p.2.val) hpair2
      simp at hi1 hi2; omega
    · have hpair := f.injective (ha1.trans ha2.symm)
      rcases Prod.mk.inj hpair with ⟨rfl, hi⟩
      exact Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi))
  have hsub : (Finset.univ : Finset (Fin 2 × Fin (len m))).image pick ⊆ D := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨p, _, rfl⟩
    exact hpick_mem p
  have hcard_img : ((Finset.univ : Finset (Fin 2 × Fin (len m))).image pick).card = 2 * len m := by
    rw [Finset.card_image_of_injective _ hpick_inj]
    simp
  have heqD : (Finset.univ : Finset (Fin 2 × Fin (len m))).image pick = D :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro e he
  rw [← heqD] at he
  rcases Finset.mem_image.1 he with ⟨⟨j, i⟩, _, rfl⟩
  exact ⟨j, i, hpick_end (j, i)⟩

lemma witness_unique {m : ℕ} {s l : V m} {D : Finset (E m)}
    (hcard : D.card = 2 * len m)
    {f g : (Fin 2 × Fin (len m + 1)) ≃ (V m ⊕ V m)}
    (hfs : f (0, 0) = Sum.inl s) (hfl : f (1, 0) = Sum.inl l)
    (hfe : ∀ (j : Fin 2) (i : Fin (len m)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1))
    (hgs : g (0, 0) = Sum.inl s) (hgl : g (1, 0) = Sum.inl l)
    (hge : ∀ (j : Fin 2) (i : Fin (len m)), ∃ e ∈ D,
      (g (j, i.castSucc) = Sum.inl e.1 ∧ g (j, i.succ) = Sum.inr e.2) ∨
      (g (j, i.castSucc) = Sum.inr e.2 ∧ g (j, i.succ) = Sum.inl e.1)) :
    f = g := by
  have hall := edges_of_witness_eq hcard f hfe
  have hstep : ∀ (k : ℕ) (hk : k < len m + 1) (j : Fin 2), g (j, ⟨k, hk⟩) = f (j, ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero =>
        intro hk j
        have h0 : (⟨0, hk⟩ : Fin (len m + 1)) = 0 := rfl
        rw [h0]
        fin_cases j
        · exact hgs.trans hfs.symm
        · exact hgl.trans hfl.symm
      | succ k =>
        intro hk j
        let i : Fin (len m) := ⟨k, by omega⟩
        have hprev : g (j, i.castSucc) = f (j, i.castSucc) := ih k (Nat.lt_succ_self k) (by omega) j
        rcases hge j i with ⟨e, heD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · rcases hall e heD with ⟨j', i', ⟨f1, f2⟩ | ⟨f1, f2⟩⟩
          · have hp := f.injective ((f1.trans h1.symm).trans hprev)
            rcases Prod.mk.inj hp with ⟨hj', hi⟩
            subst hj'
            have hii : i' = i := Fin.ext (by simpa using congrArg Fin.val hi)
            subst hii
            exact h2.trans f2.symm
          · have hp := f.injective ((f2.trans h1.symm).trans hprev)
            rcases Prod.mk.inj hp with ⟨hj', hi⟩
            subst hj'
            have hik : i'.val + 1 = k := by simpa [i] using congrArg Fin.val hi
            have hprev2 : g (j', i'.castSucc) = f (j', i'.castSucc) :=
              ih i'.val (by omega) (by omega) j'
            have hcontra : g (j', i.succ) = g (j', i'.castSucc) := (h2.trans f1.symm).trans hprev2.symm
            have heqi := congrArg (fun p : Fin 2 × Fin (len m + 1) => p.2.val) (g.injective hcontra)
            simp [i] at heqi; omega
        · rcases hall e heD with ⟨j', i', ⟨f1, f2⟩ | ⟨f1, f2⟩⟩
          · have hp := f.injective ((f2.trans h1.symm).trans hprev)
            rcases Prod.mk.inj hp with ⟨hj', hi⟩
            subst hj'
            have hik : i'.val + 1 = k := by simpa [i] using congrArg Fin.val hi
            have hprev2 : g (j', i'.castSucc) = f (j', i'.castSucc) :=
              ih i'.val (by omega) (by omega) j'
            have hcontra : g (j', i.succ) = g (j', i'.castSucc) := (h2.trans f1.symm).trans hprev2.symm
            have heqi := congrArg (fun p : Fin 2 × Fin (len m + 1) => p.2.val) (g.injective hcontra)
            simp [i] at heqi; omega
          · have hp := f.injective ((f1.trans h1.symm).trans hprev)
            rcases Prod.mk.inj hp with ⟨hj', hi⟩
            subst hj'
            have hii : i' = i := Fin.ext (by simpa using congrArg Fin.val hi)
            subst hii
            exact h2.trans f2.symm
  ext ⟨j, ⟨k, hk⟩⟩
  exact (hstep k hk j).symm

lemma fin3_third (c p a b : Fin 3) (hcp : c ≠ p) (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) :
    (a = p ∧ b ≠ p) ∨ (a ≠ p ∧ b = p) := by
  fin_cases c <;> fin_cases p <;> fin_cases a <;> fin_cases b <;> simp_all

lemma isGood_iff_of_witness {m : ℕ} {s l t r : V m} (htr : t ≠ r) {D : Finset (E m)}
    (hcard : D.card = 2 * len m)
    (f : (Fin 2 × Fin (len m + 1)) ≃ (V m ⊕ V m))
    (hs : f (0, 0) = Sum.inl s) (_hl : f (1, 0) = Sum.inl l)
    (hend : (f (0, Fin.last (len m)) = Sum.inr t ∧ f (1, Fin.last (len m)) = Sum.inr r) ∨
            (f (0, Fin.last (len m)) = Sum.inr r ∧ f (1, Fin.last (len m)) = Sum.inr t))
    (hedges : ∀ (j : Fin 2) (i : Fin (len m)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)) :
    isGood s t D ↔ f (0, Fin.last (len m)) = Sum.inr r := by
  constructor
  · rintro ⟨c, p, left, right, hcp, hls, hrt, hnc, hproper⟩
    have hstep : ∀ k : Fin (len m + 1),
        (∀ x, f (0, k) = Sum.inl x → left x ≠ p) ∧
        (∀ y, f (0, k) = Sum.inr y → right y = p) := by
      intro ⟨kv, hkv⟩
      induction kv with
      | zero =>
        constructor
        · intro x hx
          have h0 : (⟨0, hkv⟩ : Fin (len m + 1)) = 0 := rfl
          rw [h0, hs] at hx
          exact Sum.inl.inj hx ▸ hls
        · intro y hy
          have h0 : (⟨0, hkv⟩ : Fin (len m + 1)) = 0 := rfl
          rw [h0, hs] at hy
          exact absurd hy (by simp)
      | succ kv ih =>
        have hklt : kv < len m := by omega
        let i : Fin (len m) := ⟨kv, hklt⟩
        rcases ih (by omega) with ⟨ihl, ihr⟩
        rcases hedges 0 i with ⟨e, heD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hle : left e.1 ≠ p := ihl e.1 h1
          have hre : right e.2 = p := by
            rcases fin3_third c p (left e.1) (right e.2) hcp (hnc e.1).1 (hnc e.2).2 (hproper e heD)
              with ⟨ha, _⟩ | ⟨_, hb⟩
            · exact absurd ha hle
            · exact hb
          have hsucc : (⟨kv + 1, hkv⟩ : Fin (len m + 1)) = i.succ := rfl
          rw [hsucc, h2]
          exact ⟨fun _ h => absurd h (by simp), fun y hy => Sum.inr.inj hy ▸ hre⟩
        · have hre : right e.2 = p := ihr e.2 h1
          have hle : left e.1 ≠ p := by
            rcases fin3_third c p (left e.1) (right e.2) hcp (hnc e.1).1 (hnc e.2).2 (hproper e heD)
              with ⟨_, hb⟩ | ⟨ha, _⟩
            · exact absurd hre hb
            · exact ha
          have hsucc : (⟨kv + 1, hkv⟩ : Fin (len m + 1)) = i.succ := rfl
          rw [hsucc, h2]
          exact ⟨fun x hx => Sum.inl.inj hx ▸ hle, fun _ h => absurd h (by simp)⟩
    rcases hend with ⟨h0t, _⟩ | ⟨h0r, _⟩
    · exact absurd ((hstep (Fin.last (len m))).2 t h0t) hrt
    · exact h0r
  · intro h0r
    have h1t : f (1, Fin.last (len m)) = Sum.inr t := by
      rcases hend with ⟨h0t, _⟩ | ⟨_, h1t⟩
      · exact absurd (Sum.inr.inj (h0t.symm.trans h0r)) htr
      · exact h1t
    refine ⟨0, 1, fun x => if (f.symm (Sum.inl x)).1 = 0 then 2 else 1,
      fun y => if (f.symm (Sum.inr y)).1 = 0 then 1 else 2, by decide, ?_, ?_, ?_, ?_⟩
    · have hfs : f.symm (Sum.inl s) = (0, 0) := by rw [← hs, Equiv.symm_apply_apply]
      simp [hfs]
    · have hft : f.symm (Sum.inr t) = (1, Fin.last (len m)) := by rw [← h1t, Equiv.symm_apply_apply]
      simp [hft]
    · intro i
      dsimp only
      constructor <;> split_ifs <;> decide
    · intro e he
      dsimp only
      rcases edges_of_witness_eq hcard f hedges e he with ⟨j, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hs1 : (f.symm (Sum.inl e.1)).1 = j := by rw [← h1, Equiv.symm_apply_apply]
        have hs2 : (f.symm (Sum.inr e.2)).1 = j := by rw [← h2, Equiv.symm_apply_apply]
        rw [hs1, hs2]
        split_ifs <;> decide
      · have hs1 : (f.symm (Sum.inl e.1)).1 = j := by rw [← h2, Equiv.symm_apply_apply]
        have hs2 : (f.symm (Sum.inr e.2)).1 = j := by rw [← h1, Equiv.symm_apply_apply]
        rw [hs1, hs2]
        split_ifs <;> decide

lemma graphOf_isGood_iff {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Scaff m s l t r) (σ : Fin (len m) → Bool) :
    isGood s t (graphOf U σ) ↔ par σ (len m) = 1 := by
  have hiff := isGood_iff_of_witness (s := s) (l := l) htr (graphOf_card hsl htr U σ) (pathEquiv hsl htr U σ)
    (by simp [pathEquiv, uEquiv, par_zero, uVert, leftAt])
    (by simp [pathEquiv, uEquiv, par_zero, uVert, leftAt])
    (by
      rcases fin2_cases (par σ (len m)) with hp | hp
      · left; simp [pathEquiv, uEquiv, uVert, rightAt, hp]
      · right; simp [pathEquiv, uEquiv, uVert, rightAt, hp])
    (by
      intro j i
      set a := j + par σ i.val
      refine ⟨gapEdge U i a (a + if σ i then 1 else 0),
        Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, rfl⟩, ?_⟩
      have h1 : pathEquiv hsl htr U σ (j, i.castSucc) = uVert U (i.castSucc, a) := rfl
      have h2 : pathEquiv hsl htr U σ (j, i.succ) = uVert U (i.succ, a + if σ i then 1 else 0) := by
        simp only [pathEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, uEquiv,
          Equiv.coe_fn_symm_mk, Fin.val_succ, par_succ, a, add_assoc]
      rw [h1, h2]
      exact gapEdge_spec U i a (a + if σ i then 1 else 0))
  rw [hiff]
  have hodd : ¬ (len m) % 2 = 0 := by unfold len; omega
  rcases fin2_cases (par σ (len m)) with hp | hp
  · simp [pathEquiv, uEquiv, uVert, rightAt, hodd, hp, htr]
  · simp [pathEquiv, uEquiv, uVert, rightAt, hodd, hp]

-- Exact 2^(2*m)-to-1 fiber size of graphOf

lemma witness_parity {m : ℕ} {s l : V m} {D : Finset (E m)}
    (f : (Fin 2 × Fin (len m + 1)) ≃ (V m ⊕ V m))
    (hs : f (0, 0) = Sum.inl s) (hl : f (1, 0) = Sum.inl l)
    (hedges : ∀ (j : Fin 2) (i : Fin (len m)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)) :
    ∀ (j : Fin 2) (k : Fin (len m + 1)),
      (k.val % 2 = 0 → ∃ x, f (j, k) = Sum.inl x) ∧
      (k.val % 2 = 1 → ∃ y, f (j, k) = Sum.inr y) := by
  intro j ⟨kv, hkv⟩
  induction kv with
  | zero =>
    constructor
    · intro _
      have h0 : (⟨0, hkv⟩ : Fin (len m + 1)) = 0 := rfl
      rw [h0]
      fin_cases j
      · exact ⟨s, hs⟩
      · exact ⟨l, hl⟩
    · intro h; simp at h
  | succ kv ih =>
    let i : Fin (len m) := ⟨kv, by omega⟩
    rcases ih (by omega) with ⟨ihe, iho⟩
    change kv % 2 = 0 → ∃ x, f (j, i.castSucc) = Sum.inl x at ihe
    change kv % 2 = 1 → ∃ y, f (j, i.castSucc) = Sum.inr y at iho
    rcases hedges j i with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hke : kv % 2 = 0 := by
        by_contra hne
        rcases iho (by omega) with ⟨y, hy⟩
        rw [hy] at h1; exact absurd h1 (by simp)
      have hsucc : (⟨kv + 1, hkv⟩ : Fin (len m + 1)) = i.succ := rfl
      rw [hsucc, h2]
      exact ⟨fun h => by simp [i] at h; omega, fun _ => ⟨e.2, rfl⟩⟩
    · have hko : kv % 2 = 1 := by
        by_contra hne
        rcases ihe (by omega) with ⟨x, hx⟩
        rw [hx] at h1; exact absurd h1 (by simp)
      have hsucc : (⟨kv + 1, hkv⟩ : Fin (len m + 1)) = i.succ := rfl
      rw [hsucc, h2]
      exact ⟨fun _ => ⟨e.1, rfl⟩, fun h => by simp [i] at h; omega⟩

def tauExt {m : ℕ} (g : Fin 2) (τ : Fin (2 * m) → Fin 2) (k : Fin (len m + 1)) : Fin 2 :=
  if hk0 : k.val = 0 then 0
  else if hkl : k.val = len m then g
  else τ ⟨k.val - 1, by have := k.isLt; unfold len at *; omega⟩

def sigmaOf {m : ℕ} (g : Fin 2) (τ : Fin (2 * m) → Fin 2) : Fin (len m) → Bool :=
  fun i => decide (tauExt g τ i.succ ≠ tauExt g τ i.castSucc)

lemma par_sigmaOf {m : ℕ} (g : Fin 2) (τ : Fin (2 * m) → Fin 2) (k : Fin (len m + 1)) :
    par (sigmaOf g τ) k.val = tauExt g τ k := by
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero =>
    simp [par_zero, tauExt]
  | succ kv ih =>
    let i : Fin (len m) := ⟨kv, by omega⟩
    have hprev : par (sigmaOf g τ) i.val = tauExt g τ i.castSucc := ih (by omega)
    have hsucc : (⟨kv + 1, hkv⟩ : Fin (len m + 1)) = i.succ := rfl
    rw [hsucc, Fin.val_succ, par_succ, hprev]
    unfold sigmaOf
    generalize tauExt g τ i.castSucc = a
    generalize tauExt g τ i.succ = b
    fin_cases a <;> fin_cases b <;> decide

lemma graphOf_fiber_card {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (D : Finset (E m)) (hD : isPathGraph s l t r D) :
    (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
      graphOf p.1 p.2 = D)).card = 2 ^ (2 * m) := by
  rcases hD with ⟨hcard, f, hfs, hfl, hfend, hfe⟩
  have hpar := witness_parity f hfs hfl hfe
  let g : Fin 2 := if f (0, Fin.last (len m)) = Sum.inr r then 1 else 0
  have hf_lvl_inl : ∀ x : V m, (f.symm (Sum.inl x)).2.val % 2 = 0 := by
    intro x
    by_contra hodd
    rcases (hpar (f.symm (Sum.inl x)).1 (f.symm (Sum.inl x)).2).2 (by omega) with ⟨y, hy⟩
    have happ : f (f.symm (Sum.inl x)) = Sum.inl x := f.apply_symm_apply _
    rw [happ] at hy
    exact absurd hy (by simp)
  have hf_lvl_inr : ∀ y : V m, (f.symm (Sum.inr y)).2.val % 2 = 1 := by
    intro y
    by_contra hev
    rcases (hpar (f.symm (Sum.inr y)).1 (f.symm (Sum.inr y)).2).1 (by omega) with ⟨x, hx⟩
    have happ : f (f.symm (Sum.inr y)) = Sum.inr y := f.apply_symm_apply _
    rw [happ] at hx
    exact absurd hx (by simp)
  have hf_inl_pos : ∀ x : LInt m s l, 0 < (f.symm (Sum.inl x.val)).2.val := by
    intro x
    by_contra h0
    have hk0 : (f.symm (Sum.inl x.val)).2 = 0 := Fin.ext (by change (f.symm (Sum.inl x.val)).2.val = 0; omega)
    have h1 := f.apply_symm_apply (Sum.inl x.val)
    have hpair : f.symm (Sum.inl x.val) = ((f.symm (Sum.inl x.val)).1, 0) :=
      Prod.ext rfl hk0
    rw [hpair] at h1
    rcases fin2_cases (f.symm (Sum.inl x.val)).1 with h | h
    · rw [h, hfs] at h1; exact x.property.1 (Sum.inl.inj h1).symm
    · rw [h, hfl] at h1; exact x.property.2 (Sum.inl.inj h1).symm
  have hf_inr_lt : ∀ y : RInt m t r, (f.symm (Sum.inr y.val)).2.val < len m := by
    intro y
    have hle := (f.symm (Sum.inr y.val)).2.isLt
    by_contra hge
    have hkl : (f.symm (Sum.inr y.val)).2 = Fin.last (len m) := Fin.ext (by simp; omega)
    have h1 := f.apply_symm_apply (Sum.inr y.val)
    have hpair : f.symm (Sum.inr y.val) = ((f.symm (Sum.inr y.val)).1, Fin.last (len m)) :=
      Prod.ext rfl hkl
    rw [hpair] at h1
    rcases hfend with ⟨h0t, h1r⟩ | ⟨h0r, h1t⟩
    · rcases fin2_cases (f.symm (Sum.inr y.val)).1 with h | h
      · rw [h, h0t] at h1; exact y.property.1 (Sum.inr.inj h1).symm
      · rw [h, h1r] at h1; exact y.property.2 (Sum.inr.inj h1).symm
    · rcases fin2_cases (f.symm (Sum.inr y.val)).1 with h | h
      · rw [h, h0r] at h1; exact y.property.2 (Sum.inr.inj h1).symm
      · rw [h, h1t] at h1; exact y.property.1 (Sum.inr.inj h1).symm
  -- Build the map from (Fin (2*m) -> Fin 2) into the fiber
  let toL (τ : Fin (2 * m) → Fin 2) : LInt m s l → Slot m := fun x =>
    let p := f.symm (Sum.inl x.val)
    (⟨p.2.val / 2 - 1, by
      have hpos := hf_inl_pos x
      have hev := hf_lvl_inl x.val
      have hlt := p.2.isLt
      unfold len at *; omega⟩, p.1 + tauExt g τ p.2)
  let toR (τ : Fin (2 * m) → Fin 2) : RInt m t r → Slot m := fun y =>
    let p := f.symm (Sum.inr y.val)
    (⟨p.2.val / 2, by
      have hlt : p.2.val < len m := hf_inr_lt y
      have hodd : p.2.val % 2 = 1 := hf_lvl_inr y.val
      unfold len at hlt; omega⟩, p.1 + tauExt g τ p.2)
  have htoL_inj : ∀ τ, Function.Injective (toL τ) := by
    intro τ x₁ x₂ h
    have h1 := congrArg (fun p : Slot m => p.1.val) h
    have h2 := congrArg Prod.snd h
    dsimp [toL] at h1 h2
    have hp1 := hf_inl_pos x₁
    have hp2 := hf_inl_pos x₂
    have he1 := hf_lvl_inl x₁.val
    have he2 := hf_lvl_inl x₂.val
    have hk : (f.symm (Sum.inl x₁.val)).2 = (f.symm (Sum.inl x₂.val)).2 := Fin.ext (by omega)
    rw [hk] at h2
    have hj : (f.symm (Sum.inl x₁.val)).1 = (f.symm (Sum.inl x₂.val)).1 := by
      have := add_right_cancel h2; exact this
    have hfeq : f.symm (Sum.inl x₁.val) = f.symm (Sum.inl x₂.val) := Prod.ext hj hk
    exact Subtype.ext (Sum.inl.inj (f.symm.injective hfeq))
  have htoR_inj : ∀ τ, Function.Injective (toR τ) := by
    intro τ y₁ y₂ h
    have h1 := congrArg (fun p : Slot m => p.1.val) h
    have h2 := congrArg Prod.snd h
    dsimp [toR] at h1 h2
    have ho1 := hf_lvl_inr y₁.val
    have ho2 := hf_lvl_inr y₂.val
    have hk : (f.symm (Sum.inr y₁.val)).2 = (f.symm (Sum.inr y₂.val)).2 := Fin.ext (by omega)
    rw [hk] at h2
    have hj : (f.symm (Sum.inr y₁.val)).1 = (f.symm (Sum.inr y₂.val)).1 := add_right_cancel h2
    have hfeq : f.symm (Sum.inr y₁.val) = f.symm (Sum.inr y₂.val) := Prod.ext hj hk
    exact Subtype.ext (Sum.inr.inj (f.symm.injective hfeq))
  let build (τ : Fin (2 * m) → Fin 2) : Scaff m s l t r × (Fin (len m) → Bool) :=
    ((Equiv.ofBijective (toL τ) ((Fintype.bijective_iff_injective_and_card _).2
        ⟨htoL_inj τ, by rw [card_LInt hsl, card_Slot]⟩),
      Equiv.ofBijective (toR τ) ((Fintype.bijective_iff_injective_and_card _).2
        ⟨htoR_inj τ, by rw [card_RInt htr, card_Slot]⟩)),
     sigmaOf g τ)
  have hbuild_pe : ∀ τ, pathEquiv hsl htr (build τ).1 (build τ).2 = f := by
    intro τ
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro v
    have hsym : (pathEquiv hsl htr (build τ).1 (build τ).2).symm v =
        ((uLevel (build τ).1 v).2 - par (build τ).2 (uLevel (build τ).1 v).1.val,
         (uLevel (build τ).1 v).1) := rfl
    rw [hsym]
    cases v with
    | inl x =>
      by_cases hx1 : x = s
      · rw [hx1]
        have hfs' : f.symm (Sum.inl s) = (0, 0) := by rw [← hfs, Equiv.symm_apply_apply]
        simp [uLevel, par_zero, hfs']
      · by_cases hx2 : x = l
        · rw [hx2]
          have hfl' : f.symm (Sum.inl l) = (1, 0) := by rw [← hfl, Equiv.symm_apply_apply]
          simp [uLevel, hsl.symm, par_zero, hfl']
        · have hpos := hf_inl_pos ⟨x, hx1, hx2⟩
          dsimp only at hpos
          have hev := hf_lvl_inl x
          have hlt := (f.symm (Sum.inl x)).2.isLt
          have hlevel : uLevel (build τ).1 (Sum.inl x) =
              ((f.symm (Sum.inl x)).2, (f.symm (Sum.inl x)).1 + tauExt g τ (f.symm (Sum.inl x)).2) := by
            unfold uLevel
            simp only [Sum.elim_inl, hx1, hx2, ↓reduceDIte, build, Equiv.ofBijective_apply, toL]
            ext
            · dsimp only; omega
            · rfl
          rw [hlevel, par_sigmaOf]
          simp
    | inr y =>
      by_cases hy1 : y = t
      · rw [hy1]
        have hlevel : uLevel (build τ).1 (Sum.inr t) = (Fin.last (len m), 0) := by
          simp [uLevel]
        rw [hlevel, par_sigmaOf]
        have hlast : tauExt g τ (Fin.last (len m)) = g := by
          unfold tauExt; have : len m ≠ 0 := by unfold len; omega
          simp [this]
        rw [hlast]
        rcases hfend with ⟨h0t, _⟩ | ⟨h0r, h1t⟩
        · have hft : f.symm (Sum.inr t) = (0, Fin.last (len m)) := by
            rw [← h0t, Equiv.symm_apply_apply]
          have hg0 : g = 0 := by
            dsimp [g]; rw [if_neg]; rw [h0t]; exact fun h => htr (Sum.inr.inj h)
          rw [hft, hg0]; simp
        · have hft : f.symm (Sum.inr t) = (1, Fin.last (len m)) := by
            rw [← h1t, Equiv.symm_apply_apply]
          have hg1 : g = 1 := by dsimp [g]; rw [if_pos h0r]
          rw [hft, hg1]; simp; decide
      · by_cases hy2 : y = r
        · rw [hy2]
          have hlevel : uLevel (build τ).1 (Sum.inr r) = (Fin.last (len m), 1) := by
            simp [uLevel, htr.symm]
          rw [hlevel, par_sigmaOf]
          have hlast : tauExt g τ (Fin.last (len m)) = g := by
            unfold tauExt; have : len m ≠ 0 := by unfold len; omega
            simp [this]
          rw [hlast]
          rcases hfend with ⟨h0t, h1r⟩ | ⟨h0r, _⟩
          · have hfr : f.symm (Sum.inr r) = (1, Fin.last (len m)) := by
              rw [← h1r, Equiv.symm_apply_apply]
            have hg0 : g = 0 := by
              dsimp [g]; rw [if_neg]; rw [h0t]; exact fun h => htr (Sum.inr.inj h)
            rw [hfr, hg0]; simp
          · have hfr : f.symm (Sum.inr r) = (0, Fin.last (len m)) := by
              rw [← h0r, Equiv.symm_apply_apply]
            have hg1 : g = 1 := by dsimp [g]; rw [if_pos h0r]
            rw [hfr, hg1]; simp
        · have hlt := hf_inr_lt ⟨y, hy1, hy2⟩
          dsimp only at hlt
          have hodd := hf_lvl_inr y
          have hlevel : uLevel (build τ).1 (Sum.inr y) =
              ((f.symm (Sum.inr y)).2, (f.symm (Sum.inr y)).1 + tauExt g τ (f.symm (Sum.inr y)).2) := by
            unfold uLevel
            simp only [Sum.elim_inr, hy1, hy2, ↓reduceDIte, build, Equiv.ofBijective_apply, toR]
            ext
            · dsimp only; omega
            · rfl
          rw [hlevel, par_sigmaOf]
          simp
  have hbuild_mem : ∀ τ, graphOf (build τ).1 (build τ).2 = D := by
    intro τ
    have hpg := graphOf_isPathGraph hsl htr (build τ).1 (build τ).2
    have hsub : graphOf (build τ).1 (build τ).2 ⊆ D := by
      intro e he
      have hall := edges_of_witness_eq (graphOf_card hsl htr (build τ).1 (build τ).2)
        (pathEquiv hsl htr (build τ).1 (build τ).2) (by
          intro j i
          set a := j + par (build τ).2 i.val
          refine ⟨gapEdge (build τ).1 i a (a + if (build τ).2 i then 1 else 0),
            Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, rfl⟩, ?_⟩
          have h1 : pathEquiv hsl htr (build τ).1 (build τ).2 (j, i.castSucc) =
              uVert (build τ).1 (i.castSucc, a) := rfl
          have h2 : pathEquiv hsl htr (build τ).1 (build τ).2 (j, i.succ) =
              uVert (build τ).1 (i.succ, a + if (build τ).2 i then 1 else 0) := by
            simp only [pathEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, uEquiv, Equiv.symm_symm,
              Equiv.coe_fn_symm_mk, Fin.val_succ, par_succ, a, add_assoc]
          rw [h1, h2]
          exact gapEdge_spec (build τ).1 i a (a + if (build τ).2 i then 1 else 0)) e he
      rcases hall with ⟨j, i, h12⟩
      rw [hbuild_pe τ] at h12
      rcases hfe j i with ⟨e', he'D, h12'⟩
      rcases h12 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h12' with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · have : e = e' := Prod.ext (Sum.inl.inj (a1.symm.trans b1)) (Sum.inr.inj (a2.symm.trans b2))
        exact this ▸ he'D
      · exact absurd (a1.symm.trans b1) (by simp)
      · exact absurd (a1.symm.trans b1) (by simp)
      · have : e = e' := Prod.ext (Sum.inl.inj (a2.symm.trans b2)) (Sum.inr.inj (a1.symm.trans b1))
        exact this ▸ he'D
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, graphOf_card hsl htr])
  have hbuild_inj : Function.Injective build := by
    intro τ₁ τ₂ heq
    have hsig : sigmaOf g τ₁ = sigmaOf g τ₂ := congrArg Prod.snd heq
    funext k
    have hpar_eq : par (sigmaOf g τ₁) (k.val + 1) = par (sigmaOf g τ₂) (k.val + 1) := by
      rw [hsig]
    have h1 := par_sigmaOf g τ₁ ⟨k.val + 1, by have := k.isLt; unfold len; omega⟩
    have h2 := par_sigmaOf g τ₂ ⟨k.val + 1, by have := k.isLt; unfold len; omega⟩
    have h3 : tauExt g τ₁ ⟨k.val + 1, by have := k.isLt; unfold len; omega⟩ =
        tauExt g τ₂ ⟨k.val + 1, by have := k.isLt; unfold len; omega⟩ := by
      rw [← h1, ← h2]; exact hpar_eq
    unfold tauExt at h3
    have hnz : k.val + 1 ≠ 0 := by omega
    have hnl : k.val + 1 ≠ len m := by have := k.isLt; unfold len; omega
    simp only [hnz, hnl, ↓reduceDIte] at h3
    have hkeq : (⟨k.val + 1 - 1, by have := k.isLt; omega⟩ : Fin (2 * m)) = k := by
      ext; simp
    rwa [hkeq] at h3
  have himg_eq : (Finset.univ : Finset (Fin (2 * m) → Fin 2)).image build =
      Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) => graphOf p.1 p.2 = D) := by
    ext ⟨U, σ⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨τ, hτ⟩
      have h1 : (build τ).1 = U := congrArg Prod.fst hτ
      have h2 : (build τ).2 = σ := congrArg Prod.snd hτ
      rw [← h1, ← h2]
      exact hbuild_mem τ
    · intro hEq
      have hpe : pathEquiv hsl htr U σ = f := by
        apply witness_unique (s := s) (l := l) hcard
        · simp [pathEquiv, uEquiv, par_zero, uVert, leftAt]
        · simp [pathEquiv, uEquiv, par_zero, uVert, leftAt]
        · intro j i
          rw [← hEq]
          set a := j + par σ i.val
          refine ⟨gapEdge U i a (a + if σ i then 1 else 0),
            Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, rfl⟩, ?_⟩
          have h1 : pathEquiv hsl htr U σ (j, i.castSucc) = uVert U (i.castSucc, a) := rfl
          have h2 : pathEquiv hsl htr U σ (j, i.succ) = uVert U (i.succ, a + if σ i then 1 else 0) := by
            simp only [pathEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, uEquiv,
              Equiv.coe_fn_symm_mk, Fin.val_succ, par_succ, a, add_assoc]
          rw [h1, h2]
          exact gapEdge_spec U i a (a + if σ i then 1 else 0)
        · exact hfs
        · exact hfl
        · exact hfe
      let τ : Fin (2 * m) → Fin 2 := fun k => par σ (k.val + 1)
      have hpar_last : par σ (len m) = g := by
        have hgd : isGood s t D ↔ f (0, Fin.last (len m)) = Sum.inr r :=
          isGood_iff_of_witness htr hcard f hfs hfl hfend hfe
        have hgu : isGood s t (graphOf U σ) ↔ par σ (len m) = 1 :=
          graphOf_isGood_iff hsl htr U σ
        rw [hEq] at hgu
        dsimp [g]
        rcases fin2_cases (par σ (len m)) with hp | hp
        · rw [hp, if_neg]
          intro hr
          have h1 : (0 : Fin 2) = 1 := hp ▸ hgu.1 (hgd.2 hr)
          exact absurd h1 (by decide)
        · rw [hp, if_pos]
          exact hgd.1 (hgu.2 hp)
      have htau_eq : ∀ k : Fin (len m + 1), tauExt g τ k = par σ k.val := by
        intro k
        unfold tauExt
        by_cases hk0 : k.val = 0
        · simp [hk0, par_zero]
        · by_cases hkl : k.val = len m
          · simp [hk0, hkl, hpar_last]
          · simp only [hk0, hkl, ↓reduceDIte, τ]
            have : k.val - 1 + 1 = k.val := by omega
            rw [this]
      have hsig_eq : sigmaOf g τ = σ := by
        funext i
        unfold sigmaOf
        rw [htau_eq i.succ, htau_eq i.castSucc, Fin.val_succ, Fin.val_castSucc, par_succ]
        cases hsi : σ i <;> simp
      refine ⟨τ, Prod.ext ?_ hsig_eq⟩
      have hsym_eq : ∀ v, uLevel (build τ).1 v = uLevel U v := by
        intro v
        have h1 : (pathEquiv hsl htr (build τ).1 (build τ).2).symm v =
            (pathEquiv hsl htr U σ).symm v := by rw [hbuild_pe τ, hpe]
        have h1' : ((uLevel (build τ).1 v).2 - par (build τ).2 (uLevel (build τ).1 v).1.val,
            (uLevel (build τ).1 v).1) =
            ((uLevel U v).2 - par σ (uLevel U v).1.val, (uLevel U v).1) := h1
        have hfst : (uLevel (build τ).1 v).1 = (uLevel U v).1 := congrArg Prod.snd h1'
        have hsnd : (uLevel (build τ).1 v).2 - par (build τ).2 (uLevel (build τ).1 v).1.val =
            (uLevel U v).2 - par σ (uLevel U v).1.val := congrArg Prod.fst h1'
        have hbb : (build τ).2 = σ := hsig_eq
        rw [hbb, hfst] at hsnd
        exact Prod.ext hfst (sub_left_inj.1 hsnd)
      change (build τ).1 = U
      apply Prod.ext
      · apply Equiv.ext; intro x
        have h := hsym_eq (Sum.inl x.val)
        rw [uLevel_inl_int, uLevel_inl_int] at h
        have h1 := congrArg (fun p => p.1.val) h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        exact Prod.ext (Fin.ext (by omega)) h2
      · apply Equiv.ext; intro y
        have h := hsym_eq (Sum.inr y.val)
        rw [uLevel_inr_int, uLevel_inr_int] at h
        have h1 := congrArg (fun p => p.1.val) h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        exact Prod.ext (Fin.ext (by omega)) h2
  rw [← himg_eq, Finset.card_image_of_injective _ hbuild_inj]
  simp

-- Signed sum cancellation on untouched / multi-word gaps

def isTouched {m : ℕ} {s l t r : V m} (W : Finset (E m)) (U : Scaff m s l t r) : Prop :=
  ∀ i : Fin (len m), ∃ e ∈ W, e ∈ gapSet U i

lemma inner_signed_sum_bound {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (P Z : Finset (E m)) (U : Scaff m s l t r) :
    |(Finset.univ.filter (fun σ : Fin (len m) → Bool =>
        P ⊆ graphOf U σ ∧ Disjoint Z (graphOf U σ))).sum
      (fun σ => if par σ (len m) = 1 then (1 : ℤ) else -1)| ≤
    if isTouched (P ∪ Z) U then 1 else 0 := by
  let validBit : Fin (len m) → Bool → Prop := fun i b =>
    (∀ e ∈ P, e ∈ gapSet U i → e ∈ gapMatch U i b) ∧
    (∀ e ∈ Z, e ∈ gapSet U i → e ∉ gapMatch U i b)
  have hmem_graphOf : ∀ (σ : Fin (len m) → Bool) (i : Fin (len m)) (e : E m),
      e ∈ gapSet U i → (e ∈ graphOf U σ ↔ e ∈ gapMatch U i (σ i)) := by
    intro σ i e hei
    constructor
    · intro heg
      rcases Finset.mem_image.1 heg with ⟨⟨i', a⟩, _, rfl⟩
      rcases Finset.mem_image.1 hei with ⟨⟨a', b'⟩, _, heq⟩
      have hi : i' = i := (gapEdge_inj hsl htr U heq).1.symm
      subst hi
      exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
    · intro hem
      rcases Finset.mem_image.1 hem with ⟨a, _, rfl⟩
      exact Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, rfl⟩
  have hcond_iff : ∀ σ : Fin (len m) → Bool,
      (P ⊆ graphOf U σ ∧ Disjoint Z (graphOf U σ)) ↔
      (∀ e ∈ P, ∃ i, e ∈ gapSet U i) ∧ (∀ i, validBit i (σ i)) := by
    intro σ
    constructor
    · rintro ⟨hP, hZ⟩
      refine ⟨fun e he => ?_, fun i => ⟨fun e he hei => ?_, fun e he hei => ?_⟩⟩
      · rcases Finset.mem_image.1 (hP he) with ⟨⟨i, a⟩, _, rfl⟩
        exact ⟨i, Finset.mem_image.2 ⟨(a, a + if σ i then 1 else 0), Finset.mem_univ _, rfl⟩⟩
      · exact (hmem_graphOf σ i e hei).1 (hP he)
      · intro hem
        exact Finset.disjoint_left.1 hZ he ((hmem_graphOf σ i e hei).2 hem)
    · rintro ⟨hPcov, hvb⟩
      constructor
      · intro e he
        rcases hPcov e he with ⟨i, hei⟩
        exact (hmem_graphOf σ i e hei).2 ((hvb i).1 e he hei)
      · rw [Finset.disjoint_left]
        intro e heZ heg
        rcases Finset.mem_image.1 heg with ⟨⟨i, a⟩, _, rfl⟩
        have hei : gapEdge U i a (a + if σ i then 1 else 0) ∈ gapSet U i :=
          Finset.mem_image.2 ⟨(a, a + if σ i then 1 else 0), Finset.mem_univ _, rfl⟩
        exact (hvb i).2 _ heZ hei (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)
  by_cases hboth : ∃ i₀ : Fin (len m), validBit i₀ false ∧ validBit i₀ true
  · rcases hboth with ⟨i₀, hf, ht⟩
    let S := Finset.univ.filter (fun σ : Fin (len m) → Bool =>
      P ⊆ graphOf U σ ∧ Disjoint Z (graphOf U σ))
    let flip : (Fin (len m) → Bool) → (Fin (len m) → Bool) :=
      fun σ => Function.update σ i₀ (!σ i₀)
    have hsum0 : S.sum (fun σ => if par σ (len m) = 1 then (1 : ℤ) else -1) = 0 := by
      apply Finset.sum_involution (fun σ _ => flip σ)
      · intro σ _
        have hfl := par_flip_last σ i₀
        rw [hfl]
        rcases fin2_cases (par σ (len m)) with h | h <;> simp [h]
      · intro σ _ _
        intro heq
        have := congrFun heq i₀
        simp [flip] at this
      · intro σ hσ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [hcond_iff] at hσ ⊢
        refine ⟨hσ.1, fun i => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          cases h : flip σ i <;> [exact hf; exact ht]
        · simp only [flip, Function.update_of_ne hi]
          exact hσ.2 i
      · intro σ _
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [flip]
        · simp [flip, hi]
    rw [hsum0, abs_zero]
    split_ifs <;> omega
  · push Not at hboth
    have htch : isTouched (P ∪ Z) U := by
      intro i
      by_contra hnone
      push Not at hnone
      have hfalse : validBit i false :=
        ⟨fun e he hei => absurd hei (hnone e (Finset.mem_union_left _ he)),
         fun e he hei => absurd hei (hnone e (Finset.mem_union_right _ he))⟩
      have htrue : validBit i true :=
        ⟨fun e he hei => absurd hei (hnone e (Finset.mem_union_left _ he)),
         fun e he hei => absurd hei (hnone e (Finset.mem_union_right _ he))⟩
      exact hboth i hfalse htrue
    simp only [htch, ↓reduceIte]
    let S := Finset.univ.filter (fun σ : Fin (len m) → Bool =>
      P ⊆ graphOf U σ ∧ Disjoint Z (graphOf U σ))
    have hcard_le : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro σ₁ h₁ σ₂ h₂
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      rw [hcond_iff] at h₁ h₂
      funext i
      have hb1 := h₁.2 i
      have hb2 := h₂.2 i
      cases h1i : σ₁ i <;> cases h2i : σ₂ i
      · rfl
      · exfalso; rw [h1i] at hb1; rw [h2i] at hb2; exact hboth i hb1 hb2
      · exfalso; rw [h1i] at hb1; rw [h2i] at hb2; exact hboth i hb2 hb1
      · rfl
    have habs : |S.sum (fun σ => if par σ (len m) = 1 then (1 : ℤ) else -1)| ≤
        S.sum (fun _ => (1 : ℤ)) := by
      calc |S.sum (fun σ => if par σ (len m) = 1 then (1 : ℤ) else -1)|
          ≤ S.sum (fun σ => |if par σ (len m) = 1 then (1 : ℤ) else -1|) :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ S.sum (fun _ => (1 : ℤ)) := by
            apply Finset.sum_le_sum
            intro σ _; split_ifs <;> decide
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at habs
    change |S.sum (fun σ => if par σ (len m) = 1 then (1 : ℤ) else -1)| ≤ 1
    omega

-- Peeling and fiber counting for GoodScaff(H)

def hitsDistinctGaps {m : ℕ} {s l t r : V m} (H : Finset (E m)) (U : Scaff m s l t r) : Prop :=
  ∀ e ∈ H, ∃ i : Fin (len m), e ∈ gapSet U i ∧ ∀ e' ∈ H, e' ∈ gapSet U i → e' = e

def isTerm {m : ℕ} (s l t r : V m) (v : V m ⊕ V m) : Prop :=
  v = Sum.inl s ∨ v = Sum.inl l ∨ v = Sum.inr t ∨ v = Sum.inr r

lemma isTerm_iff_lvl {m : ℕ} {s l t r : V m} (U : Scaff m s l t r) (v : V m ⊕ V m) :
    isTerm s l t r v ↔ (uLevel U v).1.val = 0 ∨ (uLevel U v).1.val = len m := by
  cases v with
  | inl x =>
    unfold isTerm uLevel
    simp only [Sum.elim_inl, reduceCtorEq, or_false, Sum.inl.injEq]
    by_cases hx1 : x = s
    · subst hx1; simp
    · by_cases hx2 : x = l
      · subst hx2; simp [hx1]
      · simp only [hx1, hx2, ↓reduceDIte, false_or, Fin.val_mk]
        have := (U.1 ⟨x, hx1, hx2⟩).1.isLt
        constructor
        · exact False.elim
        · unfold len; omega
  | inr y =>
    unfold isTerm uLevel
    simp only [Sum.elim_inr, reduceCtorEq, false_or, Sum.inr.injEq]
    by_cases hy1 : y = t
    · subst hy1; simp
    · by_cases hy2 : y = r
      · subst hy2; simp [hy1]
      · simp only [hy1, hy2, ↓reduceDIte, false_or, Fin.val_mk]
        have := (U.2 ⟨y, hy1, hy2⟩).1.isLt
        constructor
        · exact False.elim
        · unfold len; omega

def edgeTouches {m : ℕ} (e : E m) (v : V m ⊕ V m) : Prop :=
  v = Sum.inl e.1 ∨ v = Sum.inr e.2

lemma peel_step {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (H : Finset (E m)) (hne : H.Nonempty) (hlt : H.card < len m)
    (U₀ : Scaff m s l t r) (hU₀ : hitsDistinctGaps H U₀) :
    ∃ (e : E m) (parV chV : V m ⊕ V m),
      e ∈ H ∧
      ((parV = Sum.inl e.1 ∧ chV = Sum.inr e.2) ∨ (parV = Sum.inr e.2 ∧ chV = Sum.inl e.1)) ∧
      ¬ isTerm s l t r chV ∧
      ∀ e' ∈ H.erase e, ¬ edgeTouches e' chV := by
  let gapOf : E m → Fin (len m) := fun e =>
    if h : ∃ i, e ∈ gapSet U₀ i then Classical.choose h else ⟨0, by unfold len; omega⟩
  have hgap_mem : ∀ e ∈ H, e ∈ gapSet U₀ (gapOf e) := by
    intro e he
    have hex : ∃ i, e ∈ gapSet U₀ i := by
      rcases hU₀ e he with ⟨i, hi, _⟩; exact ⟨i, hi⟩
    simp only [gapOf, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hgap_inj : ∀ e₁ ∈ H, ∀ e₂ ∈ H, gapOf e₁ = gapOf e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    rcases hU₀ e₁ he₁ with ⟨i, hi, huniq⟩
    have hi_eq : gapOf e₁ = i := by
      by_contra hne_i
      exact Finset.disjoint_left.1 (gapSet_disjoint hsl htr U₀ hne_i) (hgap_mem e₁ he₁) hi
    rw [hi_eq] at heq
    exact (huniq e₂ he₂ (heq ▸ hgap_mem e₂ he₂)).symm
  have hmiss : ∃ g₀ : Fin (len m), ∀ e ∈ H, gapOf e ≠ g₀ := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin (len m))) ⊆ H.image gapOf := by
      intro g _
      rcases hall g with ⟨e, he, rfl⟩
      exact Finset.mem_image_of_mem gapOf he
    have hc := Finset.card_le_card hsub
    have hc2 := Finset.card_image_le (f := gapOf) (s := H)
    simp at hc
    unfold len at hlt
    omega
  rcases hmiss with ⟨g₀, hg₀⟩
  let hiSet := H.filter (fun e => g₀.val < (gapOf e).val)
  by_cases hhi : hiSet.Nonempty
  · let gVals := hiSet.image (fun e => (gapOf e).val)
    have hgVals_ne : gVals.Nonempty := hhi.image _
    let gmin := gVals.min' hgVals_ne
    have hgmin_mem : gmin ∈ gVals := Finset.min'_mem gVals hgVals_ne
    rcases Finset.mem_image.1 hgmin_mem with ⟨e, he_hi, he_val⟩
    have heH : e ∈ H := (Finset.mem_filter.1 he_hi).1
    have he_gt : g₀.val < (gapOf e).val := (Finset.mem_filter.1 he_hi).2
    have he_gap := (mem_gapSet_iff hsl htr U₀ (gapOf e) e).1 (hgap_mem e heH)
    have hnot_touch : ∀ (v : V m ⊕ V m), (uLevel U₀ v).1 = (gapOf e).castSucc →
        ¬ isTerm s l t r v ∧ ∀ e' ∈ H.erase e, ¬ edgeTouches e' v := by
      intro v hv
      constructor
      · rw [isTerm_iff_lvl U₀, hv]
        simp only [Fin.val_castSucc]
        have := (gapOf e).isLt
        omega
      · intro e' he' htouch
        have he'H : e' ∈ H := Finset.mem_of_mem_erase he'
        have he'ne : e' ≠ e := Finset.ne_of_mem_erase he'
        have he'_gap := (mem_gapSet_iff hsl htr U₀ (gapOf e') e').1 (hgap_mem e' he'H)
        have hgap_ne : gapOf e' ≠ gapOf e := fun h => he'ne (hgap_inj e' he'H e heH h)
        have hval_eq : (gapOf e').val = (gapOf e).val ∨ (gapOf e').val + 1 = (gapOf e).val := by
          rcases htouch with rfl | rfl <;> rcases he'_gap with ⟨a, b⟩ | ⟨a, b⟩
          · rw [a] at hv; left; simpa using congrArg Fin.val hv
          · rw [b] at hv; right; simpa using congrArg Fin.val hv
          · rw [b] at hv; right; simpa using congrArg Fin.val hv
          · rw [a] at hv; left; simpa using congrArg Fin.val hv
        rcases hval_eq with h1 | h2
        · exact hgap_ne (Fin.ext h1)
        · by_cases hlt' : g₀.val < (gapOf e').val
          · have hmem' : (gapOf e').val ∈ gVals :=
              Finset.mem_image.2 ⟨e', Finset.mem_filter.2 ⟨he'H, hlt'⟩, rfl⟩
            have hle := Finset.min'_le gVals _ hmem'
            change gmin ≤ (gapOf e').val at hle
            omega
          · have : (gapOf e').val = g₀.val := by omega
            exact hg₀ e' he'H (Fin.ext this)
    rcases he_gap with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · rcases hnot_touch (Sum.inl e.1) hL with ⟨hnt, hntouch⟩
      exact ⟨e, Sum.inr e.2, Sum.inl e.1, heH, Or.inr ⟨rfl, rfl⟩, hnt, hntouch⟩
    · rcases hnot_touch (Sum.inr e.2) hR with ⟨hnt, hntouch⟩
      exact ⟨e, Sum.inl e.1, Sum.inr e.2, heH, Or.inl ⟨rfl, rfl⟩, hnt, hntouch⟩
  · have hall_lt : ∀ e ∈ H, (gapOf e).val < g₀.val := by
      intro e he
      have hnot : e ∉ hiSet := fun h => hhi ⟨e, h⟩
      simp only [hiSet, Finset.mem_filter, he, true_and, not_lt] at hnot
      have hne' : (gapOf e).val ≠ g₀.val := fun h => hg₀ e he (Fin.ext h)
      omega
    let gVals := H.image (fun e => (gapOf e).val)
    have hgVals_ne : gVals.Nonempty := hne.image _
    let gmax := gVals.max' hgVals_ne
    have hgmax_mem : gmax ∈ gVals := Finset.max'_mem gVals hgVals_ne
    rcases Finset.mem_image.1 hgmax_mem with ⟨e, heH, he_val⟩
    have he_lt : (gapOf e).val < g₀.val := hall_lt e heH
    have he_gap := (mem_gapSet_iff hsl htr U₀ (gapOf e) e).1 (hgap_mem e heH)
    have hnot_touch : ∀ (v : V m ⊕ V m), (uLevel U₀ v).1 = (gapOf e).succ →
        ¬ isTerm s l t r v ∧ ∀ e' ∈ H.erase e, ¬ edgeTouches e' v := by
      intro v hv
      constructor
      · rw [isTerm_iff_lvl U₀, hv]
        simp only [Fin.val_succ]
        have := g₀.isLt
        omega
      · intro e' he' htouch
        have he'H : e' ∈ H := Finset.mem_of_mem_erase he'
        have he'ne : e' ≠ e := Finset.ne_of_mem_erase he'
        have he'_gap := (mem_gapSet_iff hsl htr U₀ (gapOf e') e').1 (hgap_mem e' he'H)
        have hgap_ne : gapOf e' ≠ gapOf e := fun h => he'ne (hgap_inj e' he'H e heH h)
        have hval_eq : (gapOf e').val = (gapOf e).val + 1 ∨ (gapOf e').val = (gapOf e).val := by
          rcases htouch with rfl | rfl <;> rcases he'_gap with ⟨a, b⟩ | ⟨a, b⟩
          · rw [a] at hv; left; simpa using congrArg Fin.val hv
          · rw [b] at hv; right; simpa using congrArg Fin.val hv
          · rw [b] at hv; right; simpa using congrArg Fin.val hv
          · rw [a] at hv; left; simpa using congrArg Fin.val hv
        rcases hval_eq with h1 | h2
        · have hmem' : (gapOf e').val ∈ gVals := Finset.mem_image_of_mem _ he'H
          have hle := Finset.le_max' gVals _ hmem'
          change (gapOf e').val ≤ gmax at hle
          omega
        · exact hgap_ne (Fin.ext h2)
    rcases he_gap with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · rcases hnot_touch (Sum.inr e.2) hR with ⟨hnt, hntouch⟩
      exact ⟨e, Sum.inl e.1, Sum.inr e.2, heH, Or.inl ⟨rfl, rfl⟩, hnt, hntouch⟩
    · rcases hnot_touch (Sum.inl e.1) hL with ⟨hnt, hntouch⟩
      exact ⟨e, Sum.inr e.2, Sum.inl e.1, heH, Or.inr ⟨rfl, rfl⟩, hnt, hntouch⟩

def IsPeelOrder {m : ℕ} (s l t r : V m) (H : Finset (E m))
    (peel : List ((V m ⊕ V m) × (V m ⊕ V m))) : Prop :=
  peel.length = H.card ∧
  (∀ p ∈ peel, ∃ e ∈ H,
    (p.1 = Sum.inl e.1 ∧ p.2 = Sum.inr e.2) ∨ (p.1 = Sum.inr e.2 ∧ p.2 = Sum.inl e.1)) ∧
  (∀ p ∈ peel, ¬ isTerm s l t r p.2) ∧
  (∀ (i j : ℕ) (hi : i < peel.length) (hj : j < peel.length), i < j →
    peel[j].2 ≠ peel[i].1 ∧ peel[j].2 ≠ peel[i].2)

lemma exists_peelOrder {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r) :
    ∀ (h : ℕ) (H : Finset (E m)), H.card = h → h < len m →
      ∀ (U₀ : Scaff m s l t r), hitsDistinctGaps H U₀ →
      ∃ peel : List ((V m ⊕ V m) × (V m ⊕ V m)), IsPeelOrder s l t r H peel := by
  intro h
  induction h with
  | zero =>
    intro H hcard _ _ _
    exact ⟨[], by simp [IsPeelOrder, hcard]⟩
  | succ h ih =>
    intro H hcard hlt U₀ hU₀
    have hne : H.Nonempty := Finset.card_pos.1 (by omega)
    rcases peel_step hsl htr H hne (by omega) U₀ hU₀ with ⟨e, parV, chV, heH, hpc, hnt, hnot_touch⟩
    let H' := H.erase e
    have hcard' : H'.card = h := by
      rw [Finset.card_erase_of_mem heH, hcard]; omega
    have hU₀' : hitsDistinctGaps H' U₀ := by
      intro e' he'
      rcases hU₀ e' (Finset.mem_of_mem_erase he') with ⟨i, hi, hu⟩
      exact ⟨i, hi, fun e'' he'' hi'' => hu e'' (Finset.mem_of_mem_erase he'') hi''⟩
    rcases ih H' hcard' (by omega) U₀ hU₀' with ⟨peel', hlen', hedge', hnt', hord'⟩
    refine ⟨peel' ++ [(parV, chV)], ?_, ?_, ?_, ?_⟩
    · simp [hlen', hcard, hcard']
    · intro p hp
      rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp' | rfl
      · rcases hedge' p hp' with ⟨e', he', heq⟩
        exact ⟨e', Finset.mem_of_mem_erase he', heq⟩
      · exact ⟨e, heH, hpc⟩
    · intro p hp
      rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp' | rfl
      · exact hnt' p hp'
      · exact hnt
    · intro i j hi hj hij
      rw [List.length_append, List.length_singleton] at hi hj
      by_cases hjlt : j < peel'.length
      · have hilt : i < peel'.length := lt_trans hij hjlt
        rw [List.getElem_append_left hilt, List.getElem_append_left hjlt]
        exact hord' i j hilt hjlt hij
      · have hjeq : j = peel'.length := by omega
        subst hjeq
        have hilt : i < peel'.length := by omega
        rw [List.getElem_append_left hilt, List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rcases hedge' peel'[i] (List.getElem_mem hilt) with ⟨e', he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hnt'e := hnot_touch e' he'
          unfold edgeTouches at hnt'e
          push Not at hnt'e
          rw [h1, h2]
          exact ⟨hnt'e.1, hnt'e.2⟩
        · have hnt'e := hnot_touch e' he'
          unfold edgeTouches at hnt'e
          push Not at hnt'e
          rw [h1, h2]
          exact ⟨hnt'e.2, hnt'e.1⟩

-- Fiber cardinality of Equiv fixing Aᶜ

lemma card_equiv_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (e₀ : α ≃ β) :
    (Finset.univ.filter (fun e : α ≃ β => ∀ x, x ∉ A → e x = e₀ x)).card = A.card.factorial := by
  let S := Finset.univ.filter (fun e : α ≃ β => ∀ x, x ∉ A → e x = e₀ x)
  let mkEquiv : Equiv.Perm {x : α // x ∈ A} → (α ≃ β) := fun σ =>
    let perm : Equiv.Perm α :=
      { toFun := fun x => if h : x ∈ A then (σ ⟨x, h⟩).val else x
        invFun := fun x => if h : x ∈ A then (σ.symm ⟨x, h⟩).val else x
        left_inv := fun x => by
          by_cases h : x ∈ A
          · simp [h, (σ ⟨x, h⟩).property]
          · simp [h]
        right_inv := fun x => by
          by_cases h : x ∈ A
          · simp [h, (σ.symm ⟨x, h⟩).property]
          · simp [h] }
    perm.trans e₀
  have hinj : Function.Injective mkEquiv := by
    intro σ₁ σ₂ heq
    ext ⟨x, hx⟩
    have h1 := congrArg (fun e : α ≃ β => e x) heq
    simp only [mkEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, hx, ↓reduceDIte] at h1
    exact e₀.injective h1
  have himg : (Finset.univ : Finset (Equiv.Perm {x : α // x ∈ A})).image mkEquiv = S := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter]
    constructor
    · rintro ⟨σ, rfl⟩ x hx
      simp [mkEquiv, hx]
    · intro hfix
      let p : Equiv.Perm α := e.trans e₀.symm
      have hp_mem : ∀ x, x ∈ A ↔ p x ∈ A := by
        intro x
        constructor
        · intro hxA
          by_contra hnot
          have h1 : e (p x) = e₀ (p x) := hfix (p x) hnot
          have h2 : e₀ (p x) = e x := e₀.apply_symm_apply (e x)
          have hpx : p x = x := e.injective (h1.trans h2)
          exact hnot (hpx.symm ▸ hxA)
        · intro hpxA
          by_contra hnot
          have h1 : e x = e₀ x := hfix x hnot
          have hpx : p x = x := by simp [p, h1]
          exact hnot (hpx ▸ hpxA)
      let σ : Equiv.Perm {x : α // x ∈ A} :=
        { toFun := fun x => ⟨p x.1, (hp_mem x.1).1 x.2⟩
          invFun := fun x => ⟨p.symm x.1, (hp_mem (p.symm x.1)).2 (by simp [x.2])⟩
          left_inv := fun ⟨x, hx⟩ => by ext; simp
          right_inv := fun ⟨x, hx⟩ => by ext; simp }
      refine ⟨σ, ?_⟩
      ext x
      by_cases hx : x ∈ A
      · simp [mkEquiv, σ, p, hx]
      · simp [mkEquiv, hx, hfix x hx]
  change S.card = A.card.factorial
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm,
    Fintype.card_subtype]
  congr 1
  simp

-- Bounding valid completions in a fixed non-child fiber by 4^h

lemma card_adj_level_pairs (m k : ℕ) :
    (Finset.univ.filter (fun q : Fin (len m + 1) × Fin 2 => adjLvl k q.1.val)).card ≤ 4 := by
  let S := Finset.univ.filter (fun q : Fin (len m + 1) × Fin 2 => adjLvl k q.1.val)
  let vals : Finset (ℕ × Fin 2) := ({k + 1, k - 1} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin 2))
  have hinj : Set.InjOn (fun q : Fin (len m + 1) × Fin 2 => (q.1.val, q.2)) (S : Set _) := by
    intro q₁ _ q₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext h1) h2
  have hsub : S.image (fun q => (q.1.val, q.2)) ⊆ vals := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [vals, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      and_true]
    unfold adjLvl at hq
    omega
  calc S.card = (S.image (fun q => (q.1.val, q.2))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ vals.card := Finset.card_le_card hsub
    _ = ({k + 1, k - 1} : Finset ℕ).card * 2 := by simp [vals]
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 (Finset.card_le_two)
    _ = 4 := rfl

lemma card_valid_fiber_le {m : ℕ} {s l t r : V m}
    (A : Finset (LInt m s l)) (B : Finset (RInt m t r)) (U₀ : Scaff m s l t r)
    (peel : List ((V m ⊕ V m) × (V m ⊕ V m)))
    (hcoverL : ∀ x ∈ A, ∃ p ∈ peel, p.2 = Sum.inl x.val)
    (hcoverR : ∀ y ∈ B, ∃ p ∈ peel, p.2 = Sum.inr y.val)
    (hord : ∀ (i j : ℕ) (hi : i < peel.length) (hj : j < peel.length), i < j →
      peel[j].2 ≠ peel[i].1 ∧ peel[j].2 ≠ peel[i].2)
    (hsubL : ∀ p ∈ peel, ∀ x : LInt m s l, p.2 = Sum.inl x.val → x ∈ A)
    (hsubR : ∀ p ∈ peel, ∀ y : RInt m t r, p.2 = Sum.inr y.val → y ∈ B)
    (hpar_ne : ∀ p ∈ peel, p.1 ≠ p.2) :
    (Finset.univ.filter (fun U : Scaff m s l t r =>
      (∀ x, x ∉ A → U.1 x = U₀.1 x) ∧
      (∀ y, y ∉ B → U.2 y = U₀.2 y) ∧
      (∀ p ∈ peel, adjLvl (uLevel U p.1).1.val (uLevel U p.2).1.val))).card ≤
    4 ^ peel.length := by
  let Fib := Finset.univ.filter (fun U : Scaff m s l t r =>
    (∀ x, x ∉ A → U.1 x = U₀.1 x) ∧
    (∀ y, y ∉ B → U.2 y = U₀.2 y) ∧
    (∀ p ∈ peel, adjLvl (uLevel U p.1).1.val (uLevel U p.2).1.val))
  let toList : Scaff m s l t r → List (Fin (len m + 1) × Fin 2) :=
    fun U => peel.map (fun p => uLevel U p.2)
  have hinj : Set.InjOn toList (Fib : Set _) := by
    intro U₁ h₁ U₂ h₂ heq
    simp only [Finset.mem_coe, Fib, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hch : ∀ p ∈ peel, uLevel U₁ p.2 = uLevel U₂ p.2 := by
      intro p hp
      rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
      have := congrArg (fun l => l[i]?) heq
      simp only [toList, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.some.injEq] at this
      exact this
    apply Prod.ext
    · ext x
      · by_cases hx : x ∈ A
        · rcases hcoverL x hx with ⟨p, hp, hp2⟩
          have h := hch p hp
          rw [hp2] at h
          have h1 := congrArg (fun q => q.1.val) h
          simp only [uLevel, Sum.elim_inl, x.property.1, x.property.2, ↓reduceDIte] at h1
          have hsub : (⟨x.val, x.property.1, x.property.2⟩ : LInt m s l) = x := rfl
          rw [hsub] at h1
          omega
        · rw [h₁.1 x hx, h₂.1 x hx]
      · by_cases hx : x ∈ A
        · rcases hcoverL x hx with ⟨p, hp, hp2⟩
          have h := hch p hp
          rw [hp2] at h
          have h2' := congrArg Prod.snd h
          simp only [uLevel, Sum.elim_inl, x.property.1, x.property.2, ↓reduceDIte] at h2'
          have hsub : (⟨x.val, x.property.1, x.property.2⟩ : LInt m s l) = x := rfl
          rw [hsub] at h2'
          exact congrArg Fin.val h2'
        · rw [h₁.1 x hx, h₂.1 x hx]
    · ext y
      · by_cases hy : y ∈ B
        · rcases hcoverR y hy with ⟨p, hp, hp2⟩
          have h := hch p hp
          rw [hp2] at h
          have h1 := congrArg (fun q => q.1.val) h
          simp only [uLevel, Sum.elim_inr, y.property.1, y.property.2, ↓reduceDIte] at h1
          have hsub : (⟨y.val, y.property.1, y.property.2⟩ : RInt m t r) = y := rfl
          rw [hsub] at h1
          omega
        · rw [h₁.2.1 y hy, h₂.2.1 y hy]
      · by_cases hy : y ∈ B
        · rcases hcoverR y hy with ⟨p, hp, hp2⟩
          have h := hch p hp
          rw [hp2] at h
          have h2' := congrArg Prod.snd h
          simp only [uLevel, Sum.elim_inr, y.property.1, y.property.2, ↓reduceDIte] at h2'
          have hsub : (⟨y.val, y.property.1, y.property.2⟩ : RInt m t r) = y := rfl
          rw [hsub] at h2'
          exact congrArg Fin.val h2'
        · rw [h₁.2.1 y hy, h₂.2.1 y hy]
  rw [← Finset.card_image_of_injOn hinj]
  -- Now bound (Fib.image toList).card by 4 ^ peel.length via induction on prefixes of peel
  suffices ∀ k : ℕ, k ≤ peel.length →
      (Fib.image (fun U => (peel.take k).map (fun p => uLevel U p.2))).card ≤ 4 ^ k by
    simpa [toList, List.take_length] using this peel.length le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    have hsub : Fib.image (fun U => (peel.take 0).map (fun p => uLevel U p.2)) ⊆ {[]} := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨U, _, rfl⟩
      simp
    calc (Fib.image _).card ≤ ({[]} : Finset _).card := Finset.card_le_card hsub
      _ = 1 := rfl
      _ = 4 ^ 0 := rfl
  | succ k ih =>
    intro hk
    have hklt : k < peel.length := by omega
    let prevImg := Fib.image (fun U => (peel.take k).map (fun p => uLevel U p.2))
    let curImg := Fib.image (fun U => (peel.take (k + 1)).map (fun p => uLevel U p.2))
    have hprev : prevImg.card ≤ 4 ^ k := ih (by omega)
    let dropLast : List (Fin (len m + 1) × Fin 2) → List (Fin (len m + 1) × Fin 2) :=
      fun l => l.take k
    have hmaps : ∀ l ∈ curImg, dropLast l ∈ prevImg := by
      intro l hl
      rcases Finset.mem_image.1 hl with ⟨U, hU, rfl⟩
      refine Finset.mem_image.2 ⟨U, hU, ?_⟩
      simp [dropLast, ← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ k)]
    have hfiber_le : ∀ pref ∈ prevImg,
        (curImg.filter (fun l => dropLast l = pref)).card ≤ 4 := by
      intro pref hpref
      rcases Finset.mem_image.1 hpref with ⟨U₁, hU₁, hU₁_eq⟩
      let parV := peel[k].1
      let chV := peel[k].2
      have hpar_same : ∀ U ∈ Fib, (peel.take k).map (fun p => uLevel U p.2) = pref →
          uLevel U parV = uLevel U₁ parV := by
        intro U hU hUpref
        have hagree_take : ∀ (i : ℕ) (hi : i < k), uLevel U peel[i].2 = uLevel U₁ peel[i].2 := by
          intro i hi
          have h1 := congrArg (fun l => l[i]?) (hUpref.trans hU₁_eq.symm)
          have hik : i < (peel.take k).length := by rw [List.length_take]; omega
          simp only [List.getElem?_map, List.getElem?_eq_getElem hik, List.getElem_take,
            Option.map_some, Option.some.injEq] at h1
          exact h1
        have hnot_later : ∀ (j : ℕ) (hj : j < peel.length), k ≤ j → peel[j].2 ≠ parV := by
          intro j hj hkj
          by_cases hjeq : j = k
          · subst hjeq; exact (hpar_ne peel[j] (List.getElem_mem hj)).symm
          · exact (hord k j hklt hj (by omega)).1
        simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and] at hU hU₁
        cases hpar : parV with
        | inl x =>
          by_cases hx1 : x = s
          · subst hx1; simp [uLevel]
          · by_cases hx2 : x = l
            · subst hx2; simp [uLevel, hx1]
            · set xint : LInt m s l := ⟨x, hx1, hx2⟩
              by_cases hxA : xint ∈ A
              · rcases hcoverL xint hxA with ⟨p, hp, hp2⟩
                rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
                have hik : i < k := by
                  by_contra hge
                  exact hnot_later i hi (by omega) (hp2.trans hpar.symm)
                have h := hagree_take i hik
                rwa [hp2] at h
              · simp only [uLevel, Sum.elim_inl, hx1, hx2, ↓reduceDIte]
                have heq1 : U.1 xint = U₁.1 xint := (hU.1 xint hxA).trans (hU₁.1 xint hxA).symm
                exact Prod.ext (Fin.ext (by simp [xint, heq1])) (by simp [xint, heq1])
        | inr y =>
          by_cases hy1 : y = t
          · subst hy1; simp [uLevel]
          · by_cases hy2 : y = r
            · subst hy2; simp [uLevel, hy1]
            · set yint : RInt m t r := ⟨y, hy1, hy2⟩
              by_cases hyB : yint ∈ B
              · rcases hcoverR yint hyB with ⟨p, hp, hp2⟩
                rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
                have hik : i < k := by
                  by_contra hge
                  exact hnot_later i hi (by omega) (hp2.trans hpar.symm)
                have h := hagree_take i hik
                rwa [hp2] at h
              · simp only [uLevel, Sum.elim_inr, hy1, hy2, ↓reduceDIte]
                have heq2 : U.2 yint = U₁.2 yint := (hU.2.1 yint hyB).trans (hU₁.2.1 yint hyB).symm
                exact Prod.ext (Fin.ext (by simp [yint, heq2])) (by simp [yint, heq2])
      let target := Finset.univ.filter (fun q : Fin (len m + 1) × Fin 2 =>
        adjLvl (uLevel U₁ parV).1.val q.1.val)
      have hsub : curImg.filter (fun l => dropLast l = pref) ⊆
          target.image (fun q => pref ++ [q]) := by
        intro l hl
        simp only [Finset.mem_filter] at hl
        rcases Finset.mem_image.1 hl.1 with ⟨U, hU, rfl⟩
        have hUpref : (peel.take k).map (fun p => uLevel U p.2) = pref := by
          simpa [dropLast, ← List.map_take, List.take_take] using hl.2
        have hpar_eq := hpar_same U hU hUpref
        have hdist : adjLvl (uLevel U parV).1.val (uLevel U chV).1.val :=
          (Finset.mem_filter.1 hU).2.2.2 peel[k] (List.getElem_mem hklt)
        rw [hpar_eq] at hdist
        refine Finset.mem_image.2 ⟨uLevel U chV, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdist⟩, ?_⟩
        rw [← hUpref, List.take_succ_eq_append_getElem hklt, List.map_append, List.map_singleton]
      calc (curImg.filter (fun l => dropLast l = pref)).card
          ≤ (target.image (fun q => pref ++ [q])).card := Finset.card_le_card hsub
        _ ≤ target.card := Finset.card_image_le
        _ ≤ 4 := card_adj_level_pairs m (uLevel U₁ parV).1.val
    calc curImg.card
        = prevImg.sum (fun pref => (curImg.filter (fun l => dropLast l = pref)).card) :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ prevImg.sum (fun _ => 4) := Finset.sum_le_sum hfiber_le
      _ = prevImg.card * 4 := by simp
      _ ≤ 4 ^ k * 4 := Nat.mul_le_mul_right 4 hprev
      _ = 4 ^ (k + 1) := by ring

lemma goodScaff_card_bound {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (h : ℕ) (H : Finset (E m)) (hcard : H.card = h) (hlt : h < len m) :
    h.factorial * (Finset.univ.filter (fun U : Scaff m s l t r => hitsDistinctGaps H U)).card ≤
    8 ^ h * Fintype.card (Scaff m s l t r) := by
  let G := Finset.univ.filter (fun U : Scaff m s l t r => hitsDistinctGaps H U)
  by_cases hG : G.Nonempty
  · rcases hG with ⟨U₀, hU₀_mem⟩
    have hU₀ : hitsDistinctGaps H U₀ := (Finset.mem_filter.1 hU₀_mem).2
    rcases exists_peelOrder hsl htr h H hcard hlt U₀ hU₀ with
      ⟨peel, hplen, hpedge, hpnt, hpord⟩
    let A : Finset (LInt m s l) :=
      Finset.univ.filter (fun x => ∃ p ∈ peel, p.2 = Sum.inl x.val)
    let B : Finset (RInt m t r) :=
      Finset.univ.filter (fun y => ∃ p ∈ peel, p.2 = Sum.inr y.val)
    have hAB_sum : A.card + B.card = h := by
      have hp_inj : ∀ (i j : ℕ) (hi : i < peel.length) (hj : j < peel.length),
          peel[i].2 = peel[j].2 → i = j := by
        intro i j hi hj heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact (hpord i j hi hj hlt').2 heq.symm
        · exact (hpord j i hj hi hgt').2 heq
      let chSet : Finset (V m ⊕ V m) :=
        (Finset.univ : Finset (Fin peel.length)).image (fun i => peel[i.val].2)
      have hch_card : chSet.card = h := by
        rw [Finset.card_image_of_injective]
        · simp [hplen, hcard]
        · intro i j heq
          exact Fin.ext (hp_inj i.val j.val i.isLt j.isLt heq)
      have hch_eq : chSet = A.image (fun x => Sum.inl x.val) ∪ B.image (fun y => Sum.inr y.val) := by
        ext v
        simp only [chSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
          A, B, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          have hp_mem : peel[i.val] ∈ peel := List.getElem_mem i.isLt
          have hnt := hpnt peel[i.val] hp_mem
          unfold isTerm at hnt
          push Not at hnt
          cases hv : peel[i.val].2 with
          | inl x =>
            left
            have hx1 : x ≠ s := fun h1 => hnt.1 (hv.trans (congrArg Sum.inl h1))
            have hx2 : x ≠ l := fun h2 => hnt.2.1 (hv.trans (congrArg Sum.inl h2))
            exact ⟨⟨x, hx1, hx2⟩, ⟨peel[i.val], hp_mem, hv⟩, rfl⟩
          | inr y =>
            right
            have hy1 : y ≠ t := fun h1 => hnt.2.2.1 (hv.trans (congrArg Sum.inr h1))
            have hy2 : y ≠ r := fun h2 => hnt.2.2.2 (hv.trans (congrArg Sum.inr h2))
            exact ⟨⟨y, hy1, hy2⟩, ⟨peel[i.val], hp_mem, hv⟩, rfl⟩
        · rintro (⟨x, ⟨p, hp, hp2⟩, rfl⟩ | ⟨y, ⟨p, hp, hp2⟩, rfl⟩)
          · rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
            exact ⟨⟨i, hi⟩, hp2⟩
          · rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
            exact ⟨⟨i, hi⟩, hp2⟩
      have hdisj : Disjoint (A.image (fun x : LInt m s l => (Sum.inl x.val : V m ⊕ V m)))
          (B.image (fun y : RInt m t r => (Sum.inr y.val : V m ⊕ V m))) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        rcases Finset.mem_image.1 h1 with ⟨x, _, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨y, _, heq⟩
        exact absurd heq (by simp)
      have hcard_un : chSet.card = A.card + B.card := by
        rw [hch_eq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun x₁ x₂ h => Subtype.ext (Sum.inl.inj h)),
          Finset.card_image_of_injective _ (fun y₁ y₂ h => Subtype.ext (Sum.inr.inj h))]
      omega
    -- Projection onto non-child coordinates
    let proj : Scaff m s l t r →
        ({x : LInt m s l // x ∉ A} → Slot m) × ({y : RInt m t r // y ∉ B} → Slot m) :=
      fun U => (fun x => U.1 x.1, fun y => U.2 y.1)
    let Im := (Finset.univ : Finset (Scaff m s l t r)).image proj
    have hfib_total : ∀ y ∈ Im,
        (Finset.univ.filter (fun U : Scaff m s l t r => proj U = y)).card =
        A.card.factorial * B.card.factorial := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨U₁, _, rfl⟩
      have heq_f : Finset.univ.filter (fun U : Scaff m s l t r => proj U = proj U₁) =
          (Finset.univ.filter (fun e₁ : LInt m s l ≃ Slot m => ∀ x, x ∉ A → e₁ x = U₁.1 x)) ×ˢ
          (Finset.univ.filter (fun e₂ : RInt m t r ≃ Slot m => ∀ y, y ∉ B → e₂ y = U₁.2 y)) := by
        ext ⟨e₁, e₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, proj,
          Prod.mk.injEq, funext_iff, Subtype.forall]
      rw [heq_f, Finset.card_product, card_equiv_fiber A U₁.1, card_equiv_fiber B U₁.2]
    have hscaff_eq : Fintype.card (Scaff m s l t r) =
        Im.card * (A.card.factorial * B.card.factorial) := by
      calc Fintype.card (Scaff m s l t r)
          = (Finset.univ : Finset (Scaff m s l t r)).card := rfl
        _ = Im.sum (fun y => (Finset.univ.filter (fun U => proj U = y)).card) :=
            Finset.card_eq_sum_card_fiberwise (fun U _ => Finset.mem_image_of_mem proj (Finset.mem_univ U))
        _ = Im.sum (fun _ => A.card.factorial * B.card.factorial) := Finset.sum_congr rfl hfib_total
        _ = Im.card * (A.card.factorial * B.card.factorial) := by simp
    have hG_fib : ∀ y ∈ Im, (G.filter (fun U => proj U = y)).card ≤ 4 ^ h := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨U₁, _, rfl⟩
      have hsub : G.filter (fun U => proj U = proj U₁) ⊆
          Finset.univ.filter (fun U : Scaff m s l t r =>
            (∀ x, x ∉ A → U.1 x = U₁.1 x) ∧
            (∀ y, y ∉ B → U.2 y = U₁.2 y) ∧
            (∀ p ∈ peel, adjLvl (uLevel U p.1).1.val (uLevel U p.2).1.val)) := by
        intro U hU
        simp only [Finset.mem_filter, G, Finset.mem_univ, true_and] at hU ⊢
        rcases hU with ⟨hUhit, hUproj⟩
        have h1 : ∀ x, x ∉ A → U.1 x = U₁.1 x := fun x hx =>
          congrFun (congrArg Prod.fst hUproj) ⟨x, hx⟩
        have h2 : ∀ y, y ∉ B → U.2 y = U₁.2 y := fun y hy =>
          congrFun (congrArg Prod.snd hUproj) ⟨y, hy⟩
        refine ⟨h1, h2, fun p hp => ?_⟩
        rcases hpedge p hp with ⟨e, heH, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
        · rcases hUhit e heH with ⟨i, hei, _⟩
          rw [h1', h2']
          rcases (mem_gapSet_iff hsl htr U i e).1 hei with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]; left; simp
          · rw [ha, hb]; right; simp
        · rcases hUhit e heH with ⟨i, hei, _⟩
          rw [h1', h2']
          rcases (mem_gapSet_iff hsl htr U i e).1 hei with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]; right; simp
          · rw [ha, hb]; left; simp
      calc (G.filter (fun U => proj U = proj U₁)).card
          ≤ (Finset.univ.filter _).card := Finset.card_le_card hsub
        _ ≤ 4 ^ peel.length := by
            apply card_valid_fiber_le A B U₁ peel
            · intro x hx; exact (Finset.mem_filter.1 hx).2
            · intro y hy; exact (Finset.mem_filter.1 hy).2
            · exact hpord
            · intro p hp x hx; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, hx⟩
            · intro p hp y hy; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, hy⟩
            · intro p hp
              rcases hpedge p hp with ⟨e, _, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ <;> rw [h1', h2'] <;> simp
        _ = 4 ^ h := by rw [hplen, hcard]
    have hG_le : G.card ≤ Im.card * 4 ^ h := by
      calc G.card
          = Im.sum (fun y => (G.filter (fun U => proj U = y)).card) :=
            Finset.card_eq_sum_card_fiberwise (fun U _ => Finset.mem_image_of_mem proj (Finset.mem_univ U))
        _ ≤ Im.sum (fun _ => 4 ^ h) := Finset.sum_le_sum hG_fib
        _ = Im.card * 4 ^ h := by simp
    have hAB_le : A.card ≤ h := by omega
    have hB_eq : h - A.card = B.card := by omega
    have hfact : h.factorial = h.choose A.card * A.card.factorial * B.card.factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial hAB_le
      rw [hB_eq] at hc
      linarith
    have hch_le : h.choose A.card ≤ 2 ^ h := by
      have hsum : (Finset.range (h + 1)).sum (fun k => h.choose k) = 2 ^ h := Nat.sum_range_choose h
      have hmem : A.card ∈ Finset.range (h + 1) := Finset.mem_range.2 (by omega)
      calc h.choose A.card ≤ (Finset.range (h + 1)).sum (fun k => h.choose k) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        _ = 2 ^ h := hsum
    have h8 : 8 ^ h = 2 ^ h * 4 ^ h := by rw [← Nat.mul_pow]
    calc h.factorial * G.card
        = h.choose A.card * (A.card.factorial * B.card.factorial) * G.card := by rw [hfact]; ring
      _ ≤ h.choose A.card * (A.card.factorial * B.card.factorial) * (Im.card * 4 ^ h) :=
          Nat.mul_le_mul_left _ hG_le
      _ = h.choose A.card * 4 ^ h * (Im.card * (A.card.factorial * B.card.factorial)) := by ring
      _ = h.choose A.card * 4 ^ h * Fintype.card (Scaff m s l t r) := by rw [← hscaff_eq]
      _ ≤ 2 ^ h * 4 ^ h * Fintype.card (Scaff m s l t r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch_le)
      _ = 8 ^ h * Fintype.card (Scaff m s l t r) := by rw [h8]
  · have hG0 : G.card = 0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hG)
    rw [hG0, Nat.mul_zero]
    exact Nat.zero_le _

-- Double counting Touched scaffolds vs powersetCard h of W

lemma touched_card_bound {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r)
    (W : Finset (E m)) (h : ℕ) (hlt : h < len m) :
    h.factorial * (len m).choose h *
      (Finset.univ.filter (fun U : Scaff m s l t r => isTouched W U)).card ≤
    8 ^ h * W.card.choose h * Fintype.card (Scaff m s l t r) := by
  let T := Finset.univ.filter (fun U : Scaff m s l t r => isTouched W U)
  let PH := W.powersetCard h
  have hper_U : ∀ U ∈ T, (len m).choose h ≤
      (PH.filter (fun H => hitsDistinctGaps H U)).card := by
    intro U hU
    have htch : isTouched W U := (Finset.mem_filter.1 hU).2
    let pick : Fin (len m) → E m := fun i => Classical.choose (htch i)
    have hpick_W : ∀ i, pick i ∈ W := fun i => (Classical.choose_spec (htch i)).1
    have hpick_gap : ∀ i, pick i ∈ gapSet U i := fun i => (Classical.choose_spec (htch i)).2
    have hpick_inj : Function.Injective pick := by
      intro i₁ i₂ heq
      by_contra hne
      exact Finset.disjoint_left.1 (gapSet_disjoint hsl htr U hne) (hpick_gap i₁) (heq ▸ hpick_gap i₂)
    let f : Finset (Fin (len m)) → Finset (E m) := fun I => I.image pick
    have hf_inj : Function.Injective f := by
      intro I₁ I₂ heq
      dsimp [f] at heq
      ext i
      constructor
      · intro hi
        have hmem : pick i ∈ I₂.image pick := heq ▸ Finset.mem_image_of_mem pick hi
        rcases Finset.mem_image.1 hmem with ⟨j, hj, hjeq⟩
        exact hpick_inj hjeq ▸ hj
      · intro hi
        have hmem : pick i ∈ I₁.image pick := heq.symm ▸ Finset.mem_image_of_mem pick hi
        rcases Finset.mem_image.1 hmem with ⟨j, hj, hjeq⟩
        exact hpick_inj hjeq ▸ hj
    have hsub : ((Finset.univ : Finset (Fin (len m))).powersetCard h).image f ⊆
        PH.filter (fun H => hitsDistinctGaps H U) := by
      intro H hH
      rcases Finset.mem_image.1 hH with ⟨I, hI, rfl⟩
      rcases Finset.mem_powersetCard.1 hI with ⟨_, hIcard⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
      · intro e he
        rcases Finset.mem_image.1 he with ⟨i, _, rfl⟩
        exact hpick_W i
      · rw [Finset.card_image_of_injective _ hpick_inj, hIcard]
      · intro e he
        rcases Finset.mem_image.1 he with ⟨i, hi, rfl⟩
        refine ⟨i, hpick_gap i, fun e' he' he'gap => ?_⟩
        rcases Finset.mem_image.1 he' with ⟨j, _, rfl⟩
        have hij : j = i := by
          by_contra hne
          exact Finset.disjoint_left.1 (gapSet_disjoint hsl htr U hne) (hpick_gap j) he'gap
        rw [hij]
    calc (len m).choose h
        = ((Finset.univ : Finset (Fin (len m))).powersetCard h).card := by simp
      _ = (((Finset.univ : Finset (Fin (len m))).powersetCard h).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (PH.filter (fun H => hitsDistinctGaps H U)).card := Finset.card_le_card hsub
  have hdouble : (len m).choose h * T.card ≤
      PH.sum (fun H => (Finset.univ.filter (fun U : Scaff m s l t r => hitsDistinctGaps H U)).card) := by
    calc (len m).choose h * T.card
        = T.sum (fun _ => (len m).choose h) := by simp [Nat.mul_comm]
      _ ≤ T.sum (fun U => (PH.filter (fun H => hitsDistinctGaps H U)).card) :=
          Finset.sum_le_sum hper_U
      _ = T.sum (fun U => PH.sum (fun H => if hitsDistinctGaps H U then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro U _; rw [Finset.card_filter]
      _ = PH.sum (fun H => T.sum (fun U => if hitsDistinctGaps H U then 1 else 0)) :=
          Finset.sum_comm
      _ ≤ PH.sum (fun H => (Finset.univ : Finset (Scaff m s l t r)).sum
            (fun U => if hitsDistinctGaps H U then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro H _
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ T)
      _ = PH.sum (fun H => (Finset.univ.filter (fun U : Scaff m s l t r => hitsDistinctGaps H U)).card) := by
          apply Finset.sum_congr rfl; intro H _; rw [Finset.card_filter]
  calc h.factorial * (len m).choose h * T.card
      = h.factorial * ((len m).choose h * T.card) := by ring
    _ ≤ h.factorial * PH.sum (fun H =>
          (Finset.univ.filter (fun U : Scaff m s l t r => hitsDistinctGaps H U)).card) :=
        Nat.mul_le_mul_left _ hdouble
    _ = PH.sum (fun H => h.factorial *
          (Finset.univ.filter (fun U : Scaff m s l t r => hitsDistinctGaps H U)).card) := by
        rw [Finset.mul_sum]
    _ ≤ PH.sum (fun _ => 8 ^ h * Fintype.card (Scaff m s l t r)) := by
        apply Finset.sum_le_sum
        intro H hH
        exact goodScaff_card_bound hsl htr h H (Finset.mem_powersetCard.1 hH).2 hlt
    _ = PH.card * (8 ^ h * Fintype.card (Scaff m s l t r)) := by simp
    _ = 8 ^ h * W.card.choose h * Fintype.card (Scaff m s l t r) := by
        simp only [PH, Finset.card_powersetCard]; ring

-- Main theorem

lemma core {m : ℕ} {s l t r : V m} (hsl : s ≠ l) (htr : t ≠ r) :
    let F := Finset.univ.filter (isPathGraph s l t r)
    0 < F.card ∧ 2 * (F.filter (isGood s t)).card = F.card ∧
    ∀ P Z : Finset (E m), ∀ h : ℕ, h < len m →
      let W := (P ∪ Z).card
      let C := F.filter (fun D => P ⊆ D ∧ Disjoint Z D)
      let yes := (C.filter (isGood s t)).card
      let gap := (2 * yes - C.card) + (C.card - 2 * yes)
      let scale := h.factorial * (len m).choose h
      2 ^ len m * scale * gap ≤ F.card * min scale (8 ^ h * W.choose h) := by
  classical
  intro F
  have hmaps_F : ∀ p ∈ (Finset.univ : Finset (Scaff m s l t r × (Fin (len m) → Bool))),
      graphOf p.1 p.2 ∈ F := by
    intro p _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, graphOf_isPathGraph hsl htr p.1 p.2⟩
  have hF_count : F.card * 2 ^ (2 * m) = Fintype.card (Scaff m s l t r) * 2 ^ len m := by
    have h1 : (Finset.univ : Finset (Scaff m s l t r × (Fin (len m) → Bool))).card =
        F.sum (fun D => (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
          graphOf p.1 p.2 = D)).card) :=
      Finset.card_eq_sum_card_fiberwise hmaps_F
    have h2 : F.sum (fun D => (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
        graphOf p.1 p.2 = D)).card) = F.sum (fun _ => 2 ^ (2 * m)) := by
      apply Finset.sum_congr rfl
      intro D hD
      exact graphOf_fiber_card hsl htr D (Finset.mem_filter.1 hD).2
    rw [h2, Finset.sum_const, smul_eq_mul] at h1
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at h1
    rw [← Fintype.card_prod] at h1
    exact h1.symm
  have hpow : 2 ^ len m = 2 * 2 ^ (2 * m) := by
    unfold len; rw [pow_succ, Nat.mul_comm]
  have hF_eq : F.card = 2 * Fintype.card (Scaff m s l t r) := by
    rw [hpow] at hF_count
    have hpos : 0 < 2 ^ (2 * m) := pow_pos (by omega) _
    have hmul : F.card * 2 ^ (2 * m) = (2 * Fintype.card (Scaff m s l t r)) * 2 ^ (2 * m) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hF_pos : 0 < F.card := by
    rw [hF_eq]
    have := card_Scaff_pos hsl htr
    omega
  -- Balance of good on F
  have hbal : 2 * (F.filter (isGood s t)).card = F.card := by
    let FG := F.filter (isGood s t)
    have hfg_count : FG.card * 2 ^ (2 * m) =
        (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
          par p.2 (len m) = 1)).card := by
      have hmaps : ∀ p ∈ Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
          par p.2 (len m) = 1), graphOf p.1 p.2 ∈ FG := by
        intro p hp
        have hp1 : par p.2 (len m) = 1 := (Finset.mem_filter.1 hp).2
        exact Finset.mem_filter.2 ⟨hmaps_F p (Finset.mem_univ _),
          (graphOf_isGood_iff hsl htr p.1 p.2).2 hp1⟩
      have h1 := Finset.card_eq_sum_card_fiberwise hmaps
      have h2 : FG.sum (fun D => ((Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
            par p.2 (len m) = 1)).filter (fun p => graphOf p.1 p.2 = D)).card) =
          FG.sum (fun _ => 2 ^ (2 * m)) := by
        apply Finset.sum_congr rfl
        intro D hD
        rcases Finset.mem_filter.1 hD with ⟨hDF, hDgood⟩
        have hfeq : (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
              par p.2 (len m) = 1)).filter (fun p => graphOf p.1 p.2 = D) =
            Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
              graphOf p.1 p.2 = D) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro heq
          exact (graphOf_isGood_iff hsl htr p.1 p.2).1 (heq.symm ▸ hDgood)
        rw [hfeq]
        exact graphOf_fiber_card hsl htr D (Finset.mem_filter.1 hDF).2
      rw [h2, Finset.sum_const, smul_eq_mul] at h1
      exact h1.symm
    let i0 : Fin (len m) := ⟨0, by unfold len; omega⟩
    let sw : Scaff m s l t r × (Fin (len m) → Bool) → Scaff m s l t r × (Fin (len m) → Bool) :=
      fun p => (p.1, Function.update p.2 i0 (!p.2 i0))
    have hsw_inv : ∀ p, sw (sw p) = p := by
      intro ⟨U, σ⟩
      apply Prod.ext
      · rfl
      · funext i
        by_cases hi : i = i0
        · subst hi; simp [sw]
        · simp [sw, hi]
    have hhalf : 2 * (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
          par p.2 (len m) = 1)).card =
        (Finset.univ : Finset (Scaff m s l t r × (Fin (len m) → Bool))).card := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) => par p.2 (len m) = 1))
          (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) => par p.2 (len m) ≠ 1)) :=
        Finset.disjoint_filter.2 (fun _ _ h1 h2 => h2 h1)
      have hun : (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) => par p.2 (len m) = 1)) ∪
          (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) => par p.2 (len m) ≠ 1)) =
          Finset.univ := by
        ext p; simp; exact Classical.em _
      have heq_other : (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) => par p.2 (len m) = 1)).card =
          (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) => par p.2 (len m) ≠ 1)).card := by
        apply Finset.card_bij (fun p _ => sw p)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simp only [sw, par_flip_last, hp]; decide
        · intro p₁ _ p₂ _ h
          have := congrArg sw h
          rwa [hsw_inv, hsw_inv] at this
        · intro p hp
          refine ⟨sw p, ?_, hsw_inv p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases fin2_cases (par p.2 (len m)) with h0 | h1
          · simp [sw, par_flip_last, h0]
          · exact absurd h1 hp
      have hcard_u : (Finset.univ : Finset (Scaff m s l t r × (Fin (len m) → Bool))).card =
          (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) => par p.2 (len m) = 1)).card +
          (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) => par p.2 (len m) ≠ 1)).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      omega
    have htot : (Finset.univ : Finset (Scaff m s l t r × (Fin (len m) → Bool))).card =
        F.card * 2 ^ (2 * m) := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      rw [← Fintype.card_prod]
      exact hF_count.symm
    have hpos : 0 < 2 ^ (2 * m) := pow_pos (by omega) _
    have hmul : (2 * FG.card) * 2 ^ (2 * m) = F.card * 2 ^ (2 * m) := by
      calc (2 * FG.card) * 2 ^ (2 * m) = 2 * (FG.card * 2 ^ (2 * m)) := by ring
        _ = 2 * (Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
              par p.2 (len m) = 1)).card := by rw [hfg_count]
        _ = (Finset.univ : Finset (Scaff m s l t r × (Fin (len m) → Bool))).card := hhalf
        _ = F.card * 2 ^ (2 * m) := htot
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  refine ⟨hF_pos, hbal, ?_⟩
  intro P Z h hlt W C yes gap scale
  -- Relate signed sum over C to sum over Scaff × (Fin len → Bool)
  let sgnD : Finset (E m) → ℤ := fun D => if isGood s t D then 1 else -1
  let sgnP : Scaff m s l t r × (Fin (len m) → Bool) → ℤ :=
    fun p => if par p.2 (len m) = 1 then 1 else -1
  have hsumC : C.sum sgnD = 2 * (yes : ℤ) - (C.card : ℤ) := by
    have h1 : C.sum sgnD = (C.filter (isGood s t)).sum (fun _ => (1 : ℤ)) +
        (C.filter (fun D => ¬ isGood s t D)).sum (fun _ => (-1 : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not C (isGood s t) sgnD]
      congr 1
      · apply Finset.sum_congr rfl; intro D hD; simp [sgnD, (Finset.mem_filter.1 hD).2]
      · apply Finset.sum_congr rfl; intro D hD; simp [sgnD, (Finset.mem_filter.1 hD).2]
    have hcard_split : (C.filter (isGood s t)).card + (C.filter (fun D => ¬ isGood s t D)).card = C.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 (fun _ _ h1 h2 => h2 h1))]
      congr 1; ext D; simp; tauto
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h1
    change C.sum sgnD = 2 * ((C.filter (isGood s t)).card : ℤ) - (C.card : ℤ)
    omega
  let PC := Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
    P ⊆ graphOf p.1 p.2 ∧ Disjoint Z (graphOf p.1 p.2))
  have hsum_fiber : PC.sum sgnP = (2 ^ (2 * m) : ℤ) * C.sum sgnD := by
    have hmaps : ∀ p ∈ PC, graphOf p.1 p.2 ∈ C := by
      intro p hp
      have hcond := (Finset.mem_filter.1 hp).2
      exact Finset.mem_filter.2 ⟨hmaps_F p (Finset.mem_univ _), hcond⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    rcases Finset.mem_filter.1 hD with ⟨hDF, hDcond⟩
    have hfeq : PC.filter (fun p => graphOf p.1 p.2 = D) =
        Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
          graphOf p.1 p.2 = D) := by
      ext p
      simp only [Finset.mem_filter, PC, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro heq; rw [heq]; exact hDcond
    rw [hfeq]
    have hval : ∀ p ∈ Finset.univ.filter (fun p : Scaff m s l t r × (Fin (len m) → Bool) =>
        graphOf p.1 p.2 = D), sgnP p = sgnD D := by
      intro p hp
      have heq : graphOf p.1 p.2 = D := (Finset.mem_filter.1 hp).2
      dsimp [sgnP, sgnD]
      have hiff := graphOf_isGood_iff hsl htr p.1 p.2
      rw [heq] at hiff
      by_cases hg : isGood s t D
      · rw [if_pos hg, if_pos (hiff.1 hg)]
      · rw [if_neg hg, if_neg (fun h => hg (hiff.2 h))]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
      graphOf_fiber_card hsl htr D (Finset.mem_filter.1 hDF).2]
    push_cast; rfl
  have hsum_split : PC.sum sgnP =
      (Finset.univ : Finset (Scaff m s l t r)).sum (fun U =>
        (Finset.univ.filter (fun σ : Fin (len m) → Bool =>
          P ⊆ graphOf U σ ∧ Disjoint Z (graphOf U σ))).sum
        (fun σ => if par σ (len m) = 1 then (1 : ℤ) else -1)) := by
    have h1 : PC.sum sgnP =
        (Finset.univ : Finset (Scaff m s l t r × (Fin (len m) → Bool))).sum
          (fun p => if P ⊆ graphOf p.1 p.2 ∧ Disjoint Z (graphOf p.1 p.2) then sgnP p else 0) :=
      Finset.sum_filter _ _
    rw [h1, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro U _
    rw [Finset.sum_filter]
  have habs_le : (2 ^ (2 * m) : ℤ) * (gap : ℤ) ≤
      ((Finset.univ.filter (fun U : Scaff m s l t r => isTouched (P ∪ Z) U)).card : ℤ) := by
    have hgap_int : (gap : ℤ) = |2 * (yes : ℤ) - (C.card : ℤ)| := by
      dsimp [gap]
      rcases le_total (2 * yes) C.card with hle | hge
      · have h1 : 2 * yes - C.card = 0 := Nat.sub_eq_zero_of_le hle
        rw [h1, abs_of_nonpos (by omega)]
        omega
      · have h1 : C.card - 2 * yes = 0 := Nat.sub_eq_zero_of_le hge
        rw [h1, abs_of_nonneg (by omega)]
        omega
    have hpow_nonneg : (0 : ℤ) ≤ (2 ^ (2 * m) : ℤ) := by positivity
    calc (2 ^ (2 * m) : ℤ) * (gap : ℤ)
        = |(2 ^ (2 * m) : ℤ) * (2 * (yes : ℤ) - (C.card : ℤ))| := by
          rw [hgap_int, abs_mul, abs_of_nonneg hpow_nonneg]
      _ = |PC.sum sgnP| := by rw [← hsumC, ← hsum_fiber]
      _ = |(Finset.univ : Finset (Scaff m s l t r)).sum (fun U =>
            (Finset.univ.filter (fun σ : Fin (len m) → Bool =>
              P ⊆ graphOf U σ ∧ Disjoint Z (graphOf U σ))).sum
            (fun σ => if par σ (len m) = 1 then (1 : ℤ) else -1))| := by rw [hsum_split]
      _ ≤ (Finset.univ : Finset (Scaff m s l t r)).sum (fun U =>
            |(Finset.univ.filter (fun σ : Fin (len m) → Bool =>
              P ⊆ graphOf U σ ∧ Disjoint Z (graphOf U σ))).sum
            (fun σ => if par σ (len m) = 1 then (1 : ℤ) else -1)|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.univ : Finset (Scaff m s l t r)).sum (fun U =>
            if isTouched (P ∪ Z) U then (1 : ℤ) else 0) :=
          Finset.sum_le_sum (fun U _ => inner_signed_sum_bound hsl htr P Z U)
      _ = ((Finset.univ.filter (fun U : Scaff m s l t r => isTouched (P ∪ Z) U)).card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hgap_nat : 2 ^ (2 * m) * gap ≤
      (Finset.univ.filter (fun U : Scaff m s l t r => isTouched (P ∪ Z) U)).card := by
    exact_mod_cast habs_le
  have hbranch1 : 2 ^ len m * scale * gap ≤ F.card * scale := by
    have htle : (Finset.univ.filter (fun U : Scaff m s l t r => isTouched (P ∪ Z) U)).card ≤
        Fintype.card (Scaff m s l t r) := Finset.card_le_univ _
    have h1 : 2 ^ len m * gap ≤ F.card := by
      rw [hpow, hF_eq]
      calc 2 * 2 ^ (2 * m) * gap = 2 * (2 ^ (2 * m) * gap) := by ring
        _ ≤ 2 * (Finset.univ.filter (fun U : Scaff m s l t r => isTouched (P ∪ Z) U)).card :=
            Nat.mul_le_mul_left 2 hgap_nat
        _ ≤ 2 * Fintype.card (Scaff m s l t r) := Nat.mul_le_mul_left 2 htle
    calc 2 ^ len m * scale * gap = (2 ^ len m * gap) * scale := by ring
      _ ≤ F.card * scale := Nat.mul_le_mul_right scale h1
  have hbranch2 : 2 ^ len m * scale * gap ≤ F.card * (8 ^ h * W.choose h) := by
    have htch_bd := touched_card_bound hsl htr (P ∪ Z) h hlt
    rw [hpow, hF_eq]
    calc 2 * 2 ^ (2 * m) * scale * gap
        = 2 * (scale * (2 ^ (2 * m) * gap)) := by ring
      _ ≤ 2 * (scale * (Finset.univ.filter (fun U : Scaff m s l t r => isTouched (P ∪ Z) U)).card) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left scale hgap_nat)
      _ ≤ 2 * (8 ^ h * W.choose h * Fintype.card (Scaff m s l t r)) :=
          Nat.mul_le_mul_left 2 htch_bd
      _ = 2 * Fintype.card (Scaff m s l t r) * (8 ^ h * W.choose h) := by ring
  rcases le_total scale (8 ^ h * W.choose h) with hle | hle
  · rw [min_eq_left hle]; exact hbranch1
  · rw [min_eq_right hle]; exact hbranch2

theorem main :
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  0 < F.card ∧ 2*(F.filter good).card = F.card ∧
  ∀ P Z : Finset E, ∀ h : ℕ, h < len →
    let W := (P ∪ Z).card
    let C := F.filter (fun D => P ⊆ D ∧ Disjoint Z D)
    let yes := (C.filter good).card
    let gap := (2*yes-C.card)+(C.card-2*yes)
    let scale := h.factorial * len.choose h
    2^len * scale * gap ≤ F.card * min scale (8^h * W.choose h) := by
  intro m len' n' V' E' s l t r hsl htr F' good'
  rcases core (m := m) (s := s) (l := l) (t := t) (r := r) hsl htr with ⟨hpos, hbal, hbound⟩
  have hFeq : F' = Finset.univ.filter (isPathGraph s l t r) := by
    ext D
    simp only [F', Finset.mem_filter, Finset.mem_univ, true_and, isPathGraph, len', n', V', E']
  refine ⟨?_, ?_, ?_⟩
  · rw [hFeq]; exact hpos
  · trans (2 * ((Finset.univ.filter (isPathGraph s l t r)).filter (isGood s t)).card)
    · congr 2
    · rw [hbal, ← hFeq]
  · intro P Z h hlt W' C' yes' gap' scale'
    have hWeq : W' = (P ∪ Z).card := by
      dsimp only [W']
      congr 1; ext e; simp
    have hCeq : C' = (Finset.univ.filter (isPathGraph s l t r)).filter
        (fun D => P ⊆ D ∧ Disjoint Z D) := by
      ext D
      simp only [C', Finset.mem_filter, hFeq]
    have hyeseq : yes' = ((Finset.univ.filter (isPathGraph s l t r)).filter
        (fun D => P ⊆ D ∧ Disjoint Z D) |>.filter (isGood s t)).card := by
      dsimp only [yes']
      congr 1
      ext D
      simp only [Finset.mem_filter, hCeq]
      rfl
    have hbd := hbound P Z h hlt
    dsimp only [gap', scale']
    rw [hFeq, hWeq, hCeq, hyeseq]
    exact hbd

end PEqualNP.Outside.L_lib_3039_aux

theorem PEqualNP.Outside.L_lib_3039 :
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  0 < F.card ∧ 2*(F.filter good).card = F.card ∧
  ∀ P Z : Finset E, ∀ h : ℕ, h < len →
    let W := (P ∪ Z).card
    let C := F.filter (fun D => P ⊆ D ∧ Disjoint Z D)
    let yes := (C.filter good).card
    let gap := (2*yes-C.card)+(C.card-2*yes)
    let scale := h.factorial * len.choose h
    2^len * scale * gap ≤ F.card * min scale (8^h * W.choose h) :=
  PEqualNP.Outside.L_lib_3039_aux.main

