import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3013_aux

abbrev b0 : Fin 3 := (0 : Fin 3)
abbrev b1 : Fin 3 := (1 : Fin 3)
abbrev b2 : Fin 3 := (2 : Fin 3)

lemma b0_val : b0.val = 0 := rfl
lemma b1_val : b1.val = 1 := rfl
lemma b2_val : b2.val = 2 := rfl

lemma eq3_fin3 (a b x y : Fin 3) (h1 : a ≠ b) (h2 : a ≠ x) (h3 : b ≠ x)
    (h4 : a ≠ y) (h5 : b ≠ y) : y = x := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have hx := x.isLt
  have hy := y.isLt
  have h1' : a.val ≠ b.val := fun e => h1 (Fin.ext e)
  have h2' : a.val ≠ x.val := fun e => h2 (Fin.ext e)
  have h3' : b.val ≠ x.val := fun e => h3 (Fin.ext e)
  have h4' : a.val ≠ y.val := fun e => h4 (Fin.ext e)
  have h5' : b.val ≠ y.val := fun e => h5 (Fin.ext e)
  omega

def col0 (b : Bool) : Fin 3 := if b then b2 else b1

def colP (p : Equiv.Perm (Fin 3)) (b : Bool) : Fin 3 := p (col0 b)

lemma colP_ne_b0 (p : Equiv.Perm (Fin 3)) (b : Bool) : colP p b ≠ p b0 := by
  intro h
  have h1 : col0 b = b0 := p.injective h
  cases b <;> simp [col0, b0, b1, b2] at h1

lemma colP_inj (p : Equiv.Perm (Fin 3)) {a b : Bool} (h : colP p a = colP p b) : a = b := by
  have h1 : col0 a = col0 b := p.injective h
  cases a <;> cases b <;> simp [col0, b1, b2] at h1 ⊢

lemma eq_colP_of_ne_b0 (p : Equiv.Perm (Fin 3)) {x : Fin 3} (hx : x ≠ p b0) :
    ∃ b : Bool, x = colP p b := by
  have hne : p.symm x ≠ b0 := by
    intro h
    apply hx
    have := congrArg p h
    simpa using this
  have hcases : p.symm x = b1 ∨ p.symm x = b2 := by
    generalize hq : p.symm x = q at hne ⊢
    fin_cases q
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with h1 | h2
  · exact ⟨false, by simp [colP, col0, ← h1]⟩
  · exact ⟨true, by simp [colP, col0, ← h2]⟩

lemma colP_not_eq (p : Equiv.Perm (Fin 3)) {x : Fin 3} {b : Bool}
    (hx0 : x ≠ p b0) (hxb : x ≠ colP p b) : x = colP p (!b) := by
  obtain ⟨c, rfl⟩ := eq_colP_of_ne_b0 p hx0
  cases b <;> cases c <;> simp_all

def helperVal (c : Fin 3) (bit : Bool) : Fin 3 × Fin 3 :=
  if bit then (c + 1, c + 2) else (c + 2, c + 1)

lemma helperVal_ok (c : Fin 3) (bit : Bool) :
    (helperVal c bit).1 ≠ (helperVal c bit).2 ∧
    (helperVal c bit).1 ≠ c ∧ (helperVal c bit).2 ≠ c := by
  cases bit <;> fin_cases c <;> decide

def helperEquiv (c : Fin 3) :
    {ab : Fin 3 × Fin 3 // ab.1 ≠ ab.2 ∧ ab.1 ≠ c ∧ ab.2 ≠ c} ≃ Bool where
  toFun ab := decide (ab.1.1 = c + 1)
  invFun bit := ⟨helperVal c bit, helperVal_ok c bit⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, h1, h2, h3⟩
    apply Subtype.ext
    have hall : ∀ c a b : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        helperVal c (decide (a = c + 1)) = (a, b) := by decide
    exact hall c a b h1 h2 h3
  right_inv := by
    intro bit
    cases bit <;> fin_cases c <;> decide

abbrev nae (a b c : Bool) : Prop := ¬(a = b ∧ b = c)

def triSol0 (a b c bit : Bool) : Fin 3 → Fin 3 :=
  match a, b, c, bit with
  | false, false, true, false => ![b0, b2, b1]
  | false, false, true, true => ![b2, b0, b1]
  | false, true, false, false => ![b0, b1, b2]
  | false, true, false, true => ![b2, b1, b0]
  | true, false, false, false => ![b1, b0, b2]
  | true, false, false, true => ![b1, b2, b0]
  | true, true, false, false => ![b0, b1, b2]
  | true, true, false, true => ![b1, b0, b2]
  | true, false, true, false => ![b0, b2, b1]
  | true, false, true, true => ![b1, b2, b0]
  | false, true, true, false => ![b2, b0, b1]
  | false, true, true, true => ![b2, b1, b0]
  | false, false, false, _ => ![b0, b1, b2]
  | true, true, true, _ => ![b0, b1, b2]

def triBit0 (a b c : Bool) (t : Fin 3 → Fin 3) : Bool :=
  match a, b, c with
  | false, false, true => decide (t 0 = b2)
  | false, true, false => decide (t 0 = b2)
  | true, false, false => decide (t 1 = b2)
  | true, true, false => decide (t 0 = b1)
  | true, false, true => decide (t 0 = b1)
  | false, true, true => decide (t 1 = b1)
  | _, _, _ => false

lemma triSol0_ok (a b c bit : Bool) (h : nae a b c) :
    triSol0 a b c bit 0 ≠ triSol0 a b c bit 1 ∧
    triSol0 a b c bit 1 ≠ triSol0 a b c bit 2 ∧
    triSol0 a b c bit 0 ≠ triSol0 a b c bit 2 ∧
    triSol0 a b c bit 0 ≠ col0 a ∧
    triSol0 a b c bit 1 ≠ col0 b ∧
    triSol0 a b c bit 2 ≠ col0 c := by
  cases a <;> cases b <;> cases c
  · exact absurd ⟨rfl, rfl⟩ h
  · cases bit <;> decide
  · cases bit <;> decide
  · cases bit <;> decide
  · cases bit <;> decide
  · cases bit <;> decide
  · cases bit <;> decide
  · exact absurd ⟨rfl, rfl⟩ h

lemma tri_left_inv0 (a b c : Bool) (h : nae a b c) (t : Fin 3 → Fin 3)
    (h01 : t 0 ≠ t 1) (h12 : t 1 ≠ t 2) (h02 : t 0 ≠ t 2)
    (ha : t 0 ≠ col0 a) (hb : t 1 ≠ col0 b) (hc : t 2 ≠ col0 c) :
    triSol0 a b c (triBit0 a b c t) = t := by
  have hall : ∀ a b c : Bool, ∀ v0 v1 v2 : Fin 3,
      nae a b c → v0 ≠ v1 → v1 ≠ v2 → v0 ≠ v2 →
      v0 ≠ col0 a → v1 ≠ col0 b → v2 ≠ col0 c →
      triSol0 a b c (triBit0 a b c ![v0, v1, v2]) 0 = v0 ∧
      triSol0 a b c (triBit0 a b c ![v0, v1, v2]) 1 = v1 ∧
      triSol0 a b c (triBit0 a b c ![v0, v1, v2]) 2 = v2 := by
    decide
  have htEq : ![t 0, t 1, t 2] = t := by
    funext i; fin_cases i <;> rfl
  have hres := hall a b c (t 0) (t 1) (t 2) h h01 h12 h02 ha hb hc
  rw [htEq] at hres
  funext i
  fin_cases i
  · exact hres.1
  · exact hres.2.1
  · exact hres.2.2

lemma tri_right_inv0 (a b c bit : Bool) (h : nae a b c) :
    triBit0 a b c (triSol0 a b c bit) = bit := by
  have hall : ∀ a b c bit : Bool, nae a b c → triBit0 a b c (triSol0 a b c bit) = bit := by
    decide
  exact hall a b c bit h

lemma tri_implies_nae0 (a b c : Bool) (t : Fin 3 → Fin 3)
    (h01 : t 0 ≠ t 1) (h12 : t 1 ≠ t 2) (h02 : t 0 ≠ t 2)
    (ha : t 0 ≠ col0 a) (hb : t 1 ≠ col0 b) (hc : t 2 ≠ col0 c) : nae a b c := by
  have hall : ∀ a b c : Bool, ∀ v0 v1 v2 : Fin 3,
      v0 ≠ v1 → v1 ≠ v2 → v0 ≠ v2 →
      v0 ≠ col0 a → v1 ≠ col0 b → v2 ≠ col0 c → nae a b c := by
    decide
  exact hall a b c (t 0) (t 1) (t 2) h01 h12 h02 ha hb hc

def triEquiv (p : Equiv.Perm (Fin 3)) (a b c : Bool) (h : nae a b c) :
    {t : Fin 3 → Fin 3 // t 0 ≠ t 1 ∧ t 1 ≠ t 2 ∧ t 0 ≠ t 2 ∧
      t 0 ≠ colP p a ∧ t 1 ≠ colP p b ∧ t 2 ≠ colP p c} ≃ Bool where
  toFun t := triBit0 a b c (fun s => p.symm (t.1 s))
  invFun bit := ⟨fun s => p (triSol0 a b c bit s), by
    have hk := triSol0_ok a b c bit h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun e => hk.1 (p.injective e)
    · exact fun e => hk.2.1 (p.injective e)
    · exact fun e => hk.2.2.1 (p.injective e)
    · exact fun e => hk.2.2.2.1 (p.injective e)
    · exact fun e => hk.2.2.2.2.1 (p.injective e)
    · exact fun e => hk.2.2.2.2.2 (p.injective e)⟩
  left_inv := by
    rintro ⟨t, h01, h12, h02, ha, hb, hc⟩
    apply Subtype.ext
    have h0 := tri_left_inv0 a b c h (fun s => p.symm (t s))
      (fun e => h01 (p.symm.injective e))
      (fun e => h12 (p.symm.injective e))
      (fun e => h02 (p.symm.injective e))
      (fun e => ha (by simpa [colP] using congrArg p e))
      (fun e => hb (by simpa [colP] using congrArg p e))
      (fun e => hc (by simpa [colP] using congrArg p e))
    funext s
    have hs := congrFun h0 s
    have := congrArg p hs
    simpa using this
  right_inv := by
    intro bit
    simp [tri_right_inv0 a b c bit h]

lemma nae4_iff (p b q : Bool) :
    (nae p b true ∧ nae p b (!q) ∧ nae p (!q) true ∧ nae b (!q) true) ↔
      (¬(p = true ∧ b = true) ∧ q = (p || b)) := by
  cases p <;> cases b <;> cases q <;> decide

abbrev VarId (k : ℕ) := (Fin k × Fin k) ⊕ (Fin k × Fin (k + 1)) ⊕ (Fin k × Fin (k + 1))

abbrev vCell {k : ℕ} (r c : Fin k) : VarId k := Sum.inl (r, c)
abbrev vRowP {k : ℕ} (r : Fin k) (j : Fin (k + 1)) : VarId k := Sum.inr (Sum.inl (r, j))
abbrev vColP {k : ℕ} (c : Fin k) (j : Fin (k + 1)) : VarId k := Sum.inr (Sum.inr (c, j))

def prefVar {k : ℕ} (side : Bool) (a : Fin k) (j : Fin (k + 1)) : VarId k :=
  if side then vColP a j else vRowP a j

def cellFor {k : ℕ} (side : Bool) (a j : Fin k) : VarId k :=
  if side then vCell j a else vCell a j

def ValOk {k : ℕ} (val : VarId k → Bool) : Prop :=
  (∀ side : Bool, ∀ a : Fin k, val (prefVar side a 0) = false) ∧
  (∀ side : Bool, ∀ a : Fin k, val (prefVar side a (Fin.last k)) = true) ∧
  (∀ side : Bool, ∀ a j : Fin k,
    ¬(val (prefVar side a j.castSucc) = true ∧ val (cellFor side a j) = true) ∧
    val (prefVar side a j.succ) = (val (prefVar side a j.castSucc) || val (cellFor side a j)))

lemma prefix_spec {k : ℕ} (f : Fin k → Bool) (p : Fin (k + 1) → Bool)
    (hp0 : p 0 = false)
    (hstep : ∀ j : Fin k, ¬(p j.castSucc = true ∧ f j = true) ∧ p j.succ = (p j.castSucc || f j)) :
    (∀ j : Fin (k + 1), p j = true ↔ ∃ c : Fin k, c.val < j.val ∧ f c = true) ∧
    (∀ c1 c2 : Fin k, f c1 = true → f c2 = true → c1 = c2) := by
  have h1 : ∀ m : ℕ, ∀ hm : m < k + 1,
      p ⟨m, hm⟩ = true ↔ ∃ c : Fin k, c.val < m ∧ f c = true := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
      rw [h0, hp0]
      simp
    | succ m ih =>
      intro hm
      let jm : Fin k := ⟨m, by omega⟩
      have hs : (⟨m + 1, hm⟩ : Fin (k + 1)) = jm.succ := Fin.ext rfl
      have hc : (⟨m, by omega⟩ : Fin (k + 1)) = jm.castSucc := Fin.ext rfl
      rw [hs, (hstep jm).2, Bool.or_eq_true, ← hc, ih (by omega)]
      constructor
      · rintro (⟨c, hcm, hfc⟩ | hfm)
        · exact ⟨c, by omega, hfc⟩
        · exact ⟨jm, by simp [jm], hfm⟩
      · rintro ⟨c, hcm, hfc⟩
        by_cases hlt : c.val < m
        · exact Or.inl ⟨c, hlt, hfc⟩
        · have heq : c = jm := Fin.ext (by simp [jm]; omega)
          exact Or.inr (heq ▸ hfc)
  refine ⟨fun j => h1 j.val j.isLt, ?_⟩
  intro c1 c2 h1f h2f
  by_contra hne
  have hlt : c1.val < c2.val ∨ c2.val < c1.val := by
    have : c1.val ≠ c2.val := fun e => hne (Fin.ext e)
    omega
  rcases hlt with h12 | h21
  · have hp : p c2.castSucc = true := (h1 c2.val (by omega)).2 ⟨c1, h12, h1f⟩
    exact (hstep c2).1 ⟨hp, h2f⟩
  · have hp : p c1.castSucc = true := (h1 c1.val (by omega)).2 ⟨c2, h21, h2f⟩
    exact (hstep c1).1 ⟨hp, h1f⟩

def permVal {k : ℕ} (π : Equiv.Perm (Fin k)) : VarId k → Bool
  | Sum.inl (r, c) => decide (π r = c)
  | Sum.inr (Sum.inl (r, j)) => decide ((π r).val < j.val)
  | Sum.inr (Sum.inr (c, j)) => decide ((π.symm c).val < j.val)

lemma permVal_ok {k : ℕ} (π : Equiv.Perm (Fin k)) : ValOk (permVal π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro side a
    cases side <;> simp [prefVar, vRowP, vColP, permVal]
  · intro side a
    cases side <;> simp [prefVar, vRowP, vColP, permVal, (π a).isLt, (π.symm a).isLt]
  · intro side a j
    cases side
    · simp only [prefVar, cellFor, Bool.false_eq_true, ↓reduceIte, vRowP, vCell, permVal,
        decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ]
      refine ⟨fun ⟨h1, h2⟩ => by omega, ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · intro hlt
        by_cases h : (π a).val < j.val
        · exact Or.inl h
        · exact Or.inr (Fin.ext (by omega))
      · rintro (h | h)
        · omega
        · rw [h]; omega
    · simp only [prefVar, cellFor, ↓reduceIte, vColP, vCell, permVal,
        decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ]
      refine ⟨fun ⟨h1, h2⟩ => by
        have h3 : π.symm a = j := by rw [← h2]; simp
        omega, ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · intro hlt
        by_cases h : (π.symm a).val < j.val
        · exact Or.inl h
        · right
          have h3 : π.symm a = j := Fin.ext (by omega)
          rw [← h3]
          simp
      · rintro (h | h)
        · omega
        · have h3 : π.symm a = j := by rw [← h]; simp
          rw [h3]; omega

lemma valOk_iff_perm {k : ℕ} (A : Finset (Fin k × Fin k)) :
    (∃ val : VarId k → Bool, ValOk val ∧ ∀ i : Fin k × Fin k, i ∈ A ↔ val (vCell i.1 i.2) = true) ↔
      ∃ π : Equiv.Perm (Fin k), ∀ i : Fin k × Fin k, i ∈ A ↔ π i.1 = i.2 := by
  constructor
  · rintro ⟨val, ⟨h0, hlast, hstep⟩, hA⟩
    have hrow : ∀ r : Fin k, ∃! c : Fin k, val (vCell r c) = true := by
      intro r
      have hspec := prefix_spec (fun j => val (vCell r j)) (fun j => val (vRowP r j))
        (h0 false r) (fun j => hstep false r j)
      have hex : ∃ c : Fin k, c.val < k ∧ val (vCell r c) = true :=
        (hspec.1 (Fin.last k)).1 (hlast false r)
      obtain ⟨c, _, hc⟩ := hex
      exact ⟨c, hc, fun c' hc' => hspec.2 c' c hc' hc⟩
    choose f hf1 hf2 using hrow
    have hinj : Function.Injective f := by
      intro r1 r2 heq
      have hspec := prefix_spec (fun j => val (vCell j (f r1))) (fun j => val (vColP (f r1) j))
        (h0 true (f r1)) (fun j => hstep true (f r1) j)
      exact hspec.2 r1 r2 (hf1 r1) (heq ▸ hf1 r2)
    let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨π, fun i => ?_⟩
    rw [hA i]
    change val (vCell i.1 i.2) = true ↔ f i.1 = i.2
    constructor
    · intro h; exact (hf2 i.1 i.2 h).symm
    · intro h; exact h ▸ hf1 i.1
  · rintro ⟨π, hπ⟩
    refine ⟨permVal π, permVal_ok π, fun i => ?_⟩
    rw [hπ i]
    simp [permVal]

lemma valOk_unique {k : ℕ} {val : VarId k → Bool} {π : Equiv.Perm (Fin k)}
    (hok : ValOk val) (hmatch : ∀ i : Fin k × Fin k, val (vCell i.1 i.2) = decide (π i.1 = i.2)) :
    val = permVal π := by
  funext v
  rcases v with ⟨r, c⟩ | ⟨r, j⟩ | ⟨c, j⟩
  · exact hmatch (r, c)
  · have hspec := prefix_spec (fun i => val (vCell r i)) (fun i => val (vRowP r i))
      (hok.1 false r) (fun i => hok.2.2 false r i)
    apply Bool.eq_iff_iff.mpr
    rw [hspec.1 j]
    simp only [permVal, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hcj, hvc⟩
      rw [hmatch (r, c), decide_eq_true_eq] at hvc
      rw [hvc]; exact hcj
    · intro hlt
      exact ⟨π r, hlt, by rw [hmatch (r, π r), decide_eq_true_eq]⟩
  · have hspec := prefix_spec (fun i => val (vCell i c)) (fun i => val (vColP c i))
      (hok.1 true c) (fun i => hok.2.2 true c i)
    apply Bool.eq_iff_iff.mpr
    rw [hspec.1 j]
    simp only [permVal, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hrj, hvc⟩
      have hrc : π r = c := by
        have h1 := hmatch (r, c)
        rw [hvc] at h1
        exact of_decide_eq_true h1.symm
      have hsym : π.symm c = r := by rw [← hrc]; simp
      rw [hsym]; exact hrj
    · intro hlt
      exact ⟨π.symm c, hlt, by rw [hmatch (π.symm c, c), decide_eq_true_eq]; simp⟩

abbrev BusId (k : ℕ) := Fin 3 ⊕ VarId k
abbrev NegId (k : ℕ) := Bool × Fin k × Fin k × Fin 3
abbrev ClauseId (k : ℕ) := Bool × Fin k × Fin k × Fin 4
abbrev BPort (k : ℕ) := VarId k ⊕ NegId k
abbrev FPort (k : ℕ) := Bool × Fin k
abbrev TPort (k : ℕ) := (Fin k × Fin k) ⊕ (Bool × Fin k) ⊕ (Bool × Fin k × Fin k × Fin 3)

def busLen (k : ℕ) : BusId k → ℕ
  | Sum.inl ⟨0, _⟩ => Fintype.card (BPort k)
  | Sum.inl ⟨1, _⟩ => Fintype.card (FPort k)
  | Sum.inl ⟨2, _⟩ => Fintype.card (TPort k)
  | Sum.inr (Sum.inl _) => 7
  | Sum.inr (Sum.inr _) => 6

lemma busLen_pos {k : ℕ} (hk : 0 < k) (u : BusId k) : 0 < busLen k u := by
  rcases u with ⟨c, hc⟩ | v
  · match c, hc with
    | 0, _ =>
      dsimp [busLen]
      have : Nonempty (BPort k) := ⟨Sum.inl (vCell ⟨0, hk⟩ ⟨0, hk⟩)⟩
      exact Fintype.card_pos
    | 1, _ =>
      dsimp [busLen]
      have : Nonempty (FPort k) := ⟨(false, ⟨0, hk⟩)⟩
      exact Fintype.card_pos
    | 2, _ =>
      dsimp [busLen]
      have : Nonempty (TPort k) := ⟨Sum.inl (⟨0, hk⟩, ⟨0, hk⟩)⟩
      exact Fintype.card_pos
  · rcases v with _ | _ | _ <;> simp [busLen]

abbrev CombIdx (k : ℕ) := (u : BusId k) × Fin (busLen k u)

abbrev Vert (k : ℕ) :=
  BusId k ⊕ CombIdx k ⊕ CombIdx k ⊕ (CombIdx k × Bool) ⊕ NegId k ⊕ (ClauseId k × Fin 3)

def vRoot {k : ℕ} (u : BusId k) : Vert k := Sum.inl u
def vSpine {k : ℕ} (u : BusId k) (j : Fin (busLen k u)) : Vert k := Sum.inr (Sum.inl ⟨u, j⟩)
def vLeaf {k : ℕ} (u : BusId k) (j : Fin (busLen k u)) : Vert k := Sum.inr (Sum.inr (Sum.inl ⟨u, j⟩))
def vHelper {k : ℕ} (u : BusId k) (j : Fin (busLen k u)) (s : Bool) : Vert k :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨u, j⟩, s))))
def vNeg {k : ℕ} (m : NegId k) : Vert k := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m))))
def vTri {k : ℕ} (cl : ClauseId k) (s : Fin 3) : Vert k :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (cl, s)))))

noncomputable def eB (k : ℕ) : BPort k ≃ Fin (busLen k (Sum.inl b0)) :=
  Fintype.equivFin (BPort k)

noncomputable def eF (k : ℕ) : FPort k ≃ Fin (busLen k (Sum.inl b1)) :=
  Fintype.equivFin (FPort k)

noncomputable def eT (k : ℕ) : TPort k ≃ Fin (busLen k (Sum.inl b2)) :=
  Fintype.equivFin (TPort k)

def prevVert {k : ℕ} (u : BusId k) (j : Fin (busLen k u)) : Vert k :=
  if h : j.val = 0 then vRoot u else vSpine u ⟨j.val - 1, by omega⟩

def negVar {k : ℕ} (m : NegId k) : VarId k :=
  prefVar m.1 m.2.1 m.2.2.1.succ

def negVarPort {k : ℕ} (m : NegId k) : Fin (busLen k (Sum.inr (negVar m))) := by
  rcases m with ⟨side, a, j, w⟩
  cases side
  · exact ⟨3 + w.val, by dsimp [negVar, prefVar, vRowP, busLen]; omega⟩
  · exact ⟨3 + w.val, by dsimp [negVar, prefVar, vColP, busLen]; omega⟩

def negClause {k : ℕ} (m : NegId k) : ClauseId k :=
  match m.2.2.2.val with
  | 0 => (m.1, m.2.1, m.2.2.1, ⟨1, by decide⟩)
  | 1 => (m.1, m.2.1, m.2.2.1, ⟨2, by decide⟩)
  | _ => (m.1, m.2.1, m.2.2.1, ⟨3, by decide⟩)

def negSlot {k : ℕ} (m : NegId k) : Fin 3 :=
  match m.2.2.2.val with
  | 0 => b2
  | 1 => b1
  | _ => b1

def tClause {k : ℕ} (x : Bool × Fin k × Fin k × Fin 3) : ClauseId k :=
  match x.2.2.2.val with
  | 0 => (x.1, x.2.1, x.2.2.1, ⟨0, by decide⟩)
  | 1 => (x.1, x.2.1, x.2.2.1, ⟨2, by decide⟩)
  | _ => (x.1, x.2.1, x.2.2.1, ⟨3, by decide⟩)

def cellPort {k : ℕ} (side : Bool) (a j : Fin k) (t : Fin 3) :
    Fin (busLen k (Sum.inr (cellFor side a j))) := by
  cases side
  · exact ⟨1 + t.val, by dsimp [cellFor, vCell, busLen]; omega⟩
  · exact ⟨4 + t.val, by dsimp [cellFor, vCell, busLen]; omega⟩

def prefPort {k : ℕ} (side : Bool) (a j : Fin k) (t : Fin 3) :
    Fin (busLen k (Sum.inr (prefVar side a j.castSucc))) := by
  cases side
  · exact ⟨t.val, by dsimp [prefVar, vRowP, busLen]; omega⟩
  · exact ⟨t.val, by dsimp [prefVar, vColP, busLen]; omega⟩

noncomputable def triPort (k : ℕ) (cl : ClauseId k) (s : Fin 3) : Vert k :=
  match cl.2.2.2.val, s.val with
  | 0, 0 => vLeaf (Sum.inr (prefVar cl.1 cl.2.1 cl.2.2.1.castSucc)) (prefPort cl.1 cl.2.1 cl.2.2.1 ⟨0, by decide⟩)
  | 0, 1 => vLeaf (Sum.inr (cellFor cl.1 cl.2.1 cl.2.2.1)) (cellPort cl.1 cl.2.1 cl.2.2.1 ⟨0, by decide⟩)
  | 0, _ => vLeaf (Sum.inl b2) (eT k (Sum.inr (Sum.inr (cl.1, cl.2.1, cl.2.2.1, ⟨0, by decide⟩))))
  | 1, 0 => vLeaf (Sum.inr (prefVar cl.1 cl.2.1 cl.2.2.1.castSucc)) (prefPort cl.1 cl.2.1 cl.2.2.1 ⟨1, by decide⟩)
  | 1, 1 => vLeaf (Sum.inr (cellFor cl.1 cl.2.1 cl.2.2.1)) (cellPort cl.1 cl.2.1 cl.2.2.1 ⟨1, by decide⟩)
  | 1, _ => vNeg (cl.1, cl.2.1, cl.2.2.1, ⟨0, by decide⟩)
  | 2, 0 => vLeaf (Sum.inr (prefVar cl.1 cl.2.1 cl.2.2.1.castSucc)) (prefPort cl.1 cl.2.1 cl.2.2.1 ⟨2, by decide⟩)
  | 2, 1 => vNeg (cl.1, cl.2.1, cl.2.2.1, ⟨1, by decide⟩)
  | 2, _ => vLeaf (Sum.inl b2) (eT k (Sum.inr (Sum.inr (cl.1, cl.2.1, cl.2.2.1, ⟨1, by decide⟩))))
  | _, 0 => vLeaf (Sum.inr (cellFor cl.1 cl.2.1 cl.2.2.1)) (cellPort cl.1 cl.2.1 cl.2.2.1 ⟨2, by decide⟩)
  | _, 1 => vNeg (cl.1, cl.2.1, cl.2.2.1, ⟨2, by decide⟩)
  | _, _ => vLeaf (Sum.inl b2) (eT k (Sum.inr (Sum.inr (cl.1, cl.2.1, cl.2.2.1, ⟨2, by decide⟩))))

def swL {k : ℕ} (i : Fin k × Fin k) : Vert k :=
  vLeaf (Sum.inr (vCell i.1 i.2)) ⟨0, by simp [busLen]⟩

noncomputable def swR (k : ℕ) (i : Fin k × Fin k) : Vert k :=
  vLeaf (Sum.inl b2) (eT k (Sum.inl i))

def isSwPair (k : ℕ) (u v : Vert k) : Prop :=
  ∃ i : Fin k × Fin k, (u = swL i ∧ v = swR k i) ∨ (u = swR k i ∧ v = swL i)

inductive DirEdge (k : ℕ) : Vert k → Vert k → Prop
  | base (c1 c2 : Fin 3) (h : c1 ≠ c2) : DirEdge k (vRoot (Sum.inl c1)) (vRoot (Sum.inl c2))
  | hFlip (u : BusId k) (j : Fin (busLen k u)) (s : Bool) :
      DirEdge k (vHelper u j s) (vHelper u j (!s))
  | hPrev (u : BusId k) (j : Fin (busLen k u)) (s : Bool) :
      DirEdge k (vHelper u j s) (prevVert u j)
  | hSpine (u : BusId k) (j : Fin (busLen k u)) (s : Bool) :
      DirEdge k (vHelper u j s) (vSpine u j)
  | hLeaf (u : BusId k) (j : Fin (busLen k u)) (s : Bool) :
      DirEdge k (vHelper u j s) (vLeaf u j)
  | varB (v : VarId k) :
      DirEdge k (vRoot (Sum.inr v)) (vLeaf (Sum.inl b0) (eB k (Sum.inl v)))
  | fix0 (side : Bool) (a : Fin k) :
      DirEdge k (vRoot (Sum.inr (prefVar side a 0))) (vLeaf (Sum.inl b2) (eT k (Sum.inr (Sum.inl (side, a)))))
  | fixK (side : Bool) (a : Fin k) :
      DirEdge k (vRoot (Sum.inr (prefVar side a (Fin.last k)))) (vLeaf (Sum.inl b1) (eF k (side, a)))
  | sw (i : Fin k × Fin k) :
      DirEdge k (swL i) (swR k i)
  | negB (m : NegId k) :
      DirEdge k (vNeg m) (vLeaf (Sum.inl b0) (eB k (Sum.inr m)))
  | negV (m : NegId k) :
      DirEdge k (vNeg m) (vLeaf (Sum.inr (negVar m)) (negVarPort m))
  | triE (cl : ClauseId k) (s1 s2 : Fin 3) (h : s1 ≠ s2) :
      DirEdge k (vTri cl s1) (vTri cl s2)
  | triP (cl : ClauseId k) (s : Fin 3) :
      DirEdge k (vTri cl s) (triPort k cl s)

def adj (k : ℕ) (u v : Vert k) : Prop := DirEdge k u v ∨ DirEdge k v u

lemma adj_symm {k : ℕ} {u v : Vert k} (h : adj k u v) : adj k v u := h.symm

lemma dirEdge_irrefl_aux {k : ℕ} {u v : Vert k} (h : DirEdge k u v) (heq : u = v) : False := by
  cases h with
  | base c1 c2 hne =>
    simp only [vRoot, Sum.inl.injEq] at heq
    exact hne heq
  | hFlip u j s =>
    simp only [vHelper, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq
    cases s <;> simp at heq
  | hPrev u j s =>
    unfold prevVert at heq
    split_ifs at heq <;> simp [vHelper, vRoot, vSpine] at heq
  | hSpine u j s => simp [vHelper, vSpine] at heq
  | hLeaf u j s => simp [vHelper, vLeaf] at heq
  | varB v => simp [vRoot, vLeaf] at heq
  | fix0 side a => simp [vRoot, vLeaf] at heq
  | fixK side a => simp [vRoot, vLeaf] at heq
  | sw i => simp [swL, swR, vLeaf] at heq
  | negB m => simp [vNeg, vLeaf] at heq
  | negV m => simp [vNeg, vLeaf] at heq
  | triE cl s1 s2 hne =>
    simp only [vTri, Sum.inr.injEq, Prod.mk.injEq] at heq
    exact hne heq.2
  | triP cl s =>
    rcases cl with ⟨side, a, j, ⟨w, hw⟩⟩
    rcases s with ⟨sv, hsv⟩
    match w, hw, sv, hsv with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
      simp [triPort, vTri, vLeaf, vNeg] at heq

lemma dirEdge_irrefl {k : ℕ} {u : Vert k} (h : DirEdge k u u) : False :=
  dirEdge_irrefl_aux h rfl

lemma adj_irrefl {k : ℕ} {u : Vert k} (h : adj k u u) : False :=
  h.elim dirEdge_irrefl dirEdge_irrefl

noncomputable def leafExt (k : ℕ) : (u : BusId k) → Fin (busLen k u) → List (Vert k)
  | Sum.inl ⟨0, _⟩, j =>
    match (eB k).symm j with
    | Sum.inl v => [vRoot (Sum.inr v)]
    | Sum.inr m => [vNeg m]
  | Sum.inl ⟨1, _⟩, j =>
    let p := (eF k).symm j
    [vRoot (Sum.inr (prefVar p.1 p.2 (Fin.last k)))]
  | Sum.inl ⟨2, _⟩, j =>
    match (eT k).symm j with
    | Sum.inl i => [swL i]
    | Sum.inr (Sum.inl p) => [vRoot (Sum.inr (prefVar p.1 p.2 0))]
    | Sum.inr (Sum.inr x) => [vTri (tClause x) b2]
  | Sum.inr (Sum.inl (r, c)), j =>
    match j.val with
    | 0 => [swR k (r, c)]
    | 1 => [vTri (false, r, c, ⟨0, by decide⟩) b1]
    | 2 => [vTri (false, r, c, ⟨1, by decide⟩) b1]
    | 3 => [vTri (false, r, c, ⟨3, by decide⟩) b0]
    | 4 => [vTri (true, c, r, ⟨0, by decide⟩) b1]
    | 5 => [vTri (true, c, r, ⟨1, by decide⟩) b1]
    | _ => [vTri (true, c, r, ⟨3, by decide⟩) b0]
  | Sum.inr (Sum.inr (Sum.inl (r, x))), j =>
    match j.val with
    | 0 => if h : x.val < k then [vTri (false, r, ⟨x.val, h⟩, ⟨0, by decide⟩) b0] else []
    | 1 => if h : x.val < k then [vTri (false, r, ⟨x.val, h⟩, ⟨1, by decide⟩) b0] else []
    | 2 => if h : x.val < k then [vTri (false, r, ⟨x.val, h⟩, ⟨2, by decide⟩) b0] else []
    | 3 => if h : 0 < x.val then [vNeg (false, r, ⟨x.val - 1, by omega⟩, ⟨0, by decide⟩)] else []
    | 4 => if h : 0 < x.val then [vNeg (false, r, ⟨x.val - 1, by omega⟩, ⟨1, by decide⟩)] else []
    | _ => if h : 0 < x.val then [vNeg (false, r, ⟨x.val - 1, by omega⟩, ⟨2, by decide⟩)] else []
  | Sum.inr (Sum.inr (Sum.inr (c, x))), j =>
    match j.val with
    | 0 => if h : x.val < k then [vTri (true, c, ⟨x.val, h⟩, ⟨0, by decide⟩) b0] else []
    | 1 => if h : x.val < k then [vTri (true, c, ⟨x.val, h⟩, ⟨1, by decide⟩) b0] else []
    | 2 => if h : x.val < k then [vTri (true, c, ⟨x.val, h⟩, ⟨2, by decide⟩) b0] else []
    | 3 => if h : 0 < x.val then [vNeg (true, c, ⟨x.val - 1, by omega⟩, ⟨0, by decide⟩)] else []
    | 4 => if h : 0 < x.val then [vNeg (true, c, ⟨x.val - 1, by omega⟩, ⟨1, by decide⟩)] else []
    | _ => if h : 0 < x.val then [vNeg (true, c, ⟨x.val - 1, by omega⟩, ⟨2, by decide⟩)] else []

lemma leafExt_b0 (k : ℕ) (j : Fin (busLen k (Sum.inl b0))) :
    leafExt k (Sum.inl b0) j = match (eB k).symm j with
      | Sum.inl v => [vRoot (Sum.inr v)]
      | Sum.inr m => [vNeg m] := rfl

lemma leafExt_b1 (k : ℕ) (j : Fin (busLen k (Sum.inl b1))) :
    leafExt k (Sum.inl b1) j =
      [vRoot (Sum.inr (prefVar ((eF k).symm j).1 ((eF k).symm j).2 (Fin.last k)))] := rfl

lemma leafExt_b2 (k : ℕ) (j : Fin (busLen k (Sum.inl b2))) :
    leafExt k (Sum.inl b2) j = match (eT k).symm j with
      | Sum.inl i => [swL i]
      | Sum.inr (Sum.inl p) => [vRoot (Sum.inr (prefVar p.1 p.2 0))]
      | Sum.inr (Sum.inr x) => [vTri (tClause x) b2] := rfl

lemma leafExt_len (k : ℕ) (u : BusId k) (j : Fin (busLen k u)) : (leafExt k u j).length ≤ 1 := by
  rcases u with ⟨c, hc⟩ | (⟨r, c⟩ | ⟨r, x⟩ | ⟨c, x⟩)
  · match c, hc with
    | 0, _ => dsimp [leafExt]; cases (eB k).symm j <;> simp
    | 1, _ => simp [leafExt]
    | 2, _ => dsimp [leafExt]; rcases (eT k).symm j with _ | _ | _ <;> simp
  · dsimp [leafExt]; match j.val with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp
  · dsimp [leafExt]; match j.val with | 0 | 1 | 2 | 3 | 4 | _ + 5 => split_ifs <;> simp
  · dsimp [leafExt]; match j.val with | 0 | 1 | 2 | 3 | 4 | _ + 5 => split_ifs <;> simp

noncomputable def rootExt (k : ℕ) : VarId k → List (Vert k)
  | Sum.inl _ => []
  | Sum.inr (Sum.inl (r, x)) =>
    if x.val = 0 then [vLeaf (Sum.inl b2) (eT k (Sum.inr (Sum.inl (false, r))))]
    else if x.val = k then [vLeaf (Sum.inl b1) (eF k (false, r))]
    else []
  | Sum.inr (Sum.inr (c, x)) =>
    if x.val = 0 then [vLeaf (Sum.inl b2) (eT k (Sum.inr (Sum.inl (true, c))))]
    else if x.val = k then [vLeaf (Sum.inl b1) (eF k (true, c))]
    else []

lemma rootExt_len (k : ℕ) (v : VarId k) : (rootExt k v).length ≤ 1 := by
  rcases v with _ | ⟨r, x⟩ | ⟨c, x⟩
  · simp [rootExt]
  · dsimp [rootExt]; split <;> [simp; split <;> simp]
  · dsimp [rootExt]; split <;> [simp; split <;> simp]

noncomputable def nbrsList (k : ℕ) (hk : 0 < k) : Vert k → List (Vert k)
  | Sum.inl (Sum.inl c) =>
    [vRoot (Sum.inl (c + 1)), vRoot (Sum.inl (c + 2)),
      vHelper (Sum.inl c) ⟨0, busLen_pos hk _⟩ false,
      vHelper (Sum.inl c) ⟨0, busLen_pos hk _⟩ true]
  | Sum.inl (Sum.inr v) =>
    [vHelper (Sum.inr v) ⟨0, busLen_pos hk _⟩ false,
      vHelper (Sum.inr v) ⟨0, busLen_pos hk _⟩ true,
      vLeaf (Sum.inl b0) (eB k (Sum.inl v))] ++ rootExt k v
  | Sum.inr (Sum.inl ⟨u, j⟩) =>
    [vHelper u j false, vHelper u j true] ++
      if h : j.val + 1 < busLen k u then
        [vHelper u ⟨j.val + 1, h⟩ false, vHelper u ⟨j.val + 1, h⟩ true]
      else []
  | Sum.inr (Sum.inr (Sum.inl ⟨u, j⟩)) =>
    [vHelper u j false, vHelper u j true] ++ leafExt k u j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨u, j⟩, s)))) =>
    [vHelper u j (!s), prevVert u j, vSpine u j, vLeaf u j]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m)))) =>
    [vLeaf (Sum.inl b0) (eB k (Sum.inr m)),
      vLeaf (Sum.inr (negVar m)) (negVarPort m),
      vTri (negClause m) (negSlot m)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (cl, s))))) =>
    [vTri cl (s + 1), vTri cl (s + 2), triPort k cl s]

lemma nbrsList_len (k : ℕ) (hk : 0 < k) (u : Vert k) : (nbrsList k hk u).length ≤ 4 := by
  rcases u with (c | v) | ⟨u, j⟩ | ⟨u, j⟩ | ⟨⟨u, j⟩, s⟩ | m | ⟨cl, s⟩
  · simp [nbrsList]
  · simp only [nbrsList, List.length_append, List.length_cons, List.length_nil]
    have := rootExt_len k v; omega
  · dsimp [nbrsList]; split <;> simp
  · simp only [nbrsList, List.length_append, List.length_cons, List.length_nil]
    have := leafExt_len k u j; omega
  · simp [nbrsList]
  · simp [nbrsList]
  · simp [nbrsList]

lemma fin3_ne_eq_add {c1 c2 : Fin 3} (h : c1 ≠ c2) : c2 = c1 + 1 ∨ c2 = c1 + 2 := by
  fin_cases c1 <;> fin_cases c2 <;> simp_all

lemma dirEdge_mem_nbrs {k : ℕ} (hk : 0 < k) {u v : Vert k} (h : DirEdge k u v) :
    v ∈ nbrsList k hk u ∧ u ∈ nbrsList k hk v := by
  cases h with
  | base c1 c2 hne =>
    constructor
    · rcases fin3_ne_eq_add hne with rfl | rfl <;> simp [nbrsList, vRoot]
    · rcases fin3_ne_eq_add hne.symm with rfl | rfl <;> simp [nbrsList, vRoot]
  | hFlip u j s =>
    constructor
    · simp [nbrsList, vHelper]
    · simp [nbrsList, vHelper]
  | hPrev u j s =>
    constructor
    · simp [nbrsList, vHelper]
    · dsimp [prevVert]
      split_ifs with hj
      · have hj0 : j = ⟨0, busLen_pos hk u⟩ := Fin.ext hj
        subst hj0
        rcases u with c | v
        · cases s <;> simp [nbrsList, vRoot, vHelper]
        · cases s <;> simp [nbrsList, vRoot, vHelper]
      · have hlt : (j.val - 1) + 1 < busLen k u := by have := j.isLt; omega
        have heq : (⟨(j.val - 1) + 1, hlt⟩ : Fin (busLen k u)) = j := Fin.ext (by dsimp; omega)
        simp only [vSpine, nbrsList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        right
        simp only [hlt, ↓reduceDIte]
        rw [heq]
        cases s <;> simp [vHelper]
  | hSpine u j s =>
    constructor
    · simp [nbrsList, vHelper]
    · cases s <;> simp [nbrsList, vSpine, vHelper]
  | hLeaf u j s =>
    constructor
    · simp [nbrsList, vHelper]
    · cases s <;> simp [nbrsList, vLeaf, vHelper]
  | varB v =>
    constructor
    · simp [nbrsList, vRoot, vLeaf]
    · simp [nbrsList, vLeaf, leafExt_b0]
  | fix0 side a =>
    constructor
    · cases side <;> simp [prefVar, vRowP, vColP, vRoot, nbrsList, rootExt]
    · simp [nbrsList, vLeaf, leafExt_b2]
  | fixK side a =>
    constructor
    · have hne : k ≠ 0 := by omega
      cases side <;> simp [prefVar, vRowP, vColP, vRoot, nbrsList, rootExt, hne]
    · simp [nbrsList, vLeaf, leafExt_b1]
  | sw i =>
    rcases i with ⟨r, c⟩
    constructor
    · simp [swL, swR, vLeaf, vCell, nbrsList, leafExt]
    · simp [swL, swR, vLeaf, nbrsList, leafExt_b2]
  | negB m =>
    constructor
    · simp [nbrsList, vNeg]
    · simp [nbrsList, vLeaf, leafExt_b0]
  | negV m =>
    rcases m with ⟨side, a, j, w⟩
    constructor
    · simp [nbrsList, vNeg]
    · cases side
      · rcases w with ⟨wv, hwv⟩
        match wv, hwv with
        | 0, _ => simp [negVar, negVarPort, prefVar, vRowP, vLeaf, nbrsList, leafExt]
        | 1, _ => simp [negVar, negVarPort, prefVar, vRowP, vLeaf, nbrsList, leafExt]
        | 2, _ => simp [negVar, negVarPort, prefVar, vRowP, vLeaf, nbrsList, leafExt]
      · rcases w with ⟨wv, hwv⟩
        match wv, hwv with
        | 0, _ => simp [negVar, negVarPort, prefVar, vColP, vLeaf, nbrsList, leafExt]
        | 1, _ => simp [negVar, negVarPort, prefVar, vColP, vLeaf, nbrsList, leafExt]
        | 2, _ => simp [negVar, negVarPort, prefVar, vColP, vLeaf, nbrsList, leafExt]
  | triE cl s1 s2 hne =>
    constructor
    · rcases fin3_ne_eq_add hne with rfl | rfl <;> simp [nbrsList, vTri]
    · rcases fin3_ne_eq_add hne.symm with rfl | rfl <;> simp [nbrsList, vTri]
  | triP cl s =>
    constructor
    · simp [nbrsList, vTri]
    · rcases cl with ⟨side, a, j, ⟨w, hw⟩⟩
      rcases s with ⟨sv, hsv⟩
      match w, hw, sv, hsv with
      | 0, _, 0, _ =>
        cases side <;> simp [triPort, prefVar, prefPort, vRowP, vColP, vLeaf, nbrsList, leafExt, j.isLt, b0]
      | 0, _, 1, _ =>
        cases side <;> simp [triPort, cellFor, cellPort, vCell, vLeaf, nbrsList, leafExt, b1]
      | 0, _, 2, _ =>
        simp [triPort, vLeaf, nbrsList, leafExt_b2, tClause]
      | 1, _, 0, _ =>
        cases side <;> simp [triPort, prefVar, prefPort, vRowP, vColP, vLeaf, nbrsList, leafExt, j.isLt, b0]
      | 1, _, 1, _ =>
        cases side <;> simp [triPort, cellFor, cellPort, vCell, vLeaf, nbrsList, leafExt, b1]
      | 1, _, 2, _ =>
        simp [triPort, vNeg, nbrsList, negClause, negSlot, b2]
      | 2, _, 0, _ =>
        cases side <;> simp [triPort, prefVar, prefPort, vRowP, vColP, vLeaf, nbrsList, leafExt, j.isLt, b0]
      | 2, _, 1, _ =>
        simp [triPort, vNeg, nbrsList, negClause, negSlot, b1]
      | 2, _, 2, _ =>
        simp [triPort, vLeaf, nbrsList, leafExt_b2, tClause]
      | 3, _, 0, _ =>
        cases side <;> simp [triPort, cellFor, cellPort, vCell, vLeaf, nbrsList, leafExt, b0]
      | 3, _, 1, _ =>
        simp [triPort, vNeg, nbrsList, negClause, negSlot, b1]
      | 3, _, 2, _ =>
        simp [triPort, vLeaf, nbrsList, leafExt_b2, tClause]

lemma adj_mem_nbrs {k : ℕ} (hk : 0 < k) {u v : Vert k} (h : adj k u v) :
    v ∈ nbrsList k hk u :=
  h.elim (fun d => (dirEdge_mem_nbrs hk d).1) (fun d => (dirEdge_mem_nbrs hk d).2)

def isSwEnd (k : ℕ) (u : Vert k) : Prop :=
  ∃ i : Fin k × Fin k, u = swL i ∨ u = swR k i

lemma dirEdge_swEnds {k : ℕ} {u v : Vert k} (h : DirEdge k u v)
    (hu : isSwEnd k u) (hv : isSwEnd k v) : isSwPair k u v := by
  cases h with
  | sw i => exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  | base c1 c2 _ => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vRoot, swL, swR, vLeaf] at h1
  | hFlip u j s => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vHelper, swL, swR, vLeaf] at h1
  | hPrev u j s => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vHelper, swL, swR, vLeaf] at h1
  | hSpine u j s => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vHelper, swL, swR, vLeaf] at h1
  | hLeaf u j s => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vHelper, swL, swR, vLeaf] at h1
  | varB x => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vRoot, swL, swR, vLeaf] at h1
  | fix0 side a => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vRoot, swL, swR, vLeaf] at h1
  | fixK side a => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vRoot, swL, swR, vLeaf] at h1
  | negB m => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vNeg, swL, swR, vLeaf] at h1
  | negV m => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vNeg, swL, swR, vLeaf] at h1
  | triE cl s1 s2 _ => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vTri, swL, swR, vLeaf] at h1
  | triP cl s => rcases hu with ⟨i, h1 | h1⟩ <;> simp [vTri, swL, swR, vLeaf] at h1

lemma adj_swEnds {k : ℕ} {u v : Vert k} (h : adj k u v) (hu : isSwEnd k u) (hv : isSwEnd k v) :
    isSwPair k u v := by
  rcases h with d | d
  · exact dirEdge_swEnds d hu hv
  · rcases dirEdge_swEnds d hv hu with ⟨i, h1 | h1⟩
    · exact ⟨i, Or.inr ⟨h1.2, h1.1⟩⟩
    · exact ⟨i, Or.inl ⟨h1.2, h1.1⟩⟩

lemma swL_ne_swR {k : ℕ} (i j : Fin k × Fin k) : swL i ≠ swR k j := by
  simp [swL, swR, vLeaf]

lemma swL_inj {k : ℕ} : Function.Injective (@swL k) := by
  intro i j h
  simp only [swL, vLeaf, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
  have h1 : vCell i.1 i.2 = vCell j.1 j.2 := by simpa using h.1
  simp only [vCell, Sum.inl.injEq, Prod.mk.injEq] at h1
  exact Prod.ext h1.1 h1.2

lemma swR_inj {k : ℕ} : Function.Injective (swR k) := by
  intro i j h
  simp only [swR, vLeaf, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq] at h
  have h1 := (eT k).injective h
  simpa using h1

lemma dirEdge_not_swPair_of_ne_sw {k : ℕ} {u v : Vert k} (_ : DirEdge k u v) :
    ¬isSwPair k u v → True := fun _ => trivial

def ValidCol (k : ℕ) (A : Finset (Fin k × Fin k)) (g : Vert k → Fin 3) : Prop :=
  (∀ u v : Vert k, adj k u v → ¬isSwPair k u v → g u ≠ g v) ∧
  (∀ i : Fin k × Fin k, i ∈ A ↔ g (swL i) = g (swR k i))

lemma validCol_dir {k : ℕ} {A : Finset (Fin k × Fin k)} {g : Vert k → Fin 3}
    (hg : ValidCol k A g) {u v : Vert k} (h : DirEdge k u v) (hns : ¬isSwPair k u v) :
    g u ≠ g v :=
  hg.1 u v (Or.inl h) hns

lemma nonSw_of_not_swEnd {k : ℕ} {u v : Vert k} (h : ¬isSwEnd k u) : ¬isSwPair k u v := by
  rintro ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · exact h ⟨i, Or.inl rfl⟩
  · exact h ⟨i, Or.inr rfl⟩

lemma validCol_comb {k : ℕ} {A : Finset (Fin k × Fin k)} {g : Vert k → Fin 3}
    (hg : ValidCol k A g) (u : BusId k) (j : Fin (busLen k u)) :
    g (vSpine u j) = g (vRoot u) ∧ g (vLeaf u j) = g (vRoot u) ∧
    g (vHelper u j false) ≠ g (vHelper u j true) ∧
    g (vHelper u j false) ≠ g (vRoot u) ∧
    g (vHelper u j true) ≠ g (vRoot u) := by
  have hnotH : ∀ j' s, ¬isSwEnd k (vHelper u j' s) := by
    rintro j' s ⟨i, h1 | h1⟩ <;> simp [vHelper, swL, swR, vLeaf] at h1
  have hind : ∀ m : ℕ, ∀ hm : m < busLen k u,
      g (vSpine u ⟨m, hm⟩) = g (vRoot u) ∧ g (vLeaf u ⟨m, hm⟩) = g (vRoot u) ∧
      g (vHelper u ⟨m, hm⟩ false) ≠ g (vHelper u ⟨m, hm⟩ true) ∧
      g (vHelper u ⟨m, hm⟩ false) ≠ g (vRoot u) ∧
      g (vHelper u ⟨m, hm⟩ true) ≠ g (vRoot u) := by
    intro m
    induction m with
    | zero =>
      intro hm
      let j0 : Fin (busLen k u) := ⟨0, hm⟩
      have hft : g (vHelper u j0 false) ≠ g (vHelper u j0 true) :=
        validCol_dir hg (DirEdge.hFlip u j0 false) (nonSw_of_not_swEnd (hnotH j0 false))
      have hpf : g (vHelper u j0 false) ≠ g (vRoot u) := by
        have h1 := validCol_dir hg (DirEdge.hPrev u j0 false) (nonSw_of_not_swEnd (hnotH j0 false))
        simpa [prevVert, j0] using h1
      have hpt : g (vHelper u j0 true) ≠ g (vRoot u) := by
        have h1 := validCol_dir hg (DirEdge.hPrev u j0 true) (nonSw_of_not_swEnd (hnotH j0 true))
        simpa [prevVert, j0] using h1
      have hsf := validCol_dir hg (DirEdge.hSpine u j0 false) (nonSw_of_not_swEnd (hnotH j0 false))
      have hst := validCol_dir hg (DirEdge.hSpine u j0 true) (nonSw_of_not_swEnd (hnotH j0 true))
      have hlf := validCol_dir hg (DirEdge.hLeaf u j0 false) (nonSw_of_not_swEnd (hnotH j0 false))
      have hlt := validCol_dir hg (DirEdge.hLeaf u j0 true) (nonSw_of_not_swEnd (hnotH j0 true))
      exact ⟨eq3_fin3 _ _ _ _ hft hpf hpt hsf hst, eq3_fin3 _ _ _ _ hft hpf hpt hlf hlt, hft, hpf, hpt⟩
    | succ m ih =>
      intro hm
      have prev_eq : g (vSpine u ⟨m, by omega⟩) = g (vRoot u) := (ih (by omega)).1
      let jm : Fin (busLen k u) := ⟨m + 1, hm⟩
      have hft : g (vHelper u jm false) ≠ g (vHelper u jm true) :=
        validCol_dir hg (DirEdge.hFlip u jm false) (nonSw_of_not_swEnd (hnotH jm false))
      have hpf : g (vHelper u jm false) ≠ g (vRoot u) := by
        have h1 := validCol_dir hg (DirEdge.hPrev u jm false) (nonSw_of_not_swEnd (hnotH jm false))
        simpa [prevVert, jm, prev_eq] using h1
      have hpt : g (vHelper u jm true) ≠ g (vRoot u) := by
        have h1 := validCol_dir hg (DirEdge.hPrev u jm true) (nonSw_of_not_swEnd (hnotH jm true))
        simpa [prevVert, jm, prev_eq] using h1
      have hsf := validCol_dir hg (DirEdge.hSpine u jm false) (nonSw_of_not_swEnd (hnotH jm false))
      have hst := validCol_dir hg (DirEdge.hSpine u jm true) (nonSw_of_not_swEnd (hnotH jm true))
      have hlf := validCol_dir hg (DirEdge.hLeaf u jm false) (nonSw_of_not_swEnd (hnotH jm false))
      have hlt := validCol_dir hg (DirEdge.hLeaf u jm true) (nonSw_of_not_swEnd (hnotH jm true))
      exact ⟨eq3_fin3 _ _ _ _ hft hpf hpt hsf hst, eq3_fin3 _ _ _ _ hft hpf hpt hlf hlt, hft, hpf, hpt⟩
  exact hind j.val j.isLt

lemma not_swEnd_root {k : ℕ} (u : BusId k) : ¬isSwEnd k (vRoot u) := by
  rintro ⟨i, h | h⟩ <;> simp [vRoot, swL, swR, vLeaf] at h

lemma not_swEnd_neg {k : ℕ} (m : NegId k) : ¬isSwEnd k (vNeg m) := by
  rintro ⟨i, h | h⟩ <;> simp [vNeg, swL, swR, vLeaf] at h

lemma not_swEnd_tri {k : ℕ} (cl : ClauseId k) (s : Fin 3) : ¬isSwEnd k (vTri cl s) := by
  rintro ⟨i, h | h⟩ <;> simp [vTri, swL, swR, vLeaf] at h

noncomputable def validCol_perm {k : ℕ} {A : Finset (Fin k × Fin k)} {g : Vert k → Fin 3}
    (hg : ValidCol k A g) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun c : Fin 3 => g (vRoot (Sum.inl c))) (by
    rw [← Finite.injective_iff_bijective]
    intro c1 c2 heq
    by_contra hne
    exact validCol_dir hg (DirEdge.base c1 c2 hne) (nonSw_of_not_swEnd (not_swEnd_root _)) heq)

lemma validCol_perm_apply {k : ℕ} {A : Finset (Fin k × Fin k)} {g : Vert k → Fin 3}
    (hg : ValidCol k A g) (c : Fin 3) : validCol_perm hg c = g (vRoot (Sum.inl c)) := rfl

lemma validCol_extract {k : ℕ} {A : Finset (Fin k × Fin k)} {g : Vert k → Fin 3}
    (hg : ValidCol k A g) :
    ∃ val : VarId k → Bool,
      ValOk val ∧
      (∀ v : VarId k, g (vRoot (Sum.inr v)) = colP (validCol_perm hg) (val v)) ∧
      (∀ m : NegId k, g (vNeg m) = colP (validCol_perm hg) (!val (negVar m))) ∧
      (∀ i : Fin k × Fin k, i ∈ A ↔ val (vCell i.1 i.2) = true) := by
  let p := validCol_perm hg
  have hp : ∀ c : Fin 3, g (vRoot (Sum.inl c)) = p c := fun _ => rfl
  have hneB : ∀ v : VarId k, g (vRoot (Sum.inr v)) ≠ p b0 := by
    intro v
    have h1 := validCol_dir hg (DirEdge.varB v) (nonSw_of_not_swEnd (not_swEnd_root _))
    have h2 := (validCol_comb hg (Sum.inl b0) (eB k (Sum.inl v))).2.1
    rw [h2, hp b0] at h1
    exact h1
  have hexV : ∀ v : VarId k, ∃ b : Bool, g (vRoot (Sum.inr v)) = colP p b :=
    fun v => eq_colP_of_ne_b0 p (hneB v)
  choose val hval using hexV
  have hneg : ∀ m : NegId k, g (vNeg m) = colP p (!val (negVar m)) := by
    intro m
    have hb := validCol_dir hg (DirEdge.negB m) (nonSw_of_not_swEnd (not_swEnd_neg m))
    rw [(validCol_comb hg (Sum.inl b0) (eB k (Sum.inr m))).2.1, hp b0] at hb
    have hv := validCol_dir hg (DirEdge.negV m) (nonSw_of_not_swEnd (not_swEnd_neg m))
    rw [(validCol_comb hg (Sum.inr (negVar m)) (negVarPort m)).2.1, hval (negVar m)] at hv
    exact colP_not_eq p hb hv
  have htriNae : ∀ (cl : ClauseId k) (a b c : Bool),
      g (triPort k cl b0) = colP p a →
      g (triPort k cl b1) = colP p b →
      g (triPort k cl b2) = colP p c → nae a b c := by
    intro cl a b c h0 h1 h2
    have e01 := validCol_dir hg (DirEdge.triE cl b0 b1 (by decide)) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
    have e12 := validCol_dir hg (DirEdge.triE cl b1 b2 (by decide)) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
    have e02 := validCol_dir hg (DirEdge.triE cl b0 b2 (by decide)) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
    have p0 := validCol_dir hg (DirEdge.triP cl b0) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
    have p1 := validCol_dir hg (DirEdge.triP cl b1) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
    have p2 := validCol_dir hg (DirEdge.triP cl b2) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
    rw [h0] at p0; rw [h1] at p1; rw [h2] at p2
    exact tri_implies_nae0 a b c (fun s => p.symm (g (vTri cl s)))
      (fun e => e01 (p.symm.injective e))
      (fun e => e12 (p.symm.injective e))
      (fun e => e02 (p.symm.injective e))
      (fun e => p0 (by simpa [colP] using congrArg p e))
      (fun e => p1 (by simpa [colP] using congrArg p e))
      (fun e => p2 (by simpa [colP] using congrArg p e))
  refine ⟨val, ⟨?_, ?_, ?_⟩, hval, hneg, ?_⟩
  · intro side a
    have h1 := validCol_dir hg (DirEdge.fix0 side a) (nonSw_of_not_swEnd (not_swEnd_root _))
    rw [(validCol_comb hg (Sum.inl b2) _).2.1, hp b2, hval] at h1
    cases h : val (prefVar side a 0)
    · rfl
    · rw [h] at h1; exact absurd rfl h1
  · intro side a
    have h1 := validCol_dir hg (DirEdge.fixK side a) (nonSw_of_not_swEnd (not_swEnd_root _))
    rw [(validCol_comb hg (Sum.inl b1) _).2.1, hp b1, hval] at h1
    cases h : val (prefVar side a (Fin.last k))
    · rw [h] at h1; exact absurd rfl h1
    · rfl
  · intro side a j
    have hc0 : nae (val (prefVar side a j.castSucc)) (val (cellFor side a j)) true := by
      apply htriNae (side, a, j, ⟨0, by decide⟩)
      · simp only [triPort, b0_val]; rw [(validCol_comb hg _ _).2.1, hval]
      · simp only [triPort, b1_val]; rw [(validCol_comb hg _ _).2.1, hval]
      · simp only [triPort, b2_val]; rw [(validCol_comb hg _ _).2.1, hp b2]; rfl
    have hc1 : nae (val (prefVar side a j.castSucc)) (val (cellFor side a j)) (!val (prefVar side a j.succ)) := by
      apply htriNae (side, a, j, ⟨1, by decide⟩)
      · simp only [triPort, b0_val]; rw [(validCol_comb hg _ _).2.1, hval]
      · simp only [triPort, b1_val]; rw [(validCol_comb hg _ _).2.1, hval]
      · simp only [triPort, b2_val]; exact hneg (side, a, j, ⟨0, by decide⟩)
    have hc2 : nae (val (prefVar side a j.castSucc)) (!val (prefVar side a j.succ)) true := by
      apply htriNae (side, a, j, ⟨2, by decide⟩)
      · simp only [triPort, b0_val]; rw [(validCol_comb hg _ _).2.1, hval]
      · simp only [triPort, b1_val]; exact hneg (side, a, j, ⟨1, by decide⟩)
      · simp only [triPort, b2_val]; rw [(validCol_comb hg _ _).2.1, hp b2]; rfl
    have hc3 : nae (val (cellFor side a j)) (!val (prefVar side a j.succ)) true := by
      apply htriNae (side, a, j, ⟨3, by decide⟩)
      · simp only [triPort, b0_val]; rw [(validCol_comb hg _ _).2.1, hval]
      · simp only [triPort, b1_val]; exact hneg (side, a, j, ⟨2, by decide⟩)
      · simp only [triPort, b2_val]; rw [(validCol_comb hg _ _).2.1, hp b2]; rfl
    exact (nae4_iff _ _ _).1 ⟨hc0, hc1, hc2, hc3⟩
  · intro i
    rw [hg.2 i]
    dsimp [swL, swR]
    rw [(validCol_comb hg (Sum.inr (vCell i.1 i.2)) _).2.1,
        (validCol_comb hg (Sum.inl b2) _).2.1, hp b2, hval]
    change colP p (val (vCell i.1 i.2)) = colP p true ↔ val (vCell i.1 i.2) = true
    constructor
    · exact fun h => colP_inj p h
    · exact fun h => by rw [h]

abbrev DType (k : ℕ) := CombIdx k ⊕ ClauseId k

def coreColor {k : ℕ} (p : Equiv.Perm (Fin 3)) (val : VarId k → Bool) : BusId k → Fin 3
  | Sum.inl c => p c
  | Sum.inr v => colP p (val v)

def clauseBools {k : ℕ} (val : VarId k → Bool) (cl : ClauseId k) : Bool × Bool × Bool :=
  match cl.2.2.2.val with
  | 0 => (val (prefVar cl.1 cl.2.1 cl.2.2.1.castSucc), val (cellFor cl.1 cl.2.1 cl.2.2.1), true)
  | 1 => (val (prefVar cl.1 cl.2.1 cl.2.2.1.castSucc), val (cellFor cl.1 cl.2.1 cl.2.2.1), !val (prefVar cl.1 cl.2.1 cl.2.2.1.succ))
  | 2 => (val (prefVar cl.1 cl.2.1 cl.2.2.1.castSucc), !val (prefVar cl.1 cl.2.1 cl.2.2.1.succ), true)
  | _ => (val (cellFor cl.1 cl.2.1 cl.2.2.1), !val (prefVar cl.1 cl.2.1 cl.2.2.1.succ), true)

lemma clauseBools_nae {k : ℕ} {val : VarId k → Bool} (hok : ValOk val) (cl : ClauseId k) :
    nae (clauseBools val cl).1 (clauseBools val cl).2.1 (clauseBools val cl).2.2 := by
  rcases cl with ⟨side, a, j, ⟨w, hw⟩⟩
  have h4 := (nae4_iff _ _ _).2 (hok.2.2 side a j)
  match w, hw with
  | 0, _ => exact h4.1
  | 1, _ => exact h4.2.1
  | 2, _ => exact h4.2.2.1
  | 3, _ => exact h4.2.2.2

def buildCol {k : ℕ} (π : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin 3)) (bits : DType k → Bool) : Vert k → Fin 3
  | Sum.inl u => coreColor p (permVal π) u
  | Sum.inr (Sum.inl ⟨u, _⟩) => coreColor p (permVal π) u
  | Sum.inr (Sum.inr (Sum.inl ⟨u, _⟩)) => coreColor p (permVal π) u
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (idx, s)))) =>
    let ab := helperVal (coreColor p (permVal π) idx.1) (bits (Sum.inl idx))
    if s then ab.2 else ab.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m)))) =>
    colP p (!(permVal π (negVar m)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (cl, s))))) =>
    let cb := clauseBools (permVal π) cl
    p (triSol0 cb.1 cb.2.1 cb.2.2 (bits (Sum.inr cl)) s)

lemma buildCol_prev {k : ℕ} (π : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin 3)) (bits : DType k → Bool) (u : BusId k) (j : Fin (busLen k u)) :
    buildCol π p bits (prevVert u j) = coreColor p (permVal π) u := by
  dsimp [prevVert]
  split_ifs <;> rfl

lemma buildCol_triPort {k : ℕ} (π : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin 3)) (bits : DType k → Bool) (cl : ClauseId k) :
    buildCol π p bits (triPort k cl b0) = colP p (clauseBools (permVal π) cl).1 ∧
    buildCol π p bits (triPort k cl b1) = colP p (clauseBools (permVal π) cl).2.1 ∧
    buildCol π p bits (triPort k cl b2) = colP p (clauseBools (permVal π) cl).2.2 := by
  rcases cl with ⟨side, a, j, ⟨w, hw⟩⟩
  match w, hw with
  | 0, _ => exact ⟨rfl, rfl, rfl⟩
  | 1, _ => exact ⟨rfl, rfl, rfl⟩
  | 2, _ => exact ⟨rfl, rfl, rfl⟩
  | 3, _ => exact ⟨rfl, rfl, rfl⟩

lemma buildCol_valid {k : ℕ} {A : Finset (Fin k × Fin k)} (π : Equiv.Perm (Fin k))
    (hA : ∀ i : Fin k × Fin k, i ∈ A ↔ π i.1 = i.2)
    (p : Equiv.Perm (Fin 3)) (bits : DType k → Bool) :
    ValidCol k A (buildCol π p bits) := by
  have hok := permVal_ok π
  have hdir : ∀ u v : Vert k, DirEdge k u v → ¬isSwPair k u v →
      buildCol π p bits u ≠ buildCol π p bits v := by
    intro u v h hns
    cases h with
    | base c1 c2 hne =>
      exact fun e => hne (p.injective e)
    | hFlip u j s =>
      have hk := helperVal_ok (coreColor p (permVal π) u) (bits (Sum.inl ⟨u, j⟩))
      cases s
      · exact hk.1
      · exact hk.1.symm
    | hPrev u j s =>
      rw [buildCol_prev]
      have hk := helperVal_ok (coreColor p (permVal π) u) (bits (Sum.inl ⟨u, j⟩))
      cases s
      · exact hk.2.1
      · exact hk.2.2
    | hSpine u j s =>
      have hk := helperVal_ok (coreColor p (permVal π) u) (bits (Sum.inl ⟨u, j⟩))
      cases s
      · exact hk.2.1
      · exact hk.2.2
    | hLeaf u j s =>
      have hk := helperVal_ok (coreColor p (permVal π) u) (bits (Sum.inl ⟨u, j⟩))
      cases s
      · exact hk.2.1
      · exact hk.2.2
    | varB v =>
      exact colP_ne_b0 p (permVal π v)
    | fix0 side a =>
      change colP p (permVal π (prefVar side a 0)) ≠ p b2
      rw [hok.1 side a]
      intro e
      have := p.injective e
      simp [col0, b1, b2] at this
    | fixK side a =>
      change colP p (permVal π (prefVar side a (Fin.last k))) ≠ p b1
      rw [hok.2.1 side a]
      intro e
      have := p.injective e
      simp [col0, b1, b2] at this
    | sw i =>
      exact absurd ⟨i, Or.inl ⟨rfl, rfl⟩⟩ hns
    | negB m =>
      exact colP_ne_b0 p (!(permVal π (negVar m)))
    | negV m =>
      intro e
      have h1 := colP_inj p e
      cases permVal π (negVar m) <;> simp at h1
    | triE cl s1 s2 hne =>
      have hts := triSol0_ok _ _ _ (bits (Sum.inr cl)) (clauseBools_nae hok cl)
      intro e
      have he := p.injective e
      fin_cases s1 <;> fin_cases s2
      · exact hne rfl
      · exact hts.1 he
      · exact hts.2.2.1 he
      · exact hts.1 he.symm
      · exact hne rfl
      · exact hts.2.1 he
      · exact hts.2.2.1 he.symm
      · exact hts.2.1 he.symm
      · exact hne rfl
    | triP cl s =>
      have hts := triSol0_ok _ _ _ (bits (Sum.inr cl)) (clauseBools_nae hok cl)
      have htp := buildCol_triPort π p bits cl
      rcases s with ⟨sv, hsv⟩
      match sv, hsv with
      | 0, hsv => rw [show (⟨0, hsv⟩ : Fin 3) = b0 from rfl, htp.1]; exact fun e => hts.2.2.2.1 (p.injective e)
      | 1, hsv => rw [show (⟨1, hsv⟩ : Fin 3) = b1 from rfl, htp.2.1]; exact fun e => hts.2.2.2.2.1 (p.injective e)
      | 2, hsv => rw [show (⟨2, hsv⟩ : Fin 3) = b2 from rfl, htp.2.2]; exact fun e => hts.2.2.2.2.2 (p.injective e)
  refine ⟨fun u v hadj hns => ?_, fun i => ?_⟩
  · rcases hadj with d | d
    · exact hdir u v d hns
    · exact (hdir v u d (fun ⟨i, hi⟩ => hns ⟨i, hi.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩)).symm
  · rw [hA i]
    change π i.1 = i.2 ↔ colP p (permVal π (vCell i.1 i.2)) = colP p true
    constructor
    · intro h; simp [permVal, h]
    · intro h
      have h1 := colP_inj p h
      simpa [vCell, permVal] using h1

noncomputable def validColEquiv {k : ℕ} {A : Finset (Fin k × Fin k)} (π : Equiv.Perm (Fin k))
    (hA : ∀ i : Fin k × Fin k, i ∈ A ↔ π i.1 = i.2) :
    {g : Vert k → Fin 3 // ValidCol k A g} ≃ Equiv.Perm (Fin 3) × (DType k → Bool) where
  toFun g :=
    (validCol_perm g.2, fun d =>
      match d with
      | Sum.inl ⟨u, j⟩ => decide (g.1 (vHelper u j false) = g.1 (vRoot u) + 1)
      | Sum.inr cl =>
        let cb := clauseBools (permVal π) cl
        triBit0 cb.1 cb.2.1 cb.2.2 (fun s => (validCol_perm g.2).symm (g.1 (vTri cl s))))
  invFun pb := ⟨buildCol π pb.1 pb.2, buildCol_valid π hA pb.1 pb.2⟩
  left_inv := by
    rintro ⟨g, hg⟩
    apply Subtype.ext
    obtain ⟨val, hok, hval, hneg, hmatch⟩ := validCol_extract hg
    have hvalEq : val = permVal π := valOk_unique hok (fun i => by
      apply Bool.eq_iff_iff.mpr
      rw [← hmatch i, hA i, decide_eq_true_eq])
    subst hvalEq
    let p := validCol_perm hg
    have hcore : ∀ u : BusId k, g (vRoot u) = coreColor p (permVal π) u := by
      rintro (c | v)
      · rfl
      · exact hval v
    funext x
    rcases x with u | ⟨u, j⟩ | ⟨u, j⟩ | ⟨⟨u, j⟩, s⟩ | m | ⟨cl, s⟩
    · exact (hcore u).symm
    · exact ((validCol_comb hg u j).1.trans (hcore u)).symm
    · exact ((validCol_comb hg u j).2.1.trans (hcore u)).symm
    · have hc := validCol_comb hg u j
      have heq := (helperEquiv (g (vRoot u))).left_inv ⟨(g (vHelper u j false), g (vHelper u j true)),
        hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
      have hpair : helperVal (g (vRoot u)) (decide (g (vHelper u j false) = g (vRoot u) + 1)) =
          (g (vHelper u j false), g (vHelper u j true)) := congrArg Subtype.val heq
      change (if s then (helperVal (coreColor p (permVal π) u) _).2
              else (helperVal (coreColor p (permVal π) u) _).1) = g (vHelper u j s)
      rw [← hcore u, hpair]
      cases s <;> rfl
    · exact (hneg m).symm
    · have hokπ := permVal_ok π
      have hnae := clauseBools_nae hokπ cl
      have e01 := validCol_dir hg (DirEdge.triE cl b0 b1 (by decide)) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
      have e12 := validCol_dir hg (DirEdge.triE cl b1 b2 (by decide)) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
      have e02 := validCol_dir hg (DirEdge.triE cl b0 b2 (by decide)) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
      have p0 := validCol_dir hg (DirEdge.triP cl b0) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
      have p1 := validCol_dir hg (DirEdge.triP cl b1) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
      have p2 := validCol_dir hg (DirEdge.triP cl b2) (nonSw_of_not_swEnd (not_swEnd_tri _ _))
      have gtp : g (triPort k cl b0) = colP p (clauseBools (permVal π) cl).1 ∧
                 g (triPort k cl b1) = colP p (clauseBools (permVal π) cl).2.1 ∧
                 g (triPort k cl b2) = colP p (clauseBools (permVal π) cl).2.2 := by
        rcases cl with ⟨side, a, j, ⟨w, hw⟩⟩
        match w, hw with
        | 0, _ =>
          refine ⟨?_, ?_, ?_⟩
          · simp only [triPort, clauseBools, b0_val]; rw [(validCol_comb hg _ _).2.1, hval]
          · simp only [triPort, clauseBools, b1_val]; rw [(validCol_comb hg _ _).2.1, hval]
          · simp only [triPort, clauseBools, b2_val]; rw [(validCol_comb hg _ _).2.1]; rfl
        | 1, _ =>
          refine ⟨?_, ?_, ?_⟩
          · simp only [triPort, clauseBools, b0_val]; rw [(validCol_comb hg _ _).2.1, hval]
          · simp only [triPort, clauseBools, b1_val]; rw [(validCol_comb hg _ _).2.1, hval]
          · simp only [triPort, clauseBools, b2_val]; exact hneg _
        | 2, _ =>
          refine ⟨?_, ?_, ?_⟩
          · simp only [triPort, clauseBools, b0_val]; rw [(validCol_comb hg _ _).2.1, hval]
          · simp only [triPort, clauseBools, b1_val]; exact hneg _
          · simp only [triPort, clauseBools, b2_val]; rw [(validCol_comb hg _ _).2.1]; rfl
        | 3, _ =>
          refine ⟨?_, ?_, ?_⟩
          · simp only [triPort, clauseBools, b0_val]; rw [(validCol_comb hg _ _).2.1, hval]
          · simp only [triPort, clauseBools, b1_val]; exact hneg _
          · simp only [triPort, clauseBools, b2_val]; rw [(validCol_comb hg _ _).2.1]; rfl
      rw [gtp.1] at p0; rw [gtp.2.1] at p1; rw [gtp.2.2] at p2
      have hinv := tri_left_inv0 _ _ _ hnae (fun r => p.symm (g (vTri cl r)))
        (fun e => e01 (p.symm.injective e))
        (fun e => e12 (p.symm.injective e))
        (fun e => e02 (p.symm.injective e))
        (fun e => p0 (by simpa [colP] using congrArg p e))
        (fun e => p1 (by simpa [colP] using congrArg p e))
        (fun e => p2 (by simpa [colP] using congrArg p e))
      have hs := congrFun hinv s
      exact (congrArg p hs).trans (p.apply_symm_apply _)
  right_inv := by
    rintro ⟨p, bits⟩
    apply Prod.ext
    · apply Equiv.ext
      intro c
      exact validCol_perm_apply (buildCol_valid π hA p bits) c
    · funext d
      rcases d with ⟨u, j⟩ | cl
      · exact (helperEquiv (coreColor p (permVal π) u)).right_inv (bits (Sum.inl ⟨u, j⟩))
      · have hsymm : ∀ x : Fin 3, (validCol_perm (buildCol_valid π hA p bits)).symm (p x) = x := by
          intro x
          have h1 : validCol_perm (buildCol_valid π hA p bits) x = p x :=
            validCol_perm_apply (buildCol_valid π hA p bits) x
          rw [← h1]
          exact (validCol_perm (buildCol_valid π hA p bits)).symm_apply_apply x
        have hfun : (fun s => (validCol_perm (buildCol_valid π hA p bits)).symm
            (buildCol π p bits (vTri cl s))) =
            triSol0 (clauseBools (permVal π) cl).1 (clauseBools (permVal π) cl).2.1
              (clauseBools (permVal π) cl).2.2 (bits (Sum.inr cl)) := by
          funext s
          exact hsymm _
        change triBit0 _ _ _ (fun s => (validCol_perm (buildCol_valid π hA p bits)).symm
            (buildCol π p bits (vTri cl s))) = bits (Sum.inr cl)
        rw [hfun]
        exact tri_right_inv0 _ _ _ (bits (Sum.inr cl)) (clauseBools_nae (permVal_ok π) cl)

lemma card_combIdx (k : ℕ) : Fintype.card (CombIdx k) = 35 * k * k + 18 * k := by
  rw [Fintype.card_sigma, Fintype.sum_sum_type]
  have hL : (∑ c : Fin 3, busLen k (Sum.inl c)) = 16 * k * k + 6 * k := by
    rw [Fin.sum_univ_three]
    have hB : busLen k (Sum.inl 0) = 9 * k * k + 2 * k := by
      change Fintype.card (BPort k) = 9 * k * k + 2 * k
      simp only [BPort, VarId, NegId, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
    have hF : busLen k (Sum.inl 1) = 2 * k := by
      change Fintype.card (FPort k) = 2 * k
      simp only [FPort, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have hT : busLen k (Sum.inl 2) = 7 * k * k + 2 * k := by
      change Fintype.card (TPort k) = 7 * k * k + 2 * k
      simp only [TPort, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    rw [hB, hF, hT]; ring
  have hR : (∑ v : VarId k, busLen k (Sum.inr v)) = 19 * k * k + 12 * k := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ x : Fin k × Fin k, busLen k (Sum.inr (Sum.inl x))) = 7 * k * k := by
      simp only [busLen, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      ring
    have h23 : (∑ y : (Fin k × Fin (k + 1)) ⊕ (Fin k × Fin (k + 1)), busLen k (Sum.inr (Sum.inr y))) =
        12 * k * (k + 1) := by
      rw [Fintype.sum_sum_type]
      simp only [busLen, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      ring
    rw [h1, h23]; ring
  simp only [Fintype.card_fin]
  rw [hL, hR]; ring

lemma card_vert (k : ℕ) : Fintype.card (Vert k) = 173 * k * k + 74 * k + 3 := by
  simp only [Vert, BusId, VarId, NegId, ClauseId, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  rw [card_combIdx]
  ring

lemma card_dtype (k : ℕ) : Fintype.card (DType k) = 43 * k * k + 18 * k := by
  simp only [DType, Fintype.card_sum]
  rw [card_combIdx]
  have hCl : Fintype.card (ClauseId k) = 8 * k * k := by
    simp only [ClauseId, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [hCl]
  ring

def mkEdge {n : ℕ} (a b : Fin n) (h : a ≠ b) : {uv : Fin n × Fin n // uv.1 < uv.2} :=
  if hab : a < b then ⟨(a, b), hab⟩
  else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt hab) h.symm⟩

lemma mkEdge_ends {n : ℕ} [DecidableEq (Fin n)] (a b : Fin n) (h : a ≠ b) :
    ({(mkEdge a b h).val.1, (mkEdge a b h).val.2} : Finset (Fin n)) = {a, b} := by
  unfold mkEdge
  split_ifs
  · rfl
  · exact Finset.pair_comm b a

lemma mkEdge_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    mkEdge a b hab = mkEdge c d hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro heq
    have hset : ({a, b} : Finset (Fin n)) = {c, d} := by
      rw [← mkEdge_ends a b hab, ← mkEdge_ends c d hcd, heq]
    have ha : a ∈ ({c, d} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset (Fin n)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Subtype.ext
      unfold mkEdge
      split_ifs with h1 h2 h2
      · exact absurd (lt_trans h1 h2) (lt_irrefl a)
      · rfl
      · rfl
      · have hle1 : b ≤ a := le_of_not_gt h1
        have hle2 : a ≤ b := le_of_not_gt h2
        exact absurd (le_antisymm hle2 hle1) hab

lemma card_lt_fin3 : Fintype.card {uv : Fin 3 × Fin 3 // uv.1 < uv.2} = 3 := by
  let e : {uv : Fin 3 × Fin 3 // uv.1 < uv.2} ≃ Fin 3 :=
    { toFun := fun ⟨⟨a, b⟩, _⟩ => if a = 0 then (if b = 1 then 0 else 1) else 2
      invFun := fun i => match i.val with
        | 0 => ⟨(0, 1), by decide⟩
        | 1 => ⟨(0, 2), by decide⟩
        | _ => ⟨(1, 2), by decide⟩
      left_inv := by
        rintro ⟨⟨⟨av, ha⟩, ⟨bv, hb⟩⟩, h⟩
        have hlt : av < bv := h
        apply Subtype.ext
        match av, ha, bv, hb with
        | 0, _, 1, _ => rfl
        | 0, _, 2, _ => rfl
        | 1, _, 2, _ => rfl
        | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => omega
      right_inv := by
        rintro ⟨iv, hi⟩
        match iv, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

lemma fin3_lt_cases (a b : Fin 3) (h : a < b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  have hlt : av < bv := h
  match av, ha, bv, hb with
  | 0, _, 1, _ => exact Or.inl ⟨rfl, rfl⟩
  | 1, _, 2, _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | 0, _, 2, _ => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => omega

lemma fin3_inj_of_tri (f : Fin 3 → Fin 3) (h01 : f 0 ≠ f 1) (h12 : f 1 ≠ f 2) (h02 : f 0 ≠ f 2) :
    Function.Injective f := by
  intro a b h
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  match av, ha, bv, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
  | 0, _, 1, _ => exact absurd h h01
  | 1, _, 0, _ => exact absurd h.symm h01
  | 1, _, 2, _ => exact absurd h h12
  | 2, _, 1, _ => exact absurd h.symm h12
  | 0, _, 2, _ => exact absurd h h02
  | 2, _, 0, _ => exact absurd h.symm h02

lemma case_zero :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ n d : Nat, n ≤ 2048 * (0 + 1) ^ 2 ∧ d ≤ n ∧
      let V := Fin n
      let I := Fin 0 × Fin 0
      let E := {uv : V × V // uv.1 < uv.2}
      ∃ (H : Finset E) (sw : I → E),
        Function.Injective sw ∧ (∀ i, sw i ∈ H) ∧
        let ends := fun (e : E) => ({e.val.1, e.val.2} : Finset V)
        let marked := Finset.univ.image sw
        (∀ v : V, (H.filter (fun e => v ∈ ends e)).card ≤ 4) ∧
        (∀ i j : I, i ≠ j → Disjoint (ends (sw i)) (ends (sw j))) ∧
        (∀ e ∈ H, (∃ i, e.val.1 ∈ ends (sw i)) → (∃ j, e.val.2 ∈ ends (sw j)) → e ∈ marked) ∧
        ∀ A : Finset I,
          ((Finset.univ : Finset (V → Fin 3)).filter (fun f =>
            (∀ e ∈ H, e ∉ marked → f e.val.1 ≠ f e.val.2) ∧
            ∀ i : I, i ∈ A ↔ f (sw i).val.1 = f (sw i).val.2)).card =
            if ∃ π : Equiv.Perm (Fin 0), ∀ i : I, i ∈ A ↔ π i.1 = i.2 then 6 * 2 ^ d else 0 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  refine ⟨3, 0, Nat.le_add_right 3 2045, Nat.zero_le 3, Finset.univ, fun i => Fin.elim0 i.1,
    fun i => Fin.elim0 i.1, fun i => Fin.elim0 i.1, ?_, fun i => Fin.elim0 i.1,
    fun _ _ ⟨i, _⟩ => Fin.elim0 i.1, ?_⟩
  · intro v
    change (Finset.univ.filter (fun e : {uv : Fin 3 × Fin 3 // uv.1 < uv.2} =>
        v ∈ ({e.val.1, e.val.2} : Finset (Fin 3)))).card ≤ 4
    have hsub : (Finset.univ.filter (fun e : {uv : Fin 3 × Fin 3 // uv.1 < uv.2} =>
        v ∈ ({e.val.1, e.val.2} : Finset (Fin 3)))).card ≤
        (Finset.univ : Finset {uv : Fin 3 × Fin 3 // uv.1 < uv.2}).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hcard : (Finset.univ : Finset {uv : Fin 3 × Fin 3 // uv.1 < uv.2}).card = 3 := by
      rw [Finset.card_univ]
      convert card_lt_fin3
    exact le_trans hsub (by rw [hcard]; exact Nat.le_succ 3)
  · intro A
    have hpos : ∃ π : Equiv.Perm (Fin 0), ∀ i : Fin 0 × Fin 0, i ∈ A ↔ π i.1 = i.2 :=
      ⟨Equiv.refl _, fun i => Fin.elim0 i.1⟩
    simp only [hpos, ↓reduceIte]
    have hnotm : ∀ e : {uv : Fin 3 × Fin 3 // uv.1 < uv.2},
        e ∉ Finset.univ.image (fun i : Fin 0 × Fin 0 => (Fin.elim0 i.1 : {uv : Fin 3 × Fin 3 // uv.1 < uv.2})) := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨i, _, _⟩ := he
      exact Fin.elim0 i.1
    have heq : (Finset.univ.filter (fun f : Fin 3 → Fin 3 =>
        (∀ e ∈ (Finset.univ : Finset {uv : Fin 3 × Fin 3 // uv.1 < uv.2}),
          e ∉ (Finset.univ.image (fun i : Fin 0 × Fin 0 => (Fin.elim0 i.1 : {uv : Fin 3 × Fin 3 // uv.1 < uv.2}))) → f e.val.1 ≠ f e.val.2) ∧
        ∀ i : Fin 0 × Fin 0, i ∈ A ↔ f (Fin.elim0 i.1 : {uv : Fin 3 × Fin 3 // uv.1 < uv.2}).val.1 = f (Fin.elim0 i.1 : {uv : Fin 3 × Fin 3 // uv.1 < uv.2}).val.2)) =
        Finset.univ.filter (fun f : Fin 3 → Fin 3 => f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 0 ≠ f 2) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, _⟩
        refine ⟨h1 ⟨(0, 1), Nat.zero_lt_one⟩ trivial (hnotm _),
          h1 ⟨(1, 2), Nat.lt_succ_self 1⟩ trivial (hnotm _),
          h1 ⟨(0, 2), Nat.zero_lt_two⟩ trivial (hnotm _)⟩
      · rintro ⟨h01, h12, h02⟩
        refine ⟨?_, fun i => Fin.elim0 i.1⟩
        rintro ⟨⟨a, b⟩, hab⟩ _ _
        rcases fin3_lt_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h01
        · exact h12
        · exact h02
    rw [heq]
    have h6 : (Finset.univ.filter (fun f : Fin 3 → Fin 3 => f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 0 ≠ f 2)).card = 6 := by
      let e : {f : Fin 3 → Fin 3 // f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 0 ≠ f 2} ≃ Equiv.Perm (Fin 3) :=
        { toFun := fun f => Equiv.ofBijective f.1 ((Finite.injective_iff_bijective).1
            (fin3_inj_of_tri f.1 f.2.1 f.2.2.1 f.2.2.2))
          invFun := fun p => ⟨p, p.injective.ne (ne_of_lt (Nat.zero_lt_one : (0 : Fin 3) < 1)), p.injective.ne (ne_of_lt (Nat.lt_succ_self 1 : (1 : Fin 3) < 2)), p.injective.ne (ne_of_lt (Nat.zero_lt_two : (0 : Fin 3) < 2))⟩
          left_inv := fun ⟨f, _⟩ => by ext x; rfl
          right_inv := fun p => by ext x; rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
      rfl
    exact h6

lemma case_pos (k : ℕ) (hk : 0 < k) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ n d : Nat, n ≤ 2048 * (k + 1) ^ 2 ∧ d ≤ n ∧
      let V := Fin n
      let I := Fin k × Fin k
      let E := {uv : V × V // uv.1 < uv.2}
      ∃ (H : Finset E) (sw : I → E),
        Function.Injective sw ∧ (∀ i, sw i ∈ H) ∧
        let ends := fun (e : E) => ({e.val.1, e.val.2} : Finset V)
        let marked := Finset.univ.image sw
        (∀ v : V, (H.filter (fun e => v ∈ ends e)).card ≤ 4) ∧
        (∀ i j : I, i ≠ j → Disjoint (ends (sw i)) (ends (sw j))) ∧
        (∀ e ∈ H, (∃ i, e.val.1 ∈ ends (sw i)) → (∃ j, e.val.2 ∈ ends (sw j)) → e ∈ marked) ∧
        ∀ A : Finset I,
          ((Finset.univ : Finset (V → Fin 3)).filter (fun f =>
            (∀ e ∈ H, e ∉ marked → f e.val.1 ≠ f e.val.2) ∧
            ∀ i : I, i ∈ A ↔ f (sw i).val.1 = f (sw i).val.2)).card =
            if ∃ π : Equiv.Perm (Fin k), ∀ i : I, i ∈ A ↔ π i.1 = i.2 then 6 * 2 ^ d else 0 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let n := Fintype.card (Vert k)
  let d := Fintype.card (DType k)
  let eV : Vert k ≃ Fin n := Fintype.equivFin (Vert k)
  have hn : n = 173 * k * k + 74 * k + 3 := card_vert k
  have hd : d = 43 * k * k + 18 * k := card_dtype k
  have hn_le' : 173 * k * k + 74 * k + 3 ≤ 2048 * (k + 1) ^ 2 := by nlinarith
  have hd_le' : 43 * k * k + 18 * k ≤ 173 * k * k + 74 * k + 3 := by nlinarith
  have hn_le : n ≤ 2048 * (k + 1) ^ 2 := hn ▸ hn_le'
  have hd_le : d ≤ n := hd ▸ hn ▸ hd_le'
  let V := Fin n
  let I := Fin k × Fin k
  let E := {uv : V × V // uv.1 < uv.2}
  let H : Finset E := Finset.univ.filter (fun e => adj k (eV.symm e.val.1) (eV.symm e.val.2))
  let sw : I → E := fun i => mkEdge (eV (swL i)) (eV (swR k i)) (eV.injective.ne (swL_ne_swR i i))
  have hsw_inj : Function.Injective sw := by
    intro i j hij
    rcases (mkEdge_eq_iff _ _).1 hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact swL_inj (eV.injective h1)
    · exact absurd (eV.injective h1) (swL_ne_swR i j)
  have hsw_mem : ∀ i : I, sw i ∈ H := by
    intro i
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [sw, mkEdge]
    split_ifs
    · simp only [Equiv.symm_apply_apply]
      exact Or.inl (DirEdge.sw i)
    · simp only [Equiv.symm_apply_apply]
      exact Or.inr (DirEdge.sw i)
  have hdeg : ∀ v : V, (H.filter (fun e => v ∈ ({e.val.1, e.val.2} : Finset V))).card ≤ 4 := by
    intro v
    let other : E → Vert k := fun e => eV.symm (if e.val.1 = v then e.val.2 else e.val.1)
    have hmap : ∀ e ∈ H.filter (fun e => v ∈ ({e.val.1, e.val.2} : Finset V)),
        other e ∈ (nbrsList k hk (eV.symm v)).toFinset := by
      intro e he
      simp only [Finset.mem_filter, H, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at he
      rw [List.mem_toFinset]
      apply adj_mem_nbrs hk
      rcases he.2 with h1 | h2
      · simp only [other, h1.symm, ↓reduceIte]
        rw [h1]
        exact he.1
      · have hne : e.val.1 ≠ v := fun h => ne_of_lt e.2 (h.trans h2)
        simp only [other, hne, ↓reduceIte]
        rw [h2]
        exact adj_symm he.1
    have hinj : Set.InjOn other (H.filter (fun e => v ∈ ({e.val.1, e.val.2} : Finset V)) : Set E) := by
      intro e1 he1 e2 he2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he1 he2
      have h12 : (if e1.val.1 = v then e1.val.2 else e1.val.1) =
          (if e2.val.1 = v then e2.val.2 else e2.val.1) := eV.symm.injective heq
      apply Subtype.ext
      rcases he1.2 with h1a | h1b <;> rcases he2.2 with h2a | h2b
      · simp only [h1a.symm, h2a.symm, ↓reduceIte] at h12
        exact Prod.ext (h1a.symm.trans h2a) h12
      · have h2ne : e2.val.1 ≠ v := fun h => ne_of_lt e2.2 (h.trans h2b)
        simp only [h1a.symm, h2ne, ↓reduceIte] at h12
        have hlt1 : v < e2.val.1 := by rw [h1a, ← h12]; exact e1.2
        have hlt2 : e2.val.1 < v := by rw [h2b]; exact e2.2
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl v)
      · have h1ne : e1.val.1 ≠ v := fun h => ne_of_lt e1.2 (h.trans h1b)
        simp only [h1ne, h2a.symm, ↓reduceIte] at h12
        have hlt1 : e1.val.1 < v := by rw [h1b]; exact e1.2
        have hlt2 : v < e1.val.1 := by rw [h2a, h12]; exact e2.2
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · have h1ne : e1.val.1 ≠ v := fun h => ne_of_lt e1.2 (h.trans h1b)
        have h2ne : e2.val.1 ≠ v := fun h => ne_of_lt e2.2 (h.trans h2b)
        simp only [h1ne, h2ne, ↓reduceIte] at h12
        exact Prod.ext h12 (h1b.symm.trans h2b)
    have hcard := Finset.card_le_card_of_injOn other hmap hinj
    have hlen := List.toFinset_card_le (nbrsList k hk (eV.symm v))
    have h4 := nbrsList_len k hk (eV.symm v)
    exact le_trans (le_trans hcard hlen) h4
  have hdisj : ∀ i j : I, i ≠ j →
      Disjoint ({(sw i).val.1, (sw i).val.2} : Finset V) ({(sw j).val.1, (sw j).val.2} : Finset V) := by
    intro i j hij
    dsimp only [sw]
    rw [mkEdge_ends, mkEdge_ends]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hij (swL_inj (eV.injective h))
    · exact swL_ne_swR i j (eV.injective h)
    · exact swL_ne_swR j i (eV.injective h).symm
    · exact hij (swR_inj (eV.injective h))
  have hswEnd_iff : ∀ x : V, (∃ i : I, x ∈ ({(sw i).val.1, (sw i).val.2} : Finset V)) ↔ isSwEnd k (eV.symm x) := by
    intro x
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [sw] at hi
      rw [mkEdge_ends] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨i, Or.inl (eV.symm_apply_apply _)⟩
      · exact ⟨i, Or.inr (eV.symm_apply_apply _)⟩
    · rintro ⟨i, h | h⟩
      · refine ⟨i, ?_⟩
        dsimp only [sw]
        rw [mkEdge_ends]
        have hx : x = eV (swL i) := (eV.apply_symm_apply x).symm.trans (congrArg eV h)
        rw [hx]
        exact Finset.mem_insert_self _ _
      · refine ⟨i, ?_⟩
        dsimp only [sw]
        rw [mkEdge_ends]
        have hx : x = eV (swR k i) := (eV.apply_symm_apply x).symm.trans (congrArg eV h)
        rw [hx]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hswPair_iff : ∀ e : E, e ∈ Finset.univ.image sw ↔ isSwPair k (eV.symm e.val.1) (eV.symm e.val.2) := by
    intro e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [sw, mkEdge]
      split_ifs
      · exact ⟨i, Or.inl ⟨eV.symm_apply_apply _, eV.symm_apply_apply _⟩⟩
      · exact ⟨i, Or.inr ⟨eV.symm_apply_apply _, eV.symm_apply_apply _⟩⟩
    · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨i, ?_⟩
        have e1 : e.val.1 = eV (swL i) := (eV.apply_symm_apply _).symm.trans (congrArg eV h1)
        have e2 : e.val.2 = eV (swR k i) := (eV.apply_symm_apply _).symm.trans (congrArg eV h2)
        apply Subtype.ext
        have hlt : eV (swL i) < eV (swR k i) := by rw [← e1, ← e2]; exact e.2
        dsimp only [sw, mkEdge]
        simp only [hlt, ↓reduceDIte]
        exact Prod.ext e1.symm e2.symm
      · refine ⟨i, ?_⟩
        have e1 : e.val.1 = eV (swR k i) := (eV.apply_symm_apply _).symm.trans (congrArg eV h1)
        have e2 : e.val.2 = eV (swL i) := (eV.apply_symm_apply _).symm.trans (congrArg eV h2)
        apply Subtype.ext
        have hlt : eV (swR k i) < eV (swL i) := by rw [← e1, ← e2]; exact e.2
        have hnot : ¬(eV (swL i) < eV (swR k i)) := not_lt_of_gt hlt
        dsimp only [sw, mkEdge]
        simp only [hnot, ↓reduceDIte]
        exact Prod.ext e1.symm e2.symm
  have hno_unmarked : ∀ e ∈ H, (∃ i, e.val.1 ∈ ({(sw i).val.1, (sw i).val.2} : Finset V)) →
      (∃ j, e.val.2 ∈ ({(sw j).val.1, (sw j).val.2} : Finset V)) → e ∈ Finset.univ.image sw := by
    intro e he h1 h2
    rw [hswPair_iff]
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact adj_swEnds he ((hswEnd_iff _).1 h1) ((hswEnd_iff _).1 h2)
  refine ⟨n, d, hn_le, hd_le, H, sw, hsw_inj, hsw_mem, hdeg, hdisj, hno_unmarked, ?_⟩
  intro A
  let goodF := (Finset.univ : Finset (V → Fin 3)).filter (fun f =>
    (∀ e ∈ H, e ∉ Finset.univ.image sw → f e.val.1 ≠ f e.val.2) ∧
    ∀ i : I, i ∈ A ↔ f (sw i).val.1 = f (sw i).val.2)
  have hpred : ∀ f : V → Fin 3,
      ((∀ e ∈ H, e ∉ Finset.univ.image sw → f e.val.1 ≠ f e.val.2) ∧
        ∀ i : I, i ∈ A ↔ f (sw i).val.1 = f (sw i).val.2) ↔
      ValidCol k A (f ∘ eV) := by
    intro f
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · intro u v hadj hns
        have hne : eV u ≠ eV v := eV.injective.ne (fun e => adj_irrefl (e ▸ hadj))
        let e : E := mkEdge (eV u) (eV v) hne
        have heH : e ∈ H := by
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [e, mkEdge]
          split_ifs
          · simp only [Equiv.symm_apply_apply]; exact hadj
          · simp only [Equiv.symm_apply_apply]; exact adj_symm hadj
        have heM : e ∉ Finset.univ.image sw := by
          rw [hswPair_iff]
          dsimp only [e, mkEdge]
          split_ifs
          · simp only [Equiv.symm_apply_apply]; exact hns
          · simp only [Equiv.symm_apply_apply]
            intro ⟨i, hi⟩
            exact hns ⟨i, hi.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
        have hfv := h1 e heH heM
        dsimp only [e, mkEdge] at hfv
        split_ifs at hfv
        · exact hfv
        · exact hfv.symm
      · intro i
        rw [h2 i]
        dsimp only [sw, mkEdge, Function.comp_apply]
        split_ifs
        · rfl
        · exact eq_comm
    · intro hg
      refine ⟨?_, ?_⟩
      · intro e heH heM
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at heH
        rw [hswPair_iff] at heM
        have hne := hg.1 (eV.symm e.val.1) (eV.symm e.val.2) heH heM
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hne
        exact hne
      · intro i
        rw [hg.2 i]
        dsimp only [sw, mkEdge, Function.comp_apply]
        split_ifs
        · rfl
        · exact eq_comm
  have hcard_eq : goodF.card = Fintype.card {g : Vert k → Fin 3 // ValidCol k A g} := by
    have eFun : {f : V → Fin 3 // f ∈ goodF} ≃ {g : Vert k → Fin 3 // ValidCol k A g} :=
      { toFun := fun f => ⟨f.1 ∘ eV, (hpred f.1).1 (Finset.mem_filter.1 f.2).2⟩
        invFun := fun g => ⟨g.1 ∘ eV.symm, by
          simp only [goodF, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hpred]
          have hcomp : (g.1 ∘ eV.symm) ∘ eV = g.1 := by
            funext x; exact congrArg g.1 (eV.symm_apply_apply x)
          rw [hcomp]
          exact g.2⟩
        left_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext; funext x; exact congrArg f (eV.apply_symm_apply x)
        right_inv := fun ⟨g, _⟩ => by
          apply Subtype.ext; funext x; exact congrArg g (eV.symm_apply_apply x) }
    rw [← Fintype.card_coe goodF, Fintype.card_congr eFun]
  rw [hcard_eq]
  split_ifs with hperm
  · obtain ⟨π, hπ⟩ := hperm
    rw [Fintype.card_congr (validColEquiv π hπ), Fintype.card_prod,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    change Nat.factorial 3 * 2 ^ d = 6 * 2 ^ d
    rfl
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨g, hg⟩ => hperm ?_⟩
    obtain ⟨val, hok, _, _, hmatch⟩ := validCol_extract hg
    exact (valOk_iff_perm A).1 ⟨val, hok, hmatch⟩

end PEqualNP.Outside.L_lib_3013_aux

theorem PEqualNP.Outside.L_lib_3013 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, ∃ n d : Nat, n ≤ 2048*(k+1)^2 ∧ d ≤ n ∧
  let V := Fin n
  let I := Fin k × Fin k
  let E := {uv : V × V // uv.1 < uv.2}
  ∃ (H : Finset E) (sw : I → E),
    Function.Injective sw ∧ (∀ i, sw i ∈ H) ∧
    let ends := fun (e : E) => ({e.val.1,e.val.2} : Finset V)
    let marked := Finset.univ.image sw
    (∀ v : V, (H.filter (fun e => v ∈ ends e)).card ≤ 4) ∧
    (∀ i j : I, i ≠ j → Disjoint (ends (sw i)) (ends (sw j))) ∧
    (∀ e ∈ H, (∃ i, e.val.1 ∈ ends (sw i)) → (∃ j, e.val.2 ∈ ends (sw j)) → e ∈ marked) ∧
    ∀ A : Finset I,
      ((Finset.univ : Finset (V → Fin 3)).filter (fun f =>
        (∀ e ∈ H, e ∉ marked → f e.val.1 ≠ f e.val.2) ∧
        ∀ i : I, i ∈ A ↔ f (sw i).val.1 = f (sw i).val.2)).card =
        if ∃ π : Equiv.Perm (Fin k), ∀ i : I, i ∈ A ↔ π i.1 = i.2 then 6*2^d else 0) := by
  intro k
  by_cases hk : k = 0
  · subst hk
    exact PEqualNP.Outside.L_lib_3013_aux.case_zero
  · exact PEqualNP.Outside.L_lib_3013_aux.case_pos k (Nat.pos_of_ne_zero hk)
