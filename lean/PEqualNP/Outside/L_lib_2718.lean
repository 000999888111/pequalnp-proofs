import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2718

def runL {X : Type} (ask : List (Nat × Nat) → X) (a b : X → Nat) (k : Nat) : List (Nat × Nat) :=
  Nat.rec ([] : List (Nat × Nat)) (fun _ t => let p := ask t
                  (a p,b p) :: t) k

lemma runL_succ {X : Type} (ask : List (Nat × Nat) → X) (a b : X → Nat) (n : Nat) :
    runL ask a b (n + 1) = (a (ask (runL ask a b n)), b (ask (runL ask a b n))) :: runL ask a b n :=
  rfl

lemma runL_length {X : Type} (ask : List (Nat × Nat) → X) (a b : X → Nat) (n : Nat) :
    (runL ask a b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runL_succ, List.length_cons, ih]

lemma runL_drop {X : Type} (ask : List (Nat × Nat) → X) (a b : X → Nat) :
    ∀ d n, (runL ask a b (n + d)).drop d = runL ask a b n := by
  intro d
  induction d with
  | zero => intro n; simp
  | succ d ih =>
    intro n
    rw [show n + (d + 1) = (n + d) + 1 by omega, runL_succ, List.drop_succ_cons, ih]

lemma runL_mem {X : Type} (ask : List (Nat × Nat) → X) (a b : X → Nat) (n : Nat) :
    ∀ x ∈ runL ask a b n, ∃ q, x = (a q, b q) := by
  induction n with
  | zero => intro x hx; simp [runL] at hx
  | succ n ih =>
    intro x hx
    rw [runL_succ] at hx
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨_, h⟩
    · exact ih x h

def mn : List (Nat × Nat) → Nat
  | [] => 0
  | [e] => max e.1 e.2
  | e :: e' :: t => min (max e.1 e.2) (mn (e' :: t))

lemma mn_le : ∀ t : List (Nat × Nat), ∀ x ∈ t, mn t ≤ max x.1 x.2 := by
  intro t
  induction t with
  | nil => intro x hx; simp at hx
  | cons e t ih =>
    intro x hx
    cases t with
    | nil =>
      simp at hx; subst hx; simp [mn]
    | cons e' t' =>
      simp only [mn]
      rcases List.mem_cons.mp hx with h | h
      · subst h; exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih x h)

lemma mn_mem : ∀ t : List (Nat × Nat), t ≠ [] → ∃ x ∈ t, mn t = max x.1 x.2 := by
  intro t
  induction t with
  | nil => intro h; exact absurd rfl h
  | cons e t ih =>
    intro _
    cases t with
    | nil => exact ⟨e, by simp, by simp [mn]⟩
    | cons e' t' =>
      obtain ⟨x, hx, hx2⟩ := ih (by simp)
      simp only [mn]
      rcases le_total (max e.1 e.2) (mn (e' :: t')) with h | h
      · exact ⟨e, by simp, min_eq_left h⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, (min_eq_right h).trans hx2⟩

inductive St where
  | skip (i u : Nat)
  | bin (i L h : Nat)
  | f2 (i h : Nat)

def pt (m' M' i j : Nat) : Fin (m' + 1) × Fin (M' + 1) :=
  (⟨min i m', by omega⟩, ⟨min j M', by omega⟩)

def upd (m B : Nat) : St → Nat × Nat → St
  | .skip i u, e => if m ≤ i then .skip i u else if B ≤ u then
      (if e.1 ≤ e.2 then .skip i (u - B) else .bin i (u - B + 1) u) else .bin i 0 u
  | .bin i L h, e => if L < h then
      (if e.1 ≤ e.2 then .bin i L ((L + h) / 2) else .bin i ((L + h) / 2 + 1) h) else .f2 i h
  | .f2 i h, _ => .skip (i + 1) h

def replay (m M B : Nat) : List (Nat × Nat) → St
  | [] => .skip 0 M
  | e :: t => upd m B (replay m M B t) e

def qry (m' M' B : Nat) : St → Fin (m' + 1) × Fin (M' + 1)
  | .skip i u => pt m' M' i (u - B)
  | .bin i L h => if L < h then pt m' M' i ((L + h) / 2) else pt m' M' i h
  | .f2 i h => pt m' M' i (h - 1)

def pot (m B c : Nat) : St → Nat
  | .skip i u => u / B + (m - i) * (c + 3)
  | .bin i L h => h / B + Nat.clog 2 (h + 1 - L) + 2 + (m - i - 1) * (c + 3)
  | .f2 i h => h / B + 1 + (m - i - 1) * (c + 3)

def dn (m : Nat) : St → Prop
  | .skip i _ => m ≤ i
  | _ => False

lemma dn_upd (m B : Nat) (s : St) (e : Nat × Nat) (h : dn m s) : upd m B s e = s := by
  cases s with
  | skip i u => simp only [dn] at h; simp [upd, h]
  | bin => simp [dn] at h
  | f2 => simp [dn] at h

lemma dn_ex (m : Nat) (s : St) (h : dn m s) : ∃ i u, s = .skip i u ∧ m ≤ i := by
  cases s with
  | skip i u => exact ⟨i, u, rfl, h⟩
  | bin => simp [dn] at h
  | f2 => simp [dn] at h

lemma clogh (n n' : Nat) (hn : 2 ≤ n) (h : n' ≤ (n + 1) / 2) :
    Nat.clog 2 n' + 1 ≤ Nat.clog 2 n := by
  rw [Nat.clog_of_two_le (by norm_num) hn]
  have := Nat.clog_mono_right 2 (show n' ≤ (n + 2 - 1) / 2 by omega)
  omega

lemma pot_pos (m B c : Nat) (s : St) (hs : ¬ dn m s) : 1 ≤ pot m B c s := by
  cases s with
  | skip i u =>
    simp only [dn, not_le] at hs
    have := Nat.mul_le_mul (show 1 ≤ m - i by omega) (show 1 ≤ c + 3 by omega)
    simp only [pot]; generalize u / B = x at *; omega
  | bin i L h => simp only [pot]; generalize h / B = x; omega
  | f2 i h => simp only [pot]; generalize h / B = x; omega

lemma pot_step (m B c : Nat) (hB : 0 < B) (hc : Nat.clog 2 B = c) (s : St) (e : Nat × Nat)
    (hs : ¬ dn m s) : pot m B c (upd m B s e) + 1 ≤ pot m B c s := by
  have key : ∀ i, i < m → (m - i) * (c + 3) = (m - i - 1) * (c + 3) + (c + 3) := by
    intro i hi
    obtain ⟨d, hd⟩ : ∃ d, m - i = d + 1 := ⟨m - i - 1, by omega⟩
    rw [hd, show d + 1 - 1 = d by omega]; ring
  cases s with
  | skip i u =>
    simp only [dn, not_le] at hs
    have hk := key i hs
    simp only [upd, show ¬ m ≤ i by omega, ite_false]
    by_cases hu : B ≤ u
    · simp only [hu, ite_true]
      split_ifs
      · simp only [pot]
        have := Nat.div_eq_sub_div hB hu
        rw [hk]
        omega
      · simp only [pot]
        rw [show u + 1 - (u - B + 1) = B by omega, hc, hk]
        omega
    · simp only [hu, ite_false, pot]
      have : Nat.clog 2 (u + 1 - 0) ≤ c := by
        rw [← hc]; exact Nat.clog_mono_right 2 (by omega)
      rw [hk]; omega
  | bin i L h =>
    simp only [upd]
    split_ifs with hL he
    · simp only [pot]
      have h1 : (L + h) / 2 / B ≤ h / B := Nat.div_le_div_right (by omega)
      have h2 := clogh (h + 1 - L) ((L + h) / 2 + 1 - L) (by omega) (by omega)
      omega
    · simp only [pot]
      have h2 := clogh (h + 1 - L) (h + 1 - ((L + h) / 2 + 1)) (by omega) (by omega)
      omega
    · simp only [pot]; omega
  | f2 i h =>
    simp only [upd, pot]
    rw [show m - (i + 1) = m - i - 1 by omega]
    omega

def Cov {X : Type} (a b : X → Nat) (t : List (Nat × Nat)) (p : X) : Prop :=
  ∃ e ∈ t, max e.1 e.2 ≤ max (a p) (b p)

lemma cov_mono {X : Type} (a b : X → Nat) (t : List (Nat × Nat)) (e : Nat × Nat) (p : X)
    (h : Cov a b t p) : Cov a b (e :: t) p := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

def Inv (m' M' : Nat) (a b : Fin (m' + 1) × Fin (M' + 1) → Nat) : St → List (Nat × Nat) → Prop
  | .skip i u, t => (u ≤ M' → a (pt m' M' i u) ≤ b (pt m' M' i u)) ∧
      ∀ r < i, ∀ j, Cov a b t (pt m' M' r j)
  | .bin i L h, t => (h ≤ M' → a (pt m' M' i h) ≤ b (pt m' M' i h)) ∧
      (∀ j < L, ¬ a (pt m' M' i j) ≤ b (pt m' M' i j)) ∧
      ∀ r < i, ∀ j, Cov a b t (pt m' M' r j)
  | .f2 i h, t => (h ≤ M' → a (pt m' M' i h) ≤ b (pt m' M' i h)) ∧
      (∀ j < h, ¬ a (pt m' M' i j) ≤ b (pt m' M' i j)) ∧
      (∀ r < i, ∀ j, Cov a b t (pt m' M' r j)) ∧
      ∀ j, h ≤ j → Cov a b t (pt m' M' i j)

lemma inv_step (m' M' B : Nat) (a b : Fin (m' + 1) × Fin (M' + 1) → Nat)
    (hord : ∀ x y : Fin (m' + 1) × Fin (M' + 1), x.1 ≤ y.1 → x.2 ≤ y.2 → a y ≤ a x ∧ b x ≤ b y)
    (s : St) (t : List (Nat × Nat)) (h : Inv m' M' a b s t) :
    Inv m' M' a b (upd (m' + 1) B s (a (qry m' M' B s), b (qry m' M' B s)))
      ((a (qry m' M' B s), b (qry m' M' B s)) :: t) := by
  have hpt : ∀ i j i' j', i ≤ i' → j ≤ j' →
      a (pt m' M' i' j') ≤ a (pt m' M' i j) ∧ b (pt m' M' i j) ≤ b (pt m' M' i' j') := by
    intro i j i' j' hi hj
    apply hord
    · simp only [pt, Fin.mk_le_mk]; omega
    · simp only [pt, Fin.mk_le_mk]; omega
  have hup : ∀ i j i' j', i ≤ i' → j ≤ j' → a (pt m' M' i j) ≤ b (pt m' M' i j) →
      a (pt m' M' i' j') ≤ b (pt m' M' i' j') := by
    intro i j i' j' hi hj hP
    have := hpt i j i' j' hi hj
    omega
  cases s with
  | skip i u =>
    obtain ⟨h1, h2⟩ := h
    simp only [qry, upd]
    by_cases hi : m' + 1 ≤ i
    · simp only [hi, ↓reduceIte, Inv]
      exact ⟨h1, fun r hr j => cov_mono _ _ _ _ _ (h2 r hr j)⟩
    by_cases hu : B ≤ u
    · by_cases he : a (pt m' M' i (u - B)) ≤ b (pt m' M' i (u - B))
      · simp only [hi, hu, he, ↓reduceIte, Inv]
        exact ⟨fun _ => trivial, fun r hr j => cov_mono _ _ _ _ _ (h2 r hr j)⟩
      · simp only [hi, hu, he, ↓reduceIte, Inv]
        refine ⟨h1, fun j hj hP => he (hup i j i (u - B) le_rfl (by omega) hP),
          fun r hr j => cov_mono _ _ _ _ _ (h2 r hr j)⟩
    · simp only [hi, hu, ↓reduceIte, Inv]
      exact ⟨h1, fun j hj => absurd hj (Nat.not_lt_zero _),
        fun r hr j => cov_mono _ _ _ _ _ (h2 r hr j)⟩
  | bin i L h =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [qry, upd]
    by_cases hL : L < h
    · by_cases he : a (pt m' M' i ((L + h) / 2)) ≤ b (pt m' M' i ((L + h) / 2))
      · simp only [hL, he, ↓reduceIte, Inv]
        exact ⟨fun _ => trivial, h2, fun r hr j => cov_mono _ _ _ _ _ (h3 r hr j)⟩
      · simp only [hL, he, ↓reduceIte, Inv]
        refine ⟨h1, fun j hj hP => he (hup i j i ((L + h) / 2) le_rfl (by omega) hP),
          fun r hr j => cov_mono _ _ _ _ _ (h3 r hr j)⟩
    · simp only [hL, ↓reduceIte, Inv]
      refine ⟨h1, ?_, fun r hr j => cov_mono _ _ _ _ _ (h3 r hr j), ?_⟩
      · intro j hj
        exact h2 j (by omega)
      intro j hj
      refine ⟨_, List.mem_cons_self, ?_⟩
      by_cases hM : h ≤ M'
      · have hP := h1 hM
        have := hpt i h i j le_rfl hj
        simp only
        omega
      · have : pt m' M' i h = pt m' M' i j := by
          simp only [pt, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega
        rw [this]
  | f2 i h =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [qry, upd, Inv]
    refine ⟨fun hM => hup i h (i + 1) h (by omega) le_rfl (h1 hM), ?_⟩
    intro r hr j
    by_cases hri : r < i
    · exact cov_mono _ _ _ _ _ (h3 r hri j)
    · have hr' : r = i := by omega
      subst hr'
      by_cases hj : h ≤ j
      · exact cov_mono _ _ _ _ _ (h4 j hj)
      · refine ⟨_, List.mem_cons_self, ?_⟩
        have hP := h2 (h - 1) (by omega)
        have := hpt r j r (h - 1) le_rfl (by omega)
        simp only
        omega

theorem part1 (m' M' : Nat) :
    ∃ (ask : List (Nat × Nat) → Fin (m' + 1) × Fin (M' + 1)) (out : List (Nat × Nat) → Nat),
    ∀ a b : Fin (m' + 1) × Fin (M' + 1) → Nat,
    (∀ x y : Fin (m' + 1) × Fin (M' + 1), x.1 ≤ y.1 → x.2 ≤ y.2 → a y ≤ a x ∧ b x ≤ b y) →
    ((∃ p : Fin (m' + 1) × Fin (M' + 1),
      out (runL ask a b ((m' + 1) * (Nat.clog 2 ((M' + 1 + (m' + 1) - 1) / (m' + 1)) + 4)))
        = max (a p) (b p)) ∧
     ∀ p : Fin (m' + 1) × Fin (M' + 1),
      out (runL ask a b ((m' + 1) * (Nat.clog 2 ((M' + 1 + (m' + 1) - 1) / (m' + 1)) + 4)))
        ≤ max (a p) (b p)) := by
  generalize hBdef : (M' + 1 + (m' + 1) - 1) / (m' + 1) = B
  generalize hcdef : Nat.clog 2 B = c
  have hB : 0 < B := by rw [← hBdef]; exact Nat.div_pos (by omega) (by omega)
  have hMB : (M' + 1) / B ≤ m' + 1 := by
    apply Nat.div_le_of_le_mul
    have h1 := Nat.div_add_mod (M' + 1 + (m' + 1) - 1) (m' + 1)
    have h2 := Nat.mod_lt (M' + 1 + (m' + 1) - 1) (show 0 < m' + 1 by omega)
    rw [hBdef] at h1
    rw [Nat.mul_comm]
    omega
  refine ⟨fun t => qry m' M' B (replay (m' + 1) (M' + 1) B t), mn, ?_⟩
  intro a b hord
  set ask : List (Nat × Nat) → Fin (m' + 1) × Fin (M' + 1) :=
    fun t => qry m' M' B (replay (m' + 1) (M' + 1) B t) with hask
  have main : ∀ n, Inv m' M' a b (replay (m' + 1) (M' + 1) B (runL ask a b n)) (runL ask a b n) ∧
      (dn (m' + 1) (replay (m' + 1) (M' + 1) B (runL ask a b n)) ∨
        pot (m' + 1) B c (replay (m' + 1) (M' + 1) B (runL ask a b n)) + n ≤
          pot (m' + 1) B c (.skip 0 (M' + 1))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨fun h => absurd h (by omega), fun r hr => absurd hr (Nat.not_lt_zero _)⟩, ?_⟩
      right; exact le_refl _
    | succ n ih =>
      obtain ⟨hI, hP⟩ := ih
      have hr : replay (m' + 1) (M' + 1) B (runL ask a b (n + 1)) =
          upd (m' + 1) B (replay (m' + 1) (M' + 1) B (runL ask a b n))
            (a (qry m' M' B (replay (m' + 1) (M' + 1) B (runL ask a b n))),
             b (qry m' M' B (replay (m' + 1) (M' + 1) B (runL ask a b n)))) := rfl
      have ht : runL ask a b (n + 1) =
          (a (qry m' M' B (replay (m' + 1) (M' + 1) B (runL ask a b n))),
             b (qry m' M' B (replay (m' + 1) (M' + 1) B (runL ask a b n)))) :: runL ask a b n := rfl
      refine ⟨?_, ?_⟩
      · rw [hr, ht]
        exact inv_step m' M' B a b hord _ _ hI
      · rw [hr]
        by_cases hd : dn (m' + 1) (replay (m' + 1) (M' + 1) B (runL ask a b n))
        · left; rw [dn_upd _ _ _ _ hd]; exact hd
        · right
          have := pot_step (m' + 1) B c hB hcdef _
            (a (qry m' M' B (replay (m' + 1) (M' + 1) B (runL ask a b n))),
             b (qry m' M' B (replay (m' + 1) (M' + 1) B (runL ask a b n)))) hd
          rcases hP with hP | hP
          · exact absurd hP hd
          · omega
  set K := (m' + 1) * (c + 4) with hK
  obtain ⟨hI, hP⟩ := main K
  have hdn : dn (m' + 1) (replay (m' + 1) (M' + 1) B (runL ask a b K)) := by
    rcases hP with hP | hP
    · exact hP
    · by_contra hd
      have h1 := pot_pos (m' + 1) B c _ hd
      have h2 : pot (m' + 1) B c (.skip 0 (M' + 1)) ≤ K := by
        simp only [pot, Nat.sub_zero, hK]
        have : (m' + 1) * (c + 4) = (m' + 1) * (c + 3) + (m' + 1) := by ring
        omega
      omega
  obtain ⟨i, u, hs, hi⟩ := dn_ex _ _ hdn
  rw [hs] at hI
  obtain ⟨_, hcov⟩ := hI
  have hall : ∀ p : Fin (m' + 1) × Fin (M' + 1), Cov a b (runL ask a b K) p := by
    intro p
    have := hcov p.1.val (by omega) p.2.val
    have hp : pt m' M' p.1.val p.2.val = p := by
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      simp only [pt]
      ext <;> simp <;> omega
    rw [hp] at this
    exact this
  refine ⟨?_, ?_⟩
  · have hne : runL ask a b K ≠ [] := by
      intro h
      have := runL_length ask a b K
      rw [h] at this
      simp at this
    obtain ⟨x, hx, hx2⟩ := mn_mem _ hne
    obtain ⟨q, rfl⟩ := runL_mem ask a b K x hx
    exact ⟨q, hx2⟩
  · intro p
    obtain ⟨e, he, hle⟩ := hall p
    exact le_trans (mn_le _ e he) hle

lemma sm {n N : Nat} (f : Fin n ↪o Fin N) :
    ∀ d (x y : Fin n), x.val + d = y.val → (f x).val + d ≤ (f y).val := by
  intro d
  induction d with
  | zero =>
    intro x y h
    have : x = y := Fin.ext (by omega)
    subst this; omega
  | succ d ih =>
    intro x y h
    have hy : y.val - 1 < n := by omega
    have h1 := ih x ⟨y.val - 1, hy⟩ (by show x.val + d = y.val - 1; omega)
    have h2 : f ⟨y.val - 1, hy⟩ < f y := f.strictMono (by rw [Fin.lt_def]; show y.val - 1 < y.val; omega)
    rw [Fin.lt_def] at h2
    omega

def cv {m' M' : Nat} (s : {s : Finset (Fin (m' + 1 + (M' + 1))) // s.card = m' + 1})
    (r : Fin (m' + 1)) : Nat :=
  (s.1.orderEmbOfFin s.2 r).val

def gb {m' M' : Nat} (s : {s : Finset (Fin (m' + 1 + (M' + 1))) // s.card = m' + 1})
    (p : Fin (m' + 1) × Fin (M' + 1)) : Bool :=
  decide (cv s (Fin.rev p.1) ≤ p.2.val + (Fin.rev p.1).val)

lemma cv_lo {m' M' : Nat} (s : {s : Finset (Fin (m' + 1 + (M' + 1))) // s.card = m' + 1})
    (r : Fin (m' + 1)) : r.val ≤ cv s r := by
  have := sm (s.1.orderEmbOfFin s.2) r.val 0 r (by simp)
  simp only [cv]; omega

lemma cv_hi {m' M' : Nat} (s : {s : Finset (Fin (m' + 1 + (M' + 1))) // s.card = m' + 1})
    (r : Fin (m' + 1)) : cv s r ≤ M' + 1 + r.val := by
  have := sm (s.1.orderEmbOfFin s.2) (m' - r.val) r (Fin.last m') (by simp; omega)
  have h2 := (s.1.orderEmbOfFin s.2 (Fin.last m')).isLt
  simp only [cv]; omega

def Mono {m' M' : Nat} (g : Fin (m' + 1) × Fin (M' + 1) → Bool) : Prop :=
  ∀ x y : Fin (m' + 1) × Fin (M' + 1), g x = true → x.1 ≤ y.1 → x.2 ≤ y.2 → g y = true

lemma gb_mono {m' M' : Nat} (s : {s : Finset (Fin (m' + 1 + (M' + 1))) // s.card = m' + 1}) :
    Mono (gb s) := by
  intro x y hx h1 h2
  simp only [gb, decide_eq_true_eq] at hx ⊢
  rw [Fin.le_def] at h1 h2
  have hrx := Fin.val_rev x.1
  have hry := Fin.val_rev y.1
  have := sm (s.1.orderEmbOfFin s.2) ((Fin.rev x.1).val - (Fin.rev y.1).val) (Fin.rev y.1)
    (Fin.rev x.1) (by omega)
  simp only [cv] at hx ⊢
  omega

lemma ginj {m' M' : Nat} (s s' : {s : Finset (Fin (m' + 1 + (M' + 1))) // s.card = m' + 1})
    (h : ∀ p, gb s p = gb s' p) : s = s' := by
  have key : ∀ s s' : {s : Finset (Fin (m' + 1 + (M' + 1))) // s.card = m' + 1},
      (∀ p, gb s p = gb s' p) → ∀ r, ¬ cv s r < cv s' r := by
    intro s s' h r hlt
    have hl := cv_lo s r
    have hh := cv_hi s' r
    have := h (Fin.rev r, ⟨cv s r - r.val, by omega⟩)
    simp only [gb, Fin.rev_rev, decide_eq_decide] at this
    have := this.mp (by omega)
    omega
  have hf : ∀ r, cv s r = cv s' r := fun r =>
    le_antisymm (not_lt.mp (key s' s (fun p => (h p).symm) r)) (not_lt.mp (key s s' h r))
  apply Subtype.ext
  have e1 := Finset.range_orderEmbOfFin s.1 s.2
  have e2 := Finset.range_orderEmbOfFin s'.1 s'.2
  have hfe : (s.1.orderEmbOfFin s.2 : Fin (m' + 1) → Fin (m' + 1 + (M' + 1))) =
      s'.1.orderEmbOfFin s'.2 := funext fun r => Fin.ext (hf r)
  rw [hfe] at e1
  exact Finset.coe_injective (e1.symm.trans e2)

def inA {α : Type} (g : α → Bool) (p : α) : Nat := if g p then 0 else 1
def inB {α : Type} (g : α → Bool) (p : α) : Nat := if g p then 1 else 0

lemma ordI {m' M' : Nat} (g1 g2 : Fin (m' + 1) × Fin (M' + 1) → Bool) (h1 : Mono g1) (h2 : Mono g2) :
    ∀ x y : Fin (m' + 1) × Fin (M' + 1), x.1 ≤ y.1 → x.2 ≤ y.2 →
      inA g1 y ≤ inA g1 x ∧ inB g2 x ≤ inB g2 y := by
  intro x y hx hy
  constructor
  · by_cases h : g1 x = true
    · have := h1 x y h hx hy
      simp [inA, h, this]
    · simp only [Bool.not_eq_true] at h
      simp only [inA, h]
      split <;> simp
  · by_cases h : g2 x = true
    · have := h2 x y h hx hy
      simp [inB, h, this]
    · simp only [Bool.not_eq_true] at h
      simp [inB, h]

lemma inAB_le {α : Type} (g1 g2 : α → Bool) (p : α) : inA g1 p ≤ 1 ∧ inB g2 p ≤ 1 := by
  simp only [inA, inB]
  constructor <;> split <;> simp

lemma e2aux {α : Type} (g g' : α → Bool) (p : α) (h : g p ≠ g' p) :
    max (inA (fun q => g q || g' q) p) (inB (fun q => g q && g' q) p) = 0 := by
  rcases Bool.eq_false_or_eq_true (g p) with hg | hg <;>
    rcases Bool.eq_false_or_eq_true (g' p) with hg' | hg' <;>
    simp [inA, inB, hg, hg'] at h ⊢

lemma map_inj : ∀ l1 l2 : List (Nat × Nat), (∀ e ∈ l1, e = (0, 1) ∨ e = (1, 0)) →
    (∀ e ∈ l2, e = (0, 1) ∨ e = (1, 0)) →
    l1.map (fun e => decide (e.1 = 0)) = l2.map (fun e => decide (e.1 = 0)) → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 _ _ h; cases l2 <;> simp_all
  | cons e l ih =>
    intro l2 h1 h2 h
    cases l2 with
    | nil => simp at h
    | cons e' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hh, ht⟩ := h
      have := ih l' (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) ht
      subst this
      rcases h1 e (by simp) with rfl | rfl <;> rcases h2 e' (by simp) with rfl | rfl <;> simp_all

theorem part2 (m' M' : Nat) : ∀ (k : Nat) (ask : List (Nat × Nat) → Fin (m' + 1) × Fin (M' + 1))
    (out : List (Nat × Nat) → Nat),
    (∀ a b : Fin (m' + 1) × Fin (M' + 1) → Nat,
      (∀ x y : Fin (m' + 1) × Fin (M' + 1), x.1 ≤ y.1 → x.2 ≤ y.2 → a y ≤ a x ∧ b x ≤ b y) →
      (∀ p, a p ≤ 1 ∧ b p ≤ 1) →
      ((∃ p : Fin (m' + 1) × Fin (M' + 1), out (runL ask a b k) = max (a p) (b p)) ∧
        ∀ p : Fin (m' + 1) × Fin (M' + 1), out (runL ask a b k) ≤ max (a p) (b p))) →
    (m' + 1 + (M' + 1)).choose (m' + 1) ≤ 2 ^ k := by
  intro k ask out hc
  have hset : ∀ (g : Fin (m' + 1) × Fin (M' + 1) → Bool),
      ∀ e ∈ runL ask (inA g) (inB g) k, e = (0, 1) ∨ e = (1, 0) := by
    intro g e he
    obtain ⟨q, rfl⟩ := runL_mem ask _ _ k e he
    simp only [inA, inB]
    cases g q <;> simp
  let V : {s : Finset (Fin (m' + 1 + (M' + 1))) // s.card = m' + 1} → List.Vector Bool k :=
    fun s => ⟨(runL ask (inA (gb s)) (inB (gb s)) k).map (fun e => decide (e.1 = 0)),
      by rw [List.length_map, runL_length]⟩
  have hV : Function.Injective V := by
    intro s s' hss
    have hmap := congrArg Subtype.val hss
    have htr := map_inj _ _ (hset (gb s)) (hset (gb s')) hmap
    by_contra hne
    obtain ⟨p0, hp0⟩ : ∃ p, gb s p ≠ gb s' p := by
      by_contra hcon
      push_neg at hcon
      exact hne (ginj s s' hcon)
    have hrun : ∀ n, n ≤ k → runL ask (inA (fun p => gb s p || gb s' p))
        (inB (fun p => gb s p && gb s' p)) n = runL ask (inA (gb s)) (inB (gb s)) n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have hd1 := runL_drop ask (inA (gb s)) (inB (gb s)) (k - (n + 1)) (n + 1)
        have hd2 := runL_drop ask (inA (gb s')) (inB (gb s')) (k - (n + 1)) (n + 1)
        rw [show n + 1 + (k - (n + 1)) = k by omega] at hd1 hd2
        have heq : runL ask (inA (gb s)) (inB (gb s)) (n + 1) =
            runL ask (inA (gb s')) (inB (gb s')) (n + 1) := by
          rw [← hd1, ← hd2, htr]
        rw [runL_succ, runL_succ] at heq
        obtain ⟨hh, ht⟩ := List.cons.inj heq
        rw [← ht] at hh
        have hg : gb s (ask (runL ask (inA (gb s)) (inB (gb s)) n)) =
            gb s' (ask (runL ask (inA (gb s)) (inB (gb s)) n)) := by
          have := congrArg Prod.fst hh
          simp only [inA] at this
          revert this
          cases gb s (ask (runL ask (inA (gb s)) (inB (gb s)) n)) <;>
            cases gb s' (ask (runL ask (inA (gb s)) (inB (gb s)) n)) <;> simp
        rw [runL_succ, runL_succ, ih']
        simp only [inA, inB, hg, Bool.or_self, Bool.and_self]
    have mo1 : Mono (fun p => gb s p || gb s' p) := by
      intro x y hx h1 h2
      simp only [Bool.or_eq_true] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (gb_mono s x y hx h1 h2)
      · exact Or.inr (gb_mono s' x y hx h1 h2)
    have mo2 : Mono (fun p => gb s p && gb s' p) := by
      intro x y hx h1 h2
      simp only [Bool.and_eq_true] at hx ⊢
      exact ⟨gb_mono s x y hx.1 h1 h2, gb_mono s' x y hx.2 h1 h2⟩
    have c1 := hc (inA (gb s)) (inB (gb s)) (ordI _ _ (gb_mono s) (gb_mono s))
      (fun p => inAB_le _ _ p)
    have c2 := hc _ _ (ordI _ _ mo1 mo2) (fun p => inAB_le _ _ p)
    rw [hrun k le_rfl] at c2
    obtain ⟨p, hp⟩ := c1.1
    have h3 := c2.2 p0
    rw [hp] at h3
    have e1 : max (inA (gb s) p) (inB (gb s) p) = 1 := by
      simp only [inA, inB]; cases gb s p <;> simp
    have e2 : max (inA (fun p => gb s p || gb s' p) p0) (inB (fun p => gb s p && gb s' p) p0) = 0 :=
      e2aux (gb s) (gb s') p0 hp0
    omega
  have := Fintype.card_le_of_injective V hV
  simpa using this

end PEqualNP.Outside.L_lib_2718

theorem PEqualNP.Outside.L_lib_2718 : (∀ m M : Nat, 0 < m → m ≤ M →
  let X := Fin m × Fin M
  let ordered := fun (a b : X → Nat) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 →
    a y ≤ a x ∧ b x ≤ b y
  let run := fun (ask : List (Nat × Nat) → X) (a b : X → Nat) (k : Nat) =>
    Nat.rec ([] : List (Nat × Nat))
      (fun _ t => let p := ask t
                  (a p,b p) :: t) k
  let optimum := fun (a b : X → Nat) (v : Nat) =>
    (∃ p : X, v = max (a p) (b p)) ∧ ∀ p : X, v ≤ max (a p) (b p)
  let bound := m*(Nat.clog 2 ((M+m-1)/m)+4)
  (∃ (ask : List (Nat × Nat) → X) (out : List (Nat × Nat) → Nat),
    ∀ a b : X → Nat, ordered a b → optimum a b (out (run ask a b bound))) ∧
  (∀ (k : Nat) (ask : List (Nat × Nat) → X) (out : List (Nat × Nat) → Nat),
    (∀ a b : X → Nat, ordered a b → (∀ p, a p ≤ 1 ∧ b p ≤ 1) →
      optimum a b (out (run ask a b k))) → (m+M).choose m ≤ 2^k)) := by
  intro m M hm hmM X ordered run optimum bound
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  exact ⟨PEqualNP.Outside.L_lib_2718.part1 m' M', PEqualNP.Outside.L_lib_2718.part2 m' M'⟩
