import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61445

abbrev Cell := Fin 5 × Fin 5
abbrev G := Set Cell × Set Cell × Bool
def step (A : Set (Set Cell)) (g : G) : Set (Set Cell) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def Closed (P : Set Cell → Prop) : Prop := ∀ a b, P a → P b → P (a ∩ b) ∧ P (a ∪ b)
def RowSet (t : Set Cell) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}
def ColSet (t : Set Cell) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}
def Free : Set (Set Cell) := {t | RowSet t ∨ ColSet t}


open Classical in
lemma frontier (Φ : Set Cell → ℕ)
    (sub : ∀ x y, Φ (x ∩ y) ≤ Φ x + Φ y ∧ Φ (x ∪ y) ≤ Φ x + Φ y) :
    ∀ (gs : List G) (A : Set (Set Cell)) (W : Finset (Set Cell)),
    (∀ w ∈ W, w ∈ gs.foldl step A) →
    ∃ V : Finset (Set Cell), (∀ v ∈ V, v ∈ A) ∧ V.card ≤ W.card + gs.length ∧
      (∀ P, Closed P → (∀ v ∈ V, P v) → ∀ w ∈ W, P w) ∧
      (V.card = W.card + gs.length → ∑ w ∈ W, Φ w ≤ ∑ v ∈ V, Φ v) := by
  intro gs
  induction gs with
  | nil =>
    intro A W h
    exact ⟨W, h, by simp, fun _ _ hv => hv, fun _ => le_refl _⟩
  | cons g gs ih =>
    intro A W h
    obtain ⟨V, hVA, hcard, hP, hsum⟩ := ih (step A g) W h
    have s3 : Φ (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) ≤ Φ g.1 + Φ g.2.1 := by
      split
      · exact (sub _ _).1
      · exact (sub _ _).2
    set out : Set Cell := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1 with hout
    have old : ∀ v ∈ V, v ≠ out → v ∈ A := by
      intro v hv hne
      rcases hVA v hv with h1 | ⟨_, _, h3⟩
      · exact h1
      · exact absurd h3 hne
    by_cases hc : out ∈ V ∧ out ∉ A
    · have inputs : g.1 ∈ A ∧ g.2.1 ∈ A := by
        rcases hVA out hc.1 with h1 | ⟨h1, h2, _⟩
        · exact absurd h1 hc.2
        · exact ⟨h1, h2⟩
      have h1 := Finset.card_insert_le g.1 (insert g.2.1 (V.erase out))
      have h2 := Finset.card_insert_le g.2.1 (V.erase out)
      have h3 := Finset.card_erase_add_one hc.1
      have h4 := Finset.card_insert_le g.1 (V.erase out)
      refine ⟨insert g.1 (insert g.2.1 (V.erase out)), ?_, ?_, ?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_erase] at hv
        rcases hv with rfl | rfl | ⟨hne, hv⟩
        · exact inputs.1
        · exact inputs.2
        · exact old v hv hne
      · simp only [List.length_cons]
        omega
      · intro P hclosed hv
        refine hP P hclosed ?_
        intro v hvV
        by_cases he : v = out
        · have q1 := hv g.1 (by simp)
          have q2 := hv g.2.1 (by simp)
          rw [he, hout]
          split
          · exact (hclosed _ _ q1 q2).1
          · exact (hclosed _ _ q1 q2).2
        · exact hv v (by simp [he, hvV])
      · intro hEq
        simp only [List.length_cons] at hEq
        have m2 : g.2.1 ∉ V.erase out := by
          intro hm
          rw [Finset.insert_eq_of_mem hm] at hEq
          omega
        have m1 : g.1 ∉ insert g.2.1 (V.erase out) := by
          intro hm
          rw [Finset.insert_eq_of_mem hm] at hEq
          omega
        have s1 : ∑ v ∈ insert g.1 (insert g.2.1 (V.erase out)), Φ v
            = Φ g.1 + (Φ g.2.1 + ∑ v ∈ V.erase out, Φ v) := by
          rw [Finset.sum_insert m1, Finset.sum_insert m2]
        have s2 : Φ out + ∑ v ∈ V.erase out, Φ v = ∑ v ∈ V, Φ v := Finset.add_sum_erase V Φ hc.1
        have s4 := hsum (by omega)
        rw [s1]
        omega
    · refine ⟨V, ?_, ?_, hP, ?_⟩
      · intro v hv
        by_cases he : v = out
        · by_contra hn
          exact hc ⟨he ▸ hv, he ▸ hn⟩
        · exact old v hv he
      · simp only [List.length_cons]
        omega
      · intro hEq
        simp only [List.length_cons] at hEq
        omega

open Classical in
lemma axis (m : Fin 5 → Fin 5 → Cell) (S V : Finset (Set Cell)) (T : Set Cell) (hS : S.card ≤ 3)
    (mine : ∀ s ∈ S, ∀ i j j', m i j ∈ s ↔ m i j' ∈ s)
    (other : ∀ s ∈ V, s ∉ S → ∀ i i' j, m i j ∈ s ↔ m i' j ∈ s)
    (use : ∀ P, Closed P → (∀ v ∈ V, P v) → P T)
    (key : ∀ v : Fin 5 → Bool × Bool × Bool, ∃ k l : Fin 5,
      ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
      ((v k).2.2 = true → (v l).2.2 = true) ∧ ∃ j, m k j ∈ T ∧ m l j ∉ T) : False := by
  set t : ℕ → Set Cell := fun n => S.toList.getD n ∅ with ht
  have tind : ∀ n i j j', m i j ∈ t n ↔ m i j' ∈ t n := by
    intro n i j j'
    by_cases hn : n < S.toList.length
    · have : t n ∈ S := by
        simp only [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
        exact Finset.mem_toList.mp (List.getElem_mem hn)
      exact mine _ this i j j'
    · simp [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)]
  obtain ⟨k, l, h0, h1, h2, j, hin, hout⟩ := key (fun k =>
    (decide (m k 0 ∈ t 0), decide (m k 0 ∈ t 1), decide (m k 0 ∈ t 2)))
  simp only [decide_eq_true_eq] at h0 h1 h2
  have low : ∀ s ∈ S, ∀ j, m k j ∈ s → m l j ∈ s := by
    intro s hs j hj
    obtain ⟨n, hn, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hs)
    have hs' : t n = s := by
      simp only [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some, hget]
    have hn3 : n < 3 := lt_of_lt_of_le hn (by simpa using hS)
    have a : m k 0 ∈ t n := (tind n k j 0).mp (hs' ▸ hj)
    have b : m l 0 ∈ t n := by
      have cases3 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases cases3 with rfl | rfl | rfl
      · exact h0 a
      · exact h1 a
      · exact h2 a
    exact hs' ▸ (tind n l 0 j).mp b
  have good : ∀ j, m k j ∈ T → m l j ∈ T := by
    refine use (fun z => ∀ j, m k j ∈ z → m l j ∈ z) ?_ ?_
    · intro a b ha hb
      exact ⟨fun j h => ⟨ha j h.1, hb j h.2⟩, fun j h => h.imp (ha j) (hb j)⟩
    · intro v hv j hj
      by_cases hs : v ∈ S
      · exact low v hs j hj
      · exact (other v hv hs k l j).mp hj
  exact hout (good j hin)


def ord (r1 c1 r2 c2 : ℕ) : Bool := Nat.blt r1 r2 || (Nat.beq r1 r2 && Nat.ble c1 c2)

lemma ord_iff (r1 c1 r2 c2 : ℕ) : ord r1 c1 r2 c2 = true ↔ (r1 < r2 ∨ (r1 = r2 ∧ c1 ≤ c2)) := by
  unfold ord
  rw [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Nat.eq_of_beq_eq_true h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h1]; exact Nat.beq_refl _, h2⟩

inductive NF : ℕ → ℕ → Set Cell → Prop
  | row (a : Set (Fin 5)) : NF 1 0 {p | p.1 ∈ a}
  | col (a : Set (Fin 5)) : NF 0 1 {p | p.2 ∈ a}
  | gate {r1 c1 r2 c2 : ℕ} {x y : Set Cell} (b : Bool) (hx : NF r1 c1 x) (hy : NF r2 c2 y)
      (ho : ord r1 c1 r2 c2 = true) (hr : 0 < r1 + r2) (hc : 0 < c1 + c2) :
      NF (r1 + r2) (c1 + c2) (if b then x ∩ y else x ∪ y)

lemma NF.pos {r c : ℕ} {X : Set Cell} (h : NF r c X) : 0 < r + c := by
  induction h with
  | row a => norm_num
  | col a => norm_num
  | gate b hx hy ho hr hc ihx ihy => omega

lemma NF.rowOf {r c : ℕ} {X : Set Cell} (h : NF r c X) : c = 0 → RowSet X := by
  induction h with
  | row a => exact fun _ => ⟨a, rfl⟩
  | col a => intro h0; omega
  | gate b hx hy ho hr hc ihx ihy => intro h0; omega

lemma NF.colOf {r c : ℕ} {X : Set Cell} (h : NF r c X) : r = 0 → ColSet X := by
  induction h with
  | row a => intro h0; omega
  | col a => exact fun _ => ⟨a, rfl⟩
  | gate b hx hy ho hr hc ihx ihy => intro h0; omega

lemma NF.comb (b : Bool) {r1 c1 r2 c2 : ℕ} {x y : Set Cell} (hx : NF r1 c1 x) (hy : NF r2 c2 y) :
    ∃ r c, r + c ≤ r1 + c1 + (r2 + c2) ∧ NF r c (if b then x ∩ y else x ∪ y) := by
  have px := hx.pos
  have py := hy.pos
  by_cases hc : c1 + c2 = 0
  · obtain ⟨a, rfl⟩ := hx.rowOf (by omega)
    obtain ⟨a', rfl⟩ := hy.rowOf (by omega)
    refine ⟨1, 0, by omega, ?_⟩
    have e : (if b then {p : Cell | p.1 ∈ a} ∩ {p : Cell | p.1 ∈ a'} else {p : Cell | p.1 ∈ a} ∪ {p : Cell | p.1 ∈ a'})
        = {p : Cell | p.1 ∈ (if b then a ∩ a' else a ∪ a')} := by
      cases b
      · ext p; simp
      · ext p; simp
    rw [e]
    exact NF.row _
  · by_cases hr : r1 + r2 = 0
    · obtain ⟨a, rfl⟩ := hx.colOf (by omega)
      obtain ⟨a', rfl⟩ := hy.colOf (by omega)
      refine ⟨0, 1, by omega, ?_⟩
      have e : (if b then {p : Cell | p.2 ∈ a} ∩ {p : Cell | p.2 ∈ a'} else {p : Cell | p.2 ∈ a} ∪ {p : Cell | p.2 ∈ a'})
          = {p : Cell | p.2 ∈ (if b then a ∩ a' else a ∪ a')} := by
        cases b
        · ext p; simp
        · ext p; simp
      rw [e]
      exact NF.col _
    · by_cases ho : ord r1 c1 r2 c2 = true
      · exact ⟨r1 + r2, c1 + c2, by omega, NF.gate b hx hy ho (by omega) (by omega)⟩
      · have ho' : ord r2 c2 r1 c1 = true := by
          rw [ord_iff] at ho ⊢
          omega
        refine ⟨r2 + r1, c2 + c1, by omega, ?_⟩
        have e : (if b then x ∩ y else x ∪ y) = (if b then y ∩ x else y ∪ x) := by
          cases b
          · simp [Set.union_comm]
          · simp [Set.inter_comm]
        rw [e]
        exact NF.gate b hy hx ho' (by omega) (by omega)


def Q (X : Set Cell) (k : ℕ) : Prop := ∃ r c, r + c ≤ k ∧ NF r c X

open Classical in
noncomputable def cost (X : Set Cell) : ℕ := if h : ∃ k, k ≤ 8 ∧ Q X k then Nat.find h else 9

open Classical in
lemma cost_le {X : Set Cell} {k : ℕ} (hk : k ≤ 8) (h : Q X k) : cost X ≤ k := by
  unfold cost
  rw [dif_pos ⟨k, hk, h⟩]
  exact Nat.find_min' _ ⟨hk, h⟩

open Classical in
lemma cost_le_nine (X : Set Cell) : cost X ≤ 9 := by
  unfold cost
  split_ifs with h
  · exact le_trans (Nat.find_spec h).1 (by norm_num)
  · exact le_refl _

open Classical in
lemma cost_spec {X : Set Cell} (h8 : cost X ≤ 8) : Q X (cost X) := by
  unfold cost at *
  split_ifs at * with h
  · exact (Nat.find_spec h).2
  · omega

lemma cost_sub (b : Bool) (x y : Set Cell) : cost (if b then x ∩ y else x ∪ y) ≤ cost x + cost y := by
  by_cases h : cost x + cost y ≤ 8
  · obtain ⟨r1, c1, h1, n1⟩ := cost_spec (by omega : cost x ≤ 8)
    obtain ⟨r2, c2, h2, n2⟩ := cost_spec (by omega : cost y ≤ 8)
    obtain ⟨r, c, h3, n3⟩ := NF.comb b n1 n2
    exact cost_le h ⟨r, c, by omega, n3⟩
  · have := cost_le_nine (if b then x ∩ y else x ∪ y)
    omega

lemma cost_free {v : Set Cell} (h : v ∈ Free) : cost v ≤ 1 := by
  rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact cost_le (by norm_num) ⟨1, 0, by norm_num, NF.row a⟩
  · exact cost_le (by norm_num) ⟨0, 1, by norm_num, NF.col a⟩


inductive Sh where
  | R : Sh
  | C : Sh
  | nd (b : Bool) (s t : Sh) : Sh

def Sh.nr : Sh → ℕ
  | .R => 1
  | .C => 0
  | .nd _ s t => s.nr + t.nr

def Sh.nc : Sh → ℕ
  | .R => 0
  | .C => 1
  | .nd _ s t => s.nc + t.nc

def ev : Sh → ℕ → ℕ → (ℕ → Bool) → (ℕ → Bool) → Bool
  | .R, ro, _, ρ, _ => ρ ro
  | .C, _, co, _, γ => γ co
  | .nd b s t, ro, co, ρ, γ =>
    bif b then ev s ro co ρ γ && ev t (ro + s.nr) (co + s.nc) ρ γ
    else ev s ro co ρ γ || ev t (ro + s.nr) (co + s.nc) ρ γ

lemma ev_mono (s : Sh) : ∀ (ro co : ℕ) (ρ ρ' γ γ' : ℕ → Bool),
    (∀ k, ro ≤ k → k < ro + s.nr → ρ k = true → ρ' k = true) →
    (∀ k, co ≤ k → k < co + s.nc → γ k = true → γ' k = true) →
    ev s ro co ρ γ = true → ev s ro co ρ' γ' = true := by
  induction s with
  | R =>
    intro ro co ρ ρ' γ γ' h1 _ h
    exact h1 ro (le_refl _) (by simp [Sh.nr]) h
  | C =>
    intro ro co ρ ρ' γ γ' _ h2 h
    exact h2 co (le_refl _) (by simp [Sh.nc]) h
  | nd b s t ihs iht =>
    intro ro co ρ ρ' γ γ' h1 h2 h
    have hs := ihs ro co ρ ρ' γ γ' (fun k ha hb => h1 k ha (by simp only [Sh.nr]; omega))
      (fun k ha hb => h2 k ha (by simp only [Sh.nc]; omega))
    have ht := iht (ro + s.nr) (co + s.nc) ρ ρ' γ γ'
      (fun k ha hb => h1 k (by omega) (by simp only [Sh.nr]; omega))
      (fun k ha hb => h2 k (by omega) (by simp only [Sh.nc]; omega))
    cases b
    · simp only [ev, Bool.cond_false, Bool.or_eq_true] at h ⊢
      exact h.imp hs ht
    · simp only [ev, Bool.cond_true, Bool.and_eq_true] at h ⊢
      exact ⟨hs h.1, ht h.2⟩

lemma ev_congr (s : Sh) (ro co : ℕ) (ρ ρ' γ γ' : ℕ → Bool)
    (h1 : ∀ k, ro ≤ k → k < ro + s.nr → ρ k = ρ' k)
    (h2 : ∀ k, co ≤ k → k < co + s.nc → γ k = γ' k) :
    ev s ro co ρ γ = ev s ro co ρ' γ' := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact ev_mono s ro co ρ ρ' γ γ' (fun k ha hb h => by rw [← h1 k ha hb]; exact h)
      (fun k ha hb h => by rw [← h2 k ha hb]; exact h)
  · exact ev_mono s ro co ρ' ρ γ' γ (fun k ha hb h => by rw [h1 k ha hb]; exact h)
      (fun k ha hb h => by rw [h2 k ha hb]; exact h)

lemma ev_shift (s : Sh) (d e : ℕ) (ρ γ : ℕ → Bool) : ∀ (ro co : ℕ),
    ev s (ro + d) (co + e) ρ γ = ev s ro co (fun k => ρ (k + d)) (fun k => γ (k + e)) := by
  induction s with
  | R => intro ro co; rfl
  | C => intro ro co; rfl
  | nd b s t ihs iht =>
    intro ro co
    simp only [ev]
    rw [ihs ro co, show ro + d + s.nr = ro + s.nr + d by omega,
      show co + e + s.nc = co + s.nc + e by omega, iht (ro + s.nr) (co + s.nc)]

def Sem (s : Sh) (X : Set Cell) : Prop :=
  ∃ ρ γ : Fin 5 → ℕ → Bool, ∀ p : Cell, p ∈ X ↔ ev s 0 0 (ρ p.1) (γ p.2) = true

def gen : ℕ → ℕ → ℕ → List Sh
  | 0, _, _ => []
  | n + 1, r, c =>
    (bif Nat.beq r 1 && Nat.beq c 0 then [Sh.R] else []) ++
    ((bif Nat.beq r 0 && Nat.beq c 1 then [Sh.C] else []) ++
    (bif Nat.blt 0 r && Nat.blt 0 c then
      (List.range (r + 1)).flatMap fun r1 => (List.range (c + 1)).flatMap fun c1 =>
        bif ord r1 c1 (r - r1) (c - c1) then
          (gen n r1 c1).flatMap fun s => (gen n (r - r1) (c - c1)).flatMap fun t =>
            [Sh.nd true s t, Sh.nd false s t]
        else []
    else []))

lemma NF_gen {r c : ℕ} {X : Set Cell} (h : NF r c X) :
    ∀ n, r + c ≤ n → ∃ s ∈ gen n r c, s.nr = r ∧ s.nc = c ∧ Sem s X := by
  induction h with
  | row a =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Sh.R, ?_, rfl, rfl, ?_⟩
    · rw [gen]
      exact List.mem_append_left _ (by simp)
    · classical
      exact ⟨fun i _ => decide (i ∈ a), fun _ _ => false, fun p => by simp [ev]⟩
  | col a =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Sh.C, ?_, rfl, rfl, ?_⟩
    · rw [gen]
      exact List.mem_append_right _ (List.mem_append_left _ (by simp))
    · classical
      exact ⟨fun _ _ => false, fun i _ => decide (i ∈ a), fun p => by simp [ev]⟩
  | @gate r1 c1 r2 c2 x y b hx hy ho hr hc ihx ihy =>
    intro n hn
    have px := hx.pos
    have py := hy.pos
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s, hs, hsr, hsc, ρ1, γ1, h1⟩ := ihx m (by omega)
    obtain ⟨t, ht, htr, htc, ρ2, γ2, h2⟩ := ihy m (by omega)
    refine ⟨Sh.nd b s t, ?_, by simp [Sh.nr, hsr, htr], by simp [Sh.nc, hsc, htc], ?_⟩
    · rw [gen]
      apply List.mem_append_right
      apply List.mem_append_right
      have e1 : (Nat.blt 0 (r1 + r2) && Nat.blt 0 (c1 + c2)) = true := by
        rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
        exact ⟨hr, hc⟩
      rw [e1, Bool.cond_true, List.mem_flatMap]
      refine ⟨r1, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨c1, List.mem_range.mpr (by omega), ?_⟩
      rw [show r1 + r2 - r1 = r2 by omega, show c1 + c2 - c1 = c2 by omega, ho, Bool.cond_true,
        List.mem_flatMap]
      refine ⟨s, hs, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨t, ht, ?_⟩
      cases b <;> simp
    · refine ⟨fun i k => if k < r1 then ρ1 i k else ρ2 i (k - r1),
        fun j k => if k < c1 then γ1 j k else γ2 j (k - c1), fun p => ?_⟩
      have a1 : ev s 0 0 (fun k => if k < r1 then ρ1 p.1 k else ρ2 p.1 (k - r1))
          (fun k => if k < c1 then γ1 p.2 k else γ2 p.2 (k - c1)) = ev s 0 0 (ρ1 p.1) (γ1 p.2) := by
        apply ev_congr
        · intro k _ hk
          rw [hsr] at hk
          simp [show k < r1 by omega]
        · intro k _ hk
          rw [hsc] at hk
          simp [show k < c1 by omega]
      have a2 : ev t (0 + s.nr) (0 + s.nc) (fun k => if k < r1 then ρ1 p.1 k else ρ2 p.1 (k - r1))
          (fun k => if k < c1 then γ1 p.2 k else γ2 p.2 (k - c1)) = ev t 0 0 (ρ2 p.1) (γ2 p.2) := by
        rw [ev_shift]
        apply ev_congr
        · intro k _ _
          simp [hsr]
        · intro k _ _
          simp [hsc]
      have e : ev (Sh.nd b s t) 0 0 (fun k => if k < r1 then ρ1 p.1 k else ρ2 p.1 (k - r1))
          (fun k => if k < c1 then γ1 p.2 k else γ2 p.2 (k - c1))
          = (bif b then ev s 0 0 (ρ1 p.1) (γ1 p.2) && ev t 0 0 (ρ2 p.1) (γ2 p.2)
             else ev s 0 0 (ρ1 p.1) (γ1 p.2) || ev t 0 0 (ρ2 p.1) (γ2 p.2)) := by
        rw [← a1, ← a2]
        rfl
      rw [e]
      cases b
      · simp only [Bool.cond_false, Bool.or_eq_true, Bool.false_eq_true, if_false, Set.mem_union, h1 p, h2 p]
      · simp only [Bool.cond_true, Bool.and_eq_true, if_true, Set.mem_inter_iff, h1 p, h2 p]


lemma noRows (s : Sh) (hs : s.nr ≤ 3) (X : Set Cell) (hX : Sem s X)
    (key : ∀ v : Fin 5 → Bool × Bool × Bool, ∃ k l : Fin 5,
      ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
      ((v k).2.2 = true → (v l).2.2 = true) ∧ ∃ j, ((k, j) : Cell) ∈ X ∧ ((l, j) : Cell) ∉ X) : False := by
  obtain ⟨ρ, γ, h⟩ := hX
  obtain ⟨k, l, h0, h1, h2, j, hin, hout⟩ := key (fun i => (ρ i 0, ρ i 1, ρ i 2))
  apply hout
  refine (h (l, j)).mpr (ev_mono s 0 0 (ρ k) (ρ l) (γ j) (γ j) ?_ (fun _ _ _ hh => hh) ((h (k, j)).mp hin))
  intro q _ hq hq'
  have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq3 with rfl | rfl | rfl
  · exact h0 hq'
  · exact h1 hq'
  · exact h2 hq'

lemma noCols (s : Sh) (hs : s.nc ≤ 3) (X : Set Cell) (hX : Sem s X)
    (key : ∀ v : Fin 5 → Bool × Bool × Bool, ∃ k l : Fin 5,
      ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
      ((v k).2.2 = true → (v l).2.2 = true) ∧ ∃ i, ((i, k) : Cell) ∈ X ∧ ((i, l) : Cell) ∉ X) : False := by
  obtain ⟨ρ, γ, h⟩ := hX
  obtain ⟨k, l, h0, h1, h2, i, hin, hout⟩ := key (fun j => (γ j 0, γ j 1, γ j 2))
  apply hout
  refine (h (i, l)).mpr (ev_mono s 0 0 (ρ i) (ρ i) (γ k) (γ l) (fun _ _ _ hh => hh) ?_ ((h (i, k)).mp hin))
  intro q _ hq hq'
  have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq3 with rfl | rfl | rfl
  · exact h0 hq'
  · exact h1 hq'
  · exact h2 hq'


def rmask (k : ℕ) : ℕ := [77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480].getD k 0
def cmask (k : ℕ) : ℕ := [115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480].getD k 0

def ttab : Sh → ℕ → ℕ → ℕ
  | .R, ro, _ => rmask ro
  | .C, _, co => cmask co
  | .nd b s t, ro, co =>
    bif b then Nat.land (ttab s ro co) (ttab t (ro + s.nr) (co + s.nc))
    else Nat.lor (ttab s ro co) (ttab t (ro + s.nr) (co + s.nc))

def rowMask (tt v : ℕ) : ℕ := Nat.land (Nat.shiftRight tt (16 * v)) 65535
def bitb (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

def forceN (x : ℕ) (k : ℕ → Bool) : Bool :=
  match x with
  | 0 => k 0
  | Nat.succ a => k (Nat.succ a)

def nz (x : ℕ) (k : ℕ → Bool) : Bool :=
  match x with
  | 0 => false
  | Nat.succ a => k (Nat.succ a)

def dupBelow (tt g : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => bif Nat.beq (rowMask tt n) g then true else dupBelow tt g n

def dmask (tt : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bif dupBelow tt (rowMask tt n) n then dmask tt n else Nat.lor (dmask tt n) (Nat.shiftLeft 1 n)

def zm (T i j : ℕ) : ℕ := bif bitb T (5 * i + j) then 0 else 65535

def tryc (z0 z1 z2 z3 z4 c0 c1 c2 c3 c4 g : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  nz (Nat.land c0 (Nat.xor g z0)) fun a0 => nz (Nat.land c1 (Nat.xor g z1)) fun a1 =>
  nz (Nat.land c2 (Nat.xor g z2)) fun a2 => nz (Nat.land c3 (Nat.xor g z3)) fun a3 =>
  nz (Nat.land c4 (Nat.xor g z4)) fun a4 => k a0 a1 a2 a3 a4

def loopv (tt D : ℕ) (body : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    bif bitb D n then (bif forceN (rowMask tt n) body then true else loopv tt D body n)
    else loopv tt D body n

def dfs (T tt D : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, _ => true
  | j :: js, c0, c1, c2, c3, c4 =>
    forceN (zm T 0 j) fun z0 => forceN (zm T 1 j) fun z1 => forceN (zm T 2 j) fun z2 =>
    forceN (zm T 3 j) fun z3 => forceN (zm T 4 j) fun z4 =>
    loopv tt D (fun g => tryc z0 z1 z2 z3 z4 c0 c1 c2 c3 c4 g (dfs T tt D js)) 16

def chk (T : ℕ) (s : Sh) : Bool :=
  forceN (ttab s 0 0) fun tt => forceN (dmask tt 16) fun D =>
    dfs T tt D [0, 1, 2, 3, 4] 65535 65535 65535 65535 65535

def allNo (T : ℕ) : List Sh → Bool
  | [] => true
  | s :: l => bif chk T s then false else allNo T l

lemma forceN_eq (x : ℕ) (k : ℕ → Bool) : forceN x k = k x := by
  cases x <;> rfl

lemma nz_eq (x : ℕ) (k : ℕ → Bool) (h : x ≠ 0) : nz x k = k x := by
  cases x
  · exact absurd rfl h
  · rfl

lemma bitb_eq (m n : ℕ) : bitb m n = m.testBit n := by
  have h1 : Nat.land (Nat.shiftRight m n) 1 = (m >>> n) % 2 := Nat.and_one_is_mod _
  have h2 : m.testBit n = decide ((m >>> n) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  unfold bitb
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one (m >>> n) with h | h <;> rw [h] <;> rfl

lemma ne_zero_of_bit {n k : ℕ} (h : n.testBit k = true) : n ≠ 0 := by
  rintro rfl
  simp at h

lemma bit65535 {u : ℕ} (hu : u < 16) : (65535 : ℕ).testBit u = true := by
  have e : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hu

lemma rowMask_bit (tt v : ℕ) {u : ℕ} (hu : u < 16) : (rowMask tt v).testBit u = tt.testBit (u + 16 * v) := by
  show ((tt >>> (16 * v)) &&& 65535).testBit u = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, bit65535 hu, Bool.and_true, Nat.add_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rmask_bit : ∀ (ro : Fin 4) (a : Fin 256), (rmask ro.val).testBit a.val = a.val.testBit ro.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cmask_bit : ∀ (co : Fin 4) (a : Fin 256), (cmask co.val).testBit a.val = a.val.testBit (4 + co.val) := by
  decide +kernel

lemma ttab_bit (s : Sh) {a : ℕ} (ha : a < 256) : ∀ (ro co : ℕ), ro + s.nr ≤ 4 → co + s.nc ≤ 4 →
    (ttab s ro co).testBit a = ev s ro co (fun k => a.testBit k) (fun k => a.testBit (4 + k)) := by
  induction s with
  | R =>
    intro ro co h1 _
    simp only [Sh.nr] at h1
    exact rmask_bit ⟨ro, by omega⟩ ⟨a, ha⟩
  | C =>
    intro ro co _ h2
    simp only [Sh.nc] at h2
    exact cmask_bit ⟨co, by omega⟩ ⟨a, ha⟩
  | nd b s t ihs iht =>
    intro ro co h1 h2
    simp only [Sh.nr] at h1
    simp only [Sh.nc] at h2
    have es := ihs ro co (by omega) (by omega)
    have et := iht (ro + s.nr) (co + s.nc) (by omega) (by omega)
    cases b
    · show (ttab s ro co ||| ttab t (ro + s.nr) (co + s.nc)).testBit a = _
      rw [Nat.testBit_or, es, et]
      rfl
    · show (ttab s ro co &&& ttab t (ro + s.nr) (co + s.nc)).testBit a = _
      rw [Nat.testBit_and, es, et]
      rfl

def encB (b0 b1 b2 b3 : Bool) : ℕ :=
  (bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) + (bif b3 then 8 else 0)

lemma enc_bits : ∀ (b0 b1 b2 b3 d0 d1 d2 d3 : Bool),
    encB b0 b1 b2 b3 < 16 ∧ encB b0 b1 b2 b3 + 16 * encB d0 d1 d2 d3 < 256 ∧
    (encB b0 b1 b2 b3 + 16 * encB d0 d1 d2 d3).testBit 0 = b0 ∧
    (encB b0 b1 b2 b3 + 16 * encB d0 d1 d2 d3).testBit 1 = b1 ∧
    (encB b0 b1 b2 b3 + 16 * encB d0 d1 d2 d3).testBit 2 = b2 ∧
    (encB b0 b1 b2 b3 + 16 * encB d0 d1 d2 d3).testBit 3 = b3 ∧
    (encB b0 b1 b2 b3 + 16 * encB d0 d1 d2 d3).testBit 4 = d0 ∧
    (encB b0 b1 b2 b3 + 16 * encB d0 d1 d2 d3).testBit 5 = d1 ∧
    (encB b0 b1 b2 b3 + 16 * encB d0 d1 d2 d3).testBit 6 = d2 ∧
    (encB b0 b1 b2 b3 + 16 * encB d0 d1 d2 d3).testBit 7 = d3 := by
  decide

def enc (f : ℕ → Bool) : ℕ := encB (f 0) (f 1) (f 2) (f 3)

lemma enc_lt (f : ℕ → Bool) : enc f < 16 := (enc_bits (f 0) (f 1) (f 2) (f 3) false false false false).1

lemma ttab_enc (s : Sh) (hr : s.nr ≤ 4) (hc : s.nc ≤ 4) (ρ γ : ℕ → Bool) :
    (ttab s 0 0).testBit (enc ρ + 16 * enc γ) = ev s 0 0 ρ γ := by
  obtain ⟨_, h256, e0, e1, e2, e3, e4, e5, e6, e7⟩ := enc_bits (ρ 0) (ρ 1) (ρ 2) (ρ 3) (γ 0) (γ 1) (γ 2) (γ 3)
  show (ttab s 0 0).testBit (encB (ρ 0) (ρ 1) (ρ 2) (ρ 3) + 16 * encB (γ 0) (γ 1) (γ 2) (γ 3)) = _
  rw [ttab_bit s h256 0 0 (by omega) (by omega)]
  apply ev_congr
  · intro k _ hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · intro k _ hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · exact e4
    · exact e5
    · exact e6
    · exact e7

lemma dupBelow_spec (tt g : ℕ) : ∀ n, dupBelow tt g n = true → ∃ w, w < n ∧ rowMask tt w = g := by
  intro n
  induction n with
  | zero => intro h; simp [dupBelow] at h
  | succ n ih =>
    intro h
    rw [dupBelow] at h
    by_cases e : Nat.beq (rowMask tt n) g = true
    · exact ⟨n, by omega, Nat.eq_of_beq_eq_true e⟩
    · rw [Bool.not_eq_true] at e
      rw [e, Bool.cond_false] at h
      obtain ⟨w, hw, hg⟩ := ih h
      exact ⟨w, by omega, hg⟩

lemma dmask_keep (tt : ℕ) (w : ℕ) : ∀ n, (dmask tt n).testBit w = true → (dmask tt (n + 1)).testBit w = true := by
  intro n h
  rw [dmask]
  cases dupBelow tt (rowMask tt n) n
  · show (dmask tt n ||| 1 <<< n).testBit w = true
    rw [Nat.testBit_or, h]
    rfl
  · exact h

lemma dmask_own (tt : ℕ) (v : ℕ) (hv : dupBelow tt (rowMask tt v) v = false) :
    ∀ n, v < n → (dmask tt n).testBit v = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    by_cases e : v = n
    · subst e
      rw [dmask, hv, Bool.cond_false]
      show (dmask tt v ||| 1 <<< v).testBit v = true
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp
    · exact dmask_keep tt v n (ih (by omega))

lemma dmask_spec (tt n : ℕ) : ∀ v, v < n →
    ∃ w, w < n ∧ bitb (dmask tt n) w = true ∧ rowMask tt w = rowMask tt v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases e : dupBelow tt (rowMask tt v) v = true
    · obtain ⟨w', hw', hg⟩ := dupBelow_spec tt _ v e
      obtain ⟨w, hw, hb, hr⟩ := ih w' hw' (by omega)
      exact ⟨w, hw, hb, hr.trans hg⟩
    · rw [Bool.not_eq_true] at e
      exact ⟨v, hv, by rw [bitb_eq]; exact dmask_own tt v e n hv, rfl⟩

lemma loopv_sound (tt D : ℕ) (body : ℕ → Bool) : ∀ n,
    (∃ w, w < n ∧ bitb D w = true ∧ body (rowMask tt w) = true) → loopv tt D body n = true := by
  intro n
  induction n with
  | zero => rintro ⟨w, hw, _⟩; omega
  | succ n ih =>
    rintro ⟨w, hw, hb, hbody⟩
    rw [loopv]
    by_cases e : w = n
    · subst e
      rw [hb, Bool.cond_true, forceN_eq, hbody, Bool.cond_true]
    · rw [ih ⟨w, by omega, hb, hbody⟩]
      cases bitb D n <;> cases forceN (rowMask tt n) body <;> rfl

lemma tryc_eq (z0 z1 z2 z3 z4 c0 c1 c2 c3 c4 g : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (h0 : Nat.land c0 (Nat.xor g z0) ≠ 0) (h1 : Nat.land c1 (Nat.xor g z1) ≠ 0)
    (h2 : Nat.land c2 (Nat.xor g z2) ≠ 0) (h3 : Nat.land c3 (Nat.xor g z3) ≠ 0)
    (h4 : Nat.land c4 (Nat.xor g z4) ≠ 0) :
    tryc z0 z1 z2 z3 z4 c0 c1 c2 c3 c4 g k
      = k (Nat.land c0 (Nat.xor g z0)) (Nat.land c1 (Nat.xor g z1)) (Nat.land c2 (Nat.xor g z2))
          (Nat.land c3 (Nat.xor g z3)) (Nat.land c4 (Nat.xor g z4)) := by
  unfold tryc
  rw [nz_eq _ _ h0, nz_eq _ _ h1, nz_eq _ _ h2, nz_eq _ _ h3, nz_eq _ _ h4]

lemma selbit (T i j c g u : ℕ) (hu : u < 16) (hc : c.testBit u = true)
    (hg : g.testBit u = T.testBit (5 * i + j)) :
    (Nat.land c (Nat.xor g (zm T i j))).testBit u = true := by
  show (c &&& (g ^^^ zm T i j)).testBit u = true
  rw [Nat.testBit_and, Nat.testBit_xor, hc, hg]
  unfold zm
  rw [bitb_eq]
  cases T.testBit (5 * i + j)
  · simp [bit65535 hu]
  · simp

lemma dfs_sound (T tt D : ℕ) (u V : ℕ → ℕ) (hu : ∀ i, u i < 16) (hV : ∀ j, V j < 16)
    (hT : ∀ i j, i < 5 → j < 5 → tt.testBit (u i + 16 * V j) = T.testBit (5 * i + j))
    (hD : ∀ v, v < 16 → ∃ w, w < 16 ∧ bitb D w = true ∧ rowMask tt w = rowMask tt v) :
    ∀ (js : List ℕ), (∀ j ∈ js, j < 5) → ∀ c0 c1 c2 c3 c4 : ℕ,
      c0.testBit (u 0) = true → c1.testBit (u 1) = true → c2.testBit (u 2) = true →
      c3.testBit (u 3) = true → c4.testBit (u 4) = true → dfs T tt D js c0 c1 c2 c3 c4 = true := by
  intro js
  induction js with
  | nil => intro _ c0 c1 c2 c3 c4 _ _ _ _ _; rfl
  | cons j js ih =>
    intro hj c0 c1 c2 c3 c4 h0 h1 h2 h3 h4
    have hj5 : j < 5 := hj j (List.mem_cons_self ..)
    obtain ⟨w, hw, hDw, hrow⟩ := hD (V j) (hV j)
    have b : ∀ i, i < 5 → (rowMask tt (V j)).testBit (u i) = T.testBit (5 * i + j) := by
      intro i hi
      rw [rowMask_bit tt (V j) (hu i)]
      exact hT i j hi hj5
    have q0 := selbit T 0 j c0 _ (u 0) (hu 0) h0 (b 0 (by norm_num))
    have q1 := selbit T 1 j c1 _ (u 1) (hu 1) h1 (b 1 (by norm_num))
    have q2 := selbit T 2 j c2 _ (u 2) (hu 2) h2 (b 2 (by norm_num))
    have q3 := selbit T 3 j c3 _ (u 3) (hu 3) h3 (b 3 (by norm_num))
    have q4 := selbit T 4 j c4 _ (u 4) (hu 4) h4 (b 4 (by norm_num))
    rw [dfs]
    simp only [forceN_eq]
    apply loopv_sound
    refine ⟨w, hw, hDw, ?_⟩
    rw [hrow, tryc_eq _ _ _ _ _ _ _ _ _ _ _ _ (ne_zero_of_bit q0) (ne_zero_of_bit q1) (ne_zero_of_bit q2)
      (ne_zero_of_bit q3) (ne_zero_of_bit q4)]
    exact ih (fun j' hj' => hj j' (List.mem_cons_of_mem _ hj')) _ _ _ _ _ q0 q1 q2 q3 q4

lemma chk_sound (T : ℕ) (s : Sh) (hr : s.nr ≤ 4) (hc : s.nc ≤ 4)
    (hX : Sem s {p : Cell | Nat.testBit T (5 * p.1.val + p.2.val) = true}) : chk T s = true := by
  obtain ⟨ρ, γ, h⟩ := hX
  let u : ℕ → ℕ := fun i => if hi : i < 5 then enc (ρ ⟨i, hi⟩) else 0
  let V : ℕ → ℕ := fun j => if hj : j < 5 then enc (γ ⟨j, hj⟩) else 0
  have hu : ∀ i, u i < 16 := by
    intro i
    by_cases hi : i < 5
    · simp only [u, hi, dif_pos]; exact enc_lt _
    · simp only [u, hi, dif_neg, not_false_eq_true]; norm_num
  have hV : ∀ j, V j < 16 := by
    intro j
    by_cases hj : j < 5
    · simp only [V, hj, dif_pos]; exact enc_lt _
    · simp only [V, hj, dif_neg, not_false_eq_true]; norm_num
  have hT : ∀ i j, i < 5 → j < 5 → (ttab s 0 0).testBit (u i + 16 * V j) = T.testBit (5 * i + j) := by
    intro i j hi hj
    simp only [u, V, hi, hj, dif_pos]
    rw [ttab_enc s hr hc]
    have := h (⟨i, hi⟩, ⟨j, hj⟩)
    simp only [Set.mem_setOf_eq] at this
    exact (Bool.eq_iff_iff.mpr this).symm
  unfold chk
  simp only [forceN_eq]
  refine dfs_sound T (ttab s 0 0) _ u V hu hV hT (fun v hv => dmask_spec _ 16 v hv) _ ?_ _ _ _ _ _
    (bit65535 (hu 0)) (bit65535 (hu 1)) (bit65535 (hu 2)) (bit65535 (hu 3)) (bit65535 (hu 4))
  intro j hj
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
  omega

lemma allNo_spec (T : ℕ) : ∀ l : List Sh, allNo T l = true → ∀ s ∈ l, chk T s = false := by
  intro l
  induction l with
  | nil => intro _ s hs; simp at hs
  | cons a l ih =>
    intro h s hs
    rw [allNo] at h
    cases e : chk T a
    · rw [e, Bool.cond_false] at h
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact e
      · exact ih h s hs'
    · rw [e, Bool.cond_true] at h
      exact absurd h (by simp)

lemma noFormula (T : ℕ) (hno : allNo T (gen 8 4 4) = true)
    (keyR : ∀ v : Fin 5 → Bool × Bool × Bool, ∃ k l : Fin 5,
      ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
      ((v k).2.2 = true → (v l).2.2 = true) ∧
      ∃ j : Fin 5, Nat.testBit T (5 * k.val + j.val) = true ∧ ¬ Nat.testBit T (5 * l.val + j.val) = true)
    (keyC : ∀ v : Fin 5 → Bool × Bool × Bool, ∃ k l : Fin 5,
      ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
      ((v k).2.2 = true → (v l).2.2 = true) ∧
      ∃ i : Fin 5, Nat.testBit T (5 * i.val + k.val) = true ∧ ¬ Nat.testBit T (5 * i.val + l.val) = true)
    {r c : ℕ} (h : NF r c {p : Cell | Nat.testBit T (5 * p.1.val + p.2.val) = true}) (h8 : r + c ≤ 8) :
    False := by
  obtain ⟨s, hs, hsr, hsc, hsem⟩ := NF_gen h 8 h8
  by_cases h3 : r ≤ 3
  · exact noRows s (by omega) _ hsem keyR
  · by_cases h3' : c ≤ 3
    · exact noCols s (by omega) _ hsem keyC
    · have er : r = 4 := by omega
      have ec : c = 4 := by omega
      subst er
      subst ec
      have := chk_sound T s (by omega) (by omega) hsem
      rw [allNo_spec T _ hno s hs] at this
      exact absurd this (by simp)

open Classical in
lemma impossible (gs : List G) (hlen : gs.length ≤ 7) (T : Set Cell) (hT : T ∈ gs.foldl step Free)
    (keyR : ∀ v : Fin 5 → Bool × Bool × Bool, ∃ k l : Fin 5,
      ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
      ((v k).2.2 = true → (v l).2.2 = true) ∧ ∃ j, ((k, j) : Cell) ∈ T ∧ ((l, j) : Cell) ∉ T)
    (keyC : ∀ v : Fin 5 → Bool × Bool × Bool, ∃ k l : Fin 5,
      ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
      ((v k).2.2 = true → (v l).2.2 = true) ∧ ∃ i, ((i, k) : Cell) ∈ T ∧ ((i, l) : Cell) ∉ T)
    (hcost : ¬ cost T ≤ 8) : False := by
  obtain ⟨V, hVF, hcard, hP, hsum⟩ := frontier cost
    (fun x y => ⟨by simpa using cost_sub true x y, by simpa using cost_sub false x y⟩) gs Free {T}
    (by simpa using hT)
  have use : ∀ P, Closed P → (∀ v ∈ V, P v) → P T := fun P h1 h2 => hP P h1 h2 T (by simp)
  simp only [Finset.card_singleton] at hcard
  have hsplit := Finset.card_filter_add_card_filter_not (s := V) RowSet
  have colOf : ∀ s ∈ V, ¬ RowSet s → ColSet s := fun s hs hn => (hVF s hs).resolve_left hn
  have rowInd : ∀ s, RowSet s → ∀ (i : Fin 5) (j j' : Fin 5), ((i, j) : Cell) ∈ s ↔ ((i, j') : Cell) ∈ s := by
    rintro s ⟨a, rfl⟩ i j j'
    exact Iff.rfl
  have colInd : ∀ s, ColSet s → ∀ (j : Fin 5) (i i' : Fin 5), ((i, j) : Cell) ∈ s ↔ ((i', j) : Cell) ∈ s := by
    rintro s ⟨a, rfl⟩ j i i'
    exact Iff.rfl
  by_cases h : (V.filter RowSet).card ≤ 3
  · refine axis (fun i j => (i, j)) (V.filter RowSet) V T h ?_ ?_ use keyR
    · intro s hs i j j'
      exact rowInd s (Finset.mem_filter.mp hs).2 i j j'
    · intro s hs hns i i' j
      have : ¬ RowSet s := fun hr => hns (Finset.mem_filter.mpr ⟨hs, hr⟩)
      exact colInd s (colOf s hs this) j i i'
  · by_cases h' : (V.filter (fun s => ¬ RowSet s)).card ≤ 3
    · refine axis (fun j i => (i, j)) (V.filter (fun s => ¬ RowSet s)) V T h' ?_ ?_ use keyC
      · intro s hs j i i'
        obtain ⟨q1, q2⟩ := Finset.mem_filter.mp hs
        exact colInd s (colOf s q1 q2) j i i'
      · intro s hs hns j j' i
        have : RowSet s := by
          by_contra hn
          exact hns (Finset.mem_filter.mpr ⟨hs, hn⟩)
        exact rowInd s this i j j'
    · apply hcost
      have s := hsum (by simp only [Finset.card_singleton]; omega)
      simp only [Finset.sum_singleton] at s
      have le1 : ∑ v ∈ V, cost v ≤ ∑ v ∈ V, 1 := Finset.sum_le_sum (fun v hv => cost_free (hVF v hv))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at le1
      omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowKey : ∀ v : Fin 5 → Bool × Bool × Bool, ∃ k l : Fin 5,
    ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
    ((v k).2.2 = true → (v l).2.2 = true) ∧
    ∃ j : Fin 5, Nat.testBit 30845121 (5 * k.val + j.val) = true ∧ ¬ Nat.testBit 30845121 (5 * l.val + j.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma colKey : ∀ v : Fin 5 → Bool × Bool × Bool, ∃ k l : Fin 5,
    ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
    ((v k).2.2 = true → (v l).2.2 = true) ∧
    ∃ i : Fin 5, Nat.testBit 30845121 (5 * i.val + k.val) = true ∧ ¬ Nat.testBit 30845121 (5 * i.val + l.val) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma searched : allNo 30845121 (gen 8 4 4) = true := by
  decide +kernel

lemma costly : ¬ cost {p : Cell | Nat.testBit 30845121 (5 * p.1.val + p.2.val) = true} ≤ 8 := by
  intro h
  obtain ⟨r, c, hrc, hnf⟩ := cost_spec h
  exact noFormula 30845121 searched rowKey colKey hnf (by omega)

end PEqualNP.Outside.L_meta_61445

open PEqualNP.Outside.L_meta_61445 in
theorem PEqualNP.Outside.L_meta_61445 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30845121 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, hmem⟩
  exact impossible gs hlen _ hmem rowKey colKey costly
