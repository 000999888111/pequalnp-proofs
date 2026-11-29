import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1506_aux

def eqv (n d : ℕ) : Fin n ⊕ (Fin d × Fin 5) ≃ Fin (n + d * 5) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

theorem eqv_inl (n d : ℕ) (i : Fin n) : (eqv n d (Sum.inl i)).val = i.val := by
  simp [eqv]

def R (r r' : Fin 5) : Prop :=
  (r = 0 ∧ r' = 1) ∨ (r = 1 ∧ r' = 0) ∨ (r = 0 ∧ r' = 3) ∨ (r = 3 ∧ r' = 0) ∨
  (r = 1 ∧ r' = 2) ∨ (r = 2 ∧ r' = 1) ∨ (r = 3 ∧ r' = 4) ∨ (r = 4 ∧ r' = 3)

def Cr {n d : ℕ} (S : Finset (Fin n)) (onBits offBits : Fin n → Finset (Fin d))
    (i : Fin n) (j : Fin d) (r : Fin 5) : Prop :=
  (j ∈ onBits i ∧ ((i ∈ S ∧ r = 3) ∨ (i ∉ S ∧ r = 1))) ∨
  (j ∈ offBits i ∧ ((i ∈ S ∧ r = 2) ∨ (i ∉ S ∧ r = 4)))

def Adj {n d : ℕ} (H : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (onBits offBits : Fin n → Finset (Fin d)) :
    Fin n ⊕ (Fin d × Fin 5) → Fin n ⊕ (Fin d × Fin 5) → Prop
  | Sum.inl i, Sum.inl k => (i, k) ∈ H ∨ (k, i) ∈ H
  | Sum.inl i, Sum.inr (j, r) => Cr S onBits offBits i j r
  | Sum.inr (j, r), Sum.inl i => Cr S onBits offBits i j r
  | Sum.inr (j, r), Sum.inr (j', r') => j = j' ∧ R r r'

def Col {n d : ℕ} (S : Finset (Fin n)) : Fin n ⊕ (Fin d × Fin 5) → Prop
  | Sum.inl i => i ∈ S
  | Sum.inr (_, r) => r = 1 ∨ r = 4

def W (M : ℕ) : Fin 5 → ℕ := ![2 * M, 2 * M, M, 2 * M, M]

def Pr {n d : ℕ} (w : Fin n → ℕ) (M : ℕ) : Fin n ⊕ (Fin d × Fin 5) → ℕ
  | Sum.inl i => w i
  | Sum.inr (_, r) => W M r

def Qv {n d : ℕ} (Z : Finset (Fin d)) (J : Finset (Fin n)) :
    Fin n ⊕ (Fin d × Fin 5) → Prop
  | Sum.inl i => i ∈ J
  | Sum.inr (j, r) => (j ∈ Z ∧ (r = 0 ∨ r = 2 ∨ r = 4)) ∨ (j ∉ Z ∧ (r = 1 ∨ r = 3))

theorem fin5 (r : Fin 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  fin_cases r <;> simp

theorem W_pos (M : ℕ) (hM : 0 < M) (r : Fin 5) : 0 < W M r := by
  rcases fin5 r with rfl | rfl | rfl | rfl | rfl <;> simp [W] <;> omega

theorem adj_symm {n d : ℕ} (H : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (onBits offBits : Fin n → Finset (Fin d)) (u v : Fin n ⊕ (Fin d × Fin 5))
    (h : Adj H S onBits offBits u v) : Adj H S onBits offBits v u := by
  rcases u with i | ⟨j, r⟩ <;> rcases v with k | ⟨j', r'⟩ <;> simp only [Adj] at h ⊢
  · tauto
  · exact h
  · exact h
  · obtain ⟨rfl, h⟩ := h
    refine ⟨rfl, ?_⟩
    unfold R at h ⊢
    tauto

theorem adj_irr {n d : ℕ} (H : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (onBits offBits : Fin n → Finset (Fin d)) (hH : ∀ e ∈ H, e.1 < e.2)
    (u : Fin n ⊕ (Fin d × Fin 5)) : ¬ Adj H S onBits offBits u u := by
  rcases u with i | ⟨j, r⟩ <;> simp only [Adj]
  · rintro (h | h) <;> exact lt_irrefl _ (hH _ h)
  · rintro ⟨-, h⟩
    rcases fin5 r with rfl | rfl | rfl | rfl | rfl <;> simp [R] at h

theorem col_ok {n d : ℕ} (H : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (onBits offBits : Fin n → Finset (Fin d)) (hS : ∀ e ∈ H, (e.1 ∈ S ↔ e.2 ∉ S))
    (u v : Fin n ⊕ (Fin d × Fin 5)) (h : Adj H S onBits offBits u v)
    (hu : ∀ j, u ≠ Sum.inr (j, 0)) (hv : ∀ j, v ≠ Sum.inr (j, 0)) :
    (Col S u ↔ ¬ Col S v) := by
  rcases u with i | ⟨j, r⟩ <;> rcases v with k | ⟨j', r'⟩ <;> simp only [Adj, Col] at h ⊢
  · rcases h with h | h
    · exact hS _ h
    · have := hS _ h
      simp only at this
      tauto
  · unfold Cr at h
    rcases h with ⟨-, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ | ⟨-, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ <;> simp [hs]
  · unfold Cr at h
    rcases h with ⟨-, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ | ⟨-, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ <;> simp [hs]
  · obtain ⟨rfl, h⟩ := h
    have hr : r ≠ 0 := fun h0 => hu j (by rw [h0])
    have hr' : r' ≠ 0 := fun h0 => hv j (by rw [h0])
    revert h hr hr'
    rcases fin5 r with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5 r' with rfl | rfl | rfl | rfl | rfl <;> simp [R]

theorem q_ok {n d : ℕ} (H : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (onBits offBits : Fin n → Finset (Fin d)) (Z : Finset (Fin d)) (J : Finset (Fin n))
    (hJ : ∀ e ∈ H, e.1 ∉ J ∨ e.2 ∉ J)
    (hJb : ∀ v ∈ J, onBits v ⊆ Z ∧ Disjoint (offBits v) Z)
    (u v : Fin n ⊕ (Fin d × Fin 5)) (h : Adj H S onBits offBits u v) :
    ¬ (Qv Z J u ∧ Qv Z J v) := by
  rintro ⟨hu, hv⟩
  rcases u with i | ⟨j, r⟩ <;> rcases v with k | ⟨j', r'⟩ <;> simp only [Adj, Qv] at h hu hv
  · rcases h with h | h
    · rcases hJ _ h with h' | h' <;> contradiction
    · rcases hJ _ h with h' | h' <;> contradiction
  · obtain ⟨hon, hoff⟩ := hJb i hu
    unfold Cr at h
    rcases h with ⟨hj, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨hj, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · have := hon hj; simp [this] at hv
    · have := hon hj; simp [this] at hv
    · have := Finset.disjoint_left.1 hoff hj; simp [this] at hv
    · have := Finset.disjoint_left.1 hoff hj; simp [this] at hv
  · obtain ⟨hon, hoff⟩ := hJb k hv
    unfold Cr at h
    rcases h with ⟨hj, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨hj, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · have := hon hj; simp [this] at hu
    · have := hon hj; simp [this] at hu
    · have := Finset.disjoint_left.1 hoff hj; simp [this] at hu
    · have := Finset.disjoint_left.1 hoff hj; simp [this] at hu
  · obtain ⟨rfl, h⟩ := h
    clear hJ hJb
    revert h hu hv
    by_cases hz : j ∈ Z <;>
    rcases fin5 r with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5 r' with rfl | rfl | rfl | rfl | rfl <;> simp [R, hz]

theorem loc (M : ℕ) (x0 x1 x2 x3 x4 : Prop) [Decidable x0] [Decidable x1]
    [Decidable x2] [Decidable x3] [Decidable x4]
    (h01 : ¬(x0 ∧ x1)) (h03 : ¬(x0 ∧ x3)) (h12 : ¬(x1 ∧ x2)) (h34 : ¬(x3 ∧ x4)) :
    ((if x0 then 2 * M else 0) + (if x1 then 2 * M else 0) + (if x2 then M else 0) +
      (if x3 then 2 * M else 0) + (if x4 then M else 0)) ≤ 4 * M ∧
    (((x0 ∧ x2 ∧ x4 ∧ ¬x1 ∧ ¬x3) ∨ (¬x0 ∧ x1 ∧ x3 ∧ ¬x2 ∧ ¬x4)) ∨
    ((if x0 then 2 * M else 0) + (if x1 then 2 * M else 0) + (if x2 then M else 0) +
      (if x3 then 2 * M else 0) + (if x4 then M else 0)) + M ≤ 4 * M) := by
  by_cases h0 : x0 <;> by_cases h1 : x1 <;> by_cases h2 : x2 <;> by_cases h3 : x3 <;>
    by_cases h4 : x4 <;> simp_all <;> omega

theorem loc_eq (M : ℕ) (x0 x1 x2 x3 x4 : Prop) [Decidable x0] [Decidable x1]
    [Decidable x2] [Decidable x3] [Decidable x4]
    (h : (x0 ∧ x2 ∧ x4 ∧ ¬x1 ∧ ¬x3) ∨ (¬x0 ∧ x1 ∧ x3 ∧ ¬x2 ∧ ¬x4)) :
    ((if x0 then 2 * M else 0) + (if x1 then 2 * M else 0) + (if x2 then M else 0) +
      (if x3 then 2 * M else 0) + (if x4 then M else 0)) = 4 * M := by
  rcases h with ⟨h0, h2, h4, h1, h3⟩ | ⟨h0, h1, h3, h2, h4⟩ <;> simp [*] <;> omega

theorem sum_split {n d : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (e : Fin n ⊕ (Fin d × Fin 5) ≃ X) (Q : Finset X) (f : X → ℕ) :
    Q.sum f = ∑ i : Fin n, (if e (Sum.inl i) ∈ Q then f (e (Sum.inl i)) else 0) +
      ∑ j : Fin d, ∑ r : Fin 5, (if e (Sum.inr (j, r)) ∈ Q then f (e (Sum.inr (j, r))) else 0) := by
  have h1 : Q.sum f = ∑ x, (if x ∈ Q then f x else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem mem_img {α β : Type} [Fintype α] (inst : DecidableEq β) (f : α → β) (x : β) :
    x ∈ @Finset.image α β inst f Finset.univ ↔ ∃ a, f a = x := by
  simp

end PEqualNP.Outside.L_lib_1506_aux


theorem PEqualNP.Outside.L_lib_1506 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
let view := fun {k N : Nat} (p : Fin k → Fin N) (C : Finset (Fin N)) =>
  Finset.univ.filter (fun i => p i ∈ C)
let ind := fun {N : Nat} (G : Finset (Fin N × Fin N)) (J : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ J ∨ e.2 ∉ J
∀ (n d : Nat) (H : Finset (Fin n × Fin n)) (w : Fin n → Nat) (S : Finset (Fin n))
  (onBits offBits : Fin n → Finset (Fin d)), bip H ∅ S → (∀ e ∈ H, e.1<e.2) →
let M := Finset.univ.sum w+1
let K := 4*d*M
let fit := fun (Z : Finset (Fin d)) (J : Finset (Fin n)) =>
  ind H J ∧ ∀ v ∈ J, onBits v ⊆ Z ∧ Disjoint (offBits v) Z
∃ (N : Nat) (G : Finset (Fin N × Fin N)) (price : Fin N → Nat)
  (p : Fin n → Fin N) (s : Fin d → Fin N) (T : Finset (Fin N)),
  N ≤ n+5*d ∧ (∀ e ∈ G, e.1<e.2) ∧ Function.Injective p ∧ Function.Injective s ∧
  Disjoint (Finset.univ.image p) (Finset.univ.image s) ∧ bip G (Finset.univ.image s) T ∧
  (∀ i, price (p i)=w i) ∧ (∀ v, v ∉ Finset.univ.image p → 0<price v) ∧
  (∀ i j, i<j → ((i,j) ∈ H ↔ (p i,p j) ∈ G ∨ (p j,p i) ∈ G)) ∧
  (∀ Q, ind G Q → K ≤ Q.sum price →
    fit (view s Q) (view p Q) ∧ Q.sum price=K+(view p Q).sum w) ∧
  ∀ Z J, fit Z J → ∃! Q, ind G Q ∧ view s Q=Z ∧ view p Q=J ∧ K ≤ Q.sum price := by
  classical
  intro bip view ind n d H w S onBits offBits hS hH M K fit
  obtain ⟨E, hE⟩ : ∃ E : Fin n ⊕ (Fin d × Fin 5) ≃ Fin (n + d * 5),
      E = L_lib_1506_aux.eqv n d := ⟨_, rfl⟩
  have hEl : ∀ i : Fin n, (E (Sum.inl i)).val = i.val := by
    intro i; subst hE; exact L_lib_1506_aux.eqv_inl n d i
  have hS' : ∀ e ∈ H, (e.1 ∈ S ↔ e.2 ∉ S) := fun e he => hS e he (by simp) (by simp)
  have hMdef : M = Finset.univ.sum w + 1 := rfl
  have hMpos : 0 < M := by omega
  have hwM : Finset.univ.sum w < M := by omega
  have hK : K = d * (4 * M) := by
    show 4 * d * M = d * (4 * M)
    ring
  obtain ⟨G, memG⟩ : ∃ G : Finset (Fin (n + d * 5) × Fin (n + d * 5)), ∀ x y,
      (x, y) ∈ G ↔ x < y ∧ L_lib_1506_aux.Adj H S onBits offBits (E.symm x) (E.symm y) :=
    ⟨Finset.univ.filter (fun e => e.1 < e.2 ∧
      L_lib_1506_aux.Adj H S onBits offBits (E.symm e.1) (E.symm e.2)), by intro x y; simp⟩
  obtain ⟨T, memT⟩ : ∃ T : Finset (Fin (n + d * 5)), ∀ x,
      x ∈ T ↔ L_lib_1506_aux.Col S (E.symm x) :=
    ⟨Finset.univ.filter (fun x => L_lib_1506_aux.Col S (E.symm x)), by intro x; simp⟩
  obtain ⟨price, hprice⟩ : ∃ price : Fin (n + d * 5) → ℕ, ∀ x,
      price x = L_lib_1506_aux.Pr w M (E.symm x) := ⟨_, fun _ => rfl⟩
  have indQ : ∀ Q : Finset (Fin (n + d * 5)), ind G Q → ∀ u v,
      L_lib_1506_aux.Adj H S onBits offBits u v → ¬(E u ∈ Q ∧ E v ∈ Q) := by
    intro Q hQ u v huv ⟨hu, hv⟩
    have hQ' : ∀ e ∈ G, e.1 ∉ Q ∨ e.2 ∉ Q := hQ
    have hne : E u ≠ E v := fun h =>
      L_lib_1506_aux.adj_irr H S onBits offBits hH v (E.injective h ▸ huv)
    rcases lt_or_gt_of_ne hne with h | h
    · rcases hQ' (E u, E v) ((memG _ _).2 ⟨h, by simpa using huv⟩) with h1 | h1 <;>
        contradiction
    · rcases hQ' (E v, E u) ((memG _ _).2 ⟨h, by
        simpa using L_lib_1506_aux.adj_symm H S onBits offBits _ _ huv⟩) with h1 | h1 <;>
        contradiction
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin (n + d * 5)) → ℕ, ∀ Q,
      A Q = ∑ i : Fin n, (if E (Sum.inl i) ∈ Q then w i else 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Finset (Fin (n + d * 5)) → Fin d → ℕ, ∀ Q j,
      L Q j = (if E (Sum.inr (j, 0)) ∈ Q then 2 * M else 0) +
        (if E (Sum.inr (j, 1)) ∈ Q then 2 * M else 0) +
        (if E (Sum.inr (j, 2)) ∈ Q then M else 0) +
        (if E (Sum.inr (j, 3)) ∈ Q then 2 * M else 0) +
        (if E (Sum.inr (j, 4)) ∈ Q then M else 0) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin (n + d * 5)) → Fin d → Prop, ∀ Q j,
      C Q j ↔ ((E (Sum.inr (j, 0)) ∈ Q ∧ E (Sum.inr (j, 2)) ∈ Q ∧ E (Sum.inr (j, 4)) ∈ Q ∧
        E (Sum.inr (j, 1)) ∉ Q ∧ E (Sum.inr (j, 3)) ∉ Q) ∨
        (E (Sum.inr (j, 0)) ∉ Q ∧ E (Sum.inr (j, 1)) ∈ Q ∧ E (Sum.inr (j, 3)) ∈ Q ∧
        E (Sum.inr (j, 2)) ∉ Q ∧ E (Sum.inr (j, 4)) ∉ Q)) := ⟨_, fun _ _ => Iff.rfl⟩
  have decomp : ∀ Q : Finset (Fin (n + d * 5)), Q.sum price = A Q + ∑ j, L Q j := by
    intro Q
    rw [L_lib_1506_aux.sum_split E Q price]
    simp [hprice, hA, hL, L_lib_1506_aux.Pr, L_lib_1506_aux.W, Fin.sum_univ_five]
  have key : ∀ Q : Finset (Fin (n + d * 5)), ind G Q → K ≤ Q.sum price →
      (∀ j, C Q j) ∧ Q.sum price = K + A Q := by
    intro Q hQ hKQ
    rw [decomp] at hKQ ⊢
    have adjR : ∀ (j : Fin d) (r r' : Fin 5), L_lib_1506_aux.R r r' →
        ¬(E (Sum.inr (j, r)) ∈ Q ∧ E (Sum.inr (j, r')) ∈ Q) :=
      fun j r r' h => indQ Q hQ _ _ ⟨rfl, h⟩
    have hloc : ∀ j, L Q j ≤ 4 * M ∧ (C Q j ∨ L Q j + M ≤ 4 * M) := by
      intro j
      rw [hL, hC]
      exact L_lib_1506_aux.loc M _ _ _ _ _
        (adjR j 0 1 (by simp [L_lib_1506_aux.R])) (adjR j 0 3 (by simp [L_lib_1506_aux.R]))
        (adjR j 1 2 (by simp [L_lib_1506_aux.R])) (adjR j 3 4 (by simp [L_lib_1506_aux.R]))
    have hAle : A Q ≤ Finset.univ.sum w := by
      rw [hA]
      exact Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)
    have hc : ∀ j, L Q j + (if C Q j then 0 else M) ≤ 4 * M := by
      intro j
      split_ifs with hcj
      · simpa using (hloc j).1
      · exact (hloc j).2.resolve_left hcj
    have hsum : ∑ j, (L Q j + (if C Q j then 0 else M)) ≤ ∑ _j : Fin d, 4 * M :=
      Finset.sum_le_sum (fun j _ => hc j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    have hall : ∀ j, C Q j := by
      intro j
      by_contra hj
      have h1 : (if C Q j then 0 else M) ≤ ∑ j, (if C Q j then 0 else M) :=
        Finset.single_le_sum (f := fun j => if C Q j then 0 else M)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [hj, ite_false] at h1
      rw [hK] at hKQ
      generalize d * (4 * M) = KK at *
      omega
    refine ⟨hall, ?_⟩
    have h4 : ∑ j, L Q j = ∑ _j : Fin d, 4 * M := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h := (hC Q j).1 (hall j)
      rw [hL]
      exact L_lib_1506_aux.loc_eq M _ _ _ _ _ h
    rw [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK]
    ring
  have mvs : ∀ (Q : Finset (Fin (n + d * 5))) j,
      j ∈ view (fun j : Fin d => E (Sum.inr (j, 0))) Q ↔ E (Sum.inr (j, 0)) ∈ Q := by
    intro Q j; simp [view]
  have mvp : ∀ (Q : Finset (Fin (n + d * 5))) i,
      i ∈ view (fun i : Fin n => E (Sum.inl i)) Q ↔ E (Sum.inl i) ∈ Q := by
    intro Q i; simp [view]
  have svp : ∀ Q : Finset (Fin (n + d * 5)),
      (view (fun i : Fin n => E (Sum.inl i)) Q).sum w = A Q := by
    intro Q; rw [hA]; simp [view, Finset.sum_filter]
  have fitQ : ∀ Q : Finset (Fin (n + d * 5)), ind G Q → (∀ j, C Q j) →
      fit (view (fun j : Fin d => E (Sum.inr (j, 0))) Q) (view (fun i : Fin n => E (Sum.inl i)) Q) := by
    intro Q hQ hC'
    show ind H _ ∧ _
    refine ⟨?_, ?_⟩
    · intro e he
      by_contra hcon
      simp only [not_or, not_not] at hcon
      rw [mvp, mvp] at hcon
      exact indQ Q hQ (Sum.inl e.1) (Sum.inl e.2) (Or.inl he) hcon
    · intro v hv
      rw [mvp] at hv
      refine ⟨fun j hj => ?_, Finset.disjoint_left.2 (fun j hj hjZ => ?_)⟩
      · rw [mvs]
        by_contra h0
        rcases (hC Q j).1 (hC' j) with ⟨h, -⟩ | ⟨-, h1, h3, -, -⟩
        · exact h0 h
        by_cases hvS : v ∈ S
        · exact indQ Q hQ (Sum.inl v) (Sum.inr (j, 3)) (Or.inl ⟨hj, Or.inl ⟨hvS, rfl⟩⟩) ⟨hv, h3⟩
        · exact indQ Q hQ (Sum.inl v) (Sum.inr (j, 1)) (Or.inl ⟨hj, Or.inr ⟨hvS, rfl⟩⟩) ⟨hv, h1⟩
      · rw [mvs] at hjZ
        rcases (hC Q j).1 (hC' j) with ⟨-, h2, h4, -, -⟩ | ⟨h0, -⟩
        · by_cases hvS : v ∈ S
          · exact indQ Q hQ (Sum.inl v) (Sum.inr (j, 2)) (Or.inr ⟨hj, Or.inl ⟨hvS, rfl⟩⟩) ⟨hv, h2⟩
          · exact indQ Q hQ (Sum.inl v) (Sum.inr (j, 4)) (Or.inr ⟨hj, Or.inr ⟨hvS, rfl⟩⟩) ⟨hv, h4⟩
        · exact h0 hjZ
  refine ⟨n + d * 5, G, price, fun i => E (Sum.inl i), fun j => E (Sum.inr (j, 0)), T,
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact ((memG e.1 e.2).1 he).1
  · intro a b h
    exact Sum.inl_injective (E.injective h)
  · intro a b h
    have := E.injective h
    simpa using this
  · rw [Finset.disjoint_left]
    intro x hx hy
    rw [L_lib_1506_aux.mem_img] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, hj⟩ := hy
    have := E.injective hj
    simp at this
  · intro e he h1 h2
    obtain ⟨-, hadj⟩ := (memG e.1 e.2).1 he
    rw [memT, memT]
    have h1' : ∀ j, E.symm e.1 ≠ Sum.inr (j, 0) := by
      intro j hj
      apply h1
      rw [L_lib_1506_aux.mem_img]
      exact ⟨j, by rw [← hj]; simp⟩
    have h2' : ∀ j, E.symm e.2 ≠ Sum.inr (j, 0) := by
      intro j hj
      apply h2
      rw [L_lib_1506_aux.mem_img]
      exact ⟨j, by rw [← hj]; simp⟩
    exact L_lib_1506_aux.col_ok H S onBits offBits hS' _ _ hadj h1' h2'
  · intro i
    rw [hprice]
    simp [L_lib_1506_aux.Pr]
  · intro v hv
    obtain ⟨u, rfl⟩ := E.surjective v
    rcases u with i | ⟨j, r⟩
    · exact absurd ((L_lib_1506_aux.mem_img _ _ _).2 ⟨i, rfl⟩) hv
    · rw [hprice]
      simpa [L_lib_1506_aux.Pr] using L_lib_1506_aux.W_pos M hMpos r
  · intro i j hij
    have hlt : E (Sum.inl i) < E (Sum.inl j) := by
      rw [Fin.lt_def, hEl, hEl]; exact hij
    constructor
    · intro h
      left
      rw [memG]
      exact ⟨hlt, by simpa [L_lib_1506_aux.Adj] using Or.inl h⟩
    · rintro (h | h)
      · rw [memG] at h
        obtain ⟨-, h⟩ := h
        simp only [Equiv.symm_apply_apply, L_lib_1506_aux.Adj] at h
        rcases h with h | h
        · exact h
        · exact absurd (hH _ h) (lt_asymm hij)
      · rw [memG] at h
        exact absurd h.1 (lt_asymm hlt)
  · intro Q hQ hKQ
    obtain ⟨hcan, hval⟩ := key Q hQ hKQ
    exact ⟨fitQ Q hQ hcan, by rw [hval, svp]⟩
  · intro Z J hfit
    have hfit' : ind H J ∧ ∀ v ∈ J, onBits v ⊆ Z ∧ Disjoint (offBits v) Z := hfit
    obtain ⟨hJ, hJb⟩ := hfit'
    have hJ' : ∀ e ∈ H, e.1 ∉ J ∨ e.2 ∉ J := hJ
    obtain ⟨Q0, hQ0⟩ : ∃ Q0 : Finset (Fin (n + d * 5)), ∀ x,
        x ∈ Q0 ↔ L_lib_1506_aux.Qv Z J (E.symm x) :=
      ⟨Finset.univ.filter (fun x => L_lib_1506_aux.Qv Z J (E.symm x)), by intro x; simp⟩
    have memQ0 : ∀ v, E v ∈ Q0 ↔ L_lib_1506_aux.Qv Z J v := by
      intro v; rw [hQ0, Equiv.symm_apply_apply]
    have Q0ind : ind G Q0 := by
      show ∀ e ∈ G, e.1 ∉ Q0 ∨ e.2 ∉ Q0
      intro e he
      have he' := (memG e.1 e.2).1 he
      by_contra hcon
      simp only [not_or, not_not] at hcon
      rw [hQ0, hQ0] at hcon
      exact L_lib_1506_aux.q_ok H S onBits offBits Z J hJ' hJb _ _ he'.2 hcon
    have Q0can : ∀ j, C Q0 j := by
      intro j
      rw [hC, memQ0, memQ0, memQ0, memQ0, memQ0]
      by_cases hz : j ∈ Z <;> simp [L_lib_1506_aux.Qv, hz]
    have Q0K : K ≤ Q0.sum price := by
      rw [decomp]
      have h4 : ∑ j, L Q0 j = ∑ _j : Fin d, 4 * M := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hL]
        exact L_lib_1506_aux.loc_eq M _ _ _ _ _ ((hC Q0 j).1 (Q0can j))
      rw [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK]
      omega
    have vs0 : view (fun j : Fin d => E (Sum.inr (j, 0))) Q0 = Z := by
      ext j
      rw [mvs, memQ0]
      by_cases hz : j ∈ Z <;> simp [L_lib_1506_aux.Qv, hz]
    have vp0 : view (fun i : Fin n => E (Sum.inl i)) Q0 = J := by
      ext i
      rw [mvp, memQ0]
      simp [L_lib_1506_aux.Qv]
    refine ⟨Q0, ⟨Q0ind, vs0, vp0, Q0K⟩, ?_⟩
    rintro Q ⟨hQ, hsZ, hpJ, hKQ⟩
    obtain ⟨hcan, -⟩ := key Q hQ hKQ
    ext x
    obtain ⟨v, rfl⟩ := E.surjective x
    rw [memQ0]
    rcases v with i | ⟨j, r⟩
    · simp only [L_lib_1506_aux.Qv]
      rw [← hpJ, mvp]
    · have h0 : E (Sum.inr (j, 0)) ∈ Q ↔ j ∈ Z := by rw [← hsZ, mvs]
      have hc := (hC Q j).1 (hcan j)
      simp only [L_lib_1506_aux.Qv]
      by_cases hz : j ∈ Z
      · rcases hc with ⟨h0', h2, h4, h1, h3⟩ | ⟨h0', -⟩
        · rcases L_lib_1506_aux.fin5 r with rfl | rfl | rfl | rfl | rfl <;> simp [hz, h0', h1, h2, h3, h4]
        · exact absurd (h0.2 hz) h0'
      · rcases hc with ⟨h0', -⟩ | ⟨h0', h1, h3, h2, h4⟩
        · exact absurd (h0.1 h0') hz
        · rcases L_lib_1506_aux.fin5 r with rfl | rfl | rfl | rfl | rfl <;> simp [hz, h0', h1, h2, h3, h4]
