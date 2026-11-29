import PEqualNP.Defs
import Mathlib.Data.Fin.Tuple.Sort

namespace PEqualNP.Outside.L_lib_2111

private theorem sum_two {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) {a b : ι}
    (ha : a ∈ S) (hb : b ∈ S) (hab : b ≠ a) :
    S.sum f = f a + f b + ((S.erase a).erase b).sum f := by
  rw [← Finset.add_sum_erase S f ha,
    ← Finset.add_sum_erase (S.erase a) f (Finset.mem_erase.mpr ⟨hab, hb⟩), Nat.add_assoc]

private theorem analysis {ι : Type*} [DecidableEq ι] (S : Finset ι) (r : ι → ℕ) (e z L V : ℕ)
    (hL : L ≤ z) (hV : V ≤ e)
    (h : S.sum (fun i => r i + V - e) ≤ L + 2 * V) :
    S.sum (fun i => r i - e) + (S.sum (fun i => r i - e) - z) ≤ L + 2 * V ∧
    (S.sum (fun i => r i - e) ≤ z ∨
      (S.sum (fun i => r i - e) - z ≤ e ∧ ∃ j ∈ S, r j = e + S.sum (fun i => r i - e) ∧
        ∀ i ∈ S, i ≠ j → r i + (S.sum (fun i => r i - e) - z) ≤ e)) := by
  have h0 : S.sum (fun i => r i - e) ≤ S.sum (fun i => r i + V - e) :=
    Finset.sum_le_sum (fun i _ => by omega)
  by_cases hD : S.sum (fun i => r i - e) ≤ z
  · exact ⟨by omega, Or.inl hD⟩
  · have hne : S.sum (fun i => r i - e) ≠ 0 := by omega
    obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hj' : e < r j := by
      have : r j - e ≠ 0 := hjne
      omega
    have h1 : S.sum (fun i => r i - e) + V ≤ S.sum (fun i => r i + V - e) := by
      have e1 := Finset.add_sum_erase S (fun i => r i - e) hj
      have e2 := Finset.add_sum_erase S (fun i => r i + V - e) hj
      have e3 : (S.erase j).sum (fun i => r i - e) ≤ (S.erase j).sum (fun i => r i + V - e) :=
        Finset.sum_le_sum (fun i _ => by omega)
      omega
    have h2 : ∀ a ∈ S, a ≠ j → r a + (S.sum (fun i => r i - e) - z) ≤ e := by
      intro a ha haj
      have e1 := sum_two S (fun i => r i - e) hj ha haj
      have e2 := sum_two S (fun i => r i + V - e) hj ha haj
      have e3 : ((S.erase j).erase a).sum (fun i => r i - e)
          ≤ ((S.erase j).erase a).sum (fun i => r i + V - e) :=
        Finset.sum_le_sum (fun i _ => by omega)
      omega
    have h3 : S.sum (fun i => r i - e) = r j - e := by
      apply Finset.sum_eq_single_of_mem j hj
      intro b hb hbj
      have := h2 b hb hbj
      show r b - e = 0
      omega
    exact ⟨by omega, Or.inr ⟨by omega, j, hj, by omega, h2⟩⟩

private theorem card_prefix {m k : ℕ} (hk : k ≤ m) :
    ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < k)).card = k := by
  have : ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < k)).map Fin.valEmbedding
      = Finset.range k := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Finset.card_range]

private theorem prefix_le {m : ℕ} (f : Fin m → ℕ) (hf : Monotone f) (T : Finset (Fin m)) :
    ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < T.card)).sum f ≤ T.sum f := by
  have hkm : T.card ≤ m := by simpa using Finset.card_le_univ T
  have hc0 := card_prefix hkm
  generalize hS : (Finset.univ : Finset (Fin m)).filter (fun i => i.val < T.card) = S at hc0
  by_cases hk0 : T.card = 0
  · have : S = ∅ := Finset.card_eq_zero.mp (hc0.trans hk0)
    rw [this]
    simp
  have hlt : T.card - 1 < m := by omega
  have h1 : (S \ T).sum f ≤ (S \ T).card • f ⟨T.card - 1, hlt⟩ := by
    apply Finset.sum_le_card_nsmul
    intro i hi
    have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
    rw [← hS] at hiS
    have hi' := (Finset.mem_filter.mp hiS).2
    apply hf
    show i.val ≤ T.card - 1
    omega
  have h2 : (T \ S).card • f ⟨T.card - 1, hlt⟩ ≤ (T \ S).sum f := by
    apply Finset.card_nsmul_le_sum
    intro i hi
    have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
    rw [← hS] at hni
    have hi' : ¬ i.val < T.card := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    apply hf
    show T.card - 1 ≤ i.val
    omega
  have c1 := Finset.card_sdiff_add_card_inter S T
  have c2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at c2
  have h3 : (S \ T).card = (T \ S).card := by omega
  have s1 : (S \ T).sum f + (S ∩ T).sum f = S.sum f := by
    have s := Finset.sum_sdiff (f := f) (Finset.inter_subset_left : S ∩ T ⊆ S)
    rw [Finset.sdiff_inter_self_left] at s
    exact s
  have s2 : (T \ S).sum f + (S ∩ T).sum f = T.sum f := by
    have s := Finset.sum_sdiff (f := f) (Finset.inter_subset_right : S ∩ T ⊆ T)
    rw [Finset.sdiff_inter_self_right] at s
    exact s
  rw [h3] at h1
  omega

private theorem ar1 (k x c c' W q A A' G : ℕ) (hk : 0 < k) (hG : G + A' = k * x + W)
    (hW : W ≤ c) (hc : c' ≤ c) (hA : A ≤ A')
    (hS : k * (x + c) ≤ q + A + (k - 1) * c') : G ≤ q := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [Nat.add_sub_cancel] at hS
    have e1 : (k' + 1) * (x + c) = (k' + 1) * x + k' * c + c := by ring
    have e2 := Nat.mul_le_mul_left k' hc
    omega

private theorem ar2 (k x c q A G : ℕ) (hk : 0 < k) (hG : G + A = k * x + c) (hq : G ≤ q) :
    k * (x + c) ≤ q + A + (k - 1) * c := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [Nat.add_sub_cancel]
    have e1 : (k' + 1) * (x + c) = (k' + 1) * x + k' * c + c := by ring
    omega

private theorem sum_id {ι : Type*} (S : Finset ι) (a b r : ι → ℕ) (c : ℕ)
    (h : ∀ i ∈ S, a i + r i = c + b i) : S.sum a + S.sum r = S.card * c + S.sum b := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul]

private theorem bwd {m : ℕ} (e z : ℕ) [iLe : ∀ a b : ℕ, Decidable (a ≤ b)]
    [iLt : ∀ k : ℕ, DecidablePred (fun i : Fin m => i.val < k)]
    (r : Fin m → ℕ) (q : ℕ) (hr : Monotone r)
    (hs : ∀ k : Nat, 0 < k → k ≤ m →
      ((@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e) ≤ z ∨
        ((@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e)-z ≤ e ∧
          ∃ j ∈ (@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ),
            r j = e+(@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e) ∧
            ∀ i ∈ (@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ), i ≠ j →
              r i+((@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e)-z) ≤ e)) →
        k*(2*e+z+1) ≤ q+(@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum r
          +(k-1)*((@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e)
            +((@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e)-z)))
    (l v : Fin m → ℕ) (hlv : ∀ i, l i + 2*v i ≤ r i)
    (hL : Finset.univ.sum l ≤ z) (hV : Finset.univ.sum v ≤ e) :
    Finset.univ.sum (fun i : Fin m =>
      @ite _ (r i-l i-2*v i ≤ e-Finset.univ.sum v) (iLe _ _)
        (2*(e-Finset.univ.sum v)+(z-Finset.univ.sum l)+1-(r i-l i-2*v i)) 0) ≤ q := by
  obtain rfl : iLe = fun a b => Nat.decLe a b := Subsingleton.elim _ _
  obtain rfl : iLt = fun k i => Nat.decLt _ _ := Subsingleton.elim _ _
  generalize hVd : Finset.univ.sum v = V at hV ⊢
  generalize hLd : Finset.univ.sum l = L at hL ⊢
  rw [← Finset.sum_filter]
  generalize hT : (Finset.univ : Finset (Fin m)).filter (fun i => r i - l i - 2 * v i ≤ e - V) = T
  by_cases hk0 : T.card = 0
  · rw [Finset.card_eq_zero.mp hk0]
    simp
  have hk : 0 < T.card := Nat.pos_of_ne_zero hk0
  have hkm : T.card ≤ m := by simpa using Finset.card_le_univ T
  have hmem : ∀ i ∈ T, r i + V ≤ e + (l i + 2 * v i) := by
    intro i hi
    rw [← hT] at hi
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := hlv i
    omega
  have hw : T.sum (fun i => l i + 2 * v i) ≤ L + 2 * V := by
    calc T.sum (fun i => l i + 2 * v i)
        ≤ Finset.univ.sum (fun i => l i + 2 * v i) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ T)
      _ = L + 2 * V := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hVd, hLd]
  have h1 : T.sum (fun i => r i + V - e) ≤ L + 2 * V :=
    le_trans (Finset.sum_le_sum (fun i hi => by have := hmem i hi; omega)) hw
  have hA1 := prefix_le (fun i => r i + V - e)
    (fun a b hab => by have := hr hab; show r a + V - e ≤ r b + V - e; omega) T
  have hA2 := prefix_le r hr T
  have hB := analysis _ r e z L V hL hV (le_trans hA1 h1)
  have hS := hs T.card hk hkm hB.2
  have hsum := sum_id T (fun i => 2*(e-V)+(z-L)+1-(r i-l i-2*v i)) (fun i => l i + 2 * v i) r
    (2*(e-V)+(z-L)+1) (fun i hi => by have := hmem i hi; have := hlv i; show _ = _; omega)
  have e0 : 2*e+z+1 = (2*(e-V)+(z-L)+1) + (L + 2 * V) := by omega
  rw [e0] at hS
  exact ar1 _ _ _ _ _ _ _ _ _ hk hsum hw hB.1 hA2 hS

private theorem fwd {m : ℕ} (e z : ℕ) [iLe : ∀ a b : ℕ, Decidable (a ≤ b)]
    [iLt : ∀ k : ℕ, DecidablePred (fun i : Fin m => i.val < k)]
    (r : Fin m → ℕ) (q : ℕ)
    (h : ∀ l v : Fin m → Nat, (∀ i, l i + 2*v i ≤ r i) →
      Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
      Finset.univ.sum (fun i : Fin m =>
        @ite _ (r i-l i-2*v i ≤ e-Finset.univ.sum v) (iLe _ _)
          (2*(e-Finset.univ.sum v)+(z-Finset.univ.sum l)+1-(r i-l i-2*v i)) 0) ≤ q)
    (k : ℕ) (hk : 0 < k) (hkm : k ≤ m)
    (hyp : (@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e) ≤ z ∨
        ((@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e)-z ≤ e ∧
          ∃ j ∈ (@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ),
            r j = e+(@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e) ∧
            ∀ i ∈ (@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ), i ≠ j →
              r i+((@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e)-z) ≤ e)) :
    k*(2*e+z+1) ≤ q+(@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum r
      +(k-1)*((@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e)
        +((@Finset.filter _ (fun i : Fin m => i.val < k) (iLt k) Finset.univ).sum (fun i => r i-e)-z)) := by
  obtain rfl : iLe = fun a b => Nat.decLe a b := Subsingleton.elim _ _
  obtain rfl : iLt = fun k i => Nat.decLt _ _ := Subsingleton.elim _ _
  have hcard := card_prefix hkm
  have hlsum : Finset.univ.sum (fun i : Fin m => if i.val < k then r i - e else 0)
      = ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < k)).sum (fun i => r i-e) :=
    (Finset.sum_filter _ _).symm
  generalize hS : (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k) = S at hyp hcard hlsum ⊢
  generalize hDd : S.sum (fun i => r i-e) = D at hyp hlsum ⊢
  by_cases hD : D ≤ z
  · have hv0 : Finset.univ.sum (fun _ : Fin m => 0) = 0 := Finset.sum_const_zero
    have h1 := h (fun i => if i.val < k then r i - e else 0) (fun _ => 0)
      (fun i => by show (if i.val < k then r i - e else 0) + 2 * 0 ≤ r i; split_ifs <;> omega)
      (by rw [hlsum]; exact hD) (by rw [hv0]; omega)
    rw [hlsum, hv0] at h1
    have h2 : S.sum (fun i => 2*e+(z-D)+1 - min (r i) e) ≤ q := by
      refine le_trans ?_ h1
      refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
      apply Finset.sum_le_sum
      intro i hi
      rw [← hS] at hi
      have hi' : i.val < k := (Finset.mem_filter.mp hi).2
      simp only [if_pos hi']
      rw [if_pos (by omega)]
      omega
    have h3 := sum_id S (fun i => 2*e+(z-D)+1 - min (r i) e) (fun i => r i - e) r
      (2*e+(z-D)+1) (fun i _ => by show _ = _; omega)
    rw [hDd, hcard] at h3
    have h4 := ar2 k (2*e+(z-D)+1) D q (S.sum r) _ hk h3 h2
    have e0 : 2*e+z+1 = (2*e+(z-D)+1) + D := by omega
    have e1 : D + (D - z) = D := by omega
    rw [e0, e1]
    exact h4
  · rcases hyp with h0 | ⟨ht, j, hj, hrj, hoth⟩
    · exact absurd h0 hD
    generalize htd : D - z = t at ht hoth ⊢
    have hl0 : Finset.univ.sum (fun i : Fin m => if i = j then z else 0) = z := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
    have hv0 : Finset.univ.sum (fun i : Fin m => if i = j then t else 0) = t := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
    have h1 := h (fun i => if i = j then z else 0) (fun i => if i = j then t else 0)
      (fun i => by
        show (if i = j then z else 0) + 2 * (if i = j then t else 0) ≤ r i
        split_ifs with hij
        · rw [hij]; omega
        · omega)
      (by rw [hl0]) (by rw [hv0]; exact ht)
    rw [hl0, hv0] at h1
    have h2 : S.sum (fun i => 2*(e-t)+1 - (if i = j then e - t else r i)) ≤ q := by
      refine le_trans ?_ h1
      refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
      apply Finset.sum_le_sum
      intro i hi
      by_cases hij : i = j
      · simp only [if_pos hij]
        rw [hij, if_pos (by omega)]
        omega
      · have := hoth i hi hij
        simp only [if_neg hij]
        rw [if_pos (by omega)]
        omega
    have h3 := sum_id S (fun i => 2*(e-t)+1 - (if i = j then e - t else r i))
      (fun i => if i = j then z + 2 * t else 0) r
      (2*(e-t)+1) (fun i hi => by
        show 2*(e-t)+1 - (if i = j then e - t else r i) + r i
          = 2*(e-t)+1 + (if i = j then z + 2 * t else 0)
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij, hij]; omega
        · have := hoth i hi hij
          rw [if_neg hij, if_neg hij]; omega)
    rw [Finset.sum_ite_eq', if_pos hj, hcard] at h3
    have h4 := ar2 k (2*(e-t)+1) (z + 2 * t) q (S.sum r) _ hk h3 h2
    have e0 : 2*e+z+1 = (2*(e-t)+1) + (z + 2 * t) := by omega
    have e1 : D + t = z + 2 * t := by omega
    rw [e0, e1]
    exact h4

def pre {m : Nat} (k : Nat) : Finset (Fin m) := Finset.univ.filter fun i => i.val < k

theorem pre_mem {m k : Nat} {i : Fin m} : i ∈ pre k ↔ i.val < k := by simp [pre]
theorem pre_sub {m j k : Nat} (h : j ≤ k) : @pre m j ⊆ pre k := fun _ hi => pre_mem.mpr (lt_of_lt_of_le (pre_mem.mp hi) h)
theorem pre_all (m : Nat) : @pre m m = Finset.univ := by ext i; simp [pre]

def Dx {m} (S : Finset (Fin m)) (r : Fin m → Nat) (e : Nat) := S.sum fun i => r i-e

def Can {m} (S : Finset (Fin m)) (r : Fin m → Nat) (e z : Nat) :=
  let D := Dx S r e
  D ≤ z ∨ (D-z ≤ e ∧ ∃ j ∈ S, r j = e+D ∧ ∀ i ∈ S, i ≠ j → r i+(D-z) ≤ e)

def Screen {m} (r : Fin m → Nat) (e z q : Nat) := ∀ k, 0 < k → k ≤ m →
  Can (pre k) r e z → k*(2*e+z+1) ≤ q+(pre k).sum r+(k-1)*(Dx (pre k) r e+(Dx (pre k) r e-z))

def Enough {m} (r : Fin m → Nat) (e z q : Nat) := ∀ l v : Fin m → Nat, (∀ i, l i+2*v i ≤ r i) →
  Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
  Finset.univ.sum (fun i => if r i-l i-2*v i ≤ e-Finset.univ.sum v then
    2*(e-Finset.univ.sum v)+(z-Finset.univ.sum l)+1-(r i-l i-2*v i) else 0) ≤ q

theorem enscreen {m} {r : Fin m → Nat} {e z q} (h : Enough r e z q) : Screen r e z q :=
  fun k hk hkm hyp => fwd (iLe := Nat.decLe) (iLt := fun k i => Nat.decLt i.val k) e z r q h k hk hkm hyp

theorem screenen {m} {r : Fin m → Nat} {e z q} (hr : Monotone r) (h : Screen r e z q) : Enough r e z q :=
  bwd (iLe := Nat.decLe) (iLt := fun k i => Nat.decLt i.val k) e z r q hr h

theorem perm_en {m} {r : Fin m → Nat} {e z q} (σ : Equiv.Perm (Fin m)) (h : Enough r e z q) : Enough (r ∘ σ) e z q := by
  intro l v hlv hl hv
  have hL := σ.symm.sum_comp l
  have hV := σ.symm.sum_comp v
  have hh := h (l ∘ σ.symm) (v ∘ σ.symm) (fun i => by simpa [Function.comp_def] using hlv (σ.symm i))
    (by simpa [Function.comp_def,hL] using hl) (by simpa [Function.comp_def,hV] using hv)
  simp only [Function.comp_apply,hL,hV] at hh ⊢
  rw [← Equiv.sum_comp σ] at hh
  simpa only [Equiv.symm_apply_apply] using hh

def allocN (m e p l s i : Nat) : Nat := if i < l then min e (s-(l-1-i)*e)
  else (p-s)/(m-l)+(if m-i ≤ (p-s)%(m-l) then 1 else 0)
def allocF {m} (e p l s : Nat) (i : Fin m) := allocN m e p l s i.val

theorem sum_pre_step {m k} (hk : k < m) (f : Fin m → Nat) :
    (pre (k+1)).sum f = (pre k).sum f + f ⟨k,hk⟩ := by
  have eq : pre (k+1) = insert (⟨k,hk⟩ : Fin m) (pre k) := by
    ext i; simp only [pre_mem,Finset.mem_insert,Fin.ext_iff]; omega
  rw [eq,Finset.sum_insert (by simp [pre_mem]),Nat.add_comm]

theorem low_sum {m e p l s k : Nat} (hl : l ≤ m) (hk : k ≤ l) :
    (@pre m k).sum (allocF e p l s) = (s-(l-k)*e) - (s-l*e) := by
  induction k with
  | zero =>
    have he : @pre m 0 = ∅ := by ext; simp [pre]
    simp [he]
  | succ k ih =>
    rw [sum_pre_step (by omega),ih (by omega)]
    simp only [allocF,allocN,if_pos (show k < l by omega)]
    have he : l-k = l-(k+1)+1 := by omega
    have hb : (l-k)*e ≤ l*e := Nat.mul_le_mul_right _ (by omega)
    have hc : l-1-k = l-(k+1) := by omega
    rw [he,Nat.add_mul,one_mul] at hb ⊢; rw [hc]; omega

theorem high_sum {m e p l s k : Nat} (hl : l < m) (hk : l ≤ k) (hm : k ≤ m) :
    (@pre m k).sum (allocF e p l s) = (pre l).sum (allocF e p l s : Fin m → Nat) +
      (k-l)*((p-s)/(m-l)) + (k-(m-((p-s)%(m-l)))) := by
  generalize hB : (p-s)/(m-l) = B
  generalize hR : (p-s)%(m-l) = R
  have hr : R < m-l := hR ▸ Nat.mod_lt _ (by omega)
  induction k, hk using Nat.le_induction with
    | base => simp [show l-(m-R)=0 by omega]
    | succ k hk ih =>
      rw [sum_pre_step (by omega),ih (by omega)]
      simp only [allocF,allocN,if_neg (show ¬ k < l by omega),hB,hR]
      have ha : k+1-l = (k-l)+1 := by omega
      rw [ha,Nat.add_mul,one_mul]; split_ifs <;> omega

structure Fit (m e p l s : Nat) : Prop where
  lm : l ≤ m
  sp : s ≤ p
  se : s ≤ l*e
  large : (m-l)*(e+1) ≤ p-s
  last : l=m → s=p

variable {m e p l s : Nat}

theorem base_bound (H : Fit m e p l s) (h : l < m) : e+1 ≤ (p-s)/(m-l) := by
  apply (Nat.le_div_iff_mul_le (by omega)).2; simpa [Nat.mul_comm] using H.large

theorem low_total (H : Fit m e p l s) : (@pre m l).sum (allocF e p l s) = s := by
  rw [low_sum H.lm (le_refl l)]; simp [Nat.sub_eq_zero_of_le H.se]

theorem total (H : Fit m e p l s) : Finset.univ.sum (allocF e p l s : Fin m → Nat) = p := by
  by_cases eq : l=m
  · have h := low_total H; rw [eq,pre_all] at h; simpa [eq] using h.trans (H.last eq)
  · rw [← pre_all m,high_sum (by have := H.lm; omega : l<m) H.lm (le_refl m),low_total H]
    have h := Nat.mod_add_div (p-s) (m-l)
    have hR : (p-s)%(m-l) < m-l := Nat.mod_lt _ (by have := H.lm; omega)
    have := H.sp; omega

theorem alloc_mono (H : Fit m e p l s) : Monotone (allocF e p l s : Fin m → Nat) := by
  intro i j hij; have hv : i.val ≤ j.val := hij
  unfold allocF allocN; split_ifs with a b c d f <;> try omega
  all_goals first | (have h := Nat.mul_le_mul_right e (show l-1-j.val ≤ l-1-i.val by omega); omega) | (have h := base_bound H (by have := j.isLt; omega); omega)

theorem getFit {r : Fin m → Nat} (hr : Monotone r) (hp : Finset.univ.sum r = p) :
    ∃ l s, Fit m e p l s ∧ (pre l).sum r = s ∧ ∀ i, i.val < l ↔ r i ≤ e := by
  let l := (Finset.univ.filter fun i => r i ≤ e).card
  have hl : l ≤ m := by simpa [l] using Finset.card_le_univ (Finset.univ.filter fun i => r i ≤ e)
  have cut (i : Fin m) : i.val < l ↔ r i ≤ e := Tuple.lt_card_le_iff_apply_le_of_monotone hr
  let B : Finset (Fin m) := pre l
  have hc : B.card = l := card_prefix hl
  refine ⟨l,B.sum r,⟨hl,?_,?_,?_,?_⟩,rfl,cut⟩
  · rw [← hp]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · rw [← hc]; exact Finset.sum_le_card_nsmul _ _ _ (fun i hi => (cut i).mp (pre_mem.mp hi))
  · have h : (Finset.univ \ B).card * (e+1) ≤ (Finset.univ \ B).sum r := Finset.card_nsmul_le_sum (Finset.univ \ B) r (e+1) (by
      intro i hi; have hni := (Finset.mem_sdiff.mp hi).2; have : ¬ i.val < l := fun h => hni (pre_mem.mpr h); have := cut i; omega)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hc] at h
    have hs := Finset.sum_sdiff (f := r) (Finset.subset_univ B)
    change (Finset.univ \ B).sum r + B.sum r = Finset.univ.sum r at hs
    rw [hp] at hs; omega
  · intro eq; simpa [B,eq,pre_all] using hp

theorem zeroDx {r : Fin m → Nat} {S : Finset (Fin m)} (h : ∀ i ∈ S, r i ≤ e) : Dx S r e = 0 :=
  Finset.sum_eq_zero (fun i hi => Nat.sub_eq_zero_of_le (h i hi))

theorem compare_hi {r : Fin m → Nat} {k} (hr : Monotone r) (H : Fit m e p l s)
    (hp : Finset.univ.sum r = p) (hs : (pre l).sum r = s) (hlk : l ≤ k) :
    (pre k).sum r ≤ (@pre m k).sum (allocF e p l s) := by
  let A := (allocF e p l s : Fin m → Nat)
  let B : Finset (Fin m) := pre l
  let S : Finset (Fin m) := pre k
  let b := (p-s)/(m-l)
  have sub : B ⊆ S := pre_sub hlk
  by_cases h : ∀ i ∈ S \ B, r i ≤ b
  · have hy : (S \ B).sum r ≤ (S \ B).sum A := Finset.sum_le_sum (fun i hi => by
      have hb := h i hi; have hn := (Finset.mem_sdiff.mp hi).2
      have hl : ¬ i.val < l := fun hh => hn (pre_mem.mpr hh)
      simp only [A,allocF,allocN,if_neg hl]; dsimp [b] at hb; omega)
    have h1 := Finset.sum_sdiff (f := r) sub; have h2 := Finset.sum_sdiff (f := A) sub
    have hs' : B.sum A = s := low_total H
    change B.sum r = s at hs; change S.sum r ≤ S.sum A
    rw [← h1,← h2,hs,hs']; exact Nat.add_le_add_right hy _
  · push_neg at h; obtain ⟨j,hj,hb⟩ := h
    have hy : (Finset.univ \ S).sum A ≤ (Finset.univ \ S).sum r := Finset.sum_le_sum (fun i hi => by
      have hn := (Finset.mem_sdiff.mp hi).2
      have hk : ¬ i.val < k := fun hh => hn (pre_mem.mpr hh)
      have hj' : j.val < k := pre_mem.mp (Finset.mem_sdiff.mp hj).1
      have he := hr (show j ≤ i by change j.val ≤ i.val; omega)
      simp only [A,allocF,allocN,if_neg (show ¬i.val < l by omega)]; dsimp [b] at hb; split_ifs <;> omega)
    have h1 := Finset.sum_sdiff (f := r) (Finset.subset_univ S); have h2 := Finset.sum_sdiff (f := A) (Finset.subset_univ S)
    have hs' : Finset.univ.sum A = p := total H
    change (Finset.univ \ S).sum r + S.sum r = Finset.univ.sum r at h1
    change (Finset.univ \ S).sum A + S.sum A = Finset.univ.sum A at h2
    rw [hp] at h1; rw [hs'] at h2
    change S.sum r ≤ S.sum A; omega

theorem minsum_eq {r : Fin m → Nat} {k} (H : Fit m e p l s) (hs : (pre l).sum r = s)
    (cut : ∀ i, i.val < l ↔ r i ≤ e) (hlk : l ≤ k) :
    (pre k).sum (fun i => min (r i) e) = (@pre m k).sum (fun i => min (allocF e p l s i) e) := by
  let A := (allocF e p l s : Fin m → Nat)
  let B : Finset (Fin m) := pre l; let S : Finset (Fin m) := pre k
  have sub : B ⊆ S := pre_sub hlk
  have h1 : B.sum (fun i => min (r i) e) = B.sum r := Finset.sum_congr rfl fun i hi => min_eq_left ((cut i).mp (pre_mem.mp hi))
  have h2 : B.sum (fun i => min (A i) e) = B.sum A := Finset.sum_congr rfl fun i hi => min_eq_left (by simp [A,allocF,allocN,pre_mem.mp hi])
  have h3 : (S \ B).sum (fun i => min (r i) e) = (S \ B).sum (fun i => min (A i) e) := Finset.sum_congr rfl (fun i hi => by
    have hni := (Finset.mem_sdiff.mp hi).2; have hh : ¬ i.val < l := fun hh => hni (pre_mem.mpr hh)
    have he := cut i; have hd := base_bound H (by have := i.isLt; omega)
    simp only [A,allocF,allocN,if_neg hh]; omega)
  have h4 := Finset.sum_sdiff (f := fun i => min (r i) e) sub
  have h5 := Finset.sum_sdiff (f := fun i => min (A i) e) sub
  have hs' : B.sum A = s := low_total H
  change B.sum r = s at hs; change S.sum (fun i => min (r i) e) = S.sum (fun i => min (A i) e)
  rw [← h4,← h5,h1,h2,h3,hs,hs']

theorem dx_add {m} (S : Finset (Fin m)) (r : Fin m → Nat) (e : Nat) : Dx S r e + S.sum (fun i => min (r i) e) = S.sum r := by
  unfold Dx; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; omega

theorem transfer {r : Fin m → Nat} {z q} (H : Fit m e p l s) (hr : Monotone r) (hp : Finset.univ.sum r = p)
    (hs : (pre l).sum r = s) (cut : ∀ i, i.val < l ↔ r i ≤ e) (h : Screen r e z q) :
    Screen (allocF e p l s : Fin m → Nat) e z q := by
  let A := (allocF e p l s : Fin m → Nat)
  let B : Finset (Fin m) := pre l
  have low (i : Fin m) (hi : i.val < l) : A i ≤ e := by simp [A,allocF,allocN,hi]
  have high (i : Fin m) (hi : ¬ i.val < l) : e < A i := by
    have hb := base_bound H (show l<m by have := i.isLt; omega)
    simp only [A,allocF,allocN,if_neg hi]; omega
  intro k hk hkm hyp
  let S : Finset (Fin m) := pre k
  let C := 2*e+z+1
  change Can S A e z at hyp
  change k*C ≤ q+S.sum A+(k-1)*(Dx S A e+(Dx S A e-z))
  by_cases hkl : k ≤ l
  · have sub : S ⊆ B := pre_sub hkl
    have hD : Dx B r e = 0 := zeroDx fun i hi => (cut i).mp (pre_mem.mp hi)
    have hb := h l (by omega) H.lm (Or.inl (hD ▸ Nat.zero_le _))
    change l*C ≤ q+B.sum r+(l-1)*(Dx B r e+(Dx B r e-z)) at hb
    change B.sum r = s at hs; rw [hD,hs] at hb; simp only [Nat.zero_sub,Nat.add_zero,Nat.mul_zero] at hb
    have ha : (B \ S).sum A ≤ (B \ S).card*C := Finset.sum_le_card_nsmul _ _ _ (fun i hi => by
      have hx := low i (pre_mem.mp (Finset.mem_sdiff.mp hi).1); dsimp [C]; omega)
    have hc : (B \ S).card = l-k := by rw [Finset.card_sdiff_of_subset sub]; exact congrArg₂ Nat.sub (card_prefix H.lm) (card_prefix hkm)
    have hb' : (B \ S).sum A + S.sum A = B.sum A := Finset.sum_sdiff sub
    have ht : B.sum A = s := low_total H
    have hsplit : l*C = (l-k)*C + k*C := by rw [← Nat.add_mul,Nat.sub_add_cancel hkl]
    rw [hc] at ha; omega
  · have hlk : l ≤ k := by omega
    have sub : B ⊆ S := pre_sub hlk
    have hsum : S.sum r ≤ S.sum A := compare_hi hr H hp hs hlk
    have heq : S.sum (fun i => min (r i) e) = S.sum (fun i => min (A i) e) := minsum_eq H hs cut hlk
    have hD : Dx S r e ≤ Dx S A e := by
      have a := dx_add S r e; have b := dx_add S A e; rw [heq] at a; omega
    have hcan : Can S r e z := by
      by_cases small : Dx S r e ≤ z
      · exact Or.inl small
      obtain (ha|⟨ht,j,hj,hval,hrest⟩) := hyp
      · omega
      have jhi : ¬ j.val < l := fun hjl => by have hj' := low j hjl; omega
      have other (i : Fin m) (hi : i ∈ S) (hne : i ≠ j) : i.val < l := by
        by_contra hn; have hx := high i hn; have hy := hrest i hi hne; omega
      have hDr : Dx S r e = r j - e := Finset.sum_eq_single_of_mem j hj (fun i hi hn => Nat.sub_eq_zero_of_le ((cut i).mp (other i hi hn)))
      have hrj := cut j
      refine Or.inr ⟨by omega,j,hj,by omega,?_⟩
      intro i hi hn; have hil := other i hi hn
      let a : Fin m := ⟨l-1,by have := H.lm; omega⟩
      have hal : a.val < l := by dsimp [a]; omega
      have hne : a ≠ j := fun eq => jhi (eq ▸ hal)
      have ha := hrest a (sub (pre_mem.mpr hal)) hne
      have hmax : A a = min e s := by simp [A,allocF,allocN,hal,a]
      have hri : r i ≤ s := hs ▸ Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (pre_mem.mpr hil)
      have hri' := (cut i).mp hil; rw [hmax] at ha; omega
    have hb := h k hk hkm hcan
    change k*C ≤ q+S.sum r+(k-1)*(Dx S r e+(Dx S r e-z)) at hb
    exact hb.trans (Nat.add_le_add (Nat.add_le_add_left hsum q) (Nat.mul_le_mul_left _ (by omega)))

theorem main_equiv (m e z p q : Nat) : (∃ r : Fin m → Nat, Finset.univ.sum r = p ∧ Enough r e z q) ↔
    ∃ l s, Fit m e p l s ∧ Screen (allocF e p l s : Fin m → Nat) e z q := by
  constructor
  · rintro ⟨r,hp,he⟩; let σ := Tuple.sort r
    have hr : Monotone (r ∘ σ) := Tuple.monotone_sort r
    have hp' : Finset.univ.sum (r ∘ σ) = p := (Equiv.sum_comp σ r).trans hp
    obtain ⟨l,s,H,hs,cut⟩ := getFit (e := e) hr hp'
    exact ⟨l,s,H,transfer H hr hp' hs cut (enscreen (perm_en σ he))⟩
  · rintro ⟨l,s,H,ht⟩; exact ⟨_,total H,screenen (alloc_mono H) ht⟩

end PEqualNP.Outside.L_lib_2111

open PEqualNP.Outside.L_lib_2111 in
theorem PEqualNP.Outside.L_lib_2111 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m e z : Nat, 0 < m →
let I := Fin m
let enough := fun (r : I → Nat) (q : Nat) =>
  ∀ l v : I → Nat, (∀ i, l i + 2*v i ≤ r i) →
  Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
  let E := e-Finset.univ.sum v
  let Z := z-Finset.univ.sum l
  let gap := fun i => r i-l i-2*v i
  Finset.univ.sum (fun i : I => if gap i ≤ E then 2*E+Z+1-gap i else 0) ≤ q
let screen := fun (r : I → Nat) (budget : Nat) =>
  ∀ k : Nat, 0 < k → k ≤ m →
    let S := (Finset.univ : Finset I).filter (fun i => i.val < k)
    let D := S.sum (fun i => r i-e)
    let t := D-z
    (D ≤ z ∨ (t ≤ e ∧ ∃ j ∈ S, r j = e+D ∧ ∀ i ∈ S, i ≠ j → r i+t ≤ e)) →
      k*(2*e+z+1) ≤ budget+S.sum r+(k-1)*(D+t)
let alloc := fun (p l s : Nat) (i : I) =>
  if i.val < l then min e (s-(l-1-i.val)*e)
  else (p-s)/(m-l)+(if m-i.val ≤ (p-s) % (m-l) then 1 else 0)
∀ p q : Nat,
(∃ r : I → Nat, Finset.univ.sum r = p ∧ enough r q) ↔
∃ l ≤ m, ∃ s ≤ p, s ≤ l*e ∧ (m-l)*(e+1) ≤ p-s ∧ (l=m → s=p) ∧
  screen (alloc p l s) q) := by
  intro m e z hm I enough screen alloc p q
  have en (r : Fin m → Nat) : enough r q = Enough r e z q := by
    dsimp only [enough,Enough]; congr!
  have sc (r : Fin m → Nat) : screen r q = Screen r e z q := by
    dsimp only [screen,Screen,Can,Dx,pre]; congr!
  have al (l s : Nat) : alloc p l s = (allocF e p l s : Fin m → Nat) := by
    funext i; dsimp only [alloc,allocF,allocN]; congr!
  simp_rw [en,al,sc]
  rw [main_equiv]; constructor
  · rintro ⟨l,s,H,h⟩; exact ⟨l,H.lm,s,H.sp,H.se,H.large,H.last,h⟩
  · rintro ⟨l,hl,s,hs,h1,h2,h3,h⟩; exact ⟨l,s,⟨hl,hs,h1,h2,h3⟩,h⟩
