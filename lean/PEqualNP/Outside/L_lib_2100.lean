import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2100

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

end PEqualNP.Outside.L_lib_2100

theorem PEqualNP.Outside.L_lib_2100 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
∀ (r : I → Nat) (q : Nat), Monotone r → (enough r q ↔ screen r q)) := by
  intro m e z _ I enough screen r q hr
  constructor
  · intro h k hk hkm S D t hyp
    exact PEqualNP.Outside.L_lib_2100.fwd (iLe := fun _ _ => Classical.propDecidable _)
      (iLt := fun _ _ => Classical.propDecidable _) e z r q h k hk hkm hyp
  · intro h l v hlv hL hV E Z gap
    exact PEqualNP.Outside.L_lib_2100.bwd (iLe := fun _ _ => Classical.propDecidable _)
      (iLt := fun _ _ => Classical.propDecidable _) e z r q hr h l v hlv hL hV
