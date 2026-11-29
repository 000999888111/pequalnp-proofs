import Mathlib

namespace PEqualNP.Outside.L_pcx_554

open Finset

/-- a nonempty intersection closed family has a least member -/
lemma exists_bot {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (hne : D.Nonempty)
    (h : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) : ∃ m ∈ D, ∀ X ∈ D, m ⊆ X := by
  obtain ⟨m, hm, hmin⟩ := D.exists_min_image card hne
  refine ⟨m, hm, fun X hX => ?_⟩
  have e : m ∩ X = m := eq_of_subset_of_card_le inter_subset_left (hmin _ (h m hm X hX))
  rw [← e]; exact inter_subset_right

lemma exists_top {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (hne : D.Nonempty)
    (h : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) : ∃ m ∈ D, ∀ X ∈ D, X ⊆ m := by
  obtain ⟨m, hm, hmax⟩ := D.exists_max_image card hne
  refine ⟨m, hm, fun X hX => ?_⟩
  have e : m = m ∪ X := eq_of_subset_of_card_le subset_union_left (hmax _ (h m hm X hX))
  rw [e]; exact subset_union_right

lemma few {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset (Finset ι))
    (hi : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) (hu : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (h1 : ∀ S ∈ D, ∀ T ∈ D, ∀ x, x ∈ T → x ∉ S → S ⊆ T → ∃ y, y ≠ x ∧ y ∈ T ∧ y ∉ S) :
    D.card ≤ 2 ^ (Fintype.card ι / 2) := by
  classical
  let key : ι → Finset (Finset ι) := fun x => D.filter (fun S => x ∈ S)
  let N : Finset ι := univ.filter (fun x => (∃ S ∈ D, x ∈ S) ∧ ∃ S ∈ D, x ∉ S)
  let K := N.image key
  have hK : D.card ≤ 2 ^ K.card := by
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun S => K.filter (fun k => S ∈ k))
      (fun S _ => mem_powerset.2 (filter_subset _ _)) ?_
    intro S hS T hT e
    have hS' : S ∈ D := hS
    have hT' : T ∈ D := hT
    ext x
    by_cases hx : x ∈ N
    · have hk : key x ∈ K := mem_image_of_mem _ hx
      have := Finset.ext_iff.1 e (key x)
      simp only [mem_filter, hk, true_and] at this
      simpa [key, hS', hT'] using this
    · simp only [N, mem_filter, mem_univ, true_and, not_and] at hx
      by_cases h : ∃ R ∈ D, x ∈ R
      · have := hx h
        push Not at this
        simp [this S hS', this T hT']
      · push Not at h
        simp [h S hS', h T hT']
  have h2 : 2 * K.card ≤ N.card := by
    refine mul_card_image_le_card N 2 ?_
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
    have hx' := hx
    simp only [N, mem_filter, mem_univ, true_and] at hx'
    obtain ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩ := hx'
    obtain ⟨T, hT, hTmin⟩ := exists_bot (D.filter (fun S => x ∈ S)) ⟨A, mem_filter.2 ⟨hA, hxA⟩⟩
      (fun X hX Y hY => by
        rw [mem_filter] at hX hY ⊢
        exact ⟨hi _ hX.1 _ hY.1, mem_inter.2 ⟨hX.2, hY.2⟩⟩)
    rw [mem_filter] at hT
    obtain ⟨S, hS, hSmax⟩ := exists_top (D.filter (fun S => S ⊆ T ∧ x ∉ S))
      ⟨B ∩ T, mem_filter.2 ⟨hi _ hB _ hT.1, inter_subset_right,
        fun h => hxB (mem_inter.1 h).1⟩⟩
      (fun X hX Y hY => by
        rw [mem_filter] at hX hY ⊢
        refine ⟨hu _ hX.1 _ hY.1, union_subset hX.2.1 hY.2.1, ?_⟩
        rw [mem_union, not_or]
        exact ⟨hX.2.2, hY.2.2⟩)
    rw [mem_filter] at hS
    obtain ⟨y, hyx, hyT, hyS⟩ := h1 S hS.1 T hT.1 x hT.2 hS.2.2 hS.2.1
    have hkey : key y = key x := by
      apply filter_congr
      intro R hR
      constructor
      · intro hyR
        by_contra hxR
        apply hyS
        refine hSmax (R ∩ T) (mem_filter.2 ⟨hi _ hR _ hT.1, inter_subset_right,
          fun h => hxR (mem_inter.1 h).1⟩) (mem_inter.2 ⟨hyR, hyT⟩)
      · intro hxR
        exact hTmin R (mem_filter.2 ⟨hR, hxR⟩) hyT
    have hyN : y ∈ N := by
      simp only [N, mem_filter, mem_univ, true_and]
      exact ⟨⟨T, hT.1, hyT⟩, ⟨S, hS.1, hyS⟩⟩
    have : 1 < (N.filter (fun a => key a = key x)).card :=
      one_lt_card.2 ⟨y, mem_filter.2 ⟨hyN, hkey⟩, x, mem_filter.2 ⟨hx, rfl⟩, hyx⟩
    omega
  have h3 : N.card ≤ Fintype.card ι := card_le_univ _
  exact hK.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

def d : ℕ → ℕ
  | 0 => 1
  | n+1 => d n * (2*n+1)

lemma d_pos (n : ℕ) : 0 < d n := by
  induction n with
  | zero => simp [d]
  | succ n ih => exact Nat.mul_pos ih (by omega)

lemma fact_two (n : ℕ) : (2*n).factorial = 2^n * n.factorial * d n := by
  induction n with
  | zero => simp [d]
  | succ n ih =>
    have e : 2*(n+1) = (2*n+1)+1 := by omega
    rw [e, Nat.factorial_succ, Nat.factorial_succ, ih, Nat.factorial_succ n, d, pow_succ]
    ring

lemma d_diag (j : ℕ) : d (j+j) ≤ 4^j * (d j * d j) := by
  induction j with
  | zero => simp [d]
  | succ j ih =>
    have e : j+1+(j+1) = (j+j)+1+1 := by omega
    rw [e]
    simp only [d]
    have h : (2*(j+j)+1) * (2*(j+j+1)+1) ≤ 4 * ((2*j+1) * (2*j+1)) := by
      ring_nf
      omega
    calc d (j+j) * (2*(j+j)+1) * (2*(j+j+1)+1)
        = d (j+j) * ((2*(j+j)+1) * (2*(j+j+1)+1)) := by ring
      _ ≤ (4^j * (d j * d j)) * (4 * ((2*j+1) * (2*j+1))) := Nat.mul_le_mul ih h
      _ = _ := by rw [pow_succ]; ring

lemma d_split (j m : ℕ) : d (j+(j+m)) ≤ 2^(j+(j+m)) * (d j * d (j+m)) := by
  induction m with
  | zero =>
    have h := d_diag j
    have e : (4:ℕ)^j = 2^(j+j) := by
      rw [pow_add, ← mul_pow]; norm_num
    rw [e] at h
    simpa using h
  | succ m ih =>
    have e : j+(j+(m+1)) = (j+(j+m))+1 := by omega
    have e' : j+(m+1) = (j+m)+1 := by omega
    rw [e, e']
    simp only [d]
    have h : 2*(j+(j+m))+1 ≤ 2 * (2*(j+m)+1) := by omega
    calc d (j+(j+m)) * (2*(j+(j+m))+1)
        ≤ (2^(j+(j+m)) * (d j * d (j+m))) * (2 * (2*(j+m)+1)) := Nat.mul_le_mul ih h
      _ = _ := by rw [pow_succ _ (j+(j+m))]; ring

lemma d_le (j k : ℕ) : d (j+k) ≤ 2^(j+k) * (d j * d k) := by
  rcases le_total j k with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact d_split j m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have := d_split k m
    rw [Nat.add_comm (k+m) k, Nat.mul_comm (d (k+m))]
    exact this

lemma choose_le (a j : ℕ) (h : j ≤ a) : (2*a).choose (2*j) ≤ 2^a * a.choose j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (2*j) (2*k)
  have h2 := Nat.add_choose_mul_factorial_mul_factorial j k
  rw [← Nat.mul_add, fact_two, fact_two, fact_two] at h1
  rw [← h2, ← Nat.choose_symm_add] at h1
  have e : (2*(j+k)).choose (2*k) = (2*(j+k)).choose (2*j) := by
    rw [Nat.mul_add]
    exact (Nat.choose_symm_add).symm
  rw [e] at h1
  have hpos : 0 < (2^j * j.factorial * d j) * (2^k * k.factorial * d k) := by
    have := d_pos j
    have := d_pos k
    have := j.factorial_pos
    have := k.factorial_pos
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [← Nat.mul_assoc, h1, pow_add]
  calc 2^j * 2^k * ((j+k).choose j * j.factorial * k.factorial) * d (j+k)
      ≤ 2^j * 2^k * ((j+k).choose j * j.factorial * k.factorial) * (2^(j+k) * (d j * d k)) :=
        Nat.mul_le_mul_left _ (d_le j k)
    _ = _ := by ring

def Resp {a : ℕ} (π : Equiv.Perm (Fin a × Bool)) (w : Finset (Fin a × Bool)) : Prop :=
  ∀ i, π (i, false) ∈ w ↔ π (i, true) ∈ w

lemma many {a : ℕ} (w : Finset (Fin a × Bool)) (j : ℕ) (hw : w.card = 2*j) [DecidablePred (fun π : Equiv.Perm (Fin a × Bool) => Resp π w)] :
    Fintype.card (Equiv.Perm (Fin a × Bool))
      ≤ 2^a * (univ.filter (fun π : Equiv.Perm (Fin a × Bool) => Resp π w)).card := by
  classical
  let Φ : Equiv.Perm (Fin a × Bool) → Finset (Fin a × Bool) :=
    fun π => w.map π.symm.toEmbedding
  have hΦ : ∀ π x, x ∈ Φ π ↔ π x ∈ w := by
    intro π x
    simp [Φ, mem_map_equiv]
  have hcard : Fintype.card (Fin a × Bool) = 2*a := by simp [Nat.mul_comm]
  have hja : j ≤ a := by
    have := card_le_univ w
    omega
  let fib : Finset (Fin a × Bool) → Finset (Equiv.Perm (Fin a × Bool)) :=
    fun U => univ.filter (fun π => Φ π = U)
  have hfib : ∀ U U' : Finset (Fin a × Bool), U.card = U'.card → (fib U).card ≤ (fib U').card := by
    intro U U' h
    let e : U' ≃ U := Fintype.equivOfCardEq (by simp [h])
    let ρ : Equiv.Perm (Fin a × Bool) := e.extendSubtype
    have hρ : ∀ x, x ∈ U' ↔ ρ x ∈ U := by
      intro x
      constructor
      · intro hx
        exact e.extendSubtype_mem x hx
      · intro hx
        by_contra hn
        exact e.extendSubtype_not_mem x hn hx
    refine card_le_card_of_injOn (fun π => ρ.trans π) ?_ ?_
    · intro π hπ
      have hπ' : Φ π = U := (mem_filter.1 hπ).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      ext x
      rw [hΦ, hρ x, ← hπ', hΦ]
      rfl
    · intro π _ π' _ h
      ext1 x
      have := Equiv.congr_fun h (ρ.symm x)
      simpa using this
  have hf : ∀ U : Finset (Fin a × Bool), U.card = 2*j → (fib U).card = (fib w).card :=
    fun U h => le_antisymm (hfib _ _ (h.trans hw.symm)) (hfib _ _ (hw.trans h.symm))
  have htot : Fintype.card (Equiv.Perm (Fin a × Bool)) = (2*a).choose (2*j) * (fib w).card := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin a × Bool))))
      (t := (univ : Finset (Fin a × Bool)).powersetCard (2*j)) (f := Φ)
      (fun π _ => mem_powersetCard.2 ⟨subset_univ _, by simp [Φ, hw]⟩)
    rw [← card_univ, h, sum_congr rfl (fun U hU => hf U (mem_powersetCard.1 hU).2),
      sum_const, card_powersetCard, card_univ, hcard, smul_eq_mul]
  let R : Finset (Finset (Fin a × Bool)) :=
    ((univ : Finset (Fin a)).powersetCard j).image (fun T => T ×ˢ (univ : Finset Bool))
  have hR : R.card = a.choose j := by
    rw [card_image_of_injective, card_powersetCard, card_univ, Fintype.card_fin]
    intro T T' h
    ext i
    have := Finset.ext_iff.1 h (i, true)
    simpa using this
  have hRc : ∀ U ∈ R, U.card = 2*j := by
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hU
    rw [card_product, (mem_powersetCard.1 hT).2]
    simp [Nat.mul_comm]
  have hge : a.choose j * (fib w).card
      ≤ (univ.filter (fun π : Equiv.Perm (Fin a × Bool) => Resp π w)).card := by
    have hsub : R.biUnion fib ⊆ univ.filter (fun π : Equiv.Perm (Fin a × Bool) => Resp π w) := by
      intro π hπ
      obtain ⟨U, hU, hπU⟩ := mem_biUnion.1 hπ
      have e : Φ π = U := (mem_filter.1 hπU).2
      obtain ⟨T, _, rfl⟩ := mem_image.1 hU
      refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
      rw [← hΦ, ← hΦ, e]
      simp
    refine le_trans (le_of_eq ?_) (card_le_card hsub)
    rw [card_biUnion, sum_congr rfl (fun U hU => hf U (hRc U hU)), sum_const, hR, smul_eq_mul]
    intro U _ U' _ hne
    refine disjoint_left.2 (fun π h h' => hne ?_)
    exact (mem_filter.1 h).2.symm.trans (mem_filter.1 h').2
  rw [htot]
  calc (2*a).choose (2*j) * (fib w).card
      ≤ (2^a * a.choose j) * (fib w).card := Nat.mul_le_mul_right _ (choose_le a j hja)
    _ = 2^a * (a.choose j * (fib w).card) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hge

lemma bern (x n : ℕ) : x^(n+1) + (n+1) * x^n ≤ (x+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x^(n+1+1) + (n+1+1) * x^(n+1)
        ≤ (x^(n+1) + (n+1) * x^n) * (x+1) := by
          have e : (x^(n+1) + (n+1) * x^n) * (x+1)
              = x^(n+1+1) + (n+1+1) * x^(n+1) + (n+1) * x^n := by ring
          omega
      _ ≤ (x+1)^(n+1) * (x+1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

lemma half (x : ℕ) : 2 * x^(x+1) ≤ (x+1)^(x+1) := by
  refine le_trans ?_ (bern x x)
  have : x^(x+1) ≤ (x+1) * x^x := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

lemma cover {a q : ℕ} (W : Finset (Finset (Fin a × Bool))) (heven : ∀ w ∈ W, Even w.card)
    (hW : W.card ≤ 2^q) :
    ∃ f : Fin ((q+1) * 2^a) → Equiv.Perm (Fin a × Bool), ∀ w ∈ W, ∃ s, Resp (f s) w := by
  classical
  have hM : 0 < 2^a := Nat.two_pow_pos a
  obtain ⟨x, hx⟩ : ∃ x, 2^a = x+1 := ⟨2^a - 1, by omega⟩
  have step : ∀ t, ∃ f : Fin t → Equiv.Perm (Fin a × Bool),
      (W.filter (fun w => ∀ s, ¬ Resp (f s) w)).card * (x+1)^t ≤ W.card * x^t := by
    intro t
    induction t with
    | zero => exact ⟨Fin.elim0, by simp [card_filter_le]⟩
    | succ t ih =>
      obtain ⟨f, hf⟩ := ih
      set U := W.filter (fun w => ∀ s, ¬ Resp (f s) w) with hU
      have avg : ∃ π : Equiv.Perm (Fin a × Bool),
          U.card ≤ (x+1) * (U.filter (fun w => Resp π w)).card := by
        have hsum : ∑ _π : Equiv.Perm (Fin a × Bool), U.card
            ≤ ∑ π : Equiv.Perm (Fin a × Bool), (x+1) * (U.filter (fun w => Resp π w)).card := by
          rw [← mul_sum]
          have dc : ∑ π : Equiv.Perm (Fin a × Bool), (U.filter (fun w => Resp π w)).card
              = ∑ w ∈ U, (univ.filter (fun π : Equiv.Perm (Fin a × Bool) => Resp π w)).card := by
            simp only [card_filter]
            rw [sum_comm]
          rw [dc, mul_sum, sum_const, card_univ, smul_eq_mul, Nat.mul_comm, ← smul_eq_mul,
            ← sum_const]
          refine sum_le_sum (fun w hw => ?_)
          obtain ⟨j, hj⟩ := heven w (mem_filter.1 hw).1
          rw [← hx]
          exact many w j (by omega)
        obtain ⟨π, _, h⟩ := exists_le_of_sum_le univ_nonempty hsum
        exact ⟨π, h⟩
      obtain ⟨π, hπ⟩ := avg
      refine ⟨Fin.cons π f, ?_⟩
      have e : W.filter (fun w => ∀ s, ¬ Resp ((Fin.cons π f : Fin (t+1) → _) s) w)
          = U.filter (fun w => ¬ Resp π w) := by
        rw [hU, filter_filter]
        apply filter_congr
        intro w _
        rw [Fin.forall_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact and_comm
      rw [e]
      have hsplit := card_filter_add_card_filter_not (s := U) (fun w => Resp π w)
      have key : (U.filter (fun w => ¬ Resp π w)).card * (x+1) ≤ U.card * x := by
        set c := (U.filter (fun w => Resp π w)).card
        set c' := (U.filter (fun w => ¬ Resp π w)).card
        rw [← hsplit] at hπ ⊢
        nlinarith
      calc (U.filter (fun w => ¬ Resp π w)).card * (x+1)^(t+1)
          = ((U.filter (fun w => ¬ Resp π w)).card * (x+1)) * (x+1)^t := by ring
        _ ≤ (U.card * x) * (x+1)^t := Nat.mul_le_mul_right _ key
        _ = (U.card * (x+1)^t) * x := by ring
        _ ≤ (W.card * x^t) * x := Nat.mul_le_mul_right _ hf
        _ = _ := by ring
  obtain ⟨f, hf⟩ := step ((q+1) * 2^a)
  refine ⟨f, fun w hw => ?_⟩
  by_contra hno
  push Not at hno
  have h1 : 1 ≤ (W.filter (fun w => ∀ s, ¬ Resp (f s) w)).card :=
    card_pos.2 ⟨w, mem_filter.2 ⟨hw, hno⟩⟩
  have h2 : (x+1)^((q+1) * 2^a) ≤ 2^q * x^((q+1) * 2^a) := by
    refine le_trans ?_ (le_trans hf (Nat.mul_le_mul_right _ hW))
    exact Nat.le_mul_of_pos_left _ h1
  have h3 : 2^(q+1) * x^((q+1) * 2^a) ≤ (x+1)^((q+1) * 2^a) := by
    rw [hx, Nat.mul_comm (q+1), pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (half x) _
  have h4 := h3.trans h2
  rw [pow_succ] at h4
  have h5 : 0 < (x+1)^((q+1) * 2^a) := pow_pos (by omega) _
  have h6 : 0 < 2^q * x^((q+1) * 2^a) := lt_of_lt_of_le h5 h2
  have e : 2^q * 2 * x^((q+1) * 2^a) = 2 * (2^q * x^((q+1) * 2^a)) := by ring
  omega

lemma last_pair {a : ℕ} (π : Equiv.Perm (Fin a × Bool)) (w : Finset (Fin a × Bool))
    (hw : Even w.card) (i0 : Fin a)
    (h : ∀ i, i ≠ i0 → (π (i, false) ∈ w ↔ π (i, true) ∈ w)) :
    (π (i0, false) ∈ w ↔ π (i0, true) ∈ w) := by
  classical
  let g : Fin a × Bool → ℕ := fun z => if π z ∈ w then 1 else 0
  have hc : w.card = ∑ i : Fin a, (g (i, true) + g (i, false)) := by
    have e1 : ∑ z, g z = ∑ z : Fin a × Bool, (if z ∈ w then 1 else 0) :=
      Equiv.sum_comp π (fun z => if z ∈ w then (1:ℕ) else 0)
    have e2 : ∑ z : Fin a × Bool, (if z ∈ w then (1:ℕ) else 0) = w.card := by
      rw [sum_boole]
      simp
    rw [← e2, ← e1, Fintype.sum_prod_type]
    simp
  rw [← add_sum_erase _ _ (mem_univ i0)] at hc
  have hrest : Even (∑ i ∈ univ.erase i0, (g (i, true) + g (i, false))) := by
    refine Finset.even_sum _ (fun i hi => ?_)
    have := h i (ne_of_mem_erase hi)
    simp only [g, this]
    exact ⟨_, rfl⟩
  rw [hc, Nat.even_add] at hw
  have h0 := hw.2 hrest
  simp only [g] at h0
  by_cases p : π (i0, false) ∈ w <;> by_cases p' : π (i0, true) ∈ w <;> simp [p, p'] at h0 ⊢

/-- the tag coordinate follows the lattice operation on a respecting piece -/
lemma tag_op {a : ℕ} (π : Equiv.Perm (Fin a × Bool)) (u v m : Finset (Fin a × Bool))
    (tp : Fin a × Bool) (op : Prop → Prop → Prop)
    (hop : ∀ p p' r r' : Prop, (p ↔ p') → (r ↔ r') → (op p r ↔ op p' r'))
    (hm : ∀ z, z ≠ tp → (z ∈ m ↔ op (z ∈ u) (z ∈ v)))
    (hu : Resp π u) (hv : Resp π v) (he : Even m.card) :
    Resp π m ∧ (tp ∈ m ↔ op (tp ∈ u) (tp ∈ v)) := by
  obtain ⟨⟨i0, b0⟩, h0⟩ := π.surjective tp
  have hoff : ∀ i b, i ≠ i0 → π (i, b) ≠ tp := by
    intro i b hi e
    rw [← h0] at e
    exact hi (Prod.ext_iff.1 (π.injective e)).1
  have hoth : ∀ i, i ≠ i0 → (π (i, false) ∈ m ↔ π (i, true) ∈ m) := by
    intro i hi
    rw [hm _ (hoff i _ hi), hm _ (hoff i _ hi)]
    exact hop _ _ _ _ (hu i) (hv i)
  have h00 := last_pair π m he i0 hoth
  have hR : Resp π m := by
    intro i
    by_cases hi : i = i0
    · rw [hi]; exact h00
    · exact hoth i hi
  refine ⟨hR, ?_⟩
  have hp : π (i0, !b0) ≠ tp := by
    intro e
    rw [← h0] at e
    have := (Prod.ext_iff.1 (π.injective e)).2
    cases b0 <;> simp at this
  have pair : ∀ s : Finset (Fin a × Bool), Resp π s → (tp ∈ s ↔ π (i0, !b0) ∈ s) := by
    intro s hs
    rw [← h0]
    cases b0
    · exact hs i0
    · exact (hs i0).symm
  rw [pair m hR, hm _ hp]
  exact hop _ _ _ _ (pair u hu).symm (pair v hv).symm

lemma mem_cf {α : Type*} [Fintype α] [DecidableEq α] (ρ τ : Equiv.Perm α) (h : ∀ i, ρ i = i ∨ ρ i = τ i)
    (c : Equiv.Perm α) (hc : c ∈ τ.cycleFactorsFinset) (i : α) (hi : i ∈ c.support)
    (hρ : ρ i = τ i) : c ∈ ρ.cycleFactorsFinset := by
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc ⊢
  obtain ⟨hcyc, hag⟩ := hc
  refine ⟨hcyc, fun x hx => ?_⟩
  have hτi : τ i ≠ i := by
    rw [← hag i hi]; exact Equiv.Perm.mem_support.1 hi
  have inv : ∀ k : ℕ, ρ ((τ^k) i) = τ ((τ^k) i) ∧ τ ((τ^k) i) ≠ (τ^k) i := by
    intro k
    induction k with
    | zero => exact ⟨hρ, hτi⟩
    | succ k ih =>
      have e : (τ^(k+1)) i = τ ((τ^k) i) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [e]
      have hne : τ (τ ((τ^k) i)) ≠ τ ((τ^k) i) := fun h' => ih.2 (τ.injective h')
      refine ⟨?_, hne⟩
      rcases h (τ ((τ^k) i)) with h1 | h1
      · exfalso
        exact ih.2 (ρ.injective (h1.trans ih.1.symm))
      · exact h1
  have hsc : c.SameCycle i x :=
    hcyc.sameCycle (Equiv.Perm.mem_support.1 hi) (Equiv.Perm.mem_support.1 hx)
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  have pw : ∀ k : ℕ, (c^k) i = (τ^k) i ∧ (c^k) i ∈ c.support := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hi⟩
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      refine ⟨?_, Equiv.Perm.apply_mem_support.2 ih.2⟩
      rw [hag _ ih.2, ih.1]
  have ex : (τ^k) i = x := (pw k).1.symm.trans hk
  rw [hag x hx, ← ex]
  exact (inv k).1.symm

lemma cf_sub {α : Type*} [Fintype α] [DecidableEq α] (ρ τ : Equiv.Perm α) (h : ∀ i, ρ i = i ∨ ρ i = τ i) :
    ρ.cycleFactorsFinset ⊆ τ.cycleFactorsFinset := by
  intro c hc
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc ⊢
  refine ⟨hc.1, fun x hx => ?_⟩
  have e := hc.2 x hx
  rcases h x with h1 | h1
  · exact absurd (e.trans h1) (Equiv.Perm.mem_support.1 hx)
  · exact e.trans h1

lemma sign_prod {α : Type*} [Fintype α] [DecidableEq α] (ρ : Equiv.Perm α) :
    Equiv.Perm.sign ρ = (-1) ^ (ρ.cycleFactorsFinset.filter
      (fun c => Equiv.Perm.sign c = -1)).card := by
  have h1 : Equiv.Perm.sign ρ = ∏ c ∈ ρ.cycleFactorsFinset, Equiv.Perm.sign c := by
    conv_lhs => rw [← ρ.cycleFactorsFinset_noncommProd]
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod]
    rfl
  rw [h1, ← prod_const, prod_filter]
  refine prod_congr rfl (fun c _ => ?_)
  rcases Int.units_eq_one_or (Equiv.Perm.sign c) with h | h
  · rw [h, if_neg (by decide)]
  · rw [if_pos h, h]

lemma two_cf {α : Type*} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α) : 2 * τ.cycleFactorsFinset.card ≤ Fintype.card α := by
  have h1 : Multiset.card τ.cycleType • 2 ≤ τ.cycleType.sum :=
    Multiset.card_nsmul_le_sum (fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx)
  rw [Equiv.Perm.sum_cycleType] at h1
  have h2 : Multiset.card τ.cycleType = τ.cycleFactorsFinset.card := by
    rw [Equiv.Perm.cycleType_def, Multiset.card_map]
    rfl
  rw [h2, smul_eq_mul] at h1
  have h3 := card_le_univ τ.support
  omega

lemma neg_one_pow_iff (k : ℕ) : ((-1 : ℤˣ)^k = -1) ↔ k % 2 = 1 := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow]
    have := Nat.even_iff.1 h
    constructor
    · intro h'; exact absurd h' (by decide)
    · omega
  · rw [h.neg_one_pow]
    have := Nat.odd_iff.1 h
    simp [this]

theorem upper (n : ℕ) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let V := Fin n
    let Cell := V × V
    let Port := Option Cell
    let q := n/2
    let unsigned := fun (P : Finset Cell) (F : Finset (Finset Cell)) =>
      (∀ X ∈ F, ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j) ∧
      ∀ X ∈ F, ∀ Y ∈ F,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F
    let lifts := fun (F : Finset (Finset Cell)) (Q : Finset Port) (r : Nat) =>
      ∃ G : Fin r → Finset (Finset Port),
        (∀ Z : Finset Port, (∃ a, Z ∈ G a) ↔
          ∃ (X : Finset Cell) (σ : Equiv.Perm V), X ∈ F ∧
            (∀ i j, (i,j) ∈ X ↔ σ i = j) ∧
            (∀ i j, some (i,j) ∈ Z ↔ (i,j) ∈ X) ∧
            (none ∈ Z ↔ Equiv.Perm.sign σ = -1)) ∧
        ∀ a, ∀ X ∈ G a, ∀ Y ∈ G a,
          (((X ∩ Y) \ Q) ∪ ((X ∪ Y) ∩ Q)) ∈ G a ∧
          (((X ∪ Y) \ Q) ∪ ((X ∩ Y) ∩ Q)) ∈ G a
    ∀ P F, unsigned P F → ∀ Q : Finset Port,
      (∀ e : Cell, some e ∈ Q ↔ e ∈ P) →
      ∃ r : Nat, r ≤ (q+1) * 2^((q+3)/2) ∧ lifts F Q r := by
  intro V Cell Port q unsigned lifts P F hun Q hQ
  obtain ⟨hperm, hclo⟩ := hun
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨0, Nat.zero_le _, fun _ => ∅, fun Z => ?_, fun a => a.elim0⟩
    constructor
    · rintro ⟨a, _⟩
      exact a.elim0
    · rintro ⟨X, σ, hX, _⟩
      rw [hF] at hX
      simp at hX
  -- flipped coordinates
  let fl : Finset Cell → Cell → Prop := fun X x => ¬ (x ∈ X ↔ x ∈ P)
  let mt : Finset Cell → Finset Cell → Finset Cell := fun X Y =>
    ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)
  let jn : Finset Cell → Finset Cell → Finset Cell := fun X Y =>
    ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)
  have hclo' : ∀ X ∈ F, ∀ Y ∈ F, mt X Y ∈ F ∧ jn X Y ∈ F := by
    intro X hX Y hY
    simp only [mt, jn]
    convert hclo X hX Y hY
  have flm : ∀ X Y x, fl (mt X Y) x ↔ (fl X x ∧ fl Y x) := by
    intro X Y x
    simp only [fl, mt, mem_union, mem_sdiff, mem_inter]
    by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> by_cases h3 : x ∈ P <;> simp [h1, h2, h3]
  have flj : ∀ X Y x, fl (jn X Y) x ↔ (fl X x ∨ fl Y x) := by
    intro X Y x
    simp only [fl, jn, mem_union, mem_sdiff, mem_inter]
    by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> by_cases h3 : x ∈ P <;> simp [h1, h2, h3]
  let D : Finset (Finset Cell) := F.image (fun X => univ.filter (fun x => fl X x))
  have hDne : D.Nonempty := hF.image _
  obtain ⟨m0, hm0, hbot⟩ := exists_bot D hDne (by
    intro A hA B hB
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hA
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hB
    refine mem_image.2 ⟨mt X Y, (hclo' X hX Y hY).1, ?_⟩
    ext x
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    exact flm X Y x)
  obtain ⟨m1, hm1, htop⟩ := exists_top D hDne (by
    intro A hA B hB
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hA
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hB
    refine mem_image.2 ⟨jn X Y, (hclo' X hX Y hY).2, ?_⟩
    ext x
    simp only [mem_union, mem_filter, mem_univ, true_and]
    exact flj X Y x)
  obtain ⟨X0, hX0, e0⟩ := mem_image.1 hm0
  obtain ⟨X1, hX1, e1⟩ := mem_image.1 hm1
  have lo : ∀ X ∈ F, ∀ x, fl X0 x → fl X x := by
    intro X hX x h
    have := hbot _ (mem_image_of_mem (fun X => univ.filter (fun x => fl X x)) hX)
    rw [← e0] at this
    have := this (mem_filter.2 ⟨mem_univ x, h⟩)
    exact (mem_filter.1 this).2
  have hi : ∀ X ∈ F, ∀ x, fl X x → fl X1 x := by
    intro X hX x h
    have := htop _ (mem_image_of_mem (fun X => univ.filter (fun x => fl X x)) hX)
    rw [← e1] at this
    have := this (mem_filter.2 ⟨mem_univ x, h⟩)
    exact (mem_filter.1 this).2
  have hs : ∀ X : Finset Cell, ∃ σ : Equiv.Perm V, X ∈ F → ∀ i j, (i,j) ∈ X ↔ σ i = j := by
    intro X
    by_cases h : X ∈ F
    · obtain ⟨σ, hσ⟩ := hperm X h
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose sg hsg using hs
  have mem_sg : ∀ X ∈ F, ∀ i, (i, sg X i) ∈ X := fun X hX i => (hsg X hX i _).2 rfl
  have two : ∀ X ∈ F, ∀ i, sg X i = sg X0 i ∨ sg X i = sg X1 i := by
    intro X hX i
    have hm := mem_sg X hX i
    have : (i, sg X i) ∈ X0 ∨ (i, sg X i) ∈ X1 := by
      by_contra hn
      rw [not_or] at hn
      have a := lo X hX (i, sg X i)
      have b := hi X hX (i, sg X i)
      simp only [fl, hn.1, hn.2, hm] at a b
      by_cases hp : (i, sg X i) ∈ P
      · simp [hp] at a b
      · simp [hp] at a b
    rcases this with h | h
    · exact Or.inl ((hsg X0 hX0 _ _).1 h).symm
    · exact Or.inr ((hsg X1 hX1 _ _).1 h).symm
  let τ : Equiv.Perm V := (sg X0)⁻¹ * sg X1
  let ρ : Finset Cell → Equiv.Perm V := fun X => (sg X0)⁻¹ * sg X
  have sg_eq : ∀ X, sg X = sg X0 * ρ X := fun X => (mul_inv_cancel_left _ _).symm
  have inv_app : ∀ i, (sg X0)⁻¹ (sg X0 i) = i := fun i => (sg X0).symm_apply_apply i
  have hρ : ∀ X ∈ F, ∀ i, ρ X i = i ∨ ρ X i = τ i := by
    intro X hX i
    rcases two X hX i with h | h
    · left
      show (sg X0)⁻¹ (sg X i) = i
      rw [h, inv_app]
    · right
      show (sg X0)⁻¹ (sg X i) = (sg X0)⁻¹ (sg X1 i)
      rw [h]
  let T := τ.cycleFactorsFinset
  have hrep : ∀ c : T, ∃ i, i ∈ (c : Equiv.Perm V).support := fun c =>
    (Equiv.Perm.mem_cycleFactorsFinset_iff.1 c.2).1.nonempty_support
  choose rep hrepm using hrep
  let xc : T → Cell := fun c => (rep c, sg X1 (rep c))
  have hxne : ∀ c : T, sg X1 (rep c) ≠ sg X0 (rep c) := by
    intro c h
    have h2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 c.2).2 _ (hrepm c)
    apply Equiv.Perm.mem_support.1 (hrepm c)
    rw [h2]
    show (sg X0)⁻¹ (sg X1 (rep c)) = rep c
    rw [h, inv_app]
  have hx0 : ∀ c, xc c ∉ X0 := by
    intro c h
    exact hxne c ((hsg X0 hX0 _ _).1 h).symm
  have hxP : ∀ c, xc c ∉ P := by
    intro c hp
    have h1 : xc c ∈ X1 := mem_sg X1 hX1 _
    have a : fl X0 (xc c) := by simp [fl, hx0 c, hp]
    have b := hi X0 hX0 _ a
    simp [fl, h1, hp] at b
  let B : Finset Cell → T → Prop := fun X c => fl X (xc c)
  have hB : ∀ X ∈ F, ∀ c : T, B X c ↔ (c : Equiv.Perm V) ∈ (ρ X).cycleFactorsFinset := by
    intro X hX c
    have h1 : B X c ↔ xc c ∈ X := by simp [B, fl, hxP c]
    have h2 : xc c ∈ X ↔ ρ X (rep c) = τ (rep c) := by
      rw [show xc c = (rep c, sg X1 (rep c)) from rfl, hsg X hX]
      show _ ↔ (sg X0)⁻¹ (sg X (rep c)) = (sg X0)⁻¹ (sg X1 (rep c))
      exact ((sg X0)⁻¹.injective.eq_iff).symm
    rw [h1, h2]
    constructor
    · intro h
      exact mem_cf (ρ X) τ (hρ X hX) c c.2 _ (hrepm c) h
    · intro h
      rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.1 h).2 _ (hrepm c),
        (Equiv.Perm.mem_cycleFactorsFinset_iff.1 c.2).2 _ (hrepm c)]
  have Binj : ∀ X ∈ F, ∀ Y ∈ F, (∀ c, B X c ↔ B Y c) → X = Y := by
    intro X hX Y hY h
    have hcf : (ρ X).cycleFactorsFinset = (ρ Y).cycleFactorsFinset := by
      ext c
      constructor
      · intro hc
        have hcT := cf_sub _ _ (hρ X hX) hc
        exact (hB Y hY ⟨c, hcT⟩).1 ((h _).1 ((hB X hX ⟨c, hcT⟩).2 hc))
      · intro hc
        have hcT := cf_sub _ _ (hρ Y hY) hc
        exact (hB X hX ⟨c, hcT⟩).1 ((h _).2 ((hB Y hY ⟨c, hcT⟩).2 hc))
    have hrr : ρ X = ρ Y := Equiv.Perm.cycleFactorsFinset_injective hcf
    have hss : sg X = sg Y := by rw [sg_eq X, sg_eq Y, hrr]
    ext ⟨i, j⟩
    rw [hsg X hX, hsg Y hY, hss]
  -- sizes
  have hTq : T.card ≤ q := by
    have h := two_cf τ
    have e : Fintype.card V = n := Fintype.card_fin n
    show τ.cycleFactorsFinset.card ≤ n/2
    omega
  have hFq : F.card ≤ 2^q := by
    have h1 : F.card ≤ (univ : Finset T).powerset.card := by
      refine card_le_card_of_injOn (fun X => univ.filter (fun c => B X c))
        (fun X _ => mem_powerset.2 (subset_univ _)) ?_
      intro X hX Y hY e
      refine Binj X hX Y hY (fun c => ?_)
      have := Finset.ext_iff.1 e c
      simpa using this
    rw [card_powerset, card_univ, Fintype.card_coe] at h1
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) hTq)
  let K : Finset T := univ.filter (fun c => Equiv.Perm.sign (c : Equiv.Perm V) = -1)
  have hKq : K.card ≤ q := by
    refine le_trans (card_le_univ _) ?_
    rw [Fintype.card_coe]
    exact hTq
  let a := (K.card+3)/2
  have haq : a ≤ (q+3)/2 := Nat.div_le_div_right (by omega)
  obtain ⟨emb⟩ : Nonempty ((K ⊕ Bool) ↪ (Fin a × Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin, a]
    omega
  let neg : Finset Cell → Prop := fun X => Equiv.Perm.sign (sg X) = -1
  let tg : Finset Cell → Prop := fun X => ¬ (neg X ↔ none ∈ Q)
  let eps : Prop := ¬ (Equiv.Perm.sign (sg X0) = -1 ↔ none ∈ Q)
  let KB : Finset Cell → Finset K := fun X => univ.filter (fun c => B X c.1)
  have hsign : ∀ X ∈ F, Equiv.Perm.sign (sg X)
      = Equiv.Perm.sign (sg X0) * (-1)^(KB X).card := by
    intro X hX
    rw [sg_eq X, map_mul, sign_prod (ρ X)]
    congr 2
    symm
    refine card_bij (fun c _ => ((c.1 : T) : Equiv.Perm V)) ?_ ?_ ?_
    · intro c hc
      have h1 : B X c.1 := (mem_filter.1 hc).2
      have h2 := (mem_filter.1 c.2).2
      exact mem_filter.2 ⟨(hB X hX _).1 h1, h2⟩
    · intro c _ c' _ e
      exact Subtype.ext (Subtype.ext e)
    · intro c hc
      rw [mem_filter] at hc
      have hcT := cf_sub _ _ (hρ X hX) hc.1
      have hcK : (⟨c, hcT⟩ : T) ∈ K := mem_filter.2 ⟨mem_univ _, hc.2⟩
      exact ⟨⟨⟨c, hcT⟩, hcK⟩, mem_filter.2 ⟨mem_univ _, (hB X hX _).2 hc.1⟩, rfl⟩
  let word : Finset Cell → Finset (Fin a × Bool) := fun X =>
    (KB X).image (fun c => emb (Sum.inl c))
      ∪ ({emb (Sum.inr false)} : Finset _).filter (fun _ => tg X)
      ∪ ({emb (Sum.inr true)} : Finset _).filter (fun _ => eps)
  have mword : ∀ X z, z ∈ word X ↔ ((∃ c, B X (c : K).1 ∧ emb (Sum.inl c) = z)
      ∨ (z = emb (Sum.inr false) ∧ tg X) ∨ (z = emb (Sum.inr true) ∧ eps)) := by
    intro X z
    simp only [word, KB, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_singleton,
      or_assoc]
  have mtag : ∀ X, emb (Sum.inr false) ∈ word X ↔ tg X := by
    intro X
    rw [mword]
    simp [emb.injective.eq_iff]
  have heven : ∀ X ∈ F, Even (word X).card := by
    intro X hX
    have c1 : (word X).card = (KB X).card + (if tg X then 1 else 0) + (if eps then 1 else 0) := by
      simp only [word]
      rw [card_union_of_disjoint, card_union_of_disjoint,
        card_image_of_injective (KB X) (f := fun c => emb (Sum.inl c))
          (fun _ _ h => Sum.inl_injective (emb.injective h)),
        filter_singleton, filter_singleton]
      · congr 1
        · congr 1
          split <;> simp
        · split <;> simp
      · rw [disjoint_left]
        intro z hz hz'
        obtain ⟨c, _, rfl⟩ := mem_image.1 hz
        rw [mem_filter, mem_singleton] at hz'
        simpa using emb.injective hz'.1
      · rw [disjoint_left]
        intro z hz hz'
        rw [mem_filter, mem_singleton] at hz'
        rcases mem_union.1 hz with h | h
        · obtain ⟨c, _, rfl⟩ := mem_image.1 h
          simpa using emb.injective hz'.1
        · rw [mem_filter, mem_singleton] at h
          rw [h.1] at hz'
          simpa using emb.injective hz'.1
    have key : tg X ↔ ¬ (eps ↔ (KB X).card % 2 = 1) := by
      have hn : neg X ↔ ¬ (Equiv.Perm.sign (sg X0) = -1 ↔ (KB X).card % 2 = 1) := by
        show Equiv.Perm.sign (sg X) = -1 ↔ _
        rw [hsign X hX, ← neg_one_pow_iff (KB X).card]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (sg X0)) with h | h <;>
          rcases Int.units_eq_one_or ((-1 : ℤˣ)^(KB X).card) with h' | h' <;>
          rw [h, h'] <;> decide
      simp only [tg, eps]
      rw [hn]
      by_cases u : Equiv.Perm.sign (sg X0) = -1 <;> by_cases v : none ∈ Q <;>
        by_cases w : (KB X).card % 2 = 1 <;> simp [u, v, w]
    rw [c1, Nat.even_iff]
    by_cases he : eps <;> by_cases hk : (KB X).card % 2 = 1
    · have : ¬ tg X := by rw [key]; simp [he, hk]
      rw [if_neg this, if_pos he]; omega
    · have : tg X := by rw [key]; simp [he, hk]
      rw [if_pos this, if_pos he]; omega
    · have : tg X := by rw [key]; simp [he, hk]
      rw [if_pos this, if_neg he]; omega
    · have : ¬ tg X := by rw [key]; simp [he, hk]
      rw [if_neg this, if_neg he]; omega
  obtain ⟨f, hf⟩ := cover (q := q) (F.image word)
    (fun w hw => by
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hw
      exact heven X hX)
    (card_image_le.trans hFq)
  let Z : Finset Cell → Finset Port := fun X =>
    X.image some ∪ ({none} : Finset Port).filter (fun _ => neg X)
  have Zsome : ∀ X e, some e ∈ Z X ↔ e ∈ X := by
    intro X e
    simp only [Z, mem_union, mem_image, mem_filter, mem_singleton]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨h, _⟩)
      · exact Option.some.inj h ▸ hy
      · exact absurd h (Option.some_ne_none _)
    · intro h
      exact Or.inl ⟨e, h, rfl⟩
  have Znone : ∀ X, none ∈ Z X ↔ neg X := by
    intro X
    simp only [Z, mem_union, mem_image, mem_filter, mem_singleton]
    constructor
    · rintro (⟨y, _, h⟩ | ⟨_, h⟩)
      · exact absurd h (Option.some_ne_none _)
      · exact h
    · intro h
      exact Or.inr ⟨trivial, h⟩
  have sg_uniq : ∀ X ∈ F, ∀ σ : Equiv.Perm V, (∀ i j, (i,j) ∈ X ↔ σ i = j) → σ = sg X := by
    intro X hX σ h
    ext1 i
    exact (h i _).1 (mem_sg X hX i)
  classical
  refine ⟨(q+1) * 2^a, Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) haq),
    fun s => (F.filter (fun X => Resp (f s) (word X))).image Z, fun W => ?_, ?_⟩
  · constructor
    · rintro ⟨s, hW⟩
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hW
      have hXF := (mem_filter.1 hX).1
      refine ⟨X, sg X, hXF, hsg X hXF, fun i j => Zsome X (i,j), ?_⟩
      rw [Znone]
      simp only [neg]
      convert Iff.rfl
    · rintro ⟨X, σ, hX, hσ, hc, hn⟩
      obtain ⟨s, hs⟩ := hf _ (mem_image_of_mem word hX)
      refine ⟨s, mem_image.2 ⟨X, mem_filter.2 ⟨hX, hs⟩, ?_⟩⟩
      ext p
      cases p with
      | none =>
        rw [Znone, hn]
        simp only [neg]
        rw [sg_uniq X hX σ hσ]
        convert Iff.rfl
      | some e =>
        rw [Zsome]
        exact (hc e.1 e.2).symm
  · intro s A hA C hC
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hA
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hC
    rw [mem_filter] at hX hY
    have hM : mt X Y ∈ F := (hclo' X hX.1 Y hY.1).1
    have hJ : jn X Y ∈ F := (hclo' X hX.1 Y hY.1).2
    have bits : ∀ (M : Finset Cell) (op : Prop → Prop → Prop),
        (∀ x, fl M x ↔ op (fl X x) (fl Y x)) → (op eps eps ↔ eps) →
        (¬ op False False) → ∀ z, z ≠ emb (Sum.inr false) →
        (z ∈ word M ↔ op (z ∈ word X) (z ∈ word Y)) := by
      intro M op hfl hee hff z hz
      by_cases h1 : ∃ c : K, emb (Sum.inl c) = z
      · obtain ⟨c, rfl⟩ := h1
        have : ∀ N, emb (Sum.inl c) ∈ word N ↔ B N c.1 := by
          intro N
          rw [mword]
          simp [emb.injective.eq_iff]
        rw [this, this, this]
        exact hfl _
      · by_cases h2 : z = emb (Sum.inr true)
        · have : ∀ N, z ∈ word N ↔ eps := by
            intro N
            rw [h2, mword]
            simp [emb.injective.eq_iff]
          rw [this, this, this]
          exact hee.symm
        · have : ∀ N, ¬ z ∈ word N := by
            intro N h
            rw [mword] at h
            rcases h with ⟨c, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact h1 ⟨c, h⟩
            · exact hz h
            · exact h2 h
          rw [propext (iff_false_intro (this M)), propext (iff_false_intro (this X)),
            propext (iff_false_intro (this Y))]
          exact (iff_false_intro hff).symm
    have hm := tag_op (f s) (word X) (word Y) (word (mt X Y)) (emb (Sum.inr false)) And
      (fun _ _ _ _ h h' => and_congr h h')
      (bits _ And (flm X Y) (and_self_iff) (by simp)) hX.2 hY.2 (heven _ hM)
    have hj := tag_op (f s) (word X) (word Y) (word (jn X Y)) (emb (Sum.inr false)) Or
      (fun _ _ _ _ h h' => or_congr h h')
      (bits _ Or (flj X Y) (or_self_iff) (by simp)) hX.2 hY.2 (heven _ hJ)
    rw [mtag, mtag, mtag] at hm hj
    have em : Z (mt X Y) = ((Z X ∩ Z Y) \ Q) ∪ ((Z X ∪ Z Y) ∩ Q) := by
      ext p
      simp only [mem_union, mem_sdiff, mem_inter]
      cases p with
      | none =>
        rw [Znone, Znone, Znone]
        have h := hm.2
        simp only [tg] at h
        by_cases u : neg X <;> by_cases v : neg Y <;> by_cases w : none ∈ Q <;>
          by_cases z : neg (mt X Y) <;> simp [u, v, w, z] at h ⊢
      | some e =>
        rw [Zsome, Zsome, Zsome, hQ]
        simp only [mt, mem_union, mem_sdiff, mem_inter]
    have ej : Z (jn X Y) = ((Z X ∪ Z Y) \ Q) ∪ ((Z X ∩ Z Y) ∩ Q) := by
      ext p
      simp only [mem_union, mem_sdiff, mem_inter]
      cases p with
      | none =>
        rw [Znone, Znone, Znone]
        have h := hj.2
        simp only [tg] at h
        by_cases u : neg X <;> by_cases v : neg Y <;> by_cases w : none ∈ Q <;>
          by_cases z : neg (jn X Y) <;> simp [u, v, w, z] at h ⊢
      | some e =>
        rw [Zsome, Zsome, Zsome, hQ]
        simp only [jn, mem_union, mem_sdiff, mem_inter]
    refine ⟨mem_image.2 ⟨_, mem_filter.2 ⟨hM, hm.1⟩, ?_⟩,
      mem_image.2 ⟨_, mem_filter.2 ⟨hJ, hj.1⟩, ?_⟩⟩
    · convert em
    · convert ej

/-- product of the disjoint swaps chosen by S -/
def sw (n : ℕ) (S : Finset (Fin (n/2))) (x : Fin n) : Fin n :=
  if h : ∃ i ∈ S, i.val = x.val/2 then
    ⟨2*(x.val/2) + (1 - x.val % 2), by
      obtain ⟨i, _, hi⟩ := h
      have := i.isLt
      omega⟩
  else x

def hit (n : ℕ) (S : Finset (Fin (n/2))) (x : Fin n) : Prop := ∃ i ∈ S, i.val = x.val/2

lemma sw_pos {n S x} (h : hit n S x) : (sw n S x).val = 2*(x.val/2) + (1 - x.val % 2) := by
  unfold hit at h
  simp only [sw, dif_pos h]

lemma sw_neg {n S x} (h : ¬ hit n S x) : sw n S x = x := by
  unfold hit at h
  simp only [sw, dif_neg h]

lemma sw_ne {n S x} (h : hit n S x) : sw n S x ≠ x := by
  intro e
  have := sw_pos h
  rw [e] at this
  omega

lemma sw_invol (n : ℕ) (S : Finset (Fin (n/2))) : Function.Involutive (sw n S) := by
  intro x
  by_cases h : hit n S x
  · have h1 := sw_pos h
    have h2 : hit n S (sw n S x) := by
      obtain ⟨i, hi, e⟩ := h
      exact ⟨i, hi, by omega⟩
    apply Fin.ext
    rw [sw_pos h2, h1]
    omega
  · rw [sw_neg h, sw_neg h]

def sp (n : ℕ) (S : Finset (Fin (n/2))) : Equiv.Perm (Fin n) := (sw_invol n S).toPerm

lemma sp_apply (n : ℕ) (S : Finset (Fin (n/2))) (x : Fin n) : sp n S x = sw n S x := rfl

def lft (n : ℕ) (i : Fin (n/2)) : Fin n := ⟨2*i.val, by have := i.isLt; omega⟩
def rgt (n : ℕ) (i : Fin (n/2)) : Fin n := ⟨2*i.val+1, by have := i.isLt; omega⟩

lemma hit_lft (n : ℕ) (S : Finset (Fin (n/2))) (i : Fin (n/2)) : hit n S (lft n i) ↔ i ∈ S := by
  constructor
  · rintro ⟨j, hj, e⟩
    have : j = i := Fin.ext (by simp [lft] at e; omega)
    rwa [this] at hj
  · intro h
    exact ⟨i, h, by simp [lft]⟩

lemma sw_lft (n : ℕ) (S : Finset (Fin (n/2))) (i : Fin (n/2)) :
    sw n S (lft n i) = rgt n i ↔ i ∈ S := by
  rw [← hit_lft n S i]
  constructor
  · intro h
    by_contra hn
    rw [sw_neg hn] at h
    have := congrArg Fin.val h
    simp [lft, rgt] at this
  · intro h
    apply Fin.ext
    rw [sw_pos h]
    simp [lft, rgt]

lemma sp_sign (n : ℕ) (S : Finset (Fin (n/2))) : Equiv.Perm.sign (sp n S) = (-1)^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have : sp n ∅ = 1 := by
      ext1 x
      rw [sp_apply, sw_neg (by simp [hit])]
      rfl
    simp [this]
  | insert i S hi ih =>
    have e : sp n (insert i S) = Equiv.swap (lft n i) (rgt n i) * sp n S := by
      ext1 x
      rw [Equiv.Perm.mul_apply, sp_apply, sp_apply]
      by_cases hx : x.val/2 = i.val
      · have h1 : ¬ hit n S x := by
          rintro ⟨j, hj, e⟩
          have : j = i := Fin.ext (by omega)
          exact hi (this ▸ hj)
        have h2 : hit n (insert i S) x := ⟨i, mem_insert_self _ _, hx.symm⟩
        rw [sw_neg h1]
        have h3 := sw_pos h2
        rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm
        · have : x = lft n i := Fin.ext (by simp [lft]; omega)
          have e2 : sw n (insert i S) x = rgt n i := Fin.ext (by rw [h3]; simp [rgt]; omega)
          rw [e2, this, Equiv.swap_apply_left]
        · have : x = rgt n i := Fin.ext (by simp [rgt]; omega)
          have e2 : sw n (insert i S) x = lft n i := Fin.ext (by rw [h3]; simp [lft]; omega)
          rw [e2, this, Equiv.swap_apply_right]
      · have h1 : hit n (insert i S) x ↔ hit n S x := by
          constructor
          · rintro ⟨j, hj, e⟩
            rcases mem_insert.1 hj with rfl | hj
            · exact absurd e.symm hx
            · exact ⟨j, hj, e⟩
          · rintro ⟨j, hj, e⟩
            exact ⟨j, mem_insert_of_mem hj, e⟩
        have e1 : sw n (insert i S) x = sw n S x := by
          by_cases h : hit n S x
          · apply Fin.ext
            rw [sw_pos h, sw_pos (h1.2 h)]
          · rw [sw_neg h, sw_neg (mt h1.1 h)]
        have hv : (sw n S x).val/2 = x.val/2 := by
          by_cases h : hit n S x
          · rw [sw_pos h]; omega
          · rw [sw_neg h]
        rw [e1, Equiv.swap_apply_of_ne_of_ne]
        · intro h
          have := congrArg Fin.val h
          simp [lft] at this
          omega
        · intro h
          have := congrArg Fin.val h
          simp [rgt] at this
          omega
    have hne : lft n i ≠ rgt n i := by
      intro h
      have := congrArg Fin.val h
      simp [lft, rgt] at this
    rw [e, map_mul, Equiv.Perm.sign_swap hne, ih, card_insert_of_notMem hi, pow_succ']

lemma sw_meet (n : ℕ) (S T : Finset (Fin (n/2))) (x y : Fin n) :
    (x ≠ y → (sw n (S ∩ T) x = y ↔ sw n S x = y ∧ sw n T x = y)) ∧
    (x = y → (sw n (S ∩ T) x = y ↔ sw n S x = y ∨ sw n T x = y)) ∧
    (x ≠ y → (sw n (S ∪ T) x = y ↔ sw n S x = y ∨ sw n T x = y)) ∧
    (x = y → (sw n (S ∪ T) x = y ↔ sw n S x = y ∧ sw n T x = y)) := by
  have hi : hit n (S ∩ T) x ↔ hit n S x ∧ hit n T x := by
    constructor
    · rintro ⟨i, h, e⟩
      rw [mem_inter] at h
      exact ⟨⟨i, h.1, e⟩, ⟨i, h.2, e⟩⟩
    · rintro ⟨⟨i, h, e⟩, ⟨j, h', e'⟩⟩
      have : i = j := Fin.ext (by omega)
      exact ⟨i, mem_inter.2 ⟨h, this ▸ h'⟩, e⟩
  have hu : hit n (S ∪ T) x ↔ hit n S x ∨ hit n T x := by
    constructor
    · rintro ⟨i, h, e⟩
      rcases mem_union.1 h with h | h
      · exact Or.inl ⟨i, h, e⟩
      · exact Or.inr ⟨i, h, e⟩
    · rintro (⟨i, h, e⟩ | ⟨i, h, e⟩)
      · exact ⟨i, mem_union_left _ h, e⟩
      · exact ⟨i, mem_union_right _ h, e⟩
  have val : ∀ R, hit n R x → ∀ R', hit n R' x → sw n R x = sw n R' x := by
    intro R h R' h'
    apply Fin.ext
    rw [sw_pos h, sw_pos h']
  by_cases hS : hit n S x <;> by_cases hT : hit n T x
  · have a : hit n (S ∩ T) x := hi.2 ⟨hS, hT⟩
    have b : hit n (S ∪ T) x := hu.2 (Or.inl hS)
    rw [val _ a S hS, val _ b S hS, val T hT S hS]
    simp
  · have a : ¬ hit n (S ∩ T) x := fun h => hT (hi.1 h).2
    have b : hit n (S ∪ T) x := hu.2 (Or.inl hS)
    rw [sw_neg a, sw_neg hT, val _ b S hS]
    have := sw_ne hS
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact ⟨fun e => absurd e h, fun e => e.2⟩
    · exact ⟨fun e => Or.inr e, fun _ => h⟩
    · exact ⟨fun e => Or.inl e, fun e => e.resolve_right h⟩
    · subst h
      exact ⟨fun e => absurd e this, fun e => absurd e.1 this⟩
  · have a : ¬ hit n (S ∩ T) x := fun h => hS (hi.1 h).1
    have b : hit n (S ∪ T) x := hu.2 (Or.inr hT)
    rw [sw_neg a, sw_neg hS, val _ b T hT]
    have := sw_ne hT
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact ⟨fun e => absurd e h, fun e => e.1⟩
    · exact ⟨fun e => Or.inl e, fun _ => h⟩
    · exact ⟨fun e => Or.inr e, fun e => e.resolve_left h⟩
    · subst h
      exact ⟨fun e => absurd e this, fun e => absurd e.2 this⟩
  · have a : ¬ hit n (S ∩ T) x := fun h => hS (hi.1 h).1
    have b : ¬ hit n (S ∪ T) x := fun h => (hu.1 h).elim hS hT
    rw [sw_neg a, sw_neg b, sw_neg hS, sw_neg hT]
    simp

theorem lower (n : ℕ) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let V := Fin n
    let Cell := V × V
    let Port := Option Cell
    let q := n/2
    let unsigned := fun (P : Finset Cell) (F : Finset (Finset Cell)) =>
      (∀ X ∈ F, ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j) ∧
      ∀ X ∈ F, ∀ Y ∈ F,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F
    let lifts := fun (F : Finset (Finset Cell)) (Q : Finset Port) (r : Nat) =>
      ∃ G : Fin r → Finset (Finset Port),
        (∀ Z : Finset Port, (∃ a, Z ∈ G a) ↔
          ∃ (X : Finset Cell) (σ : Equiv.Perm V), X ∈ F ∧
            (∀ i j, (i,j) ∈ X ↔ σ i = j) ∧
            (∀ i j, some (i,j) ∈ Z ↔ (i,j) ∈ X) ∧
            (none ∈ Z ↔ Equiv.Perm.sign σ = -1)) ∧
        ∀ a, ∀ X ∈ G a, ∀ Y ∈ G a,
          (((X ∩ Y) \ Q) ∪ ((X ∪ Y) ∩ Q)) ∈ G a ∧
          (((X ∪ Y) \ Q) ∪ ((X ∩ Y) ∩ Q)) ∈ G a
    ∃ (P : Finset Cell) (F : Finset (Finset Cell)), unsigned P F ∧ F.card = 2^q ∧
      ∀ (Q : Finset Port) (r : Nat), lifts F Q r → 2^(q/2) ≤ r := by
  intro V Cell Port q unsigned lifts
  let X : Finset (Fin q) → Finset Cell := fun S => univ.filter (fun c => sw n S c.1 = c.2)
  have mX : ∀ S i j, (i,j) ∈ X S ↔ sp n S i = j := by
    intro S i j
    simp [X, sp_apply]
  let P : Finset Cell := univ.filter (fun c => c.1 = c.2)
  let F : Finset (Finset Cell) := (univ : Finset (Fin q)).powerset.image X
  have mF : ∀ S, X S ∈ F := fun S => mem_image_of_mem _ (mem_powerset.2 (subset_univ _))
  have Xinj : Function.Injective X := by
    intro S T e
    ext i
    have h : ∀ R : Finset (Fin q), (lft n i, rgt n i) ∈ X R ↔ i ∈ R := by
      intro R
      rw [mX, sp_apply]
      exact sw_lft n R i
    rw [← h S, ← h T, e]
  refine ⟨P, F, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro A hA
    obtain ⟨S, _, rfl⟩ := mem_image.1 hA
    exact ⟨sp n S, mX S⟩
  · intro A hA C hC
    obtain ⟨S, _, rfl⟩ := mem_image.1 hA
    obtain ⟨T, _, rfl⟩ := mem_image.1 hC
    have em : X (S ∩ T) = ((X S ∩ X T) \ P) ∪ ((X S ∪ X T) ∩ P) := by
      ext ⟨x, y⟩
      have h := sw_meet n S T x y
      simp only [X, P, mem_union, mem_sdiff, mem_inter, mem_filter, mem_univ, true_and]
      by_cases e : x = y
      · rw [h.2.1 e]
        simp only [e, not_true_eq_false, and_false, false_or, and_true]
      · rw [h.1 e]
        simp only [e, not_false_eq_true, and_true, and_false, or_false]
    have ej : X (S ∪ T) = ((X S ∪ X T) \ P) ∪ ((X S ∩ X T) ∩ P) := by
      ext ⟨x, y⟩
      have h := sw_meet n S T x y
      simp only [X, P, mem_union, mem_sdiff, mem_inter, mem_filter, mem_univ, true_and]
      by_cases e : x = y
      · rw [h.2.2.2 e]
        simp only [e, not_true_eq_false, and_false, false_or, and_true]
      · rw [h.2.2.1 e]
        simp only [e, not_false_eq_true, and_true, and_false, or_false]
    have h1 := mF (S ∩ T)
    have h2 := mF (S ∪ T)
    rw [em] at h1
    rw [ej] at h2
    exact ⟨by convert h1, by convert h2⟩
  · rw [card_image_of_injective _ Xinj, card_powerset, card_univ, Fintype.card_fin]
  · intro Q r hl
    obtain ⟨G, hG, hclo⟩ := hl
    let port : Option (Fin q) → Port := fun o => o.map (fun i => (lft n i, rgt n i))
    let pr : Finset Port → Finset (Option (Fin q)) := fun Z =>
      univ.filter (fun o => ¬ (port o ∈ Z ↔ port o ∈ Q))
    let D : Fin r → Finset (Finset (Option (Fin q))) := fun a => (G a).image pr
    have shape : ∀ a, ∀ Z ∈ G a, ∃ S : Finset (Fin q),
        (∀ i, port (some i) ∈ Z ↔ i ∈ S) ∧ (port none ∈ Z ↔ S.card % 2 = 1) := by
      intro a Z hZ
      obtain ⟨A, σ, hA, hσ, hc, hn⟩ := (hG Z).1 ⟨a, hZ⟩
      obtain ⟨S, _, rfl⟩ := mem_image.1 hA
      have es : σ = sp n S := by
        ext1 i
        exact (hσ i _).1 ((mX S i _).2 rfl)
      refine ⟨S, fun i => ?_, ?_⟩
      · show some (lft n i, rgt n i) ∈ Z ↔ _
        rw [hc, mX, sp_apply]
        exact sw_lft n S i
      · show none ∈ Z ↔ _
        rw [hn, es, ← neg_one_pow_iff, ← sp_sign n S]
        convert Iff.rfl
    have small : ∀ a, (D a).card ≤ 2^((q+1)/2) := by
      intro a
      have h := few (D a) ?_ ?_ ?_
      · simpa using h
      · intro A hA C hC
        obtain ⟨Y, hY, rfl⟩ := mem_image.1 hA
        obtain ⟨W, hW, rfl⟩ := mem_image.1 hC
        refine mem_image.2 ⟨_, (hclo a Y hY W hW).1, ?_⟩
        ext o
        simp only [pr, mem_inter, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
        by_cases h1 : port o ∈ Y <;> by_cases h2 : port o ∈ W <;> by_cases h3 : port o ∈ Q <;>
          simp [h1, h2, h3]
      · intro A hA C hC
        obtain ⟨Y, hY, rfl⟩ := mem_image.1 hA
        obtain ⟨W, hW, rfl⟩ := mem_image.1 hC
        refine mem_image.2 ⟨_, (hclo a Y hY W hW).2, ?_⟩
        ext o
        simp only [pr, mem_inter, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
        by_cases h1 : port o ∈ Y <;> by_cases h2 : port o ∈ W <;> by_cases h3 : port o ∈ Q <;>
          simp [h1, h2, h3]
      · intro A hA C hC x hxC hxA hsub
        by_contra hno
        push Not at hno
        obtain ⟨Y, hY, rfl⟩ := mem_image.1 hA
        obtain ⟨W, hW, rfl⟩ := mem_image.1 hC
        obtain ⟨S, hS, hSn⟩ := shape a Y hY
        obtain ⟨T, hT, hTn⟩ := shape a W hW
        have diff : ∀ o, ¬ (port o ∈ Y ↔ port o ∈ W) ↔ o = x := by
          intro o
          have m : ∀ Z : Finset Port, o ∈ pr Z ↔ ¬ (port o ∈ Z ↔ port o ∈ Q) := by
            intro Z
            simp [pr]
          have d1 : ¬ (port o ∈ Y ↔ port o ∈ W) ↔ ¬ (o ∈ pr Y ↔ o ∈ pr W) := by
            rw [m, m]
            by_cases h1 : port o ∈ Y <;> by_cases h2 : port o ∈ W <;>
              by_cases h3 : port o ∈ Q <;> simp [h1, h2, h3]
          rw [d1]
          constructor
          · intro h
            by_contra hox
            apply h
            constructor
            · intro h'
              exact hsub h'
            · intro h'
              by_contra h''
              exact h'' (hno o hox h')
          · rintro rfl h
            exact hxA (h.2 hxC)
        cases x with
        | some i =>
          have hn : (port none ∈ Y ↔ port none ∈ W) := by
            by_contra h
            have := (diff none).1 h
            simp at this
          rw [hSn, hTn] at hn
          have hi : ¬ (i ∈ S ↔ i ∈ T) := by
            rw [← hS, ← hT]
            exact (diff (some i)).2 rfl
          have hoth : ∀ j, j ≠ i → (j ∈ S ↔ j ∈ T) := by
            intro j hj
            rw [← hS, ← hT]
            by_contra h
            exact hj (Option.some.inj ((diff (some j)).1 h))
          have he : S.erase i = T.erase i := by
            ext j
            rw [mem_erase, mem_erase]
            exact and_congr_right (fun hj => hoth j hj)
          by_cases hiS : i ∈ S
          · have hiT : i ∉ T := fun h => hi (iff_of_true hiS h)
            rw [Finset.erase_eq_of_notMem hiT] at he
            have := card_erase_add_one hiS
            rw [he] at this
            omega
          · have hiT : i ∈ T := by
              by_contra h
              exact hi (iff_of_false hiS h)
            rw [Finset.erase_eq_of_notMem hiS] at he
            have := card_erase_add_one hiT
            rw [← he] at this
            omega
        | none =>
          have e : S = T := by
            ext j
            rw [← hS, ← hT]
            by_contra h
            have := (diff (some j)).1 h
            simp at this
          have := (diff none).2 rfl
          apply this
          rw [hSn, hTn, e]
    have pick : ∀ S : Finset (Fin q), ∃ Z : Finset Port, (∃ a, Z ∈ G a) ∧
        ∀ i, port (some i) ∈ Z ↔ i ∈ S := by
      intro S
      let Z : Finset Port := (X S).image some ∪
        ({none} : Finset Port).filter (fun _ => Equiv.Perm.sign (sp n S) = -1)
      have Zs : ∀ e, some e ∈ Z ↔ e ∈ X S := by
        intro e
        simp only [Z, mem_union, mem_image, mem_filter, mem_singleton]
        constructor
        · rintro (⟨y, hy, h⟩ | ⟨h, _⟩)
          · exact Option.some.inj h ▸ hy
          · exact absurd h (Option.some_ne_none _)
        · intro h
          exact Or.inl ⟨e, h, rfl⟩
      have Zn : none ∈ Z ↔ Equiv.Perm.sign (sp n S) = -1 := by
        simp only [Z, mem_union, mem_image, mem_filter, mem_singleton]
        constructor
        · rintro (⟨y, _, h⟩ | ⟨_, h⟩)
          · exact absurd h (Option.some_ne_none _)
          · exact h
        · intro h
          exact Or.inr ⟨trivial, h⟩
      refine ⟨Z, (hG Z).2 ⟨X S, sp n S, mF S, mX S, fun i j => Zs (i,j), by convert Zn⟩,
        fun i => ?_⟩
      show some (lft n i, rgt n i) ∈ Z ↔ _
      rw [Zs, mX, sp_apply]
      exact sw_lft n S i
    choose Zf hZf hZp using pick
    have inj : Function.Injective (fun S => pr (Zf S)) := by
      intro S T e
      ext i
      have h := Finset.ext_iff.1 e (some i)
      simp only [pr, mem_filter, mem_univ, true_and] at h
      rw [← hZp S, ← hZp T]
      by_cases h1 : port (some i) ∈ Zf S <;> by_cases h2 : port (some i) ∈ Zf T <;>
        by_cases h3 : port (some i) ∈ Q <;> simp [h1, h2, h3] at h ⊢
    have total : 2^q ≤ r * 2^((q+1)/2) := by
      have h1 : (univ : Finset (Finset (Fin q))).card ≤ (univ.biUnion D).card := by
        refine card_le_card_of_injOn (fun S => pr (Zf S)) (fun S _ => ?_) inj.injOn
        obtain ⟨a, ha⟩ := hZf S
        exact mem_biUnion.2 ⟨a, mem_univ _, mem_image_of_mem _ ha⟩
      rw [card_univ, Fintype.card_finset, Fintype.card_fin] at h1
      refine h1.trans (card_biUnion_le.trans ?_)
      refine (sum_le_sum (fun a _ => small a)).trans ?_
      simp
    have e : q = q/2 + (q+1)/2 := by omega
    have h2 : 2^q = 2^(q/2) * 2^((q+1)/2) := by
      rw [← pow_add, ← e]
    rw [h2] at total
    exact Nat.le_of_mul_le_mul_right total (Nat.two_pow_pos _)

end PEqualNP.Outside.L_pcx_554

theorem PEqualNP.Outside.L_pcx_554 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat,
  let V := Fin n
  let Cell := V × V
  let Port := Option Cell
  let q := n/2
  let unsigned := fun (P : Finset Cell) (F : Finset (Finset Cell)) =>
    (∀ X ∈ F, ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j) ∧
    ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F
  let lifts := fun (F : Finset (Finset Cell)) (Q : Finset Port) (r : Nat) =>
    ∃ G : Fin r → Finset (Finset Port),
      (∀ Z : Finset Port, (∃ a, Z ∈ G a) ↔
        ∃ (X : Finset Cell) (σ : Equiv.Perm V), X ∈ F ∧
          (∀ i j, (i,j) ∈ X ↔ σ i = j) ∧
          (∀ i j, some (i,j) ∈ Z ↔ (i,j) ∈ X) ∧
          (none ∈ Z ↔ Equiv.Perm.sign σ = -1)) ∧
      ∀ a, ∀ X ∈ G a, ∀ Y ∈ G a,
        (((X ∩ Y) \ Q) ∪ ((X ∪ Y) ∩ Q)) ∈ G a ∧
        (((X ∪ Y) \ Q) ∪ ((X ∩ Y) ∩ Q)) ∈ G a
  (∀ P F, unsigned P F → ∀ Q : Finset Port,
    (∀ e : Cell, some e ∈ Q ↔ e ∈ P) →
    ∃ r : Nat, r ≤ (q+1) * 2^((q+3)/2) ∧ lifts F Q r) ∧
  ∃ (P : Finset Cell) (F : Finset (Finset Cell)), unsigned P F ∧ F.card = 2^q ∧
    ∀ (Q : Finset Port) (r : Nat), lifts F Q r → 2^(q/2) ≤ r := by
  intro n
  exact ⟨PEqualNP.Outside.L_pcx_554.upper n, PEqualNP.Outside.L_pcx_554.lower n⟩
