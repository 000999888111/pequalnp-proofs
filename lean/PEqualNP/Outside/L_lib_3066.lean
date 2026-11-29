import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3066 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ p q : Nat, 3 ≤ q → q < p →
  let Table := Fin q → Fin p → Fin q
  let usable := fun (T : Table) (x : Fin p) =>
    ∃ a d : Fin q, (∀ y, T a y = T a x → y=x) ∧ ∀ y, T d y ≠ T a x
  let count := fun (T : Table) => ((Finset.univ : Finset (Fin p)).filter (usable T)).card
  (∀ k : Nat, (∃ T : Table, k ≤ count T) ↔ k ≤ min p ((q-1)^2)) ∧
  ∀ T : Table, count T = (q-1)^2 ↔
    ∃ z : Fin q, (∀ a, ∃ x, T a x = z) ∧
      (∀ b : Fin q, b ≠ z → ∃! a : Fin q, ∀ x, T a x ≠ b) ∧
      (∀ (a b : Fin q), b ≠ z → (∃ x, T a x = b) → ∃! x : Fin p, T a x = b) ∧
      ∀ (a c : Fin q) (x : Fin p), T a x ≠ z → T c x ≠ z → a=c) := by
  have ar1 : ∀ n : ℕ, 1 ≤ n → (n - 1) * (n - 1) + 2 * n = n * n + 1 := by
    intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have ar2 : ∀ n : ℕ, 3 ≤ n → (n - 2) + (n - 1 - 1) * (n - 1) + 1 = (n - 1) * (n - 1) := by
    intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
    have h1' : r + 3 - 2 = r + 1 := by omega
    have h2' : r + 3 - 1 - 1 = r + 1 := by omega
    have h3' : r + 3 - 1 = r + 2 := by omega
    rw [h1', h2', h3']; ring
  intro p q hq hqp Table usable count
  rw [sq]
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  let U : Table → Finset (Fin p) := fun T =>
    @Finset.filter (Fin p) (usable T) (fun x => Classical.propDecidable (usable T x)) Finset.univ
  have hcount : ∀ T, count T = (U T).card := fun T => rfl
  have memU : ∀ T x, x ∈ U T ↔ usable T x := by
    intro T x
    show x ∈ @Finset.filter (Fin p) (usable T) (fun x => Classical.propDecidable (usable T x))
      Finset.univ ↔ _
    rw [@Finset.mem_filter (Fin p) (usable T) (fun x => Classical.propDecidable (usable T x))]
    exact and_iff_right (Finset.mem_univ x)
  let W : Table → Finset (Fin q × Fin q) := fun T => Finset.univ.filter (fun av =>
    (∃ x, T av.1 x = av.2 ∧ ∀ y, T av.1 y = av.2 → y = x) ∧ ∃ d, ∀ y, T d y ≠ av.2)
  have memW : ∀ T av, av ∈ W T ↔
      (∃ x, T av.1 x = av.2 ∧ ∀ y, T av.1 y = av.2 → y = x) ∧ ∃ d, ∀ y, T d y ≠ av.2 := by
    intro T av
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
  let g : Table → Fin q × Fin q → Fin p := fun T av =>
    if h : ∃ x, T av.1 x = av.2 then h.choose else ⟨0, hp0⟩
  have gspec : ∀ T av, av ∈ W T → T av.1 (g T av) = av.2 ∧ ∀ y, T av.1 y = av.2 → y = g T av := by
    intro T av hav
    obtain ⟨⟨x, hx, hu⟩, _⟩ := (memW T av).1 hav
    have hex : ∃ x, T av.1 x = av.2 := ⟨x, hx⟩
    have hg : g T av = hex.choose := by simp only [g, dif_pos hex]
    rw [hg]
    refine ⟨hex.choose_spec, fun y hy => ?_⟩
    rw [hu y hy, hu _ hex.choose_spec]
  have gU : ∀ T av, av ∈ W T → g T av ∈ U T := by
    intro T av hav
    obtain ⟨h1, h2⟩ := gspec T av hav
    obtain ⟨_, d, hd⟩ := (memW T av).1 hav
    rw [memU]
    refine ⟨av.1, d, fun y hy => h2 y (hy.trans h1), fun y => ?_⟩
    rw [h1]; exact hd y
  have gsurj : ∀ T, Set.SurjOn (g T) ↑(W T) ↑(U T) := by
    intro T x hx
    rw [Finset.mem_coe, memU] at hx
    obtain ⟨a, d, h1, h2⟩ := hx
    have hW : (a, T a x) ∈ W T := (memW T _).2 ⟨⟨x, rfl, h1⟩, d, h2⟩
    exact ⟨(a, T a x), Finset.mem_coe.2 hW, ((gspec T _ hW).2 x rfl).symm⟩
  have F1 : ∀ T, count T ≤ (W T).card := fun T => Finset.card_le_card_of_surjOn (g T) (gsurj T)
  have notW : ∀ T a b, (∀ x, T a x ≠ b) → (a, b) ∉ W T := by
    intro T a b hm hW
    obtain ⟨⟨x, hx, _⟩, _⟩ := (memW T _).1 hW
    exact hm x hx
  have nonW : ∀ T b, ∃ a1, (a1, b) ∉ W T := by
    intro T b
    by_contra hcon
    push_neg at hcon
    obtain ⟨_, d, hd⟩ := (memW T _).1 (hcon ⟨0, hq0⟩)
    exact notW T d b hd (hcon d)
  have fib1 : ∀ T b, ((W T).filter (fun av => av.2 = b)).card ≤ q - 1 := by
    intro T b
    obtain ⟨a1, h1⟩ := nonW T b
    have hc : (Finset.univ.erase a1).card = q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun av => av.1)
    · intro av hav
      dsimp only
      rw [Finset.mem_coe, Finset.mem_filter] at hav
      obtain ⟨hW, hb⟩ := hav
      have he : (av.1, b) = av := by rw [← hb]
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun h => h1 ?_, Finset.mem_univ _⟩
      rw [← h, he]; exact hW
    · intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      exact Prod.ext huv (hu.2.trans hv.2.symm)
  have fib2 : ∀ T b a1 a2, a1 ≠ a2 → (a1, b) ∉ W T → (a2, b) ∉ W T →
      ((W T).filter (fun av => av.2 = b)).card ≤ q - 2 := by
    intro T b a1 a2 hne h1 h2
    have hc : ((Finset.univ.erase a1).erase a2).card = q - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun av => av.1)
    · intro av hav
      dsimp only
      rw [Finset.mem_coe, Finset.mem_filter] at hav
      obtain ⟨hW, hb⟩ := hav
      have he : (av.1, b) = av := by rw [← hb]
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun h => h2 ?_, fun h => h1 ?_, Finset.mem_univ _⟩
      · rw [← h, he]; exact hW
      · rw [← h, he]; exact hW
    · intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      exact Prod.ext huv (hu.2.trans hv.2.symm)
  have sumW : ∀ T, (W T).card = ∑ b, ((W T).filter (fun av => av.2 = b)).card := by
    intro T
    exact Finset.card_eq_sum_card_fiberwise (f := fun av : Fin q × Fin q => av.2)
      (t := Finset.univ) (fun av _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have zfib : ∀ T z, (∀ d, ∃ y, T d y = z) → ((W T).filter (fun av => av.2 = z)).card = 0 := by
    intro T z hz
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro av hav hb
    obtain ⟨_, d, hd⟩ := (memW T av).1 hav
    obtain ⟨y, hy⟩ := hz d
    exact hd y (hy.trans hb.symm)
  have F3 : ∀ T z, (∀ d, ∃ y, T d y = z) → (W T).card ≤ (q - 1) * (q - 1) := by
    intro T z hz
    rw [sumW, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), zfib T z hz, zero_add]
    calc ∑ b ∈ Finset.univ.erase z, ((W T).filter (fun av => av.2 = b)).card
        ≤ ∑ b ∈ Finset.univ.erase z, (q - 1) := Finset.sum_le_sum (fun b _ => fib1 T b)
      _ = (q - 1) * (q - 1) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
  have F3s : ∀ T z, (∀ d, ∃ y, T d y = z) → ∀ b, b ≠ z → ∀ a1 a2, a1 ≠ a2 →
      (a1, b) ∉ W T → (a2, b) ∉ W T → (W T).card + 1 ≤ (q - 1) * (q - 1) := by
    intro T z hz b hb a1 a2 hne h1 h2
    have hbm : b ∈ Finset.univ.erase z := Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩
    rw [sumW, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), zfib T z hz, zero_add,
      ← Finset.add_sum_erase _ _ hbm]
    have e1 := fib2 T b a1 a2 hne h1 h2
    have e2 : ∑ c ∈ (Finset.univ.erase z).erase b, ((W T).filter (fun av => av.2 = c)).card
        ≤ ∑ c ∈ (Finset.univ.erase z).erase b, (q - 1) := Finset.sum_le_sum (fun c _ => fib1 T c)
    rw [Finset.sum_const, Finset.card_erase_of_mem hbm, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e2
    have key := ar2 q hq
    generalize (q - 1 - 1) * (q - 1) = A at e2 key
    generalize (q - 1) * (q - 1) = B at key ⊢
    omega
  have F2 : ∀ T : Table, (∀ v, ∃ d, ∀ y, T d y ≠ v) → (W T).card + 2 * q ≤ q * q := by
    intro T hall
    choose d hd using hall
    have hrep : ∀ a, ∃ x1 x2, x1 ≠ x2 ∧ T a x1 = T a x2 := fun a =>
      Fintype.exists_ne_map_eq_of_card_lt (T a) (by simp only [Fintype.card_fin]; omega)
    choose x1 x2 hx12 hxe using hrep
    have c1 : (Finset.univ.image (fun v => (d v, v))).card = q := by
      rw [Finset.card_image_of_injective (f := fun v => (d v, v)) _
        (fun u v h => congrArg Prod.snd h), Finset.card_univ, Fintype.card_fin]
    have c2 : (Finset.univ.image (fun a => (a, T a (x1 a)))).card = q := by
      rw [Finset.card_image_of_injective (f := fun a => (a, T a (x1 a))) _
        (fun u v h => congrArg Prod.fst h), Finset.card_univ, Fintype.card_fin]
    have d1 : Disjoint (W T) (Finset.univ.image (fun v => (d v, v))) := by
      rw [Finset.disjoint_left]
      intro av hW hX
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hX
      exact notW T (d v) v (hd v) hW
    have d2 : Disjoint (W T) (Finset.univ.image (fun a => (a, T a (x1 a)))) := by
      rw [Finset.disjoint_left]
      intro av hW hX
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨⟨x, _, hu⟩, _⟩ := (memW T _).1 hW
      exact hx12 a ((hu (x1 a) rfl).trans (hu (x2 a) (hxe a).symm).symm)
    have d3 : Disjoint (Finset.univ.image (fun v => (d v, v)))
        (Finset.univ.image (fun a => (a, T a (x1 a)))) := by
      rw [Finset.disjoint_left]
      intro av h1 h2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨a, _, he⟩ := Finset.mem_image.1 h2
      have ha : a = d v := congrArg Prod.fst he
      have hv : T a (x1 a) = v := congrArg Prod.snd he
      subst ha
      exact hd v (x1 (d v)) hv
    have hle := Finset.card_le_univ (W T ∪ Finset.univ.image (fun v => (d v, v)) ∪
      Finset.univ.image (fun a => (a, T a (x1 a))))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d2, d3⟩),
      Finset.card_union_of_disjoint d1, c1, c2] at hle
    simp only [Fintype.card_prod, Fintype.card_fin] at hle
    omega
  have upper : ∀ T, count T ≤ (q - 1) * (q - 1) := by
    intro T
    by_cases hall : ∀ v, ∃ d, ∀ y, T d y ≠ v
    · have h1 := F1 T
      have h2 := F2 T hall
      have e := ar1 q (by omega)
      omega
    · push_neg at hall
      obtain ⟨z, hz⟩ := hall
      exact (F1 T).trans (F3 T z hz)
  refine ⟨fun k => ⟨?_, ?_⟩, fun T => ⟨?_, ?_⟩⟩
  · rintro ⟨T, hT⟩
    have hp' : count T ≤ p := by
      rw [hcount]; exact (Finset.card_le_univ _).trans (by simp)
    exact le_min (hT.trans hp') (hT.trans (upper T))
  · intro hk
    let A0 : ℕ → ℕ := fun n => if n % (q - 1) < n / (q - 1) then n % (q - 1) else n % (q - 1) + 1
    have hm0 : 0 < q - 1 := by omega
    have hA0inj : ∀ n n', n / (q - 1) = n' / (q - 1) → A0 n = A0 n' → n % (q - 1) = n' % (q - 1) := by
      intro n n' h1 h2
      simp only [A0] at h2
      rw [h1] at h2
      split_ifs at h2 <;> omega
    have hA0ne : ∀ n, A0 n ≠ n / (q - 1) := by
      intro n
      simp only [A0]
      split_ifs <;> omega
    have hA0lt : ∀ n, n / (q - 1) < q - 1 → A0 n < q := by
      intro n hn
      have := Nat.mod_lt n hm0
      simp only [A0]
      split_ifs <;> omega
    let T0 : Table := fun a x =>
      if h : x.val < (q - 1) * (q - 1) ∧ a.val = A0 x.val then
        ⟨x.val / (q - 1), by have := Nat.div_lt_of_lt_mul h.1; omega⟩
      else ⟨q - 1, by omega⟩
    have hT0 : ∀ (a : Fin q) (y : Fin p), (T0 a y).val =
        if y.val < (q - 1) * (q - 1) ∧ a.val = A0 y.val then y.val / (q - 1) else q - 1 := by
      intro a y
      simp only [T0]
      split_ifs <;> rfl
    refine ⟨T0, hk.trans ?_⟩
    rw [hcount, ← Fin.card_filter_val_lt]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx
    replace hx := hx.2
    rw [memU]
    have hB : x.val / (q - 1) < q - 1 := Nat.div_lt_of_lt_mul hx
    have hA := hA0lt x.val hB
    have hcx : x.val < (q - 1) * (q - 1) ∧ (⟨A0 x.val, hA⟩ : Fin q).val = A0 x.val := ⟨hx, rfl⟩
    refine ⟨⟨A0 x.val, hA⟩, ⟨x.val / (q - 1), by omega⟩, fun y hy => ?_, fun y hy => ?_⟩
    · have hv := congrArg Fin.val hy
      rw [hT0, hT0, if_pos hcx] at hv
      split_ifs at hv with hc
      · have h2 : A0 x.val = A0 y.val := hc.2
        have hmod := hA0inj x.val y.val hv.symm h2
        have ey := Nat.div_add_mod y.val (q - 1)
        have ex := Nat.div_add_mod x.val (q - 1)
        rw [hv, ← hmod] at ey
        exact Fin.ext (ey.symm.trans ex)
      · omega
    · have hv := congrArg Fin.val hy
      rw [hT0, hT0, if_pos hcx] at hv
      split_ifs at hv with hc
      · have h2 : x.val / (q - 1) = A0 y.val := hc.2
        exact hA0ne y.val (by rw [hv]; exact h2.symm)
      · omega
  · intro hT
    rw [hcount] at hT
    have hnall : ¬ ∀ v, ∃ d, ∀ y, T d y ≠ v := by
      intro hall
      have h1 := F1 T
      have h2 := F2 T hall
      rw [hcount, hT] at h1
      have e := ar1 q (by omega)
      omega
    push_neg at hnall
    obtain ⟨z, hz⟩ := hnall
    have strict : ∀ b, b ≠ z → ∀ a1 a2, a1 ≠ a2 → (a1, b) ∉ W T → (a2, b) ∉ W T → False := by
      intro b hb a1 a2 hne h1 h2
      have h4 := F3s T z hz b hb a1 a2 hne h1 h2
      have h3 := F1 T
      rw [hcount, hT] at h3
      omega
    have miss : ∀ b, b ≠ z → ∃ m, ∀ x, T m x ≠ b := by
      intro b hb
      by_contra hn
      push_neg at hn
      have hno : ∀ a, (a, b) ∉ W T := by
        intro a hW
        obtain ⟨_, d, hd⟩ := (memW T _).1 hW
        obtain ⟨x, hx⟩ := hn d
        exact hd x hx
      exact strict b hb ⟨0, hq0⟩ ⟨1, by omega⟩
        (fun h => by have := congrArg Fin.val h; simp at this) (hno _) (hno _)
    have inW : ∀ a b, b ≠ z → (∃ x, T a x = b) → (a, b) ∈ W T := by
      rintro a b hb ⟨x, hx⟩
      obtain ⟨m, hm⟩ := miss b hb
      by_contra hW
      have hne : a ≠ m := by rintro rfl; exact hm x hx
      exact strict b hb a m hne hW (notW T m b hm)
    refine ⟨z, hz, fun b hb => ?_, fun a b hb hit => ?_, fun a c x ha hc => ?_⟩
    · obtain ⟨m, hm⟩ := miss b hb
      refine ⟨m, hm, fun m' hm' => ?_⟩
      by_contra hne
      exact strict b hb m' m hne (notW T m' b hm') (notW T m b hm)
    · obtain ⟨⟨x, hx, hu⟩, _⟩ := (memW T _).1 (inW a b hb hit)
      exact ⟨x, hx, hu⟩
    · have hWa := inW a (T a x) ha ⟨x, rfl⟩
      have hWc := inW c (T c x) hc ⟨x, rfl⟩
      have hinj : Set.InjOn (g T) ↑(W T) := by
        apply Finset.injOn_of_surjOn_of_card_le (g T)
        · intro av hav; exact Finset.mem_coe.2 (gU T av (Finset.mem_coe.1 hav))
        · exact gsurj T
        · rw [hT]; exact F3 T z hz
      have e1 := (gspec T _ hWa).2 x rfl
      have e2 := (gspec T _ hWc).2 x rfl
      have := hinj (Finset.mem_coe.2 hWa) (Finset.mem_coe.2 hWc) (e1.symm.trans e2)
      exact congrArg Prod.fst this
  · rintro ⟨z, C1, C2, C3, C4⟩
    apply le_antisymm (upper T)
    rw [hcount]
    have hz2 : ∀ av, av ∈ W T → av.2 ≠ z := by
      intro av hav h
      obtain ⟨_, d, hd⟩ := (memW T av).1 hav
      obtain ⟨y, hy⟩ := C1 d
      exact hd y (hy.trans h.symm)
    have hWU : (W T).card ≤ (U T).card := by
      apply Finset.card_le_card_of_injOn (g T)
      · intro av hav; exact Finset.mem_coe.2 (gU T av (Finset.mem_coe.1 hav))
      · intro u hu v hv huv
        have hu' := gspec T u (Finset.mem_coe.1 hu)
        have hv' := gspec T v (Finset.mem_coe.1 hv)
        have h1 : T u.1 (g T u) ≠ z := by rw [hu'.1]; exact hz2 u (Finset.mem_coe.1 hu)
        have h2 : T v.1 (g T u) ≠ z := by
          rw [huv, hv'.1]; exact hz2 v (Finset.mem_coe.1 hv)
        have ha : u.1 = v.1 := C4 u.1 v.1 (g T u) h1 h2
        refine Prod.ext ha ?_
        calc u.2 = T u.1 (g T u) := hu'.1.symm
          _ = T v.1 (g T v) := by rw [ha, huv]
          _ = v.2 := hv'.1
    refine le_trans ?_ hWU
    have hfib : ∀ b ∈ Finset.univ.erase z, q - 1 ≤ ((W T).filter (fun av => av.2 = b)).card := by
      intro b hb
      have hbz : b ≠ z := (Finset.mem_erase.1 hb).1
      obtain ⟨m, hm, hmu⟩ := C2 b hbz
      have hc : (Finset.univ.erase m).card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← hc, ← Finset.card_image_of_injective (f := fun a : Fin q => (a, b)) _
        (fun u v h => congrArg Prod.fst h)]
      apply Finset.card_le_card
      intro av hav
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hav
      rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      have hit : ∃ x, T a x = b := by
        by_contra hn
        push_neg at hn
        exact (Finset.mem_erase.1 ha).1 (hmu a hn)
      obtain ⟨x, hx, hxu⟩ := C3 a b hbz hit
      exact (memW T _).2 ⟨⟨x, hx, hxu⟩, m, hm⟩
    rw [sumW, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    refine le_add_left ?_
    calc (q - 1) * (q - 1) = ∑ b ∈ Finset.univ.erase z, (q - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hfib
