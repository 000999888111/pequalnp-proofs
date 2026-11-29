import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2813

private theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α}
    {a : α} : a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

private theorem z2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private theorem jump_one (x : ℤ) (h1 : |x| ≤ 1) (h0 : x ≠ 0) : (x : ZMod 2) = 1 := by
  have h2 : x = 1 ∨ x = -1 := by
    rw [abs_le] at h1; omega
  rcases h2 with rfl | rfl
  · simp
  · decide

private theorem fiber_sum {ι : Type} {c : ℕ} (S : Finset ι) (ε : Fin c → ZMod 2)
    (SU : Fin c → Finset ι) (φ : ι → Fin c)
    (h : ∀ b a, a ∈ SU b ↔ a ∈ S ∧ φ a = b) :
    ∑ a ∈ S, ε (φ a) = ∑ b, ((SU b).card : ZMod 2) * ε b := by
  rw [← Finset.sum_fiberwise S φ (fun a => ε (φ a))]
  apply Finset.sum_congr rfl
  intro b _
  have e : S.filter (fun a => φ a = b) = SU b := by
    ext a; rw [Finset.mem_filter, h]
  rw [e, Finset.sum_congr rfl (fun a ha => by rw [((h b a).1 ha).2] :
    ∀ a ∈ SU b, ε (φ a) = ε b), Finset.sum_const, nsmul_eq_mul]

private theorem par {p q c : ℕ} {ι : Type} (F : (Fin p → ℤ) → Prop) (u v : Fin q → Fin p)
    (g : Fin p → Fin c)
    (H2 : ∀ h h', F h → F h' → ∀ i j, g i = g j → (h j - h i) % 2 = (h' j - h' i) % 2)
    (pk : ι → Fin q) (S : Finset ι) (SU SV : Fin c → Finset ι)
    (hSU : ∀ b a, a ∈ SU b ↔ a ∈ S ∧ g (u (pk a)) = b)
    (hSV : ∀ b a, a ∈ SV b ↔ a ∈ S ∧ g (v (pk a)) = b)
    (hev : ∀ b, Even ((SU b).card + (SV b).card))
    (h h' : Fin p → ℤ) (hF : F h) (hF' : F h') :
    ∑ a ∈ S, ((h (v (pk a)) - h (u (pk a)) : ℤ) : ZMod 2)
      = ∑ a ∈ S, ((h' (v (pk a)) - h' (u (pk a)) : ℤ) : ZMod 2) := by
  classical
  have hd : ∀ i j, g i = g j →
      ((h' i - h i : ℤ) : ZMod 2) = ((h' j - h j : ℤ) : ZMod 2) := by
    intro i j hij
    have h2 : ((h j - h i : ℤ) : ZMod 2) = ((h' j - h' i : ℤ) : ZMod 2) :=
      (ZMod.intCast_eq_intCast_iff' _ _ 2).2 (H2 h h' hF hF' i j hij)
    push_cast at h2 ⊢
    linear_combination h2
  obtain ⟨ε, hε⟩ : ∃ ε : Fin c → ZMod 2, ∀ i, ((h' i - h i : ℤ) : ZMod 2) = ε (g i) := by
    refine ⟨fun b => if hb : ∃ i, g i = b then
      ((h' (Classical.choose hb) - h (Classical.choose hb) : ℤ) : ZMod 2) else 0, fun i => ?_⟩
    have hb : ∃ j, g j = g i := ⟨i, rfl⟩
    beta_reduce
    rw [dif_pos hb]
    exact hd _ _ (Classical.choose_spec hb).symm
  have hsum : ∑ a ∈ S, (ε (g (v (pk a))) + ε (g (u (pk a)))) = 0 := by
    rw [Finset.sum_add_distrib, fiber_sum S ε SV _ hSV, fiber_sum S ε SU _ hSU,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro b _
    have h0 : (((SU b).card + (SV b).card : ℕ) : ZMod 2) = 0 :=
      ZMod.natCast_eq_zero_iff_even.2 (hev b)
    push_cast at h0
    linear_combination (ε b) * h0
  have hdiff : ∑ a ∈ S, ((h' (v (pk a)) - h' (u (pk a)) : ℤ) : ZMod 2)
      - ∑ a ∈ S, ((h (v (pk a)) - h (u (pk a)) : ℤ) : ZMod 2) = 0 := by
    rw [← Finset.sum_sub_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← hε, ← hε]
    have two : ∀ x : ZMod 2, x + x = 0 := by decide
    push_cast
    linear_combination (-1 : ZMod 2) * two ((h' (u (pk a)) : ZMod 2) - (h (u (pk a)) : ZMod 2))
  exact (sub_eq_zero.1 hdiff).symm

private theorem sum_all {p q : ℕ} {ι : Type} (u v : Fin q → Fin p) (pk : ι → Fin q)
    (S : Finset ι) (h : Fin p → ℤ)
    (H1 : ∀ e, |h (v e) - h (u e)| ≤ 1)
    (hn : ∀ a ∈ S, h (v (pk a)) ≠ h (u (pk a))) :
    ∑ a ∈ S, ((h (v (pk a)) - h (u (pk a)) : ℤ) : ZMod 2) = (S.card : ZMod 2) := by
  rw [Finset.sum_congr rfl (fun a ha => jump_one _ (H1 _) (sub_ne_zero.2 (hn a ha))),
    Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem sum_but {p q : ℕ} {ι : Type} [DecidableEq ι] (u v : Fin q → Fin p)
    (pk : ι → Fin q) (S : Finset ι) (h : Fin p → ℤ)
    (H1 : ∀ e, |h (v e) - h (u e)| ≤ 1) (a0 : ι) (ha0 : a0 ∈ S)
    (hz : h (v (pk a0)) = h (u (pk a0)))
    (hn : ∀ a ∈ S, a ≠ a0 → h (v (pk a)) ≠ h (u (pk a))) :
    ∑ a ∈ S, ((h (v (pk a)) - h (u (pk a)) : ℤ) : ZMod 2) + 1 = (S.card : ZMod 2) := by
  have e0 := Finset.add_sum_erase S
    (fun a => ((h (v (pk a)) - h (u (pk a)) : ℤ) : ZMod 2)) ha0
  simp only [hz, sub_self, Int.cast_zero, zero_add] at e0
  rw [← e0, sum_all u v pk (S.erase a0) h H1
    (fun a ha => hn a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)),
    Finset.card_erase_of_mem ha0]
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨a0, ha0⟩
  have e : S.card - 1 + 1 = S.card := by omega
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) e

private theorem indep {p q c : ℕ} {ι : Type} [DecidableEq ι] (F : (Fin p → ℤ) → Prop)
    (u v : Fin q → Fin p) (g : Fin p → Fin c)
    (H1 : ∀ h, F h → ∀ e, |h (v e) - h (u e)| ≤ 1)
    (H2 : ∀ h h', F h → F h' → ∀ i j, g i = g j → (h j - h i) % 2 = (h' j - h' i) % 2)
    (pk : ι → Fin q) (S : Finset ι) (SU SV : Fin c → Finset ι)
    (hSU : ∀ b a, a ∈ SU b ↔ a ∈ S ∧ g (u (pk a)) = b)
    (hSV : ∀ b a, a ∈ SV b ↔ a ∈ S ∧ g (v (pk a)) = b)
    (hev : ∀ b, Even ((SU b).card + (SV b).card))
    (h1 h2 : Fin p → ℤ) (hF1 : F h1) (hF2 : F h2) (a0 : ι) (ha0 : a0 ∈ S)
    (hz : h1 (v (pk a0)) = h1 (u (pk a0)))
    (hn1 : ∀ a ∈ S, a ≠ a0 → h1 (v (pk a)) ≠ h1 (u (pk a)))
    (hn2 : ∀ a ∈ S, h2 (v (pk a)) ≠ h2 (u (pk a))) : False := by
  have e := par F u v g H2 pk S SU SV hSU hSV hev h1 h2 hF1 hF2
  have e1 := sum_but u v pk S h1 (H1 h1 hF1) a0 ha0 hz hn1
  have e2 := sum_all u v pk S h2 (H1 h2 hF2) hn2
  rw [e, e2] at e1
  have e3 : (1 : ZMod 2) = 0 := by linear_combination e1
  exact absurd e3 (by decide)

private theorem card_le_of_indep {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℕ)
    (W : ι → Fin c → ZMod 2)
    (hW : ∀ S : Finset ι, ∑ a ∈ S, W a = 0 → S = ∅) : Fintype.card ι ≤ c := by
  have li : LinearIndependent (ZMod 2) W := by
    rw [Fintype.linearIndependent_iff]
    intro l hl a
    by_contra hne
    have hS := hW (Finset.univ.filter (fun a => l a ≠ 0)) (by
      refine Eq.trans ?_ hl
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      rcases z2_cases (l a) with h | h
      · rw [h]; simp
      · rw [h]; simp)
    have hmem : a ∈ Finset.univ.filter (fun a => l a ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
    rw [hS] at hmem
    exact absurd hmem (Finset.notMem_empty _)
  have h := li.fintype_card_le_finrank
  simpa using h

private theorem partA {p q c : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : (Fin p → ℤ) → Prop)
    (u v : Fin q → Fin p) (g : Fin p → Fin c)
    (H1 : ∀ h, F h → ∀ e, |h (v e) - h (u e)| ≤ 1)
    (H2 : ∀ h h', F h → F h' → ∀ i j, g i = g j → (h j - h i) % 2 = (h' j - h' i) % 2)
    (pk : ι → Fin q) (hh : ι → Fin p → ℤ) (hF : ∀ a, F (hh a))
    (hz : ∀ a, hh a (v (pk a)) = hh a (u (pk a)))
    (hn : ∀ a a', a' ≠ a → hh a (v (pk a')) ≠ hh a (u (pk a'))) : Fintype.card ι ≤ c := by
  rcases isEmpty_or_nonempty ι with he | ⟨⟨as⟩⟩
  · simp
  obtain ⟨w, hw⟩ : ∃ w : ι → Fin c → ZMod 2, ∀ a b, w a b =
      (if g (u (pk a)) = b then 1 else 0) + (if g (v (pk a)) = b then 1 else 0) :=
    ⟨_, fun _ _ => rfl⟩
  have hσ : ∀ a, ∑ b, w a b = 0 := by
    intro a
    simp only [hw]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    decide
  apply card_le_of_indep c
    (fun a => w a + if a = as then Pi.single (g (u (pk as))) (1 : ZMod 2) else 0)
  intro S hS
  have hS' : ∑ a ∈ S, w a + (if as ∈ S then Pi.single (g (u (pk as))) (1 : ZMod 2) else 0)
      = 0 := by
    refine Eq.trans ?_ hS
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hT : ∑ b, (∑ a ∈ S, w a) b = 0 := by
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun a _ => hσ a)
  have h1 : as ∉ S := by
    intro hmem
    rw [if_pos hmem] at hS'
    have h2 := congrArg (fun x : Fin c → ZMod 2 => ∑ b, x b) hS'
    simp only [Pi.add_apply, Finset.sum_add_distrib, hT, Pi.zero_apply,
      Finset.sum_const_zero, zero_add] at h2
    simp at h2
  rw [if_neg h1, add_zero] at hS'
  by_contra hne
  obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.2 hne
  refine indep F u v g H1 H2 pk S (fun b => S.filter (fun a => g (u (pk a)) = b))
    (fun b => S.filter (fun a => g (v (pk a)) = b)) (fun b a => Finset.mem_filter)
    (fun b a => Finset.mem_filter) ?_ (hh a0) (hh as) (hF _) (hF _) a0 ha0 (hz a0)
    (fun a _ hna => hn a0 a hna) (fun a ha => hn as a (fun e => h1 (e ▸ ha)))
  intro b
  have h3 := congrFun hS' b
  simp only [Finset.sum_apply, hw, Finset.sum_add_distrib, Finset.sum_boole,
    Pi.zero_apply] at h3
  rw [← ZMod.natCast_eq_zero_iff_even]
  push_cast
  exact h3

private theorem crit {n p q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : (Fin p → ℤ) → Prop) (u v : Fin q → Fin p)
    (tag : Fin q → {ij : Fin n × Fin n // ij.1 < ij.2})
    (H3 : ∀ D : Finset {ij : Fin n × Fin n // ij.1 < ij.2},
      (∃ h, F h ∧ ∀ e, tag e ∈ D → h (v e) ≠ h (u e)) ↔
        ∃ f : Fin n → Fin 3, ∀ a ∈ D, f a.val.1 ≠ f a.val.2)
    (edge : ι → {ij : Fin n × Fin n // ij.1 < ij.2})
    (T1 : ¬ ∃ f : Fin n → Fin 3, ∀ a : ι, f (edge a).val.1 ≠ f (edge a).val.2)
    (T2 : ∀ a : ι, ∃ f : Fin n → Fin 3,
      ∀ a' : ι, a' ≠ a → f (edge a').val.1 ≠ f (edge a').val.2) :
    ∃ (pk : ι → Fin q) (hh : ι → Fin p → ℤ), (∀ a, tag (pk a) = edge a) ∧ (∀ a, F (hh a)) ∧
      (∀ a, hh a (v (pk a)) = hh a (u (pk a))) ∧
      ∀ a a', a' ≠ a → hh a (v (pk a')) ≠ hh a (u (pk a')) := by
  classical
  have step : ∀ a : ι, ∃ (e : Fin q) (h : Fin p → ℤ), tag e = edge a ∧ F h ∧
      h (v e) = h (u e) ∧
      ∀ e', (∃ a', a' ≠ a ∧ tag e' = edge a') → h (v e') ≠ h (u e') := by
    intro a
    obtain ⟨f, hf⟩ := T2 a
    obtain ⟨h, hF, hh⟩ := (H3 ((Finset.univ.erase a).image edge)).2 ⟨f, by
      intro x hx
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hx
      exact hf a' (Finset.ne_of_mem_erase ha')⟩
    have hall : ¬ ∀ e, tag e ∈ Finset.univ.image edge → h (v e) ≠ h (u e) := by
      intro hall
      obtain ⟨f', hf'⟩ := (H3 (Finset.univ.image edge)).1 ⟨h, hF, hall⟩
      exact T1 ⟨f', fun a' => hf' _ (Finset.mem_image.2 ⟨a', Finset.mem_univ _, rfl⟩)⟩
    obtain ⟨e, he, hz⟩ : ∃ e, tag e ∈ Finset.univ.image edge ∧ h (v e) = h (u e) := by
      by_contra hcon
      exact hall (fun e he hz => hcon ⟨e, he, hz⟩)
    obtain ⟨a'', _, ha''⟩ := Finset.mem_image.1 he
    have haa : a'' = a := by
      by_contra hne
      exact hh e (Finset.mem_image.2
        ⟨a'', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, ha''⟩) hz
    rw [haa] at ha''
    refine ⟨e, h, ha''.symm, hF, hz, ?_⟩
    rintro e' ⟨a', hne, ht⟩
    exact hh e' (Finset.mem_image.2 ⟨a', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, ht.symm⟩)
  choose pk hh h1 h2 h3 h4 using step
  exact ⟨pk, hh, h1, h2, h3, fun a a' hne => h4 a (pk a') ⟨a', hne, h1 a'⟩⟩

end PEqualNP.Outside.L_lib_2813

namespace PEqualNP.Outside.L_lib_2813

private abbrev Idx (m : ℕ) : Type := (Fin m × Fin m) ⊕ (Fin m ⊕ (Fin m ⊕ (Fin m ⊕ Fin m)))

private def e1 (m : ℕ) : Idx m → ℕ
  | .inl (i, _) => i.val
  | .inr (.inl i) => i.val
  | .inr (.inr (.inl i)) => m + i.val
  | .inr (.inr (.inr (.inl i))) => if i.val + 1 < m then 2 * m + i.val else 2 * m + 0
  | .inr (.inr (.inr (.inr i))) => if i.val + 1 < m then 3 * m + i.val else 3 * m + 0

private def e2 (m : ℕ) : Idx m → ℕ
  | .inl (_, j) => m + j.val
  | .inr (.inl i) => 2 * m + i.val
  | .inr (.inr (.inl i)) => 3 * m + i.val
  | .inr (.inr (.inr (.inl i))) =>
      if i.val + 1 < m then 2 * m + (i.val + 1) else 2 * m + i.val
  | .inr (.inr (.inr (.inr i))) =>
      if i.val + 1 < m then 3 * m + (i.val + 1) else 3 * m + i.val

private theorem e_lt (m : ℕ) (hm : 3 ≤ m) (a : Idx m) : e1 m a < e2 m a ∧ e2 m a < 4 * m := by
  rcases a with ⟨i, j⟩ | i | i | i | i
  · have := i.isLt; have := j.isLt; simp only [e1, e2]; omega
  · have := i.isLt; simp only [e1, e2]; omega
  · have := i.isLt; simp only [e1, e2]; omega
  · have := i.isLt; simp only [e1, e2]; split_ifs <;> omega
  · have := i.isLt; simp only [e1, e2]; split_ifs <;> omega

private theorem third : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  decide

private theorem two (z a b c : Fin 3) (h1 : a ≠ z) (h2 : b ≠ z) (h3 : c ≠ z) (h4 : a ≠ b)
    (h5 : b ≠ c) : a = c := by
  simp only [ne_eq, Fin.ext_iff] at *
  omega

private theorem odd_cycle (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) (x : ℕ → Fin 3) (α : Fin 3)
    (h1 : ∀ i, i < m → x i ≠ α) (h2 : ∀ i, i + 1 < m → x i ≠ x (i + 1))
    (h3 : x 0 ≠ x (m - 1)) : False := by
  have key : ∀ k, 2 * k < m → x (2 * k) = x 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [e]
      exact (two α (x (2 * k)) (x (2 * k + 1)) (x (2 * k + 1 + 1)) (h1 _ (by omega))
        (h1 _ (by omega)) (h1 _ (by omega)) (h2 _ (by omega)) (h2 (2 * k + 1) (by omega))).symm
  apply h3
  have h4 := key ((m - 1) / 2) (by omega)
  rw [show 2 * ((m - 1) / 2) = m - 1 by omega] at h4
  exact h4.symm

private theorem toft_not (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) (f : ℕ → Fin 3)
    (hf : ∀ a : Idx m, f (e1 m a) ≠ f (e2 m a)) : False := by
  have hblk : ∀ i j, i < m → j < m → f i ≠ f (m + j) :=
    fun i j hi hj => hf (.inl (⟨i, hi⟩, ⟨j, hj⟩))
  have hmA : ∀ i, i < m → f i ≠ f (2 * m + i) := fun i hi => hf (.inr (.inl ⟨i, hi⟩))
  have hmB : ∀ i, i < m → f (m + i) ≠ f (3 * m + i) :=
    fun i hi => hf (.inr (.inr (.inl ⟨i, hi⟩)))
  have hcA : ∀ i, i + 1 < m → f (2 * m + i) ≠ f (2 * m + (i + 1)) := by
    intro i hi
    have h := hf (.inr (.inr (.inr (.inl ⟨i, by omega⟩))))
    simp only [e1, e2] at h
    rwa [if_pos hi, if_pos hi] at h
  have hwA : f (2 * m + 0) ≠ f (2 * m + (m - 1)) := by
    have h := hf (.inr (.inr (.inr (.inl ⟨m - 1, by omega⟩))))
    simp only [e1, e2] at h
    rwa [if_neg (by omega), if_neg (by omega)] at h
  have hcB : ∀ i, i + 1 < m → f (3 * m + i) ≠ f (3 * m + (i + 1)) := by
    intro i hi
    have h := hf (.inr (.inr (.inr (.inr ⟨i, by omega⟩))))
    simp only [e1, e2] at h
    rwa [if_pos hi, if_pos hi] at h
  have hwB : f (3 * m + 0) ≠ f (3 * m + (m - 1)) := by
    have h := hf (.inr (.inr (.inr (.inr ⟨m - 1, by omega⟩))))
    simp only [e1, e2] at h
    rwa [if_neg (by omega), if_neg (by omega)] at h
  by_cases hA : ∀ i, i < m → f i = f 0
  · exact odd_cycle m hm hodd (fun i => f (2 * m + i)) (f 0)
      (fun i hi => by
        have h := hmA i hi
        rw [hA i hi] at h
        exact fun h' => h h'.symm) (fun i hi => hcA i hi) hwA
  · obtain ⟨i, hi, hne⟩ : ∃ i, i < m ∧ f i ≠ f 0 := by
      by_contra hcon
      exact hA (fun i hi => by
        by_contra h'
        exact hcon ⟨i, hi, h'⟩)
    have hB : ∀ j, j < m → f (m + j) = f (m + 0) := fun j hj =>
      third (f i) (f 0) _ _ hne (hblk i j hi hj).symm (hblk 0 j (by omega) hj).symm
        (hblk i 0 hi (by omega)).symm (hblk 0 0 (by omega) (by omega)).symm
    exact odd_cycle m hm hodd (fun i => f (3 * m + i)) (f (m + 0))
      (fun j hj => by
        have h := hmB j hj
        rw [hB j hj] at h
        exact fun h' => h h'.symm) (fun i hi => hcB i hi) hwB

private def alt (k i : ℕ) : ℕ := if i ≤ k then i % 2 else (i + 1) % 2

private theorem alt_lt (k i : ℕ) : alt k i < 2 := by
  unfold alt; split_ifs <;> omega

private theorem alt_step (k i : ℕ) (h : i ≠ k) : alt k i + alt k (i + 1) = 1 := by
  unfold alt; split_ifs <;> omega

private theorem alt_zero (k : ℕ) : alt k 0 = 0 := by
  unfold alt; split_ifs <;> omega

private theorem alt_last (k i : ℕ) (hk : k < i) (ho : (i + 1) % 2 = 1) : alt k i = 1 := by
  unfold alt; split_ifs <;> omega

private def colN (m iA sA kA iB sB kB : ℕ) (t : ℕ) : ℕ :=
  if t < m then (if t = iA then 2 else 0)
  else if t < 2 * m then (if t - m = iB then 2 else 1)
  else if t < 3 * m then (if t - 2 * m = sA then 0 else 1 + alt kA (t - 2 * m))
  else (if t - 3 * m = sB then 1 else 2 * alt kB (t - 3 * m))

private def col (m iA sA kA iB sB kB : ℕ) (t : ℕ) : Fin 3 :=
  ⟨colN m iA sA kA iB sB kB t % 3, Nat.mod_lt _ (by decide)⟩

private theorem col_ne {m iA sA kA iB sB kB x y : ℕ}
    (h : colN m iA sA kA iB sB kB x % 3 ≠ colN m iA sA kA iB sB kB y % 3) :
    col m iA sA kA iB sB kB x ≠ col m iA sA kA iB sB kB y :=
  fun e => h (congrArg Fin.val e)

private theorem colN_A (m iA sA kA iB sB kB i : ℕ) (hi : i < m) :
    colN m iA sA kA iB sB kB i = if i = iA then 2 else 0 := by
  unfold colN
  rw [if_pos hi]

private theorem colN_B (m iA sA kA iB sB kB i : ℕ) (hi : i < m) :
    colN m iA sA kA iB sB kB (m + i) = if i = iB then 2 else 1 := by
  unfold colN
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

private theorem colN_X (m iA sA kA iB sB kB i : ℕ) (hi : i < m) :
    colN m iA sA kA iB sB kB (2 * m + i) = if i = sA then 0 else 1 + alt kA i := by
  unfold colN
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

private theorem colN_Y (m iA sA kA iB sB kB i : ℕ) (hi : i < m) :
    colN m iA sA kA iB sB kB (3 * m + i) = if i = sB then 1 else 2 * alt kB i := by
  unfold colN
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

private theorem good (m iA sA kA iB sB kB : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) (a' : Idx m)
    (h : match a' with
      | .inl (i, j) => ¬ (i.val = iA ∧ j.val = iB)
      | .inr (.inl i) => (i.val = iA ↔ i.val = sA)
      | .inr (.inr (.inl j)) => (j.val = iB ↔ j.val = sB)
      | .inr (.inr (.inr (.inl i))) =>
          (i.val + 1 < m → sA = kA ∨ (m ≤ sA ∧ i.val ≠ kA)) ∧
          (¬ i.val + 1 < m → (sA = kA ∧ sA < m) ∨ (m ≤ sA ∧ kA + 1 < m))
      | .inr (.inr (.inr (.inr j))) =>
          (j.val + 1 < m → sB = kB ∨ (m ≤ sB ∧ j.val ≠ kB)) ∧
          (¬ j.val + 1 < m → (sB = kB ∧ sB < m) ∨ (m ≤ sB ∧ kB + 1 < m))) :
    col m iA sA kA iB sB kB (e1 m a') ≠ col m iA sA kA iB sB kB (e2 m a') := by
  apply col_ne
  rcases a' with ⟨i, j⟩ | i | j | i | j
  · have hi := i.isLt
    have hj := j.isLt
    simp only [e1, e2]
    simp only at h
    rw [colN_A _ _ _ _ _ _ _ _ hi, colN_B _ _ _ _ _ _ _ _ hj]
    split_ifs <;> omega
  · have hi := i.isLt
    simp only [e1, e2]
    simp only at h
    rw [colN_A _ _ _ _ _ _ _ _ hi, colN_X _ _ _ _ _ _ _ _ hi]
    have := alt_lt kA i.val
    split_ifs <;> omega
  · have hj := j.isLt
    simp only [e1, e2]
    simp only at h
    rw [colN_B _ _ _ _ _ _ _ _ hj, colN_Y _ _ _ _ _ _ _ _ hj]
    have := alt_lt kB j.val
    split_ifs <;> omega
  · have hi := i.isLt
    simp only [e1, e2]
    simp only at h
    by_cases hc : i.val + 1 < m
    · rw [if_pos hc, if_pos hc, colN_X _ _ _ _ _ _ _ _ hi, colN_X _ _ _ _ _ _ _ _ hc]
      have h' := h.1 hc
      have a1 := alt_lt kA i.val
      have a2 := alt_lt kA (i.val + 1)
      have a3 := alt_step kA i.val
      split_ifs <;> omega
    · rw [if_neg hc, if_neg hc, colN_X _ _ _ _ _ _ _ _ (by omega : 0 < m),
        colN_X _ _ _ _ _ _ _ _ hi]
      have h' := h.2 hc
      have a0 := alt_zero kA
      have a1 := alt_lt kA i.val
      have a3 : kA < i.val → alt kA i.val = 1 := fun hk => alt_last kA i.val hk (by omega)
      split_ifs <;> omega
  · have hj := j.isLt
    simp only [e1, e2]
    simp only at h
    by_cases hc : j.val + 1 < m
    · rw [if_pos hc, if_pos hc, colN_Y _ _ _ _ _ _ _ _ hj, colN_Y _ _ _ _ _ _ _ _ hc]
      have h' := h.1 hc
      have a1 := alt_lt kB j.val
      have a2 := alt_lt kB (j.val + 1)
      have a3 := alt_step kB j.val
      split_ifs <;> omega
    · rw [if_neg hc, if_neg hc, colN_Y _ _ _ _ _ _ _ _ (by omega : 0 < m),
        colN_Y _ _ _ _ _ _ _ _ hj]
      have h' := h.2 hc
      have a0 := alt_zero kB
      have a1 := alt_lt kB j.val
      have a3 : kB < j.val → alt kB j.val = 1 := fun hk => alt_last kB j.val hk (by omega)
      split_ifs <;> omega

private theorem toft_crit (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) (a : Idx m) :
    ∃ f : ℕ → Fin 3, ∀ a' : Idx m, a' ≠ a → f (e1 m a') ≠ f (e2 m a') := by
  rcases a with ⟨i0, j0⟩ | i0 | j0 | k0 | k0
  · refine ⟨col m i0 i0 i0 j0 j0 j0, fun a' hne => good _ _ _ _ _ _ _ hm hodd a' ?_⟩
    have := i0.isLt
    have := j0.isLt
    rcases a' with ⟨i, j⟩ | i | j | i | j
    · rintro ⟨h1, h2⟩
      exact hne (by rw [Fin.ext h1, Fin.ext h2])
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ⟨rfl, by omega⟩⟩
  · refine ⟨col m m i0 i0 0 0 0, fun a' hne => good _ _ _ _ _ _ _ hm hodd a' ?_⟩
    have := i0.isLt
    rcases a' with ⟨i, j⟩ | i | j | i | j
    · have := i.isLt
      show ¬ (i.val = m ∧ j.val = 0)
      omega
    · have := i.isLt
      have hd : i.val ≠ i0.val := fun h => hne (by rw [Fin.ext h])
      show (i.val = m ↔ i.val = i0.val)
      omega
    · exact Iff.rfl
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ⟨rfl, by omega⟩⟩
  · refine ⟨col m 0 0 0 m j0 j0, fun a' hne => good _ _ _ _ _ _ _ hm hodd a' ?_⟩
    have := j0.isLt
    rcases a' with ⟨i, j⟩ | i | j | i | j
    · have := j.isLt
      show ¬ (i.val = 0 ∧ j.val = m)
      omega
    · exact Iff.rfl
    · have := j.isLt
      have hd : j.val ≠ j0.val := fun h => hne (by rw [Fin.ext h])
      show (j.val = m ↔ j.val = j0.val)
      omega
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ⟨rfl, by omega⟩⟩
  · refine ⟨col m m m k0 0 0 0, fun a' hne => good _ _ _ _ _ _ _ hm hodd a' ?_⟩
    have := k0.isLt
    rcases a' with ⟨i, j⟩ | i | j | i | j
    · have := i.isLt
      show ¬ (i.val = m ∧ j.val = 0)
      omega
    · exact Iff.rfl
    · exact Iff.rfl
    · have := i.isLt
      have hd : i.val ≠ k0.val := fun h => hne (by rw [Fin.ext h])
      show (i.val + 1 < m → m = k0.val ∨ (m ≤ m ∧ i.val ≠ k0.val)) ∧
        (¬ i.val + 1 < m → (m = k0.val ∧ m < m) ∨ (m ≤ m ∧ k0.val + 1 < m))
      omega
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ⟨rfl, by omega⟩⟩
  · refine ⟨col m 0 0 0 m m k0, fun a' hne => good _ _ _ _ _ _ _ hm hodd a' ?_⟩
    have := k0.isLt
    rcases a' with ⟨i, j⟩ | i | j | i | j
    · have := j.isLt
      show ¬ (i.val = 0 ∧ j.val = m)
      omega
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ⟨rfl, by omega⟩⟩
    · have := j.isLt
      have hd : j.val ≠ k0.val := fun h => hne (by rw [Fin.ext h])
      show (j.val + 1 < m → m = k0.val ∨ (m ≤ m ∧ j.val ≠ k0.val)) ∧
        (¬ j.val + 1 < m → (m = k0.val ∧ m < m) ∨ (m ≤ m ∧ k0.val + 1 < m))
      omega

private theorem card_idx (m : ℕ) : Fintype.card (Idx m) = m * m + 4 * m := by
  simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

end PEqualNP.Outside.L_lib_2813

namespace PEqualNP.Outside.L_lib_2813

private theorem final : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n p q c : ℕ, let V := Fin p
  let E := {ij : Fin n × Fin n // ij.1 < ij.2}
  ∀ (F : (V → ℤ) → Prop) (u v : Fin q → V) (tag : Fin q → E) (g : V → Fin c),
    (∀ h, F h → ∀ e, |h (v e) - h (u e)| ≤ 1) →
    (∀ h h', F h → F h' → ∀ i j, g i = g j →
      (h j - h i) % 2 = (h' j - h' i) % 2) →
    (∀ D : Finset E,
      (∃ h, F h ∧ ∀ e, tag e ∈ D → h (v e) ≠ h (u e)) ↔
        ∃ f : Fin n → Fin 3, ∀ a ∈ D, f a.val.1 ≠ f a.val.2) →
    ∀ m : ℕ, 3 ≤ m → Odd m → 4*m ≤ n →
      let I := {a : E // a.val.1.val < m ∧ m ≤ a.val.2.val ∧ a.val.2.val < 2*m}
      m*m+4*m ≤ c ∧ ∃ pick : I → Fin q, (∀ a, tag (pick a) = a.val) ∧
        ∀ S : Finset I, S.Nonempty → ∃ b : Fin c,
          Odd ((S.filter (fun a => g (u (pick a)) = b)).card +
            (S.filter (fun a => g (v (pick a)) = b)).card)) := by
  intro n p q c
  dsimp only
  intro F u v tag g H1 H2 H3 m hm hodd hn
  have hodd' : m % 2 = 1 := Nat.odd_iff.1 hodd
  classical
  obtain ⟨edge, hedge⟩ : ∃ edge : Idx m → {ij : Fin n × Fin n // ij.1 < ij.2},
      ∀ a, (edge a).val.1.val = e1 m a ∧ (edge a).val.2.val = e2 m a :=
    ⟨fun a => ⟨(⟨e1 m a, by have := e_lt m hm a; omega⟩,
      ⟨e2 m a, by have := e_lt m hm a; omega⟩), Fin.mk_lt_mk.2 (e_lt m hm a).1⟩,
      fun a => ⟨rfl, rfl⟩⟩
  have T1 : ¬ ∃ f : Fin n → Fin 3, ∀ a : Idx m, f (edge a).val.1 ≠ f (edge a).val.2 := by
    rintro ⟨f, hf⟩
    obtain ⟨f', hf'⟩ : ∃ f' : ℕ → Fin 3, ∀ t : Fin n, f' t.val = f t :=
      ⟨fun t => if h : t < n then f ⟨t, h⟩ else 0, fun t => by simp⟩
    refine toft_not m hm hodd' f' (fun a => ?_)
    rw [← (hedge a).1, ← (hedge a).2, hf', hf']
    exact hf a
  have T2 : ∀ a : Idx m, ∃ f : Fin n → Fin 3,
      ∀ a' : Idx m, a' ≠ a → f (edge a').val.1 ≠ f (edge a').val.2 := by
    intro a
    obtain ⟨f', hf'⟩ := toft_crit m hm hodd' a
    refine ⟨fun t => f' t.val, fun a' hne => ?_⟩
    show f' _ ≠ f' _
    rw [(hedge a').1, (hedge a').2]
    exact hf' a' hne
  obtain ⟨pk, hh, htag, hF, hz, hnz⟩ := crit F u v tag H3 edge T1 T2
  refine ⟨?_, ?_⟩
  · have h := partA F u v g H1 H2 pk hh hF hz hnz
    rw [card_idx] at h
    exact h
  obtain ⟨blk, hblk⟩ : ∃ blk : {a : {ij : Fin n × Fin n // ij.1 < ij.2} //
      a.val.1.val < m ∧ m ≤ a.val.2.val ∧ a.val.2.val < 2*m} → Idx m,
      ∀ a, edge (blk a) = a.val := by
    refine ⟨fun a => .inl (⟨a.val.val.1.val, a.2.1⟩,
      ⟨a.val.val.2.val - m, by have := a.2.2; omega⟩), fun a => ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      rw [(hedge _).1]
      rfl
    · apply Fin.ext
      rw [(hedge _).2]
      show m + (_ - m) = _
      have := a.2.2
      omega
  have blk_inj : ∀ a a', blk a = blk a' → a = a' := by
    intro a a' e
    apply Subtype.ext
    rw [← hblk a, ← hblk a', e]
  obtain ⟨h0, hF0, hn0⟩ := (H3 (Finset.univ.image
    (fun a : {a : {ij : Fin n × Fin n // ij.1 < ij.2} //
      a.val.1.val < m ∧ m ≤ a.val.2.val ∧ a.val.2.val < 2*m} => a.val))).2
    ⟨fun t => if t.val < m then 0 else 1, by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
      have h1 := a.2.1
      have h2 := a.2.2.1
      beta_reduce
      rw [if_pos h1, if_neg (by omega)]
      decide⟩
  refine ⟨fun a => pk (blk a), fun a => (htag _).trans (hblk a), ?_⟩
  intro S hS
  obtain ⟨a0, ha0⟩ := hS
  have key : ∀ (SU SV : Fin c → Finset {a : {ij : Fin n × Fin n // ij.1 < ij.2} //
      a.val.1.val < m ∧ m ≤ a.val.2.val ∧ a.val.2.val < 2*m}),
      (∀ b a, a ∈ SU b ↔ a ∈ S ∧ g (u (pk (blk a))) = b) →
      (∀ b a, a ∈ SV b ↔ a ∈ S ∧ g (v (pk (blk a))) = b) →
      ∃ b, Odd ((SU b).card + (SV b).card) := by
    intro SU SV hSU hSV
    by_contra hcon
    exact indep F u v g H1 H2 (fun a => pk (blk a)) S SU SV hSU hSV
      (fun b => Nat.not_odd_iff_even.1 (fun ho => hcon ⟨b, ho⟩))
      (hh (blk a0)) h0 (hF _) hF0 a0 ha0 (hz (blk a0))
      (fun a _ hne => hnz (blk a0) (blk a) (fun e => hne (blk_inj _ _ e)))
      (fun a _ => hn0 _ (Finset.mem_image.2
        ⟨a, Finset.mem_univ _, ((htag _).trans (hblk a)).symm⟩))
  refine key _ _ ?_ ?_
  · intro b a
    exact mem_filter_g
  · intro b a
    exact mem_filter_g

end PEqualNP.Outside.L_lib_2813

theorem PEqualNP.Outside.L_lib_2813 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n p q c : ℕ, let V := Fin p
  let E := {ij : Fin n × Fin n // ij.1 < ij.2}
  ∀ (F : (V → ℤ) → Prop) (u v : Fin q → V) (tag : Fin q → E) (g : V → Fin c),
    (∀ h, F h → ∀ e, |h (v e) - h (u e)| ≤ 1) →
    (∀ h h', F h → F h' → ∀ i j, g i = g j →
      (h j - h i) % 2 = (h' j - h' i) % 2) →
    (∀ D : Finset E,
      (∃ h, F h ∧ ∀ e, tag e ∈ D → h (v e) ≠ h (u e)) ↔
        ∃ f : Fin n → Fin 3, ∀ a ∈ D, f a.val.1 ≠ f a.val.2) →
    ∀ m : ℕ, 3 ≤ m → Odd m → 4*m ≤ n →
      let I := {a : E // a.val.1.val < m ∧ m ≤ a.val.2.val ∧ a.val.2.val < 2*m}
      m*m+4*m ≤ c ∧ ∃ pick : I → Fin q, (∀ a, tag (pick a) = a.val) ∧
        ∀ S : Finset I, S.Nonempty → ∃ b : Fin c,
          Odd ((S.filter (fun a => g (u (pick a)) = b)).card +
            (S.filter (fun a => g (v (pick a)) = b)).card)) := by
  exact PEqualNP.Outside.L_lib_2813.final
