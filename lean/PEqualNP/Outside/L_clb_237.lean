import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_237_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma factorial_le_pow (l : ℕ) : l.factorial ≤ l ^ l := by
  induction l with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, pow_succ']
    calc (r + 1) * r.factorial
      _ ≤ (r + 1) * r ^ r := Nat.mul_le_mul_left _ ih
      _ ≤ (r + 1) * (r + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ r) r)

private lemma two_le_mul_pred {l : ℕ} (hl2 : 2 ≤ l) : 2 ≤ l * (l - 1) := by
  have h1 : 1 ≤ l - 1 := by omega
  exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul hl2 h1)

private lemma le_mul_pred_of_two_le {l : ℕ} (hl2 : 2 ≤ l) : l ≤ l * (l - 1) := by
  have h1 : 1 ≤ l - 1 := by omega
  calc l = l * 1 := (Nat.mul_one l).symm
    _ ≤ l * (l - 1) := Nat.mul_le_mul_left l h1

private lemma choose_mul_step : ∀ (a b : ℕ), (a + 1) * Nat.choose a b = Nat.choose (a + 1) (b + 1) * (b + 1) := by
  intro a
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.choose_zero_succ, Nat.mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul]
  | succ r ih =>
    intro b
    cases b with
    | zero =>
      simp [Nat.choose_one_right]
    | succ b =>
      have h1 := ih b
      have h2 := ih (b + 1)
      have hc1 : Nat.choose (r + 1) (b + 1) = Nat.choose r b + Nat.choose r (b + 1) :=
        Nat.choose_succ_succ r b
      have hc2 : Nat.choose (r + 1 + 1) (b + 1 + 1) = Nat.choose (r + 1) (b + 1) + Nat.choose (r + 1) (b + 1 + 1) :=
        Nat.choose_succ_succ (r + 1) (b + 1)
      calc (r + 1 + 1) * Nat.choose (r + 1) (b + 1)
        _ = (r + 1) * (Nat.choose r b + Nat.choose r (b + 1)) + Nat.choose (r + 1) (b + 1) := by
          rw [hc1]; ring
        _ = (r + 1) * Nat.choose r b + (r + 1) * Nat.choose r (b + 1) + Nat.choose (r + 1) (b + 1) := by ring
        _ = Nat.choose (r + 1) (b + 1) * (b + 1) + Nat.choose (r + 1) (b + 1 + 1) * (b + 1 + 1) + Nat.choose (r + 1) (b + 1) := by
          rw [h1, h2]
        _ = (Nat.choose (r + 1) (b + 1) + Nat.choose (r + 1) (b + 1 + 1)) * (b + 1 + 1) := by ring
        _ = Nat.choose (r + 1 + 1) (b + 1 + 1) * (b + 1 + 1) := by rw [hc2]

private lemma choose_drop_one_le {a b : ℕ} (hba : b ≤ a) (hb : 1 ≤ b) :
    Nat.choose (a - 1) (b - 1) ≤ Nat.choose a b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

private lemma choose_drop_le {n k r s : ℕ} (hkn : k ≤ n) (hrs : r ≤ s) (hsk : s ≤ k) :
    Nat.choose (n - s) (k - s) ≤ Nat.choose (n - r) (k - r) := by
  induction hrs with
  | refl => exact le_rfl
  | @step m hrm ih =>
    have h1 : Nat.choose (n - (m + 1)) (k - (m + 1)) ≤ Nat.choose (n - m) (k - m) := by
      have hm1 : n - (m + 1) = (n - m) - 1 := by omega
      have hm2 : k - (m + 1) = (k - m) - 1 := by omega
      rw [hm1, hm2]
      exact choose_drop_one_le (by omega) (by omega)
    exact h1.trans (ih (by omega))

private lemma choose_drop_mul_le (n k r : ℕ) (hkn : k ≤ n) (hrk : r ≤ k) :
    Nat.choose (n - r) (k - r) * n ^ r ≤ Nat.choose n k * k ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ k := by omega
    have hstep : Nat.choose (n - (m + 1)) (k - (m + 1)) * n ≤ Nat.choose (n - m) (k - m) * k := by
      have ha : n - m = (n - (m + 1)) + 1 := by omega
      have hb : k - m = (k - (m + 1)) + 1 := by omega
      have hsucc : (n - m) * Nat.choose (n - (m + 1)) (k - (m + 1)) =
          Nat.choose (n - m) (k - m) * (k - m) := by
        conv_lhs => rw [ha]
        conv_rhs => rw [ha, hb]
        exact choose_mul_step (n - (m + 1)) (k - (m + 1))
      have hlin : (k - m) * n ≤ k * (n - m) := by
        have h1 : (k - m) * n + m * n = k * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : k * (n - m) + k * m = k * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h3 : k * m ≤ m * n := by
          rw [Nat.mul_comm k m]
          exact Nat.mul_le_mul_left m hkn
        omega
      have hmul : (n - m) * (Nat.choose (n - (m + 1)) (k - (m + 1)) * n) ≤
          (n - m) * (Nat.choose (n - m) (k - m) * k) := by
        calc (n - m) * (Nat.choose (n - (m + 1)) (k - (m + 1)) * n)
          _ = ((n - m) * Nat.choose (n - (m + 1)) (k - (m + 1))) * n := by ring
          _ = (Nat.choose (n - m) (k - m) * (k - m)) * n := by rw [hsucc]
          _ = Nat.choose (n - m) (k - m) * ((k - m) * n) := by ring
          _ ≤ Nat.choose (n - m) (k - m) * (k * (n - m)) := Nat.mul_le_mul_left _ hlin
          _ = (n - m) * (Nat.choose (n - m) (k - m) * k) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc Nat.choose (n - (m + 1)) (k - (m + 1)) * n ^ (m + 1)
      _ = (Nat.choose (n - (m + 1)) (k - (m + 1)) * n) * n ^ m := by rw [pow_succ']; ring
      _ ≤ (Nat.choose (n - m) (k - m) * k) * n ^ m := Nat.mul_le_mul_right _ hstep
      _ = (Nat.choose (n - m) (k - m) * n ^ m) * k := by ring
      _ ≤ (Nat.choose n k * k ^ m) * k := Nat.mul_le_mul_right _ (ih hm)
      _ = Nat.choose n k * k ^ (m + 1) := by rw [pow_succ]; ring

private def IsSunflower {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (K : Finset α) : Prop :=
  (∀ A ∈ F, K ⊆ A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B = K

private lemma exists_sunflower {α : Type*} [DecidableEq α] :
    ∀ (l p : ℕ) (M : Finset (Finset α)),
      2 ≤ p →
      (∀ A ∈ M, A.card ≤ l) →
      l.factorial * (p - 1) ^ l < M.card →
      ∃ F ⊆ M, ∃ K : Finset α, F.card = p ∧ IsSunflower F K := by
  intro l
  induction l with
  | zero =>
    intro p M _ hcard hlt
    have hsub : M ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard A hA))
    have hle : M.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    simp at hlt
    omega
  | succ r ih =>
    intro p M hp hcard hlt
    let disjFams := M.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    have hne : disjFams.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset M), ?_⟩⟩
      intro A hA; exact (Finset.notMem_empty A hA).elim
    obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image disjFams Finset.card hne
    have hDsub : D ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hDmem).2
    by_cases hDp : p ≤ D.card
    · obtain ⟨F, hFD, hFcard⟩ := Finset.exists_subset_card_eq hDp
      refine ⟨F, hFD.trans hDsub, ∅, hFcard, fun _ _ => Finset.empty_subset _, ?_⟩
      intro A hA B hB hneAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj A (hFD hA) B (hFD hB) hneAB)
    · have hDlt : D.card ≤ p - 1 := by omega
      let U := D.biUnion id
      have hcov : ∀ B ∈ M, B.Nonempty → ∃ v ∈ U, v ∈ B := by
        intro B hBM hBne
        by_contra hno
        push Not at hno
        have hBnotD : B ∉ D := by
          intro hBD
          obtain ⟨v, hvB⟩ := hBne
          exact hno v (Finset.mem_biUnion.mpr ⟨B, hBD, hvB⟩) hvB
        have hdisjB : ∀ A ∈ D, Disjoint A B := by
          intro A hAD
          rw [Finset.disjoint_left]
          intro v hvA hvB
          exact hno v (Finset.mem_biUnion.mpr ⟨A, hAD, hvA⟩) hvB
        have hins : insert B D ∈ disjFams := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hBM hDsub), ?_⟩
          intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
          · exact (hXY rfl).elim
          · exact (hdisjB Y hYD).symm
          · exact hdisjB X hXD
          · exact hDdisj X hXD Y hYD hXY
        have hge := hDmax (insert B D) hins
        rw [Finset.card_insert_of_notMem hBnotD] at hge
        omega
      let Mv (v : α) := (M.filter (fun B => v ∈ B)).image (fun B => B.erase v)
      have hMv_card : ∀ v : α, (Mv v).card = (M.filter (fun B => v ∈ B)).card := by
        intro v
        refine Finset.card_image_of_injOn ?_
        intro A hA B hB hEq
        have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
        have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
        have := congrArg (insert v) hEq
        rwa [Finset.insert_erase hvA, Finset.insert_erase hvB] at this
      have hsum_ge : (M.erase ∅).card ≤ ∑ v ∈ U, (Mv v).card := by
        have hsubU : M.erase ∅ ⊆ U.biUnion (fun v => M.filter (fun B => v ∈ B)) := by
          intro B hB
          have hBM : B ∈ M := Finset.mem_of_mem_erase hB
          have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hB)
          obtain ⟨v, hvU, hvB⟩ := hcov B hBM hBne
          exact Finset.mem_biUnion.mpr ⟨v, hvU, Finset.mem_filter.mpr ⟨hBM, hvB⟩⟩
        calc (M.erase ∅).card
          _ ≤ (U.biUnion (fun v => M.filter (fun B => v ∈ B))).card := Finset.card_le_card hsubU
          _ ≤ ∑ v ∈ U, (M.filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
          _ = ∑ v ∈ U, (Mv v).card := Finset.sum_congr rfl (fun v _ => (hMv_card v).symm)
      have hexV : ∃ v ∈ U, r.factorial * (p - 1) ^ r < (Mv v).card := by
        by_contra hall
        push Not at hall
        have hsum_le : ∑ v ∈ U, (Mv v).card ≤ U.card * (r.factorial * (p - 1) ^ r) := by
          calc ∑ v ∈ U, (Mv v).card
            _ ≤ ∑ _v ∈ U, (r.factorial * (p - 1) ^ r) := Finset.sum_le_sum hall
            _ = U.card * (r.factorial * (p - 1) ^ r) := by simp
        have hfact : (r + 1).factorial * (p - 1) ^ (r + 1) =
            ((p - 1) * (r + 1)) * (r.factorial * (p - 1) ^ r) := by
          rw [Nat.factorial_succ, pow_succ']; ring
        by_cases hem : ∅ ∈ M
        · have hemD : ∅ ∈ D := by
            by_contra hnot
            have hins : insert ∅ D ∈ disjFams := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hem hDsub), ?_⟩
              intro X hX Y hY hXY
              rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
              · exact (hXY rfl).elim
              · exact Finset.disjoint_empty_left Y
              · exact Finset.disjoint_empty_right X
              · exact hDdisj X hXD Y hYD hXY
            have hge := hDmax (insert ∅ D) hins
            rw [Finset.card_insert_of_notMem hnot] at hge
            omega
          have hUeq : U = (D.erase ∅).biUnion id := by
            ext x
            simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
            constructor
            · rintro ⟨A, hAD, hxA⟩
              exact ⟨A, ⟨fun h => by subst h; exact Finset.notMem_empty x hxA, hAD⟩, hxA⟩
            · rintro ⟨A, ⟨_, hAD⟩, hxA⟩
              exact ⟨A, hAD, hxA⟩
          have hUcard : U.card ≤ (p - 2) * (r + 1) := by
            rw [hUeq]
            calc ((D.erase ∅).biUnion id).card
              _ ≤ ∑ A ∈ D.erase ∅, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D.erase ∅, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub (Finset.mem_of_mem_erase hA)))
              _ = (D.erase ∅).card * (r + 1) := by simp
              _ ≤ (p - 2) * (r + 1) := by
                have hcD : (D.erase ∅).card = D.card - 1 := Finset.card_erase_of_mem hemD
                exact Nat.mul_le_mul_right _ (by omega)
          have hMcard : M.card = (M.erase ∅).card + 1 := (Finset.card_erase_add_one hem).symm
          have hpos : 1 ≤ (r + 1) * (r.factorial * (p - 1) ^ r) := by
            have h1 : 1 ≤ r.factorial := Nat.factorial_pos r
            have h2 : 1 ≤ (p - 1) ^ r := Nat.one_le_pow r (p - 1) (by omega)
            have h3 : 1 ≤ r + 1 := by omega
            have h12 : 1 ≤ r.factorial * (p - 1) ^ r := (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h1 h2)
            exact (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h3 h12)
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hMcard, hfact]
            have hstep1 : (M.erase ∅).card ≤ (p - 2) * (r + 1) * (r.factorial * (p - 1) ^ r) :=
              hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
            have hpm : p - 1 = (p - 2) + 1 := by omega
            rw [hpm]
            nlinarith
          omega
        · have hUcard : U.card ≤ (p - 1) * (r + 1) := by
            calc U.card
              _ ≤ ∑ A ∈ D, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub hA))
              _ = D.card * (r + 1) := by simp
              _ ≤ (p - 1) * (r + 1) := Nat.mul_le_mul_right _ hDlt
          have hMeq : M.erase ∅ = M := Finset.erase_eq_of_notMem hem
          rw [hMeq] at hsum_ge
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hfact]
            exact hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
          omega
      obtain ⟨v, _, hvgt⟩ := hexV
      have hMv_sz : ∀ C ∈ Mv v, C.card ≤ r := by
        intro C hC
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hC
        have hBM : B ∈ M := (Finset.mem_filter.mp hBf).1
        have hvB : v ∈ B := (Finset.mem_filter.mp hBf).2
        have hBc := hcard B hBM
        have her := Finset.card_erase_of_mem hvB
        omega
      obtain ⟨F', hF'sub, K', hF'card, hF'sf⟩ := ih p (Mv v) hp hMv_sz hvgt
      have hvNotF' : ∀ C ∈ F', v ∉ C := by
        intro C hC
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (hF'sub hC)
        exact Finset.notMem_erase v B
      let F := F'.image (insert v)
      have hFsub : F ⊆ M := by
        intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp (hF'sub hCF')
        rw [Finset.insert_erase (Finset.mem_filter.mp hBf).2]
        exact (Finset.mem_filter.mp hBf).1
      have hFcard : F.card = p := by
        rw [← hF'card]
        refine Finset.card_image_of_injOn ?_
        intro C1 hC1 C2 hC2 hEq
        have := congrArg (fun S => S.erase v) hEq
        simpa [Finset.erase_insert (hvNotF' C1 hC1), Finset.erase_insert (hvNotF' C2 hC2)] using this
      refine ⟨F, hFsub, insert v K', hFcard, ?_, ?_⟩
      · intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        exact Finset.insert_subset_insert v (hF'sf.1 C hCF')
      · intro A hA B hB hAB
        obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨C2, hC2, rfl⟩ := Finset.mem_image.mp hB
        have hneC : C1 ≠ C2 := fun h => hAB (by rw [h])
        have hinter_ins : insert v C1 ∩ insert v C2 = insert v (C1 ∩ C2) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [hinter_ins, hF'sf.2 C1 hC1 C2 hC2 hneC]

private def IsRainbow {n c : ℕ} (f : Fin n → Fin c) (A : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → f u ≠ f v

private instance {n c : ℕ} (f : Fin n → Fin c) (A : Finset (Fin n)) : Decidable (IsRainbow f A) := by
  unfold IsRainbow; infer_instance

private def patch {n c : ℕ} (P : Finset (Fin n)) (g : Fin n → Fin c) (h : P → Fin c) (x : Fin n) : Fin c :=
  if hx : x ∈ P then h ⟨x, hx⟩ else g x

private lemma patch_of_mem {n c : ℕ} {P : Finset (Fin n)} {g : Fin n → Fin c} {h : P → Fin c}
    {x : Fin n} (hx : x ∈ P) : patch P g h x = h ⟨x, hx⟩ := by
  simp [patch, hx]

private lemma patch_of_notMem {n c : ℕ} {P : Finset (Fin n)} {g : Fin n → Fin c} {h : P → Fin c}
    {x : Fin n} (hx : x ∉ P) : patch P g h x = g x := by
  simp [patch, hx]

private lemma card_pair_collide {n c : ℕ} (P : Finset (Fin n)) (g : Fin n → Fin c)
    (w z : Fin n) (hw : w ∈ P) (hwz : w ≠ z) :
    c * (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card ≤ c ^ P.card := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hpos : 0 < c := Nat.pos_of_ne_zero hc0
    let Q := P.erase w
    let phi : (P → Fin c) → (Q → Fin c) := fun h q => h ⟨q.1, Finset.mem_of_mem_erase q.2⟩
    have hinj : Set.InjOn phi ↑(Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)) := by
      intro h1 hh1 h2 hh2 hEq
      have he1 : patch P g h1 w = patch P g h1 z := (Finset.mem_filter.mp hh1).2
      have he2 : patch P g h2 w = patch P g h2 z := (Finset.mem_filter.mp hh2).2
      funext ⟨x, hxP⟩
      by_cases hxw : x = w
      · subst hxw
        rw [← patch_of_mem (g := g) (h := h1) hw, ← patch_of_mem (g := g) (h := h2) hw, he1, he2]
        by_cases hzP : z ∈ P
        · have hzQ : z ∈ Q := Finset.mem_erase.mpr ⟨hwz.symm, hzP⟩
          rw [patch_of_mem hzP, patch_of_mem hzP]
          exact congrFun hEq ⟨z, hzQ⟩
        · rw [patch_of_notMem hzP, patch_of_notMem hzP]
      · have hxQ : x ∈ Q := Finset.mem_erase.mpr ⟨hxw, hxP⟩
        exact congrFun hEq ⟨x, hxQ⟩
    have hle : (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card ≤
        Fintype.card (Q → Fin c) := by
      calc (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card
        _ = ((Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).image phi).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card (Q → Fin c) := rfl
    have hcardQ : Fintype.card (Q → Fin c) = c ^ (P.card - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hw]
    rw [hcardQ] at hle
    have hPpos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨w, hw⟩
    calc c * (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card
      _ ≤ c * c ^ (P.card - 1) := Nat.mul_le_mul_left c hle
      _ = c ^ (P.card - 1 + 1) := by rw [pow_succ']
      _ = c ^ P.card := by rw [Nat.sub_add_cancel hPpos]

private lemma card_lt_pairs {n : ℕ} (A : Finset (Fin n)) :
    2 * ((A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))).card = A.card * (A.card - 1) := by
  let S1 := (A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))
  let S2 := (A ×ˢ A).filter (fun p => (p.2 : ℕ) < (p.1 : ℕ))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hunion : S1 ∪ S2 = A.offDiag := by
    ext ⟨u, v⟩
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hu, hv⟩, hlt⟩ | ⟨⟨hu, hv⟩, hlt⟩)
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
    · rintro ⟨hu, hv, hne⟩
      have hne' : (u : ℕ) ≠ (v : ℕ) := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨⟨hu, hv⟩, hlt⟩
      · exact Or.inr ⟨⟨hu, hv⟩, hgt⟩
  have hswap : S2.card = S1.card := by
    have hbij : S2 = S1.image Prod.swap := by
      ext ⟨u, v⟩
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, hlt⟩; exact ⟨v, u, ⟨⟨hv, hu⟩, hlt⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩; exact ⟨⟨hb, ha⟩, hlt⟩
    rw [hbij]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  have htot : S1.card + S2.card = A.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hoff : A.offDiag.card = A.card * (A.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  change 2 * S1.card = A.card * (A.card - 1)
  omega

private lemma bad_ext_bound {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (A K : Finset (Fin n)) (_hKA : K ⊆ A) (hAl : A.card ≤ l)
    (g : Fin n → Fin c) (hgK : IsRainbow g K) :
    2 * (Finset.univ.filter (fun h : ↑(A \ K) → Fin c => ¬ IsRainbow (patch (A \ K) g h) A)).card ≤
      c ^ (A \ K).card := by
  let P := A \ K
  let bad := Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P g h) A)
  let pairs := (A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))
  have hsub : bad ⊆ pairs.biUnion (fun p => Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)) := by
    intro h hh
    have hnr := (Finset.mem_filter.mp hh).2
    unfold IsRainbow at hnr
    push Not at hnr
    obtain ⟨u, huA, v, hvA, huv, heq⟩ := hnr
    have hne' : (u : ℕ) ≠ (v : ℕ) := fun he => huv (Fin.ext he)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvA⟩, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvA, huA⟩, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq.symm⟩⟩
  have hpair_le : ∀ p ∈ pairs,
      c * (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card ≤ c ^ P.card := by
    rintro ⟨u, v⟩ hp
    have huA : u ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hvA : v ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hlt : (u : ℕ) < (v : ℕ) := (Finset.mem_filter.mp hp).2
    have huv : u ≠ v := fun h => by subst h; omega
    by_cases huP : u ∈ P
    · exact card_pair_collide P g u v huP huv
    · by_cases hvP : v ∈ P
      · have hcomm : Finset.univ.filter (fun h : P → Fin c => patch P g h u = patch P g h v) =
            Finset.univ.filter (fun h : P → Fin c => patch P g h v = patch P g h u) := by
          ext h; simp [eq_comm]
        rw [hcomm]
        exact card_pair_collide P g v u hvP huv.symm
      · have huK : u ∈ K := by
          by_contra h; exact huP (Finset.mem_sdiff.mpr ⟨huA, h⟩)
        have hvK : v ∈ K := by
          by_contra h; exact hvP (Finset.mem_sdiff.mpr ⟨hvA, h⟩)
        have hne : g u ≠ g v := hgK u huK v hvK huv
        have hempty : Finset.univ.filter (fun h : P → Fin c => patch P g h u = patch P g h v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro h _
          rw [patch_of_notMem huP, patch_of_notMem hvP]
          exact hne
        rw [hempty, Finset.card_empty, Nat.mul_zero]
        exact Nat.zero_le _
  have hsum : c * bad.card ≤ pairs.card * c ^ P.card := by
    calc c * bad.card
      _ ≤ c * (pairs.biUnion (fun p => Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2))).card :=
        Nat.mul_le_mul_left c (Finset.card_le_card hsub)
      _ ≤ c * ∑ p ∈ pairs, (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card :=
        Nat.mul_le_mul_left c Finset.card_biUnion_le
      _ = ∑ p ∈ pairs, c * (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ pairs, c ^ P.card := Finset.sum_le_sum hpair_le
      _ = pairs.card * c ^ P.card := by simp
  have h2pairs : 2 * pairs.card ≤ c := by
    rw [card_lt_pairs A]
    have hmul : A.card * (A.card - 1) ≤ l * (l - 1) :=
      Nat.mul_le_mul hAl (Nat.sub_le_sub_right hAl 1)
    exact hmul.trans hlc
  have hcpos : 0 < c := by
    have := two_le_mul_pred hl2
    omega
  have h2c : c * (2 * bad.card) ≤ c * c ^ P.card := by
    calc c * (2 * bad.card)
      _ = 2 * (c * bad.card) := by ring
      _ ≤ 2 * (pairs.card * c ^ P.card) := Nat.mul_le_mul_left 2 hsum
      _ = (2 * pairs.card) * c ^ P.card := by ring
      _ ≤ c * c ^ P.card := Nat.mul_le_mul_right _ h2pairs
  exact Nat.le_of_mul_le_mul_left h2c hcpos

private lemma sunflower_bad_colorings_aux {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (K : Finset (Fin n)) (F : Finset (Finset (Fin n))) :
    ∀ (S : Finset (Fin n)),
      K ⊆ S →
      (∀ A ∈ F, A ⊆ S ∧ A.card ≤ l) →
      IsSunflower F K →
      2 ^ F.card *
        (Finset.univ.filter (fun f : S → Fin c =>
          let ext : Fin n → Fin c := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else ⟨0, by
            have := two_le_mul_pred hl2
            omega⟩
          IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A)).card ≤
        c ^ S.card := by
  have hcpos : 0 < c := by
    have := two_le_mul_pred hl2
    omega
  let dflt : Fin c := ⟨0, hcpos⟩
  induction F using Finset.induction with
  | empty =>
    intro S _ _ _
    simp only [Finset.card_empty, pow_zero, one_mul]
    calc (Finset.univ.filter _).card
      _ ≤ (Finset.univ : Finset (S → Fin c)).card := Finset.card_le_univ _
      _ = c ^ S.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  | @insert A F' hAF' ih =>
    intro S hKS hsub hsf
    let P := A \ K
    let S' := S \ P
    have hKA : K ⊆ A := hsf.1 A (Finset.mem_insert_self A F')
    have hAS : A ⊆ S := (hsub A (Finset.mem_insert_self A F')).1
    have hAl : A.card ≤ l := (hsub A (Finset.mem_insert_self A F')).2
    have hPS : P ⊆ S := Finset.sdiff_subset.trans hAS
    have hKS' : K ⊆ S' := by
      intro x hxK
      exact Finset.mem_sdiff.mpr ⟨hKS hxK, fun hxP => (Finset.mem_sdiff.mp hxP).2 hxK⟩
    have hF'sub : ∀ B ∈ F', B ⊆ S' ∧ B.card ≤ l := by
      intro B hBF'
      have hBinfo := hsub B (Finset.mem_insert_of_mem hBF')
      refine ⟨?_, hBinfo.2⟩
      intro x hxB
      refine Finset.mem_sdiff.mpr ⟨hBinfo.1 hxB, fun hxP => ?_⟩
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hxP).1
      have hxNotK : x ∉ K := (Finset.mem_sdiff.mp hxP).2
      have hBA : B ≠ A := fun h => hAF' (h ▸ hBF')
      have hinter := hsf.2 B (Finset.mem_insert_of_mem hBF') A (Finset.mem_insert_self A F') hBA
      have hxBA : x ∈ B ∩ A := Finset.mem_inter.mpr ⟨hxB, hxA⟩
      rw [hinter] at hxBA
      exact hxNotK hxBA
    have hsf' : IsSunflower F' K := by
      refine ⟨fun B hB => hsf.1 B (Finset.mem_insert_of_mem hB),
        fun B1 hB1 B2 hB2 hne => hsf.2 B1 (Finset.mem_insert_of_mem hB1) B2 (Finset.mem_insert_of_mem hB2) hne⟩
    let extS (f : S → Fin c) : Fin n → Fin c := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else dflt
    let extS' (f' : S' → Fin c) : Fin n → Fin c := fun x => if hx : x ∈ S' then f' ⟨x, hx⟩ else dflt
    let GoodS' := Finset.univ.filter (fun f' : S' → Fin c => IsRainbow (extS' f') K ∧ ∀ B ∈ F', ¬ IsRainbow (extS' f') B)
    let BadS := Finset.univ.filter (fun f : S → Fin c => IsRainbow (extS f) K ∧ ∀ B ∈ insert A F', ¬ IsRainbow (extS f) B)
    let split : (S → Fin c) → (S' → Fin c) × (P → Fin c) :=
      fun f => (fun x => f ⟨x.1, Finset.sdiff_subset x.2⟩, fun y => f ⟨y.1, hPS y.2⟩)
    have hsplit_inj : Function.Injective split := by
      intro f1 f2 hEq
      have h1 : (split f1).1 = (split f2).1 := congrArg Prod.fst hEq
      have h2 : (split f1).2 = (split f2).2 := congrArg Prod.snd hEq
      funext ⟨x, hxS⟩
      by_cases hxP : x ∈ P
      · exact congrFun h2 ⟨x, hxP⟩
      · exact congrFun h1 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxP⟩⟩
    have hpatch_eq : ∀ (f : S → Fin c) (x : Fin n), x ∈ S →
        patch P (extS' (split f).1) (split f).2 x = extS f x := by
      intro f x hxS
      by_cases hxP : x ∈ P
      · simp [patch, hxP, split, extS, hxS]
      · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxP⟩
        simp [patch, hxP, split, extS, extS', hxS, hxS']
    have himg_sub : BadS.image split ⊆
        (GoodS'.sigma (fun f' => Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A))).map
          ⟨fun p => (p.1, p.2), fun p1 p2 h => by cases p1; cases p2; cases h; rfl⟩ := by
      intro pair hpair
      obtain ⟨f, hfBad, rfl⟩ := Finset.mem_image.mp hpair
      have hfK : IsRainbow (extS f) K := (Finset.mem_filter.mp hfBad).2.1
      have hfAll : ∀ B ∈ insert A F', ¬ IsRainbow (extS f) B := (Finset.mem_filter.mp hfBad).2.2
      have hagreeS' : ∀ x ∈ S', extS' (split f).1 x = extS f x := by
        intro x hxS'
        have hxS : x ∈ S := Finset.sdiff_subset hxS'
        simp [extS', extS, split, hxS', hxS]
      have hf'K : IsRainbow (extS' (split f).1) K := by
        intro u hu v hv huv
        rw [hagreeS' u (hKS' hu), hagreeS' v (hKS' hv)]
        exact hfK u hu v hv huv
      have hf'F' : ∀ B ∈ F', ¬ IsRainbow (extS' (split f).1) B := by
        intro B hBF' hrb
        apply hfAll B (Finset.mem_insert_of_mem hBF')
        intro u hu v hv huv
        rw [← hagreeS' u ((hF'sub B hBF').1 hu), ← hagreeS' v ((hF'sub B hBF').1 hv)]
        exact hrb u hu v hv huv
      have hbadA : ¬ IsRainbow (patch P (extS' (split f).1) (split f).2) A := by
        intro hrb
        apply hfAll A (Finset.mem_insert_self A F')
        intro u hu v hv huv
        rw [← hpatch_eq f u (hAS hu), ← hpatch_eq f v (hAS hv)]
        exact hrb u hu v hv huv
      rw [Finset.mem_map]
      refine ⟨⟨(split f).1, (split f).2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'K, hf'F'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadA⟩⟩, rfl⟩
    have h2bad : 2 * BadS.card ≤ GoodS'.card * c ^ P.card := by
      calc 2 * BadS.card
        _ = 2 * (BadS.image split).card := by rw [Finset.card_image_of_injective _ hsplit_inj]
        _ ≤ 2 * (GoodS'.sigma (fun f' => Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A))).card := by
          have := Finset.card_le_card himg_sub
          rw [Finset.card_map] at this
          exact Nat.mul_le_mul_left 2 this
        _ = 2 * ∑ f' ∈ GoodS', (Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A)).card := by
          rw [Finset.card_sigma]
        _ = ∑ f' ∈ GoodS', 2 * (Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A)).card :=
          Finset.mul_sum _ _ _
        _ ≤ ∑ _f' ∈ GoodS', c ^ P.card := by
          refine Finset.sum_le_sum (fun f' hf' => ?_)
          exact bad_ext_bound hl2 hlc A K hKA hAl (extS' f') (Finset.mem_filter.mp hf').2.1
        _ = GoodS'.card * c ^ P.card := by simp
    have hih := ih S' hKS' hF'sub hsf'
    have hcardS : S'.card + P.card = S.card := Finset.card_sdiff_add_card_eq_card hPS
    rw [Finset.card_insert_of_notMem hAF', pow_succ]
    calc 2 ^ F'.card * 2 * BadS.card
      _ = 2 ^ F'.card * (2 * BadS.card) := by ring
      _ ≤ 2 ^ F'.card * (GoodS'.card * c ^ P.card) := Nat.mul_le_mul_left _ h2bad
      _ = (2 ^ F'.card * GoodS'.card) * c ^ P.card := by ring
      _ ≤ c ^ S'.card * c ^ P.card := Nat.mul_le_mul_right _ hih
      _ = c ^ (S'.card + P.card) := (pow_add c S'.card P.card).symm
      _ = c ^ S.card := by rw [hcardS]

private lemma sunflower_bad_colorings {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (K : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hcard : ∀ A ∈ F, A.card ≤ l) (hsf : IsSunflower F K) :
    2 ^ F.card *
      (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).card ≤
      c ^ n := by
  have haux := sunflower_bad_colorings_aux hl2 hlc K F Finset.univ (Finset.subset_univ K)
    (fun A hA => ⟨Finset.subset_univ A, hcard A hA⟩) hsf
  let U : Finset (Fin n) := Finset.univ
  let e : (Fin n → Fin c) → (U → Fin c) := fun f x => f x.1
  have he_inj : Function.Injective e := by
    intro f1 f2 hEq
    funext x
    exact congrFun hEq ⟨x, Finset.mem_univ x⟩
  have hsub : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).image e ⊆
      Finset.univ.filter (fun f : U → Fin c =>
        let ext : Fin n → Fin c := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else ⟨0, by
          have := two_le_mul_pred hl2
          omega⟩
        IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A) := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [e, U] using (Finset.mem_filter.mp hf).2
  have hle : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).card ≤
      (Finset.univ.filter (fun f : U → Fin c =>
        let ext : Fin n → Fin c := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else ⟨0, by
          have := two_le_mul_pred hl2
          omega⟩
        IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A)).card := by
    rw [← Finset.card_image_of_injective _ he_inj]
    exact Finset.card_le_card hsub
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [hcardU] at haux
  exact (Nat.mul_le_mul_left _ hle).trans haux

private lemma single_set_rainbow_ge {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (A : Finset (Fin n)) (hAl : A.card ≤ l) :
    c ^ n ≤ 2 * (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A)).card := by
  have hsf : IsSunflower ({A} : Finset (Finset (Fin n))) ∅ := by
    refine ⟨fun _ _ => Finset.empty_subset _, ?_⟩
    intro X hX Y hY hne
    rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY] at hne
    exact (hne rfl).elim
  have hbad := sunflower_bad_colorings hl2 hlc ∅ {A} (fun X hX => by rw [Finset.mem_singleton.mp hX]; exact hAl) hsf
  simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] at hbad
  have htriv : ∀ f : Fin n → Fin c, IsRainbow f ∅ := by
    intro f u hu; exact (Finset.notMem_empty u hu).elim
  have hfilt : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f ∅ ∧ ¬ IsRainbow f A)) =
      Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A) := by
    ext f; simp [htriv f]
  rw [hfilt] at hbad
  have hdisj : Disjoint (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A))
      (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A)) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact (Finset.mem_filter.mp hf2).2 (Finset.mem_filter.mp hf1).2
  have hun : Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A) ∪
      Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A) = Finset.univ := by
    ext f; simp [em]
  have hpart : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A)).card +
      (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A)).card = c ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  omega

private def posEval {n : ℕ} (M : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∃ A ∈ M, A ⊆ S

private def negEval {n c : ℕ} (M : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Prop :=
  ∃ A ∈ M, IsRainbow f A

private instance {n c : ℕ} (M : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Decidable (negEval M f) := by
  unfold negEval; infer_instance

private lemma exists_plucked {n c l p : ℕ} (hl2 : 2 ≤ l) (hp : 2 ≤ p) (hlc : l * (l - 1) ≤ c) :
    ∀ (sz : ℕ) (M : Finset (Finset (Fin n))),
      M.card ≤ sz →
      (∀ A ∈ M, A.card ≤ l) →
      ∃ M' : Finset (Finset (Fin n)),
        M'.card ≤ l.factorial * (p - 1) ^ l ∧
        (∀ A ∈ M', A.card ≤ l) ∧
        (∀ S : Finset (Fin n), posEval M S → posEval M' S) ∧
        2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f)).card ≤
          M.card * c ^ n := by
  intro sz
  induction sz with
  | zero =>
    intro M hMsz hcard
    have hM0 : M.card = 0 := Nat.eq_zero_of_le_zero hMsz
    refine ⟨M, by omega, hcard, fun _ h => h, ?_⟩
    have hem : Finset.univ.filter (fun f : Fin n → Fin c => negEval M f ∧ ¬ negEval M f) = ∅ := by
      ext f; simp
    rw [hem, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  | succ s ih =>
    intro M hMsz hcard
    by_cases hle : M.card ≤ l.factorial * (p - 1) ^ l
    · refine ⟨M, hle, hcard, fun _ h => h, ?_⟩
      have hem : Finset.univ.filter (fun f : Fin n → Fin c => negEval M f ∧ ¬ negEval M f) = ∅ := by
        ext f; simp
      rw [hem, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · have hgt : l.factorial * (p - 1) ^ l < M.card := Nat.lt_of_not_ge hle
      obtain ⟨F, hFM, K, hFcard, hFsf⟩ := exists_sunflower l p M hp hcard hgt
      let M1 := insert K (M \ F)
      have hM1card : M1.card ≤ M.card - 1 := by
        have h1 : M1.card ≤ (M \ F).card + 1 := Finset.card_insert_le K (M \ F)
        have h2 : (M \ F).card = M.card - F.card := Finset.card_sdiff_of_subset hFM
        have h3 : p ≤ M.card := hFcard ▸ Finset.card_le_card hFM
        omega
      have hM1sz : M1.card ≤ s := by omega
      have hM1el : ∀ A ∈ M1, A.card ≤ l := by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hAsd
        · have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨B, hBF⟩ := hFne
          exact (Finset.card_le_card (hFsf.1 B hBF)).trans (hcard B (hFM hBF))
        · exact hcard A (Finset.mem_sdiff.mp hAsd).1
      obtain ⟨M', hM'card, hM'el, hM'pos, hM'neg⟩ := ih M1 hM1sz hM1el
      have hpos1 : ∀ S : Finset (Fin n), posEval M S → posEval M1 S := by
        intro S ⟨A, hAM, hAS⟩
        by_cases hAF : A ∈ F
        · exact ⟨K, Finset.mem_insert_self K _, (hFsf.1 A hAF).trans hAS⟩
        · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAM, hAF⟩), hAS⟩
      have hneg1_sub : Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f) ⊆
          Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A) := by
        intro f hf
        have ⟨⟨B, hBM1, hrbB⟩, hnotM⟩ := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hBM1 with rfl | hBsd
          · exact hrbB
          · exact (hnotM ⟨B, (Finset.mem_sdiff.mp hBsd).1, hrbB⟩).elim
        · intro A hAF hrbA
          exact hnotM ⟨A, hFM hAF, hrbA⟩
      have hneg1 : 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card ≤ c ^ n := by
        have hb := sunflower_bad_colorings hl2 hlc K F (fun A hA => hcard A (hFM hA)) hFsf
        rw [hFcard] at hb
        exact (Nat.mul_le_mul_left _ (Finset.card_le_card hneg1_sub)).trans hb
      have hneg_tri : Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f) ⊆
          Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f) ∪
          Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f) := by
        intro f hf
        have ⟨hM'f, hnotMf⟩ := (Finset.mem_filter.mp hf).2
        by_cases hM1f : negEval M1 f
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hM1f, hnotMf⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hM'f, hM1f⟩)
      refine ⟨M', hM'card, hM'el, fun S hS => hM'pos S (hpos1 S hS), ?_⟩
      have hMpos : 1 ≤ M.card := by
        have h3 : p ≤ M.card := hFcard ▸ Finset.card_le_card hFM
        omega
      calc 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f)).card
        _ ≤ 2 ^ p * ((Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f)).card +
            (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card) :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hneg_tri).trans (Finset.card_union_le _ _))
        _ = 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f)).card +
            2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card :=
          Nat.mul_add _ _ _
        _ ≤ M1.card * c ^ n + c ^ n := Nat.add_le_add hM'neg hneg1
        _ = (M1.card + 1) * c ^ n := by ring
        _ ≤ M.card * c ^ n := Nat.mul_le_mul_right _ (by omega)

private def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private lemma tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have h : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private lemma edgeIdx_lt {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    edgeIdx i j < n * (n - 1) / 2 := by
  unfold edgeIdx
  have h1 : j * (j - 1) / 2 + i < (j + 1) * j / 2 := by
    rw [tri_succ]; omega
  have h2 : (j + 1) * j / 2 ≤ n * (n - 1) / 2 := by
    have := tri_mono (a := j + 1) (b := n) (by omega)
    simpa using this
  omega

private lemma edgeIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : edgeIdx i1 j1 = edgeIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  unfold edgeIdx at heq
  by_cases hj : j1 = j2
  · subst hj; exact ⟨by omega, rfl⟩
  · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · have hle : (j1 + 1) * j1 / 2 ≤ j2 * (j2 - 1) / 2 := by
        have := tri_mono (a := j1 + 1) (b := j2) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega
    · have hle : (j2 + 1) * j2 / 2 ≤ j1 * (j1 - 1) / 2 := by
        have := tri_mono (a := j2 + 1) (b := j1) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega

private lemma exists_edge_of_lt : ∀ (n w : ℕ), w < n * (n - 1) / 2 →
    ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w := by
  intro n
  induction n with
  | zero => intro w hw; simp at hw
  | succ r ih =>
    intro w hw
    have hr : (r + 1) * r / 2 = r * (r - 1) / 2 + r := tri_succ r
    simp only [Nat.add_sub_cancel] at hw
    rw [hr] at hw
    by_cases hlt : w < r * (r - 1) / 2
    · obtain ⟨i, j, hij, heq⟩ := ih w hlt
      exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, heq⟩
    · refine ⟨⟨w - r * (r - 1) / 2, by omega⟩, ⟨r, by omega⟩, by dsimp; omega, ?_⟩
      unfold edgeIdx
      dsimp
      omega

private noncomputable def wirePair (n : ℕ) (w : Fin (n * (n - 1) / 2)) : Finset (Fin n) :=
  let h := exists_edge_of_lt n w.val w.isLt
  {Classical.choose h, Classical.choose (Classical.choose_spec h)}

private lemma wirePair_spec (n : ℕ) (w : Fin (n * (n - 1) / 2)) :
    ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ wirePair n w = {i, j} := by
  let h := exists_edge_of_lt n w.val w.isLt
  refine ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2, rfl⟩

private def xClique {n : ℕ} (S : Finset (Fin n)) : Fin (n * (n - 1) / 2) → Bool :=
  fun w => decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ i ∈ S ∧ j ∈ S)

private def xColor {n c : ℕ} (f : Fin n → Fin c) : Fin (n * (n - 1) / 2) → Bool :=
  fun w => decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ f i ≠ f j)

private lemma xClique_edge {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (xClique S)).getD (edgeIdx i j) false = true ↔ i ∈ S ∧ j ∈ S := by
  have hlt : edgeIdx i j < n * (n - 1) / 2 := edgeIdx_lt hij j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, xClique, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hij', heq, hi', hj'⟩
    obtain ⟨h1, h2⟩ := edgeIdx_inj hij' hij heq
    have hi : i' = i := Fin.ext h1
    have hj : j' = j := Fin.ext h2
    subst hi; subst hj; exact ⟨hi', hj'⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, j, hij, rfl, hi, hj⟩

private lemma xColor_edge {n c : ℕ} (f : Fin n → Fin c) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (xColor f)).getD (edgeIdx i j) false = true ↔ f i ≠ f j := by
  have hlt : edgeIdx i j < n * (n - 1) / 2 := edgeIdx_lt hij j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, xColor, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hij', heq, hne⟩
    obtain ⟨h1, h2⟩ := edgeIdx_inj hij' hij heq
    have hi : i' = i := Fin.ext h1
    have hj : j' = j := Fin.ext h2
    subst hi; subst hj; exact hne
  · intro hne
    exact ⟨i, j, hij, rfl, hne⟩

private def wiresFrom (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma wiresFrom_len (gs : List Gate) : ∀ x : List Bool, (wiresFrom gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [wiresFrom]
  | cons g gs ih =>
    intro x
    change (wiresFrom gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])).length = x.length + (gs.length + 1)
    rw [ih]
    simp; omega

private lemma wiresFrom_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresFrom (gs1 ++ gs2) x = wiresFrom gs2 (wiresFrom gs1 x) := by
  simp [wiresFrom, List.foldl_append]

private lemma getD_append_singleton {α : Type*} (l : List α) (a d : α) (w : ℕ) :
    (l ++ [a]).getD w d = if w < l.length then l.getD w d else if w = l.length then a else d := by
  by_cases hlt : w < l.length
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : w = l.length
    · subst heq
      simp [List.getD_eq_getElem?_getD]
    · simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

private lemma card_superset_ksets {n k : ℕ} (T : Finset (Fin n)) (hTk : T.card ≤ k) :
    ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => T ⊆ S)).card =
      Nat.choose (n - T.card) (k - T.card) := by
  let lhs := (Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => T ⊆ S)
  let rhs := ((Finset.univ : Finset (Fin n)) \ T).powersetCard (k - T.card)
  have hcard : lhs.card = rhs.card := by
    refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
    · intro S hS
      have hSp := (Finset.mem_filter.mp hS).1
      have hTS := (Finset.mem_filter.mp hS).2
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (by rfl), ?_⟩
      rw [Finset.card_sdiff_of_subset hTS, hSc]
    · intro S1 hS1 S2 hS2 hEq
      have h1 := (Finset.mem_filter.mp hS1).2
      have h2 := (Finset.mem_filter.mp hS2).2
      have := congrArg (· ∪ T) hEq
      rwa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] at this
    · intro R hR
      have hRsub : R ⊆ Finset.univ \ T := (Finset.mem_powersetCard.mp hR).1
      have hRc : R.card = k - T.card := (Finset.mem_powersetCard.mp hR).2
      have hdisj : Disjoint R T := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT
      refine ⟨R ∪ T, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hRc]
      omega
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]

private lemma approx_gates {n c k l p : ℕ}
    (hl2 : 2 ≤ l) (hp : 2 ≤ p) (hlc : l * (l - 1) ≤ c) (_hck : c < k) (hkn : k ≤ n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let m := l.factorial * (p - 1) ^ l
    ∃ (approx : List (Finset (Finset (Fin n))))
      (errPos : Finset (Finset (Fin n)))
      (errNeg : Finset (Fin n → Fin c)),
      approx.length = n * (n - 1) / 2 + gs.length ∧
      (∀ M ∈ approx, M.card ≤ m ∧ ∀ A ∈ M, A.card ≤ l) ∧
      errPos.card ≤ gs.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) ∧
      2 ^ p * errNeg.card ≤ gs.length * (m ^ 2 * c ^ n) ∧
      (∀ S : Finset (Fin n), S.card = k → S ∉ errPos → ∀ w : ℕ,
        (wiresFrom gs (List.ofFn (xClique S))).getD w false = true → posEval (approx.getD w ∅) S) ∧
      (∀ f : Fin n → Fin c, f ∉ errNeg → ∀ w : ℕ,
        negEval (approx.getD w ∅) f → (wiresFrom gs (List.ofFn (xColor f))).getD w false = true) := by
  intro m
  have hm2 : 2 ≤ m := by
    have h1 : 2 ≤ l.factorial := by
      obtain ⟨r, rfl⟩ : ∃ r, l = r + 2 := ⟨l - 2, by omega⟩
      have hrp : 1 ≤ r.factorial := Nat.factorial_pos r
      simp only [Nat.factorial_succ]
      have hmid : 1 ≤ (r + 1) * r.factorial := (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul (by omega) hrp)
      exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul (by omega) hmid)
    have h2 : 1 ≤ (p - 1) ^ l := Nat.one_le_pow l (p - 1) (by omega)
    exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul h1 h2)
  induction gs using List.reverseRecOn with
  | nil =>
    let initA : List (Finset (Finset (Fin n))) := List.ofFn (fun w : Fin (n * (n - 1) / 2) => {wirePair n w})
    refine ⟨initA, ∅, ∅, by simp [initA], ?_, by simp, by simp, ?_, ?_⟩
    · intro M hM
      rw [List.mem_ofFn] at hM
      obtain ⟨w, rfl⟩ := hM
      refine ⟨by simp; omega, ?_⟩
      intro A hA
      rw [Finset.mem_singleton.mp hA]
      obtain ⟨i, j, _, _, hwp⟩ := wirePair_spec n w
      rw [hwp]
      exact (Finset.card_le_two).trans hl2
    · intro S _ _ w hw
      simp only [wiresFrom, List.foldl_nil] at hw
      by_cases hlt : w < n * (n - 1) / 2
      · obtain ⟨i, j, hij, heq, hwp⟩ := wirePair_spec n ⟨w, hlt⟩
        have hgetA : initA.getD w ∅ = {{i, j}} := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hwp]
        rw [hgetA]
        dsimp at heq; rw [← heq, xClique_edge S i j hij] at hw
        refine ⟨{i, j}, Finset.mem_singleton_self _, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact hw.1
        · rw [Finset.mem_singleton.mp hz2]; exact hw.2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hw
        simp [hlt] at hw
    · intro f _ w hw
      simp only [wiresFrom, List.foldl_nil]
      by_cases hlt : w < n * (n - 1) / 2
      · obtain ⟨i, j, hij, heq, hwp⟩ := wirePair_spec n ⟨w, hlt⟩
        have hgetA : initA.getD w ∅ = {{i, j}} := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hwp]
        rw [hgetA] at hw
        obtain ⟨A, hA, hrb⟩ := hw
        rw [Finset.mem_singleton.mp hA] at hrb
        have hneij : i ≠ j := fun h => by subst h; omega
        have hfi : f i ≠ f j := hrb i (Finset.mem_insert_self i _) j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hneij
        dsimp at heq; rw [← heq, xColor_edge f i j hij]
        exact hfi
      · have hgetA : initA.getD w ∅ = ∅ := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
        rw [hgetA] at hw
        obtain ⟨A, hA, _⟩ := hw
        exact (Finset.notMem_empty A hA).elim
  | append_singleton gs g ih =>
    have hgs' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (List.mem_append_left [g] hg')
    have hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 :=
      hgs g (List.mem_append_right gs (List.mem_singleton_self g))
    obtain ⟨approx, errPos, errNeg, hAlen, hAok, hPosc, hNegc, hPosInv, hNegInv⟩ := ih hgs'
    have hget_ok : ∀ u : ℕ, (approx.getD u ∅).card ≤ m ∧ ∀ A ∈ approx.getD u ∅, A.card ≤ l := by
      intro u
      by_cases hu : u < approx.length
      · have hmem : approx.getD u ∅ ∈ approx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
          exact List.getElem_mem hu
        exact hAok _ hmem
      · have hnil : approx.getD u ∅ = ∅ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hu)]; rfl
        rw [hnil]; simp
    have hstep_exists : ∃ (Mnew : Finset (Finset (Fin n)))
        (dPos : Finset (Finset (Fin n)))
        (dNeg : Finset (Fin n → Fin c)),
        (Mnew.card ≤ m ∧ ∀ A ∈ Mnew, A.card ≤ l) ∧
        dPos.card ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) ∧
        2 ^ p * dNeg.card ≤ m ^ 2 * c ^ n ∧
        (∀ S : Finset (Fin n), S.card = k → S ∉ errPos → S ∉ dPos →
          g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xClique S))).getD i false) = true →
          posEval Mnew S) ∧
        (∀ f : Fin n → Fin c, f ∉ errNeg → f ∉ dNeg →
          negEval Mnew f →
          g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xColor f))).getD i false) = true) := by
      have hlen2 : g.inputs.length ≤ 2 := hg.2
      have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1
      match hin : g.inputs with
      | [] =>
        rcases hop with h1 | h2
        · refine ⟨{∅}, ∅, ∅, ⟨by simp; omega, fun A hA => by rw [Finset.mem_singleton.mp hA]; simp⟩,
            by simp, by simp, ?_, ?_⟩
          · intro S _ _ _ _; exact ⟨∅, Finset.mem_singleton_self ∅, Finset.empty_subset S⟩
          · intro f _ _ _; simp [h1, GateOp.eval]
        · refine ⟨∅, ∅, ∅, ⟨by simp, fun A hA => (Finset.notMem_empty A hA).elim⟩,
            by simp, by simp, ?_, ?_⟩
          · intro S _ _ _ hval; simp [h2, GateOp.eval] at hval
          · intro f _ _ ⟨A, hA, _⟩; exact (Finset.notMem_empty A hA).elim
      | [u] =>
        refine ⟨approx.getD u ∅, ∅, ∅, hget_ok u, by simp, by simp, ?_, ?_⟩
        · intro S hSk hS _ hval
          have hu : (wiresFrom gs (List.ofFn (xClique S))).getD u false = true := by
            rcases hop with h1 | h1 <;> simpa [h1, GateOp.eval] using hval
          exact hPosInv S hSk hS u hu
        · intro f hf _ hne
          have hu := hNegInv f hf u hne
          rcases hop with h1 | h1 <;> simpa [h1, GateOp.eval] using hu
      | [u, v] =>
        let Mu := approx.getD u ∅
        let Mv := approx.getD v ∅
        have hMu := hget_ok u
        have hMv := hget_ok v
        rcases hop with h1 | h2
        · let ProdU := (Mu ×ˢ Mv).image (fun ab => ab.1 ∪ ab.2)
          let Keep := ProdU.filter (fun T => T.card ≤ l)
          let Drop := ProdU.filter (fun T => l < T.card)
          have hProd_card : ProdU.card ≤ m ^ 2 := by
            calc ProdU.card
              _ ≤ (Mu ×ˢ Mv).card := Finset.card_image_le
              _ = Mu.card * Mv.card := Finset.card_product Mu Mv
              _ ≤ m * m := Nat.mul_le_mul hMu.1 hMv.1
              _ = m ^ 2 := by ring
          have hKeep_card : Keep.card ≤ m ^ 2 := (Finset.card_filter_le _ _).trans hProd_card
          have hDrop_card : Drop.card ≤ m ^ 2 := (Finset.card_filter_le _ _).trans hProd_card
          obtain ⟨Mnew, hMnew_c, hMnew_el, hMnew_pos, hMnew_neg⟩ :=
            exists_plucked (c := c) hl2 hp hlc Keep.card Keep le_rfl (fun T hT => (Finset.mem_filter.mp hT).2)
          let dPos := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => ∃ T ∈ Drop, T ⊆ S)
          let dNeg := Finset.univ.filter (fun f : Fin n → Fin c => negEval Mnew f ∧ ¬ negEval Keep f)
          have hdPos_card : dPos.card ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := by
            have hsub : dPos ⊆ Drop.biUnion (fun T => ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)) := by
              intro S hS
              have ⟨hSp, T, hTD, hTS⟩ := Finset.mem_filter.mp hS
              exact Finset.mem_biUnion.mpr ⟨T, hTD, Finset.mem_filter.mpr ⟨hSp, hTS⟩⟩
            have hTle : ∀ T ∈ Drop,
                (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)).card ≤
                  Nat.choose (n - (l + 1)) (k - (l + 1)) := by
              intro T hTD
              have hTl : l + 1 ≤ T.card := (Finset.mem_filter.mp hTD).2
              by_cases hTk : T.card ≤ k
              · rw [card_superset_ksets T hTk]
                exact choose_drop_le hkn hTl hTk
              · have hem : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro S hSp hTS
                  have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
                  have := Finset.card_le_card hTS
                  omega
                rw [hem, Finset.card_empty]
                exact Nat.zero_le _
            calc dPos.card
              _ ≤ (Drop.biUnion (fun T => ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S))).card :=
                Finset.card_le_card hsub
              _ ≤ ∑ T ∈ Drop, (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _T ∈ Drop, Nat.choose (n - (l + 1)) (k - (l + 1)) := Finset.sum_le_sum hTle
              _ = Drop.card * Nat.choose (n - (l + 1)) (k - (l + 1)) := by simp
              _ ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := Nat.mul_le_mul_right _ hDrop_card
          refine ⟨Mnew, dPos, dNeg, ⟨hMnew_c, hMnew_el⟩, hdPos_card,
            hMnew_neg.trans (Nat.mul_le_mul_right _ hKeep_card), ?_, ?_⟩
          · intro S hSk hS hSd hval
            simp only [h1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true] at hval
            obtain ⟨A, hAMu, hAS⟩ := hPosInv S hSk hS u hval.1
            obtain ⟨B, hBMv, hBS⟩ := hPosInv S hSk hS v hval.2
            have hUmem : A ∪ B ∈ ProdU :=
              Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hAMu, hBMv⟩, rfl⟩
            have hUsub : A ∪ B ⊆ S := Finset.union_subset hAS hBS
            have hUle : (A ∪ B).card ≤ l := by
              by_contra hgt
              have hlt : l < (A ∪ B).card := Nat.lt_of_not_ge hgt
              apply hSd
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩,
                A ∪ B, Finset.mem_filter.mpr ⟨hUmem, hlt⟩, hUsub⟩
            exact hMnew_pos S ⟨A ∪ B, Finset.mem_filter.mpr ⟨hUmem, hUle⟩, hUsub⟩
          · intro f hf hfd hne
            have hKeepf : negEval Keep f := by
              by_contra hnot
              exact hfd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, hnot⟩)
            obtain ⟨T, hTKeep, hrbT⟩ := hKeepf
            obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hTKeep).1
            have hAMu : A ∈ Mu := (Finset.mem_product.mp hAB).1
            have hBMv : B ∈ Mv := (Finset.mem_product.mp hAB).2
            have hrbA : IsRainbow f A := fun x hx y hy hxy =>
              hrbT x (Finset.mem_union_left B hx) y (Finset.mem_union_left B hy) hxy
            have hrbB : IsRainbow f B := fun x hx y hy hxy =>
              hrbT x (Finset.mem_union_right A hx) y (Finset.mem_union_right A hy) hxy
            have hu := hNegInv f hf u ⟨A, hAMu, hrbA⟩
            have hv := hNegInv f hf v ⟨B, hBMv, hrbB⟩
            simp only [h1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, hu, hv]
        · let U := Mu ∪ Mv
          have hUcard : U.card ≤ m ^ 2 := by
            calc U.card
              _ ≤ Mu.card + Mv.card := Finset.card_union_le Mu Mv
              _ ≤ m + m := Nat.add_le_add hMu.1 hMv.1
              _ = 2 * m := by ring
              _ ≤ m * m := Nat.mul_le_mul_right m hm2
              _ = m ^ 2 := by ring
          have hUel : ∀ A ∈ U, A.card ≤ l := by
            intro A hA
            rcases Finset.mem_union.mp hA with h1 | h2
            · exact hMu.2 A h1
            · exact hMv.2 A h2
          obtain ⟨Mnew, hMnew_c, hMnew_el, hMnew_pos, hMnew_neg⟩ :=
            exists_plucked (c := c) hl2 hp hlc U.card U le_rfl hUel
          let dNeg := Finset.univ.filter (fun f : Fin n → Fin c => negEval Mnew f ∧ ¬ negEval U f)
          refine ⟨Mnew, ∅, dNeg, ⟨hMnew_c, hMnew_el⟩, by simp,
            hMnew_neg.trans (Nat.mul_le_mul_right _ hUcard), ?_, ?_⟩
          · intro S hSk hS _ hval
            simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true] at hval
            rcases hval with hu | hv
            · obtain ⟨A, hAMu, hAS⟩ := hPosInv S hSk hS u hu
              exact hMnew_pos S ⟨A, Finset.mem_union_left Mv hAMu, hAS⟩
            · obtain ⟨B, hBMv, hBS⟩ := hPosInv S hSk hS v hv
              exact hMnew_pos S ⟨B, Finset.mem_union_right Mu hBMv, hBS⟩
          · intro f hf hfd hne
            have hUf : negEval U f := by
              by_contra hnot
              exact hfd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, hnot⟩)
            obtain ⟨A, hAU, hrbA⟩ := hUf
            rcases Finset.mem_union.mp hAU with hAMu | hAMv
            · have hu := hNegInv f hf u ⟨A, hAMu, hrbA⟩
              simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, hu, Bool.true_or]
            · have hv := hNegInv f hf v ⟨A, hAMv, hrbA⟩
              simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, hv, Bool.or_true]
      | _ :: _ :: _ :: _ =>
        simp [hin] at hlen2
    obtain ⟨Mnew, dPos, dNeg, hMnewOk, hdPos_c, hdNeg_c, hStepPos, hStepNeg⟩ := hstep_exists
    refine ⟨approx ++ [Mnew], errPos ∪ dPos, errNeg ∪ dNeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hAlen]; omega
    · intro M hM
      rcases List.mem_append.mp hM with h1 | h2
      · exact hAok M h1
      · rw [List.mem_singleton.mp h2]; exact hMnewOk
    · calc (errPos ∪ dPos).card
        _ ≤ errPos.card + dPos.card := Finset.card_union_le _ _
        _ ≤ gs.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) +
            m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := Nat.add_le_add hPosc hdPos_c
        _ = (gs.length + 1) * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) := by ring
        _ = (gs ++ [g]).length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) := by simp
    · calc 2 ^ p * (errNeg ∪ dNeg).card
        _ ≤ 2 ^ p * (errNeg.card + dNeg.card) := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
        _ = 2 ^ p * errNeg.card + 2 ^ p * dNeg.card := Nat.mul_add _ _ _
        _ ≤ gs.length * (m ^ 2 * c ^ n) + m ^ 2 * c ^ n := Nat.add_le_add hNegc hdNeg_c
        _ = (gs.length + 1) * (m ^ 2 * c ^ n) := by ring
        _ = (gs ++ [g]).length * (m ^ 2 * c ^ n) := by simp
    · intro S hSk hS w hw
      have hS1 : S ∉ errPos := fun h => hS (Finset.mem_union_left dPos h)
      have hS2 : S ∉ dPos := fun h => hS (Finset.mem_union_right errPos h)
      rw [wiresFrom_append] at hw
      change (wiresFrom gs (List.ofFn (xClique S)) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xClique S))).getD i false)]).getD w false = true at hw
      have hWlen : (wiresFrom gs (List.ofFn (xClique S))).length = approx.length := by
        rw [wiresFrom_len, List.length_ofFn, hAlen]
      rw [getD_append_singleton, hWlen] at hw
      rw [getD_append_singleton]
      by_cases hlt : w < approx.length
      · simp only [hlt, ↓reduceIte] at hw ⊢
        exact hPosInv S hSk hS1 w hw
      · simp only [hlt, ↓reduceIte] at hw ⊢
        by_cases heq : w = approx.length
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hStepPos S hSk hS1 hS2 hw
        · simp only [heq, ↓reduceIte] at hw
          exact (Bool.false_ne_true hw).elim
    · intro f hf w hw
      have hf1 : f ∉ errNeg := fun h => hf (Finset.mem_union_left dNeg h)
      have hf2 : f ∉ dNeg := fun h => hf (Finset.mem_union_right errNeg h)
      rw [wiresFrom_append]
      change (wiresFrom gs (List.ofFn (xColor f)) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xColor f))).getD i false)]).getD w false = true
      have hWlen : (wiresFrom gs (List.ofFn (xColor f))).length = approx.length := by
        rw [wiresFrom_len, List.length_ofFn, hAlen]
      rw [getD_append_singleton, hWlen]
      rw [getD_append_singleton] at hw
      by_cases hlt : w < approx.length
      · simp only [hlt, ↓reduceIte] at hw ⊢
        exact hNegInv f hf1 w hw
      · simp only [hlt, ↓reduceIte] at hw ⊢
        by_cases heq : w = approx.length
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hStepNeg f hf1 hf2 hw
        · simp only [heq, ↓reduceIte] at hw
          obtain ⟨A, hA, _⟩ := hw
          exact (Finset.notMem_empty A hA).elim

theorem solve : ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → C.eval (List.ofFn x) = true) → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ f : Fin n → Fin c, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) → C.eval (List.ofFn x) = false) → (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size := by
  intro n c k l C hl2 hlc hck hmono hPos hNeg
  let L := Nat.log 2 n + 1
  let Q := n / (16 * k * l ^ 4 * L ^ 2)
  change Q ^ l ≤ C.size
  by_cases hQ0 : Q = 0
  · rw [hQ0, zero_pow (by omega)]
    exact Nat.zero_le _
  · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
    have hQn : Q * (16 * k * l ^ 4 * L ^ 2) ≤ n := by
      have := Nat.div_mul_le_self n (16 * k * l ^ 4 * L ^ 2)
      exact this
    have hc2 : 2 ≤ c := by
      have := two_le_mul_pred hl2
      omega
    have hk3 : 3 ≤ k := by omega
    have hL1 : 1 ≤ L := by omega
    have hl4 : 16 ≤ l ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ l ^ 4 := Nat.pow_le_pow_left hl2 4
    have hkn_lt : k < n := by
      have h1 : 16 * k * l ^ 4 * L ^ 2 ≤ n := by
        calc 16 * k * l ^ 4 * L ^ 2 = 1 * (16 * k * l ^ 4 * L ^ 2) := by ring
          _ ≤ Q * (16 * k * l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ hQ1
          _ ≤ n := hQn
      have hL2 : 1 ≤ L ^ 2 := (by omega : 1 ≤ 1 * 1).trans (by rw [sq]; exact Nat.mul_le_mul hL1 hL1)
      have h16k : 16 * k * 16 * 1 ≤ 16 * k * l ^ 4 * L ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (16 * k) hl4) hL2
      omega
    have hkn : k ≤ n := Nat.le_of_lt hkn_lt
    have hl1k : l + 1 ≤ k := by
      have := le_mul_pred_of_two_le hl2
      omega
    let p := 1 + 3 * l * L
    have hp2 : 2 ≤ p := by
      have : 6 ≤ 3 * l * L := by nlinarith
      omega
    let m := l.factorial * (p - 1) ^ l
    by_contra hlt_size
    have hsz : C.size ≤ Q ^ l := by omega
    obtain ⟨approx, errPos, errNeg, hAlen, hAok, hPosc, hNegc, hPosInv, hNegInv⟩ :=
      approx_gates (c := c) hl2 hp2 hlc hck hkn C.gates hmono
    have hpm : p - 1 = 3 * l * L := by omega
    have hm_le : m ≤ (3 * l ^ 2 * L) ^ l := by
      calc m = l.factorial * (3 * l * L) ^ l := by simp [m, hpm]
        _ ≤ l ^ l * (3 * l * L) ^ l := Nat.mul_le_mul_right _ (factorial_le_pow l)
        _ = (l * (3 * l * L)) ^ l := (Nat.mul_pow _ _ _).symm
        _ = (3 * l ^ 2 * L) ^ l := by congr 1; ring
    have hm2_le : m ^ 2 ≤ (9 * l ^ 4 * L ^ 2) ^ l := by
      calc m ^ 2 = m * m := by ring
        _ ≤ (3 * l ^ 2 * L) ^ l * (3 * l ^ 2 * L) ^ l := Nat.mul_le_mul hm_le hm_le
        _ = ((3 * l ^ 2 * L) * (3 * l ^ 2 * L)) ^ l := (Nat.mul_pow _ _ _).symm
        _ = (9 * l ^ 4 * L ^ 2) ^ l := by congr 1; ring
    let Mout := approx.getD C.output ∅
    have hMout_ok : Mout.card ≤ m ∧ ∀ A ∈ Mout, A.card ≤ l := by
      by_cases ho : C.output < approx.length
      · have hmem : Mout ∈ approx := by
          dsimp only [Mout]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
          exact List.getElem_mem ho
        exact hAok _ hmem
      · have hnil : Mout = ∅ := by
          dsimp only [Mout]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt ho)]; rfl
        rw [hnil]; simp
    by_cases hMout_em : Mout = ∅
    · have hchoose_pos : 0 < Nat.choose n k := Nat.choose_pos hkn
      have hn_pos : 0 < n := by omega
      have hbase_le : Q * (9 * k * l ^ 4 * L ^ 2) ≤ n := by
        have h916 : 9 * k * l ^ 4 * L ^ 2 ≤ 16 * k * l ^ 4 * L ^ 2 := by
          calc 9 * k * l ^ 4 * L ^ 2 = 9 * (k * l ^ 4 * L ^ 2) := by ring
            _ ≤ 16 * (k * l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 16 * k * l ^ 4 * L ^ 2 := by ring
        exact (Nat.mul_le_mul_left Q h916).trans hQn
      have hnum_lt : C.size * m ^ 2 * k ^ (l + 1) < n ^ (l + 1) := by
        calc C.size * m ^ 2 * k ^ (l + 1)
          _ ≤ Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l * k ^ (l + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hsz hm2_le)
          _ = (Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l * k ^ l) * k := by rw [pow_succ]; ring
          _ = (Q * (9 * l ^ 4 * L ^ 2) * k) ^ l * k := by rw [← Nat.mul_pow, ← Nat.mul_pow]
          _ = (Q * (9 * k * l ^ 4 * L ^ 2)) ^ l * k := by congr 2; ring
          _ ≤ n ^ l * k := Nat.mul_le_mul_right k (Nat.pow_le_pow_left hbase_le l)
          _ < n ^ l * n := Nat.mul_lt_mul_of_pos_left hkn_lt (Nat.pow_pos hn_pos)
          _ = n ^ (l + 1) := (pow_succ n l).symm
      have herr_lt : errPos.card < Nat.choose n k := by
        have hmul : errPos.card * n ^ (l + 1) < Nat.choose n k * n ^ (l + 1) := by
          calc errPos.card * n ^ (l + 1)
            _ ≤ (C.gates.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) * n ^ (l + 1) :=
              Nat.mul_le_mul_right _ hPosc
            _ = (C.size * m ^ 2) * (Nat.choose (n - (l + 1)) (k - (l + 1)) * n ^ (l + 1)) := by
              change (C.size * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) * n ^ (l + 1) = _; ring
            _ ≤ (C.size * m ^ 2) * (Nat.choose n k * k ^ (l + 1)) :=
              Nat.mul_le_mul_left _ (choose_drop_mul_le n k (l + 1) hkn hl1k)
            _ = Nat.choose n k * (C.size * m ^ 2 * k ^ (l + 1)) := by ring
            _ < Nat.choose n k * n ^ (l + 1) := Nat.mul_lt_mul_of_pos_left hnum_lt hchoose_pos
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hcard_k : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hnot_sub : ¬ ((Finset.univ : Finset (Fin n)).powersetCard k ⊆ errPos) := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨S, hSk_mem, hSnot⟩ := Finset.not_subset.mp hnot_sub
      have hSk : S.card = k := (Finset.mem_powersetCard.mp hSk_mem).2
      have hCtrue : C.eval (List.ofFn (xClique S)) = true := by
        apply hPos (xClique S)
        refine ⟨S, hSk, ?_⟩
        intro i hi j hj hij
        exact (xClique_edge S i j hij).mpr ⟨hi, hj⟩
      have hposOut := hPosInv S hSk hSnot C.output hCtrue
      change posEval Mout S at hposOut
      rw [hMout_em] at hposOut
      obtain ⟨A, hA, _⟩ := hposOut
      exact Finset.notMem_empty A hA
    · have hMout_ne : Mout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hMout_em
      obtain ⟨A0, hA0⟩ := hMout_ne
      have hhalf : c ^ n ≤ 2 * (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f)).card := by
        have h1 := single_set_rainbow_ge hl2 hlc A0 (hMout_ok.2 A0 hA0)
        have hsub : Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A0) ⊆
            Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f) := by
          intro f hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, A0, hA0, (Finset.mem_filter.mp hf).2⟩
        exact h1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
      have hQbase : Q * (9 * l ^ 4 * L ^ 2) ≤ n := by
        have h916 : 9 * l ^ 4 * L ^ 2 ≤ 16 * k * l ^ 4 * L ^ 2 := by
          have h9k : 9 ≤ 16 * k := by omega
          calc 9 * l ^ 4 * L ^ 2 = 9 * (l ^ 4 * L ^ 2) := by ring
            _ ≤ (16 * k) * (l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ h9k
            _ = 16 * k * l ^ 4 * L ^ 2 := by ring
        exact (Nat.mul_le_mul_left Q h916).trans hQn
      have hn_lt_2L : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      have h2p_gt : 2 * (C.size * m ^ 2) < 2 ^ p := by
        have h1 : C.size * m ^ 2 ≤ n ^ l := by
          calc C.size * m ^ 2
            _ ≤ Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l := Nat.mul_le_mul hsz hm2_le
            _ = (Q * (9 * l ^ 4 * L ^ 2)) ^ l := (Nat.mul_pow _ _ _).symm
            _ ≤ n ^ l := Nat.pow_le_pow_left hQbase l
        have h2 : n ^ l < (2 ^ L) ^ l := Nat.pow_lt_pow_left hn_lt_2L (by omega)
        have h3 : (2 ^ L) ^ l ≤ 2 ^ (3 * l * L) := by
          rw [← pow_mul]
          have hle_exp : L * l ≤ 3 * l * L := by
            calc L * l = 1 * (l * L) := by ring
              _ ≤ 3 * (l * L) := Nat.mul_le_mul_right (l * L) (by omega)
              _ = 3 * l * L := by ring
          exact Nat.pow_le_pow_right (by omega) hle_exp
        have hlt1 : C.size * m ^ 2 < 2 ^ (3 * l * L) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
        have hp_eq : 2 ^ p = 2 * 2 ^ (3 * l * L) := by
          dsimp only [p]; rw [pow_add, pow_one]
        rw [hp_eq]
        exact Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
      have hc_pow_pos : 0 < c ^ n := Nat.pow_pos (by omega)
      have herr_lt : 2 * errNeg.card < c ^ n := by
        have hmul : 2 ^ p * (2 * errNeg.card) < 2 ^ p * c ^ n := by
          calc 2 ^ p * (2 * errNeg.card)
            _ = 2 * (2 ^ p * errNeg.card) := by ring
            _ ≤ 2 * (C.gates.length * (m ^ 2 * c ^ n)) := Nat.mul_le_mul_left 2 hNegc
            _ = (2 * (C.size * m ^ 2)) * c ^ n := by
              change 2 * (C.size * (m ^ 2 * c ^ n)) = _; ring
            _ < 2 ^ p * c ^ n := Nat.mul_lt_mul_of_pos_right h2p_gt hc_pow_pos
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hcard_lt : errNeg.card < (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f)).card := by
        omega
      have hnot_sub : ¬ (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f) ⊆ errNeg) := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨f, hfMem, hfNot⟩ := Finset.not_subset.mp hnot_sub
      have hneOut : negEval Mout f := (Finset.mem_filter.mp hfMem).2
      have hCtrue : C.eval (List.ofFn (xColor f)) = true := hNegInv f hfNot C.output hneOut
      have hCfalse : C.eval (List.ofFn (xColor f)) = false := by
        apply hNeg (xColor f)
        refine ⟨f, ?_⟩
        intro i j hij hedge
        exact (xColor_edge f i j hij).mp hedge
      rw [hCtrue] at hCfalse
      cases hCfalse

end PEqualNP.Outside.L_clb_237_aux

theorem PEqualNP.Outside.L_clb_237 : ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → C.eval (List.ofFn x) = true) → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ f : Fin n → Fin c, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) → C.eval (List.ofFn x) = false) → (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size :=
  PEqualNP.Outside.L_clb_237_aux.solve
