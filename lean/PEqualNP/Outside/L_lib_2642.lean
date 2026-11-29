import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2642

lemma det_eq_sum_perm_row {h : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin h) (Fin h) R) :
    A.det = ∑ σ : Equiv.Perm (Fin h), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

lemma perm_mem_iff {h : ℕ} {S : Finset (Fin h)} {σ : Equiv.Perm (Fin h)}
    (hfix : ∀ i ∉ S, σ i = i) (i : Fin h) : σ i ∈ S ↔ i ∈ S := by
  constructor
  · intro hσ
    by_contra hi
    rw [hfix i hi] at hσ
    exact hi hσ
  · intro hi
    by_contra hσ
    have h1 : σ (σ i) = σ i := hfix (σ i) hσ
    have h2 : σ i = i := σ.injective h1
    rw [h2] at hσ
    exact hσ hi

lemma perm_inv_mem_iff {h : ℕ} {S : Finset (Fin h)} {σ : Equiv.Perm (Fin h)}
    (hfix : ∀ i ∉ S, σ i = i) (i : Fin h) : σ⁻¹ i ∈ S ↔ i ∈ S := by
  have := perm_mem_iff hfix (σ⁻¹ i)
  simpa using this.symm

lemma perm_inv_fix {h : ℕ} {S : Finset (Fin h)} {σ : Equiv.Perm (Fin h)}
    (hfix : ∀ i ∉ S, σ i = i) {i : Fin h} (hi : i ∉ S) : σ⁻¹ i = i := by
  apply σ.injective
  simpa using (hfix i hi).symm

lemma perm_sum_eq {h : ℕ} {S : Finset (Fin h)} {σ : Equiv.Perm (Fin h)}
    (hfix : ∀ i ∉ S, σ i = i) (f : Fin h → ℤ) :
    ∑ i ∈ S, f (σ i) = ∑ i ∈ S, f i := by
  refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
  · intro i hi
    exact (perm_mem_iff hfix i).mpr hi
  · intro i₁ _ i₂ _ h12
    exact σ.injective h12
  · intro j hj
    exact ⟨σ⁻¹ j, (perm_inv_mem_iff hfix j).mpr hj, by simp⟩
  · intro i _
    rfl

lemma cyclePerm {h : ℕ} (g : ℕ → Fin h) (d : ℕ) (hd : 0 < d) (hloop : g d = g 0)
    (hinj : ∀ i < d, ∀ j < d, g i = g j → i = j) :
    ∃ (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h)),
      T = (Finset.range d).image g ∧
      T.Nonempty ∧
      T.card = d ∧
      (∀ x ∉ T, ρ x = x) ∧
      (∀ r < d, ρ (g r) = g (r + 1)) ∧
      (∀ f : Fin h → ℤ, ∑ x ∈ T, f x = ∑ r ∈ Finset.range d, f (g r)) := by
  classical
  let T : Finset (Fin h) := (Finset.range d).image g
  have hmem : ∀ x, x ∈ T ↔ ∃ r < d, g r = x := by
    intro x
    simp [T]
  let fwd : Fin h → Fin h := fun x =>
    if hx : ∃ r < d, g r = x then g ((Classical.choose hx + 1) % d) else x
  let bwd : Fin h → Fin h := fun x =>
    if hx : ∃ r < d, g r = x then g ((Classical.choose hx + d - 1) % d) else x
  have hfwd_g : ∀ r < d, fwd (g r) = g ((r + 1) % d) := by
    intro r hr
    have hx : ∃ k < d, g k = g r := ⟨r, hr, rfl⟩
    simp only [fwd, hx, ↓reduceDIte]
    have hch := Classical.choose_spec hx
    have heq : Classical.choose hx = r := hinj _ hch.1 r hr hch.2
    rw [heq]
  have hbwd_g : ∀ r < d, bwd (g r) = g ((r + d - 1) % d) := by
    intro r hr
    have hx : ∃ k < d, g k = g r := ⟨r, hr, rfl⟩
    simp only [bwd, hx, ↓reduceDIte]
    have hch := Classical.choose_spec hx
    have heq : Classical.choose hx = r := hinj _ hch.1 r hr hch.2
    rw [heq]
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    by_cases hx : ∃ r < d, g r = x
    · rcases hx with ⟨r, hr, rfl⟩
      rw [hfwd_g r hr, hbwd_g _ (Nat.mod_lt _ hd)]
      congr 1
      have h1 : (r + 1) % d + d - 1 = (if r + 1 = d then d - 1 else r + d) := by
        by_cases hlt : r + 1 < d
        · have hne : r + 1 ≠ d := by omega
          rw [Nat.mod_eq_of_lt hlt]
          simp only [hne, ↓reduceIte]
          omega
        · have heq : r + 1 = d := by omega
          rw [heq, Nat.mod_self]
          simp only [↓reduceIte]
          omega
      rw [h1]
      split_ifs with h2
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · simp only [fwd, bwd, hx, ↓reduceDIte]
  have hright : Function.RightInverse bwd fwd := by
    intro x
    by_cases hx : ∃ r < d, g r = x
    · rcases hx with ⟨r, hr, rfl⟩
      rw [hbwd_g r hr, hfwd_g _ (Nat.mod_lt _ hd)]
      congr 1
      by_cases hr0 : r = 0
      · subst hr0
        have h1 : (0 + d - 1) % d = d - 1 := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : d - 1 + 1 = d := by omega
        rw [h2, Nat.mod_self]
      · have h1 : (r + d - 1) % d = r - 1 := by
          have : r + d - 1 = (r - 1) + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : r - 1 + 1 = r := by omega
        rw [h2, Nat.mod_eq_of_lt hr]
    · simp only [fwd, bwd, hx, ↓reduceDIte]
  let ρ : Equiv.Perm (Fin h) := ⟨fwd, bwd, hleft, hright⟩
  refine ⟨T, ρ, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨g 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd, rfl⟩⟩
  · rw [Finset.card_image_of_injOn]
    · exact Finset.card_range d
    · intro i hi j hj hij
      exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij
  · intro x hx
    have hnx : ¬∃ r < d, g r = x := by rwa [← hmem]
    change fwd x = x
    simp only [fwd, hnx, ↓reduceDIte]
  · intro r hr
    change fwd (g r) = g (r + 1)
    rw [hfwd_g r hr]
    by_cases hlt : r + 1 < d
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : r + 1 = d := by omega
      rw [heq, Nat.mod_self, hloop]
  · intro f
    rw [Finset.sum_image]
    intro i hi j hj hij
    exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij

lemma exists_cycle_of_balanced {h : ℕ} (m : Fin h → Fin h → ℕ)
    (hbal : ∀ v, ∑ j, m v j = ∑ i, m i v)
    (hpos : 0 < ∑ i, ∑ j, m i j) :
    ∃ (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h)),
      T.Nonempty ∧ (∀ x ∉ T, ρ x = x) ∧ (∀ x ∈ T, 0 < m x (ρ x)) := by
  classical
  have hv0 : ∃ v₀ : Fin h, 0 < ∑ j, m v₀ j := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i, ∑ j, m i j = 0 :=
      Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
    omega
  rcases hv0 with ⟨v₀, hv₀⟩
  have hex_out : ∀ v, 0 < ∑ j, m v j → ∃ j, 0 < m v j := by
    intro v hv
    by_contra hall
    push Not at hall
    have : ∑ j, m v j = 0 :=
      Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
    omega
  have hstep_ex : ∀ u v, 0 < m u v → ∃ w, 0 < m v w := by
    intro u v huv
    apply hex_out v
    rw [hbal v]
    have hle : m u v ≤ ∑ i, m i v :=
      Finset.single_le_sum (f := fun i => m i v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  let step : Fin h → Fin h := fun v =>
    if hv : ∃ w, 0 < m v w then Classical.choose hv else v
  let f : ℕ → Fin h := fun t => step^[t] v₀
  have hf_edge : ∀ t, 0 < m (f t) (f (t + 1)) := by
    intro t
    induction t with
    | zero =>
      have hv : ∃ w, 0 < m v₀ w := hex_out v₀ hv₀
      have h1 : f 0 = v₀ := rfl
      have h2 : f 1 = step v₀ := rfl
      rw [h1, h2]
      simp only [step, hv, ↓reduceDIte]
      exact Classical.choose_spec hv
    | succ t ih =>
      have hv : ∃ w, 0 < m (f (t + 1)) w := hstep_ex (f t) (f (t + 1)) ih
      have hnext : f (t + 2) = step (f (t + 1)) := Function.iterate_succ_apply' step (t + 1) v₀
      rw [hnext]
      simp only [step, hv, ↓reduceDIte]
      exact Classical.choose_spec hv
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, f a = f (a + d) := by
    have hcard : Fintype.card (Fin h) < Fintype.card (Fin (h + 1)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (h + 1) => f i.val) hcard with
      ⟨i, j, hne, heq⟩
    have hne' : i.val ≠ j.val := fun h' => hne (Fin.ext h')
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · refine ⟨j.val - i.val, by omega, i.val, ?_⟩
      have : i.val + (j.val - i.val) = j.val := by omega
      rw [this]
      exact heq
    · refine ⟨i.val - j.val, by omega, j.val, ?_⟩
      have : j.val + (i.val - j.val) = i.val := by omega
      rw [this]
      exact heq.symm
  let d := Nat.find hrep
  have hd_spec := Nat.find_spec hrep
  have hd_pos : 0 < d := hd_spec.1
  rcases hd_spec.2 with ⟨a, ha⟩
  have hinj : ∀ i < d, ∀ j < d, f (a + i) = f (a + j) → i = j := by
    intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_d : j - i < d := by omega
      have hnot := Nat.find_min hrep hlt_d
      apply hnot
      refine ⟨by omega, a + i, ?_⟩
      have : a + i + (j - i) = a + j := by omega
      rw [this]
      exact hij
    · have hlt_d : i - j < d := by omega
      have hnot := Nat.find_min hrep hlt_d
      apply hnot
      refine ⟨by omega, a + j, ?_⟩
      have : a + j + (i - j) = a + i := by omega
      rw [this]
      exact hij.symm
  have hloop : f (a + d) = f (a + 0) := by simpa using ha.symm
  rcases cyclePerm (fun r => f (a + r)) d hd_pos hloop hinj with
    ⟨T, ρ, hT_eq, hTne, _, hfix, hρ, _⟩
  refine ⟨T, ρ, hTne, hfix, ?_⟩
  intro x hx
  rw [hT_eq] at hx
  rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  have hr' : r < d := Finset.mem_range.mp hr
  rw [hρ r hr']
  have : a + (r + 1) = (a + r) + 1 := by omega
  rw [this]
  exact hf_edge (a + r)

lemma sub_cycle_props {h : ℕ} (m : Fin h → Fin h → ℕ)
    (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h))
    (hfix : ∀ x ∉ T, ρ x = x) (hge : ∀ x ∈ T, 0 < m x (ρ x)) :
    let m' : Fin h → Fin h → ℕ := fun i j => if i ∈ T ∧ ρ i = j then m i j - 1 else m i j
    (∀ i, ∑ j, m' i j + (if i ∈ T then 1 else 0) = ∑ j, m i j) ∧
    (∀ j, ∑ i, m' i j + (if j ∈ T then 1 else 0) = ∑ i, m i j) ∧
    (∑ i, ∑ j, m' i j) + T.card = ∑ i, ∑ j, m i j ∧
    (∀ w : Fin h → ℤ,
      (∑ i, ∑ j, (m' i j : ℤ) * w i) + (∑ i ∈ T, w i) = ∑ i, ∑ j, (m i j : ℤ) * w i) := by
  classical
  intro m'
  have hout : ∀ i, ∑ j, m' i j + (if i ∈ T then 1 else 0) = ∑ j, m i j := by
    intro i
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte]
      have hsplit1 : ∑ j, m' i j = m' i (ρ i) + ∑ j ∈ Finset.univ.erase (ρ i), m' i j :=
        (Finset.add_sum_erase Finset.univ (fun j => m' i j) (Finset.mem_univ (ρ i))).symm
      have hsplit2 : ∑ j, m i j = m i (ρ i) + ∑ j ∈ Finset.univ.erase (ρ i), m i j :=
        (Finset.add_sum_erase Finset.univ (fun j => m i j) (Finset.mem_univ (ρ i))).symm
      have hsum_eq : ∑ j ∈ Finset.univ.erase (ρ i), m' i j =
          ∑ j ∈ Finset.univ.erase (ρ i), m i j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ ρ i := (Finset.mem_erase.mp hj).1
        simp [m', Ne.symm hne]
      have hm'_at : m' i (ρ i) = m i (ρ i) - 1 := by simp [m', hi]
      have hpos : 0 < m i (ρ i) := hge i hi
      rw [hsplit1, hsplit2, hsum_eq, hm'_at]
      omega
    · simp only [hi, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl
      intro j _
      simp [m', hi]
  have hin : ∀ j, ∑ i, m' i j + (if j ∈ T then 1 else 0) = ∑ i, m i j := by
    intro j
    by_cases hj : j ∈ T
    · simp only [hj, ↓reduceIte]
      have hinv_mem : ρ⁻¹ j ∈ T := (perm_inv_mem_iff hfix j).mpr hj
      have hsplit1 : ∑ i, m' i j = m' (ρ⁻¹ j) j + ∑ i ∈ Finset.univ.erase (ρ⁻¹ j), m' i j :=
        (Finset.add_sum_erase Finset.univ (fun i => m' i j) (Finset.mem_univ (ρ⁻¹ j))).symm
      have hsplit2 : ∑ i, m i j = m (ρ⁻¹ j) j + ∑ i ∈ Finset.univ.erase (ρ⁻¹ j), m i j :=
        (Finset.add_sum_erase Finset.univ (fun i => m i j) (Finset.mem_univ (ρ⁻¹ j))).symm
      have hsum_eq : ∑ i ∈ Finset.univ.erase (ρ⁻¹ j), m' i j =
          ∑ i ∈ Finset.univ.erase (ρ⁻¹ j), m i j := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ ρ⁻¹ j := (Finset.mem_erase.mp hi).1
        have hne' : ρ i ≠ j := fun h => hne (by rw [← h]; simp)
        simp [m', hne']
      have hm'_at : m' (ρ⁻¹ j) j = m (ρ⁻¹ j) j - 1 := by
        have hρinv : ρ (ρ⁻¹ j) = j := by simp
        simp only [m', hinv_mem, hρinv, and_self, ↓reduceIte]
      have hpos : 0 < m (ρ⁻¹ j) j := by
        simpa using hge (ρ⁻¹ j) hinv_mem
      rw [hsplit1, hsplit2, hsum_eq, hm'_at]
      omega
    · simp only [hj, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      have hcond : ¬(i ∈ T ∧ ρ i = j) := by
        rintro ⟨hi, hρ⟩
        exact hj (hρ ▸ (perm_mem_iff hfix i).mpr hi)
      simp [m', hcond]
  have htot : (∑ i, ∑ j, m' i j) + T.card = ∑ i, ∑ j, m i j := by
    have hcard : T.card = ∑ i : Fin h, (if i ∈ T then 1 else 0) := by
      simp
    rw [hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hout i)
  have hwt : ∀ w : Fin h → ℤ,
      (∑ i, ∑ j, (m' i j : ℤ) * w i) + (∑ i ∈ T, w i) = ∑ i, ∑ j, (m i j : ℤ) * w i := by
    intro w
    have hT : ∑ i ∈ T, w i = ∑ i : Fin h, (if i ∈ T then (1 : ℤ) else 0) * w i := by
      simp
    rw [hT, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
    congr 1
    have h1 := hout i
    have h2 : ((∑ j, m' i j + (if i ∈ T then 1 else 0) : ℕ) : ℤ) = ((∑ j, m i j : ℕ) : ℤ) := by
      exact_mod_cast h1
    push_cast at h2
    split_ifs at h2 ⊢ <;> simpa using h2
  exact ⟨hout, hin, htot, hwt⟩

lemma balanced_weight_bound {h : ℕ} (E : Fin h → Fin h → Prop) (w : Fin h → ℤ)
    (S : Finset (Fin h)) (hSne : S.Nonempty) (hWneg : ∑ i ∈ S, w i < 0)
    (hmin_cyc : ∀ (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h)),
      T.Nonempty → T.card < S.card → (∀ i ∉ T, ρ i = i) → (∀ i ∈ T, E i (ρ i)) →
      0 ≤ ∑ i ∈ T, w i) :
    ∀ N : ℕ, ∀ m : Fin h → Fin h → ℕ,
      (∑ i, ∑ j, m i j) = N →
      (∀ i j, 0 < m i j → i ∈ S ∧ j ∈ S ∧ E i j) →
      (∀ v, ∑ j, m v j = ∑ i, m i v) →
      ((N / S.card : ℕ) : ℤ) * (∑ i ∈ S, w i) ≤ ∑ i, ∑ j, (m i j : ℤ) * w i := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m hN hsupp hbal
    by_cases hN0 : N = 0
    · subst hN0
      have hm0 : ∀ i j, m i j = 0 := by
        intro i j
        have h1 : m i j ≤ ∑ j', m i j' :=
          Finset.single_le_sum (f := fun j' => m i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have h2 : ∑ j', m i j' ≤ ∑ i', ∑ j', m i' j' :=
          Finset.single_le_sum (f := fun i' => ∑ j', m i' j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      simp [hm0]
    · have hNpos : 0 < ∑ i, ∑ j, m i j := by omega
      rcases exists_cycle_of_balanced m hbal hNpos with ⟨T, ρ, hTne, hfix, hge⟩
      let m' : Fin h → Fin h → ℕ := fun i j => if i ∈ T ∧ ρ i = j then m i j - 1 else m i j
      have hsub := sub_cycle_props m T ρ hfix hge
      rcases hsub with ⟨hout, hin, htot, hwt⟩
      change ∀ i, ∑ j, m' i j + (if i ∈ T then 1 else 0) = ∑ j, m i j at hout
      change ∀ j, ∑ i, m' i j + (if j ∈ T then 1 else 0) = ∑ i, m i j at hin
      change (∑ i, ∑ j, m' i j) + T.card = ∑ i, ∑ j, m i j at htot
      change ∀ w : Fin h → ℤ,
        (∑ i, ∑ j, (m' i j : ℤ) * w i) + (∑ i ∈ T, w i) = ∑ i, ∑ j, (m i j : ℤ) * w i at hwt
      have hTsub : T ⊆ S := by
        intro x hx
        exact (hsupp x (ρ x) (hge x hx)).1
      have hTE : ∀ x ∈ T, E x (ρ x) := fun x hx => (hsupp x (ρ x) (hge x hx)).2.2
      have hTcard_pos : 0 < T.card := Finset.card_pos.mpr hTne
      have hScard_pos : 0 < S.card := Finset.card_pos.mpr hSne
      have hTcard_le : T.card ≤ S.card := Finset.card_le_card hTsub
      have hm'_supp : ∀ i j, 0 < m' i j → i ∈ S ∧ j ∈ S ∧ E i j := by
        intro i j hij
        apply hsupp i j
        dsimp only [m'] at hij
        split_ifs at hij <;> omega
      have hm'_bal : ∀ v, ∑ j, m' v j = ∑ i, m' i v := by
        intro v
        have h1 := hout v
        have h2 := hin v
        have h3 := hbal v
        omega
      let N' := ∑ i, ∑ j, m' i j
      have hN'_lt : N' < N := by omega
      have hIH := ih N' hN'_lt m' rfl hm'_supp hm'_bal
      have hwt_eq : ∑ i, ∑ j, (m i j : ℤ) * w i = (∑ i, ∑ j, (m' i j : ℤ) * w i) + ∑ i ∈ T, w i :=
        (hwt w).symm
      rw [hwt_eq]
      rcases lt_or_eq_of_le hTcard_le with hlt | heq
      · have hTw_nonneg : 0 ≤ ∑ i ∈ T, w i := hmin_cyc T ρ hTne hlt hfix hTE
        have hdiv_le : N' / S.card ≤ N / S.card := Nat.div_le_div_right (by omega)
        have hdiv_le_z : ((N' / S.card : ℕ) : ℤ) ≤ ((N / S.card : ℕ) : ℤ) := by
          exact_mod_cast hdiv_le
        have hmul_le : ((N / S.card : ℕ) : ℤ) * (∑ i ∈ S, w i) ≤
            ((N' / S.card : ℕ) : ℤ) * (∑ i ∈ S, w i) :=
          mul_le_mul_of_nonpos_right hdiv_le_z (le_of_lt hWneg)
        linarith
      · have hTeq : T = S := Finset.eq_of_subset_of_card_le hTsub (by omega)
        rw [hTeq]
        have hN_eq : N = N' + S.card := by omega
        have hdiv : N / S.card = N' / S.card + 1 := by
          rw [hN_eq, Nat.add_div_right _ hScard_pos]
        rw [hdiv, Nat.cast_add, Nat.cast_one]
        linarith

lemma minimal_neg_cycle_transitive {h : ℕ} (E : Fin h → Fin h → Prop) (w : Fin h → ℤ)
    (S : Finset (Fin h)) (σ : Equiv.Perm (Fin h))
    (_hSne : S.Nonempty) (hfix : ∀ i ∉ S, σ i = i) (hE : ∀ i ∈ S, E i (σ i))
    (hWneg : ∑ i ∈ S, w i < 0)
    (hmin_cyc : ∀ (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h)),
      T.Nonempty → T.card < S.card → (∀ i ∉ T, ρ i = i) → (∀ i ∈ T, E i (ρ i)) →
      0 ≤ ∑ i ∈ T, w i) :
    ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℕ, (σ ^ k) u = v := by
  classical
  intro u hu
  have hpow_mem : ∀ k : ℕ, (σ ^ k) u ∈ S := by
    intro k
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (perm_mem_iff hfix _).mpr ih
  have hper : ∃ m : ℕ, 0 < m ∧ m ≤ h ∧ (σ ^ m) u = u := by
    have hcard : Fintype.card (Fin h) < Fintype.card (Fin (h + 1)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (h + 1) => (σ ^ i.val) u) hcard with
      ⟨i, j, hne, heq⟩
    have hne' : i.val ≠ j.val := fun h' => hne (Fin.ext h')
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
      apply (σ ^ i.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have : i.val + (j.val - i.val) = j.val := by omega
      rw [this]
      exact heq.symm
    · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
      apply (σ ^ j.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have : j.val + (i.val - j.val) = i.val := by omega
      rw [this]
      exact heq
  rcases hper with ⟨m, hm_pos, hm_le, hm_eq⟩
  have hpow_mod : ∀ k : ℕ, (σ ^ k) u = (σ ^ (k % m)) u := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hlt : k < m
      · rw [Nat.mod_eq_of_lt hlt]
      · have hsub : k - m < k := by omega
        have h1 : (σ ^ k) u = (σ ^ (k - m)) ((σ ^ m) u) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          have : k - m + m = k := by omega
          rw [this]
        rw [h1, hm_eq, ih (k - m) hsub]
        have : (k - m) % m = k % m := by
          have hk : k = (k - m) + m := by omega
          conv_rhs => rw [hk, Nat.add_mod_right]
        rw [this]
  let T : Finset (Fin h) := (Finset.range m).image (fun k => (σ ^ k) u)
  have hTne : T.Nonempty := ⟨u, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, by simp⟩⟩
  have hTsub : T ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact hpow_mem k
  have hT_σ : ∀ x, x ∈ T ↔ σ x ∈ T := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have h1 : σ ((σ ^ k) u) = (σ ^ (k + 1)) u := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h1, hpow_mod (k + 1)]
      exact Finset.mem_image.mpr ⟨(k + 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), rfl⟩
    · intro hσx
      rcases Finset.mem_image.mp hσx with ⟨k, _, hk⟩
      have h1 : x = (σ ^ (k + m - 1)) u := by
        apply σ.injective
        rw [← hk]
        have h2 : σ ((σ ^ (k + m - 1)) u) = (σ ^ (k + m)) u := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          have : k + m - 1 + 1 = k + m := by omega
          rw [this]
        rw [h2, pow_add, Equiv.Perm.mul_apply, hm_eq]
      rw [h1, hpow_mod (k + m - 1)]
      exact Finset.mem_image.mpr ⟨(k + m - 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), rfl⟩
  have hT_inv : ∀ x, x ∈ T ↔ σ⁻¹ x ∈ T := by
    intro x
    simpa using (hT_σ (σ⁻¹ x)).symm
  have hTeqS : T = S := by
    by_contra hne
    have hdiff_ne : (S \ T).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.Subset.antisymm hTsub hempty)
    have hT_lt : T.card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hne⟩)
    have hdiff_lt : (S \ T).card < S.card := by
      have hadd := Finset.card_sdiff_add_card_eq_card hTsub
      have hTp : 0 < T.card := Finset.card_pos.mpr hTne
      omega
    let σ₁ : Equiv.Perm (Fin h) :=
      ⟨fun x => if x ∈ T then σ x else x,
       fun x => if x ∈ T then σ⁻¹ x else x,
       by
         intro x
         by_cases hx : x ∈ T
         · have hσx : σ x ∈ T := (hT_σ x).mp hx
           simp only [hx, hσx, ↓reduceIte]
           exact Equiv.symm_apply_apply σ x
         · simp only [hx, ↓reduceIte],
       by
         intro x
         by_cases hx : x ∈ T
         · have hix : σ⁻¹ x ∈ T := (hT_inv x).mp hx
           simp only [hx, hix, ↓reduceIte]
           exact Equiv.apply_symm_apply σ x
         · simp only [hx, ↓reduceIte]⟩
    let σ₂ : Equiv.Perm (Fin h) :=
      ⟨fun x => if x ∈ S \ T then σ x else x,
       fun x => if x ∈ S \ T then σ⁻¹ x else x,
       by
         intro x
         by_cases hx : x ∈ S \ T
         · have hσx : σ x ∈ S \ T := by
             rw [Finset.mem_sdiff] at hx ⊢
             exact ⟨(perm_mem_iff hfix x).mpr hx.1, fun h => hx.2 ((hT_σ x).mpr h)⟩
           simp only [hx, hσx, ↓reduceIte]
           exact Equiv.symm_apply_apply σ x
         · simp only [hx, ↓reduceIte],
       by
         intro x
         by_cases hx : x ∈ S \ T
         · have hix : σ⁻¹ x ∈ S \ T := by
             rw [Finset.mem_sdiff] at hx ⊢
             exact ⟨(perm_inv_mem_iff hfix x).mpr hx.1, fun h => hx.2 ((hT_inv x).mpr h)⟩
           simp only [hx, hix, ↓reduceIte]
           exact Equiv.apply_symm_apply σ x
         · simp only [hx, ↓reduceIte]⟩
    have h1 : 0 ≤ ∑ i ∈ T, w i :=
      hmin_cyc T σ₁ hTne hT_lt
        (fun i hi => by simp only [σ₁, Equiv.coe_fn_mk, hi, ↓reduceIte])
        (fun i hi => by
          have : σ₁ i = σ i := by simp only [σ₁, Equiv.coe_fn_mk, hi, ↓reduceIte]
          rw [this]
          exact hE i (hTsub hi))
    have h2 : 0 ≤ ∑ i ∈ S \ T, w i :=
      hmin_cyc (S \ T) σ₂ hdiff_ne hdiff_lt
        (fun i hi => by simp only [σ₂, Equiv.coe_fn_mk, hi, ↓reduceIte])
        (fun i hi => by
          have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
          have : σ₂ i = σ i := by simp only [σ₂, Equiv.coe_fn_mk, hi, ↓reduceIte]
          rw [this]
          exact hE i hiS)
    have hsum : (∑ i ∈ S \ T, w i) + (∑ i ∈ T, w i) = ∑ i ∈ S, w i :=
      Finset.sum_sdiff hTsub
    linarith
  intro v hv
  rw [← hTeqS] at hv
  rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

lemma minimal_neg_cycle_unique {h : ℕ} (E : Fin h → Fin h → Prop) (w : Fin h → ℤ)
    (S : Finset (Fin h)) (σ : Equiv.Perm (Fin h))
    (hSne : S.Nonempty) (hfix : ∀ i ∉ S, σ i = i) (hE : ∀ i ∈ S, E i (σ i))
    (hWneg : ∑ i ∈ S, w i < 0)
    (hmin_cyc : ∀ (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h)),
      T.Nonempty → T.card < S.card → (∀ i ∉ T, ρ i = i) → (∀ i ∈ T, E i (ρ i)) →
      0 ≤ ∑ i ∈ T, w i)
    (τ : Equiv.Perm (Fin h)) (hτfix : ∀ i ∉ S, τ i = i) (hτE : ∀ i ∈ S, E i (τ i)) :
    τ = σ := by
  classical
  by_contra hne
  have hex_u : ∃ u ∈ S, τ u ≠ σ u := by
    by_contra hall
    push Not at hall
    apply hne
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ S
    · exact hall i hi
    · rw [hτfix i hi, hfix i hi]
  rcases hex_u with ⟨u, huS, hu_ne⟩
  have hτuS : τ u ∈ S := (perm_mem_iff hτfix u).mpr huS
  have hσuS : σ u ∈ S := (perm_mem_iff hfix u).mpr huS
  have htrans := minimal_neg_cycle_transitive E w S σ hSne hfix hE hWneg hmin_cyc
  have horb : ∃ k : ℕ, (σ ^ k) (τ u) = u := htrans (τ u) hτuS u huS
  let k := Nat.find horb
  have hk_eq : (σ ^ k) (τ u) = u := Nat.find_spec horb
  let d := k + 1
  let g : ℕ → Fin h := fun r => if r = 0 then u else (σ ^ (r - 1)) (τ u)
  have hg_loop : g d = g 0 := by
    simp [g, d, hk_eq]
  have hg_inj : ∀ i < d, ∀ j < d, g i = g j → i = j := by
    intro i hi j hj hij
    by_contra hneij
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi hij.symm (Ne.symm hneij) (by omega)
    by_cases hi0 : i = 0
    · subst hi0
      have hj0 : j ≠ 0 := by omega
      simp only [g, ↓reduceIte, hj0] at hij
      have hlt_k : j - 1 < k := by omega
      exact Nat.find_min horb hlt_k hij.symm
    · have hj0 : j ≠ 0 := by omega
      simp only [g, hi0, hj0, ↓reduceIte] at hij
      have hlt_k : k - (j - i) < k := by omega
      apply Nat.find_min horb hlt_k
      have h1 : k - (j - i) = (k - (j - 1)) + (i - 1) := by omega
      have h2 : (k - (j - 1)) + (j - 1) = k := by omega
      rw [h1, pow_add, Equiv.Perm.mul_apply, hij, ← Equiv.Perm.mul_apply, ← pow_add, h2]
      exact hk_eq
  rcases cyclePerm g d (by omega) hg_loop hg_inj with
    ⟨D₁, ρ₁, hD₁_eq, hD₁_ne, hD₁_card, hρ₁_fix, hρ₁_step, _⟩
  have hD₁_sub : D₁ ⊆ S := by
    intro x hx
    rw [hD₁_eq] at hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    by_cases hr0 : r = 0
    · simpa [g, hr0] using huS
    · simp only [g, hr0, ↓reduceIte]
      have hmem : ∀ n : ℕ, (σ ^ n) (τ u) ∈ S := by
        intro n
        induction n with
        | zero => simpa using hτuS
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact (perm_mem_iff hfix _).mpr ih
      exact hmem (r - 1)
  have hσu_not_D₁ : σ u ∉ D₁ := by
    intro hmem
    rw [hD₁_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨r, hr, hgr⟩
    have hr' : r < k + 1 := Finset.mem_range.mp hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [g, ↓reduceIte] at hgr
      have hσu_eq_u : σ u = u := hgr.symm
      have hpow_u : ∀ n : ℕ, (σ ^ n) u = u := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, hσu_eq_u]
      rcases htrans u huS (τ u) hτuS with ⟨n, hn⟩
      rw [hpow_u n] at hn
      exact hu_ne (hn.symm.trans hσu_eq_u.symm)
    · by_cases hr1 : r = 1
      · subst hr1
        simp only [g, one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] at hgr
        exact hu_ne hgr
      · simp only [g, hr0, ↓reduceIte] at hgr
        have hr2 : r - 1 = (r - 2) + 1 := by omega
        rw [hr2, pow_succ', Equiv.Perm.mul_apply] at hgr
        have heq_u : (σ ^ (r - 2)) (τ u) = u := σ.injective hgr
        have hlt_k : r - 2 < k := by omega
        exact Nat.find_min horb hlt_k heq_u
  have hD₁_lt : D₁.card < S.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hD₁_sub, fun heq => hσu_not_D₁ (heq ▸ hσuS)⟩
  have hρ₁_edge : ∀ x ∈ D₁, (x = u ∧ ρ₁ x = τ u) ∨ (x ≠ u ∧ ρ₁ x = σ x) := by
    intro x hx
    rw [hD₁_eq] at hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hr' : r < d := Finset.mem_range.mp hr
    by_cases hr0 : r = 0
    · subst hr0
      left
      refine ⟨by simp [g], ?_⟩
      rw [hρ₁_step 0 (by omega)]
      simp [g]
    · right
      refine ⟨?_, ?_⟩
      · intro hgu
        have : r = 0 := hg_inj r hr' 0 (by omega) (by simpa [g] using hgu)
        exact hr0 this
      · rw [hρ₁_step r hr']
        simp only [g, hr0, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1]
        rw [pow_succ', Equiv.Perm.mul_apply]
  have hD₁_E : ∀ x ∈ D₁, E x (ρ₁ x) := by
    intro x hx
    rcases hρ₁_edge x hx with ⟨hxu, hρ⟩ | ⟨_, hρ⟩
    · rw [hρ, hxu]; exact hτE u huS
    · rw [hρ]; exact hE x (hD₁_sub hx)
  have hD₁_nonneg : 0 ≤ ∑ i ∈ D₁, w i :=
    hmin_cyc D₁ ρ₁ hD₁_ne hD₁_lt hρ₁_fix hD₁_E
  let m : Fin h → Fin h → ℕ := fun i j =>
    (if i ∈ S ∧ σ i = j then 1 else 0) + (if i ∈ S ∧ τ i = j then 1 else 0)
  have hm_ge : ∀ x ∈ D₁, 0 < m x (ρ₁ x) := by
    intro x hx
    rcases hρ₁_edge x hx with ⟨hxu, hρ⟩ | ⟨_, hρ⟩
    · rw [hρ, hxu]; simp [m, huS]
    · simp [m, hD₁_sub hx, hρ]
  have hm_supp : ∀ i j, 0 < m i j → i ∈ S ∧ j ∈ S ∧ E i j := by
    intro i j hij
    dsimp only [m] at hij
    by_cases h1 : i ∈ S ∧ σ i = j
    · exact ⟨h1.1, h1.2 ▸ (perm_mem_iff hfix i).mpr h1.1, h1.2 ▸ hE i h1.1⟩
    · by_cases h2 : i ∈ S ∧ τ i = j
      · exact ⟨h2.1, h2.2 ▸ (perm_mem_iff hτfix i).mpr h2.1, h2.2 ▸ hτE i h2.1⟩
      · simp [h1, h2] at hij
  have hm_out : ∀ v, ∑ j, m v j = if v ∈ S then 2 else 0 := by
    intro v
    simp only [m, Finset.sum_add_distrib]
    by_cases hv : v ∈ S
    · simp [hv]
    · simp [hv]
  have hm_in : ∀ v, ∑ i, m i v = if v ∈ S then 2 else 0 := by
    intro v
    simp only [m, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin h, (if i ∈ S ∧ σ i = v then 1 else 0) = if v ∈ S then 1 else 0 := by
      have hcond : ∀ i, (i ∈ S ∧ σ i = v) ↔ (i = σ⁻¹ v ∧ v ∈ S) := by
        intro i
        constructor
        · rintro ⟨hi, rfl⟩
          exact ⟨by simp, (perm_mem_iff hfix i).mpr hi⟩
        · rintro ⟨rfl, hv⟩
          exact ⟨(perm_inv_mem_iff hfix v).mpr hv, by simp⟩
      simp_rw [hcond]
      by_cases hv : v ∈ S <;> simp [hv]
    have h2 : ∑ i : Fin h, (if i ∈ S ∧ τ i = v then 1 else 0) = if v ∈ S then 1 else 0 := by
      have hcond : ∀ i, (i ∈ S ∧ τ i = v) ↔ (i = τ⁻¹ v ∧ v ∈ S) := by
        intro i
        constructor
        · rintro ⟨hi, rfl⟩
          exact ⟨by simp, (perm_mem_iff hτfix i).mpr hi⟩
        · rintro ⟨rfl, hv⟩
          exact ⟨(perm_inv_mem_iff hτfix v).mpr hv, by simp⟩
      simp_rw [hcond]
      by_cases hv : v ∈ S <;> simp [hv]
    rw [h1, h2]
    split_ifs <;> rfl
  have hm_tot : ∑ i, ∑ j, m i j = 2 * S.card := by
    simp_rw [hm_out]
    simp [mul_comm]
  have hm_wt : ∑ i, ∑ j, (m i j : ℤ) * w i = 2 * ∑ i ∈ S, w i := by
    have h1 : ∀ i, ∑ j, (m i j : ℤ) * w i = (if i ∈ S then (2 : ℤ) else 0) * w i := by
      intro i
      rw [← Finset.sum_mul]
      congr 1
      have h2 : ((∑ j, m i j : ℕ) : ℤ) = ((if i ∈ S then 2 else 0 : ℕ) : ℤ) := by
        exact_mod_cast hm_out i
      push_cast at h2
      split_ifs at h2 ⊢ <;> simpa using h2
    simp_rw [h1]
    rw [Finset.mul_sum]
    simp
  let m' : Fin h → Fin h → ℕ := fun i j => if i ∈ D₁ ∧ ρ₁ i = j then m i j - 1 else m i j
  have hsub' := sub_cycle_props m D₁ ρ₁ hρ₁_fix hm_ge
  rcases hsub' with ⟨hout', hin', htot', hwt'⟩
  change ∀ i, ∑ j, m' i j + (if i ∈ D₁ then 1 else 0) = ∑ j, m i j at hout'
  change ∀ j, ∑ i, m' i j + (if j ∈ D₁ then 1 else 0) = ∑ i, m i j at hin'
  change (∑ i, ∑ j, m' i j) + D₁.card = ∑ i, ∑ j, m i j at htot'
  change ∀ w : Fin h → ℤ,
    (∑ i, ∑ j, (m' i j : ℤ) * w i) + (∑ i ∈ D₁, w i) = ∑ i, ∑ j, (m i j : ℤ) * w i at hwt'
  have hm'_supp : ∀ i j, 0 < m' i j → i ∈ S ∧ j ∈ S ∧ E i j := by
    intro i j hij
    apply hm_supp i j
    dsimp only [m'] at hij
    split_ifs at hij <;> omega
  have hm'_bal : ∀ v, ∑ j, m' v j = ∑ i, m' i v := by
    intro v
    have h1 := hout' v
    have h2 := hin' v
    have h3 : ∑ j, m v j = ∑ i, m i v := by rw [hm_out, hm_in]
    omega
  let N' := ∑ i, ∑ j, m' i j
  have hN'_lt : N' < 2 * S.card := by
    have hpos : 0 < D₁.card := Finset.card_pos.mpr hD₁_ne
    omega
  have hbound := balanced_weight_bound E w S hSne hWneg hmin_cyc N' m' rfl hm'_supp hm'_bal
  have hdiv_le : N' / S.card ≤ 1 := by
    have hScard_pos : 0 < S.card := Finset.card_pos.mpr hSne
    have hlt2 : N' / S.card < 2 := (Nat.div_lt_iff_lt_mul hScard_pos).mpr (by omega)
    omega
  have hdiv_le_z : ((N' / S.card : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hdiv_le
  have hW_le : ∑ i ∈ S, w i ≤ ((N' / S.card : ℕ) : ℤ) * (∑ i ∈ S, w i) := by
    have := mul_le_mul_of_nonpos_right hdiv_le_z (le_of_lt hWneg)
    simpa using this
  have hwt_eq := hwt' w
  linarith

lemma walk_shorten {h : ℕ} (E : Fin h → Fin h → Prop) (w : Fin h → ℤ)
    (hno : ∀ (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h)),
      T.Nonempty → (∀ i ∉ T, ρ i = i) → (∀ i ∈ T, E i (ρ i)) → 0 ≤ ∑ i ∈ T, w i) :
    ∀ L : ℕ, ∀ v : ℕ → Fin h, (∀ t < L, E (v t) (v (t + 1))) →
      ∃ L' ≤ h, ∃ v' : ℕ → Fin h,
        (∀ t < L', E (v' t) (v' (t + 1))) ∧
        v' L' = v L ∧
        ∑ t ∈ Finset.range L', w (v' t) ≤ ∑ t ∈ Finset.range L, w (v t) := by
  classical
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro v hv
    by_cases hL : L ≤ h
    · exact ⟨L, hL, v, hv, rfl, le_rfl⟩
    · have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, a + d ≤ L ∧ v a = v (a + d) := by
        have hcard : Fintype.card (Fin h) < Fintype.card (Fin (h + 1)) := by simp
        rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (h + 1) => v i.val) hcard with
          ⟨i, j, hne, heq⟩
        have hne' : i.val ≠ j.val := fun h' => hne (Fin.ext h')
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · refine ⟨j.val - i.val, by omega, i.val, by omega, ?_⟩
          have : i.val + (j.val - i.val) = j.val := by omega
          rw [this]
          exact heq
        · refine ⟨i.val - j.val, by omega, j.val, by omega, ?_⟩
          have : j.val + (i.val - j.val) = i.val := by omega
          rw [this]
          exact heq.symm
      let d := Nat.find hrep
      have hd_spec := Nat.find_spec hrep
      have hd_pos : 0 < d := hd_spec.1
      rcases hd_spec.2 with ⟨a, had_le, hva⟩
      have hinj : ∀ i < d, ∀ j < d, v (a + i) = v (a + j) → i = j := by
        intro i hi j hj hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · apply Nat.find_min hrep (show j - i < d by omega)
          refine ⟨by omega, a + i, by omega, ?_⟩
          have : a + i + (j - i) = a + j := by omega
          rw [this]
          exact hij
        · apply Nat.find_min hrep (show i - j < d by omega)
          refine ⟨by omega, a + j, by omega, ?_⟩
          have : a + j + (i - j) = a + i := by omega
          rw [this]
          exact hij.symm
      have hloop : v (a + d) = v (a + 0) := by simpa using hva.symm
      rcases cyclePerm (fun r => v (a + r)) d hd_pos hloop hinj with
        ⟨T, ρ, hT_eq, hTne, _, hfix, hρ, hsum⟩
      have hTE : ∀ x ∈ T, E x (ρ x) := by
        intro x hx
        rw [hT_eq] at hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        have hr' : r < d := Finset.mem_range.mp hr
        rw [hρ r hr']
        have : a + (r + 1) = (a + r) + 1 := by omega
        rw [this]
        exact hv (a + r) (by omega)
      have hcyc_nonneg : 0 ≤ ∑ r ∈ Finset.range d, w (v (a + r)) := by
        rw [← hsum w]
        exact hno T ρ hTne hfix hTE
      let v1 : ℕ → Fin h := fun t => if t < a then v t else v (t + d)
      have hv1 : ∀ t < L - d, E (v1 t) (v1 (t + 1)) := by
        intro t ht
        by_cases h1 : t + 1 < a
        · have h2 : t < a := by omega
          simp only [v1, h1, h2, ↓reduceIte]
          exact hv t (by omega)
        · by_cases h2 : t < a
          · have hta : t + 1 = a := by omega
            simp only [v1, h2, h1, ↓reduceIte]
            rw [hta, ← hva, ← hta]
            exact hv t (by omega)
          · simp only [v1, h2, h1, ↓reduceIte]
            have : t + 1 + d = (t + d) + 1 := by omega
            rw [this]
            exact hv (t + d) (by omega)
      have hv1_end : v1 (L - d) = v L := by
        have hnot : ¬(L - d < a) := by omega
        simp only [v1, hnot, ↓reduceIte]
        have : L - d + d = L := by omega
        rw [this]
      have hwt_split :
          (∑ t ∈ Finset.range (L - d), w (v1 t)) + (∑ r ∈ Finset.range d, w (v (a + r))) =
          ∑ t ∈ Finset.range L, w (v t) := by
        have hsplit1 : ∑ t ∈ Finset.range (L - d), w (v1 t) =
            (∑ t ∈ Finset.range a, w (v t)) +
            (∑ t ∈ Finset.range (L - d - a), w (v (a + d + t))) := by
          have ha_le : a ≤ L - d := by omega
          have hdecomp : L - d = a + (L - d - a) := by omega
          conv_lhs => rw [hdecomp, Finset.sum_range_add]
          congr 1
          · apply Finset.sum_congr rfl
            intro t ht
            have hta : t < a := Finset.mem_range.mp ht
            simp [v1, hta]
          · apply Finset.sum_congr rfl
            intro t _
            have hnot : ¬(a + t < a) := by omega
            simp only [v1, hnot, ↓reduceIte]
            have : a + t + d = a + d + t := by omega
            rw [this]
        have hsplit2 : ∑ t ∈ Finset.range L, w (v t) =
            (∑ t ∈ Finset.range a, w (v t)) +
            (∑ r ∈ Finset.range d, w (v (a + r))) +
            (∑ t ∈ Finset.range (L - d - a), w (v (a + d + t))) := by
          have hdecomp : L = (a + d) + (L - d - a) := by omega
          conv_lhs => rw [hdecomp, Finset.sum_range_add, Finset.sum_range_add]
        rw [hsplit1, hsplit2]
        ring
      have hwt_le : ∑ t ∈ Finset.range (L - d), w (v1 t) ≤ ∑ t ∈ Finset.range L, w (v t) := by
        linarith
      rcases ih (L - d) (by omega) v1 hv1 with ⟨L', hL', v', hv', hv'_end, hv'_wt⟩
      exact ⟨L', hL', v', hv', hv'_end.trans hv1_end, hv'_wt.trans hwt_le⟩

lemma exists_potential_of_no_neg_cycle {h : ℕ} (E : Fin h → Fin h → Prop) (w : Fin h → ℤ)
    (hno : ∀ (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h)),
      T.Nonempty → (∀ i ∉ T, ρ i = i) → (∀ i ∈ T, E i (ρ i)) → 0 ≤ ∑ i ∈ T, w i) :
    ∃ π : Fin h → ℤ, ∀ i j, E i j → π j ≤ π i + w i := by
  classical
  let stepSet : (Fin h → ℤ) → Fin h → Finset ℤ := fun f j =>
    insert (f j) (Finset.univ.image (fun i : Fin h => if E i j then f i + w i else f j))
  let dist : ℕ → Fin h → ℤ := Nat.rec (fun _ => 0) (fun _ prev j =>
    (stepSet prev j).min' (Finset.insert_nonempty _ _))
  have hdist_zero : ∀ j, dist 0 j = 0 := fun _ => rfl
  have hdist_succ : ∀ t j, dist (t + 1) j = (stepSet (dist t) j).min' (Finset.insert_nonempty _ _) :=
    fun _ _ => rfl
  have hdist_le_prev : ∀ t j, dist (t + 1) j ≤ dist t j := by
    intro t j
    rw [hdist_succ]
    exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hdist_le_edge : ∀ t i j, E i j → dist (t + 1) j ≤ dist t i + w i := by
    intro t i j hij
    rw [hdist_succ]
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp [hij]
  have hdist_mem : ∀ t j, dist (t + 1) j = dist t j ∨
      ∃ i, E i j ∧ dist (t + 1) j = dist t i + w i := by
    intro t j
    rw [hdist_succ]
    have hm := Finset.min'_mem (stepSet (dist t) j) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact Or.inl h1
    · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
      by_cases hij : E i j
      · simp only [hij, ↓reduceIte] at hi
        exact Or.inr ⟨i, hij, hi.symm⟩
      · simp only [hij, ↓reduceIte] at hi
        exact Or.inl hi.symm
  have hdist_le_walk : ∀ t L, L ≤ t → ∀ v : ℕ → Fin h,
      (∀ k < L, E (v k) (v (k + 1))) →
      dist t (v L) ≤ ∑ k ∈ Finset.range L, w (v k) := by
    intro t
    induction t with
    | zero =>
      intro L hL v _
      have hL0 : L = 0 := by omega
      subst hL0
      simp [hdist_zero]
    | succ t ih =>
      intro L hL v hv
      by_cases hLt : L ≤ t
      · exact (hdist_le_prev t (v L)).trans (ih L hLt v hv)
      · have hLeq : L = t + 1 := by omega
        subst hLeq
        have hstep : E (v t) (v (t + 1)) := hv t (by omega)
        have h1 := hdist_le_edge t (v t) (v (t + 1)) hstep
        have h2 := ih t le_rfl v (fun k hk => hv k (by omega))
        rw [Finset.sum_range_succ]
        linarith
  have hdist_achieved : ∀ t j, ∃ L ≤ t, ∃ v : ℕ → Fin h,
      (∀ k < L, E (v k) (v (k + 1))) ∧ v L = j ∧
      (∑ k ∈ Finset.range L, w (v k)) = dist t j := by
    intro t
    induction t with
    | zero =>
      intro j
      exact ⟨0, le_rfl, fun _ => j, fun _ hk => by omega, rfl, by simp [hdist_zero]⟩
    | succ t ih =>
      intro j
      rcases hdist_mem t j with hsame | ⟨i, hij, hstep⟩
      · rcases ih j with ⟨L, hLt, v, hv, hvL, hwt⟩
        exact ⟨L, by omega, v, hv, hvL, hwt.trans hsame.symm⟩
      · rcases ih i with ⟨L, hLt, v, hv, hvL, hwt⟩
        let v' : ℕ → Fin h := fun k => if k ≤ L then v k else j
        refine ⟨L + 1, by omega, v', ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkL : k < L
          · have hk1 : k + 1 ≤ L := by omega
            have hk0 : k ≤ L := by omega
            simp only [v', hk0, hk1, ↓reduceIte]
            exact hv k hkL
          · have hk_eq : k = L := by omega
            subst hk_eq
            have hnot : ¬(k + 1 ≤ k) := by omega
            simp only [v', le_refl, hnot, ↓reduceIte, hvL]
            exact hij
        · have hnot : ¬(L + 1 ≤ L) := by omega
          simp [v', hnot]
        · rw [Finset.sum_range_succ]
          have hsum : ∑ k ∈ Finset.range L, w (v' k) = ∑ k ∈ Finset.range L, w (v k) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hkL : k ≤ L := by have := Finset.mem_range.mp hk; omega
            simp [v', hkL]
          rw [hsum, hwt]
          simp [v', hvL, hstep]
  refine ⟨dist h, ?_⟩
  intro i j hij
  rcases hdist_achieved (h + 1) j with ⟨L, _, v, hv, hvL, hwt⟩
  rcases walk_shorten E w hno L v hv with ⟨L', hL', v', hv', hv'_end, hv'_wt⟩
  have h1 : dist h j ≤ ∑ k ∈ Finset.range L', w (v' k) := by
    have := hdist_le_walk h L' hL' v' hv'
    rwa [hv'_end, hvL] at this
  have h2 : dist (h + 1) j ≤ dist h i + w i := hdist_le_edge h i j hij
  linarith

end PEqualNP.Outside.L_lib_2642

theorem PEqualNP.Outside.L_lib_2642 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (h p : Nat), Nat.Prime p →
  ∀ (A : Bool → Matrix (Fin h) (Fin h) (ZMod p))
    (allow : Fin h → Bool → Bool) (price : Fin h → Bool → Int),
    let B := fun (x : Fin h → Bool) (i j : Fin h) => A (x i) i j
    let fits := fun (x : Fin h → Bool) => ∀ i, allow i (x i) = true
    let cost := fun (x : Fin h → Bool) => ∑ i, price i (x i)
    ∀ b : Fin h → Bool, fits b → Matrix.det (B b) ≠ 0 →
      (∀ x : Fin h → Bool, fits x → Matrix.det (B x) ≠ 0 → cost b ≤ cost x) →
      ∃ D : Matrix (Fin h) (Fin h) (ZMod p), ∀ x : Fin h → Bool,
        Matrix.det (B b) * Matrix.det (fun i j : Fin h =>
          if x i = b i then (if i = j then 1 else 0) else D i j) =
        (if fits x ∧ cost x = cost b then Matrix.det (B x) else 0)) := by
  dsimp only
  intro h p hp A allow price b hbfits hbdet hmin
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hdet_inst : @Matrix.det (Fin h) (fun a b => Classical.propDecidable (a = b))
      (Fin.fintype h) (ZMod p) (ZMod.commRing p) =
      @Matrix.det (Fin h) (instDecidableEqFin h) (Fin.fintype h) (ZMod p) (ZMod.commRing p) := by
    congr 1
    funext a b
    exact Subsingleton.elim _ _
  rw [hdet_inst] at hbdet
  simp only [hdet_inst] at hmin ⊢
  let B : (Fin h → Bool) → Matrix (Fin h) (Fin h) (ZMod p) := fun x i j => A (x i) i j
  let fits : (Fin h → Bool) → Prop := fun x => ∀ i, allow i (x i) = true
  let cost : (Fin h → Bool) → Int := fun x => ∑ i, price i (x i)
  change fits b at hbfits
  change Matrix.det (B b) ≠ 0 at hbdet
  change ∀ x : Fin h → Bool, fits x → Matrix.det (B x) ≠ 0 → cost b ≤ cost x at hmin
  let O : Matrix (Fin h) (Fin h) (ZMod p) := fun i j =>
    if allow i (!(b i)) = true then A (!(b i)) i j else 0
  let M : Matrix (Fin h) (Fin h) (ZMod p) := O * (B b)⁻¹
  let Δ : Fin h → Int := fun i => price i (!(b i)) - price i (b i)
  let C : Matrix (Fin h) (Fin h) (ZMod p) → (Fin h → Bool) → Matrix (Fin h) (Fin h) (ZMod p) :=
    fun N x i j => if x i = b i then (if i = j then 1 else 0) else N i j
  have hMB : M * B b = O :=
    Matrix.nonsing_inv_mul_cancel_right (B b) O (isUnit_iff_ne_zero.mpr hbdet)
  have hM_allow : ∀ i j, M i j ≠ 0 → allow i (!(b i)) = true := by
    intro i j hne
    by_contra hall
    apply hne
    change (O * (B b)⁻¹) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp [O, hall]
  have hCM_mul : ∀ x : Fin h → Bool,
      C M x * B b = fun i j => if allow i (x i) = true then B x i j else 0 := by
    intro x
    ext i j
    rw [Matrix.mul_apply]
    by_cases hxb : x i = b i
    · simp only [C, hxb, ↓reduceIte, hbfits i, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, B]
    · have hxn : x i = !(b i) := by
        cases hx : x i <;> cases hb : b i <;> simp_all
      have hrow : ∑ k, C M x i k * B b k j = (M * B b) i j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        simp [C, hxb]
      rw [hrow, hMB]
      simp [O, B, hxn]
  have hCM_det : ∀ x : Fin h → Bool, fits x →
      Matrix.det (B b) * Matrix.det (C M x) = Matrix.det (B x) := by
    intro x hxf
    rw [mul_comm, ← Matrix.det_mul, hCM_mul x]
    congr 1
    ext i j
    simp [hxf i]
  have hcost_diff : ∀ x : Fin h → Bool,
      cost x - cost b = ∑ i ∈ Finset.univ.filter (fun i => x i ≠ b i), Δ i := by
    intro x
    change (∑ i, price i (x i)) - (∑ i, price i (b i)) = _
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hxb : x i = b i
    · simp [hxb]
    · have hxn : x i = !(b i) := by
        cases hx : x i <;> cases hb : b i <;> simp_all
      simp [hxn, Δ]
  have hprod_C : ∀ (N : Matrix (Fin h) (Fin h) (ZMod p)) (x : Fin h → Bool)
      (σ : Equiv.Perm (Fin h)),
      ∏ i, C N x i (σ i) =
        if ∀ i ∉ Finset.univ.filter (fun i => x i ≠ b i), σ i = i then
          ∏ i ∈ Finset.univ.filter (fun i => x i ≠ b i), N i (σ i)
        else 0 := by
    intro N x σ
    let S := Finset.univ.filter (fun i => x i ≠ b i)
    change ∏ i, C N x i (σ i) = if ∀ i ∉ S, σ i = i then ∏ i ∈ S, N i (σ i) else 0
    split_ifs with hfix
    · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => x i ≠ b i)]
      have h1 : ∏ i ∈ S, C N x i (σ i) = ∏ i ∈ S, N i (σ i) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hne : x i ≠ b i := (Finset.mem_filter.mp hi).2
        simp [C, hne]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬x i ≠ b i), C N x i (σ i) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have heq : x i = b i := not_not.mp (Finset.mem_filter.mp hi).2
        have hnotS : i ∉ S := by simp [S, heq]
        have hσi : σ i = i := hfix i hnotS
        simp [C, heq, hσi]
      change (∏ i ∈ S, C N x i (σ i)) *
        (∏ i ∈ Finset.univ.filter (fun i => ¬x i ≠ b i), C N x i (σ i)) = _
      rw [h1, h2, mul_one]
    · push Not at hfix
      rcases hfix with ⟨i, hi, hσi⟩
      have heq : x i = b i := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [C, heq, Ne.symm hσi]
  let E : Fin h → Fin h → Prop := fun i j => M i j ≠ 0
  have hno_neg : ∀ (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h)),
      T.Nonempty → (∀ i ∉ T, ρ i = i) → (∀ i ∈ T, E i (ρ i)) → 0 ≤ ∑ i ∈ T, Δ i := by
    by_contra hneg
    push Not at hneg
    have hex_k : ∃ k : ℕ, ∃ (S : Finset (Fin h)) (σ : Equiv.Perm (Fin h)),
        S.card = k ∧ S.Nonempty ∧ (∀ i ∉ S, σ i = i) ∧ (∀ i ∈ S, E i (σ i)) ∧
        ∑ i ∈ S, Δ i < 0 := by
      rcases hneg with ⟨T, ρ, hTne, hfix, hTE, hlt⟩
      exact ⟨T.card, T, ρ, rfl, hTne, hfix, hTE, hlt⟩
    let k := Nat.find hex_k
    rcases Nat.find_spec hex_k with ⟨S, σ, hScard, hSne, hfix, hSE, hWneg⟩
    have hmin_cyc : ∀ (T : Finset (Fin h)) (ρ : Equiv.Perm (Fin h)),
        T.Nonempty → T.card < S.card → (∀ i ∉ T, ρ i = i) → (∀ i ∈ T, E i (ρ i)) →
        0 ≤ ∑ i ∈ T, Δ i := by
      intro T ρ hTne hlt hTfix hTE
      by_contra hnegT
      push Not at hnegT
      have hlt_k : T.card < k := by omega
      exact Nat.find_min hex_k hlt_k ⟨T, ρ, rfl, hTne, hTfix, hTE, hnegT⟩
    let x : Fin h → Bool := fun i => if i ∈ S then !(b i) else b i
    have hS_filter : Finset.univ.filter (fun i => x i ≠ b i) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, iff_true]
        cases b i <;> decide
      · simp [hi]
    have hxfits : fits x := by
      intro i
      by_cases hi : i ∈ S
      · simp only [x, hi, ↓reduceIte]
        exact hM_allow i (σ i) (hSE i hi)
      · simp only [x, hi, ↓reduceIte]
        exact hbfits i
    have hCM_x_ne : Matrix.det (C M x) ≠ 0 := by
      rw [PEqualNP.Outside.L_lib_2642.det_eq_sum_perm_row]
      have hsingle : (∑ τ : Equiv.Perm (Fin h),
          ((Equiv.Perm.sign τ : ℤ) : ZMod p) * ∏ i, C M x i (τ i)) =
          ((Equiv.Perm.sign σ : ℤ) : ZMod p) * ∏ i, C M x i (σ i) := by
        apply Finset.sum_eq_single σ
        · intro τ _ hne
          rw [hprod_C M x τ, hS_filter]
          split_ifs with hτfix
          · have hnotE : ¬(∀ i ∈ S, E i (τ i)) := fun hτE =>
              hne (PEqualNP.Outside.L_lib_2642.minimal_neg_cycle_unique E Δ S σ
                hSne hfix hSE hWneg hmin_cyc τ hτfix hτE)
            push Not at hnotE
            rcases hnotE with ⟨i, hiS, hzero⟩
            have hzero' : M i (τ i) = 0 := not_not.mp hzero
            rw [Finset.prod_eq_zero hiS hzero', mul_zero]
          · rw [mul_zero]
        · intro h
          exact False.elim (h (Finset.mem_univ σ))
      rw [hsingle, hprod_C M x σ, hS_filter]
      split_ifs
      have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : ZMod p) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      have hprod_ne : (∏ i ∈ S, M i (σ i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i hi => hSE i hi)
      exact mul_ne_zero hsign_ne hprod_ne
    have hBx_ne : Matrix.det (B x) ≠ 0 := by
      rw [← hCM_det x hxfits]
      exact mul_ne_zero hbdet hCM_x_ne
    have hle : cost b ≤ cost x := hmin x hxfits hBx_ne
    have hdiff := hcost_diff x
    rw [hS_filter] at hdiff
    linarith
  rcases PEqualNP.Outside.L_lib_2642.exists_potential_of_no_neg_cycle E Δ hno_neg with ⟨π, hπ⟩
  let D : Matrix (Fin h) (Fin h) (ZMod p) := fun i j =>
    if π j = π i + Δ i then M i j else 0
  refine ⟨D, ?_⟩
  intro x
  have hC_eq : (fun i j : Fin h =>
      @ite (ZMod p) (x i = b i) (Classical.propDecidable _)
        (@ite (ZMod p) (i = j) (Classical.propDecidable _) 1 0) (D i j)) = C D x := by
    ext i j
    by_cases h1 : x i = b i <;> by_cases h2 : i = j <;> simp [C, h1, h2]
  rw [hC_eq]
  change Matrix.det (B b) * Matrix.det (C D x) =
    if fits x ∧ cost x = cost b then Matrix.det (B x) else 0
  let S := Finset.univ.filter (fun i => x i ≠ b i)
  split_ifs with hcond
  · rcases hcond with ⟨hxf, hxc⟩
    rw [← hCM_det x hxf]
    congr 1
    rw [PEqualNP.Outside.L_lib_2642.det_eq_sum_perm_row,
        PEqualNP.Outside.L_lib_2642.det_eq_sum_perm_row]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    rw [hprod_C D x σ, hprod_C M x σ]
    change (if ∀ i ∉ S, σ i = i then ∏ i ∈ S, D i (σ i) else 0) =
      (if ∀ i ∉ S, σ i = i then ∏ i ∈ S, M i (σ i) else 0)
    split_ifs with hfix
    · by_cases hME : ∀ i ∈ S, M i (σ i) ≠ 0
      · have hnonneg : ∀ i ∈ S, (0 : ℤ) ≤ π i + Δ i - π (σ i) := by
          intro i hi
          have := hπ i (σ i) (hME i hi)
          linarith
        have hsum_zero : ∑ i ∈ S, (π i + Δ i - π (σ i)) = 0 := by
          have h1 : ∑ i ∈ S, (π i + Δ i - π (σ i)) =
              (∑ i ∈ S, π i) + (∑ i ∈ S, Δ i) - (∑ i ∈ S, π (σ i)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [h1, PEqualNP.Outside.L_lib_2642.perm_sum_eq hfix π]
          have hdiff := hcost_diff x
          change cost x - cost b = ∑ i ∈ S, Δ i at hdiff
          linarith
        have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
        apply Finset.prod_congr rfl
        intro i hi
        have hti : π (σ i) = π i + Δ i := by
          have := hall_zero i hi
          linarith
        simp [D, hti]
      · push Not at hME
        rcases hME with ⟨i, hiS, hMi⟩
        have hDi : D i (σ i) = 0 := by simp [D, hMi]
        rw [Finset.prod_eq_zero hiS hDi, Finset.prod_eq_zero hiS hMi]
    · rfl
  · have hdet0 : Matrix.det (C D x) = 0 := by
      by_cases hxf : fits x
      · have hxc : cost x ≠ cost b := fun h => hcond ⟨hxf, h⟩
        rw [PEqualNP.Outside.L_lib_2642.det_eq_sum_perm_row]
        apply Finset.sum_eq_zero
        intro σ _
        rw [hprod_C D x σ]
        change ((Equiv.Perm.sign σ : ℤ) : ZMod p) *
          (if ∀ i ∉ S, σ i = i then ∏ i ∈ S, D i (σ i) else 0) = 0
        split_ifs with hfix
        · have hzero : ∏ i ∈ S, D i (σ i) = 0 := by
            by_contra hne
            have hall : ∀ i ∈ S, D i (σ i) ≠ 0 := Finset.prod_ne_zero_iff.mp hne
            have htight : ∀ i ∈ S, Δ i = π (σ i) - π i := by
              intro i hi
              have hDi := hall i hi
              have heq : π (σ i) = π i + Δ i := by
                by_contra hne'
                exact hDi (by simp [D, hne'])
              linarith
            have hsumΔ : ∑ i ∈ S, Δ i = 0 := by
              have h1 : ∑ i ∈ S, Δ i = ∑ i ∈ S, (π (σ i) - π i) :=
                Finset.sum_congr rfl htight
              rw [h1, Finset.sum_sub_distrib, PEqualNP.Outside.L_lib_2642.perm_sum_eq hfix π,
                sub_self]
            have hdiff := hcost_diff x
            change cost x - cost b = ∑ i ∈ S, Δ i at hdiff
            exact hxc (by linarith)
          rw [hzero, mul_zero]
        · rw [mul_zero]
      · have hex : ∃ i, allow i (x i) ≠ true := by
          by_contra hall
          push Not at hall
          exact hxf hall
        rcases hex with ⟨i, hi⟩
        have hxb : x i ≠ b i := fun heq => hi (heq ▸ hbfits i)
        have hxn : x i = !(b i) := by
          cases hx : x i <;> cases hb : b i <;> simp_all
        have halln : allow i (!(b i)) ≠ true := hxn ▸ hi
        apply Matrix.det_eq_zero_of_row_eq_zero i
        intro j
        have hMij : M i j = 0 := by
          by_contra hne
          exact halln (hM_allow i j hne)
        simp [C, D, hxb, hMij]
    rw [hdet0, mul_zero]
