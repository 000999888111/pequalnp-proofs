import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1954_aux

lemma mod_of_lt_two_mul {a n : Nat} (_hn : 0 < n) (h : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma mod_two_mul_mod_two (a m : Nat) : (a % (2 * m)) % 2 = a % 2 := by
  have h := Nat.div_add_mod a (2 * m)
  rw [Nat.mul_assoc] at h
  omega

def cycAdd (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) (k : Nat) : Fin (2 * m) :=
  let r := k % (2 * m)
  ⟨if x.val + r < 2 * m then x.val + r else x.val + r - 2 * m, by
    have : r < 2 * m := Nat.mod_lt k (by omega)
    split_ifs <;> omega⟩

def cycNext (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if x.val + 1 < 2 * m then x.val + 1 else 0, by split_ifs <;> omega⟩

def cycPrev (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if x.val = 0 then 2 * m - 1 else x.val - 1, by split_ifs <;> omega⟩

def cycDist (m : Nat) (u v : Fin (2 * m)) : Nat :=
  if u.val ≤ v.val then v.val - u.val else v.val + 2 * m - u.val

lemma cycNext_val_mod (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) :
    (cycNext m hm x).val = (x.val + 1) % (2 * m) := by
  simp only [cycNext]
  rw [mod_of_lt_two_mul (by omega) (by omega)]
  split_ifs <;> omega

lemma cycAdd_val (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) (k : Nat) :
    (cycAdd m hm x k).val = (x.val + k) % (2 * m) := by
  simp only [cycAdd]
  have hr : k % (2 * m) < 2 * m := Nat.mod_lt k (by omega)
  have h2 := mod_of_lt_two_mul (a := x.val + k % (2 * m)) (n := 2 * m) (by omega) (by omega)
  rw [← Nat.add_mod_mod x.val k (2 * m), h2]

lemma cycAdd_val_of_lt (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) {k : Nat} (hk : k < 2 * m) :
    (cycAdd m hm x k).val = if x.val + k < 2 * m then x.val + k else x.val + k - 2 * m := by
  simp only [cycAdd, Nat.mod_eq_of_lt hk]

lemma cycAdd_mod2 (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) (k : Nat) :
    (cycAdd m hm x k).val % 2 = (x.val + k) % 2 := by
  rw [cycAdd_val, mod_two_mul_mod_two]

lemma cycNext_eq_cycAdd (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) :
    cycNext m hm x = cycAdd m hm x 1 := by
  ext; rw [cycNext_val_mod, cycAdd_val]

lemma cycDist_lt (m : Nat) (hm : 0 < m) (u v : Fin (2 * m)) : cycDist m u v < 2 * m := by
  simp only [cycDist]; split_ifs <;> omega

lemma cycDist_mod2 (m : Nat) (u v : Fin (2 * m)) :
    cycDist m u v % 2 = (u.val + v.val) % 2 := by
  simp only [cycDist]; split_ifs <;> omega

lemma cycDist_self (m : Nat) (u : Fin (2 * m)) : cycDist m u u = 0 := by
  simp [cycDist]

lemma cycDist_eq_zero_iff {m : Nat} {u v : Fin (2 * m)} :
    cycDist m u v = 0 ↔ u = v := by
  constructor
  · intro h; ext; simp only [cycDist] at h; split_ifs at h <;> omega
  · rintro rfl; simp [cycDist]

lemma cycDist_symm_sum {m : Nat} (hm : 0 < m) {u v : Fin (2 * m)} (hne : u ≠ v) :
    cycDist m u v + cycDist m v u = 2 * m := by
  have hv : u.val ≠ v.val := fun h => hne (Fin.ext h)
  simp only [cycDist]; split_ifs <;> omega

lemma cycAdd_zero (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) :
    cycAdd m hm x 0 = x := by
  ext; rw [cycAdd_val_of_lt m hm x (by omega)]; split_ifs <;> omega

lemma cycAdd_add (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) (a b : Nat) :
    cycAdd m hm (cycAdd m hm x a) b = cycAdd m hm x (a + b) := by
  ext
  rw [cycAdd_val, cycAdd_val, cycAdd_val, Nat.mod_add_mod, Nat.add_assoc]

lemma cycNext_cycPrev (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) :
    cycNext m hm (cycPrev m hm x) = x := by
  ext; dsimp only [cycNext, cycPrev]; split_ifs <;> omega

lemma cycPrev_cycNext (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) :
    cycPrev m hm (cycNext m hm x) = x := by
  ext; dsimp only [cycNext, cycPrev]; by_cases h : x.val + 1 < 2 * m <;> simp [h] <;> omega

lemma cycNext_ne (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) :
    cycNext m hm x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext] at hv; split_ifs at hv <;> omega

lemma cycPrev_ne (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) :
    cycPrev m hm x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycPrev] at hv; split_ifs at hv <;> omega

lemma cycAdd_cycDist (m : Nat) (hm : 0 < m) (u v : Fin (2 * m)) :
    cycAdd m hm u (cycDist m u v) = v := by
  ext
  rw [cycAdd_val_of_lt m hm u (cycDist_lt m hm u v)]
  simp only [cycDist]
  split_ifs <;> omega

lemma cycDist_cycAdd (m : Nat) (hm : 0 < m) (u : Fin (2 * m)) (k : Nat) (hk : k < 2 * m) :
    cycDist m u (cycAdd m hm u k) = k := by
  simp only [cycDist, cycAdd_val_of_lt m hm u hk]
  split_ifs <;> omega

lemma cycAdd_inj {m : Nat} {hm : 0 < m} {u : Fin (2 * m)} {a b : Nat}
    (ha : a < 2 * m) (hb : b < 2 * m) (heq : cycAdd m hm u a = cycAdd m hm u b) : a = b := by
  have hv := congrArg Fin.val heq
  rw [cycAdd_val_of_lt m hm u ha, cycAdd_val_of_lt m hm u hb] at hv
  split_ifs at hv <;> omega

lemma cycAdd_shift (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) (k : Nat) :
    cycAdd m hm (cycAdd m hm x (2 * m - k % (2 * m))) k = x := by
  ext
  rw [cycAdd_add, cycAdd_val, ← Nat.add_assoc, ← Nat.add_mod_mod (x.val + (2 * m - k % (2 * m))) k (2 * m)]
  have hr : k % (2 * m) < 2 * m := Nat.mod_lt k (by omega)
  have h2 : x.val + (2 * m - k % (2 * m)) + k % (2 * m) = x.val + 2 * m := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

lemma cycAdd_unshift (m : Nat) (hm : 0 < m) (x : Fin (2 * m)) (k : Nat) :
    cycAdd m hm (cycAdd m hm x k) (2 * m - k % (2 * m)) = x := by
  rw [cycAdd_add, Nat.add_comm, ← cycAdd_add]
  exact cycAdd_shift m hm x k

lemma cycDist_add_shift (m : Nat) (hm : 0 < m) (u v : Fin (2 * m)) (k : Nat) :
    cycDist m (cycAdd m hm u k) (cycAdd m hm v k) = cycDist m u v := by
  have hr : k % (2 * m) < 2 * m := Nat.mod_lt k (by omega)
  simp only [cycDist, cycAdd]
  split_ifs <;> omega

lemma cycDist_next (m : Nat) (hm : 0 < m) (u x : Fin (2 * m)) :
    cycDist m u (cycNext m hm x) =
      if cycDist m u x + 1 < 2 * m then cycDist m u x + 1 else 0 := by
  simp only [cycDist, cycNext]; split_ifs <;> omega

lemma cycDist_prev (m : Nat) (hm : 0 < m) (u x : Fin (2 * m)) :
    cycDist m u (cycPrev m hm x) =
      if cycDist m u x = 0 then 2 * m - 1 else cycDist m u x - 1 := by
  simp only [cycDist, cycPrev]; split_ifs <;> omega

def IsMatching {k : Nat} (M : Fin k → Fin k) : Prop :=
  (∀ x, M (M x) = x) ∧ (∀ x, M x ≠ x)

def Closed {k : Nat} (M : Fin k → Fin k) (D : Finset (Fin k)) : Prop :=
  ∀ x ∈ D, M x ∈ D

def SingleCycle {k : Nat} (W M : Fin k → Fin k) : Prop :=
  ∀ D : Finset (Fin k), D.Nonempty → D ≠ Finset.univ → Closed W D → Closed M D → False

lemma IsMatching.inj {k : Nat} {M : Fin k → Fin k} (hM : IsMatching M) :
    Function.Injective M := by
  intro a b hab
  have := congrArg M hab
  rwa [hM.1 a, hM.1 b] at this

lemma closed_compl {k : Nat} {M : Fin k → Fin k} (hM : IsMatching M) {D : Finset (Fin k)}
    (hD : Closed M D) : Closed M (Finset.univ \ D) := by
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
  intro hMx
  have := hD (M x) hMx
  rw [hM.1 x] at this
  exact hx this

lemma closed_inter {k : Nat} {M : Fin k → Fin k} {D₁ D₂ : Finset (Fin k)}
    (h1 : Closed M D₁) (h2 : Closed M D₂) : Closed M (D₁ ∩ D₂) := by
  intro x hx
  simp only [Finset.mem_inter] at hx ⊢
  exact ⟨h1 x hx.1, h2 x hx.2⟩

lemma closed_sdiff {k : Nat} {M : Fin k → Fin k} (hM : IsMatching M) {D₁ D₂ : Finset (Fin k)}
    (h1 : Closed M D₁) (h2 : Closed M D₂) : Closed M (D₁ \ D₂) := by
  intro x hx
  simp only [Finset.mem_sdiff] at hx ⊢
  refine ⟨h1 x hx.1, fun hMx => hx.2 ?_⟩
  have := h2 (M x) hMx
  rwa [hM.1 x] at this

lemma even_card_of_closed {k : Nat} {M : Fin k → Fin k} (hM : IsMatching M) {D : Finset (Fin k)}
    (hD : Closed M D) : D.card % 2 = 0 := by
  let A := D.filter (fun x => x < M x)
  let B := D.filter (fun x => M x < x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hA hB
    simp only [A, B, Finset.mem_filter] at hA hB
    exact lt_asymm hA.2 hB.2
  have hunion : D = A ∪ B := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (hM.2 x).symm with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun x _ => M x) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter] at hx ⊢
      exact ⟨hD x hx.1, by rw [hM.1 x]; exact hx.2⟩
    · intro x₁ _ x₂ _ heq
      exact hM.inj heq
    · intro y hy
      simp only [A, B, Finset.mem_filter] at hy ⊢
      refine ⟨M y, ⟨hD y hy.1, ?_⟩, hM.1 y⟩
      rw [hM.1 y]; exact hy.2
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardAB]
  omega

lemma card_crossing_even {k : Nat} {W M : Fin k → Fin k} (hW : IsMatching W) (hM : IsMatching M)
    {D : Finset (Fin k)} (hD : Closed W D) :
    (D.filter (fun x => M x ∉ D)).card % 2 = 0 := by
  let Din := D.filter (fun x => M x ∈ D)
  let Dout := D.filter (fun x => M x ∉ D)
  have hdisj : Disjoint Din Dout := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Din, Dout, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hunion : D = Din ∪ Dout := by
    ext x
    simp only [Din, Dout, Finset.mem_union, Finset.mem_filter]
    by_cases h : M x ∈ D <;> simp [h]
  have hDin_closed : Closed M Din := by
    intro x hx
    simp only [Din, Finset.mem_filter] at hx ⊢
    exact ⟨hx.2, by rw [hM.1 x]; exact hx.1⟩
  have h1 := even_card_of_closed hW hD
  have h2 := even_card_of_closed hM hDin_closed
  rw [hunion, Finset.card_union_of_disjoint hdisj] at h1
  change Dout.card % 2 = 0
  omega

lemma singleCycle_of_tour {k : Nat} (hk : 0 < k) {W M : Fin k → Fin k}
    (v : Fin k → Fin k) (hsurj : Function.Surjective v)
    (hstep : ∀ i : Fin k,
      v ⟨if i.val + 1 < k then i.val + 1 else 0, by split_ifs <;> omega⟩ = W (v i) ∨
      v ⟨if i.val + 1 < k then i.val + 1 else 0, by split_ifs <;> omega⟩ = M (v i)) :
    SingleCycle W M := by
  intro D hne hnu hDW hDM
  obtain ⟨y, hy⟩ := hne
  obtain ⟨i, rfl⟩ := hsurj y
  let stepIdx : Fin k → Fin k := fun j =>
    ⟨if j.val + 1 < k then j.val + 1 else 0, by split_ifs <;> omega⟩
  have hwalk : ∀ t : Nat, v (stepIdx^[t] i) ∈ D := by
    intro t
    induction t with
    | zero => exact hy
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases hstep (stepIdx^[t] i) with hW | hM
      · rw [hW]; exact hDW _ ih
      · rw [hM]; exact hDM _ ih
  have hiter_val : ∀ t : Nat, (stepIdx^[t] i).val = (i.val + t) % k := by
    intro t
    induction t with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [stepIdx]
      rw [ih]
      have h1 : (i.val + (t + 1)) % k = ((i.val + t) % k + 1) % k := by
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      have hlt : (i.val + t) % k < k := Nat.mod_lt _ hk
      have h2 := mod_of_lt_two_mul (a := (i.val + t) % k + 1) (n := k) hk (by omega)
      rw [h1, h2]
      split_ifs <;> omega
  apply hnu
  ext z
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨j, rfl⟩ := hsurj z
  let t := if i.val ≤ j.val then j.val - i.val else j.val + k - i.val
  have hmem := hwalk t
  have hidx : stepIdx^[t] i = j := by
    ext
    rw [hiter_val t]
    simp only [t]
    split_ifs with hle
    · have : i.val + (j.val - i.val) = j.val := by omega
      rw [this, Nat.mod_eq_of_lt j.isLt]
    · have : i.val + (j.val + k - i.val) = j.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  rw [hidx] at hmem
  exact hmem

lemma not_singleCycle_of_pair {k : Nat} (hk : 2 < k) {W M : Fin k → Fin k}
    (hW : IsMatching W) (hM : IsMatching M) {a b : Fin k}
    (habW : W a = b) (habM : M a = b) : ¬ SingleCycle W M := by
  intro hsc
  have hbaW : W b = a := by rw [← habW, hW.1 a]
  have hbaM : M b = a := by rw [← habM, hM.1 a]
  refine hsc ({a, b} : Finset (Fin k)) (by simp) ?_ ?_ ?_
  · intro heq
    have hc := congrArg Finset.card heq
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hle : ({a, b} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr habW
    · exact Or.inl hbaW
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr habM
    · exact Or.inl hbaM

lemma not_singleCycle_of_quad {k : Nat} (hk : 4 < k) {W M : Fin k → Fin k}
    (hW : IsMatching W) (hM : IsMatching M) {a b c d : Fin k}
    (h1 : W a = b) (h2 : M b = c) (h3 : W c = d) (h4 : M d = a) : ¬ SingleCycle W M := by
  intro hsc
  have h1' : W b = a := by rw [← h1, hW.1 a]
  have h2' : M c = b := by rw [← h2, hM.1 b]
  have h3' : W d = c := by rw [← h3, hW.1 c]
  have h4' : M a = d := by rw [← h4, hM.1 d]
  refine hsc ({a, b, c, d} : Finset (Fin k)) (by simp) ?_ ?_ ?_
  · intro heq
    have hc := congrArg Finset.card heq
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have h1 : ({a, b, c, d} : Finset (Fin k)).card ≤ ({b, c, d} : Finset (Fin k)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ({b, c, d} : Finset (Fin k)).card ≤ ({c, d} : Finset (Fin k)).card + 1 :=
      Finset.card_insert_le _ _
    have h3 : ({c, d} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1'
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h3'))
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr h4'))
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inl h2')
    · exact Or.inl h4

def conjBy (m : Nat) (hm : 0 < m) (k : Nat) (M : Fin (2 * m) → Fin (2 * m)) :
    Fin (2 * m) → Fin (2 * m) :=
  fun x => cycAdd m hm (M (cycAdd m hm x (2 * m - k % (2 * m)))) k

lemma conjBy_isMatching (m : Nat) (hm : 0 < m) (k : Nat) {M : Fin (2 * m) → Fin (2 * m)}
    (hM : IsMatching M) : IsMatching (conjBy m hm k M) := by
  constructor
  · intro x
    simp only [conjBy, cycAdd_unshift, hM.1, cycAdd_shift]
  · intro x heq
    have h1 := congrArg (fun z => cycAdd m hm z (2 * m - k % (2 * m))) heq
    simp only [conjBy, cycAdd_unshift] at h1
    exact hM.2 _ h1

lemma conjBy_singleCycle (m : Nat) (hm : 0 < m) (k : Nat) {W M : Fin (2 * m) → Fin (2 * m)} :
    SingleCycle (conjBy m hm k W) (conjBy m hm k M) ↔ SingleCycle W M := by
  constructor
  · intro hsc D hne hnu hDW hDM
    let D' := D.image (fun x => cycAdd m hm x k)
    have hne' : D'.Nonempty := hne.image _
    have hnu' : D' ≠ Finset.univ := by
      intro heq
      apply hnu
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hmem : cycAdd m hm x k ∈ D' := by rw [heq]; exact Finset.mem_univ _
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      have hyx' := congrArg (fun z => cycAdd m hm z (2 * m - k % (2 * m))) hyx
      simp only [cycAdd_unshift] at hyx'
      exact hyx' ▸ hy
    refine hsc D' hne' hnu' ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨W x, hDW x hx, ?_⟩
      simp only [conjBy, cycAdd_unshift]
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨M x, hDM x hx, ?_⟩
      simp only [conjBy, cycAdd_unshift]
  · intro hsc D hne hnu hDW hDM
    let D' := D.image (fun x => cycAdd m hm x (2 * m - k % (2 * m)))
    have hne' : D'.Nonempty := hne.image _
    have hnu' : D' ≠ Finset.univ := by
      intro heq
      apply hnu
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hmem : cycAdd m hm x (2 * m - k % (2 * m)) ∈ D' := by rw [heq]; exact Finset.mem_univ _
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      have hyx' := congrArg (fun z => cycAdd m hm z k) hyx
      simp only [cycAdd_shift] at hyx'
      exact hyx' ▸ hy
    refine hsc D' hne' hnu' ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨conjBy m hm k W x, hDW x hx, ?_⟩
      simp only [conjBy, cycAdd_unshift]
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨conjBy m hm k M x, hDM x hx, ?_⟩
      simp only [conjBy, cycAdd_unshift]

def pairedP (m : Nat) (w : Fin (2 * m) → Fin m) : Prop :=
  ∀ a, (Finset.univ.filter (fun i => w i = a)).card = 2

lemma exists_partner {m : Nat} {w : Fin (2 * m) → Fin m} (hw : pairedP m w) (x : Fin (2 * m)) :
    ∃ y, y ≠ x ∧ w y = w x := by
  have hc := hw (w x)
  have hx : x ∈ Finset.univ.filter (fun i => w i = w x) := by simp
  have he : ((Finset.univ.filter (fun i => w i = w x)).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hx, hc]
  have hne : ((Finset.univ.filter (fun i => w i = w x)).erase x).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := hne
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  exact ⟨y, hy.1, hy.2⟩

noncomputable def invOf {m : Nat} (w : Fin (2 * m) → Fin m) (hw : pairedP m w) :
    Fin (2 * m) → Fin (2 * m) :=
  fun x => Classical.choose (exists_partner hw x)

lemma invOf_ne {m : Nat} {w : Fin (2 * m) → Fin m} (hw : pairedP m w) (x : Fin (2 * m)) :
    invOf w hw x ≠ x :=
  (Classical.choose_spec (exists_partner hw x)).1

lemma invOf_w {m : Nat} {w : Fin (2 * m) → Fin m} (hw : pairedP m w) (x : Fin (2 * m)) :
    w (invOf w hw x) = w x :=
  (Classical.choose_spec (exists_partner hw x)).2

lemma invOf_unique {m : Nat} {w : Fin (2 * m) → Fin m} (hw : pairedP m w) {x y : Fin (2 * m)}
    (hne : y ≠ x) (heq : w y = w x) : y = invOf w hw x := by
  let S := Finset.univ.filter (fun i => w i = w x)
  have hc : S.card = 2 := hw (w x)
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S, heq]
  have hz : invOf w hw x ∈ S := by simp [S, invOf_w hw x]
  have hsub : ({x, invOf w hw x} : Finset (Fin (2 * m))) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hpair_card : ({x, invOf w hw x} : Finset (Fin (2 * m))).card = 2 :=
    Finset.card_pair (invOf_ne hw x).symm
  have hSeq : ({x, invOf w hw x} : Finset (Fin (2 * m))) = S :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← hSeq] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | h
  · exact absurd rfl hne
  · exact h

lemma invOf_isMatching {m : Nat} {w : Fin (2 * m) → Fin m} (hw : pairedP m w) :
    IsMatching (invOf w hw) := by
  refine ⟨fun x => ?_, invOf_ne hw⟩
  exact (invOf_unique hw (invOf_ne hw x).symm (invOf_w hw x).symm).symm

lemma pairedOfMatching {m : Nat} {W : Fin (2 * m) → Fin (2 * m)} (hW : IsMatching W) :
    ∃ w : Fin (2 * m) → Fin m, ∃ hw : pairedP m w, invOf w hw = W := by
  let reps := Finset.univ.filter (fun x : Fin (2 * m) => x < W x)
  let anti := Finset.univ.filter (fun x : Fin (2 * m) => W x < x)
  have hdisj : Disjoint reps anti := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [reps, anti, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hunion : (Finset.univ : Finset (Fin (2 * m))) = reps ∪ anti := by
    ext x
    simp only [reps, anti, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact lt_or_gt_of_ne (hW.2 x).symm
  have hcard_eq : reps.card = anti.card := by
    refine Finset.card_bij (fun x _ => W x) ?_ ?_ ?_
    · intro x hx
      simp only [reps, anti, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hW.1 x]; exact hx
    · intro x₁ _ x₂ _ heq; exact hW.inj heq
    · intro y hy
      simp only [reps, anti, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨W y, ?_, hW.1 y⟩
      rw [hW.1 y]; exact hy
  have hreps_card : reps.card = m := by
    have hu : (Finset.univ : Finset (Fin (2 * m))).card = 2 * m := by simp
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq] at hu
    omega
  let e : {x // x ∈ reps} ≃ Fin m := reps.equivFinOfCardEq hreps_card
  let repOf : Fin (2 * m) → {x // x ∈ reps} := fun x =>
    if h : x < W x then ⟨x, by simp [reps, h]⟩
    else ⟨W x, by
      simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and, hW.1 x]
      rcases lt_or_gt_of_ne (hW.2 x).symm with hlt | hgt
      · exact absurd hlt h
      · exact hgt⟩
  let w : Fin (2 * m) → Fin m := fun x => e (repOf x)
  have hw_W : ∀ x, w (W x) = w x := by
    intro x
    simp only [w]
    congr 1
    apply Subtype.ext
    simp only [repOf]
    rcases lt_or_gt_of_ne (hW.2 x).symm with hlt | hgt
    · have h1 : ¬(W x < x) := not_lt.mpr (le_of_lt hlt)
      simp only [hW.1 x, hlt, h1, ↓reduceDIte]
    · have h1 : ¬(x < W x) := not_lt.mpr (le_of_lt hgt)
      simp only [hW.1 x, hgt, h1, ↓reduceDIte]
  have hpaired : pairedP m w := by
    intro a
    let r := (e.symm a).1
    have hr_mem : r ∈ reps := (e.symm a).2
    have hr_lt : r < W r := (Finset.mem_filter.mp hr_mem).2
    have hfilt : Finset.univ.filter (fun i => w i = a) = {r, W r} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hwi
        have heq : repOf i = e.symm a := by
          apply e.injective
          simpa [w] using hwi
        have hval := congrArg Subtype.val heq
        simp only [repOf] at hval
        split_ifs at hval with hi
        · exact Or.inl hval
        · right
          have := congrArg W hval
          rwa [hW.1 i] at this
      · rintro (rfl | rfl)
        · simp only [w, repOf, hr_lt, ↓reduceDIte]
          change e (e.symm a) = a
          exact e.apply_symm_apply a
        · rw [hw_W r]
          simp only [w, repOf, hr_lt, ↓reduceDIte]
          change e (e.symm a) = a
          exact e.apply_symm_apply a
    rw [hfilt, Finset.card_pair (hW.2 r).symm]
  refine ⟨w, hpaired, ?_⟩
  funext x
  exact (invOf_unique hpaired (hW.2 x) (hw_W x)).symm

def worksP (m : Nat) (w : Fin (2 * m) → Fin m) (P : Fin (m + 1) → Finset (Fin (2 * m))) : Prop :=
  (∀ j, (P j).card ≤ 1 ∨ ∃ x y, y.val = (x.val + 1) % (2 * m) ∧ P j = {x, y}) ∧
  (∀ x : Fin (2 * m), (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1) ∧
  ∀ (U : Finset (Fin (2 * m))) (π ρ : Equiv.Perm (Fin (2 * m))),
    (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
    let A := U.image (fun x => π x)
    let B := U.image (fun x => ρ x)
    A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
      (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card

lemma card_symmDiff_parity {α : Type*} [DecidableEq α] (A B S : Finset α) :
    ((A ∩ S).card % 2 ≠ (B ∩ S).card % 2) ↔ ((symmDiff A B ∩ S).card % 2 = 1) := by
  have h1 : A ∩ S = (A \ B ∩ S) ∪ (A ∩ B ∩ S) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have h2 : B ∩ S = (B \ A ∩ S) ∪ (A ∩ B ∩ S) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have h3 : symmDiff A B ∩ S = (A \ B ∩ S) ∪ (B \ A ∩ S) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff]
    tauto
  have hd1 : Disjoint (A \ B ∩ S) (A ∩ B ∩ S) := by
    rw [Finset.disjoint_left]; intro x ha hb
    simp only [Finset.mem_inter, Finset.mem_sdiff] at ha hb; exact ha.1.2 hb.1.2
  have hd2 : Disjoint (B \ A ∩ S) (A ∩ B ∩ S) := by
    rw [Finset.disjoint_left]; intro x ha hb
    simp only [Finset.mem_inter, Finset.mem_sdiff] at ha hb; exact ha.1.2 hb.1.1
  have hd3 : Disjoint (A \ B ∩ S) (B \ A ∩ S) := by
    rw [Finset.disjoint_left]; intro x ha hb
    simp only [Finset.mem_inter, Finset.mem_sdiff] at ha hb; exact ha.1.2 hb.1.1
  have hc1 := congrArg Finset.card h1
  have hc2 := congrArg Finset.card h2
  have hc3 := congrArg Finset.card h3
  rw [Finset.card_union_of_disjoint hd1] at hc1
  rw [Finset.card_union_of_disjoint hd2] at hc2
  rw [Finset.card_union_of_disjoint hd3] at hc3
  omega

lemma works_closed_odd_ge_two {m : Nat} {w : Fin (2 * m) → Fin m} (hw : pairedP m w)
    {P : Fin (m + 1) → Finset (Fin (2 * m))} (hworks : worksP m w P)
    {D : Finset (Fin (2 * m))} (hne : D.Nonempty) (hD : Closed (invOf w hw) D) :
    2 ≤ (Finset.univ.filter (fun j => (D ∩ P j).card % 2 = 1)).card := by
  let W := invOf w hw
  have hW : IsMatching W := invOf_isMatching hw
  have hDW : Closed W D := hD
  let U := D.filter (fun x => x < W x)
  let π : Equiv.Perm (Fin (2 * m)) := Equiv.refl _
  let ρfun : Fin (2 * m) → Fin (2 * m) := fun x => if x ∈ D then W x else x
  have hρ_inv : ∀ x, ρfun (ρfun x) = x := by
    intro x
    simp only [ρfun]
    by_cases hx : x ∈ D
    · have hWx : W x ∈ D := hDW x hx
      simp only [hx, hWx, ↓reduceIte, hW.1 x]
    · simp only [hx, ↓reduceIte]
  let ρ : Equiv.Perm (Fin (2 * m)) := ⟨ρfun, ρfun, hρ_inv, hρ_inv⟩
  have hπw : ∀ x, w (π x) = w x := fun _ => rfl
  have hρw : ∀ x, w (ρ x) = w x := by
    intro x; change w (ρfun x) = w x
    simp only [ρfun]
    split_ifs
    · exact invOf_w hw x
    · rfl
  let A := U.image (fun x => π x)
  let B := U.image (fun x => ρ x)
  have hA : A = U := by simp [A, π]
  have hB : B = D.filter (fun x => W x < x) := by
    ext y
    simp only [B, U, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxD, hxlt⟩, rfl⟩
      change (if x ∈ D then W x else x) ∈ D ∧ W (if x ∈ D then W x else x) < (if x ∈ D then W x else x)
      simp only [hxD, ↓reduceIte, hW.1 x]
      exact ⟨hDW x hxD, hxlt⟩
    · rintro ⟨hyD, hylt⟩
      have hWyD : W y ∈ D := hDW y hyD
      refine ⟨W y, ⟨hWyD, by rw [hW.1 y]; exact hylt⟩, ?_⟩
      change (if W y ∈ D then W (W y) else W y) = y
      simp only [hWyD, ↓reduceIte, hW.1 y]
  have hsymm : symmDiff A B = D := by
    ext x
    rw [Finset.mem_symmDiff, hA, hB]
    simp only [U, Finset.mem_filter]
    constructor
    · rintro (⟨⟨hx, _⟩, _⟩ | ⟨⟨hx, _⟩, _⟩) <;> exact hx
    · intro hx
      rcases lt_or_gt_of_ne (hW.2 x).symm with hlt | hgt
      · left; exact ⟨⟨hx, hlt⟩, fun h => lt_asymm hlt h.2⟩
      · right; exact ⟨⟨hx, hgt⟩, fun h => lt_asymm hgt h.2⟩
  have hAB_ne : A ≠ B := by
    intro heq
    rw [heq, symmDiff_self] at hsymm
    exact hne.ne_empty hsymm.symm
  have hres := hworks.2.2 U π ρ hπw hρw hAB_ne
  have hfeq :
      Finset.univ.filter (fun j => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2) =
      Finset.univ.filter (fun j => (D ∩ P j).card % 2 = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [card_symmDiff_parity A B (P j), hsymm]
  rwa [← hfeq]

def IsValidSched (m : Nat) (hm : 0 < m) (P : Fin (m + 1) → Finset (Fin (2 * m)))
    (M : Fin (2 * m) → Fin (2 * m)) : Prop :=
  IsMatching M ∧
  ∃ j₁ j₂ : Fin (m + 1), ∃ u v : Fin (2 * m),
    j₁ ≠ j₂ ∧ u ≠ v ∧ P j₁ = {u} ∧ P j₂ = {v} ∧ M u = v ∧ M v = u ∧
    (∀ j, j ≠ j₁ → j ≠ j₂ → ∃ x y, y = cycNext m hm x ∧ P j = {x, y} ∧ M x = y ∧ M y = x) ∧
    (∀ x : Fin (2 * m), (Finset.univ.filter (fun j => x ∈ P j)).card = 1)

lemma isValidSched_unique {m : Nat} {hm : 0 < m} {P : Fin (m + 1) → Finset (Fin (2 * m))}
    {M₁ M₂ : Fin (2 * m) → Fin (2 * m)}
    (h1 : IsValidSched m hm P M₁) (h2 : IsValidSched m hm P M₂) : M₁ = M₂ := by
  obtain ⟨hM1, j₁, j₂, u₁, v₁, hj12, huv1, hPj1, hPj2, hMu1, hMv1, hrest1, hcov1⟩ := h1
  obtain ⟨hM2, k₁, k₂, u₂, v₂, hk12, huv2, hPk1, hPk2, hMu2, hMv2, hrest2, _⟩ := h2
  have hsingle : ∀ j, (P j).card = 1 ↔ j = j₁ ∨ j = j₂ := by
    intro j
    constructor
    · intro hc
      by_contra hne
      have hne1 : j ≠ j₁ := fun h => hne (Or.inl h)
      have hne2 : j ≠ j₂ := fun h => hne (Or.inr h)
      obtain ⟨x, y, hy, hPj, _, _⟩ := hrest1 j hne1 hne2
      rw [hPj, Finset.card_pair (hy ▸ (cycNext_ne m hm x).symm)] at hc
      omega
    · rintro (rfl | rfl)
      · rw [hPj1]; simp
      · rw [hPj2]; simp
  have hk1_in : k₁ = j₁ ∨ k₁ = j₂ := (hsingle k₁).mp (by rw [hPk1]; simp)
  have hk2_in : k₂ = j₁ ∨ k₂ = j₂ := (hsingle k₂).mp (by rw [hPk2]; simp)
  funext x
  have hmem : ∃ j, x ∈ P j := by
    have hpos : 0 < (Finset.univ.filter (fun j => x ∈ P j)).card := by rw [hcov1 x]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  obtain ⟨j, hxj⟩ := hmem
  by_cases hj1 : j = j₁
  · rw [hj1, hPj1, Finset.mem_singleton] at hxj
    rw [hxj]
    rcases hk1_in with hk1_eq | hk1_eq
    · have hk2_eq : k₂ = j₂ := by
        rcases hk2_in with h | h
        · exact absurd (hk1_eq.trans h.symm) hk12
        · exact h
      have hu : u₁ = u₂ := Finset.singleton_injective (hPj1.symm.trans (hk1_eq ▸ hPk1))
      have hv : v₁ = v₂ := Finset.singleton_injective (hPj2.symm.trans (hk2_eq ▸ hPk2))
      rw [hMu1, hu, hv, hMu2]
    · have hk2_eq : k₂ = j₁ := by
        rcases hk2_in with h | h
        · exact h
        · exact absurd (hk1_eq.trans h.symm) hk12
      have hu : u₁ = v₂ := Finset.singleton_injective (hPj1.symm.trans (hk2_eq ▸ hPk2))
      have hv : v₁ = u₂ := Finset.singleton_injective (hPj2.symm.trans (hk1_eq ▸ hPk1))
      rw [hMu1, hu, hv, hMv2]
  · by_cases hj2 : j = j₂
    · rw [hj2, hPj2, Finset.mem_singleton] at hxj
      rw [hxj]
      rcases hk1_in with hk1_eq | hk1_eq
      · have hk2_eq : k₂ = j₂ := by
          rcases hk2_in with h | h
          · exact absurd (hk1_eq.trans h.symm) hk12
          · exact h
        have hu : u₁ = u₂ := Finset.singleton_injective (hPj1.symm.trans (hk1_eq ▸ hPk1))
        have hv : v₁ = v₂ := Finset.singleton_injective (hPj2.symm.trans (hk2_eq ▸ hPk2))
        rw [hMv1, hu, hv, hMv2]
      · have hk2_eq : k₂ = j₁ := by
          rcases hk2_in with h | h
          · exact h
          · exact absurd (hk1_eq.trans h.symm) hk12
        have hv : v₁ = u₂ := Finset.singleton_injective (hPj2.symm.trans (hk1_eq ▸ hPk1))
        have hu : u₁ = v₂ := Finset.singleton_injective (hPj1.symm.trans (hk2_eq ▸ hPk2))
        rw [hMv1, hu, hv, hMu2]
    · have hne_k1 : j ≠ k₁ := by rcases hk1_in with h | h <;> rw [h] <;> assumption
      have hne_k2 : j ≠ k₂ := by rcases hk2_in with h | h <;> rw [h] <;> assumption
      obtain ⟨a₁, b₁, _, hP1, hM1a, hM1b⟩ := hrest1 j hj1 hj2
      obtain ⟨a₂, b₂, _, hP2, hM2a, hM2b⟩ := hrest2 j hne_k1 hne_k2
      have hpair_eq : ({a₁, b₁} : Finset (Fin (2 * m))) = {a₂, b₂} := hP1.symm.trans hP2
      rw [hP1, Finset.mem_insert, Finset.mem_singleton] at hxj
      have hsub1 : a₁ ∈ ({a₂, b₂} : Finset (Fin (2 * m))) := by rw [← hpair_eq]; simp
      have hsub2 : b₁ ∈ ({a₂, b₂} : Finset (Fin (2 * m))) := by rw [← hpair_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub1 hsub2
      rcases hxj with hx_eq | hx_eq
      · rw [hx_eq]
        rcases hsub1 with ha_eq | ha_eq
        · rcases hsub2 with hb_eq | hb_eq
          · exfalso; exact hM1.2 a₁ (hM1a.trans (hb_eq.trans ha_eq.symm))
          · rw [hM1a, ha_eq, hb_eq, hM2a]
        · rcases hsub2 with hb_eq | hb_eq
          · rw [hM1a, ha_eq, hb_eq, hM2b]
          · exfalso; exact hM1.2 a₁ (hM1a.trans (hb_eq.trans ha_eq.symm))
      · rw [hx_eq]
        rcases hsub2 with hb_eq | hb_eq
        · rcases hsub1 with ha_eq | ha_eq
          · exfalso; exact hM1.2 b₁ (hM1b.trans (ha_eq.trans hb_eq.symm))
          · rw [hM1b, ha_eq, hb_eq, hM2a]
        · rcases hsub1 with ha_eq | ha_eq
          · rw [hM1b, ha_eq, hb_eq, hM2b]
          · exfalso; exact hM1.2 b₁ (hM1b.trans (ha_eq.trans hb_eq.symm))

lemma works_implies_validSched {m : Nat} (hm : 0 < m) {w : Fin (2 * m) → Fin m} (hw : pairedP m w)
    {P : Fin (m + 1) → Finset (Fin (2 * m))} (hworks : worksP m w P) :
    ∃ M, IsValidSched m hm P M ∧ SingleCycle (invOf w hw) M := by
  let W := invOf w hw
  have hW : IsMatching W := invOf_isMatching hw
  have hcov : ∀ x : Fin (2 * m), (Finset.univ.filter (fun j => x ∈ P j)).card = 1 := by
    intro x
    have hle := hworks.2.1 x
    by_contra hne
    have h0 : (Finset.univ.filter (fun j => x ∈ P j)).card = 0 := by omega
    have hx_none : ∀ j, x ∉ P j := by
      intro j hmem
      have hpos : 0 < (Finset.univ.filter (fun j => x ∈ P j)).card :=
        Finset.card_pos.mpr ⟨j, by simp [hmem]⟩
      omega
    let D : Finset (Fin (2 * m)) := {x, W x}
    have hD_cl : Closed W D := by
      intro z hz
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (hW.1 x)
    have hge2 := works_closed_odd_ge_two hw hworks (by simp [D]) hD_cl
    have hsub : Finset.univ.filter (fun j => (D ∩ P j).card % 2 = 1) ⊆
        Finset.univ.filter (fun j => W x ∈ P j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hWx
      have hemp : D ∩ P j = ∅ := by
        ext z
        simp only [D, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hz⟩
        · exact hx_none j hz
        · exact hWx hz
      rw [hemp] at hj; simp at hj
    have hle1 := le_trans (Finset.card_le_card hsub) (hworks.2.1 (W x))
    omega
  have hdisj_P : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hsub : ({j₁, j₂} : Finset (Fin (m + 1))) ⊆ Finset.univ.filter (fun j => x ∈ P j) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne, hcov x] at hc
    omega
  have hsum_card : ∑ j : Fin (m + 1), (P j).card = 2 * m := by
    have hbi : ∑ j : Fin (m + 1), (P j).card =
        ∑ x : Fin (2 * m), (Finset.univ.filter (fun j => x ∈ P j)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      simp
    rw [hbi]
    simp [hcov]
  have hcard_le2 : ∀ j, (P j).card ≤ 2 := by
    intro j
    rcases hworks.1 j with h1 | ⟨x, y, _, hPj⟩
    · omega
    · rw [hPj]; exact Finset.card_le_two
  let S1 := Finset.univ.filter (fun j : Fin (m + 1) => (P j).card = 1)
  have hodd_ge2 : 2 ≤ S1.card := by
    have hD_univ := works_closed_odd_ge_two hw hworks
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun _ _ => Finset.mem_univ _)
    have hfeq : Finset.univ.filter (fun j => (Finset.univ ∩ P j).card % 2 = 1) = S1 := by
      ext j
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.univ_inter]
      have := hcard_le2 j
      omega
    rwa [← hfeq]
  have hsum_def : ∑ j : Fin (m + 1), (2 - (P j).card) = 2 := by
    have hadd : ∑ j : Fin (m + 1), ((P j).card + (2 - (P j).card)) = ∑ _j : Fin (m + 1), 2 :=
      Finset.sum_congr rfl fun j _ => Nat.add_sub_of_le (hcard_le2 j)
    rw [Finset.sum_add_distrib, hsum_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hadd
    simp only [smul_eq_mul] at hadd
    omega
  have hS1_le2 : S1.card ≤ 2 := by
    have h1 : S1.card = ∑ _j ∈ S1, 1 := by simp
    have h2 : ∑ _j ∈ S1, 1 ≤ ∑ j ∈ S1, (2 - (P j).card) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have := (Finset.mem_filter.mp hj).2; omega
    have h3 : ∑ j ∈ S1, (2 - (P j).card) ≤ ∑ j : Fin (m + 1), (2 - (P j).card) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S1)
    omega
  have hS1_eq2 : S1.card = 2 := by omega
  obtain ⟨j₁, j₂, hj12, hS1_pair⟩ := Finset.card_eq_two.mp hS1_eq2
  have hj1_mem : j₁ ∈ S1 := by rw [hS1_pair]; simp
  have hj2_mem : j₂ ∈ S1 := by rw [hS1_pair]; simp
  have hj1_card : (P j₁).card = 1 := (Finset.mem_filter.mp hj1_mem).2
  have hj2_card : (P j₂).card = 1 := (Finset.mem_filter.mp hj2_mem).2
  obtain ⟨u, hPj1⟩ := Finset.card_eq_one.mp hj1_card
  obtain ⟨v, hPj2⟩ := Finset.card_eq_one.mp hj2_card
  have huv : u ≠ v := by
    intro heq
    have hdj := Finset.disjoint_left.mp (hdisj_P j₁ j₂ hj12)
    apply hdj (a := u)
    · rw [hPj1]; simp
    · rw [hPj2, heq]; simp
  have hother_card2 : ∀ j, j ≠ j₁ → j ≠ j₂ → (P j).card = 2 := by
    intro j h1 h2
    have hj_not : j ∉ S1 := by rw [hS1_pair]; simp [h1, h2]
    have hsum_split : ∑ i : Fin (m + 1), (2 - (P i).card) =
        ∑ i ∈ S1, (2 - (P i).card) + ∑ i ∈ Finset.univ \ S1, (2 - (P i).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hS1_sum : ∑ i ∈ S1, (2 - (P i).card) = 2 := by
      rw [hS1_pair, Finset.sum_pair hj12, hj1_card, hj2_card]
    have hrest_sum : ∑ i ∈ Finset.univ \ S1, (2 - (P i).card) = 0 := by omega
    have hj_in : j ∈ Finset.univ \ S1 := by simp [hj_not]
    have h0 := (Finset.sum_eq_zero_iff.mp hrest_sum) j hj_in
    have hle := hcard_le2 j
    omega
  have hother_edge : ∀ j, j ≠ j₁ → j ≠ j₂ → ∃ x y, y = cycNext m hm x ∧ P j = {x, y} := by
    intro j h1 h2
    have hc2 := hother_card2 j h1 h2
    rcases hworks.1 j with hle1 | ⟨x, y, hnext, hPj⟩
    · omega
    · refine ⟨x, y, ?_, hPj⟩
      ext; rw [cycNext_val_mod]; exact hnext
  have hex_scan : ∀ x : Fin (2 * m), ∃ j, x ∈ P j := by
    intro x
    have hpos : 0 < (Finset.univ.filter (fun j => x ∈ P j)).card := by rw [hcov x]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  let scanOf : Fin (2 * m) → Fin (m + 1) := fun x => Classical.choose (hex_scan x)
  have hscan_mem : ∀ x, x ∈ P (scanOf x) := fun x => Classical.choose_spec (hex_scan x)
  have hscan_unique : ∀ x j, x ∈ P j → scanOf x = j := by
    intro x j hxj
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj_P (scanOf x) j hne) (hscan_mem x) hxj
  have hex_partnerM : ∀ x : Fin (2 * m),
      ∃ y : Fin (2 * m),
        (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨
        (scanOf x ≠ j₁ ∧ scanOf x ≠ j₂ ∧ P (scanOf x) = {x, y} ∧ y ≠ x) := by
    intro x
    by_cases h1 : scanOf x = j₁
    · have hxu : x = u := by
        have := hscan_mem x; rw [h1, hPj1, Finset.mem_singleton] at this; exact this
      exact ⟨v, Or.inl ⟨hxu, rfl⟩⟩
    · by_cases h2 : scanOf x = j₂
      · have hxv : x = v := by
          have := hscan_mem x; rw [h2, hPj2, Finset.mem_singleton] at this; exact this
        exact ⟨u, Or.inr (Or.inl ⟨hxv, rfl⟩)⟩
      · obtain ⟨a, b, hnext, hPeq⟩ := hother_edge (scanOf x) h1 h2
        have hxmem := hscan_mem x
        rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at hxmem
        rcases hxmem with rfl | rfl
        · exact ⟨b, Or.inr (Or.inr ⟨h1, h2, hPeq, hnext ▸ cycNext_ne m hm x⟩)⟩
        · exact ⟨a, Or.inr (Or.inr ⟨h1, h2, by rw [hPeq, Finset.pair_comm], hnext ▸ (cycNext_ne m hm a).symm⟩)⟩
  let M : Fin (2 * m) → Fin (2 * m) := fun x => Classical.choose (hex_partnerM x)
  have hM_spec := fun x => Classical.choose_spec (hex_partnerM x)
  have hMu : M u = v := by
    rcases hM_spec u with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h1, _, _, _⟩
    · exact h
    · exact absurd h huv
    · exact absurd (hscan_unique u j₁ (by rw [hPj1]; simp)) h1
  have hMv : M v = u := by
    rcases hM_spec v with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h2, _, _⟩
    · exact absurd h.symm huv
    · exact h
    · exact absurd (hscan_unique v j₂ (by rw [hPj2]; simp)) h2
  have hM_edge : ∀ j, j ≠ j₁ → j ≠ j₂ → ∀ a b, P j = {a, b} → a ≠ b → M a = b ∧ M b = a := by
    intro j h1 h2 a b hPj hab
    have hsa : scanOf a = j := hscan_unique a j (by rw [hPj]; simp)
    have hsb : scanOf b = j := hscan_unique b j (by rw [hPj]; simp)
    have ha_ne_u : a ≠ u := by
      intro rfl; exact h1 (hsa.symm.trans (hscan_unique a j₁ (by rw [hPj1]; simp)))
    have ha_ne_v : a ≠ v := by
      intro rfl; exact h2 (hsa.symm.trans (hscan_unique a j₂ (by rw [hPj2]; simp)))
    have hb_ne_u : b ≠ u := by
      intro rfl; exact h1 (hsb.symm.trans (hscan_unique b j₁ (by rw [hPj1]; simp)))
    have hb_ne_v : b ≠ v := by
      intro rfl; exact h2 (hsb.symm.trans (hscan_unique b j₂ (by rw [hPj2]; simp)))
    constructor
    · rcases hM_spec a with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hPa, hne⟩
      · exact absurd h ha_ne_u
      · exact absurd h ha_ne_v
      · have hPa' : P j = {a, M a} := by rwa [← hsa]
        have hmem : M a ∈ ({a, b} : Finset (Fin (2 * m))) := by rw [← hPj, hPa']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact absurd h hne
        · exact h
    · rcases hM_spec b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hPb, hne⟩
      · exact absurd h hb_ne_u
      · exact absurd h hb_ne_v
      · have hPb' : P j = {b, M b} := by rwa [← hsb]
        have hmem : M b ∈ ({a, b} : Finset (Fin (2 * m))) := by rw [← hPj, hPb']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact h
        · exact absurd h hne
  have hM_match : IsMatching M := by
    constructor
    · intro x
      rcases hM_spec x with ⟨hxu, hy⟩ | ⟨hxv, hy⟩ | ⟨h1, h2, hPx, hne⟩
      · rw [hxu, show M u = v from hxu ▸ hy, hMv]
      · rw [hxv, show M v = u from hxv ▸ hy, hMu]
      · exact (hM_edge (scanOf x) h1 h2 x (M x) hPx hne.symm).2
    · intro x
      rcases hM_spec x with ⟨hxu, hy⟩ | ⟨hxv, hy⟩ | ⟨_, _, _, hne⟩
      · rw [hxu, show M u = v from hxu ▸ hy]; exact huv.symm
      · rw [hxv, show M v = u from hxv ▸ hy]; exact huv
      · exact hne
  have hvalid : IsValidSched m hm P M := by
    refine ⟨hM_match, j₁, j₂, u, v, hj12, huv, hPj1, hPj2, hMu, hMv, ?_, hcov⟩
    intro j h1 h2
    obtain ⟨x, y, hnext, hPj⟩ := hother_edge j h1 h2
    have hxy : x ≠ y := hnext ▸ (cycNext_ne m hm x).symm
    obtain ⟨hMx, hMy⟩ := hM_edge j h1 h2 x y hPj hxy
    exact ⟨x, y, hnext, hPj, hMx, hMy⟩
  refine ⟨M, hvalid, ?_⟩
  intro D hne hnu hDW hDM
  have hcontra : ∀ D' : Finset (Fin (2 * m)), D'.Nonempty → Closed W D' → Closed M D' →
      u ∉ D' → False := by
    intro D' hne' hDW' hDM' hu_not
    have hv_not : v ∉ D' := by
      intro hvD
      have := hDM' v hvD
      rw [hMv] at this
      exact hu_not this
    have hge2 := works_closed_odd_ge_two hw hworks hne' hDW'
    have hemp : Finset.univ.filter (fun j => (D' ∩ P j).card % 2 = 1) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      by_cases hj1 : j = j₁
      · rw [hj1]
        have : D' ∩ P j₁ = ∅ := by
          ext z; simp [hPj1]; rintro hz rfl; exact hu_not hz
        rw [this]; simp
      · by_cases hj2 : j = j₂
        · rw [hj2]
          have : D' ∩ P j₂ = ∅ := by
            ext z; simp [hPj2]; rintro hz rfl; exact hv_not hz
          rw [this]; simp
        · obtain ⟨x, y, hnext, hPj⟩ := hother_edge j hj1 hj2
          obtain ⟨hMx, hMy⟩ := hM_edge j hj1 hj2 x y hPj (hnext ▸ (cycNext_ne m hm x).symm)
          by_cases hxD : x ∈ D'
          · have hyD : y ∈ D' := hMx ▸ hDM' x hxD
            have heq : D' ∩ P j = {x, y} := by
              ext z; simp only [hPj, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨_, h⟩; exact h
              · rintro (rfl | rfl)
                · exact ⟨hxD, Or.inl rfl⟩
                · exact ⟨hyD, Or.inr rfl⟩
            rw [heq, Finset.card_pair (hnext ▸ (cycNext_ne m hm x).symm)]; simp
          · have hyD : y ∉ D' := fun h => hxD (hMy ▸ hDM' y h)
            have heq : D' ∩ P j = ∅ := by
              ext z; simp only [hPj, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]
              rintro ⟨hz, rfl | rfl⟩
              · exact hxD hz
              · exact hyD hz
            rw [heq]; simp
    rw [hemp] at hge2; simp at hge2
  by_cases hu : u ∈ D
  · have hne' : (Finset.univ \ D).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hnu (Finset.Subset.antisymm (Finset.subset_univ _) h)
    exact hcontra (Finset.univ \ D) hne' (closed_compl hW hDW) (closed_compl hM_match hDM)
      (by simp [hu])
  · exact hcontra D hne hDW hDM hu

lemma validSched_singleCycle_implies_works {m : Nat} (hm : 0 < m) {w : Fin (2 * m) → Fin m}
    (hw : pairedP m w) {P : Fin (m + 1) → Finset (Fin (2 * m))} {M : Fin (2 * m) → Fin (2 * m)}
    (hvalid : IsValidSched m hm P M) (hsc : SingleCycle (invOf w hw) M) :
    worksP m w P := by
  let W := invOf w hw
  have hW : IsMatching W := invOf_isMatching hw
  obtain ⟨hM, j₁, j₂, u, v, hj12, huv, hPj1, hPj2, hMu, hMv, hrest, hcov⟩ := hvalid
  refine ⟨?_, fun x => le_of_eq (hcov x), ?_⟩
  · intro j
    by_cases h1 : j = j₁
    · left; rw [h1, hPj1]; simp
    · by_cases h2 : j = j₂
      · left; rw [h2, hPj2]; simp
      · right
        obtain ⟨x, y, hnext, hPj, _, _⟩ := hrest j h1 h2
        exact ⟨x, y, by rw [hnext, cycNext_val_mod], hPj⟩
  · intro U π ρ hπw hρw A B hAB
    let D := symmDiff A B
    have hD_ne : D.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hbot : symmDiff A B = ⊥ := hemp
      exact hAB (symmDiff_eq_bot.mp hbot)
    have hD_W : Closed W D := by
      have hpair_perm : ∀ (σ : Equiv.Perm (Fin (2 * m))), (∀ x, w (σ x) = w x) →
          ∀ x, (σ x = x ∧ σ (W x) = W x) ∨ (σ x = W x ∧ σ (W x) = x) := by
        intro σ hσ x
        have h1 : σ x = x ∨ σ x = W x := by
          by_cases h : σ x = x
          · exact Or.inl h
          · exact Or.inr (invOf_unique hw h (hσ x))
        have h2 : σ (W x) = W x ∨ σ (W x) = x := by
          by_cases h : σ (W x) = W x
          · exact Or.inl h
          · right
            have := invOf_unique hw h (hσ (W x))
            rwa [show invOf w hw (W x) = x from hW.1 x] at this
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exfalso; exact hW.2 x (σ.injective (h2.trans h1.symm))
        · exfalso; exact hW.2 x (σ.injective (h1.trans h2.symm)).symm
        · exact Or.inr ⟨h1, h2⟩
      have hmem_perm : ∀ (σ : Equiv.Perm (Fin (2 * m))), (∀ x, w (σ x) = w x) →
          ∀ x, (x ∈ U.image σ ↔ x ∈ U) ∧ (W x ∈ U.image σ ↔ W x ∈ U) ∨
               (x ∈ U.image σ ↔ W x ∈ U) ∧ (W x ∈ U.image σ ↔ x ∈ U) := by
        intro σ hσ x
        rcases hpair_perm σ hσ x with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          constructor
          · simp only [Finset.mem_image]
            exact ⟨fun ⟨z, hz, hzx⟩ => σ.injective (hzx.trans h1.symm) ▸ hz, fun hx => ⟨x, hx, h1⟩⟩
          · simp only [Finset.mem_image]
            exact ⟨fun ⟨z, hz, hzx⟩ => σ.injective (hzx.trans h2.symm) ▸ hz, fun hx => ⟨W x, hx, h2⟩⟩
        · right
          constructor
          · simp only [Finset.mem_image]
            exact ⟨fun ⟨z, hz, hzx⟩ => σ.injective (hzx.trans h2.symm) ▸ hz, fun hx => ⟨W x, hx, h2⟩⟩
          · simp only [Finset.mem_image]
            exact ⟨fun ⟨z, hz, hzx⟩ => σ.injective (hzx.trans h1.symm) ▸ hz, fun hx => ⟨x, hx, h1⟩⟩
      intro x hx
      simp only [D, A, B, Finset.mem_symmDiff] at hx ⊢
      rcases hmem_perm π hπw x with ⟨hπ1, hπ2⟩ | ⟨hπ1, hπ2⟩ <;>
      rcases hmem_perm ρ hρw x with ⟨hρ1, hρ2⟩ | ⟨hρ1, hρ2⟩
      · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hρ1.mpr (hπ1.mp h1)) h2
        · exact absurd (hπ1.mpr (hρ1.mp h1)) h2
      · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨hρ2.mpr (hπ1.mp h1), fun h => h2 (hρ1.mpr (hπ2.mp h))⟩
        · left; exact ⟨hπ2.mpr (hρ1.mp h1), fun h => h2 (hπ1.mpr (hρ2.mp h))⟩
      · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨hρ2.mpr (hπ1.mp h1), fun h => h2 (hρ1.mpr (hπ2.mp h))⟩
        · left; exact ⟨hπ2.mpr (hρ1.mp h1), fun h => h2 (hπ1.mpr (hρ2.mp h))⟩
      · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hρ1.mpr (hπ1.mp h1)) h2
        · exact absurd (hπ1.mpr (hρ1.mp h1)) h2
    have hfeq :
        Finset.univ.filter (fun j => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2) =
        Finset.univ.filter (fun j => (D ∩ P j).card % 2 = 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact card_symmDiff_parity A B (P j)
    rw [hfeq]
    by_cases hDu : D = Finset.univ
    · rw [hDu]
      have hsub : ({j₁, j₂} : Finset (Fin (m + 1))) ⊆
          Finset.univ.filter (fun j => (Finset.univ ∩ P j).card % 2 = 1) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.univ_inter]
        rcases hj with rfl | rfl
        · rw [hPj1]; simp
        · rw [hPj2]; simp
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair hj12] at hc
    · have hnot_cl : ¬ Closed M D := fun hDM => hsc D hD_ne hDu hD_W hDM
      let cross := D.filter (fun x => M x ∉ D)
      have hcross_pos : 0 < cross.card := by
        apply Finset.card_pos.mpr
        unfold Closed at hnot_cl
        push Not at hnot_cl
        obtain ⟨x, hxD, hMx⟩ := hnot_cl
        exact ⟨x, Finset.mem_filter.mpr ⟨hxD, hMx⟩⟩
      have hcross_even : cross.card % 2 = 0 := card_crossing_even hW hM hD_W
      have hcross_ge2 : 2 ≤ cross.card := by omega
      have hscan_ex : ∀ x : Fin (2 * m), ∃ j, x ∈ P j := by
        intro x
        have hpos : 0 < (Finset.univ.filter (fun j => x ∈ P j)).card := by rw [hcov x]; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      let sc : Fin (2 * m) → Fin (m + 1) := fun x => Classical.choose (hscan_ex x)
      have hsc_mem : ∀ x, x ∈ P (sc x) := fun x => Classical.choose_spec (hscan_ex x)
      have hsc_inj : Set.InjOn sc cross := by
        intro x hx y hy hxy
        have ⟨hxD, hxM⟩ := Finset.mem_filter.mp hx
        have ⟨hyD, _⟩ := Finset.mem_filter.mp hy
        have hxP : x ∈ P (sc x) := hsc_mem x
        have hyP : y ∈ P (sc x) := hxy ▸ hsc_mem y
        by_cases hj1 : sc x = j₁
        · rw [hj1, hPj1, Finset.mem_singleton] at hxP hyP; exact hxP.trans hyP.symm
        · by_cases hj2 : sc x = j₂
          · rw [hj2, hPj2, Finset.mem_singleton] at hxP hyP; exact hxP.trans hyP.symm
          · obtain ⟨a, b, _, hPj, hMa, hMb⟩ := hrest (sc x) hj1 hj2
            rw [hPj, Finset.mem_insert, Finset.mem_singleton] at hxP hyP
            rcases hxP with rfl | rfl <;> rcases hyP with rfl | rfl
            · rfl
            · exfalso; exact hxM (hMa.symm ▸ hyD)
            · exfalso; exact hxM (hMb.symm ▸ hyD)
            · rfl
      have hsc_maps : ∀ x ∈ cross, sc x ∈ Finset.univ.filter (fun j => (D ∩ P j).card % 2 = 1) := by
        intro x hx
        simp only [cross, Finset.mem_filter] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxP : x ∈ P (sc x) := hsc_mem x
        by_cases hj1 : sc x = j₁
        · rw [hj1, hPj1] at hxP ⊢
          rw [Finset.mem_singleton] at hxP; subst hxP
          have : D ∩ {x} = {x} := by ext z; simp [hx.1]
          rw [this]; simp
        · by_cases hj2 : sc x = j₂
          · rw [hj2, hPj2] at hxP ⊢
            rw [Finset.mem_singleton] at hxP; subst hxP
            have : D ∩ {x} = {x} := by ext z; simp [hx.1]
            rw [this]; simp
          · obtain ⟨a, b, _, hPj, hMa, hMb⟩ := hrest (sc x) hj1 hj2
            rw [hPj] at hxP ⊢
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
            rcases hxP with rfl | rfl
            · have hb : b ∉ D := hMa ▸ hx.2
              have : D ∩ {x, b} = {x} := by
                ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hz, rfl | rfl⟩; rfl; exact absurd hz hb
                · rintro rfl; exact ⟨hx.1, Or.inl rfl⟩
              rw [this]; simp
            · have ha : a ∉ D := hMb ▸ hx.2
              have : D ∩ {a, x} = {x} := by
                ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hz, rfl | rfl⟩; exact absurd hz ha; rfl
                · rintro rfl; exact ⟨hx.1, Or.inr rfl⟩
              rw [this]; simp
      have hle : cross.card ≤ (Finset.univ.filter (fun j => (D ∩ P j).card % 2 = 1)).card := by
        calc cross.card = (cross.image sc).card := (Finset.card_image_of_injOn hsc_inj).symm
          _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.mpr hsc_maps)
      omega

def chordMatch (m : Nat) (hm : 0 < m) (u v : Fin (2 * m)) (x : Fin (2 * m)) : Fin (2 * m) :=
  let t := cycDist m u x
  let d := cycDist m u v
  if t = 0 then v
  else if t = d then u
  else if t < d then
    if t % 2 = 1 then cycNext m hm x else cycPrev m hm x
  else
    if t % 2 = 0 then cycNext m hm x else cycPrev m hm x

lemma chordMatch_val (m : Nat) (hm : 0 < m) (u v x : Fin (2 * m)) :
    (chordMatch m hm u v x).val =
      let t := cycDist m u x
      let d := cycDist m u v
      if t = 0 then v.val
      else if t = d then u.val
      else if t < d then
        if t % 2 = 1 then (if x.val + 1 < 2 * m then x.val + 1 else 0)
        else (if x.val = 0 then 2 * m - 1 else x.val - 1)
      else
        if t % 2 = 0 then (if x.val + 1 < 2 * m then x.val + 1 else 0)
        else (if x.val = 0 then 2 * m - 1 else x.val - 1) := by
  dsimp only [chordMatch, cycNext, cycPrev]; split_ifs <;> rfl

lemma chordMatch_isMatching (m : Nat) (hm : 0 < m) (u v : Fin (2 * m))
    (hpar : cycDist m u v % 2 = 1) : IsMatching (chordMatch m hm u v) := by
  have huv : u ≠ v := by intro h; subst h; rw [cycDist_self] at hpar; omega
  have hd_lt : cycDist m u v < 2 * m := cycDist_lt m hm u v
  constructor
  · intro x
    dsimp only [chordMatch]
    have ht_lt : cycDist m u x < 2 * m := cycDist_lt m hm u x
    by_cases ht0 : cycDist m u x = 0
    · have hxu : x = u := (cycDist_eq_zero_iff.mp ht0).symm
      have hdv : cycDist m u v ≠ 0 := by omega
      rw [hxu]
      simp only [cycDist_self, ↓reduceIte, hdv]
    · by_cases htd : cycDist m u x = cycDist m u v
      · have hxv : x = v := by
          rw [← cycAdd_cycDist m hm u x, htd, cycAdd_cycDist]
        have hdv : cycDist m u v ≠ 0 := by omega
        rw [hxv]
        simp only [hdv, cycDist_self, ↓reduceIte]
      · by_cases htlt : cycDist m u x < cycDist m u v
        · by_cases hmod : cycDist m u x % 2 = 1
          · have ht1 : cycDist m u (cycNext m hm x) = cycDist m u x + 1 := by
              rw [cycDist_next]; split_ifs <;> omega
            simp only [ht0, htd, htlt, hmod, ↓reduceIte, ht1]
            have h1 : cycDist m u x + 1 ≠ 0 := by omega
            have h2 : cycDist m u x + 1 ≠ cycDist m u v := by omega
            have h3 : cycDist m u x + 1 < cycDist m u v := by omega
            have h4 : (cycDist m u x + 1) % 2 ≠ 1 := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, cycPrev_cycNext]
          · have ht1 : cycDist m u (cycPrev m hm x) = cycDist m u x - 1 := by
              rw [cycDist_prev]; split_ifs <;> omega
            simp only [ht0, htd, htlt, hmod, ↓reduceIte, ht1]
            have h1 : cycDist m u x - 1 ≠ 0 := by omega
            have h2 : cycDist m u x - 1 ≠ cycDist m u v := by omega
            have h3 : cycDist m u x - 1 < cycDist m u v := by omega
            have h4 : (cycDist m u x - 1) % 2 = 1 := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, cycNext_cycPrev]
        · by_cases hmod : cycDist m u x % 2 = 0
          · have ht1 : cycDist m u (cycNext m hm x) = cycDist m u x + 1 := by
              rw [cycDist_next]; split_ifs <;> omega
            simp only [ht0, htd, htlt, hmod, ↓reduceIte, ht1]
            have h1 : cycDist m u x + 1 ≠ 0 := by omega
            have h2 : cycDist m u x + 1 ≠ cycDist m u v := by omega
            have h3 : ¬(cycDist m u x + 1 < cycDist m u v) := by omega
            have h4 : (cycDist m u x + 1) % 2 ≠ 0 := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, cycPrev_cycNext]
          · have ht1 : cycDist m u (cycPrev m hm x) = cycDist m u x - 1 := by
              rw [cycDist_prev]; split_ifs <;> omega
            simp only [ht0, htd, htlt, hmod, ↓reduceIte, ht1]
            have h1 : cycDist m u x - 1 ≠ 0 := by omega
            have h2 : cycDist m u x - 1 ≠ cycDist m u v := by omega
            have h3 : ¬(cycDist m u x - 1 < cycDist m u v) := by omega
            have h4 : (cycDist m u x - 1) % 2 = 0 := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, cycNext_cycPrev]
  · intro x
    dsimp only [chordMatch]
    split_ifs with h1 h2 h3 h4 h5
    · have hxu : x = u := (cycDist_eq_zero_iff.mp h1).symm
      exact hxu ▸ huv.symm
    · have hxv : x = v := by rw [← cycAdd_cycDist m hm u x, h2, cycAdd_cycDist]
      exact hxv ▸ huv
    · exact cycNext_ne m hm x
    · exact cycPrev_ne m hm x
    · exact cycNext_ne m hm x
    · exact cycPrev_ne m hm x

lemma chordMatch_symm (m : Nat) (hm : 0 < m) (u v : Fin (2 * m)) (hpar : cycDist m u v % 2 = 1) :
    chordMatch m hm u v = chordMatch m hm v u := by
  funext x
  dsimp only [chordMatch]
  have huv : u ≠ v := by intro h; subst h; rw [cycDist_self] at hpar; omega
  have hd_lt : cycDist m u v < 2 * m := cycDist_lt m hm u v
  have htx_lt : cycDist m u x < 2 * m := cycDist_lt m hm u x
  have hdv : cycDist m v u = 2 * m - cycDist m u v := by
    have := cycDist_symm_sum hm huv; omega
  by_cases h1 : cycDist m u x = 0
  · have hxu : x = u := (cycDist_eq_zero_iff.mp h1).symm
    rw [hxu, cycDist_self]
    have h2 : cycDist m v u ≠ 0 := by omega
    simp only [h2, ↓reduceIte]
  · by_cases h2 : cycDist m u x = cycDist m u v
    · have hxv : x = v := by rw [← cycAdd_cycDist m hm u x, h2, cycAdd_cycDist]
      rw [hxv, cycDist_self]
      have h3 : cycDist m u v ≠ 0 := by omega
      simp only [h3, ↓reduceIte]
    · by_cases hlt : cycDist m u x < cycDist m u v
      · have htv : cycDist m v x = cycDist m u x + (2 * m - cycDist m u v) := by
          simp only [cycDist] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
        have htv0 : cycDist m v x ≠ 0 := by omega
        have htvd : cycDist m v x ≠ cycDist m v u := by omega
        have htvlt : ¬(cycDist m v x < cycDist m v u) := by omega
        have hmod : (cycDist m u x % 2 = 1) ↔ (cycDist m v x % 2 = 0) := by omega
        simp only [h1, h2, hlt, htv0, htvd, htvlt, ↓reduceIte]
        by_cases hm1 : cycDist m u x % 2 = 1
        · have hm2 := hmod.mp hm1; simp only [hm1, hm2, ↓reduceIte]
        · have hm2 : ¬(cycDist m v x % 2 = 0) := fun h => hm1 (hmod.mpr h)
          simp only [hm1, hm2, ↓reduceIte]
      · have htv : cycDist m v x = cycDist m u x - cycDist m u v := by
          simp only [cycDist] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
        have htv0 : cycDist m v x ≠ 0 := by omega
        have htvd : cycDist m v x ≠ cycDist m v u := by omega
        have htvlt : cycDist m v x < cycDist m v u := by omega
        have hmod : (cycDist m u x % 2 = 0) ↔ (cycDist m v x % 2 = 1) := by omega
        simp only [h1, h2, hlt, htv0, htvd, htvlt, ↓reduceIte]
        by_cases hm1 : cycDist m u x % 2 = 0
        · have hm2 := hmod.mp hm1; simp only [hm1, hm2, ↓reduceIte]
        · have hm2 : ¬(cycDist m v x % 2 = 1) := fun h => hm1 (hmod.mpr h)
          simp only [hm1, hm2, ↓reduceIte]

lemma conjBy_chordMatch (m : Nat) (hm : 0 < m) (k : Nat) (u v : Fin (2 * m)) :
    conjBy m hm k (chordMatch m hm u v) = chordMatch m hm (cycAdd m hm u k) (cycAdd m hm v k) := by
  funext x
  dsimp only [conjBy, chordMatch]
  have hd_eq : cycDist m u v = cycDist m (cycAdd m hm u k) (cycAdd m hm v k) :=
    (cycDist_add_shift m hm u v k).symm
  have ht_eq : cycDist m u (cycAdd m hm x (2 * m - k % (2 * m))) =
      cycDist m (cycAdd m hm u k) x := by
    rw [← cycDist_add_shift m hm u (cycAdd m hm x (2 * m - k % (2 * m))) k, cycAdd_shift]
  rw [hd_eq, ht_eq]
  have hnext_conj : cycAdd m hm (cycNext m hm (cycAdd m hm x (2 * m - k % (2 * m)))) k = cycNext m hm x := by
    rw [cycNext_eq_cycAdd, cycNext_eq_cycAdd, cycAdd_add, Nat.add_comm 1 k, ← cycAdd_add, cycAdd_shift]
  have hprev_conj : cycAdd m hm (cycPrev m hm (cycAdd m hm x (2 * m - k % (2 * m)))) k = cycPrev m hm x := by
    have h1 := cycNext_cycPrev m hm (cycAdd m hm x (2 * m - k % (2 * m)))
    apply Function.Injective.eq_iff (f := cycNext m hm) (fun a b hab => by
      have := congrArg (cycPrev m hm) hab; rwa [cycPrev_cycNext, cycPrev_cycNext] at this) |>.mp
    rw [cycNext_cycPrev, cycNext_eq_cycAdd, cycAdd_add, Nat.add_comm k 1, ← cycAdd_add,
        ← cycNext_eq_cycAdd, h1, cycAdd_shift]
  split_ifs <;> simp only [hnext_conj, hprev_conj]

lemma validSched_eq_chordMatch {m : Nat} (hm : 0 < m)
    {P : Fin (m + 1) → Finset (Fin (2 * m))} {M : Fin (2 * m) → Fin (2 * m)}
    (hvalid : IsValidSched m hm P M) :
    ∃ u v : Fin (2 * m), u.val % 2 = 0 ∧ v.val % 2 = 1 ∧ M = chordMatch m hm u v := by
  obtain ⟨hM, j₁, j₂, u, v, hj12, huv, hPj1, hPj2, hMu, hMv, hrest, hcov⟩ := hvalid
  have hedge : ∀ x, x ≠ u → x ≠ v → M x = cycNext m hm x ∨ M x = cycPrev m hm x := by
    intro x hxu hxv
    have hpos : 0 < (Finset.univ.filter (fun j => x ∈ P j)).card := by rw [hcov x]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hxj : x ∈ P j := (Finset.mem_filter.mp hj).2
    have hj1 : j ≠ j₁ := by
      rintro rfl; rw [hPj1, Finset.mem_singleton] at hxj; exact hxu hxj
    have hj2 : j ≠ j₂ := by
      rintro rfl; rw [hPj2, Finset.mem_singleton] at hxj; exact hxv hxj
    obtain ⟨a, b, hnext, hPj, hMa, hMb⟩ := hrest j hj1 hj2
    rw [hPj, Finset.mem_insert, Finset.mem_singleton] at hxj
    rcases hxj with rfl | rfl
    · exact Or.inl (hMa.trans hnext)
    · rw [hMb, hnext, cycPrev_cycNext]; exact Or.inr rfl
  have harc : ∀ (a b : Fin (2 * m)), a ≠ b → M a = b → M b = a →
      (∀ x, x ≠ a → x ≠ b → M x = cycNext m hm x ∨ M x = cycPrev m hm x) →
      cycDist m a b % 2 = 1 ∧
      ∀ t : Nat, 0 < t → t < cycDist m a b →
        M (cycAdd m hm a t) =
          if t % 2 = 1 then cycNext m hm (cycAdd m hm a t)
          else cycPrev m hm (cycAdd m hm a t) := by
    intro a b hab hMa hMb hedge_ab
    have hd_lt : cycDist m a b < 2 * m := cycDist_lt m hm a b
    have hstep_ind : ∀ k : Nat, 2 * k + 1 < cycDist m a b →
        M (cycAdd m hm a (2 * k + 1)) = cycAdd m hm a (2 * k + 2) ∧
        M (cycAdd m hm a (2 * k + 2)) = cycAdd m hm a (2 * k + 1) ∧
        2 * k + 2 < cycDist m a b := by
      intro k
      induction k with
      | zero =>
        intro hlt
        set z := cycAdd m hm a 1
        have hza : z ≠ a := by
          intro h; have := cycAdd_inj (a := 1) (b := 0) (by omega) (by omega) (h.trans (cycAdd_zero m hm a).symm); omega
        have hzb : z ≠ b := by
          intro h
          have : cycDist m a z = cycDist m a b := by rw [h]
          rw [cycDist_cycAdd m hm a 1 (by omega)] at this; omega
        have hMz : M z = cycNext m hm z := by
          rcases hedge_ab z hza hzb with h | h
          · exact h
          · exfalso
            have hp : cycPrev m hm z = a := by
              rw [show z = cycNext m hm a from (cycNext_eq_cycAdd m hm a).symm, cycPrev_cycNext]
            rw [hp] at h
            have := congrArg M h
            rw [hM.1 z, hMa] at this
            exact hzb this
        have hnext_eq : cycNext m hm z = cycAdd m hm a 2 := by
          rw [cycNext_eq_cycAdd, cycAdd_add]
        rw [hnext_eq] at hMz
        have hM2 : M (cycAdd m hm a 2) = z := by rw [← hMz, hM.1 z]
        have h2lt : 2 < cycDist m a b := by
          by_contra hge
          have heq : 2 = cycDist m a b := by omega
          have h2b : cycAdd m hm a 2 = b := by rw [← cycAdd_cycDist m hm a b]; congr 1
          rw [h2b, hMb] at hM2
          exact hza hM2.symm
        exact ⟨hMz, hM2, h2lt⟩
      | succ k ih =>
        intro hlt
        obtain ⟨ih1, ih2, _⟩ := ih (by omega)
        set z := cycAdd m hm a (2 * (k + 1) + 1)
        have hza : z ≠ a := by
          intro h; have := cycAdd_inj (a := 2 * (k + 1) + 1) (b := 0) (by omega) (by omega)
            (h.trans (cycAdd_zero m hm a).symm); omega
        have hzb : z ≠ b := by
          intro h
          have : cycDist m a z = cycDist m a b := by rw [h]
          rw [cycDist_cycAdd m hm a (2 * (k + 1) + 1) (by omega)] at this; omega
        have hMz : M z = cycNext m hm z := by
          rcases hedge_ab z hza hzb with h | h
          · exact h
          · exfalso
            have hp : cycPrev m hm z = cycAdd m hm a (2 * k + 2) := by
              have hz_eq : z = cycNext m hm (cycAdd m hm a (2 * k + 2)) := by
                rw [cycNext_eq_cycAdd, cycAdd_add]; rfl
              rw [hz_eq, cycPrev_cycNext]
            rw [hp] at h
            have := congrArg M h
            rw [hM.1 z, ih2] at this
            have := cycAdd_inj (a := 2 * (k + 1) + 1) (b := 2 * k + 1) (by omega) (by omega) this
            omega
        have hnext_eq : cycNext m hm z = cycAdd m hm a (2 * (k + 1) + 2) := by
          rw [cycNext_eq_cycAdd, cycAdd_add]
        rw [hnext_eq] at hMz
        have hM2 : M (cycAdd m hm a (2 * (k + 1) + 2)) = z := by rw [← hMz, hM.1 z]
        have h2lt : 2 * (k + 1) + 2 < cycDist m a b := by
          by_contra hge
          have heq : 2 * (k + 1) + 2 = cycDist m a b := by omega
          have h2b : cycAdd m hm a (2 * (k + 1) + 2) = b := by rw [heq, cycAdd_cycDist]
          rw [h2b, hMb] at hM2
          exact hza hM2.symm
        exact ⟨hMz, hM2, h2lt⟩
    have hd_pos : 0 < cycDist m a b := by
      by_contra h0
      have hd0 : cycDist m a b = 0 := by omega
      exact hab (cycDist_eq_zero_iff.mp hd0)
    have hpar : cycDist m a b % 2 = 1 := by
      by_contra hne
      have h1 := (hstep_ind ((cycDist m a b - 2) / 2) (by omega)).2.2
      omega
    refine ⟨hpar, fun t ht0 htlt => ?_⟩
    by_cases hmod : t % 2 = 1
    · simp only [hmod, ↓reduceIte]
      have h1 := (hstep_ind (t / 2) (by omega)).1
      have hteq : 2 * (t / 2) + 1 = t := by omega
      have hteq2 : 2 * (t / 2) + 2 = t + 1 := by omega
      rw [hteq, hteq2] at h1
      rw [h1, cycNext_eq_cycAdd, cycAdd_add]
    · simp only [hmod, ↓reduceIte]
      have h1 := (hstep_ind ((t - 2) / 2) (by omega)).2.1
      have hteq : 2 * ((t - 2) / 2) + 2 = t := by omega
      have hteq2 : 2 * ((t - 2) / 2) + 1 = t - 1 := by omega
      rw [hteq, hteq2] at h1
      rw [h1]
      have hnext_t : cycAdd m hm a t = cycNext m hm (cycAdd m hm a (t - 1)) := by
        rw [cycNext_eq_cycAdd, cycAdd_add]; congr 1; omega
      rw [hnext_t, cycPrev_cycNext]
  obtain ⟨hpar_uv, harc1⟩ := harc u v huv hMu hMv hedge
  obtain ⟨hpar_vu, harc2⟩ := harc v u huv.symm hMv hMu (fun x hxv hxu => hedge x hxu hxv)
  have hM_eq : M = chordMatch m hm u v := by
    funext x
    dsimp only [chordMatch]
    have ht_lt : cycDist m u x < 2 * m := cycDist_lt m hm u x
    have hd_lt : cycDist m u v < 2 * m := cycDist_lt m hm u v
    have hx_eq : x = cycAdd m hm u (cycDist m u x) := (cycAdd_cycDist m hm u x).symm
    by_cases ht0 : cycDist m u x = 0
    · simp only [ht0, ↓reduceIte]
      rw [(cycDist_eq_zero_iff.mp ht0).symm, hMu]
    · by_cases htd : cycDist m u x = cycDist m u v
      · have hxv : x = v := by rw [hx_eq, htd, cycAdd_cycDist]
        have hdv : cycDist m u v ≠ 0 := by omega
        rw [hxv, hMv]
        simp only [hdv, ↓reduceIte]
      · by_cases htlt : cycDist m u x < cycDist m u v
        · simp only [ht0, htd, htlt, ↓reduceIte]
          conv_lhs => rw [hx_eq]
          rw [harc1 (cycDist m u x) (by omega) htlt, ← hx_eq]
        · simp only [ht0, htd, htlt, ↓reduceIte]
          have htdv : cycDist m v u = 2 * m - cycDist m u v := by
            have := cycDist_symm_sum hm huv; omega
          have htv : cycDist m v x = cycDist m u x - cycDist m u v := by
            simp only [cycDist] at htlt ⊢; split_ifs at htlt ⊢ <;> omega
          have hx_eq2 : x = cycAdd m hm v (cycDist m u x - cycDist m u v) := by
            rw [← htv, cycAdd_cycDist]
          have h2 := harc2 (cycDist m u x - cycDist m u v) (by omega) (by omega)
          rw [← hx_eq2] at h2
          rw [h2]
          have hmod_iff : ((cycDist m u x - cycDist m u v) % 2 = 1) ↔ (cycDist m u x % 2 = 0) := by omega
          by_cases hm1 : cycDist m u x % 2 = 0
          · have hm2 := hmod_iff.mpr hm1; simp only [hm1, hm2, ↓reduceIte]
          · have hm2 : ¬((cycDist m u x - cycDist m u v) % 2 = 1) := fun h => hm1 (hmod_iff.mp h)
            simp only [hm1, hm2, ↓reduceIte]
  have hpar_sum := cycDist_mod2 m u v
  by_cases hu0 : u.val % 2 = 0
  · have hv1 : v.val % 2 = 1 := by omega
    exact ⟨u, v, hu0, hv1, hM_eq⟩
  · have hv0 : v.val % 2 = 0 := by omega
    have hu1 : u.val % 2 = 1 := by omega
    exact ⟨v, u, hv0, hu1, hM_eq.trans (chordMatch_symm m hm u v hpar_uv)⟩

def schedOf (m : Nat) (hm : 0 < m) (u v : Fin (2 * m)) : Fin (m + 1) → Finset (Fin (2 * m)) :=
  fun j =>
    if j.val = 0 then {u}
    else if j.val = 1 then {v}
    else
      let k := j.val - 2
      let d := cycDist m u v
      let t := if 2 * k + 1 < d then 2 * k + 1 else 2 * k + 2
      {cycAdd m hm u t, cycNext m hm (cycAdd m hm u t)}

lemma schedOf_isValidSched (m : Nat) (hm : 0 < m) (u v : Fin (2 * m))
    (hpar : cycDist m u v % 2 = 1) :
    IsValidSched m hm (schedOf m hm u v) (chordMatch m hm u v) := by
  have hd_lt : cycDist m u v < 2 * m := cycDist_lt m hm u v
  have huv : u ≠ v := by intro h; subst h; rw [cycDist_self] at hpar; omega
  let j₁ : Fin (m + 1) := ⟨0, by omega⟩
  let j₂ : Fin (m + 1) := ⟨1, by omega⟩
  have hj12 : j₁ ≠ j₂ := by intro h; have := congrArg Fin.val h; simp [j₁, j₂] at this
  have hPj1 : schedOf m hm u v j₁ = {u} := by simp [schedOf, j₁]
  have hPj2 : schedOf m hm u v j₂ = {v} := by simp [schedOf, j₂]
  have hMu : chordMatch m hm u v u = v := by simp [chordMatch, cycDist_self]
  have hMv : chordMatch m hm u v v = u := by
    have hd0 : cycDist m u v ≠ 0 := by omega
    simp [chordMatch, hd0]
  refine ⟨chordMatch_isMatching m hm u v hpar, j₁, j₂, u, v, hj12, huv, hPj1, hPj2, hMu, hMv, ?_, ?_⟩
  · intro j h1 h2
    have hj0 : j.val ≠ 0 := fun h => h1 (Fin.ext h)
    have hj1 : j.val ≠ 1 := fun h => h2 (Fin.ext h)
    let k := j.val - 2
    let d := cycDist m u v
    let t := if 2 * k + 1 < d then 2 * k + 1 else 2 * k + 2
    have hPj : schedOf m hm u v j = {cycAdd m hm u t, cycNext m hm (cycAdd m hm u t)} := by
      simp [schedOf, hj0, hj1, k, d, t]
    have ht_lt : t < 2 * m := by dsimp only [t]; split_ifs <;> omega
    have ht_dist : cycDist m u (cycAdd m hm u t) = t := cycDist_cycAdd m hm u t ht_lt
    have hMx : chordMatch m hm u v (cycAdd m hm u t) = cycNext m hm (cycAdd m hm u t) := by
      dsimp only [chordMatch]
      rw [ht_dist]
      by_cases hlt : 2 * k + 1 < d
      · have ht_eq : t = 2 * k + 1 := if_pos hlt
        rw [ht_eq]
        have h0 : 2 * k + 1 ≠ 0 := by omega
        have hdne : 2 * k + 1 ≠ cycDist m u v := by omega
        have hlt' : 2 * k + 1 < cycDist m u v := hlt
        have hm1 : (2 * k + 1) % 2 = 1 := by omega
        simp only [h0, hdne, hlt', hm1, ↓reduceIte]
      · have ht_eq : t = 2 * k + 2 := if_neg hlt
        rw [ht_eq]
        have h0 : 2 * k + 2 ≠ 0 := by omega
        have hdne : 2 * k + 2 ≠ cycDist m u v := by omega
        have hlt2 : ¬(2 * k + 2 < cycDist m u v) := by omega
        have hm0 : (2 * k + 2) % 2 = 0 := by omega
        simp only [h0, hdne, hlt2, hm0, ↓reduceIte]
    have hM := chordMatch_isMatching m hm u v hpar
    exact ⟨cycAdd m hm u t, cycNext m hm (cycAdd m hm u t), rfl, hPj, hMx, by rw [← hMx, hM.1]⟩
  · intro x
    set tx := cycDist m u x
    set d := cycDist m u v
    have htx_lt : tx < 2 * m := cycDist_lt m hm u x
    have hd_lt' : d < 2 * m := hd_lt
    have hpar' : d % 2 = 1 := hpar
    have hx_eq : x = cycAdd m hm u tx := (cycAdd_cycDist m hm u x).symm
    let jx : Fin (m + 1) :=
      if h0 : tx = 0 then j₁
      else if hd : tx = d then j₂
      else if hlt : tx < d then ⟨(tx - 1) / 2 + 2, by omega⟩
      else ⟨(tx - 2) / 2 + 2, by omega⟩
    have hfilt : Finset.univ.filter (fun j => x ∈ schedOf m hm u v j) = {jx} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hmem
        dsimp only [schedOf] at hmem
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte, Finset.mem_singleton] at hmem
          have htx0 : tx = 0 := by simp only [tx, hmem, cycDist_self]
          ext; dsimp only [jx, j₁]; simp only [htx0, ↓reduceDIte, hj0]
        · by_cases hj1 : j.val = 1
          · simp only [hj1, Nat.one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hmem
            have htxd : tx = d := by simp only [tx, d, hmem]
            have hd0 : d ≠ 0 := by omega
            have hjx : jx = j₂ := by simp only [jx, htxd, hd0, ↓reduceDIte]
            rw [hjx]; ext; simp only [j₂, hj1]
          · simp only [hj0, hj1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
            let k := j.val - 2
            let t := if 2 * k + 1 < d then 2 * k + 1 else 2 * k + 2
            have ht_lt : t < 2 * m := by dsimp only [t]; split_ifs <;> omega
            have hnext_eq : cycNext m hm (cycAdd m hm u t) = cycAdd m hm u (t + 1) := by
              rw [cycNext_eq_cycAdd, cycAdd_add]
            have hmem' : x = cycAdd m hm u t ∨ x = cycAdd m hm u (t + 1) := by
              rwa [hnext_eq] at hmem
            have htx_val : tx = t ∨ tx = t + 1 := by
              rcases hmem' with h | h
              · left; simp only [tx, h, cycDist_cycAdd m hm u t ht_lt]
              · right
                have ht1_lt : t + 1 < 2 * m := by dsimp only [t]; split_ifs <;> omega
                simp only [tx, h, cycDist_cycAdd m hm u (t + 1) ht1_lt]
            ext
            dsimp only [jx]
            by_cases hlt : 2 * k + 1 < d
            · have ht_eq : t = 2 * k + 1 := if_pos hlt
              rw [ht_eq] at htx_val
              have htx0 : tx ≠ 0 := by omega
              have htxd : tx ≠ d := by omega
              have htxlt : tx < d := by omega
              simp only [htx0, htxd, htxlt, ↓reduceDIte]
              omega
            · have ht_eq : t = 2 * k + 2 := if_neg hlt
              rw [ht_eq] at htx_val
              have htx0 : tx ≠ 0 := by omega
              have htxd : tx ≠ d := by omega
              have htxlt : ¬(tx < d) := by omega
              simp only [htx0, htxd, htxlt, ↓reduceDIte]
              omega
      · rintro rfl
        by_cases htx0 : tx = 0
        · have hjx : jx = j₁ := by simp only [jx, htx0, ↓reduceDIte]
          rw [hjx, hPj1, Finset.mem_singleton, hx_eq, htx0, cycAdd_zero]
        · by_cases htxd : tx = d
          · have hd0 : d ≠ 0 := by omega
            have hjx : jx = j₂ := by simp only [jx, htxd, hd0, ↓reduceDIte]
            rw [hjx, hPj2, Finset.mem_singleton, hx_eq, htxd, cycAdd_cycDist]
          · by_cases htxlt : tx < d
            · have hjx : jx = ⟨(tx - 1) / 2 + 2, by omega⟩ := by
                simp only [jx, htx0, htxd, htxlt, ↓reduceDIte]
              rw [hjx]
              dsimp only [schedOf]
              have hne0 : (tx - 1) / 2 + 2 ≠ 0 := by omega
              have hne1 : (tx - 1) / 2 + 2 ≠ 1 := by omega
              have hlt' : 2 * ((tx - 1) / 2 + 2 - 2) + 1 < cycDist m u v := by omega
              simp only [hne0, hne1, hlt', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
                cycNext_eq_cycAdd, cycAdd_add]
              by_cases hm1 : tx % 2 = 1
              · left; rw [hx_eq]; congr 1; omega
              · right; rw [hx_eq]; congr 1; omega
            · have hjx : jx = ⟨(tx - 2) / 2 + 2, by omega⟩ := by
                simp only [jx, htx0, htxd, htxlt, ↓reduceDIte]
              rw [hjx]
              dsimp only [schedOf]
              have hne0 : (tx - 2) / 2 + 2 ≠ 0 := by omega
              have hne1 : (tx - 2) / 2 + 2 ≠ 1 := by omega
              have hlt' : ¬(2 * ((tx - 2) / 2 + 2 - 2) + 1 < cycDist m u v) := by omega
              simp only [hne0, hne1, hlt', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
                cycNext_eq_cycAdd, cycAdd_add]
              by_cases hm0 : tx % 2 = 0
              · left; rw [hx_eq]; congr 1; omega
              · right; rw [hx_eq]; congr 1; omega
    rw [hfilt]; simp

def T0 (m : Nat) (hm : 0 < m) : Fin (2 * m) → Fin (2 * m) :=
  fun x => if x.val % 2 = 0 then cycNext m hm x else cycPrev m hm x

def T1 (m : Nat) (hm : 0 < m) : Fin (2 * m) → Fin (2 * m) :=
  fun x => if x.val % 2 = 1 then cycNext m hm x else cycPrev m hm x

lemma T0_isMatching (m : Nat) (hm : 0 < m) : IsMatching (T0 m hm) := by
  constructor
  · intro x
    simp only [T0]
    by_cases h : x.val % 2 = 0
    · have h1 : (cycNext m hm x).val % 2 ≠ 0 := by simp [cycNext]; split_ifs <;> omega
      simp only [h, h1, ↓reduceIte, cycPrev_cycNext]
    · have h1 : (cycPrev m hm x).val % 2 = 0 := by simp [cycPrev]; split_ifs <;> omega
      simp only [h, h1, ↓reduceIte, cycNext_cycPrev]
  · intro x
    simp only [T0]
    split_ifs
    · exact cycNext_ne m hm x
    · exact cycPrev_ne m hm x

lemma T1_isMatching (m : Nat) (hm : 0 < m) : IsMatching (T1 m hm) := by
  constructor
  · intro x
    simp only [T1]
    by_cases h : x.val % 2 = 1
    · have h1 : (cycNext m hm x).val % 2 ≠ 1 := by simp [cycNext]; split_ifs <;> omega
      simp only [h, h1, ↓reduceIte, cycPrev_cycNext]
    · have h1 : (cycPrev m hm x).val % 2 = 1 := by simp [cycPrev]; split_ifs <;> omega
      simp only [h, h1, ↓reduceIte, cycNext_cycPrev]
  · intro x
    simp only [T1]
    split_ifs
    · exact cycNext_ne m hm x
    · exact cycPrev_ne m hm x

lemma chordMatch_eq_T0 (m : Nat) (hm : 0 < m) (u v : Fin (2 * m))
    (hu : u.val % 2 = 0) (hd : cycDist m u v = 1) :
    chordMatch m hm u v = T0 m hm := by
  funext x
  dsimp only [chordMatch, T0]
  rw [hd]
  have hv_eq : v = cycNext m hm u := by
    rw [← cycAdd_cycDist m hm u v, hd, cycNext_eq_cycAdd]
  by_cases h0 : cycDist m u x = 0
  · have hxu : x = u := (cycDist_eq_zero_iff.mp h0).symm
    simp only [h0, ↓reduceIte]
    rw [hxu]; simp only [hu, ↓reduceIte, hv_eq]
  · by_cases h1 : cycDist m u x = 1
    · have hxv : x = v := by rw [← cycAdd_cycDist m hm u x, h1, ← hd, cycAdd_cycDist]
      have hv_odd : v.val % 2 ≠ 0 := by rw [hv_eq]; dsimp only [cycNext]; split_ifs <;> omega
      rw [hxv, hd]
      simp only [show (1 : Nat) ≠ 0 by omega, hv_odd, ↓reduceIte]
      rw [hv_eq, cycPrev_cycNext]
    · have hlt : ¬(cycDist m u x < 1) := by omega
      have hpar : (cycDist m u x % 2 = 0) ↔ (x.val % 2 = 0) := by
        rw [cycDist_mod2]; omega
      simp only [h0, h1, hlt, ↓reduceIte]
      by_cases hx : x.val % 2 = 0
      · have hx' := hpar.mpr hx; simp only [hx, hx', ↓reduceIte]
      · have hx' : ¬(cycDist m u x % 2 = 0) := fun h => hx (hpar.mp h)
        simp only [hx, hx', ↓reduceIte]

lemma chordMatch_eq_T1 (m : Nat) (hm : 0 < m) (u v : Fin (2 * m))
    (hu : u.val % 2 = 0) (hd : cycDist m u v = 2 * m - 1) :
    chordMatch m hm u v = T1 m hm := by
  funext x
  dsimp only [chordMatch, T1]
  rw [hd]
  have hv_eq : v = cycPrev m hm u := by
    ext; simp only [cycDist] at hd; dsimp only [cycPrev]; split_ifs at hd ⊢ <;> omega
  by_cases h0 : cycDist m u x = 0
  · have hxu : x = u := (cycDist_eq_zero_iff.mp h0).symm
    have hu1 : u.val % 2 ≠ 1 := by omega
    simp only [h0, ↓reduceIte]
    rw [hxu]; simp only [hu1, ↓reduceIte, hv_eq]
  · by_cases h1 : cycDist m u x = 2 * m - 1
    · have hxv : x = v := by rw [← cycAdd_cycDist m hm u x, h1, ← hd, cycAdd_cycDist]
      have hv1 : v.val % 2 = 1 := by rw [hv_eq]; dsimp only [cycPrev]; split_ifs <;> omega
      rw [hxv, hd]
      simp only [show 2 * m - 1 ≠ 0 by omega, hv1, ↓reduceIte]
      rw [hv_eq, cycNext_cycPrev]
    · have hlt : cycDist m u x < 2 * m - 1 := by
        have := cycDist_lt m hm u x; omega
      have hpar : (cycDist m u x % 2 = 1) ↔ (x.val % 2 = 1) := by
        rw [cycDist_mod2]; omega
      simp only [h0, h1, hlt, ↓reduceIte]
      by_cases hx : x.val % 2 = 1
      · have hx' := hpar.mpr hx; simp only [hx, hx', ↓reduceIte]
      · have hx' : ¬(cycDist m u x % 2 = 1) := fun h => hx (hpar.mp h)
        simp only [hx, hx', ↓reduceIte]

lemma conjBy_one_T0 (m : Nat) (hm : 0 < m) :
    conjBy m hm 1 (T0 m hm) = T1 m hm := by
  rw [← chordMatch_eq_T0 m hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp [cycDist]),
      conjBy_chordMatch]
  have hpar : cycDist m (cycAdd m hm ⟨0, by omega⟩ 1) (cycAdd m hm ⟨1, by omega⟩ 1) % 2 = 1 := by
    rw [cycDist_add_shift]; simp [cycDist]
  rw [chordMatch_symm m hm _ _ hpar]
  apply chordMatch_eq_T1 m hm
  · rw [cycAdd_mod2]; simp
  · have hne : cycAdd m hm ⟨0, by omega⟩ 1 ≠ cycAdd m hm ⟨1, by omega⟩ 1 := by
      intro h; have := cycDist_add_shift m hm ⟨0, by omega⟩ ⟨1, by omega⟩ 1
      rw [h, cycDist_self] at this; simp [cycDist] at this
    have hsum := cycDist_symm_sum hm hne
    rw [cycDist_add_shift] at hsum
    have hd01 : cycDist m ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by simp [cycDist]
    omega

def S0 (m : Nat) (hm : 0 < m) (i : Fin m) : Fin (2 * m) → Fin (2 * m) :=
  let u : Fin (2 * m) := ⟨2 * i.val, by omega⟩
  chordMatch m hm u (cycAdd m hm u 3)

def S1 (m : Nat) (hm : 0 < m) (i : Fin m) : Fin (2 * m) → Fin (2 * m) :=
  let v : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩
  chordMatch m hm (cycAdd m hm v 3) v

lemma conjBy_one_S0 (m : Nat) (hm : 0 < m) (hm2 : 2 ≤ m) (i : Fin m) :
    conjBy m hm 1 (S0 m hm i) = S1 m hm i := by
  unfold S0 S1
  rw [conjBy_chordMatch]
  have hu : cycAdd m hm ⟨2 * i.val, by omega⟩ 1 = ⟨2 * i.val + 1, by omega⟩ := by
    ext; rw [cycAdd_val_of_lt m hm _ (by omega)]; dsimp only; split_ifs <;> omega
  have hv : cycAdd m hm (cycAdd m hm ⟨2 * i.val, by omega⟩ 3) 1 =
      cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3 := by
    rw [cycAdd_add, ← hu, cycAdd_add]
  rw [hu, hv]
  have hpar : cycDist m ⟨2 * i.val + 1, by omega⟩ (cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3) % 2 = 1 := by
    rw [cycDist_cycAdd m hm _ 3 (by omega)]
  exact chordMatch_symm m hm _ _ hpar

lemma S0_eq_conj (m : Nat) (hm : 0 < m) (i : Fin m) :
    S0 m hm i = conjBy m hm (2 * i.val) (S0 m hm ⟨0, hm⟩) := by
  unfold S0
  rw [conjBy_chordMatch]
  have h1 : cycAdd m hm ⟨2 * 0, by omega⟩ (2 * i.val) = ⟨2 * i.val, by omega⟩ := by
    ext; rw [cycAdd_val_of_lt m hm _ (by omega)]; dsimp only; split_ifs <;> omega
  have h2 : cycAdd m hm (cycAdd m hm ⟨2 * 0, by omega⟩ 3) (2 * i.val) =
      cycAdd m hm ⟨2 * i.val, by omega⟩ 3 := by
    rw [cycAdd_add, ← h1, cycAdd_add]; congr 1; omega
  rw [h1, h2]

lemma S0_spec (m : Nat) (hm : 2 ≤ m) (i : Fin m) :
    let a0 : Fin (2 * m) := ⟨2 * i.val, by omega⟩
    let a1 := cycAdd m (by omega) a0 1
    let b0 := cycAdd m (by omega) a0 2
    let b1 := cycAdd m (by omega) a0 3
    S0 m (by omega) i a0 = b1 ∧
    S0 m (by omega) i b1 = a0 ∧
    S0 m (by omega) i a1 = b0 ∧
    S0 m (by omega) i b0 = a1 ∧
    ∀ x, x ≠ a0 → x ≠ a1 → x ≠ b0 → x ≠ b1 → S0 m (by omega) i x = T0 m (by omega) x := by
  have hm0 : 0 < m := by omega
  intro a0 a1 b0 b1
  have hd : cycDist m a0 b1 = 3 := cycDist_cycAdd m hm0 a0 3 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [S0, chordMatch, a0, b1, cycDist_self]
  · dsimp only [S0, chordMatch, a0, b1]
    rw [cycDist_cycAdd m hm0 _ 3 (by omega)]
    simp
  · dsimp only [S0, chordMatch, a0, a1, b0, b1]
    rw [cycDist_cycAdd m hm0 _ 1 (by omega), cycDist_cycAdd m hm0 _ 3 (by omega)]
    simp only [show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ 3 by omega,
      show (1 : Nat) < 3 by omega, ↓reduceIte, cycNext_eq_cycAdd, cycAdd_add]
  · dsimp only [S0, chordMatch, a0, a1, b0, b1]
    rw [cycDist_cycAdd m hm0 _ 2 (by omega), cycDist_cycAdd m hm0 _ 3 (by omega)]
    simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 3 by omega,
      show (2 : Nat) < 3 by omega, show (2 : Nat) % 2 ≠ 1 by omega, ↓reduceIte]
    have h2 : cycAdd m hm0 ⟨2 * i.val, by omega⟩ 2 = cycNext m hm0 (cycAdd m hm0 ⟨2 * i.val, by omega⟩ 1) := by
      rw [cycNext_eq_cycAdd, cycAdd_add]
    rw [h2, cycPrev_cycNext]
  · intro x h0 h1 h2 h3
    dsimp only [S0, chordMatch, T0]
    change (let t := cycDist m a0 x; let d := cycDist m a0 b1;
      if t = 0 then b1 else if t = d then a0 else if t < d then
        if t % 2 = 1 then cycNext m hm0 x else cycPrev m hm0 x
      else if t % 2 = 0 then cycNext m hm0 x else cycPrev m hm0 x) = _
    dsimp only
    rw [hd]
    have ht0 : cycDist m a0 x ≠ 0 := by
      intro h; apply h0; rw [← cycAdd_cycDist m hm0 a0 x, h, cycAdd_zero]
    have ht1 : cycDist m a0 x ≠ 1 := by
      intro h; apply h1; rw [← cycAdd_cycDist m hm0 a0 x, h]
    have ht2 : cycDist m a0 x ≠ 2 := by
      intro h; apply h2; rw [← cycAdd_cycDist m hm0 a0 x, h]
    have ht3 : cycDist m a0 x ≠ 3 := by
      intro h; apply h3; rw [← cycAdd_cycDist m hm0 a0 x, h]
    have htlt : ¬(cycDist m a0 x < 3) := by omega
    have hpar : (cycDist m a0 x % 2 = 0) ↔ (x.val % 2 = 0) := by
      rw [cycDist_mod2]; dsimp only [a0]; omega
    simp only [ht0, ht3, htlt, ↓reduceIte]
    by_cases hx : x.val % 2 = 0
    · have hx' := hpar.mpr hx; simp only [hx, hx', ↓reduceIte]
    · have hx' : ¬(cycDist m a0 x % 2 = 0) := fun h => hx (hpar.mp h)
      simp only [hx, hx', ↓reduceIte]

lemma switch_lemma_S0 {m : Nat} (hm : 2 ≤ m) {W : Fin (2 * m) → Fin (2 * m)} (hW : IsMatching W)
    (i : Fin m) (hnotT0 : ¬ SingleCycle W (T0 m (by omega)))
    (hS0i : SingleCycle W (S0 m (by omega) i)) :
    ∃ j : Fin m, j ≠ i ∧ SingleCycle W (S0 m (by omega) j) := by
  have hm0 : 0 < m := by omega
  have hT0 := T0_isMatching m hm0
  have hexD : ∃ D : Finset (Fin (2 * m)), D.Nonempty ∧ D ≠ Finset.univ ∧ Closed W D ∧ Closed (T0 m hm0) D := by
    by_contra h
    apply hnotT0
    intro D h1 h2 h3 h4
    exact h ⟨D, h1, h2, h3, h4⟩
  obtain ⟨D, hD_ne, hD_nu, hDW, hDT0⟩ := hexD
  let c : Fin m → Bool := fun r => decide ((⟨2 * r.val, by omega⟩ : Fin (2 * m)) ∈ D)
  have htile : ∀ r : Fin m,
      ((⟨2 * r.val, by omega⟩ : Fin (2 * m)) ∈ D ↔ c r = true) ∧
      ((⟨2 * r.val + 1, by omega⟩ : Fin (2 * m)) ∈ D ↔ c r = true) := by
    intro r
    have h0 : (⟨2 * r.val, by omega⟩ : Fin (2 * m)) ∈ D ↔ c r = true := by simp [c]
    have hT0r : T0 m hm0 ⟨2 * r.val, by omega⟩ = ⟨2 * r.val + 1, by omega⟩ := by
      ext; dsimp only [T0]; split_ifs with h
      · simp only [cycNext, Fin.val_mk]; split_ifs <;> omega
      · exfalso; omega
    have h1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m)) ∈ D ↔
        (⟨2 * r.val, by omega⟩ : Fin (2 * m)) ∈ D := by
      constructor
      · intro h; have := hDT0 _ h; rw [← hT0r, hT0.1] at this; exact this
      · intro h; have := hDT0 _ h; rwa [hT0r] at this
    exact ⟨h0, h1.trans h0⟩
  let nextM : Fin m → Fin m := fun r => ⟨if r.val + 1 < m then r.val + 1 else 0, by split_ifs <;> omega⟩
  have hci : c i ≠ c (nextM i) := by
    intro heq
    apply hS0i D hD_ne hD_nu hDW
    intro x hx
    obtain ⟨ha0, hb1, ha1, hb0, hother⟩ := S0_spec m hm i
    set a0 : Fin (2 * m) := ⟨2 * i.val, by omega⟩
    set a1 := cycAdd m hm0 a0 1
    set b0 := cycAdd m hm0 a0 2
    set b1 := cycAdd m hm0 a0 3
    have ha1_eq : a1 = ⟨2 * i.val + 1, by omega⟩ := by
      ext; dsimp only [a1, a0]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; dsimp only; split_ifs <;> omega
    have hb0_eq : b0 = ⟨2 * (nextM i).val, by omega⟩ := by
      ext; dsimp only [b0, a0, nextM]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; dsimp only; split_ifs <;> omega
    have hb1_eq : b1 = ⟨2 * (nextM i).val + 1, by omega⟩ := by
      ext; dsimp only [b1, a0, nextM]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; dsimp only; split_ifs <;> omega
    by_cases h0 : x = a0
    · subst h0; rw [ha0, hb1_eq, (htile (nextM i)).2, ← heq, ← (htile i).1]; exact hx
    · by_cases h1 : x = a1
      · subst h1; rw [ha1, hb0_eq, (htile (nextM i)).1, ← heq, ← (htile i).2, ← ha1_eq]; exact hx
      · by_cases h2 : x = b0
        · subst h2; rw [hb0, ha1_eq, (htile i).2, heq, ← (htile (nextM i)).1, ← hb0_eq]; exact hx
        · by_cases h3 : x = b1
          · subst h3; rw [hb1, (htile i).1, heq, ← (htile (nextM i)).2, ← hb1_eq]; exact hx
          · rw [hother x h0 h1 h2 h3]; exact hDT0 x hx
  have hr_val : ∀ s : Nat, (nextM^[s] (nextM i)).val = (i.val + 1 + s) % m := by
    intro s
    induction s with
    | zero =>
      simp only [Function.iterate_zero_apply, add_zero]
      dsimp only [nextM]
      rw [mod_of_lt_two_mul hm0 (by omega)]; split_ifs <;> omega
    | succ s ihs =>
      rw [Function.iterate_succ_apply']
      dsimp only [nextM]
      rw [ihs]
      have h1 : (i.val + 1 + (s + 1)) % m = ((i.val + 1 + s) % m + 1) % m := by
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      have hlt' : (i.val + 1 + s) % m < m := Nat.mod_lt _ hm0
      have h2 := mod_of_lt_two_mul (a := (i.val + 1 + s) % m + 1) (n := m) hm0 (by omega)
      rw [h1, h2]
      split_ifs <;> omega
  have hex_j : ∃ j : Fin m, j ≠ i ∧ c j ≠ c (nextM j) := by
    by_contra hall
    push Not at hall
    have hstep : ∀ t : Nat, t < m → c (nextM^[t] (nextM i)) = c (nextM i) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro hlt
        rw [Function.iterate_succ_apply']
        set r := nextM^[t] (nextM i)
        have hr_ne : r ≠ i := by
          intro h
          have hv := congrArg Fin.val h
          rw [show r.val = (i.val + 1 + t) % m from hr_val t] at hv
          rw [mod_of_lt_two_mul hm0 (by omega)] at hv
          split_ifs at hv <;> omega
        rw [← hall r hr_ne]
        exact ih (by omega)
    have hlast := hstep (m - 1) (by omega)
    have hlast_eq : nextM^[m - 1] (nextM i) = i := by
      ext
      rw [hr_val (m - 1)]
      have : i.val + 1 + (m - 1) = i.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hlast_eq] at hlast
    exact hci hlast
  obtain ⟨j, hji, hcj⟩ := hex_j
  have hD_conn : ∀ D' : Finset (Fin (2 * m)), D' ≠ Finset.univ →
      Closed W D' → Closed (T0 m hm0) D' →
      ((⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∈ D' ↔
       (⟨2 * (nextM i).val, by omega⟩ : Fin (2 * m)) ∉ D') →
      ∀ A : Finset (Fin (2 * m)), A ⊆ D' → Closed W A → Closed (T0 m hm0) A →
        A = ∅ ∨ A = D' := by
    intro D' hD'nu hD'W hD'T0 hD'diff A hAD' hAW hAT0
    obtain ⟨ha0, hb1, ha1, hb0, hother⟩ := S0_spec m hm i
    set a0 : Fin (2 * m) := ⟨2 * i.val, by omega⟩
    set a1 := cycAdd m hm0 a0 1
    set b0 := cycAdd m hm0 a0 2
    set b1 := cycAdd m hm0 a0 3
    have ha1_eq : a1 = T0 m hm0 a0 := by
      ext; dsimp only [T0]; split_ifs with h
      · dsimp only [a1, a0]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; simp only [cycNext, Fin.val_mk]; split_ifs <;> omega
      · exfalso; dsimp only [a0] at h; omega
    have hb0_eq : b0 = ⟨2 * (nextM i).val, by omega⟩ := by
      ext; dsimp only [b0, a0, nextM]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; simp only [Fin.val_mk]; split_ifs <;> omega
    have hb1_eq : b1 = T0 m hm0 b0 := by
      ext; dsimp only [T0]; split_ifs with h
      · dsimp only [b1, b0, a0]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; simp only [cycNext]
        rw [cycAdd_val_of_lt m hm0 _ (by omega)]; simp only [Fin.val_mk]; split_ifs <;> omega
      · exfalso; dsimp only [b0, a0] at h; rw [cycAdd_mod2] at h; dsimp only at h; omega
    have havoid_empty : ∀ B : Finset (Fin (2 * m)), B ⊆ D' → Closed W B → Closed (T0 m hm0) B →
        a0 ∉ B → b0 ∉ B → B = ∅ := by
      intro B hBD' hBW hBT0 ha0B hb0B
      by_contra hneB
      have hneB' : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hneB
      have hnuB : B ≠ Finset.univ := fun h => hD'nu (Finset.Subset.antisymm (Finset.subset_univ _) (h ▸ hBD'))
      have ha1B : a1 ∉ B := fun h => ha0B (by have := hBT0 _ h; rw [ha1_eq, hT0.1] at this; exact this)
      have hb1B : b1 ∉ B := fun h => hb0B (by have := hBT0 _ h; rw [hb1_eq, hT0.1] at this; exact this)
      refine hS0i B hneB' hnuB hBW (fun x hx => ?_)
      have h0 : x ≠ a0 := fun h => ha0B (h ▸ hx)
      have h1 : x ≠ a1 := fun h => ha1B (h ▸ hx)
      have h2 : x ≠ b0 := fun h => hb0B (h ▸ hx)
      have h3 : x ≠ b1 := fun h => hb1B (h ▸ hx)
      rw [hother x h0 h1 h2 h3]; exact hBT0 x hx
    by_cases ha0D' : a0 ∈ D'
    · have hb0D' : b0 ∉ D' := hb0_eq ▸ hD'diff.mp ha0D'
      by_cases ha0A : a0 ∈ A
      · right
        have hsd := havoid_empty (D' \ A) Finset.sdiff_subset (closed_sdiff hW hD'W hAW)
          (closed_sdiff hT0 hD'T0 hAT0) (by simp [ha0A]) (by simp [hb0D'])
        rw [Finset.sdiff_eq_empty_iff_subset] at hsd
        exact Finset.Subset.antisymm hAD' hsd
      · left
        exact havoid_empty A hAD' hAW hAT0 ha0A (fun h => hb0D' (hAD' h))
    · have hb0D' : b0 ∈ D' := by
        rw [hb0_eq]; by_contra h; exact ha0D' (hD'diff.mpr h)
      by_cases hb0A : b0 ∈ A
      · right
        have hsd := havoid_empty (D' \ A) Finset.sdiff_subset (closed_sdiff hW hD'W hAW)
          (closed_sdiff hT0 hD'T0 hAT0) (by simp [ha0D']) (by simp [hb0A])
        rw [Finset.sdiff_eq_empty_iff_subset] at hsd
        exact Finset.Subset.antisymm hAD' hsd
      · left
        exact havoid_empty A hAD' hAW hAT0 (fun h => ha0D' (hAD' h)) hb0A
  refine ⟨j, hji, ?_⟩
  intro E hE_ne hE_nu hEW hES0j
  let D₁ := if c j = true then D else Finset.univ \ D
  let D₂ := Finset.univ \ D₁
  have hD1_ne : D₁.Nonempty := by
    simp only [D₁]; split_ifs
    · exact hD_ne
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hD_nu (Finset.Subset.antisymm (Finset.subset_univ _) h)
  have hD1_nu : D₁ ≠ Finset.univ := by
    simp only [D₁]; split_ifs
    · exact hD_nu
    · intro h
      obtain ⟨x, hx⟩ := hD_ne
      have : x ∈ Finset.univ \ D := by rw [h]; exact Finset.mem_univ x
      simp [hx] at this
  have hD2_nu : D₂ ≠ Finset.univ := by
    intro h
    obtain ⟨x, hx⟩ := hD1_ne
    have : x ∈ D₂ := by rw [h]; exact Finset.mem_univ x
    simp [D₂, hx] at this
  have hD1W : Closed W D₁ := by simp only [D₁]; split_ifs; exact hDW; exact closed_compl hW hDW
  have hD1T0 : Closed (T0 m hm0) D₁ := by simp only [D₁]; split_ifs; exact hDT0; exact closed_compl hT0 hDT0
  have hD2W : Closed W D₂ := closed_compl hW hD1W
  have hD2T0 : Closed (T0 m hm0) D₂ := closed_compl hT0 hD1T0
  have hD1_diff : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∈ D₁ ↔
      (⟨2 * (nextM i).val, by omega⟩ : Fin (2 * m)) ∉ D₁ := by
    simp only [D₁]
    split_ifs <;> simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, htile]
    · cases h1 : c i <;> cases h2 : c (nextM i) <;> simp_all
    · cases h1 : c i <;> cases h2 : c (nextM i) <;> simp_all
  have hD2_diff : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∈ D₂ ↔
      (⟨2 * (nextM i).val, by omega⟩ : Fin (2 * m)) ∉ D₂ := by
    simp only [D₂, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  obtain ⟨ha0, hb1, ha1, hb0, hother⟩ := S0_spec m hm j
  set a0 : Fin (2 * m) := ⟨2 * j.val, by omega⟩
  set a1 := cycAdd m hm0 a0 1
  set b0 := cycAdd m hm0 a0 2
  set b1 := cycAdd m hm0 a0 3
  have ha1_eq : a1 = ⟨2 * j.val + 1, by omega⟩ := by
    ext; dsimp only [a1, a0]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; dsimp only; split_ifs <;> omega
  have hb0_eq : b0 = ⟨2 * (nextM j).val, by omega⟩ := by
    ext; dsimp only [b0, a0, nextM]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; dsimp only; split_ifs <;> omega
  have hb1_eq : b1 = ⟨2 * (nextM j).val + 1, by omega⟩ := by
    ext; dsimp only [b1, a0, nextM]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; dsimp only; split_ifs <;> omega
  have ha0_D1 : a0 ∈ D₁ := by
    dsimp only [D₁, a0]; split_ifs with hc
    · exact (htile j).1.mpr hc
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, (htile j).1]; exact hc
  have ha1_D1 : a1 ∈ D₁ := by
    rw [ha1_eq]; dsimp only [D₁]; split_ifs with hc
    · exact (htile j).2.mpr hc
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, (htile j).2]; exact hc
  have hb0_nD1 : b0 ∉ D₁ := by
    rw [hb0_eq]; dsimp only [D₁]; split_ifs with hc
    · rw [(htile (nextM j)).1]; intro h; exact hcj (hc.trans h.symm)
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, (htile (nextM j)).1]
      cases h1 : c j <;> cases h2 : c (nextM j) <;> simp_all
  have hb1_nD1 : b1 ∉ D₁ := by
    rw [hb1_eq]; dsimp only [D₁]; split_ifs with hc
    · rw [(htile (nextM j)).2]; intro h; exact hcj (hc.trans h.symm)
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, (htile (nextM j)).2]
      cases h1 : c j <;> cases h2 : c (nextM j) <;> simp_all
  have hED1_even := even_card_of_closed hW (closed_inter hEW hD1W)
  let X := (E ∩ D₁) \ {a0, a1}
  have hT0a0 : T0 m hm0 a0 = a1 := by
    ext; dsimp only [T0]; split_ifs with h
    · dsimp only [a1, a0]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; simp only [cycNext, Fin.val_mk]; split_ifs <;> omega
    · exfalso; dsimp only [a0] at h; omega
  have hT0a1 : T0 m hm0 a1 = a0 := by rw [← hT0a0, hT0.1]
  have hX_T0 : Closed (T0 m hm0) X := by
    intro x hx
    simp only [X, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    push Not at hx
    have hxb0 : x ≠ b0 := fun h => hb0_nD1 (h ▸ hx.1.2)
    have hxb1 : x ≠ b1 := fun h => hb1_nD1 (h ▸ hx.1.2)
    have hS0x := hother x hx.2.1 hx.2.2 hxb0 hxb1
    refine ⟨⟨hS0x ▸ hES0j x hx.1.1, hD1T0 x hx.1.2⟩, ?_⟩
    rintro (h | h)
    · exact hx.2.2 (hT0.inj (h.trans hT0a1.symm))
    · exact hx.2.1 (hT0.inj (h.trans hT0a0.symm))
  have hX_even := even_card_of_closed hT0 hX_T0
  have hED1_split : E ∩ D₁ = X ∪ ((E ∩ D₁) ∩ {a0, a1}) := by
    ext x
    simp only [X, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases h : x ∈ ({a0, a1} : Finset (Fin (2 * m))) <;> simp [h]
  have hX_disj : Disjoint X ((E ∩ D₁) ∩ {a0, a1}) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [X, Finset.mem_sdiff, Finset.mem_inter] at h1 h2; exact h1.2 h2.2
  have ha_iff : a0 ∈ E ↔ a1 ∈ E := by
    rw [hED1_split, Finset.card_union_of_disjoint hX_disj] at hED1_even
    have hpair_even : ((E ∩ D₁) ∩ {a0, a1}).card % 2 = 0 := by omega
    by_cases h0 : a0 ∈ E <;> by_cases h1 : a1 ∈ E
    · simp [h0, h1]
    · exfalso
      have heq : (E ∩ D₁) ∩ {a0, a1} = {a0} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hzE, _⟩, rfl | rfl⟩; rfl; exact absurd hzE h1
        · rintro rfl; exact ⟨⟨h0, ha0_D1⟩, Or.inl rfl⟩
      rw [heq] at hpair_even; simp at hpair_even
    · exfalso
      have heq : (E ∩ D₁) ∩ {a0, a1} = {a1} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hzE, _⟩, rfl | rfl⟩; exact absurd hzE h0; rfl
        · rintro rfl; exact ⟨⟨h1, ha1_D1⟩, Or.inr rfl⟩
      rw [heq] at hpair_even; simp at hpair_even
    · simp [h0, h1]
  have hED1_T0 : Closed (T0 m hm0) (E ∩ D₁) := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    by_cases h0 : x = a0
    · subst h0; rw [hT0a0]; exact ⟨ha_iff.mp hx.1, ha1_D1⟩
    · by_cases h1 : x = a1
      · subst h1; rw [hT0a1]; exact ⟨ha_iff.mpr hx.1, ha0_D1⟩
      · have h2 : x ≠ b0 := fun h => hb0_nD1 (h ▸ hx.2)
        have h3 : x ≠ b1 := fun h => hb1_nD1 (h ▸ hx.2)
        exact ⟨hother x h0 h1 h2 h3 ▸ hES0j x hx.1, hD1T0 x hx.2⟩
  have hb0_iff : b0 ∈ E ↔ a1 ∈ E := by
    constructor
    · intro h; exact hb0 ▸ hES0j b0 h
    · intro h; exact ha1 ▸ hES0j a1 h
  have hb1_iff : b1 ∈ E ↔ a0 ∈ E := by
    constructor
    · intro h; exact hb1 ▸ hES0j b1 h
    · intro h; exact ha0 ▸ hES0j a0 h
  have hT0b0 : T0 m hm0 b0 = b1 := by
    ext; dsimp only [T0]; split_ifs with h
    · dsimp only [b1, b0, a0]; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; simp only [cycNext]
      rw [cycAdd_val_of_lt m hm0 _ (by omega)]; simp only [Fin.val_mk]; split_ifs <;> omega
    · exfalso; dsimp only [b0, a0] at h; rw [cycAdd_mod2] at h; dsimp only at h; omega
  have hT0b1 : T0 m hm0 b1 = b0 := by rw [← hT0b0, hT0.1]
  have hED2_T0 : Closed (T0 m hm0) (E ∩ D₂) := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    have hxa0 : x ≠ a0 := fun h => by
      have : a0 ∈ D₂ := h ▸ hx.2; simp [D₂, ha0_D1] at this
    have hxa1 : x ≠ a1 := fun h => by
      have : a1 ∈ D₂ := h ▸ hx.2; simp [D₂, ha1_D1] at this
    by_cases h2 : x = b0
    · subst h2; rw [hT0b0]
      exact ⟨hb1_iff.mpr (ha_iff.mpr (hb0_iff.mp hx.1)), by simp [D₂, hb1_nD1]⟩
    · by_cases h3 : x = b1
      · subst h3; rw [hT0b1]
        exact ⟨hb0_iff.mpr (ha_iff.mp (hb1_iff.mp hx.1)), by simp [D₂, hb0_nD1]⟩
      · exact ⟨hother x hxa0 hxa1 h2 h3 ▸ hES0j x hx.1, hD2T0 x hx.2⟩
  have hres1 := hD_conn D₁ hD1_nu hD1W hD1T0 hD1_diff (E ∩ D₁) Finset.inter_subset_right
    (closed_inter hEW hD1W) hED1_T0
  have hres2 := hD_conn D₂ hD2_nu hD2W hD2T0 hD2_diff (E ∩ D₂) Finset.inter_subset_right
    (closed_inter hEW hD2W) hED2_T0
  have hE_union : E = (E ∩ D₁) ∪ (E ∩ D₂) := by
    ext x; simp only [D₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases h : x ∈ D₁ <;> simp [h]
  rcases hres1 with h1 | h1 <;> rcases hres2 with h2 | h2
  · rw [h1, h2, Finset.union_empty] at hE_union
    exact hE_ne.ne_empty hE_union
  · have ha0E : a0 ∉ E := fun h => by
      have : a0 ∈ E ∩ D₁ := Finset.mem_inter.mpr ⟨h, ha0_D1⟩; rw [h1] at this; simp at this
    have hb1E : b1 ∈ E := by
      have : b1 ∈ E ∩ D₂ := by rw [h2]; simp [D₂, hb1_nD1]
      exact (Finset.mem_inter.mp this).1
    exact ha0E (hb1_iff.mp hb1E)
  · have ha0E : a0 ∈ E := by
      have : a0 ∈ E ∩ D₁ := by rw [h1]; exact ha0_D1
      exact (Finset.mem_inter.mp this).1
    have hb1E : b1 ∉ E := fun h => by
      have : b1 ∈ E ∩ D₂ := Finset.mem_inter.mpr ⟨h, by simp [D₂, hb1_nD1]⟩
      rw [h2] at this; simp at this
    exact hb1E (hb1_iff.mpr ha0E)
  · apply hE_nu
    rw [hE_union, h1, h2]
    ext x; simp only [D₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases h : x ∈ D₁ <;> simp [h]

lemma switch_lemma_S1 {m : Nat} (hm : 2 ≤ m) {W : Fin (2 * m) → Fin (2 * m)} (hW : IsMatching W)
    (i : Fin m) (hnotT1 : ¬ SingleCycle W (T1 m (by omega)))
    (hS1i : SingleCycle W (S1 m (by omega) i)) :
    ∃ j : Fin m, j ≠ i ∧ SingleCycle W (S1 m (by omega) j) := by
  have hm0 : 0 < m := by omega
  let W' := conjBy m hm0 (2 * m - 1) W
  have hW' : IsMatching W' := conjBy_isMatching m hm0 (2 * m - 1) hW
  have hconjW : conjBy m hm0 1 W' = W := by
    funext x; simp only [W', conjBy, cycAdd_add]
    have h1 : 1 % (2 * m) = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 * m - 1) % (2 * m) = 2 * m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    have h3 : cycAdd m hm0 x (2 * m - 1 + (2 * m - (2 * m - 1))) = x := by
      ext; rw [cycAdd_val]; rw [show 2 * m - 1 + (2 * m - (2 * m - 1)) = 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    rw [h3]
    ext; rw [cycAdd_val]; rw [show 2 * m - 1 + 1 = 2 * m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (W x).isLt]
  have hnotT0 : ¬ SingleCycle W' (T0 m hm0) := by
    intro hsc
    apply hnotT1
    rw [← hconjW, ← conjBy_one_T0 m hm0]
    exact (conjBy_singleCycle m hm0 1).mpr hsc
  have hS0i : SingleCycle W' (S0 m hm0 i) := by
    rw [← conjBy_singleCycle m hm0 1, hconjW, conjBy_one_S0 m hm0 hm i]
    exact hS1i
  obtain ⟨j, hji, hS0j⟩ := switch_lemma_S0 hm hW' i hnotT0 hS0i
  refine ⟨j, hji, ?_⟩
  rw [← hconjW, ← conjBy_one_S0 m hm0 hm j]
  exact (conjBy_singleCycle m hm0 1).mpr hS0j

lemma singleCycle_T1_T0 (m : Nat) (hm : 0 < m) :
    SingleCycle (T1 m hm) (T0 m hm) := by
  refine singleCycle_of_tour (by omega) (fun i => i) Function.surjective_id (fun i => ?_)
  by_cases h : i.val % 2 = 0
  · right; simp only [T0, h, ↓reduceIte, cycNext]
  · left
    have h1 : i.val % 2 = 1 := by omega
    simp only [T1, h1, ↓reduceIte, cycNext]

lemma singleCycle_T0_T1 (m : Nat) (hm : 0 < m) :
    SingleCycle (T0 m hm) (T1 m hm) := by
  intro D hne hnu hDW hDM
  exact singleCycle_T1_T0 m hm D hne hnu hDM hDW

lemma T1_forces_T0 (m : Nat) (hm : 2 ≤ m) {u v : Fin (2 * m)}
    (hu : u.val % 2 = 0) (hv : v.val % 2 = 1)
    (hsc : SingleCycle (T1 m (by omega)) (chordMatch m (by omega) u v)) :
    chordMatch m (by omega) u v = T0 m (by omega) := by
  have hm0 : 0 < m := by omega
  have hpar : cycDist m u v % 2 = 1 := by rw [cycDist_mod2]; omega
  have hd_lt : cycDist m u v < 2 * m := cycDist_lt m hm0 u v
  by_cases hd1 : cycDist m u v = 1
  · exact chordMatch_eq_T0 m hm0 u v hu hd1
  · exfalso
    have hd_ge3 : 3 ≤ cycDist m u v := by omega
    let a := cycAdd m hm0 u 1
    let b := cycAdd m hm0 u 2
    have ha_odd : a.val % 2 = 1 := by dsimp only [a]; rw [cycAdd_mod2]; omega
    have hT1a : T1 m hm0 a = b := by
      simp only [T1, ha_odd, ↓reduceIte, a, b, cycNext_eq_cycAdd, cycAdd_add]
    have hMa : chordMatch m hm0 u v a = b := by
      dsimp only [chordMatch, a]
      rw [cycDist_cycAdd m hm0 u 1 (by omega)]
      have h0 : (1 : Nat) ≠ 0 := by omega
      have hne : (1 : Nat) ≠ cycDist m u v := by omega
      have hlt : 1 < cycDist m u v := by omega
      simp only [h0, hne, hlt, ↓reduceIte, b, cycNext_eq_cycAdd, cycAdd_add]
    exact not_singleCycle_of_pair (by omega) (T1_isMatching m hm0)
      (chordMatch_isMatching m hm0 u v hpar) hT1a hMa hsc

lemma T0_forces_T1 (m : Nat) (hm : 2 ≤ m) {u v : Fin (2 * m)}
    (hu : u.val % 2 = 0) (hv : v.val % 2 = 1)
    (hsc : SingleCycle (T0 m (by omega)) (chordMatch m (by omega) u v)) :
    chordMatch m (by omega) u v = T1 m (by omega) := by
  have hm0 : 0 < m := by omega
  have hpar : cycDist m u v % 2 = 1 := by rw [cycDist_mod2]; omega
  have hd_lt : cycDist m u v < 2 * m := cycDist_lt m hm0 u v
  by_cases hd2 : cycDist m u v = 2 * m - 1
  · exact chordMatch_eq_T1 m hm0 u v hu hd2
  · exfalso
    have hd_le : cycDist m u v + 2 < 2 * m := by omega
    let a := cycAdd m hm0 u (cycDist m u v + 1)
    let b := cycAdd m hm0 u (cycDist m u v + 2)
    have ha_even : a.val % 2 = 0 := by dsimp only [a]; rw [cycAdd_mod2]; omega
    have hT0a : T0 m hm0 a = b := by
      simp only [T0, ha_even, ↓reduceIte, a, b, cycNext_eq_cycAdd, cycAdd_add]
    have hMa : chordMatch m hm0 u v a = b := by
      dsimp only [chordMatch, a]
      rw [cycDist_cycAdd m hm0 u (cycDist m u v + 1) (by omega)]
      have h0 : cycDist m u v + 1 ≠ 0 := by omega
      have hne : cycDist m u v + 1 ≠ cycDist m u v := by omega
      have hlt : ¬(cycDist m u v + 1 < cycDist m u v) := by omega
      have hmod : (cycDist m u v + 1) % 2 = 0 := by omega
      simp only [h0, hne, hlt, hmod, ↓reduceIte, b, cycNext_eq_cycAdd, cycAdd_add]
    exact not_singleCycle_of_pair (by omega) (T0_isMatching m hm0)
      (chordMatch_isMatching m hm0 u v hpar) hT0a hMa hsc

def longForcer (m : Nat) (hm : 5 ≤ m) (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 2 * m - 5)
    (hd_odd : d % 2 = 1) : Fin (2 * m) → Fin (2 * m) :=
  fun x =>
    if h1 : x.val = 2 then ⟨2 * m - 1, by omega⟩
    else if h2 : x.val = 2 * m - 1 then ⟨2, by omega⟩
    else if h3 : x.val = 3 then ⟨d + 1, by omega⟩
    else if h4 : x.val = d + 1 then ⟨3, by omega⟩
    else if h5 : x.val ≤ d then
      if h6 : x.val % 2 = 0 then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩
    else
      if h6 : x.val % 2 = 1 then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩

lemma longForcer_val (m : Nat) (hm : 5 ≤ m) (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 2 * m - 5)
    (hd_odd : d % 2 = 1) (x : Fin (2 * m)) :
    (longForcer m hm d hd1 hd2 hd_odd x).val =
      if x.val = 2 then 2 * m - 1
      else if x.val = 2 * m - 1 then 2
      else if x.val = 3 then d + 1
      else if x.val = d + 1 then 3
      else if x.val ≤ d then
        if x.val % 2 = 0 then x.val + 1 else x.val - 1
      else
        if x.val % 2 = 1 then x.val + 1 else x.val - 1 := by
  dsimp only [longForcer]
  split_ifs <;> rfl

lemma longForcer_isMatching (m : Nat) (hm : 5 ≤ m) (d : Nat) (hd1 : 5 ≤ d)
    (hd2 : d ≤ 2 * m - 5) (hd_odd : d % 2 = 1) :
    IsMatching (longForcer m hm d hd1 hd2 hd_odd) := by
  constructor
  · intro x
    ext
    by_cases h1 : x.val = 2
    · have hy : (longForcer m hm d hd1 hd2 hd_odd x).val = 2 * m - 1 := by
        rw [longForcer_val]; simp only [h1, ↓reduceIte]
      rw [longForcer_val, hy]; split_ifs <;> omega
    · by_cases h2 : x.val = 2 * m - 1
      · have hy : (longForcer m hm d hd1 hd2 hd_odd x).val = 2 := by
          rw [longForcer_val]; rw [if_neg h1, if_pos h2]
        rw [longForcer_val, hy]; simp only [↓reduceIte]; omega
      · by_cases h3 : x.val = 3
        · have hy : (longForcer m hm d hd1 hd2 hd_odd x).val = d + 1 := by
            rw [longForcer_val]; rw [if_neg h1, if_neg h2, if_pos h3]
          rw [longForcer_val, hy]
          have ha : d + 1 ≠ 2 := by omega
          have hb : d + 1 ≠ 2 * m - 1 := by omega
          have hc : d + 1 ≠ 3 := by omega
          simp only [ha, hb, hc, ↓reduceIte]; omega
        · by_cases h4 : x.val = d + 1
          · have hy : (longForcer m hm d hd1 hd2 hd_odd x).val = 3 := by
              rw [longForcer_val]; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            rw [longForcer_val, hy]
            have ha : (3 : Nat) ≠ 2 := by omega
            have hb : (3 : Nat) ≠ 2 * m - 1 := by omega
            simp only [ha, hb, ↓reduceIte]; omega
          · by_cases h5 : x.val ≤ d
            · by_cases h6 : x.val % 2 = 0
              · have hy : (longForcer m hm d hd1 hd2 hd_odd x).val = x.val + 1 := by
                  rw [longForcer_val]; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
                rw [longForcer_val, hy]; split_ifs <;> omega
              · have hy : (longForcer m hm d hd1 hd2 hd_odd x).val = x.val - 1 := by
                  rw [longForcer_val]; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
                rw [longForcer_val, hy]; split_ifs <;> omega
            · by_cases h6 : x.val % 2 = 1
              · have hy : (longForcer m hm d hd1 hd2 hd_odd x).val = x.val + 1 := by
                  rw [longForcer_val]; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
                rw [longForcer_val, hy]; split_ifs <;> omega
              · have hy : (longForcer m hm d hd1 hd2 hd_odd x).val = x.val - 1 := by
                  rw [longForcer_val]; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
                rw [longForcer_val, hy]; split_ifs <;> omega
  · intro x h
    have hv := congrArg Fin.val h
    rw [longForcer_val] at hv
    split_ifs at hv <;> omega

lemma longForcer_works (m : Nat) (hm : 5 ≤ m) (d : Nat) (hd1 : 5 ≤ d)
    (hd2 : d ≤ 2 * m - 5) (hd_odd : d % 2 = 1) :
    SingleCycle (longForcer m hm d hd1 hd2 hd_odd)
      (chordMatch m (by omega) ⟨0, by omega⟩ ⟨d, by omega⟩) := by
  have hm0 : 0 < m := by omega
  let W := longForcer m hm d hd1 hd2 hd_odd
  let M := chordMatch m hm0 ⟨0, by omega⟩ ⟨d, by omega⟩
  let tour : Fin (2 * m) → Fin (2 * m) := fun i =>
    if h1 : i.val ≤ 2 then ⟨i.val, by omega⟩
    else if h2 : i.val ≤ 2 * m - d + 1 then ⟨2 * m + 2 - i.val, by omega⟩
    else ⟨i.val + d - 2 * m + 1, by omega⟩
  have htour_val : ∀ i : Fin (2 * m), (tour i).val =
      if i.val ≤ 2 then i.val
      else if i.val ≤ 2 * m - d + 1 then 2 * m + 2 - i.val
      else i.val + d - 2 * m + 1 := by
    intro i; dsimp only [tour]; split_ifs <;> rfl
  have hsurj : Function.Surjective tour := by
    intro y
    by_cases h1 : y.val ≤ 2
    · refine ⟨⟨y.val, by omega⟩, ?_⟩; ext; rw [htour_val]; simp [h1]
    · by_cases h2 : y.val ≤ d
      · refine ⟨⟨y.val + 2 * m - d - 1, by omega⟩, ?_⟩
        ext; rw [htour_val]; dsimp only; split_ifs <;> omega
      · refine ⟨⟨2 * m + 2 - y.val, by omega⟩, ?_⟩
        ext; rw [htour_val]; dsimp only; split_ifs <;> omega
  refine singleCycle_of_tour (by omega) tour hsurj (fun i => ?_)
  have hM_val : ∀ x : Fin (2 * m), (M x).val =
      if x.val = 0 then d
      else if x.val = d then 0
      else if x.val < d then
        if x.val % 2 = 1 then x.val + 1 else x.val - 1
      else
        if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
    intro x
    rw [chordMatch_val]
    have h1 : cycDist m ⟨0, by omega⟩ x = x.val := by simp [cycDist]
    have h2 : cycDist m ⟨0, by omega⟩ ⟨d, by omega⟩ = d := by simp [cycDist]
    dsimp only; rw [h1, h2]
    by_cases hx0 : x.val = 0
    · simp [hx0]
    · by_cases hxd : x.val = d
      · simp [hx0, hxd]
      · by_cases hxlt : x.val < d
        · by_cases hp : x.val % 2 = 1 <;> simp only [hx0, hxd, hxlt, hp, ↓reduceIte] <;> split_ifs <;> omega
        · by_cases hp : x.val % 2 = 0 <;> simp only [hx0, hxd, hxlt, hp, ↓reduceIte] <;> split_ifs <;> omega
  set nxt : Fin (2 * m) := ⟨if i.val + 1 < 2 * m then i.val + 1 else 0, by split_ifs <;> omega⟩
  have hnxt : nxt.val = if i.val + 1 < 2 * m then i.val + 1 else 0 := rfl
  by_cases h0 : i.val = 0
  · left; ext
    have hti : (tour i).val = 0 := by rw [htour_val]; split_ifs <;> omega
    have htn : (tour nxt).val = 1 := by rw [htour_val, hnxt]; split_ifs <;> omega
    rw [htn, longForcer_val, hti]
    have ha : (0 : Nat) ≠ 2 := by omega
    have hb : (0 : Nat) ≠ 2 * m - 1 := by omega
    have hc : (0 : Nat) ≠ 3 := by omega
    have hd' : (0 : Nat) ≠ d + 1 := by omega
    have he : 0 ≤ d := by omega
    have hf : (0 : Nat) % 2 = 0 := by omega
    simp only [ha, hb, hc, hd', he, hf, ↓reduceIte]
  · by_cases h1 : i.val = 1
    · right; ext
      have hti : (tour i).val = 1 := by rw [htour_val]; split_ifs <;> omega
      have htn : (tour nxt).val = 2 := by rw [htour_val, hnxt]; split_ifs <;> omega
      rw [htn, hM_val, hti]
      have ha : (1 : Nat) ≠ 0 := by omega
      have hb : (1 : Nat) ≠ d := by omega
      have hc : 1 < d := by omega
      have hd' : (1 : Nat) % 2 = 1 := by omega
      simp only [ha, hb, hc, hd', ↓reduceIte]
    · by_cases h2 : i.val = 2
      · left; ext
        have hti : (tour i).val = 2 := by rw [htour_val]; split_ifs <;> omega
        have htn : (tour nxt).val = 2 * m - 1 := by rw [htour_val, hnxt]; split_ifs <;> omega
        rw [htn, longForcer_val, hti]; simp only [↓reduceIte]
      · by_cases h3 : i.val < 2 * m - d + 1
        · have hti : (tour i).val = 2 * m + 2 - i.val := by rw [htour_val]; split_ifs <;> omega
          have htn : (tour nxt).val = 2 * m + 1 - i.val := by rw [htour_val, hnxt]; split_ifs <;> omega
          by_cases hpar : i.val % 2 = 1
          · right; ext; rw [htn, hM_val, hti]; split_ifs <;> omega
          · left; ext; rw [htn, longForcer_val, hti]; split_ifs <;> omega
        · by_cases h4 : i.val = 2 * m - d + 1
          · left; ext
            have hti : (tour i).val = d + 1 := by rw [htour_val]; split_ifs <;> omega
            have htn : (tour nxt).val = 3 := by rw [htour_val, hnxt]; split_ifs <;> omega
            rw [htn, longForcer_val, hti]
            have ha : d + 1 ≠ 2 := by omega
            have hb : d + 1 ≠ 2 * m - 1 := by omega
            have hc : d + 1 ≠ 3 := by omega
            simp only [ha, hb, hc, ↓reduceIte]
          · by_cases h5 : i.val = 2 * m - 1
            · right; ext
              have hti : (tour i).val = d := by rw [htour_val]; split_ifs <;> omega
              have htn : (tour nxt).val = 0 := by rw [htour_val, hnxt]; split_ifs <;> omega
              rw [htn, hM_val, hti]
              have ha : d ≠ 0 := by omega
              simp only [ha, ↓reduceIte]
            · have hti : (tour i).val = i.val + d - 2 * m + 1 := by rw [htour_val]; split_ifs <;> omega
              have htn : (tour nxt).val = i.val + d - 2 * m + 2 := by rw [htour_val, hnxt]; split_ifs <;> omega
              by_cases hpar : i.val % 2 = 1
              · right; ext; rw [htn, hM_val, hti]
                have ha : i.val + d - 2 * m + 1 ≠ 0 := by omega
                have hb : i.val + d - 2 * m + 1 ≠ d := by omega
                have hc : i.val + d - 2 * m + 1 < d := by omega
                have hd' : (i.val + d - 2 * m + 1) % 2 = 1 := by omega
                simp only [ha, hb, hc, hd', ↓reduceIte]
              · left; ext; rw [htn, longForcer_val, hti]; split_ifs <;> omega

lemma longForcer_unique (m : Nat) (hm : 5 ≤ m) (d : Nat) (hd1 : 5 ≤ d)
    (hd2 : d ≤ 2 * m - 5) (hd_odd : d % 2 = 1) {u v : Fin (2 * m)}
    (hu : u.val % 2 = 0) (hv : v.val % 2 = 1)
    (hsc : SingleCycle (longForcer m hm d hd1 hd2 hd_odd) (chordMatch m (by omega) u v)) :
    u.val = 0 ∧ v.val = d := by
  have hm0 : 0 < m := by omega
  let W := longForcer m hm d hd1 hd2 hd_odd
  let M := chordMatch m hm0 u v
  have hW := longForcer_isMatching m hm d hd1 hd2 hd_odd
  have hpar : cycDist m u v % 2 = 1 := by rw [cycDist_mod2]; omega
  have hM := chordMatch_isMatching m hm0 u v hpar
  have hno_T0_pair : ∀ a : Fin (2 * m), a.val % 2 = 0 → W a = cycNext m hm0 a →
      cycDist m u a < cycDist m u v := by
    intro a ha_ev hWa
    by_contra hge
    have hgt : cycDist m u v < cycDist m u a := by
      have hne : cycDist m u a ≠ cycDist m u v := by
        have := cycDist_mod2 m u a; omega
      omega
    have hMa : M a = cycNext m hm0 a := by
      dsimp only [M, chordMatch]
      have h0 : cycDist m u a ≠ 0 := by omega
      have hne : cycDist m u a ≠ cycDist m u v := by omega
      have hlt : ¬(cycDist m u a < cycDist m u v) := by omega
      have hmod : cycDist m u a % 2 = 0 := by rw [cycDist_mod2]; omega
      simp only [h0, hne, hlt, hmod, ↓reduceIte]
    exact not_singleCycle_of_pair (by omega) hW hM hWa hMa hsc
  have hno_T1_pair : ∀ a : Fin (2 * m), a.val % 2 = 1 → W a = cycNext m hm0 a →
      cycDist m u v ≤ cycDist m u a ∨ cycDist m u a = 0 := by
    intro a ha_odd hWa
    by_contra hlt
    push Not at hlt
    have hMa : M a = cycNext m hm0 a := by
      dsimp only [M, chordMatch]
      have h0 : cycDist m u a ≠ 0 := hlt.2
      have hne : cycDist m u a ≠ cycDist m u v := by omega
      have hmod : cycDist m u a % 2 = 1 := by rw [cycDist_mod2]; omega
      simp only [h0, hne, hlt.1, hmod, ↓reduceIte]
    exact not_singleCycle_of_pair (by omega) hW hM hWa hMa hsc
  have h0_lt := hno_T0_pair ⟨0, by omega⟩ (by simp) (by
    ext; rw [longForcer_val]; dsimp only [cycNext]
    have ha : (0 : Nat) ≠ 2 := by omega
    have hb : (0 : Nat) ≠ 2 * m - 1 := by omega
    have hc : (0 : Nat) ≠ 3 := by omega
    have hd' : (0 : Nat) ≠ d + 1 := by omega
    have he : 0 ≤ d := by omega
    have hf : (0 : Nat) % 2 = 0 := by omega
    have hg : 0 + 1 < 2 * m := by omega
    simp only [ha, hb, hc, hd', he, hf, hg, ↓reduceIte])
  have hd_lt := hno_T0_pair ⟨d - 1, by omega⟩ (by dsimp only; omega) (by ext; rw [longForcer_val]; dsimp only [cycNext]; split_ifs <;> omega)
  have hT1_all : ∀ (k : Nat), d + 2 ≤ k → (hk2 : k ≤ 2 * m - 3) → k % 2 = 1 →
      cycDist m u v ≤ cycDist m u ⟨k, by omega⟩ := by
    intro k hk1 hk2 hk_odd
    have hWa : W ⟨k, by omega⟩ = cycNext m hm0 ⟨k, by omega⟩ := by
      ext; rw [longForcer_val]; dsimp only [cycNext]; split_ifs <;> omega
    rcases hno_T1_pair ⟨k, by omega⟩ hk_odd hWa with h | h
    · exact h
    · exfalso; have := cycDist_mod2 m u ⟨k, by omega⟩; dsimp only at this; omega
  have hT1_first := hT1_all (d + 2) (le_refl _) (by omega) (by omega)
  have hx_cases : (u.val = 0 ∨ u.val = 2 * m - 2) ∧ (v.val = d ∨ v.val = d + 2) := by
    have h1 : u.val = 0 ∨ d + 1 ≤ u.val := by
      simp only [cycDist, Fin.val_mk] at h0_lt hd_lt hT1_first
      split_ifs at h0_lt hd_lt hT1_first <;> omega
    have h2 : d ≤ v.val := by
      simp only [cycDist, Fin.val_mk] at h0_lt hd_lt hT1_first
      split_ifs at h0_lt hd_lt hT1_first <;> omega
    have hu_case : u.val = 0 ∨ u.val = 2 * m - 2 := by
      by_contra hne
      push Not at hne
      have hu_ge : d + 1 ≤ u.val := by omega
      have hu_le : u.val ≤ 2 * m - 4 := by omega
      have hbad := hT1_all (u.val + 1) (by omega) (by omega) (by omega)
      simp only [cycDist, Fin.val_mk] at hbad h0_lt
      split_ifs at hbad h0_lt <;> omega
    have hv_case : v.val = d ∨ v.val = d + 2 := by
      by_contra hne
      push Not at hne
      have hv_ge : d + 4 ≤ v.val := by omega
      have hbad := hT1_all (v.val - 2) (by omega) (by omega) (by omega)
      simp only [cycDist, Fin.val_mk] at hbad h0_lt hd_lt
      split_ifs at hbad h0_lt hd_lt <;> omega
    exact ⟨hu_case, hv_case⟩
  rcases hx_cases with ⟨hu0 | hu2, hv0 | hv2⟩
  · exact ⟨hu0, hv0⟩
  · exfalso
    let D : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => 3 ≤ x.val ∧ x.val ≤ d + 1)
    refine hsc D ⟨⟨3, by omega⟩, by simp [D]; omega⟩ ?_ ?_ ?_
    · intro heq
      have : (⟨0, by omega⟩ : Fin (2 * m)) ∈ D := by rw [heq]; exact Finset.mem_univ _
      simp [D] at this
    · intro x hx
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [longForcer_val]; split_ifs <;> omega
    · intro x hx
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [chordMatch_val]; dsimp only; simp only [cycDist, hu0, hv2]
      split_ifs <;> omega
  · exfalso
    have hWa : W ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      ext; rw [longForcer_val]; dsimp only
      have ha : (0 : Nat) ≠ 2 := by omega
      have hb : (0 : Nat) ≠ 2 * m - 1 := by omega
      have hc : (0 : Nat) ≠ 3 := by omega
      have hd' : (0 : Nat) ≠ d + 1 := by omega
      have he : 0 ≤ d := by omega
      have hf : (0 : Nat) % 2 = 0 := by omega
      simp only [ha, hb, hc, hd', he, hf, ↓reduceIte]
    have hduv : cycDist m u v = d + 2 := by simp only [cycDist, hu2, hv0]; split_ifs <;> omega
    have hMb : M ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      have hd1' : cycDist m u ⟨1, by omega⟩ = 3 := by simp only [cycDist, hu2]; split_ifs <;> omega
      ext; rw [chordMatch_val, hd1', hduv]; dsimp only
      have ha : (3 : Nat) ≠ 0 := by omega
      have hb : (3 : Nat) ≠ d + 2 := by omega
      have hc : 3 < d + 2 := by omega
      have hd' : (3 : Nat) % 2 = 1 := by omega
      have he : 1 + 1 < 2 * m := by omega
      simp only [ha, hb, hc, hd', he, ↓reduceIte]
    have hWc : W ⟨2, by omega⟩ = ⟨2 * m - 1, by omega⟩ := by ext; rw [longForcer_val]; dsimp only; simp only [↓reduceIte]
    have hMd : M ⟨2 * m - 1, by omega⟩ = ⟨0, by omega⟩ := by
      have hd2' : cycDist m u ⟨2 * m - 1, by omega⟩ = 1 := by simp only [cycDist, hu2]; split_ifs <;> omega
      ext; rw [chordMatch_val, hd2', hduv]; dsimp only
      have ha : (1 : Nat) ≠ 0 := by omega
      have hb : (1 : Nat) ≠ d + 2 := by omega
      have hc : 1 < d + 2 := by omega
      have hd' : (1 : Nat) % 2 = 1 := by omega
      have he : ¬(2 * m - 1 + 1 < 2 * m) := by omega
      simp only [ha, hb, hc, hd', he, ↓reduceIte]
    exact not_singleCycle_of_quad (by omega) hW hM hWa hMb hWc hMd hsc
  · exfalso
    have hWa : W ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      ext; rw [longForcer_val]; dsimp only
      have ha : (0 : Nat) ≠ 2 := by omega
      have hb : (0 : Nat) ≠ 2 * m - 1 := by omega
      have hc : (0 : Nat) ≠ 3 := by omega
      have hd' : (0 : Nat) ≠ d + 1 := by omega
      have he : 0 ≤ d := by omega
      have hf : (0 : Nat) % 2 = 0 := by omega
      simp only [ha, hb, hc, hd', he, hf, ↓reduceIte]
    have hduv : cycDist m u v = d + 4 := by simp only [cycDist, hu2, hv2]; split_ifs <;> omega
    have hMb : M ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      have hd1' : cycDist m u ⟨1, by omega⟩ = 3 := by simp only [cycDist, hu2]; split_ifs <;> omega
      ext; rw [chordMatch_val, hd1', hduv]; dsimp only
      have ha : (3 : Nat) ≠ 0 := by omega
      have hb : (3 : Nat) ≠ d + 4 := by omega
      have hc : 3 < d + 4 := by omega
      have hd' : (3 : Nat) % 2 = 1 := by omega
      have he : 1 + 1 < 2 * m := by omega
      simp only [ha, hb, hc, hd', he, ↓reduceIte]
    have hWc : W ⟨2, by omega⟩ = ⟨2 * m - 1, by omega⟩ := by ext; rw [longForcer_val]; dsimp only; simp only [↓reduceIte]
    have hMd : M ⟨2 * m - 1, by omega⟩ = ⟨0, by omega⟩ := by
      have hd2' : cycDist m u ⟨2 * m - 1, by omega⟩ = 1 := by simp only [cycDist, hu2]; split_ifs <;> omega
      ext; rw [chordMatch_val, hd2', hduv]; dsimp only
      have ha : (1 : Nat) ≠ 0 := by omega
      have hb : (1 : Nat) ≠ d + 4 := by omega
      have hc : 1 < d + 4 := by omega
      have hd' : (1 : Nat) % 2 = 1 := by omega
      have he : ¬(2 * m - 1 + 1 < 2 * m) := by omega
      simp only [ha, hb, hc, hd', he, ↓reduceIte]
    exact not_singleCycle_of_quad (by omega) hW hM hWa hMb hWc hMd hsc

def twoSwitchForcer (m : Nat) (hm : 3 ≤ m) (b : Nat) (hb1 : 1 ≤ b) (hb2 : b < m) :
    Fin (2 * m) → Fin (2 * m) :=
  let b2 := if b + 1 = m then 0 else 2 * b + 2
  fun x =>
    if x.val = 1 then ⟨b2, by dsimp only [b2]; split_ifs <;> omega⟩
    else if x.val = b2 then ⟨1, by omega⟩
    else if x.val = 2 then ⟨2 * b + 1, by omega⟩
    else if x.val = 2 * b + 1 then ⟨2, by omega⟩
    else T1 m (by omega) x

lemma twoSwitchForcer_val (m : Nat) (hm : 3 ≤ m) (b : Nat) (hb1 : 1 ≤ b) (hb2 : b < m)
    (x : Fin (2 * m)) :
    (twoSwitchForcer m hm b hb1 hb2 x).val =
      let b2 := if b + 1 = m then 0 else 2 * b + 2
      if x.val = 1 then b2
      else if x.val = b2 then 1
      else if x.val = 2 then 2 * b + 1
      else if x.val = 2 * b + 1 then 2
      else if x.val % 2 = 1 then (if x.val + 1 < 2 * m then x.val + 1 else 0)
      else (if x.val = 0 then 2 * m - 1 else x.val - 1) := by
  dsimp only [twoSwitchForcer, T1, cycNext, cycPrev]
  split_ifs <;> rfl

lemma twoSwitchForcer_isMatching (m : Nat) (hm : 3 ≤ m) (b : Nat) (hb1 : 1 ≤ b) (hb2 : b < m) :
    IsMatching (twoSwitchForcer m hm b hb1 hb2) := by
  let b2 := if b + 1 = m then 0 else 2 * b + 2
  have hb2_ne1 : b2 ≠ 1 := by dsimp only [b2]; split_ifs <;> omega
  have hb2_ne2 : b2 ≠ 2 := by dsimp only [b2]; split_ifs <;> omega
  have hb2_ne2b1 : b2 ≠ 2 * b + 1 := by dsimp only [b2]; split_ifs <;> omega
  have hb2_ev : b2 % 2 = 0 := by dsimp only [b2]; split_ifs <;> omega
  have hb2_val : b2 = if b + 1 = m then 0 else 2 * b + 2 := rfl
  constructor
  · intro x
    ext
    by_cases h1 : x.val = 1
    · have hy : (twoSwitchForcer m hm b hb1 hb2 x).val = b2 := by
        rw [twoSwitchForcer_val]; dsimp only; rw [if_pos h1]
      rw [twoSwitchForcer_val, hy]; dsimp only; rw [← hb2_val, if_neg hb2_ne1, if_pos rfl, h1]
    · by_cases h2 : x.val = b2
      · have hy : (twoSwitchForcer m hm b hb1 hb2 x).val = 1 := by
          rw [twoSwitchForcer_val]; dsimp only; rw [if_neg h1, ← hb2_val, if_pos h2]
        rw [twoSwitchForcer_val, hy]; dsimp only; rw [if_pos rfl, ← hb2_val, h2]
      · by_cases h3 : x.val = 2
        · have hy : (twoSwitchForcer m hm b hb1 hb2 x).val = 2 * b + 1 := by
            rw [twoSwitchForcer_val]; dsimp only; rw [if_neg h1, ← hb2_val, if_neg h2, if_pos h3]
          rw [twoSwitchForcer_val, hy]; dsimp only
          rw [if_neg (by omega), ← hb2_val, if_neg hb2_ne2b1.symm, if_neg (by omega), if_pos rfl, h3]
        · by_cases h4 : x.val = 2 * b + 1
          · have hy : (twoSwitchForcer m hm b hb1 hb2 x).val = 2 := by
              rw [twoSwitchForcer_val]; dsimp only; rw [if_neg h1, ← hb2_val, if_neg h2, if_neg h3, if_pos h4]
            rw [twoSwitchForcer_val, hy]; dsimp only
            rw [if_neg (by omega), ← hb2_val, if_neg hb2_ne2.symm, if_pos rfl, h4]
          · by_cases h5 : x.val % 2 = 1
            · have hy : (twoSwitchForcer m hm b hb1 hb2 x).val = if x.val + 1 < 2 * m then x.val + 1 else 0 := by
                rw [twoSwitchForcer_val]; dsimp only; rw [if_neg h1, ← hb2_val, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
              have hy_val : (twoSwitchForcer m hm b hb1 hb2 x).val = if x.val + 1 < 2 * m then x.val + 1 else 0 := hy
              set yv := (twoSwitchForcer m hm b hb1 hb2 x).val
              have hyv_ev : yv % 2 = 0 := by rw [hy_val]; split_ifs <;> omega
              have hyv_ne1 : yv ≠ 1 := by omega
              have hyv_neb2 : yv ≠ b2 := by
                rw [hy_val]; dsimp only [b2]; split_ifs <;> omega
              have hyv_ne2 : yv ≠ 2 := by rw [hy_val]; split_ifs <;> omega
              have hyv_ne2b1 : yv ≠ 2 * b + 1 := by omega
              rw [twoSwitchForcer_val]; dsimp only
              change (if yv = 1 then _ else if yv = (if b + 1 = m then 0 else 2 * b + 2) then 1 else if yv = 2 then 2 * b + 1 else if yv = 2 * b + 1 then 2 else if yv % 2 = 1 then _ else _) = x.val
              rw [if_neg hyv_ne1, ← hb2_val, if_neg hyv_neb2, if_neg hyv_ne2, if_neg hyv_ne2b1, if_neg (by omega)]
              change (if yv = 0 then 2 * m - 1 else yv - 1) = x.val
              rw [hy_val]
              by_cases hlt : x.val + 1 < 2 * m
              · rw [if_pos hlt, if_neg (by omega)]; omega
              · rw [if_neg hlt, if_pos rfl]; omega
            · have hy_val : (twoSwitchForcer m hm b hb1 hb2 x).val = if x.val = 0 then 2 * m - 1 else x.val - 1 := by
                rw [twoSwitchForcer_val]; dsimp only; rw [if_neg h1, ← hb2_val, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
              set yv := (twoSwitchForcer m hm b hb1 hb2 x).val
              have hyv_odd : yv % 2 = 1 := by rw [hy_val]; split_ifs <;> omega
              have hyv_ne1 : yv ≠ 1 := by rw [hy_val]; split_ifs <;> omega
              have hyv_neb2 : yv ≠ b2 := by omega
              have hyv_ne2 : yv ≠ 2 := by omega
              have hyv_ne2b1 : yv ≠ 2 * b + 1 := by
                rw [hy_val]; dsimp only [b2] at h2; split_ifs at h2 ⊢ <;> omega
              rw [twoSwitchForcer_val]; dsimp only
              change (if yv = 1 then _ else if yv = (if b + 1 = m then 0 else 2 * b + 2) then 1 else if yv = 2 then 2 * b + 1 else if yv = 2 * b + 1 then 2 else if yv % 2 = 1 then _ else _) = x.val
              rw [if_neg hyv_ne1, ← hb2_val, if_neg hyv_neb2, if_neg hyv_ne2, if_neg hyv_ne2b1, if_pos hyv_odd]
              change (if yv + 1 < 2 * m then yv + 1 else 0) = x.val
              rw [hy_val]; split_ifs <;> omega
  · intro x h
    have hv := congrArg Fin.val h
    rw [twoSwitchForcer_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega

lemma twoSwitchForcer_works_zero (m : Nat) (hm : 3 ≤ m) (b : Nat) (hb1 : 1 ≤ b) (hb2 : b < m) :
    SingleCycle (twoSwitchForcer m hm b hb1 hb2) (S0 m (by omega) ⟨0, by omega⟩) := by
  have hm0 : 0 < m := by omega
  let W := twoSwitchForcer m hm b hb1 hb2
  let M := S0 m hm0 ⟨0, hm0⟩
  let tour : Fin (2 * m) → Fin (2 * m) := fun i =>
    if h0 : i.val = 0 then ⟨0, by omega⟩
    else if h1 : i.val = 1 then ⟨3, by omega⟩
    else if h2 : i.val ≤ 2 * b - 1 then ⟨i.val + 2, by omega⟩
    else if h3 : i.val = 2 * b then ⟨2, by omega⟩
    else if h4 : i.val = 2 * b + 1 then ⟨1, by omega⟩
    else ⟨i.val, by omega⟩
  have htour_val : ∀ i : Fin (2 * m), (tour i).val =
      if i.val = 0 then 0
      else if i.val = 1 then 3
      else if i.val ≤ 2 * b - 1 then i.val + 2
      else if i.val = 2 * b then 2
      else if i.val = 2 * b + 1 then 1
      else i.val := by
    intro i; dsimp only [tour]; split_ifs <;> rfl
  have hsurj : Function.Surjective tour := by
    intro y
    by_cases h0 : y.val = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩; ext; rw [htour_val]; simp [h0]
    · by_cases h1 : y.val = 1
      · refine ⟨⟨2 * b + 1, by omega⟩, ?_⟩; ext; rw [htour_val]; dsimp only
        have ha : 2 * b + 1 ≠ 0 := by omega
        have hb' : 2 * b + 1 ≠ 1 := by omega
        have hc : ¬(2 * b + 1 ≤ 2 * b - 1) := by omega
        have hd' : 2 * b + 1 ≠ 2 * b := by omega
        simp only [ha, hb', hc, hd', ↓reduceIte]; omega
      · by_cases h2 : y.val = 2
        · refine ⟨⟨2 * b, by omega⟩, ?_⟩; ext; rw [htour_val]; dsimp only; split_ifs <;> omega
        · by_cases h3 : y.val ≤ 2 * b + 1
          · refine ⟨⟨y.val - 2, by omega⟩, ?_⟩; ext; rw [htour_val]; dsimp only; split_ifs <;> omega
          · refine ⟨⟨y.val, by omega⟩, ?_⟩; ext; rw [htour_val]; dsimp only; split_ifs <;> omega
  refine singleCycle_of_tour (by omega) tour hsurj (fun i => ?_)
  have hM_val : ∀ x : Fin (2 * m), (M x).val =
      if x.val = 0 then 3
      else if x.val = 3 then 0
      else if x.val = 1 then 2
      else if x.val = 2 then 1
      else if x.val % 2 = 0 then (if x.val + 1 < 2 * m then x.val + 1 else 0)
      else (if x.val = 0 then 2 * m - 1 else x.val - 1) := by
    intro x
    have hc3 : cycAdd m hm0 ⟨0, by omega⟩ 3 = ⟨3, by omega⟩ := by
      ext; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; dsimp only; split_ifs <;> omega
    dsimp only [M, S0]
    have h0' : (⟨2 * (⟨0, hm0⟩ : Fin m).val, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := by ext; simp
    rw [h0', hc3, chordMatch_val]
    have hd1 : cycDist m ⟨0, by omega⟩ x = x.val := by simp [cycDist]
    have hd2 : cycDist m ⟨0, by omega⟩ ⟨3, by omega⟩ = 3 := by simp [cycDist]
    dsimp only; rw [hd1, hd2]
    by_cases h0 : x.val = 0
    · simp [h0]
    · by_cases h3 : x.val = 3
      · simp [h0, h3]
      · by_cases h1 : x.val = 1
        · simp [h0, h3, h1]; omega
        · by_cases h2 : x.val = 2
          · simp [h0, h3, h1, h2]
          · have hlt3 : ¬(x.val < 3) := by omega
            simp only [h0, h3, h1, h2, hlt3, ↓reduceIte]
  set nxt : Fin (2 * m) := ⟨if i.val + 1 < 2 * m then i.val + 1 else 0, by split_ifs <;> omega⟩
  have hnxt : nxt.val = if i.val + 1 < 2 * m then i.val + 1 else 0 := rfl
  by_cases hi0 : i.val = 0
  · right; ext
    have hti : (tour i).val = 0 := by rw [htour_val]; split_ifs <;> omega
    have htn : (tour nxt).val = 3 := by rw [htour_val, hnxt]; split_ifs <;> omega
    rw [htn, hM_val, hti]; simp only [↓reduceIte]
  · by_cases hi1 : i.val < 2 * b - 1
    · have hti : (tour i).val = i.val + 2 := by rw [htour_val]; split_ifs <;> omega
      have htn : (tour nxt).val = i.val + 3 := by rw [htour_val, hnxt]; split_ifs <;> omega
      by_cases hpar : i.val % 2 = 1
      · left; ext; rw [htn, twoSwitchForcer_val, hti]; dsimp only
        have ha : i.val + 2 ≠ 1 := by omega
        have hb' : i.val + 2 ≠ (if b + 1 = m then 0 else 2 * b + 2) := by split_ifs <;> omega
        have hc : i.val + 2 ≠ 2 := by omega
        have hd' : i.val + 2 ≠ 2 * b + 1 := by omega
        have he : (i.val + 2) % 2 = 1 := by omega
        have hf : i.val + 2 + 1 < 2 * m := by omega
        rw [if_neg ha, if_neg hb', if_neg hc, if_neg hd', if_pos he, if_pos hf]
      · right; ext; rw [htn, hM_val, hti]
        have ha : i.val + 2 ≠ 0 := by omega
        have hb' : i.val + 2 ≠ 3 := by omega
        have hc : i.val + 2 ≠ 1 := by omega
        have hd' : i.val + 2 ≠ 2 := by omega
        have he : (i.val + 2) % 2 = 0 := by omega
        have hf : i.val + 2 + 1 < 2 * m := by omega
        rw [if_neg ha, if_neg hb', if_neg hc, if_neg hd', if_pos he, if_pos hf]
    · by_cases hi2 : i.val = 2 * b - 1
      · left; ext
        have hti : (tour i).val = 2 * b + 1 := by rw [htour_val]; split_ifs <;> omega
        have htn : (tour nxt).val = 2 := by rw [htour_val, hnxt]; split_ifs <;> omega
        rw [htn, twoSwitchForcer_val, hti]; dsimp only
        have ha : 2 * b + 1 ≠ 1 := by omega
        have hb' : 2 * b + 1 ≠ (if b + 1 = m then 0 else 2 * b + 2) := by split_ifs <;> omega
        have hc : 2 * b + 1 ≠ 2 := by omega
        rw [if_neg ha, if_neg hb', if_neg hc, if_pos rfl]
      · by_cases hi3 : i.val = 2 * b
        · right; ext
          have hti : (tour i).val = 2 := by rw [htour_val]; split_ifs <;> omega
          have htn : (tour nxt).val = 1 := by rw [htour_val, hnxt]; split_ifs <;> omega
          rw [htn, hM_val, hti]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        · by_cases hi4 : i.val = 2 * b + 1
          · left; ext
            have hti : (tour i).val = 1 := by rw [htour_val]; split_ifs <;> omega
            have htn : (tour nxt).val = if b + 1 = m then 0 else 2 * b + 2 := by rw [htour_val, hnxt]; split_ifs <;> omega
            rw [htn, twoSwitchForcer_val, hti]; dsimp only; rw [if_pos rfl]
          · have hti : (tour i).val = i.val := by rw [htour_val]; split_ifs <;> omega
            have htn : (tour nxt).val = if i.val + 1 < 2 * m then i.val + 1 else 0 := by rw [htour_val, hnxt]; split_ifs <;> omega
            by_cases hpar : i.val % 2 = 0
            · right; ext; rw [htn, hM_val, hti]
              have hlt' : i.val + 1 < 2 * m := by omega
              have ha : i.val ≠ 0 := by omega
              have hb' : i.val ≠ 3 := by omega
              have hc : i.val ≠ 1 := by omega
              have hd' : i.val ≠ 2 := by omega
              rw [if_pos hlt', if_neg ha, if_neg hb', if_neg hc, if_neg hd', if_pos hpar]
            · left; ext; rw [htn, twoSwitchForcer_val, hti]; dsimp only
              have ha : i.val ≠ 1 := by omega
              have hb' : i.val ≠ (if b + 1 = m then 0 else 2 * b + 2) := by split_ifs <;> omega
              have hc : i.val ≠ 2 := by omega
              have hd' : i.val ≠ 2 * b + 1 := by omega
              have he : i.val % 2 = 1 := by omega
              rw [if_neg ha, if_neg hb', if_neg hc, if_neg hd', if_pos he]

lemma twoSwitchForcer_only_two (m : Nat) (hm : 3 ≤ m) (b : Nat) (hb1 : 1 ≤ b) (hb2 : b < m)
    {u v : Fin (2 * m)} (hu : u.val % 2 = 0) (hv : v.val % 2 = 1)
    (hsc : SingleCycle (twoSwitchForcer m hm b hb1 hb2) (chordMatch m (by omega) u v)) :
    chordMatch m (by omega) u v = S0 m (by omega) ⟨0, by omega⟩ ∨
    chordMatch m (by omega) u v = S0 m (by omega) ⟨b, hb2⟩ := by
  have hm0 : 0 < m := by omega
  let W := twoSwitchForcer m hm b hb1 hb2
  let M := chordMatch m hm0 u v
  have hW := twoSwitchForcer_isMatching m hm b hb1 hb2
  have hpar : cycDist m u v % 2 = 1 := by rw [cycDist_mod2]; omega
  have hM := chordMatch_isMatching m hm0 u v hpar
  have hnot_T0 : M ≠ T0 m hm0 := by
    intro hMT0
    let D : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => 2 ≤ x.val ∧ x.val ≤ 2 * b + 1)
    refine hsc D ⟨⟨2, by omega⟩, by simp [D]; omega⟩ ?_ ?_ ?_
    · intro heq
      have : (⟨0, by omega⟩ : Fin (2 * m)) ∈ D := by rw [heq]; exact Finset.mem_univ _
      simp [D] at this
    · intro x hx
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [twoSwitchForcer_val]; dsimp only; split_ifs <;> omega
    · intro x hx
      change M x ∈ D
      rw [hMT0]
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      dsimp only [T0]; split_ifs with h <;> simp only [cycNext, cycPrev, Fin.val_mk] <;> split_ifs <;> omega
  have hd_gt1 : 1 < cycDist m u v := by
    by_contra hle
    have hd1 : cycDist m u v = 1 := by omega
    exact hnot_T0 (chordMatch_eq_T0 m hm0 u v hu hd1)
  have havoid_T1 : ∀ a : Fin (2 * m), a.val % 2 = 1 → a.val ≠ 1 → a.val ≠ 2 * b + 1 →
      cycDist m u v ≤ cycDist m u a := by
    intro a ha_odd hne1 hneb
    by_contra hlt
    have hWa : W a = cycNext m hm0 a := by
      ext; rw [twoSwitchForcer_val]; dsimp only [cycNext]; split_ifs <;> omega
    have hMa : M a = cycNext m hm0 a := by
      dsimp only [M, chordMatch]
      have h0 : cycDist m u a ≠ 0 := by have := cycDist_mod2 m u a; omega
      have hne : cycDist m u a ≠ cycDist m u v := by omega
      have hlt' : cycDist m u a < cycDist m u v := by omega
      have hmod : cycDist m u a % 2 = 1 := by rw [cycDist_mod2]; omega
      simp only [h0, hne, hlt', hmod, ↓reduceIte]
    exact not_singleCycle_of_pair (by omega) hW hM hWa hMa hsc
  have h1_in : cycDist m u (cycAdd m hm0 u 1) < cycDist m u v := by
    rw [cycDist_cycAdd m hm0 u 1 (by omega)]; omega
  have ha1_odd : (cycAdd m hm0 u 1).val % 2 = 1 := by rw [cycAdd_mod2]; omega
  have hu_cases : u.val = 0 ∨ u.val = 2 * b := by
    by_contra hne
    push Not at hne
    have hne1 : (cycAdd m hm0 u 1).val ≠ 1 := by
      rw [cycAdd_val_of_lt m hm0 u (by omega)]; split_ifs <;> omega
    have hneb : (cycAdd m hm0 u 1).val ≠ 2 * b + 1 := by
      rw [cycAdd_val_of_lt m hm0 u (by omega)]; split_ifs <;> omega
    have := havoid_T1 (cycAdd m hm0 u 1) ha1_odd hne1 hneb
    omega
  have hd_lt : cycDist m u v < 2 * m := cycDist_lt m hm0 u v
  have hlast_in : cycDist m u (cycAdd m hm0 u (cycDist m u v - 2)) < cycDist m u v := by
    rw [cycDist_cycAdd m hm0 u (cycDist m u v - 2) (by omega)]; omega
  have hlast_odd : (cycAdd m hm0 u (cycDist m u v - 2)).val % 2 = 1 := by
    rw [cycAdd_mod2]; omega
  have hv_cases : (cycAdd m hm0 u (cycDist m u v - 2)).val = 1 ∨
      (cycAdd m hm0 u (cycDist m u v - 2)).val = 2 * b + 1 := by
    by_contra hne
    push Not at hne
    have := havoid_T1 _ hlast_odd hne.1 hne.2
    omega
  have hlast_val : (cycAdd m hm0 u (cycDist m u v - 2)).val =
      if 2 ≤ v.val then v.val - 2 else v.val + 2 * m - 2 := by
    rw [cycAdd_val_of_lt m hm0 u (by omega)]
    have hd_gt1' := hd_gt1
    simp only [cycDist] at hd_gt1' ⊢; split_ifs at hd_gt1' ⊢ <;> omega
  rw [hlast_val] at hv_cases
  have hpair_cases : (u.val = 0 ∧ v.val = 3) ∨
      (u.val = 2 * b ∧ v.val = if 2 * b + 3 < 2 * m then 2 * b + 3 else 2 * b + 3 - 2 * m) ∨
      (u.val = 0 ∧ v.val = if 2 * b + 3 < 2 * m then 2 * b + 3 else 2 * b + 3 - 2 * m) ∨
      (u.val = 2 * b ∧ v.val = 3) := by
    rcases hu_cases with h1 | h1 <;> rcases hv_cases with h2 | h2
    · left; exact ⟨h1, by split_ifs at h2 <;> omega⟩
    · right; right; left; exact ⟨h1, by split_ifs at h2 ⊢ <;> omega⟩
    · right; right; right; exact ⟨h1, by split_ifs at h2 <;> omega⟩
    · right; left; exact ⟨h1, by split_ifs at h2 ⊢ <;> omega⟩
  rcases hpair_cases with ⟨hu0, hv3⟩ | ⟨hub, hvb⟩ | ⟨hu0, hvb⟩ | ⟨hub, hv3⟩
  · left
    have hu' : u = ⟨0, by omega⟩ := Fin.ext hu0
    have hv' : v = cycAdd m hm0 ⟨0, by omega⟩ 3 := by
      ext; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; simp only [Fin.val_mk]; split_ifs <;> omega
    rw [hu', hv']; rfl
  · right
    have hu' : u = ⟨2 * b, by omega⟩ := Fin.ext hub
    have hv' : v = cycAdd m hm0 ⟨2 * b, by omega⟩ 3 := by
      ext; rw [cycAdd_val_of_lt m hm0 _ (by omega)]; simp only [Fin.val_mk]; split_ifs at hvb ⊢ <;> omega
    rw [hu', hv']; rfl
  · exfalso
    by_cases hb1_eq : b = 1
    · by_cases hm3 : m = 3
      · have hWa : W ⟨5, by omega⟩ = ⟨0, by omega⟩ := by
          ext; rw [twoSwitchForcer_val]; dsimp only
          rw [if_neg (by omega), if_neg (by split_ifs <;> omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        have hduv : cycDist m u v = 5 := by simp only [cycDist, hu0, hvb]; split_ifs <;> omega
        have hd5 : cycDist m u ⟨5, by omega⟩ = 5 := by simp only [cycDist, hu0]; split_ifs <;> omega
        have hMa : M ⟨5, by omega⟩ = ⟨0, by omega⟩ := by
          ext; rw [chordMatch_val, hd5, hduv]; dsimp only
          rw [if_neg (by omega), if_pos rfl, hu0]
        exact not_singleCycle_of_pair (by omega) hW hM hWa hMa hsc
      · have hW1 : W ⟨1, by omega⟩ = ⟨4, by omega⟩ := by
          ext; rw [twoSwitchForcer_val]; dsimp only; rw [if_pos rfl, if_neg (by omega)]; omega
        have hduv : cycDist m u v = 5 := by simp only [cycDist, hu0, hvb]; split_ifs <;> omega
        have hd4 : cycDist m u ⟨4, by omega⟩ = 4 := by simp only [cycDist, hu0]; split_ifs <;> omega
        have hM4 : M ⟨4, by omega⟩ = ⟨3, by omega⟩ := by
          ext; rw [chordMatch_val, hd4, hduv]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        have hW3 : W ⟨3, by omega⟩ = ⟨2, by omega⟩ := by
          ext; rw [twoSwitchForcer_val]; dsimp only
          rw [if_neg (by omega), if_neg (by split_ifs <;> omega), if_neg (by omega), if_pos (by omega)]
        have hd2 : cycDist m u ⟨2, by omega⟩ = 2 := by simp only [cycDist, hu0]; split_ifs <;> omega
        have hM2 : M ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
          ext; rw [chordMatch_val, hd2, hduv]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        exact not_singleCycle_of_quad (by omega) hW hM hW1 hM4 hW3 hM2 hsc
    · have hbad := havoid_T1 ⟨3, by omega⟩ (by simp) (by simp) (by dsimp only; omega)
      have hbad1 : cycDist m u ⟨3, by omega⟩ = 3 := by simp only [cycDist, hu0]; split_ifs <;> omega
      have hbad2 : cycDist m u v = if 2 * b + 3 < 2 * m then 2 * b + 3 else 2 * b + 3 - 2 * m := by
        simp only [cycDist, hu0, hvb]; split_ifs <;> omega
      have hd_gt1' := hd_gt1
      rw [hbad2] at hd_gt1'
      rw [hbad1, hbad2] at hbad; split_ifs at hbad hd_gt1' <;> omega
  · exfalso
    by_cases hbm : b = m - 1
    · by_cases hm3 : m = 3
      · have hWa : W ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
          ext; rw [twoSwitchForcer_val]; dsimp only
          have hb2_ne3 : (3 : Nat) ≠ (if b + 1 = m then 0 else 2 * b + 2) := by split_ifs <;> omega
          rw [if_neg (by omega), if_neg hb2_ne3, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        have hduv : cycDist m u v = 5 := by simp only [cycDist, hub, hv3]; split_ifs <;> omega
        have hd3 : cycDist m u ⟨3, by omega⟩ = 5 := by simp only [cycDist, hub]; split_ifs <;> omega
        have hMa : M ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
          ext; rw [chordMatch_val, hd3, hduv]; dsimp only
          rw [if_neg (by omega), if_pos rfl, hub]; omega
        exact not_singleCycle_of_pair (by omega) hW hM hWa hMa hsc
      · have hW0 : W ⟨2 * m - 1, by omega⟩ = ⟨2, by omega⟩ := by
          ext; rw [twoSwitchForcer_val]; dsimp only
          have hb2_ne : 2 * m - 1 ≠ (if b + 1 = m then 0 else 2 * b + 2) := by split_ifs <;> omega
          rw [if_neg (by omega), if_neg hb2_ne, if_neg (by omega), if_pos (by omega)]
        have hduv : cycDist m u v = 5 := by simp only [cycDist, hub, hv3]; split_ifs <;> omega
        have hd2 : cycDist m u ⟨2, by omega⟩ = 4 := by simp only [cycDist, hub]; split_ifs <;> omega
        have hM2 : M ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
          ext; rw [chordMatch_val, hd2, hduv]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        have hW1 : W ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
          ext; rw [twoSwitchForcer_val]; dsimp only; rw [if_pos rfl, if_pos (by omega)]
        have hd0 : cycDist m u ⟨0, by omega⟩ = 2 := by simp only [cycDist, hub]; split_ifs <;> omega
        have hM0 : M ⟨0, by omega⟩ = ⟨2 * m - 1, by omega⟩ := by
          ext; rw [chordMatch_val, hd0, hduv]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl]
        exact not_singleCycle_of_quad (by omega) hW hM hW0 hM2 hW1 hM0 hsc
    · have hbad := havoid_T1 ⟨2 * m - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      have hd_gt1' := hd_gt1
      simp only [cycDist, hub, hv3] at hbad hd_gt1'
      split_ifs at hbad hd_gt1' <;> omega

lemma chordMatch_nonCycle_unique (m : Nat) (hm : 3 ≤ m) {u v : Fin (2 * m)}
    (hu : u.val % 2 = 0) (hv : v.val % 2 = 1)
    (hd1 : 3 ≤ cycDist m u v) (hd2 : cycDist m u v ≤ 2 * m - 3) :
    ∀ x : Fin (2 * m),
      (chordMatch m (by omega) u v x ≠ cycNext m (by omega) x ∧
       chordMatch m (by omega) u v x ≠ cycPrev m (by omega) x) ↔ (x = u ∨ x = v) := by
  have hm0 : 0 < m := by omega
  intro x
  constructor
  · intro ⟨h1, h2⟩
    dsimp only [chordMatch] at h1 h2
    split_ifs at h1 h2 with ht0 htd
    · exact Or.inl (cycDist_eq_zero_iff.mp ht0).symm
    · exact Or.inr (by rw [← cycAdd_cycDist m hm0 u x, htd, cycAdd_cycDist])
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h1
    · exact absurd rfl h2
  · rintro (hxu | hxv)
    · rw [hxu]
      have hMu : chordMatch m hm0 u v u = v := by simp [chordMatch, cycDist_self]
      rw [hMu]
      constructor
      · intro h; have hv' := congrArg Fin.val h; simp only [cycNext] at hv'
        simp only [cycDist] at hd1 hd2; split_ifs at hv' hd1 hd2 <;> omega
      · intro h; have hv' := congrArg Fin.val h; simp only [cycPrev] at hv'
        simp only [cycDist] at hd1 hd2; split_ifs at hv' hd1 hd2 <;> omega
    · rw [hxv]
      have hMv : chordMatch m hm0 u v v = u := by
        have h0 : cycDist m u v ≠ 0 := by omega
        simp [chordMatch, h0]
      rw [hMv]
      constructor
      · intro h; have hv' := congrArg Fin.val h; simp only [cycNext] at hv'
        simp only [cycDist] at hd1 hd2; split_ifs at hv' hd1 hd2 <;> omega
      · intro h; have hv' := congrArg Fin.val h; simp only [cycPrev] at hv'
        simp only [cycDist] at hd1 hd2; split_ifs at hv' hd1 hd2 <;> omega

lemma chordMatch_ne_T0 (m : Nat) (hm : 3 ≤ m) {u v : Fin (2 * m)}
    (hu : u.val % 2 = 0) (hv : v.val % 2 = 1)
    (hd1 : 3 ≤ cycDist m u v) (hd2 : cycDist m u v ≤ 2 * m - 3) :
    chordMatch m (by omega) u v ≠ T0 m (by omega) := by
  intro heq
  have hnc := (chordMatch_nonCycle_unique m hm hu hv hd1 hd2 u).mpr (Or.inl rfl)
  rw [heq] at hnc
  simp only [T0, hu, ↓reduceIte] at hnc
  exact hnc.1 rfl

lemma chordMatch_ne_T1 (m : Nat) (hm : 3 ≤ m) {u v : Fin (2 * m)}
    (hu : u.val % 2 = 0) (hv : v.val % 2 = 1)
    (hd1 : 3 ≤ cycDist m u v) (hd2 : cycDist m u v ≤ 2 * m - 3) :
    chordMatch m (by omega) u v ≠ T1 m (by omega) := by
  intro heq
  have hnc := (chordMatch_nonCycle_unique m hm hu hv hd1 hd2 u).mpr (Or.inl rfl)
  rw [heq] at hnc
  have hu1 : u.val % 2 ≠ 1 := by omega
  simp only [T1, hu1, ↓reduceIte] at hnc
  exact hnc.2 rfl

lemma chordMatch_inj (m : Nat) (hm : 3 ≤ m) {u₁ v₁ u₂ v₂ : Fin (2 * m)}
    (hu1 : u₁.val % 2 = 0) (hv1 : v₁.val % 2 = 1)
    (hu2 : u₂.val % 2 = 0) (hv2 : v₂.val % 2 = 1)
    (h1a : 3 ≤ cycDist m u₁ v₁) (h1b : cycDist m u₁ v₁ ≤ 2 * m - 3)
    (h2a : 3 ≤ cycDist m u₂ v₂) (h2b : cycDist m u₂ v₂ ≤ 2 * m - 3)
    (heq : chordMatch m (by omega) u₁ v₁ = chordMatch m (by omega) u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hu1_in := (chordMatch_nonCycle_unique m hm hu2 hv2 h2a h2b u₁).mp
    (heq ▸ (chordMatch_nonCycle_unique m hm hu1 hv1 h1a h1b u₁).mpr (Or.inl rfl))
  have hv1_in := (chordMatch_nonCycle_unique m hm hu2 hv2 h2a h2b v₁).mp
    (heq ▸ (chordMatch_nonCycle_unique m hm hu1 hv1 h1a h1b v₁).mpr (Or.inr rfl))
  rcases hu1_in with rfl | h
  · rcases hv1_in with h | rfl
    · exfalso; rw [h] at hv1; omega
    · exact ⟨rfl, rfl⟩
  · exfalso; rw [h] at hu1; omega

lemma T0_ne_T1 (m : Nat) (hm : 2 ≤ m) : T0 m (by omega) ≠ T1 m (by omega) := by
  intro h
  have h1 : (T0 m (by omega) ⟨0, by omega⟩).val = 1 := by
    dsimp only [T0]; rw [if_pos (by omega)]; dsimp only [cycNext]; split_ifs <;> omega
  have h2 : (T1 m (by omega) ⟨0, by omega⟩).val = 2 * m - 1 := by
    dsimp only [T1]; rw [if_neg (by omega)]; dsimp only [cycPrev]; split_ifs <;> omega
  have hv := congrArg Fin.val (congrFun h ⟨0, by omega⟩)
  omega

lemma card_long_pairs (m : Nat) (hm : 4 ≤ m) :
    (Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) =>
      p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ 5 ≤ cycDist m p.1 p.2 ∧
      cycDist m p.1 p.2 ≤ 2 * m - 5)).card = m * (m - 4) := by
  have hm0 : 0 < m := by omega
  let S := Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) =>
    p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ 5 ≤ cycDist m p.1 p.2 ∧
    cycDist m p.1 p.2 ≤ 2 * m - 5)
  have hbij : S.card = (Finset.univ : Finset (Fin m × Fin (m - 4))).card := by
    refine Finset.card_bij
      (fun p hp =>
        let h := (Finset.mem_filter.mp hp).2
        (⟨p.1.val / 2, by omega⟩, ⟨(cycDist m p.1 p.2 - 5) / 2, by omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hfst := congrArg (fun q => q.1.val) heq
      have hsnd := congrArg (fun q => q.2.val) heq
      dsimp only at hfst hsnd
      have hp1 : p₁.1 = p₂.1 := Fin.ext (by omega)
      have hd1_odd : cycDist m p₁.1 p₁.2 % 2 = 1 := by rw [cycDist_mod2]; omega
      have hd2_odd : cycDist m p₂.1 p₂.2 % 2 = 1 := by rw [cycDist_mod2]; omega
      have hdeq : cycDist m p₁.1 p₁.2 = cycDist m p₂.1 p₂.2 := by omega
      have hp2 : p₁.2 = p₂.2 := by
        have ha := cycAdd_cycDist m hm0 p₁.1 p₁.2
        have hb := cycAdd_cycDist m hm0 p₂.1 p₂.2
        rw [← ha, ← hb, hdeq, hp1]
      exact Prod.ext hp1 hp2
    · intro ⟨i, j⟩ _
      let u : Fin (2 * m) := ⟨2 * i.val, by omega⟩
      let v : Fin (2 * m) := cycAdd m hm0 u (2 * j.val + 5)
      have hdv : cycDist m u v = 2 * j.val + 5 := cycDist_cycAdd m hm0 u (2 * j.val + 5) (by omega)
      have hv_odd : v.val % 2 = 1 := by dsimp only [v]; rw [cycAdd_mod2]; dsimp only [u]; omega
      refine ⟨(u, v), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hdv]
        exact ⟨by dsimp only [u]; omega, hv_odd, by omega, by omega⟩
      · apply Prod.ext
        · ext; dsimp only [u]; omega
        · ext; dsimp only; rw [hdv]; omega
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem main_thm :
    ∀ (m : Nat), 0 < m →
      let n := 2 * m
      let Col := Finset (Fin n)
      let ListOfScans := Fin (m + 1) → Col
      let paired := fun w : Fin n → Fin m => ∀ a, (Finset.univ.filter (fun i => w i = a)).card = 2
      let next := fun x y : Fin n => y.val = (x.val + 1) % n
      let works := fun (w : Fin n → Fin m) (P : ListOfScans) =>
        (∀ j, (P j).card ≤ 1 ∨ ∃ x y, next x y ∧ P j = {x, y}) ∧
        (∀ x : Fin n, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1) ∧
        ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)),
          (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
          let A := U.image (fun x => π x)
          let B := U.image (fun x => ρ x)
          A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
            (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
      let covers := fun Q : Finset ListOfScans =>
        ∀ w, paired w → (∃ P, works w P) → ∃ P ∈ Q, works w P
      let need := if m ≤ 2 then m else if m = 3 then 4 else m * (m - 2)
      ∀ k : Nat, (∃ Q, Q.card ≤ k ∧ covers Q) ↔ need ≤ k := by
  intro m hm n Col ListOfScans paired next works covers need k
  have hupper : ∃ Q : Finset ListOfScans, Q.card ≤ need ∧ covers Q := by
    by_cases hm1 : m = 1
    · subst hm1
      let P0 := schedOf 1 hm ⟨0, by omega⟩ ⟨1, by omega⟩
      refine ⟨{P0}, by simp [need], ?_⟩
      intro w hw _
      refine ⟨P0, by simp, ?_⟩
      apply validSched_singleCycle_implies_works hm hw
        (schedOf_isValidSched 1 hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [cycDist]))
      intro D hne hnu hDW _
      have hev := even_card_of_closed (invOf_isMatching hw) hDW
      have hpos : 0 < D.card := Finset.card_pos.mpr hne
      have hle : D.card ≤ 2 := by
        have := Finset.card_le_univ D; simpa using this
      have h2 : D.card = 2 := by omega
      exact hnu (Finset.eq_univ_of_card D (by simpa using h2))
    · by_cases hm2 : m = 2
      · subst hm2
        let P0 := schedOf 2 hm ⟨0, by omega⟩ ⟨1, by omega⟩
        let P1 := schedOf 2 hm ⟨0, by omega⟩ ⟨3, by omega⟩
        refine ⟨{P0, P1}, by simp only [need]; exact Finset.card_le_two, ?_⟩
        intro w hw ⟨P, hP⟩
        obtain ⟨M, hvalid, hsc⟩ := works_implies_validSched hm hw hP
        obtain ⟨u, v, hu, hv, rfl⟩ := validSched_eq_chordMatch hm hvalid
        have hpar : cycDist 2 u v % 2 = 1 := by rw [cycDist_mod2]; omega
        have hd_lt : cycDist 2 u v < 4 := cycDist_lt 2 hm u v
        have hd_cases : cycDist 2 u v = 1 ∨ cycDist 2 u v = 3 := by omega
        rcases hd_cases with hd1 | hd3
        · refine ⟨P0, by simp, ?_⟩
          have hT0 := chordMatch_eq_T0 2 hm u v hu hd1
          have hP0_T0 := chordMatch_eq_T0 2 hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp [cycDist])
          rw [hT0, ← hP0_T0] at hsc
          exact validSched_singleCycle_implies_works hm hw
            (schedOf_isValidSched 2 hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [cycDist])) hsc
        · refine ⟨P1, by simp, ?_⟩
          have hT1 := chordMatch_eq_T1 2 hm u v hu hd3
          have hP1_T1 := chordMatch_eq_T1 2 hm ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp [cycDist])
          rw [hT1, ← hP1_T1] at hsc
          exact validSched_singleCycle_implies_works hm hw
            (schedOf_isValidSched 2 hm ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [cycDist])) hsc
      · by_cases hm3 : m = 3
        · subst hm3
          let P0 := schedOf 3 hm ⟨0, by omega⟩ ⟨1, by omega⟩
          let P1 := schedOf 3 hm ⟨0, by omega⟩ ⟨5, by omega⟩
          let PS0 := schedOf 3 hm ⟨0, by omega⟩ ⟨3, by omega⟩
          let PS1 := schedOf 3 hm ⟨2, by omega⟩ ⟨5, by omega⟩
          have hcard : ({P0, P1, PS0, PS1} : Finset ListOfScans).card ≤ need := by
            simp only [need, show ¬(3 ≤ 2) by omega, ↓reduceIte]
            have h1 := Finset.card_insert_le P0 {P1, PS0, PS1}
            have h2 := Finset.card_insert_le P1 {PS0, PS1}
            have h3 := Finset.card_le_two (a := PS0) (b := PS1)
            omega
          refine ⟨{P0, P1, PS0, PS1}, hcard, ?_⟩
          intro w hw ⟨P, hP⟩
          obtain ⟨M, hvalid, hsc⟩ := works_implies_validSched hm hw hP
          obtain ⟨u, v, hu, hv, rfl⟩ := validSched_eq_chordMatch hm hvalid
          have hpar : cycDist 3 u v % 2 = 1 := by rw [cycDist_mod2]; omega
          have hd_lt : cycDist 3 u v < 6 := cycDist_lt 3 hm u v
          have hd_cases : cycDist 3 u v = 1 ∨ cycDist 3 u v = 5 ∨ cycDist 3 u v = 3 := by omega
          rcases hd_cases with hd1 | hd5 | hd3
          · refine ⟨P0, by simp, ?_⟩
            rw [chordMatch_eq_T0 3 hm u v hu hd1,
                ← chordMatch_eq_T0 3 hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp [cycDist])] at hsc
            exact validSched_singleCycle_implies_works hm hw
              (schedOf_isValidSched 3 hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [cycDist])) hsc
          · refine ⟨P1, by simp, ?_⟩
            rw [chordMatch_eq_T1 3 hm u v hu hd5,
                ← chordMatch_eq_T1 3 hm ⟨0, by omega⟩ ⟨5, by omega⟩ (by simp) (by simp [cycDist])] at hsc
            exact validSched_singleCycle_implies_works hm hw
              (schedOf_isValidSched 3 hm ⟨0, by omega⟩ ⟨5, by omega⟩ (by simp [cycDist])) hsc
          · have hS0_eq : chordMatch 3 hm u v = S0 3 hm ⟨u.val / 2, by omega⟩ := by
              unfold S0
              have hu' : u = ⟨2 * (u.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
              have hv' : v = cycAdd 3 hm ⟨2 * (u.val / 2), by omega⟩ 3 := by
                rw [← cycAdd_cycDist 3 hm u v, hd3, ← hu']
              exact congrArg₂ (chordMatch 3 hm) hu' hv'
            rw [hS0_eq] at hsc
            have hS0_mem : ∀ j : Fin 3, j.val < 2 → SingleCycle (invOf w hw) (S0 3 hm j) →
                ∃ P' ∈ ({P0, P1, PS0, PS1} : Finset ListOfScans), works w P' := by
              intro j hj hscj
              have hj01 : j.val = 0 ∨ j.val = 1 := by omega
              rcases hj01 with h0 | h1
              · have hj' : j = ⟨0, by omega⟩ := Fin.ext h0
                rw [hj'] at hscj
                refine ⟨PS0, by simp, ?_⟩
                exact validSched_singleCycle_implies_works hm hw
                  (schedOf_isValidSched 3 hm ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [cycDist])) hscj
              · have hj' : j = ⟨1, by omega⟩ := Fin.ext h1
                rw [hj'] at hscj
                refine ⟨PS1, by simp, ?_⟩
                exact validSched_singleCycle_implies_works hm hw
                  (schedOf_isValidSched 3 hm ⟨2, by omega⟩ ⟨5, by omega⟩ (by simp [cycDist])) hscj
            by_cases hlt2 : u.val / 2 < 2
            · exact hS0_mem ⟨u.val / 2, by omega⟩ hlt2 hsc
            · by_cases hT0 : SingleCycle (invOf w hw) (T0 3 hm)
              · refine ⟨P0, by simp, ?_⟩
                rw [← chordMatch_eq_T0 3 hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp [cycDist])] at hT0
                exact validSched_singleCycle_implies_works hm hw
                  (schedOf_isValidSched 3 hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [cycDist])) hT0
              · obtain ⟨j, hji, hscj⟩ := switch_lemma_S0 (by omega) (invOf_isMatching hw)
                  ⟨u.val / 2, by omega⟩ hT0 hsc
                have hjlt : j.val < 2 := by
                  have hne : j.val ≠ u.val / 2 := fun h => hji (Fin.ext h)
                  omega
                exact hS0_mem j hjlt hscj
        · have hm4 : 4 ≤ m := by omega
          let P0 := schedOf m hm ⟨0, by omega⟩ ⟨1, by omega⟩
          let P1 := schedOf m hm ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩
          let Q0 : Finset ListOfScans := {P0, P1}
          let QS0 : Finset ListOfScans :=
            (Finset.univ.filter (fun i : Fin m => i.val + 1 < m)).image (fun i =>
              schedOf m hm ⟨2 * i.val, by omega⟩ (cycAdd m hm ⟨2 * i.val, by omega⟩ 3))
          let QS1 : Finset ListOfScans :=
            (Finset.univ.filter (fun i : Fin m => i.val + 1 < m)).image (fun i =>
              schedOf m hm (cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3) ⟨2 * i.val + 1, by omega⟩)
          let QL : Finset ListOfScans :=
            (Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) =>
              p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ 5 ≤ cycDist m p.1 p.2 ∧
              cycDist m p.1 p.2 ≤ 2 * m - 5)).image (fun p => schedOf m hm p.1 p.2)
          let Q := Q0 ∪ QS0 ∪ QS1 ∪ QL
          have hcard_filt : (Finset.univ.filter (fun i : Fin m => i.val + 1 < m)).card = m - 1 := by
            have heq : Finset.univ.filter (fun i : Fin m => i.val + 1 < m) =
                Finset.univ.erase ⟨m - 1, by omega⟩ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                and_true, ne_eq, Fin.ext_iff]; omega
            rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have hQ_card : Q.card ≤ need := by
            have hneed_eq : need = m * (m - 2) := by
              simp only [need, show ¬(m ≤ 2) by omega, show m ≠ 3 by omega, ↓reduceIte]
            have h1 : Q0.card ≤ 2 := Finset.card_le_two
            have h2 : QS0.card ≤ m - 1 := hcard_filt ▸ Finset.card_image_le
            have h3 : QS1.card ≤ m - 1 := hcard_filt ▸ Finset.card_image_le
            have h4 : QL.card ≤ m * (m - 4) := card_long_pairs m hm4 ▸ Finset.card_image_le
            have hu1 := Finset.card_union_le (Q0 ∪ QS0 ∪ QS1) QL
            have hu2 := Finset.card_union_le (Q0 ∪ QS0) QS1
            have hu3 := Finset.card_union_le Q0 QS0
            have harith : 2 + (m - 1) + (m - 1) + m * (m - 4) = m * (m - 2) := by
              zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 4 ≤ m by omega]
              ring
            change (Q0 ∪ QS0 ∪ QS1 ∪ QL).card ≤ need
            rw [hneed_eq]; omega
          refine ⟨Q, hQ_card, ?_⟩
          intro w hw ⟨P, hP⟩
          obtain ⟨M, hvalid, hsc⟩ := works_implies_validSched hm hw hP
          obtain ⟨u, v, hu, hv, rfl⟩ := validSched_eq_chordMatch hm hvalid
          have hpar : cycDist m u v % 2 = 1 := by rw [cycDist_mod2]; omega
          have hd_lt : cycDist m u v < 2 * m := cycDist_lt m hm u v
          have hT0_work : SingleCycle (invOf w hw) (T0 m hm) → ∃ P' ∈ Q, works w P' := by
            intro hsc0
            refine ⟨P0, by simp [Q, Q0], ?_⟩
            rw [← chordMatch_eq_T0 m hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp [cycDist])] at hsc0
            exact validSched_singleCycle_implies_works hm hw
              (schedOf_isValidSched m hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [cycDist])) hsc0
          have hT1_work : SingleCycle (invOf w hw) (T1 m hm) → ∃ P' ∈ Q, works w P' := by
            intro hsc1
            refine ⟨P1, by simp [Q, Q0], ?_⟩
            have hd2 : cycDist m ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ = 2 * m - 1 := by
              simp [cycDist]
            rw [← chordMatch_eq_T1 m hm ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ (by simp) hd2] at hsc1
            exact validSched_singleCycle_implies_works hm hw
              (schedOf_isValidSched m hm ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ (by omega)) hsc1
          by_cases hd1 : cycDist m u v = 1
          · exact hT0_work (chordMatch_eq_T0 m hm u v hu hd1 ▸ hsc)
          · by_cases hd2 : cycDist m u v = 2 * m - 1
            · exact hT1_work (chordMatch_eq_T1 m hm u v hu hd2 ▸ hsc)
            · by_cases hd3 : cycDist m u v = 3
              · let i : Fin m := ⟨u.val / 2, by omega⟩
                have hS0_eq : chordMatch m hm u v = S0 m hm i := by
                  unfold S0
                  have hu' : u = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
                  have hv' : v = cycAdd m hm ⟨2 * i.val, by omega⟩ 3 := by
                    rw [← cycAdd_cycDist m hm u v, hd3, ← hu']
                  exact congrArg₂ (chordMatch m hm) hu' hv'
                rw [hS0_eq] at hsc
                have hS0_mem : ∀ j : Fin m, j.val + 1 < m → SingleCycle (invOf w hw) (S0 m hm j) →
                    ∃ P' ∈ Q, works w P' := by
                  intro j hj hscj
                  refine ⟨schedOf m hm ⟨2 * j.val, by omega⟩ (cycAdd m hm ⟨2 * j.val, by omega⟩ 3), ?_, ?_⟩
                  · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
                    exact Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩
                  · exact validSched_singleCycle_implies_works hm hw
                      (schedOf_isValidSched m hm _ _ (by rw [cycDist_cycAdd m hm _ 3 (by omega)])) hscj
                by_cases hilt : i.val + 1 < m
                · exact hS0_mem i hilt hsc
                · by_cases hT0 : SingleCycle (invOf w hw) (T0 m hm)
                  · exact hT0_work hT0
                  · obtain ⟨j, hji, hscj⟩ := switch_lemma_S0 (by omega) (invOf_isMatching hw) i hT0 hsc
                    have hjlt : j.val + 1 < m := by
                      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
                      omega
                    exact hS0_mem j hjlt hscj
              · by_cases hd4 : cycDist m u v = 2 * m - 3
                · let i : Fin m := ⟨v.val / 2, by omega⟩
                  have hS1_eq : chordMatch m hm u v = S1 m hm i := by
                    unfold S1
                    have hv' : v = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
                    have hu' : u = cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3 := by
                      rw [← hv']; ext
                      rw [cycAdd_val_of_lt m hm _ (by omega)]
                      simp only [cycDist] at hd4; split_ifs at hd4 ⊢ <;> omega
                    exact congrArg₂ (chordMatch m hm) hu' hv'
                  rw [hS1_eq] at hsc
                  have hS1_mem : ∀ j : Fin m, j.val + 1 < m → SingleCycle (invOf w hw) (S1 m hm j) →
                      ∃ P' ∈ Q, works w P' := by
                    intro j hj hscj
                    refine ⟨schedOf m hm (cycAdd m hm ⟨2 * j.val + 1, by omega⟩ 3) ⟨2 * j.val + 1, by omega⟩, ?_, ?_⟩
                    · apply Finset.mem_union_left; apply Finset.mem_union_right
                      exact Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩
                    · have hpar' : cycDist m (cycAdd m hm ⟨2 * j.val + 1, by omega⟩ 3) ⟨2 * j.val + 1, by omega⟩ % 2 = 1 := by
                        have hc := cycAdd_mod2 m hm ⟨2 * j.val + 1, by omega⟩ 3
                        rw [cycDist_mod2]; dsimp only at hc ⊢; omega
                      exact validSched_singleCycle_implies_works hm hw
                        (schedOf_isValidSched m hm _ _ hpar') hscj
                  by_cases hilt : i.val + 1 < m
                  · exact hS1_mem i hilt hsc
                  · by_cases hT1 : SingleCycle (invOf w hw) (T1 m hm)
                    · exact hT1_work hT1
                    · obtain ⟨j, hji, hscj⟩ := switch_lemma_S1 (by omega) (invOf_isMatching hw) i hT1 hsc
                      have hjlt : j.val + 1 < m := by
                        have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
                        omega
                      exact hS1_mem j hjlt hscj
                · refine ⟨schedOf m hm u v, ?_, ?_⟩
                  · apply Finset.mem_union_right
                    refine Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨hu, hv, by omega, by omega⟩
                  · exact validSched_singleCycle_implies_works hm hw
                      (schedOf_isValidSched m hm u v hpar) hsc
  have hlower : ∀ Q : Finset ListOfScans, covers Q → need ≤ Q.card := by
    intro Q hcovQ
    letI : DecidablePred (fun P : ListOfScans => ∃ M, IsValidSched m hm P M) :=
      fun _ => Classical.propDecidable _
    letI : DecidableEq (Fin (2 * m) → Fin (2 * m)) := fun _ _ => Classical.propDecidable _
    let Qv := Q.filter (fun P => ∃ M, IsValidSched m hm P M)
    let fM : ListOfScans → (Fin (2 * m) → Fin (2 * m)) := fun P =>
      if h : ∃ M, IsValidSched m hm P M then Classical.choose h else T0 m hm
    let Mset : Finset (Fin (2 * m) → Fin (2 * m)) := Qv.image fM
    have hMset_le : Mset.card ≤ Q.card :=
      le_trans Finset.card_image_le (Finset.card_le_card (Finset.filter_subset _ _))
    have hMset_cov : ∀ (W : Fin (2 * m) → Fin (2 * m)), IsMatching W →
        (∃ u v : Fin (2 * m), cycDist m u v % 2 = 1 ∧ SingleCycle W (chordMatch m hm u v)) →
        ∃ u v : Fin (2 * m), u.val % 2 = 0 ∧ v.val % 2 = 1 ∧
          chordMatch m hm u v ∈ Mset ∧ SingleCycle W (chordMatch m hm u v) := by
      intro W hW ⟨u0, v0, hpar0, hsc0⟩
      obtain ⟨w, hw, hinv⟩ := pairedOfMatching hW
      have hexP : ∃ P, works w P := by
        refine ⟨schedOf m hm u0 v0, ?_⟩
        apply validSched_singleCycle_implies_works hm hw
          (schedOf_isValidSched m hm u0 v0 hpar0)
        rw [hinv]; exact hsc0
      obtain ⟨P, hPQ, hPw⟩ := hcovQ w hw hexP
      obtain ⟨M, hvalid, hscM⟩ := works_implies_validSched hm hw hPw
      rw [hinv] at hscM
      have hM_in : M ∈ Mset := by
        refine Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨hPQ, ⟨M, hvalid⟩⟩, ?_⟩
        have hex : ∃ M', IsValidSched m hm P M' := ⟨M, hvalid⟩
        simp only [fM, hex, ↓reduceDIte]
        exact isValidSched_unique (Classical.choose_spec hex) hvalid
      obtain ⟨u, v, hu, hv, rfl⟩ := validSched_eq_chordMatch hm hvalid
      exact ⟨u, v, hu, hv, hM_in, hscM⟩
    by_cases hm1 : m = 1
    · subst hm1
      have hneed : need = 1 := by simp [need]
      rw [hneed]
      have h1 : ∃ u v : Fin 2, u.val % 2 = 0 ∧ v.val % 2 = 1 ∧
          chordMatch 1 hm u v ∈ Mset ∧ SingleCycle (T1 1 hm) (chordMatch 1 hm u v) := by
        apply hMset_cov (T1 1 hm) (T1_isMatching 1 hm)
        refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [cycDist], ?_⟩
        rw [chordMatch_eq_T0 1 hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp [cycDist])]
        exact singleCycle_T1_T0 1 hm
      obtain ⟨u, v, _, _, hmem, _⟩ := h1
      have hpos : 0 < Mset.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · have hm2 : 2 ≤ m := by omega
      have hT0_in : T0 m hm ∈ Mset := by
        obtain ⟨u, v, hu, hv, hmem, hsc⟩ := hMset_cov (T1 m hm) (T1_isMatching m hm)
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [cycDist], by
            rw [chordMatch_eq_T0 m hm ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp [cycDist])]
            exact singleCycle_T1_T0 m hm⟩
        rwa [T1_forces_T0 m hm2 hu hv hsc] at hmem
      have hT1_in : T1 m hm ∈ Mset := by
        have hd1 : cycDist m ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ = 2 * m - 1 := by
          simp [cycDist]
        obtain ⟨u, v, hu, hv, hmem, hsc⟩ := hMset_cov (T0 m hm) (T0_isMatching m hm)
          ⟨⟨0, by omega⟩, ⟨2 * m - 1, by omega⟩, by omega, by
            rw [chordMatch_eq_T1 m hm ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ (by simp) hd1]
            exact singleCycle_T0_T1 m hm⟩
        rwa [T0_forces_T1 m hm2 hu hv hsc] at hmem
      by_cases hm2_eq : m = 2
      · subst hm2_eq
        have hneed : need = 2 := by simp [need]
        rw [hneed]
        have hsub : ({T0 2 hm, T1 2 hm} : Finset (Fin 4 → Fin 4)) ⊆ Mset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (T0_ne_T1 2 hm2)] at hc
        omega
      · have hm3 : 3 ≤ m := by omega
        have hS0_pair : ∀ a b : Fin m, a ≠ b → S0 m hm a ∈ Mset ∨ S0 m hm b ∈ Mset := by
          intro a b hab
          let diff : Nat := if a.val ≤ b.val then b.val - a.val else b.val + m - a.val
          have hdiff1 : 1 ≤ diff := by
            have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
            dsimp only [diff]; split_ifs <;> omega
          have hdiff2 : diff < m := by
            have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
            dsimp only [diff]; split_ifs <;> omega
          let W0 := twoSwitchForcer m hm3 diff hdiff1 hdiff2
          let W := conjBy m hm (2 * a.val) W0
          have hW : IsMatching W := conjBy_isMatching m hm (2 * a.val)
            (twoSwitchForcer_isMatching m hm3 diff hdiff1 hdiff2)
          have hworks_a : SingleCycle W (S0 m hm a) := by
            rw [S0_eq_conj m hm a]
            exact (conjBy_singleCycle m hm (2 * a.val)).mpr
              (twoSwitchForcer_works_zero m hm3 diff hdiff1 hdiff2)
          obtain ⟨u, v, hu, hv, hmem, hsc⟩ := hMset_cov W hW
            ⟨⟨2 * a.val, by omega⟩, cycAdd m hm ⟨2 * a.val, by omega⟩ 3,
              by rw [cycDist_cycAdd m hm _ 3 (by omega)], hworks_a⟩
          let u' := cycAdd m hm u (2 * m - (2 * a.val) % (2 * m))
          let v' := cycAdd m hm v (2 * m - (2 * a.val) % (2 * m))
          have hconj_M : conjBy m hm (2 * a.val) (chordMatch m hm u' v') = chordMatch m hm u v := by
            rw [conjBy_chordMatch, cycAdd_shift, cycAdd_shift]
          have hsc' : SingleCycle W0 (chordMatch m hm u' v') := by
            rw [← conjBy_singleCycle m hm (2 * a.val), hconj_M]; exact hsc
          have hu' : u'.val % 2 = 0 := by
            have hm2a := mod_two_mul_mod_two (2 * a.val) m
            dsimp only [u']; rw [cycAdd_mod2]; omega
          have hv' : v'.val % 2 = 1 := by
            have hm2a := mod_two_mul_mod_two (2 * a.val) m
            dsimp only [v']; rw [cycAdd_mod2]; omega
          rcases twoSwitchForcer_only_two m hm3 diff hdiff1 hdiff2 hu' hv' hsc' with h0 | hd
          · left
            have heq : chordMatch m hm u v = S0 m hm a := by
              rw [← hconj_M, h0, ← S0_eq_conj m hm a]
            rwa [heq] at hmem
          · right
            have heq : chordMatch m hm u v = S0 m hm b := by
              rw [← hconj_M, hd]
              unfold S0
              rw [conjBy_chordMatch]
              have h1 : cycAdd m hm ⟨2 * diff, by omega⟩ (2 * a.val) = ⟨2 * b.val, by omega⟩ := by
                ext; rw [cycAdd_val_of_lt m hm _ (by omega)]
                dsimp only [diff]; split_ifs <;> omega
              have h2 : cycAdd m hm (cycAdd m hm ⟨2 * diff, by omega⟩ 3) (2 * a.val) =
                  cycAdd m hm ⟨2 * b.val, by omega⟩ 3 := by
                rw [cycAdd_add, ← h1, cycAdd_add]; congr 1; omega
              rw [h1, h2]
            rwa [heq] at hmem
        have hS0_card_ge : m - 1 ≤ (Finset.univ.filter (fun i : Fin m => S0 m hm i ∈ Mset)).card := by
          let miss := Finset.univ.filter (fun i : Fin m => S0 m hm i ∉ Mset)
          have hmiss_le1 : miss.card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro a ha b hb
            by_contra hne
            simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            rcases hS0_pair a b hne with h | h
            · exact ha h
            · exact hb h
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
            (p := fun i => S0 m hm i ∈ Mset)
          change (Finset.univ.filter (fun i : Fin m => S0 m hm i ∈ Mset)).card + miss.card =
            (Finset.univ : Finset (Fin m)).card at hsum
          rw [Finset.card_univ, Fintype.card_fin] at hsum
          omega
        let MS0 := (Finset.univ.filter (fun i : Fin m => S0 m hm i ∈ Mset)).image (S0 m hm)
        have hS0_inj : Function.Injective (S0 m hm) := by
          intro i j heq
          unfold S0 at heq
          have hu1 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)).val % 2 = 0 := by dsimp only; omega
          have hv1 : (cycAdd m hm ⟨2 * i.val, by omega⟩ 3).val % 2 = 1 := by rw [cycAdd_mod2]; dsimp only; omega
          have hu2 : (⟨2 * j.val, by omega⟩ : Fin (2 * m)).val % 2 = 0 := by dsimp only; omega
          have hv2 : (cycAdd m hm ⟨2 * j.val, by omega⟩ 3).val % 2 = 1 := by rw [cycAdd_mod2]; dsimp only; omega
          have hd1 : cycDist m ⟨2 * i.val, by omega⟩ (cycAdd m hm ⟨2 * i.val, by omega⟩ 3) = 3 :=
            cycDist_cycAdd m hm _ 3 (by omega)
          have hd2 : cycDist m ⟨2 * j.val, by omega⟩ (cycAdd m hm ⟨2 * j.val, by omega⟩ 3) = 3 :=
            cycDist_cycAdd m hm _ 3 (by omega)
          have hres := chordMatch_inj m hm3 hu1 hv1 hu2 hv2 (by omega) (by omega) (by omega) (by omega) heq
          have hv := congrArg Fin.val hres.1
          ext; dsimp only at hv; omega
        have hMS0_card : m - 1 ≤ MS0.card := by
          rw [Finset.card_image_of_injective _ hS0_inj]; exact hS0_card_ge
        have hMS0_sub : MS0 ⊆ Mset := by
          intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hi).2
        have hMS0_disj_T : Disjoint ({T0 m hm, T1 m hm} : Finset (Fin (2 * m) → Fin (2 * m))) MS0 := by
          rw [Finset.disjoint_left]
          intro x hxT hxS
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
          have hu1 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)).val % 2 = 0 := by dsimp only; omega
          have hv1 : (cycAdd m hm ⟨2 * i.val, by omega⟩ 3).val % 2 = 1 := by rw [cycAdd_mod2]; dsimp only; omega
          have hd1 : cycDist m ⟨2 * i.val, by omega⟩ (cycAdd m hm ⟨2 * i.val, by omega⟩ 3) = 3 :=
            cycDist_cycAdd m hm _ 3 (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with h | h
          · exact chordMatch_ne_T0 m hm3 hu1 hv1 (by omega) (by omega) h
          · exact chordMatch_ne_T1 m hm3 hu1 hv1 (by omega) (by omega) h
        by_cases hm3_eq : m = 3
        · subst hm3_eq
          have hneed : need = 4 := by simp [need]
          rw [hneed]
          have hsub : ({T0 3 hm, T1 3 hm} : Finset (Fin 6 → Fin 6)) ∪ MS0 ⊆ Mset := by
            apply Finset.union_subset _ hMS0_sub
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hMS0_disj_T, Finset.card_pair (T0_ne_T1 3 hm2)] at hc
          omega
        · have hm4 : 4 ≤ m := by omega
          have hneed : need = m * (m - 2) := by
            simp only [need, show ¬(m ≤ 2) by omega, show m ≠ 3 by omega, ↓reduceIte]
          rw [hneed]
          have hS1_pair : ∀ a b : Fin m, a ≠ b → S1 m hm a ∈ Mset ∨ S1 m hm b ∈ Mset := by
            intro a b hab
            let diff : Nat := if a.val ≤ b.val then b.val - a.val else b.val + m - a.val
            have hdiff1 : 1 ≤ diff := by
              have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
              dsimp only [diff]; split_ifs <;> omega
            have hdiff2 : diff < m := by
              have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
              dsimp only [diff]; split_ifs <;> omega
            let W0 := twoSwitchForcer m hm3 diff hdiff1 hdiff2
            let W := conjBy m hm (2 * a.val + 1) W0
            have hW : IsMatching W := conjBy_isMatching m hm (2 * a.val + 1)
              (twoSwitchForcer_isMatching m hm3 diff hdiff1 hdiff2)
            have hS1_conj : ∀ r : Fin m, S1 m hm r = conjBy m hm (2 * r.val + 1) (S0 m hm ⟨0, hm⟩) := by
              intro r
              rw [← conjBy_one_S0 m hm hm2 r, S0_eq_conj m hm r]
              funext x; simp only [conjBy, cycAdd_add]
              have hm1 : 1 % (2 * m) = 1 := Nat.mod_eq_of_lt (by omega)
              have hm2r : (2 * r.val) % (2 * m) = 2 * r.val := Nat.mod_eq_of_lt (by omega)
              have hm2r1 : (2 * r.val + 1) % (2 * m) = 2 * r.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm1, hm2r, hm2r1]
              have h1 : cycAdd m hm x (2 * m - 1 + (2 * m - 2 * r.val)) =
                  cycAdd m hm x (2 * m - (2 * r.val + 1)) := by
                ext; rw [cycAdd_val, cycAdd_val]
                have : x.val + (2 * m - 1 + (2 * m - 2 * r.val)) =
                    (x.val + (2 * m - (2 * r.val + 1))) + 2 * m := by omega
                rw [this, Nat.add_mod_right]
              rw [h1]
            have hworks_a : SingleCycle W (S1 m hm a) := by
              rw [hS1_conj a]
              exact (conjBy_singleCycle m hm (2 * a.val + 1)).mpr
                (twoSwitchForcer_works_zero m hm3 diff hdiff1 hdiff2)
            have hpar_a : cycDist m (cycAdd m hm ⟨2 * a.val + 1, by omega⟩ 3) ⟨2 * a.val + 1, by omega⟩ % 2 = 1 := by
              have hc := cycAdd_mod2 m hm ⟨2 * a.val + 1, by omega⟩ 3
              rw [cycDist_mod2]; dsimp only at hc ⊢; omega
            obtain ⟨u, v, hu, hv, hmem, hsc⟩ := hMset_cov W hW
              ⟨cycAdd m hm ⟨2 * a.val + 1, by omega⟩ 3, ⟨2 * a.val + 1, by omega⟩, hpar_a, hworks_a⟩
            let u' := cycAdd m hm v (2 * m - (2 * a.val + 1) % (2 * m))
            let v' := cycAdd m hm u (2 * m - (2 * a.val + 1) % (2 * m))
            have hpar_uv : cycDist m u v % 2 = 1 := by rw [cycDist_mod2]; omega
            have hconj_M : conjBy m hm (2 * a.val + 1) (chordMatch m hm u' v') = chordMatch m hm u v := by
              rw [conjBy_chordMatch, cycAdd_shift, cycAdd_shift]
              exact (chordMatch_symm m hm u v hpar_uv).symm
            have hsc' : SingleCycle W0 (chordMatch m hm u' v') := by
              rw [← conjBy_singleCycle m hm (2 * a.val + 1), hconj_M]; exact hsc
            have hmod2a1 : (2 * a.val + 1) % (2 * m) = 2 * a.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hu' : u'.val % 2 = 0 := by
              dsimp only [u']; rw [cycAdd_mod2, hmod2a1]; omega
            have hv' : v'.val % 2 = 1 := by
              dsimp only [v']; rw [cycAdd_mod2, hmod2a1]; omega
            rcases twoSwitchForcer_only_two m hm3 diff hdiff1 hdiff2 hu' hv' hsc' with h0 | hd
            · left
              have heq : chordMatch m hm u v = S1 m hm a := by
                rw [← hconj_M, h0, ← hS1_conj a]
              rwa [heq] at hmem
            · right
              have heq : chordMatch m hm u v = S1 m hm b := by
                rw [← hconj_M, hd]
                unfold S0 S1
                rw [conjBy_chordMatch]
                have h1 : cycAdd m hm ⟨2 * diff, by omega⟩ (2 * a.val + 1) = ⟨2 * b.val + 1, by omega⟩ := by
                  ext; rw [cycAdd_val_of_lt m hm _ (by omega)]
                  dsimp only [diff]; split_ifs <;> omega
                have h2 : cycAdd m hm (cycAdd m hm ⟨2 * diff, by omega⟩ 3) (2 * a.val + 1) =
                    cycAdd m hm ⟨2 * b.val + 1, by omega⟩ 3 := by
                  rw [cycAdd_add, ← h1, cycAdd_add]; congr 1; omega
                rw [h1, h2]
                have hpar' : cycDist m ⟨2 * b.val + 1, by omega⟩ (cycAdd m hm ⟨2 * b.val + 1, by omega⟩ 3) % 2 = 1 := by
                  rw [cycDist_cycAdd m hm _ 3 (by omega)]
                exact chordMatch_symm m hm _ _ hpar'
              rwa [heq] at hmem
          have hS1_card_ge : m - 1 ≤ (Finset.univ.filter (fun i : Fin m => S1 m hm i ∈ Mset)).card := by
            let miss := Finset.univ.filter (fun i : Fin m => S1 m hm i ∉ Mset)
            have hmiss_le1 : miss.card ≤ 1 := by
              refine Finset.card_le_one.mpr ?_
              intro a ha b hb
              by_contra hne
              simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              rcases hS1_pair a b hne with h | h
              · exact ha h
              · exact hb h
            have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
              (p := fun i => S1 m hm i ∈ Mset)
            change (Finset.univ.filter (fun i : Fin m => S1 m hm i ∈ Mset)).card + miss.card =
              (Finset.univ : Finset (Fin m)).card at hsum
            rw [Finset.card_univ, Fintype.card_fin] at hsum
            omega
          let MS1 := (Finset.univ.filter (fun i : Fin m => S1 m hm i ∈ Mset)).image (S1 m hm)
          have hS1_dist : ∀ i : Fin m,
              cycDist m (cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3) ⟨2 * i.val + 1, by omega⟩ = 2 * m - 3 := by
            intro i
            have hne : cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3 ≠ ⟨2 * i.val + 1, by omega⟩ := by
              intro h; have := cycDist_cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3 (by omega)
              rw [h, cycDist_self] at this; omega
            have hsum := cycDist_symm_sum hm hne
            have hd3 := cycDist_cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3 (by omega)
            omega
          have hS1_inj : Function.Injective (S1 m hm) := by
            intro i j heq
            unfold S1 at heq
            have hu1 : (cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3).val % 2 = 0 := by rw [cycAdd_mod2]; dsimp only; omega
            have hv1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)).val % 2 = 1 := by dsimp only; omega
            have hu2 : (cycAdd m hm ⟨2 * j.val + 1, by omega⟩ 3).val % 2 = 0 := by rw [cycAdd_mod2]; dsimp only; omega
            have hv2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)).val % 2 = 1 := by dsimp only; omega
            have hd1 := hS1_dist i
            have hd2 := hS1_dist j
            have hres := chordMatch_inj m hm3 hu1 hv1 hu2 hv2 (by omega) (by omega) (by omega) (by omega) heq
            have hv := congrArg Fin.val hres.2
            ext; dsimp only at hv; omega
          have hMS1_card : m - 1 ≤ MS1.card := by
            rw [Finset.card_image_of_injective _ hS1_inj]; exact hS1_card_ge
          have hMS1_sub : MS1 ⊆ Mset := by
            intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hi).2
          let LP := Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) =>
            p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ 5 ≤ cycDist m p.1 p.2 ∧
            cycDist m p.1 p.2 ≤ 2 * m - 5)
          let ML := LP.image (fun p => chordMatch m hm p.1 p.2)
          have hML_sub : ML ⊆ Mset := by
            intro x hx
            obtain ⟨⟨u0, v0⟩, hp, rfl⟩ := Finset.mem_image.mp hx
            have ⟨hu0, hv0, hd1, hd2⟩ := (Finset.mem_filter.mp hp).2
            dsimp only at hu0 hv0 hd1 hd2
            have hm5 : 5 ≤ m := by omega
            set d := cycDist m u0 v0
            have hd_odd : d % 2 = 1 := by dsimp only [d]; rw [cycDist_mod2]; omega
            let W0 := longForcer m hm5 d hd1 hd2 hd_odd
            let W := conjBy m hm u0.val W0
            have hW : IsMatching W := conjBy_isMatching m hm u0.val
              (longForcer_isMatching m hm5 d hd1 hd2 hd_odd)
            have hM_conj : conjBy m hm u0.val (chordMatch m hm ⟨0, by omega⟩ ⟨d, by omega⟩) =
                chordMatch m hm u0 v0 := by
              rw [conjBy_chordMatch]
              have h1 : cycAdd m hm ⟨0, by omega⟩ u0.val = u0 := by
                ext; rw [cycAdd_val_of_lt m hm _ u0.isLt]; dsimp only; split_ifs <;> omega
              have h2 : cycAdd m hm ⟨d, by omega⟩ u0.val = v0 := by
                have : cycAdd m hm ⟨d, by omega⟩ u0.val = cycAdd m hm u0 d := by
                  ext; rw [cycAdd_val, cycAdd_val, Nat.add_comm]
                rw [this, cycAdd_cycDist]
              rw [h1, h2]
            have hworks0 : SingleCycle W (chordMatch m hm u0 v0) := by
              rw [← hM_conj]
              exact (conjBy_singleCycle m hm u0.val).mpr
                (longForcer_works m hm5 d hd1 hd2 hd_odd)
            obtain ⟨u, v, hu, hv, hmem, hsc⟩ := hMset_cov W hW ⟨u0, v0, hd_odd, hworks0⟩
            let u' := cycAdd m hm u (2 * m - u0.val % (2 * m))
            let v' := cycAdd m hm v (2 * m - u0.val % (2 * m))
            have hconj_uv : conjBy m hm u0.val (chordMatch m hm u' v') = chordMatch m hm u v := by
              rw [conjBy_chordMatch, cycAdd_shift, cycAdd_shift]
            have hsc' : SingleCycle W0 (chordMatch m hm u' v') := by
              rw [← conjBy_singleCycle m hm u0.val, hconj_uv]; exact hsc
            have hu' : u'.val % 2 = 0 := by
              have hmu0 := mod_two_mul_mod_two u0.val m
              dsimp only [u']; rw [cycAdd_mod2]; omega
            have hv' : v'.val % 2 = 1 := by
              have hmu0 := mod_two_mul_mod_two u0.val m
              dsimp only [v']; rw [cycAdd_mod2]; omega
            obtain ⟨hu'0, hv'd⟩ := longForcer_unique m hm5 d hd1 hd2 hd_odd hu' hv' hsc'
            have heq_u' : u' = ⟨0, by omega⟩ := Fin.ext hu'0
            have heq_v' : v' = ⟨d, by omega⟩ := Fin.ext hv'd
            have heq : chordMatch m hm u v = chordMatch m hm u0 v0 := by
              rw [← hconj_uv, heq_u', heq_v', hM_conj]
            rwa [heq] at hmem
          have hML_card : ML.card = m * (m - 4) := by
            rw [Finset.card_image_of_injOn]
            · exact card_long_pairs m hm4
            · intro p₁ hp₁ p₂ hp₂ heq
              have h1 := (Finset.mem_filter.mp hp₁).2
              have h2 := (Finset.mem_filter.mp hp₂).2
              have hres := chordMatch_inj m hm3 h1.1 h1.2.1 h2.1 h2.2.1
                (by omega) (by omega) (by omega) (by omega) heq
              exact Prod.ext hres.1 hres.2
          have hMS1_disj_T : Disjoint ({T0 m hm, T1 m hm} : Finset (Fin (2 * m) → Fin (2 * m))) MS1 := by
            rw [Finset.disjoint_left]
            intro x hxT hxS
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
            have hu1 : (cycAdd m hm ⟨2 * i.val + 1, by omega⟩ 3).val % 2 = 0 := by rw [cycAdd_mod2]; dsimp only; omega
            have hv1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)).val % 2 = 1 := by dsimp only; omega
            have hd1 := hS1_dist i
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
            rcases hxT with h | h
            · exact chordMatch_ne_T0 m hm3 hu1 hv1 (by omega) (by omega) h
            · exact chordMatch_ne_T1 m hm3 hu1 hv1 (by omega) (by omega) h
          have hMS0_disj_MS1 : Disjoint MS0 MS1 := by
            rw [Finset.disjoint_left]
            intro x hx0 hx1
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx0
            obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hx1
            unfold S0 S1 at heq
            have hu1 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)).val % 2 = 0 := by dsimp only; omega
            have hv1 : (cycAdd m hm ⟨2 * i.val, by omega⟩ 3).val % 2 = 1 := by rw [cycAdd_mod2]; dsimp only; omega
            have hu2 : (cycAdd m hm ⟨2 * j.val + 1, by omega⟩ 3).val % 2 = 0 := by rw [cycAdd_mod2]; dsimp only; omega
            have hv2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)).val % 2 = 1 := by dsimp only; omega
            have hd1 : cycDist m ⟨2 * i.val, by omega⟩ (cycAdd m hm ⟨2 * i.val, by omega⟩ 3) = 3 :=
              cycDist_cycAdd m hm _ 3 (by omega)
            have hd2 := hS1_dist j
            have hres := chordMatch_inj m hm3 hu1 hv1 hu2 hv2 (by omega) (by omega) (by omega) (by omega) heq.symm
            have hd1' : cycDist m (cycAdd m hm ⟨2 * j.val + 1, by omega⟩ 3) ⟨2 * j.val + 1, by omega⟩ = 3 := by
              rw [← hres.1, ← hres.2]; exact hd1
            omega
          have hML_disj : Disjoint (({T0 m hm, T1 m hm} : Finset (Fin (2 * m) → Fin (2 * m))) ∪ MS0 ∪ MS1) ML := by
            rw [Finset.disjoint_left]
            intro x hx hxL
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxL
            have ⟨hu, hv, hd1, hd2⟩ := (Finset.mem_filter.mp hp).2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with ((h | h) | h) | h
            · exact chordMatch_ne_T0 m hm3 hu hv (by omega) (by omega) h
            · exact chordMatch_ne_T1 m hm3 hu hv (by omega) (by omega) h
            · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h
              unfold S0 at heq
              have hu1 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)).val % 2 = 0 := by dsimp only; omega
              have hv1 : (cycAdd m hm ⟨2 * i.val, by omega⟩ 3).val % 2 = 1 := by rw [cycAdd_mod2]; dsimp only; omega
              have hdi : cycDist m ⟨2 * i.val, by omega⟩ (cycAdd m hm ⟨2 * i.val, by omega⟩ 3) = 3 :=
                cycDist_cycAdd m hm _ 3 (by omega)
              have hres := chordMatch_inj m hm3 hu1 hv1 hu hv (by omega) (by omega) (by omega) (by omega) heq
              have hdi' : cycDist m p.1 p.2 = 3 := by rw [← hres.1, ← hres.2]; exact hdi
              omega
            · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h
              unfold S1 at heq
              have hu2 : (cycAdd m hm ⟨2 * j.val + 1, by omega⟩ 3).val % 2 = 0 := by rw [cycAdd_mod2]; dsimp only; omega
              have hv2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)).val % 2 = 1 := by dsimp only; omega
              have hdj := hS1_dist j
              have hres := chordMatch_inj m hm3 hu2 hv2 hu hv (by omega) (by omega) (by omega) (by omega) heq
              have hdj' : cycDist m p.1 p.2 = 2 * m - 3 := by rw [← hres.1, ← hres.2]; exact hdj
              omega
          have hall_sub : (({T0 m hm, T1 m hm} : Finset (Fin (2 * m) → Fin (2 * m))) ∪ MS0 ∪ MS1 ∪ ML) ⊆ Mset := by
            refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ hMS0_sub) hMS1_sub) hML_sub
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hall_sub
          rw [Finset.card_union_of_disjoint hML_disj,
              Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hMS1_disj_T, hMS0_disj_MS1⟩),
              Finset.card_union_of_disjoint hMS0_disj_T,
              Finset.card_pair (T0_ne_T1 m hm2), hML_card] at hc
          have harith : 2 + (m - 1) + (m - 1) + m * (m - 4) = m * (m - 2) := by
            zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 4 ≤ m by omega]
            ring
          omega
  constructor
  · rintro ⟨Q, hQcard, hQcov⟩
    exact le_trans (hlower Q hQcov) hQcard
  · intro hle
    obtain ⟨Q, hQcard, hQcov⟩ := hupper
    exact ⟨Q, le_trans hQcard hle, hQcov⟩

end PEqualNP.Outside.L_lib_1954_aux

theorem PEqualNP.Outside.L_lib_1954 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m : Nat), 0 < m →
  let n := 2*m
  let Col := Finset (Fin n)
  let ListOfScans := Fin (m+1) → Col
  let paired := fun w : Fin n → Fin m => ∀ a, (Finset.univ.filter (fun i => w i = a)).card = 2
  let next := fun x y : Fin n => y.val = (x.val+1) % n
  let works := fun (w : Fin n → Fin m) (P : ListOfScans) =>
    (∀ j, (P j).card ≤ 1 ∨ ∃ x y, next x y ∧ P j = {x,y}) ∧
    (∀ x : Fin n, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)),
      (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
      let A := U.image (fun x => π x)
      let B := U.image (fun x => ρ x)
      A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  let covers := fun Q : Finset ListOfScans =>
    ∀ w, paired w → (∃ P, works w P) → ∃ P ∈ Q, works w P
  let need := if m ≤ 2 then m else if m = 3 then 4 else m*(m-2)
  ∀ k : Nat, (∃ Q, Q.card ≤ k ∧ covers Q) ↔ need ≤ k) := by
  intro m hm n Col ListOfScans paired next works covers need k
  have hpaired_iff : ∀ w : Fin n → Fin m, paired w ↔ PEqualNP.Outside.L_lib_1954_aux.pairedP m w := by
    intro w; apply forall_congr'; intro a
    apply Iff.of_eq; congr 1; congr 1; ext i; simp
  have hworks_iff : ∀ (w : Fin n → Fin m) (P : ListOfScans),
      works w P ↔ PEqualNP.Outside.L_lib_1954_aux.worksP m w P := by
    intro w P
    refine and_congr ?_ (and_congr ?_ ?_)
    · apply forall_congr'; intro j
      refine or_congr Iff.rfl (exists_congr fun x => exists_congr fun y => and_congr Iff.rfl ?_)
      have hpair : @Insert.insert _ _ (@Finset.instInsert _ (fun _ _ => Classical.propDecidable _)) x {y} = {x, y} := by
        ext z; rw [@Finset.mem_insert _ (fun _ _ => Classical.propDecidable _), Finset.mem_insert, Finset.mem_singleton]
      rw [hpair]
    · apply forall_congr'; intro x
      apply Iff.of_eq; congr 1; congr 1; ext j; simp
    · apply forall_congr'; intro U
      apply forall_congr'; intro π
      apply forall_congr'; intro ρ
      apply imp_congr_right; intro _
      apply imp_congr_right; intro _
      have hA : @Finset.image _ _ (fun _ _ => Classical.propDecidable _) (fun x => π x) U =
          U.image (fun x => π x) := by ext z; simp
      have hB : @Finset.image _ _ (fun _ _ => Classical.propDecidable _) (fun x => ρ x) U =
          U.image (fun x => ρ x) := by ext z; simp
      apply imp_congr (by rw [hA, hB])
      apply Iff.of_eq; congr 1; congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine not_congr (Eq.congr ?_ ?_)
      · exact congrArg (· % 2) (congrArg Finset.card (Finset.ext fun z => by simp [Finset.mem_inter, Finset.mem_image]; exact fun _ => Iff.rfl))
      · exact congrArg (· % 2) (congrArg Finset.card (Finset.ext fun z => by simp [Finset.mem_inter, Finset.mem_image]; exact fun _ => Iff.rfl))
  have hneed_eq : need = (if m ≤ 2 then m else if m = 3 then 4 else m * (m - 2)) := by
    dsimp only [need]
    exact ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl))
  rw [hneed_eq]
  have hmain := PEqualNP.Outside.L_lib_1954_aux.main_thm m hm k
  rw [← hmain]
  constructor
  · rintro ⟨Q, hQcard, hQcov⟩
    refine ⟨Q, hQcard, fun w hw ⟨P, hP⟩ => ?_⟩
    obtain ⟨P', hP'Q, hP'w⟩ := hQcov w ((hpaired_iff w).mpr hw) ⟨P, (hworks_iff w P).mpr hP⟩
    exact ⟨P', hP'Q, (hworks_iff w P').mp hP'w⟩
  · rintro ⟨Q, hQcard, hQcov⟩
    refine ⟨Q, hQcard, fun w hw ⟨P, hP⟩ => ?_⟩
    obtain ⟨P', hP'Q, hP'w⟩ := hQcov w ((hpaired_iff w).mp hw) ⟨P, (hworks_iff w P).mp hP⟩
    exact ⟨P', hP'Q, (hworks_iff w P').mpr hP'w⟩
